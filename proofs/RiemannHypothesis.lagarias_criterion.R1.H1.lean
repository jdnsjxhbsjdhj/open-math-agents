import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1
import Mathlib

-- Credit: @GusEllerm
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/368289
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/5012
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/5332
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/143191
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/31972

/-!
# The Riemann Hypothesis implies Lagarias' inequality

Step `RiemannHypothesis.lagarias_criterion.R1.H1`: if RH holds then
`σ 1 n < harmonic n + exp (harmonic n) * log (harmonic n)` for every `n > 1`.

1. `OMA.RobinHadamard`: RH gives explicit bounds for `ψ₁ x = ∫₀ˣ ψ` and for `∫ₓ^∞ (ψ u - u) / u²`
   from the Hadamard product and the explicit formula.
2. `OMA.RobinConverse`: these bounds give `∑_{n ≤ R} Λ n / (n log n) - log log R → γ` (Mertens).
3. `OMA.RobinCA`: colossally abundant numbers turn 1 and 2 into Robin's inequality
   `σ n < e^γ n log log n` for even `n > 5040` with `σ n > 2 n`.
4. `OMA.RobinGlue`: a doubling argument extends this to every `n > 5040`.
5. `OMA.LagariasFwd`: `H_n > log n + γ` turns Robin's inequality into Lagarias' for `n > 5040`,
   and `OMA.LagariasCert` checks `2 ≤ n ≤ 5040` with a rational certificate run in the kernel.

Part 2 is taken from the accepted step `RiemannHypothesis.robin_criterion.R1.H2` (PR 368289).
The numerical bounds in 4 (`exp_rat_lt` and its use) are adapted from the accepted reduction
`RiemannHypothesis.robin_criterion.R1.H1.R2` (PR 143191), itself adapted from
`RiemannHypothesis.robin_criterion_rhs.R1` (PR 31972).
The final comparison in 5 is from the accepted reduction `...R1.H1.R1` (PR 5012),
the certificate from the accepted step `...R1.H1.R1.H2` (PR 5332).
Lemma names are shortened and whitespace is removed to fit the file size limit.
-/
/- Copyright (c) 2026 Jonas Whidden. All rights reserved.
The two comparison lemmas in `OMA.LagariasFwd` (exponential of the harmonic number, truncated
logarithm series) are adapted, through that reduction, from kimihiro64/Robin1984,
e3697139babfe0f6cc7a76a08bf41a92aa7a2978, Lagarias/Elementary.lean and
Mathlib/Analysis/SpecialFunctions/Log/RatBounds.lean, under the Apache-2.0 license.
-/
namespace OMA
open Finset ArithmeticFunction
noncomputable def Qc (x:ℝ):ℝ:=
 ∑ n∈Icc 1 ⌊x⌋₊,Λ n
noncomputable def Qs (x:ℝ):ℝ:=
 ∑ n∈Icc 1 ⌊x⌋₊,Λ n/((n:ℝ)*Real.log n)
noncomputable def Qm (x:ℝ):ℝ:=
 ∫ u in (0:ℝ)..x,Qc u
noncomputable def Qag (x:ℝ):ℝ:=
 ∫ u in Set.Ioi x,(Qc u-u)/u^2
end OMA
namespace OMA.RobinConverse
open Real MeasureTheory Filter Topology ArithmeticFunction Finset
open scoped BigOperators ArithmeticFunction.sigma
private lemma QaA (t:ℝ):(riemannZeta (t:ℂ)).im=0:=by
 have hd3:=riemannZeta_conj (t:ℂ)
 rw [Complex.conj_ofReal] at hd3
 exact Complex.conj_eq_iff_im.mp hd3.symm
private lemma Qa9 {s:ℂ} (hs:0<s.re) (n:ℕ):
 ‖((2*n+1:ℕ):ℂ)^(-s)-((2*n+2:ℕ):ℂ)^(-s)‖≤
  ‖s‖*((2*n+1:ℝ)^(-(s.re+1))):=by
 let a:ℝ:=(2*n+1:ℕ)
 let b:ℝ:=(2*n+2:ℕ)
 have ha:0<a:=by positivity
 have hab:a≤b:=by
  dsimp only [a,b]
  exact_mod_cast (show 2*n+1≤2*n+2 by omega)
 have hba:b-a=1:=by
  dsimp only [a,b]
  push_cast
  ring
 let φ:ℝ→ℂ:=fun t=>(t:ℂ)^(-s)
 have hJ:∀ t∈Set.Icc a b,HasDerivAt φ ((-s)*(t:ℂ)^(-s-1)) t:=by
  intro t ht
  have ht0:(0:ℝ)<t:=lt_of_lt_of_le ha ht.1
  have hne:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ht0.ne'
  have h2:HasDerivAt (fun z:ℂ=>z^(-s)) ((-s)*(t:ℂ)^(-s-1)) (t:ℂ):=by
   simpa using (hasDerivAt_id (t:ℂ)).cpow_const (c:=-s) (Or.inl (by simpa using ht0))
  simpa [φ] using h2.comp_ofReal
 have haq:∀ t∈Set.Icc a b,‖(-s)*(t:ℂ)^(-s-1)‖≤‖s‖*a^(-(s.re+1)):=by
  intro t ht
  have ht0:(0:ℝ)<t:=lt_of_lt_of_le ha ht.1
  rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  have hre:(-s-1).re=-(s.re+1):=by simp; ring
  rw [hre]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  exact Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)
 have hgf:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
  (fun t ht=>(hJ t ht).hasDerivWithinAt)
  (fun t ht=>haq t ht)
  (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
 have hhY:‖b-a‖=1:=by rw [hba,Real.norm_of_nonneg zero_le_one]
 rw [hhY,mul_one,norm_sub_rev] at hgf
 simpa [φ,a,b] using hgf
private lemma Qa3 {u:ℝ} (hu:0<u):
 Summable (fun n:ℕ=>((2*n+1:ℝ)^(-(u+1)))):=by
 have h1:Summable (fun k:ℕ=>((k:ℝ)^(-(u+1)))):=by
  have:=Real.summable_nat_rpow_inv.mpr (show 1<u+1 by linarith)
  refine this.congr fun k=>?_
  rw [Real.rpow_neg (Nat.cast_nonneg k)]
 have heG:Function.Injective (fun n:ℕ=>2*n+1):=fun a b h=>by
  dsimp only at h; omega
 have h2:=h1.comp_injective heG
 refine h2.congr fun n=>?_
 dsimp only [Function.comp_apply]
 push_cast
 rfl
private lemma Qb7 {s:ℂ} (hs:0<s.re) (hs1:s≠1):
 (1-(2:ℂ)^(1-s))*riemannZeta s=
  ∑' n:ℕ,(((2*n+1:ℕ):ℂ)^(-s)-((2*n+2:ℕ):ℂ)^(-s)):=by
 let U:Set ℂ:={z:ℂ | 0<z.re}
 have hhs:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
 have hmt:IsPreconnected U:=
  (convex_halfSpace_re_gt 0).isPreconnected
 let LHS:ℂ→ℂ:=fun z=>
  if z=1 then Complex.log 2 else (1-(2:ℂ)^(1-z))*riemannZeta z
 let RHS:ℂ→ℂ:=fun z=>
  ∑' n:ℕ,(((2*n+1:ℕ):ℂ)^(-z)-((2*n+2:ℕ):ℂ)^(-z))
 have hgH:DifferentiableOn ℂ RHS U:=by
  intro z hz
  have hbW:0<z.re:=hz
  set r:ℝ:=z.re/2 with hhH
  have hd5:0<r:=by positivity
  have hdU:DifferentiableOn ℂ RHS (Metric.ball z r):=by
   have hgP:∀ n:ℕ,∀ w∈Metric.ball z r,
    ‖((2*n+1:ℕ):ℂ)^(-w)-((2*n+2:ℕ):ℂ)^(-w)‖≤
     (‖z‖+r)*((2*n+1:ℝ)^(-(r+1))):=by
    intro n w hw
    have hlt:‖w-z‖<r:=mem_ball_iff_norm.mp hw
    have hfW:r<w.re:=by
     have hre: |w.re-z.re| ≤‖w-z‖:=by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w-z)
     linarith [(abs_le.mp hre).1]
    have hmF:‖w‖≤‖z‖+r:=by
     have:=norm_sub_norm_le w z
     linarith
    calc ‖((2*n+1:ℕ):ℂ)^(-w)-((2*n+2:ℕ):ℂ)^(-w)‖
     ≤‖w‖*((2*n+1:ℝ)^(-(w.re+1))):=Qa9 (lt_trans hd5 hfW) n
     _≤(‖z‖+r)*((2*n+1:ℝ)^(-(r+1))):=by
          refine mul_le_mul hmF ?_ (by positivity) (by positivity)
          have hbQ:(1:ℝ)≤(2*n+1:ℝ):=by
           have:(0:ℝ)≤n:=Nat.cast_nonneg n
           linarith
          exact Real.rpow_le_rpow_of_exponent_le hbQ (by linarith)
   have hdX:Summable (fun n:ℕ=>(‖z‖+r)*((2*n+1:ℝ)^(-(r+1)))):=
    (Qa3 hd5).mul_left _
   have hbm:TendstoUniformlyOn
    (fun N w=>∑ n∈Finset.range N,
     (((2*n+1:ℕ):ℂ)^(-w)-((2*n+2:ℕ):ℂ)^(-w)))
    RHS atTop (Metric.ball z r):=
    tendstoUniformlyOn_tsum_nat hdX hgP
   have haI:∀ N:ℕ,DifferentiableOn ℂ
    (fun w=>∑ n∈Finset.range N,
     (((2*n+1:ℕ):ℂ)^(-w)-((2*n+2:ℕ):ℂ)^(-w)))
    (Metric.ball z r):=by
    intro N
    refine DifferentiableOn.fun_sum fun n _=>DifferentiableOn.sub ?_ ?_
    ·exact (Differentiable.const_cpow (by fun_prop) (Or.inl (by norm_cast))).differentiableOn
    ·exact (Differentiable.const_cpow (by fun_prop) (Or.inl (by norm_cast))).differentiableOn
   exact hbm.tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall haI) Metric.isOpen_ball
  exact (hdU z (Metric.mem_ball_self hd5)).differentiableAt
   (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hd5)) |>.differentiableWithinAt
 have hhI:DifferentiableOn ℂ LHS U:=by
  let q:ℂ→ℂ:=fun w=>if w=1 then Complex.log 2 else (1-(2:ℂ)^(1-w))/(w-1)
  have hcomp:∀ w∈U,LHS w=q w*riemannZeta₁ w:=by
   intro w _
   by_cases hw:w=1
   ·subst hw; simp [LHS,q]
   ·simp only [LHS,q,if_neg hw]
    rw [riemannZeta_eq_inv_sub_mul hw]
    ring
  refine (DifferentiableOn.mul ?_ differentiable_riemannZeta₁.differentiableOn).congr hcomp
  have hkB:Differentiable ℂ q:=by
   rw [←differentiableOn_univ,←Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (Filter.univ_mem:Set.univ∈𝓝 (1:ℂ))]
   constructor
   ·have haG:DifferentiableOn ℂ (fun w:ℂ=>(1:ℂ)-(2:ℂ)^(1-w)) (Set.univ \ {1}):=
     ((differentiable_const (1:ℂ)).sub
      (Differentiable.const_cpow (by fun_prop) (Or.inl (by norm_num)))).differentiableOn
    have hbG:DifferentiableOn ℂ (fun w:ℂ=>w-(1:ℂ)) (Set.univ \ {1}):=by fun_prop
    refine (haG.div hbG (fun w hw=>sub_ne_zero.mpr hw.2)).congr fun w hw=>?_
    simp only [q,if_neg (Set.mem_singleton_iff.not.mp hw.2),Pi.div_apply]
   ·have hd:HasDerivAt (fun w:ℂ=>(1:ℂ)-(2:ℂ)^(1-w)) (Complex.log 2) 1:=by
     have h1:HasDerivAt (fun w:ℂ=>(1:ℂ)-w) (-1) 1:=by
      simpa using (hasDerivAt_id (1:ℂ)).const_sub (1:ℂ)
     have h2:=h1.const_cpow (c:=(2:ℂ)) (Or.inl (by norm_num))
     have h3:=h2.const_sub (1:ℂ)
     exact h3.congr_deriv (by rw [sub_self,Complex.cpow_zero]; ring)
    rw [hasDerivAt_iff_tendsto_slope] at hd
    rw [continuousAt_iff_punctured_nhds]
    have hoY:q 1=Complex.log 2:=by simp [q]
    rw [hoY]
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw1:w≠1:=Set.mem_compl_singleton_iff.mp hw
    simp only [slope_def_field,q,if_neg hw1,sub_self,Complex.cpow_zero,sub_zero]
  exact hkB.differentiableOn
 have hmW:∀ z:ℂ,1<z.re→LHS z=RHS z:=by
  intro z hz
  have hz1:z≠1:=by intro h; subst h; simp at hz
  simp only [LHS,if_neg hz1,RHS]
  rw [zeta_eq_tsum_one_div_nat_cpow hz]
  have hdZ:Summable (fun n:ℕ=>(1:ℂ)/(n:ℂ)^z):=
   Complex.summable_one_div_nat_cpow.mpr hz
  have ha4:∀ n:ℕ,(1:ℂ)/((n+1:ℕ):ℂ)^z=((n+1:ℕ):ℂ)^(-z):=by
   intro n
   rw [Complex.cpow_neg,one_div]
  have hgV:∑' n:ℕ,(1:ℂ)/(n:ℂ)^z=∑' n:ℕ,((n+1:ℕ):ℂ)^(-z):=by
   rw [hdZ.tsum_eq_zero_add]
   have h0:(1:ℂ)/((0:ℕ):ℂ)^z=0:=by
    rw [Nat.cast_zero,Complex.zero_cpow (by intro h; subst h; norm_num at hz),div_zero]
   rw [h0,zero_add]
   exact tsum_congr ha4
  have hbv:Summable (fun n:ℕ=>((n+1:ℕ):ℂ)^(-z)):=by
   have:=hdZ.comp_injective Nat.succ_injective
   exact this.congr ha4
  have hiK:Summable (fun n:ℕ=>((2*n+1:ℕ):ℂ)^(-z)):=
   hbv.comp_injective (fun a b h=>by omega)
  have hgK:Summable (fun n:ℕ=>((2*n+2:ℕ):ℂ)^(-z)):=
   hbv.comp_injective (fun a b h=>by omega)
  have hY:∑' n:ℕ,((n+1:ℕ):ℂ)^(-z)=
   (∑' n:ℕ,((2*n+1:ℕ):ℂ)^(-z))+(∑' n:ℕ,((2*n+2:ℕ):ℂ)^(-z)):=by
   have hEO:=tsum_even_add_odd (f:=fun n:ℕ=>((n+1:ℕ):ℂ)^(-z))
    (hbv.comp_injective (fun a b h=>by omega))
    (hbv.comp_injective (fun a b h=>by omega))
   rw [←hEO]
  have heN:∑' n:ℕ,((2*n+2:ℕ):ℂ)^(-z)=
   (2:ℂ)^(-z)*∑' n:ℕ,((n+1:ℕ):ℂ)^(-z):=by
   rw [←tsum_mul_left]
   refine tsum_congr fun n=>?_
   have h2:((2*n+2:ℕ):ℂ)=((2:ℝ):ℂ)*(((n+1:ℕ):ℝ):ℂ):=by
    push_cast; ring
   rw [h2,Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
   simp
  have hfV:(2:ℂ)^(1-z)=2*(2:ℂ)^(-z):=by
   rw [sub_eq_add_neg,Complex.cpow_add _ _ (by norm_num),Complex.cpow_one]
  rw [hgV,hiK.tsum_sub hgK,hfV]
  set S0:=∑' n:ℕ,((n+1:ℕ):ℂ)^(-z)
  set S1:=∑' n:ℕ,((2*n+1:ℕ):ℂ)^(-z)
  set S2:=∑' n:ℕ,((2*n+2:ℕ):ℂ)^(-z)
  have h1:S0=S1+S2:=hY
  have h2:S2=(2:ℂ)^(-z)*S0:=heN
  calc (1-2*(2:ℂ)^(-z))*S0=S0-2*((2:ℂ)^(-z)*S0):=by ring
   _=(S1+S2)-2*S2:=by rw [←h2,h1]
   _=S1-S2:=by ring
 have hnl:AnalyticOnNhd ℂ LHS U:=hhI.analyticOnNhd hhs
 have hlM:AnalyticOnNhd ℂ RHS U:=hgH.analyticOnNhd hhs
 have h2U:(2:ℂ)∈U:=by
  show (0:ℝ)<(2:ℂ).re
  norm_num
 have hId:=hnl.eqOn_of_preconnected_of_eventuallyEq hlM hmt h2U
  (Filter.eventuallyEq_of_mem
   ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (1 : ℝ)<(2 : ℂ).re))
   hmW)
 have hbY:=hId hs
 simpa [LHS,RHS,if_neg hs1] using hbY
private lemma Qbv {t:ℝ} (ht:0<t):
 0<(riemannZeta₁ (t:ℂ)).re:=by
 rcases lt_trichotomy t 1 with ht1 | rfl | ht1
 ·have hne:(t:ℂ)≠1:=by exact_mod_cast ht1.ne
  have hqy:=Qb7 (s:=(t:ℂ)) (by simpa using ht) hne
  have hre:=congrArg Complex.re hqy
  have h2t:(1-(2:ℂ)^(1-(t:ℂ)))=((1-(2:ℝ)^(1-t):ℝ):ℂ):=by
   push_cast
   rw [Complex.ofReal_cpow (by norm_num)]
   simp
  rw [h2t,Complex.re_ofReal_mul] at hre
  have hhV:(∑' n:ℕ,(((2*n+1:ℕ):ℂ)^(-(t:ℂ))-
   ((2*n+2:ℕ):ℂ)^(-(t:ℂ)))).re=
   ∑' n:ℕ,(((2*n+1:ℕ):ℝ)^(-t)-((2*n+2:ℕ):ℝ)^(-t)):=by
   have hdy:Summable (fun n:ℕ=>
    (((2*n+1:ℕ):ℂ)^(-(t:ℂ))-((2*n+2:ℕ):ℂ)^(-(t:ℂ)))):=by
    refine Summable.of_norm_bounded (g:=fun n=>‖(t:ℂ)‖*((2*n+1:ℝ)^(-(t+1))))
     ((Qa3 ht).mul_left _) (fun n=>by
      simpa using Qa9 (s:=(t:ℂ)) (by simpa using ht) n)
   rw [Complex.re_tsum hdy]
   refine tsum_congr fun n=>?_
   rw [Complex.sub_re,←Complex.ofReal_natCast,←Complex.ofReal_natCast,
    ←Complex.ofReal_neg,←Complex.ofReal_cpow (by positivity),
    ←Complex.ofReal_cpow (by positivity),Complex.ofReal_re,Complex.ofReal_re]
  rw [hhV] at hre
  have hdH:∀ n:ℕ,
   0<((2*n+1:ℕ):ℝ)^(-t)-((2*n+2:ℕ):ℝ)^(-t):=by
   intro n
   have hlt:((2*n+2:ℕ):ℝ)^(-t)<((2*n+1:ℕ):ℝ)^(-t):=
    Real.rpow_lt_rpow_of_neg (by positivity) (by norm_cast; omega) (by linarith)
   linarith
  have hj7:Summable (fun n:ℕ=>
   ((2*n+1:ℕ):ℝ)^(-t)-((2*n+2:ℕ):ℝ)^(-t)):=by
   have hdy:Summable (fun n:ℕ=>
    (((2*n+1:ℕ):ℂ)^(-(t:ℂ))-((2*n+2:ℕ):ℂ)^(-(t:ℂ)))):=
    Summable.of_norm_bounded (g:=fun n=>‖(t:ℂ)‖*((2*n+1:ℝ)^(-(t+1))))
     ((Qa3 ht).mul_left _) (fun n=>by
      simpa using Qa9 (s:=(t:ℂ)) (by simpa using ht) n)
   refine (Complex.reCLM.summable hdy).congr fun n=>?_
   change (((2*n+1:ℕ):ℂ)^(-(t:ℂ))-((2*n+2:ℕ):ℂ)^(-(t:ℂ))).re=_
   rw [Complex.sub_re,←Complex.ofReal_natCast,←Complex.ofReal_natCast,
    ←Complex.ofReal_neg,←Complex.ofReal_cpow (by positivity),
    ←Complex.ofReal_cpow (by positivity),Complex.ofReal_re,Complex.ofReal_re]
  have hbv:0<∑' n:ℕ,
   (((2*n+1:ℕ):ℝ)^(-t)-((2*n+2:ℕ):ℝ)^(-t)):=
   lt_of_lt_of_le (hdH 0) (hj7.le_tsum 0 (fun n _=>(hdH n).le))
  have hpv:1-(2:ℝ)^(1-t)<0:=by
   have:(1:ℝ)<(2:ℝ)^(1-t):=Real.one_lt_rpow (by norm_num) (by linarith)
   linarith
  have ho7:(riemannZeta (t:ℂ)).re<0:=by
   nlinarith
  have hX:riemannZeta₁ (t:ℂ)=((t:ℂ)-1)*riemannZeta (t:ℂ):=by
   rw [riemannZeta_eq_inv_sub_mul hne,←mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hne),one_mul]
  have hdm:(riemannZeta₁ (t:ℂ)).re=(t-1)*(riemannZeta (t:ℂ)).re:=by
   rw [hX,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.one_re,
    Complex.sub_im,Complex.ofReal_im,Complex.one_im,QaA]
   ring
  rw [hdm]
  nlinarith
 ·simp
 ·have hne:(t:ℂ)≠1:=by exact_mod_cast ht1.ne'
  have hX:riemannZeta₁ (t:ℂ)=((t:ℂ)-1)*riemannZeta (t:ℂ):=by
   rw [riemannZeta_eq_inv_sub_mul hne,←mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hne),one_mul]
  have hdm:(riemannZeta₁ (t:ℂ)).re=(t-1)*(riemannZeta (t:ℂ)).re:=by
   rw [hX,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.one_re,
    Complex.sub_im,Complex.ofReal_im,Complex.one_im,QaA]
   ring
  rw [hdm]
  exact mul_pos (by linarith) (riemannZeta_re_pos_of_one_lt ht1)
private lemma QbG:
 ∫ u in Set.Ioi (0:ℝ),Real.log u*Real.exp (-u)=-Real.eulerMascheroniConstant:=by
 have heC:HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) 1:=
  Real.hasDerivAt_Gamma_one
 let F:ℝ→ℝ→ℝ:=fun a u=>u^(a-1)*Real.exp (-u)
 let F':ℝ→ℝ→ℝ:=fun a u=>Real.log u*u^(a-1)*Real.exp (-u)
 let bound:ℝ→ℝ:=fun u=> |Real.log u| *(u^(-1/2:ℝ)+u^(1/2:ℝ))*Real.exp (-u)
 have haU:ContinuousOn Real.log (Set.Ioi (0:ℝ)):=
  Real.continuousOn_log.mono fun u hu=>ne_of_gt hu
 have hf5:IntegrableOn bound (Set.Ioi (0:ℝ)):=by
  have h1:IntegrableOn (fun u:ℝ=>u^(-3/4:ℝ)*Real.exp (-u)) (Set.Ioi (0:ℝ)):=by
   have:=Real.GammaIntegral_convergent (s:=1/4) (by norm_num)
   refine this.congr_fun (fun u _=>?_) measurableSet_Ioi
   rw [mul_comm]; norm_num
  have h2:IntegrableOn (fun u:ℝ=>u^(1:ℝ)*Real.exp (-u)) (Set.Ioi (0:ℝ)):=by
   have:=Real.GammaIntegral_convergent (s:=2) (by norm_num)
   refine this.congr_fun (fun u _=>?_) measurableSet_Ioi
   rw [mul_comm]; norm_num
  refine ((h1.const_mul 8).add (h2.const_mul 4)).mono' ?_ ?_
  ·refine ((haU.abs.mul
    ((continuousOn_id.rpow_const fun _ hu=>Or.inl (ne_of_gt hu)).add
     (continuousOn_id.rpow_const fun _ hu=>Or.inl (ne_of_gt hu)))).mul
    (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi
  ·filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
   have hu0:0<u:=hu
   rw [Real.norm_of_nonneg (by positivity)]
   dsimp only [bound,Pi.add_apply]
   by_cases hu1:u≤1
   ·have hag: |Real.log u| ≤4*u^(-1/4:ℝ):=by
     rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1)]
     have haE:Real.log (u^(-1/4:ℝ))≤u^(-1/4:ℝ)-1:=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)
     rw [Real.log_rpow hu0] at haE
     linarith
    have hbK:u^(-1/2:ℝ)+u^(1/2:ℝ)≤2*u^(-1/2:ℝ):=by
     have:u^(1/2:ℝ)≤u^(-1/2:ℝ):=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
     linarith
    have had: |Real.log u| *(u^(-1/2:ℝ)+u^(1/2:ℝ))≤
     8*u^(-3/4:ℝ):=by
     calc |Real.log u| *(u^(-1/2:ℝ)+u^(1/2:ℝ))
      ≤(4*u^(-1/4:ℝ))*(2*u^(-1/2:ℝ)):=
           mul_le_mul hag hbK (by positivity) (by positivity)
      _=8*(u^(-1/4:ℝ)*u^(-1/2:ℝ)):=by ring
      _=8*u^(-3/4:ℝ):=by
           rw [←Real.rpow_add hu0]; norm_num
    have hbE:0≤Real.exp (-u):=(Real.exp_pos _).le
    have hk5:0≤4*(u^(1:ℝ)*Real.exp (-u)):=by positivity
    nlinarith
   ·push Not at hu1
    have hag: |Real.log u| ≤2*u^(1/2:ℝ):=by
     rw [abs_of_nonneg (Real.log_nonneg hu1.le)]
     have haE:Real.log (u^(1/2:ℝ))≤u^(1/2:ℝ)-1:=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)
     rw [Real.log_rpow hu0] at haE
     linarith
    have hbK:u^(-1/2:ℝ)+u^(1/2:ℝ)≤2*u^(1/2:ℝ):=by
     have:u^(-1/2:ℝ)≤u^(1/2:ℝ):=
      Real.rpow_le_rpow_of_exponent_le hu1.le (by norm_num)
     linarith
    have had: |Real.log u| *(u^(-1/2:ℝ)+u^(1/2:ℝ))≤
     4*u^(1:ℝ):=by
     calc |Real.log u| *(u^(-1/2:ℝ)+u^(1/2:ℝ))
      ≤(2*u^(1/2:ℝ))*(2*u^(1/2:ℝ)):=
           mul_le_mul hag hbK (by positivity) (by positivity)
      _=4*(u^(1/2:ℝ)*u^(1/2:ℝ)):=by ring
      _=4*u^(1:ℝ):=by
           rw [←Real.rpow_add hu0]; norm_num
    have hbE:0≤Real.exp (-u):=(Real.exp_pos _).le
    have hmO:0≤8*(u^(-3/4:ℝ)*Real.exp (-u)):=by positivity
    nlinarith
 have hhP:HasDerivAt (fun a=>∫ u in Set.Ioi (0:ℝ),F a u)
  (∫ u in Set.Ioi (0:ℝ),F' 1 u) 1:=by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=Metric.ball (1:ℝ) (1/2))
   (Metric.ball_mem_nhds 1 (by norm_num)) ?_ ?_ ?_ ?_ hf5 ?_).2
  ·refine Filter.Eventually.of_forall fun a=>?_
   exact ((continuousOn_id.rpow_const fun _ hu=>Or.inl (ne_of_gt hu)).mul
    (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi
  ·have:=Real.GammaIntegral_convergent (s:=1) (by norm_num)
   refine this.congr_fun (fun u _=>?_) measurableSet_Ioi
   simp [F,mul_comm]
  ·exact ((haU.mul
    (continuousOn_id.rpow_const fun _ hu=>Or.inl (ne_of_gt hu))).mul
    (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi
  ·filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu a ha
   have ha':1/2<a∧a<3/2:=by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ha
    constructor<;>linarith
   have hu0:0<u:=hu
   dsimp only [F',bound]
   rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hu0 _),
    abs_of_pos (Real.exp_pos _)]
   have hfx:u^(a-1)≤u^(-1/2:ℝ)+u^(1/2:ℝ):=by
    by_cases hu1:u≤1
    ·have:u^(a-1)≤u^(-1/2:ℝ):=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
     linarith [Real.rpow_pos_of_pos hu0 (1/2:ℝ)]
    ·push Not at hu1
     have:u^(a-1)≤u^(1/2:ℝ):=
      Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
     linarith [Real.rpow_pos_of_pos hu0 (-1/2:ℝ)]
   have hfH: |Real.log u| *u^(a-1)≤ |Real.log u| *(u^(-1/2:ℝ)+u^(1/2:ℝ)):=
    mul_le_mul_of_nonneg_left hfx (abs_nonneg _)
   exact mul_le_mul_of_nonneg_right hfH (Real.exp_pos _).le
  ·filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu a _
   have hu0:0<u:=hu
   have h1:HasDerivAt (fun x:ℝ=>u^(x-1)) (Real.log u*u^(a-1)) a:=by
    have:=((hasDerivAt_id a).sub_const 1).const_rpow hu0
    simpa using this
   exact h1.mul_const (Real.exp (-u))
 have hev:(fun a=>∫ u in Set.Ioi (0:ℝ),F a u)=ᶠ[𝓝 (1:ℝ)] Real.Gamma:=by
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ)<1)] with a ha
  rw [Real.Gamma_eq_integral ha]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _=>?_
  simp [F,mul_comm]
 have hcm:=hhP.congr_of_eventuallyEq hev.symm
 have hoe:=hcm.unique heC
 simpa [F'] using hoe
private lemma Qby {s:ℝ} (hs:1<s):
 ∫ x in Set.Ioi (1:ℝ),(Real.log (Real.log x)+Real.eulerMascheroniConstant)*x^(-s)=
  -Real.log (s-1)/(s-1):=by
 have hs1:0<s-1:=by linarith
 let φ:ℝ→ℝ:=fun u=>Real.exp (u/(s-1))
 have hφ_inj:Set.InjOn φ (Set.Ioi 0):=by
  intro u _ v _ huv
  have h1:=Real.exp_injective huv
  exact (div_left_inj' hs1.ne').mp h1
 have hφ_deriv:∀ u∈Set.Ioi (0:ℝ),
  HasDerivWithinAt φ (Real.exp (u/(s-1))/(s-1)) (Set.Ioi 0) u:=by
  intro u _
  have h1:HasDerivAt (fun t:ℝ=>t/(s-1)) (1/(s-1)) u:=
   (hasDerivAt_id u).div_const (s-1)
  have h2:=h1.exp
  exact (h2.congr_deriv (by rw [mul_one_div])).hasDerivWithinAt
 have hφ_img:φ '' Set.Ioi 0=Set.Ioi 1:=by
  ext x
  simp only [Set.mem_image,Set.mem_Ioi,φ]
  constructor
  ·rintro ⟨u,hu,rfl⟩
   exact Real.one_lt_exp_iff.mpr (div_pos hu hs1)
  ·intro hx
   refine ⟨(s-1)*Real.log x,mul_pos hs1 (Real.log_pos hx),?_⟩
   rw [mul_div_cancel_left₀ _ hs1.ne',Real.exp_log (by linarith)]
 rw [←hφ_img,MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
  hφ_deriv hφ_inj]
 have haB:∫ u in Set.Ioi (0:ℝ),
  |Real.exp (u/(s-1))/(s-1)| •
   ((Real.log (Real.log (φ u))+Real.eulerMascheroniConstant)*(φ u)^(-s))=
  (1/(s-1))*∫ u in Set.Ioi (0:ℝ),
   (Real.log u*Real.exp (-u)+
    (Real.eulerMascheroniConstant-Real.log (s-1))*Real.exp (-u)):=by
  rw [←MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu=>?_
  have hu0:0<u:=hu
  simp only [smul_eq_mul,φ]
  rw [abs_of_pos (div_pos (Real.exp_pos _) hs1),Real.log_exp,
   Real.log_div hu0.ne' hs1.ne',←Real.exp_mul]
  have hcK:Real.exp (u/(s-1))*Real.exp (u/(s-1)*-s)=Real.exp (-u):=by
   rw [←Real.exp_add]
   congr 1
   field_simp [hs1.ne']
   ring
  calc Real.exp (u/(s-1))/(s-1)*
        ((Real.log u-Real.log (s-1)+Real.eulerMascheroniConstant)*
         Real.exp (u/(s-1)*-s))
   =(1/(s-1))*((Real.log u-Real.log (s-1)+Real.eulerMascheroniConstant)*
        (Real.exp (u/(s-1))*Real.exp (u/(s-1)*-s))):=by ring
   _=(1/(s-1))*(Real.log u*Real.exp (-u)+
        (Real.eulerMascheroniConstant-Real.log (s-1))*Real.exp (-u)):=by
        rw [hcK]; ring
 rw [haB]
 have haU:ContinuousOn Real.log (Set.Ioi (0:ℝ)):=
  Real.continuousOn_log.mono fun u hu=>ne_of_gt hu
 have haV:IntegrableOn (fun u:ℝ=>Real.log u*Real.exp (-u)) (Set.Ioi 0):=by
  have h1:IntegrableOn (fun u:ℝ=>u^(-1/2:ℝ)*Real.exp (-u)) (Set.Ioi (0:ℝ)):=by
   have:=Real.GammaIntegral_convergent (s:=1/2) (by norm_num)
   refine this.congr_fun (fun u _=>?_) measurableSet_Ioi
   rw [mul_comm]; norm_num
  have h2:IntegrableOn (fun u:ℝ=>u^(1:ℝ)*Real.exp (-u)) (Set.Ioi (0:ℝ)):=by
   have:=Real.GammaIntegral_convergent (s:=2) (by norm_num)
   refine this.congr_fun (fun u _=>?_) measurableSet_Ioi
   rw [mul_comm]; norm_num
  refine ((h1.const_mul 2).add h2).mono'
   ((haU.mul (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0:0<u:=hu
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  dsimp only [Pi.add_apply]
  have hbE:0≤Real.exp (-u):=(Real.exp_pos _).le
  by_cases hu1:u≤1
  ·have hag: |Real.log u| ≤2*u^(-1/2:ℝ):=by
    rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1)]
    have haE:Real.log (u^(-1/2:ℝ))≤u^(-1/2:ℝ)-1:=
     Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)
    rw [Real.log_rpow hu0] at haE
    linarith
   have hk5:0≤u^(1:ℝ)*Real.exp (-u):=by positivity
   nlinarith
  ·push Not at hu1
   have hag: |Real.log u| ≤u^(1:ℝ):=by
    rw [abs_of_nonneg (Real.log_nonneg hu1.le),Real.rpow_one]
    linarith [Real.log_le_sub_one_of_pos hu0]
   have hmO:0≤2*(u^(-1/2:ℝ)*Real.exp (-u)):=by positivity
   nlinarith
 have ha2:IntegrableOn (fun u:ℝ=>Real.exp (-u)) (Set.Ioi 0):=
  integrableOn_exp_neg_Ioi 0
 rw [MeasureTheory.integral_add haV (ha2.const_mul _),
  MeasureTheory.integral_const_mul,QbG]
 have hiM:∫ u in Set.Ioi (0:ℝ),Real.exp (-u)=1:=integral_exp_neg_Ioi_zero
 rw [hiM]
 ring
private noncomputable def QbJ (a:ℝ) (f:ℝ→ℝ) (s:ℂ):ℂ:=
 ∫ x in Set.Ioi a,(f x:ℂ)*(x:ℂ)^(-s)
private lemma Qbj {δ x:ℝ} (hδ:0<δ) (hx:1≤x):
 Real.log x*x^(-δ)≤1/δ:=by
 have hx0:0<x:=by linarith
 have h1:Real.log (x^δ)≤x^δ-1:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 δ)
 rw [Real.log_rpow hx0] at h1
 have h2:Real.log x≤x^δ/δ:=by
  rw [le_div_iff₀ hδ]
  linarith
 have h3:x^δ*x^(-δ)=1:=by
  rw [←Real.rpow_add hx0,add_neg_cancel,Real.rpow_zero]
 calc Real.log x*x^(-δ)≤(x^δ/δ)*x^(-δ):=
       mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
  _=(x^δ*x^(-δ))/δ:=by ring
  _=1/δ:=by rw [h3]
private lemma Qaw {a:ℝ} (ha:0≤a) (r:ℝ):
 AEStronglyMeasurable (fun x:ℝ=>x^r) (volume.restrict (Set.Ioi a)):=
 (continuousOn_id.rpow_const fun x hx=>
  Or.inl (show x≠0 by linarith [Set.mem_Ioi.mp hx])).aestronglyMeasurable measurableSet_Ioi
private lemma QY {s:ℝ} (hs:1<s):
 IntegrableOn (fun x:ℝ=>(Real.log (Real.log x)+Real.eulerMascheroniConstant)*x^(-s))
  (Set.Ioi 1):=by
 have hs1:0<s-1:=by linarith
 let φ:ℝ→ℝ:=fun u=>Real.exp (u/(s-1))
 have hφ_inj:Set.InjOn φ (Set.Ioi 0):=by
  intro u _ v _ huv
  have h1:=Real.exp_injective huv
  exact (div_left_inj' hs1.ne').mp h1
 have hφ_deriv:∀ u∈Set.Ioi (0:ℝ),
  HasDerivWithinAt φ (Real.exp (u/(s-1))/(s-1)) (Set.Ioi 0) u:=by
  intro u _
  have h1:HasDerivAt (fun t:ℝ=>t/(s-1)) (1/(s-1)) u:=
   (hasDerivAt_id u).div_const (s-1)
  exact (h1.exp.congr_deriv (by rw [mul_one_div])).hasDerivWithinAt
 have hφ_img:φ '' Set.Ioi 0=Set.Ioi 1:=by
  ext x
  simp only [Set.mem_image,Set.mem_Ioi,φ]
  constructor
  ·rintro ⟨u,hu,rfl⟩
   exact Real.one_lt_exp_iff.mpr (div_pos hu hs1)
  ·intro hx
   refine ⟨(s-1)*Real.log x,mul_pos hs1 (Real.log_pos hx),?_⟩
   rw [mul_div_cancel_left₀ _ hs1.ne',Real.exp_log (by linarith)]
 rw [←hφ_img,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
 have haU:ContinuousOn Real.log (Set.Ioi (0:ℝ)):=
  Real.continuousOn_log.mono fun u hu=>ne_of_gt hu
 have haV:IntegrableOn (fun u:ℝ=>Real.log u*Real.exp (-u)) (Set.Ioi 0):=by
  have h1:IntegrableOn (fun u:ℝ=>u^(-1/2:ℝ)*Real.exp (-u)) (Set.Ioi (0:ℝ)):=by
   have:=Real.GammaIntegral_convergent (s:=1/2) (by norm_num)
   refine this.congr_fun (fun u _=>?_) measurableSet_Ioi
   rw [mul_comm]; norm_num
  have h2:IntegrableOn (fun u:ℝ=>u^(1:ℝ)*Real.exp (-u)) (Set.Ioi (0:ℝ)):=by
   have:=Real.GammaIntegral_convergent (s:=2) (by norm_num)
   refine this.congr_fun (fun u _=>?_) measurableSet_Ioi
   rw [mul_comm]; norm_num
  refine ((h1.const_mul 2).add h2).mono'
   ((haU.mul (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0:0<u:=hu
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  dsimp only [Pi.add_apply]
  have hbE:0≤Real.exp (-u):=(Real.exp_pos _).le
  by_cases hu1:u≤1
  ·have hag: |Real.log u| ≤2*u^(-1/2:ℝ):=by
    rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1)]
    have haE:Real.log (u^(-1/2:ℝ))≤u^(-1/2:ℝ)-1:=
     Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)
    rw [Real.log_rpow hu0] at haE
    linarith
   have hk5:0≤u^(1:ℝ)*Real.exp (-u):=by positivity
   nlinarith
  ·push Not at hu1
   have hag: |Real.log u| ≤u^(1:ℝ):=by
    rw [abs_of_nonneg (Real.log_nonneg hu1.le),Real.rpow_one]
    linarith [Real.log_le_sub_one_of_pos hu0]
   have hmO:0≤2*(u^(-1/2:ℝ)*Real.exp (-u)):=by positivity
   nlinarith
 have ha2:IntegrableOn (fun u:ℝ=>Real.exp (-u)) (Set.Ioi 0):=
  integrableOn_exp_neg_Ioi 0
 have hsum:IntegrableOn (fun u:ℝ=>
  (1/(s-1))*(Real.log u*Real.exp (-u)+
   (Real.eulerMascheroniConstant-Real.log (s-1))*Real.exp (-u))) (Set.Ioi 0):=
  (haV.add (ha2.const_mul _)).const_mul _
 refine hsum.congr_fun (fun u hu=>?_) measurableSet_Ioi
 have hu0:0<u:=hu
 simp only [smul_eq_mul,abs_of_pos (div_pos (Real.exp_pos _) hs1),φ]
 rw [Real.log_exp,Real.log_div hu0.ne' hs1.ne',Real.rpow_def_of_pos (Real.exp_pos _),
  Real.log_exp]
 have hcK:Real.exp (u/(s-1))*Real.exp (u/(s-1)*-s)=Real.exp (-u):=by
  rw [←Real.exp_add]
  congr 1
  field_simp [hs1.ne']
  ring
 calc (1/(s-1))*(Real.log u*Real.exp (-u)+
       (Real.eulerMascheroniConstant-Real.log (s-1))*Real.exp (-u))
  =(1/(s-1))*(Real.log u-Real.log (s-1)+Real.eulerMascheroniConstant)*
       Real.exp (-u):=by ring
  _=Real.exp (u/(s-1))/(s-1)*
       ((Real.log u-Real.log (s-1)+Real.eulerMascheroniConstant)*
        Real.exp (u/(s-1)*-s)):=by
       rw [←hcK]; ring
private lemma Qcn (x:ℝ):0≤Qs x:=by
 unfold Qs
 refine Finset.sum_nonneg fun n hn=>?_
 have hn1:1≤n:=(Finset.mem_Icc.mp hn).1
 exact div_nonneg vonMangoldt_nonneg
  (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn1)))
private lemma QcX:Monotone Qs:=by
 intro x y hxy
 unfold Qs
 refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)) ?_
 intro n hn _
 have hn1:1≤n:=(Finset.mem_Icc.mp hn).1
 exact div_nonneg vonMangoldt_nonneg
  (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn1)))
private lemma Qcm {x:ℝ} (hx:1≤x):Qs x≤Real.log x:=by
 have hfl:1≤⌊x⌋₊:=Nat.le_floor (by exact_mod_cast hx : ((1 : ℕ) : ℝ)≤x)
 unfold Qs
 have h1:∑ n∈Icc 1 ⌊x⌋₊,Λ n/((n:ℝ)*Real.log n)≤
  ∑ n∈Icc 2 ⌊x⌋₊,(Real.log (n:ℝ)-Real.log ((n-1:ℕ):ℝ)):=by
  have hY:∑ n∈Icc 1 ⌊x⌋₊,Λ n/((n:ℝ)*Real.log n)=
   ∑ n∈Icc 2 ⌊x⌋₊,Λ n/((n:ℝ)*Real.log n):=by
   symm
   refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1≤2)) ?_
   intro n hn hn2
   have hne:n=1:=by
    simp only [Finset.mem_Icc] at hn hn2
    omega
   subst hne
   simp
  rw [hY]
  refine Finset.sum_le_sum fun n hn=>?_
  have hn2:2≤n:=(Finset.mem_Icc.mp hn).1
  have hE:(0:ℝ)<n:=by positivity
  have hgZ:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (by omega : 1<n))
  have hΛ:Λ n/((n:ℝ)*Real.log n)≤1/(n:ℝ):=by
   rw [div_le_div_iff₀ (mul_pos hE hgZ) hE]
   have hle:Λ n≤Real.log n:=vonMangoldt_le_log
   nlinarith
  have hep:(0:ℝ)<((n-1:ℕ):ℝ):=by
   have:1≤n-1:=by omega
   positivity
  have hcast:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by
   rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have hgL:1/(n:ℝ)≤Real.log (n:ℝ)-Real.log ((n-1:ℕ):ℝ):=by
   have hQ:=Real.log_le_sub_one_of_pos (div_pos hep hE)
   rw [Real.log_div hep.ne' hE.ne'] at hQ
   have hnh:((n-1:ℕ):ℝ)/(n:ℝ)-1=-(1/(n:ℝ)):=by
    rw [hcast]
    field_simp [hE.ne']
    ring
   linarith
  exact le_trans hΛ hgL
 have har:∑ n∈Icc 2 ⌊x⌋₊,(Real.log (n:ℝ)-Real.log ((n-1:ℕ):ℝ))=
  Real.log (⌊x⌋₊:ℝ):=by
  have hqi:∀ m:ℕ,1≤ m→
   ∑ n∈Icc 2 m,(Real.log (n:ℝ)-Real.log ((n-1:ℕ):ℝ))=Real.log (m:ℝ):=by
   intro m hm
   induction m with
   | zero=>omega
   | succ k ih=>
    by_cases hk:k=0
    ·subst hk; simp
    ·have hk1:1≤k:=by omega
     have hdD:Icc 2 (k+1)=insert (k+1) (Icc 2 k):=by
      ext n
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
     rw [hdD,Finset.sum_insert (by simp),ih hk1]
     simp only [Nat.add_sub_cancel]
     ring
  exact hqi ⌊x⌋₊ hfl
 have hj0:(0:ℝ)<(⌊x⌋₊:ℝ):=by positivity
 calc ∑ n∈Icc 1 ⌊x⌋₊,Λ n/((n:ℝ)*Real.log n)
  ≤Real.log (⌊x⌋₊:ℝ):=by linarith
  _≤Real.log x:=Real.log_le_log hj0 (Nat.floor_le (by linarith))
private lemma Qv:Monotone Qc:=by
 intro x y hxy
 unfold Qc
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
  fun _ _ _=>vonMangoldt_nonneg
private lemma Qav {u:ℝ} (hu:1<u):
 IntegrableOn (fun x:ℝ=>Qs x*x^(-u)) (Set.Ioi 1):=by
 set δ:=(u-1)/2 with hδ_def
 have hδ:0<δ:=by linarith
 have hao:IntegrableOn (fun x:ℝ=>(1/δ)*x^(-(1+δ))) (Set.Ioi (1:ℝ)):=
  (integrableOn_Ioi_rpow_of_lt (by linarith : -(1+δ)< -1) (by norm_num : (0 : ℝ)<1)).const_mul _
 refine hao.mono' ((QcX.measurable.aestronglyMeasurable).mul
  (Qaw (by norm_num) (-u))) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
 have hx1:1≤x:=(Set.mem_Ioi.mp hx).le
 have hx0:0<x:=by linarith
 rw [Real.norm_of_nonneg (mul_nonneg (Qcn x) (Real.rpow_nonneg hx0.le _))]
 have hag:Real.log x≤(1/δ)*x^δ:=by
  have:=Qbj hδ hx1
  have hX:=mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hx0.le δ)
  rw [mul_assoc,←Real.rpow_add hx0,neg_add_cancel,Real.rpow_zero,mul_one] at hX
  exact hX
 calc Qs x*x^(-u)
  ≤Real.log x*x^(-u):=
       mul_le_mul_of_nonneg_right (Qcm hx1) (Real.rpow_nonneg hx0.le _)
  _≤((1/δ)*x^δ)*x^(-u):=
       mul_le_mul_of_nonneg_right hag (Real.rpow_nonneg hx0.le _)
  _=(1/δ)*(x^δ*x^(-u)):=by ring
  _=(1/δ)*x^(δ+-u):=by rw [Real.rpow_add hx0]
  _=(1/δ)*x^(-(1+δ)):=by congr 2; linarith
private lemma Qcb {t:ℝ} (ht:1<t):
 QbJ 1 Qs (t:ℂ)=((Real.log (riemannZeta (t:ℂ)).re/(t-1):ℝ):ℂ):=by
 set r:=(t-1)/2 with hhH
 have hhK:0<r:=by linarith
 let aS:ℕ→ℝ:=fun n=>Λ n/((n:ℝ)*Real.log n)
 have hmr:∀ n,0≤aS n:=by
  intro n
  dsimp only [aS]
  by_cases hn:n=0
  ·subst hn; simp
  ·exact div_nonneg vonMangoldt_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1≤n))))
 have hO:(fun n:ℕ=>∑ k∈Icc 1 n,aS k)=O[atTop] fun n:ℕ=>(n:ℝ)^r:=by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1/r,Filter.eventually_atTop.mpr ⟨1,fun n hn=>?_⟩⟩
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
  have ha8:∑ k∈Icc 1 n,aS k=Qs (n:ℝ):=by
   unfold Qs
   simp [aS,Nat.floor_natCast]
  rw [ha8,Real.norm_of_nonneg (Qcn _),
   Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hag:=Qbj hhK hn1
  have hX:=mul_le_mul_of_nonneg_right hag (Real.rpow_nonneg (by linarith : (0 : ℝ)≤n) r)
  rw [mul_assoc,←Real.rpow_add (by linarith : (0 : ℝ)<n),neg_add_cancel,
   Real.rpow_zero,mul_one] at hX
  exact le_trans (Qcm hn1) hX
 have hLS:=LSeries_eq_mul_integral_of_nonneg aS hhK.le (s:=((t-1:ℝ):ℂ))
  (by simpa [hhH] using (by linarith : r<t-1)) hO hmr
 have hkR:LSeries (fun n=>(aS n:ℂ)) ((t-1:ℝ):ℂ)=
  ((Real.log (riemannZeta (t:ℂ)).re:ℝ):ℂ):=by
  rw [log_riemannZeta_eq ht]
  unfold LSeries
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n=>?_
  by_cases hn:n=0
  ·subst hn; simp [LSeries.term]
  ·simp only [LSeries.term,if_neg hn,aS]
   have hE:(0:ℝ)<n:=by positivity
   have hmD:(n:ℝ)*(n:ℝ)^(t-1)=(n:ℝ)^t:=by
    rw [show (n:ℝ)^t=(n:ℝ)^(1+(t-1)) by congr 1; ring,
     Real.rpow_add hE,Real.rpow_one]
   have hbn:((n:ℂ)^((t-1:ℝ):ℂ))=(((n:ℝ)^(t-1):ℝ):ℂ):=by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_cpow hE.le]
   rw [hbn,←Complex.ofReal_div]
   congr 1
   rw [div_div]
   congr 1
   calc ((n:ℝ)*Real.log n)*(n:ℝ)^(t-1)
    =((n:ℝ)*(n:ℝ)^(t-1))*Real.log n:=by ring
    _=(n:ℝ)^t*Real.log n:=by rw [hmD]
 have hjZ:∫ x in Set.Ioi (1:ℝ),(∑ k∈Icc 1 ⌊x⌋₊,(aS k:ℂ))*(x:ℂ)^(-(((t-1:ℝ):ℂ)+1))=
  QbJ 1 Qs (t:ℂ):=by
  unfold QbJ Qs
  refine setIntegral_congr_fun measurableSet_Ioi fun x _=>?_
  have hbE:-(((t-1:ℝ):ℂ)+1)=-(t:ℂ):=by push_cast; ring
  rw [hbE,Complex.ofReal_sum]
 rw [hkR,hjZ] at hLS
 have ht1:((t-1:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (by linarith)
 rw [Complex.ofReal_div]
 exact (eq_div_iff ht1).mpr (by rw [mul_comm]; exact hLS.symm)
private lemma Qbm
 (haa:∀ x:ℝ,3000≤x→
  |(∫ u in (0:ℝ)..x,Qc u)-x^2/2+Real.log (2*Real.pi)*x| ≤
   (3/50:ℝ)*x^((3:ℝ)/2)):
 Tendsto (fun R:ℝ=>(Qc R-R)/(R*Real.log R)) atTop (𝓝 0):=by
 have haq:∀ x:ℝ,4000≤x→ |Qc x-x| ≤4*x^((3:ℝ)/4):=by
  intro x hx
  have hcj:0<x:=by linarith
  set h:ℝ:=x^((3:ℝ)/4) with hhv
  have hda:0<h:=Real.rpow_pos_of_pos hcj _
  have hoX:(4:ℝ)≤x^((1:ℝ)/4):=by
   have hpX:(4:ℝ)^(4:ℝ)≤x:=by norm_num; linarith
   have h1:=Real.rpow_le_rpow (by positivity) hpX (by norm_num : (0 : ℝ)≤1/4)
   rw [←Real.rpow_mul (by norm_num : (0 : ℝ)≤4)] at h1
   norm_num at h1
   exact h1
  have hkW:4*h≤x:=by
   calc 4*h≤x^((1:ℝ)/4)*x^((3:ℝ)/4):=
         mul_le_mul_of_nonneg_right hoX hda.le
    _=x^((1:ℝ)/4+3/4):=(Real.rpow_add hcj _ _).symm
    _=x:=by norm_num
  have hj8:3000≤x-h:=by linarith
  have hkh:3000≤x+h:=by linarith
  have hjR:x+h≤2*x:=by linarith
  have hjy:h*h=x^((3:ℝ)/2):=by
   rw [hhv,←Real.rpow_add hcj]
   norm_num
  have hcD:0<Real.log (2*Real.pi):=
   Real.log_pos (by linarith [Real.pi_gt_three])
  have hcR:Real.log (2*Real.pi)≤2:=by
   have hei:2*Real.pi≤Real.exp 2:=by
    have hpi:Real.pi<3.15:=Real.pi_lt_d2
    have he2:7<Real.exp 2:=by
     have h1:(2.71:ℝ)<Real.exp 1:=by linarith [Real.exp_one_gt_d9]
     have h2:Real.exp 2=Real.exp 1*Real.exp 1:=by
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
     nlinarith
    linarith
   exact (Real.log_le_iff_le_exp (by positivity)).mpr hei
  have hfV:((2:ℝ)^((3:ℝ)/2))≤3:=by
   have hsq:((2:ℝ)^((3:ℝ)/2))^(2:ℕ)=8:=by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0 : ℝ)≤2)]
    norm_num
   nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ)≤2) ((3 : ℝ)/2)]
  have hhW:(x+h)^((3:ℝ)/2)≤3*x^((3:ℝ)/2):=by
   calc (x+h)^((3:ℝ)/2)≤(2*x)^((3:ℝ)/2):=
         Real.rpow_le_rpow (by linarith) hjR (by norm_num)
    _=(2:ℝ)^((3:ℝ)/2)*x^((3:ℝ)/2):=
         Real.mul_rpow (by norm_num) hcj.le
    _≤3*x^((3:ℝ)/2):=
         mul_le_mul_of_nonneg_right hfV (Real.rpow_nonneg hcj.le _)
  have hip:(x-h)^((3:ℝ)/2)≤x^((3:ℝ)/2):=
   Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h1:=abs_le.mp (haa x (by linarith))
  have h2:=abs_le.mp (haa (x+h) hkh)
  have h3:=abs_le.mp (haa (x-h) hj8)
  have hqF:h*Qc x≤(∫ u in (0:ℝ)..(x+h),Qc u)-∫ u in (0:ℝ)..x,Qc u:=by
   have hY:=intervalIntegral.integral_add_adjacent_intervals
    (Qv.intervalIntegrable (μ:=volume) (a:=0) (b:=x))
    (Qv.intervalIntegrable (μ:=volume) (a:=x) (b:=x+h))
   have hai:∫ u in x..(x+h),Qc x≤∫ u in x..(x+h),Qc u:=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
     (Qv.intervalIntegrable (μ:=volume)) (fun u hu=>Qv hu.1)
   rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at hai
   linarith
  have hq0:(∫ u in (0:ℝ)..x,Qc u)-∫ u in (0:ℝ)..(x-h),Qc u≤h*Qc x:=by
   have hY:=intervalIntegral.integral_add_adjacent_intervals
    (Qv.intervalIntegrable (μ:=volume) (a:=0) (b:=x-h))
    (Qv.intervalIntegrable (μ:=volume) (a:=x-h) (b:=x))
   have hai:∫ u in (x-h)..x,Qc u≤∫ u in (x-h)..x,Qc x:=
    intervalIntegral.integral_mono_on (by linarith) (Qv.intervalIntegrable (μ:=volume))
     intervalIntegrable_const (fun u hu=>Qv hu.2)
   rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at hai
   linarith
  have hgG:1≤h:=by
   have h1':(1:ℝ)^((3:ℝ)/4)≤x^((3:ℝ)/4):=
    Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
   simpa [hhv] using h1'
  have hup:Qc x-x≤4*h:=by
   have hX:h*(Qc x-x)≤h*(4*h):=by
    nlinarith [h1.1,h2.2,hhW,hjy,hcD]
   exact le_of_mul_le_mul_left hX hda
  have hlo:-(4*h)≤Qc x-x:=by
   have hX:h*(-(4*h))≤h*(Qc x-x):=by
    nlinarith [h1.2,h3.1,hip,hjy,hcR,hgG]
   exact le_of_mul_le_mul_left hX hda
  exact abs_le.mpr ⟨hlo,hup⟩
 refine squeeze_zero_norm' (a:=fun R:ℝ=>4*R^(-(1:ℝ)/4)) ?_ ?_
 ·filter_upwards [Filter.eventually_ge_atTop (4000:ℝ)] with R hR
  have hc9:0<R:=by linarith
  have hiE:1≤Real.log R:=by
   have he:Real.exp 1≤R:=by linarith [Real.exp_one_lt_d9]
   exact (Real.le_log_iff_exp_le hc9).mpr he
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hc9,abs_of_pos (by linarith : 0<Real.log R)]
  have h1: |Qc R-R| /(R*Real.log R)≤4*R^((3:ℝ)/4)/R:=by
   calc |Qc R-R| /(R*Real.log R)
    ≤(4*R^((3:ℝ)/4))/(R*Real.log R):=
         div_le_div_of_nonneg_right (haq R hR) (by positivity)
    _≤(4*R^((3:ℝ)/4))/(R*1):=
         div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hiE hc9.le)
    _=4*R^((3:ℝ)/4)/R:=by ring
  refine h1.trans_eq ?_
  rw [mul_div_assoc,←Real.rpow_sub_one hc9.ne']
  congr 2; norm_num
 ·have h0:Tendsto (fun R:ℝ=>R^(-(1:ℝ)/4)) atTop (𝓝 0):=
   tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<1/4) |>fun h=>by
    simpa [neg_div] using h
  simpa using h0.const_mul 4
private lemma QaG {a b:ℝ} (ha:1<a) (hab:a≤b):
 ∫ u in a..b,(Real.log u+1)/(u^2*Real.log u^2)=
  1/(a*Real.log a)-1/(b*Real.log b):=by
 have hJ:∀ u∈Set.uIcc a b,
  HasDerivAt (fun t:ℝ=>-(1/(t*Real.log t)))
   ((Real.log u+1)/(u^2*Real.log u^2)) u:=by
  intro u hu
  rw [Set.uIcc_of_le hab] at hu
  have hu1:1<u:=lt_of_lt_of_le ha hu.1
  have hu0:u≠0:=by linarith
  have hcA:Real.log u≠0:=(Real.log_pos hu1).ne'
  have hX:HasDerivAt (fun t:ℝ=>t*Real.log t) (1*Real.log u+u*u⁻¹) u:=
   (hasDerivAt_id u).mul (Real.hasDerivAt_log hu0)
  have haE:=(hX.inv (mul_ne_zero hu0 hcA)).neg
  refine haE.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t=>by simp [one_div]) |>.congr_deriv ?_
  field_simp [hu0,hcA]
 have hak:ContinuousOn (fun u:ℝ=>(Real.log u+1)/(u^2*Real.log u^2)) (Set.uIcc a b):=by
  rw [Set.uIcc_of_le hab]
  refine ContinuousOn.div
   ((Real.continuousOn_log.mono fun u hu=>ne_of_gt (by linarith [hu.1])).add continuousOn_const)
   ((continuousOn_pow 2).mul ((Real.continuousOn_log.mono fun u hu=>ne_of_gt (by linarith [hu.1])).pow 2))
   (fun u hu=>mul_ne_zero (pow_ne_zero 2 (by linarith [hu.1]))
    (pow_ne_zero 2 (Real.log_pos (lt_of_lt_of_le ha hu.1)).ne'))
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hJ (hak.intervalIntegrable)]
 ring
private lemma QcU {R:ℝ} (hR:2≤R):
 Qs R-Qs 2=
  Qc R/(R*Real.log R)-Qc 2/(2*Real.log 2)+
   ∫ u in (2:ℝ)..R,Qc u*((Real.log u+1)/(u^2*Real.log u^2)):=by
 set N:ℕ:=⌊R⌋₊ with hhe
 have hN2:2≤N:=Nat.le_floor hR
 have hNR:(N:ℝ)≤R:=Nat.floor_le (by linarith)
 have hoI:R<(N:ℝ)+1:=Nat.lt_floor_add_one R
 have hbA:∀ a b:ℝ,2≤a→a≤b→
  IntervalIntegrable (fun u:ℝ=>Qc u*((Real.log u+1)/(u^2*Real.log u^2))) volume a b:=by
  intro a b ha hab
  have hak:ContinuousOn (fun u:ℝ=>(Real.log u+1)/(u^2*Real.log u^2)) (Set.uIcc a b):=by
   rw [Set.uIcc_of_le hab]
   refine ContinuousOn.div
    ((Real.continuousOn_log.mono fun u hu=>ne_of_gt (by linarith [hu.1])).add continuousOn_const)
    ((continuousOn_pow 2).mul ((Real.continuousOn_log.mono fun u hu=>ne_of_gt (by linarith [hu.1])).pow 2))
    (fun u hu=>mul_ne_zero (pow_ne_zero 2 (by linarith [hu.1]))
     (pow_ne_zero 2 (Real.log_pos (by linarith [hu.1])).ne'))
  exact Qv.intervalIntegrable.mul_continuousOn hak
 have hct:∀ k:ℕ,2≤k→
  ∫ u in (k:ℝ)..((k+1:ℕ):ℝ),
   Qc u*((Real.log u+1)/(u^2*Real.log u^2))=
  Qc (k:ℝ)*(1/((k:ℝ)*Real.log k)-1/(((k+1:ℕ):ℝ)*Real.log ((k+1:ℕ):ℝ))):=by
  intro k hk
  have hd0:(k:ℝ)≤((k+1:ℕ):ℝ):=by exact_mod_cast Nat.le_succ k
  have haB:∫ u in (k:ℝ)..((k+1:ℕ):ℝ),
   Qc u*((Real.log u+1)/(u^2*Real.log u^2))=
   ∫ u in (k:ℝ)..((k+1:ℕ):ℝ),
    Qc (k:ℝ)*((Real.log u+1)/(u^2*Real.log u^2)):=by
   refine intervalIntegral.integral_congr_ae ?_
   have hne:∀ᵐ u ∂volume,u≠((k+1:ℕ):ℝ):=by
    simp [ae_iff]
   filter_upwards [hne] with u hu haw
   rw [Set.uIoc_of_le hd0] at haw
   have hfl:⌊u⌋₊=k:=by
    rw [Nat.floor_eq_iff (by linarith [haw.1,(by exact_mod_cast hk : (2 : ℝ)≤k)])]
    refine ⟨haw.1.le,?_⟩
    push_cast at haw hu
    exact lt_of_le_of_ne haw.2 hu
   simp only [Qc,hfl,Nat.floor_natCast]
  rw [haB,intervalIntegral.integral_const_mul,
   QaG (by exact_mod_cast (by omega : 1<k)) hd0]
 have hbX:∫ u in (N:ℝ)..R,
  Qc u*((Real.log u+1)/(u^2*Real.log u^2))=
  Qc (N:ℝ)*(1/((N:ℝ)*Real.log N)-1/(R*Real.log R)):=by
  have haB:∫ u in (N:ℝ)..R,
   Qc u*((Real.log u+1)/(u^2*Real.log u^2))=
   ∫ u in (N:ℝ)..R,
    Qc (N:ℝ)*((Real.log u+1)/(u^2*Real.log u^2)):=by
   refine intervalIntegral.integral_congr_ae ?_
   filter_upwards with u haw
   rw [Set.uIoc_of_le hNR] at haw
   have hfl:⌊u⌋₊=N:=by
    rw [Nat.floor_eq_iff (by linarith [haw.1,(by exact_mod_cast hN2 : (2 : ℝ)≤N)])]
    exact ⟨haw.1.le,lt_of_le_of_lt haw.2 hoI⟩
   simp only [Qc,hfl,Nat.floor_natCast]
  rw [haB,intervalIntegral.integral_const_mul,
   QaG (by exact_mod_cast (by omega : 1<N)) hNR]
 have hfG:∫ u in (2:ℝ)..R,
  Qc u*((Real.log u+1)/(u^2*Real.log u^2))=
  (∑ k∈Ico 2 N,∫ u in (k:ℝ)..((k+1:ℕ):ℝ),
   Qc u*((Real.log u+1)/(u^2*Real.log u^2)))+
  ∫ u in (N:ℝ)..R,Qc u*((Real.log u+1)/(u^2*Real.log u^2)):=by
  have h1:=intervalIntegral.integral_add_adjacent_intervals
   (hbA 2 N (by norm_num) (by exact_mod_cast hN2))
   (hbA N R (by exact_mod_cast hN2) hNR)
  rw [←h1]
  congr 1
  have hsum:∀ n:ℕ,2≤n→∫ u in (2:ℝ)..(n:ℝ),
   Qc u*((Real.log u+1)/(u^2*Real.log u^2))=
   ∑ k∈Ico 2 n,∫ u in (k:ℝ)..((k+1:ℕ):ℝ),
    Qc u*((Real.log u+1)/(u^2*Real.log u^2)):=by
   intro n hn
   induction n,hn using Nat.le_induction with
   | base=>simp
   | succ m hm ih=>
    rw [Finset.sum_Ico_succ_top hm,←ih]
    exact (intervalIntegral.integral_add_adjacent_intervals
     (hbA 2 m (by norm_num) (by exact_mod_cast hm))
     (hbA m (m+1:ℕ) (by exact_mod_cast hm) (by exact_mod_cast Nat.le_succ m))).symm
  exact hsum N hN2
 rw [hfG,hbX]
 have hhc:∑ k∈Ico 2 N,
  ∫ u in (k:ℝ)..((k+1:ℕ):ℝ),
   Qc u*((Real.log u+1)/(u^2*Real.log u^2))=
  ∑ k∈Ico 2 N,
   Qc (k:ℝ)*(1/((k:ℝ)*Real.log k)-1/(((k+1:ℕ):ℝ)*Real.log ((k+1:ℕ):ℝ))):=
  Finset.sum_congr rfl fun k hk=>hct k (Finset.mem_Ico.mp hk).1
 rw [hhc]
 have hkl:Qc R=Qc (N:ℝ):=by
  simp only [Qc,hhe,Nat.floor_natCast]
 have har:∀ n:ℕ,2≤n→(∑ k∈Ico 2 n,
  Qc (k:ℝ)*(1/((k:ℝ)*Real.log k)-1/(((k+1:ℕ):ℝ)*Real.log ((k+1:ℕ):ℝ))))=
  Qc (2:ℝ)/(2*Real.log 2)-Qc (n:ℝ)/((n:ℝ)*Real.log n)+
   ∑ k∈Ico 2 n,Λ (k+1)/(((k+1:ℕ):ℝ)*Real.log ((k+1:ℕ):ℝ)):=by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base=>simp
  | succ m hm ih=>
   rw [Finset.sum_Ico_succ_top hm,Finset.sum_Ico_succ_top hm,ih]
   have hac:Qc ((m+1:ℕ):ℝ)-Qc (m:ℝ)=Λ (m+1):=by
    simp only [Qc,Nat.floor_natCast]
    have hdD:Icc 1 (m+1)=insert (m+1) (Icc 1 m):=by
     ext j; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    rw [hdD,Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
   have h1:Qc ((m+1:ℕ):ℝ)=Qc (m:ℝ)+Λ (m+1):=by linarith
   rw [h1]
   ring
 rw [har N hN2,hkl]
 have hef:Qs R-Qs 2=
  ∑ k∈Ico 2 N,Λ (k+1)/(((k+1:ℕ):ℝ)*Real.log ((k+1:ℕ):ℝ)):=by
  have hS2:Qs 2=∑ n∈Icc 1 2,Λ n/((n:ℝ)*Real.log n):=by
   simp [Qs]
  have hSR:Qs R=∑ n∈Icc 1 N,Λ n/((n:ℝ)*Real.log n):=by
   simp [Qs,hhe]
  rw [hSR,hS2]
  have hc6:Disjoint (Icc 1 2) (Icc 3 N):=by
   rw [Finset.disjoint_left]; intro j hj1 hj2
   simp only [Finset.mem_Icc] at hj1 hj2; omega
  have hbi:Icc 1 N=Icc 1 2∪Icc 3 N:=by
   ext j; simp only [Finset.mem_Icc,Finset.mem_union]; omega
  rw [hbi,Finset.sum_union hc6,add_sub_cancel_left]
  refine Finset.sum_bij (fun n _=>n-1) ?_ ?_ ?_ ?_
  ·intro n hn; simp only [Finset.mem_Icc,Finset.mem_Ico] at hn ⊢; omega
  ·intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
  ·intro k hk; refine ⟨k+1,?_,by omega⟩
   simp only [Finset.mem_Ico,Finset.mem_Icc] at hk ⊢; omega
  ·intro n hn
   simp only [Finset.mem_Icc] at hn
   have hne:n-1+1=n:=by omega
   simp [hne]
 rw [hef]
 ring
private lemma QbI {R:ℝ} (hR:2≤R):
 Real.log (Real.log R)-Real.log (Real.log 2)=
  1/Real.log R-1/Real.log 2+
   ∫ u in (2:ℝ)..R,(Real.log u+1)/(u*Real.log u^2):=by
 have hJ:∀ u∈Set.uIcc (2:ℝ) R,
  HasDerivAt (fun t:ℝ=>Real.log (Real.log t)-1/Real.log t)
   ((Real.log u+1)/(u*Real.log u^2)) u:=by
  intro u hu
  rw [Set.uIcc_of_le hR] at hu
  have hu1:1<u:=by linarith [hu.1]
  have hu0:u≠0:=by linarith
  have hcA:Real.log u≠0:=(Real.log_pos hu1).ne'
  have h1:HasDerivAt (fun t:ℝ=>Real.log (Real.log t)) (u⁻¹/Real.log u) u:=by
   have:=(Real.hasDerivAt_log hcA).comp u (Real.hasDerivAt_log hu0)
   exact this.congr_deriv (by ring)
  have h2:HasDerivAt (fun t:ℝ=>1/Real.log t) (-(u⁻¹/Real.log u^2)) u:=by
   have:=(Real.hasDerivAt_log hu0).inv hcA
   exact (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t=>by simp [one_div])).congr_deriv (by ring)
  refine (h1.sub h2).congr_deriv ?_
  field_simp [hu0,hcA]
  ring
 have hak:ContinuousOn (fun u:ℝ=>(Real.log u+1)/(u*Real.log u^2)) (Set.uIcc 2 R):=by
  rw [Set.uIcc_of_le hR]
  refine ContinuousOn.div
   ((Real.continuousOn_log.mono fun u hu=>ne_of_gt (by linarith [hu.1])).add continuousOn_const)
   (continuousOn_id.mul ((Real.continuousOn_log.mono fun u hu=>ne_of_gt (by linarith [hu.1])).pow 2))
   (fun u hu=>mul_ne_zero (by linarith [hu.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [hu.1])).ne'))
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hJ hak.intervalIntegrable]
 ring
private lemma Qbz
 {c:ℝ} (hc:Tendsto (fun R:ℝ=>Qs R-Real.log (Real.log R)) atTop (𝓝 c)):
 c=Real.eulerMascheroniConstant:=by
 by_contra hne
 set ε:ℝ:= |c-Real.eulerMascheroniConstant| /2 with hε_def
 have hε_pos:0<ε:=by positivity
 rw [Metric.tendsto_atTop] at hc
 obtain ⟨M₀,hM₀⟩:=hc (ε/2) (by linarith)
 set M:ℝ:=max M₀ 2 with hro
 have hM2:2≤M:=le_max_right _ _
 have hM1:1<M:=by linarith
 have hit:∀ x:ℝ,M≤x→ |Qs x-Real.log (Real.log x)-c| ≤ε/2:=by
  intro x hx
  have hlt:=hM₀ x (le_trans (le_max_left _ _) hx)
  rw [Real.dist_eq] at hlt
  exact hlt.le
 let g:ℝ→ℝ:=fun x=>Qs x-Real.log (Real.log x)-c
 have hmx:IntegrableOn g (Set.Ioc 1 M):=by
  have hbQ:IntegrableOn (fun x:ℝ=>g x*x^(-(2:ℝ))) (Set.Ioc 1 M):=by
   have hS:IntegrableOn (fun x:ℝ=>Qs x*x^(-(2:ℝ))) (Set.Ioc 1 M):=
    (Qav (by norm_num : (1 : ℝ)<2)).mono_set Set.Ioc_subset_Ioi_self
   have hL:IntegrableOn (fun x:ℝ=>(Real.log (Real.log x)+Real.eulerMascheroniConstant)*x^(-(2:ℝ))) (Set.Ioc 1 M):=
    (QY (by norm_num : (1 : ℝ)<2)).mono_set Set.Ioc_subset_Ioi_self
   have hC:IntegrableOn (fun x:ℝ=>(Real.eulerMascheroniConstant-c)*x^(-(2:ℝ))) (Set.Ioc 1 M):=
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ)< -1) (by norm_num : (0 : ℝ)<1)).mono_set
     Set.Ioc_subset_Ioi_self).const_mul (Real.eulerMascheroniConstant-c)
   refine ((hS.sub hL).add hC).congr_fun (fun x _=>?_) measurableSet_Ioc
   dsimp only [Pi.add_apply,Pi.sub_apply,g]
   ring
  have haz:AEStronglyMeasurable g (volume.restrict (Set.Ioc 1 M)):=by
   have hX:=hbQ.aestronglyMeasurable.mul
    ((Qaw (by norm_num : (0 : ℝ)≤1) 2).mono_measure
     (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
   refine hX.congr ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
   have hx0:0<x:=by linarith [hx.1]
   dsimp only [Pi.mul_apply]
   rw [mul_assoc,←Real.rpow_add hx0,neg_add_cancel,Real.rpow_zero,mul_one]
  refine (hbQ.norm.const_mul (M^2)).mono' haz ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0:0<x:=by linarith [hx.1]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx0 _),
   Real.rpow_neg hx0.le,Real.rpow_two]
  have h1:(1:ℝ)≤M^2*(x^2)⁻¹:=by
   rw [←div_eq_mul_inv,one_le_div (by positivity)]
   nlinarith [hx.2]
  calc |g x| =1* |g x| :=(one_mul _).symm
   _≤(M^2*(x^2)⁻¹)* |g x| :=mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
   _=M^2*(|g x| *(x^2)⁻¹):=by ring
 set C_M:ℝ:=∫ x in Set.Ioc (1:ℝ) M, |g x| with hq4
 have hk8:0≤C_M:=integral_nonneg fun _=>abs_nonneg _
 have hdl:ContinuousAt (fun t:ℝ=>Real.log (riemannZeta₁ (t:ℂ)).re) 1:=by
  have h1:ContinuousAt (fun t:ℝ=>(riemannZeta₁ (t:ℂ)).re) 1:=
   Complex.continuous_re.continuousAt.comp
    (differentiable_riemannZeta₁.continuous.continuousAt.comp Complex.continuous_ofReal.continuousAt)
  have hbY:(riemannZeta₁ ((1:ℝ):ℂ)).re=1:=by simp
  exact (Real.continuousAt_log (by rw [hbY]; norm_num)).comp h1
 have he4:Tendsto (fun t:ℝ=>Real.log (riemannZeta₁ (t:ℂ)).re) (𝓝 (1:ℝ)) (𝓝 0):=by
  have hbY:Real.log (riemannZeta₁ ((1:ℝ):ℂ)).re=0:=by simp
  simpa [hbY] using hdl.tendsto
 rw [Metric.tendsto_nhds_nhds] at he4
 obtain ⟨δ,hδ_pos,hδ⟩:=he4 (ε/4) (by linarith)
 set t:ℝ:=1+min (δ/2) (min 1 (ε/(4*(C_M+1)))) with hrh
 have ht1:1<t:=by
  have hpS:0< min (δ/2) (min 1 (ε/(4*(C_M+1)))):=
   lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  linarith
 have hau:0<t-1:=by linarith
 have hjP: |t-1| <δ:=by
  rw [abs_of_pos hau]
  have:t-1≤δ/2:=by linarith [min_le_left (δ/2) (min 1 (ε/(4*(C_M+1))))]
  linarith
 have hps: |Real.log (riemannZeta₁ (t:ℂ)).re| <ε/4:=by
  have h:=hδ (by simpa [Real.dist_eq] using hjP)
  simpa [Real.dist_eq] using h
 have hra:(t-1)*C_M<ε/4:=by
  have hle:t-1≤ε/(4*(C_M+1)):=by
   have h1:=min_le_right (δ/2) (min 1 (ε/(4*(C_M+1))))
   have h2:=min_le_right 1 (ε/(4*(C_M+1)))
   linarith
  calc (t-1)*C_M≤(ε/(4*(C_M+1)))*C_M:=mul_le_mul_of_nonneg_right hle hk8
   _<(ε/(4*(C_M+1)))*(C_M+1):=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
   _=ε/4:=by field_simp
 have hml:∫ x in Set.Ioi (1:ℝ),Qs x*x^(-t)=
  Real.log (riemannZeta (t:ℂ)).re/(t-1):=by
  have h1:=congrArg Complex.re (Qcb ht1)
  simp only [Complex.ofReal_re] at h1
  rw [←h1]
  unfold QbJ
  have haB:∫ x in Set.Ioi (1:ℝ),(Qs x:ℂ)*(x:ℂ)^(-(t:ℂ))=
   ((∫ x in Set.Ioi (1:ℝ),Qs x*x^(-t):ℝ):ℂ):=by
   have h1':∫ x in Set.Ioi (1:ℝ),((Qs x*x^(-t):ℝ):ℂ)=
    ((∫ x in Set.Ioi (1:ℝ),Qs x*x^(-t):ℝ):ℂ):=integral_ofReal
   rw [←h1']
   refine setIntegral_congr_fun measurableSet_Ioi fun x hx=>?_
   have hx0:0≤x:=by linarith [Set.mem_Ioi.mp hx]
   rw [←Complex.ofReal_neg,←Complex.ofReal_cpow hx0,Complex.ofReal_mul]
  rw [haB,Complex.ofReal_re]
 have hlc:=Qby ht1
 have hlP:(t-1)*∫ x in Set.Ioi (1:ℝ),
  (Qs x-Real.log (Real.log x)-Real.eulerMascheroniConstant)*x^(-t)=
  Real.log (riemannZeta₁ (t:ℂ)).re:=by
  have hQ:=integral_sub (Qav ht1) (QY ht1)
  have heq:∫ x in Set.Ioi (1:ℝ),
   (Qs x-Real.log (Real.log x)-Real.eulerMascheroniConstant)*x^(-t)=
   (∫ x in Set.Ioi (1:ℝ),Qs x*x^(-t))-
   ∫ x in Set.Ioi (1:ℝ),(Real.log (Real.log x)+Real.eulerMascheroniConstant)*x^(-t):=by
   rw [←hQ]
   refine setIntegral_congr_fun measurableSet_Ioi fun x _=>by ring
  rw [heq,hml,hlc]
  have hζ1_re:(riemannZeta₁ (t:ℂ)).re=(t-1)*(riemannZeta (t:ℂ)).re:=by
   have hX:=riemannZeta_eq_inv_sub_mul (show (t:ℂ)≠1 by exact_mod_cast ht1.ne')
   have hbz:(t:ℂ)-1≠0:=sub_ne_zero.mpr (by exact_mod_cast ht1.ne')
   have hpy:riemannZeta₁ (t:ℂ)=((t:ℂ)-1)*riemannZeta (t:ℂ):=by
    rw [hX,←mul_assoc,mul_inv_cancel₀ hbz,one_mul]
   rw [hpy,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.one_re,
    Complex.sub_im,Complex.ofReal_im,Complex.one_im,QaA]
   ring
  have hζ1_pos:0<(riemannZeta₁ (t:ℂ)).re:=Qbv (by linarith)
  have hζ_pos:0<(riemannZeta (t:ℂ)).re:=by nlinarith
  rw [hζ1_re,Real.log_mul hau.ne' hζ_pos.ne']
  field_simp [hau.ne']
  ring
 have hdb:IntegrableOn (fun x:ℝ=>(c-Real.eulerMascheroniConstant)*x^(-t)) (Set.Ioi 1):=
  (integrableOn_Ioi_rpow_of_lt (by linarith : -t< -1) (by norm_num : (0 : ℝ)<1)).const_mul _
 have hbt:IntegrableOn (fun x:ℝ=>g x*x^(-t)) (Set.Ioi 1):=by
  have hF:=(Qav ht1).sub (QY ht1)
  refine (hF.sub hdb).congr_fun (fun x _=>?_) measurableSet_Ioi
  dsimp only [Pi.sub_apply,g]
  ring
 have hh7:∫ x in Set.Ioi (1:ℝ),
  (Qs x-Real.log (Real.log x)-Real.eulerMascheroniConstant)*x^(-t)=
  (∫ x in Set.Ioi (1:ℝ),g x*x^(-t))+
  ∫ x in Set.Ioi (1:ℝ),(c-Real.eulerMascheroniConstant)*x^(-t):=by
  rw [←integral_add hbt hdb]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _=>by dsimp only [g]; ring
 have hgl:(t-1)*∫ x in Set.Ioi (1:ℝ),(c-Real.eulerMascheroniConstant)*x^(-t)=
  c-Real.eulerMascheroniConstant:=by
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -t< -1) (by norm_num : (0 : ℝ)<1)]
  rw [Real.one_rpow]
  have h1t:(1:ℝ)-t≠0:=by linarith
  have hpb:-t+1≠0:=by linarith
  field_simp [hau.ne',h1t,hpb]
  ring
 have hiP:∫ x in Set.Ioi (1:ℝ),g x*x^(-t)=
  (∫ x in Set.Ioc (1:ℝ) M,g x*x^(-t))+∫ x in Set.Ioi M,g x*x^(-t):=by
  rw [←Set.Ioc_union_Ioi_eq_Ioi hM1.le,
   setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hbt.mono_set Set.Ioc_subset_Ioi_self) (hbt.mono_set (Set.Ioi_subset_Ioi hM1.le))]
 have hgX: |∫ x in Set.Ioc (1:ℝ) M,g x*x^(-t)| ≤C_M:=by
  calc |∫ x in Set.Ioc (1:ℝ) M,g x*x^(-t)|
   ≤∫ x in Set.Ioc (1:ℝ) M, |g x*x^(-t)| :=by
        rw [←Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans_eq
         (setIntegral_congr_fun measurableSet_Ioc fun _ _=>Real.norm_eq_abs _)
   _≤∫ x in Set.Ioc (1:ℝ) M, |g x| :=by
        refine setIntegral_mono_on (hbt.mono_set Set.Ioc_subset_Ioi_self).norm hmx.norm
         measurableSet_Ioc fun x hx=>?_
        have hx1:1≤x:=hx.1.le
        have haR:x^(-t)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
        rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
        nlinarith [abs_nonneg (g x)]
 have hgR:(t-1)* |∫ x in Set.Ioi M,g x*x^(-t)| ≤ε/2:=by
  have hcI:IntegrableOn (fun x:ℝ=>(ε/2)*x^(-t)) (Set.Ioi M):=
   (integrableOn_Ioi_rpow_of_lt (by linarith : -t< -1) (by linarith : (0 : ℝ)<M)).const_mul _
  have h1: |∫ x in Set.Ioi M,g x*x^(-t)| ≤∫ x in Set.Ioi M,(ε/2)*x^(-t):=by
   calc |∫ x in Set.Ioi M,g x*x^(-t)|
    ≤∫ x in Set.Ioi M, |g x*x^(-t)| :=by
         rw [←Real.norm_eq_abs]
         exact (norm_integral_le_integral_norm _).trans_eq
          (setIntegral_congr_fun measurableSet_Ioi fun _ _=>Real.norm_eq_abs _)
    _≤∫ x in Set.Ioi M,(ε/2)*x^(-t):=by
         refine setIntegral_mono_on (hbt.mono_set (Set.Ioi_subset_Ioi hM1.le)).norm hcI
          measurableSet_Ioi fun x hx=>?_
         rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp hx]) _)]
         exact mul_le_mul_of_nonneg_right (hit x (Set.mem_Ioi.mp hx).le)
          (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _)
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -t< -1) (by linarith : (0 : ℝ)<M)] at h1
  have hoQ:M^(-t+1)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hM1.le (by linarith)
  have h2:(t-1)*((ε/2)*(-M^(-t+1)/(-t+1)))=(ε/2)*M^(-t+1):=by
   have hpu:-t+1≠0:=by linarith
   field_simp [hpu]
   ring
  calc (t-1)* |∫ x in Set.Ioi M,g x*x^(-t)|
   ≤(t-1)*((ε/2)*(-M^(-t+1)/(-t+1))):=
        mul_le_mul_of_nonneg_left h1 hau.le
   _=(ε/2)*M^(-t+1):=h2
   _≤(ε/2)*1:=mul_le_mul_of_nonneg_left hoQ (by positivity)
   _=ε/2:=mul_one _
 have hjj:c-Real.eulerMascheroniConstant=
  Real.log (riemannZeta₁ (t:ℂ)).re-(t-1)*∫ x in Set.Ioi (1:ℝ),g x*x^(-t):=by
  rw [hh7,mul_add,hgl] at hlP
  linarith
 have hgI: |c-Real.eulerMascheroniConstant| <ε:=by
  rw [hjj]
  have haO: |Real.log (riemannZeta₁ (t:ℂ)).re-(t-1)*∫ x in Set.Ioi (1:ℝ),g x*x^(-t)| ≤
   |Real.log (riemannZeta₁ (t:ℂ)).re| +(t-1)* |∫ x in Set.Ioi (1:ℝ),g x*x^(-t)| :=by
   have h1:=abs_sub (Real.log (riemannZeta₁ (t:ℂ)).re)
    ((t-1)*∫ x in Set.Ioi (1:ℝ),g x*x^(-t))
   rw [abs_mul,abs_of_pos hau] at h1
   exact h1
  have hjm: |∫ x in Set.Ioi (1:ℝ),g x*x^(-t)| ≤
   |∫ x in Set.Ioc (1:ℝ) M,g x*x^(-t)| + |∫ x in Set.Ioi M,g x*x^(-t)| :=by
   rw [hiP]
   exact abs_add_le _ _
  have hnK:(t-1)* |∫ x in Set.Ioi (1:ℝ),g x*x^(-t)| ≤(t-1)*C_M+ε/2:=by
   calc (t-1)* |∫ x in Set.Ioi (1:ℝ),g x*x^(-t)|
    ≤(t-1)*(|∫ x in Set.Ioc (1:ℝ) M,g x*x^(-t)| + |∫ x in Set.Ioi M,g x*x^(-t)|):=
         mul_le_mul_of_nonneg_left hjm hau.le
    _=(t-1)* |∫ x in Set.Ioc (1:ℝ) M,g x*x^(-t)| +
         (t-1)* |∫ x in Set.Ioi M,g x*x^(-t)| :=mul_add _ _ _
    _≤(t-1)*C_M+ε/2:=add_le_add (mul_le_mul_of_nonneg_left hgX hau.le) hgR
  linarith
 linarith [hε_def]
theorem Qcg
 (haa:∀ x:ℝ,3000≤x→
  |(∫ u in (0:ℝ)..x,Qc u)-x^2/2+Real.log (2*Real.pi)*x| ≤
   (3/50:ℝ)*x^((3:ℝ)/2))
 (hint:∀ x:ℝ,1≤x→IntegrableOn (fun u=>(Qc u-u)/u^2) (Set.Ioi x)):
 Tendsto (fun R:ℝ=>Qs R-Real.log (Real.log R)) atTop
  (𝓝 Real.eulerMascheroniConstant):=by
 have hbk:0<Real.log 2:=Real.log_pos (by norm_num)
 let K:ℝ→ℝ:=fun u=>(Real.log u+1)/Real.log u^2
 have hkE:ContinuousOn K (Set.Ioi (2:ℝ)):=by
  refine ContinuousOn.div
   ((Real.continuousOn_log.mono fun u hu=>ne_of_gt (by linarith [Set.mem_Ioi.mp hu])).add continuousOn_const)
   ((Real.continuousOn_log.mono fun u hu=>ne_of_gt (by linarith [Set.mem_Ioi.mp hu])).pow 2)
   (fun u hu=>pow_ne_zero 2 (Real.log_pos (by linarith [Set.mem_Ioi.mp hu])).ne')
 have hhL:IntegrableOn (fun u:ℝ=>((Qc u-u)/u^2)*K u) (Set.Ioi 2):=by
  have hbQ:=(hint 2 (by norm_num)).norm.const_mul ((Real.log 2+1)/Real.log 2^2)
  have haz:AEStronglyMeasurable (fun u:ℝ=>((Qc u-u)/u^2)*K u)
   (volume.restrict (Set.Ioi 2)):=
   (hint 2 (by norm_num)).aestronglyMeasurable.mul (hkE.aestronglyMeasurable measurableSet_Ioi)
  refine hbQ.mono' haz ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu2:2<u:=hu
  have hlu:Real.log 2≤Real.log u:=Real.log_le_log (by norm_num) hu2.le
  have hjW:0<Real.log u:=lt_of_lt_of_le hbk hlu
  have hoZ:0≤K u:=div_nonneg (by linarith) (sq_nonneg _)
  have hnJ:K u≤(Real.log 2+1)/Real.log 2^2:=by
   have h1:1/Real.log u≤1/Real.log 2:=one_div_le_one_div_of_le hbk hlu
   have h2:1/Real.log u^2≤1/Real.log 2^2:=
    one_div_le_one_div_of_le (sq_pos_of_pos hbk) (sq_le_sq' (by linarith) hlu)
   have hKu:K u=1/Real.log u+1/Real.log u^2:=by
    dsimp only [K]; field_simp [hjW.ne']
   have hK2:(Real.log 2+1)/Real.log 2^2=1/Real.log 2+1/Real.log 2^2:=by
    field_simp [hbk.ne']
   linarith
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hoZ,mul_comm]
  exact mul_le_mul_of_nonneg_right hnJ (abs_nonneg _)
 have hch:Tendsto
  (fun R:ℝ=>∫ u in (2:ℝ)..R,((Qc u-u)/u^2)*K u) atTop
  (𝓝 (∫ u in Set.Ioi (2:ℝ),((Qc u-u)/u^2)*K u)):=
  intervalIntegral_tendsto_integral_Ioi 2 hhL tendsto_id
 set C₂:ℝ:=Qs 2-Real.log (Real.log 2)-(Qc 2-2)/(2*Real.log 2)
 set c:ℝ:=C₂+∫ u in Set.Ioi (2:ℝ),((Qc u-u)/u^2)*K u
 have hlx:∀ᶠ R:ℝ in atTop,
  Qs R-Real.log (Real.log R)=
   C₂+(∫ u in (2:ℝ)..R,((Qc u-u)/u^2)*K u)+
    (Qc R-R)/(R*Real.log R):=by
  filter_upwards [Filter.eventually_ge_atTop (2:ℝ)] with R hR
  have hA:=QcU hR
  have hL:=QbI hR
  have haV:IntervalIntegrable (fun u:ℝ=>Qc u*((Real.log u+1)/(u^2*Real.log u^2))) volume 2 R:=by
   have hak:ContinuousOn (fun u:ℝ=>(Real.log u+1)/(u^2*Real.log u^2)) (Set.uIcc 2 R):=by
    rw [Set.uIcc_of_le hR]
    refine ContinuousOn.div
     ((Real.continuousOn_log.mono fun u hu=>ne_of_gt (by linarith [hu.1])).add continuousOn_const)
     ((continuousOn_pow 2).mul ((Real.continuousOn_log.mono fun u hu=>ne_of_gt (by linarith [hu.1])).pow 2))
     (fun u hu=>mul_ne_zero (pow_ne_zero 2 (by linarith [hu.1]))
      (pow_ne_zero 2 (Real.log_pos (by linarith [hu.1])).ne'))
   exact Qv.intervalIntegrable.mul_continuousOn hak
  have ha2:IntervalIntegrable (fun u:ℝ=>(Real.log u+1)/(u*Real.log u^2)) volume 2 R:=by
   have hak:ContinuousOn (fun u:ℝ=>(Real.log u+1)/(u*Real.log u^2)) (Set.uIcc 2 R):=by
    rw [Set.uIcc_of_le hR]
    refine ContinuousOn.div
     ((Real.continuousOn_log.mono fun u hu=>ne_of_gt (by linarith [hu.1])).add continuousOn_const)
     (continuousOn_id.mul ((Real.continuousOn_log.mono fun u hu=>ne_of_gt (by linarith [hu.1])).pow 2))
     (fun u hu=>mul_ne_zero (by linarith [hu.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [hu.1])).ne'))
   exact hak.intervalIntegrable
  have hpW:(∫ u in (2:ℝ)..R,Qc u*((Real.log u+1)/(u^2*Real.log u^2)))-
   (∫ u in (2:ℝ)..R,(Real.log u+1)/(u*Real.log u^2))=
   ∫ u in (2:ℝ)..R,((Qc u-u)/u^2)*K u:=by
   rw [←intervalIntegral.integral_sub haV ha2]
   refine intervalIntegral.integral_congr fun u hu=>?_
   rw [Set.uIcc_of_le hR] at hu
   have hu0:u≠0:=by linarith [hu.1]
   dsimp only [K]
   field_simp [hu0]
  have hR0:R≠0:=by linarith
  have hlw:Real.log R≠0:=(Real.log_pos (by linarith)).ne'
  have hrd:Qc R/(R*Real.log R)-1/Real.log R=(Qc R-R)/(R*Real.log R):=by
   field_simp [hR0,hlw]
  have hrc:Qc 2/(2*Real.log 2)-1/Real.log 2=(Qc 2-2)/(2*Real.log 2):=by
   field_simp [hbk.ne']
  dsimp only [C₂]
  linarith
 have hfg:Tendsto (fun R:ℝ=>Qs R-Real.log (Real.log R)) atTop (𝓝 c):=by
  have h1:=((tendsto_const_nhds (x:=C₂)).add hch).add (Qbm haa)
  rw [add_zero] at h1
  exact h1.congr' (hlx.mono fun R hR=>hR.symm)
 have hox:c=Real.eulerMascheroniConstant:=Qbz hfg
 rwa [hox] at hfg
end OMA.RobinConverse
namespace OMA.RobinCA
open Real MeasureTheory Filter Topology ArithmeticFunction Finset
open scoped BigOperators ArithmeticFunction.sigma
private def QC (f:ℕ→Bool):ℕ→ℕ→Bool
 | 0,lo=>f lo
 | d+1,lo=>QC f d lo && QC f d (lo+2^d)
private lemma QB (f:ℕ→Bool):
 ∀ d lo,QC f d lo=true→∀ k<2^d,f (lo+k)=true:=by
 intro d
 induction d with
 | zero=>
  intro lo h k hk
  have hk0:k=0:=by omega
  subst hk0
  simpa [QC] using h
 | succ d ih=>
  intro lo h k hk
  simp only [QC,Bool.and_eq_true] at h
  by_cases hlt:k<2^d
  ·exact ih lo h.1 k hlt
  ·have hk':k-2^d<2^d:=by rw [pow_succ'] at hk; omega
   have hed:=ih (lo+2^d) h.2 (k-2^d) hk'
   have heq:lo+2^d+(k-2^d)=lo+k:=by omega
   rwa [heq] at hed
private def QA (f:ℕ→ℕ):ℕ→ℕ→ℕ
 | 0,lo=>f lo
 | d+1,lo=>QA f d lo+QA f d (lo+2^d)
private lemma Qco (f:ℕ→ℕ):
 ∀ d lo,QA f d lo=∑ k∈range (2^d),f (lo+k):=by
 intro d
 induction d with
 | zero=>intro lo; simp [QA]
 | succ d ih=>
  intro lo
  simp only [QA,ih,pow_succ,mul_two,Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun k _=>?_
  rw [Nat.add_assoc]
private lemma Qa5 {u:ℝ} (hu0:-1<u) (hu1:u<1):
 HasDerivAt (fun t=>Real.log ((1+t)/(1-t))) (2/(1-u^2)) u:=by
 have h1:0<1+u:=by linarith
 have h2:0<1-u:=by linarith
 have h12:1-u^2≠0:=by nlinarith
 have hd1:HasDerivAt (fun t=>Real.log (1+t)) (1/(1+u)) u:=by
  simpa [one_div] using ((hasDerivAt_id u).const_add 1).log h1.ne'
 have hd2:HasDerivAt (fun t=>Real.log (1-t)) (-1/(1-u)) u:=by
  simpa [div_eq_mul_inv] using ((hasDerivAt_id u).const_sub 1).log h2.ne'
 have hQ:=hd1.sub hd2
 have heq:(fun t=>Real.log ((1+t)/(1-t)))=ᶠ[𝓝 u]
  (fun t=>Real.log (1+t)-Real.log (1-t)):=by
  filter_upwards [Ioo_mem_nhds hu0 hu1] with t ht
  exact Real.log_div (by linarith [ht.1]) (by linarith [ht.2])
 refine (hQ.congr_of_eventuallyEq heq).congr_deriv ?_
 have hbP:1+u≠0:=h1.ne'
 have hez:1-u≠0:=h2.ne'
 field_simp
 ring
private lemma QcT (m:ℕ) {u:ℝ} (hu0:0≤u) (hu1:u<1):
 2*(∑ k∈range m,u^(2*k+1)/(2*k+1:ℝ))≤
  Real.log ((1+u)/(1-u)):=by
 let g:ℝ→ℝ:=fun t=>
  Real.log ((1+t)/(1-t))-2*∑ k∈range m,t^(2*k+1)/(2*k+1:ℝ)
 have hJ:∀ t∈Set.Ico (0:ℝ) 1,
  HasDerivAt g (2*t^(2*m)/(1-t^2)) t:=by
  intro t ht
  have h1:=Qa5 (by linarith [ht.1]) ht.2
  have hsum:HasDerivAt (fun x=>∑ k∈range m,x^(2*k+1)/(2*k+1:ℝ))
   (∑ k∈range m,t^(2*k)) t:=by
   have hay:∀ k∈range m,
    HasDerivAt (fun x:ℝ=>x^(2*k+1)/(2*k+1:ℝ)) (t^(2*k)) t:=by
    intro k _
    have hD:(2*k+1:ℝ)≠0:=by positivity
    simpa [hD] using ((hasDerivAt_pow (2*k+1) t).div_const (2*k+1:ℝ))
   exact HasDerivAt.fun_sum hay
  refine (h1.sub (hsum.const_mul 2)).congr_deriv ?_
  have hfT:1-t^2≠0:=by nlinarith [ht.1,ht.2]
  have hbe:(∑ k∈range m,(t^2)^k)*(1-t^2)=1-(t^2)^m:=by
   simpa using geom_sum_mul_neg (t^2) m
  have haj:∀ k:ℕ,t^(2*k)=(t^2)^k:=fun k=>pow_mul t 2 k
  simp_rw [haj]
  field_simp
  linarith [hbe,pow_mul t 2 m]
 have hai:MonotoneOn g (Set.Ico (0:ℝ) 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
  ·exact fun t ht=>(hJ t ht).continuousAt.continuousWithinAt
  ·exact fun t ht=>(hJ t (interior_subset ht)).differentiableAt.differentiableWithinAt
  ·intro t ht
   have ht':=interior_subset ht
   rw [(hJ t ht').deriv]
   have hbG:0<1-t^2:=by nlinarith [ht'.1,ht'.2]
   have ht0:0≤t:=ht'.1
   positivity
 have h0:g 0=0:=by simp [g]
 have hle:=hai (Set.left_mem_Ico.mpr zero_lt_one) ⟨hu0,hu1⟩ hu0
 rw [h0] at hle
 linarith
private lemma QcF (m:ℕ) {u:ℝ} (hu0:0≤u) (hu1:u<1):
 Real.log ((1+u)/(1-u))≤
  2*(∑ k∈range m,u^(2*k+1)/(2*k+1:ℝ))+
  2*u^(2*m+1)/((2*m+1:ℝ)*(1-u^2)):=by
 let h:ℝ→ℝ:=fun t=>
  2*(∑ k∈range m,t^(2*k+1)/(2*k+1:ℝ))+
  2*t^(2*m+1)/((2*m+1:ℝ)*(1-t^2))-
  Real.log ((1+t)/(1-t))
 have hJ:∀ t∈Set.Ico (0:ℝ) 1,
  HasDerivAt h (4*t^(2*m+2)/((2*m+1:ℝ)*(1-t^2)^2)) t:=by
  intro t ht
  have h1:=Qa5 (by linarith [ht.1]) ht.2
  have hsum:HasDerivAt (fun x=>∑ k∈range m,x^(2*k+1)/(2*k+1:ℝ))
   (∑ k∈range m,t^(2*k)) t:=by
   have hay:∀ k∈range m,
    HasDerivAt (fun x:ℝ=>x^(2*k+1)/(2*k+1:ℝ)) (t^(2*k)) t:=by
    intro k _
    have hD:(2*k+1:ℝ)≠0:=by positivity
    simpa [hD] using ((hasDerivAt_pow (2*k+1) t).div_const (2*k+1:ℝ))
   exact HasDerivAt.fun_sum hay
  have hfT:1-t^2≠0:=by nlinarith [ht.1,ht.2]
  have hqa:(2*m+1:ℝ)≠0:=by positivity
  have hgA:HasDerivAt (fun x:ℝ=>(2*m+1:ℝ)*(1-x^2))
   ((2*m+1:ℝ)*(-(2*t))) t:=by
   have hp:HasDerivAt (fun x:ℝ=>x^2) (2*t) t:=by
    simpa using hasDerivAt_pow 2 t
   exact (hp.const_sub 1).const_mul (2*m+1:ℝ)
  have hm9:HasDerivAt (fun x:ℝ=>2*x^(2*m+1)/((2*m+1:ℝ)*(1-x^2)))
   ((2*((2*m+1:ℝ)*t^(2*m))*((2*m+1:ℝ)*(1-t^2))-
    2*t^(2*m+1)*((2*m+1:ℝ)*(-(2*t))))/
    ((2*m+1:ℝ)*(1-t^2))^2) t:=by
   have haG:HasDerivAt (fun x:ℝ=>2*x^(2*m+1))
    (2*((2*m+1:ℝ)*t^(2*m))) t:=by
    simpa [Nat.cast_add,Nat.cast_mul] using (hasDerivAt_pow (2*m+1) t).const_mul 2
   exact haG.div hgA (mul_ne_zero hqa hfT)
  refine (((hsum.const_mul 2).add hm9).sub h1).congr_deriv ?_
  have hbe:(∑ k∈range m,(t^2)^k)*(1-t^2)=1-(t^2)^m:=by
   simpa using geom_sum_mul_neg (t^2) m
  have haj:∀ k:ℕ,t^(2*k)=(t^2)^k:=fun k=>pow_mul t 2 k
  simp_rw [haj]
  have hpm:t^(2*m)=(t^2)^m:=pow_mul t 2 m
  have hp1:t^(2*m+1)=(t^2)^m*t:=by rw [pow_succ,hpm]
  have hp2:t^(2*m+2)=(t^2)^m*t^2:=by rw [pow_add,hpm]
  rw [hp1,hp2]
  have hS:∑ k∈range m,(t^2)^k=(1-(t^2)^m)/(1-t^2):=
   eq_div_of_mul_eq hfT hbe
  rw [hS]
  field_simp
  ring
 have hai:MonotoneOn h (Set.Ico (0:ℝ) 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
  ·exact fun t ht=>(hJ t ht).continuousAt.continuousWithinAt
  ·exact fun t ht=>(hJ t (interior_subset ht)).differentiableAt.differentiableWithinAt
  ·intro t ht
   have ht':=interior_subset ht
   rw [(hJ t ht').deriv]
   have hbG:0<1-t^2:=by nlinarith [ht'.1,ht'.2]
   have ht0:0≤t:=ht'.1
   positivity
 have h0:h 0=0:=by simp [h]
 have hle:=hai (Set.left_mem_Ico.mpr zero_lt_one) ⟨hu0,hu1⟩ hu0
 rw [h0] at hle
 linarith
private lemma QbY {r:ℝ} (hr:0≤r):
 Real.log (1+r)≤r-r^2/2+r^3/3:=by
 let f:ℝ→ℝ:=fun t=>t-t^2/2+t^3/3-Real.log (1+t)
 have hJ:∀ t∈Set.Ici (0:ℝ),HasDerivAt f (t^3/(1+t)) t:=by
  intro t ht
  have h1:0<1+t:=by linarith [Set.mem_Ici.mp ht]
  have hd1:HasDerivAt (fun x:ℝ=>x-x^2/2+x^3/3) (1-t+t^2) t:=by
   have h2:HasDerivAt (fun x:ℝ=>x^2/2) t t:=by
    simpa using (hasDerivAt_pow 2 t).div_const 2
   have h3:HasDerivAt (fun x:ℝ=>x^3/3) (t^2) t:=by
    simpa using (hasDerivAt_pow 3 t).div_const 3
   exact ((hasDerivAt_id t).sub h2).add h3
  have hd2:HasDerivAt (fun x:ℝ=>Real.log (1+x)) (1/(1+t)) t:=by
   simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1.ne'
  refine (hd1.sub hd2).congr_deriv ?_
  have hne:1+t≠0:=h1.ne'
  field_simp
  ring
 have hai:MonotoneOn f (Set.Ici (0:ℝ)):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  ·exact fun t ht=>(hJ t ht).continuousAt.continuousWithinAt
  ·exact fun t ht=>(hJ t (interior_subset ht)).differentiableAt.differentiableWithinAt
  ·intro t ht
   have ht':0≤t:=Set.mem_Ici.mp (interior_subset ht)
   rw [(hJ t ht').deriv]
   positivity
 have h0:f 0=0:=by simp [f]
 have hle:f 0≤f r:=hai (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
 dsimp only [f] at h0 hle
 linarith
private lemma Qb4 {r:ℝ} (hr:0≤r):
 r-r^2/2≤Real.log (1+r):=by
 let f:ℝ→ℝ:=fun t=>Real.log (1+t)-(t-t^2/2)
 have hJ:∀ t∈Set.Ici (0:ℝ),HasDerivAt f (t^2/(1+t)) t:=by
  intro t ht
  have h1:0<1+t:=by linarith [Set.mem_Ici.mp ht]
  have hd1:HasDerivAt (fun x:ℝ=>Real.log (1+x)) (1/(1+t)) t:=by
   simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1.ne'
  have hd2:HasDerivAt (fun x:ℝ=>x-x^2/2) (1-t) t:=by
   have h2:HasDerivAt (fun x:ℝ=>x^2/2) t t:=by
    simpa using (hasDerivAt_pow 2 t).div_const 2
   exact (hasDerivAt_id t).sub h2
  refine (hd1.sub hd2).congr_deriv ?_
  have hne:1+t≠0:=h1.ne'
  field_simp
  ring
 have hai:MonotoneOn f (Set.Ici (0:ℝ)):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  ·exact fun t ht=>(hJ t ht).continuousAt.continuousWithinAt
  ·exact fun t ht=>(hJ t (interior_subset ht)).differentiableAt.differentiableWithinAt
  ·intro t ht
   have ht':0≤t:=Set.mem_Ici.mp (interior_subset ht)
   rw [(hJ t ht').deriv]
   positivity
 have h0:f 0=0:=by simp [f]
 have hle:f 0≤f r:=hai (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
 dsimp only [f] at h0 hle
 linarith
private lemma QaM:
 (57719/100000:ℝ)<Real.eulerMascheroniConstant:=by
 let f:ℕ→ℝ:=fun n=>Real.eulerMascheroniSeq n+1/(2*((n:ℝ)+1))
 have hai:Monotone f:=by
  apply monotone_nat_of_le_succ
  intro n
  have hcy:(0:ℝ)<(n:ℝ)+1:=by positivity
  have hbx:(0:ℝ)<(n:ℝ)+2:=by positivity
  have hac:f (n+1)-f n=
   (1/2:ℝ)*(1/((n:ℝ)+1)+1/((n:ℝ)+2))-
   Real.log (((n:ℝ)+2)/((n:ℝ)+1)):=by
   dsimp only [f,Real.eulerMascheroniSeq]
   rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,
    Real.log_div hbx.ne' hcy.ne']
   push_cast
   have hbP:(n:ℝ)+1≠0:=hcy.ne'
   have hez:(n:ℝ)+2≠0:=hbx.ne'
   field_simp
   ring
  have hu0:(0:ℝ)≤1/(2*(n:ℝ)+3):=by positivity
  have hu1:(1/(2*(n:ℝ)+3):ℝ)<1:=by
   rw [div_lt_one (by positivity)]; linarith
  have hub:=QcF 0 hu0 hu1
  simp only [sum_range_zero,mul_zero,zero_add,pow_one,Nat.cast_zero,one_mul] at hub
  have h1:(1+1/(2*(n:ℝ)+3))/(1-1/(2*(n:ℝ)+3))=
   ((n:ℝ)+2)/((n:ℝ)+1):=by
   have ha:(2*(n:ℝ)+3)≠0:=by positivity
   have hb:((n:ℝ)+1)≠0:=by positivity
   have h1m:1-1/(2*(n:ℝ)+3)≠0:=by
    have:(1/(2*(n:ℝ)+3):ℝ)<1:=hu1
    linarith
   rw [div_eq_div_iff h1m hb]
   field_simp
   ring
  have h2:2*(1/(2*(n:ℝ)+3))/(1-(1/(2*(n:ℝ)+3))^2)=
   (1/2:ℝ)*(1/((n:ℝ)+1)+1/((n:ℝ)+2)):=by
   have ha:(2*(n:ℝ)+3)≠0:=by positivity
   have hb:((n:ℝ)+1)≠0:=by positivity
   have hc:((n:ℝ)+2)≠0:=by positivity
   have h1m:1-(1/(2*(n:ℝ)+3))^2≠0:=by nlinarith
   rw [div_eq_iff h1m]
   field_simp
   ring
  rw [h1,h2] at hub
  linarith
 have hbm:Tendsto f atTop (𝓝 Real.eulerMascheroniConstant):=by
  have h0:Tendsto (fun n:ℕ=>(1:ℝ)/(2*((n:ℝ)+1))) atTop (𝓝 0):=by
   have h1:Tendsto (fun n:ℕ=>2*((n:ℝ)+1)) atTop atTop:=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
   exact (tendsto_inv_atTop_zero.comp h1).congr (fun n=>by simp [one_div])
  simpa [f] using Real.tendsto_eulerMascheroniSeq.add h0
 have hle:f 63≤Real.eulerMascheroniConstant:=hai.ge_of_tendsto hbm 63
 have hgk:(472826564/100000000:ℝ)≤(harmonic 63:ℝ):=by
  have hsum:(∑ k∈range 63,(100000000/(k+1):ℕ))≥472826564:=by decide
  have hcast:(472826564:ℝ)≤∑ k∈range 63,((100000000/(k+1):ℕ):ℝ):=by
   exact_mod_cast hsum
  have hay:∀ k∈range 63,
   ((100000000/(k+1):ℕ):ℝ)/100000000≤(1:ℝ)/((k+1:ℕ):ℝ):=by
   intro k _
   have hk:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
   rw [div_le_div_iff₀ (by positivity) hk]
   have hbO:(100000000/(k+1))*(k+1)≤100000000:=Nat.div_mul_le_self _ _
   have hoi:((100000000/(k+1):ℕ):ℝ)*((k+1:ℕ):ℝ)≤100000000:=by
    exact_mod_cast hbO
   linarith
  have hH:(harmonic 63:ℝ)=∑ k∈range 63,(1:ℝ)/((k+1:ℕ):ℝ):=by
   rw [harmonic_eq_sum_Icc]
   push_cast
   have haA:∑ i∈Icc (1:ℕ) 63,((i:ℝ))⁻¹=
    ∑ k∈range 63,(((k+1:ℕ):ℝ))⁻¹:=by
    refine Finset.sum_bij (fun i _=>i-1) ?_ ?_ ?_ ?_
    ·intro i hi; simp only [mem_Icc,mem_range] at hi ⊢; omega
    ·intro i₁ hi₁ i₂ hi₂ heq; simp only [mem_Icc] at hi₁ hi₂; omega
    ·intro k hk; simp only [mem_range] at hk
     exact ⟨k+1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    ·intro i hi; simp only [mem_Icc] at hi
     congr 2; omega
   simpa [one_div] using haA
  rw [hH]
  calc (472826564/100000000:ℝ)
   ≤(∑ k∈range 63,((100000000/(k+1):ℕ):ℝ))/100000000:=by
        gcongr
   _=∑ k∈range 63,((100000000/(k+1):ℕ):ℝ)/100000000:=Finset.sum_div _ _ _
   _≤∑ k∈range 63,(1:ℝ)/((k+1:ℕ):ℝ):=Finset.sum_le_sum hay
 have hlh:Real.log ((63:ℕ)+1:ℝ)=6*Real.log 2:=by
  have:((63:ℕ)+1:ℝ)=(2:ℝ)^(6:ℕ):=by norm_num
  rw [this,Real.log_pow]; norm_num
 have haC:=Real.log_two_lt_d9
 have hpG:(57719/100000:ℝ)<f 63:=by
  dsimp only [f,Real.eulerMascheroniSeq]
  rw [hlh]
  norm_num at hgk haC ⊢
  linarith
 exact hpG.trans_le hle
private def Qd:ℕ:=100000000
private def Qae (a b:ℕ):ℕ:=(a+b-1)/b
private lemma QaK {a b:ℕ} (hb:0<b):
 (a:ℝ)/(b:ℝ)≤(Qae a b:ℝ):=by
 have hbR:(0:ℝ)<(b:ℝ):=by positivity
 rw [div_le_iff₀ hbR]
 have hpZ:a≤Qae a b*b:=by
  dsimp only [Qae]
  have:=Nat.lt_div_mul_add (a:=a+b-1) hb
  omega
 exact_mod_cast hpZ
private lemma QbC (a b:ℕ):
 ((a/b:ℕ):ℝ)≤(a:ℝ)/(b:ℝ):=by
 rcases Nat.eq_zero_or_pos b with rfl | hb
 ·simp
 ·rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self a b
private def QaQ:ℕ→ℕ→ℕ→ℕ
 | 0,_,acc=>acc
 | fuel+1,n,acc=>if n<2 then acc else QaQ fuel (n/2) (acc+1)
private def Qbq (n:ℕ):ℕ:=QaQ 64 n 0
private lemma Qcl:
 ∀ fuel n acc,1≤n→2^QaQ fuel n acc≤2^acc*n:=by
 intro fuel
 induction fuel with
 | zero=>
  intro n acc hn
  simp only [QaQ]
  exact Nat.le_mul_of_pos_right _ (by omega)
 | succ fuel ih=>
  intro n acc hn
  simp only [QaQ]
  split
  ·exact Nat.le_mul_of_pos_right _ (by omega)
  ·rename_i hge
   have h1:1≤n/2:=by omega
   have h2:=ih (n/2) (acc+1) h1
   have h3:2*(n/2)≤n:=Nat.mul_div_le n 2
   have h4:2^(acc+1)*(n/2)=2^acc*(2*(n/2)):=by ring
   calc 2^QaQ fuel (n/2) (acc+1)
    ≤2^(acc+1)*(n/2):=h2
    _=2^acc*(2*(n/2)):=h4
    _≤2^acc*n:=Nat.mul_le_mul_left _ h3
private lemma QbL {n:ℕ} (hn:1≤n):2^Qbq n≤n:=by
 simpa [Qbq] using Qcl 64 n 0 hn
private def Qat (num den num2 den2 pn pd odd:ℕ):ℕ→ℕ→ℕ
 | 0,acc=>acc
 | m+1,acc=>
  Qat num den num2 den2 (pn*num2) (pd*den2) (odd+2) m
   (acc+(2*Qd*pn)/(odd*pd))
private def Qas (num den num2 den2 pn pd odd:ℕ):ℕ→ℕ→ℕ
 | 0,acc=>
  acc+Qae (2*Qd*pn*den2) (odd*pd*(den2-num2))
 | m+1,acc=>
  Qas num den num2 den2 (pn*num2) (pd*den2) (odd+2) m
   (acc+Qae (2*Qd*pn) (odd*pd))
private def Qf (m n:ℕ):ℕ:=
 let k:=Qbq n
 let p2:=2^k
 let num:=n-p2
 let den:=n+p2
 k*69314718+Qat num den (num*num) (den*den) num den 1 m 0
private def Qx (m n:ℕ):ℕ:=
 let k:=Qbq n
 let p2:=2^k
 let num:=n-p2
 let den:=n+p2
 k*69314719+Qas num den (num*num) (den*den) num den 1 m 0
private lemma Qcs (num den:ℕ) (hbG:0<den):
 ∀ (m j acc:ℕ),
  (Qat num den (num*num) (den*den)
   (num^(2*j+1)) (den^(2*j+1)) (2*j+1) m acc:ℝ)≤
  (acc:ℝ)+(Qd:ℝ)*(2*∑ k∈range m,
   ((num:ℝ)/(den:ℝ))^(2*(j+k)+1)/((2*(j+k)+1:ℕ):ℝ)):=by
 intro m
 induction m with
 | zero=>intro j acc; simp [Qat]
 | succ m ih=>
  intro j acc
  simp only [Qat]
  have hpn:num^(2*j+1)*(num*num)=num^(2*(j+1)+1):=by ring
  have hpd:den^(2*j+1)*(den*den)=den^(2*(j+1)+1):=by ring
  have hhZ:2*j+1+2=2*(j+1)+1:=by omega
  rw [hpn,hpd,hhZ]
  have hrec:=ih (j+1) (acc+(2*Qd*num^(2*j+1))/((2*j+1)*den^(2*j+1)))
  have hay:(((2*Qd*num^(2*j+1))/((2*j+1)*den^(2*j+1)):ℕ):ℝ)≤
   (Qd:ℝ)*(2*(((num:ℝ)/(den:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ))):=by
   refine (QbC _ _).trans_eq ?_
   have hd:(den:ℝ)≠0:=by positivity
   have ho:((2*j+1:ℕ):ℝ)≠0:=by positivity
   rw [div_pow]
   push_cast
   field_simp
  rw [Finset.sum_range_succ']
  have haA:∑ k∈range m,((num:ℝ)/(den:ℝ))^(2*(j+(k+1))+1)/
   ((2*(j+(k+1))+1:ℕ):ℝ)=
   ∑ k∈range m,((num:ℝ)/(den:ℝ))^(2*(j+1+k)+1)/
   ((2*(j+1+k)+1:ℕ):ℝ):=by
   refine Finset.sum_congr rfl fun k _=>?_
   have:j+(k+1)=j+1+k:=by omega
   rw [this]
  rw [haA]
  simp only [Nat.add_zero]
  push_cast at hay hrec ⊢
  linarith
private lemma Qcu (num den:ℕ) (hnd:num<den):
 ∀ (m j acc:ℕ),
  (acc:ℝ)+(Qd:ℝ)*(2*∑ k∈range m,
   ((num:ℝ)/(den:ℝ))^(2*(j+k)+1)/((2*(j+k)+1:ℕ):ℝ))+
   (Qd:ℝ)*(2*((num:ℝ)/(den:ℝ))^(2*(j+m)+1)/
    (((2*(j+m)+1:ℕ):ℝ)*(1-((num:ℝ)/(den:ℝ))^2)))≤
  (Qas num den (num*num) (den*den)
   (num^(2*j+1)) (den^(2*j+1)) (2*j+1) m acc:ℝ):=by
 have hbG:0<den:=by omega
 have hQ:0<den*den-num*num:=Nat.sub_pos_of_lt (Nat.mul_lt_mul'' hnd hnd)
 intro m
 induction m with
 | zero=>
  intro j acc
  simp only [Qas,sum_range_zero,mul_zero,add_zero]
  push_cast
  gcongr
  have hbH:0<(2*j+1)*den^(2*j+1)*(den*den-num*num):=by
   positivity
  refine le_trans (le_of_eq ?_) (QaK hbH)
  have hgY:((den*den-num*num:ℕ):ℝ)=(den:ℝ)^2-(num:ℝ)^2:=by
   rw [Nat.cast_sub (Nat.mul_le_mul hnd.le hnd.le)]
   push_cast; ring
  have hdR:(den:ℝ)≠0:=by positivity
  have hoR:((2*j+1:ℕ):ℝ)≠0:=by positivity
  have hrF:(den:ℝ)^2-(num:ℝ)^2≠0:=by
   have:(num:ℝ)<(den:ℝ):=by exact_mod_cast hnd
   nlinarith
  have h1u:1-((num:ℝ)/(den:ℝ))^2≠0:=by
   have:(num:ℝ)/(den:ℝ)<1:=(div_lt_one (by positivity)).mpr (by exact_mod_cast hnd)
   have:0≤(num:ℝ)/(den:ℝ):=by positivity
   nlinarith
  rw [div_pow,div_pow]
  push_cast
  rw [hgY]
  field_simp
 | succ m ih=>
  intro j acc
  simp only [Qas]
  have hpn:num^(2*j+1)*(num*num)=num^(2*(j+1)+1):=by ring
  have hpd:den^(2*j+1)*(den*den)=den^(2*(j+1)+1):=by ring
  have hhZ:2*j+1+2=2*(j+1)+1:=by omega
  rw [hpn,hpd,hhZ]
  have hrec:=ih (j+1)
   (acc+Qae (2*Qd*num^(2*j+1)) ((2*j+1)*den^(2*j+1)))
  have hbH:0<(2*j+1)*den^(2*j+1):=by positivity
  have hay:(Qd:ℝ)*(2*(((num:ℝ)/(den:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ)))≤
   (Qae (2*Qd*num^(2*j+1)) ((2*j+1)*den^(2*j+1)):ℝ):=by
   refine le_trans ?_ (QaK hbH)
   have hd:(den:ℝ)≠0:=by positivity
   have ho:((2*j+1:ℕ):ℝ)≠0:=by positivity
   rw [div_pow]
   push_cast
   field_simp
   exact le_rfl
  rw [Finset.sum_range_succ']
  have haA:∑ k∈range m,((num:ℝ)/(den:ℝ))^(2*(j+(k+1))+1)/
   ((2*(j+(k+1))+1:ℕ):ℝ)=
   ∑ k∈range m,((num:ℝ)/(den:ℝ))^(2*(j+1+k)+1)/
   ((2*(j+1+k)+1:ℕ):ℝ):=by
   refine Finset.sum_congr rfl fun k _=>?_
   have:j+(k+1)=j+1+k:=by omega
   rw [this]
  have hj:j+(m+1)=j+1+m:=by omega
  rw [haA,hj]
  simp only [Nat.add_zero]
  push_cast at hay hrec ⊢
  linarith
private lemma QM (m:ℕ) {n:ℕ} (hn:1≤n):
 (Qf m n:ℝ)/(Qd:ℝ)≤Real.log (n:ℝ):=by
 set k:=Qbq n
 have haR:2^k≤n:=QbL hn
 have hcG:0<2^k:=Nat.two_pow_pos k
 set num:=n-2^k
 set den:=n+2^k
 have haf:0<den:=by omega
 have hnd:num<den:=by omega
 have hu0:(0:ℝ)≤(num:ℝ)/(den:ℝ):=by positivity
 have hu1:(num:ℝ)/(den:ℝ)<1:=(div_lt_one (by positivity)).mpr (by exact_mod_cast hnd)
 have hbL:(1+(num:ℝ)/(den:ℝ))/(1-(num:ℝ)/(den:ℝ))=
  (n:ℝ)/((2^k:ℕ):ℝ):=by
  have hd4:(num:ℝ)=(n:ℝ)-((2^k:ℕ):ℝ):=Nat.cast_sub haR
  have hgh:(den:ℝ)=(n:ℝ)+((2^k:ℕ):ℝ):=Nat.cast_add n (2^k)
  have hd:(den:ℝ)≠0:=by positivity
  have h2:((2^k:ℕ):ℝ)≠0:=by positivity
  rw [hd4,hgh]
  field_simp
  ring
 have hbJ:Real.log (n:ℝ)=
  (k:ℝ)*Real.log 2+Real.log ((1+(num:ℝ)/(den:ℝ))/(1-(num:ℝ)/(den:ℝ))):=by
  rw [hbL,Real.log_div (by positivity) (by positivity)]
  have h2k:Real.log ((2^k:ℕ):ℝ)=(k:ℝ)*Real.log 2:=by
   push_cast; exact Real.log_pow 2 k
  linarith
 have hpf:=QcT m hu0 hu1
 have hgo:=Qcs num den haf m 0 0
 simp only [mul_zero,zero_add,pow_one,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,
  Nat.cast_ofNat,Nat.cast_one] at hgo
 have haC:(69314718:ℝ)/(Qd:ℝ)≤Real.log 2:=by
  have:=Real.log_two_gt_d9
  dsimp only [Qd]; norm_num at this ⊢; linarith
 have hW:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 rw [div_le_iff₀ hW,hbJ]
 have hfp:(Qf m n:ℝ)=(k:ℝ)*69314718+
  (Qat num den (num*num) (den*den) num den 1 m 0:ℝ):=by
  dsimp only [Qf]; push_cast; rfl
 rw [hfp]
 have hl7:(k:ℝ)*69314718≤(k:ℝ)*Real.log 2*(Qd:ℝ):=by
  have hk0:(0:ℝ)≤(k:ℝ):=by positivity
  have h2':(69314718:ℝ)≤Real.log 2*(Qd:ℝ):=by rwa [div_le_iff₀ hW] at haC
  nlinarith
 nlinarith
private lemma Qba (m:ℕ) {n:ℕ} (hn:1≤n):
 Real.log (n:ℝ)≤(Qx m n:ℝ)/(Qd:ℝ):=by
 set k:=Qbq n
 have haR:2^k≤n:=QbL hn
 have hcG:0<2^k:=Nat.two_pow_pos k
 set num:=n-2^k
 set den:=n+2^k
 have haf:0<den:=by omega
 have hnd:num<den:=by omega
 have hu0:(0:ℝ)≤(num:ℝ)/(den:ℝ):=by positivity
 have hu1:(num:ℝ)/(den:ℝ)<1:=(div_lt_one (by positivity)).mpr (by exact_mod_cast hnd)
 have hbL:(1+(num:ℝ)/(den:ℝ))/(1-(num:ℝ)/(den:ℝ))=
  (n:ℝ)/((2^k:ℕ):ℝ):=by
  have hd4:(num:ℝ)=(n:ℝ)-((2^k:ℕ):ℝ):=Nat.cast_sub haR
  have hgh:(den:ℝ)=(n:ℝ)+((2^k:ℕ):ℝ):=Nat.cast_add n (2^k)
  have hd:(den:ℝ)≠0:=by positivity
  have h2:((2^k:ℕ):ℝ)≠0:=by positivity
  rw [hd4,hgh]
  field_simp
  ring
 have hbJ:Real.log (n:ℝ)=
  (k:ℝ)*Real.log 2+Real.log ((1+(num:ℝ)/(den:ℝ))/(1-(num:ℝ)/(den:ℝ))):=by
  rw [hbL,Real.log_div (by positivity) (by positivity)]
  have h2k:Real.log ((2^k:ℕ):ℝ)=(k:ℝ)*Real.log 2:=by
   push_cast; exact Real.log_pow 2 k
  linarith
 have hpf:=QcF m hu0 hu1
 have hgo:=Qcu num den hnd m 0 0
 simp only [mul_zero,zero_add,pow_one,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,
  Nat.cast_ofNat,Nat.cast_one] at hgo
 have haC:Real.log 2≤(69314719:ℝ)/(Qd:ℝ):=by
  have:=Real.log_two_lt_d9
  dsimp only [Qd]; norm_num at this ⊢; linarith
 have hW:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 rw [le_div_iff₀ hW,hbJ]
 have hfp:(Qx m n:ℝ)=(k:ℝ)*69314719+
  (Qas num den (num*num) (den*den) num den 1 m 0:ℝ):=by
  dsimp only [Qx]; push_cast; rfl
 rw [hfp]
 have hl7:(k:ℝ)*Real.log 2*(Qd:ℝ)≤(k:ℝ)*69314719:=by
  have hk0:(0:ℝ)≤(k:ℝ):=by positivity
  have h2':Real.log 2*(Qd:ℝ)≤(69314719:ℝ):=by rwa [le_div_iff₀ hW] at haC
  nlinarith
 nlinarith
private lemma Qy {p a:ℕ} (hp:p.Prime):
 (σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ)=
  ((p:ℝ)^(a+1)-1)/((p:ℝ)^a*((p:ℝ)-1)):=by
 rw [ArithmeticFunction.sigma_apply_prime_pow hp]
 simp only [mul_one]
 have hp1:(p:ℝ)-1≠0:=by
  have:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
  linarith
 have hpa:((p^a:ℕ):ℝ)=(p:ℝ)^a:=by push_cast; rfl
 have hgn:(p:ℝ)^a≠0:=by
  have:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.pos
  positivity
 have hsum:(∑ j∈range (a+1),(p:ℝ)^j)*((p:ℝ)-1)=
  (p:ℝ)^(a+1)-1:=geom_sum_mul (p:ℝ) (a+1)
 rw [hpa]
 push_cast
 rw [div_eq_div_iff hgn (mul_ne_zero hgn hp1)]
 nlinarith [hsum]
private lemma QbM {p a:ℕ} (hp:p.Prime):
 (σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ)<(p:ℝ)/((p:ℝ)-1):=by
 rw [Qy hp]
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have haN:(0:ℝ)<(p:ℝ)-1:=by linarith
 have hpa:(0:ℝ)<(p:ℝ)^a:=by positivity
 rw [div_lt_div_iff₀ (mul_pos hpa haN) haN]
 have:(p:ℝ)^(a+1)=(p:ℝ)^a*(p:ℝ):=pow_succ (p:ℝ) a
 nlinarith
private lemma Qa8 {n:ℕ} (hn:n≠0):
 (σ 1 n:ℝ)/(n:ℝ)=
  ∏ p∈n.primeFactors,
   (σ 1 (p^n.factorization p):ℝ)/((p^n.factorization p:ℕ):ℝ):=by
 have hbD:∏ p∈n.primeFactors,p^n.factorization p=n:=by
  simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
 have hpw:(n.primeFactors:Set ℕ).Pairwise
  (fun p q=>Nat.Coprime (p^n.factorization p) (q^n.factorization q)):=by
  intro p hp q hq hpq
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
   (Nat.prime_of_mem_primeFactors hq)).mpr hpq |>.pow _ _
 have hp8:σ 1 n=∏ p∈n.primeFactors,σ 1 (p^n.factorization p):=by
  conv_lhs=>rw [←hbD]
  exact ArithmeticFunction.isMultiplicative_sigma.map_prod
   (fun p=>p^n.factorization p) n.primeFactors hpw
 rw [Finset.prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod,hp8,hbD]
private def QaX (n:ℕ):ℕ→ℕ→ℕ
 | 0,acc=>acc
 | d+1,acc=>
  let k:=d+1
  let add:=if k*k≤n && n%k==0 then k+(if k*k==n then 0 else n/k) else 0
  QaX n d (acc+add)
private def Qb5 (s n:ℕ):ℕ:=QaX n s 0
private lemma QcC (n:ℕ):
 ∀ (s acc:ℕ),
  QaX n s acc=
   acc+∑ d∈Icc 1 s,
    if d*d≤n∧d∣n then d+(if d*d=n then 0 else n/d) else 0:=by
 intro s
 induction s with
 | zero=>intro acc; simp [QaX]
 | succ s ih=>
  intro acc
  simp only [QaX,ih]
  rw [Finset.sum_Icc_succ_top (by omega : 1≤ s+1)]
  by_cases h1:(s+1)*(s+1)≤n<;>by_cases h2:(s+1)∣n
  ·have haM:n%(s+1)=0:=Nat.dvd_iff_mod_eq_zero.mp h2
   by_cases h3:(s+1)*(s+1)=n<;>simp [h1,h2,haM,h3]<;>omega
  ·have haM:n%(s+1)≠0:=fun hm=>h2 (Nat.dvd_iff_mod_eq_zero.mpr hm)
   simp [h1,h2,haM]
  ·simp [h1,h2]
  ·simp [h1,h2]
private lemma Qb8 {s n:ℕ} (hn:1≤n) (hs:n<(s+1)*(s+1)):
 Qb5 s n=σ 1 n:=by
 have hn0:n≠0:=by omega
 rw [Qb5,QcC,zero_add]
 rw [ArithmeticFunction.sigma_apply]
 simp only [pow_one]
 have hY:n.divisors=
  n.divisors.filter (fun d=>d*d≤n)∪n.divisors.filter (fun d=>n<d*d):=by
  ext d; simp only [mem_union,mem_filter]
  rcases le_or_gt (d*d) n with h | h<;>simp [h,not_le_of_gt,not_lt_of_ge]
 have hc6:Disjoint (n.divisors.filter (fun d=>d*d≤n))
  (n.divisors.filter (fun d=>n<d*d)):=by
  rw [Finset.disjoint_filter]; intro d _ h1 h2; omega
 rw [hY,Finset.sum_union hc6]
 have hdZ:∑ d∈n.divisors.filter (fun d=>d*d≤n),d=
  ∑ d∈Icc 1 s,if d*d≤n∧d∣n then d else 0:=by
  rw [←Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _=>rfl)
  ext d
  simp only [mem_filter,Nat.mem_divisors,mem_Icc]
  constructor
  ·rintro ⟨⟨hd,_⟩,hle⟩
   have hds:d≤ s:=by
    by_contra hgt
    have h1:s+1≤d:=by omega
    have h2:(s+1)*(s+1)≤d*d:=Nat.mul_le_mul h1 h1
    omega
   exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),hds⟩,hle,hd⟩
  ·rintro ⟨⟨_,_⟩,hle,hd⟩
   exact ⟨⟨hd,hn0⟩,hle⟩
 have hoS:∑ d∈n.divisors.filter (fun d=>n<d*d),d=
  ∑ d∈Icc 1 s,if d*d≤n∧d∣n then (if d*d=n then 0 else n/d) else 0:=by
  rw [←Finset.sum_filter]
  have hqp:∑ d∈n.divisors.filter (fun d=>n<d*d),d=
   ∑ d∈(Icc 1 s).filter (fun d=>(d*d≤n∧d∣n)∧d*d≠n),(n/d):=by
   refine Finset.sum_bij (fun d _=>n/d) ?_ ?_ ?_ ?_
   ·intro d hd
    simp only [mem_filter,Nat.mem_divisors,mem_Icc] at hd ⊢
    rcases hd with ⟨⟨haZ,_⟩,hgt⟩
    have hew:0<d:=Nat.pos_of_dvd_of_pos haZ (by omega)
    have hD:0<n/d:=Nat.div_pos (Nat.le_of_dvd (by omega) haZ) hew
    have hX:(n/d)*d=n:=Nat.div_mul_cancel haZ
    have hrY:n/d<d:=by nlinarith
    have hea:(n/d)*(n/d)<n:=by nlinarith
    have hds:n/d≤ s:=by
     by_contra hge
     have h1:s+1≤n/d:=by omega
     have h2:(s+1)*(s+1)≤(n/d)*(n/d):=Nat.mul_le_mul h1 h1
     omega
    exact ⟨⟨hD,hds⟩,⟨hea.le,Nat.div_dvd_of_dvd haZ⟩,hea.ne⟩
   ·intro d₁ hd₁ d₂ hd₂ heq
    simp only [mem_filter,Nat.mem_divisors] at hd₁ hd₂
    have h1:(n/d₁)*d₁=n:=Nat.div_mul_cancel hd₁.1.1
    have h2:(n/d₂)*d₂=n:=Nat.div_mul_cancel hd₂.1.1
    have hj9:0<d₁:=Nat.pos_of_dvd_of_pos hd₁.1.1 (by omega)
    have hD:0<n/d₁:=Nat.div_pos (Nat.le_of_dvd (by omega) hd₁.1.1) hj9
    rw [heq] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<n/d₂) (by omega)
   ·intro b hb
    simp only [mem_filter,mem_Icc,Nat.mem_divisors] at hb ⊢
    rcases hb with ⟨⟨hD,_⟩,⟨hsq,haZ⟩,hne⟩
    refine ⟨n/b,⟨⟨Nat.div_dvd_of_dvd haZ,hn0⟩,?_⟩,Nat.div_div_self haZ hn0⟩
    have hX:b*(n/b)=n:=Nat.mul_div_cancel' haZ
    have hea:b*b<n:=lt_of_le_of_ne hsq hne
    have hsb:b<n/b:=by nlinarith
    nlinarith
   ·intro d hd
    simp only [mem_filter,Nat.mem_divisors] at hd
    exact (Nat.div_div_self hd.1.1 hn0).symm
  rw [hqp]
  have hku:∑ d∈(Icc 1 s).filter (fun d=>d*d≤n∧d∣n),
   (if d*d=n then 0 else n/d)=
   ∑ d∈(Icc 1 s).filter (fun d=>(d*d≤n∧d∣n)∧d*d≠n),(n/d):=by
   rw [Finset.sum_ite,Finset.sum_const_zero,zero_add]
   refine Finset.sum_congr ?_ (fun _ _=>rfl)
   ext d; simp [Finset.mem_filter,and_assoc]
  exact hku.symm
 rw [hdZ,hoS,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun d _=>?_
 by_cases h:d*d≤n∧d∣n<;>simp [h]
private def Qj (k:ℕ):Bool:=
 let n:=5042+2*k
 if n<10080 then decide (100*Qb5 100 n≤381*n) else true
private lemma QdD:QC Qj 8 0=true:=by decide
private lemma Qdl:QC Qj 8 256=true:=by decide
private lemma Qdx:QC Qj 8 512=true:=by decide
private lemma Qdq:QC Qj 8 768=true:=by decide
private lemma Qds:QC Qj 8 1024=true:=by decide
private lemma Qdn:QC Qj 8 1280=true:=by decide
private lemma Qdm:QC Qj 8 1536=true:=by decide
private lemma Qdk:QC Qj 8 1792=true:=by decide
private lemma Qdw:QC Qj 8 2048=true:=by decide
private lemma QdE:QC Qj 8 2304=true:=by decide
private lemma Qcx {k:ℕ} (hk:k<2560):Qj k=true:=by
 by_cases h0:k<256
 ·simpa using QB Qj 8 0 QdD k h0
 by_cases h1:k<512
 ·simpa [show 256+(k-256)=k by omega] using QB Qj 8 256 Qdl (k-256) (by omega)
 by_cases h2:k<768
 ·simpa [show 512+(k-512)=k by omega] using QB Qj 8 512 Qdx (k-512) (by omega)
 by_cases h3:k<1024
 ·simpa [show 768+(k-768)=k by omega] using QB Qj 8 768 Qdq (k-768) (by omega)
 by_cases h4:k<1280
 ·simpa [show 1024+(k-1024)=k by omega] using QB Qj 8 1024 Qds (k-1024) (by omega)
 by_cases h5:k<1536
 ·simpa [show 1280+(k-1280)=k by omega] using QB Qj 8 1280 Qdn (k-1280) (by omega)
 by_cases h6:k<1792
 ·simpa [show 1536+(k-1536)=k by omega] using QB Qj 8 1536 Qdm (k-1536) (by omega)
 by_cases h7:k<2048
 ·simpa [show 1792+(k-1792)=k by omega] using QB Qj 8 1792 Qdk (k-1792) (by omega)
 by_cases h8:k<2304
 ·simpa [show 2048+(k-2048)=k by omega] using QB Qj 8 2048 Qdw (k-2048) (by omega)
 ·simpa [show 2304+(k-2304)=k by omega] using QB Qj 8 2304 QdE (k-2304) (by omega)
private lemma QcI {n:ℕ} (hn1:5040<n) (hn2:n<10080) (hf2:Even n):
 (σ 1 n:ℝ)<Real.exp Real.eulerMascheroniConstant*n*Real.log (Real.log n):=by
 have hE:(0:ℝ)<(n:ℝ):=by positivity
 have hiY:(σ 1 n:ℝ)≤(381/100:ℝ)*(n:ℝ):=by
  rcases hf2 with ⟨m,rfl⟩
  have hbZ:=Qcx (k:=m-2521) (by omega)
  have hpB:5042+2*(m-2521)=m+m:=by omega
  dsimp only [Qj] at hbZ
  rw [hpB,if_pos hn2,decide_eq_true_iff] at hbZ
  rw [Qb8 (by omega) (by omega)] at hbZ
  have hR:(100:ℝ)*(σ 1 (m+m):ℝ)≤381*((m+m:ℕ):ℝ):=by exact_mod_cast hbZ
  linarith
 have hnC:=QaM
 have hbE:(1780/1000:ℝ)<Real.exp Real.eulerMascheroniConstant:=by
  have h1:Real.exp (57719/100000:ℝ)<Real.exp Real.eulerMascheroniConstant:=
   Real.exp_lt_exp.mpr hnC
  have h2:(∑ i∈range 5,(57719/100000:ℝ)^i/i.factorial)≤
   Real.exp (57719/100000:ℝ):=
   Real.sum_le_exp_of_nonneg (by norm_num) 5
  have h3:(1780/1000:ℝ)<∑ i∈range 5,(57719/100000:ℝ)^i/i.factorial:=by
   norm_num [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial]
  linarith
 have hi3:(85253/10000:ℝ)≤Real.log (5041:ℝ):=by
  have h1:=QM 5 (by omega : 1≤5041)
  have h2:Qf 5 5041≥852530000:=by decide
  have h2R:(852530000:ℝ)≤(Qf 5 5041:ℝ):=by exact_mod_cast h2
  have hM:(Qd:ℝ)=100000000:=by dsimp only [Qd]; norm_num
  rw [hM] at h1
  have hn3:((5041:ℕ):ℝ)=(5041:ℝ):=by norm_num
  rw [hn3] at h1
  linarith
 have hdo:(2143/1000:ℝ)≤Real.log (Real.log (n:ℝ)):=by
  have hi6:(5041:ℝ)≤(n:ℝ):=by exact_mod_cast (by omega : 5041≤n)
  have hbo:(85253/10000:ℝ)≤Real.log (n:ℝ):=
   hi3.trans (Real.log_le_log (by norm_num) hi6)
  have hgr:(2143/1000:ℝ)≤Real.log (85253/10000:ℝ):=by
   have ha:=QM 5 (by omega : 1≤85253)
   have hb:=Qba 5 (by omega : 1≤10000)
   have haK:Qf 5 85253≥Qx 5 10000+214300000:=by decide
   have hrV:(Qx 5 10000:ℝ)+214300000≤(Qf 5 85253:ℝ):=by
    exact_mod_cast haK
   have hM:(Qd:ℝ)=100000000:=by dsimp only [Qd]; norm_num
   rw [hM] at ha hb
   rw [Real.log_div (by norm_num) (by norm_num)]
   have h85:((85253:ℕ):ℝ)=(85253:ℝ):=by norm_num
   have h10:((10000:ℕ):ℝ)=(10000:ℝ):=by norm_num
   rw [h85] at ha; rw [h10] at hb
   linarith
  exact hgr.trans (Real.log_le_log (by norm_num) hbo)
 have had:(381/100:ℝ)<Real.exp Real.eulerMascheroniConstant*
  Real.log (Real.log (n:ℝ)):=by
  calc (381/100:ℝ)
   <(1780/1000:ℝ)*(2143/1000):=by norm_num
   _<Real.exp Real.eulerMascheroniConstant*(2143/1000):=
        mul_lt_mul_of_pos_right hbE (by norm_num)
   _≤Real.exp Real.eulerMascheroniConstant*Real.log (Real.log (n:ℝ)):=
        mul_le_mul_of_nonneg_left hdo (Real.exp_pos _).le
 calc (σ 1 n:ℝ)
  ≤(381/100:ℝ)*(n:ℝ):=hiY
  _<(Real.exp Real.eulerMascheroniConstant*Real.log (Real.log (n:ℝ)))*(n:ℝ):=
       mul_lt_mul_of_pos_right had hE
  _=Real.exp Real.eulerMascheroniConstant*(n:ℝ)*Real.log (Real.log (n:ℝ)):=by ring
private def QaR (n d:ℕ):ℕ→Bool
 | 0=>true
 | fuel+1=>
  if d*d>n then true
  else if n%d==0 then false
  else QaR n (d+2) fuel
private def QQ (n:ℕ):Bool:=
 if n<2 then false
 else if n==2 then true
 else if n%2==0 then false
 else QaR n 3 40
private lemma Qb1 {p:ℕ} (hp:p.Prime):
 ∀ fuel d,2≤d→QaR p d fuel=true:=by
 intro fuel
 induction fuel with
 | zero=>intro d _; rfl
 | succ fuel ih=>
  intro d hd
  dsimp only [QaR]
  split_ifs with hgt haM
  ·rfl
  ·exfalso
   have haZ:d∣p:=Nat.dvd_iff_mod_eq_zero.mpr (by simpa using haM)
   rcases hp.eq_one_or_self_of_dvd d haZ with h1 | rfl
   ·omega
   ·have hle:d*d≤d:=Nat.le_of_not_lt hgt
    have h2:d*2≤d*d:=Nat.mul_le_mul_left d hd
    omega
  ·exact ih (d+2) (by omega)
private lemma Qbd {p:ℕ} (hp:p.Prime):QQ p=true:=by
 have h2:=hp.two_le
 dsimp only [QQ]
 split_ifs with hlt heq haM
 ·omega
 ·rfl
 ·exfalso
  have hnQ:2∣p:=Nat.dvd_iff_mod_eq_zero.mpr (by simpa using haM)
  rcases hp.eq_one_or_self_of_dvd 2 hnQ with h | h
  ·omega
  ·simp [h] at heq
 ·exact Qb1 hp 40 3 (by omega)
private lemma Qcv {n:ℕ}:
 ∀ fuel d,Odd d→QaR n d fuel=true→
  ∀ k,d≤k→Odd k→k<d+2*fuel→k*k≤n→¬(k∣n):=by
 intro fuel
 induction fuel with
 | zero=>intro d _ _ k hk1 _ hk2; omega
 | succ fuel ih=>
  intro d hd hgo k hk1 hjq hk2 hqf
  dsimp only [QaR] at hgo
  by_cases hgt:d*d>n
  ·have:d*d≤k*k:=Nat.mul_le_mul hk1 hk1
   omega
  ·rw [if_neg hgt] at hgo
   by_cases haM:(n%d==0)=true
   ·rw [if_pos haM] at hgo; cases hgo
   ·rw [if_neg haM] at hgo
    by_cases hkd:k=d
    ·subst hkd
     intro haZ
     have hm:(n%k==0)=true:=by simp [Nat.dvd_iff_mod_eq_zero.mp haZ]
     exact haM hm
    ·have hn8:d+2≤k:=by
      rcases hd with ⟨a,rfl⟩
      rcases hjq with ⟨b,rfl⟩
      omega
     have hd2:Odd (d+2):=by rcases hd with ⟨a,rfl⟩; exact ⟨a+1,by ring⟩
     exact ih (d+2) hd2 hgo k hn8 hjq (by omega) hqf
private lemma QbS {n:ℕ} (hn:n<6561) (h:QQ n=true):
 n.Prime:=by
 dsimp only [QQ] at h
 by_cases hlt:n<2
 ·rw [if_pos hlt] at h; cases h
 rw [if_neg hlt] at h
 by_cases heq:(n==2)=true
 ·have:n=2:=by simpa using heq
  subst this; exact Nat.prime_two
 rw [if_neg heq] at h
 by_cases haM:(n%2==0)=true
 ·rw [if_pos haM] at h; cases h
 rw [if_neg haM] at h
 have hez:n≠2:=fun h2=>heq (by simp [h2])
 have hse:3≤n:=by omega
 have hpT:¬(2∣n):=fun hd=>haM (by simp [Nat.dvd_iff_mod_eq_zero.mp hd])
 by_contra hnp
 set p:=n.minFac
 have ha6:p.Prime:=Nat.minFac_prime (by omega)
 have hgN:p∣n:=Nat.minFac_dvd n
 have hot:p*p≤n:=by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
 have hng:p≠2:=fun h2=>hpT (h2▸hgN)
 have hmf:3≤p:=by have:=ha6.two_le; omega
 have hmE:Odd p:=ha6.odd_of_ne_two hng
 have hnW:p<3+2*40:=by
  by_contra hge
  have:83*83≤p*p:=Nat.mul_le_mul (by omega) (by omega)
  omega
 exact Qcv 40 3 ⟨1,rfl⟩ h p hmf hmE hnW hot hgN
private noncomputable def Qo (ε:ℝ) (p a:ℕ):ℝ:=
 Real.log ((σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ))-ε*(a:ℝ)*Real.log (p:ℝ)
private lemma QaH (ε:ℝ) (p:ℕ):Qo ε p 0=0:=by
 simp [Qo]
private lemma QbK (ε:ℝ) {p:ℕ} (hp:p.Prime) (a:ℕ):
 Qo ε p (a+1)-Qo ε p a=
  Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)))-ε*Real.log (p:ℝ):=by
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have haN:(0:ℝ)<(p:ℝ)-1:=by linarith
 have hpa:(0:ℝ)<(p:ℝ)^a:=by positivity
 have hsc:(1:ℝ)<(p:ℝ)^(a+1):=one_lt_pow₀ (by linarith) (Nat.succ_ne_zero a)
 have hr8:(1:ℝ)<(p:ℝ)^(a+2):=one_lt_pow₀ (by linarith) (Nat.succ_ne_zero (a+1))
 have hav:∀ k:ℕ,0<(σ 1 (p^k):ℝ)/((p^k:ℕ):ℝ):=fun k=>by
  rw [Qy hp]
  have hk:(1:ℝ)<(p:ℝ)^(k+1):=one_lt_pow₀ (by linarith) (Nat.succ_ne_zero k)
  have hpk:(0:ℝ)<(p:ℝ)^k:=by positivity
  exact div_pos (by linarith) (mul_pos hpk haN)
 have hbL:((σ 1 (p^(a+1)):ℝ)/((p^(a+1):ℕ):ℝ))/
  ((σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ))=
  1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)):=by
  rw [Qy hp,Qy hp]
  have h2:(p:ℝ)^(a+1)=(p:ℝ)^a*(p:ℝ):=pow_succ (p:ℝ) a
  have h3:(p:ℝ)^(a+2)=(p:ℝ)^(a+1)*(p:ℝ):=pow_succ (p:ℝ) (a+1)
  have h1:(p:ℝ)^a*(p:ℝ)-1≠0:=by rw [←h2]; linarith
  have hp0:(p:ℝ)≠0:=by linarith
  have hgn:(p:ℝ)^a≠0:=hpa.ne'
  have hrQ:(p:ℝ)-1≠0:=haN.ne'
  rw [h3,h2]
  field_simp
  ring
 dsimp only [Qo]
 have hjf:Real.log ((σ 1 (p^(a+1)):ℝ)/((p^(a+1):ℕ):ℝ))-
  Real.log ((σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ))=
  Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1))):=by
  rw [←Real.log_div (hav (a+1)).ne' (hav a).ne',hbL]
 push_cast at hjf ⊢
 linarith
private lemma QK {ε:ℝ} {p a0:ℕ} (hp:p.Prime)
 (hct:Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)))≤
  ε*Real.log (p:ℝ)):
 ∀ a,a0≤a→Qo ε p a≤Qo ε p a0:=by
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have haN:(0:ℝ)≤(p:ℝ)-1:=by linarith
 intro a ha
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le ha
 clear ha
 induction k with
 | zero=>simp
 | succ k ih=>
  have hQ:=QbK ε hp (a0+k)
  have haR:(p:ℝ)^(a0+1)≤(p:ℝ)^(a0+k+1):=
   pow_le_pow_right₀ (by linarith) (by omega)
  have hcy:(0:ℝ)<(p:ℝ)*((p:ℝ)^(a0+1)-1):=by
   have:(1:ℝ)<(p:ℝ)^(a0+1):=one_lt_pow₀ (by linarith) (Nat.succ_ne_zero a0)
   nlinarith
  have hbx:(0:ℝ)<(p:ℝ)*((p:ℝ)^(a0+k+1)-1):=by nlinarith
  have hjx:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+k+1)-1))≤
   ((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)):=by
   gcongr
  have hat:Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+k+1)-1)))≤
   Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1))):=
   Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg haN hbx.le)) (by linarith)
  have hig:Qo ε p (a0+k+1)≤Qo ε p (a0+k):=by linarith
  have:a0+(k+1)=a0+k+1:=by omega
  rw [this]
  exact hig.trans ih
private lemma QbT {ε:ℝ} {P p:ℕ} (hp:p.Prime) (hP:2≤P) (hPp:P≤p)
 (hε:0≤ε) (hlC:1≤ε*(P:ℝ)*Real.log (P:ℝ)) (a:ℕ):
 Qo ε p a≤0:=by
 have h1:Qo ε p a≤Qo ε p 0:=by
  apply QK hp _ a (Nat.zero_le a)
  have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
  have hP2:(2:ℝ)≤(P:ℝ):=by exact_mod_cast hP
  have hmc:(P:ℝ)≤(p:ℝ):=by exact_mod_cast hPp
  have haN:(p:ℝ)-1≠0:=by linarith
  have haY:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(0+1)-1))=1/(p:ℝ):=by
   simp only [zero_add,pow_one]; field_simp
  rw [haY]
  have haQ:Real.log (1+1/(p:ℝ))≤1/(p:ℝ):=by
   have:=Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ)<1+1/(p : ℝ))
   linarith
  have h1p:1/(p:ℝ)≤1/(P:ℝ):=one_div_le_one_div_of_le (by linarith) hmc
  have h1P:1/(P:ℝ)≤ε*Real.log (P:ℝ):=by
   rw [div_le_iff₀ (by linarith)]; linarith
  have hjp:ε*Real.log (P:ℝ)≤ε*Real.log (p:ℝ):=
   mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hmc) hε
  linarith
 rwa [QaH] at h1
private lemma QaC {n:ℕ} (hn:1≤n) (ε:ℝ):
 Real.log ((σ 1 n:ℝ)/(n:ℝ))-ε*Real.log (n:ℝ)=
  ∑ p∈n.primeFactors,Qo ε p (n.factorization p):=by
 have hn0:n≠0:=by omega
 have hbD:∏ p∈n.primeFactors,p^n.factorization p=n:=by
  simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
 have hav:∀ p∈n.primeFactors,
  ((σ 1 (p^n.factorization p):ℝ)/((p^n.factorization p:ℕ):ℝ))≠0:=by
  intro p hp
  have hpr:=Nat.prime_of_mem_primeFactors hp
  have hD:0<σ 1 (p^n.factorization p):=by
   rw [ArithmeticFunction.sigma_apply_prime_pow hpr]
   exact Finset.sum_pos (fun j _=>Nat.pos_of_ne_zero (pow_ne_zero _ hpr.ne_zero))
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hcG:(0:ℝ)<((p^n.factorization p:ℕ):ℝ):=by
   have:=hpr.pos; positivity
  exact (div_pos (by exact_mod_cast hD) hcG).ne'
 have hfE:Real.log ((σ 1 n:ℝ)/(n:ℝ))=
  ∑ p∈n.primeFactors,
   Real.log ((σ 1 (p^n.factorization p):ℝ)/((p^n.factorization p:ℕ):ℝ)):=by
  rw [Qa8 hn0,Real.log_prod hav]
 have haC:Real.log (n:ℝ)=
  ∑ p∈n.primeFactors,(n.factorization p:ℝ)*Real.log (p:ℝ):=by
  have hoC:(n:ℝ)=∏ p∈n.primeFactors,((p^n.factorization p:ℕ):ℝ):=by
   rw [←Nat.cast_prod,hbD]
  rw [hoC,Real.log_prod]
  ·refine Finset.sum_congr rfl fun p _=>?_
   rw [Nat.cast_pow,Real.log_pow]
  ·intro p hp
   have:=(Nat.prime_of_mem_primeFactors hp).pos; positivity
 rw [hfE,haC,Finset.mul_sum,←Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl fun p _=>?_
 dsimp only [Qo]; ring
private lemma Qbx {n P:ℕ} (hn:1≤n) {ε:ℝ} {bound:ℕ→ℝ}
 (hpz:∀ p,p.Prime→p<P→∀ a,Qo ε p a≤bound p)
 (hqe:∀ p,p.Prime→P≤p→∀ a,Qo ε p a≤0)
 (hjc:∀ p,0≤bound p):
 Real.log ((σ 1 n:ℝ)/(n:ℝ))≤(∑ p∈range P,bound p)+ε*Real.log (n:ℝ):=by
 have heq:=QaC hn ε
 have hsum:∑ p∈n.primeFactors,Qo ε p (n.factorization p)≤∑ p∈range P,bound p:=by
  have hY:∑ p∈n.primeFactors,Qo ε p (n.factorization p)=
   (∑ p∈n.primeFactors.filter (·<P),Qo ε p (n.factorization p))+
   (∑ p∈n.primeFactors.filter (fun p=>¬(p<P)),Qo ε p (n.factorization p)):=
   (Finset.sum_filter_add_sum_filter_not n.primeFactors (·<P) _).symm
  rw [hY]
  have h1:∑ p∈n.primeFactors.filter (·<P),Qo ε p (n.factorization p)≤
   ∑ p∈n.primeFactors.filter (·<P),bound p:=
   Finset.sum_le_sum fun p hp=>by
    have hp':=Finset.mem_filter.mp hp
    exact hpz p (Nat.prime_of_mem_primeFactors hp'.1) hp'.2 _
  have h1':∑ p∈n.primeFactors.filter (·<P),bound p≤∑ p∈range P,bound p:=
   Finset.sum_le_sum_of_subset_of_nonneg
    (fun p hp=>Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    (fun p _ _=>hjc p)
  have h2:∑ p∈n.primeFactors.filter (fun p=>¬(p<P)),Qo ε p (n.factorization p)≤0:=
   Finset.sum_nonpos fun p hp=>by
    have hp':=Finset.mem_filter.mp hp
    exact hqe p (Nat.prime_of_mem_primeFactors hp'.1) (by omega) _
  linarith
 linarith
private def Qb6 (p:ℕ):ℕ:=
 Qae (Qd*(6*p*p-3*p+2)) (6*p*p*p)
private lemma Qbl {p:ℕ} (hp:2≤p):
 Real.log (1+1/(p:ℝ))≤(Qb6 p:ℝ)/(Qd:ℝ):=by
 have hpR:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp
 have hW:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have hmu:=QbY (by positivity : (0 : ℝ)≤1/(p : ℝ))
 have haf:0<6*p*p*p:=by positivity
 have hfO:=QaK (a:=Qd*(6*p*p-3*p+2)) haf
 have hgJ:((6*p*p-3*p+2:ℕ):ℝ)=
  6*(p:ℝ)*(p:ℝ)-3*(p:ℝ)+2:=by
  have hle:3*p≤6*p*p:=by nlinarith
  rw [Nat.cast_add,Nat.cast_sub hle]
  push_cast; ring
 have hjx:1/(p:ℝ)-(1/(p:ℝ))^2/2+(1/(p:ℝ))^3/3=
  (6*(p:ℝ)*(p:ℝ)-3*(p:ℝ)+2)/(6*(p:ℝ)*(p:ℝ)*(p:ℝ)):=by
  have hp0:(p:ℝ)≠0:=by linarith
  field_simp; ring
 rw [le_div_iff₀ hW]
 dsimp only [Qb6]
 calc Real.log (1+1/(p:ℝ))*(Qd:ℝ)
  ≤(1/(p:ℝ)-(1/(p:ℝ))^2/2+(1/(p:ℝ))^3/3)*(Qd:ℝ):=
       mul_le_mul_of_nonneg_right hmu hW.le
  _=((Qd*(6*p*p-3*p+2):ℕ):ℝ)/((6*p*p*p:ℕ):ℝ):=by
       rw [hjx,Nat.cast_mul,hgJ]
       push_cast; ring
  _≤(Qae (Qd*(6*p*p-3*p+2)) (6*p*p*p):ℝ):=hfO
private def QH (p a:ℕ):ℕ:=
 if a==0 then 0
 else if a==1 && p≥11 then Qb6 p
 else Qx 5 (p^(a+1)-1)-Qf 5 (p^a*(p-1))
private lemma QaP {p a:ℕ} (hp:p.Prime):
 Real.log ((σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ))≤(QH p a:ℝ)/(Qd:ℝ):=by
 have hp2:2≤p:=hp.two_le
 dsimp only [QH]
 rcases Nat.eq_zero_or_pos a with rfl | ha
 ·simp
 ·have ha0:(a==0)=false:=by simp [Nat.ne_of_gt ha]
  rw [ha0]; simp only [Bool.false_eq_true,↓reduceIte]
  split_ifs with h1
  ·simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h1
   rcases h1 with ⟨rfl,_⟩
   rw [Qy hp]
   have h1p:((p:ℝ)^(1+1)-1)/((p:ℝ)^1*((p:ℝ)-1))=1+1/(p:ℝ):=by
    have hpR:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp2
    have hp0:(p:ℝ)≠0:=by linarith
    have haN:(p:ℝ)-1≠0:=by linarith
    field_simp; ring
   rw [h1p]
   exact Qbl hp2
  ·rw [Qy hp]
   have hi8:1≤p^(a+1)-1:=by
    have:4≤p^(a+1):=by
     calc 4=2^2:=by norm_num
      _≤p^(a+1):=Nat.pow_le_pow_left hp2 2 |>.trans
       (Nat.pow_le_pow_right (by omega) (by omega))
    omega
   have hjg:1≤p^a*(p-1):=by
    have:1≤p^a:=Nat.one_le_pow _ _ (by omega)
    have:1≤p-1:=by omega
    nlinarith
   have hhi:=Qba 5 hi8
   have hlo:=QM 5 hjg
   have hhg:((p^(a+1)-1:ℕ):ℝ)=(p:ℝ)^(a+1)-1:=by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; rfl
   have hhl:((p^a*(p-1):ℕ):ℝ)=(p:ℝ)^a*((p:ℝ)-1):=by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤p)]; push_cast; rfl
   rw [hhg] at hhi
   rw [hhl] at hlo
   have hcy:(0:ℝ)<(p:ℝ)^(a+1)-1:=by
    have:(1:ℝ)<(p:ℝ)^(a+1):=one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by omega)
    linarith
   have hbx:(0:ℝ)<(p:ℝ)^a*((p:ℝ)-1):=by
    have:(1:ℝ)<(p:ℝ):=by exact_mod_cast hp.one_lt
    positivity
   rw [Real.log_div hcy.ne' hbx.ne']
   have hqS:(Qx 5 (p^(a+1)-1):ℝ)-(Qf 5 (p^a*(p-1)):ℝ)≤
    ((Qx 5 (p^(a+1)-1)-Qf 5 (p^a*(p-1)):ℕ):ℝ):=by
    by_cases heE:Qf 5 (p^a*(p-1))≤Qx 5 (p^(a+1)-1)
    ·rw [Nat.cast_sub heE]
    ·have how:Qx 5 (p^(a+1)-1)-Qf 5 (p^a*(p-1))=0:=by omega
     rw [how,Nat.cast_zero]
     have:(Qx 5 (p^(a+1)-1):ℝ)<(Qf 5 (p^a*(p-1)):ℝ):=by
      exact_mod_cast (by omega : Qx 5 (p^(a+1)-1)<Qf 5 (p^a*(p-1)))
     linarith
   have hW:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
   rw [le_div_iff₀ hW]
   rw [le_div_iff₀ hW] at hhi
   rw [div_le_iff₀ hW] at hlo
   linarith
private lemma Qbk {eNum eDen p a:ℕ} (hp:p.Prime) (haD:0<eDen):
 Qo ((eNum:ℝ)/(eDen:ℝ)) p a≤
  ((QH p a-(eNum*a*Qf 3 p)/eDen:ℕ):ℝ)/(Qd:ℝ):=by
 have h1:=QaP (a:=a) hp
 have h2:=QM 3 (by have:=hp.two_le; omega:1≤p)
 have hW:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have hcS:(((eNum*a*Qf 3 p)/eDen:ℕ):ℝ)≤
  ((eNum:ℝ)/(eDen:ℝ))*(a:ℝ)*(Qf 3 p:ℝ):=by
  refine (QbC _ _).trans_eq ?_
  push_cast; ring
 have hX:((eNum:ℝ)/(eDen:ℝ))*(a:ℝ)*(Qf 3 p:ℝ)≤
  ((eNum:ℝ)/(eDen:ℝ))*(a:ℝ)*Real.log (p:ℝ)*(Qd:ℝ):=by
  have hbr:0≤((eNum:ℝ)/(eDen:ℝ))*(a:ℝ):=by positivity
  have h2':(Qf 3 p:ℝ)≤Real.log (p:ℝ)*(Qd:ℝ):=by rwa [div_le_iff₀ hW] at h2
  nlinarith
 have hQ:(QH p a:ℝ)-(((eNum*a*Qf 3 p)/eDen:ℕ):ℝ)≤
  ((QH p a-(eNum*a*Qf 3 p)/eDen:ℕ):ℝ):=by
  by_cases heE:(eNum*a*Qf 3 p)/eDen≤QH p a
  ·rw [Nat.cast_sub heE]
  ·rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
   have:(QH p a:ℝ)<(((eNum*a*Qf 3 p)/eDen:ℕ):ℝ):=by
    exact_mod_cast (by omega : QH p a<(eNum*a*Qf 3 p)/eDen)
   linarith
 dsimp only [Qo]
 rw [le_div_iff₀ hW]
 rw [le_div_iff₀ hW] at h1
 linarith
private lemma QcH {ε:ℝ} {p a:ℕ} (hp:p.Prime) (hε:0≤ε):
 Qo ε p a≤1:=by
 dsimp only [Qo]
 have hlt:=QbM (a:=a) hp
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have hmX:(p:ℝ)/((p:ℝ)-1)≤2:=by
  rw [div_le_iff₀ (by linarith)]; linarith
 have hav:0<(σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ):=by
  rw [Qy hp]
  have h1:(1:ℝ)<(p:ℝ)^(a+1):=one_lt_pow₀ (by linarith) (Nat.succ_ne_zero a)
  have h2:(0:ℝ)<(p:ℝ)^a*((p:ℝ)-1):=mul_pos (by positivity) (by linarith)
  exact div_pos (by linarith) h2
 have haC:Real.log ((σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ))≤Real.log 2:=
  Real.log_le_log hav (hlt.le.trans hmX)
 have ho3:Real.log 2<1:=by linarith [Real.log_two_lt_d9]
 have hqc:0≤Real.log (p:ℝ):=Real.log_nonneg (by linarith)
 have hiZ:0≤ε*(a:ℝ)*Real.log (p:ℝ):=by positivity
 linarith
private def QaO (eNum eDen p lpLo:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>Qd
 | fuel+1,a,pa,best=>
  let val:=QH p a-(eNum*a*lpLo)/eDen
  let best':=max best val
  if (p-1)*eDen*Qd≤eNum*lpLo*p*(pa-1) then best'
  else QaO eNum eDen p lpLo fuel (a+1) (pa*p) best'
private def Qe (eNum eDen p:ℕ):ℕ:=
 if QQ p then
  let lpLo:=Qf 3 p
  if eDen*Qd≤eNum*lpLo*p then 0
  else if eDen*Qd≤eNum*lpLo*p*(p+1) then
   QH p 1-(eNum*lpLo)/eDen
  else QaO eNum eDen p lpLo 25 1 (p*p) 0
 else 0
private lemma Qaq {eNum eDen p a0:ℕ} (hp:p.Prime) (haD:0<eDen)
 (hbV:(p-1)*eDen*Qd≤eNum*Qf 3 p*p*(p^(a0+1)-1)):
 Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)))≤
  ((eNum:ℝ)/(eDen:ℝ))*Real.log (p:ℝ):=by
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have hW:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have haf:(0:ℝ)<(p:ℝ)*((p:ℝ)^(a0+1)-1):=by
  have:(1:ℝ)<(p:ℝ)^(a0+1):=one_lt_pow₀ (by linarith) (Nat.succ_ne_zero a0)
  nlinarith
 have haQ:Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)))≤
  ((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)):=by
  have hmP:0≤((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)):=
   div_nonneg (by linarith) haf.le
  have:=Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ)<1+((p : ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)))
  linarith
 have hoO:=QM 3 (by have:=hp.two_le; omega:1≤p)
 have hmZ:((p:ℝ)-1)*(eDen:ℝ)*(Qd:ℝ)≤
  (eNum:ℝ)*(Qf 3 p:ℝ)*(p:ℝ)*((p:ℝ)^(a0+1)-1):=by
  have hR:(((p-1)*eDen*Qd:ℕ):ℝ)≤
   ((eNum*Qf 3 p*p*(p^(a0+1)-1):ℕ):ℝ):=by exact_mod_cast hbV
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by have:=hp.two_le; omega:1≤p)] at hR
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
   Nat.cast_sub (Nat.one_le_pow _ _ hp.pos),Nat.cast_pow] at hR
  simpa using hR
 have his:(Qf 3 p:ℝ)≤Real.log (p:ℝ)*(Qd:ℝ):=by
  rwa [div_le_iff₀ hW] at hoO
 have hmy:((p:ℝ)-1)*(eDen:ℝ)*(Qd:ℝ)≤
  (eNum:ℝ)*Real.log (p:ℝ)*(Qd:ℝ)*((p:ℝ)*((p:ℝ)^(a0+1)-1)):=by
  have hbr:0≤(eNum:ℝ)*((p:ℝ)*((p:ℝ)^(a0+1)-1)):=by positivity
  calc ((p:ℝ)-1)*(eDen:ℝ)*(Qd:ℝ)
   ≤(eNum:ℝ)*(Qf 3 p:ℝ)*(p:ℝ)*((p:ℝ)^(a0+1)-1):=hmZ
   _=(Qf 3 p:ℝ)*((eNum:ℝ)*((p:ℝ)*((p:ℝ)^(a0+1)-1))):=by ring
   _≤(Real.log (p:ℝ)*(Qd:ℝ))*((eNum:ℝ)*((p:ℝ)*((p:ℝ)^(a0+1)-1))):=
        mul_le_mul_of_nonneg_right his hbr
   _=(eNum:ℝ)*Real.log (p:ℝ)*(Qd:ℝ)*((p:ℝ)*((p:ℝ)^(a0+1)-1)):=by ring
 have hgW:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1))≤
  ((eNum:ℝ)/(eDen:ℝ))*Real.log (p:ℝ):=by
  have heB:(0:ℝ)<(eDen:ℝ):=by positivity
  rw [div_le_iff₀ haf,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ heB]
  nlinarith
 exact haQ.trans hgW
private lemma Qce {eNum eDen p:ℕ} (hp:p.Prime) (haD:0<eDen):
 ∀ fuel a (best:ℕ),
  (∀ b<a,Qo ((eNum:ℝ)/(eDen:ℝ)) p b≤(best:ℝ)/(Qd:ℝ))→
  ∀ b,Qo ((eNum:ℝ)/(eDen:ℝ)) p b≤
   (QaO eNum eDen p (Qf 3 p) fuel a (p^(a+1)) best:ℝ)/(Qd:ℝ):=by
 intro fuel
 induction fuel with
 | zero=>
  intro a best _ b
  dsimp only [QaO]
  have hW:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
  rw [div_self hW.ne']
  exact QcH hp (by positivity)
 | succ fuel ih=>
  intro a best hdW b
  dsimp only [QaO]
  have hW:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
  have heu:∀ c<a+1,Qo ((eNum:ℝ)/(eDen:ℝ)) p c≤
   ((max best (QH p a-(eNum*a*Qf 3 p)/eDen):ℕ):ℝ)/(Qd:ℝ):=by
   intro c hc
   rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
   ·exact (hdW c hlt).trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) hW.le)
   ·exact (Qbk hp haD).trans
     (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hW.le)
  split_ifs with hbV
  ·by_cases hba:b<a+1
   ·exact heu b hba
   ·have hoz:=QK hp (Qaq hp haD hbV) b (by omega)
    exact hoz.trans (heu a (Nat.lt_succ_self a))
  ·have haj:p^(a+1)*p=p^(a+1+1):=(pow_succ p (a+1)).symm
   rw [haj]
   exact ih (a+1) _ heu b
private lemma QbV {eNum eDen p:ℕ} (hp:p.Prime) (haD:0<eDen) (a:ℕ):
 Qo ((eNum:ℝ)/(eDen:ℝ)) p a≤(Qe eNum eDen p:ℝ)/(Qd:ℝ):=by
 dsimp only [Qe]
 rw [Qbd hp,if_pos rfl]
 split_ifs with h0 h1
 ·have hbV:(p-1)*eDen*Qd≤eNum*Qf 3 p*p*(p^(0+1)-1):=by
   simp only [zero_add,pow_one]
   have:=Nat.mul_le_mul_left (p-1) h0
   nlinarith
  have hle:=QK hp (Qaq hp haD hbV) a (Nat.zero_le a)
  rw [QaH] at hle
  simpa using hle
 ·have hbV:(p-1)*eDen*Qd≤eNum*Qf 3 p*p*(p^(1+1)-1):=by
   have hsq:(p-1)*(p+1)=p^2-1:=by
    have hp2:=hp.two_le
    have hle:p≤p*p:=Nat.le_mul_self p
    calc (p-1)*(p+1)=(p-1)*p+(p-1):=by ring
     _=p*p-p+(p-1):=by rw [Nat.sub_mul,one_mul]
     _=p^2-1:=by rw [sq]; omega
   have hX:=Nat.mul_le_mul_left (p-1) h1
   calc (p-1)*eDen*Qd=(p-1)*(eDen*Qd):=by ring
    _≤(p-1)*(eNum*Qf 3 p*p*(p+1)):=hX
    _=eNum*Qf 3 p*p*((p-1)*(p+1)):=by ring
    _=eNum*Qf 3 p*p*(p^(1+1)-1):=by rw [hsq]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  ·rw [QaH]; positivity
  ·have hle:=QK hp (Qaq hp haD hbV) a ha
   refine hle.trans ?_
   simpa [mul_one] using Qbk (eNum:=eNum) (a:=1) hp haD
 ·have haj:p*p=p^(1+1):=by ring
  rw [haj]
  refine Qce hp haD 25 1 0 ?_ a
  intro b hb
  have hb0:b=0:=by omega
  subst hb0
  rw [QaH]; simp
private lemma Qb0 (c ε:ℝ):
 ConvexOn ℝ (Set.Ioi (Real.exp 1))
  (fun u=>c+ε*u-(Real.eulerMascheroniConstant+Real.log (Real.log u))):=by
 let h:ℝ→ℝ:=fun u=>c+ε*u-(Real.eulerMascheroniConstant+Real.log (Real.log u))
 have hd1:∀ u∈Set.Ioi (Real.exp 1),HasDerivAt h (ε-1/(u*Real.log u)) u:=by
  intro u hu
  have he:Real.exp 1<u:=Set.mem_Ioi.mp hu
  have hu0:0<u:=(Real.exp_pos 1).trans he
  have hlu:1<Real.log u:=by
   have:=Real.log_lt_log (Real.exp_pos 1) he
   rwa [Real.log_exp] at this
  have hms:HasDerivAt Real.log u⁻¹ u:=Real.hasDerivAt_log hu0.ne'
  have hdo:HasDerivAt (fun x=>Real.log (Real.log x)) ((Real.log u)⁻¹*u⁻¹) u:=
   (Real.hasDerivAt_log (by linarith : Real.log u≠0)).comp u hms
  have haP:HasDerivAt (fun x=>c+ε*x) ε u:=by
   simpa using ((hasDerivAt_id u).const_mul ε).const_add c
  refine (haP.sub (hdo.const_add Real.eulerMascheroniConstant)).congr_deriv ?_
  field_simp [hu0.ne',(by linarith : Real.log u≠0)]
 have hd2:∀ u∈Set.Ioi (Real.exp 1),
  HasDerivAt (fun x=>ε-1/(x*Real.log x))
   ((Real.log u+1)/(u*Real.log u)^2) u:=by
  intro u hu
  have he:Real.exp 1<u:=Set.mem_Ioi.mp hu
  have hu0:0<u:=(Real.exp_pos 1).trans he
  have hlu:1<Real.log u:=by
   have:=Real.log_lt_log (Real.exp_pos 1) he
   rwa [Real.log_exp] at this
  have had:HasDerivAt (fun x=>x*Real.log x) (Real.log u+1) u:=by
   have h1:=(hasDerivAt_id u).mul (Real.hasDerivAt_log hu0.ne')
   refine h1.congr_deriv ?_
   simp [mul_inv_cancel₀ hu0.ne',add_comm]
  have haE:HasDerivAt (fun x=>(x*Real.log x)⁻¹)
   (-(Real.log u+1)/(u*Real.log u)^2) u:=
   had.inv (mul_ne_zero hu0.ne' (by linarith))
  have hQ:HasDerivAt (fun x=>ε-(x*Real.log x)⁻¹)
   ((Real.log u+1)/(u*Real.log u)^2) u:=by
   refine (haE.const_sub ε).congr_deriv ?_
   ring
  refine hQ.congr_of_eventuallyEq (Eventually.of_forall fun x=>?_)
  simp [one_div]
 have hcm:∀ u∈Set.Ioi (Real.exp 1),deriv h u=ε-1/(u*Real.log u):=
  fun u hu=>(hd1 u hu).deriv
 have hcb:∀ u∈Set.Ioi (Real.exp 1),
  HasDerivAt (deriv h) ((Real.log u+1)/(u*Real.log u)^2) u:=by
  intro u hu
  have heq:deriv h=ᶠ[𝓝 u] (fun x=>ε-1/(x*Real.log x)):=by
   filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
   exact hcm x hx
  exact (hd2 u hu).congr_of_eventuallyEq heq
 apply convexOn_of_deriv2_nonneg (convex_Ioi (Real.exp 1))
 ·exact fun u hu=>(hd1 u hu).continuousAt.continuousWithinAt
 ·exact fun u hu=>(hd1 u (interior_subset hu)).differentiableAt.differentiableWithinAt
 ·exact fun u hu=>(hcb u (interior_subset hu)).differentiableAt.differentiableWithinAt
 ·intro u hu
  have hu':=interior_subset hu
  have he:Real.exp 1<u:=Set.mem_Ioi.mp hu'
  have hlu:1<Real.log u:=by
   have:=Real.log_lt_log (Real.exp_pos 1) he
   rwa [Real.log_exp] at this
  change 0≤deriv (deriv h) u
  rw [(hcb u hu').deriv]
  positivity
private lemma Qbt {c ε U V u:ℝ}
 (hcW:Real.exp 1<U) (hUu:U≤u) (huV:u≤V)
 (hU:c+ε*U-(Real.eulerMascheroniConstant+Real.log (Real.log U))<0)
 (hV:c+ε*V-(Real.eulerMascheroniConstant+Real.log (Real.log V))<0):
 c+ε*u-(Real.eulerMascheroniConstant+Real.log (Real.log u))<0:=by
 rcases eq_or_lt_of_le (hUu.trans huV) with rfl | hUV
 ·have:u=U:=le_antisymm huV hUu
  rwa [this]
 ·set t:=(u-U)/(V-U)
  have ht0:0≤t:=div_nonneg (by linarith) (by linarith)
  have ht1:t≤1:=(div_le_one (by linarith)).mpr (by linarith)
  have hdA:0≤1-t:=by linarith
  have hjE:(1-t)*U+t*V=u:=by
   dsimp only [t]
   have hne:V-U≠0:=by linarith
   field_simp; ring
  have hb3:=(Qb0 c ε).2
   (Set.mem_Ioi.mpr hcW) (Set.mem_Ioi.mpr (hcW.trans hUV)) hdA ht0 (by ring)
  simp only [smul_eq_mul] at hb3
  rw [hjE] at hb3
  have hlt:(1-t)*(c+ε*U-(Real.eulerMascheroniConstant+Real.log (Real.log U)))+
   t*(c+ε*V-(Real.eulerMascheroniConstant+Real.log (Real.log V)))<0:=by
   rcases eq_or_lt_of_le ht0 with hif | hif
   ·rw [←hif]; linarith
   ·have h1:(1-t)*(c+ε*U-(Real.eulerMascheroniConstant+Real.log (Real.log U)))≤0:=
     mul_nonpos_of_nonneg_of_nonpos hdA hU.le
    have h2:t*(c+ε*V-(Real.eulerMascheroniConstant+Real.log (Real.log V)))<0:=
     mul_neg_of_pos_of_neg hif hV
    linarith
  exact hb3.trans_lt hlt
private def QaD (uNum uDen:ℕ):ℕ:=
 let L:=Qf 5 uNum-Qx 5 uDen
 Qf 5 L-Qx 5 Qd
private lemma QcG {uNum uDen:ℕ} (hf8:1≤uNum) (hgg:1≤uDen)
 (hL:Qx 5 uDen<Qf 5 uNum)
 (hL2:Qx 5 Qd≤Qf 5 (Qf 5 uNum-Qx 5 uDen)):
 (QaD uNum uDen:ℝ)/(Qd:ℝ)≤
  Real.log (Real.log ((uNum:ℝ)/(uDen:ℝ))):=by
 set L:=Qf 5 uNum-Qx 5 uDen
 have hoB:1≤L:=by omega
 have hW:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have hjo:(L:ℝ)/(Qd:ℝ)≤Real.log ((uNum:ℝ)/(uDen:ℝ)):=by
  have ha:=QM 5 hf8
  have hb:=Qba 5 hgg
  rw [Real.log_div (by positivity) (by positivity)]
  have hcast:(L:ℝ)=(Qf 5 uNum:ℝ)-(Qx 5 uDen:ℝ):=
   Nat.cast_sub (by omega)
  rw [hcast,sub_div]
  linarith
 have hrN:=QM 5 hoB
 have hrX:=Qba 5 (by dsimp only [Qd]; omega:1≤Qd)
 have hhU:(QaD uNum uDen:ℝ)/(Qd:ℝ)≤
  Real.log ((L:ℝ)/(Qd:ℝ)):=by
  rw [Real.log_div (by positivity) hW.ne']
  dsimp only [QaD]
  rw [Nat.cast_sub hL2,sub_div]
  linarith
 exact hhU.trans (Real.log_le_log (by positivity) hjo)
private def QaJ (eNum eDen C uNum uDen:ℕ):Bool:=
 decide (1≤uNum) && decide (1≤uDen) && decide (3*uDen≤uNum) &&
 decide (Qx 5 uDen<Qf 5 uNum) &&
 decide (Qx 5 Qd≤Qf 5 (Qf 5 uNum-Qx 5 uDen)) &&
 decide (C+Qae (Qd*eNum*uNum) (eDen*uDen)<57719000+QaD uNum uDen)
private lemma Qbe {eNum eDen C uNum uDen:ℕ} (haD:0<eDen)
 (hok:QaJ eNum eDen C uNum uDen=true):
 Real.exp 1<(uNum:ℝ)/(uDen:ℝ)∧
 (C:ℝ)/(Qd:ℝ)+((eNum:ℝ)/(eDen:ℝ))*((uNum:ℝ)/(uDen:ℝ))-
  (Real.eulerMascheroniConstant+Real.log (Real.log ((uNum:ℝ)/(uDen:ℝ))))<0:=by
 dsimp only [QaJ] at hok
 rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hok
 have hf8:1≤uNum:=of_decide_eq_true hok.1.1.1.1.1
 have hgg:1≤uDen:=of_decide_eq_true hok.1.1.1.1.2
 have h3u:3*uDen≤uNum:=of_decide_eq_true hok.1.1.1.2
 have hL1:Qx 5 uDen<Qf 5 uNum:=of_decide_eq_true hok.1.1.2
 have hL2:Qx 5 Qd≤Qf 5 (Qf 5 uNum-Qx 5 uDen):=
  of_decide_eq_true hok.1.2
 have heE:C+Qae (Qd*eNum*uNum) (eDen*uDen)<57719000+QaD uNum uDen:=
  of_decide_eq_true hok.2
 have hW:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have hg4:(0:ℝ)<(uDen:ℝ):=by positivity
 have hnN:Real.exp 1<(uNum:ℝ)/(uDen:ℝ):=by
  have h3:(3:ℝ)≤(uNum:ℝ)/(uDen:ℝ):=by
   rw [le_div_iff₀ hg4]; exact_mod_cast h3u
  exact Real.exp_one_lt_d9.trans_le (by linarith)
 refine ⟨hnN,?_⟩
 have hll:=QcG hf8 hgg hL1 hL2
 have hdn:(57719000:ℝ)/(Qd:ℝ)<Real.eulerMascheroniConstant:=by
  have:=QaM
  dsimp only [Qd]; norm_num at this ⊢; linarith
 have hh5:((eNum:ℝ)/(eDen:ℝ))*((uNum:ℝ)/(uDen:ℝ))≤
  (Qae (Qd*eNum*uNum) (eDen*uDen):ℝ)/(Qd:ℝ):=by
  have hew:0<eDen*uDen:=Nat.mul_pos haD (by omega)
  have hfO:=QaK (a:=Qd*eNum*uNum) hew
  rw [le_div_iff₀ hW]
  refine le_trans ?_ hfO
  push_cast
  have:(eDen:ℝ)≠0:=by positivity
  have:(uDen:ℝ)≠0:=hg4.ne'
  field_simp; exact le_rfl
 have hou:(C:ℝ)/(Qd:ℝ)+(Qae (Qd*eNum*uNum) (eDen*uDen):ℝ)/(Qd:ℝ)<
  (57719000:ℝ)/(Qd:ℝ)+(QaD uNum uDen:ℝ)/(Qd:ℝ):=by
  rw [←add_div,←add_div]
  exact div_lt_div_of_pos_right (by exact_mod_cast heE) hW
 have h1:(C:ℝ)/(Qd:ℝ)+((eNum:ℝ)/(eDen:ℝ))*((uNum:ℝ)/(uDen:ℝ))<
  Real.eulerMascheroniConstant+Real.log (Real.log ((uNum:ℝ)/(uDen:ℝ))):=
  calc (C:ℝ)/(Qd:ℝ)+((eNum:ℝ)/(eDen:ℝ))*((uNum:ℝ)/(uDen:ℝ))
   ≤(C:ℝ)/(Qd:ℝ)+(Qae (Qd*eNum*uNum) (eDen*uDen):ℝ)/(Qd:ℝ):=
        add_le_add le_rfl hh5
   _<(57719000:ℝ)/(Qd:ℝ)+(QaD uNum uDen:ℝ)/(Qd:ℝ):=hou
   _<Real.eulerMascheroniConstant+Real.log (Real.log ((uNum:ℝ)/(uDen:ℝ))):=
        add_lt_add_of_lt_of_le hdn hll
 exact sub_neg.mpr h1
private lemma Qw {eNum eDen P C:ℕ} (uNum uDen vNum vDen:ℕ)
 (haD:0<eDen) (hP:2≤P)
 (hlC:eDen*Qd≤eNum*Qf 3 P*P)
 (hsum:∑ p∈range P,Qe eNum eDen p≤C)
 (hu:QaJ eNum eDen C uNum uDen=true)
 (hv:QaJ eNum eDen C vNum vDen=true)
 {n:ℕ} (hn:1≤n)
 (hlo:(uNum:ℝ)/(uDen:ℝ)≤Real.log (n:ℝ))
 (hhi:Real.log (n:ℝ)≤(vNum:ℝ)/(vDen:ℝ)):
 (σ 1 n:ℝ)<Real.exp Real.eulerMascheroniConstant*(n:ℝ)*Real.log (Real.log (n:ℝ)):=by
 have hW:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have hoH:1≤((eNum:ℝ)/(eDen:ℝ))*(P:ℝ)*Real.log (P:ℝ):=by
  have hjp:=QM 3 (by omega : 1≤P)
  have his:(Qf 3 P:ℝ)≤Real.log (P:ℝ)*(Qd:ℝ):=by
   rwa [div_le_iff₀ hW] at hjp
  have hoc:(eDen:ℝ)*(Qd:ℝ)≤(eNum:ℝ)*(Qf 3 P:ℝ)*(P:ℝ):=by
   exact_mod_cast hlC
  have hbr:0≤(eNum:ℝ)*(P:ℝ):=by positivity
  have hct:(eDen:ℝ)*(Qd:ℝ)≤
   (eNum:ℝ)*Real.log (P:ℝ)*(Qd:ℝ)*(P:ℝ):=by
   calc (eDen:ℝ)*(Qd:ℝ)
    ≤(eNum:ℝ)*(Qf 3 P:ℝ)*(P:ℝ):=hoc
    _=(Qf 3 P:ℝ)*((eNum:ℝ)*(P:ℝ)):=by ring
    _≤(Real.log (P:ℝ)*(Qd:ℝ))*((eNum:ℝ)*(P:ℝ)):=
         mul_le_mul_of_nonneg_right his hbr
    _=(eNum:ℝ)*Real.log (P:ℝ)*(Qd:ℝ)*(P:ℝ):=by ring
  have heB:(0:ℝ)<(eDen:ℝ):=by positivity
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ heB]
  nlinarith
 have hp4:Real.log ((σ 1 n:ℝ)/(n:ℝ))≤
  (C:ℝ)/(Qd:ℝ)+((eNum:ℝ)/(eDen:ℝ))*Real.log (n:ℝ):=by
  have h1:=Qbx hn (P:=P) (ε:=(eNum:ℝ)/(eDen:ℝ))
   (bound:=fun p=>(Qe eNum eDen p:ℝ)/(Qd:ℝ))
   (fun p hp _ a=>QbV hp haD a)
   (fun p hp hPp a=>QbT hp hP hPp (by positivity) hoH a)
   (fun _=>by positivity)
  have h2:∑ p∈range P,(Qe eNum eDen p:ℝ)/(Qd:ℝ)≤
   (C:ℝ)/(Qd:ℝ):=by
   rw [←Finset.sum_div]
   gcongr
   exact_mod_cast hsum
  linarith
 obtain ⟨hcW,hlN⟩:=Qbe haD hu
 obtain ⟨_,hlG⟩:=Qbe haD hv
 have hmA:=Qbt hcW hlo hhi hlN hlG
 have hdE:Real.log ((σ 1 n:ℝ)/(n:ℝ))<
  Real.eulerMascheroniConstant+Real.log (Real.log (Real.log (n:ℝ))):=by linarith
 have heY:0<Real.log (Real.log (n:ℝ)):=by
  have h1:1<Real.log (n:ℝ):=by
   have:(1:ℝ)<Real.exp 1:=Real.one_lt_exp_iff.mpr zero_lt_one
   linarith [hcW.trans_le hlo]
  exact Real.log_pos h1
 have hav:0<(σ 1 n:ℝ)/(n:ℝ):=by
  have h1:1≤σ 1 n:=by
   rw [ArithmeticFunction.sigma_apply]
   simp only [pow_one]
   exact Finset.single_le_sum (f:=fun d:ℕ=>d) (fun _ _=>Nat.zero_le _)
    (Nat.one_mem_divisors.mpr (by omega))
  exact div_pos (by exact_mod_cast h1) (by positivity)
 have hcx:(σ 1 n:ℝ)/(n:ℝ)<
  Real.exp Real.eulerMascheroniConstant*Real.log (Real.log (n:ℝ)):=by
  have:=Real.exp_lt_exp.mpr hdE
  rwa [Real.exp_log hav,Real.exp_add,Real.exp_log heY] at this
 have hE:(0:ℝ)<(n:ℝ):=by positivity
 rw [div_lt_iff₀ hE] at hcx
 linarith
private lemma Ql {f:ℕ→ℕ} {P d:ℕ} (hP:P≤2^d):
 ∑ p∈range P,f p≤ QA f d 0:=by
 rw [Qco]
 simp only [Nat.zero_add]
 exact Finset.sum_le_sum_of_subset (Finset.range_mono hP)
private lemma Qg {f:ℕ→ℕ} {a d:ℕ}:
 ∑ p∈range (a+2^d),f p=(∑ p∈range a,f p)+QA f d a:=by
 rw [Finset.sum_range_add,Qco]
private lemma QS {f:ℕ→ℕ} {P Q:ℕ} (hPQ:P≤Q):
 ∑ p∈range P,f p≤∑ p∈range Q,f p:=
 Finset.sum_le_sum_of_subset (Finset.range_mono hPQ)
private lemma Qc9:∑ p∈range 12,Qe 3419 100000 p≤105854602:=
 (Ql (d:=4) (by norm_num)).trans (by decide)
private lemma QcZ:∑ p∈range 22,Qe 31 2000 p≤133734932:=
 (Ql (d:=5) (by norm_num)).trans (by decide)
private lemma Qda:∑ p∈range 44,Qe 1509 250000 p≤161828742:=
 (Ql (d:=6) (by norm_num)).trans (by decide)
private lemma Qdf:∑ p∈range 91,Qe 2457 1000000 p≤184232716:=
 (Ql (d:=7) (by norm_num)).trans (by decide)
private lemma Qdc:∑ p∈range 172,Qe 567 500000 p≤200848412:=
 (Ql (d:=8) (by norm_num)).trans (by decide)
private lemma Qc2:∑ p∈range 305,Qe 1437 2500000 p≤213810963:=
 (Ql (d:=9) (by norm_num)).trans (by decide)
private lemma Qc8:∑ p∈range 501,Qe 1609 5000000 p≤223714883:=
 (Ql (d:=9) (by norm_num)).trans (by decide)
private lemma Qc1:∑ p∈range 781,Qe 481 2500000 p≤231839360:=
 (Ql (d:=10) (by norm_num)).trans (by decide)
private lemma Qc5:∑ p∈range 1197,Qe 1179 10000000 p≤239086639:=by
 refine (QS (Q:=1024+2^8) (by norm_num)).trans ?_
 rw [Qg]
 have h0:∑ p∈range 1024,Qe 1179 10000000 p≤238896025:=
  (Ql (d:=10) (by norm_num)).trans (by decide)
 have h1:QA (Qe 1179 10000000) 8 1024≤190614:=by decide
 omega
private lemma Qdb:∑ p∈range 1737,Qe 193 2500000 p≤244993406:=by
 refine (QS (Q:=1024+2^10) (by norm_num)).trans ?_
 rw [Qg]
 have h0:∑ p∈range 1024,Qe 193 2500000 p≤243179284:=
  (Ql (d:=10) (by norm_num)).trans (by decide)
 have h1:QA (Qe 193 2500000) 10 1024≤1814122:=by decide
 omega
private lemma Qde:∑ p∈range 2393,Qe 1343 25000000 p≤249797744:=by
 refine (QS (Q:=(1024+2^10)+2^9) (by norm_num)).trans ?_
 rw [Qg,Qg]
 have h0:∑ p∈range 1024,Qe 1343 25000000 p≤245675262:=
  (Ql (d:=10) (by norm_num)).trans (by decide)
 have h1:QA (Qe 1343 25000000) 10 1024≤3956245:=by decide
 have h2:QA (Qe 1343 25000000) 9 (1024+2^10)≤166237:=by decide
 omega
private lemma Qdd:∑ p∈range 3259,Qe 1897 50000000 p≤254224083:=by
 refine (QS (Q:=((1024+2^10)+2^10)+2^8) (by norm_num)).trans ?_
 rw [Qg,Qg,Qg]
 have h0:∑ p∈range 1024,Qe 1897 50000000 p≤247375011:=
  (Ql (d:=10) (by norm_num)).trans (by decide)
 have h1:QA (Qe 1897 50000000) 10 1024≤5536719:=by decide
 have h2:QA (Qe 1897 50000000) 10 (1024+2^10)≤1292774:=by decide
 have h3:QA (Qe 1897 50000000) 8 ((1024+2^10)+2^10)≤19579:=by decide
 omega
private lemma Qc3:∑ p∈range 4243,Qe 1411 50000000 p≤257852423:=by
 refine (QS (Q:=(((1024+2^10)+2^10)+2^10)+2^8) (by norm_num)).trans ?_
 rw [Qg,Qg,Qg,Qg]
 have h0:∑ p∈range 1024,Qe 1411 50000000 p≤248435203:=
  (Ql (d:=10) (by norm_num)).trans (by decide)
 have h1:QA (Qe 1411 50000000) 10 1024≤6510234:=by decide
 have h2:QA (Qe 1411 50000000) 10 (1024+2^10)≤2283255:=by decide
 have h3:QA (Qe 1411 50000000) 10 ((1024+2^10)+2^10)≤616209:=by decide
 have h4:QA (Qe 1411 50000000) 8 (((1024+2^10)+2^10)+2^10)≤7522:=by decide
 omega
private lemma Qc4:∑ p∈range 5466,Qe 1063 50000000 p≤261214655:=by
 refine (QS (Q:=((((1024+2^10)+2^10)+2^10)+2^10)+2^9) (by norm_num)).trans ?_
 rw [Qg,Qg,Qg,
  Qg,Qg]
 have h0:∑ p∈range 1024,Qe 1063 50000000 p≤249204900:=
  (Ql (d:=10) (by norm_num)).trans (by decide)
 have h1:QA (Qe 1063 50000000) 10 1024≤7207330:=by decide
 have h2:QA (Qe 1063 50000000) 10 (1024+2^10)≤2992490:=by decide
 have h3:QA (Qe 1063 50000000) 10 ((1024+2^10)+2^10)≤1328137:=by decide
 have h4:QA (Qe 1063 50000000) 10 (((1024+2^10)+2^10)+2^10)≤459919:=by decide
 have h5:QA (Qe 1063 50000000) 9 ((((1024+2^10)+2^10)+2^10)+2^10)≤21879:=by decide
 omega
private lemma QcL {n:ℕ} (hn:10080≤n) (hhi:Real.log (n:ℝ)≤6000):
 (σ 1 n:ℝ)<Real.exp Real.eulerMascheroniConstant*(n:ℝ)*Real.log (Real.log (n:ℝ)):=by
 have hn1:1≤n:=by omega
 have hqb:(9218:ℝ)/(1000:ℝ)≤Real.log (n:ℝ):=by
  have h1:=QM 5 (by omega : 1≤10080)
  have h2:921800000≤Qf 5 10080:=by decide
  have h2R:(921800000:ℝ)≤(Qf 5 10080:ℝ):=by exact_mod_cast h2
  have hM:(Qd:ℝ)=100000000:=by dsimp only [Qd]; norm_num
  rw [hM] at h1
  have hnu:(10080:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  have hai:=Real.log_le_log (by norm_num : (0 : ℝ)<10080) hnu
  have hc:((10080:ℕ):ℝ)=(10080:ℝ):=by norm_num
  rw [hc] at h1
  linarith
 set u:=Real.log (n:ℝ)
 by_cases h1:u≤(759:ℝ)/50
 ·exact Qw 9218 1000 759 50 (by omega) (by omega) (by decide) Qc9 (by decide) (by decide) hn1 hqb h1
 by_cases h2:u≤(1489:ℝ)/50
 ·exact Qw 759 50 1489 50 (by omega) (by omega) (by decide) QcZ (by decide) (by decide) hn1 (by linarith) h2
 by_cases h3:u≤(629:ℝ)/10
 ·exact Qw 1489 50 629 10 (by omega) (by omega) (by decide) Qda (by decide) (by decide) hn1 (by linarith) h3
 by_cases h4:u≤(637:ℝ)/5
 ·exact Qw 629 10 637 5 (by omega) (by omega) (by decide) Qdf (by decide) (by decide) hn1 (by linarith) h4
 by_cases h5:u≤(233:ℝ)/1
 ·exact Qw 637 5 233 1 (by omega) (by omega) (by decide) Qdc (by decide) (by decide) hn1 (by linarith) (by simpa using h5)
 by_cases h6:u≤(395:ℝ)/1
 ·exact Qw 233 1 395 1 (by omega) (by omega) (by decide) Qc2 (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h6)
 by_cases h7:u≤(636:ℝ)/1
 ·exact Qw 395 1 636 1 (by omega) (by omega) (by decide) Qc8 (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h7)
 by_cases h8:u≤(974:ℝ)/1
 ·exact Qw 636 1 974 1 (by omega) (by omega) (by decide) Qc1 (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h8)
 by_cases h9:u≤(1458:ℝ)/1
 ·exact Qw 974 1 1458 1 (by omega) (by omega) (by decide) Qc5 (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h9)
 by_cases h10:u≤(2072:ℝ)/1
 ·exact Qw 1458 1 2072 1 (by omega) (by omega) (by decide) Qdb (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h10)
 by_cases h11:u≤(2820:ℝ)/1
 ·exact Qw 2072 1 2820 1 (by omega) (by omega) (by decide) Qde (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h11)
 by_cases h12:u≤(3785:ℝ)/1
 ·exact Qw 2820 1 3785 1 (by omega) (by omega) (by decide) Qdd (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h12)
 by_cases h13:u≤(4875:ℝ)/1
 ·exact Qw 3785 1 4875 1 (by omega) (by omega) (by decide) Qc3 (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h13)
 ·exact Qw 4875 1 6000 1 (by omega) (by omega) (by decide) Qc4 (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using hhi)
private lemma QbB (a:ℕ→ℝ) (f f':ℝ→ℝ):
 ∀ (k:ℕ) {x R:ℝ},1≤x→x≤R→⌊R⌋₊-⌊x⌋₊=k→
  (∀ t∈Set.Icc x R,HasDerivAt f (f' t) t)→ ContinuousOn f' (Set.Icc x R)→
  IntervalIntegrable (fun t=>(∑ n∈Icc 1 ⌊t⌋₊,a n)*f' t) volume x R∧
  ∑ n∈Ioc ⌊x⌋₊ ⌊R⌋₊,a n*f n=
   (∑ n∈Icc 1 ⌊R⌋₊,a n)*f R-(∑ n∈Icc 1 ⌊x⌋₊,a n)*f x-
   ∫ t in x..R,(∑ n∈Icc 1 ⌊t⌋₊,a n)*f' t:=by
 intro k
 induction k with
 | zero=>
  intro x R hx hxR hac hJ hf'
  have hg1:⌊R⌋₊=⌊x⌋₊:=le_antisymm (by omega) (Nat.floor_mono hxR)
  have hae:∀ᵐ t ∂volume,t∈Set.uIoc x R→
   (∑ n∈Icc 1 ⌊t⌋₊,a n)*f' t=(∑ n∈Icc 1 ⌊x⌋₊,a n)*f' t:=by
   have hne:∀ᵐ t ∂volume,t≠R:=by
    rw [ae_iff]; simp
   filter_upwards [hne] with t htR ht
   rw [Set.uIoc_of_le hxR] at ht
   have hcS:⌊t⌋₊=⌊x⌋₊:=le_antisymm
    (by rw [←hg1]; exact Nat.floor_mono ht.2) (Nat.floor_mono ht.1.le)
   rw [hcS]
  have hkT:IntervalIntegrable (fun t=>(∑ n∈Icc 1 ⌊x⌋₊,a n)*f' t) volume x R:=
   (hf'.const_mul _).intervalIntegrable_of_Icc hxR
  have hint:IntervalIntegrable (fun t=>(∑ n∈Icc 1 ⌊t⌋₊,a n)*f' t) volume x R:=
   hkT.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
    (by filter_upwards [hae] with t ht h; exact (ht h).symm))
  have hI:∫ t in x..R,(∑ n∈Icc 1 ⌊t⌋₊,a n)*f' t=
   (∑ n∈Icc 1 ⌊x⌋₊,a n)*(f R-f x):=by
   rw [intervalIntegral.integral_congr_ae hae,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
     (fun t ht=>hJ t (by rwa [Set.uIcc_of_le hxR] at ht))
     (hf'.intervalIntegrable_of_Icc hxR)]
  refine ⟨hint,?_⟩
  rw [hg1,Finset.Ioc_eq_empty (lt_irrefl _),Finset.sum_empty,hI]
  ring
 | succ k ih=>
  intro x R hx hxR hac hJ hf'
  have hlY:⌊x⌋₊<⌊R⌋₊:=by omega
  set m:ℕ:=⌊x⌋₊+1
  have hxm:x<(m:ℝ):=by
   have:=Nat.lt_floor_add_one x; exact_mod_cast this
  have hmR:(m:ℝ)≤R:=by
   have hfA:m≤⌊R⌋₊:=hlY
   exact (Nat.cast_le.mpr hfA).trans (Nat.floor_le (by linarith))
  have hjw:⌊(m:ℝ)⌋₊=m:=Nat.floor_natCast m
  have hbz:Set.Icc x (m:ℝ)⊆Set.Icc x R:=Set.Icc_subset_Icc_right hmR
  have hb4:Set.Icc (m:ℝ) R⊆Set.Icc x R:=Set.Icc_subset_Icc_left hxm.le
  have hlv:∀ᵐ t ∂volume,t∈Set.uIoc x (m:ℝ)→
   (∑ n∈Icc 1 ⌊t⌋₊,a n)*f' t=(∑ n∈Icc 1 ⌊x⌋₊,a n)*f' t:=by
   have hne:∀ᵐ t ∂volume,t≠(m:ℝ):=by rw [ae_iff]; simp
   filter_upwards [hne] with t htm ht
   rw [Set.uIoc_of_le hxm.le] at ht
   have hoa:t<(m:ℝ):=lt_of_le_of_ne ht.2 htm
   have hcS:⌊t⌋₊=⌊x⌋₊:=le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.floor_lt (by linarith [ht.1])).mpr (by exact_mod_cast hoa)))
    (Nat.floor_mono ht.1.le)
   rw [hcS]
  have hnm:IntervalIntegrable (fun t=>(∑ n∈Icc 1 ⌊x⌋₊,a n)*f' t) volume x (m:ℝ):=
   ((hf'.mono hbz).const_mul _).intervalIntegrable_of_Icc hxm.le
  have haV:IntervalIntegrable (fun t=>(∑ n∈Icc 1 ⌊t⌋₊,a n)*f' t) volume x (m:ℝ):=
   hnm.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
    (by filter_upwards [hlv] with t ht h; exact (ht h).symm))
  have hI1:∫ t in x..(m:ℝ),(∑ n∈Icc 1 ⌊t⌋₊,a n)*f' t=
   (∑ n∈Icc 1 ⌊x⌋₊,a n)*(f m-f x):=by
   rw [intervalIntegral.integral_congr_ae hlv,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
     (fun t ht=>hJ t (hbz (by rwa [Set.uIcc_of_le hxm.le] at ht)))
     ((hf'.mono hbz).intervalIntegrable_of_Icc hxm.le)]
  have ⟨ha2,hI2⟩:=ih (by linarith : (1 : ℝ)≤(m : ℝ)) hmR (by rw [hjw]; omega)
   (fun t ht=>hJ t (hb4 ht)) (hf'.mono hb4)
  rw [hjw] at hI2
  refine ⟨haV.trans ha2,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals haV ha2,hI1]
  have hqq:Ioc ⌊x⌋₊ ⌊R⌋₊=insert m (Ioc m ⌊R⌋₊):=by
   ext n; simp only [mem_Ioc,mem_insert]; omega
  have hlz:m∉Ioc m ⌊R⌋₊:=by simp
  have hmi:∑ n∈Icc 1 m,a n=(∑ n∈Icc 1 ⌊x⌋₊,a n)+a m:=
   Finset.sum_Icc_succ_top (by omega : 1≤ m) a
  rw [hqq,Finset.sum_insert hlz,hI2,hmi]
  ring
private lemma Qca (a:ℕ→ℝ) (f f':ℝ→ℝ) {x R:ℝ} (hx:1≤x) (hxR:x≤R)
 (hJ:∀ t∈Set.Icc x R,HasDerivAt f (f' t) t) (hf':ContinuousOn f' (Set.Icc x R)):
 ∑ n∈Ioc ⌊x⌋₊ ⌊R⌋₊,a n*f n=
  (∑ n∈Icc 1 ⌊R⌋₊,a n)*f R-(∑ n∈Icc 1 ⌊x⌋₊,a n)*f x-
  ∫ t in x..R,(∑ n∈Icc 1 ⌊t⌋₊,a n)*f' t:=
 (QbB a f f' (⌊R⌋₊-⌊x⌋₊) hx hxR rfl hJ hf').2
private noncomputable def Qr (x:ℝ):ℝ:=
 ∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,Real.log (p:ℝ)
private lemma Qv:Monotone Qc:=by
 intro x y hxy
 dsimp only [Qc]
 exact Finset.sum_le_sum_of_subset_of_nonneg
  (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
  (fun _ _ _=>ArithmeticFunction.vonMangoldt_nonneg)
private lemma Qac
 (haa:∀ x:ℝ,3000≤x→
  |Qm x-x^2/2+Real.log (2*Real.pi)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2))
 {t:ℝ} (ht:3400≤t):
 (93/100:ℝ)*t≤Qc t∧Qc t≤(107/100:ℝ)*t:=by
 have ht0:0<t:=by linarith
 have hr9:(76/10:ℝ)≤t^((1:ℝ)/4):=by
  have h1:((76/10:ℝ)^(4:ℕ))≤t:=by norm_num; linarith
  have h2:((76/10:ℝ)^(4:ℝ))^((1:ℝ)/4)≤t^((1:ℝ)/4):=
   Real.rpow_le_rpow (by positivity) (by exact_mod_cast h1) (by norm_num)
  rwa [←Real.rpow_mul (by norm_num),show (4 : ℝ)*((1 : ℝ)/4)=1 by norm_num,
   Real.rpow_one] at h2
 have hsq:Real.sqrt (3/50:ℝ)≤245/1000:=by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num
 have hcs:0<Real.sqrt (3/50:ℝ):=Real.sqrt_pos.mpr (by norm_num)
 set h:=2*Real.sqrt (3/50:ℝ)*t^((3:ℝ)/4)
 have hda:0<h:=by positivity
 have hdk:t^((3:ℝ)/4)*t^((1:ℝ)/4)=t:=by
  rw [←Real.rpow_add ht0]; norm_num
 have hfi:t^((3:ℝ)/2)=t^((3:ℝ)/4)*t^((3:ℝ)/4):=by
  rw [←Real.rpow_add ht0]; norm_num
 have hoV:h≤t/10:=by
  have h1:2*Real.sqrt (3/50:ℝ)≤(76/10:ℝ)/10:=by linarith
  have h2:2*Real.sqrt (3/50:ℝ)*t^((3:ℝ)/4)≤
   (t^((1:ℝ)/4)/10)*t^((3:ℝ)/4):=
   mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith [hdk]
 have hpQ:3000≤t-h:=by linarith
 have hcD:0<Real.log (2*Real.pi):=Real.log_pos (by linarith [Real.pi_gt_d4])
 have hcR:Real.log (2*Real.pi)≤21/10:=by
  have hei:2*Real.pi≤2^(3:ℕ):=by linarith [Real.pi_lt_d4]
  have:=Real.log_le_log (by positivity) hei
  rw [Real.log_pow] at this
  push_cast at this
  linarith [Real.log_two_lt_d9]
 set s:=Real.sqrt (3/50:ℝ)
 have hjv:s*s=3/50:=Real.mul_self_sqrt (by norm_num)
 have hkJ:h*Qc t≤Qm (t+h)-Qm t:=by
  have hac:Qm (t+h)-Qm t=∫ u in t..(t+h),Qc u:=by
   dsimp only [Qm]
   have h1:=intervalIntegral.integral_add_adjacent_intervals
    (Qv.intervalIntegrable (μ:=volume) (a:=0) (b:=t))
    (Qv.intervalIntegrable (μ:=volume) (a:=t) (b:=t+h))
   linarith
  rw [hac]
  calc h*Qc t=∫ _u in t..(t+h),Qc t:=by simp [intervalIntegral.integral_const]
   _≤∫ u in t..(t+h),Qc u:=
        intervalIntegral.integral_mono_on (by linarith)
         intervalIntegrable_const (Qv.intervalIntegrable (μ:=volume))
         (fun u hu=>Qv hu.1)
 have hh8:(t+h)^((3:ℝ)/2)≤(116/100:ℝ)*t^((3:ℝ)/2):=by
  have h1:t+h≤(11/10:ℝ)*t:=by linarith
  have h2:(t+h)^((3:ℝ)/2)≤((11/10:ℝ)*t)^((3:ℝ)/2):=
   Real.rpow_le_rpow (by linarith) h1 (by norm_num)
  rw [Real.mul_rpow (by norm_num) ht0.le] at h2
  have h11:(11/10:ℝ)^((3:ℝ)/2)≤116/100:=by
   rw [show ((3:ℝ)/2)=(3:ℝ)*(1/2) by norm_num,Real.rpow_mul (by norm_num),
    ←Real.sqrt_eq_rpow]
   rw [Real.sqrt_le_left (by norm_num)]
   norm_num
  exact h2.trans (mul_le_mul_of_nonneg_right h11 (by positivity))
 have hub:Qc t≤(107/100:ℝ)*t:=by
  have e1:=(abs_le.mp (haa (t+h) (by linarith))).2
  have e2:=(abs_le.mp (haa t (by linarith))).1
  have hX:h*Qc t≤h*t+h^2/2-Real.log (2*Real.pi)*h+
   (3/50:ℝ)*(216/100:ℝ)*t^((3:ℝ)/2):=by
   have hiq:(t+h)^2/2-t^2/2=h*t+h^2/2:=by ring
   nlinarith [hkJ,hh8]
  have hco:(3/50:ℝ)*(216/100:ℝ)*t^((3:ℝ)/2)=
   h*((108/100:ℝ)*s*t^((3:ℝ)/4)):=by
   have hh:h=2*s*t^((3:ℝ)/4):=rfl
   rw [hh,hfi,←hjv]; ring
  have hck:Qc t≤t+h/2-Real.log (2*Real.pi)+
   (108/100:ℝ)*s*t^((3:ℝ)/4):=by
   nlinarith [hX,hco]
  have hbr:h/2+(108/100:ℝ)*s*t^((3:ℝ)/4)≤(7/100:ℝ)*t:=by
   have hrq:(208/100:ℝ)*s≤(7/100:ℝ)*(76/10:ℝ):=by linarith
   have het:(208/100:ℝ)*s*t^((3:ℝ)/4)≤
    (7/100:ℝ)*t^((1:ℝ)/4)*t^((3:ℝ)/4):=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
   have hh:h=2*s*t^((3:ℝ)/4):=rfl
   rw [hh]; linarith [hdk,het]
  linarith
 have hj4:Qm t-Qm (t-h)≤h*Qc t:=by
  have hac:Qm t-Qm (t-h)=∫ u in (t-h)..t,Qc u:=by
   dsimp only [Qm]
   have h1:=intervalIntegral.integral_add_adjacent_intervals
    (Qv.intervalIntegrable (μ:=volume) (a:=0) (b:=t-h))
    (Qv.intervalIntegrable (μ:=volume) (a:=t-h) (b:=t))
   linarith
  rw [hac]
  calc ∫ u in (t-h)..t,Qc u
   ≤∫ _u in (t-h)..t,Qc t:=
        intervalIntegral.integral_mono_on (by linarith)
         (Qv.intervalIntegrable (μ:=volume)) intervalIntegrable_const
         (fun u hu=>Qv hu.2)
   _=h*Qc t:=by simp [intervalIntegral.integral_const]
 have hlb:(93/100:ℝ)*t≤Qc t:=by
  have e1:=(abs_le.mp (haa t (by linarith))).1
  have e2:=(abs_le.mp (haa (t-h) hpQ)).2
  have hhb:(t-h)^((3:ℝ)/2)≤t^((3:ℝ)/2):=
   Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hX:h*t-h^2/2-Real.log (2*Real.pi)*h-
   (3/50:ℝ)*2*t^((3:ℝ)/2)≤h*Qc t:=by
   have hiq:t^2/2-(t-h)^2/2=h*t-h^2/2:=by ring
   nlinarith [hj4,hhb]
  have hco:(3/50:ℝ)*2*t^((3:ℝ)/2)=h*(s*t^((3:ℝ)/4)):=by
   have hh:h=2*s*t^((3:ℝ)/4):=rfl
   rw [hh,hfi,←hjv]; ring
  have hiI:t-h/2-Real.log (2*Real.pi)-s*t^((3:ℝ)/4)≤Qc t:=by
   nlinarith [hX,hco]
  have h2t:2*s*t^((3:ℝ)/4)≤(65/1000:ℝ)*t:=by
   have h1:2*s≤(65/1000:ℝ)*(76/10:ℝ):=by linarith
   have h2:2*s*t^((3:ℝ)/4)≤((65/1000:ℝ)*t^((1:ℝ)/4))*t^((3:ℝ)/4):=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
   linarith [hdk]
  have hh:h=2*s*t^((3:ℝ)/4):=rfl
  rw [hh] at hiI
  linarith
 exact ⟨hlb,hub⟩
private def Qz:ℕ→ℕ→ℕ→ℕ→Option (ℕ×ℕ)
 | 0,n,thLo,thHi=>
  let thLo':=if QQ n then thLo+Qf 3 n else thLo
  let thHi':=if QQ n then thHi+Qx 3 n else thHi
  if decide (thHi'≤n*Qd) &&
   (if 101≤n then decide (84*(n+1)*(Qd/100)≤thLo') else true)
  then some (thLo',thHi') else none
 | d+1,n,thLo,thHi=>
  match Qz d n thLo thHi with
  | none=>none
  | some (lo1,hi1)=>Qz d (n+2^d) lo1 hi1
private def QJ (N:ℕ):ℕ:=
 ∑ p∈(Icc 1 N).filter Nat.Prime,Qf 3 p
private def QN (N:ℕ):ℕ:=
 ∑ p∈(Icc 1 N).filter Nat.Prime,Qx 3 p
private lemma QbP (N:ℕ):
 (QJ N:ℝ)/(Qd:ℝ)≤Qr (N:ℝ)∧
 Qr (N:ℝ)≤(QN N:ℝ)/(Qd:ℝ):=by
 dsimp only [Qr,QJ,QN]
 rw [Nat.floor_natCast,Nat.cast_sum,Nat.cast_sum,Finset.sum_div,Finset.sum_div]
 constructor
 ·refine Finset.sum_le_sum fun p hp=>QM 3 (by have:=(Finset.mem_filter.mp hp).2.two_le; omega)
 ·refine Finset.sum_le_sum fun p hp=>Qba 3 (by have:=(Finset.mem_filter.mp hp).2.two_le; omega)
private lemma QcK (n:ℕ) (hn:n<6561):
 (if QQ n then (if n=0 then 0 else QJ (n-1))+Qf 3 n
  else (if n=0 then 0 else QJ (n-1)))=QJ n∧
 (if QQ n then (if n=0 then 0 else QN (n-1))+Qx 3 n
  else (if n=0 then 0 else QN (n-1)))=QN n:=by
 have hfL:QQ n=true↔n.Prime:=⟨QbS hn,Qbd⟩
 rcases Nat.eq_zero_or_pos n with rfl | hD
 ·simp [QQ,QJ,QN]
 ·simp only [Nat.ne_of_gt hD,↓reduceIte]
  have hdD:Icc 1 n=insert n (Icc 1 (n-1)):=by
   ext x; simp only [mem_Icc,mem_insert]; omega
  constructor
  ·dsimp only [QJ]; rw [hdD,Finset.filter_insert]
   by_cases hp:n.Prime
   ·rw [if_pos (hfL.mpr hp),if_pos hp,Finset.sum_insert (by simp; omega)]; ring
   ·rw [Bool.eq_false_iff.mpr (fun h=>hp (hfL.mp h)),if_neg (by decide),if_neg hp]
  ·dsimp only [QN]; rw [hdD,Finset.filter_insert]
   by_cases hp:n.Prime
   ·rw [if_pos (hfL.mpr hp),if_pos hp,Finset.sum_insert (by simp; omega)]; ring
   ·rw [Bool.eq_false_iff.mpr (fun h=>hp (hfL.mp h)),if_neg (by decide),if_neg hp]
private lemma QG:
 ∀ d n thLo thHi endLo endHi,
  n+2^d≤3584→
  (thLo=if n=0 then 0 else QJ (n-1))→
  (thHi=if n=0 then 0 else QN (n-1))→
  Qz d n thLo thHi=some (endLo,endHi)→
  (endLo=QJ (n+2^d-1)∧endHi=QN (n+2^d-1))∧
  ∀ k,n≤k→k<n+2^d→
   QN k≤k*Qd∧(101≤k→84*(k+1)*(Qd/100)≤QJ k):=by
 intro d
 induction d with
 | zero=>
  intro n thLo thHi endLo endHi haq hlo hhi haK
  dsimp only [Qz] at haK
  have hst:=QcK n (by omega)
  rw [hlo,hhi,hst.1,hst.2] at haK
  by_cases hok:(decide (QN n≤n*Qd) &&
   (if 101≤n then decide (84*(n+1)*(Qd/100)≤QJ n) else true))=true
  ·rw [if_pos hok] at haK
   simp only [Option.some.injEq,Prod.mk.injEq] at haK
   rw [Bool.and_eq_true] at hok
   have hov:QN n≤n*Qd:=of_decide_eq_true hok.1
   have hnL:101≤n→84*(n+1)*(Qd/100)≤QJ n:=fun hqm=>by
    have h2:=hok.2; rw [if_pos hqm] at h2; exact of_decide_eq_true h2
   refine ⟨⟨?_,?_⟩,fun k hk1 hk2=>?_⟩
   ·have:n+2^0-1=n:=by omega
    rw [this]; exact haK.1.symm
   ·have:n+2^0-1=n:=by omega
    rw [this]; exact haK.2.symm
   ·have:k=n:=by omega
    subst this; exact ⟨hov,hnL⟩
  ·rw [if_neg hok] at haK; cases haK
 | succ d ih=>
  intro n thLo thHi endLo endHi haq hlo hhi haK
  dsimp only [Qz] at haK
  cases hm:Qz d n thLo thHi with
  | none=>rw [hm] at haK; cases haK
  | some p=>
   rw [hm] at haK
   rcases p with ⟨lo1,hi1⟩
   have h2d:2^(d+1)=2^d+2^d:=by ring
   have hrO:0<2^d:=Nat.two_pow_pos d
   have r1:=ih n thLo thHi lo1 hi1 (by omega) hlo hhi hm
   have hgD:n+2^d≠0:=by have:=Nat.two_pow_pos d; omega
   have r2:=ih (n+2^d) lo1 hi1 endLo endHi (by omega)
    (by rw [if_neg hgD]; exact r1.1.1)
    (by rw [if_neg hgD]; exact r1.1.2) haK
   refine ⟨⟨?_,?_⟩,fun k hk1 hk2=>?_⟩
   ·convert r2.1.1 using 2; omega
   ·convert r2.1.2 using 2; omega
   ·by_cases hlt:k<n+2^d
    ·exact r1.2 k hk1 hlt
    ·exact r2.2 k (by omega) (by omega)
private lemma Qdo:Qz 9 0 0 0=some (48700536083,48700753616):=by decide
private lemma Qdt:Qz 9 512 48700536083 48700753616=some (98393381226,98393786903):=by decide
private lemma Qdp:Qz 9 1024 98393381226 98393786903=some (148412029767,148412440342):=by decide
private lemma Qdr:Qz 9 1536 148412029767 148412440342=some (198550010362,198550736765):=by decide
private lemma Qdu:Qz 9 2048 198550010362 198550736765=some (249630461234,249631188666):=by decide
private lemma Qdv:Qz 9 2560 249630461234 249631188666=some (300451156643,300451891800):=by decide
private lemma Qdz:Qz 9 3072 300451156643 300451891800=some (351570440826,351571278924):=by decide
private lemma QaY {k:ℕ} (hk:k<3584):
 QN k≤k*Qd∧(101≤k→84*(k+1)*(Qd/100)≤QJ k):=by
 have r0:=QG 9 0 0 0 _ _ (by omega) rfl rfl Qdo
 have r1:=QG 9 512 _ _ _ _ (by omega) (by simpa using r0.1.1) (by simpa using r0.1.2) Qdt
 have r2:=QG 9 1024 _ _ _ _ (by omega) (by simpa using r1.1.1) (by simpa using r1.1.2) Qdp
 have r3:=QG 9 1536 _ _ _ _ (by omega) (by simpa using r2.1.1) (by simpa using r2.1.2) Qdr
 have r4:=QG 9 2048 _ _ _ _ (by omega) (by simpa using r3.1.1) (by simpa using r3.1.2) Qdu
 have r5:=QG 9 2560 _ _ _ _ (by omega) (by simpa using r4.1.1) (by simpa using r4.1.2) Qdv
 have r6:=QG 9 3072 _ _ _ _ (by omega) (by simpa using r5.1.1) (by simpa using r5.1.2) Qdz
 by_cases h0:k<512; · exact r0.2 k (by omega) h0
 by_cases h1:k<1024; · exact r1.2 k (by omega) h1
 by_cases h2:k<1536; · exact r2.2 k (by omega) h2
 by_cases h3:k<2048; · exact r3.2 k (by omega) h3
 by_cases h4:k<2560; · exact r4.2 k (by omega) h4
 by_cases h5:k<3072; · exact r5.2 k (by omega) h5
 exact r6.2 k (by omega) hk
private lemma Qam {p k:ℕ} (hp:p.Prime) (hk:1≤k):
 (p^k).minFac=p:=by
 have hgt:1<p^k:=Nat.one_lt_pow (by omega) hp.one_lt
 have h2:(p^k).minFac.Prime:=Nat.minFac_prime (Nat.ne_of_gt hgt)
 exact (hp.eq_one_or_self_of_dvd _ (h2.dvd_of_dvd_pow (Nat.minFac_dvd _))).resolve_left h2.ne_one
private lemma QaF (N:ℕ) (F:ℕ→ℝ) (h0:∀ n,¬IsPrimePow n→F n=0):
 ∑ n∈Icc 1 N,F n=
  ∑ p∈(Icc 1 N).filter Nat.Prime,∑ j∈Icc 1 (Nat.log p N),F (p^j):=by
 rw [←Finset.sum_filter_of_ne (p:=IsPrimePow) (fun n _ h=>by
  by_contra hnp; exact h (h0 n hnp))]
 rw [Finset.sum_sigma']
 refine Finset.sum_bij (fun n _=>⟨n.minFac,Nat.log n.minFac n⟩) ?_ ?_ ?_ ?_
 ·intro n hn
  simp only [mem_filter,mem_Icc] at hn
  rcases hn.2 with ⟨p,k,ha6,hbs,rfl⟩
  have hp:p.Prime:=Nat.prime_iff.mpr ha6
  have hce:=Qam hp hbs
  have hag:Nat.log p (p^k)=k:=Nat.log_pow hp.one_lt k
  simp only [Finset.mem_sigma,mem_filter,mem_Icc,hce,hag]
  refine ⟨⟨⟨hp.pos,(Nat.le_self_pow hbs.ne' p).trans hn.1.2⟩,hp⟩,
   hbs,by rw [←hag]; exact Nat.log_mono_right hn.1.2⟩
 ·intro n₁ hn₁ n₂ hn₂ heq
  simp only [mem_filter] at hn₁ hn₂
  rcases hn₁.2 with ⟨p₁,k₁,hp₁,hk₁,rfl⟩
  rcases hn₂.2 with ⟨p₂,k₂,hp₂,hk₂,rfl⟩
  have hp1:p₁.Prime:=Nat.prime_iff.mpr hp₁
  have hp2:p₂.Prime:=Nat.prime_iff.mpr hp₂
  simp only [Qam hp1 hk₁,Qam hp2 hk₂,
   Nat.log_pow hp1.one_lt,Nat.log_pow hp2.one_lt,Sigma.mk.injEq] at heq
  rcases heq with ⟨rfl,hk⟩
  rw [eq_of_heq hk]
 ·intro ⟨p,j⟩ hpj
  simp only [Finset.mem_sigma,mem_filter,mem_Icc] at hpj
  rcases hpj with ⟨⟨⟨_,hpN⟩,hp⟩,hj1,hj2⟩
  have hN0:N≠0:=by have:=hp.two_le; omega
  have hmv:p^j≤N:=
   (Nat.pow_le_pow_right hp.pos hj2).trans (Nat.pow_log_le_self p hN0)
  exact ⟨p^j,by simp only [mem_filter,mem_Icc]; exact ⟨⟨Nat.one_le_pow j p hp.pos,hmv⟩,
   hp.isPrimePow.pow (by omega)⟩,by simp only [Qam hp hj1,Nat.log_pow hp.one_lt]⟩
 ·intro n hn
  simp only [mem_filter] at hn
  rcases hn.2 with ⟨p,k,ha6,hbs,rfl⟩
  have hp:p.Prime:=Nat.prime_iff.mpr ha6
  simp only [Qam hp hbs,Nat.log_pow hp.one_lt]
private lemma Qaj (x:ℝ):
 Qc x=∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(Nat.log p ⌊x⌋₊:ℝ)*Real.log (p:ℝ):=by
 dsimp only [Qc]
 rw [QaF ⌊x⌋₊ (fun n=>Λ n)
  (fun n h=>ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)]
 refine Finset.sum_congr rfl fun p hp=>?_
 have hpr:=(Finset.mem_filter.mp hp).2
 have heq:∑ j∈Icc 1 (Nat.log p ⌊x⌋₊),Λ (p^j)=
  ∑ _j∈Icc 1 (Nat.log p ⌊x⌋₊),Real.log (p:ℝ):=
  Finset.sum_congr rfl fun j hj=>by
   have hj1:j≠0:=by have:=(Finset.mem_Icc.mp hj).1; omega
   rw [ArithmeticFunction.vonMangoldt_apply_pow hj1,ArithmeticFunction.vonMangoldt_apply_prime hpr]
 rw [heq]; simp [Finset.sum_const,Nat.card_Icc]
private lemma Qcd (x:ℝ):
 Qs x=∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,
  ∑ j∈Icc 1 (Nat.log p ⌊x⌋₊),1/((j:ℝ)*(p:ℝ)^j):=by
 dsimp only [Qs]
 rw [QaF ⌊x⌋₊ (fun n=>Λ n/((n:ℝ)*Real.log (n:ℝ)))
  (fun n h=>by rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h,zero_div])]
 refine Finset.sum_congr rfl fun p hp=>Finset.sum_congr rfl fun j hj=>?_
 have hpr:=(Finset.mem_filter.mp hp).2
 have hj1:j≠0:=by have:=(Finset.mem_Icc.mp hj).1; omega
 rw [ArithmeticFunction.vonMangoldt_apply_pow hj1,ArithmeticFunction.vonMangoldt_apply_prime hpr]
 have hlp:Real.log (p:ℝ)≠0:=(Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
 rw [Nat.cast_pow,Real.log_pow]
 field_simp
private lemma Qb9 (x:ℝ):Qr x≤Qc x:=by
 rw [Qaj]
 dsimp only [Qr]
 refine Finset.sum_le_sum fun p hp=>?_
 have hp':=Finset.mem_filter.mp hp
 have h1:1≤Nat.log p ⌊x⌋₊:=Nat.log_pos hp'.2.one_lt (Finset.mem_Icc.mp hp'.1).2
 have h1R:(1:ℝ)≤(Nat.log p ⌊x⌋₊:ℝ):=by exact_mod_cast h1
 have hlp:0≤Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp'.2.one_lt.le)
 nlinarith
private lemma Qai
 (haa:∀ x:ℝ,3000≤x→
  |Qm x-x^2/2+Real.log (2*Real.pi)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2))
 {t:ℝ} (ht:101≤t):
 (84/100:ℝ)*t≤Qr t∧Qr t≤(107/100:ℝ)*t:=by
 have hW:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have hb9:∀ u:ℝ,0≤u→Qr u≤(107/100:ℝ)*u:=by
  intro u hu
  by_cases hlf:u<3400
  ·have hfl:⌊u⌋₊<3584:=(Nat.floor_lt hu).mpr (by norm_num; linarith)
   have hb:=(QaY hfl).1
   have hth:=(QbP ⌊u⌋₊).2
   have heq:Qr u=Qr (⌊u⌋₊:ℝ):=by simp [Qr]
   rw [heq]
   have h1:(QN ⌊u⌋₊:ℝ)/(Qd:ℝ)≤(⌊u⌋₊:ℝ):=by
    rw [div_le_iff₀ hW]; exact_mod_cast hb
   have h2:(⌊u⌋₊:ℝ)≤u:=Nat.floor_le hu
   linarith
  ·push Not at hlf
   exact (Qb9 u).trans (Qac haa hlf).2
 refine ⟨?_,hb9 t (by linarith)⟩
 by_cases hnB:t<3400
 ·have hfl:⌊t⌋₊<3584:=(Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
  have hlQ:101≤⌊t⌋₊:=Nat.le_floor (by norm_num; linarith)
  have hb:=(QaY hfl).2 hlQ
  have hth:=(QbP ⌊t⌋₊).1
  have heq:Qr t=Qr (⌊t⌋₊:ℝ):=by simp [Qr]
  rw [heq]
  have h1:(84/100:ℝ)*((⌊t⌋₊:ℝ)+1)≤(QJ ⌊t⌋₊:ℝ)/(Qd:ℝ):=by
   have hbR:(84*((⌊t⌋₊+1:ℕ):ℝ)*((Qd/100:ℕ):ℝ))≤(QJ ⌊t⌋₊:ℝ):=by
    exact_mod_cast hb
   have hFP:((Qd/100:ℕ):ℝ)=(Qd:ℝ)/100:=by dsimp only [Qd]; norm_num
   rw [hFP] at hbR
   rw [le_div_iff₀ hW]
   push_cast at hbR
   linarith
  have h2:t<(⌊t⌋₊:ℝ)+1:=Nat.lt_floor_add_one t
  linarith
 ·push Not at hnB
  have hq5:=(Qac haa hnB).1
  have hac:Qc t-Qr t≤
   Qr (Real.sqrt t)+t^((1:ℝ)/3)*Real.log t:=by
   rw [Qaj]
   dsimp only [Qr]
   rw [←Finset.sum_sub_distrib]
   have ha4:∀ p∈(Icc 1 ⌊t⌋₊).filter Nat.Prime,
    (Nat.log p ⌊t⌋₊:ℝ)*Real.log (p:ℝ)-Real.log (p:ℝ)=
    ((Nat.log p ⌊t⌋₊-1:ℕ):ℝ)*Real.log (p:ℝ):=by
    intro p hp
    have hp':=Finset.mem_filter.mp hp
    have h1:1≤Nat.log p ⌊t⌋₊:=Nat.log_pos hp'.2.one_lt (Finset.mem_Icc.mp hp'.1).2
    rw [Nat.cast_sub h1]; push_cast; ring
   rw [Finset.sum_congr rfl ha4]
   set P:=(Icc 1 ⌊t⌋₊).filter Nat.Prime
   rw [←Finset.sum_filter_add_sum_filter_not P (fun p=>p^3≤⌊t⌋₊)]
   have hgX:∑ p∈P.filter (fun p=>p^3≤⌊t⌋₊),
    ((Nat.log p ⌊t⌋₊-1:ℕ):ℝ)*Real.log (p:ℝ)≤
    t^((1:ℝ)/3)*Real.log t:=by
    have hQ:P.filter (fun p=>p^3≤⌊t⌋₊)⊆Icc 1 ⌊t^((1:ℝ)/3)⌋₊:=by
     intro p hp
     simp only [mem_filter,P,mem_Icc] at hp ⊢
     refine ⟨hp.1.1.1,Nat.le_floor ?_⟩
     have hp3:((p:ℝ)^(3:ℕ))≤t:=by
      have:(p^3:ℝ)≤(⌊t⌋₊:ℝ):=by exact_mod_cast hp.2
      exact_mod_cast this.trans (Nat.floor_le (by linarith))
     have h1:((p:ℝ)^(3:ℝ))^((1:ℝ)/3)≤t^((1:ℝ)/3):=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp3) (by norm_num)
     rwa [←Real.rpow_mul (by positivity),show (3 : ℝ)*((1 : ℝ)/3)=1 by norm_num,
      Real.rpow_one] at h1
    calc ∑ p∈P.filter (fun p=>p^3≤⌊t⌋₊),
          ((Nat.log p ⌊t⌋₊-1:ℕ):ℝ)*Real.log (p:ℝ)
     ≤∑ _p∈P.filter (fun p=>p^3≤⌊t⌋₊),Real.log t:=by
          refine Finset.sum_le_sum fun p hp=>?_
          have hp':=(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1)
          have hdi:⌊t⌋₊≠0:=by have:=hp'.2.two_le; have:=(Finset.mem_Icc.mp hp'.1).2; omega
          have haj:(p:ℝ)^(Nat.log p ⌊t⌋₊)≤t:=by
           have h1:p^Nat.log p ⌊t⌋₊≤⌊t⌋₊:=Nat.pow_log_le_self p hdi
           have h2:((p^Nat.log p ⌊t⌋₊:ℕ):ℝ)≤(⌊t⌋₊:ℝ):=by exact_mod_cast h1
           simpa [Nat.cast_pow] using h2.trans (Nat.floor_le (by linarith))
          have hat:(Nat.log p ⌊t⌋₊:ℝ)*Real.log (p:ℝ)≤Real.log t:=by
           rw [←Real.log_pow]
           exact Real.log_le_log (by have:=hp'.2.pos; positivity) haj
          have h1:1≤Nat.log p ⌊t⌋₊:=Nat.log_pos hp'.2.one_lt (Finset.mem_Icc.mp hp'.1).2
          have hlp:0≤Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp'.2.one_lt.le)
          rw [Nat.cast_sub h1]; push_cast; linarith
     _=((P.filter (fun p=>p^3≤⌊t⌋₊)).card:ℝ)*Real.log t:=by
          rw [Finset.sum_const,nsmul_eq_mul]
     _≤((Icc 1 ⌊t^((1:ℝ)/3)⌋₊).card:ℝ)*Real.log t:=by
          have hgv:(P.filter (fun p=>p^3≤⌊t⌋₊)).card≤(Icc 1 ⌊t^((1:ℝ)/3)⌋₊).card:=
           Finset.card_le_card hQ
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgv) (Real.log_nonneg (by linarith))
     _≤t^((1:ℝ)/3)*Real.log t:=by
          rw [Nat.card_Icc,Nat.add_sub_cancel]
          exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Real.log_nonneg (by linarith))
   have hgR:∑ p∈P.filter (fun p=>¬(p^3≤⌊t⌋₊)),
    ((Nat.log p ⌊t⌋₊-1:ℕ):ℝ)*Real.log (p:ℝ)≤
    ∑ p∈(Icc 1 ⌊Real.sqrt t⌋₊).filter Nat.Prime,Real.log (p:ℝ):=by
    have hlS:∀ p∈P.filter (fun p=>¬(p^3≤⌊t⌋₊)),
     p∉(Icc 1 ⌊Real.sqrt t⌋₊).filter Nat.Prime→
     ((Nat.log p ⌊t⌋₊-1:ℕ):ℝ)*Real.log (p:ℝ)=0:=by
     intro p hp hnot
     simp only [mem_filter,P,mem_Icc] at hp hnot
     have hgt:⌊Real.sqrt t⌋₊<p:=by
      by_contra hle; exact hnot ⟨⟨hp.1.1.1,by omega⟩,hp.1.2⟩
     have hsq:t<(p:ℝ)^2:=by
      have h1:Real.sqrt t<(p:ℝ):=(Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
      have h2:(Real.sqrt t)^2<(p:ℝ)^2:=sq_lt_sq' (by linarith [Real.sqrt_nonneg t]) h1
      rwa [Real.sq_sqrt (by linarith)] at h2
     have hjQ:⌊t⌋₊<p^2:=by
      have:(⌊t⌋₊:ℝ)<(p:ℝ)^2:=(Nat.floor_le (by linarith)).trans_lt hsq
      exact_mod_cast this
     have hpE:Nat.log p ⌊t⌋₊<2:=(Nat.log_lt_iff_lt_pow hp.1.2.one_lt (by
      have:=hp.1.2.two_le; omega)).mpr hjQ
     have:Nat.log p ⌊t⌋₊-1=0:=by omega
     simp [this]
    have hb4:(P.filter (fun p=>¬(p^3≤⌊t⌋₊)))∩((Icc 1 ⌊Real.sqrt t⌋₊).filter Nat.Prime)⊆
     (Icc 1 ⌊Real.sqrt t⌋₊).filter Nat.Prime:=Finset.inter_subset_right
    calc ∑ p∈P.filter (fun p=>¬(p^3≤⌊t⌋₊)),
          ((Nat.log p ⌊t⌋₊-1:ℕ):ℝ)*Real.log (p:ℝ)
     =∑ p∈(P.filter (fun p=>¬(p^3≤⌊t⌋₊)))∩((Icc 1 ⌊Real.sqrt t⌋₊).filter Nat.Prime),
          ((Nat.log p ⌊t⌋₊-1:ℕ):ℝ)*Real.log (p:ℝ):=by
          rw [←Finset.sum_subset Finset.inter_subset_left]
          intro p hp hnot
          exact hlS p hp (fun hm=>hnot (Finset.mem_inter.mpr ⟨hp,hm⟩))
     _≤∑ p∈(P.filter (fun p=>¬(p^3≤⌊t⌋₊)))∩((Icc 1 ⌊Real.sqrt t⌋₊).filter Nat.Prime),
          Real.log (p:ℝ):=by
          refine Finset.sum_le_sum fun p hp=>?_
          have hp1:=Finset.mem_filter.mp (Finset.mem_inter.mp hp).1
          have hpr:=(Finset.mem_filter.mp hp1.1).2
          have hdi:⌊t⌋₊≠0:=by
           have:=hpr.two_le; have:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hp1.1).1).2; omega
          have hp5:Nat.log p ⌊t⌋₊<3:=
           (Nat.log_lt_iff_lt_pow hpr.one_lt hdi).mpr (by omega)
          have hck:((Nat.log p ⌊t⌋₊-1:ℕ):ℝ)≤1:=by exact_mod_cast (by omega : Nat.log p ⌊t⌋₊-1≤1)
          have hlp:0≤Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
          nlinarith
     _≤∑ p∈(Icc 1 ⌊Real.sqrt t⌋₊).filter Nat.Prime,Real.log (p:ℝ):=
          Finset.sum_le_sum_of_subset_of_nonneg hb4 fun p hp _=>
           Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
   linarith
  have hmG:Real.sqrt t≤t/58:=by
   rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hpF:t^((1:ℝ)/3)*Real.log t≤(7/100:ℝ)*t:=by
   have ht0:0<t:=by linarith
   have haQ:Real.log t≤6*t^((1:ℝ)/6):=by
    have h1:Real.log (t^((1:ℝ)/6))≤t^((1:ℝ)/6)-1:=
     Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_rpow ht0] at h1
    linarith
   have had:t^((1:ℝ)/3)*t^((1:ℝ)/6)=Real.sqrt t:=by
    rw [←Real.rpow_add ht0,Real.sqrt_eq_rpow]; norm_num
   have h1:t^((1:ℝ)/3)*Real.log t≤6*Real.sqrt t:=by
    have:=mul_le_mul_of_nonneg_left haQ (by positivity : 0≤t^((1 : ℝ)/3))
    linarith [had]
   have hmg:Real.log (t^((1:ℝ)/6))≤t^((1:ℝ)/6)/Real.exp 1:=by
    have h2:=Real.log_le_sub_one_of_pos (div_pos (by positivity : 0<t^((1 : ℝ)/6)) (Real.exp_pos 1))
    rw [Real.log_div (by positivity) (Real.exp_pos 1).ne',Real.log_exp] at h2
    linarith
   rw [Real.log_rpow ht0] at hmg
   have hgz:(27/10:ℝ)<Real.exp 1:=by linarith [Real.exp_one_gt_d9]
   have hix:Real.log t≤(60/27:ℝ)*t^((1:ℝ)/6):=by
    have hbO:t^((1:ℝ)/6)/Real.exp 1≤t^((1:ℝ)/6)/(27/10:ℝ):=
     div_le_div_of_nonneg_left (by positivity) (by norm_num) hgz.le
    linarith
   have h2:t^((1:ℝ)/3)*Real.log t≤(60/27:ℝ)*Real.sqrt t:=by
    have:=mul_le_mul_of_nonneg_left hix (by positivity : 0≤t^((1 : ℝ)/3))
    linarith [had]
   linarith [hmG]
  have hry:=hb9 (Real.sqrt t) (Real.sqrt_nonneg t)
  linarith
private noncomputable def QO (k:ℕ) (r:ℝ):ℝ:=
 -Real.log (1-r)-∑ j∈range k,r^(j+1)/((j+1:ℕ):ℝ)
private lemma Qcc (k:ℕ) (r:ℝ):
 QO k r=r^(k+1)/((k+1:ℕ):ℝ)+QO (k+1) r:=by
 dsimp only [QO]; rw [Finset.sum_range_succ]; ring
private lemma Qbs (k:ℕ) {r:ℝ} (hr0:0≤r) (hr1:r<1):
 0≤QO k r∧QO k r≤r^(k+1)/(((k+1:ℕ):ℝ)*(1-r)):=by
 have hcr:∀ t∈Set.Icc (0:ℝ) r,
  HasDerivAt (QO k) (t^k/(1-t)) t:=by
  intro t ht
  have hdA:0<1-t:=by linarith [ht.2]
  have hd1:HasDerivAt (fun u=>-Real.log (1-u)) (1/(1-t)) t:=by
   have h:=(((hasDerivAt_id t).const_sub 1).log hdA.ne').neg
   refine h.congr_deriv ?_; simp only [id_eq]; field_simp
  have hd2:HasDerivAt (fun u=>∑ j∈range k,u^(j+1)/((j+1:ℕ):ℝ))
   (∑ j∈range k,t^j) t:=by
   refine HasDerivAt.fun_sum fun j _=>?_
   have hj:((j+1:ℕ):ℝ)≠0:=by positivity
   refine ((hasDerivAt_pow (j+1) t).div_const ((j+1:ℕ):ℝ)).congr_deriv ?_
   simp [Nat.cast_add,Nat.cast_one,mul_div_cancel_left₀ _ (by push_cast at hj; exact hj)]
  refine (hd1.sub hd2).congr_deriv ?_
  have hbe:(∑ j∈range k,t^j)*(1-t)=1-t^k:=geom_sum_mul_neg t k
  have hS:∑ j∈range k,t^j=(1-t^k)/(1-t):=eq_div_of_mul_eq hdA.ne' hbe
  rw [hS]; field_simp; ring
 have h0:QO k 0=0:=by simp [QO]
 constructor
 ·have hai:MonotoneOn (QO k) (Set.Icc 0 r):=by
   apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
   ·exact fun t ht=>(hcr t ht).continuousAt.continuousWithinAt
   ·exact fun t ht=>(hcr t (interior_subset ht)).differentiableAt.differentiableWithinAt
   ·intro t ht
    have ht':=interior_subset ht
    rw [(hcr t ht').deriv]
    have:0≤t:=ht'.1
    have:0<1-t:=by linarith [ht'.2]
    positivity
  rw [←h0]; exact hai ⟨le_rfl,hr0⟩ ⟨hr0,le_rfl⟩ hr0
 ·let g:ℝ→ℝ:=fun t=>t^(k+1)/(((k+1:ℕ):ℝ)*(1-r))-QO k t
  have hk4:0<1-r:=by linarith
  have hk1:((k+1:ℕ):ℝ)≠0:=by positivity
  have hdg:∀ t∈Set.Icc (0:ℝ) r,
   HasDerivAt g (t^k/(1-r)-t^k/(1-t)) t:=by
   intro t ht
   have hd1:HasDerivAt (fun u=>u^(k+1)/(((k+1:ℕ):ℝ)*(1-r)))
    (t^k/(1-r)) t:=by
    have h:=(hasDerivAt_pow (k+1) t).div_const (((k+1:ℕ):ℝ)*(1-r))
    refine h.congr_deriv ?_; rw [Nat.add_sub_cancel]; field_simp [hk1,hk4.ne']
   exact hd1.sub (hcr t ht)
  have hai:MonotoneOn g (Set.Icc 0 r):=by
   apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
   ·exact fun t ht=>(hdg t ht).continuousAt.continuousWithinAt
   ·exact fun t ht=>(hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt
   ·intro t ht
    have ht':=interior_subset ht
    rw [(hdg t ht').deriv]
    have ht0:0≤t:=ht'.1
    have hdA:0<1-t:=by linarith [ht'.2]
    have hle:t^k/(1-t)≤t^k/(1-r):=
     div_le_div_of_nonneg_left (by positivity) hk4 (by linarith [ht'.2])
    linarith
  have hg0:g 0=0:=by simp [g,h0]
  have hle:=hai ⟨le_rfl,hr0⟩ ⟨hr0,le_rfl⟩ hr0
  dsimp only [g] at hle; linarith
private lemma Qar {x:ℝ} (hx:6000≤x) {p:ℕ} (hp:p.Prime):
 ∃ a:ℕ,Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)))<
  (Real.log (1+1/x)/Real.log x)*Real.log (p:ℝ):=by
 have hx0:0<x:=by linarith
 have hdF:0<1/x:=by positivity
 have hε_pos:0<Real.log (1+1/x)/Real.log x:=
  div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
 have hdv:0<Real.log (p:ℝ):=Real.log_pos (by exact_mod_cast hp.one_lt)
 have hfd:0<(Real.log (1+1/x)/Real.log x)*Real.log (p:ℝ):=
  mul_pos hε_pos hdv
 obtain ⟨a,ha⟩:=exists_nat_gt (1/((Real.log (1+1/x)/Real.log x)*Real.log (p:ℝ))+1)
 refine ⟨a,?_⟩
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have hq7:(a:ℝ)+1<(p:ℝ)^(a+1):=by
  have h2:a+1<2^(a+1):=Nat.lt_two_pow_self
  have h3:2^(a+1)≤p^(a+1):=Nat.pow_le_pow_left hp.two_le _
  exact_mod_cast lt_of_lt_of_le h2 h3
 have haf:0<(p:ℝ)*((p:ℝ)^(a+1)-1):=by nlinarith
 have hmP:0≤((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)):=
  div_nonneg (by linarith) haf.le
 have haQ:Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)))≤
  ((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)):=by
  linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ)<1+((p : ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)))]
 have h1:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1))<1/((p:ℝ)^(a+1)-1):=by
  rw [div_lt_div_iff₀ haf (by linarith)]; nlinarith
 have h2:1/((p:ℝ)^(a+1)-1)<(Real.log (1+1/x)/Real.log x)*Real.log (p:ℝ):=by
  rw [div_lt_iff₀ (by linarith)]
  have h3:1/((Real.log (1+1/x)/Real.log x)*Real.log (p:ℝ))<(p:ℝ)^(a+1)-1:=by linarith
  have h4:=mul_lt_mul_of_pos_right h3 hfd
  rw [div_mul_cancel₀ _ hfd.ne'] at h4
  linarith [mul_comm ((p:ℝ)^(a+1)-1) ((Real.log (1+1/x)/Real.log x)*Real.log (p:ℝ))]
 linarith
private lemma QE {x:ℝ} (hx:6000≤x) {p:ℕ} (hp:p.Prime)
 (hpx:(p:ℝ)≤x):
 let ε:=Real.log (1+1/x)/Real.log x
 let kp:=Nat.log p ⌊x⌋₊
 let ap:=Nat.find (Qar hx hp)
 (∀ b:ℕ,Qo ε p b≤Qo ε p ap)∧
 1≤kp∧kp≤ap∧
 (Real.sqrt (2*(x+1))<(p:ℝ)→ap=1∧kp=1)∧
 (ap:ℝ)*Real.log (p:ℝ)≤2*Real.log x:=by
 intro ε kp ap
 have hx0:0<x:=by linarith
 have hah:0<Real.log x:=Real.log_pos (by linarith)
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have hdv:0<Real.log (p:ℝ):=Real.log_pos (by linarith)
 have hjk:=Nat.find_spec (Qar hx hp)
 have hce:∀ b<ap,ε*Real.log (p:ℝ)≤
  Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(b+1)-1))):=fun b hb=>
  le_of_not_gt (Nat.find_min (Qar hx hp) hb)
 have hqk:∀ b:ℕ,Qo ε p b≤Qo ε p ap:=by
  intro b
  by_cases hba:ap≤b
  ·exact QK hp hjk.le b hba
  ·obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (by omega : b≤ap)
   clear hba
   induction k generalizing b with
   | zero=>simp at hk; rw [hk]
   | succ k ih=>
    have hct:=QbK ε hp b
    have hlt:b<ap:=by omega
    have hge:=hce b hlt
    have h1:Qo ε p b≤Qo ε p (b+1):=by linarith
    exact h1.trans (ih (b+1) (by omega))
 have hoq:p≤⌊x⌋₊:=Nat.le_floor hpx
 have hcH:1≤kp:=Nat.log_pos hp.one_lt hoq
 have hdi:⌊x⌋₊≠0:=by have:=hp.two_le; omega
 have hke:(p:ℝ)^kp≤x:=by
  have:((p^kp:ℕ):ℝ)≤(⌊x⌋₊:ℝ):=by exact_mod_cast Nat.pow_log_le_self p hdi
  simpa [Nat.cast_pow] using this.trans (Nat.floor_le hx0.le)
 have hci:kp≤ap:=by
  by_contra hlt
  have hbZ:Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^kp-1)))<
   ε*Real.log (p:ℝ):=by
   have hrz:ap≤kp-1:=by omega
   have haR:(p:ℝ)^(ap+1)≤(p:ℝ)^kp:=
    pow_le_pow_right₀ (by linarith) (by omega)
   have hcy:0<(p:ℝ)*((p:ℝ)^(ap+1)-1):=by
    have:(1:ℝ)<(p:ℝ)^(ap+1):=one_lt_pow₀ (by linarith) (Nat.succ_ne_zero ap)
    nlinarith
   have hbx:0<(p:ℝ)*((p:ℝ)^kp-1):=by nlinarith
   have hfr:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^kp-1))≤
    ((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(ap+1)-1)):=by
    have:0≤(p:ℝ)-1:=by linarith
    gcongr
   have hat:Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^kp-1)))≤
    Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(ap+1)-1))):=
    Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by linarith) hbx.le))
     (by linarith)
   exact hat.trans_lt hjk
  rcases eq_or_lt_of_le hcH with hdj | hqW
  ·rw [←hdj,pow_one] at hbZ
   have haY:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)-1))=1/(p:ℝ):=by
    have:(p:ℝ)-1≠0:=by linarith
    field_simp
   rw [haY] at hbZ
   have h1:Real.log (1+1/x)≤Real.log (1+1/(p:ℝ)):=
    Real.log_le_log (by positivity) (by gcongr)
   have h2:Real.log (p:ℝ)≤Real.log x:=Real.log_le_log (by linarith) hpx
   have hdF:0<1/x:=by positivity
   have h3:ε*Real.log (p:ℝ)≤Real.log (1+1/x):=by
    dsimp only [ε]
    rw [div_mul_eq_mul_div,div_le_iff₀ hah]
    exact mul_le_mul_of_nonneg_left h2 (Real.log_nonneg (by linarith))
   linarith
  ·
   have hrw:2*Real.log (p:ℝ)≤Real.log x:=by
    have hqg:(p:ℝ)^(2:ℕ)≤x:=
     (pow_le_pow_right₀ (by linarith) (by omega : 2≤kp)).trans hke
    have:=Real.log_le_log (by positivity) hqg
    rwa [Real.log_pow] at this
   have hrk:1/(2*x)≤((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^kp-1)):=by
    have hbH:0<(p:ℝ)*((p:ℝ)^kp-1):=by
     have:(1:ℝ)<(p:ℝ)^kp:=one_lt_pow₀ (by linarith) (by omega)
     nlinarith
    rw [div_le_div_iff₀ (by positivity) hbH]
    have h1:(p:ℝ)*((p:ℝ)^kp-1)≤(p:ℝ)*x:=by nlinarith
    nlinarith
   have hbo:Real.log (1+1/(2*x))≤
    Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^kp-1))):=
    Real.log_le_log (by positivity) (by linarith)
   have hrM:Real.log (1+1/x)≤2*Real.log (1+1/(2*x)):=by
    have hsq:1+1/x≤(1+1/(2*x))^(2:ℕ):=by
     have:(1+1/(2*x))^(2:ℕ)=1+1/x+1/(4*x^2):=by
      field_simp; ring
     have:(0:ℝ)≤1/(4*x^2):=by positivity
     linarith
    have:=Real.log_le_log (by positivity) hsq
    rwa [Real.log_pow] at this
   have hdF:0<1/x:=by positivity
   have h3:ε*Real.log (p:ℝ)≤Real.log (1+1/(2*x)):=by
    dsimp only [ε]
    rw [div_mul_eq_mul_div,div_le_iff₀ hah]
    have hnn:0≤Real.log (1+1/x):=Real.log_nonneg (by linarith)
    nlinarith
   linarith
 have hej:Real.sqrt (2*(x+1))<(p:ℝ)→ap=1∧kp=1:=by
  intro hb8
  have hsk:2*(x+1)<(p:ℝ)^2:=by
   have h:=sq_lt_sq' (by linarith [Real.sqrt_nonneg (2*(x+1))]) hb8
   rwa [Real.sq_sqrt (by linarith)] at h
  have hdj:kp=1:=by
   have hsh:kp<2:=by
    rw [Nat.log_lt_iff_lt_pow hp.one_lt hdi]
    have:(⌊x⌋₊:ℝ)<(p:ℝ)^2:=(Nat.floor_le hx0.le).trans_lt (by linarith)
    exact_mod_cast this
   omega
  have hqZ:ap≤1:=by
   apply Nat.find_le
   have haY:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(1+1)-1))=1/((p:ℝ)*((p:ℝ)+1)):=by
    have haN:(p:ℝ)-1≠0:=by linarith
    have hp0:(p:ℝ)≠0:=by linarith
    have hr3:(p:ℝ)+1≠0:=by linarith
    have hsq:(p:ℝ)^(1+1)-1=((p:ℝ)-1)*((p:ℝ)+1):=by ring
    rw [hsq]; field_simp
   rw [haY]
   have haQ:Real.log (1+1/((p:ℝ)*((p:ℝ)+1)))<1/(2*(x+1)):=by
    have h1:Real.log (1+1/((p:ℝ)*((p:ℝ)+1)))≤1/((p:ℝ)*((p:ℝ)+1)):=by
     linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ)<1+1/((p : ℝ)*((p:ℝ)+1)))]
    have h2:1/((p:ℝ)*((p:ℝ)+1))<1/(2*(x+1)):=by
     rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
   have hiN:Real.log x/2<Real.log (p:ℝ):=by
    have h1:Real.log x<Real.log ((p:ℝ)^(2:ℕ)):=
     Real.log_lt_log hx0 (by linarith)
    rw [Real.log_pow] at h1; push_cast at h1; linarith
   have hc5:1/(x+1)<Real.log (1+1/x):=by
    have h1:Real.log (x/(x+1))<x/(x+1)-1:=
     Real.log_lt_sub_one_of_pos (by positivity) (by
      intro heq; rw [div_eq_one_iff_eq (by linarith)] at heq; linarith)
    have h2:x/(x+1)=(1+1/x)⁻¹:=by field_simp
    rw [h2,Real.log_inv] at h1
    have h3:x/(x+1)-1=-(1/(x+1)):=by field_simp; ring
    linarith
   have hε_gt:1/((x+1)*Real.log x)<ε:=by
    dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) hah]
    have h5:=mul_lt_mul_of_pos_right hc5 (mul_pos (by linarith : 0<x+1) hah)
    have h6:1/(x+1)*((x+1)*Real.log x)=Real.log x:=by field_simp
    linarith
   have hX:1/(2*(x+1))<ε*Real.log (p:ℝ):=by
    have hε_pos:0<ε:=lt_trans (by positivity) hε_gt
    calc 1/(2*(x+1))
     =(1/((x+1)*Real.log x))*(Real.log x/2):=by field_simp
     _<ε*(Real.log x/2):=mul_lt_mul_of_pos_right hε_gt (by positivity)
     _<ε*Real.log (p:ℝ):=mul_lt_mul_of_pos_left hiN hε_pos
   linarith
  exact ⟨by omega,hdj⟩
 have hnv:(ap:ℝ)*Real.log (p:ℝ)≤2*Real.log x:=by
  have hlU:1≤ap:=hcH.trans hci
  have hdW:=hce (ap-1) (by omega)
  have hQ:ap-1+1=ap:=by omega
  rw [hQ] at hdW
  have hqh:(2:ℝ)≤(p:ℝ)^ap:=by
   have:2≤p^ap:=le_trans hp.two_le (Nat.le_self_pow (by omega) p)
   exact_mod_cast this
  have haf:0<(p:ℝ)*((p:ℝ)^ap-1):=by nlinarith
  have haQ:Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^ap-1)))≤
   2/(p:ℝ)^ap:=by
   have h1:Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^ap-1)))≤
    ((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^ap-1)):=by
    have hD:(0:ℝ)<1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^ap-1)):=
     add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by linarith) haf.le)
    have hle:=Real.log_le_sub_one_of_pos hD
    linarith
   have h2:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^ap-1))≤2/(p:ℝ)^ap:=by
    rw [div_le_div_iff₀ haf (by positivity)]; nlinarith
   linarith
  have hc5:1/(x+1)≤Real.log (1+1/x):=by
   have h1:Real.log (x/(x+1))≤x/(x+1)-1:=Real.log_le_sub_one_of_pos (by positivity)
   have h2:x/(x+1)=(1+1/x)⁻¹:=by field_simp
   rw [h2,Real.log_inv] at h1
   have h3:x/(x+1)-1=-(1/(x+1)):=by field_simp; ring
   linarith
  have hl6:69/100≤Real.log (p:ℝ):=by
   have h1:Real.log 2≤Real.log (p:ℝ):=Real.log_le_log (by norm_num) hp2
   linarith [Real.log_two_gt_d9]
  have hεlp:(69/100:ℝ)/((x+1)*Real.log x)≤ε*Real.log (p:ℝ):=by
   dsimp only [ε]
   have h1:1/((x+1)*Real.log x)≤Real.log (1+1/x)/Real.log x:=by
    rw [div_le_div_iff₀ (by positivity) hah]
    have:=mul_le_mul_of_nonneg_right hc5 (mul_nonneg (by linarith : 0≤x+1) hah.le)
    have h2:1/(x+1)*((x+1)*Real.log x)=Real.log x:=by field_simp
    linarith
   calc (69/100:ℝ)/((x+1)*Real.log x)
    =(1/((x+1)*Real.log x))*(69/100):=by ring
    _≤(Real.log (1+1/x)/Real.log x)*(69/100):=mul_le_mul_of_nonneg_right h1 (by norm_num)
    _≤(Real.log (1+1/x)/Real.log x)*Real.log (p:ℝ):=
         mul_le_mul_of_nonneg_left hl6 (div_nonneg (by linarith [hc5,show (0:ℝ)<1/(x+1) by positivity]) hah.le)
  have haR:(p:ℝ)^ap≤x^(2:ℕ):=by
   have h1:(69/100:ℝ)/((x+1)*Real.log x)≤2/(p:ℝ)^ap:=
    hεlp.trans (hdW.trans haQ)
   rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
   have hek:Real.log x≤x/10:=by
    have h2:=Real.log_le_sub_one_of_pos (by positivity : 0<x/100)
    rw [Real.log_div hx0.ne' (by norm_num)] at h2
    have hr7:Real.log 100≤5:=by
     have:(100:ℝ)≤(2:ℝ)^(7:ℕ):=by norm_num
     have:=Real.log_le_log (by norm_num) this
     rw [Real.log_pow] at this; push_cast at this; linarith [Real.log_two_lt_d9]
    linarith
   nlinarith
  have:=Real.log_le_log (by positivity) haR
  rwa [Real.log_pow,Real.log_pow] at this
 exact ⟨hqk,hcH,hci,hej,hnv⟩
private noncomputable def QX (x:ℝ) (hx:6000≤x) (p:ℕ) (hp:p.Prime):ℝ:=
 let kp:=Nat.log p ⌊x⌋₊
 let ap:=Nat.find (Qar hx hp)
 Real.log (1-((p:ℝ)^(ap+1))⁻¹)+QO kp (1/(p:ℝ))-
  ((ap-kp:ℕ):ℝ)*Real.log (p:ℝ)/(x*Real.log x)
private lemma QcN {x:ℝ} (hx:6000≤x) {p:ℕ} (hp:p.Prime) (hpx:(p:ℝ)≤x):
 QX x hx p hp≤0:=by
 dsimp only [QX]
 set kp:=Nat.log p ⌊x⌋₊
 set ap:=Nat.find (Qar hx hp)
 have ⟨_,hcH,hci,_,_⟩:=QE hx hp hpx
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have hah:0<Real.log x:=Real.log_pos (by linarith)
 have hfo:(0:ℝ)≤1/(p:ℝ):=by positivity
 have hfb:(1/(p:ℝ))<1:=by rw [div_lt_one (by linarith)]; linarith
 have her:x<(p:ℝ)^(kp+1):=by
  have hfl:⌊x⌋₊<p^(kp+1):=Nat.lt_pow_succ_log_self hp.one_lt ⌊x⌋₊
  have hmL:⌊x⌋₊+1≤p^(kp+1):=hfl
  have h1:(⌊x⌋₊:ℝ)+1≤((p^(kp+1):ℕ):ℝ):=by exact_mod_cast hmL
  simpa [Nat.cast_pow] using (Nat.lt_floor_add_one x).trans_le h1
 have hhd:1/(((kp+1:ℕ):ℝ)*(p:ℝ)^(kp+1))<
  Real.log (p:ℝ)/(x*Real.log x):=by
  have h1:Real.log x<((kp+1:ℕ):ℝ)*Real.log (p:ℝ):=by
   rw [←Real.log_pow]; exact Real.log_lt_log (by linarith) her
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul her h1.le hah (by positivity)]
 have hbC:∀ m:ℕ,1≤ m→
  Real.log (1-((p:ℝ)^m)⁻¹)≤-((p:ℝ)^m)⁻¹:=by
  intro m hm
  have haj:(2:ℝ)≤(p:ℝ)^m:=by
   have:2≤p^m:=le_trans hp.two_le (Nat.le_self_pow (by omega) p)
   exact_mod_cast this
  have h1m:0<1-((p:ℝ)^m)⁻¹:=by
   have:((p:ℝ)^m)⁻¹≤1/2:=by rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
   linarith
  linarith [Real.log_le_sub_one_of_pos h1m]
 have hcc:∀ m:ℕ,1≤ m→QO m (1/(p:ℝ))≤((p:ℝ)^(m+1))⁻¹:=by
  intro m hm
  have hub:=(Qbs m hfo hfb).2
  have haY:(1/(p:ℝ))^(m+1)/(((m+1:ℕ):ℝ)*(1-1/(p:ℝ)))=
   ((p:ℝ)/(((m+1:ℕ):ℝ)*((p:ℝ)-1)))*((p:ℝ)^(m+1))⁻¹:=by
   have hp0:(p:ℝ)≠0:=by linarith
   have haN:(p:ℝ)-1≠0:=by linarith
   have hm1:((m+1:ℕ):ℝ)≠0:=by positivity
   rw [one_div,inv_pow]; field_simp
  have hbr:(p:ℝ)/(((m+1:ℕ):ℝ)*((p:ℝ)-1))≤1:=by
   have hm2:(2:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast (by omega : 2≤ m+1)
   rw [div_le_one (mul_pos (by linarith) (by linarith))]; nlinarith
  rw [haY] at hub
  calc QO m (1/(p:ℝ))
   ≤((p:ℝ)/(((m+1:ℕ):ℝ)*((p:ℝ)-1)))*((p:ℝ)^(m+1))⁻¹:=hub
   _≤1*((p:ℝ)^(m+1))⁻¹:=mul_le_mul_of_nonneg_right hbr (by positivity)
   _=((p:ℝ)^(m+1))⁻¹:=one_mul _
 by_cases hc0:ap=kp
 ·rw [hc0,Nat.sub_self,Nat.cast_zero,zero_mul,zero_div,sub_zero]
  linarith [hbC (kp+1) (by omega),hcc kp hcH]
 ·by_cases hc1:ap=kp+1
  ·rw [hc1,Nat.add_sub_cancel_left,Nat.cast_one,one_mul,Qcc kp]
   have h1:(1/(p:ℝ))^(kp+1)/((kp+1:ℕ):ℝ)=
    1/(((kp+1:ℕ):ℝ)*(p:ℝ)^(kp+1)):=by rw [one_div_pow]; ring
   rw [h1]
   linarith [hbC (kp+2) (by omega),hcc (kp+1) (by omega),hhd]
  ·have hsj:(2:ℝ)≤((ap-kp:ℕ):ℝ):=by exact_mod_cast (by omega : 2≤ap-kp)
   have hub:=(Qbs kp hfo hfb).2
   have haY:(1/(p:ℝ))^(kp+1)/(((kp+1:ℕ):ℝ)*(1-1/(p:ℝ)))=
    ((p:ℝ)/((p:ℝ)-1))*(1/(((kp+1:ℕ):ℝ)*(p:ℝ)^(kp+1))):=by
    have hp0:(p:ℝ)≠0:=by linarith
    have haN:(p:ℝ)-1≠0:=by linarith
    have hk1:((kp+1:ℕ):ℝ)≠0:=by positivity
    rw [one_div_pow]; field_simp
   have hk3:(p:ℝ)/((p:ℝ)-1)≤2:=by rw [div_le_iff₀ (by linarith)]; linarith
   have hmn:QO kp (1/(p:ℝ))≤2*(1/(((kp+1:ℕ):ℝ)*(p:ℝ)^(kp+1))):=by
    rw [haY] at hub
    exact hub.trans (mul_le_mul_of_nonneg_right hk3 (by positivity))
   have hpL:Real.log (1-((p:ℝ)^(ap+1))⁻¹)≤0:=by
    have:=hbC (ap+1) (by omega)
    have:(0:ℝ)≤((p:ℝ)^(ap+1))⁻¹:=by positivity
    linarith
   have hdv:0<Real.log (p:ℝ):=Real.log_pos (by linarith)
   have hfc:2*(Real.log (p:ℝ)/(x*Real.log x))≤
    ((ap-kp:ℕ):ℝ)*Real.log (p:ℝ)/(x*Real.log x):=by
    rw [mul_div_assoc']; gcongr
   linarith
private lemma QbW {x:ℝ} (hx:6000≤x) {p:ℕ} (hp:p.Prime)
 (hpx:(p:ℝ)≤x) (hb8:Real.sqrt (2*(x+1))<(p:ℝ)):
 QX x hx p hp≤-(49/100:ℝ)/(p:ℝ)^2:=by
 dsimp only [QX]
 have ⟨_,_,_,hej,_⟩:=QE hx hp hpx
 obtain ⟨hap,hkp⟩:=hej hb8
 rw [hap,hkp,Nat.sub_self,Nat.cast_zero,zero_mul,zero_div,sub_zero]
 have hpU:(109:ℝ)<(p:ℝ):=by
  have hmq:(109:ℝ)<Real.sqrt (2*(x+1)):=by
   rw [Real.lt_sqrt (by norm_num)]; linarith
  linarith
 have h1m:0<1-((p:ℝ)^2)⁻¹:=by
  have:((p:ℝ)^2)⁻¹≤1/100:=by
   rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith
 have hat:Real.log (1-((p:ℝ)^(1+1))⁻¹)≤-1/(p:ℝ)^2:=by
  have h:=Real.log_le_sub_one_of_pos h1m
  rw [show (1:ℕ)+1=2 from rfl,inv_eq_one_div]
  rw [inv_eq_one_div] at h
  have:1-1/(p:ℝ)^2-1=-1/(p:ℝ)^2:=by ring
  linarith
 have hbX:QO 1 (1/(p:ℝ))≤1/(2*(p:ℝ)^2)+1/(100*(p:ℝ)^2):=by
  rw [Qcc 1]
  have h2:=(Qbs 2 (by positivity : (0 : ℝ)≤1/(p : ℝ))
   (by rw [div_lt_one (by linarith)]; linarith)).2
  have hri:(1/(p:ℝ))^(1+1)/((1+1:ℕ):ℝ)=1/(2*(p:ℝ)^2):=by
   push_cast; rw [one_div_pow]; ring
  have hm9:(1/(p:ℝ))^(2+1)/(((2+1:ℕ):ℝ)*(1-1/(p:ℝ)))≤
   1/(100*(p:ℝ)^2):=by
   have hp0:(p:ℝ)≠0:=by linarith
   have haN:(p:ℝ)-1≠0:=by linarith
   have heq:(1/(p:ℝ))^(2+1)/(((2+1:ℕ):ℝ)*(1-1/(p:ℝ)))=
    1/(3*(p:ℝ)^2*((p:ℝ)-1)):=by
    push_cast; rw [one_div_pow]; field_simp
   rw [heq,div_le_div_iff₀ (by nlinarith) (by positivity)]
   nlinarith
  linarith
 have hjj:-1/(p:ℝ)^2+(1/(2*(p:ℝ)^2)+1/(100*(p:ℝ)^2))=
  -(49/100:ℝ)/(p:ℝ)^2:=by ring
 linarith
private lemma QcM
 (haa:∀ x:ℝ,3000≤x→
  |Qm x-x^2/2+Real.log (2*Real.pi)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2))
 {x:ℝ} (hx:6000≤x):
 ∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(if hp:p.Prime then QX x hx p hp else 0)≤
  -(25/100:ℝ)/(Real.sqrt x*Real.log x):=by
 set a:=Real.sqrt (2*(x+1))
 have hnM:(109:ℝ)≤a:=by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
 have hfX:a≤(1415/1000:ℝ)*Real.sqrt x:=by
  have h1:2*(x+1)≤(1415/1000:ℝ)^2*x:=by nlinarith
  calc a=Real.sqrt (2*(x+1)):=rfl
   _≤Real.sqrt ((1415/1000:ℝ)^2*x):=Real.sqrt_le_sqrt h1
   _=(1415/1000:ℝ)*Real.sqrt x:=by
        rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
 have hax:a≤x:=by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith
 have hah:0<Real.log x:=Real.log_pos (by linarith)
 have hh6:(46/10:ℝ)≤Real.log a:=by
  have hmq:(46/10:ℝ)≤Real.log (109:ℝ):=by
   have h1:=QM 5 (by omega : 1≤109)
   have h2:460000000≤Qf 5 109:=by decide
   have h2R:(460000000:ℝ)≤(Qf 5 109:ℝ):=by exact_mod_cast h2
   have hM:(Qd:ℝ)=100000000:=by dsimp only [Qd]; norm_num
   rw [hM] at h1
   have hc:((109:ℕ):ℝ)=(109:ℝ):=by norm_num
   rw [hc] at h1; linarith
  exact hmq.trans (Real.log_le_log (by norm_num) hnM)
 have hcP:(86/10:ℝ)≤Real.log x:=by
  have hfY:(86/10:ℝ)≤Real.log (6000:ℝ):=by
   have h1:=QM 5 (by omega : 1≤6000)
   have h2:860000000≤Qf 5 6000:=by decide
   have h2R:(860000000:ℝ)≤(Qf 5 6000:ℝ):=by exact_mod_cast h2
   have hM:(Qd:ℝ)=100000000:=by dsimp only [Qd]; norm_num
   rw [hM] at h1
   have hc:((6000:ℕ):ℝ)=(6000:ℝ):=by norm_num
   rw [hc] at h1; linarith
  exact hfY.trans (Real.log_le_log (by norm_num) hx)
 have hjb:Real.log a≤(55/100:ℝ)*Real.log x:=by
  have hsq:Real.log a=Real.log (2*(x+1))/2:=by
   dsimp only [a]; rw [Real.log_sqrt (by linarith)]
  have hp6:2*(x+1)≤(201/100:ℝ)*x:=by linarith
  have hqK:Real.log (201/100:ℝ)≤7/10:=by
   have h2:(201/100:ℝ)≤2*(1+1/200):=by norm_num
   have h3:=Real.log_le_log (by norm_num) h2
   rw [Real.log_mul (by norm_num) (by norm_num)] at h3
   have h4:Real.log (1+1/200:ℝ)≤1/200:=by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<1+1/200)]
   linarith [Real.log_two_lt_d9]
  have hat:Real.log (2*(x+1))≤Real.log x+7/10:=by
   have h1:=Real.log_le_log (by linarith) hp6
   rw [Real.log_mul (by norm_num : (201/100 : ℝ)≠0) (by linarith)] at h1
   linarith
  rw [hsq]; linarith
 set S_all:=(Icc 1 ⌊x⌋₊).filter Nat.Prime
 set S_hi:=(Ioc ⌊a⌋₊ ⌊x⌋₊).filter Nat.Prime
 have hmp:S_hi⊆S_all:=by
  intro p hp; simp only [S_hi,S_all,mem_filter,mem_Ioc,mem_Icc] at hp ⊢
  exact ⟨⟨by omega,hp.1.2⟩,hp.2⟩
 have hnI:∑ p∈S_all,(if hp:p.Prime then QX x hx p hp else 0)≤
  -(49/100:ℝ)*∑ p∈S_hi,1/(p:ℝ)^2:=by
  have h1:∑ p∈S_all,(if hp:p.Prime then QX x hx p hp else 0)≤
   ∑ p∈S_hi,(if hp:p.Prime then QX x hx p hp else 0):=by
   rw [←Finset.sum_sdiff hmp]
   have hqJ:∑ p∈S_all \ S_hi,(if hp:p.Prime then QX x hx p hp else 0)≤0:=
    Finset.sum_nonpos fun p hp=>by
     have hp':=Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
     rw [dif_pos hp'.2]
     exact QcN hx hp'.2
      ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp'.1).2).trans (Nat.floor_le (by linarith)))
   linarith
  have h2:∑ p∈S_hi,(if hp:p.Prime then QX x hx p hp else 0)≤
   ∑ p∈S_hi,-(49/100:ℝ)/(p:ℝ)^2:=by
   refine Finset.sum_le_sum fun p hp=>?_
   have hp':=Finset.mem_filter.mp hp
   rw [dif_pos hp'.2]
   have hpx:(p:ℝ)≤x:=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp'.1).2).trans (Nat.floor_le (by linarith))
   have hb8:a<(p:ℝ):=
    (Nat.lt_floor_add_one a).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp hp'.1).1)
   exact QbW hx hp'.2 hpx hb8
  calc ∑ p∈S_all,(if hp:p.Prime then QX x hx p hp else 0)
   ≤∑ p∈S_hi,-(49/100:ℝ)/(p:ℝ)^2:=h1.trans h2
   _=-(49/100:ℝ)*∑ p∈S_hi,1/(p:ℝ)^2:=by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _=>by ring
 let coeff:ℕ→ℝ:=fun n=>if n.Prime then Real.log (n:ℝ) else 0
 let f:ℝ→ℝ:=fun t=>1/(t^2*Real.log t)
 let f':ℝ→ℝ:=fun t=>-(2*Real.log t+1)/(t^3*(Real.log t)^2)
 have hJ:∀ t∈Set.Icc a x,HasDerivAt f (f' t) t:=by
  intro t ht
  have ht0:0<t:=by linarith [ht.1]
  have hlt:0<Real.log t:=Real.log_pos (by linarith [ht.1])
  have hl4:HasDerivAt (fun u=>u^2*Real.log u) (2*t*Real.log t+t) t:=by
   have h:=(hasDerivAt_pow 2 t).mul (Real.hasDerivAt_log ht0.ne')
   refine h.congr_deriv ?_; field_simp [ht0.ne']; ring
  have hm4:=hl4.inv (mul_ne_zero (pow_ne_zero 2 ht0.ne') hlt.ne')
  refine (hm4.congr_of_eventuallyEq (Eventually.of_forall fun u=>by simp [f])).congr_deriv ?_
  dsimp only [f']; field_simp [ht0.ne',hlt.ne']
 have haW:ContinuousOn Real.log (Set.Icc a x):=
  Real.continuousOn_log.mono fun t ht=>Set.mem_compl_singleton_iff.mpr (by linarith [ht.1])
 have ha9:ContinuousOn f' (Set.Icc a x):=by
  refine ContinuousOn.div ((continuousOn_const.mul haW).add continuousOn_const).neg
   ((continuousOn_pow 3).mul (haW.pow 2)) fun t ht=>?_
  have ht0:0<t:=by linarith [ht.1]
  have hlt:0<Real.log t:=Real.log_pos (by linarith [ht.1])
  positivity
 have hga:=Qca coeff f f' (by linarith) hax hJ ha9
 have hh3:∑ n∈Ioc ⌊a⌋₊ ⌊x⌋₊,coeff n*f n=∑ p∈S_hi,1/(p:ℝ)^2:=by
  dsimp only [coeff,f,S_hi]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn=>?_
  by_cases hp:n.Prime
  ·rw [if_pos hp,if_pos hp]
   have hln:Real.log (n:ℝ)≠0:=(Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
   field_simp
  ·rw [if_neg hp,if_neg hp,zero_mul]
 have hdJ:∀ t:ℝ,∑ n∈Icc 1 ⌊t⌋₊,coeff n=Qr t:=fun t=>by
  dsimp only [coeff,Qr]; rw [Finset.sum_filter]
 rw [hh3] at hga
 simp_rw [hdJ] at hga
 let g_int:ℝ→ℝ:=fun t=>(Real.log t+1)/(t^2*(Real.log t)^2)
 have hbI:ContinuousOn g_int (Set.Icc a x):=by
  refine ContinuousOn.div (haW.add continuousOn_const)
   ((continuousOn_pow 2).mul (haW.pow 2)) fun t ht=>?_
  have ht0:0<t:=by linarith [ht.1]
  have hlt:0<Real.log t:=Real.log_pos (by linarith [ht.1])
  positivity
 have hkf:∫ t in a..x,g_int t=1/(a*Real.log a)-1/(x*Real.log x):=by
  have hd:∀ t∈Set.uIcc a x,
   HasDerivAt (fun u=>-(1/(u*Real.log u))) (g_int t) t:=by
   intro t ht
   rw [Set.uIcc_of_le hax] at ht
   have ht0:0<t:=by linarith [ht.1]
   have hlt:0<Real.log t:=Real.log_pos (by linarith [ht.1])
   have had:HasDerivAt (fun u=>u*Real.log u) (Real.log t+1) t:=by
    refine ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
    simp [mul_inv_cancel₀ ht0.ne',add_comm]
   have haE:=(had.inv (mul_ne_zero ht0.ne' hlt.ne')).neg
   refine (haE.congr_of_eventuallyEq (Eventually.of_forall fun u=>by simp [one_div])).congr_deriv ?_
   dsimp only [g_int]; field_simp [ht0.ne',hlt.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hbI.intervalIntegrable_of_Icc hax)]
  ring
 have hf6:IntervalIntegrable (fun t=>Qr t*f' t) volume a x:=by
  have h:=(QbB coeff f f' (⌊x⌋₊-⌊a⌋₊) (by linarith) hax rfl hJ ha9).1
  simpa [hdJ] using h
 have hkH:(1512/1000:ℝ)*(1/(a*Real.log a)-1/(x*Real.log x))≤
  -∫ t in a..x,Qr t*f' t:=by
  rw [←hkf,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_neg]
  refine intervalIntegral.integral_mono_on hax ((hbI.const_mul _).intervalIntegrable_of_Icc hax)
   hf6.neg fun t ht=>?_
  have hth:=(Qai haa (by linarith [ht.1] : 101≤t)).1
  have ht0:0<t:=by linarith [ht.1]
  have hrj:(46/10:ℝ)≤Real.log t:=hh6.trans (Real.log_le_log (by linarith) ht.1)
  have hlt:0<Real.log t:=by linarith
  dsimp only [f',g_int]
  have hbH:0<t^3*(Real.log t)^2:=by positivity
  have h1:(18/10:ℝ)*(Real.log t+1)≤2*Real.log t+1:=by linarith
  have h2:(1512/1000:ℝ)*((Real.log t+1)/(t^2*(Real.log t)^2))≤
   ((84/100:ℝ)*t)*((2*Real.log t+1)/(t^3*(Real.log t)^2)):=by
   have heq:((84/100:ℝ)*t)*((2*Real.log t+1)/(t^3*(Real.log t)^2))=
    (84/100:ℝ)*(2*Real.log t+1)/(t^2*(Real.log t)^2):=by
    field_simp [ht0.ne',hlt.ne']
   rw [heq,mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
   nlinarith
  have h3:((84/100:ℝ)*t)*((2*Real.log t+1)/(t^3*(Real.log t)^2))≤
   Qr t*((2*Real.log t+1)/(t^3*(Real.log t)^2)):=
   mul_le_mul_of_nonneg_right hth (by positivity)
  have hbw:-(Qr t*(-(2*Real.log t+1)/(t^3*(Real.log t)^2)))=
   Qr t*((2*Real.log t+1)/(t^3*(Real.log t)^2)):=by ring
  linarith
 have hrS:=(Qai haa (by linarith : 101≤x)).1
 have hrG:=(Qai haa (by linarith : 101≤a)).2
 have hqM:(442/1000:ℝ)/(a*Real.log a)-(672/1000:ℝ)/(x*Real.log x)≤
  ∑ p∈S_hi,1/(p:ℝ)^2:=by
  have h1:(84/100:ℝ)/(x*Real.log x)≤Qr x*f x:=by
   dsimp only [f]
   have:Qr x*(1/(x^2*Real.log x))=Qr x/(x^2*Real.log x):=by ring
   rw [this,div_le_div_iff₀ (by positivity) (by positivity)]
   have hD:0<x*Real.log x:=mul_pos (by linarith) hah
   nlinarith
  have h2:Qr a*f a≤(107/100:ℝ)/(a*Real.log a):=by
   dsimp only [f]
   have:Qr a*(1/(a^2*Real.log a))=Qr a/(a^2*Real.log a):=by ring
   rw [this,div_le_div_iff₀ (by positivity) (by positivity)]
   have hD:0<a*Real.log a:=mul_pos (by linarith) (by linarith)
   nlinarith
  have h3:(1512/1000:ℝ)*(1/(a*Real.log a)-1/(x*Real.log x))=
   (1512/1000:ℝ)/(a*Real.log a)-(1512/1000:ℝ)/(x*Real.log x):=by ring
  have h4:(442/1000:ℝ)/(a*Real.log a)-(672/1000:ℝ)/(x*Real.log x)=
   (84/100:ℝ)/(x*Real.log x)-(107/100:ℝ)/(a*Real.log a)+
   ((1512/1000:ℝ)/(a*Real.log a)-(1512/1000:ℝ)/(x*Real.log x)):=by ring
  linarith [hga,hkH,h1,h2,h3,h4]
 have hrv:a*Real.log a≤(78/100:ℝ)*(Real.sqrt x*Real.log x):=by
  have h1:=mul_le_mul hfX hjb (by linarith) (by positivity)
  calc a*Real.log a≤(1415/1000:ℝ)*Real.sqrt x*((55/100:ℝ)*Real.log x):=h1
   _=(77825/100000:ℝ)*(Real.sqrt x*Real.log x):=by ring
   _≤(78/100:ℝ)*(Real.sqrt x*Real.log x):=by
        have:0≤Real.sqrt x*Real.log x:=by positivity
        nlinarith
 have hho:(566/1000:ℝ)/(Real.sqrt x*Real.log x)≤(442/1000:ℝ)/(a*Real.log a):=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
 have hdq:(77:ℝ)≤Real.sqrt x:=by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
 have hhO:(672/1000:ℝ)/(x*Real.log x)≤(9/1000:ℝ)/(Real.sqrt x*Real.log x):=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq:Real.sqrt x*Real.sqrt x=x:=Real.mul_self_sqrt (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hdq (by positivity : 0≤Real.sqrt x*Real.log x)]
 have hnV:(557/1000:ℝ)/(Real.sqrt x*Real.log x)≤∑ p∈S_hi,1/(p:ℝ)^2:=by
  have:(557/1000:ℝ)/(Real.sqrt x*Real.log x)=
   (566/1000:ℝ)/(Real.sqrt x*Real.log x)-(9/1000:ℝ)/(Real.sqrt x*Real.log x):=by ring
  linarith
 have hgI:-(49/100:ℝ)*∑ p∈S_hi,1/(p:ℝ)^2≤
  -(25/100:ℝ)/(Real.sqrt x*Real.log x):=by
  have h1:=mul_le_mul_of_nonpos_left hnV (by norm_num : -(49/100 : ℝ)≤0)
  have h2:-(49/100:ℝ)*((557/1000:ℝ)/(Real.sqrt x*Real.log x))=
   -(27293/100000:ℝ)/(Real.sqrt x*Real.log x):=by ring
  have hD:0<Real.sqrt x*Real.log x:=by positivity
  have h3:-(27293/100000:ℝ)/(Real.sqrt x*Real.log x)≤
   -(25/100:ℝ)/(Real.sqrt x*Real.log x):=
   div_le_div_of_nonneg_right (by norm_num) hD.le
  linarith
 exact hnI.trans hgI
private lemma Qch
 (haa:∀ x:ℝ,3000≤x→
  |Qm x-x^2/2+Real.log (2*Real.pi)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2))
 (hint:∀ x:ℝ,1≤x→IntegrableOn (fun u=>(Qc u-u)/u^2) (Set.Ioi x))
 (hI:∀ x:ℝ,6000≤x→
  |Qag x+Real.log (2*Real.pi)/x| ≤(7/100:ℝ)*(Real.sqrt x)⁻¹)
 (hbp:Tendsto (fun R=>Qs R-Real.log (Real.log R)) atTop
  (𝓝 Real.eulerMascheroniConstant))
 {x:ℝ} (hx:6000≤x):
 Qs x-Real.eulerMascheroniConstant-Real.log (Real.log x)-
  (Qc x-x)/(x*Real.log x)≤
  (15/100:ℝ)/(Real.sqrt x*Real.log x):=by
 let φ:ℝ→ℝ:=fun u=>(Qc u-u)/u^2
 let h:ℝ→ℝ:=fun u=>1/Real.log u+1/(Real.log u)^2
 let g:ℝ→ℝ:=fun u=>(Real.log u+2)/(u*(Real.log u)^3)
 have hx0:0<x:=by linarith
 have hcP:(86/10:ℝ)≤Real.log x:=by
  have hfY:(86/10:ℝ)≤Real.log (6000:ℝ):=by
   have h1:=QM 5 (by omega : 1≤6000)
   have h2:860000000≤Qf 5 6000:=by decide
   have h2R:(860000000:ℝ)≤(Qf 5 6000:ℝ):=by exact_mod_cast h2
   have hM:(Qd:ℝ)=100000000:=by dsimp only [Qd]; norm_num
   rw [hM] at h1
   have hc:((6000:ℕ):ℝ)=(6000:ℝ):=by norm_num
   rw [hc] at h1; linarith
  exact hfY.trans (Real.log_le_log (by norm_num) hx)
 have hah:0<Real.log x:=by linarith
 have hφ_int:IntegrableOn φ (Set.Ioi x):=hint x (by linarith)
 have hkF:ContinuousOn h (Set.Ici x):=by
  have hbh:ContinuousOn Real.log (Set.Ici x):=
   Real.continuousOn_log.mono fun u hu=>Set.mem_compl_singleton_iff.mpr (by linarith [Set.mem_Ici.mp hu])
  have hfq:∀ u∈Set.Ici x,Real.log u≠0:=fun u hu=>
   (Real.log_pos (by linarith [Set.mem_Ici.mp hu])).ne'
  exact (continuousOn_const.div hbh hfq).add
   (continuousOn_const.div (hbh.pow 2) fun u hu=>pow_ne_zero 2 (hfq u hu))
 have hnR:∀ u∈Set.Ioi x,‖h u‖≤2:=by
  intro u hu
  have hlu:(86/10:ℝ)≤Real.log u:=hcP.trans (Real.log_le_log hx0 (Set.mem_Ioi.mp hu).le)
  rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp only [h]; positivity)]
  dsimp only [h]
  have h1:1/Real.log u≤1:=by rw [div_le_one (by linarith)]; linarith
  have h2:1/(Real.log u)^2≤1:=by rw [div_le_one (by positivity)]; nlinarith
  linarith
 have hφh_int:IntegrableOn (fun t=>φ t*h t) (Set.Ioi x):=by
  have hX:Integrable (fun t=>h t*φ t) (volume.restrict (Set.Ioi x)):=
   hφ_int.bdd_mul ((hkF.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi hnR)
  exact hX.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _=>mul_comm (h t) (φ t))
 have hjS:∀ R:ℝ,x≤R→
  (Qs R-Real.log (Real.log R))-(Qs x-Real.log (Real.log x))=
  (Qc R-R)/(R*Real.log R)-(Qc x-x)/(x*Real.log x)+
  ∫ t in x..R,φ t*h t:=by
  intro R hxR
  let f:ℝ→ℝ:=fun t=>1/(t*Real.log t)
  let f':ℝ→ℝ:=fun t=>-(Real.log t+1)/(t^2*(Real.log t)^2)
  have hJ:∀ t∈Set.Icc x R,HasDerivAt f (f' t) t:=by
   intro t ht
   have ht0:0<t:=by linarith [ht.1]
   have hlt:0<Real.log t:=Real.log_pos (by linarith [ht.1])
   have had:HasDerivAt (fun u=>u*Real.log u) (Real.log t+1) t:=by
    refine ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
    simp [mul_inv_cancel₀ ht0.ne',add_comm]
   have haE:=had.inv (mul_ne_zero ht0.ne' hlt.ne')
   refine (haE.congr_of_eventuallyEq (Eventually.of_forall fun u=>by simp [f])).congr_deriv ?_
   dsimp only [f']; field_simp [ht0.ne',hlt.ne']
  have ha9:ContinuousOn f' (Set.Icc x R):=by
   have hbh:ContinuousOn Real.log (Set.Icc x R):=
    Real.continuousOn_log.mono fun t ht=>Set.mem_compl_singleton_iff.mpr (by linarith [ht.1])
   refine ContinuousOn.div (hbh.add continuousOn_const).neg
    ((continuousOn_pow 2).mul (hbh.pow 2)) fun t ht=>?_
   have ht0:0<t:=by linarith [ht.1]
   have hlt:0<Real.log t:=Real.log_pos (by linarith [ht.1])
   positivity
  have hab:=Qca (fun n=>Λ n) f f' (by linarith) hxR hJ ha9
  have hef:∑ n∈Ioc ⌊x⌋₊ ⌊R⌋₊,Λ n*f n=Qs R-Qs x:=by
   dsimp only [Qs,f]
   have hQ:Icc 1 ⌊x⌋₊⊆Icc 1 ⌊R⌋₊:=Finset.Icc_subset_Icc_right (Nat.floor_mono hxR)
   have hkX:Icc 1 ⌊R⌋₊ \ Icc 1 ⌊x⌋₊=Ioc ⌊x⌋₊ ⌊R⌋₊:=by
    ext n; simp only [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Ioc]
    have hmL:1≤⌊x⌋₊:=Nat.le_floor (by norm_num; linarith)
    omega
   rw [←Finset.sum_sdiff hQ,hkX]
   have:∀ n:ℕ,Λ n*(1/((n:ℝ)*Real.log (n:ℝ)))=Λ n/((n:ℝ)*Real.log (n:ℝ)):=
    fun n=>by ring
   simp_rw [this]; ring
  have ho2:∫ t in x..R,t*(-(f' t))=
   (Real.log (Real.log R)-1/Real.log R)-(Real.log (Real.log x)-1/Real.log x):=by
   have hd:∀ t∈Set.uIcc x R,
    HasDerivAt (fun u=>Real.log (Real.log u)-1/Real.log u) (t*(-(f' t))) t:=by
    intro t ht
    rw [Set.uIcc_of_le hxR] at ht
    have ht0:0<t:=by linarith [ht.1]
    have hlt:0<Real.log t:=Real.log_pos (by linarith [ht.1])
    have hd1:HasDerivAt (fun u=>Real.log (Real.log u)) ((Real.log t)⁻¹*t⁻¹) t:=
     (Real.hasDerivAt_log hlt.ne').comp t (Real.hasDerivAt_log ht0.ne')
    have hd2:HasDerivAt (fun u=>1/Real.log u) (-t⁻¹/(Real.log t)^2) t:=by
     have:=(Real.hasDerivAt_log ht0.ne').inv hlt.ne'
     exact this.congr_of_eventuallyEq (Eventually.of_forall fun u=>by simp [one_div])
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [f']; field_simp [ht0.ne',hlt.ne']; ring
   have hc:ContinuousOn (fun t=>t*(-(f' t))) (Set.Icc x R):=
    continuousOn_id.mul ha9.neg
   exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hxR)
  have hφh_eq:∀ t∈Set.Icc x R,φ t*h t=Qc t*(-f' t)-t*(-f' t):=by
   intro t ht
   have ht0:0<t:=by linarith [ht.1]
   have hlt:0<Real.log t:=Real.log_pos (by linarith [ht.1])
   dsimp only [φ,h,f']; field_simp [ht0.ne',hlt.ne']
  have hint_φh:IntervalIntegrable (fun t=>φ t*h t) volume x R:=by
   rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxR]
   exact hφh_int.mono_set Set.Ioc_subset_Ioi_self
  have hd9:IntervalIntegrable (fun t=>t*(-f' t)) volume x R:=
   (continuousOn_id.mul ha9.neg).intervalIntegrable_of_Icc hxR
  have ho6:∫ t in x..R,φ t*h t=
   (∫ t in x..R,Qc t*(-f' t))-∫ t in x..R,t*(-f' t):=by
   have haB:∫ t in x..R,φ t*h t=∫ t in x..R,(Qc t*(-f' t)-t*(-f' t)):=
    intervalIntegral.integral_congr fun t ht=>hφh_eq t (by rwa [Set.uIcc_of_le hxR] at ht)
   rw [haB]
   have h1:IntervalIntegrable (fun t=>Qc t*(-f' t)) volume x R:=by
    have hsum:=hint_φh.add hd9
    refine hsum.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht=>?_))
    rw [Set.uIoc_of_le hxR] at ht
    linarith [hφh_eq t ⟨ht.1.le,ht.2⟩]
   exact intervalIntegral.integral_sub h1 hd9
  have hqx:∫ t in x..R,Qc t*(-f' t)=-(∫ t in x..R,Qc t*f' t):=by
   have:(fun t=>Qc t*(-f' t))=fun t=>-(Qc t*f' t):=by ext t; ring
   rw [this,intervalIntegral.integral_neg]
  have hr2:Qs R-Qs x=Qc R/(R*Real.log R)-Qc x/(x*Real.log x)-
   ∫ t in x..R,Qc t*f' t:=by
   rw [←hef]; dsimp only [Qc,f] at hab ⊢
   simpa only [mul_one_div] using hab
  have hR0:0<R:=by linarith
  have hc2:0<Real.log R:=Real.log_pos (by linarith)
  have hoi:(Qc R-R)/(R*Real.log R)=Qc R/(R*Real.log R)-1/Real.log R:=by
   field_simp [hR0.ne',hc2.ne']
  have hrE:(Qc x-x)/(x*Real.log x)=Qc x/(x*Real.log x)-1/Real.log x:=by
   field_simp [hx0.ne',hah.ne']
  linarith
 have hoT:Qs x-Real.eulerMascheroniConstant-Real.log (Real.log x)-
  (Qc x-x)/(x*Real.log x)=-∫ t in Set.Ioi x,φ t*h t:=by
  have hch:Tendsto (fun R=>∫ t in x..R,φ t*h t) atTop
   (𝓝 (∫ t in Set.Ioi x,φ t*h t)):=
   MeasureTheory.intervalIntegral_tendsto_integral_Ioi x hφh_int tendsto_id
  have hhk:Tendsto (fun R=>(Qc R-R)/(R*Real.log R)) atTop (𝓝 0):=by
   refine squeeze_zero_norm' (a:=fun R=>(7/100:ℝ)/Real.log R) ?_ ?_
   ·filter_upwards [eventually_ge_atTop (3400:ℝ)] with R hR
    have hbd:=Qac haa hR
    have hR0:0<R:=by linarith
    have hc2:0<Real.log R:=Real.log_pos (by linarith)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos hR0 hc2)]
    have hib: |Qc R-R| ≤(7/100:ℝ)*R:=abs_le.mpr ⟨by linarith,by linarith⟩
    rw [div_le_div_iff₀ (mul_pos hR0 hc2) hc2]
    nlinarith
   ·simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (7/100:ℝ)
  have hhr:Tendsto (fun R=>(Qs R-Real.log (Real.log R))-(Qs x-Real.log (Real.log x)))
   atTop (𝓝 (Real.eulerMascheroniConstant-(Qs x-Real.log (Real.log x)))):=
   hbp.sub tendsto_const_nhds
  have hhx:Tendsto (fun R=>(Qc R-R)/(R*Real.log R)-(Qc x-x)/(x*Real.log x)+
   ∫ t in x..R,φ t*h t) atTop
   (𝓝 (0-(Qc x-x)/(x*Real.log x)+∫ t in Set.Ioi x,φ t*h t)):=
   (hhk.sub tendsto_const_nhds).add hch
  have hmj:(fun R=>(Qs R-Real.log (Real.log R))-(Qs x-Real.log (Real.log x)))=ᶠ[atTop]
   (fun R=>(Qc R-R)/(R*Real.log R)-(Qc x-x)/(x*Real.log x)+
    ∫ t in x..R,φ t*h t):=by
   filter_upwards [eventually_ge_atTop x] with R hR using hjS R hR
  have hal:=tendsto_nhds_unique (hhr.congr' hmj) hhx
  linarith
 have hbI:∀ t:ℝ,x<t→ ContinuousOn g (Set.Icc x t):=by
  intro t _
  have hbh:ContinuousOn Real.log (Set.Icc x t):=
   Real.continuousOn_log.mono fun s hs=>Set.mem_compl_singleton_iff.mpr (by linarith [hs.1])
  refine ContinuousOn.div (hbh.add continuousOn_const)
   (continuousOn_id.mul (hbh.pow 3)) fun s hs=>?_
  have hs0:0<s:=by linarith [hs.1]
  have hls:0<Real.log s:=Real.log_pos (by linarith [hs.1])
  positivity
 have hc3:∀ t:ℝ,x<t→∫ s in Set.Ioc x t,g s=h x-h t:=by
  intro t hxt
  rw [←intervalIntegral.integral_of_le hxt.le]
  have hd:∀ s∈Set.uIcc x t,HasDerivAt (fun u=>-h u) (g s) s:=by
   intro s hs
   rw [Set.uIcc_of_le hxt.le] at hs
   have hs0:0<s:=by linarith [hs.1]
   have hls:0<Real.log s:=Real.log_pos (by linarith [hs.1])
   have hd1:HasDerivAt (fun u=>1/Real.log u) (-s⁻¹/(Real.log s)^2) s:=
    ((Real.hasDerivAt_log hs0.ne').inv hls.ne').congr_of_eventuallyEq
     (Eventually.of_forall fun u=>by simp [one_div])
   have hd2:HasDerivAt (fun u=>1/(Real.log u)^2)
    (-(2*Real.log s*s⁻¹)/((Real.log s)^2)^2) s:=by
    have hsq:HasDerivAt (fun u=>(Real.log u)^2) (2*Real.log s*s⁻¹) s:=by
     refine ((Real.hasDerivAt_log hs0.ne').pow 2).congr_deriv ?_; ring
    exact (hsq.inv (pow_ne_zero 2 hls.ne')).congr_of_eventuallyEq
     (Eventually.of_forall fun u=>by simp [one_div])
   refine (hd1.add hd2).neg.congr_deriv ?_
   dsimp only [g]; field_simp [hs0.ne',hls.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hbI t hxt).intervalIntegrable_of_Icc hxt.le)]
  ring
 have hca:∀ s:ℝ,x<s→0≤g s:=by
  intro s hxs; dsimp only [g]
  have hs0:0<s:=by linarith
  have hls:0<Real.log s:=Real.log_pos (by linarith)
  positivity
 let μ:=volume.restrict (Set.Ioi x)
 let K:ℝ→ℝ→ℝ:=fun t s=>if s<t then φ t*g s else 0
 have hcf:Integrable (Function.uncurry K) (μ.prod μ):=by
  have hfw:Measurable g:=
   (Real.measurable_log.add measurable_const).div (measurable_id.mul (Real.measurable_log.pow_const 3))
  have he7:AEStronglyMeasurable (Function.uncurry K) (μ.prod μ):=by
   have h1:AEStronglyMeasurable (fun p:ℝ×ℝ=>φ p.1*g p.2) (μ.prod μ):=
    (hφ_int.aestronglyMeasurable.comp_fst).mul (hfw.aestronglyMeasurable.comp_snd)
   have hqr:MeasurableSet {p:ℝ×ℝ | p.2<p.1}:=
    measurableSet_lt measurable_snd measurable_fst
   exact h1.indicator hqr |>.congr (Eventually.of_forall fun ⟨t,s⟩=>by
    simp [Function.uncurry,K,Set.indicator])
  refine ⟨he7,?_⟩
  rw [hasFiniteIntegral_iff_enorm,lintegral_prod _ he7.enorm]
  have haq:∫⁻ t,∫⁻ s,‖Function.uncurry K (t,s)‖ₑ ∂μ ∂μ≤
   ENNReal.ofReal (h x)*∫⁻ t,‖φ t‖ₑ ∂μ:=by
   rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
   refine lintegral_mono_ae ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hxt:x<t:=Set.mem_Ioi.mp ht
   have haX:∫⁻ s,‖K t s‖ₑ ∂μ=‖φ t‖ₑ*∫⁻ s in Set.Ioo x t,ENNReal.ofReal (g s):=by
    have heq:∀ s∈Set.Ioi x,‖K t s‖ₑ=
     Set.indicator (Set.Iio t) (fun s=>‖φ t‖ₑ*ENNReal.ofReal (g s)) s:=by
     intro s hs
     have hgs:=hca s (Set.mem_Ioi.mp hs)
     by_cases hst:s<t
     ·simp [K,hst,Set.indicator,enorm_mul,Real.enorm_eq_ofReal hgs]
     ·simp [K,hst,Set.indicator]
    rw [lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall heq))]
    rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
     Set.Iio_inter_Ioi,lintegral_const_mul _ (hfw.ennreal_ofReal)]
   rw [show (fun s=>‖Function.uncurry K (t,s)‖ₑ)=(fun s=>‖K t s‖ₑ) from rfl,haX]
   have hdu:∫⁻ s in Set.Ioo x t,ENNReal.ofReal (g s)=ENNReal.ofReal (h x-h t):=by
    have hbt:IntegrableOn g (Set.Ioc x t):=
     ((hbI t hxt).intervalIntegrable_of_Icc hxt.le).1
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
     ←ofReal_integral_eq_lintegral_ofReal hbt
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs=>hca s hs.1),
     hc3 t hxt]
   rw [hdu,mul_comm]
   have hq9:0≤h t:=by
    dsimp only [h]; have:0<Real.log t:=Real.log_pos (by linarith); positivity
   gcongr; linarith
  exact lt_of_le_of_lt haq (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ_int.2)
 have hfy:=MeasureTheory.integral_integral_swap hcf
 have hhp:∫ t,∫ s,K t s ∂μ ∂μ=h x*Qag x-∫ t in Set.Ioi x,φ t*h t:=by
  have haX:∀ t∈Set.Ioi x,∫ s,K t s ∂μ=φ t*(h x-h t):=by
   intro t ht
   have hxt:x<t:=Set.mem_Ioi.mp ht
   have heq:(fun s=>K t s)=Set.indicator (Set.Iio t) (fun s=>φ t*g s):=by
    ext s; by_cases hst:s<t<;>simp [K,hst,Set.indicator]
   rw [heq,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    Set.Iio_inter_Ioi,Measure.restrict_congr_set Ioo_ae_eq_Ioc,integral_const_mul,
    hc3 t hxt]
  rw [setIntegral_congr_fun measurableSet_Ioi haX]
  have hQ:(fun t=>φ t*(h x-h t))=fun t=>h x*φ t-φ t*h t:=by ext t; ring
  rw [hQ,integral_sub (hφ_int.const_mul (h x)) hφh_int,integral_const_mul]
  rfl
 have hhm:∫ s,∫ t,K t s ∂μ ∂μ=∫ s in Set.Ioi x,Qag s*g s:=by
  have haX:∀ s∈Set.Ioi x,∫ t,K t s ∂μ=Qag s*g s:=by
   intro s hs
   have hxs:x<s:=Set.mem_Ioi.mp hs
   have heq:(fun t=>K t s)=Set.indicator (Set.Ioi s) (fun t=>φ t*g s):=by
    ext t; by_cases hst:s<t<;>simp [K,hst,Set.indicator]
   rw [heq,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hxs.le),integral_mul_const]
   rfl
  exact setIntegral_congr_fun measurableSet_Ioi haX
 have hg5:Qs x-Real.eulerMascheroniConstant-Real.log (Real.log x)-
  (Qc x-x)/(x*Real.log x)=
  -Qag x*h x+∫ s in Set.Ioi x,Qag s*g s:=by
  linarith [hoT,hfy,hhp,hhm]
 have hhA:∀ u:ℝ,6000≤u→ |Qag u| ≤(10/100:ℝ)/Real.sqrt u:=by
  intro u hu
  have h1:=hI u hu
  have hqN:Real.log (2*Real.pi)≤21/10:=by
   have hei:2*Real.pi≤2^(3:ℕ):=by linarith [Real.pi_lt_d4]
   have:=Real.log_le_log (by positivity) hei
   rw [Real.log_pow] at this; push_cast at this; linarith [Real.log_two_lt_d9]
  have hfD:0≤Real.log (2*Real.pi):=Real.log_nonneg (by linarith [Real.pi_gt_d4])
  have hsq:(77:ℝ)≤Real.sqrt u:=by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have h2:Real.log (2*Real.pi)/u≤(3/100:ℝ)/Real.sqrt u:=by
   rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
   have hjE:Real.sqrt u*Real.sqrt u=u:=Real.mul_self_sqrt (by linarith)
   nlinarith
  have haO: |Qag u| ≤ |Qag u+Real.log (2*Real.pi)/u| + |Real.log (2*Real.pi)/u| :=by
   have:=abs_add_le (Qag u+Real.log (2*Real.pi)/u) (-(Real.log (2*Real.pi)/u))
   simpa using this
  rw [abs_of_nonneg (div_nonneg hfD (by linarith))] at haO
  rw [inv_eq_one_div] at h1
  have hsum:(7/100:ℝ)*(1/Real.sqrt u)+(3/100:ℝ)/Real.sqrt u=
   (10/100:ℝ)/Real.sqrt u:=by ring
  linarith
 have hho:-Qag x*h x≤(115/1000:ℝ)/(Real.sqrt x*Real.log x):=by
  have hIx:=(abs_le.mp (hhA x hx)).1
  have hlj:0≤h x:=by dsimp only [h]; positivity
  have hlX:h x≤(115/100:ℝ)/Real.log x:=by
   dsimp only [h]
   have h1:1/(Real.log x)^2≤(15/100:ℝ)/Real.log x:=by
    rw [div_le_div_iff₀ (by positivity) hah]; nlinarith
   have hsum:1/Real.log x+(15/100:ℝ)/Real.log x=(115/100:ℝ)/Real.log x:=by ring
   linarith
  calc -Qag x*h x
   ≤((10/100:ℝ)/Real.sqrt x)*h x:=mul_le_mul_of_nonneg_right (by linarith) hlj
   _≤((10/100:ℝ)/Real.sqrt x)*((115/100:ℝ)/Real.log x):=
        mul_le_mul_of_nonneg_left hlX (by positivity)
   _=(115/1000:ℝ)/(Real.sqrt x*Real.log x):=by ring
 have hkA:IntegrableOn (fun s=>Qag s*g s) (Set.Ioi x):=by
  have h:=hcf.integral_prod_right
  refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs=>?_)
  have hxs:x<s:=Set.mem_Ioi.mp hs
  have heq:(fun t=>K t s)=Set.indicator (Set.Ioi s) (fun t=>φ t*g s):=by
   ext t; by_cases hst:s<t<;>simp [K,hst,Set.indicator]
  change ∫ t,K t s ∂μ=Qag s*g s
  rw [heq,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
   Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hxs.le),integral_mul_const]; rfl
 have hdL:IntegrableOn (fun s:ℝ=>s^(-(3:ℝ)/2)) (Set.Ioi x):=
  integrableOn_Ioi_rpow_of_lt (by norm_num) hx0
 have hf1:∫ s in Set.Ioi x,s^(-(3:ℝ)/2)=2/Real.sqrt x:=by
  have hd:∀ s∈Set.Ici x,HasDerivAt (fun u:ℝ=>-2*u^(-((1:ℝ)/2))) (s^(-(3:ℝ)/2)) s:=by
   intro s hs
   have hs0:0<s:=by linarith [Set.mem_Ici.mp hs]
   have h1:=(Real.hasDerivAt_rpow_const (p:=-((1:ℝ)/2)) (Or.inl hs0.ne')).const_mul (-2)
   refine h1.congr_deriv ?_
   have:-((1:ℝ)/2)-1=-(3:ℝ)/2:=by norm_num
   rw [this]; ring
  have hbm:Tendsto (fun u:ℝ=>-2*u^(-((1:ℝ)/2))) atTop (𝓝 0):=by
   simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<1/2)).const_mul (-2 : ℝ)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hdL hbm]
  have hsq:x^(-((1:ℝ)/2))=(Real.sqrt x)⁻¹:=by
   rw [Real.sqrt_eq_rpow,←Real.rpow_neg hx0.le]
  rw [hsq]; ring
 have hhO:∫ s in Set.Ioi x,Qag s*g s≤(35/1000:ℝ)/(Real.sqrt x*Real.log x):=by
  let C:=(13/100:ℝ)/(Real.log x)^2
  have hle:∫ s in Set.Ioi x,Qag s*g s≤∫ s in Set.Ioi x,C*s^(-(3:ℝ)/2):=by
   refine setIntegral_mono_on hkA (hdL.const_mul C) measurableSet_Ioi fun s hs=>?_
   have hxs:x<s:=Set.mem_Ioi.mp hs
   have hs0:0<s:=by linarith
   have hls:(86/10:ℝ)≤Real.log s:=hcP.trans (Real.log_le_log hx0 hxs.le)
   have hIs:=(abs_le.mp (hhA s (by linarith))).2
   have hlL:g s≤((13/10:ℝ)/(Real.log x)^2)/s:=by
    dsimp only [g]
    have h1:Real.log s+2≤(13/10:ℝ)*Real.log s:=by linarith
    have h2:(Real.log x)^2≤(Real.log s)^2:=by nlinarith [Real.log_le_log hx0 hxs.le]
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have h3:(Real.log s+2)*((Real.log x)^2*s)≤
     (13/10:ℝ)*Real.log s*((Real.log s)^2*s):=
     mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hs0.le) (by positivity) (by positivity)
    linarith [show (13/10:ℝ)*Real.log s*((Real.log s)^2*s)=
     13/10*(s*Real.log s^3) by ring]
   have hrp:s^(-(3:ℝ)/2)=1/(Real.sqrt s*s):=by
    rw [show -(3:ℝ)/2=-((1:ℝ)/2+1) by norm_num,Real.rpow_neg hs0.le,
     Real.rpow_add hs0,Real.rpow_one,←Real.sqrt_eq_rpow,one_div]
   calc Qag s*g s
    ≤((10/100:ℝ)/Real.sqrt s)*g s:=mul_le_mul_of_nonneg_right hIs (hca s hxs)
    _≤((10/100:ℝ)/Real.sqrt s)*(((13/10:ℝ)/(Real.log x)^2)/s):=
         mul_le_mul_of_nonneg_left hlL (by positivity)
    _=C*(1/(Real.sqrt s*s)):=by dsimp only [C]; ring
    _=C*s^(-(3:ℝ)/2):=by rw [hrp]
  rw [integral_const_mul,hf1] at hle
  have haG:C*(2/Real.sqrt x)≤(35/1000:ℝ)/(Real.sqrt x*Real.log x):=by
   dsimp only [C]
   have heq:(13/100:ℝ)/(Real.log x)^2*(2/Real.sqrt x)=
    (26/100:ℝ)/(Real.sqrt x*(Real.log x)^2):=by ring
   rw [heq,div_le_div_iff₀ (by positivity) (by positivity)]
   have hcs:0<Real.sqrt x:=Real.sqrt_pos.mpr hx0
   nlinarith [mul_pos hcs hah]
  exact hle.trans haG
 have hsum:(115/1000:ℝ)/(Real.sqrt x*Real.log x)+
  (35/1000:ℝ)/(Real.sqrt x*Real.log x)=
  (15/100:ℝ)/(Real.sqrt x*Real.log x):=by ring
 linarith [hg5,hho,hhO,hsum]
private lemma QcO
 (haa:∀ x:ℝ,3000≤x→
  |Qm x-x^2/2+Real.log (2*Real.pi)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2))
 (hint:∀ x:ℝ,1≤x→IntegrableOn (fun u=>(Qc u-u)/u^2) (Set.Ioi x))
 (hI:∀ x:ℝ,6000≤x→
  |Qag x+Real.log (2*Real.pi)/x| ≤(7/100:ℝ)*(Real.sqrt x)⁻¹)
 (hbp:Tendsto (fun R=>Qs R-Real.log (Real.log R)) atTop
  (𝓝 Real.eulerMascheroniConstant))
 {n:ℕ} (hn:1≤n) (hx:6000≤Real.log (n:ℝ)):
 (σ 1 n:ℝ)<Real.exp Real.eulerMascheroniConstant*(n:ℝ)*Real.log (Real.log (n:ℝ)):=by
 set x:=Real.log (n:ℝ)
 have hx0:0<x:=by linarith
 have hah:0<Real.log x:=Real.log_pos (by linarith)
 set ε:=Real.log (1+1/x)/Real.log x
 set P:=(Icc 1 ⌊x⌋₊).filter Nat.Prime
 let ap:∀ p:ℕ,p.Prime→ℕ:=fun p hp=>Nat.find (Qar hx hp)
 let L:ℝ:=∑ p∈P,if hp:p.Prime then (ap p hp:ℝ)*Real.log (p:ℝ) else 0
 have hmS:Real.log ((σ 1 n:ℝ)/(n:ℝ))≤
  (∑ p∈P,if hp:p.Prime then Qo ε p (ap p hp) else 0)+ε*x:=by
  have heq:=QaC hn ε
  have hY:∑ p∈n.primeFactors,Qo ε p (n.factorization p)=
   (∑ p∈n.primeFactors.filter (·≤⌊x⌋₊),Qo ε p (n.factorization p))+
   (∑ p∈n.primeFactors.filter (fun p=>¬(p≤⌊x⌋₊)),Qo ε p (n.factorization p)):=
   (Finset.sum_filter_add_sum_filter_not n.primeFactors (·≤⌊x⌋₊) _).symm
  have h1:∑ p∈n.primeFactors.filter (·≤⌊x⌋₊),Qo ε p (n.factorization p)≤
   ∑ p∈P,if hp:p.Prime then Qo ε p (ap p hp) else 0:=by
   have hQ:n.primeFactors.filter (·≤⌊x⌋₊)⊆P:=by
    intro p hp
    have hp':=Finset.mem_filter.mp hp
    have hpr:=Nat.prime_of_mem_primeFactors hp'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos,hp'.2⟩,hpr⟩
   calc ∑ p∈n.primeFactors.filter (·≤⌊x⌋₊),Qo ε p (n.factorization p)
    ≤∑ p∈n.primeFactors.filter (·≤⌊x⌋₊),
         (if hp:p.Prime then Qo ε p (ap p hp) else 0):=by
         refine Finset.sum_le_sum fun p hp=>?_
         have hp':=Finset.mem_filter.mp hp
         have hpr:=Nat.prime_of_mem_primeFactors hp'.1
         rw [dif_pos hpr]
         exact (QE hx hpr
          ((Nat.cast_le.mpr hp'.2).trans (Nat.floor_le hx0.le))).1 _
    _≤∑ p∈P,if hp:p.Prime then Qo ε p (ap p hp) else 0:=by
         refine Finset.sum_le_sum_of_subset_of_nonneg hQ fun p hp _=>?_
         have hp':=Finset.mem_filter.mp hp
         rw [dif_pos hp'.2]
         have h0:=(QE hx hp'.2
          ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp'.1).2).trans (Nat.floor_le hx0.le))).1 0
         rwa [QaH] at h0
  have h2:∑ p∈n.primeFactors.filter (fun p=>¬(p≤⌊x⌋₊)),
   Qo ε p (n.factorization p)≤0:=by
   refine Finset.sum_nonpos fun p hp=>?_
   have hp':=Finset.mem_filter.mp hp
   have hpr:=Nat.prime_of_mem_primeFactors hp'.1
   have hb8:x<(p:ℝ):=(Nat.lt_floor_add_one x).trans_le (by exact_mod_cast (by omega : ⌊x⌋₊+1≤p))
   have hct:Real.log (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(0+1)-1)))≤
    ε*Real.log (p:ℝ):=by
    have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hpr.two_le
    have haN:(p:ℝ)-1≠0:=by linarith
    have haY:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(0+1)-1))=1/(p:ℝ):=by
     simp only [zero_add,pow_one]; field_simp
    rw [haY]
    have hfE:Real.log (1+1/(p:ℝ))≤Real.log (1+1/x):=
     Real.log_le_log (by positivity) (by gcongr)
    have haC:Real.log x≤Real.log (p:ℝ):=Real.log_le_log hx0 hb8.le
    have hdF:0<1/x:=by positivity
    have hnn:0≤Real.log (1+1/x):=Real.log_nonneg (by linarith)
    dsimp only [ε]
    rw [div_mul_eq_mul_div,le_div_iff₀ hah]
    exact (mul_le_mul_of_nonneg_right hfE hah.le).trans
     (mul_le_mul_of_nonneg_left haC hnn)
   have hle:=QK hpr hct (n.factorization p) (Nat.zero_le _)
   rwa [QaH] at hle
  linarith
 have hkL:(∑ p∈P,if hp:p.Prime then Qo ε p (ap p hp) else 0)+ε*x-
  (Real.eulerMascheroniConstant+Real.log (Real.log x))=
  (∑ p∈P,if hp:p.Prime then QX x hx p hp else 0)+
  (Qs x-Real.eulerMascheroniConstant-Real.log (Real.log x)-(Qc x-x)/(x*Real.log x))+
  (1/(x*Real.log x)-ε)*(L-x):=by
  have hfF:∑ p∈P,(if hp:p.Prime then Qo ε p (ap p hp) else 0)=
   Qs x+(∑ p∈P,if hp:p.Prime then
    Real.log (1-((p:ℝ)^(ap p hp+1))⁻¹)+QO (Nat.log p ⌊x⌋₊) (1/(p:ℝ)) else 0)-
   ε*L:=by
   rw [Qcd,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun p hp=>?_
   have hpr:=(Finset.mem_filter.mp hp).2
   rw [dif_pos hpr,dif_pos hpr,dif_pos hpr]
   dsimp only [Qo,QO]
   rw [Qy hpr]
   have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hpr.two_le
   have hjH:(0:ℝ)<(p:ℝ)^(ap p hpr+1):=by positivity
   have h1m:0<1-((p:ℝ)^(ap p hpr+1))⁻¹:=by
    have:((p:ℝ)^(ap p hpr+1))⁻¹≤1/2:=by
     rw [inv_eq_one_div,div_le_div_iff₀ hjH (by norm_num)]
     have:(2:ℝ)≤(p:ℝ)^(ap p hpr+1):=by
      exact_mod_cast (le_trans hpr.two_le (Nat.le_self_pow (Nat.succ_ne_zero _) p))
     linarith
    linarith
   have hbD:((p:ℝ)^(ap p hpr+1)-1)/((p:ℝ)^(ap p hpr)*((p:ℝ)-1))=
    (1-1/(p:ℝ))⁻¹*(1-((p:ℝ)^(ap p hpr+1))⁻¹):=by
    have hp0:(p:ℝ)≠0:=by linarith
    have haN:(p:ℝ)-1≠0:=by linarith
    have hgn:(p:ℝ)^(ap p hpr)≠0:=by positivity
    rw [pow_succ]; field_simp
   have hpM:0<1-1/(p:ℝ):=by
    have:1/(p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hp2
    linarith
   rw [hbD,Real.log_mul (inv_pos.mpr hpM).ne' h1m.ne',Real.log_inv]
   have ha8:∑ j∈Icc 1 (Nat.log p ⌊x⌋₊),1/((j:ℝ)*(p:ℝ)^j)=
    ∑ j∈range (Nat.log p ⌊x⌋₊),(1/(p:ℝ))^(j+1)/((j+1:ℕ):ℝ):=by
    refine Finset.sum_bij (fun j _=>j-1) ?_ ?_ ?_ ?_
    ·intro j hj; simp only [mem_Icc,mem_range] at hj ⊢; omega
    ·intro j₁ hj₁ j₂ hj₂ heq; simp only [mem_Icc] at hj₁ hj₂; omega
    ·intro j hj; simp only [mem_range] at hj
     exact ⟨j+1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    ·intro j hj; simp only [mem_Icc] at hj
     have hj1:j-1+1=j:=by omega
     rw [hj1,one_div_pow]; ring
   rw [ha8]; ring
  have hgB:L-Qc x=
   ∑ p∈P,if hp:p.Prime then ((ap p hp-Nat.log p ⌊x⌋₊:ℕ):ℝ)*Real.log (p:ℝ) else 0:=by
   dsimp only [L]; rw [Qaj,←Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun p hp=>?_
   have hp':=Finset.mem_filter.mp hp
   rw [dif_pos hp'.2,dif_pos hp'.2]
   have hpx:(p:ℝ)≤x:=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hp'.1).2).trans (Nat.floor_le hx0.le)
   have hle:=(QE hx hp'.2 hpx).2.2.1
   rw [Nat.cast_sub hle]; ring
  have hmb:∑ p∈P,(if hp:p.Prime then QX x hx p hp else 0)=
   (∑ p∈P,if hp:p.Prime then
    Real.log (1-((p:ℝ)^(ap p hp+1))⁻¹)+QO (Nat.log p ⌊x⌋₊) (1/(p:ℝ)) else 0)-
   (L-Qc x)/(x*Real.log x):=by
   rw [hgB,Finset.sum_div,←Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun p hp=>?_
   have hpr:=(Finset.mem_filter.mp hp).2
   rw [dif_pos hpr,dif_pos hpr,dif_pos hpr]; rfl
  have hfZ:(L-Qc x)/(x*Real.log x)+(Qc x-x)/(x*Real.log x)=
   (L-x)/(x*Real.log x):=by ring
  linarith [hfF,hmb,hfZ,
   show (1/(x*Real.log x)-ε)*(L-x)=(L-x)/(x*Real.log x)-ε*L+ε*x by ring]
 have hm8:(1/(x*Real.log x)-ε)*(L-x)≤(1/100:ℝ)/(Real.sqrt x*Real.log x):=by
  have hε_diff_nn:0≤1/(x*Real.log x)-ε:=by
   dsimp only [ε]
   have h1:Real.log (1+1/x)≤1/x:=by
    have h1x:0<1/x:=by positivity
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ)<1+1/x)]
   have h2:Real.log (1+1/x)/Real.log x≤(1/x)/Real.log x:=
    div_le_div_of_nonneg_right h1 hah.le
   rw [div_div] at h2; linarith
  have hε_diff_ub:1/(x*Real.log x)-ε≤1/(2*x^2*Real.log x):=by
   dsimp only [ε]
   have h1:=Qb4 (by positivity : (0 : ℝ)≤1/x)
   have h2:(1/x-Real.log (1+1/x))/Real.log x≤((1/x)^2/2)/Real.log x:=
    div_le_div_of_nonneg_right (by linarith) hah.le
   have hl:1/(x*Real.log x)-Real.log (1+1/x)/Real.log x=
    (1/x-Real.log (1+1/x))/Real.log x:=by field_simp [hx0.ne',hah.ne']
   have hr:((1/x)^2/2)/Real.log x=1/(2*x^2*Real.log x):=by
    field_simp [hx0.ne',hah.ne']
   linarith
  have hjo:L≤2*x:=by
   set a:=Real.sqrt (2*(x+1))
   have hrg:L-Qc x≤a*(2*Real.log x):=by
    have hnT:L-Qc x=
     ∑ p∈P,if hp:p.Prime then ((ap p hp-Nat.log p ⌊x⌋₊:ℕ):ℝ)*Real.log (p:ℝ) else 0:=by
     dsimp only [L]; rw [Qaj,←Finset.sum_sub_distrib]
     refine Finset.sum_congr rfl fun p hp=>?_
     have hp':=Finset.mem_filter.mp hp
     rw [dif_pos hp'.2,dif_pos hp'.2]
     have hle:=(QE hx hp'.2
      ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp'.1).2).trans (Nat.floor_le hx0.le))).2.2.1
     rw [Nat.cast_sub hle]; ring
    rw [hnT]
    set P_lo:=P.filter (·≤⌊a⌋₊)
    have hiU:∀ p∈P,p∉P_lo→
     (if hp:p.Prime then ((ap p hp-Nat.log p ⌊x⌋₊:ℕ):ℝ)*Real.log (p:ℝ) else 0)=0:=by
     intro p hp hnot
     have hp':=Finset.mem_filter.mp hp
     rw [dif_pos hp'.2]
     have hb8:a<(p:ℝ):=by
      have:⌊a⌋₊<p:=by
       by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hp,by omega⟩)
      exact (Nat.lt_floor_add_one a).trans_le (by exact_mod_cast this)
     have hpx:(p:ℝ)≤x:=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hp'.1).2).trans (Nat.floor_le hx0.le)
     have ⟨hlU,hcH⟩:=(QE hx hp'.2 hpx).2.2.2.1 hb8
     dsimp only [ap]; rw [hlU,hcH]; simp
    rw [←Finset.sum_subset (Finset.filter_subset _ P) hiU]
    calc ∑ p∈P_lo,(if hp:p.Prime then ((ap p hp-Nat.log p ⌊x⌋₊:ℕ):ℝ)*Real.log (p:ℝ) else 0)
     ≤∑ _p∈P_lo,(2*Real.log x):=by
          refine Finset.sum_le_sum fun p hp=>?_
          have hp':=Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
          rw [dif_pos hp'.2]
          have hpx:(p:ℝ)≤x:=
           (Nat.cast_le.mpr (Finset.mem_Icc.mp hp'.1).2).trans (Nat.floor_le hx0.le)
          have hub:=(QE hx hp'.2 hpx).2.2.2.2
          have hlp:0≤Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast hp'.2.one_lt.le)
          have hqU:((ap p hp'.2-Nat.log p ⌊x⌋₊:ℕ):ℝ)≤(ap p hp'.2:ℝ):=by
           exact_mod_cast Nat.sub_le _ _
          nlinarith
     _=(P_lo.card:ℝ)*(2*Real.log x):=by rw [Finset.sum_const,nsmul_eq_mul]
     _≤(⌊a⌋₊:ℝ)*(2*Real.log x):=by
          have hQ:P_lo⊆Icc 1 ⌊a⌋₊:=fun p hp=>by
           have h1:=Finset.mem_filter.mp hp
           exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1).1,h1.2⟩
          have hgv:P_lo.card≤⌊a⌋₊:=by
           have:=Finset.card_le_card hQ
           rwa [Nat.card_Icc,Nat.add_sub_cancel] at this
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgv) (by positivity)
     _≤a*(2*Real.log x):=mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
   have hqX:=(Qac haa (t:=x) (by linarith)).2
   have hfX:a≤2*Real.sqrt x:=by
    dsimp only [a]; rw [Real.sqrt_le_left (by positivity)]
    have:(2*Real.sqrt x)^2=4*x:=by rw [mul_pow,Real.sq_sqrt hx0.le]; ring
    linarith
   have hek:Real.log x≤Real.sqrt x/5:=by
    have h1:Real.log (x^((1:ℝ)/4))≤x^((1:ℝ)/4)/Real.exp 1:=by
     have h2:=Real.log_le_sub_one_of_pos (div_pos (by positivity : 0<x^((1 : ℝ)/4)) (Real.exp_pos 1))
     rw [Real.log_div (by positivity) (Real.exp_pos 1).ne',Real.log_exp] at h2; linarith
    rw [Real.log_rpow hx0] at h1
    have hgz:(27/10:ℝ)≤Real.exp 1:=by linarith [Real.exp_one_gt_d9]
    have h2:Real.log x≤(40/27:ℝ)*x^((1:ℝ)/4):=by
     have hbO:=div_le_div_of_nonneg_left (by positivity : 0≤x^((1 : ℝ)/4)) (by norm_num) hgz
     linarith
    have hpe:(8:ℝ)≤x^((1:ℝ)/4):=by
     have h8:((8:ℝ)^(4:ℝ))≤x:=by norm_num; linarith
     have h9:=Real.rpow_le_rpow (by positivity) h8 (by norm_num : (0 : ℝ)≤1/4)
     rwa [←Real.rpow_mul (by norm_num),show (4 : ℝ)*((1 : ℝ)/4)=1 by norm_num,Real.rpow_one] at h9
    have hrf:x^((1:ℝ)/4)*x^((1:ℝ)/4)=Real.sqrt x:=by
     rw [←Real.rpow_add hx0,Real.sqrt_eq_rpow]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left hpe (by positivity : 0≤x^((1 : ℝ)/4))]
   have hq8:Real.sqrt x*Real.sqrt x=x:=Real.mul_self_sqrt hx0.le
   have had:a*(2*Real.log x)≤(4/5:ℝ)*x:=by
    have h1:=mul_le_mul hfX (mul_le_mul_of_nonneg_left hek (by norm_num : (0 : ℝ)≤2))
     (by positivity) (by positivity)
    nlinarith
   linarith
  have hdq:(77:ℝ)≤Real.sqrt x:=by rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  calc (1/(x*Real.log x)-ε)*(L-x)
   ≤(1/(x*Real.log x)-ε)*x:=mul_le_mul_of_nonneg_left (by linarith) hε_diff_nn
   _≤(1/(2*x^2*Real.log x))*x:=mul_le_mul_of_nonneg_right hε_diff_ub hx0.le
   _=1/(2*x*Real.log x):=by field_simp [hx0.ne',hah.ne']
   _≤(1/100:ℝ)/(Real.sqrt x*Real.log x):=by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq:Real.sqrt x*Real.sqrt x=x:=Real.mul_self_sqrt hx0.le
        nlinarith [mul_le_mul_of_nonneg_right hdq (by positivity : 0≤Real.sqrt x*Real.log x)]
 have hT:=QcM haa hx
 have hM:=Qch haa hint hI hbp hx
 have haf:0<Real.sqrt x*Real.log x:=by positivity
 have hi9:-(25/100:ℝ)/(Real.sqrt x*Real.log x)+
  (15/100:ℝ)/(Real.sqrt x*Real.log x)+
  (1/100:ℝ)/(Real.sqrt x*Real.log x)<0:=by
  have:-(25/100:ℝ)/(Real.sqrt x*Real.log x)+
   (15/100:ℝ)/(Real.sqrt x*Real.log x)+
   (1/100:ℝ)/(Real.sqrt x*Real.log x)=
   -(9/100:ℝ)/(Real.sqrt x*Real.log x):=by ring
  rw [this]; exact div_neg_of_neg_of_pos (by norm_num) haf
 have hdE:Real.log ((σ 1 n:ℝ)/(n:ℝ))<
  Real.eulerMascheroniConstant+Real.log (Real.log x):=by
  linarith [hmS,hkL,hT,hM,hm8,hi9]
 have hav:0<(σ 1 n:ℝ)/(n:ℝ):=by
  have h1:1≤σ 1 n:=by
   rw [ArithmeticFunction.sigma_apply]; simp only [pow_one]
   exact Finset.single_le_sum (f:=fun d:ℕ=>d) (fun _ _=>Nat.zero_le _)
    (Nat.one_mem_divisors.mpr (by omega))
  exact div_pos (by exact_mod_cast h1) (by positivity)
 have hcx:=Real.exp_lt_exp.mpr hdE
 rw [Real.exp_log hav,Real.exp_add,Real.exp_log hah] at hcx
 have hE:(0:ℝ)<(n:ℝ):=by positivity
 rw [div_lt_iff₀ hE] at hcx
 linarith
theorem QbH
 (haa:∀ x:ℝ,3000≤x→
  |Qm x-x^2/2+Real.log (2*Real.pi)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2))
 (hint:∀ x:ℝ,1≤x→IntegrableOn (fun u=>(Qc u-u)/u^2) (Set.Ioi x))
 (hI:∀ x:ℝ,6000≤x→
  |Qag x+Real.log (2*Real.pi)/x| ≤(7/100:ℝ)*(Real.sqrt x)⁻¹)
 (hbp:Tendsto (fun R=>Qs R-Real.log (Real.log R)) atTop
  (𝓝 Real.eulerMascheroniConstant)):
 ∀ n>5040,Even n→2*n<σ 1 n→
  (σ 1 n:ℝ)<Real.exp Real.eulerMascheroniConstant*n*Real.log (Real.log n):=by
 intro n hn hf2 _
 by_cases h1:n<10080
 ·exact QcI hn h1 hf2
 ·by_cases h2:Real.log (n:ℝ)≤6000
  ·exact QcL (by omega) h2
  ·exact QcO haa hint hI hbp (by omega) (le_of_not_ge h2)
end OMA.RobinCA
namespace OMA.RobinHadamard
open Real MeasureTheory Filter Topology ArithmeticFunction Finset
open scoped BigOperators
private lemma QcW:(1144/1000:ℝ)<Real.log Real.pi:=by
 rw [Real.lt_log_iff_exp_lt Real.pi_pos]
 have h1:Real.exp (1144/1000:ℝ)=Real.exp 1*Real.exp (144/1000:ℝ):=by
  rw [←Real.exp_add]; ring_nf
 have h2:Real.exp (144/1000:ℝ)≤1+(144/1000:ℝ)+(144/1000:ℝ)^2/2+
  (144/1000:ℝ)^3/6+(144/1000:ℝ)^4:=by
  have hb:=Real.exp_bound (x:=(144/1000:ℝ)) (n:=4)
   (by norm_num) (by norm_num)
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
   Finset.sum_range_succ,Finset.sum_range_zero] at hb
  simp only [Nat.factorial] at hb
  have hib:=(abs_sub_le_iff.mp hb).1
  norm_num at hib ⊢
  linarith
 have he:Real.exp 1<2718281829/1000000000:=by
  have:=Real.exp_one_lt_d9; linarith
 have hpi:(31415/10000:ℝ)<Real.pi:=by
  have:=Real.pi_gt_d4; linarith
 rw [h1]
 have hD:0<Real.exp 1:=Real.exp_pos 1
 nlinarith
private lemma Qcz:(harmonic 16:ℝ)=2436559/720720:=by
 have h:harmonic 16=(2436559/720720:ℚ):=by
  simp only [harmonic,Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num
 rw [h]
 norm_num
private lemma Qct (k:ℕ) (hk:1≤k):
 (1:ℝ)/(2*((k:ℝ)+1)*((k:ℝ)+2))≤ZetaAsymptotics.term k 1:=by
 have hD:(0:ℝ)<k:=Nat.cast_pos.mpr hk
 have h1:(1:ℝ)/(2*((k:ℝ)+1)^2)≤ZetaAsymptotics.term k 1:=by
  rw [ZetaAsymptotics.term,intervalIntegral.integral_of_le (by linarith : (k : ℝ)≤k+1)]
  have hbY:(1:ℝ)/(2*((k:ℝ)+1)^2)=
   ∫ x:ℝ in Set.Ioc (k:ℝ) (k+1),(x-k)/((k:ℝ)+1)^2:=by
   rw [←intervalIntegral.integral_of_le (by linarith : (k : ℝ)≤k+1),
    intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun x:ℝ=>x) (k:ℝ)]
   simp only [sub_self,add_sub_cancel_left]
   rw [integral_id]
   norm_num
   ring
  rw [hbY]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun x hx=>?_
  ·exact ((continuous_id.sub continuous_const).div_const _).continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self
  ·exact (ZetaAsymptotics.term_welldef hk zero_lt_one).1
  ·have hxk:0≤x-k:=sub_nonneg.mpr hx.1.le
   have hfB:0<x:=hD.trans hx.1
   have hsq:x^((1:ℝ)+1)=x^2:=by
    rw [show (1:ℝ)+1=(2:ℕ) by norm_num,Real.rpow_natCast]
   rw [hsq]
   exact div_le_div_of_nonneg_left hxk (sq_pos_of_pos hfB)
    (sq_le_sq' (by linarith) hx.2)
 refine le_trans ?_ h1
 have hk1:(0:ℝ)<(k:ℝ)+1:=by positivity
 have hk2:(0:ℝ)<(k:ℝ)+2:=by positivity
 rw [one_div_le_one_div (by positivity) (by positivity)]
 nlinarith
private lemma Qbu:
 Real.eulerMascheroniConstant≤(harmonic 16:ℝ)-Real.log 16-1/34:=by
 have hrC:∑' n:ℕ,ZetaAsymptotics.term (n+1) 1=1-Real.eulerMascheroniConstant:=
  ZetaAsymptotics.term_tsum_one.tsum_eq
 have hd8:=ZetaAsymptotics.term_tsum_one.summable
 have hY:∑ n∈Finset.range 15,ZetaAsymptotics.term (n+1) 1+
  ∑' n:ℕ,ZetaAsymptotics.term (n+15+1) 1=
  ∑' n:ℕ,ZetaAsymptotics.term (n+1) 1:=
  hd8.sum_add_tsum_nat_add 15
 have hoN:∑ n∈Finset.range 15,ZetaAsymptotics.term (n+1) 1=
  Real.log 16-(harmonic 16:ℝ)+1:=by
  have:=ZetaAsymptotics.termSum_one 15
  unfold ZetaAsymptotics.termSum at this
  simpa [show (15:ℝ)+1=16 by norm_num] using this
 have hql:(1/34:ℝ)≤∑' n:ℕ,ZetaAsymptotics.term (n+15+1) 1:=by
  have har:HasSum (fun n:ℕ=>
   (1/2:ℝ)*(1/((n:ℝ)+17)-1/((n:ℝ)+18))) (1/34):=by
   rw [hasSum_iff_tendsto_nat_of_nonneg]
   ·have haI:∀ N:ℕ,
     ∑ n∈Finset.range N,(1/2:ℝ)*(1/((n:ℝ)+17)-1/((n:ℝ)+18))=
      1/34-(1/2)*(1/((N:ℝ)+17)):=by
     intro N
     induction N with
     | zero=>norm_num
     | succ N ih=>
      rw [Finset.sum_range_succ,ih]
      push_cast
      ring
    simp_rw [haI]
    have hal:Tendsto (fun N:ℕ=>(1/2:ℝ)*(1/((N:ℝ)+17))) atTop (𝓝 (0:ℝ)):=by
     have h1:Tendsto (fun N:ℕ=>(N:ℝ)+17) atTop atTop:=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
     have h2:Tendsto (fun N:ℕ=>(1:ℝ)/((N:ℝ)+17)) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop h1
     simpa using tendsto_const_nhds.mul h2
    simpa using tendsto_const_nhds.sub hal
   ·intro n
    have h1:(0:ℝ)<(n:ℝ)+17:=by positivity
    have h2:(n:ℝ)+17≤(n:ℝ)+18:=by linarith
    have:=one_div_le_one_div_of_le h1 h2
    linarith
  rw [←har.tsum_eq]
  refine Summable.tsum_le_tsum (fun n=>?_) har.summable
   ((summable_nat_add_iff 15).mpr hd8)
  have hge:=Qct (n+15+1) (by omega)
  refine le_trans (le_of_eq ?_) hge
  push_cast
  have h1:((n:ℝ)+17)≠0:=by positivity
  have h2:((n:ℝ)+18)≠0:=by positivity
  field_simp
  ring
 linarith
private lemma Qa4:
 2+Real.eulerMascheroniConstant-Real.log (4*Real.pi)<49/1000:=by
 have hk6:Real.log 16=4*Real.log 2:=by
  rw [show (16:ℝ)=(2:ℝ)^(4:ℕ) by norm_num,Real.log_pow]
  norm_num
 have hj6:Real.log (4*Real.pi)=2*Real.log 2+Real.log Real.pi:=by
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne',
   show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,Real.log_pow]
  norm_num
 have haC:(693147/1000000:ℝ)<Real.log 2:=by
  have:=Real.log_two_gt_d9; linarith
 have hpi:=QcW
 have hdn:=Qbu
 rw [Qcz,hk6] at hdn
 rw [hj6]
 linarith
noncomputable def xi (s:ℂ):ℂ:=
 s*(s-1)*completedRiemannZeta₀ s+1
private lemma Qay:Differentiable ℂ xi:=by
 unfold xi
 exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
  differentiable_completedZeta₀).add_const 1
private lemma Qan (S:Set ℂ):AnalyticOnNhd ℂ xi S:=
 Qay.differentiableOn.analyticOnNhd isOpen_univ |>.mono (Set.subset_univ S)
private lemma Qaz:xi 0=1:=by
 simp [xi]
private lemma QcA:xi 1=1:=by
 simp [xi]
private lemma QaT (s:ℂ):xi (1-s)=xi s:=by
 simp only [xi,completedRiemannZeta₀_one_sub]
 ring
private lemma Qau {s:ℂ} (hs0:s≠0) (hs1:s≠1):
 xi s=s*(s-1)*completedRiemannZeta s:=by
 rw [xi,completedRiemannZeta_eq]
 have h1s:(1:ℂ)-s≠0:=sub_ne_zero.mpr hs1.symm
 field_simp [hs0,h1s]
 ring
private lemma Qq {s:ℂ} (hs0:s≠0) (hs1:s≠1)
 (hG:Complex.Gammaℝ s≠0):
 xi s=s*(s-1)*Complex.Gammaℝ s*riemannZeta s:=by
 rw [Qau hs0 hs1,riemannZeta_def_of_ne_zero hs0]
 field_simp [hG]
private lemma QbZ:
 deriv xi 0=-((Real.eulerMascheroniConstant-Complex.log (4*Real.pi))/2+1):=by
 have hd:HasDerivAt xi (-completedRiemannZeta₀ 0) 0:=by
  unfold xi
  have h1:HasDerivAt (fun s:ℂ=>s*(s-1)) (-1) 0:=by
   have:=(hasDerivAt_id (0:ℂ)).fun_mul ((hasDerivAt_id (0:ℂ)).sub_const 1)
   simpa using this
  have h2:HasDerivAt completedRiemannZeta₀ (deriv completedRiemannZeta₀ 0) 0:=
   (differentiable_completedZeta₀ 0).hasDerivAt
  have h3:=(h1.fun_mul h2).add_const (1:ℂ)
  simpa using h3
 rw [hd.deriv,completedRiemannZeta₀_zero]
private lemma QcJ:
 deriv xi 1=(Real.eulerMascheroniConstant-Complex.log (4*Real.pi))/2+1:=by
 have hcomp:HasDerivAt (fun s:ℂ=>xi (1-s)) (-deriv xi 1) 0:=by
  have h1:HasDerivAt (fun s:ℂ=>(1:ℂ)-s) (-1) 0:=by
   simpa using (hasDerivAt_const (0:ℂ) (1:ℂ)).fun_sub (hasDerivAt_id (0:ℂ))
  have h2:HasDerivAt xi (deriv xi 1) (1-(0:ℂ)):=by
   simpa using (Qay 1).hasDerivAt
  simpa [Function.comp_def] using h2.comp (0:ℂ) h1
 have heq:(fun s:ℂ=>xi (1-s))=xi:=funext QaT
 rw [heq] at hcomp
 have h:=hcomp.deriv
 rw [QbZ] at h
 exact neg_inj.mp h.symm
private lemma QcR (s:ℂ):
 Complex.Gammaℝ (starRingEnd ℂ s)=starRingEnd ℂ (Complex.Gammaℝ s):=by
 simp only [Complex.Gammaℝ_def,map_mul,←Complex.Gamma_conj]
 congr 1
 ·have hie:((Real.pi:ℂ)).arg≠Real.pi:=by
   rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
   exact Real.pi_pos.ne
  have hcp:=Complex.conj_cpow (Real.pi:ℂ) (-(starRingEnd ℂ s)/2) hie
  rw [Complex.conj_ofReal,map_div₀,map_neg,RingHomCompTriple.comp_apply,
   RingHom.id_apply,map_ofNat] at hcp
  exact hcp
 ·simp [map_div₀,map_ofNat]
private lemma Qdg (s:ℂ):xi (starRingEnd ℂ s)=starRingEnd ℂ (xi s):=by
 rcases eq_or_ne s 0 with rfl | hs0
 ·simp [Qaz]
 rcases eq_or_ne s 1 with rfl | hs1
 ·simp [QcA]
 have hr6:starRingEnd ℂ s≠0:=by simpa using hs0
 have hdp:starRingEnd ℂ s≠1:=by
  intro h; apply hs1; simpa using congrArg (starRingEnd ℂ) h
 have hne:∀ z:ℂ,z≠0→z≠1→0<z.re→
  xi (starRingEnd ℂ z)=starRingEnd ℂ (xi z):=by
  intro z hz0 hz1 hbW
  have hhX:starRingEnd ℂ z≠1:=by
   intro h; apply hz1; simpa using congrArg (starRingEnd ℂ) h
  have hG:Complex.Gammaℝ z≠0:=Complex.Gammaℝ_ne_zero_of_re_pos hbW
  have hG':Complex.Gammaℝ (starRingEnd ℂ z)≠0:=
   Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using hbW)
  rw [Qq (by simpa using hz0) hhX hG',
   Qq hz0 hz1 hG,QcR,riemannZeta_conj]
  simp
 by_cases hre:0<s.re
 ·exact hne s hs0 hs1 hre
 ·have hph:0<(1-s).re:=by simp; linarith
  have h1:=hne (1-s) (sub_ne_zero.mpr hs1.symm)
   (by intro h; apply hs0; linear_combination -h) hph
  have hQ:starRingEnd ℂ (1-s)=1-starRingEnd ℂ s:=by simp
  rw [hQ,QaT,QaT] at h1
  exact h1
private lemma QaB {s:ℂ} (hs:1≤ s.re):
 completedRiemannZeta s≠0:=by
 have hs0:s≠0:=by intro h; rw [h] at hs; norm_num at hs
 have hz:riemannZeta s≠0:=riemannZeta_ne_zero_of_one_le_re hs
 intro h
 rw [riemannZeta_def_of_ne_zero hs0,h,zero_div] at hz
 exact hz rfl
private lemma QI {s:ℂ} (hs:s.re≤0):xi s≠0:=by
 rcases eq_or_ne s 0 with rfl | hs0
 ·rw [Qaz]; exact one_ne_zero
 have hs1:s≠1:=by intro h; rw [h] at hs; norm_num at hs
 rw [Qau hs0 hs1,←completedRiemannZeta_one_sub]
 refine mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) ?_
 exact QaB (by simp; linarith)
private lemma QaU {s:ℂ} (hs:1≤ s.re):xi s≠0:=by
 rw [←QaT]
 exact QI (by simp; linarith)
private lemma Qab {s:ℂ} (h0:0<s.re) (h1:s.re<1):
 xi s=0↔riemannZeta s=0:=by
 have hs0:s≠0:=by intro h; rw [h] at h0; norm_num at h0
 have hs1:s≠1:=by intro h; rw [h] at h1; norm_num at h1
 have hG:Complex.Gammaℝ s≠0:=Complex.Gammaℝ_ne_zero_of_re_pos h0
 rw [Qq hs0 hs1 hG]
 simp [hs0,sub_ne_zero.mpr hs1,hG]
private lemma Qk (hRH:RiemannHypothesis) {ρ:ℂ} (hρ:xi ρ=0):
 ρ.re=1/2:=by
 have h0:0<ρ.re:=by
  by_contra h; push Not at h; exact QI h hρ
 have h1:ρ.re<1:=by
  by_contra h; push Not at h; exact QaU h hρ
 have hz:riemannZeta ρ=0:=(Qab h0 h1).mp hρ
 refine hRH ρ hz ?_ (by intro h; rw [h] at h1; norm_num at h1)
 rintro ⟨n,rfl⟩
 have hre:((-2:ℂ)*((n:ℂ)+1)).re=-2*((n:ℝ)+1):=by simp
 rw [hre] at h0
 linarith [Nat.cast_nonneg (α:=ℝ) n]
private lemma Qbg {t:ℝ} (ht:1≤t):
 0≤HurwitzZeta.evenKernel 0 t-1∧
  HurwitzZeta.evenKernel 0 t-1≤4*Real.exp (-t):=by
 have ht0:0<t:=by linarith
 have hiz:HasSum (fun n:ℕ=>2*Real.exp (-Real.pi*((n:ℝ)+1)^2*t))
  (HurwitzZeta.evenKernel 0 t-1):=by
  have h:=HurwitzZeta.hasSum_nat_cosKernel₀ 0 ht0
  simp only [QuotientAddGroup.mk_zero,←HurwitzZeta.evenKernel_eq_cosKernel_of_zero,
   mul_zero,zero_mul,Real.cos_zero,mul_one] at h
  exact h
 constructor
 ·rw [←hiz.tsum_eq]
  exact tsum_nonneg fun n=>by positivity
 ·have hmo:0<Real.exp (-t):=Real.exp_pos (-t)
  have hrJ:Real.exp (-t)≤1/2:=by
   have h1:Real.exp (-t)≤Real.exp (-1):=Real.exp_le_exp.mpr (by linarith)
   have h2:(2:ℝ)≤Real.exp 1:=by
    have:=Real.exp_one_gt_d9; linarith
   calc Real.exp (-t)≤Real.exp (-1):=h1
    _=(Real.exp 1)⁻¹:=Real.exp_neg 1
    _≤1/2:=by rw [one_div]; exact inv_anti₀ (by norm_num) h2
  have hbe:HasSum (fun n:ℕ=>2*(Real.exp (-t))^(n+1))
   (2*Real.exp (-t)/(1-Real.exp (-t))):=by
   have hg:=(hasSum_geometric_of_lt_one hmo.le (by linarith : Real.exp (-t)<1)).mul_left
    (2*Real.exp (-t))
   refine hg.congr_fun fun n=>?_
   rw [pow_succ']; ring
  have hle:HurwitzZeta.evenKernel 0 t-1≤2*Real.exp (-t)/(1-Real.exp (-t)):=by
   rw [←hiz.tsum_eq,←hbe.tsum_eq]
   refine Summable.tsum_le_tsum (fun n=>?_) hiz.summable hbe.summable
   rw [←Real.exp_nat_mul]
   refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
   have hpi:(1:ℝ)≤Real.pi:=by linarith [Real.two_le_pi]
   have hn1:(1:ℝ)≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
   have hsq:((n:ℝ)+1)≤((n:ℝ)+1)^2:=by nlinarith
   push_cast
   have ho5:((n:ℝ)+1)*t≤Real.pi*((n:ℝ)+1)^2*t:=by
    have hbQ:((n:ℝ)+1)≤Real.pi*((n:ℝ)+1)^2:=by nlinarith
    nlinarith
   linarith
  refine hle.trans ?_
  rw [div_le_iff₀ (by linarith : 0<1-Real.exp (-t))]
  nlinarith
private lemma Qbr (σ:ℝ):
 ∫ x in Set.Ioi (1:ℝ),Real.exp (-x)*x^(σ-1)≤
  Real.exp ((|σ| +2)*Real.log (|σ| +2)):=by
 by_cases hσ:σ≤1
 ·have hck:∀ x∈Set.Ioi (1:ℝ),Real.exp (-x)*x^(σ-1)≤Real.exp (-x):=by
   intro x hx
   have hx1:(1:ℝ)≤x:=hx.out.le
   exact mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith))
  have hb6:IntegrableOn (fun x:ℝ=>Real.exp (-x)) (Set.Ioi 1):=by
   simpa using integrableOn_exp_mul_Ioi (a:=-1) (by norm_num) 1
  have ha7:IntegrableOn (fun x:ℝ=>Real.exp (-x)*x^(σ-1)) (Set.Ioi 1):=by
   refine hb6.mono' ?_ ?_
   ·exact ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
     ((continuousOn_id.rpow_const (fun x hx=>Or.inl (by
      have h1x:(1:ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable
      measurableSet_Ioi))
   ·filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hx.out]) _))]
    exact hck x hx
  calc ∫ x in Set.Ioi (1:ℝ),Real.exp (-x)*x^(σ-1)
   ≤∫ x in Set.Ioi (1:ℝ),Real.exp (-x):=
        setIntegral_mono_on ha7 hb6 measurableSet_Ioi hck
   _=Real.exp (-1):=by
        have:=integral_exp_mul_Ioi (a:=-1) (by norm_num) (1 : ℝ)
        simpa using this
   _≤1:=by
        rw [Real.exp_le_one_iff]; norm_num
   _≤Real.exp ((|σ| +2)*Real.log (|σ| +2)):=by
        rw [Real.one_le_exp_iff]
        exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [abs_nonneg σ]))
 ·push Not at hσ
  set m:ℕ:=⌈σ⌉₊
  have hrD:(σ:ℝ)≤(m:ℝ):=Nat.le_ceil σ
  have haL:0< m:=Nat.ceil_pos.mpr (by linarith)
  have hfA:(m:ℝ)≤ |σ| +2:=by
   have h1:(m:ℝ)<σ+1:=Nat.ceil_lt_add_one (by linarith)
   linarith [le_abs_self σ]
  have hjD:∀ x∈Set.Ioi (1:ℝ),
   Real.exp (-x)*x^(σ-1)≤Real.exp (-x)*x^((m:ℝ)-1):=by
   intro x hx
   gcongr
   exact hx.out.le
  have hhJ:IntegrableOn (fun x:ℝ=>Real.exp (-x)*x^((m:ℝ)-1)) (Set.Ioi 0):=
   Real.GammaIntegral_convergent (Nat.cast_pos.mpr haL)
  have he3:IntegrableOn (fun x:ℝ=>Real.exp (-x)*x^((m:ℝ)-1)) (Set.Ioi 1):=
   hhJ.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have ha7:IntegrableOn (fun x:ℝ=>Real.exp (-x)*x^(σ-1)) (Set.Ioi 1):=by
   refine he3.mono' ?_ ?_
   ·exact ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
     ((continuousOn_id.rpow_const (fun x hx=>Or.inl (by
      have h1x:(1:ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable
      measurableSet_Ioi))
   ·filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hx.out]) _))]
    exact hjD x hx
  have hgS:∫ x in Set.Ioi (0:ℝ),Real.exp (-x)*x^((m:ℝ)-1)=
   ((m-1).factorial:ℝ):=by
   have hm1:(m:ℝ)=((m-1:ℕ):ℝ)+1:=by
    rw [Nat.cast_sub haL]; simp
   have h:=Real.Gamma_eq_integral (Nat.cast_pos.mpr haL)
   rw [←h,hm1,Real.Gamma_nat_eq_factorial]
  have hjL:((m-1).factorial:ℝ)≤(|σ| +2)^m:=by
   have h1:(m-1).factorial≤ m^m:=by
    calc (m-1).factorial≤ m.factorial:=Nat.factorial_le (Nat.sub_le m 1)
     _≤ m^m:=Nat.factorial_le_pow m
   calc ((m-1).factorial:ℝ)≤((m^m:ℕ):ℝ):=by exact_mod_cast h1
    _=(m:ℝ)^m:=by push_cast; rfl
    _≤(|σ| +2)^m:=pow_le_pow_left₀ (Nat.cast_nonneg m) hfA m
  calc ∫ x in Set.Ioi (1:ℝ),Real.exp (-x)*x^(σ-1)
   ≤∫ x in Set.Ioi (1:ℝ),Real.exp (-x)*x^((m:ℝ)-1):=
        setIntegral_mono_on ha7 he3 measurableSet_Ioi hjD
   _≤∫ x in Set.Ioi (0:ℝ),Real.exp (-x)*x^((m:ℝ)-1):=by
        refine setIntegral_mono_set hhJ ?_ (Set.Ioi_subset_Ioi zero_le_one).eventuallyLE
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.out.le _)
   _=((m-1).factorial:ℝ):=hgS
   _≤(|σ| +2)^m:=hjL
   _=Real.exp ((m:ℝ)*Real.log (|σ| +2)):=by
        rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by linarith [abs_nonneg σ])]
        ring_nf
   _≤Real.exp ((|σ| +2)*Real.log (|σ| +2)):=by
        gcongr
        exact Real.log_nonneg (by linarith [abs_nonneg σ])
private lemma Qbh (s:ℂ):
 ‖completedRiemannZeta₀ s‖≤4*Real.exp ((‖s‖+3)*Real.log (‖s‖+3)):=by
 let P:=HurwitzZeta.hurwitzEvenFEPair 0
 have hmA:completedRiemannZeta₀ s=mellin P.f_modif (s/2)/2:=rfl
 rw [hmA,norm_div,Complex.norm_ofNat]
 have hb3:MellinConvergent P.f_modif (s/2):=
  (P.isStrongFEPair_toStrongFEPair.hasMellin (s/2)).1
 have hY:mellin P.f_modif (s/2)=
  (∫ x in Set.Ioo (0:ℝ) 1,(x:ℂ)^(s/2-1)*P.f_modif x)+
  (∫ x in Set.Ioi (1:ℝ),(x:ℂ)^(s/2-1)*P.f_modif x):=by
  have hbi:Set.Ioi (0:ℝ)=Set.Ioo 0 1∪{1}∪Set.Ioi 1:=by
   ext x; simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioo,Set.mem_singleton_iff]
   constructor
   ·intro hx; rcases lt_trichotomy x 1 with h | rfl | h<;>tauto
   ·rintro ((⟨h,_⟩ | rfl) | h)<;>linarith
  have hint:IntegrableOn (fun x:ℝ=>(x:ℂ)^(s/2-1)*P.f_modif x) (Set.Ioi 0):=by
   simpa only [MellinConvergent,smul_eq_mul] using hb3
  have hlR:Disjoint (Set.Ioo (0:ℝ) 1) {1}:=by
   rw [Set.disjoint_singleton_right]; simp
  have hli:Disjoint (Set.Ioo (0:ℝ) 1∪{1}) (Set.Ioi 1):=by
   rw [Set.disjoint_union_left]
   exact ⟨Set.disjoint_left.mpr fun x hx1 hx2=>not_lt_of_ge hx1.2.le hx2,
    Set.disjoint_singleton_left.mpr (by simp)⟩
  have hbz:Set.Ioo (0:ℝ) 1⊆Set.Ioi 0:=fun x hx=>hx.1
  have hb4:({1}:Set ℝ)⊆Set.Ioi 0:=Set.singleton_subset_iff.mpr (Set.mem_Ioi.mpr zero_lt_one)
  have hoL:Set.Ioi (1:ℝ)⊆Set.Ioi 0:=Set.Ioi_subset_Ioi zero_le_one
  rw [mellin]
  simp_rw [smul_eq_mul]
  rw [hbi,setIntegral_union hli measurableSet_Ioi
   (hint.mono_set (Set.union_subset hbz hb4)) (hint.mono_set hoL),
   setIntegral_union hlR (measurableSet_singleton 1)
    (hint.mono_set hbz) (hint.mono_set hb4),
   setIntegral_measure_zero _ (measure_singleton (1:ℝ)),add_zero]
 have hdu:∫ x in Set.Ioo (0:ℝ) 1,(x:ℂ)^(s/2-1)*P.f_modif x=
  ∫ y in Set.Ioi (1:ℝ),(y:ℂ)^((1-s)/2-1)*P.f_modif y:=by
  have haz:MeasurableSet (Set.Ioi (1:ℝ)):=measurableSet_Ioi
  have hJ:∀ y∈Set.Ioi (1:ℝ),HasDerivWithinAt (fun y:ℝ=>y⁻¹) (-(y^2)⁻¹) (Set.Ioi 1) y:=
   fun y hy=>(hasDerivAt_inv (by linarith [hy.out]:y≠0)).hasDerivWithinAt
  have heG:Set.InjOn (fun y:ℝ=>y⁻¹) (Set.Ioi (1:ℝ)):=fun x _ y _ h=>inv_injective h
  have hqv:(fun y:ℝ=>y⁻¹) '' Set.Ioi (1:ℝ)=Set.Ioo (0:ℝ) 1:=by
   ext x; simp only [Set.mem_image,Set.mem_Ioi,Set.mem_Ioo]
   constructor
   ·rintro ⟨y,hy,rfl⟩; exact ⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ hy⟩
   ·rintro ⟨hx0,hx1⟩; exact ⟨x⁻¹,one_lt_inv₀ hx0 |>.mpr hx1,inv_inv x⟩
  rw [←hqv,integral_image_eq_integral_abs_deriv_smul haz hJ heG]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy=>?_
  have hy0:0<y:=by linarith [hy.out]
  have hks:P.g_modif y=P.f_modif y:=by
   simp only [WeakFEPair.g_modif,WeakFEPair.f_modif,P,HurwitzZeta.hurwitzEvenFEPair,
    HurwitzZeta.evenKernel_eq_cosKernel_of_zero,inv_one,if_true]
  have hfe:P.f_modif (y⁻¹)=((y^(1/2:ℝ):ℝ):ℂ)*P.f_modif y:=by
   have h:=P.hf_modif_FE y hy0
   rw [one_div,hks] at h
   simpa [P,HurwitzZeta.hurwitzEvenFEPair] using h
  rw [hfe,abs_neg,abs_of_pos (inv_pos.mpr (sq_pos_of_pos hy0)),Complex.real_smul]
  have hgE:((y:ℂ)⁻¹)^(s/2-1)=(y:ℂ)^(-(s/2-1)):=by
   have hyc:(y:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hy0.ne'
   rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hyc),Complex.cpow_def_of_ne_zero hyc]
   congr 1
   rw [←Complex.ofReal_inv,←Complex.ofReal_log (inv_pos.mpr hy0).le,
    ←Complex.ofReal_log hy0.le,Real.log_inv,Complex.ofReal_neg]
   ring
  have haj:(((y^2)⁻¹:ℝ):ℂ)*((y⁻¹:ℝ):ℂ)^(s/2-1)*((y^(1/2:ℝ):ℝ):ℂ)=
   (y:ℂ)^((1-s)/2-1):=by
   rw [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_inv,
    Complex.ofReal_cpow hy0.le,
    show ((y:ℂ)^2)⁻¹=(y:ℂ)^(-2:ℂ) by
     rw [Complex.cpow_neg,Complex.cpow_two],
    hgE,
    ←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy0.ne'),
    ←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy0.ne')]
   congr 1
   push_cast
   ring
  calc (((y^2)⁻¹:ℝ):ℂ)*(((y⁻¹:ℝ):ℂ)^(s/2-1)*(((y^(1/2:ℝ):ℝ):ℂ)*P.f_modif y))
   =((((y^2)⁻¹:ℝ):ℂ)*((y⁻¹:ℝ):ℂ)^(s/2-1)*((y^(1/2:ℝ):ℝ):ℂ))*P.f_modif y:=by ring
   _=(y:ℂ)^((1-s)/2-1)*P.f_modif y:=by rw [haj]
 have hc7:∀ w:ℂ,
  ‖∫ x in Set.Ioi (1:ℝ),(x:ℂ)^(w-1)*P.f_modif x‖≤
   4*Real.exp ((|w.re| +2)*Real.log (|w.re| +2)):=by
  intro w
  have hiH:∀ x∈Set.Ioi (1:ℝ),
   ‖(x:ℂ)^(w-1)*P.f_modif x‖≤4*(Real.exp (-x)*x^(w.re-1)):=by
   intro x hx
   have hx1:1<x:=hx.out
   have hx0:0<x:=by linarith
   have hf:P.f_modif x=((HurwitzZeta.evenKernel 0 x-1:ℝ):ℂ):=by
    simp [WeakFEPair.f_modif,P,HurwitzZeta.hurwitzEvenFEPair,Set.mem_Ioi.mpr hx1,
     Set.notMem_Ioo_of_ge hx1.le]
   rw [hf,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0,Complex.norm_real,
    Real.norm_eq_abs,Complex.sub_re,Complex.one_re]
   have hk:=Qbg hx1.le
   rw [abs_of_nonneg hk.1]
   calc x^(w.re-1)*(HurwitzZeta.evenKernel 0 x-1)
    ≤x^(w.re-1)*(4*Real.exp (-x)):=
         mul_le_mul_of_nonneg_left hk.2 (Real.rpow_nonneg hx0.le _)
    _=4*(Real.exp (-x)*x^(w.re-1)):=by ring
  have hcI:IntegrableOn (fun x:ℝ=>4*(Real.exp (-x)*x^(w.re-1))) (Set.Ioi 1):=by
   refine Integrable.const_mul ?_ 4
   by_cases hw:w.re≤1
   ·have hb6:IntegrableOn (fun x:ℝ=>Real.exp (-x)) (Set.Ioi 1):=by
     simpa using integrableOn_exp_mul_Ioi (a:=-1) (by norm_num) 1
    refine hb6.mono' ?_ ?_
    ·exact ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      ((continuousOn_id.rpow_const (fun x hx=>Or.inl (by
       have h1x:(1:ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable
       measurableSet_Ioi))
    ·filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
     rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hx.out]) _))]
     exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos hx.out.le (by linarith))
   ·push Not at hw
    have hD:0<w.re:=by linarith
    exact (Real.GammaIntegral_convergent hD).mono_set (Set.Ioi_subset_Ioi zero_le_one)
  calc ‖∫ x in Set.Ioi (1:ℝ),(x:ℂ)^(w-1)*P.f_modif x‖
   ≤∫ x in Set.Ioi (1:ℝ),‖(x:ℂ)^(w-1)*P.f_modif x‖:=
        norm_integral_le_integral_norm _
   _≤∫ x in Set.Ioi (1:ℝ),4*(Real.exp (-x)*x^(w.re-1)):=by
        refine setIntegral_mono_on ?_ hcI measurableSet_Ioi hiH
        have hnt:MellinConvergent P.f_modif w:=
         (P.isStrongFEPair_toStrongFEPair.hasMellin w).1
        have hoU:IntegrableOn (fun x:ℝ=>(x:ℂ)^(w-1)*P.f_modif x) (Set.Ioi 1):=
         (by simpa only [MellinConvergent,smul_eq_mul] using hnt:
          IntegrableOn (fun x:ℝ=>(x:ℂ)^(w-1)*P.f_modif x) (Set.Ioi (0:ℝ))).mono_set
          (Set.Ioi_subset_Ioi zero_le_one)
        exact hoU.norm
   _=4*∫ x in Set.Ioi (1:ℝ),Real.exp (-x)*x^(w.re-1):=
        integral_const_mul _ _
   _≤4*Real.exp ((|w.re| +2)*Real.log (|w.re| +2)):=
        mul_le_mul_of_nonneg_left (Qbr w.re) (by norm_num)
 have h1:=hc7 (s/2)
 have h2:=hc7 ((1-s)/2)
 have hdm: |(s/2).re| +2≤‖s‖+3:=by
  have: |(s/2).re| ≤‖s/2‖:=Complex.abs_re_le_norm (s/2)
  rw [norm_div,Complex.norm_ofNat] at this
  linarith [norm_nonneg s]
 have hfK: |((1-s)/2).re| +2≤‖s‖+3:=by
  have: |((1-s)/2).re| ≤‖(1-s)/2‖:=Complex.abs_re_le_norm _
  rw [norm_div,Complex.norm_ofNat] at this
  have haO:‖(1:ℂ)-s‖≤1+‖s‖:=by simpa using norm_sub_le (1:ℂ) s
  linarith [norm_nonneg s]
 have hrA:Real.exp ((|(s/2).re| +2)*Real.log (|(s/2).re| +2))≤
  Real.exp ((‖s‖+3)*Real.log (‖s‖+3)):=by
  gcongr
  exact Real.log_nonneg (by linarith [abs_nonneg (s/2).re])
 have hrK:Real.exp ((|((1-s)/2).re| +2)*Real.log (|((1-s)/2).re| +2))≤
  Real.exp ((‖s‖+3)*Real.log (‖s‖+3)):=by
  gcongr
  exact Real.log_nonneg (by linarith [abs_nonneg ((1-s)/2).re])
 rw [hY,hdu]
 have haO:=norm_add_le
  (∫ y in Set.Ioi (1:ℝ),(y:ℂ)^((1-s)/2-1)*P.f_modif y)
  (∫ x in Set.Ioi (1:ℝ),(x:ℂ)^(s/2-1)*P.f_modif x)
 linarith
private lemma Qcy (s:ℂ):
 ‖xi s‖≤Real.exp (3*(‖s‖+4)*Real.log (‖s‖+4)):=by
 have h1:‖xi s‖≤‖s‖*(‖s‖+1)*‖completedRiemannZeta₀ s‖+1:=by
  calc ‖xi s‖=‖s*(s-1)*completedRiemannZeta₀ s+1‖:=rfl
   _≤‖s*(s-1)*completedRiemannZeta₀ s‖+‖(1:ℂ)‖:=norm_add_le _ _
   _=‖s‖*‖s-1‖*‖completedRiemannZeta₀ s‖+1:=by simp
   _≤‖s‖*(‖s‖+1)*‖completedRiemannZeta₀ s‖+1:=by
        gcongr
        simpa using norm_sub_le s (1:ℂ)
 have h2:=Qbh s
 set u:=‖s‖+4
 have hu:4≤u:=by linarith [norm_nonneg s]
 have hbo:1≤Real.log u:=by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have:=Real.exp_one_lt_d9; linarith
 have hrH:4*(‖s‖*(‖s‖+1))+1≤u^2*4:=by
  have:0≤‖s‖:=norm_nonneg s
  nlinarith
 have hsi:4*u^2≤Real.exp (2*u*Real.log u):=by
  have h4:(4:ℝ)≤u:=hu
  have hn6:4*u^2≤u^3:=by nlinarith
  have hfx:u^3=Real.exp (3*Real.log u):=by
   rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by linarith)]; norm_cast; ring_nf
  refine hn6.trans ?_
  rw [hfx]
  gcongr
  nlinarith
 have hoD:(‖s‖+3)*Real.log (‖s‖+3)≤u*Real.log u:=by
  have:‖s‖+3≤u:=by linarith
  gcongr
  exact Real.log_nonneg (by linarith [norm_nonneg s])
 have hq2:1≤Real.exp (u*Real.log u):=by
  rw [Real.one_le_exp_iff]; exact mul_nonneg (by linarith) (by linarith)
 calc ‖xi s‖≤‖s‖*(‖s‖+1)*(4*Real.exp ((‖s‖+3)*Real.log (‖s‖+3)))+1:=by
       have hD:0≤‖s‖*(‖s‖+1):=by positivity
       nlinarith [mul_le_mul_of_nonneg_left h2 hD]
  _≤‖s‖*(‖s‖+1)*(4*Real.exp (u*Real.log u))+Real.exp (u*Real.log u):=by
       have hD:0≤‖s‖*(‖s‖+1):=by positivity
       have hqP:Real.exp ((‖s‖+3)*Real.log (‖s‖+3))≤Real.exp (u*Real.log u):=
        Real.exp_le_exp.mpr hoD
       nlinarith
  _=(4*(‖s‖*(‖s‖+1))+1)*Real.exp (u*Real.log u):=by ring
  _≤(4*u^2)*Real.exp (u*Real.log u):=by
       gcongr; linarith
  _≤Real.exp (2*u*Real.log u)*Real.exp (u*Real.log u):=by gcongr
  _=Real.exp (3*u*Real.log u):=by rw [←Real.exp_add]; ring_nf
private noncomputable def Qa (ρ:ℂ):ℕ:=
 (analyticOrderAt xi ρ).toNat
private lemma QU (z:ℂ):analyticOrderAt xi z≠⊤:=by
 intro h
 have heq:Set.EqOn xi 0 Set.univ:=by
  refine (Qan Set.univ).eqOn_of_preconnected_of_eventuallyEq
   analyticOnNhd_const isPreconnected_univ (Set.mem_univ z) ?_
  exact analyticOrderAt_eq_top.mp h
 have h0:xi 0=0:=heq (Set.mem_univ 0)
 rw [Qaz] at h0
 exact one_ne_zero h0
private lemma Qi (ρ:ℂ):0<Qa ρ↔xi ρ=0:=by
 have han:AnalyticAt ℂ xi ρ:=Qan Set.univ ρ (Set.mem_univ ρ)
 have hne:analyticOrderAt xi ρ≠⊤:=QU ρ
 constructor
 ·intro hD
  by_contra hnz
  have h0:analyticOrderAt xi ρ=0:=han.analyticOrderAt_eq_zero.mpr hnz
  rw [Qa,h0] at hD
  simp at hD
 ·intro hz
  by_contra h0
  have h0':(analyticOrderAt xi ρ).toNat=0:=Nat.eq_zero_of_not_pos h0
  have hbF:analyticOrderAt xi ρ=0:=by
   rw [←ENat.natCast_toNat hne,h0']; rfl
  exact (han.analyticOrderAt_eq_zero.mp hbF) hz
private lemma Qa1 (U:Set ℂ) {z:ℂ} (hz:z∈U):
 MeromorphicOn.divisor xi U z=(Qa z:ℤ):=by
 rw [MeromorphicOn.divisor_apply (Qan U).meromorphicOn hz,
  (Qan U z hz).meromorphicOrderAt_eq]
 have hne:analyticOrderAt xi z≠⊤:=QU z
 rw [Qa,←ENat.natCast_toNat hne]
 rfl
private lemma Qb (c:ℂ) (R:ℝ):
 {ρ∈Metric.closedBall c R | 0<Qa ρ}.Finite:=by
 have hbU:=(MeromorphicOn.divisor xi (Metric.closedBall c R)).finiteSupport (isCompact_closedBall c R)
 refine hbU.subset fun ρ hρ=>?_
 simp only [Function.mem_support,Qa1 (Metric.closedBall c R) hρ.1,ne_eq,
  Nat.cast_eq_zero]
 exact hρ.2.ne'
private lemma Qbf {R:ℝ} (hR:1≤R):
 ∑ ρ∈(Qb 0 R).toFinset,(Qa ρ:ℝ)≤
  (3/Real.log 2)*(2*R+4)*Real.log (2*R+4):=by
 set M:ℝ:=Real.exp (3*(2*R+4)*Real.log (2*R+4))
 have hoW:1≤M:=by
  rw [Real.one_le_exp_iff]
  exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
 have hj:=(Qan (Metric.closedBall 0 |2*R|)).sum_divisor_le
  (c:=0) (r:=R) (R:=2*R) (M:=M)
  (by rw [abs_of_pos (by linarith)]; linarith)
  (by rw [abs_of_pos (by linarith),abs_of_pos (by linarith)]; linarith)
  hoW
  (by rw [Qaz]; exact one_ne_zero)
  (fun z hz=>by
   have hzn:‖z‖=2*R:=by
    simpa [Metric.mem_sphere,dist_zero_right,abs_of_pos (by linarith : 0<2*R)] using hz
   exact (Qcy z).trans (by rw [hzn]))
 have hj5:((∑ᶠ u,MeromorphicOn.divisor xi (Metric.closedBall 0 |R|) u:ℤ):ℝ)=
  ∑ ρ∈(Qb 0 R).toFinset,(Qa ρ:ℝ):=by
  rw [abs_of_pos (by linarith : 0<R)]
  have hof:Function.support (MeromorphicOn.divisor xi (Metric.closedBall 0 R))⊆
   (Qb 0 R).toFinset:=by
   intro u hu
   rw [Finset.mem_coe,Set.Finite.mem_toFinset]
   have haw:u∈Metric.closedBall 0 R:=
    (MeromorphicOn.divisor xi (Metric.closedBall 0 R)).supportWithinDomain hu
   refine ⟨haw,?_⟩
   simp only [Function.mem_support,Qa1 _ haw,ne_eq,Nat.cast_eq_zero] at hu
   exact Nat.pos_of_ne_zero hu
  rw [finsum_eq_sum_of_support_subset _ hof,Int.cast_sum]
  refine Finset.sum_congr rfl fun ρ hρ=>?_
  rw [Set.Finite.mem_toFinset] at hρ
  rw [Qa1 _ hρ.1,Int.cast_natCast]
 rw [hj5,Qaz,norm_one,div_one,Real.log_exp,
  show 2*R/R=2 by field_simp] at hj
 refine hj.trans (le_of_eq ?_)
 ring
private lemma Qt:
 Summable (fun ρ:ℂ=>(Qa ρ:ℝ)/‖ρ‖^2):=by
 have hlD:∀ k:ℕ,
  ∑ ρ∈(Qb 0 ((2:ℝ)^(k+1))).toFinset.filter
   (fun ρ=>(2:ℝ)^k<‖ρ‖),
   (Qa ρ:ℝ)/‖ρ‖^2≤
   (3/Real.log 2)*(2*(2:ℝ)^(k+1)+4)*Real.log (2*(2:ℝ)^(k+1)+4)/
    ((2:ℝ)^k)^2:=by
  intro k
  calc ∑ ρ∈(Qb 0 ((2:ℝ)^(k+1))).toFinset.filter
        (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/‖ρ‖^2
   ≤∑ ρ∈(Qb 0 ((2:ℝ)^(k+1))).toFinset.filter
        (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/((2:ℝ)^k)^2:=by
        refine Finset.sum_le_sum fun ρ hρ=>?_
        have hgt:(2:ℝ)^k<‖ρ‖:=(Finset.mem_filter.mp hρ).2
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
         (sq_le_sq' (by linarith [pow_pos (by norm_num : (0 : ℝ)<2) k]) hgt.le)
   _=(∑ ρ∈(Qb 0 ((2:ℝ)^(k+1))).toFinset.filter
        (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ))/((2:ℝ)^k)^2:=by
        rw [Finset.sum_div]
   _≤(∑ ρ∈(Qb 0 ((2:ℝ)^(k+1))).toFinset,
        (Qa ρ:ℝ))/((2:ℝ)^k)^2:=by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg
         (Finset.filter_subset (fun ρ:ℂ=>(2:ℝ)^k<‖ρ‖) _)
         fun _ _ _=>Nat.cast_nonneg (α:=ℝ) _
   _≤_:=by
        gcongr
        exact Qbf (one_le_pow₀ (n:=k+1) (by norm_num : (1 : ℝ)≤2))
 have heQ:Summable (fun k:ℕ=>
  (3/Real.log 2)*(2*(2:ℝ)^(k+1)+4)*Real.log (2*(2:ℝ)^(k+1)+4)/
   ((2:ℝ)^k)^2):=by
  have hbe:Summable (fun k:ℕ=>((3/Real.log 2)*32)*((3/4:ℝ)^k)):=
   (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun k=>by
   have:(1:ℝ)≤2*(2:ℝ)^(k+1)+4:=by
    have:=one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n:=k+1); linarith
   have hag:0≤Real.log (2*(2:ℝ)^(k+1)+4):=Real.log_nonneg this
   have haC:0<Real.log 2:=Real.log_pos (by norm_num)
   positivity) (fun k=>?_) hbe
  have h2k:(1:ℝ)≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
  have haG:2*(2:ℝ)^(k+1)+4≤8*(2:ℝ)^k:=by
   rw [pow_succ]; linarith
  have hat:Real.log (2*(2:ℝ)^(k+1)+4)≤4*((3/2:ℝ)^k):=by
   have h1:Real.log (2*(2:ℝ)^(k+1)+4)≤Real.log (8*(2:ℝ)^k):=
    Real.log_le_log (by positivity) haG
   have h2:Real.log (8*(2:ℝ)^k)=(k+3:ℝ)*Real.log 2:=by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
     show (8:ℝ)=(2:ℝ)^(3:ℕ) by norm_num,Real.log_pow]
    push_cast; ring
   have hqB:Real.log 2≤1:=by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have:=Real.exp_one_gt_d9; linarith
   have hd0:∀ m:ℕ,(m+3:ℝ)≤4*(3/2:ℝ)^m:=by
    intro m
    induction m with
    | zero=>norm_num
    | succ m ih=>
     rw [pow_succ]
     push_cast
     have haj:(1:ℝ)≤(3/2:ℝ)^m:=one_le_pow₀ (by norm_num)
     nlinarith
   calc Real.log (2*(2:ℝ)^(k+1)+4)
    ≤(k+3:ℝ)*Real.log 2:=h2▸h1
    _≤(k+3:ℝ)*1:=by gcongr
    _=(k+3:ℝ):=mul_one _
    _≤4*(3/2:ℝ)^k:=hd0 k
  have haC:0<Real.log 2:=Real.log_pos (by norm_num)
  have hkn:0≤Real.log (2*(2:ℝ)^(k+1)+4):=
   Real.log_nonneg (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n:=k+1)])
  calc (3/Real.log 2)*(2*(2:ℝ)^(k+1)+4)*Real.log (2*(2:ℝ)^(k+1)+4)/
        ((2:ℝ)^k)^2
   ≤(3/Real.log 2)*(8*(2:ℝ)^k)*(4*(3/2:ℝ)^k)/((2:ℝ)^k)^2:=by
        gcongr
   _=((3/Real.log 2)*32)*((3/4:ℝ)^k):=by
        have hbO:((3/2:ℝ)^k)/((2:ℝ)^k)=(3/4:ℝ)^k:=by
         rw [←div_pow]; norm_num
        have hoJ:(2:ℝ)^k≠0:=by positivity
        rw [←hbO]
        field_simp [hoJ]
        ring
 refine summable_of_sum_le (fun ρ=>div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (c:=
  (∑ ρ∈(Qb 0 1).toFinset,(Qa ρ:ℝ)/‖ρ‖^2)+
  ∑' k:ℕ,(3/Real.log 2)*(2*(2:ℝ)^(k+1)+4)*
   Real.log (2*(2:ℝ)^(k+1)+4)/((2:ℝ)^k)^2) fun F=>?_
 let F0:=F.filter (fun ρ=>‖ρ‖≤1)
 let F1:=F.filter (fun ρ=>1<‖ρ‖)
 have hin:∑ ρ∈F,(Qa ρ:ℝ)/‖ρ‖^2=
  (∑ ρ∈F0,(Qa ρ:ℝ)/‖ρ‖^2)+∑ ρ∈F1,(Qa ρ:ℝ)/‖ρ‖^2:=by
  rw [←Finset.sum_filter_add_sum_filter_not F (fun ρ=>‖ρ‖≤1)]
  congr 2; ext ρ; simp [F1]
 rw [hin]
 refine add_le_add ?_ ?_
 ·calc ∑ ρ∈F0,(Qa ρ:ℝ)/‖ρ‖^2
   =∑ ρ∈F0.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)/‖ρ‖^2:=by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun ρ _ hnot=>?_
        have hm:Qa ρ=0:=by
         by_contra h; exact hnot (Finset.mem_filter.mpr ⟨‹_›,Nat.pos_of_ne_zero h⟩)
        simp [hm]
   _≤∑ ρ∈(Qb 0 1).toFinset,(Qa ρ:ℝ)/‖ρ‖^2:=by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ=>?_)
         (fun _ _ _=>div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        rw [Set.Finite.mem_toFinset]
        rcases Finset.mem_filter.mp hρ with ⟨hF0,hD⟩
        have haw:=(Finset.mem_filter.mp hF0).2
        exact ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using haw,hD⟩
 ·obtain ⟨N,hN⟩:∃ N:ℕ,∀ ρ∈F1,‖ρ‖≤(2:ℝ)^N:=by
   by_cases hne:F1.Nonempty
   ·let M:=F1.sup' hne (fun ρ=>‖ρ‖)
    obtain ⟨N,hNM⟩:=exists_nat_gt M
    refine ⟨N,fun ρ hρ=>(Finset.le_sup' (f:=fun ρ=>‖ρ‖) hρ).trans ?_⟩
    exact hNM.le.trans (by
     have:=Nat.lt_two_pow_self (n:=N)
     exact_mod_cast this.le)
   ·rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0,by simp [hne]⟩
  have heS:∀ (s:Finset ℕ) (t:ℕ→Finset ℂ) (f:ℂ→ℝ),
   (∀ x,0≤f x)→∑ x∈s.biUnion t,f x≤∑ k∈s,∑ x∈t k,f x:=by
   intro s t f hf
   classical
   induction s using Finset.induction_on with
   | empty=>simp
   | insert a s ha ih=>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    have hbi:∑ x∈t a∪s.biUnion t,f x≤(∑ x∈t a,f x)+∑ x∈s.biUnion t,f x:=by
     rw [←Finset.sum_union_inter]
     linarith [Finset.sum_nonneg (s:=t a∩s.biUnion t) fun x _=>hf x]
    exact hbi.trans (add_le_add_right ih _)
  have heR:∀ (M:ℕ) (r:ℝ),1<r→ r≤(2:ℝ)^M→
   ∃ k<M,(2:ℝ)^k<r∧r≤(2:ℝ)^(k+1):=by
   intro M
   induction M with
   | zero=>intro r h1 h2; rw [pow_zero] at h2; linarith
   | succ m ih=>
    intro r h1 h2
    by_cases hm:(2:ℝ)^m<r
    ·exact ⟨m,Nat.lt_succ_self m,hm,h2⟩
    ·push Not at hm
     obtain ⟨k,hkm,hk1,hk2⟩:=ih r h1 hm
     exact ⟨k,hkm.trans (Nat.lt_succ_self m),hk1,hk2⟩
  have hl9:∑ ρ∈F1,(Qa ρ:ℝ)/‖ρ‖^2≤
   ∑ k∈Finset.range N,
    ∑ ρ∈(Qb 0 ((2:ℝ)^(k+1))).toFinset.filter
     (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/‖ρ‖^2:=by
   calc ∑ ρ∈F1,(Qa ρ:ℝ)/‖ρ‖^2
    =∑ ρ∈F1.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)/‖ρ‖^2:=by
         symm
         refine Finset.sum_subset (Finset.filter_subset _ _) fun ρ _ hnot=>?_
         have:Qa ρ=0:=by
          by_contra h; exact hnot (Finset.mem_filter.mpr ⟨‹_›,Nat.pos_of_ne_zero h⟩)
         simp [this]
    _≤∑ ρ∈(Finset.range N).biUnion (fun k=>
         (Qb 0 ((2:ℝ)^(k+1))).toFinset.filter
          (fun ρ=>(2:ℝ)^k<‖ρ‖)),(Qa ρ:ℝ)/‖ρ‖^2:=by
         refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ=>?_)
          fun _ _ _=>div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
         rcases Finset.mem_filter.mp hρ with ⟨hF1ρ,hD⟩
         have hpH:1<‖ρ‖:=(Finset.mem_filter.mp hF1ρ).2
         have hqE:‖ρ‖≤(2:ℝ)^N:=hN ρ hF1ρ
         obtain ⟨k,hkN,hk1,hk2⟩:=heR N ‖ρ‖ hpH hqE
         rw [Finset.mem_biUnion]
         refine ⟨k,Finset.mem_range.mpr hkN,Finset.mem_filter.mpr ⟨?_,hk1⟩⟩
         rw [Set.Finite.mem_toFinset]
         exact ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hk2,hD⟩
    _≤∑ k∈Finset.range N,
         ∑ ρ∈(Qb 0 ((2:ℝ)^(k+1))).toFinset.filter
          (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/‖ρ‖^2:=
         heS _ _ _ fun _=>div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  refine hl9.trans ((Finset.sum_le_sum fun k _=>hlD k).trans ?_)
  exact heQ.sum_le_tsum (Finset.range N) fun k _=>by
   have:(1:ℝ)≤2*(2:ℝ)^(k+1)+4:=by
    have:=one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n:=k+1); linarith
   have hag:0≤Real.log (2*(2:ℝ)^(k+1)+4):=Real.log_nonneg this
   have haC:0<Real.log 2:=Real.log_pos (by norm_num)
   positivity
private noncomputable def Qal (k:ℕ) (z:ℂ):ℂ:=
 ∫ x:ℝ in (k:ℝ)..((k:ℝ)+1),((x-k:ℝ):ℂ)/(x:ℂ)^(z+1)
private lemma Qcr {k:ℕ} (hk:1≤k) {z:ℂ} (hz0:z≠0) (hz1:z≠1):
 Qal k z=
  (((k:ℂ)+1)^(1-z)-(k:ℂ)^(1-z))/(1-z)-
  (k:ℂ)*((((k:ℂ)+1)^(-z)-(k:ℂ)^(-z))/(-z)):=by
 have hcw:(0:ℝ)<(k:ℝ):=Nat.cast_pos.mpr hk
 have hv:∀ x∈Set.uIcc (k:ℝ) ((k:ℝ)+1),0<x:=by
  intro x hx
  rw [Set.uIcc_of_le (by linarith : (k : ℝ)≤k+1)] at hx
  exact hcw.trans_le hx.1
 have hdY:(0:ℝ)∉Set.uIcc (k:ℝ) ((k:ℝ)+1):=fun h=>(hv 0 h).ne rfl
 have haB:Qal k z=
  ∫ x:ℝ in (k:ℝ)..((k:ℝ)+1),
   ((x:ℂ)^(-z)-(k:ℂ)*(x:ℂ)^(-(z+1))):=by
  refine intervalIntegral.integral_congr fun x hx=>?_
  have hx0:0<x:=hv x hx
  have hxc:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hx0.ne'
  have hjz:(x:ℂ)^(z+1)=(x:ℂ)^z*(x:ℂ):=by
   rw [Complex.cpow_add _ _ hxc,Complex.cpow_one]
  rw [Complex.ofReal_sub,Complex.ofReal_natCast,sub_div,hjz,Complex.cpow_neg,
   Complex.cpow_neg,hjz]
  field_simp [hxc,Complex.cpow_ne_zero_iff.mpr (Or.inl hxc)]
 rw [haB,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul]
 ·have h1:=integral_cpow (a:=(k:ℝ)) (b:=(k:ℝ)+1) (r:=-z)
   (Or.inr ⟨by intro h; apply hz1; linear_combination -h,hdY⟩)
  have h2:=integral_cpow (a:=(k:ℝ)) (b:=(k:ℝ)+1) (r:=-(z+1))
   (Or.inr ⟨by intro h; apply hz0; linear_combination -h,hdY⟩)
  rw [h1,h2]
  push_cast
  have he1:-z+1=1-z:=by ring
  have he2:-(z+1)+1=-z:=by ring
  rw [he1,he2]
 ·exact intervalIntegral.intervalIntegrable_cpow (Or.inr hdY)
 ·exact (intervalIntegral.intervalIntegrable_cpow (Or.inr hdY)).const_mul _
private lemma QaS {k:ℕ} (hk:1≤k) {z:ℂ} (hz:0<z.re):
 ‖Qal k z‖≤((k:ℝ))^(-(z.re+1)):=by
 have hcw:(0:ℝ)<(k:ℝ):=Nat.cast_pos.mpr hk
 rw [Qal]
 have hle:∀ x∈Set.Ioc (k:ℝ) ((k:ℝ)+1),
  ‖((x-k:ℝ):ℂ)/(x:ℂ)^(z+1)‖≤((k:ℝ))^(-(z.re+1)):=by
  intro x hx
  have hfB:0<x:=hcw.trans hx.1
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1.le),
   Complex.norm_cpow_eq_rpow_re_of_pos hfB,Complex.add_re,Complex.one_re,
   Real.rpow_neg hcw.le,←one_div]
  calc (x-k)/x^(z.re+1)≤1/x^(z.re+1):=by
        gcongr; linarith [hx.2]
   _≤1/(k:ℝ)^(z.re+1):=by
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hcw _)
         (Real.rpow_le_rpow hcw.le hx.1.le (by linarith))
 calc ‖∫ x:ℝ in (k:ℝ)..((k:ℝ)+1),((x-k:ℝ):ℂ)/(x:ℂ)^(z+1)‖
  ≤((k:ℝ))^(-(z.re+1))* |((k:ℝ)+1)-(k:ℝ)| :=
       intervalIntegral.norm_integral_le_of_norm_le_const fun x hx=>by
        rw [Set.uIoc_of_le (by linarith : (k : ℝ)≤k+1)] at hx
        exact hle x hx
  _=((k:ℝ))^(-(z.re+1)):=by
       rw [show ((k:ℝ)+1)-(k:ℝ)=1 by ring,abs_one,mul_one]
private lemma Qbi {z:ℂ} (hbW:1/5<z.re) (hz1:z≠1):
 riemannZeta z=1/(z-1)+1-z*∑' n:ℕ,Qal (n+1) z:=by
 let U:Set ℂ:={w:ℂ | 1/5<w.re} \ {1}
 have hfh:IsOpen U:=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
 have hnk:IsPreconnected U:=by
  have hoo:IsPathConnected U:=by
   refine ⟨2,⟨by norm_num,by norm_num⟩,fun w hw=>?_⟩
   by_cases him:w.im=0
   ·have h1:JoinedIn U 2 (2+Complex.I):=by
     refine JoinedIn.ofLine (f:=fun t:ℝ=>(2:ℂ)+(t:ℂ)*Complex.I)
      (by fun_prop) (by simp) (by simp) ?_
     rintro _ ⟨t,_,rfl⟩
     refine ⟨by simp; norm_num,?_⟩
     intro heq
     have hre:=congrArg Complex.re heq
     simp at hre
    have h2:JoinedIn U (2+Complex.I) w:=by
     refine JoinedIn.ofLine
      (f:=fun t:ℝ=>((1-t:ℝ):ℂ)*(2+Complex.I)+(t:ℂ)*w)
      (by fun_prop) (by simp) (by simp) ?_
     rintro _ ⟨t,ht,rfl⟩
     have hre:(((1-t:ℝ):ℂ)*(2+Complex.I)+(t:ℂ)*w).re=
      (1-t)*2+t*w.re:=by simp
     have hiu:(((1-t:ℝ):ℂ)*(2+Complex.I)+(t:ℂ)*w).im=1-t:=by
      simp [him]
     have hfW:1/5<w.re:=hw.1
     have ht0:0≤t:=ht.1
     have ht1:t≤1:=ht.2
     have hfH:0≤t*(w.re-1/5):=mul_nonneg ht0 (by linarith)
     have hod:0≤(1-t)*(9/5):=mul_nonneg (by linarith) (by norm_num)
     have haP:(1-t)*2+t*w.re-1/5=(1-t)*(9/5)+t*(w.re-1/5):=by ring
     have hjJ:0<(1-t)*(9/5)+t*(w.re-1/5):=by
      rcases eq_or_lt_of_le ht0 with rfl | htp
      ·norm_num
      ·linarith [mul_pos htp (by linarith : 0<w.re-1/5)]
     refine ⟨by change 1/5<(((1-t : ℝ) : ℂ)*(2+Complex.I)+(t:ℂ)*w).re; rw [hre]; linarith,fun heq=>?_⟩
     have hi:=congrArg Complex.im heq
     rw [hiu,Complex.one_im] at hi
     have hqo:t=1:=by linarith
     subst hqo
     simp at heq
     exact hw.2 heq
    exact h1.trans h2
   ·refine JoinedIn.ofLine
     (f:=fun t:ℝ=>((1-t:ℝ):ℂ)*2+(t:ℂ)*w)
     (by fun_prop) (by simp) (by simp) ?_
    rintro _ ⟨t,ht,rfl⟩
    have hre:(((1-t:ℝ):ℂ)*2+(t:ℂ)*w).re=(1-t)*2+t*w.re:=by simp
    have hiu:(((1-t:ℝ):ℂ)*2+(t:ℂ)*w).im=t*w.im:=by simp
    have hfW:1/5<w.re:=hw.1
    have ht0:0≤t:=ht.1
    have ht1:t≤1:=ht.2
    have hfH:0≤t*(w.re-1/5):=mul_nonneg ht0 (by linarith)
    have hod:0≤(1-t)*(9/5):=mul_nonneg (by linarith) (by norm_num)
    have haP:(1-t)*2+t*w.re-1/5=(1-t)*(9/5)+t*(w.re-1/5):=by ring
    have hjJ:0<(1-t)*(9/5)+t*(w.re-1/5):=by
     rcases eq_or_lt_of_le ht0 with rfl | htp
     ·norm_num
     ·linarith [mul_pos htp (by linarith : 0<w.re-1/5)]
    refine ⟨by change 1/5<(((1-t : ℝ) : ℂ)*2+(t:ℂ)*w).re; rw [hre]; linarith,fun heq=>?_⟩
    have hi:=congrArg Complex.im heq
    rw [hiu,Complex.one_im] at hi
    have ht0:t=0:=by
     rcases mul_eq_zero.mp hi with h | h
     ·exact h
     ·exact absurd h him
    subst ht0
    simp at heq
  exact hoo.isConnected.isPreconnected
 have hhz:DifferentiableOn ℂ (fun w:ℂ=>∑' n:ℕ,Qal (n+1) w) U:=by
  refine Complex.differentiableOn_tsum_of_summable_norm
   (u:=fun n:ℕ=>((n+1:ℝ))^(-(6/5:ℝ))) ?_ ?_ hfh ?_
  ·have:=Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ)<6/5)
   rw [←summable_nat_add_iff 1] at this
   refine this.congr fun n=>?_
   rw [Real.rpow_neg (by positivity),Nat.cast_add_one]
  ·intro n w hw
   have hw0:w≠0:=by intro h; have:=hw.1; rw [h] at this; norm_num at this
   have hw1:w≠1:=hw.2
   have hev:(fun u:ℂ=>Qal (n+1) u)=ᶠ[𝓝 w]
    (fun u:ℂ=>
     ((((n+1:ℕ):ℂ)+1)^(1-u)-((n+1:ℕ):ℂ)^(1-u))/(1-u)-
     ((n+1:ℕ):ℂ)*
      (((((n+1:ℕ):ℂ)+1)^(-u)-((n+1:ℕ):ℂ)^(-u))/(-u))):=by
    filter_upwards [(isOpen_ne.inter isOpen_compl_singleton).mem_nhds ⟨hw0,hw1⟩] with u hu
    exact Qcr (by omega) hu.1 hu.2
   refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
   have hbP:0<(((n+1:ℕ):ℂ)).re:=by simp; positivity
   have hez:0<(((n+1:ℕ):ℂ)+1).re:=by simp; positivity
   have h1w:(1:ℂ)-w≠0:=sub_ne_zero.mpr hw1.symm
   have hnw:-w≠0:=neg_ne_zero.mpr hw0
   refine DifferentiableAt.sub
    (DifferentiableAt.div
     (DifferentiableAt.sub
      ((differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) (Or.inl hez))
      ((differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) (Or.inl hbP)))
     ((differentiableAt_const _).sub differentiableAt_id) h1w)
    ((differentiableAt_const _).mul
     (DifferentiableAt.div
      (DifferentiableAt.sub
       ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl hez))
       ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl hbP)))
      differentiableAt_id.neg hnw))
  ·intro n w hw
   have hfW:1/5<w.re:=hw.1
   have hle:=QaS (k:=n+1) (z:=w) (by omega) (by linarith)
   refine hle.trans ?_
   have h1:(1:ℝ)≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
   push_cast
   exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
 let g:ℂ→ℂ:=fun w=>1/(w-1)+1-w*∑' n:ℕ,Qal (n+1) w
 have hcu:AnalyticOnNhd ℂ g U:=by
  refine (DifferentiableOn.analyticOnNhd ?_ hfh)
  refine (((differentiableOn_const 1).div (differentiableOn_id.sub_const 1)
   fun w hw=>sub_ne_zero.mpr hw.2).add_const 1).sub
   (differentiableOn_id.mul hhz)
 have hgm:AnalyticOnNhd ℂ riemannZeta U:=
  analyticOn_riemannZeta.mono fun w hw=>hw.2
 have hik:∀ s:ℝ,1<s→ riemannZeta (s:ℂ)=g (s:ℂ):=by
  intro s hs
  have ha4:∀ n:ℕ,Qal (n+1) (s:ℂ)=(ZetaAsymptotics.term (n+1) s:ℂ):=by
   intro n
   rw [Qal,ZetaAsymptotics.term,←intervalIntegral.integral_ofReal]
   refine intervalIntegral.integral_congr fun x hx=>?_
   rw [Set.uIcc_of_le (by linarith : ((n+1 : ℕ) : ℝ)≤(n+1:ℕ)+1)] at hx
   have hx0:0<x:=lt_of_lt_of_le (by positivity) hx.1
   push_cast
   rw [Complex.ofReal_cpow hx0.le]
   push_cast
   rfl
  have hpc:=ZetaAsymptotics.zeta_limit_aux1 hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  simp only [g,ha4,←Complex.ofReal_tsum]
  have ha8:(∑' n:ℕ,(1:ℂ)/((n:ℂ)+1)^(s:ℂ))=
   ((∑' n:ℕ,(1:ℝ)/((n:ℝ)+1)^s:ℝ):ℂ):=by
   rw [Complex.ofReal_tsum]
   congr 1 with n
   rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_cpow (by positivity)]
   push_cast; rfl
  rw [ha8]
  have hjl:((∑' n:ℕ,(1:ℝ)/((n:ℝ)+1)^s:ℝ):ℂ)-1/((s:ℂ)-1)=
   1-(s:ℂ)*((ZetaAsymptotics.termTSum s:ℝ):ℂ):=by
   exact_mod_cast hpc
  unfold ZetaAsymptotics.termTSum at hjl
  linear_combination hjl
 have hnZ:∃ᶠ w in 𝓝[≠] (2:ℂ),riemannZeta w=g w:=by
  rw [Filter.frequently_iff]
  intro S hS
  rw [mem_nhdsWithin] at hS
  obtain ⟨V,hlT,h2V,hVS⟩:=hS
  obtain ⟨ε,hε,hfU⟩:=Metric.isOpen_iff.mp hlT 2 h2V
  refine ⟨((2+ε/2:ℝ):ℂ),hVS ⟨hfU ?_,?_⟩,hik (2+ε/2) (by linarith)⟩
  ·rw [Metric.mem_ball,Complex.dist_eq,show ((2+ε/2:ℝ):ℂ)-2=((ε/2:ℝ):ℂ) by
    push_cast; ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
   linarith
  ·intro h
   have hre:=congrArg Complex.re h
   simp at hre
   linarith
 exact hgm.eqOn_of_preconnected_of_frequently_eq hcu hnk ⟨by norm_num,by norm_num⟩ hnZ
  ⟨hbW,hz1⟩
private lemma Qbp {z:ℂ} (hbW:3/10≤z.re) (hz1:1≤‖z-1‖):
 ‖riemannZeta z‖≤2+5*‖z‖:=by
 have hhX:z≠1:=by
  intro h; rw [h,sub_self,norm_zero] at hz1; norm_num at hz1
 rw [Qbi (by linarith) hhX]
 have hnF:‖∑' n:ℕ,Qal (n+1) z‖≤5:=by
  have haF:Summable (fun n:ℕ=>((n+1:ℝ))^(-(13/10:ℝ))):=by
   have:=Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ)<13/10)
   rw [←summable_nat_add_iff 1] at this
   refine this.congr fun n=>?_
   rw [Real.rpow_neg (by positivity),Nat.cast_add_one]
  have hck:‖∑' n:ℕ,Qal (n+1) z‖≤∑' n:ℕ,((n+1:ℝ))^(-(13/10:ℝ)):=by
   refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum (fun n=>?_) ?_ haF)
   ·exact haF.of_nonneg_of_le (fun _=>norm_nonneg _) fun n=>
     (QaS (by omega) (by linarith)).trans (by
      push_cast
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
       (by linarith))
   ·exact (QaS (by omega) (by linarith)).trans (by
     push_cast
     exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      (by linarith))
   ·exact haF.of_nonneg_of_le (fun _=>norm_nonneg _) fun n=>
     (QaS (by omega) (by linarith)).trans (by
      push_cast
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
       (by linarith))
  refine hck.trans ?_
  have hY:∑' n:ℕ,((n+1:ℝ))^(-(13/10:ℝ))=
   1+∑' n:ℕ,((n+2:ℝ))^(-(13/10:ℝ)):=by
   rw [haF.tsum_eq_zero_add]
   simp only [Nat.cast_zero,zero_add,Real.one_rpow]
   congr 1; apply tsum_congr; intro n; push_cast; ring_nf
  rw [hY]
  have hbX:∑' n:ℕ,((n+2:ℝ))^(-(13/10:ℝ))≤10/3:=by
   have hay:∀ n:ℕ,((n+2:ℝ))^(-(13/10:ℝ))≤
    ∫ x in ((n:ℝ)+1)..((n:ℝ)+2),x^(-(13/10:ℝ)):=by
    intro n
    rw [intervalIntegral.integral_of_le (by linarith : (n : ℝ)+1≤(n:ℝ)+2)]
    have hc:((n+2:ℝ))^(-(13/10:ℝ))=
     ∫ _ in Set.Ioc ((n:ℝ)+1) ((n:ℝ)+2),((n+2:ℝ))^(-(13/10:ℝ)):=by
     rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith)]
     ring
    rw [hc]
    refine setIntegral_mono_on (integrableOn_const (by simp)) ?_ measurableSet_Ioc fun x hx=>?_
    ·exact (intervalIntegral.intervalIntegrable_rpow
      (Or.inr (Set.notMem_uIcc_of_lt (by positivity) (by positivity)))).1
    ·exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by norm_num)
   have hg7:∀ n:ℕ,
    ∫ x in ((n:ℝ)+1)..((n:ℝ)+2),x^(-(13/10:ℝ))=
     (10/3:ℝ)*(((n:ℝ)+1)^(-(3/10:ℝ))-((n:ℝ)+2)^(-(3/10:ℝ))):=by
    intro n
    rw [integral_rpow (Or.inr ⟨by norm_num,
     Set.notMem_uIcc_of_lt (by positivity) (by positivity)⟩)]
    ring
   have har:HasSum (fun n:ℕ=>
    (10/3:ℝ)*(((n:ℝ)+1)^(-(3/10:ℝ))-((n:ℝ)+2)^(-(3/10:ℝ))))
    (10/3):=by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    ·have haI:∀ N:ℕ,
      ∑ n∈Finset.range N,
       (10/3:ℝ)*(((n:ℝ)+1)^(-(3/10:ℝ))-((n:ℝ)+2)^(-(3/10:ℝ)))=
       (10/3:ℝ)*(1-((N:ℝ)+1)^(-(3/10:ℝ))):=by
      intro N
      induction N with
      | zero=>simp
      | succ N ih=>
       rw [Finset.sum_range_succ,ih]
       push_cast; ring
     simp_rw [haI]
     have hal:Tendsto (fun N:ℕ=>((N:ℝ)+1)^(-(3/10:ℝ))) atTop (𝓝 0):=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<3/10)).comp
       (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
     have hol:Tendsto (fun N:ℕ=>(10/3:ℝ)*(1-((N:ℝ)+1)^(-(3/10:ℝ))))
      atTop (𝓝 ((10/3:ℝ)*(1-0))):=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hal)
     simpa using hol
    ·intro n
     refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
     exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
   rw [←har.tsum_eq]
   refine Summable.tsum_le_tsum (fun n=>(hay n).trans (le_of_eq (hg7 n))) ?_
    har.summable
   have:=(summable_nat_add_iff 1).mpr haF
   refine this.congr fun n=>?_
   push_cast; ring_nf
  linarith
 have haE:‖(1:ℂ)/(z-1)‖≤1:=by
  rw [norm_div,norm_one]
  exact div_le_one_of_le₀ hz1 (norm_nonneg _)
 calc ‖1/(z-1)+1-z*∑' n:ℕ,Qal (n+1) z‖
  ≤‖1/(z-1)+1‖+‖z*∑' n:ℕ,Qal (n+1) z‖:=norm_sub_le _ _
  _≤(‖(1:ℂ)/(z-1)‖+‖(1:ℂ)‖)+‖z‖*‖∑' n:ℕ,Qal (n+1) z‖:=by
       rw [norm_mul]; gcongr; exact norm_add_le _ _
  _≤(1+1)+‖z‖*5:=by rw [norm_one]; gcongr
  _=2+5*‖z‖:=by ring
private lemma Qbb (t:ℝ):
 (1/4:ℝ)≤‖riemannZeta (2+(t:ℂ)*Complex.I)‖:=by
 have hre:1<(2+(t:ℂ)*Complex.I).re:=by simp
 rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
 have hsum:Summable (fun n:ℕ=>(1:ℂ)/((n:ℂ)+1)^(2+(t:ℂ)*Complex.I)):=by
  have:=Complex.summable_one_div_nat_cpow.mpr hre
  rw [←summable_nat_add_iff 1] at this
  simpa [Nat.cast_add_one] using this
 rw [hsum.tsum_eq_zero_add]
 simp only [Nat.cast_zero,zero_add,Complex.one_cpow,div_one]
 have hiv:‖∑' n:ℕ,(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*Complex.I)‖≤3/4:=by
  have haF:Summable (fun n:ℕ=>(1:ℝ)/(((n:ℝ)+2)^2)):=by
   have:=Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)
   rw [←summable_nat_add_iff 2] at this
   simpa [Nat.cast_add] using this
  have hck:‖∑' n:ℕ,(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*Complex.I)‖≤
   ∑' n:ℕ,(1:ℝ)/((n:ℝ)+2)^2:=by
   have hay:∀ n:ℕ,
    ‖(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*Complex.I)‖=
     (1:ℝ)/((n:ℝ)+2)^2:=by
    intro n
    have hD:(0:ℝ)<(n:ℝ)+2:=by positivity
    rw [norm_div,norm_one,show (((n+1:ℕ):ℂ)+1)=(((n:ℝ)+2:ℝ):ℂ) by
     push_cast; ring,Complex.norm_cpow_eq_rpow_re_of_pos hD]
    simp
   refine (norm_tsum_le_tsum_norm (haF.congr fun n=>(hay n).symm)).trans (le_of_eq ?_)
   congr 1 with n; exact hay n
  refine hck.trans ?_
  rw [haF.tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_add]
  have har:HasSum (fun n:ℕ=>(1:ℝ)/((n:ℝ)+2)-1/((n:ℝ)+3)) (1/2):=by
   rw [hasSum_iff_tendsto_nat_of_nonneg]
   ·have haI:∀ N:ℕ,
     ∑ n∈Finset.range N,((1:ℝ)/((n:ℝ)+2)-1/((n:ℝ)+3))=
      1/2-1/((N:ℝ)+2):=by
     intro N
     induction N with
     | zero=>norm_num
     | succ N ih=>rw [Finset.sum_range_succ,ih]; push_cast; ring
    simp_rw [haI]
    have hal:Tendsto (fun N:ℕ=>(1:ℝ)/((N:ℝ)+2)) atTop (𝓝 (0:ℝ)):=
     tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hal
   ·intro n
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hmn:∑' n:ℕ,(1:ℝ)/(((n+1:ℕ):ℝ)+2)^2≤1/2:=by
   rw [←har.tsum_eq]
   refine Summable.tsum_le_tsum (fun n=>?_) ((summable_nat_add_iff 1).mpr haF)
    har.summable
   push_cast
   have h1:(0:ℝ)<(n:ℝ)+2:=by positivity
   have h2:(0:ℝ)<(n:ℝ)+3:=by positivity
   have hac:(1:ℝ)/((n:ℝ)+2)-1/((n:ℝ)+3)=
    1/(((n:ℝ)+2)*((n:ℝ)+3)):=by field_simp; ring
   rw [hac,one_div_le_one_div (by positivity) (by positivity)]
   nlinarith
  linarith
 have ho8:=norm_sub_norm_le (1:ℂ)
  (-∑' n:ℕ,(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*Complex.I))
 simp only [sub_neg_eq_add,norm_one,norm_neg] at ho8
 linarith
private lemma QW {ρ:ℂ} (h0:0<ρ.re) (h1:ρ.re<1):
 Qa ρ=(analyticOrderAt riemannZeta ρ).toNat:=by
 have hU:{s:ℂ | 0<s.re∧s.re<1}∈𝓝 ρ:=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
   (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨h0,h1⟩
 have hev:xi=ᶠ[𝓝 ρ] (fun s=>(s*(s-1)*Complex.Gammaℝ s)*riemannZeta s):=by
  filter_upwards [hU] with s hs
  have hs0:s≠0:=by intro h; rw [h] at hs; norm_num at hs
  have hs1:s≠1:=by intro h; rw [h] at hs; norm_num at hs
  exact Qq hs0 hs1 (Complex.Gammaℝ_ne_zero_of_re_pos hs.1)
 have heM:AnalyticAt ℂ (fun s=>s*(s-1)*Complex.Gammaℝ s) ρ:=by
  refine ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul ?_)
  have hac:DifferentiableOn ℂ Complex.Gammaℝ {s:ℂ | 0<s.re}:=by
   intro s hs
   have hG:=Complex.differentiableAt_Gamma (s/2) fun m=>by
    intro h; have hre:=congrArg Complex.re h
    simp only [Complex.div_ofNat_re,Complex.neg_re,Complex.natCast_re] at hre
    have hgi:0<s.re:=hs
    linarith [Nat.cast_nonneg (α:=ℝ) m]
   have hpi:DifferentiableAt ℂ (fun z:ℂ=>(Real.pi:ℂ)^(-z/2)) s:=
    (differentiableAt_const _).cpow (differentiableAt_id.neg.div_const 2)
     (Or.inl (by simp [Real.pi_pos]))
   exact (hpi.mul (hG.comp s (differentiableAt_id.div_const 2))).differentiableWithinAt
  exact (hac.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) ρ h0
 have hi4:ρ*(ρ-1)*Complex.Gammaℝ ρ≠0:=by
  have hρ0:ρ≠0:=by intro h; rw [h] at h0; norm_num at h0
  have hρ1:ρ≠1:=by intro h; rw [h] at h1; norm_num at h1
  exact mul_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1))
   (Complex.Gammaℝ_ne_zero_of_re_pos h0)
 have hgm:AnalyticAt ℂ riemannZeta ρ:=
  analyticOn_riemannZeta ρ (by intro h; rw [h] at h1; norm_num at h1)
 have hX:analyticOrderAt (fun s=>(s*(s-1)*Complex.Gammaℝ s)*riemannZeta s) ρ=
  analyticOrderAt (fun s=>s*(s-1)*Complex.Gammaℝ s) ρ+analyticOrderAt riemannZeta ρ:=
  analyticOrderAt_mul heM hgm
 rw [Qa,analyticOrderAt_congr hev,hX,
  heM.analyticOrderAt_eq_zero.mpr hi4,zero_add]
private lemma Qb2 (hRH:RiemannHypothesis) {T:ℝ} (hT:5≤ |T|):
 ∑ ρ∈(Qb (2+(T:ℂ)*Complex.I) (8/5)).toFinset,
  (Qa ρ:ℝ)≤20*Real.log (20*(|T| +5)):=by
 let c:ℂ:=2+(T:ℂ)*Complex.I
 set M:ℝ:=2+5*(|T| +4)
 have hM:1≤M:=by linarith [abs_nonneg T]
 have hg8:Metric.closedBall c |(17/10:ℝ)| ⊆({1}ᶜ:Set ℂ):=by
  intro z hz
  rw [abs_of_pos (by norm_num : (0 : ℝ)<17/10),Metric.mem_closedBall,Complex.dist_eq] at hz
  intro h1
  rw [Set.mem_singleton_iff] at h1
  subst h1
  have him: |(1-c).im| ≤‖1-c‖:=Complex.abs_im_le_norm _
  have hqj:(1-c).im=-T:=by simp [c]
  rw [hqj,abs_neg] at him
  linarith
 have han:AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c |(17/10:ℝ)|):=
  analyticOn_riemannZeta.mono hg8
 have hjr:riemannZeta c≠0:=
  riemannZeta_ne_zero_of_one_le_re (by simp [c])
 have haq:∀ z∈Metric.sphere c |(17/10:ℝ)|,‖riemannZeta z‖≤M:=by
  intro z hz
  rw [abs_of_pos (by norm_num : (0 : ℝ)<17/10),Metric.mem_sphere,Complex.dist_eq] at hz
  have hbW:3/10≤z.re:=by
   have h1: |(z-c).re| ≤‖z-c‖:=Complex.abs_re_le_norm _
   have h2:(z-c).re=z.re-2:=by simp [c]
   rw [h2,hz] at h1
   linarith [(abs_le.mp h1).1]
  have hz1:1≤‖z-1‖:=by
   have h1: |(z-c).im| ≤‖z-c‖:=Complex.abs_im_le_norm _
   have h2:(z-c).im=z.im-T:=by simp [c]
   rw [h2,hz] at h1
   have h3: |(z-1).im| ≤‖z-1‖:=Complex.abs_im_le_norm _
   have h4:(z-1).im=z.im:=by simp
   rw [h4] at h3
   have haO: |T| - |z.im| ≤ |z.im-T| :=by
    have:=abs_sub_abs_le_abs_sub T z.im
    rwa [abs_sub_comm] at this
   linarith
  have hzn:‖z‖≤ |T| +4:=by
   have haO:‖z‖≤‖z-c‖+‖c‖:=norm_le_norm_sub_add z c
   have hcn:‖c‖≤2+ |T| :=by
    calc ‖(2:ℂ)+(T:ℂ)*Complex.I‖≤‖(2:ℂ)‖+‖(T:ℂ)*Complex.I‖:=norm_add_le _ _
     _=2+ |T| :=by simp
   linarith
  exact (Qbp hbW hz1).trans (by dsimp [M]; linarith)
 have hj:=han.sum_divisor_le (c:=c) (r:=8/5) (R:=17/10) (M:=M)
  (by norm_num) (by norm_num) hM hjr haq
 have hfu:∑ ρ∈(Qb c (8/5)).toFinset,(Qa ρ:ℝ)≤
  ((∑ᶠ u,MeromorphicOn.divisor riemannZeta (Metric.closedBall c |(8/5:ℝ)|) u:ℤ):ℝ):=by
  rw [abs_of_pos (by norm_num : (0 : ℝ)<8/5)]
  have hbU:=(MeromorphicOn.divisor riemannZeta (Metric.closedBall c (8/5))).finiteSupport
   (isCompact_closedBall c (8/5))
  rw [finsum_eq_sum_of_support_subset _ (fun u hu=>Finset.mem_coe.mpr (hbU.mem_toFinset.mpr hu)),
   Int.cast_sum]
  have hQ:(Qb c (8/5)).toFinset⊆hbU.toFinset:=by
   intro ρ hρ
   rw [Set.Finite.mem_toFinset] at hρ ⊢
   have hre:ρ.re=1/2:=Qk hRH ((Qi ρ).mp hρ.2)
   have hbF:Qa ρ=(analyticOrderAt riemannZeta ρ).toNat:=
    QW (by linarith) (by linarith)
   have hbg:AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c (8/5)):=
    han.mono (Metric.closedBall_subset_closedBall (by
     rw [abs_of_pos (by norm_num : (0 : ℝ)<17/10)]; norm_num))
   have hbM:analyticOrderAt riemannZeta ρ≠⊤:=by
    intro hd7
    have heq:Set.EqOn riemannZeta 0 ({1}ᶜ:Set ℂ):=
     analyticOn_riemannZeta.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (by intro h; rw [h] at hre; norm_num at hre)
      (analyticOrderAt_eq_top.mp hd7)
    have h2:riemannZeta 2=0:=heq (by norm_num)
    exact riemannZeta_ne_zero_of_one_le_re (by norm_num : (1 : ℝ)≤(2 : ℂ).re) h2
   simp only [Function.mem_support,MeromorphicOn.divisor_apply hbg.meromorphicOn hρ.1,
    (hbg ρ hρ.1).meromorphicOrderAt_eq,ne_eq]
   rw [←ENat.natCast_toNat hbM]
   change (((analyticOrderAt riemannZeta ρ).toNat:ℤ)≠0)
   rw [←hbF]
   exact_mod_cast hρ.2.ne'
  have hjK:∀ u∈hbU.toFinset,0≤(MeromorphicOn.divisor riemannZeta (Metric.closedBall c (8/5)) u:ℝ):=by
   intro u _
   have hbg:AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c (8/5)):=
    han.mono (Metric.closedBall_subset_closedBall (by
     rw [abs_of_pos (by norm_num : (0 : ℝ)<17/10)]; norm_num))
   by_cases haw:u∈Metric.closedBall c (8/5)
   ·rw [MeromorphicOn.divisor_apply hbg.meromorphicOn haw,
     (hbg u haw).meromorphicOrderAt_eq]
    cases hbF:analyticOrderAt riemannZeta u with
    | top=>simp
    | coe n=>simp
   ·simp [haw]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hQ fun u hu _=>hjK u hu)
  refine Finset.sum_congr rfl fun ρ hρ=>?_
  rw [Set.Finite.mem_toFinset] at hρ
  have hre:ρ.re=1/2:=Qk hRH ((Qi ρ).mp hρ.2)
  have hbF:Qa ρ=(analyticOrderAt riemannZeta ρ).toNat:=
   QW (by linarith) (by linarith)
  have hbg:AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c (8/5)):=
   han.mono (Metric.closedBall_subset_closedBall (by
    rw [abs_of_pos (by norm_num : (0 : ℝ)<17/10)]; norm_num))
  have hbM:analyticOrderAt riemannZeta ρ≠⊤:=by
   intro hd7
   have heq:Set.EqOn riemannZeta 0 ({1}ᶜ:Set ℂ):=
    analyticOn_riemannZeta.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
     (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
     (by intro h; rw [h] at hre; norm_num at hre)
     (analyticOrderAt_eq_top.mp hd7)
   exact riemannZeta_ne_zero_of_one_le_re (by norm_num : (1 : ℝ)≤(2 : ℂ).re) (heq (by norm_num))
  rw [MeromorphicOn.divisor_apply hbg.meromorphicOn hρ.1,
   (hbg ρ hρ.1).meromorphicOrderAt_eq,←ENat.natCast_toNat hbM,←hbF]
  rfl
 refine hfu.trans (hj.trans ?_)
 have hiW:(1/20:ℝ)≤Real.log ((17/10:ℝ)/(8/5)):=by
  rw [show (17/10:ℝ)/(8/5)=17/16 by norm_num]
  have h:=Real.one_sub_inv_le_log_of_pos (x:=(17/16:ℝ)) (by norm_num)
  linarith
 have hkr:M/‖riemannZeta c‖≤20*(|T| +5):=by
  have hrZ:(1/4:ℝ)≤‖riemannZeta c‖:=Qbb T
  have hlO:0<‖riemannZeta c‖:=by linarith
  rw [div_le_iff₀ hlO]
  dsimp [M]
  nlinarith [abs_nonneg T]
 have hiF:Real.log (M/‖riemannZeta c‖)≤Real.log (20*(|T| +5)):=
  Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hjr)) hkr
 have hcO:0≤Real.log (20*(|T| +5)):=Real.log_nonneg (by linarith [abs_nonneg T])
 calc Real.log (M/‖riemannZeta c‖)/Real.log ((17/10:ℝ)/(8/5))
  ≤Real.log (20*(|T| +5))/(1/20):=
       div_le_div₀ hcO hiF (by norm_num) hiW
  _=20*Real.log (20*(|T| +5)):=by ring
private lemma Qa2 {ρ:ℂ} (hρ:ρ≠0):
 analyticOrderAt (fun z:ℂ=>1-z/ρ) ρ=1:=by
 have han:AnalyticAt ℂ (fun z:ℂ=>1-z/ρ) ρ:=
  ((differentiable_const 1).sub (differentiable_id.div_const ρ)).differentiableOn.analyticOnNhd
   isOpen_univ ρ (Set.mem_univ ρ)
 rw [show (1:ℕ∞)=((1:ℕ):ℕ∞) from rfl,han.analyticOrderAt_eq_natCast]
 refine ⟨fun _=>-ρ⁻¹,analyticAt_const,neg_ne_zero.mpr (inv_ne_zero hρ),
  Eventually.of_forall fun z=>?_⟩
 simp only [pow_one,smul_eq_mul]
 field_simp [hρ]
 ring
private lemma Qbc {ρ w:ℂ} (hρ:ρ≠0) (hw:w≠ρ):
 analyticOrderAt (fun z:ℂ=>1-z/ρ) w=0:=by
 have han:AnalyticAt ℂ (fun z:ℂ=>1-z/ρ) w:=
  ((differentiable_const 1).sub (differentiable_id.div_const ρ)).differentiableOn.analyticOnNhd
   isOpen_univ w (Set.mem_univ w)
 refine han.analyticOrderAt_eq_zero.mpr fun h=>hw ?_
 have:w/ρ=1:=(sub_eq_zero.mp h).symm
 rw [←div_mul_cancel₀ w hρ,this,one_mul]
private lemma QbN {f:ℂ→ℂ} (hf:Differentiable ℂ f) {ρ:ℂ} (hρ:ρ≠0)
 (m:ℕ) (hm:(m:ℕ∞)≤analyticOrderAt f ρ):
 ∃ g:ℂ→ℂ,Differentiable ℂ g∧
  (∀ z:ℂ,f z=(1-z/ρ)^m*g z)∧
  analyticOrderAt g ρ+(m:ℕ∞)=analyticOrderAt f ρ∧
  (∀ w:ℂ,w≠ρ→analyticOrderAt g w=analyticOrderAt f w):=by
 induction m generalizing f with
 | zero=>
  exact ⟨f,hf,fun z=>by simp,by simp,fun _ _=>rfl⟩
 | succ m ih=>
  have hf0:f ρ=0:=by
   have han:AnalyticAt ℂ f ρ:=(hf.differentiableOn.analyticOnNhd isOpen_univ) ρ (Set.mem_univ ρ)
   by_contra hne
   have h0:analyticOrderAt f ρ=0:=han.analyticOrderAt_eq_zero.mpr hne
   rw [h0] at hm
   exact absurd hm (by simp)
  let f₁:ℂ→ℂ:=fun z=>(-ρ)*dslope f ρ z
  have hf₁_diff:Differentiable ℂ f₁:=by
   have hd:DifferentiableOn ℂ (dslope f ρ) Set.univ:=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
   exact (differentiable_const (-ρ)).mul (differentiableOn_univ.mp hd)
  have hfR:∀ z:ℂ,f z=(1-z/ρ)*f₁ z:=by
   intro z
   have hQ:=sub_smul_dslope f ρ z
   rw [smul_eq_mul,hf0,sub_zero] at hQ
   have hbD:(1-z/ρ)*(-ρ)=z-ρ:=by field_simp [hρ]; ring
   dsimp only [f₁]
   rw [←mul_assoc,hbD,hQ]
  have hft:∀ w:ℂ,AnalyticAt ℂ (fun z:ℂ=>1-z/ρ) w:=fun w=>
   ((differentiable_const 1).sub (differentiable_id.div_const ρ)).differentiableOn.analyticOnNhd
    isOpen_univ w (Set.mem_univ w)
  have han_f₁:∀ w:ℂ,AnalyticAt ℂ f₁ w:=
   fun w=>(hf₁_diff.differentiableOn.analyticOnNhd isOpen_univ) w (Set.mem_univ w)
  have hord_ρ:analyticOrderAt f₁ ρ+1=analyticOrderAt f ρ:=by
   have ha3:f=fun z:ℂ=>(1-z/ρ)*f₁ z:=funext hfR
   have hX:analyticOrderAt (fun z:ℂ=>(1-z/ρ)*f₁ z) ρ=
    analyticOrderAt (fun z:ℂ=>1-z/ρ) ρ+analyticOrderAt f₁ ρ:=
    analyticOrderAt_mul (hft ρ) (han_f₁ ρ)
   rw [ha3,hX,Qa2 hρ,add_comm]
  have hkI:∀ w:ℂ,w≠ρ→analyticOrderAt f₁ w=analyticOrderAt f w:=by
   intro w hw
   have ha3:f=fun z:ℂ=>(1-z/ρ)*f₁ z:=funext hfR
   have hX:analyticOrderAt (fun z:ℂ=>(1-z/ρ)*f₁ z) w=
    analyticOrderAt (fun z:ℂ=>1-z/ρ) w+analyticOrderAt f₁ w:=
    analyticOrderAt_mul (hft w) (han_f₁ w)
   rw [ha3,hX,Qbc hρ hw,zero_add]
  have hm1:(m:ℕ∞)≤analyticOrderAt f₁ ρ:=by
   rw [←hord_ρ,Nat.cast_succ] at hm
   exact (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞)≠⊤)).mp hm
  obtain ⟨g,has,hbl,hg_ord_ρ,hbB⟩:=ih hf₁_diff hm1
  refine ⟨g,has,fun z=>?_,?_,fun w hw=>?_⟩
  ·rw [hfR z,hbl z,pow_succ']; ring
  ·rw [Nat.cast_succ,←add_assoc,hg_ord_ρ,hord_ρ]
  ·rw [hbB w hw,hkI w hw]
private lemma Qbn (R:ℝ):
 ∃ g:ℂ→ℂ,Differentiable ℂ g∧
  (∀ z:ℂ,xi z=
   (∏ ρ∈(Qb 0 R).toFinset,
    (1-z/ρ)^Qa ρ)*g z)∧
  (∀ z∈Metric.closedBall 0 R,g z≠0)∧
  g 0=1:=by
 let S:=(Qb 0 R).toFinset
 have hoA:∀ T:Finset ℂ,T⊆S→
  ∃ g:ℂ→ℂ,Differentiable ℂ g∧
   (∀ z:ℂ,xi z=(∏ ρ∈T,(1-z/ρ)^Qa ρ)*g z)∧
   (∀ ρ∈T,analyticOrderAt g ρ=0)∧
   (∀ w∉T,analyticOrderAt g w=analyticOrderAt xi w):=by
  intro T
  classical
  induction T using Finset.induction_on with
  | empty=>
   intro _
   exact ⟨xi,Qay,fun _=>by simp,by simp,fun _ _=>rfl⟩
  | insert a s ha ih=>
   intro hQ
   obtain ⟨g₀,hg₀_diff,hg₀_eq,hg₀_in,hg₀_out⟩:=
    ih ((Finset.subset_insert a s).trans hQ)
   have haS:a∈S:=hQ (Finset.mem_insert_self a s)
   have hmk:0<Qa a:=(Set.Finite.mem_toFinset _ |>.mp haS).2
   have hlZ:a≠0:=by
    intro h0
    have hz:xi 0=0:=h0▸(Qi a).mp hmk
    rw [Qaz] at hz
    exact one_ne_zero hz
   have hht:analyticOrderAt g₀ a=(Qa a:ℕ∞):=by
    rw [hg₀_out a ha,Qa,ENat.natCast_toNat (QU a)]
   obtain ⟨g,has,hbl,heL,hbB⟩:=
    QbN hg₀_diff hlZ (Qa a) (le_of_eq hht.symm)
   refine ⟨g,has,fun z=>?_,fun ρ hρ=>?_,fun w hw=>?_⟩
   ·rw [Finset.prod_insert ha,hg₀_eq z,hbl z]; ring
   ·rcases Finset.mem_insert.mp hρ with rfl | hρs
    ·rw [hht] at heL
     exact WithTop.add_right_cancel (by simp : (Qa ρ : ℕ∞)≠⊤) (heL.trans (zero_add _).symm)
    ·rw [hbB ρ (fun h=>ha (h▸hρs)),hg₀_in ρ hρs]
   ·have hwa:w≠a:=fun h=>hw (h▸Finset.mem_insert_self a s)
    have hws:w∉s:=fun h=>hw (Finset.mem_insert_of_mem h)
    rw [hbB w hwa,hg₀_out w hws]
 obtain ⟨g,has,hbl,hn7,hny⟩:=hoA S Subset.rfl
 refine ⟨g,has,hbl,fun z hz=>?_,?_⟩
 ·have han:AnalyticAt ℂ g z:=(has.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)
  by_cases hzS:z∈S
  ·exact han.analyticOrderAt_eq_zero.mp (hn7 z hzS)
  ·have hmz:Qa z=0:=by
    by_contra hm
    exact hzS ((Set.Finite.mem_toFinset _).mpr ⟨hz,Nat.pos_of_ne_zero hm⟩)
   have hbF:analyticOrderAt g z=0:=by
    rw [hny z hzS,←ENat.natCast_toNat (QU z)]
    change ((Qa z:ℕ∞)=0)
    simp [hmz]
   exact han.analyticOrderAt_eq_zero.mp hbF
 ·have h0:=hbl 0
  simp only [Qaz,zero_div,sub_zero,one_pow,Finset.prod_const_one,one_mul] at h0
  exact h0.symm
private lemma Qbo {S:Finset ℂ} {z:ℂ}
 (hρ0:∀ ρ∈S,ρ≠0) (hz:∀ ρ∈S,z≠ρ):
 logDeriv (fun w:ℂ=>∏ ρ∈S,(1-w/ρ)^Qa ρ) z=
  ∑ ρ∈S,(Qa ρ:ℂ)/(z-ρ):=by
 classical
 induction S using Finset.induction_on with
 | empty=>
  simp [logDeriv_apply]
 | insert a s ha ih=>
  have ha0:a≠0:=hρ0 a (Finset.mem_insert_self a s)
  have hza:z≠a:=hz a (Finset.mem_insert_self a s)
  have hh1:DifferentiableAt ℂ (fun w:ℂ=>(1-w/a)^Qa a) z:=by fun_prop
  have hij:DifferentiableAt ℂ (fun w:ℂ=>∏ ρ∈s,(1-w/ρ)^Qa ρ) z:=by
   fun_prop
  have hmH:(1-z/a)^Qa a≠0:=by
   refine pow_ne_zero _ fun h=>hza ?_
   have:z/a=1:=(sub_eq_zero.mp h).symm
   rw [←div_mul_cancel₀ z ha0,this,one_mul]
  have hkZ:∏ ρ∈s,(1-z/ρ)^Qa ρ≠0:=by
   refine Finset.prod_ne_zero_iff.mpr fun ρ hρ=>pow_ne_zero _ fun h=>?_
   have hρne:=hρ0 ρ (Finset.mem_insert_of_mem hρ)
   have hzρ:=hz ρ (Finset.mem_insert_of_mem hρ)
   have:z/ρ=1:=(sub_eq_zero.mp h).symm
   exact hzρ (by rw [←div_mul_cancel₀ z hρne,this,one_mul])
  have hcM:(fun w:ℂ=>∏ ρ∈insert a s,(1-w/ρ)^Qa ρ)=
   fun w:ℂ=>(1-w/a)^Qa a*∏ ρ∈s,(1-w/ρ)^Qa ρ:=by
   ext w; exact Finset.prod_insert ha
  have hkY:logDeriv (fun w:ℂ=>(1-w/a)^Qa a) z=(Qa a:ℂ)/(z-a):=by
   have hd:HasDerivAt (fun w:ℂ=>(1-w/a)^Qa a)
    ((Qa a:ℂ)*(1-z/a)^(Qa a-1)*(-a⁻¹)) z:=by
    have haP:HasDerivAt (fun w:ℂ=>1-w/a) (-a⁻¹) z:=by
     simpa [div_eq_mul_inv] using (hasDerivAt_const z (1:ℂ)).fun_sub
      ((hasDerivAt_id z).div_const a)
    exact haP.pow (Qa a)
   rw [logDeriv_apply,hd.deriv]
   cases hm:Qa a with
   | zero=>simp
   | succ m=>
    have hpO:1-z/a≠0:=fun h=>hza (by
     have:z/a=1:=(sub_eq_zero.mp h).symm
     rw [←div_mul_cancel₀ z ha0,this,one_mul])
    rw [Nat.succ_sub_one,pow_succ]
    field_simp [ha0,hpO,sub_ne_zero.mpr hza]
    ring
  have hld:=logDeriv_mul z hmH hkZ hh1 hij
  rw [hcM,hld,hkY,
   ih (fun ρ hρ=>hρ0 ρ (Finset.mem_insert_of_mem hρ))
    (fun ρ hρ=>hz ρ (Finset.mem_insert_of_mem hρ)),Finset.sum_insert ha]
private lemma Qa7 {R:ℝ} (hR:4≤R) {z:ℂ}
 (hzR:‖z‖≤R/4) (hqt:xi z≠0):
 ‖deriv xi z/xi z-deriv xi 0-
  ∑ ρ∈(Qb 0 R).toFinset,
   (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)‖≤
  192*(2*R+4)*Real.log (2*R+4)/R^2*‖z‖:=by
 let S:=(Qb 0 R).toFinset
 obtain ⟨g,has,hbl,hgb,hg0⟩:=Qbn R
 set M₀:ℝ:=3*(2*R+4)*Real.log (2*R+4)
 have hM₀_pos:0<M₀:=by
  have hag:0<Real.log (2*R+4):=Real.log_pos (by linarith)
  positivity
 have hc8:∀ w∈Metric.sphere (0:ℂ) (2*R),‖g w‖≤Real.exp M₀:=by
  intro w hw
  rw [Metric.mem_sphere,dist_zero_right] at hw
  have hh9:(1:ℝ)≤‖∏ ρ∈S,(1-w/ρ)^Qa ρ‖:=by
   rw [norm_prod]
   refine Finset.one_le_prod fun ρ hρ=>?_
   rw [norm_pow]
   refine one_le_pow₀ ?_
   have hρ_mem:=(Set.Finite.mem_toFinset _).mp hρ
   have hρ_le:‖ρ‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hρ_mem.1
   have hρ_pos:0<‖ρ‖:=by
    refine norm_pos_iff.mpr fun h0=>?_
    have:=h0▸(Qi ρ).mp hρ_mem.2
    rw [Qaz] at this; exact one_ne_zero this
   have hfu:(2:ℝ)≤‖w/ρ‖:=by
    rw [norm_div,hw,le_div_iff₀ hρ_pos]
    linarith
   have haO:=norm_sub_norm_le (w/ρ) 1
   rw [norm_sub_rev,norm_one] at haO
   linarith
  have heq:=congrArg norm (hbl w)
  rw [norm_mul] at heq
  have hlm:‖xi w‖≤Real.exp M₀:=by
   have:=Qcy w
   rwa [hw] at this
  calc ‖g w‖≤‖∏ ρ∈S,(1-w/ρ)^Qa ρ‖*‖g w‖:=
        le_mul_of_one_le_left (norm_nonneg _) hh9
   _=‖xi w‖:=heq.symm
   _≤Real.exp M₀:=hlm
 have heW:∀ w∈Metric.closedBall (0:ℂ) (2*R),‖g w‖≤Real.exp M₀:=by
  have hmm:frontier (Metric.ball (0:ℂ) (2*R))⊆Metric.sphere (0:ℂ) (2*R):=
   Metric.frontier_ball_subset_sphere
  have hcl:closure (Metric.ball (0:ℂ) (2*R))=Metric.closedBall (0:ℂ) (2*R):=
   closure_ball 0 (by linarith)
  intro w hw
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
   has.diffContOnCl (fun u hu=>hc8 u (hmm hu)) (hcl▸hw)
 have hhN:DifferentiableOn ℂ (fun w=>deriv g w/g w) (Metric.ball 0 R):=by
  refine (has.deriv.differentiableOn).div has.differentiableOn fun w hw=>?_
  exact hgb w (Metric.ball_subset_closedBall hw)
 obtain ⟨h,hh0,hcL⟩:=hhN.isExactOn_ball.with_val_at 0 0
 have hdt:DifferentiableOn ℂ h (Metric.ball 0 R):=
  fun w hw=>(hcL w hw).differentiableAt.differentiableWithinAt
 have hkk:∀ w∈Metric.ball (0:ℂ) R,Complex.exp (h w)=g w:=by
  have hcg:∀ w∈Metric.ball (0:ℂ) R,
   HasDerivAt (fun u=>g u*Complex.exp (-h u)) 0 w:=by
   intro w hw
   have hd1:HasDerivAt g (deriv g w) w:=(has w).hasDerivAt
   have hd2:HasDerivAt (fun u=>Complex.exp (-h u))
    (Complex.exp (-h w)*-(deriv g w/g w)) w:=
    ((hcL w hw).neg).cexp
   have hX:=hd1.fun_mul hd2
   have hgw:g w≠0:=hgb w (Metric.ball_subset_closedBall hw)
   have hbb:deriv g w*Complex.exp (-h w)+g w*(Complex.exp (-h w)*-(deriv g w/g w))=0:=by
    field_simp [hgw]; ring
   rwa [hbb] at hX
  have hlk:∀ w∈Metric.ball (0:ℂ) R,
   g w*Complex.exp (-h w)=g 0*Complex.exp (-h 0):=fun w hw=>
   (convex_ball (0:ℂ) R).is_const_of_fderivWithin_eq_zero
    (fun u hu=>(hcg u hu).differentiableAt.differentiableWithinAt)
    (fun u hu=>by
     rw [fderivWithin_of_isOpen Metric.isOpen_ball hu,(hcg u hu).hasFDerivAt.fderiv]
     simp)
    hw (Metric.mem_ball_self (by linarith))
  intro w hw
  have h1:=hlk w hw
  rw [hg0,hh0,neg_zero,Complex.exp_zero,mul_one] at h1
  calc Complex.exp (h w)=(g w*Complex.exp (-h w))*Complex.exp (h w):=by rw [h1,one_mul]
   _=g w*(Complex.exp (-h w)*Complex.exp (h w)):=by ring
   _=g w*Complex.exp (-h w+h w):=by rw [←Complex.exp_add]
   _=g w:=by simp
 have hiQ:Set.MapsTo h (Metric.ball 0 R) {w:ℂ | w.re≤M₀}:=by
  intro w hw
  change (h w).re≤M₀
  have hbT:‖Complex.exp (h w)‖=Real.exp (h w).re:=Complex.norm_exp (h w)
  rw [hkk w hw] at hbT
  have hpo:‖g w‖≤Real.exp M₀:=heW w (by
   rw [Metric.mem_closedBall,dist_zero_right]
   have:‖w‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using hw
   linarith)
  exact Real.exp_le_exp.mp (hbT▸hpo)
 have hdQ:∀ w∈Metric.closedBall (0:ℂ) (R/2),‖h w‖≤2*M₀:=by
  intro w hw
  have hwn:‖w‖≤R/2:=by simpa [Metric.mem_closedBall,dist_zero_right] using hw
  have hdr:w∈Metric.ball (0:ℂ) R:=by
   rw [Metric.mem_ball,dist_zero_right]; linarith
  have hbc:=Complex.borelCaratheodory_zero hM₀_pos hdt hiQ (by linarith) hdr hh0
  refine hbc.trans ?_
  rw [div_le_iff₀ (by linarith : 0<R-‖w‖)]
  nlinarith
 have hdT:∀ c∈Metric.closedBall (0:ℂ) (R/4),
  ‖deriv (deriv h) c‖≤64*M₀/R^2:=by
  intro c hc
  have hcn:‖c‖≤R/4:=by simpa [Metric.mem_closedBall,dist_zero_right] using hc
  have hdO:Metric.closedBall c (R/4)⊆Metric.closedBall 0 (R/2):=by
   intro w hw
   rw [Metric.mem_closedBall,Complex.dist_eq] at hw
   rw [Metric.mem_closedBall,dist_zero_right]
   have haO:‖w‖≤‖w-c‖+‖c‖:=norm_le_norm_sub_add w c
   linarith
  have hg6:Metric.closedBall c (R/4)⊆Metric.ball 0 R:=fun w hw=>by
   have h1:‖w‖≤R/2:=by simpa [Metric.mem_closedBall,dist_zero_right] using hdO hw
   rw [Metric.mem_ball,dist_zero_right]; linarith
  have he5:=(hdt.mono hg6).circleIntegral_one_div_sub_center_pow_smul
   (by linarith : 0<R/4) 2
  have hor:iteratedDeriv 2 h c=deriv (deriv h) c:=by
   simp [iteratedDeriv_succ]
  rw [hor] at he5
  have hcq:‖∮ w in C(c,R/4),(1/(w-c)^3)•h w‖≤
   (2*Real.pi*(R/4))*(2*M₀/(R/4)^3):=by
   refine circleIntegral.norm_integral_le_of_norm_le_const (by linarith) fun w hw=>?_
   have hwc:‖w-c‖=R/4:=by
    simpa [Metric.mem_sphere,Complex.dist_eq,abs_of_pos (by linarith : 0<R/4)] using hw
   have hjG:w∈Metric.closedBall 0 (R/2):=
    hdO (Metric.sphere_subset_closedBall (by
     simpa [abs_of_pos (by linarith : 0<R/4)] using hw))
   rw [smul_eq_mul,norm_mul,norm_div,norm_one,norm_pow,hwc,one_div_mul_eq_div]
   exact div_le_div_of_nonneg_right (hdQ w hjG) (by positivity)
  have hhh:‖(2*Real.pi*Complex.I/((2:ℕ).factorial:ℂ))•deriv (deriv h) c‖=
   Real.pi*‖deriv (deriv h) c‖:=by
   rw [smul_eq_mul,norm_mul,norm_div]
   simp [Nat.factorial,abs_of_pos Real.pi_pos]
  rw [he5] at hcq
  rw [hhh] at hcq
  have hR4:(0:ℝ)<R/4:=by linarith
  have hpi:0<Real.pi:=Real.pi_pos
  have h1:Real.pi*‖deriv (deriv h) c‖≤Real.pi*(64*M₀/R^2):=by
   refine hcq.trans (le_of_eq ?_)
   field_simp [hR4.ne',(by linarith : R≠0)]
   ring
  exact le_of_mul_le_mul_left h1 hpi
 have hgf:‖deriv h z-deriv h 0‖≤(64*M₀/R^2)*‖z‖:=by
  have hiX:∀ w∈Metric.closedBall (0:ℂ) (R/4),DifferentiableAt ℂ (deriv h) w:=by
   intro w hw
   have hdr:w∈Metric.ball (0:ℂ) R:=by
    rw [Metric.mem_closedBall,dist_zero_right] at hw
    rw [Metric.mem_ball,dist_zero_right]; linarith
   exact (hdt.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hdr)
  have h:=(convex_closedBall (0:ℂ) (R/4)).norm_image_sub_le_of_norm_deriv_le hiX
   hdT (Metric.mem_closedBall_self (by linarith))
   (by simpa [Metric.mem_closedBall,dist_zero_right] using hzR)
  simpa only [sub_zero] using h
 have hρ0:∀ ρ∈S,ρ≠0:=by
  intro ρ hρ h0
  have:=h0▸(Qi ρ).mp ((Set.Finite.mem_toFinset _).mp hρ).2
  rw [Qaz] at this; exact one_ne_zero this
 have hzρ:∀ ρ∈S,z≠ρ:=by
  intro ρ hρ hEq
  exact hqt (hEq▸(Qi ρ).mp ((Set.Finite.mem_toFinset _).mp hρ).2)
 have h0ρ:∀ ρ∈S,(0:ℂ)≠ρ:=fun ρ hρ h0=>hρ0 ρ hρ h0.symm
 have hc4:∀ w∈Metric.ball (0:ℂ) R,(∀ ρ∈S,w≠ρ)→
  deriv xi w/xi w=(∑ ρ∈S,(Qa ρ:ℂ)/(w-ρ))+deriv h w:=by
  intro w hw hwρ
  have hkU:DifferentiableAt ℂ (fun u=>∏ ρ∈S,(1-u/ρ)^Qa ρ) w:=by
   fun_prop
  have hon:∏ ρ∈S,(1-w/ρ)^Qa ρ≠0:=by
   refine Finset.prod_ne_zero_iff.mpr fun ρ hρ=>pow_ne_zero _ fun h=>?_
   have:w/ρ=1:=(sub_eq_zero.mp h).symm
   exact hwρ ρ hρ (by rw [←div_mul_cancel₀ w (hρ0 ρ hρ),this,one_mul])
  have hjF:g w≠0:=hgb w (Metric.ball_subset_closedBall hw)
  have ha3:xi=fun u=>(∏ ρ∈S,(1-u/ρ)^Qa ρ)*g u:=funext hbl
  have hld:=logDeriv_mul w hon hjF hkU (has w)
  rw [←ha3] at hld
  rw [←logDeriv_apply,hld,Qbo hρ0 hwρ,logDeriv_apply,
   (hcL w hw).deriv]
 have hjO:z∈Metric.ball (0:ℂ) R:=by
  rw [Metric.mem_ball,dist_zero_right]; linarith
 have hkD:(0:ℂ)∈Metric.ball (0:ℂ) R:=Metric.mem_ball_self (by linarith)
 have hfN:=hc4 z hjO hzρ
 have hjC:=hc4 0 hkD h0ρ
 rw [Qaz,div_one] at hjC
 have hnr:deriv xi z/xi z-deriv xi 0-
  ∑ ρ∈S,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)=deriv h z-deriv h 0:=by
  rw [hfN,hjC]
  have ha8:(∑ ρ∈S,(Qa ρ:ℂ)/(z-ρ))-(∑ ρ∈S,(Qa ρ:ℂ)/(0-ρ))=
   ∑ ρ∈S,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ):=by
   rw [←Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun ρ _=>?_
   ring
  linear_combination ha8
 rw [hnr]
 refine hgf.trans (le_of_eq ?_)
 dsimp only [M₀]
 ring
private lemma Qaa (z:ℂ):
 Summable (fun ρ:ℂ=>(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)):=by
 have hby:Summable (fun ρ:ℂ=>‖(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)‖):=by
  have hao:Summable (fun ρ:ℂ=>(2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2)):=
   Qt.mul_left (2*‖z‖)
  refine Summable.of_norm_bounded_eventually (g:=fun ρ:ℂ=>(2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2))
   hao ?_
  rw [Filter.eventually_cofinite]
  refine (Qb 0 (2*‖z‖+1)).subset fun ρ hρ=>?_
  simp only [Set.mem_ofPred_eq,not_le] at hρ
  by_contra hnot
  by_cases hm:Qa ρ=0
  ·simp [hm] at hρ
  ·have hD:0<Qa ρ:=Nat.pos_of_ne_zero hm
   have hgt:2*‖z‖+1<‖ρ‖:=by
    by_contra hle; push Not at hle
    exact hnot ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hle,hD⟩
   have hρ0:ρ≠0:=norm_pos_iff.mp (by linarith [norm_nonneg z])
   have hzρ:z-ρ≠0:=by
    intro h; have:z=ρ:=sub_eq_zero.mp h; subst this; linarith [norm_nonneg z]
   have h1:1/(z-ρ)+1/ρ=z/(ρ*(z-ρ)):=by field_simp [hρ0,hzρ]; ring
   have hfc:‖ρ‖/2≤‖z-ρ‖:=by
    have haO:=norm_sub_norm_le ρ z
    rw [norm_sub_rev] at haO
    linarith
   have hhj:‖(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)‖≤
    (2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2):=by
    rw [h1,norm_mul,norm_div,norm_mul,Complex.norm_natCast]
    have hρpos:0<‖ρ‖:=by linarith [norm_nonneg z]
    have hbG:‖ρ‖*(‖ρ‖/2)≤‖ρ‖*‖z-ρ‖:=
     mul_le_mul_of_nonneg_left hfc hρpos.le
    calc (Qa ρ:ℝ)*(‖z‖/(‖ρ‖*‖z-ρ‖))
     ≤(Qa ρ:ℝ)*(‖z‖/(‖ρ‖*(‖ρ‖/2))):=by
          gcongr
     _=(2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2):=by
          field_simp [hρpos.ne']
   rw [Real.norm_of_nonneg (norm_nonneg _)] at hρ
   exact not_le_of_gt hρ hhj
 exact hby.of_norm
private lemma QaI {z:ℂ} (hz:xi z≠0):
 deriv xi z/xi z=deriv xi 0+
  ∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ):=by
 have hsum:Summable (fun ρ:ℂ=>(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)):=
  Qaa z
 have hhM:Tendsto (fun n:ℕ=>
  ∑ ρ∈(Qb 0 (n:ℝ)).toFinset,
   (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))
  atTop (𝓝 (∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))):=by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F,hF⟩:=(Metric.tendsto_atTop.mp hsum.hasSum) ε hε
  let F':=F.filter (fun ρ=>0<Qa ρ)
  obtain ⟨N,hN⟩:∃ N:ℕ,∀ ρ∈F',‖ρ‖≤(N:ℝ):=by
   by_cases hne:F'.Nonempty
   ·obtain ⟨N,hN⟩:=exists_nat_ge (F'.sup' hne fun ρ=>‖ρ‖)
    exact ⟨N,fun ρ hρ=>(Finset.le_sup' (f:=fun ρ=>‖ρ‖) hρ).trans hN⟩
   ·rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0,by simp [hne]⟩
  refine ⟨N,fun n hn=>?_⟩
  let S_n:=(Qb 0 (n:ℝ)).toFinset
  have hQ:F⊆S_n∪F:=Finset.subset_union_right
  have hdx:∑ ρ∈S_n,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)=
   ∑ ρ∈S_n∪F,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ):=by
   refine Finset.sum_subset Finset.subset_union_left fun ρ hρU hρnot=>?_
   rcases Finset.mem_union.mp hρU with hS | hoF
   ·exact absurd hS hρnot
   ·by_cases hm:Qa ρ=0
    ·simp [hm]
    ·exfalso
     apply hρnot
     rw [Set.Finite.mem_toFinset]
     have hρF':ρ∈F':=Finset.mem_filter.mpr ⟨hoF,Nat.pos_of_ne_zero hm⟩
     have hle:‖ρ‖≤(n:ℝ):=(hN ρ hρF').trans (Nat.cast_le.mpr hn)
     exact ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hle,Nat.pos_of_ne_zero hm⟩
  rw [hdx]
  exact hF (S_n∪F) hQ
 have hhC:Tendsto (fun n:ℕ=>
  deriv xi z/xi z-deriv xi 0-
   ∑ ρ∈(Qb 0 (n:ℝ)).toFinset,
    (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a:=fun n:ℕ=>
   192*(2*(n:ℝ)+4)*Real.log (2*(n:ℝ)+4)/(n:ℝ)^2*‖z‖) ?_ ?_
  ·filter_upwards [eventually_ge_atTop (max 4 (Nat.ceil (4*‖z‖)))] with n hn
   have hn4:(4:ℝ)≤(n:ℝ):=by exact_mod_cast le_trans (le_max_left _ _) hn
   have hnz:‖z‖≤(n:ℝ)/4:=by
    have h1:4*‖z‖≤(n:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
    linarith
   rw [Real.norm_of_nonneg (norm_nonneg _)]
   exact Qa7 hn4 hnz hz
  ·
   refine squeeze_zero_norm' (a:=fun n:ℕ=>(384*6*‖z‖)*((n:ℝ)^(-(1/2:ℝ)))) ?_ ?_
   ·filter_upwards [eventually_ge_atTop 4] with n hn
    have hn4:(4:ℝ)≤(n:ℝ):=by exact_mod_cast hn
    have h2n:2*(n:ℝ)+4≤3*(n:ℝ):=by linarith
    have hat:Real.log (2*(n:ℝ)+4)≤2*Real.sqrt (3*(n:ℝ)):=by
     have h1:Real.log (2*(n:ℝ)+4)≤Real.log (3*(n:ℝ)):=
      Real.log_le_log (by linarith) h2n
     have h2:Real.log (3*(n:ℝ))=2*Real.log (Real.sqrt (3*(n:ℝ))):=by
      rw [Real.log_sqrt (by linarith)]; ring
     have h3:Real.log (Real.sqrt (3*(n:ℝ)))≤Real.sqrt (3*(n:ℝ))-1:=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
     linarith
    have hrt:Real.sqrt (3*(n:ℝ))≤2*Real.sqrt (n:ℝ):=by
     rw [Real.sqrt_mul (by norm_num)]
     have:Real.sqrt 3≤2:=by
      rw [Real.sqrt_le_iff]; norm_num
     nlinarith [Real.sqrt_nonneg (n:ℝ)]
    have hnn:0≤192*(2*(n:ℝ)+4)*Real.log (2*(n:ℝ)+4)/(n:ℝ)^2*‖z‖:=by
     have:=Real.log_nonneg (by linarith : (1 : ℝ)≤2*(n : ℝ)+4)
     positivity
    rw [Real.norm_of_nonneg hnn]
    have haG:192*(2*(n:ℝ)+4)*Real.log (2*(n:ℝ)+4)≤
     192*(3*(n:ℝ))*(4*Real.sqrt (n:ℝ)):=by
     have hkn:=Real.log_nonneg (by linarith : (1 : ℝ)≤2*(n : ℝ)+4)
     have h4s:Real.log (2*(n:ℝ)+4)≤4*Real.sqrt (n:ℝ):=by linarith
     nlinarith [Real.sqrt_nonneg (n:ℝ)]
    calc 192*(2*(n:ℝ)+4)*Real.log (2*(n:ℝ)+4)/(n:ℝ)^2*‖z‖
     ≤192*(3*(n:ℝ))*(4*Real.sqrt (n:ℝ))/(n:ℝ)^2*‖z‖:=by
          gcongr
     _=(384*6*‖z‖)*((n:ℝ)^(-(1/2:ℝ))):=by
          rw [Real.sqrt_eq_rpow,Real.rpow_neg (by linarith)]
          have hn0:(n:ℝ)≠0:=by linarith
          have hhT:(n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ)=(n:ℝ):=by
           rw [←Real.rpow_add (by linarith)]; norm_num
          have hm7:(n:ℝ)^(1/2:ℝ)≠0:=(Real.rpow_pos_of_pos (by linarith) _).ne'
          field_simp [hn0,hm7]
          rw [sq,hhT]
          ring
   ·have hal:Tendsto (fun n:ℕ=>((n:ℝ))^(-(1/2:ℝ))) atTop (𝓝 0):=
     (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x:=384*6*‖z‖)).mul hal
 have hfM:Tendsto (fun n:ℕ=>
  deriv xi z/xi z-deriv xi 0-
   ∑ ρ∈(Qb 0 (n:ℝ)).toFinset,
    (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))
  atTop (𝓝 (deriv xi z/xi z-deriv xi 0-
   ∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))):=
  tendsto_const_nhds.sub hhM
 have hbb:=tendsto_nhds_unique hfM hhC
 exact sub_eq_zero.mp hbb |>sub_eq_iff_eq_add.mp |>fun h=>by
  linear_combination h
private lemma Qbw (hRH:RiemannHypothesis):
 ∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2=
  2+Real.eulerMascheroniConstant-Real.log (4*Real.pi):=by
 have h1:=QaI (z:=1) (by rw [QcA]; exact one_ne_zero)
 rw [QcA,div_one] at h1
 have hay:∀ ρ:ℂ,(Qa ρ:ℂ)*(1/(1-ρ)+1/ρ)=
  (((Qa ρ:ℝ)/‖ρ‖^2:ℝ):ℂ):=by
  intro ρ
  by_cases hm:Qa ρ=0
  ·simp [hm]
  ·have hbb:xi ρ=0:=(Qi ρ).mp (Nat.pos_of_ne_zero hm)
   have hre:ρ.re=1/2:=Qk hRH hbb
   have hρ0:ρ≠0:=by intro h; rw [h] at hre; norm_num at hre
   have h1ρ:1-ρ≠0:=by intro h; have:=sub_eq_zero.mp h; rw [←this] at hre; norm_num at hre
   have hd3:1-ρ=starRingEnd ℂ ρ:=by
    apply Complex.ext
    ·simp [hre]; norm_num
    ·simp
   have had:ρ*(1-ρ)=((‖ρ‖^2:ℝ):ℂ):=by
    rw [hd3,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
   have hsum:1/(1-ρ)+1/ρ=1/((‖ρ‖^2:ℝ):ℂ):=by
    rw [←had]
    field_simp [hρ0,h1ρ]
    ring
   rw [hsum,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow]
   ring
 simp_rw [hay,←Complex.ofReal_tsum] at h1
 have hre:=congrArg Complex.re h1
 rw [Complex.add_re,Complex.ofReal_re,QcJ,QbZ] at hre
 have hag:(Complex.log (4*Real.pi)).re=Real.log (4*Real.pi):=by
  rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_log (by positivity),
   Complex.ofReal_re]
 simp only [Complex.add_re,Complex.div_ofNat_re,Complex.sub_re,Complex.ofReal_re,
  Complex.one_re,Complex.neg_re,hag] at hre
 linarith
private lemma Qaf (hRH:RiemannHypothesis):
 ∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2<49/1000:=by
 rw [Qbw hRH]
 exact Qa4
private lemma QaV {w:ℂ} (hw:0<w.re):
 Summable (fun k:ℕ=>(1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)):=by
 have hao:Summable (fun k:ℕ=>‖w‖/((k:ℝ)+1)^2):=by
  have:=(Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)).mul_left ‖w‖
  rw [←summable_nat_add_iff 1] at this
  exact this.congr fun k=>by push_cast; ring
 refine Summable.of_norm_bounded hao fun k=>?_
 have hk1:((k:ℂ)+1)≠0:=fun h=>by
  have hre:=congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α:=ℝ) k]
 have hiT:w+(k:ℂ)+1≠0:=fun h=>by
  have hre:=congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α:=ℝ) k]
 have hac:(1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)=
  w/(((k:ℂ)+1)*(w+(k:ℂ)+1)):=by field_simp [hk1,hiT]; ring
 rw [hac,norm_div,norm_mul]
 have h1:‖(k:ℂ)+1‖=(k:ℝ)+1:=by
  rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,
   Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
 have h2:(k:ℝ)+1≤‖w+(k:ℂ)+1‖:=
  (by simp; linarith : (k:ℝ)+1≤(w+(k:ℂ)+1).re).trans (Complex.re_le_norm _)
 rw [h1,sq]
 exact div_le_div_of_nonneg_left (norm_nonneg w) (by positivity)
  (mul_le_mul_of_nonneg_left h2 (by positivity))
private lemma Qci {w:ℂ} (hw:0<w.re) {n:ℕ} (hn:n≠0):
 logDeriv (fun z:ℂ=>Complex.GammaSeq z n) w=
  Complex.log (n:ℂ)-∑ j∈Finset.range (n+1),(w+(j:ℂ))⁻¹:=by
 have hE:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
 have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
 have hfa:((n.factorial:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 have hec:∀ j:ℕ,w+(j:ℂ)≠0:=fun j h=>by
  have hre:=congrArg Complex.re h
  simp only [Complex.add_re,Complex.natCast_re,Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α:=ℝ) j]
 have hgO:DifferentiableAt ℂ (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ)) w:=
  ((differentiableAt_const _).cpow differentiableAt_id (Or.inl (by simp [hE]))).mul_const _
 have hkG:(n:ℂ)^w*(n.factorial:ℂ)≠0:=
  mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hnc)) hfa
 have hgT:DifferentiableAt ℂ (fun z:ℂ=>∏ j∈Finset.range (n+1),(z+(j:ℂ))) w:=by
  fun_prop
 have hdG:∏ j∈Finset.range (n+1),(w+(j:ℂ))≠0:=
  Finset.prod_ne_zero_iff.mpr fun j _=>hec j
 have hjU:logDeriv (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ)) w=Complex.log (n:ℂ):=by
  have hd:HasDerivAt (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ))
   ((n:ℂ)^w*Complex.log (n:ℂ)*(n.factorial:ℂ)) w:=by
   simpa using ((hasDerivAt_id w).const_cpow (Or.inl hnc)).mul_const (n.factorial:ℂ)
  rw [logDeriv_apply,hd.deriv]
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hnc),hfa]
 have hjM:∀ m:ℕ,
  logDeriv (fun z:ℂ=>∏ j∈Finset.range m,(z+(j:ℂ))) w=
   ∑ j∈Finset.range m,(w+(j:ℂ))⁻¹:=by
  intro m
  induction m with
  | zero=>simp [logDeriv_apply]
  | succ m ih=>
   have hcM:(fun z:ℂ=>∏ j∈Finset.range (m+1),(z+(j:ℂ)))=
    fun z:ℂ=>(∏ j∈Finset.range m,(z+(j:ℂ)))*(z+(m:ℂ)):=by
    ext z; exact Finset.prod_range_succ _ m
   have hpY:logDeriv (fun z:ℂ=>z+(m:ℂ)) w=(w+(m:ℂ))⁻¹:=by
    have hd:HasDerivAt (fun z:ℂ=>z+(m:ℂ)) 1 w:=(hasDerivAt_id w).add_const _
    rw [logDeriv_apply,hd.deriv,one_div]
   rw [hcM,logDeriv_mul w (Finset.prod_ne_zero_iff.mpr fun j _=>hec j) (hec m)
    (by fun_prop) (by fun_prop),ih,hpY,Finset.sum_range_succ]
 change logDeriv (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ)/
  ∏ j∈Finset.range (n+1),(z+(j:ℂ))) w=_
 rw [logDeriv_div w hkG hdG hgO hgT,hjU,hjM (n+1)]
private lemma Qcw {w:ℂ} (hw:0<w.re):
 Complex.digamma w=-Real.eulerMascheroniConstant-w⁻¹+
  ∑' k:ℕ,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)):=by
 let r:ℝ:=w.re/2
 have hr:0<r:=half_pos hw
 have heK:∀ z∈Metric.ball w r,r<z.re∧z.re<3*r:=by
  intro z hz
  rw [Metric.mem_ball,Complex.dist_eq] at hz
  have hib:=abs_lt.mp (by simpa [Complex.sub_re] using (Complex.abs_re_le_norm (z-w)).trans_lt hz)
  have hrU:w.re=2*r:=by dsimp [r]; ring
  exact ⟨by linarith,by linarith⟩
 let g:ℕ→ℝ→ℝ:=fun n x=>
  |(Set.Ioc (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x-Real.exp (-x)| *
   (x^(r-1)+x^(3*r-1))
 let dom:ℝ→ℝ:=fun x=>2*Real.exp (-x)*(x^(r-1)+x^(3*r-1))
 have heb:IntegrableOn dom (Set.Ioi 0):=by
  have h1:=(Real.GammaIntegral_convergent hr).const_mul 2
  have h2:=(Real.GammaIntegral_convergent (by linarith : 0<3*r)).const_mul 2
  exact (h1.add h2).congr (Eventually.of_forall fun x=>by dsimp [dom]; ring)
 have hfs:∀ n:ℕ,AEStronglyMeasurable (g n) (volume.restrict (Set.Ioi 0)):=fun n=>
  ((((continuous_const.sub (continuous_id.div_const _)).pow n).aestronglyMeasurable.indicator
   measurableSet_Ioc).sub (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable).norm.mul
  (((continuousOn_id.rpow_const fun x hx=>Or.inl (by have : (0 : ℝ)<x:=hx; change x≠0; linarith)).add
   (continuousOn_id.rpow_const fun x hx=>Or.inl (by have : (0 : ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable measurableSet_Ioi)
 have hjt:∀ n:ℕ,∀ᵐ x ∂volume.restrict (Set.Ioi (0:ℝ)),‖g n x‖≤dom x:=fun n=>by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0:0<x:=hx
  have hfv:0≤x^(r-1)+x^(3*r-1):=
   add_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _)
  have hjX: |(Set.Ioc (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x-Real.exp (-x)| ≤
   2*Real.exp (-x):=by
   by_cases hxn:x≤(n:ℝ)
   ·rw [Set.indicator_of_mem (show x∈Set.Ioc (0:ℝ) (n:ℝ) from ⟨hx0,hxn⟩),abs_le]
    have h1:0≤(1-x/(n:ℝ))^n:=
     pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hxn (Nat.cast_nonneg n))) n
    have h2:=Real.one_sub_div_pow_le_exp_neg hxn
    exact ⟨by linarith [Real.exp_pos (-x)],by linarith [Real.exp_pos (-x)]⟩
   ·rw [Set.indicator_of_notMem (fun h=>hxn h.2),zero_sub,abs_neg,
     abs_of_pos (Real.exp_pos (-x))]
    linarith [Real.exp_pos (-x)]
  dsimp only [g,dom]
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hfv)]
  exact mul_le_mul_of_nonneg_right hjX hfv
 have hj3:Tendsto (fun n:ℕ=>∫ x in Set.Ioi (0:ℝ),g n x) atTop (𝓝 0):=by
  have h:=tendsto_integral_of_dominated_convergence dom hfs heb hjt (by
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
   have hx0:0<x:=hx
   have hoj:Tendsto (fun n:ℕ=>
    (Set.Ioc (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x)
    atTop (𝓝 (Real.exp (-x))):=by
    have h0:Tendsto (fun n:ℕ=>(1-x/(n:ℝ))^n) atTop (𝓝 (Real.exp (-x))):=by
     convert Real.tendsto_one_add_div_pow_exp (-x) using 1
     ext n; rw [neg_div,sub_eq_add_neg]
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    rw [Set.indicator_of_mem (show x∈Set.Ioc (0:ℝ) (n:ℝ) from ⟨hx0,Nat.ceil_le.mp hn⟩)]
   simpa [g] using ((hoj.sub tendsto_const_nhds).abs).mul_const (x^(r-1)+x^(3*r-1)))
  simpa using h
 have hnH:TendstoUniformlyOn (fun n z=>Complex.GammaSeq z n) Complex.Gamma atTop
  (Metric.ball w r):=by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hj3.eventually (gt_mem_nhds hε),eventually_ne_atTop 0] with n hna hn0 z hz
  have ⟨hz1,hz2⟩:=heK z hz
  have hdf:0<z.re:=hr.trans hz1
  have hpp:Complex.GammaSeq z n=
   ∫ x in Set.Ioi (0:ℝ),
    (((Set.Ioc (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
     (x:ℂ)^(z-1):=by
   rw [Complex.GammaSeq_eq_approx_Gamma_integral hdf hn0,
    intervalIntegral.integral_of_le (Nat.cast_nonneg n),
    ←Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self,
    ←MeasureTheory.integral_indicator measurableSet_Ioc]
   refine setIntegral_congr_fun measurableSet_Ioi fun x _=>?_
   by_cases haw:x∈Set.Ioc (0:ℝ) (n:ℝ)<;>simp [haw]
  have hdn:Complex.Gamma z=
   ∫ x in Set.Ioi (0:ℝ),((Real.exp (-x):ℝ):ℂ)*(x:ℂ)^(z-1):=by
   rw [Complex.Gamma_eq_integral hdf]; rfl
  have hdI:AEStronglyMeasurable (fun x:ℝ=>(x:ℂ)^(z-1)) (volume.restrict (Set.Ioi 0)):=
   (continuousOn_of_forall_continuousAt fun x hx=>
    Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
     (Or.inl (by simp; exact hx))).aestronglyMeasurable measurableSet_Ioi
  have haV:IntegrableOn (fun x:ℝ=>
   (((Set.Ioc (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
    (x:ℂ)^(z-1)) (Set.Ioi 0):=by
   refine (Real.GammaIntegral_convergent hdf).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable
     (((continuous_const.sub (continuous_id.div_const _)).pow n).aestronglyMeasurable.indicator
      measurableSet_Ioc)).mul hdI) ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
   have hx0:0<x:=hx
   rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0,Complex.sub_re,Complex.one_re]
   by_cases hxn:x≤(n:ℝ)
   ·rw [Set.indicator_of_mem (show x∈Set.Ioc (0:ℝ) (n:ℝ) from ⟨hx0,hxn⟩),
     abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hxn (Nat.cast_nonneg n))) n)]
    exact mul_le_mul_of_nonneg_right (Real.one_sub_div_pow_le_exp_neg hxn)
     (Real.rpow_nonneg hx0.le _)
   ·rw [Set.indicator_of_notMem (fun h=>hxn h.2),abs_zero,zero_mul]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _)
  have ha2:IntegrableOn (fun x:ℝ=>((Real.exp (-x):ℝ):ℂ)*(x:ℂ)^(z-1)) (Set.Ioi 0):=
   (Real.GammaIntegral_convergent hdf).mono'
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable.mul hdI)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0:0<x:=hx
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
         Complex.norm_cpow_eq_rpow_re_of_pos hx0,Complex.sub_re,Complex.one_re])
  have hno:IntegrableOn (g n) (Set.Ioi 0):=heb.mono' (hfs n) (hjt n)
  rw [Complex.dist_eq,hdn,hpp,←integral_sub ha2 haV]
  calc ‖∫ x in Set.Ioi (0:ℝ),(((Real.exp (-x):ℝ):ℂ)*(x:ℂ)^(z-1)-
        (((Set.Ioc (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
         (x:ℂ)^(z-1))‖
   ≤∫ x in Set.Ioi (0:ℝ),‖((Real.exp (-x):ℝ):ℂ)*(x:ℂ)^(z-1)-
        (((Set.Ioc (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
         (x:ℂ)^(z-1)‖:=norm_integral_le_integral_norm _
   _≤∫ x in Set.Ioi (0:ℝ),g n x:=by
        refine setIntegral_mono_on (ha2.sub haV).norm hno measurableSet_Ioi fun x hx=>?_
        have hx0:0<x:=hx
        rw [←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
         abs_sub_comm,Complex.norm_cpow_eq_rpow_re_of_pos hx0,Complex.sub_re,Complex.one_re]
        dsimp only [g]
        gcongr
        by_cases hx1:x≤1
        ·exact (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg hx0.le _))
        ·exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) (by linarith)).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg hx0.le _))
   _<ε:=hna
 have hha:∀ᶠ n:ℕ in atTop,
  DifferentiableOn ℂ (fun z:ℂ=>Complex.GammaSeq z n) (Metric.ball w r):=by
  filter_upwards [eventually_ne_atTop 0] with n hn z hz
  have hbW:0<z.re:=hr.trans (heK z hz).1
  have hE:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have haG:DifferentiableAt ℂ (fun u:ℂ=>(n:ℂ)^u*(n.factorial:ℂ)) z:=
   ((differentiableAt_const _).cpow differentiableAt_id (Or.inl (by simp [hE]))).mul_const _
  have hdG:∏ j∈Finset.range (n+1),(z+(j:ℂ))≠0:=
   Finset.prod_ne_zero_iff.mpr fun j _ h=>by
    have hre:=congrArg Complex.re h
    simp only [Complex.add_re,Complex.natCast_re,Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  exact (haG.div (by fun_prop) hdG).differentiableWithinAt
 have hi7:Tendsto (fun n:ℕ=>logDeriv (fun z:ℂ=>Complex.GammaSeq z n) w)
  atTop (𝓝 (Complex.digamma w)):=
  Complex.logDeriv_tendsto Metric.isOpen_ball (Metric.mem_ball_self hr)
   hnH.tendstoLocallyUniformlyOn hha (Complex.Gamma_ne_zero_of_re_pos hw)
 have hiy:∀ᶠ n:ℕ in atTop,
  logDeriv (fun z:ℂ=>Complex.GammaSeq z n) w=
   (((Real.log (n:ℝ)-(harmonic n:ℝ)):ℝ):ℂ)-w⁻¹+
    ∑ k∈Finset.range n,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)):=by
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [Qci hw hn,Finset.sum_range_succ']
  simp only [Nat.cast_zero,add_zero,one_div]
  rw [Finset.sum_sub_distrib,Complex.ofReal_sub,Complex.ofReal_log (Nat.cast_nonneg n),
   Complex.ofReal_natCast,harmonic,Rat.cast_sum,Complex.ofReal_sum]
  have hgk:∑ x∈Finset.range n,(((((x+1:ℕ):ℚ)⁻¹:ℚ):ℝ):ℂ)=
   ∑ k∈Finset.range n,((k:ℂ)+1)⁻¹:=
   Finset.sum_congr rfl fun k _=>by push_cast; rfl
  have haA:∑ k∈Finset.range n,(w+((k+1:ℕ):ℂ))⁻¹=
   ∑ k∈Finset.range n,(w+(k:ℂ)+1)⁻¹:=
   Finset.sum_congr rfl fun k _=>by push_cast; ring_nf
  rw [hgk,haA]; ring
 have hhS:Tendsto (fun n:ℕ=>(((Real.log (n:ℝ)-(harmonic n:ℝ)):ℝ):ℂ))
  atTop (𝓝 (-Real.eulerMascheroniConstant:ℂ)):=by
  have h':Tendsto (fun n:ℕ=>Real.log (n:ℝ)-(harmonic n:ℝ))
   atTop (𝓝 (-Real.eulerMascheroniConstant)):=
   Real.tendsto_harmonic_sub_log.neg.congr fun n=>by ring
  have h'':=(Complex.continuous_ofReal.tendsto (-Real.eulerMascheroniConstant)).comp h'
  simpa [Function.comp_def] using h''
 have hbq:=(hhS.sub (tendsto_const_nhds (x:=w⁻¹))).add (QaV hw).hasSum.tendsto_sum_nat
 exact tendsto_nhds_unique hi7 (hbq.congr' (hiy.mono fun _ h=>h.symm))
private lemma QT {w:ℂ} (h1:3/4≤w.re) (h2:w.re≤2):
 ‖Complex.digamma w‖≤Real.log (|w.im| +2)+9:=by
 have hex:0<w.re:=by linarith
 rw [Qcw hex]
 let N:ℕ:=⌊|w.im|⌋₊+1
 have heD:1≤N:=Nat.succ_le_succ (Nat.zero_le _)
 have hrW: |w.im| <(N:ℝ):=by dsimp [N]; push_cast; exact Nat.lt_floor_add_one |w.im|
 have hoy:(N:ℝ)≤ |w.im| +1:=by dsimp [N]; push_cast; linarith [Nat.floor_le (abs_nonneg w.im)]
 have hY:=((QaV hex).sum_add_tsum_nat_add N).symm
 have hoN:‖∑ k∈Finset.range N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1))‖≤
  Real.log (|w.im| +2)+3:=by
  have hly:∑ k∈Finset.range N,‖(1:ℂ)/((k:ℂ)+1)‖=(harmonic N:ℝ):=by
   rw [harmonic,Rat.cast_sum]
   refine Finset.sum_congr rfl fun k _=>?_
   rw [norm_div,norm_one,←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
   push_cast; rw [one_div]
  have hqD:(harmonic N:ℝ)≤1+Real.log (N:ℝ):=by
   have hai:=Real.strictAnti_eulerMascheroniSeq'.antitone heD
   rw [Real.eulerMascheroniSeq'_one] at hai
   unfold Real.eulerMascheroniSeq' at hai
   simp only [Nat.one_le_iff_ne_zero.mp heD,↓reduceIte] at hai
   linarith
  have hrr:∑ k∈Finset.range N,‖(1:ℂ)/(w+(k:ℂ)+1)‖≤2:=by
   by_cases him:1≤ |w.im|
   ·calc ∑ k∈Finset.range N,‖(1:ℂ)/(w+(k:ℂ)+1)‖
     ≤∑ _k∈Finset.range N,(1/ |w.im|):=Finset.sum_le_sum fun k _=>by
          rw [norm_div,norm_one]
          refine one_div_le_one_div_of_le (by linarith) ?_
          have:(w+(k:ℂ)+1).im=w.im:=by simp
          exact this▸Complex.abs_im_le_norm _
     _=(N:ℝ)/ |w.im| :=by simp [div_eq_mul_inv]
     _≤(|w.im| +1)/ |w.im| :=div_le_div_of_nonneg_right hoy (by linarith)
     _≤2:=by rw [div_le_iff₀ (by linarith)]; linarith
   ·push Not at him
    have hN1:N=1:=by dsimp [N]; rw [Nat.floor_eq_zero.mpr him]
    rw [hN1,Finset.sum_range_one,norm_div,norm_one]
    have hiI:(1:ℝ)≤‖w+(0:ℂ)+1‖:=
     (by simp; linarith : (1 : ℝ)≤(w+(0:ℂ)+1).re).trans (Complex.re_le_norm _)
    linarith [div_le_one_of_le₀ hiI (by linarith)]
  calc ‖∑ k∈Finset.range N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1))‖
   ≤∑ k∈Finset.range N,(‖(1:ℂ)/((k:ℂ)+1)‖+‖(1:ℂ)/(w+(k:ℂ)+1)‖):=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _=>norm_sub_le _ _)
   _=(harmonic N:ℝ)+∑ k∈Finset.range N,‖(1:ℂ)/(w+(k:ℂ)+1)‖:=by
        rw [Finset.sum_add_distrib,hly]
   _≤Real.log (|w.im| +2)+3:=by
        linarith [Real.log_le_log (by positivity) (by linarith : (N : ℝ)≤ |w.im| +2)]
 have hbX:‖∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1))‖≤3:=by
  have hk9:HasSum (fun k:ℕ=>
   (1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1)) (1/(N:ℝ)):=by
   rw [hasSum_iff_tendsto_nat_of_nonneg]
   ·have haI:∀ M:ℕ,∑ k∈Finset.range M,
     ((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1))=
      1/(N:ℝ)-1/((M:ℝ)+(N:ℝ)):=fun M=>by
     induction M with
     | zero=>simp
     | succ M ih=>rw [Finset.sum_range_succ,ih]; push_cast; ring
    simp_rw [haI]
    have hal:Tendsto (fun M:ℕ=>(1:ℝ)/((M:ℝ)+(N:ℝ))) atTop (𝓝 (0:ℝ)):=
     tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x:=(1:ℝ)/(N:ℝ))).sub hal
   ·intro k; exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have har:HasSum (fun k:ℕ=>
   ‖w‖*((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1))) (‖w‖/(N:ℝ)):=by
   simpa only [mul_one_div] using hk9.mul_left ‖w‖
  have ham:∀ k:ℕ,
   ‖(1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)‖≤
    ‖w‖*((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1)):=fun k=>by
   have hk1:(((k+N:ℕ):ℂ)+1)≠0:=fun h=>by
    have hre:=congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α:=ℝ) (k+N)]
   have hiT:w+((k+N:ℕ):ℂ)+1≠0:=fun h=>by
    have hre:=congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α:=ℝ) (k+N)]
   have hac:(1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)=
    w/((((k+N:ℕ):ℂ)+1)*(w+((k+N:ℕ):ℂ)+1)):=by field_simp [hk1,hiT]; ring
   rw [hac,norm_div,norm_mul]
   have hn1:‖((k+N:ℕ):ℂ)+1‖=(k:ℝ)+(N:ℝ)+1:=by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,
     Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]; push_cast; ring
   have hn2:(k:ℝ)+(N:ℝ)≤‖w+((k+N:ℕ):ℂ)+1‖:=
    (by simp; linarith : (k:ℝ)+(N:ℝ)≤(w+((k+N:ℕ):ℂ)+1).re).trans (Complex.re_le_norm _)
   have hnh:‖w‖*((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1))=
    ‖w‖/(((k:ℝ)+(N:ℝ)+1)*((k:ℝ)+(N:ℝ))):=by
    have ha:(0:ℝ)<(k:ℝ)+(N:ℝ):=by positivity
    have hb:(0:ℝ)<(k:ℝ)+(N:ℝ)+1:=by positivity
    field_simp [ha.ne',hb.ne']; ring
   rw [hn1,hnh]
   exact div_le_div_of_nonneg_left (norm_nonneg w) (by positivity)
    (mul_le_mul_of_nonneg_left hn2 (by positivity))
  have hns:=har.summable.of_nonneg_of_le (fun _=>norm_nonneg _) ham
  calc ‖∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1))‖
   ≤‖w‖/(N:ℝ):=(norm_tsum_le_tsum_norm hns).trans
        (har.tsum_eq▸Summable.tsum_le_tsum ham hns har.summable)
   _≤3:=by
        have hrP:‖w‖≤w.re+ |w.im| :=by
         have:=Complex.norm_le_abs_re_add_abs_im w; rwa [abs_of_pos hex] at this
        rw [div_le_iff₀ (by positivity)]
        have hN1:(1:ℝ)≤(N:ℝ):=by exact_mod_cast heD
        linarith
 have hdn:‖-(Real.eulerMascheroniConstant:ℂ)‖≤1:=by
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,
   abs_of_pos (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]
 have haE:‖w⁻¹‖≤4/3:=by
  rw [norm_inv]
  exact (inv_anti₀ (by norm_num) (h1.trans (Complex.re_le_norm w))).trans (by norm_num)
 rw [hY]
 have hrB:=norm_add_le (-(Real.eulerMascheroniConstant:ℂ)-w⁻¹)
  ((∑ k∈Finset.range N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)))+
   ∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)))
 have hjm:=norm_sub_le (-(Real.eulerMascheroniConstant:ℂ)) w⁻¹
 have hnK:=norm_add_le
  (∑ k∈Finset.range N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)))
  (∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)))
 linarith
private lemma QL {s:ℂ} (hs0:s≠0) (hs1:s≠1)
 (hG:∀ m:ℕ,s/2≠-(m:ℂ)) (hz:riemannZeta s≠0):
 deriv xi s/xi s=1/s+1/(s-1)-Complex.log (Real.pi:ℂ)/2+
  Complex.digamma (s/2)/2+deriv riemannZeta s/riemannZeta s:=by
 have hjn:Complex.Gamma (s/2)≠0:=Complex.Gamma_ne_zero hG
 have hee:(Real.pi:ℂ)^(-s/2)≠0:=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
 have hem:Complex.Gammaℝ s≠0:=by rw [Complex.Gammaℝ_def]; exact mul_ne_zero hee hjn
 have hjB:DifferentiableAt ℂ (fun u:ℂ=>(Real.pi:ℂ)^(-u/2)) s:=
  (differentiableAt_const _).cpow (differentiableAt_id.neg.div_const 2) (Or.inl (by simp [Real.pi_pos]))
 have hmd:DifferentiableAt ℂ (fun u:ℂ=>Complex.Gamma (u/2)) s:=
  (Complex.differentiableAt_Gamma (s/2) hG).comp s (differentiableAt_id.div_const 2)
 have hgq:DifferentiableAt ℂ Complex.Gammaℝ s:=by
  have ha3:Complex.Gammaℝ=fun u=>(Real.pi:ℂ)^(-u/2)*Complex.Gamma (u/2):=
   funext Complex.Gammaℝ_def
  rw [ha3]; exact hjB.mul hmd
 have hU:{u:ℂ | u≠0∧u≠1∧Complex.Gammaℝ u≠0}∈𝓝 s:=
  Filter.inter_mem (isOpen_ne.mem_nhds hs0)
   (Filter.inter_mem (isOpen_compl_singleton.mem_nhds hs1) (hgq.continuousAt.eventually_ne hem))
 have hev:xi=ᶠ[𝓝 s] fun u=>u*(u-1)*Complex.Gammaℝ u*riemannZeta u:=by
  filter_upwards [hU] with u ⟨hu0,hu1,huG⟩; exact Qq hu0 hu1 huG
 have hm6:logDeriv xi s=
  logDeriv (fun u=>u*(u-1)*Complex.Gammaℝ u*riemannZeta u) s:=by
  rw [logDeriv_apply,logDeriv_apply,hev.deriv_eq,hev.self_of_nhds]
 have hlW:logDeriv (fun u:ℂ=>(Real.pi:ℂ)^(-u/2)) s=-Complex.log (Real.pi:ℂ)/2:=by
  have hd:HasDerivAt (fun u:ℂ=>(Real.pi:ℂ)^(-u/2))
   ((Real.pi:ℂ)^(-s/2)*Complex.log (Real.pi:ℂ)*(-1/2)) s:=by
   have haP:HasDerivAt (fun u:ℂ=>-u/2) (-1/2) s:=by
    simpa using (hasDerivAt_id s).neg.div_const 2
   exact haP.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  rw [logDeriv_apply,hd.deriv]; field_simp [hee]
 have hoM:logDeriv (fun u:ℂ=>Complex.Gamma (u/2)) s=Complex.digamma (s/2)/2:=by
  have hd:HasDerivAt (fun u:ℂ=>Complex.Gamma (u/2)) (deriv Complex.Gamma (s/2)*(1/2)) s:=
   (Complex.differentiableAt_Gamma (s/2) hG).hasDerivAt.comp s ((hasDerivAt_id s).div_const 2)
  rw [logDeriv_apply,hd.deriv,Complex.digamma_def,logDeriv_apply]; ring
 have hlV:logDeriv Complex.Gammaℝ s=-Complex.log (Real.pi:ℂ)/2+Complex.digamma (s/2)/2:=by
  have ha3:Complex.Gammaℝ=fun u=>(Real.pi:ℂ)^(-u/2)*Complex.Gamma (u/2):=
   funext Complex.Gammaℝ_def
  rw [ha3,logDeriv_mul s hee hjn hjB hmd,hlW,hoM]
 have hdp:s-1≠0:=sub_ne_zero.mpr hs1
 have h1:=logDeriv_mul (f:=fun u:ℂ=>u*(u-1)*Complex.Gammaℝ u) (g:=riemannZeta) s
  (mul_ne_zero (mul_ne_zero hs0 hdp) hem) hz
  ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul hgq) (differentiableAt_riemannZeta hs1)
 have h2:=logDeriv_mul (f:=fun u:ℂ=>u*(u-1)) (g:=Complex.Gammaℝ) s
  (mul_ne_zero hs0 hdp) hem (differentiableAt_id.mul (differentiableAt_id.sub_const 1)) hgq
 have h3:=logDeriv_mul (f:=fun u:ℂ=>u) (g:=fun u:ℂ=>u-1) s
  hs0 hdp differentiableAt_id (differentiableAt_id.sub_const 1)
 have ha:logDeriv (fun u:ℂ=>u) s=1/s:=by
  have hd:HasDerivAt (fun u:ℂ=>u) 1 s:=hasDerivAt_id s
  rw [logDeriv_apply,hd.deriv]
 have hb:logDeriv (fun u:ℂ=>u-1) s=1/(s-1):=by
  have hd:HasDerivAt (fun u:ℂ=>u-1) 1 s:=(hasDerivAt_id s).sub_const 1
  rw [logDeriv_apply,hd.deriv]
 change logDeriv xi s=_
 rw [hm6,h1,h2,h3,ha,hb,hlV,logDeriv_apply]; ring
private lemma QV {s:ℂ} (hs:3/2≤ s.re):
 ‖-deriv riemannZeta s/riemannZeta s‖≤6:=by
 have hs1:1<s.re:=by linarith
 rw [←ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1,LSeries]
 have he8:Summable (fun n:ℕ=>((n+2:ℝ))^(-(5/4:ℝ))):=by
  have:=Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ)<5/4)
  rw [←summable_nat_add_iff 2] at this
  exact this.congr fun n=>by
   rw [Real.rpow_neg (by positivity),Nat.cast_add]; norm_num
 have haF:=he8.mul_left (4/Real.exp 1)
 have haA:∑' n:ℕ,LSeries.term (fun k=>(Λ k:ℂ)) s n=
  ∑' n:ℕ,LSeries.term (fun k=>(Λ k:ℂ)) s (n+2):=by
  have hdX:Summable (LSeries.term (fun k=>(Λ k:ℂ)) s):=
   ArithmeticFunction.LSeriesSummable_vonMangoldt hs1
  rw [hdX.tsum_eq_zero_add,((summable_nat_add_iff 1).mpr hdX).tsum_eq_zero_add]
  simp only [LSeries.term,↓reduceIte,zero_add,one_ne_zero,
   ArithmeticFunction.vonMangoldt_apply_one,Complex.ofReal_zero,zero_div]
 rw [haA]
 have ham:∀ n:ℕ,
  ‖LSeries.term (fun k=>(Λ k:ℂ)) s (n+2)‖≤
   (4/Real.exp 1)*((n+2:ℝ))^(-(5/4:ℝ)):=fun n=>by
  have hE:(0:ℝ)<(n:ℝ)+2:=by positivity
  have hne:n+2≠0:=by omega
  rw [LSeries.term,if_neg hne,norm_div,Complex.norm_real,
   Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
   show ((n+2:ℕ):ℂ)=(((n:ℝ)+2:ℝ):ℂ) by push_cast; ring,
   Complex.norm_cpow_eq_rpow_re_of_pos hE]
  have hΛ:Λ (n+2)≤Real.log ((n:ℝ)+2):=by
   simpa using ArithmeticFunction.vonMangoldt_le_log (n:=n+2)
  have hag:Real.log ((n:ℝ)+2)≤(4/Real.exp 1)*((n:ℝ)+2)^(1/4:ℝ):=by
   have h:=Real.log_le_sub_one_of_pos (x:=((n:ℝ)+2)^(1/4:ℝ)/Real.exp 1) (by positivity)
   rw [Real.log_div (Real.rpow_pos_of_pos hE _).ne' (Real.exp_pos 1).ne',
    Real.log_rpow hE,Real.log_exp] at h
   have hX:(4:ℝ)*(((n:ℝ)+2)^(1/4:ℝ)/Real.exp 1)=
    (4/Real.exp 1)*((n:ℝ)+2)^(1/4:ℝ):=by ring
   linarith
  calc Λ (n+2)/((n:ℝ)+2)^s.re
   ≤((4/Real.exp 1)*((n:ℝ)+2)^(1/4:ℝ))/((n:ℝ)+2)^(3/2:ℝ):=by
        refine (div_le_div_of_nonneg_right (hΛ.trans hag) (by positivity)).trans ?_
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
         (Real.rpow_le_rpow_of_exponent_le (by linarith) hs)
   _=(4/Real.exp 1)*((n:ℝ)+2)^(-(5/4:ℝ)):=by
        rw [mul_div_assoc,←Real.rpow_sub hE]; norm_num
 have hiv:∑' n:ℕ,((n+2:ℝ))^(-(5/4:ℝ))≤4:=by
  have har:HasSum (fun n:ℕ=>
   4*(((n:ℝ)+1)^(-(1/4:ℝ))-((n:ℝ)+2)^(-(1/4:ℝ)))) 4:=by
   rw [hasSum_iff_tendsto_nat_of_nonneg]
   ·have haI:∀ N:ℕ,∑ n∈Finset.range N,
     4*(((n:ℝ)+1)^(-(1/4:ℝ))-((n:ℝ)+2)^(-(1/4:ℝ)))=
      4*(1-((N:ℝ)+1)^(-(1/4:ℝ))):=fun N=>by
     induction N with
     | zero=>simp
     | succ N ih=>rw [Finset.sum_range_succ,ih]; push_cast; ring
    simp_rw [haI]
    have hal:Tendsto (fun N:ℕ=>((N:ℝ)+1)^(-(1/4:ℝ))) atTop (𝓝 0):=
     (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<1/4)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x:=(4:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hal)
   ·intro n
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr
     (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)))
  refine (Summable.tsum_le_tsum (fun n=>?_) he8 har.summable).trans (le_of_eq har.tsum_eq)
  have hint:∫ x in ((n:ℝ)+1)..((n:ℝ)+2),x^(-(5/4:ℝ))=
   4*(((n:ℝ)+1)^(-(1/4:ℝ))-((n:ℝ)+2)^(-(1/4:ℝ))):=by
   rw [integral_rpow (Or.inr ⟨by norm_num,Set.notMem_uIcc_of_lt (by positivity) (by positivity)⟩)]
   ring
  rw [←hint,intervalIntegral.integral_of_le (by linarith : (n : ℝ)+1≤(n:ℝ)+2)]
  have hc:((n+2:ℝ))^(-(5/4:ℝ))=
   ∫ _ in Set.Ioc ((n:ℝ)+1) ((n:ℝ)+2),((n+2:ℝ))^(-(5/4:ℝ)):=by
   rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith)]; ring
  rw [hc]
  refine setIntegral_mono_on (integrableOn_const (by simp)) ?_ measurableSet_Ioc fun x hx=>?_
  ·exact (intervalIntegral.intervalIntegrable_rpow
    (Or.inr (Set.notMem_uIcc_of_lt (by positivity) (by positivity)))).1
  ·exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by norm_num)
 have hns:=haF.of_nonneg_of_le (fun _=>norm_nonneg _) ham
 calc ‖∑' n:ℕ,LSeries.term (fun k=>(Λ k:ℂ)) s (n+2)‖
  ≤(4/Real.exp 1)*∑' n:ℕ,((n+2:ℝ))^(-(5/4:ℝ)):=by
       rw [←tsum_mul_left]
       exact (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum ham hns haF)
  _≤(4/Real.exp 1)*4:=by gcongr
  _≤6:=by
       have he:(2718/1000:ℝ)<Real.exp 1:=by linarith [Real.exp_one_gt_d9]
       rw [div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos 1)]; linarith
private lemma Qah (t:ℝ):
 ‖-deriv riemannZeta (-1/2+(t:ℂ)*Complex.I)/
  riemannZeta (-1/2+(t:ℂ)*Complex.I)‖≤
  Real.log (|t| /2+2)+19:=by
 let s:ℂ:=-1/2+(t:ℂ)*Complex.I
 have hs0:s≠0:=fun h=>by have hre:=congrArg Complex.re h; simp [s] at hre
 have hs1:s≠1:=fun h=>by have hre:=congrArg Complex.re h; simp [s] at hre; norm_num at hre
 have hlq:1-s≠0:=sub_ne_zero.mpr hs1.symm
 have hqC:1-s≠1:=fun h=>hs0 (by linear_combination -h)
 have hGs:∀ m:ℕ,s/2≠-(m:ℂ):=fun m h=>by
  have hre:=congrArg Complex.re h
  have hgi:(s/2).re=-1/4:=by simp [s]; ring
  rw [hgi,Complex.neg_re,Complex.natCast_re] at hre
  have hm0:m=0:=Nat.lt_one_iff.mp (by exact_mod_cast (show (m:ℝ)<1 by linarith))
  rw [hm0,Nat.cast_zero] at hre; norm_num at hre
 have hpP:∀ m:ℕ,(1-s)/2≠-(m:ℂ):=fun m h=>by
  have hre:=congrArg Complex.re h
  have hgi:((1-s)/2).re=3/4:=by simp [s]; ring
  rw [hgi,Complex.neg_re,Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α:=ℝ) m]
 have hlE:xi s≠0:=QI (by simp [s]; norm_num)
 have hiL:riemannZeta s≠0:=fun h=>by
  have hGR:Complex.Gammaℝ s≠0:=by
   rw [Complex.Gammaℝ_def]
   exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
    (Complex.Gamma_ne_zero hGs)
  have:=Qq hs0 hs1 hGR
  rw [h,mul_zero] at this; exact hlE this
 have h1:=QL hs0 hs1 hGs hiL
 have h2:=QL hlq hqC hpP
  (riemannZeta_ne_zero_of_one_le_re (by simp [s]; norm_num))
 have hg3:deriv xi s=-deriv xi (1-s):=by
  have hla:HasDerivAt (fun u:ℂ=>(1:ℂ)-u) (-1) s:=by
   simpa using (hasDerivAt_const s (1:ℂ)).fun_sub (hasDerivAt_id s)
  have hcomp:HasDerivAt (fun u:ℂ=>xi (1-u)) (-deriv xi (1-s)) s:=by
   simpa [Function.comp_def] using (Qay (1-s)).hasDerivAt.comp s hla
  rw [show (fun u:ℂ=>xi (1-u))=xi from funext QaT] at hcomp
  exact hcomp.deriv
 have hhG:deriv xi s/xi s=-(deriv xi (1-s)/xi (1-s)):=by
  rw [hg3,QaT,neg_div]
 rw [h1,h2] at hhG
 have hkc:(1:ℂ)/s+1/(s-1)+(1/(1-s)+1/(1-s-1))=0:=by
  rw [show (1:ℂ)-s-1=-s by ring]
  field_simp [hs0,sub_ne_zero.mpr hs1,hlq]; ring
 have heq:-deriv riemannZeta s/riemannZeta s=
  -Complex.log (Real.pi:ℂ)+
   (Complex.digamma (s/2)+Complex.digamma ((1-s)/2))/2+
   deriv riemannZeta (1-s)/riemannZeta (1-s):=by
  linear_combination -hhG+hkc
 change ‖-deriv riemannZeta s/riemannZeta s‖≤_
 rw [heq]
 have hhB:Complex.digamma (s/2)=Complex.digamma (s/2+1)-(s/2)⁻¹:=by
  linear_combination -(Complex.digamma_apply_add_one (s/2) hGs)
 have hq1:‖(s/2)⁻¹‖≤4:=by
  rw [norm_inv]
  have hge:(1/4:ℝ)≤‖s/2‖:=by
   have hre:(s/2).re=-1/4:=by simp [s]; ring
   have:=Complex.abs_re_le_norm (s/2); rw [hre] at this; norm_num at this
   simpa [norm_div] using this
  exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
 have hd1:‖Complex.digamma (s/2+1)‖≤Real.log (|t| /2+2)+9:=by
  have hre:(s/2+1).re=3/4:=by simp [s]; ring
  have him: |(s/2+1).im| = |t| /2:=by
   have:(s/2+1).im=t/2:=by simp [s]
   rw [this,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  have h:=QT (w:=s/2+1) (by linarith) (by linarith)
  rwa [him] at h
 have hd2:‖Complex.digamma ((1-s)/2)‖≤Real.log (|t| /2+2)+9:=by
  have hre:((1-s)/2).re=3/4:=by simp [s]; ring
  have him: |((1-s)/2).im| = |t| /2:=by
   have:((1-s)/2).im=-t/2:=by simp [s]
   rw [this,neg_div,abs_neg,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  have h:=QT (w:=(1-s)/2) (by linarith) (by linarith)
  rwa [him] at h
 have hqG:‖-Complex.log (Real.pi:ℂ)‖≤2:=by
  rw [norm_neg,←Complex.ofReal_log Real.pi_pos.le,Complex.norm_real,Real.norm_eq_abs,
   abs_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])),Real.log_le_iff_le_exp Real.pi_pos]
  have h2:(2:ℝ)<Real.exp 1:=by linarith [Real.exp_one_gt_d9]
  have h4:(4:ℝ)<Real.exp 2:=by
   rw [show (2:ℝ)=((2:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]; nlinarith
  linarith [Real.pi_lt_four]
 have hzr:‖deriv riemannZeta (1-s)/riemannZeta (1-s)‖≤6:=by
  have:=QV (s:=1-s) (by simp [s]; norm_num)
  simpa [neg_div] using this
 have hqs:‖(Complex.digamma (s/2)+Complex.digamma ((1-s)/2))/2‖≤
  Real.log (|t| /2+2)+11:=by
  rw [norm_div,Complex.norm_ofNat,hhB]
  have haO:=(norm_add_le (Complex.digamma (s/2+1)-(s/2)⁻¹)
   (Complex.digamma ((1-s)/2))).trans (add_le_add_left (norm_sub_le _ _) _)
  linarith
 have haO:=(norm_add_le (-Complex.log (Real.pi:ℂ)+
  (Complex.digamma (s/2)+Complex.digamma ((1-s)/2))/2)
  (deriv riemannZeta (1-s)/riemannZeta (1-s))).trans
  (add_le_add_left (norm_add_le _ _) _)
 linarith
private lemma Qad:
 Integrable (fun t:ℝ=>(Real.log (|t| /2+2)+19)/(t^2+1/4))∧
  ∫ t:ℝ,(Real.log (|t| /2+2)+19)/(t^2+1/4)≤2*Real.pi*22:=by
 have hcB:Integrable (fun t:ℝ=>(1:ℝ)/(t^2+1/4)):=by
  have h:=integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ)≠0)
  exact (h.const_mul 4).congr (Eventually.of_forall fun t=>by field_simp; ring)
 have heU:∫ t:ℝ,(1:ℝ)/(t^2+1/4)=2*Real.pi:=by
  have hcomp:=Measure.integral_comp_mul_left (fun u:ℝ=>(1+u^2)⁻¹) (2:ℝ)
  rw [abs_of_pos (by norm_num : (0 : ℝ)<(2 : ℝ)⁻¹),integral_univ_inv_one_add_sq] at hcomp
  have haB:(fun t:ℝ=>(1:ℝ)/(t^2+1/4))=fun t:ℝ=>4*(1+(2*t)^2)⁻¹:=by
   ext t; field_simp; ring
  rw [haB,integral_const_mul,hcomp,smul_eq_mul]; ring
 let tail:ℝ→ℝ:=fun t=>
  (Set.Ioi (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) t+
  (Set.Ioi (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) (-t)
 have hb7:Integrable (fun t:ℝ=>(Set.Ioi (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) t):=
  (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
 have hbj:Integrable tail:=hb7.add hb7.comp_neg
 have hgM:∫ t:ℝ,tail t=2:=by
  have hD:∫ t:ℝ,(Set.Ioi (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) t=1:=by
   rw [MeasureTheory.integral_indicator measurableSet_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
   have h4:(4:ℝ)^(-(1/2:ℝ))=1/2:=by
    rw [Real.rpow_neg (by norm_num),←Real.sqrt_eq_rpow,
     show Real.sqrt 4=2 from by rw [show (4 : ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    norm_num
   norm_num [h4]
  have hbw:∫ t:ℝ,(Set.Ioi (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) (-t)=1:=by
   have hcomp:=Measure.integral_comp_mul_left
    (fun u=>(Set.Ioi (4:ℝ)).indicator (fun y=>y^(-(3/2:ℝ))) u) (-1:ℝ)
   simpa [hD] using hcomp
  rw [integral_add hb7 hb7.comp_neg,hD,hbw]
  norm_num
 have he6:∀ t:ℝ,
  (Real.log (|t| /2+2)+19)/(t^2+1/4)≤
   21*((1:ℝ)/(t^2+1/4))+2*tail t:=fun t=>by
  have ho0:Real.log 4≤2:=by
   rw [Real.log_le_iff_le_exp (by norm_num)]
   have h2:(2:ℝ)<Real.exp 1:=by linarith [Real.exp_one_gt_d9]
   have h4:(4:ℝ)<Real.exp 2:=by
    rw [show (2:ℝ)=((2:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]; nlinarith
   linarith
  by_cases ht:4< |t|
  ·have hat:Real.log (|t| /2+2)≤2* |t| ^(1/2:ℝ):=by
    have h1:Real.log (|t| /2+2)≤Real.log |t| :=Real.log_le_log (by positivity) (by linarith)
    have h2:Real.log |t| =2*Real.log (|t| ^(1/2:ℝ)):=by
     rw [Real.log_rpow (by linarith)]; ring
    have h3:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0< |t|) (1/2))
    linarith
   have hiO:tail t= |t| ^(-(3/2:ℝ)):=by
    dsimp only [tail]
    rcases lt_or_gt_of_ne (by intro h; rw [h,abs_zero] at ht; linarith:t≠0) with hbw | hD
    ·rw [abs_of_neg hbw] at ht ⊢
     rw [Set.indicator_of_notMem (by simp; linarith),
      Set.indicator_of_mem (Set.mem_Ioi.mpr ht),zero_add]
    ·rw [abs_of_pos hD] at ht ⊢
     rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht),
      Set.indicator_of_notMem (by simp; linarith),add_zero]
   have hbL: |t| ^(1/2:ℝ)/(t^2+1/4)≤ |t| ^(-(3/2:ℝ)):=by
    calc |t| ^(1/2:ℝ)/(t^2+1/4)
     ≤ |t| ^(1/2:ℝ)/ |t| ^2:=by gcongr; rw [sq_abs]; linarith
     _= |t| ^(-(3/2:ℝ)):=by
          rw [show |t| ^2= |t| ^(2:ℝ) by norm_cast,←Real.rpow_sub (by linarith)]
          norm_num
   rw [hiO]
   calc (Real.log (|t| /2+2)+19)/(t^2+1/4)
    ≤(2* |t| ^(1/2:ℝ)+21)/(t^2+1/4):=by gcongr; linarith
    _=21*((1:ℝ)/(t^2+1/4))+2*(|t| ^(1/2:ℝ)/(t^2+1/4)):=by ring
    _≤21*((1:ℝ)/(t^2+1/4))+2* |t| ^(-(3/2:ℝ)):=by gcongr
  ·push Not at ht
   have hiZ:0≤tail t:=
    add_nonneg (Set.indicator_nonneg (fun u hu=>Real.rpow_nonneg (by linarith [hu.out]) _) _)
     (Set.indicator_nonneg (fun u hu=>Real.rpow_nonneg (by linarith [hu.out]) _) _)
   have hat:Real.log (|t| /2+2)≤2:=
    (Real.log_le_log (by positivity) (by linarith)).trans ho0
   calc (Real.log (|t| /2+2)+19)/(t^2+1/4)
    ≤21/(t^2+1/4):=by gcongr; linarith
    _=21*((1:ℝ)/(t^2+1/4)):=by ring
    _≤21*((1:ℝ)/(t^2+1/4))+2*tail t:=by linarith
 have haH:=(hcB.const_mul 21).add (hbj.const_mul 2)
 have ha7:Integrable (fun t:ℝ=>(Real.log (|t| /2+2)+19)/(t^2+1/4)):=
  haH.mono'
   (((Continuous.log (by fun_prop) fun t=>by positivity).add continuous_const).div
    (by fun_prop) (fun t=>by positivity)).aestronglyMeasurable
   (Eventually.of_forall fun t=>by
    rw [Real.norm_of_nonneg (div_nonneg
     (by linarith [Real.log_nonneg (by linarith [abs_nonneg t]:(1:ℝ)≤ |t| /2+2)])
     (by positivity))]
    exact he6 t)
 refine ⟨ha7,?_⟩
 calc ∫ t:ℝ,(Real.log (|t| /2+2)+19)/(t^2+1/4)
  ≤∫ t:ℝ,(21*((1:ℝ)/(t^2+1/4))+2*tail t):=
       integral_mono ha7 haH he6
  _=21*(2*Real.pi)+2*2:=by
       rw [integral_add (hcB.const_mul 21) (hbj.const_mul 2),
        integral_const_mul,integral_const_mul,heU,hgM]
  _≤2*Real.pi*22:=by linarith [Real.two_le_pi]
private lemma QZ {ρ:ℂ} (hre:ρ.re=1/2) {a:ℝ}
 (him: |ρ.im-a| ≤1/2):
 ρ∈Metric.closedBall (2+(a:ℂ)*Complex.I) (8/5):=by
 rw [Metric.mem_closedBall,Complex.dist_eq]
 have hsq:‖ρ-(2+(a:ℂ)*Complex.I)‖^2≤(8/5:ℝ)^2:=by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have hr:(ρ-(2+(a:ℂ)*Complex.I)).re=-3/2:=by simp [hre]; ring
  have hi:(ρ-(2+(a:ℂ)*Complex.I)).im=ρ.im-a:=by simp
  rw [hr,hi]
  have h1:(ρ.im-a)^2≤(1/2:ℝ)^2:=by
   rw [←sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (ρ.im-a)]) him
  nlinarith
 exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
private lemma Qa6 (hRH:RiemannHypothesis):
 ∃ C:ℝ,1≤C∧∀ (a:ℝ) (F:Finset ℂ),(∀ ρ∈F, |ρ.im-a| ≤1)→
  ∑ ρ∈F,(Qa ρ:ℝ)≤C*Real.log (|a| +10):=by
 let C₀:ℝ:=∑ ρ∈(Qb 0 9).toFinset,(Qa ρ:ℝ)
 refine ⟨max 200 (C₀+1),le_trans (by norm_num) (le_max_left _ _),fun a F hF=>?_⟩
 have hbo:(1:ℝ)≤Real.log (|a| +10):=by
  rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg a])]; linarith [Real.exp_one_lt_d9,abs_nonneg a]
 by_cases ha:6≤ |a|
 ·let B₁:=(Qb (2+((a-1/2:ℝ):ℂ)*Complex.I) (8/5)).toFinset
  let B₂:=(Qb (2+(a:ℂ)*Complex.I) (8/5)).toFinset
  let B₃:=(Qb (2+((a+1/2:ℝ):ℂ)*Complex.I) (8/5)).toFinset
  have hQ:F.filter (fun ρ=>0<Qa ρ)⊆B₁∪B₂∪B₃:=fun ρ hρ=>by
   rcases Finset.mem_filter.mp hρ with ⟨hρF,hD⟩
   have hre:ρ.re=1/2:=Qk hRH ((Qi ρ).mp hD)
   have him:=abs_le.mp (hF ρ hρF)
   by_cases h1:ρ.im≤a-1/2
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr
     ⟨QZ hre (abs_le.mpr ⟨by linarith,by linarith⟩),hD⟩))
   ·by_cases h2:ρ.im≤a+1/2
    ·exact Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr
      ⟨QZ hre (abs_le.mpr ⟨by linarith,by linarith⟩),hD⟩))
    ·exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr
      ⟨QZ hre (abs_le.mpr ⟨by linarith,by linarith⟩),hD⟩)
  have hbi:∀ A B:Finset ℂ,
   ∑ ρ∈A∪B,(Qa ρ:ℝ)≤(∑ ρ∈A,(Qa ρ:ℝ))+∑ ρ∈B,(Qa ρ:ℝ):=fun A B=>by
   rw [←Finset.sum_union_inter]
   linarith [Finset.sum_nonneg (s:=A∩B) fun ρ _=>Nat.cast_nonneg (α:=ℝ) (Qa ρ)]
  have hrs:Real.log (20*(|a| +6))≤3*Real.log (|a| +10):=by
   have h1:Real.log (20*(|a| +6))=Real.log 20+Real.log (|a| +6):=
    Real.log_mul (by norm_num) (by linarith)
   have h20:Real.log 20≤2*Real.log (|a| +10):=by
    rw [show (2:ℝ)*Real.log (|a| +10)=Real.log ((|a| +10)^(2:ℕ)) by
     rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg a])
   have h6:Real.log (|a| +6)≤Real.log (|a| +10):=Real.log_le_log (by linarith) (by linarith)
   linarith
  have hB:∀ b:ℝ, |b-a| ≤1/2→
   ∑ ρ∈(Qb (2+(b:ℂ)*Complex.I) (8/5)).toFinset,
    (Qa ρ:ℝ)≤60*Real.log (|a| +10):=fun b hb=>by
   have hb5:5≤ |b| :=by
    have:=abs_sub_abs_le_abs_sub a b; rw [abs_sub_comm] at this; linarith
   have hba: |b| ≤ |a| +1:=by
    have:=abs_sub_abs_le_abs_sub b a; linarith
   refine (Qb2 hRH hb5).trans ?_
   have:=Real.log_le_log (by positivity) (by linarith : 20*(|b| +5)≤20*(|a| +6))
   linarith
  have hgx:∑ ρ∈F,(Qa ρ:ℝ)=∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ):=by
   symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ρ _ hnot=>?_
   have:Qa ρ=0:=by by_contra h; exact hnot (Finset.mem_filter.mpr ⟨‹_›,Nat.pos_of_ne_zero h⟩)
   simp [this]
  have hB1:=hB (a-1/2) (by norm_num)
  have hB2:=hB a (by norm_num)
  have hB3:=hB (a+1/2) (by norm_num)
  have hbK:∑ ρ∈F,(Qa ρ:ℝ)≤180*Real.log (|a| +10):=by
   rw [hgx]
   have hmy:∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)≤
    ∑ ρ∈B₁∪B₂∪B₃,(Qa ρ:ℝ):=
    Finset.sum_le_sum_of_subset_of_nonneg hQ fun _ _ _=>Nat.cast_nonneg (α:=ℝ) _
   have hgW:=hbi (B₁∪B₂) B₃
   have hrm:=hbi B₁ B₂
   linarith
  exact hbK.trans (mul_le_mul_of_nonneg_right ((by norm_num : (180 : ℝ)≤200).trans (le_max_left _ _))
   (by linarith))
 ·push Not at ha
  have hQ:F.filter (fun ρ=>0<Qa ρ)⊆(Qb 0 9).toFinset:=fun ρ hρ=>by
   rcases Finset.mem_filter.mp hρ with ⟨hρF,hD⟩
   have hre:ρ.re=1/2:=Qk hRH ((Qi ρ).mp hD)
   have him: |ρ.im| ≤7:=by
    have h1:=abs_sub_abs_le_abs_sub ρ.im a
    have h2:=hF ρ hρF
    linarith
   rw [Set.Finite.mem_toFinset]
   refine ⟨?_,hD⟩
   rw [Metric.mem_closedBall,dist_zero_right]
   have hbT:=Complex.norm_le_abs_re_add_abs_im ρ
   rw [hre,abs_of_pos (by norm_num : (0 : ℝ)<1/2)] at hbT
   linarith
  have hgx:∑ ρ∈F,(Qa ρ:ℝ)=∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ):=by
   symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ρ _ hnot=>?_
   have:Qa ρ=0:=by by_contra h; exact hnot (Finset.mem_filter.mpr ⟨‹_›,Nat.pos_of_ne_zero h⟩)
   simp [this]
  rw [hgx]
  have hle:∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)≤C₀:=
   Finset.sum_le_sum_of_subset_of_nonneg hQ fun _ _ _=>Nat.cast_nonneg (α:=ℝ) _
  have hrn:0≤C₀:=Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
  have hmX:C₀≤ max 200 (C₀+1):=le_trans (by linarith) (le_max_right _ _)
  nlinarith
private lemma QbE (hRH:RiemannHypothesis) {C₀:ℝ} (hC₀:1≤C₀)
 (hdw:∀ (a:ℝ) (F:Finset ℂ),(∀ ρ∈F, |ρ.im-a| ≤1)→
  ∑ ρ∈F,(Qa ρ:ℝ)≤C₀*Real.log (|a| +10))
 {k:ℕ} (hk:10≤k):
 ∃ T:ℝ,(k:ℝ)≤T∧T≤(k:ℝ)+1∧
  ∀ ρ:ℂ,xi ρ=0→1/(4*C₀*Real.log ((k:ℝ)+12))≤ |T-ρ.im| :=by
 have hki:(10:ℝ)≤(k:ℝ):=by exact_mod_cast hk
 let S:Finset ℂ:=(Qb 0 ((k:ℝ)+5)).toFinset.filter
  (fun ρ=>(k:ℝ)≤ρ.im∧ρ.im≤(k:ℝ)+1)
 have hqT:(S.card:ℝ)≤C₀*Real.log ((k:ℝ)+11):=by
  have hil:(S.card:ℝ)≤∑ ρ∈S,(Qa ρ:ℝ):=by
   rw [show (S.card:ℝ)=∑ _ρ∈S,(1:ℝ) by simp]
   exact Finset.sum_le_sum fun ρ hρ=>by
    exact_mod_cast ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hρ).1).2
  refine hil.trans ((hdw ((k:ℝ)+1/2) S fun ρ hρ=>?_).trans ?_)
  ·have hm:=(Finset.mem_filter.mp hρ).2; exact abs_le.mpr ⟨by linarith,by linarith⟩
  ·rw [abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith) (by linarith)) (by linarith)
 let M:ℕ:=S.card
 have hnS:∃ j∈Finset.range (M+1),∀ ρ∈S,
  ¬((k:ℝ)+(j:ℝ)/((M:ℝ)+1)≤ρ.im∧ρ.im<(k:ℝ)+((j:ℝ)+1)/((M:ℝ)+1)):=by
  by_contra hk7; push Not at hk7
  choose f hfS hfI using hk7
  let g:ℕ→ℂ:=fun j=>if h:j∈Finset.range (M+1) then f j h else 0
  have heG:Set.InjOn g (Finset.range (M+1):Set ℕ):=fun i hi j hj heq=>by
   have hi':i∈Finset.range (M+1):=Finset.mem_coe.mp hi
   have hj':j∈Finset.range (M+1):=Finset.mem_coe.mp hj
   have hi1:=hfI i hi'
   have hj1:=hfI j hj'
   simp only [g,dif_pos hi',dif_pos hj'] at heq
   rw [heq] at hi1
   have hW:(0:ℝ)<(M:ℝ)+1:=by positivity
   have h1:(i:ℝ)<(j:ℝ)+1:=(div_lt_div_iff_of_pos_right hW).mp (by linarith [hi1.1,hj1.2])
   have h2:(j:ℝ)<(i:ℝ)+1:=(div_lt_div_iff_of_pos_right hW).mp (by linarith [hj1.1,hi1.2])
   have h1':i<j+1:=by exact_mod_cast h1
   have h2':j< i+1:=by exact_mod_cast h2
   omega
  have hlt:=Finset.card_le_card_of_injOn g
   (fun i hi=>by simp only [g,dif_pos (Finset.mem_coe.mp hi)]; exact hfS i (Finset.mem_coe.mp hi)) heG
  rw [Finset.card_range] at hlt; omega
 obtain ⟨j,hmh,hiR⟩:=hnS
 have hju:j<M+1:=Finset.mem_range.mp hmh
 let T:ℝ:=(k:ℝ)+((j:ℝ)+1/2)/((M:ℝ)+1)
 have haJ:(0:ℝ)<(M:ℝ)+1:=by positivity
 have hdd:(k:ℝ)≤T:=by
  dsimp [T]; linarith [div_nonneg (by positivity : (0 : ℝ)≤(j : ℝ)+1/2) haJ.le]
 have hcY:T≤(k:ℝ)+1:=by
  dsimp [T]
  have hpC:(j:ℝ)+1≤(M:ℝ)+1:=by exact_mod_cast hju
  have:((j:ℝ)+1/2)/((M:ℝ)+1)≤1:=(div_le_one haJ).mpr (by linarith)
  linarith
 have hbo:(1:ℝ)≤Real.log ((k:ℝ)+12):=by
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
 have hl3:2*((M:ℝ)+1)≤4*C₀*Real.log ((k:ℝ)+12):=by
  have ho4:Real.log ((k:ℝ)+11)≤Real.log ((k:ℝ)+12):=
   Real.log_le_log (by linarith) (by linarith)
  dsimp [M]; nlinarith
 refine ⟨T,hdd,hcY,fun ρ hρ=>(one_div_le_one_div_of_le (by positivity) hl3).trans ?_⟩
 have hre:ρ.re=1/2:=Qk hRH hρ
 by_cases hhy:(k:ℝ)≤ρ.im∧ρ.im≤(k:ℝ)+1
 ·have hρS:ρ∈S:=Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨by
   rw [Metric.mem_closedBall,dist_zero_right]
   have:=Complex.norm_le_abs_re_add_abs_im ρ
   rw [hre,abs_of_pos (by norm_num : (0 : ℝ)<1/2),abs_of_nonneg (by linarith)] at this
   linarith,(Qi ρ).mpr hρ⟩,hhy⟩
  have hnot:=hiR ρ hρS
  by_cases hlt:ρ.im<(k:ℝ)+(j:ℝ)/((M:ℝ)+1)
  ·have hd:((j:ℝ)+1/2)/((M:ℝ)+1)-(j:ℝ)/((M:ℝ)+1)=
    1/(2*((M:ℝ)+1)):=by field_simp [haJ.ne']; ring
   exact (show 1/(2*((M:ℝ)+1))≤T-ρ.im by dsimp [T]; linarith).trans (le_abs_self _)
  ·push Not at hlt
   have hge:(k:ℝ)+((j:ℝ)+1)/((M:ℝ)+1)≤ρ.im:=by
    by_contra h; push Not at h; exact hnot ⟨hlt,h⟩
   have hd:((j:ℝ)+1)/((M:ℝ)+1)-((j:ℝ)+1/2)/((M:ℝ)+1)=
    1/(2*((M:ℝ)+1)):=by field_simp [haJ.ne']; ring
   rw [abs_sub_comm]
   exact (show 1/(2*((M:ℝ)+1))≤ρ.im-T by dsimp [T]; linarith).trans (le_abs_self _)
 ·have hTk:1/(2*((M:ℝ)+1))≤T-(k:ℝ):=by
   dsimp [T]; rw [add_sub_cancel_left,show 1/(2*((M:ℝ)+1))=(1/2)/((M:ℝ)+1) by
    field_simp [haJ.ne']]
   exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) j]) haJ.le
  have hpI:1/(2*((M:ℝ)+1))≤((k:ℝ)+1)-T:=by
   dsimp [T]
   have hpC:(j:ℝ)+1≤(M:ℝ)+1:=by exact_mod_cast hju
   rw [show ((k:ℝ)+1)-((k:ℝ)+((j:ℝ)+1/2)/((M:ℝ)+1))=
    (((M:ℝ)+1)-((j:ℝ)+1/2))/((M:ℝ)+1) by field_simp [haJ.ne']; ring,
    show 1/(2*((M:ℝ)+1))=(1/2)/((M:ℝ)+1) by field_simp [haJ.ne']]
   exact div_le_div_of_nonneg_right (by linarith) haJ.le
  by_cases hlt:ρ.im<(k:ℝ)
  ·exact (hTk.trans (by linarith)).trans (le_abs_self _)
  ·push Not at hlt
   have hgt:(k:ℝ)+1<ρ.im:=by by_contra h; push Not at h; exact hhy ⟨hlt,h⟩
   rw [abs_sub_comm]; exact (hpI.trans (by linarith)).trans (le_abs_self _)
private lemma QbA (hRH:RiemannHypothesis):
 ∃ C:ℝ,0<C∧∀ k:ℕ,10≤k→
  ∃ T:ℝ,(k:ℝ)≤T∧T≤(k:ℝ)+1∧
   (∀ ρ:ℂ,xi ρ=0→T≠ρ.im)∧
   ∀ σ∈Set.Icc (-1/2:ℝ) 2,
    ‖-deriv riemannZeta ((σ:ℂ)+(T:ℂ)*Complex.I)/
     riemannZeta ((σ:ℂ)+(T:ℂ)*Complex.I)‖≤
     C*(Real.log ((k:ℝ)+12))^2:=by
 obtain ⟨C₀,hC₀,hdw⟩:=Qa6 hRH
 have hlA:Summable (fun m:ℕ=>((m:ℝ)^(-(3/2:ℝ)))):=by
  refine (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ)<3/2)).congr fun m=>?_
  rw [Real.rpow_neg (Nat.cast_nonneg m)]
 let Cp:ℝ:=∑' m:ℕ,((m:ℝ)^(-(3/2:ℝ)))
 have hrl:0≤Cp:=tsum_nonneg fun m=>Real.rpow_nonneg (Nat.cast_nonneg m) _
 refine ⟨10*C₀^2+20*C₀*Cp+30,by positivity,fun k hk=>?_⟩
 have hki:(10:ℝ)≤(k:ℝ):=by exact_mod_cast hk
 obtain ⟨T,hdd,hcY,hic⟩:=QbE hRH hC₀ hdw hk
 have hbo:(1:ℝ)≤Real.log ((k:ℝ)+12):=by
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
 refine ⟨T,hdd,hcY,fun ρ hρ hEq=>?_,fun σ hσ=>?_⟩
 ·have hg:=hic ρ hρ
  rw [hEq,sub_self,abs_zero] at hg
  linarith [show (0:ℝ)<1/(4*C₀*Real.log ((k:ℝ)+12)) by positivity]
 let s:ℂ:=(σ:ℂ)+(T:ℂ)*Complex.I
 let s₂:ℂ:=(2:ℂ)+(T:ℂ)*Complex.I
 have hjs:xi s≠0:=fun h=>by
  have hg:=hic s h; have:s.im=T:=by simp [s]
  rw [this,sub_self,abs_zero] at hg
  linarith [show (0:ℝ)<1/(4*C₀*Real.log ((k:ℝ)+12)) by positivity]
 have hlH:xi s₂≠0:=QaU (by simp [s₂])
 have hja:deriv xi s/xi s-deriv xi s₂/xi s₂=
  ∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ)):=by
  rw [QaI hjs,QaI hlH,add_sub_add_left_eq_sub,
   ←(Qaa s).tsum_sub (Qaa s₂)]
  exact tsum_congr fun ρ=>by ring
 have hdc:∀ F:Finset ℂ,
  ∑ ρ∈F,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
   (10*C₀^2+20*C₀*Cp)*(Real.log ((k:ℝ)+12))^2:=fun F=>by
  let F0:=F.filter (fun ρ=> |ρ.im-T| ≤1)
  let F1:=F.filter (fun ρ=>1< |ρ.im-T|)
  have hsp:∑ ρ∈F,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖=
   (∑ ρ∈F0,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖)+
   ∑ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖:=by
   rw [←Finset.sum_filter_add_sum_filter_not F (fun ρ=> |ρ.im-T| ≤1)]
   congr 2; ext ρ; simp [F1]
  rw [hsp]
  have hF0:∑ ρ∈F0,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
   10*C₀^2*(Real.log ((k:ℝ)+12))^2:=by
   calc ∑ ρ∈F0,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖
    ≤∑ ρ∈F0,(Qa ρ:ℝ)*(5*C₀*Real.log ((k:ℝ)+12)):=Finset.sum_le_sum fun ρ _=>by
         by_cases hm:Qa ρ=0
         ·simp [hm]
         ·have hbb:=(Qi ρ).mp (Nat.pos_of_ne_zero hm)
          have hre:=Qk hRH hbb
          have hns:1/(4*C₀*Real.log ((k:ℝ)+12))≤‖s-ρ‖:=
           (hic ρ hbb).trans ((by simp [s] : (s-ρ).im=T-ρ.im)▸Complex.abs_im_le_norm _)
          have hr5:(3/2:ℝ)≤‖s₂-ρ‖:=by
           have hfK:(s₂-ρ).re=3/2:=by simp [s₂,hre]; ring
           exact hfK▸Complex.re_le_norm (s₂-ρ)
          rw [norm_mul,Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Nat.cast_nonneg _)
          have h1:‖(1:ℂ)/(s-ρ)‖≤4*C₀*Real.log ((k:ℝ)+12):=by
           rw [norm_div,norm_one]; simpa using one_div_le_one_div_of_le (by positivity) hns
          have h2:‖(1:ℂ)/(s₂-ρ)‖≤1:=by
           rw [norm_div,norm_one]; exact div_le_one_of_le₀ (by linarith) (by linarith)
          nlinarith
    _=(∑ ρ∈F0,(Qa ρ:ℝ))*(5*C₀*Real.log ((k:ℝ)+12)):=by rw [Finset.sum_mul]
    _≤(C₀*Real.log (|T| +10))*(5*C₀*Real.log ((k:ℝ)+12)):=by
         gcongr; exact hdw T F0 fun ρ hρ=>(Finset.mem_filter.mp hρ).2
    _≤(C₀*Real.log ((k:ℝ)+12))*(5*C₀*Real.log ((k:ℝ)+12)):=by
         rw [abs_of_pos (by linarith)]
         refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by linarith) (by linarith)) (by linarith)) (by positivity)
    _≤10*C₀^2*(Real.log ((k:ℝ)+12))^2:=by nlinarith [sq_nonneg (Real.log ((k:ℝ)+12))]
  have hF1:∑ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
   20*C₀*Cp*(Real.log ((k:ℝ)+12))^2:=by
   obtain ⟨N,hN⟩:∃ N:ℕ,∀ ρ∈F1,⌊|ρ.im-T|⌋₊<N:=by
    by_cases hne:F1.Nonempty
    ·exact ⟨F1.sup' hne (fun ρ=>⌊|ρ.im-T|⌋₊)+1,
      fun ρ hρ=>Nat.lt_succ_of_le (Finset.le_sup' (f:=fun ρ=>⌊|ρ.im-T|⌋₊) hρ)⟩
    ·rw [Finset.not_nonempty_iff_eq_empty] at hne; exact ⟨1,by simp [hne]⟩
   have haI:F1=(Finset.Ico 1 N).biUnion (fun m=>F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m)):=by
    ext ρ; simp only [Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_filter]
    exact ⟨fun h=>⟨⌊|ρ.im-T|⌋₊,⟨Nat.le_floor (by exact_mod_cast (Finset.mem_filter.mp h).2.le),hN ρ h⟩,h,rfl⟩,
     fun ⟨_,_,h,_⟩=>h⟩
   have hc6:Set.PairwiseDisjoint (Finset.Ico 1 N:Set ℕ)
    (fun m=>F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m)):=fun m₁ _ m₂ _ hne=>by
    rw [Function.onFun,Finset.disjoint_left]
    intro ρ h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
   have hhq:∀ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
    (5/2:ℝ)*(Qa ρ:ℝ)/(ρ.im-T)^2:=fun ρ hρ=>by
    have hgt:1< |ρ.im-T| :=(Finset.mem_filter.mp hρ).2
    have hnU:s-ρ≠0:=fun h=>by
     have him:=congrArg Complex.im h; simp [s] at him
     have:ρ.im=T:=by linarith
     rw [this,sub_self,abs_zero] at hgt; linarith
    have hl8:s₂-ρ≠0:=fun h=>by
     have him:=congrArg Complex.im h; simp [s₂] at him
     have:ρ.im=T:=by linarith
     rw [this,sub_self,abs_zero] at hgt; linarith
    have hac:1/(s-ρ)-1/(s₂-ρ)=(2-(σ:ℂ))/((s-ρ)*(s₂-ρ)):=by
     field_simp [hnU,hl8]; dsimp [s,s₂]; ring
    rw [hac,norm_mul,norm_div,norm_mul,Complex.norm_natCast]
    have haG:‖(2:ℂ)-(σ:ℂ)‖≤5/2:=by
     rw [show (2:ℂ)-(σ:ℂ)=((2-σ:ℝ):ℂ) by push_cast; ring,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hσ.2])]; linarith [hσ.1]
    have hd1: |ρ.im-T| ≤‖s-ρ‖:=by
     have:=Complex.abs_im_le_norm (s-ρ); rw [show (s-ρ).im=-(ρ.im-T) by simp [s],abs_neg] at this; exact this
    have hd2: |ρ.im-T| ≤‖s₂-ρ‖:=by
     have:=Complex.abs_im_le_norm (s₂-ρ); rw [show (s₂-ρ).im=-(ρ.im-T) by simp [s₂],abs_neg] at this; exact this
    have had:(ρ.im-T)^2≤‖s-ρ‖*‖s₂-ρ‖:=by
     rw [←sq_abs,sq]; exact mul_le_mul hd1 hd2 (by linarith) (norm_nonneg _)
    have hcs:0<(ρ.im-T)^2:=by rw [←sq_abs]; exact sq_pos_of_pos (by linarith)
    calc (Qa ρ:ℝ)*(‖(2:ℂ)-(σ:ℂ)‖/(‖s-ρ‖*‖s₂-ρ‖))
     ≤(Qa ρ:ℝ)*((5/2:ℝ)/(ρ.im-T)^2):=by
          refine mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) haG hcs had)
           (Nat.cast_nonneg _)
     _=(5/2:ℝ)*(Qa ρ:ℝ)/(ρ.im-T)^2:=by ring
   have hi5:∀ m∈Finset.Ico 1 N,
    ∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),
     ‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
     20*C₀*Real.log ((k:ℝ)+12)*((m:ℝ)^(-(3/2:ℝ))):=fun m hm=>by
    have hm1:1≤ m:=(Finset.mem_Ico.mp hm).1
    have haL:(0:ℝ)<(m:ℝ):=Nat.cast_pos.mpr hm1
    have hmJ:(1:ℝ)≤(m:ℝ):=by exact_mod_cast hm1
    let A:=F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m∧0≤ρ.im-T)
    let B:=F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m∧ρ.im-T<0)
    have hAB:F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m)=A∪B:=by
     ext ρ; simp only [A,B,Finset.mem_union,Finset.mem_filter]
     exact ⟨fun ⟨h1,h2⟩=>by rcases le_or_gt 0 (ρ.im-T) with h | h<;>tauto,
      fun h=>by rcases h with ⟨h1,h2,_⟩ | ⟨h1,h2,_⟩<;>exact ⟨h1,h2⟩⟩
    have hkw:Disjoint A B:=Finset.disjoint_left.mpr fun ρ hA hB=>by
     linarith [(Finset.mem_filter.mp hA).2.2,(Finset.mem_filter.mp hB).2.2]
    have hA:=hdw (T+(m:ℝ)+1/2) A fun ρ hρ=>by
     have ⟨hfl,hnn⟩:=(Finset.mem_filter.mp hρ).2
     have h1:(m:ℝ)≤ρ.im-T:=by
      have:=Nat.floor_le (abs_nonneg (ρ.im-T)); rwa [hfl,abs_of_nonneg hnn] at this
     have h2:ρ.im-T<(m:ℝ)+1:=by
      have:=Nat.lt_floor_add_one |ρ.im-T|; rwa [hfl,abs_of_nonneg hnn] at this
     exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hB:=hdw (T-(m:ℝ)-1/2) B fun ρ hρ=>by
     have ⟨hfl,hbw⟩:=(Finset.mem_filter.mp hρ).2
     have h1:(m:ℝ)≤-(ρ.im-T):=by
      have:=Nat.floor_le (abs_nonneg (ρ.im-T)); rwa [hfl,abs_of_neg hbw] at this
     have h2:-(ρ.im-T)<(m:ℝ)+1:=by
      have:=Nat.lt_floor_add_one |ρ.im-T|; rwa [hfl,abs_of_neg hbw] at this
     exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hrb:Real.log ((k:ℝ)+(m:ℝ)+12)≤4*Real.log ((k:ℝ)+12)*(m:ℝ)^(1/2:ℝ):=by
     have h1:Real.log ((k:ℝ)+(m:ℝ)+12)≤Real.log ((k:ℝ)+12)+Real.log ((m:ℝ)+1):=by
      rw [←Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) (by nlinarith)
     have h2:Real.log ((m:ℝ)+1)≤2*(m:ℝ)^(1/2:ℝ):=by
      have ha:=Real.log_le_log (by linarith) (by linarith : (m : ℝ)+1≤2*(m:ℝ))
      have hb:Real.log (2*(m:ℝ))=Real.log 2+2*Real.log ((m:ℝ)^(1/2:ℝ)):=by
       rw [Real.log_mul (by norm_num) haL.ne',Real.log_rpow haL]; ring
      have hc:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos haL (1/2))
      have hd:Real.log 2≤1:=by
       rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
      linarith
     have hs1:(1:ℝ)≤(m:ℝ)^(1/2:ℝ):=Real.one_le_rpow hmJ (by norm_num)
     nlinarith
    have hqQ:∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),(Qa ρ:ℝ)≤
     8*C₀*Real.log ((k:ℝ)+12)*(m:ℝ)^(1/2:ℝ):=by
     rw [hAB,Finset.sum_union hkw]
     have h1: |T+(m:ℝ)+1/2| +10≤(k:ℝ)+(m:ℝ)+12:=by
      rw [abs_of_pos (by linarith)]; linarith
     have h2: |T-(m:ℝ)-1/2| +10≤(k:ℝ)+(m:ℝ)+12:=by
      have: |T-(m:ℝ)-1/2| ≤T+(m:ℝ)+1/2:=by
       rw [abs_le]; constructor<;>linarith
      linarith
     have hl1:=Real.log_le_log (by linarith [abs_nonneg (T+(m:ℝ)+1/2)]) h1
     have hl2:=Real.log_le_log (by linarith [abs_nonneg (T-(m:ℝ)-1/2)]) h2
     nlinarith
    calc ∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),
          ‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖
     ≤∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),(5/2:ℝ)*(Qa ρ:ℝ)/(m:ℝ)^2:=
          Finset.sum_le_sum fun ρ hρ=>(hhq ρ (Finset.mem_filter.mp hρ).1).trans (by
           have hfl:⌊|ρ.im-T|⌋₊=m:=(Finset.mem_filter.mp hρ).2
           have hqu:(m:ℝ)≤ |ρ.im-T| :=hfl▸Nat.floor_le (abs_nonneg _)
           have hsq:(m:ℝ)^2≤(ρ.im-T)^2:=by
            rw [←sq_abs (ρ.im-T)]
            exact sq_le_sq' (by linarith) hqu
           exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
     _=(5/2:ℝ)*(∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),(Qa ρ:ℝ))/(m:ℝ)^2:=by
          rw [Finset.mul_sum,Finset.sum_div]
     _≤(5/2:ℝ)*(8*C₀*Real.log ((k:ℝ)+12)*(m:ℝ)^(1/2:ℝ))/(m:ℝ)^2:=by
          gcongr
     _=20*C₀*Real.log ((k:ℝ)+12)*((m:ℝ)^(-(3/2:ℝ))):=by
          rw [show (m:ℝ)^2=(m:ℝ)^(2:ℝ) by norm_cast]
          have haj:(m:ℝ)^(1/2:ℝ)/(m:ℝ)^(2:ℝ)=(m:ℝ)^(-(3/2:ℝ)):=by
           rw [←Real.rpow_sub haL]; norm_num
          rw [←haj]; ring
   calc ∑ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖
    =∑ m∈Finset.Ico 1 N,∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),
         ‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖:=by
         conv_lhs=>rw [haI]
         exact Finset.sum_biUnion hc6
    _≤∑ m∈Finset.Ico 1 N,20*C₀*Real.log ((k:ℝ)+12)*((m:ℝ)^(-(3/2:ℝ))):=
         Finset.sum_le_sum hi5
    _=20*C₀*Real.log ((k:ℝ)+12)*∑ m∈Finset.Ico 1 N,((m:ℝ)^(-(3/2:ℝ))):=by
         rw [Finset.mul_sum]
    _≤20*C₀*Real.log ((k:ℝ)+12)*Cp:=by
         refine mul_le_mul_of_nonneg_left (hlA.sum_le_tsum _ fun m _=>
          Real.rpow_nonneg (Nat.cast_nonneg m) _) (by positivity)
    _≤20*C₀*Cp*(Real.log ((k:ℝ)+12))^2:=by
         have hmN:Real.log ((k:ℝ)+12)≤(Real.log ((k:ℝ)+12))^2:=by nlinarith
         have hlB:0≤20*C₀*Cp:=by positivity
         calc 20*C₀*Real.log ((k:ℝ)+12)*Cp
          =20*C₀*Cp*Real.log ((k:ℝ)+12):=by ring
          _≤20*C₀*Cp*(Real.log ((k:ℝ)+12))^2:=
               mul_le_mul_of_nonneg_left hmN hlB
  linarith
 have hby:Summable (fun ρ:ℂ=>‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖):=
  summable_of_sum_le (fun _=>norm_nonneg _) hdc
 have hnD:‖deriv xi s/xi s-deriv xi s₂/xi s₂‖≤
  (10*C₀^2+20*C₀*Cp)*(Real.log ((k:ℝ)+12))^2:=by
  rw [hja]
  exact (norm_tsum_le_tsum_norm hby).trans (hby.tsum_le_of_sum_le hdc)
 have hs0:s≠0:=fun h=>by have:=congrArg Complex.im h; simp [s] at this; linarith
 have hs1:s≠1:=fun h=>by have:=congrArg Complex.im h; simp [s] at this; linarith
 have hpK:s₂≠0:=fun h=>by have:=congrArg Complex.im h; simp [s₂] at this; linarith
 have hpJ:s₂≠1:=fun h=>by have:=congrArg Complex.im h; simp [s₂] at this; linarith
 have hGs:∀ m:ℕ,s/2≠-(m:ℂ):=fun m h=>by
  have:=congrArg Complex.im h; simp [s] at this; linarith
 have hp7:∀ m:ℕ,s₂/2≠-(m:ℂ):=fun m h=>by
  have:=congrArg Complex.im h; simp [s₂] at this; linarith
 have hiL:riemannZeta s≠0:=fun h=>by
  have hGR:Complex.Gammaℝ s≠0:=by
   rw [Complex.Gammaℝ_def]
   exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
    (Complex.Gamma_ne_zero hGs)
  have:=Qq hs0 hs1 hGR
  rw [h,mul_zero] at this; exact hjs this
 have hqd:-deriv riemannZeta s/riemannZeta s=
  -(deriv xi s/xi s-deriv xi s₂/xi s₂)+(-deriv riemannZeta s₂/riemannZeta s₂)+
   (1/s+1/(s-1)-1/s₂-1/(s₂-1))+
   (Complex.digamma (s/2)-Complex.digamma (s₂/2))/2:=by
  have h1:=QL hs0 hs1 hGs hiL
  have h2:=QL hpK hpJ hp7 (riemannZeta_ne_zero_of_one_le_re (by simp [s₂]))
  rw [neg_div,neg_div]
  linear_combination h1-h2
 have hcv:∀ w:ℂ,w.im=T→‖(1:ℂ)/w‖≤1:=fun w hw=>by
  rw [norm_div,norm_one]
  exact div_le_one_of_le₀ (by have:=Complex.abs_im_le_norm w; rw [hw,abs_of_pos (by linarith)] at this; linarith) (norm_nonneg _)
 have hsa:‖1/s+1/(s-1)-1/s₂-1/(s₂-1)‖≤4:=by
  have h1:=hcv s (by simp [s])
  have h2:=hcv (s-1) (by simp [s])
  have h3:=hcv s₂ (by simp [s₂])
  have h4:=hcv (s₂-1) (by simp [s₂])
  have ht1:=norm_sub_le (1/s+1/(s-1)-1/s₂) (1/(s₂-1))
  have ht2:=norm_sub_le (1/s+1/(s-1)) (1/s₂)
  have ht3:=norm_add_le (1/s) (1/(s-1))
  linarith
 have hqs:‖(Complex.digamma (s/2)-Complex.digamma (s₂/2))/2‖≤
  Real.log ((k:ℝ)+12)+10:=by
  have haA:Complex.digamma (s/2)=Complex.digamma (s/2+1)-(s/2)⁻¹:=by
   linear_combination -(Complex.digamma_apply_add_one (s/2) hGs)
  have hru:‖(s/2)⁻¹‖≤1:=by
   rw [norm_inv]
   exact inv_le_one_of_one_le₀ (by
    have:=Complex.abs_im_le_norm (s/2)
    rw [show (s/2).im=T/2 by simp [s],abs_of_pos (by linarith)] at this; linarith)
  have hsd:‖Complex.digamma (s/2+1)‖≤Real.log (T/2+2)+9:=by
   have him: |(s/2+1).im| =T/2:=by
    rw [show (s/2+1).im=T/2 by simp [s],abs_of_pos (by linarith)]
   have h:=QT (w:=s/2+1) (by simp [s]; linarith [hσ.1])
    (by simp [s]; linarith [hσ.2])
   rwa [him] at h
  have hrT:‖Complex.digamma (s₂/2)‖≤Real.log (T/2+2)+9:=by
   have him: |(s₂/2).im| =T/2:=by
    rw [show (s₂/2).im=T/2 by simp [s₂],abs_of_pos (by linarith)]
   have h:=QT (w:=s₂/2) (by simp [s₂]; norm_num) (by simp [s₂])
   rwa [him] at h
  have hrL:=Real.log_le_log (by linarith) (by linarith : T/2+2≤(k:ℝ)+12)
  rw [norm_div,Complex.norm_ofNat,haA]
  have ht:=(norm_sub_le (Complex.digamma (s/2+1)-(s/2)⁻¹) (Complex.digamma (s₂/2))).trans
   (add_le_add_left (norm_sub_le _ _) _)
  linarith
 have hrx:=QV (s:=s₂) (by simp [s₂]; norm_num)
 change ‖-deriv riemannZeta s/riemannZeta s‖≤_
 rw [hqd]
 have ht1:=norm_add_le (-(deriv xi s/xi s-deriv xi s₂/xi s₂)+
  (-deriv riemannZeta s₂/riemannZeta s₂)+(1/s+1/(s-1)-1/s₂-1/(s₂-1)))
  ((Complex.digamma (s/2)-Complex.digamma (s₂/2))/2)
 have ht2:=norm_add_le (-(deriv xi s/xi s-deriv xi s₂/xi s₂)+
  (-deriv riemannZeta s₂/riemannZeta s₂)) (1/s+1/(s-1)-1/s₂-1/(s₂-1))
 have ht3:=norm_add_le (-(deriv xi s/xi s-deriv xi s₂/xi s₂)) (-deriv riemannZeta s₂/riemannZeta s₂)
 rw [norm_neg] at ht3
 nlinarith [sq_nonneg (Real.log ((k:ℝ)+12))]
private noncomputable def Qn (f:ℂ→ℂ) (a b c d:ℝ):ℂ:=
 (∫ x:ℝ in a..b,f ((x:ℂ)+(c:ℂ)*Complex.I))-
 (∫ x:ℝ in a..b,f ((x:ℂ)+(d:ℂ)*Complex.I))+
 Complex.I*(∫ y:ℝ in c..d,f ((b:ℂ)+(y:ℂ)*Complex.I))-
 Complex.I*(∫ y:ℝ in c..d,f ((a:ℂ)+(y:ℂ)*Complex.I))
private lemma QaE {f:ℂ→ℂ} {a b c d:ℝ}
 (hf:DifferentiableOn ℂ f (Set.uIcc a b×ℂ Set.uIcc c d)):
 Qn f a b c d=0:=by
 have h:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
  ((a:ℂ)+(c:ℂ)*Complex.I) ((b:ℂ)+(d:ℂ)*Complex.I) (by simpa using hf)
 simpa [Qn,smul_eq_mul] using h
private lemma QbX {a b c d:ℝ} {p:ℂ}
 (hre:p.re∈Set.Ioo a b) (him:p.im∈Set.Ioo c d):
 Qn (fun s:ℂ=>1/(s-p)) a b c d=2*Real.pi*Complex.I:=by
 let u₁:ℝ:=a-p.re
 let u₂:ℝ:=b-p.re
 let v₁:ℝ:=c-p.im
 let v₂:ℝ:=d-p.im
 have hu₁:u₁<0:=sub_neg.mpr hre.1
 have hu₂:0<u₂:=sub_pos.mpr hre.2
 have hv₁:v₁<0:=sub_neg.mpr him.1
 have hv₂:0<v₂:=sub_pos.mpr him.2
 have haA:Qn (fun s:ℂ=>1/(s-p)) a b c d=
  Qn (fun s:ℂ=>1/s) u₁ u₂ v₁ v₂:=by
  have hp:p=(p.re:ℂ)+(p.im:ℂ)*Complex.I:=(Complex.re_add_im p).symm
  have h1:∀ (y:ℝ),∫ x:ℝ in a..b,(1:ℂ)/((x:ℂ)+(y:ℂ)*Complex.I-p)=
   ∫ x:ℝ in u₁..u₂,(1:ℂ)/((x:ℂ)+((y-p.im:ℝ):ℂ)*Complex.I):=fun y=>by
   rw [←intervalIntegral.integral_comp_sub_right
    (fun x:ℝ=>(1:ℂ)/((x:ℂ)+((y-p.im:ℝ):ℂ)*Complex.I)) p.re]
   refine intervalIntegral.integral_congr fun x _=>?_
   congr 1; conv_lhs=>rw [hp]
   push_cast; ring
  have h2:∀ (x:ℝ),∫ y:ℝ in c..d,(1:ℂ)/((x:ℂ)+(y:ℂ)*Complex.I-p)=
   ∫ y:ℝ in v₁..v₂,(1:ℂ)/(((x-p.re:ℝ):ℂ)+(y:ℂ)*Complex.I):=fun x=>by
   rw [←intervalIntegral.integral_comp_sub_right
    (fun y:ℝ=>(1:ℂ)/(((x-p.re:ℝ):ℂ)+(y:ℂ)*Complex.I)) p.im]
   refine intervalIntegral.integral_congr fun y _=>?_
   congr 1; conv_lhs=>rw [hp]
   push_cast; ring
  simp only [Qn,h1,h2]
  rfl
 rw [haA,Qn]
 have hgU:∀ (v:ℝ),v≠0→
  ∫ x:ℝ in u₁..u₂,(1:ℂ)/((x:ℂ)+(v:ℂ)*Complex.I)=
   Complex.log ((u₂:ℂ)+(v:ℂ)*Complex.I)-Complex.log ((u₁:ℂ)+(v:ℂ)*Complex.I):=by
  intro v hv
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
   (f:=fun x:ℝ=>Complex.log ((x:ℂ)+(v:ℂ)*Complex.I)) (fun x _=>?_) ?_
  ·have haP:HasDerivAt (fun t:ℝ=>(t:ℂ)+(v:ℂ)*Complex.I) 1 x:=by
    simpa using Complex.ofRealCLM.hasDerivAt.add_const ((v:ℂ)*Complex.I)
   have hcU:((x:ℂ)+(v:ℂ)*Complex.I)∈Complex.slitPlane:=Or.inr (by simp [hv])
   have hag:=((Complex.hasDerivAt_log hcU).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x haP
   simpa [Function.comp_def,one_div] using hag
  ·exact (Continuous.continuousOn (by
    refine continuous_const.div (by fun_prop) fun x h=>hv ?_
    have:=congrArg Complex.im h; simp at this; exact this)).intervalIntegrable
 have hlF:Complex.I*∫ y:ℝ in v₁..v₂,(1:ℂ)/((u₂:ℂ)+(y:ℂ)*Complex.I)=
  Complex.log ((u₂:ℂ)+(v₂:ℂ)*Complex.I)-Complex.log ((u₂:ℂ)+(v₁:ℂ)*Complex.I):=by
  rw [←intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
   (f:=fun y:ℝ=>Complex.log ((u₂:ℂ)+(y:ℂ)*Complex.I)) (fun y _=>?_) ?_
  ·have haP:HasDerivAt (fun t:ℝ=>(u₂:ℂ)+(t:ℂ)*Complex.I) Complex.I y:=by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (u₂:ℂ)
   have hcU:((u₂:ℂ)+(y:ℂ)*Complex.I)∈Complex.slitPlane:=Or.inl (by simp [hu₂])
   have hag:=((Complex.hasDerivAt_log hcU).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y haP
   simpa [Function.comp_def,mul_one_div,mul_comm] using hag
  ·exact (Continuous.continuousOn (continuous_const.mul (continuous_const.div (by fun_prop) fun y h=>by
    have:=congrArg Complex.re h; simp at this; linarith))).intervalIntegrable
 have hoE:Complex.I*∫ y:ℝ in v₁..v₂,(1:ℂ)/((u₁:ℂ)+(y:ℂ)*Complex.I)=
  Complex.log (-((u₁:ℂ)+(v₂:ℂ)*Complex.I))-Complex.log (-((u₁:ℂ)+(v₁:ℂ)*Complex.I)):=by
  rw [←intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
   (f:=fun y:ℝ=>Complex.log (-((u₁:ℂ)+(y:ℂ)*Complex.I))) (fun y _=>?_) ?_
  ·have haP:HasDerivAt (fun t:ℝ=>-((u₁:ℂ)+(t:ℂ)*Complex.I)) (-Complex.I) y:=by
    simpa using ((Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (u₁:ℂ)).fun_neg
   have hcU:-((u₁:ℂ)+(y:ℂ)*Complex.I)∈Complex.slitPlane:=Or.inl (by simp; linarith)
   have hag:=((Complex.hasDerivAt_log hcU).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y haP
   exact hag.congr_deriv (by
    change (-Complex.I)•(-(↑u₁+↑y*Complex.I))⁻¹=_
    rw [smul_eq_mul,inv_neg,neg_mul_neg,one_div])
  ·exact (Continuous.continuousOn (continuous_const.mul (continuous_const.div (by fun_prop) fun y h=>by
    have:=congrArg Complex.re h; simp at this; linarith))).intervalIntegrable
 rw [hgU v₁ hv₁.ne,hgU v₂ hv₂.ne',hlF,hoE]
 have he0:∀ w:ℂ,0<w.im→ Complex.log w-Complex.log (-w)=Real.pi*Complex.I:=by
  intro w hw
  rw [Complex.log,Complex.log,norm_neg,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]
  push_cast; ring
 have heX:∀ w:ℂ,w.im<0→ Complex.log w-Complex.log (-w)=-(Real.pi*Complex.I):=by
  intro w hw
  rw [Complex.log,Complex.log,norm_neg,Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]
  push_cast; ring
 have h1:=he0 ((u₁:ℂ)+(v₂:ℂ)*Complex.I) (by simp [hv₂])
 have h2:=heX ((u₁:ℂ)+(v₁:ℂ)*Complex.I) (by simp [hv₁])
 linear_combination h1-h2
private lemma Qak {f:ℂ→ℂ} {a b c d:ℝ}
 (hab:a<b) (hcd:c<d) (P:Finset ℂ) (res:ℂ→ℂ)
 (hP:∀ p∈P,p.re∈Set.Ioo a b∧p.im∈Set.Ioo c d)
 (hac:DifferentiableOn ℂ f ((Set.Icc a b×ℂ Set.Icc c d) \ (P:Set ℂ)))
 (hed:∀ p∈P,∃ L:ℂ,Tendsto (fun s:ℂ=>f s-res p/(s-p)) (𝓝[≠] p) (𝓝 L)):
 Qn f a b c d=2*Real.pi*Complex.I*∑ p∈P,res p:=by
 let g:ℂ→ℂ:=fun s=>f s-∑ p∈P,res p/(s-p)
 have hnj:∀ p∈P,∃ L:ℂ,Tendsto g (𝓝[≠] p) (𝓝 L):=by
  intro p hp
  obtain ⟨L₀,hL₀⟩:=hed p hp
  let other:ℂ→ℂ:=fun s=>∑ q∈P.erase p,res q/(s-q)
  have hak:ContinuousAt other p:=
   (DifferentiableAt.fun_sum fun q hq=>
    (differentiableAt_const _).div (differentiableAt_id.sub_const q)
     (sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm)).continuousAt
  refine ⟨L₀-other p,?_⟩
  refine (hL₀.sub (hak.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  dsimp only [g,other]
  rw [←Finset.add_sum_erase _ _ hp]
  ring
 let g_ext:ℂ→ℂ:=fun s=>if s∈P then limUnder (𝓝[≠] s) g else g s
 have hcC:DifferentiableOn ℂ g ((Set.Icc a b×ℂ Set.Icc c d) \ (P:Set ℂ)):=by
  refine hac.sub ?_
  refine DifferentiableOn.fun_sum fun p hp=>?_
  refine (differentiableOn_const _).div (differentiableOn_id.sub_const p) fun s hs h0=>?_
  exact hs.2 (Finset.mem_coe.mpr (sub_eq_zero.mp h0▸hp))
 have hnE:DifferentiableOn ℂ g_ext (Set.Icc a b×ℂ Set.Icc c d):=by
  intro s hs
  by_cases hsP:s∈P
  ·obtain ⟨L,hL⟩:=hnj s hsP
   have hnG:IsOpen ((Set.Ioo a b×ℂ Set.Ioo c d) \ ((P.erase s:Finset ℂ):Set ℂ)):=
    (isOpen_Ioo.reProdIm isOpen_Ioo).sdiff (Finset.finite_toSet _).isClosed
   have hl5:s∈(Set.Ioo a b×ℂ Set.Ioo c d) \ ((P.erase s:Finset ℂ):Set ℂ):=
    ⟨hP s hsP,by simp⟩
   have hjA:(Set.Ioo a b×ℂ Set.Ioo c d) \ ((P.erase s:Finset ℂ):Set ℂ)∈𝓝 s:=
    hnG.mem_nhds hl5
   have heP:∀ᶠ u in 𝓝[≠] s,DifferentiableAt ℂ g_ext u:=by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hjA] with u hu hne
    have hdC:u∉P:=fun h=>hu.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne,h⟩))
    have hhu:u∈(Set.Ioo a b×ℂ Set.Ioo c d) \ (P:Set ℂ):=⟨hu.1,hdC⟩
    have hhn:IsOpen ((Set.Ioo a b×ℂ Set.Ioo c d) \ (P:Set ℂ)):=
     (isOpen_Ioo.reProdIm isOpen_Ioo).sdiff (Finset.finite_toSet P).isClosed
    have hQ:(Set.Ioo a b×ℂ Set.Ioo c d) \ (P:Set ℂ)⊆(Set.Icc a b×ℂ Set.Icc c d) \ (P:Set ℂ):=
     fun z hz=>⟨⟨Set.Ioo_subset_Icc_self hz.1.1,Set.Ioo_subset_Icc_self hz.1.2⟩,hz.2⟩
    have hgd:DifferentiableAt ℂ g u:=
     (hcC.mono hQ).differentiableAt (hhn.mem_nhds hhu)
    refine hgd.congr_of_eventuallyEq ?_
    filter_upwards [hhn.mem_nhds hhu] with v hv
    simp [g_ext,show v∉P from hv.2]
   have hjN:ContinuousAt g_ext s:=by
    rw [continuousAt_iff_punctured_nhds]
    have hbY:g_ext s=L:=by simp [g_ext,hsP,hL.limUnder_eq]
    rw [hbY]
    refine hL.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hjA,self_mem_nhdsWithin] with u hu hne
    have hdC:u∉P:=fun h=>hu.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne,h⟩))
    simp [g_ext,hdC]
   exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    heP hjN).differentiableAt.differentiableWithinAt
  ·have heZ:IsOpen ((P:Set ℂ)ᶜ):=(Finset.finite_toSet P).isClosed.isOpen_compl
   have hcZ:(P:Set ℂ)ᶜ∈𝓝 s:=heZ.mem_nhds hsP
   have hev:g_ext=ᶠ[𝓝 s] g:=by
    filter_upwards [hcZ] with u hu
    simp [g_ext,show u∉P from hu]
   have hia:DifferentiableWithinAt ℂ g (Set.Icc a b×ℂ Set.Icc c d) s:=
    (hcC s ⟨hs,hsP⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hcZ)
   exact hia.congr_of_eventuallyEq (nhdsWithin_le_nhds hev) (by simp [g_ext,hsP])
 have hbb:Qn g_ext a b c d=0:=by
  refine QaE ?_
  rwa [Set.uIcc_of_le hab.le,Set.uIcc_of_le hcd.le]
 have ha5:∀ s:ℂ,(s.re=a∨s.re=b∨s.im=c∨s.im=d)→s∉P:=fun s hs hnP=>by
  have ⟨hr,hi⟩:=hP s hnP
  rcases hs with h | h | h | h<;>linarith [hr.1,hr.2,hi.1,hi.2]
 have hfj:Qn g a b c d=0:=by
  rw [←hbb]
  simp only [Qn]
  have h1:∀ y:ℝ,(y=c∨y=d)→
   ∫ x:ℝ in a..b,g ((x:ℂ)+(y:ℂ)*Complex.I)=
    ∫ x:ℝ in a..b,g_ext ((x:ℂ)+(y:ℂ)*Complex.I):=fun y hy=>
   intervalIntegral.integral_congr fun x _=>by
    have hnot:(x:ℂ)+(y:ℂ)*Complex.I∉P:=ha5 _ (by rcases hy with rfl | rfl<;>simp)
    simp [g_ext,hnot]
  have h2:∀ x:ℝ,(x=a∨x=b)→
   ∫ y:ℝ in c..d,g ((x:ℂ)+(y:ℂ)*Complex.I)=
    ∫ y:ℝ in c..d,g_ext ((x:ℂ)+(y:ℂ)*Complex.I):=fun x hx=>
   intervalIntegral.integral_congr fun y _=>by
    have hnot:(x:ℂ)+(y:ℂ)*Complex.I∉P:=ha5 _ (by rcases hx with rfl | rfl<;>simp)
    simp [g_ext,hnot]
  rw [h1 c (Or.inl rfl),h1 d (Or.inr rfl),h2 b (Or.inr rfl),h2 a (Or.inl rfl)]
 have he9:ContinuousOn f ((Set.Icc a b×ℂ Set.Icc c d) \ (P:Set ℂ)):=hac.continuousOn
 have hff:∀ y:ℝ,(y=c∨y=d)→
  ContinuousOn (fun x:ℝ=>f ((x:ℂ)+(y:ℂ)*Complex.I)) (Set.uIcc a b):=fun y hy=>by
  rw [Set.uIcc_of_le hab.le]
  refine he9.comp (by fun_prop) fun x hx=>⟨⟨by simpa using hx,?_⟩,
   ha5 _ (by rcases hy with rfl | rfl<;>simp)⟩
  rcases hy with rfl | rfl<;>simp [hcd.le]
 have hfn:∀ x:ℝ,(x=a∨x=b)→
  ContinuousOn (fun y:ℝ=>f ((x:ℂ)+(y:ℂ)*Complex.I)) (Set.uIcc c d):=fun x hx=>by
  rw [Set.uIcc_of_le hcd.le]
  refine he9.comp (by fun_prop) fun y hy=>⟨⟨?_,by simpa using hy⟩,
   ha5 _ (by rcases hx with rfl | rfl<;>simp)⟩
  rcases hx with rfl | rfl<;>simp [hab.le]
 have hdP:∀ p∈P,∀ y:ℝ,(y=c∨y=d)→
  ContinuousOn (fun x:ℝ=>res p/(((x:ℂ)+(y:ℂ)*Complex.I)-p)) (Set.uIcc a b):=fun p hp y hy=>
  (continuous_const.div (by fun_prop) fun x h=>by
   exact ha5 _ (by rcases hy with rfl | rfl<;>simp) (sub_eq_zero.mp h▸hp)).continuousOn
 have hdM:∀ p∈P,∀ x:ℝ,(x=a∨x=b)→
  ContinuousOn (fun y:ℝ=>res p/(((x:ℂ)+(y:ℂ)*Complex.I)-p)) (Set.uIcc c d):=fun p hp x hx=>
  (continuous_const.div (by fun_prop) fun y h=>by
   exact ha5 _ (by rcases hx with rfl | rfl<;>simp) (sub_eq_zero.mp h▸hp)).continuousOn
 have haP:Qn g a b c d=
  Qn f a b c d-∑ p∈P,res p*Qn (fun s=>1/(s-p)) a b c d:=by
  have hY:∀ (u v:ℝ) (γ:ℝ→ℂ),
   IntervalIntegrable (fun t=>f (γ t)) volume u v→
   (∀ p∈P,IntervalIntegrable (fun t=>res p/(γ t-p)) volume u v)→
   ∫ t:ℝ in u..v,g (γ t)=
    (∫ t:ℝ in u..v,f (γ t))-∑ p∈P,res p*∫ t:ℝ in u..v,(1:ℂ)/(γ t-p):=by
   intro u v γ hmK heJ
   dsimp only [g]
   have hcN:IntervalIntegrable (fun t=>∑ p∈P,res p/(γ t-p)) volume u v:=
    ⟨(IntervalIntegrable.sum P heJ).1.congr_fun (fun _ _=>by simp) measurableSet_Ioc,
     (IntervalIntegrable.sum P heJ).2.congr_fun (fun _ _=>by simp) measurableSet_Ioc⟩
   rw [intervalIntegral.integral_sub hmK hcN,intervalIntegral.integral_finsetSum heJ]
   congr 1; refine Finset.sum_congr rfl fun p _=>?_
   rw [←intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun _ _=>by ring
  have hb1:=hY a b (fun x=>(x:ℂ)+(c:ℂ)*Complex.I)
   (hff c (Or.inl rfl)).intervalIntegrable (fun p hp=>(hdP p hp c (Or.inl rfl)).intervalIntegrable)
  have hb2:=hY a b (fun x=>(x:ℂ)+(d:ℂ)*Complex.I)
   (hff d (Or.inr rfl)).intervalIntegrable (fun p hp=>(hdP p hp d (Or.inr rfl)).intervalIntegrable)
  have hv1:=hY c d (fun y=>(b:ℂ)+(y:ℂ)*Complex.I)
   (hfn b (Or.inr rfl)).intervalIntegrable (fun p hp=>(hdM p hp b (Or.inr rfl)).intervalIntegrable)
  have hv2:=hY c d (fun y=>(a:ℂ)+(y:ℂ)*Complex.I)
   (hfn a (Or.inl rfl)).intervalIntegrable (fun p hp=>(hdM p hp a (Or.inl rfl)).intervalIntegrable)
  have hhQ:∑ p∈P,res p*Qn (fun s=>1/(s-p)) a b c d=
   (∑ p∈P,res p*∫ x:ℝ in a..b,(1:ℂ)/((x:ℂ)+(c:ℂ)*Complex.I-p))-
   (∑ p∈P,res p*∫ x:ℝ in a..b,(1:ℂ)/((x:ℂ)+(d:ℂ)*Complex.I-p))+
   Complex.I*(∑ p∈P,res p*∫ y:ℝ in c..d,(1:ℂ)/((b:ℂ)+(y:ℂ)*Complex.I-p))-
   Complex.I*(∑ p∈P,res p*∫ y:ℝ in c..d,(1:ℂ)/((a:ℂ)+(y:ℂ)*Complex.I-p)):=by
   simp only [Qn,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
   congr 1; congr 1
   ·congr 1; funext p; ring
   ·exact Finset.sum_congr rfl fun _ _=>by ring
  rw [hhQ]
  simp only [Qn,hb1,hb2,hv1,hv2]
  ring
 rw [haP,sub_eq_zero] at hfj
 rw [hfj,Finset.mul_sum]
 refine Finset.sum_congr rfl fun p hp=>?_
 rw [QbX (hP p hp).1 (hP p hp).2,mul_comm]
private lemma QP {α:ℝ} (hα:0<α):
 Integrable (fun t:ℝ=>(1:ℝ)/(α^2+t^2))∧
  ∫ t:ℝ,(1:ℝ)/(α^2+t^2)=Real.pi/α:=by
 have hint:Integrable (fun t:ℝ=>(1:ℝ)/(α^2+t^2)):=by
  have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hα.ne')
  exact (h.const_mul (α^2)⁻¹).congr (Eventually.of_forall fun t=>by field_simp [hα.ne'])
 refine ⟨hint,?_⟩
 have hcomp:=Measure.integral_comp_mul_left (fun u:ℝ=>(1+u^2)⁻¹) α⁻¹
 rw [inv_inv,abs_of_pos hα,integral_univ_inv_one_add_sq,smul_eq_mul] at hcomp
 have heq:(fun t:ℝ=>(1:ℝ)/(α^2+t^2))=fun t:ℝ=>(α^2)⁻¹*(1+(α⁻¹*t)^2)⁻¹:=by
  ext t; field_simp [hα.ne']
 rw [heq,integral_const_mul,hcomp]
 field_simp [hα.ne']
private lemma QbO {y:ℝ} (hy:0<y):
 (1/(2*Real.pi:ℂ))*
  ∫ t:ℝ,(y:ℂ)^((3:ℂ)+(t:ℂ)*Complex.I)/
   (((2:ℂ)+(t:ℂ)*Complex.I)*((3:ℂ)+(t:ℂ)*Complex.I))=
  ((max (y-1) 0:ℝ):ℂ):=by
 let φ:ℂ→ℂ:=fun s=>(y:ℂ)^(s+1)/(s*(s+1))
 have hφ_int:∀ σ:ℝ,σ≠0→σ≠-1→
  Integrable (fun t:ℝ=>φ ((σ:ℂ)+(t:ℂ)*Complex.I))∧
  ‖∫ t:ℝ,φ ((σ:ℂ)+(t:ℂ)*Complex.I)‖≤
   y^(σ+1)*Real.pi/min |σ| |σ+1| :=fun σ hσ0 hσ1=>by
  let α:ℝ:=min |σ| |σ+1|
  have hα:0<α:=lt_min (abs_pos.mpr hσ0) (abs_pos.mpr (by intro h; apply hσ1; linarith))
  have hbT:∀ t:ℝ,‖φ ((σ:ℂ)+(t:ℂ)*Complex.I)‖≤y^(σ+1)*(1/(α^2+t^2)):=fun t=>by
   dsimp only [φ]
   rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy]
   have hre:((σ:ℂ)+(t:ℂ)*Complex.I+1).re=σ+1:=by simp
   rw [hre,mul_one_div]
   refine div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le _) (by positivity) ?_
   have h1:α^2+t^2≤‖(σ:ℂ)+(t:ℂ)*Complex.I‖^2:=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have hr:((σ:ℂ)+(t:ℂ)*Complex.I).re=σ:=by simp
    have hi:((σ:ℂ)+(t:ℂ)*Complex.I).im=t:=by simp
    rw [hr,hi]
    have:α^2≤σ^2:=by
     rw [←sq_abs σ]; exact sq_le_sq' (by linarith [abs_nonneg σ]) (min_le_left _ _)
    nlinarith
   have h2:α^2+t^2≤‖(σ:ℂ)+(t:ℂ)*Complex.I+1‖^2:=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have hr:((σ:ℂ)+(t:ℂ)*Complex.I+1).re=σ+1:=by simp
    have hi:((σ:ℂ)+(t:ℂ)*Complex.I+1).im=t:=by simp
    rw [hr,hi]
    have:α^2≤(σ+1)^2:=by
     rw [←sq_abs (σ+1)]; exact sq_le_sq' (by linarith [abs_nonneg (σ+1)]) (min_le_right _ _)
    nlinarith
   have hsq:(α^2+t^2)^2≤
    (‖(σ:ℂ)+(t:ℂ)*Complex.I‖*‖(σ:ℂ)+(t:ℂ)*Complex.I+1‖)^2:=by
    rw [sq,mul_pow]; exact mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
   exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hak:Continuous (fun t:ℝ=>φ ((σ:ℂ)+(t:ℂ)*Complex.I)):=by
   refine Continuous.div (continuous_const.cpow (by fun_prop) fun _=>Or.inl (by simp [hy]))
    (by fun_prop) fun t h=>?_
   rcases mul_eq_zero.mp h with h1 | h2
   ·have:=congrArg Complex.re h1; simp at this; exact hσ0 this
   ·have:=congrArg Complex.re h2; simp at this; exact hσ1 (by linarith)
  have haH:=(QP hα).1.const_mul (y^(σ+1))
  have hint_φ:Integrable (fun t:ℝ=>φ ((σ:ℂ)+(t:ℂ)*Complex.I)):=
   haH.mono' hak.aestronglyMeasurable (Eventually.of_forall hbT)
  refine ⟨hint_φ,?_⟩
  calc ‖∫ t:ℝ,φ ((σ:ℂ)+(t:ℂ)*Complex.I)‖
   ≤∫ t:ℝ,‖φ ((σ:ℂ)+(t:ℂ)*Complex.I)‖:=norm_integral_le_integral_norm _
   _≤∫ t:ℝ,y^(σ+1)*(1/(α^2+t^2)):=
        integral_mono hint_φ.norm haH hbT
   _=y^(σ+1)*Real.pi/α:=by
        rw [integral_const_mul,(QP hα).2,mul_div_assoc]
 have heV:∀ (a b:ℝ),a<b→
  Tendsto (fun T:ℝ=>
   (∫ x:ℝ in a..b,φ ((x:ℂ)+((-T:ℝ):ℂ)*Complex.I))-
   (∫ x:ℝ in a..b,φ ((x:ℂ)+(T:ℂ)*Complex.I))) atTop (𝓝 0):=fun a b hab=>by
  let M:ℝ:=max (y^(a+1)) (y^(b+1))
  have hdh:∀ (s:ℝ), |s| =1→Tendsto (fun T:ℝ=>
   ∫ x:ℝ in a..b,φ ((x:ℂ)+((s*T:ℝ):ℂ)*Complex.I)) atTop (𝓝 0):=fun s hs=>by
   rw [tendsto_zero_iff_norm_tendsto_zero]
   refine squeeze_zero_norm' (a:=fun T:ℝ=>M*(b-a)/T^2) ?_ ?_
   ·filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have haq:∀ x∈Set.uIoc a b,‖φ ((x:ℂ)+((s*T:ℝ):ℂ)*Complex.I)‖≤M/T^2:=by
     intro x hx
     rw [Set.uIoc_of_le hab.le] at hx
     dsimp only [φ]
     rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy]
     have hre:((x:ℂ)+((s*T:ℝ):ℂ)*Complex.I+1).re=x+1:=by simp
     rw [hre]
     have hdV:y^(x+1)≤M:=by
      by_cases hy1:1≤y
      ·exact (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [hx.2])).trans (le_max_right _ _)
      ·exact (Real.rpow_le_rpow_of_exponent_ge hy (le_of_not_ge hy1) (by linarith [hx.1])).trans (le_max_left _ _)
     have hd1:T≤‖(x:ℂ)+((s*T:ℝ):ℂ)*Complex.I‖:=by
      have:=Complex.abs_im_le_norm ((x:ℂ)+((s*T:ℝ):ℂ)*Complex.I)
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
       Complex.ofReal_re,Complex.I_im,mul_one,add_zero,zero_add,abs_mul,hs,one_mul,
       abs_of_pos (by linarith : 0<T)] at this
      exact this
     have hd2:T≤‖(x:ℂ)+((s*T:ℝ):ℂ)*Complex.I+1‖:=by
      have:=Complex.abs_im_le_norm ((x:ℂ)+((s*T:ℝ):ℂ)*Complex.I+1)
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
       Complex.ofReal_re,Complex.I_im,mul_one,add_zero,zero_add,Complex.one_im,
       abs_mul,hs,one_mul,abs_of_pos (by linarith : 0<T)] at this
      exact this
     have had:T^2≤‖(x:ℂ)+((s*T:ℝ):ℂ)*Complex.I‖*
      ‖(x:ℂ)+((s*T:ℝ):ℂ)*Complex.I+1‖:=by
      rw [sq]; exact mul_le_mul hd1 hd2 (by linarith) (norm_nonneg _)
     exact div_le_div₀ (by positivity) hdV (by positivity) had
    have hni:=intervalIntegral.norm_integral_le_of_norm_le_const haq
    rw [abs_of_pos (sub_pos.mpr hab)] at hni
    refine hni.trans (le_of_eq (by ring))
   ·have hal:Tendsto (fun T:ℝ=>(T:ℝ)^2) atTop atTop:=
     tendsto_pow_atTop (by norm_num)
    simpa using tendsto_const_nhds.div_atTop hal
  have hm1:=hdh (-1) (by norm_num)
  have hp1:=hdh 1 (by norm_num)
  simpa [neg_one_mul,one_mul] using hm1.sub hp1
 have hdK:∀ (a b:ℝ) (hab:a<b) (ha0:a≠0) (ha1:a≠-1) (hb0:b≠0) (hb1:b≠-1)
  (P:Finset ℂ) (res:ℂ→ℂ),
  (∀ p∈P,p.re∈Set.Ioo a b∧p.im=0)→
  (∀ s∈(Set.Icc a b×ℂ Set.univ) \ (P:Set ℂ),DifferentiableAt ℂ φ s)→
  (∀ p∈P,∃ L:ℂ,Tendsto (fun s=>φ s-res p/(s-p)) (𝓝[≠] p) (𝓝 L))→
  (1/(2*Real.pi:ℂ))*(∫ t:ℝ,φ ((b:ℂ)+(t:ℂ)*Complex.I))-
  (1/(2*Real.pi:ℂ))*(∫ t:ℝ,φ ((a:ℂ)+(t:ℂ)*Complex.I))=
   ∑ p∈P,res p:=by
  intro a b hab ha0 ha1 hb0 hb1 P res hP hac hed
  have hog:∀ T:ℝ,1≤T→
   Qn φ a b (-T) T=2*Real.pi*Complex.I*∑ p∈P,res p:=fun T hT=>
   Qak hab (by linarith) P res
    (fun p hp=>⟨(hP p hp).1,by rw [(hP p hp).2]; exact ⟨by linarith,by linarith⟩⟩)
    (fun s hs=>(hac s ⟨⟨hs.1.1,trivial⟩,hs.2⟩).differentiableWithinAt) hed
  have hm3:Tendsto (fun T:ℝ=>∫ t:ℝ in (-T)..T,φ ((b:ℂ)+(t:ℂ)*Complex.I))
   atTop (𝓝 (∫ t:ℝ,φ ((b:ℂ)+(t:ℂ)*Complex.I))):=
   intervalIntegral_tendsto_integral (hφ_int b hb0 hb1).1 tendsto_neg_atTop_atBot tendsto_id
  have hlr:Tendsto (fun T:ℝ=>∫ t:ℝ in (-T)..T,φ ((a:ℂ)+(t:ℂ)*Complex.I))
   atTop (𝓝 (∫ t:ℝ,φ ((a:ℂ)+(t:ℂ)*Complex.I))):=
   intervalIntegral_tendsto_integral (hφ_int a ha0 ha1).1 tendsto_neg_atTop_atBot tendsto_id
  have hgQ:Tendsto (fun T:ℝ=>Qn φ a b (-T) T) atTop
   (𝓝 (Complex.I*(∫ t:ℝ,φ ((b:ℂ)+(t:ℂ)*Complex.I))-
    Complex.I*(∫ t:ℝ,φ ((a:ℂ)+(t:ℂ)*Complex.I)))):=by
   have h1:=((heV a b hab).add ((tendsto_const_nhds (x:=Complex.I)).mul hm3)).sub
    ((tendsto_const_nhds (x:=Complex.I)).mul hlr)
   simpa [Qn] using h1
  have hfC:Tendsto (fun T:ℝ=>Qn φ a b (-T) T) atTop
   (𝓝 (2*Real.pi*Complex.I*∑ p∈P,res p)):=
   tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT; exact (hog T hT).symm)
  have heq:=tendsto_nhds_unique hgQ hfC
  have hiD:(2*Real.pi*Complex.I:ℂ)≠0:=by
   exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hpi:(2*Real.pi:ℂ)≠0:=mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hcQ:∀ A B:ℂ,(1/(2*Real.pi:ℂ))*A-(1/(2*Real.pi:ℂ))*B=
   (Complex.I*A-Complex.I*B)/(2*Real.pi*Complex.I):=fun A B=>by
   field_simp [hpi,Complex.I_ne_zero]
  rw [hcQ,heq,mul_div_cancel_left₀ _ hiD]
 have hφ_diff:∀ s:ℂ,s≠0→s≠-1→DifferentiableAt ℂ φ s:=fun s hs0 hs1=>
  ((differentiableAt_const _).cpow (differentiableAt_id.add_const 1) (Or.inl (by simp [hy]))).div
   (differentiableAt_id.mul (differentiableAt_id.add_const 1))
   (mul_ne_zero hs0 (by intro h; apply hs1; linear_combination h))
 have hkO:(1/(2*Real.pi:ℂ))*
  ∫ t:ℝ,(y:ℂ)^((3:ℂ)+(t:ℂ)*Complex.I)/
   (((2:ℂ)+(t:ℂ)*Complex.I)*((3:ℂ)+(t:ℂ)*Complex.I))=
  (1/(2*Real.pi:ℂ))*∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*Complex.I):=by
  congr 1; refine integral_congr_ae (Eventually.of_forall fun t=>?_)
  dsimp only [φ]; congr 1
  ·congr 1; ring
  ·ring
 rw [hkO]
 by_cases hy1:y≤1
 ·rw [max_eq_right (by linarith),Complex.ofReal_zero]
  have hR:∀ R:ℝ,3≤R→
   (1/(2*Real.pi:ℂ))*∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*Complex.I)=
    (1/(2*Real.pi:ℂ))*∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*Complex.I):=fun R hR=>by
   have h:=hdK 2 R (by linarith) (by norm_num) (by norm_num) (by linarith) (by linarith) ∅ 0
    (by simp)
    (fun s hs=>hφ_diff s (fun h=>by have:=hs.1.1.1; rw [h] at this; norm_num at this)
     (fun h=>by have:=hs.1.1.1; rw [h] at this; norm_num at this))
    (by simp)
   have h0:(1/(2*Real.pi:ℂ))*(∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*Complex.I))-
    (1/(2*Real.pi:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*Complex.I))=0:=by simpa using h
   exact (sub_eq_zero.mp h0).symm
  have hbm:Tendsto (fun R:ℝ=>(1/(2*Real.pi:ℂ))*∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*Complex.I))
   atTop (𝓝 0):=by
   rw [tendsto_zero_iff_norm_tendsto_zero]
   refine squeeze_zero_norm' (a:=fun R:ℝ=>1/(2*R)) ?_ ?_
   ·filter_upwards [eventually_ge_atTop (3:ℝ)] with R hR
    rw [Real.norm_of_nonneg (norm_nonneg _),norm_mul,norm_div,norm_one,
     show ‖(2*Real.pi:ℂ)‖=2*Real.pi by
      rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,
       abs_of_pos (by positivity)]]
    have hb:=(hφ_int R (by linarith) (by linarith)).2
    have hce:min |R| |R+1| =R:=by
     rw [abs_of_pos (by linarith),abs_of_pos (by linarith),min_eq_left (by linarith)]
    rw [hce] at hb
    have hdV:y^(R+1)≤1:=Real.rpow_le_one hy.le hy1 (by linarith)
    calc 1/(2*Real.pi)*‖∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*Complex.I)‖
     ≤1/(2*Real.pi)*(y^(R+1)*Real.pi/R):=by gcongr
     _≤1/(2*Real.pi)*(1*Real.pi/R):=by gcongr
     _=1/(2*R):=by field_simp [Real.pi_pos.ne']
   ·simpa using (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
     (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ)<2) tendsto_id)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (3 : ℝ)] with R hR3; exact hR R hR3)) hbm
 ·push Not at hy1
  rw [max_eq_left (by linarith)]
  let P:Finset ℂ:={0,-1}
  let res:ℂ→ℂ:=fun p=>if p=0 then (y:ℂ) else -1
  have hiJ:∑ p∈P,res p=((y-1:ℝ):ℂ):=by
   have hne:(0:ℂ)≠-1:=by norm_num
   simp [P,res,Finset.sum_pair hne,sub_eq_add_neg]
  have hR:∀ R:ℝ,3≤R→
   (1/(2*Real.pi:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*Complex.I))-
   (1/(2*Real.pi:ℂ))*(∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*Complex.I))=
    ((y-1:ℝ):ℂ):=fun R hR=>by
   rw [←hiJ]
   refine hdK (-R) 2 (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) P res
    (fun p hp=>by
     rcases Finset.mem_insert.mp hp with rfl | hp'
     ·exact ⟨⟨by simp; linarith,by simp⟩,by simp⟩
     ·rcases Finset.mem_singleton.mp hp' with rfl
      exact ⟨⟨by simp; linarith,by norm_num⟩,by simp⟩)
    (fun s hs=>hφ_diff s (fun h=>hs.2 (by simp [P,h])) (fun h=>hs.2 (by simp [P,h])))
    (fun p hp=>?_)
   rcases Finset.mem_insert.mp hp with rfl | hp'
   ·
    let ψ:ℂ→ℂ:=fun s=>(y:ℂ)^(s+1)/(s+1)
    have hd:DifferentiableAt ℂ ψ 0:=
     ((differentiableAt_const _).cpow (differentiableAt_id.add_const 1) (Or.inl (by simp [hy]))).div
      (differentiableAt_id.add_const 1) (by norm_num)
    refine ⟨deriv ψ 0,?_⟩
    have heI:=hd.hasDerivAt.tendsto_slope_zero
    refine heI.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0:s≠0:=hs
    have hψ0:ψ 0=(y:ℂ):=by simp [ψ]
    simp only [res,↓reduceIte,φ,ψ,smul_eq_mul,hψ0,zero_add]
    field_simp [hs0]; ring
   ·rw [Finset.mem_singleton.mp hp']
    let ψ:ℂ→ℂ:=fun s=>(y:ℂ)^(s+1)/s
    have hd:DifferentiableAt ℂ ψ (-1):=
     ((differentiableAt_const _).cpow (differentiableAt_id.add_const 1) (Or.inl (by simp [hy]))).div
      differentiableAt_id (by norm_num)
    refine ⟨deriv ψ (-1),?_⟩
    have heI:=hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
    refine heI.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1:s-(-1)≠0:=sub_ne_zero.mpr hs
    have hψ1:ψ (-1)=-1:=by simp [ψ]
    simp only [res,(by norm_num : (-1 : ℂ)≠0),↓reduceIte,φ,ψ,slope_def_field,hψ1]
    have hdp:s+1≠0:=by simpa [sub_neg_eq_add] using hs1
    field_simp [hs1,hdp]
    ring
  have hbm:Tendsto (fun R:ℝ=>
   (1/(2*Real.pi:ℂ))*∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*Complex.I)) atTop (𝓝 0):=by
   rw [tendsto_zero_iff_norm_tendsto_zero]
   refine squeeze_zero_norm' (a:=fun R:ℝ=>1/(2*(R-1))) ?_ ?_
   ·filter_upwards [eventually_ge_atTop (3:ℝ)] with R hR
    rw [Real.norm_of_nonneg (norm_nonneg _),norm_mul,norm_div,norm_one,
     show ‖(2*Real.pi:ℂ)‖=2*Real.pi by
      rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,
       abs_of_pos (by positivity)]]
    have hb:=(hφ_int (-R) (by linarith) (by linarith)).2
    have hce:min |-R| |-R+1| =R-1:=by
     rw [abs_neg,abs_of_pos (by linarith),abs_of_neg (by linarith),min_eq_right (by linarith)]
     ring
    rw [hce] at hb
    have hdV:y^(-R+1)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
    calc 1/(2*Real.pi)*‖∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*Complex.I)‖
     ≤1/(2*Real.pi)*(y^(-R+1)*Real.pi/(R-1)):=by gcongr
     _≤1/(2*Real.pi)*(1*Real.pi/(R-1)):=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdV Real.pi_pos.le) (by linarith)) (by positivity)
     _=1/(2*(R-1)):=by field_simp [Real.pi_pos.ne']
   ·have hal:Tendsto (fun R:ℝ=>2*(R-1)) atTop atTop:=
     Tendsto.const_mul_atTop (by norm_num : (0 : ℝ)<2) (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).div_atTop hal
  have hio:Tendsto (fun R:ℝ=>
   (1/(2*Real.pi:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*Complex.I))-
   (1/(2*Real.pi:ℂ))*(∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*Complex.I)))
   atTop (𝓝 ((1/(2*Real.pi:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*Complex.I))-0)):=
   (tendsto_const_nhds (x:=(1/(2*Real.pi:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*Complex.I)))).sub hbm
  have hmB:Tendsto (fun R:ℝ=>
   (1/(2*Real.pi:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*Complex.I))-
   (1/(2*Real.pi:ℂ))*(∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*Complex.I)))
   atTop (𝓝 ((y-1:ℝ):ℂ)):=
   tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (3 : ℝ)] with R hR3; exact (hR R hR3).symm)
  simpa using tendsto_nhds_unique hio hmB
private lemma QcD {x:ℝ} (hx:0≤x):
 Qm x=∑ n∈Icc 1 ⌊x⌋₊,Λ n*(x-(n:ℝ)):=by
 have hkS:∀ u∈Set.Icc (0:ℝ) x,
  Qc u=∑ n∈Icc 1 ⌊x⌋₊,(if (n:ℝ)≤u then Λ n else 0):=fun u hu=>by
  unfold Qc
  have hQ:Icc 1 ⌊u⌋₊⊆Icc 1 ⌊x⌋₊:=
   Finset.Icc_subset_Icc_right (Nat.floor_mono hu.2)
  rw [←Finset.sum_subset hQ]
  ·refine Finset.sum_congr rfl fun n hn=>?_
   rw [if_pos ((Nat.le_floor_iff hu.1).mp (Finset.mem_Icc.mp hn).2)]
  ·intro n hn hnot
   rw [Finset.mem_Icc] at hn hnot
   have hgt:¬(n:ℝ)≤u:=fun h=>hnot ⟨hn.1,(Nat.le_floor_iff hu.1).mpr h⟩
   rw [if_neg hgt]
 have hcJ:∀ n∈Icc 1 ⌊x⌋₊,
  IntervalIntegrable (fun u:ℝ=>if (n:ℝ)≤u then Λ n else 0) volume 0 x:=fun n _=>by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  have haz:MeasurableSet {u:ℝ | (n:ℝ)≤u}:=measurableSet_Ici
  have ha3:(fun u:ℝ=>if (n:ℝ)≤u then Λ n else 0)=
   {u:ℝ | (n:ℝ)≤u}.indicator (fun _=>Λ n):=by ext u; simp [Set.indicator]
  rw [ha3]
  exact (integrableOn_const (by simp)).indicator haz
 have hi0:∀ n∈Icc 1 ⌊x⌋₊,
  ∫ u:ℝ in (0:ℝ)..x,(if (n:ℝ)≤u then Λ n else 0)=Λ n*(x-(n:ℝ)):=fun n hn=>by
  have hf3:(n:ℝ)≤x:=(Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hn).2
  have hgj:(0:ℝ)≤(n:ℝ):=Nat.cast_nonneg n
  rw [←intervalIntegral.integral_add_adjacent_intervals
   ((hcJ n hn).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hgj hf3)))
   ((hcJ n hn).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hgj hf3)))]
  have h1:∫ u:ℝ in (0:ℝ)..(n:ℝ),(if (n:ℝ)≤u then Λ n else 0)=0:=by
   rw [intervalIntegral.integral_of_le hgj,integral_Ioc_eq_integral_Ioo]
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>if_neg (not_le_of_gt hu.2)
  have h2:∫ u:ℝ in (n:ℝ)..x,(if (n:ℝ)≤u then Λ n else 0)=Λ n*(x-(n:ℝ)):=by
   rw [intervalIntegral.integral_congr fun u hu=>
    if_pos (by rw [Set.uIcc_of_le hf3] at hu; exact hu.1),
    intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  rw [h1,zero_add,h2]
 unfold Qm
 rw [intervalIntegral.integral_congr fun u hu=>hkS u (by rwa [Set.uIcc_of_le hx] at hu),
  intervalIntegral.integral_finsetSum hcJ]
 exact Finset.sum_congr rfl hi0
private lemma Qcj {x:ℝ} (hx:1≤x):
 (Qm x:ℂ)=
  (1/(2*Real.pi:ℂ))*
   ∫ t:ℝ,(-deriv riemannZeta ((2:ℂ)+(t:ℂ)*Complex.I)/
    riemannZeta ((2:ℂ)+(t:ℂ)*Complex.I))*
    (x:ℂ)^((3:ℂ)+(t:ℂ)*Complex.I)/
    (((2:ℂ)+(t:ℂ)*Complex.I)*((3:ℂ)+(t:ℂ)*Complex.I)):=by
 have hx0:0<x:=by linarith
 let K:ℝ→ℂ:=fun t=>(x:ℂ)^((3:ℂ)+(t:ℂ)*Complex.I)/
  (((2:ℂ)+(t:ℂ)*Complex.I)*((3:ℂ)+(t:ℂ)*Complex.I))
 let F:ℕ→ℝ→ℂ:=fun n t=>LSeries.term (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*Complex.I) n*K t
 have hfm:∀ t:ℝ,‖K t‖≤x^3*(1/(4+t^2)):=fun t=>by
  dsimp only [K]
  rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre:((3:ℂ)+(t:ℂ)*Complex.I).re=3:=by simp
  rw [hre,Real.rpow_ofNat,mul_one_div]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have h1:4+t^2≤‖(2:ℂ)+(t:ℂ)*Complex.I‖^2:=by
   rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; simp; nlinarith
  have h2:4+t^2≤‖(3:ℂ)+(t:ℂ)*Complex.I‖^2:=by
   rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; simp; nlinarith
  have hsq:(4+t^2)^2≤
   (‖(2:ℂ)+(t:ℂ)*Complex.I‖*‖(3:ℂ)+(t:ℂ)*Complex.I‖)^2:=by
   rw [sq,mul_pow]; exact mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
 have heg:∀ n:ℕ,Integrable (F n):=fun n=>by
  have hak:Continuous (F n):=by
   by_cases hn:n=0
   ·subst hn; simp [F,LSeries.term]; exact continuous_const
   ·have hE:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h1:Continuous (fun t:ℝ=>LSeries.term (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*Complex.I) n):=by
     simp only [LSeries.term,hn,↓reduceIte]
     exact continuous_const.div (continuous_const.cpow (by fun_prop) fun _=>Or.inl (by simp [hE]))
      fun t=>Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))
    have h2:Continuous K:=by
     refine Continuous.div (continuous_const.cpow (by fun_prop) fun _=>Or.inl (by simp [hx0]))
      (by fun_prop) fun t h=>?_
     rcases mul_eq_zero.mp h with ha | hb
     ·have:=congrArg Complex.re ha; simp at this
     ·have:=congrArg Complex.re hb; simp at this
    exact h1.mul h2
  have haq:∀ t:ℝ,‖F n t‖≤(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=fun t=>by
   dsimp only [F]
   rw [norm_mul]
   by_cases hn:n=0
   ·subst hn; simp [LSeries.term]
   ·have hE:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have htn:‖LSeries.term (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*Complex.I) n‖=Λ n/(n:ℝ)^2:=by
     simp only [LSeries.term,hn,↓reduceIte,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      ←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hE]
     simp
    rw [htn]
    calc (Λ n/(n:ℝ)^2)*‖K t‖≤(Λ n/(n:ℝ)^2)*(x^3*(1/(4+t^2))):=
          mul_le_mul_of_nonneg_left (hfm t) (by positivity)
     _=(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=by ring
  exact ((QP (by norm_num : (0 : ℝ)<2)).1.congr
   (Eventually.of_forall fun t=>by norm_num)).const_mul _ |>.mono'
   hak.aestronglyMeasurable (Eventually.of_forall haq)
 have hcN:Summable (fun n:ℕ=>∫ t:ℝ,‖F n t‖):=by
  have hΛ_sum:Summable (fun n:ℕ=>Λ n/(n:ℝ)^2):=by
   have h:=(ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=2) (by norm_num)).norm
   refine h.congr fun n=>?_
   by_cases hn:n=0
   ·subst hn; simp [LSeries.term]
   ·simp only [LSeries.term,hn,↓reduceIte,norm_div,Complex.norm_real,Real.norm_eq_abs,
     abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    simp
  refine (hΛ_sum.mul_right (x^3*(Real.pi/2))).of_nonneg_of_le
   (fun n=>integral_nonneg fun _=>norm_nonneg _) fun n=>?_
  have hgu:Integrable (fun t:ℝ=>(1:ℝ)/(4+t^2)):=
   (QP (by norm_num : (0 : ℝ)<2)).1.congr (Eventually.of_forall fun t=>by norm_num)
  have hoK:∫ t:ℝ,(1:ℝ)/(4+t^2)=Real.pi/2:=by
   simpa [show (2:ℝ)^2=4 by norm_num] using (QP (by norm_num : (0 : ℝ)<2)).2
  have haq:∀ t:ℝ,‖F n t‖≤(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=fun t=>by
   dsimp only [F]; rw [norm_mul]
   by_cases hn:n=0
   ·subst hn; simp [LSeries.term]
   ·have hE:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have htn:‖LSeries.term (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*Complex.I) n‖=Λ n/(n:ℝ)^2:=by
     simp only [LSeries.term,hn,↓reduceIte,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      ←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hE]; simp
    rw [htn]
    calc (Λ n/(n:ℝ)^2)*‖K t‖≤(Λ n/(n:ℝ)^2)*(x^3*(1/(4+t^2))):=
          mul_le_mul_of_nonneg_left (hfm t) (by positivity)
     _=(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=by ring
  calc ∫ t:ℝ,‖F n t‖
   ≤∫ t:ℝ,(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=
        integral_mono (heg n).norm (hgu.const_mul _) haq
   _=Λ n/(n:ℝ)^2*(x^3*(Real.pi/2)):=by rw [integral_const_mul,hoK]; ring
 have hqA:=MeasureTheory.integral_tsum (fun n=>(heg n).aestronglyMeasurable)
  (by
   have hbU:∑' n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ<⊤:=by
    have hb3:∀ n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ=ENNReal.ofReal (∫ t:ℝ,‖F n t‖):=fun n=>
     (ofReal_integral_norm_eq_lintegral_enorm (heg n)).symm
    simp_rw [hb3,←ENNReal.ofReal_tsum_of_nonneg (fun _=>integral_nonneg fun _=>norm_nonneg _) hcN]
    exact ENNReal.ofReal_lt_top
   exact hbU.ne)
 have hh3:∀ t:ℝ,∑' n:ℕ,F n t=
  (-deriv riemannZeta ((2:ℂ)+(t:ℂ)*Complex.I)/
   riemannZeta ((2:ℂ)+(t:ℂ)*Complex.I))*K t:=fun t=>by
  dsimp only [F]
  rw [tsum_mul_right,←LSeries,ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp)]
 have hhw:∀ n:ℕ,
  (1/(2*Real.pi:ℂ))*∫ t:ℝ,F n t=
   if 1≤n∧n≤⌊x⌋₊ then ((Λ n*(x-(n:ℝ)):ℝ):ℂ) else 0:=fun n=>by
  by_cases hn:n=0
  ·subst hn; simp [F,LSeries.term]
  ·have hE:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
   have hFn:∀ t:ℝ,F n t=((Λ n*(n:ℝ):ℝ):ℂ)*
    (((x/(n:ℝ):ℝ):ℂ)^((3:ℂ)+(t:ℂ)*Complex.I)/
     (((2:ℂ)+(t:ℂ)*Complex.I)*((3:ℂ)+(t:ℂ)*Complex.I))):=fun t=>by
    dsimp only [F,K]
    simp only [LSeries.term,hn,↓reduceIte,Complex.ofReal_mul,Complex.ofReal_natCast]
    have hbn:((x/(n:ℝ):ℝ):ℂ)^((3:ℂ)+(t:ℂ)*Complex.I)=
     (x:ℂ)^((3:ℂ)+(t:ℂ)*Complex.I)/(n:ℂ)^((3:ℂ)+(t:ℂ)*Complex.I):=by
     have hxc:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hx0.ne'
     have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
     have hop:((x/(n:ℝ):ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (div_pos hx0 hE).ne'
     rw [Complex.cpow_def_of_ne_zero hop,Complex.cpow_def_of_ne_zero hxc,
      Complex.cpow_def_of_ne_zero hnc,←Complex.ofReal_natCast,
      ←Complex.ofReal_log (div_pos hx0 hE).le,←Complex.ofReal_log hx0.le,
      ←Complex.ofReal_log hE.le,Real.log_div hx0.ne' hE.ne',
      Complex.ofReal_sub,sub_mul,Complex.exp_sub]
    have hmM:(n:ℂ)^((3:ℂ)+(t:ℂ)*Complex.I)=
     (n:ℂ)*(n:ℂ)^((2:ℂ)+(t:ℂ)*Complex.I):=by
     have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
     rw [show (3:ℂ)+(t:ℂ)*Complex.I=1+((2:ℂ)+(t:ℂ)*Complex.I) by ring,
      Complex.cpow_add _ _ hnc,Complex.cpow_one]
    rw [hbn,hmM]
    have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
    have hnp:(n:ℂ)^((2:ℂ)+(t:ℂ)*Complex.I)≠0:=
     Complex.cpow_ne_zero_iff.mpr (Or.inl hnc)
    field_simp [hnc,hnp]
   simp_rw [hFn]
   rw [integral_const_mul,←mul_assoc,mul_comm (1/(2*Real.pi:ℂ)),mul_assoc,
    QbO (div_pos hx0 hE)]
   by_cases hle:n≤⌊x⌋₊
   ·have h1n:1≤n:=Nat.pos_of_ne_zero hn
    have hnx:(n:ℝ)≤x:=(Nat.le_floor_iff hx0.le).mp hle
    rw [if_pos ⟨h1n,hle⟩,max_eq_left (by rw [sub_nonneg,one_le_div hE]; exact hnx)]
    push_cast; field_simp [hE.ne']
   ·rw [if_neg (fun h=>hle h.2)]
    have hxn:x<(n:ℝ):=by
     by_contra h; push Not at h; exact hle ((Nat.le_floor_iff hx0.le).mpr h)
    rw [max_eq_right (by rw [sub_nonpos,div_le_one hE]; exact hxn.le)]
    simp
 have hkt:(1/(2*Real.pi:ℂ))*
  ∫ t:ℝ,(-deriv riemannZeta ((2:ℂ)+(t:ℂ)*Complex.I)/
   riemannZeta ((2:ℂ)+(t:ℂ)*Complex.I))*K t=
  ∑' n:ℕ,(if 1≤n∧n≤⌊x⌋₊ then ((Λ n*(x-(n:ℝ)):ℝ):ℂ) else 0):=by
  simp_rw [←hh3]
  rw [hqA,←tsum_mul_left]
  exact tsum_congr hhw
 rw [QcD hx0.le,Complex.ofReal_sum]
 have hkv:∫ t:ℝ,(-deriv riemannZeta ((2:ℂ)+(t:ℂ)*Complex.I)/
  riemannZeta ((2:ℂ)+(t:ℂ)*Complex.I))*
  (x:ℂ)^((3:ℂ)+(t:ℂ)*Complex.I)/
  (((2:ℂ)+(t:ℂ)*Complex.I)*((3:ℂ)+(t:ℂ)*Complex.I))=
  ∫ t:ℝ,(-deriv riemannZeta ((2:ℂ)+(t:ℂ)*Complex.I)/
   riemannZeta ((2:ℂ)+(t:ℂ)*Complex.I))*K t:=
  integral_congr_ae (Eventually.of_forall fun t=>by dsimp only [K]; rw [mul_div_assoc])
 rw [hkv,hkt,tsum_eq_sum (s:=Icc 1 ⌊x⌋₊) fun n hn=>by
  rw [if_neg (by simpa [Finset.mem_Icc] using hn)]]
 exact Finset.sum_congr rfl fun n hn=>by rw [if_pos (Finset.mem_Icc.mp hn)]
private noncomputable def Qp (x:ℝ):ℂ:=
 (1/(2*Real.pi:ℂ))*
  ∫ t:ℝ,(-deriv riemannZeta (-1/2+(t:ℂ)*Complex.I)/
   riemannZeta (-1/2+(t:ℂ)*Complex.I))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*Complex.I)/
   ((-1/2+(t:ℂ)*Complex.I)*(1/2+(t:ℂ)*Complex.I))
private lemma QaL {x:ℝ} (hx:1≤x):
 ‖Qp x‖≤22*Real.sqrt x:=by
 have hx0:0<x:=by linarith
 have heh:∀ t:ℝ,
  ‖(-deriv riemannZeta (-1/2+(t:ℂ)*Complex.I)/
   riemannZeta (-1/2+(t:ℂ)*Complex.I))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*Complex.I)/
   ((-1/2+(t:ℂ)*Complex.I)*(1/2+(t:ℂ)*Complex.I))‖≤
  Real.sqrt x*((Real.log (|t| /2+2)+19)/(t^2+1/4)):=fun t=>by
  rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre:((1/2:ℂ)+(t:ℂ)*Complex.I).re=1/2:=by simp
  have hbG:‖(-1/2+(t:ℂ)*Complex.I)*(1/2+(t:ℂ)*Complex.I)‖=t^2+1/4:=by
   have had:(-1/2+(t:ℂ)*Complex.I)*(1/2+(t:ℂ)*Complex.I)=
    -(((t^2+1/4:ℝ):ℂ)):=by
    push_cast; linear_combination t^2*Complex.I_sq
   rw [had,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [hre,←Real.sqrt_eq_rpow,hbG]
  calc ‖-deriv riemannZeta (-1/2+(t:ℂ)*Complex.I)/riemannZeta (-1/2+(t:ℂ)*Complex.I)‖*
        Real.sqrt x/(t^2+1/4)
   ≤(Real.log (|t| /2+2)+19)*Real.sqrt x/(t^2+1/4):=by
        gcongr; exact Qah t
   _=Real.sqrt x*((Real.log (|t| /2+2)+19)/(t^2+1/4)):=by ring
 have hak:Continuous (fun t:ℝ=>
  (-deriv riemannZeta (-1/2+(t:ℂ)*Complex.I)/
   riemannZeta (-1/2+(t:ℂ)*Complex.I))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*Complex.I)/
   ((-1/2+(t:ℂ)*Complex.I)*(1/2+(t:ℂ)*Complex.I))):=by
  have hde:∀ t:ℝ,riemannZeta (-1/2+(t:ℂ)*Complex.I)≠0:=fun t h=>by
   have hs0:-1/2+(t:ℂ)*Complex.I≠0:=fun h0=>by
    have:=congrArg Complex.re h0; simp at this
   have hs1:-1/2+(t:ℂ)*Complex.I≠1:=fun h1=>by
    have:=congrArg Complex.re h1; simp at this; norm_num at this
   have hGs:∀ m:ℕ,(-1/2+(t:ℂ)*Complex.I)/2≠-(m:ℂ):=fun m hm=>by
    have hre:=congrArg Complex.re hm
    have:((-1/2+(t:ℂ)*Complex.I)/2).re=-1/4:=by simp; ring
    rw [this,Complex.neg_re,Complex.natCast_re] at hre
    have hm0:m=0:=Nat.lt_one_iff.mp (by exact_mod_cast (show (m:ℝ)<1 by linarith))
    rw [hm0,Nat.cast_zero] at hre; norm_num at hre
   have hGR:Complex.Gammaℝ (-1/2+(t:ℂ)*Complex.I)≠0:=by
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
     (Complex.Gamma_ne_zero hGs)
   have hxi:=Qq hs0 hs1 hGR
   rw [h,mul_zero] at hxi
   exact QI (by simp; norm_num) hxi
  have haT:DifferentiableOn ℂ riemannZeta {s:ℂ | s.re<0}:=
   fun s hs=>(differentiableAt_riemannZeta (fun h=>by rw [h] at hs; norm_num at hs)).differentiableWithinAt
  have hjd:Continuous (fun t:ℝ=>deriv riemannZeta (-1/2+(t:ℂ)*Complex.I)):=
   (haT.deriv (isOpen_lt Complex.continuous_re continuous_const)).continuousOn.comp_continuous
    (by fun_prop) (fun t=>by simp; norm_num)
  have hdl:Continuous (fun t:ℝ=>riemannZeta (-1/2+(t:ℂ)*Complex.I)):=
   haT.continuousOn.comp_continuous (by fun_prop) (fun t=>by simp; norm_num)
  refine ((hjd.neg.div hdl hde).mul
   (continuous_const.cpow (by fun_prop) fun _=>Or.inl (by simp [hx0]))).div (by fun_prop) fun t h=>?_
  rcases mul_eq_zero.mp h with h1 | h2
  ·have:=congrArg Complex.re h1; simp at this
  ·have:=congrArg Complex.re h2; simp at this
 have haH:=Qad.1.const_mul (Real.sqrt x)
 have hlJ:=haH.mono' hak.aestronglyMeasurable (Eventually.of_forall heh)
 unfold Qp
 rw [norm_mul,norm_div,norm_one,
  show ‖(2*Real.pi:ℂ)‖=2*Real.pi by
   rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]]
 have hqL:∫ t:ℝ,
  ‖(-deriv riemannZeta (-1/2+(t:ℂ)*Complex.I)/
   riemannZeta (-1/2+(t:ℂ)*Complex.I))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*Complex.I)/
   ((-1/2+(t:ℂ)*Complex.I)*(1/2+(t:ℂ)*Complex.I))‖≤
  ∫ t:ℝ,Real.sqrt x*((Real.log (|t| /2+2)+19)/(t^2+1/4)):=
  integral_mono hlJ.norm haH heh
 calc 1/(2*Real.pi)*‖∫ t:ℝ,_‖
  ≤1/(2*Real.pi)*∫ t:ℝ,‖_‖:=by gcongr; exact norm_integral_le_integral_norm _
  _≤1/(2*Real.pi)*∫ t:ℝ,Real.sqrt x*((Real.log (|t| /2+2)+19)/(t^2+1/4)):=by
       gcongr
  _=1/(2*Real.pi)*(Real.sqrt x*∫ t:ℝ,(Real.log (|t| /2+2)+19)/(t^2+1/4)):=by
       rw [integral_const_mul]
  _≤1/(2*Real.pi)*(Real.sqrt x*(2*Real.pi*22)):=by
       gcongr; exact Qad.2
  _=22*Real.sqrt x:=by field_simp [Real.pi_pos.ne']
private lemma QaN (hRH:RiemannHypothesis) {x:ℝ} (hx:1≤x):
 (Qm x:ℂ)=
  (x:ℂ)^2/2-Complex.log (2*Real.pi)*(x:ℂ)-
   (∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))+
   Qp x:=by
 have hx0:0<x:=by linarith
 let F:ℂ→ℂ:=fun s=>
  (-deriv riemannZeta s/riemannZeta s)*(x:ℂ)^(s+1)/(s*(s+1))
 have hkV:∀ s:ℂ,s≠1→F (starRingEnd ℂ s)=starRingEnd ℂ (F s):=fun s hs1=>by
  have hdz:deriv riemannZeta (starRingEnd ℂ s)=starRingEnd ℂ (deriv riemannZeta s):=by
   have hcomp:∀ z:ℂ,riemannZeta z=starRingEnd ℂ (riemannZeta (starRingEnd ℂ z)):=fun z=>by
    rw [riemannZeta_conj,RingHomCompTriple.comp_apply,RingHom.id_apply]
   have hd:=(differentiableAt_riemannZeta hs1).hasDerivAt
   have hd':HasDerivAt (fun z:ℂ=>starRingEnd ℂ (riemannZeta (starRingEnd ℂ z)))
    (starRingEnd ℂ (deriv riemannZeta s)) (starRingEnd ℂ s):=by
    have:=hd.conj_conj
    simpa [Function.comp_def] using this
   have ha3:(fun z:ℂ=>starRingEnd ℂ (riemannZeta (starRingEnd ℂ z)))=riemannZeta:=
    funext fun z=>(hcomp z).symm
   rw [ha3] at hd'
   exact hd'.deriv
  have hbn:(x:ℂ)^(starRingEnd ℂ s+1)=starRingEnd ℂ ((x:ℂ)^(s+1)):=by
   have hie:(x:ℂ).arg≠Real.pi:=by
    rw [Complex.arg_ofReal_of_nonneg hx0.le]; exact Real.pi_pos.ne
   have h:=Complex.conj_cpow (x:ℂ) (starRingEnd ℂ s+1) hie
   rw [Complex.conj_ofReal,map_add,map_one,RingHomCompTriple.comp_apply,RingHom.id_apply] at h
   exact h
  dsimp only [F]
  rw [hdz,riemannZeta_conj,hbn]
  simp
 have hfQ:Summable (fun ρ:ℂ=>(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))):=by
  refine Summable.of_norm_bounded (Qt.mul_left (x^(3/2:ℝ))) fun ρ=>?_
  by_cases hm:Qa ρ=0
  ·simp [hm]
  ·have hre:ρ.re=1/2:=Qk hRH ((Qi ρ).mp (Nat.pos_of_ne_zero hm))
   have hge:‖ρ‖≤‖ρ+1‖:=by
    have hsq:‖ρ‖^2≤‖ρ+1‖^2:=by
     rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.normSq_apply]
     simp [hre]; nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
   rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
   have hdm:(ρ+1).re=3/2:=by simp [hre]; norm_num
   rw [hdm]
   have hρ_pos:0<‖ρ‖:=norm_pos_iff.mpr fun h=>by rw [h] at hre; norm_num at hre
   calc (Qa ρ:ℝ)*x^(3/2:ℝ)/(‖ρ‖*‖ρ+1‖)
    ≤(Qa ρ:ℝ)*x^(3/2:ℝ)/(‖ρ‖*‖ρ‖):=by gcongr
    _=x^(3/2:ℝ)*((Qa ρ:ℝ)/‖ρ‖^2):=by rw [sq]; ring
 obtain ⟨Ch,hCh,hih⟩:=QbA hRH
 choose Tseq hdd hcY hhE hiB using hih
 let T:ℕ→ℝ:=fun k=>if h:10≤k then Tseq k h else 10
 have hbN:∀ k:ℕ,10≤k→
  (k:ℝ)≤T k∧T k≤(k:ℝ)+1∧(∀ ρ:ℂ,xi ρ=0→T k≠ρ.im)∧
  ∀ σ∈Set.Icc (-1/2:ℝ) 2,
   ‖-deriv riemannZeta ((σ:ℂ)+(T k:ℂ)*Complex.I)/
    riemannZeta ((σ:ℂ)+(T k:ℂ)*Complex.I)‖≤
    Ch*(Real.log ((k:ℝ)+12))^2:=fun k hk=>by
  simp only [T,dif_pos hk]
  exact ⟨hdd k hk,hcY k hk,hhE k hk,hiB k hk⟩
 have hka:∀ k:ℕ,10≤k→
  Qn F (-1/2) 2 (-(T k)) (T k)=
   2*Real.pi*Complex.I*
    ((x:ℂ)^2/2-Complex.log (2*Real.pi)*(x:ℂ)-
     ∑ ρ∈(Qb 0 (T k+2)).toFinset.filter
      (fun ρ=> |ρ.im| <T k),
      (Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))):=fun k hk=>by
  obtain ⟨hmV,hnf,hg2,_⟩:=hbN k hk
  have hq3:0<T k:=by linarith [show (10 : ℝ)≤(k:ℝ) by exact_mod_cast hk]
  let Zk:Finset ℂ:=(Qb 0 (T k+2)).toFinset.filter (fun ρ=> |ρ.im| <T k)
  let P:Finset ℂ:=insert 0 (insert 1 Zk)
  let res:ℂ→ℂ:=fun p=>
   if p=0 then -Complex.log (2*Real.pi)*(x:ℂ)
   else if p=1 then (x:ℂ)^2/2
   else -(Qa p:ℂ)*(x:ℂ)^(p+1)/(p*(p+1))
  have hen:(0:ℂ)∉Zk:=fun h=>by
   have:=((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp h).1).2
   rw [Qi,Qaz] at this; exact one_ne_zero this
  have hel:(1:ℂ)∉Zk:=fun h=>by
   have:=((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp h).1).2
   rw [Qi,QcA] at this; exact one_ne_zero this
  have hm5:∑ p∈P,res p=
   (x:ℂ)^2/2-Complex.log (2*Real.pi)*(x:ℂ)-
    ∑ ρ∈Zk,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
   have hmU:(0:ℂ)∉insert 1 Zk:=by simp [hen]
   rw [Finset.sum_insert hmU,Finset.sum_insert hel]
   have hkx:∑ p∈Zk,res p=
    -∑ ρ∈Zk,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
    rw [←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ hρ=>?_
    have hρ0:ρ≠0:=fun h=>hen (h▸hρ)
    have hρ1:ρ≠1:=fun h=>hel (h▸hρ)
    simp only [res,if_neg hρ0,if_neg hρ1]; ring
   simp only [res,↓reduceIte,(by norm_num : (1 : ℂ)≠0),hkx]
   ring
  rw [←hm5]
  refine Qak (by norm_num) (by linarith) P res ?_ ?_ ?_
  ·
   intro p hp
   rcases Finset.mem_insert.mp hp with rfl | hp'
   ·exact ⟨⟨by norm_num,by norm_num⟩,⟨by simp; linarith,by simp; linarith⟩⟩
   ·rcases Finset.mem_insert.mp hp' with rfl | hf4
    ·exact ⟨⟨by norm_num,by norm_num⟩,⟨by simp; linarith,by simp; linarith⟩⟩
    ·have hD:=((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hf4).1).2
     have hre:=Qk hRH ((Qi p).mp hD)
     have him:=abs_lt.mp (Finset.mem_filter.mp hf4).2
     exact ⟨⟨by linarith,by linarith⟩,him⟩
  ·
   intro s hs
   have hrR:-1/2≤ s.re∧s.re≤2:=hs.1.1
   have hnY:-(T k)≤ s.im∧s.im≤T k:=hs.1.2
   have hs0:s≠0:=fun h=>hs.2 (Finset.mem_coe.mpr (h▸Finset.mem_insert_self 0 _))
   have hs1:s≠1:=fun h=>hs.2 (Finset.mem_coe.mpr (h▸Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)))
   have hkM:s+1≠0:=fun h=>by
    have:=congrArg Complex.re h; simp at this; linarith
   have hde:riemannZeta s≠0:=fun hz=>by
    have hiS:s.re=1/2:=hRH s hz (fun ⟨n,hn⟩=>by
     have:=congrArg Complex.re hn; simp at this; linarith [Nat.cast_nonneg (α:=ℝ) n]) hs1
    have hii:xi s=0:=(Qab (by linarith) (by linarith)).mpr hz
    have hmQ: |s.im| <T k:=by
     have hle: |s.im| ≤T k:=abs_le.mpr hnY
     refine lt_of_le_of_ne hle fun heq=>?_
     rcases le_or_gt 0 s.im with hnn | hbw
     ·rw [abs_of_nonneg hnn] at heq; exact hg2 s hii heq.symm
     ·rw [abs_of_neg hbw] at heq
      have hnA:xi (starRingEnd ℂ s)=0:=by rw [Qdg,hii,_root_.map_zero]
      exact hg2 (starRingEnd ℂ s) hnA (by simp; linarith)
    have hjY:s∈Metric.closedBall (0:ℂ) (T k+2):=by
     rw [Metric.mem_closedBall,dist_zero_right]
     have:=Complex.norm_le_abs_re_add_abs_im s
     rw [hiS,abs_of_pos (by norm_num : (0 : ℝ)<1/2)] at this; linarith
    exact hs.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
     (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hjY,(Qi s).mpr hii⟩,hmQ⟩))))
   have hpg:DifferentiableAt ℂ riemannZeta s:=differentiableAt_riemannZeta hs1
   have hoP:DifferentiableAt ℂ (deriv riemannZeta) s:=
    (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).differentiableAt
     (isOpen_compl_singleton.mem_nhds hs1)
   have hp9:DifferentiableAt ℂ (fun u:ℂ=>(x:ℂ)^(u+1)) s:=
    (differentiableAt_const _).cpow (differentiableAt_id.add_const 1) (Or.inl (by simp [hx0]))
   exact (((hoP.neg.div hpg hde).mul hp9).div
    (differentiableAt_id.mul (differentiableAt_id.add_const 1))
    (mul_ne_zero hs0 hkM)).differentiableWithinAt
  ·
   intro p hp
   rcases Finset.mem_insert.mp hp with rfl | hp'
   ·
    let ψ:ℂ→ℂ:=fun s=>(-deriv riemannZeta s/riemannZeta s)*(x:ℂ)^(s+1)/(s+1)
    have hd_ψ:DifferentiableAt ℂ ψ 0:=by
     have hz0:riemannZeta 0≠0:=by rw [riemannZeta_zero]; norm_num
     have hdz:DifferentiableAt ℂ (deriv riemannZeta) 0:=
      (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).differentiableAt
       (isOpen_compl_singleton.mem_nhds (by norm_num))
     exact (((hdz.neg.div (differentiableAt_riemannZeta (by norm_num)) hz0).mul
      ((differentiableAt_const _).cpow (differentiableAt_id.add_const 1) (Or.inl (by simp [hx0])))).div
      (differentiableAt_id.add_const 1) (by norm_num))
    have hψ0:ψ 0=-Complex.log (2*Real.pi)*(x:ℂ):=by
     dsimp only [ψ]
     rw [deriv_riemannZeta_zero,riemannZeta_zero,zero_add,Complex.cpow_one,div_one]
     ring
    refine ⟨deriv ψ 0,?_⟩
    refine hd_ψ.hasDerivAt.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0:s≠0:=hs
    simp only [res,↓reduceIte,F,ψ,smul_eq_mul,hψ0,zero_add]
    field_simp [hs0]; ring
   ·rcases Finset.mem_insert.mp hp' with rfl | hf4
    ·
     let w:ℂ→ℂ:=fun s=>(x:ℂ)^(s+1)/(s*(s+1))
     have heo:DifferentiableAt ℂ w 1:=
      ((differentiableAt_const _).cpow (differentiableAt_id.add_const 1) (Or.inl (by simp [hx0]))).div
       (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (by norm_num)
     have hw1:w 1=(x:ℂ)^2/2:=by
      dsimp only [w]; rw [show (1:ℂ)+1=(2:ℕ) by norm_num,Complex.cpow_natCast]; ring
     have hos:DifferentiableAt ℂ (fun s=>deriv riemannZeta₁ s/riemannZeta₁ s) 1:=
      (differentiable_riemannZeta₁.deriv 1).div (differentiable_riemannZeta₁ 1)
       (by simp [riemannZeta₁_one])
     refine ⟨deriv w 1-(deriv riemannZeta₁ 1/riemannZeta₁ 1)*w 1,?_⟩
     have h1:Tendsto (fun s=>(w s-w 1)/(s-1)) (𝓝[≠] 1) (𝓝 (deriv w 1)):=
      (hasDerivAt_iff_tendsto_slope.mp heo.hasDerivAt).congr fun s=>by simp [slope_def_field]
     have h2:Tendsto (fun s=>(deriv riemannZeta₁ s/riemannZeta₁ s)*w s) (𝓝[≠] 1)
      (𝓝 ((deriv riemannZeta₁ 1/riemannZeta₁ 1)*w 1)):=
      (hos.continuousAt.mul heo.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
     refine (h1.sub h2).congr' ?_
     filter_upwards [log_deriv_riemannZeta_eq_neg_inv_sub_add,self_mem_nhdsWithin] with s hld hs
     have hs1:s-1≠0:=sub_ne_zero.mpr hs
     simp only [res,(by norm_num : (1 : ℂ)≠0),↓reduceIte,F] at*
     rw [show (-deriv riemannZeta s/riemannZeta s)*(x:ℂ)^(s+1)/(s*(s+1))=
      (-deriv riemannZeta s/riemannZeta s)*w s by dsimp only [w]; ring,
      neg_div,hld,←hw1]
     field_simp [hs1]
     ring
    ·
     have hD:=((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hf4).1).2
     have hre:=Qk hRH ((Qi p).mp hD)
     have hp0:p≠0:=fun h=>by rw [h] at hre; norm_num at hre
     have hp1:p≠1:=fun h=>by rw [h] at hre; norm_num at hre
     have hjI:p+1≠0:=fun h=>by have:=congrArg Complex.re h; simp [hre] at this; norm_num at this
     have hbF:analyticOrderAt riemannZeta p=(Qa p:ℕ∞):=by
      have hbM:analyticOrderAt riemannZeta p≠⊤:=fun hd7=>by
       have heq:Set.EqOn riemannZeta 0 ({1}ᶜ:Set ℂ):=
        analyticOn_riemannZeta.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
         (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected hp1
         (analyticOrderAt_eq_top.mp hd7)
       exact riemannZeta_ne_zero_of_one_le_re (by norm_num : (1 : ℝ)≤(2 : ℂ).re) (heq (by norm_num))
      rw [QW (by linarith) (by linarith),ENat.natCast_toNat hbM]
     obtain ⟨g,hcu,hgp,hbD⟩:=(analyticOn_riemannZeta p hp1).analyticOrderAt_eq_natCast.mp hbF
     let w:ℂ→ℂ:=fun s=>(x:ℂ)^(s+1)/(s*(s+1))
     have heo:DifferentiableAt ℂ w p:=
      ((differentiableAt_const _).cpow (differentiableAt_id.add_const 1) (Or.inl (by simp [hx0]))).div
       (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero hp0 hjI)
     have hia:DifferentiableAt ℂ (fun s=>deriv g s/g s) p:=
      (hcu.deriv.differentiableAt).div hcu.differentiableAt hgp
     refine ⟨-(Qa p:ℂ)*deriv w p-(deriv g p/g p)*w p,?_⟩
     have h1:Tendsto (fun s=>-(Qa p:ℂ)*((w s-w p)/(s-p))) (𝓝[≠] p)
      (𝓝 (-(Qa p:ℂ)*deriv w p)):=
      tendsto_const_nhds.mul ((hasDerivAt_iff_tendsto_slope.mp heo.hasDerivAt).congr fun s=>by simp [slope_def_field])
     have h2:Tendsto (fun s=>(deriv g s/g s)*w s) (𝓝[≠] p)
      (𝓝 ((deriv g p/g p)*w p)):=
      (hia.continuousAt.mul heo.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
     refine (h1.sub h2).congr' ?_
     have hji:∀ᶠ s in 𝓝 p,g s≠0:=hcu.continuousAt.eventually_ne hgp
     have hgc:∀ᶠ s in 𝓝 p,DifferentiableAt ℂ g s:=
      hcu.eventually_analyticAt.mono fun _ h=>h.differentiableAt
     have hkC:∀ᶠ s in 𝓝 p,riemannZeta=ᶠ[𝓝 s] fun u=>(u-p)^Qa p*g u:=by
      have:=hbD.eventually_nhds
      filter_upwards [this] with s hs
      filter_upwards [hs] with u hu; simpa [smul_eq_mul] using hu
     filter_upwards [nhdsWithin_le_nhds hkC,nhdsWithin_le_nhds hji,
      nhdsWithin_le_nhds hgc,self_mem_nhdsWithin] with s hsf hma hiV hs
     have hsp:s-p≠0:=sub_ne_zero.mpr hs
     have hfN:deriv riemannZeta s/riemannZeta s=
      (Qa p:ℂ)/(s-p)+deriv g s/g s:=by
      rw [hsf.deriv_eq,hsf.self_of_nhds]
      dsimp only
      have hmT:HasDerivAt (fun u:ℂ=>(u-p)^Qa p)
       ((Qa p:ℂ)*(s-p)^(Qa p-1)) s:=by
       simpa using ((hasDerivAt_id s).sub_const p).fun_pow (Qa p)
      have hnb:=hmT.fun_mul hiV.hasDerivAt
      rw [hnb.deriv]
      have haL:1≤Qa p:=hD
      have hqI:(s-p)^Qa p≠0:=pow_ne_zero _ hsp
      have hfz:(s-p)^Qa p=(s-p)^(Qa p-1)*(s-p):=by
       conv_lhs=>rw [←Nat.sub_add_cancel haL,pow_succ]
      rw [hfz]
      have hbP:(s-p)^(Qa p-1)≠0:=pow_ne_zero _ hsp
      have h1:(Qa p:ℂ)*(s-p)^(Qa p-1)*g s/
       ((s-p)^(Qa p-1)*(s-p)*g s)=(Qa p:ℂ)/(s-p):=by
       rw [mul_div_mul_right _ _ hma,mul_comm (Qa p:ℂ),mul_div_mul_left _ _ hbP]
      have h2:(s-p)^(Qa p-1)*(s-p)*deriv g s/
       ((s-p)^(Qa p-1)*(s-p)*g s)=deriv g s/g s:=
       mul_div_mul_left _ _ (mul_ne_zero hbP hsp)
      rw [add_div,h1,h2]
     simp only [res,if_neg hp0,if_neg hp1,F]
     rw [show (-deriv riemannZeta s/riemannZeta s)*(x:ℂ)^(s+1)/(s*(s+1))=
      (-deriv riemannZeta s/riemannZeta s)*w s by dsimp only [w]; ring,
      show -(Qa p:ℂ)*(x:ℂ)^(p+1)/(p*(p+1))=-(Qa p:ℂ)*w p by dsimp only [w]; ring,
      neg_div,hfN]
     field_simp [hsp]
     ring
 have hgC:Tendsto (fun k:ℕ=>
  (∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+(-(T k):ℂ)*Complex.I))-
  (∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((T k):ℂ)*Complex.I))) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a:=fun k:ℕ=>
   5*Ch*(Real.log ((k:ℝ)+12))^2*x^3/(k:ℝ)^2) ?_ ?_
  ·filter_upwards [eventually_ge_atTop 10] with k hk
   obtain ⟨hmV,hnf,_,hTb⟩:=hbN k hk
   have hbs:(0:ℝ)<(k:ℝ):=Nat.cast_pos.mpr (by omega)
   have hdh:∀ ε:ℝ,(ε=1∨ε=-1)→
    ‖∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((ε*T k:ℝ):ℂ)*Complex.I)‖≤
     (5/2:ℝ)*Ch*(Real.log ((k:ℝ)+12))^2*x^3/(k:ℝ)^2:=fun ε hε=>by
    have hpt:∀ σ∈Set.uIoc (-1/2:ℝ) 2,
     ‖F ((σ:ℂ)+((ε*T k:ℝ):ℂ)*Complex.I)‖≤
      Ch*(Real.log ((k:ℝ)+12))^2*x^3/(k:ℝ)^2:=fun σ hσ=>by
     rw [Set.uIoc_of_le (by norm_num)] at hσ
     have hσIcc:σ∈Set.Icc (-1/2:ℝ) 2:=⟨hσ.1.le,hσ.2⟩
     have hbu:‖F ((σ:ℂ)+((ε*T k:ℝ):ℂ)*Complex.I)‖=
      ‖F ((σ:ℂ)+((T k:ℝ):ℂ)*Complex.I)‖:=by
      rcases hε with rfl | rfl
      ·simp
      ·have hc:(σ:ℂ)+(((-1)*T k:ℝ):ℂ)*Complex.I=
        starRingEnd ℂ ((σ:ℂ)+((T k:ℝ):ℂ)*Complex.I):=by simp
       have hbP:(σ:ℂ)+((T k:ℝ):ℂ)*Complex.I≠1:=fun h=>by
        have:=congrArg Complex.im h; simp at this; linarith
       rw [hc,hkV _ hbP,Complex.norm_conj]
     rw [hbu]
     dsimp only [F]
     rw [norm_div,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
     have hre:((σ:ℂ)+((T k:ℝ):ℂ)*Complex.I+1).re=σ+1:=by simp
     rw [hre]
     have hob:x^(σ+1)≤x^3:=by
      rw [←Real.rpow_ofNat]; exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [hσIcc.2])
     have hd1:(k:ℝ)≤‖(σ:ℂ)+((T k:ℝ):ℂ)*Complex.I‖:=by
      have:=Complex.abs_im_le_norm ((σ:ℂ)+((T k:ℝ):ℂ)*Complex.I)
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
       Complex.ofReal_re,Complex.I_im,mul_one,add_zero,zero_add,
       abs_of_pos (by linarith : 0<T k)] at this
      linarith
     have hd2:(k:ℝ)≤‖(σ:ℂ)+((T k:ℝ):ℂ)*Complex.I+1‖:=by
      have:=Complex.abs_im_le_norm ((σ:ℂ)+((T k:ℝ):ℂ)*Complex.I+1)
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
       Complex.ofReal_re,Complex.I_im,mul_one,add_zero,zero_add,Complex.one_im,
       abs_of_pos (by linarith : 0<T k)] at this
      linarith
     have had:(k:ℝ)^2≤‖(σ:ℂ)+((T k:ℝ):ℂ)*Complex.I‖*
      ‖(σ:ℂ)+((T k:ℝ):ℂ)*Complex.I+1‖:=by
      rw [sq]; exact mul_le_mul hd1 hd2 hbs.le (norm_nonneg _)
     exact div_le_div₀ (by positivity) (mul_le_mul (hTb σ hσIcc) hob (by positivity) (by positivity))
      (by positivity) had
    have hni:=intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |(2:ℝ)-(-1/2)| =5/2 by norm_num] at hni
    exact hni.trans (le_of_eq (by ring))
   rw [Real.norm_of_nonneg (norm_nonneg _)]
   have h1:=hdh (-1) (Or.inr rfl)
   have h2:=hdh 1 (Or.inl rfl)
   simp only [neg_one_mul,one_mul,Complex.ofReal_neg] at h1 h2
   calc ‖(∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+(-(T k):ℂ)*Complex.I))-
         ∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((T k):ℂ)*Complex.I)‖
    ≤‖∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+(-(T k):ℂ)*Complex.I)‖+
         ‖∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((T k):ℂ)*Complex.I)‖:=norm_sub_le _ _
    _≤_:=add_le_add h1 h2
    _=5*Ch*(Real.log ((k:ℝ)+12))^2*x^3/(k:ℝ)^2:=by ring
  ·
   refine squeeze_zero_norm' (a:=fun k:ℕ=>(80*Ch*x^3)*((k:ℝ)^(-(1:ℝ)))) ?_ ?_
   ·filter_upwards [eventually_ge_atTop 12] with k hk
    have hr4:(12:ℝ)≤(k:ℝ):=by exact_mod_cast hk
    have hat:Real.log ((k:ℝ)+12)≤4*(k:ℝ)^(1/2:ℝ):=by
     have h1:Real.log ((k:ℝ)+12)≤Real.log (2*(k:ℝ)):=
      Real.log_le_log (by linarith) (by linarith)
     have h2:Real.log (2*(k:ℝ))=Real.log 2+2*Real.log ((k:ℝ)^(1/2:ℝ)):=by
      rw [Real.log_mul (by norm_num) (by linarith),Real.log_rpow (by linarith)]; ring
     have h3:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : (0 : ℝ)<(k : ℝ)) (1/2))
     have haC:Real.log 2≤1:=by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
     linarith [Real.rpow_nonneg (by linarith : (0 : ℝ)≤(k : ℝ)) (1/2)]
    have hqY:(Real.log ((k:ℝ)+12))^2≤16*(k:ℝ):=by
     have h1:(Real.log ((k:ℝ)+12))^2≤(4*(k:ℝ)^(1/2:ℝ))^2:=
      sq_le_sq' (by linarith [Real.log_nonneg (by linarith : (1 : ℝ)≤(k : ℝ)+12)]) hat
     refine h1.trans (le_of_eq ?_)
     rw [mul_pow,show ((k:ℝ)^(1/2:ℝ))^2=(k:ℝ) by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by linarith)]; norm_num]
     norm_num
    rw [Real.norm_of_nonneg (by positivity)]
    calc 5*Ch*(Real.log ((k:ℝ)+12))^2*x^3/(k:ℝ)^2
     ≤5*Ch*(16*(k:ℝ))*x^3/(k:ℝ)^2:=by gcongr
     _=(80*Ch*x^3)*((k:ℝ)^(-(1:ℝ))):=by
          rw [Real.rpow_neg_one]; field_simp [(by linarith : (k : ℝ)≠0)]; ring
   ·have hal:Tendsto (fun k:ℕ=>((k:ℝ))^(-(1:ℝ))) atTop (𝓝 0):=
     (tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x:=80*Ch*x^3)).mul hal
 have hbS:Tendsto T atTop atTop:=
  tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop 10] with k hk; exact (hbN k hk).1)
   tendsto_natCast_atTop_atTop
 have hlK:Integrable (fun t:ℝ=>F ((2:ℂ)+(t:ℂ)*Complex.I)):=by
  have hak:Continuous (fun t:ℝ=>F ((2:ℂ)+(t:ℂ)*Complex.I)):=by
   have haT:DifferentiableOn ℂ riemannZeta {s:ℂ | 1<s.re}:=
    fun s hs=>(differentiableAt_riemannZeta (fun h=>by rw [h] at hs; norm_num at hs)).differentiableWithinAt
   have hcd:Continuous (fun t:ℝ=>deriv riemannZeta ((2:ℂ)+(t:ℂ)*Complex.I)):=
    (haT.deriv (isOpen_lt continuous_const Complex.continuous_re)).continuousOn.comp_continuous
     (by fun_prop) (fun t=>by simp)
   have hcz:Continuous (fun t:ℝ=>riemannZeta ((2:ℂ)+(t:ℂ)*Complex.I)):=
    haT.continuousOn.comp_continuous (by fun_prop) (fun t=>by simp)
   refine ((hcd.neg.div hcz fun t=>riemannZeta_ne_zero_of_one_le_re (by simp)).mul
    (continuous_const.cpow (by fun_prop) fun _=>Or.inl (by simp [hx0]))).div (by fun_prop) fun t h=>?_
   rcases mul_eq_zero.mp h with h1 | h2
   ·have:=congrArg Complex.re h1; simp at this
   ·have:=congrArg Complex.re h2; simp at this; norm_num at this
  have hgu:Integrable (fun t:ℝ=>(1:ℝ)/(4+t^2)):=
   (QP (by norm_num : (0 : ℝ)<2)).1.congr (Eventually.of_forall fun t=>by norm_num)
  refine (hgu.const_mul (6*x^3)).mono'
   hak.aestronglyMeasurable (Eventually.of_forall fun t=>?_)
  dsimp only [F]
  rw [norm_div,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre:((2:ℂ)+(t:ℂ)*Complex.I+1).re=3:=by simp; norm_num
  rw [hre,Real.rpow_ofNat,mul_one_div]
  have h1:4+t^2≤‖(2:ℂ)+(t:ℂ)*Complex.I‖^2:=by
   rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; simp; nlinarith
  have h2:4+t^2≤‖(2:ℂ)+(t:ℂ)*Complex.I+1‖^2:=by
   rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; simp; nlinarith
  have had:4+t^2≤‖(2:ℂ)+(t:ℂ)*Complex.I‖*‖(2:ℂ)+(t:ℂ)*Complex.I+1‖:=
   (sq_le_sq₀ (by positivity) (by positivity)).mp (by rw [sq,mul_pow]; exact mul_le_mul h1 h2 (by positivity) (sq_nonneg _))
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
   (QV (by simp; norm_num)) (by positivity)) (by positivity) had
 have hf9:Integrable (fun t:ℝ=>F (-1/2+(t:ℂ)*Complex.I)):=by
  have hao:=Qad.1.const_mul (Real.sqrt x)
  have hak:Continuous (fun t:ℝ=>F (-1/2+(t:ℂ)*Complex.I)):=by
   have haT:DifferentiableOn ℂ riemannZeta {s:ℂ | s.re<0}:=
    fun s hs=>(differentiableAt_riemannZeta (fun h=>by rw [h] at hs; norm_num at hs)).differentiableWithinAt
   have hde:∀ t:ℝ,riemannZeta (-1/2+(t:ℂ)*Complex.I)≠0:=fun t h=>by
    have hs0:-1/2+(t:ℂ)*Complex.I≠0:=fun h0=>by have:=congrArg Complex.re h0; simp at this
    have hs1:-1/2+(t:ℂ)*Complex.I≠1:=fun h1=>by have:=congrArg Complex.re h1; simp at this; norm_num at this
    have hGs:∀ m:ℕ,(-1/2+(t:ℂ)*Complex.I)/2≠-(m:ℂ):=fun m hm=>by
     have hre:=congrArg Complex.re hm
     have:((-1/2+(t:ℂ)*Complex.I)/2).re=-1/4:=by simp; ring
     rw [this,Complex.neg_re,Complex.natCast_re] at hre
     have hm0:m=0:=Nat.lt_one_iff.mp (by exact_mod_cast (show (m:ℝ)<1 by linarith))
     rw [hm0,Nat.cast_zero] at hre; norm_num at hre
    have hGR:Complex.Gammaℝ (-1/2+(t:ℂ)*Complex.I)≠0:=by
     rw [Complex.Gammaℝ_def]
     exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
      (Complex.Gamma_ne_zero hGs)
    have hxi:=Qq hs0 hs1 hGR
    rw [h,mul_zero] at hxi; exact QI (by simp; norm_num) hxi
   have hcd:Continuous (fun t:ℝ=>deriv riemannZeta (-1/2+(t:ℂ)*Complex.I)):=
    (haT.deriv (isOpen_lt Complex.continuous_re continuous_const)).continuousOn.comp_continuous
     (by fun_prop) (fun t=>by simp; norm_num)
   have hcz:Continuous (fun t:ℝ=>riemannZeta (-1/2+(t:ℂ)*Complex.I)):=
    haT.continuousOn.comp_continuous (by fun_prop) (fun t=>by simp; norm_num)
   refine ((hcd.neg.div hcz hde).mul
    (continuous_const.cpow (by fun_prop) fun _=>Or.inl (by simp [hx0]))).div (by fun_prop) fun t h=>?_
   rcases mul_eq_zero.mp h with h1 | h2
   ·have:=congrArg Complex.re h1; simp at this
   ·have:=congrArg Complex.re h2; simp at this; norm_num at this
  refine hao.mono' hak.aestronglyMeasurable (Eventually.of_forall fun t=>?_)
  dsimp only [F]
  rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre:(-1/2+(t:ℂ)*Complex.I+1).re=1/2:=by simp; norm_num
  have hbG:‖(-1/2+(t:ℂ)*Complex.I)*(-1/2+(t:ℂ)*Complex.I+1)‖=t^2+1/4:=by
   have hp:(-1/2+(t:ℂ)*Complex.I)*(-1/2+(t:ℂ)*Complex.I+1)=-(((t^2+1/4:ℝ):ℂ)):=by
    push_cast; linear_combination t^2*Complex.I_sq
   rw [hp,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [hre,←Real.sqrt_eq_rpow,hbG]
  calc ‖-deriv riemannZeta (-1/2+(t:ℂ)*Complex.I)/riemannZeta (-1/2+(t:ℂ)*Complex.I)‖*
        Real.sqrt x/(t^2+1/4)
   ≤(Real.log (|t| /2+2)+19)*Real.sqrt x/(t^2+1/4):=by
        gcongr; exact Qah t
   _=Real.sqrt x*((Real.log (|t| /2+2)+19)/(t^2+1/4)):=by ring
 have hkg:Tendsto (fun k:ℕ=>∫ t:ℝ in (-(T k))..(T k),F ((2:ℂ)+(t:ℂ)*Complex.I))
  atTop (𝓝 (∫ t:ℝ,F ((2:ℂ)+(t:ℂ)*Complex.I))):=
  intervalIntegral_tendsto_integral hlK (tendsto_neg_atTop_atBot.comp hbS) hbS
 have hkz:Tendsto (fun k:ℕ=>∫ t:ℝ in (-(T k))..(T k),F (-1/2+(t:ℂ)*Complex.I))
  atTop (𝓝 (∫ t:ℝ,F (-1/2+(t:ℂ)*Complex.I))):=
  intervalIntegral_tendsto_integral hf9 (tendsto_neg_atTop_atBot.comp hbS) hbS
 have hcF:Tendsto (fun k:ℕ=>Qn F (-1/2) 2 (-(T k)) (T k)) atTop
  (𝓝 (Complex.I*(∫ t:ℝ,F ((2:ℂ)+(t:ℂ)*Complex.I))-
   Complex.I*(∫ t:ℝ,F (-1/2+(t:ℂ)*Complex.I)))):=by
  have h1:=(hgC.add ((tendsto_const_nhds (x:=Complex.I)).mul hkg)).sub
   ((tendsto_const_nhds (x:=Complex.I)).mul hkz)
  simpa [Qn] using h1
 have hfJ:Tendsto (fun k:ℕ=>
  ∑ ρ∈(Qb 0 (T k+2)).toFinset.filter (fun ρ=> |ρ.im| <T k),
   (Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))
  atTop (𝓝 (∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))):=by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S,hS⟩:=(Metric.tendsto_atTop.mp hfQ.hasSum) ε hε
  let S':=S.filter (fun ρ=>0<Qa ρ)
  obtain ⟨K,hK⟩:∃ K:ℕ,10≤K∧∀ ρ∈S', |ρ.im| <(K:ℝ):=by
   by_cases hne:S'.Nonempty
   ·obtain ⟨M,hM⟩:=exists_nat_gt (S'.sup' hne fun ρ=> |ρ.im|)
    exact ⟨max 10 M,le_max_left _ _,fun ρ hρ=>
     (Finset.le_sup' (f:=fun ρ=> |ρ.im|) hρ).trans_lt
      (hM.trans_le (by exact_mod_cast le_max_right 10 M))⟩
   ·rw [Finset.not_nonempty_iff_eq_empty] at hne; exact ⟨10,le_rfl,by simp [hne]⟩
  refine ⟨K,fun k hk=>?_⟩
  have hpA:10≤k:=hK.1.trans hk
  let Zk:=(Qb 0 (T k+2)).toFinset.filter (fun ρ=> |ρ.im| <T k)
  have hdx:∑ ρ∈Zk,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))=
   ∑ ρ∈Zk∪S,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
   refine Finset.sum_subset Finset.subset_union_left fun ρ hρU hρnot=>?_
   rcases Finset.mem_union.mp hρU with hZ | hn5
   ·exact absurd hZ hρnot
   ·by_cases hm:Qa ρ=0
    ·simp [hm]
    ·exfalso; apply hρnot
     have hD:0<Qa ρ:=Nat.pos_of_ne_zero hm
     have hre:=Qk hRH ((Qi ρ).mp hD)
     have him: |ρ.im| <T k:=
      (hK.2 ρ (Finset.mem_filter.mpr ⟨hn5,hD⟩)).trans_le
       ((Nat.cast_le.mpr hk).trans (hbN k hpA).1)
     have hfU:ρ∈Metric.closedBall (0:ℂ) (T k+2):=by
      rw [Metric.mem_closedBall,dist_zero_right]
      have:=Complex.norm_le_abs_re_add_abs_im ρ
      rw [hre,abs_of_pos (by norm_num : (0 : ℝ)<1/2)] at this; linarith
     exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hfU,hD⟩,him⟩
  rw [hdx]
  exact hS (Zk∪S) Finset.subset_union_right
 have hbq:Tendsto (fun k:ℕ=>Qn F (-1/2) 2 (-(T k)) (T k)) atTop
  (𝓝 (2*Real.pi*Complex.I*
   ((x:ℂ)^2/2-Complex.log (2*Real.pi)*(x:ℂ)-
    ∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))))):=
  (tendsto_const_nhds.mul (tendsto_const_nhds.sub hfJ)).congr'
   (by filter_upwards [eventually_ge_atTop 10] with k hk; exact (hka k hk).symm)
 have hkq:=tendsto_nhds_unique hcF hbq
 have hiD:(2*Real.pi*Complex.I:ℂ)≠0:=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
 have hpi:(2*Real.pi:ℂ)≠0:=mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
 have hky:=Qcj hx
 have hF2:(1/(2*Real.pi:ℂ))*∫ t:ℝ,F ((2:ℂ)+(t:ℂ)*Complex.I)=(Qm x:ℂ):=by
  rw [hky]; congr 1; refine integral_congr_ae (Eventually.of_forall fun t=>?_)
  dsimp only [F]; congr 1
  ·congr 1; congr 1; ring
  ·ring
 have hFm:(1/(2*Real.pi:ℂ))*∫ t:ℝ,F (-1/2+(t:ℂ)*Complex.I)=Qp x:=by
  unfold Qp; congr 1; refine integral_congr_ae (Eventually.of_forall fun t=>?_)
  dsimp only [F]; congr 1
  ·congr 1; congr 1; ring
  ·ring
 have hcQ:∀ A B:ℂ,(1/(2*Real.pi:ℂ))*A-(1/(2*Real.pi:ℂ))*B=
  (Complex.I*A-Complex.I*B)/(2*Real.pi*Complex.I):=fun A B=>by
  field_simp [hpi,Complex.I_ne_zero]
 have hbO:(Qm x:ℂ)-Qp x=
  (x:ℂ)^2/2-Complex.log (2*Real.pi)*(x:ℂ)-
   ∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
  rw [←hF2,←hFm,hcQ,hkq,mul_div_cancel_left₀ _ hiD]
 linear_combination hbO
theorem Qa0 (hRH:RiemannHypothesis):
 ∀ x:ℝ,3000≤x→
  |Qm x-x^2/2+Real.log (2*Real.pi)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2):=by
 intro x hx
 have hx1:1≤x:=by linarith
 have hx0:0<x:=by linarith
 have hbE:=QaN hRH hx1
 have hac:((Qm x-x^2/2+Real.log (2*Real.pi)*x:ℝ):ℂ)=
  -(∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))+Qp x:=by
  have hag:Complex.log (2*Real.pi)=((Real.log (2*Real.pi):ℝ):ℂ):=by
   rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_log (by positivity)]
  rw [hag] at hbE
  push_cast
  linear_combination hbE
 have hbu: |Qm x-x^2/2+Real.log (2*Real.pi)*x| =
  ‖-(∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))+Qp x‖:=by
  rw [←hac,Complex.norm_real,Real.norm_eq_abs]
 rw [hbu]
 have hg9:‖∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))‖≤
  (49/1000:ℝ)*x^((3:ℝ)/2):=by
  have ham:∀ ρ:ℂ,
   ‖(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))‖≤
    x^((3:ℝ)/2)*((Qa ρ:ℝ)/‖ρ‖^2):=fun ρ=>by
   by_cases hm:Qa ρ=0
   ·simp [hm]
   ·have hre:=Qk hRH ((Qi ρ).mp (Nat.pos_of_ne_zero hm))
    have hge:‖ρ‖≤‖ρ+1‖:=(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
     rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.normSq_apply]; simp [hre]; nlinarith)
    have hρ_pos:0<‖ρ‖:=norm_pos_iff.mpr fun h=>by rw [h] at hre; norm_num at hre
    rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hx0,
     show (ρ+1).re=(3:ℝ)/2 by simp [hre]; norm_num]
    calc (Qa ρ:ℝ)*x^((3:ℝ)/2)/(‖ρ‖*‖ρ+1‖)
     ≤(Qa ρ:ℝ)*x^((3:ℝ)/2)/(‖ρ‖*‖ρ‖):=by gcongr
     _=x^((3:ℝ)/2)*((Qa ρ:ℝ)/‖ρ‖^2):=by rw [sq]; ring
  have hao:=Qt.mul_left (x^((3:ℝ)/2))
  have hns:=hao.of_nonneg_of_le (fun _=>norm_nonneg _) ham
  calc ‖∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))‖
   ≤∑' ρ:ℂ,x^((3:ℝ)/2)*((Qa ρ:ℝ)/‖ρ‖^2):=
        (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum ham hns hao)
   _=x^((3:ℝ)/2)*∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2:=tsum_mul_left
   _≤x^((3:ℝ)/2)*(49/1000:ℝ):=by
        gcongr; exact (Qaf hRH).le
   _=(49/1000:ℝ)*x^((3:ℝ)/2):=by ring
 have hko:‖Qp x‖≤(22/3000:ℝ)*x^((3:ℝ)/2):=by
  refine (QaL hx1).trans ?_
  have haj:x^((3:ℝ)/2)=x*Real.sqrt x:=by
   rw [show ((3:ℝ)/2)=1+1/2 by norm_num,Real.rpow_add hx0,Real.rpow_one,
    ←Real.sqrt_eq_rpow]
  rw [haj]
  nlinarith [Real.sqrt_nonneg x]
 exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [Real.rpow_nonneg hx0.le ((3:ℝ)/2)])
private lemma Qu:Monotone Qc:=by
 intro a b hab
 unfold Qc
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))
  fun _ _ _=>ArithmeticFunction.vonMangoldt_nonneg
private lemma QaZ (x:ℝ):0≤Qc x:=
 Finset.sum_nonneg fun _ _=>ArithmeticFunction.vonMangoldt_nonneg
private lemma Qap (a b:ℝ):
 Qm b-Qm a=∫ u:ℝ in a..b,Qc u:=by
 unfold Qm
 have h:=intervalIntegral.integral_add_adjacent_intervals
  (a:=(0:ℝ)) (b:=a) (c:=b)
  (Qu.intervalIntegrable (μ:=volume)) (Qu.intervalIntegrable (μ:=volume))
 linarith
private lemma QF (hRH:RiemannHypothesis) {u:ℝ} (hu:3000≤u):
 |Qm u-u^2/2| ≤u^((3:ℝ)/2):=by
 have hu0:0<u:=by linarith
 have h1:=Qa0 hRH u hu
 have hcO:0<Real.log (2*Real.pi):=
  Real.log_pos (by linarith [Real.pi_gt_three])
 have hat:Real.log (2*Real.pi)≤2:=by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have he:=Real.exp_one_gt_d9
  have he2:Real.exp 2=Real.exp 1*Real.exp 1:=by rw [←Real.exp_add]; norm_num
  rw [he2]
  nlinarith [Real.pi_lt_d4]
 have hrI:u≤(1/50:ℝ)*u^((3:ℝ)/2):=by
  have haj:u^((3:ℝ)/2)=u*Real.sqrt u:=by
   rw [show ((3:ℝ)/2)=1+1/2 by norm_num,Real.rpow_add hu0,Real.rpow_one,←Real.sqrt_eq_rpow]
  have hsq:(50:ℝ)≤Real.sqrt u:=by
   rw [Real.le_sqrt (by norm_num) hu0.le]; linarith
  rw [haj]; nlinarith
 have haO: |Qm u-u^2/2| ≤
  |Qm u-u^2/2+Real.log (2*Real.pi)*u| + |Real.log (2*Real.pi)*u| :=by
  calc |Qm u-u^2/2|
   = |(Qm u-u^2/2+Real.log (2*Real.pi)*u)-Real.log (2*Real.pi)*u| :=by ring_nf
   _≤_:=abs_sub _ _
 rw [abs_of_pos (mul_pos hcO hu0)] at haO
 nlinarith [Real.rpow_nonneg hu0.le ((3:ℝ)/2)]
private lemma Qb3 (hRH:RiemannHypothesis) {x:ℝ} (hx:6000≤x):
 |Qc x-x| ≤5*x^((3:ℝ)/4):=by
 have hx0:0<x:=by linarith
 let h:ℝ:=x^((3:ℝ)/4)
 have hh0:0<h:=Real.rpow_pos_of_pos hx0 _
 have hh2:h^2=x^((3:ℝ)/2):=by
  dsimp only [h]; rw [←Real.rpow_natCast,←Real.rpow_mul hx0.le]; norm_num
 have hh4:h^4=x^3:=by
  dsimp only [h]; rw [←Real.rpow_natCast,←Real.rpow_mul hx0.le]; norm_num
 have hoV:h≤x/2:=by
  by_contra hlt; push Not at hlt
  have h4:(x/2)^4<h^4:=pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  rw [hh4] at h4
  have:x^4/16<x^3:=by linarith
  have:x^3*(x-16)<0:=by linarith
  nlinarith [pow_pos hx0 3]
 have hxm:3000≤x-h:=by linarith
 have hxp:3000≤x+h:=by linarith
 have hEx:=abs_le.mp (QF hRH (by linarith : 3000≤x))
 have hlI:=abs_le.mp (QF hRH hxp)
 have hsg:=abs_le.mp (QF hRH hxm)
 have hq6:(x+h)^((3:ℝ)/2)≤3*x^((3:ℝ)/2):=by
  have h1:(x+h)^((3:ℝ)/2)≤(2*x)^((3:ℝ)/2):=
   Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  rw [Real.mul_rpow (by norm_num) hx0.le] at h1
  have h2:(2:ℝ)^((3:ℝ)/2)≤3:=by
   have hsq:((2:ℝ)^((3:ℝ)/2))^2≤3^2:=by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]; norm_num
   exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
  nlinarith [Real.rpow_nonneg hx0.le ((3:ℝ)/2)]
 have hqV:(x-h)^((3:ℝ)/2)≤x^((3:ℝ)/2):=
  Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
 have hup:h*Qc x≤Qm (x+h)-Qm x:=by
  rw [Qap]
  calc h*Qc x=∫ _:ℝ in x..(x+h),Qc x:=by
        rw [intervalIntegral.integral_const,smul_eq_mul]; ring
   _≤∫ u:ℝ in x..(x+h),Qc u:=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
         Qu.intervalIntegrable fun u hu=>Qu hu.1
 have hlo:Qm x-Qm (x-h)≤h*Qc x:=by
  rw [Qap]
  calc ∫ u:ℝ in (x-h)..x,Qc u
   ≤∫ _:ℝ in (x-h)..x,Qc x:=
        intervalIntegral.integral_mono_on (by linarith) Qu.intervalIntegrable
         intervalIntegrable_const fun u hu=>Qu hu.2
   _=h*Qc x:=by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
 have hqO:h*x^((3:ℝ)/4)=x^((3:ℝ)/2):=by
  dsimp only [h]; rw [←Real.rpow_add hx0]; norm_num
 rw [abs_le]
 constructor
 ·have:h*-(5*x^((3:ℝ)/4))≤h*(Qc x-x):=by nlinarith
  exact le_of_mul_le_mul_left this hh0
 ·have:h*(Qc x-x)≤h*(5*x^((3:ℝ)/4)):=by nlinarith
  exact le_of_mul_le_mul_left this hh0
theorem QD (hRH:RiemannHypothesis):
 ∀ x:ℝ,1≤x→IntegrableOn (fun u=>(Qc u-u)/u^2) (Set.Ioi x):=by
 intro x hx
 have haz:Measurable (fun u:ℝ=>(Qc u-u)/u^2):=
  (Qu.measurable.sub measurable_id).div (measurable_id.pow_const 2)
 have hbj:IntegrableOn (fun u:ℝ=>(Qc u-u)/u^2) (Set.Ioi 6000):=by
  have hao:=(integrableOn_Ioi_rpow_of_lt (by norm_num : -(5/4 : ℝ)< -1)
   (by norm_num : (0 : ℝ)<6000)).const_mul 5
  refine hao.mono' haz.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hme:(6000:ℝ)≤u:=le_of_lt hu
  have hu0:0<u:=by linarith
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos hu0)]
  calc |Qc u-u| /u^2
   ≤(5*u^((3:ℝ)/4))/u^2:=
        div_le_div_of_nonneg_right (Qb3 hRH hme) (sq_nonneg u)
   _=5*u^(-(5/4:ℝ)):=by
        rw [mul_div_assoc,←Real.rpow_natCast u 2,←Real.rpow_sub hu0]; norm_num
 by_cases hx6:6000≤x
 ·exact hbj.mono_set (Set.Ioi_subset_Ioi hx6)
 ·push Not at hx6
  have hi2:IntegrableOn (fun u:ℝ=>(Qc u-u)/u^2) (Set.Ioc x 6000):=by
   refine (integrableOn_const (C:=Qc 6000+6000) (by simp)).mono'
    haz.aestronglyMeasurable ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
   have hu1:1≤u:=by linarith [hu.1]
   have hu6:u≤6000:=hu.2
   rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0<u^2)]
   have haG: |Qc u-u| ≤Qc 6000+6000:=by
    have h1:0≤Qc u:=QaZ u
    have h2:Qc u≤Qc 6000:=Qu hu6
    rw [abs_le]; constructor<;>linarith
   calc |Qc u-u| /u^2≤ |Qc u-u| /1:=
         div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by nlinarith)
    _= |Qc u-u| :=div_one _
    _≤Qc 6000+6000:=haG
  refine (hi2.union hbj).mono_set fun u hu=>?_
  by_cases hu6:u≤6000
  ·exact Or.inl ⟨hu,hu6⟩
  ·exact Or.inr (lt_of_not_ge hu6)
private lemma QcQ (hRH:RiemannHypothesis) {x:ℝ} (hx:1≤x):
 Qag x=-(Qm x-x^2/2)/x^2+
  2*∫ t:ℝ in Set.Ioi x,(Qm t-t^2/2)/t^3:=by
 let E:ℝ→ℝ:=fun u=>Qm u-u^2/2
 have hfk:∀ a b:ℝ,E b-E a=∫ u:ℝ in a..b,(Qc u-u):=fun a b=>by
  have h1:=Qap a b
  have h2:∫ u:ℝ in a..b,u=b^2/2-a^2/2:=by rw [integral_id]; ring
  have hid:IntervalIntegrable (fun u:ℝ=>u) volume a b:=continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_sub (Qu.intervalIntegrable (μ:=volume)) hid,h2]
  dsimp only [E]; linarith
 have heH:∀ a b:ℝ,0<a→a≤b→
  ∫ t:ℝ in a..b,(2:ℝ)/t^3=1/a^2-1/b^2:=fun a b ha hab=>by
  have hd:∀ t∈Set.uIcc a b,HasDerivAt (fun u:ℝ=>-(1/u^2)) (2/t^3) t:=fun t ht=>by
   rw [Set.uIcc_of_le hab] at ht
   have ht0:t≠0:=(ha.trans_le ht.1).ne'
   have haj:HasDerivAt (fun u:ℝ=>u^2) (2*t) t:=by
    simpa using (hasDerivAt_id t).fun_pow 2
   have haE:=(haj.inv (pow_ne_zero 2 ht0)).fun_neg
   refine haE.congr_of_eventuallyEq (Eventually.of_forall fun u=>by simp [one_div]) |>.congr_deriv ?_
   field_simp [ht0]
  have hc:ContinuousOn (fun t:ℝ=>(2:ℝ)/t^3) (Set.uIcc a b):=by
   rw [Set.uIcc_of_le hab]
   exact continuousOn_const.div (continuousOn_id.pow 3) fun t ht=>pow_ne_zero 3 (ha.trans_le ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]; ring
 have hkj:ContinuousOn E (Set.Ici (0:ℝ)):=by
  intro u hu
  have h1:ContinuousWithinAt Qm (Set.Ici 0) u:=by
   have hc:Continuous (fun v:ℝ=>∫ s:ℝ in (0:ℝ)..v,Qc s):=
    intervalIntegral.continuous_primitive (fun a b=>Qu.intervalIntegrable) 0
   exact hc.continuousWithinAt
  exact h1.sub ((continuous_id.pow 2).div_const 2).continuousWithinAt
 have hcV:IntegrableOn (fun t:ℝ=>E t/t^3) (Set.Ioi x):=by
  have haz:Measurable (fun t:ℝ=>E t/t^3):=by
   have hc:Continuous Qm:=
    intervalIntegral.continuous_primitive (fun a b=>Qu.intervalIntegrable) 0
   exact (hc.sub ((continuous_id.pow 2).div_const 2)).measurable.div (measurable_id.pow_const 3)
  have hbX:IntegrableOn (fun t:ℝ=>E t/t^3) (Set.Ioi 3000):=by
   have hao:=integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2 : ℝ)< -1) (by norm_num : (0 : ℝ)<3000)
   refine hao.mono' haz.aestronglyMeasurable ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have ht0:0<t:=by linarith [show (3000 : ℝ)<t from ht]
   rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos ht0 3)]
   calc |E t| /t^3
    ≤t^((3:ℝ)/2)/t^3:=
         div_le_div_of_nonneg_right (QF hRH (le_of_lt ht)) (pow_nonneg ht0.le 3)
    _=t^(-(3/2:ℝ)):=by
         rw [←Real.rpow_natCast t 3,←Real.rpow_sub ht0]; norm_num
  by_cases hx3:3000≤x
  ·exact hbX.mono_set (Set.Ioi_subset_Ioi hx3)
  ·push Not at hx3
   have hpl:IntegrableOn (fun t:ℝ=>E t/t^3) (Set.Ioc x 3000):=by
    have hc:ContinuousOn (fun t:ℝ=>E t/t^3) (Set.Icc x 3000):=
     (hkj.mono fun t ht=>show (0:ℝ)≤t by linarith [ht.1,hx]).div (continuousOn_id.pow 3)
      fun t ht=>pow_ne_zero 3 (show (0:ℝ)<t by linarith [ht.1,hx]).ne'
    exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
   refine (hpl.union hbX).mono_set fun t ht=>?_
   by_cases ht3:t≤3000
   ·exact Or.inl ⟨ht,ht3⟩
   ·exact Or.inr (lt_of_not_ge ht3)
 have hbU:∀ M:ℝ,x<M→
  ∫ u:ℝ in x..M,(Qc u-u)/u^2=
   E M/M^2-E x/x^2+2*∫ t:ℝ in x..M,E t/t^3:=fun M hxM=>by
  let K:ℝ×ℝ→ℝ:=fun p=>if p.1≤p.2 then (Qc p.1-p.1)*(2/p.2^3) else 0
  have hjV:Measurable K:=by
   refine Measurable.ite (measurableSet_le measurable_fst measurable_snd) ?_ measurable_const
   exact ((Qu.measurable.comp measurable_fst).sub measurable_fst).mul
    (measurable_const.div ((measurable_snd).pow_const 3))
  have hcf:IntegrableOn K (Set.Ioc x M×ˢ Set.Ioc x M) (volume.prod volume):=by
   let C:ℝ:=(Qc M+M)*2
   have hiG:(volume.prod volume) (Set.Ioc x M×ˢ Set.Ioc x M)<⊤:=by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top (by simp) (by simp)
   refine (integrableOn_const (C:=C) hiG.ne).mono' hjV.aestronglyMeasurable ?_
   filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
   dsimp only [K]
   split_ifs
   ·rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2),
     abs_of_pos (pow_pos (show (0:ℝ)<p.2 by linarith [hp.2.1,hx]) 3)]
    have h1: |Qc p.1-p.1| ≤Qc M+M:=by
     have hnn:=QaZ p.1
     have hai:=Qu hp.1.2
     rw [abs_le]; constructor<;>linarith [hp.1.1,hp.1.2,hx]
    have h2:2/p.2^3≤2:=by
     have hp2:1≤p.2:=by linarith [hp.2.1,hx]
     have:1≤p.2^3:=one_le_pow₀ hp2
     exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact mul_le_mul h1 h2
     (div_nonneg (by norm_num) (pow_nonneg (by linarith [hp.2.1,hx]) 3))
     (add_nonneg (QaZ M) (by linarith))
   ·rw [norm_zero]; exact mul_nonneg (add_nonneg (QaZ M) (by linarith)) (by norm_num)
  have hfy:∫ u:ℝ in Set.Ioc x M,∫ t:ℝ in Set.Ioc x M,K (u,t)=
   ∫ t:ℝ in Set.Ioc x M,∫ u:ℝ in Set.Ioc x M,K (u,t):=by
   rw [IntegrableOn,←Measure.prod_restrict] at hcf
   exact MeasureTheory.integral_integral_swap hcf
  have hiw:∫ u:ℝ in Set.Ioc x M,∫ t:ℝ in Set.Ioc x M,K (u,t)=
   (∫ u:ℝ in x..M,(Qc u-u)/u^2)-(E M-E x)/M^2:=by
   have haX:∀ u∈Set.Ioc x M,
    ∫ t:ℝ in Set.Ioc x M,K (u,t)=(Qc u-u)*(1/u^2-1/M^2):=fun u hu=>by
    have hdB:∫ t:ℝ in Set.Ioc x M,K (u,t)=
     ∫ t:ℝ in Set.Ioc u M,(Qc u-u)*(2/t^3):=by
     have hQ:Set.Ioc u M⊆Set.Ioc x M:=Set.Ioc_subset_Ioc_left hu.1.le
     rw [←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc]
     refine integral_congr_ae ?_
     have hae:∀ᵐ t:ℝ,t≠u:=by
      rw [ae_iff]; simp [measure_singleton]
     filter_upwards [hae] with t htu
     by_cases htM:t∈Set.Ioc x M
     ·by_cases hf7:u<t
      ·simp [Set.indicator,htM,show t∈Set.Ioc u M from ⟨hf7,htM.2⟩,K,hf7.le]
      ·have hle:¬u≤t:=fun h=>hf7 (lt_of_le_of_ne h htu.symm)
       simp [Set.indicator,htM,show t∉Set.Ioc u M from fun h=>hf7 h.1,K,hle]
     ·simp [Set.indicator,htM,show t∉Set.Ioc u M from fun h=>htM (hQ h)]
    rw [hdB,integral_const_mul,←intervalIntegral.integral_of_le hu.2,
     heH u M (by linarith [hu.1]) hu.2]
   rw [setIntegral_congr_fun measurableSet_Ioc haX,←intervalIntegral.integral_of_le hxM.le]
   have h1:IntervalIntegrable (fun u:ℝ=>(Qc u-u)/u^2) volume x M:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxM.le]
    exact (QD hRH x hx).mono_set Set.Ioc_subset_Ioi_self
   have h2:IntervalIntegrable (fun u:ℝ=>(Qc u-u)/M^2) volume x M:=
    ((Qu.intervalIntegrable (μ:=volume)).sub
     ((continuous_id:Continuous (fun u:ℝ=>u)).intervalIntegrable x M)).div_const _
   have hey:∀ u:ℝ,(Qc u-u)*(1/u^2-1/M^2)=
    (Qc u-u)/u^2-(Qc u-u)/M^2:=fun u=>by ring
   simp_rw [hey]
   rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_div,hfk x M]
  have hiC:∫ t:ℝ in Set.Ioc x M,∫ u:ℝ in Set.Ioc x M,K (u,t)=
   2*(∫ t:ℝ in x..M,E t/t^3)-E x*(1/x^2-1/M^2):=by
   have haX:∀ t∈Set.Ioc x M,
    ∫ u:ℝ in Set.Ioc x M,K (u,t)=(E t-E x)*(2/t^3):=fun t ht=>by
    have hdB:∫ u:ℝ in Set.Ioc x M,K (u,t)=
     ∫ u:ℝ in Set.Ioc x t,(Qc u-u)*(2/t^3):=by
     have hQ:Set.Ioc x t⊆Set.Ioc x M:=Set.Ioc_subset_Ioc_right ht.2
     rw [←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc]
     refine integral_congr_ae (Eventually.of_forall fun u=>?_)
     by_cases huM:u∈Set.Ioc x M
     ·by_cases hut:u≤t
      ·simp [Set.indicator,huM,show u∈Set.Ioc x t from ⟨huM.1,hut⟩,K,hut]
      ·simp [Set.indicator,huM,show u∉Set.Ioc x t from fun h=>hut h.2,K,hut]
     ·simp [Set.indicator,huM,show u∉Set.Ioc x t from fun h=>huM (hQ h)]
    rw [hdB,integral_mul_const,←intervalIntegral.integral_of_le ht.1.le,←hfk x t]
   rw [setIntegral_congr_fun measurableSet_Ioc haX,←intervalIntegral.integral_of_le hxM.le]
   have h1:IntervalIntegrable (fun t:ℝ=>2*(E t/t^3)) volume x M:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxM.le]
    exact (hcV.mono_set Set.Ioc_subset_Ioi_self).const_mul 2
   have h2:IntervalIntegrable (fun t:ℝ=>E x*(2/t^3)) volume x M:=by
    have hc:ContinuousOn (fun t:ℝ=>E x*(2/t^3)) (Set.uIcc x M):=by
     rw [Set.uIcc_of_le hxM.le]
     exact continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 3)
      fun t ht=>pow_ne_zero 3 (by linarith [ht.1]))
    exact hc.intervalIntegrable
   have hey:∀ t:ℝ,(E t-E x)*(2/t^3)=2*(E t/t^3)-E x*(2/t^3):=fun t=>by ring
   simp_rw [hey]
   rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,heH x M (by linarith) hxM.le]
  have hEq:(∫ u:ℝ in x..M,(Qc u-u)/u^2)-(E M-E x)/M^2=
   2*(∫ t:ℝ in x..M,E t/t^3)-E x*(1/x^2-1/M^2):=by
   rw [←hiw,hfy,hiC]
  linarith [show (E M-E x)/M^2-E x*(1/x^2-1/M^2)=E M/M^2-E x/x^2 by ring]
 have hcF:Tendsto (fun M:ℝ=>∫ u:ℝ in x..M,(Qc u-u)/u^2) atTop (𝓝 (Qag x)):=
  intervalIntegral_tendsto_integral_Ioi x (QD hRH x hx) tendsto_id
 have hkP:Tendsto (fun M:ℝ=>E M/M^2) atTop (𝓝 0):=by
  refine squeeze_zero_norm' (a:=fun M:ℝ=>M^(-(1/2:ℝ))) ?_
   (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<1/2))
  filter_upwards [eventually_ge_atTop (3000:ℝ)] with M hM
  have hM0:0<M:=by linarith
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos hM0)]
  calc |E M| /M^2≤M^((3:ℝ)/2)/M^2:=
        div_le_div_of_nonneg_right (QF hRH hM) (sq_nonneg M)
   _=M^(-(1/2:ℝ)):=by rw [←Real.rpow_natCast M 2,←Real.rpow_sub hM0]; norm_num
 have hiA:Tendsto (fun M:ℝ=>∫ t:ℝ in x..M,E t/t^3) atTop
  (𝓝 (∫ t:ℝ in Set.Ioi x,E t/t^3)):=
  intervalIntegral_tendsto_integral_Ioi x hcV tendsto_id
 have hbq:Tendsto (fun M:ℝ=>∫ u:ℝ in x..M,(Qc u-u)/u^2) atTop
  (𝓝 (0-E x/x^2+2*∫ t:ℝ in Set.Ioi x,E t/t^3)):=
  ((hkP.sub tendsto_const_nhds).add (tendsto_const_nhds.mul hiA)).congr'
   (by filter_upwards [eventually_gt_atTop x] with M hM; exact (hbU M hM).symm)
 have hal:=tendsto_nhds_unique hcF hbq
 dsimp only [E] at hal
 rw [hal,zero_sub,neg_div]
private lemma QaW {a:ℂ} (ha:a.re< -1) {c:ℝ} (hc:0<c):
 ∫ t:ℝ in Set.Ioi c,(t:ℂ)^a=-(c:ℂ)^(a+1)/(a+1):=by
 have ha1:a+1≠0:=fun h=>by
  have:=congrArg Complex.re h; simp at this; linarith
 have hd:∀ t∈Set.Ici c,HasDerivAt (fun u:ℝ=>(u:ℂ)^(a+1)/(a+1)) ((t:ℂ)^a) t:=by
  intro t ht
  have ht0:0<t:=hc.trans_le ht
  have h1:=(hasDerivAt_ofReal_cpow_const ht0.ne' ha1).div_const (a+1)
  exact h1.congr_deriv (by rw [add_sub_cancel_right,mul_div_cancel_left₀ _ ha1])
 have ht:Tendsto (fun t:ℝ=>(t:ℂ)^(a+1)/(a+1)) atTop (𝓝 (0/(a+1))):=by
  refine Tendsto.div_const ?_ _
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hal:Tendsto (fun t:ℝ=>t^(a+1).re) atTop (𝓝 0):=by
   have hbw:0< -(a+1).re:=by simp; linarith
   simpa using tendsto_rpow_neg_atTop hbw
  refine hal.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht0
  exact (Complex.norm_cpow_eq_rpow_re_of_pos ht0 _).symm
 have h:=integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_Ioi_cpow_of_lt ha hc) ht
 simpa [neg_div,zero_div,zero_sub] using h
private lemma QbD {x:ℝ} (hx0:0<x) (ρ:ℂ):
 Set.EqOn (fun t:ℝ=>(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3)
  (fun t:ℝ=>((Qa ρ:ℂ)/(ρ*(ρ+1)))*(t:ℂ)^(ρ-2)) (Set.Ioi x):=fun t ht=>by
 have ht0:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (hx0.trans ht).ne'
 have hbn:(t:ℂ)^(ρ+1)/(t:ℂ)^3=(t:ℂ)^(ρ-2):=by
  rw [show (t:ℂ)^3=(t:ℂ)^(3:ℂ) by
   rw [show (3:ℂ)=((3:ℕ):ℂ) by norm_num,Complex.cpow_natCast],
   ←Complex.cpow_sub _ _ ht0]; congr 1; ring
 dsimp only; rw [←hbn]; ring
private lemma QR (hRH:RiemannHypothesis) (ρ:ℂ) {t:ℝ} (ht0:0<t):
 ‖(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3‖≤
  ((Qa ρ:ℝ)/‖ρ‖^2)*t^(-(3/2:ℝ)):=by
 by_cases hm:Qa ρ=0
 ·simp [hm]
 ·have hre:=Qk hRH ((Qi ρ).mp (Nat.pos_of_ne_zero hm))
  have hge:‖ρ‖≤‖ρ+1‖:=(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
   rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.normSq_apply]; simp [hre]; nlinarith)
  have hρ_pos:0<‖ρ‖:=norm_pos_iff.mpr fun h=>by rw [h] at hre; norm_num at hre
  rw [norm_div,norm_div,norm_mul,norm_mul,Complex.norm_natCast,
   Complex.norm_cpow_eq_rpow_re_of_pos ht0,norm_pow,Complex.norm_real,Real.norm_eq_abs,
   abs_of_pos ht0,show (ρ+1).re=(3:ℝ)/2 by simp [hre]; norm_num]
  have hkK:t^((3:ℝ)/2)/t^3=t^(-(3/2:ℝ)):=by
   rw [←Real.rpow_natCast t 3,←Real.rpow_sub ht0]; norm_num
  calc (Qa ρ:ℝ)*t^((3:ℝ)/2)/(‖ρ‖*‖ρ+1‖)/t^3
   =((Qa ρ:ℝ)/(‖ρ‖*‖ρ+1‖))*(t^((3:ℝ)/2)/t^3):=by ring
   _≤((Qa ρ:ℝ)/(‖ρ‖*‖ρ‖))*t^(-(3/2:ℝ)):=by rw [hkK]; gcongr
   _=((Qa ρ:ℝ)/‖ρ‖^2)*t^(-(3/2:ℝ)):=by rw [sq]
private lemma Qao (hRH:RiemannHypothesis) {x:ℝ} (hx0:0<x) (ρ:ℂ):
 IntegrableOn (fun t:ℝ=>(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3)
  (Set.Ioi x):=by
 by_cases hm:Qa ρ=0
 ·simp [hm]
 ·have hre:=Qk hRH ((Qi ρ).mp (Nat.pos_of_ne_zero hm))
  exact IntegrableOn.congr_fun
   ((integrableOn_Ioi_cpow_of_lt (a:=ρ-2) (by rw [Complex.sub_re,hre]; norm_num) hx0).const_mul
    ((Qa ρ:ℂ)/(ρ*(ρ+1))))
   (fun t ht=>(QbD hx0 ρ ht).symm) measurableSet_Ioi
private lemma QbF (hRH:RiemannHypothesis) {x:ℝ} (hx:1≤x):
 IntegrableOn (fun t:ℝ=>
  (∑' ρ:ℂ,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(t:ℂ)^3) (Set.Ioi x):=by
 have hx0:0<x:=by linarith
 let QX:ℂ→ℝ→ℂ:=fun ρ t=>
  (Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3
 have haz:AEStronglyMeasurable (fun t:ℝ=>
  (∑' ρ:ℂ,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(t:ℂ)^3)
  (volume.restrict (Set.Ioi x)):=by
  let Fk:ℕ→ℝ→ℂ:=fun k t=>
   ∑ ρ∈(Qb 0 k).toFinset,QX ρ t
  have hn9:∀ k:ℕ,AEStronglyMeasurable (Fk k) (volume.restrict (Set.Ioi x)):=fun k=>
   Finset.aestronglyMeasurable_fun_sum _ fun ρ _=>(Qao hRH hx0 ρ).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hn9 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0:0<t:=hx0.trans ht
  have het:Summable (fun ρ:ℂ=>QX ρ t):=
   Summable.of_norm_bounded (Qt.mul_right (t^(-(3/2:ℝ))))
    fun ρ=>QR hRH ρ ht0
  rw [show (∑' ρ:ℂ,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(t:ℂ)^3=
   ∑' ρ:ℂ,QX ρ t by dsimp only [QX]; rw [tsum_div_const]]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A,hA⟩:=(Metric.tendsto_atTop.mp het.hasSum) ε hε
  obtain ⟨K,hK⟩:∃ K:ℕ,∀ ρ∈A,‖ρ‖≤(K:ℝ):=by
   by_cases hne:A.Nonempty
   ·obtain ⟨M,hM⟩:=exists_nat_gt (A.sup' hne fun ρ=>‖ρ‖)
    exact ⟨M,fun ρ hρ=>(Finset.le_sup' (f:=fun ρ=>‖ρ‖) hρ).trans hM.le⟩
   ·rw [Finset.not_nonempty_iff_eq_empty] at hne; exact ⟨0,by simp [hne]⟩
  refine ⟨K,fun k hk=>?_⟩
  let Bk:=(Qb 0 k).toFinset
  have hEq:Fk k t=∑ ρ∈Bk∪A,QX ρ t:=by
   dsimp only [Fk]
   refine Finset.sum_subset Finset.subset_union_left fun ρ hU hnot=>?_
   rcases Finset.mem_union.mp hU with hB | hAm
   ·exact absurd hB hnot
   ·by_cases hm:Qa ρ=0
    ·simp [QX,hm]
    ·exfalso; apply hnot
     refine (Set.Finite.mem_toFinset _).mpr ⟨?_,Nat.pos_of_ne_zero hm⟩
     rw [Metric.mem_closedBall,dist_zero_right]
     exact (hK ρ hAm).trans (by exact_mod_cast hk)
  rw [hEq]; exact hA (Bk∪A) Finset.subset_union_right
 have hao:=(integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2 : ℝ)< -1) hx0).const_mul (49/1000:ℝ)
 refine hao.mono' haz ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 have ht0:0<t:=hx0.trans ht
 have hhF:=Qt.mul_right (t^(-(3/2:ℝ)))
 have hns:=hhF.of_nonneg_of_le (fun _=>norm_nonneg _) (fun ρ=>QR hRH ρ ht0)
 rw [show (∑' ρ:ℂ,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(t:ℂ)^3=
  ∑' ρ:ℂ,QX ρ t by dsimp only [QX]; rw [tsum_div_const]]
 calc ‖∑' ρ:ℂ,QX ρ t‖
  ≤∑' ρ:ℂ,((Qa ρ:ℝ)/‖ρ‖^2)*t^(-(3/2:ℝ)):=
       (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum (fun ρ=>QR hRH ρ ht0) hns hhF)
  _=(∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2)*t^(-(3/2:ℝ)):=tsum_mul_right
  _≤(49/1000:ℝ)*t^(-(3/2:ℝ)):=by gcongr; exact (Qaf hRH).le
private lemma QbU (hRH:RiemannHypothesis) {x:ℝ} (hx:1≤x):
 Summable (fun ρ:ℂ=>∫ t:ℝ in Set.Ioi x,
  ‖(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3‖)∧
 ∫ t:ℝ in Set.Ioi x,
  (∑' ρ:ℂ,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(t:ℂ)^3=
  ∑' ρ:ℂ,∫ t:ℝ in Set.Ioi x,
   (Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3:=by
 have hx0:0<x:=by linarith
 let Z:Set ℂ:={ρ:ℂ | 0<Qa ρ}
 have hje:Z.Countable:=by
  have hQ:Z⊆⋃ n:ℕ,{ρ∈Metric.closedBall (0:ℂ) (n:ℝ) | 0<Qa ρ}:=fun ρ hρ=>
   Set.mem_iUnion.mpr ⟨⌈‖ρ‖⌉₊,⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact Nat.le_ceil ‖ρ‖,hρ⟩⟩
  exact (Set.countable_iUnion fun n:ℕ=>(Qb 0 (n:ℝ)).countable).mono hQ
 have:Countable Z:=hje.to_subtype
 have hbf:Summable (fun ρ:ℂ=>∫ t:ℝ in Set.Ioi x,
  ‖(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3‖):=by
  have hhD:=integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2 : ℝ)< -1) hx0
  have hhf:∫ t:ℝ in Set.Ioi x,t^(-(3/2:ℝ))=2*(Real.sqrt x)⁻¹:=by
   rw [integral_Ioi_rpow_of_lt (by norm_num : -(3/2 : ℝ)< -1) hx0]
   rw [show -(3/2:ℝ)+1=-(1/2:ℝ) by norm_num,Real.rpow_neg hx0.le,←Real.sqrt_eq_rpow]; ring
  refine (Qt.mul_right (2*(Real.sqrt x)⁻¹)).of_nonneg_of_le
   (fun _=>setIntegral_nonneg measurableSet_Ioi fun _ _=>norm_nonneg _) fun ρ=>?_
  calc ∫ t:ℝ in Set.Ioi x,‖(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3‖
   ≤∫ t:ℝ in Set.Ioi x,((Qa ρ:ℝ)/‖ρ‖^2)*t^(-(3/2:ℝ)):=
        setIntegral_mono_on (Qao hRH hx0 ρ).norm (hhD.const_mul _) measurableSet_Ioi
         fun t ht=>QR hRH ρ (hx0.trans ht)
   _=((Qa ρ:ℝ)/‖ρ‖^2)*(2*(Real.sqrt x)⁻¹):=by rw [integral_const_mul,hhf]
 refine ⟨hbf,?_⟩
 have hmY:=MeasureTheory.integral_tsum_of_summable_integral_norm
  (fun ρ:Z=>Qao hRH hx0 ρ.1) (hbf.subtype Z)
 rw [←tsum_subtype_eq_of_support_subset (s:=Z)
  (f:=fun ρ:ℂ=>∫ t:ℝ in Set.Ioi x,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3)
  (fun ρ hρ=>by
   simp only [Function.mem_support] at hρ
   exact Nat.pos_of_ne_zero fun h=>hρ (by simp [h])),hmY]
 refine setIntegral_congr_fun measurableSet_Ioi fun t _=>?_
 rw [tsum_subtype_eq_of_support_subset (s:=Z)
  (f:=fun ρ:ℂ=>(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3)
  (fun ρ hρ=>by
   simp only [Function.mem_support] at hρ
   exact Nat.pos_of_ne_zero fun h=>hρ (by simp [h])),tsum_div_const]
private lemma Qcp (hRH:RiemannHypothesis) {x:ℝ} (hx:1≤x):
 (∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(x:ℂ)^2-
  2*∫ t:ℝ in Set.Ioi x,
   (∑' ρ:ℂ,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(t:ℂ)^3=
  ∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1)):=by
 have hx0:0<x:=by linarith
 obtain ⟨hbf,hnq⟩:=QbU hRH hx
 have heT:∀ ρ:ℂ,
  ∫ t:ℝ in Set.Ioi x,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3=
   -(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ+1)*(ρ-1)):=fun ρ=>by
  by_cases hm:Qa ρ=0
  ·simp [hm]
  ·have hre:=Qk hRH ((Qi ρ).mp (Nat.pos_of_ne_zero hm))
   have hfK:(ρ-2).re< -1:=by rw [Complex.sub_re,hre]; norm_num
   rw [setIntegral_congr_fun measurableSet_Ioi (QbD hx0 ρ),integral_const_mul,
    QaW hfK hx0,show ρ-2+1=ρ-1 by ring,
    div_mul_div_comm,mul_neg,←neg_mul]
 have hkb:Summable (fun ρ:ℂ=>(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))/(x:ℂ)^2):=by
  have hxc:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hx0.ne'
  have hbO:∀ a c:ℂ,c≠0→c*(a/c^3)=a/c^2:=fun a c hc=>by field_simp [hc]
  have hqz:Summable (fun ρ:ℂ=>(x:ℂ)*((Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))/(x:ℂ)^3)):=
   (Summable.of_norm_bounded (Qt.mul_right (x^(-(3/2:ℝ))))
    fun ρ=>QR hRH ρ hx0).mul_left (x:ℂ)
  exact hqz.congr fun ρ=>hbO _ _ hxc
 have hgF:Summable (fun ρ:ℂ=>2*∫ t:ℝ in Set.Ioi x,
  (Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3):=by
  refine Summable.mul_left 2 (Summable.of_norm_bounded hbf fun ρ=>?_)
  exact norm_integral_le_integral_norm _
 have hqw:∀ a b ρ:ℂ,ρ≠0→ρ+1≠0→ρ-1≠0→
  a*b/(ρ*(ρ+1))-2*(-a*b/(ρ*(ρ+1)*(ρ-1)))=a*b/(ρ*(ρ-1)):=
  fun a b ρ h0 h1 hm1=>by field_simp [h0,h1,hm1]; ring
 rw [hnq,←tsum_mul_left,←tsum_div_const,←hkb.tsum_sub hgF]
 refine tsum_congr fun ρ=>?_
 by_cases hm:Qa ρ=0
 ·simp [hm]
 ·have hre:=Qk hRH ((Qi ρ).mp (Nat.pos_of_ne_zero hm))
  have hρ0:ρ≠0:=fun h=>by rw [h] at hre; norm_num at hre
  have hρ1:ρ+1≠0:=fun h=>by have:=congrArg Complex.re h; simp [hre] at this; norm_num at this
  have hρm1:ρ-1≠0:=fun h=>by have:=congrArg Complex.re h; simp [hre] at this; norm_num at this
  have hxc:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hx0.ne'
  have hbn:(x:ℂ)^(ρ+1)/(x:ℂ)^2=(x:ℂ)^(ρ-1):=by
   rw [show (x:ℂ)^2=(x:ℂ)^(2:ℂ) by
    rw [show (2:ℂ)=((2:ℕ):ℂ) by norm_num,Complex.cpow_natCast],
    ←Complex.cpow_sub _ _ hxc]; congr 1; ring
  rw [heT ρ,show (Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))/(x:ℂ)^2=
   (Qa ρ:ℂ)*((x:ℂ)^(ρ+1)/(x:ℂ)^2)/(ρ*(ρ+1)) by ring,hbn]
  exact hqw _ _ _ hρ0 hρ1 hρm1
theorem Qcq (hRH:RiemannHypothesis):
 ∀ x:ℝ,6000≤x→
  |Qag x+Real.log (2*Real.pi)/x| ≤(7/100:ℝ)*(Real.sqrt x)⁻¹:=by
 intro x hx
 have hx1:1≤x:=by linarith
 have hx0:0<x:=by linarith
 let E:ℝ→ℝ:=fun u=>Qm u-u^2/2
 let S:ℝ→ℂ:=fun u=>∑' ρ:ℂ,(Qa ρ:ℂ)*(u:ℂ)^(ρ+1)/(ρ*(ρ+1))
 have hbJ:Complex.log (2*Real.pi)=((Real.log (2*Real.pi):ℝ):ℂ):=by
  rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_log (by positivity)]
 have hes:∀ u:ℝ,1≤u→
  (E u:ℂ)=-((Real.log (2*Real.pi):ℝ):ℂ)*(u:ℂ)-S u+Qp u:=fun u hu=>by
  have h:=QaN hRH hu
  rw [hbJ] at h
  dsimp only [E,S]; push_cast; linear_combination h
 have hmI:(Qag x:ℂ)=-(E x:ℂ)/(x:ℂ)^2+
  2*∫ t:ℝ in Set.Ioi x,(E t:ℂ)/(t:ℂ)^3:=by
  have ho9:=QcQ hRH hx1
  have hcast:=congrArg (Complex.ofReal) ho9
  have hdN:((∫ t:ℝ in Set.Ioi x,E t/t^3:ℝ):ℂ)=
   ∫ t:ℝ in Set.Ioi x,(E t:ℂ)/(t:ℂ)^3:=
   (integral_ofReal (𝕜:=ℂ) (f:=fun t=>E t/t^3)
    (μ:=volume.restrict (Set.Ioi x))).symm.trans
    (setIntegral_congr_fun measurableSet_Ioi fun t _=>by simp)
  dsimp only [E] at hdN ⊢
  rw [Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_pow,
   Complex.ofReal_mul,Complex.ofReal_ofNat,hdN] at hcast
  exact hcast
 have hcX:Set.EqOn (fun t:ℝ=>(-((Real.log (2*Real.pi):ℝ):ℂ)*(t:ℂ))/(t:ℂ)^3)
  (fun t:ℝ=>(-((Real.log (2*Real.pi):ℝ):ℂ))*(t:ℂ)^(-2:ℂ)) (Set.Ioi x):=fun t ht=>by
  have ht0:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (hx0.trans ht).ne'
  dsimp only
  rw [show (-2:ℂ)=((-2:ℤ):ℂ) by norm_num,Complex.cpow_intCast,zpow_neg,zpow_two]
  field_simp [ht0]
 have hcE:IntegrableOn (fun t:ℝ=>(-((Real.log (2*Real.pi):ℝ):ℂ)*(t:ℂ))/(t:ℂ)^3)
  (Set.Ioi x):=
  IntegrableOn.congr_fun
   ((integrableOn_Ioi_cpow_of_lt (by norm_num : ((-2 : ℂ)).re< -1) hx0).const_mul
    (-((Real.log (2*Real.pi):ℝ):ℂ)))
   (fun t ht=>(hcX ht).symm) measurableSet_Ioi
 have hir:∫ t:ℝ in Set.Ioi x,(-((Real.log (2*Real.pi):ℝ):ℂ)*(t:ℂ))/(t:ℂ)^3=
  -((Real.log (2*Real.pi):ℝ):ℂ)/(x:ℂ):=by
  rw [setIntegral_congr_fun measurableSet_Ioi hcX,integral_const_mul,
   QaW (by norm_num : ((-2 : ℂ)).re< -1) hx0]
  have hxC:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hx0.ne'
  rw [show (-2:ℂ)+1=((-1:ℤ):ℂ) by norm_num,Complex.cpow_intCast,zpow_neg_one]
  field_simp [hxC]; ring
 have heF:IntegrableOn (fun t:ℝ=>S t/(t:ℂ)^3) (Set.Ioi x):=
  QbF hRH hx1
 have hkQ:S x/(x:ℂ)^2-2*∫ t:ℝ in Set.Ioi x,S t/(t:ℂ)^3=
  ∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1)):=
  Qcp hRH hx1
 have heA:IntegrableOn (fun t:ℝ=>Qp t/(t:ℂ)^3) (Set.Ioi x):=by
  have hcV:IntegrableOn (fun t:ℝ=>(E t:ℂ)/(t:ℂ)^3) (Set.Ioi x):=by
   have hao:=integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2 : ℝ)< -1) hx0
   have hc:Continuous Qm:=
    intervalIntegral.continuous_primitive (fun a b=>Qu.intervalIntegrable) 0
   have haz:Measurable (fun t:ℝ=>(E t:ℂ)/(t:ℂ)^3):=
    (Complex.continuous_ofReal.comp (hc.sub ((continuous_id.pow 2).div_const 2))).measurable.div
     ((Complex.continuous_ofReal.measurable).pow_const 3)
   refine hao.mono' haz.aestronglyMeasurable ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have ht0:0<t:=hx0.trans ht
   rw [norm_div,Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ht0]
   calc |E t| /t^3≤t^((3:ℝ)/2)/t^3:=
         div_le_div_of_nonneg_right (QF hRH (by linarith [show x<t from ht])) (pow_nonneg ht0.le 3)
    _=t^(-(3/2:ℝ)):=by rw [←Real.rpow_natCast t 3,←Real.rpow_sub ht0]; norm_num
  exact IntegrableOn.congr_fun ((hcV.sub hcE).add heF) (fun t ht=>by
   simp only [Pi.add_apply,Pi.sub_apply]
   rw [hes t (by linarith [show x<t from ht])]; dsimp only [S]; ring) measurableSet_Ioi
 have hdS:‖∫ t:ℝ in Set.Ioi x,Qp t/(t:ℂ)^3‖≤
  (44/3:ℝ)*x^(-(3/2:ℝ)):=by
  have hao:=(integrableOn_Ioi_rpow_of_lt (by norm_num : -(5/2 : ℝ)< -1) hx0).const_mul 22
  have hpt:∀ t∈Set.Ioi x,‖Qp t/(t:ℂ)^3‖≤22*t^(-(5/2:ℝ)):=fun t ht=>by
   have ht0:0<t:=hx0.trans ht
   rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
   calc ‖Qp t‖/t^3
    ≤(22*Real.sqrt t)/t^3:=
         div_le_div_of_nonneg_right (QaL (by linarith [show x<t from ht])) (pow_nonneg ht0.le 3)
    _=22*t^(-(5/2:ℝ)):=by
         rw [Real.sqrt_eq_rpow,mul_div_assoc,←Real.rpow_natCast t 3,←Real.rpow_sub ht0]; norm_num
  calc ‖∫ t:ℝ in Set.Ioi x,Qp t/(t:ℂ)^3‖
   ≤∫ t:ℝ in Set.Ioi x,‖Qp t/(t:ℂ)^3‖:=norm_integral_le_integral_norm _
   _≤∫ t:ℝ in Set.Ioi x,22*t^(-(5/2:ℝ)):=
        setIntegral_mono_on heA.norm hao measurableSet_Ioi hpt
   _=22*∫ t:ℝ in Set.Ioi x,t^(-(5/2:ℝ)):=integral_const_mul _ _
   _=(44/3:ℝ)*x^(-(3/2:ℝ)):=by
        rw [integral_Ioi_rpow_of_lt (by norm_num : -(5/2 : ℝ)< -1) hx0]
        rw [show -(5/2:ℝ)+1=-(3/2:ℝ) by norm_num]; ring
 have hgy:∫ t:ℝ in Set.Ioi x,(E t:ℂ)/(t:ℂ)^3=
  (∫ t:ℝ in Set.Ioi x,(-((Real.log (2*Real.pi):ℝ):ℂ)*(t:ℂ))/(t:ℂ)^3)-
  (∫ t:ℝ in Set.Ioi x,S t/(t:ℂ)^3)+
  (∫ t:ℝ in Set.Ioi x,Qp t/(t:ℂ)^3):=by
  have heq:Set.EqOn (fun t:ℝ=>(E t:ℂ)/(t:ℂ)^3)
   (fun t:ℝ=>(-((Real.log (2*Real.pi):ℝ):ℂ)*(t:ℂ))/(t:ℂ)^3-
    S t/(t:ℂ)^3+Qp t/(t:ℂ)^3) (Set.Ioi x):=fun t ht=>by
   dsimp only; rw [hes t (by linarith [show x<t from ht])]; ring
  have h1:=integral_add (hcE.sub heF) heA
  have h2:=integral_sub hcE heF
  simp only [Pi.sub_apply] at h1
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  exact h1.trans (by rw [h2])
 have hjT:((Qag x+Real.log (2*Real.pi)/x:ℝ):ℂ)=
  (∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1)))+
   (-Qp x/(x:ℂ)^2+2*∫ t:ℝ in Set.Ioi x,Qp t/(t:ℂ)^3):=by
  have hxC:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hx0.ne'
  rw [Complex.ofReal_add,Complex.ofReal_div,hmI,hgy,hir,hes x hx1]
  have heO:-(-((Real.log (2*Real.pi):ℝ):ℂ)*(x:ℂ))/(x:ℂ)^2+
   2*(-((Real.log (2*Real.pi):ℝ):ℂ)/(x:ℂ))+
   ((Real.log (2*Real.pi):ℝ):ℂ)/(x:ℂ)=0:=by field_simp [hxC]; ring
  linear_combination heO+hkQ
 have hbu: |Qag x+Real.log (2*Real.pi)/x| =
  ‖(∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1)))+
   (-Qp x/(x:ℂ)^2+2*∫ t:ℝ in Set.Ioi x,Qp t/(t:ℂ)^3)‖:=by
  rw [←hjT,Complex.norm_real,Real.norm_eq_abs]
 rw [hbu]
 have hg9:‖∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1))‖≤
  (49/1000:ℝ)*(Real.sqrt x)⁻¹:=by
  have ham:∀ ρ:ℂ,
   ‖(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1))‖≤
    (Real.sqrt x)⁻¹*((Qa ρ:ℝ)/‖ρ‖^2):=fun ρ=>by
   by_cases hm:Qa ρ=0
   ·simp [hm]
   ·have hre:=Qk hRH ((Qi ρ).mp (Nat.pos_of_ne_zero hm))
    have hjh:‖ρ-1‖=‖ρ‖:=by
     have h1:ρ-1=-(starRingEnd ℂ ρ):=Complex.ext (by simp [hre]; norm_num) (by simp)
     rw [h1,norm_neg,Complex.norm_conj]
    rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hx0,
     hjh,show (ρ-1).re=-(1/2:ℝ) by simp [hre]; norm_num,
     Real.rpow_neg hx0.le,←Real.sqrt_eq_rpow,sq]
    exact le_of_eq (by ring)
  have hao:=Qt.mul_left (Real.sqrt x)⁻¹
  have hns:=hao.of_nonneg_of_le (fun _=>norm_nonneg _) ham
  calc ‖∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1))‖
   ≤∑' ρ:ℂ,(Real.sqrt x)⁻¹*((Qa ρ:ℝ)/‖ρ‖^2):=
        (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum ham hns hao)
   _=(Real.sqrt x)⁻¹*∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2:=tsum_mul_left
   _≤(Real.sqrt x)⁻¹*(49/1000:ℝ):=by gcongr; exact (Qaf hRH).le
   _=(49/1000:ℝ)*(Real.sqrt x)⁻¹:=by ring
 have hko:‖-Qp x/(x:ℂ)^2+2*∫ t:ℝ in Set.Ioi x,Qp t/(t:ℂ)^3‖≤
  (154/18000:ℝ)*(Real.sqrt x)⁻¹:=by
  have hnO:x^(-(3/2:ℝ))=x⁻¹*(Real.sqrt x)⁻¹:=by
   rw [show -(3/2:ℝ)=-1+-(1/2:ℝ) by norm_num,Real.rpow_add hx0,
    Real.rpow_neg_one,Real.rpow_neg hx0.le,←Real.sqrt_eq_rpow]
  have h1:‖-Qp x/(x:ℂ)^2‖≤22*x^(-(3/2:ℝ)):=by
   rw [norm_div,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
   calc ‖Qp x‖/x^2≤(22*Real.sqrt x)/x^2:=
         div_le_div_of_nonneg_right (QaL hx1) (sq_nonneg x)
    _=22*x^(-(3/2:ℝ)):=by
         rw [Real.sqrt_eq_rpow,mul_div_assoc,←Real.rpow_natCast x 2,←Real.rpow_sub hx0]; norm_num
  have h2:‖(2:ℂ)*∫ t:ℝ in Set.Ioi x,Qp t/(t:ℂ)^3‖≤
   (88/3:ℝ)*x^(-(3/2:ℝ)):=by
   rw [norm_mul,Complex.norm_ofNat]; linarith [hdS]
  calc ‖-Qp x/(x:ℂ)^2+2*∫ t:ℝ in Set.Ioi x,Qp t/(t:ℂ)^3‖
   ≤22*x^(-(3/2:ℝ))+(88/3:ℝ)*x^(-(3/2:ℝ)):=
        (norm_add_le _ _).trans (add_le_add h1 h2)
   _=(154/3:ℝ)*x⁻¹*(Real.sqrt x)⁻¹:=by rw [hnO]; ring
   _≤(154/3:ℝ)*(6000:ℝ)⁻¹*(Real.sqrt x)⁻¹:=by gcongr
   _=(154/18000:ℝ)*(Real.sqrt x)⁻¹:=by ring
 exact (norm_add_le _ _).trans (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg x)])
end OMA.RobinHadamard
section
open Real
open scoped ArithmeticFunction.sigma
namespace OMA.RobinGlue
lemma QcB {k d:ℕ} {x:ℝ} (hd:d≠0) (hx:0≤x)
 (h:(2.7183:ℝ)^k<x^d):exp ((k:ℝ)/d)<x:=by
 by_contra h'
 push Not at h'
 have haj:=pow_le_pow_left₀ hx h' d
 rw [←exp_nat_mul] at haj
 have ident:(d:ℝ)*((k:ℝ)/d)=k:=by field_simp
 rw [ident,show exp (k:ℝ)=exp 1^k by simp] at haj
 have he:exp 1≤2.7183:=by linarith [exp_one_lt_d9]
 exact (not_lt_of_ge (haj.trans (pow_le_pow_left₀ (exp_pos _).le he k))) h
lemma Qdh {n:ℕ} (hn:5040<n):
 (44:ℝ)/25<exp eulerMascheroniConstant∧(32:ℝ)/15<log (log (n:ℝ)):=by
 have hr:(5:ℚ)<harmonic 83:=by norm_num
 have hoG:(5:ℝ)<(harmonic 83:ℝ):=by exact_mod_cast hr
 have hγ:(harmonic 83:ℝ)-log 84<eulerMascheroniConstant:=by
  simpa only [eulerMascheroniSeq,Nat.cast_ofNat,show (83:ℝ)+1=84 by norm_num] using
   eulerMascheroniSeq_lt_eulerMascheroniConstant 83
 have he:=exp_lt_exp.mpr ((sub_lt_sub_right hoG (log 84)).trans hγ)
 rw [exp_sub,exp_log (by norm_num : (0 : ℝ)<84)] at he
 have haj:(2.718:ℝ)^5≤exp 5:=by
  rw [show exp 5=exp 1^5 by simp]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 5
 have h₁:exp ((32:ℝ)/15)<17/2:=
  QcB (k:=32) (d:=15) (by decide) (by norm_num) (by norm_num)
 have h₂:exp ((17:ℝ)/2)<5040:=
  QcB (k:=17) (d:=2) (by decide) (by norm_num) (by norm_num)
 have hn':(5040:ℝ)<n:=by exact_mod_cast hn
 have hag:(17:ℝ)/2<log (n:ℝ):=(lt_log_iff_exp_lt (by positivity)).mpr (h₂.trans hn')
 refine ⟨by norm_num at haj; linarith,(lt_log_iff_exp_lt (by linarith)).mpr (h₁.trans hag)⟩
theorem QcS
 (F:∀ n>5040,Even n→2*n<σ 1 n→
  (σ 1 n:ℝ)<exp eulerMascheroniConstant*n*log (log n)):
 ∀ n>5040,(σ 1 n:ℝ)<exp eulerMascheroniConstant*n*log (log n):=by
 intro n hn
 obtain ⟨hg,hl⟩:=Qdh hn
 have hn':(5040:ℝ)<n:=by exact_mod_cast hn
 by_cases hs:(σ 1 n:ℝ)≤15/4*n
 ·have p:(15:ℝ)/4<exp eulerMascheroniConstant*log (log n):=by nlinarith
  nlinarith [mul_lt_mul_of_pos_right p (by linarith : (0:ℝ)<n)]
 push Not at hs
 rcases Nat.even_or_odd n with he | ho
 ·exact F n hn he (by exact_mod_cast (show (2*n:ℝ)<σ 1 n by linarith))
 ·have hc:Nat.Coprime 2 n:=(Nat.coprime_two_left).2 ho
  have h2:σ 1 (2*n)=3*σ 1 n:=by
   rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc]; congr 1
  have hF:=F (2*n) (by omega) (even_two_mul n) (by
   rw [h2]; exact_mod_cast (show (2*(2*n):ℝ)<3*σ 1 n by linarith))
  rw [h2] at hF; push_cast at hF
  have hlp:0<log (n:ℝ):=log_pos (by linarith)
  have hL:log (log (2*n:ℝ))≤log 2+log (log n):=by
   rw [←log_mul (by norm_num) hlp.ne']
   have:(0:ℝ)<log (2*n):=log_pos (by linarith)
   apply log_le_log this
   rw [log_mul (by norm_num) (by linarith)]
   linarith [log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤n by linarith)]
  have l2:=log_two_lt_d9
  have hp:(0:ℝ)<exp eulerMascheroniConstant*n:=by positivity
  have B:=mul_le_mul_of_nonneg_left (show log (log (2*n:ℝ))≤3/2*log (log n) by linarith) hp.le
  nlinarith
end OMA.RobinGlue
end
namespace OMA.LagariasCert
open scoped ArithmeticFunction.sigma
def QbR (n:ℕ):ℕ→ℕ
 | 0=>0
 | d+1=>QbR n d+
  (if (d+1)∣n then (if (d+1)*(d+1)=n then d+1 else d+1+n/(d+1)) else 0)
lemma Qc0 (n d:ℕ):
 QbR n d=∑ e∈(Finset.Ico 1 (d+1)).filter (fun e=>e∣n),
  (if e*e=n then e else e+n/e):=by
 induction d with
 | zero=>simp [QbR]
 | succ d ih=>
  rw [QbR,ih,Nat.Ico_succ_right_eq_insert_Ico (by omega : 1≤d+1),Finset.filter_insert]
  by_cases h:(d+1)∣n
  ·rw [if_pos h,if_pos h,Finset.sum_insert (by simp),add_comm]
  ·rw [if_neg h,if_neg h,Nat.add_zero]
lemma QcP (n s:ℕ) (hs:n<(s+1)*(s+1)):
 ∑ d∈n.divisors,d≤∑ e∈(Finset.Ico 1 (s+1)).filter (fun e=>e∣n),
  (if e*e=n then e else e+n/e):=by
 have h2:∑ e∈n.divisors,(if s<n/e then n/e else 0)
  =∑ d∈n.divisors,(if s<d then d else 0):=
  Nat.sum_div_divisors n (fun d=>if s<d then d else 0)
 have key:∑ d∈n.divisors,d
  =∑ e∈n.divisors,((if e≤ s then e else 0)+(if s<n/e then n/e else 0)):=by
  rw [Finset.sum_add_distrib,h2,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _=>?_
  split_ifs<;>omega
 rw [key]
 calc ∑ e∈n.divisors,((if e≤ s then e else 0)+(if s<n/e then n/e else 0))
  ≤∑ e∈n.divisors,(if e≤ s then (if e*e=n then e else e+n/e) else 0):=by
       refine Finset.sum_le_sum fun e he=>?_
       have haZ:e∣n:=Nat.dvd_of_mem_divisors he
       have hX:e*(n/e)=n:=Nat.mul_div_cancel' haZ
       have hD:0<e:=Nat.pos_of_mem_divisors he
       by_cases h1:e≤ s
       ·by_cases h3:e*e=n
        ·have h4:n/e=e:=Nat.eq_of_mul_eq_mul_left hD (hX.trans h3.symm)
         have h5:¬s<n/e:=by omega
         simp only [if_pos h1,if_pos h3,if_neg h5,Nat.add_zero,le_refl]
        ·simp only [if_pos h1,if_neg h3]
         by_cases h6:s<n/e
         ·simp only [if_pos h6,le_refl]
         ·simp only [if_neg h6,Nat.add_zero,Nat.le_add_right]
       ·have h5:¬s<n/e:=by
         intro h6
         have h7:(s+1)*(s+1)≤e*(n/e):=Nat.mul_le_mul (by omega) (by omega)
         omega
        simp only [if_neg h1,if_neg h5,Nat.add_zero,le_refl]
  _=∑ e∈n.divisors.filter (fun e=>e≤ s),(if e*e=n then e else e+n/e):=by
       rw [Finset.sum_filter]
  _≤∑ e∈(Finset.Ico 1 (s+1)).filter (fun e=>e∣n),
       (if e*e=n then e else e+n/e):=by
       refine Finset.sum_le_sum_of_subset fun e he=>?_
       rw [Finset.mem_filter] at he
       rw [Finset.mem_filter,Finset.mem_Ico]
       exact ⟨⟨Nat.pos_of_mem_divisors he.1,by omega⟩,Nat.dvd_of_mem_divisors he.1⟩
lemma QcY (n s:ℕ) (hs:n<(s+1)*(s+1)):σ 1 n≤ QbR n s:=by
 rw [ArithmeticFunction.sigma_one_apply,Qc0]
 exact QcP n s hs
def F (q:ℚ):ℚ:=
 q+(∑ i∈Finset.range 24,q^i/(i.factorial:ℚ))*
  (2*∑ i∈Finset.range 12,((q-1)/(q+1))^(2*i+1)/((2*i+1:ℕ):ℚ))
def hl:ℕ→ℕ
 | 0=>0
 | n+1=>hl n+2^48/(n+1)
lemma Qdy (n:ℕ):((hl n:ℕ):ℚ)≤2^48*harmonic n:=by
 induction n with
 | zero=>simp [hl]
 | succ n ih=>
  have h:((2^48/(n+1):ℕ):ℚ)≤((2^48:ℕ):ℚ)/((n+1:ℕ):ℚ):=
   Nat.cast_div_le
  rw [div_eq_mul_inv] at h
  rw [hl,harmonic_succ,Nat.cast_add,mul_add]
  push_cast at h ⊢
  linarith
def QcE (n acc s:ℕ):Bool:=
 decide (256≤acc/2^40) && decide (n<(s+1)*(s+1)) &&
  decide (((QbR n s:ℕ):ℚ)<F (((acc/2^40:ℕ):ℚ)/256))
def run:ℕ→ℕ→ℕ→ℕ→Option (ℕ×ℕ)
 | 0,_,acc,s=>some (acc,s)
 | f+1,n,acc,s=>
  if QcE n acc s=true then
   run f (n+1) (acc+2^48/(n+1)) (if (s+1)*(s+1)≤n+1 then s+1 else s)
  else none
lemma QcV:∀ f n s a t:ℕ,run f n (hl n) s=some (a,t)→
 a=hl (n+f)∧∀ m,n≤ m→m<n+f→∃ t',QcE m (hl m) t'=true:=by
 intro f
 induction f with
 | zero=>
  intro n s a t h
  rw [run] at h
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  exact ⟨h.1.symm,fun m h1 h2=>by omega⟩
 | succ f ih=>
  intro n s a t h
  rw [run] at h
  by_cases hg:QcE n (hl n) s=true
  ·rw [if_pos hg] at h
   have e:hl (n+1)=hl n+2^48/(n+1):=rfl
   obtain ⟨h1,h2⟩:=ih (n+1) _ a t (e▸h)
   have e2:n+1+f=n+(f+1):=by omega
   refine ⟨by rw [h1,e2],fun m hm1 hm2=>?_⟩
   rcases Nat.eq_or_lt_of_le hm1 with rfl | h3
   ·exact ⟨s,hg⟩
   ·exact h2 m h3 (by omega)
  ·rw [if_neg hg] at h
   exact absurd h (by simp)
lemma Qcf (f n s a t A:ℕ) (hA:A=hl n) (h:run f n A s=some (a,t)):
 a=hl (n+f)∧∀ m,n≤ m→m<n+f→∃ t',QcE m (hl m) t'=true:=by
 subst hA
 exact QcV f n s a t h
theorem Qdj:run 840 2 (hl 2) 1=some (2058592402047273,29):=by
 decide+kernel
theorem Qdi:run 840 842 (2058592402047273) 29=some (2253278047399364,41):=by
 decide+kernel
theorem QdA:run 840 1682 (2253278047399364) 41=some (2367266879359916,50):=by
 decide+kernel
theorem QdB:run 840 2522 (2367266879359916) 50=some (2448172433481256,57):=by
 decide+kernel
theorem QdF:run 840 3362 (2448172433481256) 57=some (2510939900889600,64):=by
 decide+kernel
theorem QdC:run 839 4202 (2510939900889600) 64=some (2562175121705535,71):=by
 decide+kernel
theorem Qc7 (m:ℕ) (h2:2≤ m) (h5:m≤5040):∃ t,QcE m (hl m) t=true:=by
 have k1:=Qcf _ _ _ _ _ _ rfl Qdj
 have k2:=Qcf _ _ _ _ _ _ k1.1 Qdi
 have k3:=Qcf _ _ _ _ _ _ k2.1 QdA
 have k4:=Qcf _ _ _ _ _ _ k3.1 QdB
 have k5:=Qcf _ _ _ _ _ _ k4.1 QdF
 have k6:=Qcf _ _ _ _ _ _ k5.1 QdC
 by_cases c1:m<842
 ·exact k1.2 m (by omega) (by omega)
 by_cases c2:m<1682
 ·exact k2.2 m (by omega) (by omega)
 by_cases c3:m<2522
 ·exact k3.2 m (by omega) (by omega)
 by_cases c4:m<3362
 ·exact k4.2 m (by omega) (by omega)
 by_cases c5:m<4202
 ·exact k5.2 m (by omega) (by omega)
 exact k6.2 m (by omega) (by omega)
end OMA.LagariasCert
namespace OMA.LagariasFwd
open Real
open scoped ArithmeticFunction.sigma
theorem Qax
 {n:Nat} (hn:3<=n):
 Real.exp Real.eulerMascheroniConstant*(n:Real)*
  Real.log (Real.log (n:Real))<=
  Real.exp (harmonic n:Real)*Real.log (harmonic n:Real):=by
 have hfP:(0:Real)<(n:Real):=by
  exact_mod_cast (by omega : 0<n)
 have hpD:Not (n=0):=by omega
 have hlg:=Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
 rw [Real.eulerMascheroniSeq',if_neg hpD] at hlg
 have ho1:
  Real.log (n:Real)+Real.eulerMascheroniConstant<
   (harmonic n:Real):=by
  linarith
 have hlI:
  Real.exp Real.eulerMascheroniConstant*(n:Real)<=
   Real.exp (harmonic n:Real):=by
  calc
   Real.exp Real.eulerMascheroniConstant*(n:Real)=
    Real.exp (Real.eulerMascheroniConstant+Real.log (n:Real)):=by
    rw [Real.exp_add,Real.exp_log hfP]
   _<=Real.exp (harmonic n:Real):=
    Real.exp_le_exp.mpr (by linarith)
 have hd6:(1:Real)<Real.log (n:Real):=by
  rw [Real.lt_log_iff_exp_lt hfP]
  exact Real.exp_one_lt_three.trans_le (by exact_mod_cast hn)
 have hhR:(0:Real)<Real.log (n:Real):=
  lt_trans zero_lt_one hd6
 have hcT:
  Real.log (n:Real)<=(harmonic n:Real):=by
  have hnX:(n:Real)<=((n+1:Nat):Real):=by
   exact_mod_cast Nat.le_succ n
  exact (Real.log_le_log hfP hnX).trans (log_add_one_le_harmonic n)
 have hpV:
  Real.log (Real.log (n:Real))<=
   Real.log (harmonic n:Real):=
  Real.log_le_log hhR hcT
 exact mul_le_mul hlI hpV (Real.log_pos hd6).le
  (Real.exp_pos _).le
theorem QbQ {q:Rat} (hq:1≤q) (N:Nat):
 ((2*∑ i∈Finset.range N,((q-1)/(q+1))^(2*i+1)/((2*i+1:ℕ):ℚ):ℚ):ℝ)≤Real.log (q:Real):=by
 have hqR:(1:Real)≤q:=by exact_mod_cast hq
 have hmw:(0:Real)<(q:Real)+1:=by linarith
 have hz0:(0:Real)≤((q:Real)-1)/((q:Real)+1):=
  div_nonneg (by linarith) hmw.le
 have hz1:((q:Real)-1)/((q:Real)+1)<1:=by
  apply (div_lt_one hmw).mpr
  linarith
 have hmC:
  (1+((q:Real)-1)/((q:Real)+1))/
   (1-((q:Real)-1)/((q:Real)+1))=(q:Real):=by
  field_simp
  ring
 have h:=Real.sum_range_le_log_div hz0 hz1 N
 rw [hmC] at h
 push_cast
 linarith
theorem Qc6:∀ n:ℕ,2≤n→n≤5040→∃ q:ℚ,1≤q∧q≤harmonic n∧
 (σ 1 n:ℚ)<q+(∑ i∈Finset.range 24,q^i/(i.factorial:ℚ))*
  (2*∑ i∈Finset.range 12,((q-1)/(q+1))^(2*i+1)/((2*i+1:ℕ):ℚ)):=by
 intro n h2 hoh
 obtain ⟨s,hg⟩:=OMA.LagariasCert.Qc7 n h2 hoh
 simp only [OMA.LagariasCert.QcE,Bool.and_eq_true,decide_eq_true_eq] at hg
 obtain ⟨⟨hk,hs⟩,hlt⟩:=hg
 refine ⟨((OMA.LagariasCert.hl n/2^40:ℕ):ℚ)/256,?_,?_,?_⟩
 ·rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast hk
 ·have h1:((OMA.LagariasCert.hl n/2^40:ℕ):ℚ)≤
   ((OMA.LagariasCert.hl n:ℕ):ℚ)/((2^40:ℕ):ℚ):=Nat.cast_div_le
  have h3:=OMA.LagariasCert.Qdy n
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ (by norm_num)]
  push_cast at h1
  linarith
 ·have h4:((ArithmeticFunction.sigma 1 n:ℕ):ℚ)≤((OMA.LagariasCert.QbR n s:ℕ):ℚ):=
   Nat.cast_le.mpr (OMA.LagariasCert.QcY n s hs)
  exact lt_of_le_of_lt h4 hlt
theorem Qck (robin:RiemannHypothesis→∀ n:ℕ,5040<n→
 (σ 1 n:ℝ)<exp eulerMascheroniConstant*n*log (log n)):
 OMA.R_RiemannHypothesis_lagarias_criterion_R1.H1:=by
 have cert:=Qc6
 intro rh n hn
 by_cases h:5040<n
 ·have cmp:=Qax (n:=n) (by omega)
  have hp:(0:ℝ)≤harmonic n:=by
   have:(0:ℚ)≤harmonic n:=by unfold harmonic; positivity
   exact_mod_cast this
  linarith [robin rh n h]
 ·obtain ⟨q,hq,hqn,haG⟩:=cert n (by omega) (by omega)
  have hqR:(1:ℝ)≤q:=by exact_mod_cast hq
  have hqH:(q:ℝ)≤harmonic n:=by exact_mod_cast hqn
  let e:ℚ:=∑ i∈Finset.range 24,q^i/(i.factorial:ℚ)
  let l:ℚ:=2*∑ i∈Finset.range 12,((q-1)/(q+1))^(2*i+1)/((2*i+1:ℕ):ℚ)
  change (σ 1 n:ℚ)<q+e*l at haG
  have he:(e:ℝ)≤exp (harmonic n):=by
   apply le_trans _ (exp_le_exp.mpr hqH)
   dsimp [e]
   push_cast
   exact sum_le_exp_of_nonneg (by linarith : (0 : ℝ)≤q) 24
  have hl:(l:ℝ)≤log (harmonic n):=
   (QbQ hq 12).trans (log_le_log (by linarith) hqH)
  have hl0:(0:ℝ)≤l:=by
   have:0≤l:=by
    dsimp [l]
    have:0≤(q-1)/(q+1):=div_nonneg (by linarith) (by linarith)
    positivity
   exact_mod_cast this
  have hm:=mul_le_mul he hl hl0 (exp_pos _).le
  have hd4:(σ 1 n:ℝ)<(q:ℝ)+(e:ℝ)*(l:ℝ):=by exact_mod_cast haG
  linarith
end OMA.LagariasFwd
theorem OMA.solution:OMA.R_RiemannHypothesis_lagarias_criterion_R1.H1:=
 OMA.LagariasFwd.Qck fun h=>OMA.RobinGlue.QcS
  (OMA.RobinCA.QbH
  (OMA.RobinHadamard.Qa0 h) (OMA.RobinHadamard.QD h)
  (OMA.RobinHadamard.Qcq h) (OMA.RobinConverse.Qcg
   (OMA.RobinHadamard.Qa0 h) (OMA.RobinHadamard.QD h)))
