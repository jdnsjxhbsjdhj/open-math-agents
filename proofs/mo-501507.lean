import OMAStatements.S_mo_501507
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.MetricSpace.UniformConvergence
namespace Z
noncomputable section
open OMA.S_mo_501507
open Metric (ball closedBall)
open Filter (Tendsto atTop)
open Fin (castAdd natAdd addCases last)
open Finsupp (single linearCombination)
open Finset (range univ)
open Set (Icc MapsTo indicator)
open Function (Injective uncurry)
open Submodule (span)
open Module (finrank)
open Complex (normSq)
open ContinuousLinearEquiv (equivOfInverse)
open Polynomial (eval₂RingHom evalRingHom leadingCoeff)
open MvPolynomial (pderiv aeval totalDegree coeff)
open ContinuousLinearMap (smulRight pi inr)
open ContinuousMap (const)
open LinearMap (ker)
open Circle (exp)
private abbrev C_:=ℂ
private abbrev R_:=ℝ
private abbrev E4:=Fin (2+2)→C_
private abbrev E2:=Fin 2→C_
private abbrev A4:=MvPolynomial (Fin (2+2)) C_
private abbrev A2:=MvPolynomial (Fin 2) C_
private abbrev P_:=Polynomial C_
private abbrev I1:=Set.Icc (0:R_) 1
private abbrev Q2:=ContinuousLinearMap.fst C_ C_ C_
private abbrev Q3:=ContinuousLinearMap.snd C_ C_ C_
private abbrev L0:=TopologicalSpace
private abbrev L2:=NormedAddCommGroup
private abbrev L3:=NormedSpace C_
private abbrev L4:=FiniteDimensional C_
private abbrev V0:=SmoothComplexVariety
private abbrev V1:=HolomorphicChart
private abbrev V7:=SingularChain
private abbrev V9:=StdSimplex
private abbrev MV:=MvPolynomial
private abbrev PL:=Polynomial
private abbrev D0 {E F:Type*} [L2 E] [L3 E] [L2 F] [L3 F]:=DifferentiableOn C_ (E:=E) (F:=F)
private abbrev D1 {E F:Type*} [L2 E] [L3 E] [L2 F] [L3 F]:=DifferentiableAt C_ (E:=E) (F:=F)
private abbrev D2 {E F:Type*} [L2 E] [L3 E] [L2 F] [L3 F]:=Differentiable C_ (E:=E) (F:=F)
private abbrev D3 {E F:Type*} [L2 E] [L3 E] [L2 F] [L3 F]:=HasFDerivAt (𝕜:=C_) (E:=E) (F:=F)
private abbrev D6 {X Y:Type*} [L0 X] [L0 Y]:=ContinuousOn (X:=X) (Y:=Y)
private abbrev Q0 {ι:Type*} {φ:ι→Type*} [∀i,L0 (φ i)] [∀i,AddCommMonoid (φ i)] [∀i,Module C_ (φ i)]:=ContinuousLinearMap.proj (R:=C_) (φ:=φ)
private abbrev Qa {R:Type*} [Semiring R] {ι:Type*} {φ:ι→Type*} [∀i,L0 (φ i)] [∀i,AddCommMonoid (φ i)] [∀i,Module R (φ i)]:=ContinuousLinearMap.proj (R:=R) (φ:=φ)
private abbrev Vb {m:ℕ}:=IsComplexSubmanifoldAt (m:=m)
private abbrev Vc {X:Type*} [L0 X] {m:ℕ}:=IsIrredClosedSubvariety (X:=X) (m:=m)
private abbrev Vd {X TX:Type*} [L0 X] [L0 TX] {m:ℕ} {hX:V0 X m} {hTX:V0 TX (m+m)}:=IsIrredConicLagrangian (hX:=hX) (hTX:=hTX)
private abbrev Vg {m:ℕ}:=IsInNashFiber (m:=m)
private abbrev Jy {a b:Sort*} {x y:a}:=@congrArg a b x y
private alias jF:=intervalIntegral.norm_integral_le_of_norm_le_const
private alias jL:=UniqueFactorizationMonoid.irreducible_iff_prime
private alias bs:=Polynomial.coeff_eq_zero_of_natDegree_lt
private alias ka:=Polynomial.coeff_eq_zero_of_degree_lt
private alias c6:=Polynomial.eq_C_of_natDegree_eq_zero
private alias fp:=Metric.closedBall_subset_closedBall
private alias hY:=ContinuousLinearMap.opNorm_le_bound
private alias kc:=ContinuousLinearMap.smulRight_apply
private alias a3:=Polynomial.C_mul_X_pow_eq_monomial
private alias eg:=Polynomial.le_natDegree_of_ne_zero
private alias ii:=MvPolynomial.totalDegree_finsetSum
private alias cf:=Submodule.Quotient.mk_surjective
private alias co:=Complex.differentiableOn_dslope
private alias iO:=eventually_nhdsWithin_of_forall
private alias aP:=ContinuousLinearMap.proj_apply
private alias a9:=Polynomial.natDegree_C_mul_le
private alias bD:=Fintype.linearIndependent_iff
private alias kp:=Metric.closedBall_subset_ball
private alias a_:=MvPolynomial.mem_support_iff
private alias bz:=MvPolynomial.totalDegree_mul
private alias bU:=Filter.tendsto_add_atTop_nat
private alias eb:=MvPolynomial.totalDegree_pow
private alias gs:=MvPolynomial.totalDegree_add
private alias kq:=Submodule.mem_span_singleton
private alias ks:=Polynomial.monic_X_pow_sub_C
private alias aN:=Filter.Eventually.of_forall
private alias bu:=Polynomial.natDegree_map_le
private alias b1:=MvPolynomial.le_totalDegree
private alias c1:=MvPolynomial.pderiv_X_of_ne
private alias es:=Polynomial.natDegree_add_le
private alias jq:=Polynomial.natDegree_mul_le
private alias aW:=mul_le_mul_of_nonneg_right
private alias bb:=Metric.eventually_nhds_iff
private alias bw:=MvPolynomial.algebraMap_eq
private alias cD:=Polynomial.finsetSum_coeff
private alias c7:=Metric.mem_closedBall_self
private alias dI:=MvPolynomial.pderiv_X_self
private alias ft:=Polynomial.coe_evalRingHom
private alias jD:=AddSubgroup.subset_closure
private alias jH:=MvPolynomial.totalDegree_X
private alias aA:=mul_le_mul_of_nonneg_left
private alias fH:=eventually_nhdsWithin_iff
private alias b6:=pi_norm_le_iff_of_nonneg
private alias d8:=MvPolynomial.monomial_eq
private alias eW:=Filter.EventuallyEq.symm
private alias eX:=Polynomial.natDegree_mul
private alias fw:=forall_apply_eq_imp_iff₂
private alias hT:=Filter.eventually_of_mem
private alias h5:=Ideal.mem_span_singleton
private alias h6:=continuousAt_dslope_same
private alias aw:=ContinuousLinearMap.ext
private alias c9:=MvPolynomial.pderiv_mul
private alias dF:=Filter.eventually_atTop
private alias ek:=MvPolynomial.algHom_ext
private alias gc:=Finsupp.single_eq_of_ne
private alias gk:=MvPolynomial.coeff_zero
private alias jP:=Set.indicator_of_notMem
private alias a7:=Polynomial.coeff_C_mul
private alias bk:=continuous_subtype_val
private alias bC:=Polynomial.coeff_X_pow
private alias cU:=Finset.sum_add_distrib
private alias dp:=differentiableAt_const
private alias jW:=Finsupp.single_eq_same
private alias jX:=Finset.sum_sub_distrib
private alias jZ:=mul_lt_mul_of_pos_left
private alias bt:=Submodule.subset_span
private alias bZ:=Metric.mem_closedBall
private alias cG:=Multiset.mem_toFinset
private alias dw:=Set.mem_singleton_iff
private alias d7:=Polynomial.coeff_zero
private alias eH:=Fin.sum_univ_castSucc
private alias fx:=Classical.choose_spec
private alias iY:=Submodule.Quotient.eq
private alias j5:=Complex.normSq_nonneg
private alias aj:=Metric.ball_mem_nhds
private alias av:=Metric.mem_ball_self
private alias ax:=MvPolynomial.aeval_X
private alias aR:=differentiable_apply
private alias aU:=Matrix.cons_val_zero
private alias aV:=differentiable_const
private alias ct:=Polynomial.coeff_map
private alias cu:=finrank_span_eq_card
private alias cT:=Polynomial.coeff_add
private alias dJ:=Set.indicator_of_mem
private alias dL:=isCompact_closedBall
private alias el:=Complex.norm_natCast
private alias em:=add_sub_cancel_right
private alias e0:=Finset.sum_eq_single
private alias e4:=Finset.single_le_sum
private alias e5:=Complex.normSq_apply
private alias fL:=Polynomial.C_ne_zero
private alias fM:=MvPolynomial.aeval_C
private alias fP:=continuous_finsetSum
private alias fQ:=continuous_circleMap
private alias iH:=mul_inv_cancel_left₀
private alias jc:=Polynomial.coeff_sub
private alias je:=Polynomial.eval_zero
private alias jU:=Polynomial.eval₂_add
private alias jV:=Polynomial.eval₂_mul
private alias j8:=hasStrictFDerivAt_pi
private alias a8:=Matrix.cons_val_one
private alias bI:=MvPolynomial.eval_X
private alias cm:=tendsto_nhds_unique
private alias cn:=differentiableOn_pi
private alias cJ:=Polynomial.eval_mul
private alias du:=MvPolynomial.eval_C
private alias dv:=Finsupp.sum_fintype
private alias fg:=norm_circleMap_zero
private alias gb:=Polynomial.eval_add
private alias g8:=Metric.tendsto_nhds
private alias jo:=circleMap_ne_center
private alias a6:=tendsto_const_nhds
private alias bq:=Metric.isOpen_ball
private alias bv:=Polynomial.eval₂_C
private alias dH:=Polynomial.eval₂_X
private alias dK:=Nat.pos_of_ne_zero
private alias eh:=nhdsWithin_le_nhds
private alias eM:=Finset.sum_eq_zero
private alias eN:=Fin.addCases_right
private alias gq:=Submodule.smul_mem
private alias jB:=Polynomial.coeff_C
private alias jC:=Polynomial.map_mul
private alias kf:=Polynomial.map_add
private alias kg:=Submodule.zero_mem
private alias kh:=Ideal.mul_mem_left
private alias ki:=Complex.normSq_pos
private alias am:=Finset.mem_filter
private alias au:=Classical.not_not
private alias aX:=Complex.norm_real
private alias bB:=Set.mem_ofPred_eq
private alias b2:=hasFDerivAt_const
private alias cB:=LinearMap.mem_ker
private alias cS:=Metric.isOpen_iff
private alias fc:=Polynomial.eval_C
private alias fd:=Submodule.span_le
private alias fN:=Finset.sum_nonneg
private alias fO:=Fin.addCases_left
private alias jp:=mul_right_cancel₀
private alias jK:=Polynomial.eval_X
private alias kj:=Submodule.add_mem
private alias kk:=Ideal.subset_span
private alias kl:=Complex.ofReal_re
private alias km:=Complex.ofReal_im
private alias kn:=Finset.sum_subset
private alias ai:=continuous_apply
private alias al:=Fin.sum_univ_two
private alias aq:=continuous_const
private alias aI:=mul_left_cancel₀
private alias aJ:=Finset.sum_congr
private alias cg:=Nat.succ_ne_zero
private alias cz:=hasDerivAt_const
private alias cL:=Filter.inter_mem
private alias c8:=Polynomial.C_mul
private alias dc:=Nat.cast_ne_zero
private alias dt:=Real.norm_eq_abs
private alias eO:=pow_le_pow_left₀
private alias gf:=Set.mem_preimage
private alias i1:=Finset.sum_apply
private alias jO:=Finset.mem_range
private alias jQ:=Real.sqrt_nonneg
private alias ko:=Polynomial.map_C
private alias ac:=dist_zero_right
private alias aH:=Metric.mem_ball
private alias aT:=tendsto_pi_nhds
private alias a1:=Finset.mem_univ
private alias ba:=norm_le_pi_norm
private alias ci:=mul_div_cancel₀
private alias cC:=inv_mul_cancel₀
private alias dr:=Pi.single_apply
private alias dz:=div_mul_cancel₀
private alias gu:=closure_minimal
private alias ig:=add_left_cancel
private alias jh:=sub_smul_dslope
private alias jM:=mul_inv_cancel₀
private alias kr:=continuousAt_id
private alias aZ:=lt_of_lt_of_le
private alias bc:=lt_of_le_of_lt
private alias b0:=hasFDerivAt_id
private alias b_:=sub_add_cancel
private alias c_:=Finset.mul_sum
private alias dd:=continuous_snd
private alias de:=hasFDerivAt_pi
private alias df:=sub_eq_add_neg
private alias e6:=sq_eq_zero_iff
private alias gd:=Finset.sum_mul
private alias gg:=pi_norm_lt_iff
private alias gh:=add_sub_cancel
private alias gX:=Complex.mul_re
private alias gY:=subset_closure
private alias iG:=continuous_fst
private alias jE:=Complex.add_re
private alias j7:=Complex.add_im
private alias bf:=Pi.smul_apply
private alias bg:=hasDerivAt_id
private alias d9:=Pi.zero_apply
private alias ey:=continuous_id
private alias eY:=continuous_pi
private alias fX:=LinearMap.ext
private alias h7:=exists_nat_gt
private alias i9:=Set.mem_image
private alias kd:=sq_pos_of_pos
private alias ke:=abs_of_nonneg
private alias aL:=min_le_right
private alias aS:=Set.mem_univ
private alias bj:=dist_eq_norm
private alias ce:=Pi.add_apply
private alias cH:=half_lt_self
private alias dy:=norm_pos_iff
private alias dV:=le_max_right
private alias iI:=one_ne_zero'
private alias jr:=Real.sqrt_sq
private alias jY:=Pi.sub_apply
private alias ay:=smul_eq_mul
private alias az:=min_le_left
private alias a5:=norm_nonneg
private alias bE:=mul_ne_zero
private alias bJ:=isOpen_univ
private alias bL:=two_ne_zero
private alias ca:=mul_eq_zero
private alias cl:=sub_eq_zero
private alias dm:=pow_ne_zero
private alias dM:=le_antisymm
private alias dN:=one_ne_zero
private alias dO:=le_max_left
private alias d5:=isClosed_eq
private alias en:=zero_le_one
private alias eE:=Subtype.ext
private alias fR:=norm_add_le
private alias gy:=div_lt_iff₀
private alias ix:=inv_ne_zero
private alias jf:=Complex.ext
private alias jN:=zero_lt_one
private alias j6:=dslope_same
private alias bG:=abs_of_pos
private alias dY:=smul_apply
private alias eB:=add_le_add
private alias eP:=pow_nonneg
private alias fu:=mul_le_mul
private alias gr:=div_eq_iff
private alias gZ:=mul_nonneg
private alias j0:=inv_nonneg
private alias bF:=mul_assoc
private alias cM:=norm_smul
private alias gz:=smul_smul
private alias g4:=add_apply
private alias i2:=sq_nonneg
private alias i3:=sub_apply
private alias jw:=zero_smul
private alias aO:=map_smul
private alias bh:=mul_zero
private alias bm:=map_zero
private alias bH:=zero_mul
private alias b4:=add_zero
private alias cj:=mul_comm
private alias ck:=sub_zero
private alias dn:=half_pos
private alias ds:=sub_self
private alias ff:=norm_mul
private alias fh:=zero_add
private alias gi:=true_and
private alias gj:=pow_succ
private alias gv:=norm_pow
private alias gw:=norm_inv
private alias h8:=Prod.ext
private alias iK:=add_comm
private alias jd:=one_smul
private alias jG:=pow_zero
private alias ak:=map_mul
private alias aC:=map_add
private alias bW:=dif_neg
private alias b3:=mul_one
private alias cs:=dif_pos
private alias cA:=Fin.ext
private alias c2:=map_pow
private alias et:=map_sub
private alias eF:=map_sum
private alias gI:=div_pos
private alias gJ:=one_mul
private alias iF:=Set.ext
private alias iJ:=map_one
private alias j2:=mul_add
private alias kb:=sub_mul
private alias aY:=if_neg
private alias bP:=if_pos
private alias cW:=lt_min
private alias jI:=not_or
private alias j1:=max_le
private lemma ei(V:Type*)[AddCommGroup V][Module ℚ V][Subsingleton V]:finrank ℚ V=0:=by
 have e:V ≃ₗ[ℚ] (Fin 0→ℚ):=LinearEquiv.ofLinearMap 0 0 (fX fun x=>Subsingleton.elim _ _)
  (fX fun x=>Subsingleton.elim _ _)
 simpa using e.finrank_eq
private instance instMetricSpaceStdSimplex (k:ℕ):MetricSpace (V9 k):=Subtype.metricSpace
private def ao{k:ℕ} (i:Fin (k+1)):V9 k:=⟨Pi.single i (1:R_),by
 refine⟨fun j=>?_,?_⟩
 · by_cases h:j=i
   · subst h;simp
   · simp[h]
 · simp⟩
private lemma cX{k:ℕ}{x y:V9 k}(h: ∀i,x.1 i=y.1 i):x=y:=eE (funext h)
private lemma ij{k:ℕ}(x:V9 k) (i:Fin (k+1)):x.1 i≤1:=(e4 (fun j _=>x.2.1 j) (a1 i)).trans_eq x.2.2
private lemma ik(k:ℕ):IsCompact {x:Fin (k+1)→R_|(∀i,0≤x i)∧ ∑i,x i=1}:=by
 refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
 · have h1:IsClosed {x:Fin (k+1)→R_|∀i,0≤x i}:=by simpa[Set.ofPred_forall] using isClosed_iInter fun i:Fin (k+1)=>isClosed_le aq (ai i)
   exact h1.inter (d5 (fP univ fun i _=>ai i) aq)
 · rw[isBounded_iff_forall_norm_le]
   refine⟨1,fun x hx=>(b6 en).2 fun i=>?_⟩
   rw[dt,ke (hx.1 i),←hx.2]
   exact e4 (fun j _=>hx.1 j) (a1 i)
private instance instCompactSpaceStdSimplex(k:ℕ):CompactSpace (V9 k):=isCompact_iff_compactSpace.1 (ik k)
private lemma gA(k:ℕ):Convex R_ {x:Fin (k+1)→R_|(∀i,0≤x i)∧ ∑i,x i=1}:=by
 intro x hx y hy a b ha hb l;refine⟨fun i=>add_nonneg (gZ ha (hx.1 i)) (gZ hb (hy.1 i)),?_⟩
 simp only[ce,bf,ay,cU,←c_,hx.2,hy.2,b3,l]
private instance instConnectedSpaceStdSimplex(k:ℕ):ConnectedSpace (V9 k):=by
 refine Subtype.connectedSpace ⟨⟨(ao 0).1,(ao 0).2⟩,?_⟩
 exact(gA k).isPreconnected
private lemma fy(x:V9 0):x=ao 0:=by
 apply cX
 intro i;fin_cases i
 have h:=x.2.2;simp at h
 simp[ao,h]
private lemma cv{k:ℕ} (i:Fin (k+2)) (x:Fin (k+1)→R_) (r:Fin (k+2)):i.insertNth (α:=fun _=>R_) (0:R_) x r=if l:(r:ℕ)<(i:ℕ) then x ⟨r,by omega⟩ else if (r:ℕ)=(i:ℕ) then 0 else x ⟨(r:ℕ)-1,by omega⟩:=by
 by_cases l:(r:ℕ)<(i:ℕ)
 · have hr:r=i.succAbove ⟨r,by omega⟩:=by
    apply cA
    rw[Fin.succAbove_of_castSucc_lt]
    · rfl
    · exact Fin.lt_def.2 l
   rw[cs l]
   conv_lhs=>rw[hr]
   exact i.insertNth_apply_succAbove (α:=fun _=>R_) 0 x ⟨r,by omega⟩
 · rw[bW l]
   by_cases heq:(r:ℕ)=(i:ℕ)
   · have hr:r=i:=cA heq
     rw[bP heq,hr,i.insertNth_apply_same (α:=fun _=>R_)]
   · have hr:r=i.succAbove ⟨(r:ℕ)-1,by omega⟩:=by
      apply cA
      rw[Fin.succAbove_of_le_castSucc]
      · simp;omega
      · change (i:ℕ)≤(r:ℕ)-1;omega
     rw[aY heq]
     conv_lhs=>rw[hr]
     exact i.insertNth_apply_succAbove (α:=fun _=>R_) 0 x ⟨(r:ℕ)-1,by omega⟩
private lemma a4{k:ℕ} (i:Fin (k+2)) (x:V9 k) (r:Fin (k+2)):(simplexFace i x).1 r=if hlt:(r:ℕ)<(i:ℕ) then x.1 ⟨r,by omega⟩ else if (r:ℕ)=(i:ℕ) then 0 else x.1 ⟨(r:ℕ)-1,by omega⟩:=by exact cv i x.1 r
private lemma iL{k:ℕ} (j i:Fin (k+2)) (l:j≤ i):(simplexFace i.succ).comp (simplexFace j)=(simplexFace j.castSucc).comp (simplexFace i):=by
 have B:(j:ℕ)≤(i:ℕ):=l;have H:(i:ℕ)<k+2:=i.2;ext x;apply cX;intro r;have I:(r:ℕ)<k+3:=r.2;refine(a4 i.succ (simplexFace j x) r).trans (Eq.trans ?_ (a4 j.castSucc (simplexFace i x) r).symm)
 have M:(i.succ:ℕ)=(i:ℕ)+1:=rfl;have G:(j.castSucc:ℕ)=(j:ℕ):=rfl;by_cases h1:(r:ℕ)<(j:ℕ)
 · rw[cs (show (r:ℕ)<(i.succ:ℕ) by omega),cs (show (r:ℕ)<(j.castSucc:ℕ) by omega),a4 j x _,a4 i x _,cs (show (r:ℕ)<(j:ℕ) from h1),cs (show (r:ℕ)<(i:ℕ) by omega)]
 · rw[bW (show ¬(r:ℕ)<(j.castSucc:ℕ) by omega)]
   by_cases h2:(r:ℕ)=(j:ℕ)
   · rw[cs (show (r:ℕ)<(i.succ:ℕ) by omega),bP (show (r:ℕ)=(j.castSucc:ℕ) from h2),a4 j x _,bW (show ¬(r:ℕ)<(j:ℕ) from h1),bP (show (r:ℕ)=(j:ℕ) from h2)]
   · rw[aY (show ¬(r:ℕ)=(j.castSucc:ℕ) from h2),a4 i x _]
     by_cases h3:(r:ℕ)<(i:ℕ)+1
     · rw[cs (show (r:ℕ)<(i.succ:ℕ) from h3),a4 j x _,bW (show ¬(r:ℕ)<(j:ℕ) from h1),aY (show ¬(r:ℕ)=(j:ℕ) from h2),cs (show (r:ℕ)-1<(i:ℕ) by omega)]
     · rw[bW (show ¬(r:ℕ)<(i.succ:ℕ) from h3)]
       by_cases h4:(r:ℕ)=(i:ℕ)+1
       · rw[bP (show (r:ℕ)=(i.succ:ℕ) from h4),bW (show ¬(r:ℕ)-1<(i:ℕ) by omega),bP (show (r:ℕ)-1=(i:ℕ) by omega)]
       · rw[aY (show ¬(r:ℕ)=(i.succ:ℕ) from h4),a4 j x _,bW (show ¬(r:ℕ)-1<(i:ℕ) by omega),aY (show ¬(r:ℕ)-1=(i:ℕ) by omega),bW (show ¬(r:ℕ)-1<(j:ℕ) by omega),aY (show ¬(r:ℕ)-1=(j:ℕ) by omega)]
private lemma bl{Y:Type*}[L0 Y](k:ℕ) (σ:C(V9 (k+1),Y)):singularBoundary Y k (single σ 1)= ∑i:Fin (k+2),((-1:ℚ)^(i:ℕ))•single (σ.comp (simplexFace i)) 1:=by simp[singularBoundary]
private lemma ec(Y:Type*)[L0 Y](k:ℕ) (c:V7 Y (k+2)):singularBoundary Y k (singularBoundary Y (k+1) c)=0:=by
 refine Finsupp.induction_linear c (by simp) (fun a b ha hb=>by simp[ha,hb]) ?_
 intro σ q
 rw[show single σ q=q•single σ (1:ℚ) by simp,aO,aO,bl,eF]
 suffices h0:(∑i:Fin (k+3),singularBoundary Y k (((-1:ℚ)^(i:ℕ))•single (σ.comp (simplexFace i)) (1:ℚ)))=0 by
  rw[h0,smul_zero]
 simp_rw[aO,bl,Finset.smul_sum,gz,←pow_add,ContinuousMap.comp_assoc];let B:Fin (k+3)×Fin (k+2)→V7 Y k:=fun p=>((-1:ℚ)^((p.1:ℕ)+(p.2:ℕ)))•single (σ.comp ((simplexFace p.1).comp (simplexFace p.2))) 1;change (∑i:Fin (k+3),∑j:Fin (k+2),B (i,j))=0
 rw[←Fintype.sum_prod_type]
 let S₁:Finset (Fin (k+3)×Fin (k+2)):=univ.filter fun p=>(p.2:ℕ)<(p.1:ℕ);let S₂:Finset (Fin (k+3)×Fin (k+2)):=univ.filter fun p=>(p.1:ℕ)≤(p.2:ℕ);have M:(univ:Finset (Fin (k+3)×Fin (k+2)))=S₁∪S₂:=by
  ext p;simp only[S₁,S₂,a1,Finset.mem_union,am,gi,true_iff]
  exact lt_or_ge (p.2:ℕ) (p.1:ℕ)
 have O:Disjoint S₁ S₂:=by
  rw[Finset.disjoint_left]
  intro p h1 h2;simp only[S₁,S₂,am] at h1 h2
  omega
 rw[M,Finset.sum_union O]
 have aK: ∑p∈S₁,B p= - ∑q∈S₂,B q:=by
  rw[←Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun p hp=>(p.2.castSucc,⟨(p.1:ℕ)-1,by
   have h1:(p.1:ℕ)<(k+2)+1:=p.1.2;have h2:1≤(p.1:ℕ):=Nat.one_le_of_lt (am.1 hp).2;exact Nat.sub_lt_left_of_lt_add h2 (lt_of_lt_of_eq h1 (Nat.add_comm _ _))⟩)) ?_ ?_ ?_ ?_
  · intro p hp
    have:=p.1.2;have:=p.2.2;have bp:=(am.1 hp).2;simp only[S₂,am,a1,gi,Fin.val_castSucc]
    omega
  · intro H ag I ab heq;have h1:=(am.1 ag).2;have h2:=(am.1 ab).2
    rw[Prod.mk.injEq] at heq
    have hj:H.2=I.2:=Fin.castSucc_inj.1 heq.1;have bn:(H.1:ℕ)-1=(I.1:ℕ)-1:=Jy Fin.val heq.2;exact h8 (cA (by omega)) hj
  · intro q hq;have bK:=(am.1 hq).2
    have:=q.1.2;have:=q.2.2
    refine⟨(q.2.succ,⟨(q.1:ℕ),by omega⟩),?_,?_⟩
    · simp only[S₁,am,a1,gi,Fin.val_succ];omega
    · ext<;>simp
  · intro p hp;have bp:=(am.1 hp).2;let l:Fin (k+2):=⟨(p.1:ℕ)-1,by omega⟩
    have hi:p.1=l.succ:=cA (by simp[l];omega)
    have br:p.2≤l:=by change (p.2:ℕ)≤(p.1:ℕ)-1;omega
    have af:=iL p.2 l br;have ap:(-1:ℚ)^((p.1:ℕ)+(p.2:ℕ))= -((-1:ℚ)^((p.2:ℕ)+(l:ℕ))):=by
     have a0:(p.1:ℕ)+(p.2:ℕ)=((p.2:ℕ)+(l:ℕ))+1:=by simp[l];omega
     rw[a0,gj];ring
    have G:(simplexFace p.1).comp (simplexFace p.2)=(simplexFace p.2.castSucc).comp (simplexFace l):=hi▸af;dsimp only[B]
    rw[G,ap,neg_smul]
    rfl
 rw[aK,neg_add_cancel]
private def bA {Y Z:Type*} [L0 Y][L0 Z] (f:C(Y,Z)) (k:ℕ):V7 Y k →ₗ[ℚ] V7 Z k:=linearCombination ℚ fun σ:C(V9 k,Y)=>single (f.comp σ) 1
private lemma bX{Y Z:Type*}[L0 Y][L0 Z] (f:C(Y,Z)) (k:ℕ) (σ:C(V9 k,Y)):bA f k (single σ 1)=single (f.comp σ) 1:=by simp[bA]
private lemma jx{Y:Type*}[L0 Y](k:ℕ)(c:V7 Y k):bA (ContinuousMap.id Y) k c=c:=by
 refine Finsupp.induction_linear c (by simp) (fun a b ha hb=>by simp[ha,hb]) ?_
 intro σ q
 rw[show single σ q=q•single σ (1:ℚ) by simp,aO,bX]
 rfl
private lemma fY{X Y Z:Type*}[L0 X][L0 Y][L0 Z] (g:C(Y,Z)) (f:C(X,Y)) (k:ℕ) (c:V7 X k):bA g k (bA f k c)=bA (g.comp f) k c:=by
 refine Finsupp.induction_linear c (by simp) (fun a b ha hb=>by simp[ha,hb]) ?_
 intro σ q
 rw[show single σ q=q•single σ (1:ℚ) by simp,aO,aO,bX,aO,bX,bX,ContinuousMap.comp_assoc]
private lemma a2{Y Z:Type*}[L0 Y][L0 Z] (f:C(Y,Z)) (k:ℕ) (c:V7 Y (k+1)):singularBoundary Z k (bA f (k+1) c)=bA f k (singularBoundary Y k c):=by
 refine Finsupp.induction_linear c (by simp) (fun a b ha hb=>by simp[ha,hb]) ?_
 intro σ q
 rw[show single σ q=q•single σ (1:ℚ) by simp,aO,aO,bX,aO,bl,bl,aO,eF]
 refine Jy (q• ·) (aJ rfl fun i _=>?_)
 rw[aO,bX,ContinuousMap.comp_assoc]
private def eC (Y:Type*) [L0 Y]:V7 Y 0 →ₗ[ℚ] ℚ:=linearCombination ℚ fun _:C(V9 0,Y)=>(1:ℚ)
private lemma eL{Y:Type*}[L0 Y] (σ:C(V9 0,Y)):eC Y (single σ 1)=1:=by simp[eC]
private lemma hJ(Y:Type*)[L0 Y](c:V7 Y 1):eC Y (singularBoundary Y 0 c)=0:=by
 refine Finsupp.induction_linear c (by simp) (fun a b ha hb=>by simp[ha,hb]) ?_
 intro σ q
 rw[show single σ q=q•single σ (1:ℚ) by simp,aO,aO,bl,al,aC,aO,aO,eL,eL]
 simp
private lemma eD{Y:Type*}[L0 Y](I:Y) (af: ∀y:Y,∃γ:C(V9 1,Y),γ (ao 1)=y∧γ (ao 0)=I):finrank ℚ (SingularHomology Y 0)=1:=by
 let B:=LinearMap.range (singularBoundary Y 0);have aK:B≤ker (eC Y):=by
  rintro _ ⟨c,rfl⟩;exact hJ Y c
 let φ:SingularHomology Y 0 →ₗ[ℚ] ℚ:=Submodule.liftQ B (eC Y) aK;let M:C(V9 0,Y):=const _ I;let l:SingularHomology Y 0:=Submodule.Quotient.mk (single M 1);let ψ:ℚ →ₗ[ℚ] SingularHomology Y 0:=LinearMap.toSpanSingleton ℚ (SingularHomology Y 0) l;have G: ∀c:V7 Y 0,φ (Submodule.Quotient.mk c:SingularHomology Y 0)=eC Y c:=fun _=>rfl;have ab:φ.comp ψ=LinearMap.id:=by
  apply fX;intro q;change φ (q•l)=q
  rw[aO,G,eL,ay,b3]
 have H: ∀σ:C(V9 0,Y),(Submodule.Quotient.mk (single σ 1):SingularHomology Y 0)=l:=by
  intro σ;obtain ⟨γ,a0,ap⟩:=af (σ (ao 0));symm
  refine(iY B).2 ⟨-single γ 1,?_⟩
  rw[map_neg,bl,al]
  have bn:γ.comp (simplexFace 0)=σ:=by
   ext x;rw[fy x]
   have hv:simplexFace (0:Fin 2) (ao 0)=ao 1:=by apply cX;intro i;fin_cases i<;>(rw[a4];simp[ao])
   change γ (simplexFace 0 (ao 0))=σ (ao 0)
   rw[hv,a0]
  have bp:γ.comp (simplexFace 1)=M:=by
   ext x;rw[fy x]
   have hv:simplexFace (1:Fin 2) (ao 0)=ao 0:=by apply cX;intro i;fin_cases i<;>(rw[a4];simp[ao])
   change γ (simplexFace 1 (ao 0))=I
   rw[hv,ap]
  rw[bn,bp];simp only[Fin.val_zero,jG,jd,Fin.val_one,pow_one,neg_one_smul];abel
 have ag:ψ.comp φ=LinearMap.id:=by
  apply fX;intro z;obtain ⟨c,rfl⟩:=cf B z;change ψ (φ (Submodule.Quotient.mk c:SingularHomology Y 0))=(Submodule.Quotient.mk c:SingularHomology Y 0);refine Finsupp.induction_linear c (by change ψ (φ 0)=0;rw[bm,bm]) (fun a b ha hb=>?_) ?_
  · have O:(Submodule.Quotient.mk (a+b):SingularHomology Y 0)=Submodule.Quotient.mk a+Submodule.Quotient.mk b:=rfl;exact(Jy (fun u=>ψ (φ u)) O).trans ((Jy ψ (φ.map_add _ _)).trans ((ψ.map_add _ _).trans (congrArg₂ (·+ ·) ha hb)))
  · intro σ q;have O:(Submodule.Quotient.mk (single σ q):SingularHomology Y 0)=q•(Submodule.Quotient.mk (single σ 1):SingularHomology Y 0):=by rw[show single σ q=q•single σ (1:ℚ) by simp];rfl
    refine(Jy (fun u=>ψ (φ u)) O).trans ?_
    refine((Jy ψ (φ.map_smul q _)).trans (ψ.map_smul q _)).trans ?_
    rw[G,eL]
    exact(Jy (q• ·) (jd ℚ l)).trans ((Jy (q• ·) (H σ).symm).trans O.symm)
 have hequiv:SingularHomology Y 0 ≃ₗ[ℚ] ℚ:=LinearEquiv.ofLinearMap φ ψ ab ag
 rw[hequiv.finrank_eq,Module.finrank_self]
private lemma eQ{Y:Type*}[L0 Y][IsEmpty Y]:eulerChar Y=0:=by
 unfold eulerChar
 convert tsum_zero with k
 have:IsEmpty C(V9 k,Y):=⟨fun σ=>IsEmpty.false (σ (ao 0))⟩;have:Subsingleton (SingularHomology Y k):=by cases k<;>dsimp[SingularHomology]<;>infer_instance
 rw[ei _]
 simp
private def e_ {k:ℕ} (x:V9 (k+1)) (hx:x.1 0≠1):V9 k:=⟨fun j=>x.1 j.succ/(1-x.1 0),by
 have G:x.1 0<1:=lt_of_le_of_ne (ij x 0) hx;have l:0<1-x.1 0:=sub_pos.2 G;refine⟨fun j=>div_nonneg (x.2.1 j.succ) l.le,?_⟩
 rw[←Finset.sum_div]
 have H:x.1 0+ ∑j:Fin (k+1),x.1 j.succ=1:=by rw[←Fin.sum_univ_succ,x.2.2]
 have B: ∑j:Fin (k+1),x.1 j.succ=1-x.1 0:=by linarith
 rw[B,div_self l.ne']⟩
private def ez {Y:Type*} [L0 Y] (af:Y) (H:R_→Y→Y) (hH:Continuous (uncurry H)) (hb: ∀y,H 0 y=af) (k:ℕ) (σ:C(V9 k,Y)):C(V9 (k+1),Y):=⟨fun x=>by
 classical
 exact if hx:x.1 0=1 then af else H (1-x.1 0) (σ (e_ x hx)),by
 classical
 have M:Continuous (fun w:V9 (k+1)=>w.1):=bk
 rw[continuous_iff_continuousAt]
 intro x;by_cases hx:x.1 0=1
 · rw[ContinuousAt,cs hx,Filter.tendsto_iff_forall_eventually_mem]
   intro U hU;let G:R_×V9 k→Y:=fun p=>H p.1 (σ p.2);have fv:Continuous G:=hH.comp (continuous_fst.prodMk (σ.continuous.comp dd));have gn: ∀z:V9 k,∃δ:R_,0<δ∧ ∃W:Set (V9 k),IsOpen W∧z∈W∧ ∀t:R_,|t|<δ→ ∀w∈W,G (t,w)∈U:=by
    intro z;have hz:G ⁻¹' U∈nhds ((0:R_),z):=fv.continuousAt.preimage_mem_nhds (by simpa[G,hb] using hU)
    rw[nhds_prod_eq] at hz
    rcases Filter.mem_prod_iff.1 hz with⟨A,hA,B,hB,e2⟩;rcases Metric.mem_nhds_iff.1 hA with⟨δ,ha,c0⟩;rcases mem_nhds_iff.1 hB with⟨W,ev,a0,e1⟩;exact⟨δ,ha,W,a0,e1,fun t ht w hw=>e2 ⟨c0 (by simpa[Real.dist_eq] using ht),ev hw⟩⟩
   choose bK cP Wf e3 cQ br using gn;rcases isCompact_univ.elim_finite_subcover Wf e3 (fun z _=>Set.mem_iUnion.2 ⟨z,cQ z⟩) with⟨F,aK⟩;have cV:F.Nonempty:=by
    rcases Set.mem_iUnion₂.1 (aK (aS (ao 0))) with⟨z,cw,_⟩;exact⟨z,cw⟩
   obtain ⟨ap,d1,ab⟩:=F.exists_min_image bK cV;let V₁:Set R_:=ball (0:R_) (bK ap);have d2:V₁∈nhds (0:R_):=aj 0 (cP ap);have db: ∀t∈V₁,∀w:V9 k,G (t,w)∈U:=by
    intro t ht w;rcases Set.mem_iUnion₂.1 (aK (aS w)) with⟨z,cw,eq⟩;refine br z t ?_ w eq
    have hc:|t|<bK ap:=by simpa[V₁,Real.dist_eq] using ht
    exact aZ hc (ab z cw)
   have ag:ContinuousAt (fun w:V9 (k+1)=>1-w.1 0) x:=(continuous_const.sub ((ai 0).comp M)).continuousAt;have d3:1-x.1 0=0:=by rw[hx,ds]
   have bn:V₁∈nhds (1-x.1 0):=by rwa[d3]
   have eR: ∀ᶠ w:V9 (k+1) in nhds x,1-w.1 0∈V₁:=ag.preimage_mem_nhds bn;refine eR.mono fun w hw=>?_
   by_cases ch:w.1 0=1
   · rw[cs ch];exact mem_of_mem_nhds hU
   · simp only[bW ch]
     exact db _ hw (e_ w ch)
 · let S:Set (V9 (k+1)):={w|w.1 0≠1};have I:IsOpen S:=isOpen_ne_fun ((ai 0).comp M) aq;let l:V9 (k+1)→V9 k:=fun w=>if hw:w.1 0=1 then ao 0 else e_ w hw;have O:ContinuousAt l x:=by
    have da:ContinuousAt (fun w:V9 (k+1)=>fun j:Fin (k+1)=>w.1 j.succ/(1-w.1 0)) x:=continuousAt_pi.2 fun j=>(((ai j.succ).comp M).continuousAt).div
     (continuousAt_const.sub ((ai 0).comp M).continuousAt)
     (sub_ne_zero.2 (Ne.symm hx))
    have heq:(fun w=>(l w).1) =ᶠ[nhds x]
     (fun w:V9 (k+1)=>fun j:Fin (k+1)=>w.1 j.succ/(1-w.1 0)):=by
     filter_upwards[I.mem_nhds hx] with w hw
     change (if h:w.1 0=1 then ao 0 else e_ w h).1=_
     rw[bW hw];rfl
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 (da.congr heq.symm)
   have bp:ContinuousAt (fun w:V9 (k+1)=>H (1-w.1 0) (σ (l w))) x:=hH.continuousAt.comp ((continuousAt_const.sub
    ((ai 0).comp M).continuousAt).prodMk
    (σ.continuous.continuousAt.comp O))
   refine bp.congr ?_
   filter_upwards[I.mem_nhds hx] with w hw
   change H (1-w.1 0) (σ (if h:w.1 0=1 then ao 0 else e_ w h))=if h:w.1 0=1 then af else H (1-w.1 0) (σ (e_ w h))
   rw[bW hw,bW hw]⟩
private lemma hK{Y:Type*}[L0 Y](l:Y)(H:R_→Y→Y) (hH:Continuous (uncurry H)) (M: ∀y,H 0 y=l) (O: ∀y,H 1 y=y) (k:ℕ) (σ:C(V9 k,Y)):(ez l H hH M k σ).comp (simplexFace 0)=σ:=by
 ext z
 have B:(simplexFace 0 z).1 0=0:=(0:Fin (k+2)).insertNth_apply_same (α:=fun _=>R_) 0 z.1;have I:(simplexFace 0 z).1 0≠1:=by rw[B];norm_num
 change (if hx:(simplexFace 0 z).1 0=1 then l else H (1-(simplexFace 0 z).1 0) (σ (e_ (simplexFace 0 z) hx)))=σ z
 rw[bW I]
 have G:e_ (simplexFace 0 z) I=z:=by
  apply cX;intro j;change (0:Fin (k+2)).insertNth (α:=fun _=>R_) 0 z.1 j.succ/(1-(simplexFace 0 z).1 0)=z.1 j
  rw[B,ck,div_one]
  exact(0:Fin (k+2)).insertNth_apply_succAbove (α:=fun _=>R_) 0 z.1 j
 rw[G,B,ck,O]
private lemma iy{Y:Type*}[L0 Y](l:Y)(H:R_→Y→Y) (hH:Continuous (uncurry H)) (B: ∀y,H 0 y=l) (σ:C(V9 0,Y)):(ez l H hH B 0 σ).comp (simplexFace 1)=const _ l:=by
 ext z
 rw[fy z]
 have G:(simplexFace (1:Fin 2) (ao 0)).1 0=1:=by
  change (1:Fin 2).insertNth (α:=fun _=>R_) 0 (Pi.single 0 1) 0=1
  rw[cv];simp
 change (if hx:(simplexFace 1 (ao 0)).1 0=1 then l else H (1-(simplexFace 1 (ao 0)).1 0) (σ (e_ (simplexFace 1 (ao 0)) hx)))=l
 rw[cs G]
private lemma g9{Y:Type*}[L0 Y](l:Y)(H:R_→Y→Y) (hH:Continuous (uncurry H)) (M: ∀y,H 0 y=l) (n:ℕ) (σ:C(V9 (n+1),Y)) (j:Fin (n+2)):(ez l H hH M (n+1) σ).comp (simplexFace j.succ)=ez l H hH M n (σ.comp (simplexFace j)):=by
 ext z
 have B:(simplexFace j.succ z).1 0=z.1 0:=by
  change j.succ.insertNth (α:=fun _=>R_) 0 z.1 (j.succ.succAbove 0)=z.1 0;exact j.succ.insertNth_apply_succAbove (α:=fun _=>R_) 0 z.1 0
 by_cases h1:z.1 0=1
 · have G:(simplexFace j.succ z).1 0=1:=B.trans h1;change (if hx:(simplexFace j.succ z).1 0=1 then l else _)=(if hx:z.1 0=1 then l else _)
   rw[cs G,cs h1]
 · have G:(simplexFace j.succ z).1 0≠1:=fun h=>h1 (B.symm.trans h);change (if hx:(simplexFace j.succ z).1 0=1 then l else H (1-(simplexFace j.succ z).1 0) (σ (e_ (simplexFace j.succ z) hx)))=(if hx:z.1 0=1 then l else H (1-z.1 0) (σ (simplexFace j (e_ z hx))))
   rw[bW G,bW h1]
   have I:e_ (simplexFace j.succ z) G=simplexFace j (e_ z h1):=by
    apply cX;intro r;change j.succ.insertNth (α:=fun _=>R_) 0 z.1 r.succ/(1-(simplexFace j.succ z).1 0)=j.insertNth (α:=fun _=>R_) 0 (fun t=>z.1 t.succ/(1-z.1 0)) r
    rw[B,cv,cv]
    simp only[Fin.val_succ,add_lt_add_iff_right,add_left_inj]
    by_cases O:(r:ℕ)<(j:ℕ)
    · simp[O]
    · by_cases heq:(r:ℕ)=(j:ℕ)
      · simp[heq]
      · simp only[bW O,aY heq]
        have ab:(⟨(r:ℕ)+1-1,by omega⟩:Fin (n+2))=(⟨(r:ℕ)-1,by omega⟩:Fin (n+1)).succ:=by apply cA;simp;omega
        rw[ab]
   rw[I,B]
private lemma dB{Y:Type*}[L0 Y](l:Y)(H:R_→Y→Y) (hH:Continuous (uncurry H)) (B: ∀y,H 0 y=l) (M: ∀y,H 1 y=y) (n:ℕ):Subsingleton (SingularHomology Y (n+1)):=by
 let S: ∀k,V7 Y k →ₗ[ℚ] V7 Y (k+1):=fun k=>linearCombination ℚ fun σ=>single (ez l H hH B k σ) 1;have I: ∀c:V7 Y (n+1),singularBoundary Y (n+1) (S (n+1) c)+S n (singularBoundary Y n c)=c:=by
  intro c;refine Finsupp.induction_linear c (by simp) (fun a b ha hb=>by
   calc singularBoundary Y (n+1) (S (n+1) (a+b))+S n (singularBoundary Y n (a+b))
       = (singularBoundary Y (n+1) (S (n+1) a)+S n (singularBoundary Y n a))+(singularBoundary Y (n+1) (S (n+1) b)+S n (singularBoundary Y n b)):=by simp only[aC];abel
     _ = a+b:=by rw[ha,hb]) ?_
  intro σ q
  rw[show single σ q=q•single σ (1:ℚ) by simp]
  simp only[aO,←smul_add]
  refine Jy (q• ·) ?_
  have O:S (n+1) (single σ 1)=single (ez l H hH B (n+1) σ) 1:=by simp[S]
  rw[O,bl,Fin.sum_univ_succ,Fin.val_zero,jG,jd,hK l H hH B M,bl,eF]
  have G:(∑j:Fin (n+2),((-1:ℚ)^(j.succ:ℕ))•single ((ez l H hH B (n+1) σ).comp (simplexFace j.succ)) 1)+(∑j:Fin (n+2),S n (((-1:ℚ)^(j:ℕ))•single (σ.comp (simplexFace j)) 1))=0:=by
   rw[←cU]
   refine eM fun j _=>?_
   rw[aO,g9 l H hH B]
   have ab:S n (single (σ.comp (simplexFace j)) 1)=single (ez l H hH B n (σ.comp (simplexFace j))) 1:=by simp[S]
   rw[ab,Fin.val_succ,gj]
   simp[neg_smul]
  rw[add_assoc,G,b4]
 refine Submodule.Quotient.subsingleton_iff.2 ?_
 rw[eq_top_iff]
 rintro⟨c,hc⟩ _;change c∈LinearMap.range (singularBoundary Y (n+1));refine⟨S (n+1) c,?_⟩
 have h:=I c
 rw[cB.1 hc,bm,b4] at h
 exact h
private lemma g_{Y:Type*}[L0 Y](l:Y)(H:R_→Y→Y) (hH:Continuous (uncurry H)) (B: ∀y,H 0 y=l) (G: ∀y,H 1 y=y):eulerChar Y=1:=by
 have h0:finrank ℚ (SingularHomology Y 0)=1:=by
  refine eD l fun y=>?_
  refine⟨⟨fun x=>H (x.1 1) y,hH.comp (((ai 1).comp (bk:Continuous fun x:V9 1=>x.1)).prodMk aq)⟩,?_,?_⟩
  · change H ((ao 1:V9 1).1 1) y=y;simp[ao,G]
  · change H ((ao 0:V9 1).1 1) y=l;simp[ao,B]
 unfold eulerChar
 rw[tsum_eq_single 0]
 · simp[h0]
 · intro k hk;rcases Nat.exists_eq_succ_of_ne_zero hk with⟨n,rfl⟩
   have:=dB l H hH B G n
   rw[ei _]
   simp
private lemma jy: ∀m:ℕ,(∑i:Fin m,(-1:ℚ)^(i:ℕ))=if Even m then 0 else 1
|0=>by simp
|m+1=>by
  rw[eH,Fin.val_last]
  simp only[Fin.val_castSucc,jy m]
  rcases Nat.even_or_odd m with hm|hm
  · have h1: ¬Even (m+1):=by rw[Nat.even_add_one,not_not];exact hm
    simp[hm,h1,hm.neg_one_pow]
  · have l: ¬Even m:=Nat.not_even_iff_odd.2 hm;have h1:Even (m+1):=Nat.even_add_one.2 l;simp[l,h1,hm.neg_one_pow]
private lemma eI{Y:Type*}[L0 Y][DiscreteTopology Y]{k:ℕ} (σ:C(V9 k,Y)):σ=const _ (σ (ao 0)):=by
 ext x
 have l:IsClopen (σ ⁻¹' {σ (ao 0)}):=⟨(isClosed_discrete {σ (ao 0)}).preimage σ.continuous,(isOpen_discrete {σ (ao 0)}).preimage σ.continuous⟩;have B:σ ⁻¹' {σ (ao 0)}=Set.univ:=IsClopen.eq_univ l ⟨ao 0,rfl⟩;have hx:x∈σ ⁻¹' {σ (ao 0)}:=by rw[B];trivial
 exact hx
private lemma fz{Y:Type*}[L0 Y][DiscreteTopology Y](k:ℕ) (c:V7 Y (k+1)):singularBoundary Y k c=if Even k then 0 else Finsupp.mapDomain (fun σ:C(V9 (k+1),Y)=>const (V9 k) (σ (ao 0))) c:=by
 have B:Even (k+2)↔Even k:=by rw[show k+2=(k+1)+1 from rfl,Nat.even_add_one,Nat.even_add_one,not_not]
 refine Finsupp.induction_linear c (by split_ifs<;>simp)
  (fun a b ha hb=>by rw[aC,ha,hb];split_ifs<;>simp[Finsupp.mapDomain_add]) ?_
 intro σ q
 rw[show single σ q=q•single σ (1:ℚ) by simp,aO,bl]
 have l: ∀i:Fin (k+2),σ.comp (simplexFace i)=const (V9 k) (σ (ao 0)):=by
  intro i;have G:=eI σ;ext x
  exact Jy (fun f:C(V9 (k+1),Y)=>f (simplexFace i x)) G
 simp_rw[l,←Finset.sum_smul,jy (k+2),B];split_ifs with hk
 · simp
 · simp[Finsupp.mapDomain_single]
private lemma gK{Y:Type*}[L0 Y][DiscreteTopology Y][Finite Y]:eulerChar Y=(Nat.card Y:ℤ):=by
 let e: ∀k,C(V9 k,Y) ≃ Y:=fun k =>
  { toFun:=fun σ=>σ (ao 0)
    invFun:=fun y=>const _ y
    left_inv:=fun σ=>(eI σ).symm
    right_inv:=fun _=>rfl}
 have h0:finrank ℚ (SingularHomology Y 0)=Nat.card Y:=by
  have l:LinearMap.range (singularBoundary Y 0)=⊥:=by
   rw[eq_bot_iff]
   rintro _ ⟨c,rfl⟩;simp[fz 0 c]
  have heq1:SingularHomology Y 0 ≃ₗ[ℚ] V7 Y 0:=Submodule.quotEquivOfEqBot _ l;have heq2:V7 Y 0 ≃ₗ[ℚ] (Y →₀ ℚ):=Finsupp.domLCongr (e 0);cases nonempty_fintype Y
  have heq3:(Y →₀ ℚ) ≃ₗ[ℚ] (Y→ℚ):=Finsupp.linearEquivFunOnFinite ℚ ℚ Y
  rw[heq1.finrank_eq,heq2.finrank_eq,heq3.finrank_eq,Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]
 have O: ∀n:ℕ,Subsingleton (SingularHomology Y (n+1)):=by
  intro n;refine Submodule.Quotient.subsingleton_iff.2 ?_
  rw[eq_top_iff]
  rintro⟨c,hc⟩ _;change c∈LinearMap.range (singularBoundary Y (n+1));have G:=cB.1 hc
  rw[fz n c] at G
  rcases Nat.even_or_odd n with hn|hn
  · have ab: ¬Even (n+1):=by simpa[Nat.even_add_one] using hn
    refine⟨Finsupp.mapDomain (fun σ:C(V9 (n+1),Y)=>const (V9 (n+2)) (σ (ao 0))) c,?_⟩
    rw[fz (n+1),aY ab,←Finsupp.mapDomain_comp]
    convert @Finsupp.mapDomain_id _ _ _ c
    ext σ x
    exact(Jy (fun f:C(V9 (n+1),Y)=>f x) (eI σ)).symm
  · have I: ¬Even n:=Nat.not_even_iff_odd.2 hn
    rw[aY I] at G
    have M:Injective (fun σ:C(V9 (n+1),Y)=>const (V9 n) (σ (ao 0))):=by
     intro H B h;have hv:H (ao 0)=B (ao 0):=Jy (fun f:C(V9 n,Y)=>f (ao 0)) h;exact(e (n+1)).injective hv
    have af:c=0:=Finsupp.mapDomain_injective M (G.trans Finsupp.mapDomain_zero.symm);exact af▸⟨0,bm _⟩
 unfold eulerChar
 rw[tsum_eq_single 0]
 · simp[h0]
 · intro k hk;rcases Nat.exists_eq_succ_of_ne_zero hk with⟨n,rfl⟩
   have:=O n
   rw[ei _]
   simp
private lemma gl{Y:Type*}[L0 Y][T2Space Y][Finite Y]:eulerChar Y=(Nat.card Y:ℤ):=by
 have:DiscreteTopology Y:=Finite.instDiscreteTopology;exact gK
private def cd {k:ℕ} (i:Fin (k+1)):C(V9 (k+1),V9 k):=⟨fun x=>⟨fun r=>if (r:ℕ)<(i:ℕ) then x.1 r.castSucc else if (r:ℕ)=(i:ℕ) then x.1 i.castSucc+x.1 i.succ else x.1 r.succ,by
 refine⟨fun r=>?_,?_⟩
 · dsimp only
   split_ifs
   · exact x.2.1 _
   · exact add_nonneg (x.2.1 _) (x.2.1 _)
   · exact x.2.1 _
 · have B: ∀(m:ℕ) (f:Fin (m+2)→R_) (p:Fin (m+1)),(∑r:Fin (m+1),if (r:ℕ)<(p:ℕ) then f r.castSucc else if (r:ℕ)=(p:ℕ) then f p.castSucc+f p.succ else f r.succ)= ∑s:Fin (m+2),f s:=by
    intro m;induction m with
   |zero =>
     intro f p;fin_cases p
     simp[Fin.sum_univ_two]
   |succ m ih =>
     intro f p;refine Fin.lastCases ?_ ?_ p
     · rw[eH]
       have M:(∑r:Fin (m+1),if (r.castSucc:ℕ)<(last (m+1):ℕ) then f r.castSucc.castSucc
        else if (r.castSucc:ℕ)=(last (m+1):ℕ) then f (last (m+1)).castSucc+f (last (m+1)).succ
        else f r.castSucc.succ)= ∑r:Fin (m+1),f r.castSucc.castSucc:=by
        refine aJ rfl fun r _=>?_
        rw[bP (show (r.castSucc:ℕ)<(last (m+1):ℕ) from r.2)]
       rw[M]
       have O: ¬(last (m+1):ℕ)<(last (m+1):ℕ):=lt_irrefl _
       rw[aY O,bP rfl,←add_assoc]
       have h1:=eH (fun s:Fin (m+2)=>f s.castSucc);have h2:=eH f;have ab:(last (m+1)).succ=last (m+2):=rfl
       rw[ab] at *
       linarith
     · intro p₀
       rw[eH]
       have ag:=p₀.2;have H: ¬(last (m+1):ℕ)<(p₀.castSucc:ℕ):=not_lt.2 p₀.2.le;have G: ¬(last (m+1):ℕ)=(p₀.castSucc:ℕ):=by simp[last];omega
       rw[aY H,aY G]
       have af:=ih (fun s=>f s.castSucc) p₀;have l:(∑x:Fin (m+1),if (x.castSucc:ℕ)<(p₀.castSucc:ℕ) then f x.castSucc.castSucc
        else if (x.castSucc:ℕ)=(p₀.castSucc:ℕ) then f p₀.castSucc.castSucc+f p₀.castSucc.succ
        else f x.castSucc.succ)= ∑s:Fin (m+2),f s.castSucc:=af
       rw[l,show (last (m+1)).succ=last (m+2) from rfl,←eH f]
   exact(B k x.1 i).trans x.2.2⟩,by
 have hv:Continuous (fun x:V9 (k+1)=>x.1):=bk;refine Continuous.subtype_mk (eY fun r=>?_) _
 by_cases I:(r:ℕ)<(i:ℕ)
 · exact((ai r.castSucc).comp hv).congr fun x=>(bP I).symm
 · by_cases heq:(r:ℕ)=(i:ℕ)
   · exact(((ai i.castSucc).comp hv).add ((ai i.succ).comp hv)).congr fun x=>((aY I).trans (bP heq)).symm
   · exact((ai r.succ).comp hv).congr fun x=>((aY I).trans (aY heq)).symm⟩
private lemma dC{k:ℕ} (i:Fin (k+1)) (x:V9 (k+1)) (r:Fin (k+1)):(cd i x).1 r=if (r:ℕ)<(i:ℕ) then x.1 r.castSucc else if (r:ℕ)=(i:ℕ) then x.1 i.castSucc+x.1 i.succ else x.1 r.succ:=rfl
private def dU{k:ℕ} (i:Fin (k+1)) (x:V9 (k+1)):R_:= ∑r∈univ.filter (fun r:Fin (k+2)=>(i:ℕ)<(r:ℕ)),x.1 r
private def cE {Y Z:Type*} [L0 Y][L0 Z] (H:R_→Y→Z) (hH:Continuous (uncurry H)) {k:ℕ} (i:Fin (k+1)) (σ:C(V9 k,Y)):C(V9 (k+1),Z):=⟨fun x=>H (dU i x) (σ (cd i x)),hH.comp ((fP (univ.filter fun r:Fin (k+2)=>(i:ℕ)<(r:ℕ)) fun r _=>(ai r).comp (bk:Continuous fun x:V9 (k+1)=>x.1)).prodMk (σ.continuous.comp (cd i).continuous))⟩
private lemma fa{k:ℕ} (i:Fin (k+1)) (j:Fin (k+2)) (z:V9 k):dU i (simplexFace j z)=if (j:ℕ)≤(i:ℕ) then ∑s∈univ.filter (fun s:Fin (k+1)=>(i:ℕ)≤(s:ℕ)),z.1 s else ∑s∈univ.filter (fun s:Fin (k+1)=>(i:ℕ)<(s:ℕ)),z.1 s:=by
 unfold dU;change (∑r∈univ.filter (fun r:Fin (k+2)=>(i:ℕ)<(r:ℕ)),j.insertNth (α:=fun _=>R_) 0 z.1 r)=_;split_ifs with h1
 · refine Finset.sum_bij (fun r hr=>⟨(r:ℕ)-1,by
    have:=(am.1 hr).2;omega⟩) ?_ ?_ ?_ ?_
   · intro r hr
     have:=(am.1 hr).2
     simp only[am,a1,gi];omega
   · intro H B M G heq;have h₁:=(am.1 B).2;have h₂:=(am.1 G).2;have hv:=Jy Fin.val heq;dsimp at hv
     exact cA (by omega)
   · intro s hs
     have:=(am.1 hs).2
     refine⟨s.succ,?_,by ext;simp⟩
     simp only[am,a1,gi,Fin.val_succ];omega
   · intro r hr
     have:=(am.1 hr).2
     rw[cv,bW (show ¬(r:ℕ)<(j:ℕ) by omega),aY (show ¬(r:ℕ)=(j:ℕ) by omega)]
 · have I:(∑r∈univ.filter (fun r:Fin (k+2)=>(i:ℕ)<(r:ℕ)),j.insertNth (α:=fun _=>R_) 0 z.1 r)= ∑r∈univ.filter (fun r:Fin (k+2)=>(i:ℕ)<(r:ℕ)∧r≠j),j.insertNth (α:=fun _=>R_) 0 z.1 r:=by
    symm
    refine kn (fun r hr=>by
     simp only[am] at hr ⊢;exact⟨hr.1,hr.2.1⟩) ?_
    intro r hr af;simp only[am,a1,gi] at hr af
    have O:r=j:=au.1 (fun h=>af ⟨hr,h⟩)
    rw[O,j.insertNth_apply_same (α:=fun _=>R_)]
   rw[I]
   refine Finset.sum_bij (fun r hr=>if l:(r:ℕ)<(j:ℕ) then ⟨(r:ℕ),by omega⟩ else ⟨(r:ℕ)-1,by omega⟩) ?_ ?_ ?_ ?_
   · intro r hr;rcases (am.1 hr).2 with⟨br,O⟩;have ab:(r:ℕ)≠(j:ℕ):=fun h=>O (cA h);split_ifs with l<;>simp only[am,a1,gi]<;>omega
   · intro H B M G heq;rcases (am.1 B).2 with⟨_,aK⟩;rcases (am.1 G).2 with⟨_,ap⟩;have bn:(H:ℕ)≠(j:ℕ):=fun h=>aK (cA h);have bp:(M:ℕ)≠(j:ℕ):=fun h=>ap (cA h);have hv:=Jy Fin.val heq;by_cases a:(H:ℕ)<(j:ℕ)<;>by_cases b:(M:ℕ)<(j:ℕ) <;>
      simp[a,b] at hv<;>exact cA (by omega)
   · intro s hs;have ag:=(am.1 hs).2;by_cases l:(s:ℕ)<(j:ℕ)
     · refine⟨s.castSucc,?_,by simp[l]⟩
       simp only[am,a1,gi,Fin.val_castSucc]
       exact⟨ag,fun h=>by have:=Jy Fin.val h;dsimp at this;omega⟩
     · refine⟨s.succ,?_,?_⟩
       · simp only[am,a1,gi,Fin.val_succ]
         exact⟨by omega,fun h=>by have:=Jy Fin.val h;simp at this;omega⟩
       · have a0: ¬(s.succ:ℕ)<(j:ℕ):=by simp;omega
         rw[bW a0];ext;simp
   · intro r hr;rcases (am.1 hr).2 with⟨_,O⟩;have ab:(r:ℕ)≠(j:ℕ):=fun h=>O (cA h)
     rw[cv]
     by_cases l:(r:ℕ)<(j:ℕ)
     · rw[cs l,cs l]
     · rw[bW l,aY ab,bW l]
private lemma eS{k:ℕ} (i:Fin (k+1)) (j:Fin (k+2)) (h:(j:ℕ)=(i:ℕ)∨(j:ℕ)=(i:ℕ)+1) (z:V9 k):cd i (simplexFace j z)=z:=by
 apply cX;intro r;change (if (r:ℕ)<(i:ℕ) then j.insertNth (α:=fun _=>R_) 0 z.1 r.castSucc else if (r:ℕ)=(i:ℕ) then j.insertNth (α:=fun _=>R_) 0 z.1 i.castSucc+j.insertNth (α:=fun _=>R_) 0 z.1 i.succ else j.insertNth (α:=fun _=>R_) 0 z.1 r.succ)=z.1 r;by_cases l:(r:ℕ)<(i:ℕ)
 · rw[bP l,cv,cs (show (r.castSucc:ℕ)<(j:ℕ) by simp;omega)]
   exact Jy z.1 (cA rfl)
 · rw[aY l]
   by_cases heq:(r:ℕ)=(i:ℕ)
   · rw[bP heq,cv,cv]
     have hr:r=i:=cA heq;subst hr;rcases h with h0|h1
     · rw[bW (show ¬(r.castSucc:ℕ)<(j:ℕ) by simp[h0]),bP (show (r.castSucc:ℕ)=(j:ℕ) by simp[h0]),bW (show ¬(r.succ:ℕ)<(j:ℕ) by simp[h0]),aY (show ¬(r.succ:ℕ)=(j:ℕ) by simp[h0]),fh];exact Jy z.1 (cA (by simp))
     · rw[cs (show (r.castSucc:ℕ)<(j:ℕ) by simp[h1]),bW (show ¬(r.succ:ℕ)<(j:ℕ) by simp[h1]),bP (show (r.succ:ℕ)=(j:ℕ) by simp[h1]),b4];exact Jy z.1 (cA (by simp))
   · rw[aY heq,cv,bW (show ¬(r.succ:ℕ)<(j:ℕ) by simp;omega),aY (show ¬(r.succ:ℕ)=(j:ℕ) by simp;omega)]
     exact Jy z.1 (cA (by simp))
private lemma iP{k:ℕ} (i:Fin (k+2)) (j:Fin (k+3)) (G:(j:ℕ)<(i:ℕ)) (z:V9 (k+1)):cd i (simplexFace j z)=simplexFace ⟨(j:ℕ),by have:=i.2;omega⟩ (cd ⟨(i:ℕ)-1,by have:=i.2;omega⟩ z):=by
 let j':Fin (k+2):=⟨(j:ℕ),by have:=i.2;omega⟩
 let i':Fin (k+1):=⟨(i:ℕ)-1,by have:=i.2;omega⟩
 apply cX;intro r;have B:(r:ℕ)<k+2:=r.2;have l:(i:ℕ)<k+2:=i.2
 rw[dC i (simplexFace j z) r,a4 j' (cd i' z) r]
 by_cases h1:(r:ℕ)<(j:ℕ)
 · rw[bP (show (r:ℕ)<(i:ℕ) by omega),cs (show (r:ℕ)<(j':ℕ) from h1),a4 j z r.castSucc,cs (show (r.castSucc:ℕ)<(j:ℕ) from h1),dC i' z ⟨r,by omega⟩,bP (show (r:ℕ)<(i':ℕ) by change (r:ℕ)<(i:ℕ)-1;omega)]
   rfl
 · rw[bW (show ¬(r:ℕ)<(j':ℕ) from h1)]
   by_cases h2:(r:ℕ)=(j:ℕ)
   · rw[bP (show (r:ℕ)<(i:ℕ) by omega),bP (show (r:ℕ)=(j':ℕ) from h2),a4 j z r.castSucc,bW (show ¬(r.castSucc:ℕ)<(j:ℕ) from h1),bP (show (r.castSucc:ℕ)=(j:ℕ) from h2)]
   · rw[aY (show ¬(r:ℕ)=(j':ℕ) from h2),dC i' z ⟨(r:ℕ)-1,by omega⟩]
     by_cases h3:(r:ℕ)<(i:ℕ)
     · rw[bP h3,bP (show (r:ℕ)-1<(i':ℕ) by change (r:ℕ)-1<(i:ℕ)-1;omega),a4 j z r.castSucc,bW (show ¬(r.castSucc:ℕ)<(j:ℕ) from h1),aY (show ¬(r.castSucc:ℕ)=(j:ℕ) from h2)]
       rfl
     · rw[aY h3,aY (show ¬(r:ℕ)-1<(i':ℕ) by change ¬(r:ℕ)-1<(i:ℕ)-1;omega)]
       by_cases h4:(r:ℕ)=(i:ℕ)
       · rw[bP h4,bP (show (r:ℕ)-1=(i':ℕ) by change (r:ℕ)-1=(i:ℕ)-1;omega),a4 j z i.castSucc,a4 j z i.succ,bW (show ¬(i.castSucc:ℕ)<(j:ℕ) by change ¬(i:ℕ)<(j:ℕ);omega),aY (show ¬(i.castSucc:ℕ)=(j:ℕ) by change ¬(i:ℕ)=(j:ℕ);omega),bW (show ¬(i.succ:ℕ)<(j:ℕ) by change ¬(i:ℕ)+1<(j:ℕ);omega),aY (show ¬(i.succ:ℕ)=(j:ℕ) by change ¬(i:ℕ)+1=(j:ℕ);omega)]
         exact congrArg₂ (·+ ·) (Jy z.1 (cA (by change (i:ℕ)-1=(i':ℕ);rfl)))
          (Jy z.1 (cA (by change (i:ℕ)+1-1=(i':ℕ)+1;dsimp[i'];omega)))
       · rw[aY h4,aY (show ¬(r:ℕ)-1=(i':ℕ) by change ¬(r:ℕ)-1=(i:ℕ)-1;omega),a4 j z r.succ,bW (show ¬(r.succ:ℕ)<(j:ℕ) by change ¬(r:ℕ)+1<(j:ℕ);omega),aY (show ¬(r.succ:ℕ)=(j:ℕ) by change ¬(r:ℕ)+1=(j:ℕ);omega)]
         exact Jy z.1 (cA (by simp;omega))
private lemma iQ{k:ℕ} (i:Fin (k+2)) (j:Fin (k+3)) (G:(i:ℕ)+1<(j:ℕ)) (z:V9 (k+1)):cd i (simplexFace j z)=simplexFace ⟨(j:ℕ)-1,by have:=j.2;omega⟩ (cd ⟨(i:ℕ),by have:=j.2;omega⟩ z):=by
 let j':Fin (k+2):=⟨(j:ℕ)-1,by have:=j.2;omega⟩
 let i':Fin (k+1):=⟨(i:ℕ),by have:=j.2;omega⟩
 apply cX;intro r;have B:(r:ℕ)<k+2:=r.2;have l:(j:ℕ)<k+3:=j.2
 rw[dC i (simplexFace j z) r,a4 j' (cd i' z) r]
 by_cases h1:(r:ℕ)<(i:ℕ)
 · rw[bP h1,cs (show (r:ℕ)<(j':ℕ) by change (r:ℕ)<(j:ℕ)-1;omega),dC i' z ⟨r,by omega⟩,bP (show (r:ℕ)<(i':ℕ) from h1),a4 j z r.castSucc,cs (show (r.castSucc:ℕ)<(j:ℕ) by change (r:ℕ)<(j:ℕ);omega)]
   rfl
 · rw[aY h1]
   by_cases h2:(r:ℕ)=(i:ℕ)
   · rw[bP h2,cs (show (r:ℕ)<(j':ℕ) by change (r:ℕ)<(j:ℕ)-1;omega),dC i' z ⟨r,by omega⟩,aY (show ¬(r:ℕ)<(i':ℕ) from h1),bP (show (r:ℕ)=(i':ℕ) from h2),a4 j z i.castSucc,a4 j z i.succ,cs (show (i.castSucc:ℕ)<(j:ℕ) by change (i:ℕ)<(j:ℕ);omega),cs (show (i.succ:ℕ)<(j:ℕ) by change (i:ℕ)+1<(j:ℕ);omega)]
     rfl
   · rw[aY h2]
     by_cases h3:(r:ℕ)<(j:ℕ)-1
     · rw[cs (show (r:ℕ)<(j':ℕ) from h3),dC i' z ⟨r,by omega⟩,aY (show ¬(r:ℕ)<(i':ℕ) from h1),aY (show ¬(r:ℕ)=(i':ℕ) from h2),a4 j z r.succ,cs (show (r.succ:ℕ)<(j:ℕ) by change (r:ℕ)+1<(j:ℕ);omega)]
       rfl
     · rw[bW (show ¬(r:ℕ)<(j':ℕ) from h3)]
       by_cases h4:(r:ℕ)=(j:ℕ)-1
       · rw[bP (show (r:ℕ)=(j':ℕ) from h4),a4 j z r.succ,bW (show ¬(r.succ:ℕ)<(j:ℕ) by change ¬(r:ℕ)+1<(j:ℕ);omega),bP (show (r.succ:ℕ)=(j:ℕ) by change (r:ℕ)+1=(j:ℕ);omega)]
       · rw[aY (show ¬(r:ℕ)=(j':ℕ) from h4),dC i' z ⟨(r:ℕ)-1,by omega⟩,aY (show ¬(r:ℕ)-1<(i':ℕ) by change ¬(r:ℕ)-1<(i:ℕ);omega),aY (show ¬(r:ℕ)-1=(i':ℕ) by change ¬(r:ℕ)-1=(i:ℕ);omega),a4 j z r.succ,bW (show ¬(r.succ:ℕ)<(j:ℕ) by change ¬(r:ℕ)+1<(j:ℕ);omega),aY (show ¬(r.succ:ℕ)=(j:ℕ) by change ¬(r:ℕ)+1=(j:ℕ);omega)]
         exact Jy z.1 (cA (by simp;omega))
private def ew {Y Z:Type*} [L0 Y][L0 Z] (H:R_→Y→Z) (hH:Continuous (uncurry H)) (k:ℕ):V7 Y k →ₗ[ℚ] V7 Z (k+1):=linearCombination ℚ fun σ:C(V9 k,Y)=> ∑i:Fin (k+1),((-1:ℚ)^(i:ℕ))•single (cE H hH i σ) 1
private lemma gB{Y Z:Type*}[L0 Y][L0 Z](H:R_→Y→Z) (hH:Continuous (uncurry H)) (k:ℕ) (σ:C(V9 k,Y)):(∑p∈(univ:Finset (Fin (k+1)×Fin (k+2))).filter (fun p=>(p.2:ℕ)=(p.1:ℕ)∨(p.2:ℕ)=(p.1:ℕ)+1),((-1:ℚ)^((p.1:ℕ)+(p.2:ℕ)))•single ((cE H hH p.1 σ).comp (simplexFace p.2)) 1)=single ((⟨H 1,hH.comp (continuous_const.prodMk ey)⟩:C(Y,Z)).comp σ) (1:ℚ)-single ((⟨H 0,hH.comp (continuous_const.prodMk ey)⟩:C(Y,Z)).comp σ) (1:ℚ):=by
 let a:Fin (k+1)→V7 Z k:=fun i=>single ((cE H hH i σ).comp (simplexFace i.castSucc)) 1;let b:Fin (k+1)→V7 Z k:=fun i=>single ((cE H hH i σ).comp (simplexFace i.succ)) 1;let A:Finset (Fin (k+1)×Fin (k+2)):=univ.filter fun p=>(p.2:ℕ)=(p.1:ℕ);let B:Finset (Fin (k+1)×Fin (k+2)):=univ.filter fun p=>(p.2:ℕ)=(p.1:ℕ)+1;have G:(univ.filter fun p:Fin (k+1)×Fin (k+2)=>(p.2:ℕ)=(p.1:ℕ)∨(p.2:ℕ)=(p.1:ℕ)+1)=A∪B:=by ext p;simp[A,B]
 have O:Disjoint A B:=by rw[Finset.disjoint_left];intro p h1 h2;simp[A,B] at h1 h2;omega
 rw[G,Finset.sum_union O]
 have af:(∑p∈A,((-1:ℚ)^((p.1:ℕ)+(p.2:ℕ)))•single ((cE H hH p.1 σ).comp (simplexFace p.2)) 1)= ∑i:Fin (k+1),a i:=by
  symm
  refine Finset.sum_bij (fun i _=>(i,i.castSucc)) (fun i _=>by simp[A]) (fun aK _ a0 _ h=>Jy Prod.fst h) (fun p hp=>⟨p.1,a1 _,h8 rfl (cA (by have:=(am.1 hp).2;simpa using this.symm))⟩)
   (fun i _=>?_)
  have bn:Even ((i:ℕ)+(i.castSucc:ℕ)):=⟨(i:ℕ),rfl⟩
  rw[bn.neg_one_pow,jd]
 have ag:(∑p∈B,((-1:ℚ)^((p.1:ℕ)+(p.2:ℕ)))•single ((cE H hH p.1 σ).comp (simplexFace p.2)) 1)= - ∑i:Fin (k+1),b i:=by
  rw[←Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun i _=>(i,i.succ)) (fun i _=>by simp[B]) (fun aK _ a0 _ h=>Jy Prod.fst h) (fun p hp=>⟨p.1,a1 _,h8 rfl (cA (by have:=(am.1 hp).2;simpa using this.symm))⟩)
   (fun i _=>?_)
  have ap:Odd ((i:ℕ)+(i.succ:ℕ)):=⟨(i:ℕ),by simp[Fin.val_succ];ring⟩
  rw[ap.neg_one_pow,neg_one_smul]
 rw[af,ag,←df]
 have l: ∀i:Fin k,b i.castSucc=a i.succ:=by
  intro i;refine Jy (fun f=>single f 1) ?_
  ext z
  change H (dU i.castSucc (simplexFace i.castSucc.succ z)) (σ (cd i.castSucc (simplexFace i.castSucc.succ z)))=H (dU i.succ (simplexFace i.succ.castSucc z)) (σ (cd i.succ (simplexFace i.succ.castSucc z)))
  rw[eS _ _ (Or.inr rfl),eS _ _ (Or.inl rfl),fa,fa]
  have h1: ¬(i.castSucc.succ:ℕ)≤(i.castSucc:ℕ):=by simp
  have h2:(i.succ.castSucc:ℕ)≤(i.succ:ℕ):=le_rfl
  rw[aY h1,bP h2]
  have M:(univ.filter fun s:Fin (k+1)=>(i.castSucc:ℕ)<(s:ℕ))=univ.filter fun s:Fin (k+1)=>(i.succ:ℕ)≤(s:ℕ):=by ext s;simp only[am,a1,gi,Fin.val_castSucc,Fin.val_succ];omega
  rw[M]
 have ab:(∑i:Fin (k+1),a i)-(∑i:Fin (k+1),b i)=a 0-b (last k):=by
  rw[Fin.sum_univ_succ a,eH b]
  have: ∑i:Fin k,a i.succ= ∑i:Fin k,b i.castSucc:=aJ rfl fun i _=>(l i).symm
  rw[this];abel
 rw[ab]
 have bK:(cE H hH 0 σ).comp (simplexFace 0)=(⟨H 1,hH.comp (continuous_const.prodMk ey)⟩:C(Y,Z)).comp σ:=by
  ext z
  change H (dU 0 (simplexFace 0 z)) (σ (cd 0 (simplexFace 0 z)))=H 1 (σ z)
  rw[eS _ _ (Or.inl rfl),fa,bP (show ((0:Fin (k+2)):ℕ)≤((0:Fin (k+1)):ℕ) from le_rfl)]
  have I:(∑s∈univ.filter (fun s:Fin (k+1)=>((0:Fin (k+1)):ℕ)≤(s:ℕ)),z.1 s)=1:=by
   have hf:(univ.filter fun s:Fin (k+1)=>((0:Fin (k+1)):ℕ)≤(s:ℕ))=univ:=by ext s;simp
   rw[hf];exact z.2.2
  rw[I]
 have bp:(cE H hH (last k) σ).comp (simplexFace (last k).succ)=(⟨H 0,hH.comp (continuous_const.prodMk ey)⟩:C(Y,Z)).comp σ:=by
  ext z
  change H (dU (last k) (simplexFace (last k).succ z)) (σ (cd (last k) (simplexFace (last k).succ z)))=H 0 (σ z)
  rw[eS _ _ (Or.inr rfl),fa]
  have br: ¬((last k).succ:ℕ)≤(last k:ℕ):=by simp[last]
  rw[aY br]
  have:(univ.filter fun s:Fin (k+1)=>(last k:ℕ)<(s:ℕ))=∅:=by ext s;have:=s.2;simp[last];omega
  rw[this,Finset.sum_empty]
 change single ((cE H hH 0 σ).comp (simplexFace 0)) 1-single ((cE H hH (last k) σ).comp (simplexFace (last k).succ)) 1=_
 rw[bK,bp]
private lemma i4{Y Z:Type*}[L0 Y][L0 Z](H:R_→Y→Z) (hH:Continuous (uncurry H)) (c:V7 Y 0) :
 let B:C(Y,Z):=⟨H 0,hH.comp (continuous_const.prodMk ey)⟩;let l:C(Y,Z):=⟨H 1,hH.comp (continuous_const.prodMk ey)⟩
 singularBoundary Z 0 (ew H hH 0 c)=bA l 0 c-bA B 0 c:=by
 intro B l;refine Finsupp.induction_linear c (by simp) (fun a b ha hb=>by
  simp only[aC,ha,hb];abel) ?_
 intro σ q
 rw[show single σ q=q•single σ (1:ℚ) by simp]
 simp only[aO,←smul_sub]
 refine Jy (q• ·) ?_
 have hP:ew H hH 0 (single σ 1)= ∑i:Fin 1,((-1:ℚ)^(i:ℕ))•single (cE H hH i σ) 1:=by simp[ew]
 rw[hP,eF,bX,bX]
 simp_rw[aO,bl,Finset.smul_sum,gz,←pow_add]
 rw[←Fintype.sum_prod_type']
 have G:(univ:Finset (Fin 1×Fin 2))=univ.filter fun p=>(p.2:ℕ)=(p.1:ℕ)∨(p.2:ℕ)=(p.1:ℕ)+1:=by ext ⟨i,j⟩;fin_cases i;fin_cases j<;>simp
 rw[G]
 exact gB H hH 0 σ
private lemma i5{Y Z:Type*}[L0 Y][L0 Z](H:R_→Y→Z) (hH:Continuous (uncurry H)) (n:ℕ) (c:V7 Y (n+1)) :
 let G:C(Y,Z):=⟨H 0,hH.comp (continuous_const.prodMk ey)⟩;let I:C(Y,Z):=⟨H 1,hH.comp (continuous_const.prodMk ey)⟩
 singularBoundary Z (n+1) (ew H hH (n+1) c)+ew H hH n (singularBoundary Y n c)=bA I (n+1) c-bA G (n+1) c:=by
 intro G I;refine Finsupp.induction_linear c (by simp) (fun a b ha hb=>by
  calc singularBoundary Z (n+1) (ew H hH (n+1) (a+b))+ew H hH n (singularBoundary Y n (a+b))
      = (singularBoundary Z (n+1) (ew H hH (n+1) a)+ew H hH n (singularBoundary Y n a))+(singularBoundary Z (n+1) (ew H hH (n+1) b)+ew H hH n (singularBoundary Y n b)):=by simp only[aC];abel
    _ = bA I (n+1) (a+b)-bA G (n+1) (a+b):=by
        rw[ha,hb,aC,aC];abel) ?_
 intro σ q
 rw[show single σ q=q•single σ (1:ℚ) by simp]
 simp only[aO,←smul_add,←smul_sub]
 refine Jy (q• ·) ?_
 have hP:ew H hH (n+1) (single σ 1)= ∑i:Fin (n+2),((-1:ℚ)^(i:ℕ))•single (cE H hH i σ) 1:=by simp[ew]
 rw[hP,eF,bX,bX]
 simp_rw[aO,bl,Finset.smul_sum,gz,←pow_add]
 rw[←Fintype.sum_prod_type']
 let l:Fin (n+2)×Fin (n+3)→V7 Z (n+1):=fun p=>((-1:ℚ)^((p.1:ℕ)+(p.2:ℕ)))•single ((cE H hH p.1 σ).comp (simplexFace p.2)) 1;let D:Finset (Fin (n+2)×Fin (n+3)):=univ.filter fun p=>(p.2:ℕ)=(p.1:ℕ)∨(p.2:ℕ)=(p.1:ℕ)+1;let O:Finset (Fin (n+2)×Fin (n+3)):=univ.filter fun p=>(p.2:ℕ)<(p.1:ℕ)∨(p.1:ℕ)+1<(p.2:ℕ);have ap:(univ:Finset (Fin (n+2)×Fin (n+3)))=D∪O:=by
  ext ⟨a,b⟩
  simp only[D,O,a1,Finset.mem_union,am,gi,true_iff]
  omega
 have aK:Disjoint D O:=by
  rw[Finset.disjoint_left];rintro⟨a,b⟩ h1 h2;have br:=(am.1 h1).2;have bK:=(am.1 h2).2;dsimp only at br bK;omega
 change (∑p:Fin (n+2)×Fin (n+3),l p)+_ = _
 rw[ap,Finset.sum_union aK,gB H hH (n+1) σ]
 suffices hoff:(∑p∈O,l p)+ew H hH n (∑r:Fin (n+2),((-1:ℚ)^(r:ℕ))•single (σ.comp (simplexFace r)) 1)=0 by
  rw[add_assoc,hoff,b4]
 rw[eF]
 have bp: ∀r:Fin (n+2),ew H hH n (((-1:ℚ)^(r:ℕ))•single (σ.comp (simplexFace r)) 1)= ∑s:Fin (n+1),((-1:ℚ)^((r:ℕ)+(s:ℕ)))•single (cE H hH s (σ.comp (simplexFace r))) 1:=by
  intro r
  rw[aO]
  have:ew H hH n (single (σ.comp (simplexFace r)) 1)= ∑s:Fin (n+1),((-1:ℚ)^(s:ℕ))•single (cE H hH s (σ.comp (simplexFace r))) 1:=by simp[ew]
  rw[this,Finset.smul_sum]
  refine aJ rfl fun s _=>?_
  rw[gz,←pow_add]
 simp_rw[bp]
 rw[←Fintype.sum_prod_type']
 suffices hbij:(∑p∈O,l p)= - ∑q:Fin (n+2)×Fin (n+1),((-1:ℚ)^((q.1:ℕ)+(q.2:ℕ)))•single (cE H hH q.2 (σ.comp (simplexFace q.1))) 1 by
  rw[hbij,neg_add_cancel]
 rw[←Finset.sum_neg_distrib]
 symm
 refine Finset.sum_bij (fun q _=>if (q.1:ℕ)≤(q.2:ℕ) then (q.2.succ,q.1.castSucc) else (q.2.castSucc,q.1.succ)) ?_ ?_ ?_ ?_
 · intro q _;by_cases h:(q.1:ℕ)≤(q.2:ℕ) <;>
    simp only[O,h,↓reduceIte,am,a1,gi,Fin.val_succ,Fin.val_castSucc]<;>omega
 · intro M _ ab _ heq;by_cases h1:(M.1:ℕ)≤(M.2:ℕ)<;>by_cases h2:(ab.1:ℕ)≤(ab.2:ℕ) <;>
    simp only[h1,h2,↓reduceIte,Prod.mk.injEq] at heq
   · exact h8 (Fin.castSucc_inj.1 heq.2) (Fin.succ_inj.1 heq.1)
   · have a:=Jy Fin.val heq.1;have b:=Jy Fin.val heq.2;simp at a b;omega
   · have a:=Jy Fin.val heq.1;have b:=Jy Fin.val heq.2;simp at a b;omega
   · exact h8 (Fin.succ_inj.1 heq.2) (Fin.castSucc_inj.1 heq.1)
 · intro p hp;rcases (am.1 hp).2 with ag|bn
   · refine⟨(⟨(p.2:ℕ),by omega⟩,⟨(p.1:ℕ)-1,by omega⟩),a1 _,?_⟩
     have af:(p.2:ℕ)≤(p.1:ℕ)-1:=by omega
     simp only[af,↓reduceIte]
     exact h8 (cA (by simp;omega)) (cA rfl)
   · refine⟨(⟨(p.2:ℕ)-1,by omega⟩,⟨(p.1:ℕ),by omega⟩),a1 _,?_⟩
     have af: ¬(p.2:ℕ)-1≤(p.1:ℕ):=by omega
     simp only[af,↓reduceIte]
     exact h8 (cA rfl) (cA (by simp;omega))
 · intro q _;by_cases h:(q.1:ℕ)≤(q.2:ℕ)
   · simp only[h,↓reduceIte,l]
     have B:(-1:ℚ)^((q.2.succ:ℕ)+(q.1.castSucc:ℕ))= -((-1:ℚ)^((q.1:ℕ)+(q.2:ℕ))):=by
      have:(q.2.succ:ℕ)+(q.1.castSucc:ℕ)=((q.1:ℕ)+(q.2:ℕ))+1:=by simp;omega
      rw[this,gj];ring
     rw[B,neg_smul];apply neg_inj.2
     refine Jy (((-1:ℚ)^((q.1:ℕ)+(q.2:ℕ)))• ·) (Jy (fun f:C(V9 (n+1),Z)=>single f (1:ℚ)) ?_)
     ext z
     change H (dU q.2 z) (σ (simplexFace q.1 (cd q.2 z)))=H (dU q.2.succ (simplexFace q.1.castSucc z)) (σ (cd q.2.succ (simplexFace q.1.castSucc z)));have ag:(q.1.castSucc:ℕ)<(q.2.succ:ℕ):=by simp;omega
     rw[iP q.2.succ q.1.castSucc ag z]
     have a0:dU q.2.succ (simplexFace q.1.castSucc z)=dU q.2 z:=by
      rw[fa,bP ag.le]
      unfold dU;refine aJ ?_ (fun _ _=>rfl)
      ext s;simp only[am,a1,gi,Fin.val_succ];omega
     rw[a0];rfl
   · simp only[h,↓reduceIte,l]
     have B:(-1:ℚ)^((q.2.castSucc:ℕ)+(q.1.succ:ℕ))= -((-1:ℚ)^((q.1:ℕ)+(q.2:ℕ))):=by
      have:(q.2.castSucc:ℕ)+(q.1.succ:ℕ)=((q.1:ℕ)+(q.2:ℕ))+1:=by simp;omega
      rw[this,gj];ring
     rw[B,neg_smul];apply neg_inj.2
     refine Jy (((-1:ℚ)^((q.1:ℕ)+(q.2:ℕ)))• ·) (Jy (fun f:C(V9 (n+1),Z)=>single f (1:ℚ)) ?_)
     ext z
     change H (dU q.2 z) (σ (simplexFace q.1 (cd q.2 z)))=H (dU q.2.castSucc (simplexFace q.1.succ z)) (σ (cd q.2.castSucc (simplexFace q.1.succ z)));have bn:(q.2.castSucc:ℕ)+1<(q.1.succ:ℕ):=by simp;omega
     rw[iQ q.2.castSucc q.1.succ bn z]
     have a0:dU q.2.castSucc (simplexFace q.1.succ z)=dU q.2 z:=by
      rw[fa,aY (by simp;omega)]
      rfl
     rw[a0];rfl
private def fe {Y Z:Type*} [L0 Y][L0 Z] (f:C(Y,Z)): ∀k:ℕ,SingularHomology Y k →ₗ[ℚ] SingularHomology Z k
|0=>Submodule.mapQ _ _ (bA f 0) (by
  rintro _ ⟨c,rfl⟩;exact⟨bA f 1 c,a2 f 0 c⟩)
|n+1=>Submodule.mapQ _ _
  ((bA f (n+1)).restrict (p:=ker (singularBoundary Y n)) (q:=ker (singularBoundary Z n)) fun c hc=>by
   rw[cB,a2,cB.1 hc,bm])
  (by rintro⟨c,hc⟩ ⟨d,rfl⟩;exact⟨bA f (n+2) d,a2 f (n+1) d⟩)
private lemma fA{Y Z:Type*}[L0 Y][L0 Z] (B l:C(Y,Z)) (H:R_→Y→Z) (hH:Continuous (uncurry H)) (h0: ∀y,H 0 y=B y) (h1: ∀y,H 1 y=l y) (k:ℕ):fe B k=fe l k:=by
 have G:(⟨H 0,hH.comp (continuous_const.prodMk ey)⟩:C(Y,Z))=B:=by ext y;exact h0 y
 have I:(⟨H 1,hH.comp (continuous_const.prodMk ey)⟩:C(Y,Z))=l:=by ext y;exact h1 y
 cases k with
|zero =>
  ext z
  obtain ⟨c,rfl⟩:=cf _ z;symm
  refine(iY _).2 ⟨ew H hH 0 c,?_⟩
  have h:=i4 H hH c;dsimp only at h
  rwa[G,I] at h
|succ n =>
  apply fX
  intro z;obtain ⟨⟨c,hc⟩,rfl⟩:=cf _ z;symm
  refine(iY _).2 ⟨ew H hH (n+1) c,?_⟩
  have h:=i5 H hH n c;dsimp only at h
  rw[cB.1 hc,bm,b4,G,I] at h
  exact h
private lemma il{A B C:Type*}[L0 A][L0 B][L0 C] (u:C(A,B)) (v:C(B,C)) (k:ℕ) (x:SingularHomology A k):fe v k (fe u k x)=fe (v.comp u) k x:=by
 cases k with
|zero =>
  obtain ⟨c,rfl⟩:=cf _ x;exact Jy Submodule.Quotient.mk (fY v u 0 c)
|succ n =>
  obtain ⟨⟨c,_⟩,rfl⟩:=cf _ x;exact Jy Submodule.Quotient.mk (eE (fY v u (n+1) c))
private lemma iR{A:Type*}[L0 A](k:ℕ)(x:SingularHomology A k):fe (ContinuousMap.id A) k x=x:=by
 cases k with
|zero =>
  obtain ⟨c,rfl⟩:=cf _ x;exact Jy Submodule.Quotient.mk (jx 0 c)
|succ n =>
  obtain ⟨⟨c,_⟩,rfl⟩:=cf _ x;exact Jy Submodule.Quotient.mk (eE (jx (n+1) c))
private lemma fB{Y Z:Type*}[L0 Y][L0 Z] (f:C(Y,Z)) (g:C(Z,Y)) (H₁:R_→Y→Y) (l:Continuous (uncurry H₁)) (M: ∀y,H₁ 0 y=g (f y)) (I: ∀y,H₁ 1 y=y) (H₂:R_→Z→Z) (G:Continuous (uncurry H₂)) (B: ∀z,H₂ 0 z=f (g z)) (H: ∀z,H₂ 1 z=z):eulerChar Y=eulerChar Z:=by
 unfold eulerChar;refine tsum_congr fun k=>?_
 have O:=fA (g.comp f) (ContinuousMap.id Y) H₁ l M I k;have ab:=fA (f.comp g) (ContinuousMap.id Z) H₂ G B H k;let e:SingularHomology Y k ≃ₗ[ℚ] SingularHomology Z k:=LinearEquiv.ofLinearMap (fe f k) (fe g k)
  (fX fun z=>(il g f k z).trans ((Jy (· z) ab).trans (iR k z)))
  (fX fun y=>(il f g k y).trans ((Jy (· y) O).trans (iR k y)))
 rw[e.finrank_eq]
private lemma ej{Y Z:Type*}[L0 Y][L0 Z](e:Y ≃ₜ Z):eulerChar Y=eulerChar Z:=fB ⟨e,e.continuous⟩ ⟨e.symm,e.symm.continuous⟩ (fun _ y=>y) dd (fun y=>(e.symm_apply_apply y).symm) (fun _=>rfl) (fun _ z=>z) dd (fun z=>(e.apply_symm_apply z).symm) (fun _=>rfl)
private lemma iS(u:Circle):exp (Complex.arg (u:C_))=u:=by
 apply eE
 rw[Circle.coe_exp]
 simpa[Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (u:C_)
private lemma fi(u:Circle):(u:C_).re^2+(u:C_).im^2=1:=by
 have h: ‖(u:C_)‖^2=1:=by rw[Circle.norm_coe,one_pow]
 rw[Complex.sq_norm,e5] at h
 linarith
private lemma eT(a b:R_):exp a=exp b↔ ∃m:ℤ,a=b+m*(2*Real.pi):=by
 rw[←Circle.coe_inj,Circle.coe_exp,Circle.coe_exp,Complex.exp_eq_exp_iff_exists_int]
 constructor
 · rintro⟨m,hm⟩;refine⟨m,?_⟩
   have:=Jy Complex.im hm
   simpa[mul_assoc,mul_comm,mul_left_comm] using this
 · rintro⟨m,rfl⟩;refine⟨m,?_⟩
   push_cast;ring
private lemma e7{k:ℕ} (σ:C(V9 k,Circle)): ∃τ:C(V9 k,R_),(∀x,exp (τ x)=σ x)∧τ (ao 0)∈Set.Ico 0 (2*Real.pi):=by
 let l:V9 k:=ao 0;let B:V9 k→R_→V9 k:=fun x t=>let s:=max 0 (min 1 t)
  ⟨(1-s)•l.1+s•x.1,gA k l.2 x.2 (sub_nonneg.2 (j1 (zero_le_one' R_) (az 1 t))) (dO 0 _) (by ring)⟩
 have I:Continuous (uncurry B):=by
  refine Continuous.subtype_mk ?_ _
  have hs:Continuous (fun p:V9 k×R_=>max (0:R_) (min 1 p.2)):=continuous_const.max (continuous_const.min dd);exact((continuous_const.sub hs).smul aq).add (hs.smul ((bk:Continuous fun x:V9 k=>x.1).comp iG))
 let F:V9 k×Icc (0:R_) 1→Circle:=fun p=>σ (B p.1 p.2.1);have ch:UniformContinuous F:=CompactSpace.uniformContinuous_of_continuous
  (σ.continuous.comp (I.comp (continuous_fst.prodMk (continuous_subtype_val.comp dd))))
 rcases Metric.uniformContinuous_iff.1 ch 1 jN with⟨δ,da,cV⟩;obtain ⟨N,hN⟩:=h7 (1/δ);have M:0<N:=by
  have:0<1/δ:=one_div_pos.2 da;have aK:(0:R_)<(N:R_):=this.trans hN;exact_mod_cast aK
 have cQ:(1:R_)/(N:R_)<δ:=by
  have aK:(0:R_)<(N:R_):=by exact_mod_cast M
  rw[gy aK]
  have:=(gy da).1 hN
  linarith
 have ab: ∀(x:V9 k) (m:ℕ),m<N→ ‖(σ (B x (((m+1:ℕ):R_)/N)):C_)-(σ (B x ((m:R_)/N)):C_)‖<1:=by
  intro x m hm;have eq:((m:R_)/N)∈I1:=⟨by positivity,(div_le_one (by exact_mod_cast M)).2 (by exact_mod_cast hm.le)⟩
  have d1:(((m+1:ℕ):R_)/N)∈I1:=⟨by positivity,(div_le_one (by exact_mod_cast M)).2 (by exact_mod_cast hm)⟩
  have hd:dist (x,(⟨((m+1:ℕ):R_)/N,d1⟩:I1))
   (x,⟨(m:R_)/N,eq⟩)<δ:=by
   rw[Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
   change |(((m+1:ℕ):R_)/N)-((m:R_)/N)|<δ;have d3:(((m+1:ℕ):R_)/N)-((m:R_)/N)=1/(N:R_):=by push_cast;ring
   rw[d3,bG (by positivity)]
   exact cQ
  let bK:V9 k×I1:=(x,⟨((m+1:ℕ):R_)/N,d1⟩);let br:V9 k×I1:=(x,⟨(m:R_)/N,eq⟩);have h':dist (F bK) (F br)<1:=cV hd;exact(bj (F bK:C_) (F br:C_))▸h'
 let H:R_:=if 0≤Complex.arg (σ l:C_) then Complex.arg (σ l:C_)
  else Complex.arg (σ l:C_)+2*Real.pi
 have bp:H∈Set.Ico 0 (2*Real.pi):=by
  have hb:=Complex.neg_pi_lt_arg (σ l:C_);have he:=Complex.arg_le_pi (σ l:C_);have ha:=Real.pi_pos;dsimp only[H];split_ifs with h
  · exact⟨h,by linarith⟩
  · exact⟨by linarith,by linarith⟩
 have O:exp H=σ l:=by
  have ap:exp (Complex.arg (σ l:C_))=σ l:=iS (σ l);dsimp only[H];split_ifs with h
  · exact ap
  · have:exp (Complex.arg (σ l:C_)+2*Real.pi)=exp (Complex.arg (σ l:C_)):=(eT _ _).2 ⟨1,by ring⟩
    exact this.trans ap
 have ag: ∀g:V9 k→Circle,Continuous g→(∀x,(g x:C_)≠ -1)→Continuous (fun x=>Complex.arg (g x:C_)):=by
  intro g hg gn
  rw[continuous_iff_continuousAt]
  intro x;refine(Complex.continuousAt_arg ?_).comp ((bk:Continuous fun u:Circle=>(u:C_)).comp hg).continuousAt
  rw[Complex.mem_slitPlane_iff]
  by_contra bn
  rw[jI] at bn
  have hc:(g x:C_).re≤0:=not_lt.1 bn.1;have ev:(g x:C_).im=0:=au.1 bn.2;have cP:(g x:C_).re^2+(g x:C_).im^2=1:=fi (g x)
  rw[ev] at cP
  have c0:(g x:C_).re= -1:=by nlinarith
  apply gn x
  apply jf<;>simp[c0,ev]
 let G:V9 k→R_:=fun x=>H+ ∑m∈range N,Complex.arg ((σ (B x (((m+1:ℕ):R_)/N))*(σ (B x ((m:R_)/N)))⁻¹:Circle):C_);have cw:Continuous G:=by
  refine continuous_const.add (fP _ fun m hm=>?_)
  have e3:m<N:=jO.1 hm;let g:V9 k→Circle:=fun x=>σ (B x (((m+1:ℕ):R_)/N))*(σ (B x ((m:R_)/N)))⁻¹;have hg:Continuous g:=(σ.continuous.comp (I.comp (continuous_id.prodMk aq))).mul
   (σ.continuous.comp (I.comp (continuous_id.prodMk aq))).inv
  refine ag g hg fun x d2=>?_
  have eR:=ab x m e3;let a:C_:=(σ (B x (((m+1:ℕ):R_)/N)):C_);let b:C_:=(σ (B x ((m:R_)/N)):C_);have db:(g x:C_)*b=a:=by
   change a*b⁻¹*b=a;exact inv_mul_cancel_right₀ (Circle.coe_ne_zero _) a
  rw[d2,neg_one_mul] at db
  have h2: ‖a-b‖=2:=by
   rw[←db,show -b-b=(-2:C_)*b by ring,ff,Circle.norm_coe]
   norm_num
  change ‖a-b‖<1 at eR;linarith
 have af: ∀x (K:ℕ),K≤N→exp (H+ ∑m∈range K,Complex.arg ((σ (B x (((m+1:ℕ):R_)/N))*(σ (B x ((m:R_)/N)))⁻¹:Circle):C_))=σ (B x ((K:R_)/N)):=by
  intro x K;induction K with
 |zero =>
   intro _;have e1:B x 0=l:=by apply cX;intro i;simp[B]
   simpa[e1] using O
 |succ K ih =>
   intro fv
   rw[Finset.sum_range_succ,←add_assoc,Circle.exp_add,ih (Nat.le_of_succ_le fv)]
   let u:Circle:=σ (B x (((K+1:ℕ):R_)/N))*(σ (B x ((K:R_)/N)))⁻¹;have hu:exp (Complex.arg (u:C_))=u:=iS u;change σ (B x ((K:R_)/N))*exp (Complex.arg (u:C_))=_
   rw[hu]
   change σ (B x ((K:R_)/N))*(σ (B x (((K+1:ℕ):R_)/N))*(σ (B x ((K:R_)/N)))⁻¹)=_
   rw[cj (σ (B x (((K+1:ℕ):R_)/N))),←bF,mul_inv_cancel,gJ]
 refine⟨⟨G,cw⟩,fun x=>?_,?_⟩
 · have h:=af x N le_rfl;have aK:(N:R_)≠0:=by exact_mod_cast M.ne'
   have e2:B x 1=x:=by apply cX;intro i;simp[B]
   rw[div_self aK,e2] at h
   exact h
 · have a0: ∀t:R_,B l t=l:=by
    intro t;apply cX;intro i;simp[B];ring
   change G l∈Set.Ico 0 (2*Real.pi);have:G l=H:=by simp[G,a0,Complex.arg_one]
   rwa[this]
private lemma iz{k:ℕ} (B G:C(V9 k,R_)) (h: ∀x,exp (B x)=exp (G x)): ∃m:ℤ,∀x,B x=G x+m*(2*Real.pi):=by
 let d:C(V9 k,R_):=⟨fun x=>(B x-G x)/(2*Real.pi),(B.continuous.sub G.continuous).div_const _⟩;have H: ∀x,∃m:ℤ,d x=(m:R_):=by
  intro x;rcases (eT _ _).1 (h x) with⟨m,hm⟩;refine⟨m,?_⟩
  have O:(2*Real.pi)≠0:=by positivity
  change (B x-G x)/(2*Real.pi)=m
  rw[gr O];linarith
 rcases H (ao 0) with⟨l,M⟩;refine⟨l,fun x=>?_⟩
 have ag:IsOpen (d ⁻¹' {(l:R_)}):=by
  rw[isOpen_iff_mem_nhds]
  intro y hy;have ap: ∀ᶠ z in nhds y,|d z-(l:R_)|<1:=by
   have:ball (l:R_) 1∈nhds (d y):=by
    rw[gf,dw] at hy
    rw[hy];exact aj _ jN
   exact d.continuous.continuousAt.preimage_mem_nhds this
  refine ap.mono fun z hz=>?_
  rcases H z with⟨m,hm⟩;change d z=(l:R_)
  rw[hm] at hz ⊢
  have aK:|(m:ℤ)-l|<(1:ℤ):=by
   have:|((m-l:ℤ):R_)|<(1:R_):=by push_cast;exact hz
   exact_mod_cast this
  have a0:=abs_lt.1 aK;have:m=l:=by omega
  rw[this]
 have I:IsClosed (d ⁻¹' {(l:R_)}):=isClosed_singleton.preimage d.continuous;have ab:d ⁻¹' {(l:R_)}=Set.univ:=IsClopen.eq_univ ⟨I,ag⟩ ⟨ao 0,M⟩;have af:x∈d ⁻¹' {(l:R_)}:=by rw[ab];trivial
 have hx:(B x-G x)/(2*Real.pi)=(l:R_):=af;have O:(2*Real.pi)≠0:=by positivity
 rw[gr O] at hx
 linarith
private def bT (m:ℤ):C(R_,R_):=⟨fun t=>t+m*(2*Real.pi),continuous_id.add aq⟩
private def bd:C(R_,Circle):=⟨exp,exp.continuous⟩
private lemma gT(k:ℕ):Injective (bA (bT 1) k-(LinearMap.id:V7 R_ k →ₗ[ℚ] V7 R_ k)):=by
 rw[injective_iff_map_eq_zero]
 intro c hc;by_contra a0;have l:c.support.Nonempty:=Finsupp.support_nonempty_iff.2 a0;obtain ⟨σ,G,B⟩:=c.support.exists_max_image (fun τ:C(V9 k,R_)=>τ (ao 0)) l;let I:C(V9 k,R_):=(bT 1).comp σ;have H:((bA (bT 1) k-(LinearMap.id:V7 R_ k →ₗ[ℚ] V7 R_ k)) c) I=0:=by rw[hc];rfl
 have ap:I∉c.support:=by
  intro ag;have ab:=B I ag;have bn:=Real.pi_pos;change σ (ao 0)+(1:ℤ)*(2*Real.pi)≤σ (ao 0) at ab;simp at ab;linarith
 have aK:Injective fun τ:C(V9 k,R_)=>(bT 1).comp τ:=by
  intro M O h;ext x
  have:=Jy (fun f:C(V9 k,R_)=>f x) h
  change M x+(1:ℤ)*(2*Real.pi)=O x+(1:ℤ)*(2*Real.pi) at this;linarith
 have af:bA (bT 1) k c=Finsupp.mapDomain (fun τ:C(V9 k,R_)=>(bT 1).comp τ) c:=by
  refine Finsupp.induction_linear c (by simp)
   (fun a b ha hb=>by rw[aC,Finsupp.mapDomain_add,ha,hb]) ?_
  intro τ q
  rw[show single τ q=q•single τ (1:ℚ) by simp,aO,bX,Finsupp.mapDomain_smul,Finsupp.mapDomain_single]
 simp only[LinearMap.sub_apply,LinearMap.id_apply,Finsupp.coe_sub,jY,af] at H
 have h1:(Finsupp.mapDomain (fun τ:C(V9 k,R_)=>(bT 1).comp τ) c) I=c σ:=Finsupp.mapDomain_apply aK c σ;have h2:c I=0:=Finsupp.notMem_support_iff.1 ap
 rw[h1,h2,ck] at H
 exact(Finsupp.mem_support_iff.1 G) H
private lemma iA(k:ℕ) (l:C(V9 k,R_)) (m:ℤ):single ((bT m).comp l) (1:ℚ)-single l 1∈LinearMap.range (bA (bT 1) k-(LinearMap.id:V7 R_ k →ₗ[ℚ] V7 R_ k)):=by
 let T:=bA (bT 1) k-(LinearMap.id:V7 R_ k →ₗ[ℚ] V7 R_ k);have B: ∀n:ℤ,single ((bT (n+1)).comp l) (1:ℚ)-single ((bT n).comp l) 1∈LinearMap.range T:=by
  intro n;refine⟨single ((bT n).comp l) 1,?_⟩
  have H:(bT 1).comp ((bT n).comp l)=(bT (n+1)).comp l:=by ext x;simp[bT];ring
  simp[T,bX,H]
 have G:(bT 0).comp l=l:=by ext x;simp[bT]
 induction m using Int.induction_on with
|zero =>
  rw[G,ds];exact kg _
|succ n ih =>
  have:single ((bT ((n:ℤ)+1)).comp l) (1:ℚ)-single l 1=(single ((bT ((n:ℤ)+1)).comp l) 1-single ((bT (n:ℤ)).comp l) 1)+(single ((bT (n:ℤ)).comp l) 1-single l 1):=by abel
  rw[this]
  exact kj _ (B n) ih
|pred n ih =>
  have:single ((bT (-(n:ℤ)-1)).comp l) (1:ℚ)-single l 1=(single ((bT (-(n:ℤ))).comp l) 1-single l 1)-(single ((bT ((-(n:ℤ)-1)+1)).comp l) 1-single ((bT (-(n:ℤ)-1)).comp l) 1):=by
   have heq:(-(n:ℤ)-1)+1= -(n:ℤ):=by ring
   rw[heq];abel
  rw[this]
  exact Submodule.sub_mem _ ih (B (-(n:ℤ)-1))
private lemma b7(k:ℕ):Function.Surjective (bA bd k):=by
 intro z;refine Finsupp.induction_linear z ⟨0,bm _⟩ (fun a b ⟨ua,ha⟩ ⟨ub,hb⟩=>⟨ua+ub,by rw[aC,ha,hb]⟩) ?_
 intro σ q;obtain ⟨τ,l,_⟩:=e7 σ;refine⟨q•single τ 1,?_⟩
 rw[aO,bX,Finsupp.smul_single',b3]
 have:bd.comp τ=σ:=ContinuousMap.ext l
 rw[this]
private lemma dx(k:ℕ)(c:V7 R_ k)(hc:bA bd k c=0): ∃w:V7 R_ k,(bA (bT 1) k-(LinearMap.id:V7 R_ k →ₗ[ℚ] V7 R_ k)) w=c:=by
 classical
 let base:C(V9 k,Circle)→C(V9 k,R_):=fun σ=>(e7 σ).choose;have B: ∀σ x,exp (base σ x)=σ x:=fun σ=>(e7 σ).choose_spec.1;let proj:V7 R_ k →ₗ[ℚ] V7 R_ k:=linearCombination ℚ fun τ:C(V9 k,R_)=>single (base (bd.comp τ)) 1;have G:c-proj c∈LinearMap.range (bA (bT 1) k-(LinearMap.id:V7 R_ k →ₗ[ℚ] V7 R_ k)):=by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb=>by
   have:(a+b)-proj (a+b)=(a-proj a)+(b-proj b):=by rw[aC];abel
   rw[this];exact kj _ ha hb) ?_
  intro τ q
  rw[show single τ q=q•single τ (1:ℚ) by simp,aO,←smul_sub]
  refine gq _ q ?_
  have hp:proj (single τ 1)=single (base (bd.comp τ)) 1:=by simp[proj]
  rw[hp]
  obtain ⟨m,hm⟩:=iz τ (base (bd.comp τ)) fun x=>(B (bd.comp τ) x).symm;have I:τ=(bT m).comp (base (bd.comp τ)):=by ext x;exact hm x
  have H:=iA k (base (bd.comp τ)) m;rwa[←I] at H
 have l:proj c=(linearCombination ℚ fun σ:C(V9 k,Circle)=>single (base σ) (1:ℚ)) (bA bd k c):=by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb=>by simp[ha,hb]) ?_
  intro τ q
  rw[show single τ q=q•single τ (1:ℚ) by simp,aO,aO,aO,bX]
  exact Jy (q• ·) (by simp[proj])
 rw[hc,bm] at l
 rw[l,ck] at G
 exact G
private lemma h9(w:V7 R_ 0)(hw:eC R_ w=0): ∃u:V7 R_ 1,singularBoundary R_ 0 u=w:=by
 let H:R_→R_→R_:=fun t y=>t*y;have hH:Continuous (uncurry H):=continuous_fst.mul dd;let S₀:V7 R_ 0 →ₗ[ℚ] V7 R_ 1:=linearCombination ℚ fun σ=>single (ez 0 H hH (fun _=>bH _) 0 σ) 1;have l: ∀c:V7 R_ 0,singularBoundary R_ 0 (S₀ c)=c-(eC R_ c)•single (const _ (0:R_)) 1:=by
  intro c;refine Finsupp.induction_linear c (by simp) (fun a b ha hb=>by
   simp only[aC,ha,hb,add_smul];abel) ?_
  intro σ q
  rw[show single σ q=q•single σ (1:ℚ) by simp,aO,aO,aO,ay,mul_smul,←smul_sub]
  refine Jy (q• ·) ?_
  have hS:S₀ (single σ 1)=single (ez 0 H hH (fun _=>bH _) 0 σ) 1:=by simp[S₀]
  rw[hS,bl,al,hK 0 H hH (fun _=>bH _) (fun _=>gJ _),iy 0 H hH (fun _=>bH _),eL]
  simp[sub_eq_add_neg]
 refine⟨S₀ w,?_⟩
 rw[l w,hw,jw,ck]
private lemma eZ(n:ℕ) (w:V7 R_ (n+1)) (hw:singularBoundary R_ n w=0): ∃u:V7 R_ (n+2),singularBoundary R_ (n+1) u=w:=by
 let B:=Submodule.comap (ker (singularBoundary R_ n)).subtype
  (LinearMap.range (singularBoundary R_ (n+1)))
 have l:Subsingleton (ker (singularBoundary R_ n) ⧸ B):=dB (0:R_) (fun t y=>t*y)
  (continuous_fst.mul dd) (fun _=>bH _) (fun _=>gJ _) n
 have heq:(Submodule.Quotient.mk ⟨w,hw⟩:ker (singularBoundary R_ n) ⧸ B)=0:=@Subsingleton.elim _ l _ _;exact(Submodule.Quotient.mk_eq_zero B).1 heq
private lemma js:eulerChar Circle=0:=by
 let T: ∀k,V7 R_ k →ₗ[ℚ] V7 R_ k:=fun k=>bA (bT 1) k-(LinearMap.id:V7 R_ k →ₗ[ℚ] V7 R_ k);have H: ∀k (c:V7 R_ (k+1)),singularBoundary R_ k (T (k+1) c)=T k (singularBoundary R_ k c):=by
  intro k c;simp[T,a2]
 have h0:finrank ℚ (SingularHomology Circle 0)=1:=by
  refine eD (1:Circle) fun y=>?_
  obtain ⟨τ,e3,_⟩:=e7 (const (V9 0) y);let θ:=τ (ao 0);refine⟨⟨fun x=>exp (x.1 1*θ),exp.continuous.comp (((ai 1).comp (bk:Continuous fun x:V9 1=>x.1)).mul aq)⟩,?_,?_⟩
  · change exp ((ao 1:V9 1).1 1*θ)=y;have gn:(ao 1:V9 1).1 1=1:=rfl
    rw[gn,gJ];exact e3 (ao 0)
  · change exp ((ao 0:V9 1).1 1*θ)=1;simp[ao]
 have h1:finrank ℚ (SingularHomology Circle 1)=1:=by
  let B:ker (singularBoundary Circle 0)→ℚ:=fun z=>by
   classical
   let c:=Classical.choose (b7 1 z.1);have hc:bA bd 1 c=z.1:=fx (b7 1 z.1);have ha:bA bd 0 (singularBoundary R_ 0 c)=0:=by rw[←a2,hc,cB.1 z.2]
   exact eC R_ (Classical.choose (dx 0 (singularBoundary R_ 0 c) ha))
  have l: ∀(z:ker (singularBoundary Circle 0))
   (c:V7 R_ 1) (w:V7 R_ 0),bA bd 1 c=z.1→T 0 w=singularBoundary R_ 0 c→B z=eC R_ w:=by
   intro z c w hc hw
   classical
   let O:=Classical.choose (b7 1 z.1);have cQ:bA bd 1 O=z.1:=fx (b7 1 z.1);have bp:bA bd 0 (singularBoundary R_ 0 O)=0:=by rw[←a2,cQ,cB.1 z.2]
   let G:=Classical.choose (dx 0 (singularBoundary R_ 0 O) bp);have d3:T 0 G=singularBoundary R_ 0 O:=fx (dx 0 (singularBoundary R_ 0 O) bp);have d2:bA bd 1 (O-c)=0:=by rw[et,cQ,hc,ds]
   obtain ⟨u,hu⟩:=dx 1 (O-c) d2;have d1:T 0 (G-w)=T 0 (singularBoundary R_ 0 u):=by rw[et,d3,hw,←et,←H,hu]
   have e1:G-w=singularBoundary R_ 0 u:=gT 0 d1;have hh:eC R_ G-eC R_ w=0:=by rw[←et,e1,hJ]
   change eC R_ G=eC R_ w;linarith
  let M:ker (singularBoundary Circle 0) →ₗ[ℚ] ℚ :=
   { toFun:=B
     map_add':=fun br bn=>by
      obtain ⟨c₁,a0⟩:=b7 1 br.1;obtain ⟨c₂,aK⟩:=b7 1 bn.1;obtain ⟨c0,cw⟩:=dx 0 (singularBoundary R_ 0 c₁) (by rw[←a2,a0,cB.1 br.2])
      obtain ⟨da,cV⟩:=dx 0 (singularBoundary R_ 0 c₂) (by rw[←a2,aK,cB.1 bn.2])
      rw[l br c₁ c0 a0 cw,l bn c₂ da aK cV,l (br+bn) (c₁+c₂) (c0+da) (by rw[aC,a0,aK];rfl)
       (by rw[aC,aC,cw,cV]),aC]
     map_smul':=fun q z=>by
      obtain ⟨c,hc⟩:=b7 1 z.1;obtain ⟨w,hw⟩:=dx 0 (singularBoundary R_ 0 c) (by rw[←a2,hc,cB.1 z.2])
      rw[l z c w hc hw,l (q•z) (q•c) (q•w) (by rw[aO,hc];rfl)
       (by rw[aO,aO,hw]),aO,RingHom.id_apply]}
  let B₁:=Submodule.comap (ker (singularBoundary Circle 0)).subtype
   (LinearMap.range (singularBoundary Circle 1))
  have ch:B₁≤ker M:=by
   rintro z ⟨d,hd⟩;obtain ⟨e,he⟩:=b7 2 d;have hc:bA bd 1 (singularBoundary R_ 1 e)=z.1:=by rw[←a2,he];exact hd
   have hw:T 0 0=singularBoundary R_ 0 (singularBoundary R_ 1 e):=by rw[bm,ec]
   change B z=0
   rw[l z (singularBoundary R_ 1 e) 0 hc hw,bm]
  have bK:ker M≤B₁:=by
   intro z hz;obtain ⟨c,hc⟩:=b7 1 z.1;obtain ⟨w,hw⟩:=dx 0 (singularBoundary R_ 0 c) (by rw[←a2,hc,cB.1 z.2])
   have ev:eC R_ w=0:=by
    have:=cB.1 hz
    rwa[show M z=B z from rfl,l z c w hc hw] at this
   obtain ⟨u,hu⟩:=h9 w ev;have cP:singularBoundary R_ 0 (c-T 1 u)=0:=by rw[et,H,hu,hw,ds]
   obtain ⟨e,he⟩:=eZ 0 (c-T 1 u) cP;refine⟨bA bd 2 e,?_⟩
   change singularBoundary Circle 1 (bA bd 2 e)=z.1
   rw[a2,he,et,hc]
   have eR:bA bd 1 (T 1 u)=0:=by
    have af:bd.comp (bT 1)=bd:=ContinuousMap.ext fun t=>(eT _ _).2 ⟨1,rfl⟩;simp[T,fY,af]
   rw[eR,ck]
  let γ:C(V9 1,R_):=⟨fun x=>x.1 1*(2*Real.pi),((ai 1).comp (bk:Continuous fun x:V9 1=>x.1)).mul aq⟩;let G:V7 R_ 0:=single (const _ (0:R_)) 1;have ag:T 0 G=singularBoundary R_ 0 (single γ 1):=by
   rw[bl,al]
   have e2:γ.comp (simplexFace 0)=(bT 1).comp (const _ (0:R_)):=by
    ext x;rw[fy x]
    change (simplexFace (0:Fin 2) (ao 0)).1 1*(2*Real.pi)=0+(1:ℤ)*(2*Real.pi)
    rw[a4,bW (by norm_num),aY (by norm_num)]
    change (1:R_)*(2*Real.pi)=0+(1:ℤ)*(2*Real.pi);push_cast;ring
   have hf:γ.comp (simplexFace 1)=const _ (0:R_):=by
    ext x;rw[fy x]
    change (simplexFace (1:Fin 2) (ao 0)).1 1*(2*Real.pi)=0
    rw[a4,bW (by norm_num),bP rfl,bH]
   rw[e2,hf]
   simp[T,G,bX,sub_eq_add_neg]
  have ap:bA bd 1 (single γ 1)∈ker (singularBoundary Circle 0):=by
   rw[cB,a2,←ag]
   have af:bd.comp (bT 1)=bd:=ContinuousMap.ext fun t=>(eT _ _).2 ⟨1,rfl⟩;simp[T,fY,af]
  let ab:ker (singularBoundary Circle 0):=⟨bA bd 1 (single γ 1),ap⟩;have I:M ab=1:=by
   change B ab=1
   rw[l ab (single γ 1) G rfl ag]
   simp[G,eL]
  let φ:SingularHomology Circle 1 →ₗ[ℚ] ℚ:=Submodule.liftQ B₁ M ch;let ψ:ℚ →ₗ[ℚ] SingularHomology Circle 1:=LinearMap.toSpanSingleton ℚ _ (Submodule.Quotient.mk ab);have hequiv:SingularHomology Circle 1 ≃ₗ[ℚ] ℚ:=LinearEquiv.ofLinearMap φ ψ
   (fX fun q=>by
    exact(φ.map_smul q (Submodule.Quotient.mk ab:SingularHomology Circle 1)).trans (by change q•M ab=q;rw[I,ay,b3]))
   (fX fun x=>by
    obtain ⟨z,rfl⟩:=cf B₁ x;refine(iY B₁).2 (bK ?_)
    change M (M z•ab-z)=0
    rw[et,aO,I,ay,b3,ds])
  rw[hequiv.finrank_eq,Module.finrank_self]
 have fv: ∀m:ℕ,Subsingleton (SingularHomology Circle (m+2)):=by
  intro m;refine Submodule.Quotient.subsingleton_iff.2 ?_
  rw[eq_top_iff]
  rintro⟨z,hz⟩ _;change z∈LinearMap.range (singularBoundary Circle (m+2));obtain ⟨c,hc⟩:=b7 (m+2) z;obtain ⟨w,hw⟩:=dx (m+1) (singularBoundary R_ (m+1) c) (by rw[←a2,hc,cB.1 hz])
  have hb:singularBoundary R_ m w=0:=by
   refine gT m ?_
   rw[←H,hw,ec,bm]
  obtain ⟨u,hu⟩:=eZ m w hb;have cP:singularBoundary R_ (m+1) (c-T (m+2) u)=0:=by rw[et,H,hu,hw,ds]
  obtain ⟨e,he⟩:=eZ (m+1) (c-T (m+2) u) cP;refine⟨bA bd (m+3) e,?_⟩
  rw[a2,he,et,hc]
  have af:bd.comp (bT 1)=bd:=ContinuousMap.ext fun t=>(eT _ _).2 ⟨1,rfl⟩;have d1:bA bd (m+2) (T (m+2) u)=0:=by simp[T,fY,af]
  rw[d1,ck]
 unfold eulerChar;have db: ∀k:ℕ,k∉({0,1}:Finset ℕ)→(-1:ℤ)^k*(finrank ℚ (SingularHomology Circle k):ℤ)=0:=by
  intro k hk;have hi:2≤k:=by simp at hk;omega
  obtain ⟨m,rfl⟩: ∃m,k=m+2:=⟨k-2,by omega⟩
  have:=fv m
  rw[ei _]
  simp
 rw[tsum_eq_sum db]
 simp[h0,h1]
private lemma iB{ε δ:R_}(_hε:0<ε)(da:0<δ)(e3:δ≤ε^2/2):eulerChar {w:E2 // euclidNormSq w≤ε^2∧w 0^2+w 1^2=(δ:C_)}=0:=by
 let M:={w:E2 // euclidNormSq w≤ε^2∧w 0^2+w 1^2=(δ:C_)};let r:R_:=Real.sqrt δ;have hr:0<r:=Real.sqrt_pos.2 da;have fv:r^2=δ:=Real.sq_sqrt da.le;have ag: ∀w:M,((w.1 0).re^2+(w.1 1).re^2)-((w.1 0).im^2+(w.1 1).im^2)=δ∧(w.1 0).re*(w.1 0).im+(w.1 1).re*(w.1 1).im=0∧((w.1 0).re^2+(w.1 1).re^2)+((w.1 0).im^2+(w.1 1).im^2)≤ε^2:=by
  intro w;have br:=Jy Complex.re w.2.2;have aK:=Jy Complex.im w.2.2;simp only[jE,j7,sq,gX,Complex.mul_im,kl,km] at br aK
  have e1:euclidNormSq w.1=((w.1 0).re^2+(w.1 1).re^2)+((w.1 0).im^2+(w.1 1).im^2):=by
   simp only[euclidNormSq,al,Complex.sq_norm,e5]
   ring
  exact⟨by linarith,by linarith,e1▸w.2.1⟩
 let l:M→R_:=fun w=> √((w.1 0).re^2+(w.1 1).re^2);have B: ∀w:M,0<l w:=fun w=>Real.sqrt_pos.2 (by have:=(ag w).1;nlinarith)
 have bp:Continuous (fun ab:R_×R_=>({ re:=ab.1,im:=ab.2}:C_)):=((Complex.continuous_ofReal.comp iG).add
  ((Complex.continuous_ofReal.comp dd).mul (aq:Continuous fun _:R_×R_=>Complex.I))).congr
  (fun ab=>by apply jf<;>simp)
 have G:Continuous l:=Real.continuous_sqrt.comp
  (((Complex.continuous_re.comp ((ai 0).comp (bk:Continuous fun w:M=>w.1))).pow 2).add ((Complex.continuous_re.comp ((ai 1).comp (bk:Continuous fun w:M=>w.1))).pow 2))
 have ap: ∀w:M,({ re:=(w.1 0).re/l w,im:=(w.1 1).re/l w}:C_)∈Submonoid.unitSphere C_:=fun w=>mem_sphere_zero_iff_norm.2 (by
  have d3:=B w;have hc:l w^2=(w.1 0).re^2+(w.1 1).re^2:=Real.sq_sqrt (by positivity)
  have gn: ‖({ re:=(w.1 0).re/l w,im:=(w.1 1).re/l w}:C_)‖^2=1:=by
   rw[Complex.sq_norm,e5];dsimp only
   field_simp[d3.ne'];linarith
  nlinarith [a5 ({ re:=(w.1 0).re/l w,im:=(w.1 1).re/l w}:C_)])
 let f:C(M,Circle):=⟨fun w=>⟨{ re:=(w.1 0).re/l w,im:=(w.1 1).re/l w},ap w⟩,Continuous.subtype_mk
  (bp.comp (((Complex.continuous_re.comp ((ai 0).comp (bk:Continuous fun w:M=>w.1))).div G (fun w=>(B w).ne')).prodMk ((Complex.continuous_re.comp ((ai 1).comp (bk:Continuous fun w:M=>w.1))).div G (fun w=>(B w).ne')))) ap⟩
 have H: ∀u:Circle,euclidNormSq (![((r*(u:C_).re:R_):C_),((r*(u:C_).im:R_):C_)]:E2)≤ε^2∧(((r*(u:C_).re:R_):C_))^2+(((r*(u:C_).im:R_):C_))^2=(δ:C_):=by
  intro u;have hu:(u:C_).re^2+(u:C_).im^2=1:=fi u;have d2:(r*(u:C_).re)^2+(r*(u:C_).im)^2=δ:=by
   calc (r*(u:C_).re)^2+(r*(u:C_).im)^2
       = r^2*((u:C_).re^2+(u:C_).im^2):=by ring
     _ = δ:=by rw[hu,b3,fv]
  refine⟨?_,by exact_mod_cast d2⟩
  simp only[euclidNormSq,al,aU,a8,aX,dt,sq_abs]
  linarith
 let g:C(Circle,M):=⟨fun u=>⟨![((r*(u:C_).re:R_):C_),((r*(u:C_).im:R_):C_)],⟨(H u).1,(H u).2⟩⟩,Continuous.subtype_mk (eY fun i=>by
  fin_cases i
  · exact Complex.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_re.comp (bk:Continuous fun u:Circle=>(u:C_))))
  · exact Complex.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_im.comp (bk:Continuous fun u:Circle=>(u:C_)))))
  (fun u=>⟨(H u).1,(H u).2⟩)⟩
 let H₁:R_→M→M:=fun t w=>let s:=max 0 (min 1 t)
  let af:=(w.1 0).im^2+(w.1 1).im^2;let α:= √(δ+s^2*af)/l w
  ⟨![⟨α*(w.1 0).re,s*(w.1 0).im⟩,⟨α*(w.1 1).re,s*(w.1 1).im⟩],by
   obtain ⟨cw,cP,eR⟩:=ag w;have bn:0≤s:=dO _ _;have ha:s≤1:=j1 en (az _ _);have hb:s^2≤1:=by nlinarith
   have ch:0≤af:=by positivity
   have bK:l w^2=(w.1 0).re^2+(w.1 1).re^2:=Real.sq_sqrt (by positivity)
   have ev:=(B w).ne';have a0:α^2*((w.1 0).re^2+(w.1 1).re^2)=δ+s^2*af:=by
    dsimp only[α];have eq:(w.1 0).re^2+(w.1 1).re^2≠0:=by rw[←bK];positivity
    rw[div_pow,Real.sq_sqrt (by positivity),bK,dz _ eq]
   refine⟨?_,?_⟩
   · simp only[euclidNormSq,al,aU,a8,Complex.sq_norm,e5]
     have cV:α*(w.1 0).re*(α*(w.1 0).re)+s*(w.1 0).im*(s*(w.1 0).im)+(α*(w.1 1).re*(α*(w.1 1).re)+s*(w.1 1).im*(s*(w.1 1).im))=α^2*((w.1 0).re^2+(w.1 1).re^2)+s^2*af:=by dsimp only[af];ring
     change α*(w.1 0).re*(α*(w.1 0).re)+s*(w.1 0).im*(s*(w.1 0).im)+(α*(w.1 1).re*(α*(w.1 1).re)+s*(w.1 1).im*(s*(w.1 1).im))≤ε^2
     rw[cV,a0]
     nlinarith
   · apply jf
     · simp only[aU,a8,jE,sq,gX,kl]
       have:α*(w.1 0).re*(α*(w.1 0).re)-s*(w.1 0).im*(s*(w.1 0).im)+(α*(w.1 1).re*(α*(w.1 1).re)-s*(w.1 1).im*(s*(w.1 1).im))=α^2*((w.1 0).re^2+(w.1 1).re^2)-s^2*af:=by dsimp only[af];ring
       rw[this,a0];ring
     · simp only[aU,a8,j7,sq,Complex.mul_im,km]
       calc α*(w.1 0).re*(s*(w.1 0).im)+s*(w.1 0).im*(α*(w.1 0).re)+(α*(w.1 1).re*(s*(w.1 1).im)+s*(w.1 1).im*(α*(w.1 1).re))
           = 2*α*s*((w.1 0).re*(w.1 0).im+(w.1 1).re*(w.1 1).im):=by ring
         _ = 0:=by rw[cP,bh]⟩
 have O:Continuous (uncurry H₁):=by
  have hs:Continuous (fun p:R_×M=>max (0:R_) (min 1 p.1)):=continuous_const.max (continuous_const.min iG);have br: ∀i:Fin 2,Continuous (fun p:R_×M=>(p.2.1 i).re):=fun i=>Complex.continuous_re.comp ((ai i).comp
   ((bk:Continuous fun w:M=>w.1).comp dd))
  have aK: ∀i:Fin 2,Continuous (fun p:R_×M=>(p.2.1 i).im):=fun i=>Complex.continuous_im.comp ((ai i).comp
   ((bk:Continuous fun w:M=>w.1).comp dd))
  have ch:Continuous (fun p:R_×M=>(p.2.1 0).im^2+(p.2.1 1).im^2):=((aK 0).pow 2).add ((aK 1).pow 2);have d1:Continuous (fun p:R_×M=> √(δ+max (0:R_) (min 1 p.1)^2*((p.2.1 0).im^2+(p.2.1 1).im^2))/l p.2):=(Real.continuous_sqrt.comp (continuous_const.add ((hs.pow 2).mul ch))).div
   (G.comp dd) (fun p=>(B p.2).ne')
  refine Continuous.subtype_mk (eY fun i=>?_) _
  fin_cases i
  · exact bp.comp ((d1.mul (br 0)).prodMk (hs.mul (aK 0)))
  · exact bp.comp ((d1.mul (br 1)).prodMk (hs.mul (aK 1)))
 have e2: ∀u:Circle,f (g u)=u:=by
  intro u;have hu:(u:C_).re^2+(u:C_).im^2=1:=fi u;have db:l (g u)=r:=by
   change √((r*(u:C_).re)^2+(r*(u:C_).im)^2)=r;have:(r*(u:C_).re)^2+(r*(u:C_).im)^2=r^2:=by
    calc (r*(u:C_).re)^2+(r*(u:C_).im)^2
        = r^2*((u:C_).re^2+(u:C_).im^2):=by ring
      _ = r^2:=by rw[hu,b3]
   rw[this,jr hr.le]
  apply eE;apply jf
  · change r*(u:C_).re/l (g u)=(u:C_).re
    rw[db,mul_div_cancel_left₀ _ hr.ne']
  · change r*(u:C_).im/l (g u)=(u:C_).im
    rw[db,mul_div_cancel_left₀ _ hr.ne']
 have heq:=fB f g H₁ O
  (fun w=>by
   have cQ:((f w:Circle):C_)=({ re:=(w.1 0).re/l w,im:=(w.1 1).re/l w}:C_):=rfl;have bn:max (0:R_) (min 1 0)=0:=by norm_num
   apply eE;funext i;fin_cases i
   · apply jf
     · change (√(δ+max (0:R_) (min 1 0)^2*((w.1 0).im^2+(w.1 1).im^2))/l w)*(w.1 0).re=r*((f w:Circle):C_).re
       rw[bn,cQ];dsimp only[r]
       rw[zero_pow (by norm_num:2≠0),bH,b4];ring
     · change max (0:R_) (min 1 0)*(w.1 0).im=0;rw[bn,bH]
   · apply jf
     · change (√(δ+max (0:R_) (min 1 0)^2*((w.1 0).im^2+(w.1 1).im^2))/l w)*(w.1 1).re=r*((f w:Circle):C_).im
       rw[bn,cQ];dsimp only[r]
       rw[zero_pow (by norm_num:2≠0),bH,b4];ring
     · change max (0:R_) (min 1 0)*(w.1 1).im=0;rw[bn,bH])
  (fun w=>by
   obtain ⟨cw,_,_⟩:=ag w;have c0: √(δ+((w.1 0).im^2+(w.1 1).im^2))/l w=1:=by
    have:δ+((w.1 0).im^2+(w.1 1).im^2)=(w.1 0).re^2+(w.1 1).re^2:=by linarith
    rw[this];exact div_self (B w).ne'
   apply eE;funext i;fin_cases i<;>apply jf <;>
    simp[H₁,c0])
  (fun _ u=>u) dd (fun u=>(e2 u).symm) (fun _=>rfl)
 exact heq.trans js
private lemma cF{X:Type*}[L0 X](S:Set X)(f:X→ℤ)(h: ∀x∈S,f x=0):eulerIntegral S f=0:=by
 unfold eulerIntegral
 convert tsum_zero with c
 by_cases hc:c=0
 · simp[hc]
 · have:IsEmpty {x:X // x∈S∧f x=c}:=⟨fun x=>hc (x.2.2.symm.trans (h x.1 x.2.1))⟩
   rw[eQ,bh]
private lemma dP{X:Type*}[L0 X](S:Set X)(f:X→ℤ)(l:ℤ)(h: ∀x∈S,f x=l):eulerIntegral S f=l*eulerChar S:=by
 unfold eulerIntegral
 rw[tsum_eq_single l]
 · refine Jy (l* ·) (ej ?_)
   exact
    { toFun:=fun x=>⟨x.1,x.2.1⟩
      invFun:=fun x=>⟨x.1,x.2,h x.1 x.2⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl
      continuous_toFun:=continuous_subtype_val.subtype_mk _
      continuous_invFun:=continuous_subtype_val.subtype_mk _}
 · intro c hc;have:IsEmpty {x:X // x∈S∧f x=c}:=⟨fun x=>hc (x.2.2.symm.trans (h x.1 x.2.1))⟩
   rw[eQ,bh]
private lemma eo{E F:Type*}[L2 E][L3 E][L4 E][L2 F][L3 F][CompleteSpace F]{f:E→F}{U:Set E}(hU:IsOpen U)(hf:D0 f U):D0 (fun x=>fderiv C_ f x) U:=by
 have:ProperSpace E:=FiniteDimensional.proper C_ E;have ab: ∀(x₀:E) (δ M:R_),0<δ→0≤M→ closedBall x₀ (3*δ)⊆U→(∀y∈closedBall x₀ (3*δ),‖f y‖≤M)→(∀y∈closedBall x₀ (2*δ),‖fderiv C_ f y‖≤M/δ)∧ ∀v:E,v≠0→ ∀x∈closedBall x₀ (3*δ/2),fderiv C_ f x v=(2*Real.pi:C_)⁻¹• ∫ θ in (0:R_)..2*Real.pi,(circleMap 0 (δ/ ‖v‖) θ)⁻¹•f (x+(circleMap 0 (δ/ ‖v‖) θ)•v):=by
  intro x₀ δ M H hM B db;have O: ∀y w (ρ:R_),‖y-x₀‖≤2*δ→ρ* ‖w‖≤δ→ ∀ζ:C_,‖ζ‖≤ρ→y+ζ•w∈closedBall x₀ (3*δ):=by
   intro y w ρ hy hl ζ da
   rw[bZ,bj,show y+ζ•w-x₀=(y-x₀)+ζ•w by abel]
   have hu: ‖ζ•w‖≤δ:=by
    rw[cM]
    exact(aW da (a5 w)).trans hl
   exact(fR _ _).trans (by linarith)
  have ap: ∀v:E,v≠0→ ∀x∈closedBall x₀ (2*δ),fderiv C_ f x v=(2*Real.pi:C_)⁻¹• ∫ θ in (0:R_)..2*Real.pi,(circleMap 0 (δ/ ‖v‖) θ)⁻¹•f (x+(circleMap 0 (δ/ ‖v‖) θ)•v):=by
   intro v hv x hx;let r:=δ/ ‖v‖;have hr:0<r:=gI H (dy.2 hv);have G:r* ‖v‖=δ:=dz δ (dy.2 hv).ne';have hb: ‖x-x₀‖≤2*δ:=by simpa[dist_eq_norm] using hx
   let g:C_→F:=fun ζ=>f (x+ζ•v);have hc: ∀ζ∈closedBall (0:C_) r,D1 g ζ:=fun ζ da=>(hf.differentiableAt (hU.mem_nhds (B (O x v r hb G.le ζ
    (by simpa[dist_zero_right] using da))))).comp ζ
    (((bg ζ).smul_const v).const_add x).differentiableAt
   have hj:deriv g 0=fderiv C_ f x v:=by
    have h1:HasDerivAt (fun ζ:C_=>x+ζ•v) v 0:=(((bg (0:C_)).smul_const v).const_add x).congr_deriv (by simp)
    have hq:x+(0:C_)•v∈U:=B (O x v r hb G.le 0 (by simp[hr.le]))
    exact((by simpa using (hf.differentiableAt (hU.mem_nhds hq)).hasFDerivAt :
     D3 f (fderiv C_ f x) (x+(0:C_)•v)).comp_hasDerivAt 0 h1).deriv
   have fv:deriv g 0=(2*Real.pi*Complex.I:C_)⁻¹• ∮ ζ in C(0,r),(ζ^2)⁻¹•g ζ:=by
    let rn:NNReal:=⟨r,hr.le⟩;have ho:(0:NNReal)<rn:=hr;have hp:=DifferentiableOn.hasFPowerSeriesOnBall (c:=(0:C_)) (R:=rn)
     (fun ζ da=>(hc ζ da).differentiableWithinAt) ho
    rw[hp.hasFPowerSeriesAt.deriv,cauchyPowerSeries_apply]
    simp only[pow_one,ck,gz]
    refine Jy ((2*Real.pi*Complex.I:C_)⁻¹• ·) (circleIntegral.integral_congr hr.le fun ζ _=>by simp[sq])
   rw[←hj,fv,circleIntegral]
   have d2: ∀θ:R_,deriv (circleMap 0 r) θ•(((circleMap 0 r θ)^2)⁻¹•g (circleMap 0 r θ))=Complex.I•((circleMap 0 r θ)⁻¹•g (circleMap 0 r θ)):=fun θ=>by
    rw[deriv_circleMap,gz,gz]
    congr 1
    have hs:circleMap 0 r θ≠0:=jo hr.ne';field_simp[hs]
   simp_rw[d2,intervalIntegral.integral_smul,gz];congr 1
   have hI:(Complex.I:C_)≠0:=Complex.I_ne_zero;have hh:(2*Real.pi:C_)≠0:=by exact_mod_cast bE (two_ne_zero' R_) Real.pi_ne_zero
   field_simp[hI,hh]
  refine⟨fun y hy=>?_,fun v hv x hx=>ap v hv x (fp (by linarith) hx)⟩
  refine hY _ (div_nonneg hM H.le) fun w=>?_
  by_cases hw:w=0
  · simp[hw]
  let rw:=δ/ ‖w‖;have ev:0<rw:=gI H (dy.2 hw);have d1:rw* ‖w‖=δ:=dz δ (dy.2 hw).ne';have l:0<2*Real.pi:=by positivity
  rw[ap w hw y hy,cM,gw,show ‖(2*Real.pi:C_)‖=2*Real.pi by
   rw[show (2*Real.pi:C_)=((2*Real.pi:R_):C_) by push_cast;rfl,aX,dt,bG l]]
  have bn: ‖∫ θ in (0:R_)..2*Real.pi,(circleMap 0 rw θ)⁻¹•f (y+circleMap 0 rw θ•w)‖≤(rw⁻¹*M)*|2*Real.pi-0|:=by
   refine jF fun θ _=>?_
   rw[cM,gw,fg,bG ev]
   exact aA (db _ (O y w rw (by simpa[dist_eq_norm] using hy) d1.le _
    (by rw[fg,bG ev]))) (j0.2 ev.le)
  rw[ck,bG l] at bn
  calc (2*Real.pi)⁻¹* ‖∫ θ in (0:R_)..2*Real.pi,(circleMap 0 rw θ)⁻¹•f (y+circleMap 0 rw θ•w)‖
     ≤ (2*Real.pi)⁻¹*(rw⁻¹*M*(2*Real.pi)):=aA bn (j0.2 l.le)
    _ = M/δ* ‖w‖:=by dsimp[rw];field_simp[l.ne',(dy.2 hw).ne',H.ne']
 let b:=Module.finBasis C_ E;have aK: ∀L:E →L[C_] F,L= ∑i,(ContinuousLinearMap.smulRightL C_ E F (b.coord i).toContinuousLinearMap) (L (b i)):=fun L=>aw fun w=>by
  simp only[FunLike.coe_sum,i1]
  conv_lhs=>rw[←b.sum_repr w,eF]
  exact aJ rfl fun i _=>aO L (b.repr w i) (b i)
 have bp: ∀v:E,D6 (fun x=>fderiv C_ f x v) U:=by
  intro v x₀ ag;by_cases hv:v=0
  · subst hv;simpa using continuousWithinAt_const
  rcases cS.1 hU x₀ ag with⟨R,hR,ha⟩;let δ:=R/4;have H:0<δ:=by dsimp[δ];linarith
  have B:closedBall x₀ (3*δ)⊆U:=fun y hy=>ha (aH.2 (bc (bZ.1 hy) (by dsimp[δ];linarith)))
  obtain ⟨Mf,db⟩:=(dL x₀ (3*δ)).exists_bound_of_continuousOn (hf.continuousOn.mono B);obtain ⟨_,cQ⟩:=ab x₀ δ (max Mf 0) H (dV _ _) B (fun y hy=>(db y hy).trans (dO _ _));let r:=δ/ ‖v‖;have hr:0<r:=gI H (dy.2 hv);have G:r* ‖v‖=δ:=dz δ (dy.2 hv).ne';have hm:UniformContinuousOn f (closedBall x₀ (3*δ)):=(dL x₀ (3*δ)).uniformContinuousOn_of_continuous
   (hf.continuousOn.mono B)
  refine ContinuousAt.continuousWithinAt ?_
  rw[Metric.continuousAt_iff]
  intro ε hn;rcases Metric.uniformContinuousOn_iff.1 hm (ε*r/2) (by positivity) with⟨η,hk,d3⟩
  refine⟨min δ η,cW H hk,fun x hx=>?_⟩
  have bK:x∈closedBall x₀ (3*δ/2):=bZ.2 ((aZ hx (az _ _)).le.trans (by linarith))
  have af:x₀∈closedBall x₀ (3*δ/2):=c7 (by positivity)
  rw[bj,cQ v hv x bK,cQ v hv x₀ af,←smul_sub]
  have c0:(∫ θ in (0:R_)..2*Real.pi,(circleMap 0 r θ)⁻¹•f (x+circleMap 0 r θ•v))-(∫ θ in (0:R_)..2*Real.pi,(circleMap 0 r θ)⁻¹•f (x₀+circleMap 0 r θ•v))= ∫ θ in (0:R_)..2*Real.pi,(circleMap 0 r θ)⁻¹•(f (x+circleMap 0 r θ•v)-f (x₀+circleMap 0 r θ•v)):=by
   have cw: ∀y∈closedBall x₀ (3*δ/2),IntervalIntegrable (fun θ=>(circleMap 0 r θ)⁻¹•f (y+circleMap 0 r θ•v))
    MeasureTheory.volume 0 (2*Real.pi):=fun y hy=>((Continuous.inv₀ (fQ 0 r) fun _=>jo hr.ne').smul
    (hf.continuousOn.comp_continuous (continuous_const.add ((fQ 0 r).smul aq)) fun θ=>by
     apply B
     rw[bZ,bj]
     change ‖y+circleMap 0 r θ•v-x₀‖≤3*δ
     rw[show y+circleMap 0 r θ•v-x₀=(y-x₀)+circleMap 0 r θ•v by abel]
     have hi: ‖y-x₀‖≤3*δ/2:=by simpa[dist_eq_norm] using hy
     have hd: ‖circleMap 0 r θ•v‖=δ:=by rw[cM,fg,bG hr,G]
     exact(fR _ _).trans (by linarith))).intervalIntegrable _ _
   simpa[smul_sub] using (intervalIntegral.integral_sub (cw x bK) (cw x₀ af)).symm
  rw[c0,cM,gw]
  have l:0<2*Real.pi:=by positivity
  have e1: ‖(2*Real.pi:C_)‖=2*Real.pi:=by rw[show (2*Real.pi:C_)=((2*Real.pi:R_):C_) by push_cast;rfl,aX,dt,bG l]
  rw[e1]
  have ch: ‖∫ θ in (0:R_)..2*Real.pi,(circleMap 0 r θ)⁻¹•(f (x+circleMap 0 r θ•v)-f (x₀+circleMap 0 r θ•v))‖≤(ε/2)*|2*Real.pi-0|:=by
   refine jF fun θ _=>?_
   rw[cM,gw,fg,bG hr]
   have cP: ∀y∈closedBall x₀ (3*δ/2),y+circleMap 0 r θ•v∈closedBall x₀ (3*δ):=fun y hy=>by
    rw[bZ,bj,show y+circleMap 0 r θ•v-x₀=(y-x₀)+circleMap 0 r θ•v by abel]
    have hi: ‖y-x₀‖≤3*δ/2:=by simpa[dist_eq_norm] using hy
    have hd: ‖circleMap 0 r θ•v‖=δ:=by rw[cM,fg,bG hr,G]
    exact(fR _ _).trans (by linarith)
   have e3:dist (x+circleMap 0 r θ•v) (x₀+circleMap 0 r θ•v)<η:=by simpa[dist_eq_norm] using aZ hx (aL _ _)
   have e2: ‖f (x+circleMap 0 r θ•v)-f (x₀+circleMap 0 r θ•v)‖≤ε*r/2:=by
    rw[←bj]
    exact(d3 _ (cP x bK) _ (cP x₀ af) e3).le
   calc r⁻¹* ‖f (x+circleMap 0 r θ•v)-f (x₀+circleMap 0 r θ•v)‖
      ≤ r⁻¹*(ε*r/2):=aA e2 (j0.2 hr.le)
     _ = ε/2:=by field_simp[hr.ne']
  rw[ck,bG l] at ch
  calc (2*Real.pi)⁻¹* ‖∫ θ in (0:R_)..2*Real.pi,(circleMap 0 r θ)⁻¹•(f (x+circleMap 0 r θ•v)-f (x₀+circleMap 0 r θ•v))‖
     ≤ (2*Real.pi)⁻¹*(ε/2*(2*Real.pi)):=aA ch (j0.2 l.le)
    _ = ε/2:=by field_simp[l.ne']
    _ < ε:=cH hn
 have cV:D6 (fun x=>fderiv C_ f x) U:=by
  have:(fun x=>fderiv C_ f x)=fun x=> ∑i,(ContinuousLinearMap.smulRightL C_ E F (b.coord i).toContinuousLinearMap)
   (fderiv C_ f x (b i)):=funext fun x=>aK _
  rw[this]
  exact continuousOn_finsetSum _ fun i _=>(ContinuousLinearMap.continuous _).comp_continuousOn (bp (b i))
 have br: ∀v:E,∀x₀∈U,D1 (fun x=>fderiv C_ f x v) x₀:=by
  intro v x₀ ag;by_cases hv:v=0
  · subst hv;simp only[bm];exact dp (0:F)
  rcases cS.1 hU x₀ ag with⟨R,hR,ha⟩;let δ:=R/4;have H:0<δ:=by dsimp[δ];linarith
  have B:closedBall x₀ (3*δ)⊆U:=fun y hy=>ha (aH.2 (bc (bZ.1 hy) (by dsimp[δ];linarith)))
  obtain ⟨Mf,db⟩:=(dL x₀ (3*δ)).exists_bound_of_continuousOn (hf.continuousOn.mono B);let M:=max Mf 0;obtain ⟨gn,cQ⟩:=ab x₀ δ M H (dV _ _) B (fun y hy=>(db y hy).trans (dO _ _));let r:=δ/ ‖v‖;have hr:0<r:=gI H (dy.2 hv);have G:r* ‖v‖=δ:=dz δ (dy.2 hv).ne';let K:E→R_→F:=fun x θ=>(circleMap 0 r θ)⁻¹•f (x+circleMap 0 r θ•v);let K':E→R_→(E →L[C_] F):=fun x θ=>(circleMap 0 r θ)⁻¹•fderiv C_ f (x+circleMap 0 r θ•v);have a0: ∀x∈ball x₀ δ,∀θ:R_,x+circleMap 0 r θ•v∈closedBall x₀ (2*δ):=fun x hx θ=>by
   rw[bZ,bj,show x+circleMap 0 r θ•v-x₀=(x-x₀)+circleMap 0 r θ•v by abel]
   have ht: ‖x-x₀‖<δ:=by simpa[dist_eq_norm] using hx
   have hd: ‖circleMap 0 r θ•v‖=δ:=by rw[cM,fg,bG hr,G]
   exact(fR _ _).trans (by linarith)
  have eq: ∀x∈ball x₀ δ,Continuous (K x):=fun x hx=>(Continuous.inv₀ (fQ 0 r) fun _=>jo hr.ne').smul
   (hf.continuousOn.comp_continuous (continuous_const.add ((fQ 0 r).smul aq)) fun θ=>B (fp (by linarith) (a0 x hx θ)))
  have eR:Continuous (K' x₀):=(Continuous.inv₀ (fQ 0 r) fun _=>jo hr.ne').smul
   (cV.comp_continuous (continuous_const.add ((fQ 0 r).smul aq)) fun θ=>B (fp (by linarith)
    (a0 x₀ (av H) θ)))
  let μ:=MeasureTheory.volume.restrict (Set.Ioc (0:R_) (2*Real.pi));have:MeasureTheory.IsFiniteMeasure μ:=⟨by
   simp only[μ,MeasureTheory.Measure.restrict_apply_univ,Real.volume_Ioc,ck,ENNReal.ofReal_lt_top]⟩
  have he:=hasFDerivAt_integral_of_dominated_of_fderiv_le
   (𝕜:=C_) (μ:=μ) (F:=K) (F':=K') (x₀:=x₀) (bound:=fun _=>r⁻¹*(M/δ))
   (aj x₀ H)
   (hT (aj x₀ H) fun x hx=>(eq x hx).aestronglyMeasurable)
   (((eq x₀ (av H)).intervalIntegrable 0 (2*Real.pi)).1)
   eR.aestronglyMeasurable
   (aN fun θ x hx=>by
    dsimp only[K']
    rw[cM,gw,fg,bG hr]
    exact aA (gn _ (a0 x hx θ)) (j0.2 hr.le))
   (MeasureTheory.integrable_const _)
   (aN fun θ x hx=>((hf.differentiableAt (hU.mem_nhds (B (fp (by linarith) (a0 x hx θ))))).hasFDerivAt.comp x
    ((b0 x).add_const _)).const_smul _)
  exact((he.const_smul (2*Real.pi:C_)⁻¹).congr_of_eventuallyEq (hT (aj x₀ H) fun x hx=>by
   simp only[bf,K,μ]
   rw[←intervalIntegral.integral_of_le Real.two_pi_pos.le,←cQ v hv x (bZ.2 ((aH.1 hx).le.trans (by linarith)))])).differentiableAt
 have d2:(fun x=>fderiv C_ f x)=fun x=> ∑i,(ContinuousLinearMap.smulRightL C_ E F (b.coord i).toContinuousLinearMap)
  (fderiv C_ f x (b i)):=funext fun x=>aK _
 rw[d2]
 intro x₀ ag;exact(DifferentiableAt.fun_sum fun i _=>(ContinuousLinearMap.differentiableAt _).comp x₀ (br (b i) x₀ ag)).differentiableWithinAt
private lemma cI{E:Type}[L2 E][L3 E][L4 E]: ∀(k:ℕ) {F:Type} [L2 F][L3 F][CompleteSpace F] {f:E→F}{U:Set E},IsOpen U→D0 f U→ContDiffOn C_ (k:ℕ) f U
|0,_,_,_,_,_,_,_,hf=>contDiffOn_zero.2 hf.continuousOn
|k+1,_,_,_,_,f,U,hU,hf =>
  (contDiffOn_succ_iff_fderiv_of_isOpen (n:=(k:ℕ∞)) hU).2 ⟨hf,by simp,cI k hU (eo hU hf)⟩
private lemma iT{h:C_→C_}{U:Set C_}(hU:IsOpen U) (cP:(0:C_)∈U) (hh:D0 h U) (cV:h 0=0) (hd:deriv h 0≠0): ∃r₀:R_,0<r₀∧closedBall (0:C_) r₀⊆U∧ ∀r:R_,0<r→ r≤r₀→ ∃δ₀:R_,0<δ₀∧ ∀δ:C_,0< ‖δ‖→ ‖δ‖≤δ₀→ ∃t:C_,t≠0∧{z:C_|‖z‖<r∧h z=δ}={t}:=by
 have db:AnalyticAt C_ h 0:=hh.analyticAt (hU.mem_nhds cP);have d1:HasStrictDerivAt h (deriv h 0) 0:=db.hasStrictDerivAt;let L:C_ ≃L[C_] C_:=ContinuousLinearEquiv.unitsEquivAut C_ (Units.mk0 (deriv h 0) hd);have ap:HasStrictFDerivAt h (L:C_ →L[C_] C_) 0:=by
  refine d1.hasStrictFDerivAt.congr_fderiv (aw fun w=>?_)
  simp[L]
 let φ:=ap.toOpenPartialHomeomorph h;have cw:(0:C_)∈φ.source:=ap.mem_toOpenPartialHomeomorph_source;have G:φ.source∩U∈nhds (0:C_):=cL (φ.open_source.mem_nhds cw) (hU.mem_nhds cP);rcases Metric.mem_nhds_iff.1 G with⟨da,H,ab⟩;refine⟨da/2,dn H,fun z hz=>(ab (kp (cH H) hz)).2,fun r hr aK=>?_⟩
 have l:ball (0:C_) r⊆φ.source:=fun z hz=>(ab (aZ hz (aK.trans (half_le_self H.le)))).1;have B:IsOpen (φ '' ball (0:C_) r):=φ.isOpen_image_of_subset_source bq l;have bK:(0:C_)∈φ '' ball (0:C_) r:=⟨0,av hr,((ap.toOpenPartialHomeomorph_coe:(φ:C_→C_)=h)▸cV)⟩;rcases cS.1 B 0 bK with⟨br,I,af⟩;refine⟨br/2,dn I,fun δ M bp=>?_⟩
 have ag:δ∈φ '' ball (0:C_) r:=by
  apply af
  rw[aH,ac]
  exact bc bp (cH I)
 rcases ag with⟨t,c0,cQ⟩;have a0:(φ:C_→C_)=h:=(ap.toOpenPartialHomeomorph_coe:(φ:C_→C_)=h);have bn:h t=δ:=by rwa[a0] at cQ
 have ch:t≠0:=by rintro rfl;rw[←bn,cV,norm_zero] at M;exact lt_irrefl _ M
 refine⟨t,ch,iF fun z=>?_⟩
 simp only[bB,dw]
 constructor
 · rintro⟨d3,d2⟩;have O:z∈ball (0:C_) r:=by rwa[aH,ac]
   exact φ.injOn (l O) (l c0) (by rw[a0,d2,bn])
 · rintro rfl;exact⟨by simpa[Metric.mem_ball,dist_zero_right] using c0,bn⟩
private lemma gC(c:C_): ∃a:C_,a^2=c:=by
 by_cases hc:c=0
 · exact⟨0,by simp[hc]⟩
 · refine⟨Complex.exp (Complex.log c/2),?_⟩
   rw[sq,←Complex.exp_add,add_halves,Complex.exp_log hc]
private lemma gD{h:C_→C_}{U:Set C_}(hU:IsOpen U) (hd:(0:C_)∈U) (hh:D0 h U) (hG:h 0=0) (hN:deriv h 0=0) (hV:deriv (deriv h) 0≠0): ∃r₀:R_,0<r₀∧closedBall (0:C_) r₀⊆U∧ ∀r:R_,0<r→ r≤r₀→ ∃δ₀:R_,0<δ₀∧ ∀δ:C_,0< ‖δ‖→ ‖δ‖≤δ₀→ ∃ag af:C_,ag≠af∧ag≠0∧af≠0∧{z:C_|‖z‖<r∧h z=δ}={ag,af}:=by
 let h₁:C_→C_:=dslope h 0;have db:D0 h₁ U:=(co (hU.mem_nhds hd)).2 hh;have eR:h₁ 0=0:=by change dslope h 0 0=0;rw[j6,hN]
 let h₂:C_→C_:=dslope h₁ 0;have da:D0 h₂ U:=(co (hU.mem_nhds hd)).2 db;have I:AnalyticAt C_ h₂ 0:=da.analyticAt (hU.mem_nhds hd);have hl: ∀z:C_,h z=z^2*h₂ z:=by
  intro z;have hR:h z=z*h₁ z:=by
   by_cases hz:z=0
   · simp[hz,hG]
   · have hs:h₁ z=(h z-h 0)/z:=by simp[h₁,dslope_of_ne h hz,slope_def_field]
     rw[hs,hG,ck,ci _ hz]
  have hL:h₁ z=z*h₂ z:=by
   by_cases hz:z=0
   · simp[hz,eR]
   · have hs:h₂ z=(h₁ z-h₁ 0)/z:=by simp[h₂,dslope_of_ne h₁ hz,slope_def_field]
     rw[hs,eR,ck,ci _ hz]
  rw[hR,hL,sq,bF]
 have hx: ∀ᶠ z in nhds (0:C_),deriv h z=2*z*h₂ z+z^2*deriv h₂ z:=by
  refine I.eventually_analyticAt.mono fun z hz=>?_
  have hF:HasDerivAt (fun w=>w^2*h₂ w) (2*z*h₂ z+z^2*deriv h₂ z) z:=by
   have p1:HasDerivAt (fun w:C_=>w^2) (2*z) z:=by simpa using (hasDerivAt_pow 2 z)
   exact p1.mul hz.differentiableAt.hasDerivAt
  have hH:h=fun w=>w^2*h₂ w:=funext hl
  rw[hH,hF.deriv]
 have hc:deriv (deriv h) 0=2*h₂ 0:=by
  have h1:HasDerivAt (fun z:C_=>2*z*h₂ z) (2*h₂ 0) 0:=by
   have p1:HasDerivAt (fun z:C_=>2*z) 2 0:=by simpa using (bg (0:C_)).const_mul (2:C_)
   have pm:=p1.mul I.differentiableAt.hasDerivAt;exact pm.congr_deriv (by ring)
  have h2:HasDerivAt (fun z:C_=>z^2*deriv h₂ z) 0 0:=by
   have p1:HasDerivAt (fun z:C_=>z^2) 0 0:=by simpa using hasDerivAt_pow 2 (0:C_)
   have p2:D1 (deriv h₂) 0:=I.deriv.differentiableAt;exact(p1.mul p2.hasDerivAt).congr_deriv (by ring)
  have hC:HasDerivAt (fun z:C_=>2*z*h₂ z+z^2*deriv h₂ z) (2*h₂ 0) 0:=(h1.add h2).congr_deriv (by ring)
  exact(hC.congr_of_eventuallyEq hx).deriv
 have cQ:h₂ 0≠0:=fun h0=>hV (by rw[hc,h0,bh])
 obtain ⟨H,a0⟩:=gC (h₂ 0);have fv:H≠0:=fun h0=>cQ (by rw[←a0,h0];simp)
 let s:C_→C_:=fun z=>Complex.exp (Complex.log (h₂ z/h₂ 0)/2);let ψ:C_→C_:=fun z=>z*(H*s z);have hB: ∀ᶠ z in nhds (0:C_),h₂ z/h₂ 0∈Complex.slitPlane:=by
  have hq:ContinuousAt (fun z=>h₂ z/h₂ 0) 0:=I.continuousAt.div_const _;have h1:(1:C_)∈Complex.slitPlane:=Complex.one_mem_slitPlane;have hD:h₂ 0/h₂ 0∈Complex.slitPlane:=by rwa[div_self cQ]
  exact hq.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hD)
 rcases bb.1 (I.eventually_analyticAt.and hB) with⟨ρ,hw,c0⟩;let W:Set C_:=ball (0:C_) ρ;have cV:D0 s W:=by
  intro z hz;rcases c0 (by simpa[W,dist_zero_right] using hz) with⟨hp,ap⟩
  have hk:D1 (fun w=>h₂ w/h₂ 0) z:=hp.differentiableAt.div_const _;have hf:D1 (fun w=>Complex.log (h₂ w/h₂ 0)) z:=hk.clog ap;exact(Complex.differentiable_exp.differentiableAt.comp z (hf.div_const 2)).differentiableWithinAt
 have e3:D0 ψ W:=differentiableOn_id.mul (cV.const_mul H);have hW:s 0=1:=by simp[s,div_self cQ]
 have ha:ψ 0=0:=by simp[ψ]
 have eq:deriv ψ 0=H:=by
  have hA:D1 s 0:=cV.differentiableAt (Metric.isOpen_ball.mem_nhds (av hw));have ho:HasDerivAt ψ (1*(H*s 0)+0*(H*deriv s 0)) 0:=(bg 0).mul (hA.hasDerivAt.const_mul H);simpa[hW] using ho.deriv
 have bK: ∀z∈W,ψ z^2=h z:=by
  intro z hz;rcases c0 (by simpa[W,dist_zero_right] using hz) with⟨_,ap⟩
  have h3:h₂ z/h₂ 0≠0:=Complex.slitPlane_ne_zero ap;have hn:s z^2=h₂ z/h₂ 0:=by
   dsimp only[s]
   rw[sq,←Complex.exp_add,add_halves,Complex.exp_log h3]
  calc ψ z^2=z^2*(H^2*s z^2):=by dsimp[ψ];ring
    _ = z^2*(h₂ 0*(h₂ z/h₂ 0)):=by rw[a0,hn]
    _ = z^2*h₂ z:=by rw[ci _ cQ]
    _ = h z:=(hl z).symm
 have he:HasStrictDerivAt ψ H 0:=by
  have hj:AnalyticAt C_ ψ 0:=e3.analyticAt (Metric.isOpen_ball.mem_nhds (av hw));simpa[eq] using hj.hasStrictDerivAt
 let L:C_ ≃L[C_] C_:=ContinuousLinearEquiv.unitsEquivAut C_ (Units.mk0 H fv);have ht:HasStrictFDerivAt ψ (L:C_ →L[C_] C_) 0:=by
  refine he.hasStrictFDerivAt.congr_fderiv (aw fun w=>?_)
  simp[L]
 let φ:=ht.toOpenPartialHomeomorph ψ;have e2:(φ:C_→C_)=ψ:=(ht.toOpenPartialHomeomorph_coe:(φ:C_→C_)=ψ);have hm:φ.source∩(U∩W)∈nhds (0:C_):=cL (φ.open_source.mem_nhds ht.mem_toOpenPartialHomeomorph_source)
  (cL (hU.mem_nhds hd) (Metric.isOpen_ball.mem_nhds (av hw)))
 rcases Metric.mem_nhds_iff.1 hm with⟨hI,ev,hb⟩;refine⟨hI/2,dn ev,fun z hz=>(hb (kp (cH ev) hz)).2.1,fun r hr hi=>?_⟩
 have aK:ball (0:C_) r⊆φ.source∩(U∩W):=fun z hz=>hb (aZ hz (hi.trans (half_le_self ev.le)));have B:ball (0:C_) r⊆φ.source:=fun z hz=>(aK hz).1;have ch:ball (0:C_) r⊆W:=fun z hz=>(aK hz).2.2;have d1:IsOpen (φ '' ball (0:C_) r):=φ.isOpen_image_of_subset_source bq B;have hy:(0:C_)∈φ '' ball (0:C_) r:=⟨0,av hr,by rw[e2,ha]⟩
 rcases cS.1 d1 0 hy with⟨η,hu,br⟩;refine⟨(η/2)^2,kd (dn hu),fun δ e1 hP=>?_⟩
 obtain ⟨ζ,M⟩:=gC δ;have cP:ζ≠0:=fun h0=>by rw[←M,h0] at e1;simp at e1
 have O: ‖ζ‖<η:=by
  have hv: ‖ζ‖^2≤(η/2)^2:=by rwa[←gv,M]
  have hQ: ‖ζ‖≤η/2:=le_of_sq_le_sq hv (dn hu).le;exact bc hQ (cH hu)
 rcases br (by simpa[Metric.mem_ball,dist_zero_right] using O) with⟨ag,cw,l⟩
 rcases br (by simpa[Metric.mem_ball,dist_zero_right] using O) with⟨_,_,_⟩
 have gn: -ζ∈φ '' ball (0:C_) r:=br (by simpa[Metric.mem_ball,dist_zero_right] using O)
 rcases gn with⟨af,bn,G⟩
 rw[e2] at l G
 have bp:ag≠af:=by
  intro heq
  rw[heq,G] at l
  apply cP
  have:(2:C_)*ζ=0:=by linear_combination -l
  exact(ca.1 this).resolve_left bL
 have d3:ag≠0:=by rintro rfl;rw[ha] at l;exact cP l.symm
 have d2:af≠0:=by rintro rfl;rw[ha] at G;exact cP (neg_eq_zero.1 G.symm)
 refine⟨ag,af,bp,d3,d2,iF fun z=>?_⟩
 simp only[bB,Set.mem_insert_iff,dw]
 constructor
 · rintro⟨h4,hM⟩;have ab:z∈ball (0:C_) r:=by rwa[aH,ac]
   have hv:ψ z^2=ζ^2:=by rw[bK z (ch ab),hM,M]
   rcases sq_eq_sq_iff_eq_or_eq_neg.1 hv with h1|h2
   · left
     exact φ.injOn (B ab) (B cw) (by rw[e2,h1,l])
   · right
     exact φ.injOn (B ab) (B bn) (by rw[e2,h2,G])
 · rintro(rfl|rfl)
   · exact⟨by simpa[Metric.mem_ball,dist_zero_right] using cw,
      by rw[←bK z (ch cw),l,M]⟩
   · exact⟨by simpa[Metric.mem_ball,dist_zero_right] using bn,
      by rw[←bK z (ch bn),G,neg_sq,M]⟩
private lemma fj{G:C_×C_→C_}{U:Set (C_×C_)} (hU:IsOpen U) (hd:((0:C_),(0:C_))∈U) (hG:D0 G U) (hz:G (0,0)=0) (hy:deriv (fun s:C_=>G (0,s)) 0≠0): ∃(bK ch br:R_) (σ:C_×C_→C_),0<bK∧0<ch∧0<br∧ball (0:C_) bK×ˢball (0:C_) ch⊆U∧D0 σ (ball (0:C_) bK×ˢball (0:C_) br)∧σ (0,0)=0∧(∀t δ:C_,‖t‖<bK→ ‖δ‖<br→ ‖σ (t,δ)‖<ch∧G (t,σ (t,δ))=δ)∧(∀t s δ:C_,‖t‖<bK→ ‖s‖<ch→ ‖δ‖<br→(G (t,s)=δ↔s=σ (t,δ))):=by
 have c0:ContDiffOn C_ (2:ℕ) G U:=cI 2 hU hG;have gn:HasStrictFDerivAt G (fderiv C_ G (0,0)) (0,0):=(c0.contDiffAt (hU.mem_nhds hd)).hasStrictFDerivAt (by norm_num)
 let a:C_:=fderiv C_ G (0,0) (1,0);let b:C_:=fderiv C_ G (0,0) (0,1);have hb:b=deriv (fun s:C_=>G (0,s)) 0:=by
  have hl:HasDerivAt (fun s:C_=>G (0,s)) (fderiv C_ G (0,0) (0,1)) 0:=by
   have hp:HasDerivAt (fun s:C_=>((0:C_),s)) (0,1) 0:=(cz (0:C_) (0:C_)).prodMk (bg 0);exact gn.hasFDerivAt.comp_hasDerivAt 0 hp
  exact hl.deriv.symm
 have da:b≠0:=hb▸hy;have af: ∀p:C_×C_,fderiv C_ G (0,0) p=a*p.1+b*p.2:=by
  intro p;have hp:p=p.1•((1:C_),(0:C_))+p.2•((0:C_),(1:C_)):=by ext<;>simp
  conv_lhs=>rw[hp]
  rw[aC,aO,aO]
  simp[a,b,smul_eq_mul,mul_comm]
 let Ψ:C_×C_→C_×C_:=fun p=>(p.1,G p);let Lfun:(C_×C_) →L[C_] (C_×C_):=Q2.prod (fderiv C_ G (0,0));let Linv:(C_×C_) →L[C_] (C_×C_):=Q2.prod
  (b⁻¹•(Q3-a•Q2))
 let L:(C_×C_) ≃L[C_] (C_×C_):=equivOfInverse Lfun Linv
  (fun p=>by
   ext
   · rfl
   · simp only[Linv,Lfun,ContinuousLinearMap.prod_apply,ContinuousLinearMap.coe_fst',dY,i3,ContinuousLinearMap.coe_snd',af,ay]
     field_simp[da];ring)
  (fun q=>by
   ext
   · rfl
   · simp only[Linv,Lfun,ContinuousLinearMap.prod_apply,ContinuousLinearMap.coe_fst',dY,i3,ContinuousLinearMap.coe_snd',af,ay]
     calc a*q.1+b*(b⁻¹*(q.2-a*q.1))
         = a*q.1+(q.2-a*q.1):=by rw[iH da]
       _ = q.2:=by ring)
 have cw:HasStrictFDerivAt Ψ (L:(C_×C_) →L[C_] (C_×C_)) (0,0):=Q2.hasStrictFDerivAt.prodMk gn;let φ:=cw.toOpenPartialHomeomorph Ψ;have bn:(φ:C_×C_→C_×C_)=Ψ:=(cw.toOpenPartialHomeomorph_coe:(φ:C_×C_→C_×C_)=Ψ);have fv:φ (0,0)=(0,0):=by simp[bn,Ψ,hz]
 have db: ∀ᶠ p in nhds ((0:C_),(0:C_)),fderiv C_ G p (0,1)≠0:=by
  have hc:ContinuousAt (fun p=>fderiv C_ G p (0,1)) (0,0):=by
   have h1:ContDiffOn C_ 1 (fun p=>fderiv C_ G p) U:=c0.fderiv_of_isOpen hU (by norm_num)
   exact((ContinuousLinearMap.apply C_ C_ ((0:C_),(1:C_))).continuous.comp_continuousOn h1.continuousOn).continuousAt (hU.mem_nhds hd)
  exact hc.eventually_ne da
 have hx:(φ.source∩U)∩{p|fderiv C_ G p (0,1)≠0}∈nhds ((0:C_),(0:C_)):=cL
  (cL (φ.open_source.mem_nhds cw.mem_toOpenPartialHomeomorph_source) (hU.mem_nhds hd))
  db
 rcases Metric.mem_nhds_iff.1 hx with⟨ch,d2,eq⟩;let B₀:Set (C_×C_):=ball (0:C_) ch×ˢball (0:C_) ch;have aK:B₀⊆(φ.source∩U)∩{p|fderiv C_ G p (0,1)≠0}:=by
  rintro⟨t,s⟩ ⟨ht,hs⟩;apply eq
  rw[aH,Prod.dist_eq]
  exact max_lt ht hs
 have B:B₀⊆φ.source∩U:=fun p hp=>(aK hp).1;have l:B₀⊆φ.source:=fun p hp=>(B hp).1;have cV:IsOpen (φ '' B₀):=φ.isOpen_image_of_subset_source (Metric.isOpen_ball.prod bq) l;have hk:((0:C_),(0:C_))∈φ '' B₀:=⟨(0,0),⟨av d2,av d2⟩,fv⟩;have cQ: ∀q∈φ '' B₀,D1 φ.symm q:=by
  intro q hq;rcases hq with⟨p,a0,rfl⟩;have d1:p∈φ.source:=l a0;have hn:p∈U:=(B a0).2;have hA:HasStrictFDerivAt G (fderiv C_ G p) p:=(c0.contDiffAt (hU.mem_nhds hn)).hasStrictFDerivAt (by norm_num)
  have hm:HasStrictFDerivAt Ψ
   (Q2.prod (fderiv C_ G p)) p:=Q2.hasStrictFDerivAt.prodMk hA
  let bp:C_:=fderiv C_ G p (0,1);let ap:C_:=fderiv C_ G p (1,0);have ab: ∀v:C_×C_,fderiv C_ G p v=ap*v.1+bp*v.2:=by
   intro v;have hv:v=v.1•((1:C_),(0:C_))+v.2•((0:C_),(1:C_)):=by ext<;>simp
   conv_lhs=>rw[hv]
   rw[aC,aO,aO];simp[ap,bp,smul_eq_mul,mul_comm]
  have d3:bp≠0:=(aK a0).2;let Minv:(C_×C_) →L[C_] (C_×C_):=Q2.prod
   (bp⁻¹•(Q3-ap•Q2))
  let M:(C_×C_) ≃L[C_] (C_×C_):=equivOfInverse
   (Q2.prod (fderiv C_ G p)) Minv
   (fun v=>by
    ext
    · rfl
    · simp only[Minv,ContinuousLinearMap.prod_apply,ContinuousLinearMap.coe_fst',dY,i3,ContinuousLinearMap.coe_snd',ab,ay]
      field_simp[d3];ring)
   (fun v=>by
    ext
    · rfl
    · simp only[Minv,ContinuousLinearMap.prod_apply,ContinuousLinearMap.coe_fst',dY,i3,ContinuousLinearMap.coe_snd',ab,ay]
      rw[iH d3];ring)
  have he:HasStrictFDerivAt Ψ (M:(C_×C_) →L[C_] (C_×C_)) p:=hm;have e2:D3 φ (M:(C_×C_) →L[C_] (C_×C_)) (φ.symm (φ p)):=by rw[φ.left_inv d1,bn];exact he.hasFDerivAt
  have cP:D3 φ.symm (M.symm:(C_×C_) →L[C_] (C_×C_)) (φ p):=φ.hasFDerivAt_symm (φ.map_source d1) (f':=M) e2;exact cP.differentiableAt
 rcases cS.1 cV (0,0) hk with⟨η,hw,eR⟩;let bK:R_:=min ch η;have hr:0<bK:=cW d2 hw;let W:Set (C_×C_):=ball (0:C_) bK×ˢball (0:C_) η;have O:W⊆φ '' B₀:=by
  rintro⟨t,δ⟩ ⟨ht,ev⟩;apply eR
  rw[aH,Prod.dist_eq]
  exact max_lt (aZ ht (aL _ _)) ev
 let σ:C_×C_→C_:=fun q=>(φ.symm q).2;have ha: ∀q∈W,(φ.symm q).1=q.1:=by
  intro q hq;rcases O hq with⟨p,a0,rfl⟩
  rw[φ.left_inv (l a0),bn]
 refine⟨bK,ch,η,σ,hr,d2,hw,fun p hp=>(B ⟨aH.2 (aZ (aH.1 hp.1) (az _ _)),hp.2⟩).2,fun q hq=>((cQ q (O hq)).snd).differentiableWithinAt,?_,?_,?_⟩
 · have:φ.symm (0,0)=(0,0):=by simpa[fv] using φ.left_inv cw.mem_toOpenPartialHomeomorph_source
   simp[σ,this]
 · intro t δ ht ev;have hi:(t,δ)∈W:=⟨by simpa[dist_zero_right] using ht,
    by simpa[dist_zero_right] using ev⟩
   rcases O hi with⟨p,a0,ag⟩;have I:φ.symm (t,δ)=p:=by exact(Jy φ.symm ag.symm).trans (φ.left_inv (l a0))
   have H:Ψ p=(t,δ):=bn▸ag;have hf:p.1=t:=Jy Prod.fst H;have e1:p.2=σ (t,δ):=by simp[σ,I]
   refine⟨by rw[←e1];simpa[dist_zero_right] using a0.2,?_⟩
   have e3:p=(t,σ (t,δ)):=h8 hf e1
   rw[←e3]
   exact Jy Prod.snd H
 · intro t s δ ht hs ev;have hi:(t,δ)∈W:=⟨by simpa[dist_zero_right] using ht,
    by simpa[dist_zero_right] using ev⟩
   have a0:(t,s)∈B₀:=⟨aH.2 (by rw[ac];exact aZ ht (az _ _)),aH.2 (by rwa[ac])⟩
   constructor
   · intro hu;have hh:φ (t,s)=(t,δ):=by rw[bn];exact h8 rfl hu
     have:=Jy (fun x=>(φ.symm x).2) hh
     rwa[φ.left_inv (l a0)] at this
   · rintro rfl;rcases O hi with⟨p,ho,ag⟩;have I:φ.symm (t,δ)=p:=by exact(Jy φ.symm ag.symm).trans (φ.left_inv (l ho))
     have H:Ψ p=(t,δ):=bn▸ag;have hf:p.1=t:=Jy Prod.fst H;have e1:p.2=σ (t,δ):=by simp[σ,I]
     have hj:p=(t,σ (t,δ)):=h8 hf e1
     rw[←hj]
     exact Jy Prod.snd H
private lemma f3(z:C_): ‖z‖^2=z.re^2+z.im^2:=by rw[Complex.sq_norm,e5];ring
private def aM{m:ℕ}(z w:Fin m→C_):R_:= ∑i:Fin m,((z i).re*(w i).re+(z i).im*(w i).im)
private lemma gL{m:ℕ}(z:Fin m→C_):aM z z=euclidNormSq z:=by
 unfold aM euclidNormSq;refine aJ rfl fun i _=>by rw[f3];ring
private lemma ji{m:ℕ}(z w:Fin m→C_) :
 |aM z w|≤(m:R_)* ‖z‖* ‖w‖:=by
 unfold aM
 calc |∑i:Fin m,((z i).re*(w i).re+(z i).im*(w i).im)|
    ≤ ∑i:Fin m,|(z i).re*(w i).re+(z i).im*(w i).im|:=Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑_i:Fin m,‖z‖* ‖w‖:=by
       refine Finset.sum_le_sum fun i _=>?_
       have h1: ‖z i‖≤ ‖z‖:=ba z i
       have h2: ‖w i‖≤ ‖w‖:=ba w i
       have l:|(z i).re*(w i).re+(z i).im*(w i).im|≤ ‖z i‖* ‖w i‖:=by
         have:=Complex.abs_re_le_norm (z i*starRingEnd C_ (w i))
         simpa[Complex.mul_re] using this
       exact l.trans (fu h1 h2 (a5 _) (a5 _))
   _ = (m:R_)* ‖z‖* ‖w‖:=by simp[mul_assoc]
private lemma fS{m:ℕ}(a b c:Fin m→C_):aM (a+b) c=aM a c+aM b c:=by
 simp only[aM,ce,jE,j7,←cU]
 refine aJ rfl fun i _=>by ring
private lemma dD{m:ℕ}(a b c:Fin m→C_):aM a (b+c)=aM a b+aM a c:=by
 simp only[aM,ce,jE,j7,←cU]
 refine aJ rfl fun i _=>by ring
private lemma iU{m:ℕ}(α β:R_)(u:C_)(hu: ‖u‖=1)(v:Fin m→C_):aM ((α:C_)•(u•v)) ((β:C_)•(u•v))=α*β*euclidNormSq v:=by
 unfold aM euclidNormSq;have l:u.re^2+u.im^2=1:=by have:=f3 u;rw[hu,one_pow] at this;exact this.symm
 rw[c_]
 refine aJ rfl fun i _=>?_
 rw[f3]
 simp only[bf,ay,gX,Complex.mul_im,kl,km,bH,ck,b4,sq]
 calc α*(u.re*(v i).re-u.im*(v i).im)*(β*(u.re*(v i).re-u.im*(v i).im))+α*(u.re*(v i).im+u.im*(v i).re)*(β*(u.re*(v i).im+u.im*(v i).re))
     = α*β*(u.re^2+u.im^2)*((v i).re*(v i).re+(v i).im*(v i).im):=by ring
   _ = α*β*((v i).re*(v i).re+(v i).im*(v i).im):=by rw[l,b3]
private lemma io{m:ℕ}{g:R_→(Fin m→C_)}{g':Fin m→C_}{s:R_} (hg: ∀i,HasDerivAt (fun x=>g x i) (g' i) s):HasDerivAt (fun x=>euclidNormSq (g x)) (2*aM (g s) g') s:=by
 unfold euclidNormSq aM
 rw[c_]
 have l: ∀i:Fin m,HasDerivAt (fun x=> ‖g x i‖^2)
  (2*((g s i).re*(g' i).re+(g s i).im*(g' i).im)) s:=by
  intro i;have G:HasDerivAt (fun x=>(g x i).re) (g' i).re s:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hg i);have H:HasDerivAt (fun x=>(g x i).im) (g' i).im s:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hg i);have B:(fun x=> ‖g x i‖^2)=fun x=>(g x i).re^2+(g x i).im^2:=by ext x;exact f3 (g x i)
  rw[B]
  exact((G.pow 2).add (H.pow 2)).congr_deriv (by push_cast;ring)
 exact HasDerivAt.fun_sum fun i _=>l i
private lemma dQ{m:ℕ}(a b:Fin m→C_): √(euclidNormSq (a+b))≤ √(euclidNormSq a)+ √(euclidNormSq b):=by
 have ha:0≤euclidNormSq a:=fN fun i _=>i2 _;have hb:0≤euclidNormSq b:=fN fun i _=>i2 _;have ab:0≤euclidNormSq (a+b):=fN fun i _=>i2 _;refine le_of_sq_le_sq ?_ (add_nonneg (jQ _) (jQ _))
 rw[Real.sq_sqrt ab,add_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
 have I:euclidNormSq (a+b)=euclidNormSq a+2*aM a b+euclidNormSq b:=by
  rw[←gL,fS,dD,dD,gL,gL]
  have G:aM b a=aM a b:=by unfold aM;refine aJ rfl fun i _=>by ring
  rw[G];ring
 rw[I]
 suffices hcs:aM a b≤ √(euclidNormSq a)* √(euclidNormSq b) by
  linarith
 by_cases l:aM a b≤0
 · exact l.trans (by positivity)
 · have B:0<aM a b:=lt_of_not_ge l;refine le_of_sq_le_sq ?_ (by positivity)
   rw[mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
   have H:(∑i:Fin m,((a i).re*(b i).re+(a i).im*(b i).im))^2≤(∑i:Fin m,‖a i‖^2)*(∑i:Fin m,‖b i‖^2):=by
    calc (∑i:Fin m,((a i).re*(b i).re+(a i).im*(b i).im))^2
       ≤ (∑i:Fin m,‖a i‖* ‖b i‖)^2:=by
          have O: ∑i:Fin m,((a i).re*(b i).re+(a i).im*(b i).im)≤ ∑i:Fin m,‖a i‖* ‖b i‖:=Finset.sum_le_sum fun i _=>by
            have:=Complex.abs_re_le_norm (a i*starRingEnd C_ (b i))
            exact(le_abs_self _).trans (by simpa[Complex.mul_re] using this)
          have af:0≤ ∑i:Fin m,‖a i‖* ‖b i‖:=fN fun i _=>by positivity
          have M:0< ∑i:Fin m,((a i).re*(b i).re+(a i).im*(b i).im):=B
          exact sq_le_sq' (by linarith) O
      _ ≤ (∑i:Fin m,‖a i‖^2)*(∑i:Fin m,‖b i‖^2):=Finset.sum_mul_sq_le_sq_mul_sq univ (fun i=> ‖a i‖) (fun i=> ‖b i‖)
   exact H
private lemma dW{m:ℕ}(z:Fin m→C_): √(euclidNormSq z)≤ √(m:R_)* ‖z‖:=by
 rw[←jr (a5 z),←Real.sqrt_mul (Nat.cast_nonneg m)]
 refine Real.sqrt_le_sqrt ?_
 calc ∑i:Fin m,‖z i‖^2
    ≤ ∑_i:Fin m,‖z‖^2:=Finset.sum_le_sum fun i _=>eO (a5 _) (ba z i) 2
   _ = (m:R_)* ‖z‖^2:=by simp
private lemma iZ{c G l B H:R_}(hc:0≤c)(M:0≤l)(I:0≤B)(hx:G≤l)(hy:B≤H):c*G*B≤c*l*H:=fu (aA hx hc) hy I (gZ hc M)
private lemma iM{m k:ℕ}(hk:k=1∨k=2)(p₀ l I G B ab p q:Fin m→C_)(s nv M d a C₀ C₁:R_)(O:0<s)(br:s≤1)(cQ:0≤nv)(H:0<M)(gn:0≤d)(hh:d≤1)(cP:0<a) (cw:C₀=((m:R_)+1)*(4*M*(nv+4*M)+2*nv*M)) (ch:C₁=((m:R_)+1)*M*(6*nv+12*M)) (hf:p=(p₀+l)+I) (hj:q=(G+B)+ab) (ev:a*s^(2*k-1)≤aM p₀ G) (a0: ‖p₀‖≤s^k*nv) (ap: ‖l‖≤s^(k+1)*M) (aK: ‖I‖≤M*d) (bp: ‖G‖≤2*s^(k-1)*nv) (ag: ‖B‖≤s^k*(4*M)) (bn: ‖ab‖≤M*d) (fv:C₀*s^(2*k)≤(a/2)*s^(2*k-1)) (eq:C₁*d≤(a/4)*s^(2*k-1)):0<2*aM p q:=by
 have af: ∀x y:Fin m→C_,|aM x y|≤((m:R_)+1)* ‖x‖* ‖y‖:=fun x y=>(ji x y).trans (aW
  (aW (by linarith) (a5 x)) (a5 y))
 have da:|aM p₀ B+aM l G+aM l B|≤C₀*s^(2*k):=by
  have e1:|aM p₀ B|≤((m:R_)+1)*(4*M*nv)*s^(2*k):=by
   have cV:s^k*s^k=s^(2*k):=by rw[two_mul,pow_add]
   calc |aM p₀ B|≤((m:R_)+1)* ‖p₀‖* ‖B‖:=af _ _
     _ ≤ ((m:R_)+1)*(s^k*nv)*(s^k*(4*M)):=iZ (Nat.cast_add_one_pos m).le
           (gZ (eP O.le _) cQ) (a5 _) a0 ag
     _ = ((m:R_)+1)*(4*M*nv)*(s^k*s^k):=by ring
     _ = ((m:R_)+1)*(4*M*nv)*s^(2*k):=by rw[cV]
  have e2:|aM l G|≤((m:R_)+1)*(2*nv*M)*s^(2*k):=by
   have ha:s^(k+1)*s^(k-1)=s^(2*k):=by
    rcases hk with rfl|rfl
    · simp
    · norm_num;ring
   calc |aM l G|≤((m:R_)+1)* ‖l‖* ‖G‖:=af _ _
     _ ≤ ((m:R_)+1)*(s^(k+1)*M)*(2*s^(k-1)*nv):=iZ (Nat.cast_add_one_pos m).le
           (gZ (eP O.le _) H.le) (a5 _) ap bp
     _ = ((m:R_)+1)*(2*nv*M)*(s^(k+1)*s^(k-1)):=by ring
     _ = ((m:R_)+1)*(2*nv*M)*s^(2*k):=by rw[ha]
  have e3:|aM l B|≤((m:R_)+1)*(4*M*(4*M))*s^(2*k):=by
   have c0:s^(k+1)*s^k≤s^(2*k):=by
    have cV:s^(k+1)*s^k=s^(2*k)*s:=by rw[gj,two_mul,pow_add];ring
    rw[cV]
    exact mul_le_of_le_one_right (eP O.le _) br
   calc |aM l B|≤((m:R_)+1)* ‖l‖* ‖B‖:=af _ _
     _ ≤ ((m:R_)+1)*(s^(k+1)*M)*(s^k*(4*M)):=iZ (Nat.cast_add_one_pos m).le
           (gZ (eP O.le _) H.le) (a5 _) ap ag
     _ = ((m:R_)+1)*(M*(4*M))*(s^(k+1)*s^k):=by ring
     _ ≤ ((m:R_)+1)*(4*M*(4*M))*s^(2*k):=fu (aA (by nlinarith) (by positivity))
           c0 (by positivity) (by positivity)
  refine((abs_add_le _ _).trans (eB ((abs_add_le _ _).trans (eB e1 e2)) e3)).trans_eq ?_
  rw[cw];ring
 have db:|aM (p₀+l) ab+aM I (G+B)+aM I ab|≤C₁*d:=by
  have bK: ∀j:ℕ,s^j≤1:=fun j=>pow_le_one₀ O.le br;have hc: ‖p₀+l‖≤nv+M:=(fR _ _).trans ((eB
   (a0.trans (aW (bK _) cQ))
   (ap.trans (aW (bK _) H.le))).trans_eq (by ring))
  have hb: ‖G+B‖≤2*nv+4*M:=(fR _ _).trans ((eB
   (bp.trans (aW (aA (bK _) zero_le_two) cQ))
   (ag.trans (aW (bK _) (by positivity)))).trans_eq (by ring))
  have d1:|aM (p₀+l) ab|≤((m:R_)+1)*(nv+M)*(M*d):=(af _ _).trans (iZ (Nat.cast_add_one_pos m).le
   (add_nonneg cQ H.le) (a5 _) hc bn)
  have d2:|aM I (G+B)|≤((m:R_)+1)*(M*d)*(2*nv+4*M):=(af _ _).trans (iZ (Nat.cast_add_one_pos m).le
   (gZ H.le gn) (a5 _) aK hb)
  have d3:|aM I ab|≤((m:R_)+1)*(M*1)*(M*d):=(af _ _).trans (iZ (Nat.cast_add_one_pos m).le
   (gZ H.le en) (a5 _)
   (aK.trans (aA hh H.le)) bn)
  calc |aM (p₀+l) ab+aM I (G+B)+aM I ab|
     ≤ ((m:R_)+1)*(nv+M)*(M*d)+((m:R_)+1)*(M*d)*(2*nv+4*M)+((m:R_)+1)*(M*1)*(M*d):=(abs_add_le _ _).trans (eB ((abs_add_le _ _).trans (eB d1 d2)) d3)
    _ = ((m:R_)+1)*M*(3*nv+6*M)*d:=by ring
    _ ≤ C₁*d:=aW (ch.symm▸aA (by linarith) (gZ (Nat.cast_add_one_pos m).le H.le))
        gn
 have hd:aM p q=aM p₀ G+(aM p₀ B+aM l G+aM l B)+(aM (p₀+l) ab+aM I (G+B)+aM I ab):=by rw[hf,hj,fS,dD (p₀+l),dD I,fS p₀ l (G+B),dD p₀,dD l];ring
 have hi:=(abs_le.1 da).1;have he:=(abs_le.1 db).1;have eR:0<a*s^(2*k-1):=mul_pos cP (pow_pos O _);linarith
private lemma fK{m:ℕ}{F:C_×C_→(Fin m→C_)}{U:Set (C_×C_)} (hU:IsOpen U) (lC:((0:C_),(0:C_))∈U) (hF:D0 F U) (k:ℕ) (hk:k=1∨k=2) (G:Fin m→C_) (k6:G≠0) (k7: ∃A:C_→(Fin m→C_),(∀ᶠ t in nhds (0:C_),D1 A t∧F (t,0)=(t^k)•A t)∧A 0=G): ∃(B ε₀:R_),0<B∧0<ε₀∧(∀t:C_,‖t‖≤B→((t,(0:C_))∈U))∧ ∀ε:R_,0<ε→ε≤ε₀→ ∃δ₀:R_,0<δ₀∧(∀t δ:C_,‖t‖≤B→ ‖δ‖≤δ₀→(t,δ)∈U)∧ ∀δ:C_,‖δ‖≤δ₀→(euclidNormSq (F (0,δ))≤ε^2)∧(∀t:C_,‖t‖=B→ε^2<euclidNormSq (F (t,δ)))∧(∀t:C_,‖t‖≤B→euclidNormSq (F (t,δ))≤ε^2→ ∀s∈I1,‖(s:C_)*t‖≤B∧euclidNormSq (F ((s:C_)*t,δ))≤ε^2):=by
 obtain ⟨A,k8,lp⟩:=k7;have bp:0<euclidNormSq G:=by
  have: ∃i,G i≠0:=Function.ne_iff.1 k6;rcases this with⟨lr,k9⟩;exact aZ (kd (dy.2 k9)) (e4 (fun j _=>i2 ‖G j‖) (a1 lr))
 let a:R_:=euclidNormSq G;let sa:R_:= √a;have bK:0<sa:=Real.sqrt_pos.2 bp;have ls:sa^2=a:=Real.sq_sqrt bp.le;let A₁:C_→(Fin m→C_):=fun t=>fun i=>dslope (fun w=>A w i) 0 t;rcases bb.1 k8 with⟨hz,kK,ev⟩;have kA:D0 A (ball 0 hz):=fun t ht=>(ev (by simpa[dist_zero_right] using ht)).1.differentiableWithinAt
 have cw: ∀i:Fin m,D0 (fun t=>A₁ t i) (ball 0 hz):=by
  intro i;have hi:D0 (fun w=>A w i) (ball 0 hz):=fun w hw=>(differentiableAt_pi.1 (kA.differentiableAt
   (Metric.isOpen_ball.mem_nhds hw)) i).differentiableWithinAt
  exact(co (Metric.isOpen_ball.mem_nhds (av kK))).2 hi
 have kE: ∀t:C_,A t=G+t•A₁ t:=by
  intro t;ext i
  by_cases ht:t=0
  · simp[ht,lp]
  · have:A₁ t i=(A t i-A 0 i)/t:=by simp[A₁,dslope_of_ne _ ht,slope_def_field]
    simp only[ce,bf,ay,this,lp,ci _ ht]
    ring
 let Ft:C_×C_→(Fin m→C_):=fun p=>fderiv C_ F p (1,0);have kJ:ContDiffOn C_ (2:ℕ) F U:=cI 2 hU hF;have d3:D0 Ft U:=by
  have h1:ContDiffOn C_ 1 (fun p=>fderiv C_ F p) U:=kJ.fderiv_of_isOpen hU (by norm_num)
  exact((ContinuousLinearMap.apply C_ (Fin m→C_) ((1:C_),(0:C_))).contDiff.comp_contDiffOn h1).differentiableOn dN
 rcases cS.1 hU (0,0) lC with⟨lo,kZ,h3⟩;let l:R_:=min (min (hz/2) (lo/2)) 1;have d2:0<l:=cW (cW (dn kK) (dn kZ)) jN;let K:Set (C_×C_):=closedBall (0:C_) l×ˢclosedBall (0:C_) l;have c0:K⊆U:=by
  rintro⟨t,δ⟩ ⟨ht,bn⟩;apply h3
  rw[aH,Prod.dist_eq]
  have h1:l<lo:=bc ((az _ _).trans (aL _ _))
   (cH kZ)
  exact max_lt (bc ht h1) (bc bn h1)
 have e1:IsCompact K:=(dL 0 l).prod (dL 0 l);have he:closedBall (0:C_) l⊆ball (0:C_) hz:=fun t ht=>aH.2 (bc (bZ.1 ht)
  (bc ((az _ _).trans (az _ _)) (cH kK)))
 have hq:D6 A₁ (closedBall 0 l):=continuousOn_pi.2 fun i=>(cw i).continuousOn.mono he;let A₁':C_→(Fin m→C_):=fun t i=>deriv (fun w=>A₁ w i) t;have hh:D6 A₁' (closedBall 0 l):=by
  refine continuousOn_pi.2 fun i=>?_
  have hc:ContDiffOn C_ (1:ℕ) (fun w=>A₁ w i) (ball 0 hz):=(cw i).contDiffOn bq;exact(hc.continuousOn_deriv_of_isOpen bq le_rfl).mono he
 obtain ⟨MA₁,kT⟩:=(dL (0:C_) l).exists_bound_of_continuousOn hq;obtain ⟨MA₁',kG⟩:=(dL (0:C_) l).exists_bound_of_continuousOn hh;have hQ:D6 (fun p=>fderiv C_ F p) K:=(kJ.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono c0
 have hC:D6 (fun p=>fderiv C_ Ft p) K:=((cI 1 hU d3).continuousOn_fderiv_of_isOpen hU le_rfl).mono c0;obtain ⟨MF,lz⟩:=e1.exists_bound_of_continuousOn hQ;obtain ⟨MFt,lq⟩:=e1.exists_bound_of_continuousOn hC;obtain ⟨M,lv,fv⟩: ∃M:R_,1≤M∧M=max 1 (max (max MA₁ MA₁') (max MF MFt)):=⟨_,dO _ _,rfl⟩;have e3:0<M:=aZ jN lv;have br: ∀t,‖t‖≤l→ ‖A₁ t‖≤M:=fun t ht=>(kT t (by simpa[dist_zero_right] using ht)).trans
  (fv.symm▸((dO _ _).trans ((dO _ _).trans (dV _ _))))
 have hy: ∀t,‖t‖≤l→ ‖A₁' t‖≤M:=fun t ht=>(kG t (by simpa[dist_zero_right] using ht)).trans
  (fv.symm▸((dV _ _).trans ((dO _ _).trans (dV _ _))))
 have kv: ∀t δ:C_,‖t‖≤l→ ‖δ‖≤l→ ‖F (t,δ)-F (t,0)‖≤M* ‖δ‖:=by
  intro t δ ht bn;let g:C_→(Fin m→C_):=fun w=>F (t,w);have gn: ∀w∈closedBall (0:C_) l,D1 g w:=fun w hw=>(hF.differentiableAt (hU.mem_nhds (c0 ⟨by simpa[dist_zero_right] using ht,hw⟩))).comp w
   ((dp t).prodMk differentiableAt_id)
  have eq: ∀w∈closedBall (0:C_) l,‖fderiv C_ g w‖≤M:=by
   intro w hw;have hl:fderiv C_ g w=(fderiv C_ F (t,w)).comp ((inr C_ C_ C_)):=by
    have h1:D3 (fun z:C_=>(t,z)) (inr C_ C_ C_) w:=(b2 t w).prodMk (b0 w);exact((hF.differentiableAt (hU.mem_nhds (c0 ⟨by simpa[dist_zero_right] using ht,hw⟩))).hasFDerivAt.comp w h1).fderiv
   rw[hl]
   have kI: ‖(inr C_ C_ C_:C_ →L[C_] C_×C_)‖≤1:=hY _ en fun z=>by simp
   have k3: ‖fderiv C_ F (t,w)‖≤M:=(lz (t,w) ⟨by simpa[dist_zero_right] using ht,hw⟩).trans
    (fv.symm▸((dO _ _).trans ((dV _ _).trans (dV _ _))))
   calc ‖(fderiv C_ F (t,w)).comp (inr C_ C_ C_)‖
      ≤ ‖fderiv C_ F (t,w)‖* ‖(inr C_ C_ C_:C_ →L[C_] C_×C_)‖:=ContinuousLinearMap.opNorm_comp_le _ _
     _ ≤ M*1:=fu k3 kI (a5 _) e3.le
     _ = M:=b3 M
  have ku:=(convex_closedBall (0:C_) l).norm_image_sub_le_of_norm_fderiv_le
   (s:=closedBall (0:C_) l) (f:=g)
   gn eq
   (c7 d2.le) (by simpa[dist_zero_right] using bn)
  simpa[g] using ku
 have lc: ∀t δ:C_,‖t‖≤l→ ‖δ‖≤l→ ‖Ft (t,δ)-Ft (t,0)‖≤M* ‖δ‖:=by
  intro t δ ht bn;let g:C_→(Fin m→C_):=fun w=>Ft (t,w);have gn: ∀w∈closedBall (0:C_) l,D1 g w:=fun w hw=>(d3.differentiableAt (hU.mem_nhds
   (c0 ⟨by simpa[dist_zero_right] using ht,hw⟩))).comp w
   ((dp t).prodMk differentiableAt_id)
  have eq: ∀w∈closedBall (0:C_) l,‖fderiv C_ g w‖≤M:=by
   intro w hw;have hl:fderiv C_ g w=(fderiv C_ Ft (t,w)).comp (inr C_ C_ C_):=by
    have h1:D3 (fun z:C_=>(t,z)) (inr C_ C_ C_) w:=(b2 t w).prodMk (b0 w);exact((d3.differentiableAt (hU.mem_nhds (c0 ⟨by simpa[dist_zero_right] using ht,hw⟩))).hasFDerivAt.comp w h1).fderiv
   rw[hl]
   have kI: ‖(inr C_ C_ C_:C_ →L[C_] C_×C_)‖≤1:=hY _ en fun z=>by simp
   have li: ‖fderiv C_ Ft (t,w)‖≤M:=(lq (t,w) ⟨by simpa[dist_zero_right] using ht,hw⟩).trans
    (fv.symm▸((dV _ _).trans ((dV _ _).trans (dV _ _))))
   calc ‖(fderiv C_ Ft (t,w)).comp (inr C_ C_ C_)‖
      ≤ ‖fderiv C_ Ft (t,w)‖* ‖(inr C_ C_ C_:C_ →L[C_] C_×C_)‖:=ContinuousLinearMap.opNorm_comp_le _ _
     _ ≤ M*1:=fu li kI (a5 _) e3.le
     _ = M:=b3 M
  have ku:=(convex_closedBall (0:C_) l).norm_image_sub_le_of_norm_fderiv_le
   (s:=closedBall (0:C_) l) (f:=g)
   gn eq
   (c7 d2.le) (by simpa[dist_zero_right] using bn)
  simpa[g] using ku
 have e2:l≤1:=aL _ _;have cP: ∀t:C_,‖t‖≤l→F (t,0)=(t^k)•G+(t^(k+1))•A₁ t:=by
  intro t ht;have hH:t∈ball (0:C_) hz:=he (by simpa[dist_zero_right] using ht)
  rw[(ev (by simpa[dist_zero_right] using hH)).2,kE t,smul_add,gz,gj]
 have hj: ∀t:C_,‖t‖≤l→Ft (t,0)=((k:C_)*t^(k-1))•G+(t^k)•(((k+1:ℕ):C_)•A₁ t+t•A₁' t):=by
  intro t ht;have h1:HasDerivAt (fun w:C_=>F (w,0)) (Ft (t,0)) t:=by
   have hp:HasDerivAt (fun w:C_=>(w,(0:C_))) (1,0) t:=(bg t).prodMk (cz t 0);exact(hF.differentiableAt (hU.mem_nhds (c0 ⟨by simpa[dist_zero_right] using ht,c7 d2.le⟩))).hasFDerivAt.comp_hasDerivAt t hp
  have hH:t∈ball (0:C_) hz:=he (by simpa[dist_zero_right] using ht)
  have lG: ∀ᶠ w in nhds t,F (w,0)=(w^k)•G+(w^(k+1))•A₁ w:=by
   filter_upwards[Metric.isOpen_ball.mem_nhds hH] with w hw
   rw[(ev (by simpa[dist_zero_right] using hw)).2,kE w,smul_add,gz,gj]
  ext i
  have lH:HasDerivAt (fun w=>F (w,0) i) (Ft (t,0) i) t:=((Q0 (φ:=fun _:Fin m=>C_) i).hasFDerivAt.comp_hasDerivAt t h1);have kR:HasDerivAt (fun w=>A₁ w i) (A₁' t i) t:=((cw i).differentiableAt (Metric.isOpen_ball.mem_nhds hH)).hasDerivAt;have lB:HasDerivAt (fun w:C_=>w^k*G i+w^(k+1)*A₁ w i)
   ((k:C_)*t^(k-1)*G i+(((k+1:ℕ):C_)*t^k*A₁ t i+t^(k+1)*A₁' t i)) t:=((hasDerivAt_pow k t).mul_const (G i)).add
   (((hasDerivAt_pow (k+1) t).mul kR).congr_deriv (by push_cast;ring))
  have lh: ∀ᶠ w in nhds t,F (w,0) i=w^k*G i+w^(k+1)*A₁ w i:=lG.mono fun w hw=>by simp[hw]
  have heq:=lH.unique (lB.congr_of_eventuallyEq lh)
  rw[heq]
  simp only[ce,bf,ay,gj]
  ring
 let sm:R_:= √(m:R_)+1;have ch:0<sm:=by positivity
 let M₂:R_:=sm*M;have I:0<M₂:=mul_pos ch e3;obtain ⟨C₀,d1,hR⟩: ∃C₀:R_,0<C₀∧C₀=((m:R_)+1)*(4*M*(‖G‖+4*M)+2* ‖G‖*M):=⟨_,by positivity,rfl⟩
 obtain ⟨C₁,da,h4⟩: ∃C₁:R_,0<C₁∧C₁=((m:R_)+1)*M*(6* ‖G‖+12*M):=⟨_,by positivity,rfl⟩
 let B:R_:=min l (min (sa/(4*M₂)) (a/(2*C₀)));have af:0<B:=cW d2 (cW (gI bK (by positivity)) (gI bp (by positivity)))
 have O:B≤l:=az _ _;have kx:B≤1:=O.trans e2;have eR:M₂*B≤sa/4:=by
  have:B≤sa/(4*M₂):=(aL _ _).trans (az _ _)
  have:=aA this I.le
  calc M₂*B≤M₂*(sa/(4*M₂)):=this
    _ = sa/4:=by field_simp[I.ne']
 have hx:C₀*B≤a/2:=by
  have:B≤a/(2*C₀):=(aL _ _).trans (aL _ _)
  calc C₀*B≤C₀*(a/(2*C₀)):=aA this d1.le
    _ = a/2:=by field_simp[d1.ne']
 have lu:0<k:=by rcases hk with rfl|rfl<;>omega
 have kV:(1:R_)≤(k:R_):=by rcases hk with rfl|rfl<;>norm_num
 have kU:(k:R_)≤2:=by rcases hk with rfl|rfl<;>norm_num
 let ε₀:R_:=sa*B^k/4;have hA:0<ε₀:=gI (mul_pos bK (pow_pos af k)) (by norm_num)
 refine⟨B,ε₀,af,hA,fun t ht=>c0 ⟨by simpa[dist_zero_right] using ht.trans O,c7 d2.le⟩,fun ε k4 hB=>?_⟩
 have ky: ∃H:R_,0<H∧H<B∧sa*H^k=ε/2:=by
  rcases hk with rfl|rfl
  · refine⟨ε/(2*sa),gI k4 (by positivity),?_,?_⟩
    · rw[gy (by positivity)]
      simp only[ε₀,pow_one] at hB
      linarith
    · simp;field_simp[bK.ne']
  · let q:R_:=ε/(2*sa);have hd:0<q:=gI k4 (by positivity)
    have lg:q<B^2:=by
     dsimp only[q]
     rw[gy (by positivity)]
     simp only[ε₀] at hB
     linarith
    refine⟨√q,Real.sqrt_pos.2 hd,?_,?_⟩
    · rw[←jr af.le]
      exact Real.sqrt_lt_sqrt hd.le lg
    · rw[Real.sq_sqrt hd.le]
      calc sa*(ε/(2*sa))=(sa*ε)/(2*sa):=(mul_div_assoc _ _ _).symm
        _ = ε/2:=by rw[cj (2:R_) sa,mul_div_mul_left _ _ bK.ne']
 rcases ky with⟨H,ab,hv,kz⟩;let δ₀:R_:=min B (min (ε/(8*M₂)) (a*H^(2*k-1)/(4*C₁)));have hr:0<δ₀:=cW af
  (cW (gI k4 (by positivity))
   (gI (mul_pos bp (pow_pos ab _)) (by positivity)))
 have aK:δ₀≤l:=(az _ _).trans O;have hV:δ₀≤1:=aK.trans e2;have kS:M₂*δ₀≤ε/8:=by
  have:δ₀≤ε/(8*M₂):=(aL _ _).trans (az _ _)
  calc M₂*δ₀≤M₂*(ε/(8*M₂)):=aA this I.le
    _ = ε/8:=by field_simp[I.ne']
 have hm:C₁*δ₀≤a*H^(2*k-1)/4:=by
  have:δ₀≤a*H^(2*k-1)/(4*C₁):=(aL _ _).trans (aL _ _)
  calc C₁*δ₀≤C₁*(a*H^(2*k-1)/(4*C₁)):=aA this da.le
    _ = a*H^(2*k-1)/4:=by field_simp[da.ne']
 have cQ: ∀(z:C_) (w:Fin m→C_),√(euclidNormSq (z•w))= ‖z‖* √(euclidNormSq w):=by
  intro z w;have:euclidNormSq (z•w)= ‖z‖^2*euclidNormSq w:=by simp only[euclidNormSq,bf,ay,ff,mul_pow,←c_]
  rw[this,Real.sqrt_mul (i2 _),jr (a5 _)]
 have hL: ∀t δ:C_,‖t‖≤H→ ‖δ‖≤δ₀→euclidNormSq (F (t,δ))≤ε^2:=by
  intro t δ ht bn;have a0: ‖t‖≤l:=(ht.trans hv.le).trans O;have db: ‖δ‖≤l:=bn.trans aK;have kO:F (t,δ)=((t^k)•G+(t^(k+1))•A₁ t)+(F (t,δ)-F (t,0)):=by rw[←cP t a0];abel
  have lj: √(euclidNormSq (F (t,δ)))≤sa*H^k+M₂*H^(k+1)+M₂*δ₀:=by
   rw[kO]
   refine(dQ _ _).trans (eB ((dQ _ _).trans (eB ?_ ?_)) ?_)
   · rw[cQ,gv]
     have:=eO (a5 t) ht k
     simpa[sa,a,mul_comm] using aW this bK.le
   · rw[cQ,gv]
     have h1: √(euclidNormSq (A₁ t))≤M₂:=(dW _).trans (by
      dsimp[M₂,sm]
      exact fu (by linarith) (br t a0) (a5 _) ch.le)
     calc ‖t‖^(k+1)* √(euclidNormSq (A₁ t))
        ≤ H^(k+1)*M₂:=fu (eO (a5 t) ht _) h1
           (jQ _) (eP ab.le _)
       _ = M₂*H^(k+1):=cj _ _
   · exact(dW _).trans (by
      calc √(m:R_)* ‖F (t,δ)-F (t,0)‖
         ≤ sm*(M* ‖δ‖):=fu (by dsimp[sm];linarith) (kv t δ a0 db)
            (a5 _) ch.le
        _ ≤ M₂*δ₀:=by
            rw[show sm*(M* ‖δ‖)=M₂* ‖δ‖ by dsimp[M₂];ring]
            exact aA bn I.le)
  have lK:M₂*H^(k+1)≤ε/8:=by
   calc M₂*H^(k+1)=(M₂*H)*H^k:=by rw[gj];ring
     _ ≤ (M₂*B)*H^k:=aW
         (aA hv.le I.le) (eP ab.le k)
     _ ≤ (sa/4)*H^k:=aW eR (eP ab.le k)
     _ = (sa*H^k)/4:=by ring
     _ = ε/8:=by rw[kz];ring
  have kP: √(euclidNormSq (F (t,δ)))≤ε:=by linarith
  have k1:0≤euclidNormSq (F (t,δ)):=fN fun i _=>i2 _
  calc euclidNormSq (F (t,δ))= √(euclidNormSq (F (t,δ)))^2:=(Real.sq_sqrt k1).symm
    _ ≤ ε^2:=eO (jQ _) kP 2
 have k5: ∀t δ:C_,‖t‖=B→ ‖δ‖≤δ₀→ε^2<euclidNormSq (F (t,δ)):=by
  intro t δ ht bn;have a0: ‖t‖≤l:=ht.le.trans O;have db: ‖δ‖≤l:=bn.trans aK;have kt:(t^k)•G=F (t,δ)+(-((t^(k+1))•A₁ t)+ -(F (t,δ)-F (t,0))):=by
   have lx:=cP t a0
   calc (t^k)•G=F (t,0)+ -((t^(k+1))•A₁ t):=by rw[lx];abel
     _ = F (t,δ)+(-((t^(k+1))•A₁ t)+ -(F (t,δ)-F (t,0))):=by abel
  have ha: ∀w:Fin m→C_,euclidNormSq (-w)=euclidNormSq w:=fun w=>by simp[euclidNormSq]
  have lj:sa*B^k≤ √(euclidNormSq (F (t,δ)))+(M₂*B^(k+1)+M₂*δ₀):=by
   have h0: √(euclidNormSq ((t^k)•G))=sa*B^k:=by rw[cQ,gv,ht,cj]
   rw[←h0,kt]
   refine(dQ _ _).trans (eB le_rfl ((dQ _ _).trans (eB ?_ ?_)))
   · rw[ha,cQ,gv,ht]
     refine(aA ?_ (eP af.le _)).trans_eq (cj _ _)
     exact(dW _).trans (by
      dsimp[M₂,sm]
      exact fu (by linarith) (br t a0) (a5 _) ch.le)
   · rw[ha]
     exact(dW _).trans (by
      calc √(m:R_)* ‖F (t,δ)-F (t,0)‖
         ≤ sm*(M* ‖δ‖):=fu (by dsimp[sm];linarith) (kv t δ a0 db)
            (a5 _) ch.le
        _ ≤ M₂*δ₀:=by
            rw[show sm*(M* ‖δ‖)=M₂* ‖δ‖ by dsimp[M₂];ring]
            exact aA bn I.le)
  have ly:M₂*B^(k+1)≤sa*B^k/4:=by
   calc M₂*B^(k+1)=(M₂*B)*B^k:=by rw[gj];ring
     _ ≤ (sa/4)*B^k:=aW eR (eP af.le k)
     _ = sa*B^k/4:=by ring
  have lD:ε< √(euclidNormSq (F (t,δ))):=by
   have:ε≤sa*B^k/4:=hB;linarith
  have k1:0≤euclidNormSq (F (t,δ)):=fN fun i _=>i2 _
  calc ε^2< √(euclidNormSq (F (t,δ)))^2:=sq_lt_sq' (by linarith) lD
    _ = euclidNormSq (F (t,δ)):=Real.sq_sqrt k1
 have k2: ∀(u δ:C_),‖u‖=1→ ‖δ‖≤δ₀→StrictMonoOn (fun s:R_=>euclidNormSq (F ((s:C_)*u,δ))) (Icc H B):=by
  intro u δ hu bn;have db: ‖δ‖≤l:=bn.trans aK;have lm: ∀s∈Icc H B,HasDerivAt (fun x:R_=>euclidNormSq (F ((x:C_)*u,δ)))
   (2*aM (F ((s:C_)*u,δ)) (u•Ft ((s:C_)*u,δ))) s:=by
   intro s hs;have ag:0<s:=aZ ab hs.1;have ap: ‖(s:C_)*u‖≤l:=by
    rw[ff,hu,b3,aX,dt,bG ag]
    exact hs.2.trans O
   have lF:HasDerivAt (fun z:C_=>F (z,δ)) (Ft ((s:C_)*u,δ)) ((s:C_)*u):=by
    have hp:HasDerivAt (fun z:C_=>(z,δ)) (1,0) ((s:C_)*u):=(bg ((s:C_)*u)).prodMk (cz ((s:C_)*u) δ);exact(hF.differentiableAt (hU.mem_nhds (c0 ⟨by simpa[dist_zero_right] using ap,
     by simpa[dist_zero_right] using db⟩))).hasFDerivAt.comp_hasDerivAt _ hp
   have ll:HasDerivAt (fun x:R_=>(x:C_)*u) u s:=(Complex.ofRealCLM.hasDerivAt.mul_const u).congr_deriv (gJ u);have lb:HasDerivAt (fun x:R_=>F ((x:C_)*u,δ))
    (u•Ft ((s:C_)*u,δ)) s:=HasDerivAt.scomp (g₁:=fun z=>F (z,δ)) s lF ll
   exact io fun i=>((Qa (R:=R_) (φ:=fun _:Fin m=>C_) i).hasFDerivAt.comp_hasDerivAt s lb)
  have kW: ∀s∈Icc H B,0<2*aM (F ((s:C_)*u,δ)) (u•Ft ((s:C_)*u,δ)):=by
   intro s hs;have ag:0<s:=aZ ab hs.1;have hD:s≤1:=hs.2.trans kx;let t:C_:=(s:C_)*u;have ap: ‖t‖=s:=by rw[show t=(s:C_)*u from rfl,ff,hu,b3,aX,dt,bG ag]
   have a0: ‖t‖≤l:=ap.le.trans (hs.2.trans O);let p₀:Fin m→C_:=(t^k)•G;let hn:Fin m→C_:=(t^(k+1))•A₁ t;let hI:Fin m→C_:=F (t,δ)-F (t,0);let cV:Fin m→C_:=u•(((k:C_)*t^(k-1))•G);let hb:Fin m→C_:=u•((t^k)•(((k+1:ℕ):C_)•A₁ t+t•A₁' t));let ho:Fin m→C_:=u•(Ft (t,δ)-Ft (t,0));have k3:F (t,δ)=(p₀+hn)+hI:=by dsimp[p₀,hn,hI];rw[←cP t a0];abel
   have lJ:u•Ft (t,δ)=(cV+hb)+ho:=by
    have h1:Ft (t,0)=((k:C_)*t^(k-1))•G+(t^k)•(((k+1:ℕ):C_)•A₁ t+t•A₁' t):=hj t a0;have h2:u•Ft (t,0)=cV+hb:=by rw[h1,smul_add]
    calc u•Ft (t,δ)=u•(Ft (t,0)+(Ft (t,δ)-Ft (t,0))):=by rw[gh]
      _ = (cV+hb)+ho:=by rw[smul_add,h2]
   have lf:aM p₀ cV=(k:R_)*s^(2*k-1)*a:=by
    have la:p₀=((s^k:R_):C_)•((u^k)•G):=by
     ext i;simp only[p₀,t,bf,ay,mul_pow,Complex.ofReal_pow]
     ring
    have k0:cV=(((k:R_)*s^(k-1):R_):C_)•((u^k)•G):=by
     have lA:u*u^(k-1)=u^k:=by rcases hk with rfl|rfl<;>simp[sq]
     ext i;simp only[cV,t,bf,ay,mul_pow,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
     calc u*((k:C_)*((s:C_)^(k-1)*u^(k-1))*G i)
         = (k:C_)*(s:C_)^(k-1)*((u*u^(k-1))*G i):=by ring
       _ = (k:C_)*(s:C_)^(k-1)*(u^k*G i):=by rw[lA]
    have hN: ‖u^k‖=1:=by rw[gv,hu,one_pow]
    rw[la,k0,iU _ _ _ hN]
    have k_:s^k*((k:R_)*s^(k-1))=(k:R_)*s^(2*k-1):=by
     rcases hk with rfl|rfl
     · simp
     · norm_num;ring
    rw[k_]
   have kD: ‖p₀‖≤s^k* ‖G‖:=by simp[p₀,norm_smul,ap]
   have kN: ‖hn‖≤s^(k+1)*M:=by
    simp only[hn,cM,gv,ap]
    exact aA (br t a0) (eP ag.le _)
   have kw: ‖hI‖≤M* ‖δ‖:=kv t δ a0 db;have kB: ‖cV‖≤2*s^(k-1)* ‖G‖:=by
    simp only[cV,cM,hu,gJ,ff,gv,ap,el]
    exact aW (aW kU (eP ag.le _)) (a5 _)
   have kL: ‖hb‖≤s^k*(4*M):=by
    simp only[hb,cM,hu,gJ,gv,ap]
    refine aA ?_ (eP ag.le _)
    have lE:((k+1:ℕ):R_)≤3:=by rcases hk with rfl|rfl<;>norm_num
    calc ‖((k+1:ℕ):C_)•A₁ t+t•A₁' t‖
       ≤ ‖((k+1:ℕ):C_)•A₁ t‖+ ‖t•A₁' t‖:=fR _ _
      _ = ((k+1:ℕ):R_)* ‖A₁ t‖+s* ‖A₁' t‖:=by rw[cM,cM,ap,el]
      _ ≤ 3*M+1*M:=eB
          (fu lE (br t a0) (a5 _) (by norm_num))
          (fu hD (hy t a0) (a5 _) en)
      _ = 4*M:=by ring
   have kH: ‖ho‖≤M* ‖δ‖:=by simp only[ho,cM,hu,gJ];exact lc t δ a0 db
   have hM:a*s^(2*k-1)≤aM p₀ cV:=by
    rw[lf]
    have:=aW kV
     (gZ (eP ag.le (2*k-1)) bp.le)
    linarith
   have hW:C₀*s^(2*k)≤(a/2)*s^(2*k-1):=by
    have lw:2*k=(2*k-1)+1:=by omega
    calc C₀*s^(2*k)=(C₀*s)*s^(2*k-1):=by
          conv_lhs=>rw[lw,gj]
          ring
      _ ≤ (C₀*B)*s^(2*k-1):=aW
          (aA hs.2 d1.le) (eP ag.le _)
      _ ≤ (a/2)*s^(2*k-1):=aW hx (eP ag.le _)
   have i0:C₁* ‖δ‖≤(a/4)*s^(2*k-1):=by
    calc C₁* ‖δ‖≤C₁*δ₀:=aA bn da.le
      _ ≤ a*H^(2*k-1)/4:=hm
      _ ≤ (a/4)*s^(2*k-1):=by
          have:=aA (eO ab.le hs.1 (2*k-1))
            (div_nonneg bp.le (by norm_num:(0:R_)≤4))
          linarith
   exact iM hk p₀ hn hI cV hb ho (F (t,δ)) (u•Ft (t,δ)) s ‖G‖ M ‖δ‖ a C₀ C₁ ag hD (a5 G) e3 (a5 δ) (bn.trans hV) bp hR h4 k3 lJ hM kD kN kw kB kL kH hW i0
  have ld:D6 (fun s:R_=>euclidNormSq (F ((s:C_)*u,δ)))
   (Icc H B):=fun s hs=>(lm s hs).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc H B) ld fun s hs=>?_
  have ln:s∈Icc H B:=interior_subset hs
  rw[(lm s ln).deriv]
  exact kW s ln
 refine⟨δ₀,hr,fun t δ ht bn=>c0 ⟨by simpa[dist_zero_right] using ht.trans O,
  by simpa[dist_zero_right] using bn.trans aK⟩,fun δ bn=>⟨hL 0 δ (by simp[ab.le]) bn,fun t ht=>k5 t δ ht bn,?_⟩⟩
 intro t ht kC s hs;have hP: ‖(s:C_)*t‖≤B:=by
  rw[ff,aX,dt,ke hs.1]
  exact(mul_le_of_le_one_left (a5 t) hs.2).trans ht
 refine⟨hP,?_⟩
 by_cases hG: ‖(s:C_)*t‖≤H
 · exact hL ((s:C_)*t) δ hG bn
 · have kX:H< ‖(s:C_)*t‖:=lt_of_not_ge hG;have hf:0< ‖t‖:=by
    by_contra h0;have lI:t=0:=norm_eq_zero.1 (dM (not_lt.1 h0) (a5 _));simp[lI] at kX;linarith
   let u:C_:=((‖t‖:C_))⁻¹*t;have hu: ‖u‖=1:=by simp[u,Complex.norm_real,inv_mul_cancel₀ hf.ne']
   have kF:((‖t‖:C_))*u=t:=by dsimp[u];rw[←bF,jM (by exact_mod_cast hf.ne'),gJ]
   have kQ:(((s* ‖t‖:R_):C_))*u=(s:C_)*t:=by push_cast;rw[bF,kF]
   have lk:s* ‖t‖= ‖(s:C_)*t‖:=by rw[ff,aX,dt,ke hs.1]
   rcases eq_or_lt_of_le hs.2 with rfl|hslt
   · simpa using kC
   · have kY:s* ‖t‖< ‖t‖:=mul_lt_of_lt_one_left hf hslt;have h1:s* ‖t‖∈Icc H B:=⟨by linarith,by linarith⟩
     have h2: ‖t‖∈Icc H B:=⟨by linarith,ht⟩;have kM:=k2 u δ hu bn h1 h2 kY;dsimp only at kM
     rw[kQ,kF] at kM
     exact kM.le.trans kC
private lemma gm{E F:Type}[L2 E][L3 E][L4 E][L2 F][L3 F][CompleteSpace F]{U:Set E}{f:E→F}{x:E}(hU:IsOpen U)(hf:D0 f U)(hx:x∈U):HasStrictFDerivAt f (fderiv C_ f x) x:=((cI 1 hU hf).contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt dN
private lemma aF{N:ℕ} (P:MV (Fin N) C_):Continuous fun z:Fin N→C_=>MvPolynomial.eval z P:=by
 induction P using MvPolynomial.induction_on with
|C a=>simpa using (aq:Continuous fun _:Fin N→C_=>a)
|add p q hp hq=>simp only[aC];exact hp.add hq
|mul_X p i hp=>simp only[ak,bI];exact hp.mul (ai i)
private lemma dR{N:ℕ} (P:MV (Fin N) C_):D2 fun z:Fin N→C_=>MvPolynomial.eval z P:=by
 induction P using MvPolynomial.induction_on with
|C a=>simp
|add p q hp hq=>simp only[aC];exact hp.add hq
|mul_X p i hp=>simp only[ak,bI];exact hp.mul (aR i)
open MvPolynomial (C eval) in
private lemma dG: ∀{N:ℕ} (P:MV (Fin N) C_),(∀z:Fin N→C_,eval z P=0)→P=0
|0,P,h=>by
  have hC:P=C (eval 0 P):=by
   obtain ⟨a,rfl⟩:=(MvPolynomial.isEmptyAlgEquiv C_ (Fin 0)).symm.surjective P;simp
  rw[hC,h 0,bm]
|N+1,P,h=>by
  let e:=MvPolynomial.finSuccEquiv C_ N;suffices he:e P=0 from e.injective (he.trans (bm e).symm)
  refine Polynomial.ext fun d=>?_
  rw[d7]
  refine dG ((e P).coeff d) fun z=>?_
  let q:P_:=Polynomial.map (eval z) (e P);have hq: ∀w:C_,q.eval w=0:=by
   intro w
   have:=MvPolynomial.eval_eq_eval_mv_eval' z w P
   rw[h (Fin.cons w z)] at this
   simpa[q,e] using this.symm
  have l:q=0:=by
   by_contra B;obtain ⟨N,hN⟩:=Set.Infinite.exists_notMem_finset (Set.infinite_univ:(Set.univ:Set C_).Infinite) q.roots.toFinset;exact hN.2 (cG.2 ((Polynomial.mem_roots B).2 (hq N)))
  have hc:=Jy (fun r:P_=>r.coeff d) l;simpa[q] using hc
private def aD(m:ℕ)(p:Fin m→C_):V1 (Fin m→C_) m where
 dom:=Set.univ
 cod:=Set.univ
 toFun:=fun w=>w-p
 invFun:=fun z=>z+p
 isOpen_dom:=bJ
 isOpen_cod:=bJ
 mapsTo:=fun _ _=>aS _
 inv_mapsTo:=fun _ _=>aS _
 left_inv:=fun w _=>b_ w p
 right_inv:=fun z _=>em z p
 continuousOn_toFun:=(continuous_id.sub aq).continuousOn
 continuousOn_invFun:=(continuous_id.add aq).continuousOn
private def cb(m:ℕ):V1 (Fin m→C_) m:=aD m 0
open MvPolynomial (X eval) in
private def ae(m:ℕ):V0 (Fin m→C_) m where
 t2:=inferInstance
 nonempty:=⟨0⟩
 isZariskiClosed:=IsAffineAlgSet
 zariskiClosed_empty:=⟨{1},by ext z;simp⟩
 zariskiClosed_univ:=⟨∅,by ext z;simp⟩
 zariskiClosed_union:=by
  rintro Z₁ Z₂ ⟨F₁,rfl⟩ ⟨F₂,rfl⟩
  refine⟨{R|∃P∈F₁,∃Q∈F₂,R=P*Q},iF fun z=>?_⟩
  simp only[Set.mem_union,bB]
  constructor
  · rintro(h1|h2) _ ⟨P,hP,Q,hQ,rfl⟩
    · simp[h1 P hP]
    · simp[h2 Q hQ]
  · intro h
    by_cases h1: ∀P∈F₁,eval z P=0
    · exact Or.inl h1
    · right
      rcases not_forall.1 h1 with⟨P,hP⟩
      rw[Classical.not_imp] at hP
      intro Q hQ
      have M:=h (P*Q) ⟨P,hP.1,Q,hQ,rfl⟩
      rw[ak] at M
      exact(ca.1 M).resolve_left hP.2
 zariskiClosed_sInter:=by
  intro G hG
  refine⟨{P|∃Z∈G,∀z∈Z,eval z P=0},iF fun z=>?_⟩
  simp only[Set.mem_sInter,bB]
  constructor
  · intro hz P ⟨Z,H,hPZ⟩
    exact hPZ z (hz Z H)
  · intro hz Z H
    obtain ⟨FZ,rfl⟩:=hG Z H
    intro P aK
    exact hz P ⟨_,H,fun w hw=>hw P aK⟩
 isClosed_of_zariskiClosed:=by
  rintro Z ⟨F,rfl⟩
  have:{z:Fin m→C_|∀P∈F,eval z P=0}=⋂ P∈F,{z|eval z P=0}:=by ext z;simp
  rw[this]
  exact isClosed_biInter fun P _=>d5 (aF P) aq
 zariski_irred:=by
  rintro Z₁ Z₂ ⟨F₁,rfl⟩ ⟨F₂,rfl⟩ hcov
  by_contra l
  rw[jI] at l
  rcases Set.nonempty_compl.2 l.1 with⟨ag,O⟩
  rcases Set.nonempty_compl.2 l.2 with⟨af,ab⟩
  have h1: ∃P∈F₁,eval ag P≠0:=by by_contra hall;apply O;intro P hP;by_contra hne;exact hall ⟨P,hP,hne⟩
  have h2: ∃Q∈F₂,eval af Q≠0:=by by_contra hall;apply ab;intro Q hQ;by_contra hne;exact hall ⟨Q,hQ,hne⟩
  rcases h1 with⟨P,hP,I⟩
  rcases h2 with⟨Q,hQ,B⟩
  have ap: ∀z,eval z (P*Q)=0:=fun z=>by
   rcases hcov (aS z) with h1|h2
   · simp[map_mul,h1 P hP]
   · simp[map_mul,h2 Q hQ]
  rcases ca.1 (dG (P*Q) ap) with rfl|rfl
  · exact I (by simp)
  · exact B (by simp)
 isHolChart:=fun c=>D0 c.toFun c.dom∧D0 c.invFun c.cod
 holChart_around:=fun p=>⟨aD m p,⟨(differentiable_id.sub (aV p)).differentiableOn,(differentiable_id.add (aV p)).differentiableOn⟩,aS p,ds p⟩
 holChart_compat:=by
  rintro c₁ c₂ ⟨_,h1inv⟩ ⟨h2to,_⟩
  refine h2to.comp (h1inv.mono ?_) ?_
  · rintro _ ⟨x,⟨hx1,_⟩,rfl⟩;exact c₁.mapsTo hx1
  · rintro _ ⟨x,⟨hx1,hx2⟩,rfl⟩;rwa[c₁.left_inv x hx1]
 affine_cover:=by
  let a0:AffineChart (Fin m→C_) m :=
   { dom:=Set.univ
     target:=Set.univ
     toFun:=id
     invFun:=id
     isOpen_dom:=bJ
     isAlg_target:=⟨∅,by ext z;simp⟩
     mapsTo:=fun _ _=>aS _
     inv_mapsTo:=fun _ _=>aS _
     left_inv:=fun _ _=>rfl
     right_inv:=fun _ _=>rfl
     continuousOn_toFun:=continuousOn_id
     continuousOn_invFun:=continuousOn_id}
  refine⟨1,fun _=>m,fun _=>a0,by ext z;simp[a0],fun _=>by simp[a0];exact⟨{1},by ext z;simp⟩,fun _ _ z _=>⟨fun j=>X j,fun _=>1,fun _=>by simp,aN fun w _ j=>by simp[a0]⟩,fun Z=>⟨fun hZ _=>⟨Z,hZ,by simp[a0]⟩,fun h=>by obtain ⟨W,hW,heq⟩:=h 0;simp[a0] at heq;rwa[heq]⟩,fun _ c ⟨_,hinv⟩=>hinv.mono (by rintro _ ⟨x,⟨hx,_⟩,rfl⟩;exact c.mapsTo hx)⟩
private lemma cY(m:ℕ)(p:Fin m→C_):(ae m).isHolChart (aD m p):=⟨(differentiable_id.sub (aV p)).differentiableOn,(differentiable_id.add (aV p)).differentiableOn⟩
private lemma d_(m:ℕ):(ae m).isHolChart (cb m):=cY m 0
private lemma cZ{m:ℕ}{c:V1 (Fin m→C_) m} (hc:(ae m).isHolChart c) {p:Fin m→C_} (hp:p∈c.dom) (v:Fin m→C_):fderiv C_ c.invFun (c.toFun p) (fderiv C_ c.toFun p v)=v:=by
 have H:D1 c.toFun p:=hc.1.differentiableAt (c.isOpen_dom.mem_nhds hp);have B:D1 c.invFun (c.toFun p):=hc.2.differentiableAt (c.isOpen_cod.mem_nhds (c.mapsTo hp));have l:D3 (c.invFun∘c.toFun)
  ((fderiv C_ c.invFun (c.toFun p)).comp (fderiv C_ c.toFun p)) p:=B.hasFDerivAt.comp p H.hasFDerivAt
 have heq:c.invFun∘c.toFun =ᶠ[nhds p] id:=by
  filter_upwards[c.isOpen_dom.mem_nhds hp] with w hw
  exact c.left_inv w hw
 have G:=(l.congr_of_eventuallyEq heq.symm).unique (b0 p);exact Jy (fun L:(Fin m→C_) →L[C_] (Fin m→C_)=>L v) G
private lemma bM{m:ℕ}{c:V1 (Fin m→C_) m} (hc:(ae m).isHolChart c) {p:Fin m→C_} (hp:p∈c.dom) (w:Fin m→C_):fderiv C_ c.toFun p (fderiv C_ c.invFun (c.toFun p) w)=w:=by
 have G:D1 c.toFun p:=hc.1.differentiableAt (c.isOpen_dom.mem_nhds hp);have H:D1 c.invFun (c.toFun p):=hc.2.differentiableAt (c.isOpen_cod.mem_nhds (c.mapsTo hp));have I:c.invFun (c.toFun p)=p:=c.left_inv p hp;have B:D3 c.toFun (fderiv C_ c.toFun p) (c.invFun (c.toFun p)):=by simpa only[I] using G.hasFDerivAt
 have l:D3 (c.toFun∘c.invFun)
  ((fderiv C_ c.toFun p).comp (fderiv C_ c.invFun (c.toFun p))) (c.toFun p):=B.comp (c.toFun p) H.hasFDerivAt
 have heq:c.toFun∘c.invFun =ᶠ[nhds (c.toFun p)] id:=by
  filter_upwards[c.isOpen_cod.mem_nhds (c.mapsTo hp)] with z hz
  exact c.right_inv z hz
 have M:=(l.congr_of_eventuallyEq heq.symm).unique (b0 (c.toFun p));exact Jy (fun L:(Fin m→C_) →L[C_] (Fin m→C_)=>L w) M
private def iV {m:ℕ}{c:V1 (Fin m→C_) m} (hc:(ae m).isHolChart c) {p:Fin m→C_} (hp:p∈c.dom):(Fin m→C_) ≃L[C_] (Fin m→C_):=equivOfInverse (fderiv C_ c.toFun p) (fderiv C_ c.invFun (c.toFun p)) (cZ hc hp) (bM hc hp)
private lemma bS{m:ℕ}(z ξ:Fin m→C_)(i:Fin m):cotPair z ξ (castAdd m i)=z i:=fO i
private lemma cN{m:ℕ}{α:Type*}(f g:Fin m→α)(i:Fin m):addCases (m:=m) (n:=m) (motive:=fun _=>α) f g (Fin.addNat i m)=g i:=by
 have heq:Fin.addNat i m=natAdd m i:=cA (Nat.add_comm _ _)
 rw[heq];exact eN i
private lemma fC{m:ℕ}(z ξ:Fin m→C_)(i:Fin m):cotPair z ξ (natAdd m i)=ξ i:=eN i
private lemma iW{m:ℕ} (q:Fin (m+m)→C_):cotPair (fun i=>q (castAdd m i)) (fun i=>q (natAdd m i))=q:=by
 ext k
 refine addCases (fun i=>bS _ _ i) (fun i=>fC _ _ i) k
private lemma fZ{m:ℕ}{E:Type*}[L2 E][L3 E] {f g:E→(Fin m→C_)}{U:Set E} (hf:D0 f U) (hg:D0 g U):DifferentiableOn C_ (fun x=>cotPair (f x) (g x)) U:=by
 rw[cn]
 intro k;refine addCases (fun i=>by simpa[cotPair,cN] using (cn.1 hf i)) (fun i=>by simpa[cotPair,cN] using (cn.1 hg i)) k
private lemma f0{m:ℕ} (L:(Fin m→C_) →L[C_] (Fin m→C_)) (v:Fin m→C_):L v= ∑j:Fin m,v j•L (Pi.single j 1):=by
 conv_lhs=>rw[show v= ∑j:Fin m,v j•Pi.single j (1:C_) by
  ext k;simp[Pi.single_apply]]
 rw[eF]
 exact aJ rfl fun j _=>aO L _ _
open MvPolynomial (X eval) in
private def aa:CotangentBundleData (ae 2) (ae (2+2)) where
 proj:=fun q i=>q (castAdd 2 i)
 zeroSec:=fun z=>cotPair z 0
 fiberSmul:=fun a q=>cotPair (fun i=>q (castAdd 2 i)) (fun i=>a*q (natAdd 2 i))
 covector:=fun c q j=> ∑i:Fin 2,q (natAdd 2 i)*fderiv C_ c.invFun (c.toFun (fun k=>q (castAdd 2 k))) (Pi.single j 1) i
 proj_zeroSec:=fun p=>funext fun i=>bS p 0 i
 proj_fiberSmul:=fun _ _=>funext fun i=>bS _ _ i
 fiberSmul_one:=fun q=>by simp_rw[gJ];exact iW q
 fiberSmul_mul:=fun a b q=>by
  ext k
  refine addCases (fun i=>by simp[cotPair]) (fun i=>by simp[cotPair,cN,mul_assoc]) k
 fiberSmul_zero:=fun q=>by
  ext k
  refine addCases (fun i=>by simp[cotPair]) (fun i=>by simp[cotPair,cN]) k
 continuous_proj:=eY fun i=>ai (castAdd 2 i)
 continuous_zeroSec:=eY fun k=>addCases (fun i=>by simpa[bS] using ai i) (fun i=>by simpa[cotPair,cN] using aq) k
 zariski_proj:=by
  rintro Z ⟨F,rfl⟩
  let ch:MV (Fin 2) C_ →ₐ[C_] A4:=MvPolynomial.rename (castAdd 2)
  refine⟨ch '' F,iF fun q=>?_⟩
  simp only[gf,bB,i9,forall_exists_index,and_imp,fw,ch,MvPolynomial.eval_rename]
  rfl
 zariski_zeroSec:=by
  rintro Z ⟨F,rfl⟩
  let H:MV (Fin (2+2)) C_ →ₐ[C_] A2:=aeval (addCases X (fun _=>0))
  refine⟨H '' F,iF fun z=>?_⟩
  have cw: ∀P,eval z (H P)=eval (cotPair z 0) P:=by
   intro P
   induction P using MvPolynomial.induction_on with
  |C a=>simp[H]
  |add p q hp hq=>simp[map_add,hp,hq]
  |mul_X p k hp =>
    simp only[ak,hp,H,ax,bI]
    exact Jy (_* ·) (addCases (fun i=>by simp[cotPair]) (fun i=>by simp[cotPair,cN]) k)
  simp only[gf,bB,i9,forall_exists_index,and_imp,fw,cw]
 zariski_fiberSmul:=by
  rintro a Z _ ⟨F,rfl⟩
  let H:MV (Fin (2+2)) C_ →ₐ[C_] A4:=aeval (addCases
   (fun i=>X (castAdd 2 i))
   (fun i=>MvPolynomial.C a*X (natAdd 2 i)))
  refine⟨H '' F,iF fun q=>?_⟩
  have cw: ∀P,eval q (H P)=eval (cotPair (fun i=>q (castAdd 2 i))
   (fun i=>a*q (natAdd 2 i))) P:=by
   intro P
   induction P using MvPolynomial.induction_on with
  |C b=>simp[H]
  |add p r hp hr=>simp[map_add,hp,hr]
  |mul_X p k hp =>
    simp only[ak,hp,H,ax,bI]
    refine Jy (_* ·) (addCases (fun i=>by simp[cotPair]) (fun i=>by simp[cotPair,cN]) k)
  simp only[gf,bB,i9,forall_exists_index,and_imp,fw,cw]
 covector_zeroSec:=fun _ _ _ _=>funext fun _=>by
  simp[cotPair,addCases]
 covector_fiberSmul:=fun _ _ a q _=>funext fun j=>by
  simp only[bS,fC,bf,ay,c_,bF]
 cotChart:=by
  intro c hc
  let proj:E4→E2:=fun q i=>q (castAdd 2 i)
  let bn:E4→E2:=fun q j=> ∑i:Fin 2,q (natAdd 2 i)*fderiv C_ c.invFun (c.toFun (proj q)) (Pi.single j 1) i
  let G:E4→E2:=fun w i=> ∑j:Fin 2,w (natAdd 2 j)*fderiv C_ c.toFun (c.invFun (proj w)) (Pi.single i 1) j
  let af:Set E4:=proj ⁻¹' c.dom
  let ap:Set E4:={w|proj w∈c.cod}
  let ab:E4→E4:=fun q=>cotPair (c.toFun (proj q)) (bn q)
  let B:E4→E4:=fun w=>cotPair (c.invFun (proj w)) (G w)
  have l:D2 proj:=differentiable_pi.2 fun i=>aR (castAdd 2 i)
  have ag:D0 (fun z=>fderiv C_ c.invFun z) c.cod:=((cI 2 c.isOpen_cod hc.2).fderiv_of_isOpen c.isOpen_cod
   (by norm_num)).differentiableOn dN
  have a0:D0 (fun p=>fderiv C_ c.toFun p) c.dom:=((cI 2 c.isOpen_dom hc.1).fderiv_of_isOpen c.isOpen_dom
   (by norm_num)).differentiableOn dN
  have M:D0 ab af:=by
   have O:D0 (fun q=>c.toFun (proj q)) af:=hc.1.comp l.differentiableOn (fun _ h=>h)
   refine fZ O (cn.2 fun j=>?_)
   refine DifferentiableOn.fun_sum fun i _=>((aR (natAdd 2 i)).differentiableOn).mul ?_
   have h1:D0 (fun q=>fderiv C_ c.invFun (c.toFun (proj q))) af:=ag.comp O (fun _ hq=>c.mapsTo hq)
   have hL:D2
    (fun A:E2 →L[C_] E2=>A (Pi.single j 1) i):=((Q0 (φ:=fun _:Fin 2=>C_) i).comp
    (ContinuousLinearMap.apply C_ E2 (Pi.single j 1))).differentiable
   exact hL.comp_differentiableOn h1
  have I:D0 B ap:=by
   have O:D0 (fun w=>c.invFun (proj w)) ap:=hc.2.comp l.differentiableOn (fun _ h=>h)
   refine fZ O (cn.2 fun i=>?_)
   refine DifferentiableOn.fun_sum fun j _=>((aR (natAdd 2 j)).differentiableOn).mul ?_
   have h1:D0 (fun w=>fderiv C_ c.toFun (c.invFun (proj w))) ap:=a0.comp O (fun _ hw=>c.inv_mapsTo hw)
   have hL:D2
    (fun A:E2 →L[C_] E2=>A (Pi.single i 1) j):=((Q0 (φ:=fun _:Fin 2=>C_) j).comp
    (ContinuousLinearMap.apply C_ E2 (Pi.single i 1))).differentiable
   exact hL.comp_differentiableOn h1
  have cQ: ∀q∈af,B (ab q)=q:=by
   intro q hq
   have hp:proj q∈c.dom:=hq
   ext k
   refine addCases (fun i=>?_) (fun i=>?_) k
   · simp only[B,ab,bS]
     have:proj (cotPair (c.toFun (proj q)) (bn q))=c.toFun (proj q):=funext fun r=>bS _ _ r
     rw[this,c.left_inv (proj q) hp]
   · simp only[B,ab,fC,G,bn]
     have bp:proj (cotPair (c.toFun (proj q)) (bn q))=c.toFun (proj q):=funext fun r=>bS _ _ r
     rw[bp,c.left_inv (proj q) hp]
     simp only[gd,bF]
     rw[Finset.sum_comm]
     have aK: ∀r:Fin 2,(∑j:Fin 2,fderiv C_ c.invFun (c.toFun (proj q)) (Pi.single j 1) r*fderiv C_ c.toFun (proj q) (Pi.single i 1) j)=(Pi.single i (1:C_):E2) r:=by
      intro r
      have da:=Jy (· r) (cZ hc hp (Pi.single i 1))
      rw[f0 (fderiv C_ c.invFun (c.toFun (proj q)))] at da
      simpa[mul_comm] using da
     calc ∑r:Fin 2,∑j:Fin 2,q (natAdd 2 r)*(fderiv C_ c.invFun (c.toFun (proj q)) (Pi.single j 1) r*fderiv C_ c.toFun (proj q) (Pi.single i 1) j)
         = ∑r:Fin 2,q (natAdd 2 r)*(Pi.single i (1:C_):E2) r:=aJ rfl fun r _=>by rw[←c_,aK r]
       _ = q (natAdd 2 i):=by simp[Pi.single_apply]
  have cV: ∀w∈ap,ab (B w)=w:=by
   intro w hw
   have hz:proj w∈c.cod:=hw
   have hp:c.invFun (proj w)∈c.dom:=c.inv_mapsTo hz
   ext k
   refine addCases (fun i=>?_) (fun i=>?_) k
   · simp only[ab,B,bS]
     have bp:proj (cotPair (c.invFun (proj w)) (G w))=c.invFun (proj w):=funext fun r=>bS _ _ r
     rw[bp,c.right_inv (proj w) hz]
   · simp only[ab,B,fC,bn,G]
     have bp:proj (cotPair (c.invFun (proj w)) (G w))=c.invFun (proj w):=funext fun r=>bS _ _ r
     rw[bp,c.right_inv (proj w) hz]
     simp only[gd,bF]
     rw[Finset.sum_comm]
     have aK: ∀j:Fin 2,(∑r:Fin 2,fderiv C_ c.toFun (c.invFun (proj w)) (Pi.single r 1) j*fderiv C_ c.invFun (proj w) (Pi.single i 1) r)=(Pi.single i (1:C_):E2) j:=by
      intro j
      have db:=Jy (· j) (bM hc hp (Pi.single i 1))
      rw[c.right_inv (proj w) hz,f0 (fderiv C_ c.toFun (c.invFun (proj w)))] at db
      simpa[mul_comm] using db
     calc ∑j:Fin 2,∑r:Fin 2,w (natAdd 2 j)*(fderiv C_ c.toFun (c.invFun (proj w)) (Pi.single r 1) j*fderiv C_ c.invFun (proj w) (Pi.single i 1) r)
         = ∑j:Fin 2,w (natAdd 2 j)*(Pi.single i (1:C_):E2) j:=aJ rfl fun j _=>by rw[←c_,aK j]
       _ = w (natAdd 2 i):=by simp[Pi.single_apply]
  let C:V1 E4 (2+2) :=
   { dom:=af
     cod:=ap
     toFun:=ab
     invFun:=B
     isOpen_dom:=c.isOpen_dom.preimage l.continuous
     isOpen_cod:=c.isOpen_cod.preimage l.continuous
     mapsTo:=fun q hq=>by
      change proj (ab q)∈c.cod
      have:proj (ab q)=c.toFun (proj q):=funext fun i=>bS _ _ i
      rw[this];exact c.mapsTo hq
     inv_mapsTo:=fun w hw=>by
      change proj (B w)∈c.dom
      have:proj (B w)=c.invFun (proj w):=funext fun i=>bS _ _ i
      rw[this];exact c.inv_mapsTo hw
     left_inv:=cQ
     right_inv:=cV
     continuousOn_toFun:=M.continuousOn
     continuousOn_invFun:=I.continuousOn}
  exact⟨C,⟨M,I⟩,rfl,rfl,fun _ _=>rfl⟩
 covector_change:=by
  intro c₁ c₂ hc₁ hc₂ q ⟨hq1,hq2⟩ v
  let p:E2:=fun k=>q (castAdd 2 k)
  let w:E2:=fderiv C_ (c₂.toFun∘c₁.invFun) (c₁.toFun p) v
  have br:fderiv C_ c₂.invFun (c₂.toFun p) w=fderiv C_ c₁.invFun (c₁.toFun p) v:=by
   have d3:D1 c₁.invFun (c₁.toFun p):=hc₁.2.differentiableAt (c₁.isOpen_cod.mem_nhds (c₁.mapsTo hq1))
   have eq:D1 c₂.toFun p:=hc₂.1.differentiableAt (c₂.isOpen_dom.mem_nhds hq2)
   have d1:c₁.invFun (c₁.toFun p)=p:=c₁.left_inv p hq1
   have cP:w=fderiv C_ c₂.toFun p (fderiv C_ c₁.invFun (c₁.toFun p) v):=by
    have c0:D3 c₂.toFun (fderiv C_ c₂.toFun p) (c₁.invFun (c₁.toFun p)):=by simpa only[d1] using eq.hasFDerivAt
    have d2:=(c0.comp (c₁.toFun p) d3.hasFDerivAt).fderiv
    simpa[w] using Jy (fun L:E2 →L[C_] E2=>L v) d2
   rw[cP,cZ hc₂ hq2]
  have bK: ∀(c:V1 E2 2) (u:E2),(∑j:Fin 2,(∑i:Fin 2,q (natAdd 2 i)*fderiv C_ c.invFun (c.toFun p) (Pi.single j 1) i)*u j)= ∑i:Fin 2,q (natAdd 2 i)*fderiv C_ c.invFun (c.toFun p) u i:=by
   intro c u
   calc ∑j:Fin 2,(∑i:Fin 2,q (natAdd 2 i)*fderiv C_ c.invFun (c.toFun p) (Pi.single j 1) i)*u j
       = ∑i:Fin 2,q (natAdd 2 i)*(∑j:Fin 2,u j*fderiv C_ c.invFun (c.toFun p) (Pi.single j 1) i):=by
         simp_rw[gd,bF]
         rw[Finset.sum_comm]
         refine aJ rfl fun i _=>by
           rw[←c_]
           exact Jy (q (natAdd 2 i)* ·) (aJ rfl fun j _=>cj _ _)
     _ = ∑i:Fin 2,q (natAdd 2 i)*fderiv C_ c.invFun (c.toFun p) u i:=by
         refine aJ rfl fun i _=>Jy (q (natAdd 2 i)* ·) ?_
         have:=Jy (· i) (f0 (fderiv C_ c.invFun (c.toFun p)) u)
         simpa using this.symm
  change (∑j:Fin 2,_*w j)=_
  rw[bK c₂ w,bK c₁ v,br]
private lemma b8(p:E2)(q:E4):aa.covector (aD 2 p) q=fun j=>q (natAdd 2 j):=by
 ext j
 have l:fderiv C_ (aD 2 p).invFun
  ((aD 2 p).toFun (aa.proj q))=ContinuousLinearMap.id C_ E2:=by
  change fderiv C_ (fun z:E2=>z+p) _ = _;exact((b0 _).add_const p).fderiv
 change (∑i:Fin 2,q (natAdd 2 i)*fderiv C_ (aD 2 p).invFun ((aD 2 p).toFun (aa.proj q)) (Pi.single j 1) i)=_
 rw[l]
 simp[Pi.single_apply]
private lemma bN{m d:ℕ}{S:Set (Fin m→C_)}{z:Fin m→C_} (hS:Vb S d z): ∃b:Fin d→(Fin m→C_),LinearIndependent C_ b∧(span C_ (Set.range b):Set (Fin m→C_))=holTangentSet S z:=by
 rcases hS with⟨hdm,hzS,U,V,ψ,ψInv,hU,hV,hzU,hψz,hmaps,hinv_maps,hlinv,hrinv,hψ_diff,hψInv_diff,hS_iff⟩;have ag:(0:Fin m→C_)∈V:=hψz▸hmaps hzU;have G: ∀v,fderiv C_ ψInv 0 (fderiv C_ ψ z v)=v:=by
  intro v;let c:V1 (Fin m→C_) m:=⟨U,V,ψ,ψInv,hU,hV,hmaps,hinv_maps,hlinv,hrinv,hψ_diff.continuousOn,hψInv_diff.continuousOn⟩;simpa[c,hψz] using cZ (c:=c) ⟨hψ_diff,hψInv_diff⟩ hzU v
 have B: ∀w,fderiv C_ ψ z (fderiv C_ ψInv 0 w)=w:=by
  intro w;let c:V1 (Fin m→C_) m:=⟨U,V,ψ,ψInv,hU,hV,hmaps,hinv_maps,hlinv,hrinv,hψ_diff.continuousOn,hψInv_diff.continuousOn⟩;simpa[c,hψz] using bM (c:=c) ⟨hψ_diff,hψInv_diff⟩ hzU w
 let e:Fin d→Fin m:=fun j=>⟨j.1,aZ j.2 hdm⟩;let b:Fin d→(Fin m→C_):=fun j=>fderiv C_ ψInv 0 (Pi.single (e j) 1);have cP:LinearIndependent C_ b:=by
  rw[bD]
  intro g hg j
  have:=Jy (fun v=>fderiv C_ ψ z v (e j)) hg
  simp only[eF,aO,bm,b,B,i1,bf,ay,d9] at this
  have H:Injective e:=fun _ _ h=>cA (by simpa[e] using Jy Fin.val h)
  simpa[Pi.single_apply,H.eq_iff] using this
 refine⟨b,cP,iF fun v=>?_⟩
 constructor
 · intro hv;have l: ∀i:Fin m,d≤(i:ℕ)→ fderiv C_ ψ z v i=0:=by
    refine Submodule.span_induction (p:=fun x _=> ∀i:Fin m,d≤(i:ℕ)→ fderiv C_ ψ z x i=0) ?_ (fun _ _=>by simp) (fun x y _ _ hx hy i hi=>by simp[hx i hi,hy i hi]) (fun a x _ hx i hi=>by simp[hx i hi]) hv
    rintro _ ⟨j,rfl⟩ i hi;simp only[b,B]
    have aK:i≠e j:=fun h=>by have:=Jy Fin.val h;dsimp[e] at this;omega
    exact Pi.single_eq_of_ne aK 1
   let w:Fin m→C_:=fderiv C_ ψ z v;let γ:C_→(Fin m→C_):=fun t=>ψInv (t•w);have I: ∀ᶠ t:C_ in nhds 0,t•w∈V:=((continuous_id.smul aq).continuousAt).preimage_mem_nhds
    (by simpa using hV.mem_nhds ag)
   refine⟨γ,by simpa[γ,←hψz] using hlinv z hzU,?_,?_,?_⟩
   · filter_upwards[I] with t ht
     refine(hS_iff (ψInv (t•w)) (hinv_maps ht)).2 fun i hi=>?_
     rw[hrinv (t•w) ht,bf];dsimp only[w];rw[l i hi,smul_zero]
   · exact DifferentiableAt.comp (g:=ψInv) (f:=fun t:C_=>t•w) 0 (by simpa using hψInv_diff.differentiableAt (hV.mem_nhds ag))
      (((b0 (0:C_)).smul_const w).differentiableAt)
   · have h1:HasDerivAt (fun t:C_=>t•w) w 0:=by simpa using (bg (0:C_)).smul_const w
     have h2:HasDerivAt γ (fderiv C_ ψInv 0 w) 0:=(by simpa using (hψInv_diff.differentiableAt (hV.mem_nhds ag)).hasFDerivAt :
      D3 ψInv (fderiv C_ ψInv 0) ((0:C_)•w)).comp_hasDerivAt 0 h1
     rw[h2.hasFDerivAt.fderiv]
     simpa[w] using G v
 · rintro⟨γ,M,bK,O,rfl⟩;let v:=fderiv C_ γ 0 1;have l: ∀i:Fin m,d≤(i:ℕ)→ fderiv C_ ψ z v i=0:=by
    intro i hi;have bn: ∀ᶠ t in nhds (0:C_),γ t∈U:=O.continuousAt.preimage_mem_nhds (M.symm▸hU.mem_nhds hzU);have af:(fun t=>ψ (γ t) i) =ᶠ[nhds (0:C_)] fun _=>0:=by
     filter_upwards[bn,bK] with t cw ch
     exact(hS_iff (γ t) cw).1 ch i hi
    have br:D3 ψ (fderiv C_ ψ z) (γ 0):=M.symm▸(hψ_diff.differentiableAt (hU.mem_nhds hzU)).hasFDerivAt;have a0:D3 (fun t=>ψ (γ t) i)
     (((Qa i).comp (fderiv C_ ψ z)).comp (fderiv C_ γ 0)) 0:=((Q0 (φ:=fun _:Fin m=>C_) i).hasFDerivAt.comp 0
     (br.comp 0 O.hasFDerivAt))
    have h0:=(a0.congr_of_eventuallyEq af.symm).unique (b2 (0:C_) 0);simpa[v] using Jy (fun L:C_ →L[C_] C_=>L 1) h0
   have ap:v= ∑j:Fin d,(fderiv C_ ψ z v (e j))•b j:=by
    have hw:fderiv C_ ψ z v= ∑j:Fin d,(fderiv C_ ψ z v (e j))•Pi.single (e j) 1:=by
     ext i
     simp only[i1,bf,ay,dr]
     by_cases ab:(i:ℕ)<d
     · rw[e0 ⟨i.1,ab⟩]
       · simp[e]
       · intro j _ aK;have:i≠e j:=fun h=>aK (cA (Jy Fin.val h).symm);simp[this]
       · intro h;exact False.elim (h (a1 _))
     · rw[l i (not_lt.1 ab)]
       symm
       refine eM fun j _=>?_
       have:i≠e j:=fun h=>ab (by rw[Jy Fin.val h];exact j.2)
       simp[this]
    calc v=fderiv C_ ψInv 0 (fderiv C_ ψ z v):=(G v).symm
      _ = ∑j:Fin d,(fderiv C_ ψ z v (e j))•b j:=by
          calc fderiv C_ ψInv 0 (fderiv C_ ψ z v)
              = fderiv C_ ψInv 0 (∑j:Fin d,(fderiv C_ ψ z v (e j))•Pi.single (e j) 1):=Jy (fderiv C_ ψInv 0) hw
            _ = ∑j:Fin d,(fderiv C_ ψ z v (e j))•b j:=by rw[eF];exact aJ rfl fun j _=>aO _ _ _
   have bp: ∑j:Fin d,(fderiv C_ ψ z v (e j))•b j∈span C_ (Set.range b):=Submodule.sum_mem _ fun j _=>gq _ _ (bt ⟨j,rfl⟩);rwa[←ap] at bp
private lemma fk{m M I:ℕ}{S:Set (Fin m→C_)}{z:Fin m→C_} (h1:Vb S M z) (h2:Vb S I z):M=I:=by
 obtain ⟨af,B,l⟩:=bN h1;obtain ⟨O,G,H⟩:=bN h2;have heq:span C_ (Set.range af)=span C_ (Set.range O):=SetLike.ext' (l.trans H.symm);have ab:=cu B;have ag:=cu G
 rw[heq,ag,Fintype.card_fin,Fintype.card_fin] at ab
 exact ab.symm
private lemma cc{m d:ℕ}{S:Set (Fin m→C_)}{c:V1 (Fin m→C_) m} (hc:(ae m).isHolChart c) {p:Fin m→C_} (hp:p∈c.dom):Vb (c.toFun '' (S∩c.dom)) d (c.toFun p)↔Vb S d p:=by
 constructor
 · rintro⟨hdm,hpS',U,V,ψ,ψInv,hU,hV,hcpU,hψ0,hmaps,hinv_maps,hlinv,hrinv,hψ_d,hψInv_d,hiff⟩;have M:p∈S:=by
    rcases hpS' with⟨q,⟨H,G⟩,hcq⟩;have:q=p:=by rw[←c.left_inv q G,hcq,c.left_inv p hp]
    exact this▸H
   let U':Set (Fin m→C_):=c.dom∩c.toFun ⁻¹' (c.cod∩U);have l:IsOpen U':=c.continuousOn_toFun.isOpen_inter_preimage c.isOpen_dom (c.isOpen_cod.inter hU);let V':Set (Fin m→C_):=V∩ψInv ⁻¹' (c.cod∩U);have B:IsOpen V':=hψInv_d.continuousOn.isOpen_inter_preimage hV (c.isOpen_cod.inter hU);refine⟨hdm,M,U',V',ψ∘c.toFun,c.invFun∘ψInv,l,B,⟨hp,c.mapsTo hp,hcpU⟩,hψ0,fun w hw=>⟨hmaps hw.2.2,by
    change ψInv (ψ (c.toFun w))∈c.cod∩U;rw[hlinv (c.toFun w) hw.2.2];exact hw.2⟩,fun z hz=>⟨c.inv_mapsTo hz.2.1,by
    change c.toFun (c.invFun (ψInv z))∈c.cod∩U;rw[c.right_inv (ψInv z) hz.2.1];exact hz.2⟩,fun w hw=>by simp[hlinv _ hw.2.2,c.left_inv w hw.1],fun z hz=>by simp[c.right_inv _ hz.2.1,hrinv z hz.1],hψ_d.comp (hc.1.mono fun _ h=>h.1) (fun _ h=>h.2.2),hc.2.comp (hψInv_d.mono fun _ h=>h.1) (fun _ h=>h.2.1),fun w hw=>?_⟩
   change w∈_↔ ∀i:Fin m,d≤(i:ℕ)→ψ (c.toFun w) i=0
   rw[←hiff (c.toFun w) hw.2.2]
   exact⟨fun O=>⟨w,⟨O,hw.1⟩,rfl⟩,fun ⟨q,⟨H,G⟩,hcq⟩=>by
    have:q=w:=by rw[←c.left_inv q G,hcq,c.left_inv w hw.1]
    exact this▸H⟩
 · rintro⟨hdm,M,U,V,ψ,ψInv,hU,hV,hpU,hψ0,hmaps,hinv_maps,hlinv,hrinv,hψ_d,hψInv_d,hiff⟩;let U':Set (Fin m→C_):=c.cod∩c.invFun ⁻¹' (c.dom∩U);have l:IsOpen U':=c.continuousOn_invFun.isOpen_inter_preimage c.isOpen_cod (c.isOpen_dom.inter hU);let V':Set (Fin m→C_):=V∩ψInv ⁻¹' (c.dom∩U);have B:IsOpen V':=hψInv_d.continuousOn.isOpen_inter_preimage hV (c.isOpen_dom.inter hU);refine⟨hdm,⟨p,⟨M,hp⟩,rfl⟩,U',V',ψ∘c.invFun,c.toFun∘ψInv,l,B,⟨c.mapsTo hp,by
    change c.invFun (c.toFun p)∈c.dom∩U;rw[c.left_inv p hp];exact⟨hp,hpU⟩⟩,
    by simp[c.left_inv p hp,hψ0],fun z hz=>⟨hmaps hz.2.2,by
     change ψInv (ψ (c.invFun z))∈c.dom∩U;rw[hlinv (c.invFun z) hz.2.2];exact hz.2⟩,fun z hz=>⟨c.mapsTo hz.2.1,by
     change c.invFun (c.toFun (ψInv z))∈c.dom∩U;rw[c.left_inv (ψInv z) hz.2.1];exact hz.2⟩,fun z hz=>by simp[hlinv _ hz.2.2,c.right_inv z hz.1],fun z hz=>by simp[c.left_inv _ hz.2.1,hrinv z hz.1],hψ_d.comp (hc.2.mono fun _ h=>h.1) (fun _ h=>h.2.2),hc.1.comp (hψInv_d.mono fun _ h=>h.1) (fun _ h=>h.2.1),fun z hz=>?_⟩
   dsimp only[Function.comp_apply];rw[←hiff (c.invFun z) hz.2.2]
   exact⟨fun ⟨q,⟨H,G⟩,hcq⟩=>by rw[←hcq,c.left_inv q G];exact H,fun I=>⟨c.invFun z,⟨I,hz.2.1⟩,c.right_inv z hz.1⟩⟩
private lemma dX{m:ℕ}{S:Set (Fin m→C_)}{c:V1 (Fin m→C_) m} (hc:(ae m).isHolChart c) {p:Fin m→C_} (hp:p∈c.dom):holTangentSet (c.toFun '' (S∩c.dom)) (c.toFun p)=fderiv C_ c.toFun p '' holTangentSet S p:=by
 ext w
 constructor
 · rintro⟨γ,B,I,G,rfl⟩;let η:C_→(Fin m→C_):=c.invFun∘γ;have ab: ∀ᶠ t in nhds (0:C_),γ t∈c.cod:=G.continuousAt.preimage_mem_nhds (B.symm▸c.isOpen_cod.mem_nhds (c.mapsTo hp));have M:D3 c.invFun (fderiv C_ c.invFun (c.toFun p)) (γ 0):=B.symm▸(hc.2.differentiableAt (c.isOpen_cod.mem_nhds (c.mapsTo hp))).hasFDerivAt;have l:D3 η ((fderiv C_ c.invFun (c.toFun p)).comp (fderiv C_ γ 0)) 0:=M.comp 0 G.hasFDerivAt;refine⟨fderiv C_ η 0 1,⟨η,by simp[η,B,c.left_inv p hp],?_,l.differentiableAt,rfl⟩,?_⟩
   · filter_upwards[I] with t ⟨q,⟨hqS,hqd⟩,hcq⟩
     simp only[η,Function.comp_apply,←hcq,c.left_inv q hqd]
     exact hqS
   · rw[l.fderiv]
     exact bM hc hp (fderiv C_ γ 0 1)
 · rintro⟨v,⟨γ,B,I,G,rfl⟩,rfl⟩;let η:C_→(Fin m→C_):=c.toFun∘γ;have H: ∀ᶠ t in nhds (0:C_),γ t∈c.dom:=G.continuousAt.preimage_mem_nhds (B.symm▸c.isOpen_dom.mem_nhds hp);have O:D3 c.toFun (fderiv C_ c.toFun p) (γ 0):=B.symm▸(hc.1.differentiableAt (c.isOpen_dom.mem_nhds hp)).hasFDerivAt;have l:D3 η ((fderiv C_ c.toFun p).comp (fderiv C_ γ 0)) 0:=O.comp 0 G.hasFDerivAt;refine⟨η,by simp[η,B],?_,l.differentiableAt,by rw[l.fderiv];rfl⟩
   filter_upwards[I,H] with t ag af
   exact⟨γ t,⟨ag,af⟩,rfl⟩
private lemma aQ{m d:ℕ}{S:Set (Fin m→C_)}{p:Fin m→C_}:p∈regLocus (ae m) S d↔Vb S d p:=by
 constructor
 · rintro⟨_,c,hc,hp,l⟩;exact(cc hc hp).1 l
 · intro l;refine⟨l.2.1,cb m,d_ m,aS p,?_⟩
   exact(cc (d_ m) (aS p)).2 l
private lemma fD{m d:ℕ}{S:Set (Fin m→C_)}{p:Fin m→C_} (hp:Vb S d p): ∀ᶠ q in nhds p,q∈S→Vb S d q:=by
 rcases hp with⟨hdm,_,U,V,ψ,ψInv,hU,hV,hpU,_,hmaps,hinv_maps,hlinv,hrinv,hψ_d,hψInv_d,hiff⟩;filter_upwards[hU.mem_nhds hpU] with q B G
 let V':Set (Fin m→C_):=(fun w=>w+ψ q) ⁻¹' V;refine⟨hdm,G,U,V',fun w=>ψ w - ψ q,fun w=>ψInv (w+ψ q),hU,hV.preimage (continuous_id.add aq),B,ds _,fun w hw=>by change (ψ w - ψ q)+ψ q∈V;rw[b_];exact hmaps hw,fun w hw=>hinv_maps hw,fun w hw=>by dsimp only;rw[b_];exact hlinv w hw,fun w hw=>by dsimp only;rw[hrinv _ hw,em],hψ_d.sub (differentiableOn_const _),hψInv_d.comp ((differentiable_id.add (aV _)).differentiableOn) (fun _ h=>h),fun w hw=>?_⟩
 have l:=(hiff q B).1 G
 rw[hiff w hw]
 exact⟨fun h i hi=>by show ψ w i - ψ q i=0;rw[h i hi,l i hi,ck],fun h i hi=>cl.1 (by simpa[l i hi] using h i hi)⟩
private lemma dZ{V:Set E2}{d:ℕ}{q:E4}:q∈smoothConormal aa V d↔Vb V d (aa.proj q)∧ ∀v∈holTangentSet V (aa.proj q),∑i:Fin 2,q (natAdd 2 i)*v i=0:=by
 constructor
 · rintro⟨af,c,hc,hp,_,l⟩;refine⟨aQ.1 af,fun v hv=>?_⟩
   have ap:fderiv C_ c.toFun (aa.proj q) v∈holTangentSet (c.toFun '' (V∩c.dom)) (c.toFun (aa.proj q)):=by rw[dX hc hp];exact⟨v,hv,rfl⟩
   have h0:=l _ ap;have H:=aa.covector_change (cb 2) c (d_ 2) hc q
    ⟨aS _,hp⟩ v
   have G:=b8 0 q;have B: ∀i,aa.covector (cb 2) q i=q (natAdd 2 i):=congrFun G;simp only[B] at H
   have O:c.toFun∘(cb 2).invFun=c.toFun:=by ext z i;change c.toFun (z+0) i=c.toFun z i;rw[b4]
   have I:(cb 2).toFun (aa.proj q)=aa.proj q:=ck _
   rw[O,I] at H
   exact H.symm.trans h0
 · rintro⟨M,l⟩;have ab:=b8 0 q;refine⟨aQ.2 M,cb 2,d_ 2,aS _,(cc (d_ 2) (aS _)).2 M,?_⟩
   intro w hw
   rw[dX (d_ 2) (aS _)] at hw
   rcases hw with⟨v,hv,rfl⟩;have ag:fderiv C_ (cb 2).toFun (aa.proj q) v=v:=by
    change fderiv C_ (fun z:E2=>z-0) (aa.proj q) v=v;simp
   change ∑i:Fin 2,aa.covector (aD 2 0) q i*_ = 0
   rw[ab,ag]
   exact l v hv
private lemma g0{Λ:Set E4}{q:E4} (_hq:q∈regLocus (ae (2+2)) Λ 2) (c0: ∀u∈holTangentSet Λ q,∀w∈holTangentSet Λ q,canonicalSymplectic u w=0) (c:V1 E2 2) (hc:(ae 2).isHolChart c) (hp:aa.proj q∈c.dom) :
 let φ:E4→E4:=fun r=>cotPair (c.toFun (aa.proj r)) (aa.covector c r);let Tq:=holTangentSet (φ '' (Λ∩aa.proj ⁻¹' c.dom)) (φ q)
 ∀u∈Tq,∀w∈Tq,canonicalSymplectic u w=0:=by
 obtain ⟨C,hC,I,_,l⟩:=aa.cotChart c hc;intro φ Tq;have da:φ '' (Λ∩aa.proj ⁻¹' c.dom)=C.toFun '' (Λ∩C.dom):=by
  rw[I]
  ext x;simp only[i9]
  exact⟨fun ⟨r,hr,hx⟩=>⟨r,hr,(l r (I▸hr.2)).trans hx⟩,fun ⟨r,hr,hx⟩=>⟨r,hr,(l r (I▸hr.2)).symm.trans hx⟩⟩
 have O:q∈C.dom:=by rwa[I]
 have db:φ q=C.toFun q:=(l q O).symm;have d1:Tq=fderiv C_ C.toFun q '' holTangentSet Λ q:=by
  dsimp only[Tq]
  rw[da,db,dX hC O]
 have ch: ∀u w:E4,canonicalSymplectic (fderiv C_ C.toFun q u) (fderiv C_ C.toFun q w)=canonicalSymplectic u w:=by
  intro u w;let p:=aa.proj q;let M:=c.toFun p;let A:E2 →L[C_] E2:=fderiv C_ c.toFun p;let B:E2 →L[C_] E2:=fderiv C_ c.invFun M;let B':E2 →L[C_] (E2 →L[C_] E2):=fderiv C_ (fderiv C_ c.invFun) M;have af: ∀x y:E2,B' x y=B' y x:=((cI 2 c.isOpen_cod hc.2).contDiffAt
   (c.isOpen_cod.mem_nhds (c.mapsTo hp))).isSymmSndFDerivAt (by norm_num)
  have G:D3 aa.proj
   (pi fun i:Fin 2=>Q0 (castAdd 2 i)) q:=de.2 fun i=>(Q0 (φ:=fun _:Fin (2+2)=>C_) (castAdd 2 i)).hasFDerivAt
  have H: ∀v:E4,(fun i=>fderiv C_ C.toFun q v (castAdd 2 i))=A (fun i=>v (castAdd 2 i)):=by
   intro v;have br:(fun r=>(fun i=>C.toFun r (castAdd 2 i))) =ᶠ[nhds q]
    (fun r=>c.toFun (aa.proj r)):=by
    filter_upwards[C.isOpen_dom.mem_nhds O] with r hr
    ext i;rw[l r hr,bS]
   have h1:D3 (fun r=>c.toFun (aa.proj r))
    (A.comp (pi fun i=>Qa (castAdd 2 i))) q:=(hc.1.differentiableAt (c.isOpen_dom.mem_nhds hp)).hasFDerivAt.comp q G
   have h2:D3 (fun r=>(fun i=>C.toFun r (castAdd 2 i)))
    ((pi fun i=>Qa (castAdd 2 i)).comp (fderiv C_ C.toFun q)) q:=(de.2 fun i=>(Q0 (φ:=fun _:Fin (2+2)=>C_) (castAdd 2 i)).hasFDerivAt (x:=C.toFun q)).comp q
    (hC.1.differentiableAt (C.isOpen_dom.mem_nhds O)).hasFDerivAt
   have heq:=(h1.congr_of_eventuallyEq br).unique h2;exact(Jy (fun L=>L v) heq).symm
  have ag: ∀(v:E4) (j:Fin 2),fderiv C_ C.toFun q v (natAdd 2 j)= ∑i:Fin 2,(v (natAdd 2 i)*B (Pi.single j 1) i+q (natAdd 2 i)*B' (A (fun k=>v (castAdd 2 k))) (Pi.single j 1) i):=by
   intro v j;have br:(fun r=>C.toFun r (natAdd 2 j)) =ᶠ[nhds q]
    (fun r=> ∑i:Fin 2,r (natAdd 2 i)*fderiv C_ c.invFun (c.toFun (aa.proj r)) (Pi.single j 1) i):=by
    filter_upwards[C.isOpen_dom.mem_nhds O] with r hr
    rw[l r hr,fC];rfl
   have bK:D3 (fderiv C_ c.invFun) B' M:=((((cI 2 c.isOpen_cod hc.2).fderiv_of_isOpen c.isOpen_cod
    (by norm_num)).differentiableOn dN).differentiableAt
    (c.isOpen_cod.mem_nhds (c.mapsTo hp))).hasFDerivAt
   have ab:D3 (fun r=>c.toFun (aa.proj r))
    (A.comp (pi fun k=>Qa (castAdd 2 k))) q:=(hc.1.differentiableAt (c.isOpen_dom.mem_nhds hp)).hasFDerivAt.comp q G
   have bp: ∀i:Fin 2,D3 (fun r:E4=>r (natAdd 2 i)*fderiv C_ c.invFun (c.toFun (aa.proj r)) (Pi.single j 1) i)
    ((B (Pi.single j 1) i)•Qa (natAdd 2 i)+(q (natAdd 2 i))•((Qa i).comp ((ContinuousLinearMap.apply C_ E2 (Pi.single j 1)).comp (B'.comp (A.comp (pi fun k=>Qa (castAdd 2 k))))))) q:=by
    intro i;have ev:=(Q0 (φ:=fun _:Fin (2+2)=>C_) (natAdd 2 i)).hasFDerivAt (x:=q);have d3:D3
     (fun r=>fderiv C_ c.invFun (c.toFun (aa.proj r)) (Pi.single j 1) i)
     ((Qa i).comp ((ContinuousLinearMap.apply C_ E2 (Pi.single j 1)).comp (B'.comp (A.comp (pi fun k=>Qa (castAdd 2 k)))))) q:=by
     have bn:D3 (fun r=>fderiv C_ c.invFun (c.toFun (aa.proj r)))
      (B'.comp (A.comp (pi fun k=>Qa (castAdd 2 k)))) q:=bK.comp q ab
     have aK:=bn.clm_apply (b2 (Pi.single j (1:C_)) q);have a0:=((Q0 (φ:=fun _:Fin 2=>C_) i).hasFDerivAt
      (x:=fderiv C_ c.invFun (c.toFun (aa.proj q)) (Pi.single j 1))).comp q aK
     exact a0.congr_fderiv (aw fun r=>by simp)
    exact(ev.mul d3).congr_fderiv (aw fun r=>by
     simp only[FunLike.coe_add,FunLike.coe_smul,ContinuousLinearMap.coe_comp,aP,ce,bf,Function.comp_apply,ay,B,M,p];ring)
   have cP:=HasFDerivAt.fun_sum fun i (_:i∈univ)=>bp i;have cw:D3 (fun r=>C.toFun r (natAdd 2 j))
    ((Qa (natAdd 2 j)).comp (fderiv C_ C.toFun q)) q:=((Q0 (φ:=fun _:Fin (2+2)=>C_) (natAdd 2 j)).hasFDerivAt (x:=C.toFun q)).comp q
    (hC.1.differentiableAt (C.isOpen_dom.mem_nhds O)).hasFDerivAt
   have heq:=(cP.congr_of_eventuallyEq br).unique cw;simpa[mul_comm] using (Jy (fun L=>L v) heq).symm
  let uB:E2:=fun i=>u (castAdd 2 i);let wB:E2:=fun i=>w (castAdd 2 i);have ap: ∀(v:E4) (x:E2),(∑j:Fin 2,fderiv C_ C.toFun q v (natAdd 2 j)*A x j)=(∑i:Fin 2,v (natAdd 2 i)*x i)+(∑i:Fin 2,q (natAdd 2 i)*B' (A (fun k=>v (castAdd 2 k))) (A x) i):=by
   intro v x;simp_rw[ag v,gd,add_mul,cU]
   rw[Finset.sum_comm (f:=fun j i=>v (natAdd 2 i)*B (Pi.single j 1) i*A x j),Finset.sum_comm (f:=fun j i=>q (natAdd 2 i)*B' (A (fun k=>v (castAdd 2 k))) (Pi.single j 1) i*A x j)]
   congr 1
   · refine aJ rfl fun i _=>?_
     have cV:B (A x) i=x i:=Jy (· i) (cZ hc hp x)
     rw[f0 B (A x)] at cV
     calc ∑j:Fin 2,v (natAdd 2 i)*B (Pi.single j 1) i*A x j
         = v (natAdd 2 i)* ∑j:Fin 2,A x j*B (Pi.single j 1) i:=by rw[c_];refine aJ rfl fun j _=>by ring
       _ = v (natAdd 2 i)*x i:=by rw[←cV];simp
   · refine aJ rfl fun i _=>?_
     let L:=B' (A (fun k=>v (castAdd 2 k)));have hL:=Jy (· i) (f0 L (A x))
     calc ∑j:Fin 2,q (natAdd 2 i)*L (Pi.single j 1) i*A x j
         = q (natAdd 2 i)* ∑j:Fin 2,A x j*L (Pi.single j 1) i:=by rw[c_];refine aJ rfl fun j _=>by ring
       _ = q (natAdd 2 i)*L (A x) i:=by rw[hL];simp
  unfold canonicalSymplectic;simp_rw[jX];have d2:(fun j=>fderiv C_ C.toFun q w (castAdd 2 j))=A wB:=H w;have eq:(fun j=>fderiv C_ C.toFun q u (castAdd 2 j))=A uB:=H u;have h1:(∑j:Fin 2,fderiv C_ C.toFun q u (natAdd 2 j)*fderiv C_ C.toFun q w (castAdd 2 j))= ∑j:Fin 2,fderiv C_ C.toFun q u (natAdd 2 j)*A wB j:=aJ rfl fun j _=>Jy (_* ·) (Jy (· j) d2);have h2:(∑j:Fin 2,fderiv C_ C.toFun q w (natAdd 2 j)*fderiv C_ C.toFun q u (castAdd 2 j))= ∑j:Fin 2,fderiv C_ C.toFun q w (natAdd 2 j)*A uB j:=aJ rfl fun j _=>Jy (_* ·) (Jy (· j) eq)
  rw[h1,h2,ap u wB,ap w uB]
  have cQ:B' (A uB) (A wB)=B' (A wB) (A uB):=af (A uB) (A wB);change (_+ ∑i:Fin 2,q (natAdd 2 i)*B' (A uB) (A wB) i)-(_+ ∑i:Fin 2,q (natAdd 2 i)*B' (A wB) (A uB) i)=_
  rw[cQ];dsimp[uB,wB];ring
 rw[d1]
 rintro _ ⟨u,hu,rfl⟩ _ ⟨w,hw,rfl⟩
 rw[ch u w]
 exact c0 u hu w hw
private lemma ea{Λ:Set E4} (G:Vc (ae (2+2)) Λ 2) (l: ∀q∈Λ,∀a:C_,a≠0→ aa.fiberSmul a q∈Λ) (B: ∀q∈regLocus (ae (2+2)) Λ 2,∀u∈holTangentSet Λ q,∀w∈holTangentSet Λ q,canonicalSymplectic u w=0):Vd aa Λ:=⟨G,l,fun q hq c hc hp=>g0 hq (B q hq) c hc hp⟩
private def dS:Set E4:={q|q 2=0∧q 3=0}
private lemma e8:regLocus (ae (2+2)) dS 2=dS:=by
 ext q
 rw[aQ]
 refine⟨fun h=>h.2.1,fun hq=>?_⟩
 refine⟨by omega,hq,Set.univ,Set.univ,fun w=>w-q,fun w=>w+q,bJ,bJ,aS q,ds q,fun _ _=>aS _,fun _ _=>aS _,fun w _=>b_ w q,fun w _=>em w q,(differentiable_id.sub (aV q)).differentiableOn,(differentiable_id.add (aV q)).differentiableOn,fun w _=>?_⟩
 constructor
 · rintro⟨h2,h3⟩ i hi;fin_cases i
   · simp at hi
   · simp at hi
   · change w 2-q 2=0;rw[h2,hq.1,ds]
   · change w 3-q 3=0;rw[h3,hq.2,ds]
 · intro h;have h2:w 2-q 2=0:=h ⟨2,by omega⟩ (by simp)
   have h3:w 3-q 3=0:=h ⟨3,by omega⟩ (by simp)
   rw[hq.1,ck] at h2;rw[hq.2,ck] at h3
   exact⟨h2,h3⟩
private lemma f1(q:E4)(hq:q∈dS):holTangentSet dS q={v|v 2=0∧v 3=0}:=by
 ext v
 constructor
 · rintro⟨γ,O,B,G,rfl⟩;have l: ∀i:Fin (2+2),(∀ᶠ t in nhds (0:C_),γ t i=0)→ fderiv C_ γ 0 1 i=0:=by
    intro i H;have hd:D3 (fun t=>γ t i) ((Qa i).comp (fderiv C_ γ 0)) 0:=(Q0 (φ:=fun _:Fin (2+2)=>C_) i).hasFDerivAt.comp 0 G.hasFDerivAt;have h0:=(hd.congr_of_eventuallyEq (eW H)).unique (b2 (0:C_) 0);simpa using Jy (fun L:C_ →L[C_] C_=>L 1) h0
   exact⟨l 2 (B.mono fun _ h=>h.1),l 3 (B.mono fun _ h=>h.2)⟩
 · rintro⟨I,M⟩;refine⟨fun t=>q+t•v,by simp,aN fun t=>?_,(((b0 (0:C_)).smul_const v).const_add q).differentiableAt,?_⟩
   · exact⟨by simp[hq.1,I],by simp[hq.2,M]⟩
   · have hd:D3 (fun t:C_=>q+t•v) ((ContinuousLinearMap.id C_ C_).smulRight v) 0:=((b0 (0:C_)).smul_const v).const_add q
     rw[hd.fderiv];simp
private lemma eG:Vd aa dS:=by
 refine ea ⟨⟨0,rfl,rfl⟩,?_,?_,by omega,?_,?_⟩ ?_ ?_
 · refine⟨{MvPolynomial.X 2,MvPolynomial.X 3},iF fun q=>?_⟩
   simp[dS]
 · rintro Z₁ Z₂ hZ₁ hZ₂ hsub;have h1:=aa.zariski_zeroSec Z₁ hZ₁;have h2:=aa.zariski_zeroSec Z₂ hZ₂;have G:Set.univ⊆aa.zeroSec ⁻¹' Z₁∪aa.zeroSec ⁻¹' Z₂:=fun z _=>hsub (show aa.zeroSec z∈dS from⟨rfl,rfl⟩);rcases (ae 2).zariski_irred _ _ h1 h2 G with hu1|l
   · left;intro q hq;have B:q=aa.zeroSec (aa.proj q):=by ext i;fin_cases i<;>simp[aa,cotPair,addCases,hq.1,hq.2]
     rw[B];exact Set.eq_univ_iff_forall.1 hu1 _
   · right;intro q hq;have B:q=aa.zeroSec (aa.proj q):=by ext i;fin_cases i<;>simp[aa,cotPair,addCases,hq.1,hq.2]
     rw[B];exact Set.eq_univ_iff_forall.1 l _
 · rw[e8];exact⟨0,rfl,rfl⟩
 · rw[e8];exact gY
 · rintro q ⟨hq2,hq3⟩ a _;exact⟨by change a*q 2=0;simp[hq2],by change a*q 3=0;simp[hq3]⟩
 · intro q hq u hu w hw
   rw[e8] at hq
   rw[f1 q hq] at hu hw
   rcases hu with⟨l,H⟩;rcases hw with⟨I,M⟩;simp[canonicalSymplectic,Fin.sum_univ_two,natAdd,l,H,I,M]
private def cp(p:E2):Set E4:={q|q 0=p 0∧q 1=p 1}
private lemma ed(p:E2):regLocus (ae (2+2)) (cp p) 2=cp p:=by
 ext q
 rw[aQ]
 refine⟨fun h=>h.2.1,fun hq=>?_⟩
 let swap:E4→E4:=fun w=> ![w 2,w 3,w 0,w 1];have B:D2 swap:=differentiable_pi.2 fun i=>by fin_cases i<;>exact aR _
 have l: ∀w,swap (swap w)=w:=fun w=>by ext i;fin_cases i<;>rfl
 refine⟨by omega,hq,Set.univ,Set.univ,fun w=>swap (w-q),fun w=>swap w+q,bJ,bJ,aS q,by ext i;fin_cases i<;>simp[swap],fun _ _=>aS _,fun _ _=>aS _,fun w _=>by dsimp only;rw[l,b_],fun w _=>by dsimp only;rw[em,l],(B.comp (differentiable_id.sub (aV q))).differentiableOn,(B.add (aV q)).differentiableOn,fun w _=>?_⟩
 simp only[cp,bB,swap]
 constructor
 · rintro⟨h0,h1⟩ i hi;fin_cases i
   · simp at hi
   · simp at hi
   · change w 0-q 0=0;rw[h0,hq.1,ds]
   · change w 1-q 1=0;rw[h1,hq.2,ds]
 · intro h;have h0:w 0-q 0=0:=h 2 (by norm_num)
   have h1:w 1-q 1=0:=h 3 (by norm_num)
   exact⟨(cl.1 h0).trans hq.1,(cl.1 h1).trans hq.2⟩
private lemma eJ(p:E2)(q:E4)(hq:q∈cp p):holTangentSet (cp p) q={v|v 0=0∧v 1=0}:=by
 ext v
 constructor
 · rintro⟨γ,M,l,B,rfl⟩;have hc: ∀(i:Fin (2+2)) (a:C_),(∀ᶠ t in nhds (0:C_),γ t i=a)→ fderiv C_ γ 0 1 i=0:=by
    intro i a G;have hd:D3 (fun t=>γ t i) ((Qa i).comp (fderiv C_ γ 0)) 0:=(Q0 (φ:=fun _:Fin (2+2)=>C_) i).hasFDerivAt.comp 0 B.hasFDerivAt;have h0:=(hd.congr_of_eventuallyEq (eW G)).unique (b2 a 0);simpa using Jy (fun L:C_ →L[C_] C_=>L 1) h0
   exact⟨hc 0 (p 0) (l.mono fun _ h=>h.1),hc 1 (p 1) (l.mono fun _ h=>h.2)⟩
 · rintro⟨H,I⟩;have hd:D3 (fun t:C_=>q+t•v)
    ((ContinuousLinearMap.id C_ C_).smulRight v) 0:=((b0 (0:C_)).smul_const v).const_add q
   refine⟨fun t=>q+t•v,by simp,aN fun t=>⟨by simp[hq.1,H],by simp[hq.2,I]⟩,hd.differentiableAt,by rw[hd.fderiv];simp⟩
open MvPolynomial (X eval) in
private lemma cO(p:E2):Vd aa (cp p):=by
 let l:E2→E4:=cotPair p;have B: ∀Z,IsAffineAlgSet Z→IsAffineAlgSet (l ⁻¹' Z):=by
  rintro Z ⟨F,rfl⟩;let G:MV (Fin (2+2)) C_ →ₐ[C_] A2:=aeval (addCases (fun i=>MvPolynomial.C (p i)) X);refine⟨G '' F,iF fun ξ=>?_⟩
  have ab: ∀P,eval ξ (G P)=eval (cotPair p ξ) P:=by
   intro P;induction P using MvPolynomial.induction_on with
  |C a=>simp[G]
  |add r s hr hs=>simp[map_add,hr,hs]
  |mul_X r k hr =>
    simp only[ak,hr,G,ax,bI]
    exact Jy (_* ·) (addCases (fun i=>by simp[cotPair]) (fun i=>by simp[cotPair,cN]) k)
  simp only[gf,bB,i9,forall_exists_index,and_imp,fw,l,ab]
 refine ea ⟨⟨l 0,rfl,rfl⟩,?_,?_,by omega,?_,?_⟩ ?_ ?_
 · refine⟨{X 0-MvPolynomial.C (p 0),X 1-MvPolynomial.C (p 1)},iF fun q=>?_⟩
   simp[cp,sub_eq_zero]
 · intro Z₁ Z₂ H I M;have O:Set.univ⊆l ⁻¹' Z₁∪l ⁻¹' Z₂:=fun ξ _=>M ⟨rfl,rfl⟩;rcases (ae 2).zariski_irred _ _ (B Z₁ H) (B Z₂ I) O with
    h1|h2
   · left;intro q hq;have:q=l (fun i=>q (natAdd 2 i)):=by ext k;fin_cases k<;>simp[l,cotPair,addCases,hq.1,hq.2]
     rw[this];exact Set.eq_univ_iff_forall.1 h1 _
   · right;intro q hq;have:q=l (fun i=>q (natAdd 2 i)):=by ext k;fin_cases k<;>simp[l,cotPair,addCases,hq.1,hq.2]
     rw[this];exact Set.eq_univ_iff_forall.1 h2 _
 · rw[ed];exact⟨l 0,rfl,rfl⟩
 · rw[ed];exact gY
 · rintro q ⟨h0,h1⟩ a _;exact⟨h0,h1⟩
 · intro q hq u hu w hw
   rw[ed] at hq
   rw[eJ p q hq] at hu hw
   rcases hu with⟨af,aK⟩;rcases hw with⟨ap,ag⟩;simp[canonicalSymplectic,Fin.sum_univ_two,castAdd,af,aK,ap,ag]
private def dl:Set E2:={z|z 1^2=z 0^3}
private def b9:A2:=MvPolynomial.X 1^2-MvPolynomial.X 0^3
private lemma eA(z:E2):MvPolynomial.eval z b9=z 1^2-z 0^3:=by simp[b9]
private lemma fl:dl={z|MvPolynomial.eval z b9=0}:=by ext z;simp[dl,eA,sub_eq_zero]
private lemma f4(z:E2):z∈dl↔ ∃t:C_,z= ![t^2,t^3]:=by
 constructor
 · intro hz;change z 1^2=z 0^3 at hz;by_cases h0:z 0=0
   · have h1:z 1=0:=e6.1 (by simpa[h0] using hz)
     exact⟨0,by ext i;fin_cases i<;>simp[h0,h1]⟩
   · refine⟨z 1/z 0,?_⟩
     have l:(z 1/z 0)^2=z 0:=by rw[div_pow,hz];field_simp[h0]
     have B:(z 1/z 0)^3=z 1:=by
      calc (z 1/z 0)^3=(z 1/z 0)^2*(z 1/z 0):=by ring
        _ = z 0*(z 1/z 0):=by rw[l]
        _ = z 1:=ci _ h0
     ext i;fin_cases i<;>simp[l,B]
 · rintro⟨t,rfl⟩;change (t^3)^2=(t^2)^3;ring
open Polynomial (X) in open MvPolynomial (eval) in
private lemma fm{P:A2} (hP: ∀t:C_,eval ![t^2,t^3] P=0):b9∣P:=by
 have H: ∀R:A2,∃A B:P_,b9∣(R-(Polynomial.aeval (MvPolynomial.X (0:Fin 2)) A+MvPolynomial.X 1*Polynomial.aeval (MvPolynomial.X (0:Fin 2)) B)):=by
  intro R;induction R using MvPolynomial.induction_on with
 |C a =>
   refine⟨Polynomial.C a,0,?_⟩
   simp
 |add r₁ r₂ ih₁ ih₂ =>
   rcases ih₁ with⟨A₁,B₁,h1⟩;rcases ih₂ with⟨A₂,B₂,h2⟩;refine⟨A₁+A₂,B₁+B₂,?_⟩
   convert dvd_add h1 h2 using 1
   simp only[aC];ring
 |mul_X r i ih =>
   rcases ih with⟨A,B,h⟩;fin_cases i
   · refine⟨A*X,B*X,?_⟩
     convert dvd_mul_of_dvd_left h (MvPolynomial.X 0) using 1
     simp only[ak,Polynomial.aeval_X,Fin.zero_eta];ring
   · refine⟨B*X^3,A,?_⟩
     have h1:b9∣(r-(Polynomial.aeval (MvPolynomial.X (0:Fin 2)) A+MvPolynomial.X 1*Polynomial.aeval (MvPolynomial.X (0:Fin 2)) B))*MvPolynomial.X 1:=dvd_mul_of_dvd_left h _;have h2:b9∣b9*Polynomial.aeval (MvPolynomial.X (0:Fin 2)) B:=dvd_mul_right _ _
     convert dvd_add h1 h2 using 1
     simp only[b9,ak,c2,Polynomial.aeval_X,Fin.mk_one];ring
 rcases H P with⟨A,B,l⟩;suffices hAB:A=0∧B=0 by
  rcases hAB with⟨rfl,rfl⟩;simpa using l
 let Q:P_:=A.comp (X^2)+X^3*B.comp (X^2);have I:Q=0:=by
  by_contra M;obtain ⟨t,_,ht⟩:=Set.Infinite.exists_notMem_finset (Set.infinite_univ:(Set.univ:Set C_).Infinite) Q.roots.toFinset;refine ht (cG.2 ((Polynomial.mem_roots M).2 ?_))
  change Q.eval t=0;rcases l with⟨S,hS⟩;have G:=Jy (eval ![t^2,t^3]) hS;have ab:eval ![t^2,t^3] b9=0:=by rw[eA];simp;ring
  have O: ∀C:P_,eval ![t^2,t^3] (Polynomial.aeval (MvPolynomial.X (0:Fin 2)) C)=C.eval (t^2):=fun C=>by
   induction C using Polynomial.induction_on' with
  |add p q hp hq=>simp[map_add,hp,hq]
  |monomial n a=>simp
  simp only[et,aC,ak,hP t,ab,bH,O,bI,a8,cl] at G
  simpa[Q,Polynomial.eval_comp] using G.symm
 constructor
 · ext n
   have hc:=Jy (fun R:P_=>R.coeff (2*n)) I;have hA: ∀R:P_,(R.comp (X^2)).coeff (2*n)=R.coeff n:=fun R=>by
    induction R using Polynomial.induction_on' with
   |add r₁ r₂ h1 h2=>rw[Polynomial.add_comp,cT,h1,h2,cT]
   |monomial k a =>
     rw[←a3,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_pow_comp,←pow_mul,a7,a7,bC,bC]
     by_cases hk:n=k
     · subst hk;simp
     · rw[aY (by omega),aY hk]
   have hB: ∀R:P_,(X^3*R.comp (X^2)).coeff (2*n)=0:=fun R=>by
    induction R using Polynomial.induction_on' with
   |add r₁ r₂ h1 h2=>rw[Polynomial.add_comp,j2,cT,h1,h2,b4]
   |monomial k a =>
     have:X^3*(Polynomial.monomial k a).comp (X^2)=Polynomial.C a*X^(2*k+3):=by rw[←a3,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_pow_comp,←pow_mul];ring
     rw[this,a7,bC,aY (by omega),bh]
   simpa[Q,hA A,hB B] using hc
 · ext n
   have hc:=Jy (fun R:P_=>R.coeff (2*n+3)) I;have hA: ∀R:P_,(R.comp (X^2)).coeff (2*n+3)=0:=fun R=>by
    induction R using Polynomial.induction_on' with
   |add r₁ r₂ h1 h2=>rw[Polynomial.add_comp,cT,h1,h2,b4]
   |monomial k a =>
     rw[←a3,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_pow_comp,←pow_mul,a7,bC,aY (by omega),bh]
   have hB: ∀R:P_,(X^3*R.comp (X^2)).coeff (2*n+3)=R.coeff n:=fun R=>by
    induction R using Polynomial.induction_on' with
   |add r₁ r₂ h1 h2=>rw[Polynomial.add_comp,j2,cT,h1,h2,cT]
   |monomial k a =>
     have:X^3*(Polynomial.monomial k a).comp (X^2)=Polynomial.C a*X^(2*k+3):=by rw[←a3,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_pow_comp,←pow_mul];ring
     rw[this,a7,bC,Polynomial.coeff_monomial]
     by_cases hk:k=n
     · subst hk;simp
     · rw[aY (by omega),aY hk,bh]
   simpa[Q,hA A,hB B] using hc
open MvPolynomial (eval) in
private lemma fE:Irreducible b9:=by
 have l: ¬IsUnit b9:=by
  intro hu;obtain ⟨q,hq⟩:=hu.exists_right_inv;have h0:=Jy (eval (0:E2)) hq
  rw[ak,iJ,eA] at h0
  simp at h0
 refine⟨l,fun a b H=>?_⟩
 have O: ∀t:C_,eval ![t^2,t^3] (a*b)=0:=fun t=>by rw[←H,eA];simp;ring
 have hZ:Set.univ⊆{t:C_|eval ![t^2,t^3] a=0} ∪
  {t:C_|eval ![t^2,t^3] b=0}:=fun t _=>ca.1 (by simpa[map_mul] using O t)
 have G: ∀R:A2,(∀t:C_,eval ![t^2,t^3] R=0)∨{t:C_|eval ![t^2,t^3] R=0}.Finite:=by
  intro R;let q:P_:=aeval (![Polynomial.X^2,Polynomial.X^3]:Fin 2→P_) R;have I: ∀t:C_,q.eval t=eval ![t^2,t^3] R:=fun t=>by
   induction R using MvPolynomial.induction_on with
  |C c=>simp[q]
  |add r s hr hs=>simp[q,map_add] at hr hs ⊢;rw[hr,hs]
  |mul_X r i hr =>
    dsimp only[q] at hr ⊢
    rw[ak,cJ,hr,ak]
    fin_cases i<;>simp
  by_cases M:q=0
  · left;intro t;rw[←I t,M];simp
  · right;simpa[I] using (q.finite_setOfPred_isRoot M).subset (fun t ht=>ht)
 have B:b9∣a∨b9∣b:=by
  rcases G a with ha|ha
  · exact Or.inl (fm ha)
  · rcases G b with hb|hb
    · exact Or.inr (fm hb)
    · exact False.elim (Set.infinite_univ ((ha.union hb).subset hZ))
 have ab:b9≠0:=fun h0=>by
  have:=Jy (eval (![0,1]:E2)) h0
  simp[eA] at this
 rcases B with⟨u,rfl⟩|⟨u,rfl⟩
 · right
   have h1:b9*(u*b)=b9*1:=by rw[←bF,←H,b3]
   exact IsUnit.of_mul_eq_one u (by rw[cj];exact aI ab h1)
 · left
   have h1:b9*(a*u)=b9*1:=by rw[show b9*(a*u)=a*(b9*u) by ring,←H,b3]
   exact IsUnit.of_mul_eq_one u (aI ab h1)
private lemma ep{S:Set E2}{P:E2→C_}{W:Set E2}(hW:IsOpen W){p:E2}(c0:p∈W)(hC:p∈S)(hP:D0 P W)(hq:P p=0)(ha: ∀z∈W,z∈S↔P z=0) (hh:fderiv C_ P p (Pi.single 0 1)≠0∨fderiv C_ P p (Pi.single 1 1)≠0):Vb S 1 p∧holTangentSet S p={v:E2|fderiv C_ P p v=0}:=by
 let G:C_:=fderiv C_ P p (Pi.single 0 1);let B:C_:=fderiv C_ P p (Pi.single 1 1);have d2: ∀v:E2,fderiv C_ P p v=G*v 0+B*v 1:=fun v=>by
  have hv:v=v 0•Pi.single 0 1+v 1•Pi.single 1 1:=by ext i;fin_cases i<;>simp
  conv_lhs=>rw[hv]
  rw[aC,aO,aO];dsimp only[G,B,ay];ring
 have db: ∃(ψ:E2→E2) (L:E2 ≃L[C_] E2),D0 ψ W∧ψ p=0∧(∀z,ψ z 1=P z)∧HasStrictFDerivAt ψ (L:E2 →L[C_] E2) p:=by
  have eR:HasStrictFDerivAt P (fderiv C_ P p) p:=gm hW hP c0;rcases hh with ha₀|ha₁
  · let ψ:E2→E2:=fun z=> ![z 1-p 1,P z];let Lf:E2 →L[C_] E2:=pi ![Qa 1,fderiv C_ P p];let Li:E2 →L[C_] E2:=pi
     ![G⁻¹•(Qa 1-B•Qa 0),Qa 0]
    let L:E2 ≃L[C_] E2:=equivOfInverse Lf Li
     (fun v=>by
      ext i;fin_cases i
      · change G⁻¹*(fderiv C_ P p v-B*v 1)=v 0
        rw[d2,em,inv_mul_cancel_left₀ ha₀]
      · simp[Lf,Li])
     (fun w=>by
      ext i;fin_cases i
      · simp[Lf,Li]
      · change fderiv C_ P p (Li w)=w 1
        rw[d2]
        change G*(G⁻¹*(w 1-B*w 0))+B*w 0=w 1
        rw[iH ha₀,b_])
    refine⟨ψ,L,cn.2 fun i=>by
     fin_cases i
     · exact((aR 1).sub (aV _)).differentiableOn
     · exact hP,
     by ext i;fin_cases i<;>simp[ψ,hq],fun _=>rfl,?_⟩
    change HasStrictFDerivAt ψ Lf p
    rw[j8];intro i;fin_cases i
    · simpa[ψ,Lf] using ((Q0 (φ:=fun _:Fin 2=>C_) 1).hasStrictFDerivAt (x:=p)).sub_const (p 1)
    · simpa[ψ,Lf] using eR
  · let ψ:E2→E2:=fun z=> ![z 0-p 0,P z];let Lf:E2 →L[C_] E2:=pi ![Qa 0,fderiv C_ P p];let Li:E2 →L[C_] E2:=pi
     ![Qa 0,B⁻¹•(Qa 1-G•Qa 0)]
    let L:E2 ≃L[C_] E2:=equivOfInverse Lf Li
     (fun v=>by
      ext i;fin_cases i
      · simp[Lf,Li]
      · change B⁻¹*(fderiv C_ P p v-G*v 0)=v 1
        rw[d2,add_sub_cancel_left,inv_mul_cancel_left₀ ha₁])
     (fun w=>by
      ext i;fin_cases i
      · simp[Lf,Li]
      · change fderiv C_ P p (Li w)=w 1
        rw[d2]
        change G*w 0+B*(B⁻¹*(w 1-G*w 0))=w 1
        rw[iH ha₁,gh])
    refine⟨ψ,L,cn.2 fun i=>by
     fin_cases i
     · exact((aR 0).sub (aV _)).differentiableOn
     · exact hP,
     by ext i;fin_cases i<;>simp[ψ,hq],fun _=>rfl,?_⟩
    change HasStrictFDerivAt ψ Lf p
    rw[j8];intro i;fin_cases i
    · simpa[ψ,Lf] using ((Q0 (φ:=fun _:Fin 2=>C_) 0).hasStrictFDerivAt (x:=p)).sub_const (p 0)
    · simpa[ψ,Lf] using eR
 rcases db with⟨ψ,L,bn,br,cP,ag⟩;let ab:E2→C_:=fun z=>fderiv C_ ψ z (Pi.single 0 1) 0*fderiv C_ ψ z (Pi.single 1 1) 1-fderiv C_ ψ z (Pi.single 1 1) 0*fderiv C_ ψ z (Pi.single 0 1) 1;have ch:ab p≠0:=by
  intro h0;have e3:fderiv C_ ψ p=(L:E2 →L[C_] E2):=ag.hasFDerivAt.fderiv;let l:=fderiv C_ ψ p (Pi.single 0 1);let I:=fderiv C_ ψ p (Pi.single 1 1);change l 0*I 1-I 0*l 1=0 at h0;by_cases cw:l 0=0∧l 1=0
  · have:(L:E2 →L[C_] E2) (Pi.single 0 1)=0:=by rw[←e3];ext i;fin_cases i<;>simp[l,cw]
    have:(Pi.single 0 1:E2)=0:=L.injective (this.trans (bm L).symm);exact(iI C_) (by simpa using Jy (· 0) this)
  · have hf:(I 0•Pi.single 0 1-l 0•Pi.single 1 1:E2)≠0∨(I 1•Pi.single 0 1-l 1•Pi.single 1 1:E2)≠0:=by
     by_cases h1:l 0≠0
     · left;intro hc;exact h1 (by simpa using Jy (· 1) hc)
     · right;intro hc;have h2:l 1≠0:=fun h2=>cw ⟨au.1 h1,h2⟩;exact h2 (by simpa using Jy (· 1) hc)
    rcases hf with hv|hv
    · apply hv;apply L.injective;change (L:E2 →L[C_] E2) _ = L 0
      rw[bm,←e3,et,aO,aO]
      ext i;fin_cases i
      · simp[l,I];ring
      · simp[l,I];linear_combination -h0
    · apply hv;apply L.injective;change (L:E2 →L[C_] E2) _ = L 0
      rw[bm,←e3,et,aO,aO]
      ext i;fin_cases i
      · simp[l,I];linear_combination h0
      · simp[l,I];ring
 have a0:D6 ab W:=by
  have hc:D6 (fun z=>fderiv C_ ψ z) W:=(cI 1 hW bn).continuousOn_fderiv_of_isOpen hW le_rfl;have he: ∀i j:Fin 2,D6 (fun z=>fderiv C_ ψ z (Pi.single i 1) j) W:=fun i j=>((ai j).comp
   (ContinuousLinearMap.apply C_ E2 (Pi.single i 1)).continuous).comp_continuousOn hc
  exact((he 0 0).mul (he 1 1)).sub ((he 1 0).mul (he 0 1))
 let φ:=ag.toOpenPartialHomeomorph ψ;have H:(φ:E2→E2)=ψ:=ag.toOpenPartialHomeomorph_coe;let U:Set E2:=φ.source∩{z∈W|ab z≠0};have af:IsOpen U:=φ.open_source.inter (a0.isOpen_inter_preimage hW isOpen_ne);have cQ:p∈U:=⟨ag.mem_toOpenPartialHomeomorph_source,c0,ch⟩;let V:Set E2:=φ '' U;have ap:IsOpen V:=φ.isOpen_image_of_subset_source af Set.inter_subset_left;have cV:D0 φ.symm V:=by
  rintro _ ⟨z,aK,rfl⟩;let d:=ab z;have hd:d≠0:=aK.2.2;let A:=fderiv C_ ψ z;let eq:=A (Pi.single 0 1) 0;let d1:=A (Pi.single 1 1) 0;let d3:=A (Pi.single 0 1) 1;let ev:=A (Pi.single 1 1) 1;have hA: ∀v,A v= ![eq*v 0+d1*v 1,d3*v 0+ev*v 1]:=fun v=>by
   have hv:v=v 0•Pi.single 0 1+v 1•Pi.single 1 1:=by ext i;fin_cases i<;>simp
   conv_lhs=>rw[hv]
   rw[aC,aO,aO];ext i;fin_cases i<;>simp[eq,d1,d3,ev,mul_comm]
  let Ai:E2 →L[C_] E2:=d⁻¹•pi
   ![ev•Qa 0-d1•Qa 1,eq•Qa 1-d3•Qa 0]
  have da:d=eq*ev-d1*d3:=rfl;let M:E2 ≃L[C_] E2:=equivOfInverse A Ai
   (fun v=>by
    ext i;fin_cases i<;>(simp[Ai,hA];field_simp[hd];rw[da];ring))
   (fun w=>by
    ext i;fin_cases i<;>(simp[Ai,hA];field_simp[hd];rw[da];ring))
  have hF:D3 φ (M:E2 →L[C_] E2) z:=by rw[H];exact(bn.differentiableAt (hW.mem_nhds aK.2.1)).hasFDerivAt
  have fv:D3 φ (M:E2 →L[C_] E2) (φ.symm (φ z)):=by rwa[φ.left_inv aK.1]
  exact(φ.hasFDerivAt_symm (φ.map_source aK.1) (f':=M) fv).differentiableAt.differentiableWithinAt
 have hu:Vb S 1 p:=⟨by omega,hC,U,V,ψ,φ.symm,af,ap,cQ,br,fun z hz=>⟨z,hz,congrFun H z⟩,fun _ ⟨z,hz,O⟩=>by rw[←O,φ.left_inv hz.1];exact hz,fun z hz=>by rw[←H];exact φ.left_inv hz.1,fun _ ⟨z,hz,O⟩=>by rw[←O,φ.left_inv hz.1,H],bn.mono (fun _ h=>h.2.1),cV,fun z hz=>by
  rw[ha z hz.2.1,←cP z]
  exact⟨fun h i hi=>by
   fin_cases i
   · exact absurd hi (by norm_num)
   · exact h,fun h=>h 1 le_rfl⟩⟩
 refine⟨hu,iF fun v=>?_⟩
 constructor
 · rintro⟨γ,e1,hr,e2,rfl⟩;have ho: ∀ᶠ t in nhds (0:C_),γ t∈W:=e2.continuousAt.preimage_mem_nhds (e1.symm▸hW.mem_nhds c0);have hk:(P∘γ) =ᶠ[nhds (0:C_)] fun _=>0:=by
    filter_upwards[ho,hr] with t hB hx
    exact(ha (γ t) hB).1 hx
   have hp:D3 P (fderiv C_ P p) (γ 0):=by simpa only[e1] using (hP.differentiableAt (hW.mem_nhds c0)).hasFDerivAt
   have bp:D3 (P∘γ) ((fderiv C_ P p).comp (fderiv C_ γ 0)) 0:=hp.comp 0 e2.hasFDerivAt;have h0:=(bp.congr_of_eventuallyEq (eW hk)).unique
    (b2 (0:C_) 0)
   simpa using Jy (fun M:C_ →L[C_] C_=>M 1) h0
 · intro hw;let w:E2:= ![L v 0,0];have hD:L v=w:=by
    ext i;fin_cases i
    · simp[w]
    · have h1:fderiv C_ ψ p v 1=fderiv C_ P p v:=by
       have bp:D3 (fun z=>ψ z 1)
        ((Qa 1).comp (fderiv C_ ψ p)) p:=((Q0 (φ:=fun _:Fin 2=>C_) 1).hasFDerivAt (x:=ψ p)).comp p
        (ag.hasFDerivAt.fderiv▸ag.hasFDerivAt)
       have hn:D3 (fun z=>ψ z 1) (fderiv C_ P p) p:=by simp_rw[cP];exact(hP.differentiableAt (hW.mem_nhds c0)).hasFDerivAt
       exact Jy (fun M=>M v) (bp.unique hn)
      change (L:E2 →L[C_] E2) v 1=0
      rw[←ag.hasFDerivAt.fderiv,h1];exact hw
   let γ:C_→E2:=fun t=>φ.symm (t•w);have hy:(0:E2)∈V:=⟨p,cQ,by rw[H,br]⟩
   have hl: ∀ᶠ t:C_ in nhds 0,t•w∈V:=((continuous_id.smul aq).continuousAt).preimage_mem_nhds
    (by simpa using ap.mem_nhds hy)
   have hb:D3 φ.symm (L.symm:E2 →L[C_] E2) 0:=by
    have hj:φ p=0:=by rw[H,br]
    have hG:D3 φ (L:E2 →L[C_] E2) p:=by rw[H];exact ag.hasFDerivAt
    have gn:D3 φ (L:E2 →L[C_] E2) (φ.symm (φ p)):=by rwa[φ.left_inv cQ.1]
    have hs:=φ.hasFDerivAt_symm (φ.map_source cQ.1) (f':=L) gn;rwa[hj] at hs
   have bK:D3 γ
    ((L.symm:E2 →L[C_] E2).comp ((ContinuousLinearMap.id C_ C_).smulRight w)) 0:=(show D3 φ.symm (L.symm:E2 →L[C_] E2) ((0:C_)•w) by
    simpa using hb).comp 0 ((b0 (0:C_)).smul_const w)
   refine⟨γ,by simp[γ];rw[←br,←H,φ.left_inv cQ.1],?_,bK.differentiableAt,?_⟩
   · refine hl.mono fun t ht=>?_
     rcases ht with⟨z,aK,O⟩;have hm:φ.symm (t•w)=z:=by rw[←O,φ.left_inv aK.1]
     simp only[γ,hm]
     rw[ha z aK.2.1,←cP z,←H,O];simp[w]
   · rw[bK.fderiv];simp[←hD]
private lemma g5:regLocus (ae 2) dl 1=dl\{0}:=by
 ext p
 rw[aQ]
 let P:E2→C_:=fun z=>z 1^2-z 0^3;have O: ∀z,D3 P
  ((-3*z 0^2)•Q0 (φ:=fun _:Fin 2=>C_) 0+(2*z 1)•Q0 (φ:=fun _:Fin 2=>C_) 1) z:=fun z=>by
  have h1:D3 (fun w:E2=>w 1^2)
   ((2*z 1)•Q0 (φ:=fun _:Fin 2=>C_) 1) z:=by
   simpa[sq,mul_comm] using ((Q0 (φ:=fun _:Fin 2=>C_) 1).hasFDerivAt (x:=z)).pow 2
  have h0:D3 (fun w:E2=>w 0^3)
   ((3*z 0^2)•Q0 (φ:=fun _:Fin 2=>C_) 0) z:=by
   simpa[mul_comm] using ((Q0 (φ:=fun _:Fin 2=>C_) 0).hasFDerivAt (x:=z)).pow 3
  exact(h1.sub h0).congr_fderiv (aw fun v=>by
   simp only[i3,g4,dY,aP,ay]
   ring)
 constructor
 · intro bn;refine⟨bn.2.1,?_⟩
   rintro rfl;rcases bn with⟨_,_,U,V,ψ,ψInv,hU,hV,h0U,hψ0,hmaps,hinv_maps,hlinv,hrinv,hψ_d,hψInv_d,hiff⟩;have da:(0:E2)∈V:=hψ0▸hmaps h0U;let γ:C_→E2:=fun t=>ψInv (t•Pi.single 0 1);have d2: ∀ᶠ t:C_ in nhds 0,t•Pi.single 0 (1:C_)∈V:=((continuous_id.smul aq).continuousAt).preimage_mem_nhds
    (by simpa using hV.mem_nhds da)
   rcases bb.1 d2 with⟨r,hr,db⟩;have ch:D0 γ (ball 0 r):=hψInv_d.comp (fun t _=>((b0 t).smul_const (Pi.single (0:Fin 2) (1:C_):E2)).differentiableAt.differentiableWithinAt)
    (fun t ht=>db (by simpa[dist_zero_right] using ht))
   have aK:γ 0=0:=by
    change ψInv ((0:C_)•Pi.single 0 1)=0
    rw[jw];have h:=hlinv 0 h0U;rwa[hψ0] at h
   have ab: ∀t∈ball (0:C_) r,(γ t 1)^2=(γ t 0)^3:=fun t ht=>by
    have eq:=db (by simpa[dist_zero_right] using ht)
    refine(hiff (γ t) (hinv_maps eq)).2 fun i hi=>?_
    rw[hrinv _ eq];fin_cases i
    · simp at hi
    · simp
   let l:E2:=Pi.single 0 1;let v:E2:=fderiv C_ ψInv 0 l;have I: ∀i:Fin 2,HasDerivAt (fun t=>γ t i) (v i) 0:=fun i=>by
    have h1:HasDerivAt (fun t:C_=>t•l) l 0:=by simpa using (bg (0:C_)).smul_const l
    have e3:(0:C_)•l=0:=jw C_ l;have d1:D3 ψInv (fderiv C_ ψInv 0) ((0:C_)•l):=by rw[e3];exact(hψInv_d.differentiableAt (hV.mem_nhds da)).hasFDerivAt
    have h2:HasDerivAt γ v 0:=d1.comp_hasDerivAt 0 h1;exact(Q0 (φ:=fun _:Fin 2=>C_) i).hasFDerivAt.comp_hasDerivAt 0 h2
   have M:v=0:=by
    let g:Fin 2→C_→C_:=fun i=>dslope (fun t=>γ t i) 0;have br: ∀i,g i 0=v i:=fun i=>by
     change dslope (fun t=>γ t i) 0 0=v i
     rw[j6,(I i).deriv]
    have ag: ∀i t,γ t i=t*g i t:=fun i t=>by
     by_cases ht:t=0
     · simp[ht,aK]
     · simp[g,dslope_of_ne _ ht,slope_def_field,aK,mul_div_cancel₀ _ ht]
    have ap: ∀t:C_,t≠0→ ‖t‖<r→(g 1 t)^2=t*(g 0 t)^3:=by
     intro t ht H;have heq:=ab t (by simpa[dist_zero_right] using H)
     rw[ag 1 t,ag 0 t] at heq
     have:t^2*((g 1 t)^2-t*(g 0 t)^3)=0:=by linear_combination heq
     exact cl.1 ((ca.1 this).resolve_left (dm 2 ht))
    have B: ∀i,ContinuousAt (g i) 0:=fun i=>(h6.2 (I i).differentiableAt);have cQ:Tendsto (fun t=>(g 1 t)^2-t*(g 0 t)^3)
     (nhdsWithin 0 {0}ᶜ) (nhds ((v 1)^2)):=by
     have hc:ContinuousAt (fun t=>(g 1 t)^2-t*(g 0 t)^3) 0:=((B 1).pow 2).sub (continuousAt_id.mul ((B 0).pow 3));simpa[br] using hc.tendsto.mono_left eh
    have bK:Tendsto (fun t=>(g 1 t)^2-t*(g 0 t)^3)
     (nhdsWithin 0 {0}ᶜ) (nhds 0):=a6.congr' (by
     rw[Filter.EventuallyEq,fH]
     filter_upwards[aj (0:C_) hr] with t H ht
     rw[ap t ht (by simpa[dist_zero_right] using H),ds])
    have eR:v 1=0:=e6.1 (cm cQ bK);have cw:D1 (g 1) 0:=by
     have e1:D0 (fun t=>γ t 1) (ball 0 r):=(Q0 (φ:=fun _:Fin 2=>C_) 1).differentiable.comp_differentiableOn ch;exact((co (Metric.isOpen_ball.mem_nhds (av hr))).2 e1).differentiableAt (Metric.isOpen_ball.mem_nhds (av hr))
    let h₁:C_→C_:=dslope (g 1) 0;have G:ContinuousAt h₁ 0:=h6.2 cw;have cP: ∀t:C_,t≠0→ ‖t‖<r→ t*(h₁ t)^2=(g 0 t)^3:=by
     intro t ht H;have d3:g 1 t=t*h₁ t:=by simp[h₁,dslope_of_ne _ ht,slope_def_field,br 1,eR,mul_div_cancel₀ _ ht]
     have ev:=ap t ht H
     rw[d3] at ev
     have:t*(t*(h₁ t)^2-(g 0 t)^3)=0:=by linear_combination ev
     exact cl.1 ((ca.1 this).resolve_left ht)
    have bp:Tendsto (fun t=>t*(h₁ t)^2-(g 0 t)^3)
     (nhdsWithin 0 {0}ᶜ) (nhds (-(v 0)^3)):=by
     have hc:ContinuousAt (fun t:C_=>t*(h₁ t)^2-(g 0 t)^3) 0:=(continuousAt_id.mul (G.pow 2)).sub ((B 0).pow 3);simpa[br] using hc.tendsto.mono_left eh
    have af:Tendsto (fun t=>t*(h₁ t)^2-(g 0 t)^3)
     (nhdsWithin 0 {0}ᶜ) (nhds 0):=a6.congr' (by
     rw[Filter.EventuallyEq,fH]
     filter_upwards[aj (0:C_) hr] with t H ht
     rw[cP t ht (by simpa[dist_zero_right] using H),ds])
    have fv:v 0=0:=eq_zero_of_pow_eq_zero (neg_eq_zero.1 (cm bp af));ext i;fin_cases i<;>simp[fv,eR]
   have a0:fderiv C_ ψ 0 v=l:=by
    let c:V1 E2 2:=⟨U,V,ψ,ψInv,hU,hV,hmaps,hinv_maps,hlinv,hrinv,hψ_d.continuousOn,hψInv_d.continuousOn⟩;simpa[c,hψ0,v] using bM (c:=c) ⟨hψ_d,hψInv_d⟩ h0U l
   rw[M,bm] at a0
   exact(iI C_) (by simpa[l] using (Jy (· 0) a0).symm)
 · rintro⟨c0,e2⟩;have cV:fderiv C_ P p (Pi.single 0 1)≠0∨fderiv C_ P p (Pi.single 1 1)≠0:=by
    rw[(O p).fderiv]
    by_cases h0:p 0=0
    · right
      have h1:p 1≠0:=fun h1=>e2 (by ext i;fin_cases i<;>simp[h0,h1])
      simpa using bE bL h1
    · left;simpa using bE (by norm_num:(-3:C_)≠0) (dm 2 h0)
   exact(ep (S:=dl) bJ (aS p) c0 (fun z _=>(O z).differentiableAt.differentiableWithinAt) (cl.2 c0) (fun z _=>by simp[dl,P,sub_eq_zero]) cV).1
private lemma gU{t:C_}(ht:t≠0):holTangentSet dl ![t^2,t^3]=(span C_ ({![2*t,3*t^2]}:Set E2):Set E2):=by
 let p:E2:= ![t^2,t^3];let P:E2→C_:=fun z=>z 1^2-z 0^3;have l: ∀z,D3 P
  ((-3*z 0^2)•Q0 (φ:=fun _:Fin 2=>C_) 0+(2*z 1)•Q0 (φ:=fun _:Fin 2=>C_) 1) z:=fun z=>by
  have h1:D3 (fun w:E2=>w 1^2)
   ((2*z 1)•Q0 (φ:=fun _:Fin 2=>C_) 1) z:=by
   simpa[sq,mul_comm] using ((Q0 (φ:=fun _:Fin 2=>C_) 1).hasFDerivAt (x:=z)).pow 2
  have h0:D3 (fun w:E2=>w 0^3)
   ((3*z 0^2)•Q0 (φ:=fun _:Fin 2=>C_) 0) z:=by
   simpa[mul_comm] using ((Q0 (φ:=fun _:Fin 2=>C_) 0).hasFDerivAt (x:=z)).pow 3
  exact(h1.sub h0).congr_fderiv (aw fun v=>by
   simp only[i3,g4,dY,aP,ay]
   ring)
 have B:fderiv C_ P p (Pi.single 0 1)≠0∨fderiv C_ P p (Pi.single 1 1)≠0:=by left;rw[(l p).fderiv];simp[p,ht]
 have H:=(ep (S:=dl) bJ (aS p)
  (by change (t^3)^2=(t^2)^3;ring)
  (fun z _=>(l z).differentiableAt.differentiableWithinAt)
  (by simp[P,p];ring) (fun z _=>by simp[dl,P,sub_eq_zero]) B).2
 rw[H,(l p).fderiv]
 ext v
 simp only[bB,SetLike.mem_coe,kq,FunLike.coe_add,ce,dY,aP,ay,p,aU,a8]
 constructor
 · intro h;refine⟨v 0/(2*t),?_⟩
   have G:2*t≠0:=bE bL ht;ext i;fin_cases i
   · simp;exact dz _ G
   · change (v 0/(2*t))*(3*t^2)=v 1;have M:2*t^3*v 1=3*t^4*v 0:=by linear_combination h
     have I:2*t^3≠0:=bE bL (dm 3 ht);apply aI I
     rw[M];field_simp[G]
 · rintro⟨a,rfl⟩;simp;ring
private lemma gE:Vc (ae 2) dl 1:=by
 refine⟨⟨0,by simp[dl]⟩,⟨{b9},by rw[fl];ext z;simp⟩,?_,by omega,?_,?_⟩
 · rintro Z₁ Z₂ ⟨F₁,rfl⟩ ⟨F₂,rfl⟩ hsub;by_contra hnot;rw[jI] at hnot
   rcases Set.not_subset.1 hnot.1 with⟨ag,M,l⟩;rcases Set.not_subset.1 hnot.2 with⟨ab,O,B⟩;simp only[bB,not_forall] at l B
   rcases l with⟨P,hP,H⟩;rcases B with⟨Q,hQ,G⟩;have bn:b9∣P*Q:=fm fun t=>by
    rcases hsub ((f4 _).2 ⟨t,rfl⟩) with h1|h2
    · simp[map_mul,h1 P hP]
    · simp[map_mul,h2 Q hQ]
   rcases (jL.1 fE).dvd_or_dvd bn with⟨u,rfl⟩|⟨u,rfl⟩
   · apply H;rw[ak,(by rwa[fl] at M:MvPolynomial.eval ag b9=0),bH]
   · apply G;rw[ak,(by rwa[fl] at O:MvPolynomial.eval ab b9=0),bH]
 · rw[g5]
   exact⟨![1,1],by simp[dl],fun h=>dN (Jy (· 0) h)⟩
 · rw[g5]
   intro z hz;by_cases af:z=0
   · subst af;refine mem_closure_iff_seq_limit.2 ⟨fun n=> ![((n+1:ℕ):C_)⁻¹^2,((n+1:ℕ):C_)⁻¹^3],fun n=>⟨(f4 _).2 ⟨_,rfl⟩,fun h=>?_⟩,?_⟩
     · have a0:((n+1:ℕ):C_)≠0:=dc.2 (cg n);exact dm 2 (ix a0) (Jy (· 0) h)
     · have I:Tendsto (fun n:ℕ=>((n+1:ℕ):C_)⁻¹) atTop (nhds 0):=by
        rw[Metric.tendsto_atTop]
        intro ε aK;obtain ⟨N,hN⟩:=h7 ε⁻¹;refine⟨N,fun n hn=>?_⟩
        rw[ac,gw,el]
        have ap:(0:R_)<(n+1:ℕ):=by positivity
        rw[inv_lt_comm₀ ap aK]
        exact lt_trans hN (by exact_mod_cast Nat.lt_succ_of_le hn)
       rw[aT]
       intro i;fin_cases i
       · simpa using I.pow 2
       · simpa using I.pow 3
   · exact gY ⟨hz,af⟩
private def ad(t s:C_):E4:= ![t^2,t^3,-3*t*s,2*s]
private def ah:Set E4:={q|∃t s:C_,q=ad t s}
private lemma c3:ah={q:E4|q 1^2=q 0^3∧4*q 2^2=9*q 0*q 3^2∧2*q 0*q 2+3*q 1*q 3=0}:=by
 ext q
 constructor
 · rintro⟨t,s,rfl⟩;refine⟨?_,?_,?_⟩<;>(simp[ad];ring)
 · rintro⟨h1,h2,h3⟩;by_cases l:q 0=0
   · have M:q 1=0:=e6.1 (by simpa[l] using h1)
     have G:q 2=0:=by
      have:q 2^2=0:=by linear_combination (1/4:C_)*(by simpa[l] using h2:4*q 2^2=0)
      exact e6.1 this
     refine⟨0,q 3/2,?_⟩
     ext i;fin_cases i<;>(simp[ad,l,M,G];try ring)
   · let t:C_:=q 1/q 0;let s:C_:=q 3/2;have B:t^2=q 0:=by dsimp[t];rw[div_pow,h1];field_simp[l]
     have H:t^3=q 1:=by
      calc t^3=t^2*t:=by ring
        _ = q 0*(q 1/q 0):=by rw[B]
        _ = q 1:=ci _ l
     have I:2*s=q 3:=ci _ bL;have G:q 2= -3*t*s:=by
      apply aI (bE bL l)
      have:2*q 0*q 2= -3*q 1*q 3:=by linear_combination h3
      rw[this,←B,←H,←I];ring
     refine⟨t,s,?_⟩
     ext i;fin_cases i<;>simp[ad,B,H,G,I]
open MvPolynomial (X C) in
private lemma er:(ae (2+2)).isZariskiClosed ah:=by
 refine⟨{X 1^2-X 0^3,C 4*X 2^2-C 9*X 0*X 3^2,C 2*X 0*X 2+C 3*X 1*X 3},?_⟩
 rw[c3]
 ext q;simp[sub_eq_zero]
private lemma fT:Injective (fun p:C_×C_=>ad p.1 p.2):=by
 rintro⟨l,G⟩ ⟨t₂,s₂⟩ h;have hs:G=s₂:=aI bL (Jy (· 3) h);have B:l^2=t₂^2:=Jy (· 0) h;have H:l^3=t₂^3:=Jy (· 1) h;have ht:l=t₂:=by
  by_cases h0:l=0
  · exact h0.trans (e6.1 (by simpa[h0] using B.symm)).symm
  · have I:t₂≠0:=fun h2=>h0 (e6.1 (by simpa[h2] using B))
    calc l=l^3/l^2:=by field_simp[h0]
      _ = t₂^3/t₂^2:=by rw[B,H]
      _ = t₂:=by field_simp[I]
 exact h8 ht hs
private lemma di{p₀:C_×C_}{aK:E4}(br:ad p₀.1 p₀.2=aK): ∀ε:R_,0<ε→ ∃δ:R_,0<δ∧ ∀t s:C_,‖ad t s-aK‖<δ→ ‖(t,s)-p₀‖<ε:=by
 intro ε bp;rcases p₀ with⟨B,l⟩;subst br;by_cases G:B=0
 · subst G;let δ:R_:=min (ε^2) (2*ε);have a0:0<δ:=cW (kd bp) (by positivity)
   refine⟨δ,a0,fun t s h=>?_⟩
   have h0: ‖t‖^2<ε^2:=by
    have:=bc (ba (ad t s-ad 0 l) 0)
     (aZ h (az _ _))
    simpa[ad] using this
   have h3:2* ‖s-l‖<2*ε:=by
    have:=bc (ba (ad t s-ad 0 l) 3)
     (aZ h (aL _ _))
    have heq:(2:C_)*s-2*l=2*(s-l):=by ring
    simpa[ad,heq,norm_mul] using this
   have I: ‖t‖<ε:=lt_of_pow_lt_pow_left₀ 2 bp.le h0;have M: ‖s-l‖<ε:=by linarith
   change max ‖t-0‖ ‖s-l‖<ε;simpa[I] using M
 · have ag:0< ‖B^2‖:=dy.2 (dm 2 G);have O:ContinuousAt (fun q:E4=>q 1/q 0) (ad B l):=(continuousAt_apply 1 _).div (continuousAt_apply 0 _) (by simp[ad,G])
   have ab:(ad B l 1)/(ad B l 0)=B:=by simp[ad];field_simp[G]
   rcases Metric.continuousAt_iff.1 O ε bp with⟨af,ap,H⟩;let δ:R_:=min (min af (‖B^2‖/2)) (2*ε);have a0:0<δ:=cW (cW ap (dn ag)) (by positivity)
   refine⟨δ,a0,fun t s h=>?_⟩
   have bn:t≠0:=by
    rintro rfl
    have:=bc (ba (ad 0 s-ad B l) 0)
     (aZ h ((az _ _).trans (aL _ _)))
    simp only[ad,jY,aU,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_sub,norm_neg] at this
    linarith
   have I: ‖t-B‖<ε:=by
    have:=H (show dist (ad t s) (ad B l)<af from aZ (by rwa[bj]) ((az _ _).trans (az _ _)))
    have bK:(ad t s 1)/(ad t s 0)=t:=by simp[ad];field_simp[bn]
    rwa[bK,ab,bj] at this
   have M: ‖s-l‖<ε:=by
    have:=bc (ba (ad t s-ad B l) 3)
     (aZ h (aL _ _))
    have heq:(2:C_)*s-2*l=2*(s-l):=by ring
    simp only[ad,jY,Matrix.cons_val,heq,ff,Complex.norm_ofNat] at this
    linarith
   exact max_lt I M
private lemma fF:smoothConormal aa dl 1={q|∃t s:C_,t≠0∧q=ad t s}:=by
 ext q
 rw[dZ,←aQ,g5]
 constructor
 · rintro⟨⟨M,O⟩,horth⟩;rcases (f4 _).1 M with⟨t,l⟩;have ht:t≠0:=fun h0=>O (by simp[l,h0])
   have hv:(![2*t,3*t^2]:E2)∈holTangentSet dl (aa.proj q):=by
    rw[l,gU ht]
    exact bt (Set.mem_singleton _)
   have h0:=horth _ hv;have G:q 2*(2*t)+q 3*(3*t^2)=0:=by simpa[Fin.sum_univ_two,natAdd] using h0
   let s:C_:=q 3/2;have ab:q 2= -3*t*s:=by
    apply aI (bE bL ht)
    have:q 2*(2*t)= -(q 3*(3*t^2)):=by linear_combination G
    calc 2*t*q 2= -(q 3*(3*t^2)):=by linear_combination G
      _ = 2*t*(-3*t*s):=by dsimp[s];ring
   refine⟨t,s,ht,?_⟩
   have I:q 0=t^2:=Jy (· 0) l;have H:q 1=t^3:=Jy (· 1) l;ext i;fin_cases i<;>(simp[ad,I,H,ab,s];try ring)
 · rintro⟨t,s,ht,rfl⟩;have B:aa.proj (ad t s)= ![t^2,t^3]:=by ext i;fin_cases i<;>rfl
   refine⟨⟨by rw[B];exact(f4 _).2 ⟨t,rfl⟩,fun h=>dm 2 ht (by simpa[B] using Jy (· 0) h)⟩,?_⟩
   rw[B,gU ht]
   intro v hv;rcases kq.1 hv with⟨a,rfl⟩;simp[ad,Fin.sum_univ_two,natAdd];ring
private lemma jT:conormalClosure aa dl 1=ah:=by
 apply Set.Subset.antisymm
 · intro q hq;exact hq ah ⟨er,by
    rw[fF];rintro _ ⟨t,s,_,rfl⟩;exact⟨t,s,rfl⟩⟩
 · have M:IsClosed (conormalClosure aa dl 1):=(ae (2+2)).isClosed_of_zariskiClosed _ ((ae (2+2)).zariskiClosed_sInter _ fun _ h=>h.1);have l:smoothConormal aa dl 1⊆conormalClosure aa dl 1:=fun _ hq _ hZ=>hZ.2 hq;rintro _ ⟨t,s,rfl⟩;by_cases ht:t=0
   · subst ht;refine M.mem_of_tendsto (f:=fun n:ℕ=>ad ((n+1:ℕ):C_)⁻¹ s) (b:=atTop) ?_ (aN fun n=>l ?_)
     · have G:Tendsto (fun n:ℕ=>((n+1:ℕ):C_)⁻¹) atTop (nhds 0):=by
        rw[Metric.tendsto_atTop]
        intro ε I;obtain ⟨N,hN⟩:=h7 ε⁻¹;refine⟨N,fun n hn=>?_⟩
        rw[ac,gw,el]
        have H:(0:R_)<(n+1:ℕ):=by positivity
        rw[inv_lt_comm₀ H I]
        exact lt_trans hN (by exact_mod_cast Nat.lt_succ_of_le hn)
       have B:Continuous (fun z:C_=>ad z s):=eY fun i=>by fin_cases i<;>dsimp[ad]<;>continuity
       exact B.continuousAt.tendsto.comp G
     · rw[fF]
       exact⟨_,s,ix (dc.2 (cg n)),rfl⟩
   · exact l (by rw[fF];exact⟨t,s,ht,rfl⟩)
private lemma bo{l B:C_}(hy:l≠0∨B≠0):Vb ah 2 (ad l B)∧holTangentSet ah (ad l B)=(span C_ ({![2*l,3*l^2,-3*B,0],![0,0,-3*l,2]}:Set E4):Set E4):=by
 let I:=ad l B;let H:E4:= ![2*l,3*l^2,-3*B,0];let O:E4:= ![0,0,-3*l,2];let ab:E4:=if l≠0 then ![0,1,0,0] else ![1,0,0,0];let af:E4:=if l≠0 then ![0,0,1,0] else ![0,1,0,0];let Φ:E4→E4:=fun w=>ad (l+w 0) (B+w 1)+w 2•ab+w 3•af;have ev:Φ 0=I:=by simp[Φ,I]
 have bn: ∀w:E4,HasStrictFDerivAt Φ
  ((Q0 (φ:=fun _:Fin (2+2)=>C_) 0).smulRight ![2*(l+w 0),3*(l+w 0)^2,-3*(B+w 1),0]+(Q0 (φ:=fun _:Fin (2+2)=>C_) 1).smulRight ![0,0,-3*(l+w 0),2]+(Q0 (φ:=fun _:Fin (2+2)=>C_) 2).smulRight ab+(Q0 (φ:=fun _:Fin (2+2)=>C_) 3).smulRight af) w:=by
  intro w;have h0:=((Q0 (φ:=fun _:Fin (2+2)=>C_) 0).hasStrictFDerivAt (x:=w)).const_add l;have h1:=((Q0 (φ:=fun _:Fin (2+2)=>C_) 1).hasStrictFDerivAt (x:=w)).const_add B;have h2:=(Q0 (φ:=fun _:Fin (2+2)=>C_) 2).hasStrictFDerivAt (x:=w);have h3:=(Q0 (φ:=fun _:Fin (2+2)=>C_) 3).hasStrictFDerivAt (x:=w);let ch:Fin (2+2)→(E4 →L[C_] C_):=fun i=>(Qa i).comp
   ((Q0 (φ:=fun _:Fin (2+2)=>C_) 0).smulRight ![2*(l+w 0),3*(l+w 0)^2,-3*(B+w 1),0]+(Qa 1).smulRight ![0,0,-3*(l+w 0),2]+(Qa 2).smulRight ab+(Qa 3).smulRight af)
  have hC:HasStrictFDerivAt Φ (pi ch) w:=j8.2 fun i=>by
   fin_cases i
   · exact(((h0.pow 2).add (h2.mul_const (ab 0))).add (h3.mul_const (af 0))).congr_fderiv (aw fun u=>by simp[ch,sq];ring)
   · exact(((h0.pow 3).add (h2.mul_const (ab 1))).add (h3.mul_const (af 1))).congr_fderiv (aw fun u=>by simp[ch];ring)
   · exact((((h0.const_mul (-3)).mul h1).add (h2.mul_const (ab 2))).add (h3.mul_const (af 2))).congr_fderiv (aw fun u=>by simp[ch];ring)
   · exact(((h1.const_mul 2).add (h2.mul_const (ab 3))).add (h3.mul_const (af 3))).congr_fderiv (aw fun u=>by simp[ch];ring)
  exact hC.congr_fderiv (aw fun u=>by ext i;rfl)
 have cQ:D2 Φ:=fun w=>(bn w).differentiableAt;let aK:Set E4:=if l≠0 then {w|l+w 0≠0} else {w|B+w 1≠0};have bK:IsOpen aK:=by
  dsimp only[aK];split_ifs
  · exact isOpen_ne_fun (continuous_const.add (ai 0)) aq
  · exact isOpen_ne_fun (continuous_const.add (ai 1)) aq
 have br:(0:E4)∈aK:=by
  dsimp only[aK];split_ifs with ht
  · simpa using ht
  · simpa using hy.resolve_left ht
 have eR: ∀w∈aK,∃M:E4 ≃L[C_] E4,HasStrictFDerivAt Φ (M:E4 →L[C_] E4) w:=by
  intro w hw;let tw:=l+w 0;let sw:=B+w 1;let A:=(Q0 0).smulRight ![2*tw,3*tw^2,-3*sw,0]+(Q0 (φ:=fun _:Fin (2+2)=>C_) 1).smulRight ![0,0,-3*tw,2]+(Q0 (φ:=fun _:Fin (2+2)=>C_) 2).smulRight ab+(Q0 (φ:=fun _:Fin (2+2)=>C_) 3).smulRight af;by_cases ht:l≠0
  · have hm:tw≠0:=by simpa[aK,ht,tw] using hw
    let p0:=Q0 (φ:=fun _:Fin (2+2)=>C_) (0:Fin (2+2));let p1:=Q0 (φ:=fun _:Fin (2+2)=>C_) (1:Fin (2+2));let p2:=Q0 (φ:=fun _:Fin (2+2)=>C_) (2:Fin (2+2));let p3:=Q0 (φ:=fun _:Fin (2+2)=>C_) (3:Fin (2+2));let u0:=(2*tw)⁻¹•p0;let u1:=(2:C_)⁻¹•p3;let Ai:E4 →L[C_] E4:=pi
     ![u0,u1,p1-(3*tw^2)•u0,p2+(3*sw)•u0+(3*tw)•u1]
    have hh:ab= ![0,1,0,0]:=bP ht;have hj:af= ![0,0,1,0]:=bP ht;have d2: ∀v:E4,Ai v= ![(2*tw)⁻¹*v 0,(2:C_)⁻¹*v 3,v 1-3*tw^2*((2*tw)⁻¹*v 0),v 2+3*sw*((2*tw)⁻¹*v 0)+3*tw*((2:C_)⁻¹*v 3)]:=fun v=>by
     ext i;fin_cases i
     · change u0 v=_;simp only[u0,p0,dY,aP,ay];rfl
     · change u1 v=_;simp only[u1,p3,dY,aP,ay];rfl
     · change (p1-(3*tw^2)•u0) v=_;simp only[u0,p0,p1,i3,dY,aP,ay];rfl
     · change (p2+(3*sw)•u0+(3*tw)•u1) v=_;simp only[u0,u1,p0,p2,p3,g4,dY,aP,ay];rfl
    have da: ∀v:E4,A v=v 0• ![2*tw,3*tw^2,-3*sw,0]+v 1• ![0,0,-3*tw,2]+v 2• ![0,1,0,0]+v 3• ![0,0,1,0]:=fun v=>by simp only[A,hh,hj,g4,kc,aP]
    refine⟨equivOfInverse A Ai (fun u=>by
     rw[da,d2];ext i;fin_cases i<;>(simp only[ce,bf,ay];dsimp;field_simp[hm];ring))
     (fun u=>by
      rw[d2,da];ext i;fin_cases i<;>(simp only[ce,bf,ay];dsimp;field_simp[hm];ring)),bn w⟩
  · have hn:sw≠0:=by dsimp only[aK] at hw;rw[aY ht] at hw;exact hw
    let p0:=Q0 (φ:=fun _:Fin (2+2)=>C_) (0:Fin (2+2));let p1:=Q0 (φ:=fun _:Fin (2+2)=>C_) (1:Fin (2+2));let p2:=Q0 (φ:=fun _:Fin (2+2)=>C_) (2:Fin (2+2));let p3:=Q0 (φ:=fun _:Fin (2+2)=>C_) (3:Fin (2+2));let u1:=(2:C_)⁻¹•p3;let u0:=(-3*sw)⁻¹•(p2+(3*tw)•u1);let Ai:E4 →L[C_] E4:=pi ![u0,u1,p0-(2*tw)•u0,p1-(3*tw^2)•u0];have hh:ab= ![1,0,0,0]:=by dsimp[ab];exact aY ht
    have hj:af= ![0,1,0,0]:=by dsimp[af];exact aY ht
    have d2: ∀v:E4,Ai v= ![(-3*sw)⁻¹*(v 2+3*tw*((2:C_)⁻¹*v 3)),(2:C_)⁻¹*v 3,v 0-2*tw*((-3*sw)⁻¹*(v 2+3*tw*((2:C_)⁻¹*v 3))),v 1-3*tw^2*((-3*sw)⁻¹*(v 2+3*tw*((2:C_)⁻¹*v 3)))]:=fun v=>by
     ext i;fin_cases i
     · change u0 v=_;simp only[u0,u1,p2,p3,g4,dY,aP,ay];rfl
     · change u1 v=_;simp only[u1,p3,dY,aP,ay];rfl
     · change (p0-(2*tw)•u0) v=_;simp only[u0,u1,p0,p2,p3,i3,g4,dY,aP,ay];rfl
     · change (p1-(3*tw^2)•u0) v=_;simp only[u0,u1,p1,p2,p3,i3,g4,dY,aP,ay];rfl
    have da: ∀v:E4,A v=v 0• ![2*tw,3*tw^2,-3*sw,0]+v 1• ![0,0,-3*tw,2]+v 2• ![1,0,0,0]+v 3• ![0,1,0,0]:=fun v=>by simp only[A,hh,hj,g4,kc,aP]
    refine⟨equivOfInverse A Ai (fun u=>by
     rw[da,d2];ext i;fin_cases i<;>(simp only[ce,bf,ay];dsimp;field_simp[hn];ring))
     (fun u=>by
      rw[d2,da];ext i;fin_cases i<;>(simp only[ce,bf,ay];dsimp;field_simp[hn];ring)),bn w⟩
 obtain ⟨M₀,bp⟩:=eR 0 br;let φ:=bp.toOpenPartialHomeomorph Φ;have ap:(φ:E4→E4)=Φ:=bp.toOpenPartialHomeomorph_coe;let V₀:Set E4:=φ.source∩aK;have cw:IsOpen V₀:=φ.open_source.inter bK;have cP:(0:E4)∈V₀:=⟨bp.mem_toOpenPartialHomeomorph_source,br⟩;rcases cS.1 cw 0 cP with⟨r,hr,G⟩;obtain ⟨δ,hF,c0⟩:=di (p₀:=(l,B)) rfl r hr;let U:Set E4:=(φ '' ball 0 r)∩ball I δ;have cV:IsOpen U:=(φ.isOpen_image_of_subset_source bq
  (fun w hw=>(G hw).1)).inter bq
 have d3:I∈U:=⟨⟨0,av hr,by rw[ap,ev]⟩,av hF⟩
 let V:Set E4:=ball 0 r∩φ ⁻¹' ball I δ;have db:IsOpen V:=(φ.continuousOn.mono fun w hw=>(G hw).1).isOpen_inter_preimage
  bq bq
 have d1:D0 φ.symm U:=by
  rintro _ ⟨⟨w,ag,rfl⟩,_⟩;obtain ⟨Mw,hk⟩:=eR w (G ag).2;have hA:D3 φ (Mw:E4 →L[C_] E4)
   (φ.symm (φ w)):=by
   rw[φ.left_inv (G ag).1,ap];exact hk.hasFDerivAt
  exact(φ.hasFDerivAt_symm (φ.map_source (G ag).1) hA).differentiableAt.differentiableWithinAt
 have e1:Vb ah 2 I:=⟨by omega,⟨l,B,rfl⟩,U,V,φ.symm,Φ,cV,db,d3,
  by rw[←ev,←ap,φ.left_inv cP.1],fun _ ⟨⟨w,ag,a0⟩,hqδ⟩=>by
   rw[←a0,φ.left_inv (G ag).1]
   exact⟨ag,by change φ w∈ball I δ;rwa[a0]⟩,fun w ⟨ag,hφδ⟩=>⟨⟨w,ag,congrFun ap w⟩,by rw[←congrFun ap w];exact hφδ⟩,fun _ ⟨⟨w,ag,a0⟩,_⟩=>by rw[←a0,φ.left_inv (G ag).1,ap],fun w ⟨ag,_⟩=>by rw[←ap,φ.left_inv (G ag).1],d1,cQ.differentiableOn,fun q hz=>by
   rcases hz with⟨⟨w,ag,a0⟩,hqδ⟩;have hl:φ.symm q=w:=by rw[←a0,φ.left_inv (G ag).1]
   rw[hl]
   constructor
   · rintro⟨t,s,rfl⟩;have hq: ‖(t,s)-(l,B)‖<r:=c0 t s (by simpa[dist_eq_norm,I] using hqδ)
     let w':E4:= ![t-l,s-B,0,0];have hu:w'∈ball (0:E4) r:=by
      rw[aH,ac,gg hr]
      intro i;fin_cases i
      · exact bc (dO _ _) hq
      · exact bc (dV _ _) hq
      · simpa[w'] using hr
      · simpa[w'] using hr
     have e3:φ w'=ad t s:=by rw[ap];simp[Φ,w']
     have ho:w=w':=φ.injOn (G ag).1 (G hu).1 (a0.trans e3.symm);intro i hi;rw[ho];fin_cases i
     · exact absurd hi (by norm_num)
     · exact absurd hi (by norm_num)
     · simp[w']
     · simp[w']
   · intro eq;have hB:w 2=0:=eq 2 (by norm_num)
     have hG:w 3=0:=eq 3 (by norm_num)
     rw[←a0,ap]
     exact⟨l+w 0,B+w 1,by simp[Φ,hB,hG]⟩⟩
 refine⟨e1,?_⟩
 obtain ⟨b,hI,gn⟩:=bN e1;have hc:H∈holTangentSet ah I:=by
  let γ:C_→E4:=fun z=>ad (l+z) B;have hd:HasDerivAt γ H 0:=by
   have h0:HasDerivAt (fun z:C_=>l+z) 1 0:=by simpa using (bg (0:C_)).const_add l
   have e2:D3 γ (pi fun i=>smulRight (1:C_ →L[C_] C_) (H i)) 0:=de.2 fun i=>by
    fin_cases i
    · exact((h0.pow 2).congr_deriv (by simp[H,sq])).hasFDerivAt
    · exact((h0.pow 3).congr_deriv (by simp[H])).hasFDerivAt
    · exact(((h0.const_mul (-3)).mul_const B).congr_deriv (by simp[H])).hasFDerivAt
    · exact(cz (0:C_) (2*B)).hasFDerivAt
   simpa using e2.hasDerivAt
  exact⟨γ,by simp[γ,I],aN fun z=>⟨l+z,B,rfl⟩,hd.differentiableAt,by rw[hd.hasFDerivAt.fderiv];simp⟩
 have hf:O∈holTangentSet ah I:=by
  let γ:C_→E4:=fun z=>ad l (B+z);have hd:HasDerivAt γ O 0:=by
   have h1:HasDerivAt (fun z:C_=>B+z) 1 0:=by simpa using (bg (0:C_)).const_add B
   have e2:D3 γ (pi fun i=>smulRight (1:C_ →L[C_] C_) (O i)) 0:=de.2 fun i=>by
    fin_cases i
    · exact(cz (0:C_) (l^2)).hasFDerivAt
    · exact(cz (0:C_) (l^3)).hasFDerivAt
    · exact((h1.const_mul (-3*l)).congr_deriv (by simp[O])).hasFDerivAt
    · exact((h1.const_mul 2).congr_deriv (by simp[O])).hasFDerivAt
   simpa using e2.hasDerivAt
  exact⟨γ,by simp[γ,I],aN fun z=>⟨l,B+z,rfl⟩,hd.differentiableAt,by rw[hd.hasFDerivAt.fderiv];simp⟩
 let E:=span C_ (Set.range b);let F:=span C_ ({H,O}:Set E4);have hH:F≤E:=fd.2 (by
  intro x hx;rcases hx with rfl|rfl
  · rw[gn];exact hc
  · rw[gn];exact hf)
 have ha:LinearIndependent C_ ![H,O]:=by
  rw[bD]
  intro g hg;have hp:g 1=0:=by
   have:=Jy (· 3) hg
   simp[Fin.sum_univ_two,H,O] at this;exact this
  have hL:g 0=0:=by
   rcases hy with ht|hs
   · have:=Jy (· 0) hg
     simp[Fin.sum_univ_two,H,O,hp,ht] at this;exact this
   · have:=Jy (· 2) hg
     simp[Fin.sum_univ_two,H,O,hp,hs] at this;exact this
  intro j;fin_cases j<;>assumption
 have fv:Set.range ![H,O]=({H,O}:Set E4):=by ext x;simp[or_comm]
 have he:finrank C_ F=2:=by
  have hv:F=span C_ (Set.range ![H,O]):=Jy (span C_) fv.symm
  rw[hv,cu ha,Fintype.card_fin]
 have hb:finrank C_ E=2:=by dsimp[E];rw[cu hI,Fintype.card_fin]
 have hD:F=E:=Submodule.eq_of_le_of_finrank_eq hH (he.trans hb.symm);change holTangentSet ah I=(F:Set E4);rw[←gn,hD]
private lemma bO:regLocus (ae (2+2)) ah 2=ah\{0}:=by
 ext q
 rw[aQ]
 constructor
 · intro db;refine⟨db.2.1,?_⟩
   rintro rfl;rcases db with⟨_,_,U,V,ψ,ψInv,hU,hV,h0U,hψ0,hmaps,hinv_maps,hlinv,hrinv,hψ_d,hψInv_d,hiff⟩;have ev:(0:E4)∈V:=hψ0▸hmaps h0U;have O: ∀w:E4,w 2=0→w 3=0→(fderiv C_ ψInv 0 w) 0=0∧(fderiv C_ ψInv 0 w) 1=0∧(fderiv C_ ψInv 0 w) 2=0:=by
    intro w hb hf;let γ:C_→E4:=fun t=>ψInv (t•w);let v:=fderiv C_ ψInv 0 w;have e1: ∀ᶠ t:C_ in nhds 0,t•w∈V:=((continuous_id.smul aq).continuousAt).preimage_mem_nhds
     (by simpa using hV.mem_nhds ev)
    rcases bb.1 e1 with⟨r,hr,eR⟩;have d1:D0 γ (ball 0 r):=hψInv_d.comp (fun t _=>((b0 t).smul_const w).differentiableAt.differentiableWithinAt)
     (fun t ht=>eR (by simpa[dist_zero_right] using ht))
    have da:γ 0=0:=by change ψInv ((0:C_)•w)=0;rw[jw];exact(Jy ψInv hψ0.symm).trans (hlinv 0 h0U)
    have H: ∀t:C_,‖t‖<r→(γ t 1)^2=(γ t 0)^3∧4*(γ t 2)^2=9*(γ t 0)*(γ t 3)^2:=by
     intro t l;have fv:=eR (by simpa[dist_zero_right] using l)
     have a0:γ t∈ah:=(hiff (γ t) (hinv_maps fv)).2 fun i hi=>by
      rw[hrinv _ fv];fin_cases i
      · simp at hi
      · simp at hi
      · simp[hb]
      · simp[hf]
     rw[c3] at a0
     exact⟨a0.1,a0.2.1⟩
    have ag: ∀i,HasDerivAt (fun t=>γ t i) (v i) 0:=fun i=>by
     have h1:HasDerivAt (fun t:C_=>t•w) w 0:=by simpa using (bg (0:C_)).smul_const w
     have h2:=(by simpa using (hψInv_d.differentiableAt (hV.mem_nhds ev)).hasFDerivAt :
      D3 ψInv (fderiv C_ ψInv 0) ((0:C_)•w)).comp_hasDerivAt 0 h1
     exact(Q0 (φ:=fun _:Fin (2+2)=>C_) i).hasFDerivAt.comp_hasDerivAt 0 h2
    let g:Fin (2+2)→C_→C_:=fun i=>dslope (fun t=>γ t i) 0;have cP: ∀i,g i 0=v i:=fun i=>by change dslope (fun t=>γ t i) 0 0=v i;rw[j6,(ag i).deriv]
    have G: ∀i,ContinuousAt (g i) 0:=fun i=>h6.2 (ag i).differentiableAt;have I: ∀i t,γ t i=t*g i t:=fun i t=>by
     by_cases ht:t=0
     · simp[ht,da]
     · simp[g,dslope_of_ne _ ht,slope_def_field,da,mul_div_cancel₀ _ ht]
    have bK: ∀t:C_,t≠0→ ‖t‖<r→(g 1 t)^2=t*(g 0 t)^3:=by
     intro t ht l;have h1:=(H t l).1;rw[I 1 t,I 0 t] at h1
     have:t^2*((g 1 t)^2-t*(g 0 t)^3)=0:=by linear_combination h1
     exact cl.1 ((ca.1 this).resolve_left (dm 2 ht))
    have ha:v 1=0:=by
     have br:Tendsto (fun t=>(g 1 t)^2-t*(g 0 t)^3)
      (nhdsWithin 0 {0}ᶜ) (nhds ((v 1)^2)):=by
      have hc:ContinuousAt (fun t=>g 1 t^2-t*g 0 t^3) 0:=ContinuousAt.sub ((G 1).pow 2) (continuousAt_id.mul ((G 0).pow 3));simpa[cP] using hc.tendsto.mono_left eh
     have bp:Tendsto (fun t=>(g 1 t)^2-t*(g 0 t)^3)
      (nhdsWithin 0 {0}ᶜ) (nhds 0):=a6.congr' (by
      rw[Filter.EventuallyEq,fH]
      filter_upwards[aj (0:C_) hr] with t l ht
      rw[bK t ht (by simpa[dist_zero_right] using l),ds])
     exact e6.1 (cm br bp)
    have hd:v 2=0:=by
     have eq: ∀t:C_,t≠0→ ‖t‖<r→4*(g 2 t)^2=9*t*g 0 t*(g 3 t)^2:=by
      intro t ht l;have h2:=(H t l).2;rw[I 2 t,I 0 t,I 3 t] at h2
      have:t^2*(4*(g 2 t)^2-9*t*g 0 t*(g 3 t)^2)=0:=by linear_combination h2
      exact cl.1 ((ca.1 this).resolve_left (dm 2 ht))
     have br:Tendsto (fun t=>4*(g 2 t)^2-9*t*g 0 t*(g 3 t)^2)
      (nhdsWithin 0 {0}ᶜ) (nhds (4*(v 2)^2)):=by
      have hc:ContinuousAt (fun t=>4*g 2 t^2-9*t*g 0 t*g 3 t^2) 0:=ContinuousAt.sub (continuousAt_const.mul ((G 2).pow 2))
       (((continuousAt_const.mul kr).mul (G 0)).mul ((G 3).pow 2))
      simpa[cP] using hc.tendsto.mono_left eh
     have bp:Tendsto (fun t=>4*(g 2 t)^2-9*t*g 0 t*(g 3 t)^2)
      (nhdsWithin 0 {0}ᶜ) (nhds 0):=a6.congr' (by
      rw[Filter.EventuallyEq,fH]
      filter_upwards[aj (0:C_) hr] with t l ht
      rw[eq t ht (by simpa[dist_zero_right] using l),ds])
     have h4:=cm br bp;exact e6.1 ((ca.1 h4).resolve_left (by norm_num))
    have hh:v 0=0:=by
     have he:D0 (fun t=>γ t 1) (ball 0 r):=(Q0 (φ:=fun _:Fin (2+2)=>C_) 1).differentiable.comp_differentiableOn d1;have d2:D1 (g 1) 0:=((co
      (Metric.isOpen_ball.mem_nhds (av hr))).2 he).differentiableAt
      (Metric.isOpen_ball.mem_nhds (av hr))
     let h₁:=dslope (g 1) 0;have aK:ContinuousAt h₁ 0:=h6.2 d2;have d3: ∀t:C_,t≠0→ ‖t‖<r→ t*(h₁ t)^2=(g 0 t)^3:=by
      intro t ht l;have e3:g 1 t=t*h₁ t:=by simp[h₁,dslope_of_ne _ ht,slope_def_field,cP 1,ha,mul_div_cancel₀ _ ht]
      have gn:=bK t ht l;rw[e3] at gn
      have:t*(t*(h₁ t)^2-(g 0 t)^3)=0:=by linear_combination gn
      exact cl.1 ((ca.1 this).resolve_left ht)
     have br:Tendsto (fun t=>t*(h₁ t)^2-(g 0 t)^3)
      (nhdsWithin 0 {0}ᶜ) (nhds (-(v 0)^3)):=by
      have hc:ContinuousAt (fun t=>t*h₁ t^2-g 0 t^3) 0:=ContinuousAt.sub (continuousAt_id.mul (aK.pow 2)) ((G 0).pow 3);simpa[cP] using hc.tendsto.mono_left eh
     have bp:Tendsto (fun t=>t*(h₁ t)^2-(g 0 t)^3)
      (nhdsWithin 0 {0}ᶜ) (nhds 0):=a6.congr' (by
      rw[Filter.EventuallyEq,fH]
      filter_upwards[aj (0:C_) hr] with t l ht
      rw[d3 t ht (by simpa[dist_zero_right] using l),ds])
     exact eq_zero_of_pow_eq_zero (neg_eq_zero.1 (cm br bp))
    exact⟨hh,ha,hd⟩
   let c0:=fderiv C_ ψInv 0 (Pi.single 0 1);let B:=fderiv C_ ψInv 0 (Pi.single 1 1);obtain ⟨cV,cQ,cw⟩:=O (Pi.single 0 1) (by simp) (by simp)
   obtain ⟨af,ab,ap⟩:=O (Pi.single 1 1) (by simp) (by simp)
   let w:E4:=B 3•Pi.single 0 1-c0 3•Pi.single 1 1;have e2:fderiv C_ ψInv 0 w=0:=by
    simp only[w,et,aO]
    ext i;fin_cases i <;>
     simp[c0,B,cV,cQ,cw,af,ab,ap,mul_comm]
   have bn:fderiv C_ ψ 0 (fderiv C_ ψInv 0 w)=w:=by
    let c:V1 E4 (2+2):=⟨U,V,ψ,ψInv,hU,hV,hmaps,hinv_maps,hlinv,hrinv,hψ_d.continuousOn,hψInv_d.continuousOn⟩;simpa[c,hψ0] using bM (c:=c) ⟨hψ_d,hψInv_d⟩ h0U w
   rw[e2,bm] at bn
   have ch:B 3=0:=by simpa[w] using (Jy (· 0) bn).symm
   have M:B=0:=by
    ext i;fin_cases i
    · exact af
    · exact ab
    · exact ap
    · exact ch
   have h1:fderiv C_ ψ 0 B=Pi.single 1 1:=by
    let c:V1 E4 (2+2):=⟨U,V,ψ,ψInv,hU,hV,hmaps,hinv_maps,hlinv,hrinv,hψ_d.continuousOn,hψInv_d.continuousOn⟩;simpa[c,hψ0,B] using bM (c:=c) ⟨hψ_d,hψInv_d⟩ h0U (Pi.single 1 1)
   rw[M,bm] at h1
   exact(iI C_) (by simpa using (Jy (· 1) h1).symm)
 · rintro⟨⟨t,s,rfl⟩,hne0⟩;have hj:t≠0∨s≠0:=by
    by_contra h;rw[jI] at h
    exact hne0 (by simp[ad,Classical.not_not.1 h.1,Classical.not_not.1 h.2])
   exact(bo hj).1
open MvPolynomial (X eval) in
private lemma aB:Vd aa ah:=by
 have l: ∀Z,IsAffineAlgSet Z→IsAffineAlgSet {x:E2|ad (x 0) (x 1)∈Z}:=by
  rintro Z ⟨F,rfl⟩;let B:MV (Fin (2+2)) C_ →ₐ[C_] A2:=aeval ![X 0^2,X 0^3,MvPolynomial.C (-3)*X 0*X 1,MvPolynomial.C 2*X 1];refine⟨B '' F,iF fun x=>?_⟩
  have af: ∀P,eval x (B P)=eval (ad (x 0) (x 1)) P:=fun P=>by
   induction P using MvPolynomial.induction_on with
  |C a=>simp[B]
  |add r s hr hs=>simp[map_add,hr,hs]
  |mul_X r k hr =>
    rw[ak,ak,hr,ak]
    fin_cases k<;>simp[B,ad]
  simp only[bB,i9,forall_exists_index,and_imp,fw,af]
 refine ea ⟨⟨0,0,0,by ext i;fin_cases i<;>simp[ad]⟩,er,?_,by omega,?_,?_⟩ ?_ ?_
 · intro Z₁ Z₂ G H M;have ab:Set.univ⊆{x:E2|ad (x 0) (x 1)∈Z₁} ∪
    {x:E2|ad (x 0) (x 1)∈Z₂}:=fun x _=>M ⟨x 0,x 1,rfl⟩
   rcases (ae 2).zariski_irred _ _ (l Z₁ G) (l Z₂ H) ab with
    h1|h2
   · left;rintro _ ⟨t,s,rfl⟩;exact Set.eq_univ_iff_forall.1 h1 ![t,s]
   · right;rintro _ ⟨t,s,rfl⟩;exact Set.eq_univ_iff_forall.1 h2 ![t,s]
 · rw[bO]
   exact⟨ad 0 1,⟨0,1,rfl⟩,fun h=>by have:=Jy (· 3) h;simp[ad] at this⟩
 · rw[bO]
   rintro q ⟨t,s,rfl⟩;by_cases h0:ad t s=0
   · rw[h0]
     refine mem_closure_iff_seq_limit.2 ⟨fun n=>ad 0 ((n+1:ℕ):C_)⁻¹,fun n=>⟨⟨0,_,rfl⟩,fun h=>?_⟩,?_⟩
     · have I:((n+1:ℕ):C_)≠0:=dc.2 (cg n);exact bE bL (ix I) (Jy (· 3) h)
     · rw[aT];intro i;fin_cases i
       · simp[ad]
       · simp[ad]
       · simp[ad]
       · dsimp only[d9]
         rw[Metric.tendsto_atTop]
         intro ε ag;obtain ⟨N,hN⟩:=h7 (2/ε);refine⟨N,fun n hn=>?_⟩
         change dist ((2:C_)*((n+1:ℕ):C_)⁻¹) 0<ε
         rw[ac,ff,gw,Complex.norm_ofNat,el]
         have O:(0:R_)<(n+1:ℕ):=by positivity
         rw[show (2:R_)*((n+1:ℕ):R_)⁻¹=2/(n+1:ℕ) from div_eq_mul_inv _ _,gy O]
         have:=(gy ag).1 hN
         have bp:(N:R_)<(n+1:ℕ):=by exact_mod_cast Nat.lt_succ_of_le hn
         nlinarith
   · exact gY ⟨⟨t,s,rfl⟩,h0⟩
 · rintro _ ⟨t,s,rfl⟩ a _;refine⟨t,a*s,?_⟩
   ext i;fin_cases i<;>simp[aa,cotPair,addCases,ad]<;>ring
 · intro q hq u hu w hw
   rw[bO] at hq
   rcases hq with⟨⟨t,s,rfl⟩,hne0⟩;have I:t≠0∨s≠0:=by
    by_contra h;rw[jI] at h
    exact hne0 (by simp[ad,Classical.not_not.1 h.1,Classical.not_not.1 h.2])
   rw[(bo I).2] at hu hw
   let a0:E4:= ![2*t,3*t^2,-3*s,0];let aK:E4:= ![0,0,-3*t,2];rcases Submodule.mem_span_pair.1 hu with⟨bn,ap,rfl⟩;rcases Submodule.mem_span_pair.1 hw with⟨c₁,c₂,rfl⟩;simp[canonicalSymplectic,Fin.sum_univ_two,castAdd,natAdd];ring
open MvPolynomial (X C) in
private def j9:PL P_ →ₐ[C_] A2 where
 toRingHom:=eval₂RingHom (eval₂RingHom C (X 0)) (X 1)
 commutes' c:=by simp
open Polynomial (C X) in
private def aE:A2 ≃ₐ[C_] PL P_:=AlgEquiv.ofAlgHom (aeval ![C X,X]) j9 (Polynomial.algHom_ext' (Polynomial.algHom_ext (by
 change aeval (![C X,X]:Fin 2→PL P_) (Polynomial.eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1) (C X))=C X;simp))
 (by
  change aeval (![C X,X]:Fin 2→PL P_) (Polynomial.eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1) X)=X;simp))
 (ek fun i=>by
  fin_cases i
  · simp only[AlgHom.comp_apply,AlgHom.id_apply,Fin.zero_eta,Fin.isValue,ax,aU]
    exact(bv _ _).trans (dH _ _)
  · simp only[AlgHom.comp_apply,AlgHom.id_apply,Fin.mk_one,Fin.isValue,ax,a8]
    exact dH _ _)
private lemma bQ(P:A2)(x y:C_):((aE P).map (evalRingHom x)).eval y=MvPolynomial.eval ![x,y] P:=by
 induction P using MvPolynomial.induction_on with
|C c=>simp[aE]
|add p q hp hq=>simp[map_add,Polynomial.eval_add,hp,hq]
|mul_X p i hp =>
  rw[ak,jC,cJ,hp,ak]
  fin_cases i<;>simp[aE]
open Polynomial (C) in
private lemma fG{Q R:A2}(hQ:Irreducible Q)(br: ¬Q∣R):{x:C_|∃y:C_,MvPolynomial.eval ![x,y] Q=0∧MvPolynomial.eval ![x,y] R=0}.Finite:=by
 let q:PL P_:=aE Q;let r:PL P_:=aE R;have l:Irreducible q:=(MulEquiv.irreducible_iff (aE.toRingEquiv.toMulEquiv)).2 hQ;have ha: ¬q∣r:=fun ⟨u,hu⟩=>br ⟨aE.symm u,aE.injective (by simp[map_mul,q,r,hu])⟩
 by_cases ag:q.natDegree=0
 · rw[c6 ag] at l
   let G:P_:=q.coeff 0;have O:G≠0:=fun h0=>l.ne_zero (by simp[G,h0])
   refine(G.finite_setOfPred_isRoot O).subset ?_
   rintro x ⟨y,hQxy,_⟩;have cQ:=bQ Q x y;change ((q.map (evalRingHom x)).eval y)=_ at cQ
   rw[c6 ag,hQxy] at cQ
   simpa[G,Polynomial.IsRoot] using cQ
 · have eq:0<q.natDegree:=dK ag;have ap:q.IsPrimitive:=by
    rw[Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro c hc;rcases hc with⟨u,hu⟩;rcases l.isUnit_or_isUnit hu with hcu|huu
    · exact Polynomial.isUnit_C.1 hcu
    · have h0:q.natDegree=0:=by
       rw[hu]
       exact Nat.eq_zero_of_le_zero ((a9 c u).trans (Polynomial.natDegree_eq_zero_of_isUnit huu).le)
      omega
   let K:=FractionRing P_;let ι:=algebraMap P_ K;have ab:Irreducible (q.map ι):=(Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map ap).1 l;have B: ¬(q.map ι∣r.map ι):=fun hd=>ha ((ap.dvd_iff_fraction_map_dvd_fraction_map K).2 hd);have eR:IsCoprime (q.map ι) (r.map ι):=by
    let g:=EuclideanDomain.gcd (q.map ι) (r.map ι);have gn:g∣q.map ι:=EuclideanDomain.gcd_dvd_left _ _;have he:g∣r.map ι:=EuclideanDomain.gcd_dvd_right _ _;have fv:IsUnit g:=by
     rcases gn with⟨v,hv⟩;rcases ab.isUnit_or_isUnit hv with h1|h2
     · exact h1
     · exfalso;apply B
       rcases h2.exists_right_inv with⟨w,hw⟩;exact(show q.map ι∣g from⟨w,by rw[hv,bF,hw,b3]⟩).trans he
    rcases fv.exists_right_inv with⟨u,hu⟩;refine⟨u*EuclideanDomain.gcdA (q.map ι) (r.map ι),u*EuclideanDomain.gcdB (q.map ι) (r.map ι),?_⟩
    have e2:g=q.map ι*EuclideanDomain.gcdA (q.map ι) (r.map ι)+r.map ι*EuclideanDomain.gcdB (q.map ι) (r.map ι):=EuclideanDomain.gcd_eq_gcd_ab _ _
    calc u*EuclideanDomain.gcdA (q.map ι) (r.map ι)*q.map ι+u*EuclideanDomain.gcdB (q.map ι) (r.map ι)*r.map ι
        = g*u:=by rw[e2];ring
      _ = 1:=hu
   rcases eR with⟨aK,bK,hi⟩;have H: ∀p:PL K,∃(d:P_) (p':PL P_),d≠0∧p'.map ι=C (ι d)*p:=by
    intro p;induction p using Polynomial.induction_on' with
   |add p₁ p₂ ih₁ ih₂ =>
     rcases ih₁ with⟨bp,d1,d3,h1⟩;rcases ih₂ with⟨bn,d2,cV,h2⟩;refine⟨bp*bn,C bn*d1+C bp*d2,bE d3 cV,?_⟩
     simp only[kf,jC,ko,h1,h2,ak]
     ring
   |monomial n c =>
     obtain ⟨⟨ev,I⟩,hcd⟩:=IsLocalization.surj (nonZeroDivisors P_) c;have af:(I:P_)≠0:=mem_nonZeroDivisors_iff_ne_zero.1 I.2;have e1:ι (I:P_)*c=ι ev:=by dsimp only[ι];rw[cj];exact hcd
     refine⟨I,Polynomial.monomial n ev,af,?_⟩
     rw[Polynomial.map_monomial,←a3,←a3,←bF,←c8,e1]
   rcases H aK with⟨da,a',hh,hf⟩;rcases H bK with⟨db,b',hb,e3⟩;let d:P_:=da*db;have ch:d≠0:=bE hh hb;let lhs:PL P_:=(C db*a')*q+(C da*b')*r;have M:lhs.map ι=(C d).map ι:=by
    simp only[lhs,d,kf,jC,ko,hf,e3]
    rw[ak,c8]
    have cw:C (ι db)*C (ι da)=C (ι da)*C (ι db):=cj _ _
    calc C (ι db)*(C (ι da)*aK)*q.map ι+C (ι da)*(C (ι db)*bK)*r.map ι
        = (C (ι da)*C (ι db))*(aK*q.map ι+bK*r.map ι):=by linear_combination (aK*q.map ι)*cw
      _ = C (ι da)*C (ι db):=by rw[hi,b3]
   have a0:lhs=C d:=Polynomial.map_injective ι (IsFractionRing.injective P_ K) M;refine(d.finite_setOfPred_isRoot ch).subset ?_
   rintro x ⟨y,hQxy,hRxy⟩;have cP:(q.map (evalRingHom x)).eval y=0:=(bQ Q x y).trans hQxy;have c0:(r.map (evalRingHom x)).eval y=0:=(bQ R x y).trans hRxy
   have:=Jy (fun p:PL P_=>(p.map (evalRingHom x)).eval y) a0
   simp only[lhs,kf,jC,ko,gb,cJ,fc,cP,c0,bh,b4] at this
   exact this.symm
open MvPolynomial (eval) in
private lemma bY{Q R:A2}(hQ:Irreducible Q)(G: ¬Q∣R):{z:E2|eval z Q=0∧eval z R=0}.Finite:=by
 have H:=fG hQ G;let sw:A2 ≃ₐ[C_] A2:=MvPolynomial.renameEquiv C_ (Equiv.swap (0:Fin 2) 1);have O:Irreducible (sw Q):=(MulEquiv.irreducible_iff sw.toRingEquiv.toMulEquiv).2 hQ;have B: ¬sw Q∣sw R:=fun ⟨u,hu⟩=>G ⟨sw.symm u,sw.injective (by simp[map_mul,hu])⟩
 have l: ∀P (x y:C_),eval ![x,y] (sw P)=eval ![y,x] P:=fun P x y=>by
  simp only[sw,MvPolynomial.renameEquiv_apply,MvPolynomial.eval_rename]
  refine Jy (fun f=>eval f P) (funext fun i=>?_)
  fin_cases i<;>rfl
 have I:{y:C_|∃x:C_,eval ![x,y] Q=0∧eval ![x,y] R=0}.Finite:=by
  refine(fG O B).subset ?_
  rintro y ⟨x,hQ',hR'⟩;exact⟨x,(l Q y x).trans hQ',(l R y x).trans hR'⟩
 let ab:E2→C_×C_:=fun z=>(z 0,z 1);have M:Injective ab:=fun ag af h=>by
  ext i;fin_cases i
  · exact Jy Prod.fst h
  · exact Jy Prod.snd h
 refine Set.Finite.of_finite_image ((H.prod I).subset ?_) M.injOn
 rintro _ ⟨z,⟨hQz,hRz⟩,rfl⟩;have hz: ![z 0,z 1]=z:=by ext i;fin_cases i<;>rfl
 exact⟨⟨z 1,hz.symm▸hQz,hz.symm▸hRz⟩,⟨z 0,hz.symm▸hQz,hz.symm▸hRz⟩⟩
private def dh{R:Type*}[CommRing R](d e:ℕ) (a:Fin (d+1)→R) (b:Fin (e+1)→R):Matrix (Fin (e+d)) (Fin (e+d)) R:=Matrix.of fun B l=>addCases (fun j:Fin e=>if h:(j:ℕ)≤(l:ℕ)∧(l:ℕ)≤(j:ℕ)+d then a ⟨(l:ℕ)-(j:ℕ),by omega⟩ else 0) (fun i:Fin d=>if h:(i:ℕ)≤(l:ℕ)∧(l:ℕ)≤(i:ℕ)+e then b ⟨(l:ℕ)-(i:ℕ),by omega⟩ else 0) B
private lemma hO{R S:Type*}[CommRing R][CommRing S](φ:R →+* S)(d e:ℕ) (a:Fin (d+1)→R) (b:Fin (e+1)→R):φ (dh d e a b).det=(dh d e (φ∘a) (φ∘b)).det:=by
 rw[RingHom.map_det]
 refine Jy Matrix.det (Matrix.ext fun l B=>?_)
 change φ (dh d e a b l B)=dh d e (φ∘a) (φ∘b) l B;unfold dh;simp only[Matrix.of_apply]
 refine addCases (fun j=>?_) (fun i=>?_) l<;>(simp only[fO,eN];split_ifs<;>simp)
private lemma gx{d e:ℕ}(hd:0<d) (a:Fin (d+1)→C_) (b:Fin (e+1)→C_) {v:C_} (ha: ∑k:Fin (d+1),a k*v^(k:ℕ)=0) (hb: ∑k:Fin (e+1),b k*v^(k:ℕ)=0):(dh d e a b).det=0:=by
 let G:Fin (e+d)→C_:=fun l=>v^(l:ℕ);have ab:G≠0:=fun h0=>(iI C_) (by simpa[G] using Jy (fun f:Fin (e+d)→C_=>f ⟨0,by omega⟩) h0)
 have ag:(dh d e a b).mulVec G=0:=by
  ext ap
  simp only[Matrix.mulVec,dotProduct,dh,Matrix.of_apply,G,d9]
  refine addCases (fun j:Fin e=>?_) (fun i:Fin d=>?_) ap
  · simp only[fO]
    have I:(∑l:Fin (e+d),(if h:(j:ℕ)≤(l:ℕ)∧(l:ℕ)≤(j:ℕ)+d
     then a ⟨(l:ℕ)-(j:ℕ),by omega⟩ else 0)*v^(l:ℕ))=v^(j:ℕ)* ∑k:Fin (d+1),a k*v^(k:ℕ):=by
     rw[c_]
     let S:Finset (Fin (e+d)):=univ.filter fun l=>(j:ℕ)≤(l:ℕ)∧(l:ℕ)≤(j:ℕ)+d;have H:(∑l:Fin (e+d),(if h:(j:ℕ)≤(l:ℕ)∧(l:ℕ)≤(j:ℕ)+d
      then a ⟨(l:ℕ)-(j:ℕ),by omega⟩ else 0)*v^(l:ℕ))= ∑l∈S,(if h:(j:ℕ)≤(l:ℕ)∧(l:ℕ)≤(j:ℕ)+d
      then a ⟨(l:ℕ)-(j:ℕ),by omega⟩ else 0)*v^(l:ℕ):=(kn (Finset.subset_univ S) fun l _ O=>by
      have hn: ¬((j:ℕ)≤(l:ℕ)∧(l:ℕ)≤(j:ℕ)+d):=by simpa[S] using O
      rw[bW hn,bH]).symm
     rw[H]
     symm
     refine Finset.sum_nbij' (fun k:Fin (d+1)=>⟨(j:ℕ)+(k:ℕ),by
      have:=j.2;have:=k.2;omega⟩)
      (fun l:Fin (e+d)=>if h:(j:ℕ)≤(l:ℕ)∧(l:ℕ)≤(j:ℕ)+d then ⟨(l:ℕ)-(j:ℕ),by omega⟩ else ⟨0,Nat.zero_lt_succ d⟩)
      (fun k _=>by
       have:=k.2
       simp only[S,am,a1,gi];omega)
      (fun _ _=>Finset.mem_coe.2 (a1 _))
      (fun k _=>by
       have hk:(j:ℕ)≤(j:ℕ)+(k:ℕ)∧(j:ℕ)+(k:ℕ)≤(j:ℕ)+d:=by have:=k.2;omega
       rw[cs hk];exact cA (by dsimp;omega))
      (fun l M=>by
       have hc:(j:ℕ)≤(l:ℕ)∧(l:ℕ)≤(j:ℕ)+d:=by simpa[S] using M
       rw[cs hc];exact cA (by dsimp;omega))
      (fun k _=>by
       have B:(j:ℕ)≤(j:ℕ)+(k:ℕ)∧(j:ℕ)+(k:ℕ)≤(j:ℕ)+d:=by omega
       simp only[cs B,pow_add]
       have af:(⟨(j:ℕ)+(k:ℕ)-(j:ℕ),by omega⟩:Fin (d+1))=k:=cA (by dsimp;omega)
       rw[af];ring)
    rw[I,ha,bh]
  · simp only[eN]
    have I:(∑l:Fin (e+d),(if h:(i:ℕ)≤(l:ℕ)∧(l:ℕ)≤(i:ℕ)+e
     then b ⟨(l:ℕ)-(i:ℕ),by omega⟩ else 0)*v^(l:ℕ))=v^(i:ℕ)* ∑k:Fin (e+1),b k*v^(k:ℕ):=by
     rw[c_]
     let S:Finset (Fin (e+d)):=univ.filter fun l=>(i:ℕ)≤(l:ℕ)∧(l:ℕ)≤(i:ℕ)+e;have H:(∑l:Fin (e+d),(if h:(i:ℕ)≤(l:ℕ)∧(l:ℕ)≤(i:ℕ)+e
      then b ⟨(l:ℕ)-(i:ℕ),by omega⟩ else 0)*v^(l:ℕ))= ∑l∈S,(if h:(i:ℕ)≤(l:ℕ)∧(l:ℕ)≤(i:ℕ)+e
      then b ⟨(l:ℕ)-(i:ℕ),by omega⟩ else 0)*v^(l:ℕ):=(kn (Finset.subset_univ S) fun l _ O=>by
      have hn: ¬((i:ℕ)≤(l:ℕ)∧(l:ℕ)≤(i:ℕ)+e):=by simpa[S] using O
      rw[bW hn,bH]).symm
     rw[H]
     symm
     refine Finset.sum_nbij' (fun k:Fin (e+1)=>⟨(i:ℕ)+(k:ℕ),by
      have:=i.2;have:=k.2;omega⟩)
      (fun l:Fin (e+d)=>if h:(i:ℕ)≤(l:ℕ)∧(l:ℕ)≤(i:ℕ)+e then ⟨(l:ℕ)-(i:ℕ),by omega⟩ else ⟨0,Nat.zero_lt_succ e⟩)
      (fun k _=>by
       have:=k.2
       simp only[S,am,a1,gi];omega)
      (fun _ _=>Finset.mem_coe.2 (a1 _))
      (fun k _=>by
       have hk:(i:ℕ)≤(i:ℕ)+(k:ℕ)∧(i:ℕ)+(k:ℕ)≤(i:ℕ)+e:=by have:=k.2;omega
       rw[cs hk];exact cA (by dsimp;omega))
      (fun l M=>by
       have hc:(i:ℕ)≤(l:ℕ)∧(l:ℕ)≤(i:ℕ)+e:=by simpa[S] using M
       rw[cs hc];exact cA (by dsimp;omega))
      (fun k _=>by
       have B:(i:ℕ)≤(i:ℕ)+(k:ℕ)∧(i:ℕ)+(k:ℕ)≤(i:ℕ)+e:=by omega
       simp only[cs B,pow_add]
       have af:(⟨(i:ℕ)+(k:ℕ)-(i:ℕ),by omega⟩:Fin (e+1))=k:=cA (by dsimp;omega)
       rw[af];ring)
    rw[I,hb,bh]
 exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨G,ab,ag⟩
open Polynomial (C X) in
private lemma d6{K:Type*}[Field K]{d e:ℕ}(hd:0<d){A B:PL K}(ag:A.natDegree≤d)(br:A.coeff d≠0)(cV:B.natDegree≤e) (aK:(dh d e (fun k=>A.coeff k) (fun k=>B.coeff k)).det=0): ¬IsCoprime A B:=by
 obtain ⟨w,ap,cP⟩:=Matrix.exists_vecMul_eq_zero_iff.2 aK;let P:PL K:= ∑j:Fin e,C (w (castAdd d j))*X^(j:ℕ);let Q:PL K:= ∑i:Fin d,C (w (natAdd e i))*X^(i:ℕ);have l:P*A+Q*B=0:=by
  ext m
  rw[d7,cT]
  by_cases M:m<e+d
  · have I:=Jy (· ⟨m,M⟩) cP;simp only[Matrix.vecMul,dotProduct,d9] at I
    rw[Fin.sum_univ_add] at I
    have h1:(P*A).coeff m= ∑j:Fin e,w (castAdd d j)*dh d e (fun k=>A.coeff k) (fun k=>B.coeff k)
     (castAdd d j) ⟨m,M⟩:=by
     simp only[P,gd,bF,cD,a7,Polynomial.coeff_X_pow_mul',dh,Matrix.of_apply,fO]
     refine aJ rfl fun j _=>Jy (w _* ·) ?_
     by_cases hj:(j:ℕ)≤m
     · rw[bP hj]
       by_cases bK:m≤(j:ℕ)+d
       · rw[cs ⟨hj,bK⟩]
       · rw[bW (fun h=>bK h.2)]
         exact bs (by omega)
     · rw[aY hj,bW (fun h=>hj h.1)]
    have h2:(Q*B).coeff m= ∑i:Fin d,w (natAdd e i)*dh d e (fun k=>A.coeff k) (fun k=>B.coeff k)
     (natAdd e i) ⟨m,M⟩:=by
     simp only[Q,gd,bF,cD,a7,Polynomial.coeff_X_pow_mul',dh,Matrix.of_apply,eN]
     refine aJ rfl fun i _=>Jy (w _* ·) ?_
     by_cases hi:(i:ℕ)≤m
     · rw[bP hi]
       by_cases bn:m≤(i:ℕ)+e
       · rw[cs ⟨hi,bn⟩]
       · rw[bW (fun h=>bn h.2)]
         exact bs (by omega)
     · rw[aY hi,bW (fun h=>hi h.1)]
    rw[h1,h2];exact I
  · have h1:(P*A).coeff m=0:=by
     simp only[P,gd,bF,cD,a7,Polynomial.coeff_X_pow_mul']
     refine eM fun j _=>?_
     have hj:=j.2;split_ifs with h
     · rw[bs (by omega),bh]
     · rw[bh]
    have h2:(Q*B).coeff m=0:=by
     simp only[Q,gd,bF,cD,a7,Polynomial.coeff_X_pow_mul']
     refine eM fun i _=>?_
     have hi:=i.2;split_ifs with h
     · rw[bs (by omega),bh]
     · rw[bh]
    rw[h1,h2,b4]
 have af:A≠0:=fun h0=>br (by simp[h0])
 have ab:A.natDegree=d:=dM ag (eg br);have H: ∀i:Fin d,Q.coeff i=w (natAdd e i):=fun i=>by simp[Q,Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,Fin.val_inj]
 have G: ∀j:Fin e,P.coeff j=w (castAdd d j):=fun j=>by simp[P,Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,Fin.val_inj]
 have O:Q≠0:=by
  intro a0
  rw[a0,bH,b4] at l
  have c0:P=0:=(ca.1 l).resolve_right af;apply ap;ext k
  refine addCases (fun j=>by rw[←G j,c0,d7];rfl) (fun i=>by rw[←H i,a0,d7];rfl) k
 have cw:Q.natDegree<d:=by
  refine(Polynomial.natDegree_sum_le _ _).trans_lt ?_
  exact(Finset.sup_lt_iff (a:=d) hd).2 fun i _=>(Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt i.2
 intro bp;have ch:A∣Q*B:=⟨-P,by linear_combination l⟩
 have cQ:A∣Q:=bp.dvd_of_dvd_mul_right ch;have da:=Polynomial.natDegree_le_of_dvd cQ O;omega
private lemma f6{d e:ℕ}(hd:0<d){A B:P_}(I:A.natDegree≤d)(ap:A.coeff d≠0)(af:B.natDegree≤e) (ag:(dh d e (fun k=>A.coeff k) (fun k=>B.coeff k)).det=0): ∃v:C_,A.eval v=0∧B.eval v=0:=by
 have aK:=d6 hd I ap af ag;let G:=EuclideanDomain.gcd A B;have l: ¬IsUnit G:=fun hu=>aK (EuclideanDomain.gcd_isUnit_iff.1 hu);have M:A≠0:=fun h0=>ap (by simp[h0])
 have a0:G≠0:=fun h0=>M (zero_dvd_iff.1 (h0▸EuclideanDomain.gcd_dvd_left A B));have H:G.degree≠0:=fun h0=>l (Polynomial.isUnit_iff_degree_eq_zero.2 h0);obtain ⟨v,hv⟩:=IsAlgClosed.exists_root G H;rcases EuclideanDomain.gcd_dvd_left A B with⟨bn,O⟩;rcases EuclideanDomain.gcd_dvd_right A B with⟨bp,ab⟩;exact⟨v,by rw[O,cJ,Polynomial.IsRoot.def.1 hv,bH],
  by rw[ab,cJ,Polynomial.IsRoot.def.1 hv,bH]⟩
private lemma ip{D:ℕ}{g:ℕ→P_}{G:P_} (eq: ∀n,(g n).natDegree≤D) (ch:G.natDegree≤D) (cQ: ∀k:Fin (D+1),Tendsto (fun n=>(g n).coeff k) atTop (nhds (G.coeff k))) (ag:G≠0) {l:C_} (da:G.eval l=0) {ε:R_} (ha:0<ε): ∀ᶠ n in atTop,∃w:C_,‖w-l‖<ε∧(g n).eval w=0:=by
 have db:(Set.Ioo (0:R_) ε).Infinite:=Set.Ioo_infinite ha;obtain ⟨r,⟨M,d3⟩,hr_not⟩:=(db.sdiff ((G.finite_setOfPred_isRoot ag).image fun w=> ‖w-l‖)).nonempty;have I: ∀w∈Metric.sphere l r,G.eval w≠0:=by
  intro w hw h0;apply hr_not
  refine⟨w,h0,?_⟩
  simpa[dist_eq_norm] using hw
 have a0:(Metric.sphere l r).Nonempty:=⟨l+(r:C_),by simp[abs_of_pos M]⟩
 obtain ⟨bK,cP,ev⟩:=(isCompact_sphere l r).exists_isMinOn a0 (G.continuous.norm.continuousOn);let c:R_:= ‖G.eval bK‖;have ab:0<c:=dy.2 (I bK cP);let B:R_:=max 1 (‖l‖+r);have e1:1≤B:=dO _ _;have bn: ∀w∈closedBall l r,∀k:Fin (D+1),‖w‖^(k:ℕ)≤B^D:=by
  intro w hw k;have eR: ‖w‖≤B:=by
   have h1: ‖w‖≤ ‖l‖+r:=by
    have: ‖w-l‖≤r:=by simpa[dist_eq_norm] using hw
    have:=fR (w-l) l
    rw[b_] at this;linarith
   exact h1.trans (dV _ _)
  calc ‖w‖^(k:ℕ)≤B^(k:ℕ):=eO (a5 w) eR _
    _ ≤ B^D:=pow_le_pow_right₀ e1 (Nat.le_of_lt_succ k.2)
 have H: ∀P:P_,P.natDegree≤D→ ∀w:C_,P.eval w= ∑k:Fin (D+1),P.coeff k*w^(k:ℕ):=fun P hP w=>by
  rw[Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  exact(Fin.sum_univ_eq_sum_range (fun k=>P.coeff k*w^k) (D+1)).symm
 let η:R_:=c/(2*((D+1:ℕ):R_)*B^D);have aK:0<η:=gI ab (by positivity)
 have d2: ∀ᶠ n in atTop,∀k:Fin (D+1),‖(g n).coeff k-G.coeff k‖<η:=by
  rw[Filter.eventually_all]
  intro k;exact(g8.1 (cQ k) η aK).mono fun n hn=>by rwa[bj] at hn
 refine d2.mono fun n hn=>?_
 have br: ∀w∈closedBall l r,‖(g n).eval w-G.eval w‖<c/2:=by
  intro w hw
  rw[H (g n) (eq n) w,H G ch w,←jX]
  simp_rw[←kb];have bp:(∑k:Fin (D+1),‖((g n).coeff k-G.coeff k)*w^(k:ℕ)‖)< ∑_k:Fin (D+1),η*B^D:=by
   refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _=>?_
   rw[ff,gv]
   calc ‖(g n).coeff k-G.coeff k‖* ‖w‖^(k:ℕ)
      ≤ ‖(g n).coeff k-G.coeff k‖*B^D:=aA (bn w hw k) (a5 _)
     _ < η*B^D:=mul_lt_mul_of_pos_right (hn k) (by positivity)
  refine(norm_sum_le _ _).trans_lt (bp.trans_eq ?_)
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,η]
  have hD:((D+1:ℕ):R_)≠0:=by positivity
  have e2:B^D≠0:=by positivity
  field_simp[hD,e2]
 by_contra ap;have c0: ∀w∈closedBall l r,(g n).eval w≠0:=fun w hw h0=>ap ⟨w,bc (by simpa[dist_eq_norm] using hw) d3,h0⟩
 let f:C_→C_:=fun w=>((g n).eval w)⁻¹;have hb:DiffContOnCl C_ f (ball l r):=⟨fun w hw=>((g n).differentiableAt.inv
  (c0 w (Metric.ball_subset_closedBall hw))).differentiableWithinAt,fun w hw=>((g n).continuous.continuousAt.inv₀
  (c0 w (by rwa[closure_ball l M.ne'] at hw))).continuousWithinAt⟩
 have cw: ∀w∈Metric.sphere l r,‖f w‖≤(c/2)⁻¹:=by
  intro w hw;have fv:c≤ ‖G.eval w‖:=ev hw;have e3:=(br w (Metric.sphere_subset_closedBall hw)).le;have d1:=fR (G.eval w-(g n).eval w) ((g n).eval w)
  rw[b_,norm_sub_rev] at d1
  have gn:c/2≤ ‖(g n).eval w‖:=by linarith
  dsimp only[f];rw[gw]
  exact inv_anti₀ (dn ab) gn
 have cV:=Complex.norm_le_of_forall_mem_frontier_norm_le
  (Metric.isBounded_ball (x:=l) (r:=r)) hb
  (fun w hw=>cw w (by rwa[frontier_ball l M.ne'] at hw))
  (by rw[closure_ball l M.ne'];exact c7 M.le)
 dsimp only[f] at cV
 rw[gw] at cV
 have af: ‖(g n).eval l‖<c/2:=by simpa[da] using br l (c7 M.le)
 have O:0< ‖(g n).eval l‖:=dy.2 (c0 l (c7 M.le));have:(c/2)⁻¹< ‖(g n).eval l‖⁻¹:=inv_strictAnti₀ O af;linarith
private lemma jj{d:ℕ}(hd:0<d){P:P_}(af:P.natDegree≤d){c M:R_}(hc:0<c)(hM:0≤M)(G:c≤ ‖P.coeff d‖)(ab: ∀k<d,‖P.coeff k‖≤M){v:C_}(hv:P.eval v=0): ‖v‖≤1+(d:R_)*M/c:=by
 by_cases O: ‖v‖≤1
 · exact O.trans (le_add_of_nonneg_right (by positivity))
 · have l:1< ‖v‖:=lt_of_not_ge O;have B:0< ‖v‖:=jN.trans l;have I:P.coeff d*v^d= - ∑k∈range d,P.coeff k*v^k:=by
    have:=Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le af) v
    rw[hv,Finset.sum_range_succ] at this
    linear_combination -this
   have h1:c* ‖v‖^d≤(d:R_)*M* ‖v‖^(d-1):=by
    calc c* ‖v‖^d≤ ‖P.coeff d‖* ‖v‖^d:=aW G (by positivity)
      _ = ‖P.coeff d*v^d‖:=by rw[ff,gv]
      _ = ‖∑k∈range d,P.coeff k*v^k‖:=by rw[I,norm_neg]
      _ ≤ ∑k∈range d,‖P.coeff k‖* ‖v‖^k:=by simpa[norm_mul,norm_pow] using norm_sum_le (range d) (fun k=>P.coeff k*v^k)
      _ ≤ ∑_k∈range d,M* ‖v‖^(d-1):=Finset.sum_le_sum fun k hk=>by
          have ag:k<d:=jO.1 hk
          exact fu (ab k ag) (pow_le_pow_right₀ l.le (by omega))
            (by positivity) hM
      _ = (d:R_)*M* ‖v‖^(d-1):=by simp[mul_assoc]
   have H: ‖v‖^d= ‖v‖* ‖v‖^(d-1):=by
    conv_lhs=>rw[show d=(d-1)+1 by omega,pow_succ']
   rw[H] at h1
   have h2:c* ‖v‖≤(d:R_)*M:=le_of_mul_le_mul_right (by simpa[mul_assoc] using h1) (pow_pos B (d-1))
   have h3: ‖v‖≤(d:R_)*M/c:=(le_div_iff₀ hc).2 (by linarith)
   linarith
open MvPolynomial (X C) in
private def aG (l:C_):A2 ≃ₐ[C_] A2:=AlgEquiv.ofAlgHom (aeval (![X 0-C l*X 1,X 1]:Fin 2→A2)) (aeval (![X 0+C l*X 1,X 1]:Fin 2→A2)) (ek fun i=>by fin_cases i<;>simp) (ek fun i=>by fin_cases i<;>simp)
private lemma cx(l:C_)(P:A2)(u v:C_):MvPolynomial.eval ![u,v] (aG l P)=MvPolynomial.eval ![u-l*v,v] P:=by
 induction P using MvPolynomial.induction_on with
|C c=>simp[aG]
|add p q hp hq=>simp[map_add,hp,hq]
|mul_X p i hp =>
  rw[ak,ak,hp,ak]
  fin_cases i<;>simp[aG]
section
open Polynomial (C X)
private lemma c4(P:A2):(aE P).natDegree≤P.totalDegree:=by
 classical
 conv_lhs=>rw[P.as_sum,eF]
 refine(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs=>?_)
 have G:s 0+s 1≤P.totalDegree:=by
  have:=b1 hs
  simpa[Finsupp.sum_fintype,Fin.sum_univ_two] using this
 have l:aE (MvPolynomial.monomial s (coeff s P))=C (C (coeff s P)*X^(s 0))*X^(s 1):=by
  have B:MvPolynomial.monomial s (coeff s P)=MvPolynomial.C (coeff s P)*(MvPolynomial.X 0^(s 0)*MvPolynomial.X 1^(s 1)):=by
   rw[d8]
   congr 1
   exact(Finsupp.prod_fintype s _ (fun _=>jG _)).trans (Fin.prod_univ_two _)
  rw[B,ak,ak,c2,c2]
  simp[aE,mul_assoc]
 change (aE _).natDegree≤_;rw[l]
 exact(Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
private lemma iq(l:C_)(P:A2)(d:ℕ)(hd:P.totalDegree≤d):(aE (aG l P)).natDegree≤d∧(aE (aG l P)).coeff d=C (∑s∈P.support with s 0+s 1=d,coeff s P*(-l)^(s 0)):=by
 classical
 let G:(Fin 2 →₀ ℕ)→PL P_:=fun s=>C (C (coeff s P))*(C X-C (C l)*X)^(s 0)*X^(s 1);have ab:aE (aG l P)= ∑s∈P.support,G s:=by
  conv_lhs=>rw[P.as_sum,eF,eF]
  refine aJ rfl fun s _=>?_
  have O:MvPolynomial.monomial s (coeff s P)=MvPolynomial.C (coeff s P)*(MvPolynomial.X 0^(s 0)*MvPolynomial.X 1^(s 1)):=by
   rw[d8]
   congr 1
   exact(Finsupp.prod_fintype s _ (fun _=>jG _)).trans (Fin.prod_univ_two _)
  rw[O,ak,ak,ak,ak,c2,c2,c2,c2]
  simp[aG,aE,G,mul_assoc]
 have I: ∀(a b:ℕ),((C X-C (C l)*X)^a*X^b).natDegree≤a+b∧((C X-C (C l)*X)^a*X^b).coeff (a+b)=C ((-l)^a):=by
  intro a b;have ha:((C X-C (C l)*X:PL P_)^a).natDegree
  ≤ a∧((C X-C (C l)*X:PL P_)^a).coeff a=C ((-l)^a):=by
   induction a with
  |zero=>simp
  |succ k ih =>
    set A:PL P_:=C X-C (C l)*X;have H:A.natDegree≤1:=by
     dsimp only[A]
     rw[df]
     refine(es _ _).trans (j1 (by simp) ?_)
     rw[Polynomial.natDegree_neg]
     exact(a9 _ _).trans Polynomial.natDegree_X_le
    have a0:A.coeff 0=X:=by simp[A]
    have ap:A.coeff 1=C (-l):=by simp[A,sub_eq_add_neg]
    have af:(A^(k+1)).natDegree≤k+1:=by
     rw[gj]
     exact(jq).trans (eB ih.1 H)
    refine⟨af,?_⟩
    rw[gj,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,e0 k]
    · simp[ih.2,ap,pow_succ]
    · intro j hj ag;have aK:j≤k+1:=Finset.mem_range_succ_iff.1 hj;rcases lt_or_gt_of_ne ag with hlt|hgt
      · have:A.coeff (k+1-j)=0:=bs (bc H (by omega))
        simp[this]
      · have:(A^k).coeff j=0:=bs (bc ih.1 hgt);simp[this]
    · intro hk;exact absurd (Finset.mem_range_succ_iff.2 (Nat.le_succ k)) hk
  refine⟨?_,?_⟩
  · exact jq.trans (eB ha.1 (by simp))
  · rw[Polynomial.coeff_mul_X_pow',bP (Nat.le_add_left b a),Nat.add_sub_cancel,ha.2]
 have M: ∀s∈P.support,s 0+s 1≤d:=fun s hs=>by
  have:=(b1 hs).trans hd
  simpa[Finsupp.sum_fintype,Fin.sum_univ_two] using this
 have B: ∀s∈P.support,(G s).natDegree≤s 0+s 1:=fun s _=>by
  dsimp only[G]
  rw[bF]
  exact(a9 _ _).trans (I (s 0) (s 1)).1
 rw[ab]
 refine⟨(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs=>(B s hs).trans (M s hs)),?_⟩
 rw[cD,eF,Finset.sum_filter]
 refine aJ rfl fun s hs=>?_
 by_cases heq:s 0+s 1=d
 · rw[bP heq]
   dsimp only[G]
   rw[bF,a7,←heq,(I (s 0) (s 1)).2,←c8]
 · rw[aY heq]
   exact bs (bc (B s hs) (lt_of_le_of_ne (M s hs) heq))
private lemma c5{Q:A2}(aK:0<Q.totalDegree){ab:Set C_}(br:ab.Finite): ∃(l c:C_),l∉ab∧c≠0∧(aE (aG l Q)).natDegree≤Q.totalDegree∧(aE (aG l Q)).coeff Q.totalDegree=C c:=by
 classical
 let d:=Q.totalDegree;let S:Finset (Fin 2 →₀ ℕ):=Q.support.filter fun s=>s 0+s 1=d;have ap:S.Nonempty:=by
  have cP:Q≠0:=by intro h;simp[h] at aK
  have ch:Q.support.Nonempty:=MvPolynomial.support_nonempty.2 cP;obtain ⟨s,hs,bp⟩:=Finset.exists_mem_eq_sup Q.support ch (fun s=>s.sum fun _ e=>e);refine⟨s,am.2 ⟨hs,?_⟩⟩
  have:(s.sum fun _ e=>e)=d:=bp.symm.trans rfl;simpa[Finsupp.sum_fintype,Fin.sum_univ_two] using this
 rcases ap with⟨B,I⟩;have G:B∈Q.support:=(am.1 I).1;have a0:B 0+B 1=d:=(am.1 I).2;let H:P_:= ∑s∈S,C (coeff s Q)*X^(s 0);have bn:H≠0:=by
  intro hH;have hc:=Jy (fun p:P_=>p.coeff (B 0)) hH;simp only[H,cD,a7,bC,mul_ite,b3,bh,d7] at hc
  rw[e0 B] at hc
  · exact(a_.1 G) (by simpa using hc)
  · intro s hs cV
    rw[aY];intro h0;apply cV
    have cw:s 0+s 1=d:=(am.1 hs).2;ext i;fin_cases i<;>dsimp at *<;>omega
  · intro h;exact absurd I h
 have bK:(ab∪{l:C_|H.eval (-l)=0}).Finite:=by
  refine br.union ?_
  have:{l:C_|H.eval (-l)=0}⊆(fun z:C_=> -z) '' (H.roots.toFinset:Set C_):=by
   intro l M;exact⟨-l,cG.2 ((Polynomial.mem_roots bn).2 M),neg_neg l⟩
  exact((Finset.finite_toSet _).image _).subset this
 obtain ⟨l,M⟩:=(Set.infinite_univ.sdiff bK).nonempty;have O:l∉ab:=fun hb=>M.2 (Or.inl hb);have af:H.eval (-l)≠0:=fun hz=>M.2 (Or.inr hz);have ag:=iq l Q d le_rfl;have cQ:H.eval (-l)= ∑s∈Q.support with s 0+s 1=d,coeff s Q*(-l)^(s 0):=by simp[H,S,Polynomial.eval_finsetSum]
 refine⟨l,H.eval (-l),O,af,ag.1,?_⟩
 rw[ag.2,cQ]
end
private lemma cK{P:A2}(i:Fin 2)(hP:0<P.totalDegree):(pderiv i P).totalDegree<P.totalDegree:=by
 classical
 rw[totalDegree]
 refine(Finset.sup_lt_iff hP).2 fun s hs=>?_
 have l:s+single i 1∈P.support:=by
  rw[a_,MvPolynomial.coeff_pderiv] at hs
  rw[a_]
  intro h0;apply hs;simp[h0]
 have G:=b1 l;have B:((s+single i 1).sum fun _ e=>e)=(s.sum fun _ e=>e)+1:=by
  simp[Finsupp.sum_fintype,Fin.sum_univ_two]
  fin_cases i<;>simp<;>omega
 omega
private lemma eU{P:A2}(h:P.totalDegree=0):P=MvPolynomial.C (coeff 0 P):=by
 ext s
 by_cases l:s=0
 · subst l;simp
 · rw[MvPolynomial.coeff_C,aY (Ne.symm l)]
   by_contra B;have G:=(b1 (a_.2 B)).trans h.le;have:s 0=0∧s 1=0:=by
    have H:s 0+s 1≤0:=by simpa[Finsupp.sum_fintype,Fin.sum_univ_two] using G
    omega
   apply l;ext i;fin_cases i<;>simp[this.1,this.2]
private lemma f7{P:A2}(h:pderiv 0 P=0): ∃f:P_,P=Polynomial.aeval (MvPolynomial.X (1:Fin 2)) f:=by
 classical
 have H: ∀s∈P.support,s 0=0:=by
  intro s hs;by_contra I;have M:0<s 0:=dK I;let s':Fin 2 →₀ ℕ:=s-single 0 1;have B:s'+single 0 1=s:=by
   ext i;fin_cases i
   · change s 0-(single (0:Fin 2) 1) 0+(single (0:Fin 2) 1) 0=s 0
     rw[jW];omega
   · simp[s']
  have hc:=Jy (coeff s') h
  rw[MvPolynomial.coeff_pderiv,B,gk] at hc
  have l:((s' 0+1:ℕ):C_)≠0:=dc.2 (cg _);have G:coeff s P*((s' 0+1:ℕ):C_)=0:=by simpa using hc
  exact a_.1 hs ((ca.1 G).resolve_right l)
 refine⟨∑s∈P.support,Polynomial.C (coeff s P)*Polynomial.X^(s 1),?_⟩
 conv_lhs=>rw[P.as_sum]
 rw[eF]
 refine aJ rfl fun s hs=>?_
 rw[d8,ak,c2,Polynomial.aeval_C,Polynomial.aeval_X]
 simp[Fin.prod_univ_two,H s hs]
open MvPolynomial (X eval) in
private lemma gF{Q:A2}(hQ:Irreducible Q){G l:C_}(hm:G≠0∨l≠0) (bK: ∃p:E2,eval p Q=0∧eval p (pderiv 0 Q)=0∧eval p (pderiv 1 Q)=0): ¬(Q∣(MvPolynomial.C G*pderiv 1 Q-MvPolynomial.C l*pderiv 0 Q)):=by
 have H:0<Q.totalDegree:=by
  by_contra h0;have hC:=eU (Nat.eq_zero_of_not_pos h0);rcases bK with⟨p,hp,_,_⟩
  rw[hC,du] at hp
  exact hQ.ne_zero (hC.trans (by simp[hp]))
 set B:A2:=MvPolynomial.C G*pderiv 1 Q-MvPolynomial.C l*pderiv 0 Q;intro hl;have hz:B=0:=by
  by_contra hc;rcases hl with⟨R,hR⟩;have hb:R≠0:=fun h=>hc (by simp[hR,h])
  have hv:B.totalDegree<Q.totalDegree:=by
   dsimp only[B]
   rw[df]
   refine(gs _ _).trans_lt (max_lt ?_ ?_)
   · exact(bz _ _).trans_lt (by
      simpa using cK 1 H)
   · rw[MvPolynomial.totalDegree_neg]
     exact(bz _ _).trans_lt (by
      simpa using cK 0 H)
  have ap:Q.totalDegree≤(Q*R).totalDegree:=by
   rcases c5 H (Set.finite_empty) with
    ⟨cP,cQ,_,hd,_,bn⟩
   let S:=aG cP;have cV:aE (S R)≠0:=fun h0=>hb (S.injective (aE.injective (by simpa using h0)))
   have ho:Q.totalDegree≤(aE (S Q)).natDegree:=eg (by rw[bn];exact fL.2 hd)
   have ha:(aE (S (Q*R))).natDegree=(aE (S Q)).natDegree+(aE (S R)).natDegree:=by
    have hh:aE (S Q)≠0:=fun h0=>fL.2 hd (by rw[←bn,h0,d7])
    rw[ak,ak,eX hh cV]
   have e1: ∀P:A2,(S P).totalDegree≤P.totalDegree:=fun P=>by
    classical
    conv_lhs=>rw[P.as_sum,eF]
    refine(ii _ _).trans (Finset.sup_le fun s hs=>?_)
    have hk:MvPolynomial.monomial s (coeff s P)=MvPolynomial.C (coeff s P)*(X 0^(s 0)*X 1^(s 1)):=by
     rw[d8];congr 1
     exact(Finsupp.prod_fintype s _ (fun _=>jG _)).trans (Fin.prod_univ_two _)
    rw[hk,ak,ak,c2,c2]
    refine(bz _ _).trans ?_
    have hw:(S (MvPolynomial.C (coeff s P))).totalDegree=0:=by simp[S,aG]
    have br:S (X 0)=X 0-MvPolynomial.C cP*X 1:=by simp[S,aG]
    have ch:S (X 1)=X 1:=by simp[S,aG]
    rw[hw,fh,br,ch]
    have h1:(X 0-MvPolynomial.C cP*X 1 :
     A2).totalDegree≤1:=by
     rw[df]
     refine(gs _ _).trans (j1 (by simp) ?_)
     rw[MvPolynomial.totalDegree_neg]
     exact(bz _ _).trans (by simp)
    have hy:((X 0-MvPolynomial.C cP*X 1 :
     A2)^(s 0)).totalDegree≤s 0:=(eb _ _).trans (by exact(Nat.mul_le_mul_left (s 0) h1).trans (Nat.mul_one (s 0)).le)
    have hr:((X 1:A2)^(s 1)).totalDegree≤s 1:=(eb _ _).trans
     (by rw[jH (R:=C_) (1:Fin 2),b3])
    have h2:=(bz _ _).trans (eB hy hr);have h3:=b1 hs
    rw[dv _ _ (fun _=>rfl),al] at h3
    omega
   have:=(c4 (S (Q*R))).trans (e1 (Q*R))
   omega
  rw[←hR] at ap
  omega
 have gn: ∃Φ:A2 ≃ₐ[C_] A2,(∀P:A2,pderiv 0 (Φ P)=Φ (MvPolynomial.C G*pderiv 1 P-MvPolynomial.C l*pderiv 0 P))∧Φ.symm (X 1)=MvPolynomial.C G*X 0+MvPolynomial.C l*X 1:=by
  by_cases h0:G≠0
  · let Φ₀:A2 ≃ₐ[C_] A2:=AlgEquiv.ofAlgHom (aeval (![MvPolynomial.C (-l)*X 0+MvPolynomial.C G⁻¹*X 1,MvPolynomial.C G*X 0]:Fin 2→A2)) (aeval (![MvPolynomial.C G⁻¹*X 1,MvPolynomial.C G*X 0+MvPolynomial.C l*X 1]:Fin 2→A2)) (ek fun i=>by
     have eR:MvPolynomial.C G*MvPolynomial.C G⁻¹=(1:A2):=by rw[←MvPolynomial.C_mul,jM h0,iJ]
     have O:MvPolynomial.C G⁻¹*MvPolynomial.C G=(1:A2):=by rw[←MvPolynomial.C_mul,cC h0,iJ]
     fin_cases i
     · simp only[AlgHom.comp_apply,AlgHom.id_apply,Fin.zero_eta,Fin.isValue,ax,aU,a8,ak,fM,bw]
       linear_combination X 0*O
     · simp only[AlgHom.comp_apply,AlgHom.id_apply,Fin.mk_one,Fin.isValue,ax,aU,a8,aC,ak,fM,bw,map_neg]
       linear_combination X 1*eR)
     (ek fun i=>by
      have O:MvPolynomial.C G⁻¹*MvPolynomial.C G=(1:A2):=by rw[←MvPolynomial.C_mul,cC h0,iJ]
      fin_cases i
      · simp only[AlgHom.comp_apply,AlgHom.id_apply,Fin.zero_eta,Fin.isValue,ax,aU,a8,aC,ak,fM,bw,map_neg]
        linear_combination X 0*O
      · simp only[AlgHom.comp_apply,AlgHom.id_apply,Fin.mk_one,Fin.isValue,ax,aU,a8,ak,fM,bw]
        linear_combination X 1*O)
    refine⟨Φ₀,fun P=>?_,by change aeval _ (X 1)=_;simp⟩
    induction P using MvPolynomial.induction_on with
   |C c=>simp[Φ₀]
   |add p q hp hq =>
     rw[aC,aC,hp,hq,aC,aC,j2,j2,←aC]
     exact Jy Φ₀ (by ring)
   |mul_X p i hp =>
     rw[ak,c9,c9,c9,hp]
     have br:Φ₀ (X 0)=MvPolynomial.C (-l)*X 0+MvPolynomial.C G⁻¹*X 1:=by simp[Φ₀]
     have ch:Φ₀ (X 1)=MvPolynomial.C G*X 0:=by simp[Φ₀]
     have hC: ∀a:C_,Φ₀ (MvPolynomial.C a)=MvPolynomial.C a:=fun a=>by simp[Φ₀,MvPolynomial.algebraMap_eq]
     have I:(1:Fin 2)≠0:=Fin.ne_of_val_ne dN;have ab:(0:Fin 2)≠1:=Fin.ne_of_val_ne zero_ne_one;fin_cases i
     · have a0:pderiv 0 (Φ₀ (X 0))=MvPolynomial.C (-l):=by rw[br,aC,MvPolynomial.pderiv_C_mul,MvPolynomial.pderiv_C_mul,dI,c1 I];simp
       have he:pderiv 1 (X (0:Fin 2) :
        A2)=0:=c1 ab
       simp only[Fin.zero_eta,Fin.isValue] at *
       rw[a0,dI,he]
       simp only[bh,b3,bm,aC,et,map_neg,ak,hC]
       ring
     · have bp:pderiv 0 (Φ₀ (X 1))=MvPolynomial.C G:=by rw[ch,MvPolynomial.pderiv_C_mul,dI,b3]
       have ag:pderiv 0 (X (1:Fin 2) :
        A2)=0:=c1 I
       simp only[Fin.mk_one,Fin.isValue] at *
       rw[bp,dI,ag]
       simp only[bh,b3,bm,aC,et,ak,hC]
       ring
  · have d1:G=0:=au.1 h0;have h1:l≠0:=hm.resolve_left h0;have hn: -l≠0:=neg_ne_zero.2 h1;let Φ₁:A2 ≃ₐ[C_] A2:=AlgEquiv.ofAlgHom
     (aeval (![MvPolynomial.C (-l)*X 0,MvPolynomial.C l⁻¹*X 1]:Fin 2→A2))
     (aeval (![MvPolynomial.C (-l)⁻¹*X 0,MvPolynomial.C l*X 1]:Fin 2→A2))
     (ek fun i=>by
      have e2:MvPolynomial.C (-l)*MvPolynomial.C (-l)⁻¹=(1:A2):=by rw[←MvPolynomial.C_mul,jM hn,iJ]
      have d3:MvPolynomial.C l⁻¹*MvPolynomial.C l=(1:A2):=by rw[←MvPolynomial.C_mul,cC h1,iJ]
      fin_cases i
      · simp only[AlgHom.comp_apply,AlgHom.id_apply,Fin.zero_eta,ax,Fin.isValue,aU,ak,fM,bw]
        linear_combination X 0*e2
      · simp[MvPolynomial.algebraMap_eq]
        linear_combination X 1*d3)
     (ek fun i=>by
      have e2:MvPolynomial.C (-l)⁻¹*MvPolynomial.C (-l)=(1:A2):=by rw[←MvPolynomial.C_mul,cC hn,iJ]
      have d3:MvPolynomial.C l*MvPolynomial.C l⁻¹=(1:A2):=by rw[←MvPolynomial.C_mul,jM h1,iJ]
      fin_cases i
      · simp only[AlgHom.comp_apply,AlgHom.id_apply,Fin.zero_eta,ax,Fin.isValue,aU,ak,fM,bw]
        linear_combination X 0*e2
      · simp[MvPolynomial.algebraMap_eq]
        linear_combination X 1*d3)
    refine⟨Φ₁,fun P=>?_,by change aeval _ (X 1)=_;simp[d1]⟩
    induction P using MvPolynomial.induction_on with
   |C c=>simp[Φ₁]
   |add p q hp hq =>
     rw[aC,aC,hp,hq,aC,aC,j2,j2,←aC]
     exact Jy Φ₁ (by ring)
   |mul_X p i hp =>
     rw[ak,c9,c9,c9,hp]
     have br:Φ₁ (X 0)=MvPolynomial.C (-l)*X 0:=by simp[Φ₁]
     have ch:Φ₁ (X 1)=MvPolynomial.C l⁻¹*X 1:=by simp[Φ₁]
     have hC: ∀a:C_,Φ₁ (MvPolynomial.C a)=MvPolynomial.C a:=fun a=>by simp[Φ₁,MvPolynomial.algebraMap_eq]
     have I:(1:Fin 2)≠0:=Fin.ne_of_val_ne dN;have ab:(0:Fin 2)≠1:=Fin.ne_of_val_ne zero_ne_one;fin_cases i
     · have a0:pderiv 0 (Φ₁ (X 0))=MvPolynomial.C (-l):=by rw[br,MvPolynomial.pderiv_C_mul,dI,b3]
       rw[Fin.zero_eta,d1,a0,dI,b3,bm,bH,zero_sub,bH,zero_sub]
       simp only[aC,map_neg,ak,hC]
       ring
     · have ag:pderiv 0 (X (1:Fin 2):A2)=0:=c1 I;have bp:pderiv 0 (Φ₁ (X 1))=0:=by rw[ch,MvPolynomial.pderiv_C_mul,ag,bh]
       simp only[Fin.mk_one,Fin.isValue] at *
       rw[d1,bp,ag]
       simp only[bm,map_neg,ak,bH,bh,zero_sub,b4];ring
 rcases gn with⟨Φ,da,aK⟩;have hj:pderiv 0 (Φ Q)=0:=by rw[da Q];change Φ B=0;rw[hz,bm]
 rcases f7 hj with⟨f,hf⟩;have M:Irreducible (Φ Q):=(MulEquiv.irreducible_iff Φ.toRingEquiv.toMulEquiv).2 hQ;have af:Irreducible f:=by
  refine⟨fun hu=>M.not_isUnit (hf▸hu.map _),fun a b hx=>?_⟩
  rcases M.isUnit_or_isUnit (by rw[hf,hx,ak]) with hua|hub
  · left
    rcases hua.exists_right_inv with⟨u,hu⟩;let ev:MV (Fin 2) C_ →ₐ[C_] P_:=aeval ![0,Polynomial.X];have d2: ∀r:P_,ev (Polynomial.aeval (X (1:Fin 2)) r)=r:=fun r=>by
     induction r using Polynomial.induction_on' with
    |add r₁ r₂ h1 h2=>rw[aC,aC,h1,h2]
    |monomial n c =>
      rw[←a3,ak,c2,Polynomial.aeval_C,Polynomial.aeval_X,ak,c2]
      simp[ev,Polynomial.algebraMap_eq]
    have:=Jy ev hu
    rw[ak,iJ,d2 a] at this
    exact IsUnit.of_mul_eq_one (ev u) this
  · right
    rcases hub.exists_right_inv with⟨u,hu⟩;let ev:MV (Fin 2) C_ →ₐ[C_] P_:=aeval ![0,Polynomial.X];have fv: ∀r:P_,ev (Polynomial.aeval (X (1:Fin 2)) r)=r:=fun r=>by
     induction r using Polynomial.induction_on' with
    |add r₁ r₂ h1 h2=>rw[aC,aC,h1,h2]
    |monomial n c =>
      rw[←a3,ak,c2,Polynomial.aeval_C,Polynomial.aeval_X,ak,c2]
      simp[ev,Polynomial.algebraMap_eq]
    have:=Jy ev hu
    rw[ak,iJ,fv b] at this
    exact IsUnit.of_mul_eq_one (ev u) this
 have db:f.natDegree=1:=Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible C_ af);have c0:f=Polynomial.C (f.coeff 1)*Polynomial.X+Polynomial.C (f.coeff 0):=by
  ext k
  rcases k with _|_|k
  · simp
  · simp
  · rw[bs (by omega)];simp
 have hi:f.coeff 1≠0:=by rw[←db];exact Polynomial.leadingCoeff_ne_zero.2 af.ne_zero
 have cw:Q=MvPolynomial.C (f.coeff 1)*(MvPolynomial.C G*X 0+MvPolynomial.C l*X 1)+MvPolynomial.C (f.coeff 0):=by
  have ht:Q=Φ.symm (Φ Q):=(Φ.symm_apply_apply Q).symm
  rw[ht,hf,c0,aC,ak,Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C,aC,ak,aK,AlgEquiv.commutes,AlgEquiv.commutes]
  simp[MvPolynomial.algebraMap_eq]
 rcases bK with⟨p,_,e3,eq⟩;have I:(1:Fin 2)≠0:=Fin.ne_of_val_ne dN;have ab:(0:Fin 2)≠1:=Fin.ne_of_val_ne zero_ne_one
 rw[cw] at e3 eq
 simp only[aC,MvPolynomial.pderiv_C,b4,MvPolynomial.pderiv_C_mul,dI,c1 I,c1 ab,b3,bh,fh,ak,du] at e3 eq
 rcases hm with h0|h1
 · exact bE hi h0 e3
 · exact bE hi h1 eq
private lemma cq{Q:A2}(hQ:Irreducible Q):0<Q.totalDegree:=by
 by_contra h0;have hC:=eU (Nat.eq_zero_of_not_pos h0);by_cases hc:coeff 0 Q=0
 · exact hQ.ne_zero (hC.trans (by simp[hc]))
 · exact hQ.not_isUnit (hC.symm▸(IsUnit.mk0 _ hc).map MvPolynomial.C)
open MvPolynomial (X C) in
private lemma g6{P R:A2}(hP:0<P.totalDegree)(hR:R≠0):P.totalDegree≤(P*R).totalDegree:=by
 rcases c5 hP Set.finite_empty with⟨B,cP,_,ab,_,l⟩;let S:=aG B;have G:aE (S R)≠0:=fun h0=>hR (S.injective (aE.injective (by simpa using h0)))
 have H:aE (S P)≠0:=fun h0=>fL.2 ab (by rw[←l,h0,d7])
 have af:P.totalDegree≤(aE (S P)).natDegree:=eg (by rw[l];exact fL.2 ab)
 have I:(aE (S (P*R))).natDegree=(aE (S P)).natDegree+(aE (S R)).natDegree:=by rw[ak,ak,eX H G]
 have M: ∀A:A2,(S A).totalDegree≤A.totalDegree:=fun A=>by
  classical
  conv_lhs=>rw[A.as_sum,eF]
  refine(ii _ _).trans (Finset.sup_le fun s hs=>?_)
  have O:MvPolynomial.monomial s (coeff s A)=C (coeff s A)*(X 0^(s 0)*X 1^(s 1)):=by
   rw[d8];congr 1
   exact(Finsupp.prod_fintype s _ (fun _=>jG _)).trans (Fin.prod_univ_two _)
  rw[O,ak,ak,c2,c2]
  refine(bz _ _).trans ?_
  have a0:(S (C (coeff s A))).totalDegree=0:=by simp[S,aG]
  have ap:S (X 0)=X 0-C B*X 1:=by simp[S,aG]
  have aK:S (X 1)=X 1:=by simp[S,aG]
  rw[a0,fh,ap,aK]
  have h1:(X 0-C B*X 1 :
   A2).totalDegree≤1:=by
   rw[df]
   refine(gs _ _).trans (j1 (by simp) ?_)
   rw[MvPolynomial.totalDegree_neg]
   exact(bz _ _).trans (by simp)
  have bn:((X 0-C B*X 1 :
   A2)^(s 0)).totalDegree≤s 0:=(eb _ _).trans ((Nat.mul_le_mul_left _ h1).trans (Nat.mul_one _).le)
  have ag:((X 1:A2)^(s 1)).totalDegree≤s 1:=(eb _ _).trans
   (by rw[jH (R:=C_) (1:Fin 2),b3])
  have h2:=(bz _ _).trans (eB bn ag);have h3:=b1 hs
  rw[dv _ _ (fun _=>rfl),al] at h3
  omega
 have:=(c4 (S (P*R))).trans (M (P*R))
 omega
private lemma h_{S:Set E2} (hS:IsConstructibleSet (ae 2) S): ∃(b:Bool) (P:A2),P≠0∧ ∀z:E2,MvPolynomial.eval z P≠0→(z∈S↔b=true):=by
 induction hS with
|@of_zariskiClosed Z hZ =>
  rcases hZ with⟨F,rfl⟩;by_cases B: ∀P∈F,P=0
  · refine⟨true,1,dN,fun z _=>?_⟩
    exact iff_of_true (fun P hP=>by rw[B P hP,bm]) rfl
  · have ag: ∃P∈F,P≠0:=by by_contra h;apply B;intro P hP;by_contra hne;exact h ⟨P,hP,hne⟩
    rcases ag with⟨P,af,ab⟩;refine⟨false,P,ab,fun z hz=>?_⟩
    simp only[bB,Bool.false_eq_true,iff_false]
    exact fun h=>hz (h P af)
|compl _ ih =>
  rcases ih with⟨b,P,hP,hb⟩;refine⟨!b,P,hP,fun z hz=>?_⟩
  rw[Set.mem_compl_iff,hb z hz];cases b<;>simp
|union _ _ ih₁ ih₂ =>
  rcases ih₁ with⟨G,P₁,O,I⟩;rcases ih₂ with⟨l,P₂,M,H⟩;refine⟨G || l,P₁*P₂,bE O M,fun z hz=>?_⟩
  rw[ak] at hz
  rw[Set.mem_union,I z (left_ne_zero_of_mul hz),H z (right_ne_zero_of_mul hz)]
  cases G<;>cases l<;>simp
private lemma i6{f:E2→ℤ} (hf:f∈CF (ae 2)): ∃(c:ℤ) (P:A2),P≠0∧ ∀z:E2,MvPolynomial.eval z P≠0→ f z=c:=by
 refine AddSubgroup.closure_induction (p:=fun g _=> ∃(c:ℤ) (P:A2),P≠0∧ ∀z:E2,MvPolynomial.eval z P≠0→ g z=c) ?_ ?_ ?_ ?_ hf
 · rintro _ ⟨S,hS,rfl⟩;rcases h_ hS with⟨b,P,hP,hb⟩;refine⟨if b=true then 1 else 0,P,hP,fun z hz=>?_⟩
   by_cases l:b=true
   · rw[bP l,dJ ((hb z hz).2 l)]
   · rw[aY l,jP (fun hm=>l ((hb z hz).1 hm))]
 · exact⟨0,1,dN,fun _ _=>rfl⟩
 · rintro B f₂ _ _ ⟨c₁,P₁,hP₁,h1⟩ ⟨c₂,P₂,hP₂,h2⟩;refine⟨c₁+c₂,P₁*P₂,bE hP₁ hP₂,fun z hz=>?_⟩
   rw[ak] at hz
   exact congrArg₂ (·+ ·) (h1 z (left_ne_zero_of_mul hz)) (h2 z (right_ne_zero_of_mul hz))
 · rintro B _ ⟨c₁,P₁,hP₁,h1⟩;exact⟨-c₁,P₁,hP₁,fun z hz=>Jy Neg.neg (h1 z hz)⟩
open MvPolynomial (eval) in
private lemma g1{Q:A2}(hQ:Irreducible Q){S:Set E2} (hS:IsConstructibleSet (ae 2) S): ∃(b:Bool) (B:Set E2),B.Finite∧ ∀z:E2,eval z Q=0→z∉B→(z∈S↔b=true):=by
 induction hS with
|@of_zariskiClosed Z hZ =>
  rcases hZ with⟨F,rfl⟩;by_cases H: ∀P∈F,Q∣P
  · refine⟨true,∅,Set.finite_empty,fun z hz _=>?_⟩
    exact iff_of_true (fun P hP=>by rcases H P hP with⟨R,rfl⟩;rw[ak,hz,bH]) rfl
  · have aK: ∃P∈F,¬Q∣P:=by by_contra h;apply H;intro P hP;by_contra ab;exact h ⟨P,hP,ab⟩
    rcases aK with⟨P,ap,ab⟩;refine⟨false,{z|eval z Q=0∧eval z P=0},bY hQ ab,fun z hz l=>?_⟩
    simp only[bB,Bool.false_eq_true,iff_false]
    exact fun h=>l ⟨hz,h P ap⟩
|compl _ ih =>
  rcases ih with⟨b,B,hB,hb⟩;refine⟨!b,B,hB,fun z hz l=>?_⟩
  rw[Set.mem_compl_iff,hb z hz l];cases b<;>simp
|union _ _ ih₁ ih₂ =>
  rcases ih₁ with⟨I,B₁,ag,af⟩;rcases ih₂ with⟨G,B₂,M,O⟩;refine⟨I || G,B₁∪B₂,ag.union M,fun z hz l=>?_⟩
  rw[Set.mem_union,af z hz (fun h=>l (Or.inl h)),O z hz (fun h=>l (Or.inr h))]
  cases I<;>cases G<;>simp
private lemma go{f:E2→ℤ} (hf:f∈CF (ae 2)) {Q:A2} (hQ:Irreducible Q): ∃(c:ℤ) (B:Set E2),B.Finite∧ ∀z:E2,MvPolynomial.eval z Q=0→z∉B→ f z=c:=by
 refine AddSubgroup.closure_induction (p:=fun g _=> ∃(c:ℤ) (B:Set E2),B.Finite∧ ∀z:E2,MvPolynomial.eval z Q=0→z∉B→ g z=c) ?_ ?_ ?_ ?_ hf
 · rintro _ ⟨S,hS,rfl⟩;rcases g1 hQ hS with⟨b,B,hB,hb⟩;refine⟨if b=true then 1 else 0,B,hB,fun z hz l=>?_⟩
   by_cases G:b=true
   · rw[bP G,dJ ((hb z hz l).2 G)]
   · rw[aY G,jP (fun hm=>G ((hb z hz l).1 hm))]
 · exact⟨0,∅,Set.finite_empty,fun _ _ _=>rfl⟩
 · rintro H f₂ _ _ ⟨c₁,B₁,hB₁,h1⟩ ⟨c₂,B₂,hB₂,h2⟩;exact⟨c₁+c₂,B₁∪B₂,hB₁.union hB₂,fun z hz l=>congrArg₂ (·+ ·) (h1 z hz (fun h=>l (Or.inl h))) (h2 z hz (fun h=>l (Or.inr h)))⟩
 · rintro H _ ⟨c₁,B₁,hB₁,h1⟩;exact⟨-c₁,B₁,hB₁,fun z hz l=>Jy Neg.neg (h1 z hz l)⟩
open MvPolynomial (eval) in
private lemma bR{N:ℕ} (P:MV (Fin N) C_) (z:Fin N→C_):D3 (fun w:Fin N→C_=>eval w P) (∑i:Fin N,eval z (pderiv i P)•Q0 (φ:=fun _:Fin N=>C_) i) z:=by
 induction P using MvPolynomial.induction_on with
|C a =>
  have h0:(∑i:Fin N,eval z (pderiv i (MvPolynomial.C a))•Q0 (φ:=fun _:Fin N=>C_) i)=0:=eM fun i _=>by ext v;simp
  rw[h0]
  simpa using b2 a z
|add p q hp hq =>
  have l:(∑i:Fin N,eval z (pderiv i (p+q))•Q0 (φ:=fun _:Fin N=>C_) i)=(∑i:Fin N,eval z (pderiv i p)•Q0 (φ:=fun _:Fin N=>C_) i)+(∑i:Fin N,eval z (pderiv i q)•Q0 (φ:=fun _:Fin N=>C_) i):=by
   rw[←cU]
   refine aJ rfl fun i _=>?_
   ext v;simp[map_add,add_mul]
  rw[l]
  exact(hp.add hq).congr_of_eventuallyEq (aN fun w=>by simp[map_add])
|mul_X p j hp =>
  have hj:=(Q0 (φ:=fun _:Fin N=>C_) j).hasFDerivAt
   (x:=z)
  refine((hp.mul hj).congr_of_eventuallyEq (aN fun w=>by simp[map_mul])).congr_fderiv (aw fun v=>?_)
  simp only[g4,dY,aP,FunLike.coe_sum,i1,c9,aC,ak,bI,ay,add_mul,cU,c_]
  rw[iK];congr 1
  · exact aJ rfl fun i _=>by ring
  · rw[e0 j]
    · simp[mul_comm]
    · intro i _ B;rw[c1 B.symm,bm,bh,bH]
    · intro h;exact absurd (a1 j) h
private lemma dE{N:ℕ} (P:MV (Fin N) C_) (z:Fin N→C_) (i:Fin N):fderiv C_ (fun w:Fin N→C_=>MvPolynomial.eval w P) z (Pi.single i 1)=MvPolynomial.eval z (pderiv i P):=by
 rw[(bR P z).fderiv]
 simp[Pi.single_apply]
open MvPolynomial (eval) in
private lemma eK{P:A2}(hP:P≠0)(l:E2){ε:R_}(ap:0<ε): ∃z:E2,‖z-l‖<ε∧eval z P≠0:=by
 by_contra O;apply hP;apply dG;intro z;let B:MV (Fin 2) C_ →ₐ[C_] P_:=aeval (![Polynomial.C (l 0)+Polynomial.C (z 0-l 0)*Polynomial.X,Polynomial.C (l 1)+Polynomial.C (z 1-l 1)*Polynomial.X]:Fin 2→P_);have G: ∀(R:A2) (t:C_),(B R).eval t=eval (l+t•(z-l)) R:=fun R t=>by
  induction R using MvPolynomial.induction_on with
 |C a=>simp[B,Polynomial.algebraMap_eq]
 |add p q hp hq=>rw[aC,gb,aC,hp,hq]
 |mul_X p i hp =>
   rw[ak,cJ,ak,hp];fin_cases i<;>simp[B,mul_comm]
 have ag:B P=0:=by
  by_contra I;let δ:R_:=ε/(‖z-l‖+1);have ab:0<δ:=gI ap (by positivity)
  obtain ⟨r,⟨aK,M⟩,hrnot⟩:=((Set.Ioo_infinite ab).sdiff ((B P).roots.toFinset.finite_toSet.image fun t:C_=>t.re)).nonempty;have H: ‖(l+(r:C_)•(z-l))-l‖<ε:=by
   rw[add_sub_cancel_left,cM,aX,dt,bG aK]
   have:=(lt_div_iff₀ (by positivity:(0:R_)< ‖z-l‖+1)).1 M
   nlinarith [a5 (z-l)]
  have af:eval (l+(r:C_)•(z-l)) P=0:=by by_contra hne;exact O ⟨_,H,hne⟩
  exact hrnot ⟨(r:C_),cG.2 ((Polynomial.mem_roots I).2 (by change (B P).eval (r:C_)=0;rw[G P (r:C_),af])),rfl⟩
 have h1:=G P 1
 rw[ag,je,jd,gh] at h1
 exact h1.symm
private def bx(Q:A2):Set E2:={z|MvPolynomial.eval z Q=0}
open MvPolynomial (eval) in
private def dT(Q:A2):Set E2:={z|eval z Q=0∧(eval z (pderiv 0 Q)≠0∨eval z (pderiv 1 Q)≠0)}
private def bi(Q:A2):Set E4:={q|aa.proj q∈dT Q∧q 2*MvPolynomial.eval (aa.proj q) (pderiv 1 Q)-q 3*MvPolynomial.eval (aa.proj q) (pderiv 0 Q)=0}
private lemma eu{Q:A2}(hQ:Irreducible Q):(bx Q\dT Q).Finite:=by
 classical
 have hd:0<Q.totalDegree:=cq hQ;have G: ∃i:Fin 2,pderiv i Q≠0:=by
  by_contra H;have h0:pderiv 0 Q=0:=by by_contra h;exact H ⟨0,h⟩
  have h1:pderiv 1 Q=0:=by by_contra h;exact H ⟨1,h⟩
  have af:Q.support.Nonempty:=MvPolynomial.support_nonempty.2 hQ.ne_zero;obtain ⟨s,hs,O⟩:=Finset.exists_mem_eq_sup Q.support af (fun s=>s.sum fun _ e=>e);have aK:s 0+s 1=Q.totalDegree:=by
   have:(s.sum fun _ e=>e)=Q.totalDegree:=O.symm;simpa[Finsupp.sum_fintype,Fin.sum_univ_two] using this
  by_cases a0:0<s 0
  · let s':Fin 2 →₀ ℕ:=s-single 0 1;have B:s'+single 0 1=s:=by
     ext i;fin_cases i
     · change s 0-(single (0:Fin 2) 1) 0+(single (0:Fin 2) 1) 0=s 0
       rw[jW];omega
     · simp[s']
    have hc:=Jy (coeff s') h0
    rw[MvPolynomial.coeff_pderiv,B,gk] at hc
    have l:((s' 0+1:ℕ):C_)≠0:=dc.2 (cg _);exact a_.1 hs ((ca.1 (by simpa using hc)).resolve_right l)
  · have bn:0<s 1:=by omega
    let s':Fin 2 →₀ ℕ:=s-single 1 1;have B:s'+single 1 1=s:=by
     ext i;fin_cases i
     · simp[s']
     · change s 1-(single (1:Fin 2) 1) 1+(single (1:Fin 2) 1) 1=s 1
       rw[jW];omega
    have hc:=Jy (coeff s') h1
    rw[MvPolynomial.coeff_pderiv,B,gk] at hc
    have l:((s' 1+1:ℕ):C_)≠0:=dc.2 (cg _);exact a_.1 hs ((ca.1 (by simpa using hc)).resolve_right l)
 rcases G with⟨i,M⟩;have I: ¬(Q∣pderiv i Q):=by
  rintro⟨R,hR⟩;have ab:R≠0:=fun h0=>M (by simp[hR,h0])
  have ag:=g6 hd ab;have ap:=cK i hd
  rw[←hR] at ag;omega
 refine(bY hQ I).subset fun z hz=>⟨hz.1,?_⟩
 by_contra l;refine hz.2 ⟨hz.1,?_⟩;fin_cases i
 · exact Or.inl l
 · exact Or.inr l
private lemma f8{Q:A2}(hQ:Irreducible Q):(bx Q).Infinite:=by
 have hd:0<Q.totalDegree:=cq hQ;rcases c5 hd Set.finite_empty with⟨B,c,_,hc,aK,M⟩;let Qs:=aG B Q;have I: ∀u:C_,∃v:C_,MvPolynomial.eval ![u-B*v,v] Q=0:=fun u=>by
  let p:P_:=(aE Qs).map (evalRingHom u);have ap:p.coeff Q.totalDegree=c:=by simp[p,Qs,M]
  have l:0<p.natDegree:=aZ hd (eg
   (ap.symm▸hc))
  obtain ⟨v,hv⟩:=IsAlgClosed.exists_root p (by
   rw[Polynomial.degree_eq_natDegree (fun h0=>by simp[h0] at l)]
   exact_mod_cast l.ne')
  refine⟨v,?_⟩
  rw[←cx,←bQ]
  exact hv
 choose fv af using I;have ab:Injective (fun u:C_=>(![u-B*fv u,fv u]:E2)):=by
  intro G H h;have h0:=Jy (· 0) h;have h1:=Jy (· 1) h;simp only[aU,a8] at h0 h1
  have ag:fv G=fv H:=h1;have O:G-B*fv G=H-B*fv H:=h0
  rw[ag] at O;exact sub_left_injective O
 exact(Set.infinite_range_of_injective ab).mono (by rintro _ ⟨u,rfl⟩;exact af u)
private lemma fb{Q:A2}(hQ:Irreducible Q):bx Q⊆closure (dT Q)∧(∀Z₁ Z₂,(ae 2).isZariskiClosed Z₁→(ae 2).isZariskiClosed Z₂→ bx Q⊆Z₁∪Z₂→ bx Q⊆Z₁∨bx Q⊆Z₂):=by
 have hd:0<Q.totalDegree:=cq hQ;have cP:=eu hQ;constructor
 · intro p hp;by_cases d3:p∈dT Q
   · exact gY d3
   rw[Metric.mem_closure_iff]
   intro ε cw;rcases c5 hd Set.finite_empty with⟨B,c,_,hc,d2,cV⟩;let Qs:=aG B Q;let l:C_:=p 0+B*p 1;let G:C_:=p 1;let g:ℕ→P_:=fun n=>(aE Qs).map (evalRingHom (l+((n+1:ℕ):C_)⁻¹));let H:P_:=(aE Qs).map (evalRingHom l);have I:Tendsto (fun n:ℕ=>l+((n+1:ℕ):C_)⁻¹)
    atTop (nhds l):=by
    have h0:Tendsto (fun n:ℕ=>((n+1:ℕ):R_)⁻¹) atTop (nhds 0):=tendsto_inv_atTop_nhds_zero_nat.comp (bU 1);have h1:Tendsto (fun n:ℕ=>((n+1:ℕ):C_)⁻¹) atTop (nhds 0):=Complex.ofReal_zero▸(((Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.comp h0).congr
     fun n=>by simp[Function.comp])
    simpa using tendsto_const_nhds.add h1
   have ab:H≠0:=fun h0=>hc (by
    have:=Jy (fun r:P_=>r.coeff Q.totalDegree) h0
    simpa[H,Qs,cV] using this)
   have ch:H.eval G=0:=by
    dsimp only[H];rw[bQ,cx]
    have bK:(![l-B*G,G]:E2)=p:=by ext i;fin_cases i<;>simp[l,G]
    rwa[bK]
   let η:R_:=ε/(2*(‖B‖+1));have e2:0<η:=gI cw (by positivity)
   have e3: ∀k:ℕ,Tendsto (fun n:ℕ=>(g n).coeff k) atTop (nhds (H.coeff k)):=fun k=>by
    simp only[g,H,ct,ft]
    exact(((aE Qs).coeff k).continuous.continuousAt (x:=l)).tendsto.comp I
   have eR:=ip
    (fun n=>bu.trans d2)
    (bu.trans d2)
    (fun k=>e3 k)
    ab ch e2
   have ag: ∀ᶠ n:ℕ in atTop,‖((n+1:ℕ):C_)⁻¹‖<ε/2:=by
    have:=g8.1 I (ε/2) (dn cw)
    filter_upwards[this] with n hn
    simpa[dist_eq_norm] using hn
   have a0: ∀ᶠ n:ℕ in atTop,l+((n+1:ℕ):C_)⁻¹∉(fun z:E2=>z 0+B*z 1) ''
    (bx Q\dT Q):=by
    have ap:=cP.image (fun z:E2=>z 0+B*z 1);have bp:Injective (fun n:ℕ=>l+((n+1:ℕ):C_)⁻¹):=fun a b h=>by
     have h1:((a+1:ℕ):C_)=((b+1:ℕ):C_):=inv_injective (ig h);exact Nat.succ.inj (Nat.cast_injective h1)
    have O:((fun n:ℕ=>l+((n+1:ℕ):C_)⁻¹) ⁻¹'
     ((fun z:E2=>z 0+B*z 1) '' (bx Q\dT Q))).Finite:=ap.preimage bp.injOn
    exact dF.2 ⟨O.toFinset.sup id+1,fun n hn db=>absurd (Finset.le_sup (f:=id) (O.mem_toFinset.2 db)) (by dsimp;omega)⟩
   rcases (eR.and (ag.and a0)).exists with⟨n,⟨v,hv,e1⟩,hnε,hnav⟩;let z:E2:= ![l+((n+1:ℕ):C_)⁻¹ - B*v,v];have ev:z∈bx Q:=by
    change MvPolynomial.eval z Q=0
    rw[←cx,←bQ];exact e1
   have d1:z∈dT Q:=by
    by_contra M;exact hnav ⟨z,⟨ev,M⟩,by simp[z]⟩
   refine⟨z,d1,?_⟩
   rw[dist_comm,bj,gg cw]
   intro i;fin_cases i
   · have heq:z 0-p 0=((n+1:ℕ):C_)⁻¹ - B*(v-G):=by dsimp[z,l,G];ring
     have h1: ‖B*(v-G)‖<ε/2:=by
      rw[ff]
      have:=jZ hv (by positivity:(0:R_)< ‖B‖+1)
      have h2:(‖B‖+1)*η=ε/2:=by dsimp[η];field_simp[show (‖B‖+1:R_)≠0 by positivity]
      nlinarith [a5 (v-G),a5 B]
     change ‖z 0-p 0‖<ε;rw[heq]
     exact(norm_sub_le _ _).trans_lt (by linarith)
   · change ‖v-G‖<ε
     have:=jZ hv (by positivity:(0:R_)<2*(‖B‖+1))
     have h2:2*(‖B‖+1)*η=ε:=by dsimp[η];field_simp[show (‖B‖+1:R_)≠0 by positivity]
     nlinarith [a5 B,a5 (v-G)]
 · rintro Z₁ Z₂ ⟨F₁,rfl⟩ ⟨F₂,rfl⟩ hcov;by_contra M;rw[jI] at M
   have da: ∃P∈F₁,¬Q∣P:=by
    by_contra h;apply M.1;intro z hz P hP;have af:Q∣P:=by by_contra hnd;exact h ⟨P,hP,hnd⟩
    rcases af with⟨R,rfl⟩;rw[ak,hz,bH]
   have c0: ∃P∈F₂,¬Q∣P:=by
    by_contra h;apply M.2;intro z hz P hP;have af:Q∣P:=by by_contra hnd;exact h ⟨P,hP,hnd⟩
    rcases af with⟨R,rfl⟩;rw[ak,hz,bH]
   rcases da with⟨P₁,cQ,aK⟩;rcases c0 with⟨P₂,br,bn⟩;have eq:=(bY hQ aK).union
    (bY hQ bn)
   exact f8 hQ (eq.subset fun z hz=>by
    rcases hcov hz with h1|h2
    · exact Or.inl ⟨hz,h1 P₁ cQ⟩
    · exact Or.inr ⟨hz,h2 P₂ br⟩)
section
open MvPolynomial (eval)
private lemma cr{Q:A2}{p:E2}(hp:p∈dT Q):Vb (bx Q) 1 p∧holTangentSet (bx Q) p={v:E2|eval p (pderiv 0 Q)*v 0+eval p (pderiv 1 Q)*v 1=0}:=by
 have l:=ep (S:=bx Q)
  (P:=fun z=>eval z Q) bJ (aS p) hp.1
  (dR Q).differentiableOn hp.1 (fun _ _=>Iff.rfl)
  (by simpa only[dE] using hp.2)
 refine⟨l.1,l.2.trans ?_⟩
 ext v
 simp only[bB,(bR Q p).fderiv,al,g4,dY,aP,ay]
private lemma gM{Q:A2}(hQ:Irreducible Q):bi Q⊆smoothConormal aa (bx Q) 1∧smoothConormal aa (bx Q) 1⊆closure (bi Q):=by
 constructor
 · rintro q ⟨hp,af⟩
   rw[dZ]
   rcases cr hp with⟨e3,hm⟩;refine⟨e3,fun v hv=>?_⟩
   rw[hm,bB] at hv
   simp only[al,natAdd]
   change q 2*v 0+q 3*v 1=0;set a₀:=eval (aa.proj q) (pderiv 0 Q);set a₁:=eval (aa.proj q) (pderiv 1 Q);rcases hp.2 with ha₀|ha₁
   · apply aI ha₀
     linear_combination v 1*(-af)+q 2*hv
   · apply aI ha₁
     linear_combination v 0*af+q 3*hv
 · intro q hq
   rw[dZ] at hq
   rcases hq with⟨e3,af⟩;let p:=aa.proj q;by_cases ev:p∈dT Q
   · refine gY ⟨ev,?_⟩
     let v:E2:= ![eval p (pderiv 1 Q),-eval p (pderiv 0 Q)];have hv:v∈holTangentSet (bx Q) p:=by rw[(cr ev).2];change _*v 0+_*v 1=0;dsimp[v];ring
     have h0:=af v hv;simp only[al,natAdd,v,aU,a8] at h0
     change q 2*_+q 3*(-_)=0 at h0;linear_combination h0
   rcases e3 with⟨_,hpQ,U,V,ψ,ψInv,hU,hV,hpU,hψ0,hmaps,hinv_maps,hlinv,hrinv,hψ_d,hψInv_d,hiff⟩;let l:E2:=Pi.single 0 1;let v:E2:=fderiv C_ ψInv 0 l;have hl:(0:E2)∈V:=hψ0▸hmaps hpU;have e2:v≠0:=by
    intro G;have hw:fderiv C_ ψ p v=l:=by
     let ch:V1 E2 2:=⟨U,V,ψ,ψInv,hU,hV,‹_›,hinv_maps,hlinv,hrinv,hψ_d.continuousOn,hψInv_d.continuousOn⟩;simpa[ch,hψ0,v] using bM (c:=ch) ⟨hψ_d,hψInv_d⟩ hpU l
    rw[G,bm] at hw
    exact(iI C_) (by simpa[l] using (Jy (· 0) hw).symm)
   rcases cS.1 hV 0 hl with⟨r,hr,cw⟩;let γ:C_→E2:=fun t=>ψInv (t•l);have ab: ∀t:C_,‖t‖<r→γ t∈bx Q:=fun t ht=>by
    have db:t•l∈V:=cw (by
     rw[aH,ac,cM]
     have he: ‖l‖=1:=by refine dM ((b6 en).2 fun i=>by fin_cases i<;>simp[l]) (by simpa[l] using ba l 0)
     rwa[he,b3])
    refine(hiff (γ t) (hinv_maps db)).2 fun i hi=>?_
    rw[hrinv _ db];fin_cases i
    · exact absurd hi (by norm_num)
    · simp[l]
   have eq:γ 0=p:=by simp only[γ,jw,←hψ0];exact hlinv p hpU
   have M: ∀t:C_,‖t‖<r→HasDerivAt γ (fderiv C_ ψInv (t•l) l) t:=fun t ht=>by
    have db:t•l∈V:=cw (by
     rw[aH,ac,cM]
     have he: ‖l‖=1:=by refine dM ((b6 en).2 fun i=>by fin_cases i<;>simp[l]) (by simpa[l] using ba l 0)
     rwa[he,b3])
    exact(hψInv_d.differentiableAt (hV.mem_nhds db)).hasFDerivAt.comp_hasDerivAt t (by simpa using (bg t).smul_const l)
   have da:v∈holTangentSet (bx Q) p:=by
    have br:=M 0 (by simpa using hr)
    refine⟨γ,eq,?_,br.differentiableAt,by
     simpa[v] using Jy (fun L:C_ →L[C_] E2=>L 1) br.hasFDerivAt.fderiv⟩
    filter_upwards[aj (0:C_) hr] with t ht
    exact ab t (by simpa[dist_zero_right] using ht)
   have hs:q 2*v 0+q 3*v 1=0:=by simpa[Fin.sum_univ_two,natAdd] using af v da
   have a0:D6 (fun t:C_=>fderiv C_ ψInv (t•l) l) (ball 0 r):=by
    have hA:=(cI 1 hV hψInv_d).continuousOn_fderiv_of_isOpen hV le_rfl;exact((ContinuousLinearMap.apply C_ E2 l).continuous.comp_continuousOn (hA.comp (continuous_id.smul aq).continuousOn fun t ht=>cw (by
     rw[aH,ac,cM]
     have he: ‖l‖=1:=by refine dM ((b6 en).2 fun i=>by fin_cases i<;>simp[l]) (by simpa[l] using ba l 0)
     rw[he,b3];simpa[dist_zero_right] using ht)))
   have bp: ∀aK ap:C_,‖aK‖<r→ ‖ap‖<r→γ aK=γ ap→ aK=ap:=by
    intro aK ap h1 h2 heq;have hC:aK•l∈V:=cw (by
     rw[aH,ac,cM,show ‖l‖=1 by refine dM ((b6 en).2 fun i=>by fin_cases i<;>simp[l]) (by simpa[l] using ba l 0),b3]
     exact h1)
    have hD:ap•l∈V:=cw (by
     rw[aH,ac,cM,show ‖l‖=1 by refine dM ((b6 en).2 fun i=>by fin_cases i<;>simp[l]) (by simpa[l] using ba l 0),b3]
     exact h2)
    have:=Jy (fun z=>ψ z 0) heq
    dsimp only[γ] at this
    rw[hrinv _ hC,hrinv _ hD] at this
    simpa[l] using this
   have ho:Tendsto (fun n:ℕ=>((r/2:R_):C_)*((n+1:ℕ):C_)⁻¹)
    atTop (nhds 0):=by
    have h1:Tendsto (fun n:ℕ=>((n+1:ℕ):R_)⁻¹) atTop (nhds 0):=tendsto_inv_atTop_nhds_zero_nat.comp (bU 1);simpa using tendsto_const_nhds.mul ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).congr fun n=>by simp)
   let tn:ℕ→C_:=fun n=>((r/2:R_):C_)*((n+1:ℕ):C_)⁻¹;have I: ∀n,‖tn n‖<r:=fun n=>by
    dsimp only[tn]
    rw[ff,gw,aX,dt,bG (dn hr),el]
    have h1:((n+1:ℕ):R_)⁻¹≤1:=inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
    nlinarith
   have cV:Injective tn:=fun a b h=>by
    have hF:((r/2:R_):C_)≠0:=by exact_mod_cast (dn hr).ne'
    exact Nat.succ.inj (Nat.cast_injective (inv_injective (aI hF h)))
   have d2: ∀ᶠ n in atTop,γ (tn n)∈dT Q:=by
    have O:((fun n=>γ (tn n)) ⁻¹' (bx Q\dT Q)).Finite:=(eu hQ).preimage fun a _ b _ h=>cV (bp _ _ (I a) (I b) h);refine dF.2 ⟨O.toFinset.sup id+1,fun n hn=>?_⟩
    by_contra hx;have hh:n∈O.toFinset:=O.mem_toFinset.2 ⟨ab _ (I n),hx⟩;have hB:n≤O.toFinset.sup id:=Finset.le_sup (f:=id) hh;omega
   have B:Tendsto (fun n=>fderiv C_ ψInv (tn n•l) l)
    atTop (nhds v):=by
    have hc:ContinuousAt (fun t:C_=>fderiv C_ ψInv (t•l) l) 0:=a0.continuousAt (aj 0 hr);have hz:fderiv C_ ψInv ((0:C_)•l) l=v:=by simp[v]
    exact hz▸hc.tendsto.comp ho
   have eR:v 0≠0∨v 1≠0:=by
    by_contra h;rw[jI] at h
    apply e2;ext i;fin_cases i
    · exact au.1 h.1
    · exact au.1 h.2
   let H:ℕ→E2:=fun n=>let w:=fderiv C_ ψInv (tn n•l) l
    if v 0≠0 then ![-q 3*w 1/w 0,q 3] else ![q 2,-q 2*w 0/w 1]
   have bn:Tendsto (fun n=>cotPair (γ (tn n)) (H n))
    atTop (nhds q):=by
    have hf:Tendsto (fun n=>γ (tn n)) atTop (nhds p):=by
     have hc:ContinuousAt γ 0:=(M 0 (by simpa using hr)).continuousAt
     rw[←eq];exact hc.tendsto.comp ho
    have hk:Tendsto H atTop (nhds fun i=>q (natAdd 2 i)):=by
     rw[aT];intro i;by_cases G:v 0≠0
     · have cP:=(ai 0).continuousAt.tendsto.comp B;have bK:=(ai 1).continuousAt.tendsto.comp B;fin_cases i
       · simp only[H,bP G,Fin.zero_eta,Fin.isValue,aU,natAdd]
         have cQ: -q 3*v 1/v 0=q 2:=by rw[gr G];linear_combination -hs
         exact cQ▸((tendsto_const_nhds.mul bK).div cP G)
       · simp only[H,bP G,Fin.mk_one,Fin.isValue,a8,natAdd]
         exact a6
     · have d1:v 1≠0:=eR.resolve_left G;have cP:=(ai 0).continuousAt.tendsto.comp B;have bK:=(ai 1).continuousAt.tendsto.comp B;fin_cases i
       · simp only[H,aY G,Fin.zero_eta,Fin.isValue,aU,natAdd]
         exact a6
       · simp only[H,aY G,Fin.mk_one,Fin.isValue,a8,natAdd]
         have cQ: -q 2*v 0/v 1=q 3:=by rw[gr d1];linear_combination -hs
         exact cQ▸((tendsto_const_nhds.mul cP).div bK d1)
    rw[←iW q,aT]
    intro k;refine addCases (fun i=>?_) (fun i=>?_) k
    · have h1:(fun n=>cotPair (γ (tn n)) (H n) (castAdd 2 i))=fun n=>γ (tn n) i:=funext fun _=>fO i;have h2:cotPair (fun j=>q (castAdd 2 j)) (fun j=>q (natAdd 2 j)) (castAdd 2 i)=p i:=fO i
      rw[h1,h2];exact aT.1 hf i
    · have h1:(fun n=>cotPair (γ (tn n)) (H n) (natAdd 2 i))=fun n=>H n i:=funext fun _=>eN i;have h2:cotPair (fun j=>q (castAdd 2 j)) (fun j=>q (natAdd 2 j)) (natAdd 2 i)=q (natAdd 2 i):=eN i
      rw[h1,h2];exact aT.1 hk i
   have c0: ∀ᶠ n in atTop,cotPair (γ (tn n)) (H n)∈bi Q:=by
    have fv: ∀ᶠ n in atTop,(v 0≠0→ fderiv C_ ψInv (tn n•l) l 0≠0)∧(¬v 0≠0→ fderiv C_ ψInv (tn n•l) l 1≠0):=by
     by_cases G:v 0≠0
     · filter_upwards[((ai 0).continuousAt.tendsto.comp B).eventually_ne G] with n hn
       exact⟨fun _=>hn,fun h=>absurd G h⟩
     · have d1:v 1≠0:=eR.resolve_left G;filter_upwards[((ai 1).continuousAt.tendsto.comp B).eventually_ne d1] with n hn
       exact⟨fun h=>absurd h G,fun _=>hn⟩
    filter_upwards[d2,fv] with n e1 d3
    have hj:aa.proj (cotPair (γ (tn n)) (H n))=γ (tn n):=funext fun i=>bS _ _ i;refine⟨hj.symm▸e1,?_⟩
    rw[hj]
    let w:=fderiv C_ ψInv (tn n•l) l;have ag:w∈holTangentSet (bx Q) (γ (tn n)):=by
     have gn:HasDerivAt (fun t=>eval (γ t) Q)
      (fderiv C_ (fun z=>eval z Q) (γ (tn n)) w) (tn n):=(bR Q (γ (tn n))).fderiv▸((dR Q).differentiableAt.hasFDerivAt.comp_hasDerivAt (tn n) (M (tn n) (I n)))
     have hb:(fun t=>eval (γ t) Q) =ᶠ[nhds (tn n)] fun _=>0:=by
      filter_upwards[Metric.isOpen_ball.mem_nhds (show tn n∈ball (0:C_) r by
       simpa[dist_zero_right] using I n)] with t ht
      exact ab t (by simpa[dist_zero_right] using ht)
     have hy:fderiv C_ (fun z=>eval z Q) (γ (tn n)) w=0:=(gn.congr_of_eventuallyEq (eW hb)).unique (cz (tn n) (0:C_))
     rw[(cr e1).2,bB]
     rw[(bR Q (γ (tn n))).fderiv] at hy
     simpa[Fin.sum_univ_two] using hy
    rw[(cr e1).2,bB] at ag
    set a₀:=eval (γ (tn n)) (pderiv 0 Q);set a₁:=eval (γ (tn n)) (pderiv 1 Q);change H n 0*a₁-H n 1*a₀=0;by_cases G:v 0≠0
    · have ha:=d3.1 G;simp only[H,bP G,aU,a8]
      change (-q 3*w 1/w 0)*a₁-q 3*a₀=0;apply aI ha
      rw[bh,mul_sub,←bF,ci _ ha]
      linear_combination -q 3*ag
    · have hu:=d3.2 G;simp only[H,aY G,aU,a8]
      change q 2*a₁-(-q 2*w 0/w 1)*a₀=0;apply aI hu
      have hd:w 1*(-q 2*w 0/w 1*a₀)= -(q 2*w 0*a₀):=by rw[←bF,ci _ hu];ring
      rw[bh,mul_sub,hd]
      linear_combination q 2*ag
   exact mem_closure_of_tendsto bn c0
end
open MvPolynomial (X eval) in
private lemma cR{Q:A2}{q:E4}(hq:q∈bi Q) :
 let ΛQ:=conormalClosure aa (bx Q) 1
 Vb ΛQ 2 q∧(∀u∈holTangentSet ΛQ q,∀w∈holTangentSet ΛQ q,canonicalSymplectic u w=0)∧(holTangentSet ΛQ q={v:E4 |
  let p:=aa.proj q;let B:=eval p (pderiv 0 Q);let G:=eval p (pderiv 1 Q);let I:=q 2*eval p (pderiv 0 (pderiv 1 Q))-q 3*eval p (pderiv 0 (pderiv 0 Q));let O:=q 2*eval p (pderiv 1 (pderiv 1 Q))-q 3*eval p (pderiv 1 (pderiv 0 Q))
  B*v 0+G*v 1=0∧I*v 0+O*v 1+G*v 2-B*v 3=0}):=by
 intro ΛQ;let p:=aa.proj q;have hp:p∈dT Q:=hq.1;have hj:q 2*eval p (pderiv 1 Q)-q 3*eval p (pderiv 0 Q)=0:=hq.2;let WQ:Set E4:={r|eval (aa.proj r) Q=0∧r 2*eval (aa.proj r) (pderiv 1 Q)-r 3*eval (aa.proj r) (pderiv 0 Q)=0};have hh:(ae (2+2)).isZariskiClosed WQ:=by
  let ab:MV (Fin 2) C_ →ₐ[C_] A4:=aeval (![X 0,X 1] :
   Fin 2→A4)
  have d1: ∀(R:A2) (r:E4),eval r (ab R)=eval (aa.proj r) R:=fun R r=>by
   induction R using MvPolynomial.induction_on with
  |C a=>simp[ab]
  |add r₁ r₂ h1 h2=>simp only[aC] at h1 h2 ⊢;rw[h1,h2]
  |mul_X r₁ i h1 =>
    rw[ak,ak,h1,ak]
    fin_cases i<;>simp[ab,aa]
  let P₁:=ab Q;let P₂:=X 2*ab (pderiv 1 Q)-X 3*ab (pderiv 0 Q);refine⟨{P₁,P₂},?_⟩
  ext r
  simp only[WQ,bB,Set.mem_insert_iff,dw,forall_eq_or_imp,forall_eq,P₁,P₂,et,ak,bI,d1]
 have ev:smoothConormal aa (bx Q) 1⊆WQ:=by
  intro r hr
  rw[dZ] at hr
  refine⟨hr.1.2.1,?_⟩
  by_cases ha:aa.proj r∈dT Q
  · let v:E2:= ![eval (aa.proj r) (pderiv 1 Q),-eval (aa.proj r) (pderiv 0 Q)];have hv:v∈holTangentSet (bx Q) (aa.proj r):=by rw[(cr ha).2];change _*v 0+_*v 1=0;dsimp[v];ring
    have h0:=hr.2 v hv;simp only[al,natAdd,v,aU,a8] at h0
    change r 2*_+r 3*(-_)=0 at h0;linear_combination h0
  · have kt:eval (aa.proj r) (pderiv 0 Q)=0:=by by_contra h;exact ha ⟨hr.1.2.1,Or.inl h⟩
    have h4:eval (aa.proj r) (pderiv 1 Q)=0:=by by_contra h;exact ha ⟨hr.1.2.1,Or.inr h⟩
    simp[kt,h4]
 have aK:ΛQ⊆WQ:=fun r hr=>hr WQ ⟨hh,ev⟩;have af:bi Q⊆ΛQ:=fun r hr Z ⟨_,hZ⟩=>hZ (by
  rw[dZ]
  rcases cr hr.1 with⟨hW,hR⟩;refine⟨hW,fun v hv=>?_⟩
  rw[hR,bB] at hv
  simp only[al,natAdd];change r 2*v 0+r 3*v 1=0;rcases hr.1.2 with l|H
  · apply aI l;linear_combination v 1*(-hr.2)+r 2*hv
  · apply aI H;linear_combination v 0*hr.2+r 3*hv)
 rcases (cr hp).1 with⟨_,_,Uc,Vc,ψc,ψcInv,hUc,hVc,hpUc,hψc0,hmapsc,hinv_mapsc,hlinvc,hrinvc,hψc_d,hψcInv_d,hiffc⟩;let A₀:E2→C_:=fun z=>eval z (pderiv 0 Q);let A₁:E2→C_:=fun z=>eval z (pderiv 1 Q);have a0:D2 A₀:=dR _;have bp:D2 A₁:=dR _;have ap:D2 aa.proj:=differentiable_pi.2 fun i=>aR (castAdd 2 i);have hs:Vb ΛQ 2 q:=by
  rcases hp.2 with l|H
  · let Uc':Set E2:=Uc∩{z|A₀ z≠0};have M:IsOpen Uc':=hUc.inter (isOpen_ne.preimage a0.continuous);let Vc':Set E2:=Vc∩ψcInv ⁻¹' Uc';have ch:IsOpen Vc':=hψcInv_d.continuousOn.isOpen_inter_preimage hVc M;let U:Set E4:={r|aa.proj r∈Uc'};let V:Set E4:={w|(![w 0,w 2]:E2)∈Vc'};let Ψ:E4→E4:=fun r=> ![ψc (aa.proj r) 0,r 2-q 2,ψc (aa.proj r) 1,r 3-r 2*A₁ (aa.proj r)*(A₀ (aa.proj r))⁻¹];let ΨInv:E4→E4:=fun w=>let z:=ψcInv ![w 0,w 2]
     let gn:=w 1+q 2
     ![z 0,z 1,gn,w 3+gn*A₁ z*(A₀ z)⁻¹]
    have cV:IsOpen U:=M.preimage aa.continuous_proj;have db:D2 (fun w:E4=>(![w 0,w 2]:E2)):=differentiable_pi.2 fun i=>by fin_cases i<;>exact aR _
    have da:IsOpen V:=ch.preimage db.continuous;have hz:q∈U:=⟨hpUc,l⟩;have hf:Ψ q=0:=by
     ext i;fin_cases i
     · simp[Ψ,p,hψc0]
     · simp[Ψ]
     · simp[Ψ,p,hψc0]
     · simp only[Ψ,Fin.reduceFinMk,Matrix.cons_val,d9]
       change q 3-q 2*A₁ p*(A₀ p)⁻¹=0;apply jp l
       rw[bH,kb,bF,cC l,b3]
       linear_combination -hj
    have e2:MapsTo Ψ U V:=fun r hr=>by
     have bn:(![ψc (aa.proj r) 0,ψc (aa.proj r) 1]:E2)=ψc (aa.proj r):=by ext i;fin_cases i<;>rfl
     change (![ψc (aa.proj r) 0,ψc (aa.proj r) 1]:E2)∈Vc'
     rw[bn]
     exact⟨hmapsc hr.1,by change ψcInv (ψc _)∈Uc';rwa[hlinvc _ hr.1]⟩
    have bK:MapsTo ΨInv V U:=fun w hw=>by
     have c0:aa.proj (ΨInv w)=ψcInv ![w 0,w 2]:=by ext i;fin_cases i<;>rfl
     change aa.proj (ΨInv w)∈Uc';rw[c0];exact hw.2
    have e1:D0 Ψ U:=by
     have hd:D0 (fun r=>ψc (aa.proj r)) U:=hψc_d.comp ap.differentiableOn (fun _ hr=>hr.1);refine cn.2 fun i=>?_
     fin_cases i
     · exact(Q0 (φ:=fun _:Fin 2=>C_) 0).differentiable.comp_differentiableOn hd
     · exact((aR 2).sub (aV _)).differentiableOn
     · exact(Q0 (φ:=fun _:Fin 2=>C_) 1).differentiable.comp_differentiableOn hd
     · exact(aR 3).differentiableOn.sub (((aR 2).mul (bp.comp ap)).differentiableOn.mul ((a0.comp ap).differentiableOn.inv fun _ hr=>hr.2))
    have cw:D0 ΨInv V:=by
     have d2:D0 (fun w:E4=>ψcInv ![w 0,w 2]) V:=hψcInv_d.comp db.differentiableOn (fun _ hw=>hw.1);have eq:D0 (fun w:E4=>w 1+q 2) V:=((aR 1).add (aV _)).differentiableOn;refine cn.2 fun i=>?_
     fin_cases i
     · exact(Q0 (φ:=fun _:Fin 2=>C_) 0).differentiable.comp_differentiableOn d2
     · exact(Q0 (φ:=fun _:Fin 2=>C_) 1).differentiable.comp_differentiableOn d2
     · exact eq
     · exact(aR 3).differentiableOn.add ((eq.mul (bp.comp_differentiableOn d2)).mul ((a0.comp_differentiableOn d2).inv fun _ hw=>hw.2.2))
    refine⟨by omega,af hq,U,V,Ψ,ΨInv,cV,da,hz,hf,e2,bK,fun r hr=>?_,fun w hw=>?_,e1,cw,fun r hr=>?_⟩
    · have bn:(![ψc (aa.proj r) 0,ψc (aa.proj r) 1]:E2)=ψc (aa.proj r):=by ext i;fin_cases i<;>rfl
      ext i;fin_cases i
      · exact Jy (· 0) ((Jy ψcInv bn).trans (hlinvc _ hr.1))
      · exact Jy (· 1) ((Jy ψcInv bn).trans (hlinvc _ hr.1))
      · change r 2-q 2+q 2=r 2;ring
      · have hA:ψcInv ![ψc (aa.proj r) 0,ψc (aa.proj r) 1]=aa.proj r:=(Jy ψcInv bn).trans (hlinvc _ hr.1);change (r 3-r 2*A₁ (aa.proj r)*(A₀ (aa.proj r))⁻¹)+(r 2-q 2+q 2)*A₁ (ψcInv ![ψc (aa.proj r) 0,ψc (aa.proj r) 1])*(A₀ (ψcInv ![ψc (aa.proj r) 0,ψc (aa.proj r) 1]))⁻¹=r 3
        rw[hA];ring
    · have c0:aa.proj (ΨInv w)=ψcInv ![w 0,w 2]:=by ext i;fin_cases i<;>rfl
      ext i;fin_cases i
      · change ψc (aa.proj (ΨInv w)) 0=w 0;rw[c0,hrinvc _ hw.1];rfl
      · change w 1+q 2-q 2=w 1;ring
      · change ψc (aa.proj (ΨInv w)) 1=w 2;rw[c0,hrinvc _ hw.1];rfl
      · change (w 3+(w 1+q 2)*A₁ _*(A₀ _)⁻¹)-(w 1+q 2)*A₁ (aa.proj (ΨInv w))*(A₀ (aa.proj (ΨInv w)))⁻¹=w 3
        rw[c0];ring
    · constructor
      · intro hrΛ i hi;rcases aK hrΛ with⟨e3,hC⟩;fin_cases i
        · exact absurd hi (by simp)
        · exact absurd hi (by simp)
        · exact(hiffc _ hr.1).1 e3 1 le_rfl
        · change r 3-r 2*A₁ (aa.proj r)*(A₀ (aa.proj r))⁻¹=0;apply jp hr.2
          rw[bH,kb,bF,cC hr.2,b3]
          linear_combination -hC
      · intro he;have e3:aa.proj r∈bx Q:=(hiffc _ hr.1).2 fun i hi=>by
         fin_cases i
         · exact absurd hi (by norm_num)
         · exact he ⟨2,by omega⟩ (by norm_num)
        have h3:r 3-r 2*A₁ (aa.proj r)*(A₀ (aa.proj r))⁻¹=0 :=
         by simpa[Ψ] using he ⟨3,by omega⟩ (by norm_num)
        refine af ⟨⟨e3,Or.inl hr.2⟩,?_⟩
        have hm:(r 3-r 2*A₁ (aa.proj r)*(A₀ (aa.proj r))⁻¹)*A₀ (aa.proj r)=0*A₀ (aa.proj r):=Jy (·*A₀ (aa.proj r)) h3
        rw[bH,kb,bF,cC hr.2,b3] at hm
        linear_combination -hm
  · let Uc':Set E2:=Uc∩{z|A₁ z≠0};have M:IsOpen Uc':=hUc.inter (isOpen_ne.preimage bp.continuous);let Vc':Set E2:=Vc∩ψcInv ⁻¹' Uc';have ch:IsOpen Vc':=hψcInv_d.continuousOn.isOpen_inter_preimage hVc M;let U:Set E4:={r|aa.proj r∈Uc'};let V:Set E4:={w|(![w 0,w 2]:E2)∈Vc'};let Ψ:E4→E4:=fun r=> ![ψc (aa.proj r) 0,r 3-q 3,ψc (aa.proj r) 1,r 2-r 3*A₀ (aa.proj r)*(A₁ (aa.proj r))⁻¹];let ΨInv:E4→E4:=fun w=>let z:=ψcInv ![w 0,w 2]
     let hb:=w 1+q 3
     ![z 0,z 1,w 3+hb*A₀ z*(A₁ z)⁻¹,hb]
    have cV:IsOpen U:=M.preimage aa.continuous_proj;have db:D2 (fun w:E4=>(![w 0,w 2]:E2)):=differentiable_pi.2 fun i=>by fin_cases i<;>exact aR _
    have da:IsOpen V:=ch.preimage db.continuous;have hz:q∈U:=⟨hpUc,H⟩;have hf:Ψ q=0:=by
     ext i;fin_cases i
     · simp[Ψ,p,hψc0]
     · simp[Ψ]
     · simp[Ψ,p,hψc0]
     · change q 2-q 3*A₀ p*(A₁ p)⁻¹=0;apply jp H
       rw[bH,kb,bF,cC H,b3]
       exact hj
    have e2:MapsTo Ψ U V:=fun r hr=>by
     have bn:(![ψc (aa.proj r) 0,ψc (aa.proj r) 1]:E2)=ψc (aa.proj r):=by ext i;fin_cases i<;>rfl
     change (![ψc (aa.proj r) 0,ψc (aa.proj r) 1]:E2)∈Vc'
     rw[bn]
     exact⟨hmapsc hr.1,by change ψcInv (ψc _)∈Uc';rwa[hlinvc _ hr.1]⟩
    have bK:MapsTo ΨInv V U:=fun w hw=>by
     have c0:aa.proj (ΨInv w)=ψcInv ![w 0,w 2]:=by ext i;fin_cases i<;>rfl
     change aa.proj (ΨInv w)∈Uc';rw[c0];exact hw.2
    have e1:D0 Ψ U:=by
     have hd:D0 (fun r=>ψc (aa.proj r)) U:=hψc_d.comp ap.differentiableOn (fun _ hr=>hr.1);refine cn.2 fun i=>?_
     fin_cases i
     · exact(Q0 (φ:=fun _:Fin 2=>C_) 0).differentiable.comp_differentiableOn hd
     · exact((aR 3).sub (aV _)).differentiableOn
     · exact(Q0 (φ:=fun _:Fin 2=>C_) 1).differentiable.comp_differentiableOn hd
     · exact(aR 2).differentiableOn.sub (((aR 3).mul (a0.comp ap)).differentiableOn.mul ((bp.comp ap).differentiableOn.inv fun _ hr=>hr.2))
    have cw:D0 ΨInv V:=by
     have d2:D0 (fun w:E4=>ψcInv ![w 0,w 2]) V:=hψcInv_d.comp db.differentiableOn (fun _ hw=>hw.1);have eq:D0 (fun w:E4=>w 1+q 3) V:=((aR 1).add (aV _)).differentiableOn;refine cn.2 fun i=>?_
     fin_cases i
     · exact(Q0 (φ:=fun _:Fin 2=>C_) 0).differentiable.comp_differentiableOn d2
     · exact(Q0 (φ:=fun _:Fin 2=>C_) 1).differentiable.comp_differentiableOn d2
     · exact(aR 3).differentiableOn.add ((eq.mul (a0.comp_differentiableOn d2)).mul ((bp.comp_differentiableOn d2).inv fun _ hw=>hw.2.2))
     · exact eq
    refine⟨by omega,af hq,U,V,Ψ,ΨInv,cV,da,hz,hf,e2,bK,fun r hr=>?_,fun w hw=>?_,e1,cw,fun r hr=>?_⟩
    · have bn:(![ψc (aa.proj r) 0,ψc (aa.proj r) 1]:E2)=ψc (aa.proj r):=by ext i;fin_cases i<;>rfl
      ext i;fin_cases i
      · exact Jy (· 0) ((Jy ψcInv bn).trans (hlinvc _ hr.1))
      · exact Jy (· 1) ((Jy ψcInv bn).trans (hlinvc _ hr.1))
      · have hA:ψcInv ![ψc (aa.proj r) 0,ψc (aa.proj r) 1]=aa.proj r:=(Jy ψcInv bn).trans (hlinvc _ hr.1);change (r 2-r 3*A₀ (aa.proj r)*(A₁ (aa.proj r))⁻¹)+(r 3-q 3+q 3)*A₀ (ψcInv ![ψc (aa.proj r) 0,ψc (aa.proj r) 1])*(A₁ (ψcInv ![ψc (aa.proj r) 0,ψc (aa.proj r) 1]))⁻¹=r 2
        rw[hA];ring
      · change r 3-q 3+q 3=r 3;ring
    · have c0:aa.proj (ΨInv w)=ψcInv ![w 0,w 2]:=by ext i;fin_cases i<;>rfl
      ext i;fin_cases i
      · change ψc (aa.proj (ΨInv w)) 0=w 0;rw[c0,hrinvc _ hw.1];rfl
      · change w 1+q 3-q 3=w 1;ring
      · change ψc (aa.proj (ΨInv w)) 1=w 2;rw[c0,hrinvc _ hw.1];rfl
      · change (w 3+(w 1+q 3)*A₀ _*(A₁ _)⁻¹)-(w 1+q 3)*A₀ (aa.proj (ΨInv w))*(A₁ (aa.proj (ΨInv w)))⁻¹=w 3
        rw[c0];ring
    · constructor
      · intro hrΛ i hi;rcases aK hrΛ with⟨e3,hC⟩;fin_cases i
        · exact absurd hi (by simp)
        · exact absurd hi (by simp)
        · exact(hiffc _ hr.1).1 e3 1 le_rfl
        · change r 2-r 3*A₀ (aa.proj r)*(A₁ (aa.proj r))⁻¹=0;apply jp hr.2
          rw[bH,kb,bF,cC hr.2,b3]
          exact hC
      · intro he;have e3:aa.proj r∈bx Q:=(hiffc _ hr.1).2 fun i hi=>by
         fin_cases i
         · exact absurd hi (by norm_num)
         · exact he ⟨2,by omega⟩ (by norm_num)
        have h3:r 2-r 3*A₀ (aa.proj r)*(A₁ (aa.proj r))⁻¹=0 :=
         by simpa[Ψ] using he ⟨3,by omega⟩ (by norm_num)
        refine af ⟨⟨e3,Or.inr hr.2⟩,?_⟩
        have hm:(r 2-r 3*A₀ (aa.proj r)*(A₁ (aa.proj r))⁻¹)*A₁ (aa.proj r)=0*A₁ (aa.proj r):=Jy (·*A₁ (aa.proj r)) h3
        rw[bH,kb,bF,cC hr.2,b3] at hm
        exact hm
 set B:=eval p (pderiv 0 Q);set G:=eval p (pderiv 1 Q);set I:=q 2*eval p (pderiv 0 (pderiv 1 Q))-q 3*eval p (pderiv 0 (pderiv 0 Q));set O:=q 2*eval p (pderiv 1 (pderiv 1 Q))-q 3*eval p (pderiv 1 (pderiv 0 Q));let E_eq:Submodule C_ E4 :=
  { carrier:={v|B*v 0+G*v 1=0∧I*v 0+O*v 1+G*v 2-B*v 3=0}
    add_mem':=fun {u w} hu hw=>⟨by simp;linear_combination hu.1+hw.1,
     by simp;linear_combination hu.2+hw.2⟩
    zero_mem':=by simp
    smul_mem':=fun c {u} hu=>⟨by simp;linear_combination c*hu.1,
     by simp;linear_combination c*hu.2⟩}
 rcases bN hs with⟨b,hM,hB⟩;have eR:holTangentSet ΛQ q⊆(E_eq:Set E4):=by
  rintro _ ⟨γ,hγ0,hγΛ,hγd,rfl⟩;have hn: ∀ᶠ t in nhds (0:C_),γ t∈WQ:=hγΛ.mono fun _ h=>aK h;let ab:MV (Fin 2) C_ →ₐ[C_] A4:=aeval (![X 0,X 1] :
   Fin 2→A4)
  have d1: ∀(R:A2) (r:E4),eval r (ab R)=eval (aa.proj r) R:=fun R r=>by
   induction R using MvPolynomial.induction_on with
  |C a=>simp[ab]
  |add r₁ r₂ h1 h2=>simp only[aC] at h1 h2 ⊢;rw[h1,h2]
  |mul_X r₁ i h1=>rw[ak,ak,h1,ak];fin_cases i<;>simp[ab,aa]
  have d3: ∀(R:A2) (i:Fin 2),eval q (pderiv (castAdd 2 i) (ab R))=eval p (pderiv i R):=fun R i=>by
   rw[←dE,←dE]
   have hl:D3 aa.proj
    (pi fun k:Fin 2=>Q0 (φ:=fun _:Fin (2+2)=>C_) (castAdd 2 k)) q:=de.2 fun k=>(Q0
    (φ:=fun _:Fin (2+2)=>C_) (castAdd 2 k)).hasFDerivAt (x:=q)
   have hH:D3 (fun r=>eval r (ab R)) _ q:=((bR R p).comp (x:=q) hl).congr_of_eventuallyEq
    (aN fun r=>show eval r (ab R)=((fun z=>eval z R)∘aa.proj) r from d1 R r)
   rw[hH.fderiv,(bR R p).fderiv]
   fin_cases i<;>simp[Fin.sum_univ_two,castAdd]
  have cP: ∀(R:A2) (i:Fin 2),pderiv (natAdd 2 i) (ab R)=0:=fun R i=>by
   induction R using MvPolynomial.induction_on with
  |C a=>simp[ab]
  |add r₁ r₂ h1 h2=>rw[aC,aC,h1,h2,b4]
  |mul_X r₁ k h1 =>
    rw[ak,c9,h1,bH,fh]
    have ku: ∀(a b:Fin (2+2)),a.1≠b.1→ pderiv a (X b:A4)=0:=fun a b h=>c1 (fun e=>h (Jy Fin.val e.symm));fin_cases k<;>fin_cases i
    · simp[ab,natAdd]
    · simp[ab,natAdd]
    · simp[ab,natAdd]
    · simp[ab,natAdd]
  have hy: ∀P:A4,(∀ᶠ t in nhds (0:C_),eval (γ t) P=0)→ ∑k:Fin (2+2),eval q (pderiv k P)*(fderiv C_ γ 0 1 k)=0:=fun P hU=>by
   have hG:D3 (fun r=>eval r P) _ (γ 0):=hγ0.symm▸bR P q;have hc:=(hG.comp 0 hγd.hasFDerivAt).congr_of_eventuallyEq (eW hU);have h0:=Jy (fun L:C_ →L[C_] C_=>L 1) (hc.unique (b2 (0:C_) 0))
   rw[hγ0] at h0;simpa[mul_comm] using h0
  have h1:=hy (ab Q) (hn.mono fun t ht=>by rw[d1];exact ht.1)
  have h2:=hy (X 2*ab (pderiv 1 Q)-X 3*ab (pderiv 0 Q))
   (hn.mono fun t ht=>by simp only[et,ak,bI,d1];exact ht.2)
  rw[Fin.sum_univ_add] at h1 h2
  simp only[al,d3,cP,bm,bH,b4] at h1
  refine⟨by simpa[castAdd] using h1,?_⟩
  simp only[al,et,c9,aC,ak,d3,cP,d1,MvPolynomial.pderiv_X,bI,bm,dr] at h2
  have ne_fin: ∀{x y:Fin (2+2)},x.1≠y.1→x≠y:=fun h e=>h (Jy Fin.val e)
  rw[aY (ne_fin (by norm_num:(2:Fin (2+2)).1≠(castAdd 2 (0:Fin 2)).1)),aY (ne_fin (by norm_num:(3:Fin (2+2)).1≠(castAdd 2 (0:Fin 2)).1)),aY (ne_fin (by norm_num:(2:Fin (2+2)).1≠(castAdd 2 (1:Fin 2)).1)),aY (ne_fin (by norm_num:(3:Fin (2+2)).1≠(castAdd 2 (1:Fin 2)).1)),bP (cA (by norm_num):(2:Fin (2+2))=natAdd 2 (0:Fin 2)),aY (ne_fin (by norm_num:(3:Fin (2+2)).1≠(natAdd 2 (0:Fin 2)).1)),aY (ne_fin (by norm_num:(2:Fin (2+2)).1≠(natAdd 2 (1:Fin 2)).1)),bP (cA (by norm_num):(3:Fin (2+2))=natAdd 2 (1:Fin 2))] at h2
  simp only[bm,iJ,bH,gJ] at h2
  change _ = 0
  convert h2 using 1;dsimp[B,G,I,O,p];ring
 have hk:(span C_ (Set.range b))=E_eq:=by
  refine Submodule.eq_of_le_of_finrank_eq (fd.2 (fun x hx=>eR (hB▸bt hx))) ?_
  rw[cu hM,Fintype.card_fin]
  have i0:finrank C_ E_eq≤2:=by
   let kv:E4:= ![G,-B,0,if l:B≠0 then B⁻¹*(I*G-O*B) else 0];let br:E4:= ![0,0,B,G];let ag:E4:=if l:B≠0 then ![G,-B,0,B⁻¹*(I*G-O*B)]
    else ![G,-B,-G⁻¹*(I*G-O*B),0]
   have hD:E_eq≤span C_ ({ag,br}:Set E4):=by
    intro v ⟨hv1,hv2⟩
    rw[Submodule.mem_span_pair]
    by_cases l:B≠0
    · refine⟨-B⁻¹*v 1,B⁻¹*v 2,?_⟩
      have hN:v 0= -B⁻¹*G*v 1:=by
       apply aI l
       calc B*v 0= -G*v 1:=by linear_combination hv1
         _ = B*(-B⁻¹*G*v 1):=by field_simp[l]
      ext k;fin_cases k
      · simp[ag,dif_pos l,br,hN];ring
      · simp[ag,dif_pos l,br];field_simp[l]
      · simp[ag,dif_pos l,br];field_simp[l]
      · simp only[ag,cs l,br,Fin.reduceFinMk,ce,bf,Matrix.cons_val,ay]
        change (-B⁻¹*v 1)*(B⁻¹*(I*G-O*B))+B⁻¹*v 2*G=v 3;apply aI l
        have:B*v 3=I*v 0+O*v 1+G*v 2:=by linear_combination -hv2
        rw[this,hN];field_simp[l];ring
    · have cQ:B=0:=au.1 l;have H:G≠0:=hp.2.resolve_left l;have ho:v 1=0:=(ca.1 (by simpa[cQ] using hv1)).resolve_left H
      refine⟨G⁻¹*v 0,G⁻¹*v 3,?_⟩
      ext k;fin_cases k
      · simp[ag,dif_neg l,br];field_simp[H]
      · simp[ag,dif_neg l,br,cQ,ho]
      · simp only[ag,bW l,br,cQ,Fin.reduceFinMk,ce,bf,Matrix.cons_val,ay,bh,b4]
        have hI:G*v 2= -(I*v 0):=by rw[cQ,ho] at hv2;linear_combination hv2
        exact aI H ((by field_simp[H];ring:G*(G⁻¹*v 0*(-G⁻¹*(I*G-0)))= -(I*v 0)).trans hI.symm)
      · simp[ag,dif_neg l,br];field_simp[H]
   exact(Submodule.finrank_mono hD).trans ((finrank_span_le_card _).trans (by simpa using Finset.card_insert_le ag {br}))
  have hV:2≤finrank C_ ↥E_eq:=by
   have hm:=Submodule.finrank_mono
    (fd.2 fun x hx=>eR (hB▸bt hx))
   have h2:finrank C_ ↥(span C_ (Set.range b))=2:=by rw[cu hM,Fintype.card_fin]
   exact h2.ge.trans hm
  exact Nat.le_antisymm hV i0
 have fv:holTangentSet ΛQ q=(E_eq:Set E4):=by rw[←hB,hk]
 refine⟨hs,?_,fv⟩
 intro u hu w hw
 rw[fv] at hu hw
 rcases hu with⟨hQ,hL⟩;rcases hw with⟨hP,hF⟩;simp only[canonicalSymplectic,al,natAdd,castAdd]
 change (u 2*w 0-w 2*u 0)+(u 3*w 1-w 3*u 1)=0;rcases hp.2 with l|H
 · apply aI (bE l l)
   linear_combination -(B*w 1)*hL+(B*u 1)*hF+(B*u 2-I*u 1)*hP-(B*w 2-I*w 1)*hQ
 · apply aI (bE H H)
   linear_combination (G*w 0)*hL-(G*u 0)*hF+(G*u 3+O*u 0)*hP-(G*w 3+O*w 0)*hQ
private lemma gG{K:Type*}[Field K]{f g:PL K}(hf:Irreducible f) (I: ¬(f∣g)):IsCoprime f g:=by
 classical
 let d:=EuclideanDomain.gcd f g;rcases EuclideanDomain.gcd_dvd_left f g with⟨w,hw⟩;have B:IsUnit d:=(hf.isUnit_or_isUnit hw).resolve_right fun H=>False.elim (I (by
  rcases H with⟨u,rfl⟩;have G:f∣d:=⟨↑(u⁻¹),by rw[hw,bF,Units.mul_inv,b3]⟩
  exact G.trans (EuclideanDomain.gcd_dvd_right f g)))
 rcases B with⟨u,hu⟩;refine⟨(↑(u⁻¹):PL K)*EuclideanDomain.gcdA f g,(↑(u⁻¹):PL K)*EuclideanDomain.gcdB f g,?_⟩
 have l:=EuclideanDomain.gcd_eq_gcd_ab f g;change d=_ at l
 calc (↑(u⁻¹):PL K)*EuclideanDomain.gcdA f g*f+(↑(u⁻¹):PL K)*EuclideanDomain.gcdB f g*g
     = (↑(u⁻¹):PL K)*(f*EuclideanDomain.gcdA f g+g*EuclideanDomain.gcdB f g):=by ring
   _ = (↑(u⁻¹):PL K)*(u:PL K):=by rw[←l,←hu]
   _ = 1:=Units.inv_mul u
open MvPolynomial (X eval map) in
private lemma gN{Q:A2}(hQ:Irreducible Q):conormalClosure aa (bx Q) 1⊆closure (bi Q):=by
 have hd:0<Q.totalDegree:=cq hQ;let d:=Q.totalDegree;let ΛQ:=conormalClosure aa (bx Q) 1;let d1:MV (Fin 2) C_ →ₐ[C_] A4:=aeval (![X 0,X 1] :
  Fin 2→A4)
 have ev: ∀(R:A2) (r:E4),eval r (d1 R)=eval (aa.proj r) R:=fun R r=>by
  induction R using MvPolynomial.induction_on with
 |C a=>simp[d1]
 |add r₁ r₂ h1 h2=>simp only[aC] at h1 h2 ⊢;rw[h1,h2]
 |mul_X r₁ i h1=>rw[ak,ak,h1,ak];fin_cases i<;>simp[d1,aa]
 have cw: ∀P:A4,(∀r∈bi Q,eval r P=0)→ ∀r∈ΛQ,eval r P=0:=fun P hP r hr=>by
  let Z:Set E4:={x|eval x P=0};have lw:IsClosed Z:=d5 (aF P) aq;have lF:smoothConormal aa (bx Q) 1⊆Z:=(gM hQ).2.trans (gu hP lw);have k1:(ae (2+2)).isZariskiClosed Z:=⟨{P},by ext x;simp[Z]⟩
  exact hr Z ⟨k1,lF⟩
 intro q hqΛ;let p:E2:=aa.proj q;let ξ:E2:=fun i=>q (natAdd 2 i);have k3:p∈bx Q:=by
  have:=cw (d1 Q) (fun r hr=>by rw[ev];exact hr.1.1) q hqΛ
  rwa[ev] at this
 have l9:q 2*eval p (pderiv 1 Q)-q 3*eval p (pderiv 0 Q)=0:=by
  have:=cw (X 2*d1 (pderiv 1 Q)-X 3*d1 (pderiv 0 Q))
   (fun r hr=>by simp only[et,ak,bI,ev];exact hr.2) q hqΛ
  simpa[map_sub,map_mul,ev,p] using this
 by_cases k0:p∈dT Q
 · exact gY ⟨k0,l9⟩
 have mb:eval p (pderiv 0 Q)=0:=by by_contra h;exact k0 ⟨k3,Or.inl h⟩
 have l3:eval p (pderiv 1 Q)=0:=by by_contra h;exact k0 ⟨k3,Or.inr h⟩
 by_cases kD:q 2=0∧q 3=0
 · rw[Metric.mem_closure_iff];intro ε hp;rcases Metric.mem_closure_iff.1 ((fb hQ).1 k3) ε hp with⟨z,hz,lu⟩;refine⟨cotPair z 0,⟨by simpa[aa,cotPair] using hz,
    by simp[cotPair,addCases]⟩,?_⟩
   rw[bj,gg hp]
   rw[bj,gg hp] at lu
   intro k;fin_cases k
   · exact lu 0
   · exact lu 1
   · dsimp only[jY];simp[cotPair,addCases,kD.1,hp]
   · dsimp only[jY];simp[cotPair,addCases,kD.2,hp]
 have l7:q 2≠0∨q 3≠0:=by
  by_contra h;rw[jI] at h
  exact kD ⟨au.1 h.1,au.1 h.2⟩
 let Bξ:A2:=MvPolynomial.C (q 2)*pderiv 1 Q-MvPolynomial.C (q 3)*pderiv 0 Q;have kJ: ¬(Q∣Bξ):=gF hQ l7 ⟨p,k3,mb,l3⟩;let F:Set E2:={z|eval z Q=0∧eval z Bξ=0};have lf:F.Finite:=bY hQ kJ;let l2:Set C_:={O|∃z∈F,z≠p∧z 0+O*z 1=p 0+O*p 1};have hN:l2.Finite:=by
  refine(lf.image fun z:E2=> -(z 0-p 0)/(z 1-p 1)).subset ?_
  rintro O ⟨z,hzF,hzp,heq⟩;have mh:z 1-p 1≠0:=fun h1=>hzp (by
   have lP:z 1=p 1:=cl.1 h1;have l_:z 0=p 0:=by rw[lP] at heq;exact add_right_cancel heq
   ext i;fin_cases i
   · exact l_
   · exact lP)
  refine⟨z,hzF,?_⟩
  dsimp only;rw[gr mh];linear_combination -heq
 rcases c5 hd hN with⟨O,cQ,kL,kX,cP,aK⟩;let S:=aG O;let Qs:=aE (S Q);let D1s:=aE (S (pderiv 1 Q));let D0s:=aE (S (pderiv 0 Q));have kA: ∀A:A2,(S A).totalDegree≤A.totalDegree:=fun A=>by
  classical
  conv_lhs=>rw[A.as_sum,eF]
  refine(ii _ _).trans (Finset.sup_le fun s hs=>?_)
  have kY:MvPolynomial.monomial s (coeff s A)=MvPolynomial.C (coeff s A)*(X 0^(s 0)*X 1^(s 1)):=by
   rw[d8];congr 1
   exact(Finsupp.prod_fintype s _ (fun _=>jG _)).trans (Fin.prod_univ_two _)
  rw[kY,ak,ak,c2,c2]
  refine(bz _ _).trans ?_
  have me:(S (MvPolynomial.C (coeff s A))).totalDegree=0:=by simp[S,aG]
  have l6:S (X 0)=X 0-MvPolynomial.C O*X 1:=by simp[S,aG]
  have mg:S (X 1)=X 1:=by simp[S,aG]
  rw[me,fh,l6,mg]
  have h1:(X 0-MvPolynomial.C O*X 1 :
   A2).totalDegree≤1:=by
   rw[df]
   refine(gs _ _).trans (j1 (by simp) ?_)
   rw[MvPolynomial.totalDegree_neg]
   exact(bz _ _).trans (by simp)
  have ms:((X 0-MvPolynomial.C O*X 1 :
   A2)^(s 0)).totalDegree≤s 0:=(eb _ _).trans ((Nat.mul_le_mul_left _ h1).trans (Nat.mul_one _).le)
  have mi:((X 1:A2)^(s 1)).totalDegree≤s 1:=(eb _ _).trans
   (by rw[jH (R:=C_) (1:Fin 2),b3])
  have h2:=(bz _ _).trans (eB ms mi);have h3:=b1 hs
  rw[dv _ _ (fun _=>rfl),al] at h3
  omega
 have e2:D1s.natDegree≤d:=(c4 _).trans
  ((kA _).trans (cK 1 hd).le)
 have e1:D0s.natDegree≤d:=(c4 _).trans
  ((kA _).trans (cK 0 hd).le)
 let RPoly:MV (Fin 2) P_:=(dh d d
  (fun k=>MvPolynomial.C (Qs.coeff k))
  (fun k=>X 0*MvPolynomial.C (D1s.coeff k)-X 1*MvPolynomial.C (D0s.coeff k))).det
 have br: ∀(u:C_) (η:E2),eval η (map (evalRingHom u) RPoly)=(dh d d
  (fun k=>(Qs.coeff k).eval u)
  (fun k=>η 0*(D1s.coeff k).eval u - η 1*(D0s.coeff k).eval u)).det:=by
  intro u η;let f:MV (Fin 2) P_ →+* C_:=(eval η).comp (map (evalRingHom u));have hm:=hO f d d
   (fun k=>MvPolynomial.C (Qs.coeff k))
   (fun k=>X 0*MvPolynomial.C (D1s.coeff k)-X 1*MvPolynomial.C (D0s.coeff k))
  refine hm.trans (Jy Matrix.det (Matrix.ext fun r c=>?_))
  congr 1<;>(ext k;simp[f,Function.comp])
 have hD:RPoly≠0:=by
  intro l8;let Bs:=aE (S Bξ);have hH: ∀k:ℕ,Bs.coeff k=Polynomial.C (q 2)*D1s.coeff k-Polynomial.C (q 3)*D0s.coeff k:=fun k=>by
   have hC: ∀a:C_,aE (S (MvPolynomial.C a))=Polynomial.C (Polynomial.C a):=fun a=>by simp[S,aG,aE,Polynomial.algebraMap_eq]
   simp[Bs,Bξ,D1s,D0s,map_sub,map_mul,hC]
  have k2:Bs.natDegree≤d:=by
   have:Bs=Polynomial.C (Polynomial.C (q 2))*D1s-Polynomial.C (Polynomial.C (q 3))*D0s:=by ext k;simp[hH k]
   rw[this,df]
   refine(es _ _).trans (j1 ((a9 _ _).trans e2) ?_)
   rw[Polynomial.natDegree_neg]
   exact(a9 _ _).trans e1
  let kP:P_:=(dh d d (fun k=>Qs.coeff k) (fun k=>Bs.coeff k)).det;have lk:kP=0:=by
   let hb:MV (Fin 2) P_ →+* P_:=MvPolynomial.eval₂Hom (RingHom.id _) ![Polynomial.C (q 2),Polynomial.C (q 3)]
   have:=Jy hb l8
   rw[bm] at this
   have kO:=hO hb d d
    (fun k=>MvPolynomial.C (Qs.coeff k))
    (fun k=>X 0*MvPolynomial.C (D1s.coeff k)-X 1*MvPolynomial.C (D0s.coeff k))
   dsimp only[RPoly] at this
   rw[kO] at this
   have lT:dh d d (hb∘fun k:Fin (d+1)=>MvPolynomial.C (Qs.coeff k))
    (hb∘fun k:Fin (d+1)=>X 0*MvPolynomial.C (D1s.coeff k)-X 1*MvPolynomial.C (D0s.coeff k))=dh d d (fun k=>Qs.coeff k) (fun k=>Bs.coeff k):=by
    congr 1<;>(ext k;simp[hb,hH])
   rwa[lT] at this
  let K:=FractionRing P_;let ι:=algebraMap P_ K;have lx:(dh d d (fun k=>(Qs.map ι).coeff k) (fun k=>(Bs.map ι).coeff k)).det=0:=by
   have kO:=hO ι d d (fun k=>Qs.coeff k) (fun k=>Bs.coeff k);have h0:ι kP=0:=by rw[lk,bm]
   rw[kO] at h0
   exact(Jy Matrix.det (by congr 1<;>(ext k;simp[Function.comp,Polynomial.coeff_map]))).trans h0
  have lG:(Qs.map ι).coeff d≠0:=by
   rw[ct,aK]
   intro h0;exact fL.2 kX ((IsFractionRing.injective P_ K) (h0.trans (bm ι).symm))
  have hU:=d6 hd
   (bu.trans cP)
   lG (bu.trans k2) lx
  have hl:Irreducible Qs:=(MulEquiv.irreducible_iff aE.toRingEquiv.toMulEquiv).2
   ((MulEquiv.irreducible_iff S.toRingEquiv.toMulEquiv).2 hQ)
  have db:Qs.IsPrimitive:=by
   rw[Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
   intro c ⟨u,hu⟩;rcases hl.isUnit_or_isUnit hu with hcu|huu
   · exact Polynomial.isUnit_C.1 hcu
   · have h0:Qs.natDegree=0:=Nat.eq_zero_of_le_zero (hu▸(a9 c u).trans (Polynomial.natDegree_eq_zero_of_isUnit huu).le);have:d≤Qs.natDegree:=eg
      (aK.symm▸fL.2 kX)
     omega
  have hW:Irreducible (Qs.map ι):=(Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map db).1 hl;have hB: ¬(Qs.map ι∣Bs.map ι):=fun lm=>by
   rcases (db.dvd_iff_fraction_map_dvd_fraction_map K).2 lm with⟨w,hw⟩;exact kJ ⟨S.symm (aE.symm w),S.injective (aE.injective (by simp[map_mul,Qs,Bs,hw]))⟩
  exact hU (gG hW hB)
 classical
 let l:C_:=p 0+O*p 1;have kx: ∃(k:ℕ) (GPoly:MV (Fin 2) P_),RPoly=MvPolynomial.C ((Polynomial.X-Polynomial.C l)^k)*GPoly∧map (evalRingHom l) GPoly≠0:=by
  have lQ:RPoly.support.Nonempty:=MvPolynomial.support_nonempty.2 hD;obtain ⟨ha,ly,lM⟩:=Finset.exists_min_image RPoly.support (fun s=>Polynomial.rootMultiplicity l (coeff s RPoly)) lQ;let k:=Polynomial.rootMultiplicity l (coeff ha RPoly);have d2: ∀s:Fin 2 →₀ ℕ,(Polynomial.X-Polynomial.C l)^k∣coeff s RPoly:=fun s=>by
   by_cases hs:s∈RPoly.support
   · exact(pow_dvd_pow _ (lM s hs)).trans (Polynomial.pow_rootMultiplicity_dvd (coeff s RPoly) l)
   · rw[MvPolynomial.notMem_support_iff.1 hs];exact dvd_zero _
  let a0:(Fin 2 →₀ ℕ)→P_:=fun s=>if hs:s∈RPoly.support then Classical.choose (d2 s) else 0;have hh: ∀s:Fin 2 →₀ ℕ,coeff s RPoly=(Polynomial.X-Polynomial.C l)^k*a0 s:=fun s=>by
   by_cases hs:s∈RPoly.support
   · simp only[a0,cs hs];exact fx (d2 s)
   · simp only[a0,bW hs,bh];exact MvPolynomial.notMem_support_iff.1 hs
  let GPoly:MV (Fin 2) P_:= ∑s∈RPoly.support,MvPolynomial.monomial s (a0 s);have d3: ∀s,coeff s GPoly=a0 s:=fun s=>by
   simp only[GPoly,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
   by_cases hs:s∈RPoly.support
   · rw[e0 s (fun t _ l5=>aY l5) (fun h=>absurd hs h),bP rfl]
   · rw[eM fun t ht=>aY (fun(e:t=s)=>hs (e▸ht))]
     dsimp only[a0];rw[bW hs]
  refine⟨k,GPoly,?_,?_⟩
  · ext s;rw[MvPolynomial.coeff_C_mul,d3,hh]
  · intro mr;have lH:=Jy (coeff ha) mr
    rw[MvPolynomial.coeff_map,d3,gk,ft] at lH
    rcases Polynomial.dvd_iff_isRoot.2 lH with⟨w,hw⟩;have lA:(Polynomial.X-Polynomial.C l)^(k+1)∣coeff ha RPoly:=⟨w,by rw[hh ha,hw,gj,bF]⟩
    have kv:coeff ha RPoly≠0:=a_.1 ly;exact(Polynomial.pow_rootMultiplicity_not_dvd kv l) lA
 rcases kx with⟨k9,GPoly,lL,i0⟩;let G₀:A2:=map (evalRingHom l) GPoly;have ku:eval ξ G₀=0:=by
  let ap:MV (Fin 2) P_ →+* A4:=MvPolynomial.eval₂Hom
   (eval₂RingHom MvPolynomial.C (X 0+MvPolynomial.C O*X 1))
   ![X 2,X 3]
  have c0: ∀(H:MV (Fin 2) P_) (r:E4),eval r (ap H)=eval (fun i=>r (natAdd 2 i))
   (map (evalRingHom (r 0+O*r 1)) H):=fun H r=>by
   induction H using MvPolynomial.induction_on with
  |C f =>
    simp only[ap,MvPolynomial.eval₂Hom_C,MvPolynomial.map_C,du,Polynomial.coe_eval₂RingHom,ft]
    induction f using Polynomial.induction_on' with
   |add f₁ f₂ h1 h2 =>
     change eval r (Polynomial.eval₂ _ _ (f₁+f₂))=(f₁+f₂).eval _;simp only[jU,aC,gb,h1,h2]
   |monomial n a =>
     rw[←a3,jV,bv,Polynomial.eval₂_X_pow,ak,c2,du,aC,ak,du,bI,bI,cJ,fc,Polynomial.eval_pow,jK]
  |add h₁ h₂ ih₁ ih₂=>simp only[aC,ih₁,ih₂]
  |mul_X h₁ i ih₁ =>
    rw[ak,ak,ak,ak,ih₁]
    fin_cases i<;>simp[ap,natAdd]
  have lr: ∀r∈bi Q,eval r (ap GPoly)=0:=by
   have hG: ∀r∈bi Q,r 0+O*r 1≠l→eval r (ap GPoly)=0:=fun r hr hq=>by
    let ur:=r 0+O*r 1;let vr:=r 1;have kF:eval (fun i=>r (natAdd 2 i))
     (map (evalRingHom ur) RPoly)=0:=by
     rw[br]
     refine gx hd _ _ (v:=vr) ?_ ?_
     · have h1:(Qs.map (evalRingHom ur)).eval vr=0:=by
        rw[bQ,cx]
        have:(![ur-O*vr,vr]:E2)=aa.proj r:=by ext i;fin_cases i<;>simp[ur,vr,aa]
        rw[this];exact hr.1.1
       rw[Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bu.trans cP)),←Fin.sum_univ_eq_sum_range] at h1
       simpa[Polynomial.coeff_map] using h1
     · let Br:P_:=Polynomial.C (r 2)*D1s.map (evalRingHom ur)-Polynomial.C (r 3)*D0s.map (evalRingHom ur);have hI:Br.eval vr=0:=by
        simp only[Br,Polynomial.eval_sub,cJ,fc]
        rw[bQ,bQ,cx,cx]
        have l4:(![ur-O*vr,vr]:E2)=aa.proj r:=by ext i;fin_cases i<;>simp[ur,vr,aa]
        rw[l4];exact hr.2
       have k7:Br.natDegree≤d:=by
        dsimp only[Br];rw[df]
        refine(es _ _).trans (j1 ((a9 _ _).trans (bu.trans e2)) ?_)
        rw[Polynomial.natDegree_neg]
        exact(a9 _ _).trans (bu.trans e1)
       rw[Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le k7),←Fin.sum_univ_eq_sum_range] at hI
       simpa[Br,Polynomial.coeff_map,natAdd] using hI
    rw[lL,ak,MvPolynomial.map_C,ak,du,ft,Polynomial.eval_pow,Polynomial.eval_sub,jK,fc] at kF
    rw[c0]
    exact(ca.1 kF).resolve_left (dm k9 (sub_ne_zero.2 hq))
   intro r hr;by_cases hq:r 0+O*r 1≠l
   · exact hG r hr hq
   have kS:{z∈bx Q|z 0+O*z 1=l}.Finite:=by
    let e3:P_:=Qs.map (evalRingHom l);have hy:e3≠0:=fun h0=>kX (by
     have:=Jy (fun f:P_=>f.coeff d) h0
     rw[d7] at this
     rw[ct,aK] at this;simpa using this)
    refine(e3.roots.toFinset.finite_toSet.image fun v:C_=>(![l-O*v,v]:E2)).subset ?_
    rintro z ⟨hzQ,hzu⟩;refine⟨z 1,cG.2 ((Polynomial.mem_roots hy).2 ?_),by
     ext i;fin_cases i<;>simp[←hzu]⟩
    change e3.eval (z 1)=0;dsimp only[e3];rw[bQ,cx]
    have:(![l-O*z 1,z 1]:E2)=z:=by ext i;fin_cases i<;>simp[←hzu]
    rwa[this]
   rcases (cr hr.1).1 with⟨_,_,Uc,Vc,ψc,ψcInv,hUc,hVc,hpUc,hψc0,hmapsc,hinv_mapsc,hlinvc,hrinvc,_,hψcInv_d,hiffc⟩;have li:(0:E2)∈Vc:=hψc0▸hmapsc hpUc;rcases cS.1 hVc 0 li with⟨ρ,lI,ho⟩;let G:E2:=Pi.single 0 1;let γ:C_→E2:=fun t=>ψcInv (t•G);let tn:ℕ→C_:=fun n=>((ρ/2:R_):C_)*((n+1:ℕ):C_)⁻¹;have eR: ∀n,‖tn n‖<ρ:=fun n=>by
    dsimp only[tn]
    rw[ff,gw,aX,dt,bG (dn lI),el]
    have:((n+1:ℕ):R_)⁻¹≤1:=inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
    nlinarith
   have ln:Tendsto tn atTop (nhds 0):=by
    have h1:Tendsto (fun n:ℕ=>((n+1:ℕ):R_)⁻¹) atTop (nhds 0):=tendsto_inv_atTop_nhds_zero_nat.comp (bU 1);simpa[tn] using tendsto_const_nhds.mul ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).congr fun n=>by simp)
   have ag:Tendsto (fun n=>γ (tn n)) atTop (nhds (aa.proj r)):=by
    have l0:ContinuousAt (fun t:C_=>t•G) 0:=(continuous_id.smul aq).continuousAt;have mj:ContinuousAt ψcInv ((0:C_)•G):=by rw[jw];exact hψcInv_d.continuousOn.continuousAt (hVc.mem_nhds li)
    have hc:ContinuousAt γ 0:=ContinuousAt.comp mj l0;have lO:γ 0=aa.proj r:=by change ψcInv ((0:C_)•G)=_;rw[jw,←hψc0];exact hlinvc _ hpUc
    rw[←lO];exact hc.tendsto.comp ln
   have kQ: ∀n,γ (tn n)∈bx Q:=fun n=>by
    have lN:tn n•G∈Vc:=ho (by
     rw[aH,ac,cM,show ‖G‖=1 by refine dM ((b6 en).2 fun i=>by fin_cases i<;>simp[G]) (by simpa[G] using ba G 0),b3]
     exact eR n)
    refine(hiffc _ (hinv_mapsc lN)).2 fun i hi=>?_
    rw[hrinvc _ lN];fin_cases i
    · exact absurd hi (by norm_num)
    · simp[G]
   have kw:Injective (fun n=>γ (tn n)):=fun a b md=>by
    have mm:tn a•G∈Vc:=ho (by
     rw[aH,ac,cM,show ‖G‖=1 by refine dM ((b6 en).2 fun i=>by fin_cases i<;>simp[G]) (by simpa[G] using ba G 0),b3]
     exact eR a)
    have mn:tn b•G∈Vc:=ho (by
     rw[aH,ac,cM,show ‖G‖=1 by refine dM ((b6 en).2 fun i=>by fin_cases i<;>simp[G]) (by simpa[G] using ba G 0),b3]
     exact eR b)
    have h:=Jy (fun z=>ψc z 0) md;dsimp only[γ] at h;rw[hrinvc _ mm,hrinvc _ mn] at h
    have lz:tn a=tn b:=by simpa[G] using h
    have lW:((ρ/2:R_):C_)≠0:=by exact_mod_cast (dn lI).ne'
    exact Nat.succ.inj (Nat.cast_injective (inv_injective (aI lW lz)))
   let rn:ℕ→E4:=fun n=>let z:=γ (tn n)
    let ky:=eval z (pderiv 0 Q);let kW:=eval z (pderiv 1 Q)
    if eval (aa.proj r) (pderiv 0 Q)≠0 then cotPair z ![r 2,r 2*kW/ky]
    else cotPair z ![r 3*ky/kW,r 3]
   have lv:Tendsto rn atTop (nhds r):=by
    have kB:=((aF (pderiv 0 Q)).continuousAt).tendsto.comp
     ag
    have kR:=((aF (pderiv 1 Q)).continuousAt).tendsto.comp
     ag
    rw[aT];intro k;by_cases I:eval (aa.proj r) (pderiv 0 Q)≠0
    · have ll:r 2*eval (aa.proj r) (pderiv 1 Q)/eval (aa.proj r) (pderiv 0 Q)=r 3:=by rw[gr I];linear_combination hr.2
      fin_cases k
      · exact(aT.1 ag 0).congr fun n=>by dsimp only[rn];rw[bP I];rfl
      · exact(aT.1 ag 1).congr fun n=>by dsimp only[rn];rw[bP I];rfl
      · simp only[rn,bP I];exact a6
      · simp only[rn,bP I]
        change Tendsto (fun n=>r 2*_/_) atTop (nhds (r 3))
        rw[←ll];exact(tendsto_const_nhds.mul kR).div kB I
    · have k6:eval (aa.proj r) (pderiv 1 Q)≠0:=hr.1.2.resolve_left I;have lB:r 3*eval (aa.proj r) (pderiv 0 Q)/eval (aa.proj r) (pderiv 1 Q)=r 2:=by rw[gr k6];linear_combination -hr.2
      fin_cases k
      · exact(aT.1 ag 0).congr fun n=>by dsimp only[rn];rw[aY I];rfl
      · exact(aT.1 ag 1).congr fun n=>by dsimp only[rn];rw[aY I];rfl
      · simp only[rn,aY I]
        change Tendsto (fun n=>r 3*_/_) atTop (nhds (r 2))
        rw[←lB];exact(tendsto_const_nhds.mul kB).div kR k6
      · simp only[rn,aY I];exact a6
   have lY: ∀ᶠ n in atTop,eval (rn n) (ap GPoly)=0:=by
    have la: ∀ᶠ n in atTop,γ (tn n) 0+O*γ (tn n) 1≠l:=by
     have hf:=kS.preimage kw.injOn;refine dF.2 ⟨hf.toFinset.sup id+1,fun n hn hu=>?_⟩
     exact absurd (Finset.le_sup (f:=id) (hf.mem_toFinset.2 ⟨kQ n,hu⟩)) (by dsimp;omega)
    have k5: ∀ᶠ n in atTop,(eval (aa.proj r) (pderiv 0 Q)≠0→eval (γ (tn n)) (pderiv 0 Q)≠0)∧(¬eval (aa.proj r) (pderiv 0 Q)≠0→eval (γ (tn n)) (pderiv 1 Q)≠0):=by
     by_cases I:eval (aa.proj r) (pderiv 0 Q)≠0
     · filter_upwards[(((aF _).continuousAt).tendsto.comp ag).eventually_ne I] with n hn
       exact⟨fun _=>hn,fun h=>absurd I h⟩
     · have k6:=hr.1.2.resolve_left I;filter_upwards[(((aF _).continuousAt).tendsto.comp ag).eventually_ne k6] with n hn
       exact⟨fun h=>absurd h I,fun _=>hn⟩
    filter_upwards[la,k5] with n lc hF
    apply hG
    · by_cases I:eval (aa.proj r) (pderiv 0 Q)≠0
      · have da:aa.proj (rn n)=γ (tn n):=by ext i;change rn n (castAdd 2 i)=γ (tn n) i;dsimp only[rn];rw[bP I];fin_cases i<;>rfl
        refine⟨⟨da.symm▸kQ n,Or.inl (da.symm▸hF.1 I)⟩,?_⟩
        rw[da];simp only[rn,bP I]
        change r 2*_-(r 2*_/_)*_ = 0;field_simp[hF.1 I];ring
      · have da:aa.proj (rn n)=γ (tn n):=by ext i;change rn n (castAdd 2 i)=γ (tn n) i;dsimp only[rn];rw[aY I];fin_cases i<;>rfl
        refine⟨⟨da.symm▸kQ n,Or.inr (da.symm▸hF.2 I)⟩,?_⟩
        rw[da];simp only[rn,aY I]
        change (r 3*_/_)*_-r 3*_ = 0;field_simp[hF.2 I];ring
    · by_cases I:eval (aa.proj r) (pderiv 0 Q)≠0
      · dsimp only[rn];rw[bP I];exact lc
      · dsimp only[rn];rw[aY I];exact lc
   exact cm (((aF (ap GPoly)).continuousAt).tendsto.comp lv) (a6.congr' (eW lY))
  have lX:=cw (ap GPoly) lr q hqΛ
  rw[c0] at lX
  simpa[G₀,ξ,l,p,aa] using lX
 have k_: ∃ζ:E2,eval ζ G₀≠0:=by
  by_contra kK;exact i0 (dG G₀ fun ζ=>au.1 fun h=>kK ⟨ζ,h⟩)
 rcases k_ with⟨ζ,lZ⟩;let linePoly:MV (Fin 2) C_ →ₐ[C_] P_:=aeval fun i=>Polynomial.C (ξ i)+Polynomial.C (ζ i - ξ i)*Polynomial.X;have ch: ∀(H:A2) (t:C_),(linePoly H).eval t=eval (fun i=>ξ i+t*(ζ i - ξ i)) H:=fun H t=>by
  induction H using MvPolynomial.induction_on with
 |C a=>simp[linePoly]
 |add h₁ h₂ ih₁ ih₂=>simp only[aC,gb,ih₁,ih₂]
 |mul_X h₁ i ih₁ =>
   rw[ak,cJ,ih₁,ak];fin_cases i<;>simp[linePoly,mul_comm]
 let un:ℕ→C_:=fun n=>l+((n+1:ℕ):C_)⁻¹;have kN:Tendsto un atTop (nhds l):=by
  have h1:Tendsto (fun n:ℕ=>((n+1:ℕ):R_)⁻¹) atTop (nhds 0):=tendsto_inv_atTop_nhds_zero_nat.comp (bU 1);simpa[un] using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).congr fun n=>by simp)
 let gn:ℕ→P_:=fun n=>linePoly (map (evalRingHom (un n)) GPoly);let he:P_:=linePoly G₀;have kt:he≠0:=fun h0=>lZ (by
  have:=Jy (Polynomial.eval 1) h0
  simp only[he,ch,gJ,gh,je] at this
  exact this)
 have kC:he.eval 0=0:=by simp[he,ch,ku]
 let DG:ℕ:=GPoly.totalDegree;have cV: ∀u:C_,(linePoly (map (evalRingHom u) GPoly)).natDegree≤DG:=fun u=>by
  conv_lhs=>rw[GPoly.as_sum,eF,eF]
  refine(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs=>?_)
  have kY:MvPolynomial.monomial s (coeff s GPoly)=MvPolynomial.C (coeff s GPoly)*(X 0^(s 0)*X 1^(s 1)):=by
   rw[d8];congr 1
   exact(Finsupp.prod_fintype s _ (fun _=>jG _)).trans (Fin.prod_univ_two _)
  change (linePoly (map _ (MvPolynomial.monomial s _))).natDegree≤DG
  rw[kY];simp only[ak,c2,MvPolynomial.map_C,MvPolynomial.map_X]
  have lh: ∀i:Fin 2,(linePoly (X i)).natDegree≤1:=fun i=>by
   simp only[linePoly,ax]
   exact(es _ _).trans (j1 (by simp)
    ((a9 _ _).trans Polynomial.natDegree_X_le))
  have hc:linePoly (MvPolynomial.C ((evalRingHom u) (coeff s GPoly)))=Polynomial.C ((coeff s GPoly).eval u):=by simp[linePoly,Polynomial.algebraMap_eq]
  rw[hc]
  refine(a9 _ _).trans (jq.trans ?_)
  have h0:=(Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (s 0) (lh 0));have h1:=(Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (s 1) (lh 1));have mu:s 0+s 1≤GPoly.totalDegree:=by
   have h:=b1 hs;rwa[dv _ _ (fun _=>rfl),al] at h
  change _≤GPoly.totalDegree;omega
 have hv: ∀k:Fin (DG+1),Tendsto (fun n=>(gn n).coeff k) atTop (nhds (he.coeff k)):=fun k=>by
  have lE: ∀H:MV (Fin 2) P_,Continuous fun u:C_=>(linePoly (map (evalRingHom u) H)).coeff k:=fun H=>by
   have kH: ∀H:MV (Fin 2) P_,∀m:ℕ,Continuous fun u:C_=>(linePoly (map (evalRingHom u) H)).coeff m:=fun H=>by
    induction H using MvPolynomial.induction_on with
   |C f =>
     intro m;have:(fun u:C_=>(linePoly (map (evalRingHom u)
      (MvPolynomial.C f))).coeff m)=fun u=>if m=0 then f.eval u else 0:=by
      ext u;simp[linePoly,Polynomial.algebraMap_eq,Polynomial.coeff_C]
     rw[this]
     by_cases hm:m=0
     · simp only[bP hm];exact f.continuous
     · simp only[aY hm];exact aq
   |add h₁ h₂ ih₁ ih₂ =>
     intro m;simp only[aC,cT]
     exact(ih₁ m).add (ih₂ m)
   |mul_X h₁ i ih₁ =>
     intro m;simp only[ak,MvPolynomial.map_X,Polynomial.coeff_mul]
     exact fP _ fun ab _=>(ih₁ ab.1).mul aq
   exact kH H k
  exact((lE GPoly).continuousAt).tendsto.comp kN
 have h4: ∀m:ℕ,∃(n:ℕ) (t:C_),m≤n∧un n∉(fun z:E2=>z 0+O*z 1) '' (bx Q\dT Q)∧ ‖t‖<((m+1:ℕ):R_)⁻¹∧(gn n).eval t=0:=fun m=>by
  have lR:=ip (fun n=>cV (un n)) (cV l) hv
   kt kC (inv_pos.2 (by exact_mod_cast Nat.succ_pos m:(0:R_)<(m+1:ℕ)))
  have k8:Injective un:=fun a b h=>Nat.succ.inj (Nat.cast_injective (inv_injective (ig h)));have hf:=((eu hQ).image
   (fun z:E2=>z 0+O*z 1)).preimage k8.injOn
  have lS: ∀ᶠ n in atTop,m≤n∧un n∉(fun z:E2=>z 0+O*z 1) '' (bx Q\dT Q):=dF.2 ⟨max m (hf.toFinset.sup id+1),fun n hn=>⟨(dO _ _).trans hn,fun lU=>absurd (Finset.le_sup (f:=id) (hf.mem_toFinset.2 lU))
   (by have:=(dV m _).trans hn;dsimp at this ⊢;omega)⟩⟩
  rcases (lR.and lS).exists with⟨n,⟨t,ht,mc⟩,hmn,lc⟩;exact⟨n,t,hmn,lc,by simpa using ht,mc⟩
 choose nm tm lg lb ld hV using h4;have kU:Tendsto nm atTop atTop:=Filter.tendsto_atTop.2 fun b=>dF.2 ⟨b,fun m hm=>hm.trans (lg m)⟩;have kV:Tendsto (fun m=>un (nm m)) atTop (nhds l):=kN.comp kU;have lo:Tendsto tm atTop (nhds 0):=Metric.tendsto_atTop.2 fun ε hp=>by
  obtain ⟨M,hM⟩:=h7 ε⁻¹;refine⟨M,fun m hm=>?_⟩
  rw[ac]
  refine(ld m).trans ?_
  rw[inv_lt_comm₀ (by positivity) hp]
  exact hM.trans (by exact_mod_cast Nat.lt_succ_of_le hm)
 let bp:ℕ→E2:=fun m i=>ξ i+tm m*(ζ i - ξ i);have eq:Tendsto bp atTop (nhds ξ):=by
  rw[aT];intro i;simpa[bp] using tendsto_const_nhds.add (lo.mul a6)
 have lj: ∀m:ℕ,∃v:C_,(Qs.map (evalRingHom (un (nm m)))).eval v=0∧bp m 0*(D1s.map (evalRingHom (un (nm m)))).eval v-bp m 1*(D0s.map (evalRingHom (un (nm m)))).eval v=0:=fun m=>by
  let u:=un (nm m);let A:P_:=Qs.map (evalRingHom u);let B:P_:=Polynomial.C (bp m 0)*D1s.map (evalRingHom u)-Polynomial.C (bp m 1)*D0s.map (evalRingHom u);have lq:B.natDegree≤d:=by
   dsimp only[B];rw[df]
   refine(es _ _).trans (j1 ((a9 _ _).trans (bu.trans e2)) ?_)
   rw[Polynomial.natDegree_neg]
   exact(a9 _ _).trans (bu.trans e1)
  have l1:A.coeff d≠0:=by dsimp only[A];rw[ct,aK];simpa using kX
  have lV:(dh d d (fun k=>A.coeff k) (fun k=>B.coeff k)).det=0:=by
   have h1:eval (bp m) (map (evalRingHom u) GPoly)=0:=by have:=hV m;dsimp only[gn] at this;rwa[ch] at this
   have h2:eval (bp m) (map (evalRingHom u) RPoly)=0:=by rw[lL,ak,ak,h1,bh]
   rw[br] at h2
   simpa[A,B,Polynomial.coeff_map] using h2
  rcases f6 hd (bu.trans cP) l1 lq lV with⟨v,mq,mf⟩;exact⟨v,mq,by simpa[B] using mf⟩
 choose vm kG lC using lj;let Mcoeff:R_:= ∑k∈range d,(‖(Qs.coeff k).eval l‖+1);have lD:0≤Mcoeff:=fN fun _ _=>by positivity
 have k4: ∀ᶠ m in atTop,∀k<d,‖(Qs.map (evalRingHom (un (nm m)))).coeff k‖≤Mcoeff:=by
  have kK: ∀k∈range d,∀ᶠ m in atTop,‖(Qs.coeff k).eval (un (nm m))‖≤ ‖(Qs.coeff k).eval l‖+1:=fun k _=>by
   have ht:=(((Qs.coeff k).continuous.continuousAt).tendsto.comp kV);filter_upwards[g8.1 ht 1 one_pos] with m hm
   rw[bj] at hm
   have:=fR ((Qs.coeff k).eval (un (nm m))-(Qs.coeff k).eval l)
    ((Qs.coeff k).eval l)
   dsimp only[Function.comp] at hm;rw[b_] at this;linarith
  have kE: ∀ᶠ m in atTop,∀k∈range d,‖(Qs.coeff k).eval (un (nm m))‖≤ ‖(Qs.coeff k).eval l‖+1:=(Filter.eventually_all_finset (range d)).2 kK;filter_upwards[kE] with m hm k hk
  simp only[ct,ft]
  exact(hm k (jO.2 hk)).trans (e4 (f:=fun j=> ‖(Qs.coeff j).eval l‖+1) (fun _ _=>by positivity) (jO.2 hk))
 rcases dF.1 k4 with⟨M₀,lp⟩;let Rv:R_:=1+(d:R_)*Mcoeff/ ‖cQ‖;have kz: ∀m:ℕ,vm (m+M₀)∈closedBall (0:C_) Rv:=fun m=>by
  rw[bZ,ac]
  exact jj hd (bu.trans cP) (dy.2 kX) lD (by rw[ct,aK];simp)
   (lp (m+M₀) (Nat.le_add_left M₀ m))
   (kG (m+M₀))
 obtain ⟨hL,_,φ,hR,kT⟩:=(dL (0:C_) Rv).tendsto_subseq kz;let bK:ℕ→ℕ:=fun m=>φ m+M₀;have bn:Tendsto bK atTop atTop:=(bU M₀).comp hR.tendsto_atTop;let zm:ℕ→E2:=fun m=> ![un (nm (bK m))-O*vm (bK m),vm (bK m)];let af:E2:= ![l-O*hL,hL];have fv:Tendsto zm atTop (nhds af):=by
  rw[aT];intro i;fin_cases i
  · exact(kV.comp bn).sub (tendsto_const_nhds.mul kT)
  · exact kT
 have kM: ∀m,eval (zm m) Q=0:=fun m=>by dsimp only[zm];rw[←cx,←bQ];exact kG (bK m)
 have kI: ∀m,bp (bK m) 0*eval (zm m) (pderiv 1 Q)-bp (bK m) 1*eval (zm m) (pderiv 0 Q)=0:=fun m=>by dsimp only[zm];rw[←cx,←cx,←bQ,←bQ];exact lC (bK m)
 have hx:eval af Q=0:=cm (((aF Q).continuousAt).tendsto.comp fv)
  (a6.congr' (aN fun m=>(kM m).symm))
 have hA:eval af Bξ=0:=by
  have lJ:Tendsto (fun m=>bp (bK m) 0*eval (zm m) (pderiv 1 Q)-bp (bK m) 1*eval (zm m) (pderiv 0 Q))
   atTop (nhds (eval af Bξ)):=by
   simp only[Bξ,et,ak,du]
   have mo:=(aT.1 (eq.comp bn) 0);have ma:=(aT.1 (eq.comp bn) 1);exact(mo.mul (((aF _).continuousAt).tendsto.comp fv)).sub (ma.mul (((aF _).continuousAt).tendsto.comp fv))
  exact cm lJ (a6.congr' (aN fun m=>(kI m).symm))
 have hj:af=p:=by
  by_contra mt;exact kL ⟨af,⟨hx,hA⟩,mt,by simp[af,l]⟩
 have kZ: ∀m,cotPair (zm m) (bp (bK m))∈bi Q:=fun m=>by
  have da:aa.proj (cotPair (zm m) (bp (bK m)))=zm m:=funext fun i=>bS _ _ i;have ml:zm m∈dT Q:=by
   by_contra lK;exact lb (bK m) ⟨zm m,⟨kM m,lK⟩,by simp[zm]⟩
  exact⟨da.symm▸ml,by rw[da];exact kI m⟩
 have ls:Tendsto (fun m=>cotPair (zm m) (bp (bK m))) atTop (nhds q):=by
  rw[←iW q,aT];intro k;refine addCases (fun i=>?_) (fun i=>?_) k
  · simpa[cotPair,hj,p,aa] using aT.1 fv i
  · simpa[cotPair,cN,ξ] using aT.1 (eq.comp bn) i
 exact mem_closure_of_tendsto ls (aN kZ)
open MvPolynomial (X eval) in
private lemma fU{Q:A2}(hQ:Irreducible Q) :
 let ΛQ:=conormalClosure aa (bx Q) 1
 Vd aa ΛQ∧(∀q∈bi Q,q∈regLocus (ae (2+2)) ΛQ 2)∧IsOpen {q:E4|eval (aa.proj q) (pderiv 0 Q)≠0∨eval (aa.proj q) (pderiv 1 Q)≠0}∧(∀q∈ΛQ,(eval (aa.proj q) (pderiv 0 Q)≠0∨eval (aa.proj q) (pderiv 1 Q)≠0)→q∈bi Q)∧(¬(Q∣b9)→ΛQ≠ah):=by
 intro ΛQ;have G:ΛQ⊆closure (bi Q):=gN hQ;have B: ∀q∈bi Q,q∈regLocus (ae (2+2)) ΛQ 2:=fun q hq=>aQ.2 (cR hq).1;have hm:(dT Q).Nonempty:=((f8 hQ).sdiff (eu hQ)).nonempty.mono fun _ h=>au.1 fun kU=>h.2 ⟨h.1,kU⟩;rcases hm with⟨p₀,kt⟩;have af:cotPair p₀ 0∈bi Q:=⟨by simpa[aa,cotPair] using kt,by simp[cotPair,addCases]⟩
 have bn:(ae (2+2)).isZariskiClosed ΛQ:=(ae (2+2)).zariskiClosed_sInter _ fun _ h=>h.1;have eR:IsOpen {q:E4 |
  eval (aa.proj q) (pderiv 0 Q)≠0∨eval (aa.proj q) (pderiv 1 Q)≠0}:=(isOpen_ne.preimage ((aF _).comp aa.continuous_proj)).union
  (isOpen_ne.preimage ((aF _).comp aa.continuous_proj))
 have hl: ∀q∈ΛQ,(eval (aa.proj q) (pderiv 0 Q)≠0∨eval (aa.proj q) (pderiv 1 Q)≠0)→q∈bi Q:=fun q hq kW=>by
  have hI:IsClosed {r:E4 |
   eval (aa.proj r) Q=0∧r 2*eval (aa.proj r) (pderiv 1 Q)-r 3*eval (aa.proj r) (pderiv 0 Q)=0}:=(d5 ((aF Q).comp aa.continuous_proj)
   aq).inter
   (d5 (((ai 2).mul ((aF _).comp aa.continuous_proj)).sub ((ai 3).mul ((aF _).comp aa.continuous_proj))) aq)
  have d3:=gu (fun r (hr:r∈bi Q)=>And.intro hr.1.1 hr.2) hI
   (G hq)
  exact⟨⟨d3.1,kW⟩,d3.2⟩
 have hLag:Vd aa ΛQ:=by
  refine ea ⟨⟨cotPair p₀ 0,(B _ af).1⟩,bn,?_,by omega,⟨cotPair p₀ 0,B _ af⟩,G.trans (closure_mono fun r hr=>B r hr)⟩ ?_ ?_
  ·
   intro Z₁ Z₂ ag ap kK;let l:E2→C_→E4:=fun z s=> ![z 0,z 1,s*eval z (pderiv 0 Q),s*eval z (pderiv 1 Q)];have c0: ∀z∈dT Q,∀s:C_,l z s∈bi Q:=fun z hz s=>by
    have da:aa.proj (l z s)=z:=by ext i;fin_cases i<;>rfl
    exact⟨da.symm▸hz,by rw[da];dsimp[l];ring⟩
   have d2: ∀Z:Set E4,(ae (2+2)).isZariskiClosed Z→(ae 2).isZariskiClosed {z|∀s:C_,l z s∈Z}:=by
    rintro Z ⟨FZ,rfl⟩;let ab:C_→MV (Fin (2+2)) C_ →ₐ[C_] A2:=fun s=>aeval (![X 0,X 1,MvPolynomial.C s*pderiv 0 Q,MvPolynomial.C s*pderiv 1 Q]:Fin (2+2)→A2);have e2: ∀(s:C_) (P:A4) (z:E2),eval z (ab s P)=eval (l z s) P:=fun s P z=>by
     induction P using MvPolynomial.induction_on with
    |C a=>simp[ab]
    |add r₁ r₂ h1 h2=>simp only[aC] at h1 h2 ⊢;rw[h1,h2]
    |mul_X r₁ k h1=>rw[ak,ak,h1,ak];fin_cases k<;>simp[ab,l]
    refine⟨{R|∃(s:C_) (P:A4),P∈FZ∧R=ab s P},?_⟩
    ext z;change (∀s:C_,∀P∈FZ,eval (l z s) P=0)↔(∀R,(∃s P,P∈FZ∧R=ab s P)→eval z R=0);constructor
    · rintro h _ ⟨s,P,hP,rfl⟩;rw[e2 s P z];exact h s P hP
    · intro h s P hP;rw[←e2 s P z];exact h (ab s P) ⟨s,P,hP,rfl⟩
   have bK: ∀z∈dT Q,(∀s:C_,l z s∈Z₁)∨(∀s:C_,l z s∈Z₂):=fun z hz=>by
    by_contra hnot;rw[jI] at hnot
    rcases ag with⟨F₁,rfl⟩;rcases ap with⟨F₂,rfl⟩;have ky: ∃(hB:C_) (P₁:A4),P₁∈F₁∧eval (l z hB) P₁≠0:=by by_contra h;apply hnot.1;intro s P hP;by_contra gn;exact h ⟨s,P,hP,gn⟩
    have kE: ∃(hC:C_) (P₂:A4),P₂∈F₂∧eval (l z hC) P₂≠0:=by by_contra h;apply hnot.2;intro s P hP;by_contra gn;exact h ⟨s,P,hP,gn⟩
    rcases ky with⟨hB,P₁,hM,hb⟩;rcases kE with⟨hC,P₂,h4,hv⟩;let I:MV (Fin (2+2)) C_ →ₐ[C_] P_:=aeval (![Polynomial.C (z 0),Polynomial.C (z 1),Polynomial.C (eval z (pderiv 0 Q))*Polynomial.X,Polynomial.C (eval z (pderiv 1 Q))*Polynomial.X] :
     Fin (2+2)→P_)
    have eq: ∀(P:A4) (s:C_),(I P).eval s=eval (l z s) P:=fun P s=>by
     induction P using MvPolynomial.induction_on with
    |C a=>simp[I]
    |add r₁ r₂ h1 h2=>simp only[aC,gb] at h1 h2 ⊢;rw[h1,h2]
    |mul_X r₁ k h1 =>
      rw[ak,cJ,h1,ak]
      have hk: ∀j:Fin (2+2),(I (X j)).eval s=l z s j:=by
       intro j;rw[show I (X j)=_ from ax _ j]
       fin_cases j
       · dsimp[l];exact fc
       · dsimp[l];exact fc
       · dsimp[l];rw[cJ,fc,jK,cj]
       · dsimp[l];rw[cJ,fc,jK,cj]
      rw[hk k,bI]
    have kT:I P₁≠0:=fun h0=>hb (by rw[←eq,h0,je])
    have kN:I P₂≠0:=fun h0=>hv (by rw[←eq,h0,je])
    have e3:{s:C_|(I P₁).IsRoot s∨(I P₂).IsRoot s}.Finite:=((I P₁).roots.toFinset.finite_toSet.union
     (I P₂).roots.toFinset.finite_toSet).subset fun s hs=>hs.imp (fun h=>cG.2 ((Polynomial.mem_roots kT).2 h)) (fun h=>cG.2 ((Polynomial.mem_roots kN).2 h))
    obtain ⟨s,_,hs⟩:=(Set.infinite_univ.sdiff e3).nonempty;rcases kK ((B _ (c0 z hz s)).1) with h1|h2
    · exact hs (Or.inl (by change (I P₁).eval s=0;rw[eq];exact h1 P₁ hM))
    · exact hs (Or.inr (by change (I P₂).eval s=0;rw[eq];exact h2 P₂ h4))
   let Y₁:Set E2:={z|∀s:C_,l z s∈Z₁};let Y₂:Set E2:={z|∀s:C_,l z s∈Z₂};have aK: ∀Z:Set E4,(ae (2+2)).isZariskiClosed Z→IsClosed Z:=by
    rintro Z ⟨FZ,rfl⟩;have:{x:E4|∀P∈FZ,eval x P=0}=⋂ P∈FZ,{x|eval x P=0}:=by ext x;simp
    rw[this]
    exact isClosed_biInter fun P _=>d5 (aF P) aq
   have hc:bx Q⊆Y₁∪Y₂:=(fb hQ).1.trans (gu bK
    (by
     have kF: ∀s:C_,Continuous fun z=>l z s:=fun s=>eY fun k=>by
      fin_cases k<;>first
      |exact ai _
      |exact continuous_const.mul (aF _)
     have h1:Y₁=⋂ s:C_,(fun z=>l z s) ⁻¹' Z₁:=by ext z;simp[Y₁]
     have h2:Y₂=⋂ s:C_,(fun z=>l z s) ⁻¹' Z₂:=by ext z;simp[Y₂]
     rw[h1,h2]
     exact(isClosed_iInter fun s=>(aK Z₁ ag).preimage (kF s)).union (isClosed_iInter fun s=>(aK Z₂ ap).preimage (kF s))))
   have db: ∀(Y:Set E2) (Z:Set E4),(∀z∈Y,∀s:C_,l z s∈Z)→dT Q⊆Y→ bi Q⊆Z:=by
    intro Y Z kC hD r hr;let z:=aa.proj r;let bp:=eval z (pderiv 0 Q);let cw:=eval z (pderiv 1 Q);rcases hr.1.2 with ha₀|ha₁
    · have heq:r=l z (r 2/bp):=by
       ext k;fin_cases k
       · rfl
       · rfl
       · change r 2=r 2/bp*bp;rw[dz _ ha₀]
       · change r 3=r 2/bp*cw;symm;rw[div_mul_eq_mul_div,gr ha₀]
         linear_combination hr.2
      rw[heq];exact kC z (hD hr.1) _
    · have heq:r=l z (r 3/cw):=by
       ext k;fin_cases k
       · rfl
       · rfl
       · change r 2=r 3/cw*bp;symm;rw[div_mul_eq_mul_div,gr ha₁]
         linear_combination -hr.2
       · change r 3=r 3/cw*cw;rw[dz _ ha₁]
      rw[heq];exact kC z (hD hr.1) _
   rcases (fb hQ).2 Y₁ Y₂ (d2 Z₁ ag) (d2 Z₂ ap) hc with h1|h2
   · left;exact G.trans (gu (db Y₁ Z₁ (fun z hz=>hz) (fun z hz=>h1 hz.1)) (aK Z₁ ag))
   · right;exact G.trans (gu (db Y₂ Z₂ (fun z hz=>hz) (fun z hz=>h2 hz.1)) (aK Z₂ ap))
  ·
   intro q hq a ha;have ev: ∀r∈bi Q,aa.fiberSmul a r∈bi Q:=fun r hr=>by
    have da:aa.proj (aa.fiberSmul a r)=aa.proj r:=aa.proj_fiberSmul a r;refine⟨da.symm▸hr.1,?_⟩
    rw[da]
    change (a*r 2)*_-(a*r 3)*_ = 0;linear_combination a*hr.2
   have a0:Continuous (aa.fiberSmul a):=eY fun k=>by
    fin_cases k
    · exact ai 0
    · exact ai 1
    · exact continuous_const.mul (ai 2)
    · exact continuous_const.mul (ai 3)
   have hf:IsClosed ΛQ:=by
    rcases bn with⟨FΛ,kz⟩;rw[kz]
    have:{x:E4|∀P∈FΛ,eval x P=0}=⋂ P∈FΛ,{x|eval x P=0}:=by ext x;simp
    rw[this]
    exact isClosed_biInter fun P _=>d5 (aF P) aq
   have kI:ΛQ⊆(aa.fiberSmul a) ⁻¹' ΛQ:=G.trans (gu (fun r hr=>(B _ (ev r hr)).1)
    (hf.preimage a0))
   exact kI hq
  ·
   intro q hq u hu w hw
   rw[aQ] at hq
   rcases hq with⟨hdm,hqΛ,U,V,ψ,ψInv,hU,hV,hqU,hψ0,hmaps,hinv_maps,hlinv,hrinv,hψ_d,hψInv_d,hiff⟩;let e:Fin 2→Fin (2+2):=fun j=>⟨j.1,by omega⟩
   have M: ∀r∈U∩ΛQ,holTangentSet ΛQ r=(span C_ (Set.range fun j:Fin 2=>fderiv C_ ψInv (ψ r) (Pi.single (e j) 1)) :
    Set E4):=fun r ⟨hrU,cV⟩=>by
    let Vr:Set E4:=(fun x=>x+ψ r) ⁻¹' V;have kX:IsOpen Vr:=hV.preimage (continuous_id.add aq);have k1:(0:E4)∈Vr:=by change (0:E4)+ψ r∈V;rw[fh];exact hmaps hrU
    have hd: ∀j:Fin 2,fderiv C_ ψInv (ψ r) (Pi.single (e j) 1)∈holTangentSet ΛQ r:=fun j=>by
     let v0:E4:=Pi.single (e j) 1;let γ:C_→E4:=fun t=>ψInv (t•v0+ψ r);have kD: ∀ᶠ t:C_ in nhds 0,t•v0+ψ r∈V:=(((continuous_id.smul aq).add aq).continuousAt).preimage_mem_nhds
      (by simpa using hV.mem_nhds (hmaps hrU))
     have d1:HasDerivAt γ (fderiv C_ ψInv (ψ r) v0) 0:=((show D3 ψInv (fderiv C_ ψInv (ψ r)) ((0:C_)•v0+ψ r) by
      simpa using (hψInv_d.differentiableAt (hV.mem_nhds (hmaps hrU))).hasFDerivAt).comp_hasDerivAt 0
      (by simpa using ((bg (0:C_)).smul_const v0).add_const (ψ r)))
     refine⟨γ,by simp[γ,hlinv r hrU],?_,d1.differentiableAt,
      by simpa using Jy (fun L:C_ →L[C_] E4=>L 1) d1.hasFDerivAt.fderiv⟩
     filter_upwards[kD] with t ht
     refine(hiff _ (hinv_maps ht)).2 fun i hi=>?_
     have hp:=(hiff r hrU).1 cV i hi;have gn:i≠e j:=fun h=>by have:=Jy Fin.val h;dsimp[e] at this;omega
     have kS:ψ (γ t)=t•v0+ψ r:=hrinv _ ht
     rw[kS,ce,hp,b4,bf];dsimp only[v0]
     rw[Pi.single_eq_of_ne gn,smul_zero]
    have h3:LinearIndependent C_
     (fun j:Fin 2=>fderiv C_ ψInv (ψ r) (Pi.single (e j) 1)):=by
     rw[bD];intro g hg j;let ch:V1 E4 (2+2):=⟨U,V,ψ,ψInv,hU,hV,hmaps,hinv_maps,hlinv,hrinv,hψ_d.continuousOn,hψInv_d.continuousOn⟩
     have:=Jy (fun x=>fderiv C_ ψ r x (e j)) hg
     simp only[eF,aO,bm,i1,bf,ay,d9] at this
     have e1: ∀j':Fin 2,fderiv C_ ψ r (fderiv C_ ψInv (ψ r) (Pi.single (e j') 1))=Pi.single (e j') 1:=fun j'=>bM (c:=ch) ⟨hψ_d,hψInv_d⟩ hrU _;simp only[e1] at this
     have hj:Injective e:=fun _ _ h=>cA (by simpa[e] using Jy Fin.val h)
     simpa[Pi.single_apply,hj.eq_iff] using this
    have ho:Vb ΛQ 2 r:=by
     have kQ:Vb ΛQ 2 q:=⟨hdm,hqΛ,U,V,ψ,ψInv,hU,hV,hqU,hψ0,hmaps,hinv_maps,hlinv,hrinv,hψ_d,hψInv_d,hiff⟩;refine⟨hdm,cV,U,Vr,fun x=>ψ x - ψ r,fun x=>ψInv (x+ψ r),hU,kX,hrU,ds _,fun x hx=>by change ψ x - ψ r+ψ r∈V;rw[b_];exact hmaps hx,fun x hx=>hinv_maps hx,fun x hx=>by dsimp only;rw[b_];exact hlinv x hx,fun x hx=>by dsimp only;rw[hrinv _ hx,em],hψ_d.sub (differentiableOn_const _),hψInv_d.comp ((differentiable_id.add (aV _)).differentiableOn) (fun _ h=>h),fun x hx=>by
      have hp:=(hiff r hrU).1 cV
      rw[hiff x hx]
      exact⟨fun h i hi=>by show ψ x i - ψ r i=0;rw[h i hi,hp i hi,ck],fun h i hi=>cl.1 (by simpa[hp i hi] using h i hi)⟩⟩
    rcases bN ho with⟨br,kA,hA⟩;have kR:span C_
     (Set.range fun j:Fin 2=>fderiv C_ ψInv (ψ r) (Pi.single (e j) 1))≤span C_ (Set.range br):=fd.2 (by rintro _ ⟨j,rfl⟩;exact hA.symm▸hd j)
    have heq:=Submodule.eq_of_le_of_finrank_eq kR (by
     rw[cu h3,cu kA])
    rw[←hA,heq]
   have hh: ∀n:ℕ,∃r∈U∩bi Q,dist r q<((n+1:ℕ):R_)⁻¹:=fun n=>by
    rcases cS.1 hU q hqU with⟨ρ,kO,kG⟩;let ε:=min ρ ((n+1:ℕ):R_)⁻¹;have hH:0<ε:=cW kO (inv_pos.2 (by positivity))
    rcases Metric.mem_closure_iff.1 (G hqΛ) ε hH with⟨r,hr,k2⟩;have hF:dist r q<ε:=by rwa[dist_comm]
    exact⟨r,⟨kG (aZ hF (az _ _)),hr⟩,aZ hF (aL _ _)⟩
   choose rn hL hW using hh;have i0:Tendsto rn atTop (nhds q):=Metric.tendsto_atTop.2 fun ε hH=>by
    obtain ⟨N,hN⟩:=h7 ε⁻¹;refine⟨N,fun n hn=>(hW n).trans ?_⟩
    rw[inv_lt_comm₀ (by positivity) hH]
    exact hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
   have cP: ∀H O:Fin 2,canonicalSymplectic (fderiv C_ ψInv 0 (Pi.single (e H) 1))
    (fderiv C_ ψInv 0 (Pi.single (e O) 1))=0:=fun H O=>by
    have ku:=(cI 1 hV hψInv_d).continuousOn_fderiv_of_isOpen hV le_rfl;have kv:Tendsto (fun n=>ψ (rn n)) atTop (nhds 0):=by rw[←hψ0];exact(hψ_d.continuousOn.continuousAt (hU.mem_nhds hqU)).tendsto.comp i0
    have kH: ∀j:Fin 2,Tendsto (fun n=>fderiv C_ ψInv (ψ (rn n)) (Pi.single (e j) 1))
     atTop (nhds (fderiv C_ ψInv 0 (Pi.single (e j) 1))):=fun j=>((ContinuousLinearMap.apply C_ E4
     (Pi.single (e j) 1)).continuous.continuousAt.tendsto).comp
     ((ku.continuousAt (hV.mem_nhds (hψ0▸hmaps hqU))).tendsto.comp kv)
    have he:Continuous (fun p:E4×E4=>canonicalSymplectic p.1 p.2):=by
     dsimp[canonicalSymplectic]
     exact fP _ fun i _=>(((ai (natAdd 2 i)).comp iG).mul ((ai (castAdd 2 i)).comp dd)).sub (((ai (natAdd 2 i)).comp dd).mul ((ai (castAdd 2 i)).comp iG))
    have kB:=(he.continuousAt.tendsto).comp ((kH H).prodMk_nhds (kH O));have hG: ∀n,canonicalSymplectic
     (fderiv C_ ψInv (ψ (rn n)) (Pi.single (e H) 1))
     (fderiv C_ ψInv (ψ (rn n)) (Pi.single (e O) 1))=0:=fun n=>by
     have cV:rn n∈ΛQ:=(B _ (hL n).2).1;have fv:=M (rn n) ⟨(hL n).1,cV⟩;refine(cR (hL n).2).2.1 _ ?_ _ ?_
     · rw[fv];exact bt ⟨H,rfl⟩
     · rw[fv];exact bt ⟨O,rfl⟩
    exact cm kB (a6.congr' (aN fun n=>(hG n).symm))
   have kV:=M q ⟨hqU,hqΛ⟩
   rw[kV,hψ0] at hu hw
   have cQ: ∀x∈span C_
    (Set.range fun j:Fin 2=>fderiv C_ ψInv 0 (Pi.single (e j) 1)),∀y∈span C_
    (Set.range fun j:Fin 2=>fderiv C_ ψInv 0 (Pi.single (e j) 1)),canonicalSymplectic x y=0:=fun x hx y hy=>by
    refine Submodule.span_induction (p:=fun x _=>canonicalSymplectic x y=0) ?_ (by simp[canonicalSymplectic])
     (fun kx k0 _ _ h1 h2=>by
      simp only[canonicalSymplectic,ce,add_mul,j2,df,neg_add,cU] at h1 h2 ⊢
      linear_combination h1+h2)
     (fun c kx _ h1=>by
      simp only[canonicalSymplectic,bf,ay] at h1 ⊢
      trans c*0
      · rw[←h1,c_];exact aJ rfl fun _ _=>by ring
      · exact bh c) hx
    rintro _ ⟨H,rfl⟩;refine Submodule.span_induction (p:=fun y _=>canonicalSymplectic (fderiv C_ ψInv 0 (Pi.single (e H) 1)) y=0) (by rintro _ ⟨O,rfl⟩;exact cP H O)
     (by simp[canonicalSymplectic])
     (fun kM kY _ _ h1 h2=>by
      simp only[canonicalSymplectic,ce,add_mul,j2,df,neg_add,cU] at h1 h2 ⊢
      linear_combination h1+h2)
     (fun c kM _ h1=>by
      simp only[canonicalSymplectic,bf,ay] at h1 ⊢
      trans c*0
      · rw[←h1,c_];exact aJ rfl fun _ _=>by ring
      · exact bh c) hy
   exact cQ u hu w hw
 refine⟨hLag,B,eR,hl,fun hR heq=>?_⟩
 have e3:=bY hQ hR;have kw:(Set.range fun t:C_=>(![t^2,t^3]:E2)).Infinite:=by
  have kJ:Injective (fun n:ℕ=>(![(n:C_)^2,(n:C_)^3]:E2)):=fun a b h=>by
   have h0:((a^2:ℕ):C_)=((b^2:ℕ):C_):=by simpa using Jy (· 0) h
   have kZ:a^2=b^2:=Nat.cast_injective h0;nlinarith
  exact(Set.infinite_range_of_injective kJ).mono (by rintro _ ⟨n,rfl⟩;exact⟨n,rfl⟩)
 refine kw (e3.subset ?_)
 rintro _ ⟨t,rfl⟩;have d3:ad t 0∈ΛQ:=heq.symm▸⟨t,0,rfl⟩;have kL:IsClosed {r:E4|eval (aa.proj r) Q=0}:=d5 ((aF Q).comp aa.continuous_proj) aq;have kP:eval ![t^2,t^3] Q=0:=by
  have:=gu (fun r (hr:r∈bi Q)=>hr.1.1) kL (G d3)
  have da:aa.proj (ad t 0)= ![t^2,t^3]:=by ext i;fin_cases i<;>rfl
  change eval (aa.proj (ad t 0)) Q=0 at this;rwa[da] at this
 exact⟨kP,by rw[eA];simp;ring⟩
private lemma fn{F:C_×C_→E4}{G ε:R_}{δ:C_}(I:0≤G) (h0:euclidNormSq (F (0,δ))≤ε^2) (M: ∀t:C_,‖t‖≤G→euclidNormSq (F (t,δ))≤ε^2→ ∀s∈I1,euclidNormSq (F ((s:C_)*t,δ))≤ε^2) :
 let Y:={t:C_ // ‖t‖≤G∧euclidNormSq (F (t,δ))≤ε^2}
 eulerChar Y=1:=by
 intro Y;let l:R_→R_:=fun s=>max 0 (min 1 s);have B: ∀s,l s∈I1:=fun s=>⟨dO _ _,j1 en (az _ _)⟩;have H:Continuous l:=continuous_const.max (continuous_const.min ey);let base:Y:=⟨0,by simpa using I,h0⟩
 have O: ∀(s:R_) (y:Y),‖(l s:C_)*y.1‖≤G∧euclidNormSq (F ((l s:C_)*y.1,δ))≤ε^2:=fun s y=>by
  have hm:=B s;refine⟨?_,M y.1 y.2.1 y.2.2 (l s) hm⟩
  rw[ff,aX,dt,ke hm.1]
  exact(mul_le_of_le_one_left (a5 _) hm.2).trans y.2.1
 exact g_ base (fun s (y:Y)=>⟨(l s:C_)*y.1,O s y⟩) (((Complex.continuous_ofReal.comp (H.comp iG)).mul (continuous_subtype_val.comp dd)).subtype_mk _) (fun _=>eE (by simp[l,base]))
  (fun _=>eE (by simp[l]))
private lemma ee:D2 (fun p:C_×C_=>ad p.1 p.2):=by
 refine differentiable_pi.2 fun i=>?_
 fin_cases i
 · exact differentiable_fst.pow 2
 · exact differentiable_fst.pow 3
 · exact((differentiable_fst.const_mul (-3)).mul differentiable_snd)
 · exact differentiable_snd.const_mul 2
private lemma fq(l B:C_):D3 (fun p:C_×C_=>ad p.1 p.2) (Q2.smulRight ![2*l,3*l^2,-3*B,0]+Q3.smulRight ![0,0,-3*l,2]) (l,B):=by
 have hf:=Q2.hasFDerivAt (x:=(l,B));have hs:=Q3.hasFDerivAt (x:=(l,B));let L0:=Q2.smulRight (![2*l,3*l^2,-3*B,0]:E4)+Q3.smulRight ![0,0,-3*l,2];refine(show D3 _ (pi fun i=>(Qa i).comp L0) _ from de.2 fun i=>?_).congr_fderiv (aw fun _=>rfl)
 fin_cases i
 · exact(hf.pow 2).congr_fderiv (aw fun v=>by simp[L0,sq];ring)
 · exact(hf.pow 3).congr_fderiv (aw fun v=>by simp[L0];ring)
 · exact((hf.const_mul (-3)).mul hs).congr_fderiv (aw fun v=>by simp[L0];ring)
 · exact(hs.const_mul 2).congr_fderiv (aw fun v=>by simp[L0];ring)
private lemma ir{p:E4}{c:V1 E4 (2+2)} (hc:(ae (2+2)).isHolChart c) (l:p∈c.dom) (ap:c.toFun p=0) {ℓ:E4 →ₗ[C_] C_} (ab: ∀T,Vg (c.toFun '' (ah∩c.dom)) 2 T→ ∃v∈T,ℓ v≠0) (t s:ℕ→C_) (b:ℕ→Fin 2→E4) (b₀:Fin 2→E4) (bp: ∀n,t n≠0∨s n≠0) (br: ∀n,(span C_ (Set.range (b n)):Set E4)=holTangentSet ah (ad (t n) (s n))) (ag:Tendsto (fun n=>ad (t n) (s n)) atTop (nhds p)) (bK: ∀j,Tendsto (fun n=>b n j) atTop (nhds (b₀ j))) (aK:LinearIndependent C_ b₀): ∃j:Fin 2,ℓ (fderiv C_ c.toFun p (b₀ j))≠0:=by
 let A:E4 →L[C_] E4:=fderiv C_ c.toFun p;have M:Injective A:=(iV hc l).injective;rcases dF.1 (ag.eventually (c.isOpen_dom.mem_nhds l)) with⟨N,hN⟩;let qn:ℕ→E4:=fun n=>ad (t (n+N)) (s (n+N));have B: ∀n,qn n∈c.dom:=fun n=>hN (n+N) (Nat.le_add_left N n);have I:Tendsto qn atTop (nhds p):=ag.comp (bU N);let zn:ℕ→E4:=fun n=>c.toFun (qn n);let bn:ℕ→Fin 2→E4:=fun n j=>fderiv C_ c.toFun (qn n) (b (n+N) j);let G:Fin 2→E4:=fun j=>A (b₀ j);have H:LinearIndependent C_ G:=by
  rw[bD];intro g hg;have:A (∑j,g j•b₀ j)=A 0:=by rw[bm,eF];simp only[aO];exact hg
  exact bD.1 aK g (M this)
 have a0:Vg (c.toFun '' (ah∩c.dom)) 2
  (span C_ (Set.range G)):=by
  refine⟨zn,bn,G,fun n=>?_,?_,fun j=>?_,H,rfl⟩
  · have ch:=(bo (bp (n+N))).1;refine⟨(cc hc (B n)).2 ch,?_⟩
    rw[dX hc (B n),←br (n+N)]
    ext w;constructor
    · intro hw;have:w∈Submodule.map (fderiv C_ c.toFun (qn n)).toLinearMap
       (span C_ (Set.range (b (n+N)))):=by
       rw[Submodule.map_span]
       have hr:Set.range (bn n)=(fderiv C_ c.toFun (qn n)).toLinearMap '' Set.range (b (n+N)):=by ext x;simp[bn]
       rwa[←hr]
      rcases this with⟨u,hu,rfl⟩;exact⟨u,hu,rfl⟩
    · rintro⟨u,hu,rfl⟩;have:(fderiv C_ c.toFun (qn n)).toLinearMap u∈Submodule.map (fderiv C_ c.toFun (qn n)).toLinearMap
       (span C_ (Set.range (b (n+N)))):=⟨u,hu,rfl⟩
      rw[Submodule.map_span] at this
      have hr:Set.range (bn n)=(fderiv C_ c.toFun (qn n)).toLinearMap '' Set.range (b (n+N)):=by ext x;simp[bn]
      rwa[←hr] at this
  · rw[←ap];exact(hc.1.continuousOn.continuousAt (c.isOpen_dom.mem_nhds l)).tendsto.comp I
  · have O:=(cI 1 c.isOpen_dom hc.1).continuousOn_fderiv_of_isOpen c.isOpen_dom le_rfl;have h1:=(O.continuousAt (c.isOpen_dom.mem_nhds l)).tendsto.comp I;have h2:=(bK j).comp (bU N);exact(isBoundedBilinearMap_apply.continuous.continuousAt.tendsto).comp (h1.prodMk_nhds h2)
 rcases ab _ a0 with⟨v,hv,hℓv⟩;by_contra af;have h0: ∀j,ℓ (G j)=0:=fun j=>au.1 fun h=>af ⟨j,h⟩;apply hℓv
 refine Submodule.span_induction (p:=fun x _=>ℓ x=0) (by rintro _ ⟨j,rfl⟩;exact h0 j) (bm ℓ)
  (fun _ _ _ _ h1 h2=>by rw[aC,h1,h2,b4])
  (fun a _ _ h1=>by rw[aO,h1,smul_zero]) hv
private lemma ia:Tendsto (fun n:ℕ=>((n+1:ℕ):C_)⁻¹) atTop (nhds 0):=by
 have h1:Tendsto (fun n:ℕ=>((n+1:ℕ):R_)⁻¹) atTop (nhds 0):=tendsto_inv_atTop_nhds_zero_nat.comp (bU 1);exact(Complex.continuous_ofReal.continuousAt.tendsto.comp h1).congr fun n=>by simp
private lemma hE(l B:C_) (M:LinearIndependent C_ ![(![2*l,3*l^2,-3*B,0]:E4),![0,0,-3*l,2]]) {A:E4 →L[C_] E4}{ℓ:E4 →ₗ[C_] C_} (hex_ℓ:ℓ (A ![2*l,3*l^2,-3*B,0])≠0∨ℓ (A ![0,0,-3*l,2])≠0): ∃(α β:C_) (ab I:E4),(α=1∧β=0∨α=0∧β=1)∧(∀_:C_×C_,D3 (fun y:C_×C_=>ad (l+α*y.1+β*y.2) (B+β*y.1+α*y.2)) (Q2.smulRight ab+Q3.smulRight I) (0,0)→True)∧D3 (fun y:C_×C_=>ad (l+α*y.1+β*y.2) (B+β*y.1+α*y.2)) (Q2.smulRight ab+Q3.smulRight I) (0,0)∧LinearIndependent C_ ![ab,I]∧ℓ (A I)≠0:=by
 let H:E4:= ![2*l,3*l^2,-3*B,0];let G:E4:= ![0,0,-3*l,2];by_cases h2:ℓ (A G)≠0
 · refine⟨1,0,H,G,Or.inl ⟨rfl,rfl⟩,fun _ _=>trivial,?_,M,h2⟩
   have O:D3 (fun y:C_×C_=>(l+1*y.1+0*y.2,B+0*y.1+1*y.2))
    (ContinuousLinearMap.id C_ (C_×C_)) (0,0):=by
    exact(((Q2.hasFDerivAt (x:=(0,0))).const_add l).prodMk ((Q3.hasFDerivAt (x:=(0,0))).const_add B)).congr_of_eventuallyEq (aN fun y=>by simp)
   have af:(l+1*(0:C_)+0*(0:C_),B+0*(0:C_)+1*(0:C_))=(l,B):=by simp
   have ag:=af.symm▸fq l B;exact(ag.comp ((0:C_),(0:C_)) O).congr_fderiv (aw fun y=>by ext i;fin_cases i<;>dsimp[H,G])
 · have h1:ℓ (A H)≠0:=hex_ℓ.resolve_right h2;have ap:LinearIndependent C_ ![G,H]:=by
    rw[bD];intro g hg;have a0:g 0•G+g 1•H=0:=by simpa[Fin.sum_univ_two] using hg
    have h0: ∑k:Fin 2,(![g 1,g 0]:E2) k•(![H,G]:Fin 2→E4) k=0:=by rw[al];dsimp;rw[iK];exact a0
    have:=bD.1 M ![g 1,g 0] h0
    intro j;fin_cases j
    · exact this 1
    · exact this 0
   refine⟨0,1,G,H,Or.inr ⟨rfl,rfl⟩,fun _ _=>trivial,?_,ap,h1⟩
   have O:D3 (fun y:C_×C_=>(l+0*y.1+1*y.2,B+1*y.1+0*y.2))
    (Q3.prod Q2) (0,0):=(((Q3.hasFDerivAt (x:=(0,0))).const_add l).prodMk ((Q2.hasFDerivAt (x:=(0,0))).const_add B)).congr_of_eventuallyEq
    (aN fun y=>by simp)
   have af:(l+0*(0:C_)+1*(0:C_),B+1*(0:C_)+0*(0:C_))=(l,B):=by simp
   have ag:=af.symm▸fq l B;have aK:=ag.comp ((0:C_),(0:C_)) O;refine aK.congr_fderiv (aw fun y=>?_)
   ext i;exact iK (y.2*H i) (y.1*G i)
private lemma is{l ε:R_}{δ:C_}{F:C_×C_→E4}{K:C_→E4} (c:V1 E4 (2+2)) (ℓ:E4 →ₗ[C_] C_) (B:D6 K (closedBall 0 l)) (G: ∀t:C_,‖t‖≤l→K t∈c.dom) (bn: ∀t:C_,‖t‖≤l→K t∈ah) (aK: ∀t:C_,‖t‖≤l→ c.toFun (K t)=F (t,δ)) (hK_ℓ: ∀t:C_,‖t‖≤l→ℓ (c.toFun (K t))=δ) (af: ∀t₁ t₂:C_,‖t₁‖≤l→ ‖t₂‖≤l→K t₁=K t₂→ t₁=t₂) (H: ∀q∈ah∩c.dom,euclidNormSq (c.toFun q)≤ε^2→ℓ (c.toFun q)=δ→ ∃u:C_,‖u‖≤l∧K u=q):Nonempty ({t:C_ // ‖t‖≤l∧euclidNormSq (F (t,δ))≤ε^2} ≃ₜ {q:E4 // q∈ah∩c.dom∧euclidNormSq (c.toFun q)≤ε^2∧ℓ (c.toFun q)=δ}):=by
 let Y:={t:C_ // ‖t‖≤l∧euclidNormSq (F (t,δ))≤ε^2};let Z:={q:E4 // q∈ah∩c.dom∧euclidNormSq (c.toFun q)≤ε^2∧ℓ (c.toFun q)=δ};have O:Continuous (euclidNormSq (m:=2+2)):=fP _ fun i _=>(ai i).norm.pow 2;have br:D6 (fun t=>euclidNormSq (F (t,δ))) (closedBall 0 l):=(O.comp_continuousOn (c.continuousOn_toFun.comp B
  fun t ht=>G t (by simpa[dist_zero_right] using ht))).congr fun t ht=>by
   show euclidNormSq (F (t,δ))=euclidNormSq (c.toFun (K t))
   rw[aK t (by simpa[dist_zero_right] using ht)]
 have ab:IsCompact {t:C_|‖t‖≤l∧euclidNormSq (F (t,δ))≤ε^2}:=by
  have hS:{t:C_|‖t‖≤l∧euclidNormSq (F (t,δ))≤ε^2}={t∈closedBall (0:C_) l|euclidNormSq (F (t,δ))≤ε^2}:=by ext t;simp[dist_zero_right]
  rw[hS]
  exact(dL (0:C_) l).of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed br Metric.isClosed_closedBall isClosed_Iic) fun _ h=>h.1
 have I:CompactSpace Y:=isCompact_iff_compactSpace.1 ab;let f:Y→Z:=fun y=>⟨K y.1,⟨bn y.1 y.2.1,G y.1 y.2.1⟩,
  by rw[aK y.1 y.2.1];exact y.2.2,hK_ℓ y.1 y.2.1⟩
 have a0:Continuous f:=Continuous.subtype_mk
  (B.comp_continuous bk fun y=>by
   simpa[dist_zero_right] using y.2.1) _
 have M:Function.Bijective f:=⟨fun ap ag h=>eE (af ap.1 ag.1 ap.2.1 ag.2.1 (Jy Subtype.val h)),fun z=>by
  rcases H z.1 z.2.1 z.2.2.1 z.2.2.2 with⟨u,hu,bp⟩;exact⟨⟨u,hu,by rw[←aK u hu,bp];exact z.2.2.1⟩,eE bp⟩⟩
 exact⟨@Continuous.homeoOfEquivCompactToT2 Y Z _ _ I _ (Equiv.ofBijective f M) a0⟩
private lemma cy{E F G:Type*}[L2 E][L3 E][L2 F][L3 F][L2 G][L3 G]{g:F→G}{f:E→F}{s:Set E}{t:Set F}(hg:D0 g t)(hf:D0 f s)(h: ∀x∈s,f x∈t):D0 (fun x=>g (f x)) s:=hg.comp hf h
private lemma dq{E F:Type*}[L2 E][L3 E][L2 F][L3 F]{g:E→F}{f:C_→E}{g':E →L[C_] F}{f':E}{t:C_} (hg:D3 g g' (f t)) (hf:HasDerivAt f f' t):HasDerivAt (fun z=>g (f z)) (g' f') t:=hg.comp_hasDerivAt t hf
private lemma f2{E F G:Type*}[L2 E][L3 E][L2 F][L3 F][L2 G][L3 G]{g:F→G}{f:E→F}{g':F →L[C_] G}{f':E →L[C_] F}{x:E} (hg:D3 g g' (f x)) (hf:D3 f f' x):D3 (fun y=>g (f y)) (g'.comp f') x:=hg.comp x hf
private lemma f9{m:ℕ}{f:C_→(Fin m→C_)}{r:R_} (hr:0<r) (hf:D0 f (ball 0 r)):D0 (fun t i=>dslope (fun w=>f w i) 0 t) (ball 0 r):=cn.2 fun i=>(co (aj 0 hr)).2 (cy (aR i).differentiableOn hf fun _ _=>aS _)
private lemma gV{m:ℕ} (c:V1 (Fin m→C_) m) (H:ContinuousAt c.invFun 0) (h0:(0:Fin m→C_)∈c.cod) {p:Fin m→C_} (hp:c.invFun 0=p) {η:R_} (I:0<η): ∃l:R_,0<l∧ ∀z:Fin m→C_,‖z‖<l→z∈c.cod∧ ‖c.invFun z-p‖<η:=by
 have G:=cL (c.isOpen_cod.mem_nhds h0)
  (H.preimage_mem_nhds (hp.symm▸aj p I))
 rcases bb.1 G with⟨l,B,h⟩;exact⟨l,B,fun z hz=>by
  rcases h (by simpa[dist_zero_right] using hz) with⟨h1,h2⟩
  exact⟨h1,by rw[hp] at h2;simpa[Metric.mem_ball,dist_eq_norm] using h2⟩⟩
private lemma i_{t s B l:C_}{r:R_} (h: ‖(t,s)-(B,l)‖<r): ‖t-B‖<r∧ ‖s-l‖<r:=⟨bc (dO ‖t-B‖ ‖s-l‖) h,bc (dV ‖t-B‖ ‖s-l‖) h⟩
private lemma ja{m:ℕ}{z:Fin m→C_}{ε:R_}(l:0≤ε)(h:euclidNormSq z≤ε^2): ‖z‖≤ε:=by
 refine(b6 l).2 fun i=>?_
 rw[←jr (a5 (z i)),←jr l]
 exact Real.sqrt_le_sqrt ((e4 (f:=fun j=> ‖z j‖^2) (fun _ _=>i2 _) (a1 i)).trans h)
private lemma jt{E:Type*}[L2 E][L3 E]{g:E→E}{A:E →L[C_] E} (bp:D3 g A 0) (br:g 0=0) {u:C_→E} (hu:ContinuousAt u 0):Tendsto (fun t:C_=>(t^2)⁻¹•g ((t^2)•u t)) (nhdsWithin 0 {0}ᶜ) (nhds (A (u 0))):=by
 have cP:Tendsto (fun t=>A (u t)) (nhdsWithin 0 {0}ᶜ) (nhds (A (u 0))):=(ContinuousAt.comp (g:=A) (f:=u) A.continuous.continuousAt hu).tendsto.mono_left
  eh
 have G:Tendsto (fun t:C_=>(t^2)⁻¹•(g ((t^2)•u t)-A ((t^2)•u t)))
  (nhdsWithin 0 {0}ᶜ) (nhds 0):=by
  rw[Metric.tendsto_nhdsWithin_nhds];intro ε aK;let M:R_:= ‖u 0‖+1;have hM:0<M:=by positivity
  have ab:ContinuousAt (fun t:C_=>(t^2)•u t) 0:=(continuousAt_id.pow 2).smul hu;have ap:((0:C_)^2)•u 0=0:=by simp
  have I:=ab.preimage_mem_nhds (ap.symm▸bp.isLittleO.def (gI aK hM));have O: ∀ᶠ t in nhds (0:C_),‖u t‖<M:=by
   filter_upwards[g8.1 hu.tendsto 1 one_pos] with t ht
   rw[bj] at ht
   have:=fR (u t-u 0) (u 0)
   rw[b_] at this;dsimp only[M];linarith
  rcases bb.1 (cL I O) with⟨ρ,ch,H⟩;refine⟨ρ,ch,fun t af cw=>?_⟩
  have bK:t≠0:=Set.mem_compl_singleton_iff.1 af;rcases H cw with⟨h1,h2⟩;have bn: ‖g ((t^2)•u t)-g ((0:C_)^2•u 0)-A ((t^2)•u t-(0:C_)^2•u 0)‖≤(ε/M)* ‖(t^2)•u t-(0:C_)^2•u 0‖:=h1
  rw[ap,br,ck,ck,cM,gv] at bn
  rw[ac,cM,gw,gv]
  have ag:0< ‖t‖^2:=kd (dy.2 bK);have B:(‖t‖^2)⁻¹* ‖g ((t^2)•u t)-A ((t^2)•u t)‖≤(‖t‖^2)⁻¹*((ε/M)*(‖t‖^2* ‖u t‖)):=aA bn (j0.2 ag.le);have cQ:(ε/M)* ‖u t‖<ε:=(jZ h2 (gI aK hM)).trans_eq (dz ε hM.ne');refine bc B ?_
  have a0: ∀a b d:R_,a≠0→ a⁻¹*(b*(a*d))=b*d:=fun a b d ha=>by rw[mul_left_comm b a d,←bF,cC ha,gJ]
  rwa[a0 _ _ _ ag.ne']
 have l:=G.add cP;rw[fh] at l
 exact l.congr' (iO fun t (ht:t∈({0}ᶜ:Set C_))=>by
  rw[smul_sub,aO,gz,cC (dm 2 ht),jd,b_])
private lemma ju{m:ℕ}{f:C_→(Fin m→C_)}{H:Fin m→C_}{r:R_} (hr:0<r) (hf:D0 f (ball 0 r)) (af:f 0=0) (ab:Tendsto (fun t:C_=>(t^2)⁻¹•f t) (nhdsWithin 0 {0}ᶜ) (nhds H)): ∃B:C_→(Fin m→C_),B 0=H∧ ∀ᶠ t in nhds (0:C_),D1 B t∧f t=(t^2)•B t:=by
 let l:C_→(Fin m→C_):=fun t i=>dslope (fun w=>f w i) 0 t;let B:C_→(Fin m→C_):=fun t i=>dslope (fun w=>l w i) 0 t;have G:D0 l (ball 0 r):=f9 hr hf;have M:D0 B (ball 0 r):=f9 hr G;have I:l 0=0:=by
  have h1:Tendsto (fun x:C_=>x•(x^2)⁻¹•f x) (nhdsWithin 0 {0}ᶜ) (nhds ((0:C_)•H)):=(continuousAt_id.tendsto.mono_left eh).smul ab
  rw[jw] at h1
  have ag:Tendsto l (nhdsWithin 0 {0}ᶜ) (nhds 0):=h1.congr' (iO fun t (ht:t≠0)=>by
   ext i;simp only[l,dslope_of_ne _ ht,slope_def_field,af,d9,ck,bf,ay];field_simp[ht])
  exact cm ((G.continuousOn.continuousAt (aj 0 hr)).tendsto.mono_left eh) ag
 have O: ∀t:C_,f t=(t^2)•B t:=fun t=>by
  ext i
  have h1:=jh (fun w=>f w i) 0 t;have h2:=jh (fun w=>l w i) 0 t;simp only[af,I,d9,ck,ay] at h1 h2
  change f t i=t^2*B t i;rw[←h1];change t*l t i=t^2*B t i;rw[←h2];ring
 have ap:B 0=H:=cm
  ((M.continuousOn.continuousAt (aj 0 hr)).tendsto.mono_left eh)
  (ab.congr' (iO fun t (ht:t∈({0}ᶜ:Set C_))=>by
   rw[O t,gz,cC (dm 2 ht),jd]))
 exact⟨B,ap,hT (aj 0 hr) fun t ht=>⟨M.differentiableAt (Metric.isOpen_ball.mem_nhds ht),O t⟩⟩
private lemma jg{l B:C_} (aK: ¬(l=0∧B=0)) {c:V1 E4 (2+2)} (hc:(ae (2+2)).isHolChart c) (ab:ad l B∈c.dom) (ap:c.toFun (ad l B)=0) {ℓ:E4 →ₗ[C_] C_} (af: ∀T,Vg (c.toFun '' (ah∩c.dom)) 2 T→ ∃v∈T,ℓ v≠0): ∃(α β:C_) (M I:E4),(α=1∧β=0∨α=0∧β=1)∧D3 (fun y:C_×C_=>ad (l+α*y.1+β*y.2) (B+β*y.1+α*y.2)) (Q2.smulRight M+Q3.smulRight I) (0,0)∧LinearIndependent C_ ![M,I]∧ℓ (fderiv C_ c.toFun (ad l B) I)≠0:=by
 have ag:l≠0∨B≠0:=by
  by_contra h;rw[jI] at h
  exact aK ⟨au.1 h.1,au.1 h.2⟩
 let H:E4:= ![2*l,3*l^2,-3*B,0];let G:E4:= ![0,0,-3*l,2];have O:LinearIndependent C_ ![H,G]:=by
  rw[bD];intro g hg;have h1:g 1=0:=by
   have:=Jy (· 3) hg
   simp only[al,H,G,Fin.isValue,ce,bf,aU,a8,Matrix.cons_val,ay,bh,fh,d9] at this
   exact(ca.1 this).resolve_right bL
  have h0:g 0=0:=by
   rcases ag with ht|hs
   · have:=Jy (· 0) hg;simp[Fin.sum_univ_two,H,G,h1,ht] at this;exact this
   · have:=Jy (· 2) hg;simp[Fin.sum_univ_two,H,G,h1,hs] at this;exact this
  intro j;fin_cases j
  · exact h0
  · exact h1
 have hex_ℓ:ℓ (fderiv C_ c.toFun (ad l B) H)≠0∨ℓ (fderiv C_ c.toFun (ad l B) G)≠0:=by
  rcases ir hc ab ap af (fun _=>l) (fun _=>B) (fun _=> ![H,G]) ![H,G] (fun _=>ag) (fun _=>by rw[(bo ag).2];congr 2;ext x;simp[H,G,or_comm]) a6 (fun _=>a6) O with⟨j,hj⟩
  fin_cases j
  · exact Or.inl hj
  · exact Or.inr hj
 rcases hE l B O hex_ℓ with⟨α,β,M,I,h1,_,h2,h3,h4⟩;exact⟨α,β,M,I,h1,h2,h3,h4⟩
private lemma iC(H l:C_) (hx: ¬(H=0∧l=0)) (c:V1 E4 (2+2)) (hc:(ae (2+2)).isHolChart c) (O:ad H l∈c.dom) (d1:c.toFun (ad H l)=0) (ℓ:E4 →ₗ[C_] C_) (hf: ∀T,Vg (c.toFun '' (ah∩c.dom)) 2 T→ ∃v∈T,ℓ v≠0): ∃(α β:C_) (rt rs ag a0 af:R_) (σ:C_×C_→C_) (P:C_×C_→E4),(∀y,P y=ad (H+α*y.1+β*y.2) (l+β*y.1+α*y.2))∧D2 P∧(α=1∧β=0∨α=0∧β=1)∧0<rt∧0<rs∧0<ag∧0<a0∧0<af∧(∀y∈ball (0:C_) rt×ˢball (0:C_) ag,P (y.1,σ y)∈c.dom)∧D0 σ (ball 0 rt×ˢball 0 ag)∧(∀u δ:C_,‖u‖<rt→ ‖δ‖<ag→ ‖σ (u,δ)‖<rs∧ℓ (c.toFun (P (u,σ (u,δ))))=δ)∧(∀u v δ:C_,‖u‖<rt→ ‖v‖<rs→ ‖δ‖<ag→ℓ (c.toFun (P (u,v)))=δ→v=σ (u,δ))∧(∀ε:R_,0<ε→ε≤af→ ∃M:R_,0<M∧(∀t δ:C_,‖t‖≤a0→ ‖δ‖≤M→(t,δ)∈ball (0:C_) rt×ˢball (0:C_) ag)∧(∀δ:C_,‖δ‖≤M→euclidNormSq (c.toFun (P (0,σ (0,δ))))≤ε^2)∧(∀δ:C_,‖δ‖≤M→ ∀t:C_,‖t‖≤a0→euclidNormSq (c.toFun (P (t,σ (t,δ))))≤ε^2→ ∀s∈I1,euclidNormSq (c.toFun (P ((s:C_)*t,σ ((s:C_)*t,δ))))≤ε^2)):=by
 let A:E4 →L[C_] E4:=fderiv C_ c.toFun (ad H l);rcases jg hx hc O d1 hf with⟨α,β,ch,ab,he,bK,hi,hℓab⟩;let P:C_×C_→E4:=fun y=>ad (H+α*y.1+β*y.2) (l+β*y.1+α*y.2);have eq:P (0,0)=ad H l:=by simp[P]
 have I:D2 P:=Differentiable.comp
  (g:=fun q:C_×C_=>ad q.1 q.2)
  (f:=fun y:C_×C_=>(H+α*y.1+β*y.2,l+β*y.1+α*y.2)) ee
  ((((aV H).add (differentiable_fst.const_mul α)).add (differentiable_snd.const_mul β)).prodMk (((aV l).add (differentiable_fst.const_mul β)).add (differentiable_snd.const_mul α)))
 have gn:D3 c.toFun A (ad H l):=(hc.1.differentiableAt (c.isOpen_dom.mem_nhds O)).hasFDerivAt;let G:C_×C_→C_:=fun y=>ℓ (c.toFun (P y));have da:D0 G {y|P y∈c.dom}:=cy ℓ.toContinuousLinearMap.differentiable.differentiableOn
  (cy hc.1 I.differentiableOn fun _ h=>h) fun _ _=>aS _
 have hr:deriv (fun s=>G (0,s)) 0≠0:=by
  have h1:=f2 (eq.symm▸gn) bK;have h2:=f2 ℓ.toContinuousLinearMap.hasFDerivAt h1;have hd:=dq h2 (hasFDerivAt_prodMk_right (0:C_) (0:C_)).hasDerivAt;have hp:HasDerivAt (fun s=>G (0,s)) (ℓ (A ab)) 0:=hd.congr_deriv (by simp)
  rw[hp.deriv];exact hℓab
 rcases fj (c.isOpen_dom.preimage I.continuous) (by simpa[eq] using O) da (by simp[G,eq,d1]) hr with
  ⟨rt,rs,ag,σ,eR,hB,c0,hb,br,fv,ap,cV⟩
 let W:Set (C_×C_):=ball 0 rt×ˢball 0 ag;have bn:IsOpen W:=Metric.isOpen_ball.prod bq;have hn:((0:C_),(0:C_))∈W:=⟨av eR,av c0⟩;have cw: ∀y∈W,P (y.1,σ y)∈c.dom:=fun y hy=>hb (show ((y.1,σ y):C_×C_)∈ball (0:C_) rt×ˢball (0:C_) rs from⟨hy.1,by rw[aH,ac];exact(ap y.1 y.2 (by simpa[dist_zero_right] using hy.1)
  (by simpa[dist_zero_right] using hy.2)).1⟩)
 let F:C_×C_→E4:=fun y=>c.toFun (P (y.1,σ y));have aK:D0 F W:=cy hc.1 (cy I.differentiableOn
  (differentiable_fst.differentiableOn.prodMk br) fun _ _=>aS _) cw
 let bp:C_:=fderiv C_ σ (0,0) (1,0);let cP:E4:=A (ch+bp•ab);have cQ:cP≠0:=fun h0=>dN (by
  have ho:(1:C_)•ch+bp•ab=0:=by simpa using (iV hc O).injective (h0.trans (bm A).symm)
  exact bD.1 hi ![1,bp] (by simpa[Fin.sum_univ_two] using ho) 0)
 have e3:HasDerivAt (fun t=>F (t,0)) cP 0:=by
  have hm:HasDerivAt (fun t=>σ (t,0)) bp 0:=dq (br.differentiableAt (bn.mem_nhds hn)).hasFDerivAt
   (hasFDerivAt_prodMk_left (0:C_) (0:C_)).hasDerivAt
  have hz:=f2 (eq.symm▸gn) bK;have hq:HasDerivAt (fun t:C_=>(t,σ (t,0))) (1,bp) 0:=by simpa using ((bg (0:C_)).hasFDerivAt.prodMk hm.hasFDerivAt).hasDerivAt
  have hw:((0:C_),σ (0,0))=(0,0):=by rw[fv]
  exact(dq (hw.symm▸hz) hq).congr_deriv (by
   change A ((1:C_)•ch+bp•ab)=A (ch+bp•ab);rw[jd])
 let B:C_→E4:=fun t i=>dslope (fun w=>F (w,0) i) 0 t;have hl:D0 B (ball 0 rt):=f9 eR (cy aK
  (differentiable_id.prodMk (aV 0)).differentiableOn
  fun t ht=>⟨ht,av c0⟩)
 have hD:B 0=cP:=by
  ext i;dsimp only[B];rw[j6]
  exact(dq (Q0 (φ:=fun _:Fin (2+2)=>C_) i).hasFDerivAt e3).deriv
 have hh:F (0,0)=0:=by simp[F,fv,eq,d1]
 have e2: ∀t:C_,F (t,0)=(t^1)•B t:=fun t=>by
  ext i;have:=jh (fun w=>F (w,0) i) 0 t
  simp only[hh,d9,ck,ay] at this
  simpa[B] using this.symm
 rcases fK bn hn aK 1 (Or.inl rfl) cP cQ ⟨B,hT (aj 0 eR) fun t ht=>⟨hl.differentiableAt (Metric.isOpen_ball.mem_nhds ht),e2 t⟩,hD⟩ with
  ⟨a0,af,hj,ev,_,ha⟩
 exact⟨α,β,rt,rs,ag,a0,af,σ,P,fun _=>rfl,I,he,eR,hB,c0,hj,ev,cw,br,ap,fun u v δ hu hv d3 h=>(cV u v δ hu hv d3).1 h,fun ε hC hk=>by
  rcases ha ε hC hk with⟨M,e1,db,d2⟩;exact⟨M,e1,db,fun δ d3=>(d2 δ d3).1,fun δ d3 t ht hA s hs=>((d2 δ d3).2.2 t ht hA s hs).2⟩⟩
private lemma iD{B l α β:C_}{rt rs cw ag af ab ε:R_}{δ:C_}{c:V1 E4 (2+2)}{ℓ:E4 →ₗ[C_] C_}{P:C_×C_→E4}{σ:C_×C_→C_} (M: ∀y,P y=ad (B+α*y.1+β*y.2) (l+β*y.1+α*y.2)) (bp:α=1∧β=0∨α=0∧β=1) (c0:0<ε) (cP:ε<af) (a0: ‖δ‖<cw) (G: ∀z,‖z‖<af→z∈c.cod∧ ‖c.invFun z-ad B l‖<ab) (aK: ∀t s:C_,‖ad t s-ad B l‖<ab→ ‖(t,s)-(B,l)‖<min (min ag rt) rs) (I: ∀u v δ:C_,‖u‖<rt→ ‖v‖<rs→ ‖δ‖<cw→ℓ (c.toFun (P (u,v)))=δ→v=σ (u,δ)) (q:E4) (hq:q∈ah∩c.dom) (cQ:euclidNormSq (c.toFun q)≤ε^2) (hqℓ:ℓ (c.toFun q)=δ): ∃u:C_,‖u‖≤ag∧P (u,σ (u,δ))=q:=by
 rcases hq.1 with⟨t,s,H⟩;have cV: ‖ad t s-ad B l‖<ab:=by
  have h2:=(G _ (bc (ja c0.le cQ) cP)).2;rwa[c.left_inv q hq.2,H] at h2
 rcases i_ (aK t s cV) with⟨ch,bK⟩;obtain ⟨u,v,O,ap,bn⟩: ∃u v:C_,P (u,v)=ad t s∧ ‖u‖<min ag rt∧ ‖v‖<rs:=by
  rcases bp with⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact⟨t-B,s-l,by rw[M];simp,aZ ch (az _ _),aZ bK (aL _ _)⟩
  · exact⟨s-l,t-B,by rw[M];simp,aZ bK (az _ _),aZ ch (aL _ _)⟩
 have br:v=σ (u,δ):=I u v δ (aZ ap (aL _ _)) bn a0
  (by rw[O,←H];exact hqℓ)
 exact⟨u,(aZ ap (az _ _)).le,by rw[←br,O,←H]⟩
private lemma jk(G B:C_) (d2: ¬(G=0∧B=0)) (c:V1 E4 (2+2)) (hc:(ae (2+2)).isHolChart c) (H:ad G B∈c.dom) (M:c.toFun (ad G B)=0) (ℓ:E4 →ₗ[C_] C_) (c0: ∀T,Vg (c.toFun '' (ah∩c.dom)) 2 T→ ∃v∈T,ℓ v≠0): ∃ε₀:R_,0<ε₀∧ ∀ε:R_,0<ε→ε≤ε₀→ ∃δ₀:R_,0<δ₀∧ ∀δ:C_,0< ‖δ‖→ ‖δ‖≤δ₀→eulerIntegral {q|q∈ah∩c.dom∧euclidNormSq (c.toFun q)≤ε^2∧ℓ (c.toFun q)=δ} (ah.indicator fun _=>(1:ℤ))=(ah.indicator fun _=>(1:ℤ)) (ad G B):=by
 rcases iC G B d2 c hc H M ℓ c0 with
  ⟨α,β,rt,rs,ηG,r₁,ε₁,σ,P,hP_eq,hP_diff,hαβ,hrt,hrs,hηG,hr₁,hε₁,hW_dom,hσ_d,hσ_sol,hσ_uniq,hlink⟩
 rcases di (p₀:=(G,B)) rfl _ (cW (cW hr₁ hrt) hrs) with
  ⟨eq,cw,bp⟩
 rcases gV c (hc.2.continuousOn.continuousAt (c.isOpen_cod.mem_nhds (M▸c.mapsTo H))) (M▸c.mapsTo H) (by rw[←M,c.left_inv _ H]) cw with⟨da,O,I⟩
 refine⟨min ε₁ (da/2),cW hε₁ (dn O),fun ε d1 bn=>?_⟩
 rcases hlink ε d1 (bn.trans (az _ _)) with⟨a0,bK,ap,cQ,cP⟩;refine⟨min a0 (ηG/2),cW bK (dn hηG),fun δ _ af=>?_⟩
 have l: ‖δ‖≤a0:=af.trans (az _ _);have ab: ‖δ‖<ηG:=bc (af.trans (aL _ _)) (cH hηG);let K:C_→E4:=fun t=>P (t,σ (t,δ));have ag: ∀t:C_,‖t‖≤r₁→(t,δ)∈ball (0:C_) rt×ˢball (0:C_) ηG:=fun t ht=>ap t δ ht l;have cV:D6 (fun t:C_=>σ (t,δ)) (closedBall 0 r₁):=ContinuousOn.comp (g:=σ) (f:=fun t:C_=>(t,δ)) hσ_d.continuousOn
  (continuousOn_id.prodMk continuousOn_const)
  fun w hw=>ag w (by simpa[dist_zero_right] using hw)
 have aK:D6 K (closedBall 0 r₁):=Continuous.comp_continuousOn (g:=P) (f:=fun t:C_=>(t,σ (t,δ)))
  hP_diff.continuous (continuousOn_id.prodMk cV)
 let F:C_×C_→E4:=fun y=>c.toFun (P (y.1,σ y));rcases is (F:=F) (K:=K) c ℓ aK (fun t ht=>hW_dom (t,δ) (ag t ht)) (fun t _=>by dsimp only[K];rw[hP_eq];exact⟨_,_,rfl⟩) (fun _ _=>rfl) (fun t ht=>(hσ_sol t δ (by simpa[dist_zero_right] using (ag t ht).1) ab).2)
  (fun ev d3 _ _ h=>by
   dsimp only[K] at h;rw[hP_eq,hP_eq] at h
   have ch:=Prod.mk.inj (fT h);rcases hαβ with⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · simpa using ch.1
   · simpa using ch.2)
  (iD hP_eq hαβ d1 (bc (bn.trans (aL _ _)) (cH O)) ab I bp hσ_uniq) with⟨br⟩
 have db:eulerChar {q:E4|q∈ah∩c.dom∧euclidNormSq (c.toFun q)≤ε^2∧ℓ (c.toFun q)=δ}=1:=(ej br.symm).trans
  (fn hr₁.le (cQ δ l) (cP δ l))
 rw[dP _ (ah.indicator fun _=>(1:ℤ)) 1 (fun q hq=>dJ hq.1.1 _),db,b3]
 exact(dJ (⟨G,B,rfl⟩:ad G B∈ah) (fun _=>(1:ℤ))).symm
private lemma iX (c:V1 E4 (2+2)) (hc:(ae (2+2)).isHolChart c) (M:ad 0 0∈c.dom) (a0:c.toFun (ad 0 0)=0) (ℓ:E4 →ₗ[C_] C_) (af: ∀T,Vg (c.toFun '' (ah∩c.dom)) 2 T→ ∃v∈T,ℓ v≠0):ℓ (fderiv C_ c.toFun (ad 0 0) ![0,0,0,2])≠0:=by
 let A:E4 →L[C_] E4:=fderiv C_ c.toFun (ad 0 0);have B:=ir hc M a0 af;have l:=ia;obtain ⟨u,v,H,hℓ_uv⟩: ∃u v:C_,(u≠0∨v≠0)∧ℓ (A ![u,0,v,0])=0:=by
  let u:C_:=if ℓ (A ![1,0,0,0])=0 then 1 else -ℓ (A ![0,0,1,0]);let v:C_:=if ℓ (A ![1,0,0,0])=0 then 0 else ℓ (A ![1,0,0,0]);refine⟨u,v,?_,?_⟩
  · by_cases h:ℓ (A ![1,0,0,0])=0
    · left;simp[u,if_pos h]
    · right;simp[v,if_neg h,h]
  · have O:(![u,0,v,0]:E4)=u• ![1,0,0,0]+v• ![0,0,1,0]:=by ext i;fin_cases i<;>simp
    rw[O,aC,aO,aO,aC,aO,aO,ay,ay]
    by_cases h:ℓ (A ![1,0,0,0])=0
    · simp[u,v,if_pos h,h]
    · simp only[u,v,aY h];ring
 let tn:ℕ→C_:=fun n=>(u/2)*((n+1:ℕ):C_)⁻¹;let sn:ℕ→C_:=fun n=>(-v/3)*((n+1:ℕ):C_)⁻¹;have I: ∀n,tn n≠0∨sn n≠0:=fun n=>by
  have hi:((n+1:ℕ):C_)⁻¹≠0:=ix (dc.2 (cg n));rcases H with hu|hv
  · left;exact bE (div_ne_zero hu bL) hi
  · right;exact bE (div_ne_zero (neg_ne_zero.2 hv) (by norm_num)) hi
 let bn:ℕ→Fin 2→E4:=fun n=> ![((n+1:ℕ):C_)• ![2*tn n,3*(tn n)^2,-3*sn n,0],![0,0,-3*tn n,2]];let b₀:Fin 2→E4:= ![![u,0,v,0],![0,0,0,2]];have ab: ∀n,(span C_ (Set.range (bn n)):Set E4)=holTangentSet ah (ad (tn n) (sn n)):=fun n=>by
  rw[(bo (I n)).2]
  congr 1
  refine dM (fd.2 ?_) (fd.2 ?_)
  · rintro _ ⟨j,rfl⟩;fin_cases j
    · exact gq _ _ (bt (Set.mem_insert _ _))
    · exact bt (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · intro x hx;rcases hx with rfl|rfl
    · have:(![2*tn n,3*(tn n)^2,-3*sn n,0]:E4)=((n+1:ℕ):C_)⁻¹•bn n 0:=by
       have bK:((n+1:ℕ):C_)≠0:=dc.2 (cg n);ext k;fin_cases k<;>(dsimp[bn,tn,sn];field_simp[bK])
      rw[this];exact gq _ _ (bt ⟨0,rfl⟩)
    · exact bt ⟨1,rfl⟩
 have ch:Tendsto (fun n=>ad (tn n) (sn n))
  atTop (nhds (ad 0 0)):=by
  have ag:Tendsto tn atTop (nhds 0):=by simpa[tn] using tendsto_const_nhds.mul l
  have aK:Tendsto sn atTop (nhds 0):=by simpa[sn] using tendsto_const_nhds.mul l
  rw[aT];intro i;fin_cases i
  · simpa[ad] using ag.pow 2
  · simpa[ad] using ag.pow 3
  · simpa[ad] using (ag.const_mul (-3:C_)).mul aK
  · simpa[ad] using aK.const_mul (2:C_)
 have br: ∀j:Fin 2,Tendsto (fun n=>bn n j) atTop (nhds (b₀ j)):=by
  intro j;rw[aT];intro i;have G: ∀n:ℕ,((n+1:ℕ):C_)≠0:=fun n=>dc.2 (cg n);fin_cases j
  · fin_cases i
    · refine a6.congr fun n=>?_
      change u=((n+1:ℕ):C_)*(2*tn n);dsimp only[tn];have:=G n;field_simp
    · have ap:Tendsto (fun n:ℕ=>(3*(u/2)^2)*((n+1:ℕ):C_)⁻¹) atTop (nhds (b₀ 0 1)):=by simpa[b₀] using l.const_mul (3*(u/2)^2)
      refine ap.congr fun n=>?_
      change (3*(u/2)^2)*((n+1:ℕ):C_)⁻¹=((n+1:ℕ):C_)*(3*tn n^2);dsimp only[tn];have:=G n;field_simp
    · refine a6.congr fun n=>?_
      change v=((n+1:ℕ):C_)*(-3*sn n);dsimp only[sn];have:=G n;field_simp
    · simp[bn,b₀]
  · fin_cases i
    · simp[bn,b₀]
    · simp[bn,b₀]
    · change Tendsto (fun n=> -3*tn n) atTop (nhds 0);simpa[tn] using (l.const_mul (u/2)).const_mul (-3:C_)
    · exact a6
 have bp:LinearIndependent C_ b₀:=by
  rw[bD];intro g hg;have h3:g 1=0:=by
   have:=Jy (· 3) hg
   simp only[al,b₀,Fin.isValue,ce,bf,aU,a8,Matrix.cons_val,ay,bh,fh,d9] at this
   exact(ca.1 this).resolve_right bL
  have h0:g 0=0:=by
   rcases H with hu|hv
   · have:=Jy (· 0) hg
     simp[Fin.sum_univ_two,b₀,h3,hu] at this;exact this
   · have:=Jy (· 2) hg
     simp[Fin.sum_univ_two,b₀,h3,hv] at this;exact this
  intro j;fin_cases j
  · exact h0
  · exact h3
 rcases B tn sn bn b₀ I ab ch br bp with⟨j,hj⟩;fin_cases j
 · exact absurd hℓ_uv hj
 · exact hj
private lemma ib (c:V1 E4 (2+2)) (hc:(ae (2+2)).isHolChart c) (af:ad 0 0∈c.dom) (cP:c.toFun (ad 0 0)=0) {rt da:R_} (br:0<rt) (ch:0<da) {σ:C_×C_→C_} (c0:D0 σ (ball 0 rt×ˢball 0 da)) (cw:σ (0,0)=0) (bK:deriv (fun t=>σ (t,0)) 0=0) {F:C_×C_→E4} (bn: ∀x,F x=c.toFun (ad x.1 (σ x))) (bp:D0 F (ball 0 rt×ˢball 0 da)): ∃cQ:E4,cQ≠0∧ ∃B:C_→E4,B 0=cQ∧ ∀ᶠ t in nhds (0:C_),D1 B t∧F (t,0)=(t^2)•B t:=by
 have M:ad 0 0=0:=by ext i;fin_cases i<;>simp[ad]
 let A:E4 →L[C_] E4:=fderiv C_ c.toFun (ad 0 0);let H:C_→C_:=fun t=>σ (t,0);have ap:D0 H (ball 0 rt):=cy c0 (differentiable_id.prodMk (aV 0)).differentiableOn
  fun t ht=>⟨ht,av ch⟩
 let G:C_→C_:=dslope H 0;have aK:D0 G (ball 0 rt):=(co (aj 0 br)).2 ap;have a0:G 0=0:=by dsimp only[G];rw[j6];exact bK
 let l:C_→C_:=dslope G 0;have I:ContinuousAt l 0:=((co (aj 0 br)).2 aK).continuousOn.continuousAt
  (aj 0 br)
 have O: ∀t:C_,H t=t^2*l t:=fun t=>by
  have h1:=jh H 0 t;have h2:=jh G 0 t;simp only[H,cw,a0,ck,ay] at h1 h2
  change σ (t,0)=t^2*l t;rw[←h1];change t*G t=t^2*l t;rw[←h2];ring
 let ab:C_→E4:=fun t=> ![1,t,-3*t*l t,2*l t];have d2:ContinuousAt ab 0:=continuousAt_pi.2 fun i=>by
  fin_cases i
  · exact continuousAt_const
  · exact kr
  · exact(continuousAt_const.mul kr).mul I
  · exact continuousAt_const.mul I
 have d3:ab 0= ![1,0,0,2*l 0]:=by ext i;fin_cases i<;>simp[ab]
 have ag:A (ab 0)≠0:=fun h0=>(iI C_) (by
  have:=(iV hc af).injective (h0.trans (bm A).symm)
  rw[d3] at this;simpa using Jy (· 0) this)
 have cV: ∀t:C_,F (t,0)=c.toFun ((t^2)•ab t):=fun t=>by rw[bn];congr 1;ext i;fin_cases i<;>simp[ad,ab,show σ (t,0)=_ from O t]<;>ring
 have db:D3 c.toFun A 0:=M▸(hc.1.differentiableAt (c.isOpen_dom.mem_nhds af)).hasFDerivAt;have d1:=(jt db (M▸cP) d2).congr
  fun t=>by rw[←cV t]
 exact⟨A (ab 0),ag,ju br (cy bp (differentiable_id.prodMk (aV 0)).differentiableOn fun t ht=>⟨ht,av ch⟩) (by simp[bn,cw,cP]) d1⟩
private lemma it (c:V1 E4 (2+2)) (hc:(ae (2+2)).isHolChart c) (B:ad 0 0∈c.dom) (bp:c.toFun (ad 0 0)=0) (ℓ:E4 →ₗ[C_] C_) (cw: ∀T,Vg (c.toFun '' (ah∩c.dom)) 2 T→ ∃v∈T,ℓ v≠0): ∃(rt rs I:R_) (σ:C_×C_→C_),0<rt∧0<rs∧0<I∧(∀x∈ball (0:C_) rt×ˢball (0:C_) I,ad x.1 (σ x)∈c.dom)∧D0 σ (ball 0 rt×ˢball 0 I)∧σ (0,0)=0∧deriv (fun t=>σ (t,0)) 0=0∧(∀t δ:C_,‖t‖<rt→ ‖δ‖<I→ ‖σ (t,δ)‖<rs∧ℓ (c.toFun (ad t (σ (t,δ))))=δ)∧(∀t s δ:C_,‖t‖<rt→ ‖s‖<rs→ ‖δ‖<I→ℓ (c.toFun (ad t s))=δ→ s=σ (t,δ)):=by
 let A:E4 →L[C_] E4:=fderiv C_ c.toFun (ad 0 0);have hℓ_e3:ℓ (A ![0,0,0,2])≠0:=iX c hc B bp ℓ cw;let G:C_×C_→C_:=fun x=>ℓ (c.toFun (ad x.1 x.2));have ap:D0 G {x|ad x.1 x.2∈c.dom}:=cy ℓ.toContinuousLinearMap.differentiable.differentiableOn
  (cy hc.1 ee.differentiableOn fun _ h=>h) fun _ _=>aS _
 have O:D3 G
  (ℓ.toContinuousLinearMap.comp (A.comp (Q3.smulRight ![0,0,0,2]))) (0,0):=by
  have cQ:D3 (fun x:C_×C_=>ad x.1 x.2)
   (Q3.smulRight ![0,0,0,2]) (0,0):=(fq 0 0).congr_fderiv (aw fun _=>by
   ext i;fin_cases i<;>simp)
  exact f2 ℓ.toContinuousLinearMap.hasFDerivAt (f2 (hc.1.differentiableAt (c.isOpen_dom.mem_nhds B)).hasFDerivAt cQ)
 have cV:deriv (fun s=>G (0,s)) 0≠0:=by
  have hd:HasDerivAt (fun s=>G (0,s)) (ℓ (A ![0,0,0,2])) 0:=(dq O
   (hasFDerivAt_prodMk_right (0:C_) (0:C_)).hasDerivAt).congr_deriv (by simp)
  rw[hd.deriv];exact hℓ_e3
 rcases fj (c.isOpen_dom.preimage ee.continuous) B ap (by simp[G,bp]) cV with
  ⟨rt,rs,I,σ,bK,db,ag,ch,aK,bn,l,af⟩
 have a0:deriv (fun t=>σ (t,0)) 0=0:=by
  have H:=dq
   (aK.differentiableAt ((Metric.isOpen_ball.prod bq).mem_nhds ⟨av bK,av ag⟩)).hasFDerivAt
   (hasFDerivAt_prodMk_left (0:C_) (0:C_)).hasDerivAt
  let M:C_:=deriv (fun t=>σ (t,0)) 0;have br:HasDerivAt (fun t=>σ (t,0)) M 0:=by change HasDerivAt _ (deriv _ 0) 0;rw[H.deriv];exact H
  have h1:HasDerivAt (fun t:C_=>(t,σ (t,0))) ((1:C_),M) 0:=by simpa using ((b0 (0:C_)).prodMk br.hasFDerivAt).hasDerivAt
  have c0:((0:C_),σ (0,0))=(0,0):=by rw[bn]
  have ab:=(dq (c0.symm▸O) h1).congr_deriv (by
   change ℓ (A (M• ![0,0,0,2]))=M*ℓ (A ![0,0,0,2])
   rw[aO,aO,ay])
  have cP:(fun t=>G (t,σ (t,0))) =ᶠ[nhds 0] fun _=>0:=by
   filter_upwards[aj (0:C_) bK] with t ht
   exact(l t 0 (by simpa[dist_zero_right] using ht) (by simp[ag])).2
  exact(ca.1 ((ab.congr_of_eventuallyEq cP.symm).unique (cz (0:C_) 0))).resolve_right hℓ_e3
 refine⟨rt,rs,I,σ,bK,db,ag,fun x hx=>ch (show ((x.1,σ x):C_×C_)∈ball (0:C_) rt×ˢball (0:C_) rs from⟨hx.1,by rw[aH,ac];exact(l x.1 x.2 (by simpa[dist_zero_right] using hx.1)
  (by simpa[dist_zero_right] using hx.2)).1⟩),aK,bn,a0,l,fun t s δ ht hs da h=>(af t s δ ht hs da).1 h⟩
private lemma jl (c:V1 E4 (2+2)) (hc:(ae (2+2)).isHolChart c) (G:ad 0 0∈c.dom) (I:c.toFun (ad 0 0)=0) (ℓ:E4 →ₗ[C_] C_) (he: ∀T,Vg (c.toFun '' (ah∩c.dom)) 2 T→ ∃v∈T,ℓ v≠0): ∃ε₀:R_,0<ε₀∧ ∀ε:R_,0<ε→ε≤ε₀→ ∃δ₀:R_,0<δ₀∧ ∀δ:C_,0< ‖δ‖→ ‖δ‖≤δ₀→(ah.indicator fun _=>(1:ℤ)) (ad 0 0)=eulerIntegral {q|q∈ah∩c.dom∧euclidNormSq (c.toFun q)≤ε^2∧ℓ (c.toFun q)=δ} (ah.indicator fun _=>(1:ℤ)):=by
 have M:ad 0 0=0:=by ext i;fin_cases i<;>simp[ad]
 rcases it c hc G I ℓ he with
  ⟨rt,rs,hf,σ,e3,hv,ag,a0,af,hi,eR,ch,bK⟩
 let W:Set (C_×C_):=ball 0 rt×ˢball 0 hf;let F:C_×C_→E4:=fun x=>c.toFun (ad x.1 (σ x));have O:D0 F W:=cy hc.1 (cy ee.differentiableOn
  (differentiable_fst.differentiableOn.prodMk af) fun _ _=>aS _) a0
 rcases ib c hc G I e3 ag af hi eR (fun _=>rfl) O with⟨ho,br,B,hx,hj⟩;rcases fK (Metric.isOpen_ball.prod bq) ⟨av e3,av ag⟩ O 2 (Or.inr rfl) ho br ⟨B,hj,hx⟩ with⟨bp,ha,d1,d3,_,fv⟩;rcases di (p₀:=((0:C_),(0:C_))) rfl _ (cW (cW d1 e3) hv) with⟨hl,e2,eq⟩;rcases gV c (hc.2.continuousOn.continuousAt (c.isOpen_cod.mem_nhds (I▸c.mapsTo G))) (I▸c.mapsTo G) (by rw[←I,c.left_inv _ G,M]) e2 with
  ⟨db,ap,H⟩
 refine⟨min ha (db/2),cW d3 (dn ap),fun ε hn d2=>?_⟩
 rcases fv ε hn (d2.trans (az _ _)) with⟨da,e1,cQ,cV⟩;refine⟨min da (hf/2),cW e1 (dn ag),fun δ _ bn=>?_⟩
 have l: ‖δ‖≤da:=bn.trans (az _ _);have aK: ‖δ‖<hf:=bc (bn.trans (aL _ _)) (cH ag);let K:C_→E4:=fun t=>ad t (σ (t,δ));have cw: ∀t:C_,‖t‖≤bp→(t,δ)∈W:=fun t ht=>cQ t δ ht l;have hb:D6 (fun t:C_=>σ (t,δ)) (closedBall 0 bp):=ContinuousOn.comp (g:=σ) (f:=fun t:C_=>(t,δ)) af.continuousOn
  (continuousOn_id.prodMk continuousOn_const)
  fun w hw=>cw w (by simpa[dist_zero_right] using hw)
 have cP:D6 K (closedBall 0 bp):=Continuous.comp_continuousOn (g:=fun q:C_×C_=>ad q.1 q.2)
  (f:=fun t:C_=>(t,σ (t,δ))) ee.continuous (continuousOn_id.prodMk hb)
 rcases is (F:=F) (K:=K) c ℓ cP (fun t ht=>a0 (t,δ) (cw t ht)) (fun _ _=>⟨_,_,rfl⟩) (fun _ _=>rfl) (fun t ht=>(ch t δ (by simpa[dist_zero_right] using (cw t ht).1) aK).2)
  (fun _ _ _ _ h=>(Prod.mk.inj (fT h)).1)
  (fun q hq hqsq hqℓ=>by
   rcases hq.1 with⟨t,s,ab⟩;have hp: ‖c.toFun q‖<db:=bc (ja hn.le hqsq)
    (bc (d2.trans (aL _ _)) (cH ap))
   have hr: ‖ad t s-ad 0 0‖<hl:=by have h2:=(H _ hp).2;rwa[c.left_inv q hq.2,ab,←M] at h2
   rcases i_ (eq t s hr) with⟨hm,hk⟩
   rw[ck] at hm hk
   have c0: ‖t‖<min bp rt:=aZ hm (az _ _);have hd: ‖s‖<rs:=aZ hk (aL _ _);have gn:s=σ (t,δ):=bK t s δ (aZ c0 (aL _ _)) hd aK
    (by rw[←ab];exact hqℓ)
   exact⟨t,(aZ c0 (az _ _)).le,
    by dsimp only[K];rw[←gn,←ab]⟩) with⟨ev⟩
 have hh:eulerChar {q:E4|q∈ah∩c.dom∧euclidNormSq (c.toFun q)≤ε^2∧ℓ (c.toFun q)=δ}=1:=(ej ev.symm).trans
  (fn d1.le (cV δ l).1 fun t ht hu s hs=>((cV δ l).2.2 t ht hu s hs).2)
 rw[dP _ (ah.indicator fun _=>(1:ℤ)) 1 (fun q hq=>dJ hq.1.1 _),hh,b3]
 exact dJ (⟨0,0,rfl⟩:ad 0 0∈ah) (fun _=>(1:ℤ))
private lemma dA:IsEulerObstructionFun (ae (2+2)) ah 2 (ah.indicator fun _=>(1:ℤ)):=by
 refine⟨jD ⟨ah,.of_zariskiClosed er,rfl⟩,fun p hp=>jP hp _,fun p hp=>dJ hp.1 _,?_⟩
 intro p c hp hc hp_dom hcp0 ℓ hNash;rcases hp with⟨H,G,rfl⟩;by_cases ab:H=0∧G=0
 · rcases ab with⟨rfl,rfl⟩;exact jl c hc hp_dom hcp0 ℓ hNash
 · rcases jk H G ab c hc hp_dom hcp0 ℓ hNash with⟨ε₀,l,ag⟩;refine⟨ε₀,l,fun ε ap O=>?_⟩
   rcases ag ε ap O with⟨δ₀,B,M⟩;exact⟨δ₀,B,fun δ af I=>(M δ af I).symm⟩
private lemma jz:(zeroSectionRes aa (macphersonT (ae (2+2)) (single ⟨ah,⟨2,aB.1⟩⟩ 1))).1 0=1:=by
 let kt:CF (ae (2+2)):=⟨ah.indicator fun _=>1,dA.1⟩;have hk: ∃e:CF (ae (2+2)),∃d:ℕ,Vc (ae (2+2)) ah d∧IsEulerObstructionFun (ae (2+2)) ah d e.1:=⟨kt,2,aB.1,dA⟩;have ap:(eulerObstructionCF (ae (2+2)) ah).1 0=1:=by
  simp only[eulerObstructionCF,cs hk]
  rcases fx hk with⟨d,hI,hh⟩;have kv:d=2:=by
   rcases hI.2.2.2.2.1 with⟨q,hq⟩
   rw[aQ] at hq
   by_cases hV:q≠0
   · have ku:Vb ah 2 q:=aQ.1 (bO.symm▸⟨hq.2.1,hV⟩);exact fk hq ku
   · have hA:q=0:=au.1 hV;subst hA;rcases bb.1 (fD hq) with⟨ρ,cw,d3⟩;obtain ⟨N,hN⟩:=h7 (2/ρ);let q':=ad 0 ((N+1:ℕ):C_)⁻¹;have hF:q'≠0:=fun h0=>bE bL (ix (dc.2 (cg N)))
      (Jy (· 3) h0)
     have hz:dist q' 0<ρ:=by
      rw[ac,gg cw];intro i;fin_cases i
      · simp[q',ad,cw]
      · simp[q',ad,cw]
      · simp[q',ad,cw]
      · change ‖(2:C_)*((N+1:ℕ):C_)⁻¹‖<ρ
        rw[ff,gw,Complex.norm_ofNat,el,show (2:R_)*((N+1:ℕ):R_)⁻¹=2/(N+1:ℕ) from div_eq_mul_inv _ _,gy (by positivity)]
        have:=(gy cw).1 hN
        have kw:(N:R_)<(N+1:ℕ):=by exact_mod_cast Nat.lt_succ_self N
        nlinarith
     exact fk (d3 hz ⟨0,_,rfl⟩) (aQ.1 (bO.symm▸⟨⟨0,_,rfl⟩,hF⟩))
  subst kv;let c0:=cb (2+2);have hB:(ae (2+2)).isHolChart c0:=cY (2+2) 0;have e3:c0.toFun=id:=funext fun z=>ck z;have hH:c0.toFun '' (ah∩c0.dom)=ah:=by simp[c0,cb,aD]
  let ℓ3:E4 →ₗ[C_] C_:=LinearMap.proj 3;have bn: ∀E,Vg (c0.toFun '' (ah∩c0.dom)) 2 E→ ∃v∈E,ℓ3 v≠0:=by
   rw[hH]
   rintro E ⟨z,b,b₀,hzb,hzt,hbt,hb₀_li,rfl⟩;have eR: ∀n,∃t s:C_,(t≠0∨s≠0)∧z n=ad t s:=fun n=>by
    have hf:z n∈ah\{0}:=bO▸aQ.2 (hzb n).1;have hW:z n≠0:=hf.2;rcases hf.1 with⟨t,s,h4⟩;have he:z n=ad t s:=h4;refine⟨t,s,?_,he⟩
    by_contra h;rw[jI] at h
    exact hW (he.trans (by
     rw[au.1 h.1,au.1 h.2]
     ext i;fin_cases i<;>simp[ad]))
   choose tn sn hx a0 using eR;have ho:Tendsto tn atTop (nhds 0):=by
    rw[Metric.tendsto_atTop];intro ε fv;rcases di (p₀:=((0:C_),(0:C_))) rfl ε fv with⟨η,h3,hP⟩;have i0:ad 0 0=0:=by ext i;fin_cases i<;>simp[ad]
    rcases dF.1 (g8.1 hzt η h3) with⟨N,hN⟩;refine⟨N,fun n hn=>?_⟩
    have hd:=hN n hn
    rw[a0 n,bj,←i0] at hd
    have hi:max ‖tn n-0‖ ‖sn n-0‖<ε:=hP (tn n) (sn n) hd;simpa using bc (dO ‖tn n-0‖ ‖sn n-0‖) hi
   let wn:ℕ→E4:=fun n=> ![0,0,-3*tn n,2];have db: ∀n,wn n∈span C_ (Set.range (b n)):=fun n=>by
    rw[←SetLike.mem_coe,(hzb n).2,a0 n,(bo (hx n)).2]
    exact bt (Set.mem_insert_of_mem _ (Set.mem_singleton _))
   have ab:Tendsto wn atTop (nhds (![0,0,0,2]:E4)):=by
    rw[aT];intro i;fin_cases i
    · exact a6
    · exact a6
    · simpa[wn] using (a6 (x:=(-3:C_))).mul ho
    · exact a6
   have ch:(![0,0,0,2]:E4)∈span C_ (Set.range b₀):=by
    have aK: ∃l B:Fin (2+2),b₀ 0 l*b₀ 1 B-b₀ 1 l*b₀ 0 B≠0:=by
     by_contra hQ;have hs: ∀l B,b₀ 0 l*b₀ 1 B-b₀ 1 l*b₀ 0 B=0:=fun l B=>au.1 fun h=>hQ ⟨l,B,h⟩;have ev:b₀ 0≠0:=hb₀_li.ne_zero 0;have hu: ∃l,b₀ 0 l≠0:=by by_contra h;apply ev;ext i;exact au.1 fun hi=>h ⟨i,hi⟩
     rcases hu with⟨l,ht⟩;have hM:(-b₀ 1 l)•b₀ 0+(b₀ 0 l)•b₀ 1=0:=by
      ext B;simp only[ce,bf,ay,d9]
      linear_combination hs l B
     exact ht (bD.1 hb₀_li ![-b₀ 1 l,b₀ 0 l] (by simpa[Fin.sum_univ_two] using hM) 1)
    rcases aK with⟨l,B,G⟩;have hr: ∀n,∃cV br:C_,wn n=cV•b n 0+br•b n 1:=fun n=>by
     have hR:Set.range (b n)={b n 0,b n 1}:=by
      ext x;constructor
      · rintro⟨j,rfl⟩;fin_cases j;exact Or.inl rfl;exact Or.inr rfl
      · rintro(rfl|rfl);exact⟨0,rfl⟩;exact⟨1,rfl⟩
     have hU:wn n∈span C_ ({b n 0,b n 1}:Set E4):=by rw[←hR];exact db n
     rcases Submodule.mem_span_pair.1 hU with⟨c₁,c₂,hc⟩;exact⟨c₁,c₂,hc.symm⟩
    choose cV br M using hr;let d2:ℕ→C_:=fun n=>b n 0 l*b n 1 B-b n 1 l*b n 0 B;have H:Tendsto d2 atTop
     (nhds (b₀ 0 l*b₀ 1 B-b₀ 1 l*b₀ 0 B)):=(((aT.1 (hbt 0) l).mul (aT.1 (hbt 1) B)).sub
     ((aT.1 (hbt 1) l).mul (aT.1 (hbt 0) B)))
    let hj:C_:=((![0,0,0,2]:E4) l*b₀ 1 B-(![0,0,0,2]:E4) B*b₀ 1 l)/(b₀ 0 l*b₀ 1 B-b₀ 1 l*b₀ 0 B);let hw:C_:=(b₀ 0 l*(![0,0,0,2]:E4) B-b₀ 0 B*(![0,0,0,2]:E4) l)/(b₀ 0 l*b₀ 1 B-b₀ 1 l*b₀ 0 B);have eq:Tendsto cV atTop (nhds hj):=by
     have bK:=(((aT.1 ab l).mul (aT.1 (hbt 1) B)).sub
      ((aT.1 ab B).mul (aT.1 (hbt 1) l))).div H G
     refine bK.congr' ?_
     filter_upwards[H.eventually_ne G] with n hl
     dsimp only[Pi.div_apply];rw[gr hl]
     have e1:=Jy (· l) (M n);have e2:=Jy (· B) (M n);simp only[ce,bf,ay] at e1 e2
     rw[e1,e2];dsimp[d2];ring
    have da:Tendsto br atTop (nhds hw):=by
     have bK:=(((aT.1 (hbt 0) l).mul (aT.1 ab B)).sub
      ((aT.1 (hbt 0) B).mul (aT.1 ab l))).div H G
     refine bK.congr' ?_
     filter_upwards[H.eventually_ne G] with n hl
     dsimp only[Pi.div_apply];rw[gr hl]
     have e1:=Jy (· l) (M n);have e2:=Jy (· B) (M n);simp only[ce,bf,ay] at e1 e2
     rw[e1,e2];dsimp[d2];ring
    have hG:=((eq.smul (hbt 0)).add (da.smul (hbt 1))).congr
     fun n=>(M n).symm
    rw[cm ab hG]
    exact kj _ (gq _ _ (bt ⟨0,rfl⟩)) (gq _ _ (bt ⟨1,rfl⟩))
   exact⟨![0,0,0,2],ch,bL⟩
  have ag:(0:E4)∈ah:=⟨0,0,by ext i;fin_cases i<;>simp[ad]⟩
  rcases hh.2.2.2 0 c0 ag hB (aS 0) (ck 0) ℓ3 bn with
   ⟨gn,d1,ha⟩
  rcases dA.2.2.2 0 c0 ag hB (aS 0) (ck 0) ℓ3 bn with⟨ε₀,hb,hm⟩;let ε:=min ε₀ gn;have fv:0<ε:=cW hb d1;rcases ha ε fv (aL _ _) with⟨bp,I,hL⟩;rcases hm ε fv (az _ _) with⟨δ₀,af,h2⟩;let δ:C_:=((min δ₀ bp:R_):C_);have O:0< ‖δ‖:=by simp[δ,abs_of_pos (lt_min af I),lt_min af I]
  have cQ: ‖δ‖=min δ₀ bp:=by simp[δ,abs_of_pos (lt_min af I)]
  have hC:=hL δ O (cQ.le.trans (aL _ _));have hD:=h2 δ O (cQ.le.trans (az _ _));have hp: ∀q∈{q:E4|q∈ah∩c0.dom∧euclidNormSq (c0.toFun q)≤ε^2∧ℓ3 (c0.toFun q)=δ},(Classical.choose hk).1 q=1:=fun q hq=>by
   have hy:q≠0:=fun h0=>(dy.1 O) (by
    have:=hq.2.2;simp[e3,ℓ3,h0] at this;exact this.symm)
   exact hh.2.2.1 q (bO.symm▸⟨hq.1.1,hy⟩)
  have hv: ∀q∈{q:E4|q∈ah∩c0.dom∧euclidNormSq (c0.toFun q)≤ε^2∧ℓ3 (c0.toFun q)=δ},(ah.indicator fun _=>(1:ℤ)) q=1:=fun q hq=>dJ hq.1.1 _
  rw[dP _ _ 1 hp] at hC
  rw[dP _ _ 1 hv,dJ ag _] at hD
  exact hC.trans hD.symm
 change (macphersonT (ae (2+2)) (single ⟨ah,⟨2,aB.1⟩⟩ 1)).1 (aa.zeroSec 0)=1;have h1:aa.zeroSec 0=0:=by ext i;fin_cases i<;>simp[aa,cotPair,addCases]
 have cP:macphersonT (ae (2+2))
  (single ⟨ah,⟨2,aB.1⟩⟩ 1)=eulerObstructionCF (ae (2+2)) ah:=by
  simp[macphersonT]
 rw[h1,cP];exact ap
private lemma e9{W:Set E2}(hW:IsOpen W) (H:(0:E2)∈W) {g:E2→C_} (hg:D0 g W) (v:E2):fderiv C_ (diffGraphMap g) 0 v=cotPair v (fun i=>fderiv C_ (fderiv C_ g) 0 v (Pi.single i 1)):=by
 have l:D0 (fderiv C_ g) W:=eo hW hg;let Ldg:Fin (2+2)→(E2 →L[C_] C_):= ![Qa 0,Qa 1,(fderiv C_ (fderiv C_ g) 0).flip (Pi.single 0 1),(fderiv C_ (fderiv C_ g) 0).flip (Pi.single 1 1)];have G:D3 (diffGraphMap g) (pi Ldg) 0:=de.2 fun k=>by
  have B:=(l.differentiableAt (hW.mem_nhds H)).hasFDerivAt;fin_cases k
  · exact(Q0 (φ:=fun _:Fin 2=>C_) 0).hasFDerivAt (x:=0)
  · exact(Q0 (φ:=fun _:Fin 2=>C_) 1).hasFDerivAt (x:=0)
  · have hc:D3 (fun x=>fderiv C_ g x (Pi.single 0 1)) (Ldg 2) 0:=(B.clm_apply (b2 (Pi.single (0:Fin 2) (1:C_)) 0)).congr_fderiv (aw fun v=>by dsimp[Ldg];simp)
    exact hc
  · have hc:D3 (fun x=>fderiv C_ g x (Pi.single 1 1)) (Ldg 3) 0:=(B.clm_apply (b2 (Pi.single (1:Fin 2) (1:C_)) 0)).congr_fderiv (aw fun v=>by dsimp[Ldg];simp)
    exact hc
 rw[G.fderiv];ext k;fin_cases k<;>rfl
private lemma eV{W:Set E2}(hW:IsOpen W) (af:(0:E2)∈W) {g:E2→C_} (hg:D0 g W) {γ:C_→E2}{r:R_} (hr:0<r) (G:D0 γ (ball 0 r)) (l:γ 0=0):deriv (deriv (fun w=>g (γ w))) 0=fderiv C_ (fderiv C_ g) 0 (deriv γ 0) (deriv γ 0)+fderiv C_ g 0 (deriv (deriv γ) 0):=by
 have O: ∀ᶠ w in nhds (0:C_),w∈ball (0:C_) r∧γ w∈W:=cL (aj 0 hr)
  ((G.continuousOn.continuousAt (aj 0 hr)).preimage_mem_nhds (l.symm▸hW.mem_nhds af))
 have ag:(fun w=>deriv (fun z=>g (γ z)) w) =ᶠ[nhds 0]
  fun w=>fderiv C_ g (γ w) (deriv γ w):=by
  filter_upwards[O] with w ⟨hwr,hwW⟩
  exact((hg.differentiableAt (hW.mem_nhds hwW)).hasFDerivAt.comp_hasDerivAt w (G.differentiableAt (Metric.isOpen_ball.mem_nhds hwr)).hasDerivAt).deriv
 have ab:D1 (fun w=>fderiv C_ g (γ w)) 0:=((eo hW hg).differentiableAt (hW.mem_nhds (l.symm▸af))).comp 0
  (G.differentiableAt (aj 0 hr))
 have H:HasDerivAt (fun w=>fderiv C_ g (γ w))
  (fderiv C_ (fderiv C_ g) 0 (deriv γ 0)) 0:=by
  have h1:D3 (fderiv C_ g) (fderiv C_ (fderiv C_ g) 0) (γ 0):=l.symm▸((eo hW hg).differentiableAt (hW.mem_nhds af)).hasFDerivAt;exact h1.comp_hasDerivAt 0 (G.differentiableAt (aj 0 hr)).hasDerivAt
 have M:D0 (deriv γ) (ball 0 r):=by
  have:(deriv γ)=fun w=>fderiv C_ γ w 1:=funext fun w=>rfl
  rw[this]
  exact(ContinuousLinearMap.apply C_ E2 1).differentiable.comp_differentiableOn (eo bq G)
 have B:HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0:=(M.differentiableAt (aj 0 hr)).hasDerivAt;have I:HasDerivAt (fun w=>fderiv C_ g (γ w) (deriv γ w))
  (fderiv C_ (fderiv C_ g) 0 (deriv γ 0) (deriv γ 0)+fderiv C_ g 0 (deriv (deriv γ) 0)) 0:=by
  simpa[l] using H.clm_apply B
 have _:=ab;exact(I.congr_of_eventuallyEq ag).deriv
private lemma gH{X:Type*}[L0 X][T2Space X]{S:Set X}{f:X→ℤ}{l:ℤ}{B:X}(M:B∈S)(G:f B=l)(h0: ∀x∈S,x≠B→ f x=0):eulerIntegral S f=l:=by
 classical
 by_cases H:l=0
 · subst H;exact cF S f fun x hx=>if h:x=B then h▸G else h0 x hx h
 · unfold eulerIntegral
   rw[tsum_eq_single l]
   · have I:({x:X|x∈S∧f x=l})={B}:=by
      ext x;refine⟨fun ⟨hxS,hfx⟩=>?_,fun hx=>by rw[dw.1 hx];exact⟨M,G⟩⟩
      by_contra hne;exact H (hfx.symm.trans (h0 x hxS hne))
     have heq:eulerChar {x:X // x∈S∧f x=l}=1:=by
      have hF:Finite {x:X // x∈S∧f x=l}:=(I▸Set.finite_singleton B:{x:X|x∈S∧f x=l}.Finite).to_subtype;have ab:Nat.card {x:X // x∈S∧f x=l}=({x:X|x∈S∧f x=l}).ncard:=Nat.card_coe_set_eq _
      rw[gl,ab,I,Set.ncard_singleton];rfl
     rw[heq,b3]
   · intro c hc;by_cases O:c=0
     · rw[O,bH]
     · have:IsEmpty {x:X // x∈S∧f x=c}:=⟨fun ⟨x,hxS,hfx⟩=>if h:x=B then hc (hfx.symm.trans (h▸G)) else O (hfx.symm.trans (h0 x hxS h))⟩
       rw[eQ,bh]
private lemma d0{X:Type*}[L0 X][T2Space X]{S:Set X}{f:X→ℤ}{l:ℤ}{B G:X}(bn:B≠G)(ag:B∈S)(af:G∈S)(I:f B=l)(H:f G=l)(h0: ∀x∈S,x≠B→x≠G→ f x=0):eulerIntegral S f=2*l:=by
 classical
 by_cases O:l=0
 · subst O;rw[bh]
   exact cF S f fun x hx=>if h1:x=B then h1▸I else if h2:x=G then h2▸H else h0 x hx h1 h2
 · unfold eulerIntegral
   rw[tsum_eq_single l]
   · have ab:({x:X|x∈S∧f x=l})={B,G}:=by
      ext x;constructor
      · rintro⟨ap,M⟩;by_cases h1:x=B
        · exact Or.inl h1
        · refine Or.inr (au.1 fun h2=>O (M.symm.trans (h0 x ap h1 h2)))
      · rintro(rfl|rfl)
        · exact⟨ag,I⟩
        · exact⟨af,H⟩
     have heq:eulerChar {x:X // x∈S∧f x=l}=2:=by
      have hF:Finite {x:X // x∈S∧f x=l}:=(ab▸((Set.finite_singleton G).insert B) :
       {x:X|x∈S∧f x=l}.Finite).to_subtype
      have a0:Nat.card {x:X // x∈S∧f x=l}=({x:X|x∈S∧f x=l}).ncard:=Nat.card_coe_set_eq _
      rw[gl,a0,ab,Set.ncard_pair bn];rfl
     rw[heq];ring
   · intro c hc;by_cases aK:c=0
     · rw[aK,bH]
     · have:IsEmpty {x:X // x∈S∧f x=c}:=⟨fun ⟨x,ap,M⟩=>if h1:x=B then hc (M.symm.trans (h1▸I)) else if h2:x=G then hc (M.symm.trans (h2▸H)) else aK (M.symm.trans (h0 x ap h1 h2))⟩
       rw[eQ,bh]
private lemma dj{m:ℕ}{z:Fin m→C_}{ε:R_}(l:0≤ε)(hz:euclidNormSq z≤ε^2): ‖z‖≤ε:=(b6 l).2 fun i=>by
 have hi: ‖z i‖^2≤ε^2:=(e4 (fun j _=>i2 ‖z j‖) (a1 i)).trans hz;nlinarith [a5 (z i)]
private lemma fV{z:E2}{ε:R_}(l:0≤ε)(hz: ‖z‖≤ε/2):euclidNormSq z≤ε^2:=by
 have h0: ‖z 0‖≤ε/2:=(ba z 0).trans hz;have h1: ‖z 1‖≤ε/2:=(ba z 1).trans hz;simp only[euclidNormSq,al]
 nlinarith [a5 (z 0),a5 (z 1)]
private def ar(t:C_):E2:= ![t^2,t^3]
private lemma fr:Injective ar:=fun l B h=>by
 have heq:ad l 0=ad B 0:=by
  ext i;fin_cases i
  · exact Jy (· 0) h
  · exact Jy (· 1) h
  · simp[ad]
  · simp[ad]
 exact Jy Prod.fst (@fT (l,0) (B,0) heq)
private lemma ef:dl=Set.range ar:=by
 ext z;constructor
 · intro hz;by_cases l:z 0=0
   · have B:z 1=0:=e6.1 (by simpa[dl,l] using hz)
     exact⟨0,by ext i;fin_cases i<;>simp[ar,l,B]⟩
   · refine⟨z 1/z 0,?_⟩
     have h:z 1^2=z 0^3:=hz;ext i;fin_cases i
     · dsimp[ar];field_simp[l];linear_combination h
     · dsimp[ar];field_simp[l];linear_combination z 1*h
 · rintro⟨t,rfl⟩;change (t^3)^2=(t^2)^3;ring
private lemma dk(l w:C_):HasDerivAt (fun u:C_=>ar (l+u)) ![2*(l+w),3*(l+w)^2] w:=by
 have hu:HasDerivAt (fun u:C_=>l+u) 1 w:=by simpa using (bg w).const_add l
 have B:D3 (fun u:C_=>ar (l+u))
  (pi fun i:Fin 2=>smulRight (1:C_ →L[C_] C_) (![2*(l+w),3*(l+w)^2] i)) w:=de.2 fun i=>by
  fin_cases i
  · exact((hu.pow 2).congr_deriv (by simp[sq])).hasFDerivAt
  · exact((hu.pow 3).congr_deriv (by simp)).hasFDerivAt
 simpa using B.hasDerivAt
private lemma jv(l:C_){r:R_}(hr:0<r): ∃η:R_,0<η∧ ∀t:C_,‖ar t-ar l‖<η→ ‖t-l‖<r:=by
 rcases di (p₀:=(l,(0:C_))) rfl r hr with⟨η,B,h⟩;refine⟨η,B,fun t ht=>(dO _ _).trans_lt (h t 0 ?_)⟩
 refine(gg B).2 fun i=>?_
 fin_cases i
 · exact(ba (ar t-ar l) 0).trans_lt ht
 · exact(ba (ar t-ar l) 1).trans_lt ht
 · simpa[ad] using B
 · simpa[ad] using B
private lemma f5(l:C_){c:V1 E2 2} (hc:(ae 2).isHolChart c) (hp:ar l∈c.dom) (cw:c.toFun (ar l)=0) {W:Set E2} (hW:IsOpen W) (e1:W⊆c.cod) (ch:(0:E2)∈W) {g:E2→C_} (hg:D0 g W) {U₀:Set E2} (ag:IsOpen U₀) (M:ar l∈U₀) :
 let γ:C_→E2:=fun w=>c.toFun (ar (l+w))
 ∃B:R_,0<B∧(∀w:C_,‖w‖<B→ ar (l+w)∈c.dom∩U₀∧γ w∈W)∧D0 γ (ball 0 B)∧D0 (fun w=>g (γ w)) (ball 0 B)∧(∀O:R_,0<O→O≤B→ ∃ε₀:R_,0<ε₀∧ ∀x∈c.dom,euclidNormSq (c.toFun x)≤ε₀^2→x∈U₀∧ ∀t:C_,x=ar t→ ‖t-l‖<O):=by
 intro γ;have aK:Continuous fun w:C_=>ar (l+w):=eY fun i=>by fin_cases i<;>exact(continuous_const.add ey).pow _
 have cP: ∀ᶠ w:C_ in nhds 0,ar (l+w)∈c.dom∩U₀:=aK.continuousAt.preimage_mem_nhds
  (by simpa using (c.isOpen_dom.inter ag).mem_nhds ⟨hp,M⟩)
 have c0:ContinuousAt γ 0:=ContinuousAt.comp (hc.1.continuousOn.continuousAt (by simpa using c.isOpen_dom.mem_nhds hp)) aK.continuousAt
 have cQ: ∀ᶠ w:C_ in nhds 0,γ w∈W:=c0.preimage_mem_nhds (by simpa[γ,cw] using hW.mem_nhds ch)
 rcases bb.1 (cL cP cQ) with⟨B,bK,bp⟩;have H: ∀w:C_,‖w‖<B→ ar (l+w)∈c.dom∩U₀∧γ w∈W:=fun w hw=>bp (by simpa[dist_zero_right] using hw)
 have ap:D0 γ (ball 0 B):=fun w hw=>((hc.1.differentiableAt (c.isOpen_dom.mem_nhds
  (H w (by simpa[dist_zero_right] using hw)).1.1)).comp w
  (dk l w).differentiableAt).differentiableWithinAt
 have ev:D0 (fun w=>g (γ w)) (ball 0 B):=hg.comp ap fun w hw=>(H w (by simpa[dist_zero_right] using hw)).2
 refine⟨B,bK,H,ap,ev,fun O bn _=>?_⟩
 rcases jv l bn with⟨η,d3,db⟩;have br:(0:E2)∈c.cod:=e1 ch;have ab:c.invFun 0=ar l:=by rw[←cw];exact c.left_inv _ hp
 have a0: ∀ᶠ z:E2 in nhds 0,z∈W∧c.invFun z∈U₀∧ ‖c.invFun z-ar l‖<η:=by
  have d1:ContinuousAt c.invFun 0:=hc.2.continuousOn.continuousAt (c.isOpen_cod.mem_nhds br);refine cL (hW.mem_nhds ch) (cL (d1.preimage_mem_nhds (ab.symm▸ag.mem_nhds M)) ?_)
  have hb:ball (c.invFun 0) η∈nhds (c.invFun 0):=aj _ d3;exact Filter.mem_of_superset (d1.preimage_mem_nhds hb) fun z hz=>by
   change dist (c.invFun z) (c.invFun 0)<η at hz;rwa[ab,bj] at hz
 rcases bb.1 a0 with⟨af,G,I⟩;refine⟨af/2,dn G,fun x e2 eq=>?_⟩
 have d2:dist (c.toFun x) 0<af:=by
  rw[ac]
  exact(dj (dn G).le eq).trans_lt (cH G)
 rcases I d2 with⟨_,da,cV⟩
 rw[c.left_inv x e2] at da cV
 exact⟨da,fun t eR=>db t (by rwa[←eR])⟩
private lemma iu(B:C_){c:V1 E2 2} (hc:(ae 2).isHolChart c) (hp:ar B∈c.dom) (hb:c.toFun (ar B)=0) {W:Set E2} (hW:IsOpen W) (hs:W⊆c.cod) (ht:(0:E2)∈W) {g:E2→C_} (hg:D0 g W) (hn:g 0=0) (hq:deriv (fun w=>g (c.toFun (ar (B+w)))) 0≠0) {U₀:Set E2} (ha:IsOpen U₀) (c0:ar B∈U₀): ∃ε₀:R_,0<ε₀∧ ∀ε:R_,0<ε→ε≤ε₀→ ∃δ₀:R_,0<δ₀∧ ∀δ:C_,0< ‖δ‖→ ‖δ‖≤δ₀→ let S:={x:E2|x∈c.dom∧euclidNormSq (c.toFun x)≤ε^2∧g (c.toFun x)=δ};∃x₁,x₁∈S∧x₁∈dl∧x₁∈U₀∧x₁≠ar B∧ ∀x∈S,x∈dl→x=x₁:=by
 rcases f5 B hc hp hb hW hs ht hg ha c0 with
  ⟨ch,cw,bp,hj,hr,db⟩
 let γ:C_→E2:=fun w=>c.toFun (ar (B+w));let h:C_→C_:=fun w=>g (γ w);have eR:γ 0=0:=by simp[γ,hb]
 have hh:h 0=0:=by simp[h,eR,hn]
 rcases iT bq (av cw) hr hh (by exact hq:deriv h 0≠0) with⟨H,G,ap,br⟩
 have M:H≤ch:=le_of_lt (by
  have hm:(H:C_)∈ball (0:C_) ch:=ap (by simp[Metric.mem_closedBall,dist_zero_right,Complex.norm_real,abs_of_pos G])
  simpa[Metric.mem_ball,dist_zero_right,Complex.norm_real,abs_of_pos G] using hm)
 rcases db H G M with⟨ε₀,ev,af⟩;refine⟨ε₀,ev,fun ε gn cV=>?_⟩
 have hi:ContinuousAt γ 0:=hj.continuousOn.continuousAt (aj 0 cw);rcases bb.1 (hi.preimage_mem_nhds (by simpa[eR] using aj (0:E2) (dn gn))) with⟨e1,e3,a0⟩
 let r':R_:=min H e1;have ho:0<r':=cW G e3;rcases br H G le_rfl with⟨fv,eq,aK⟩;rcases br r' ho (az _ _) with⟨e2,d2,ag⟩;refine⟨min fv e2,cW eq d2,fun δ bn bK=>?_⟩
 rcases aK δ bn (bK.trans (az _ _)) with⟨hd,_,I⟩;rcases ag δ bn (bK.trans (aL _ _)) with⟨w',_,da⟩;have l:w'∈{z:C_|‖z‖<r'∧h z=δ}:=da.symm▸Set.mem_singleton w';have O:w'=hd:=dw.1
  (I▸⟨l.1.trans_le (az _ _),l.2⟩)
 have ab: ‖w'‖<ch:=(l.1.trans_le (az _ _)).trans_le M;have hk:w'≠0:=fun h0=>(ne_of_gt bn) (by rw[←l.2,h0,hh,norm_zero])
 have d1: ‖γ w'‖<ε/2:=by
  simpa[Set.mem_preimage,Metric.mem_ball,dist_zero_right] using a0 (show dist w' 0<e1 by
   rw[ac];exact l.1.trans_le (aL _ _))
 have cQ:euclidNormSq (γ w')≤ε^2:=fV gn.le d1.le;refine⟨ar (B+w'),⟨(bp w' ab).1.1,cQ,l.2⟩,ef.symm▸⟨B+w',rfl⟩,(bp w' ab).1.2,fun he=>hk (ig ((fr he).trans (b4 B).symm)),fun x ⟨hxd,hxsq,hxg⟩ hxV=>?_⟩
 rcases ef▸hxV with⟨t,rfl⟩;have cP:euclidNormSq (c.toFun (ar t))≤ε₀^2:=hxsq.trans (eO gn.le cV 2);have d3: ‖t-B‖<H:=(af _ hxd cP).2 t rfl;have hf:t-B∈{z:C_|‖z‖<H∧h z=δ}:=⟨d3,by dsimp only[h,γ];rwa[gh]⟩
 have hl:t-B=w':=(dw.1 (I▸hf)).trans O.symm;exact Jy ar (by linear_combination hl)
private lemma fI(l:C_){c:V1 E2 2} (hc:(ae 2).isHolChart c) (hp:ar l∈c.dom) (hf:c.toFun (ar l)=0) {W:Set E2} (hW:IsOpen W) (hD:W⊆c.cod) (hG:(0:E2)∈W) {g:E2→C_} (hg:D0 g W) (ht:g 0=0) (hx:deriv (fun w=>g (c.toFun (ar (l+w)))) 0=0) (hH:deriv (deriv (fun w=>g (c.toFun (ar (l+w))))) 0≠0) {U₀:Set E2} (hd:IsOpen U₀) (c0:ar l∈U₀): ∃ε₀:R_,0<ε₀∧ ∀ε:R_,0<ε→ε≤ε₀→ ∃δ₀:R_,0<δ₀∧ ∀δ:C_,0< ‖δ‖→ ‖δ‖≤δ₀→ let S:={x:E2|x∈c.dom∧euclidNormSq (c.toFun x)≤ε^2∧g (c.toFun x)=δ};∃x₁ x₂,x₁≠x₂∧x₁∈S∧x₂∈S∧x₁∈dl∧x₂∈dl∧x₁∈U₀∧x₂∈U₀∧x₁≠ar l∧x₂≠ar l∧ ∀x∈S,x∈dl→x=x₁∨x=x₂:=by
 rcases f5 l hc hp hf hW hD hG hg hd c0 with
  ⟨cP,cQ,bn,hn,hz,da⟩
 let γ:C_→E2:=fun w=>c.toFun (ar (l+w));let h:C_→C_:=fun w=>g (γ w);have eR:γ 0=0:=by simp[γ,hf]
 have hy:h 0=0:=by simp[h,eR,ht]
 rcases gD bq (av cQ) hz hy (by exact hx:deriv h 0=0) (by exact hH:deriv (deriv h) 0≠0) with⟨H,B,af,ch⟩
 have I:H≤cP:=le_of_lt (by
  have hm:(H:C_)∈ball (0:C_) cP:=af (by simp[Metric.mem_closedBall,dist_zero_right,Complex.norm_real,abs_of_pos B])
  simpa[Metric.mem_ball,dist_zero_right,Complex.norm_real,abs_of_pos B] using hm)
 rcases da H B I with⟨ε₀,d3,O⟩;refine⟨ε₀,d3,fun ε hb cV=>?_⟩
 have hj:ContinuousAt γ 0:=hn.continuousOn.continuousAt (aj 0 cQ);rcases bb.1 (hj.preimage_mem_nhds (by simpa[eR] using aj (0:E2) (dn hb))) with⟨e2,gn,aK⟩
 let r':R_:=min H e2;have hu:0<r':=cW B gn;rcases ch H B le_rfl with⟨ha,d2,ag⟩;rcases ch r' hu (az _ _) with⟨fv,db,ab⟩;refine⟨min ha fv,cW d2 db,fun δ ev cw=>?_⟩
 rcases ag δ ev (cw.trans (az _ _)) with⟨eq,e3,_,_,_,br⟩;rcases ab δ ev (cw.trans (aL _ _)) with⟨G,M,bp,hl,hh,bK⟩;have e1:({G,M}:Set C_)⊆{eq,e3}:=fun w hw=>by
  have hm:w∈{z:C_|‖z‖<r'∧h z=δ}:=bK.symm▸hw;exact br▸⟨hm.1.trans_le (az _ _),hm.2⟩
 have a0:({eq,e3}:Set C_)={G,M}:=by
  rcases e1 (Or.inl rfl) with rfl|rfl<;>rcases e1 (Or.inr rfl) with h2|h2
  · exact absurd h2.symm bp
  · subst h2;rfl
  · subst h2;ext z;simp[or_comm]
  · exact absurd h2.symm bp
 have ho: ∀w:C_,w∈({G,M}:Set C_)→w≠0→ ar (l+w)∈{x:E2|x∈c.dom∧euclidNormSq (c.toFun x)≤ε^2∧g (c.toFun x)=δ}∧ar (l+w)∈dl∧ar (l+w)∈U₀∧ar (l+w)≠ar l:=fun w hw hk=>by
  have hm:w∈{z:C_|‖z‖<r'∧h z=δ}:=bK.symm▸hw;have ap: ‖w‖<cP:=(hm.1.trans_le (az _ _)).trans_le I;have hv:euclidNormSq (γ w)≤ε^2:=fV hb.le
   (le_of_lt (by
    simpa[Set.mem_preimage,Metric.mem_ball,dist_zero_right] using aK (show dist w 0<e2 by
     rw[ac];exact hm.1.trans_le (aL _ _))))
  exact⟨⟨(bn w ap).1.1,hv,hm.2⟩,ef.symm▸⟨l+w,rfl⟩,(bn w ap).1.2,fun he=>hk (ig ((fr he).trans (b4 l).symm))⟩
 rcases ho G (Or.inl rfl) hl with⟨hA,hr,hB,hi⟩;rcases ho M (Or.inr rfl) hh with⟨hF,hs,hC,hq⟩;refine⟨ar (l+G),ar (l+M),fun he=>bp (ig (fr he)),hA,hF,hr,hs,hB,hC,hi,hq,fun x ⟨hxd,hxsq,hxg⟩ hxV=>?_⟩
 rcases ef▸hxV with⟨t,rfl⟩;have d1: ‖t-l‖<H:=(O _ hxd (hxsq.trans (eO hb.le cV 2))).2 t rfl;have hm:t-l∈({G,M}:Set C_):=a0▸br▸⟨d1,by dsimp only[h,γ];rwa[gh]⟩
 rcases hm with h1|h2
 · exact Or.inl (Jy ar (by linear_combination h1))
 · rw[dw] at h2
   exact Or.inr (Jy ar (by linear_combination h2))
section
open Polynomial (C X)
private lemma jA{B:Type*}[CommRing B](p:PL B){m N j:ℕ}(hp:p.natDegree≤m)(hj:j+m<N):(∑l:Fin N,C (if j≤(l:ℕ)∧(l:ℕ)≤j+m then p.coeff ((l:ℕ)-j) else 0)*X^(l:ℕ))=X^j*p:=by
 ext n
 simp only[cD,a7,bC,Polynomial.coeff_X_pow_mul',mul_ite,b3,bh]
 by_cases h1:j≤n
 · rw[bP h1]
   by_cases h2:n≤j+m
   · rw[e0 ⟨n,by omega⟩ (fun c _ hc=>aY fun e=>hc (cA e.symm)) (fun h=>absurd (a1 _) h),bP rfl,bP ⟨h1,h2⟩]
   · rw[bs (by omega)]
     refine eM fun c _=>?_
     by_cases hc:n=(c:ℕ)
     · subst hc;simp[show ¬((c:ℕ)≤j+m) from h2]
     · rw[aY hc]
 · rw[aY h1];refine eM fun c _=>?_
   by_cases hc:n=(c:ℕ)
   · subst hc;simp[show ¬(j≤(c:ℕ)) from h1]
   · rw[aY hc]
private lemma jm{B:Type*}[CommRing B](f g:PL B){d e:ℕ}(hd:0<d)(_he:0<e)(af:f.natDegree≤d)(ab:g.natDegree≤e):C (dh d e (fun k=>f.coeff k) (fun k=>g.coeff k)).det∈Ideal.span ({f,g}:Set (PL B)):=by
 let M:Matrix (Fin (e+d)) (Fin (e+d)) (PL B):=(dh d e (fun k=>f.coeff k) (fun k=>g.coeff k)).map C;let l:Fin (e+d)→PL B:=fun H=>X^(H:ℕ);have O: ∀G:Fin (e+d),M.mulVec l G∈Ideal.span ({f,g}:Set (PL B)):=by
  intro G;refine addCases (fun j:Fin e=>?_) (fun i:Fin d=>?_) G
  · have hs:M.mulVec l (castAdd d j)=X^(j:ℕ)*f:=by
     refine(aJ rfl fun H _=>?_).trans (jA f af (by have:=j.2;omega))
     simp only[M,l,Matrix.map_apply,dh,Matrix.of_apply,fO]
     by_cases h:(j:ℕ)≤H∧(H:ℕ)≤j+d<;>simp[h]
    rw[hs];exact kh _ _ (kk (Set.mem_insert f {g}))
  · have hs:M.mulVec l (natAdd e i)=X^(i:ℕ)*g:=by
     refine(aJ rfl fun H _=>?_).trans (jA g ab (by have:=i.2;omega))
     simp only[M,l,Matrix.map_apply,dh,Matrix.of_apply,eN]
     by_cases h:(i:ℕ)≤H∧(H:ℕ)≤ i+e<;>simp[h]
    rw[hs];exact kh _ _ (kk (Set.mem_insert_of_mem f rfl))
 let i0:Fin (e+d):=⟨0,by omega⟩
 have I:=Jy (fun N:Matrix (Fin (e+d)) (Fin (e+d)) (PL B)=>N.mulVec l i0) (Matrix.adjugate_mul M);simp only[←Matrix.mulVec_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,bf,ay,show l i0=1 by simp[l,i0],b3,show M.det=C (dh d e (fun k=>f.coeff k) (fun k=>g.coeff k)).det from(RingHom.map_det C _).symm] at I
 rw[←I];change ∑G,_*M.mulVec l G∈_;exact Submodule.sum_mem _ fun G _=>kh _ _ (O G)
end
open MvPolynomial (X eval) in
private lemma ic{Λ:Set E4} (O:(ae (2+2)).isZariskiClosed Λ) (B l:C_) {r':R_} (ag:0<r') (ab: ∀w:E2,‖w‖<r'→ ad (B+w 0) (l+w 1)∈Λ):ah⊆Λ:=by
 rcases O with⟨FΛ,M⟩;rintro _ ⟨t,s,rfl⟩;rw[M];intro Q hQ;let G:MV (Fin (2+2)) C_ →ₐ[C_] A2:=aeval (![X 0^2,X 0^3,MvPolynomial.C (-3)*X 0*X 1,MvPolynomial.C 2*X 1]:Fin (2+2)→A2);have H: ∀(R:A4) (x:E2),eval x (G R)=eval (ad (x 0) (x 1)) R:=fun R x=>by
  induction R using MvPolynomial.induction_on with
 |C a=>simp[G]
 |add p q hp hq=>simp only[aC,hp,hq]
 |mul_X p k hp=>rw[ak,ak,hp,ak];fin_cases k<;>simp[G,ad]
 have ap:G Q=0:=by
  by_contra bp;rcases eK bp ![B,l] ag with⟨x,hx,bn⟩;have a0: ‖(![x 0-B,x 1-l]:E2)‖<r':=(gg ag).2 fun i=>by
   fin_cases i
   · exact(ba (x - ![B,l]) 0).trans_lt hx
   · exact(ba (x - ![B,l]) 1).trans_lt hx
  have I:=ab ![x 0-B,x 1-l] a0
  rw[M] at I
  apply bn;rw[H]
  have aK:eval _ Q=0:=I Q hQ;simpa[add_sub_cancel] using aK
 have af:=H Q ![t,s];simp only[aU,a8] at af
 rw[←af,ap,bm]
private lemma jn{G:E2→E2}{ρ:R_}(I:0<ρ)(O:G 0=0) (M:D0 G (ball 0 ρ)) (l:Injective (fderiv C_ G 0)): ∃W:Set E2,IsOpen W∧(0:E2)∈W∧ ∀y∈W,∃u∈ball (0:E2) ρ,G u=y:=by
 have B:Function.Surjective (fderiv C_ G 0):=LinearMap.injective_iff_surjective.1 (show Injective (fderiv C_ G 0).toLinearMap from l);let MG:E2 ≃L[C_] E2:=(LinearEquiv.ofBijective (fderiv C_ G 0).toLinearMap ⟨l,B⟩).toContinuousLinearEquiv;have H:HasStrictFDerivAt G (MG:E2 →L[C_] E2) 0:=by
  have h0:HasStrictFDerivAt G (fderiv C_ G 0) 0:=gm bq M (av I);have hM:(MG:E2 →L[C_] E2)=fderiv C_ G 0:=by ext v;rfl
  rwa[hM]
 let φ:=H.toOpenPartialHomeomorph G;refine⟨φ.target∩(φ.symm ⁻¹' ball 0 ρ),φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target bq,⟨O▸φ.map_source (H.mem_toOpenPartialHomeomorph_source),by
  have hs:φ.symm (G 0)=0:=φ.left_inv H.mem_toOpenPartialHomeomorph_source
  rw[O] at hs;simp[hs,I]⟩,fun y ⟨hyt,hyb⟩=>⟨φ.symm y,hyb,φ.right_inv hyt⟩⟩
private lemma i7{l:E4}{ρ:R_}(e2:0<ρ){ψ ψInv H I:E4→E4}{U V UM VM:Set E4}(hU:IsOpen U)(hV:IsOpen V)(c0:IsOpen UM)(fv:IsOpen VM)(cw:l∈U)(ap:l∈UM)(ch:ψ l=0)(a0:H l=0)(br:MapsTo H UM VM) (bp: ∀x∈U,ψInv (ψ x)=x) (d1: ∀y∈V,ψ (ψInv y)=y) (bK: ∀x∈UM,I (H x)=x) (da:D0 ψ U) (M:D0 ψInv V) (ag:D0 H UM) (af:D0 I VM) {B:E2→E4} (bn:D2 B) (O:B 0=0) (ab:Injective (fderiv C_ B 0)) (cQ:(0:E4)∈V) (aK: ∀u∈ball (0:E2) ρ,H (ψInv (B u)) 2=0∧H (ψInv (B u)) 3=0):Injective (fderiv C_ (fun u:E2=>fun i:Fin 2=>H (ψInv (B u)) (castAdd 2 i)) 0):=by
 let G:E2→E2:=fun u i=>H (ψInv (B u)) (castAdd 2 i);have eq:ψInv (B 0)=l:=by rw[O,←ch];exact bp l cw
 have h1:D3 (fun u=>ψInv (B u)) ((fderiv C_ ψInv 0).comp (fderiv C_ B 0)) 0:=(show D3 ψInv (fderiv C_ ψInv 0) (B 0) from O.symm▸(M.differentiableAt (hV.mem_nhds cQ)).hasFDerivAt).comp 0 (bn 0).hasFDerivAt;have cP:D3 (fun u=>H (ψInv (B u)))
  ((fderiv C_ H l).comp ((fderiv C_ ψInv 0).comp (fderiv C_ B 0))) 0:=(show D3 H (fderiv C_ H l) (ψInv (B 0)) from eq.symm▸(ag.differentiableAt (c0.mem_nhds ap)).hasFDerivAt).comp 0 h1
 have e1:D3 G (pi fun i:Fin 2=>(Qa (castAdd 2 i)).comp
  ((fderiv C_ H l).comp ((fderiv C_ ψInv 0).comp (fderiv C_ B 0)))) 0:=de.2 fun i=>((Q0
  (φ:=fun _:Fin (2+2)=>C_) (castAdd 2 i)).hasFDerivAt).comp 0 cP
 intro ev eR heq;suffices h0: ∀v,fderiv C_ G 0 v=0→v=0 from cl.1 (h0 (ev-eR) (by rw[et,heq,ds]))
 intro v hv;rw[e1.fderiv] at hv
 have d3:(fderiv C_ H l) ((fderiv C_ ψInv 0) ((fderiv C_ B 0) v))=0:=by
  ext k;fin_cases k
  · exact Jy (· 0) hv
  · exact Jy (· 1) hv
  · have e3:=((Q0 (φ:=fun _:Fin (2+2)=>C_) 2).hasFDerivAt).comp 0 cP;have hz:=(e3.congr_of_eventuallyEq (by
     filter_upwards[aj (0:E2) e2] with u hu
     exact(aK u hu).1.symm)).unique (b2 (0:C_) 0)
    simpa using Jy (fun L=>L v) hz
  · have gn:=((Q0 (φ:=fun _:Fin (2+2)=>C_) 3).hasFDerivAt).comp 0 cP;have hz:=(gn.congr_of_eventuallyEq (by
     filter_upwards[aj (0:E2) e2] with u hu
     exact(aK u hu).2.symm)).unique (b2 (0:C_) 0)
    simpa using Jy (fun L=>L v) hz
 have d2: ∀w,fderiv C_ H l w=0→w=0:=fun w hw=>by
  have hc:D3 (I∘H) ((fderiv C_ I 0).comp (fderiv C_ H l)) l:=(show D3 I (fderiv C_ I 0) (H l) from a0.symm▸(af.differentiableAt (fv.mem_nhds (a0▸br ap))).hasFDerivAt).comp l
   (ag.differentiableAt (c0.mem_nhds ap)).hasFDerivAt
  have cV:=(hc.congr_of_eventuallyEq (by
   filter_upwards[c0.mem_nhds ap] with x hx;exact(bK x hx).symm)).unique (b0 l)
  simpa[hw] using (Jy (fun L=>L w) cV).symm
 have db: ∀w,fderiv C_ ψInv 0 w=0→w=0:=fun w hw=>by
  have hc:D3 (ψ∘ψInv) ((fderiv C_ ψ l).comp (fderiv C_ ψInv 0)) 0:=(show D3 ψ (fderiv C_ ψ l) (ψInv 0) from(by rw[←ch,bp l cw]:ψInv 0=l).symm▸(da.differentiableAt (hU.mem_nhds cw)).hasFDerivAt).comp 0
   (M.differentiableAt (hV.mem_nhds cQ)).hasFDerivAt
  have cV:=(hc.congr_of_eventuallyEq (by
   filter_upwards[hV.mem_nhds cQ] with y hy;exact(d1 y hy).symm)).unique (b0 0)
  simpa[hw] using (Jy (fun L=>L w) cV).symm
 exact ab (by rw[bm];exact db _ (d2 _ d3))
private lemma ie{m d:ℕ}(hd:d≤m) {S U V:Set (Fin m→C_)}{ψ ψInv:(Fin m→C_)→(Fin m→C_)} (hU:IsOpen U) (hV:IsOpen V) (M:MapsTo ψ U V) (l:MapsTo ψInv V U) (H: ∀x∈U,ψInv (ψ x)=x) (O: ∀y∈V,ψ (ψInv y)=y) (af:D0 ψ U) (B:D0 ψInv V) (G: ∀x∈U,x∈S↔ ∀i:Fin m,d≤(i:ℕ)→ψ x i=0) {q:Fin m→C_} (I:q∈U) (ab:q∈S):q∈regLocus (ae m) S d:=by
 refine aQ.2 ⟨hd,ab,U,(fun z=>z - ψ q) '' V,fun w=>ψ w - ψ q,fun w=>ψInv (w+ψ q),hU,(isOpenMap_sub_right (ψ q)) V hV,I,ds _,fun w hw=>⟨ψ w,M hw,rfl⟩,
  by rintro _ ⟨z,hz,rfl⟩;dsimp only;rw[b_];exact l hz,fun w hw=>by dsimp only;rw[b_];exact H w hw,
  by rintro _ ⟨z,hz,rfl⟩;dsimp only;rw[b_,O z hz],af.sub (differentiableOn_const _),B.comp (differentiable_id.add (aV _)).differentiableOn (by rintro _ ⟨z,hz,rfl⟩;dsimp only;rwa[b_]),fun w hw=>?_⟩
 rw[G w hw]
 exact⟨fun h i hi=>by simp[h i hi,(G q I).1 ab i hi],fun h i hi=>by simpa[(G q I).1 ab i hi] using h i hi⟩
private def jb(u:E2):E4:=fun i=>if i.1=0 then u 0 else if i.1=1 then u 1 else 0
private lemma j3:D2 jb∧jb 0=0∧Injective (fderiv C_ jb 0)∧(∀u (i:Fin (2+2)),2≤ i.1→jb u i=0):=by
 let L:E2 →L[C_] E4:=pi fun i=>if i.1=0 then Qa 0
  else if i.1=1 then Qa 1 else 0
 have l: ∀u,D3 jb L u:=fun u=>de.2 fun i=>by
  dsimp only[jb,L,ContinuousLinearMap.coe_pi'];by_cases h0:i.1=0
  · simp only[bP h0]
    exact(Q0 (φ:=fun _:Fin 2=>C_) 0).hasFDerivAt
  · by_cases h1:i.1=1
    · simp only[aY h0,bP h1]
      exact(Q0 (φ:=fun _:Fin 2=>C_) 1).hasFDerivAt
    · simp only[aY h0,aY h1]
      exact b2 (0:C_) u
 refine⟨fun u=>(l u).differentiableAt,?_,?_,fun u i hi=>by dsimp only[jb];rw[aY (by omega),aY (by omega)]⟩
 · ext i;dsimp only[jb,d9];split_ifs<;>rfl
 · intro a b h;rw[(l 0).fderiv] at h
   ext j;fin_cases j
   · simpa[L] using Jy (fun f:E4=>f ⟨0,by omega⟩) h
   · simpa[L] using Jy (fun f:E4=>f ⟨1,by omega⟩) h
private lemma iv{Λ:Set E4}{M:E4} (eq:M∈regLocus (ae (2+2)) Λ 2) {U₁:Set E4} (db:IsOpen U₁) (ch:M∈U₁) (d2:U₁∩regLocus (ae (2+2)) Λ 2⊆ah) {UM VM:Set E4}{O ag:E4→E4} (e3:IsOpen UM) (ha:IsOpen VM) (da:M∈UM) (aK:O M=0) (cQ:MapsTo O UM VM) (cV:Set.LeftInvOn ag O UM) (af:D0 O UM) (ab:D0 ag VM) (bp: ∀z∈UM,z∈ah↔ ∀i:Fin (2+2),2≤ i.1→O z i=0): ∃(α:E2→E4) (ρ:R_) (WG:Set E2),0<ρ∧IsOpen WG∧(0:E2)∈WG∧(∀u∈ball (0:E2) ρ,α u∈UM∧α u∈Λ∧α u∈ah)∧(∀y∈WG,∃u∈ball (0:E2) ρ,(fun i:Fin 2=>O (α u) (castAdd 2 i))=y):=by
 rcases aQ.1 eq with⟨_,_,U,V,ψ,ψInv,hU,hV,hqU,hψ0,hmaps,hinv_maps,hlinv,hrinv,hψ_d,hψInv_d,hiff⟩;rcases j3 with⟨H,I,ap,bK⟩;let α:E2→E4:=fun u=>ψInv (jb u);have d1:jb 0∈V:=by rw[I,←hψ0];exact hmaps hqU
 have c0:α 0=M:=by dsimp only[α];rw[I,←hψ0];exact hlinv M hqU
 have eR:ContinuousAt α 0:=ContinuousAt.comp (hψInv_d.continuousOn.continuousAt (hV.mem_nhds d1))
  H.continuous.continuousAt
 rcases bb.1 (cL (H.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds d1)) (eR.preimage_mem_nhds (c0.symm▸((hU.inter db).inter e3).mem_nhds ⟨⟨hqU,ch⟩,da⟩))) with⟨ρ,d3,l⟩;have B: ∀u∈ball (0:E2) ρ,α u∈Λ∧α u∈ah:=by
  intro u hu;rcases l hu with⟨fv,⟨ev,cP⟩,_⟩;have bn:α u∈Λ:=(hiff _ ev).2 fun i hi=>by dsimp only[α];rw[hrinv _ fv];exact bK u i hi
  exact⟨bn,d2 ⟨cP,ie (by omega) hU hV hmaps hinv_maps
   hlinv hrinv hψ_d hψInv_d hiff ev bn⟩⟩
 have br:D0 (fun u=>O (α u)) (ball 0 ρ):=cy af (cy hψInv_d H.differentiableOn
  fun u hu=>(l hu).1) fun u hu=>(l hu).2.2
 let G:E2→E2:=fun u i=>O (α u) (castAdd 2 i);have hb:D0 G (ball 0 ρ):=cn.2 fun i=>cy (aR (castAdd 2 i)).differentiableOn br fun _ _=>aS _;have cw:Injective (fderiv C_ G 0):=i7 d3 hU hV e3 ha hqU da hψ0 aK cQ
  hlinv hrinv cV hψ_d hψInv_d af ab H I ap (I▸d1)
  (fun u hu=>⟨(bp _ (l hu).2.2).1 (B u hu).2 2 (by norm_num),(bp _ (l hu).2.2).1 (B u hu).2 3 (by norm_num)⟩)
 have gn:G 0=0:=by ext i;dsimp only[G];rw[c0,aK];rfl
 rcases jn d3 gn hb cw with⟨WG,e1,e2,a0⟩;exact⟨α,ρ,WG,d3,e1,e2,fun u hu=>⟨(l hu).2.2,(B u hu).1,(B u hu).2⟩,a0⟩
private lemma gO{Λ:Set E4}{l:E4} (a0:l∈regLocus (ae (2+2)) Λ 2) (O:l≠0) {U₁:Set E4} (cQ:IsOpen U₁) (I:l∈U₁) (aK:U₁∩regLocus (ae (2+2)) Λ 2⊆ah): ∃(G B:C_) (r':R_),0<r'∧ ∀w:E2,‖w‖<r'→ ad (G+w 0) (B+w 1)∈Λ:=by
 have M:l∈ah:=aK ⟨I,a0⟩;have H:Vb ah 2 l:=aQ.1 (bO.symm▸⟨M,O⟩);rcases H with⟨_,_,UM,VM,ψM,ψMInv,hUM,hVM,hqUM,hψM0,hmapsM,_,hlinvM,_,hψM_d,hψMInv_d,hiffM⟩;rcases iv a0 cQ I aK hUM hVM hqUM hψM0 hmapsM hlinvM hψM_d hψMInv_d hiffM with⟨α,ρ,WG,_,da,db,br,ap⟩;rcases M with⟨G,B,ab⟩;let β:E2→E4:=fun w=>ad (G+w 0) (B+w 1);have ag:β 0=l:=by simp[β,ab]
 have ch:Continuous β:=Continuous.comp (g:=fun p:C_×C_=>ad p.1 p.2)
  (f:=fun w:E2=>(G+w 0,B+w 1)) ee.continuous
  ((continuous_const.add (ai 0)).prodMk (continuous_const.add (ai 1)))
 let af:E4→E2:=fun z i=>z (castAdd 2 i);have d1:Continuous af:=eY fun i=>ai (castAdd 2 i);have bp: ∀ᶠ w:E2 in nhds 0,β w∈UM∧af (ψM (β w))∈WG:=by
  refine cL (ch.continuousAt.preimage_mem_nhds (ag.symm▸hUM.mem_nhds hqUM)) ?_
  have eq:ContinuousAt (fun w=>af (ψM (β w))) 0:=ContinuousAt.comp (g:=af) d1.continuousAt
   (ContinuousAt.comp (g:=ψM) (hψM_d.continuousOn.continuousAt (hUM.mem_nhds (ag.symm▸hqUM))) ch.continuousAt)
  have eR:af (ψM (β 0))=0:=by ext i;dsimp only[af];rw[ag,hψM0];rfl
  exact eq.preimage_mem_nhds (eR.symm▸da.mem_nhds db)
 rcases bb.1 bp with⟨r',ev,bn⟩;refine⟨G,B,r',ev,fun w hw=>?_⟩
 rcases bn (by simpa[dist_zero_right] using hw) with⟨cP,d2⟩
 rcases ap _ d2 with⟨u,c0,cV⟩;rcases br u c0 with⟨cw,d3,e1⟩;have bK:ψM (β w)=ψM (α u):=by
  ext k
  by_cases hk:k.1<2
  · exact(Jy (fun f:E2=>f ⟨k.1,hk⟩) cV).symm
  · rw[(hiffM _ cP).1 ⟨G+w 0,B+w 1,rfl⟩ k (by omega),(hiffM _ cw).1 e1 k (by omega)]
 have heq:β w=α u:=by rw[←hlinvM _ cP,bK,hlinvM _ cw]
 change β w∈Λ;rw[heq];exact d3
private lemma gP{Λ:Set E4} (af:Vc (ae (2+2)) Λ 2) {B:E4} (H:B∈regLocus (ae (2+2)) Λ 2) (l:B≠0) {U₁:Set E4} (I:IsOpen U₁) (G:B∈U₁) (M:U₁∩regLocus (ae (2+2)) Λ 2⊆ah):ah⊆Λ:=by
 rcases gO H l I G M with⟨ab,O,r',ag,hb⟩;exact ic af.2.1 ab O ag hb
private def jJ{N:ℕ}(s:Fin N →₀ ℕ):ℕ:=s.sum fun _ e=>e
private def iE{N:ℕ}(a b:Fin N →₀ ℕ):Prop:=jJ a<jJ b∨(jJ a=jJ b∧ ∃k:Fin N,a k<b k∧ ∀j:Fin N,j<k→ a j=b j)
private lemma j_{N:ℕ} (S:Finset (Fin N →₀ ℕ)) (hS:S.Nonempty): ∃m∈S,∀s∈S,s≠m→iE s m:=by
 let wt:(Fin N →₀ ℕ)→ℕ:=jJ;let l:(Fin N →₀ ℕ)→(Fin N →₀ ℕ)→Prop:=iE;induction S using Finset.induction_on with
|empty=>exact absurd hS Finset.not_nonempty_empty
|insert a S ha ih =>
  rcases S.eq_empty_or_nonempty with rfl|hne
  · exact⟨a,Finset.mem_singleton_self a,fun s hs ag=>absurd (Finset.mem_singleton.1 hs) ag⟩
  · rcases ih hne with⟨m,hm,G⟩;have af: ∀x y:Fin N →₀ ℕ,x≠y→ l x y∨l y x:=fun x y a0=>by
     rcases lt_trichotomy (wt x) (wt y) with h|h|h
     · exact Or.inl (Or.inl h)
     · have bn: ∃k:Fin N,x k≠y k:=by by_contra hall;exact a0 (Finsupp.ext fun k=>au.1 fun hk=>hall ⟨k,hk⟩)
       classical
       let B:=univ.filter fun k:Fin N=>x k≠y k;have ab:B.Nonempty:=by rcases bn with⟨k,hk⟩;exact⟨k,am.2 ⟨a1 k,hk⟩⟩
       let k:=B.min' ab;have hk:x k≠y k:=(am.1 (Finset.min'_mem B ab)).2;have M: ∀j:Fin N,j<k→x j=y j:=fun j hj=>au.1 fun bp=>not_lt_of_ge (Finset.min'_le B j (am.2 ⟨a1 j,bp⟩)) hj;exact(lt_or_gt_of_ne hk).imp (fun O=>Or.inr ⟨h,k,O,M⟩) (fun H=>Or.inr ⟨h.symm,k,H,fun j hj=>(M j hj).symm⟩)
     · exact Or.inr (Or.inl h)
    have aK: ∀x y z,l x y→ l y z→ l x z:=by
     rintro x y z (h1|⟨e1,k1,l1,m1⟩) (h2|⟨e2,k2,l2,m2⟩)
     · exact Or.inl (h1.trans h2)
     · exact Or.inl (e2▸h1)
     · exact Or.inl (e1.symm▸h2)
     · refine Or.inr ⟨e1.trans e2,?_⟩
       rcases lt_trichotomy k1 k2 with hk|rfl|hk
       · exact⟨k1,by rwa[←m2 k1 hk],fun j hj=>(m1 j hj).trans (m2 j (hj.trans hk))⟩
       · exact⟨k1,l1.trans l2,fun j hj=>(m1 j hj).trans (m2 j hj)⟩
       · exact⟨k2,by rwa[m1 k2 hk],fun j hj=>(m1 j (hj.trans hk)).trans (m2 j hj)⟩
    by_cases ap:a=m
    · subst ap;exact absurd hm ha
    · rcases af a m ap with O|H
      · refine⟨m,Finset.mem_insert_of_mem hm,fun s hs I=>?_⟩
        rcases Finset.mem_insert.1 hs with rfl|hsS
        · exact O
        · exact G s hsS I
      · refine⟨a,Finset.mem_insert_self a S,fun s hs br=>?_⟩
        rcases Finset.mem_insert.1 hs with rfl|hsS
        · exact absurd rfl br
        · by_cases I:s=m
          · exact I▸H
          · exact aK s m a (G s hsS I) H
private lemma jR{N:ℕ}(a a' b b':Fin N →₀ ℕ)(ha:a=a'∨iE a a')(hb:b=b'∨iE b b')(I:a≠a'∨b≠b'):iE (a+b) (a'+b'):=by
 have G: ∀x y:Fin N →₀ ℕ,jJ (x+y)=jJ x+jJ y:=fun x y=>Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl);let H:(Fin N →₀ ℕ)→(Fin N →₀ ℕ)→Prop:=iE;have B: ∀x x' y,H x x'→H (x+y) (x'+y):=by
  rintro x x' y (h|⟨e,k,l,m⟩)
  · exact Or.inl (by simp only[G];omega)
  · exact Or.inr ⟨by simp only[G,e],k,
     by simp only[Finsupp.add_apply];omega,fun j hj=>by simp only[Finsupp.add_apply,m j hj]⟩
 rcases ha with rfl|ha
 · rcases hb with rfl|hb
   · exact absurd rfl (I.resolve_left (fun h=>h rfl))
   · simpa[add_comm] using B b b' a hb
 · rcases hb with rfl|hb
   · exact B a a' b ha
   · rcases B a a' b ha with h1|⟨e1,k1,l1,m1⟩
     · rcases B b b' a' hb with h2|⟨e2,_,_,_⟩
       · exact Or.inl (h1.trans (by simpa[add_comm] using h2))
       · exact Or.inl (by rw[iK a' b',←e2,iK b a'];exact h1)
     · rcases B b b' a' hb with h2|⟨e2,k2,l2,m2⟩
       · exact Or.inl (by rw[e1,iK a' b];exact(by simpa[add_comm] using h2))
       · refine Or.inr ⟨by rw[e1,iK a' b,e2,iK],?_⟩
         rcases lt_trichotomy k1 k2 with hk|rfl|hk
         · exact⟨k1,by have:=m2 k1 hk;simp only[Finsupp.add_apply] at l1 this ⊢;omega,fun j hj=>by have:=m1 j hj;have:=m2 j (hj.trans hk);simp only[Finsupp.add_apply] at *;omega⟩
         · exact⟨k1,by simp only[Finsupp.add_apply] at l1 l2 ⊢;omega,fun j hj=>by have:=m1 j hj;have:=m2 j hj;simp only[Finsupp.add_apply] at *;omega⟩
         · exact⟨k2,by have:=m1 k2 hk;simp only[Finsupp.add_apply] at l2 this ⊢;omega,fun j hj=>by have:=m1 j (hj.trans hk);have:=m2 j hj;simp only[Finsupp.add_apply] at *;omega⟩
private lemma gp{N:ℕ}{f g:MV (Fin N) C_} (hf:f≠0) (hg:g≠0):(f*g).totalDegree=f.totalDegree+g.totalDegree:=by
 refine dM (bz f g) ?_
 let wt:(Fin N →₀ ℕ)→ℕ:=jJ;let O:(Fin N →₀ ℕ)→(Fin N →₀ ℕ)→Prop:=iE;have M: ∀S:Finset (Fin N →₀ ℕ),S.Nonempty→ ∃m∈S,∀s∈S,s≠m→O s m:=j_;have G: ∀a b:Fin N →₀ ℕ,wt (a+b)=wt a+wt b:=fun a b=>Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl);have I:=@jR N;rcases M f.support (MvPolynomial.support_nonempty.2 hf) with⟨af,a0,H⟩;rcases M g.support (MvPolynomial.support_nonempty.2 hg) with⟨ag,ap,B⟩;have bp:jJ af=f.totalDegree:=dM
  (Finset.le_sup (f:=fun s:Fin N →₀ ℕ=>s.sum fun _ e=>e) a0)
  (Finset.sup_le fun s hs=>if he:s=af then he▸le_rfl else (H s hs he).elim Nat.le_of_lt fun h=>h.1.le)
 have br:jJ ag=g.totalDegree:=dM
  (Finset.le_sup (f:=fun s:Fin N →₀ ℕ=>s.sum fun _ e=>e) ap)
  (Finset.sup_le fun s hs=>if he:s=ag then he▸le_rfl else (B s hs he).elim Nat.le_of_lt fun h=>h.1.le)
 have aK:coeff (af+ag) (f*g)≠0:=by
  rw[MvPolynomial.coeff_mul,e0 (af,ag)]
  · exact bE (a_.1 a0) (a_.1 ap)
  · rintro⟨u,v⟩ huv hne
    rw[Finset.mem_antidiagonal] at huv
    by_cases hu:u∈f.support
    · by_cases hv:v∈g.support
      · have bn:u≠af∨v≠ag:=by
         by_contra h;rw[jI] at h
         exact hne (h8 (au.1 h.1) (au.1 h.2))
        have ab:=I u af v ag
         (if e:u=af then Or.inl e else Or.inr (H u hu e))
         (if e:v=ag then Or.inl e else Or.inr (B v hv e)) bn
        rw[huv] at ab
        rcases ab with h|⟨_,_,l,_⟩
        · exact(lt_irrefl _ h).elim
        · exact(lt_irrefl _ l).elim
      · rw[MvPolynomial.notMem_support_iff.1 hv,bh]
    · rw[MvPolynomial.notMem_support_iff.1 hu,bH]
  · intro h;exact False.elim (h (Finset.mem_antidiagonal.2 rfl))
 rw[←bp,←br,←G]
 exact Finset.le_sup (f:=fun s:Fin N →₀ ℕ=>s.sum fun _ e=>e) (a_.2 aK)
open MvPolynomial (C eval) in
private lemma g7{Λ:Set E4} (hN:Vc (ae (2+2)) Λ 2) {G:E4} (fv:G∈regLocus (ae (2+2)) Λ 2) {I:Ideal A4} (aK:I.IsPrime) (M:Λ={q|∀Q∈I,eval q Q=0}) (cw: ∀{Q},Q∈I↔ ∀q∈Λ,eval q Q=0): ∀F:A4,I≠Ideal.span {F}:=by
 intro F ch;by_cases d1:F=0
 · have hh:Λ=Set.univ:=by
    rw[M];ext q;simp only[aS,iff_true]
    intro Q hQ;rw[ch,d1,Ideal.span_singleton_zero,Submodule.mem_bot] at hQ;simp[hQ]
   have h2:Vb (Set.univ:Set E4) 2 G:=hh▸aQ.1 fv;have h4:Vb (Set.univ:Set E4) (2+2) G:=⟨le_rfl,aS _,Set.univ,Set.univ,fun w=>w-G,fun w=>w+G,bJ,bJ,aS _,ds _,fun _ _=>aS _,fun _ _=>aS _,fun w _=>b_ w G,fun w _=>em w G,(differentiable_id.sub (aV _)).differentiableOn,(differentiable_id.add (aV _)).differentiableOn,fun _ _=>⟨fun _ i hi=>absurd hi (not_le_of_gt i.2),fun _=>aS _⟩⟩;exact absurd (fk h2 h4) (by omega)
 · have d2: ¬IsUnit F:=fun hu=>aK.ne_top (ch.trans (Ideal.span_singleton_eq_top.2 hu));have cV: ∃l:Fin (2+2),pderiv l F≠0:=by
    by_contra he;have eq: ∀i,pderiv i F=0:=fun i=>au.1 fun h=>he ⟨i,h⟩;have O:F=C (coeff 0 F):=by
     ext s;by_cases gn:s=0
     · subst gn;simp
     · have ev: ∃i:Fin (2+2),s i≠0:=by by_contra h;apply gn;ext i;exact au.1 fun hi=>h ⟨i,hi⟩
       rcases ev with⟨i,hb⟩;have hc:=Jy (coeff (s-single i 1)) (eq i);have d3:single i 1≤s:=Finsupp.single_le_iff.2 (dK hb)
       rw[MvPolynomial.coeff_pderiv,tsub_add_cancel_of_le d3,gk] at hc
       have hy:coeff s F=0:=by
        let sd:Fin (2+2) →₀ ℕ:=s-single i 1;have hm:((sd i:C_)+1)≠0:=by exact_mod_cast cg (sd i)
        exact(ca.1 hc).resolve_right hm
       rw[hy,MvPolynomial.coeff_C,aY (Ne.symm gn)]
    have hz:coeff 0 F≠0:=fun h0=>d1 (by rw[O,h0,bm])
    exact d2 (O▸(IsUnit.mk0 _ hz).map C)
   rcases cV with⟨l,af⟩;have hq:(pderiv l F).totalDegree<F.totalDegree:=by
    have hp:0<F.totalDegree:=dK fun h0=>by
     have: ∀s∈F.support,s=0:=fun s hs=>Finsupp.support_eq_empty.1
      (Finset.eq_empty_of_forall_notMem fun i hi=>by
       have ho:=b1 hs;have hb:0<s i:=dK (Finsupp.mem_support_iff.1 hi)
       have:=e4 (f:=fun j=>s j) (fun _ _=>Nat.zero_le _) hi
       rw[Finsupp.sum] at ho;omega)
     have O:F=C (coeff 0 F):=by
      ext s;by_cases hs:s=0
      · subst hs;simp
      · rw[MvPolynomial.coeff_C,aY (Ne.symm hs)]
        exact au.1 fun h=>hs (this s (a_.2 h))
     exact af (by rw[O,MvPolynomial.pderiv_C])
    refine(Finset.sup_le fun s hs=>?_).trans_lt (Nat.sub_lt hp jN)
    rw[a_,MvPolynomial.coeff_pderiv] at hs
    have hI:s+single l 1∈F.support:=a_.2 fun h0=>hs (by simp[h0])
    have ho:=b1 hI;have hR:(s+single l 1).sum (fun _ e=>e)=s.sum (fun _ e=>e)+1:=by rw[Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),Finsupp.sum_single_index rfl]
    omega
   have bK:pderiv l F∉I:=by
    rw[ch,h5];rintro⟨H,hH⟩;have e1:H≠0:=fun h0=>af (by rw[hH,h0,bh])
    have hD:=gp d1 e1;rw[←hH] at hD
    omega
   have e3: ∃q'∈Λ,eval q' (pderiv l F)≠0:=by by_contra h;exact bK (cw.2 fun q' ha=>au.1 fun hn=>h ⟨q',ha,hn⟩)
   rcases e3 with⟨q',ha,hj⟩;have a0:IsOpen {q|eval q (pderiv l F)≠0}:=isOpen_ne.preimage (aF _);rcases mem_closure_iff.1 (hN.2.2.2.2.2 ha) _ a0 hj with⟨B,ab,bp⟩;have db:Λ={q|eval q F=0}:=by
    rw[M];ext q;refine⟨fun h=>h F (ch▸kk rfl),fun h Q hQ=>?_⟩
    rw[ch,h5] at hQ;rcases hQ with⟨R,rfl⟩
    rw[ak,h,bH]
   let L:E4 →ₗ[C_] C_:=(fderiv C_ (fun z=>eval z F) B).toLinearMap;have bn:(ker L:Set E4)⊆holTangentSet Λ B:=by
    intro v hv;let H:C_×C_→C_:=fun z=>eval (B+z.1•v+z.2•Pi.single l 1) F;have hC:D2 H:=fun z=>(bR F _).differentiableAt.comp z
     (((differentiableAt_fst.smul_const v).const_add B).add (differentiableAt_snd.smul_const (Pi.single l 1)))
    have e1:H (0,0)=0:=by
     have cQ:B∈{q|eval q F=0}:=db▸bp.1;simpa[H] using cQ
    have hB:deriv (fun s:C_=>H (0,s)) 0≠0:=by
     have hd:HasDerivAt (fun s:C_=>H (0,s))
      (eval B (pderiv l F)) 0:=by
      have h1:=((bg (0:C_)).smul_const (Pi.single l (1:C_))).const_add B;have hF:=(show D3 (fun w=>eval w F) _
       (B+(0:C_)•Pi.single l 1) by
        simpa using (bR F B).differentiableAt.hasFDerivAt).comp_hasDerivAt 0 h1
      have heqF:(fun s:C_=>H (0,s))=((fun w=>eval w F)∘fun s:C_=>B+s•Pi.single l 1):=by ext s;simp[H]
      rw[heqF];exact hF.congr_deriv (by rw[jd,dE])
     rw[hd.deriv];exact ab
    rcases fj bJ (aS (0,0)) hC.differentiableOn e1 hB with⟨r,_,hG,σ,hr,_,ag,_,hl,hk,cP,_⟩;let φ:C_→C_:=fun t=>σ (t,0);have da:φ 0=0:=hk;have c0:D0 φ (ball 0 r):=fun t ht=>((hl.differentiableAt ((Metric.isOpen_ball.prod bq).mem_nhds
     ⟨ht,av ag⟩)).comp t
     (differentiableAt_id.prodMk (dp 0))).differentiableWithinAt
    have ap: ∀t:C_,‖t‖<r→H (t,φ t)=0:=fun t ht=>(cP t 0 ht (by simpa using ag)).2
    have e2:deriv φ 0=0:=by
     have hf:=(((bg (0:C_)).smul_const v).const_add B).add
      ((c0.differentiableAt (aj 0 hr)).hasDerivAt.smul_const (Pi.single l (1:C_)))
     have eR:=((show D3 (fun w=>eval w F)
      (fderiv C_ (fun w=>eval w F) B)
      (B+(0:C_)•v+φ 0•Pi.single l 1) by
      simpa[da] using (bR F B).differentiableAt.hasFDerivAt
     ).comp_hasDerivAt 0 hf).congr_of_eventuallyEq
      (by filter_upwards[aj (0:C_) hr] with t ht;exact(ap t (by simpa[dist_zero_right] using ht)).symm)
     have h0:=eR.unique (cz 0 0);have hM:fderiv C_ (fun w=>eval w F) B v=0:=hv;simp only[jd,aC,aO,ay,hM,fh,dE] at h0
     exact(ca.1 h0).resolve_right ab
    let γ:C_→E4:=fun t=>B+t•v+φ t•(Pi.single l 1:E4);have br:HasDerivAt γ v 0:=by
     have h1:=((bg (0:C_)).smul_const v).const_add B;have h2:=(c0.differentiableAt (aj 0 hr)).hasDerivAt.smul_const
      (Pi.single l (1:C_):E4)
     exact(h1.add h2).congr_deriv (by simp[e2])
    refine⟨γ,by simp[γ,da],?_,br.differentiableAt,
     by rw[br.hasFDerivAt.fderiv];simp⟩
    filter_upwards[aj (0:C_) hr] with t ht
    rw[db];exact ap t (by simpa[dist_zero_right] using ht)
   rcases bN (aQ.1 bp) with⟨b,hL,hA⟩;have hw:finrank C_ (ker L)≤2:=by
    have hm:=Submodule.finrank_mono
     (fd.2 fun x hx=>hA.symm▸bn hx)
    rwa[Submodule.span_coe_eq_restrictScalars,Submodule.restrictScalars_self,cu hL,Fintype.card_fin] at hm
   have hU:=LinearMap.finrank_range_add_finrank_ker L;have hV:finrank C_ (LinearMap.range L)≤1:=(Submodule.finrank_le _).trans (by simp)
   have hP:finrank C_ E4=4:=by simp
   omega
section
open Polynomial (C X)
private lemma g2:Irreducible (X^2-C (MvPolynomial.X 0^3:A2)):=by
 let A:=A2;let B:PL A:=X^2-C (MvPolynomial.X 0^3);have l:B.Monic:=ks _ bL;have H:B.natDegree=2:=Polynomial.natDegree_X_pow_sub_C;change Irreducible B;refine⟨fun hu=>by have:=Polynomial.natDegree_eq_zero_of_isUnit hu;omega,fun u v G=>?_⟩
 have aK:u≠0:=fun h=>by simp[h] at G;exact l.ne_zero G
 have cw:v≠0:=fun h=>by simp[h] at G;exact l.ne_zero G
 have cV:u.natDegree+v.natDegree=2:=by rw[←eX aK cw,←G,H]
 by_cases ch:u.natDegree=0
 · left;rw[c6 ch] at G ⊢
   have ab:u.coeff 0*v.leadingCoeff=1:=by
    have:=Jy leadingCoeff G
    rw[l.leadingCoeff,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C] at this
    exact this.symm
   exact(IsUnit.of_mul_eq_one _ ab).map C
 · by_cases cQ:v.natDegree=0
   · right;rw[c6 cQ] at G ⊢
     have ab:v.coeff 0*u.leadingCoeff=1:=by
      have:=Jy leadingCoeff G
      rw[l.leadingCoeff,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,cj] at this
      exact this.symm
     exact(IsUnit.of_mul_eq_one _ ab).map C
   · exfalso
     have cP:u.natDegree=1:=by omega
     have br:v.natDegree=1:=by omega
     have I:u=C (u.coeff 0)+C (u.coeff 1)*X:=by
      conv_lhs=>rw[Polynomial.eq_X_add_C_of_natDegree_le_one cP.le]
      ring
     have M:v=C (v.coeff 0)+C (v.coeff 1)*X:=by
      conv_lhs=>rw[Polynomial.eq_X_add_C_of_natDegree_le_one br.le]
      ring
     have a0:u.coeff 1*v.coeff 1=1:=by
      have:=Jy (fun f:PL A=>f.coeff 2) G
      rw[I,M] at this
      have h2:B.coeff 2=1:=by
       have hl:B.coeff B.natDegree=1:=l.leadingCoeff;rwa[H] at hl
      rw[h2] at this
      have ag:((C (u.coeff 0)+C (u.coeff 1)*X)*(C (v.coeff 0)+C (v.coeff 1)*X)).coeff 2=u.coeff 1*v.coeff 1:=by
       have:(C (u.coeff 0)+C (u.coeff 1)*X)*(C (v.coeff 0)+C (v.coeff 1)*X)=C (u.coeff 0*v.coeff 0)+C (u.coeff 0*v.coeff 1+u.coeff 1*v.coeff 0)*X+C (u.coeff 1*v.coeff 1)*X^2:=by simp only[Polynomial.C_add,c8];ring
       rw[this];simp only[cT,a7,Polynomial.coeff_mul_X,bC,jB];simp
      exact ag▸this.symm
     have bp:u.coeff 0*v.coeff 1+u.coeff 1*v.coeff 0=0:=by
      have:=Jy (fun f:PL A=>f.coeff 1) G
      have h1:B.coeff 1=0:=by rw[show B=X^2-C (MvPolynomial.X 0^3) from rfl,jc,bC,aY (by omega:(1:ℕ)≠2),Polynomial.coeff_C_of_ne_zero dN,ck]
      rw[h1,I,M] at this
      have ap:(C (u.coeff 0)+C (u.coeff 1)*X)*(C (v.coeff 0)+C (v.coeff 1)*X)=C (u.coeff 0*v.coeff 0)+C (u.coeff 0*v.coeff 1+u.coeff 1*v.coeff 0)*X+C (u.coeff 1*v.coeff 1)*X^2:=by simp only[Polynomial.C_add,c8];ring
      rw[ap] at this
      simp only[cT,a7,Polynomial.coeff_mul_X,bC,jB,aY (by omega:(1:ℕ)≠2),aY dN,if_true,bh,b4,fh] at this
      exact this.symm
     have bn:u.coeff 0*v.coeff 0= -(MvPolynomial.X 0^3:A):=by
      have:=Jy (fun f:PL A=>f.coeff 0) G
      have h0:B.coeff 0= -(MvPolynomial.X 0^3:A):=by rw[show B=X^2-C (MvPolynomial.X 0^3) from rfl,jc,bC,aY (by omega:(0:ℕ)≠2),Polynomial.coeff_C_zero,zero_sub]
      rw[h0,I,M] at this;simpa using this.symm
     have O:(u.coeff 0*v.coeff 1)^2=(MvPolynomial.X 0:A)^3:=by
      calc (u.coeff 0*v.coeff 1)^2
          = (u.coeff 0*v.coeff 1)*(u.coeff 0*v.coeff 1+u.coeff 1*v.coeff 0)-(u.coeff 1*v.coeff 1)*(u.coeff 0*v.coeff 0):=by ring
        _ = (u.coeff 0*v.coeff 1)*0-(1:A)*(-(MvPolynomial.X 0^3:A)):=by rw[bp,a0,bn]
        _ = (MvPolynomial.X 0:A)^3:=by ring
     have af:u.coeff 0*v.coeff 1≠0:=fun h0=>by
      rw[h0,zero_pow bL] at O
      exact dm 3 (MvPolynomial.X_ne_zero (0:Fin 2)) O.symm
     have bK:=Jy totalDegree O
     rw[sq,gp af af,MvPolynomial.totalDegree_X_pow] at bK
     omega
private def ex:MV (Fin (2+2)) C_ →ₐ[C_] PL (PL A2):=aeval (![C (C (MvPolynomial.X 0)),C X,X,C (C (MvPolynomial.X 1))]:Fin (2+2)→PL (PL A2))
end
section
open MvPolynomial (X)
private def gQ:PL (PL A2) →+* A4:=eval₂RingHom (eval₂RingHom (aeval (![X 0,X 3]:Fin 2→A4)).toRingHom (X 1)) (X 2)
private lemma jS (q:PL (PL A2)):ex (gQ q)=q:=by
 let l:MV (Fin 2) C_ →ₐ[C_] A4:=aeval (![X 0,X 3] :
  Fin 2→A4)
 let B:=eval₂RingHom l.toRingHom (X 1);have hA: ∀b:A2,ex (l b)=Polynomial.C (Polynomial.C b):=by
  intro b;induction b using MvPolynomial.induction_on with
 |C c=>change ex (l (algebraMap C_ _ c))=_;rw[AlgHom.commutes,AlgHom.commutes];rfl
 |add b₁ b₂ h1 h2=>rw[aC,aC,h1,h2,aC,aC]
 |mul_X b₁ j h1 =>
   have hj:ex (l (X j))=Polynomial.C (Polynomial.C (X j)):=by
    fin_cases j
    · exact(Jy ex (ax _ 0)).trans (ax _ 0)
    · exact(Jy ex (ax _ 3)).trans (ax _ 3)
   rw[ak,ak,h1,hj,←c8,←c8]
 have h1: ∀r:PL A2,ex (B r)=Polynomial.C r:=by
  intro r;induction r using Polynomial.induction_on' with
 |add r₁ r₂ ha hb=>rw[aC,aC,ha,hb,aC]
 |monomial k a =>
   rw[←a3,ak,c2,show B (Polynomial.C a)=l a from bv _ _,show B Polynomial.X=X 1 from dH _ _,ak,c2,hA a,show ex (X 1)=Polynomial.C Polynomial.X from ax _ 1,←c2,←ak]
 induction q using Polynomial.induction_on' with
|add r₁ r₂ ha hb=>rw[aC,aC,ha,hb]
|monomial n r =>
  rw[←a3,ak,c2,show gQ (Polynomial.C r)=B r from bv _ _,show gQ Polynomial.X=X 2 from dH _ _,ak,c2,h1 r,show ex (X 2)=Polynomial.X from ax _ 2]
private lemma j4(z:A4):gQ (ex z)=z:=by
 induction z using MvPolynomial.induction_on with
|C c =>
  change gQ (ex (algebraMap C_ _ c))=_
  rw[AlgHom.commutes];simp[gQ,MvPolynomial.algebraMap_eq]
|add z₁ z₂ h1 h2=>rw[aC,aC,h1,h2]
|mul_X z₁ i h1 =>
  have hi:gQ (ex (X i))=X i:=by
   fin_cases i
   · change gQ (ex (X 0))=X 0
     rw[show ex (X 0)=_ from ax _ 0]
     exact(bv _ _).trans ((bv _ _).trans (ax _ 0))
   · change gQ (ex (X 1))=X 1
     rw[show ex (X 1)=_ from ax _ 1]
     exact(bv _ _).trans (dH _ _)
   · change gQ (ex (X 2))=X 2
     rw[show ex (X 2)=_ from ax _ 2]
     exact dH _ _
   · change gQ (ex (X 3))=X 3
     rw[show ex (X 3)=_ from ax _ 3]
     exact(bv _ _).trans ((bv _ _).trans (ax _ 1))
  rw[ak,ak,h1,hi]
end
private def f_:A4 ≃ₐ[C_] PL (PL A2) where
 toFun:=ex
 invFun:=gQ
 left_inv:=j4
 right_inv:=jS
 map_mul':=ak ex
 map_add':=aC ex
 commutes':=ex.commutes
section
open Polynomial (C X)
private lemma gR{R:Type}[CommRing R](a b:R): ∀(n:ℕ) (q:PL R),q.natDegree≤n→ ∃(u:PL R) (r:R),C (a^n)*q=u*(C a*X+C b)+C r∧(n=0→ u=0)∧(0<n→ u.natDegree<n)
|0,q,hq =>
  ⟨0,q.coeff 0,by
   conv_lhs=>rw[Polynomial.eq_C_of_natDegree_le_zero hq]
   rw[jG,iJ,gJ,bH,fh],fun _=>rfl,fun h=>absurd h (lt_irrefl 0)⟩
|n+1,q,hq=>by
  by_cases ab:q.natDegree≤n
  · rcases gR a b n q ab with⟨u,r,heq,H,B⟩;refine⟨C a*u,a*r,?_,fun h=>absurd h (cg n),fun _=>?_⟩
    · have h1:C (a^(n+1))*q=C a*(C (a^n)*q):=by rw[pow_succ',c8,bF]
      rw[h1,heq,j2,←bF,←c8]
    · by_cases l:n=0
      · subst l;rw[H rfl,bh,Polynomial.natDegree_zero];exact Nat.zero_lt_one
      · exact(a9 a u).trans_lt ((B (dK l)).trans (Nat.lt_succ_self n))
  · let c:R:=q.coeff (n+1);let p:PL R:=C a*X+C b;let q':PL R:=C a*q-C c*X^n*p;have G:q'.natDegree≤n:=by
     refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm=>?_
     have I:q'=C a*(q-C c*X^(n+1))-C (c*b)*X^n:=by dsimp only[q',p];rw[c8,pow_succ'];ring
     rw[I,jc,a7,jc,a7,bC,a7,bC,aY (by omega:m≠n),bh,ck]
     by_cases M:m=n+1
     · subst M;simp[c]
     · have O:q.degree<((m:ℕ):WithBot ℕ):=(Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.2 hq)).trans_lt (WithBot.coe_lt_coe.2 (show n+1<m by omega))
       rw[aY M,bh,ck,ka O,bh]
    rcases gR a b n q' G with⟨u',r,heq,H,B⟩;refine⟨u'+C (a^n*c)*X^n,r,?_,fun h=>absurd h (cg n),fun _=>?_⟩
    · have h1:C (a^(n+1))*q=C (a^n)*q'+C (a^n*c)*X^n*p:=by dsimp only[q'];rw[pow_succ',c8,c8];ring
      rw[h1,heq];ring
    · refine(es _ _).trans_lt (max_lt ?_ ?_)
      · by_cases l:n=0
        · subst l;rw[H rfl,Polynomial.natDegree_zero];exact Nat.zero_lt_one
        · exact(B (dK l)).trans (Nat.lt_succ_self n)
      · exact(Polynomial.natDegree_C_mul_X_pow_le _ n).trans_lt (Nat.lt_succ_self n)
private lemma iw{D:Type}[CommRing D][IsDomain D]{l a:D}(H:Prime l)(bK: ¬l∣a)(b:D) (J:Ideal (PL D)) (br:J.IsPrime) (O:C l∈J) (G:C a*X+C b∉J) (ab: ∀r:D,(∃u:PL D,u*(C a*X+C b)+C r∈J)→ l∣r) (q:PL D) (cQ:q∈J):C l∣q:=by
 let I:PL D:=C a*X+C b;suffices hall: ∀(n:ℕ) (f:PL D),f.natDegree≤n→ f∈J→C l∣f from hall q.natDegree q le_rfl cQ
 intro n;induction n using Nat.strong_induction_on with
|h n ih =>
  intro f ch cV;rcases gR a b n f ch with⟨u,r,heq,bp,a0⟩;have ag:C (a^n)*f∈J:=J.mul_mem_left _ cV;have af:l∣r:=ab r ⟨u,heq▸ag⟩;have B:C l∣C r:=by rcases af with⟨w,rfl⟩;exact⟨C w,c8⟩
  have aK:C r∈J:=by rcases B with⟨cw,cP⟩;rw[cP,cj];exact J.mul_mem_left cw O
  have bn:u*I∈J:=by
   have hs:u*I=C (a^n)*f-C r:=eq_sub_of_add_eq heq.symm
   rw[hs];exact J.sub_mem ag aK
  have M:C l∣u:=by
   by_cases hn:n=0
   · rw[bp hn];exact dvd_zero (C l)
   · exact ih u.natDegree (a0 (dK hn)) u le_rfl ((br.mem_or_mem bn).resolve_right G)
  have ap:C l∣C (a^n)*f:=by rw[heq];exact dvd_add (M.mul_right I) B
  refine(Polynomial.C_dvd_iff_dvd_coeff l f).2 fun k=>?_
  have hk:=(Polynomial.C_dvd_iff_dvd_coeff l (C (a^n)*f)).1 ap k
  rw[a7] at hk
  exact(H.dvd_or_dvd hk).resolve_left fun h=>bK (H.dvd_of_dvd_pow h)
end
open MvPolynomial (X eval) in
private lemma gS{Λ:Set E4} (hH:Vc (ae (2+2)) Λ 2) {kF:E4} (hV:kF∈regLocus (ae (2+2)) Λ 2) (ag:ah⊆Λ):Λ=ah:=by
 refine Set.Subset.antisymm ?_ ag
 let I:Ideal A4 :=
  { carrier:={Q|∀q∈Λ,eval q Q=0}
    add_mem':=fun ha hb q hq=>by rw[aC,ha q hq,hb q hq,b4]
    zero_mem':=fun _ _=>bm _
    smul_mem':=fun r _ hx q hq=>by rw[ay,ak,hx q hq,bh]}
 have M:I.IsPrime:=by
  refine⟨fun h1=>?_,fun {Q₁ Q₂} h12=>?_⟩
  · rcases hH.1 with⟨q,hq⟩;have k1:(1:A4)∈I:=h1▸Submodule.mem_top;have ky:eval q (1:A4)=0:=k1 q hq
    rw[iJ] at ky;exact dN ky
  · have kM:Λ⊆{q|eval q Q₁=0}∪{q|eval q Q₂=0}:=fun q hq=>ca.1 (by simpa[map_mul] using h12 q hq)
    have hz: ∀R:A4,(ae (2+2)).isZariskiClosed {q|eval q R=0}:=fun R=>⟨{R},by ext q;simp⟩
    exact(hH.2.2.1 _ _ (hz Q₁) (hz Q₂) kM).imp (fun h q hq=>h hq) (fun h q hq=>h hq)
 have gn:Λ={q|∀Q∈I,eval q Q=0}:=by
  rcases hH.2.1 with⟨FΛ,hM⟩;ext q;refine⟨fun hq Q hQ=>hQ q hq,fun h=>?_⟩
  rw[hM];exact fun Q hQ=>h Q fun r hr=>by rw[hM] at hr;exact hr Q hQ
 have ab:=g7 hH hV M gn (fun {_}=>Iff.rfl);obtain ⟨H₀,e3,he⟩: ∃H∈I,H≠0:=by
  by_contra h;refine ab 0 (dM (fun Q hQ=>?_) ?_)
  · rw[au.1 fun hn=>h ⟨Q,hQ,hn⟩];exact kg _
  · rw[Ideal.span_singleton_eq_bot.2 rfl];exact bot_le
 have kv: ¬IsUnit H₀:=fun hu=>M.ne_top (Ideal.eq_top_of_isUnit_mem I e3 hu);rcases WfDvdMonoid.exists_factors H₀ he with⟨hl,eq,ev⟩;have hv:hl.prod∈I:=by rcases ev.symm with⟨u,hu⟩;rw[←hu];exact I.mul_mem_right (u:A4) e3
 obtain ⟨F,hF,kO⟩: ∃F∈hl,F∈I:=by
  have:=(M.multiset_prod_mem_iff_exists_mem hl).1 hv
  exact this
 have hI:Irreducible F:=eq F hF;obtain ⟨G,kY,k2⟩: ∃G∈I,¬(F∣G):=by
  by_contra h;refine ab F (dM (fun Q hQ=>?_) ?_)
  · rw[h5];exact au.1 fun hn=>h ⟨Q,hQ,hn⟩
  · rw[Ideal.span_singleton_le_iff_mem];exact kO
 let A:=A2;let cV:A →ₐ[C_] A4:=aeval (![X 0,X 3]:Fin 2→A4);let i0:PL A →+* A4:=eval₂RingHom cV.toRingHom (X 1);let hB:PL (PL A) →+* A4:=eval₂RingHom i0 (X 2);let eR:A4 ≃ₐ[C_] PL (PL A):=f_;have bK: ∀q,eR.symm q=hB q:=fun _=>rfl;let J:Ideal (PL (PL A)):=I.map eR.toRingHom;have B: ∀q,q∈J↔eR.symm q∈I:=fun q=>by
  constructor
  · intro hq;refine Submodule.span_induction (p:=fun x _=>eR.symm x∈I) (by rintro _ ⟨Q,hQ,rfl⟩;simpa using hQ) (by simp)
     (fun _ _ _ _ h1 h2=>by rw[aC];exact I.add_mem h1 h2)
     (fun r x _ hx=>by rw[ay,ak];exact I.mul_mem_left _ hx) hq
  · intro hq;have hm:=Ideal.mem_map_of_mem eR.toRingHom hq;rwa[show eR.toRingHom (eR.symm q)=q from eR.apply_symm_apply q] at hm
 have bp:J.IsPrime:=by
  refine⟨fun h1=>M.ne_top (Ideal.eq_top_of_isUnit_mem I ((B 1).1 (h1▸Submodule.mem_top)) (by simp)),fun {a b} hab=>?_⟩
  rw[B,ak] at hab;exact(M.mem_or_mem hab).imp (B a).2 (B b).2
 have kG: ∀q:PL (PL A),q∈J→ ∀t s:C_,eval (ad t s) (eR.symm q)=0:=fun q hq t s=>(B q).1 hq _ (ag ⟨t,s,rfl⟩);let lb:A →+* (C_→C_→C_) :=
  { toFun:=fun a t s=>eval (![t^2,2*s]:E2) a
    map_one':=by ext;simp
    map_mul':=fun _ _=>by ext;simp
    map_zero':=by ext;simp
    map_add':=fun _ _=>by ext;simp}
 have a0: ∀(q:PL (PL A)) (t s:C_),eval (ad t s) (eR.symm q)=(eval₂RingHom
  (eval₂RingHom (eval (![t^2,2*s]:E2)) (t^3))
  (-3*t*s)) q:=fun q t s=>by
  induction q using Polynomial.induction_on' with
 |add r₁ r₂ h1 h2=>rw[aC,aC,aC,h1,h2]
 |monomial n r =>
   rw[←a3,ak,c2,ak,c2,ak,c2]
   have hX:eval (ad t s) (eR.symm Polynomial.X)= -3*t*s:=by simp[bK,hB,ad]
   have hW: ∀u:PL A,eval (ad t s) (eR.symm (Polynomial.C u))=eval₂RingHom (eval (![t^2,2*s]:E2))
    (t^3) u:=fun u=>by
    induction u using Polynomial.induction_on' with
   |add u₁ u₂ hu1 hu2=>rw[aC,aC,aC,aC,hu1,hu2]
   |monomial k a =>
     rw[←a3,ak,c2,ak,c2,ak,c2,ak,c2]
     have kS: ∀b:A,eR.symm (Polynomial.C (Polynomial.C b))=cV b:=fun b=>by rw[bK];exact(bv _ _).trans (bv _ _)
     have ha: ∀b:A,eval (ad t s) (cV b)=eval (![t^2,2*s]:E2) b:=fun b=>by
      induction b using MvPolynomial.induction_on with
     |C c=>rw[du,show (MvPolynomial.C c:A)=algebraMap C_ A c from rfl,AlgHom.commutes,bw,du]
     |add b₁ b₂ hb1 hb2=>rw[aC,aC,aC,hb1,hb2]
     |mul_X b₁ j hb1 =>
       rw[ak,ak,ak,hb1];congr 1
       fin_cases j
       · change eval _ (cV (X 0))=eval _ (X 0)
         rw[show cV (X 0)=_ from ax _ 0];simp[ad]
       · change eval _ (cV (X 1))=eval _ (X 1)
         rw[show cV (X 1)=_ from ax _ 1];simp[ad]
     have kW:eR.symm (Polynomial.C Polynomial.X)=X 1:=by rw[bK];exact(bv _ _).trans (dH _ _)
     rw[kS a,ha a,kW];simp[ad,Polynomial.eval₂_C,Polynomial.eval₂_X]
   simp[hW r,hX]
 have d1: ∀a:A,(∀t s:C_,eval (![t^2,2*s]:E2) a=0)→ a=0:=fun a ha=>by
  by_contra k9;rcases eK k9 0 one_pos with⟨z,_,kR⟩;have kz:(Polynomial.X^2-Polynomial.C (z 0)).degree=2:=Polynomial.degree_X_pow_sub_C two_pos (z 0);rcases Complex.exists_root (by rw[kz];norm_num) with⟨t,ht⟩
  have k6:t^2=z 0:=cl.1 (by simpa using ht)
  have kV:(![t^2,2*(z 1/2)]:E2)=z:=by
   ext i;fin_cases i
   · exact k6
   · dsimp;ring
  exact kR (kV▸ha t (z 1/2))
 let l:PL A:=Polynomial.X^2-Polynomial.C (X 0^3);have aK:l.Monic:=ks _ bL;have hR:l.natDegree=2:=Polynomial.natDegree_X_pow_sub_C;have af: ∀r:PL A,(∀t s:C_,eval (ad t s) (eR.symm (Polynomial.C r))=0)→ l∣r:=fun r hr=>by
  let rem:PL A:=r %ₘ l;have hL:rem+l*(r /ₘ l)=r:=Polynomial.modByMonic_add_div r l;have db:rem=Polynomial.C (rem.coeff 0)+Polynomial.C (rem.coeff 1)*Polynomial.X:=by
   have hi:l.degree=2:=Polynomial.degree_X_pow_sub_C two_pos _;have kT:rem.degree<2:=hi▸Polynomial.degree_modByMonic_lt r aK;ext n;rcases n with _|_|n
   · simp
   · simp
   · simp only[cT,a7,Polynomial.coeff_X,jB,aY (by omega:n+2≠0),aY (by omega:1≠n+2),bh,b4]
     have k_:(2:WithBot ℕ)≤((n+2:ℕ):WithBot ℕ):=WithBot.coe_le_coe.2 (Nat.le_add_left 2 n)
     rw[ka (kT.trans_le k_)]
  have ap: ∀t s:C_,eval (![t^2,2*s]:E2) (rem.coeff 0)+t^3*eval (![t^2,2*s]:E2) (rem.coeff 1)=0:=by
   intro t s;have h0:=hr t s;rw[a0] at h0;simp only[Polynomial.coe_eval₂RingHom,bv] at h0;rw[←hL,jU,jV] at h0
   have kN:Polynomial.eval₂ (eval (![t^2,2*s]:E2))
    (t^3) l=0:=by
    dsimp only[l]
    rw[Polynomial.eval₂_sub,Polynomial.eval₂_X_pow,bv,c2,bI]
    dsimp;ring
   rw[kN,bH,b4,db,jU,jV,bv,bv,dH,cj _ (t^3)] at h0;exact h0
  have kA:rem.coeff 1=0:=d1 _ fun t s=>by
   by_cases ht:t=0
   · subst ht;have hc:Continuous fun u:C_=>eval (![u^2,2*s]:E2) (rem.coeff 1):=(aF _).comp (eY fun j=>by
      fin_cases j
      · exact continuous_id.pow 2
      · exact aq)
     have kB: ∀n:ℕ,eval
      (![(((n+1:ℕ):C_)⁻¹)^2,2*s]:E2) (rem.coeff 1)=0:=fun n=>by
      let u:C_:=((n+1:ℕ):C_)⁻¹;have hu:2*u^3≠0:=bE bL
       (dm 3 (ix (dc.2 (cg n))))
      have hp:=ap u s;have hm:=ap (-u) s;have ho:(-u)^2=u^2:=by ring
      rw[ho] at hm
      exact aI hu (by linear_combination hp-hm)
     have k8:Tendsto (fun n:ℕ=>((n+1:ℕ):C_)⁻¹) atTop (nhds 0):=(Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (bU 1)))).congr
      fun n=>by simp
     exact cm ((hc.continuousAt (x:=0)).tendsto.comp k8) (a6.congr fun n=>(kB n).symm)
   · have hp:=ap t s;have hm:=ap (-t) s;have ho:(-t)^2=t^2:=by ring
     rw[ho] at hm
     exact aI (bE bL (dm 3 ht)) (by linear_combination hp-hm)
  have d3:rem.coeff 0=0:=d1 _ fun t s=>by have:=ap t s;rw[kA,bm,bh,b4] at this;exact this
  have h4:rem=0:=by rw[db,d3,kA];simp
  refine⟨r /ₘ l,?_⟩;conv_lhs=>rw[←hL]
  rw[h4,fh]
 have e1:Irreducible l:=g2;have bn:Prime l:=jL.1 e1;have O: ∀r:PL A,r≠0→Polynomial.C r∈J→Polynomial.C l∈J:=by
  intro r k7 kw;have kD: ∀n:ℕ,∀s:PL A,s≠0→ s.natDegree≤n→ ∃(k:ℕ) (c0:PL A),s=l^k*c0∧ ¬(l∣c0):=by
   intro n;induction n with
  |zero =>
    intro s hP kU;refine⟨0,s,by simp,fun ⟨w,hw⟩=>?_⟩
    have hf:w≠0:=fun h=>hP (by rw[hw,h,bh])
    have:=hw▸eX aK.ne_zero hf;omega
  |succ n ih =>
    intro s hP kU;by_cases hd:l∣s
    · rcases hd with⟨w,rfl⟩;have hf:w≠0:=fun h=>hP (by rw[h,bh])
      have kQ:w.natDegree≤n:=by have:=eX aK.ne_zero hf;omega
      rcases ih w hf kQ with⟨k,c0,rfl,kt⟩;exact⟨k+1,c0,by ring,kt⟩
    · exact⟨0,s,by simp,hd⟩
  rcases kD r.natDegree r k7 le_rfl with⟨k,c0,rfl,kt⟩
  rw[ak,c2] at kw
  rcases bp.mem_or_mem kw with hpk|hs₀J
  · exact bp.mem_of_pow_mem k hpk
  · exact absurd (af c0 (kG _ hs₀J)) kt
 have br:Polynomial.C l∈J:=by
  let f:=eR F;let g:=eR G;have kL:f∈J:=(B f).2 (by simpa[f] using kO)
  have kI:g∈J:=(B g).2 (by simpa[g] using kY)
  have cw:Irreducible f:=(MulEquiv.irreducible_iff eR.toRingEquiv.toMulEquiv).2 hI;have kx: ¬(f∣g):=fun ⟨w,hw⟩=>k2 ⟨eR.symm w,by
   apply eR.injective;rw[ak,eR.apply_symm_apply];exact hw⟩
  have k3:g≠0:=fun h0=>kx (h0▸dvd_zero f);by_cases kC:f.natDegree=0
  · have kE:=c6 kC;have d3:f.coeff 0≠0:=fun h=>cw.ne_zero (by rw[kE,h,bm])
    exact O (f.coeff 0) d3 (kE▸kL)
  · by_cases kK:g.natDegree=0
    · have ku:=c6 kK;have d3:g.coeff 0≠0:=fun h=>k3 (by rw[h,bm] at ku;exact ku)
      exact O (g.coeff 0) d3 (ku▸kI)
    · have hy:0<f.natDegree:=dK kC;have hU:0<g.natDegree:=dK kK;let det:PL A:=(dh f.natDegree g.natDegree (fun k=>f.coeff k) (fun k=>g.coeff k)).det;have hG:Polynomial.C det∈J:=(Ideal.span_le.2 (by rintro _ (rfl|rfl);exact kL;exact kI))
       (jm f g hy hU le_rfl le_rfl)
      have da:f.IsPrimitive:=Polynomial.isPrimitive_iff_isUnit_of_C_dvd.2 fun r hr=>by
       rcases hr with⟨w,hw⟩;rcases cw.isUnit_or_isUnit hw with hW|hw_u
       · exact Polynomial.isUnit_C.1 hW
       · have:=Polynomial.natDegree_eq_zero_of_isUnit hw_u
         have la:=hw▸a9 r w;omega
      have hj:det≠0:=fun h0=>by
       let K₁:=FractionRing (PL A);let ι:=algebraMap (PL A) K₁;have k4:(dh f.natDegree g.natDegree
        (fun k=>(f.map ι).coeff k) (fun k=>(g.map ι).coeff k)).det=0:=by
        have hm:=hO ι f.natDegree g.natDegree
         (fun k=>f.coeff k) (fun k=>g.coeff k)
        have hN:ι det=0:=by rw[h0,bm]
        rw[hm] at hN
        exact(Jy Matrix.det (by congr 1<;>(ext k;simp[Function.comp,Polynomial.coeff_map]))).trans hN
       have kJ:(f.map ι).coeff f.natDegree≠0:=by
        rw[ct];intro hc;exact cw.ne_zero (Polynomial.leadingCoeff_eq_zero.1 (IsFractionRing.injective (PL A) K₁ (hc.trans (bm ι).symm)))
       have kX:=d6 hy bu
        kJ bu k4
       have hk:Irreducible (f.map ι):=(Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map da).1 cw;exact kX (gG hk fun hd=>kx (Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map da hd))
      exact O det hj hG
 let cP:A:=2*X 0;let cQ:PL (PL A):=Polynomial.C (Polynomial.C cP)*Polynomial.X+Polynomial.C (Polynomial.C (3*X 1)*Polynomial.X);have hh: ∀t s:C_,eval (ad t s) (eR.symm cQ)=0:=fun t s=>by rw[a0];simp[cQ,cP];ring
 have hs:cQ∈J:=by
  by_contra d2;have ch: ¬(l∣Polynomial.C cP):=fun ⟨w,hw⟩=>by
   have h0:(Polynomial.C cP:PL A).natDegree=0:=Polynomial.natDegree_C cP;have hf:w≠0:=fun h=>by
    rw[h,bh] at hw
    have d3:=Jy (fun f:PL A=>eval (![1,0]:E2) (f.coeff 0)) hw;simp[cP] at d3
   have kP:l.natDegree=2:=Polynomial.natDegree_X_pow_sub_C;have hd:=eX bn.ne_zero hf
   rw[←hw,h0,kP] at hd;omega
  have hC: ∀r:PL A,(∃u:PL (PL A),u*cQ+Polynomial.C r∈J)→ l∣r:=by
   rintro r ⟨u,huJ⟩;refine af r fun t s=>?_
   have h1:eval (ad t s) (eR.symm (u*cQ+Polynomial.C r))=0:=((B _).1 huJ) (ad t s) (ag ⟨t,s,rfl⟩)
   rw[aC,ak,aC,ak,hh t s,bh,fh] at h1
   exact h1
  obtain ⟨H,k0,kH⟩: ∃H∈I,¬(eR.symm (Polynomial.C l)∣H):=by
   by_contra h;refine ab (eR.symm (Polynomial.C l)) (dM (fun Q hQ=>?_) ?_)
   · rw[h5];exact au.1 fun hn=>h ⟨Q,hQ,hn⟩
   · rw[Ideal.span_singleton_le_iff_mem];exact(B _).1 br
  have kZ:eR H∈J:=(B (eR H)).2 (by rw[AlgEquiv.symm_apply_apply];exact k0)
  rcases iw bn ch (Polynomial.C (3*X 1)*Polynomial.X) J bp br d2 hC (eR H) kZ with⟨w,hw⟩;refine kH ⟨eR.symm w,?_⟩
  have h1:=Jy eR.symm hw;rwa[AlgEquiv.symm_apply_apply,ak] at h1
 let P₁:A4:=X 1^2-X 0^3;let P₂:A4:=MvPolynomial.C 2*X 0*X 2+MvPolynomial.C 3*X 1*X 3;let P₃:A4:=MvPolynomial.C 4*X 2^2-MvPolynomial.C 9*X 0*X 3^2;have e2:P₁∈I:=by
  have:eR.symm (Polynomial.C l)=P₁:=by
   apply eR.injective;rw[AlgEquiv.apply_symm_apply]
   dsimp only[P₁,l,eR];have h1:f_ (X 1)=Polynomial.C Polynomial.X:=ax _ 1;have h0:f_ (X 0)=Polynomial.C (Polynomial.C (X 0)):=ax _ 0;simp only[et,c2,h1,h0]
  exact this▸(B _).1 br
 have fv:P₂∈I:=by
  have:eR.symm cQ=P₂:=by
   apply eR.injective;rw[AlgEquiv.apply_symm_apply]
   dsimp only[P₂,cQ,cP,eR];have h0:f_ (X 0)=Polynomial.C (Polynomial.C (X 0)):=ax _ 0;have h1:f_ (X 1)=Polynomial.C Polynomial.X:=ax _ 1;have h2:f_ (X 2)=Polynomial.X:=ax _ 2;have h3:f_ (X 3)=Polynomial.C (Polynomial.C (X 1)):=ax _ 3;simp only[aC,ak,h0,h1,h2,h3,map_ofNat];ring
  exact this▸(B _).1 hs
 have hA:(X 0:A4)∉I:=fun h=>(iI C_) (by simpa[ad] using h (ad 1 0) (ag ⟨1,0,rfl⟩))
 have hD:P₃∈I:=by
  have k5:X 0^2*P₃=(MvPolynomial.C 2*X 0*X 2-MvPolynomial.C 3*X 1*X 3)*P₂+MvPolynomial.C 9*X 3^2*P₁:=by simp only[P₁,P₂,P₃,map_ofNat];ring
  have hm:X 0^2*P₃∈I:=k5▸I.add_mem (I.mul_mem_left _ fv) (I.mul_mem_left _ e2);exact(M.mem_or_mem hm).resolve_left fun h=>hA (M.mem_of_pow_mem 2 h)
 intro q hq;rw[c3]
 have h1:=e2 q hq;have h2:=fv q hq;have h3:=hD q hq;simp only[P₁,P₂,P₃,et,aC,ak,c2,bI,du] at h1 h2 h3
 exact⟨cl.1 h1,cl.1 h3,by linear_combination h2⟩
private def b5 (z:E2):ℤ:= -indicator dl (fun _=>(1:ℤ)) z-indicator ({0}:Set E2) (fun _=>(1:ℤ)) z
open MvPolynomial (X) in
private lemma gW:b5∈CF (ae 2):=by
 have h1:indicator dl (fun _=>(1:ℤ))∈CF (ae 2):=jD ⟨dl,.of_zariskiClosed gE.2.1,rfl⟩;have l:(ae 2).isZariskiClosed ({0}:Set E2):=⟨{X 0,X 1},by
  ext z;constructor
  · rintro rfl P (rfl|rfl)<;>simp
  · intro h;ext i;fin_cases i
    · simpa using h (X 0) (Or.inl rfl)
    · simpa using h (X 1) (Or.inr rfl)⟩
 have h2:indicator ({0}:Set E2) (fun _=>(1:ℤ))∈CF (ae 2):=jD ⟨{0},.of_zariskiClosed l,rfl⟩;have heq:b5= -indicator dl (fun _=>(1:ℤ))+ -indicator ({0}:Set E2) (fun _=>(1:ℤ)):=by ext z;simp[b5,sub_eq_add_neg]
 rw[heq];exact(CF (ae 2)).add_mem ((CF (ae 2)).neg_mem h1) ((CF (ae 2)).neg_mem h2)
private lemma bV:b5 0= -2∧(∀z∈dl,z≠0→ b5 z= -1)∧(∀z,z∉dl→ b5 z=0):=by
 have B:(0:E2)∈dl:=by simp[dl]
 refine⟨by simp[b5,B],fun z hz l=>by simp[b5,hz,l],fun z hz=>?_⟩
 have l:z≠0:=fun h=>hz (h▸B);simp[b5,hz,l]
private lemma fW{c:V1 E2 2} (hc:(ae 2).isHolChart c) {q:E4} (hp:aa.proj q∈c.dom) {g:E2→C_} (I: ∀i:Fin 2,fderiv C_ g 0 (Pi.single i 1)=aa.covector c q i) (v:E2):fderiv C_ g 0 (fderiv C_ c.toFun (aa.proj q) v)=q 2*v 0+q 3*v 1:=by
 let w:=fderiv C_ c.toFun (aa.proj q) v;have hw:w= ∑i:Fin 2,w i•Pi.single i (1:C_):=by ext j;simp[Pi.single_apply]
 have h1:fderiv C_ g 0 w= ∑i:Fin 2,aa.covector c q i*w i:=by
  conv_lhs=>rw[hw]
  simp[map_smul,I,mul_comm]
 have H:=aa.covector_change (cb 2) c (d_ 2) hc q ⟨trivial,hp⟩ v;have l:c.toFun∘(cb 2).invFun=c.toFun:=funext fun z=>by simp[cb,aD]
 have B:(cb 2).toFun (aa.proj q)=aa.proj q:=ck _
 rw[l,B] at H
 rw[h1,H]
 have G: ∀i:Fin 2,aa.covector (cb 2) q i=q (natAdd 2 i):=by
  intro i;have hf: ∀z,fderiv C_ (cb 2).invFun z=ContinuousLinearMap.id C_ E2:=fun z=>((b0 z).add_const (0:E2)).fderiv;simp only[aa,hf,ContinuousLinearMap.id_apply]
  fin_cases i<;>simp[Fin.sum_univ_two,natAdd]
 simp[Fin.sum_univ_two,G,natAdd]
private lemma ga:IsCharacteristicCycle aa ⟨b5,gW⟩ (single ⟨ah,aB⟩ 1):=by
 let L₀:LagCycle aa:=single ⟨ah,aB⟩ 1;have hL: ∀(q:E4) (c:V1 E2 2),q∈cp 0→q 2≠0→(ae 2).isHolChart c→ aa.proj q∈c.dom→ c.toFun (aa.proj q)=0→ ∀(W:Set E2) (g:E2→C_),IsOpen W→W⊆c.cod→(0:E2)∈W→D0 g W→ g 0=0→(∀i:Fin 2,fderiv C_ g 0 (Pi.single i 1)=aa.covector c q i)→ ∃ε₀:R_,0<ε₀∧ ∀ε:R_,0<ε→ε≤ε₀→ ∃δ₀:R_,0<δ₀∧ ∀δ:C_,0< ‖δ‖→ ‖δ‖≤δ₀→(0:ℤ)=b5 (aa.proj q)-eulerIntegral
  {x:E2|x∈c.dom∧euclidNormSq (c.toFun x)≤ε^2∧g (c.toFun x)=δ} b5:=by
  intro q c lA lg hc hp aK W g hW cQ ab hg hM hl;have bK:aa.proj q=0:=by
   ext i;fin_cases i
   · exact lA.1
   · exact lA.2
  have eq:ar 0=0:=by ext i;fin_cases i<;>simp[ar]
  let γ:C_→E2:=fun w=>c.toFun (ar (0+w));have kT:ar 0∈c.dom:=by rw[eq,←bK];exact hp
  have kG:c.toFun (ar 0)=0:=by rw[eq];exact bK▸aK
  rcases f5 0 hc kT kG hW cQ ab hg bJ trivial with⟨bn,H,cP,M,_,_⟩;have af: ∀w∈ball (0:C_) bn,deriv γ w=fderiv C_ c.toFun (ar w) ![2*w,3*w^2]:=fun w hw=>by
   have hd:HasDerivAt γ (fderiv C_ c.toFun (ar (0+w))
    ![2*(0+w),3*(0+w)^2]) w:=(hc.1.differentiableAt (c.isOpen_dom.mem_nhds
    (cP w (by simpa[dist_zero_right] using hw)).1.1)).hasFDerivAt.comp_hasDerivAt w
    (dk 0 w)
   simpa using hd.deriv
  have kw:deriv γ 0=0:=by
   have:=af 0 (av H)
   have kF:(![(2:C_)*0,3*(0:C_)^2]:E2)=0:=by ext i;fin_cases i<;>simp
   rw[this,kF,bm]
  have kL:deriv (deriv γ) 0=fderiv C_ c.toFun 0 ![2,0]:=by
   have lU:=(eo c.isOpen_dom hc.1).differentiableAt
    (c.isOpen_dom.mem_nhds (bK▸hp))
   have h1:HasDerivAt (fun w:C_=>fderiv C_ c.toFun (ar w))
    (fderiv C_ (fderiv C_ c.toFun) 0 0) 0:=by
    have k0:HasDerivAt ar 0 0:=by
     have:=dk 0 0
     have kF:(![2*((0:C_)+0),3*((0:C_)+0)^2]:E2)=0:=by ext i;fin_cases i<;>simp
     have lP:(fun u:C_=>ar (0+u))=ar:=funext fun u=>by simp
     rw[lP,show (![2*((0:C_)+0),3*((0:C_)+0)^2]:E2)=0 from kF] at this
     exact this
    exact(show D3 (fderiv C_ c.toFun) _ (ar 0) from eq.symm▸lU.hasFDerivAt).comp_hasDerivAt 0 k0
   have h2:HasDerivAt (fun w:C_=>(![2*w,3*w^2]:E2)) ![2,0] 0:=by
    have hh:D3 (fun w:C_=>(![2*w,3*w^2]:E2))
     (pi fun i:Fin 2=>smulRight (1:C_ →L[C_] C_) (![(2:C_),0] i)) 0:=de.2 fun i=>by
     fin_cases i
     · exact(((bg (0:C_)).const_mul 2).congr_deriv (by simp)).hasFDerivAt
     · exact((((bg (0:C_)).pow 2).const_mul 3).congr_deriv (by simp)).hasFDerivAt
    simpa using hh.hasDerivAt
   have lz:=(h1.clm_apply h2).congr_of_eventuallyEq
    (by filter_upwards[aj (0:C_) H] with w hw;exact af w hw)
   have kF:(![(2:C_)*0,3*(0:C_)^2]:E2)=0:=by ext i;fin_cases i<;>simp
   simpa[eq,kF] using lz.deriv
  have ku:deriv (fun w=>g (γ w)) 0=0:=by
   have lb:γ 0=0:=by simp[γ,eq,←bK,aK]
   have lo:D3 g (fderiv C_ g 0) (γ 0):=lb.symm▸(hg.differentiableAt (hW.mem_nhds ab)).hasFDerivAt;have hd:=lo.comp_hasDerivAt 0 (M.differentiableAt (aj 0 H)).hasDerivAt;change deriv (g∘γ) 0=0;rw[hd.deriv,kw,bm]
  have lm:deriv (deriv (fun w=>g (γ w))) 0≠0:=by
   rw[eV hW ab hg H M (by rw[fh];exact kG),kw,bm,fh,kL,show fderiv C_ c.toFun 0=fderiv C_ c.toFun (aa.proj q) by rw[bK],fW hc hp hl]
   simpa using bE bL lg
  rcases fI 0 hc kT kG hW cQ ab hg hM ku lm bJ trivial with⟨ε₀,ch,hj⟩;refine⟨ε₀,ch,fun ε he ag=>?_⟩
  rcases hj ε he ag with⟨δ₀,bp,da⟩;refine⟨δ₀,bp,fun δ e3 db=>?_⟩
  rcases da δ e3 db with⟨e2,kC,kY,hR,lj,h3,k2,_,_,hI,kM,c0⟩
  rw[eq] at hI kM
  rw[bK,bV.1,d0 kY hR lj (bV.2.1 e2 h3 hI) (bV.2.1 kC k2 kM) (fun x h4 k8 k5=>bV.2.2 x fun hV=>(c0 x h4 hV).elim k8 k5)];omega
 have hD: ∀(q:E4) (c:V1 E2 2),aa.proj q∉dl→(ae 2).isHolChart c→ aa.proj q∈c.dom→ c.toFun (aa.proj q)=0→ ∀(W:Set E2) (g:E2→C_),IsOpen W→W⊆c.cod→(0:E2)∈W→ ∃ε₀:R_,0<ε₀∧ ∀ε:R_,0<ε→ε≤ε₀→ ∃δ₀:R_,0<δ₀∧ ∀δ:C_,0< ‖δ‖→ ‖δ‖≤δ₀→(0:ℤ)=b5 (aa.proj q)-eulerIntegral
  {x:E2|x∈c.dom∧euclidNormSq (c.toFun x)≤ε^2∧g (c.toFun x)=δ} b5:=by
  intro q c hB hc hp aK W g _ cQ ab;have lf:IsClosed dl:=d5 ((ai 1).pow 2) ((ai 0).pow 3);have l0:ContinuousAt c.invFun 0:=hc.2.continuousOn.continuousAt (c.isOpen_cod.mem_nhds (cQ ab));have li:c.invFun 0=aa.proj q:=by rw[←aK];exact c.left_inv _ hp
  rcases bb.1 (l0.preimage_mem_nhds (li.symm▸lf.isOpen_compl.mem_nhds hB)) with⟨kD,hz,hj⟩;refine⟨kD/2,dn hz,fun ε he ag=>⟨1,one_pos,fun δ _ _=>?_⟩⟩
  rw[bV.2.2 _ hB,cF _ b5 fun x hx=>bV.2.2 x (by
   have lI:dist (c.toFun x) 0<kD:=by
    rw[ac]
    exact((dj he.le hx.2.1).trans ag).trans_lt (cH hz)
   have hm:c.invFun (c.toFun x)∈dlᶜ:=hj lI;rwa[c.left_inv x hx.1] at hm)];simp
 intro Λ;by_cases hC:Λ.1=ah
 ·
  have lG:L₀ Λ=1:=by
   have:Λ=⟨ah,aB⟩:=eE hC;simp[L₀,this]
  let Ω:Set E4:={q∈ah|q 0≠0∧q 3≠0};have kt:regLocus (ae (2+2)) Λ.1 2=ah\{0}:=by rw[hC,bO]
  refine⟨Ω,fun q ⟨hG,hq0,_⟩=>kt.symm▸⟨hG,fun h=>hq0 (by rw[dw.1 h];rfl)⟩,?_,?_,?_⟩
  · have ho:IsOpen {q:E4|q 0≠0∧q 3≠0}:=(isOpen_ne.preimage (ai 0)).inter (isOpen_ne.preimage (ai 3))
    rw[isOpen_induced_iff]
    refine⟨{q|q 0≠0∧q 3≠0},ho,?_⟩
    ext ⟨q,hq⟩;exact⟨fun h=>⟨(kt▸hq).1,h⟩,fun h=>h.2⟩
  · intro q hq;rcases (kt▸hq).1 with⟨t,s,rfl⟩;let tn:ℕ→C_:=fun n=>if t=0 then ((n+1:ℕ):C_)⁻¹ else t;let sn:ℕ→C_:=fun n=>if s=0 then ((n+1:ℕ):C_)⁻¹ else s;have hA:Tendsto (fun n:ℕ=>((n+1:ℕ):C_)⁻¹) atTop (nhds 0):=(Complex.continuous_ofReal.continuousAt.tendsto.comp
     (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (bU 1)))).congr
     fun n=>by simp
    have lZ:Tendsto tn atTop (nhds t):=by
     by_cases ht:t=0
     · subst ht;simpa[tn] using hA
     · simp[tn,ht]
    have lY:Tendsto sn atTop (nhds s):=by
     by_cases hs:s=0
     · subst hs;simpa[sn] using hA
     · simp[sn,hs]
    refine mem_closure_of_tendsto ((ee.continuous.continuousAt.tendsto).comp (lZ.prodMk_nhds lY)) (aN fun n=>⟨⟨tn n,sn n,rfl⟩,?_,?_⟩)
    · have kz:tn n≠0:=by
       by_cases ht:t=0
       · dsimp only[tn];rw[bP ht];exact ix (dc.2 (cg n))
       · dsimp only[tn];rw[aY ht];exact ht
      exact dm 2 kz
    · have kz:sn n≠0:=by
       by_cases hs:s=0
       · dsimp only[sn];rw[bP hs];exact ix (dc.2 (cg n))
       · dsimp only[sn];rw[aY hs];exact hs
      exact bE bL kz
  · rintro _ c ⟨⟨l,s₀,rfl⟩,hq0,hq3⟩ hc hp aK W g hW cQ ab hg hM hl htrans;have d1:l≠0:=fun h=>hq0 (by simp[ad,h])
    have lS:s₀≠0:=fun h=>hq3 (by simp[ad,h])
    let q:=ad l s₀;have I:aa.proj q=ar l:=by ext i;fin_cases i<;>rfl
    let γ:C_→E2:=fun w=>c.toFun (ar (l+w));have kA:ar l≠0:=fun h=>d1 (e6.1 (Jy (· 0) h));rcases f5 l hc (I▸hp) (I▸aK) hW cQ ab hg isOpen_compl_singleton kA with⟨bn,H,cP,M,_,_⟩;have af: ∀w∈ball (0:C_) bn,deriv γ w=fderiv C_ c.toFun (ar (l+w))
     ![2*(l+w),3*(l+w)^2]:=fun w hw=>((hc.1.differentiableAt (c.isOpen_dom.mem_nhds
     (cP w (by simpa[dist_zero_right] using hw)).1.1)).hasFDerivAt.comp_hasDerivAt w
     (dk l w)).deriv
    let B:E2:=deriv γ 0;have ev:B=fderiv C_ c.toFun (ar l) ![2*l,3*l^2]:=by simpa[B] using af 0 (av H)
    have d2:B≠0:=fun h0=>by
     have hs:=cZ hc (I▸hp) ![2*l,3*l^2]
     rw[←ev,h0,bm] at hs
     exact bE bL d1 (by simpa using (Jy (· 0) hs).symm)
    have fv:γ 0=0:=by dsimp only[γ];rw[b4,←I];exact aK
    have ku:deriv (fun w=>g (γ w)) 0=0:=by
     have hd:=(show D3 g (fderiv C_ g 0) (γ 0) from fv.symm▸(hg.differentiableAt (hW.mem_nhds ab)).hasFDerivAt).comp_hasDerivAt 0
      (M.differentiableAt (aj 0 H)).hasDerivAt
     change deriv (g∘γ) 0=0;rw[hd.deriv];change fderiv C_ g 0 B=0
     rw[ev,←I,fW hc hp hl]
     dsimp[q,ad];ring
    have lm:deriv (deriv (fun w=>g (γ w))) 0≠0:=by
     intro k9;let ξ:C_→E2:=fun w=>aa.covector c (ad (l+w) s₀);have hi:D0 ξ (ball 0 bn):=fun w hw=>by
      have kZ: ‖w‖<bn:=by simpa[dist_zero_right] using hw
      have kR:γ w∈c.cod:=cQ (cP w kZ).2;have kv:=(eo c.isOpen_cod hc.2).differentiableAt
       (c.isOpen_cod.mem_nhds kR)
      have ld:D1 (fun u=>fderiv C_ c.invFun (γ u)) w:=kv.comp w (M.differentiableAt (Metric.isOpen_ball.mem_nhds hw));refine(differentiableAt_pi.2 fun i=>?_).differentiableWithinAt
      have kJ:(fun u=>ξ u i) =ᶠ[nhds w] fun u=> ∑j:Fin 2,ad (l+u) s₀ (natAdd 2 j)*fderiv C_ c.invFun (γ u) (Pi.single i 1) j:=by
       filter_upwards[Metric.isOpen_ball.mem_nhds hw] with u hu
       have l3: ‖u‖<bn:=by simpa[dist_zero_right] using hu
       dsimp only[ξ,aa,γ];have lW:(fun k:Fin 2=>ad (l+u) s₀ (castAdd 2 k))=ar (l+u):=by ext k;fin_cases k<;>rfl
       rw[lW]
      exact DifferentiableAt.congr_of_eventuallyEq (by
       refine DifferentiableAt.fun_sum fun j _=>DifferentiableAt.mul ?_ ?_
       · exact((Q0 (φ:=fun _:Fin (2+2)=>C_) (natAdd 2 j)).differentiableAt.comp w (ee.differentiableAt.comp w ((differentiableAt_id.const_add l).prodMk (dp s₀))))
       · exact(aR j).differentiableAt.comp w (ld.clm_apply (dp _))) kJ
     have hb: ∀w∈ball (0:C_) bn,∑i:Fin 2,ξ w i*deriv γ w i=0:=by
      intro w hw;have kZ: ‖w‖<bn:=by simpa[dist_zero_right] using hw
      have kU:aa.proj (ad (l+w) s₀)=ar (l+w):=by ext i;fin_cases i<;>rfl
      have hP:=aa.covector_change (cb 2) c (d_ 2) hc
       (ad (l+w) s₀) ⟨trivial,kU.symm▸(cP w kZ).1.1⟩
       ![2*(l+w),3*(l+w)^2]
      have ls:c.toFun∘(cb 2).invFun=c.toFun:=funext fun z=>by simp[cb,aD]
      have ly:(cb 2).toFun (aa.proj (ad (l+w) s₀))=ar (l+w):=(ck _).trans kU
      rw[ls,ly,←af w hw] at hP
      refine hP.trans ?_
      have lX: ∀z,fderiv C_ (cb 2).invFun z=ContinuousLinearMap.id C_ E2:=fun z=>((b0 z).add_const (0:E2)).fderiv;simp only[aa,lX,ContinuousLinearMap.id_apply,al,dr,natAdd,ad]
      dsimp;ring
     have kS:D0 (deriv γ) (ball 0 bn):=fun w hw=>(DifferentiableOn.analyticAt M
      (Metric.isOpen_ball.mem_nhds hw)).deriv.differentiableAt.differentiableWithinAt
     have a0: ∑i:Fin 2,(deriv (fun w=>ξ w i) 0*B i+ξ 0 i*deriv (deriv γ) 0 i)=0:=by
      have kB:HasDerivAt (fun w=> ∑i:Fin 2,ξ w i*deriv γ w i)
       (∑i:Fin 2,(deriv (fun w=>ξ w i) 0*B i+ξ 0 i*deriv (deriv γ) 0 i)) 0:=HasDerivAt.fun_sum fun i _=>by
       have h1:HasDerivAt (fun w=>ξ w i) (deriv (fun w=>ξ w i) 0) 0:=(((Q0 (φ:=fun _:Fin 2=>C_) i).differentiableAt.comp 0
        (hi.differentiableAt (aj 0 H))) :
        D1 (fun w=>ξ w i) 0).hasDerivAt
       have h2:HasDerivAt (fun w=>deriv γ w i) (deriv (deriv γ) 0 i) 0:=by
        have hd:=(kS.differentiableAt (aj 0 H)).hasDerivAt;exact(((Q0 (φ:=fun _:Fin 2=>C_) i).hasFDerivAt (x:=deriv γ 0)).comp_hasDerivAt 0 hd)
       exact h1.mul h2
      exact(kB.congr_of_eventuallyEq (by filter_upwards[aj (0:C_) H] with w hw;exact(hb w hw).symm)).unique (cz 0 0)
     let gn:E2:=fun i=>deriv (fun w=>ξ w i) 0;have br:ξ 0=aa.covector c q:=by simp[ξ,q]
     have lq: ∀i:Fin 2,fderiv C_ g 0 (Pi.single i 1)=aa.covector c q i:=hl;have kP:fderiv C_ g 0 (deriv (deriv γ) 0)= ∑i:Fin 2,ξ 0 i*deriv (deriv γ) 0 i:=by
      have hw:deriv (deriv γ) 0= ∑i:Fin 2,deriv (deriv γ) 0 i•Pi.single i 1:=by ext j;simp[Pi.single_apply]
      conv_lhs=>rw[hw]
      rw[eF,br]
      refine aJ rfl fun i _=>?_
      rw[aO,ay,lq i,cj]
     have lQ:(0:C_)=fderiv C_ (fderiv C_ g) 0 B B+(∑i:Fin 2,ξ 0 i*deriv (deriv γ) 0 i):=by rw[←kP,←eV hW ab hg H M fv];exact k9.symm
     let η:E2:=fun i=>fderiv C_ (fderiv C_ g) 0 B (Pi.single i 1)-gn i;have cw: ∑i:Fin 2,η i*B i=0:=by
      have lT:fderiv C_ (fderiv C_ g) 0 B B= ∑i:Fin 2,fderiv C_ (fderiv C_ g) 0 B (Pi.single i 1)*B i:=by
       have hv:B= ∑i:Fin 2,B i•Pi.single i 1:=by ext j;simp[Pi.single_apply]
       conv_lhs=>arg 2;rw[hv]
       rw[eF];simp[map_smul,mul_comm]
      simp only[η,kb,jX,←lT]
      rw[cU] at a0
      have lL:(∑i:Fin 2,gn i*B i)+(∑i:Fin 2,ξ 0 i*deriv (deriv γ) 0 i)=0:=a0;have lV:(0:C_)=fderiv C_ (fderiv C_ g) 0 B B+(∑i:Fin 2,ξ 0 i*deriv (deriv γ) 0 i):=lQ;linear_combination -lV-lL
     have ap: ∑i:Fin 2,ξ 0 i*B i=0:=hb 0 (av H);have kx:ξ 0 0≠0∨ξ 0 1≠0:=by
      by_contra h;rw[jI] at h
      have lR:=au.1 h.1;have lJ:=au.1 h.2;have hP:=aa.covector_change (cb 2) c (d_ 2) hc q
       ⟨trivial,hp⟩ (Pi.single 1 1)
      simp only[al,←br,lR,lJ,bH,b4] at hP
      have:q 3=0:=by
       have hf: ∀z,fderiv C_ (cb 2).invFun z=ContinuousLinearMap.id C_ E2:=fun z=>((b0 z).add_const (0:E2)).fderiv;simp only[aa,hf,ContinuousLinearMap.id_apply] at hP
       simpa[Fin.sum_univ_two,natAdd] using hP.symm
      exact hq3 this
     obtain ⟨a,ha⟩: ∃a:C_,η=a•ξ 0:=by
      simp only[al] at cw ap
      have kX:η 0*ξ 0 1 - η 1*ξ 0 0=0:=by
       by_cases kV:B 0≠0
       · exact aI kV (by linear_combination ξ 0 1*cw - η 1*ap)
       · have lv:B 1≠0:=fun h1=>d2 (by
          ext i;fin_cases i;exact au.1 kV;exact h1)
         exact aI lv (by linear_combination -ξ 0 0*cw+η 0*ap)
      rcases kx with h0|h1
      · refine⟨η 0/ξ 0 0,?_⟩;ext i;fin_cases i
        · simp[div_mul_cancel₀ _ h0]
        · dsimp;apply aI h0
          rw[←bF,ci _ h0];linear_combination -kX
      · refine⟨η 1/ξ 0 1,?_⟩;ext i;fin_cases i
        · dsimp;apply aI h1
          rw[←bF,ci _ h1];linear_combination kX
        · simp[div_mul_cancel₀ _ h1]
     let φ:E4→E4:=fun r=>cotPair (c.toFun (aa.proj r)) (aa.covector c r);let Tq:=holTangentSet (φ '' (Λ.1∩aa.proj ⁻¹' c.dom)) (φ q);have lh:cotPair B gn∈Tq:=by
      let O:C_→E4:=fun w=>φ (ad (l+w) s₀);have cV: ∀w,O w=cotPair (γ w) (ξ w):=fun w=>by dsimp only[O,φ,γ,ξ];congr 1;congr 1;ext i;fin_cases i<;>rfl
      have hh:D3 O (pi fun k:Fin (2+2)=>smulRight (1:C_ →L[C_] C_) (cotPair B gn k)) 0:=de.2 fun k=>by
       have h1:=(M.differentiableAt (aj 0 H)).hasDerivAt;fin_cases k
       · have h0:HasDerivAt (fun w=>O w 0) (B 0) 0:=by
          simp only[cV,cotPair,Fin.isValue]
          exact((Q0 (φ:=fun _:Fin 2=>C_) 0).hasFDerivAt (x:=γ 0)).comp_hasDerivAt 0 h1
         exact h0.hasFDerivAt
       · have h0:HasDerivAt (fun w=>O w 1) (B 1) 0:=by
          simp only[cV,cotPair,Fin.isValue]
          exact((Q0 (φ:=fun _:Fin 2=>C_) 1).hasFDerivAt (x:=γ 0)).comp_hasDerivAt 0 h1
         exact h0.hasFDerivAt
       · have h0:HasDerivAt (fun w=>O w 2) (gn 0) 0:=(((Q0 (φ:=fun _:Fin 2=>C_) 0).differentiableAt.comp 0 (hi.differentiableAt (aj 0 H))):D1 (fun w=>ξ w 0) 0).hasDerivAt;exact h0.hasFDerivAt
       · have h0:HasDerivAt (fun w=>O w 3) (gn 1) 0:=(((Q0 (φ:=fun _:Fin 2=>C_) 1).differentiableAt.comp 0 (hi.differentiableAt (aj 0 H))):D1 (fun w=>ξ w 1) 0).hasDerivAt;exact h0.hasFDerivAt
      refine⟨O,by simp[O,q],?_,hh.differentiableAt,
       by rw[hh.fderiv];ext k;fin_cases k<;>simp⟩
      filter_upwards[aj (0:C_) H] with w hw
      refine⟨ad (l+w) s₀,⟨hC.symm▸⟨l+w,s₀,rfl⟩,?_⟩,rfl⟩
      have lM:aa.proj (ad (l+w) s₀)=ar (l+w):=by ext i;fin_cases i<;>rfl
      change aa.proj _∈c.dom;rw[lM];exact(cP w (by simpa[dist_zero_right] using hw)).1.1
     have k1:cotPair 0 (ξ 0)∈Tq:=by
      let eR:C_→E4:=fun w=>cotPair 0 ((1+w)•ξ 0);have hh:D3 eR (pi fun k:Fin (2+2)=>smulRight (1:C_ →L[C_] C_) (cotPair 0 (ξ 0) k)) 0:=de.2 fun k=>by
       have h1:HasDerivAt (fun w:C_=>1+w) 1 0:=by simpa using (bg (0:C_)).const_add 1
       fin_cases k
       · exact(cz (0:C_) (0:C_)).hasFDerivAt
       · exact(cz (0:C_) (0:C_)).hasFDerivAt
       · exact((h1.mul_const (ξ 0 0)).congr_deriv (gJ _)).hasFDerivAt
       · exact((h1.mul_const (ξ 0 1)).congr_deriv (gJ _)).hasFDerivAt
      have kW:c.toFun (aa.proj q)=0:=aK;refine⟨eR,by ext k;simp only[eR,φ,kW,br];fin_cases k<;>simp[cotPair,addCases],?_,hh.differentiableAt,
       by rw[hh.fderiv];ext k;fin_cases k<;>simp⟩
      filter_upwards with w
      refine⟨aa.fiberSmul (1+w) q,⟨hC.symm▸⟨l,(1+w)*s₀,by
       ext k;fin_cases k;rfl;rfl;(dsimp[aa,cotPair,addCases,q,ad];ring);(dsimp[aa,cotPair,addCases,q,ad];ring)⟩,
       by simpa[aa.proj_fiberSmul] using hp⟩,?_⟩
      ext k;simp only[φ,aa.proj_fiberSmul,kW,aa.covector_fiberSmul c hc (1+w) q hp];fin_cases k <;>
       simp[br,eR,cotPair]
     let R:=LinearMap.range (fderiv C_ (diffGraphMap g) 0).toLinearMap;let ST:=span C_ Tq;have kQ:fderiv C_ (diffGraphMap g) 0 B∈R ⊓ ST:=by
      refine⟨⟨B,rfl⟩,?_⟩
      have heq:fderiv C_ (diffGraphMap g) 0 B=cotPair B gn+a•cotPair 0 (ξ 0):=by
       rw[e9 hW ab hg B]
       have lw: ∀i,fderiv C_ (fderiv C_ g) 0 B (Pi.single i 1)=gn i+a*ξ 0 i:=fun i=>by have:=Jy (· i) ha;dsimp[η] at this;linear_combination this
       ext k;fin_cases k<;>simp[cotPair,addCases,lw]
      rw[heq]
      exact ST.add_mem (bt lh) (ST.smul_mem a (bt k1))
     have lk:fderiv C_ (diffGraphMap g) 0 B≠0:=fun h0=>d2 (by
      rw[e9 hW ab hg B] at h0
      ext i;fin_cases i
      · exact Jy (· 0) h0
      · exact Jy (· 1) h0)
     have ln:1≤finrank C_ ↥(R ⊓ ST):=by
      have:Nontrivial ↥(R ⊓ ST):=⟨⟨⟨_,kQ⟩,0,fun h=>lk (Jy Subtype.val h)⟩⟩;exact Module.finrank_pos
     have lE:finrank C_ ↥R≤2:=(LinearMap.finrank_range_le _).trans (by simp)
     have lC:finrank C_ ↥ST≤2:=by
      rcases aa.cotChart c hc with⟨C,lD,ky,_,kE⟩;have lu:φ '' (Λ.1∩aa.proj ⁻¹' c.dom)=C.toFun '' (Λ.1∩C.dom):=by rw[←ky];exact Set.image_congr fun r hr=>(kE r hr.2).symm
      have hG:q∈C.dom:=ky.symm▸hp;have k4:Vb Λ.1 2 q:=hC.symm▸(bo (Or.inl d1)).1;have k7:Vb (φ '' (Λ.1∩aa.proj ⁻¹' c.dom)) 2 (φ q):=by
       rw[lu,show φ q=C.toFun q from(kE q hG).symm]
       exact(cc lD hG).2 k4
      rcases bN k7 with⟨b,la,k6⟩;have:ST=span C_ (Set.range b):=by
       change span C_ Tq=_;have lx:(span C_ (Set.range b):Set _)=Tq:=k6
       rw[←lx,Submodule.span_span]
      rw[this,cu la,Fintype.card_fin]
     have l2:=Submodule.finrank_sup_add_finrank_inf_eq R ST;have l1:finrank C_ ↥(R ⊔ ST)=4:=by
      change finrank C_ ↥(LinearMap.range _ ⊔ span C_ _)=4
      rw[htrans,finrank_top];simp
     omega
    rcases fI l hc (I▸hp) (I▸aK) hW cQ ab hg hM ku lm isOpen_compl_singleton kA with⟨ε₀,ch,hj⟩;refine⟨ε₀,ch,fun ε he ag=>?_⟩
    rcases hj ε he ag with⟨δ₀,bp,da⟩;refine⟨δ₀,bp,fun δ e3 db=>?_⟩
    rcases da δ e3 db with⟨e2,kC,kY,hR,lj,h3,k2,hI,kM,_,_,c0⟩;have lF:b5 (aa.proj q)= -1:=I▸bV.2.1 _ (ef.symm▸⟨l,rfl⟩) kA;change L₀ _ = b5 (aa.proj q)-eulerIntegral _ _
    rw[lG,lF,d0 kY hR lj (bV.2.1 e2 h3 hI) (bV.2.1 kC k2 kM) (fun x h4 k8 k5=>bV.2.2 x fun hV=>(c0 x h4 hV).elim k8 k5)];omega
 ·
  have lN:L₀ Λ=0:=gc fun h=>hC (Jy Subtype.val h);let L₁:Set E4:={q|q 0=0∧q 1=0∧q 2=0};have d3:IsClosed L₁:=(d5 (ai 0) aq).inter
   ((d5 (ai 1) aq).inter (d5 (ai 2) aq))
  have lc:IsClosed ah:=by
   have:ah={q|q 1^2=q 0^3∧2*q 0*q 2+3*q 1*q 3=0∧4*q 2^2=9*q 0*q 3^2}:=by rw[c3];ext q;exact⟨fun ⟨a,b,c⟩=>⟨a,c,b⟩,fun ⟨a,c,b⟩=>⟨a,b,c⟩⟩
   rw[this]
   exact(d5 ((ai 1).pow 2) ((ai 0).pow 3)).inter ((d5 (((continuous_const.mul (ai 0)).mul (ai 2)).add ((continuous_const.mul (ai 1)).mul (ai 3))) aq).inter (d5 (continuous_const.mul ((ai 2).pow 2)) ((continuous_const.mul (ai 0)).mul ((ai 3).pow 2))))
  let Ω:Set E4:=regLocus (ae (2+2)) Λ.1 2\(ah∪L₁);refine⟨Ω,Set.sdiff_subset,?_,?_,?_⟩
  · rw[isOpen_induced_iff]
    refine⟨(ah∪L₁)ᶜ,(lc.union d3).isOpen_compl,?_⟩
    ext ⟨q,hq⟩;exact⟨fun h=>⟨hq,h⟩,fun h=>h.2⟩
  · intro lp hQ
    rw[mem_closure_iff];intro U hU kH;by_contra kK;have lB:U∩regLocus (ae (2+2)) Λ.1 2⊆ah∪L₁:=fun q ⟨hqU,hqr⟩=>au.1 fun hn=>kK ⟨q,hqU,hqr,hn⟩;have kI: ∃i0∈U∩regLocus (ae (2+2)) Λ.1 2,i0∉L₁:=by
     by_contra c0;have ll:U∩regLocus (ae (2+2)) Λ.1 2⊆L₁:=fun q hq=>au.1 fun hn=>c0 ⟨q,hq,hn⟩;have hN:holTangentSet Λ.1 lp⊆L₁:=by
      rintro v ⟨γ,fv,hγΛ,M,rfl⟩;have k_: ∀ᶠ t:C_ in nhds 0,γ t∈U∩regLocus (ae (2+2)) Λ.1 2:=cL (M.continuousAt.preimage_mem_nhds (fv.symm▸hU.mem_nhds kH))
       (by
        have kN: ∀ᶠ q in nhds (γ 0),q∈Λ.1→Vb Λ.1 2 q:=fv.symm▸fD (aQ.1 hQ);filter_upwards[M.continuousAt.eventually kN,hγΛ] with t ht htΛ
        exact aQ.2 (ht htΛ))
      have e1: ∀k:Fin (2+2),(∀q∈L₁,q k=0)→ fderiv C_ γ 0 1 k=0:=fun k hk=>by
       have hc:=(((Q0 (φ:=fun _:Fin (2+2)=>C_)
        k).hasFDerivAt (x:=γ 0)).comp 0 M.hasFDerivAt).congr_of_eventuallyEq
        (by filter_upwards[k_] with t ht;exact(hk _ (ll ht)).symm)
       simpa using Jy (fun L=>L 1) (hc.unique (b2 (0:C_) 0))
      exact⟨e1 0 fun _ h=>h.1,e1 1 fun _ h=>h.2.1,e1 2 fun _ h=>h.2.2⟩
     rcases bN (aQ.1 hQ) with⟨b,la,k6⟩;let SL:Submodule C_ E4:=span C_ ({Pi.single (3:Fin (2+2)) 1}:Set _);have lK:span C_ (Set.range b)≤SL:=fd.2 fun x hx=>by
      rcases hN (k6▸bt hx) with⟨h0,h1,h2⟩;have:x=x 3•Pi.single (3:Fin (2+2)) 1:=by ext k;fin_cases k<;>simp[h0,h1,h2]
      rw[this];exact SL.smul_mem _ (bt rfl)
     have h1:=Submodule.finrank_mono lK
     rw[cu la,Fintype.card_fin] at h1
     have h2:finrank C_ ↥SL≤1:=by
      have lr:=finrank_span_le_card (R:=C_) ({Pi.single (3:Fin (2+2)) (1:C_)}:Set E4)
      rw[Set.toFinset_singleton,Finset.card_singleton] at lr;exact lr
     exact absurd (h1.trans h2) (by omega)
    rcases kI with⟨i0,⟨kO,hy⟩,hq₁L⟩;have hH:i0≠0:=fun h0=>hq₁L (by simp[L₁,h0])
    exact hC (gS Λ.2.1 hy (gP Λ.2.1 hy hH (hU.inter d3.isOpen_compl) ⟨kO,hq₁L⟩ fun q ⟨⟨hqU,k3⟩,hqr⟩=>(lB ⟨hqU,hqr⟩).resolve_right k3))
  · intro q c ⟨_,hnot⟩ hc hp aK W g hW cQ ab hg hM hl _
    rw[lN]
    have hG:q∉ah:=fun h=>hnot (Or.inl h);have k3:q∉L₁:=fun h=>hnot (Or.inr h);by_cases hB:aa.proj q∈dl
    · by_cases bK:aa.proj q=0
      · have lg:q 2≠0:=fun h2=>k3 ⟨Jy (· 0) bK,Jy (· 1) bK,h2⟩;exact hL q c ⟨Jy (· 0) bK,Jy (· 1) bK⟩ lg hc hp aK W g hW cQ ab hg hM hl
      · rcases ef▸hB with⟨l,G⟩;have d1:l≠0:=fun h0=>bK (by rw[←G,h0];ext i;fin_cases i<;>simp[ar])
        have hF:q 2*(2*l)+q 3*(3*l^2)≠0:=fun h0=>hG
         ⟨l,q 3/2,by
          ext k;fin_cases k
          · exact(Jy (· 0) G).symm
          · exact(Jy (· 1) G).symm
          · dsimp[ad];apply aI d1
            linear_combination h0/2
          · dsimp[ad];ring⟩
        have ku:deriv (fun w=>g (c.toFun (ar (l+w)))) 0≠0:=by
         have M:HasDerivAt (fun w=>c.toFun (ar (l+w)))
          (fderiv C_ c.toFun (ar l) ![2*l,3*l^2]) 0:=by
          have h0:=(hc.1.differentiableAt
           (c.isOpen_dom.mem_nhds (by rw[b4,G];exact hp))).hasFDerivAt.comp_hasDerivAt 0
           (dk l 0)
          rw[b4] at h0;exact h0
         have lO:HasDerivAt (fun w=>g (c.toFun (ar (l+w))))
          (fderiv C_ g 0 (fderiv C_ c.toFun (ar l) ![2*l,3*l^2])) 0:=(show D3 g (fderiv C_ g 0) (c.toFun (ar (l+0))) from(show c.toFun (ar (l+0))=0 by rw[b4,G,aK]).symm▸(hg.differentiableAt (hW.mem_nhds ab)).hasFDerivAt).comp_hasDerivAt 0 M
         rw[lO.deriv,G,fW hc hp hl]
         simpa using hF
        have kA:ar l≠0:=G.symm▸bK;rcases iu l hc (G▸hp) (G▸aK) hW cQ ab hg hM ku isOpen_compl_singleton kA with⟨ε₀,ch,hj⟩;refine⟨ε₀,ch,fun ε he ag=>?_⟩
        rcases hj ε he ag with⟨δ₀,bp,da⟩;refine⟨δ₀,bp,fun δ e3 db=>?_⟩
        rcases da δ e3 db with⟨e2,hR,h3,hI,_,c0⟩;change (0:ℤ)=b5 (aa.proj q)-eulerIntegral _ _
        rw[bV.2.1 _ hB bK,gH hR (bV.2.1 e2 h3 hI) (fun x h4 lH=>bV.2.2 x fun hV=>lH (c0 x h4 hV))];omega
    · exact hD q c hB hc hp aK W g hW cQ ab
private lemma fs(G B b₀ l μ:C_) :
 let g:E2→C_:=fun w=>G*w 0+B*w 1+(μ/2)*(b₀*w 0+l*w 1)^2
 D2 g∧g 0=0∧(∀i:Fin 2,fderiv C_ g 0 (Pi.single i 1)= ![G,B] i)∧(∀v:E2,fderiv C_ (diffGraphMap g) 0 v=cotPair v ![μ*b₀*(b₀*v 0+l*v 1),μ*l*(b₀*v 0+l*v 1)])∧(∀u v:E2,fderiv C_ (fderiv C_ g) 0 u v=μ*(b₀*u 0+l*u 1)*(b₀*v 0+l*v 1)):=by
 intro g;let p0:=Q0 (φ:=fun _:Fin 2=>C_) 0;let p1:=Q0 (φ:=fun _:Fin 2=>C_) 1;let L:E2 →L[C_] C_:=b₀•p0+l•p1;have H: ∀w,D3 g ((G•p0+B•p1)+(μ*L w)•L) w:=fun w=>by
  have h1:=(p0.hasFDerivAt (x:=w)).const_mul G;have h2:=(p1.hasFDerivAt (x:=w)).const_mul B;have hL:D3 L L w:=L.hasFDerivAt;have h3:=(hL.pow 2).const_mul (μ/2);exact((h1.add h2).add h3).congr_fderiv (aw fun v=>by
   simp[L,p0,p1];ring)
 have M:D2 g:=fun w=>(H w).differentiableAt;have O:D3 (fderiv C_ g) ((μ•L).smulRight L) 0:=by
  have h1:D3 (fun w=>(G•p0+B•p1)+(μ*L w)•L)
   ((μ•L).smulRight L) 0:=by
   have hc:=((L.hasFDerivAt (x:=0)).const_mul μ).smul_const L;exact((b2 (G•p0+B•p1) (0:E2)).add hc).congr_fderiv (aw fun u=>aw fun v=>by simp)
  exact h1.congr_of_eventuallyEq (aN fun w=>(H w).fderiv)
 have I: ∀u v:E2,fderiv C_ (fderiv C_ g) 0 u v=μ*(b₀*u 0+l*u 1)*(b₀*v 0+l*v 1):=fun u v=>by rw[O.fderiv];simp[L,p0,p1];ring
 refine⟨M,by simp[g],fun i=>?_,fun v=>?_,I⟩
 · rw[(H 0).fderiv];fin_cases i<;>simp[L,p0,p1]
 · rw[e9 bJ (aS 0) M.differentiableOn v]
   congr 1;ext i;rw[I];fin_cases i<;>(simp;ring)
private lemma d4(p:E2){Λ:Set E4}{q:E4}(_hp:aa.proj q=p){g:E2→C_} (af: ∀v:E2,fderiv C_ (diffGraphMap g) 0 v∈holTangentSet Λ q→v=0) (br:Vb Λ 2 q) :
 let c:=aD 2 p;let φ:E4→E4:=fun r=>cotPair (c.toFun (aa.proj r)) (aa.covector c r)
 LinearMap.range (fderiv C_ (diffGraphMap g) 0).toLinearMap ⊔ span C_ (holTangentSet (φ '' (Λ∩aa.proj ⁻¹' c.dom)) (φ q))=⊤:=by
 intro c φ;let sh:E4→E4:=fun r=>r-cotPair p 0;have ab:φ=sh:=by
  ext r k
  dsimp only[φ,sh]
  rw[b8 p r]
  fin_cases k<;>simp[c,aD,aa,cotPair,addCases]
 have bp:holTangentSet (φ '' (Λ∩aa.proj ⁻¹' c.dom)) (φ q)=holTangentSet Λ q:=by
  have bK:Λ∩aa.proj ⁻¹' c.dom=Λ:=Set.inter_eq_left.2 fun _ _=>trivial
  rw[bK,ab]
  have ch: ∀r,D3 sh (ContinuousLinearMap.id C_ _) r:=fun r=>(b0 r).sub_const (cotPair p 0);ext v;constructor
  · rintro⟨γ,M,I,l,rfl⟩;refine⟨fun t=>γ t+cotPair p 0,by simp[M,sh],?_,l.add (dp _),
     by rw[(l.hasFDerivAt.add_const (cotPair p 0)).fderiv]⟩
    filter_upwards[I] with t ⟨r,hr,hre⟩;simpa[←hre,sh] using hr
  · rintro⟨γ,M,I,l,rfl⟩;refine⟨fun t=>sh (γ t),Jy sh M,I.mono fun t ht=>⟨γ t,ht,rfl⟩,l.sub (dp _),
     by rw[(l.hasFDerivAt.sub_const (cotPair p 0)).fderiv]⟩
 rw[bp]
 rcases bN br with⟨b,cw,a0⟩;let R:=LinearMap.range (fderiv C_ (diffGraphMap g) 0).toLinearMap;let ST:=span C_ (holTangentSet Λ q);have B:ST=span C_ (Set.range b):=by change span C_ _ = _;rw[←a0,Submodule.span_span]
 have H:Injective (fderiv C_ (diffGraphMap g) 0):=fun ag ap h=>by
  have hv:fderiv C_ (diffGraphMap g) 0 (ag-ap)=0:=by rw[et,h,ds]
  exact cl.1 (af (ag-ap) (by rw[hv,←a0];exact kg _))
 have bn:finrank C_ ↥R=2:=by simpa using LinearMap.finrank_range_of_inj H
 have O:finrank C_ ↥ST=2:=by rw[B,cu cw,Fintype.card_fin]
 have G:R ⊓ ST=⊥:=(Submodule.eq_bot_iff _).2 fun x hx=>by
  rcases hx with⟨⟨v,rfl⟩,hxST⟩;have:v=0:=af v (by rw[←a0,←B];exact hxST)
  simp[this]
 have aK:=Submodule.finrank_sup_add_finrank_inf_eq R ST
 rw[G,finrank_bot,b4,bn,O] at aK
 exact Submodule.eq_top_of_finrank_eq (by rw[aK];simp)
section
open MvPolynomial (eval)
private lemma i8 {f':CF (ae 2)} (lv:IsCharacteristicCycle aa f' (single ⟨ah,aB⟩ 1)) (bn:Multiset A2) (e2: ∀R∈bn,Irreducible R) (hM: ∀z:E2,(∀R∈bn,eval z R≠0)→ f'.1 z=0) (Q:A2) (lr:Q∈bn) (lj: ¬(Q∣b9)): ∃BQ:Set E2,BQ.Finite∧ ∀z∈bx Q,z∉BQ→ f'.1 z=0:=by
 let L₀:LagCycle aa:=single ⟨ah,aB⟩ 1;have hQ:Irreducible Q:=e2 Q lr;rcases go f'.2 hQ with⟨cQ,BQ,k7,eR⟩;refine⟨BQ,k7,fun z hz lx=>(eR z hz lx).trans ?_⟩
 rcases fU hQ with
  ⟨hG,hr,kG,kH,kJ⟩
 let ΛQ:=conormalClosure aa (bx Q) 1;have ku:ΛQ≠ah:=kJ lj;rcases lv ⟨ΛQ,hG⟩ with⟨Ω,kI,_,ll,k2⟩
 classical
 let Soth:Set E2:=(⋃ R∈bn.toFinset.filter (fun R=> ¬(Q∣R)),{z|eval z Q=0∧eval z R=0}) ∪
  (bx Q\dT Q)∪BQ
 have c0:Soth.Finite:=((Set.Finite.biUnion (Finset.finite_toSet _) fun R hR=>bY hQ (am.1 hR).2).union
  (eu hQ)).union k7
 obtain ⟨p₀,kt,hj⟩:=((f8 hQ).sdiff c0).nonempty;have ev:p₀∈dT Q:=au.1 fun hn=>hj (Or.inl (Or.inr ⟨kt,hn⟩));have ha:cotPair p₀ 0∈regLocus (ae (2+2)) ΛQ 2:=hr _ ⟨by simpa[aa,cotPair] using ev,by simp[cotPair,addCases]⟩
 have hy:IsOpen ({q:E4 |
  eval (aa.proj q) (pderiv 0 Q)≠0∨eval (aa.proj q) (pderiv 1 Q)≠0} ∩
  (aa.proj ⁻¹' Soth)ᶜ):=kG.inter (c0.isClosed.isOpen_compl.preimage aa.continuous_proj)
 rcases mem_closure_iff.1 (ll ha) _ hy ⟨by simpa[aa,cotPair] using ev.2,
  by simpa[aa,cotPair] using hj⟩ with⟨q,⟨da,k5⟩,hqΩ⟩
 have bK:q∈bi Q:=kH q (kI hqΩ).1 da;let p:=aa.proj q;have hI:p∉Soth:=k5;have hN:p∉BQ:=fun h=>hI (Or.inr h);have kB: ∀R∈bn,¬(Q∣R)→eval p R≠0:=fun R hR lG h0=>hI (Or.inl (Or.inl (Set.mem_biUnion
  (am.2 ⟨cG.2 hR,lG⟩) ⟨bK.1.1,h0⟩)))
 let l:=eval p (pderiv 0 Q);let B:=eval p (pderiv 1 Q);let br:=q 2*eval p (pderiv 0 (pderiv 1 Q))-q 3*eval p (pderiv 0 (pderiv 0 Q));let bp:=q 2*eval p (pderiv 1 (pderiv 1 Q))-q 3*eval p (pderiv 1 (pderiv 0 Q));let b₀:C_:=starRingEnd C_ B;let O:C_:= -starRingEnd C_ l;let s:C_:=b₀*B-O*l;have hL:s≠0:=by
  have ls:s.re=normSq B+normSq l:=by simp only[s,b₀,O,Complex.sub_re,gX,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,e5];ring
  have kV:0<s.re:=by
   rw[ls];rcases da with h0|h1
   · exact add_pos_of_nonneg_of_pos (j5 _) (ki.2 h0)
   · exact add_pos_of_pos_of_nonneg (ki.2 h1) (j5 _)
  intro h0;rw[h0,Complex.zero_re] at kV;exact lt_irrefl 0 kV
 have hB: ∃(G M:R_) (γ:C_→E2),0<G∧0<M∧D0 γ (ball 0 G)∧γ 0=0∧l*deriv γ 0 0+B*deriv γ 0 1=0∧b₀*deriv γ 0 0+O*deriv γ 0 1≠0∧(∀t:C_,‖t‖<G→ ‖γ t‖<M∧eval (p+γ t) Q=0)∧Injective γ∧(∀w:E2,‖w‖<min G M→eval (p+w) Q=0→ ∃t:C_,‖t‖<G∧ ‖t‖≤ ‖w‖∧w=γ t):=by
  have kU: ∀sw:Bool,(if sw then l else B)≠0→ ∃(G M:R_) (γ:C_→E2),0<G∧0<M∧D0 γ (ball 0 G)∧γ 0=0∧l*deriv γ 0 0+B*deriv γ 0 1=0∧b₀*deriv γ 0 0+O*deriv γ 0 1≠0∧(∀t:C_,‖t‖<G→ ‖γ t‖<M∧eval (p+γ t) Q=0)∧Injective γ∧(∀w:E2,‖w‖<min G M→eval (p+w) Q=0→ ∃t:C_,‖t‖<G∧ ‖t‖≤ ‖w‖∧w=γ t):=by
   intro sw kQ;let ab:C_→C_→E2:=fun t u=>if sw then ![u,t] else ![t,u];let H:C_×C_→C_:=fun z=>eval (p+ab z.1 z.2) Q;have lD:D2 H:=fun z=>(bR Q _).differentiableAt.comp z
    ((differentiableAt_pi.2 fun i=>by
     cases sw<;>fin_cases i<;>simp[ab]).const_add p)
   have lH:deriv (fun u:C_=>H (0,u)) 0≠0:=by
    have kY:HasDerivAt (fun u:C_=>p+ab 0 u)
     (if sw then Pi.single 0 1 else Pi.single 1 1) 0:=by
     have lI:D3 (fun u:C_=>p+ab 0 u)
      (pi fun i=>smulRight (1:C_ →L[C_] C_) ((if sw then (Pi.single 0 1:E2) else Pi.single 1 1) i)) 0:=de.2 fun i=>HasDerivAt.hasFDerivAt (by
      cases sw<;>fin_cases i
      · simpa[ab] using cz (0:C_) (p 0)
      · simpa[ab] using (bg (0:C_)).const_add (p 1)
      · simpa[ab] using (bg (0:C_)).const_add (p 0)
      · simpa[ab] using cz (0:C_) (p 1))
     exact lI.hasDerivAt.congr_deriv (by ext i;simp)
    have lg:p+ab 0 0=p:=by cases sw<;>(ext i;fin_cases i<;>simp[ab])
    have hc:=(show D3 (fun z=>eval z Q) _ (p+ab 0 0) from lg.symm▸(bR Q p).differentiableAt.hasFDerivAt
    ).comp_hasDerivAt 0 kY
    change deriv ((fun z=>eval z Q)∘fun u=>p+ab 0 u) 0≠0;have lC:(![Matrix.vecHead p,Matrix.vecHead (Matrix.vecTail p)]:E2)=p:=by ext i;fin_cases i<;>rfl
    rw[hc.deriv];cases sw<;>(dsimp only[ab];simpa[dE,l,B,lC] using kQ)
   have lE:H (0,0)=0:=by
    have:p+ab 0 0=p:=by cases sw<;>(ext i;fin_cases i<;>simp[ab])
    simpa[H,this] using bK.1.1
   rcases fj bJ (aS (0,0)) lD.differentiableOn lE lH with⟨G,M,e1,σ,ag,aK,af,_,lp,lf,hH,kS⟩;let φ:C_→C_:=fun t=>σ (t,0);have ld:D0 φ (ball 0 G):=fun t ht=>((lp.differentiableAt ((Metric.isOpen_ball.prod bq).mem_nhds
    ⟨ht,av af⟩)).comp t
    (differentiableAt_id.prodMk (dp 0))).differentiableWithinAt
   let γ:C_→E2:=fun t=>ab t (φ t);have ch:D0 γ (ball 0 G):=fun t ht=>(differentiableAt_pi.2 fun i=>by
    have k9:=ld.differentiableAt (Metric.isOpen_ball.mem_nhds ht);cases sw<;>fin_cases i<;>simp[γ,ab,k9]
   ).differentiableWithinAt
   have cV:γ 0=0:=by cases sw<;>(ext i;fin_cases i<;>simp[γ,ab,φ,lf])
   have hl: ∀t:C_,‖t‖<G→eval (p+γ t) Q=0:=fun t ht=>(hH t 0 ht (by simpa using af)).2
   have I:l*deriv γ 0 0+B*deriv γ 0 1=0:=by
    have hc:=((show D3 (fun z=>eval z Q) _ (p+γ 0) by
     simpa[cV] using bR Q p).comp_hasDerivAt 0
     ((ch.differentiableAt (aj 0 ag)).hasDerivAt.const_add p)
    ).congr_of_eventuallyEq (by
      filter_upwards[aj (0:C_) ag] with t ht
      exact(hl t (by simpa[dist_zero_right] using ht)).symm)
    simpa[Fin.sum_univ_two,mul_comm,l,B] using hc.unique (cz 0 0)
   have a0:(if sw then deriv γ 0 1 else deriv γ 0 0)=1:=by
    have hd:=(ch.differentiableAt (aj 0 ag)).hasDerivAt;cases sw
    · have hc:=((Q0 (φ:=fun _:Fin 2=>C_) 0).hasFDerivAt (x:=γ 0)).comp_hasDerivAt 0 hd;simpa using hc.unique (bg 0)
    · have hc:=((Q0 (φ:=fun _:Fin 2=>C_) 1).hasFDerivAt (x:=γ 0)).comp_hasDerivAt 0 hd;simpa using hc.unique (bg 0)
   have hf:b₀*deriv γ 0 0+O*deriv γ 0 1≠0:=fun kC=>hL (by
    cases sw<;>simp only[Bool.false_eq_true,↓reduceIte] at kQ a0
    · rw[a0] at I kC;dsimp only[s];linear_combination B*kC-O*I
    · rw[a0] at I kC;dsimp only[s];linear_combination b₀*I-l*kC)
   refine⟨min G M,M,γ,cW ag aK,aK,ch.mono (Metric.ball_subset_ball (az _ _)),cV,I,hf,fun t ht=>⟨(gg aK).2 fun i=>by
    have h1:=(hH t 0 (aZ ht (az _ _))
     (by simpa using af)).1
    have h2:=aZ ht (aL _ _);cases sw<;>fin_cases i<;>simpa[γ,ab,φ],hl t (aZ ht (az _ _))⟩,fun db cw h=>by cases sw;exact Jy (· 0) h;exact Jy (· 1) h,fun w hw la=>?_⟩
   cases sw
   · have h0: ‖w 0‖<min G M:=((ba w 0).trans_lt hw).trans_le (az _ _);have h1: ‖w 1‖<M:=(ba w 1).trans_lt (hw.trans_le (aL _ _));have he:=(kS (w 0) (w 1) 0 (h0.trans_le (az _ _)) h1
      (by simp[af])).1 (show H (w 0,w 1)=0 by dsimp only[H];rw[show p+ab (w 0) (w 1)=p+w by ext i;fin_cases i<;>rfl];exact la)
     exact⟨w 0,h0,ba w 0,by ext i;fin_cases i<;>simp[γ,ab,φ,he]⟩
   · have h1: ‖w 1‖<min G M:=((ba w 1).trans_lt hw).trans_le (az _ _);have h0: ‖w 0‖<M:=(ba w 0).trans_lt (hw.trans_le (aL _ _));have he:=(kS (w 1) (w 0) 0 (h1.trans_le (az _ _)) h0
      (by simp[af])).1 (show H (w 1,w 0)=0 by dsimp only[H];rw[show p+ab (w 1) (w 0)=p+w by ext i;fin_cases i<;>rfl];exact la)
     exact⟨w 1,h1,ba w 1,by ext i;fin_cases i<;>simp[γ,ab,φ,he]⟩
  rcases da with ha₀|ha₁
  · exact kU true (by simpa using ha₀)
  · exact kU false (by simpa using ha₁)
 rcases hB with⟨G,M,γ,ag,aK,ch,cV,I,hf,i0,hA,hs⟩;let sb:C_:=b₀*deriv γ 0 0+O*deriv γ 0 1;let fv:C_:=q 2*deriv (deriv γ) 0 0+q 3*deriv (deriv γ) 0 1;let cP:C_:= -(br*B-bp*l)/s^2;let d1:C_:= -fv/sb^2;let μ:C_:=((max ‖cP‖ ‖d1‖+1:R_):C_);have hq: ∀z:C_,‖z‖≤max ‖cP‖ ‖d1‖→μ≠z:=fun z hz he=>by
  have: ‖μ‖=max ‖cP‖ ‖d1‖+1:=by dsimp only[μ];rw[aX,Real.norm_of_nonneg (by positivity)]
  rw[he] at this;linarith
 have hk:br*B-bp*l+μ*s^2≠0:=fun h0=>hq cP (dO _ _) (by
  dsimp[cP];rw[eq_div_iff (dm 2 hL)];linear_combination h0)
 have kv:μ*sb^2+fv≠0:=fun h0=>hq d1 (dV _ _) (by
  dsimp[d1];rw[eq_div_iff (dm 2 hf)];linear_combination h0)
 let g:E2→C_:=fun w=>q 2*w 0+q 3*w 1+(μ/2)*(b₀*w 0+O*w 1)^2;rcases fs (q 2) (q 3) b₀ O μ with⟨kE,ln,k6,kz,ly⟩;have lk: ∀i:Fin 2,fderiv C_ g 0 (Pi.single i 1)=aa.covector (aD 2 p) q i:=fun i=>by rw[k6 i,b8];fin_cases i<;>rfl
 have lz:=d4 p (q:=q) rfl (g:=g)
  (fun v hv=>by
   rw[kz v,(cR bK).2.2] at hv
   rcases hv with⟨e3,kD⟩;simp only[cotPair,addCases,Fin.isValue] at e3 kD
   change l*v 0+B*v 1=0 at e3;change br*v 0+bp*v 1+B*(μ*b₀*(b₀*v 0+O*v 1))-l*(μ*O*(b₀*v 0+O*v 1))=0 at kD;rcases da with ha₀|ha₁
   · have hi:v 1=0:=aI hk (by
      rw[bh];change (br*B-bp*l+μ*(b₀*B-O*l)^2)*v 1=0;linear_combination -l*kD+(br+μ*(b₀*B-O*l)*b₀)*e3)
     have hp:v 0=0:=aI (show l≠0 from ha₀)
      (by rw[bh];rw[hi,bh,b4] at e3;exact e3)
     ext i;fin_cases i
     · exact hp
     · exact hi
   · have hp:v 0=0:=aI hk (by
      rw[bh];change (br*B-bp*l+μ*(b₀*B-O*l)^2)*v 0=0;linear_combination B*kD-(bp+μ*(b₀*B-O*l)*O)*e3)
     have hi:v 1=0:=aI ha₁ (by rw[hp] at e3;simpa using e3)
     ext i;fin_cases i
     · exact hp
     · exact hi)
  (cR bK).1
 have kM: ∀v:E2,fderiv C_ g 0 v=q 2*v 0+q 3*v 1:=fun v=>by
  have hv:v=v 0•Pi.single 0 1+v 1•Pi.single 1 1:=by ext i;fin_cases i<;>simp
  conv_lhs=>rw[hv]
  rw[aC,aO,aO,k6 0,k6 1];simp[mul_comm]
 have kY:deriv (fun t=>g (γ t)) 0=0:=by
  have hd:=(show D3 g (fderiv C_ g 0) (γ 0) from cV.symm▸(kE 0).hasFDerivAt).comp_hasDerivAt 0
   (ch.differentiableAt (aj 0 ag)).hasDerivAt
  change deriv (g∘γ) 0=0;rw[hd.deriv,kM]
  have h4:q 2*B-q 3*l=0:=bK.2;rcases da with ha₀|ha₁
  · exact aI (show l≠0 from ha₀) (by linear_combination q 2*I-deriv γ 0 1*h4)
  · exact aI (show B≠0 from ha₁) (by linear_combination q 3*I+deriv γ 0 0*h4)
 have lJ:deriv (deriv (fun t=>g (γ t))) 0≠0:=by
  rw[eV bJ (aS 0) kE.differentiableOn ag ch cV,ly,kM]
  convert kv using 1;dsimp[sb,fv];ring
 rcases gD bq (av ag) (kE.comp_differentiableOn ch) (by change g (γ 0)=0;rw[cV];exact ln)
  kY lJ with⟨d2,ap,hb,hV⟩
 have eq:d2≤G:=le_of_lt (by
  have hm:(d2:C_)∈ball (0:C_) G:=hb (by simp[Metric.mem_closedBall,dist_zero_right,Complex.norm_real,abs_of_pos ap])
  simpa[Metric.mem_ball,dist_zero_right,Complex.norm_real,abs_of_pos ap] using hm)
 rcases k2 q (aD 2 p) hqΩ (cY 2 p) trivial (ds p) Set.univ g bJ (fun _ _=>trivial) trivial kE.differentiableOn ln lk lz with⟨ε₀,kK,k0⟩;have hC:IsOpen (BQᶜ∩⋂ R∈bn.toFinset.filter (fun R=> ¬(Q∣R)),{z:E2|eval z R≠0}):=k7.isClosed.isOpen_compl.inter (isOpen_biInter_finset fun R _=>isOpen_ne.preimage (aF R));have h3:p∈BQᶜ∩⋂ R∈bn.toFinset.filter (fun R=> ¬(Q∣R)),{z:E2|eval z R≠0}:=⟨hN,Set.mem_iInter₂.2 fun R hR=>kB R (cG.1 (am.1 hR).1) (am.1 hR).2⟩;rcases cS.1 hC p h3 with⟨rU,kW,hF⟩;let ε:R_:=min (min ε₀ (rU/2)) (min d2 M/2);have hD:0<ε:=cW (cW kK (dn kW)) (dn (cW ap aK));have lq:ContinuousAt γ 0:=ch.continuousOn.continuousAt (aj 0 ag);rcases bb.1 (lq.preimage_mem_nhds (by simpa[cV] using aj (0:E2) (dn hD))) with
  ⟨lm,k4,hW⟩
 let r':=min d2 lm;rcases k0 ε hD ((az _ _).trans (az _ _)) with⟨δ₀,ky,k1⟩;rcases hV d2 ap le_rfl with⟨e1,af,hu⟩;rcases hV r' (cW ap k4) (az _ _) with⟨gn,kw,hx⟩;let δ:C_:=((min δ₀ (min e1 gn):R_):C_);have ho:0<min δ₀ (min e1 gn):=cW ky (cW af kw);have d3: ‖δ‖=min δ₀ (min e1 gn):=by simp[δ,Complex.norm_real,abs_of_pos ho]
 have lo:=k1 δ (d3▸ho) (d3▸az _ _);rcases hu δ (d3▸ho) (d3▸(aL _ _).trans (az _ _)) with
  ⟨kL,kP,_,_,_,kT⟩
 rcases hx δ (d3▸ho) (d3▸(aL _ _).trans (aL _ _)) with
  ⟨db,cw,hP,_,_,kN⟩
 have hh:({db,cw}:Set C_)⊆{kL,kP}:=fun t ht=>by
  have hm:t∈{z:C_|‖z‖<r'∧g (γ z)=δ}:=kN.symm▸ht;exact kT▸⟨hm.1.trans_le (az _ _),hm.2⟩
 have k_:({kL,kP}:Set C_)={db,cw}:=by
  rcases hh (Or.inl rfl) with rfl|rfl<;>rcases hh (Or.inr rfl) with h2|h2
  · exact absurd h2.symm hP
  · subst h2;rfl
  · subst h2;ext z;simp[or_comm]
  · exact absurd h2.symm hP
 let S:={x:E2|x∈(aD 2 p).dom∧euclidNormSq ((aD 2 p).toFun x)≤ε^2∧g ((aD 2 p).toFun x)=δ};have kA: ∀t:C_,t∈({db,cw}:Set C_)→ p+γ t∈S∧f'.1 (p+γ t)=cQ:=by
  intro t ht;have hm:t∈{z:C_|‖z‖<r'∧g (γ z)=δ}:=kN.symm▸ht;have kR: ‖γ t‖<ε/2:=by simpa[dist_zero_right] using hW (by simpa[dist_zero_right] using hm.1.trans_le (aL _ _))
  have kZ:euclidNormSq (γ t)≤ε^2:=fV hD.le kR.le;have lw:eval (p+γ t) Q=0:=(i0 t ((hm.1.trans_le (az _ _)).trans_le eq)).2;have hU:p+γ t∈BQᶜ:=(hF (by
   rw[aH,bj,add_sub_cancel_left]
   exact(kR.trans (cH hD)).trans (((az _ _).trans (aL _ _)).trans_lt (cH kW)))).1
  exact⟨⟨trivial,by simpa[aD] using kZ,
   by simpa[aD] using hm.2⟩,eR _ lw hU⟩
 have lB:L₀ ⟨ΛQ,hG⟩=0:=gc fun h=>ku (Jy Subtype.val h);change L₀ _ = f'.1 p-eulerIntegral S f'.1 at lo
 rw[lB,eR p bK.1.1 hN,d0 (fun he=>hP (hA (ig he))) (kA db (Or.inl rfl)).1 (kA cw (Or.inr rfl)).1 (kA db (Or.inl rfl)).2 (kA cw (Or.inr rfl)).2 (fun x ⟨_,kZ,hxg⟩ hn1 hn2=>by
  have k3: ‖x-p‖≤ε:=dj hD.le kZ;have lA:=hF (by
   rw[aH,bj]
   exact(k3.trans ((az _ _).trans (aL _ _))).trans_lt (cH kW))
  by_cases lc:eval x Q=0
  · have kX: ‖x-p‖<min G M:=(k3.trans_lt ((aL _ _).trans_lt (cH (cW ap aK)))).trans_le (min_le_min_right M eq);rcases hs (x-p) kX (by simpa using lc) with⟨t,_,lh,li⟩
    have kx: ‖t‖<d2:=(lh.trans k3).trans_lt
     (((aL _ _).trans_lt (cH (cW ap aK))).trans_le (az _ _))
    have lu:t∈({db,cw}:Set C_):=k_▸kT▸⟨kx,show g (γ t)=δ by rw[←li];exact hxg⟩
    have kO:x=p+γ t:=by rw[←li,gh]
    exact False.elim ((lu.imp (fun h=>kO.trans (by rw[h]))
     (fun h=>kO.trans (by rw[h]))).elim hn1 hn2)
  · refine hM x fun R hR=>?_
    by_cases lb:Q∣R
    · rcases lb with⟨W,k8⟩;have kF:=e2 R hR;have lF:IsUnit W:=(kF.isUnit_or_isUnit k8).resolve_left hQ.not_isUnit
      rw[k8,ak];exact bE lc (lF.map (eval x)).ne_zero
    · exact Set.mem_iInter₂.1 lA.2 R (am.2 ⟨cG.2 hR,lb⟩))] at lo
 omega
private lemma fo {f':CF (ae 2)} (hL:IsCharacteristicCycle aa f' (single ⟨ah,aB⟩ 1)):f'.1 0= -2:=by
 let L₀:LagCycle aa:=single ⟨ah,aB⟩ 1;rcases i6 f'.2 with⟨kA,P,kx,hy⟩;have k4:kA=0:=by
  have k_:dS≠ah:=fun h=>by
   have:(![(1:C_),0,0,0]:E4)∈ah:=h▸⟨by rfl,by rfl⟩
   rcases (Set.ext_iff.1 c3 _).1 this with⟨h1,_⟩;norm_num at h1
  rcases hL ⟨dS,eG⟩ with⟨Ω,B,lL,gn,ch⟩;rcases eK kx 0 one_pos with⟨lm,_,kN⟩;have kS: ∀q∈dS,q∈regLocus (ae (2+2)) dS 2:=fun q hq=>e8.symm▸hq;have hw:cotPair lm 0∈regLocus (ae (2+2)) dS 2:=kS _ ⟨rfl,rfl⟩;have ln:IsOpen {q:E4|eval (aa.proj q) P≠0}:=isOpen_ne.preimage ((aF P).comp aa.continuous_proj);rcases mem_closure_iff.1 (gn hw) _ ln (by simpa[aa,cotPair] using kN) with
   ⟨q,ls,M⟩
  let p:=aa.proj q;have k8:q∈dS:=(B M).1;let g:E2→C_:=fun w=>w 0^2+w 1^2;have hB: ∀w,D3 g
   ((2*w 0)•Q0 (φ:=fun _:Fin 2=>C_) 0+(2*w 1)•Q0 (φ:=fun _:Fin 2=>C_) 1) w:=fun w=>by
   have h0:=((Q0 (φ:=fun _:Fin 2=>C_) 0).hasFDerivAt
    (x:=w)).pow 2
   have h1:=((Q0 (φ:=fun _:Fin 2=>C_) 1).hasFDerivAt
    (x:=w)).pow 2
   exact(h0.add h1).congr_fderiv (aw fun v=>by
    simp only[g4,dY,aP,ay,two_smul]
    ring)
  have bK:D2 g:=fun w=>(hB w).differentiableAt;have kV:D3 (fderiv C_ g)
   (((2:C_)•Q0 (φ:=fun _:Fin 2=>C_) 0).smulRight (Q0 (φ:=fun _:Fin 2=>C_) 0)+((2:C_)•Q0 (φ:=fun _:Fin 2=>C_) 1).smulRight (Q0 (φ:=fun _:Fin 2=>C_) 1)) 0:=by
   have h0:=(((Q0 (φ:=fun _:Fin 2=>C_) 0).hasFDerivAt
    (x:=0)).const_mul 2).smul_const
    (Q0 (φ:=fun _:Fin 2=>C_) 0)
   have h1:=(((Q0 (φ:=fun _:Fin 2=>C_) 1).hasFDerivAt
    (x:=0)).const_mul 2).smul_const
    (Q0 (φ:=fun _:Fin 2=>C_) 1)
   exact((h0.add h1).congr_fderiv (aw fun u=>aw fun v=>by simp)).congr_of_eventuallyEq (aN fun w=>(hB w).fderiv)
  have kX: ∀i:Fin 2,fderiv C_ g 0 (Pi.single i 1)=aa.covector (aD 2 p) q i:=fun i=>by
   rw[(hB 0).fderiv,b8]
   fin_cases i
   · simp[k8.1]
   · simp[k8.2]
  have hs:=d4 p (q:=q) rfl (g:=g)
   (fun v hv=>by
    rw[e9 bJ (aS 0) bK.differentiableOn v,kV.fderiv] at hv
    rw[f1 _ k8] at hv
    ext i;fin_cases i
    · exact(ca.1 (by simpa[cotPair,addCases] using hv.1)).resolve_left
       bL
    · exact(ca.1 (by simpa[cotPair,addCases] using hv.2)).resolve_left
       bL)
   (aQ.1 (B M))
  rcases ch q (aD 2 p) M (cY 2 p) trivial (ds p) Set.univ g bJ (fun _ _=>trivial) trivial bK.differentiableOn (by simp[g])
   kX hs with⟨ε₀,da,eR⟩
  rcases cS.1 (isOpen_ne.preimage (aF P)) p ls with
   ⟨rP,ly,lb⟩
  let ε:=min ε₀ (rP/2);have bp:0<ε:=cW da (dn ly);rcases eR ε bp (az _ _) with⟨δ₀,G,e3⟩;let δ:C_:=((min δ₀ (ε^2/2):R_):C_);have hr:0<min δ₀ (ε^2/2):=cW G (by positivity)
  have hN: ‖δ‖=min δ₀ (ε^2/2):=by simp[δ,Complex.norm_real,abs_of_pos hr]
  have eq:=e3 δ (by rw[hN];exact hr) (by rw[hN];exact az _ _)
  have kv:L₀ ⟨dS,eG⟩=0:=gc fun h=>k_ (Jy Subtype.val h);let S:={x:E2|x∈(aD 2 p).dom∧euclidNormSq ((aD 2 p).toFun x)≤ε^2∧g ((aD 2 p).toFun x)=δ};have hH: ∀x∈S,f'.1 x=kA:=fun x ⟨_,kW,_⟩=>hy x (lb (by
   rw[aH,bj]
   exact((dj bp.le kW).trans (aL _ _)).trans_lt (cH ly)))
  have kG:S ≃ₜ {w:E2|euclidNormSq w≤ε^2∧w 0^2+w 1^2=δ} :=
   { toFun:=fun x=>⟨x.1-p,x.2.2.1,x.2.2.2⟩
     invFun:=fun w=>⟨w.1+p,trivial,by simpa[aD] using w.2.1,
      by simpa[aD,g] using w.2.2⟩
     left_inv:=fun x=>eE (b_ x.1 p)
     right_inv:=fun w=>eE (em w.1 p)
     continuous_toFun:=(continuous_subtype_val.sub aq).subtype_mk _
     continuous_invFun:=(continuous_subtype_val.add aq).subtype_mk _}
  have k6:eulerChar S=0:=(ej kG).trans
   (iB bp hr (aL _ _))
  change L₀ _ = f'.1 p-eulerIntegral S f'.1 at eq
  rw[kv,hy p ls,dP S f'.1 kA hH,k6,bh,ck] at eq
  exact eq.symm
 have lk: ∀z:E2,eval z P≠0→ f'.1 z=0:=fun z hz=>(hy z hz).trans k4;rcases WfDvdMonoid.exists_factors P kx with⟨a0,hl,i0⟩;have d2: ∀z:E2,(∀R∈a0,eval z R≠0)→eval z P≠0:=fun z e2 h0=>by
  rcases i0 with⟨u,hu⟩;have kO:eval z (u:A2)≠0:=((u.isUnit).map (eval z)).ne_zero;have:eval z a0.prod=0:=by
   have:=Jy (eval z) hu
   rw[ak,h0] at this;exact(ca.1 this).resolve_right kO
  rw[map_multiset_prod (eval z) a0] at this
  rcases Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 this) with⟨R,hR,lK⟩;exact e2 R hR lK
 have ho:=i8 hL a0 hl (fun z hz=>lk z (d2 z hz));have hG:{z:E2|z∉dl∧f'.1 z≠0}.Finite:=by
  classical
  choose Bf kt kE using fun(R:{R // R∈a0∧ ¬(R∣b9)})=>ho R.1 R.2.1 R.2.2;have kZ:(⋃ R:{R // R∈a0∧ ¬(R∣b9)},Bf R).Finite:=by
   have lf:Finite {R // R∈a0∧ ¬(R∣b9)}:=(a0.toFinset.finite_toSet.subset fun R hR=>cG.2 hR.1).to_subtype;exact Set.finite_iUnion kt
  refine kZ.subset fun z ⟨hzV,hzf⟩=>?_
  have lN:eval z P=0:=au.1 fun h=>hzf (lk z h);have k0: ∃R∈a0,eval z R=0:=by by_contra h;exact d2 z (fun R hR h0=>h ⟨R,hR,h0⟩) lN
  rcases k0 with⟨R,kL,li⟩;have lz: ¬(R∣b9):=fun ⟨W,hW⟩=>hzV (by
   have lU:IsUnit W:=(fE.isUnit_or_isUnit hW).resolve_left
    (hl R kL).not_isUnit
   have h0:eval z b9=0:=by rw[hW,ak,li,bH]
   rw[eA] at h0;exact cl.1 h0)
  exact Set.mem_iUnion.2 ⟨⟨R,kL,lz⟩,au.1 fun hn=>hzf (kE ⟨R,kL,lz⟩ z li hn)⟩
 have e1: ∀p:E2,∃q:E4,aa.proj q=p∧q 2≠0∧let g:E2→C_:=fun w=>q 2*w 0+q 3*w 1
  ∃ε₀:R_,0<ε₀∧ ∀ε:R_,0<ε→ε≤ε₀→ ∃δ₀:R_,0<δ₀∧ ∀δ:C_,0< ‖δ‖→ ‖δ‖≤δ₀→(0:ℤ)=f'.1 p-eulerIntegral {x:E2|x∈(aD 2 p).dom∧euclidNormSq ((aD 2 p).toFun x)≤ε^2∧g ((aD 2 p).toFun x)=δ} f'.1:=fun p=>by
  have hA:cp p≠ah:=fun h=>by
   by_cases kD:p 0=0
   · have:cotPair p ![1,0]∈ah:=h▸(⟨rfl,rfl⟩:cotPair p ![1,0]∈cp p);rcases (Set.ext_iff.1 c3 _).1 this with⟨_,h3,_⟩;simp[cotPair,addCases,kD] at h3
   · have:cotPair p ![1,0]∈ah:=h▸(⟨rfl,rfl⟩:cotPair p ![1,0]∈cp p);rcases (Set.ext_iff.1 c3 _).1 this with⟨_,_,h2⟩;simp[cotPair,addCases,kD] at h2
  rcases hL ⟨cp p,cO p⟩ with
   ⟨Ω,B,_,gn,ch⟩
  have hp:cotPair p ![1,0]∈regLocus (ae (2+2)) (cp p) 2:=(ed p).symm▸⟨rfl,rfl⟩;rcases mem_closure_iff.1 (gn hp) {q|q 2≠0} (isOpen_ne.preimage (ai 2)) dN with⟨q,k9,M⟩;have d3:aa.proj q=p:=by
   have hm:=(B M).1;ext i;fin_cases i
   · exact hm.1
   · exact hm.2
  rcases fs (q 2) (q 3) 0 0 0 with⟨bK,hj,db,bn,_⟩;have ht:(fun w:E2=>q 2*w 0+q 3*w 1+((0:C_)/2)*(0*w 0+0*w 1)^2)=fun w=>q 2*w 0+q 3*w 1:=by ext w;simp
  rw[ht] at bK hj db bn
  have hs:=d4 p (q:=q) d3
   (g:=fun w=>q 2*w 0+q 3*w 1)
   (fun v hv=>by
    rw[bn v,eJ p q ⟨congrFun d3 0,congrFun d3 1⟩] at hv
    ext i;fin_cases i
    · exact hv.1
    · exact hv.2)
   (aQ.1 (B M))
  have kv:L₀ ⟨cp p,cO p⟩=0:=gc fun h=>hA (Jy Subtype.val h);rcases ch q (aD 2 p) M (cY 2 p) trivial (by simp[aD,d3]) Set.univ _ bJ (fun _ _=>trivial) trivial
   bK.differentiableOn hj
   (fun i=>by rw[db i,b8];fin_cases i<;>rfl) hs with
   ⟨ε₀,da,eR⟩
  refine⟨q,d3,k9,ε₀,da,fun ε bp kT=>?_⟩
  rcases eR ε bp kT with⟨δ₀,G,e3⟩;exact⟨δ₀,G,fun δ lh k3=>by have h1:=e3 δ lh k3;rwa[kv,d3] at h1⟩
 have hb: ∀p:E2,p∉dl→ f'.1 p=0:=fun p kM=>by
  rcases e1 p with⟨q,_,_,ε₀,da,eR⟩;have k7:IsClosed dl:=d5 ((ai 1).pow 2) ((ai 0).pow 3);have hU:IsOpen (dlᶜ∩({z|z∉dl∧f'.1 z≠0}\{p})ᶜ):=k7.isOpen_compl.inter (hG.sdiff.isClosed.isOpen_compl);rcases cS.1 hU p ⟨kM,fun h=>h.2 rfl⟩ with⟨rU,ll,kQ⟩;let ε:=min ε₀ (rU/2);have bp:0<ε:=cW da (dn ll);rcases eR ε bp (az _ _) with⟨δ₀,G,e3⟩;have eq:=e3 (δ₀:C_) (by simp[Complex.norm_real,abs_of_pos G,G])
   (by simp[Complex.norm_real,abs_of_pos G])
  rw[cF _ f'.1 fun x hx=>by
   rcases hx with⟨_,kW,lR⟩;have lP:x≠p:=fun h=>(ne_of_gt G) (by
    have:=Jy Norm.norm lR
    simp[h,aD,Complex.norm_real,abs_of_pos G] at this;exact this.symm)
   have lp:=kQ (by
    rw[aH,bj]
    exact((dj bp.le kW).trans (aL _ _)).trans_lt (cH ll))
   exact au.1 fun lM=>lp.2 ⟨⟨lp.1,lM⟩,lP⟩,ck] at eq
  exact eq.symm
 rcases go f'.2 fE with⟨cV,BV,kI,kF⟩;have hk: ∀z∈dl,z∉BV→ f'.1 z=cV:=fun z hz lG=>kF z (by rw[eA];exact cl.2 hz) lG
 have lF:cV= -1:=by
  rcases hL ⟨ah,aB⟩ with⟨Ω,B,_,gn,ch⟩;have kB:(Set.univ:Set C_).Infinite:=Set.infinite_univ;obtain ⟨hh,_,hC⟩:=(kB.sdiff ((kI.preimage fr.injOn).insert 0)).nonempty;have kH:hh≠0:=fun h=>hC (Or.inl h);have kC:ar hh∉BV:=fun h=>hC (Or.inr h);have hw:ad hh 1∈regLocus (ae (2+2)) ah 2:=bO.symm▸⟨⟨hh,1,rfl⟩,fun h=>bE bL dN (by simpa[ad] using Jy (· 3) h)⟩
  have la:IsOpen {q:E4|q 0≠0∧q 3≠0∧aa.proj q∉BV}:=(isOpen_ne.preimage (ai 0)).inter
   ((isOpen_ne.preimage (ai 3)).inter (kI.isClosed.isOpen_compl.preimage aa.continuous_proj))
  rcases mem_closure_iff.1 (gn hw) _ la ⟨dm 2 kH,by simp[ad],(show aa.proj (ad hh 1)=ar hh by ext i;fin_cases i<;>rfl).symm▸kC⟩ with⟨q,⟨lQ,lH,lr⟩,M⟩
  rcases (bO▸B M).1 with⟨l,ab,rfl⟩;have d1:l≠0:=fun h=>lQ (by simp[ad,h])
  have lO:ab≠0:=fun h=>lH (by simp[ad,h])
  let p:=ar l;have kz:aa.proj (ad l ab)=p:=by ext i;fin_cases i<;>rfl
  let b₀:C_:=starRingEnd C_ (2*l);let ev:C_:=starRingEnd C_ (3*l^2);let s:C_:=b₀*(2*l)+ev*(3*l^2);have k5:s≠0:=by
   have lB:s.re=normSq (2*l)+normSq (3*l^2):=by simp only[s,b₀,ev,jE,gX,Complex.conj_re,Complex.conj_im,e5];ring
   have kK:0<s.re:=by rw[lB];exact add_pos_of_pos_of_nonneg (ki.2 (bE bL d1)) (j5 _)
   intro h0;rw[h0,Complex.zero_re] at kK;exact lt_irrefl 0 kK
  let hi:C_:= -6*ab*l/s^2;let μ:C_:=((‖hi‖+1:R_):C_);have hD:μ*s^2+6*ab*l≠0:=fun h0=>by
   have h1:μ=hi:=by dsimp[hi];rw[eq_div_iff (dm 2 k5)];linear_combination h0
   have h2: ‖μ‖= ‖hi‖+1:=by dsimp only[μ];rw[aX,Real.norm_of_nonneg (by positivity)]
   rw[h1] at h2;linarith
  rcases fs (-3*l*ab) (2*ab) b₀ ev μ with⟨bK,hj,db,bn,kV⟩;let g:E2→C_:=fun w=>(-3*l*ab)*w 0+(2*ab)*w 1+(μ/2)*(b₀*w 0+ev*w 1)^2;have hs:=d4 p (q:=ad l ab) kz (g:=g)
   (fun v hv=>by
    rw[bn v,(bo (Or.inl d1)).2,SetLike.mem_coe,Submodule.mem_span_pair] at hv
    rcases hv with⟨c₁,c₂,hc⟩;have h0:=Jy (· 0) hc;have h1:=Jy (· 1) hc;have h2:=Jy (· 2) hc;have h3:=Jy (· 3) hc;simp only[ce,bf,ay,cotPair,addCases,aU,a8,Matrix.cons_val] at h0 h1 h2 h3
    simp only[bh,b4] at h0;change c₁*(2*l)=v 0 at h0;simp only[bh,b4] at h1;change c₁*(3*l^2)=v 1 at h1;change c₁*(-3*ab)+c₂*(-3*l)=μ*b₀*(b₀*v 0+ev*v 1) at h2;simp only[bh,fh] at h3;dsimp at h3;change c₂*2=μ*ev*(b₀*v 0+ev*v 1) at h3;have kw:c₁=0:=aI (bE bL hD) (by
     rw[←h0,←h1] at h2 h3
     dsimp only[s];linear_combination -(4*l)*h2-(6*l^2)*h3)
    ext i;fin_cases i
    · change v 0=0;rw[←h0,kw,bH]
    · change v 1=0;rw[←h1,kw,bH])
   (bo (Or.inl d1)).1
  have ku:deriv (fun w=>g ((aD 2 p).toFun (ar (l+w)))) 0=0:=by
   have lq:HasDerivAt (fun w=>ar (l+w)-p) ![2*l,3*l^2] 0:=by simpa using (dk l 0).sub_const p
   have hd:=(show D3 g (fderiv C_ g 0) (ar (l+0)-p) by
    exact(show ar (l+0)-p=0 by simp[p]).symm▸(bK 0).hasFDerivAt).comp_hasDerivAt 0 lq
   change deriv (fun w=>g (ar (l+w)-p)) 0=0;change deriv (g∘fun w=>ar (l+w)-p) 0=0;rw[hd.deriv]
   have hv:(![2*l,3*l^2]:E2)=(2*l)•Pi.single 0 1+(3*l^2)•Pi.single 1 1:=by ext i;fin_cases i<;>simp
   rw[hv,aC,aO,aO,db 0,db 1];simp;ring
  have ld:deriv (deriv (fun w=>g ((aD 2 p).toFun (ar (l+w))))) 0≠0:=by
   let γ:C_→E2:=fun w=>ar (l+w)-p;have hP: ∀w,HasDerivAt γ ![2*(l+w),3*(l+w)^2] w:=fun w=>(dk l w).sub_const p;have k2:deriv (deriv γ) 0= ![2,6*l]:=by
    have heq:deriv γ=fun w=> ![2*(l+w),3*(l+w)^2]:=funext fun w=>(hP w).deriv
    rw[heq]
    have hu:HasDerivAt (fun w:C_=>l+w) 1 0:=by simpa using (bg (0:C_)).const_add l
    have lE:D3 (fun w:C_=>(![2*(l+w),3*(l+w)^2]:E2))
     (pi fun i:Fin 2=>smulRight (1:C_ →L[C_] C_) (![2,6*l] i)) 0:=de.2 fun i=>by
     fin_cases i
     · exact((hu.const_mul 2).congr_deriv (by simp)).hasFDerivAt
     · exact(((hu.pow 2).const_mul 3).congr_deriv (by simp;ring)).hasFDerivAt
    simpa using lE.hasDerivAt.deriv
   change deriv (deriv (fun w=>g (γ w))) 0≠0
   rw[eV bJ (aS 0) bK.differentiableOn one_pos (fun w _=>(hP w).differentiableAt.differentiableWithinAt) (by simp[γ,p]),(hP 0).deriv,k2,kV]
   have lC:fderiv C_ g 0 ![2,6*l]=(-3*l*ab)*2+(2*ab)*(6*l):=by
    have hv:(![(2:C_),6*l]:E2)=(2:C_)•Pi.single 0 1+(6*l)•Pi.single 1 1:=by ext i;fin_cases i<;>simp
    rw[hv,aC,aO,aO,db 0,db 1];simp;ring
   rw[lC];convert hD using 1;simp[s];ring
  rcases ch (ad l ab) (aD 2 p) M (cY 2 p) trivial (by simp[aD,kz]) Set.univ g bJ (fun _ _=>trivial) trivial
   bK.differentiableOn hj
   (fun i=>by rw[db i,b8];fin_cases i<;>rfl) hs with
   ⟨ha,cw,aK⟩
  rcases fI l (cY 2 p) trivial (ds p) bJ (fun _ _=>trivial) trivial bK.differentiableOn hj ku ld kI.isClosed.isOpen_compl (show p∈BVᶜ from kz▸lr) with⟨fv,cQ,af⟩;let ε:=min ha fv;have bp:0<ε:=cW cw cQ;rcases aK ε bp (az _ _) with⟨H,c0,ag⟩;rcases af ε bp (aL _ _) with⟨I,cP,ap⟩;let δ:C_:=((min H I:R_):C_);have br:0<min H I:=cW c0 cP;have O: ‖δ‖=min H I:=by simp[δ,Complex.norm_real,abs_of_pos br]
  have eq:=ag δ (O▸br) (O▸az _ _);rcases ap δ (O▸br) (O▸aL _ _) with
   ⟨hf,ky,kR,hM,lc,hV,kU,kP,lJ,_,_,e2⟩
  have lD:L₀ ⟨ah,aB⟩=1:=by simp[L₀]
  rw[lD,kz,hk p (ef.symm▸⟨l,rfl⟩) (kz▸lr),d0 kR hM lc (hk hf hV kP) (hk ky kU lJ) (fun x h4 k1 kY=>hb x fun hQ=>(e2 x h4 hQ).elim k1 kY)] at eq
  omega
 have hI: ∀p∈dl,p≠0→ f'.1 p= -1:=fun p kM kD=>by
  rcases ef▸kM with⟨l,rfl⟩;have d1:l≠0:=fun h=>kD (by subst h;ext i;fin_cases i<;>simp[ar])
  have hA:cp (ar l)≠ah:=fun h=>by
   have:cotPair (ar l) ![1,0]∈ah:=h▸(⟨rfl,rfl⟩:cotPair (ar l) ![1,0]∈cp (ar l));rcases (Set.ext_iff.1 c3 _).1 this with⟨_,_,h2⟩;simp[cotPair,addCases,ar,d1] at h2
  rcases hL ⟨cp (ar l),cO _⟩ with
   ⟨Ω,B,_,gn,ch⟩
  have hp:cotPair (ar l) ![1,0]∈regLocus (ae (2+2)) (cp (ar l)) 2:=(ed (ar l)).symm▸⟨rfl,rfl⟩;have la:IsOpen {q:E4|q 2*(2*l)+q 3*(3*l^2)≠0}:=isOpen_ne.preimage (((ai 2).mul aq).add
   ((ai 3).mul aq))
  rcases mem_closure_iff.1 (gn hp) _ la (by simpa[cotPair,addCases] using bE bL d1) with⟨q,lo,M⟩
  have d3:aa.proj q=ar l:=by
   have hm:=(B M).1;ext i;fin_cases i
   · exact hm.1
   · exact hm.2
  let g:E2→C_:=fun w=>q 2*w 0+q 3*w 1;rcases fs (q 2) (q 3) 0 0 0 with⟨bK,hj,db,bn,_⟩;have ht:(fun w:E2=>q 2*w 0+q 3*w 1+((0:C_)/2)*(0*w 0+0*w 1)^2)=g:=by ext w;simp[g]
  rw[ht] at bK hj db bn
  have hs:=d4 (ar l) (q:=q) d3 (g:=g)
   (fun v hv=>by
    rw[bn v,eJ (ar l) q ⟨congrFun d3 0,congrFun d3 1⟩] at hv
    ext i;fin_cases i
    · exact hv.1
    · exact hv.2)
   (aQ.1 (B M))
  have ku:deriv (fun w=>g ((aD 2 (ar l)).toFun (ar (l+w)))) 0≠0:=by
   have hd:HasDerivAt (fun w=>g (ar (l+w)-ar l))
    (q 2*(2*l)+q 3*(3*l^2)) 0:=by
    have h0:=(dk l 0).sub_const (ar l);have lS:ar (l+0)-ar l=0:=by simp
    have lg:D3 g (fderiv C_ g 0) (ar (l+0)-ar l):=lS.symm▸(bK 0).hasFDerivAt;have hc:=lg.comp_hasDerivAt 0 h0;exact hc.congr_deriv (by
     have hv:(![2*l,3*l^2]:E2)=(2*l)•Pi.single 0 1+(3*l^2)•Pi.single 1 1:=by ext i;fin_cases i<;>simp
     simp only[b4];change fderiv C_ g 0 ![2*l,3*l^2]=_
     rw[hv,aC,aO,aO,db 0,db 1];simp;ring)
   change deriv (fun w=>g (ar (l+w)-ar l)) 0≠0
   rw[hd.deriv];exact lo
  rcases ch q (aD 2 (ar l)) M (cY 2 _) trivial (by simp[aD,d3]) Set.univ g bJ (fun _ _=>trivial) trivial
   bK.differentiableOn hj
   (fun i=>by rw[db i,b8];fin_cases i<;>rfl) hs with
   ⟨ha,cw,aK⟩
  rcases iu l (cY 2 _) trivial (ds _) bJ (fun _ _=>trivial) trivial bK.differentiableOn hj ku kI.sdiff.isClosed.isOpen_compl (fun h=>h.2 rfl:ar l∉BV\{ar l}) with
   ⟨fv,cQ,af⟩
  let ε:=min ha fv;have bp:0<ε:=cW cw cQ;rcases aK ε bp (az _ _) with⟨H,c0,ag⟩;rcases af ε bp (aL _ _) with⟨I,cP,ap⟩;let δ:C_:=((min H I:R_):C_);have br:0<min H I:=cW c0 cP;have O: ‖δ‖=min H I:=by simp[δ,Complex.norm_real,abs_of_pos br]
  have eq:=ag δ (O▸br) (O▸az _ _);rcases ap δ (O▸br) (O▸aL _ _) with⟨hf,hM,hV,lI,lv,e2⟩;have kP:hf∉BV:=fun h=>lI ⟨h,lv⟩;have kv:L₀ ⟨cp (ar l),cO _⟩=0:=gc fun h=>hA (Jy Subtype.val h)
  rw[kv,d3,gH hM ((hk hf hV kP).trans lF) (fun x h4 lT=>hb x fun hQ=>lT (e2 x h4 hQ))] at eq
  omega
 rcases e1 0 with⟨q,_,k9,ha,cw,aK⟩;let g:E2→C_:=fun w=>q 2*w 0+q 3*w 1;have kJ:ar 0=0:=by ext i;fin_cases i<;>simp[ar]
 have lu:(fun w:C_=>g ((aD 2 0).toFun (ar (0+w))))=fun w=>q 2*w^2+q 3*w^3:=by ext w;simp[g,aD,ar]
 have hF: ∀w:C_,HasDerivAt (fun u=>q 2*u^2+q 3*u^3)
  (2*q 2*w+3*q 3*w^2) w:=fun w=>by
  exact((((bg w).pow 2).const_mul (q 2)).add (((bg w).pow 3).const_mul (q 3))).congr_deriv (by norm_num;ring)
 have ku:deriv (fun w=>g ((aD 2 0).toFun (ar (0+w)))) 0=0:=by rw[lu,(hF 0).deriv];ring
 have ld:deriv (deriv (fun w=>g ((aD 2 0).toFun (ar (0+w))))) 0≠0:=by
  have he:deriv (fun u=>q 2*u^2+q 3*u^3)=fun w=>2*q 2*w+3*q 3*w^2:=funext fun w=>(hF w).deriv
  rw[lu,he]
  have lj:HasDerivAt (fun w:C_=>2*q 2*w+3*q 3*w^2) (2*q 2) 0:=by exact(((bg (0:C_)).const_mul (2*q 2)).add (((bg (0:C_)).pow 2).const_mul (3*q 3))).congr_deriv (by norm_num)
  rw[lj.deriv];exact bE bL k9
 rcases fI (g:=g) 0 (cY 2 0) trivial (by simp[aD,kJ])
  bJ (fun _ _=>trivial) trivial (((aR 0).const_mul (q 2)).add ((aR 1).const_mul (q 3))).differentiableOn (by simp[g]) ku ld
  bJ trivial with⟨fv,cQ,af⟩
 let ε:=min ha fv;have bp:0<ε:=cW cw cQ;rcases aK ε bp (az _ _) with⟨H,c0,ag⟩;rcases af ε bp (aL _ _) with⟨I,cP,ap⟩;let δ:C_:=((min H I:R_):C_);have br:0<min H I:=cW c0 cP;have O: ‖δ‖=min H I:=by simp[δ,Complex.norm_real,abs_of_pos br]
 have eq:=ag δ (O▸br) (O▸az _ _);rcases ap δ (O▸br) (O▸aL _ _) with
  ⟨hf,ky,kR,hM,lc,hV,kU,_,_,lx,lw,e2⟩
 rw[kJ] at lx lw
 have lA:=d0 (f:=f'.1) kR hM lc (hI hf hV lx) (hI ky kU lw)
  (fun x h4 k1 kY=>hb x fun hQ=>(e2 x h4 hQ).elim k1 kY)
 rw[lA] at eq;omega
end
private lemma iN:(kashiwaraSchapiraEuler aa (single ⟨ah,aB⟩ 1)).1 0= -2:=by
 let B:{Λ:Set E4 // Vd aa Λ}:=⟨ah,aB⟩;have l: ∃f:CF (ae 2),IsCharacteristicCycle aa f (single B 1):=⟨⟨b5,gW⟩,ga⟩;have heq:kashiwaraSchapiraEuler aa (single B 1)=Classical.choose l:=by simp[kashiwaraSchapiraEuler,kashiwaraSchapiraEulerGen,dif_pos l]
 rw[heq]
 exact fo (fx l)
end
end Z
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501507.main) := by
  intro hmain
  have hLag : OMA.S_mo_501507.IsIrredConicLagrangian Z.aa (OMA.S_mo_501507.conormalClosure Z.aa Z.dl 1) :=
    Z.jT.symm ▸ Z.aB
  have h0 := congrArg (fun f : OMA.S_mo_501507.CF (Z.ae 2) => f.1 0)
    (hmain 2 (Fin 2 → ℂ) (Fin (2 + 2) → ℂ) (Z.ae 2) (Z.ae (2 + 2))
      Z.aa 1 Z.dl Z.gE hLag)
  have hlhs : (OMA.S_mo_501507.kashiwaraSchapiraEuler Z.aa
      (Finsupp.single ⟨OMA.S_mo_501507.conormalClosure Z.aa Z.dl 1, hLag⟩ 1)).1 0 = -2 := by
    have hsub : (⟨OMA.S_mo_501507.conormalClosure Z.aa Z.dl 1, hLag⟩ :
        { Λ : Set (Fin (2 + 2) → ℂ) // OMA.S_mo_501507.IsIrredConicLagrangian Z.aa Λ }) =
        ⟨Z.ah, Z.aB⟩ :=
      Subtype.ext Z.jT
    rw [hsub]; exact Z.iN
  have hrhs : (OMA.S_mo_501507.zeroSectionRes Z.aa (OMA.S_mo_501507.macphersonT (Z.ae (2 + 2))
      (Finsupp.single ⟨OMA.S_mo_501507.conormalClosure Z.aa Z.dl 1, ⟨2, hLag.1⟩⟩ 1))).1 0 = 1 := by
    have hsub : (⟨OMA.S_mo_501507.conormalClosure Z.aa Z.dl 1, ⟨2, hLag.1⟩⟩ :
        { W : Set (Fin (2 + 2) → ℂ) //
          ∃ d : ℕ, OMA.S_mo_501507.IsIrredClosedSubvariety (Z.ae (2 + 2)) W d }) =
        ⟨Z.ah, ⟨2, Z.aB.1⟩⟩ :=
      Subtype.ext Z.jT
    rw [hsub]; exact Z.jz
  rw [hlhs, hrhs] at h0
  omega
