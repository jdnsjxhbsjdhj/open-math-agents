import FormalConjectures.Paper.RiemannHypothesisEquivalents
import Mathlib

-- Credit: @GusEllerm
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/368289
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/143191
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/31972
-- Robin's criterion, both directions: RH holds iff σ(n) < exp(γ) n log log n for all n > 5040.
-- The `open .. renaming` lines below only give short local names to library lemmas used many times.
open _root_ renaming AnalyticOnNhd->An,Bool.and_eq_true->Bo,Continuous->Cn,ContinuousOn->Co,
 Differentiable->De,DifferentiableAt->Df,DifferentiableOn->Di,Filter.Eventually.of_forall->Fi,
 HasDerivAt->Ha,HurwitzZeta.evenKernel->Hu,IntervalIntegrable->It,LSeries.term->LS,
 MeasureTheory.MeasureSpace.volume->Me,Or.inl->Oi,RiemannHypothesis->Ri,Summable->Su,
 ZetaAsymptotics.term->Ze,abs_le->al,abs_mul->au,abs_nonneg->ao,abs_of_nonneg->af,abs_of_pos->ab,
 analyticOn_riemannZeta->ay,analyticOrderAt->an,completedRiemannZeta₀->cm,congrArg->cn,
 continuousOn_const->cO,continuousOn_id->c0,continuous_const->ct,continuous_id->c1,deriv->de,
 differentiableAt_const->dr,differentiableAt_id->di,differentiableAt_riemannZeta->dA,
 differentiableOn_id->dO,differentiable_const->dt,differentiable_id->db,
 differentiable_riemannZeta₁->da,dist_zero_right->ds,div_eq_mul_inv->dq,div_le_div_iff₀->dv,
 div_le_div_of_nonneg_left->d1,div_le_div_of_nonneg_right->dd,div_le_iff₀->df,
 div_mul_eq_mul_div->dm,div_nonneg->dn,div_pos->d0,harmonic->ag,hasDerivAt_id->aa,
 hasDerivAt_iff_tendsto_slope->ak,hasDerivAt_pow->aj,hasSum_iff_tendsto_nat_of_nonneg->aq,
 if_neg->ie,integrableOn_Ioi_rpow_of_lt->ir,interior_subset->iu,intervalIntegrable_const->iI,
 intervalIntegrable_iff_integrableOn_Ioc_of_le->i8,inv_lt_one_of_one_lt₀->iv,
 isOpen_compl_singleton->ip,isOpen_lt->iO,le_div_iff₀->lv,le_trans->lr,logDeriv_apply->lD,
 lt_of_lt_of_le->lf,measurableSet_Ioc->ma,measurableSet_Ioi->me,mem_ball_iff_norm->mb,
 monotoneOn_of_deriv_nonneg->mO,mul_assoc->m1,mul_comm->mc,mul_div_cancel_left₀->m7,mul_le_mul->m2,
 mul_le_mul_of_nonneg_left->mf,mul_le_mul_of_nonneg_right->ml,mul_lt_mul_of_pos_right->mh,
 mul_ne_zero->mn,mul_nonneg->mg,mul_one->m0,ne_of_gt->ng,neg_add_cancel->n2,nhdsWithin_le_nhds->nh,
 norm_add_le->nd,norm_div->nm,norm_mul->n0,norm_nonneg->nn,norm_sub_le->nb,
 norm_tsum_le_tsum_norm->nt,of_decide_eq_true->oi,one_div->oe,one_div_le_one_div_of_le->od,
 one_lt_pow₀->ow,one_mul->om,pow_ne_zero->pw,pow_nonneg->pe,riemannZeta->ri,
 riemannZeta_eq_inv_sub_mul->rq,riemannZeta_ne_zero_of_one_le_re->rZ,riemannZeta₁->rm,
 self_mem_nhdsWithin->sh,smul_eq_mul->sm,squeeze_zero_norm'->s6,starRingEnd->sa,sub_eq_zero->s3,
 sub_ne_zero->sb,summable_nat_add_iff->si,tendsto_const_nhds->te,tendsto_natCast_atTop_atTop->tn,
 tendsto_nhds_unique->td,tendsto_rpow_neg_atTop->tp,tendsto_zero_iff_norm_tendsto_zero->tz,
 zero_add->ze,zero_le_one->zr,ContinuousOn.div->d2,ENNReal.ofReal->o0,MeromorphicOn.divisor->d4,
 Set.Finite.mem_toFinset->mF
open ArithmeticFunction renaming LSeries_vonMangoldt_eq_deriv_riemannZeta_div->Lr,
 vonMangoldt_apply_prime->vn,vonMangoldt_nonneg->vo
open Complex renaming Gamma->ga,Gammaℝ->Ga,Gammaℝ_def->Gd,Gammaℝ_ne_zero_of_re_pos->Gn,I->I0,
 abs_im_le_norm->ai,abs_re_le_norm->a1,continuous_ofReal->cf,continuous_re->cr,
 cpow_def_of_ne_zero->c2,cpow_ne_zero_iff->cw,
 differentiableOn_compl_singleton_and_continuousAt_iff->dc,digamma->dg,dist_eq->d3,exp->e3,log->l3,
 natCast_re->n3,neg_re->n1,normSq_apply->nq,normSq_eq_norm_sq->nS,norm_cpow_eq_rpow_re_of_pos->nc,
 norm_le_abs_re_add_abs_im->n4,norm_natCast->nC,norm_real->na,ofReal_cpow->oc,ofReal_im->o2,
 ofReal_log->oo,ofReal_mul->ou,ofReal_natCast->ot,ofReal_ne_zero->oR,ofReal_neg->og,
 ofReal_ofNat->oN,ofReal_re->oa,ofReal_sub->os,one_re->o1,re->r7,sub_re->s4
open Filter renaming Tendsto->Te,atTop->aT,eventually_ge_atTop->ee
open Finset renaming Icc->Ic,Icc_subset_Icc_right->Ib,filter_subset->fi,mem_Icc->mI,mem_coe->m3,
 mem_filter->mm,mem_insert->mi,mem_insert_of_mem->m4,mem_insert_self->m8,mem_range->mr,
 not_nonempty_iff_eq_empty->np,range->ra,sum_add_distrib->sj,sum_congr->su,
 sum_filter_add_sum_filter_not->sg,sum_insert->s7,sum_le_sum->ss,
 sum_le_sum_of_subset_of_nonneg->sf,sum_range_succ->sn,sum_sub_distrib->s8,sum_subset->s5
open MeasureTheory renaming AEStronglyMeasurable->AE,Integrable->Ie,IntegrableOn->In,
 ae_restrict_mem->ar,integral_const_mul->ig,integral_indicator->i3,integral_sub->ib,
 intervalIntegral_tendsto_integral_Ioi->i7,norm_integral_le_integral_norm->ni,
 setIntegral_congr_fun->se,setIntegral_mono_on->sI
open Metric renaming ball->ba,ball_subset_closedBall->bl,closedBall->cd,mem_ball->m6,
 mem_closedBall->md,mem_closedBall_self->mB,tendsto_atTop->ta
open Nat renaming Prime->Pr,cast_nonneg->ca,cast_pos->cp,cast_sub->cb,cast_zero->cz,
 dvd_iff_mod_eq_zero->dz,floor_le->fl,floor_mono->fo,floor_natCast->fa,log->l1,
 lt_floor_add_one->la,pos_of_ne_zero->po,prime_of_mem_primeFactors->pr,succ_ne_zero->s9
open Real renaming GammaIntegral_convergent->Gm,continuousOn_log->cu,continuous_exp->cx,
 eulerMascheroniConstant->eu,exp->ep,exp_one_gt_d9->en,exp_one_lt_d9->el,exp_pos->eo,
 hasDerivAt_log->ah,log->lg,log_div->ld,log_exp->lx,log_le_iff_le_exp->l8,log_le_log->ll,
 log_le_sub_one_of_pos->lu,log_mul->l5,log_nonneg->ln,log_pos->l0,log_pow->l4,log_rpow->l6,
 log_two_lt_d9->l7,mul_self_sqrt->mq,norm_eq_abs->nr,norm_of_nonneg->nf,pi->p0,pi_pos->ps,
 rpow_add->ro,rpow_le_one_of_one_le_of_nonpos->r9,rpow_le_rpow->rr,rpow_le_rpow_of_exponent_le->rl,
 rpow_le_rpow_of_nonpos->rd,rpow_mul->ru,rpow_natCast->rt,rpow_neg->rn,rpow_nonneg->rp,
 rpow_one->r8,rpow_pos_of_pos->rf,rpow_sub->rb,rpow_zero->rz,sqrt->s0,sqrt_eq_rpow->sw,
 summable_nat_rpow_inv->sv
open Set renaming Icc->I1,Ioc->ic,Ioc_subset_Icc_self->Il,Ioc_subset_Ioi_self->Iu,Ioi->Io,
 Ioi_subset_Ioi->Ii,Ioo->I2,indicator->ia,mem_Ioi->mo,mem_compl_singleton_iff->m5,mem_univ->mv,
 uIcc->uc,uIcc_of_le->uI,uIoc_of_le->uo
open Summable renaming of_norm_bounded->ob,tsum_le_tsum->ts
open intervalIntegral renaming integral_add_adjacent_intervals->ij,integral_congr->i0,
 integral_congr_ae->i9,integral_const->i4,integral_const_mul->i1,integral_eq_sub_of_hasDerivAt->il,
 integral_mono_on->i5,integral_of_le->i2,integral_sub->i6,norm_integral_le_of_norm_le_const->n5
namespace OMA
open Finset ArithmeticFunction
noncomputable def Qb (x:ℝ):ℝ:=
 ∑ n∈Ic 1 ⌊x⌋₊,Λ n
noncomputable def Qm (x:ℝ):ℝ:=
 ∑ n∈Ic 1 ⌊x⌋₊,Λ n/((n:ℝ)*lg n)
noncomputable def Qp (x:ℝ):ℝ:=
 ∫ u in (0:ℝ)..x,Qb u
noncomputable def Qau (x:ℝ):ℝ:=
 ∫ u in Io x,(Qb u-u)/u^2
end OMA
namespace OMA.RobinConverse
open Real MeasureTheory Filter Topology ArithmeticFunction Finset
open scoped BigOperators ArithmeticFunction.sigma
private noncomputable def Qj (x:ℝ) (p:ℕ):ℕ:=
 if p≤⌊s0 x⌋₊ then l1 p (⌊x⌋₊^2)+1 else 1
private noncomputable def QH (x:ℝ):ℕ:=
 ∏ p∈(Ic 1 ⌊x⌋₊).filter Pr,p^Qj x p
private lemma Qc9 (x:ℝ) (p:ℕ):1≤Qj x p:=by
 unfold Qj
 split_ifs<;>omega
private lemma Qdk (x:ℝ):0<QH x:=by
 unfold QH
 refine Finset.prod_pos fun p hp=>?_
 have hpr:p.Prime:=(mm.mp hp).2
 exact pow_pos hpr.pos _
private lemma Qds {x:ℝ} (hx:13≤x):5040<QH x:=by
 have hfl:13≤⌊x⌋₊:=Nat.le_floor hx
 let P:Finset ℕ:=(Ic 1 ⌊x⌋₊).filter Pr
 let Q:Finset ℕ:={2,3,5,7,11,13}
 have hE:Q⊆P:=by
  intro p hp
  simp only [Q,mi,Finset.mem_singleton] at hp
  simp only [P,mm,mI]
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl<;>
   refine ⟨⟨by omega,by omega⟩,by norm_num⟩
 have he4:∏ p∈Q,p≤∏ p∈Q,p^Qj x p:=by
  refine Finset.prod_le_prod' fun p _=>?_
  have h1:1≤Qj x p:=Qc9 x p
  exact le_self_pow₀ (by
   simp only [Q,mi,Finset.mem_singleton] at*
   omega) (by omega)
 have hm7:∏ p∈Q,p^Qj x p≤QH x:=by
  unfold QH
  exact Finset.prod_le_prod_of_subset_of_one_le' hE fun p hp _=>
   Nat.one_le_pow _ _ (mm.mp hp).2.pos
 have hvP:∏ p∈Q,p=30030:=by decide
 omega
private lemma QbT {t:ℝ} (ht0:0≤t) (ht1:t≤1/2):
 -2*t≤lg (1-t):=by
 have hJ:0<1-t:=by linarith
 have h1:lg (1-t)⁻¹≤(1-t)⁻¹-1:=lu (inv_pos.mpr hJ)
 rw [Real.log_inv] at h1
 have h2:(1-t)⁻¹-1=t/(1-t):=by
  field_simp [hJ.ne']
  ring
 have h3:t/(1-t)≤2*t:=by
  rw [df hJ]
  nlinarith
 linarith
private lemma Qc5 (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Ic (a + 1) b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  have hbw : ∀ k ∈ Ic (a + 1) b,
      (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := by
      have := (mI.mp hk).1
      omega
    have hk0 : (0 : ℝ) < k := by positivity
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have haj : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
      field_simp [hk0.ne', hk1.ne']
      ring
    rw [haj, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith
  calc ∑ k ∈ Ic (a + 1) b, (1 : ℝ) / (k : ℝ) ^ 2≤ ∑ k ∈ Ic (a + 1) b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := ss hbw
    _ ≤ 1 / (a : ℝ) := by
      by_cases hab : a + 1 ≤ b
      · have hau : ∀ m : ℕ, a ≤ m →
            ∑ k ∈ Ic (a + 1) m, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
              1 / (a : ℝ) - 1 / (m : ℝ) := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hma : a ≤ m
            · rw [Finset.sum_Icc_succ_top (by omega), ih hma]
              push_cast
              ring
            · have heq : m + 1 = a := by omega
              rw [heq, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
        rw [hau b (by omega)]
        have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
        linarith
      · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]
        positivity
private lemma QcP (x:ℝ):
 ((σ 1 (QH x):ℕ):ℝ)/(QH x:ℝ)=
  ∏ p∈(Ic 1 ⌊x⌋₊).filter Pr,
   (1-(p:ℝ)⁻¹^(Qj x p+1))/(1-(p:ℝ)⁻¹):=by
 let P:Finset ℕ:=(Ic 1 ⌊x⌋₊).filter Pr
 have hlf:∀ p∈P,∀ q∈P,p≠q→Nat.Coprime (p^Qj x p) (q^Qj x q):=by
  intro p hp q hq hpq
  exact ((Nat.coprime_primes (mm.mp hp).2 (mm.mp hq).2).mpr hpq).pow _ _
 have hlz:σ 1 (∏ p∈P,p^Qj x p)=∏ p∈P,σ 1 (p^Qj x p):=
  isMultiplicative_sigma.map_prod (fun p=>p^Qj x p) P
   (fun p hp q hq hpq=>hlf p hp q hq hpq)
 change ((σ 1 (∏ p∈P,p^Qj x p):ℕ):ℝ)/((∏ p∈P,p^Qj x p:ℕ):ℝ)=_
 rw [hlz,Nat.cast_prod,Nat.cast_prod,←Finset.prod_div_distrib]
 refine Finset.prod_congr rfl fun p hp=>?_
 have hpr:p.Prime:=(mm.mp hp).2
 rw [sigma_one_apply_prime_pow hpr]
 push_cast
 have hp1:(1:ℝ)<p:=by exact_mod_cast hpr.one_lt
 have hp0:(p:ℝ)≠0:=by linarith
 have h1p:(1:ℝ)-(p:ℝ)⁻¹≠0:=by
  have:(p:ℝ)⁻¹<1:=iv hp1
  linarith
 have haY:(∑ k∈ra (Qj x p+1),(p:ℝ)^k)/(p:ℝ)^Qj x p=
  ∑ k∈ra (Qj x p+1),((p:ℝ)⁻¹)^k:=by
  rw [Finset.sum_div]
  have hka:=Finset.sum_range_reflect (fun k=>((p:ℝ)⁻¹)^k) (Qj x p+1)
  rw [←hka]
  refine su rfl fun k hk=>?_
  have hk':k≤Qj x p:=Nat.lt_succ_iff.mp (mr.mp hk)
  rw [Nat.add_sub_cancel,inv_pow,←oe]
  rw [div_eq_div_iff (pw _ hp0) (pw _ hp0),om,←pow_add,
   Nat.add_sub_of_le hk']
 rw [haY,geom_sum_eq (ne_of_lt (iv hp1))]
 have haN:(p:ℝ)⁻¹-1≠0:=by
  have:(p:ℝ)⁻¹<1:=iv hp1
  linarith
 rw [div_eq_div_iff haN h1p]
 ring
private lemma Qcc (p N:ℕ) (hp:p.Prime):
 ∑ k∈Ic 1 (l1 p N),(1:ℝ)/((k:ℝ)*(p:ℝ)^k)≤-lg (1-(p:ℝ)⁻¹):=by
 have hp1:(1:ℝ)<p:=by exact_mod_cast hp.one_lt
 have hfu: |(p:ℝ)⁻¹| <1:=by
  rw [ab (by positivity)]
  exact iv hp1
 have hsum:=Real.hasSum_pow_div_log_of_abs_lt_one hfu
 have hbi:HasSum (fun n:ℕ=>((p:ℝ)⁻¹)^(n+1)/(n+1:ℝ)) (-lg (1-(p:ℝ)⁻¹)):=by
  simpa [dq] using hsum
 rw [←hbi.tsum_eq]
 have heC:∀ n:ℕ,0≤((p:ℝ)⁻¹)^(n+1)/(n+1:ℝ):=fun n=>by positivity
 have hbM:∑ n∈ra (l1 p N),((p:ℝ)⁻¹)^(n+1)/(n+1:ℝ)≤
  ∑' n:ℕ,((p:ℝ)⁻¹)^(n+1)/(n+1:ℝ):=
  hbi.summable.sum_le_tsum (ra (l1 p N)) (fun n _=>heC n)
 refine lr ?_ hbM
 have hkt:∑ k∈Ic 1 (l1 p N),(1:ℝ)/((k:ℝ)*(p:ℝ)^k)=
  ∑ n∈ra (l1 p N),((p:ℝ)⁻¹)^(n+1)/(n+1:ℝ):=by
  refine Finset.sum_nbij (fun k=>k-1) ?_ ?_ ?_ ?_
  ·intro k hk
   simp only [mI,mr] at hk ⊢
   omega
  ·intro a ha b hb hab
   have ha':=mI.mp ha
   have hb':=mI.mp hb
   dsimp only at hab
   omega
  ·intro n hn
   refine ⟨n+1,?_,by dsimp only; omega⟩
   have hn':=mr.mp hn
   exact mI.mpr ⟨by omega,by omega⟩
  ·intro k hk
   have hk1:1≤k:=(mI.mp hk).1
   have hE:k-1+1=k:=by omega
   have hnZ:((k-1:ℕ):ℝ)+1=(k:ℝ):=by exact_mod_cast hE
   rw [hE,hnZ,inv_pow]
   ring
 rw [hkt]
private lemma QO {p k:ℕ} (hp:p.Prime) (hk:0<k):(p^k).minFac=p:=by
 have h1:p^k≠1:=(ow hp.one_lt (by omega)).ne'
 have hpZ:(p^k).minFac.Prime:=Nat.minFac_prime h1
 have hbh:(p^k).minFac∣p^k:=Nat.minFac_dvd (p^k)
 exact (Nat.prime_dvd_prime_iff_eq hpZ hp).mp (hpZ.dvd_of_dvd_pow hbh)
private lemma Qcz (x:ℝ):
 Qm x≤∑ p∈(Ic 1 ⌊x⌋₊).filter Pr,-lg (1-(p:ℝ)⁻¹):=by
 unfold Qm
 let P:=(Ic 1 ⌊x⌋₊).filter Pr
 let PP:=(Ic 1 ⌊x⌋₊).filter IsPrimePow
 have hhj:∑ n∈Ic 1 ⌊x⌋₊,Λ n/((n:ℝ)*lg n)=
  ∑ n∈PP,Λ n/((n:ℝ)*lg n):=by
  symm
  refine s5 (fi _ _) fun n hn1 hn=>?_
  have hnot:¬IsPrimePow n:=fun hpp=>hn (mm.mpr ⟨hn1,hpp⟩)
  rw [vonMangoldt_eq_zero_iff.mpr hnot,zero_div]
 calc ∑ n∈Ic 1 ⌊x⌋₊,Λ n/((n:ℝ)*lg n)=∑ n∈PP,Λ n/((n:ℝ)*lg n):=hhj
  _=∑ p∈P,∑ k∈Ic 1 (l1 p ⌊x⌋₊),(1:ℝ)/((k:ℝ)*(p:ℝ)^k):=by
       symm
       rw [Finset.sum_sigma']
       refine Finset.sum_nbij'
        (fun pk=>pk.1^pk.2)
        (fun n=>⟨n.minFac,padicValNat n.minFac n⟩)
        ?_ ?_ ?_ ?_ ?_
       ·intro pk hpk
        simp only [Finset.mem_sigma,P,PP,mm,mI] at hpk ⊢
        rcases hpk with ⟨⟨⟨_,hpN⟩,hpr⟩,⟨hk1,hr7⟩⟩
        have hN0:0<⌊x⌋₊:=lf hpr.pos hpN
        refine ⟨⟨Nat.one_le_pow _ _ hpr.pos,
         (Nat.le_log_iff_pow_le hpr.one_lt hN0.ne').mp hr7⟩,
         hpr.isPrimePow.pow (by omega)⟩
       ·intro n hn
        simp only [PP,P,Finset.mem_sigma,mm,mI] at hn ⊢
        rcases hn with ⟨⟨hn1,hnN⟩,hpp⟩
        rcases (isPrimePow_nat_iff n).mp hpp with ⟨p,k,hpr,hk0,rfl⟩
        have hm:(p^k).minFac=p:=QO hpr (by omega)
        have hfQ:padicValNat p (p^k)=k:=by
         let:Fact p.Prime:=⟨hpr⟩
         exact padicValNat.prime_pow k
        rw [hm,hfQ]
        have hrb:p≤p^k:=le_self_pow₀ hpr.one_lt.le (by omega)
        have hN0:0<⌊x⌋₊:=lf (Nat.one_le_pow _ _ hpr.pos) hnN
        exact ⟨⟨⟨hpr.pos,lr hrb hnN⟩,hpr⟩,
         ⟨hk0,(Nat.le_log_iff_pow_le hpr.one_lt hN0.ne').mpr hnN⟩⟩
       ·intro pk hpk
        simp only [Finset.mem_sigma,P,mm,mI] at hpk
        rcases hpk with ⟨⟨_,hpr⟩,⟨hk1,_⟩⟩
        have hm:(pk.1^pk.2).minFac=pk.1:=QO hpr (by omega)
        have hfQ:padicValNat pk.1 (pk.1^pk.2)=pk.2:=by
         let:Fact pk.1.Prime:=⟨hpr⟩
         exact padicValNat.prime_pow pk.2
        exact Sigma.ext hm (heq_of_eq (by rw [hm,hfQ]))
       ·intro n hn
        simp only [PP,mm] at hn
        rcases (isPrimePow_nat_iff n).mp hn.2 with ⟨p,k,hpr,hk0,rfl⟩
        have hm:(p^k).minFac=p:=QO hpr (by omega)
        have hfQ:padicValNat p (p^k)=k:=by
         let:Fact p.Prime:=⟨hpr⟩
         exact padicValNat.prime_pow k
        rw [hm,hfQ]
       ·intro pk hpk
        simp only [Finset.mem_sigma,P,mm,mI] at hpk
        rcases hpk with ⟨⟨_,hpr⟩,⟨hk1,_⟩⟩
        rw [vonMangoldt_apply_pow (by omega),vn hpr]
        have hpS:lg (pk.1:ℝ)≠0:=
         ng (l0 (by exact_mod_cast hpr.one_lt))
        rw [Nat.cast_pow,l4]
        field_simp [hpS]
  _≤∑ p∈P,-lg (1-(p:ℝ)⁻¹):=
       ss fun p hp=>Qcc p ⌊x⌋₊ (mm.mp hp).2
private lemma Qck {x:ℝ} (hx:13≤x):
 Qm x-6/s0 x≤lg (((σ 1 (QH x):ℕ):ℝ)/(QH x:ℝ)):=by
 let P:=(Ic 1 ⌊x⌋₊).filter Pr
 rw [QcP x]
 have hb3:∀ p∈P,
  0<(1-(p:ℝ)⁻¹^(Qj x p+1))/(1-(p:ℝ)⁻¹):=by
  intro p hp
  have hpr:p.Prime:=(mm.mp hp).2
  have hp1:(1:ℝ)<p:=by exact_mod_cast hpr.one_lt
  have hinv:(p:ℝ)⁻¹<1:=iv hp1
  have hpow:(p:ℝ)⁻¹^(Qj x p+1)<1:=pow_lt_one₀ (by positivity) hinv (by omega)
  exact d0 (by linarith) (by linarith)
 rw [Real.log_prod (fun p hp=>(hb3 p hp).ne')]
 have had:∑ p∈P,lg ((1-(p:ℝ)⁻¹^(Qj x p+1))/(1-(p:ℝ)⁻¹))=
  (∑ p∈P,-lg (1-(p:ℝ)⁻¹))+
  (∑ p∈P,lg (1-(p:ℝ)⁻¹^(Qj x p+1))):=by
  rw [←sj]
  refine su rfl fun p hp=>?_
  have hpr:p.Prime:=(mm.mp hp).2
  have hp1:(1:ℝ)<p:=by exact_mod_cast hpr.one_lt
  have hinv:(p:ℝ)⁻¹<1:=iv hp1
  have hpow:(p:ℝ)⁻¹^(Qj x p+1)<1:=pow_lt_one₀ (by positivity) hinv (by omega)
  rw [ld (by linarith) (by linarith)]
  ring
 rw [had]
 have hS:Qm x≤∑ p∈P,-lg (1-(p:ℝ)⁻¹):=Qcz x
 have hvW:-(6/s0 x)≤∑ p∈P,lg (1-(p:ℝ)⁻¹^(Qj x p+1)):=by
  have hbw:∀ p∈P,
   -2*((p:ℝ)⁻¹^(Qj x p+1))≤lg (1-(p:ℝ)⁻¹^(Qj x p+1)):=by
   intro p hp
   have hpr:p.Prime:=(mm.mp hp).2
   have hp2:(2:ℝ)≤p:=by exact_mod_cast hpr.two_le
   have hinv:(p:ℝ)⁻¹≤1/2:=by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    linarith
   refine QbT (by positivity) ?_
   calc (p:ℝ)⁻¹^(Qj x p+1)≤(p:ℝ)⁻¹^1:=pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
    _≤1/2:=by simpa using hinv
  refine lr ?_ (ss hbw)
  rw [←Finset.mul_sum]
  suffices hsum:∑ p∈P,(p:ℝ)⁻¹^(Qj x p+1)≤3/s0 x by
   have hmul:-(6/s0 x)=-2*(3/s0 x):=by ring
   linarith
  let P1:=P.filter (fun p=>p≤⌊s0 x⌋₊)
  let P2:=P.filter (fun p=>¬p≤⌊s0 x⌋₊)
  rw [←sg P (fun p=>p≤⌊s0 x⌋₊)]
  have hsm:3≤ s0 x:=by
   rw [Real.le_sqrt (by norm_num) (by linarith)]
   linarith
  have hvJ:3≤⌊s0 x⌋₊:=Nat.le_floor hsm
  have ht5:s0 x/2≤(⌊s0 x⌋₊:ℝ):=by
   have:=Nat.sub_one_lt_floor (s0 x)
   linarith
  have huk:x/2≤(⌊x⌋₊:ℝ):=by
   have:=Nat.sub_one_lt_floor x
   linarith
  have h1:∑ p∈P1,(p:ℝ)⁻¹^(Qj x p+1)≤1/s0 x:=by
   have hbound:∀ p∈P1,(p:ℝ)⁻¹^(Qj x p+1)≤4/x^2:=by
    intro p hp
    have haf:=mm.mp hp
    have hpr:p.Prime:=(mm.mp haf.1).2
    have hle:p≤⌊s0 x⌋₊:=haf.2
    have haC:Qj x p=l1 p (⌊x⌋₊^2)+1:=by
     unfold Qj; simp [hle]
    have hgt:⌊x⌋₊^2<p^(l1 p (⌊x⌋₊^2)+1):=
     Nat.lt_pow_succ_log_self hpr.one_lt _
    have hqL:(x/2)^2≤(p:ℝ)^(Qj x p+1):=by
     have h1':(⌊x⌋₊:ℝ)^2≤(p:ℝ)^Qj x p:=by
      rw [haC]
      exact_mod_cast hgt.le
     have h2':(p:ℝ)^Qj x p≤(p:ℝ)^(Qj x p+1):=by
      rw [pow_succ]
      have:(1:ℝ)≤p:=by exact_mod_cast hpr.one_lt.le
      nlinarith [pe (show (0:ℝ)≤p by positivity) (Qj x p)]
     nlinarith
    rw [inv_pow]
    calc ((p:ℝ)^(Qj x p+1))⁻¹≤((x/2)^2)⁻¹:=inv_anti₀ (by positivity) hqL
     _=4/x^2:=by field_simp; ring
   calc ∑ p∈P1,(p:ℝ)⁻¹^(Qj x p+1)≤∑ _p∈P1,(4/x^2):=ss hbound
    _=(P1.card:ℝ)*(4/x^2):=by simp
    _≤ s0 x*(4/x^2):=by
         have hE:P1⊆Ic 1 ⌊s0 x⌋₊:=by
          intro p hp
          have haf:=mm.mp hp
          exact mI.mpr ⟨(mI.mp (mm.mp haf.1).1).1,haf.2⟩
         have hc2:P1.card≤⌊s0 x⌋₊:=by
          simpa using Finset.card_le_card hE
         have huo:(P1.card:ℝ)≤ s0 x:=
          lr (by exact_mod_cast hc2) (fl (by positivity))
         gcongr
    _≤1/s0 x:=by
         have hn8:0<s0 x:=by positivity
         rw [mul_div_assoc',dv (by positivity) hn8]
         have hv3:s0 x*s0 x=x:=mq (by linarith)
         nlinarith
  have h2:∑ p∈P2,(p:ℝ)⁻¹^(Qj x p+1)≤2/s0 x:=by
   have heq:∑ p∈P2,(p:ℝ)⁻¹^(Qj x p+1)=∑ p∈P2,(1:ℝ)/(p:ℝ)^2:=by
    refine su rfl fun p hp=>?_
    have hnot:¬p≤⌊s0 x⌋₊:=(mm.mp hp).2
    have haC:Qj x p=1:=by unfold Qj; simp [hnot]
    rw [haC,inv_pow,oe]
   rw [heq]
   have hE:P2⊆Ic (⌊s0 x⌋₊+1) ⌊x⌋₊:=by
    intro p hp
    have haf:=mm.mp hp
    have hcX:=mI.mp (mm.mp haf.1).1
    exact mI.mpr ⟨by omega,hcX.2⟩
   calc ∑ p∈P2,(1:ℝ)/(p:ℝ)^2≤∑ k∈Ic (⌊s0 x⌋₊+1) ⌊x⌋₊,(1:ℝ)/(k:ℝ)^2:=
         sf hE fun _ _ _=>by positivity
    _≤1/(⌊s0 x⌋₊:ℝ):=Qc5 ⌊s0 x⌋₊ ⌊x⌋₊ (by omega)
    _≤2/s0 x:=by
         rw [dv (by positivity) (by positivity)]
         linarith
  have hvw:1/s0 x+2/s0 x=3/s0 x:=by ring
  change ∑ p∈P1,(p:ℝ)⁻¹^(Qj x p+1)+∑ p∈P2,(p:ℝ)⁻¹^(Qj x p+1)≤_
  linarith
 linarith
private lemma Qdw {x:ℝ} (hx:13≤x):
 lg (QH x:ℝ)≤Qb x+2*s0 x*lg x:=by
 let P:=(Ic 1 ⌊x⌋₊).filter Pr
 unfold QH
 rw [Nat.cast_prod,Real.log_prod (fun p hp=>by
  have hpr:=(mm.mp hp).2
  exact_mod_cast (pow_pos hpr.pos _).ne')]
 have hjV:∑ p∈P,lg ((p^Qj x p:ℕ):ℝ)=
  (∑ p∈P,lg (p:ℝ))+
  (∑ p∈P,((Qj x p-1:ℕ):ℝ)*lg (p:ℝ)):=by
  rw [←sj]
  refine su rfl fun p _=>?_
  rw [Nat.cast_pow,l4]
  have h1:1≤Qj x p:=Qc9 x p
  have hcast:(Qj x p:ℝ)=1+((Qj x p-1:ℕ):ℝ):=by
   have:Qj x p=1+(Qj x p-1):=by omega
   exact_mod_cast this
  rw [hcast]
  ring
 rw [hjV]
 have h1:∑ p∈P,lg (p:ℝ)≤Qb x:=by
  unfold Qb
  have hEq:∑ p∈P,lg (p:ℝ)=∑ p∈P,Λ p:=
   su rfl fun p hp=>(vn (mm.mp hp).2).symm
  rw [hEq]
  exact sf (fi _ _) fun _ _ _=>
   vo
 have h2:∑ p∈P,((Qj x p-1:ℕ):ℝ)*lg (p:ℝ)≤
  2*s0 x*lg x:=by
  let P1:=P.filter (fun p=>p≤⌊s0 x⌋₊)
  rw [←sg P (fun p=>p≤⌊s0 x⌋₊)]
  have hzero:∑ p∈P.filter (fun p=>¬p≤⌊s0 x⌋₊),
   ((Qj x p-1:ℕ):ℝ)*lg (p:ℝ)=0:=by
   refine Finset.sum_eq_zero fun p hp=>?_
   have hnot:¬p≤⌊s0 x⌋₊:=(mm.mp hp).2
   have:Qj x p=1:=by unfold Qj; simp [hnot]
   simp [this]
  rw [hzero,add_zero]
  have hbound:∀ p∈P1,((Qj x p-1:ℕ):ℝ)*lg (p:ℝ)≤2*lg x:=by
   intro p hp
   have haf:=mm.mp hp
   have hpr:p.Prime:=(mm.mp haf.1).2
   have hle:p≤⌊s0 x⌋₊:=haf.2
   have haC:Qj x p-1=l1 p (⌊x⌋₊^2):=by
    unfold Qj; simp [hle]
   rw [haC]
   have hat:(p:ℝ)^l1 p (⌊x⌋₊^2)≤x^2:=by
    have hky:p^l1 p (⌊x⌋₊^2)≤⌊x⌋₊^2:=
     Nat.pow_log_le_self p (by
      have:13≤⌊x⌋₊:=Nat.le_floor hx
      positivity)
    have h1':((p^l1 p (⌊x⌋₊^2):ℕ):ℝ)≤(⌊x⌋₊:ℝ)^2:=by exact_mod_cast hky
    have h2':(⌊x⌋₊:ℝ)≤x:=fl (by linarith)
    push_cast at h1'
    nlinarith
   have hag:=ll (pow_pos (by exact_mod_cast hpr.pos) _) hat
   rw [l4,l4] at hag
   simpa using hag
  calc ∑ p∈P1,((Qj x p-1:ℕ):ℝ)*lg (p:ℝ)≤∑ _p∈P1,(2*lg x):=ss hbound
   _=(P1.card:ℝ)*(2*lg x):=by simp
   _≤ s0 x*(2*lg x):=by
        have hE:P1⊆Ic 1 ⌊s0 x⌋₊:=by
         intro p hp
         have haf:=mm.mp hp
         exact mI.mpr ⟨(mI.mp (mm.mp haf.1).1).1,haf.2⟩
        have hc2:(P1.card:ℝ)≤ s0 x:=
         lr (by exact_mod_cast (by simpa using Finset.card_le_card hE:P1.card≤⌊s0 x⌋₊))
          (fl (by positivity))
        have hai:0≤lg x:=ln (by linarith)
        nlinarith
   _=2*s0 x*lg x:=by ring
 linarith
private noncomputable def Qbi (x:ℝ):ℝ:=
 8/s0 x-
  (Qm x-lg (lg x)-eu-
   (Qb x-x)/(x*lg x))
private lemma Qdt
 (hbe:∀ n>5040,(σ 1 n:ℝ)<ep eu*n*lg (lg n))
 {x:ℝ} (hx:13≤x):0≤Qbi x:=by
 have hqb:5040<QH x:=Qds hx
 have hY:(0:ℝ)<QH x:=by exact_mod_cast Qdk x
 have hkM:(1:ℝ)<lg (QH x:ℝ):=by
  have hM3:ep 1<(QH x:ℝ):=by
   have he:ep 1<3:=el.trans (by norm_num)
   have h5:(5040:ℝ)<QH x:=by exact_mod_cast hqb
   linarith
  have:=Real.log_lt_log (eo 1) hM3
  simpa using this
 have hbT:0<lg (lg (QH x:ℝ)):=l0 hkM
 have hvR:=hbe (QH x) hqb
 have hjZ:((σ 1 (QH x):ℕ):ℝ)/(QH x:ℝ)<
  ep eu*lg (lg (QH x:ℝ)):=by
  rw [div_lt_iff₀ hY]
  linarith
 have haw:0<((σ 1 (QH x):ℕ):ℝ)/(QH x:ℝ):=by
  have h1:1≤σ 1 (QH x):=by
   have:QH x∣QH x:=dvd_rfl
   have haf:QH x∈(QH x).divisors:=Nat.mem_divisors.mpr ⟨this,(Qdk x).ne'⟩
   have hle:QH x≤σ 1 (QH x):=by
    rw [sigma_apply]
    have h1':=Finset.single_le_sum (f:=fun d=>d^1) (fun _ _=>Nat.zero_le _) haf
    simpa using h1'
   omega
  positivity
 have htG:lg (((σ 1 (QH x):ℕ):ℝ)/(QH x:ℝ))<
  eu+lg (lg (lg (QH x:ℝ))):=by
  have h1:=Real.log_lt_log haw hjZ
  rw [l5 (eo _).ne' hbT.ne',lx] at h1
  exact h1
 have haJ:0<lg x:=l0 (by linarith)
 have hlj:=Qdw hx
 have h1:lg (lg (QH x:ℝ))≤
  lg x+(Qb x-x)/x+2*lg x/s0 x:=by
  have hA:lg (lg (QH x:ℝ))=lg x+lg (lg (QH x:ℝ)/x):=by
   rw [ld (by linarith) (by linarith)]
   ring
  have hB:lg (lg (QH x:ℝ)/x)≤lg (QH x:ℝ)/x-1:=
   lu (d0 (by linarith) (by linarith))
  have hC:lg (QH x:ℝ)/x-1≤(Qb x-x)/x+2*lg x/s0 x:=by
   have hsq:s0 x*s0 x=x:=mq (by linarith)
   have hdiv:lg (QH x:ℝ)/x≤(Qb x+2*s0 x*lg x)/x:=
    dd hlj (by linarith)
   have heq:(Qb x+2*s0 x*lg x)/x-1=
    (Qb x-x)/x+2*lg x/s0 x:=by
    have hx0:x≠0:=by linarith
    have hlD:s0 x≠0:=(Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hx0,hlD]
    nlinarith [hsq]
   linarith
  linarith
 have h2:lg (lg (lg (QH x:ℝ)))≤
  lg (lg x)+(Qb x-x)/(x*lg x)+2/s0 x:=by
  have hA:lg (lg (lg (QH x:ℝ)))=
   lg (lg x)+lg (lg (lg (QH x:ℝ))/lg x):=by
   rw [ld hbT.ne' haJ.ne']
   ring
  have hB:lg (lg (lg (QH x:ℝ))/lg x)≤
   lg (lg (QH x:ℝ))/lg x-1:=
   lu (d0 hbT haJ)
  have hC:lg (lg (QH x:ℝ))/lg x-1≤
   (Qb x-x)/(x*lg x)+2/s0 x:=by
   have hdiv:=dd h1 haJ.le
   have heq:(lg x+(Qb x-x)/x+2*lg x/s0 x)/lg x-1=
    (Qb x-x)/(x*lg x)+2/s0 x:=by
    have hx0:x≠0:=by linarith
    have hlD:s0 x≠0:=(Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hx0,haJ.ne',hlD]
    ring
   linarith
  linarith
 have hhv:=Qck hx
 have hvC:6/s0 x+2/s0 x=8/s0 x:=by ring
 unfold Qbi
 linarith
private lemma Qat (t:ℝ):(ri (t:ℂ)).im=0:=by
 have he3:=riemannZeta_conj (t:ℂ)
 rw [Complex.conj_ofReal] at he3
 exact Complex.conj_eq_iff_im.mp he3.symm
private lemma Qcd (t:ℝ):(rm (t:ℂ)).im=0:=by
 by_cases ht:t=1
 ·subst ht; simp
 ·have hne:(t:ℂ)≠1:=by exact_mod_cast ht
  have hmul:=rq hne
  have hE:(t:ℂ)-1≠0:=sb.mpr hne
  have heq:rm (t:ℂ)=((t:ℂ)-1)*ri (t:ℂ):=by
   rw [hmul,←m1,mul_inv_cancel₀ hE,om]
  rw [heq,Complex.mul_im,s4,oa,o1,
   Complex.sub_im,o2,Complex.one_im,Qat]
  ring
private lemma Qbz {s:ℂ} (hs:0<s.re) (n:ℕ):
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
 have hQ:∀ t∈I1 a b,Ha φ ((-s)*(t:ℂ)^(-s-1)) t:=by
  intro t ht
  have ht0:(0:ℝ)<t:=lf ha ht.1
  have hne:(t:ℂ)≠0:=oR.mpr ht0.ne'
  have h2:Ha (fun z:ℂ=>z^(-s)) ((-s)*(t:ℂ)^(-s-1)) (t:ℂ):=by
   simpa using (aa (t:ℂ)).cpow_const (c:=-s) (Oi (by simpa using ht0))
  simpa [φ] using h2.comp_ofReal
 have hbound:∀ t∈I1 a b,‖(-s)*(t:ℂ)^(-s-1)‖≤‖s‖*a^(-(s.re+1)):=by
  intro t ht
  have ht0:(0:ℝ)<t:=lf ha ht.1
  rw [n0,norm_neg,nc ht0]
  have hre:(-s-1).re=-(s.re+1):=by simp; ring
  rw [hre]
  refine mf ?_ (nn s)
  exact rd ha ht.1 (by linarith)
 have hhC:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
  (fun t ht=>(hQ t ht).hasDerivWithinAt)
  (fun t ht=>hbound t ht)
  (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
 have hkU:‖b-a‖=1:=by rw [hba,nf zr]
 rw [hkU,m0,norm_sub_rev] at hhC
 simpa [φ,a,b] using hhC
private lemma Qbl {u:ℝ} (hu:0<u):
 Su (fun n:ℕ=>((2*n+1:ℝ)^(-(u+1)))):=by
 have h1:Su (fun k:ℕ=>((k:ℝ)^(-(u+1)))):=by
  have:=sv.mpr (show 1<u+1 by linarith)
  refine this.congr fun k=>?_
  rw [rn (ca k)]
 have hinj:Function.Injective (fun n:ℕ=>2*n+1):=fun a b h=>by
  dsimp only at h; omega
 have h2:=h1.comp_injective hinj
 refine h2.congr fun n=>?_
 dsimp only [Function.comp_apply]
 push_cast
 rfl
private lemma QcI {s:ℂ} (hs:0<s.re) (hs1:s≠1):
 (1-(2:ℂ)^(1-s))*ri s=
  ∑' n:ℕ,(((2*n+1:ℕ):ℂ)^(-s)-((2*n+2:ℕ):ℂ)^(-s)):=by
 let U:Set ℂ:={z:ℂ | 0<z.re}
 have haa:IsOpen U:=iO ct cr
 have hcN:IsPreconnected U:=
  (convex_halfSpace_re_gt 0).isPreconnected
 let LHS:ℂ→ℂ:=fun z=>
  if z=1 then l3 2 else (1-(2:ℂ)^(1-z))*ri z
 let RHS:ℂ→ℂ:=fun z=>
  ∑' n:ℕ,(((2*n+1:ℕ):ℂ)^(-z)-((2*n+2:ℕ):ℂ)^(-z))
 have hiJ:Di ℂ RHS U:=by
  intro z hz
  have hbD:0<z.re:=hz
  set r:ℝ:=z.re/2 with hdM
  have he0:0<r:=by positivity
  have heR:Di ℂ RHS (ba z r):=by
   have hiU:∀ n:ℕ,∀ w∈ba z r,
    ‖((2*n+1:ℕ):ℂ)^(-w)-((2*n+2:ℕ):ℂ)^(-w)‖≤
     (‖z‖+r)*((2*n+1:ℝ)^(-(r+1))):=by
    intro n w hw
    have hlt:‖w-z‖<r:=mb.mp hw
    have hhL:r<w.re:=by
     have hre: |w.re-z.re| ≤‖w-z‖:=by
      simpa [s4] using a1 (w-z)
     linarith [(al.mp hre).1]
    have hqu:‖w‖≤‖z‖+r:=by
     have:=norm_sub_norm_le w z
     linarith
    calc ‖((2*n+1:ℕ):ℂ)^(-w)-((2*n+2:ℕ):ℂ)^(-w)‖≤‖w‖*((2*n+1:ℝ)^(-(w.re+1))):=Qbz (lt_trans he0 hhL) n
     _≤(‖z‖+r)*((2*n+1:ℝ)^(-(r+1))):=by
          refine m2 hqu ?_ (by positivity) (by positivity)
          have haT:(1:ℝ)≤(2*n+1:ℝ):=by
           have:(0:ℝ)≤n:=ca n
           linarith
          exact rl haT (by linarith)
   have heV:Su (fun n:ℕ=>(‖z‖+r)*((2*n+1:ℝ)^(-(r+1)))):=
    (Qbl he0).mul_left _
   have hbF:TendstoUniformlyOn
    (fun N w=>∑ n∈ra N,
     (((2*n+1:ℕ):ℂ)^(-w)-((2*n+2:ℕ):ℂ)^(-w)))
    RHS aT (ba z r):=
    tendstoUniformlyOn_tsum_nat heV hiU
   have haV:∀ N:ℕ,Di ℂ
    (fun w=>∑ n∈ra N,
     (((2*n+1:ℕ):ℂ)^(-w)-((2*n+2:ℕ):ℂ)^(-w)))
    (ba z r):=by
    intro N
    refine DifferentiableOn.fun_sum fun n _=>DifferentiableOn.sub ?_ ?_
    ·exact (Differentiable.const_cpow (by fun_prop) (Oi (by norm_cast))).differentiableOn
    ·exact (Differentiable.const_cpow (by fun_prop) (Oi (by norm_cast))).differentiableOn
   exact hbF.tendstoLocallyUniformlyOn.differentiableOn
    (Fi haV) Metric.isOpen_ball
  exact (heR z (Metric.mem_ball_self he0)).differentiableAt
   (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self he0)) |>.differentiableWithinAt
 have hjb:Di ℂ LHS U:=by
  let q:ℂ→ℂ:=fun w=>if w=1 then l3 2 else (1-(2:ℂ)^(1-w))/(w-1)
  have hcomp:∀ w∈U,LHS w=q w*rm w:=by
   intro w _
   by_cases hw:w=1
   ·subst hw; simp [LHS,q]
   ·simp only [LHS,q,ie hw]
    rw [rq hw]
    ring
  refine (DifferentiableOn.mul ?_ da.differentiableOn).congr hcomp
  have hna:De ℂ q:=by
   rw [←differentiableOn_univ,←dc
    (Filter.univ_mem:Set.univ∈𝓝 (1:ℂ))]
   constructor
   ·have haI:Di ℂ (fun w:ℂ=>(1:ℂ)-(2:ℂ)^(1-w)) (Set.univ \ {1}):=
     ((dt (1:ℂ)).sub
      (Differentiable.const_cpow (by fun_prop) (Oi (by norm_num)))).differentiableOn
    have haN:Di ℂ (fun w:ℂ=>w-(1:ℂ)) (Set.univ \ {1}):=by fun_prop
    refine (haI.div haN (fun w hw=>sb.mpr hw.2)).congr fun w hw=>?_
    simp only [q,ie (Set.mem_singleton_iff.not.mp hw.2),Pi.div_apply]
   ·have hd:Ha (fun w:ℂ=>(1:ℂ)-(2:ℂ)^(1-w)) (l3 2) 1:=by
     have h1:Ha (fun w:ℂ=>(1:ℂ)-w) (-1) 1:=by
      simpa using (aa (1:ℂ)).const_sub (1:ℂ)
     have h2:=h1.const_cpow (c:=(2:ℂ)) (Oi (by norm_num))
     have h3:=h2.const_sub (1:ℂ)
     exact h3.congr_deriv (by rw [sub_self,Complex.cpow_zero]; ring)
    rw [ak] at hd
    rw [continuousAt_iff_punctured_nhds]
    have hdG:q 1=l3 2:=by simp [q]
    rw [hdG]
    refine hd.congr' ?_
    filter_upwards [sh] with w hw
    have hw1:w≠1:=m5.mp hw
    simp only [slope_def_field,q,ie hw1,sub_self,Complex.cpow_zero,sub_zero]
  exact hna.differentiableOn
 have hoe:∀ z:ℂ,1<z.re→LHS z=RHS z:=by
  intro z hz
  have hz1:z≠1:=by intro h; subst h; simp at hz
  simp only [LHS,ie hz1,RHS]
  rw [zeta_eq_tsum_one_div_nat_cpow hz]
  have heW:Su (fun n:ℕ=>(1:ℂ)/(n:ℂ)^z):=
   Complex.summable_one_div_nat_cpow.mpr hz
  have haR:∀ n:ℕ,(1:ℂ)/((n+1:ℕ):ℂ)^z=((n+1:ℕ):ℂ)^(-z):=by
   intro n
   rw [Complex.cpow_neg,oe]
  have hje:∑' n:ℕ,(1:ℂ)/(n:ℂ)^z=∑' n:ℕ,((n+1:ℕ):ℂ)^(-z):=by
   rw [heW.tsum_eq_zero_add]
   have h0:(1:ℂ)/((0:ℕ):ℂ)^z=0:=by
    rw [cz,Complex.zero_cpow (by intro h; subst h; norm_num at hz),div_zero]
   rw [h0,ze]
   exact tsum_congr haR
  have hbP:Su (fun n:ℕ=>((n+1:ℕ):ℂ)^(-z)):=by
   have:=heW.comp_injective Nat.succ_injective
   exact this.congr haR
  have hj4:Su (fun n:ℕ=>((2*n+1:ℕ):ℂ)^(-z)):=
   hbP.comp_injective (fun a b h=>by omega)
  have hif:Su (fun n:ℕ=>((2*n+2:ℕ):ℂ)^(-z)):=
   hbP.comp_injective (fun a b h=>by omega)
  have had:∑' n:ℕ,((n+1:ℕ):ℂ)^(-z)=
   (∑' n:ℕ,((2*n+1:ℕ):ℂ)^(-z))+(∑' n:ℕ,((2*n+2:ℕ):ℂ)^(-z)):=by
   have hEO:=tsum_even_add_odd (f:=fun n:ℕ=>((n+1:ℕ):ℂ)^(-z))
    (hbP.comp_injective (fun a b h=>by omega))
    (hbP.comp_injective (fun a b h=>by omega))
   rw [←hEO]
  have hf2:∑' n:ℕ,((2*n+2:ℕ):ℂ)^(-z)=
   (2:ℂ)^(-z)*∑' n:ℕ,((n+1:ℕ):ℂ)^(-z):=by
   rw [←tsum_mul_left]
   refine tsum_congr fun n=>?_
   have h2:((2*n+2:ℕ):ℂ)=((2:ℝ):ℂ)*(((n+1:ℕ):ℝ):ℂ):=by
    push_cast; ring
   rw [h2,Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
   simp
  have hh1:(2:ℂ)^(1-z)=2*(2:ℂ)^(-z):=by
   rw [sub_eq_add_neg,Complex.cpow_add _ _ (by norm_num),Complex.cpow_one]
  rw [hje,hj4.tsum_sub hif,hh1]
  set S0:=∑' n:ℕ,((n+1:ℕ):ℂ)^(-z)
  set S1:=∑' n:ℕ,((2*n+1:ℕ):ℂ)^(-z)
  set S2:=∑' n:ℕ,((2*n+2:ℕ):ℂ)^(-z)
  have h1:S0=S1+S2:=had
  have h2:S2=(2:ℂ)^(-z)*S0:=hf2
  calc (1-2*(2:ℂ)^(-z))*S0=S0-2*((2:ℂ)^(-z)*S0):=by ring
   _=(S1+S2)-2*S2:=by rw [←h2,h1]
   _=S1-S2:=by ring
 have hp6:An ℂ LHS U:=hjb.analyticOnNhd haa
 have hog:An ℂ RHS U:=hiJ.analyticOnNhd haa
 have h2U:(2:ℂ)∈U:=by
  show (0:ℝ)<(2:ℂ).re
  norm_num
 have hId:=hp6.eqOn_of_preconnected_of_eventuallyEq hog hcN h2U
  (Filter.eventuallyEq_of_mem
   ((iO ct cr).mem_nhds (by norm_num : (1 : ℝ)<(2 : ℂ).re))
   hoe)
 have hco:=hId hs
 simpa [LHS,RHS,ie hs1] using hco
private lemma Qac {t:ℝ} (ht:0<t):
 0<(rm (t:ℂ)).re:=by
 rcases lt_trichotomy t 1 with ht1 | rfl | ht1
 ·have hne:(t:ℂ)≠1:=by exact_mod_cast ht1.ne
  have hsU:=QcI (s:=(t:ℂ)) (by simpa using ht) hne
  have hre:=cn r7 hsU
  have h2t:(1-(2:ℂ)^(1-(t:ℂ)))=((1-(2:ℝ)^(1-t):ℝ):ℂ):=by
   push_cast
   rw [oc (by norm_num)]
   simp
  rw [h2t,Complex.re_ofReal_mul] at hre
  have hla:(∑' n:ℕ,(((2*n+1:ℕ):ℂ)^(-(t:ℂ))-
   ((2*n+2:ℕ):ℂ)^(-(t:ℂ)))).re=
   ∑' n:ℕ,(((2*n+1:ℕ):ℝ)^(-t)-((2*n+2:ℕ):ℝ)^(-t)):=by
   have hea:Su (fun n:ℕ=>
    (((2*n+1:ℕ):ℂ)^(-(t:ℂ))-((2*n+2:ℕ):ℂ)^(-(t:ℂ)))):=by
    refine ob (g:=fun n=>‖(t:ℂ)‖*((2*n+1:ℝ)^(-(t+1))))
     ((Qbl ht).mul_left _) (fun n=>by
      simpa using Qbz (s:=(t:ℂ)) (by simpa using ht) n)
   rw [Complex.re_tsum hea]
   refine tsum_congr fun n=>?_
   rw [s4,←ot,←ot,
    ←og,←oc (by positivity),
    ←oc (by positivity),oa,oa]
  rw [hla] at hre
  have hb3:∀ n:ℕ,
   0<((2*n+1:ℕ):ℝ)^(-t)-((2*n+2:ℕ):ℝ)^(-t):=by
   intro n
   have hlt:((2*n+2:ℕ):ℝ)^(-t)<((2*n+1:ℕ):ℝ)^(-t):=
    Real.rpow_lt_rpow_of_neg (by positivity) (by norm_cast; omega) (by linarith)
   linarith
  have hmb:Su (fun n:ℕ=>
   ((2*n+1:ℕ):ℝ)^(-t)-((2*n+2:ℕ):ℝ)^(-t)):=by
   have hea:Su (fun n:ℕ=>
    (((2*n+1:ℕ):ℂ)^(-(t:ℂ))-((2*n+2:ℕ):ℂ)^(-(t:ℂ)))):=
    ob (g:=fun n=>‖(t:ℂ)‖*((2*n+1:ℝ)^(-(t+1))))
     ((Qbl ht).mul_left _) (fun n=>by
      simpa using Qbz (s:=(t:ℂ)) (by simpa using ht) n)
   refine (Complex.reCLM.summable hea).congr fun n=>?_
   change (((2*n+1:ℕ):ℂ)^(-(t:ℂ))-((2*n+2:ℕ):ℂ)^(-(t:ℂ))).re=_
   rw [s4,←ot,←ot,
    ←og,←oc (by positivity),
    ←oc (by positivity),oa,oa]
  have hbP:0<∑' n:ℕ,
   (((2*n+1:ℕ):ℝ)^(-t)-((2*n+2:ℕ):ℝ)^(-t)):=
   lf (hb3 0) (hmb.le_tsum 0 (fun n _=>(hb3 n).le))
  have hsn:1-(2:ℝ)^(1-t)<0:=by
   have:(1:ℝ)<(2:ℝ)^(1-t):=Real.one_lt_rpow (by norm_num) (by linarith)
   linarith
  have hsd:(ri (t:ℂ)).re<0:=by
   nlinarith
  have hmul:rm (t:ℂ)=((t:ℂ)-1)*ri (t:ℂ):=by
   rw [rq hne,←m1,mul_inv_cancel₀ (sb.mpr hne),om]
  have hef:(rm (t:ℂ)).re=(t-1)*(ri (t:ℂ)).re:=by
   rw [hmul,Complex.mul_re,s4,oa,o1,
    Complex.sub_im,o2,Complex.one_im,Qat]
   ring
  rw [hef]
  nlinarith
 ·simp
 ·have hne:(t:ℂ)≠1:=by exact_mod_cast ht1.ne'
  have hmul:rm (t:ℂ)=((t:ℂ)-1)*ri (t:ℂ):=by
   rw [rq hne,←m1,mul_inv_cancel₀ (sb.mpr hne),om]
  have hef:(rm (t:ℂ)).re=(t-1)*(ri (t:ℂ)).re:=by
   rw [hmul,Complex.mul_re,s4,oa,o1,
    Complex.sub_im,o2,Complex.one_im,Qat]
   ring
  rw [hef]
  exact mul_pos (by linarith) (riemannZeta_re_pos_of_one_lt ht1)
private lemma Qb5:
 ∫ u in Io (0:ℝ),lg u*ep (-u)=-eu:=by
 have hfG:Ha Real.Gamma (-eu) 1:=
  Real.hasDerivAt_Gamma_one
 let F:ℝ→ℝ→ℝ:=fun a u=>u^(a-1)*ep (-u)
 let F':ℝ→ℝ→ℝ:=fun a u=>lg u*u^(a-1)*ep (-u)
 let bound:ℝ→ℝ:=fun u=> |lg u| *(u^(-1/2:ℝ)+u^(1/2:ℝ))*ep (-u)
 have ha5:Co lg (Io (0:ℝ)):=
  cu.mono fun u hu=>ng hu
 have hcr:In bound (Io (0:ℝ)):=by
  have h1:In (fun u:ℝ=>u^(-3/4:ℝ)*ep (-u)) (Io (0:ℝ)):=by
   have:=Gm (s:=1/4) (by norm_num)
   refine this.congr_fun (fun u _=>?_) me
   rw [mc]; norm_num
  have h2:In (fun u:ℝ=>u^(1:ℝ)*ep (-u)) (Io (0:ℝ)):=by
   have:=Gm (s:=2) (by norm_num)
   refine this.congr_fun (fun u _=>?_) me
   rw [mc]; norm_num
  refine ((h1.const_mul 8).add (h2.const_mul 4)).mono' ?_ ?_
  ·refine ((ha5.abs.mul
    ((c0.rpow_const fun _ hu=>Oi (ng hu)).add
     (c0.rpow_const fun _ hu=>Oi (ng hu)))).mul
    (cx.comp continuous_neg).continuousOn).aestronglyMeasurable me
  ·filter_upwards [ar me] with u hu
   have hu0:0<u:=hu
   rw [nf (by positivity)]
   dsimp only [bound,Pi.add_apply]
   by_cases hu1:u≤1
   ·have hag: |lg u| ≤4*u^(-1/4:ℝ):=by
     rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1)]
     have hinv:lg (u^(-1/4:ℝ))≤u^(-1/4:ℝ)-1:=
      lu (rf hu0 _)
     rw [l6 hu0] at hinv
     linarith
    have hce:u^(-1/2:ℝ)+u^(1/2:ℝ)≤2*u^(-1/2:ℝ):=by
     have:u^(1/2:ℝ)≤u^(-1/2:ℝ):=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
     linarith
    have hah: |lg u| *(u^(-1/2:ℝ)+u^(1/2:ℝ))≤
     8*u^(-3/4:ℝ):=by
     calc |lg u| *(u^(-1/2:ℝ)+u^(1/2:ℝ))≤(4*u^(-1/4:ℝ))*(2*u^(-1/2:ℝ)):=
           m2 hag hce (by positivity) (by positivity)
      _=8*(u^(-1/4:ℝ)*u^(-1/2:ℝ)):=by ring
      _=8*u^(-3/4:ℝ):=by
           rw [←ro hu0]; norm_num
    have haC:0≤ep (-u):=(eo _).le
    have hn5:0≤4*(u^(1:ℝ)*ep (-u)):=by positivity
    nlinarith
   ·push Not at hu1
    have hag: |lg u| ≤2*u^(1/2:ℝ):=by
     rw [af (ln hu1.le)]
     have hinv:lg (u^(1/2:ℝ))≤u^(1/2:ℝ)-1:=
      lu (rf hu0 _)
     rw [l6 hu0] at hinv
     linarith
    have hce:u^(-1/2:ℝ)+u^(1/2:ℝ)≤2*u^(1/2:ℝ):=by
     have:u^(-1/2:ℝ)≤u^(1/2:ℝ):=
      rl hu1.le (by norm_num)
     linarith
    have hah: |lg u| *(u^(-1/2:ℝ)+u^(1/2:ℝ))≤
     4*u^(1:ℝ):=by
     calc |lg u| *(u^(-1/2:ℝ)+u^(1/2:ℝ))≤(2*u^(1/2:ℝ))*(2*u^(1/2:ℝ)):=
           m2 hag hce (by positivity) (by positivity)
      _=4*(u^(1/2:ℝ)*u^(1/2:ℝ)):=by ring
      _=4*u^(1:ℝ):=by
           rw [←ro hu0]; norm_num
    have haC:0≤ep (-u):=(eo _).le
    have hob:0≤8*(u^(-3/4:ℝ)*ep (-u)):=by positivity
    nlinarith
 have hcS:Ha (fun a=>∫ u in Io (0:ℝ),F a u)
  (∫ u in Io (0:ℝ),F' 1 u) 1:=by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=ba (1:ℝ) (1/2))
   (Metric.ball_mem_nhds 1 (by norm_num)) ?_ ?_ ?_ ?_ hcr ?_).2
  ·refine Fi fun a=>?_
   exact ((c0.rpow_const fun _ hu=>Oi (ng hu)).mul
    (cx.comp continuous_neg).continuousOn).aestronglyMeasurable me
  ·have:=Gm (s:=1) (by norm_num)
   refine this.congr_fun (fun u _=>?_) me
   simp [F,mc]
  ·exact ((ha5.mul
    (c0.rpow_const fun _ hu=>Oi (ng hu))).mul
    (cx.comp continuous_neg).continuousOn).aestronglyMeasurable me
  ·filter_upwards [ar me] with u hu a ha
   have ha':1/2<a∧a<3/2:=by
    rw [m6,Real.dist_eq,abs_lt] at ha
    constructor<;>linarith
   have hu0:0<u:=hu
   dsimp only [F',bound]
   rw [nr,au,au,ab (rf hu0 _),
    ab (eo _)]
   have hg1:u^(a-1)≤u^(-1/2:ℝ)+u^(1/2:ℝ):=by
    by_cases hu1:u≤1
    ·have:u^(a-1)≤u^(-1/2:ℝ):=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
     linarith [rf hu0 (1/2:ℝ)]
    ·push Not at hu1
     have:u^(a-1)≤u^(1/2:ℝ):=
      rl hu1.le (by linarith)
     linarith [rf hu0 (-1/2:ℝ)]
   have hhV: |lg u| *u^(a-1)≤ |lg u| *(u^(-1/2:ℝ)+u^(1/2:ℝ)):=
    mf hg1 (ao _)
   exact ml hhV (eo _).le
  ·filter_upwards [ar me] with u hu a _
   have hu0:0<u:=hu
   have h1:Ha (fun x:ℝ=>u^(x-1)) (lg u*u^(a-1)) a:=by
    have:=((aa a).sub_const 1).const_rpow hu0
    simpa using this
   exact h1.mul_const (ep (-u))
 have hev:(fun a=>∫ u in Io (0:ℝ),F a u)=ᶠ[𝓝 (1:ℝ)] Real.Gamma:=by
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ)<1)] with a ha
  rw [Real.Gamma_eq_integral ha]
  refine se me fun u _=>?_
  simp [F,mc]
 have hcV:=hcS.congr_of_eventuallyEq hev.symm
 have hrD:=hcV.unique hfG
 simpa [F'] using hrD
private lemma QaT {s:ℝ} (hs:1<s):
 ∫ x in Io (1:ℝ),(lg (lg x)+eu)*x^(-s)=
  -lg (s-1)/(s-1):=by
 have hs1:0<s-1:=by linarith
 let φ:ℝ→ℝ:=fun u=>ep (u/(s-1))
 have hφ_inj:Set.InjOn φ (Io 0):=by
  intro u _ v _ huv
  have h1:=Real.exp_injective huv
  exact (div_left_inj' hs1.ne').mp h1
 have hφ_deriv:∀ u∈Io (0:ℝ),
  HasDerivWithinAt φ (ep (u/(s-1))/(s-1)) (Io 0) u:=by
  intro u _
  have h1:Ha (fun t:ℝ=>t/(s-1)) (1/(s-1)) u:=
   (aa u).div_const (s-1)
  have h2:=h1.exp
  exact (h2.congr_deriv (by rw [mul_one_div])).hasDerivWithinAt
 have hφ_img:φ '' Io 0=Io 1:=by
  ext x
  simp only [Set.mem_image,mo,φ]
  constructor
  ·rintro ⟨u,hu,rfl⟩
   exact Real.one_lt_exp_iff.mpr (d0 hu hs1)
  ·intro hx
   refine ⟨(s-1)*lg x,mul_pos hs1 (l0 hx),?_⟩
   rw [m7 _ hs1.ne',Real.exp_log (by linarith)]
 rw [←hφ_img,MeasureTheory.integral_image_eq_integral_abs_deriv_smul me
  hφ_deriv hφ_inj]
 have hak:∫ u in Io (0:ℝ),
  |ep (u/(s-1))/(s-1)| •
   ((lg (lg (φ u))+eu)*(φ u)^(-s))=
  (1/(s-1))*∫ u in Io (0:ℝ),
   (lg u*ep (-u)+
    (eu-lg (s-1))*ep (-u)):=by
  rw [←ig]
  refine se me fun u hu=>?_
  have hu0:0<u:=hu
  simp only [sm,φ]
  rw [ab (d0 (eo _) hs1),lx,
   ld hu0.ne' hs1.ne',←Real.exp_mul]
  have hdB:ep (u/(s-1))*ep (u/(s-1)*-s)=ep (-u):=by
   rw [←Real.exp_add]
   congr 1
   field_simp [hs1.ne']
   ring
  calc ep (u/(s-1))/(s-1)*
        ((lg u-lg (s-1)+eu)*
         ep (u/(s-1)*-s))
   =(1/(s-1))*((lg u-lg (s-1)+eu)*
        (ep (u/(s-1))*ep (u/(s-1)*-s))):=by ring
   _=(1/(s-1))*(lg u*ep (-u)+
        (eu-lg (s-1))*ep (-u)):=by
        rw [hdB]; ring
 rw [hak]
 have ha5:Co lg (Io (0:ℝ)):=
  cu.mono fun u hu=>ng hu
 have hbm:In (fun u:ℝ=>lg u*ep (-u)) (Io 0):=by
  have h1:In (fun u:ℝ=>u^(-1/2:ℝ)*ep (-u)) (Io (0:ℝ)):=by
   have:=Gm (s:=1/2) (by norm_num)
   refine this.congr_fun (fun u _=>?_) me
   rw [mc]; norm_num
  have h2:In (fun u:ℝ=>u^(1:ℝ)*ep (-u)) (Io (0:ℝ)):=by
   have:=Gm (s:=2) (by norm_num)
   refine this.congr_fun (fun u _=>?_) me
   rw [mc]; norm_num
  refine ((h1.const_mul 2).add h2).mono'
   ((ha5.mul (cx.comp continuous_neg).continuousOn).aestronglyMeasurable
    me) ?_
  filter_upwards [ar me] with u hu
  have hu0:0<u:=hu
  rw [nr,au,ab (eo _)]
  dsimp only [Pi.add_apply]
  have haC:0≤ep (-u):=(eo _).le
  by_cases hu1:u≤1
  ·have hag: |lg u| ≤2*u^(-1/2:ℝ):=by
    rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1)]
    have hinv:lg (u^(-1/2:ℝ))≤u^(-1/2:ℝ)-1:=
     lu (rf hu0 _)
    rw [l6 hu0] at hinv
    linarith
   have hn5:0≤u^(1:ℝ)*ep (-u):=by positivity
   nlinarith
  ·push Not at hu1
   have hag: |lg u| ≤u^(1:ℝ):=by
    rw [af (ln hu1.le),r8]
    linarith [lu hu0]
   have hob:0≤2*(u^(-1/2:ℝ)*ep (-u)):=by positivity
   nlinarith
 have ha9:In (fun u:ℝ=>ep (-u)) (Io 0):=
  integrableOn_exp_neg_Ioi 0
 rw [MeasureTheory.integral_add hbm (ha9.const_mul _),
  ig,Qb5]
 have hkL:∫ u in Io (0:ℝ),ep (-u)=1:=integral_exp_neg_Ioi_zero
 rw [hkL]
 ring
private noncomputable def Qi (a:ℝ) (f:ℝ→ℝ) (s:ℂ):ℂ:=
 ∫ x in Io a,(f x:ℂ)*(x:ℂ)^(-s)
private lemma QY {δ x:ℝ} (hδ:0<δ) (hx:1≤x):
 lg x*x^(-δ)≤1/δ:=by
 have hx0:0<x:=by linarith
 have h1:lg (x^δ)≤x^δ-1:=lu (rf hx0 δ)
 rw [l6 hx0] at h1
 have h2:lg x≤x^δ/δ:=by
  rw [lv hδ]
  linarith
 have h3:x^δ*x^(-δ)=1:=by
  rw [←ro hx0,add_neg_cancel,rz]
 calc lg x*x^(-δ)≤(x^δ/δ)*x^(-δ):=
       ml h2 (rp hx0.le _)
  _=(x^δ*x^(-δ))/δ:=by ring
  _=1/δ:=by rw [h3]
private lemma Qg {a:ℝ} (ha:0≤a) (r:ℝ):
 AE (fun x:ℝ=>x^r) (Me.restrict (Io a)):=
 (c0.rpow_const fun x hx=>
  Oi (show x≠0 by linarith [mo.mp hx])).aestronglyMeasurable me
private lemma QP {a:ℝ} (ha:0≤a) (s:ℂ):
 AE (fun x:ℝ=>(x:ℂ)^s) (Me.restrict (Io a)):=
 (cf.continuousOn.cpow_const fun x hx=>
  Oi (by simpa using (show (0:ℝ)<x by linarith [mo.mp hx]))).aestronglyMeasurable
  me
private lemma QA {a u:ℝ} (ha:1≤a) {f:ℝ→ℝ}
 (hf:In (fun x=>f x*x^(-u)) (Io a)) {s:ℂ} (hs:u≤ s.re):
 In (fun x:ℝ=>(f x:ℂ)*(x:ℂ)^(-s)) (Io a):=by
 have ha0:0≤a:=by linarith
 have hbK:AE f (Me.restrict (Io a)):=by
  have hmul:AE (fun x:ℝ=>(f x*x^(-u))*x^u)
   (Me.restrict (Io a)):=
   hf.aestronglyMeasurable.mul (Qg ha0 u)
  refine hmul.congr ?_
  filter_upwards [ar me] with x hx
  have hx0:0<x:=by linarith [mo.mp hx]
  rw [m1,←ro hx0,n2,rz,m0]
 refine hf.norm.mono' ?_ ?_
 ·exact (cf.comp_aestronglyMeasurable hbK).mul
   (QP ha0 (-s))
 ·filter_upwards [ar me] with x hx
  have hx1:1≤x:=lr ha (mo.mp hx).le
  have hx0:0<x:=by linarith
  rw [n0,na,nr,
   nc hx0,n1,
   nr,au,ab (rf hx0 _)]
  refine mf ?_ (ao _)
  exact rl hx1 (by linarith)
private lemma QaL {a u v:ℝ} (ha:1≤a) (huv:u<v) (k:ℕ)
 {f:ℝ→ℝ} (hf:In (fun x=>f x*x^(-u)) (Io a)):
 In (fun x=>f x*(lg x)^k*x^(-v)) (Io a):=by
 have ha0:0≤a:=by linarith
 have hδ:0<(v-u)/(k+1:ℝ):=d0 (by linarith) (by positivity)
 set δ:=(v-u)/(k+1:ℝ) with hδ_def
 have hbK:AE f (Me.restrict (Io a)):=by
  have hmul:AE (fun x:ℝ=>(f x*x^(-u))*x^u)
   (Me.restrict (Io a)):=
   hf.aestronglyMeasurable.mul (Qg ha0 u)
  refine hmul.congr ?_
  filter_upwards [ar me] with x hx
  have hx0:0<x:=by linarith [mo.mp hx]
  rw [m1,←ro hx0,n2,rz,m0]
 have hcL:AE (fun x:ℝ=>(lg x)^k)
  (Me.restrict (Io a)):=
  ((cu.mono fun x hx=>(by linarith [mo.mp hx]:x≠0)).pow
   k).aestronglyMeasurable me
 have hhp:AE (fun x:ℝ=>x^(-v)) (Me.restrict (Io a)):=
  Qg ha0 (-v)
 refine (hf.norm.const_mul ((1/δ)^k)).mono' ((hbK.mul hcL).mul hhp) ?_
 filter_upwards [ar me] with x hx
 have hx1:1≤x:=lr ha (mo.mp hx).le
 have hx0:0<x:=by linarith
 have hcg:0≤lg x:=ln hx1
 rw [nr,au,au,af (pe hcg k),
  ab (rf hx0 _),nr,au,
  ab (rf hx0 _)]
 have hat:(lg x)^k*x^(-(k:ℝ)*δ)≤(1/δ)^k:=by
  have hic:x^(-(k:ℝ)*δ)=(x^(-δ))^k:=by
   rw [←rt,←ru hx0.le]
   congr 1; ring
  rw [hic,←mul_pow]
  exact pow_le_pow_left₀ (mg hcg (rp hx0.le _))
   (QY hδ hx1) k
 have hgh:x^(-v)≤x^(-(k:ℝ)*δ)*x^(-u):=by
  rw [←ro hx0]
  refine rl hx1 ?_
  have hk1:(k:ℝ)*δ≤v-u:=by
   rw [hδ_def,mul_div_assoc',df (by positivity : (0 : ℝ)<(k : ℝ)+1)]
   nlinarith
  linarith
 calc |f x| *lg x^k*x^(-v)≤ |f x| *lg x^k*(x^(-(k:ℝ)*δ)*x^(-u)):=
       mf hgh (mg (ao _) (pe hcg k))
  _=(lg x^k*x^(-(k:ℝ)*δ))*(|f x| *x^(-u)):=by ring
  _≤(1/δ)^k*(|f x| *x^(-u)):=
       ml hat (mg (ao _) (rp hx0.le _))
private lemma Qaj {a u:ℝ} (ha:1≤a) {f:ℝ→ℝ}
 (hf:In (fun x=>f x*x^(-u)) (Io a)) {s:ℂ} (hs:u<s.re):
 Ha (Qi a f) (Qi a (fun x=>-(f x*lg x)) s) s:=by
 have ha0:0≤a:=by linarith
 set δ:=(s.re-u)/2 with hδ_def
 have hδ:0<δ:=by linarith
 have hcr:In (fun x=>(1/δ)*‖f x*x^(-u)‖) (Io a):=
  hf.norm.const_mul (1/δ)
 have hbK:AE f (Me.restrict (Io a)):=by
  have hmul:AE (fun x:ℝ=>(f x*x^(-u))*x^u)
   (Me.restrict (Io a)):=
   hf.aestronglyMeasurable.mul (Qg ha0 u)
  refine hmul.congr ?_
  filter_upwards [ar me] with x hx
  have hx0:0<x:=by linarith [mo.mp hx]
  rw [m1,←ro hx0,n2,rz,m0]
 let F:ℂ→ℝ→ℂ:=fun z x=>(f x:ℂ)*(x:ℂ)^(-z)
 let F':ℂ→ℝ→ℂ:=fun z x=>((-(f x*lg x):ℝ):ℂ)*(x:ℂ)^(-z)
 have hdU:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=ba s δ)
  (Metric.ball_mem_nhds s hδ) (F:=F) (F':=F')
  (bound:=fun x=>(1/δ)*‖f x*x^(-u)‖)
  (Fi fun z=>
   (cf.comp_aestronglyMeasurable hbK).mul
    (QP ha0 (-z)))
  (QA ha hf hs.le)
  (by
   have hiH:AE (fun x:ℝ=>-(f x*lg x))
    (Me.restrict (Io a)):=
    (hbK.mul ((cu.mono fun x hx=>
     (by linarith [mo.mp hx]:x≠0)).aestronglyMeasurable me)).neg
   exact (cf.comp_aestronglyMeasurable hiH).mul
    (QP ha0 (-s)))
  (by
   filter_upwards [ar me] with x hx z hz
   have hx1:1≤x:=lr ha (mo.mp hx).le
   have hx0:0<x:=by linarith
   have hbD:u+δ<z.re:=by
    have hlt:‖z-s‖<δ:=mb.mp hz
    have hre: |z.re-s.re| ≤‖z-s‖:=by
     simpa [s4] using a1 (z-s)
    linarith [(al.mp hre).1]
   dsimp only [F']
   rw [n0,na,nr,abs_neg,au,
    af (ln hx1),nc hx0,
    n1,nr,au,ab (rf hx0 _)]
   have hkB:x^(-z.re)≤x^(-δ)*x^(-u):=by
    rw [←ro hx0]
    exact rl hx1 (by linarith)
   calc |f x| *lg x*x^(-z.re)≤ |f x| *lg x*(x^(-δ)*x^(-u)):=
         mf hkB (mg (ao _) (ln hx1))
    _=(lg x*x^(-δ))*(|f x| *x^(-u)):=by ring
    _≤(1/δ)*(|f x| *x^(-u)):=
         ml (QY hδ hx1)
          (mg (ao _) (rp hx0.le _)))
  hcr
  (by
   filter_upwards [ar me] with x hx z _
   have hx0:0<x:=by linarith [mo.mp hx]
   have hkZ:(x:ℂ)≠0:=oR.mpr hx0.ne'
   have h1:Ha (fun w:ℂ=>(x:ℂ)^(-w))
    ((x:ℂ)^(-z)*l3 (x:ℂ)*(-1)) z:=
    (aa z).neg.const_cpow (Oi hkZ)
   have h2:=h1.const_mul (f x:ℂ)
   exact h2.congr_deriv (by
    dsimp only [F']
    rw [←oo hx0.le]
    push_cast
    ring))
 exact hdU.2
private lemma Qb9 {a u:ℝ} (ha:1≤a) {f:ℝ→ℝ}
 (hf:In (fun x=>f x*x^(-u)) (Io a)) (k:ℕ):
 ∀ {s:ℂ},u<s.re→
  iteratedDeriv k (Qi a f) s=
   Qi a (fun x=>(-1:ℝ)^k*f x*(lg x)^k) s:=by
 induction k with
 | zero=>
  intro s _
  simp [iteratedDeriv_zero,Qi]
 | succ k ih=>
  intro s hs
  rw [iteratedDeriv_succ]
  set u':=(u+s.re)/2 with huH
  have hsX:u<u':=by linarith
  have htf:u'<s.re:=by linarith
  have hev:iteratedDeriv k (Qi a f)=ᶠ[𝓝 s]
   Qi a (fun x=>(-1:ℝ)^k*f x*(lg x)^k):=by
   filter_upwards [(iO ct cr).mem_nhds hs] with w hw
   exact ih hw
  rw [hev.deriv_eq]
  have hmq:In (fun x=>((-1:ℝ)^k*f x*(lg x)^k)*x^(-u'))
   (Io a):=by
   have h1:=QaL ha hsX k hf
   exact (h1.const_mul ((-1:ℝ)^k)).congr (Fi fun x=>by ring)
  rw [(Qaj ha hmq htf).deriv]
  unfold Qi
  refine se me fun x _=>?_
  congr 1
  push_cast
  rw [pow_succ]
  ring
private lemma Qcr {a s₀:ℝ} (ha:1≤a) (hs₀:s₀<1) {g:ℝ→ℝ}
 (hbJ:AE g (Me.restrict (Io a)))
 (hc9:∀ x∈Io a,0≤g x)
 (hgE:∀ u:ℝ,1<u→In (fun x=>g x*x^(-u)) (Io a))
 (hext:∀ b:ℝ,s₀<b→b≤1→
  ∃ (U:Set ℂ) (F:ℂ→ℂ),IsOpen U∧Convex ℝ U∧
   (∀ t:ℝ,b≤t→t≤2→(t:ℂ)∈U)∧
   Di ℂ F U∧
   ∀ t:ℝ,1<t→t≤2→F (t:ℂ)=Qi a g (t:ℂ)):
 ∀ u:ℝ,s₀<u→In (fun x=>g x*x^(-u)) (Io a):=by
 have ha0:0≤a:=by linarith
 let E:Set ℝ:={u:ℝ | s₀<u∧In (fun x=>g x*x^(-u)) (Io a)}
 have hdO:E.Nonempty:=⟨2,by linarith,hgE 2 (by norm_num)⟩
 have hjp:BddBelow E:=⟨s₀,fun u hu=>hu.1.le⟩
 have hlT:∀ u∈E,∀ v:ℝ,u≤v→v∈E:=by
  intro u hu v huv
  refine ⟨lf hu.1 huv,?_⟩
  refine hu.2.mono' (hbJ.mul (Qg ha0 (-v))) ?_
  filter_upwards [ar me] with x hx
  have hx1:1≤x:=lr ha (mo.mp hx).le
  have hx0:0<x:=by linarith
  rw [nf (mg (hc9 x hx) (rp hx0.le _))]
  exact mf (rl hx1 (by linarith))
   (hc9 x hx)
 set c:=sInf E with huP
 have hl7:s₀≤c:=le_csInf hdO fun u hu=>hu.1.le
 have hvH:c≤1:=by
  by_contra hgt
  push Not at hgt
  have haf:(1+c)/2∈E:=⟨by linarith,hgE _ (by linarith)⟩
  have:=csInf_le hjp haf
  linarith
 have hgS:c=s₀:=by
  by_contra hne
  have hvM:s₀<c:=lt_of_le_of_ne hl7 (Ne.symm hne)
  obtain ⟨U,F,haa,hbU,hl9,hjc,ht6⟩:=hext ((s₀+c)/2) (by linarith) (by linarith)
  have hcU:(c:ℂ)∈U:=hl9 c (by linarith) (by linarith)
  obtain ⟨r2,huD,hjm⟩:=Metric.isOpen_iff.mp haa (c:ℂ) hcU
  set r:=min (r2/3) ((c-s₀)/2) with hdM
  have haF:0<r:=lt_min (by positivity) (by linarith)
  set c₁:=c+r/2 with hc₁_def
  have hc₁_gt:c<c₁:=by linarith
  have hc₁_in_E:c₁∈E:=by
   have ⟨u,huE,hhG⟩:=exists_lt_of_csInf_lt hdO hc₁_gt
   exact hlT u huE c₁ hhG.le
  let V:Set ℂ:=U∩{z:ℂ | c<z.re}
  have hbg:IsOpen V:=haa.inter (iO ct cr)
  have hfy:IsPreconnected V:=(hbU.inter (convex_halfSpace_re_gt c)).isPreconnected
  have hcf:Di ℂ (Qi a g) {z:ℂ | c<z.re}:=by
   intro z hz
   have ⟨u,huE,hhG⟩:=exists_lt_of_csInf_lt hdO (show c<z.re from hz)
   exact (Qaj ha huE.2 hhG).differentiableAt.differentiableWithinAt
  have hrm:An ℂ F V:=(hjc.mono Set.inter_subset_left).analyticOnNhd hbg
  have hr4:An ℂ (Qi a g) V:=
   (hcf.mono Set.inter_subset_right).analyticOnNhd hbg
  have hte:((3/2:ℝ):ℂ)∈V:=
   ⟨hl9 (3/2) (by linarith) (by norm_num),by show c<(3/2 : ℝ); linarith⟩
  have hcw:∃ᶠ z in 𝓝[≠] ((3/2:ℝ):ℂ),F z=Qi a g z:=by
   rw [Filter.frequently_iff]
   intro s hs
   rw [mem_nhdsWithin] at hs
   obtain ⟨W,hqy,hsE,hrr⟩:=hs
   obtain ⟨ε,hεpos,hεball⟩:=Metric.isOpen_iff.mp hqy ((3/2:ℝ):ℂ) hsE
   set t:=3/2+min (ε/2) (1/4) with hfs
   have hhS:(t:ℂ)≠((3/2:ℝ):ℂ):=by
    intro h
    have:t=3/2:=Complex.ofReal_injective h
    have:0< min (ε/2) (1/4):=lt_min (by positivity) (by norm_num)
    linarith
   have heG:(t:ℂ)∈ba ((3/2:ℝ):ℂ) ε:=by
    rw [mb,←os,na,nr]
    have hcy:0< min (ε/2) (1/4):=lt_min (by positivity) (by norm_num)
    have hvK:min (ε/2) (1/4)≤ε/2:=min_le_left _ _
    rw [ab (by linarith)]
    linarith
   refine ⟨(t:ℂ),hrr ⟨hεball heG,hhS⟩,?_⟩
   have hvA:min (ε/2) (1/4)≤1/4:=min_le_right _ _
   have hvv:0< min (ε/2) (1/4):=lt_min (by positivity) (by norm_num)
   exact ht6 t (by linarith) (by linarith)
  have hq2:Set.EqOn F (Qi a g) V:=
   hrm.eqOn_of_preconnected_of_frequently_eq hr4 hfy hte hcw
  have hc₁V:(c₁:ℂ)∈V:=by
   refine ⟨hjm ?_,by show c<c₁; linarith⟩
   rw [mb,←os,na,nr]
   have hr1:r≤r2/3:=min_le_left _ _
   rw [ab (by linarith)]
   linarith
  have hjU:F=ᶠ[𝓝 (c₁:ℂ)] Qi a g:=
   Filter.eventuallyEq_of_mem (hbg.mem_nhds hc₁V) hq2
  have hball_c₁:ba (c₁:ℂ) (3*r/2)⊆U:=by
   intro z hz
   apply hjm
   have h1:‖z-(c₁:ℂ)‖<3*r/2:=mb.mp hz
   have h2:‖(c₁:ℂ)-(c:ℂ)‖=r/2:=by
    rw [←os,na,nr,ab (by linarith)]
    ring
   have hr1:r≤r2/3:=min_le_left _ _
   rw [mb]
   calc ‖z-(c:ℂ)‖=‖(z-(c₁:ℂ))+((c₁:ℂ)-(c:ℂ))‖:=by ring_nf
    _≤‖z-(c₁:ℂ)‖+‖(c₁:ℂ)-(c:ℂ)‖:=nd _ _
    _<3*r/2+r/2:=by linarith
    _≤r2:=by linarith
  have hhX:((c₁-r:ℝ):ℂ)∈ba (c₁:ℂ) (3*r/2):=by
   rw [mb,←os,na,nr]
   rw [show c₁-r-c₁=-r by ring,abs_neg,ab haF]
   linarith
  have hmY:=Complex.hasSum_taylorSeries_on_ball (hjc.mono hball_c₁) hhX
  have ⟨u0,ho7,hib⟩:=exists_lt_of_csInf_lt hdO hc₁_gt
  have haR:∀ k:ℕ,
   (((k.factorial:ℂ)⁻¹•(((c₁-r:ℝ):ℂ)-(c₁:ℂ))^k•iteratedDeriv k F (c₁:ℂ))).re=
    (r^k/(k.factorial:ℝ))*∫ x in Io a,g x*(lg x)^k*x^(-c₁):=by
   intro k
   rw [hjU.iteratedDeriv_eq k,Qb9 ha ho7.2 k (by simpa using hib)]
   have hE:(((c₁-r:ℝ):ℂ)-(c₁:ℂ))=((-r:ℝ):ℂ):=by push_cast; ring
   rw [hE,←Complex.ofReal_pow,sm,sm]
   have hiV:Qi a (fun x=>(-1:ℝ)^k*g x*(lg x)^k) (c₁:ℂ)=
    (((∫ x in Io a,(-1:ℝ)^k*g x*(lg x)^k*x^(-c₁)):ℝ):ℂ):=by
    unfold Qi
    have hak:∫ x in Io a,
     (((-1:ℝ)^k*g x*(lg x)^k:ℝ):ℂ)*(x:ℂ)^(-(c₁:ℂ))=
     ∫ x in Io a,
      ((((-1:ℝ)^k*g x*(lg x)^k*x^(-c₁)):ℝ):ℂ):=by
     refine se me fun x hx=>?_
     have hx0:0<x:=by linarith [mo.mp hx]
     rw [←og,←oc hx0.le,←ou]
    rw [hak]
    exact integral_ofReal
   rw [hiV,←m1]
   have hbn:((k.factorial:ℂ)⁻¹*(((-r)^k:ℝ):ℂ)*
    (((∫ x in Io a,(-1:ℝ)^k*g x*(lg x)^k*x^(-c₁)):ℝ):ℂ)).re=
    (k.factorial:ℝ)⁻¹*(-r)^k*
     ∫ x in Io a,(-1:ℝ)^k*g x*(lg x)^k*x^(-c₁):=by
    rw [←ot,←Complex.ofReal_inv,←ou,
     ←ou,oa]
   rw [hbn]
   have hqR:∫ x in Io a,(-1:ℝ)^k*g x*(lg x)^k*x^(-c₁)=
    (-1:ℝ)^k*∫ x in Io a,g x*(lg x)^k*x^(-c₁):=by
    rw [←ig]
    refine se me fun x _=>by ring
   rw [hqR]
   have hrq:(-r)^k*(-1:ℝ)^k=r^k:=by
    rw [←mul_pow]
    simp
   calc (k.factorial:ℝ)⁻¹*(-r)^k*((-1:ℝ)^k*∫ x in Io a,g x*lg x^k*x^(-c₁))=(k.factorial:ℝ)⁻¹*((-r)^k*(-1:ℝ)^k)*∫ x in Io a,g x*lg x^k*x^(-c₁):=by ring
    _=(r^k/(k.factorial:ℝ))*∫ x in Io a,g x*lg x^k*x^(-c₁):=by
         rw [hrq]; ring
  have hgQ:Su (fun k:ℕ=>
   (r^k/(k.factorial:ℝ))*∫ x in Io a,g x*(lg x)^k*x^(-c₁)):=by
   have:=Complex.reCLM.summable hmY.summable
   exact this.congr haR
  have hjS:∫⁻ x in Io a,o0 (g x*x^(-(c₁-r)))<⊤:=by
   have hht:∀ k:ℕ,
    AEMeasurable (fun x:ℝ=>o0 ((r^k/(k.factorial:ℝ))*(g x*(lg x)^k*x^(-c₁))))
     (Me.restrict (Io a)):=by
    intro k
    refine ((((hbJ.mul (((cu.mono fun x hx=>
     (by linarith [mo.mp hx]:x≠0)).pow k).aestronglyMeasurable me)).mul
     (Qg ha0 (-c₁))).const_mul _)).aemeasurable.ennreal_ofReal
   have hpt:∀ x∈Io a,
    o0 (g x*x^(-(c₁-r)))=
     ∑' k:ℕ,o0 ((r^k/(k.factorial:ℝ))*(g x*(lg x)^k*x^(-c₁))):=by
    intro x hx
    have hx1:1≤x:=lr ha (mo.mp hx).le
    have hx0:0<x:=by linarith
    have hd8:x^(-(c₁-r))=ep (r*lg x)*x^(-c₁):=by
     rw [show -(c₁-r)=r+(-c₁) by ring,ro hx0,
      Real.rpow_def_of_pos hx0,mc (lg x) r]
    rw [hd8,show g x*(ep (r*lg x)*x^(-c₁))=
     ep (r*lg x)*(g x*x^(-c₁)) by ring]
    have hkf:HasSum (fun k:ℕ=>(r*lg x)^k/(k.factorial:ℝ))
     (ep (r*lg x)):=by
     rw [Real.exp_eq_exp_ℝ]
     exact NormedSpace.expSeries_div_hasSum_exp (r*lg x)
    have hsum_mul:=hkf.mul_right (g x*x^(-c₁))
    rw [←hsum_mul.tsum_eq,ENNReal.ofReal_tsum_of_nonneg]
    ·refine tsum_congr fun k=>?_
     congr 1
     rw [mul_pow]
     ring
    ·intro k
     exact mg (dn (pe (mg haF.le (ln hx1)) k)
      (ca _)) (mg (hc9 x hx) (rp hx0.le _))
    ·exact hsum_mul.summable
   have hlk:∫⁻ x in Io a,o0 (g x*x^(-(c₁-r)))=
    ∑' k:ℕ,∫⁻ x in Io a,
     o0 ((r^k/(k.factorial:ℝ))*(g x*(lg x)^k*x^(-c₁))):=by
    rw [←lintegral_tsum hht]
    exact setLIntegral_congr_fun me hpt
   rw [hlk]
   have hgR:∀ k:ℕ,
    ∫⁻ x in Io a,
     o0 ((r^k/(k.factorial:ℝ))*(g x*(lg x)^k*x^(-c₁)))=
     o0 ((r^k/(k.factorial:ℝ))*
      ∫ x in Io a,g x*(lg x)^k*x^(-c₁)):=by
    intro k
    have hrA:In (fun x=>(r^k/(k.factorial:ℝ))*(g x*(lg x)^k*x^(-c₁)))
     (Io a):=
     (QaL ha hib k ho7.2).const_mul _
    rw [←ofReal_integral_eq_lintegral_ofReal hrA
     (by filter_upwards [ar me] with x hx
         have hx1:1≤x:=lr ha (mo.mp hx).le
         exact mg (dn (pe haF.le k) (ca _))
          (mg (mg (hc9 x hx) (pe (ln hx1) k))
           (rp (by linarith) _))),
     ig]
   simp_rw [hgR]
   rw [←ENNReal.ofReal_tsum_of_nonneg (fun k=>
    mg (dn (pe haF.le k) (ca _))
     (setIntegral_nonneg me fun x hx=>
      mg (mg (hc9 x hx) (pe (ln (lr ha hx.le)) k))
       (rp (by linarith [mo.mp hx]) _))) hgQ]
   exact ENNReal.ofReal_lt_top
  have hjW:In (fun x=>g x*x^(-(c₁-r))) (Io a):=by
   refine ⟨hbJ.mul (Qg ha0 (-(c₁-r))),?_⟩
   rw [HasFiniteIntegral]
   refine lt_of_le_of_lt (le_of_eq ?_) hjS
   refine setLIntegral_congr_fun me fun x hx=>?_
   have hx0:0<x:=by linarith [mo.mp hx]
   rw [Real.enorm_eq_ofReal (mg (hc9 x hx) (rp hx0.le _))]
  have hlB:c₁-r∈E:=by
   have hr2:r≤(c-s₀)/2:=min_le_right _ _
   exact ⟨by linarith,hjW⟩
  have:=csInf_le hjp hlB
  linarith
 intro u hu
 rw [←hgS] at hu
 obtain ⟨v,hvE,hvu⟩:=exists_lt_of_csInf_lt hdO hu
 exact (hlT v hvE u hvu.le).2
private lemma Qv {s:ℝ} (hs:1<s):
 In (fun x:ℝ=>(lg (lg x)+eu)*x^(-s))
  (Io 1):=by
 have hs1:0<s-1:=by linarith
 let φ:ℝ→ℝ:=fun u=>ep (u/(s-1))
 have hφ_inj:Set.InjOn φ (Io 0):=by
  intro u _ v _ huv
  have h1:=Real.exp_injective huv
  exact (div_left_inj' hs1.ne').mp h1
 have hφ_deriv:∀ u∈Io (0:ℝ),
  HasDerivWithinAt φ (ep (u/(s-1))/(s-1)) (Io 0) u:=by
  intro u _
  have h1:Ha (fun t:ℝ=>t/(s-1)) (1/(s-1)) u:=
   (aa u).div_const (s-1)
  exact (h1.exp.congr_deriv (by rw [mul_one_div])).hasDerivWithinAt
 have hφ_img:φ '' Io 0=Io 1:=by
  ext x
  simp only [Set.mem_image,mo,φ]
  constructor
  ·rintro ⟨u,hu,rfl⟩
   exact Real.one_lt_exp_iff.mpr (d0 hu hs1)
  ·intro hx
   refine ⟨(s-1)*lg x,mul_pos hs1 (l0 hx),?_⟩
   rw [m7 _ hs1.ne',Real.exp_log (by linarith)]
 rw [←hφ_img,integrableOn_image_iff_integrableOn_abs_deriv_smul me hφ_deriv hφ_inj]
 have ha5:Co lg (Io (0:ℝ)):=
  cu.mono fun u hu=>ng hu
 have hbm:In (fun u:ℝ=>lg u*ep (-u)) (Io 0):=by
  have h1:In (fun u:ℝ=>u^(-1/2:ℝ)*ep (-u)) (Io (0:ℝ)):=by
   have:=Gm (s:=1/2) (by norm_num)
   refine this.congr_fun (fun u _=>?_) me
   rw [mc]; norm_num
  have h2:In (fun u:ℝ=>u^(1:ℝ)*ep (-u)) (Io (0:ℝ)):=by
   have:=Gm (s:=2) (by norm_num)
   refine this.congr_fun (fun u _=>?_) me
   rw [mc]; norm_num
  refine ((h1.const_mul 2).add h2).mono'
   ((ha5.mul (cx.comp continuous_neg).continuousOn).aestronglyMeasurable
    me) ?_
  filter_upwards [ar me] with u hu
  have hu0:0<u:=hu
  rw [nr,au,ab (eo _)]
  dsimp only [Pi.add_apply]
  have haC:0≤ep (-u):=(eo _).le
  by_cases hu1:u≤1
  ·have hag: |lg u| ≤2*u^(-1/2:ℝ):=by
    rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1)]
    have hinv:lg (u^(-1/2:ℝ))≤u^(-1/2:ℝ)-1:=
     lu (rf hu0 _)
    rw [l6 hu0] at hinv
    linarith
   have hn5:0≤u^(1:ℝ)*ep (-u):=by positivity
   nlinarith
  ·push Not at hu1
   have hag: |lg u| ≤u^(1:ℝ):=by
    rw [af (ln hu1.le),r8]
    linarith [lu hu0]
   have hob:0≤2*(u^(-1/2:ℝ)*ep (-u)):=by positivity
   nlinarith
 have ha9:In (fun u:ℝ=>ep (-u)) (Io 0):=
  integrableOn_exp_neg_Ioi 0
 have hsum:In (fun u:ℝ=>
  (1/(s-1))*(lg u*ep (-u)+
   (eu-lg (s-1))*ep (-u))) (Io 0):=
  (hbm.add (ha9.const_mul _)).const_mul _
 refine hsum.congr_fun (fun u hu=>?_) me
 have hu0:0<u:=hu
 simp only [sm,ab (d0 (eo _) hs1),φ]
 rw [lx,ld hu0.ne' hs1.ne',Real.rpow_def_of_pos (eo _),
  lx]
 have hdB:ep (u/(s-1))*ep (u/(s-1)*-s)=ep (-u):=by
  rw [←Real.exp_add]
  congr 1
  field_simp [hs1.ne']
  ring
 calc (1/(s-1))*(lg u*ep (-u)+
       (eu-lg (s-1))*ep (-u))
  =(1/(s-1))*(lg u-lg (s-1)+eu)*
       ep (-u):=by ring
  _=ep (u/(s-1))/(s-1)*
       ((lg u-lg (s-1)+eu)*
        ep (u/(s-1)*-s)):=by
       rw [←hdB]; ring
private lemma QcS (x:ℝ):0≤Qm x:=by
 unfold Qm
 refine Finset.sum_nonneg fun n hn=>?_
 have hn1:1≤n:=(mI.mp hn).1
 exact dn vo
  (mg (ca _) (ln (by exact_mod_cast hn1)))
private lemma Qdf:Monotone Qm:=by
 intro x y hxy
 unfold Qm
 refine sf (Ib (fo hxy)) ?_
 intro n hn _
 have hn1:1≤n:=(mI.mp hn).1
 exact dn vo
  (mg (ca _) (ln (by exact_mod_cast hn1)))
private lemma QcR {x:ℝ} (hx:1≤x):Qm x≤lg x:=by
 have hfl:1≤⌊x⌋₊:=Nat.le_floor (by exact_mod_cast hx : ((1 : ℕ) : ℝ)≤x)
 unfold Qm
 have h1:∑ n∈Ic 1 ⌊x⌋₊,Λ n/((n:ℝ)*lg n)≤
  ∑ n∈Ic 2 ⌊x⌋₊,(lg (n:ℝ)-lg ((n-1:ℕ):ℝ)):=by
  have had:∑ n∈Ic 1 ⌊x⌋₊,Λ n/((n:ℝ)*lg n)=
   ∑ n∈Ic 2 ⌊x⌋₊,Λ n/((n:ℝ)*lg n):=by
   symm
   refine s5 (Finset.Icc_subset_Icc_left (by omega : 1≤2)) ?_
   intro n hn hn2
   have hne:n=1:=by
    simp only [mI] at hn hn2
    omega
   subst hne
   simp
  rw [had]
  refine ss fun n hn=>?_
  have hn2:2≤n:=(mI.mp hn).1
  have hX:(0:ℝ)<n:=by positivity
  have hjn:0<lg (n:ℝ):=l0 (by exact_mod_cast (by omega : 1<n))
  have hΛ:Λ n/((n:ℝ)*lg n)≤1/(n:ℝ):=by
   rw [dv (mul_pos hX hjn) hX]
   have hle:Λ n≤lg n:=vonMangoldt_le_log
   nlinarith
  have hfw:(0:ℝ)<((n-1:ℕ):ℝ):=by
   have:1≤n-1:=by omega
   positivity
  have hcast:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by
   rw [cb (by omega : 1≤n),Nat.cast_one]
  have hi3:1/(n:ℝ)≤lg (n:ℝ)-lg ((n-1:ℕ):ℝ):=by
   have hE:=lu (d0 hfw hX)
   rw [ld hfw.ne' hX.ne'] at hE
   have hoN:((n-1:ℕ):ℝ)/(n:ℝ)-1=-(1/(n:ℝ)):=by
    rw [hcast]
    field_simp [hX.ne']
    ring
   linarith
  exact lr hΛ hi3
 have hau:∑ n∈Ic 2 ⌊x⌋₊,(lg (n:ℝ)-lg ((n-1:ℕ):ℝ))=
  lg (⌊x⌋₊:ℝ):=by
  have hsx:∀ m:ℕ,1≤ m→
   ∑ n∈Ic 2 m,(lg (n:ℝ)-lg ((n-1:ℕ):ℝ))=lg (m:ℝ):=by
   intro m hm
   induction m with
   | zero=>omega
   | succ k ih=>
    by_cases hk:k=0
    ·subst hk; simp
    ·have hk1:1≤k:=by omega
     have hcX:Ic 2 (k+1)=insert (k+1) (Ic 2 k):=by
      ext n
      simp only [mI,mi]
      omega
     rw [hcX,s7 (by simp),ih hk1]
     simp only [Nat.add_sub_cancel]
     ring
  exact hsx ⌊x⌋₊ hfl
 have hnm:(0:ℝ)<(⌊x⌋₊:ℝ):=by positivity
 calc ∑ n∈Ic 1 ⌊x⌋₊,Λ n/((n:ℝ)*lg n)≤lg (⌊x⌋₊:ℝ):=by linarith
  _≤lg x:=ll hnm (fl (by linarith))
private lemma Qam (x:ℝ):0≤Qb x:=by
 unfold Qb
 exact Finset.sum_nonneg fun _ _=>vo
private lemma Qw:Monotone Qb:=by
 intro x y hxy
 unfold Qb
 exact sf (Ib (fo hxy))
  fun _ _ _=>vo
private lemma Qbe {x:ℝ} (hx:1≤x):Qb x≤x*lg x:=by
 unfold Qb
 have haB:∀ n∈Ic 1 ⌊x⌋₊,Λ n≤lg x:=by
  intro n hn
  have hn1:1≤n:=(mI.mp hn).1
  have hnx:(n:ℝ)≤x:=lr (by exact_mod_cast (mI.mp hn).2)
   (fl (by linarith))
  exact lr vonMangoldt_le_log (ll (by positivity) hnx)
 calc ∑ n∈Ic 1 ⌊x⌋₊,Λ n≤∑ _n∈Ic 1 ⌊x⌋₊,lg x:=ss haB
  _=(⌊x⌋₊:ℝ)*lg x:=by simp
  _≤x*lg x:=
       ml (fl (by linarith)) (ln hx)
private lemma QD {u:ℝ} (hu:1<u):
 In (fun x:ℝ=>Qm x*x^(-u)) (Io 1):=by
 set δ:=(u-1)/2 with hδ_def
 have hδ:0<δ:=by linarith
 have has:In (fun x:ℝ=>(1/δ)*x^(-(1+δ))) (Io (1:ℝ)):=
  (ir (by linarith : -(1+δ)< -1) (by norm_num : (0 : ℝ)<1)).const_mul _
 refine has.mono' ((Qdf.measurable.aestronglyMeasurable).mul
  (Qg (by norm_num) (-u))) ?_
 filter_upwards [ar me] with x hx
 have hx1:1≤x:=(mo.mp hx).le
 have hx0:0<x:=by linarith
 rw [nf (mg (QcS x) (rp hx0.le _))]
 have hag:lg x≤(1/δ)*x^δ:=by
  have:=QY hδ hx1
  have hmul:=ml this (rp hx0.le δ)
  rw [m1,←ro hx0,n2,rz,m0] at hmul
  exact hmul
 calc Qm x*x^(-u)≤lg x*x^(-u):=
       ml (QcR hx1) (rp hx0.le _)
  _≤((1/δ)*x^δ)*x^(-u):=
       ml hag (rp hx0.le _)
  _=(1/δ)*(x^δ*x^(-u)):=by ring
  _=(1/δ)*x^(δ+-u):=by rw [ro hx0]
  _=(1/δ)*x^(-(1+δ)):=by congr 2; linarith
private lemma Qad {u:ℝ} (hu:1<u):
 In (fun x:ℝ=>((Qb x-x)/(x*lg x))*x^(-u)) (Io 2):=by
 have haA:0<lg 2:=l0 (by norm_num)
 let C:ℝ:=1+1/lg 2
 have has:In (fun x:ℝ=>C*x^(-u)) (Io (2:ℝ)):=
  (ir (by linarith : -u< -1) (by norm_num : (0 : ℝ)<2)).const_mul C
 have har:AE (fun x:ℝ=>((Qb x-x)/(x*lg x))*x^(-u))
  (Me.restrict (Io 2)):=by
  have haI:AE (fun x:ℝ=>Qb x-x) (Me.restrict (Io 2)):=
   Qw.measurable.aestronglyMeasurable.sub c1.aestronglyMeasurable
  have hlh:AE (fun x:ℝ=>(x*lg x)⁻¹)
   (Me.restrict (Io 2)):=
   ((c0.mul (cu.mono fun x hx=>
    (by linarith [mo.mp hx]:x≠0))).inv₀ fun x hx=>
    mn (show id x≠0 by dsimp only [id_eq]; linarith [mo.mp hx])
     (l0 (by linarith [mo.mp hx])).ne').aestronglyMeasurable me
  exact (haI.mul hlh).mul (Qg (by norm_num) (-u))
 refine has.mono' har ?_
 filter_upwards [ar me] with x hx
 have hx2:2<x:=hx
 have hx0:0<x:=by linarith
 have hai:lg 2≤lg x:=ll (by norm_num) hx2.le
 have haJ:0<lg x:=lf haA hai
 rw [nr,au,ab (rf hx0 _)]
 refine ml ?_ (rp hx0.le _)
 rw [abs_div,ab (mul_pos hx0 haJ)]
 have hek: |Qb x-x| ≤x*lg x+x:=by
  calc |Qb x-x| ≤ |Qb x| + |x| :=abs_sub _ _
   _=Qb x+x:=by rw [af (Qam x),ab hx0]
   _≤x*lg x+x:=by linarith [Qbe (by linarith : 1≤x)]
 have huw:1/lg x≤1/lg 2:=
  od haA hai
 calc |Qb x-x| /(x*lg x)≤(x*lg x+x)/(x*lg x):=
       dd hek (mul_pos hx0 haJ).le
  _=1+1/lg x:=by field_simp [hx0.ne',haJ.ne']
  _≤C:=by dsimp only [C]; linarith
private lemma QbX:
 AE Qbi (Me.restrict (Io 13)):=by
 have h1:AE (fun x:ℝ=>8/s0 x) (Me.restrict (Io 13)):=
  (cO.div Real.continuous_sqrt.continuousOn
   fun x hx=>(Real.sqrt_pos.mpr (by linarith [mo.mp hx])).ne').aestronglyMeasurable
   me
 have h2:AE Qm (Me.restrict (Io 13)):=
  Qdf.measurable.aestronglyMeasurable
 have h3:AE (fun x:ℝ=>lg (lg x))
  (Me.restrict (Io 13)):=by
  have hc:Co (fun x:ℝ=>lg (lg x)) (Io 13):=
   cu.comp (cu.mono fun x hx=>
    (by linarith [mo.mp hx]:x≠0)) fun x hx=>
    (l0 (by linarith [mo.mp hx])).ne'
  exact hc.aestronglyMeasurable me
 have h4:AE (fun x:ℝ=>(Qb x-x)/(x*lg x))
  (Me.restrict (Io 13)):=by
  have hinv:AE (fun x:ℝ=>(x*lg x)⁻¹)
   (Me.restrict (Io 13)):=
   ((c0.mul (cu.mono fun x hx=>
    (by linarith [mo.mp hx]:x≠0))).inv₀ fun x hx=>
    mn (show id x≠0 by dsimp only [id_eq]; linarith [mo.mp hx])
     (l0 (by linarith [mo.mp hx])).ne').aestronglyMeasurable me
  exact (Qw.measurable.aestronglyMeasurable.sub c1.aestronglyMeasurable).mul hinv
 exact h1.sub (((h2.sub h3).sub aestronglyMeasurable_const).sub h4)
private lemma Qce {u:ℝ} (hu:1<u):
 In (fun x:ℝ=>Qbi x*x^(-u)) (Io 13):=by
 have h1:In (fun x:ℝ=>(8/s0 x)*x^(-u)) (Io 13):=by
  have hr:In (fun x:ℝ=>8*x^(-(u+1/2))) (Io 13):=
   (ir (by linarith : -(u+1/2)< -1)
    (by norm_num : (0 : ℝ)<13)).const_mul 8
  refine hr.congr_fun (fun x hx=>?_) me
  have hx0:0<x:=by linarith [mo.mp hx]
  dsimp only
  have hsq:(8:ℝ)/s0 x=8*x^(-(1/2:ℝ)):=by
   rw [sw,rn hx0.le,dq]
  rw [hsq,m1,←ro hx0]
  congr 2; ring
 have h2:In (fun x:ℝ=>Qm x*x^(-u)) (Io 13):=
  (QD hu).mono_set (Ii (by norm_num))
 have h3:In (fun x:ℝ=>(lg (lg x)+eu)*x^(-u))
  (Io 13):=
  (Qv hu).mono_set (Ii (by norm_num))
 have h4:In (fun x:ℝ=>((Qb x-x)/(x*lg x))*x^(-u)) (Io 13):=
  (Qad hu).mono_set (Ii (by norm_num))
 refine ((h1.sub (h2.sub h3)).add h4).congr_fun (fun x _=>?_) me
 dsimp only [Pi.add_apply,Pi.sub_apply]
 unfold Qbi
 ring
private lemma QbB:
 In (fun x:ℝ=>Qm x-lg (lg x)-eu)
  (ic 1 13):=by
 have haT:In
  (fun x:ℝ=>(Qm x-lg (lg x)-eu)*x^(-(2:ℝ)))
  (ic 1 13):=by
  have htT:=(QD (by norm_num : (1 : ℝ)<2)).sub
   (Qv (by norm_num : (1 : ℝ)<2))
  refine (htT.mono_set Iu).congr_fun (fun x _=>?_) ma
  dsimp only [Pi.sub_apply]
  ring
 have har:AE
  (fun x:ℝ=>Qm x-lg (lg x)-eu)
  (Me.restrict (ic 1 13)):=by
  have hmul:=haT.aestronglyMeasurable.mul
   ((Qg (by norm_num : (0 : ℝ)≤1) 2).mono_measure
    (Measure.restrict_mono Iu le_rfl))
  refine hmul.congr ?_
  filter_upwards [ar ma] with x hx
  have hx0:0<x:=by linarith [hx.1]
  dsimp only [Pi.mul_apply]
  rw [m1,←ro hx0,n2,rz,m0]
 refine (haT.norm.const_mul (13^2:ℝ)).mono' har ?_
 filter_upwards [ar ma] with x hx
 have hx0:0<x:=by linarith [hx.1]
 have htB:x≤13:=hx.2
 rw [nr,nr,au,ab (rf hx0 _)]
 have hpow:x^(-(2:ℝ))=(x^2)⁻¹:=by
  rw [rn hx0.le,Real.rpow_two]
 rw [hpow]
 have h1:(1:ℝ)≤13^2*(x^2)⁻¹:=by
  rw [←dq,one_le_div (by positivity)]
  nlinarith
 calc |Qm x-lg (lg x)-eu|=1* |Qm x-lg (lg x)-eu| :=by ring
  _≤(13^2*(x^2)⁻¹)* |Qm x-lg (lg x)-eu| :=
       ml h1 (ao _)
  _=13^2*(|Qm x-lg (lg x)-eu| *(x^2)⁻¹):=by ring
private lemma QbY:
 In (fun x:ℝ=>(Qb x-x)/(x*lg x)) (ic 2 13):=by
 have haT:In (fun x:ℝ=>((Qb x-x)/(x*lg x))*x^(-(2:ℝ)))
  (ic 2 13):=
  (Qad (by norm_num : (1 : ℝ)<2)).mono_set Iu
 have har:AE (fun x:ℝ=>(Qb x-x)/(x*lg x))
  (Me.restrict (ic 2 13)):=by
  have hmul:=haT.aestronglyMeasurable.mul
   ((Qg (by norm_num : (0 : ℝ)≤2) 2).mono_measure
    (Measure.restrict_mono Iu le_rfl))
  refine hmul.congr ?_
  filter_upwards [ar ma] with x hx
  have hx0:0<x:=by linarith [hx.1]
  dsimp only [Pi.mul_apply]
  rw [m1,←ro hx0,n2,rz,m0]
 refine (haT.norm.const_mul (13^2:ℝ)).mono' har ?_
 filter_upwards [ar ma] with x hx
 have hx0:0<x:=by linarith [hx.1]
 have htB:x≤13:=hx.2
 rw [nr,nr,au,ab (rf hx0 _)]
 have hpow:x^(-(2:ℝ))=(x^2)⁻¹:=by
  rw [rn hx0.le,Real.rpow_two]
 rw [hpow]
 have h1:(1:ℝ)≤13^2*(x^2)⁻¹:=by
  rw [←dq,one_le_div (by positivity)]
  nlinarith
 calc |(Qb x-x)/(x*lg x)|=1* |(Qb x-x)/(x*lg x)| :=by ring
  _≤(13^2*(x^2)⁻¹)* |(Qb x-x)/(x*lg x)| :=
       ml h1 (ao _)
  _=13^2*(|(Qb x-x)/(x*lg x)| *(x^2)⁻¹):=by ring
private lemma Qa0 {a b:ℝ} (ha:1≤a) (hab:a≤b) {f:ℝ→ℝ}
 (hf:In f (ic a b)):
 De ℂ (fun s:ℂ=>∫ x in ic a b,(f x:ℂ)*(x:ℂ)^(-s)):=by
 intro s
 have hb1:1≤b:=lr ha hab
 have hb0:0<b:=by linarith
 set C:ℝ:=lg b*b^(max 0 (1-s.re))
 let F:ℂ→ℝ→ℂ:=fun z x=>(f x:ℂ)*(x:ℂ)^(-z)
 let F':ℂ→ℝ→ℂ:=fun z x=>((-(f x*lg x):ℝ):ℂ)*(x:ℂ)^(-z)
 have hcq:∀ z:ℂ,AE (fun x:ℝ=>(x:ℂ)^(-z))
  (Me.restrict (ic a b)):=fun z=>
  (QP (by linarith : 0≤a) (-z)).mono_measure
   (Measure.restrict_mono Iu le_rfl)
 have hcL:AE (fun x:ℝ=>lg x) (Me.restrict (ic a b)):=
  (cu.mono fun x hx=>(by linarith [hx.1] : x≠0)).aestronglyMeasurable
   ma
 have hdU:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=ba s 1)
  (Metric.ball_mem_nhds s zero_lt_one) (F:=F) (F':=F')
  (bound:=fun x=>C*‖f x‖)
  (Fi fun z=>
   (cf.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul (hcq z))
  (by
   refine (hf.norm.const_mul (b^(max 0 (-s.re)))).mono'
    ((cf.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
     (hcq s)) ?_
   filter_upwards [ar ma] with x hx
   have hx1:1≤x:=lr ha hx.1.le
   have hx0:0<x:=by linarith
   dsimp only [F]
   rw [n0,na,nc hx0,n1,
    mc]
   refine ml ?_ (nn (f x))
   calc x^(-s.re)≤x^(max 0 (-s.re)):=
         rl hx1 (le_max_right _ _)
    _≤b^(max 0 (-s.re)):=
         rr hx0.le hx.2 (le_max_left _ _))
  ((cf.comp_aestronglyMeasurable (hf.aestronglyMeasurable.mul hcL).neg).mul
   (hcq s))
  (by
   filter_upwards [ar ma] with x hx z hz
   have hx1:1≤x:=lr ha hx.1.le
   have hx0:0<x:=by linarith
   have hbD:-z.re≤1-s.re:=by
    have hlt:‖z-s‖<1:=mb.mp hz
    have hre: |z.re-s.re| ≤‖z-s‖:=by
     simpa [s4] using a1 (z-s)
    linarith [(al.mp hre).1]
   dsimp only [F']
   rw [n0,na,nr,abs_neg,au,
    af (ln hx1),nc hx0,
    n1,nr]
   have hav:lg x≤lg b:=ll hx0 hx.2
   have hat:x^(-z.re)≤b^(max 0 (1-s.re)):=by
    calc x^(-z.re)≤x^(max 0 (1-s.re)):=
          rl hx1 (lr hbD (le_max_right _ _))
     _≤b^(max 0 (1-s.re)):=
          rr hx0.le hx.2 (le_max_left _ _)
   calc |f x| *lg x*x^(-z.re)=(lg x*x^(-z.re))* |f x| :=by ring
    _≤C* |f x| :=ml
         (m2 hav hat (rp hx0.le _) (ln hb1))
         (ao _))
  (hf.norm.const_mul C)
  (by
   filter_upwards [ar ma] with x hx z _
   have hx0:0<x:=by linarith [hx.1]
   have hkZ:(x:ℂ)≠0:=oR.mpr hx0.ne'
   have h1:Ha (fun w:ℂ=>(x:ℂ)^(-w))
    ((x:ℂ)^(-z)*l3 (x:ℂ)*(-1)) z:=
    (aa z).neg.const_cpow (Oi hkZ)
   have h2:=h1.const_mul (f x:ℂ)
   exact h2.congr_deriv (by
    dsimp only [F']
    rw [←oo hx0.le]
    push_cast
    ring))
 exact hdU.2.differentiableAt
private noncomputable def Qbg (s:ℂ):ℂ:=
 8*(13:ℂ)^((1/2:ℂ)-s)/(s-1/2)+
  (∫ x in ic (1:ℝ) 13,
   ((Qm x-lg (lg x)-eu:ℝ):ℂ)*(x:ℂ)^(-s))-
  (∫ x in ic (2:ℝ) 13,
   (((Qb x-x)/(x*lg x):ℝ):ℂ)*(x:ℂ)^(-s))
private lemma Qan:
 Di ℂ Qbg {z:ℂ | 1/2<z.re}:=by
 have h1:Di ℂ (fun s:ℂ=>8*(13:ℂ)^((1/2:ℂ)-s)/(s-1/2))
  {z:ℂ | 1/2<z.re}:=by
  have haI:De ℂ (fun s:ℂ=>(8:ℂ)*(13:ℂ)^((1/2:ℂ)-s)):=
   (dt (8:ℂ)).mul
    (((dt (1/2:ℂ)).sub db).const_cpow (Oi (by norm_num)))
  refine haI.differentiableOn.div ((db.sub (dt _)).differentiableOn) ?_
  intro z hz hE
  have hre:(z-1/2).re=0:=by rw [hE]; simp
  simp only [s4,Complex.div_ofNat_re,o1] at hre
  have:1/2<z.re:=hz
  linarith
 have h2:=(Qa0 (by norm_num) (by norm_num)
  QbB).differentiableOn (s:={z:ℂ | 1/2<z.re})
 have h3:=(Qa0 (by norm_num) (by norm_num)
  QbY).differentiableOn (s:={z:ℂ | 1/2<z.re})
 exact (h1.add h2).sub h3
private noncomputable def L₁ (s:ℂ):ℂ:=
 (s-1)*Qi 1 (fun x=>Qm x-lg (lg x)-eu) s
private lemma QaE:Di ℂ L₁ {z:ℂ | 1<z.re}:=by
 intro s hs
 set u:=(1+s.re)/2 with he7
 have hu1:1<u:=by linarith [show 1<s.re from hs]
 have hus:u<s.re:=by linarith [show 1<s.re from hs]
 have hint:In
  (fun x:ℝ=>(Qm x-lg (lg x)-eu)*x^(-u))
  (Io 1):=by
  refine ((QD hu1).sub (Qv hu1)).congr_fun
   (fun x _=>?_) me
  dsimp only [Pi.sub_apply]
  ring
 exact (((aa s).sub_const (1:ℂ)).mul
  (Qaj (by norm_num) hint hus)).differentiableAt.differentiableWithinAt
private lemma QbQ {t:ℝ} (ht:1<t):
 Qi 1 Qm (t:ℂ)=((lg (ri (t:ℂ)).re/(t-1):ℝ):ℂ):=by
 set r:=(t-1)/2 with hdM
 have haF:0<r:=by linarith
 let aS:ℕ→ℝ:=fun n=>Λ n/((n:ℝ)*lg n)
 have hnX:∀ n,0≤aS n:=by
  intro n
  dsimp only [aS]
  by_cases hn:n=0
  ·subst hn; simp
  ·exact dn vo
    (mg (ca _) (ln (by exact_mod_cast (by omega : 1≤n))))
 have hO:(fun n:ℕ=>∑ k∈Ic 1 n,aS k)=O[aT] fun n:ℕ=>(n:ℝ)^r:=by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1/r,Filter.eventually_atTop.mpr ⟨1,fun n hn=>?_⟩⟩
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
  have haW:∑ k∈Ic 1 n,aS k=Qm (n:ℝ):=by
   unfold Qm
   simp [aS,fa]
  rw [haW,nf (QcS _),
   nf (rp (by linarith) _)]
  have hag:=QY haF hn1
  have hmul:=ml hag (rp (by linarith : (0 : ℝ)≤n) r)
  rw [m1,←ro (by linarith : (0 : ℝ)<n),n2,
   rz,m0] at hmul
  exact lr (QcR hn1) hmul
 have hLS:=LSeries_eq_mul_integral_of_nonneg aS haF.le (s:=((t-1:ℝ):ℂ))
  (by simpa [hdM] using (by linarith : r<t-1)) hO hnX
 have hm6:LSeries (fun n=>(aS n:ℂ)) ((t-1:ℝ):ℂ)=
  ((lg (ri (t:ℂ)).re:ℝ):ℂ):=by
  rw [log_riemannZeta_eq ht]
  unfold LSeries
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n=>?_
  by_cases hn:n=0
  ·subst hn; simp [LS]
  ·simp only [LS,ie hn,aS]
   have hX:(0:ℝ)<n:=by positivity
   have hqj:(n:ℝ)*(n:ℝ)^(t-1)=(n:ℝ)^t:=by
    rw [show (n:ℝ)^t=(n:ℝ)^(1+(t-1)) by congr 1; ring,
     ro hX,r8]
   have hbG:((n:ℂ)^((t-1:ℝ):ℂ))=(((n:ℝ)^(t-1):ℝ):ℂ):=by
    rw [←ot,←oc hX.le]
   rw [hbG,←Complex.ofReal_div]
   congr 1
   rw [div_div]
   congr 1
   calc ((n:ℝ)*lg n)*(n:ℝ)^(t-1)=((n:ℝ)*(n:ℝ)^(t-1))*lg n:=by ring
    _=(n:ℝ)^t*lg n:=by rw [hqj]
 have hml:∫ x in Io (1:ℝ),(∑ k∈Ic 1 ⌊x⌋₊,(aS k:ℂ))*(x:ℂ)^(-(((t-1:ℝ):ℂ)+1))=
  Qi 1 Qm (t:ℂ):=by
  unfold Qi Qm
  refine se me fun x _=>?_
  have haC:-(((t-1:ℝ):ℂ)+1)=-(t:ℂ):=by push_cast; ring
  rw [haC,Complex.ofReal_sum]
 rw [hm6,hml] at hLS
 have ht1:((t-1:ℝ):ℂ)≠0:=oR.mpr (by linarith)
 rw [Complex.ofReal_div]
 exact (eq_div_iff ht1).mpr (by rw [mc]; exact hLS.symm)
private lemma Qdg {t:ℝ} (ht:1<t):
 L₁ (t:ℂ)=l3 (rm (t:ℂ)):=by
 unfold L₁
 have hS:=QbQ ht
 have hL:Qi 1 (fun x=>lg (lg x)+eu) (t:ℂ)=
  ((-lg (t-1)/(t-1):ℝ):ℂ):=by
  unfold Qi
  have hak:∫ x in Io (1:ℝ),
   ((lg (lg x)+eu:ℝ):ℂ)*(x:ℂ)^(-(t:ℂ))=
   ∫ x in Io (1:ℝ),
    (((lg (lg x)+eu)*x^(-t):ℝ):ℂ):=by
   refine se me fun x hx=>?_
   have hx0:0<x:=by linarith [mo.mp hx]
   rw [←og,←oc hx0.le,←ou]
  rw [hak]
  have hhZ:(∫ x in Io (1:ℝ),
   (((lg (lg x)+eu)*x^(-t):ℝ):ℂ))=
   ((∫ x in Io (1:ℝ),
    (lg (lg x)+eu)*x^(-t):ℝ):ℂ):=
   integral_ofReal
  rw [hhZ,QaT ht]
 have had:Qi 1 (fun x=>Qm x-lg (lg x)-eu) (t:ℂ)=
  Qi 1 Qm (t:ℂ)-
   Qi 1 (fun x=>lg (lg x)+eu) (t:ℂ):=by
  unfold Qi
  rw [←ib
   (QA (by norm_num) (QD ht) (by simp))
   (QA (by norm_num) (Qv ht) (by simp))]
  refine se me fun x _=>?_
  push_cast
  ring
 rw [had,hS,hL]
 have hbo:((t:ℂ)-1)*
  (((lg (ri (t:ℂ)).re/(t-1):ℝ):ℂ)-
   ((-lg (t-1)/(t-1):ℝ):ℂ))=
  ((lg (rm (t:ℂ)).re:ℝ):ℂ):=by
  rw [←os,←Complex.ofReal_one,←os,←ou]
  congr 1
  have hag:=log_riemannZeta_eq_neg_log_sub_add_ofReal ht
  have htl:t-1≠0:=by linarith
  field_simp [htl]
  linarith
 rw [hbo]
 have hmg:0<(rm (t:ℂ)).re:=Qac (by linarith)
 have hkQ:(rm (t:ℂ)).im=0:=Qcd t
 have hhF:rm (t:ℂ)=((rm (t:ℂ)).re:ℂ):=by
  apply Complex.ext<;>simp [hkQ]
 conv_rhs=>rw [hhF,←oo hmg.le]
private lemma Qab {s:ℂ} (hs:1<s.re):
 e3 (L₁ s)=rm s:=by
 let U:Set ℂ:={z:ℂ | 1<z.re}
 have haa:IsOpen U:=iO ct cr
 have hcN:IsPreconnected U:=(convex_halfSpace_re_gt 1).isPreconnected
 have h1:An ℂ (fun z=>e3 (L₁ z)) U:=
  (Complex.differentiable_exp.comp_differentiableOn QaE).analyticOnNhd haa
 have h2:An ℂ rm U:=
  da.differentiableOn.analyticOnNhd haa
 have h2U:(2:ℂ)∈U:=by show (1 : ℝ)<(2 : ℂ).re; norm_num
 have hcw:∃ᶠ z in 𝓝[≠] (2:ℂ),e3 (L₁ z)=rm z:=by
  rw [Filter.frequently_iff]
  intro W hW
  rw [mem_nhdsWithin] at hW
  obtain ⟨V,hbg,h2V,hrS⟩:=hW
  obtain ⟨ε,hεpos,hεball⟩:=Metric.isOpen_iff.mp hbg (2:ℂ) h2V
  set t:=2+ε/2 with hfs
  have hhS:(t:ℂ)≠(2:ℂ):=by
   intro h
   have:t=2:=Complex.ofReal_injective (by simpa using h)
   linarith
  have heG:(t:ℂ)∈ba (2:ℂ) ε:=by
   rw [mb,show (t:ℂ)-2=((ε/2:ℝ):ℂ) by rw [hfs]; push_cast; ring,
    na,nr,ab (by positivity)]
   linarith
  refine ⟨(t:ℂ),hrS ⟨hεball heG,hhS⟩,?_⟩
  rw [Qdg (by linarith),Complex.exp_log]
  have hre:=Qac (by linarith : 0<t)
  intro h0
  rw [h0] at hre
  simp at hre
 exact h1.eqOn_of_preconnected_of_frequently_eq h2 hcN h2U hcw hs
private lemma QcU {s:ℂ} (hs:1<s.re):
 de L₁ s=de rm s/rm s:=by
 have hev:(fun z=>e3 (L₁ z))=ᶠ[𝓝 s] rm:=by
  filter_upwards [(iO ct cr).mem_nhds hs] with z hz
  exact Qab hz
 have haj:Df ℂ L₁ s:=
  QaE.differentiableAt
   ((iO ct cr).mem_nhds hs)
 have hQ:de (fun z=>e3 (L₁ z)) s=de rm s:=hev.deriv_eq
 have hoq:Ha (fun z=>e3 (L₁ z)) (e3 (L₁ s)*de L₁ s) s:=
  haj.hasDerivAt.cexp
 rw [hoq.deriv,Qab hs] at hQ
 have hne:rm s≠0:=by
  rw [←Qab hs]
  exact Complex.exp_ne_zero _
 exact eq_div_of_mul_eq hne (by rw [mc]; exact hQ)
private noncomputable def Qbb (s:ℂ):ℂ:=
 Qi 2 (fun x=>(Qb x-x)/(x*lg x)) s
private lemma Qb0 {s:ℂ} (hs:1<s.re):
 de ri s/ri s=-(s-1)⁻¹+de rm s/rm s:=by
 have hs1:s≠1:=by
  intro h; subst h; simp at hs
 have hs3:ri s≠0:=rZ hs.le
 have hiy:rm s≠0:=by
  rw [←Qab hs]
  exact Complex.exp_ne_zero _
 have hE:s-1≠0:=sb.mpr hs1
 have hcm:ri s=(s-1)⁻¹*rm s:=rq hs1
 have htP:de ri s=
  -((s-1)^2)⁻¹*rm s+(s-1)⁻¹*de rm s:=by
  have hev:ri=ᶠ[𝓝 s] fun z=>(z-1)⁻¹*rm z:=by
   filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
   exact rq hz
  rw [hev.deriv_eq]
  have hinv:Ha (fun z:ℂ=>(z-1)⁻¹) (-(1/(s-1)^2)) s:=by
   have h1:=((aa s).sub_const (1:ℂ)).inv hE
   exact h1.congr_deriv (by dsimp only [id_eq]; ring)
  have hmul:Ha (fun z:ℂ=>(z-1)⁻¹*rm z)
   (-(1/(s-1)^2)*rm s+(s-1)⁻¹*de rm s) s:=
   hinv.mul (da s).hasDerivAt
  rw [hmul.deriv]
  ring
 rw [htP,hcm]
 field_simp [hE,hiy]
private lemma Qbn {s:ℂ} (hs:1<s.re):
 Ha Qbb
  ((1/s)*(de rm s/rm s)+1/s-
   (1-(2:ℂ)^(1-s))/(s-1)) s:=by
 set u:=(1+s.re)/2 with he7
 have hu1:1<u:=by linarith
 have hus:u<s.re:=by linarith
 have hmd:=Qaj (by norm_num : (1 : ℝ)≤2) (Qad hu1) hus
 refine hmd.congr_deriv ?_
 have hfm:In (fun x:ℝ=>(Qb x:ℂ)*(x:ℂ)^(-(s+1))) (Io 2):=by
  set δ:=(s.re-1)/2 with hδ_def
  have hδ:0<δ:=by linarith
  have hhx:In (fun x:ℝ=>Qb x*x^(-(s.re+1))) (Io 2):=by
   have has:=(ir (by linarith : -(1+δ)< -1)
    (by norm_num : (0 : ℝ)<2)).const_mul (1/δ)
   refine has.mono' (Qw.measurable.aestronglyMeasurable.mul
    (Qg (by norm_num) _)) ?_
   filter_upwards [ar me] with x hx
   have hx1:1≤x:=by linarith [mo.mp hx]
   have hx0:0<x:=by linarith
   rw [nf (mg (Qam x) (rp hx0.le _))]
   have hag:=QY hδ hx1
   have hmul:=ml hag (rp hx0.le δ)
   rw [m1,←ro hx0,n2,rz,m0] at hmul
   calc Qb x*x^(-(s.re+1))≤(x*lg x)*x^(-(s.re+1)):=
         ml (Qbe hx1) (rp hx0.le _)
    _≤(x*((1/δ)*x^δ))*x^(-(s.re+1)):=
         ml (mf hmul hx0.le)
          (rp hx0.le _)
    _=(1/δ)*((x^(1:ℝ)*x^δ)*x^(-(s.re+1))):=by
         rw [r8]; ring
    _=(1/δ)*x^(-(1+δ)):=by
         rw [←ro hx0,←ro hx0]
         congr 2; linarith
  exact QA (by norm_num) hhx (by simp)
 have hak:Qi 2 (fun x=>-((Qb x-x)/(x*lg x)*lg x)) s=
  (∫ x in Io (2:ℝ),(x:ℂ)^(-s))-
   ∫ x in Io (2:ℝ),(Qb x:ℂ)*(x:ℂ)^(-(s+1)):=by
  unfold Qi
  have hj0:In (fun x:ℝ=>(x:ℂ)^(-s)) (Io 2):=
   integrableOn_Ioi_cpow_of_lt (by simpa using (by linarith : -s.re< -1)) (by norm_num)
  rw [←ib hj0 hfm]
  refine se me fun x hx=>?_
  have hx0:0<x:=by linarith [mo.mp hx]
  have hai:lg x≠0:=(l0 (by linarith [mo.mp hx])).ne'
  have hdiv:-((Qb x-x)/(x*lg x)*lg x)=1-Qb x/x:=by
   field_simp [hx0.ne',hai]
   ring
  dsimp only
  rw [hdiv]
  have hpow:(x:ℂ)^(-(s+1))=(x:ℂ)⁻¹*(x:ℂ)^(-s):=by
   rw [show -(s+1)=(-1:ℂ)+(-s) by ring,
    Complex.cpow_add _ _ (oR.mpr hx0.ne'),Complex.cpow_neg_one]
  rw [hpow]
  push_cast
  ring
 rw [hak]
 have hlg:∫ x in Io (2:ℝ),(Qb x:ℂ)*(x:ℂ)^(-(s+1))=
  -(1/s)*(de ri s/ri s):=by
  have hmV:∫ x in Io (2:ℝ),(Qb x:ℂ)*(x:ℂ)^(-(s+1))=
   ∫ x in Io (1:ℝ),(Qb x:ℂ)*(x:ℂ)^(-(s+1)):=by
   have haG:ic (1:ℝ) 2∪Io 2=Io 1:=by
    ext x
    simp only [Set.mem_union,Set.mem_Ioc,mo]
    constructor
    ·rintro (⟨h1,_⟩ | h2)<;>linarith
    ·intro h1
     by_cases h2:x≤2
     ·exact Oi ⟨h1,h2⟩
     ·exact Or.inr (by linarith)
   have hbf:Disjoint (ic (1:ℝ) 2) (Io 2):=
    Set.disjoint_left.mpr fun x hx1 hx2=>not_lt_of_ge hx1.2 hx2
   have hfT:(fun x:ℝ=>(Qb x:ℂ)*(x:ℂ)^(-(s+1)))=ᵐ[Me.restrict (ic 1 2)] 0:=by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ar measurableSet_Ioo] with x hx
    have hfl:⌊x⌋₊=1:=(Nat.floor_eq_iff (by linarith [hx.1])).mpr
     ⟨by norm_num; linarith [hx.1],by norm_num; exact hx.2⟩
    simp [Qb,hfl]
   have hiS:In (fun x:ℝ=>(Qb x:ℂ)*(x:ℂ)^(-(s+1))) (ic 1 2):=
    (integrable_zero _ _ _).congr hfT.symm
   have hzero:∫ x in ic (1:ℝ) 2,(Qb x:ℂ)*(x:ℂ)^(-(s+1))=0:=by
    rw [integral_congr_ae hfT]
    simp
   have hcM:=setIntegral_union hbf me hiS hfm
   rw [haG,hzero,ze] at hcM
   exact hcM.symm
  rw [hmV]
  set δ:=(s.re-1)/2 with hδ_def
  have hδ:0<δ:=by linarith
  have hO:(fun n:ℕ=>∑ k∈Ic 1 n,Λ k)=O[aT] fun n:ℕ=>(n:ℝ)^(1+δ):=by
   rw [Asymptotics.isBigO_iff]
   refine ⟨1/δ,Filter.eventually_atTop.mpr ⟨1,fun n hn=>?_⟩⟩
   have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
   have hn0:(0:ℝ)<n:=by linarith
   have haW:∑ k∈Ic 1 n,Λ k=Qb (n:ℝ):=by
    unfold Qb; simp [fa]
   rw [haW,nf (Qam _),
    nf (rp hn0.le _)]
   have hag:=QY hδ hn1
   have hmul:=ml hag (rp hn0.le δ)
   rw [m1,←ro hn0,n2,rz,m0] at hmul
   calc Qb (n:ℝ)≤(n:ℝ)*lg (n:ℝ):=Qbe hn1
    _≤(n:ℝ)*((1/δ)*(n:ℝ)^δ):=mf hmul hn0.le
    _=(1/δ)*((n:ℝ)^(1:ℝ)*(n:ℝ)^δ):=by rw [r8]; ring
    _=(1/δ)*(n:ℝ)^(1+δ):=by rw [ro hn0]
  have hLS:=LSeries_eq_mul_integral_of_nonneg Λ (by linarith : (0 : ℝ)≤1+δ)
   (by linarith : 1+δ<s.re) hO (fun _=>vo)
  have hsA:=Lr hs
  have hps:LSeries (fun n=>(Λ n:ℂ)) s=-de ri s/ri s:=by
   simpa using hsA
  rw [hps] at hLS
  have hei:∫ x in Io (1:ℝ),(∑ k∈Ic 1 ⌊x⌋₊,(Λ k:ℂ))*(x:ℂ)^(-(s+1))=
   ∫ x in Io (1:ℝ),(Qb x:ℂ)*(x:ℂ)^(-(s+1)):=by
   refine se me fun x _=>?_
   simp [Qb,Complex.ofReal_sum]
  rw [hei] at hLS
  have hs0:s≠0:=by
   intro h; subst h; norm_num at hs
  have hdiv:∫ x in Io (1:ℝ),(Qb x:ℂ)*(x:ℂ)^(-(s+1))=
   (-de ri s/ri s)/s:=
   (eq_div_iff hs0).mpr (by rw [mc]; exact hLS.symm)
  rw [hdiv]
  ring
 have hkD:∫ x in Io (2:ℝ),(x:ℂ)^(-s)=(2:ℂ)^(1-s)/(s-1):=by
  rw [integral_Ioi_cpow_of_lt (by simpa using (by linarith : -s.re< -1)) (by norm_num)]
  have haC:-s+1=1-s:=by ring
  rw [haC]
  have haN:-(1-s)=s-1:=by ring
  rw [neg_div,←div_neg,haN]
  simp
 rw [hlg,hkD,Qb0 hs]
 have hs0:s≠0:=by intro h; subst h; norm_num at hs
 have hs1:s-1≠0:=by
  intro h
  have:s=1:=s3.mp h
  subst this; norm_num at hs
 field_simp [hs0,hs1]
 ring
private lemma Qci {s:ℂ} (hs:1<s.re):
 Qi 13 Qbi s=Qbg s-L₁ s/(s-1)+Qbb s:=by
 set u:=(1+s.re)/2 with he7
 have hu1:1<u:=by linarith
 have hus:u≤ s.re:=by linarith
 have h1:In (fun x:ℝ=>((8/s0 x:ℝ):ℂ)*(x:ℂ)^(-s)) (Io 13):=by
  have hr:In (fun x:ℝ=>(8/s0 x)*x^(-u)) (Io 13):=by
   have hpow:In (fun x:ℝ=>8*x^(-(u+1/2))) (Io 13):=
    (ir (by linarith : -(u+1/2)< -1)
     (by norm_num : (0 : ℝ)<13)).const_mul 8
   refine hpow.congr_fun (fun x hx=>?_) me
   have hx0:0<x:=by linarith [mo.mp hx]
   dsimp only
   have hsq:(8:ℝ)/s0 x=8*x^(-(1/2:ℝ)):=by
    rw [sw,rn hx0.le,dq]
   rw [hsq,m1,←ro hx0]
   congr 2; ring
  exact QA (by norm_num) hr hus
 have heA:In
  (fun x:ℝ=>((Qm x-lg (lg x)-eu:ℝ):ℂ)*(x:ℂ)^(-s))
  (Io 1):=by
  have hr:In
   (fun x:ℝ=>(Qm x-lg (lg x)-eu)*x^(-u))
   (Io 1):=by
   refine ((QD hu1).sub (Qv hu1)).congr_fun
    (fun x _=>?_) me
   dsimp only [Pi.sub_apply]; ring
  exact QA (by norm_num) hr hus
 have heF:In
  (fun x:ℝ=>(((Qb x-x)/(x*lg x):ℝ):ℂ)*(x:ℂ)^(-s)) (Io 2):=
  QA (by norm_num) (Qad hu1) hus
 have hdt:Qi 13 Qbi s=
  (∫ x in Io (13:ℝ),((8/s0 x:ℝ):ℂ)*(x:ℂ)^(-s))-
  (∫ x in Io (13:ℝ),
   ((Qm x-lg (lg x)-eu:ℝ):ℂ)*(x:ℂ)^(-s))+
  (∫ x in Io (13:ℝ),
   (((Qb x-x)/(x*lg x):ℝ):ℂ)*(x:ℂ)^(-s)):=by
  unfold Qi
  have hlW:=heA.mono_set (Ii (by norm_num : (1 : ℝ)≤13))
  have hrI:=heF.mono_set (Ii (by norm_num : (2 : ℝ)≤13))
  have h12:In (fun x:ℝ=>
   ((8/s0 x:ℝ):ℂ)*(x:ℂ)^(-s)-
   ((Qm x-lg (lg x)-eu:ℝ):ℂ)*(x:ℂ)^(-s))
   (Io 13):=h1.sub hlW
  rw [←ib h1 hlW,←MeasureTheory.integral_add h12 hrI]
  refine se me fun x _=>?_
  unfold Qbi
  push_cast
  ring
 rw [hdt]
 have hdP:∫ x in Io (13:ℝ),((8/s0 x:ℝ):ℂ)*(x:ℂ)^(-s)=
  8*(13:ℂ)^((1/2:ℂ)-s)/(s-1/2):=by
  have hak:∫ x in Io (13:ℝ),((8/s0 x:ℝ):ℂ)*(x:ℂ)^(-s)=
   8*∫ x in Io (13:ℝ),(x:ℂ)^(-(s+1/2)):=by
   rw [←ig]
   refine se me fun x hx=>?_
   have hx0:0<x:=by linarith [mo.mp hx]
   have hsq:((s0 x:ℝ):ℂ)⁻¹=(x:ℂ)^(-(1/2:ℂ)):=by
    rw [sw,←Complex.ofReal_inv,←rn hx0.le,
     oc hx0.le]
    push_cast
    rfl
   rw [show -(s+1/2)=-(1/2:ℂ)+(-s) by ring,
    Complex.cpow_add _ _ (oR.mpr hx0.ne')]
   push_cast
   rw [dq,hsq]
   ring
  rw [hak,integral_Ioi_cpow_of_lt (by
   simp only [n1,Complex.add_re,Complex.div_ofNat_re,o1]
   linarith) (by norm_num)]
  have h1':-(s+1/2)+1=(1/2:ℂ)-s:=by ring
  have h2':-((1/2:ℂ)-s)=s-1/2:=by ring
  rw [h1',neg_div,←div_neg,h2',mul_div_assoc]
  simp
 have hdN:∫ x in Io (13:ℝ),
  ((Qm x-lg (lg x)-eu:ℝ):ℂ)*(x:ℂ)^(-s)=
  L₁ s/(s-1)-∫ x in ic (1:ℝ) 13,
   ((Qm x-lg (lg x)-eu:ℝ):ℂ)*(x:ℂ)^(-s):=by
  have haG:ic (1:ℝ) 13∪Io 13=Io 1:=by
   ext x
   simp only [Set.mem_union,Set.mem_Ioc,mo]
   constructor
   ·rintro (⟨h1,_⟩ | h2)<;>linarith
   ·intro h1
    by_cases h2:x≤13
    ·exact Oi ⟨h1,h2⟩
    ·exact Or.inr (by linarith)
  have hbf:Disjoint (ic (1:ℝ) 13) (Io 13):=
   Set.disjoint_left.mpr fun x hx1 hx2=>not_lt_of_ge hx1.2 hx2
  have hcM:=setIntegral_union hbf me
   (heA.mono_set Iu)
   (heA.mono_set (Ii (by norm_num)))
  rw [haG] at hcM
  have hs1:s-1≠0:=by
   intro h; have:s=1:=s3.mp h; subst this; norm_num at hs
  have hL₁_div:L₁ s/(s-1)=
   ∫ x in Io (1:ℝ),
    ((Qm x-lg (lg x)-eu:ℝ):ℂ)*(x:ℂ)^(-s):=by
   unfold L₁ Qi
   exact m7 _ hs1
  rw [hL₁_div,hcM]
  ring
 have hoh:∫ x in Io (13:ℝ),
  (((Qb x-x)/(x*lg x):ℝ):ℂ)*(x:ℂ)^(-s)=
  Qbb s-∫ x in ic (2:ℝ) 13,
   (((Qb x-x)/(x*lg x):ℝ):ℂ)*(x:ℂ)^(-s):=by
  have haG:ic (2:ℝ) 13∪Io 13=Io 2:=by
   ext x
   simp only [Set.mem_union,Set.mem_Ioc,mo]
   constructor
   ·rintro (⟨h1,_⟩ | h2)<;>linarith
   ·intro h1
    by_cases h2:x≤13
    ·exact Oi ⟨h1,h2⟩
    ·exact Or.inr (by linarith)
  have hbf:Disjoint (ic (2:ℝ) 13) (Io 13):=
   Set.disjoint_left.mpr fun x hx1 hx2=>not_lt_of_ge hx1.2 hx2
  have hcM:=setIntegral_union hbf me
   (heF.mono_set Iu)
   (heF.mono_set (Ii (by norm_num)))
  rw [haG] at hcM
  unfold Qbb Qi
  rw [hcM]
  ring
 rw [hdP,hdN,hoh]
 unfold Qbg
 ring
private noncomputable def QcY (w:ℂ):ℂ:=
 if w=1 then l3 2 else (1-(2:ℂ)^(1-w))/(w-1)
private lemma Qcy:De ℂ QcY:=by
 rw [←differentiableOn_univ,←dc
  (Filter.univ_mem:Set.univ∈𝓝 (1:ℂ))]
 constructor
 ·have haI:Di ℂ (fun w:ℂ=>(1:ℂ)-(2:ℂ)^(1-w)) (Set.univ \ {1}):=
   ((dt (1:ℂ)).sub
    (Differentiable.const_cpow (by fun_prop) (Oi (by norm_num)))).differentiableOn
  have haN:Di ℂ (fun w:ℂ=>w-(1:ℂ)) (Set.univ \ {1}):=by fun_prop
  refine (haI.div haN (fun w hw=>sb.mpr hw.2)).congr fun w hw=>?_
  simp only [QcY,ie (Set.mem_singleton_iff.not.mp hw.2),Pi.div_apply]
 ·have hd:Ha (fun w:ℂ=>(1:ℂ)-(2:ℂ)^(1-w)) (l3 2) 1:=by
   have h1:Ha (fun w:ℂ=>(1:ℂ)-w) (-1) 1:=by
    simpa using (aa (1:ℂ)).const_sub (1:ℂ)
   have h2:=h1.const_cpow (c:=(2:ℂ)) (Oi (by norm_num))
   have h3:=h2.const_sub (1:ℂ)
   exact h3.congr_deriv (by rw [sub_self,Complex.cpow_zero]; ring)
  rw [ak] at hd
  rw [continuousAt_iff_punctured_nhds]
  have hdG:QcY 1=l3 2:=by simp [QcY]
  rw [hdG]
  refine hd.congr' ?_
  filter_upwards [sh] with w hw
  have hw1:w≠1:=m5.mp hw
  simp only [slope_def_field,QcY,ie hw1,sub_self,Complex.cpow_zero,sub_zero]
private lemma QbJ {U:Set ℂ} (haa:IsOpen U) (hbU:Convex ℝ U)
 {z₀:ℂ} (hz₀:z₀∈U) {h:ℂ→ℂ} (hh:Di ℂ h U):
 ∃ H:ℂ→ℂ,H z₀=0∧∀ s∈U,Ha H (h s) s:=by
 let H:ℂ→ℂ:=fun z=>∫ t in (0:ℝ)..1,(z-z₀)*h (z₀+(t:ℂ)*(z-z₀))
 refine ⟨H,by simp [H],fun s hs=>?_⟩
 obtain ⟨r',huj,hpv⟩:=Metric.isOpen_iff.mp haa s hs
 set r:=r'/2 with hdM
 have haF:0<r:=by positivity
 have hcb:cd s r⊆U:=
  (Metric.closedBall_subset_ball (by linarith : r<r')).trans hpv
 have hdx:∀ z∈cd s r,∀ t∈I1 (0:ℝ) 1,
  z₀+(t:ℂ)*(z-z₀)∈U:=by
  intro z hz t ht
  have heX:(1-t)•z₀+t•z∈U:=
   hbU hz₀ (hcb hz) (by linarith [ht.2]) ht.1 (by ring)
  convert heX using 1
  rw [Complex.real_smul,Complex.real_smul]
  push_cast
  ring
 have hbq:Co h U:=hh.continuousOn
 have hk5:Di ℂ (de h) U:=
  (hh.analyticOnNhd haa).deriv.differentiableOn
 have hdy:Co (de h) U:=hk5.continuousOn
 let F:ℂ→ℝ→ℂ:=fun z t=>(z-z₀)*h (z₀+(t:ℂ)*(z-z₀))
 let F':ℂ→ℝ→ℂ:=fun z t=>
  h (z₀+(t:ℂ)*(z-z₀))+(z-z₀)*(t:ℂ)*de h (z₀+(t:ℂ)*(z-z₀))
 let K:Set (ℂ×ℝ):=cd s r×ˢ I1 (0:ℝ) 1
 have hK:IsCompact K:=(isCompact_closedBall s r).prod isCompact_Icc
 have ha7:Cn (fun p:ℂ×ℝ=>z₀+(p.2:ℂ)*(p.1-z₀)):=
  ct.add ((cf.comp continuous_snd).mul
   (continuous_fst.sub ct))
 have hly:Co (fun p:ℂ×ℝ=>F' p.1 p.2) K:=by
  have haZ:Set.MapsTo (fun p:ℂ×ℝ=>z₀+(p.2:ℂ)*(p.1-z₀)) K U:=
   fun p hp=>hdx p.1 hp.1 p.2 hp.2
  have h1:=hbq.comp ha7.continuousOn haZ
  have h2:=hdy.comp ha7.continuousOn haZ
  exact h1.add (((continuous_fst.sub ct).continuousOn.mul
   (cf.comp continuous_snd).continuousOn).mul h2)
 obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hly
 have hcS:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (μ:=Me) (a:=(0:ℝ)) (b:=1)
  (s:=ba s r) (Metric.ball_mem_nhds s haF) (F:=F) (F':=F')
  (bound:=fun _=>M)
  (by
   filter_upwards [Metric.ball_mem_nhds s haF] with z hz
   have hcc:Co (F z) (I1 0 1):=by
    have haZ:Set.MapsTo (fun t:ℝ=>z₀+(t:ℂ)*(z-z₀)) (I1 0 1) U:=
     fun t ht=>hdx z (bl hz) t ht
    have hbI:Cn (fun t:ℝ=>z₀+(t:ℂ)*(z-z₀)):=
     ct.add (cf.mul ct)
    exact cO.mul (hbq.comp hbI.continuousOn haZ)
   rw [uo zr]
   exact (hcc.mono Il).aestronglyMeasurable ma)
  (by
   have hej:Co (F s) (uc 0 1):=by
    rw [uI zr]
    have haZ:Set.MapsTo (fun t:ℝ=>z₀+(t:ℂ)*(s-z₀)) (I1 0 1) U:=
     fun t ht=>hdx s (mB haF.le) t ht
    have hbI:Cn (fun t:ℝ=>z₀+(t:ℂ)*(s-z₀)):=
     ct.add (cf.mul ct)
    exact cO.mul (hbq.comp hbI.continuousOn haZ)
   exact hej.intervalIntegrable)
  (by
   have hjO:Co (F' s) (I1 0 1):=by
    have haZ:Set.MapsTo (fun t:ℝ=>z₀+(t:ℂ)*(s-z₀)) (I1 0 1) U:=
     fun t ht=>hdx s (mB haF.le) t ht
    have hbI:Cn (fun t:ℝ=>z₀+(t:ℂ)*(s-z₀)):=
     ct.add (cf.mul ct)
    exact (hbq.comp hbI.continuousOn haZ).add
     ((cO.mul cf.continuousOn).mul
      (hdy.comp hbI.continuousOn haZ))
   rw [uo zr]
   exact (hjO.mono Il).aestronglyMeasurable ma)
  (by
   rw [uo zr]
   exact Fi fun t ht z hz=>
    hM (z,t) ⟨bl hz,Il ht⟩)
  iI
  (by
   rw [uo zr]
   refine Fi fun t ht z hz=>?_
   have hpt:z₀+(t:ℂ)*(z-z₀)∈U:=
    hdx z (bl hz) t (Il ht)
   have hk8:Ha h (de h (z₀+(t:ℂ)*(z-z₀))) (z₀+(t:ℂ)*(z-z₀)):=
    (hh.differentiableAt (haa.mem_nhds hpt)).hasDerivAt
   have haL:Ha (fun w:ℂ=>z₀+(t:ℂ)*(w-z₀)) (t:ℂ) z:=by
    have h1:Ha (fun w:ℂ=>w-z₀) 1 z:=(aa z).sub_const z₀
    have h2:=(h1.const_mul (t:ℂ)).const_add z₀
    exact h2.congr_deriv (by ring)
   have hcomp:=hk8.comp z haL
   have hah:=((aa z).sub_const z₀).mul hcomp
   exact hah.congr_deriv (by dsimp only [F',Function.comp_apply,id_eq]; ring))
 refine hcS.2.congr_deriv ?_
 let φ:ℝ→ℂ:=fun t=>(t:ℂ)*h (z₀+(t:ℂ)*(s-z₀))
 have hφ_deriv:∀ t∈uc (0:ℝ) 1,Ha φ (F' s t) t:=by
  intro t ht
  rw [uI zr] at ht
  have hpt:z₀+(t:ℂ)*(s-z₀)∈U:=
   hdx s (mB haF.le) t ht
  have hk8:Ha h (de h (z₀+(t:ℂ)*(s-z₀))) (z₀+(t:ℂ)*(s-z₀)):=
   (hh.differentiableAt (haa.mem_nhds hpt)).hasDerivAt
  have hhZ:Ha (fun x:ℝ=>(x:ℂ)) (1:ℂ) t:=
   (aa t).ofReal_comp
  have haL:Ha (fun x:ℝ=>z₀+(x:ℂ)*(s-z₀)) (s-z₀) t:=by
   have h1:=(hhZ.mul_const (s-z₀)).const_add z₀
   exact h1.congr_deriv (by ring)
  have hcomp:=hk8.comp t haL
  have hah:=hhZ.mul hcomp
  exact hah.congr_deriv (by dsimp only [F',Function.comp_apply]; ring)
 have hm4:It (F' s) Me 0 1:=by
  have haq:Co (F' s) (uc 0 1):=by
   rw [uI zr]
   have haZ:Set.MapsTo (fun t:ℝ=>z₀+(t:ℂ)*(s-z₀)) (I1 0 1) U:=
    fun t ht=>hdx s (mB haF.le) t ht
   have hbI:Cn (fun t:ℝ=>z₀+(t:ℂ)*(s-z₀)):=
    ct.add (cf.mul ct)
   exact (hbq.comp hbI.continuousOn haZ).add
    ((cO.mul cf.continuousOn).mul
     (hdy.comp hbI.continuousOn haZ))
  exact haq.intervalIntegrable
 rw [il hφ_deriv hm4]
 simp [φ]
private lemma Qaz
 (hbe:∀ n>5040,
  (σ 1 n:ℝ)<ep eu*n*lg (lg n)):
 Di ℂ (Qi 13 Qbi) {z:ℂ | 1/2<z.re}:=by
 have hiQ:∀ u:ℝ,1/2<u→In (fun x=>Qbi x*x^(-u)) (Io 13):=by
  refine Qcr (a:=13) (s₀:=1/2) (by norm_num) (by norm_num)
   QbX
   (fun x hx=>Qdt hbe (mo.mp hx).le)
   (fun u hu=>Qce hu) ?_
  intro b hvy hsb
  let K:Set ℂ:=(fun t:ℝ=>(t:ℂ)) '' I1 b 2
  have hmm:IsCompact K:=isCompact_Icc.image cf
  let W:Set ℂ:={z:ℂ | 0<(rm z).re}
  have hnK:IsOpen W:=
   iO ct (cr.comp da.continuous)
  have hoC:K⊆W:=by
   rintro z ⟨t,ht,rfl⟩
   exact Qac (by linarith [ht.1])
  obtain ⟨δ₀,hδ₀_pos,hoH⟩:=hmm.exists_thickening_subset_open hnK hoC
  set δ:=min (δ₀/2) ((b-1/2)/2) with hδ_def
  have hδ_pos:0<δ:=lt_min (by positivity) (by linarith)
  let U:Set ℂ:={z:ℂ | b-δ<z.re∧z.re<2+δ∧ |z.im| <δ}
  have haa:IsOpen U:=
   (iO ct cr).inter
    ((iO cr ct).inter
     (iO (continuous_abs.comp Complex.continuous_im) ct))
  have hbU:Convex ℝ U:=by
   intro x hx y hy a c ha hc hac
   have hre:(a•x+c•y).re=a*x.re+c*y.re:=by simp
   have him:(a•x+c•y).im=a*x.im+c*y.im:=by simp
   refine ⟨?_,?_,?_⟩
   ·rw [hre]
    have hx1:b-δ<x.re:=hx.1
    have hy1:b-δ<y.re:=hy.1
    have hmul:a*(b-δ)+c*(b-δ)=b-δ:=by rw [←add_mul,hac,om]
    rcases eq_or_lt_of_le ha with rfl | ha'
    ·simp at hac; subst hac; simpa using hy1
    ·nlinarith [mul_lt_mul_of_pos_left hx1 ha',mf hy1.le hc]
   ·rw [hre]
    have hx2:x.re<2+δ:=hx.2.1
    have hy2:y.re<2+δ:=hy.2.1
    have hmul:a*(2+δ)+c*(2+δ)=2+δ:=by rw [←add_mul,hac,om]
    rcases eq_or_lt_of_le ha with rfl | ha'
    ·simp at hac; subst hac; simpa using hy2
    ·nlinarith [mul_lt_mul_of_pos_left hx2 ha',mf hy2.le hc]
   ·rw [him]
    have hx3: |x.im| <δ:=hx.2.2
    have hy3: |y.im| <δ:=hy.2.2
    calc |a*x.im+c*y.im|≤ |a*x.im| + |c*y.im| :=abs_add_le _ _
     _=a* |x.im| +c* |y.im| :=by rw [au,au,af ha,af hc]
     _<a*δ+c*δ:=by
          rcases eq_or_lt_of_le ha with rfl | ha'
          ·simp at hac; subst hac; simpa using hy3
          ·nlinarith [mul_lt_mul_of_pos_left hx3 ha',mf hy3.le hc]
     _=δ:=by rw [←add_mul,hac,om]
  have hb9:∀ t:ℝ,b≤t→t≤2→(t:ℂ)∈U:=by
   intro t ht1 ht2
   refine ⟨?_,?_,?_⟩<;>simp [hδ_pos]<;>linarith
  have hlP:∀ z∈U,1/2<z.re:=by
   intro z hz
   have hδ2:δ≤(b-1/2)/2:=min_le_right _ _
   linarith [hz.1]
  have hdS:∀ z∈U,0<(rm z).re:=by
   intro z hz
   apply hoH
   rw [Metric.mem_thickening_iff]
   set t₀:=max b (min 2 z.re) with ht₀_def
   have ht₀_mem:t₀∈I1 b 2:=⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
   refine ⟨(t₀:ℂ),⟨t₀,ht₀_mem,rfl⟩,?_⟩
   rw [dist_eq_norm]
   have hsy: |z.re-t₀| <δ:=by
    rw [abs_lt]
    have h1:b-δ<z.re:=hz.1
    have h2:z.re<2+δ:=hz.2.1
    by_cases hhv:z.re<b
    ·have ht0:t₀=b:=by
      rw [ht₀_def,min_eq_right (by linarith),max_eq_left hhv.le]
     rw [ht0]; constructor<;>linarith
    ·push Not at hhv
     by_cases hgY:2<z.re
     ·have ht0:t₀=2:=by
       rw [ht₀_def,min_eq_left hgY.le,max_eq_right (by linarith)]
      rw [ht0]; constructor<;>linarith
     ·push Not at hgY
      have ht0:t₀=z.re:=by
       rw [ht₀_def,min_eq_right hgY,max_eq_right hhv]
      rw [ht0,sub_self]; constructor<;>linarith
   have hs6: |z.im| <δ:=hz.2.2
   have hδ1:δ≤δ₀/2:=min_le_left _ _
   have hb6:‖z-(t₀:ℂ)‖≤ |z.re-t₀| + |z.im| :=by
    calc ‖z-(t₀:ℂ)‖≤ |(z-(t₀:ℂ)).re| + |(z-(t₀:ℂ)).im| :=
          n4 _
     _= |z.re-t₀| + |z.im| :=by simp
   linarith
  have hhD:∀ z∈U,rm z≠0:=by
   intro z hz h0
   have:=hdS z hz
   rw [h0] at this; simp at this
  let L_ext:ℂ→ℂ:=fun z=>
   if z=1 then (eu:ℂ) else l3 (rm z)/(z-1)
  have hgb:Di ℂ L_ext U:=by
   have h1U:(1:ℂ)∈U:=hb9 1 hsb (by norm_num)
   rw [←dc (haa.mem_nhds h1U)]
   constructor
   ·have hcI:Di ℂ (fun z=>l3 (rm z)) (U \ {1}):=by
     intro z hz
     have hbH:rm z∈Complex.slitPlane:=Oi (hdS z hz.1)
     exact ((Complex.hasDerivAt_log hbH).comp z
      (da z).hasDerivAt).differentiableAt.differentiableWithinAt
    have haN:Di ℂ (fun z:ℂ=>z-1) (U \ {1}):=by fun_prop
    refine (hcI.div haN (fun z hz=>sb.mpr hz.2)).congr fun z hz=>?_
    simp only [L_ext,ie (Set.mem_singleton_iff.not.mp hz.2),Pi.div_apply]
   ·have hgi:Ha (fun z=>l3 (rm z))
     (eu:ℂ) 1:=by
     have hbH:rm 1∈Complex.slitPlane:=Oi (by simp)
     have hcomp:=(Complex.hasDerivAt_log hbH).comp (1:ℂ)
      (da 1).hasDerivAt
     exact hcomp.congr_deriv (by rw [riemannZeta₁_one,deriv_riemannZeta₁_one]; simp)
    rw [ak] at hgi
    rw [continuousAt_iff_punctured_nhds]
    have hdG:L_ext 1=(eu:ℂ):=by simp [L_ext]
    rw [hdG]
    refine hgi.congr' ?_
    filter_upwards [sh] with z hz
    have hz1:z≠1:=m5.mp hz
    simp only [slope_def_field,L_ext,ie hz1,riemannZeta₁_one,Complex.log_one,sub_zero]
  let I'_ext:ℂ→ℂ:=fun z=>
   (1/z)*(de rm z/rm z)+1/z-QcY z
  have hjX:Di ℂ I'_ext U:=by
   have haO:∀ z∈U,z≠0:=fun z hz h0=>by
    have:=hlP z hz; rw [h0] at this; norm_num at this
   have h1:Di ℂ (fun z:ℂ=>1/z) U:=
    (differentiableOn_const (1:ℂ)).div dO haO
   have h2:Di ℂ (fun z:ℂ=>de rm z/rm z) U:=
    ((da.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn.mono
     (Set.subset_univ U)).div da.differentiableOn hhD
   exact ((h1.mul h2).add h1).sub Qcy.differentiableOn
  have h2U:(2:ℂ)∈U:=hb9 2 (by linarith) le_rfl
  obtain ⟨I_ant,hnr,hbS⟩:=QbJ haa hbU h2U hjX
  let I_ext:ℂ→ℂ:=fun z=>I_ant z+Qbb 2
  have hf4:Di ℂ I_ext U:=
   fun z hz=>((hbS z hz).differentiableAt.add_const _).differentiableWithinAt
  have hjL:∀ t:ℝ,1<t→t≤2→I_ext (t:ℂ)=Qbb (t:ℂ):=by
   let V:Set ℂ:=U∩{z:ℂ | 1<z.re}
   have hbg:IsOpen V:=haa.inter (iO ct cr)
   have hfy:IsPreconnected V:=(hbU.inter (convex_halfSpace_re_gt 1)).isPreconnected
   have h2V:(2:ℂ)∈V:=⟨h2U,by show (1 : ℝ)<(2 : ℂ).re; norm_num⟩
   have hiG:Di ℂ (fun z=>I_ext z-Qbb z) V:=by
    intro z hz
    exact ((hbS z hz.1).add_const (Qbb 2) |>.sub
     (Qbn hz.2)).differentiableAt.differentiableWithinAt
   have hfX:V.EqOn (de (fun z=>I_ext z-Qbb z)) 0:=by
    intro z hz
    have hd:Ha (fun w=>I_ext w-Qbb w)
     (I'_ext z-((1/z)*(de rm z/rm z)+1/z-
      (1-(2:ℂ)^(1-z))/(z-1))) z:=
     ((hbS z hz.1).add_const (Qbb 2)).sub (Qbn hz.2)
    rw [hd.deriv]
    have hz1:z≠1:=by intro h; subst h; exact absurd hz.2 (by norm_num)
    simp only [I'_ext,QcY,ie hz1,Pi.zero_apply]
    ring
   intro t ht1 ht2
   have htV:(t:ℂ)∈V:=⟨hb9 t (by linarith) ht2,by simpa using ht1⟩
   have hconst:=hbg.is_const_of_deriv_eq_zero hfy hiG hfX htV h2V
   have hqv:I_ext 2-Qbb 2=0:=by simp [I_ext,hnr]
   exact s3.mp (hconst.trans hqv)
  let F:ℂ→ℂ:=fun z=>Qbg z-L_ext z+I_ext z
  refine ⟨U,F,haa,hbU,hb9,?_,?_⟩
  ·exact ((Qan.mono hlP).sub hgb).add hf4
  ·intro t ht1 ht2
   rw [Qci (by simpa using ht1)]
   have hrB:(t:ℂ)≠1:=by
    intro h
    have:t=1:=Complex.ofReal_injective (by simpa using h)
    linarith
   dsimp only [F]
   rw [hjL t ht1 ht2]
   simp only [L_ext,ie hrB,Qdg ht1]
 intro z hz
 set u:=(1/2+z.re)/2 with he7
 have hu1:1/2<u:=by linarith [show 1/2<z.re from hz]
 have huz:u<z.re:=by linarith [show 1/2<z.re from hz]
 exact (Qaj (by norm_num) (hiQ u hu1) huz).differentiableAt.differentiableWithinAt
private noncomputable def Qa3 (s:ℂ):ℂ:=
 (s-1)^2*(de (Qi 13 Qbi) s-de Qbg s)-
  (s-1)^2/s+(s-1)*(1-(2:ℂ)^(1-s))
private lemma QcK {s:ℂ} (hs:1<s.re):
 Qa3 s=L₁ s-((s-1)/s)*(de rm s/rm s):=by
 have hci:{z:ℂ | 1<z.re}∈𝓝 s:=
  (iO ct cr).mem_nhds hs
 have hs1:s-1≠0:=by
  intro h; have:s=1:=s3.mp h; subst this; norm_num at hs
 have hs0:s≠0:=by intro h; subst h; norm_num at hs
 have hev:Qi 13 Qbi=ᶠ[𝓝 s] fun z=>Qbg z-L₁ z/(z-1)+Qbb z:=by
  filter_upwards [hci] with z hz
  exact Qci hz
 have htQ:Df ℂ Qbg s:=
  (Qan.mono fun z (hz:1<z.re)=>
   show (1/2:ℝ)<z.re by linarith).differentiableAt hci
 have hL₁_d:Df ℂ L₁ s:=QaE.differentiableAt hci
 have hos:Ha (fun z=>L₁ z/(z-1))
  ((de L₁ s*(s-1)-L₁ s*1)/(s-1)^2) s:=
  hL₁_d.hasDerivAt.div ((aa s).sub_const 1) hs1
 have htK:=Qbn hs
 have htS:de (Qi 13 Qbi) s=
  de Qbg s-(de L₁ s*(s-1)-L₁ s*1)/(s-1)^2+
   ((1/s)*(de rm s/rm s)+1/s-
    (1-(2:ℂ)^(1-s))/(s-1)):=by
  rw [hev.deriv_eq]
  exact ((htQ.hasDerivAt.sub hos).add htK).deriv
 unfold Qa3
 rw [htS,QcU hs]
 field_simp [hs0,hs1]
 ring
private lemma QbR {s:ℂ} (hs:1<s.re):
 s^2*(rm s)^2*de Qa3 s=
  (s^2-1)*rm s*de rm s-
   s*(s-1)*(de (de rm) s*rm s-(de rm s)^2):=by
 have hci:{z:ℂ | 1<z.re}∈𝓝 s:=
  (iO ct cr).mem_nhds hs
 have hs0:s≠0:=by intro h; subst h; norm_num at hs
 have haO:rm s≠0:=by
  rw [←Qab hs]
  exact Complex.exp_ne_zero _
 have hev:Qa3=ᶠ[𝓝 s] fun z=>L₁ z-((z-1)/z)*(de rm z/rm z):=by
  filter_upwards [hci] with z hz
  exact QcK hz
 rw [hev.deriv_eq]
 have hL₁_d:Ha L₁ (de rm s/rm s) s:=by
  rw [←QcU hs]
  exact (QaE.differentiableAt hci).hasDerivAt
 have hpe:Ha (fun z:ℂ=>(z-1)/z) (1/s^2) s:=by
  have h1:=((aa s).sub_const (1:ℂ)).div (aa s) hs0
  exact h1.congr_deriv (by dsimp only [id_eq]; ring)
 have htH:Ha rm (de rm s) s:=
  (da s).hasDerivAt
 have hrf:Ha (de rm) (de (de rm) s) s:=
  ((da.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn.differentiableAt
   Filter.univ_mem).hasDerivAt
 have hrl:Ha (fun z=>de rm z/rm z)
  ((de (de rm) s*rm s-de rm s*de rm s)/
   (rm s)^2) s:=
  hrf.div htH haO
 have hsk:Ha (fun z=>L₁ z-((z-1)/z)*(de rm z/rm z))
  (de rm s/rm s-
   ((1/s^2)*(de rm s/rm s)+
    ((s-1)/s)*((de (de rm) s*rm s-
     de rm s*de rm s)/(rm s)^2))) s:=
  hL₁_d.sub (hpe.mul hrl)
 rw [hsk.deriv]
 field_simp [hs0,haO]
 ring
private lemma Qa1
 (hbe:∀ n>5040,
  (σ 1 n:ℝ)<ep eu*n*lg (lg n))
 {s:ℂ} (hs:1/2<s.re):
 s^2*(rm s)^2*de Qa3 s=
  (s^2-1)*rm s*de rm s-
   s*(s-1)*(de (de rm) s*rm s-(de rm s)^2):=by
 let U:Set ℂ:={z:ℂ | 1/2<z.re}
 have haa:IsOpen U:=iO ct cr
 have hcN:IsPreconnected U:=(convex_halfSpace_re_gt (1/2)).isPreconnected
 have hcf:=Qaz hbe
 have hdA:Di ℂ (de (Qi 13 Qbi)) U:=
  (hcf.analyticOnNhd haa).deriv.differentiableOn
 have hdn:Di ℂ (de Qbg) U:=
  (Qan.analyticOnNhd haa).deriv.differentiableOn
 have hez:Di ℂ Qa3 U:=by
  have hda:Di ℂ (fun z:ℂ=>(z-1)^2) U:=by fun_prop
  have haO:∀ z∈U,z≠0:=fun z hz h0=>by
   have:1/2<z.re:=hz; rw [h0] at this; norm_num at this
  have hdiv:Di ℂ (fun z:ℂ=>(z-1)^2/z) U:=
   hda.div dO haO
  have haC:Di ℂ (fun z:ℂ=>(z-1)*(1-(2:ℂ)^(1-z))) U:=
   ((db.sub (dt 1)).mul
    ((dt 1).sub
     (((dt 1).sub db).const_cpow (Oi (by norm_num))))).differentiableOn
  exact ((hda.mul (hdA.sub hdn)).sub hdiv).add haC
 have hjI:Di ℂ (de Qa3) U:=
  (hez.analyticOnNhd haa).deriv.differentiableOn
 have hc8:Di ℂ rm U:=da.differentiableOn
 have hdr:Di ℂ (de rm) U:=
  (hc8.analyticOnNhd haa).deriv.differentiableOn
 have hiR:Di ℂ (de (de rm)) U:=
  (hdr.analyticOnNhd haa).deriv.differentiableOn
 let LHS:ℂ→ℂ:=fun z=>z^2*(rm z)^2*de Qa3 z
 let RHS:ℂ→ℂ:=fun z=>
  (z^2-1)*rm z*de rm z-
   z*(z-1)*(de (de rm) z*rm z-(de rm z)^2)
 have hmC:An ℂ LHS U:=
  (((dO.pow 2).mul (hc8.pow 2)).mul hjI).analyticOnNhd haa
 have hmB:An ℂ RHS U:=
  ((((dO.pow 2).sub (differentiableOn_const (1:ℂ))).mul hc8 |>.mul hdr).sub
   ((dO.mul (dO.sub (differentiableOn_const (1:ℂ)))).mul
    ((hiR.mul hc8).sub (hdr.pow 2)))).analyticOnNhd haa
 have h2U:(2:ℂ)∈U:=by show (1/2 : ℝ)<(2 : ℂ).re; norm_num
 have hsY:LHS=ᶠ[𝓝 (2:ℂ)] RHS:=by
  filter_upwards [(iO ct cr).mem_nhds
   (show (1:ℝ)<(2:ℂ).re by norm_num)] with z hz
  exact QbR hz
 have hcw:∃ᶠ z in 𝓝[≠] (2:ℂ),LHS z=RHS z:=
  (hsY.filter_mono nh).frequently
 exact hmC.eqOn_of_preconnected_of_frequently_eq hmB hcN h2U hcw hs
private lemma Qbu (hcP:¬Ri):
 ∃ ρ:ℂ,1/2<ρ.re∧ρ.re<1∧rm ρ=0:=by
 unfold Ri at hcP
 push Not at hcP
 obtain ⟨ρ₀,hζ0,hqH,hbC,hoa⟩:=hcP
 have htO:ρ₀.re<1:=by
  by_contra hge
  push Not at hge
  exact rZ hge hζ0
 rcases lt_or_gt_of_ne hoa with hta | hlF
 ·
  set ρ:=(1:ℂ)-ρ₀ with hρ_def
  have hρ_gt:1/2<ρ.re:=by simp [hρ_def]; linarith
  have hρ_ne_neg:∀ n:ℕ,ρ≠-(n:ℂ):=by
   intro n h
   have hre:ρ.re=-(n:ℝ):=by rw [h]; simp
   have:(0:ℝ)≤n:=ca n
   linarith
  have hρ_ne1:ρ≠1:=by
   intro h
   have h0:ρ₀=0:=by rw [hρ_def] at h; linear_combination -h
   subst h0
   rw [riemannZeta_zero] at hζ0
   norm_num at hζ0
  have hfe:=riemannZeta_one_sub hρ_ne_neg hρ_ne1
  have hra:1-ρ=ρ₀:=by rw [hρ_def]; ring
  rw [hra,hζ0] at hfe
  have hkc:((2:ℂ)*(p0:ℂ))^(-ρ)≠0:=by
   rw [Ne,Complex.cpow_eq_zero_iff]
   rintro ⟨h0,_⟩
   have hpi:(p0:ℂ)≠0:=oR.mpr Real.pi_ne_zero
   exact mn (by norm_num) hpi h0
  have hnC:ga ρ≠0:=Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hmS:Complex.cos ((p0:ℂ)*ρ/2)≠0:=by
   intro hqi
   rw [Complex.cos_eq_zero_iff] at hqi
   obtain ⟨k,hk⟩:=hqi
   have hpi:(p0:ℂ)≠0:=oR.mpr Real.pi_ne_zero
   have hρ_eq:ρ=2*(k:ℂ)+1:=by
    have hmul:(p0:ℂ)*ρ=(2*(k:ℂ)+1)*(p0:ℂ):=by
     linear_combination 2*hk
    exact mul_left_cancel₀ hpi (by rw [hmul,mc])
   have hvq:(1/2:ℝ)<2*(k:ℝ)+1:=by
    have:=cn r7 hρ_eq
    simp at this
    linarith
   have hbz:1≤k:=by
    have hvm:0≤k:=by
     by_contra hlt
     push Not at hlt
     have:(k:ℝ)≤-1:=by exact_mod_cast (by omega : k≤-1)
     linarith
    by_contra hqG
    push Not at hqG
    have hk0:k=0:=by omega
    subst hk0
    simp at hρ_eq
    exact hρ_ne1 hρ_eq
   obtain ⟨m,hm⟩:∃ m:ℕ,k=(m:ℤ)+1:=⟨(k-1).toNat,by omega⟩
   apply hqH m
   have hρ₀_eq:ρ₀=1-ρ:=by rw [hρ_def]; ring
   rw [hρ₀_eq,hρ_eq,hm]
   push_cast
   ring
  have hζρ:ri ρ=0:=by
   have hah:(2*(2*(p0:ℂ))^(-ρ)*ga ρ*Complex.cos ((p0:ℂ)*ρ/2))*
    ri ρ=0:=hfe.symm
   have hjo:2*(2*(p0:ℂ))^(-ρ)*ga ρ*
    Complex.cos ((p0:ℂ)*ρ/2)≠0:=
    mn (mn (mn (by norm_num) hkc) hnC) hmS
   exact (mul_eq_zero.mp hah).resolve_left hjo
  have hρ_lt1:ρ.re<1:=by
   by_contra hge
   push Not at hge
   exact rZ hge hζρ
  have hζ1:rm ρ=0:=by
   have hcm:=rq hρ_ne1
   rw [hζρ] at hcm
   exact (mul_eq_zero.mp hcm.symm).resolve_left (inv_ne_zero (sb.mpr hρ_ne1))
  exact ⟨ρ,hρ_gt,hρ_lt1,hζ1⟩
 ·have hζ1:rm ρ₀=0:=by
   have hcm:=rq hbC
   rw [hζ0] at hcm
   exact (mul_eq_zero.mp hcm.symm).resolve_left (inv_ne_zero (sb.mpr hbC))
  exact ⟨ρ₀,hlF,htO,hζ1⟩
theorem Qdd:(∀ n>5040,(σ 1 n:ℝ)<ep eu*n*lg (lg n))→Ri:=by
 intro hbe
 by_contra hcP
 obtain ⟨ρ,hρ_gt,hρ_lt,hζ1_zero⟩:=Qbu hcP
 have hl0:An ℂ rm Set.univ:=
  da.differentiableOn.analyticOnNhd isOpen_univ
 have hd9:¬∀ᶠ z in 𝓝 ρ,rm z=0:=by
  intro hzero
  have heq:Set.EqOn rm 0 Set.univ:=
   hl0.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=(0:ℂ)))
    isPreconnected_univ (mv ρ) hzero
  have h1:=heq (mv (1:ℂ))
  simp at h1
 obtain ⟨m,h,hc3,hhA,hbj⟩:=
  ((hl0 ρ (mv ρ)).exists_eventuallyEq_pow_smul_nonzero_iff).mpr hd9
 have haQ:1≤ m:=by
  by_contra hm0
  have hq5:m=0:=by omega
  subst hq5
  have:=hbj.self_of_nhds
  simp [hζ1_zero] at this
  exact hhA this.symm
 obtain ⟨k,rfl⟩:∃ k:ℕ,m=k+1:=⟨m-1,by omega⟩
 have hρ_ne0:ρ≠0:=by intro h0; subst h0; norm_num at hρ_gt
 have hρ_ne1:ρ-1≠0:=by
  intro h1; have:ρ=1:=s3.mp h1; subst this; norm_num at hρ_lt
 have hb9:{z:ℂ | 1/2<z.re}∈𝓝 ρ:=
  (iO ct cr).mem_nhds hρ_gt
 have hg7:∀ᶠ z in 𝓝 ρ,Df ℂ h z:=
  (hc3.eventually_analyticAt).mono fun z hz=>hz.differentiableAt
 have hiM:AnalyticAt ℂ (de h) ρ:=hc3.deriv
 have hqC:∀ᶠ z in 𝓝 ρ,Df ℂ (de h) z:=
  (hiM.eventually_analyticAt).mono fun z hz=>hz.differentiableAt
 let u:ℂ→ℂ:=fun z=>((k+1:ℕ):ℂ)*h z+(z-ρ)*de h z
 have hdH:AnalyticAt ℂ u ρ:=
  (analyticAt_const.mul hc3).add ((analyticAt_id.sub analyticAt_const).mul hiM)
 have hu_ρ:u ρ=((k+1:ℕ):ℂ)*h ρ:=by simp [u]
 have hfP:de rm=ᶠ[𝓝 ρ] fun z=>(z-ρ)^k*u z:=by
  have heE:∀ᶠ z in 𝓝 ρ,rm=ᶠ[𝓝 z] fun w=>(w-ρ)^(k+1)*h w:=by
   have hit:=eventually_eventually_nhds.mpr hbj
   exact hit.mono fun z hz=>hz.mono fun w hw=>by simpa [sm] using hw
  filter_upwards [heE,hg7] with z hz hhz
  rw [hz.deriv_eq]
  have hpow:Ha (fun w:ℂ=>(w-ρ)^(k+1)) (((k+1:ℕ):ℂ)*(z-ρ)^k) z:=by
   have h1:=((aa z).sub_const ρ).pow (k+1)
   exact h1.congr_deriv (by simp)
  have hmul:Ha (fun w=>(w-ρ)^(k+1)*h w)
   (((k+1:ℕ):ℂ)*(z-ρ)^k*h z+(z-ρ)^(k+1)*de h z) z:=
   hpow.mul hhz.hasDerivAt
  rw [hmul.deriv]
  dsimp only [u]
  rw [pow_succ]
  ring
 have hko:ContinuousAt (de Qa3) ρ:=by
  let U:Set ℂ:={z:ℂ | 1/2<z.re}
  have haa:IsOpen U:=iO ct cr
  have hcf:=Qaz hbe
  have hdA:Di ℂ (de (Qi 13 Qbi)) U:=
   (hcf.analyticOnNhd haa).deriv.differentiableOn
  have hdn:Di ℂ (de Qbg) U:=
   (Qan.analyticOnNhd haa).deriv.differentiableOn
  have hez:Di ℂ Qa3 U:=by
   have hda:Di ℂ (fun z:ℂ=>(z-1)^2) U:=by fun_prop
   have haO:∀ z∈U,z≠0:=fun z hz h0=>by
    have:1/2<z.re:=hz; rw [h0] at this; norm_num at this
   have hdiv:Di ℂ (fun z:ℂ=>(z-1)^2/z) U:=
    hda.div dO haO
   have haC:Di ℂ (fun z:ℂ=>(z-1)*(1-(2:ℂ)^(1-z))) U:=
    ((db.sub (dt 1)).mul
     ((dt 1).sub
      (((dt 1).sub db).const_cpow (Oi (by norm_num))))).differentiableOn
   exact ((hda.mul (hdA.sub hdn)).sub hdiv).add haC
  exact ((hez.analyticOnNhd haa).deriv ρ hρ_gt).continuousAt
 cases k with
 | zero=>
  have hid:=Qa1 hbe hρ_gt
  have hf'_ρ:de rm ρ=h ρ:=by
   have:=hfP.self_of_nhds
   simpa [hu_ρ] using this
  rw [hζ1_zero,hf'_ρ] at hid
  simp only [zero_pow (by norm_num : 2≠0),mul_zero,zero_mul,zero_sub] at hid
  have htX:ρ*(ρ-1)*(h ρ)^2=0:=by linear_combination -hid
  have hne:ρ*(ρ-1)*(h ρ)^2≠0:=
   mn (mn hρ_ne0 hρ_ne1) (pw 2 hhA)
  exact hne htX
 | succ j=>
  have hhP:∀ᶠ z in 𝓝 ρ,Df ℂ u z:=
   (hdH.eventually_analyticAt).mono fun z hz=>hz.differentiableAt
  have hjY:ContinuousAt (de u) ρ:=hdH.deriv.continuousAt
  have hm8:de (de rm)=ᶠ[𝓝 ρ]
   fun z=>(z-ρ)^j*(((j+1:ℕ):ℂ)*u z+(z-ρ)*de u z):=by
   have hs7:=eventually_eventually_nhds.mpr hfP
   filter_upwards [hs7,hhP] with z hz huz
   have hz':de rm=ᶠ[𝓝 z] fun w=>(w-ρ)^(j+1)*u w:=hz
   rw [hz'.deriv_eq]
   have hpow:Ha (fun w:ℂ=>(w-ρ)^(j+1)) (((j+1:ℕ):ℂ)*(z-ρ)^j) z:=by
    have h1:=((aa z).sub_const ρ).pow (j+1)
    exact h1.congr_deriv (by simp)
   have hmul:Ha (fun w=>(w-ρ)^(j+1)*u w)
    (((j+1:ℕ):ℂ)*(z-ρ)^j*u z+(z-ρ)^(j+1)*de u z) z:=
    hpow.mul huz.hasDerivAt
   rw [hmul.deriv]
   rw [pow_succ]
   ring
  let A:ℂ→ℂ:=fun z=>z^2*(z-ρ)^2*(h z)^2*de Qa3 z
  let B:ℂ→ℂ:=fun z=>
   (z^2-1)*(z-ρ)*h z*u z-
    z*(z-1)*((((j+1:ℕ):ℂ)*u z+(z-ρ)*de u z)*h z-(u z)^2)
  have hoU:A=ᶠ[𝓝[≠] ρ] B:=by
   have hiu:∀ᶠ z in 𝓝 ρ,rm z=(z-ρ)^(j+2)*h z:=
    hbj.mono fun z hz=>by simpa [sm] using hz
   filter_upwards [nh hb9,
    hiu.filter_mono nh,
    hfP.filter_mono nh,
    hm8.filter_mono nh,
    sh] with z hzU hzf htF hrL hkV
   have hmE:z-ρ≠0:=sb.mpr (m5.mp hkV)
   have hgB:(z-ρ)^(2*j+2)≠0:=pw _ hmE
   have hid:=Qa1 hbe hzU
   rw [hzf,htF,hrL] at hid
   have hgz:(z-ρ)^(2*j+2)*A z=(z-ρ)^(2*j+2)*B z:=by
    dsimp only [A,B]
    have hL:(z-ρ)^(2*j+2)*(z^2*(z-ρ)^2*h z^2*de Qa3 z)=
     z^2*((z-ρ)^(j+2)*h z)^2*de Qa3 z:=by
     have:(z-ρ)^(2*j+2)*(z-ρ)^2=((z-ρ)^(j+2))^2:=by
      rw [←pow_add,←pow_mul]; congr 1; omega
     calc (z-ρ)^(2*j+2)*(z^2*(z-ρ)^2*h z^2*de Qa3 z)=z^2*(((z-ρ)^(2*j+2)*(z-ρ)^2)*h z^2)*de Qa3 z:=by ring
      _=z^2*(((z-ρ)^(j+2))^2*h z^2)*de Qa3 z:=by rw [this]
      _=z^2*((z-ρ)^(j+2)*h z)^2*de Qa3 z:=by ring
    have hR:(z-ρ)^(2*j+2)*
     ((z^2-1)*(z-ρ)*h z*u z-
      z*(z-1)*((((j+1:ℕ):ℂ)*u z+(z-ρ)*de u z)*h z-u z^2))=
     (z^2-1)*((z-ρ)^(j+2)*h z)*((z-ρ)^(j+1)*u z)-
      z*(z-1)*((z-ρ)^j*(((j+1:ℕ):ℂ)*u z+(z-ρ)*de u z)*
       ((z-ρ)^(j+2)*h z)-((z-ρ)^(j+1)*u z)^2):=by
     have hp1:(z-ρ)^(2*j+2)*(z-ρ)=(z-ρ)^(j+2)*(z-ρ)^(j+1):=by
      rw [←pow_succ,←pow_add]; congr 1; omega
     have hp2:(z-ρ)^(2*j+2)=(z-ρ)^j*(z-ρ)^(j+2):=by
      rw [←pow_add]; congr 1; omega
     have hp3:(z-ρ)^(2*j+2)=((z-ρ)^(j+1))^2:=by
      rw [←pow_mul]; congr 1; omega
     calc (z-ρ)^(2*j+2)*
           ((z^2-1)*(z-ρ)*h z*u z-
            z*(z-1)*((((j+1:ℕ):ℂ)*u z+(z-ρ)*de u z)*h z-u z^2))
      =(z^2-1)*((z-ρ)^(2*j+2)*(z-ρ))*h z*u z-
           z*(z-1)*((z-ρ)^(2*j+2)*
            ((((j+1:ℕ):ℂ)*u z+(z-ρ)*de u z)*h z)-
            (z-ρ)^(2*j+2)*u z^2):=by ring
      _=(z^2-1)*((z-ρ)^(j+2)*(z-ρ)^(j+1))*h z*u z-
           z*(z-1)*(((z-ρ)^j*(z-ρ)^(j+2))*
            ((((j+1:ℕ):ℂ)*u z+(z-ρ)*de u z)*h z)-
            ((z-ρ)^(j+1))^2*u z^2):=by rw [hp1,←hp2,←hp3]
      _=_:=by ring
    rw [hL,hR]
    exact hid
   exact mul_left_cancel₀ hgB hgz
  have hmp:ContinuousAt A ρ:=
   (((continuousAt_id.pow 2).mul ((continuousAt_id.sub continuousAt_const).pow 2)).mul
    (hc3.continuousAt.pow 2)).mul hko
  have hmQ:ContinuousAt B ρ:=
   ((((continuousAt_id.pow 2).sub continuousAt_const).mul
    (continuousAt_id.sub continuousAt_const) |>.mul hc3.continuousAt |>.mul
    hdH.continuousAt).sub
    ((continuousAt_id.mul (continuousAt_id.sub continuousAt_const)).mul
     (((continuousAt_const.mul hdH.continuousAt).add
      ((continuousAt_id.sub continuousAt_const).mul hjY)).mul hc3.continuousAt |>.sub
      (hdH.continuousAt.pow 2))))
  have ho6:Te A (𝓝[≠] ρ) (𝓝 (A ρ)):=
   hmp.tendsto.mono_left nh
  have hpV:Te B (𝓝[≠] ρ) (𝓝 (B ρ)):=
   hmQ.tendsto.mono_left nh
  have hgj:A ρ=B ρ:=td ho6 (hpV.congr' hoU.symm)
  have hoA:A ρ=0:=by simp [A]
  have hoy:B ρ=ρ*(ρ-1)*((j+2:ℕ):ℂ)*(h ρ)^2:=by
   dsimp only [B]
   rw [sub_self,hu_ρ]
   push_cast
   ring
  rw [hoA,hoy] at hgj
  have hqP:((j+2:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  have hne:ρ*(ρ-1)*((j+2:ℕ):ℂ)*(h ρ)^2≠0:=
   mn (mn (mn hρ_ne0 hρ_ne1) hqP) (pw 2 hhA)
  exact hne hgj.symm
private lemma QbG
 (hal:∀ x:ℝ,3000≤x→
  |(∫ u in (0:ℝ)..x,Qb u)-x^2/2+lg (2*p0)*x| ≤
   (3/50:ℝ)*x^((3:ℝ)/2)):
 Te (fun R:ℝ=>(Qb R-R)/(R*lg R)) aT (𝓝 0):=by
 have hbound:∀ x:ℝ,4000≤x→ |Qb x-x| ≤4*x^((3:ℝ)/4):=by
  intro x hx
  have hcY:0<x:=by linarith
  set h:ℝ:=x^((3:ℝ)/4) with hik
  have hdZ:0<h:=rf hcY _
  have hqY:(4:ℝ)≤x^((1:ℝ)/4):=by
   have htb:(4:ℝ)^(4:ℝ)≤x:=by norm_num; linarith
   have h1:=rr (by positivity) htb (by norm_num : (0 : ℝ)≤1/4)
   rw [←ru (by norm_num : (0 : ℝ)≤4)] at h1
   norm_num at h1
   exact h1
  have hnL:4*h≤x:=by
   calc 4*h≤x^((1:ℝ)/4)*x^((3:ℝ)/4):=
         ml hqY hdZ.le
    _=x^((1:ℝ)/4+3/4):=(ro hcY _ _).symm
    _=x:=by norm_num
  have hnF:3000≤x-h:=by linarith
  have hnI:3000≤x+h:=by linarith
  have hmJ:x+h≤2*x:=by linarith
  have hl4:h*h=x^((3:ℝ)/2):=by
   rw [hik,←ro hcY]
   norm_num
  have hdf:0<lg (2*p0):=
   l0 (by linarith [Real.pi_gt_three])
  have hdX:lg (2*p0)≤2:=by
   have hfi:2*p0≤ep 2:=by
    have hpi:p0<3.15:=Real.pi_lt_d2
    have he2:7<ep 2:=by
     have h1:(2.71:ℝ)<ep 1:=by linarith [en]
     have h2:ep 2=ep 1*ep 1:=by
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
     nlinarith
    linarith
   exact (l8 (by positivity)).mpr hfi
  have hh1:((2:ℝ)^((3:ℝ)/2))≤3:=by
   have hsq:((2:ℝ)^((3:ℝ)/2))^(2:ℕ)=8:=by
    rw [←rt,←ru (by norm_num : (0 : ℝ)≤2)]
    norm_num
   nlinarith [rp (by norm_num : (0 : ℝ)≤2) ((3 : ℝ)/2)]
  have hk4:(x+h)^((3:ℝ)/2)≤3*x^((3:ℝ)/2):=by
   calc (x+h)^((3:ℝ)/2)≤(2*x)^((3:ℝ)/2):=
         rr (by linarith) hmJ (by norm_num)
    _=(2:ℝ)^((3:ℝ)/2)*x^((3:ℝ)/2):=
         Real.mul_rpow (by norm_num) hcY.le
    _≤3*x^((3:ℝ)/2):=
         ml hh1 (rp hcY.le _)
  have hk9:(x-h)^((3:ℝ)/2)≤x^((3:ℝ)/2):=
   rr (by linarith) (by linarith) (by norm_num)
  have h1:=al.mp (hal x (by linarith))
  have h2:=al.mp (hal (x+h) hnI)
  have h3:=al.mp (hal (x-h) hnF)
  have huu:h*Qb x≤(∫ u in (0:ℝ)..(x+h),Qb u)-∫ u in (0:ℝ)..x,Qb u:=by
   have had:=ij
    (Qw.intervalIntegrable (μ:=Me) (a:=0) (b:=x))
    (Qw.intervalIntegrable (μ:=Me) (a:=x) (b:=x+h))
   have hao:∫ u in x..(x+h),Qb x≤∫ u in x..(x+h),Qb u:=
    i5 (by linarith) iI
     (Qw.intervalIntegrable (μ:=Me)) (fun u hu=>Qw hu.1)
   rw [i4,sm,add_sub_cancel_left] at hao
   linarith
  have huA:(∫ u in (0:ℝ)..x,Qb u)-∫ u in (0:ℝ)..(x-h),Qb u≤h*Qb x:=by
   have had:=ij
    (Qw.intervalIntegrable (μ:=Me) (a:=0) (b:=x-h))
    (Qw.intervalIntegrable (μ:=Me) (a:=x-h) (b:=x))
   have hao:∫ u in (x-h)..x,Qb u≤∫ u in (x-h)..x,Qb x:=
    i5 (by linarith) (Qw.intervalIntegrable (μ:=Me))
     iI (fun u hu=>Qw hu.2)
   rw [i4,sm,sub_sub_cancel] at hao
   linarith
  have hiK:1≤h:=by
   have h1':(1:ℝ)^((3:ℝ)/4)≤x^((3:ℝ)/4):=
    rr (by norm_num) (by linarith) (by norm_num)
   simpa [hik] using h1'
  have hup:Qb x-x≤4*h:=by
   have hmul:h*(Qb x-x)≤h*(4*h):=by
    nlinarith [h1.1,h2.2,hk4,hl4,hdf]
   exact le_of_mul_le_mul_left hmul hdZ
  have hlo:-(4*h)≤Qb x-x:=by
   have hmul:h*(-(4*h))≤h*(Qb x-x):=by
    nlinarith [h1.2,h3.1,hk9,hl4,hdX,hiK]
   exact le_of_mul_le_mul_left hmul hdZ
  exact al.mpr ⟨hlo,hup⟩
 refine s6 (a:=fun R:ℝ=>4*R^(-(1:ℝ)/4)) ?_ ?_
 ·filter_upwards [ee (4000:ℝ)] with R hR
  have hdY:0<R:=by linarith
  have hkY:1≤lg R:=by
   have he:ep 1≤R:=by linarith [el]
   exact (Real.le_log_iff_exp_le hdY).mpr he
  rw [nr,abs_div,au,ab hdY,ab (by linarith : 0<lg R)]
  have h1: |Qb R-R| /(R*lg R)≤4*R^((3:ℝ)/4)/R:=by
   calc |Qb R-R| /(R*lg R)≤(4*R^((3:ℝ)/4))/(R*lg R):=
         dd (hbound R hR) (by positivity)
    _≤(4*R^((3:ℝ)/4))/(R*1):=
         d1 (by positivity) (by positivity)
          (mf hkY hdY.le)
    _=4*R^((3:ℝ)/4)/R:=by ring
  refine h1.trans_eq ?_
  rw [mul_div_assoc,←Real.rpow_sub_one hdY.ne']
  congr 2; norm_num
 ·have h0:Te (fun R:ℝ=>R^(-(1:ℝ)/4)) aT (𝓝 0):=
   tp (by norm_num : (0 : ℝ)<1/4) |>fun h=>by
    simpa [neg_div] using h
  simpa using h0.const_mul 4
private lemma QaS {a b:ℝ} (ha:1<a) (hab:a≤b):
 ∫ u in a..b,(lg u+1)/(u^2*lg u^2)=
  1/(a*lg a)-1/(b*lg b):=by
 have hQ:∀ u∈uc a b,
  Ha (fun t:ℝ=>-(1/(t*lg t)))
   ((lg u+1)/(u^2*lg u^2)) u:=by
  intro u hu
  rw [uI hab] at hu
  have hu1:1<u:=lf ha hu.1
  have hu0:u≠0:=by linarith
  have hc6:lg u≠0:=(l0 hu1).ne'
  have hmul:Ha (fun t:ℝ=>t*lg t) (1*lg u+u*u⁻¹) u:=
   (aa u).mul (ah hu0)
  have hinv:=(hmul.inv (mn hu0 hc6)).neg
  refine hinv.congr_of_eventuallyEq (Fi fun t=>by simp [oe]) |>.congr_deriv ?_
  field_simp [hu0,hc6]
 have haq:Co (fun u:ℝ=>(lg u+1)/(u^2*lg u^2)) (uc a b):=by
  rw [uI hab]
  refine d2
   ((cu.mono fun u hu=>ng (by linarith [hu.1])).add cO)
   ((continuousOn_pow 2).mul ((cu.mono fun u hu=>ng (by linarith [hu.1])).pow 2))
   (fun u hu=>mn (pw 2 (by linarith [hu.1]))
    (pw 2 (l0 (lf ha hu.1)).ne'))
 rw [il hQ (haq.intervalIntegrable)]
 ring
private lemma Qdx {R:ℝ} (hR:2≤R):
 Qm R-Qm 2=
  Qb R/(R*lg R)-Qb 2/(2*lg 2)+
   ∫ u in (2:ℝ)..R,Qb u*((lg u+1)/(u^2*lg u^2)):=by
 set N:ℕ:=⌊R⌋₊ with hi0
 have hN2:2≤N:=Nat.le_floor hR
 have hNR:(N:ℝ)≤R:=fl (by linarith)
 have hrV:R<(N:ℝ)+1:=la R
 have hb4:∀ a b:ℝ,2≤a→a≤b→
  It (fun u:ℝ=>Qb u*((lg u+1)/(u^2*lg u^2))) Me a b:=by
  intro a b ha hab
  have haq:Co (fun u:ℝ=>(lg u+1)/(u^2*lg u^2)) (uc a b):=by
   rw [uI hab]
   refine d2
    ((cu.mono fun u hu=>ng (by linarith [hu.1])).add cO)
    ((continuousOn_pow 2).mul ((cu.mono fun u hu=>ng (by linarith [hu.1])).pow 2))
    (fun u hu=>mn (pw 2 (by linarith [hu.1]))
     (pw 2 (l0 (by linarith [hu.1])).ne'))
  exact Qw.intervalIntegrable.mul_continuousOn haq
 have hbw:∀ k:ℕ,2≤k→
  ∫ u in (k:ℝ)..((k+1:ℕ):ℝ),
   Qb u*((lg u+1)/(u^2*lg u^2))=
  Qb (k:ℝ)*(1/((k:ℝ)*lg k)-1/(((k+1:ℕ):ℝ)*lg ((k+1:ℕ):ℝ))):=by
  intro k hk
  have heY:(k:ℝ)≤((k+1:ℕ):ℝ):=by exact_mod_cast Nat.le_succ k
  have hak:∫ u in (k:ℝ)..((k+1:ℕ):ℝ),
   Qb u*((lg u+1)/(u^2*lg u^2))=
   ∫ u in (k:ℝ)..((k+1:ℕ):ℝ),
    Qb (k:ℝ)*((lg u+1)/(u^2*lg u^2)):=by
   refine i9 ?_
   have hne:∀ᵐ u ∂Me,u≠((k+1:ℕ):ℝ):=by
    simp [ae_iff]
   filter_upwards [hne] with u hu haf
   rw [uo heY] at haf
   have hfl:⌊u⌋₊=k:=by
    rw [Nat.floor_eq_iff (by linarith [haf.1,(by exact_mod_cast hk : (2 : ℝ)≤k)])]
    refine ⟨haf.1.le,?_⟩
    push_cast at haf hu
    exact lt_of_le_of_ne haf.2 hu
   simp only [Qb,hfl,fa]
  rw [hak,i1,
   QaS (by exact_mod_cast (by omega : 1<k)) heY]
 have hcA:∫ u in (N:ℝ)..R,
  Qb u*((lg u+1)/(u^2*lg u^2))=
  Qb (N:ℝ)*(1/((N:ℝ)*lg N)-1/(R*lg R)):=by
  have hak:∫ u in (N:ℝ)..R,
   Qb u*((lg u+1)/(u^2*lg u^2))=
   ∫ u in (N:ℝ)..R,
    Qb (N:ℝ)*((lg u+1)/(u^2*lg u^2)):=by
   refine i9 ?_
   filter_upwards with u haf
   rw [uo hNR] at haf
   have hfl:⌊u⌋₊=N:=by
    rw [Nat.floor_eq_iff (by linarith [haf.1,(by exact_mod_cast hN2 : (2 : ℝ)≤N)])]
    exact ⟨haf.1.le,lt_of_le_of_lt haf.2 hrV⟩
   simp only [Qb,hfl,fa]
  rw [hak,i1,
   QaS (by exact_mod_cast (by omega : 1<N)) hNR]
 have hhW:∫ u in (2:ℝ)..R,
  Qb u*((lg u+1)/(u^2*lg u^2))=
  (∑ k∈Ico 2 N,∫ u in (k:ℝ)..((k+1:ℕ):ℝ),
   Qb u*((lg u+1)/(u^2*lg u^2)))+
  ∫ u in (N:ℝ)..R,Qb u*((lg u+1)/(u^2*lg u^2)):=by
  have h1:=ij
   (hb4 2 N (by norm_num) (by exact_mod_cast hN2))
   (hb4 N R (by exact_mod_cast hN2) hNR)
  rw [←h1]
  congr 1
  have hsum:∀ n:ℕ,2≤n→∫ u in (2:ℝ)..(n:ℝ),
   Qb u*((lg u+1)/(u^2*lg u^2))=
   ∑ k∈Ico 2 n,∫ u in (k:ℝ)..((k+1:ℕ):ℝ),
    Qb u*((lg u+1)/(u^2*lg u^2)):=by
   intro n hn
   induction n,hn using Nat.le_induction with
   | base=>simp
   | succ m hm ih=>
    rw [Finset.sum_Ico_succ_top hm,←ih]
    exact (ij
     (hb4 2 m (by norm_num) (by exact_mod_cast hm))
     (hb4 m (m+1:ℕ) (by exact_mod_cast hm) (by exact_mod_cast Nat.le_succ m))).symm
  exact hsum N hN2
 rw [hhW,hcA]
 have hiI:∑ k∈Ico 2 N,
  ∫ u in (k:ℝ)..((k+1:ℕ):ℝ),
   Qb u*((lg u+1)/(u^2*lg u^2))=
  ∑ k∈Ico 2 N,
   Qb (k:ℝ)*(1/((k:ℝ)*lg k)-1/(((k+1:ℕ):ℝ)*lg ((k+1:ℕ):ℝ))):=
  su rfl fun k hk=>hbw k (Finset.mem_Ico.mp hk).1
 rw [hiI]
 have hno:Qb R=Qb (N:ℝ):=by
  simp only [Qb,hi0,fa]
 have hau:∀ n:ℕ,2≤n→(∑ k∈Ico 2 n,
  Qb (k:ℝ)*(1/((k:ℝ)*lg k)-1/(((k+1:ℕ):ℝ)*lg ((k+1:ℕ):ℝ))))=
  Qb (2:ℝ)/(2*lg 2)-Qb (n:ℝ)/((n:ℝ)*lg n)+
   ∑ k∈Ico 2 n,Λ (k+1)/(((k+1:ℕ):ℝ)*lg ((k+1:ℕ):ℝ)):=by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base=>simp
  | succ m hm ih=>
   rw [Finset.sum_Ico_succ_top hm,Finset.sum_Ico_succ_top hm,ih]
   have haj:Qb ((m+1:ℕ):ℝ)-Qb (m:ℝ)=Λ (m+1):=by
    simp only [Qb,fa]
    have hcX:Ic 1 (m+1)=insert (m+1) (Ic 1 m):=by
     ext j; simp only [mI,mi]; omega
    rw [hcX,s7 (by simp only [mI]; omega)]
    ring
   have h1:Qb ((m+1:ℕ):ℝ)=Qb (m:ℝ)+Λ (m+1):=by linarith
   rw [h1]
   ring
 rw [hau N hN2,hno]
 have hfD:Qm R-Qm 2=
  ∑ k∈Ico 2 N,Λ (k+1)/(((k+1:ℕ):ℝ)*lg ((k+1:ℕ):ℝ)):=by
  have hS2:Qm 2=∑ n∈Ic 1 2,Λ n/((n:ℝ)*lg n):=by
   simp [Qm]
  have hSR:Qm R=∑ n∈Ic 1 N,Λ n/((n:ℝ)*lg n):=by
   simp [Qm,hi0]
  rw [hSR,hS2]
  have hbf:Disjoint (Ic 1 2) (Ic 3 N):=by
   rw [Finset.disjoint_left]; intro j hj1 hj2
   simp only [mI] at hj1 hj2; omega
  have haG:Ic 1 N=Ic 1 2∪Ic 3 N:=by
   ext j; simp only [mI,Finset.mem_union]; omega
  rw [haG,Finset.sum_union hbf,add_sub_cancel_left]
  refine Finset.sum_bij (fun n _=>n-1) ?_ ?_ ?_ ?_
  ·intro n hn; simp only [mI,Finset.mem_Ico] at hn ⊢; omega
  ·intro n₁ hn₁ n₂ hn₂ heq; simp only [mI] at hn₁ hn₂; omega
  ·intro k hk; refine ⟨k+1,?_,by omega⟩
   simp only [Finset.mem_Ico,mI] at hk ⊢; omega
  ·intro n hn
   simp only [mI] at hn
   have hne:n-1+1=n:=by omega
   simp [hne]
 rw [hfD]
 ring
private lemma Qb7 {R:ℝ} (hR:2≤R):
 lg (lg R)-lg (lg 2)=
  1/lg R-1/lg 2+
   ∫ u in (2:ℝ)..R,(lg u+1)/(u*lg u^2):=by
 have hQ:∀ u∈uc (2:ℝ) R,
  Ha (fun t:ℝ=>lg (lg t)-1/lg t)
   ((lg u+1)/(u*lg u^2)) u:=by
  intro u hu
  rw [uI hR] at hu
  have hu1:1<u:=by linarith [hu.1]
  have hu0:u≠0:=by linarith
  have hc6:lg u≠0:=(l0 hu1).ne'
  have h1:Ha (fun t:ℝ=>lg (lg t)) (u⁻¹/lg u) u:=by
   have:=(ah hc6).comp u (ah hu0)
   exact this.congr_deriv (by ring)
  have h2:Ha (fun t:ℝ=>1/lg t) (-(u⁻¹/lg u^2)) u:=by
   have:=(ah hu0).inv hc6
   exact (this.congr_of_eventuallyEq (Fi fun t=>by simp [oe])).congr_deriv (by ring)
  refine (h1.sub h2).congr_deriv ?_
  field_simp [hu0,hc6]
  ring
 have haq:Co (fun u:ℝ=>(lg u+1)/(u*lg u^2)) (uc 2 R):=by
  rw [uI hR]
  refine d2
   ((cu.mono fun u hu=>ng (by linarith [hu.1])).add cO)
   (c0.mul ((cu.mono fun u hu=>ng (by linarith [hu.1])).pow 2))
   (fun u hu=>mn (by linarith [hu.1]) (pw 2 (l0 (by linarith [hu.1])).ne'))
 rw [il hQ haq.intervalIntegrable]
 ring
private lemma QbW
 {c:ℝ} (hc:Te (fun R:ℝ=>Qm R-lg (lg R)) aT (𝓝 c)):
 c=eu:=by
 by_contra hne
 set ε:ℝ:= |c-eu| /2 with hε_def
 have hε_pos:0<ε:=by positivity
 rw [ta] at hc
 obtain ⟨M₀,hM₀⟩:=hc (ε/2) (by linarith)
 set M:ℝ:=max M₀ 2 with huR
 have hM2:2≤M:=le_max_right _ _
 have hM1:1<M:=by linarith
 have hlm:∀ x:ℝ,M≤x→ |Qm x-lg (lg x)-c| ≤ε/2:=by
  intro x hx
  have hlt:=hM₀ x (lr (le_max_left _ _) hx)
  rw [Real.dist_eq] at hlt
  exact hlt.le
 let g:ℝ→ℝ:=fun x=>Qm x-lg (lg x)-c
 have hqo:In g (ic 1 M):=by
  have haT:In (fun x:ℝ=>g x*x^(-(2:ℝ))) (ic 1 M):=by
   have hS:In (fun x:ℝ=>Qm x*x^(-(2:ℝ))) (ic 1 M):=
    (QD (by norm_num : (1 : ℝ)<2)).mono_set Iu
   have hL:In (fun x:ℝ=>(lg (lg x)+eu)*x^(-(2:ℝ))) (ic 1 M):=
    (Qv (by norm_num : (1 : ℝ)<2)).mono_set Iu
   have hC:In (fun x:ℝ=>(eu-c)*x^(-(2:ℝ))) (ic 1 M):=
    ((ir (by norm_num : -(2 : ℝ)< -1) (by norm_num : (0 : ℝ)<1)).mono_set
     Iu).const_mul (eu-c)
   refine ((hS.sub hL).add hC).congr_fun (fun x _=>?_) ma
   dsimp only [Pi.add_apply,Pi.sub_apply,g]
   ring
  have har:AE g (Me.restrict (ic 1 M)):=by
   have hmul:=haT.aestronglyMeasurable.mul
    ((Qg (by norm_num : (0 : ℝ)≤1) 2).mono_measure
     (Measure.restrict_mono Iu le_rfl))
   refine hmul.congr ?_
   filter_upwards [ar ma] with x hx
   have hx0:0<x:=by linarith [hx.1]
   dsimp only [Pi.mul_apply]
   rw [m1,←ro hx0,n2,rz,m0]
  refine (haT.norm.const_mul (M^2)).mono' har ?_
  filter_upwards [ar ma] with x hx
  have hx0:0<x:=by linarith [hx.1]
  rw [nr,nr,au,ab (rf hx0 _),
   rn hx0.le,Real.rpow_two]
  have h1:(1:ℝ)≤M^2*(x^2)⁻¹:=by
   rw [←dq,one_le_div (by positivity)]
   nlinarith [hx.2]
  calc |g x| =1* |g x| :=(om _).symm
   _≤(M^2*(x^2)⁻¹)* |g x| :=ml h1 (ao _)
   _=M^2*(|g x| *(x^2)⁻¹):=by ring
 set C_M:ℝ:=∫ x in ic (1:ℝ) M, |g x| with huI
 have hqw:0≤C_M:=integral_nonneg fun _=>ao _
 have hcc:ContinuousAt (fun t:ℝ=>lg (rm (t:ℂ)).re) 1:=by
  have h1:ContinuousAt (fun t:ℝ=>(rm (t:ℂ)).re) 1:=
   cr.continuousAt.comp
    (da.continuous.continuousAt.comp cf.continuousAt)
  have hco:(rm ((1:ℝ):ℂ)).re=1:=by simp
  exact (Real.continuousAt_log (by rw [hco]; norm_num)).comp h1
 have hgI:Te (fun t:ℝ=>lg (rm (t:ℂ)).re) (𝓝 (1:ℝ)) (𝓝 0):=by
  have hco:lg (rm ((1:ℝ):ℂ)).re=0:=by simp
  simpa [hco] using hcc.tendsto
 rw [Metric.tendsto_nhds_nhds] at hgI
 obtain ⟨δ,hδ_pos,hδ⟩:=hgI (ε/4) (by linarith)
 set t:ℝ:=1+min (δ/2) (min 1 (ε/(4*(C_M+1)))) with hfs
 have ht1:1<t:=by
  have hsF:0< min (δ/2) (min 1 (ε/(4*(C_M+1)))):=
   lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  linarith
 have haE:0<t-1:=by linarith
 have hmH: |t-1| <δ:=by
  rw [ab haE]
  have:t-1≤δ/2:=by linarith [min_le_left (δ/2) (min 1 (ε/(4*(C_M+1))))]
  linarith
 have hsV: |lg (rm (t:ℂ)).re| <ε/4:=by
  have h:=hδ (by simpa [Real.dist_eq] using hmH)
  simpa [Real.dist_eq] using h
 have huO:(t-1)*C_M<ε/4:=by
  have hle:t-1≤ε/(4*(C_M+1)):=by
   have h1:=min_le_right (δ/2) (min 1 (ε/(4*(C_M+1))))
   have h2:=min_le_right 1 (ε/(4*(C_M+1)))
   linarith
  calc (t-1)*C_M≤(ε/(4*(C_M+1)))*C_M:=ml hle hqw
   _<(ε/(4*(C_M+1)))*(C_M+1):=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
   _=ε/4:=by field_simp
 have hqd:∫ x in Io (1:ℝ),Qm x*x^(-t)=
  lg (ri (t:ℂ)).re/(t-1):=by
  have h1:=cn r7 (QbQ ht1)
  simp only [oa] at h1
  rw [←h1]
  unfold Qi
  have hak:∫ x in Io (1:ℝ),(Qm x:ℂ)*(x:ℂ)^(-(t:ℂ))=
   ((∫ x in Io (1:ℝ),Qm x*x^(-t):ℝ):ℂ):=by
   have h1':∫ x in Io (1:ℝ),((Qm x*x^(-t):ℝ):ℂ)=
    ((∫ x in Io (1:ℝ),Qm x*x^(-t):ℝ):ℂ):=integral_ofReal
   rw [←h1']
   refine se me fun x hx=>?_
   have hx0:0≤x:=by linarith [mo.mp hx]
   rw [←og,←oc hx0,ou]
  rw [hak,oa]
 have hoL:=QaT ht1
 have hpH:(t-1)*∫ x in Io (1:ℝ),
  (Qm x-lg (lg x)-eu)*x^(-t)=
  lg (rm (t:ℂ)).re:=by
  have hE:=ib (QD ht1) (Qv ht1)
  have heq:∫ x in Io (1:ℝ),
   (Qm x-lg (lg x)-eu)*x^(-t)=
   (∫ x in Io (1:ℝ),Qm x*x^(-t))-
   ∫ x in Io (1:ℝ),(lg (lg x)+eu)*x^(-t):=by
   rw [←hE]
   refine se me fun x _=>by ring
  rw [heq,hqd,hoL]
  have hζ1_re:(rm (t:ℂ)).re=(t-1)*(ri (t:ℂ)).re:=by
   have hmul:=rq (show (t:ℂ)≠1 by exact_mod_cast ht1.ne')
   have hbZ:(t:ℂ)-1≠0:=sb.mpr (by exact_mod_cast ht1.ne')
   have hsS:rm (t:ℂ)=((t:ℂ)-1)*ri (t:ℂ):=by
    rw [hmul,←m1,mul_inv_cancel₀ hbZ,om]
   rw [hsS,Complex.mul_re,s4,oa,o1,
    Complex.sub_im,o2,Complex.one_im,Qat]
   ring
  have hζ1_pos:0<(rm (t:ℂ)).re:=Qac (by linarith)
  have hζ_pos:0<(ri (t:ℂ)).re:=by nlinarith
  rw [hζ1_re,l5 haE.ne' hζ_pos.ne']
  field_simp [haE.ne']
  ring
 have hdI:In (fun x:ℝ=>(c-eu)*x^(-t)) (Io 1):=
  (ir (by linarith : -t< -1) (by norm_num : (0 : ℝ)<1)).const_mul _
 have hbO:In (fun x:ℝ=>g x*x^(-t)) (Io 1):=by
  have hF:=(QD ht1).sub (Qv ht1)
  refine (hF.sub hdI).congr_fun (fun x _=>?_) me
  dsimp only [Pi.sub_apply,g]
  ring
 have hdt:∫ x in Io (1:ℝ),
  (Qm x-lg (lg x)-eu)*x^(-t)=
  (∫ x in Io (1:ℝ),g x*x^(-t))+
  ∫ x in Io (1:ℝ),(c-eu)*x^(-t):=by
  rw [←integral_add hbO hdI]
  refine se me fun x _=>by dsimp only [g]; ring
 have hg5:(t-1)*∫ x in Io (1:ℝ),(c-eu)*x^(-t)=
  c-eu:=by
  rw [ig,integral_Ioi_rpow_of_lt (by linarith : -t< -1) (by norm_num : (0 : ℝ)<1)]
  rw [Real.one_rpow]
  have h1t:(1:ℝ)-t≠0:=by linarith
  have htx:-t+1≠0:=by linarith
  field_simp [haE.ne',h1t,htx]
  ring
 have hk3:∫ x in Io (1:ℝ),g x*x^(-t)=
  (∫ x in ic (1:ℝ) M,g x*x^(-t))+∫ x in Io M,g x*x^(-t):=by
  rw [←Set.Ioc_union_Ioi_eq_Ioi hM1.le,
   setIntegral_union Set.Ioc_disjoint_Ioi_same me
    (hbO.mono_set Iu) (hbO.mono_set (Ii hM1.le))]
 have hjr: |∫ x in ic (1:ℝ) M,g x*x^(-t)| ≤C_M:=by
  calc |∫ x in ic (1:ℝ) M,g x*x^(-t)|≤∫ x in ic (1:ℝ) M, |g x*x^(-t)| :=by
        rw [←nr]
        exact (ni _).trans_eq
         (se ma fun _ _=>nr _)
   _≤∫ x in ic (1:ℝ) M, |g x| :=by
        refine sI (hbO.mono_set Iu).norm hqo.norm
         ma fun x hx=>?_
        have hx1:1≤x:=hx.1.le
        have hat:x^(-t)≤1:=r9 hx1 (by linarith)
        rw [au,ab (rf (by linarith) _)]
        nlinarith [ao (g x)]
 have hiC:(t-1)* |∫ x in Io M,g x*x^(-t)| ≤ε/2:=by
  have hdu:In (fun x:ℝ=>(ε/2)*x^(-t)) (Io M):=
   (ir (by linarith : -t< -1) (by linarith : (0 : ℝ)<M)).const_mul _
  have h1: |∫ x in Io M,g x*x^(-t)| ≤∫ x in Io M,(ε/2)*x^(-t):=by
   calc |∫ x in Io M,g x*x^(-t)|≤∫ x in Io M, |g x*x^(-t)| :=by
         rw [←nr]
         exact (ni _).trans_eq
          (se me fun _ _=>nr _)
    _≤∫ x in Io M,(ε/2)*x^(-t):=by
         refine sI (hbO.mono_set (Ii hM1.le)).norm hdu
          me fun x hx=>?_
         rw [au,ab (rf (by linarith [mo.mp hx]) _)]
         exact ml (hlm x (mo.mp hx).le)
          (rp (by linarith [mo.mp hx]) _)
  rw [ig,integral_Ioi_rpow_of_lt (by linarith : -t< -1) (by linarith : (0 : ℝ)<M)] at h1
  have hq8:M^(-t+1)≤1:=r9 hM1.le (by linarith)
  have h2:(t-1)*((ε/2)*(-M^(-t+1)/(-t+1)))=(ε/2)*M^(-t+1):=by
   have hsL:-t+1≠0:=by linarith
   field_simp [hsL]
   ring
  calc (t-1)* |∫ x in Io M,g x*x^(-t)|≤(t-1)*((ε/2)*(-M^(-t+1)/(-t+1))):=
        mf h1 haE.le
   _=(ε/2)*M^(-t+1):=h2
   _≤(ε/2)*1:=mf hq8 (by positivity)
   _=ε/2:=m0 _
 have heX:c-eu=
  lg (rm (t:ℂ)).re-(t-1)*∫ x in Io (1:ℝ),g x*x^(-t):=by
  rw [hdt,mul_add,hg5] at hpH
  linarith
 have hiL: |c-eu| <ε:=by
  rw [heX]
  have ha4: |lg (rm (t:ℂ)).re-(t-1)*∫ x in Io (1:ℝ),g x*x^(-t)| ≤
   |lg (rm (t:ℂ)).re| +(t-1)* |∫ x in Io (1:ℝ),g x*x^(-t)| :=by
   have h1:=abs_sub (lg (rm (t:ℂ)).re)
    ((t-1)*∫ x in Io (1:ℝ),g x*x^(-t))
   rw [au,ab haE] at h1
   exact h1
  have hlK: |∫ x in Io (1:ℝ),g x*x^(-t)| ≤
   |∫ x in ic (1:ℝ) M,g x*x^(-t)| + |∫ x in Io M,g x*x^(-t)| :=by
   rw [hk3]
   exact abs_add_le _ _
  have hqJ:(t-1)* |∫ x in Io (1:ℝ),g x*x^(-t)| ≤(t-1)*C_M+ε/2:=by
   calc (t-1)* |∫ x in Io (1:ℝ),g x*x^(-t)|≤(t-1)*(|∫ x in ic (1:ℝ) M,g x*x^(-t)| + |∫ x in Io M,g x*x^(-t)|):=
         mf hlK haE.le
    _=(t-1)* |∫ x in ic (1:ℝ) M,g x*x^(-t)| +
         (t-1)* |∫ x in Io M,g x*x^(-t)| :=mul_add _ _ _
    _≤(t-1)*C_M+ε/2:=add_le_add (mf hjr haE.le) hiC
  linarith
 linarith [hε_def]
theorem QcM
 (hal:∀ x:ℝ,3000≤x→
  |(∫ u in (0:ℝ)..x,Qb u)-x^2/2+lg (2*p0)*x| ≤
   (3/50:ℝ)*x^((3:ℝ)/2))
 (hint:∀ x:ℝ,1≤x→In (fun u=>(Qb u-u)/u^2) (Io x)):
 Te (fun R:ℝ=>Qm R-lg (lg R)) aT
  (𝓝 eu):=by
 have hbA:0<lg 2:=l0 (by norm_num)
 let K:ℝ→ℝ:=fun u=>(lg u+1)/lg u^2
 have hmc:Co K (Io (2:ℝ)):=by
  refine d2
   ((cu.mono fun u hu=>ng (by linarith [mo.mp hu])).add cO)
   ((cu.mono fun u hu=>ng (by linarith [mo.mp hu])).pow 2)
   (fun u hu=>pw 2 (l0 (by linarith [mo.mp hu])).ne')
 have hiB:In (fun u:ℝ=>((Qb u-u)/u^2)*K u) (Io 2):=by
  have haT:=(hint 2 (by norm_num)).norm.const_mul ((lg 2+1)/lg 2^2)
  have har:AE (fun u:ℝ=>((Qb u-u)/u^2)*K u)
   (Me.restrict (Io 2)):=
   (hint 2 (by norm_num)).aestronglyMeasurable.mul (hmc.aestronglyMeasurable me)
  refine haT.mono' har ?_
  filter_upwards [ar me] with u hu
  have hu2:2<u:=hu
  have hlu:lg 2≤lg u:=ll (by norm_num) hu2.le
  have hmj:0<lg u:=lf hbA hlu
  have hqM:0≤K u:=dn (by linarith) (sq_nonneg _)
  have hrU:K u≤(lg 2+1)/lg 2^2:=by
   have h1:1/lg u≤1/lg 2:=od hbA hlu
   have h2:1/lg u^2≤1/lg 2^2:=
    od (sq_pos_of_pos hbA) (sq_le_sq' (by linarith) hlu)
   have hKu:K u=1/lg u+1/lg u^2:=by
    dsimp only [K]; field_simp [hmj.ne']
   have hK2:(lg 2+1)/lg 2^2=1/lg 2+1/lg 2^2:=by
    field_simp [hbA.ne']
   linarith
  rw [nr,au,af hqM,mc]
  exact ml hrU (ao _)
 have hcF:Te
  (fun R:ℝ=>∫ u in (2:ℝ)..R,((Qb u-u)/u^2)*K u) aT
  (𝓝 (∫ u in Io (2:ℝ),((Qb u-u)/u^2)*K u)):=
  i7 2 hiB tendsto_id
 set C₂:ℝ:=Qm 2-lg (lg 2)-(Qb 2-2)/(2*lg 2)
 set c:ℝ:=C₂+∫ u in Io (2:ℝ),((Qb u-u)/u^2)*K u
 have hpu:∀ᶠ R:ℝ in aT,
  Qm R-lg (lg R)=
   C₂+(∫ u in (2:ℝ)..R,((Qb u-u)/u^2)*K u)+
    (Qb R-R)/(R*lg R):=by
  filter_upwards [ee (2:ℝ)] with R hR
  have hA:=Qdx hR
  have hL:=Qb7 hR
  have hbm:It (fun u:ℝ=>Qb u*((lg u+1)/(u^2*lg u^2))) Me 2 R:=by
   have haq:Co (fun u:ℝ=>(lg u+1)/(u^2*lg u^2)) (uc 2 R):=by
    rw [uI hR]
    refine d2
     ((cu.mono fun u hu=>ng (by linarith [hu.1])).add cO)
     ((continuousOn_pow 2).mul ((cu.mono fun u hu=>ng (by linarith [hu.1])).pow 2))
     (fun u hu=>mn (pw 2 (by linarith [hu.1]))
      (pw 2 (l0 (by linarith [hu.1])).ne'))
   exact Qw.intervalIntegrable.mul_continuousOn haq
  have ha9:It (fun u:ℝ=>(lg u+1)/(u*lg u^2)) Me 2 R:=by
   have haq:Co (fun u:ℝ=>(lg u+1)/(u*lg u^2)) (uc 2 R):=by
    rw [uI hR]
    refine d2
     ((cu.mono fun u hu=>ng (by linarith [hu.1])).add cO)
     (c0.mul ((cu.mono fun u hu=>ng (by linarith [hu.1])).pow 2))
     (fun u hu=>mn (by linarith [hu.1]) (pw 2 (l0 (by linarith [hu.1])).ne'))
   exact haq.intervalIntegrable
  have htY:(∫ u in (2:ℝ)..R,Qb u*((lg u+1)/(u^2*lg u^2)))-
   (∫ u in (2:ℝ)..R,(lg u+1)/(u*lg u^2))=
   ∫ u in (2:ℝ)..R,((Qb u-u)/u^2)*K u:=by
   rw [←i6 hbm ha9]
   refine i0 fun u hu=>?_
   rw [uI hR] at hu
   have hu0:u≠0:=by linarith [hu.1]
   dsimp only [K]
   field_simp [hu0]
  have hR0:R≠0:=by linarith
  have hon:lg R≠0:=(l0 (by linarith)).ne'
  have huY:Qb R/(R*lg R)-1/lg R=(Qb R-R)/(R*lg R):=by
   field_simp [hR0,hon]
  have huT:Qb 2/(2*lg 2)-1/lg 2=(Qb 2-2)/(2*lg 2):=by
   field_simp [hbA.ne']
  dsimp only [C₂]
  linarith
 have hgA:Te (fun R:ℝ=>Qm R-lg (lg R)) aT (𝓝 c):=by
  have h1:=((te (x:=C₂)).add hcF).add (QbG hal)
  rw [add_zero] at h1
  exact h1.congr' (hpu.mono fun R hR=>hR.symm)
 have hgS:c=eu:=QbW hgA
 rwa [hgS] at hgA
end OMA.RobinConverse
namespace OMA.RobinCA
open Real MeasureTheory Filter Topology ArithmeticFunction Finset
open scoped BigOperators ArithmeticFunction.sigma
private def QJ (f:ℕ→Bool):ℕ→ℕ→Bool
 | 0,lo=>f lo
 | d+1,lo=>QJ f d lo && QJ f d (lo+2^d)
private lemma QI (f:ℕ→Bool):
 ∀ d lo,QJ f d lo=true→∀ k<2^d,f (lo+k)=true:=by
 intro d
 induction d with
 | zero=>
  intro lo h k hk
  have hk0:k=0:=by omega
  subst hk0
  simpa [QJ] using h
 | succ d ih=>
  intro lo h k hk
  simp only [QJ,Bo] at h
  by_cases hlt:k<2^d
  ·exact ih lo h.1 k hlt
  ·have hk':k-2^d<2^d:=by rw [pow_succ'] at hk; omega
   have hfB:=ih (lo+2^d) h.2 (k-2^d) hk'
   have heq:lo+2^d+(k-2^d)=lo+k:=by omega
   rwa [heq] at hfB
private def QG (f:ℕ→ℕ):ℕ→ℕ→ℕ
 | 0,lo=>f lo
 | d+1,lo=>QG f d lo+QG f d (lo+2^d)
private lemma QcT (f:ℕ→ℕ):
 ∀ d lo,QG f d lo=∑ k∈ra (2^d),f (lo+k):=by
 intro d
 induction d with
 | zero=>intro lo; simp [QG]
 | succ d ih=>
  intro lo
  simp only [QG,ih,pow_succ,mul_two,Finset.sum_range_add]
  congr 1
  refine su rfl fun k _=>?_
  rw [Nat.add_assoc]
private lemma Qbp {u:ℝ} (hu0:-1<u) (hu1:u<1):
 Ha (fun t=>lg ((1+t)/(1-t))) (2/(1-u^2)) u:=by
 have h1:0<1+u:=by linarith
 have h2:0<1-u:=by linarith
 have h12:1-u^2≠0:=by nlinarith
 have hd1:Ha (fun t=>lg (1+t)) (1/(1+u)) u:=by
  simpa [oe] using ((aa u).const_add 1).log h1.ne'
 have hd2:Ha (fun t=>lg (1-t)) (-1/(1-u)) u:=by
  simpa [dq] using ((aa u).const_sub 1).log h2.ne'
 have hE:=hd1.sub hd2
 have heq:(fun t=>lg ((1+t)/(1-t)))=ᶠ[𝓝 u]
  (fun t=>lg (1+t)-lg (1-t)):=by
  filter_upwards [Ioo_mem_nhds hu0 hu1] with t ht
  exact ld (by linarith [ht.1]) (by linarith [ht.2])
 refine (hE.congr_of_eventuallyEq heq).congr_deriv ?_
 have hbC:1+u≠0:=h1.ne'
 have hfg:1-u≠0:=h2.ne'
 field_simp
 ring
private lemma Qdy (m:ℕ) {u:ℝ} (hu0:0≤u) (hu1:u<1):
 2*(∑ k∈ra m,u^(2*k+1)/(2*k+1:ℝ))≤
  lg ((1+u)/(1-u)):=by
 let g:ℝ→ℝ:=fun t=>
  lg ((1+t)/(1-t))-2*∑ k∈ra m,t^(2*k+1)/(2*k+1:ℝ)
 have hQ:∀ t∈Set.Ico (0:ℝ) 1,
  Ha g (2*t^(2*m)/(1-t^2)) t:=by
  intro t ht
  have h1:=Qbp (by linarith [ht.1]) ht.2
  have hsum:Ha (fun x=>∑ k∈ra m,x^(2*k+1)/(2*k+1:ℝ))
   (∑ k∈ra m,t^(2*k)) t:=by
   have haB:∀ k∈ra m,
    Ha (fun x:ℝ=>x^(2*k+1)/(2*k+1:ℝ)) (t^(2*k)) t:=by
    intro k _
    have hJ:(2*k+1:ℝ)≠0:=by positivity
    simpa [hJ] using ((aj (2*k+1) t).div_const (2*k+1:ℝ))
   exact HasDerivAt.fun_sum haB
  refine (h1.sub (hsum.const_mul 2)).congr_deriv ?_
  have hgX:1-t^2≠0:=by nlinarith [ht.1,ht.2]
  have haY:(∑ k∈ra m,(t^2)^k)*(1-t^2)=1-(t^2)^m:=by
   simpa using geom_sum_mul_neg (t^2) m
  have hpow:∀ k:ℕ,t^(2*k)=(t^2)^k:=fun k=>pow_mul t 2 k
  simp_rw [hpow]
  field_simp
  linarith [haY,pow_mul t 2 m]
 have hao:MonotoneOn g (Set.Ico (0:ℝ) 1):=by
  apply mO (convex_Ico 0 1)
  ·exact fun t ht=>(hQ t ht).continuousAt.continuousWithinAt
  ·exact fun t ht=>(hQ t (iu ht)).differentiableAt.differentiableWithinAt
  ·intro t ht
   have ht':=iu ht
   rw [(hQ t ht').deriv]
   have haN:0<1-t^2:=by nlinarith [ht'.1,ht'.2]
   have ht0:0≤t:=ht'.1
   positivity
 have h0:g 0=0:=by simp [g]
 have hle:=hao (Set.left_mem_Ico.mpr zero_lt_one) ⟨hu0,hu1⟩ hu0
 rw [h0] at hle
 linarith
private lemma Qde (m:ℕ) {u:ℝ} (hu0:0≤u) (hu1:u<1):
 lg ((1+u)/(1-u))≤
  2*(∑ k∈ra m,u^(2*k+1)/(2*k+1:ℝ))+
  2*u^(2*m+1)/((2*m+1:ℝ)*(1-u^2)):=by
 let h:ℝ→ℝ:=fun t=>
  2*(∑ k∈ra m,t^(2*k+1)/(2*k+1:ℝ))+
  2*t^(2*m+1)/((2*m+1:ℝ)*(1-t^2))-
  lg ((1+t)/(1-t))
 have hQ:∀ t∈Set.Ico (0:ℝ) 1,
  Ha h (4*t^(2*m+2)/((2*m+1:ℝ)*(1-t^2)^2)) t:=by
  intro t ht
  have h1:=Qbp (by linarith [ht.1]) ht.2
  have hsum:Ha (fun x=>∑ k∈ra m,x^(2*k+1)/(2*k+1:ℝ))
   (∑ k∈ra m,t^(2*k)) t:=by
   have haB:∀ k∈ra m,
    Ha (fun x:ℝ=>x^(2*k+1)/(2*k+1:ℝ)) (t^(2*k)) t:=by
    intro k _
    have hJ:(2*k+1:ℝ)≠0:=by positivity
    simpa [hJ] using ((aj (2*k+1) t).div_const (2*k+1:ℝ))
   exact HasDerivAt.fun_sum haB
  have hgX:1-t^2≠0:=by nlinarith [ht.1,ht.2]
  have hs4:(2*m+1:ℝ)≠0:=by positivity
  have hhy:Ha (fun x:ℝ=>(2*m+1:ℝ)*(1-x^2))
   ((2*m+1:ℝ)*(-(2*t))) t:=by
   have hp:Ha (fun x:ℝ=>x^2) (2*t) t:=by
    simpa using aj 2 t
   exact (hp.const_sub 1).const_mul (2*m+1:ℝ)
  have hnT:Ha (fun x:ℝ=>2*x^(2*m+1)/((2*m+1:ℝ)*(1-x^2)))
   ((2*((2*m+1:ℝ)*t^(2*m))*((2*m+1:ℝ)*(1-t^2))-
    2*t^(2*m+1)*((2*m+1:ℝ)*(-(2*t))))/
    ((2*m+1:ℝ)*(1-t^2))^2) t:=by
   have haI:Ha (fun x:ℝ=>2*x^(2*m+1))
    (2*((2*m+1:ℝ)*t^(2*m))) t:=by
    simpa [Nat.cast_add,Nat.cast_mul] using (aj (2*m+1) t).const_mul 2
   exact haI.div hhy (mn hs4 hgX)
  refine (((hsum.const_mul 2).add hnT).sub h1).congr_deriv ?_
  have haY:(∑ k∈ra m,(t^2)^k)*(1-t^2)=1-(t^2)^m:=by
   simpa using geom_sum_mul_neg (t^2) m
  have hpow:∀ k:ℕ,t^(2*k)=(t^2)^k:=fun k=>pow_mul t 2 k
  simp_rw [hpow]
  have hpm:t^(2*m)=(t^2)^m:=pow_mul t 2 m
  have hp1:t^(2*m+1)=(t^2)^m*t:=by rw [pow_succ,hpm]
  have hp2:t^(2*m+2)=(t^2)^m*t^2:=by rw [pow_add,hpm]
  rw [hp1,hp2]
  have hS:∑ k∈ra m,(t^2)^k=(1-(t^2)^m)/(1-t^2):=
   eq_div_of_mul_eq hgX haY
  rw [hS]
  field_simp
  ring
 have hao:MonotoneOn h (Set.Ico (0:ℝ) 1):=by
  apply mO (convex_Ico 0 1)
  ·exact fun t ht=>(hQ t ht).continuousAt.continuousWithinAt
  ·exact fun t ht=>(hQ t (iu ht)).differentiableAt.differentiableWithinAt
  ·intro t ht
   have ht':=iu ht
   rw [(hQ t ht').deriv]
   have haN:0<1-t^2:=by nlinarith [ht'.1,ht'.2]
   have ht0:0≤t:=ht'.1
   positivity
 have h0:h 0=0:=by simp [h]
 have hle:=hao (Set.left_mem_Ico.mpr zero_lt_one) ⟨hu0,hu1⟩ hu0
 rw [h0] at hle
 linarith
private lemma Qcn {r:ℝ} (hr:0≤r):
 lg (1+r)≤r-r^2/2+r^3/3:=by
 let f:ℝ→ℝ:=fun t=>t-t^2/2+t^3/3-lg (1+t)
 have hQ:∀ t∈Set.Ici (0:ℝ),Ha f (t^3/(1+t)) t:=by
  intro t ht
  have h1:0<1+t:=by linarith [Set.mem_Ici.mp ht]
  have hd1:Ha (fun x:ℝ=>x-x^2/2+x^3/3) (1-t+t^2) t:=by
   have h2:Ha (fun x:ℝ=>x^2/2) t t:=by
    simpa using (aj 2 t).div_const 2
   have h3:Ha (fun x:ℝ=>x^3/3) (t^2) t:=by
    simpa using (aj 3 t).div_const 3
   exact ((aa t).sub h2).add h3
  have hd2:Ha (fun x:ℝ=>lg (1+x)) (1/(1+t)) t:=by
   simpa [oe] using ((aa t).const_add 1).log h1.ne'
  refine (hd1.sub hd2).congr_deriv ?_
  have hne:1+t≠0:=h1.ne'
  field_simp
  ring
 have hao:MonotoneOn f (Set.Ici (0:ℝ)):=by
  apply mO (convex_Ici 0)
  ·exact fun t ht=>(hQ t ht).continuousAt.continuousWithinAt
  ·exact fun t ht=>(hQ t (iu ht)).differentiableAt.differentiableWithinAt
  ·intro t ht
   have ht':0≤t:=Set.mem_Ici.mp (iu ht)
   rw [(hQ t ht').deriv]
   positivity
 have h0:f 0=0:=by simp [f]
 have hle:f 0≤f r:=hao (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
 dsimp only [f] at h0 hle
 linarith
private lemma Qcu {r:ℝ} (hr:0≤r):
 r-r^2/2≤lg (1+r):=by
 let f:ℝ→ℝ:=fun t=>lg (1+t)-(t-t^2/2)
 have hQ:∀ t∈Set.Ici (0:ℝ),Ha f (t^2/(1+t)) t:=by
  intro t ht
  have h1:0<1+t:=by linarith [Set.mem_Ici.mp ht]
  have hd1:Ha (fun x:ℝ=>lg (1+x)) (1/(1+t)) t:=by
   simpa [oe] using ((aa t).const_add 1).log h1.ne'
  have hd2:Ha (fun x:ℝ=>x-x^2/2) (1-t) t:=by
   have h2:Ha (fun x:ℝ=>x^2/2) t t:=by
    simpa using (aj 2 t).div_const 2
   exact (aa t).sub h2
  refine (hd1.sub hd2).congr_deriv ?_
  have hne:1+t≠0:=h1.ne'
  field_simp
  ring
 have hao:MonotoneOn f (Set.Ici (0:ℝ)):=by
  apply mO (convex_Ici 0)
  ·exact fun t ht=>(hQ t ht).continuousAt.continuousWithinAt
  ·exact fun t ht=>(hQ t (iu ht)).differentiableAt.differentiableWithinAt
  ·intro t ht
   have ht':0≤t:=Set.mem_Ici.mp (iu ht)
   rw [(hQ t ht').deriv]
   positivity
 have h0:f 0=0:=by simp [f]
 have hle:f 0≤f r:=hao (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
 dsimp only [f] at h0 hle
 linarith
private lemma Qa5:
 (57719/100000:ℝ)<eu:=by
 let f:ℕ→ℝ:=fun n=>Real.eulerMascheroniSeq n+1/(2*((n:ℝ)+1))
 have hao:Monotone f:=by
  apply monotone_nat_of_le_succ
  intro n
  have hdd:(0:ℝ)<(n:ℝ)+1:=by positivity
  have hbY:(0:ℝ)<(n:ℝ)+2:=by positivity
  have haj:f (n+1)-f n=
   (1/2:ℝ)*(1/((n:ℝ)+1)+1/((n:ℝ)+2))-
   lg (((n:ℝ)+2)/((n:ℝ)+1)):=by
   dsimp only [f,Real.eulerMascheroniSeq]
   rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,
    ld hbY.ne' hdd.ne']
   push_cast
   have hbC:(n:ℝ)+1≠0:=hdd.ne'
   have hfg:(n:ℝ)+2≠0:=hbY.ne'
   field_simp
   ring
  have hu0:(0:ℝ)≤1/(2*(n:ℝ)+3):=by positivity
  have hu1:(1/(2*(n:ℝ)+3):ℝ)<1:=by
   rw [div_lt_one (by positivity)]; linarith
  have hub:=Qde 0 hu0 hu1
  simp only [sum_range_zero,mul_zero,ze,pow_one,cz,om] at hub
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
 have hbF:Te f aT (𝓝 eu):=by
  have h0:Te (fun n:ℕ=>(1:ℝ)/(2*((n:ℝ)+1))) aT (𝓝 0):=by
   have h1:Te (fun n:ℕ=>2*((n:ℝ)+1)) aT aT:=
    (tn.atTop_add te).const_mul_atTop (by norm_num)
   exact (tendsto_inv_atTop_zero.comp h1).congr (fun n=>by simp [oe])
  simpa [f] using Real.tendsto_eulerMascheroniSeq.add h0
 have hle:f 63≤eu:=hao.ge_of_tendsto hbF 63
 have hhw:(472826564/100000000:ℝ)≤(ag 63:ℝ):=by
  have hsum:(∑ k∈ra 63,(100000000/(k+1):ℕ))≥472826564:=by decide
  have hcast:(472826564:ℝ)≤∑ k∈ra 63,((100000000/(k+1):ℕ):ℝ):=by
   exact_mod_cast hsum
  have haB:∀ k∈ra 63,
   ((100000000/(k+1):ℕ):ℝ)/100000000≤(1:ℝ)/((k+1:ℕ):ℝ):=by
   intro k _
   have hk:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
   rw [dv (by positivity) hk]
   have hdiv:(100000000/(k+1))*(k+1)≤100000000:=Nat.div_mul_le_self _ _
   have hrW:((100000000/(k+1):ℕ):ℝ)*((k+1:ℕ):ℝ)≤100000000:=by
    exact_mod_cast hdiv
   linarith
  have hH:(ag 63:ℝ)=∑ k∈ra 63,(1:ℝ)/((k+1:ℕ):ℝ):=by
   rw [harmonic_eq_sum_Icc]
   push_cast
   have haH:∑ i∈Ic (1:ℕ) 63,((i:ℝ))⁻¹=
    ∑ k∈ra 63,(((k+1:ℕ):ℝ))⁻¹:=by
    refine Finset.sum_bij (fun i _=>i-1) ?_ ?_ ?_ ?_
    ·intro i hi; simp only [mI,mr] at hi ⊢; omega
    ·intro i₁ hi₁ i₂ hi₂ heq; simp only [mI] at hi₁ hi₂; omega
    ·intro k hk; simp only [mr] at hk
     exact ⟨k+1,mI.mpr ⟨by omega,by omega⟩,by omega⟩
    ·intro i hi; simp only [mI] at hi
     congr 2; omega
   simpa [oe] using haH
  rw [hH]
  calc (472826564/100000000:ℝ)≤(∑ k∈ra 63,((100000000/(k+1):ℕ):ℝ))/100000000:=by
        gcongr
   _=∑ k∈ra 63,((100000000/(k+1):ℕ):ℝ)/100000000:=Finset.sum_div _ _ _
   _≤∑ k∈ra 63,(1:ℝ)/((k+1:ℕ):ℝ):=ss haB
 have hpY:lg ((63:ℕ)+1:ℝ)=6*lg 2:=by
  have:((63:ℕ)+1:ℝ)=(2:ℝ)^(6:ℕ):=by norm_num
  rw [this,l4]; norm_num
 have haA:=l7
 have hsK:(57719/100000:ℝ)<f 63:=by
  dsimp only [f,Real.eulerMascheroniSeq]
  rw [hpY]
  norm_num at hhw haA ⊢
  linarith
 exact hsK.trans_le hle
private def Qd:ℕ:=100000000
private def ceilDiv (a b:ℕ):ℕ:=(a+b-1)/b
private lemma QaY {a b:ℕ} (hb:0<b):
 (a:ℝ)/(b:ℝ)≤(ceilDiv a b:ℝ):=by
 have hbR:(0:ℝ)<(b:ℝ):=by positivity
 rw [df hbR]
 have hky:a≤ceilDiv a b*b:=by
  dsimp only [ceilDiv]
  have:=Nat.lt_div_mul_add (a:=a+b-1) hb
  omega
 exact_mod_cast hky
private lemma Qb3 (a b:ℕ):
 ((a/b:ℕ):ℝ)≤(a:ℝ)/(b:ℝ):=by
 rcases Nat.eq_zero_or_pos b with rfl | hb
 ·simp
 ·rw [lv (by positivity)]
  exact_mod_cast Nat.div_mul_le_self a b
private def Qa9:ℕ→ℕ→ℕ→ℕ
 | 0,_,acc=>acc
 | fuel+1,n,acc=>if n<2 then acc else Qa9 fuel (n/2) (acc+1)
private def QbO (n:ℕ):ℕ:=Qa9 64 n 0
private lemma QcO:
 ∀ fuel n acc,1≤n→2^Qa9 fuel n acc≤2^acc*n:=by
 intro fuel
 induction fuel with
 | zero=>
  intro n acc hn
  simp only [Qa9]
  exact Nat.le_mul_of_pos_right _ (by omega)
 | succ fuel ih=>
  intro n acc hn
  simp only [Qa9]
  split
  ·exact Nat.le_mul_of_pos_right _ (by omega)
  ·rename_i hge
   have h1:1≤n/2:=by omega
   have h2:=ih (n/2) (acc+1) h1
   have h3:2*(n/2)≤n:=Nat.mul_div_le n 2
   have h4:2^(acc+1)*(n/2)=2^acc*(2*(n/2)):=by ring
   calc 2^Qa9 fuel (n/2) (acc+1)≤2^(acc+1)*(n/2):=h2
    _=2^acc*(2*(n/2)):=h4
    _≤2^acc*n:=Nat.mul_le_mul_left _ h3
private lemma Qca {n:ℕ} (hn:1≤n):2^QbO n≤n:=by
 simpa [QbO] using QcO 64 n 0 hn
private def QaJ (num den num2 den2 pn pd odd:ℕ):ℕ→ℕ→ℕ
 | 0,acc=>acc
 | m+1,acc=>
  QaJ num den num2 den2 (pn*num2) (pd*den2) (odd+2) m
   (acc+(2*Qd*pn)/(odd*pd))
private def QaH (num den num2 den2 pn pd odd:ℕ):ℕ→ℕ→ℕ
 | 0,acc=>
  acc+ceilDiv (2*Qd*pn*den2) (odd*pd*(den2-num2))
 | m+1,acc=>
  QaH num den num2 den2 (pn*num2) (pd*den2) (odd+2) m
   (acc+ceilDiv (2*Qd*pn) (odd*pd))
private def Qf (m n:ℕ):ℕ:=
 let k:=QbO n
 let p2:=2^k
 let num:=n-p2
 let den:=n+p2
 k*69314718+QaJ num den (num*num) (den*den) num den 1 m 0
private def QC (m n:ℕ):ℕ:=
 let k:=QbO n
 let p2:=2^k
 let num:=n-p2
 let den:=n+p2
 k*69314719+QaH num den (num*num) (den*den) num den 1 m 0
private lemma QcV (num den:ℕ) (haN:0<den):
 ∀ (m j acc:ℕ),
  (QaJ num den (num*num) (den*den)
   (num^(2*j+1)) (den^(2*j+1)) (2*j+1) m acc:ℝ)≤
  (acc:ℝ)+(Qd:ℝ)*(2*∑ k∈ra m,
   ((num:ℝ)/(den:ℝ))^(2*(j+k)+1)/((2*(j+k)+1:ℕ):ℝ)):=by
 intro m
 induction m with
 | zero=>intro j acc; simp [QaJ]
 | succ m ih=>
  intro j acc
  simp only [QaJ]
  have hpn:num^(2*j+1)*(num*num)=num^(2*(j+1)+1):=by ring
  have hpd:den^(2*j+1)*(den*den)=den^(2*(j+1)+1):=by ring
  have hjA:2*j+1+2=2*(j+1)+1:=by omega
  rw [hpn,hpd,hjA]
  have hrec:=ih (j+1) (acc+(2*Qd*num^(2*j+1))/((2*j+1)*den^(2*j+1)))
  have haB:(((2*Qd*num^(2*j+1))/((2*j+1)*den^(2*j+1)):ℕ):ℝ)≤
   (Qd:ℝ)*(2*(((num:ℝ)/(den:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ))):=by
   refine (Qb3 _ _).trans_eq ?_
   have hd:(den:ℝ)≠0:=by positivity
   have ho:((2*j+1:ℕ):ℝ)≠0:=by positivity
   rw [div_pow]
   push_cast
   field_simp
  rw [Finset.sum_range_succ']
  have haH:∑ k∈ra m,((num:ℝ)/(den:ℝ))^(2*(j+(k+1))+1)/
   ((2*(j+(k+1))+1:ℕ):ℝ)=
   ∑ k∈ra m,((num:ℝ)/(den:ℝ))^(2*(j+1+k)+1)/
   ((2*(j+1+k)+1:ℕ):ℝ):=by
   refine su rfl fun k _=>?_
   have:j+(k+1)=j+1+k:=by omega
   rw [this]
  rw [haH]
  simp only [Nat.add_zero]
  push_cast at haB hrec ⊢
  linarith
private lemma QcX (num den:ℕ) (hnd:num<den):
 ∀ (m j acc:ℕ),
  (acc:ℝ)+(Qd:ℝ)*(2*∑ k∈ra m,
   ((num:ℝ)/(den:ℝ))^(2*(j+k)+1)/((2*(j+k)+1:ℕ):ℝ))+
   (Qd:ℝ)*(2*((num:ℝ)/(den:ℝ))^(2*(j+m)+1)/
    (((2*(j+m)+1:ℕ):ℝ)*(1-((num:ℝ)/(den:ℝ))^2)))≤
  (QaH num den (num*num) (den*den)
   (num^(2*j+1)) (den^(2*j+1)) (2*j+1) m acc:ℝ):=by
 have haN:0<den:=by omega
 have hE:0<den*den-num*num:=Nat.sub_pos_of_lt (Nat.mul_lt_mul'' hnd hnd)
 intro m
 induction m with
 | zero=>
  intro j acc
  simp only [QaH,sum_range_zero,mul_zero,add_zero]
  push_cast
  gcongr
  have hch:0<(2*j+1)*den^(2*j+1)*(den*den-num*num):=by
   positivity
  refine lr (le_of_eq ?_) (QaY hch)
  have hi5:((den*den-num*num:ℕ):ℝ)=(den:ℝ)^2-(num:ℝ)^2:=by
   rw [cb (Nat.mul_le_mul hnd.le hnd.le)]
   push_cast; ring
  have hdR:(den:ℝ)≠0:=by positivity
  have hoR:((2*j+1:ℕ):ℝ)≠0:=by positivity
  have hvk:(den:ℝ)^2-(num:ℝ)^2≠0:=by
   have:(num:ℝ)<(den:ℝ):=by exact_mod_cast hnd
   nlinarith
  have h1u:1-((num:ℝ)/(den:ℝ))^2≠0:=by
   have:(num:ℝ)/(den:ℝ)<1:=(div_lt_one (by positivity)).mpr (by exact_mod_cast hnd)
   have:0≤(num:ℝ)/(den:ℝ):=by positivity
   nlinarith
  rw [div_pow,div_pow]
  push_cast
  rw [hi5]
  field_simp
 | succ m ih=>
  intro j acc
  simp only [QaH]
  have hpn:num^(2*j+1)*(num*num)=num^(2*(j+1)+1):=by ring
  have hpd:den^(2*j+1)*(den*den)=den^(2*(j+1)+1):=by ring
  have hjA:2*j+1+2=2*(j+1)+1:=by omega
  rw [hpn,hpd,hjA]
  have hrec:=ih (j+1)
   (acc+ceilDiv (2*Qd*num^(2*j+1)) ((2*j+1)*den^(2*j+1)))
  have hch:0<(2*j+1)*den^(2*j+1):=by positivity
  have haB:(Qd:ℝ)*(2*(((num:ℝ)/(den:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ)))≤
   (ceilDiv (2*Qd*num^(2*j+1)) ((2*j+1)*den^(2*j+1)):ℝ):=by
   refine lr ?_ (QaY hch)
   have hd:(den:ℝ)≠0:=by positivity
   have ho:((2*j+1:ℕ):ℝ)≠0:=by positivity
   rw [div_pow]
   push_cast
   field_simp
   exact le_rfl
  rw [Finset.sum_range_succ']
  have haH:∑ k∈ra m,((num:ℝ)/(den:ℝ))^(2*(j+(k+1))+1)/
   ((2*(j+(k+1))+1:ℕ):ℝ)=
   ∑ k∈ra m,((num:ℝ)/(den:ℝ))^(2*(j+1+k)+1)/
   ((2*(j+1+k)+1:ℕ):ℝ):=by
   refine su rfl fun k _=>?_
   have:j+(k+1)=j+1+k:=by omega
   rw [this]
  have hj:j+(m+1)=j+1+m:=by omega
  rw [haH,hj]
  simp only [Nat.add_zero]
  push_cast at haB hrec ⊢
  linarith
private lemma QV (m:ℕ) {n:ℕ} (hn:1≤n):
 (Qf m n:ℝ)/(Qd:ℝ)≤lg (n:ℝ):=by
 set k:=QbO n
 have hat:2^k≤n:=Qca hn
 have hdj:0<2^k:=Nat.two_pow_pos k
 set num:=n-2^k
 set den:=n+2^k
 have ham:0<den:=by omega
 have hnd:num<den:=by omega
 have hu0:(0:ℝ)≤(num:ℝ)/(den:ℝ):=by positivity
 have hu1:(num:ℝ)/(den:ℝ)<1:=(div_lt_one (by positivity)).mpr (by exact_mod_cast hnd)
 have hca:(1+(num:ℝ)/(den:ℝ))/(1-(num:ℝ)/(den:ℝ))=
  (n:ℝ)/((2^k:ℕ):ℝ):=by
  have hhg:(num:ℝ)=(n:ℝ)-((2^k:ℕ):ℝ):=cb hat
  have hhs:(den:ℝ)=(n:ℝ)+((2^k:ℕ):ℝ):=Nat.cast_add n (2^k)
  have hd:(den:ℝ)≠0:=by positivity
  have h2:((2^k:ℕ):ℝ)≠0:=by positivity
  rw [hhg,hhs]
  field_simp
  ring
 have hbo:lg (n:ℝ)=
  (k:ℝ)*lg 2+lg ((1+(num:ℝ)/(den:ℝ))/(1-(num:ℝ)/(den:ℝ))):=by
  rw [hca,ld (by positivity) (by positivity)]
  have h2k:lg ((2^k:ℕ):ℝ)=(k:ℝ)*lg 2:=by
   push_cast; exact l4 2 k
  linarith
 have htq:=Qdy m hu0 hu1
 have hgo:=QcV num den ham m 0 0
 simp only [mul_zero,ze,pow_one,cz,Nat.cast_add,Nat.cast_mul,
  Nat.cast_ofNat,Nat.cast_one] at hgo
 have haA:(69314718:ℝ)/(Qd:ℝ)≤lg 2:=by
  have:=Real.log_two_gt_d9
  dsimp only [Qd]; norm_num at this ⊢; linarith
 have hY:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 rw [df hY,hbo]
 have hfp:(Qf m n:ℝ)=(k:ℝ)*69314718+
  (QaJ num den (num*num) (den*den) num den 1 m 0:ℝ):=by
  dsimp only [Qf]; push_cast; rfl
 rw [hfp]
 have hov:(k:ℝ)*69314718≤(k:ℝ)*lg 2*(Qd:ℝ):=by
  have hk0:(0:ℝ)≤(k:ℝ):=by positivity
  have h2':(69314718:ℝ)≤lg 2*(Qd:ℝ):=by rwa [df hY] at haA
  nlinarith
 nlinarith
private lemma Qbv (m:ℕ) {n:ℕ} (hn:1≤n):
 lg (n:ℝ)≤(QC m n:ℝ)/(Qd:ℝ):=by
 set k:=QbO n
 have hat:2^k≤n:=Qca hn
 have hdj:0<2^k:=Nat.two_pow_pos k
 set num:=n-2^k
 set den:=n+2^k
 have ham:0<den:=by omega
 have hnd:num<den:=by omega
 have hu0:(0:ℝ)≤(num:ℝ)/(den:ℝ):=by positivity
 have hu1:(num:ℝ)/(den:ℝ)<1:=(div_lt_one (by positivity)).mpr (by exact_mod_cast hnd)
 have hca:(1+(num:ℝ)/(den:ℝ))/(1-(num:ℝ)/(den:ℝ))=
  (n:ℝ)/((2^k:ℕ):ℝ):=by
  have hhg:(num:ℝ)=(n:ℝ)-((2^k:ℕ):ℝ):=cb hat
  have hhs:(den:ℝ)=(n:ℝ)+((2^k:ℕ):ℝ):=Nat.cast_add n (2^k)
  have hd:(den:ℝ)≠0:=by positivity
  have h2:((2^k:ℕ):ℝ)≠0:=by positivity
  rw [hhg,hhs]
  field_simp
  ring
 have hbo:lg (n:ℝ)=
  (k:ℝ)*lg 2+lg ((1+(num:ℝ)/(den:ℝ))/(1-(num:ℝ)/(den:ℝ))):=by
  rw [hca,ld (by positivity) (by positivity)]
  have h2k:lg ((2^k:ℕ):ℝ)=(k:ℝ)*lg 2:=by
   push_cast; exact l4 2 k
  linarith
 have htq:=Qde m hu0 hu1
 have hgo:=QcX num den hnd m 0 0
 simp only [mul_zero,ze,pow_one,cz,Nat.cast_add,Nat.cast_mul,
  Nat.cast_ofNat,Nat.cast_one] at hgo
 have haA:lg 2≤(69314719:ℝ)/(Qd:ℝ):=by
  have:=l7
  dsimp only [Qd]; norm_num at this ⊢; linarith
 have hY:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 rw [lv hY,hbo]
 have hfp:(QC m n:ℝ)=(k:ℝ)*69314719+
  (QaH num den (num*num) (den*den) num den 1 m 0:ℝ):=by
  dsimp only [QC]; push_cast; rfl
 rw [hfp]
 have hov:(k:ℝ)*lg 2*(Qd:ℝ)≤(k:ℝ)*69314719:=by
  have hk0:(0:ℝ)≤(k:ℝ):=by positivity
  have h2':lg 2*(Qd:ℝ)≤(69314719:ℝ):=by rwa [lv hY] at haA
  nlinarith
 nlinarith
private lemma QE {p a:ℕ} (hp:p.Prime):
 (σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ)=
  ((p:ℝ)^(a+1)-1)/((p:ℝ)^a*((p:ℝ)-1)):=by
 rw [ArithmeticFunction.sigma_apply_prime_pow hp]
 simp only [m0]
 have hp1:(p:ℝ)-1≠0:=by
  have:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
  linarith
 have hpa:((p^a:ℕ):ℝ)=(p:ℝ)^a:=by push_cast; rfl
 have hhY:(p:ℝ)^a≠0:=by
  have:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.pos
  positivity
 have hsum:(∑ j∈ra (a+1),(p:ℝ)^j)*((p:ℝ)-1)=
  (p:ℝ)^(a+1)-1:=geom_sum_mul (p:ℝ) (a+1)
 rw [hpa]
 push_cast
 rw [div_eq_div_iff hhY (mn hhY hp1)]
 nlinarith [hsum]
private lemma Qcg {p a:ℕ} (hp:p.Prime):
 (σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ)<(p:ℝ)/((p:ℝ)-1):=by
 rw [QE hp]
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have ha3:(0:ℝ)<(p:ℝ)-1:=by linarith
 have hpa:(0:ℝ)<(p:ℝ)^a:=by positivity
 rw [div_lt_div_iff₀ (mul_pos hpa ha3) ha3]
 have:(p:ℝ)^(a+1)=(p:ℝ)^a*(p:ℝ):=pow_succ (p:ℝ) a
 nlinarith
private lemma Qby {n:ℕ} (hn:n≠0):
 (σ 1 n:ℝ)/(n:ℝ)=
  ∏ p∈n.primeFactors,
   (σ 1 (p^n.factorization p):ℝ)/((p^n.factorization p:ℕ):ℝ):=by
 have hbj:∏ p∈n.primeFactors,p^n.factorization p=n:=by
  simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
 have hlf:(n.primeFactors:Set ℕ).Pairwise
  (fun p q=>Nat.Coprime (p^n.factorization p) (q^n.factorization q)):=by
  intro p hp q hq hpq
  exact (Nat.coprime_primes (pr hp)
   (pr hq)).mpr hpq |>.pow _ _
 have hlz:σ 1 n=∏ p∈n.primeFactors,σ 1 (p^n.factorization p):=by
  conv_lhs=>rw [←hbj]
  exact ArithmeticFunction.isMultiplicative_sigma.map_prod
   (fun p=>p^n.factorization p) n.primeFactors hlf
 rw [Finset.prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod,hlz,hbj]
private def Qbh (n:ℕ):ℕ→ℕ→ℕ
 | 0,acc=>acc
 | d+1,acc=>
  let k:=d+1
  let add:=if k*k≤n && n%k==0 then k+(if k*k==n then 0 else n/k) else 0
  Qbh n d (acc+add)
private def QcC (s n:ℕ):ℕ:=Qbh n s 0
private lemma Qdc (n:ℕ):
 ∀ (s acc:ℕ),
  Qbh n s acc=
   acc+∑ d∈Ic 1 s,
    if d*d≤n∧d∣n then d+(if d*d=n then 0 else n/d) else 0:=by
 intro s
 induction s with
 | zero=>intro acc; simp [Qbh]
 | succ s ih=>
  intro acc
  simp only [Qbh,ih]
  rw [Finset.sum_Icc_succ_top (by omega : 1≤ s+1)]
  by_cases h1:(s+1)*(s+1)≤n<;>by_cases h2:(s+1)∣n
  ·have ha2:n%(s+1)=0:=dz.mp h2
   by_cases h3:(s+1)*(s+1)=n<;>simp [h1,h2,ha2,h3]<;>omega
  ·have ha2:n%(s+1)≠0:=fun hm=>h2 (dz.mpr hm)
   simp [h1,h2,ha2]
  ·simp [h1,h2]
  ·simp [h1,h2]
private lemma QcE {s n:ℕ} (hn:1≤n) (hs:n<(s+1)*(s+1)):
 QcC s n=σ 1 n:=by
 have hn0:n≠0:=by omega
 rw [QcC,Qdc,ze]
 rw [ArithmeticFunction.sigma_apply]
 simp only [pow_one]
 have had:n.divisors=
  n.divisors.filter (fun d=>d*d≤n)∪n.divisors.filter (fun d=>n<d*d):=by
  ext d; simp only [mem_union,mm]
  rcases le_or_gt (d*d) n with h | h<;>simp [h,not_le_of_gt,not_lt_of_ge]
 have hbf:Disjoint (n.divisors.filter (fun d=>d*d≤n))
  (n.divisors.filter (fun d=>n<d*d)):=by
  rw [Finset.disjoint_filter]; intro d _ h1 h2; omega
 rw [had,Finset.sum_union hbf]
 have heW:∑ d∈n.divisors.filter (fun d=>d*d≤n),d=
  ∑ d∈Ic 1 s,if d*d≤n∧d∣n then d else 0:=by
  rw [←Finset.sum_filter]
  refine su ?_ (fun _ _=>rfl)
  ext d
  simp only [mm,Nat.mem_divisors,mI]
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
 have hrQ:∑ d∈n.divisors.filter (fun d=>n<d*d),d=
  ∑ d∈Ic 1 s,if d*d≤n∧d∣n then (if d*d=n then 0 else n/d) else 0:=by
  rw [←Finset.sum_filter]
  have hkt:∑ d∈n.divisors.filter (fun d=>n<d*d),d=
   ∑ d∈(Ic 1 s).filter (fun d=>(d*d≤n∧d∣n)∧d*d≠n),(n/d):=by
   refine Finset.sum_bij (fun d _=>n/d) ?_ ?_ ?_ ?_
   ·intro d hd
    simp only [mm,Nat.mem_divisors,mI] at hd ⊢
    rcases hd with ⟨⟨hbh,_⟩,hgt⟩
    have hfN:0<d:=Nat.pos_of_dvd_of_pos hbh (by omega)
    have hJ:0<n/d:=Nat.div_pos (Nat.le_of_dvd (by omega) hbh) hfN
    have hmul:(n/d)*d=n:=Nat.div_mul_cancel hbh
    have hvG:n/d<d:=by nlinarith
    have he5:(n/d)*(n/d)<n:=by nlinarith
    have hds:n/d≤ s:=by
     by_contra hge
     have h1:s+1≤n/d:=by omega
     have h2:(s+1)*(s+1)≤(n/d)*(n/d):=Nat.mul_le_mul h1 h1
     omega
    exact ⟨⟨hJ,hds⟩,⟨he5.le,Nat.div_dvd_of_dvd hbh⟩,he5.ne⟩
   ·intro d₁ hd₁ d₂ hd₂ heq
    simp only [mm,Nat.mem_divisors] at hd₁ hd₂
    have h1:(n/d₁)*d₁=n:=Nat.div_mul_cancel hd₁.1.1
    have h2:(n/d₂)*d₂=n:=Nat.div_mul_cancel hd₂.1.1
    have hmk:0<d₁:=Nat.pos_of_dvd_of_pos hd₁.1.1 (by omega)
    have hJ:0<n/d₁:=Nat.div_pos (Nat.le_of_dvd (by omega) hd₁.1.1) hmk
    rw [heq] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<n/d₂) (by omega)
   ·intro b hb
    simp only [mm,mI,Nat.mem_divisors] at hb ⊢
    rcases hb with ⟨⟨hJ,_⟩,⟨hsq,hbh⟩,hne⟩
    refine ⟨n/b,⟨⟨Nat.div_dvd_of_dvd hbh,hn0⟩,?_⟩,Nat.div_div_self hbh hn0⟩
    have hmul:b*(n/b)=n:=Nat.mul_div_cancel' hbh
    have he5:b*b<n:=lt_of_le_of_ne hsq hne
    have hv9:b<n/b:=by nlinarith
    nlinarith
   ·intro d hd
    simp only [mm,Nat.mem_divisors] at hd
    exact (Nat.div_div_self hd.1.1 hn0).symm
  rw [hkt]
  have hmT:∑ d∈(Ic 1 s).filter (fun d=>d*d≤n∧d∣n),
   (if d*d=n then 0 else n/d)=
   ∑ d∈(Ic 1 s).filter (fun d=>(d*d≤n∧d∣n)∧d*d≠n),(n/d):=by
   rw [Finset.sum_ite,Finset.sum_const_zero,ze]
   refine su ?_ (fun _ _=>rfl)
   ext d; simp [mm,and_assoc]
  exact hmT.symm
 rw [heW,hrQ,←sj]
 refine su rfl fun d _=>?_
 by_cases h:d*d≤n∧d∣n<;>simp [h]
private def Qn (k:ℕ):Bool:=
 let n:=5042+2*k
 if n<10080 then decide (100*QcC 100 n≤381*n) else true
private lemma QdY:QJ Qn 8 0=true:=by decide
private lemma Qd5:QJ Qn 8 256=true:=by decide
private lemma Qd6:QJ Qn 8 512=true:=by decide
private lemma Qd3:QJ Qn 8 768=true:=by decide
private lemma QdT:QJ Qn 8 1024=true:=by decide
private lemma Qd2:QJ Qn 8 1280=true:=by decide
private lemma QdS:QJ Qn 8 1536=true:=by decide
private lemma QdR:QJ Qn 8 1792=true:=by decide
private lemma QdX:QJ Qn 8 2048=true:=by decide
private lemma Qd0:QJ Qn 8 2304=true:=by decide
private lemma Qc7 {k:ℕ} (hk:k<2560):Qn k=true:=by
 by_cases h0:k<256
 ·simpa using QI Qn 8 0 QdY k h0
 by_cases h1:k<512
 ·simpa [show 256+(k-256)=k by omega] using QI Qn 8 256 Qd5 (k-256) (by omega)
 by_cases h2:k<768
 ·simpa [show 512+(k-512)=k by omega] using QI Qn 8 512 Qd6 (k-512) (by omega)
 by_cases h3:k<1024
 ·simpa [show 768+(k-768)=k by omega] using QI Qn 8 768 Qd3 (k-768) (by omega)
 by_cases h4:k<1280
 ·simpa [show 1024+(k-1024)=k by omega] using QI Qn 8 1024 QdT (k-1024) (by omega)
 by_cases h5:k<1536
 ·simpa [show 1280+(k-1280)=k by omega] using QI Qn 8 1280 Qd2 (k-1280) (by omega)
 by_cases h6:k<1792
 ·simpa [show 1536+(k-1536)=k by omega] using QI Qn 8 1536 QdS (k-1536) (by omega)
 by_cases h7:k<2048
 ·simpa [show 1792+(k-1792)=k by omega] using QI Qn 8 1792 QdR (k-1792) (by omega)
 by_cases h8:k<2304
 ·simpa [show 2048+(k-2048)=k by omega] using QI Qn 8 2048 QdX (k-2048) (by omega)
 ·simpa [show 2304+(k-2304)=k by omega] using QI Qn 8 2304 Qd0 (k-2304) (by omega)
private lemma Qdr {n:ℕ} (hn1:5040<n) (hn2:n<10080) (hhd:Even n):
 (σ 1 n:ℝ)<ep eu*n*lg (lg n):=by
 have hX:(0:ℝ)<(n:ℝ):=by positivity
 have hkO:(σ 1 n:ℝ)≤(381/100:ℝ)*(n:ℝ):=by
  rcases hhd with ⟨m,rfl⟩
  have hcD:=Qc7 (k:=m-2521) (by omega)
  have htd:5042+2*(m-2521)=m+m:=by omega
  dsimp only [Qn] at hcD
  rw [htd,if_pos hn2,decide_eq_true_iff] at hcD
  rw [QcE (by omega) (by omega)] at hcD
  have hR:(100:ℝ)*(σ 1 (m+m):ℝ)≤381*((m+m:ℕ):ℝ):=by exact_mod_cast hcD
  linarith
 have hnS:=Qa5
 have haC:(1780/1000:ℝ)<ep eu:=by
  have h1:ep (57719/100000:ℝ)<ep eu:=
   Real.exp_lt_exp.mpr hnS
  have h2:(∑ i∈ra 5,(57719/100000:ℝ)^i/i.factorial)≤
   ep (57719/100000:ℝ):=
   Real.sum_le_exp_of_nonneg (by norm_num) 5
  have h3:(1780/1000:ℝ)<∑ i∈ra 5,(57719/100000:ℝ)^i/i.factorial:=by
   norm_num [sn,Finset.sum_range_zero,Nat.factorial]
  linarith
 have hj5:(85253/10000:ℝ)≤lg (5041:ℝ):=by
  have h1:=QV 5 (by omega : 1≤5041)
  have h2:Qf 5 5041≥852530000:=by decide
  have h2R:(852530000:ℝ)≤(Qf 5 5041:ℝ):=by exact_mod_cast h2
  have hM:(Qd:ℝ)=100000000:=by dsimp only [Qd]; norm_num
  rw [hM] at h1
  have hr6:((5041:ℕ):ℝ)=(5041:ℝ):=by norm_num
  rw [hr6] at h1
  linarith
 have hem:(2143/1000:ℝ)≤lg (lg (n:ℝ)):=by
  have hjB:(5041:ℝ)≤(n:ℝ):=by exact_mod_cast (by omega : 5041≤n)
  have hbL:(85253/10000:ℝ)≤lg (n:ℝ):=
   hj5.trans (ll (by norm_num) hjB)
  have hhQ:(2143/1000:ℝ)≤lg (85253/10000:ℝ):=by
   have ha:=QV 5 (by omega : 1≤85253)
   have hb:=Qbv 5 (by omega : 1≤10000)
   have haX:Qf 5 85253≥QC 5 10000+214300000:=by decide
   have hvl:(QC 5 10000:ℝ)+214300000≤(Qf 5 85253:ℝ):=by
    exact_mod_cast haX
   have hM:(Qd:ℝ)=100000000:=by dsimp only [Qd]; norm_num
   rw [hM] at ha hb
   rw [ld (by norm_num) (by norm_num)]
   have h85:((85253:ℕ):ℝ)=(85253:ℝ):=by norm_num
   have h10:((10000:ℕ):ℝ)=(10000:ℝ):=by norm_num
   rw [h85] at ha; rw [h10] at hb
   linarith
  exact hhQ.trans (ll (by norm_num) hbL)
 have hah:(381/100:ℝ)<ep eu*
  lg (lg (n:ℝ)):=by
  calc (381/100:ℝ)<(1780/1000:ℝ)*(2143/1000):=by norm_num
   _<ep eu*(2143/1000):=
        mh haC (by norm_num)
   _≤ep eu*lg (lg (n:ℝ)):=
        mf hem (eo _).le
 calc (σ 1 n:ℝ)≤(381/100:ℝ)*(n:ℝ):=hkO
  _<(ep eu*lg (lg (n:ℝ)))*(n:ℝ):=
       mh hah hX
  _=ep eu*(n:ℝ)*lg (lg (n:ℝ)):=by ring
private def Qa6 (n d:ℕ):ℕ→Bool
 | 0=>true
 | fuel+1=>
  if d*d>n then true
  else if n%d==0 then false
  else Qa6 n (d+2) fuel
private def Qaa (n:ℕ):Bool:=
 if n<2 then false
 else if n==2 then true
 else if n%2==0 then false
 else Qa6 n 3 40
private lemma QcA {p:ℕ} (hp:p.Prime):
 ∀ fuel d,2≤d→Qa6 p d fuel=true:=by
 intro fuel
 induction fuel with
 | zero=>intro d _; rfl
 | succ fuel ih=>
  intro d hd
  dsimp only [Qa6]
  split_ifs with hgt ha2
  ·rfl
  ·exfalso
   have hbh:d∣p:=dz.mpr (by simpa using ha2)
   rcases hp.eq_one_or_self_of_dvd d hbh with h1 | rfl
   ·omega
   ·have hle:d*d≤d:=Nat.le_of_not_lt hgt
    have h2:d*2≤d*d:=Nat.mul_le_mul_left d hd
    omega
  ·exact ih (d+2) (by omega)
private lemma Qbw {p:ℕ} (hp:p.Prime):Qaa p=true:=by
 have h2:=hp.two_le
 dsimp only [Qaa]
 split_ifs with hlt heq ha2
 ·omega
 ·rfl
 ·exfalso
  have hqS:2∣p:=dz.mpr (by simpa using ha2)
  rcases hp.eq_one_or_self_of_dvd 2 hqS with h | h
  ·omega
  ·simp [h] at heq
 ·exact QcA hp 40 3 (by omega)
private lemma QcW {n:ℕ}:
 ∀ fuel d,Odd d→Qa6 n d fuel=true→
  ∀ k,d≤k→Odd k→k<d+2*fuel→k*k≤n→¬(k∣n):=by
 intro fuel
 induction fuel with
 | zero=>intro d _ _ k hk1 _ hk2; omega
 | succ fuel ih=>
  intro d hd hgo k hk1 hlH hk2 htt
  dsimp only [Qa6] at hgo
  by_cases hgt:d*d>n
  ·have:d*d≤k*k:=Nat.mul_le_mul hk1 hk1
   omega
  ·rw [ie hgt] at hgo
   by_cases ha2:(n%d==0)=true
   ·rw [if_pos ha2] at hgo; cases hgo
   ·rw [ie ha2] at hgo
    by_cases hkd:k=d
    ·subst hkd
     intro hbh
     have hm:(n%k==0)=true:=by simp [dz.mp hbh]
     exact ha2 hm
    ·have hr3:d+2≤k:=by
      rcases hd with ⟨a,rfl⟩
      rcases hlH with ⟨b,rfl⟩
      omega
     have hd2:Odd (d+2):=by rcases hd with ⟨a,rfl⟩; exact ⟨a+1,by ring⟩
     exact ih (d+2) hd2 hgo k hr3 hlH (by omega) htt
private lemma Qcl {n:ℕ} (hn:n<6561) (h:Qaa n=true):
 n.Prime:=by
 dsimp only [Qaa] at h
 by_cases hlt:n<2
 ·rw [if_pos hlt] at h; cases h
 rw [ie hlt] at h
 by_cases heq:(n==2)=true
 ·have:n=2:=by simpa using heq
  subst this; exact Nat.prime_two
 rw [ie heq] at h
 by_cases ha2:(n%2==0)=true
 ·rw [if_pos ha2] at h; cases h
 rw [ie ha2] at h
 have hfg:n≠2:=fun h2=>heq (by simp [h2])
 have hv6:3≤n:=by omega
 have hsB:¬(2∣n):=fun hd=>ha2 (by simp [dz.mp hd])
 by_contra hnp
 set p:=n.minFac
 have hbp:p.Prime:=Nat.minFac_prime (by omega)
 have hiq:p∣n:=Nat.minFac_dvd n
 have hrX:p*p≤n:=by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
 have hp9:p≠2:=fun h2=>hsB (h2▸hiq)
 have hor:3≤p:=by have:=hbp.two_le; omega
 have hnV:Odd p:=hbp.odd_of_ne_two hp9
 have hrF:p<3+2*40:=by
  by_contra hge
  have:83*83≤p*p:=Nat.mul_le_mul (by omega) (by omega)
  omega
 exact QcW 40 3 ⟨1,rfl⟩ h p hor hnV hrF hrX hiq
private noncomputable def Qt (ε:ℝ) (p a:ℕ):ℝ:=
 lg ((σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ))-ε*(a:ℝ)*lg (p:ℝ)
private lemma QaV (ε:ℝ) (p:ℕ):Qt ε p 0=0:=by
 simp [Qt]
private lemma Qcb (ε:ℝ) {p:ℕ} (hp:p.Prime) (a:ℕ):
 Qt ε p (a+1)-Qt ε p a=
  lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)))-ε*lg (p:ℝ):=by
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have ha3:(0:ℝ)<(p:ℝ)-1:=by linarith
 have hpa:(0:ℝ)<(p:ℝ)^a:=by positivity
 have hvY:(1:ℝ)<(p:ℝ)^(a+1):=ow (by linarith) (s9 a)
 have hvZ:(1:ℝ)<(p:ℝ)^(a+2):=ow (by linarith) (s9 (a+1))
 have haw:∀ k:ℕ,0<(σ 1 (p^k):ℝ)/((p^k:ℕ):ℝ):=fun k=>by
  rw [QE hp]
  have hk:(1:ℝ)<(p:ℝ)^(k+1):=ow (by linarith) (s9 k)
  have hpk:(0:ℝ)<(p:ℝ)^k:=by positivity
  exact d0 (by linarith) (mul_pos hpk ha3)
 have hca:((σ 1 (p^(a+1)):ℝ)/((p^(a+1):ℕ):ℝ))/
  ((σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ))=
  1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)):=by
  rw [QE hp,QE hp]
  have h2:(p:ℝ)^(a+1)=(p:ℝ)^a*(p:ℝ):=pow_succ (p:ℝ) a
  have h3:(p:ℝ)^(a+2)=(p:ℝ)^(a+1)*(p:ℝ):=pow_succ (p:ℝ) (a+1)
  have h1:(p:ℝ)^a*(p:ℝ)-1≠0:=by rw [←h2]; linarith
  have hp0:(p:ℝ)≠0:=by linarith
  have hhY:(p:ℝ)^a≠0:=hpa.ne'
  have hvD:(p:ℝ)-1≠0:=ha3.ne'
  rw [h3,h2]
  field_simp
  ring
 dsimp only [Qt]
 have hj8:lg ((σ 1 (p^(a+1)):ℝ)/((p^(a+1):ℕ):ℝ))-
  lg ((σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ))=
  lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1))):=by
  rw [←ld (haw (a+1)).ne' (haw a).ne',hca]
 push_cast at hj8 ⊢
 linarith
private lemma QU {ε:ℝ} {p a0:ℕ} (hp:p.Prime)
 (hbw:lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)))≤
  ε*lg (p:ℝ)):
 ∀ a,a0≤a→Qt ε p a≤Qt ε p a0:=by
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have ha3:(0:ℝ)≤(p:ℝ)-1:=by linarith
 intro a ha
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le ha
 clear ha
 induction k with
 | zero=>simp
 | succ k ih=>
  have hE:=Qcb ε hp (a0+k)
  have hat:(p:ℝ)^(a0+1)≤(p:ℝ)^(a0+k+1):=
   pow_le_pow_right₀ (by linarith) (by omega)
  have hdd:(0:ℝ)<(p:ℝ)*((p:ℝ)^(a0+1)-1):=by
   have:(1:ℝ)<(p:ℝ)^(a0+1):=ow (by linarith) (s9 a0)
   nlinarith
  have hbY:(0:ℝ)<(p:ℝ)*((p:ℝ)^(a0+k+1)-1):=by nlinarith
  have hlS:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+k+1)-1))≤
   ((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)):=by
   gcongr
  have hav:lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+k+1)-1)))≤
   lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1))):=
   ll (add_pos_of_pos_of_nonneg zero_lt_one (dn ha3 hbY.le)) (by linarith)
  have hjD:Qt ε p (a0+k+1)≤Qt ε p (a0+k):=by linarith
  have:a0+(k+1)=a0+k+1:=by omega
  rw [this]
  exact hjD.trans ih
private lemma Qcp {ε:ℝ} {P p:ℕ} (hp:p.Prime) (hP:2≤P) (hPp:P≤p)
 (hε:0≤ε) (hol:1≤ε*(P:ℝ)*lg (P:ℝ)) (a:ℕ):
 Qt ε p a≤0:=by
 have h1:Qt ε p a≤Qt ε p 0:=by
  apply QU hp _ a (Nat.zero_le a)
  have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
  have hP2:(2:ℝ)≤(P:ℝ):=by exact_mod_cast hP
  have hqn:(P:ℝ)≤(p:ℝ):=by exact_mod_cast hPp
  have ha3:(p:ℝ)-1≠0:=by linarith
  have hbb:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(0+1)-1))=1/(p:ℝ):=by
   simp only [ze,pow_one]; field_simp
  rw [hbb]
  have ha8:lg (1+1/(p:ℝ))≤1/(p:ℝ):=by
   have:=lu (by positivity : (0 : ℝ)<1+1/(p : ℝ))
   linarith
  have h1p:1/(p:ℝ)≤1/(P:ℝ):=od (by linarith) hqn
  have h1P:1/(P:ℝ)≤ε*lg (P:ℝ):=by
   rw [df (by linarith)]; linarith
  have hlM:ε*lg (P:ℝ)≤ε*lg (p:ℝ):=
   mf (ll (by linarith) hqn) hε
  linarith
 rwa [QaV] at h1
private lemma QaP {n:ℕ} (hn:1≤n) (ε:ℝ):
 lg ((σ 1 n:ℝ)/(n:ℝ))-ε*lg (n:ℝ)=
  ∑ p∈n.primeFactors,Qt ε p (n.factorization p):=by
 have hn0:n≠0:=by omega
 have hbj:∏ p∈n.primeFactors,p^n.factorization p=n:=by
  simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
 have haw:∀ p∈n.primeFactors,
  ((σ 1 (p^n.factorization p):ℝ)/((p^n.factorization p:ℕ):ℝ))≠0:=by
  intro p hp
  have hpr:=pr hp
  have hJ:0<σ 1 (p^n.factorization p):=by
   rw [ArithmeticFunction.sigma_apply_prime_pow hpr]
   exact Finset.sum_pos (fun j _=>po (pw _ hpr.ne_zero))
    ⟨0,mr.mpr (Nat.succ_pos _)⟩
  have hdj:(0:ℝ)<((p^n.factorization p:ℕ):ℝ):=by
   have:=hpr.pos; positivity
  exact (d0 (by exact_mod_cast hJ) hdj).ne'
 have hhu:lg ((σ 1 n:ℝ)/(n:ℝ))=
  ∑ p∈n.primeFactors,
   lg ((σ 1 (p^n.factorization p):ℝ)/((p^n.factorization p:ℕ):ℝ)):=by
  rw [Qby hn0,Real.log_prod haw]
 have haA:lg (n:ℝ)=
  ∑ p∈n.primeFactors,(n.factorization p:ℝ)*lg (p:ℝ):=by
  have hrd:(n:ℝ)=∏ p∈n.primeFactors,((p^n.factorization p:ℕ):ℝ):=by
   rw [←Nat.cast_prod,hbj]
  rw [hrd,Real.log_prod]
  ·refine su rfl fun p _=>?_
   rw [Nat.cast_pow,l4]
  ·intro p hp
   have:=(pr hp).pos; positivity
 rw [hhu,haA,Finset.mul_sum,←s8]
 refine su rfl fun p _=>?_
 dsimp only [Qt]; ring
private lemma QbS {n P:ℕ} (hn:1≤n) {ε:ℝ} {bound:ℕ→ℝ}
 (hss:∀ p,p.Prime→p<P→∀ a,Qt ε p a≤bound p)
 (hs2:∀ p,p.Prime→P≤p→∀ a,Qt ε p a≤0)
 (hjR:∀ p,0≤bound p):
 lg ((σ 1 n:ℝ)/(n:ℝ))≤(∑ p∈ra P,bound p)+ε*lg (n:ℝ):=by
 have heq:=QaP hn ε
 have hsum:∑ p∈n.primeFactors,Qt ε p (n.factorization p)≤∑ p∈ra P,bound p:=by
  have had:∑ p∈n.primeFactors,Qt ε p (n.factorization p)=
   (∑ p∈n.primeFactors.filter (·<P),Qt ε p (n.factorization p))+
   (∑ p∈n.primeFactors.filter (fun p=>¬(p<P)),Qt ε p (n.factorization p)):=
   (sg n.primeFactors (·<P) _).symm
  rw [had]
  have h1:∑ p∈n.primeFactors.filter (·<P),Qt ε p (n.factorization p)≤
   ∑ p∈n.primeFactors.filter (·<P),bound p:=
   ss fun p hp=>by
    have hp':=mm.mp hp
    exact hss p (pr hp'.1) hp'.2 _
  have h1':∑ p∈n.primeFactors.filter (·<P),bound p≤∑ p∈ra P,bound p:=
   sf
    (fun p hp=>mr.mpr (mm.mp hp).2)
    (fun p _ _=>hjR p)
  have h2:∑ p∈n.primeFactors.filter (fun p=>¬(p<P)),Qt ε p (n.factorization p)≤0:=
   Finset.sum_nonpos fun p hp=>by
    have hp':=mm.mp hp
    exact hs2 p (pr hp'.1) (by omega) _
  linarith
 linarith
private def QcD (p:ℕ):ℕ:=
 ceilDiv (Qd*(6*p*p-3*p+2)) (6*p*p*p)
private lemma QbH {p:ℕ} (hp:2≤p):
 lg (1+1/(p:ℝ))≤(QcD p:ℝ)/(Qd:ℝ):=by
 have hpR:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp
 have hY:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have hoz:=Qcn (by positivity : (0 : ℝ)≤1/(p : ℝ))
 have ham:0<6*p*p*p:=by positivity
 have hgV:=QaY (a:=Qd*(6*p*p-3*p+2)) ham
 have hjj:((6*p*p-3*p+2:ℕ):ℝ)=
  6*(p:ℝ)*(p:ℝ)-3*(p:ℝ)+2:=by
  have hle:3*p≤6*p*p:=by nlinarith
  rw [Nat.cast_add,cb hle]
  push_cast; ring
 have hlS:1/(p:ℝ)-(1/(p:ℝ))^2/2+(1/(p:ℝ))^3/3=
  (6*(p:ℝ)*(p:ℝ)-3*(p:ℝ)+2)/(6*(p:ℝ)*(p:ℝ)*(p:ℝ)):=by
  have hp0:(p:ℝ)≠0:=by linarith
  field_simp; ring
 rw [lv hY]
 dsimp only [QcD]
 calc lg (1+1/(p:ℝ))*(Qd:ℝ)≤(1/(p:ℝ)-(1/(p:ℝ))^2/2+(1/(p:ℝ))^3/3)*(Qd:ℝ):=
       ml hoz hY.le
  _=((Qd*(6*p*p-3*p+2):ℕ):ℝ)/((6*p*p*p:ℕ):ℝ):=by
       rw [hlS,Nat.cast_mul,hjj]
       push_cast; ring
  _≤(ceilDiv (Qd*(6*p*p-3*p+2)) (6*p*p*p):ℝ):=hgV
private def QS (p a:ℕ):ℕ:=
 if a==0 then 0
 else if a==1 && p≥11 then QcD p
 else QC 5 (p^(a+1)-1)-Qf 5 (p^a*(p-1))
private lemma Qa8 {p a:ℕ} (hp:p.Prime):
 lg ((σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ))≤(QS p a:ℝ)/(Qd:ℝ):=by
 have hp2:2≤p:=hp.two_le
 dsimp only [QS]
 rcases Nat.eq_zero_or_pos a with rfl | ha
 ·simp
 ·have ha0:(a==0)=false:=by simp [Nat.ne_of_gt ha]
  rw [ha0]; simp only [Bool.false_eq_true,↓reduceIte]
  split_ifs with h1
  ·simp only [Bo,beq_iff_eq,decide_eq_true_eq] at h1
   rcases h1 with ⟨rfl,_⟩
   rw [QE hp]
   have h1p:((p:ℝ)^(1+1)-1)/((p:ℝ)^1*((p:ℝ)-1))=1+1/(p:ℝ):=by
    have hpR:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp2
    have hp0:(p:ℝ)≠0:=by linarith
    have ha3:(p:ℝ)-1≠0:=by linarith
    field_simp; ring
   rw [h1p]
   exact QbH hp2
  ·rw [QE hp]
   have hjJ:1≤p^(a+1)-1:=by
    have:4≤p^(a+1):=by
     calc 4=2^2:=by norm_num
      _≤p^(a+1):=Nat.pow_le_pow_left hp2 2 |>.trans
       (Nat.pow_le_pow_right (by omega) (by omega))
    omega
   have hkh:1≤p^a*(p-1):=by
    have:1≤p^a:=Nat.one_le_pow _ _ (by omega)
    have:1≤p-1:=by omega
    nlinarith
   have hhi:=Qbv 5 hjJ
   have hlo:=QV 5 hkh
   have hja:((p^(a+1)-1:ℕ):ℝ)=(p:ℝ)^(a+1)-1:=by
    rw [cb (Nat.one_le_pow _ _ (by omega))]; push_cast; rfl
   have hjw:((p^a*(p-1):ℕ):ℝ)=(p:ℝ)^a*((p:ℝ)-1):=by
    rw [Nat.cast_mul,cb (by omega : 1≤p)]; push_cast; rfl
   rw [hja] at hhi
   rw [hjw] at hlo
   have hdd:(0:ℝ)<(p:ℝ)^(a+1)-1:=by
    have:(1:ℝ)<(p:ℝ)^(a+1):=ow (by exact_mod_cast hp.one_lt) (by omega)
    linarith
   have hbY:(0:ℝ)<(p:ℝ)^a*((p:ℝ)-1):=by
    have:(1:ℝ)<(p:ℝ):=by exact_mod_cast hp.one_lt
    positivity
   rw [ld hdd.ne' hbY.ne']
   have hun:(QC 5 (p^(a+1)-1):ℝ)-(Qf 5 (p^a*(p-1)):ℝ)≤
    ((QC 5 (p^(a+1)-1)-Qf 5 (p^a*(p-1)):ℕ):ℝ):=by
    by_cases hfL:Qf 5 (p^a*(p-1))≤QC 5 (p^(a+1)-1)
    ·rw [cb hfL]
    ·have hqW:QC 5 (p^(a+1)-1)-Qf 5 (p^a*(p-1))=0:=by omega
     rw [hqW,cz]
     have:(QC 5 (p^(a+1)-1):ℝ)<(Qf 5 (p^a*(p-1)):ℝ):=by
      exact_mod_cast (by omega : QC 5 (p^(a+1)-1)<Qf 5 (p^a*(p-1)))
     linarith
   have hY:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
   rw [lv hY]
   rw [lv hY] at hhi
   rw [df hY] at hlo
   linarith
private lemma QbF {eNum eDen p a:ℕ} (hp:p.Prime) (haK:0<eDen):
 Qt ((eNum:ℝ)/(eDen:ℝ)) p a≤
  ((QS p a-(eNum*a*Qf 3 p)/eDen:ℕ):ℝ)/(Qd:ℝ):=by
 have h1:=Qa8 (a:=a) hp
 have h2:=QV 3 (by have:=hp.two_le; omega:1≤p)
 have hY:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have hdT:(((eNum*a*Qf 3 p)/eDen:ℕ):ℝ)≤
  ((eNum:ℝ)/(eDen:ℝ))*(a:ℝ)*(Qf 3 p:ℝ):=by
  refine (Qb3 _ _).trans_eq ?_
  push_cast; ring
 have hmul:((eNum:ℝ)/(eDen:ℝ))*(a:ℝ)*(Qf 3 p:ℝ)≤
  ((eNum:ℝ)/(eDen:ℝ))*(a:ℝ)*lg (p:ℝ)*(Qd:ℝ):=by
  have hbn:0≤((eNum:ℝ)/(eDen:ℝ))*(a:ℝ):=by positivity
  have h2':(Qf 3 p:ℝ)≤lg (p:ℝ)*(Qd:ℝ):=by rwa [df hY] at h2
  nlinarith
 have hE:(QS p a:ℝ)-(((eNum*a*Qf 3 p)/eDen:ℕ):ℝ)≤
  ((QS p a-(eNum*a*Qf 3 p)/eDen:ℕ):ℝ):=by
  by_cases hfL:(eNum*a*Qf 3 p)/eDen≤QS p a
  ·rw [cb hfL]
  ·rw [Nat.sub_eq_zero_of_le (by omega),cz]
   have:(QS p a:ℝ)<(((eNum*a*Qf 3 p)/eDen:ℕ):ℝ):=by
    exact_mod_cast (by omega : QS p a<(eNum*a*Qf 3 p)/eDen)
   linarith
 dsimp only [Qt]
 rw [lv hY]
 rw [lv hY] at h1
 linarith
private lemma Qdi {ε:ℝ} {p a:ℕ} (hp:p.Prime) (hε:0≤ε):
 Qt ε p a≤1:=by
 dsimp only [Qt]
 have hlt:=Qcg (a:=a) hp
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have hqa:(p:ℝ)/((p:ℝ)-1)≤2:=by
  rw [df (by linarith)]; linarith
 have haw:0<(σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ):=by
  rw [QE hp]
  have h1:(1:ℝ)<(p:ℝ)^(a+1):=ow (by linarith) (s9 a)
  have h2:(0:ℝ)<(p:ℝ)^a*((p:ℝ)-1):=mul_pos (by positivity) (by linarith)
  exact d0 (by linarith) h2
 have haA:lg ((σ 1 (p^a):ℝ)/((p^a:ℕ):ℝ))≤lg 2:=
  ll haw (hlt.le.trans hqa)
 have hsg:lg 2<1:=by linarith [l7]
 have hts:0≤lg (p:ℝ):=ln (by linarith)
 have hkg:0≤ε*(a:ℝ)*lg (p:ℝ):=by positivity
 linarith
private def QaZ (eNum eDen p lpLo:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>Qd
 | fuel+1,a,pa,best=>
  let val:=QS p a-(eNum*a*lpLo)/eDen
  let best':=max best val
  if (p-1)*eDen*Qd≤eNum*lpLo*p*(pa-1) then best'
  else QaZ eNum eDen p lpLo fuel (a+1) (pa*p) best'
private def Qe (eNum eDen p:ℕ):ℕ:=
 if Qaa p then
  let lpLo:=Qf 3 p
  if eDen*Qd≤eNum*lpLo*p then 0
  else if eDen*Qd≤eNum*lpLo*p*(p+1) then
   QS p 1-(eNum*lpLo)/eDen
  else QaZ eNum eDen p lpLo 25 1 (p*p) 0
 else 0
private lemma QaF {eNum eDen p a0:ℕ} (hp:p.Prime) (haK:0<eDen)
 (hcv:(p-1)*eDen*Qd≤eNum*Qf 3 p*p*(p^(a0+1)-1)):
 lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)))≤
  ((eNum:ℝ)/(eDen:ℝ))*lg (p:ℝ):=by
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have hY:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have ham:(0:ℝ)<(p:ℝ)*((p:ℝ)^(a0+1)-1):=by
  have:(1:ℝ)<(p:ℝ)^(a0+1):=ow (by linarith) (s9 a0)
  nlinarith
 have ha8:lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)))≤
  ((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)):=by
  have ho3:0≤((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)):=
   dn (by linarith) ham.le
  have:=lu (by linarith : (0 : ℝ)<1+((p : ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1)))
  linarith
 have hq0:=QV 3 (by have:=hp.two_le; omega:1≤p)
 have hoc:((p:ℝ)-1)*(eDen:ℝ)*(Qd:ℝ)≤
  (eNum:ℝ)*(Qf 3 p:ℝ)*(p:ℝ)*((p:ℝ)^(a0+1)-1):=by
  have hR:(((p-1)*eDen*Qd:ℕ):ℝ)≤
   ((eNum*Qf 3 p*p*(p^(a0+1)-1):ℕ):ℝ):=by exact_mod_cast hcv
  rw [Nat.cast_mul,Nat.cast_mul,cb (by have:=hp.two_le; omega:1≤p)] at hR
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
   cb (Nat.one_le_pow _ _ hp.pos),Nat.cast_pow] at hR
  simpa using hR
 have hkX:(Qf 3 p:ℝ)≤lg (p:ℝ)*(Qd:ℝ):=by
  rwa [df hY] at hq0
 have hoI:((p:ℝ)-1)*(eDen:ℝ)*(Qd:ℝ)≤
  (eNum:ℝ)*lg (p:ℝ)*(Qd:ℝ)*((p:ℝ)*((p:ℝ)^(a0+1)-1)):=by
  have hbn:0≤(eNum:ℝ)*((p:ℝ)*((p:ℝ)^(a0+1)-1)):=by positivity
  calc ((p:ℝ)-1)*(eDen:ℝ)*(Qd:ℝ)≤(eNum:ℝ)*(Qf 3 p:ℝ)*(p:ℝ)*((p:ℝ)^(a0+1)-1):=hoc
   _=(Qf 3 p:ℝ)*((eNum:ℝ)*((p:ℝ)*((p:ℝ)^(a0+1)-1))):=by ring
   _≤(lg (p:ℝ)*(Qd:ℝ))*((eNum:ℝ)*((p:ℝ)*((p:ℝ)^(a0+1)-1))):=
        ml hkX hbn
   _=(eNum:ℝ)*lg (p:ℝ)*(Qd:ℝ)*((p:ℝ)*((p:ℝ)^(a0+1)-1)):=by ring
 have hh8:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a0+1)-1))≤
  ((eNum:ℝ)/(eDen:ℝ))*lg (p:ℝ):=by
  have hfx:(0:ℝ)<(eDen:ℝ):=by positivity
  rw [df ham,dm,dm,lv hfx]
  nlinarith
 exact ha8.trans hh8
private lemma QcJ {eNum eDen p:ℕ} (hp:p.Prime) (haK:0<eDen):
 ∀ fuel a (best:ℕ),
  (∀ b<a,Qt ((eNum:ℝ)/(eDen:ℝ)) p b≤(best:ℝ)/(Qd:ℝ))→
  ∀ b,Qt ((eNum:ℝ)/(eDen:ℝ)) p b≤
   (QaZ eNum eDen p (Qf 3 p) fuel a (p^(a+1)) best:ℝ)/(Qd:ℝ):=by
 intro fuel
 induction fuel with
 | zero=>
  intro a best _ b
  dsimp only [QaZ]
  have hY:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
  rw [div_self hY.ne']
  exact Qdi hp (by positivity)
 | succ fuel ih=>
  intro a best heU b
  dsimp only [QaZ]
  have hY:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
  have hfk:∀ c<a+1,Qt ((eNum:ℝ)/(eDen:ℝ)) p c≤
   ((max best (QS p a-(eNum*a*Qf 3 p)/eDen):ℕ):ℝ)/(Qd:ℝ):=by
   intro c hc
   rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
   ·exact (heU c hlt).trans (dd (by exact_mod_cast le_max_left _ _) hY.le)
   ·exact (QbF hp haK).trans
     (dd (by exact_mod_cast le_max_right _ _) hY.le)
  split_ifs with hcv
  ·by_cases hba:b<a+1
   ·exact hfk b hba
   ·have hrY:=QU hp (QaF hp haK hcv) b (by omega)
    exact hrY.trans (hfk a (Nat.lt_succ_self a))
  ·have hpow:p^(a+1)*p=p^(a+1+1):=(pow_succ p (a+1)).symm
   rw [hpow]
   exact ih (a+1) _ hfk b
private lemma Qcs {eNum eDen p:ℕ} (hp:p.Prime) (haK:0<eDen) (a:ℕ):
 Qt ((eNum:ℝ)/(eDen:ℝ)) p a≤(Qe eNum eDen p:ℝ)/(Qd:ℝ):=by
 dsimp only [Qe]
 rw [Qbw hp,if_pos rfl]
 split_ifs with h0 h1
 ·have hcv:(p-1)*eDen*Qd≤eNum*Qf 3 p*p*(p^(0+1)-1):=by
   simp only [ze,pow_one]
   have:=Nat.mul_le_mul_left (p-1) h0
   nlinarith
  have hle:=QU hp (QaF hp haK hcv) a (Nat.zero_le a)
  rw [QaV] at hle
  simpa using hle
 ·have hcv:(p-1)*eDen*Qd≤eNum*Qf 3 p*p*(p^(1+1)-1):=by
   have hsq:(p-1)*(p+1)=p^2-1:=by
    have hp2:=hp.two_le
    have hle:p≤p*p:=Nat.le_mul_self p
    calc (p-1)*(p+1)=(p-1)*p+(p-1):=by ring
     _=p*p-p+(p-1):=by rw [Nat.sub_mul,om]
     _=p^2-1:=by rw [sq]; omega
   have hmul:=Nat.mul_le_mul_left (p-1) h1
   calc (p-1)*eDen*Qd=(p-1)*(eDen*Qd):=by ring
    _≤(p-1)*(eNum*Qf 3 p*p*(p+1)):=hmul
    _=eNum*Qf 3 p*p*((p-1)*(p+1)):=by ring
    _=eNum*Qf 3 p*p*(p^(1+1)-1):=by rw [hsq]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  ·rw [QaV]; positivity
  ·have hle:=QU hp (QaF hp haK hcv) a ha
   refine hle.trans ?_
   simpa [m0] using QbF (eNum:=eNum) (a:=1) hp haK
 ·have hpow:p*p=p^(1+1):=by ring
  rw [hpow]
  refine QcJ hp haK 25 1 0 ?_ a
  intro b hb
  have hb0:b=0:=by omega
  subst hb0
  rw [QaV]; simp
private lemma Qcw (c ε:ℝ):
 ConvexOn ℝ (Io (ep 1))
  (fun u=>c+ε*u-(eu+lg (lg u))):=by
 let h:ℝ→ℝ:=fun u=>c+ε*u-(eu+lg (lg u))
 have hd1:∀ u∈Io (ep 1),Ha h (ε-1/(u*lg u)) u:=by
  intro u hu
  have he:ep 1<u:=mo.mp hu
  have hu0:0<u:=(eo 1).trans he
  have hlu:1<lg u:=by
   have:=Real.log_lt_log (eo 1) he
   rwa [lx] at this
  have hqk:Ha lg u⁻¹ u:=ah hu0.ne'
  have hem:Ha (fun x=>lg (lg x)) ((lg u)⁻¹*u⁻¹) u:=
   (ah (by linarith : lg u≠0)).comp u hqk
  have haL:Ha (fun x=>c+ε*x) ε u:=by
   simpa using ((aa u).const_mul ε).const_add c
  refine (haL.sub (hem.const_add eu)).congr_deriv ?_
  field_simp [hu0.ne',(by linarith : lg u≠0)]
 have hd2:∀ u∈Io (ep 1),
  Ha (fun x=>ε-1/(x*lg x))
   ((lg u+1)/(u*lg u)^2) u:=by
  intro u hu
  have he:ep 1<u:=mo.mp hu
  have hu0:0<u:=(eo 1).trans he
  have hlu:1<lg u:=by
   have:=Real.log_lt_log (eo 1) he
   rwa [lx] at this
  have hah:Ha (fun x=>x*lg x) (lg u+1) u:=by
   have h1:=(aa u).mul (ah hu0.ne')
   refine h1.congr_deriv ?_
   simp [mul_inv_cancel₀ hu0.ne',add_comm]
  have hinv:Ha (fun x=>(x*lg x)⁻¹)
   (-(lg u+1)/(u*lg u)^2) u:=
   hah.inv (mn hu0.ne' (by linarith))
  have hE:Ha (fun x=>ε-(x*lg x)⁻¹)
   ((lg u+1)/(u*lg u)^2) u:=by
   refine (hinv.const_sub ε).congr_deriv ?_
   ring
  refine hE.congr_of_eventuallyEq (Fi fun x=>?_)
  simp [oe]
 have hcV:∀ u∈Io (ep 1),de h u=ε-1/(u*lg u):=
  fun u hu=>(hd1 u hu).deriv
 have hcQ:∀ u∈Io (ep 1),
  Ha (de h) ((lg u+1)/(u*lg u)^2) u:=by
  intro u hu
  have heq:de h=ᶠ[𝓝 u] (fun x=>ε-1/(x*lg x)):=by
   filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
   exact hcV x hx
  exact (hd2 u hu).congr_of_eventuallyEq heq
 apply convexOn_of_deriv2_nonneg (convex_Ioi (ep 1))
 ·exact fun u hu=>(hd1 u hu).continuousAt.continuousWithinAt
 ·exact fun u hu=>(hd1 u (iu hu)).differentiableAt.differentiableWithinAt
 ·exact fun u hu=>(hcQ u (iu hu)).differentiableAt.differentiableWithinAt
 ·intro u hu
  have hu':=iu hu
  have he:ep 1<u:=mo.mp hu'
  have hlu:1<lg u:=by
   have:=Real.log_lt_log (eo 1) he
   rwa [lx] at this
  change 0≤de (de h) u
  rw [(hcQ u hu').deriv]
  positivity
private lemma QbP {c ε U V u:ℝ}
 (hd4:ep 1<U) (hUu:U≤u) (huV:u≤V)
 (hU:c+ε*U-(eu+lg (lg U))<0)
 (hV:c+ε*V-(eu+lg (lg V))<0):
 c+ε*u-(eu+lg (lg u))<0:=by
 rcases eq_or_lt_of_le (hUu.trans huV) with rfl | hUV
 ·have:u=U:=le_antisymm huV hUu
  rwa [this]
 ·set t:=(u-U)/(V-U)
  have ht0:0≤t:=dn (by linarith) (by linarith)
  have ht1:t≤1:=(div_le_one (by linarith)).mpr (by linarith)
  have hed:0≤1-t:=by linarith
  have hl8:(1-t)*U+t*V=u:=by
   dsimp only [t]
   have hne:V-U≠0:=by linarith
   field_simp; ring
  have hct:=(Qcw c ε).2
   (mo.mpr hd4) (mo.mpr (hd4.trans hUV)) hed ht0 (by ring)
  simp only [sm] at hct
  rw [hl8] at hct
  have hlt:(1-t)*(c+ε*U-(eu+lg (lg U)))+
   t*(c+ε*V-(eu+lg (lg V)))<0:=by
   rcases eq_or_lt_of_le ht0 with hlr | hlr
   ·rw [←hlr]; linarith
   ·have h1:(1-t)*(c+ε*U-(eu+lg (lg U)))≤0:=
     mul_nonpos_of_nonneg_of_nonpos hed hU.le
    have h2:t*(c+ε*V-(eu+lg (lg V)))<0:=
     mul_neg_of_pos_of_neg hlr hV
    linarith
  exact hct.trans_lt hlt
private def QaQ (uNum uDen:ℕ):ℕ:=
 let L:=Qf 5 uNum-QC 5 uDen
 Qf 5 L-QC 5 Qd
private lemma Qdh {uNum uDen:ℕ} (hhH:1≤uNum) (hhK:1≤uDen)
 (hL:QC 5 uDen<Qf 5 uNum)
 (hL2:QC 5 Qd≤Qf 5 (Qf 5 uNum-QC 5 uDen)):
 (QaQ uNum uDen:ℝ)/(Qd:ℝ)≤
  lg (lg ((uNum:ℝ)/(uDen:ℝ))):=by
 set L:=Qf 5 uNum-QC 5 uDen
 have hrc:1≤L:=by omega
 have hY:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have hlQ:(L:ℝ)/(Qd:ℝ)≤lg ((uNum:ℝ)/(uDen:ℝ)):=by
  have ha:=QV 5 hhH
  have hb:=Qbv 5 hhK
  rw [ld (by positivity) (by positivity)]
  have hcast:(L:ℝ)=(Qf 5 uNum:ℝ)-(QC 5 uDen:ℝ):=
   cb (by omega)
  rw [hcast,sub_div]
  linarith
 have hvI:=QV 5 hrc
 have hvx:=Qbv 5 (by dsimp only [Qd]; omega:1≤Qd)
 have hk6:(QaQ uNum uDen:ℝ)/(Qd:ℝ)≤
  lg ((L:ℝ)/(Qd:ℝ)):=by
  rw [ld (by positivity) hY.ne']
  dsimp only [QaQ]
  rw [cb hL2,sub_div]
  linarith
 exact hk6.trans (ll (by positivity) hlQ)
private def QaX (eNum eDen C uNum uDen:ℕ):Bool:=
 decide (1≤uNum) && decide (1≤uDen) && decide (3*uDen≤uNum) &&
 decide (QC 5 uDen<Qf 5 uNum) &&
 decide (QC 5 Qd≤Qf 5 (Qf 5 uNum-QC 5 uDen)) &&
 decide (C+ceilDiv (Qd*eNum*uNum) (eDen*uDen)<57719000+QaQ uNum uDen)
private lemma Qbt {eNum eDen C uNum uDen:ℕ} (haK:0<eDen)
 (hok:QaX eNum eDen C uNum uDen=true):
 ep 1<(uNum:ℝ)/(uDen:ℝ)∧
 (C:ℝ)/(Qd:ℝ)+((eNum:ℝ)/(eDen:ℝ))*((uNum:ℝ)/(uDen:ℝ))-
  (eu+lg (lg ((uNum:ℝ)/(uDen:ℝ))))<0:=by
 dsimp only [QaX] at hok
 rw [Bo,Bo,Bo,Bo,Bo] at hok
 have hhH:1≤uNum:=oi hok.1.1.1.1.1
 have hhK:1≤uDen:=oi hok.1.1.1.1.2
 have h3u:3*uDen≤uNum:=oi hok.1.1.1.2
 have hL1:QC 5 uDen<Qf 5 uNum:=oi hok.1.1.2
 have hL2:QC 5 Qd≤Qf 5 (Qf 5 uNum-QC 5 uDen):=
  oi hok.1.2
 have hfL:C+ceilDiv (Qd*eNum*uNum) (eDen*uDen)<57719000+QaQ uNum uDen:=
  oi hok.2
 have hY:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have hih:(0:ℝ)<(uDen:ℝ):=by positivity
 have hq3:ep 1<(uNum:ℝ)/(uDen:ℝ):=by
  have h3:(3:ℝ)≤(uNum:ℝ)/(uDen:ℝ):=by
   rw [lv hih]; exact_mod_cast h3u
  exact el.trans_le (by linarith)
 refine ⟨hq3,?_⟩
 have hll:=Qdh hhH hhK hL1 hL2
 have hew:(57719000:ℝ)/(Qd:ℝ)<eu:=by
  have:=Qa5
  dsimp only [Qd]; norm_num at this ⊢; linarith
 have he4:((eNum:ℝ)/(eDen:ℝ))*((uNum:ℝ)/(uDen:ℝ))≤
  (ceilDiv (Qd*eNum*uNum) (eDen*uDen):ℝ)/(Qd:ℝ):=by
  have hfN:0<eDen*uDen:=Nat.mul_pos haK (by omega)
  have hgV:=QaY (a:=Qd*eNum*uNum) hfN
  rw [lv hY]
  refine lr ?_ hgV
  push_cast
  have:(eDen:ℝ)≠0:=by positivity
  have:(uDen:ℝ)≠0:=hih.ne'
  field_simp; exact le_rfl
 have hqN:(C:ℝ)/(Qd:ℝ)+(ceilDiv (Qd*eNum*uNum) (eDen*uDen):ℝ)/(Qd:ℝ)<
  (57719000:ℝ)/(Qd:ℝ)+(QaQ uNum uDen:ℝ)/(Qd:ℝ):=by
  rw [←add_div,←add_div]
  exact div_lt_div_of_pos_right (by exact_mod_cast hfL) hY
 have h1:(C:ℝ)/(Qd:ℝ)+((eNum:ℝ)/(eDen:ℝ))*((uNum:ℝ)/(uDen:ℝ))<
  eu+lg (lg ((uNum:ℝ)/(uDen:ℝ))):=
  calc (C:ℝ)/(Qd:ℝ)+((eNum:ℝ)/(eDen:ℝ))*((uNum:ℝ)/(uDen:ℝ))≤(C:ℝ)/(Qd:ℝ)+(ceilDiv (Qd*eNum*uNum) (eDen*uDen):ℝ)/(Qd:ℝ):=
        add_le_add le_rfl he4
   _<(57719000:ℝ)/(Qd:ℝ)+(QaQ uNum uDen:ℝ)/(Qd:ℝ):=hqN
   _<eu+lg (lg ((uNum:ℝ)/(uDen:ℝ))):=
        add_lt_add_of_lt_of_le hew hll
 exact sub_neg.mpr h1
private lemma QB {eNum eDen P C:ℕ} (uNum uDen vNum vDen:ℕ)
 (haK:0<eDen) (hP:2≤P)
 (hol:eDen*Qd≤eNum*Qf 3 P*P)
 (hsum:∑ p∈ra P,Qe eNum eDen p≤C)
 (hu:QaX eNum eDen C uNum uDen=true)
 (hv:QaX eNum eDen C vNum vDen=true)
 {n:ℕ} (hn:1≤n)
 (hlo:(uNum:ℝ)/(uDen:ℝ)≤lg (n:ℝ))
 (hhi:lg (n:ℝ)≤(vNum:ℝ)/(vDen:ℝ)):
 (σ 1 n:ℝ)<ep eu*(n:ℝ)*lg (lg (n:ℝ)):=by
 have hY:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have hqX:1≤((eNum:ℝ)/(eDen:ℝ))*(P:ℝ)*lg (P:ℝ):=by
  have hlM:=QV 3 (by omega : 1≤P)
  have hkX:(Qf 3 P:ℝ)≤lg (P:ℝ)*(Qd:ℝ):=by
   rwa [df hY] at hlM
  have hqU:(eDen:ℝ)*(Qd:ℝ)≤(eNum:ℝ)*(Qf 3 P:ℝ)*(P:ℝ):=by
   exact_mod_cast hol
  have hbn:0≤(eNum:ℝ)*(P:ℝ):=by positivity
  have hbw:(eDen:ℝ)*(Qd:ℝ)≤
   (eNum:ℝ)*lg (P:ℝ)*(Qd:ℝ)*(P:ℝ):=by
   calc (eDen:ℝ)*(Qd:ℝ)≤(eNum:ℝ)*(Qf 3 P:ℝ)*(P:ℝ):=hqU
    _=(Qf 3 P:ℝ)*((eNum:ℝ)*(P:ℝ)):=by ring
    _≤(lg (P:ℝ)*(Qd:ℝ))*((eNum:ℝ)*(P:ℝ)):=
         ml hkX hbn
    _=(eNum:ℝ)*lg (P:ℝ)*(Qd:ℝ)*(P:ℝ):=by ring
  have hfx:(0:ℝ)<(eDen:ℝ):=by positivity
  rw [dm,dm,lv hfx]
  nlinarith
 have htI:lg ((σ 1 n:ℝ)/(n:ℝ))≤
  (C:ℝ)/(Qd:ℝ)+((eNum:ℝ)/(eDen:ℝ))*lg (n:ℝ):=by
  have h1:=QbS hn (P:=P) (ε:=(eNum:ℝ)/(eDen:ℝ))
   (bound:=fun p=>(Qe eNum eDen p:ℝ)/(Qd:ℝ))
   (fun p hp _ a=>Qcs hp haK a)
   (fun p hp hPp a=>Qcp hp hP hPp (by positivity) hqX a)
   (fun _=>by positivity)
  have h2:∑ p∈ra P,(Qe eNum eDen p:ℝ)/(Qd:ℝ)≤
   (C:ℝ)/(Qd:ℝ):=by
   rw [←Finset.sum_div]
   gcongr
   exact_mod_cast hsum
  linarith
 obtain ⟨hd4,hpL⟩:=Qbt haK hu
 obtain ⟨_,hnO⟩:=Qbt haK hv
 have hqz:=QbP hd4 hlo hhi hpL hnO
 have heD:lg ((σ 1 n:ℝ)/(n:ℝ))<
  eu+lg (lg (lg (n:ℝ))):=by linarith
 have hf3:0<lg (lg (n:ℝ)):=by
  have h1:1<lg (n:ℝ):=by
   have:(1:ℝ)<ep 1:=Real.one_lt_exp_iff.mpr zero_lt_one
   linarith [hd4.trans_le hlo]
  exact l0 h1
 have haw:0<(σ 1 n:ℝ)/(n:ℝ):=by
  have h1:1≤σ 1 n:=by
   rw [ArithmeticFunction.sigma_apply]
   simp only [pow_one]
   exact Finset.single_le_sum (f:=fun d:ℕ=>d) (fun _ _=>Nat.zero_le _)
    (Nat.one_mem_divisors.mpr (by omega))
  exact d0 (by exact_mod_cast h1) (by positivity)
 have hc7:(σ 1 n:ℝ)/(n:ℝ)<
  ep eu*lg (lg (n:ℝ)):=by
  have:=Real.exp_lt_exp.mpr heD
  rwa [Real.exp_log haw,Real.exp_add,Real.exp_log hf3] at this
 have hX:(0:ℝ)<(n:ℝ):=by positivity
 rw [div_lt_iff₀ hX] at hc7
 linarith
private lemma Qq {f:ℕ→ℕ} {P d:ℕ} (hP:P≤2^d):
 ∑ p∈ra P,f p≤ QG f d 0:=by
 rw [QcT]
 simp only [Nat.zero_add]
 exact Finset.sum_le_sum_of_subset (Finset.range_mono hP)
private lemma Ql {f:ℕ→ℕ} {a d:ℕ}:
 ∑ p∈ra (a+2^d),f p=(∑ p∈ra a,f p)+QG f d a:=by
 rw [Finset.sum_range_add,QcT]
private lemma Qae {f:ℕ→ℕ} {P Q:ℕ} (hPQ:P≤Q):
 ∑ p∈ra P,f p≤∑ p∈ra Q,f p:=
 Finset.sum_le_sum_of_subset (Finset.range_mono hPQ)
private lemma QdE:∑ p∈ra 12,Qe 3419 100000 p≤105854602:=
 (Qq (d:=4) (by norm_num)).trans (by decide)
private lemma QdK:∑ p∈ra 22,Qe 31 2000 p≤133734932:=
 (Qq (d:=5) (by norm_num)).trans (by decide)
private lemma QdC:∑ p∈ra 44,Qe 1509 250000 p≤161828742:=
 (Qq (d:=6) (by norm_num)).trans (by decide)
private lemma QdL:∑ p∈ra 91,Qe 2457 1000000 p≤184232716:=
 (Qq (d:=7) (by norm_num)).trans (by decide)
private lemma QdN:∑ p∈ra 172,Qe 567 500000 p≤200848412:=
 (Qq (d:=8) (by norm_num)).trans (by decide)
private lemma QdM:∑ p∈ra 305,Qe 1437 2500000 p≤213810963:=
 (Qq (d:=9) (by norm_num)).trans (by decide)
private lemma QdO:∑ p∈ra 501,Qe 1609 5000000 p≤223714883:=
 (Qq (d:=9) (by norm_num)).trans (by decide)
private lemma QdI:∑ p∈ra 781,Qe 481 2500000 p≤231839360:=
 (Qq (d:=10) (by norm_num)).trans (by decide)
private lemma QdJ:∑ p∈ra 1197,Qe 1179 10000000 p≤239086639:=by
 refine (Qae (Q:=1024+2^8) (by norm_num)).trans ?_
 rw [Ql]
 have h0:∑ p∈ra 1024,Qe 1179 10000000 p≤238896025:=
  (Qq (d:=10) (by norm_num)).trans (by decide)
 have h1:QG (Qe 1179 10000000) 8 1024≤190614:=by decide
 omega
private lemma QdD:∑ p∈ra 1737,Qe 193 2500000 p≤244993406:=by
 refine (Qae (Q:=1024+2^10) (by norm_num)).trans ?_
 rw [Ql]
 have h0:∑ p∈ra 1024,Qe 193 2500000 p≤243179284:=
  (Qq (d:=10) (by norm_num)).trans (by decide)
 have h1:QG (Qe 193 2500000) 10 1024≤1814122:=by decide
 omega
private lemma QdG:∑ p∈ra 2393,Qe 1343 25000000 p≤249797744:=by
 refine (Qae (Q:=(1024+2^10)+2^9) (by norm_num)).trans ?_
 rw [Ql,Ql]
 have h0:∑ p∈ra 1024,Qe 1343 25000000 p≤245675262:=
  (Qq (d:=10) (by norm_num)).trans (by decide)
 have h1:QG (Qe 1343 25000000) 10 1024≤3956245:=by decide
 have h2:QG (Qe 1343 25000000) 9 (1024+2^10)≤166237:=by decide
 omega
private lemma QdH:∑ p∈ra 3259,Qe 1897 50000000 p≤254224083:=by
 refine (Qae (Q:=((1024+2^10)+2^10)+2^8) (by norm_num)).trans ?_
 rw [Ql,Ql,Ql]
 have h0:∑ p∈ra 1024,Qe 1897 50000000 p≤247375011:=
  (Qq (d:=10) (by norm_num)).trans (by decide)
 have h1:QG (Qe 1897 50000000) 10 1024≤5536719:=by decide
 have h2:QG (Qe 1897 50000000) 10 (1024+2^10)≤1292774:=by decide
 have h3:QG (Qe 1897 50000000) 8 ((1024+2^10)+2^10)≤19579:=by decide
 omega
private lemma QdB:∑ p∈ra 4243,Qe 1411 50000000 p≤257852423:=by
 refine (Qae (Q:=(((1024+2^10)+2^10)+2^10)+2^8) (by norm_num)).trans ?_
 rw [Ql,Ql,Ql,Ql]
 have h0:∑ p∈ra 1024,Qe 1411 50000000 p≤248435203:=
  (Qq (d:=10) (by norm_num)).trans (by decide)
 have h1:QG (Qe 1411 50000000) 10 1024≤6510234:=by decide
 have h2:QG (Qe 1411 50000000) 10 (1024+2^10)≤2283255:=by decide
 have h3:QG (Qe 1411 50000000) 10 ((1024+2^10)+2^10)≤616209:=by decide
 have h4:QG (Qe 1411 50000000) 8 (((1024+2^10)+2^10)+2^10)≤7522:=by decide
 omega
private lemma QdF:∑ p∈ra 5466,Qe 1063 50000000 p≤261214655:=by
 refine (Qae (Q:=((((1024+2^10)+2^10)+2^10)+2^10)+2^9) (by norm_num)).trans ?_
 rw [Ql,Ql,Ql,
  Ql,Ql]
 have h0:∑ p∈ra 1024,Qe 1063 50000000 p≤249204900:=
  (Qq (d:=10) (by norm_num)).trans (by decide)
 have h1:QG (Qe 1063 50000000) 10 1024≤7207330:=by decide
 have h2:QG (Qe 1063 50000000) 10 (1024+2^10)≤2992490:=by decide
 have h3:QG (Qe 1063 50000000) 10 ((1024+2^10)+2^10)≤1328137:=by decide
 have h4:QG (Qe 1063 50000000) 10 (((1024+2^10)+2^10)+2^10)≤459919:=by decide
 have h5:QG (Qe 1063 50000000) 9 ((((1024+2^10)+2^10)+2^10)+2^10)≤21879:=by decide
 omega
private lemma Qdp {n:ℕ} (hn:10080≤n) (hhi:lg (n:ℝ)≤6000):
 (σ 1 n:ℝ)<ep eu*(n:ℝ)*lg (lg (n:ℝ)):=by
 have hn1:1≤n:=by omega
 have hso:(9218:ℝ)/(1000:ℝ)≤lg (n:ℝ):=by
  have h1:=QV 5 (by omega : 1≤10080)
  have h2:921800000≤Qf 5 10080:=by decide
  have h2R:(921800000:ℝ)≤(Qf 5 10080:ℝ):=by exact_mod_cast h2
  have hM:(Qd:ℝ)=100000000:=by dsimp only [Qd]; norm_num
  rw [hM] at h1
  have hpE:(10080:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  have hao:=ll (by norm_num : (0 : ℝ)<10080) hpE
  have hc:((10080:ℕ):ℝ)=(10080:ℝ):=by norm_num
  rw [hc] at h1
  linarith
 set u:=lg (n:ℝ)
 by_cases h1:u≤(759:ℝ)/50
 ·exact QB 9218 1000 759 50 (by omega) (by omega) (by decide) QdE (by decide) (by decide) hn1 hso h1
 by_cases h2:u≤(1489:ℝ)/50
 ·exact QB 759 50 1489 50 (by omega) (by omega) (by decide) QdK (by decide) (by decide) hn1 (by linarith) h2
 by_cases h3:u≤(629:ℝ)/10
 ·exact QB 1489 50 629 10 (by omega) (by omega) (by decide) QdC (by decide) (by decide) hn1 (by linarith) h3
 by_cases h4:u≤(637:ℝ)/5
 ·exact QB 629 10 637 5 (by omega) (by omega) (by decide) QdL (by decide) (by decide) hn1 (by linarith) h4
 by_cases h5:u≤(233:ℝ)/1
 ·exact QB 637 5 233 1 (by omega) (by omega) (by decide) QdN (by decide) (by decide) hn1 (by linarith) (by simpa using h5)
 by_cases h6:u≤(395:ℝ)/1
 ·exact QB 233 1 395 1 (by omega) (by omega) (by decide) QdM (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h6)
 by_cases h7:u≤(636:ℝ)/1
 ·exact QB 395 1 636 1 (by omega) (by omega) (by decide) QdO (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h7)
 by_cases h8:u≤(974:ℝ)/1
 ·exact QB 636 1 974 1 (by omega) (by omega) (by decide) QdI (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h8)
 by_cases h9:u≤(1458:ℝ)/1
 ·exact QB 974 1 1458 1 (by omega) (by omega) (by decide) QdJ (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h9)
 by_cases h10:u≤(2072:ℝ)/1
 ·exact QB 1458 1 2072 1 (by omega) (by omega) (by decide) QdD (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h10)
 by_cases h11:u≤(2820:ℝ)/1
 ·exact QB 2072 1 2820 1 (by omega) (by omega) (by decide) QdG (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h11)
 by_cases h12:u≤(3785:ℝ)/1
 ·exact QB 2820 1 3785 1 (by omega) (by omega) (by decide) QdH (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h12)
 by_cases h13:u≤(4875:ℝ)/1
 ·exact QB 3785 1 4875 1 (by omega) (by omega) (by decide) QdB (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using h13)
 ·exact QB 4875 1 6000 1 (by omega) (by omega) (by decide) QdF (by decide) (by decide) hn1 (by push_cast; linarith) (by simpa using hhi)
private lemma Qb2 (a:ℕ→ℝ) (f f':ℝ→ℝ):
 ∀ (k:ℕ) {x R:ℝ},1≤x→x≤R→⌊R⌋₊-⌊x⌋₊=k→
  (∀ t∈I1 x R,Ha f (f' t) t)→ Co f' (I1 x R)→
  It (fun t=>(∑ n∈Ic 1 ⌊t⌋₊,a n)*f' t) Me x R∧
  ∑ n∈Ioc ⌊x⌋₊ ⌊R⌋₊,a n*f n=
   (∑ n∈Ic 1 ⌊R⌋₊,a n)*f R-(∑ n∈Ic 1 ⌊x⌋₊,a n)*f x-
   ∫ t in x..R,(∑ n∈Ic 1 ⌊t⌋₊,a n)*f' t:=by
 intro k
 induction k with
 | zero=>
  intro x R hx hxR haj hQ hf'
  have hjh:⌊R⌋₊=⌊x⌋₊:=le_antisymm (by omega) (fo hxR)
  have hae:∀ᵐ t ∂Me,t∈Set.uIoc x R→
   (∑ n∈Ic 1 ⌊t⌋₊,a n)*f' t=(∑ n∈Ic 1 ⌊x⌋₊,a n)*f' t:=by
   have hne:∀ᵐ t ∂Me,t≠R:=by
    rw [ae_iff]; simp
   filter_upwards [hne] with t htR ht
   rw [uo hxR] at ht
   have hdT:⌊t⌋₊=⌊x⌋₊:=le_antisymm
    (by rw [←hjh]; exact fo ht.2) (fo ht.1.le)
   rw [hdT]
  have hnf:It (fun t=>(∑ n∈Ic 1 ⌊x⌋₊,a n)*f' t) Me x R:=
   (hf'.const_mul _).intervalIntegrable_of_Icc hxR
  have hint:It (fun t=>(∑ n∈Ic 1 ⌊t⌋₊,a n)*f' t) Me x R:=
   hnf.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
    (by filter_upwards [hae] with t ht h; exact (ht h).symm))
  have hI:∫ t in x..R,(∑ n∈Ic 1 ⌊t⌋₊,a n)*f' t=
   (∑ n∈Ic 1 ⌊x⌋₊,a n)*(f R-f x):=by
   rw [i9 hae,i1,
    il
     (fun t ht=>hQ t (by rwa [uI hxR] at ht))
     (hf'.intervalIntegrable_of_Icc hxR)]
  refine ⟨hint,?_⟩
  rw [hjh,Finset.Ioc_eq_empty (lt_irrefl _),Finset.sum_empty,hI]
  ring
 | succ k ih=>
  intro x R hx hxR haj hQ hf'
  have hph:⌊x⌋₊<⌊R⌋₊:=by omega
  set m:ℕ:=⌊x⌋₊+1
  have hxm:x<(m:ℝ):=by
   have:=la x; exact_mod_cast this
  have hmR:(m:ℝ)≤R:=by
   have hhm:m≤⌊R⌋₊:=hph
   exact (Nat.cast_le.mpr hhm).trans (fl (by linarith))
  have hlY:⌊(m:ℝ)⌋₊=m:=fa m
  have hbZ:I1 x (m:ℝ)⊆I1 x R:=Set.Icc_subset_Icc_right hmR
  have hcC:I1 (m:ℝ) R⊆I1 x R:=Set.Icc_subset_Icc_left hxm.le
  have hqq:∀ᵐ t ∂Me,t∈Set.uIoc x (m:ℝ)→
   (∑ n∈Ic 1 ⌊t⌋₊,a n)*f' t=(∑ n∈Ic 1 ⌊x⌋₊,a n)*f' t:=by
   have hne:∀ᵐ t ∂Me,t≠(m:ℝ):=by rw [ae_iff]; simp
   filter_upwards [hne] with t htm ht
   rw [uo hxm.le] at ht
   have hrP:t<(m:ℝ):=lt_of_le_of_ne ht.2 htm
   have hdT:⌊t⌋₊=⌊x⌋₊:=le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.floor_lt (by linarith [ht.1])).mpr (by exact_mod_cast hrP)))
    (fo ht.1.le)
   rw [hdT]
  have hn9:It (fun t=>(∑ n∈Ic 1 ⌊x⌋₊,a n)*f' t) Me x (m:ℝ):=
   ((hf'.mono hbZ).const_mul _).intervalIntegrable_of_Icc hxm.le
  have hbm:It (fun t=>(∑ n∈Ic 1 ⌊t⌋₊,a n)*f' t) Me x (m:ℝ):=
   hn9.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
    (by filter_upwards [hqq] with t ht h; exact (ht h).symm))
  have hI1:∫ t in x..(m:ℝ),(∑ n∈Ic 1 ⌊t⌋₊,a n)*f' t=
   (∑ n∈Ic 1 ⌊x⌋₊,a n)*(f m-f x):=by
   rw [i9 hqq,i1,
    il
     (fun t ht=>hQ t (hbZ (by rwa [uI hxm.le] at ht)))
     ((hf'.mono hbZ).intervalIntegrable_of_Icc hxm.le)]
  have ⟨ha9,hI2⟩:=ih (by linarith : (1 : ℝ)≤(m : ℝ)) hmR (by rw [hlY]; omega)
   (fun t ht=>hQ t (hcC ht)) (hf'.mono hcC)
  rw [hlY] at hI2
  refine ⟨hbm.trans ha9,?_⟩
  rw [←ij hbm ha9,hI1]
  have htL:Ioc ⌊x⌋₊ ⌊R⌋₊=insert m (Ioc m ⌊R⌋₊):=by
   ext n; simp only [mem_Ioc,mi]; omega
  have hpF:m∉Ioc m ⌊R⌋₊:=by simp
  have hp7:∑ n∈Ic 1 m,a n=(∑ n∈Ic 1 ⌊x⌋₊,a n)+a m:=
   Finset.sum_Icc_succ_top (by omega : 1≤ m) a
  rw [htL,s7 hpF,hI2,hp7]
  ring
private lemma QcG (a:ℕ→ℝ) (f f':ℝ→ℝ) {x R:ℝ} (hx:1≤x) (hxR:x≤R)
 (hQ:∀ t∈I1 x R,Ha f (f' t) t) (hf':Co f' (I1 x R)):
 ∑ n∈Ioc ⌊x⌋₊ ⌊R⌋₊,a n*f n=
  (∑ n∈Ic 1 ⌊R⌋₊,a n)*f R-(∑ n∈Ic 1 ⌊x⌋₊,a n)*f x-
  ∫ t in x..R,(∑ n∈Ic 1 ⌊t⌋₊,a n)*f' t:=
 (Qb2 a f f' (⌊R⌋₊-⌊x⌋₊) hx hxR rfl hQ hf').2
private noncomputable def Qx (x:ℝ):ℝ:=
 ∑ p∈(Ic 1 ⌊x⌋₊).filter Pr,lg (p:ℝ)
private lemma Qw:Monotone Qb:=by
 intro x y hxy
 dsimp only [Qb]
 exact sf
  (Ib (fo hxy))
  (fun _ _ _=>vo)
private lemma Qar
 (hal:∀ x:ℝ,3000≤x→
  |Qp x-x^2/2+lg (2*p0)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2))
 {t:ℝ} (ht:3400≤t):
 (93/100:ℝ)*t≤Qb t∧Qb t≤(107/100:ℝ)*t:=by
 have ht0:0<t:=by linarith
 have hwf:(76/10:ℝ)≤t^((1:ℝ)/4):=by
  have h1:((76/10:ℝ)^(4:ℕ))≤t:=by norm_num; linarith
  have h2:((76/10:ℝ)^(4:ℝ))^((1:ℝ)/4)≤t^((1:ℝ)/4):=
   rr (by positivity) (by exact_mod_cast h1) (by norm_num)
  rwa [←ru (by norm_num),show (4 : ℝ)*((1 : ℝ)/4)=1 by norm_num,
   r8] at h2
 have hsq:s0 (3/50:ℝ)≤245/1000:=by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num
 have hc5:0<s0 (3/50:ℝ):=Real.sqrt_pos.mpr (by norm_num)
 set h:=2*s0 (3/50:ℝ)*t^((3:ℝ)/4)
 have hdZ:0<h:=by positivity
 have hee:t^((3:ℝ)/4)*t^((1:ℝ)/4)=t:=by
  rw [←ro ht0]; norm_num
 have hgC:t^((3:ℝ)/2)=t^((3:ℝ)/4)*t^((3:ℝ)/4):=by
  rw [←ro ht0]; norm_num
 have hro:h≤t/10:=by
  have h1:2*s0 (3/50:ℝ)≤(76/10:ℝ)/10:=by linarith
  have h2:2*s0 (3/50:ℝ)*t^((3:ℝ)/4)≤
   (t^((1:ℝ)/4)/10)*t^((3:ℝ)/4):=
   ml (by linarith) (by positivity)
  linarith [hee]
 have hsT:3000≤t-h:=by linarith
 have hdf:0<lg (2*p0):=l0 (by linarith [Real.pi_gt_d4])
 have hdX:lg (2*p0)≤21/10:=by
  have hfi:2*p0≤2^(3:ℕ):=by linarith [Real.pi_lt_d4]
  have:=ll (by positivity) hfi
  rw [l4] at this
  push_cast at this
  linarith [l7]
 set s:=s0 (3/50:ℝ)
 have hlL:s*s=3/50:=mq (by norm_num)
 have hmN:h*Qb t≤Qp (t+h)-Qp t:=by
  have haj:Qp (t+h)-Qp t=∫ u in t..(t+h),Qb u:=by
   dsimp only [Qp]
   have h1:=ij
    (Qw.intervalIntegrable (μ:=Me) (a:=0) (b:=t))
    (Qw.intervalIntegrable (μ:=Me) (a:=t) (b:=t+h))
   linarith
  rw [haj]
  calc h*Qb t=∫ _u in t..(t+h),Qb t:=by simp [i4]
   _≤∫ u in t..(t+h),Qb u:=
        i5 (by linarith)
         iI (Qw.intervalIntegrable (μ:=Me))
         (fun u hu=>Qw hu.1)
 have hk7:(t+h)^((3:ℝ)/2)≤(116/100:ℝ)*t^((3:ℝ)/2):=by
  have h1:t+h≤(11/10:ℝ)*t:=by linarith
  have h2:(t+h)^((3:ℝ)/2)≤((11/10:ℝ)*t)^((3:ℝ)/2):=
   rr (by linarith) h1 (by norm_num)
  rw [Real.mul_rpow (by norm_num) ht0.le] at h2
  have h11:(11/10:ℝ)^((3:ℝ)/2)≤116/100:=by
   rw [show ((3:ℝ)/2)=(3:ℝ)*(1/2) by norm_num,ru (by norm_num),
    ←sw]
   rw [Real.sqrt_le_left (by norm_num)]
   norm_num
  exact h2.trans (ml h11 (by positivity))
 have hub:Qb t≤(107/100:ℝ)*t:=by
  have e1:=(al.mp (hal (t+h) (by linarith))).2
  have e2:=(al.mp (hal t (by linarith))).1
  have hmul:h*Qb t≤h*t+h^2/2-lg (2*p0)*h+
   (3/50:ℝ)*(216/100:ℝ)*t^((3:ℝ)/2):=by
   have hlc:(t+h)^2/2-t^2/2=h*t+h^2/2:=by ring
   nlinarith [hmN,hk7]
  have hcK:(3/50:ℝ)*(216/100:ℝ)*t^((3:ℝ)/2)=
   h*((108/100:ℝ)*s*t^((3:ℝ)/4)):=by
   have hh:h=2*s*t^((3:ℝ)/4):=rfl
   rw [hh,hgC,←hlL]; ring
  have hcH:Qb t≤t+h/2-lg (2*p0)+
   (108/100:ℝ)*s*t^((3:ℝ)/4):=by
   nlinarith [hmul,hcK]
  have hbn:h/2+(108/100:ℝ)*s*t^((3:ℝ)/4)≤(7/100:ℝ)*t:=by
   have hvc:(208/100:ℝ)*s≤(7/100:ℝ)*(76/10:ℝ):=by linarith
   have hff:(208/100:ℝ)*s*t^((3:ℝ)/4)≤
    (7/100:ℝ)*t^((1:ℝ)/4)*t^((3:ℝ)/4):=
    ml (by linarith) (by positivity)
   have hh:h=2*s*t^((3:ℝ)/4):=rfl
   rw [hh]; linarith [hee,hff]
  linarith
 have hmU:Qp t-Qp (t-h)≤h*Qb t:=by
  have haj:Qp t-Qp (t-h)=∫ u in (t-h)..t,Qb u:=by
   dsimp only [Qp]
   have h1:=ij
    (Qw.intervalIntegrable (μ:=Me) (a:=0) (b:=t-h))
    (Qw.intervalIntegrable (μ:=Me) (a:=t-h) (b:=t))
   linarith
  rw [haj]
  calc ∫ u in (t-h)..t,Qb u≤∫ _u in (t-h)..t,Qb t:=
        i5 (by linarith)
         (Qw.intervalIntegrable (μ:=Me)) iI
         (fun u hu=>Qw hu.2)
   _=h*Qb t:=by simp [i4]
 have hlb:(93/100:ℝ)*t≤Qb t:=by
  have e1:=(al.mp (hal t (by linarith))).1
  have e2:=(al.mp (hal (t-h) hsT)).2
  have hjk:(t-h)^((3:ℝ)/2)≤t^((3:ℝ)/2):=
   rr (by linarith) (by linarith) (by norm_num)
  have hmul:h*t-h^2/2-lg (2*p0)*h-
   (3/50:ℝ)*2*t^((3:ℝ)/2)≤h*Qb t:=by
   have hlc:t^2/2-(t-h)^2/2=h*t-h^2/2:=by ring
   nlinarith [hmU,hjk]
  have hcK:(3/50:ℝ)*2*t^((3:ℝ)/2)=h*(s*t^((3:ℝ)/4)):=by
   have hh:h=2*s*t^((3:ℝ)/4):=rfl
   rw [hh,hgC,←hlL]; ring
  have hke:t-h/2-lg (2*p0)-s*t^((3:ℝ)/4)≤Qb t:=by
   nlinarith [hmul,hcK]
  have h2t:2*s*t^((3:ℝ)/4)≤(65/1000:ℝ)*t:=by
   have h1:2*s≤(65/1000:ℝ)*(76/10:ℝ):=by linarith
   have h2:2*s*t^((3:ℝ)/4)≤((65/1000:ℝ)*t^((1:ℝ)/4))*t^((3:ℝ)/4):=
    ml (by linarith) (by positivity)
   linarith [hee]
  have hh:h=2*s*t^((3:ℝ)/4):=rfl
  rw [hh] at hke
  linarith
 exact ⟨hlb,hub⟩
private def QF:ℕ→ℕ→ℕ→ℕ→Option (ℕ×ℕ)
 | 0,n,thLo,thHi=>
  let thLo':=if Qaa n then thLo+Qf 3 n else thLo
  let thHi':=if Qaa n then thHi+QC 3 n else thHi
  if decide (thHi'≤n*Qd) &&
   (if 101≤n then decide (84*(n+1)*(Qd/100)≤thLo') else true)
  then some (thLo',thHi') else none
 | d+1,n,thLo,thHi=>
  match QF d n thLo thHi with
  | none=>none
  | some (lo1,hi1)=>QF d (n+2^d) lo1 hi1
private def QQ (N:ℕ):ℕ:=
 ∑ p∈(Ic 1 N).filter Pr,Qf 3 p
private def QW (N:ℕ):ℕ:=
 ∑ p∈(Ic 1 N).filter Pr,QC 3 p
private lemma Qcj (N:ℕ):
 (QQ N:ℝ)/(Qd:ℝ)≤Qx (N:ℝ)∧
 Qx (N:ℝ)≤(QW N:ℝ)/(Qd:ℝ):=by
 dsimp only [Qx,QQ,QW]
 rw [fa,Nat.cast_sum,Nat.cast_sum,Finset.sum_div,Finset.sum_div]
 constructor
 ·refine ss fun p hp=>QV 3 (by have:=(mm.mp hp).2.two_le; omega)
 ·refine ss fun p hp=>Qbv 3 (by have:=(mm.mp hp).2.two_le; omega)
private lemma Qdl (n:ℕ) (hn:n<6561):
 (if Qaa n then (if n=0 then 0 else QQ (n-1))+Qf 3 n
  else (if n=0 then 0 else QQ (n-1)))=QQ n∧
 (if Qaa n then (if n=0 then 0 else QW (n-1))+QC 3 n
  else (if n=0 then 0 else QW (n-1)))=QW n:=by
 have hhh:Qaa n=true↔n.Prime:=⟨Qcl hn,Qbw⟩
 rcases Nat.eq_zero_or_pos n with rfl | hJ
 ·simp [Qaa,QQ,QW]
 ·simp only [Nat.ne_of_gt hJ,↓reduceIte]
  have hcX:Ic 1 n=insert n (Ic 1 (n-1)):=by
   ext x; simp only [mI,mi]; omega
  constructor
  ·dsimp only [QQ]; rw [hcX,Finset.filter_insert]
   by_cases hp:n.Prime
   ·rw [if_pos (hhh.mpr hp),if_pos hp,s7 (by simp; omega)]; ring
   ·rw [Bool.eq_false_iff.mpr (fun h=>hp (hhh.mp h)),ie (by decide),ie hp]
  ·dsimp only [QW]; rw [hcX,Finset.filter_insert]
   by_cases hp:n.Prime
   ·rw [if_pos (hhh.mpr hp),if_pos hp,s7 (by simp; omega)]; ring
   ·rw [Bool.eq_false_iff.mpr (fun h=>hp (hhh.mp h)),ie (by decide),ie hp]
private lemma QN:
 ∀ d n thLo thHi endLo endHi,
  n+2^d≤3584→
  (thLo=if n=0 then 0 else QQ (n-1))→
  (thHi=if n=0 then 0 else QW (n-1))→
  QF d n thLo thHi=some (endLo,endHi)→
  (endLo=QQ (n+2^d-1)∧endHi=QW (n+2^d-1))∧
  ∀ k,n≤k→k<n+2^d→
   QW k≤k*Qd∧(101≤k→84*(k+1)*(Qd/100)≤QQ k):=by
 intro d
 induction d with
 | zero=>
  intro n thLo thHi endLo endHi hbound hlo hhi haX
  dsimp only [QF] at haX
  have hst:=Qdl n (by omega)
  rw [hlo,hhi,hst.1,hst.2] at haX
  by_cases hok:(decide (QW n≤n*Qd) &&
   (if 101≤n then decide (84*(n+1)*(Qd/100)≤QQ n) else true))=true
  ·rw [if_pos hok] at haX
   simp only [Option.some.injEq,Prod.mk.injEq] at haX
   rw [Bo] at hok
   have hrk:QW n≤n*Qd:=oi hok.1
   have hrN:101≤n→84*(n+1)*(Qd/100)≤QQ n:=fun ht7=>by
    have h2:=hok.2; rw [if_pos ht7] at h2; exact oi h2
   refine ⟨⟨?_,?_⟩,fun k hk1 hk2=>?_⟩
   ·have:n+2^0-1=n:=by omega
    rw [this]; exact haX.1.symm
   ·have:n+2^0-1=n:=by omega
    rw [this]; exact haX.2.symm
   ·have:k=n:=by omega
    subst this; exact ⟨hrk,hrN⟩
  ·rw [ie hok] at haX; cases haX
 | succ d ih=>
  intro n thLo thHi endLo endHi hbound hlo hhi haX
  dsimp only [QF] at haX
  cases hm:QF d n thLo thHi with
  | none=>rw [hm] at haX; cases haX
  | some p=>
   rw [hm] at haX
   rcases p with ⟨lo1,hi1⟩
   have h2d:2^(d+1)=2^d+2^d:=by ring
   have hvg:0<2^d:=Nat.two_pow_pos d
   have r1:=ih n thLo thHi lo1 hi1 (by omega) hlo hhi hm
   have his:n+2^d≠0:=by have:=Nat.two_pow_pos d; omega
   have r2:=ih (n+2^d) lo1 hi1 endLo endHi (by omega)
    (by rw [ie his]; exact r1.1.1)
    (by rw [ie his]; exact r1.1.2) haX
   refine ⟨⟨?_,?_⟩,fun k hk1 hk2=>?_⟩
   ·convert r2.1.1 using 2; omega
   ·convert r2.1.2 using 2; omega
   ·by_cases hlt:k<n+2^d
    ·exact r1.2 k hk1 hlt
    ·exact r2.2 k (by omega) (by omega)
private lemma QdZ:QF 9 0 0 0=some (48700536083,48700753616):=by decide
private lemma Qd4:QF 9 512 48700536083 48700753616=some (98393381226,98393786903):=by decide
private lemma QdQ:QF 9 1024 98393381226 98393786903=some (148412029767,148412440342):=by decide
private lemma QdW:QF 9 1536 148412029767 148412440342=some (198550010362,198550736765):=by decide
private lemma QdV:QF 9 2048 198550010362 198550736765=some (249630461234,249631188666):=by decide
private lemma Qd1:QF 9 2560 249630461234 249631188666=some (300451156643,300451891800):=by decide
private lemma QdU:QF 9 3072 300451156643 300451891800=some (351570440826,351571278924):=by decide
private lemma Qbf {k:ℕ} (hk:k<3584):
 QW k≤k*Qd∧(101≤k→84*(k+1)*(Qd/100)≤QQ k):=by
 have r0:=QN 9 0 0 0 _ _ (by omega) rfl rfl QdZ
 have r1:=QN 9 512 _ _ _ _ (by omega) (by simpa using r0.1.1) (by simpa using r0.1.2) Qd4
 have r2:=QN 9 1024 _ _ _ _ (by omega) (by simpa using r1.1.1) (by simpa using r1.1.2) QdQ
 have r3:=QN 9 1536 _ _ _ _ (by omega) (by simpa using r2.1.1) (by simpa using r2.1.2) QdW
 have r4:=QN 9 2048 _ _ _ _ (by omega) (by simpa using r3.1.1) (by simpa using r3.1.2) QdV
 have r5:=QN 9 2560 _ _ _ _ (by omega) (by simpa using r4.1.1) (by simpa using r4.1.2) Qd1
 have r6:=QN 9 3072 _ _ _ _ (by omega) (by simpa using r5.1.1) (by simpa using r5.1.2) QdU
 by_cases h0:k<512; · exact r0.2 k (by omega) h0
 by_cases h1:k<1024; · exact r1.2 k (by omega) h1
 by_cases h2:k<1536; · exact r2.2 k (by omega) h2
 by_cases h3:k<2048; · exact r3.2 k (by omega) h3
 by_cases h4:k<2560; · exact r4.2 k (by omega) h4
 by_cases h5:k<3072; · exact r5.2 k (by omega) h5
 exact r6.2 k (by omega) hk
private lemma QO {p k:ℕ} (hp:p.Prime) (hk:1≤k):
 (p^k).minFac=p:=by
 have hgt:1<p^k:=Nat.one_lt_pow (by omega) hp.one_lt
 have h2:(p^k).minFac.Prime:=Nat.minFac_prime (Nat.ne_of_gt hgt)
 exact (hp.eq_one_or_self_of_dvd _ (h2.dvd_of_dvd_pow (Nat.minFac_dvd _))).resolve_left h2.ne_one
private lemma QaU (N:ℕ) (F:ℕ→ℝ) (h0:∀ n,¬IsPrimePow n→F n=0):
 ∑ n∈Ic 1 N,F n=
  ∑ p∈(Ic 1 N).filter Pr,∑ j∈Ic 1 (l1 p N),F (p^j):=by
 rw [←Finset.sum_filter_of_ne (p:=IsPrimePow) (fun n _ h=>by
  by_contra hnp; exact h (h0 n hnp))]
 rw [Finset.sum_sigma']
 refine Finset.sum_bij (fun n _=>⟨n.minFac,l1 n.minFac n⟩) ?_ ?_ ?_ ?_
 ·intro n hn
  simp only [mm,mI] at hn
  rcases hn.2 with ⟨p,k,hbp,hbz,rfl⟩
  have hp:p.Prime:=Nat.prime_iff.mpr hbp
  have hcy:=QO hp hbz
  have hag:l1 p (p^k)=k:=Nat.log_pow hp.one_lt k
  simp only [Finset.mem_sigma,mm,mI,hcy,hag]
  refine ⟨⟨⟨hp.pos,(Nat.le_self_pow hbz.ne' p).trans hn.1.2⟩,hp⟩,
   hbz,by rw [←hag]; exact Nat.log_mono_right hn.1.2⟩
 ·intro n₁ hn₁ n₂ hn₂ heq
  simp only [mm] at hn₁ hn₂
  rcases hn₁.2 with ⟨p₁,k₁,hp₁,hk₁,rfl⟩
  rcases hn₂.2 with ⟨p₂,k₂,hp₂,hk₂,rfl⟩
  have hp1:p₁.Prime:=Nat.prime_iff.mpr hp₁
  have hp2:p₂.Prime:=Nat.prime_iff.mpr hp₂
  simp only [QO hp1 hk₁,QO hp2 hk₂,
   Nat.log_pow hp1.one_lt,Nat.log_pow hp2.one_lt,Sigma.mk.injEq] at heq
  rcases heq with ⟨rfl,hk⟩
  rw [eq_of_heq hk]
 ·intro ⟨p,j⟩ hpj
  simp only [Finset.mem_sigma,mm,mI] at hpj
  rcases hpj with ⟨⟨⟨_,hpN⟩,hp⟩,hj1,hj2⟩
  have hN0:N≠0:=by have:=hp.two_le; omega
  have hpP:p^j≤N:=
   (Nat.pow_le_pow_right hp.pos hj2).trans (Nat.pow_log_le_self p hN0)
  exact ⟨p^j,by simp only [mm,mI]; exact ⟨⟨Nat.one_le_pow j p hp.pos,hpP⟩,
   hp.isPrimePow.pow (by omega)⟩,by simp only [QO hp hj1,Nat.log_pow hp.one_lt]⟩
 ·intro n hn
  simp only [mm] at hn
  rcases hn.2 with ⟨p,k,hbp,hbz,rfl⟩
  have hp:p.Prime:=Nat.prime_iff.mpr hbp
  simp only [QO hp hbz,Nat.log_pow hp.one_lt]
private lemma Qax (x:ℝ):
 Qb x=∑ p∈(Ic 1 ⌊x⌋₊).filter Pr,(l1 p ⌊x⌋₊:ℝ)*lg (p:ℝ):=by
 dsimp only [Qb]
 rw [QaU ⌊x⌋₊ (fun n=>Λ n)
  (fun n h=>ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)]
 refine su rfl fun p hp=>?_
 have hpr:=(mm.mp hp).2
 have heq:∑ j∈Ic 1 (l1 p ⌊x⌋₊),Λ (p^j)=
  ∑ _j∈Ic 1 (l1 p ⌊x⌋₊),lg (p:ℝ):=
  su rfl fun j hj=>by
   have hj1:j≠0:=by have:=(mI.mp hj).1; omega
   rw [ArithmeticFunction.vonMangoldt_apply_pow hj1,vn hpr]
 rw [heq]; simp [Finset.sum_const,Nat.card_Icc]
private lemma QcB (x:ℝ):
 Qm x=∑ p∈(Ic 1 ⌊x⌋₊).filter Pr,
  ∑ j∈Ic 1 (l1 p ⌊x⌋₊),1/((j:ℝ)*(p:ℝ)^j):=by
 dsimp only [Qm]
 rw [QaU ⌊x⌋₊ (fun n=>Λ n/((n:ℝ)*lg (n:ℝ)))
  (fun n h=>by rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h,zero_div])]
 refine su rfl fun p hp=>su rfl fun j hj=>?_
 have hpr:=(mm.mp hp).2
 have hj1:j≠0:=by have:=(mI.mp hj).1; omega
 rw [ArithmeticFunction.vonMangoldt_apply_pow hj1,vn hpr]
 have hlp:lg (p:ℝ)≠0:=(l0 (by exact_mod_cast hpr.one_lt)).ne'
 rw [Nat.cast_pow,l4]
 field_simp
private lemma QcH (x:ℝ):Qx x≤Qb x:=by
 rw [Qax]
 dsimp only [Qx]
 refine ss fun p hp=>?_
 have hp':=mm.mp hp
 have h1:1≤l1 p ⌊x⌋₊:=Nat.log_pos hp'.2.one_lt (mI.mp hp'.1).2
 have h1R:(1:ℝ)≤(l1 p ⌊x⌋₊:ℝ):=by exact_mod_cast h1
 have hlp:0≤lg (p:ℝ):=ln (by exact_mod_cast hp'.2.one_lt.le)
 nlinarith
private lemma Qay
 (hal:∀ x:ℝ,3000≤x→
  |Qp x-x^2/2+lg (2*p0)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2))
 {t:ℝ} (ht:101≤t):
 (84/100:ℝ)*t≤Qx t∧Qx t≤(107/100:ℝ)*t:=by
 have hY:(0:ℝ)<(Qd:ℝ):=by dsimp only [Qd]; norm_num
 have hcE:∀ u:ℝ,0≤u→Qx u≤(107/100:ℝ)*u:=by
  intro u hu
  by_cases hn7:u<3400
  ·have hfl:⌊u⌋₊<3584:=(Nat.floor_lt hu).mpr (by norm_num; linarith)
   have hb:=(Qbf hfl).1
   have hth:=(Qcj ⌊u⌋₊).2
   have heq:Qx u=Qx (⌊u⌋₊:ℝ):=by simp [Qx]
   rw [heq]
   have h1:(QW ⌊u⌋₊:ℝ)/(Qd:ℝ)≤(⌊u⌋₊:ℝ):=by
    rw [df hY]; exact_mod_cast hb
   have h2:(⌊u⌋₊:ℝ)≤u:=fl hu
   linarith
  ·push Not at hn7
   exact (QcH u).trans (Qar hal hn7).2
 refine ⟨?_,hcE t (by linarith)⟩
 by_cases hoQ:t<3400
 ·have hfl:⌊t⌋₊<3584:=(Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
  have hnQ:101≤⌊t⌋₊:=Nat.le_floor (by norm_num; linarith)
  have hb:=(Qbf hfl).2 hnQ
  have hth:=(Qcj ⌊t⌋₊).1
  have heq:Qx t=Qx (⌊t⌋₊:ℝ):=by simp [Qx]
  rw [heq]
  have h1:(84/100:ℝ)*((⌊t⌋₊:ℝ)+1)≤(QQ ⌊t⌋₊:ℝ)/(Qd:ℝ):=by
   have hbR:(84*((⌊t⌋₊+1:ℕ):ℝ)*((Qd/100:ℕ):ℝ))≤(QQ ⌊t⌋₊:ℝ):=by
    exact_mod_cast hb
   have hFP:((Qd/100:ℕ):ℝ)=(Qd:ℝ)/100:=by dsimp only [Qd]; norm_num
   rw [hFP] at hbR
   rw [lv hY]
   push_cast at hbR
   linarith
  have h2:t<(⌊t⌋₊:ℝ)+1:=la t
  linarith
 ·push Not at hoQ
  have ht8:=(Qar hal hoQ).1
  have haj:Qb t-Qx t≤
   Qx (s0 t)+t^((1:ℝ)/3)*lg t:=by
   rw [Qax]
   dsimp only [Qx]
   rw [←s8]
   have haR:∀ p∈(Ic 1 ⌊t⌋₊).filter Pr,
    (l1 p ⌊t⌋₊:ℝ)*lg (p:ℝ)-lg (p:ℝ)=
    ((l1 p ⌊t⌋₊-1:ℕ):ℝ)*lg (p:ℝ):=by
    intro p hp
    have hp':=mm.mp hp
    have h1:1≤l1 p ⌊t⌋₊:=Nat.log_pos hp'.2.one_lt (mI.mp hp'.1).2
    rw [cb h1]; push_cast; ring
   rw [su rfl haR]
   set P:=(Ic 1 ⌊t⌋₊).filter Pr
   rw [←sg P (fun p=>p^3≤⌊t⌋₊)]
   have hjr:∑ p∈P.filter (fun p=>p^3≤⌊t⌋₊),
    ((l1 p ⌊t⌋₊-1:ℕ):ℝ)*lg (p:ℝ)≤
    t^((1:ℝ)/3)*lg t:=by
    have hE:P.filter (fun p=>p^3≤⌊t⌋₊)⊆Ic 1 ⌊t^((1:ℝ)/3)⌋₊:=by
     intro p hp
     simp only [mm,P,mI] at hp ⊢
     refine ⟨hp.1.1.1,Nat.le_floor ?_⟩
     have hp3:((p:ℝ)^(3:ℕ))≤t:=by
      have:(p^3:ℝ)≤(⌊t⌋₊:ℝ):=by exact_mod_cast hp.2
      exact_mod_cast this.trans (fl (by linarith))
     have h1:((p:ℝ)^(3:ℝ))^((1:ℝ)/3)≤t^((1:ℝ)/3):=
      rr (by positivity) (by exact_mod_cast hp3) (by norm_num)
     rwa [←ru (by positivity),show (3 : ℝ)*((1 : ℝ)/3)=1 by norm_num,
      r8] at h1
    calc ∑ p∈P.filter (fun p=>p^3≤⌊t⌋₊),
          ((l1 p ⌊t⌋₊-1:ℕ):ℝ)*lg (p:ℝ)
     ≤∑ _p∈P.filter (fun p=>p^3≤⌊t⌋₊),lg t:=by
          refine ss fun p hp=>?_
          have hp':=(mm.mp (mm.mp hp).1)
          have her:⌊t⌋₊≠0:=by have:=hp'.2.two_le; have:=(mI.mp hp'.1).2; omega
          have hpow:(p:ℝ)^(l1 p ⌊t⌋₊)≤t:=by
           have h1:p^l1 p ⌊t⌋₊≤⌊t⌋₊:=Nat.pow_log_le_self p her
           have h2:((p^l1 p ⌊t⌋₊:ℕ):ℝ)≤(⌊t⌋₊:ℝ):=by exact_mod_cast h1
           simpa [Nat.cast_pow] using h2.trans (fl (by linarith))
          have hav:(l1 p ⌊t⌋₊:ℝ)*lg (p:ℝ)≤lg t:=by
           rw [←l4]
           exact ll (by have:=hp'.2.pos; positivity) hpow
          have h1:1≤l1 p ⌊t⌋₊:=Nat.log_pos hp'.2.one_lt (mI.mp hp'.1).2
          have hlp:0≤lg (p:ℝ):=ln (by exact_mod_cast hp'.2.one_lt.le)
          rw [cb h1]; push_cast; linarith
     _=((P.filter (fun p=>p^3≤⌊t⌋₊)).card:ℝ)*lg t:=by
          rw [Finset.sum_const,nsmul_eq_mul]
     _≤((Ic 1 ⌊t^((1:ℝ)/3)⌋₊).card:ℝ)*lg t:=by
          have hc2:(P.filter (fun p=>p^3≤⌊t⌋₊)).card≤(Ic 1 ⌊t^((1:ℝ)/3)⌋₊).card:=
           Finset.card_le_card hE
          exact ml (by exact_mod_cast hc2) (ln (by linarith))
     _≤t^((1:ℝ)/3)*lg t:=by
          rw [Nat.card_Icc,Nat.add_sub_cancel]
          exact ml (fl (by positivity)) (ln (by linarith))
   have hiC:∑ p∈P.filter (fun p=>¬(p^3≤⌊t⌋₊)),
    ((l1 p ⌊t⌋₊-1:ℕ):ℝ)*lg (p:ℝ)≤
    ∑ p∈(Ic 1 ⌊s0 t⌋₊).filter Pr,lg (p:ℝ):=by
    have ho5:∀ p∈P.filter (fun p=>¬(p^3≤⌊t⌋₊)),
     p∉(Ic 1 ⌊s0 t⌋₊).filter Pr→
     ((l1 p ⌊t⌋₊-1:ℕ):ℝ)*lg (p:ℝ)=0:=by
     intro p hp hnot
     simp only [mm,P,mI] at hp hnot
     have hgt:⌊s0 t⌋₊<p:=by
      by_contra hle; exact hnot ⟨⟨hp.1.1.1,by omega⟩,hp.1.2⟩
     have hsq:t<(p:ℝ)^2:=by
      have h1:s0 t<(p:ℝ):=(la _).trans_le (by exact_mod_cast hgt)
      have h2:(s0 t)^2<(p:ℝ)^2:=sq_lt_sq' (by linarith [Real.sqrt_nonneg t]) h1
      rwa [Real.sq_sqrt (by linarith)] at h2
     have hnE:⌊t⌋₊<p^2:=by
      have:(⌊t⌋₊:ℝ)<(p:ℝ)^2:=(fl (by linarith)).trans_lt hsq
      exact_mod_cast this
     have hs9:l1 p ⌊t⌋₊<2:=(Nat.log_lt_iff_lt_pow hp.1.2.one_lt (by
      have:=hp.1.2.two_le; omega)).mpr hnE
     have:l1 p ⌊t⌋₊-1=0:=by omega
     simp [this]
    have hcC:(P.filter (fun p=>¬(p^3≤⌊t⌋₊)))∩((Ic 1 ⌊s0 t⌋₊).filter Pr)⊆
     (Ic 1 ⌊s0 t⌋₊).filter Pr:=Finset.inter_subset_right
    calc ∑ p∈P.filter (fun p=>¬(p^3≤⌊t⌋₊)),
          ((l1 p ⌊t⌋₊-1:ℕ):ℝ)*lg (p:ℝ)
     =∑ p∈(P.filter (fun p=>¬(p^3≤⌊t⌋₊)))∩((Ic 1 ⌊s0 t⌋₊).filter Pr),
          ((l1 p ⌊t⌋₊-1:ℕ):ℝ)*lg (p:ℝ):=by
          rw [←s5 Finset.inter_subset_left]
          intro p hp hnot
          exact ho5 p hp (fun hm=>hnot (Finset.mem_inter.mpr ⟨hp,hm⟩))
     _≤∑ p∈(P.filter (fun p=>¬(p^3≤⌊t⌋₊)))∩((Ic 1 ⌊s0 t⌋₊).filter Pr),
          lg (p:ℝ):=by
          refine ss fun p hp=>?_
          have hp1:=mm.mp (Finset.mem_inter.mp hp).1
          have hpr:=(mm.mp hp1.1).2
          have her:⌊t⌋₊≠0:=by
           have:=hpr.two_le; have:=(mI.mp (mm.mp hp1.1).1).2; omega
          have htZ:l1 p ⌊t⌋₊<3:=
           (Nat.log_lt_iff_lt_pow hpr.one_lt her).mpr (by omega)
          have hcH:((l1 p ⌊t⌋₊-1:ℕ):ℝ)≤1:=by exact_mod_cast (by omega : l1 p ⌊t⌋₊-1≤1)
          have hlp:0≤lg (p:ℝ):=ln (by exact_mod_cast hpr.one_lt.le)
          nlinarith
     _≤∑ p∈(Ic 1 ⌊s0 t⌋₊).filter Pr,lg (p:ℝ):=
          sf hcC fun p hp _=>
           ln (by exact_mod_cast (mm.mp hp).2.one_lt.le)
   linarith
  have hpz:s0 t≤t/58:=by
   rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have htA:t^((1:ℝ)/3)*lg t≤(7/100:ℝ)*t:=by
   have ht0:0<t:=by linarith
   have ha8:lg t≤6*t^((1:ℝ)/6):=by
    have h1:lg (t^((1:ℝ)/6))≤t^((1:ℝ)/6)-1:=
     lu (by positivity)
    rw [l6 ht0] at h1
    linarith
   have hah:t^((1:ℝ)/3)*t^((1:ℝ)/6)=s0 t:=by
    rw [←ro ht0,sw]; norm_num
   have h1:t^((1:ℝ)/3)*lg t≤6*s0 t:=by
    have:=mf ha8 (by positivity : 0≤t^((1 : ℝ)/3))
    linarith [hah]
   have hoE:lg (t^((1:ℝ)/6))≤t^((1:ℝ)/6)/ep 1:=by
    have h2:=lu (d0 (by positivity : 0<t^((1 : ℝ)/6)) (eo 1))
    rw [ld (by positivity) (eo 1).ne',lx] at h2
    linarith
   rw [l6 ht0] at hoE
   have hhT:(27/10:ℝ)<ep 1:=by linarith [en]
   have hj3:lg t≤(60/27:ℝ)*t^((1:ℝ)/6):=by
    have hdiv:t^((1:ℝ)/6)/ep 1≤t^((1:ℝ)/6)/(27/10:ℝ):=
     d1 (by positivity) (by norm_num) hhT.le
    linarith
   have h2:t^((1:ℝ)/3)*lg t≤(60/27:ℝ)*s0 t:=by
    have:=mf hj3 (by positivity : 0≤t^((1 : ℝ)/3))
    linarith [hah]
   linarith [hpz]
  have huS:=hcE (s0 t) (Real.sqrt_nonneg t)
  linarith
private noncomputable def QX (k:ℕ) (r:ℝ):ℝ:=
 -lg (1-r)-∑ j∈ra k,r^(j+1)/((j+1:ℕ):ℝ)
private lemma QcF (k:ℕ) (r:ℝ):
 QX k r=r^(k+1)/((k+1:ℕ):ℝ)+QX (k+1) r:=by
 dsimp only [QX]; rw [sn]; ring
private lemma QbM (k:ℕ) {r:ℝ} (hr0:0≤r) (hr1:r<1):
 0≤QX k r∧QX k r≤r^(k+1)/(((k+1:ℕ):ℝ)*(1-r)):=by
 have hcZ:∀ t∈I1 (0:ℝ) r,
  Ha (QX k) (t^k/(1-t)) t:=by
  intro t ht
  have hed:0<1-t:=by linarith [ht.2]
  have hd1:Ha (fun u=>-lg (1-u)) (1/(1-t)) t:=by
   have h:=(((aa t).const_sub 1).log hed.ne').neg
   refine h.congr_deriv ?_; simp only [id_eq]; field_simp
  have hd2:Ha (fun u=>∑ j∈ra k,u^(j+1)/((j+1:ℕ):ℝ))
   (∑ j∈ra k,t^j) t:=by
   refine HasDerivAt.fun_sum fun j _=>?_
   have hj:((j+1:ℕ):ℝ)≠0:=by positivity
   refine ((aj (j+1) t).div_const ((j+1:ℕ):ℝ)).congr_deriv ?_
   simp [Nat.cast_add,Nat.cast_one,m7 _ (by push_cast at hj; exact hj)]
  refine (hd1.sub hd2).congr_deriv ?_
  have haY:(∑ j∈ra k,t^j)*(1-t)=1-t^k:=geom_sum_mul_neg t k
  have hS:∑ j∈ra k,t^j=(1-t^k)/(1-t):=eq_div_of_mul_eq hed.ne' haY
  rw [hS]; field_simp; ring
 have h0:QX k 0=0:=by simp [QX]
 constructor
 ·have hao:MonotoneOn (QX k) (I1 0 r):=by
   apply mO (convex_Icc 0 r)
   ·exact fun t ht=>(hcZ t ht).continuousAt.continuousWithinAt
   ·exact fun t ht=>(hcZ t (iu ht)).differentiableAt.differentiableWithinAt
   ·intro t ht
    have ht':=iu ht
    rw [(hcZ t ht').deriv]
    have:0≤t:=ht'.1
    have:0<1-t:=by linarith [ht'.2]
    positivity
  rw [←h0]; exact hao ⟨le_rfl,hr0⟩ ⟨hr0,le_rfl⟩ hr0
 ·let g:ℝ→ℝ:=fun t=>t^(k+1)/(((k+1:ℕ):ℝ)*(1-r))-QX k t
  have hoS:0<1-r:=by linarith
  have hk1:((k+1:ℕ):ℝ)≠0:=by positivity
  have hdg:∀ t∈I1 (0:ℝ) r,
   Ha g (t^k/(1-r)-t^k/(1-t)) t:=by
   intro t ht
   have hd1:Ha (fun u=>u^(k+1)/(((k+1:ℕ):ℝ)*(1-r)))
    (t^k/(1-r)) t:=by
    have h:=(aj (k+1) t).div_const (((k+1:ℕ):ℝ)*(1-r))
    refine h.congr_deriv ?_; rw [Nat.add_sub_cancel]; field_simp [hk1,hoS.ne']
   exact hd1.sub (hcZ t ht)
  have hao:MonotoneOn g (I1 0 r):=by
   apply mO (convex_Icc 0 r)
   ·exact fun t ht=>(hdg t ht).continuousAt.continuousWithinAt
   ·exact fun t ht=>(hdg t (iu ht)).differentiableAt.differentiableWithinAt
   ·intro t ht
    have ht':=iu ht
    rw [(hdg t ht').deriv]
    have ht0:0≤t:=ht'.1
    have hed:0<1-t:=by linarith [ht'.2]
    have hle:t^k/(1-t)≤t^k/(1-r):=
     d1 (by positivity) hoS (by linarith [ht'.2])
    linarith
  have hg0:g 0=0:=by simp [g,h0]
  have hle:=hao ⟨le_rfl,hr0⟩ ⟨hr0,le_rfl⟩ hr0
  dsimp only [g] at hle; linarith
private lemma QaI {x:ℝ} (hx:6000≤x) {p:ℕ} (hp:p.Prime):
 ∃ a:ℕ,lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)))<
  (lg (1+1/x)/lg x)*lg (p:ℝ):=by
 have hx0:0<x:=by linarith
 have heu:0<1/x:=by positivity
 have hε_pos:0<lg (1+1/x)/lg x:=
  d0 (l0 (by linarith)) (l0 (by linarith))
 have hep:0<lg (p:ℝ):=l0 (by exact_mod_cast hp.one_lt)
 have hgM:0<(lg (1+1/x)/lg x)*lg (p:ℝ):=
  mul_pos hε_pos hep
 obtain ⟨a,ha⟩:=exists_nat_gt (1/((lg (1+1/x)/lg x)*lg (p:ℝ))+1)
 refine ⟨a,?_⟩
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have huF:(a:ℝ)+1<(p:ℝ)^(a+1):=by
  have h2:a+1<2^(a+1):=Nat.lt_two_pow_self
  have h3:2^(a+1)≤p^(a+1):=Nat.pow_le_pow_left hp.two_le _
  exact_mod_cast lf h2 h3
 have ham:0<(p:ℝ)*((p:ℝ)^(a+1)-1):=by nlinarith
 have ho3:0≤((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)):=
  dn (by linarith) ham.le
 have ha8:lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)))≤
  ((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)):=by
  linarith [lu (by linarith : (0 : ℝ)<1+((p : ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1)))]
 have h1:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(a+1)-1))<1/((p:ℝ)^(a+1)-1):=by
  rw [div_lt_div_iff₀ ham (by linarith)]; nlinarith
 have h2:1/((p:ℝ)^(a+1)-1)<(lg (1+1/x)/lg x)*lg (p:ℝ):=by
  rw [div_lt_iff₀ (by linarith)]
  have h3:1/((lg (1+1/x)/lg x)*lg (p:ℝ))<(p:ℝ)^(a+1)-1:=by linarith
  have h4:=mh h3 hgM
  rw [div_mul_cancel₀ _ hgM.ne'] at h4
  linarith [mc ((p:ℝ)^(a+1)-1) ((lg (1+1/x)/lg x)*lg (p:ℝ))]
 linarith
private lemma QL {x:ℝ} (hx:6000≤x) {p:ℕ} (hp:p.Prime)
 (hpx:(p:ℝ)≤x):
 let ε:=lg (1+1/x)/lg x
 let kp:=l1 p ⌊x⌋₊
 let ap:=Nat.find (QaI hx hp)
 (∀ b:ℕ,Qt ε p b≤Qt ε p ap)∧
 1≤kp∧kp≤ap∧
 (s0 (2*(x+1))<(p:ℝ)→ap=1∧kp=1)∧
 (ap:ℝ)*lg (p:ℝ)≤2*lg x:=by
 intro ε kp ap
 have hx0:0<x:=by linarith
 have hai:0<lg x:=l0 (by linarith)
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have hep:0<lg (p:ℝ):=l0 (by linarith)
 have hlR:=Nat.find_spec (QaI hx hp)
 have hcy:∀ b<ap,ε*lg (p:ℝ)≤
  lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(b+1)-1))):=fun b hb=>
  le_of_not_gt (Nat.find_min (QaI hx hp) hb)
 have hsJ:∀ b:ℕ,Qt ε p b≤Qt ε p ap:=by
  intro b
  by_cases hba:ap≤b
  ·exact QU hp hlR.le b hba
  ·obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (by omega : b≤ap)
   clear hba
   induction k generalizing b with
   | zero=>simp at hk; rw [hk]
   | succ k ih=>
    have hbw:=Qcb ε hp b
    have hlt:b<ap:=by omega
    have hge:=hcy b hlt
    have h1:Qt ε p b≤Qt ε p (b+1):=by linarith
    exact h1.trans (ih (b+1) (by omega))
 have hq7:p≤⌊x⌋₊:=Nat.le_floor hpx
 have hdp:1≤kp:=Nat.log_pos hp.one_lt hq7
 have her:⌊x⌋₊≠0:=by have:=hp.two_le; omega
 have hm5:(p:ℝ)^kp≤x:=by
  have:((p^kp:ℕ):ℝ)≤(⌊x⌋₊:ℝ):=by exact_mod_cast Nat.pow_log_le_self p her
  simpa [Nat.cast_pow] using this.trans (fl hx0.le)
 have hcR:kp≤ap:=by
  by_contra hlt
  have hcD:lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^kp-1)))<
   ε*lg (p:ℝ):=by
   have hu7:ap≤kp-1:=by omega
   have hat:(p:ℝ)^(ap+1)≤(p:ℝ)^kp:=
    pow_le_pow_right₀ (by linarith) (by omega)
   have hdd:0<(p:ℝ)*((p:ℝ)^(ap+1)-1):=by
    have:(1:ℝ)<(p:ℝ)^(ap+1):=ow (by linarith) (s9 ap)
    nlinarith
   have hbY:0<(p:ℝ)*((p:ℝ)^kp-1):=by nlinarith
   have hfr:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^kp-1))≤
    ((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(ap+1)-1)):=by
    have:0≤(p:ℝ)-1:=by linarith
    gcongr
   have hav:lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^kp-1)))≤
    lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(ap+1)-1))):=
    ll (add_pos_of_pos_of_nonneg zero_lt_one (dn (by linarith) hbY.le))
     (by linarith)
   exact hav.trans_lt hlR
  rcases eq_or_lt_of_le hdp with hey | huq
  ·rw [←hey,pow_one] at hcD
   have hbb:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)-1))=1/(p:ℝ):=by
    have:(p:ℝ)-1≠0:=by linarith
    field_simp
   rw [hbb] at hcD
   have h1:lg (1+1/x)≤lg (1+1/(p:ℝ)):=
    ll (by positivity) (by gcongr)
   have h2:lg (p:ℝ)≤lg x:=ll (by linarith) hpx
   have heu:0<1/x:=by positivity
   have h3:ε*lg (p:ℝ)≤lg (1+1/x):=by
    dsimp only [ε]
    rw [dm,df hai]
    exact mf h2 (ln (by linarith))
   linarith
  ·
   have hu5:2*lg (p:ℝ)≤lg x:=by
    have htg:(p:ℝ)^(2:ℕ)≤x:=
     (pow_le_pow_right₀ (by linarith) (by omega : 2≤kp)).trans hm5
    have:=ll (by positivity) htg
    rwa [l4] at this
   have hu4:1/(2*x)≤((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^kp-1)):=by
    have hch:0<(p:ℝ)*((p:ℝ)^kp-1):=by
     have:(1:ℝ)<(p:ℝ)^kp:=ow (by linarith) (by omega)
     nlinarith
    rw [dv (by positivity) hch]
    have h1:(p:ℝ)*((p:ℝ)^kp-1)≤(p:ℝ)*x:=by nlinarith
    nlinarith
   have hbL:lg (1+1/(2*x))≤
    lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^kp-1))):=
    ll (by positivity) (by linarith)
   have hvs:lg (1+1/x)≤2*lg (1+1/(2*x)):=by
    have hsq:1+1/x≤(1+1/(2*x))^(2:ℕ):=by
     have:(1+1/(2*x))^(2:ℕ)=1+1/x+1/(4*x^2):=by
      field_simp; ring
     have:(0:ℝ)≤1/(4*x^2):=by positivity
     linarith
    have:=ll (by positivity) hsq
    rwa [l4] at this
   have heu:0<1/x:=by positivity
   have h3:ε*lg (p:ℝ)≤lg (1+1/(2*x)):=by
    dsimp only [ε]
    rw [dm,df hai]
    have hnn:0≤lg (1+1/x):=ln (by linarith)
    nlinarith
   linarith
 have hfq:s0 (2*(x+1))<(p:ℝ)→ap=1∧kp=1:=by
  intro hcs
  have hv5:2*(x+1)<(p:ℝ)^2:=by
   have h:=sq_lt_sq' (by linarith [Real.sqrt_nonneg (2*(x+1))]) hcs
   rwa [Real.sq_sqrt (by linarith)] at h
  have hey:kp=1:=by
   have hvX:kp<2:=by
    rw [Nat.log_lt_iff_lt_pow hp.one_lt her]
    have:(⌊x⌋₊:ℝ)<(p:ℝ)^2:=(fl hx0.le).trans_lt (by linarith)
    exact_mod_cast this
   omega
  have huB:ap≤1:=by
   apply Nat.find_le
   have hbb:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(1+1)-1))=1/((p:ℝ)*((p:ℝ)+1)):=by
    have ha3:(p:ℝ)-1≠0:=by linarith
    have hp0:(p:ℝ)≠0:=by linarith
    have hvQ:(p:ℝ)+1≠0:=by linarith
    have hsq:(p:ℝ)^(1+1)-1=((p:ℝ)-1)*((p:ℝ)+1):=by ring
    rw [hsq]; field_simp
   rw [hbb]
   have ha8:lg (1+1/((p:ℝ)*((p:ℝ)+1)))<1/(2*(x+1)):=by
    have h1:lg (1+1/((p:ℝ)*((p:ℝ)+1)))≤1/((p:ℝ)*((p:ℝ)+1)):=by
     linarith [lu (by positivity : (0 : ℝ)<1+1/((p : ℝ)*((p:ℝ)+1)))]
    have h2:1/((p:ℝ)*((p:ℝ)+1))<1/(2*(x+1)):=by
     rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
   have hkr:lg x/2<lg (p:ℝ):=by
    have h1:lg x<lg ((p:ℝ)^(2:ℕ)):=
     Real.log_lt_log hx0 (by linarith)
    rw [l4] at h1; push_cast at h1; linarith
   have hd6:1/(x+1)<lg (1+1/x):=by
    have h1:lg (x/(x+1))<x/(x+1)-1:=
     Real.log_lt_sub_one_of_pos (by positivity) (by
      intro heq; rw [div_eq_one_iff_eq (by linarith)] at heq; linarith)
    have h2:x/(x+1)=(1+1/x)⁻¹:=by field_simp
    rw [h2,Real.log_inv] at h1
    have h3:x/(x+1)-1=-(1/(x+1)):=by field_simp; ring
    linarith
   have hε_gt:1/((x+1)*lg x)<ε:=by
    dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) hai]
    have h5:=mh hd6 (mul_pos (by linarith : 0<x+1) hai)
    have h6:1/(x+1)*((x+1)*lg x)=lg x:=by field_simp
    linarith
   have hmul:1/(2*(x+1))<ε*lg (p:ℝ):=by
    have hε_pos:0<ε:=lt_trans (by positivity) hε_gt
    calc 1/(2*(x+1))=(1/((x+1)*lg x))*(lg x/2):=by field_simp
     _<ε*(lg x/2):=mh hε_gt (by positivity)
     _<ε*lg (p:ℝ):=mul_lt_mul_of_pos_left hkr hε_pos
   linarith
  exact ⟨by omega,hey⟩
 have hqc:(ap:ℝ)*lg (p:ℝ)≤2*lg x:=by
  have hoK:1≤ap:=hdp.trans hcR
  have heU:=hcy (ap-1) (by omega)
  have hE:ap-1+1=ap:=by omega
  rw [hE] at heU
  have ht4:(2:ℝ)≤(p:ℝ)^ap:=by
   have:2≤p^ap:=lr hp.two_le (Nat.le_self_pow (by omega) p)
   exact_mod_cast this
  have ham:0<(p:ℝ)*((p:ℝ)^ap-1):=by nlinarith
  have ha8:lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^ap-1)))≤
   2/(p:ℝ)^ap:=by
   have h1:lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^ap-1)))≤
    ((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^ap-1)):=by
    have hJ:(0:ℝ)<1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^ap-1)):=
     add_pos_of_pos_of_nonneg zero_lt_one (dn (by linarith) ham.le)
    have hle:=lu hJ
    linarith
   have h2:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^ap-1))≤2/(p:ℝ)^ap:=by
    rw [dv ham (by positivity)]; nlinarith
   linarith
  have hd6:1/(x+1)≤lg (1+1/x):=by
   have h1:lg (x/(x+1))≤x/(x+1)-1:=lu (by positivity)
   have h2:x/(x+1)=(1+1/x)⁻¹:=by field_simp
   rw [h2,Real.log_inv] at h1
   have h3:x/(x+1)-1=-(1/(x+1)):=by field_simp; ring
   linarith
  have hp8:69/100≤lg (p:ℝ):=by
   have h1:lg 2≤lg (p:ℝ):=ll (by norm_num) hp2
   linarith [Real.log_two_gt_d9]
  have hεlp:(69/100:ℝ)/((x+1)*lg x)≤ε*lg (p:ℝ):=by
   dsimp only [ε]
   have h1:1/((x+1)*lg x)≤lg (1+1/x)/lg x:=by
    rw [dv (by positivity) hai]
    have:=ml hd6 (mg (by linarith : 0≤x+1) hai.le)
    have h2:1/(x+1)*((x+1)*lg x)=lg x:=by field_simp
    linarith
   calc (69/100:ℝ)/((x+1)*lg x)=(1/((x+1)*lg x))*(69/100):=by ring
    _≤(lg (1+1/x)/lg x)*(69/100):=ml h1 (by norm_num)
    _≤(lg (1+1/x)/lg x)*lg (p:ℝ):=
         mf hp8 (dn (by linarith [hd6,show (0:ℝ)<1/(x+1) by positivity]) hai.le)
  have hat:(p:ℝ)^ap≤x^(2:ℕ):=by
   have h1:(69/100:ℝ)/((x+1)*lg x)≤2/(p:ℝ)^ap:=
    hεlp.trans (heU.trans ha8)
   rw [dv (by positivity) (by positivity)] at h1
   have hfU:lg x≤x/10:=by
    have h2:=lu (by positivity : 0<x/100)
    rw [ld hx0.ne' (by norm_num)] at h2
    have hvS:lg 100≤5:=by
     have:(100:ℝ)≤(2:ℝ)^(7:ℕ):=by norm_num
     have:=ll (by norm_num) this
     rw [l4] at this; push_cast at this; linarith [l7]
    linarith
   nlinarith
  have:=ll (by positivity) hat
  rwa [l4,l4] at this
 exact ⟨hsJ,hdp,hcR,hfq,hqc⟩
private noncomputable def Qal (x:ℝ) (hx:6000≤x) (p:ℕ) (hp:p.Prime):ℝ:=
 let kp:=l1 p ⌊x⌋₊
 let ap:=Nat.find (QaI hx hp)
 lg (1-((p:ℝ)^(ap+1))⁻¹)+QX kp (1/(p:ℝ))-
  ((ap-kp:ℕ):ℝ)*lg (p:ℝ)/(x*lg x)
private lemma Qdm {x:ℝ} (hx:6000≤x) {p:ℕ} (hp:p.Prime) (hpx:(p:ℝ)≤x):
 Qal x hx p hp≤0:=by
 dsimp only [Qal]
 set kp:=l1 p ⌊x⌋₊
 set ap:=Nat.find (QaI hx hp)
 have ⟨_,hdp,hcR,_,_⟩:=QL hx hp hpx
 have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have hai:0<lg x:=l0 (by linarith)
 have hgD:(0:ℝ)≤1/(p:ℝ):=by positivity
 have hgn:(1/(p:ℝ))<1:=by rw [div_lt_one (by linarith)]; linarith
 have hfc:x<(p:ℝ)^(kp+1):=by
  have hfl:⌊x⌋₊<p^(kp+1):=Nat.lt_pow_succ_log_self hp.one_lt ⌊x⌋₊
  have hoO:⌊x⌋₊+1≤p^(kp+1):=hfl
  have h1:(⌊x⌋₊:ℝ)+1≤((p^(kp+1):ℕ):ℝ):=by exact_mod_cast hoO
  simpa [Nat.cast_pow] using (la x).trans_le h1
 have hiP:1/(((kp+1:ℕ):ℝ)*(p:ℝ)^(kp+1))<
  lg (p:ℝ)/(x*lg x):=by
  have h1:lg x<((kp+1:ℕ):ℝ)*lg (p:ℝ):=by
   rw [←l4]; exact Real.log_lt_log (by linarith) hfc
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul hfc h1.le hai (by positivity)]
 have hb8:∀ m:ℕ,1≤ m→
  lg (1-((p:ℝ)^m)⁻¹)≤-((p:ℝ)^m)⁻¹:=by
  intro m hm
  have hpow:(2:ℝ)≤(p:ℝ)^m:=by
   have:2≤p^m:=lr hp.two_le (Nat.le_self_pow (by omega) p)
   exact_mod_cast this
  have h1m:0<1-((p:ℝ)^m)⁻¹:=by
   have:((p:ℝ)^m)⁻¹≤1/2:=by rw [inv_eq_one_div,dv (by positivity) (by norm_num)]; linarith
   linarith
  linarith [lu h1m]
 have hcG:∀ m:ℕ,1≤ m→QX m (1/(p:ℝ))≤((p:ℝ)^(m+1))⁻¹:=by
  intro m hm
  have hub:=(QbM m hgD hgn).2
  have hbb:(1/(p:ℝ))^(m+1)/(((m+1:ℕ):ℝ)*(1-1/(p:ℝ)))=
   ((p:ℝ)/(((m+1:ℕ):ℝ)*((p:ℝ)-1)))*((p:ℝ)^(m+1))⁻¹:=by
   have hp0:(p:ℝ)≠0:=by linarith
   have ha3:(p:ℝ)-1≠0:=by linarith
   have hm1:((m+1:ℕ):ℝ)≠0:=by positivity
   rw [oe,inv_pow]; field_simp
  have hbn:(p:ℝ)/(((m+1:ℕ):ℝ)*((p:ℝ)-1))≤1:=by
   have hm2:(2:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast (by omega : 2≤ m+1)
   rw [div_le_one (mul_pos (by linarith) (by linarith))]; nlinarith
  rw [hbb] at hub
  calc QX m (1/(p:ℝ))≤((p:ℝ)/(((m+1:ℕ):ℝ)*((p:ℝ)-1)))*((p:ℝ)^(m+1))⁻¹:=hub
   _≤1*((p:ℝ)^(m+1))⁻¹:=ml hbn (by positivity)
   _=((p:ℝ)^(m+1))⁻¹:=om _
 by_cases hc0:ap=kp
 ·rw [hc0,Nat.sub_self,cz,zero_mul,zero_div,sub_zero]
  linarith [hb8 (kp+1) (by omega),hcG kp hdp]
 ·by_cases hc1:ap=kp+1
  ·rw [hc1,Nat.add_sub_cancel_left,Nat.cast_one,om,QcF kp]
   have h1:(1/(p:ℝ))^(kp+1)/((kp+1:ℕ):ℝ)=
    1/(((kp+1:ℕ):ℝ)*(p:ℝ)^(kp+1)):=by rw [one_div_pow]; ring
   rw [h1]
   linarith [hb8 (kp+2) (by omega),hcG (kp+1) (by omega),hiP]
  ·have hvV:(2:ℝ)≤((ap-kp:ℕ):ℝ):=by exact_mod_cast (by omega : 2≤ap-kp)
   have hub:=(QbM kp hgD hgn).2
   have hbb:(1/(p:ℝ))^(kp+1)/(((kp+1:ℕ):ℝ)*(1-1/(p:ℝ)))=
    ((p:ℝ)/((p:ℝ)-1))*(1/(((kp+1:ℕ):ℝ)*(p:ℝ)^(kp+1))):=by
    have hp0:(p:ℝ)≠0:=by linarith
    have ha3:(p:ℝ)-1≠0:=by linarith
    have hk1:((kp+1:ℕ):ℝ)≠0:=by positivity
    rw [one_div_pow]; field_simp
   have hoV:(p:ℝ)/((p:ℝ)-1)≤2:=by rw [df (by linarith)]; linarith
   have hof:QX kp (1/(p:ℝ))≤2*(1/(((kp+1:ℕ):ℝ)*(p:ℝ)^(kp+1))):=by
    rw [hbb] at hub
    exact hub.trans (ml hoV (by positivity))
   have hsO:lg (1-((p:ℝ)^(ap+1))⁻¹)≤0:=by
    have:=hb8 (ap+1) (by omega)
    have:(0:ℝ)≤((p:ℝ)^(ap+1))⁻¹:=by positivity
    linarith
   have hep:0<lg (p:ℝ):=l0 (by linarith)
   have hgJ:2*(lg (p:ℝ)/(x*lg x))≤
    ((ap-kp:ℕ):ℝ)*lg (p:ℝ)/(x*lg x):=by
    rw [mul_div_assoc']; gcongr
   linarith
private lemma Qcq {x:ℝ} (hx:6000≤x) {p:ℕ} (hp:p.Prime)
 (hpx:(p:ℝ)≤x) (hcs:s0 (2*(x+1))<(p:ℝ)):
 Qal x hx p hp≤-(49/100:ℝ)/(p:ℝ)^2:=by
 dsimp only [Qal]
 have ⟨_,_,_,hfq,_⟩:=QL hx hp hpx
 obtain ⟨hap,hkp⟩:=hfq hcs
 rw [hap,hkp,Nat.sub_self,cz,zero_mul,zero_div,sub_zero]
 have htv:(109:ℝ)<(p:ℝ):=by
  have hoi:(109:ℝ)<s0 (2*(x+1)):=by
   rw [Real.lt_sqrt (by norm_num)]; linarith
  linarith
 have h1m:0<1-((p:ℝ)^2)⁻¹:=by
  have:((p:ℝ)^2)⁻¹≤1/100:=by
   rw [inv_eq_one_div,dv (by positivity) (by norm_num)]; nlinarith
  linarith
 have hav:lg (1-((p:ℝ)^(1+1))⁻¹)≤-1/(p:ℝ)^2:=by
  have h:=lu h1m
  rw [show (1:ℕ)+1=2 from rfl,inv_eq_one_div]
  rw [inv_eq_one_div] at h
  have:1-1/(p:ℝ)^2-1=-1/(p:ℝ)^2:=by ring
  linarith
 have hcA:QX 1 (1/(p:ℝ))≤1/(2*(p:ℝ)^2)+1/(100*(p:ℝ)^2):=by
  rw [QcF 1]
  have h2:=(QbM 2 (by positivity : (0 : ℝ)≤1/(p : ℝ))
   (by rw [div_lt_one (by linarith)]; linarith)).2
  have hvd:(1/(p:ℝ))^(1+1)/((1+1:ℕ):ℝ)=1/(2*(p:ℝ)^2):=by
   push_cast; rw [one_div_pow]; ring
  have hnT:(1/(p:ℝ))^(2+1)/(((2+1:ℕ):ℝ)*(1-1/(p:ℝ)))≤
   1/(100*(p:ℝ)^2):=by
   have hp0:(p:ℝ)≠0:=by linarith
   have ha3:(p:ℝ)-1≠0:=by linarith
   have heq:(1/(p:ℝ))^(2+1)/(((2+1:ℕ):ℝ)*(1-1/(p:ℝ)))=
    1/(3*(p:ℝ)^2*((p:ℝ)-1)):=by
    push_cast; rw [one_div_pow]; field_simp
   rw [heq,dv (by nlinarith) (by positivity)]
   nlinarith
  linarith
 have heX:-1/(p:ℝ)^2+(1/(2*(p:ℝ)^2)+1/(100*(p:ℝ)^2))=
  -(49/100:ℝ)/(p:ℝ)^2:=by ring
 linarith
private lemma Qdn
 (hal:∀ x:ℝ,3000≤x→
  |Qp x-x^2/2+lg (2*p0)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2))
 {x:ℝ} (hx:6000≤x):
 ∑ p∈(Ic 1 ⌊x⌋₊).filter Pr,(if hp:p.Prime then Qal x hx p hp else 0)≤
  -(25/100:ℝ)/(s0 x*lg x):=by
 set a:=s0 (2*(x+1))
 have hrg:(109:ℝ)≤a:=by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
 have hhJ:a≤(1415/1000:ℝ)*s0 x:=by
  have h1:2*(x+1)≤(1415/1000:ℝ)^2*x:=by nlinarith
  calc a=s0 (2*(x+1)):=rfl
   _≤ s0 ((1415/1000:ℝ)^2*x):=Real.sqrt_le_sqrt h1
   _=(1415/1000:ℝ)*s0 x:=by
        rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
 have hax:a≤x:=by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith
 have hai:0<lg x:=l0 (by linarith)
 have hjT:(46/10:ℝ)≤lg a:=by
  have hoi:(46/10:ℝ)≤lg (109:ℝ):=by
   have h1:=QV 5 (by omega : 1≤109)
   have h2:460000000≤Qf 5 109:=by decide
   have h2R:(460000000:ℝ)≤(Qf 5 109:ℝ):=by exact_mod_cast h2
   have hM:(Qd:ℝ)=100000000:=by dsimp only [Qd]; norm_num
   rw [hM] at h1
   have hc:((109:ℕ):ℝ)=(109:ℝ):=by norm_num
   rw [hc] at h1; linarith
  exact hoi.trans (ll (by norm_num) hrg)
 have hdq:(86/10:ℝ)≤lg x:=by
  have hgZ:(86/10:ℝ)≤lg (6000:ℝ):=by
   have h1:=QV 5 (by omega : 1≤6000)
   have h2:860000000≤Qf 5 6000:=by decide
   have h2R:(860000000:ℝ)≤(Qf 5 6000:ℝ):=by exact_mod_cast h2
   have hM:(Qd:ℝ)=100000000:=by dsimp only [Qd]; norm_num
   rw [hM] at h1
   have hc:((6000:ℕ):ℝ)=(6000:ℝ):=by norm_num
   rw [hc] at h1; linarith
  exact hgZ.trans (ll (by norm_num) hx)
 have hlC:lg a≤(55/100:ℝ)*lg x:=by
  have hsq:lg a=lg (2*(x+1))/2:=by
   dsimp only [a]; rw [Real.log_sqrt (by linarith)]
  have hsG:2*(x+1)≤(201/100:ℝ)*x:=by linarith
  have hua:lg (201/100:ℝ)≤7/10:=by
   have h2:(201/100:ℝ)≤2*(1+1/200):=by norm_num
   have h3:=ll (by norm_num) h2
   rw [l5 (by norm_num) (by norm_num)] at h3
   have h4:lg (1+1/200:ℝ)≤1/200:=by
    linarith [lu (by norm_num : (0 : ℝ)<1+1/200)]
   linarith [l7]
  have hav:lg (2*(x+1))≤lg x+7/10:=by
   have h1:=ll (by linarith) hsG
   rw [l5 (by norm_num : (201/100 : ℝ)≠0) (by linarith)] at h1
   linarith
  rw [hsq]; linarith
 set S_all:=(Ic 1 ⌊x⌋₊).filter Pr
 set S_hi:=(Ioc ⌊a⌋₊ ⌊x⌋₊).filter Pr
 have hn6:S_hi⊆S_all:=by
  intro p hp; simp only [S_hi,S_all,mm,mem_Ioc,mI] at hp ⊢
  exact ⟨⟨by omega,hp.1.2⟩,hp.2⟩
 have hrC:∑ p∈S_all,(if hp:p.Prime then Qal x hx p hp else 0)≤
  -(49/100:ℝ)*∑ p∈S_hi,1/(p:ℝ)^2:=by
  have h1:∑ p∈S_all,(if hp:p.Prime then Qal x hx p hp else 0)≤
   ∑ p∈S_hi,(if hp:p.Prime then Qal x hx p hp else 0):=by
   rw [←Finset.sum_sdiff hn6]
   have huh:∑ p∈S_all \ S_hi,(if hp:p.Prime then Qal x hx p hp else 0)≤0:=
    Finset.sum_nonpos fun p hp=>by
     have hp':=mm.mp (Finset.mem_sdiff.mp hp).1
     rw [dif_pos hp'.2]
     exact Qdm hx hp'.2
      ((Nat.cast_le.mpr (mI.mp hp'.1).2).trans (fl (by linarith)))
   linarith
  have h2:∑ p∈S_hi,(if hp:p.Prime then Qal x hx p hp else 0)≤
   ∑ p∈S_hi,-(49/100:ℝ)/(p:ℝ)^2:=by
   refine ss fun p hp=>?_
   have hp':=mm.mp hp
   rw [dif_pos hp'.2]
   have hpx:(p:ℝ)≤x:=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp'.1).2).trans (fl (by linarith))
   have hcs:a<(p:ℝ):=
    (la a).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp hp'.1).1)
   exact Qcq hx hp'.2 hpx hcs
  calc ∑ p∈S_all,(if hp:p.Prime then Qal x hx p hp else 0)≤∑ p∈S_hi,-(49/100:ℝ)/(p:ℝ)^2:=h1.trans h2
   _=-(49/100:ℝ)*∑ p∈S_hi,1/(p:ℝ)^2:=by
        rw [Finset.mul_sum]; refine su rfl fun p _=>by ring
 let coeff:ℕ→ℝ:=fun n=>if n.Prime then lg (n:ℝ) else 0
 let f:ℝ→ℝ:=fun t=>1/(t^2*lg t)
 let f':ℝ→ℝ:=fun t=>-(2*lg t+1)/(t^3*(lg t)^2)
 have hQ:∀ t∈I1 a x,Ha f (f' t) t:=by
  intro t ht
  have ht0:0<t:=by linarith [ht.1]
  have hlt:0<lg t:=l0 (by linarith [ht.1])
  have hoJ:Ha (fun u=>u^2*lg u) (2*t*lg t+t) t:=by
   have h:=(aj 2 t).mul (ah ht0.ne')
   refine h.congr_deriv ?_; field_simp [ht0.ne']; ring
  have hpo:=hoJ.inv (mn (pw 2 ht0.ne') hlt.ne')
  refine (hpo.congr_of_eventuallyEq (Fi fun u=>by simp [f])).congr_deriv ?_
  dsimp only [f']; field_simp [ht0.ne',hlt.ne']
 have hbl:Co lg (I1 a x):=
  cu.mono fun t ht=>m5.mpr (by linarith [ht.1])
 have hbt:Co f' (I1 a x):=by
  refine d2 ((cO.mul hbl).add cO).neg
   ((continuousOn_pow 3).mul (hbl.pow 2)) fun t ht=>?_
  have ht0:0<t:=by linarith [ht.1]
  have hlt:0<lg t:=l0 (by linarith [ht.1])
  positivity
 have hhl:=QcG coeff f f' (by linarith) hax hQ hbt
 have hj9:∑ n∈Ioc ⌊a⌋₊ ⌊x⌋₊,coeff n*f n=∑ p∈S_hi,1/(p:ℝ)^2:=by
  dsimp only [coeff,f,S_hi]
  rw [Finset.sum_filter]
  refine su rfl fun n hn=>?_
  by_cases hp:n.Prime
  ·rw [if_pos hp,if_pos hp]
   have hln:lg (n:ℝ)≠0:=(l0 (by exact_mod_cast hp.one_lt)).ne'
   field_simp
  ·rw [ie hp,ie hp,zero_mul]
 have heK:∀ t:ℝ,∑ n∈Ic 1 ⌊t⌋₊,coeff n=Qx t:=fun t=>by
  dsimp only [coeff,Qx]; rw [Finset.sum_filter]
 rw [hj9] at hhl
 simp_rw [heK] at hhl
 let g_int:ℝ→ℝ:=fun t=>(lg t+1)/(t^2*(lg t)^2)
 have ha7:Co g_int (I1 a x):=by
  refine d2 (hbl.add cO)
   ((continuousOn_pow 2).mul (hbl.pow 2)) fun t ht=>?_
  have ht0:0<t:=by linarith [ht.1]
  have hlt:0<lg t:=l0 (by linarith [ht.1])
  positivity
 have hnD:∫ t in a..x,g_int t=1/(a*lg a)-1/(x*lg x):=by
  have hd:∀ t∈uc a x,
   Ha (fun u=>-(1/(u*lg u))) (g_int t) t:=by
   intro t ht
   rw [uI hax] at ht
   have ht0:0<t:=by linarith [ht.1]
   have hlt:0<lg t:=l0 (by linarith [ht.1])
   have hah:Ha (fun u=>u*lg u) (lg t+1) t:=by
    refine ((aa t).mul (ah ht0.ne')).congr_deriv ?_
    simp [mul_inv_cancel₀ ht0.ne',add_comm]
   have hinv:=(hah.inv (mn ht0.ne' hlt.ne')).neg
   refine (hinv.congr_of_eventuallyEq (Fi fun u=>by simp [oe])).congr_deriv ?_
   dsimp only [g_int]; field_simp [ht0.ne',hlt.ne']
  rw [il hd (ha7.intervalIntegrable_of_Icc hax)]
  ring
 have hh3:It (fun t=>Qx t*f' t) Me a x:=by
  have h:=(Qb2 coeff f f' (⌊x⌋₊-⌊a⌋₊) (by linarith) hax rfl hQ hbt).1
  simpa [heK] using h
 have hnG:(1512/1000:ℝ)*(1/(a*lg a)-1/(x*lg x))≤
  -∫ t in a..x,Qx t*f' t:=by
  rw [←hnD,←i1,←intervalIntegral.integral_neg]
  refine i5 hax ((ha7.const_mul _).intervalIntegrable_of_Icc hax)
   hh3.neg fun t ht=>?_
  have hth:=(Qay hal (by linarith [ht.1] : 101≤t)).1
  have ht0:0<t:=by linarith [ht.1]
  have huN:(46/10:ℝ)≤lg t:=hjT.trans (ll (by linarith) ht.1)
  have hlt:0<lg t:=by linarith
  dsimp only [f',g_int]
  have hch:0<t^3*(lg t)^2:=by positivity
  have h1:(18/10:ℝ)*(lg t+1)≤2*lg t+1:=by linarith
  have h2:(1512/1000:ℝ)*((lg t+1)/(t^2*(lg t)^2))≤
   ((84/100:ℝ)*t)*((2*lg t+1)/(t^3*(lg t)^2)):=by
   have heq:((84/100:ℝ)*t)*((2*lg t+1)/(t^3*(lg t)^2))=
    (84/100:ℝ)*(2*lg t+1)/(t^2*(lg t)^2):=by
    field_simp [ht0.ne',hlt.ne']
   rw [heq,mul_div_assoc',dv (by positivity) (by positivity)]
   nlinarith
  have h3:((84/100:ℝ)*t)*((2*lg t+1)/(t^3*(lg t)^2))≤
   Qx t*((2*lg t+1)/(t^3*(lg t)^2)):=
   ml hth (by positivity)
  have hbi:-(Qx t*(-(2*lg t+1)/(t^3*(lg t)^2)))=
   Qx t*((2*lg t+1)/(t^3*(lg t)^2)):=by ring
  linarith
 have hvp:=(Qay hal (by linarith : 101≤x)).1
 have hvN:=(Qay hal (by linarith : 101≤a)).2
 have huy:(442/1000:ℝ)/(a*lg a)-(672/1000:ℝ)/(x*lg x)≤
  ∑ p∈S_hi,1/(p:ℝ)^2:=by
  have h1:(84/100:ℝ)/(x*lg x)≤Qx x*f x:=by
   dsimp only [f]
   have:Qx x*(1/(x^2*lg x))=Qx x/(x^2*lg x):=by ring
   rw [this,dv (by positivity) (by positivity)]
   have hJ:0<x*lg x:=mul_pos (by linarith) hai
   nlinarith
  have h2:Qx a*f a≤(107/100:ℝ)/(a*lg a):=by
   dsimp only [f]
   have:Qx a*(1/(a^2*lg a))=Qx a/(a^2*lg a):=by ring
   rw [this,dv (by positivity) (by positivity)]
   have hJ:0<a*lg a:=mul_pos (by linarith) (by linarith)
   nlinarith
  have h3:(1512/1000:ℝ)*(1/(a*lg a)-1/(x*lg x))=
   (1512/1000:ℝ)/(a*lg a)-(1512/1000:ℝ)/(x*lg x):=by ring
  have h4:(442/1000:ℝ)/(a*lg a)-(672/1000:ℝ)/(x*lg x)=
   (84/100:ℝ)/(x*lg x)-(107/100:ℝ)/(a*lg a)+
   ((1512/1000:ℝ)/(a*lg a)-(1512/1000:ℝ)/(x*lg x)):=by ring
  linarith [hhl,hnG,h1,h2,h3,h4]
 have huJ:a*lg a≤(78/100:ℝ)*(s0 x*lg x):=by
  have h1:=m2 hhJ hlC (by linarith) (by positivity)
  calc a*lg a≤(1415/1000:ℝ)*s0 x*((55/100:ℝ)*lg x):=h1
   _=(77825/100000:ℝ)*(s0 x*lg x):=by ring
   _≤(78/100:ℝ)*(s0 x*lg x):=by
        have:0≤ s0 x*lg x:=by positivity
        nlinarith
 have hdP:(566/1000:ℝ)/(s0 x*lg x)≤(442/1000:ℝ)/(a*lg a):=by
  rw [dv (by positivity) (by positivity)]; nlinarith
 have heo:(77:ℝ)≤ s0 x:=by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
 have hdN:(672/1000:ℝ)/(x*lg x)≤(9/1000:ℝ)/(s0 x*lg x):=by
  rw [dv (by positivity) (by positivity)]
  have hsq:s0 x*s0 x=x:=mq (by linarith)
  nlinarith [ml heo (by positivity : 0≤ s0 x*lg x)]
 have hrM:(557/1000:ℝ)/(s0 x*lg x)≤∑ p∈S_hi,1/(p:ℝ)^2:=by
  have:(557/1000:ℝ)/(s0 x*lg x)=
   (566/1000:ℝ)/(s0 x*lg x)-(9/1000:ℝ)/(s0 x*lg x):=by ring
  linarith
 have hiL:-(49/100:ℝ)*∑ p∈S_hi,1/(p:ℝ)^2≤
  -(25/100:ℝ)/(s0 x*lg x):=by
  have h1:=mul_le_mul_of_nonpos_left hrM (by norm_num : -(49/100 : ℝ)≤0)
  have h2:-(49/100:ℝ)*((557/1000:ℝ)/(s0 x*lg x))=
   -(27293/100000:ℝ)/(s0 x*lg x):=by ring
  have hJ:0<s0 x*lg x:=by positivity
  have h3:-(27293/100000:ℝ)/(s0 x*lg x)≤
   -(25/100:ℝ)/(s0 x*lg x):=
   dd (by norm_num) hJ.le
  linarith
 exact hrC.trans hiL
private lemma QcL
 (hal:∀ x:ℝ,3000≤x→
  |Qp x-x^2/2+lg (2*p0)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2))
 (hint:∀ x:ℝ,1≤x→In (fun u=>(Qb u-u)/u^2) (Io x))
 (hI:∀ x:ℝ,6000≤x→
  |Qau x+lg (2*p0)/x| ≤(7/100:ℝ)*(s0 x)⁻¹)
 (hbQ:Te (fun R=>Qm R-lg (lg R)) aT
  (𝓝 eu))
 {x:ℝ} (hx:6000≤x):
 Qm x-eu-lg (lg x)-
  (Qb x-x)/(x*lg x)≤
  (15/100:ℝ)/(s0 x*lg x):=by
 let φ:ℝ→ℝ:=fun u=>(Qb u-u)/u^2
 let h:ℝ→ℝ:=fun u=>1/lg u+1/(lg u)^2
 let g:ℝ→ℝ:=fun u=>(lg u+2)/(u*(lg u)^3)
 have hx0:0<x:=by linarith
 have hdq:(86/10:ℝ)≤lg x:=by
  have hgZ:(86/10:ℝ)≤lg (6000:ℝ):=by
   have h1:=QV 5 (by omega : 1≤6000)
   have h2:860000000≤Qf 5 6000:=by decide
   have h2R:(860000000:ℝ)≤(Qf 5 6000:ℝ):=by exact_mod_cast h2
   have hM:(Qd:ℝ)=100000000:=by dsimp only [Qd]; norm_num
   rw [hM] at h1
   have hc:((6000:ℕ):ℝ)=(6000:ℝ):=by norm_num
   rw [hc] at h1; linarith
  exact hgZ.trans (ll (by norm_num) hx)
 have hai:0<lg x:=by linarith
 have hφ_int:In φ (Io x):=hint x (by linarith)
 have hbq:Co h (Set.Ici x):=by
  have hby:Co lg (Set.Ici x):=
   cu.mono fun u hu=>m5.mpr (by linarith [Set.mem_Ici.mp hu])
  have hgv:∀ u∈Set.Ici x,lg u≠0:=fun u hu=>
   (l0 (by linarith [Set.mem_Ici.mp hu])).ne'
  exact (cO.div hby hgv).add
   (cO.div (hby.pow 2) fun u hu=>pw 2 (hgv u hu))
 have hrv:∀ u∈Io x,‖h u‖≤2:=by
  intro u hu
  have hlu:(86/10:ℝ)≤lg u:=hdq.trans (ll hx0 (mo.mp hu).le)
  rw [nr,af (by dsimp only [h]; positivity)]
  dsimp only [h]
  have h1:1/lg u≤1:=by rw [div_le_one (by linarith)]; linarith
  have h2:1/(lg u)^2≤1:=by rw [div_le_one (by positivity)]; nlinarith
  linarith
 have hφh_int:In (fun t=>φ t*h t) (Io x):=by
  have hmul:Ie (fun t=>h t*φ t) (Me.restrict (Io x)):=
   hφ_int.bdd_mul ((hbq.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable me)
    (ae_restrict_of_forall_mem me hrv)
  exact hmul.congr (ae_restrict_of_forall_mem me fun t _=>mc (h t) (φ t))
 have hmM:∀ R:ℝ,x≤R→
  (Qm R-lg (lg R))-(Qm x-lg (lg x))=
  (Qb R-R)/(R*lg R)-(Qb x-x)/(x*lg x)+
  ∫ t in x..R,φ t*h t:=by
  intro R hxR
  let f:ℝ→ℝ:=fun t=>1/(t*lg t)
  let f':ℝ→ℝ:=fun t=>-(lg t+1)/(t^2*(lg t)^2)
  have hQ:∀ t∈I1 x R,Ha f (f' t) t:=by
   intro t ht
   have ht0:0<t:=by linarith [ht.1]
   have hlt:0<lg t:=l0 (by linarith [ht.1])
   have hah:Ha (fun u=>u*lg u) (lg t+1) t:=by
    refine ((aa t).mul (ah ht0.ne')).congr_deriv ?_
    simp [mul_inv_cancel₀ ht0.ne',add_comm]
   have hinv:=hah.inv (mn ht0.ne' hlt.ne')
   refine (hinv.congr_of_eventuallyEq (Fi fun u=>by simp [f])).congr_deriv ?_
   dsimp only [f']; field_simp [ht0.ne',hlt.ne']
  have hbt:Co f' (I1 x R):=by
   have hby:Co lg (I1 x R):=
    cu.mono fun t ht=>m5.mpr (by linarith [ht.1])
   refine d2 (hby.add cO).neg
    ((continuousOn_pow 2).mul (hby.pow 2)) fun t ht=>?_
   have ht0:0<t:=by linarith [ht.1]
   have hlt:0<lg t:=l0 (by linarith [ht.1])
   positivity
  have hab:=QcG (fun n=>Λ n) f f' (by linarith) hxR hQ hbt
  have hfD:∑ n∈Ioc ⌊x⌋₊ ⌊R⌋₊,Λ n*f n=Qm R-Qm x:=by
   dsimp only [Qm,f]
   have hE:Ic 1 ⌊x⌋₊⊆Ic 1 ⌊R⌋₊:=Ib (fo hxR)
   have hp5:Ic 1 ⌊R⌋₊ \ Ic 1 ⌊x⌋₊=Ioc ⌊x⌋₊ ⌊R⌋₊:=by
    ext n; simp only [Finset.mem_sdiff,mI,Finset.mem_Ioc]
    have hoO:1≤⌊x⌋₊:=Nat.le_floor (by norm_num; linarith)
    omega
   rw [←Finset.sum_sdiff hE,hp5]
   have:∀ n:ℕ,Λ n*(1/((n:ℝ)*lg (n:ℝ)))=Λ n/((n:ℝ)*lg (n:ℝ)):=
    fun n=>by ring
   simp_rw [this]; ring
  have hsc:∫ t in x..R,t*(-(f' t))=
   (lg (lg R)-1/lg R)-(lg (lg x)-1/lg x):=by
   have hd:∀ t∈uc x R,
    Ha (fun u=>lg (lg u)-1/lg u) (t*(-(f' t))) t:=by
    intro t ht
    rw [uI hxR] at ht
    have ht0:0<t:=by linarith [ht.1]
    have hlt:0<lg t:=l0 (by linarith [ht.1])
    have hd1:Ha (fun u=>lg (lg u)) ((lg t)⁻¹*t⁻¹) t:=
     (ah hlt.ne').comp t (ah ht0.ne')
    have hd2:Ha (fun u=>1/lg u) (-t⁻¹/(lg t)^2) t:=by
     have:=(ah ht0.ne').inv hlt.ne'
     exact this.congr_of_eventuallyEq (Fi fun u=>by simp [oe])
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [f']; field_simp [ht0.ne',hlt.ne']; ring
   have hc:Co (fun t=>t*(-(f' t))) (I1 x R):=
    c0.mul hbt.neg
   exact il hd (hc.intervalIntegrable_of_Icc hxR)
  have hφh_eq:∀ t∈I1 x R,φ t*h t=Qb t*(-f' t)-t*(-f' t):=by
   intro t ht
   have ht0:0<t:=by linarith [ht.1]
   have hlt:0<lg t:=l0 (by linarith [ht.1])
   dsimp only [φ,h,f']; field_simp [ht0.ne',hlt.ne']
  have hint_φh:It (fun t=>φ t*h t) Me x R:=by
   rw [i8 hxR]
   exact hφh_int.mono_set Iu
  have hfC:It (fun t=>t*(-f' t)) Me x R:=
   (c0.mul hbt.neg).intervalIntegrable_of_Icc hxR
  have hsi:∫ t in x..R,φ t*h t=
   (∫ t in x..R,Qb t*(-f' t))-∫ t in x..R,t*(-f' t):=by
   have hak:∫ t in x..R,φ t*h t=∫ t in x..R,(Qb t*(-f' t)-t*(-f' t)):=
    i0 fun t ht=>hφh_eq t (by rwa [uI hxR] at ht)
   rw [hak]
   have h1:It (fun t=>Qb t*(-f' t)) Me x R:=by
    have hsum:=hint_φh.add hfC
    refine hsum.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Fi fun t ht=>?_))
    rw [uo hxR] at ht
    linarith [hφh_eq t ⟨ht.1.le,ht.2⟩]
   exact i6 h1 hfC
  have hsW:∫ t in x..R,Qb t*(-f' t)=-(∫ t in x..R,Qb t*f' t):=by
   have:(fun t=>Qb t*(-f' t))=fun t=>-(Qb t*f' t):=by ext t; ring
   rw [this,intervalIntegral.integral_neg]
  have hv8:Qm R-Qm x=Qb R/(R*lg R)-Qb x/(x*lg x)-
   ∫ t in x..R,Qb t*f' t:=by
   rw [←hfD]; dsimp only [Qb,f] at hab ⊢
   simpa only [mul_one_div] using hab
  have hR0:0<R:=by linarith
  have hdQ:0<lg R:=l0 (by linarith)
  have hrW:(Qb R-R)/(R*lg R)=Qb R/(R*lg R)-1/lg R:=by
   field_simp [hR0.ne',hdQ.ne']
  have hvo:(Qb x-x)/(x*lg x)=Qb x/(x*lg x)-1/lg x:=by
   field_simp [hx0.ne',hai.ne']
  linarith
 have hrE:Qm x-eu-lg (lg x)-
  (Qb x-x)/(x*lg x)=-∫ t in Io x,φ t*h t:=by
  have hcF:Te (fun R=>∫ t in x..R,φ t*h t) aT
   (𝓝 (∫ t in Io x,φ t*h t)):=
   i7 x hφh_int tendsto_id
  have hix:Te (fun R=>(Qb R-R)/(R*lg R)) aT (𝓝 0):=by
   refine s6 (a:=fun R=>(7/100:ℝ)/lg R) ?_ ?_
   ·filter_upwards [ee (3400:ℝ)] with R hR
    have hbd:=Qar hal hR
    have hR0:0<R:=by linarith
    have hdQ:0<lg R:=l0 (by linarith)
    rw [nr,abs_div,ab (mul_pos hR0 hdQ)]
    have hfu: |Qb R-R| ≤(7/100:ℝ)*R:=al.mpr ⟨by linarith,by linarith⟩
    rw [dv (mul_pos hR0 hdQ) hdQ]
    nlinarith
   ·simpa [dq] using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (7/100:ℝ)
  have hiT:Te (fun R=>(Qm R-lg (lg R))-(Qm x-lg (lg x)))
   aT (𝓝 (eu-(Qm x-lg (lg x)))):=
   hbQ.sub te
  have hiW:Te (fun R=>(Qb R-R)/(R*lg R)-(Qb x-x)/(x*lg x)+
   ∫ t in x..R,φ t*h t) aT
   (𝓝 (0-(Qb x-x)/(x*lg x)+∫ t in Io x,φ t*h t)):=
   (hix.sub te).add hcF
  have hpG:(fun R=>(Qm R-lg (lg R))-(Qm x-lg (lg x)))=ᶠ[aT]
   (fun R=>(Qb R-R)/(R*lg R)-(Qb x-x)/(x*lg x)+
    ∫ t in x..R,φ t*h t):=by
   filter_upwards [ee x] with R hR using hmM R hR
  have hay:=td (hiT.congr' hpG) hiW
  linarith
 have ha7:∀ t:ℝ,x<t→ Co g (I1 x t):=by
  intro t _
  have hby:Co lg (I1 x t):=
   cu.mono fun s hs=>m5.mpr (by linarith [hs.1])
  refine d2 (hby.add cO)
   (c0.mul (hby.pow 3)) fun s hs=>?_
  have hs0:0<s:=by linarith [hs.1]
  have hls:0<lg s:=l0 (by linarith [hs.1])
  positivity
 have hd0:∀ t:ℝ,x<t→∫ s in ic x t,g s=h x-h t:=by
  intro t hxt
  rw [←i2 hxt.le]
  have hd:∀ s∈uc x t,Ha (fun u=>-h u) (g s) s:=by
   intro s hs
   rw [uI hxt.le] at hs
   have hs0:0<s:=by linarith [hs.1]
   have hls:0<lg s:=l0 (by linarith [hs.1])
   have hd1:Ha (fun u=>1/lg u) (-s⁻¹/(lg s)^2) s:=
    ((ah hs0.ne').inv hls.ne').congr_of_eventuallyEq
     (Fi fun u=>by simp [oe])
   have hd2:Ha (fun u=>1/(lg u)^2)
    (-(2*lg s*s⁻¹)/((lg s)^2)^2) s:=by
    have hsq:Ha (fun u=>(lg u)^2) (2*lg s*s⁻¹) s:=by
     refine ((ah hs0.ne').pow 2).congr_deriv ?_; ring
    exact (hsq.inv (pw 2 hls.ne')).congr_of_eventuallyEq
     (Fi fun u=>by simp [oe])
   refine (hd1.add hd2).neg.congr_deriv ?_
   dsimp only [g]; field_simp [hs0.ne',hls.ne']; ring
  rw [il hd ((ha7 t hxt).intervalIntegrable_of_Icc hxt.le)]
  ring
 have hcT:∀ s:ℝ,x<s→0≤g s:=by
  intro s hxs; dsimp only [g]
  have hs0:0<s:=by linarith
  have hls:0<lg s:=l0 (by linarith)
  positivity
 let μ:=Me.restrict (Io x)
 let K:ℝ→ℝ→ℝ:=fun t s=>if s<t then φ t*g s else 0
 have hcW:Ie (Function.uncurry K) (μ.prod μ):=by
  have hgq:Measurable g:=
   (Real.measurable_log.add measurable_const).div (measurable_id.mul (Real.measurable_log.pow_const 3))
  have hgN:AE (Function.uncurry K) (μ.prod μ):=by
   have h1:AE (fun p:ℝ×ℝ=>φ p.1*g p.2) (μ.prod μ):=
    (hφ_int.aestronglyMeasurable.comp_fst).mul (hgq.aestronglyMeasurable.comp_snd)
   have hs5:MeasurableSet {p:ℝ×ℝ | p.2<p.1}:=
    measurableSet_lt measurable_snd measurable_fst
   exact h1.indicator hs5 |>.congr (Fi fun ⟨t,s⟩=>by
    simp [Function.uncurry,K,ia])
  refine ⟨hgN,?_⟩
  rw [hasFiniteIntegral_iff_enorm,lintegral_prod _ hgN.enorm]
  have hbound:∫⁻ t,∫⁻ s,‖Function.uncurry K (t,s)‖ₑ ∂μ ∂μ≤
   o0 (h x)*∫⁻ t,‖φ t‖ₑ ∂μ:=by
   rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
   refine lintegral_mono_ae ?_
   filter_upwards [ar me] with t ht
   have hxt:x<t:=mo.mp ht
   have hbk:∫⁻ s,‖K t s‖ₑ ∂μ=‖φ t‖ₑ*∫⁻ s in I2 x t,o0 (g s):=by
    have heq:∀ s∈Io x,‖K t s‖ₑ=
     ia (Set.Iio t) (fun s=>‖φ t‖ₑ*o0 (g s)) s:=by
     intro s hs
     have hgs:=hcT s (mo.mp hs)
     by_cases hst:s<t
     ·simp [K,hst,ia,enorm_mul,Real.enorm_eq_ofReal hgs]
     ·simp [K,hst,ia]
    rw [lintegral_congr_ae ((ae_restrict_iff' me).mpr (Fi heq))]
    rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
     Set.Iio_inter_Ioi,lintegral_const_mul _ (hgq.ennreal_ofReal)]
   rw [show (fun s=>‖Function.uncurry K (t,s)‖ₑ)=(fun s=>‖K t s‖ₑ) from rfl,hbk]
   have heB:∫⁻ s in I2 x t,o0 (g s)=o0 (h x-h t):=by
    have hbO:In g (ic x t):=
     ((ha7 t hxt).intervalIntegrable_of_Icc hxt.le).1
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
     ←ofReal_integral_eq_lintegral_ofReal hbO
      (ae_restrict_of_forall_mem ma fun s hs=>hcT s hs.1),
     hd0 t hxt]
   rw [heB,mc]
   have hvb:0≤h t:=by
    dsimp only [h]; have:0<lg t:=l0 (by linarith); positivity
   gcongr; linarith
  exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ_int.2)
 have hh6:=MeasureTheory.integral_integral_swap hcW
 have hin:∫ t,∫ s,K t s ∂μ ∂μ=h x*Qau x-∫ t in Io x,φ t*h t:=by
  have hbk:∀ t∈Io x,∫ s,K t s ∂μ=φ t*(h x-h t):=by
   intro t ht
   have hxt:x<t:=mo.mp ht
   have heq:(fun s=>K t s)=ia (Set.Iio t) (fun s=>φ t*g s):=by
    ext s; by_cases hst:s<t<;>simp [K,hst,ia]
   rw [heq,i3 measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    Set.Iio_inter_Ioi,Measure.restrict_congr_set Ioo_ae_eq_Ioc,ig,
    hd0 t hxt]
  rw [se me hbk]
  have hE:(fun t=>φ t*(h x-h t))=fun t=>h x*φ t-φ t*h t:=by ext t; ring
  rw [hE,ib (hφ_int.const_mul (h x)) hφh_int,ig]
  rfl
 have hjt:∫ s,∫ t,K t s ∂μ ∂μ=∫ s in Io x,Qau s*g s:=by
  have hbk:∀ s∈Io x,∫ t,K t s ∂μ=Qau s*g s:=by
   intro s hs
   have hxs:x<s:=mo.mp hs
   have heq:(fun t=>K t s)=ia (Io s) (fun t=>φ t*g s):=by
    ext t; by_cases hst:s<t<;>simp [K,hst,ia]
   rw [heq,i3 me,Measure.restrict_restrict me,
    Set.inter_eq_left.mpr (Ii hxs.le),integral_mul_const]
   rfl
  exact se me hbk
 have hjd:Qm x-eu-lg (lg x)-
  (Qb x-x)/(x*lg x)=
  -Qau x*h x+∫ s in Io x,Qau s*g s:=by
  linarith [hrE,hh6,hin,hjt]
 have hie:∀ u:ℝ,6000≤u→ |Qau u| ≤(10/100:ℝ)/s0 u:=by
  intro u hu
  have h1:=hI u hu
  have ht9:lg (2*p0)≤21/10:=by
   have hfi:2*p0≤2^(3:ℕ):=by linarith [Real.pi_lt_d4]
   have:=ll (by positivity) hfi
   rw [l4] at this; push_cast at this; linarith [l7]
  have hhE:0≤lg (2*p0):=ln (by linarith [Real.pi_gt_d4])
  have hsq:(77:ℝ)≤ s0 u:=by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have h2:lg (2*p0)/u≤(3/100:ℝ)/s0 u:=by
   rw [dv (by linarith) (Real.sqrt_pos.mpr (by linarith))]
   have hl8:s0 u*s0 u=u:=mq (by linarith)
   nlinarith
  have ha4: |Qau u| ≤ |Qau u+lg (2*p0)/u| + |lg (2*p0)/u| :=by
   have:=abs_add_le (Qau u+lg (2*p0)/u) (-(lg (2*p0)/u))
   simpa using this
  rw [af (dn hhE (by linarith))] at ha4
  rw [inv_eq_one_div] at h1
  have hsum:(7/100:ℝ)*(1/s0 u)+(3/100:ℝ)/s0 u=
   (10/100:ℝ)/s0 u:=by ring
  linarith
 have hdP:-Qau x*h x≤(115/1000:ℝ)/(s0 x*lg x):=by
  have hIx:=(al.mp (hie x hx)).1
  have hoX:0≤h x:=by dsimp only [h]; positivity
  have hoZ:h x≤(115/100:ℝ)/lg x:=by
   dsimp only [h]
   have h1:1/(lg x)^2≤(15/100:ℝ)/lg x:=by
    rw [dv (by positivity) hai]; nlinarith
   have hsum:1/lg x+(15/100:ℝ)/lg x=(115/100:ℝ)/lg x:=by ring
   linarith
  calc -Qau x*h x≤((10/100:ℝ)/s0 x)*h x:=ml (by linarith) hoX
   _≤((10/100:ℝ)/s0 x)*((115/100:ℝ)/lg x):=
        mf hoZ (by positivity)
   _=(115/1000:ℝ)/(s0 x*lg x):=by ring
 have hmG:In (fun s=>Qau s*g s) (Io x):=by
  have h:=hcW.integral_prod_right
  refine h.congr (ae_restrict_of_forall_mem me fun s hs=>?_)
  have hxs:x<s:=mo.mp hs
  have heq:(fun t=>K t s)=ia (Io s) (fun t=>φ t*g s):=by
   ext t; by_cases hst:s<t<;>simp [K,hst,ia]
  change ∫ t,K t s ∂μ=Qau s*g s
  rw [heq,i3 me,Measure.restrict_restrict me,
   Set.inter_eq_left.mpr (Ii hxs.le),integral_mul_const]; rfl
 have heM:In (fun s:ℝ=>s^(-(3:ℝ)/2)) (Io x):=
  ir (by norm_num) hx0
 have hhq:∫ s in Io x,s^(-(3:ℝ)/2)=2/s0 x:=by
  have hd:∀ s∈Set.Ici x,Ha (fun u:ℝ=>-2*u^(-((1:ℝ)/2))) (s^(-(3:ℝ)/2)) s:=by
   intro s hs
   have hs0:0<s:=by linarith [Set.mem_Ici.mp hs]
   have h1:=(Real.hasDerivAt_rpow_const (p:=-((1:ℝ)/2)) (Oi hs0.ne')).const_mul (-2)
   refine h1.congr_deriv ?_
   have:-((1:ℝ)/2)-1=-(3:ℝ)/2:=by norm_num
   rw [this]; ring
  have hbF:Te (fun u:ℝ=>-2*u^(-((1:ℝ)/2))) aT (𝓝 0):=by
   simpa using (tp (by norm_num : (0 : ℝ)<1/2)).const_mul (-2 : ℝ)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd heM hbF]
  have hsq:x^(-((1:ℝ)/2))=(s0 x)⁻¹:=by
   rw [sw,←rn hx0.le]
  rw [hsq]; ring
 have hdN:∫ s in Io x,Qau s*g s≤(35/1000:ℝ)/(s0 x*lg x):=by
  let C:=(13/100:ℝ)/(lg x)^2
  have hle:∫ s in Io x,Qau s*g s≤∫ s in Io x,C*s^(-(3:ℝ)/2):=by
   refine sI hmG (heM.const_mul C) me fun s hs=>?_
   have hxs:x<s:=mo.mp hs
   have hs0:0<s:=by linarith
   have hls:(86/10:ℝ)≤lg s:=hdq.trans (ll hx0 hxs.le)
   have hIs:=(al.mp (hie s (by linarith))).2
   have hpW:g s≤((13/10:ℝ)/(lg x)^2)/s:=by
    dsimp only [g]
    have h1:lg s+2≤(13/10:ℝ)*lg s:=by linarith
    have h2:(lg x)^2≤(lg s)^2:=by nlinarith [ll hx0 hxs.le]
    rw [div_div,dv (by positivity) (by positivity)]
    have h3:(lg s+2)*((lg x)^2*s)≤
     (13/10:ℝ)*lg s*((lg s)^2*s):=
     m2 h1 (ml h2 hs0.le) (by positivity) (by positivity)
    linarith [show (13/10:ℝ)*lg s*((lg s)^2*s)=
     13/10*(s*lg s^3) by ring]
   have hrp:s^(-(3:ℝ)/2)=1/(s0 s*s):=by
    rw [show -(3:ℝ)/2=-((1:ℝ)/2+1) by norm_num,rn hs0.le,
     ro hs0,r8,←sw,oe]
   calc Qau s*g s≤((10/100:ℝ)/s0 s)*g s:=ml hIs (hcT s hxs)
    _≤((10/100:ℝ)/s0 s)*(((13/10:ℝ)/(lg x)^2)/s):=
         mf hpW (by positivity)
    _=C*(1/(s0 s*s)):=by dsimp only [C]; ring
    _=C*s^(-(3:ℝ)/2):=by rw [hrp]
  rw [ig,hhq] at hle
  have haI:C*(2/s0 x)≤(35/1000:ℝ)/(s0 x*lg x):=by
   dsimp only [C]
   have heq:(13/100:ℝ)/(lg x)^2*(2/s0 x)=
    (26/100:ℝ)/(s0 x*(lg x)^2):=by ring
   rw [heq,dv (by positivity) (by positivity)]
   have hc5:0<s0 x:=Real.sqrt_pos.mpr hx0
   nlinarith [mul_pos hc5 hai]
  exact hle.trans haI
 have hsum:(115/1000:ℝ)/(s0 x*lg x)+
  (35/1000:ℝ)/(s0 x*lg x)=
  (15/100:ℝ)/(s0 x*lg x):=by ring
 linarith [hjd,hdP,hdN,hsum]
private lemma Qdo
 (hal:∀ x:ℝ,3000≤x→
  |Qp x-x^2/2+lg (2*p0)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2))
 (hint:∀ x:ℝ,1≤x→In (fun u=>(Qb u-u)/u^2) (Io x))
 (hI:∀ x:ℝ,6000≤x→
  |Qau x+lg (2*p0)/x| ≤(7/100:ℝ)*(s0 x)⁻¹)
 (hbQ:Te (fun R=>Qm R-lg (lg R)) aT
  (𝓝 eu))
 {n:ℕ} (hn:1≤n) (hx:6000≤lg (n:ℝ)):
 (σ 1 n:ℝ)<ep eu*(n:ℝ)*lg (lg (n:ℝ)):=by
 set x:=lg (n:ℝ)
 have hx0:0<x:=by linarith
 have hai:0<lg x:=l0 (by linarith)
 set ε:=lg (1+1/x)/lg x
 set P:=(Ic 1 ⌊x⌋₊).filter Pr
 let ap:∀ p:ℕ,p.Prime→ℕ:=fun p hp=>Nat.find (QaI hx hp)
 let L:ℝ:=∑ p∈P,if hp:p.Prime then (ap p hp:ℝ)*lg (p:ℝ) else 0
 have hpl:lg ((σ 1 n:ℝ)/(n:ℝ))≤
  (∑ p∈P,if hp:p.Prime then Qt ε p (ap p hp) else 0)+ε*x:=by
  have heq:=QaP hn ε
  have had:∑ p∈n.primeFactors,Qt ε p (n.factorization p)=
   (∑ p∈n.primeFactors.filter (·≤⌊x⌋₊),Qt ε p (n.factorization p))+
   (∑ p∈n.primeFactors.filter (fun p=>¬(p≤⌊x⌋₊)),Qt ε p (n.factorization p)):=
   (sg n.primeFactors (·≤⌊x⌋₊) _).symm
  have h1:∑ p∈n.primeFactors.filter (·≤⌊x⌋₊),Qt ε p (n.factorization p)≤
   ∑ p∈P,if hp:p.Prime then Qt ε p (ap p hp) else 0:=by
   have hE:n.primeFactors.filter (·≤⌊x⌋₊)⊆P:=by
    intro p hp
    have hp':=mm.mp hp
    have hpr:=pr hp'.1
    exact mm.mpr ⟨mI.mpr ⟨hpr.pos,hp'.2⟩,hpr⟩
   calc ∑ p∈n.primeFactors.filter (·≤⌊x⌋₊),Qt ε p (n.factorization p)≤∑ p∈n.primeFactors.filter (·≤⌊x⌋₊),
         (if hp:p.Prime then Qt ε p (ap p hp) else 0):=by
         refine ss fun p hp=>?_
         have hp':=mm.mp hp
         have hpr:=pr hp'.1
         rw [dif_pos hpr]
         exact (QL hx hpr
          ((Nat.cast_le.mpr hp'.2).trans (fl hx0.le))).1 _
    _≤∑ p∈P,if hp:p.Prime then Qt ε p (ap p hp) else 0:=by
         refine sf hE fun p hp _=>?_
         have hp':=mm.mp hp
         rw [dif_pos hp'.2]
         have h0:=(QL hx hp'.2
          ((Nat.cast_le.mpr (mI.mp hp'.1).2).trans (fl hx0.le))).1 0
         rwa [QaV] at h0
  have h2:∑ p∈n.primeFactors.filter (fun p=>¬(p≤⌊x⌋₊)),
   Qt ε p (n.factorization p)≤0:=by
   refine Finset.sum_nonpos fun p hp=>?_
   have hp':=mm.mp hp
   have hpr:=pr hp'.1
   have hcs:x<(p:ℝ):=(la x).trans_le (by exact_mod_cast (by omega : ⌊x⌋₊+1≤p))
   have hbw:lg (1+((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(0+1)-1)))≤
    ε*lg (p:ℝ):=by
    have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hpr.two_le
    have ha3:(p:ℝ)-1≠0:=by linarith
    have hbb:((p:ℝ)-1)/((p:ℝ)*((p:ℝ)^(0+1)-1))=1/(p:ℝ):=by
     simp only [ze,pow_one]; field_simp
    rw [hbb]
    have hhu:lg (1+1/(p:ℝ))≤lg (1+1/x):=
     ll (by positivity) (by gcongr)
    have haA:lg x≤lg (p:ℝ):=ll hx0 hcs.le
    have heu:0<1/x:=by positivity
    have hnn:0≤lg (1+1/x):=ln (by linarith)
    dsimp only [ε]
    rw [dm,lv hai]
    exact (ml hhu hai.le).trans
     (mf haA hnn)
   have hle:=QU hpr hbw (n.factorization p) (Nat.zero_le _)
   rwa [QaV] at hle
  linarith
 have hmn:(∑ p∈P,if hp:p.Prime then Qt ε p (ap p hp) else 0)+ε*x-
  (eu+lg (lg x))=
  (∑ p∈P,if hp:p.Prime then Qal x hx p hp else 0)+
  (Qm x-eu-lg (lg x)-(Qb x-x)/(x*lg x))+
  (1/(x*lg x)-ε)*(L-x):=by
  have hhO:∑ p∈P,(if hp:p.Prime then Qt ε p (ap p hp) else 0)=
   Qm x+(∑ p∈P,if hp:p.Prime then
    lg (1-((p:ℝ)^(ap p hp+1))⁻¹)+QX (l1 p ⌊x⌋₊) (1/(p:ℝ)) else 0)-
   ε*L:=by
   rw [QcB,Finset.mul_sum,←sj,←s8]
   refine su rfl fun p hp=>?_
   have hpr:=(mm.mp hp).2
   rw [dif_pos hpr,dif_pos hpr,dif_pos hpr]
   dsimp only [Qt,QX]
   rw [QE hpr]
   have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hpr.two_le
   have hme:(0:ℝ)<(p:ℝ)^(ap p hpr+1):=by positivity
   have h1m:0<1-((p:ℝ)^(ap p hpr+1))⁻¹:=by
    have:((p:ℝ)^(ap p hpr+1))⁻¹≤1/2:=by
     rw [inv_eq_one_div,dv hme (by norm_num)]
     have:(2:ℝ)≤(p:ℝ)^(ap p hpr+1):=by
      exact_mod_cast (lr hpr.two_le (Nat.le_self_pow (s9 _) p))
     linarith
    linarith
   have hbj:((p:ℝ)^(ap p hpr+1)-1)/((p:ℝ)^(ap p hpr)*((p:ℝ)-1))=
    (1-1/(p:ℝ))⁻¹*(1-((p:ℝ)^(ap p hpr+1))⁻¹):=by
    have hp0:(p:ℝ)≠0:=by linarith
    have ha3:(p:ℝ)-1≠0:=by linarith
    have hhY:(p:ℝ)^(ap p hpr)≠0:=by positivity
    rw [pow_succ]; field_simp
   have hsQ:0<1-1/(p:ℝ):=by
    have:1/(p:ℝ)≤1/2:=od (by norm_num) hp2
    linarith
   rw [hbj,l5 (inv_pos.mpr hsQ).ne' h1m.ne',Real.log_inv]
   have haW:∑ j∈Ic 1 (l1 p ⌊x⌋₊),1/((j:ℝ)*(p:ℝ)^j)=
    ∑ j∈ra (l1 p ⌊x⌋₊),(1/(p:ℝ))^(j+1)/((j+1:ℕ):ℝ):=by
    refine Finset.sum_bij (fun j _=>j-1) ?_ ?_ ?_ ?_
    ·intro j hj; simp only [mI,mr] at hj ⊢; omega
    ·intro j₁ hj₁ j₂ hj₂ heq; simp only [mI] at hj₁ hj₂; omega
    ·intro j hj; simp only [mr] at hj
     exact ⟨j+1,mI.mpr ⟨by omega,by omega⟩,by omega⟩
    ·intro j hj; simp only [mI] at hj
     have hj1:j-1+1=j:=by omega
     rw [hj1,one_div_pow]; ring
   rw [haW]; ring
  have hhU:L-Qb x=
   ∑ p∈P,if hp:p.Prime then ((ap p hp-l1 p ⌊x⌋₊:ℕ):ℝ)*lg (p:ℝ) else 0:=by
   dsimp only [L]; rw [Qax,←s8]
   refine su rfl fun p hp=>?_
   have hp':=mm.mp hp
   rw [dif_pos hp'.2,dif_pos hp'.2]
   have hpx:(p:ℝ)≤x:=
    (Nat.cast_le.mpr (mI.mp hp'.1).2).trans (fl hx0.le)
   have hle:=(QL hx hp'.2 hpx).2.2.1
   rw [cb hle]; ring
  have hnM:∑ p∈P,(if hp:p.Prime then Qal x hx p hp else 0)=
   (∑ p∈P,if hp:p.Prime then
    lg (1-((p:ℝ)^(ap p hp+1))⁻¹)+QX (l1 p ⌊x⌋₊) (1/(p:ℝ)) else 0)-
   (L-Qb x)/(x*lg x):=by
   rw [hhU,Finset.sum_div,←s8]
   refine su rfl fun p hp=>?_
   have hpr:=(mm.mp hp).2
   rw [dif_pos hpr,dif_pos hpr,dif_pos hpr]; rfl
  have hhR:(L-Qb x)/(x*lg x)+(Qb x-x)/(x*lg x)=
   (L-x)/(x*lg x):=by ring
  linarith [hhO,hnM,hhR,
   show (1/(x*lg x)-ε)*(L-x)=(L-x)/(x*lg x)-ε*L+ε*x by ring]
 have how:(1/(x*lg x)-ε)*(L-x)≤(1/100:ℝ)/(s0 x*lg x):=by
  have hε_diff_nn:0≤1/(x*lg x)-ε:=by
   dsimp only [ε]
   have h1:lg (1+1/x)≤1/x:=by
    have h1x:0<1/x:=by positivity
    linarith [lu (by linarith : (0 : ℝ)<1+1/x)]
   have h2:lg (1+1/x)/lg x≤(1/x)/lg x:=
    dd h1 hai.le
   rw [div_div] at h2; linarith
  have hε_diff_ub:1/(x*lg x)-ε≤1/(2*x^2*lg x):=by
   dsimp only [ε]
   have h1:=Qcu (by positivity : (0 : ℝ)≤1/x)
   have h2:(1/x-lg (1+1/x))/lg x≤((1/x)^2/2)/lg x:=
    dd (by linarith) hai.le
   have hl:1/(x*lg x)-lg (1+1/x)/lg x=
    (1/x-lg (1+1/x))/lg x:=by field_simp [hx0.ne',hai.ne']
   have hr:((1/x)^2/2)/lg x=1/(2*x^2*lg x):=by
    field_simp [hx0.ne',hai.ne']
   linarith
  have hlQ:L≤2*x:=by
   set a:=s0 (2*(x+1))
   have huZ:L-Qb x≤a*(2*lg x):=by
    have hrK:L-Qb x=
     ∑ p∈P,if hp:p.Prime then ((ap p hp-l1 p ⌊x⌋₊:ℕ):ℝ)*lg (p:ℝ) else 0:=by
     dsimp only [L]; rw [Qax,←s8]
     refine su rfl fun p hp=>?_
     have hp':=mm.mp hp
     rw [dif_pos hp'.2,dif_pos hp'.2]
     have hle:=(QL hx hp'.2
      ((Nat.cast_le.mpr (mI.mp hp'.1).2).trans (fl hx0.le))).2.2.1
     rw [cb hle]; ring
    rw [hrK]
    set P_lo:=P.filter (·≤⌊a⌋₊)
    have hkn:∀ p∈P,p∉P_lo→
     (if hp:p.Prime then ((ap p hp-l1 p ⌊x⌋₊:ℕ):ℝ)*lg (p:ℝ) else 0)=0:=by
     intro p hp hnot
     have hp':=mm.mp hp
     rw [dif_pos hp'.2]
     have hcs:a<(p:ℝ):=by
      have:⌊a⌋₊<p:=by
       by_contra hle; exact hnot (mm.mpr ⟨hp,by omega⟩)
      exact (la a).trans_le (by exact_mod_cast this)
     have hpx:(p:ℝ)≤x:=
      (Nat.cast_le.mpr (mI.mp hp'.1).2).trans (fl hx0.le)
     have ⟨hoK,hdp⟩:=(QL hx hp'.2 hpx).2.2.2.1 hcs
     dsimp only [ap]; rw [hoK,hdp]; simp
    rw [←s5 (fi _ P) hkn]
    calc ∑ p∈P_lo,(if hp:p.Prime then ((ap p hp-l1 p ⌊x⌋₊:ℕ):ℝ)*lg (p:ℝ) else 0)≤∑ _p∈P_lo,(2*lg x):=by
          refine ss fun p hp=>?_
          have hp':=mm.mp (mm.mp hp).1
          rw [dif_pos hp'.2]
          have hpx:(p:ℝ)≤x:=
           (Nat.cast_le.mpr (mI.mp hp'.1).2).trans (fl hx0.le)
          have hub:=(QL hx hp'.2 hpx).2.2.2.2
          have hlp:0≤lg (p:ℝ):=ln (by exact_mod_cast hp'.2.one_lt.le)
          have hm7:((ap p hp'.2-l1 p ⌊x⌋₊:ℕ):ℝ)≤(ap p hp'.2:ℝ):=by
           exact_mod_cast Nat.sub_le _ _
          nlinarith
     _=(P_lo.card:ℝ)*(2*lg x):=by rw [Finset.sum_const,nsmul_eq_mul]
     _≤(⌊a⌋₊:ℝ)*(2*lg x):=by
          have hE:P_lo⊆Ic 1 ⌊a⌋₊:=fun p hp=>by
           have h1:=mm.mp hp
           exact mI.mpr ⟨(mI.mp (mm.mp h1.1).1).1,h1.2⟩
          have hc2:P_lo.card≤⌊a⌋₊:=by
           have:=Finset.card_le_card hE
           rwa [Nat.card_Icc,Nat.add_sub_cancel] at this
          exact ml (by exact_mod_cast hc2) (by positivity)
     _≤a*(2*lg x):=ml (fl (by positivity)) (by positivity)
   have huc:=(Qar hal (t:=x) (by linarith)).2
   have hhJ:a≤2*s0 x:=by
    dsimp only [a]; rw [Real.sqrt_le_left (by positivity)]
    have:(2*s0 x)^2=4*x:=by rw [mul_pow,Real.sq_sqrt hx0.le]; ring
    linarith
   have hfU:lg x≤ s0 x/5:=by
    have h1:lg (x^((1:ℝ)/4))≤x^((1:ℝ)/4)/ep 1:=by
     have h2:=lu (d0 (by positivity : 0<x^((1 : ℝ)/4)) (eo 1))
     rw [ld (by positivity) (eo 1).ne',lx] at h2; linarith
    rw [l6 hx0] at h1
    have hhT:(27/10:ℝ)≤ep 1:=by linarith [en]
    have h2:lg x≤(40/27:ℝ)*x^((1:ℝ)/4):=by
     have hdiv:=d1 (by positivity : 0≤x^((1 : ℝ)/4)) (by norm_num) hhT
     linarith
    have htU:(8:ℝ)≤x^((1:ℝ)/4):=by
     have h8:((8:ℝ)^(4:ℝ))≤x:=by norm_num; linarith
     have h9:=rr (by positivity) h8 (by norm_num : (0 : ℝ)≤1/4)
     rwa [←ru (by norm_num),show (4 : ℝ)*((1 : ℝ)/4)=1 by norm_num,r8] at h9
    have huX:x^((1:ℝ)/4)*x^((1:ℝ)/4)=s0 x:=by
     rw [←ro hx0,sw]; norm_num
    nlinarith [mf htU (by positivity : 0≤x^((1 : ℝ)/4))]
   have huU:s0 x*s0 x=x:=mq hx0.le
   have hah:a*(2*lg x)≤(4/5:ℝ)*x:=by
    have h1:=m2 hhJ (mf hfU (by norm_num : (0 : ℝ)≤2))
     (by positivity) (by positivity)
    nlinarith
   linarith
  have heo:(77:ℝ)≤ s0 x:=by rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  calc (1/(x*lg x)-ε)*(L-x)≤(1/(x*lg x)-ε)*x:=mf (by linarith) hε_diff_nn
   _≤(1/(2*x^2*lg x))*x:=ml hε_diff_ub hx0.le
   _=1/(2*x*lg x):=by field_simp [hx0.ne',hai.ne']
   _≤(1/100:ℝ)/(s0 x*lg x):=by
        rw [dv (by positivity) (by positivity)]
        have hsq:s0 x*s0 x=x:=mq hx0.le
        nlinarith [ml heo (by positivity : 0≤ s0 x*lg x)]
 have hT:=Qdn hal hx
 have hM:=QcL hal hint hI hbQ hx
 have ham:0<s0 x*lg x:=by positivity
 have hks:-(25/100:ℝ)/(s0 x*lg x)+
  (15/100:ℝ)/(s0 x*lg x)+
  (1/100:ℝ)/(s0 x*lg x)<0:=by
  have:-(25/100:ℝ)/(s0 x*lg x)+
   (15/100:ℝ)/(s0 x*lg x)+
   (1/100:ℝ)/(s0 x*lg x)=
   -(9/100:ℝ)/(s0 x*lg x):=by ring
  rw [this]; exact div_neg_of_neg_of_pos (by norm_num) ham
 have heD:lg ((σ 1 n:ℝ)/(n:ℝ))<
  eu+lg (lg x):=by
  linarith [hpl,hmn,hT,hM,how,hks]
 have haw:0<(σ 1 n:ℝ)/(n:ℝ):=by
  have h1:1≤σ 1 n:=by
   rw [ArithmeticFunction.sigma_apply]; simp only [pow_one]
   exact Finset.single_le_sum (f:=fun d:ℕ=>d) (fun _ _=>Nat.zero_le _)
    (Nat.one_mem_divisors.mpr (by omega))
  exact d0 (by exact_mod_cast h1) (by positivity)
 have hc7:=Real.exp_lt_exp.mpr heD
 rw [Real.exp_log haw,Real.exp_add,Real.exp_log hai] at hc7
 have hX:(0:ℝ)<(n:ℝ):=by positivity
 rw [div_lt_iff₀ hX] at hc7
 linarith
theorem Qb8
 (hal:∀ x:ℝ,3000≤x→
  |Qp x-x^2/2+lg (2*p0)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2))
 (hint:∀ x:ℝ,1≤x→In (fun u=>(Qb u-u)/u^2) (Io x))
 (hI:∀ x:ℝ,6000≤x→
  |Qau x+lg (2*p0)/x| ≤(7/100:ℝ)*(s0 x)⁻¹)
 (hbQ:Te (fun R=>Qm R-lg (lg R)) aT
  (𝓝 eu)):
 ∀ n>5040,Even n→2*n<σ 1 n→
  (σ 1 n:ℝ)<ep eu*n*lg (lg n):=by
 intro n hn hhd _
 by_cases h1:n<10080
 ·exact Qdr hn h1 hhd
 ·by_cases h2:lg (n:ℝ)≤6000
  ·exact Qdp (by omega) h2
  ·exact Qdo hal hint hI hbQ (by omega) (le_of_not_ge h2)
end OMA.RobinCA
namespace OMA.RobinHadamard
open Real MeasureTheory Filter Topology ArithmeticFunction Finset
open scoped BigOperators
private lemma QdA:(1144/1000:ℝ)<lg p0:=by
 rw [Real.lt_log_iff_exp_lt ps]
 have h1:ep (1144/1000:ℝ)=ep 1*ep (144/1000:ℝ):=by
  rw [←Real.exp_add]; ring_nf
 have h2:ep (144/1000:ℝ)≤1+(144/1000:ℝ)+(144/1000:ℝ)^2/2+
  (144/1000:ℝ)^3/6+(144/1000:ℝ)^4:=by
  have hb:=Real.exp_bound (x:=(144/1000:ℝ)) (n:=4)
   (by norm_num) (by norm_num)
  rw [sn,sn,sn,
   sn,Finset.sum_range_zero] at hb
  simp only [Nat.factorial] at hb
  have hfu:=(abs_sub_le_iff.mp hb).1
  norm_num at hfu ⊢
  linarith
 have he:ep 1<2718281829/1000000000:=by
  have:=el; linarith
 have hpi:(31415/10000:ℝ)<p0:=by
  have:=Real.pi_gt_d4; linarith
 rw [h1]
 have hJ:0<ep 1:=eo 1
 nlinarith
private lemma Qc3:(ag 16:ℝ)=2436559/720720:=by
 have h:ag 16=(2436559/720720:ℚ):=by
  simp only [ag,sn,Finset.sum_range_zero]
  norm_num
 rw [h]
 norm_num
private lemma Qc0 (k:ℕ) (hk:1≤k):
 (1:ℝ)/(2*((k:ℝ)+1)*((k:ℝ)+2))≤Ze k 1:=by
 have hJ:(0:ℝ)<k:=cp.mpr hk
 have h1:(1:ℝ)/(2*((k:ℝ)+1)^2)≤Ze k 1:=by
  rw [Ze,i2 (by linarith : (k : ℝ)≤k+1)]
  have hco:(1:ℝ)/(2*((k:ℝ)+1)^2)=
   ∫ x:ℝ in ic (k:ℝ) (k+1),(x-k)/((k:ℝ)+1)^2:=by
   rw [←i2 (by linarith : (k : ℝ)≤k+1),
    intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun x:ℝ=>x) (k:ℝ)]
   simp only [sub_self,add_sub_cancel_left]
   rw [integral_id]
   norm_num
   ring
  rw [hco]
  refine sI ?_ ?_ ma fun x hx=>?_
  ·exact ((c1.sub ct).div_const _).continuousOn.integrableOn_Icc.mono_set
    Il
  ·exact (ZetaAsymptotics.term_welldef hk zero_lt_one).1
  ·have hxk:0≤x-k:=sub_nonneg.mpr hx.1.le
   have hgT:0<x:=hJ.trans hx.1
   have hsq:x^((1:ℝ)+1)=x^2:=by
    rw [show (1:ℝ)+1=(2:ℕ) by norm_num,rt]
   rw [hsq]
   exact d1 hxk (sq_pos_of_pos hgT)
    (sq_le_sq' (by linarith) hx.2)
 refine lr ?_ h1
 have hk1:(0:ℝ)<(k:ℝ)+1:=by positivity
 have hk2:(0:ℝ)<(k:ℝ)+2:=by positivity
 rw [one_div_le_one_div (by positivity) (by positivity)]
 nlinarith
private lemma QbU:
 eu≤(ag 16:ℝ)-lg 16-1/34:=by
 have hvO:∑' n:ℕ,Ze (n+1) 1=1-eu:=
  ZetaAsymptotics.term_tsum_one.tsum_eq
 have hfF:=ZetaAsymptotics.term_tsum_one.summable
 have had:∑ n∈ra 15,Ze (n+1) 1+
  ∑' n:ℕ,Ze (n+15+1) 1=
  ∑' n:ℕ,Ze (n+1) 1:=
  hfF.sum_add_tsum_nat_add 15
 have hrR:∑ n∈ra 15,Ze (n+1) 1=
  lg 16-(ag 16:ℝ)+1:=by
  have:=ZetaAsymptotics.termSum_one 15
  unfold ZetaAsymptotics.termSum at this
  simpa [show (15:ℝ)+1=16 by norm_num] using this
 have hsN:(1/34:ℝ)≤∑' n:ℕ,Ze (n+15+1) 1:=by
  have hau:HasSum (fun n:ℕ=>
   (1/2:ℝ)*(1/((n:ℝ)+17)-1/((n:ℝ)+18))) (1/34):=by
   rw [aq]
   ·have haV:∀ N:ℕ,
     ∑ n∈ra N,(1/2:ℝ)*(1/((n:ℝ)+17)-1/((n:ℝ)+18))=
      1/34-(1/2)*(1/((N:ℝ)+17)):=by
     intro N
     induction N with
     | zero=>norm_num
     | succ N ih=>
      rw [sn,ih]
      push_cast
      ring
    simp_rw [haV]
    have hay:Te (fun N:ℕ=>(1/2:ℝ)*(1/((N:ℝ)+17))) aT (𝓝 (0:ℝ)):=by
     have h1:Te (fun N:ℕ=>(N:ℝ)+17) aT aT:=
      tn.atTop_add te
     have h2:Te (fun N:ℕ=>(1:ℝ)/((N:ℝ)+17)) aT (𝓝 0):=
      te.div_atTop h1
     simpa using te.mul h2
    simpa using te.sub hay
   ·intro n
    have h1:(0:ℝ)<(n:ℝ)+17:=by positivity
    have h2:(n:ℝ)+17≤(n:ℝ)+18:=by linarith
    have:=od h1 h2
    linarith
  rw [←hau.tsum_eq]
  refine ts (fun n=>?_) hau.summable
   ((si 15).mpr hfF)
  have hge:=Qc0 (n+15+1) (by omega)
  refine lr (le_of_eq ?_) hge
  push_cast
  have h1:((n:ℝ)+17)≠0:=by positivity
  have h2:((n:ℝ)+18)≠0:=by positivity
  field_simp
  ring
 linarith
private lemma Qbm:
 2+eu-lg (4*p0)<49/1000:=by
 have hpK:lg 16=4*lg 2:=by
  rw [show (16:ℝ)=(2:ℝ)^(4:ℕ) by norm_num,l4]
  norm_num
 have hmD:lg (4*p0)=2*lg 2+lg p0:=by
  rw [l5 (by norm_num) ps.ne',
   show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,l4]
  norm_num
 have haA:(693147/1000000:ℝ)<lg 2:=by
  have:=Real.log_two_gt_d9; linarith
 have hpi:=QdA
 have hew:=QbU
 rw [Qc3,hpK] at hew
 rw [hmD]
 linarith
noncomputable def xi (s:ℂ):ℂ:=
 s*(s-1)*cm s+1
private lemma QaM:De ℂ xi:=by
 unfold xi
 exact ((db.mul (db.sub_const 1)).mul
  differentiable_completedZeta₀).add_const 1
private lemma QaA (S:Set ℂ):An ℂ xi S:=
 QaM.differentiableOn.analyticOnNhd isOpen_univ |>.mono (Set.subset_univ S)
private lemma QaN:xi 0=1:=by
 simp [xi]
private lemma Qc4:xi 1=1:=by
 simp [xi]
private lemma Qa7 (s:ℂ):xi (1-s)=xi s:=by
 simp only [xi,completedRiemannZeta₀_one_sub]
 ring
private lemma QaK {s:ℂ} (hs0:s≠0) (hs1:s≠1):
 xi s=s*(s-1)*completedRiemannZeta s:=by
 rw [xi,completedRiemannZeta_eq]
 have h1s:(1:ℂ)-s≠0:=sb.mpr hs1.symm
 field_simp [hs0,h1s]
 ring
private lemma Qu {s:ℂ} (hs0:s≠0) (hs1:s≠1)
 (hG:Ga s≠0):
 xi s=s*(s-1)*Ga s*ri s:=by
 rw [QaK hs0 hs1,riemannZeta_def_of_ne_zero hs0]
 field_simp [hG]
private lemma Qct:
 de xi 0=-((eu-l3 (4*p0))/2+1):=by
 have hd:Ha xi (-cm 0) 0:=by
  unfold xi
  have h1:Ha (fun s:ℂ=>s*(s-1)) (-1) 0:=by
   have:=(aa (0:ℂ)).fun_mul ((aa (0:ℂ)).sub_const 1)
   simpa using this
  have h2:Ha cm (de cm 0) 0:=
   (differentiable_completedZeta₀ 0).hasDerivAt
  have h3:=(h1.fun_mul h2).add_const (1:ℂ)
  simpa using h3
 rw [hd.deriv,completedRiemannZeta₀_zero]
private lemma Qdq:
 de xi 1=(eu-l3 (4*p0))/2+1:=by
 have hcomp:Ha (fun s:ℂ=>xi (1-s)) (-de xi 1) 0:=by
  have h1:Ha (fun s:ℂ=>(1:ℂ)-s) (-1) 0:=by
   simpa using (hasDerivAt_const (0:ℂ) (1:ℂ)).fun_sub (aa (0:ℂ))
  have h2:Ha xi (de xi 1) (1-(0:ℂ)):=by
   simpa using (QaM 1).hasDerivAt
  simpa [Function.comp_def] using h2.comp (0:ℂ) h1
 have heq:(fun s:ℂ=>xi (1-s))=xi:=funext Qa7
 rw [heq] at hcomp
 have h:=hcomp.deriv
 rw [Qct] at h
 exact neg_inj.mp h.symm
private lemma Qdv (s:ℂ):
 Ga (sa ℂ s)=sa ℂ (Ga s):=by
 simp only [Gd,map_mul,←Complex.Gamma_conj]
 congr 1
 ·have hkR:((p0:ℂ)).arg≠p0:=by
   rw [Complex.arg_ofReal_of_nonneg ps.le]
   exact ps.ne
  have hcp:=Complex.conj_cpow (p0:ℂ) (-(sa ℂ s)/2) hkR
  rw [Complex.conj_ofReal,map_div₀,map_neg,RingHomCompTriple.comp_apply,
   RingHom.id_apply,map_ofNat] at hcp
  exact hcp
 ·simp [map_div₀,map_ofNat]
private lemma QdP (s:ℂ):xi (sa ℂ s)=sa ℂ (xi s):=by
 rcases eq_or_ne s 0 with rfl | hs0
 ·simp [QaN]
 rcases eq_or_ne s 1 with rfl | hs1
 ·simp [Qc4]
 have hwe:sa ℂ s≠0:=by simpa using hs0
 have heh:sa ℂ s≠1:=by
  intro h; apply hs1; simpa using cn (sa ℂ) h
 have hne:∀ z:ℂ,z≠0→z≠1→0<z.re→
  xi (sa ℂ z)=sa ℂ (xi z):=by
  intro z hz0 hz1 hbD
  have hlA:sa ℂ z≠1:=by
   intro h; apply hz1; simpa using cn (sa ℂ) h
  have hG:Ga z≠0:=Gn hbD
  have hG':Ga (sa ℂ z)≠0:=
   Gn (by simpa using hbD)
  rw [Qu (by simpa using hz0) hlA hG',
   Qu hz0 hz1 hG,Qdv,riemannZeta_conj]
  simp
 by_cases hre:0<s.re
 ·exact hne s hs0 hs1 hre
 ·have htj:0<(1-s).re:=by simp; linarith
  have h1:=hne (1-s) (sb.mpr hs1.symm)
   (by intro h; apply hs0; linear_combination -h) htj
  have hE:sa ℂ (1-s)=1-sa ℂ s:=by simp
  rw [hE,Qa7,Qa7] at h1
  exact h1
private lemma QaO {s:ℂ} (hs:1≤ s.re):
 completedRiemannZeta s≠0:=by
 have hs0:s≠0:=by intro h; rw [h] at hs; norm_num at hs
 have hz:ri s≠0:=rZ hs
 intro h
 rw [riemannZeta_def_of_ne_zero hs0,h,zero_div] at hz
 exact hz rfl
private lemma QR {s:ℂ} (hs:s.re≤0):xi s≠0:=by
 rcases eq_or_ne s 0 with rfl | hs0
 ·rw [QaN]; exact one_ne_zero
 have hs1:s≠1:=by intro h; rw [h] at hs; norm_num at hs
 rw [QaK hs0 hs1,←completedRiemannZeta_one_sub]
 refine mn (mn hs0 (sb.mpr hs1)) ?_
 exact QaO (by simp; linarith)
private lemma Qbd {s:ℂ} (hs:1≤ s.re):xi s≠0:=by
 rw [←Qa7]
 exact QR (by simp; linarith)
private lemma Qaq {s:ℂ} (h0:0<s.re) (h1:s.re<1):
 xi s=0↔ri s=0:=by
 have hs0:s≠0:=by intro h; rw [h] at h0; norm_num at h0
 have hs1:s≠1:=by intro h; rw [h] at h1; norm_num at h1
 have hG:Ga s≠0:=Gn h0
 rw [Qu hs0 hs1 hG]
 simp [hs0,sb.mpr hs1,hG]
private lemma Qo (hRH:Ri) {ρ:ℂ} (hρ:xi ρ=0):
 ρ.re=1/2:=by
 have h0:0<ρ.re:=by
  by_contra h; push Not at h; exact QR h hρ
 have h1:ρ.re<1:=by
  by_contra h; push Not at h; exact Qbd h hρ
 have hz:ri ρ=0:=(Qaq h0 h1).mp hρ
 refine hRH ρ hz ?_ (by intro h; rw [h] at h1; norm_num at h1)
 rintro ⟨n,rfl⟩
 have hre:((-2:ℂ)*((n:ℂ)+1)).re=-2*((n:ℝ)+1):=by simp
 rw [hre] at h0
 linarith [ca (α:=ℝ) n]
private lemma QbA {t:ℝ} (ht:1≤t):
 0≤Hu 0 t-1∧
  Hu 0 t-1≤4*ep (-t):=by
 have ht0:0<t:=by linarith
 have hkC:HasSum (fun n:ℕ=>2*ep (-p0*((n:ℝ)+1)^2*t))
  (Hu 0 t-1):=by
  have h:=HurwitzZeta.hasSum_nat_cosKernel₀ 0 ht0
  simp only [QuotientAddGroup.mk_zero,←HurwitzZeta.evenKernel_eq_cosKernel_of_zero,
   mul_zero,zero_mul,Real.cos_zero,m0] at h
  exact h
 constructor
 ·rw [←hkC.tsum_eq]
  exact tsum_nonneg fun n=>by positivity
 ·have hpQ:0<ep (-t):=eo (-t)
  have hvf:ep (-t)≤1/2:=by
   have h1:ep (-t)≤ep (-1):=Real.exp_le_exp.mpr (by linarith)
   have h2:(2:ℝ)≤ep 1:=by
    have:=en; linarith
   calc ep (-t)≤ep (-1):=h1
    _=(ep 1)⁻¹:=Real.exp_neg 1
    _≤1/2:=by rw [oe]; exact inv_anti₀ (by norm_num) h2
  have haY:HasSum (fun n:ℕ=>2*(ep (-t))^(n+1))
   (2*ep (-t)/(1-ep (-t))):=by
   have hg:=(hasSum_geometric_of_lt_one hpQ.le (by linarith : ep (-t)<1)).mul_left
    (2*ep (-t))
   refine hg.congr_fun fun n=>?_
   rw [pow_succ']; ring
  have hle:Hu 0 t-1≤2*ep (-t)/(1-ep (-t)):=by
   rw [←hkC.tsum_eq,←haY.tsum_eq]
   refine ts (fun n=>?_) hkC.summable haY.summable
   rw [←Real.exp_nat_mul]
   refine mf (Real.exp_le_exp.mpr ?_) (by norm_num)
   have hpi:(1:ℝ)≤p0:=by linarith [Real.two_le_pi]
   have hn1:(1:ℝ)≤(n:ℝ)+1:=by linarith [ca (α:=ℝ) n]
   have hsq:((n:ℝ)+1)≤((n:ℝ)+1)^2:=by nlinarith
   push_cast
   have hse:((n:ℝ)+1)*t≤p0*((n:ℝ)+1)^2*t:=by
    have haT:((n:ℝ)+1)≤p0*((n:ℝ)+1)^2:=by nlinarith
    nlinarith
   linarith
  refine hle.trans ?_
  rw [df (by linarith : 0<1-ep (-t))]
  nlinarith
private lemma QbI (σ:ℝ):
 ∫ x in Io (1:ℝ),ep (-x)*x^(σ-1)≤
  ep ((|σ| +2)*lg (|σ| +2)):=by
 by_cases hσ:σ≤1
 ·have hcH:∀ x∈Io (1:ℝ),ep (-x)*x^(σ-1)≤ep (-x):=by
   intro x hx
   have hx1:(1:ℝ)≤x:=hx.out.le
   exact mul_le_of_le_one_right (eo _).le
    (r9 hx1 (by linarith))
  have hcu:In (fun x:ℝ=>ep (-x)) (Io 1):=by
   simpa using integrableOn_exp_mul_Ioi (a:=-1) (by norm_num) 1
  have hbu:In (fun x:ℝ=>ep (-x)*x^(σ-1)) (Io 1):=by
   refine hcu.mono' ?_ ?_
   ·exact ((cx.comp continuous_neg).aestronglyMeasurable.mul
     ((c0.rpow_const (fun x hx=>Oi (by
      have h1x:(1:ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable
      me))
   ·filter_upwards [ar me] with x hx
    rw [nf (mg (eo _).le (rp (by linarith [hx.out]) _))]
    exact hcH x hx
  calc ∫ x in Io (1:ℝ),ep (-x)*x^(σ-1)≤∫ x in Io (1:ℝ),ep (-x):=
        sI hbu hcu me hcH
   _=ep (-1):=by
        have:=integral_exp_mul_Ioi (a:=-1) (by norm_num) (1 : ℝ)
        simpa using this
   _≤1:=by
        rw [Real.exp_le_one_iff]; norm_num
   _≤ep ((|σ| +2)*lg (|σ| +2)):=by
        rw [Real.one_le_exp_iff]
        exact mg (by positivity) (ln (by linarith [ao σ]))
 ·push Not at hσ
  set m:ℕ:=⌈σ⌉₊
  have hvz:(σ:ℝ)≤(m:ℝ):=Nat.le_ceil σ
  have haQ:0< m:=Nat.ceil_pos.mpr (by linarith)
  have hhm:(m:ℝ)≤ |σ| +2:=by
   have h1:(m:ℝ)<σ+1:=Nat.ceil_lt_add_one (by linarith)
   linarith [le_abs_self σ]
  have hl5:∀ x∈Io (1:ℝ),
   ep (-x)*x^(σ-1)≤ep (-x)*x^((m:ℝ)-1):=by
   intro x hx
   gcongr
   exact hx.out.le
  have hjl:In (fun x:ℝ=>ep (-x)*x^((m:ℝ)-1)) (Io 0):=
   Gm (cp.mpr haQ)
  have hgk:In (fun x:ℝ=>ep (-x)*x^((m:ℝ)-1)) (Io 1):=
   hjl.mono_set (Ii zr)
  have hbu:In (fun x:ℝ=>ep (-x)*x^(σ-1)) (Io 1):=by
   refine hgk.mono' ?_ ?_
   ·exact ((cx.comp continuous_neg).aestronglyMeasurable.mul
     ((c0.rpow_const (fun x hx=>Oi (by
      have h1x:(1:ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable
      me))
   ·filter_upwards [ar me] with x hx
    rw [nf (mg (eo _).le (rp (by linarith [hx.out]) _))]
    exact hl5 x hx
  have hjv:∫ x in Io (0:ℝ),ep (-x)*x^((m:ℝ)-1)=
   ((m-1).factorial:ℝ):=by
   have hm1:(m:ℝ)=((m-1:ℕ):ℝ)+1:=by
    rw [cb haQ]; simp
   have h:=Real.Gamma_eq_integral (cp.mpr haQ)
   rw [←h,hm1,Real.Gamma_nat_eq_factorial]
  have hnu:((m-1).factorial:ℝ)≤(|σ| +2)^m:=by
   have h1:(m-1).factorial≤ m^m:=by
    calc (m-1).factorial≤ m.factorial:=Nat.factorial_le (Nat.sub_le m 1)
     _≤ m^m:=Nat.factorial_le_pow m
   calc ((m-1).factorial:ℝ)≤((m^m:ℕ):ℝ):=by exact_mod_cast h1
    _=(m:ℝ)^m:=by push_cast; rfl
    _≤(|σ| +2)^m:=pow_le_pow_left₀ (ca m) hhm m
  calc ∫ x in Io (1:ℝ),ep (-x)*x^(σ-1)≤∫ x in Io (1:ℝ),ep (-x)*x^((m:ℝ)-1):=
        sI hbu hgk me hl5
   _≤∫ x in Io (0:ℝ),ep (-x)*x^((m:ℝ)-1):=by
        refine setIntegral_mono_set hjl ?_ (Ii zr).eventuallyLE
        filter_upwards [ar me] with x hx
        exact mg (eo _).le (rp hx.out.le _)
   _=((m-1).factorial:ℝ):=hjv
   _≤(|σ| +2)^m:=hnu
   _=ep ((m:ℝ)*lg (|σ| +2)):=by
        rw [←rt,Real.rpow_def_of_pos (by linarith [ao σ])]
        ring_nf
   _≤ep ((|σ| +2)*lg (|σ| +2)):=by
        gcongr
        exact ln (by linarith [ao σ])
private lemma QbC (s:ℂ):
 ‖cm s‖≤4*ep ((‖s‖+3)*lg (‖s‖+3)):=by
 let P:=HurwitzZeta.hurwitzEvenFEPair 0
 have hqz:cm s=mellin P.f_modif (s/2)/2:=rfl
 rw [hqz,nm,Complex.norm_ofNat]
 have hct:MellinConvergent P.f_modif (s/2):=
  (P.isStrongFEPair_toStrongFEPair.hasMellin (s/2)).1
 have had:mellin P.f_modif (s/2)=
  (∫ x in I2 (0:ℝ) 1,(x:ℂ)^(s/2-1)*P.f_modif x)+
  (∫ x in Io (1:ℝ),(x:ℂ)^(s/2-1)*P.f_modif x):=by
  have haG:Io (0:ℝ)=I2 0 1∪{1}∪Io 1:=by
   ext x; simp only [mo,Set.mem_union,Set.mem_Ioo,Set.mem_singleton_iff]
   constructor
   ·intro hx; rcases lt_trichotomy x 1 with h | rfl | h<;>tauto
   ·rintro ((⟨h,_⟩ | rfl) | h)<;>linarith
  have hint:In (fun x:ℝ=>(x:ℂ)^(s/2-1)*P.f_modif x) (Io 0):=by
   simpa only [MellinConvergent,sm] using hct
  have hoT:Disjoint (I2 (0:ℝ) 1) {1}:=by
   rw [Set.disjoint_singleton_right]; simp
  have hnY:Disjoint (I2 (0:ℝ) 1∪{1}) (Io 1):=by
   rw [Set.disjoint_union_left]
   exact ⟨Set.disjoint_left.mpr fun x hx1 hx2=>not_lt_of_ge hx1.2.le hx2,
    Set.disjoint_singleton_left.mpr (by simp)⟩
  have hbZ:I2 (0:ℝ) 1⊆Io 0:=fun x hx=>hx.1
  have hcC:({1}:Set ℝ)⊆Io 0:=Set.singleton_subset_iff.mpr (mo.mpr zero_lt_one)
  have hrz:Io (1:ℝ)⊆Io 0:=Ii zr
  rw [mellin]
  simp_rw [sm]
  rw [haG,setIntegral_union hnY me
   (hint.mono_set (Set.union_subset hbZ hcC)) (hint.mono_set hrz),
   setIntegral_union hoT (measurableSet_singleton 1)
    (hint.mono_set hbZ) (hint.mono_set hcC),
   setIntegral_measure_zero _ (measure_singleton (1:ℝ)),add_zero]
 have heB:∫ x in I2 (0:ℝ) 1,(x:ℂ)^(s/2-1)*P.f_modif x=
  ∫ y in Io (1:ℝ),(y:ℂ)^((1-s)/2-1)*P.f_modif y:=by
  have har:MeasurableSet (Io (1:ℝ)):=me
  have hQ:∀ y∈Io (1:ℝ),HasDerivWithinAt (fun y:ℝ=>y⁻¹) (-(y^2)⁻¹) (Io 1) y:=
   fun y hy=>(hasDerivAt_inv (by linarith [hy.out]:y≠0)).hasDerivWithinAt
  have hinj:Set.InjOn (fun y:ℝ=>y⁻¹) (Io (1:ℝ)):=fun x _ y _ h=>inv_injective h
  have htC:(fun y:ℝ=>y⁻¹) '' Io (1:ℝ)=I2 (0:ℝ) 1:=by
   ext x; simp only [Set.mem_image,mo,Set.mem_Ioo]
   constructor
   ·rintro ⟨y,hy,rfl⟩; exact ⟨inv_pos.mpr (by linarith),iv hy⟩
   ·rintro ⟨hx0,hx1⟩; exact ⟨x⁻¹,one_lt_inv₀ hx0 |>.mpr hx1,inv_inv x⟩
  rw [←htC,integral_image_eq_integral_abs_deriv_smul har hQ hinj]
  refine se me fun y hy=>?_
  have hy0:0<y:=by linarith [hy.out]
  have hnH:P.g_modif y=P.f_modif y:=by
   simp only [WeakFEPair.g_modif,WeakFEPair.f_modif,P,HurwitzZeta.hurwitzEvenFEPair,
    HurwitzZeta.evenKernel_eq_cosKernel_of_zero,inv_one,if_true]
  have hfe:P.f_modif (y⁻¹)=((y^(1/2:ℝ):ℝ):ℂ)*P.f_modif y:=by
   have h:=P.hf_modif_FE y hy0
   rw [oe,hnH] at h
   simpa [P,HurwitzZeta.hurwitzEvenFEPair] using h
  rw [hfe,abs_neg,ab (inv_pos.mpr (sq_pos_of_pos hy0)),Complex.real_smul]
  have hi4:((y:ℂ)⁻¹)^(s/2-1)=(y:ℂ)^(-(s/2-1)):=by
   have hyc:(y:ℂ)≠0:=oR.mpr hy0.ne'
   rw [c2 (inv_ne_zero hyc),c2 hyc]
   congr 1
   rw [←Complex.ofReal_inv,←oo (inv_pos.mpr hy0).le,
    ←oo hy0.le,Real.log_inv,og]
   ring
  have hpow:(((y^2)⁻¹:ℝ):ℂ)*((y⁻¹:ℝ):ℂ)^(s/2-1)*((y^(1/2:ℝ):ℝ):ℂ)=
   (y:ℂ)^((1-s)/2-1):=by
   rw [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_inv,
    oc hy0.le,
    show ((y:ℂ)^2)⁻¹=(y:ℂ)^(-2:ℂ) by
     rw [Complex.cpow_neg,Complex.cpow_two],
    hi4,
    ←Complex.cpow_add _ _ (oR.mpr hy0.ne'),
    ←Complex.cpow_add _ _ (oR.mpr hy0.ne')]
   congr 1
   push_cast
   ring
  calc (((y^2)⁻¹:ℝ):ℂ)*(((y⁻¹:ℝ):ℂ)^(s/2-1)*(((y^(1/2:ℝ):ℝ):ℂ)*P.f_modif y))=((((y^2)⁻¹:ℝ):ℂ)*((y⁻¹:ℝ):ℂ)^(s/2-1)*((y^(1/2:ℝ):ℝ):ℂ))*P.f_modif y:=by ring
   _=(y:ℂ)^((1-s)/2-1)*P.f_modif y:=by rw [hpow]
 have hdE:∀ w:ℂ,
  ‖∫ x in Io (1:ℝ),(x:ℂ)^(w-1)*P.f_modif x‖≤
   4*ep ((|w.re| +2)*lg (|w.re| +2)):=by
  intro w
  have hkP:∀ x∈Io (1:ℝ),
   ‖(x:ℂ)^(w-1)*P.f_modif x‖≤4*(ep (-x)*x^(w.re-1)):=by
   intro x hx
   have hx1:1<x:=hx.out
   have hx0:0<x:=by linarith
   have hf:P.f_modif x=((Hu 0 x-1:ℝ):ℂ):=by
    simp [WeakFEPair.f_modif,P,HurwitzZeta.hurwitzEvenFEPair,mo.mpr hx1,
     Set.notMem_Ioo_of_ge hx1.le]
   rw [hf,n0,nc hx0,na,
    nr,s4,o1]
   have hk:=QbA hx1.le
   rw [af hk.1]
   calc x^(w.re-1)*(Hu 0 x-1)≤x^(w.re-1)*(4*ep (-x)):=
         mf hk.2 (rp hx0.le _)
    _=4*(ep (-x)*x^(w.re-1)):=by ring
  have hdu:In (fun x:ℝ=>4*(ep (-x)*x^(w.re-1))) (Io 1):=by
   refine Integrable.const_mul ?_ 4
   by_cases hw:w.re≤1
   ·have hcu:In (fun x:ℝ=>ep (-x)) (Io 1):=by
     simpa using integrableOn_exp_mul_Ioi (a:=-1) (by norm_num) 1
    refine hcu.mono' ?_ ?_
    ·exact ((cx.comp continuous_neg).aestronglyMeasurable.mul
      ((c0.rpow_const (fun x hx=>Oi (by
       have h1x:(1:ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable
       me))
    ·filter_upwards [ar me] with x hx
     rw [nf (mg (eo _).le (rp (by linarith [hx.out]) _))]
     exact mul_le_of_le_one_right (eo _).le
      (r9 hx.out.le (by linarith))
   ·push Not at hw
    have hJ:0<w.re:=by linarith
    exact (Gm hJ).mono_set (Ii zr)
  calc ‖∫ x in Io (1:ℝ),(x:ℂ)^(w-1)*P.f_modif x‖≤∫ x in Io (1:ℝ),‖(x:ℂ)^(w-1)*P.f_modif x‖:=
        ni _
   _≤∫ x in Io (1:ℝ),4*(ep (-x)*x^(w.re-1)):=by
        refine sI ?_ hdu me hkP
        have hn3:MellinConvergent P.f_modif w:=
         (P.isStrongFEPair_toStrongFEPair.hasMellin w).1
        have hq1:In (fun x:ℝ=>(x:ℂ)^(w-1)*P.f_modif x) (Io 1):=
         (by simpa only [MellinConvergent,sm] using hn3:
          IntegrableOn (fun x:ℝ=>(x:ℂ)^(w-1)*P.f_modif x) (Io (0:ℝ))).mono_set
          (Ii zr)
        exact hq1.norm
   _=4*∫ x in Io (1:ℝ),ep (-x)*x^(w.re-1):=
        ig _ _
   _≤4*ep ((|w.re| +2)*lg (|w.re| +2)):=
        mf (QbI w.re) (by norm_num)
 have h1:=hdE (s/2)
 have h2:=hdE ((1-s)/2)
 have hef: |(s/2).re| +2≤‖s‖+3:=by
  have: |(s/2).re| ≤‖s/2‖:=a1 (s/2)
  rw [nm,Complex.norm_ofNat] at this
  linarith [nn s]
 have hha: |((1-s)/2).re| +2≤‖s‖+3:=by
  have: |((1-s)/2).re| ≤‖(1-s)/2‖:=a1 _
  rw [nm,Complex.norm_ofNat] at this
  have ha4:‖(1:ℂ)-s‖≤1+‖s‖:=by simpa using nb (1:ℂ) s
  linarith [nn s]
 have hve:ep ((|(s/2).re| +2)*lg (|(s/2).re| +2))≤
  ep ((‖s‖+3)*lg (‖s‖+3)):=by
  gcongr
  exact ln (by linarith [ao (s/2).re])
 have hvi:ep ((|((1-s)/2).re| +2)*lg (|((1-s)/2).re| +2))≤
  ep ((‖s‖+3)*lg (‖s‖+3)):=by
  gcongr
  exact ln (by linarith [ao ((1-s)/2).re])
 rw [had,heB]
 have ha4:=nd
  (∫ y in Io (1:ℝ),(y:ℂ)^((1-s)/2-1)*P.f_modif y)
  (∫ x in Io (1:ℝ),(x:ℂ)^(s/2-1)*P.f_modif x)
 linarith
private lemma Qc8 (s:ℂ):
 ‖xi s‖≤ep (3*(‖s‖+4)*lg (‖s‖+4)):=by
 have h1:‖xi s‖≤‖s‖*(‖s‖+1)*‖cm s‖+1:=by
  calc ‖xi s‖=‖s*(s-1)*cm s+1‖:=rfl
   _≤‖s*(s-1)*cm s‖+‖(1:ℂ)‖:=nd _ _
   _=‖s‖*‖s-1‖*‖cm s‖+1:=by simp
   _≤‖s‖*(‖s‖+1)*‖cm s‖+1:=by
        gcongr
        simpa using nb s (1:ℂ)
 have h2:=QbC s
 set u:=‖s‖+4
 have hu:4≤u:=by linarith [nn s]
 have hbL:1≤lg u:=by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have:=el; linarith
 have hda:4*(‖s‖*(‖s‖+1))+1≤u^2*4:=by
  have:0≤‖s‖:=nn s
  nlinarith
 have hwd:4*u^2≤ep (2*u*lg u):=by
  have h4:(4:ℝ)≤u:=hu
  have hrw:4*u^2≤u^3:=by nlinarith
  have hg1:u^3=ep (3*lg u):=by
   rw [←rt,Real.rpow_def_of_pos (by linarith)]; norm_cast; ring_nf
  refine hrw.trans ?_
  rw [hg1]
  gcongr
  nlinarith
 have hrO:(‖s‖+3)*lg (‖s‖+3)≤u*lg u:=by
  have:‖s‖+3≤u:=by linarith
  gcongr
  exact ln (by linarith [nn s])
 have hui:1≤ep (u*lg u):=by
  rw [Real.one_le_exp_iff]; exact mg (by linarith) (by linarith)
 calc ‖xi s‖≤‖s‖*(‖s‖+1)*(4*ep ((‖s‖+3)*lg (‖s‖+3)))+1:=by
       have hJ:0≤‖s‖*(‖s‖+1):=by positivity
       nlinarith [mf h2 hJ]
  _≤‖s‖*(‖s‖+1)*(4*ep (u*lg u))+ep (u*lg u):=by
       have hJ:0≤‖s‖*(‖s‖+1):=by positivity
       have hgh:ep ((‖s‖+3)*lg (‖s‖+3))≤ep (u*lg u):=
        Real.exp_le_exp.mpr hrO
       nlinarith
  _=(4*(‖s‖*(‖s‖+1))+1)*ep (u*lg u):=by ring
  _≤(4*u^2)*ep (u*lg u):=by
       gcongr; linarith
  _≤ep (2*u*lg u)*ep (u*lg u):=by gcongr
  _=ep (3*u*lg u):=by rw [←Real.exp_add]; ring_nf
private noncomputable def Qa (ρ:ℂ):ℕ:=
 (an xi ρ).toNat
private lemma Qag (z:ℂ):an xi z≠⊤:=by
 intro h
 have heq:Set.EqOn xi 0 Set.univ:=by
  refine (QaA Set.univ).eqOn_of_preconnected_of_eventuallyEq
   analyticOnNhd_const isPreconnected_univ (mv z) ?_
  exact analyticOrderAt_eq_top.mp h
 have h0:xi 0=0:=heq (mv 0)
 rw [QaN] at h0
 exact one_ne_zero h0
private lemma Qk (ρ:ℂ):0<Qa ρ↔xi ρ=0:=by
 have han:AnalyticAt ℂ xi ρ:=QaA Set.univ ρ (mv ρ)
 have hne:an xi ρ≠⊤:=Qag ρ
 constructor
 ·intro hJ
  by_contra hnz
  have h0:an xi ρ=0:=han.analyticOrderAt_eq_zero.mpr hnz
  rw [Qa,h0] at hJ
  simp at hJ
 ·intro hz
  by_contra h0
  have h0':(an xi ρ).toNat=0:=Nat.eq_zero_of_not_pos h0
  have hb7:an xi ρ=0:=by
   rw [←ENat.natCast_toNat hne,h0']; rfl
  exact (han.analyticOrderAt_eq_zero.mp hb7) hz
private lemma Qdj {ρ:ℂ} (hρ:xi ρ≠0):Qa ρ=0:=by
 by_contra h
 exact hρ ((Qk ρ).mp (po h))
private lemma Qbj (U:Set ℂ) {z:ℂ} (hz:z∈U):
 d4 xi U z=(Qa z:ℤ):=by
 rw [MeromorphicOn.divisor_apply (QaA U).meromorphicOn hz,
  (QaA U z hz).meromorphicOrderAt_eq]
 have hne:an xi z≠⊤:=Qag z
 rw [Qa,←ENat.natCast_toNat hne]
 rfl
private lemma Qc (c:ℂ) (R:ℝ):
 {ρ∈cd c R | 0<Qa ρ}.Finite:=by
 have hbM:=(d4 xi (cd c R)).finiteSupport (isCompact_closedBall c R)
 refine hbM.subset fun ρ hρ=>?_
 simp only [Function.mem_support,Qbj (cd c R) hρ.1,ne_eq,
  Nat.cast_eq_zero]
 exact hρ.2.ne'
private lemma QbD {R:ℝ} (hR:1≤R):
 ∑ ρ∈(Qc 0 R).toFinset,(Qa ρ:ℝ)≤
  (3/lg 2)*(2*R+4)*lg (2*R+4):=by
 set M:ℝ:=ep (3*(2*R+4)*lg (2*R+4))
 have hqZ:1≤M:=by
  rw [Real.one_le_exp_iff]
  exact mg (by positivity) (ln (by linarith))
 have hj:=(QaA (cd 0 |2*R|)).sum_divisor_le
  (c:=0) (r:=R) (R:=2*R) (M:=M)
  (by rw [ab (by linarith)]; linarith)
  (by rw [ab (by linarith),ab (by linarith)]; linarith)
  hqZ
  (by rw [QaN]; exact one_ne_zero)
  (fun z hz=>by
   have hzn:‖z‖=2*R:=by
    simpa [Metric.mem_sphere,ds,ab (by linarith : 0<2*R)] using hz
   exact (Qc8 z).trans (by rw [hzn]))
 have hm3:((∑ᶠ u,d4 xi (cd 0 |R|) u:ℤ):ℝ)=
  ∑ ρ∈(Qc 0 R).toFinset,(Qa ρ:ℝ):=by
  rw [ab (by linarith : 0<R)]
  have hhj:Function.support (d4 xi (cd 0 R))⊆
   (Qc 0 R).toFinset:=by
   intro u hu
   rw [m3,mF]
   have haf:u∈cd 0 R:=
    (d4 xi (cd 0 R)).supportWithinDomain hu
   refine ⟨haf,?_⟩
   simp only [Function.mem_support,Qbj _ haf,ne_eq,Nat.cast_eq_zero] at hu
   exact po hu
  rw [finsum_eq_sum_of_support_subset _ hhj,Int.cast_sum]
  refine su rfl fun ρ hρ=>?_
  rw [mF] at hρ
  rw [Qbj _ hρ.1,Int.cast_natCast]
 rw [hm3,QaN,norm_one,div_one,lx,
  show 2*R/R=2 by field_simp] at hj
 refine hj.trans (le_of_eq ?_)
 ring
private lemma Qy:
 Su (fun ρ:ℂ=>(Qa ρ:ℝ)/‖ρ‖^2):=by
 have hot:∀ k:ℕ,
  ∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
   (fun ρ=>(2:ℝ)^k<‖ρ‖),
   (Qa ρ:ℝ)/‖ρ‖^2≤
   (3/lg 2)*(2*(2:ℝ)^(k+1)+4)*lg (2*(2:ℝ)^(k+1)+4)/
    ((2:ℝ)^k)^2:=by
  intro k
  calc ∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
        (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/‖ρ‖^2
   ≤∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
        (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/((2:ℝ)^k)^2:=by
        refine ss fun ρ hρ=>?_
        have hgt:(2:ℝ)^k<‖ρ‖:=(mm.mp hρ).2
        exact d1 (ca _) (by positivity)
         (sq_le_sq' (by linarith [pow_pos (by norm_num : (0 : ℝ)<2) k]) hgt.le)
   _=(∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
        (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ))/((2:ℝ)^k)^2:=by
        rw [Finset.sum_div]
   _≤(∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset,
        (Qa ρ:ℝ))/((2:ℝ)^k)^2:=by
        refine dd ?_ (sq_nonneg _)
        exact sf
         (fi (fun ρ:ℂ=>(2:ℝ)^k<‖ρ‖) _)
         fun _ _ _=>ca (α:=ℝ) _
   _≤_:=by
        gcongr
        exact QbD (one_le_pow₀ (n:=k+1) (by norm_num : (1 : ℝ)≤2))
 have hf8:Su (fun k:ℕ=>
  (3/lg 2)*(2*(2:ℝ)^(k+1)+4)*lg (2*(2:ℝ)^(k+1)+4)/
   ((2:ℝ)^k)^2):=by
  have haY:Su (fun k:ℕ=>((3/lg 2)*32)*((3/4:ℝ)^k)):=
   (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun k=>by
   have:(1:ℝ)≤2*(2:ℝ)^(k+1)+4:=by
    have:=one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n:=k+1); linarith
   have hag:0≤lg (2*(2:ℝ)^(k+1)+4):=ln this
   have haA:0<lg 2:=l0 (by norm_num)
   positivity) (fun k=>?_) haY
  have h2k:(1:ℝ)≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
  have haI:2*(2:ℝ)^(k+1)+4≤8*(2:ℝ)^k:=by
   rw [pow_succ]; linarith
  have hav:lg (2*(2:ℝ)^(k+1)+4)≤4*((3/2:ℝ)^k):=by
   have h1:lg (2*(2:ℝ)^(k+1)+4)≤lg (8*(2:ℝ)^k):=
    ll (by positivity) haI
   have h2:lg (8*(2:ℝ)^k)=(k+3:ℝ)*lg 2:=by
    rw [l5 (by norm_num) (by positivity),l4,
     show (8:ℝ)=(2:ℝ)^(3:ℕ) by norm_num,l4]
    push_cast; ring
   have htz:lg 2≤1:=by
    rw [l8 (by norm_num)]
    have:=en; linarith
   have heY:∀ m:ℕ,(m+3:ℝ)≤4*(3/2:ℝ)^m:=by
    intro m
    induction m with
    | zero=>norm_num
    | succ m ih=>
     rw [pow_succ]
     push_cast
     have hpow:(1:ℝ)≤(3/2:ℝ)^m:=one_le_pow₀ (by norm_num)
     nlinarith
   calc lg (2*(2:ℝ)^(k+1)+4)≤(k+3:ℝ)*lg 2:=h2▸h1
    _≤(k+3:ℝ)*1:=by gcongr
    _=(k+3:ℝ):=m0 _
    _≤4*(3/2:ℝ)^k:=heY k
  have haA:0<lg 2:=l0 (by norm_num)
  have hcg:0≤lg (2*(2:ℝ)^(k+1)+4):=
   ln (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n:=k+1)])
  calc (3/lg 2)*(2*(2:ℝ)^(k+1)+4)*lg (2*(2:ℝ)^(k+1)+4)/
        ((2:ℝ)^k)^2
   ≤(3/lg 2)*(8*(2:ℝ)^k)*(4*(3/2:ℝ)^k)/((2:ℝ)^k)^2:=by
        gcongr
   _=((3/lg 2)*32)*((3/4:ℝ)^k):=by
        have hdiv:((3/2:ℝ)^k)/((2:ℝ)^k)=(3/4:ℝ)^k:=by
         rw [←div_pow]; norm_num
        have hrZ:(2:ℝ)^k≠0:=by positivity
        rw [←hdiv]
        field_simp [hrZ]
        ring
 refine summable_of_sum_le (fun ρ=>dn (ca _) (sq_nonneg _)) (c:=
  (∑ ρ∈(Qc 0 1).toFinset,(Qa ρ:ℝ)/‖ρ‖^2)+
  ∑' k:ℕ,(3/lg 2)*(2*(2:ℝ)^(k+1)+4)*
   lg (2*(2:ℝ)^(k+1)+4)/((2:ℝ)^k)^2) fun F=>?_
 let F0:=F.filter (fun ρ=>‖ρ‖≤1)
 let F1:=F.filter (fun ρ=>1<‖ρ‖)
 have hjy:∑ ρ∈F,(Qa ρ:ℝ)/‖ρ‖^2=
  (∑ ρ∈F0,(Qa ρ:ℝ)/‖ρ‖^2)+∑ ρ∈F1,(Qa ρ:ℝ)/‖ρ‖^2:=by
  rw [←sg F (fun ρ=>‖ρ‖≤1)]
  congr 2; ext ρ; simp [F1]
 rw [hjy]
 refine add_le_add ?_ ?_
 ·calc ∑ ρ∈F0,(Qa ρ:ℝ)/‖ρ‖^2=∑ ρ∈F0.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)/‖ρ‖^2:=by
        symm
        refine s5 (fi _ _) fun ρ _ hnot=>?_
        have hm:Qa ρ=0:=by
         by_contra h; exact hnot (mm.mpr ⟨‹_›,po h⟩)
        simp [hm]
   _≤∑ ρ∈(Qc 0 1).toFinset,(Qa ρ:ℝ)/‖ρ‖^2:=by
        refine sf (fun ρ hρ=>?_)
         (fun _ _ _=>dn (ca _) (sq_nonneg _))
        rw [mF]
        rcases mm.mp hρ with ⟨hF0,hJ⟩
        have haf:=(mm.mp hF0).2
        exact ⟨by simpa [md,ds] using haf,hJ⟩
 ·obtain ⟨N,hN⟩:∃ N:ℕ,∀ ρ∈F1,‖ρ‖≤(2:ℝ)^N:=by
   by_cases hne:F1.Nonempty
   ·let M:=F1.sup' hne (fun ρ=>‖ρ‖)
    obtain ⟨N,hNM⟩:=exists_nat_gt M
    refine ⟨N,fun ρ hρ=>(Finset.le_sup' (f:=fun ρ=>‖ρ‖) hρ).trans ?_⟩
    exact hNM.le.trans (by
     have:=Nat.lt_two_pow_self (n:=N)
     exact_mod_cast this.le)
   ·rw [np] at hne
    exact ⟨0,by simp [hne]⟩
  have hga:∀ (s:Finset ℕ) (t:ℕ→Finset ℂ) (f:ℂ→ℝ),
   (∀ x,0≤f x)→∑ x∈s.biUnion t,f x≤∑ k∈s,∑ x∈t k,f x:=by
   intro s t f hf
   classical
   induction s using Finset.induction_on with
   | empty=>simp
   | insert a s ha ih=>
    rw [Finset.biUnion_insert,s7 ha]
    have haG:∑ x∈t a∪s.biUnion t,f x≤(∑ x∈t a,f x)+∑ x∈s.biUnion t,f x:=by
     rw [←Finset.sum_union_inter]
     linarith [Finset.sum_nonneg (s:=t a∩s.biUnion t) fun x _=>hf x]
    exact haG.trans (add_le_add_right ih _)
  have hfW:∀ (M:ℕ) (r:ℝ),1<r→ r≤(2:ℝ)^M→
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
  have hql:∑ ρ∈F1,(Qa ρ:ℝ)/‖ρ‖^2≤
   ∑ k∈ra N,
    ∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
     (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/‖ρ‖^2:=by
   calc ∑ ρ∈F1,(Qa ρ:ℝ)/‖ρ‖^2=∑ ρ∈F1.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)/‖ρ‖^2:=by
         symm
         refine s5 (fi _ _) fun ρ _ hnot=>?_
         have:Qa ρ=0:=by
          by_contra h; exact hnot (mm.mpr ⟨‹_›,po h⟩)
         simp [this]
    _≤∑ ρ∈(ra N).biUnion (fun k=>
         (Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
          (fun ρ=>(2:ℝ)^k<‖ρ‖)),(Qa ρ:ℝ)/‖ρ‖^2:=by
         refine sf (fun ρ hρ=>?_)
          fun _ _ _=>dn (ca _) (sq_nonneg _)
         rcases mm.mp hρ with ⟨hF1ρ,hJ⟩
         have hsv:1<‖ρ‖:=(mm.mp hF1ρ).2
         have hsZ:‖ρ‖≤(2:ℝ)^N:=hN ρ hF1ρ
         obtain ⟨k,hkN,hk1,hk2⟩:=hfW N ‖ρ‖ hsv hsZ
         rw [Finset.mem_biUnion]
         refine ⟨k,mr.mpr hkN,mm.mpr ⟨?_,hk1⟩⟩
         rw [mF]
         exact ⟨by simpa [md,ds] using hk2,hJ⟩
    _≤∑ k∈ra N,
         ∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
          (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/‖ρ‖^2:=
         hga _ _ _ fun _=>dn (ca _) (sq_nonneg _)
  refine hql.trans ((ss fun k _=>hot k).trans ?_)
  exact hf8.sum_le_tsum (ra N) fun k _=>by
   have:(1:ℝ)≤2*(2:ℝ)^(k+1)+4:=by
    have:=one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n:=k+1); linarith
   have hag:0≤lg (2*(2:ℝ)^(k+1)+4):=ln this
   have haA:0<lg 2:=l0 (by norm_num)
   positivity
private noncomputable def QaB (k:ℕ) (z:ℂ):ℂ:=
 ∫ x:ℝ in (k:ℝ)..((k:ℝ)+1),((x-k:ℝ):ℂ)/(x:ℂ)^(z+1)
private lemma Qc1 {k:ℕ} (hk:1≤k) {z:ℂ} (hz0:z≠0) (hz1:z≠1):
 QaB k z=
  (((k:ℂ)+1)^(1-z)-(k:ℂ)^(1-z))/(1-z)-
  (k:ℂ)*((((k:ℂ)+1)^(-z)-(k:ℂ)^(-z))/(-z)):=by
 have hc4:(0:ℝ)<(k:ℝ):=cp.mpr hk
 have hv:∀ x∈uc (k:ℝ) ((k:ℝ)+1),0<x:=by
  intro x hx
  rw [uI (by linarith : (k : ℝ)≤k+1)] at hx
  exact hc4.trans_le hx.1
 have heZ:(0:ℝ)∉uc (k:ℝ) ((k:ℝ)+1):=fun h=>(hv 0 h).ne rfl
 have hak:QaB k z=
  ∫ x:ℝ in (k:ℝ)..((k:ℝ)+1),
   ((x:ℂ)^(-z)-(k:ℂ)*(x:ℂ)^(-(z+1))):=by
  refine i0 fun x hx=>?_
  have hx0:0<x:=hv x hx
  have hxc:(x:ℂ)≠0:=oR.mpr hx0.ne'
  have hl3:(x:ℂ)^(z+1)=(x:ℂ)^z*(x:ℂ):=by
   rw [Complex.cpow_add _ _ hxc,Complex.cpow_one]
  rw [os,ot,sub_div,hl3,Complex.cpow_neg,
   Complex.cpow_neg,hl3]
  field_simp [hxc,cw.mpr (Oi hxc)]
 rw [hak,i6,i1]
 ·have h1:=integral_cpow (a:=(k:ℝ)) (b:=(k:ℝ)+1) (r:=-z)
   (Or.inr ⟨by intro h; apply hz1; linear_combination -h,heZ⟩)
  have h2:=integral_cpow (a:=(k:ℝ)) (b:=(k:ℝ)+1) (r:=-(z+1))
   (Or.inr ⟨by intro h; apply hz0; linear_combination -h,heZ⟩)
  rw [h1,h2]
  push_cast
  have he1:-z+1=1-z:=by ring
  have he2:-(z+1)+1=-z:=by ring
  rw [he1,he2]
 ·exact intervalIntegral.intervalIntegrable_cpow (Or.inr heZ)
 ·exact (intervalIntegral.intervalIntegrable_cpow (Or.inr heZ)).const_mul _
private lemma Qba {k:ℕ} (hk:1≤k) {z:ℂ} (hz:0<z.re):
 ‖QaB k z‖≤((k:ℝ))^(-(z.re+1)):=by
 have hc4:(0:ℝ)<(k:ℝ):=cp.mpr hk
 rw [QaB]
 have hle:∀ x∈ic (k:ℝ) ((k:ℝ)+1),
  ‖((x-k:ℝ):ℂ)/(x:ℂ)^(z+1)‖≤((k:ℝ))^(-(z.re+1)):=by
  intro x hx
  have hgT:0<x:=hc4.trans hx.1
  rw [nm,na,nr,af (sub_nonneg.mpr hx.1.le),
   nc hgT,Complex.add_re,o1,
   rn hc4.le,←oe]
  calc (x-k)/x^(z.re+1)≤1/x^(z.re+1):=by
        gcongr; linarith [hx.2]
   _≤1/(k:ℝ)^(z.re+1):=by
        exact od (rf hc4 _)
         (rr hc4.le hx.1.le (by linarith))
 calc ‖∫ x:ℝ in (k:ℝ)..((k:ℝ)+1),((x-k:ℝ):ℂ)/(x:ℂ)^(z+1)‖≤((k:ℝ))^(-(z.re+1))* |((k:ℝ)+1)-(k:ℝ)| :=
       n5 fun x hx=>by
        rw [uo (by linarith : (k : ℝ)≤k+1)] at hx
        exact hle x hx
  _=((k:ℝ))^(-(z.re+1)):=by
       rw [show ((k:ℝ)+1)-(k:ℝ)=1 by ring,abs_one,m0]
private lemma QbE {z:ℂ} (hbD:1/5<z.re) (hz1:z≠1):
 ri z=1/(z-1)+1-z*∑' n:ℕ,QaB (n+1) z:=by
 let U:Set ℂ:={w:ℂ | 1/5<w.re} \ {1}
 have hgg:IsOpen U:=
  (iO ct cr).sdiff isClosed_singleton
 have hoF:IsPreconnected U:=by
  have hqQ:IsPathConnected U:=by
   refine ⟨2,⟨by norm_num,by norm_num⟩,fun w hw=>?_⟩
   by_cases him:w.im=0
   ·have h1:JoinedIn U 2 (2+I0):=by
     refine JoinedIn.ofLine (f:=fun t:ℝ=>(2:ℂ)+(t:ℂ)*I0)
      (by fun_prop) (by simp) (by simp) ?_
     rintro _ ⟨t,_,rfl⟩
     refine ⟨by simp; norm_num,?_⟩
     intro heq
     have hre:=cn r7 heq
     simp at hre
    have h2:JoinedIn U (2+I0) w:=by
     refine JoinedIn.ofLine
      (f:=fun t:ℝ=>((1-t:ℝ):ℂ)*(2+I0)+(t:ℂ)*w)
      (by fun_prop) (by simp) (by simp) ?_
     rintro _ ⟨t,ht,rfl⟩
     have hre:(((1-t:ℝ):ℂ)*(2+I0)+(t:ℂ)*w).re=
      (1-t)*2+t*w.re:=by simp
     have hjH:(((1-t:ℝ):ℂ)*(2+I0)+(t:ℂ)*w).im=1-t:=by
      simp [him]
     have hhL:1/5<w.re:=hw.1
     have ht0:0≤t:=ht.1
     have ht1:t≤1:=ht.2
     have hhV:0≤t*(w.re-1/5):=mg ht0 (by linarith)
     have hr9:0≤(1-t)*(9/5):=mg (by linarith) (by norm_num)
     have haL:(1-t)*2+t*w.re-1/5=(1-t)*(9/5)+t*(w.re-1/5):=by ring
     have hmZ:0<(1-t)*(9/5)+t*(w.re-1/5):=by
      rcases eq_or_lt_of_le ht0 with rfl | htp
      ·norm_num
      ·linarith [mul_pos htp (by linarith : 0<w.re-1/5)]
     refine ⟨by change 1/5<(((1-t : ℝ) : ℂ)*(2+I0)+(t:ℂ)*w).re; rw [hre]; linarith,fun heq=>?_⟩
     have hi:=cn Complex.im heq
     rw [hjH,Complex.one_im] at hi
     have hsH:t=1:=by linarith
     subst hsH
     simp at heq
     exact hw.2 heq
    exact h1.trans h2
   ·refine JoinedIn.ofLine
     (f:=fun t:ℝ=>((1-t:ℝ):ℂ)*2+(t:ℂ)*w)
     (by fun_prop) (by simp) (by simp) ?_
    rintro _ ⟨t,ht,rfl⟩
    have hre:(((1-t:ℝ):ℂ)*2+(t:ℂ)*w).re=(1-t)*2+t*w.re:=by simp
    have hjH:(((1-t:ℝ):ℂ)*2+(t:ℂ)*w).im=t*w.im:=by simp
    have hhL:1/5<w.re:=hw.1
    have ht0:0≤t:=ht.1
    have ht1:t≤1:=ht.2
    have hhV:0≤t*(w.re-1/5):=mg ht0 (by linarith)
    have hr9:0≤(1-t)*(9/5):=mg (by linarith) (by norm_num)
    have haL:(1-t)*2+t*w.re-1/5=(1-t)*(9/5)+t*(w.re-1/5):=by ring
    have hmZ:0<(1-t)*(9/5)+t*(w.re-1/5):=by
     rcases eq_or_lt_of_le ht0 with rfl | htp
     ·norm_num
     ·linarith [mul_pos htp (by linarith : 0<w.re-1/5)]
    refine ⟨by change 1/5<(((1-t : ℝ) : ℂ)*2+(t:ℂ)*w).re; rw [hre]; linarith,fun heq=>?_⟩
    have hi:=cn Complex.im heq
    rw [hjH,Complex.one_im] at hi
    have ht0:t=0:=by
     rcases mul_eq_zero.mp hi with h | h
     ·exact h
     ·exact absurd h him
    subst ht0
    simp at heq
  exact hqQ.isConnected.isPreconnected
 have hiF:Di ℂ (fun w:ℂ=>∑' n:ℕ,QaB (n+1) w) U:=by
  refine Complex.differentiableOn_tsum_of_summable_norm
   (u:=fun n:ℕ=>((n+1:ℝ))^(-(6/5:ℝ))) ?_ ?_ hgg ?_
  ·have:=sv.mpr (by norm_num : (1 : ℝ)<6/5)
   rw [←si 1] at this
   refine this.congr fun n=>?_
   rw [rn (by positivity),Nat.cast_add_one]
  ·intro n w hw
   have hw0:w≠0:=by intro h; have:=hw.1; rw [h] at this; norm_num at this
   have hw1:w≠1:=hw.2
   have hev:(fun u:ℂ=>QaB (n+1) u)=ᶠ[𝓝 w]
    (fun u:ℂ=>
     ((((n+1:ℕ):ℂ)+1)^(1-u)-((n+1:ℕ):ℂ)^(1-u))/(1-u)-
     ((n+1:ℕ):ℂ)*
      (((((n+1:ℕ):ℂ)+1)^(-u)-((n+1:ℕ):ℂ)^(-u))/(-u))):=by
    filter_upwards [(isOpen_ne.inter ip).mem_nhds ⟨hw0,hw1⟩] with u hu
    exact Qc1 (by omega) hu.1 hu.2
   refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
   have hbC:0<(((n+1:ℕ):ℂ)).re:=by simp; positivity
   have hfg:0<(((n+1:ℕ):ℂ)+1).re:=by simp; positivity
   have h1w:(1:ℂ)-w≠0:=sb.mpr hw1.symm
   have hnw:-w≠0:=neg_ne_zero.mpr hw0
   refine DifferentiableAt.sub
    (DifferentiableAt.div
     (DifferentiableAt.sub
      ((dr _).cpow ((dr _).sub di) (Oi hfg))
      ((dr _).cpow ((dr _).sub di) (Oi hbC)))
     ((dr _).sub di) h1w)
    ((dr _).mul
     (DifferentiableAt.div
      (DifferentiableAt.sub
       ((dr _).cpow di.neg (Oi hfg))
       ((dr _).cpow di.neg (Oi hbC)))
      di.neg hnw))
  ·intro n w hw
   have hhL:1/5<w.re:=hw.1
   have hle:=Qba (k:=n+1) (z:=w) (by omega) (by linarith)
   refine hle.trans ?_
   have h1:(1:ℝ)≤(n:ℝ)+1:=by linarith [ca (α:=ℝ) n]
   push_cast
   exact rl h1 (by linarith)
 let g:ℂ→ℂ:=fun w=>1/(w-1)+1-w*∑' n:ℕ,QaB (n+1) w
 have hdc:An ℂ g U:=by
  refine (DifferentiableOn.analyticOnNhd ?_ hgg)
  refine (((differentiableOn_const 1).div (dO.sub_const 1)
   fun w hw=>sb.mpr hw.2).add_const 1).sub
   (dO.mul hiF)
 have hg2:An ℂ ri U:=
  ay.mono fun w hw=>hw.2
 have hjC:∀ s:ℝ,1<s→ ri (s:ℂ)=g (s:ℂ):=by
  intro s hs
  have haR:∀ n:ℕ,QaB (n+1) (s:ℂ)=(Ze (n+1) s:ℂ):=by
   intro n
   rw [QaB,Ze,←intervalIntegral.integral_ofReal]
   refine i0 fun x hx=>?_
   rw [uI (by linarith : ((n+1 : ℕ) : ℝ)≤(n+1:ℕ)+1)] at hx
   have hx0:0<x:=lf (by positivity) hx.1
   push_cast
   rw [oc hx0.le]
   push_cast
   rfl
  have hsu:=ZetaAsymptotics.zeta_limit_aux1 hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  simp only [g,haR,←Complex.ofReal_tsum]
  have haW:(∑' n:ℕ,(1:ℂ)/((n:ℂ)+1)^(s:ℂ))=
   ((∑' n:ℕ,(1:ℝ)/((n:ℝ)+1)^s:ℝ):ℂ):=by
   rw [Complex.ofReal_tsum]
   congr 1 with n
   rw [Complex.ofReal_div,Complex.ofReal_one,oc (by positivity)]
   push_cast; rfl
  rw [haW]
  have hlN:((∑' n:ℕ,(1:ℝ)/((n:ℝ)+1)^s:ℝ):ℂ)-1/((s:ℂ)-1)=
   1-(s:ℂ)*((ZetaAsymptotics.termTSum s:ℝ):ℂ):=by
   exact_mod_cast hsu
  unfold ZetaAsymptotics.termTSum at hlN
  linear_combination hlN
 have hcw:∃ᶠ w in 𝓝[≠] (2:ℂ),ri w=g w:=by
  rw [Filter.frequently_iff]
  intro S hS
  rw [mem_nhdsWithin] at hS
  obtain ⟨V,hbg,h2V,hVS⟩:=hS
  obtain ⟨ε,hε,hhn⟩:=Metric.isOpen_iff.mp hbg 2 h2V
  refine ⟨((2+ε/2:ℝ):ℂ),hVS ⟨hhn ?_,?_⟩,hjC (2+ε/2) (by linarith)⟩
  ·rw [m6,d3,show ((2+ε/2:ℝ):ℂ)-2=((ε/2:ℝ):ℂ) by
    push_cast; ring,na,nr,ab (by linarith)]
   linarith
  ·intro h
   have hre:=cn r7 h
   simp at hre
   linarith
 exact hg2.eqOn_of_preconnected_of_frequently_eq hdc hoF ⟨by norm_num,by norm_num⟩ hcw
  ⟨hbD,hz1⟩
private lemma QbN {z:ℂ} (hbD:3/10≤z.re) (hz1:1≤‖z-1‖):
 ‖ri z‖≤2+5*‖z‖:=by
 have hlA:z≠1:=by
  intro h; rw [h,sub_self,norm_zero] at hz1; norm_num at hz1
 rw [QbE (by linarith) hlA]
 have hqB:‖∑' n:ℕ,QaB (n+1) z‖≤5:=by
  have haM:Su (fun n:ℕ=>((n+1:ℝ))^(-(13/10:ℝ))):=by
   have:=sv.mpr (by norm_num : (1 : ℝ)<13/10)
   rw [←si 1] at this
   refine this.congr fun n=>?_
   rw [rn (by positivity),Nat.cast_add_one]
  have hcH:‖∑' n:ℕ,QaB (n+1) z‖≤∑' n:ℕ,((n+1:ℝ))^(-(13/10:ℝ)):=by
   refine (nt ?_).trans (ts (fun n=>?_) ?_ haM)
   ·exact haM.of_nonneg_of_le (fun _=>nn _) fun n=>
     (Qba (by omega) (by linarith)).trans (by
      push_cast
      exact rl (by linarith [ca (α:=ℝ) n])
       (by linarith))
   ·exact (Qba (by omega) (by linarith)).trans (by
     push_cast
     exact rl (by linarith [ca (α:=ℝ) n])
      (by linarith))
   ·exact haM.of_nonneg_of_le (fun _=>nn _) fun n=>
     (Qba (by omega) (by linarith)).trans (by
      push_cast
      exact rl (by linarith [ca (α:=ℝ) n])
       (by linarith))
  refine hcH.trans ?_
  have had:∑' n:ℕ,((n+1:ℝ))^(-(13/10:ℝ))=
   1+∑' n:ℕ,((n+2:ℝ))^(-(13/10:ℝ)):=by
   rw [haM.tsum_eq_zero_add]
   simp only [cz,ze,Real.one_rpow]
   congr 1; apply tsum_congr; intro n; push_cast; ring_nf
  rw [had]
  have hcA:∑' n:ℕ,((n+2:ℝ))^(-(13/10:ℝ))≤10/3:=by
   have haB:∀ n:ℕ,((n+2:ℝ))^(-(13/10:ℝ))≤
    ∫ x in ((n:ℝ)+1)..((n:ℝ)+2),x^(-(13/10:ℝ)):=by
    intro n
    rw [i2 (by linarith : (n : ℝ)+1≤(n:ℝ)+2)]
    have hc:((n+2:ℝ))^(-(13/10:ℝ))=
     ∫ _ in ic ((n:ℝ)+1) ((n:ℝ)+2),((n+2:ℝ))^(-(13/10:ℝ)):=by
     rw [setIntegral_const,sm,Real.volume_real_Ioc_of_le (by linarith)]
     ring
    rw [hc]
    refine sI (integrableOn_const (by simp)) ?_ ma fun x hx=>?_
    ·exact (intervalIntegral.intervalIntegrable_rpow
      (Or.inr (Set.notMem_uIcc_of_lt (by positivity) (by positivity)))).1
    ·exact rd (by linarith [hx.1]) hx.2 (by norm_num)
   have hjg:∀ n:ℕ,
    ∫ x in ((n:ℝ)+1)..((n:ℝ)+2),x^(-(13/10:ℝ))=
     (10/3:ℝ)*(((n:ℝ)+1)^(-(3/10:ℝ))-((n:ℝ)+2)^(-(3/10:ℝ))):=by
    intro n
    rw [integral_rpow (Or.inr ⟨by norm_num,
     Set.notMem_uIcc_of_lt (by positivity) (by positivity)⟩)]
    ring
   have hau:HasSum (fun n:ℕ=>
    (10/3:ℝ)*(((n:ℝ)+1)^(-(3/10:ℝ))-((n:ℝ)+2)^(-(3/10:ℝ))))
    (10/3):=by
    rw [aq]
    ·have haV:∀ N:ℕ,
      ∑ n∈ra N,
       (10/3:ℝ)*(((n:ℝ)+1)^(-(3/10:ℝ))-((n:ℝ)+2)^(-(3/10:ℝ)))=
       (10/3:ℝ)*(1-((N:ℝ)+1)^(-(3/10:ℝ))):=by
      intro N
      induction N with
      | zero=>simp
      | succ N ih=>
       rw [sn,ih]
       push_cast; ring
     simp_rw [haV]
     have hay:Te (fun N:ℕ=>((N:ℝ)+1)^(-(3/10:ℝ))) aT (𝓝 0):=
      (tp (by norm_num : (0 : ℝ)<3/10)).comp
       (tn.atTop_add te)
     have hq4:Te (fun N:ℕ=>(10/3:ℝ)*(1-((N:ℝ)+1)^(-(3/10:ℝ))))
      aT (𝓝 ((10/3:ℝ)*(1-0))):=
      te.mul (te.sub hay)
     simpa using hq4
    ·intro n
     refine mg (by norm_num) (sub_nonneg.mpr ?_)
     exact rd (by positivity) (by linarith) (by norm_num)
   rw [←hau.tsum_eq]
   refine ts (fun n=>(haB n).trans (le_of_eq (hjg n))) ?_
    hau.summable
   have:=(si 1).mpr haM
   refine this.congr fun n=>?_
   push_cast; ring_nf
  linarith
 have hinv:‖(1:ℂ)/(z-1)‖≤1:=by
  rw [nm,norm_one]
  exact div_le_one_of_le₀ hz1 (nn _)
 calc ‖1/(z-1)+1-z*∑' n:ℕ,QaB (n+1) z‖≤‖1/(z-1)+1‖+‖z*∑' n:ℕ,QaB (n+1) z‖:=nb _ _
  _≤(‖(1:ℂ)/(z-1)‖+‖(1:ℂ)‖)+‖z‖*‖∑' n:ℕ,QaB (n+1) z‖:=by
       rw [n0]; gcongr; exact nd _ _
  _≤(1+1)+‖z‖*5:=by rw [norm_one]; gcongr
  _=2+5*‖z‖:=by ring
private lemma Qbx (t:ℝ):
 (1/4:ℝ)≤‖ri (2+(t:ℂ)*I0)‖:=by
 have hre:1<(2+(t:ℂ)*I0).re:=by simp
 rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
 have hsum:Su (fun n:ℕ=>(1:ℂ)/((n:ℂ)+1)^(2+(t:ℂ)*I0)):=by
  have:=Complex.summable_one_div_nat_cpow.mpr hre
  rw [←si 1] at this
  simpa [Nat.cast_add_one] using this
 rw [hsum.tsum_eq_zero_add]
 simp only [cz,ze,Complex.one_cpow,div_one]
 have hku:‖∑' n:ℕ,(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*I0)‖≤3/4:=by
  have haM:Su (fun n:ℕ=>(1:ℝ)/(((n:ℝ)+2)^2)):=by
   have:=Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)
   rw [←si 2] at this
   simpa [Nat.cast_add] using this
  have hcH:‖∑' n:ℕ,(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*I0)‖≤
   ∑' n:ℕ,(1:ℝ)/((n:ℝ)+2)^2:=by
   have haB:∀ n:ℕ,
    ‖(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*I0)‖=
     (1:ℝ)/((n:ℝ)+2)^2:=by
    intro n
    have hJ:(0:ℝ)<(n:ℝ)+2:=by positivity
    rw [nm,norm_one,show (((n+1:ℕ):ℂ)+1)=(((n:ℝ)+2:ℝ):ℂ) by
     push_cast; ring,nc hJ]
    simp
   refine (nt (haM.congr fun n=>(haB n).symm)).trans (le_of_eq ?_)
   congr 1 with n; exact haB n
  refine hcH.trans ?_
  rw [haM.tsum_eq_zero_add]
  simp only [cz,ze]
  have hau:HasSum (fun n:ℕ=>(1:ℝ)/((n:ℝ)+2)-1/((n:ℝ)+3)) (1/2):=by
   rw [aq]
   ·have haV:∀ N:ℕ,
     ∑ n∈ra N,((1:ℝ)/((n:ℝ)+2)-1/((n:ℝ)+3))=
      1/2-1/((N:ℝ)+2):=by
     intro N
     induction N with
     | zero=>norm_num
     | succ N ih=>rw [sn,ih]; push_cast; ring
    simp_rw [haV]
    have hay:Te (fun N:ℕ=>(1:ℝ)/((N:ℝ)+2)) aT (𝓝 (0:ℝ)):=
     te.div_atTop
      (tn.atTop_add te)
    simpa using te.sub hay
   ·intro n
    exact sub_nonneg.mpr (od (by positivity) (by linarith))
  have hof:∑' n:ℕ,(1:ℝ)/(((n+1:ℕ):ℝ)+2)^2≤1/2:=by
   rw [←hau.tsum_eq]
   refine ts (fun n=>?_) ((si 1).mpr haM)
    hau.summable
   push_cast
   have h1:(0:ℝ)<(n:ℝ)+2:=by positivity
   have h2:(0:ℝ)<(n:ℝ)+3:=by positivity
   have haj:(1:ℝ)/((n:ℝ)+2)-1/((n:ℝ)+3)=
    1/(((n:ℝ)+2)*((n:ℝ)+3)):=by field_simp; ring
   rw [haj,one_div_le_one_div (by positivity) (by positivity)]
   nlinarith
  linarith
 have hka:=norm_sub_norm_le (1:ℂ)
  (-∑' n:ℕ,(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*I0))
 simp only [sub_neg_eq_add,norm_one,norm_neg] at hka
 linarith
private lemma Qak {ρ:ℂ} (h0:0<ρ.re) (h1:ρ.re<1):
 Qa ρ=(an ri ρ).toNat:=by
 have hU:{s:ℂ | 0<s.re∧s.re<1}∈𝓝 ρ:=
  ((iO ct cr).inter
   (iO cr ct)).mem_nhds ⟨h0,h1⟩
 have hev:xi=ᶠ[𝓝 ρ] (fun s=>(s*(s-1)*Ga s)*ri s):=by
  filter_upwards [hU] with s hs
  have hs0:s≠0:=by intro h; rw [h] at hs; norm_num at hs
  have hs1:s≠1:=by intro h; rw [h] at hs; norm_num at hs
  exact Qu hs0 hs1 (Gn hs.1)
 have hfv:AnalyticAt ℂ (fun s=>s*(s-1)*Ga s) ρ:=by
  refine ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul ?_)
  have haj:Di ℂ Ga {s:ℂ | 0<s.re}:=by
   intro s hs
   have hG:=Complex.differentiableAt_Gamma (s/2) fun m=>by
    intro h; have hre:=cn r7 h
    simp only [Complex.div_ofNat_re,n1,n3] at hre
    have hhB:0<s.re:=hs
    linarith [ca (α:=ℝ) m]
   have hpi:Df ℂ (fun z:ℂ=>(p0:ℂ)^(-z/2)) s:=
    (dr _).cpow (di.neg.div_const 2)
     (Oi (by simp [ps]))
   exact (hpi.mul (hG.comp s (di.div_const 2))).differentiableWithinAt
  exact (haj.analyticOnNhd (iO ct cr)) ρ h0
 have hlv:ρ*(ρ-1)*Ga ρ≠0:=by
  have hρ0:ρ≠0:=by intro h; rw [h] at h0; norm_num at h0
  have hρ1:ρ≠1:=by intro h; rw [h] at h1; norm_num at h1
  exact mn (mn hρ0 (sb.mpr hρ1))
   (Gn h0)
 have hg2:AnalyticAt ℂ ri ρ:=
  ay ρ (by intro h; rw [h] at h1; norm_num at h1)
 have hmul:an (fun s=>(s*(s-1)*Ga s)*ri s) ρ=
  an (fun s=>s*(s-1)*Ga s) ρ+an ri ρ:=
  analyticOrderAt_mul hfv hg2
 rw [Qa,analyticOrderAt_congr hev,hmul,
  hfv.analyticOrderAt_eq_zero.mpr hlv,ze]
private lemma Qcx (hRH:Ri) {T:ℝ} (hT:5≤ |T|):
 ∑ ρ∈(Qc (2+(T:ℂ)*I0) (8/5)).toFinset,
  (Qa ρ:ℝ)≤20*lg (20*(|T| +5)):=by
 let c:ℂ:=2+(T:ℂ)*I0
 set M:ℝ:=2+5*(|T| +4)
 have hM:1≤M:=by linarith [ao T]
 have hi9:cd c |(17/10:ℝ)| ⊆({1}ᶜ:Set ℂ):=by
  intro z hz
  rw [ab (by norm_num : (0 : ℝ)<17/10),md,d3] at hz
  intro h1
  rw [Set.mem_singleton_iff] at h1
  subst h1
  have him: |(1-c).im| ≤‖1-c‖:=ai _
  have htJ:(1-c).im=-T:=by simp [c]
  rw [htJ,abs_neg] at him
  linarith
 have han:An ℂ ri (cd c |(17/10:ℝ)|):=
  ay.mono hi9
 have hlX:ri c≠0:=
  rZ (by simp [c])
 have hbound:∀ z∈Metric.sphere c |(17/10:ℝ)|,‖ri z‖≤M:=by
  intro z hz
  rw [ab (by norm_num : (0 : ℝ)<17/10),Metric.mem_sphere,d3] at hz
  have hbD:3/10≤z.re:=by
   have h1: |(z-c).re| ≤‖z-c‖:=a1 _
   have h2:(z-c).re=z.re-2:=by simp [c]
   rw [h2,hz] at h1
   linarith [(al.mp h1).1]
  have hz1:1≤‖z-1‖:=by
   have h1: |(z-c).im| ≤‖z-c‖:=ai _
   have h2:(z-c).im=z.im-T:=by simp [c]
   rw [h2,hz] at h1
   have h3: |(z-1).im| ≤‖z-1‖:=ai _
   have h4:(z-1).im=z.im:=by simp
   rw [h4] at h3
   have ha4: |T| - |z.im| ≤ |z.im-T| :=by
    have:=abs_sub_abs_le_abs_sub T z.im
    rwa [abs_sub_comm] at this
   linarith
  have hzn:‖z‖≤ |T| +4:=by
   have ha4:‖z‖≤‖z-c‖+‖c‖:=norm_le_norm_sub_add z c
   have hcn:‖c‖≤2+ |T| :=by
    calc ‖(2:ℂ)+(T:ℂ)*I0‖≤‖(2:ℂ)‖+‖(T:ℂ)*I0‖:=nd _ _
     _=2+ |T| :=by simp
   linarith
  exact (QbN hbD hz1).trans (by dsimp [M]; linarith)
 have hj:=han.sum_divisor_le (c:=c) (r:=8/5) (R:=17/10) (M:=M)
  (by norm_num) (by norm_num) hM hlX hbound
 have hgL:∑ ρ∈(Qc c (8/5)).toFinset,(Qa ρ:ℝ)≤
  ((∑ᶠ u,d4 ri (cd c |(8/5:ℝ)|) u:ℤ):ℝ):=by
  rw [ab (by norm_num : (0 : ℝ)<8/5)]
  have hbM:=(d4 ri (cd c (8/5))).finiteSupport
   (isCompact_closedBall c (8/5))
  rw [finsum_eq_sum_of_support_subset _ (fun u hu=>m3.mpr (hbM.mem_toFinset.mpr hu)),
   Int.cast_sum]
  have hE:(Qc c (8/5)).toFinset⊆hbM.toFinset:=by
   intro ρ hρ
   rw [mF] at hρ ⊢
   have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp hρ.2)
   have hb7:Qa ρ=(an ri ρ).toNat:=
    Qak (by linarith) (by linarith)
   have hbB:An ℂ ri (cd c (8/5)):=
    han.mono (Metric.closedBall_subset_closedBall (by
     rw [ab (by norm_num : (0 : ℝ)<17/10)]; norm_num))
   have hcj:an ri ρ≠⊤:=by
    intro hfn
    have heq:Set.EqOn ri 0 ({1}ᶜ:Set ℂ):=
     ay.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (by intro h; rw [h] at hre; norm_num at hre)
      (analyticOrderAt_eq_top.mp hfn)
    have h2:ri 2=0:=heq (by norm_num)
    exact rZ (by norm_num : (1 : ℝ)≤(2 : ℂ).re) h2
   simp only [Function.mem_support,MeromorphicOn.divisor_apply hbB.meromorphicOn hρ.1,
    (hbB ρ hρ.1).meromorphicOrderAt_eq,ne_eq]
   rw [←ENat.natCast_toNat hcj]
   change (((an ri ρ).toNat:ℤ)≠0)
   rw [←hb7]
   exact_mod_cast hρ.2.ne'
  have heC:∀ u∈hbM.toFinset,0≤(d4 ri (cd c (8/5)) u:ℝ):=by
   intro u _
   have hbB:An ℂ ri (cd c (8/5)):=
    han.mono (Metric.closedBall_subset_closedBall (by
     rw [ab (by norm_num : (0 : ℝ)<17/10)]; norm_num))
   by_cases haf:u∈cd c (8/5)
   ·rw [MeromorphicOn.divisor_apply hbB.meromorphicOn haf,
     (hbB u haf).meromorphicOrderAt_eq]
    cases hb7:an ri u with
    | top=>simp
    | coe n=>simp
   ·simp [haf]
  refine lr (le_of_eq ?_) (sf hE fun u hu _=>heC u hu)
  refine su rfl fun ρ hρ=>?_
  rw [mF] at hρ
  have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp hρ.2)
  have hb7:Qa ρ=(an ri ρ).toNat:=
   Qak (by linarith) (by linarith)
  have hbB:An ℂ ri (cd c (8/5)):=
   han.mono (Metric.closedBall_subset_closedBall (by
    rw [ab (by norm_num : (0 : ℝ)<17/10)]; norm_num))
  have hcj:an ri ρ≠⊤:=by
   intro hfn
   have heq:Set.EqOn ri 0 ({1}ᶜ:Set ℂ):=
    ay.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
     (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
     (by intro h; rw [h] at hre; norm_num at hre)
     (analyticOrderAt_eq_top.mp hfn)
   exact rZ (by norm_num : (1 : ℝ)≤(2 : ℂ).re) (heq (by norm_num))
  rw [MeromorphicOn.divisor_apply hbB.meromorphicOn hρ.1,
   (hbB ρ hρ.1).meromorphicOrderAt_eq,←ENat.natCast_toNat hcj,←hb7]
  rfl
 refine hgL.trans (hj.trans ?_)
 have hjK:(1/20:ℝ)≤lg ((17/10:ℝ)/(8/5)):=by
  rw [show (17/10:ℝ)/(8/5)=17/16 by norm_num]
  have h:=Real.one_sub_inv_le_log_of_pos (x:=(17/16:ℝ)) (by norm_num)
  linarith
 have hek:M/‖ri c‖≤20*(|T| +5):=by
  have hl7:(1/4:ℝ)≤‖ri c‖:=Qbx T
  have hqs:0<‖ri c‖:=by linarith
  rw [df hqs]
  dsimp [M]
  nlinarith [ao T]
 have hjx:lg (M/‖ri c‖)≤lg (20*(|T| +5)):=
  ll (d0 (by linarith) (norm_pos_iff.mpr hlX)) hek
 have hdo:0≤lg (20*(|T| +5)):=ln (by linarith [ao T])
 calc lg (M/‖ri c‖)/lg ((17/10:ℝ)/(8/5))≤lg (20*(|T| +5))/(1/20):=
       div_le_div₀ hdo hjx (by norm_num) hjK
  _=20*lg (20*(|T| +5)):=by ring
private lemma Qbk {ρ:ℂ} (hρ:ρ≠0):
 an (fun z:ℂ=>1-z/ρ) ρ=1:=by
 have han:AnalyticAt ℂ (fun z:ℂ=>1-z/ρ) ρ:=
  ((dt 1).sub (db.div_const ρ)).differentiableOn.analyticOnNhd
   isOpen_univ ρ (mv ρ)
 rw [show (1:ℕ∞)=((1:ℕ):ℕ∞) from rfl,han.analyticOrderAt_eq_natCast]
 refine ⟨fun _=>-ρ⁻¹,analyticAt_const,neg_ne_zero.mpr (inv_ne_zero hρ),
  Fi fun z=>?_⟩
 simp only [pow_one,sm]
 field_simp [hρ]
 ring
private lemma Qbs {ρ w:ℂ} (hρ:ρ≠0) (hw:w≠ρ):
 an (fun z:ℂ=>1-z/ρ) w=0:=by
 have han:AnalyticAt ℂ (fun z:ℂ=>1-z/ρ) w:=
  ((dt 1).sub (db.div_const ρ)).differentiableOn.analyticOnNhd
   isOpen_univ w (mv w)
 refine han.analyticOrderAt_eq_zero.mpr fun h=>hw ?_
 have:w/ρ=1:=(s3.mp h).symm
 rw [←div_mul_cancel₀ w hρ,this,om]
private lemma Qch {f:ℂ→ℂ} (hf:De ℂ f) {ρ:ℂ} (hρ:ρ≠0)
 (m:ℕ) (hm:(m:ℕ∞)≤an f ρ):
 ∃ g:ℂ→ℂ,De ℂ g∧
  (∀ z:ℂ,f z=(1-z/ρ)^m*g z)∧
  an g ρ+(m:ℕ∞)=an f ρ∧
  (∀ w:ℂ,w≠ρ→an g w=an f w):=by
 induction m generalizing f with
 | zero=>
  exact ⟨f,hf,fun z=>by simp,by simp,fun _ _=>rfl⟩
 | succ m ih=>
  have hf0:f ρ=0:=by
   have han:AnalyticAt ℂ f ρ:=(hf.differentiableOn.analyticOnNhd isOpen_univ) ρ (mv ρ)
   by_contra hne
   have h0:an f ρ=0:=han.analyticOrderAt_eq_zero.mpr hne
   rw [h0] at hm
   exact absurd hm (by simp)
  let f₁:ℂ→ℂ:=fun z=>(-ρ)*dslope f ρ z
  have hf₁_diff:De ℂ f₁:=by
   have hd:Di ℂ (dslope f ρ) Set.univ:=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
   exact (dt (-ρ)).mul (differentiableOn_univ.mp hd)
  have hg6:∀ z:ℂ,f z=(1-z/ρ)*f₁ z:=by
   intro z
   have hE:=sub_smul_dslope f ρ z
   rw [sm,hf0,sub_zero] at hE
   have hbj:(1-z/ρ)*(-ρ)=z-ρ:=by field_simp [hρ]; ring
   dsimp only [f₁]
   rw [←m1,hbj,hE]
  have hgO:∀ w:ℂ,AnalyticAt ℂ (fun z:ℂ=>1-z/ρ) w:=fun w=>
   ((dt 1).sub (db.div_const ρ)).differentiableOn.analyticOnNhd
    isOpen_univ w (mv w)
  have han_f₁:∀ w:ℂ,AnalyticAt ℂ f₁ w:=
   fun w=>(hf₁_diff.differentiableOn.analyticOnNhd isOpen_univ) w (mv w)
  have hord_ρ:an f₁ ρ+1=an f ρ:=by
   have hbr:f=fun z:ℂ=>(1-z/ρ)*f₁ z:=funext hg6
   have hmul:an (fun z:ℂ=>(1-z/ρ)*f₁ z) ρ=
    an (fun z:ℂ=>1-z/ρ) ρ+an f₁ ρ:=
    analyticOrderAt_mul (hgO ρ) (han_f₁ ρ)
   rw [hbr,hmul,Qbk hρ,add_comm]
  have hmO:∀ w:ℂ,w≠ρ→an f₁ w=an f w:=by
   intro w hw
   have hbr:f=fun z:ℂ=>(1-z/ρ)*f₁ z:=funext hg6
   have hmul:an (fun z:ℂ=>(1-z/ρ)*f₁ z) w=
    an (fun z:ℂ=>1-z/ρ) w+an f₁ w:=
    analyticOrderAt_mul (hgO w) (han_f₁ w)
   rw [hbr,hmul,Qbs hρ hw,ze]
  have hm1:(m:ℕ∞)≤an f₁ ρ:=by
   rw [←hord_ρ,Nat.cast_succ] at hm
   exact (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞)≠⊤)).mp hm
  obtain ⟨g,haD,hbE,hg_ord_ρ,hbW⟩:=ih hf₁_diff hm1
  refine ⟨g,haD,fun z=>?_,?_,fun w hw=>?_⟩
  ·rw [hg6 z,hbE z,pow_succ']; ring
  ·rw [Nat.cast_succ,←add_assoc,hg_ord_ρ,hord_ρ]
  ·rw [hbW w hw,hmO w hw]
private lemma QbK (R:ℝ):
 ∃ g:ℂ→ℂ,De ℂ g∧
  (∀ z:ℂ,xi z=
   (∏ ρ∈(Qc 0 R).toFinset,
    (1-z/ρ)^Qa ρ)*g z)∧
  (∀ z∈cd 0 R,g z≠0)∧
  g 0=1:=by
 let S:=(Qc 0 R).toFinset
 have hdU:∀ T:Finset ℂ,T⊆S→
  ∃ g:ℂ→ℂ,De ℂ g∧
   (∀ z:ℂ,xi z=(∏ ρ∈T,(1-z/ρ)^Qa ρ)*g z)∧
   (∀ ρ∈T,an g ρ=0)∧
   (∀ w∉T,an g w=an xi w):=by
  intro T
  classical
  induction T using Finset.induction_on with
  | empty=>
   intro _
   exact ⟨xi,QaM,fun _=>by simp,by simp,fun _ _=>rfl⟩
  | insert a s ha ih=>
   intro hE
   obtain ⟨g₀,hg₀_diff,hg₀_eq,hg₀_in,hg₀_out⟩:=
    ih ((Finset.subset_insert a s).trans hE)
   have haS:a∈S:=hE (m8 a s)
   have hpO:0<Qa a:=(mF _ |>.mp haS).2
   have hoD:a≠0:=by
    intro h0
    have hz:xi 0=0:=h0▸(Qk a).mp hpO
    rw [QaN] at hz
    exact one_ne_zero hz
   have hiD:an g₀ a=(Qa a:ℕ∞):=by
    rw [hg₀_out a ha,Qa,ENat.natCast_toNat (Qag a)]
   obtain ⟨g,haD,hbE,he8,hbW⟩:=
    Qch hg₀_diff hoD (Qa a) (le_of_eq hiD.symm)
   refine ⟨g,haD,fun z=>?_,fun ρ hρ=>?_,fun w hw=>?_⟩
   ·rw [Finset.prod_insert ha,hg₀_eq z,hbE z]; ring
   ·rcases mi.mp hρ with rfl | hρs
    ·rw [hiD] at he8
     exact WithTop.add_right_cancel (by simp : (Qa ρ : ℕ∞)≠⊤) (he8.trans (ze _).symm)
    ·rw [hbW ρ (fun h=>ha (h▸hρs)),hg₀_in ρ hρs]
   ·have hwa:w≠a:=fun h=>hw (h▸m8 a s)
    have hws:w∉s:=fun h=>hw (m4 h)
    rw [hbW w hwa,hg₀_out w hws]
 obtain ⟨g,haD,hbE,hq9,hnP⟩:=hdU S Subset.rfl
 refine ⟨g,haD,hbE,fun z hz=>?_,?_⟩
 ·have han:AnalyticAt ℂ g z:=(haD.differentiableOn.analyticOnNhd isOpen_univ) z (mv z)
  by_cases hzS:z∈S
  ·exact han.analyticOrderAt_eq_zero.mp (hq9 z hzS)
  ·have hmz:Qa z=0:=by
    by_contra hm
    exact hzS ((mF _).mpr ⟨hz,po hm⟩)
   have hb7:an g z=0:=by
    rw [hnP z hzS,←ENat.natCast_toNat (Qag z)]
    change ((Qa z:ℕ∞)=0)
    simp [hmz]
   exact han.analyticOrderAt_eq_zero.mp hb7
 ·have h0:=hbE 0
  simp only [QaN,zero_div,sub_zero,one_pow,Finset.prod_const_one,om] at h0
  exact h0.symm
private lemma QbL {S:Finset ℂ} {z:ℂ}
 (hρ0:∀ ρ∈S,ρ≠0) (hz:∀ ρ∈S,z≠ρ):
 logDeriv (fun w:ℂ=>∏ ρ∈S,(1-w/ρ)^Qa ρ) z=
  ∑ ρ∈S,(Qa ρ:ℂ)/(z-ρ):=by
 classical
 induction S using Finset.induction_on with
 | empty=>
  simp [lD]
 | insert a s ha ih=>
  have ha0:a≠0:=hρ0 a (m8 a s)
  have hza:z≠a:=hz a (m8 a s)
  have hkj:Df ℂ (fun w:ℂ=>(1-w/a)^Qa a) z:=by fun_prop
  have hki:Df ℂ (fun w:ℂ=>∏ ρ∈s,(1-w/ρ)^Qa ρ) z:=by
   fun_prop
  have hqm:(1-z/a)^Qa a≠0:=by
   refine pw _ fun h=>hza ?_
   have:z/a=1:=(s3.mp h).symm
   rw [←div_mul_cancel₀ z ha0,this,om]
  have hpJ:∏ ρ∈s,(1-z/ρ)^Qa ρ≠0:=by
   refine Finset.prod_ne_zero_iff.mpr fun ρ hρ=>pw _ fun h=>?_
   have hρne:=hρ0 ρ (m4 hρ)
   have hzρ:=hz ρ (m4 hρ)
   have:z/ρ=1:=(s3.mp h).symm
   exact hzρ (by rw [←div_mul_cancel₀ z hρne,this,om])
  have hdw:(fun w:ℂ=>∏ ρ∈insert a s,(1-w/ρ)^Qa ρ)=
   fun w:ℂ=>(1-w/a)^Qa a*∏ ρ∈s,(1-w/ρ)^Qa ρ:=by
   ext w; exact Finset.prod_insert ha
  have ho2:logDeriv (fun w:ℂ=>(1-w/a)^Qa a) z=(Qa a:ℂ)/(z-a):=by
   have hd:Ha (fun w:ℂ=>(1-w/a)^Qa a)
    ((Qa a:ℂ)*(1-z/a)^(Qa a-1)*(-a⁻¹)) z:=by
    have haL:Ha (fun w:ℂ=>1-w/a) (-a⁻¹) z:=by
     simpa [dq] using (hasDerivAt_const z (1:ℂ)).fun_sub
      ((aa z).div_const a)
    exact haL.pow (Qa a)
   rw [lD,hd.deriv]
   cases hm:Qa a with
   | zero=>simp
   | succ m=>
    have hsj:1-z/a≠0:=fun h=>hza (by
     have:z/a=1:=(s3.mp h).symm
     rw [←div_mul_cancel₀ z ha0,this,om])
    rw [Nat.succ_sub_one,pow_succ]
    field_simp [ha0,hsj,sb.mpr hza]
    ring
  have hld:=logDeriv_mul z hqm hpJ hkj hki
  rw [hdw,hld,ho2,
   ih (fun ρ hρ=>hρ0 ρ (m4 hρ))
    (fun ρ hρ=>hz ρ (m4 hρ)),s7 ha]
private lemma Qbq {R:ℝ} (hR:4≤R) {z:ℂ}
 (hzR:‖z‖≤R/4) (hkV:xi z≠0):
 ‖de xi z/xi z-de xi 0-
  ∑ ρ∈(Qc 0 R).toFinset,
   (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)‖≤
  192*(2*R+4)*lg (2*R+4)/R^2*‖z‖:=by
 let S:=(Qc 0 R).toFinset
 obtain ⟨g,haD,hbE,hhb,hg0⟩:=QbK R
 set M₀:ℝ:=3*(2*R+4)*lg (2*R+4)
 have hM₀_pos:0<M₀:=by
  have hag:0<lg (2*R+4):=l0 (by linarith)
  positivity
 have hdK:∀ w∈Metric.sphere (0:ℂ) (2*R),‖g w‖≤ep M₀:=by
  intro w hw
  rw [Metric.mem_sphere,ds] at hw
  have hkk:(1:ℝ)≤‖∏ ρ∈S,(1-w/ρ)^Qa ρ‖:=by
   rw [norm_prod]
   refine Finset.one_le_prod fun ρ hρ=>?_
   rw [norm_pow]
   refine one_le_pow₀ ?_
   have hρ_mem:=(mF _).mp hρ
   have hρ_le:‖ρ‖≤R:=by simpa [md,ds] using hρ_mem.1
   have hρ_pos:0<‖ρ‖:=by
    refine norm_pos_iff.mpr fun h0=>?_
    have:=h0▸(Qk ρ).mp hρ_mem.2
    rw [QaN] at this; exact one_ne_zero this
   have hgL:(2:ℝ)≤‖w/ρ‖:=by
    rw [nm,hw,lv hρ_pos]
    linarith
   have ha4:=norm_sub_norm_le (w/ρ) 1
   rw [norm_sub_rev,norm_one] at ha4
   linarith
  have heq:=cn norm (hbE w)
  rw [n0] at heq
  have hpT:‖xi w‖≤ep M₀:=by
   have:=Qc8 w
   rwa [hw] at this
  calc ‖g w‖≤‖∏ ρ∈S,(1-w/ρ)^Qa ρ‖*‖g w‖:=
        le_mul_of_one_le_left (nn _) hkk
   _=‖xi w‖:=heq.symm
   _≤ep M₀:=hpT
 have hgf:∀ w∈cd (0:ℂ) (2*R),‖g w‖≤ep M₀:=by
  have hqA:frontier (ba (0:ℂ) (2*R))⊆Metric.sphere (0:ℂ) (2*R):=
   Metric.frontier_ball_subset_sphere
  have hcl:closure (ba (0:ℂ) (2*R))=cd (0:ℂ) (2*R):=
   closure_ball 0 (by linarith)
  intro w hw
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
   haD.diffContOnCl (fun u hu=>hdK u (hqA hu)) (hcl▸hw)
 have hcI:Di ℂ (fun w=>de g w/g w) (ba 0 R):=by
  refine (haD.deriv.differentiableOn).div haD.differentiableOn fun w hw=>?_
  exact hhb w (bl hw)
 obtain ⟨h,hh0,hdl⟩:=hcI.isExactOn_ball.with_val_at 0 0
 have het:Di ℂ h (ba 0 R):=
  fun w hw=>(hdl w hw).differentiableAt.differentiableWithinAt
 have hd8:∀ w∈ba (0:ℂ) R,e3 (h w)=g w:=by
  have hcO:∀ w∈ba (0:ℂ) R,
   Ha (fun u=>g u*e3 (-h u)) 0 w:=by
   intro w hw
   have hd1:Ha g (de g w) w:=(haD w).hasDerivAt
   have hd2:Ha (fun u=>e3 (-h u))
    (e3 (-h w)*-(de g w/g w)) w:=
    ((hdl w hw).neg).cexp
   have hmul:=hd1.fun_mul hd2
   have hgw:g w≠0:=hhb w (bl hw)
   have hzero:de g w*e3 (-h w)+g w*(e3 (-h w)*-(de g w/g w))=0:=by
    field_simp [hgw]; ring
   rwa [hzero] at hmul
  have hconst:∀ w∈ba (0:ℂ) R,
   g w*e3 (-h w)=g 0*e3 (-h 0):=fun w hw=>
   (convex_ball (0:ℂ) R).is_const_of_fderivWithin_eq_zero
    (fun u hu=>(hcO u hu).differentiableAt.differentiableWithinAt)
    (fun u hu=>by
     rw [fderivWithin_of_isOpen Metric.isOpen_ball hu,(hcO u hu).hasFDerivAt.fderiv]
     simp)
    hw (Metric.mem_ball_self (by linarith))
  intro w hw
  have h1:=hconst w hw
  rw [hg0,hh0,neg_zero,Complex.exp_zero,m0] at h1
  calc e3 (h w)=(g w*e3 (-h w))*e3 (h w):=by rw [h1,om]
   _=g w*(e3 (-h w)*e3 (h w)):=by ring
   _=g w*e3 (-h w+h w):=by rw [←Complex.exp_add]
   _=g w:=by simp
 have hj6:Set.MapsTo h (ba 0 R) {w:ℂ | w.re≤M₀}:=by
  intro w hw
  change (h w).re≤M₀
  have hb6:‖e3 (h w)‖=ep (h w).re:=Complex.norm_exp (h w)
  rw [hd8 w hw] at hb6
  have hsw:‖g w‖≤ep M₀:=hgf w (by
   rw [md,ds]
   have:‖w‖<R:=by simpa [m6,ds] using hw
   linarith)
  exact Real.exp_le_exp.mp (hb6▸hsw)
 have heS:∀ w∈cd (0:ℂ) (R/2),‖h w‖≤2*M₀:=by
  intro w hw
  have hwn:‖w‖≤R/2:=by simpa [md,ds] using hw
  have hec:w∈ba (0:ℂ) R:=by
   rw [m6,ds]; linarith
  have hbc:=Complex.borelCaratheodory_zero hM₀_pos het hj6 (by linarith) hec hh0
  refine hbc.trans ?_
  rw [df (by linarith : 0<R-‖w‖)]
  nlinarith
 have heP:∀ c∈cd (0:ℂ) (R/4),
  ‖de (de h) c‖≤64*M₀/R^2:=by
  intro c hc
  have hcn:‖c‖≤R/4:=by simpa [md,ds] using hc
  have heN:cd c (R/4)⊆cd 0 (R/2):=by
   intro w hw
   rw [md,d3] at hw
   rw [md,ds]
   have ha4:‖w‖≤‖w-c‖+‖c‖:=norm_le_norm_sub_add w c
   linarith
  have hjs:cd c (R/4)⊆ba 0 R:=fun w hw=>by
   have h1:‖w‖≤R/2:=by simpa [md,ds] using heN hw
   rw [m6,ds]; linarith
  have hgP:=(het.mono hjs).circleIntegral_one_div_sub_center_pow_smul
   (by linarith : 0<R/4) 2
  have hrh:iteratedDeriv 2 h c=de (de h) c:=by
   simp [iteratedDeriv_succ]
  rw [hrh] at hgP
  have hcJ:‖∮ w in C(c,R/4),(1/(w-c)^3)•h w‖≤
   (2*p0*(R/4))*(2*M₀/(R/4)^3):=by
   refine circleIntegral.norm_integral_le_of_norm_le_const (by linarith) fun w hw=>?_
   have hwc:‖w-c‖=R/4:=by
    simpa [Metric.mem_sphere,d3,ab (by linarith : 0<R/4)] using hw
   have hmv:w∈cd 0 (R/2):=
    heN (Metric.sphere_subset_closedBall (by
     simpa [ab (by linarith : 0<R/4)] using hw))
   rw [sm,n0,nm,norm_one,norm_pow,hwc,one_div_mul_eq_div]
   exact dd (heS w hmv) (by positivity)
  have hiE:‖(2*p0*I0/((2:ℕ).factorial:ℂ))•de (de h) c‖=
   p0*‖de (de h) c‖:=by
   rw [sm,n0,nm]
   simp [Nat.factorial,ab ps]
  rw [hgP] at hcJ
  rw [hiE] at hcJ
  have hR4:(0:ℝ)<R/4:=by linarith
  have hpi:0<p0:=ps
  have h1:p0*‖de (de h) c‖≤p0*(64*M₀/R^2):=by
   refine hcJ.trans (le_of_eq ?_)
   field_simp [hR4.ne',(by linarith : R≠0)]
   ring
  exact le_of_mul_le_mul_left h1 hpi
 have hhC:‖de h z-de h 0‖≤(64*M₀/R^2)*‖z‖:=by
  have hkF:∀ w∈cd (0:ℂ) (R/4),Df ℂ (de h) w:=by
   intro w hw
   have hec:w∈ba (0:ℂ) R:=by
    rw [md,ds] at hw
    rw [m6,ds]; linarith
   exact (het.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hec)
  have h:=(convex_closedBall (0:ℂ) (R/4)).norm_image_sub_le_of_norm_deriv_le hkF
   heP (mB (by linarith))
   (by simpa [md,ds] using hzR)
  simpa only [sub_zero] using h
 have hρ0:∀ ρ∈S,ρ≠0:=by
  intro ρ hρ h0
  have:=h0▸(Qk ρ).mp ((mF _).mp hρ).2
  rw [QaN] at this; exact one_ne_zero this
 have hzρ:∀ ρ∈S,z≠ρ:=by
  intro ρ hρ hEq
  exact hkV (hEq▸(Qk ρ).mp ((mF _).mp hρ).2)
 have h0ρ:∀ ρ∈S,(0:ℂ)≠ρ:=fun ρ hρ h0=>hρ0 ρ hρ h0.symm
 have hdJ:∀ w∈ba (0:ℂ) R,(∀ ρ∈S,w≠ρ)→
  de xi w/xi w=(∑ ρ∈S,(Qa ρ:ℂ)/(w-ρ))+de h w:=by
  intro w hw hwρ
  have hng:Df ℂ (fun u=>∏ ρ∈S,(1-u/ρ)^Qa ρ) w:=by
   fun_prop
  have hrx:∏ ρ∈S,(1-w/ρ)^Qa ρ≠0:=by
   refine Finset.prod_ne_zero_iff.mpr fun ρ hρ=>pw _ fun h=>?_
   have:w/ρ=1:=(s3.mp h).symm
   exact hwρ ρ hρ (by rw [←div_mul_cancel₀ w (hρ0 ρ hρ),this,om])
  have hnA:g w≠0:=hhb w (bl hw)
  have hbr:xi=fun u=>(∏ ρ∈S,(1-u/ρ)^Qa ρ)*g u:=funext hbE
  have hld:=logDeriv_mul w hrx hnA hng (haD w)
  rw [←hbr] at hld
  rw [←lD,hld,QbL hρ0 hwρ,lD,
   (hdl w hw).deriv]
 have hmt:z∈ba (0:ℂ) R:=by
  rw [m6,ds]; linarith
 have hms:(0:ℂ)∈ba (0:ℂ) R:=Metric.mem_ball_self (by linarith)
 have hh7:=hdJ z hmt hzρ
 have hl6:=hdJ 0 hms h0ρ
 rw [QaN,div_one] at hl6
 have hpI:de xi z/xi z-de xi 0-
  ∑ ρ∈S,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)=de h z-de h 0:=by
  rw [hh7,hl6]
  have haW:(∑ ρ∈S,(Qa ρ:ℂ)/(z-ρ))-(∑ ρ∈S,(Qa ρ:ℂ)/(0-ρ))=
   ∑ ρ∈S,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ):=by
   rw [←s8]
   refine su rfl fun ρ _=>?_
   ring
  linear_combination haW
 rw [hpI]
 refine hhC.trans (le_of_eq ?_)
 dsimp only [M₀]
 ring
private lemma Qao (z:ℂ):
 Su (fun ρ:ℂ=>(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)):=by
 have hbX:Su (fun ρ:ℂ=>‖(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)‖):=by
  have has:Su (fun ρ:ℂ=>(2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2)):=
   Qy.mul_left (2*‖z‖)
  refine Summable.of_norm_bounded_eventually (g:=fun ρ:ℂ=>(2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2))
   has ?_
  rw [Filter.eventually_cofinite]
  refine (Qc 0 (2*‖z‖+1)).subset fun ρ hρ=>?_
  simp only [Set.mem_ofPred_eq,not_le] at hρ
  by_contra hnot
  by_cases hm:Qa ρ=0
  ·simp [hm] at hρ
  ·have hJ:0<Qa ρ:=po hm
   have hgt:2*‖z‖+1<‖ρ‖:=by
    by_contra hle; push Not at hle
    exact hnot ⟨by simpa [md,ds] using hle,hJ⟩
   have hρ0:ρ≠0:=norm_pos_iff.mp (by linarith [nn z])
   have hzρ:z-ρ≠0:=by
    intro h; have:z=ρ:=s3.mp h; subst this; linarith [nn z]
   have h1:1/(z-ρ)+1/ρ=z/(ρ*(z-ρ)):=by field_simp [hρ0,hzρ]; ring
   have hgJ:‖ρ‖/2≤‖z-ρ‖:=by
    have ha4:=norm_sub_norm_le ρ z
    rw [norm_sub_rev] at ha4
    linarith
   have hil:‖(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)‖≤
    (2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2):=by
    rw [h1,n0,nm,n0,nC]
    have hρpos:0<‖ρ‖:=by linarith [nn z]
    have haN:‖ρ‖*(‖ρ‖/2)≤‖ρ‖*‖z-ρ‖:=
     mf hgJ hρpos.le
    calc (Qa ρ:ℝ)*(‖z‖/(‖ρ‖*‖z-ρ‖))≤(Qa ρ:ℝ)*(‖z‖/(‖ρ‖*(‖ρ‖/2))):=by
          gcongr
     _=(2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2):=by
          field_simp [hρpos.ne']
   rw [nf (nn _)] at hρ
   exact not_le_of_gt hρ hil
 exact hbX.of_norm
private lemma QaW {z:ℂ} (hz:xi z≠0):
 de xi z/xi z=de xi 0+
  ∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ):=by
 have hsum:Su (fun ρ:ℂ=>(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)):=
  Qao z
 have hiO:Te (fun n:ℕ=>
  ∑ ρ∈(Qc 0 (n:ℝ)).toFinset,
   (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))
  aT (𝓝 (∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))):=by
  rw [ta]
  intro ε hε
  obtain ⟨F,hF⟩:=(ta.mp hsum.hasSum) ε hε
  let F':=F.filter (fun ρ=>0<Qa ρ)
  obtain ⟨N,hN⟩:∃ N:ℕ,∀ ρ∈F',‖ρ‖≤(N:ℝ):=by
   by_cases hne:F'.Nonempty
   ·obtain ⟨N,hN⟩:=exists_nat_ge (F'.sup' hne fun ρ=>‖ρ‖)
    exact ⟨N,fun ρ hρ=>(Finset.le_sup' (f:=fun ρ=>‖ρ‖) hρ).trans hN⟩
   ·rw [np] at hne
    exact ⟨0,by simp [hne]⟩
  refine ⟨N,fun n hn=>?_⟩
  let S_n:=(Qc 0 (n:ℝ)).toFinset
  have hE:F⊆S_n∪F:=Finset.subset_union_right
  have hel:∑ ρ∈S_n,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)=
   ∑ ρ∈S_n∪F,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ):=by
   refine s5 Finset.subset_union_left fun ρ hρU hρnot=>?_
   rcases Finset.mem_union.mp hρU with hS | hrj
   ·exact absurd hS hρnot
   ·by_cases hm:Qa ρ=0
    ·simp [hm]
    ·exfalso
     apply hρnot
     rw [mF]
     have hρF':ρ∈F':=mm.mpr ⟨hrj,po hm⟩
     have hle:‖ρ‖≤(n:ℝ):=(hN ρ hρF').trans (Nat.cast_le.mpr hn)
     exact ⟨by simpa [md,ds] using hle,po hm⟩
  rw [hel]
  exact hF (S_n∪F) hE
 have hi7:Te (fun n:ℕ=>
  de xi z/xi z-de xi 0-
   ∑ ρ∈(Qc 0 (n:ℝ)).toFinset,
    (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)) aT (𝓝 0):=by
  rw [tz]
  refine s6 (a:=fun n:ℕ=>
   192*(2*(n:ℝ)+4)*lg (2*(n:ℝ)+4)/(n:ℝ)^2*‖z‖) ?_ ?_
  ·filter_upwards [ee (max 4 (Nat.ceil (4*‖z‖)))] with n hn
   have hn4:(4:ℝ)≤(n:ℝ):=by exact_mod_cast lr (le_max_left _ _) hn
   have hnz:‖z‖≤(n:ℝ)/4:=by
    have h1:4*‖z‖≤(n:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast lr (le_max_right _ _) hn)
    linarith
   rw [nf (nn _)]
   exact Qbq hn4 hnz hz
  ·
   refine s6 (a:=fun n:ℕ=>(384*6*‖z‖)*((n:ℝ)^(-(1/2:ℝ)))) ?_ ?_
   ·filter_upwards [ee 4] with n hn
    have hn4:(4:ℝ)≤(n:ℝ):=by exact_mod_cast hn
    have h2n:2*(n:ℝ)+4≤3*(n:ℝ):=by linarith
    have hav:lg (2*(n:ℝ)+4)≤2*s0 (3*(n:ℝ)):=by
     have h1:lg (2*(n:ℝ)+4)≤lg (3*(n:ℝ)):=
      ll (by linarith) h2n
     have h2:lg (3*(n:ℝ))=2*lg (s0 (3*(n:ℝ))):=by
      rw [Real.log_sqrt (by linarith)]; ring
     have h3:lg (s0 (3*(n:ℝ)))≤ s0 (3*(n:ℝ))-1:=
      lu (Real.sqrt_pos.mpr (by linarith))
     linarith
    have hva:s0 (3*(n:ℝ))≤2*s0 (n:ℝ):=by
     rw [Real.sqrt_mul (by norm_num)]
     have:s0 3≤2:=by
      rw [Real.sqrt_le_iff]; norm_num
     nlinarith [Real.sqrt_nonneg (n:ℝ)]
    have hnn:0≤192*(2*(n:ℝ)+4)*lg (2*(n:ℝ)+4)/(n:ℝ)^2*‖z‖:=by
     have:=ln (by linarith : (1 : ℝ)≤2*(n : ℝ)+4)
     positivity
    rw [nf hnn]
    have haI:192*(2*(n:ℝ)+4)*lg (2*(n:ℝ)+4)≤
     192*(3*(n:ℝ))*(4*s0 (n:ℝ)):=by
     have hcg:=ln (by linarith : (1 : ℝ)≤2*(n : ℝ)+4)
     have h4s:lg (2*(n:ℝ)+4)≤4*s0 (n:ℝ):=by linarith
     nlinarith [Real.sqrt_nonneg (n:ℝ)]
    calc 192*(2*(n:ℝ)+4)*lg (2*(n:ℝ)+4)/(n:ℝ)^2*‖z‖≤192*(3*(n:ℝ))*(4*s0 (n:ℝ))/(n:ℝ)^2*‖z‖:=by
          gcongr
     _=(384*6*‖z‖)*((n:ℝ)^(-(1/2:ℝ))):=by
          rw [sw,rn (by linarith)]
          have hn0:(n:ℝ)≠0:=by linarith
          have hlx:(n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ)=(n:ℝ):=by
           rw [←ro (by linarith)]; norm_num
          have hnR:(n:ℝ)^(1/2:ℝ)≠0:=(rf (by linarith) _).ne'
          field_simp [hn0,hnR]
          rw [sq,hlx]
          ring
   ·have hay:Te (fun n:ℕ=>((n:ℝ))^(-(1/2:ℝ))) aT (𝓝 0):=
     (tp (by norm_num : (0 : ℝ)<1/2)).comp tn
    simpa using (te (x:=384*6*‖z‖)).mul hay
 have hhe:Te (fun n:ℕ=>
  de xi z/xi z-de xi 0-
   ∑ ρ∈(Qc 0 (n:ℝ)).toFinset,
    (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))
  aT (𝓝 (de xi z/xi z-de xi 0-
   ∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))):=
  te.sub hiO
 have hzero:=td hhe hi7
 exact s3.mp hzero |>sub_eq_iff_eq_add.mp |>fun h=>by
  linear_combination h
private lemma QbV (hRH:Ri):
 ∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2=
  2+eu-lg (4*p0):=by
 have h1:=QaW (z:=1) (by rw [Qc4]; exact one_ne_zero)
 rw [Qc4,div_one] at h1
 have haB:∀ ρ:ℂ,(Qa ρ:ℂ)*(1/(1-ρ)+1/ρ)=
  (((Qa ρ:ℝ)/‖ρ‖^2:ℝ):ℂ):=by
  intro ρ
  by_cases hm:Qa ρ=0
  ·simp [hm]
  ·have hzero:xi ρ=0:=(Qk ρ).mp (po hm)
   have hre:ρ.re=1/2:=Qo hRH hzero
   have hρ0:ρ≠0:=by intro h; rw [h] at hre; norm_num at hre
   have h1ρ:1-ρ≠0:=by intro h; have:=s3.mp h; rw [←this] at hre; norm_num at hre
   have he3:1-ρ=sa ℂ ρ:=by
    apply Complex.ext
    ·simp [hre]; norm_num
    ·simp
   have hah:ρ*(1-ρ)=((‖ρ‖^2:ℝ):ℂ):=by
    rw [he3,Complex.mul_conj,nS,Complex.ofReal_pow]
   have hsum:1/(1-ρ)+1/ρ=1/((‖ρ‖^2:ℝ):ℂ):=by
    rw [←hah]
    field_simp [hρ0,h1ρ]
    ring
   rw [hsum,Complex.ofReal_div,ot,Complex.ofReal_pow]
   ring
 simp_rw [haB,←Complex.ofReal_tsum] at h1
 have hre:=cn r7 h1
 rw [Complex.add_re,oa,Qdq,Qct] at hre
 have hag:(l3 (4*p0)).re=lg (4*p0):=by
  rw [←oN,←ou,←oo (by positivity),
   oa]
 simp only [Complex.add_re,Complex.div_ofNat_re,s4,oa,
  o1,n1,hag] at hre
 linarith
private lemma Qav (hRH:Ri):
 ∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2<49/1000:=by
 rw [QbV hRH]
 exact Qbm
private lemma Qbc {w:ℂ} (hw:0<w.re):
 Su (fun k:ℕ=>(1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)):=by
 have has:Su (fun k:ℕ=>‖w‖/((k:ℝ)+1)^2):=by
  have:=(Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)).mul_left ‖w‖
  rw [←si 1] at this
  exact this.congr fun k=>by push_cast; ring
 refine ob has fun k=>?_
 have hk1:((k:ℂ)+1)≠0:=fun h=>by
  have hre:=cn r7 h; simp at hre; linarith [ca (α:=ℝ) k]
 have hkl:w+(k:ℂ)+1≠0:=fun h=>by
  have hre:=cn r7 h; simp at hre; linarith [ca (α:=ℝ) k]
 have haj:(1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)=
  w/(((k:ℂ)+1)*(w+(k:ℂ)+1)):=by field_simp [hk1,hkl]; ring
 rw [haj,nm,n0]
 have h1:‖(k:ℂ)+1‖=(k:ℝ)+1:=by
  rw [←ot,←Complex.ofReal_one,←Complex.ofReal_add,
   na,nr,ab (by positivity)]
 have h2:(k:ℝ)+1≤‖w+(k:ℂ)+1‖:=
  (by simp; linarith : (k:ℝ)+1≤(w+(k:ℂ)+1).re).trans (Complex.re_le_norm _)
 rw [h1,sq]
 exact d1 (nn w) (by positivity)
  (mf h2 (by positivity))
private lemma QcQ {w:ℂ} (hw:0<w.re) {n:ℕ} (hn:n≠0):
 logDeriv (fun z:ℂ=>Complex.GammaSeq z n) w=
  l3 (n:ℂ)-∑ j∈ra (n+1),(w+(j:ℂ))⁻¹:=by
 have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
 have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
 have hgx:((n.factorial:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 have hfo:∀ j:ℕ,w+(j:ℂ)≠0:=fun j h=>by
  have hre:=cn r7 h
  simp only [Complex.add_re,n3,Complex.zero_re] at hre
  linarith [ca (α:=ℝ) j]
 have hiX:Df ℂ (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ)) w:=
  ((dr _).cpow di (Oi (by simp [hX]))).mul_const _
 have hmW:(n:ℂ)^w*(n.factorial:ℂ)≠0:=
  mn (cw.mpr (Oi hnc)) hgx
 have hig:Df ℂ (fun z:ℂ=>∏ j∈ra (n+1),(z+(j:ℂ))) w:=by
  fun_prop
 have heb:∏ j∈ra (n+1),(w+(j:ℂ))≠0:=
  Finset.prod_ne_zero_iff.mpr fun j _=>hfo j
 have hmh:logDeriv (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ)) w=l3 (n:ℂ):=by
  have hd:Ha (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ))
   ((n:ℂ)^w*l3 (n:ℂ)*(n.factorial:ℂ)) w:=by
   simpa using ((aa w).const_cpow (Oi hnc)).mul_const (n.factorial:ℂ)
  rw [lD,hd.deriv]
  field_simp [cw.mpr (Oi hnc),hgx]
 have hmw:∀ m:ℕ,
  logDeriv (fun z:ℂ=>∏ j∈ra m,(z+(j:ℂ))) w=
   ∑ j∈ra m,(w+(j:ℂ))⁻¹:=by
  intro m
  induction m with
  | zero=>simp [lD]
  | succ m ih=>
   have hdw:(fun z:ℂ=>∏ j∈ra (m+1),(z+(j:ℂ)))=
    fun z:ℂ=>(∏ j∈ra m,(z+(j:ℂ)))*(z+(m:ℂ)):=by
    ext z; exact Finset.prod_range_succ _ m
   have htW:logDeriv (fun z:ℂ=>z+(m:ℂ)) w=(w+(m:ℂ))⁻¹:=by
    have hd:Ha (fun z:ℂ=>z+(m:ℂ)) 1 w:=(aa w).add_const _
    rw [lD,hd.deriv,oe]
   rw [hdw,logDeriv_mul w (Finset.prod_ne_zero_iff.mpr fun j _=>hfo j) (hfo m)
    (by fun_prop) (by fun_prop),ih,htW,sn]
 change logDeriv (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ)/
  ∏ j∈ra (n+1),(z+(j:ℂ))) w=_
 rw [logDeriv_div w hmW heb hiX hig,hmh,hmw (n+1)]
private lemma Qda {w:ℂ} (hw:0<w.re):
 dg w=-eu-w⁻¹+
  ∑' k:ℕ,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)):=by
 let r:ℝ:=w.re/2
 have hr:0<r:=half_pos hw
 have hfH:∀ z∈ba w r,r<z.re∧z.re<3*r:=by
  intro z hz
  rw [m6,d3] at hz
  have hfu:=abs_lt.mp (by simpa [s4] using (a1 (z-w)).trans_lt hz)
  have hvt:w.re=2*r:=by dsimp [r]; ring
  exact ⟨by linarith,by linarith⟩
 let g:ℕ→ℝ→ℝ:=fun n x=>
  |(ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x-ep (-x)| *
   (x^(r-1)+x^(3*r-1))
 let dom:ℝ→ℝ:=fun x=>2*ep (-x)*(x^(r-1)+x^(3*r-1))
 have hfj:In dom (Io 0):=by
  have h1:=(Gm hr).const_mul 2
  have h2:=(Gm (by linarith : 0<3*r)).const_mul 2
  exact (h1.add h2).congr (Fi fun x=>by dsimp [dom]; ring)
 have hbJ:∀ n:ℕ,AE (g n) (Me.restrict (Io 0)):=fun n=>
  ((((ct.sub (c1.div_const _)).pow n).aestronglyMeasurable.indicator
   ma).sub (cx.comp continuous_neg).aestronglyMeasurable).norm.mul
  (((c0.rpow_const fun x hx=>Oi (by have : (0 : ℝ)<x:=hx; change x≠0; linarith)).add
   (c0.rpow_const fun x hx=>Oi (by have : (0 : ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable me)
 have hlO:∀ n:ℕ,∀ᵐ x ∂Me.restrict (Io (0:ℝ)),‖g n x‖≤dom x:=fun n=>by
  filter_upwards [ar me] with x hx
  have hx0:0<x:=hx
  have hgH:0≤x^(r-1)+x^(3*r-1):=
   add_nonneg (rp hx0.le _) (rp hx0.le _)
  have hmK: |(ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x-ep (-x)| ≤
   2*ep (-x):=by
   by_cases hxn:x≤(n:ℝ)
   ·rw [Set.indicator_of_mem (show x∈ic (0:ℝ) (n:ℝ) from ⟨hx0,hxn⟩),al]
    have h1:0≤(1-x/(n:ℝ))^n:=
     pe (sub_nonneg.mpr (div_le_one_of_le₀ hxn (ca n))) n
    have h2:=Real.one_sub_div_pow_le_exp_neg hxn
    exact ⟨by linarith [eo (-x)],by linarith [eo (-x)]⟩
   ·rw [Set.indicator_of_notMem (fun h=>hxn h.2),zero_sub,abs_neg,
     ab (eo (-x))]
    linarith [eo (-x)]
  dsimp only [g,dom]
  rw [nf (mg (ao _) hgH)]
  exact ml hmK hgH
 have hnv:Te (fun n:ℕ=>∫ x in Io (0:ℝ),g n x) aT (𝓝 0):=by
  have h:=tendsto_integral_of_dominated_convergence dom hbJ hfj hlO (by
   filter_upwards [ar me] with x hx
   have hx0:0<x:=hx
   have hrH:Te (fun n:ℕ=>
    (ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x)
    aT (𝓝 (ep (-x))):=by
    have h0:Te (fun n:ℕ=>(1-x/(n:ℝ))^n) aT (𝓝 (ep (-x))):=by
     convert Real.tendsto_one_add_div_pow_exp (-x) using 1
     ext n; rw [neg_div,sub_eq_add_neg]
    refine h0.congr' ?_
    filter_upwards [ee ⌈x⌉₊] with n hn
    rw [Set.indicator_of_mem (show x∈ic (0:ℝ) (n:ℝ) from ⟨hx0,Nat.ceil_le.mp hn⟩)]
   simpa [g] using ((hrH.sub te).abs).mul_const (x^(r-1)+x^(3*r-1)))
  simpa using h
 have hqO:TendstoUniformlyOn (fun n z=>Complex.GammaSeq z n) ga aT
  (ba w r):=by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hnv.eventually (gt_mem_nhds hε),eventually_ne_atTop 0] with n hoj hn0 z hz
  have ⟨hz1,hz2⟩:=hfH z hz
  have hdF:0<z.re:=hr.trans hz1
  have hs8:Complex.GammaSeq z n=
   ∫ x in Io (0:ℝ),
    (((ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
     (x:ℂ)^(z-1):=by
   rw [Complex.GammaSeq_eq_approx_Gamma_integral hdF hn0,
    i2 (ca n),
    ←Measure.restrict_restrict_of_subset Iu,
    ←i3 ma]
   refine se me fun x _=>?_
   by_cases haf:x∈ic (0:ℝ) (n:ℝ)<;>simp [haf]
  have hew:ga z=
   ∫ x in Io (0:ℝ),((ep (-x):ℝ):ℂ)*(x:ℂ)^(z-1):=by
   rw [Complex.Gamma_eq_integral hdF]; rfl
  have heL:AE (fun x:ℝ=>(x:ℂ)^(z-1)) (Me.restrict (Io 0)):=
   (continuousOn_of_forall_continuousAt fun x hx=>
    cf.continuousAt.cpow continuousAt_const
     (Oi (by simp; exact hx))).aestronglyMeasurable me
  have hbm:In (fun x:ℝ=>
   (((ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
    (x:ℂ)^(z-1)) (Io 0):=by
   refine (Gm hdF).mono'
    ((cf.comp_aestronglyMeasurable
     (((ct.sub (c1.div_const _)).pow n).aestronglyMeasurable.indicator
      ma)).mul heL) ?_
   filter_upwards [ar me] with x hx
   have hx0:0<x:=hx
   rw [n0,na,nr,
    nc hx0,s4,o1]
   by_cases hxn:x≤(n:ℝ)
   ·rw [Set.indicator_of_mem (show x∈ic (0:ℝ) (n:ℝ) from ⟨hx0,hxn⟩),
     af (pe (sub_nonneg.mpr (div_le_one_of_le₀ hxn (ca n))) n)]
    exact ml (Real.one_sub_div_pow_le_exp_neg hxn)
     (rp hx0.le _)
   ·rw [Set.indicator_of_notMem (fun h=>hxn h.2),abs_zero,zero_mul]
    exact mg (eo _).le (rp hx0.le _)
  have ha9:In (fun x:ℝ=>((ep (-x):ℝ):ℂ)*(x:ℂ)^(z-1)) (Io 0):=
   (Gm hdF).mono'
    ((cf.comp (cx.comp continuous_neg)).aestronglyMeasurable.mul heL)
    (by filter_upwards [ar me] with x hx
        have hx0:0<x:=hx
        rw [n0,na,nr,ab (eo _),
         nc hx0,s4,o1])
  have hg_int:In (g n) (Io 0):=hfj.mono' (hbJ n) (hlO n)
  rw [d3,hew,hs8,←ib ha9 hbm]
  calc ‖∫ x in Io (0:ℝ),(((ep (-x):ℝ):ℂ)*(x:ℂ)^(z-1)-
        (((ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
         (x:ℂ)^(z-1))‖
   ≤∫ x in Io (0:ℝ),‖((ep (-x):ℝ):ℂ)*(x:ℂ)^(z-1)-
        (((ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
         (x:ℂ)^(z-1)‖:=ni _
   _≤∫ x in Io (0:ℝ),g n x:=by
        refine sI (ha9.sub hbm).norm hg_int me fun x hx=>?_
        have hx0:0<x:=hx
        rw [←sub_mul,←os,n0,na,nr,
         abs_sub_comm,nc hx0,s4,o1]
        dsimp only [g]
        gcongr
        by_cases hx1:x≤1
        ·exact (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)).trans
          (le_add_of_nonneg_right (rp hx0.le _))
        ·exact (rl (le_of_not_ge hx1) (by linarith)).trans
          (le_add_of_nonneg_left (rp hx0.le _))
   _<ε:=hoj
 have hi2:∀ᶠ n:ℕ in aT,
  Di ℂ (fun z:ℂ=>Complex.GammaSeq z n) (ba w r):=by
  filter_upwards [eventually_ne_atTop 0] with n hn z hz
  have hbD:0<z.re:=hr.trans (hfH z hz).1
  have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
  have haI:Df ℂ (fun u:ℂ=>(n:ℂ)^u*(n.factorial:ℂ)) z:=
   ((dr _).cpow di (Oi (by simp [hX]))).mul_const _
  have heb:∏ j∈ra (n+1),(z+(j:ℂ))≠0:=
   Finset.prod_ne_zero_iff.mpr fun j _ h=>by
    have hre:=cn r7 h
    simp only [Complex.add_re,n3,Complex.zero_re] at hre
    linarith [ca (α:=ℝ) j]
  exact (haI.div (by fun_prop) heb).differentiableWithinAt
 have hjG:Te (fun n:ℕ=>logDeriv (fun z:ℂ=>Complex.GammaSeq z n) w)
  aT (𝓝 (dg w)):=
  Complex.logDeriv_tendsto Metric.isOpen_ball (Metric.mem_ball_self hr)
   hqO.tendstoLocallyUniformlyOn hi2 (Complex.Gamma_ne_zero_of_re_pos hw)
 have hkv:∀ᶠ n:ℕ in aT,
  logDeriv (fun z:ℂ=>Complex.GammaSeq z n) w=
   (((lg (n:ℝ)-(ag n:ℝ)):ℝ):ℂ)-w⁻¹+
    ∑ k∈ra n,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)):=by
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [QcQ hw hn,Finset.sum_range_succ']
  simp only [cz,add_zero,oe]
  rw [s8,os,oo (ca n),
   ot,ag,Rat.cast_sum,Complex.ofReal_sum]
  have hhw:∑ x∈ra n,(((((x+1:ℕ):ℚ)⁻¹:ℚ):ℝ):ℂ)=
   ∑ k∈ra n,((k:ℂ)+1)⁻¹:=
   su rfl fun k _=>by push_cast; rfl
  have haH:∑ k∈ra n,(w+((k+1:ℕ):ℂ))⁻¹=
   ∑ k∈ra n,(w+(k:ℂ)+1)⁻¹:=
   su rfl fun k _=>by push_cast; ring_nf
  rw [hhw,haH]; ring
 have hkA:Te (fun n:ℕ=>(((lg (n:ℝ)-(ag n:ℝ)):ℝ):ℂ))
  aT (𝓝 (-eu:ℂ)):=by
  have h':Te (fun n:ℕ=>lg (n:ℝ)-(ag n:ℝ))
   aT (𝓝 (-eu)):=
   Real.tendsto_harmonic_sub_log.neg.congr fun n=>by ring
  have h'':=(cf.tendsto (-eu)).comp h'
  simpa [Function.comp_def] using h''
 have hbV:=(hkA.sub (te (x:=w⁻¹))).add (Qbc hw).hasSum.tendsto_sum_nat
 exact td hjG (hbV.congr' (hkv.mono fun _ h=>h.symm))
private lemma Qah {w:ℂ} (h1:3/4≤w.re) (h2:w.re≤2):
 ‖dg w‖≤lg (|w.im| +2)+9:=by
 have he6:0<w.re:=by linarith
 rw [Qda he6]
 let N:ℕ:=⌊|w.im|⌋₊+1
 have hfE:1≤N:=Nat.succ_le_succ (Nat.zero_le _)
 have hvr: |w.im| <(N:ℝ):=by dsimp [N]; push_cast; exact la |w.im|
 have hqV:(N:ℝ)≤ |w.im| +1:=by dsimp [N]; push_cast; linarith [fl (ao w.im)]
 have had:=((Qbc he6).sum_add_tsum_nat_add N).symm
 have hrR:‖∑ k∈ra N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1))‖≤
  lg (|w.im| +2)+3:=by
  have hoM:∑ k∈ra N,‖(1:ℂ)/((k:ℂ)+1)‖=(ag N:ℝ):=by
   rw [ag,Rat.cast_sum]
   refine su rfl fun k _=>?_
   rw [nm,norm_one,←ot,←Complex.ofReal_one,←Complex.ofReal_add,
    na,nr,ab (by positivity)]
   push_cast; rw [oe]
  have hsC:(ag N:ℝ)≤1+lg (N:ℝ):=by
   have hao:=Real.strictAnti_eulerMascheroniSeq'.antitone hfE
   rw [Real.eulerMascheroniSeq'_one] at hao
   unfold Real.eulerMascheroniSeq' at hao
   simp only [Nat.one_le_iff_ne_zero.mp hfE,↓reduceIte] at hao
   linarith
  have hu8:∑ k∈ra N,‖(1:ℂ)/(w+(k:ℂ)+1)‖≤2:=by
   by_cases him:1≤ |w.im|
   ·calc ∑ k∈ra N,‖(1:ℂ)/(w+(k:ℂ)+1)‖≤∑ _k∈ra N,(1/ |w.im|):=ss fun k _=>by
          rw [nm,norm_one]
          refine od (by linarith) ?_
          have:(w+(k:ℂ)+1).im=w.im:=by simp
          exact this▸ai _
     _=(N:ℝ)/ |w.im| :=by simp [dq]
     _≤(|w.im| +1)/ |w.im| :=dd hqV (by linarith)
     _≤2:=by rw [df (by linarith)]; linarith
   ·push Not at him
    have hN1:N=1:=by dsimp [N]; rw [Nat.floor_eq_zero.mpr him]
    rw [hN1,Finset.sum_range_one,nm,norm_one]
    have hke:(1:ℝ)≤‖w+(0:ℂ)+1‖:=
     (by simp; linarith : (1 : ℝ)≤(w+(0:ℂ)+1).re).trans (Complex.re_le_norm _)
    linarith [div_le_one_of_le₀ hke (by linarith)]
  calc ‖∑ k∈ra N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1))‖≤∑ k∈ra N,(‖(1:ℂ)/((k:ℂ)+1)‖+‖(1:ℂ)/(w+(k:ℂ)+1)‖):=
        (norm_sum_le _ _).trans (ss fun _ _=>nb _ _)
   _=(ag N:ℝ)+∑ k∈ra N,‖(1:ℂ)/(w+(k:ℂ)+1)‖:=by
        rw [sj,hoM]
   _≤lg (|w.im| +2)+3:=by
        linarith [ll (by positivity) (by linarith : (N : ℝ)≤ |w.im| +2)]
 have hcA:‖∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1))‖≤3:=by
  have hpM:HasSum (fun k:ℕ=>
   (1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1)) (1/(N:ℝ)):=by
   rw [aq]
   ·have haV:∀ M:ℕ,∑ k∈ra M,
     ((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1))=
      1/(N:ℝ)-1/((M:ℝ)+(N:ℝ)):=fun M=>by
     induction M with
     | zero=>simp
     | succ M ih=>rw [sn,ih]; push_cast; ring
    simp_rw [haV]
    have hay:Te (fun M:ℕ=>(1:ℝ)/((M:ℝ)+(N:ℝ))) aT (𝓝 (0:ℝ)):=
     te.div_atTop (tn.atTop_add te)
    simpa using (te (x:=(1:ℝ)/(N:ℝ))).sub hay
   ·intro k; exact sub_nonneg.mpr (od (by positivity) (by linarith))
  have hau:HasSum (fun k:ℕ=>
   ‖w‖*((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1))) (‖w‖/(N:ℝ)):=by
   simpa only [mul_one_div] using hpM.mul_left ‖w‖
  have haz:∀ k:ℕ,
   ‖(1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)‖≤
    ‖w‖*((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1)):=fun k=>by
   have hk1:(((k+N:ℕ):ℂ)+1)≠0:=fun h=>by
    have hre:=cn r7 h; simp at hre; linarith [ca (α:=ℝ) (k+N)]
   have hkl:w+((k+N:ℕ):ℂ)+1≠0:=fun h=>by
    have hre:=cn r7 h; simp at hre; linarith [ca (α:=ℝ) (k+N)]
   have haj:(1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)=
    w/((((k+N:ℕ):ℂ)+1)*(w+((k+N:ℕ):ℂ)+1)):=by field_simp [hk1,hkl]; ring
   rw [haj,nm,n0]
   have hn1:‖((k+N:ℕ):ℂ)+1‖=(k:ℝ)+(N:ℝ)+1:=by
    rw [←ot,←Complex.ofReal_one,←Complex.ofReal_add,
     na,nr,ab (by positivity)]; push_cast; ring
   have hn2:(k:ℝ)+(N:ℝ)≤‖w+((k+N:ℕ):ℂ)+1‖:=
    (by simp; linarith : (k:ℝ)+(N:ℝ)≤(w+((k+N:ℕ):ℂ)+1).re).trans (Complex.re_le_norm _)
   have hoN:‖w‖*((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1))=
    ‖w‖/(((k:ℝ)+(N:ℝ)+1)*((k:ℝ)+(N:ℝ))):=by
    have ha:(0:ℝ)<(k:ℝ)+(N:ℝ):=by positivity
    have hb:(0:ℝ)<(k:ℝ)+(N:ℝ)+1:=by positivity
    field_simp [ha.ne',hb.ne']; ring
   rw [hn1,hoN]
   exact d1 (nn w) (by positivity)
    (mf hn2 (by positivity))
  have hns:=hau.summable.of_nonneg_of_le (fun _=>nn _) haz
  calc ‖∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1))‖≤‖w‖/(N:ℝ):=(nt hns).trans
        (hau.tsum_eq▸ts haz hns hau.summable)
   _≤3:=by
        have hvh:‖w‖≤w.re+ |w.im| :=by
         have:=n4 w; rwa [ab he6] at this
        rw [df (by positivity)]
        have hN1:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hfE
        linarith
 have hew:‖-(eu:ℂ)‖≤1:=by
  rw [norm_neg,na,nr,
   ab (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]
 have hinv:‖w⁻¹‖≤4/3:=by
  rw [norm_inv]
  exact (inv_anti₀ (by norm_num) (h1.trans (Complex.re_le_norm w))).trans (by norm_num)
 rw [had]
 have hvj:=nd (-(eu:ℂ)-w⁻¹)
  ((∑ k∈ra N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)))+
   ∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)))
 have hlK:=nb (-(eu:ℂ)) w⁻¹
 have hqJ:=nd
  (∑ k∈ra N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)))
  (∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)))
 linarith
private lemma QT {s:ℂ} (hs0:s≠0) (hs1:s≠1)
 (hG:∀ m:ℕ,s/2≠-(m:ℂ)) (hz:ri s≠0):
 de xi s/xi s=1/s+1/(s-1)-l3 (p0:ℂ)/2+
  dg (s/2)/2+de ri s/ri s:=by
 have hlI:ga (s/2)≠0:=Complex.Gamma_ne_zero hG
 have hfV:(p0:ℂ)^(-s/2)≠0:=
  cw.mpr (Oi (oR.mpr ps.ne'))
 have hfJ:Ga s≠0:=by rw [Gd]; exact mn hfV hlI
 have hlZ:Df ℂ (fun u:ℂ=>(p0:ℂ)^(-u/2)) s:=
  (dr _).cpow (di.neg.div_const 2) (Oi (by simp [ps]))
 have ho1:Df ℂ (fun u:ℂ=>ga (u/2)) s:=
  (Complex.differentiableAt_Gamma (s/2) hG).comp s (di.div_const 2)
 have hhk:Df ℂ Ga s:=by
  have hbr:Ga=fun u=>(p0:ℂ)^(-u/2)*ga (u/2):=
   funext Gd
  rw [hbr]; exact hlZ.mul ho1
 have hU:{u:ℂ | u≠0∧u≠1∧Ga u≠0}∈𝓝 s:=
  Filter.inter_mem (isOpen_ne.mem_nhds hs0)
   (Filter.inter_mem (ip.mem_nhds hs1) (hhk.continuousAt.eventually_ne hfJ))
 have hev:xi=ᶠ[𝓝 s] fun u=>u*(u-1)*Ga u*ri u:=by
  filter_upwards [hU] with u ⟨hu0,hu1,huG⟩; exact Qu hu0 hu1 huG
 have hou:logDeriv xi s=
  logDeriv (fun u=>u*(u-1)*Ga u*ri u) s:=by
  rw [lD,lD,hev.deriv_eq,hev.self_of_nhds]
 have hod:logDeriv (fun u:ℂ=>(p0:ℂ)^(-u/2)) s=-l3 (p0:ℂ)/2:=by
  have hd:Ha (fun u:ℂ=>(p0:ℂ)^(-u/2))
   ((p0:ℂ)^(-s/2)*l3 (p0:ℂ)*(-1/2)) s:=by
   have haL:Ha (fun u:ℂ=>-u/2) (-1/2) s:=by
    simpa using (aa s).neg.div_const 2
   exact haL.const_cpow (Oi (oR.mpr ps.ne'))
  rw [lD,hd.deriv]; field_simp [hfV]
 have hrt:logDeriv (fun u:ℂ=>ga (u/2)) s=dg (s/2)/2:=by
  have hd:Ha (fun u:ℂ=>ga (u/2)) (de ga (s/2)*(1/2)) s:=
   (Complex.differentiableAt_Gamma (s/2) hG).hasDerivAt.comp s ((aa s).div_const 2)
  rw [lD,hd.deriv,Complex.digamma_def,lD]; ring
 have hpA:logDeriv Ga s=-l3 (p0:ℂ)/2+dg (s/2)/2:=by
  have hbr:Ga=fun u=>(p0:ℂ)^(-u/2)*ga (u/2):=
   funext Gd
  rw [hbr,logDeriv_mul s hfV hlI hlZ ho1,hod,hrt]
 have heh:s-1≠0:=sb.mpr hs1
 have h1:=logDeriv_mul (f:=fun u:ℂ=>u*(u-1)*Ga u) (g:=ri) s
  (mn (mn hs0 heh) hfJ) hz
  ((di.mul (di.sub_const 1)).mul hhk) (dA hs1)
 have h2:=logDeriv_mul (f:=fun u:ℂ=>u*(u-1)) (g:=Ga) s
  (mn hs0 heh) hfJ (di.mul (di.sub_const 1)) hhk
 have h3:=logDeriv_mul (f:=fun u:ℂ=>u) (g:=fun u:ℂ=>u-1) s
  hs0 heh di (di.sub_const 1)
 have ha:logDeriv (fun u:ℂ=>u) s=1/s:=by
  have hd:Ha (fun u:ℂ=>u) 1 s:=aa s
  rw [lD,hd.deriv]
 have hb:logDeriv (fun u:ℂ=>u-1) s=1/(s-1):=by
  have hd:Ha (fun u:ℂ=>u-1) 1 s:=(aa s).sub_const 1
  rw [lD,hd.deriv]
 change logDeriv xi s=_
 rw [hou,h1,h2,h3,ha,hb,hpA,lD]; ring
private lemma Qai {s:ℂ} (hs:3/2≤ s.re):
 ‖-de ri s/ri s‖≤6:=by
 have hs1:1<s.re:=by linarith
 rw [←Lr hs1,LSeries]
 have hgK:Su (fun n:ℕ=>((n+2:ℝ))^(-(5/4:ℝ))):=by
  have:=sv.mpr (by norm_num : (1 : ℝ)<5/4)
  rw [←si 2] at this
  exact this.congr fun n=>by
   rw [rn (by positivity),Nat.cast_add]; norm_num
 have haM:=hgK.mul_left (4/ep 1)
 have haH:∑' n:ℕ,LS (fun k=>(Λ k:ℂ)) s n=
  ∑' n:ℕ,LS (fun k=>(Λ k:ℂ)) s (n+2):=by
  have heV:Su (LS (fun k=>(Λ k:ℂ)) s):=
   ArithmeticFunction.LSeriesSummable_vonMangoldt hs1
  rw [heV.tsum_eq_zero_add,((si 1).mpr heV).tsum_eq_zero_add]
  simp only [LS,↓reduceIte,ze,one_ne_zero,
   ArithmeticFunction.vonMangoldt_apply_one,Complex.ofReal_zero,zero_div]
 rw [haH]
 have haz:∀ n:ℕ,
  ‖LS (fun k=>(Λ k:ℂ)) s (n+2)‖≤
   (4/ep 1)*((n+2:ℝ))^(-(5/4:ℝ)):=fun n=>by
  have hX:(0:ℝ)<(n:ℝ)+2:=by positivity
  have hne:n+2≠0:=by omega
  rw [LS,ie hne,nm,na,
   nr,af vo,
   show ((n+2:ℕ):ℂ)=(((n:ℝ)+2:ℝ):ℂ) by push_cast; ring,
   nc hX]
  have hΛ:Λ (n+2)≤lg ((n:ℝ)+2):=by
   simpa using ArithmeticFunction.vonMangoldt_le_log (n:=n+2)
  have hag:lg ((n:ℝ)+2)≤(4/ep 1)*((n:ℝ)+2)^(1/4:ℝ):=by
   have h:=lu (x:=((n:ℝ)+2)^(1/4:ℝ)/ep 1) (by positivity)
   rw [ld (rf hX _).ne' (eo 1).ne',
    l6 hX,lx] at h
   have hmul:(4:ℝ)*(((n:ℝ)+2)^(1/4:ℝ)/ep 1)=
    (4/ep 1)*((n:ℝ)+2)^(1/4:ℝ):=by ring
   linarith
  calc Λ (n+2)/((n:ℝ)+2)^s.re≤((4/ep 1)*((n:ℝ)+2)^(1/4:ℝ))/((n:ℝ)+2)^(3/2:ℝ):=by
        refine (dd (hΛ.trans hag) (by positivity)).trans ?_
        exact d1 (by positivity) (by positivity)
         (rl (by linarith) hs)
   _=(4/ep 1)*((n:ℝ)+2)^(-(5/4:ℝ)):=by
        rw [mul_div_assoc,←rb hX]; norm_num
 have hku:∑' n:ℕ,((n+2:ℝ))^(-(5/4:ℝ))≤4:=by
  have hau:HasSum (fun n:ℕ=>
   4*(((n:ℝ)+1)^(-(1/4:ℝ))-((n:ℝ)+2)^(-(1/4:ℝ)))) 4:=by
   rw [aq]
   ·have haV:∀ N:ℕ,∑ n∈ra N,
     4*(((n:ℝ)+1)^(-(1/4:ℝ))-((n:ℝ)+2)^(-(1/4:ℝ)))=
      4*(1-((N:ℝ)+1)^(-(1/4:ℝ))):=fun N=>by
     induction N with
     | zero=>simp
     | succ N ih=>rw [sn,ih]; push_cast; ring
    simp_rw [haV]
    have hay:Te (fun N:ℕ=>((N:ℝ)+1)^(-(1/4:ℝ))) aT (𝓝 0):=
     (tp (by norm_num : (0 : ℝ)<1/4)).comp
      (tn.atTop_add te)
    simpa using (te (x:=(4:ℝ))).mul ((te (x:=(1:ℝ))).sub hay)
   ·intro n
    exact mg (by norm_num) (sub_nonneg.mpr
     (rd (by positivity) (by linarith) (by norm_num)))
  refine (ts (fun n=>?_) hgK hau.summable).trans (le_of_eq hau.tsum_eq)
  have hint:∫ x in ((n:ℝ)+1)..((n:ℝ)+2),x^(-(5/4:ℝ))=
   4*(((n:ℝ)+1)^(-(1/4:ℝ))-((n:ℝ)+2)^(-(1/4:ℝ))):=by
   rw [integral_rpow (Or.inr ⟨by norm_num,Set.notMem_uIcc_of_lt (by positivity) (by positivity)⟩)]
   ring
  rw [←hint,i2 (by linarith : (n : ℝ)+1≤(n:ℝ)+2)]
  have hc:((n+2:ℝ))^(-(5/4:ℝ))=
   ∫ _ in ic ((n:ℝ)+1) ((n:ℝ)+2),((n+2:ℝ))^(-(5/4:ℝ)):=by
   rw [setIntegral_const,sm,Real.volume_real_Ioc_of_le (by linarith)]; ring
  rw [hc]
  refine sI (integrableOn_const (by simp)) ?_ ma fun x hx=>?_
  ·exact (intervalIntegral.intervalIntegrable_rpow
    (Or.inr (Set.notMem_uIcc_of_lt (by positivity) (by positivity)))).1
  ·exact rd (by linarith [hx.1]) hx.2 (by norm_num)
 have hns:=haM.of_nonneg_of_le (fun _=>nn _) haz
 calc ‖∑' n:ℕ,LS (fun k=>(Λ k:ℂ)) s (n+2)‖≤(4/ep 1)*∑' n:ℕ,((n+2:ℝ))^(-(5/4:ℝ)):=by
       rw [←tsum_mul_left]
       exact (nt hns).trans (ts haz hns haM)
  _≤(4/ep 1)*4:=by gcongr
  _≤6:=by
       have he:(2718/1000:ℝ)<ep 1:=by linarith [en]
       rw [dm,df (eo 1)]; linarith
private lemma Qaw (t:ℝ):
 ‖-de ri (-1/2+(t:ℂ)*I0)/
  ri (-1/2+(t:ℂ)*I0)‖≤
  lg (|t| /2+2)+19:=by
 let s:ℂ:=-1/2+(t:ℂ)*I0
 have hs0:s≠0:=fun h=>by have hre:=cn r7 h; simp [s] at hre
 have hs1:s≠1:=fun h=>by have hre:=cn r7 h; simp [s] at hre; norm_num at hre
 have hox:1-s≠0:=sb.mpr hs1.symm
 have htE:1-s≠1:=fun h=>hs0 (by linear_combination -h)
 have hGs:∀ m:ℕ,s/2≠-(m:ℂ):=fun m h=>by
  have hre:=cn r7 h
  have hhB:(s/2).re=-1/4:=by simp [s]; ring
  rw [hhB,n1,n3] at hre
  have hm0:m=0:=Nat.lt_one_iff.mp (by exact_mod_cast (show (m:ℝ)<1 by linarith))
  rw [hm0,cz] at hre; norm_num at hre
 have hsR:∀ m:ℕ,(1-s)/2≠-(m:ℂ):=fun m h=>by
  have hre:=cn r7 h
  have hhB:((1-s)/2).re=3/4:=by simp [s]; ring
  rw [hhB,n1,n3] at hre
  linarith [ca (α:=ℝ) m]
 have ho9:xi s≠0:=QR (by simp [s]; norm_num)
 have hkK:ri s≠0:=fun h=>by
  have hGR:Ga s≠0:=by
   rw [Gd]
   exact mn (cw.mpr (Oi (oR.mpr ps.ne')))
    (Complex.Gamma_ne_zero hGs)
  have:=Qu hs0 hs1 hGR
  rw [h,mul_zero] at this; exact ho9 this
 have h1:=QT hs0 hs1 hGs hkK
 have h2:=QT hox htE hsR
  (rZ (by simp [s]; norm_num))
 have hio:de xi s=-de xi (1-s):=by
  have hqf:Ha (fun u:ℂ=>(1:ℂ)-u) (-1) s:=by
   simpa using (hasDerivAt_const s (1:ℂ)).fun_sub (aa s)
  have hcomp:Ha (fun u:ℂ=>xi (1-u)) (-de xi (1-s)) s:=by
   simpa [Function.comp_def] using (QaM (1-s)).hasDerivAt.comp s hqf
  rw [show (fun u:ℂ=>xi (1-u))=xi from funext Qa7] at hcomp
  exact hcomp.deriv
 have hi8:de xi s/xi s=-(de xi (1-s)/xi (1-s)):=by
  rw [hio,Qa7,neg_div]
 rw [h1,h2] at hi8
 have hnB:(1:ℂ)/s+1/(s-1)+(1/(1-s)+1/(1-s-1))=0:=by
  rw [show (1:ℂ)-s-1=-s by ring]
  field_simp [hs0,sb.mpr hs1,hox]; ring
 have heq:-de ri s/ri s=
  -l3 (p0:ℂ)+
   (dg (s/2)+dg ((1-s)/2))/2+
   de ri (1-s)/ri (1-s):=by
  linear_combination -hi8+hnB
 change ‖-de ri s/ri s‖≤_
 rw [heq]
 have hip:dg (s/2)=dg (s/2+1)-(s/2)⁻¹:=by
  linear_combination -(Complex.digamma_apply_add_one (s/2) hGs)
 have hul:‖(s/2)⁻¹‖≤4:=by
  rw [norm_inv]
  have hge:(1/4:ℝ)≤‖s/2‖:=by
   have hre:(s/2).re=-1/4:=by simp [s]; ring
   have:=a1 (s/2); rw [hre] at this; norm_num at this
   simpa [nm] using this
  exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
 have hd1:‖dg (s/2+1)‖≤lg (|t| /2+2)+9:=by
  have hre:(s/2+1).re=3/4:=by simp [s]; ring
  have him: |(s/2+1).im| = |t| /2:=by
   have:(s/2+1).im=t/2:=by simp [s]
   rw [this,abs_div,ab (by norm_num : (0 : ℝ)<2)]
  have h:=Qah (w:=s/2+1) (by linarith) (by linarith)
  rwa [him] at h
 have hd2:‖dg ((1-s)/2)‖≤lg (|t| /2+2)+9:=by
  have hre:((1-s)/2).re=3/4:=by simp [s]; ring
  have him: |((1-s)/2).im| = |t| /2:=by
   have:((1-s)/2).im=-t/2:=by simp [s]
   rw [this,neg_div,abs_neg,abs_div,ab (by norm_num : (0 : ℝ)<2)]
  have h:=Qah (w:=(1-s)/2) (by linarith) (by linarith)
  rwa [him] at h
 have hux:‖-l3 (p0:ℂ)‖≤2:=by
  rw [norm_neg,←oo ps.le,na,nr,
   af (ln (by linarith [Real.two_le_pi])),l8 ps]
  have h2:(2:ℝ)<ep 1:=by linarith [en]
  have h4:(4:ℝ)<ep 2:=by
   rw [show (2:ℝ)=((2:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]; nlinarith
  linarith [Real.pi_lt_four]
 have hzr:‖de ri (1-s)/ri (1-s)‖≤6:=by
  have:=Qai (s:=1-s) (by simp [s]; norm_num)
  simpa [neg_div] using this
 have hsz:‖(dg (s/2)+dg ((1-s)/2))/2‖≤
  lg (|t| /2+2)+11:=by
  rw [nm,Complex.norm_ofNat,hip]
  have ha4:=(nd (dg (s/2+1)-(s/2)⁻¹)
   (dg ((1-s)/2))).trans (add_le_add_left (nb _ _) _)
  linarith
 have ha4:=(nd (-l3 (p0:ℂ)+
  (dg (s/2)+dg ((1-s)/2))/2)
  (de ri (1-s)/ri (1-s))).trans
  (add_le_add_left (nd _ _) _)
 linarith
private lemma Qas:
 Ie (fun t:ℝ=>(lg (|t| /2+2)+19)/(t^2+1/4))∧
  ∫ t:ℝ,(lg (|t| /2+2)+19)/(t^2+1/4)≤2*p0*22:=by
 have hde:Ie (fun t:ℝ=>(1:ℝ)/(t^2+1/4)):=by
  have h:=integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ)≠0)
  exact (h.const_mul 4).congr (Fi fun t=>by field_simp; ring)
 have hgc:∫ t:ℝ,(1:ℝ)/(t^2+1/4)=2*p0:=by
  have hcomp:=Measure.integral_comp_mul_left (fun u:ℝ=>(1+u^2)⁻¹) (2:ℝ)
  rw [ab (by norm_num : (0 : ℝ)<(2 : ℝ)⁻¹),integral_univ_inv_one_add_sq] at hcomp
  have hak:(fun t:ℝ=>(1:ℝ)/(t^2+1/4))=fun t:ℝ=>4*(1+(2*t)^2)⁻¹:=by
   ext t; field_simp; ring
  rw [hak,ig,hcomp,sm]; ring
 let tail:ℝ→ℝ:=fun t=>
  (Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) t+
  (Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) (-t)
 have hck:Ie (fun t:ℝ=>(Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) t):=
  (integrable_indicator_iff me).mpr (ir (by norm_num) (by norm_num))
 have hbx:Ie tail:=hck.add hck.comp_neg
 have hia:∫ t:ℝ,tail t=2:=by
  have hJ:∫ t:ℝ,(Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) t=1:=by
   rw [i3 me,
    integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
   have h4:(4:ℝ)^(-(1/2:ℝ))=1/2:=by
    rw [rn (by norm_num),←sw,
     show s0 4=2 from by rw [show (4 : ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    norm_num
   norm_num [h4]
  have hbi:∫ t:ℝ,(Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) (-t)=1:=by
   have hcomp:=Measure.integral_comp_mul_left
    (fun u=>(Io (4:ℝ)).indicator (fun y=>y^(-(3/2:ℝ))) u) (-1:ℝ)
   simpa [hJ] using hcomp
  rw [integral_add hck hck.comp_neg,hJ,hbi]
  norm_num
 have hgF:∀ t:ℝ,
  (lg (|t| /2+2)+19)/(t^2+1/4)≤
   21*((1:ℝ)/(t^2+1/4))+2*tail t:=fun t=>by
  have hri:lg 4≤2:=by
   rw [l8 (by norm_num)]
   have h2:(2:ℝ)<ep 1:=by linarith [en]
   have h4:(4:ℝ)<ep 2:=by
    rw [show (2:ℝ)=((2:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]; nlinarith
   linarith
  by_cases ht:4< |t|
  ·have hav:lg (|t| /2+2)≤2* |t| ^(1/2:ℝ):=by
    have h1:lg (|t| /2+2)≤lg |t| :=ll (by positivity) (by linarith)
    have h2:lg |t| =2*lg (|t| ^(1/2:ℝ)):=by
     rw [l6 (by linarith)]; ring
    have h3:=lu (rf (by linarith : 0< |t|) (1/2))
    linarith
   have hkJ:tail t= |t| ^(-(3/2:ℝ)):=by
    dsimp only [tail]
    rcases lt_or_gt_of_ne (by intro h; rw [h,abs_zero] at ht; linarith:t≠0) with hbi | hJ
    ·rw [abs_of_neg hbi] at ht ⊢
     rw [Set.indicator_of_notMem (by simp; linarith),
      Set.indicator_of_mem (mo.mpr ht),ze]
    ·rw [ab hJ] at ht ⊢
     rw [Set.indicator_of_mem (mo.mpr ht),
      Set.indicator_of_notMem (by simp; linarith),add_zero]
   have hca: |t| ^(1/2:ℝ)/(t^2+1/4)≤ |t| ^(-(3/2:ℝ)):=by
    calc |t| ^(1/2:ℝ)/(t^2+1/4)≤ |t| ^(1/2:ℝ)/ |t| ^2:=by gcongr; rw [sq_abs]; linarith
     _= |t| ^(-(3/2:ℝ)):=by
          rw [show |t| ^2= |t| ^(2:ℝ) by norm_cast,←rb (by linarith)]
          norm_num
   rw [hkJ]
   calc (lg (|t| /2+2)+19)/(t^2+1/4)≤(2* |t| ^(1/2:ℝ)+21)/(t^2+1/4):=by gcongr; linarith
    _=21*((1:ℝ)/(t^2+1/4))+2*(|t| ^(1/2:ℝ)/(t^2+1/4)):=by ring
    _≤21*((1:ℝ)/(t^2+1/4))+2* |t| ^(-(3/2:ℝ)):=by gcongr
  ·push Not at ht
   have hkg:0≤tail t:=
    add_nonneg (Set.indicator_nonneg (fun u hu=>rp (by linarith [hu.out]) _) _)
     (Set.indicator_nonneg (fun u hu=>rp (by linarith [hu.out]) _) _)
   have hav:lg (|t| /2+2)≤2:=
    (ll (by positivity) (by linarith)).trans hri
   calc (lg (|t| /2+2)+19)/(t^2+1/4)≤21/(t^2+1/4):=by gcongr; linarith
    _=21*((1:ℝ)/(t^2+1/4)):=by ring
    _≤21*((1:ℝ)/(t^2+1/4))+2*tail t:=by linarith
 have haP:=(hde.const_mul 21).add (hbx.const_mul 2)
 have hbu:Ie (fun t:ℝ=>(lg (|t| /2+2)+19)/(t^2+1/4)):=
  haP.mono'
   (((Continuous.log (by fun_prop) fun t=>by positivity).add ct).div
    (by fun_prop) (fun t=>by positivity)).aestronglyMeasurable
   (Fi fun t=>by
    rw [nf (dn
     (by linarith [ln (by linarith [ao t]:(1:ℝ)≤ |t| /2+2)])
     (by positivity))]
    exact hgF t)
 refine ⟨hbu,?_⟩
 calc ∫ t:ℝ,(lg (|t| /2+2)+19)/(t^2+1/4)≤∫ t:ℝ,(21*((1:ℝ)/(t^2+1/4))+2*tail t):=
       integral_mono hbu haP hgF
  _=21*(2*p0)+2*2:=by
       rw [integral_add (hde.const_mul 21) (hbx.const_mul 2),
        ig,ig,hgc,hia]
  _≤2*p0*22:=by linarith [Real.two_le_pi]
private lemma Qap {ρ:ℂ} (hre:ρ.re=1/2) {a:ℝ}
 (him: |ρ.im-a| ≤1/2):
 ρ∈cd (2+(a:ℂ)*I0) (8/5):=by
 rw [md,d3]
 have hsq:‖ρ-(2+(a:ℂ)*I0)‖^2≤(8/5:ℝ)^2:=by
  rw [←nS,nq]
  have hr:(ρ-(2+(a:ℂ)*I0)).re=-3/2:=by simp [hre]; ring
  have hi:(ρ-(2+(a:ℂ)*I0)).im=ρ.im-a:=by simp
  rw [hr,hi]
  have h1:(ρ.im-a)^2≤(1/2:ℝ)^2:=by
   rw [←sq_abs]; exact sq_le_sq' (by linarith [ao (ρ.im-a)]) him
  nlinarith
 exact (sq_le_sq₀ (nn _) (by norm_num)).mp hsq
private lemma Qbr (hRH:Ri):
 ∃ C:ℝ,1≤C∧∀ (a:ℝ) (F:Finset ℂ),(∀ ρ∈F, |ρ.im-a| ≤1)→
  ∑ ρ∈F,(Qa ρ:ℝ)≤C*lg (|a| +10):=by
 let C₀:ℝ:=∑ ρ∈(Qc 0 9).toFinset,(Qa ρ:ℝ)
 refine ⟨max 200 (C₀+1),lr (by norm_num) (le_max_left _ _),fun a F hF=>?_⟩
 have hbL:(1:ℝ)≤lg (|a| +10):=by
  rw [Real.le_log_iff_exp_le (by linarith [ao a])]; linarith [el,ao a]
 by_cases ha:6≤ |a|
 ·let B₁:=(Qc (2+((a-1/2:ℝ):ℂ)*I0) (8/5)).toFinset
  let B₂:=(Qc (2+(a:ℂ)*I0) (8/5)).toFinset
  let B₃:=(Qc (2+((a+1/2:ℝ):ℂ)*I0) (8/5)).toFinset
  have hE:F.filter (fun ρ=>0<Qa ρ)⊆B₁∪B₂∪B₃:=fun ρ hρ=>by
   rcases mm.mp hρ with ⟨hρF,hJ⟩
   have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp hJ)
   have him:=al.mp (hF ρ hρF)
   by_cases h1:ρ.im≤a-1/2
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mF _).mpr
     ⟨Qap hre (al.mpr ⟨by linarith,by linarith⟩),hJ⟩))
   ·by_cases h2:ρ.im≤a+1/2
    ·exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mF _).mpr
      ⟨Qap hre (al.mpr ⟨by linarith,by linarith⟩),hJ⟩))
    ·exact Finset.mem_union_right _ ((mF _).mpr
      ⟨Qap hre (al.mpr ⟨by linarith,by linarith⟩),hJ⟩)
  have haG:∀ A B:Finset ℂ,
   ∑ ρ∈A∪B,(Qa ρ:ℝ)≤(∑ ρ∈A,(Qa ρ:ℝ))+∑ ρ∈B,(Qa ρ:ℝ):=fun A B=>by
   rw [←Finset.sum_union_inter]
   linarith [Finset.sum_nonneg (s:=A∩B) fun ρ _=>ca (α:=ℝ) (Qa ρ)]
  have huQ:lg (20*(|a| +6))≤3*lg (|a| +10):=by
   have h1:lg (20*(|a| +6))=lg 20+lg (|a| +6):=
    l5 (by norm_num) (by linarith)
   have h20:lg 20≤2*lg (|a| +10):=by
    rw [show (2:ℝ)*lg (|a| +10)=lg ((|a| +10)^(2:ℕ)) by
     rw [l4]; norm_num]
    exact ll (by norm_num) (by nlinarith [ao a])
   have h6:lg (|a| +6)≤lg (|a| +10):=ll (by linarith) (by linarith)
   linarith
  have hB:∀ b:ℝ, |b-a| ≤1/2→
   ∑ ρ∈(Qc (2+(b:ℂ)*I0) (8/5)).toFinset,
    (Qa ρ:ℝ)≤60*lg (|a| +10):=fun b hb=>by
   have hb5:5≤ |b| :=by
    have:=abs_sub_abs_le_abs_sub a b; rw [abs_sub_comm] at this; linarith
   have hba: |b| ≤ |a| +1:=by
    have:=abs_sub_abs_le_abs_sub b a; linarith
   refine (Qcx hRH hb5).trans ?_
   have:=ll (by positivity) (by linarith : 20*(|b| +5)≤20*(|a| +6))
   linarith
  have hgU:∑ ρ∈F,(Qa ρ:ℝ)=∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ):=by
   symm; refine s5 (fi _ _) fun ρ _ hnot=>?_
   have:Qa ρ=0:=by by_contra h; exact hnot (mm.mpr ⟨‹_›,po h⟩)
   simp [this]
  have hB1:=hB (a-1/2) (by norm_num)
  have hB2:=hB a (by norm_num)
  have hB3:=hB (a+1/2) (by norm_num)
  have hce:∑ ρ∈F,(Qa ρ:ℝ)≤180*lg (|a| +10):=by
   rw [hgU]
   have hoI:∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)≤
    ∑ ρ∈B₁∪B₂∪B₃,(Qa ρ:ℝ):=
    sf hE fun _ _ _=>ca (α:=ℝ) _
   have hh8:=haG (B₁∪B₂) B₃
   have hu3:=haG B₁ B₂
   linarith
  exact hce.trans (ml ((by norm_num : (180 : ℝ)≤200).trans (le_max_left _ _))
   (by linarith))
 ·push Not at ha
  have hE:F.filter (fun ρ=>0<Qa ρ)⊆(Qc 0 9).toFinset:=fun ρ hρ=>by
   rcases mm.mp hρ with ⟨hρF,hJ⟩
   have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp hJ)
   have him: |ρ.im| ≤7:=by
    have h1:=abs_sub_abs_le_abs_sub ρ.im a
    have h2:=hF ρ hρF
    linarith
   rw [mF]
   refine ⟨?_,hJ⟩
   rw [md,ds]
   have hb6:=n4 ρ
   rw [hre,ab (by norm_num : (0 : ℝ)<1/2)] at hb6
   linarith
  have hgU:∑ ρ∈F,(Qa ρ:ℝ)=∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ):=by
   symm; refine s5 (fi _ _) fun ρ _ hnot=>?_
   have:Qa ρ=0:=by by_contra h; exact hnot (mm.mpr ⟨‹_›,po h⟩)
   simp [this]
  rw [hgU]
  have hle:∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)≤C₀:=
   sf hE fun _ _ _=>ca (α:=ℝ) _
  have hu9:0≤C₀:=Finset.sum_nonneg fun _ _=>ca _
  have hqa:C₀≤ max 200 (C₀+1):=lr (by linarith) (le_max_right _ _)
  nlinarith
private lemma Qb4 (hRH:Ri) {C₀:ℝ} (hC₀:1≤C₀)
 (hen:∀ (a:ℝ) (F:Finset ℂ),(∀ ρ∈F, |ρ.im-a| ≤1)→
  ∑ ρ∈F,(Qa ρ:ℝ)≤C₀*lg (|a| +10))
 {k:ℕ} (hk:10≤k):
 ∃ T:ℝ,(k:ℝ)≤T∧T≤(k:ℝ)+1∧
  ∀ ρ:ℂ,xi ρ=0→1/(4*C₀*lg ((k:ℝ)+12))≤ |T-ρ.im| :=by
 have hmr:(10:ℝ)≤(k:ℝ):=by exact_mod_cast hk
 let S:Finset ℂ:=(Qc 0 ((k:ℝ)+5)).toFinset.filter
  (fun ρ=>(k:ℝ)≤ρ.im∧ρ.im≤(k:ℝ)+1)
 have hur:(S.card:ℝ)≤C₀*lg ((k:ℝ)+11):=by
  have hjP:(S.card:ℝ)≤∑ ρ∈S,(Qa ρ:ℝ):=by
   rw [show (S.card:ℝ)=∑ _ρ∈S,(1:ℝ) by simp]
   exact ss fun ρ hρ=>by
    exact_mod_cast ((mF _).mp (mm.mp hρ).1).2
  refine hjP.trans ((hen ((k:ℝ)+1/2) S fun ρ hρ=>?_).trans ?_)
  ·have hm:=(mm.mp hρ).2; exact al.mpr ⟨by linarith,by linarith⟩
  ·rw [ab (by linarith)]; exact mf
    (ll (by linarith) (by linarith)) (by linarith)
 let M:ℕ:=S.card
 have hq6:∃ j∈ra (M+1),∀ ρ∈S,
  ¬((k:ℝ)+(j:ℝ)/((M:ℝ)+1)≤ρ.im∧ρ.im<(k:ℝ)+((j:ℝ)+1)/((M:ℝ)+1)):=by
  by_contra hoB; push Not at hoB
  choose f hfS hfI using hoB
  let g:ℕ→ℂ:=fun j=>if h:j∈ra (M+1) then f j h else 0
  have hinj:Set.InjOn g (ra (M+1):Set ℕ):=fun i hi j hj heq=>by
   have hi':i∈ra (M+1):=m3.mp hi
   have hj':j∈ra (M+1):=m3.mp hj
   have hi1:=hfI i hi'
   have hj1:=hfI j hj'
   simp only [g,dif_pos hi',dif_pos hj'] at heq
   rw [heq] at hi1
   have hY:(0:ℝ)<(M:ℝ)+1:=by positivity
   have h1:(i:ℝ)<(j:ℝ)+1:=(div_lt_div_iff_of_pos_right hY).mp (by linarith [hi1.1,hj1.2])
   have h2:(j:ℝ)<(i:ℝ)+1:=(div_lt_div_iff_of_pos_right hY).mp (by linarith [hj1.1,hi1.2])
   have h1':i<j+1:=by exact_mod_cast h1
   have h2':j< i+1:=by exact_mod_cast h2
   omega
  have hlt:=Finset.card_le_card_of_injOn g
   (fun i hi=>by simp only [g,dif_pos (m3.mp hi)]; exact hfS i (m3.mp hi)) hinj
  rw [Finset.card_range] at hlt; omega
 obtain ⟨j,hqh,hj7⟩:=hq6
 have hlV:j<M+1:=mr.mp hqh
 let T:ℝ:=(k:ℝ)+((j:ℝ)+1/2)/((M:ℝ)+1)
 have haU:(0:ℝ)<(M:ℝ)+1:=by positivity
 have hdV:(k:ℝ)≤T:=by
  dsimp [T]; linarith [dn (by positivity : (0 : ℝ)≤(j : ℝ)+1/2) haU.le]
 have hdW:T≤(k:ℝ)+1:=by
  dsimp [T]
  have hsI:(j:ℝ)+1≤(M:ℝ)+1:=by exact_mod_cast hlV
  have:((j:ℝ)+1/2)/((M:ℝ)+1)≤1:=(div_le_one haU).mpr (by linarith)
  linarith
 have hbL:(1:ℝ)≤lg ((k:ℝ)+12):=by
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [el]
 have hoG:2*((M:ℝ)+1)≤4*C₀*lg ((k:ℝ)+12):=by
  have hsh:lg ((k:ℝ)+11)≤lg ((k:ℝ)+12):=
   ll (by linarith) (by linarith)
  dsimp [M]; nlinarith
 refine ⟨T,hdV,hdW,fun ρ hρ=>(od (by positivity) hoG).trans ?_⟩
 have hre:ρ.re=1/2:=Qo hRH hρ
 by_cases hiY:(k:ℝ)≤ρ.im∧ρ.im≤(k:ℝ)+1
 ·have hρS:ρ∈S:=mm.mpr ⟨(mF _).mpr ⟨by
   rw [md,ds]
   have:=n4 ρ
   rw [hre,ab (by norm_num : (0 : ℝ)<1/2),af (by linarith)] at this
   linarith,(Qk ρ).mpr hρ⟩,hiY⟩
  have hnot:=hj7 ρ hρS
  by_cases hlt:ρ.im<(k:ℝ)+(j:ℝ)/((M:ℝ)+1)
  ·have hd:((j:ℝ)+1/2)/((M:ℝ)+1)-(j:ℝ)/((M:ℝ)+1)=
    1/(2*((M:ℝ)+1)):=by field_simp [haU.ne']; ring
   exact (show 1/(2*((M:ℝ)+1))≤T-ρ.im by dsimp [T]; linarith).trans (le_abs_self _)
  ·push Not at hlt
   have hge:(k:ℝ)+((j:ℝ)+1)/((M:ℝ)+1)≤ρ.im:=by
    by_contra h; push Not at h; exact hnot ⟨hlt,h⟩
   have hd:((j:ℝ)+1)/((M:ℝ)+1)-((j:ℝ)+1/2)/((M:ℝ)+1)=
    1/(2*((M:ℝ)+1)):=by field_simp [haU.ne']; ring
   rw [abs_sub_comm]
   exact (show 1/(2*((M:ℝ)+1))≤ρ.im-T by dsimp [T]; linarith).trans (le_abs_self _)
 ·have hTk:1/(2*((M:ℝ)+1))≤T-(k:ℝ):=by
   dsimp [T]; rw [add_sub_cancel_left,show 1/(2*((M:ℝ)+1))=(1/2)/((M:ℝ)+1) by
    field_simp [haU.ne']]
   exact dd (by linarith [ca (α:=ℝ) j]) haU.le
  have hsr:1/(2*((M:ℝ)+1))≤((k:ℝ)+1)-T:=by
   dsimp [T]
   have hsI:(j:ℝ)+1≤(M:ℝ)+1:=by exact_mod_cast hlV
   rw [show ((k:ℝ)+1)-((k:ℝ)+((j:ℝ)+1/2)/((M:ℝ)+1))=
    (((M:ℝ)+1)-((j:ℝ)+1/2))/((M:ℝ)+1) by field_simp [haU.ne']; ring,
    show 1/(2*((M:ℝ)+1))=(1/2)/((M:ℝ)+1) by field_simp [haU.ne']]
   exact dd (by linarith) haU.le
  by_cases hlt:ρ.im<(k:ℝ)
  ·exact (hTk.trans (by linarith)).trans (le_abs_self _)
  ·push Not at hlt
   have hgt:(k:ℝ)+1<ρ.im:=by by_contra h; push Not at h; exact hiY ⟨hlt,h⟩
   rw [abs_sub_comm]; exact (hsr.trans (by linarith)).trans (le_abs_self _)
private lemma QbZ (hRH:Ri):
 ∃ C:ℝ,0<C∧∀ k:ℕ,10≤k→
  ∃ T:ℝ,(k:ℝ)≤T∧T≤(k:ℝ)+1∧
   (∀ ρ:ℂ,xi ρ=0→T≠ρ.im)∧
   ∀ σ∈I1 (-1/2:ℝ) 2,
    ‖-de ri ((σ:ℂ)+(T:ℂ)*I0)/
     ri ((σ:ℂ)+(T:ℂ)*I0)‖≤
     C*(lg ((k:ℝ)+12))^2:=by
 obtain ⟨C₀,hC₀,hen⟩:=Qbr hRH
 have hqx:Su (fun m:ℕ=>((m:ℝ)^(-(3/2:ℝ)))):=by
  refine (sv.mpr (by norm_num : (1 : ℝ)<3/2)).congr fun m=>?_
  rw [rn (ca m)]
 let Cp:ℝ:=∑' m:ℕ,((m:ℝ)^(-(3/2:ℝ)))
 have huW:0≤Cp:=tsum_nonneg fun m=>rp (ca m) _
 refine ⟨10*C₀^2+20*C₀*Cp+30,by positivity,fun k hk=>?_⟩
 have hmr:(10:ℝ)≤(k:ℝ):=by exact_mod_cast hk
 obtain ⟨T,hdV,hdW,hjN⟩:=Qb4 hRH hC₀ hen hk
 have hbL:(1:ℝ)≤lg ((k:ℝ)+12):=by
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [el]
 refine ⟨T,hdV,hdW,fun ρ hρ hEq=>?_,fun σ hσ=>?_⟩
 ·have hg:=hjN ρ hρ
  rw [hEq,sub_self,abs_zero] at hg
  linarith [show (0:ℝ)<1/(4*C₀*lg ((k:ℝ)+12)) by positivity]
 let s:ℂ:=(σ:ℂ)+(T:ℂ)*I0
 let s₂:ℂ:=(2:ℂ)+(T:ℂ)*I0
 have hlU:xi s≠0:=fun h=>by
  have hg:=hjN s h; have:s.im=T:=by simp [s]
  rw [this,sub_self,abs_zero] at hg
  linarith [show (0:ℝ)<1/(4*C₀*lg ((k:ℝ)+12)) by positivity]
 have hpc:xi s₂≠0:=Qbd (by simp [s₂])
 have hkb:de xi s/xi s-de xi s₂/xi s₂=
  ∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ)):=by
  rw [QaW hlU,QaW hpc,add_sub_add_left_eq_sub,
   ←(Qao s).tsum_sub (Qao s₂)]
  exact tsum_congr fun ρ=>by ring
 have hdL:∀ F:Finset ℂ,
  ∑ ρ∈F,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
   (10*C₀^2+20*C₀*Cp)*(lg ((k:ℝ)+12))^2:=fun F=>by
  let F0:=F.filter (fun ρ=> |ρ.im-T| ≤1)
  let F1:=F.filter (fun ρ=>1< |ρ.im-T|)
  have hsp:∑ ρ∈F,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖=
   (∑ ρ∈F0,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖)+
   ∑ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖:=by
   rw [←sg F (fun ρ=> |ρ.im-T| ≤1)]
   congr 2; ext ρ; simp [F1]
  rw [hsp]
  have hF0:∑ ρ∈F0,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
   10*C₀^2*(lg ((k:ℝ)+12))^2:=by
   calc ∑ ρ∈F0,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤∑ ρ∈F0,(Qa ρ:ℝ)*(5*C₀*lg ((k:ℝ)+12)):=ss fun ρ _=>by
         by_cases hm:Qa ρ=0
         ·simp [hm]
         ·have hzero:=(Qk ρ).mp (po hm)
          have hre:=Qo hRH hzero
          have hns:1/(4*C₀*lg ((k:ℝ)+12))≤‖s-ρ‖:=
           (hjN ρ hzero).trans ((by simp [s] : (s-ρ).im=T-ρ.im)▸ai _)
          have hvU:(3/2:ℝ)≤‖s₂-ρ‖:=by
           have hha:(s₂-ρ).re=3/2:=by simp [s₂,hre]; ring
           exact hha▸Complex.re_le_norm (s₂-ρ)
          rw [n0,nC]
          refine mf ((nb _ _).trans ?_) (ca _)
          have h1:‖(1:ℂ)/(s-ρ)‖≤4*C₀*lg ((k:ℝ)+12):=by
           rw [nm,norm_one]; simpa using od (by positivity) hns
          have h2:‖(1:ℂ)/(s₂-ρ)‖≤1:=by
           rw [nm,norm_one]; exact div_le_one_of_le₀ (by linarith) (by linarith)
          nlinarith
    _=(∑ ρ∈F0,(Qa ρ:ℝ))*(5*C₀*lg ((k:ℝ)+12)):=by rw [Finset.sum_mul]
    _≤(C₀*lg (|T| +10))*(5*C₀*lg ((k:ℝ)+12)):=by
         gcongr; exact hen T F0 fun ρ hρ=>(mm.mp hρ).2
    _≤(C₀*lg ((k:ℝ)+12))*(5*C₀*lg ((k:ℝ)+12)):=by
         rw [ab (by linarith)]
         refine ml (mf
          (ll (by linarith) (by linarith)) (by linarith)) (by positivity)
    _≤10*C₀^2*(lg ((k:ℝ)+12))^2:=by nlinarith [sq_nonneg (lg ((k:ℝ)+12))]
  have hF1:∑ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
   20*C₀*Cp*(lg ((k:ℝ)+12))^2:=by
   obtain ⟨N,hN⟩:∃ N:ℕ,∀ ρ∈F1,⌊|ρ.im-T|⌋₊<N:=by
    by_cases hne:F1.Nonempty
    ·exact ⟨F1.sup' hne (fun ρ=>⌊|ρ.im-T|⌋₊)+1,
      fun ρ hρ=>Nat.lt_succ_of_le (Finset.le_sup' (f:=fun ρ=>⌊|ρ.im-T|⌋₊) hρ)⟩
    ·rw [np] at hne; exact ⟨1,by simp [hne]⟩
   have haV:F1=(Finset.Ico 1 N).biUnion (fun m=>F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m)):=by
    ext ρ; simp only [Finset.mem_biUnion,Finset.mem_Ico,mm]
    exact ⟨fun h=>⟨⌊|ρ.im-T|⌋₊,⟨Nat.le_floor (by exact_mod_cast (mm.mp h).2.le),hN ρ h⟩,h,rfl⟩,
     fun ⟨_,_,h,_⟩=>h⟩
   have hbf:Set.PairwiseDisjoint (Finset.Ico 1 N:Set ℕ)
    (fun m=>F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m)):=fun m₁ _ m₂ _ hne=>by
    rw [Function.onFun,Finset.disjoint_left]
    intro ρ h1 h2; exact hne ((mm.mp h1).2.symm.trans (mm.mp h2).2)
   have hju:∀ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
    (5/2:ℝ)*(Qa ρ:ℝ)/(ρ.im-T)^2:=fun ρ hρ=>by
    have hgt:1< |ρ.im-T| :=(mm.mp hρ).2
    have hr8:s-ρ≠0:=fun h=>by
     have him:=cn Complex.im h; simp [s] at him
     have:ρ.im=T:=by linarith
     rw [this,sub_self,abs_zero] at hgt; linarith
    have hpb:s₂-ρ≠0:=fun h=>by
     have him:=cn Complex.im h; simp [s₂] at him
     have:ρ.im=T:=by linarith
     rw [this,sub_self,abs_zero] at hgt; linarith
    have haj:1/(s-ρ)-1/(s₂-ρ)=(2-(σ:ℂ))/((s-ρ)*(s₂-ρ)):=by
     field_simp [hr8,hpb]; dsimp [s,s₂]; ring
    rw [haj,n0,nm,n0,nC]
    have haI:‖(2:ℂ)-(σ:ℂ)‖≤5/2:=by
     rw [show (2:ℂ)-(σ:ℂ)=((2-σ:ℝ):ℂ) by push_cast; ring,
      na,nr,af (by linarith [hσ.2])]; linarith [hσ.1]
    have hd1: |ρ.im-T| ≤‖s-ρ‖:=by
     have:=ai (s-ρ); rw [show (s-ρ).im=-(ρ.im-T) by simp [s],abs_neg] at this; exact this
    have hd2: |ρ.im-T| ≤‖s₂-ρ‖:=by
     have:=ai (s₂-ρ); rw [show (s₂-ρ).im=-(ρ.im-T) by simp [s₂],abs_neg] at this; exact this
    have hah:(ρ.im-T)^2≤‖s-ρ‖*‖s₂-ρ‖:=by
     rw [←sq_abs,sq]; exact m2 hd1 hd2 (by linarith) (nn _)
    have hc5:0<(ρ.im-T)^2:=by rw [←sq_abs]; exact sq_pos_of_pos (by linarith)
    calc (Qa ρ:ℝ)*(‖(2:ℂ)-(σ:ℂ)‖/(‖s-ρ‖*‖s₂-ρ‖))≤(Qa ρ:ℝ)*((5/2:ℝ)/(ρ.im-T)^2):=by
          refine mf (div_le_div₀ (by norm_num) haI hc5 hah)
           (ca _)
     _=(5/2:ℝ)*(Qa ρ:ℝ)/(ρ.im-T)^2:=by ring
   have hkI:∀ m∈Finset.Ico 1 N,
    ∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),
     ‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
     20*C₀*lg ((k:ℝ)+12)*((m:ℝ)^(-(3/2:ℝ))):=fun m hm=>by
    have hm1:1≤ m:=(Finset.mem_Ico.mp hm).1
    have haQ:(0:ℝ)<(m:ℝ):=cp.mpr hm1
    have ho4:(1:ℝ)≤(m:ℝ):=by exact_mod_cast hm1
    let A:=F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m∧0≤ρ.im-T)
    let B:=F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m∧ρ.im-T<0)
    have hAB:F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m)=A∪B:=by
     ext ρ; simp only [A,B,Finset.mem_union,mm]
     exact ⟨fun ⟨h1,h2⟩=>by rcases le_or_gt 0 (ρ.im-T) with h | h<;>tauto,
      fun h=>by rcases h with ⟨h1,h2,_⟩ | ⟨h1,h2,_⟩<;>exact ⟨h1,h2⟩⟩
    have hmf:Disjoint A B:=Finset.disjoint_left.mpr fun ρ hA hB=>by
     linarith [(mm.mp hA).2.2,(mm.mp hB).2.2]
    have hA:=hen (T+(m:ℝ)+1/2) A fun ρ hρ=>by
     have ⟨hfl,hnn⟩:=(mm.mp hρ).2
     have h1:(m:ℝ)≤ρ.im-T:=by
      have:=fl (ao (ρ.im-T)); rwa [hfl,af hnn] at this
     have h2:ρ.im-T<(m:ℝ)+1:=by
      have:=la |ρ.im-T|; rwa [hfl,af hnn] at this
     exact al.mpr ⟨by linarith,by linarith⟩
    have hB:=hen (T-(m:ℝ)-1/2) B fun ρ hρ=>by
     have ⟨hfl,hbi⟩:=(mm.mp hρ).2
     have h1:(m:ℝ)≤-(ρ.im-T):=by
      have:=fl (ao (ρ.im-T)); rwa [hfl,abs_of_neg hbi] at this
     have h2:-(ρ.im-T)<(m:ℝ)+1:=by
      have:=la |ρ.im-T|; rwa [hfl,abs_of_neg hbi] at this
     exact al.mpr ⟨by linarith,by linarith⟩
    have hiH:lg ((k:ℝ)+(m:ℝ)+12)≤4*lg ((k:ℝ)+12)*(m:ℝ)^(1/2:ℝ):=by
     have h1:lg ((k:ℝ)+(m:ℝ)+12)≤lg ((k:ℝ)+12)+lg ((m:ℝ)+1):=by
      rw [←l5 (by linarith) (by linarith)]
      exact ll (by linarith) (by nlinarith)
     have h2:lg ((m:ℝ)+1)≤2*(m:ℝ)^(1/2:ℝ):=by
      have ha:=ll (by linarith) (by linarith : (m : ℝ)+1≤2*(m:ℝ))
      have hb:lg (2*(m:ℝ))=lg 2+2*lg ((m:ℝ)^(1/2:ℝ)):=by
       rw [l5 (by norm_num) haQ.ne',l6 haQ]; ring
      have hc:=lu (rf haQ (1/2))
      have hd:lg 2≤1:=by
       rw [l8 (by norm_num)]; linarith [en]
      linarith
     have hs1:(1:ℝ)≤(m:ℝ)^(1/2:ℝ):=Real.one_le_rpow ho4 (by norm_num)
     nlinarith
    have hue:∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),(Qa ρ:ℝ)≤
     8*C₀*lg ((k:ℝ)+12)*(m:ℝ)^(1/2:ℝ):=by
     rw [hAB,Finset.sum_union hmf]
     have h1: |T+(m:ℝ)+1/2| +10≤(k:ℝ)+(m:ℝ)+12:=by
      rw [ab (by linarith)]; linarith
     have h2: |T-(m:ℝ)-1/2| +10≤(k:ℝ)+(m:ℝ)+12:=by
      have: |T-(m:ℝ)-1/2| ≤T+(m:ℝ)+1/2:=by
       rw [al]; constructor<;>linarith
      linarith
     have hl1:=ll (by linarith [ao (T+(m:ℝ)+1/2)]) h1
     have hl2:=ll (by linarith [ao (T-(m:ℝ)-1/2)]) h2
     nlinarith
    calc ∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),
          ‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖
     ≤∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),(5/2:ℝ)*(Qa ρ:ℝ)/(m:ℝ)^2:=
          ss fun ρ hρ=>(hju ρ (mm.mp hρ).1).trans (by
           have hfl:⌊|ρ.im-T|⌋₊=m:=(mm.mp hρ).2
           have hsM:(m:ℝ)≤ |ρ.im-T| :=hfl▸fl (ao _)
           have hsq:(m:ℝ)^2≤(ρ.im-T)^2:=by
            rw [←sq_abs (ρ.im-T)]
            exact sq_le_sq' (by linarith) hsM
           exact d1 (by positivity) (by positivity) hsq)
     _=(5/2:ℝ)*(∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),(Qa ρ:ℝ))/(m:ℝ)^2:=by
          rw [Finset.mul_sum,Finset.sum_div]
     _≤(5/2:ℝ)*(8*C₀*lg ((k:ℝ)+12)*(m:ℝ)^(1/2:ℝ))/(m:ℝ)^2:=by
          gcongr
     _=20*C₀*lg ((k:ℝ)+12)*((m:ℝ)^(-(3/2:ℝ))):=by
          rw [show (m:ℝ)^2=(m:ℝ)^(2:ℝ) by norm_cast]
          have hpow:(m:ℝ)^(1/2:ℝ)/(m:ℝ)^(2:ℝ)=(m:ℝ)^(-(3/2:ℝ)):=by
           rw [←rb haQ]; norm_num
          rw [←hpow]; ring
   calc ∑ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖=∑ m∈Finset.Ico 1 N,∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),
         ‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖:=by
         conv_lhs=>rw [haV]
         exact Finset.sum_biUnion hbf
    _≤∑ m∈Finset.Ico 1 N,20*C₀*lg ((k:ℝ)+12)*((m:ℝ)^(-(3/2:ℝ))):=
         ss hkI
    _=20*C₀*lg ((k:ℝ)+12)*∑ m∈Finset.Ico 1 N,((m:ℝ)^(-(3/2:ℝ))):=by
         rw [Finset.mul_sum]
    _≤20*C₀*lg ((k:ℝ)+12)*Cp:=by
         refine mf (hqx.sum_le_tsum _ fun m _=>
          rp (ca m) _) (by positivity)
    _≤20*C₀*Cp*(lg ((k:ℝ)+12))^2:=by
         have hpf:lg ((k:ℝ)+12)≤(lg ((k:ℝ)+12))^2:=by nlinarith
         have hqr:0≤20*C₀*Cp:=by positivity
         calc 20*C₀*lg ((k:ℝ)+12)*Cp=20*C₀*Cp*lg ((k:ℝ)+12):=by ring
          _≤20*C₀*Cp*(lg ((k:ℝ)+12))^2:=
               mf hpf hqr
  linarith
 have hbX:Su (fun ρ:ℂ=>‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖):=
  summable_of_sum_le (fun _=>nn _) hdL
 have hqE:‖de xi s/xi s-de xi s₂/xi s₂‖≤
  (10*C₀^2+20*C₀*Cp)*(lg ((k:ℝ)+12))^2:=by
  rw [hkb]
  exact (nt hbX).trans (hbX.tsum_le_of_sum_le hdL)
 have hs0:s≠0:=fun h=>by have:=cn Complex.im h; simp [s] at this; linarith
 have hs1:s≠1:=fun h=>by have:=cn Complex.im h; simp [s] at this; linarith
 have htw:s₂≠0:=fun h=>by have:=cn Complex.im h; simp [s₂] at this; linarith
 have hto:s₂≠1:=fun h=>by have:=cn Complex.im h; simp [s₂] at this; linarith
 have hGs:∀ m:ℕ,s/2≠-(m:ℂ):=fun m h=>by
  have:=cn Complex.im h; simp [s] at this; linarith
 have htr:∀ m:ℕ,s₂/2≠-(m:ℂ):=fun m h=>by
  have:=cn Complex.im h; simp [s₂] at this; linarith
 have hkK:ri s≠0:=fun h=>by
  have hGR:Ga s≠0:=by
   rw [Gd]
   exact mn (cw.mpr (Oi (oR.mpr ps.ne')))
    (Complex.Gamma_ne_zero hGs)
  have:=Qu hs0 hs1 hGR
  rw [h,mul_zero] at this; exact hlU this
 have hcm:-de ri s/ri s=
  -(de xi s/xi s-de xi s₂/xi s₂)+(-de ri s₂/ri s₂)+
   (1/s+1/(s-1)-1/s₂-1/(s₂-1))+
   (dg (s/2)-dg (s₂/2))/2:=by
  have h1:=QT hs0 hs1 hGs hkK
  have h2:=QT htw hto htr (rZ (by simp [s₂]))
  rw [neg_div,neg_div]
  linear_combination h1-h2
 have hdb:∀ w:ℂ,w.im=T→‖(1:ℂ)/w‖≤1:=fun w hw=>by
  rw [nm,norm_one]
  exact div_le_one_of_le₀ (by have:=ai w; rw [hw,ab (by linarith)] at this; linarith) (nn _)
 have hv7:‖1/s+1/(s-1)-1/s₂-1/(s₂-1)‖≤4:=by
  have h1:=hdb s (by simp [s])
  have h2:=hdb (s-1) (by simp [s])
  have h3:=hdb s₂ (by simp [s₂])
  have h4:=hdb (s₂-1) (by simp [s₂])
  have ht1:=nb (1/s+1/(s-1)-1/s₂) (1/(s₂-1))
  have ht2:=nb (1/s+1/(s-1)) (1/s₂)
  have ht3:=nd (1/s) (1/(s-1))
  linarith
 have hsz:‖(dg (s/2)-dg (s₂/2))/2‖≤
  lg ((k:ℝ)+12)+10:=by
  have haH:dg (s/2)=dg (s/2+1)-(s/2)⁻¹:=by
   linear_combination -(Complex.digamma_apply_add_one (s/2) hGs)
  have huK:‖(s/2)⁻¹‖≤1:=by
   rw [norm_inv]
   exact inv_le_one_of_one_le₀ (by
    have:=ai (s/2)
    rw [show (s/2).im=T/2 by simp [s],ab (by linarith)] at this; linarith)
  have hv0:‖dg (s/2+1)‖≤lg (T/2+2)+9:=by
   have him: |(s/2+1).im| =T/2:=by
    rw [show (s/2+1).im=T/2 by simp [s],ab (by linarith)]
   have h:=Qah (w:=s/2+1) (by simp [s]; linarith [hσ.1])
    (by simp [s]; linarith [hσ.2])
   rwa [him] at h
  have hvn:‖dg (s₂/2)‖≤lg (T/2+2)+9:=by
   have him: |(s₂/2).im| =T/2:=by
    rw [show (s₂/2).im=T/2 by simp [s₂],ab (by linarith)]
   have h:=Qah (w:=s₂/2) (by simp [s₂]; norm_num) (by simp [s₂])
   rwa [him] at h
  have hvB:=ll (by linarith) (by linarith : T/2+2≤(k:ℝ)+12)
  rw [nm,Complex.norm_ofNat,haH]
  have ht:=(nb (dg (s/2+1)-(s/2)⁻¹) (dg (s₂/2))).trans
   (add_le_add_left (nb _ _) _)
  linarith
 have huL:=Qai (s:=s₂) (by simp [s₂]; norm_num)
 change ‖-de ri s/ri s‖≤_
 rw [hcm]
 have ht1:=nd (-(de xi s/xi s-de xi s₂/xi s₂)+
  (-de ri s₂/ri s₂)+(1/s+1/(s-1)-1/s₂-1/(s₂-1)))
  ((dg (s/2)-dg (s₂/2))/2)
 have ht2:=nd (-(de xi s/xi s-de xi s₂/xi s₂)+
  (-de ri s₂/ri s₂)) (1/s+1/(s-1)-1/s₂-1/(s₂-1))
 have ht3:=nd (-(de xi s/xi s-de xi s₂/xi s₂)) (-de ri s₂/ri s₂)
 rw [norm_neg] at ht3
 nlinarith [sq_nonneg (lg ((k:ℝ)+12))]
private noncomputable def Qr (f:ℂ→ℂ) (a b c d:ℝ):ℂ:=
 (∫ x:ℝ in a..b,f ((x:ℂ)+(c:ℂ)*I0))-
 (∫ x:ℝ in a..b,f ((x:ℂ)+(d:ℂ)*I0))+
 I0*(∫ y:ℝ in c..d,f ((b:ℂ)+(y:ℂ)*I0))-
 I0*(∫ y:ℝ in c..d,f ((a:ℂ)+(y:ℂ)*I0))
private lemma QaR {f:ℂ→ℂ} {a b c d:ℝ}
 (hf:Di ℂ f (uc a b×ℂ uc c d)):
 Qr f a b c d=0:=by
 have h:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
  ((a:ℂ)+(c:ℂ)*I0) ((b:ℂ)+(d:ℂ)*I0) (by simpa using hf)
 simpa [Qr,sm] using h
private lemma Qcm {a b c d:ℝ} {p:ℂ}
 (hre:p.re∈I2 a b) (him:p.im∈I2 c d):
 Qr (fun s:ℂ=>1/(s-p)) a b c d=2*p0*I0:=by
 let u₁:ℝ:=a-p.re
 let u₂:ℝ:=b-p.re
 let v₁:ℝ:=c-p.im
 let v₂:ℝ:=d-p.im
 have hu₁:u₁<0:=sub_neg.mpr hre.1
 have hu₂:0<u₂:=sub_pos.mpr hre.2
 have hv₁:v₁<0:=sub_neg.mpr him.1
 have hv₂:0<v₂:=sub_pos.mpr him.2
 have haH:Qr (fun s:ℂ=>1/(s-p)) a b c d=
  Qr (fun s:ℂ=>1/s) u₁ u₂ v₁ v₂:=by
  have hp:p=(p.re:ℂ)+(p.im:ℂ)*I0:=(Complex.re_add_im p).symm
  have h1:∀ (y:ℝ),∫ x:ℝ in a..b,(1:ℂ)/((x:ℂ)+(y:ℂ)*I0-p)=
   ∫ x:ℝ in u₁..u₂,(1:ℂ)/((x:ℂ)+((y-p.im:ℝ):ℂ)*I0):=fun y=>by
   rw [←intervalIntegral.integral_comp_sub_right
    (fun x:ℝ=>(1:ℂ)/((x:ℂ)+((y-p.im:ℝ):ℂ)*I0)) p.re]
   refine i0 fun x _=>?_
   congr 1; conv_lhs=>rw [hp]
   push_cast; ring
  have h2:∀ (x:ℝ),∫ y:ℝ in c..d,(1:ℂ)/((x:ℂ)+(y:ℂ)*I0-p)=
   ∫ y:ℝ in v₁..v₂,(1:ℂ)/(((x-p.re:ℝ):ℂ)+(y:ℂ)*I0):=fun x=>by
   rw [←intervalIntegral.integral_comp_sub_right
    (fun y:ℝ=>(1:ℂ)/(((x-p.re:ℝ):ℂ)+(y:ℂ)*I0)) p.im]
   refine i0 fun y _=>?_
   congr 1; conv_lhs=>rw [hp]
   push_cast; ring
  simp only [Qr,h1,h2]
  rfl
 rw [haH,Qr]
 have hji:∀ (v:ℝ),v≠0→
  ∫ x:ℝ in u₁..u₂,(1:ℂ)/((x:ℂ)+(v:ℂ)*I0)=
   l3 ((u₂:ℂ)+(v:ℂ)*I0)-l3 ((u₁:ℂ)+(v:ℂ)*I0):=by
  intro v hv
  refine il
   (f:=fun x:ℝ=>l3 ((x:ℂ)+(v:ℂ)*I0)) (fun x _=>?_) ?_
  ·have haL:Ha (fun t:ℝ=>(t:ℂ)+(v:ℂ)*I0) 1 x:=by
    simpa using Complex.ofRealCLM.hasDerivAt.add_const ((v:ℂ)*I0)
   have hbH:((x:ℂ)+(v:ℂ)*I0)∈Complex.slitPlane:=Or.inr (by simp [hv])
   have hag:=((Complex.hasDerivAt_log hbH).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x haL
   simpa [Function.comp_def,oe] using hag
  ·exact (Continuous.continuousOn (by
    refine ct.div (by fun_prop) fun x h=>hv ?_
    have:=cn Complex.im h; simp at this; exact this)).intervalIntegrable
 have hnW:I0*∫ y:ℝ in v₁..v₂,(1:ℂ)/((u₂:ℂ)+(y:ℂ)*I0)=
  l3 ((u₂:ℂ)+(v₂:ℂ)*I0)-l3 ((u₂:ℂ)+(v₁:ℂ)*I0):=by
  rw [←i1]
  refine il
   (f:=fun y:ℝ=>l3 ((u₂:ℂ)+(y:ℂ)*I0)) (fun y _=>?_) ?_
  ·have haL:Ha (fun t:ℝ=>(u₂:ℂ)+(t:ℂ)*I0) I0 y:=by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const I0).const_add (u₂:ℂ)
   have hbH:((u₂:ℂ)+(y:ℂ)*I0)∈Complex.slitPlane:=Oi (by simp [hu₂])
   have hag:=((Complex.hasDerivAt_log hbH).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y haL
   simpa [Function.comp_def,mul_one_div,mc] using hag
  ·exact (Continuous.continuousOn (ct.mul (ct.div (by fun_prop) fun y h=>by
    have:=cn r7 h; simp at this; linarith))).intervalIntegrable
 have hqF:I0*∫ y:ℝ in v₁..v₂,(1:ℂ)/((u₁:ℂ)+(y:ℂ)*I0)=
  l3 (-((u₁:ℂ)+(v₂:ℂ)*I0))-l3 (-((u₁:ℂ)+(v₁:ℂ)*I0)):=by
  rw [←i1]
  refine il
   (f:=fun y:ℝ=>l3 (-((u₁:ℂ)+(y:ℂ)*I0))) (fun y _=>?_) ?_
  ·have haL:Ha (fun t:ℝ=>-((u₁:ℂ)+(t:ℂ)*I0)) (-I0) y:=by
    simpa using ((Complex.ofRealCLM.hasDerivAt.mul_const I0).const_add (u₁:ℂ)).fun_neg
   have hbH:-((u₁:ℂ)+(y:ℂ)*I0)∈Complex.slitPlane:=Oi (by simp; linarith)
   have hag:=((Complex.hasDerivAt_log hbH).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y haL
   exact hag.congr_deriv (by
    change (-I0)•(-(↑u₁+↑y*I0))⁻¹=_
    rw [sm,inv_neg,neg_mul_neg,oe])
  ·exact (Continuous.continuousOn (ct.mul (ct.div (by fun_prop) fun y h=>by
    have:=cn r7 h; simp at this; linarith))).intervalIntegrable
 rw [hji v₁ hv₁.ne,hji v₂ hv₂.ne',hnW,hqF]
 have hf9:∀ w:ℂ,0<w.im→ l3 w-l3 (-w)=p0*I0:=by
  intro w hw
  rw [l3,l3,norm_neg,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]
  push_cast; ring
 have hf6:∀ w:ℂ,w.im<0→ l3 w-l3 (-w)=-(p0*I0):=by
  intro w hw
  rw [l3,l3,norm_neg,Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]
  push_cast; ring
 have h1:=hf9 ((u₁:ℂ)+(v₂:ℂ)*I0) (by simp [hv₂])
 have h2:=hf6 ((u₁:ℂ)+(v₁:ℂ)*I0) (by simp [hv₁])
 linear_combination h1-h2
private lemma QaC {f:ℂ→ℂ} {a b c d:ℝ}
 (hab:a<b) (hcd:c<d) (P:Finset ℂ) (res:ℂ→ℂ)
 (hP:∀ p∈P,p.re∈I2 a b∧p.im∈I2 c d)
 (haj:Di ℂ f ((I1 a b×ℂ I1 c d) \ (P:Set ℂ)))
 (hfB:∀ p∈P,∃ L:ℂ,Te (fun s:ℂ=>f s-res p/(s-p)) (𝓝[≠] p) (𝓝 L)):
 Qr f a b c d=2*p0*I0*∑ p∈P,res p:=by
 let g:ℂ→ℂ:=fun s=>f s-∑ p∈P,res p/(s-p)
 have hqp:∀ p∈P,∃ L:ℂ,Te g (𝓝[≠] p) (𝓝 L):=by
  intro p hp
  obtain ⟨L₀,hL₀⟩:=hfB p hp
  let other:ℂ→ℂ:=fun s=>∑ q∈P.erase p,res q/(s-q)
  have haq:ContinuousAt other p:=
   (DifferentiableAt.fun_sum fun q hq=>
    (dr _).div (di.sub_const q)
     (sb.mpr (Finset.ne_of_mem_erase hq).symm)).continuousAt
  refine ⟨L₀-other p,?_⟩
  refine (hL₀.sub (haq.tendsto.mono_left nh)).congr' ?_
  filter_upwards [sh] with s _
  dsimp only [g,other]
  rw [←Finset.add_sum_erase _ _ hp]
  ring
 let g_ext:ℂ→ℂ:=fun s=>if s∈P then limUnder (𝓝[≠] s) g else g s
 have hdh:Di ℂ g ((I1 a b×ℂ I1 c d) \ (P:Set ℂ)):=by
  refine haj.sub ?_
  refine DifferentiableOn.fun_sum fun p hp=>?_
  refine (differentiableOn_const _).div (dO.sub_const p) fun s hs h0=>?_
  exact hs.2 (m3.mpr (s3.mp h0▸hp))
 have hqD:Di ℂ g_ext (I1 a b×ℂ I1 c d):=by
  intro s hs
  by_cases hsP:s∈P
  ·obtain ⟨L,hL⟩:=hqp s hsP
   have hqI:IsOpen ((I2 a b×ℂ I2 c d) \ ((P.erase s:Finset ℂ):Set ℂ)):=
    (isOpen_Ioo.reProdIm isOpen_Ioo).sdiff (Finset.finite_toSet _).isClosed
   have hoY:s∈(I2 a b×ℂ I2 c d) \ ((P.erase s:Finset ℂ):Set ℂ):=
    ⟨hP s hsP,by simp⟩
   have hlJ:(I2 a b×ℂ I2 c d) \ ((P.erase s:Finset ℂ):Set ℂ)∈𝓝 s:=
    hqI.mem_nhds hoY
   have hf5:∀ᶠ u in 𝓝[≠] s,Df ℂ g_ext u:=by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hlJ] with u hu hne
    have hes:u∉P:=fun h=>hu.2 (m3.mpr (Finset.mem_erase.mpr ⟨hne,h⟩))
    have hiv:u∈(I2 a b×ℂ I2 c d) \ (P:Set ℂ):=⟨hu.1,hes⟩
    have hiZ:IsOpen ((I2 a b×ℂ I2 c d) \ (P:Set ℂ)):=
     (isOpen_Ioo.reProdIm isOpen_Ioo).sdiff (Finset.finite_toSet P).isClosed
    have hE:(I2 a b×ℂ I2 c d) \ (P:Set ℂ)⊆(I1 a b×ℂ I1 c d) \ (P:Set ℂ):=
     fun z hz=>⟨⟨Set.Ioo_subset_Icc_self hz.1.1,Set.Ioo_subset_Icc_self hz.1.2⟩,hz.2⟩
    have hgd:Df ℂ g u:=
     (hdh.mono hE).differentiableAt (hiZ.mem_nhds hiv)
    refine hgd.congr_of_eventuallyEq ?_
    filter_upwards [hiZ.mem_nhds hiv] with v hv
    simp [g_ext,show v∉P from hv.2]
   have hej:ContinuousAt g_ext s:=by
    rw [continuousAt_iff_punctured_nhds]
    have hco:g_ext s=L:=by simp [g_ext,hsP,hL.limUnder_eq]
    rw [hco]
    refine hL.congr' ?_
    filter_upwards [nh hlJ,sh] with u hu hne
    have hes:u∉P:=fun h=>hu.2 (m3.mpr (Finset.mem_erase.mpr ⟨hne,h⟩))
    simp [g_ext,hes]
   exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    hf5 hej).differentiableAt.differentiableWithinAt
  ·have hf1:IsOpen ((P:Set ℂ)ᶜ):=(Finset.finite_toSet P).isClosed.isOpen_compl
   have hdD:(P:Set ℂ)ᶜ∈𝓝 s:=hf1.mem_nhds hsP
   have hev:g_ext=ᶠ[𝓝 s] g:=by
    filter_upwards [hdD] with u hu
    simp [g_ext,show u∉P from hu]
   have hlG:DifferentiableWithinAt ℂ g (I1 a b×ℂ I1 c d) s:=
    (hdh s ⟨hs,hsP⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hdD)
   exact hlG.congr_of_eventuallyEq (nh hev) (by simp [g_ext,hsP])
 have hzero:Qr g_ext a b c d=0:=by
  refine QaR ?_
  rwa [uI hab.le,uI hcd.le]
 have hbs:∀ s:ℂ,(s.re=a∨s.re=b∨s.im=c∨s.im=d)→s∉P:=fun s hs hry=>by
  have ⟨hr,hi⟩:=hP s hry
  rcases hs with h | h | h | h<;>linarith [hr.1,hr.2,hi.1,hi.2]
 have hgm:Qr g a b c d=0:=by
  rw [←hzero]
  simp only [Qr]
  have h1:∀ y:ℝ,(y=c∨y=d)→
   ∫ x:ℝ in a..b,g ((x:ℂ)+(y:ℂ)*I0)=
    ∫ x:ℝ in a..b,g_ext ((x:ℂ)+(y:ℂ)*I0):=fun y hy=>
   i0 fun x _=>by
    have hnot:(x:ℂ)+(y:ℂ)*I0∉P:=hbs _ (by rcases hy with rfl | rfl<;>simp)
    simp [g_ext,hnot]
  have h2:∀ x:ℝ,(x=a∨x=b)→
   ∫ y:ℝ in c..d,g ((x:ℂ)+(y:ℂ)*I0)=
    ∫ y:ℝ in c..d,g_ext ((x:ℂ)+(y:ℂ)*I0):=fun x hx=>
   i0 fun y _=>by
    have hnot:(x:ℂ)+(y:ℂ)*I0∉P:=hbs _ (by rcases hx with rfl | rfl<;>simp)
    simp [g_ext,hnot]
  rw [h1 c (Oi rfl),h1 d (Or.inr rfl),h2 b (Or.inr rfl),h2 a (Oi rfl)]
 have hgr:Co f ((I1 a b×ℂ I1 c d) \ (P:Set ℂ)):=haj.continuousOn
 have hgu:∀ y:ℝ,(y=c∨y=d)→
  Co (fun x:ℝ=>f ((x:ℂ)+(y:ℂ)*I0)) (uc a b):=fun y hy=>by
  rw [uI hab.le]
  refine hgr.comp (by fun_prop) fun x hx=>⟨⟨by simpa using hx,?_⟩,
   hbs _ (by rcases hy with rfl | rfl<;>simp)⟩
  rcases hy with rfl | rfl<;>simp [hcd.le]
 have hgy:∀ x:ℝ,(x=a∨x=b)→
  Co (fun y:ℝ=>f ((x:ℂ)+(y:ℂ)*I0)) (uc c d):=fun x hx=>by
  rw [uI hcd.le]
  refine hgr.comp (by fun_prop) fun y hy=>⟨⟨?_,by simpa using hy⟩,
   hbs _ (by rcases hx with rfl | rfl<;>simp)⟩
  rcases hx with rfl | rfl<;>simp [hab.le]
 have heO:∀ p∈P,∀ y:ℝ,(y=c∨y=d)→
  Co (fun x:ℝ=>res p/(((x:ℂ)+(y:ℂ)*I0)-p)) (uc a b):=fun p hp y hy=>
  (ct.div (by fun_prop) fun x h=>by
   exact hbs _ (by rcases hy with rfl | rfl<;>simp) (s3.mp h▸hp)).continuousOn
 have heH:∀ p∈P,∀ x:ℝ,(x=a∨x=b)→
  Co (fun y:ℝ=>res p/(((x:ℂ)+(y:ℂ)*I0)-p)) (uc c d):=fun p hp x hx=>
  (ct.div (by fun_prop) fun y h=>by
   exact hbs _ (by rcases hx with rfl | rfl<;>simp) (s3.mp h▸hp)).continuousOn
 have haL:Qr g a b c d=
  Qr f a b c d-∑ p∈P,res p*Qr (fun s=>1/(s-p)) a b c d:=by
  have had:∀ (u v:ℝ) (γ:ℝ→ℂ),
   It (fun t=>f (γ t)) Me u v→
   (∀ p∈P,It (fun t=>res p/(γ t-p)) Me u v)→
   ∫ t:ℝ in u..v,g (γ t)=
    (∫ t:ℝ in u..v,f (γ t))-∑ p∈P,res p*∫ t:ℝ in u..v,(1:ℂ)/(γ t-p):=by
   intro u v γ hf_int hfh
   dsimp only [g]
   have hdk:It (fun t=>∑ p∈P,res p/(γ t-p)) Me u v:=
    ⟨(IntervalIntegrable.sum P hfh).1.congr_fun (fun _ _=>by simp) ma,
     (IntervalIntegrable.sum P hfh).2.congr_fun (fun _ _=>by simp) ma⟩
   rw [i6 hf_int hdk,intervalIntegral.integral_finsetSum hfh]
   congr 1; refine su rfl fun p _=>?_
   rw [←i1]; exact i0 fun _ _=>by ring
  have hb1:=had a b (fun x=>(x:ℂ)+(c:ℂ)*I0)
   (hgu c (Oi rfl)).intervalIntegrable (fun p hp=>(heO p hp c (Oi rfl)).intervalIntegrable)
  have hb2:=had a b (fun x=>(x:ℂ)+(d:ℂ)*I0)
   (hgu d (Or.inr rfl)).intervalIntegrable (fun p hp=>(heO p hp d (Or.inr rfl)).intervalIntegrable)
  have hv1:=had c d (fun y=>(b:ℂ)+(y:ℂ)*I0)
   (hgy b (Or.inr rfl)).intervalIntegrable (fun p hp=>(heH p hp b (Or.inr rfl)).intervalIntegrable)
  have hv2:=had c d (fun y=>(a:ℂ)+(y:ℂ)*I0)
   (hgy a (Oi rfl)).intervalIntegrable (fun p hp=>(heH p hp a (Oi rfl)).intervalIntegrable)
  have hjq:∑ p∈P,res p*Qr (fun s=>1/(s-p)) a b c d=
   (∑ p∈P,res p*∫ x:ℝ in a..b,(1:ℂ)/((x:ℂ)+(c:ℂ)*I0-p))-
   (∑ p∈P,res p*∫ x:ℝ in a..b,(1:ℂ)/((x:ℂ)+(d:ℂ)*I0-p))+
   I0*(∑ p∈P,res p*∫ y:ℝ in c..d,(1:ℂ)/((b:ℂ)+(y:ℂ)*I0-p))-
   I0*(∑ p∈P,res p*∫ y:ℝ in c..d,(1:ℂ)/((a:ℂ)+(y:ℂ)*I0-p)):=by
   simp only [Qr,mul_sub,mul_add,s8,sj,Finset.mul_sum]
   congr 1; congr 1
   ·congr 1; funext p; ring
   ·exact su rfl fun _ _=>by ring
  rw [hjq]
  simp only [Qr,hb1,hb2,hv1,hv2]
  ring
 rw [haL,s3] at hgm
 rw [hgm,Finset.mul_sum]
 refine su rfl fun p hp=>?_
 rw [Qcm (hP p hp).1 (hP p hp).2,mc]
private lemma QZ {α:ℝ} (hα:0<α):
 Ie (fun t:ℝ=>(1:ℝ)/(α^2+t^2))∧
  ∫ t:ℝ,(1:ℝ)/(α^2+t^2)=p0/α:=by
 have hint:Ie (fun t:ℝ=>(1:ℝ)/(α^2+t^2)):=by
  have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hα.ne')
  exact (h.const_mul (α^2)⁻¹).congr (Fi fun t=>by field_simp [hα.ne'])
 refine ⟨hint,?_⟩
 have hcomp:=Measure.integral_comp_mul_left (fun u:ℝ=>(1+u^2)⁻¹) α⁻¹
 rw [inv_inv,ab hα,integral_univ_inv_one_add_sq,sm] at hcomp
 have heq:(fun t:ℝ=>(1:ℝ)/(α^2+t^2))=fun t:ℝ=>(α^2)⁻¹*(1+(α⁻¹*t)^2)⁻¹:=by
  ext t; field_simp [hα.ne']
 rw [heq,ig,hcomp]
 field_simp [hα.ne']
private lemma Qcf {y:ℝ} (hy:0<y):
 (1/(2*p0:ℂ))*
  ∫ t:ℝ,(y:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
   (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))=
  ((max (y-1) 0:ℝ):ℂ):=by
 let φ:ℂ→ℂ:=fun s=>(y:ℂ)^(s+1)/(s*(s+1))
 have hφ_int:∀ σ:ℝ,σ≠0→σ≠-1→
  Ie (fun t:ℝ=>φ ((σ:ℂ)+(t:ℂ)*I0))∧
  ‖∫ t:ℝ,φ ((σ:ℂ)+(t:ℂ)*I0)‖≤
   y^(σ+1)*p0/min |σ| |σ+1| :=fun σ hσ0 hσ1=>by
  let α:ℝ:=min |σ| |σ+1|
  have hα:0<α:=lt_min (abs_pos.mpr hσ0) (abs_pos.mpr (by intro h; apply hσ1; linarith))
  have hb6:∀ t:ℝ,‖φ ((σ:ℂ)+(t:ℂ)*I0)‖≤y^(σ+1)*(1/(α^2+t^2)):=fun t=>by
   dsimp only [φ]
   rw [nm,n0,nc hy]
   have hre:((σ:ℂ)+(t:ℂ)*I0+1).re=σ+1:=by simp
   rw [hre,mul_one_div]
   refine d1 (rp hy.le _) (by positivity) ?_
   have h1:α^2+t^2≤‖(σ:ℂ)+(t:ℂ)*I0‖^2:=by
    rw [←nS,nq]
    have hr:((σ:ℂ)+(t:ℂ)*I0).re=σ:=by simp
    have hi:((σ:ℂ)+(t:ℂ)*I0).im=t:=by simp
    rw [hr,hi]
    have:α^2≤σ^2:=by
     rw [←sq_abs σ]; exact sq_le_sq' (by linarith [ao σ]) (min_le_left _ _)
    nlinarith
   have h2:α^2+t^2≤‖(σ:ℂ)+(t:ℂ)*I0+1‖^2:=by
    rw [←nS,nq]
    have hr:((σ:ℂ)+(t:ℂ)*I0+1).re=σ+1:=by simp
    have hi:((σ:ℂ)+(t:ℂ)*I0+1).im=t:=by simp
    rw [hr,hi]
    have:α^2≤(σ+1)^2:=by
     rw [←sq_abs (σ+1)]; exact sq_le_sq' (by linarith [ao (σ+1)]) (min_le_right _ _)
    nlinarith
   have hsq:(α^2+t^2)^2≤
    (‖(σ:ℂ)+(t:ℂ)*I0‖*‖(σ:ℂ)+(t:ℂ)*I0+1‖)^2:=by
    rw [sq,mul_pow]; exact m2 h1 h2 (by positivity) (sq_nonneg _)
   exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have haq:Cn (fun t:ℝ=>φ ((σ:ℂ)+(t:ℂ)*I0)):=by
   refine Continuous.div (ct.cpow (by fun_prop) fun _=>Oi (by simp [hy]))
    (by fun_prop) fun t h=>?_
   rcases mul_eq_zero.mp h with h1 | h2
   ·have:=cn r7 h1; simp at this; exact hσ0 this
   ·have:=cn r7 h2; simp at this; exact hσ1 (by linarith)
  have haP:=(QZ hα).1.const_mul (y^(σ+1))
  have hint_φ:Ie (fun t:ℝ=>φ ((σ:ℂ)+(t:ℂ)*I0)):=
   haP.mono' haq.aestronglyMeasurable (Fi hb6)
  refine ⟨hint_φ,?_⟩
  calc ‖∫ t:ℝ,φ ((σ:ℂ)+(t:ℂ)*I0)‖≤∫ t:ℝ,‖φ ((σ:ℂ)+(t:ℂ)*I0)‖:=ni _
   _≤∫ t:ℝ,y^(σ+1)*(1/(α^2+t^2)):=
        integral_mono hint_φ.norm haP hb6
   _=y^(σ+1)*p0/α:=by
        rw [ig,(QZ hα).2,mul_div_assoc]
 have hfY:∀ (a b:ℝ),a<b→
  Te (fun T:ℝ=>
   (∫ x:ℝ in a..b,φ ((x:ℂ)+((-T:ℝ):ℂ)*I0))-
   (∫ x:ℝ in a..b,φ ((x:ℂ)+(T:ℂ)*I0))) aT (𝓝 0):=fun a b hab=>by
  let M:ℝ:=max (y^(a+1)) (y^(b+1))
  have hd7:∀ (s:ℝ), |s| =1→Te (fun T:ℝ=>
   ∫ x:ℝ in a..b,φ ((x:ℂ)+((s*T:ℝ):ℂ)*I0)) aT (𝓝 0):=fun s hs=>by
   rw [tz]
   refine s6 (a:=fun T:ℝ=>M*(b-a)/T^2) ?_ ?_
   ·filter_upwards [ee (1:ℝ)] with T hT
    rw [nf (nn _)]
    have hbound:∀ x∈Set.uIoc a b,‖φ ((x:ℂ)+((s*T:ℝ):ℂ)*I0)‖≤M/T^2:=by
     intro x hx
     rw [uo hab.le] at hx
     dsimp only [φ]
     rw [nm,n0,nc hy]
     have hre:((x:ℂ)+((s*T:ℝ):ℂ)*I0+1).re=x+1:=by simp
     rw [hre]
     have heT:y^(x+1)≤M:=by
      by_cases hy1:1≤y
      ·exact (rl hy1 (by linarith [hx.2])).trans (le_max_right _ _)
      ·exact (Real.rpow_le_rpow_of_exponent_ge hy (le_of_not_ge hy1) (by linarith [hx.1])).trans (le_max_left _ _)
     have hd1:T≤‖(x:ℂ)+((s*T:ℝ):ℂ)*I0‖:=by
      have:=ai ((x:ℂ)+((s*T:ℝ):ℂ)*I0)
      simp only [Complex.add_im,o2,Complex.mul_im,Complex.I_re,mul_zero,
       oa,Complex.I_im,m0,add_zero,ze,au,hs,om,
       ab (by linarith : 0<T)] at this
      exact this
     have hd2:T≤‖(x:ℂ)+((s*T:ℝ):ℂ)*I0+1‖:=by
      have:=ai ((x:ℂ)+((s*T:ℝ):ℂ)*I0+1)
      simp only [Complex.add_im,o2,Complex.mul_im,Complex.I_re,mul_zero,
       oa,Complex.I_im,m0,add_zero,ze,Complex.one_im,
       au,hs,om,ab (by linarith : 0<T)] at this
      exact this
     have hah:T^2≤‖(x:ℂ)+((s*T:ℝ):ℂ)*I0‖*
      ‖(x:ℂ)+((s*T:ℝ):ℂ)*I0+1‖:=by
      rw [sq]; exact m2 hd1 hd2 (by linarith) (nn _)
     exact div_le_div₀ (by positivity) heT (by positivity) hah
    have hni:=n5 hbound
    rw [ab (sub_pos.mpr hab)] at hni
    refine hni.trans (le_of_eq (by ring))
   ·have hay:Te (fun T:ℝ=>(T:ℝ)^2) aT aT:=
     tendsto_pow_atTop (by norm_num)
    simpa using te.div_atTop hay
  have hm1:=hd7 (-1) (by norm_num)
  have hp1:=hd7 1 (by norm_num)
  simpa [neg_one_mul,om] using hm1.sub hp1
 have heJ:∀ (a b:ℝ) (hab:a<b) (ha0:a≠0) (ha1:a≠-1) (hb0:b≠0) (hb1:b≠-1)
  (P:Finset ℂ) (res:ℂ→ℂ),
  (∀ p∈P,p.re∈I2 a b∧p.im=0)→
  (∀ s∈(I1 a b×ℂ Set.univ) \ (P:Set ℂ),Df ℂ φ s)→
  (∀ p∈P,∃ L:ℂ,Te (fun s=>φ s-res p/(s-p)) (𝓝[≠] p) (𝓝 L))→
  (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((b:ℂ)+(t:ℂ)*I0))-
  (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((a:ℂ)+(t:ℂ)*I0))=
   ∑ p∈P,res p:=by
  intro a b hab ha0 ha1 hb0 hb1 P res hP haj hfB
  have hrJ:∀ T:ℝ,1≤T→
   Qr φ a b (-T) T=2*p0*I0*∑ p∈P,res p:=fun T hT=>
   QaC hab (by linarith) P res
    (fun p hp=>⟨(hP p hp).1,by rw [(hP p hp).2]; exact ⟨by linarith,by linarith⟩⟩)
    (fun s hs=>(haj s ⟨⟨hs.1.1,trivial⟩,hs.2⟩).differentiableWithinAt) hfB
  have hqt:Te (fun T:ℝ=>∫ t:ℝ in (-T)..T,φ ((b:ℂ)+(t:ℂ)*I0))
   aT (𝓝 (∫ t:ℝ,φ ((b:ℂ)+(t:ℂ)*I0))):=
   intervalIntegral_tendsto_integral (hφ_int b hb0 hb1).1 tendsto_neg_atTop_atBot tendsto_id
  have hpC:Te (fun T:ℝ=>∫ t:ℝ in (-T)..T,φ ((a:ℂ)+(t:ℂ)*I0))
   aT (𝓝 (∫ t:ℝ,φ ((a:ℂ)+(t:ℂ)*I0))):=
   intervalIntegral_tendsto_integral (hφ_int a ha0 ha1).1 tendsto_neg_atTop_atBot tendsto_id
  have hh9:Te (fun T:ℝ=>Qr φ a b (-T) T) aT
   (𝓝 (I0*(∫ t:ℝ,φ ((b:ℂ)+(t:ℂ)*I0))-
    I0*(∫ t:ℝ,φ ((a:ℂ)+(t:ℂ)*I0)))):=by
   have h1:=((hfY a b hab).add ((te (x:=I0)).mul hqt)).sub
    ((te (x:=I0)).mul hpC)
   simpa [Qr] using h1
  have hg4:Te (fun T:ℝ=>Qr φ a b (-T) T) aT
   (𝓝 (2*p0*I0*∑ p∈P,res p)):=
   te.congr' (by filter_upwards [ee (1 : ℝ)] with T hT; exact (hrJ T hT).symm)
  have heq:=td hh9 hg4
  have hkq:(2*p0*I0:ℂ)≠0:=by
   exact mn (mn two_ne_zero (oR.mpr ps.ne')) Complex.I_ne_zero
  have hpi:(2*p0:ℂ)≠0:=mn two_ne_zero (oR.mpr ps.ne')
  have hdi:∀ A B:ℂ,(1/(2*p0:ℂ))*A-(1/(2*p0:ℂ))*B=
   (I0*A-I0*B)/(2*p0*I0):=fun A B=>by
   field_simp [hpi,Complex.I_ne_zero]
  rw [hdi,heq,m7 _ hkq]
 have hφ_diff:∀ s:ℂ,s≠0→s≠-1→Df ℂ φ s:=fun s hs0 hs1=>
  ((dr _).cpow (di.add_const 1) (Oi (by simp [hy]))).div
   (di.mul (di.add_const 1))
   (mn hs0 (by intro h; apply hs1; linear_combination h))
 have hmi:(1/(2*p0:ℂ))*
  ∫ t:ℝ,(y:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
   (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))=
  (1/(2*p0:ℂ))*∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0):=by
  congr 1; refine integral_congr_ae (Fi fun t=>?_)
  dsimp only [φ]; congr 1
  ·congr 1; ring
  ·ring
 rw [hmi]
 by_cases hy1:y≤1
 ·rw [max_eq_right (by linarith),Complex.ofReal_zero]
  have hR:∀ R:ℝ,3≤R→
   (1/(2*p0:ℂ))*∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0)=
    (1/(2*p0:ℂ))*∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*I0):=fun R hR=>by
   have h:=heJ 2 R (by linarith) (by norm_num) (by norm_num) (by linarith) (by linarith) ∅ 0
    (by simp)
    (fun s hs=>hφ_diff s (fun h=>by have:=hs.1.1.1; rw [h] at this; norm_num at this)
     (fun h=>by have:=hs.1.1.1; rw [h] at this; norm_num at this))
    (by simp)
   have h0:(1/(2*p0:ℂ))*(∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*I0))-
    (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))=0:=by simpa using h
   exact (s3.mp h0).symm
  have hbF:Te (fun R:ℝ=>(1/(2*p0:ℂ))*∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*I0))
   aT (𝓝 0):=by
   rw [tz]
   refine s6 (a:=fun R:ℝ=>1/(2*R)) ?_ ?_
   ·filter_upwards [ee (3:ℝ)] with R hR
    rw [nf (nn _),n0,nm,norm_one,
     show ‖(2*p0:ℂ)‖=2*p0 by
      rw [←oN,←ou,na,nr,
       ab (by positivity)]]
    have hb:=(hφ_int R (by linarith) (by linarith)).2
    have hcy:min |R| |R+1| =R:=by
     rw [ab (by linarith),ab (by linarith),min_eq_left (by linarith)]
    rw [hcy] at hb
    have heT:y^(R+1)≤1:=Real.rpow_le_one hy.le hy1 (by linarith)
    calc 1/(2*p0)*‖∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*I0)‖≤1/(2*p0)*(y^(R+1)*p0/R):=by gcongr
     _≤1/(2*p0)*(1*p0/R):=by gcongr
     _=1/(2*R):=by field_simp [ps.ne']
   ·simpa using (te (x:=(1:ℝ))).div_atTop
     (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ)<2) tendsto_id)
  exact td (te.congr' (by filter_upwards [ee (3 : ℝ)] with R hR3; exact hR R hR3)) hbF
 ·push Not at hy1
  rw [max_eq_left (by linarith)]
  let P:Finset ℂ:={0,-1}
  let res:ℂ→ℂ:=fun p=>if p=0 then (y:ℂ) else -1
  have hli:∑ p∈P,res p=((y-1:ℝ):ℂ):=by
   have hne:(0:ℂ)≠-1:=by norm_num
   simp [P,res,Finset.sum_pair hne,sub_eq_add_neg]
  have hR:∀ R:ℝ,3≤R→
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))-
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0))=
    ((y-1:ℝ):ℂ):=fun R hR=>by
   rw [←hli]
   refine heJ (-R) 2 (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) P res
    (fun p hp=>by
     rcases mi.mp hp with rfl | hp'
     ·exact ⟨⟨by simp; linarith,by simp⟩,by simp⟩
     ·rcases Finset.mem_singleton.mp hp' with rfl
      exact ⟨⟨by simp; linarith,by norm_num⟩,by simp⟩)
    (fun s hs=>hφ_diff s (fun h=>hs.2 (by simp [P,h])) (fun h=>hs.2 (by simp [P,h])))
    (fun p hp=>?_)
   rcases mi.mp hp with rfl | hp'
   ·
    let ψ:ℂ→ℂ:=fun s=>(y:ℂ)^(s+1)/(s+1)
    have hd:Df ℂ ψ 0:=
     ((dr _).cpow (di.add_const 1) (Oi (by simp [hy]))).div
      (di.add_const 1) (by norm_num)
    refine ⟨de ψ 0,?_⟩
    have hfb:=hd.hasDerivAt.tendsto_slope_zero
    refine hfb.congr' ?_
    filter_upwards [sh] with s hs
    have hs0:s≠0:=hs
    have hψ0:ψ 0=(y:ℂ):=by simp [ψ]
    simp only [res,↓reduceIte,φ,ψ,sm,hψ0,ze]
    field_simp [hs0]; ring
   ·rw [Finset.mem_singleton.mp hp']
    let ψ:ℂ→ℂ:=fun s=>(y:ℂ)^(s+1)/s
    have hd:Df ℂ ψ (-1):=
     ((dr _).cpow (di.add_const 1) (Oi (by simp [hy]))).div
      di (by norm_num)
    refine ⟨de ψ (-1),?_⟩
    have hfb:=ak.mp hd.hasDerivAt
    refine hfb.congr' ?_
    filter_upwards [sh] with s hs
    have hs1:s-(-1)≠0:=sb.mpr hs
    have hψ1:ψ (-1)=-1:=by simp [ψ]
    simp only [res,(by norm_num : (-1 : ℂ)≠0),↓reduceIte,φ,ψ,slope_def_field,hψ1]
    have heh:s+1≠0:=by simpa [sub_neg_eq_add] using hs1
    field_simp [hs1,heh]
    ring
  have hbF:Te (fun R:ℝ=>
   (1/(2*p0:ℂ))*∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0)) aT (𝓝 0):=by
   rw [tz]
   refine s6 (a:=fun R:ℝ=>1/(2*(R-1))) ?_ ?_
   ·filter_upwards [ee (3:ℝ)] with R hR
    rw [nf (nn _),n0,nm,norm_one,
     show ‖(2*p0:ℂ)‖=2*p0 by
      rw [←oN,←ou,na,nr,
       ab (by positivity)]]
    have hb:=(hφ_int (-R) (by linarith) (by linarith)).2
    have hcy:min |-R| |-R+1| =R-1:=by
     rw [abs_neg,ab (by linarith),abs_of_neg (by linarith),min_eq_right (by linarith)]
     ring
    rw [hcy] at hb
    have heT:y^(-R+1)≤1:=r9 hy1.le (by linarith)
    calc 1/(2*p0)*‖∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0)‖≤1/(2*p0)*(y^(-R+1)*p0/(R-1)):=by gcongr
     _≤1/(2*p0)*(1*p0/(R-1)):=
          mf (dd (ml heT ps.le) (by linarith)) (by positivity)
     _=1/(2*(R-1)):=by field_simp [ps.ne']
   ·have hay:Te (fun R:ℝ=>2*(R-1)) aT aT:=
     Tendsto.const_mul_atTop (by norm_num : (0 : ℝ)<2) (tendsto_id.atTop_add te)
    simpa using (te (x:=(1:ℝ))).div_atTop hay
  have hjE:Te (fun R:ℝ=>
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))-
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0)))
   aT (𝓝 ((1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))-0)):=
   (te (x:=(1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0)))).sub hbF
  have hop:Te (fun R:ℝ=>
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))-
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0)))
   aT (𝓝 ((y-1:ℝ):ℂ)):=
   te.congr' (by filter_upwards [ee (3 : ℝ)] with R hR3; exact (hR R hR3).symm)
  simpa using td hjE hop
private lemma Qdb {x:ℝ} (hx:0≤x):
 Qp x=∑ n∈Ic 1 ⌊x⌋₊,Λ n*(x-(n:ℝ)):=by
 have hmI:∀ u∈I1 (0:ℝ) x,
  Qb u=∑ n∈Ic 1 ⌊x⌋₊,(if (n:ℝ)≤u then Λ n else 0):=fun u hu=>by
  unfold Qb
  have hE:Ic 1 ⌊u⌋₊⊆Ic 1 ⌊x⌋₊:=
   Ib (fo hu.2)
  rw [←s5 hE]
  ·refine su rfl fun n hn=>?_
   rw [if_pos ((Nat.le_floor_iff hu.1).mp (mI.mp hn).2)]
  ·intro n hn hnot
   rw [mI] at hn hnot
   have hgt:¬(n:ℝ)≤u:=fun h=>hnot ⟨hn.1,(Nat.le_floor_iff hu.1).mpr h⟩
   rw [ie hgt]
 have hdv:∀ n∈Ic 1 ⌊x⌋₊,
  It (fun u:ℝ=>if (n:ℝ)≤u then Λ n else 0) Me 0 x:=fun n _=>by
  rw [i8 hx]
  have har:MeasurableSet {u:ℝ | (n:ℝ)≤u}:=measurableSet_Ici
  have hbr:(fun u:ℝ=>if (n:ℝ)≤u then Λ n else 0)=
   {u:ℝ | (n:ℝ)≤u}.indicator (fun _=>Λ n):=by ext u; simp [ia]
  rw [hbr]
  exact (integrableOn_const (by simp)).indicator har
 have hkT:∀ n∈Ic 1 ⌊x⌋₊,
  ∫ u:ℝ in (0:ℝ)..x,(if (n:ℝ)≤u then Λ n else 0)=Λ n*(x-(n:ℝ)):=fun n hn=>by
  have hh5:(n:ℝ)≤x:=(Nat.le_floor_iff hx).mp (mI.mp hn).2
  have hhM:(0:ℝ)≤(n:ℝ):=ca n
  rw [←ij
   ((hdv n hn).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hhM hh5)))
   ((hdv n hn).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hhM hh5)))]
  have h1:∫ u:ℝ in (0:ℝ)..(n:ℝ),(if (n:ℝ)≤u then Λ n else 0)=0:=by
   rw [i2 hhM,integral_Ioc_eq_integral_Ioo]
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>ie (not_le_of_gt hu.2)
  have h2:∫ u:ℝ in (n:ℝ)..x,(if (n:ℝ)≤u then Λ n else 0)=Λ n*(x-(n:ℝ)):=by
   rw [i0 fun u hu=>
    if_pos (by rw [uI hh5] at hu; exact hu.1),
    i4,sm,mc]
  rw [h1,ze,h2]
 unfold Qp
 rw [i0 fun u hu=>hmI u (by rwa [uI hx] at hu),
  intervalIntegral.integral_finsetSum hdv]
 exact su rfl hkT
private lemma QcN {x:ℝ} (hx:1≤x):
 (Qp x:ℂ)=
  (1/(2*p0:ℂ))*
   ∫ t:ℝ,(-de ri ((2:ℂ)+(t:ℂ)*I0)/
    ri ((2:ℂ)+(t:ℂ)*I0))*
    (x:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
    (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0)):=by
 have hx0:0<x:=by linarith
 let K:ℝ→ℂ:=fun t=>(x:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
  (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))
 let F:ℕ→ℝ→ℂ:=fun n t=>LS (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*I0) n*K t
 have hgG:∀ t:ℝ,‖K t‖≤x^3*(1/(4+t^2)):=fun t=>by
  dsimp only [K]
  rw [nm,n0,nc hx0]
  have hre:((3:ℂ)+(t:ℂ)*I0).re=3:=by simp
  rw [hre,Real.rpow_ofNat,mul_one_div]
  refine d1 (by positivity) (by positivity) ?_
  have h1:4+t^2≤‖(2:ℂ)+(t:ℂ)*I0‖^2:=by
   rw [←nS,nq]; simp; nlinarith
  have h2:4+t^2≤‖(3:ℂ)+(t:ℂ)*I0‖^2:=by
   rw [←nS,nq]; simp; nlinarith
  have hsq:(4+t^2)^2≤
   (‖(2:ℂ)+(t:ℂ)*I0‖*‖(3:ℂ)+(t:ℂ)*I0‖)^2:=by
   rw [sq,mul_pow]; exact m2 h1 h2 (by positivity) (sq_nonneg _)
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
 have hfd:∀ n:ℕ,Ie (F n):=fun n=>by
  have haq:Cn (F n):=by
   by_cases hn:n=0
   ·subst hn; simp [F,LS]; exact ct
   ·have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
    have h1:Cn (fun t:ℝ=>LS (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*I0) n):=by
     simp only [LS,hn,↓reduceIte]
     exact ct.div (ct.cpow (by fun_prop) fun _=>Oi (by simp [hX]))
      fun t=>cw.mpr (Oi (Nat.cast_ne_zero.mpr hn))
    have h2:Cn K:=by
     refine Continuous.div (ct.cpow (by fun_prop) fun _=>Oi (by simp [hx0]))
      (by fun_prop) fun t h=>?_
     rcases mul_eq_zero.mp h with ha | hb
     ·have:=cn r7 ha; simp at this
     ·have:=cn r7 hb; simp at this
    exact h1.mul h2
  have hbound:∀ t:ℝ,‖F n t‖≤(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=fun t=>by
   dsimp only [F]
   rw [n0]
   by_cases hn:n=0
   ·subst hn; simp [LS]
   ·have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
    have htn:‖LS (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*I0) n‖=Λ n/(n:ℝ)^2:=by
     simp only [LS,hn,↓reduceIte,nm,na,nr,
      af vo,
      ←ot,nc hX]
     simp
    rw [htn]
    calc (Λ n/(n:ℝ)^2)*‖K t‖≤(Λ n/(n:ℝ)^2)*(x^3*(1/(4+t^2))):=
          mf (hgG t) (by positivity)
     _=(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=by ring
  exact ((QZ (by norm_num : (0 : ℝ)<2)).1.congr
   (Fi fun t=>by norm_num)).const_mul _ |>.mono'
   haq.aestronglyMeasurable (Fi hbound)
 have hdk:Su (fun n:ℕ=>∫ t:ℝ,‖F n t‖):=by
  have hΛ_sum:Su (fun n:ℕ=>Λ n/(n:ℝ)^2):=by
   have h:=(ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=2) (by norm_num)).norm
   refine h.congr fun n=>?_
   by_cases hn:n=0
   ·subst hn; simp [LS]
   ·simp only [LS,hn,↓reduceIte,nm,na,nr,
     af vo]
    rw [←ot,nc (cp.mpr (po hn))]
    simp
  refine (hΛ_sum.mul_right (x^3*(p0/2))).of_nonneg_of_le
   (fun n=>integral_nonneg fun _=>nn _) fun n=>?_
  have hhI:Ie (fun t:ℝ=>(1:ℝ)/(4+t^2)):=
   (QZ (by norm_num : (0 : ℝ)<2)).1.congr (Fi fun t=>by norm_num)
  have hrn:∫ t:ℝ,(1:ℝ)/(4+t^2)=p0/2:=by
   simpa [show (2:ℝ)^2=4 by norm_num] using (QZ (by norm_num : (0 : ℝ)<2)).2
  have hbound:∀ t:ℝ,‖F n t‖≤(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=fun t=>by
   dsimp only [F]; rw [n0]
   by_cases hn:n=0
   ·subst hn; simp [LS]
   ·have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
    have htn:‖LS (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*I0) n‖=Λ n/(n:ℝ)^2:=by
     simp only [LS,hn,↓reduceIte,nm,na,nr,
      af vo,
      ←ot,nc hX]; simp
    rw [htn]
    calc (Λ n/(n:ℝ)^2)*‖K t‖≤(Λ n/(n:ℝ)^2)*(x^3*(1/(4+t^2))):=
          mf (hgG t) (by positivity)
     _=(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=by ring
  calc ∫ t:ℝ,‖F n t‖≤∫ t:ℝ,(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=
        integral_mono (hfd n).norm (hhI.const_mul _) hbound
   _=Λ n/(n:ℝ)^2*(x^3*(p0/2)):=by rw [ig,hrn]; ring
 have htk:=MeasureTheory.integral_tsum (fun n=>(hfd n).aestronglyMeasurable)
  (by
   have hbM:∑' n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ<⊤:=by
    have hct:∀ n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ=o0 (∫ t:ℝ,‖F n t‖):=fun n=>
     (ofReal_integral_norm_eq_lintegral_enorm (hfd n)).symm
    simp_rw [hct,←ENNReal.ofReal_tsum_of_nonneg (fun _=>integral_nonneg fun _=>nn _) hdk]
    exact ENNReal.ofReal_lt_top
   exact hbM.ne)
 have hj9:∀ t:ℝ,∑' n:ℕ,F n t=
  (-de ri ((2:ℂ)+(t:ℂ)*I0)/
   ri ((2:ℂ)+(t:ℂ)*I0))*K t:=fun t=>by
  dsimp only [F]
  rw [tsum_mul_right,←LSeries,Lr (by simp)]
 have hir:∀ n:ℕ,
  (1/(2*p0:ℂ))*∫ t:ℝ,F n t=
   if 1≤n∧n≤⌊x⌋₊ then ((Λ n*(x-(n:ℝ)):ℝ):ℂ) else 0:=fun n=>by
  by_cases hn:n=0
  ·subst hn; simp [F,LS]
  ·have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
   have hFn:∀ t:ℝ,F n t=((Λ n*(n:ℝ):ℝ):ℂ)*
    (((x/(n:ℝ):ℝ):ℂ)^((3:ℂ)+(t:ℂ)*I0)/
     (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))):=fun t=>by
    dsimp only [F,K]
    simp only [LS,hn,↓reduceIte,ou,ot]
    have hbG:((x/(n:ℝ):ℝ):ℂ)^((3:ℂ)+(t:ℂ)*I0)=
     (x:ℂ)^((3:ℂ)+(t:ℂ)*I0)/(n:ℂ)^((3:ℂ)+(t:ℂ)*I0):=by
     have hxc:(x:ℂ)≠0:=oR.mpr hx0.ne'
     have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
     have hqT:((x/(n:ℝ):ℝ):ℂ)≠0:=oR.mpr (d0 hx0 hX).ne'
     rw [c2 hqT,c2 hxc,
      c2 hnc,←ot,
      ←oo (d0 hx0 hX).le,←oo hx0.le,
      ←oo hX.le,ld hx0.ne' hX.ne',
      os,sub_mul,Complex.exp_sub]
    have hpD:(n:ℂ)^((3:ℂ)+(t:ℂ)*I0)=
     (n:ℂ)*(n:ℂ)^((2:ℂ)+(t:ℂ)*I0):=by
     have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
     rw [show (3:ℂ)+(t:ℂ)*I0=1+((2:ℂ)+(t:ℂ)*I0) by ring,
      Complex.cpow_add _ _ hnc,Complex.cpow_one]
    rw [hbG,hpD]
    have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
    have hnp:(n:ℂ)^((2:ℂ)+(t:ℂ)*I0)≠0:=
     cw.mpr (Oi hnc)
    field_simp [hnc,hnp]
   simp_rw [hFn]
   rw [ig,←m1,mc (1/(2*p0:ℂ)),m1,
    Qcf (d0 hx0 hX)]
   by_cases hle:n≤⌊x⌋₊
   ·have h1n:1≤n:=po hn
    have hnx:(n:ℝ)≤x:=(Nat.le_floor_iff hx0.le).mp hle
    rw [if_pos ⟨h1n,hle⟩,max_eq_left (by rw [sub_nonneg,one_le_div hX]; exact hnx)]
    push_cast; field_simp [hX.ne']
   ·rw [ie (fun h=>hle h.2)]
    have hxn:x<(n:ℝ):=by
     by_contra h; push Not at h; exact hle ((Nat.le_floor_iff hx0.le).mpr h)
    rw [max_eq_right (by rw [sub_nonpos,div_le_one hX]; exact hxn.le)]
    simp
 have hm9:(1/(2*p0:ℂ))*
  ∫ t:ℝ,(-de ri ((2:ℂ)+(t:ℂ)*I0)/
   ri ((2:ℂ)+(t:ℂ)*I0))*K t=
  ∑' n:ℕ,(if 1≤n∧n≤⌊x⌋₊ then ((Λ n*(x-(n:ℝ)):ℝ):ℂ) else 0):=by
  simp_rw [←hj9]
  rw [htk,←tsum_mul_left]
  exact tsum_congr hir
 rw [Qdb hx0.le,Complex.ofReal_sum]
 have hei:∫ t:ℝ,(-de ri ((2:ℂ)+(t:ℂ)*I0)/
  ri ((2:ℂ)+(t:ℂ)*I0))*
  (x:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
  (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))=
  ∫ t:ℝ,(-de ri ((2:ℂ)+(t:ℂ)*I0)/
   ri ((2:ℂ)+(t:ℂ)*I0))*K t:=
  integral_congr_ae (Fi fun t=>by dsimp only [K]; rw [mul_div_assoc])
 rw [hei,hm9,tsum_eq_sum (s:=Ic 1 ⌊x⌋₊) fun n hn=>by
  rw [ie (by simpa [mI] using hn)]]
 exact su rfl fun n hn=>by rw [if_pos (mI.mp hn)]
private noncomputable def Qs (x:ℝ):ℂ:=
 (1/(2*p0:ℂ))*
  ∫ t:ℝ,(-de ri (-1/2+(t:ℂ)*I0)/
   ri (-1/2+(t:ℂ)*I0))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*I0)/
   ((-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0))
private lemma Qa4 {x:ℝ} (hx:1≤x):
 ‖Qs x‖≤22*s0 x:=by
 have hx0:0<x:=by linarith
 have hfA:∀ t:ℝ,
  ‖(-de ri (-1/2+(t:ℂ)*I0)/
   ri (-1/2+(t:ℂ)*I0))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*I0)/
   ((-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0))‖≤
  s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=fun t=>by
  rw [nm,n0,nc hx0]
  have hre:((1/2:ℂ)+(t:ℂ)*I0).re=1/2:=by simp
  have haN:‖(-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0)‖=t^2+1/4:=by
   have hah:(-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0)=
    -(((t^2+1/4:ℝ):ℂ)):=by
    push_cast; linear_combination t^2*Complex.I_sq
   rw [hah,norm_neg,na,nr,ab (by positivity)]
  rw [hre,←sw,haN]
  calc ‖-de ri (-1/2+(t:ℂ)*I0)/ri (-1/2+(t:ℂ)*I0)‖*
        s0 x/(t^2+1/4)
   ≤(lg (|t| /2+2)+19)*s0 x/(t^2+1/4):=by
        gcongr; exact Qaw t
   _=s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=by ring
 have haq:Cn (fun t:ℝ=>
  (-de ri (-1/2+(t:ℂ)*I0)/
   ri (-1/2+(t:ℂ)*I0))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*I0)/
   ((-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0))):=by
  have haO:∀ t:ℝ,ri (-1/2+(t:ℂ)*I0)≠0:=fun t h=>by
   have hs0:-1/2+(t:ℂ)*I0≠0:=fun h0=>by
    have:=cn r7 h0; simp at this
   have hs1:-1/2+(t:ℂ)*I0≠1:=fun h1=>by
    have:=cn r7 h1; simp at this; norm_num at this
   have hGs:∀ m:ℕ,(-1/2+(t:ℂ)*I0)/2≠-(m:ℂ):=fun m hm=>by
    have hre:=cn r7 hm
    have:((-1/2+(t:ℂ)*I0)/2).re=-1/4:=by simp; ring
    rw [this,n1,n3] at hre
    have hm0:m=0:=Nat.lt_one_iff.mp (by exact_mod_cast (show (m:ℝ)<1 by linarith))
    rw [hm0,cz] at hre; norm_num at hre
   have hGR:Ga (-1/2+(t:ℂ)*I0)≠0:=by
    rw [Gd]
    exact mn (cw.mpr (Oi (oR.mpr ps.ne')))
     (Complex.Gamma_ne_zero hGs)
   have hxi:=Qu hs0 hs1 hGR
   rw [h,mul_zero] at hxi
   exact QR (by simp; norm_num) hxi
  have ha6:Di ℂ ri {s:ℂ | s.re<0}:=
   fun s hs=>(dA (fun h=>by rw [h] at hs; norm_num at hs)).differentiableWithinAt
  have hkS:Cn (fun t:ℝ=>de ri (-1/2+(t:ℂ)*I0)):=
   (ha6.deriv (iO cr ct)).continuousOn.comp_continuous
    (by fun_prop) (fun t=>by simp; norm_num)
  have hcc:Cn (fun t:ℝ=>ri (-1/2+(t:ℂ)*I0)):=
   ha6.continuousOn.comp_continuous (by fun_prop) (fun t=>by simp; norm_num)
  refine ((hkS.neg.div hcc haO).mul
   (ct.cpow (by fun_prop) fun _=>Oi (by simp [hx0]))).div (by fun_prop) fun t h=>?_
  rcases mul_eq_zero.mp h with h1 | h2
  ·have:=cn r7 h1; simp at this
  ·have:=cn r7 h2; simp at this
 have haP:=Qas.1.const_mul (s0 x)
 have hnU:=haP.mono' haq.aestronglyMeasurable (Fi hfA)
 unfold Qs
 rw [n0,nm,norm_one,
  show ‖(2*p0:ℂ)‖=2*p0 by
   rw [←oN,←ou,na,nr,
    ab (by positivity)]]
 have hum:∫ t:ℝ,
  ‖(-de ri (-1/2+(t:ℂ)*I0)/
   ri (-1/2+(t:ℂ)*I0))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*I0)/
   ((-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0))‖≤
  ∫ t:ℝ,s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=
  integral_mono hnU.norm haP hfA
 calc 1/(2*p0)*‖∫ t:ℝ,_‖≤1/(2*p0)*∫ t:ℝ,‖_‖:=by gcongr; exact ni _
  _≤1/(2*p0)*∫ t:ℝ,s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=by
       gcongr
  _=1/(2*p0)*(s0 x*∫ t:ℝ,(lg (|t| /2+2)+19)/(t^2+1/4)):=by
       rw [ig]
  _≤1/(2*p0)*(s0 x*(2*p0*22)):=by
       gcongr; exact Qas.2
  _=22*s0 x:=by field_simp [ps.ne']
private lemma Qa2 (hRH:Ri) {x:ℝ} (hx:1≤x):
 (Qp x:ℂ)=
  (x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
   (∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))+
   Qs x:=by
 have hx0:0<x:=by linarith
 let F:ℂ→ℂ:=fun s=>
  (-de ri s/ri s)*(x:ℂ)^(s+1)/(s*(s+1))
 have hnb:∀ s:ℂ,s≠1→F (sa ℂ s)=sa ℂ (F s):=fun s hs1=>by
  have hdz:de ri (sa ℂ s)=sa ℂ (de ri s):=by
   have hcomp:∀ z:ℂ,ri z=sa ℂ (ri (sa ℂ z)):=fun z=>by
    rw [riemannZeta_conj,RingHomCompTriple.comp_apply,RingHom.id_apply]
   have hd:=(dA hs1).hasDerivAt
   have hd':Ha (fun z:ℂ=>sa ℂ (ri (sa ℂ z)))
    (sa ℂ (de ri s)) (sa ℂ s):=by
    have:=hd.conj_conj
    simpa [Function.comp_def] using this
   have hbr:(fun z:ℂ=>sa ℂ (ri (sa ℂ z)))=ri:=
    funext fun z=>(hcomp z).symm
   rw [hbr] at hd'
   exact hd'.deriv
  have hbG:(x:ℂ)^(sa ℂ s+1)=sa ℂ ((x:ℂ)^(s+1)):=by
   have hkR:(x:ℂ).arg≠p0:=by
    rw [Complex.arg_ofReal_of_nonneg hx0.le]; exact ps.ne
   have h:=Complex.conj_cpow (x:ℂ) (sa ℂ s+1) hkR
   rw [Complex.conj_ofReal,map_add,map_one,RingHomCompTriple.comp_apply,RingHom.id_apply] at h
   exact h
  dsimp only [F]
  rw [hdz,riemannZeta_conj,hbG]
  simp
 have hgW:Su (fun ρ:ℂ=>(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))):=by
  refine ob (Qy.mul_left (x^(3/2:ℝ))) fun ρ=>?_
  by_cases hm:Qa ρ=0
  ·simp [hm]
  ·have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp (po hm))
   have hge:‖ρ‖≤‖ρ+1‖:=by
    have hsq:‖ρ‖^2≤‖ρ+1‖^2:=by
     rw [←nS,←nS,nq,
      nq]
     simp [hre]; nlinarith
    exact (sq_le_sq₀ (nn _) (nn _)).mp hsq
   rw [nm,n0,n0,nC,nc hx0]
   have hef:(ρ+1).re=3/2:=by simp [hre]; norm_num
   rw [hef]
   have hρ_pos:0<‖ρ‖:=norm_pos_iff.mpr fun h=>by rw [h] at hre; norm_num at hre
   calc (Qa ρ:ℝ)*x^(3/2:ℝ)/(‖ρ‖*‖ρ+1‖)≤(Qa ρ:ℝ)*x^(3/2:ℝ)/(‖ρ‖*‖ρ‖):=by gcongr
    _=x^(3/2:ℝ)*((Qa ρ:ℝ)/‖ρ‖^2):=by rw [sq]; ring
 obtain ⟨Ch,hCh,hjQ⟩:=QbZ hRH
 choose Tseq hdV hdW hiw hkz using hjQ
 let T:ℕ→ℝ:=fun k=>if h:10≤k then Tseq k h else 10
 have hcB:∀ k:ℕ,10≤k→
  (k:ℝ)≤T k∧T k≤(k:ℝ)+1∧(∀ ρ:ℂ,xi ρ=0→T k≠ρ.im)∧
  ∀ σ∈I1 (-1/2:ℝ) 2,
   ‖-de ri ((σ:ℂ)+(T k:ℂ)*I0)/
    ri ((σ:ℂ)+(T k:ℂ)*I0)‖≤
    Ch*(lg ((k:ℝ)+12))^2:=fun k hk=>by
  simp only [T,dif_pos hk]
  exact ⟨hdV k hk,hdW k hk,hiw k hk,hkz k hk⟩
 have hnk:∀ k:ℕ,10≤k→
  Qr F (-1/2) 2 (-(T k)) (T k)=
   2*p0*I0*
    ((x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
     ∑ ρ∈(Qc 0 (T k+2)).toFinset.filter
      (fun ρ=> |ρ.im| <T k),
      (Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))):=fun k hk=>by
  obtain ⟨hqe,hpg,hii,_⟩:=hcB k hk
  have huC:0<T k:=by linarith [show (10 : ℝ)≤(k:ℝ) by exact_mod_cast hk]
  let Zk:Finset ℂ:=(Qc 0 (T k+2)).toFinset.filter (fun ρ=> |ρ.im| <T k)
  let P:Finset ℂ:=insert 0 (insert 1 Zk)
  let res:ℂ→ℂ:=fun p=>
   if p=0 then -l3 (2*p0)*(x:ℂ)
   else if p=1 then (x:ℂ)^2/2
   else -(Qa p:ℂ)*(x:ℂ)^(p+1)/(p*(p+1))
  have hfK:(0:ℂ)∉Zk:=fun h=>by
   have:=((mF _).mp (mm.mp h).1).2
   rw [Qk,QaN] at this; exact one_ne_zero this
  have hfz:(1:ℂ)∉Zk:=fun h=>by
   have:=((mF _).mp (mm.mp h).1).2
   rw [Qk,Qc4] at this; exact one_ne_zero this
  have hqg:∑ p∈P,res p=
   (x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
    ∑ ρ∈Zk,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
   have hpw:(0:ℂ)∉insert 1 Zk:=by simp [hfK]
   rw [s7 hpw,s7 hfz]
   have hnJ:∑ p∈Zk,res p=
    -∑ ρ∈Zk,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
    rw [←Finset.sum_neg_distrib]
    refine su rfl fun ρ hρ=>?_
    have hρ0:ρ≠0:=fun h=>hfK (h▸hρ)
    have hρ1:ρ≠1:=fun h=>hfz (h▸hρ)
    simp only [res,ie hρ0,ie hρ1]; ring
   simp only [res,↓reduceIte,(by norm_num : (1 : ℂ)≠0),hnJ]
   ring
  rw [←hqg]
  refine QaC (by norm_num) (by linarith) P res ?_ ?_ ?_
  ·
   intro p hp
   rcases mi.mp hp with rfl | hp'
   ·exact ⟨⟨by norm_num,by norm_num⟩,⟨by simp; linarith,by simp; linarith⟩⟩
   ·rcases mi.mp hp' with rfl | hhN
    ·exact ⟨⟨by norm_num,by norm_num⟩,⟨by simp; linarith,by simp; linarith⟩⟩
    ·have hJ:=((mF _).mp (mm.mp hhN).1).2
     have hre:=Qo hRH ((Qk p).mp hJ)
     have him:=abs_lt.mp (mm.mp hhN).2
     exact ⟨⟨by linarith,by linarith⟩,him⟩
  ·
   intro s hs
   have hvF:-1/2≤ s.re∧s.re≤2:=hs.1.1
   have hrT:-(T k)≤ s.im∧s.im≤T k:=hs.1.2
   have hs0:s≠0:=fun h=>hs.2 (m3.mpr (h▸m8 0 _))
   have hs1:s≠1:=fun h=>hs.2 (m3.mpr (h▸m4 (m8 1 _)))
   have hmA:s+1≠0:=fun h=>by
    have:=cn r7 h; simp at this; linarith
   have haO:ri s≠0:=fun hz=>by
    have hjF:s.re=1/2:=hRH s hz (fun ⟨n,hn⟩=>by
     have:=cn r7 hn; simp at this; linarith [ca (α:=ℝ) n]) hs1
    have hkH:xi s=0:=(Qaq (by linarith) (by linarith)).mpr hz
    have hpB: |s.im| <T k:=by
     have hle: |s.im| ≤T k:=al.mpr hrT
     refine lt_of_le_of_ne hle fun heq=>?_
     rcases le_or_gt 0 s.im with hnn | hbi
     ·rw [af hnn] at heq; exact hii s hkH heq.symm
     ·rw [abs_of_neg hbi] at heq
      have hpy:xi (sa ℂ s)=0:=by rw [QdP,hkH,_root_.map_zero]
      exact hii (sa ℂ s) hpy (by simp; linarith)
    have hnq:s∈cd (0:ℂ) (T k+2):=by
     rw [md,ds]
     have:=n4 s
     rw [hjF,ab (by norm_num : (0 : ℝ)<1/2)] at this; linarith
    exact hs.2 (m3.mpr (m4 (m4
     (mm.mpr ⟨(mF _).mpr ⟨hnq,(Qk s).mpr hkH⟩,hpB⟩))))
   have htN:Df ℂ ri s:=dA hs1
   have hsa:Df ℂ (de ri) s:=
    (differentiableOn_riemannZeta.deriv ip).differentiableAt
     (ip.mem_nhds hs1)
   have htc:Df ℂ (fun u:ℂ=>(x:ℂ)^(u+1)) s:=
    (dr _).cpow (di.add_const 1) (Oi (by simp [hx0]))
   exact (((hsa.neg.div htN haO).mul htc).div
    (di.mul (di.add_const 1))
    (mn hs0 hmA)).differentiableWithinAt
  ·
   intro p hp
   rcases mi.mp hp with rfl | hp'
   ·
    let ψ:ℂ→ℂ:=fun s=>(-de ri s/ri s)*(x:ℂ)^(s+1)/(s+1)
    have hd_ψ:Df ℂ ψ 0:=by
     have hz0:ri 0≠0:=by rw [riemannZeta_zero]; norm_num
     have hdz:Df ℂ (de ri) 0:=
      (differentiableOn_riemannZeta.deriv ip).differentiableAt
       (ip.mem_nhds (by norm_num))
     exact (((hdz.neg.div (dA (by norm_num)) hz0).mul
      ((dr _).cpow (di.add_const 1) (Oi (by simp [hx0])))).div
      (di.add_const 1) (by norm_num))
    have hψ0:ψ 0=-l3 (2*p0)*(x:ℂ):=by
     dsimp only [ψ]
     rw [deriv_riemannZeta_zero,riemannZeta_zero,ze,Complex.cpow_one,div_one]
     ring
    refine ⟨de ψ 0,?_⟩
    refine hd_ψ.hasDerivAt.tendsto_slope_zero.congr' ?_
    filter_upwards [sh] with s hs
    have hs0:s≠0:=hs
    simp only [res,↓reduceIte,F,ψ,sm,hψ0,ze]
    field_simp [hs0]; ring
   ·rcases mi.mp hp' with rfl | hhN
    ·
     let w:ℂ→ℂ:=fun s=>(x:ℂ)^(s+1)/(s*(s+1))
     have hfO:Df ℂ w 1:=
      ((dr _).cpow (di.add_const 1) (Oi (by simp [hx0]))).div
       (di.mul (di.add_const 1)) (by norm_num)
     have hw1:w 1=(x:ℂ)^2/2:=by
      dsimp only [w]; rw [show (1:ℂ)+1=(2:ℕ) by norm_num,Complex.cpow_natCast]; ring
     have hr5:Df ℂ (fun s=>de rm s/rm s) 1:=
      (da.deriv 1).div (da 1)
       (by simp [riemannZeta₁_one])
     refine ⟨de w 1-(de rm 1/rm 1)*w 1,?_⟩
     have h1:Te (fun s=>(w s-w 1)/(s-1)) (𝓝[≠] 1) (𝓝 (de w 1)):=
      (ak.mp hfO.hasDerivAt).congr fun s=>by simp [slope_def_field]
     have h2:Te (fun s=>(de rm s/rm s)*w s) (𝓝[≠] 1)
      (𝓝 ((de rm 1/rm 1)*w 1)):=
      (hr5.continuousAt.mul hfO.continuousAt).tendsto.mono_left nh
     refine (h1.sub h2).congr' ?_
     filter_upwards [log_deriv_riemannZeta_eq_neg_inv_sub_add,sh] with s hld hs
     have hs1:s-1≠0:=sb.mpr hs
     simp only [res,(by norm_num : (1 : ℂ)≠0),↓reduceIte,F] at*
     rw [show (-de ri s/ri s)*(x:ℂ)^(s+1)/(s*(s+1))=
      (-de ri s/ri s)*w s by dsimp only [w]; ring,
      neg_div,hld,←hw1]
     field_simp [hs1]
     ring
    ·
     have hJ:=((mF _).mp (mm.mp hhN).1).2
     have hre:=Qo hRH ((Qk p).mp hJ)
     have hp0:p≠0:=fun h=>by rw [h] at hre; norm_num at hre
     have hp1:p≠1:=fun h=>by rw [h] at hre; norm_num at hre
     have hny:p+1≠0:=fun h=>by have:=cn r7 h; simp [hre] at this; norm_num at this
     have hb7:an ri p=(Qa p:ℕ∞):=by
      have hcj:an ri p≠⊤:=fun hfn=>by
       have heq:Set.EqOn ri 0 ({1}ᶜ:Set ℂ):=
        ay.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
         (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected hp1
         (analyticOrderAt_eq_top.mp hfn)
       exact rZ (by norm_num : (1 : ℝ)≤(2 : ℂ).re) (heq (by norm_num))
      rw [Qak (by linarith) (by linarith),ENat.natCast_toNat hcj]
     obtain ⟨g,hdc,hgp,hbj⟩:=(ay p hp1).analyticOrderAt_eq_natCast.mp hb7
     let w:ℂ→ℂ:=fun s=>(x:ℂ)^(s+1)/(s*(s+1))
     have hfO:Df ℂ w p:=
      ((dr _).cpow (di.add_const 1) (Oi (by simp [hx0]))).div
       (di.mul (di.add_const 1)) (mn hp0 hny)
     have hlG:Df ℂ (fun s=>de g s/g s) p:=
      (hdc.deriv.differentiableAt).div hdc.differentiableAt hgp
     refine ⟨-(Qa p:ℂ)*de w p-(de g p/g p)*w p,?_⟩
     have h1:Te (fun s=>-(Qa p:ℂ)*((w s-w p)/(s-p))) (𝓝[≠] p)
      (𝓝 (-(Qa p:ℂ)*de w p)):=
      te.mul ((ak.mp hfO.hasDerivAt).congr fun s=>by simp [slope_def_field])
     have h2:Te (fun s=>(de g s/g s)*w s) (𝓝[≠] p)
      (𝓝 ((de g p/g p)*w p)):=
      (hlG.continuousAt.mul hfO.continuousAt).tendsto.mono_left nh
     refine (h1.sub h2).congr' ?_
     have hkE:∀ᶠ s in 𝓝 p,g s≠0:=hdc.continuousAt.eventually_ne hgp
     have hg8:∀ᶠ s in 𝓝 p,Df ℂ g s:=
      hdc.eventually_analyticAt.mono fun _ h=>h.differentiableAt
     have heE:∀ᶠ s in 𝓝 p,ri=ᶠ[𝓝 s] fun u=>(u-p)^Qa p*g u:=by
      have:=hbj.eventually_nhds
      filter_upwards [this] with s hs
      filter_upwards [hs] with u hu; simpa [sm] using hu
     filter_upwards [nh heE,nh hkE,
      nh hg8,sh] with s hsf hpU hlq hs
     have hsp:s-p≠0:=sb.mpr hs
     have hh7:de ri s/ri s=
      (Qa p:ℂ)/(s-p)+de g s/g s:=by
      rw [hsf.deriv_eq,hsf.self_of_nhds]
      dsimp only
      have hp4:Ha (fun u:ℂ=>(u-p)^Qa p)
       ((Qa p:ℂ)*(s-p)^(Qa p-1)) s:=by
       simpa using ((aa s).sub_const p).fun_pow (Qa p)
      have hpX:=hp4.fun_mul hlq.hasDerivAt
      rw [hpX.deriv]
      have haQ:1≤Qa p:=hJ
      have hgB:(s-p)^Qa p≠0:=pw _ hsp
      have hhr:(s-p)^Qa p=(s-p)^(Qa p-1)*(s-p):=by
       conv_lhs=>rw [←Nat.sub_add_cancel haQ,pow_succ]
      rw [hhr]
      have hbC:(s-p)^(Qa p-1)≠0:=pw _ hsp
      have h1:(Qa p:ℂ)*(s-p)^(Qa p-1)*g s/
       ((s-p)^(Qa p-1)*(s-p)*g s)=(Qa p:ℂ)/(s-p):=by
       rw [mul_div_mul_right _ _ hpU,mc (Qa p:ℂ),mul_div_mul_left _ _ hbC]
      have h2:(s-p)^(Qa p-1)*(s-p)*de g s/
       ((s-p)^(Qa p-1)*(s-p)*g s)=de g s/g s:=
       mul_div_mul_left _ _ (mn hbC hsp)
      rw [add_div,h1,h2]
     simp only [res,ie hp0,ie hp1,F]
     rw [show (-de ri s/ri s)*(x:ℂ)^(s+1)/(s*(s+1))=
      (-de ri s/ri s)*w s by dsimp only [w]; ring,
      show -(Qa p:ℂ)*(x:ℂ)^(p+1)/(p*(p+1))=-(Qa p:ℂ)*w p by dsimp only [w]; ring,
      neg_div,hh7]
     field_simp [hsp]
     ring
 have hhf:Te (fun k:ℕ=>
  (∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+(-(T k):ℂ)*I0))-
  (∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((T k):ℂ)*I0))) aT (𝓝 0):=by
  rw [tz]
  refine s6 (a:=fun k:ℕ=>
   5*Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2) ?_ ?_
  ·filter_upwards [ee 10] with k hk
   obtain ⟨hqe,hpg,_,hTb⟩:=hcB k hk
   have hbz:(0:ℝ)<(k:ℝ):=cp.mpr (by omega)
   have hd7:∀ ε:ℝ,(ε=1∨ε=-1)→
    ‖∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((ε*T k:ℝ):ℂ)*I0)‖≤
     (5/2:ℝ)*Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2:=fun ε hε=>by
    have hpt:∀ σ∈Set.uIoc (-1/2:ℝ) 2,
     ‖F ((σ:ℂ)+((ε*T k:ℝ):ℂ)*I0)‖≤
      Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2:=fun σ hσ=>by
     rw [uo (by norm_num)] at hσ
     have hσIcc:σ∈I1 (-1/2:ℝ) 2:=⟨hσ.1.le,hσ.2⟩
     have hbN:‖F ((σ:ℂ)+((ε*T k:ℝ):ℂ)*I0)‖=
      ‖F ((σ:ℂ)+((T k:ℝ):ℂ)*I0)‖:=by
      rcases hε with rfl | rfl
      ·simp
      ·have hc:(σ:ℂ)+(((-1)*T k:ℝ):ℂ)*I0=
        sa ℂ ((σ:ℂ)+((T k:ℝ):ℂ)*I0):=by simp
       have hbC:(σ:ℂ)+((T k:ℝ):ℂ)*I0≠1:=fun h=>by
        have:=cn Complex.im h; simp at this; linarith
       rw [hc,hnb _ hbC,Complex.norm_conj]
     rw [hbN]
     dsimp only [F]
     rw [nm,n0,n0,nc hx0]
     have hre:((σ:ℂ)+((T k:ℝ):ℂ)*I0+1).re=σ+1:=by simp
     rw [hre]
     have hqK:x^(σ+1)≤x^3:=by
      rw [←Real.rpow_ofNat]; exact rl hx (by linarith [hσIcc.2])
     have hd1:(k:ℝ)≤‖(σ:ℂ)+((T k:ℝ):ℂ)*I0‖:=by
      have:=ai ((σ:ℂ)+((T k:ℝ):ℂ)*I0)
      simp only [Complex.add_im,o2,Complex.mul_im,Complex.I_re,mul_zero,
       oa,Complex.I_im,m0,add_zero,ze,
       ab (by linarith : 0<T k)] at this
      linarith
     have hd2:(k:ℝ)≤‖(σ:ℂ)+((T k:ℝ):ℂ)*I0+1‖:=by
      have:=ai ((σ:ℂ)+((T k:ℝ):ℂ)*I0+1)
      simp only [Complex.add_im,o2,Complex.mul_im,Complex.I_re,mul_zero,
       oa,Complex.I_im,m0,add_zero,ze,Complex.one_im,
       ab (by linarith : 0<T k)] at this
      linarith
     have hah:(k:ℝ)^2≤‖(σ:ℂ)+((T k:ℝ):ℂ)*I0‖*
      ‖(σ:ℂ)+((T k:ℝ):ℂ)*I0+1‖:=by
      rw [sq]; exact m2 hd1 hd2 hbz.le (nn _)
     exact div_le_div₀ (by positivity) (m2 (hTb σ hσIcc) hqK (by positivity) (by positivity))
      (by positivity) hah
    have hni:=n5 hpt
    rw [show |(2:ℝ)-(-1/2)| =5/2 by norm_num] at hni
    exact hni.trans (le_of_eq (by ring))
   rw [nf (nn _)]
   have h1:=hd7 (-1) (Or.inr rfl)
   have h2:=hd7 1 (Oi rfl)
   simp only [neg_one_mul,om,og] at h1 h2
   calc ‖(∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+(-(T k):ℂ)*I0))-
         ∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((T k):ℂ)*I0)‖
    ≤‖∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+(-(T k):ℂ)*I0)‖+
         ‖∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((T k):ℂ)*I0)‖:=nb _ _
    _≤_:=add_le_add h1 h2
    _=5*Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2:=by ring
  ·
   refine s6 (a:=fun k:ℕ=>(80*Ch*x^3)*((k:ℝ)^(-(1:ℝ)))) ?_ ?_
   ·filter_upwards [ee 12] with k hk
    have hv4:(12:ℝ)≤(k:ℝ):=by exact_mod_cast hk
    have hav:lg ((k:ℝ)+12)≤4*(k:ℝ)^(1/2:ℝ):=by
     have h1:lg ((k:ℝ)+12)≤lg (2*(k:ℝ)):=
      ll (by linarith) (by linarith)
     have h2:lg (2*(k:ℝ))=lg 2+2*lg ((k:ℝ)^(1/2:ℝ)):=by
      rw [l5 (by norm_num) (by linarith),l6 (by linarith)]; ring
     have h3:=lu (rf (by linarith : (0 : ℝ)<(k : ℝ)) (1/2))
     have haA:lg 2≤1:=by
      rw [l8 (by norm_num)]; linarith [en]
     linarith [rp (by linarith : (0 : ℝ)≤(k : ℝ)) (1/2)]
    have hud:(lg ((k:ℝ)+12))^2≤16*(k:ℝ):=by
     have h1:(lg ((k:ℝ)+12))^2≤(4*(k:ℝ)^(1/2:ℝ))^2:=
      sq_le_sq' (by linarith [ln (by linarith : (1 : ℝ)≤(k : ℝ)+12)]) hav
     refine h1.trans (le_of_eq ?_)
     rw [mul_pow,show ((k:ℝ)^(1/2:ℝ))^2=(k:ℝ) by
      rw [←rt,←ru (by linarith)]; norm_num]
     norm_num
    rw [nf (by positivity)]
    calc 5*Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2≤5*Ch*(16*(k:ℝ))*x^3/(k:ℝ)^2:=by gcongr
     _=(80*Ch*x^3)*((k:ℝ)^(-(1:ℝ))):=by
          rw [Real.rpow_neg_one]; field_simp [(by linarith : (k : ℝ)≠0)]; ring
   ·have hay:Te (fun k:ℕ=>((k:ℝ))^(-(1:ℝ))) aT (𝓝 0):=
     (tp zero_lt_one).comp tn
    simpa using (te (x:=80*Ch*x^3)).mul hay
 have hcx:Te T aT aT:=
  tendsto_atTop_mono' aT (by filter_upwards [ee 10] with k hk; exact (hcB k hk).1)
   tn
 have hoP:Ie (fun t:ℝ=>F ((2:ℂ)+(t:ℂ)*I0)):=by
  have haq:Cn (fun t:ℝ=>F ((2:ℂ)+(t:ℂ)*I0)):=by
   have ha6:Di ℂ ri {s:ℂ | 1<s.re}:=
    fun s hs=>(dA (fun h=>by rw [h] at hs; norm_num at hs)).differentiableWithinAt
   have hcd:Cn (fun t:ℝ=>de ri ((2:ℂ)+(t:ℂ)*I0)):=
    (ha6.deriv (iO ct cr)).continuousOn.comp_continuous
     (by fun_prop) (fun t=>by simp)
   have hcz:Cn (fun t:ℝ=>ri ((2:ℂ)+(t:ℂ)*I0)):=
    ha6.continuousOn.comp_continuous (by fun_prop) (fun t=>by simp)
   refine ((hcd.neg.div hcz fun t=>rZ (by simp)).mul
    (ct.cpow (by fun_prop) fun _=>Oi (by simp [hx0]))).div (by fun_prop) fun t h=>?_
   rcases mul_eq_zero.mp h with h1 | h2
   ·have:=cn r7 h1; simp at this
   ·have:=cn r7 h2; simp at this; norm_num at this
  have hhI:Ie (fun t:ℝ=>(1:ℝ)/(4+t^2)):=
   (QZ (by norm_num : (0 : ℝ)<2)).1.congr (Fi fun t=>by norm_num)
  refine (hhI.const_mul (6*x^3)).mono'
   haq.aestronglyMeasurable (Fi fun t=>?_)
  dsimp only [F]
  rw [nm,n0,n0,nc hx0]
  have hre:((2:ℂ)+(t:ℂ)*I0+1).re=3:=by simp; norm_num
  rw [hre,Real.rpow_ofNat,mul_one_div]
  have h1:4+t^2≤‖(2:ℂ)+(t:ℂ)*I0‖^2:=by
   rw [←nS,nq]; simp; nlinarith
  have h2:4+t^2≤‖(2:ℂ)+(t:ℂ)*I0+1‖^2:=by
   rw [←nS,nq]; simp; nlinarith
  have hah:4+t^2≤‖(2:ℂ)+(t:ℂ)*I0‖*‖(2:ℂ)+(t:ℂ)*I0+1‖:=
   (sq_le_sq₀ (by positivity) (by positivity)).mp (by rw [sq,mul_pow]; exact m2 h1 h2 (by positivity) (sq_nonneg _))
  exact div_le_div₀ (by positivity) (ml
   (Qai (by simp; norm_num)) (by positivity)) (by positivity) hah
 have hg3:Ie (fun t:ℝ=>F (-1/2+(t:ℂ)*I0)):=by
  have has:=Qas.1.const_mul (s0 x)
  have haq:Cn (fun t:ℝ=>F (-1/2+(t:ℂ)*I0)):=by
   have ha6:Di ℂ ri {s:ℂ | s.re<0}:=
    fun s hs=>(dA (fun h=>by rw [h] at hs; norm_num at hs)).differentiableWithinAt
   have haO:∀ t:ℝ,ri (-1/2+(t:ℂ)*I0)≠0:=fun t h=>by
    have hs0:-1/2+(t:ℂ)*I0≠0:=fun h0=>by have:=cn r7 h0; simp at this
    have hs1:-1/2+(t:ℂ)*I0≠1:=fun h1=>by have:=cn r7 h1; simp at this; norm_num at this
    have hGs:∀ m:ℕ,(-1/2+(t:ℂ)*I0)/2≠-(m:ℂ):=fun m hm=>by
     have hre:=cn r7 hm
     have:((-1/2+(t:ℂ)*I0)/2).re=-1/4:=by simp; ring
     rw [this,n1,n3] at hre
     have hm0:m=0:=Nat.lt_one_iff.mp (by exact_mod_cast (show (m:ℝ)<1 by linarith))
     rw [hm0,cz] at hre; norm_num at hre
    have hGR:Ga (-1/2+(t:ℂ)*I0)≠0:=by
     rw [Gd]
     exact mn (cw.mpr (Oi (oR.mpr ps.ne')))
      (Complex.Gamma_ne_zero hGs)
    have hxi:=Qu hs0 hs1 hGR
    rw [h,mul_zero] at hxi; exact QR (by simp; norm_num) hxi
   have hcd:Cn (fun t:ℝ=>de ri (-1/2+(t:ℂ)*I0)):=
    (ha6.deriv (iO cr ct)).continuousOn.comp_continuous
     (by fun_prop) (fun t=>by simp; norm_num)
   have hcz:Cn (fun t:ℝ=>ri (-1/2+(t:ℂ)*I0)):=
    ha6.continuousOn.comp_continuous (by fun_prop) (fun t=>by simp; norm_num)
   refine ((hcd.neg.div hcz haO).mul
    (ct.cpow (by fun_prop) fun _=>Oi (by simp [hx0]))).div (by fun_prop) fun t h=>?_
   rcases mul_eq_zero.mp h with h1 | h2
   ·have:=cn r7 h1; simp at this
   ·have:=cn r7 h2; simp at this; norm_num at this
  refine has.mono' haq.aestronglyMeasurable (Fi fun t=>?_)
  dsimp only [F]
  rw [nm,n0,nc hx0]
  have hre:(-1/2+(t:ℂ)*I0+1).re=1/2:=by simp; norm_num
  have haN:‖(-1/2+(t:ℂ)*I0)*(-1/2+(t:ℂ)*I0+1)‖=t^2+1/4:=by
   have hp:(-1/2+(t:ℂ)*I0)*(-1/2+(t:ℂ)*I0+1)=-(((t^2+1/4:ℝ):ℂ)):=by
    push_cast; linear_combination t^2*Complex.I_sq
   rw [hp,norm_neg,na,nr,ab (by positivity)]
  rw [hre,←sw,haN]
  calc ‖-de ri (-1/2+(t:ℂ)*I0)/ri (-1/2+(t:ℂ)*I0)‖*
        s0 x/(t^2+1/4)
   ≤(lg (|t| /2+2)+19)*s0 x/(t^2+1/4):=by
        gcongr; exact Qaw t
   _=s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=by ring
 have hnh:Te (fun k:ℕ=>∫ t:ℝ in (-(T k))..(T k),F ((2:ℂ)+(t:ℂ)*I0))
  aT (𝓝 (∫ t:ℝ,F ((2:ℂ)+(t:ℂ)*I0))):=
  intervalIntegral_tendsto_integral hoP (tendsto_neg_atTop_atBot.comp hcx) hcx
 have hmx:Te (fun k:ℕ=>∫ t:ℝ in (-(T k))..(T k),F (-1/2+(t:ℂ)*I0))
  aT (𝓝 (∫ t:ℝ,F (-1/2+(t:ℂ)*I0))):=
  intervalIntegral_tendsto_integral hg3 (tendsto_neg_atTop_atBot.comp hcx) hcx
 have hdm:Te (fun k:ℕ=>Qr F (-1/2) 2 (-(T k)) (T k)) aT
  (𝓝 (I0*(∫ t:ℝ,F ((2:ℂ)+(t:ℂ)*I0))-
   I0*(∫ t:ℝ,F (-1/2+(t:ℂ)*I0)))):=by
  have h1:=(hhf.add ((te (x:=I0)).mul hnh)).sub
   ((te (x:=I0)).mul hmx)
  simpa [Qr] using h1
 have hhc:Te (fun k:ℕ=>
  ∑ ρ∈(Qc 0 (T k+2)).toFinset.filter (fun ρ=> |ρ.im| <T k),
   (Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))
  aT (𝓝 (∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))):=by
  rw [ta]
  intro ε hε
  obtain ⟨S,hS⟩:=(ta.mp hgW.hasSum) ε hε
  let S':=S.filter (fun ρ=>0<Qa ρ)
  obtain ⟨K,hK⟩:∃ K:ℕ,10≤K∧∀ ρ∈S', |ρ.im| <(K:ℝ):=by
   by_cases hne:S'.Nonempty
   ·obtain ⟨M,hM⟩:=exists_nat_gt (S'.sup' hne fun ρ=> |ρ.im|)
    exact ⟨max 10 M,le_max_left _ _,fun ρ hρ=>
     (Finset.le_sup' (f:=fun ρ=> |ρ.im|) hρ).trans_lt
      (hM.trans_le (by exact_mod_cast le_max_right 10 M))⟩
   ·rw [np] at hne; exact ⟨10,le_rfl,by simp [hne]⟩
  refine ⟨K,fun k hk=>?_⟩
  have hsD:10≤k:=hK.1.trans hk
  let Zk:=(Qc 0 (T k+2)).toFinset.filter (fun ρ=> |ρ.im| <T k)
  have hel:∑ ρ∈Zk,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))=
   ∑ ρ∈Zk∪S,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
   refine s5 Finset.subset_union_left fun ρ hρU hρnot=>?_
   rcases Finset.mem_union.mp hρU with hZ | hrG
   ·exact absurd hZ hρnot
   ·by_cases hm:Qa ρ=0
    ·simp [hm]
    ·exfalso; apply hρnot
     have hJ:0<Qa ρ:=po hm
     have hre:=Qo hRH ((Qk ρ).mp hJ)
     have him: |ρ.im| <T k:=
      (hK.2 ρ (mm.mpr ⟨hrG,hJ⟩)).trans_le
       ((Nat.cast_le.mpr hk).trans (hcB k hsD).1)
     have hhn:ρ∈cd (0:ℂ) (T k+2):=by
      rw [md,ds]
      have:=n4 ρ
      rw [hre,ab (by norm_num : (0 : ℝ)<1/2)] at this; linarith
     exact mm.mpr ⟨(mF _).mpr ⟨hhn,hJ⟩,him⟩
  rw [hel]
  exact hS (Zk∪S) Finset.subset_union_right
 have hbV:Te (fun k:ℕ=>Qr F (-1/2) 2 (-(T k)) (T k)) aT
  (𝓝 (2*p0*I0*
   ((x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
    ∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))))):=
  (te.mul (te.sub hhc)).congr'
   (by filter_upwards [ee 10] with k hk; exact (hnk k hk).symm)
 have hmo:=td hdm hbV
 have hkq:(2*p0*I0:ℂ)≠0:=
  mn (mn two_ne_zero (oR.mpr ps.ne')) Complex.I_ne_zero
 have hpi:(2*p0:ℂ)≠0:=mn two_ne_zero (oR.mpr ps.ne')
 have hmL:=QcN hx
 have hF2:(1/(2*p0:ℂ))*∫ t:ℝ,F ((2:ℂ)+(t:ℂ)*I0)=(Qp x:ℂ):=by
  rw [hmL]; congr 1; refine integral_congr_ae (Fi fun t=>?_)
  dsimp only [F]; congr 1
  ·congr 1; congr 1; ring
  ·ring
 have hFm:(1/(2*p0:ℂ))*∫ t:ℝ,F (-1/2+(t:ℂ)*I0)=Qs x:=by
  unfold Qs; congr 1; refine integral_congr_ae (Fi fun t=>?_)
  dsimp only [F]; congr 1
  ·congr 1; congr 1; ring
  ·ring
 have hdi:∀ A B:ℂ,(1/(2*p0:ℂ))*A-(1/(2*p0:ℂ))*B=
  (I0*A-I0*B)/(2*p0*I0):=fun A B=>by
  field_simp [hpi,Complex.I_ne_zero]
 have hdiv:(Qp x:ℂ)-Qs x=
  (x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
   ∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
  rw [←hF2,←hFm,hdi,hmo,m7 _ hkq]
 linear_combination hdiv
theorem Qbo (hRH:Ri):
 ∀ x:ℝ,3000≤x→
  |Qp x-x^2/2+lg (2*p0)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2):=by
 intro x hx
 have hx1:1≤x:=by linarith
 have hx0:0<x:=by linarith
 have haC:=Qa2 hRH hx1
 have haj:((Qp x-x^2/2+lg (2*p0)*x:ℝ):ℂ)=
  -(∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))+Qs x:=by
  have hag:l3 (2*p0)=((lg (2*p0):ℝ):ℂ):=by
   rw [←oN,←ou,←oo (by positivity)]
  rw [hag] at haC
  push_cast
  linear_combination haC
 have hbN: |Qp x-x^2/2+lg (2*p0)*x| =
  ‖-(∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))+Qs x‖:=by
  rw [←haj,na,nr]
 rw [hbN]
 have hiz:‖∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))‖≤
  (49/1000:ℝ)*x^((3:ℝ)/2):=by
  have haz:∀ ρ:ℂ,
   ‖(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))‖≤
    x^((3:ℝ)/2)*((Qa ρ:ℝ)/‖ρ‖^2):=fun ρ=>by
   by_cases hm:Qa ρ=0
   ·simp [hm]
   ·have hre:=Qo hRH ((Qk ρ).mp (po hm))
    have hge:‖ρ‖≤‖ρ+1‖:=(sq_le_sq₀ (nn _) (nn _)).mp (by
     rw [←nS,←nS,nq,
      nq]; simp [hre]; nlinarith)
    have hρ_pos:0<‖ρ‖:=norm_pos_iff.mpr fun h=>by rw [h] at hre; norm_num at hre
    rw [nm,n0,n0,nC,nc hx0,
     show (ρ+1).re=(3:ℝ)/2 by simp [hre]; norm_num]
    calc (Qa ρ:ℝ)*x^((3:ℝ)/2)/(‖ρ‖*‖ρ+1‖)≤(Qa ρ:ℝ)*x^((3:ℝ)/2)/(‖ρ‖*‖ρ‖):=by gcongr
     _=x^((3:ℝ)/2)*((Qa ρ:ℝ)/‖ρ‖^2):=by rw [sq]; ring
  have has:=Qy.mul_left (x^((3:ℝ)/2))
  have hns:=has.of_nonneg_of_le (fun _=>nn _) haz
  calc ‖∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))‖≤∑' ρ:ℂ,x^((3:ℝ)/2)*((Qa ρ:ℝ)/‖ρ‖^2):=
        (nt hns).trans (ts haz hns has)
   _=x^((3:ℝ)/2)*∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2:=tsum_mul_left
   _≤x^((3:ℝ)/2)*(49/1000:ℝ):=by
        gcongr; exact (Qav hRH).le
   _=(49/1000:ℝ)*x^((3:ℝ)/2):=by ring
 have hnt:‖Qs x‖≤(22/3000:ℝ)*x^((3:ℝ)/2):=by
  refine (Qa4 hx1).trans ?_
  have hpow:x^((3:ℝ)/2)=x*s0 x:=by
   rw [show ((3:ℝ)/2)=1+1/2 by norm_num,ro hx0,r8,
    ←sw]
  rw [hpow]
  nlinarith [Real.sqrt_nonneg x]
 exact (nd _ _).trans (by rw [norm_neg]; linarith [rp hx0.le ((3:ℝ)/2)])
private lemma Qz:Monotone Qb:=by
 intro a b hab
 unfold Qb
 exact sf (Ib (fo hab))
  fun _ _ _=>vo
private lemma Qam (x:ℝ):0≤Qb x:=
 Finset.sum_nonneg fun _ _=>vo
private lemma QaG (a b:ℝ):
 Qp b-Qp a=∫ u:ℝ in a..b,Qb u:=by
 unfold Qp
 have h:=ij
  (a:=(0:ℝ)) (b:=a) (c:=b)
  (Qz.intervalIntegrable (μ:=Me)) (Qz.intervalIntegrable (μ:=Me))
 linarith
private lemma QM (hRH:Ri) {u:ℝ} (hu:3000≤u):
 |Qp u-u^2/2| ≤u^((3:ℝ)/2):=by
 have hu0:0<u:=by linarith
 have h1:=Qbo hRH u hu
 have hdo:0<lg (2*p0):=
  l0 (by linarith [Real.pi_gt_three])
 have hav:lg (2*p0)≤2:=by
  rw [l8 (by positivity)]
  have he:=en
  have he2:ep 2=ep 1*ep 1:=by rw [←Real.exp_add]; norm_num
  rw [he2]
  nlinarith [Real.pi_lt_d4]
 have hvL:u≤(1/50:ℝ)*u^((3:ℝ)/2):=by
  have hpow:u^((3:ℝ)/2)=u*s0 u:=by
   rw [show ((3:ℝ)/2)=1+1/2 by norm_num,ro hu0,r8,←sw]
  have hsq:(50:ℝ)≤ s0 u:=by
   rw [Real.le_sqrt (by norm_num) hu0.le]; linarith
  rw [hpow]; nlinarith
 have ha4: |Qp u-u^2/2| ≤
  |Qp u-u^2/2+lg (2*p0)*u| + |lg (2*p0)*u| :=by
  calc |Qp u-u^2/2|= |(Qp u-u^2/2+lg (2*p0)*u)-lg (2*p0)*u| :=by ring_nf
   _≤_:=abs_sub _ _
 rw [ab (mul_pos hdo hu0)] at ha4
 nlinarith [rp hu0.le ((3:ℝ)/2)]
private lemma Qcv (hRH:Ri) {x:ℝ} (hx:6000≤x):
 |Qb x-x| ≤5*x^((3:ℝ)/4):=by
 have hx0:0<x:=by linarith
 let h:ℝ:=x^((3:ℝ)/4)
 have hh0:0<h:=rf hx0 _
 have hh2:h^2=x^((3:ℝ)/2):=by
  dsimp only [h]; rw [←rt,←ru hx0.le]; norm_num
 have hh4:h^4=x^3:=by
  dsimp only [h]; rw [←rt,←ru hx0.le]; norm_num
 have hro:h≤x/2:=by
  by_contra hlt; push Not at hlt
  have h4:(x/2)^4<h^4:=pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  rw [hh4] at h4
  have:x^4/16<x^3:=by linarith
  have:x^3*(x-16)<0:=by linarith
  nlinarith [pow_pos hx0 3]
 have hxm:3000≤x-h:=by linarith
 have hxp:3000≤x+h:=by linarith
 have hEx:=al.mp (QM hRH (by linarith : 3000≤x))
 have hvT:=al.mp (QM hRH hxp)
 have hwb:=al.mp (QM hRH hxm)
 have huf:(x+h)^((3:ℝ)/2)≤3*x^((3:ℝ)/2):=by
  have h1:(x+h)^((3:ℝ)/2)≤(2*x)^((3:ℝ)/2):=
   rr (by linarith) (by linarith) (by norm_num)
  rw [Real.mul_rpow (by norm_num) hx0.le] at h1
  have h2:(2:ℝ)^((3:ℝ)/2)≤3:=by
   have hsq:((2:ℝ)^((3:ℝ)/2))^2≤3^2:=by
    rw [←rt,←ru (by norm_num)]; norm_num
   exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
  nlinarith [rp hx0.le ((3:ℝ)/2)]
 have hug:(x-h)^((3:ℝ)/2)≤x^((3:ℝ)/2):=
  rr (by linarith) (by linarith) (by norm_num)
 have hup:h*Qb x≤Qp (x+h)-Qp x:=by
  rw [QaG]
  calc h*Qb x=∫ _:ℝ in x..(x+h),Qb x:=by
        rw [i4,sm]; ring
   _≤∫ u:ℝ in x..(x+h),Qb u:=
        i5 (by linarith) iI
         Qz.intervalIntegrable fun u hu=>Qz hu.1
 have hlo:Qp x-Qp (x-h)≤h*Qb x:=by
  rw [QaG]
  calc ∫ u:ℝ in (x-h)..x,Qb u≤∫ _:ℝ in (x-h)..x,Qb x:=
        i5 (by linarith) Qz.intervalIntegrable
         iI fun u hu=>Qz hu.2
   _=h*Qb x:=by rw [i4,sm]; ring
 have hgz:h*x^((3:ℝ)/4)=x^((3:ℝ)/2):=by
  dsimp only [h]; rw [←ro hx0]; norm_num
 rw [al]
 constructor
 ·have:h*-(5*x^((3:ℝ)/4))≤h*(Qb x-x):=by nlinarith
  exact le_of_mul_le_mul_left this hh0
 ·have:h*(Qb x-x)≤h*(5*x^((3:ℝ)/4)):=by nlinarith
  exact le_of_mul_le_mul_left this hh0
theorem QK (hRH:Ri):
 ∀ x:ℝ,1≤x→In (fun u=>(Qb u-u)/u^2) (Io x):=by
 intro x hx
 have har:Measurable (fun u:ℝ=>(Qb u-u)/u^2):=
  (Qz.measurable.sub measurable_id).div (measurable_id.pow_const 2)
 have hbx:In (fun u:ℝ=>(Qb u-u)/u^2) (Io 6000):=by
  have has:=(ir (by norm_num : -(5/4 : ℝ)< -1)
   (by norm_num : (0 : ℝ)<6000)).const_mul 5
  refine has.mono' har.aestronglyMeasurable ?_
  filter_upwards [ar me] with u hu
  have ho0:(6000:ℝ)≤u:=le_of_lt hu
  have hu0:0<u:=by linarith
  rw [nr,abs_div,ab (sq_pos_of_pos hu0)]
  calc |Qb u-u| /u^2≤(5*u^((3:ℝ)/4))/u^2:=
        dd (Qcv hRH ho0) (sq_nonneg u)
   _=5*u^(-(5/4:ℝ)):=by
        rw [mul_div_assoc,←rt u 2,←rb hu0]; norm_num
 by_cases hx6:6000≤x
 ·exact hbx.mono_set (Ii hx6)
 ·push Not at hx6
  have hkx:In (fun u:ℝ=>(Qb u-u)/u^2) (ic x 6000):=by
   refine (integrableOn_const (C:=Qb 6000+6000) (by simp)).mono'
    har.aestronglyMeasurable ?_
   filter_upwards [ar ma] with u hu
   have hu1:1≤u:=by linarith [hu.1]
   have hu6:u≤6000:=hu.2
   rw [nr,abs_div,ab (by positivity : 0<u^2)]
   have haI: |Qb u-u| ≤Qb 6000+6000:=by
    have h1:0≤Qb u:=Qam u
    have h2:Qb u≤Qb 6000:=Qz hu6
    rw [al]; constructor<;>linarith
   calc |Qb u-u| /u^2≤ |Qb u-u| /1:=
         d1 (ao _) zero_lt_one (by nlinarith)
    _= |Qb u-u| :=div_one _
    _≤Qb 6000+6000:=haI
  refine (hkx.union hbx).mono_set fun u hu=>?_
  by_cases hu6:u≤6000
  ·exact Oi ⟨hu,hu6⟩
  ·exact Or.inr (lt_of_not_ge hu6)
private lemma Qdu (hRH:Ri) {x:ℝ} (hx:1≤x):
 Qau x=-(Qp x-x^2/2)/x^2+
  2*∫ t:ℝ in Io x,(Qp t-t^2/2)/t^3:=by
 let E:ℝ→ℝ:=fun u=>Qp u-u^2/2
 have hgl:∀ a b:ℝ,E b-E a=∫ u:ℝ in a..b,(Qb u-u):=fun a b=>by
  have h1:=QaG a b
  have h2:∫ u:ℝ in a..b,u=b^2/2-a^2/2:=by rw [integral_id]; ring
  have hid:It (fun u:ℝ=>u) Me a b:=c1.intervalIntegrable a b
  rw [i6 (Qz.intervalIntegrable (μ:=Me)) hid,h2]
  dsimp only [E]; linarith
 have hft:∀ a b:ℝ,0<a→a≤b→
  ∫ t:ℝ in a..b,(2:ℝ)/t^3=1/a^2-1/b^2:=fun a b ha hab=>by
  have hd:∀ t∈uc a b,Ha (fun u:ℝ=>-(1/u^2)) (2/t^3) t:=fun t ht=>by
   rw [uI hab] at ht
   have ht0:t≠0:=(ha.trans_le ht.1).ne'
   have hpow:Ha (fun u:ℝ=>u^2) (2*t) t:=by
    simpa using (aa t).fun_pow 2
   have hinv:=(hpow.inv (pw 2 ht0)).fun_neg
   refine hinv.congr_of_eventuallyEq (Fi fun u=>by simp [oe]) |>.congr_deriv ?_
   field_simp [ht0]
  have hc:Co (fun t:ℝ=>(2:ℝ)/t^3) (uc a b):=by
   rw [uI hab]
   exact cO.div (c0.pow 3) fun t ht=>pw 3 (ha.trans_le ht.1).ne'
  rw [il hd hc.intervalIntegrable]; ring
 have hmu:Co E (Set.Ici (0:ℝ)):=by
  intro u hu
  have h1:ContinuousWithinAt Qp (Set.Ici 0) u:=by
   have hc:Cn (fun v:ℝ=>∫ s:ℝ in (0:ℝ)..v,Qb s):=
    intervalIntegral.continuous_primitive (fun a b=>Qz.intervalIntegrable) 0
   exact hc.continuousWithinAt
  exact h1.sub ((c1.pow 2).div_const 2).continuousWithinAt
 have hd3:In (fun t:ℝ=>E t/t^3) (Io x):=by
  have har:Measurable (fun t:ℝ=>E t/t^3):=by
   have hc:Cn Qp:=
    intervalIntegral.continuous_primitive (fun a b=>Qz.intervalIntegrable) 0
   exact (hc.sub ((c1.pow 2).div_const 2)).measurable.div (measurable_id.pow_const 3)
  have hcA:In (fun t:ℝ=>E t/t^3) (Io 3000):=by
   have has:=ir (by norm_num : -(3/2 : ℝ)< -1) (by norm_num : (0 : ℝ)<3000)
   refine has.mono' har.aestronglyMeasurable ?_
   filter_upwards [ar me] with t ht
   have ht0:0<t:=by linarith [show (3000 : ℝ)<t from ht]
   rw [nr,abs_div,ab (pow_pos ht0 3)]
   calc |E t| /t^3≤t^((3:ℝ)/2)/t^3:=
         dd (QM hRH (le_of_lt ht)) (pe ht0.le 3)
    _=t^(-(3/2:ℝ)):=by
         rw [←rt t 3,←rb ht0]; norm_num
  by_cases hx3:3000≤x
  ·exact hcA.mono_set (Ii hx3)
  ·push Not at hx3
   have hti:In (fun t:ℝ=>E t/t^3) (ic x 3000):=by
    have hc:Co (fun t:ℝ=>E t/t^3) (I1 x 3000):=
     (hmu.mono fun t ht=>show (0:ℝ)≤t by linarith [ht.1,hx]).div (c0.pow 3)
      fun t ht=>pw 3 (show (0:ℝ)<t by linarith [ht.1,hx]).ne'
    exact (hc.integrableOn_Icc).mono_set Il
   refine (hti.union hcA).mono_set fun t ht=>?_
   by_cases ht3:t≤3000
   ·exact Oi ⟨ht,ht3⟩
   ·exact Or.inr (lt_of_not_ge ht3)
 have hbM:∀ M:ℝ,x<M→
  ∫ u:ℝ in x..M,(Qb u-u)/u^2=
   E M/M^2-E x/x^2+2*∫ t:ℝ in x..M,E t/t^3:=fun M hxM=>by
  let K:ℝ×ℝ→ℝ:=fun p=>if p.1≤p.2 then (Qb p.1-p.1)*(2/p.2^3) else 0
  have hmy:Measurable K:=by
   refine Measurable.ite (measurableSet_le measurable_fst measurable_snd) ?_ measurable_const
   exact ((Qz.measurable.comp measurable_fst).sub measurable_fst).mul
    (measurable_const.div ((measurable_snd).pow_const 3))
  have hcW:In K (ic x M×ˢ ic x M) (Me.prod Me):=by
   let C:ℝ:=(Qb M+M)*2
   have hjz:(Me.prod Me) (ic x M×ˢ ic x M)<⊤:=by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top (by simp) (by simp)
   refine (integrableOn_const (C:=C) hjz.ne).mono' hmy.aestronglyMeasurable ?_
   filter_upwards [ar (ma.prod ma)] with p hp
   dsimp only [K]
   split_ifs
   ·rw [nr,au,abs_div,ab (by norm_num : (0 : ℝ)<2),
     ab (pow_pos (show (0:ℝ)<p.2 by linarith [hp.2.1,hx]) 3)]
    have h1: |Qb p.1-p.1| ≤Qb M+M:=by
     have hnn:=Qam p.1
     have hao:=Qz hp.1.2
     rw [al]; constructor<;>linarith [hp.1.1,hp.1.2,hx]
    have h2:2/p.2^3≤2:=by
     have hp2:1≤p.2:=by linarith [hp.2.1,hx]
     have:1≤p.2^3:=one_le_pow₀ hp2
     exact (df (by positivity)).mpr (by linarith)
    exact m2 h1 h2
     (dn (by norm_num) (pe (by linarith [hp.2.1,hx]) 3))
     (add_nonneg (Qam M) (by linarith))
   ·rw [norm_zero]; exact mg (add_nonneg (Qam M) (by linarith)) (by norm_num)
  have hh6:∫ u:ℝ in ic x M,∫ t:ℝ in ic x M,K (u,t)=
   ∫ t:ℝ in ic x M,∫ u:ℝ in ic x M,K (u,t):=by
   rw [In,←Measure.prod_restrict] at hcW
   exact MeasureTheory.integral_integral_swap hcW
  have hkW:∫ u:ℝ in ic x M,∫ t:ℝ in ic x M,K (u,t)=
   (∫ u:ℝ in x..M,(Qb u-u)/u^2)-(E M-E x)/M^2:=by
   have hbk:∀ u∈ic x M,
    ∫ t:ℝ in ic x M,K (u,t)=(Qb u-u)*(1/u^2-1/M^2):=fun u hu=>by
    have heg:∫ t:ℝ in ic x M,K (u,t)=
     ∫ t:ℝ in ic u M,(Qb u-u)*(2/t^3):=by
     have hE:ic u M⊆ic x M:=Set.Ioc_subset_Ioc_left hu.1.le
     rw [←i3 ma,←i3 ma]
     refine integral_congr_ae ?_
     have hae:∀ᵐ t:ℝ,t≠u:=by
      rw [ae_iff]; simp [measure_singleton]
     filter_upwards [hae] with t htu
     by_cases htM:t∈ic x M
     ·by_cases hho:u<t
      ·simp [ia,htM,show t∈ic u M from ⟨hho,htM.2⟩,K,hho.le]
      ·have hle:¬u≤t:=fun h=>hho (lt_of_le_of_ne h htu.symm)
       simp [ia,htM,show t∉ic u M from fun h=>hho h.1,K,hle]
     ·simp [ia,htM,show t∉ic u M from fun h=>htM (hE h)]
    rw [heg,ig,←i2 hu.2,
     hft u M (by linarith [hu.1]) hu.2]
   rw [se ma hbk,←i2 hxM.le]
   have h1:It (fun u:ℝ=>(Qb u-u)/u^2) Me x M:=by
    rw [i8 hxM.le]
    exact (QK hRH x hx).mono_set Iu
   have h2:It (fun u:ℝ=>(Qb u-u)/M^2) Me x M:=
    ((Qz.intervalIntegrable (μ:=Me)).sub
     ((c1:Cn (fun u:ℝ=>u)).intervalIntegrable x M)).div_const _
   have he9:∀ u:ℝ,(Qb u-u)*(1/u^2-1/M^2)=
    (Qb u-u)/u^2-(Qb u-u)/M^2:=fun u=>by ring
   simp_rw [he9]
   rw [i6 h1 h2,intervalIntegral.integral_div,hgl x M]
  have hlE:∫ t:ℝ in ic x M,∫ u:ℝ in ic x M,K (u,t)=
   2*(∫ t:ℝ in x..M,E t/t^3)-E x*(1/x^2-1/M^2):=by
   have hbk:∀ t∈ic x M,
    ∫ u:ℝ in ic x M,K (u,t)=(E t-E x)*(2/t^3):=fun t ht=>by
    have heg:∫ u:ℝ in ic x M,K (u,t)=
     ∫ u:ℝ in ic x t,(Qb u-u)*(2/t^3):=by
     have hE:ic x t⊆ic x M:=Set.Ioc_subset_Ioc_right ht.2
     rw [←i3 ma,←i3 ma]
     refine integral_congr_ae (Fi fun u=>?_)
     by_cases huM:u∈ic x M
     ·by_cases hut:u≤t
      ·simp [ia,huM,show u∈ic x t from ⟨huM.1,hut⟩,K,hut]
      ·simp [ia,huM,show u∉ic x t from fun h=>hut h.2,K,hut]
     ·simp [ia,huM,show u∉ic x t from fun h=>huM (hE h)]
    rw [heg,integral_mul_const,←i2 ht.1.le,←hgl x t]
   rw [se ma hbk,←i2 hxM.le]
   have h1:It (fun t:ℝ=>2*(E t/t^3)) Me x M:=by
    rw [i8 hxM.le]
    exact (hd3.mono_set Iu).const_mul 2
   have h2:It (fun t:ℝ=>E x*(2/t^3)) Me x M:=by
    have hc:Co (fun t:ℝ=>E x*(2/t^3)) (uc x M):=by
     rw [uI hxM.le]
     exact cO.mul (cO.div (c0.pow 3)
      fun t ht=>pw 3 (by linarith [ht.1]))
    exact hc.intervalIntegrable
   have he9:∀ t:ℝ,(E t-E x)*(2/t^3)=2*(E t/t^3)-E x*(2/t^3):=fun t=>by ring
   simp_rw [he9]
   rw [i6 h1 h2,i1,
    i1,hft x M (by linarith) hxM.le]
  have hEq:(∫ u:ℝ in x..M,(Qb u-u)/u^2)-(E M-E x)/M^2=
   2*(∫ t:ℝ in x..M,E t/t^3)-E x*(1/x^2-1/M^2):=by
   rw [←hkW,hh6,hlE]
  linarith [show (E M-E x)/M^2-E x*(1/x^2-1/M^2)=E M/M^2-E x/x^2 by ring]
 have hdm:Te (fun M:ℝ=>∫ u:ℝ in x..M,(Qb u-u)/u^2) aT (𝓝 (Qau x)):=
  i7 x (QK hRH x hx) tendsto_id
 have hnj:Te (fun M:ℝ=>E M/M^2) aT (𝓝 0):=by
  refine s6 (a:=fun M:ℝ=>M^(-(1/2:ℝ))) ?_
   (tp (by norm_num : (0 : ℝ)<1/2))
  filter_upwards [ee (3000:ℝ)] with M hM
  have hM0:0<M:=by linarith
  rw [nr,abs_div,ab (sq_pos_of_pos hM0)]
  calc |E M| /M^2≤M^((3:ℝ)/2)/M^2:=
        dd (QM hRH hM) (sq_nonneg M)
   _=M^(-(1/2:ℝ)):=by rw [←rt M 2,←rb hM0]; norm_num
 have hlw:Te (fun M:ℝ=>∫ t:ℝ in x..M,E t/t^3) aT
  (𝓝 (∫ t:ℝ in Io x,E t/t^3)):=
  i7 x hd3 tendsto_id
 have hbV:Te (fun M:ℝ=>∫ u:ℝ in x..M,(Qb u-u)/u^2) aT
  (𝓝 (0-E x/x^2+2*∫ t:ℝ in Io x,E t/t^3)):=
  ((hnj.sub te).add (te.mul hlw)).congr'
   (by filter_upwards [eventually_gt_atTop x] with M hM; exact (hbM M hM).symm)
 have hay:=td hdm hbV
 dsimp only [E] at hay
 rw [hay,zero_sub,neg_div]
private lemma integral_Ioi_cpow_of_lt {a:ℂ} (ha:a.re< -1) {c:ℝ} (hc:0<c):
 ∫ t:ℝ in Io c,(t:ℂ)^a=-(c:ℂ)^(a+1)/(a+1):=by
 have ha1:a+1≠0:=fun h=>by
  have:=cn r7 h; simp at this; linarith
 have hd:∀ t∈Set.Ici c,Ha (fun u:ℝ=>(u:ℂ)^(a+1)/(a+1)) ((t:ℂ)^a) t:=by
  intro t ht
  have ht0:0<t:=hc.trans_le ht
  have h1:=(hasDerivAt_ofReal_cpow_const ht0.ne' ha1).div_const (a+1)
  exact h1.congr_deriv (by rw [add_sub_cancel_right,m7 _ ha1])
 have ht:Te (fun t:ℝ=>(t:ℂ)^(a+1)/(a+1)) aT (𝓝 (0/(a+1))):=by
  refine Tendsto.div_const ?_ _
  rw [tz]
  have hay:Te (fun t:ℝ=>t^(a+1).re) aT (𝓝 0):=by
   have hbi:0< -(a+1).re:=by simp; linarith
   simpa using tp hbi
  refine hay.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht0
  exact (nc ht0 _).symm
 have h:=integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_Ioi_cpow_of_lt ha hc) ht
 simpa [neg_div,zero_div,zero_sub] using h
private lemma Qb1 {x:ℝ} (hx0:0<x) (ρ:ℂ):
 Set.EqOn (fun t:ℝ=>(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3)
  (fun t:ℝ=>((Qa ρ:ℂ)/(ρ*(ρ+1)))*(t:ℂ)^(ρ-2)) (Io x):=fun t ht=>by
 have ht0:(t:ℂ)≠0:=oR.mpr (hx0.trans ht).ne'
 have hbG:(t:ℂ)^(ρ+1)/(t:ℂ)^3=(t:ℂ)^(ρ-2):=by
  rw [show (t:ℂ)^3=(t:ℂ)^(3:ℂ) by
   rw [show (3:ℂ)=((3:ℕ):ℂ) by norm_num,Complex.cpow_natCast],
   ←Complex.cpow_sub _ _ ht0]; congr 1; ring
 dsimp only; rw [←hbG]; ring
private lemma Qaf (hRH:Ri) (ρ:ℂ) {t:ℝ} (ht0:0<t):
 ‖(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3‖≤
  ((Qa ρ:ℝ)/‖ρ‖^2)*t^(-(3/2:ℝ)):=by
 by_cases hm:Qa ρ=0
 ·simp [hm]
 ·have hre:=Qo hRH ((Qk ρ).mp (po hm))
  have hge:‖ρ‖≤‖ρ+1‖:=(sq_le_sq₀ (nn _) (nn _)).mp (by
   rw [←nS,←nS,nq,
    nq]; simp [hre]; nlinarith)
  have hρ_pos:0<‖ρ‖:=norm_pos_iff.mpr fun h=>by rw [h] at hre; norm_num at hre
  rw [nm,nm,n0,n0,nC,
   nc ht0,norm_pow,na,nr,
   ab ht0,show (ρ+1).re=(3:ℝ)/2 by simp [hre]; norm_num]
  have hmF:t^((3:ℝ)/2)/t^3=t^(-(3/2:ℝ)):=by
   rw [←rt t 3,←rb ht0]; norm_num
  calc (Qa ρ:ℝ)*t^((3:ℝ)/2)/(‖ρ‖*‖ρ+1‖)/t^3=((Qa ρ:ℝ)/(‖ρ‖*‖ρ+1‖))*(t^((3:ℝ)/2)/t^3):=by ring
   _≤((Qa ρ:ℝ)/(‖ρ‖*‖ρ‖))*t^(-(3/2:ℝ)):=by rw [hmF]; gcongr
   _=((Qa ρ:ℝ)/‖ρ‖^2)*t^(-(3/2:ℝ)):=by rw [sq]
private lemma QaD (hRH:Ri) {x:ℝ} (hx0:0<x) (ρ:ℂ):
 In (fun t:ℝ=>(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3)
  (Io x):=by
 by_cases hm:Qa ρ=0
 ·simp [hm]
 ·have hre:=Qo hRH ((Qk ρ).mp (po hm))
  exact IntegrableOn.congr_fun
   ((integrableOn_Ioi_cpow_of_lt (a:=ρ-2) (by rw [s4,hre]; norm_num) hx0).const_mul
    ((Qa ρ:ℂ)/(ρ*(ρ+1))))
   (fun t ht=>(Qb1 hx0 ρ ht).symm) me
private lemma Qb6 (hRH:Ri) {x:ℝ} (hx:1≤x):
 In (fun t:ℝ=>
  (∑' ρ:ℂ,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(t:ℂ)^3) (Io x):=by
 have hx0:0<x:=by linarith
 let Qal:ℂ→ℝ→ℂ:=fun ρ t=>
  (Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3
 have har:AE (fun t:ℝ=>
  (∑' ρ:ℂ,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(t:ℂ)^3)
  (Me.restrict (Io x)):=by
  let Fk:ℕ→ℝ→ℂ:=fun k t=>
   ∑ ρ∈(Qc 0 k).toFinset,Qal ρ t
  have hrs:∀ k:ℕ,AE (Fk k) (Me.restrict (Io x)):=fun k=>
   Finset.aestronglyMeasurable_fun_sum _ fun ρ _=>(QaD hRH hx0 ρ).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae aT hrs ?_
  filter_upwards [ar me] with t ht
  have ht0:0<t:=hx0.trans ht
  have hff:Su (fun ρ:ℂ=>Qal ρ t):=
   ob (Qy.mul_right (t^(-(3/2:ℝ))))
    fun ρ=>Qaf hRH ρ ht0
  rw [show (∑' ρ:ℂ,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(t:ℂ)^3=
   ∑' ρ:ℂ,Qal ρ t by dsimp only [Qal]; rw [tsum_div_const]]
  rw [ta]
  intro ε hε
  obtain ⟨A,hA⟩:=(ta.mp hff.hasSum) ε hε
  obtain ⟨K,hK⟩:∃ K:ℕ,∀ ρ∈A,‖ρ‖≤(K:ℝ):=by
   by_cases hne:A.Nonempty
   ·obtain ⟨M,hM⟩:=exists_nat_gt (A.sup' hne fun ρ=>‖ρ‖)
    exact ⟨M,fun ρ hρ=>(Finset.le_sup' (f:=fun ρ=>‖ρ‖) hρ).trans hM.le⟩
   ·rw [np] at hne; exact ⟨0,by simp [hne]⟩
  refine ⟨K,fun k hk=>?_⟩
  let Bk:=(Qc 0 k).toFinset
  have hEq:Fk k t=∑ ρ∈Bk∪A,Qal ρ t:=by
   dsimp only [Fk]
   refine s5 Finset.subset_union_left fun ρ hU hnot=>?_
   rcases Finset.mem_union.mp hU with hB | hAm
   ·exact absurd hB hnot
   ·by_cases hm:Qa ρ=0
    ·simp [Qal,hm]
    ·exfalso; apply hnot
     refine (mF _).mpr ⟨?_,po hm⟩
     rw [md,ds]
     exact (hK ρ hAm).trans (by exact_mod_cast hk)
  rw [hEq]; exact hA (Bk∪A) Finset.subset_union_right
 have has:=(ir (by norm_num : -(3/2 : ℝ)< -1) hx0).const_mul (49/1000:ℝ)
 refine has.mono' har ?_
 filter_upwards [ar me] with t ht
 have ht0:0<t:=hx0.trans ht
 have hjf:=Qy.mul_right (t^(-(3/2:ℝ)))
 have hns:=hjf.of_nonneg_of_le (fun _=>nn _) (fun ρ=>Qaf hRH ρ ht0)
 rw [show (∑' ρ:ℂ,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(t:ℂ)^3=
  ∑' ρ:ℂ,Qal ρ t by dsimp only [Qal]; rw [tsum_div_const]]
 calc ‖∑' ρ:ℂ,Qal ρ t‖≤∑' ρ:ℂ,((Qa ρ:ℝ)/‖ρ‖^2)*t^(-(3/2:ℝ)):=
       (nt hns).trans (ts (fun ρ=>Qaf hRH ρ ht0) hns hjf)
  _=(∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2)*t^(-(3/2:ℝ)):=tsum_mul_right
  _≤(49/1000:ℝ)*t^(-(3/2:ℝ)):=by gcongr; exact (Qav hRH).le
private lemma Qco (hRH:Ri) {x:ℝ} (hx:1≤x):
 Su (fun ρ:ℂ=>∫ t:ℝ in Io x,
  ‖(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3‖)∧
 ∫ t:ℝ in Io x,
  (∑' ρ:ℂ,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(t:ℂ)^3=
  ∑' ρ:ℂ,∫ t:ℝ in Io x,
   (Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3:=by
 have hx0:0<x:=by linarith
 let Z:Set ℂ:={ρ:ℂ | 0<Qa ρ}
 have hkG:Z.Countable:=by
  have hE:Z⊆⋃ n:ℕ,{ρ∈cd (0:ℂ) (n:ℝ) | 0<Qa ρ}:=fun ρ hρ=>
   Set.mem_iUnion.mpr ⟨⌈‖ρ‖⌉₊,⟨by rw [md,ds]; exact Nat.le_ceil ‖ρ‖,hρ⟩⟩
  exact (Set.countable_iUnion fun n:ℕ=>(Qc 0 (n:ℝ)).countable).mono hE
 have:Countable Z:=hkG.to_subtype
 have hbv:Su (fun ρ:ℂ=>∫ t:ℝ in Io x,
  ‖(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3‖):=by
  have hiN:=ir (by norm_num : -(3/2 : ℝ)< -1) hx0
  have hi6:∫ t:ℝ in Io x,t^(-(3/2:ℝ))=2*(s0 x)⁻¹:=by
   rw [integral_Ioi_rpow_of_lt (by norm_num : -(3/2 : ℝ)< -1) hx0]
   rw [show -(3/2:ℝ)+1=-(1/2:ℝ) by norm_num,rn hx0.le,←sw]; ring
  refine (Qy.mul_right (2*(s0 x)⁻¹)).of_nonneg_of_le
   (fun _=>setIntegral_nonneg me fun _ _=>nn _) fun ρ=>?_
  calc ∫ t:ℝ in Io x,‖(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3‖≤∫ t:ℝ in Io x,((Qa ρ:ℝ)/‖ρ‖^2)*t^(-(3/2:ℝ)):=
        sI (QaD hRH hx0 ρ).norm (hiN.const_mul _) me
         fun t ht=>Qaf hRH ρ (hx0.trans ht)
   _=((Qa ρ:ℝ)/‖ρ‖^2)*(2*(s0 x)⁻¹):=by rw [ig,hi6]
 refine ⟨hbv,?_⟩
 have hoo:=MeasureTheory.integral_tsum_of_summable_integral_norm
  (fun ρ:Z=>QaD hRH hx0 ρ.1) (hbv.subtype Z)
 rw [←tsum_subtype_eq_of_support_subset (s:=Z)
  (f:=fun ρ:ℂ=>∫ t:ℝ in Io x,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3)
  (fun ρ hρ=>by
   simp only [Function.mem_support] at hρ
   exact po fun h=>hρ (by simp [h])),hoo]
 refine se me fun t _=>?_
 rw [tsum_subtype_eq_of_support_subset (s:=Z)
  (f:=fun ρ:ℂ=>(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3)
  (fun ρ hρ=>by
   simp only [Function.mem_support] at hρ
   exact po fun h=>hρ (by simp [h])),tsum_div_const]
private lemma QcZ (hRH:Ri) {x:ℝ} (hx:1≤x):
 (∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(x:ℂ)^2-
  2*∫ t:ℝ in Io x,
   (∑' ρ:ℂ,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1)))/(t:ℂ)^3=
  ∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1)):=by
 have hx0:0<x:=by linarith
 obtain ⟨hbv,ho8⟩:=Qco hRH hx
 have hf7:∀ ρ:ℂ,
  ∫ t:ℝ in Io x,(Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3=
   -(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ+1)*(ρ-1)):=fun ρ=>by
  by_cases hm:Qa ρ=0
  ·simp [hm]
  ·have hre:=Qo hRH ((Qk ρ).mp (po hm))
   have hha:(ρ-2).re< -1:=by rw [s4,hre]; norm_num
   rw [se me (Qb1 hx0 ρ),ig,
    integral_Ioi_cpow_of_lt hha hx0,show ρ-2+1=ρ-1 by ring,
    div_mul_div_comm,mul_neg,←neg_mul]
 have hnl:Su (fun ρ:ℂ=>(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))/(x:ℂ)^2):=by
  have hxc:(x:ℂ)≠0:=oR.mpr hx0.ne'
  have hdiv:∀ a c:ℂ,c≠0→c*(a/c^3)=a/c^2:=fun a c hc=>by field_simp [hc]
  have hty:Su (fun ρ:ℂ=>(x:ℂ)*((Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))/(x:ℂ)^3)):=
   (ob (Qy.mul_right (x^(-(3/2:ℝ))))
    fun ρ=>Qaf hRH ρ hx0).mul_left (x:ℂ)
  exact hty.congr fun ρ=>hdiv _ _ hxc
 have hiA:Su (fun ρ:ℂ=>2*∫ t:ℝ in Io x,
  (Qa ρ:ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))/(t:ℂ)^3):=by
  refine Summable.mul_left 2 (ob hbv fun ρ=>?_)
  exact ni _
 have htD:∀ a b ρ:ℂ,ρ≠0→ρ+1≠0→ρ-1≠0→
  a*b/(ρ*(ρ+1))-2*(-a*b/(ρ*(ρ+1)*(ρ-1)))=a*b/(ρ*(ρ-1)):=
  fun a b ρ h0 h1 hm1=>by field_simp [h0,h1,hm1]; ring
 rw [ho8,←tsum_mul_left,←tsum_div_const,←hnl.tsum_sub hiA]
 refine tsum_congr fun ρ=>?_
 by_cases hm:Qa ρ=0
 ·simp [hm]
 ·have hre:=Qo hRH ((Qk ρ).mp (po hm))
  have hρ0:ρ≠0:=fun h=>by rw [h] at hre; norm_num at hre
  have hρ1:ρ+1≠0:=fun h=>by have:=cn r7 h; simp [hre] at this; norm_num at this
  have hρm1:ρ-1≠0:=fun h=>by have:=cn r7 h; simp [hre] at this; norm_num at this
  have hxc:(x:ℂ)≠0:=oR.mpr hx0.ne'
  have hbG:(x:ℂ)^(ρ+1)/(x:ℂ)^2=(x:ℂ)^(ρ-1):=by
   rw [show (x:ℂ)^2=(x:ℂ)^(2:ℂ) by
    rw [show (2:ℂ)=((2:ℕ):ℂ) by norm_num,Complex.cpow_natCast],
    ←Complex.cpow_sub _ _ hxc]; congr 1; ring
  rw [hf7 ρ,show (Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))/(x:ℂ)^2=
   (Qa ρ:ℂ)*((x:ℂ)^(ρ+1)/(x:ℂ)^2)/(ρ*(ρ+1)) by ring,hbG]
  exact htD _ _ _ hρ0 hρ1 hρm1
theorem Qc2 (hRH:Ri):
 ∀ x:ℝ,6000≤x→
  |Qau x+lg (2*p0)/x| ≤(7/100:ℝ)*(s0 x)⁻¹:=by
 intro x hx
 have hx1:1≤x:=by linarith
 have hx0:0<x:=by linarith
 let E:ℝ→ℝ:=fun u=>Qp u-u^2/2
 let S:ℝ→ℂ:=fun u=>∑' ρ:ℂ,(Qa ρ:ℂ)*(u:ℂ)^(ρ+1)/(ρ*(ρ+1))
 have hbo:l3 (2*p0)=((lg (2*p0):ℝ):ℂ):=by
  rw [←oN,←ou,←oo (by positivity)]
 have hfR:∀ u:ℝ,1≤u→
  (E u:ℂ)=-((lg (2*p0):ℝ):ℂ)*(u:ℂ)-S u+Qs u:=fun u hu=>by
  have h:=Qa2 hRH hu
  rw [hbo] at h
  dsimp only [E,S]; push_cast; linear_combination h
 have hoW:(Qau x:ℂ)=-(E x:ℂ)/(x:ℂ)^2+
  2*∫ t:ℝ in Io x,(E t:ℂ)/(t:ℂ)^3:=by
  have hsl:=Qdu hRH hx1
  have hcast:=cn (Complex.ofReal) hsl
  have heI:((∫ t:ℝ in Io x,E t/t^3:ℝ):ℂ)=
   ∫ t:ℝ in Io x,(E t:ℂ)/(t:ℂ)^3:=
   (integral_ofReal (𝕜:=ℂ) (f:=fun t=>E t/t^3)
    (μ:=Me.restrict (Io x))).symm.trans
    (se me fun t _=>by simp)
  dsimp only [E] at heI ⊢
  rw [Complex.ofReal_add,Complex.ofReal_div,og,Complex.ofReal_pow,
   ou,oN,heI] at hcast
  exact hcast
 have hd5:Set.EqOn (fun t:ℝ=>(-((lg (2*p0):ℝ):ℂ)*(t:ℂ))/(t:ℂ)^3)
  (fun t:ℝ=>(-((lg (2*p0):ℝ):ℂ))*(t:ℂ)^(-2:ℂ)) (Io x):=fun t ht=>by
  have ht0:(t:ℂ)≠0:=oR.mpr (hx0.trans ht).ne'
  dsimp only
  rw [show (-2:ℂ)=((-2:ℤ):ℂ) by norm_num,Complex.cpow_intCast,zpow_neg,zpow_two]
  field_simp [ht0]
 have hdC:In (fun t:ℝ=>(-((lg (2*p0):ℝ):ℂ)*(t:ℂ))/(t:ℂ)^3)
  (Io x):=
  IntegrableOn.congr_fun
   ((integrableOn_Ioi_cpow_of_lt (by norm_num : ((-2 : ℂ)).re< -1) hx0).const_mul
    (-((lg (2*p0):ℝ):ℂ)))
   (fun t ht=>(hd5 ht).symm) me
 have hjM:∫ t:ℝ in Io x,(-((lg (2*p0):ℝ):ℂ)*(t:ℂ))/(t:ℂ)^3=
  -((lg (2*p0):ℝ):ℂ)/(x:ℂ):=by
  rw [se me hd5,ig,
   integral_Ioi_cpow_of_lt (by norm_num : ((-2 : ℂ)).re< -1) hx0]
  have hxC:(x:ℂ)≠0:=oR.mpr hx0.ne'
  rw [show (-2:ℂ)+1=((-1:ℤ):ℂ) by norm_num,Complex.cpow_intCast,zpow_neg_one]
  field_simp [hxC]; ring
 have hfa:In (fun t:ℝ=>S t/(t:ℂ)^3) (Io x):=
  Qb6 hRH hx1
 have hmP:S x/(x:ℂ)^2-2*∫ t:ℝ in Io x,S t/(t:ℂ)^3=
  ∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1)):=
  QcZ hRH hx1
 have hfM:In (fun t:ℝ=>Qs t/(t:ℂ)^3) (Io x):=by
  have hd3:In (fun t:ℝ=>(E t:ℂ)/(t:ℂ)^3) (Io x):=by
   have has:=ir (by norm_num : -(3/2 : ℝ)< -1) hx0
   have hc:Cn Qp:=
    intervalIntegral.continuous_primitive (fun a b=>Qz.intervalIntegrable) 0
   have har:Measurable (fun t:ℝ=>(E t:ℂ)/(t:ℂ)^3):=
    (cf.comp (hc.sub ((c1.pow 2).div_const 2))).measurable.div
     ((cf.measurable).pow_const 3)
   refine has.mono' har.aestronglyMeasurable ?_
   filter_upwards [ar me] with t ht
   have ht0:0<t:=hx0.trans ht
   rw [nm,na,nr,norm_pow,na,nr,
    ab ht0]
   calc |E t| /t^3≤t^((3:ℝ)/2)/t^3:=
         dd (QM hRH (by linarith [show x<t from ht])) (pe ht0.le 3)
    _=t^(-(3/2:ℝ)):=by rw [←rt t 3,←rb ht0]; norm_num
  exact IntegrableOn.congr_fun ((hd3.sub hdC).add hfa) (fun t ht=>by
   simp only [Pi.add_apply,Pi.sub_apply]
   rw [hfR t (by linarith [show x<t from ht])]; dsimp only [S]; ring) me
 have heQ:‖∫ t:ℝ in Io x,Qs t/(t:ℂ)^3‖≤
  (44/3:ℝ)*x^(-(3/2:ℝ)):=by
  have has:=(ir (by norm_num : -(5/2 : ℝ)< -1) hx0).const_mul 22
  have hpt:∀ t∈Io x,‖Qs t/(t:ℂ)^3‖≤22*t^(-(5/2:ℝ)):=fun t ht=>by
   have ht0:0<t:=hx0.trans ht
   rw [nm,norm_pow,na,nr,ab ht0]
   calc ‖Qs t‖/t^3≤(22*s0 t)/t^3:=
         dd (Qa4 (by linarith [show x<t from ht])) (pe ht0.le 3)
    _=22*t^(-(5/2:ℝ)):=by
         rw [sw,mul_div_assoc,←rt t 3,←rb ht0]; norm_num
  calc ‖∫ t:ℝ in Io x,Qs t/(t:ℂ)^3‖≤∫ t:ℝ in Io x,‖Qs t/(t:ℂ)^3‖:=ni _
   _≤∫ t:ℝ in Io x,22*t^(-(5/2:ℝ)):=
        sI hfM.norm has me hpt
   _=22*∫ t:ℝ in Io x,t^(-(5/2:ℝ)):=ig _ _
   _=(44/3:ℝ)*x^(-(3/2:ℝ)):=by
        rw [integral_Ioi_rpow_of_lt (by norm_num : -(5/2 : ℝ)< -1) hx0]
        rw [show -(5/2:ℝ)+1=-(3/2:ℝ) by norm_num]; ring
 have hg9:∫ t:ℝ in Io x,(E t:ℂ)/(t:ℂ)^3=
  (∫ t:ℝ in Io x,(-((lg (2*p0):ℝ):ℂ)*(t:ℂ))/(t:ℂ)^3)-
  (∫ t:ℝ in Io x,S t/(t:ℂ)^3)+
  (∫ t:ℝ in Io x,Qs t/(t:ℂ)^3):=by
  have heq:Set.EqOn (fun t:ℝ=>(E t:ℂ)/(t:ℂ)^3)
   (fun t:ℝ=>(-((lg (2*p0):ℝ):ℂ)*(t:ℂ))/(t:ℂ)^3-
    S t/(t:ℂ)^3+Qs t/(t:ℂ)^3) (Io x):=fun t ht=>by
   dsimp only; rw [hfR t (by linarith [show x<t from ht])]; ring
  have h1:=integral_add (hdC.sub hfa) hfM
  have h2:=ib hdC hfa
  simp only [Pi.sub_apply] at h1
  rw [se me heq]
  exact h1.trans (by rw [h2])
 have hmX:((Qau x+lg (2*p0)/x:ℝ):ℂ)=
  (∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1)))+
   (-Qs x/(x:ℂ)^2+2*∫ t:ℝ in Io x,Qs t/(t:ℂ)^3):=by
  have hxC:(x:ℂ)≠0:=oR.mpr hx0.ne'
  rw [Complex.ofReal_add,Complex.ofReal_div,hoW,hg9,hjM,hfR x hx1]
  have hfZ:-(-((lg (2*p0):ℝ):ℂ)*(x:ℂ))/(x:ℂ)^2+
   2*(-((lg (2*p0):ℝ):ℂ)/(x:ℂ))+
   ((lg (2*p0):ℝ):ℂ)/(x:ℂ)=0:=by field_simp [hxC]; ring
  linear_combination hfZ+hmP
 have hbN: |Qau x+lg (2*p0)/x| =
  ‖(∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1)))+
   (-Qs x/(x:ℂ)^2+2*∫ t:ℝ in Io x,Qs t/(t:ℂ)^3)‖:=by
  rw [←hmX,na,nr]
 rw [hbN]
 have hiz:‖∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1))‖≤
  (49/1000:ℝ)*(s0 x)⁻¹:=by
  have haz:∀ ρ:ℂ,
   ‖(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1))‖≤
    (s0 x)⁻¹*((Qa ρ:ℝ)/‖ρ‖^2):=fun ρ=>by
   by_cases hm:Qa ρ=0
   ·simp [hm]
   ·have hre:=Qo hRH ((Qk ρ).mp (po hm))
    have hkw:‖ρ-1‖=‖ρ‖:=by
     have h1:ρ-1=-(sa ℂ ρ):=Complex.ext (by simp [hre]; norm_num) (by simp)
     rw [h1,norm_neg,Complex.norm_conj]
    rw [nm,n0,n0,nC,nc hx0,
     hkw,show (ρ-1).re=-(1/2:ℝ) by simp [hre]; norm_num,
     rn hx0.le,←sw,sq]
    exact le_of_eq (by ring)
  have has:=Qy.mul_left (s0 x)⁻¹
  have hns:=has.of_nonneg_of_le (fun _=>nn _) haz
  calc ‖∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ-1)/(ρ*(ρ-1))‖≤∑' ρ:ℂ,(s0 x)⁻¹*((Qa ρ:ℝ)/‖ρ‖^2):=
        (nt hns).trans (ts haz hns has)
   _=(s0 x)⁻¹*∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2:=tsum_mul_left
   _≤(s0 x)⁻¹*(49/1000:ℝ):=by gcongr; exact (Qav hRH).le
   _=(49/1000:ℝ)*(s0 x)⁻¹:=by ring
 have hnt:‖-Qs x/(x:ℂ)^2+2*∫ t:ℝ in Io x,Qs t/(t:ℂ)^3‖≤
  (154/18000:ℝ)*(s0 x)⁻¹:=by
  have hru:x^(-(3/2:ℝ))=x⁻¹*(s0 x)⁻¹:=by
   rw [show -(3/2:ℝ)=-1+-(1/2:ℝ) by norm_num,ro hx0,
    Real.rpow_neg_one,rn hx0.le,←sw]
  have h1:‖-Qs x/(x:ℂ)^2‖≤22*x^(-(3/2:ℝ)):=by
   rw [nm,norm_neg,norm_pow,na,nr,ab hx0]
   calc ‖Qs x‖/x^2≤(22*s0 x)/x^2:=
         dd (Qa4 hx1) (sq_nonneg x)
    _=22*x^(-(3/2:ℝ)):=by
         rw [sw,mul_div_assoc,←rt x 2,←rb hx0]; norm_num
  have h2:‖(2:ℂ)*∫ t:ℝ in Io x,Qs t/(t:ℂ)^3‖≤
   (88/3:ℝ)*x^(-(3/2:ℝ)):=by
   rw [n0,Complex.norm_ofNat]; linarith [heQ]
  calc ‖-Qs x/(x:ℂ)^2+2*∫ t:ℝ in Io x,Qs t/(t:ℂ)^3‖≤22*x^(-(3/2:ℝ))+(88/3:ℝ)*x^(-(3/2:ℝ)):=
        (nd _ _).trans (add_le_add h1 h2)
   _=(154/3:ℝ)*x⁻¹*(s0 x)⁻¹:=by rw [hru]; ring
   _≤(154/3:ℝ)*(6000:ℝ)⁻¹*(s0 x)⁻¹:=by gcongr
   _=(154/18000:ℝ)*(s0 x)⁻¹:=by ring
 exact (nd _ _).trans (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg x)])
end OMA.RobinHadamard
open Real
open scoped ArithmeticFunction.sigma
namespace OMA.RobinGlue
lemma Qc6 {k d:ℕ} {x:ℝ} (hd:d≠0) (hx:0≤x)
 (h:(2.7183:ℝ)^k<x^d):ep ((k:ℝ)/d)<x:=by
 by_contra h'
 push Not at h'
 have hpow:=pow_le_pow_left₀ hx h' d
 rw [←exp_nat_mul] at hpow
 have ident:(d:ℝ)*((k:ℝ)/d)=k:=by field_simp
 rw [ident,show ep (k:ℝ)=ep 1^k by simp] at hpow
 have he:ep 1≤2.7183:=by linarith [el]
 exact (not_lt_of_ge (hpow.trans (pow_le_pow_left₀ (eo _).le he k))) h
lemma consts {n:ℕ} (hn:5040<n):
 (44:ℝ)/25<ep eu∧(32:ℝ)/15<lg (lg (n:ℝ)):=by
 have hr:(5:ℚ)<ag 83:=by norm_num
 have hhx:(5:ℝ)<(ag 83:ℝ):=by exact_mod_cast hr
 have hγ:(ag 83:ℝ)-lg 84<eu:=by
  simpa only [eulerMascheroniSeq,Nat.cast_ofNat,show (83:ℝ)+1=84 by norm_num] using
   eulerMascheroniSeq_lt_eulerMascheroniConstant 83
 have he:=exp_lt_exp.mpr ((sub_lt_sub_right hhx (lg 84)).trans hγ)
 rw [exp_sub,exp_log (by norm_num : (0 : ℝ)<84)] at he
 have hpow:(2.718:ℝ)^5≤ep 5:=by
  rw [show ep 5=ep 1^5 by simp]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [en]) 5
 have h₁:ep ((32:ℝ)/15)<17/2:=
  Qc6 (k:=32) (d:=15) (by decide) (by norm_num) (by norm_num)
 have h₂:ep ((17:ℝ)/2)<5040:=
  Qc6 (k:=17) (d:=2) (by decide) (by norm_num) (by norm_num)
 have hn':(5040:ℝ)<n:=by exact_mod_cast hn
 have hag:(17:ℝ)/2<lg (n:ℝ):=(lt_log_iff_exp_lt (by positivity)).mpr (h₂.trans hn')
 refine ⟨by norm_num at hpow; linarith,(lt_log_iff_exp_lt (by linarith)).mpr (h₁.trans hag)⟩
theorem Qdz
 (F:∀ n>5040,Even n→2*n<σ 1 n→
  (σ 1 n:ℝ)<ep eu*n*lg (lg n)):
 ∀ n>5040,(σ 1 n:ℝ)<ep eu*n*lg (lg n):=by
 intro n hn
 obtain ⟨hg,hl⟩:=consts hn
 have hn':(5040:ℝ)<n:=by exact_mod_cast hn
 by_cases hs:(σ 1 n:ℝ)≤15/4*n
 ·have p:(15:ℝ)/4<ep eu*lg (lg n):=by nlinarith
  nlinarith [mh p (by linarith : (0:ℝ)<n)]
 push Not at hs
 rcases Nat.even_or_odd n with he | ho
 ·exact F n hn he (by exact_mod_cast (show (2*n:ℝ)<σ 1 n by linarith))
 ·have hc:Nat.Coprime 2 n:=(Nat.coprime_two_left).2 ho
  have h2:σ 1 (2*n)=3*σ 1 n:=by
   rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc]; congr 1
  have hF:=F (2*n) (by omega) (even_two_mul n) (by
   rw [h2]; exact_mod_cast (show (2*(2*n):ℝ)<3*σ 1 n by linarith))
  rw [h2] at hF; push_cast at hF
  have hlp:0<lg (n:ℝ):=l0 (by linarith)
  have hL:lg (lg (2*n:ℝ))≤lg 2+lg (lg n):=by
   rw [←l5 (by norm_num) hlp.ne']
   have:(0:ℝ)<lg (2*n):=l0 (by linarith)
   apply ll this
   rw [l5 (by norm_num) (by linarith)]
   linarith [ll (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤n by linarith)]
  have l2:=l7
  have hp:(0:ℝ)<ep eu*n:=by positivity
  have B:=mf (show lg (lg (2*n:ℝ))≤3/2*lg (lg n) by linarith) hp.le
  nlinarith
end OMA.RobinGlue
theorem OMA.solution : type_of% @RiemannHypothesis.robin_criterion :=
 ⟨fun h=>OMA.RobinGlue.Qdz (OMA.RobinCA.Qb8
  (OMA.RobinHadamard.Qbo h) (OMA.RobinHadamard.QK h)
  (OMA.RobinHadamard.Qc2 h) (OMA.RobinConverse.QcM
   (OMA.RobinHadamard.Qbo h) (OMA.RobinHadamard.QK h))),
  OMA.RobinConverse.Qdd⟩
