import OMAStatements.S_mo_179717

-- Disproof of mo-179717
-- Credit: @Qwert-ly, @yxchen-leo

open MeasureTheory ProbabilityTheory Filter Topology BigOperators
open scoped ENNReal NNReal Classical
open OMA.S_mo_179717
open _root_ renaming Nat->O,Int->V,Real->J,ENNReal->Y,NNReal->U0
open OMA.S_mo_179717 renaming Vertex->Vx,Plane->Pl
open Bornology renaming IsBounded->Hk
open Equiv renaming piEquivPiSubtypeProd->BB,tsum_eq->BE,coe_fn_symm_mk->BK,Perm->FR,apply_symm_apply->G2,prod_comp->Ge,coe_fn_mk->GQ,sum_comp->HQ,toEmbedding_apply->LL
open EuclideanSpace renaming norm_eq->AK,proj->BY,inner_eq_star_dotProduct->HX
open Filter renaming Tendsto->Dy,atTop->Ff
open Function renaming Injective->A6,iterate_succ_apply'->D3,onFun->Gk,comp_apply->Hs,comp_def->HR
open MeasureTheory renaming Measure->M,MeasurePreserving->At,volume->AF,measure_biUnion_finset->Bc,measurePreserving_fst->Br,IsProbabilityMeasure->Bz,measure_univ->BH,IntegrableOn->Dg,measure_mono->Dv,measure_iUnion->Fm,measure_ne_top->FH,measurePreserving_snd->FP,lintegral_countable'->GM,measure_biUnion_finset_le->GY,measure_add_measure_compl->GZ,ofReal_integral_eq_lintegral_ofReal->H6,measurePreserving_piFinSuccAbove->HB,ae_all_iff->HD,lintegral_const_mul->HY,setLIntegral_const->Kd,integral_const_mul->Ke,setLIntegral_le_lintegral->Kj,measure_iUnion_le->Km,measure_empty->Kv,setLIntegral_mono'->Lm,ae_of_all->LE
open MeasureTheory.Measure renaming infinitePi->Af,pi->Ai,map_apply->B4,infinitePi_pi->BA,restrict_apply->BZ,prod_prod->Fb,pi_pi->Fo,ext_of_singleton->FJ,pi_singleton->Gn,eq_infinitePi->Hb,prod_apply->HH,real->Kc,map_map->Kg,infinitePi_map_eval->Lk,pi_eq->Lz,map_snd_prod->LW,sum_apply->Mp,map_congr->Mq,sum->Nd,ext->Nf
open Metric renaming ball->Q,mem_ball->D5,ball_subset_closedBall->F9,isBounded_ball->Kr,isBounded_closedBall->Ln
open NormedSpace renaming expSeries_div_hasSum_exp->Fa,exp_eq_tsum_div->G1
open OMA.S_mo_179717 renaming Vertex->Z,Plane->D,location->Bn,countPoints->BU,rootUnbounded->Dd,pathDelay->Gb,HasHopRate->Gm
open PiLp renaming norm_apply_le->FA,zero_apply->N7,sub_apply->Nc
open ProbabilityTheory renaming poissonMeasure->N,poissonMeasure_singleton->Bm,iIndepFun_iff_map_fun_eq_pi_map->Do,iIndepFun->Ga
open Sym2 renaming mem_iff->Fq,mem_mk_right->K3,eq_swap->M1,mem_mk_left->N1
open _root_ renaming Fin->I,List->X,Measurable->G,MeasurableSet->B,NNReal->A,Finset->F,Option->W,congrArg->L,measurable_pi_apply->A1,mul_le_mul_of_nonneg_left->A2,measurable_const->A4,mul_le_mul_of_nonneg_right->Aa,continuous_const->Ad,measurableSet_singleton->Ae,measurable_pi_lambda->As,mul_assoc->AA,sq_nonneg->AG,continuous_id->AI,abs_nonneg->AJ,lt_of_lt_of_le->AV,mul_one->Bb,one_mul->Bf,tendsto_const_nhds->Bi,abs_of_nonneg->Bl,mul_comm->Bq,measurable_fst->Bt,add_le_add->Bv,measurable_add_const->By,abs_mul->BD,measurable_snd->BF,mul_one_div->BL,nsmul_eq_mul->BM,le_max_right->BN,abs_of_pos->BP,abs_le->BS,div_le_iff₀->BT,measurableSet_lt->BW,measurableSet_le->BX,div_le_div_of_nonneg_right->D0,true_and->Db,absurd->Di,Sym2->Dp,mul_nonneg->Dq,Fintype->Dx,le_max_left->Dz,decide_eq_true_eq->DB,sq_abs->DF,dist_zero_right->DH,measurableSet_ball->DK,div_mul_eq_mul_div->DL,le_div_iff₀->DN,mul_le_mul->DX,funext_iff->DY,ne_top_of_le_ne_top->F2,Even->F5,if_neg->F6,HasDerivAt->Fc,pow_le_pow_left₀->Fd,if_pos->Fl,MeasurableSpace->Ft,le_rfl->FB,mul_pos->FC,sq_le_sq'->FF,dif_pos->FK,abs_sub_comm->FW,mul_pow->G3,add_zero->G7,Disjoint->G8,Countable->G9,tsum_eq_single->Gc,continuous_apply->Gd,div_nonneg->Gl,zero_mul->Gs,zero_add->Gt,mul_zero->GG,smul_eq_mul->GH,lt_or_gt_of_ne->GI,lt_of_le_of_lt->GJ,isCompact_closedBall->GK,hasDerivAt_id->H5,pow_mul->Hl,div_pos->Hm,measurableSet_Ioi->Hq,measurableSet_Ioc->Hr,pow_nonneg->HC,dif_neg->HI,sq_pos_of_pos->HK,pow_succ->HN,mul_add->K2,abs_add_le->Ka,DecidableEq->Kk,sub_zero->KG,le_trans->KH,congrFun->KI,add_comm->KJ,pow_add->L1,div_pow->Lx,sub_self->M6,add_assoc->MC,neg_neg->ML,measurableSet_eq_fun->N6,not_lt->Ng,sub_nonneg->Nh,one_div->No,mul_neg->Np,abs_neg->Nq,measurableSet_Ico->Nx,not_le->NJ,abs_of_nonpos->NL,one_pos->NM,neg_mul->NN,inv_le_inv₀->NP
open _root_.Bool renaming false_eq_true->MK
open _root_.ENNReal renaming ofReal->E,ofReal_mul->Ab,ofReal_le_ofReal->Aj,tsum_mul_left->AU,ofReal_natCast->B6,tsum_le_tsum->Bj,ofReal_pow->Bo,ofReal_add->Bx,measurable_ofReal->BG,ofReal_prod_of_nonneg->BV,ofReal_ne_top->D6,toReal_ofReal->DU,tsum_sigma'->Fh,tsum_mul_right->Fn,one_ne_top->Fv,prod_ne_top->FU,ofReal_one->FY,mul_ne_top->FZ,tsum_add->Gu,ofReal_toReal->Ha,toReal_mono->KK,ofReal_sub->KP,ofReal_pos->KQ,add_lt_add_of_lt_of_le->KZ,ofReal_tsum_of_nonneg->L4,ofReal_sum_of_nonneg->L9,ofReal_lt_ofReal_iff->La,ofReal_div_of_pos->Lw,natCast_ne_top->LG,tsum_eq_zero->LU,add_left_inj->LV,tsum_prod'->Mg,sum_ne_top->Mh,pow_ne_top->Mi,coe_ne_top->Mj,add_ne_top->Mk
open _root_.Filter renaming eventually_gt_atTop->BR,eventually_atTop->GW,tendsto_atTop->M5
open _root_.Fin renaming sum_univ_two->Bw,prod_univ_succ->D4,ext->DZ,val->G6,cons->Gh,last->Hc,sum_univ_eq_sum_range->K5,val_ne_of_ne->Kh,elim0->Ll,ext_iff->Ls,cons_zero->LN,cons_succ->LO,cases->LX,default_eq_zero->MJ,forall_fin_one->MT,sum_univ_succ->MY,castSucc_succ->MZ,eta->Nz
open _root_.Finset renaming univ->U,mem_filter->C,mem_univ->T,range->S,mem_image->A5,sum_range_succ->A8,prod_congr->A9,sum_congr->Ac,mul_prod_erase->Al,sum_le_sum->Am,mul_sum->Ar,insert_subset_iff->AC,subset_insert->AD,mem_product->AE,mem_insert->AL,sum_add_distrib->AO,card_eq_sum_card_fiberwise->AQ,mem_range->AW,mem_erase->AX,disjoint_left->AY,mem_union_left->B1,subset_union_left->B3,mem_biUnion->B7,sum_const->B8,card_univ->Be,mem_insert_of_mem->Bh,sum_mul->Bk,measurable_sum->BC,mem_Ico->BI,sum_sub_distrib->BJ,prod_mul_distrib->BQ,mem_union_right->D1,mem_insert_self->D2,prod_const->D9,sum_le_sum_of_subset->Da,mem_coe->Df,measurableSet_biInter->Dw,prod_eq_one->DC,single_le_sum->DE,mem_Icc->DM,notMem_empty->DO,abs_sum_le_sum_abs->DV,prod_nonneg->F1,card_image_of_injective->F3,prod_coe_sort->F8,sum_insert->Fe,card_bij->Fg,measurable_prod->Fp,mem_singleton_self->FE,Icc->FL,sum_filter->Gj,sum_div->Gp,prod_pow_eq_pow_sum->Gr,sum_coe_sort->Gz,prod_eq_zero->GA,Ico->GO,mem_subtype->GR,prod_div_distrib->GV,prod_fiberwise_of_maps_to->H4,mem_union->Hi,prod_pos->Hv,empty_subset->Hz,card_le_card->HA,range_mono->HW,mem_of_mem_erase->K8,prod_singleton->Ko,prod_const_one->Kp,card_insert_le->Kq,mem_map->KA,sum_range_one->KB,sum_eq_single->KC,mem_singleton->KD,card_union_le->KE,card_image_le->KF,induction_on->KM,sum_nonneg->KY,sum_comm->Lg,prod_map->Lh,prod_ite->Li,card_image_of_injOn->Lv,card_erase_of_mem->LD,sum_neg_distrib->LJ,ne_of_mem_erase->LK,card_singleton->LS,card_filter_le->LT,nodup_toList->Me,mem_powerset->Mf,univ_unique->Mm,sum_mul_sum->Mn,prod_insert->Mo,mem_toList->MA,card_range->MB,prod_nbij->MI
open _root_.Fintype renaming card->AR,card_fin->Bd,card_subtype->De,sum_option->Fu,sum_prod_type->Fy,mem_piFinset->FG,prod_prod_type->H2,prod_sum->He,piFinset->Hf,prod_option->Hx,card_congr->HG,card_perm->KV,card_pi->L8,equivOfCardEq->LI,equivFin->My,card_coe->Mz
open _root_.Iff renaming rfl->NO
open _root_.Int renaming cast_natCast->Ds,natAbs_of_nonneg->DI,lt_floor_add_one->DJ,floor_le->GE,le_ediv_iff_mul_le->Hg,ediv_lt_iff_lt_mul->Hh,cast_mul->HP,natCast_nonneg->HV,cast_sub->Ku,le_ceil->Lq,cast_le->Lr,cast_add->Mb,natCast_natAbs->MS,cast_zero->Nw,cast_abs->ND
open _root_.List renaming mem_cons_of_mem->A7,mem_toFinset->Ag,mem_cons_self->Ak,mem_filter->AS,length_cons->AZ,length_ofFn->Ba,ofFn->Bs,mem_ofFn->Bu,length_pos_iff->D8,mem_map->Dc,length_map->Dl,foldr_cons->Dm,mem_append->DA,getElem_of_mem->DT,getElem_mem->F4,getLast_eq_getElem->Fi,mem_cons->Fs,nodup_ofFn->FI,toFinset_card_of_nodup->Go,nodup_cons->GT,nodup_nil->H8,nodup_append->H9,map_cons->Hp,mem_of_mem_take->Hw,ext_get->HJ,ofFn_succ->HS,getElem_append_right->K1,getElem_append_left->K7,map_map->Kl,mem_of_mem_drop->KL,get_eq_getElem->KS,sum_cons->KT,map_ofFn->KU,length_append->KX,length_take->Lc,length_drop->Ld,getLast_mem->Le,cons_append->Lf,map_append->Lu,map->LA,Nodup->LB,mem_range->LC,filter_cons_of_pos->LQ,filter_cons_of_neg->LR,getElem_cons_succ->M3,filter_eq_nil_iff->M4,length_singleton->Md,length->Ml,map_congr_left->Mx,toFinset_cons->MF,mem_singleton->MG,map_singleton->MH,getElem_take->MP,getElem_ofFn->MQ,getElem_drop->MR,nodup_range->MV,getLast_map->MW,getElem_map->MX,length_nil->N5,sum_ofFn->Nm,head_mem->Nn,range->NI
open _root_.Measurable renaming ite->FN
open _root_.MeasurableEquiv renaming coe_toLp_symm->GX,piFinSuccAbove->Ky,finTwoArrow->KN
open _root_.MeasurableSet renaming iUnion->Aq,univ_pi->AH,iInter->B5,const->FD,univ->Gv,pi->GU,of_discrete->Ht,empty->Kf
open _root_.NNReal renaming coe_mul->Lt
open _root_.Nat renaming descFactorial->Aw,cast_nonneg->B2,factorial_pos->B9,mul_le_mul_right->Dn,succ_add->Dr,factorial->DP,factorial_succ->F7,add_sub_of_le->Fj,ceil->FQ,find_spec->FV,le_ceil->G4,find->Gw,find_min->GD,add_mul->H3,cast_add->Hd,descFactorial_one->Hj,div_mul_le_self->HL,add_le_add_left->HM,zero_add->HO,sub_add_cancel->HU,cast_one->Kt,descFactorial_succ->Kw,even_or_odd->Kz,lt_floor_add_one->KO,find_min'->KW,succ_mul->L6,mul_comm->L7,factorial_mul_descFactorial->Lj,zero_le->Lo,cast_le->Lp,le_add_left->Ly,cast_ofNat->LF,cast_zero->LM,add_sub_cancel_right->LP,zero_mul->M7,floor_le->M8,cast_mul->M9,card_Ico->Ma,lt_ceil->Mr,div_le_div_right->Mw,div_eq_zero_iff->MD,ceil_lt_add_one->ME,mod_lt->MM,factorial_zero->MO,factorial_one->MU,le_add_right->N4,le_mul_self->Na,div_add_mod->Nb,mul_le_mul->Nk,mul_div_le->Nl,le_floor->NB,cast_sub->NC,mul_pos->NG,le_succ->NH,floor->NK
open _root_.Ne renaming symm->H1
open _root_.Option renaming some->AP,map_some->MN
open _root_.Or renaming inr->Fx,inl->GN
open _root_.Prod renaming ext->An,fst->Bg,snd->DG,mk->DW
open _root_.Real renaming exp->H,sqrt->K,pi->R,exp_pos->Ap,norm_eq_abs->Au,sin->Av,continuous_exp->Ax,cos->AT,exp_add->Bp,exp_nat_mul->D7,pi_ne_zero->Dj,exp_le_exp->Dk,log->Dt,measurable_exp->Du,continuous_sin->DR,continuous_cos->DS,mul_self_sqrt->Fz,pi_pos->FM,sqrt_le_sqrt->FO,sqrt_sq->G5,hasDerivAt_exp->GF,sq_sqrt->H7,exp_zero->Ho,exp_le_one_iff->HE,add_one_le_exp->HF,sum_le_exp_of_nonneg->HZ,hasDerivAt_sin->KR,sin_neg->L2,sqrt_lt_sqrt->L3,sqrt_nonneg->Lb,sqrt_pos->LH,exp_sum->LY,exp_neg->LZ,sin_sq_add_cos_sq->M2,one_le_exp_iff->Mt,norm_of_nonneg->Mu,exp_lt_one_iff->Mv,volume_Ico->N3,exp_bound->N9,sqrt_one->Ni,sqrt_lt'->Nj,log_mul->Ns,exp_log->Nu,cos_neg->Nv,sin_pi->NA
open _root_.Set renaming mem_ofPred_eq->A3,disjoint_left->Ah,mem_preimage->Ao,univ->Ay,mem_iUnion->AB,mem_singleton_iff->AM,mem_univ_pi->DD,mem_inter_iff->DQ,indicator_of_notMem->Fk,disjoint_singleton->Fw,mem_prod->FS,indicator_of_mem->FT,Ioc->FX,inter_subset_right->Gf,mem_iUnion₂->Gi,mem_compl_iff->Gq,mem_Ioc->Gx,PairwiseDisjoint->Gy,Ioi->GB,mem_univ->GC,mem_pi->Hn,Iic->Hu,mem_Iic->Hy,mem_iInter->HT,subset_biUnion_of_mem->K4,mem_Ioi->K6,mem_union->Kb,mem_empty_iff_false->Ki,Ioo->L5,ncard_coe_finset->Ms,InjOn->N2,diff_subset->N8,indicator->Nr,Ico->Ny,mem_Ico->NF
open _root_.Subsingleton renaming elim->BO
open _root_.Subtype renaming ext->AN,val->GP
open intervalIntegral renaming integral_eq_sub_of_hasDerivAt->Dh,integral_const_mul->Gg,integral_sub->GS,integral_comp_neg->K9,integral_div->Kx
open Metric renaming ball->Q0
open ProbabilityTheory renaming poissonMeasure->N0
open _root_ renaming List->X0,Measurable->G0,MeasurableSet->B0,Finset->F0,Option->W0,congrArg->L0
open _root_.Finset renaming mem_filter->C0,mem_univ->T0,range->S0
open _root_.Real renaming pi->R0
noncomputable section
namespace MO179717
def q9:M J:=(volume.restrict (GB (0:J))).withDensity (λ t=>E (H (-t)))
lemma jD :∃ f:J->J,ContDiffOn J ⊤ f (Set.Ici 0)/\0< f 0/\q9=(volume.restrict (GB 0)).withDensity (λ t=>E (f t)):=by refine⟨λ t=>H (-t),?_,by simp,rfl⟩;exact (Real.contDiff_exp.comp contDiff_neg).contDiffOn
lemma e3 (a:J):∫⁻ t in GB a,E (H (-t))=E (H (-a)):=by have b:Dg (λ t:J=>H (-t)) (GB a) AF:=(by simpa[Bf] using integrableOn_exp_mul_Ioi (a:=-1) (by norm_num:(-1:J)<0) a);rw[<- H6 b (LE _ λ x=>(Ap _).le)];congr 1;have c:∫ t in GB a,H (-1*t)=-H (-1*a)/(-1):=integral_exp_mul_Ioi (by norm_num:(-1:J)<0) a;simpa[Bf,ML,div_one] using c
lemma eQ {c:J} (f:0< c):∫⁻ t in GB (0:J),E (H (-(c*t)))=E (1/c):=by have d:Dg (λ t:J=>H (-c*t)) (GB 0) AF:=integrableOn_exp_mul_Ioi (by linarith) 0;have e:(λ t:J=>E (H (-(c*t))))=λ t=>E (H (-c*t)):=(by ext t;congr 2;ring);rw[e,<- H6 d (LE _ λ x=>(Ap _).le)];congr 1;have b:=integral_exp_mul_Ioi (a:=-c) (by linarith) 0;simp only[GG,Ho] at b;rw[b];field_simp[f.ne']
instance instIsProbabilityMeasureExpOne:Bz q9:=by refine⟨?_⟩;unfold q9;rw[withDensity_apply _ Gv,Measure.restrict_univ];simpa using e3 0
lemma zr {t:J} (c:0<=t):q9 (GB t)=E (H (-t)):=by unfold q9;rw[withDensity_apply _ Hq,Measure.restrict_restrict Hq];have a:GB t∩GB (0:J)=GB t:=Set.inter_eq_left.mpr (λ x b=>GJ c b);rw[a];exact e3 t
lemma zf {t:J} (d:0<=t):q9 (Hu t)=E (1-H (-t)):=by have a:(Hu t)ᶜ=GB t:=Set.compl_Iic;have c:H (-t)<=1:=HE.mpr (by linarith);have b:q9 (Hu t)+E (H (-t))=1:=(by have:=GZ (μ:=q9) (s:=Hu t) measurableSet_Iic;rwa[a,zr d,BH] at this);have h1':(1:Y)=E (1-H (-t))+E (H (-t)):=(by rw[<- Bx (by linarith) (Ap _).le];simp);rw[h1'] at b;exact (LV D6).mp b
lemma jl {s:J} (b:0<=s):∫⁻ t,E (H (-s*t)) ∂q9=E (1/(1+s)):=by unfold q9;rw[lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)];have a:∀ t:J,E (H (-t))*E (H (-s*t))=E (H (-((1+s)*t))):=(by intro t;rw[<- Ab (Ap _).le,<- Bp];congr 2;ring);simp_rw[Pi.mul_apply,a];exact eQ (by linarith)
def wT:D ≃ᵐ (I 2->J):=(MeasurableEquiv.toLp 2 (I 2->J)).symm
lemma z6 :At wT AF AF:=EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (I 2)
def zs (x y:J):D:=(EuclideanSpace.equiv (I 2) J).symm ![x,y]
@[simp] lemma mP0 (x y:J):zs x y 0=x:=rfl
@[simp] lemma mP1 (x y:J):zs x y 1=y:=rfl
def qC (q:V×V):D:=zs (q.1:J) (q.2:J)
def w7:Set D:=
 {p | 0<=p 0/\p 0<1/\0<=p 1/\p 1<1}
def qL (q:V×V):Set D:=
 {p | (q.1:J)<=p 0/\p 0<(q.1:J)+1/\(q.2:J)<=p 1/\p 1<(q.2:J)+1}
lemma zK:B w7:=by have a:G (λ p:D=>p 0):=BY 0 |>.continuous.measurable;have b:G (λ p:D=>p 1):=BY 1 |>.continuous.measurable;unfold w7;exact (BX A4 a).inter ((BW a A4).inter ((BX A4 b).inter (BW b A4)))
lemma zh (q:V×V):B (qL q):=by have a:G (λ p:D=>p 0):=BY 0 |>.continuous.measurable;have b:G (λ p:D=>p 1):=BY 1 |>.continuous.measurable;unfold qL;exact (BX A4 a).inter ((BW a A4).inter ((BX A4 b).inter (BW b A4)))
lemma zC (q:V×V):(λ p:D=>p+qC q) ⁻¹' qL q=w7:=by ext p;simp only[Ao,qL,w7,A3,PiLp.add_apply,qC,mP0,mP1];constructor<;>rintro⟨a,b,c,d⟩<;>refine⟨by linarith,by linarith,by linarith,by linarith⟩
lemma wy (q:V×V):(λ p:D=>p+qC q) '' w7=qL q:=by rw[<- zC q];exact Set.image_preimage_eq _ (add_right_surjective (qC q))
lemma wa:Pairwise λ a b:V×V=>G8 (qL a) (qL b):=by intro a b e;rw[Ah];intro p f g;rcases f with⟨h,i,j,k⟩;rcases g with⟨l,m,n,o⟩;have q:a.1=b.1:=(by have c:(a.1:J)<(b.1:J)+1:=GJ h m;have d:(b.1:J)<(a.1:J)+1:=GJ l i;have ha':a.1< b.1+1:=(by exact_mod_cast c);have hb':b.1< a.1+1:=(by exact_mod_cast d);omega);have r:a.2=b.2:=(by have c:(a.2:J)<(b.2:J)+1:=GJ j o;have d:(b.2:J)<(a.2:J)+1:=GJ n k;have ha':a.2< b.2+1:=(by exact_mod_cast c);have hb':b.2< a.2+1:=(by exact_mod_cast d);omega);exact e (An q r)
lemma jA:(⋃ q:V×V,qL q)=Ay:=by ext p;simp only[AB,GC,iff_true];refine⟨(⌊p 0⌋,⌊p 1⌋),?_⟩;exact⟨GE (p 0),DJ (p 0),GE (p 1),DJ (p 1)⟩
lemma jP:AF w7=1:=by have a:w7=wT ⁻¹' (Ay.pi λ _:I 2=>Ny (0:J) 1):=(by ext p;simp only[w7,A3,Ao,DD,NF,wT,GX];constructor;{rintro⟨b,c,d,e⟩ i;fin_cases i<;>exact⟨‹_›,‹_›⟩};{intro h;exact⟨(h 0).1,(h 0).2,(h 1).1,(h 1).2⟩});rw[a,z6.measure_preimage (AH λ _=>Nx).nullMeasurableSet];rw[volume_pi_pi];simp[N3]
def qF:M D:=volume.restrict w7
instance instIsProbabilityMeasureUnifSq:Bz qF:=by refine⟨?_⟩;simp[qF,jP]
lemma zF (q:V×V) {B:Set D} (c:B0 B):qF ((λ p=>p+qC q) ⁻¹' B)=AF (B∩qL q):=by unfold qF;rw[BZ (c.preimage (By (qC q)))];have a:At (λ p:D=>p+qC q) AF AF:=measurePreserving_add_right AF (qC q);have b:((λ p:D=>p+qC q) ⁻¹' B)∩w7=(λ p:D=>p+qC q) ⁻¹' (B∩qL q):=(by rw[Set.preimage_inter,zC]);rw[b,a.measure_preimage (c.inter (zh q)).nullMeasurableSet]
lemma zX (p:D):qF ({p}:Set D)=0:=by rw[qF,BZ (Ae p)];exact measure_mono_null Set.inter_subset_left (measure_singleton p)
lemma zd {B:Set D} (h:Hk B):∃ F:F0 (V×V),B⊆⋃ q∈F,qL q:=by rcases h.subset_closedBall (0:D) with⟨R,f⟩;let M:V:=⌈max R 0⌉+1;let I:F0 V:=FL (-M) M;refine⟨I ×ˢ I,λ p g=>?_⟩;have a:‖p‖<=max R 0:=(mem_closedBall_zero_iff.mp (f g)).trans (Dz _ _);have d:|p 0|<=max R 0:=(by have:=FA p 0;simpa[Au] using this.trans a);have e:|p 1|<=max R 0:=(by have:=FA p 1;simpa[Au] using this.trans a);simp only[AB,AE,I,DM];refine⟨(⌊p 0⌋,⌊p 1⌋),⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,GE (p 0),DJ (p 0),GE (p 1),DJ (p 1)⟩;{have b:=(BS.mp d).1;have c:(-(M:J))<=-(max R 0)-1:=(by have:max R 0<=(⌈max R 0⌉:J):=Lq _;dsimp only[M];push_cast;linarith);have:(-(M:J))<(⌊p 0⌋:J)+1:=(by have:=DJ (p 0);linarith);have:-M<⌊p 0⌋+1:=(by exact_mod_cast this);omega};{have b:=(BS.mp d).2;have:(⌊p 0⌋:J)<=(M:J):=(by have:=GE (p 0);have c:max R 0<=(⌈max R 0⌉:J):=Lq _;dsimp only[M];push_cast;linarith);exact_mod_cast this};{have b:=(BS.mp e).1;have c:(-(M:J))<=-(max R 0)-1:=(by have:max R 0<=(⌈max R 0⌉:J):=Lq _;dsimp only[M];push_cast;linarith);have:(-(M:J))<(⌊p 1⌋:J)+1:=(by have:=DJ (p 1);linarith);have:-M<⌊p 1⌋+1:=(by exact_mod_cast this);omega};{have b:=(BS.mp e).2;have:(⌊p 1⌋:J)<=(M:J):=(by have:=GE (p 1);have c:max R 0<=(⌈max R 0⌉:J):=Lq _;dsimp only[M];push_cast;linarith);exact_mod_cast this}
def w3 (A:Set D) (N:O) (u:O->D):O:=((S N).filter λ j=>u j∈A).card
lemma wx {A:Set D} (b:B A):G λ x:O×(O->D)=>w3 A x.1 x.2:=by refine measurable_from_prod_countable_right λ N=>?_;have a:(λ u:O->D=>w3 A N u)=λ u=>∑ j∈S N,(A.indicator (λ _=>(1:O)) (u j)):=(by ext u;simp only[w3,Finset.card_eq_sum_ones,Gj,Set.indicator_apply]);rw[a];exact BC _ λ j _=>(A4.indicator b).comp (A1 j)
lemma jc {r:O} (A:I r->Set D) (hV:∀ i,B (A i)) (ke:Pairwise λ i j=>G8 (A i) (A j)) (m:O) (k:I r->O):(Af (λ _:O=>qF)) {u | ∀ i:I r,w3 (A i) m u=k i}=if k1:∑ i:I r,k i≤ m then ((m.factorial:Y)/((∏ i:I r,((k i).factorial:Y))*((m-∑ i:I r,k i).factorial:Y)))*(∏ i:I r,(qF (A i))^(k i))*(1-∑ i:I r,qF (A i))^(m-∑ i:I r,k i) else 0:=by
 let μ:=Af (λ _:O=>qF);let d (p:D):W (I r):=if h:∃ i:I r,p∈A i then some h.choose else none;have l:∀ p (i:I r),d p=some i↔p∈A i:=(by intro p i;unfold d;split_ifs with h;{constructor;{intro hw;cases hw;exact h.choose_spec};{intro hM;congr 1;by_contra hQ;exact Ah.mp (ke hQ) h.choose_spec hM}};{exact⟨λ h'=>(by cases h'),λ hM=>Di ⟨i,hM⟩ h⟩});have h4:∀ p,d p=none↔∀ i:I r,p∉A i:=by
  intro p;unfold d;split_ifs with h
  . exact⟨λ h'=>(by cases h'),λ kd=>by rcases h with⟨i,hi⟩;exact Di hi (kd i)⟩
  {exact⟨λ _ i hi=>h ⟨i,hi⟩,λ _=>rfl⟩}
 have h7:∀ i:I r,B (d ⁻¹' {some i}):=(by intro i;convert hV i using 1;ext p;simp[l]);have h8:B (d ⁻¹' {none}):=(by have:d ⁻¹' {none}=(⋃ i:I r,A i)ᶜ:=(by ext p;simp[h4]);rw[this];exact (Aq hV).compl);have hk:qF (d ⁻¹' {none})=1-∑ i:I r,qF (A i):=(by have hw:d ⁻¹' {none}=(⋃ i:I r,A i)ᶜ:=(by ext p;simp[h4]);rw[hw,measure_compl (Aq hV) (FH _ _),BH,Fm ke hV,tsum_fintype]);have hl:∀ i:I r,qF (d ⁻¹' {some i})=qF (A i):=(by intro i;congr 1;ext p;simp[l]);let v:F (I m->W (I r)):=U.filter λ c=>∀ i:I r,(U.filter λ j:I m=>c j=some i).card=k i;have hJ:{u:O->D | ∀ i:I r,w3 (A i) m u=k i}=⋃ c∈v,{u:O->D | ∀ j:I m,d (u j.val)=c j}:=by
  ext u;simp only[A3,AB,v,C,T,Db];constructor
  .
   intro h;refine⟨λ j=>d (u j.val),λ i=>?_,λ _=>rfl⟩;rw[<- h i];unfold w3;refine Fg (λ(j:I m) _=>j.val) ?_ ?_ ?_
   .
    intro j w;simp only[C,T,Db,AW] at w ⊢
    exact⟨j.isLt,(l _ _).mp w⟩
   {intro hY _ hZ _ ka;exact DZ ka};{intro j w;simp only[C,AW] at w;exact⟨⟨j,w.1⟩,by simp[l,w.2],rfl⟩}
  .
   rintro⟨c,hc,kc⟩ i;rw[<- hc i];unfold w3;refine Fg (λ j w=>(⟨j,(AW.mp (C.mp w).1)⟩:I m)) ?_ ?_ ?_
   .
    intro j w;simp only[C,T,Db,AW] at w ⊢
    rw[<- kc ⟨j,w.1⟩];exact (l _ _).mpr w.2
   {intro hY _ hZ _ hw;exact L G6 hw};{intro j w;simp only[C,T,Db] at w;refine⟨j.val,?_,Nz j _⟩;simp only[C,AW];exact⟨j.isLt,(l _ _).mp (by rw[kc j];exact w)⟩}
 have hK:Gy (v:Set (I m->W (I r))) (λ c=>{u:O->D | ∀ j:I m,d (u j.val)=c j}):=(by intro kq _ kr _ hQ;rw[Gk,Ah];intro u ki kj;apply hQ;funext j;rw[<- ki j,kj j]);have hL:∀ c:I m->W (I r),B {u:O->D | ∀ j:I m,d (u j.val)=c j}:=by
  intro c;have:{u:O->D | ∀ j:I m,d (u j.val)=c j}=⋂ j:I m,(λ u:O->D=>u j.val) ⁻¹' (d ⁻¹' {c j}):=(by ext u;simp);rw[this];refine B5 λ j=>?_
  cases hcj:c j with
  | none=>exact (h8).preimage (A1 j.val)
  | some i=>exact (h7 i).preimage (A1 j.val)
 have k2:∀ c∈v,μ {u:O->D | ∀ j:I m,d (u j.val)=c j}=(∏ i:I r,(qF (A i))^(k i))*(1-∑ i:I r,qF (A i))^(m-∑ i:I r,k i):=by
  intro c hc;have hD:∀ i:I r,(U.filter λ j:I m=>c j=some i).card=k i:=(C.mp hc).2;let t:O->Set D:=λ j=>if w:j< m then d ⁻¹' {c ⟨j,w⟩} else Ay;have hM:{u:O->D | ∀ j:I m,d (u j.val)=c j}=((S m:F O):Set O).pi t:=(by ext u;simp only[A3,Hn,Df,AW,t];constructor;{intro hu j w;simp[w,hu ⟨j,w⟩]};{intro hu j;have:=hu j.val j.isLt;simpa[j.isLt] using this});rw[hM,BA _ (λ j w=>by
   simp only[AW] at w;simp only[t,w,↓reduceDIte]
   cases c ⟨j,w⟩ with
   | none=>exact h8
   | some i=>exact h7 i)]
  have hG:∏ j∈S m,qF (t j)=∏ j:I m,qF (d ⁻¹' {c j}):=(by rw[<- Fin.prod_univ_eq_prod_range (λ j=>qF (t j)) m];refine A9 rfl λ j _=>?_;simp[t,j.isLt]);rw[hG];rw[<- H4 (t:=(U:F (W (I r)))) (g:=c) (λ _ _=>T _)];rw[Hx];rw[Bq];congr 1;{refine A9 rfl λ i _=>?_;have hf:∀ j∈U.filter (λ j:I m=>c j=some i),qF (d ⁻¹' {c j})=qF (A i):=(by intro j w;rw[(C.mp w).2,hl]);rw[A9 rfl hf,D9,hD i]};{have hy:(U.filter λ j:I m=>c j=none).card=m-∑ i:I r,k i:=(by have hm:m=∑ o:W (I r),(U.filter λ j:I m=>c j=o).card:=(by have:=AQ (f:=c) (s:=U) (t:=U) (λ _ _=>T _);simpa using this);rw[Fu] at hm;have k3:∑ i:I r,(U.filter λ j:I m=>c j=some i).card=∑ i:I r,k i:=Ac rfl λ i _=>hD i;omega);have hf:∀ j∈U.filter (λ j:I m=>c j=none),qF (d ⁻¹' {c j})=1-∑ i:I r,qF (A i):=(by intro j w;rw[(C.mp w).2,hk]);rw[A9 rfl hf,D9,hy]}
 rw[hJ,Bc hK (λ c _=>hL c)];rw[Ac rfl k2,B8,BM];split_ifs with k1
 .
  have hz:v.card*((∏ i:I r,(k i).factorial)*(m-∑ i:I r,k i).factorial)=m.factorial:=by
   let e:W (I r)->O
    | none=>m-∑ i:I r,k i
    | some i=>k i
   have hg:∑ o:W (I r),e o=m:=(by rw[Fu];simp[e];omega);let h9:W (I r) ≃ I (r+1):=
    {
     toFun:=λ o=>match o with | none=>Hc r | some i=>i.castSucc
     invFun:=λ j=>if w:j.val< r then some ⟨j.val,w⟩ else none
     left_inv:=λ o=>by cases o with | none=>simp | some i=>simp[i.isLt]
     right_inv:=λ j=>by
      by_cases w:j.val< r;{simp[w]}
      . have:j=Hc r:=DZ (by have:=j.isLt;simp only[Fin.val_last];omega);subst this;simp }
   let n (t:O):O:=∑ j∈U.filter (λ j:I (r+1)=>j.val< t),e (h9.symm j);have hE:n 0=0:=(by simp[n]);have q:n (r+1)=m:=(by have hA:U.filter (λ j:I (r+1)=>j.val< r+1)=U:=(by ext j;simp only[C,T,Db,iff_true];exact j.isLt);simp only[n,hA];rw[HQ h9.symm e,hg]);have hn:∀ t (ht:t< r+1),n (t+1)=n t+e (h9.symm ⟨t,ht⟩):=(by intro t ht;have hA:U.filter (λ j:I (r+1)=>j.val< t+1)=insert ⟨t,ht⟩ (U.filter (λ j:I (r+1)=>j.val< t)):=(by ext j;simp[Ls];omega);dsimp only[n];rw[hA,Fe (by simp),KJ]);have z:Monotone n:=(by intro a b kw;refine Da (λ j w=>?_);simp only[C,T,Db] at w ⊢;omega);let c0:I m->W (I r):=λ x=>
    have hp:∃ t:I (r+1),n t.val≤ x.val/\x.val< n (t.val+1):=by
     have hex':∃ t:O,x.val< n (t+1):=⟨r,by rw[q];exact x.isLt⟩;let t:=Gw hex';have hN:x.val< n (t+1):=FV hex';have kg:t<=r:=KW hex' (by rw[q];exact x.isLt);have k4:n t<=x.val:=by
      cases ht0:t with
      | zero=>simp[hE]
      | succ s=>have kp:=GD hex' (by omega:s< t);omega
     exact⟨⟨t,by omega⟩,k4,hN⟩
    h9.symm hp.choose
   have h6:∀ o:W (I r),(U.filter λ x:I m=>c0 x=o).card=e o:=by
    intro o;let t:=h9 o;have hW:∀ x:I m,c0 x=o↔n t.val≤ x.val/\x.val< n (t.val+1):=by
     intro x;have hp:∃ t':I (r+1),n t'.val≤ x.val/\x.val< n (t'.val+1):=by
      have hex':∃ t':O,x.val< n (t'+1):=⟨r,by rw[q];exact x.isLt⟩;let t':=Gw hex';have kf:t'<=r:=KW hex' (by rw[q];exact x.isLt);have hR:n t'<=x.val:=by
       cases ht0:t' with
       | zero=>simp[hE]
       | succ s=>have:=GD hex' (by omega:s< t');omega
      exact⟨⟨t',by omega⟩,hR,FV hex'⟩
     have hS:c0 x=h9.symm hp.choose:=rfl;have k6:=hp.choose_spec;rw[hS];constructor;{intro hw;have hO:hp.choose=t:=(by apply h9.symm.injective;simpa[t] using hw);rwa[<- hO]};{intro⟨hlo,hhi⟩;have hO:hp.choose=t:=(by by_contra hQ;rcases GI (Kh hQ) with kx | hgt;{have:=z (by omega:hp.choose.val+1<=t.val);omega};{have:=z (by omega:t.val+1<=hp.choose.val);omega});rw[hO];simp[t]}
    have k5:=hn t.val t.isLt;have hP:e (h9.symm ⟨t.val,t.isLt⟩)=e o:=(by have:(⟨t.val,t.isLt⟩:I (r+1))=t:=Nz t _;rw[this];simp[t]);rw[hP] at k5;have kh:n (t.val+1)<=m:=(by rw[<- q];exact z (by omega));have hH:(U.filter λ x:I m=>c0 x=o).card=(GO (n t.val) (n (t.val+1))).card:=(by refine Fg (λ(x:I m) _=>x.val) ?_ ?_ ?_;{intro x hx;rw[BI];exact (hW x).mp (C.mp hx).2};{intro ks _ kt _ hv;exact DZ hv};{intro a ha;rw[BI] at ha;exact⟨⟨a,by omega⟩,by simp[hW,ha.1,ha.2],rfl⟩});rw[hH,Ma];omega
   have hB:∀ σ:FR (I m),(c0 ∘ σ)∈v:=by
    intro σ;simp only[v,C,T,Db];intro i;have k7:(U.filter λ j:I m=>c0 (σ j)=some i).card=(U.filter λ x:I m=>c0 x=some i).card:=
     Fg (λ j _=>σ j) (λ j w=>by simp[(C.mp w).2])
      (λ hY _ hZ _ h=>σ.injective h)
      (λ x hx=>⟨σ.symm x,by simp[(C.mp hx).2],by simp⟩)
    change (U.filter λ j:I m=>c0 (σ j)=some i).card=k i;rw[k7,h6 (some i)]
   have hh:∀ c∈v,(U.filter λ σ:FR (I m)=>c0 ∘ σ=c).card=∏ o:W (I r),(e o).factorial:=by
    intro c hc;have hF:∀ o:W (I r),(U.filter λ j:I m=>c j=o).card=e o:=by
     intro o;cases o with
     | some i=>exact (C.mp hc).2 i
     | none=>have hm:m=∑ o':W (I r),(U.filter λ j:I m=>c j=o').card:=(by have:=AQ (f:=c) (s:=U) (t:=U) (λ _ _=>T _);simpa using this);rw[Fu] at hm;have hs:∑ i:I r,(U.filter λ j:I m=>c j=some i).card=∑ i:I r,k i:=Ac rfl λ i _=>(C.mp hc).2 i;dsimp only[e];omega
    have k8:∀ o,AR {j:I m // c j=o}=AR {x:I m // c0 x=o}:=(by intro o;rw[De,De,hF o,h6 o]);let k9:{σ:FR (I m) // c0 ∘ σ=c} ≃ ∀ o:W (I r),{j:I m // c j=o} ≃ {x:I m // c0 x=o}:=
     {
      toFun:=λ⟨σ,hσ⟩ o=>
       {
        toFun:=λ⟨j,w⟩=>⟨σ j,by have:=KI hσ j;simp at this;rw[this,w]⟩
        invFun:=λ⟨x,hx⟩=>⟨σ.symm x,by have:=KI hσ (σ.symm x);simp at this;rw[<- this,hx]⟩
        left_inv:=λ⟨j,_⟩=>AN (σ.symm_apply_apply j)
        right_inv:=λ⟨x,_⟩=>AN (σ.apply_symm_apply x) }
      invFun:=λ f=>
       ⟨{
        toFun:=λ j=>(f (c j) ⟨j,rfl⟩).val
        invFun:=λ x=>((f (c0 x)).symm ⟨x,rfl⟩).val
        left_inv:=λ j=>by
         dsimp only;have hC:c0 (f (c j) ⟨j,rfl⟩).val=c j:=(f (c j) ⟨j,rfl⟩).property;have h0:∀(he hr:W (I r)) (ho:he=hr) (y:{x:I m // c0 x=he}),((f he).symm y).val=((f hr).symm ⟨y.1,ho ▸ y.2⟩).val:=(by rintro o _ rfl y;rfl);rw[h0 _ (c j) hC];exact L GP ((f (c j)).symm_apply_apply ⟨j,rfl⟩)
        right_inv:=λ x=>by
         dsimp only;have hC:c ((f (c0 x)).symm ⟨x,rfl⟩).val=c0 x:=((f (c0 x)).symm ⟨x,rfl⟩).property;have h0:∀(he hr:W (I r)) (ho:he=hr) (y:{j:I m // c j=he}),(f he y).val=(f hr ⟨y.1,ho ▸ y.2⟩).val:=(by rintro o _ rfl y;rfl);rw[h0 _ (c0 x) hC];exact L GP ((f (c0 x)).apply_symm_apply ⟨x,rfl⟩) },
        by funext j;exact (f (c j) ⟨j,rfl⟩).property⟩
      left_inv:=λ⟨σ,hσ⟩=>by
       ext j;rfl
      right_inv:=λ f=>by
       funext o;ext ⟨j,w⟩;subst w;rfl }
    have hT:(U.filter λ σ:FR (I m)=>c0 ∘ σ=c).card=AR {σ:FR (I m) // c0 ∘ σ=c}:=(De _).symm;rw[hT,HG k9,L8];refine A9 rfl λ o _=>?_;have h1:AR {j:I m // c j=o}=e o:=(by rw[De,hF o]);have h2:AR {x:I m // c0 x=o}=e o:=(by rw[De,h6 o]);rw[Fintype.card_equiv (LI (h1.trans h2.symm)),h1]
   have h3:m.factorial=∑ c∈v,(U.filter λ σ:FR (I m)=>c0 ∘ σ=c).card:=(by have h1:=AQ (f:=λ σ:FR (I m)=>c0 ∘ σ) (s:=U) (t:=v) (λ σ _=>hB σ);simpa[KV,Bd] using h1);rw[Ac rfl hh,B8,GH] at h3;rw[Hx,Bq (e none).factorial] at h3;exact h3.symm
  have hq:((∏ i:I r,((k i).factorial:Y))*((m-∑ i:I r,k i).factorial:Y))≠0:=(by have h1:0<(∏ i:I r,(k i).factorial)*(m-∑ i:I r,k i).factorial:=NG (Hv λ i _=>B9 _) (B9 _);have h0:((∏ i:I r,((k i).factorial:Y))*((m-∑ i:I r,k i).factorial:Y))=(((∏ i:I r,(k i).factorial)*(m-∑ i:I r,k i).factorial:O):Y):=(by push_cast;rfl);rw[h0];exact_mod_cast h1.ne');have hd:((∏ i:I r,((k i).factorial:Y))*((m-∑ i:I r,k i).factorial:Y))≠⊤:=(by have h0:((∏ i:I r,((k i).factorial:Y))*((m-∑ i:I r,k i).factorial:Y))=(((∏ i:I r,(k i).factorial)*(m-∑ i:I r,k i).factorial:O):Y):=(by push_cast;rfl);rw[h0];exact LG _);have hI:(v.card:Y)=(m.factorial:Y)/((∏ i:I r,((k i).factorial:Y))*((m-∑ i:I r,k i).factorial:Y)):=(by rw[ENNReal.eq_div_iff hq hd,Bq];exact_mod_cast hz);rw[hI,AA]
 {have hU:v=∅:=(by rw[Finset.eq_empty_iff_forall_notMem];intro c hc;have hm:∑ i:I r,k i≤ m:=(by have h1:∑ i:I r,(U.filter λ j:I m=>c j=some i).card≤ m:=(by have:=AQ (f:=c) (s:=U) (t:=U) (λ _ _=>T _);rw[Fu] at this;simp only[Be,Bd] at this;omega);rwa[Ac rfl λ i _=>(C.mp hc).2 i] at h1);exact k1 hm);simp[hU]}
lemma zG (a:U0) {r:O} (A:I r->Set D) (h8:∀ i,B (A i)) (he:Pairwise λ i j=>G8 (A i) (A j)) (k:I r->O):((N a).prod (Af (λ _:O=>qF))) {x | ∀ i:I r,w3 (A i) x.1 x.2=k i}=∏ i:I r,N (a*(qF (A i)).toNNReal) {k i}:=by
 let hl:=Af (λ _:O=>qF);let S:Set (O×(O->D)):={x | ∀ i:I r,w3 (A i) x.1 x.2=k i};have hg:B S:=(by have:S=⋂ i:I r,(λ x:O×(O->D)=>w3 (A i) x.1 x.2) ⁻¹' {k i}:=(by ext x;simp[S]);rw[this];exact B5 λ i=>(wx (h8 i)) (Ae _));rw[HH hg];rw[GM];simp_rw[Bm];have h9:∀ m:O,(Af (λ _:O=>qF)) (DW m ⁻¹' S)=if ∑ i:I r,k i≤ m then ((m.factorial:Y)/((∏ i:I r,((k i).factorial:Y))*((m-∑ i:I r,k i).factorial:Y)))*(∏ i:I r,(qF (A i))^(k i))*(1-∑ i:I r,qF (A i))^(m-∑ i:I r,k i) else 0:=λ m=>jc A h8 he m k;simp_rw[h9];let p:I r->J:=λ i=>(qF (A i)).toReal;have h:∀ i,0≤ p i:=λ i=>ENNReal.toReal_nonneg;have g:∀ i,E (p i)=qF (A i):=λ i=>Ha (FH _ _);have h0:∑ i:I r,p i≤1:=(by have h1:∑ i:I r,qF (A i)≤1:=(by have hu:∑ i:I r,qF (A i)=qF (⋃ i∈(U:F (I r)),A i):=(Bc (λ i _ j _ h7=>he h7) (λ i _=>h8 i)).symm;rw[hu,<- BH (μ:=qF)];exact Dv (Set.subset_univ _));have h2:(∑ i:I r,qF (A i)).toReal≤(1:Y).toReal:=KK (by simp) h1;rw[ENNReal.toReal_sum (λ i _=>FH _ _)] at h2;simpa[p] using h2);have l:1-∑ i:I r,qF (A i)=E (1-∑ i:I r,p i):=(by have u:∑ i:I r,qF (A i)=E (∑ i:I r,p i):=(by rw[L9 (λ i _=>h i)];exact Ac rfl λ i _=>(g i).symm);rw[u,<- FY,<- KP _ (KY λ i _=>h i)]);let K:=∑ i:I r,k i;have h4:∀ m:O,(if K<=m then ((m.factorial:Y)/((∏ i:I r,((k i).factorial:Y))*((m-K).factorial:Y)))*(∏ i:I r,(qF (A i))^(k i))*(1-∑ i:I r,qF (A i))^(m-K) else 0)*E (H (-(a:J))*(a:J)^m/(m.factorial:J))=if K<=m then E ((∏ i:I r,(H (-(a:J)*p i)*((a:J)*p i)^(k i)/((k i).factorial:J)))*(H (-(a:J)*(1-∑ i:I r,p i))*((a:J)*(1-∑ i:I r,p i))^(m-K)/((m-K).factorial:J))) else 0:=by
  intro m;split_ifs with hk
  .
   have q:(0:J)<(m.factorial:J):=(by exact_mod_cast B9 m);have v:(0:J)<(∏ i:I r,((k i).factorial:J))*((m-K).factorial:J):=FC (Hv λ i _=>by exact_mod_cast B9 _) (by exact_mod_cast B9 _);have h1:(m.factorial:Y)/((∏ i:I r,((k i).factorial:Y))*((m-K).factorial:Y))=E ((m.factorial:J)/((∏ i:I r,((k i).factorial:J))*((m-K).factorial:J))):=(by rw[Lw v];congr 1;{exact (B6 m.factorial).symm};{rw[Ab (F1 λ i _=>B2 _),BV (λ i _=>B2 _),B6];congr 1;exact A9 rfl λ i _=>(B6 _).symm});have h2:∏ i:I r,(qF (A i))^(k i)=E (∏ i:I r,(p i)^(k i)):=(by rw[BV (λ i _=>HC (h i) _)];refine A9 rfl λ i _=>?_;rw[<- g i,Bo (h i)]);have h3:(1-∑ i:I r,qF (A i))^(m-K)=E ((1-∑ i:I r,p i)^(m-K)):=(by rw[l,Bo (by linarith)]);rw[h1,h2,h3,<- Ab (by positivity),<- Ab (by positivity),
    <- Ab (by positivity)]
   congr 1;have n :∏ i:I r,(H (-(a:J)*p i)*((a:J)*p i)^(k i)/((k i).factorial:J))=H (-(a:J)*∑ i:I r,p i)*(a:J)^K*(∏ i:I r,(p i)^(k i))/(∏ i:I r,((k i).factorial:J)):=(by rw[GV,BQ,<- LY,Ar];have ha:∏ i:I r,((a:J)*p i)^(k i)=(a:J)^K*∏ i:I r,(p i)^(k i):=(by simp_rw[G3];rw[BQ,Gr]);rw[ha,AA]);rw[n];have h5:m=K+(m-K):=(Fj hk).symm;have s:H (-(a:J)*∑ i:I r,p i)*H (-(a:J)*(1-∑ i:I r,p i))=H (-(a:J)):=(by rw[<- Bp];congr 1;ring);have y:(a:J)^m=(a:J)^K*(a:J)^(m-K):=(by conv_lhs=>rw[h5,L1]);rw[y,G3];have w:(m.factorial:J)≠0:=q.ne';have b:(∏ i:I r,((k i).factorial:J))≠0:=(Hv λ i _=>by exact_mod_cast B9 _).ne';have c:((m-K).factorial:J)≠0:=(by exact_mod_cast B9 (m-K):(0:J)< _).ne'
   calc
    (m.factorial:J)/((∏ i:I r,((k i).factorial:J))*((m-K).factorial:J))*(∏ i:I r,p i^k i)*(1-∑ i:I r,p i)^(m-K)*(H (-(a:J))*((a:J)^K*(a:J)^(m-K))/(m.factorial:J)) = (H (-(a:J))*(a:J)^K*(∏ i:I r,p i^k i)/(∏ i:I r,((k i).factorial:J)))*((a:J)^(m-K)*(1-∑ i:I r,p i)^(m-K)/((m-K).factorial:J)):=by field_simp[w,b,c]
    _ = _:=by rw[<- s];field_simp[b,c]
  {simp}
 simp_rw[show ∑ i:I r,k i=K from rfl,h4];let e:Y:=∏ i:I r,N (a*(qF (A i)).toNNReal) {k i};have h6:e=E (∏ i:I r,(H (-(a:J)*p i)*((a:J)*p i)^(k i)/((k i).factorial:J))):=(by dsimp only[e];rw[BV (λ i _=>by positivity)];refine A9 rfl λ i _=>?_;rw[Bm];have hi:((a*(qF (A i)).toNNReal:U0):J)=(a:J)*p i:=(by simp only[Lt,p];rfl);rw[hi];congr 1;ring);let o:U0:=⟨1-∑ i:I r,p i,by linarith⟩;have z:(∑' m:O,if K≤ m then E ((∏ i:I r,(H (-(a:J)*p i)*((a:J)*p i)^(k i)/((k i).factorial:J)))*(H (-(a:J)*(1-∑ i:I r,p i))*((a:J)*(1-∑ i:I r,p i))^(m-K)/((m-K).factorial:J))) else 0)=e*∑' d:O,N (a*o) {d}:=by
  rw[<- AU];have hb:=(add_left_injective K).tsum_eq (f:=λ m:O=>if K<=m then E ((∏ i:I r,(H (-(a:J)*p i)*((a:J)*p i)^(k i)/((k i).factorial:J)))*(H (-(a:J)*(1-∑ i:I r,p i))*((a:J)*(1-∑ i:I r,p i))^(m-K)/((m-K).factorial:J)))
   else 0) (λ m hm=>by
    have hj:K<=m:=(by by_contra hlt;exact hm (by simp[hlt]));exact⟨m-K,HU hj⟩)
  rw[<- hb];refine tsum_congr λ d=>?_;change (if K<=d+K then E ((∏ i:I r,(H (-(a:J)*p i)*((a:J)*p i)^(k i)/((k i).factorial:J)))*(H (-(a:J)*(1-∑ i:I r,p i))*((a:J)*(1-∑ i:I r,p i))^(d+K-K)/((d+K-K).factorial:J)))
   else 0)=_
  rw[Fl (Ly K d),LP];rw[h6,Bm,<- Ab (F1 λ i _=>by positivity)];congr 1;have hc:((a*o:U0):J)=(a:J)*(1-∑ i:I r,p i):=rfl;have hd:H (-(a:J)*(1-∑ i:I r,p i))=H (-((a:J)*(1-∑ i:I r,p i))):=(by congr 1;ring);rw[hc,hd]
 rw[z];have t:(∑' d:O,N (a*o) {d})=1:=(by rw[<- Fm (λ i j h7=>Fw.mpr h7) (λ _=>Ae _)];have:(⋃ d:O,({d}:Set O))=Ay:=(by ext x;simp);rw[this,BH]);rw[t,Bb];dsimp only[e];simp_rw[Bm]
abbrev wv:=O×(O->D)
abbrev q4:=(V×V)->wv
abbrev qu:=Dp Z->J
abbrev qJ:=q4×qu
def wb (a:A):M wv:=(N a).prod (Af (λ _:O=>qF))
instance instIsProbabilityMeasureSqMeasure (a:A):Bz (wb a):=by unfold wb;infer_instance
def PX (a:A):M q4:=Af (λ _:V×V=>wb a)
instance instIsProbabilityMeasurePX (a:A):Bz (PX a):=by unfold PX;infer_instance
def PD:M qu:=Af (λ _:Dp Z=>q9)
instance instIsProbabilityMeasurePD:Bz PD:=by unfold PD;infer_instance
def P (a:A):M qJ:=(PX a).prod PD
instance instIsProbabilityMeasureP (a:A):Bz (P a):=by unfold P;infer_instance
def qo:O ≃ V×V:=(Denumerable.eqv (V×V)).symm
def qg (ωx:q4) (m:O):O:=∑ i∈S m,(ωx (qo i)).1
def wr (ωx:q4):Prop:=∀ k:O,∃ m:O,k< qg ωx (m+1)
lemma zi (m:O):G (λ ωx:q4=>qg ωx m):=BC _ λ i _=>Bt.comp (A1 (qo i))
lemma z7:B {ωx:q4 | wr ωx}:=by have:{ωx:q4 | wr ωx}=⋂ k:O,⋃ m:O,{ωx:q4 | k< qg ωx (m+1)}:=(by ext ωx;simp[wr]);rw[this];exact B5 λ k=>Aq λ m=>BW A4 (zi (m+1))
lemma jE {b:A} (h3:0< b):PX b {a | wr a}=1:=by
 suffices h0:PX b ({a | wr a}ᶜ)=0 by
  have h1:=GZ (μ:=PX b) z7;rw[h0,G7,BH] at h1;exact h1
 have n:{a | wr a}ᶜ⊆⋃ M:O,⋂ m≥ M,{a:q4 | (a (qo m)).1=0}:=by
  intro a g;simp only[Gq,A3,wr,not_forall,not_exists,Ng] at g;rcases g with⟨k,hk⟩;have u:∃ M:O,∀ m≥ M,(a (qo m)).1=0:=by
   by_contra hall;push Not at hall;have h:∀ t:O,∃ m:O,t≤ qg a m:=by
    intro t
    induction t with
    | zero=>exact⟨0,Lo _⟩
    | succ t ih=>rcases ih with⟨m0,h8⟩;rcases hall m0 with⟨o,f,p⟩;refine⟨o+1,?_⟩;have v:qg a m0<=qg a o:=Da (HW f);have w:qg a (o+1)=qg a o+(a (qo o)).1:=(by simp[qg,A8]);omega
   rcases h (k+1) with⟨m,hm⟩
   cases m with
   | zero=>simp[qg] at hm
   | succ m'=>have:=hk m';omega
  rcases u with⟨M,hM⟩;simp only[AB,HT,A3];exact⟨M,hM⟩
 refine measure_mono_null n (measure_iUnion_null λ M=>?_);refine le_antisymm ?_ bot_le;refine le_of_forall_pos_le_add λ r h2=>?_;rw[Gt];by_cases htop:r=⊤;{simp[htop]};have c:H (-(b:J))<1:=Mv.mpr (by exact_mod_cast neg_lt_zero.mpr h3);have i:Dy (λ L:O=>(H (-(b:J)))^L) Ff (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (Ap _).le c;obtain⟨L,hL⟩:=(tendsto_order.mp i).2 (min r.toReal 1) (lt_min (ENNReal.toReal_pos h2.ne' htop) NM) |>.exists;let s:F (V×V):=(GO M (M+L)).image qo;have j:(⋂ m≥ M,{a:q4 | (a (qo m)).1=0}) ⊆ (s:Set (V×V)).pi (λ _=>{x:wv | x.1=0}):=(by intro a y q hq;simp only[Df,s,A5,BI] at hq;rcases hq with⟨m,⟨z,_⟩,rfl⟩;exact Set.mem_iInter₂.mp y m z);have d:B {x:wv | x.1=0}:=Bt (Ae 0);have e:wb b {x:wv | x.1=0}=E (H (-(b:J))):=(by have:{x:wv | x.1=0}=({0}:Set O) ×ˢ Ay:=(by ext x;simp);rw[this,wb,Fb,BH,Bb,Bm];simp)
 calc
  PX b (⋂ m≥ M,{a:q4 | (a (qo m)).1=0}) <= PX b ((s:Set (V×V)).pi (λ _=>{x:wv | x.1=0})):=Dv j
  _ = ∏ _q∈s,wb b {x:wv | x.1=0}:=BA _ (λ _ _=>d)
  _ = (E (H (-(b:J))))^s.card:=by simp[e]
  _ = E ((H (-(b:J)))^L):=by have l:s.card=L:=(by rw[F3 _ qo.injective,Ma];omega);rw[l,Bo (Ap _).le]
  _<=r:=by by_cases htop:r=⊤;{simp[htop]};{rw[<- Ha htop];exact Aj (hL.le.trans (min_le_left _ _))}
def q6 (ωx:q4) (k:O):D:=
 if h:wr ωx then
  let m:=Gw (h k)
  let j:=k-qg ωx m
  (ωx (qo m)).2 j+qC (qo m)
 else 0
def qO (a:qJ):O->D:=q6 a.1
def wK (e:Dp Z) (a:qJ):J:=a.2 e
lemma wU:G q6:=by
 rw[measurable_pi_iff];intro k S p;have d:∀ m j:O,G (λ a:q4=>(a (qo m)).2 j+qC (qo m)):=λ m j=>((A1 j).comp (BF.comp (A1 (qo m)))).add_const _;have g:(λ a=>q6 a k) ⁻¹' S=(({a | wr a}ᶜ∩(λ _:q4=>(0:D)) ⁻¹' S)) ∪
  ⋃ m:O,⋃ j:O,
   ({a | wr a}∩{a | qg a m<=k}∩{a | k< qg a (m+1)} ∩
    {a | k-qg a m=j}∩(λ a=>(a (qo m)).2 j+qC (qo m)) ⁻¹' S):=by
  ext a;simp only[q6,Ao,Kb,DQ,Gq,A3,AB];by_cases hg:wr a
  .
   simp only[hg,↓reduceDIte,not_true_eq_false,false_and,false_or,Db];let c:=Gw (hg k);have e:k< qg a (c+1):=FV (hg k);have f:qg a c<=k:=by
    cases hm:c with
    | zero=>simp[qg]
    | succ s=>have o:=GD (hg k) (by omega:s< c);omega
   constructor;{intro b;exact⟨c,k-qg a c,⟨⟨⟨f,e⟩,rfl⟩,b⟩⟩};{rintro⟨m,j,⟨⟨⟨r,n⟩,rfl⟩,b⟩⟩;have h:m=c:=(by have q:c<=m:=KW (hg k) n;by_contra hne;have i:c+1<=m:=(by omega);have l:qg a (c+1)<=qg a m:=Da (HW i);omega);subst h;exact b}
  {simp[hg]}
 rw[g];refine (z7.compl.inter (A4 p)).union ?_;refine Aq λ m=>Aq λ j=>?_;exact ((((z7.inter (BX (zi m) A4)).inter (BW A4 (zi (m+1)))).inter ((A4.sub (zi m)) (Ae j))).inter (d m j p))
lemma zn:G qO:=wU.comp Bt
lemma u7 (c:A):(∀ e,G (wK e)/\(P c).map (wK e)=q9)/\Ga wK (P c):=by have g:∀ e,G (wK e):=λ e=>(A1 e).comp BF;have a:∀ e,(P c).map (wK e)=q9:=(by intro e;unfold P wK;have:(λ f:qJ=>f.2 e)=(λ d:qu=>d e) ∘ DG:=rfl;rw[this,<- Kg (A1 e) BF,LW,BH,one_smul];exact Lk (μ:=λ _:Dp Z=>q9) e);refine⟨λ e=>⟨g e,a e⟩,?_⟩;rw[iIndepFun_iff_map_fun_eq_infinitePi_map g];simp_rw[a];have b:(λ f:qJ=>λ e=>wK e f)=DG:=rfl;rw[b,P,LW,BH,one_smul];rfl
lemma uc (c:A):IndepFun qO (λ b e=>wK e b) (P c):=by have a:IndepFun (Bg:qJ->q4) (DG:qJ->qu) (P c):=(by rw[indepFun_iff_map_prod_eq_prod_map_map Bt.aemeasurable BF.aemeasurable];unfold P;rw[Br.map_eq,FP.map_eq];have:(λ b:qJ=>(b.1,b.2))=id:=rfl;rw[this,Measure.map_id]);exact a.comp wU measurable_id
lemma wq {ωx:q4} (b:wr ωx) (m j:O) (h:j<(ωx (qo m)).1):q6 ωx (qg ωx m+j)=(ωx (qo m)).2 j+qC (qo m):=by have c:qg ωx m+j< qg ωx (m+1):=(by simp only[qg,A8];omega);have a:Gw (b (qg ωx m+j))=m:=(by have g:Gw (b (qg ωx m+j))<=m:=KW (b _) c;by_contra hne;have d:Gw (b (qg ωx m+j))+1<=m:=(by omega);have e:qg ωx (Gw (b (qg ωx m+j))+1)<=qg ωx m:=Da (HW d);have f:=FV (b (qg ωx m+j));omega);simp only[q6,b,↓reduceDIte,a,Nat.add_sub_cancel_left]
def CX (ωx:q4):Prop:=wr ωx/\(∀ q:V×V,∀ j:O,(ωx q).2 j∈w7)/\(∀ q:V×V,∀ j₁ j₂:O,j₁≠ j₂->(ωx q).2 j₁≠(ωx q).2 j₂)/\(∀ q:V×V,∀ j:O,(ωx q).2 j+qC q≠0)
lemma e9 {d:A} (o:0< d):∀ᵐ a ∂(PX d),CX a:=by have i:∀ᵐ a ∂(PX d),wr a:=(by rw[ae_iff];have i:=GZ (μ:=PX d) z7;rw[jE o,BH,KJ] at i;have s:PX d {a | wr a}ᶜ=0:=(ENNReal.add_right_inj (by simp:(1:Y)≠⊤)).mp (by simpa using i);exact s);have l:∀ᵐ a ∂(PX d),∀ q:V×V,∀ j:O,(a q).2 j∈w7:=(by rw[HD];intro q;rw[HD];intro j;have e:At (λ a:q4=>(a q).2 j) (PX d) qF:=(measurePreserving_eval_infinitePi (λ _:O=>qF) j).comp ((FP (μ:=N d) (ν:=Af (λ _:O=>qF))).comp (measurePreserving_eval_infinitePi (λ _:V×V=>wb d) q));rw[ae_iff];have f:{a:q4 | ¬ (a q).2 j∈w7}=(λ a:q4=>(a q).2 j) ⁻¹' w7ᶜ:=rfl;rw[f,e.measure_preimage zK.compl.nullMeasurableSet];unfold qF;rw[BZ zK.compl,Set.compl_inter_self,Kv]);have m:∀ᵐ a ∂(PX d),∀ q:V×V,∀ b c:O,b≠ c->(a q).2 b≠(a q).2 c:=(by rw[HD];intro q;rw[HD];intro b;rw[HD];intro c;by_cases hne:b=c;{exact LE _ λ _ h=>Di hne h};{have e:At (λ a:q4=>((a q).2 b,(a q).2 c)) (PX d) (qF.prod qF):=(by have h1':At (λ a:q4=>(a q).2) (PX d) (Af (λ _:O=>qF)):=FP.comp (measurePreserving_eval_infinitePi (λ _:V×V=>wb d) q);have h2':At (λ u:O->D=>(u b,u c)) (Af (λ _:O=>qF)) (qF.prod qF):=(by refine⟨(A1 b).prodMk (A1 c),?_⟩;exact Measure.infinitePi_map_eval_prod (P:=λ _:O=>qF) hne);exact h2'.comp h1');have g:(qF.prod qF) {p:D×D | p.1=p.2}=0:=(by rw[HH (N6 Bt BF)];have r:∀ x:D,qF (DW x ⁻¹' {p:D×D | p.1=p.2})=0:=(by intro x;have:DW x ⁻¹' {p:D×D | p.1=p.2}={x}:=(by ext y;simp[eq_comm]);rw[this,zX]);simp[zX]);rw[ae_iff];have k:{a:q4 | ¬ (b≠ c->(a q).2 b≠(a q).2 c)}=(λ a:q4=>((a q).2 b,(a q).2 c)) ⁻¹' {p:D×D | p.1=p.2}:=(by ext a;simp[hne]);rw[k,e.measure_preimage (N6 Bt BF).nullMeasurableSet,g]});have n:∀ᵐ a ∂(PX d),∀ q:V×V,∀ j:O,(a q).2 j+qC q≠0:=(by rw[HD];intro q;rw[HD];intro j;have e:At (λ a:q4=>(a q).2 j) (PX d) qF:=(measurePreserving_eval_infinitePi (λ _:O=>qF) j).comp (FP.comp (measurePreserving_eval_infinitePi (λ _:V×V=>wb d) q));rw[ae_iff];have f:{a:q4 | ¬ (a q).2 j+qC q≠0}=(λ a:q4=>(a q).2 j) ⁻¹' {-qC q}:=(by ext a;simp[add_eq_zero_iff_eq_neg]);rw[f,e.measure_preimage (Ae _).nullMeasurableSet,zX]);filter_upwards [i,l,m,n] with a i l m n;exact⟨i,l,m,n⟩
lemma CX.iNL {ωx:q4} (hc:CX ωx):A6 (q6 ωx)/\(∀ i,q6 ωx i≠0)/\∀ R:O,{i | q6 ωx i∈Metric.closedBall 0 (R:J)}.Finite:=by
 rcases hc with⟨hg,w,y,h6⟩;have b:∀ q j,(ωx q).2 j+qC q∈qL q:=λ q j=>by
  rw[<- wy];exact⟨(ωx q).2 j,w q j,rfl⟩
 have a:∀ k:O,∃ m j,j<(ωx (qo m)).1/\k=qg ωx m+j/\q6 ωx k=(ωx (qo m)).2 j+qC (qo m):=by
  intro k;let m:=Gw (hg k);have hd:k< qg ωx (m+1):=FV (hg k);have h4:qg ωx m<=k:=by
   cases hm:m with
   | zero=>simp[qg]
   | succ s=>have:=GD (hg k) (by omega:s< m);omega
  have hj:k-qg ωx m<(ωx (qo m)).1:=(by have l:qg ωx (m+1)=qg ωx m+(ωx (qo m)).1:=(by simp[qg,A8]);omega);refine⟨m,k-qg ωx m,hj,(Fj h4).symm,?_⟩;simp[q6,hg,m]
 refine⟨?_,?_,?_⟩;{intro h1 h2 v;rcases a h1 with⟨c,d,_,rfl,h7⟩;rcases a h2 with⟨h,e,_,rfl,h8⟩;rw[h7,h8] at v;have n:c=h:=(by by_contra hne;have o:=wa (qo.injective.ne hne);exact Ah.mp o (b (qo c) d) (v ▸ b (qo h) e));subst n;have p:d=e:=(by by_contra hne;exact y (qo c) d e hne (add_left_injective (qC (qo c)) v));subst p;rfl};{intro k;rcases a k with⟨m,j,_,_,hx⟩;rw[hx];exact h6 (qo m) j};{intro R;obtain⟨F,hF⟩:=zd (Ln (x:=(0:D)) (r:=(R:J)));let M:O:=(F.image qo.symm).sup id+1;refine (Finset.finite_toSet (S (qg ωx M))).subset λ k hk=>?_;simp only[A3] at hk;rcases a k with⟨m,j,hj,rfl,hx⟩;rw[hx] at hk;have t:qo m∈F:=(by have g:=hF hk;simp only[AB] at g;rcases g with⟨q,hh,z⟩;have h0:qo m=q:=(by by_contra hne;exact Ah.mp (wa hne) (b (qo m) j) z);rwa[h0]);have u:m< M:=(by have he:m<=(F.image qo.symm).sup id:=Finset.le_sup (f:=id) (A5.mpr ⟨qo m,t,qo.symm_apply_apply m⟩);omega);simp only[Df,AW];have h5:qg ωx (m+1)<=qg ωx M:=Da (HW u);have l:qg ωx (m+1)=qg ωx m+(ωx (qo m)).1:=(by simp[qg,A8]);omega}
lemma CX.cPS {ωx:q4} (hc:CX ωx) {B:Set D} {F:F0 (V×V)} (hF:B⊆⋃ q∈F,qL q):BU (q6 ωx) B=∑ q∈F,w3 ((λ p=>p+qC q) ⁻¹' B) (ωx q).1 (ωx q).2:=by
 have l:=hc.1;have n:=hc.2.1;have a:∀ q j,(ωx q).2 j+qC q∈qL q:=λ q j=>by
  rw[<- wy];exact⟨(ωx q).2 j,n q j,rfl⟩
 let b:F0 O:=F.biUnion λ q=>((S (ωx q).1).filter λ j=>(ωx q).2 j+qC q∈B).image (λ j=>qg ωx (qo.symm q)+j);have c:{i:O | q6 ωx i∈B}=(b:Set O):=by
  ext i;simp only[A3,Df,b,B7,A5,C,AW];constructor
  .
   intro hi;let m:=Gw (l i);have hd:i< qg ωx (m+1):=FV (l i);have y:qg ωx m<=i:=by
    cases hm:m with
    | zero=>simp[qg]
    | succ s=>have:=GD (l i) (by omega:s< m);omega
   have z:i-qg ωx m<(ωx (qo m)).1:=(by have h0:qg ωx (m+1)=qg ωx m+(ωx (qo m)).1:=(by simp[qg,A8]);omega);have h3:q6 ωx i=(ωx (qo m)).2 (i-qg ωx m)+qC (qo m):=(by simp[q6,l,m]);rw[h3] at hi;have u:qo m∈F:=(by have d:=hF hi;simp only[AB] at d;rcases d with⟨q,u,t⟩;have v:qo m=q:=(by by_contra r;exact Ah.mp (wa r) (a (qo m) _) t);rwa[v]);exact⟨qo m,u,i-qg ωx m,⟨z,hi⟩,by simp[Fj y]⟩
  {rintro⟨q,_,j,⟨z,hB⟩,rfl⟩;have hj':j<(ωx (qo (qo.symm q))).1:=(by simpa using z);rw[wq l (qo.symm q) j hj'];simpa using hB}
 rw[BU,c,Ms];have o:Gy (F:Set (V×V)) λ q=>((S (ωx q).1).filter λ j=>(ωx q).2 j+qC q∈B).image (λ j=>qg ωx (qo.symm q)+j):=(by intro e _ f _ r;rw[Gk,AY];intro k h6 h7;rcases A5.mp h6 with⟨g,h8,rfl⟩;rcases A5.mp h7 with⟨h,h9,ha⟩;have h1:=AW.mp (C.mp h8).1;have h2:=AW.mp (C.mp h9).1;have h4:=wq l (qo.symm e) g (by simpa using h1);have w:=wq l (qo.symm f) h (by simpa using h2);rw[ha] at w;have x:=h4.symm.trans w;simp only[G2] at x;exact Ah.mp (wa r) (a e g) (x ▸ a f h));rw[Finset.card_biUnion o];refine Ac rfl λ q _=>?_;rw[F3 _ (add_right_injective _)];rfl
lemma eT {Ω ι:Type*} [Ft Ω] [Dx ι] {μ:M Ω} {f:ι->Ω->O} (c:∀ i,G (f i)) {ν:ι->M O} [∀ i,SigmaFinite (ν i)] (h:∀ g:ι->O,μ {a | ∀ i,f i a=g i}=∏ i:ι,ν i {g i}):μ.map (λ a i=>f i a)=Ai ν:=by refine FJ λ g=>?_;rw[B4 (As _ c) (Ae g),Gn];have b:(λ a i=>f i a) ⁻¹' {g}={a | ∀ i,f i a=g i}:=(by ext a;simp[DY]);rw[b,h g]
lemma eh {Ω ι κ:Type*} [Ft Ω] [Dx ι] [Dx κ] {μ:M Ω} {f:ι->Ω->(κ->O)} (c:∀ i,G (f i)) {ν:ι->M (κ->O)} [∀ i,SigmaFinite (ν i)] (h:∀ g:ι->(κ->O),μ {a | ∀ i,f i a=g i}=∏ i:ι,ν i {g i}):μ.map (λ a i=>f i a)=Ai ν:=by refine FJ λ g=>?_;rw[B4 (As _ c) (Ae g),Gn];have b:(λ a i=>f i a) ⁻¹' {g}={a | ∀ i,f i a=g i}:=(by ext a;simp[DY]);rw[b,h g]
lemma eI {Ω ι:Type*} [Ft Ω] [Dx ι] {μ:M Ω} [Bz μ] {f:ι->Ω->O} (a:∀ i,G (f i)) (h:∀ g:ι->O,μ {b | ∀ i,f i b=g i}=∏ i:ι,μ.map (f i) {g i}):Ga f μ:=(Do (λ i=>(a i).aemeasurable)).mpr (eT a h)
lemma ea {Ω ι κ:Type*} [Ft Ω] [Dx ι] [Dx κ] {μ:M Ω} [Bz μ] {f:ι->Ω->(κ->O)} (a:∀ i,G (f i)) (h:∀ g:ι->(κ->O),μ {b | ∀ i,f i b=g i}=∏ i:ι,μ.map (f i) {g i}):Ga f μ:=(Do (λ i=>(a i).aemeasurable)).mpr (eh a h)
lemma jd {Ω ι:Type*} [Ft Ω] [Dx ι] {μ:M Ω} [Bz μ] {f g:ι->Ω->O} (d:∀ i,G (g i)) (c:Ga g μ) (h:∀ i,f i=ᵐ[μ] g i):Ga f μ:=by have b:∀ i,AEMeasurable (f i) μ:=λ i=>(d i).aemeasurable.congr (h i).symm;rw[Do b];have a:(λ e i=>f i e)=ᵐ[μ] (λ e i=>g i e):=(by have j:∀ᵐ e ∂μ,∀ i:ι,f i e=g i e:=HD.mpr h;filter_upwards [j] with e l;funext i;exact l i);rw[Mq a];have k:(λ i:ι=>μ.map (f i))=(λ i:ι=>μ.map (g i)):=(by funext i;exact Mq (h i));rw[k];exact (Do (λ i=>(d i).aemeasurable)).mp c
lemma zT {Ω ι:Type*} [Ft Ω] [Dx ι] {μ:M Ω} [Bz μ] {f:ι->Ω->O} (h:∀ i,G (f i)) (d:Ga f μ) (g:ι->O):μ {a | ∀ i,f i a=g i}=∏ i:ι,μ.map (f i) {g i}:=by have b:=(Do (λ i=>(h i).aemeasurable)).mp d;have e:=L (λ m:M (ι->O)=>m {g}) b;rw[B4 (As _ h) (Ae g),Gn] at e;have c:(λ a i=>f i a) ⁻¹' {g}={a | ∀ i,f i a=g i}:=(by ext a;simp[DY]);rwa[c] at e
lemma ex {d:A} (k1:0< d):IsPoissonProcess (P d) (d:J) qO:=by
 have t:∀ᵐ c ∂(P d),CX c.1:=(Br (μ:=PX d) (ν:=PD)).quasiMeasurePreserving.ae (e9 k1);refine⟨zn,?_,?_,?_⟩;{filter_upwards [t] with c hc;exact hc.iNL}
 .
  intro B hBm hBb k;obtain⟨F,hF⟩:=zd hBb;let Cq:(V×V)->qJ->O:=λ q c=>w3 ((λ p=>p+qC q) ⁻¹' B) (c.1 q).1 (c.1 q).2;have v:∀ q,G0 (Cq q):=λ q=>(wx (hBm.preimage (By _))).comp ((A1 q).comp Bt);have hj:∀ q,HasLaw (Cq q) (N (d*(AF (B∩qL q)).toNNReal)) (P d):=(by intro q;refine⟨(v q).aemeasurable,?_⟩;have hk:At (λ c:qJ=>c.1 q) (P d) (wb d):=(measurePreserving_eval_infinitePi (λ _:V×V=>wb d) q).comp Br;have hl:(P d).map (Cq q)=(wb d).map (λ x:wv=>w3 ((λ p=>p+qC q) ⁻¹' B) x.1 x.2):=(by have w:Cq q=(λ x:wv=>w3 ((λ p=>p+qC q) ⁻¹' B) x.1 x.2) ∘ (λ c:qJ=>c.1 q):=rfl;rw[w,<- Kg (wx (hBm.preimage (By _))) hk.measurable,hk.map_eq]);rw[hl];refine FJ λ n=>?_;rw[B4 (wx (hBm.preimage (By _))) (Ae n)];have h5:=zG d (r:=1) (λ _=>(λ p=>p+qC q) ⁻¹' B) (λ _=>hBm.preimage (By _)) (λ i j hG=>Di (BO i j) hG) (λ _=>n);simp only[MT,Mm,MJ,Ko] at h5;rw[zF q hBm] at h5;exact h5);have h9:Ga Cq (P d):=(by have hu:Ga (λ(q:V×V) (c:qJ)=>c.1 q) (P d):=(by rw[iIndepFun_iff_map_fun_eq_infinitePi_map (X:=λ(q:V×V) (c:qJ)=>c.1 q) (λ q=>(A1 q).comp Bt)];have hm:(P d).map Bg=PX d:=Br.map_eq;have hH:(P d).map (λ c q=>c.1 q)=PX d:=hm;rw[hH];have hv:∀ q,(P d).map (λ c=>c.1 q)=wb d:=λ q=>((measurePreserving_eval_infinitePi (λ _:V×V=>wb d) q).comp Br).map_eq;simp_rw[hv];rfl);exact hu.comp (λ q=>λ x:wv=>w3 ((λ p=>p+qC q) ⁻¹' B) x.1 x.2) (λ q=>wx (hBm.preimage (By _))));have he:∀(G:F0 (V×V)),HasLaw (λ c=>∑ q∈G,Cq q c) (N (∑ q∈G,d*(AF (B∩qL q)).toNNReal)) (P d):=by
   intro G
   induction G using KM with
   | empty=>
    refine⟨A4.aemeasurable,?_⟩;refine FJ λ n=>?_;simp only[Finset.sum_empty];rw[B4 A4 (Ae n),Bm]
    cases n with
    | zero=>simp
    | succ n=>simp
   | insert a s ha ih=>have hn:IndepFun (Cq a) (λ c=>∑ q∈s,Cq q c) (P d):=(by have h1:=h9.indepFun_finset ({a}:F0 (V×V)) s (by simp[ha]) v;have h2:Cq a=(λ f:↥({a}:F0 (V×V))->O=>f ⟨a,by simp⟩) ∘ (λ c (i:↥({a}:F0 (V×V)))=>Cq i.1 c):=rfl;have h3:(λ c=>∑ q∈s,Cq q c)=(λ f:↥s->O=>∑ i:↥s,f i) ∘ (λ c (i:↥s)=>Cq i.1 c):=(by ext c;exact (Finset.sum_attach s (λ q=>Cq q c)).symm);rw[h2,h3];exact h1.comp (A1 _) (BC _ λ i _=>A1 i));have hJ:=hn.hasLaw_add_poissonMeasure (hj a) ih;simpa[Fe ha,Pi.add_def] using hJ
  have h6:(∑ q∈F,d*(AF (B∩qL q)).toNNReal:A)=d*(AF B).toNNReal:=by
   rw[<- Ar];congr 1;have hC:B=⋃ q∈F,(B∩qL q):=(by ext x;constructor;{intro hx;rcases Gi.mp (hF hx) with⟨q,hW,hX⟩;exact Gi.mpr ⟨q,hW,hx,hX⟩};{intro hx;rcases Gi.mp hx with⟨_,_,hY,_⟩;exact hY});have hK:AF B=∑ q∈F,AF (B∩qL q):=by
    conv_lhs=>rw[hC]
    exact Bc (λ k2 _ k3 _ hZ=>(wa hZ).mono Gf Gf) (λ q _=>hBm.inter (zh q))
   have hL:∀ q∈F,AF (B∩qL q)≠⊤:=λ q _=>by
    refine F2 ?_ (Dv Gf);have hb:AF (qL q)=1:=(by rw[<- Set.univ_inter (qL q),<- zF q Gv];simp);simp[hb]
   rw[hK,ENNReal.toNNReal_sum hL]
  have hw:(λ c=>BU (qO c) B)=ᵐ[P d] (λ c=>∑ q∈F,Cq q c):=(by filter_upwards [t] with c hc;exact hc.cPS hF);have hf:P d {c | BU (qO c) B=k}=P d {c | ∑ q∈F,Cq q c=k}:=(by refine measure_congr ?_;filter_upwards [hw] with c hV;change (BU (qO c) B=k)=(∑ q∈F,Cq q c=k);rw[hV]);rw[hf];have ho:=he F;rw[h6] at ho;have h4:=L (λ μ:M O=>μ {k}) ho.map_eq;rw[B4 (BC _ λ q _=>v q) (Ae k),Bm] at h4;have hg:((d*(AF B).toNNReal:A):J)=(d:J)*(AF B).toReal:=(by simp only[Lt];rfl);rw[hg] at h4;exact h4
 .
  intro n B hB hA;have hy:Hk (⋃ i:I n,B i):=Bornology.isBounded_iUnion.mpr λ i=>(hB i).2;obtain⟨F,hF⟩:=zd hy;let C:(V×V)->I n->qJ->O:=λ q i c=>w3 ((λ p=>p+qC q) ⁻¹' B i) (c.1 q).1 (c.1 q).2;have l:∀ q i,G0 (C q i):=λ q i=>(wx ((hB i).1.preimage (By _))).comp ((A1 q).comp Bt);let m:=F.card;let y:I m ≃ ↥F:=F.equivFin.symm;let e:I m->V×V:=λ a=>(y a).1;have z:Ga (λ(p:I m×I n)=>C (e p.1) p.2) (P d):=by
   refine eI (λ p=>l (e p.1) p.2) λ f=>?_;have hM:{c:qJ | ∀ p:I m×I n,C (e p.1) p.2 c=f p}=
    Bg ⁻¹' ((F:Set (V×V)).pi λ q=>
     if o:q∈F then
      {x:wv | ∀ i:I n,w3 ((λ p=>p+qC q) ⁻¹' B i) x.1 x.2=f (y.symm ⟨q,o⟩,i)}
     else Ay):=by
    ext c;simp only[Ao,A3,Hn,Df];constructor;{intro h q o;simp only[o,↓reduceDIte,A3];intro i;have:=h (y.symm ⟨q,o⟩,i);simpa[e] using this};{rintro h ⟨a,i⟩;have o:e a∈F:=(y a).2;have:=h (e a) o;simp only[o,↓reduceDIte,A3] at this;have h1:=this i;have hd:y.symm ⟨e a,o⟩=a:=(by apply y.injective;rw[G2]);rwa[hd] at h1}
   have h0:∀ q (o:q∈F),B0
    {x:wv | ∀ i:I n,w3 ((λ p=>p+qC q) ⁻¹' B i) x.1 x.2=f (y.symm ⟨q,o⟩,i)}:=by
    intro q o;have:{x:wv | ∀ i:I n,w3 ((λ p=>p+qC q) ⁻¹' B i) x.1 x.2=f (y.symm ⟨q,o⟩,i)}=⋂ i:I n,(λ x:wv=>w3 ((λ p=>p+qC q) ⁻¹' B i) x.1 x.2) ⁻¹' {f (y.symm ⟨q,o⟩,i)}:=(by ext x;simp);rw[this];exact B5 λ i=>(wx ((hB i).1.preimage (By _))) (Ae _)
   have hh:B0 ((F:Set (V×V)).pi λ q=>
    if o:q∈F then
     {x:wv | ∀ i:I n,w3 ((λ p=>p+qC q) ⁻¹' B i) x.1 x.2=f (y.symm ⟨q,o⟩,i)}
    else Ay):=by
    refine GU (Finset.countable_toSet F) λ q o=>?_;simp only[Df] at o;simp only[o,↓reduceDIte];exact h0 q o
   rw[hM];have hp:P d (Bg ⁻¹' ((F:Set (V×V)).pi λ q=>
    if o:q∈F then
     {x:wv | ∀ i:I n,w3 ((λ p=>p+qC q) ⁻¹' B i) x.1 x.2=f (y.symm ⟨q,o⟩,i)}
    else Ay))=
    PX d ((F:Set (V×V)).pi λ q=>
     if o:q∈F then
      {x:wv | ∀ i:I n,w3 ((λ p=>p+qC q) ⁻¹' B i) x.1 x.2=f (y.symm ⟨q,o⟩,i)}
     else Ay):=
    Br.measure_preimage hh.nullMeasurableSet
   rw[hp];unfold PX;rw[BA _ (λ q o=>by simp only[o,↓reduceDIte];exact h0 q o)];have hD:∀(q:V×V) (i:I n) (k:O),(P d).map (C q i) {k}=N (d*(qF ((λ p=>p+qC q) ⁻¹' B i)).toNNReal) {k}:=(by intro q i k;have hk:At (λ c:qJ=>c.1 q) (P d) (wb d):=(measurePreserving_eval_infinitePi (λ _:V×V=>wb d) q).comp Br;have w:C q i=(λ x:wv=>w3 ((λ p=>p+qC q) ⁻¹' B i) x.1 x.2) ∘ (λ c:qJ=>c.1 q):=rfl;rw[w,<- Kg (wx ((hB i).1.preimage (By _))) hk.measurable,hk.map_eq,B4 (wx ((hB i).1.preimage (By _))) (Ae k)];have h5:=zG d (r:=1) (λ _=>(λ p=>p+qC q) ⁻¹' B i) (λ _=>(hB i).1.preimage (By _)) (λ a b k0=>Di (BO a b) k0) (λ _=>k);simp only[MT,Mm,MJ,Ko] at h5;exact h5);have hN:(∏ q∈F,wb d (if o:q∈F then
    {x:wv | ∀ i:I n,w3 ((λ p=>p+qC q) ⁻¹' B i) x.1 x.2=f (y.symm ⟨q,o⟩,i)}
    else Ay))=
    ∏ a:I m,∏ i:I n,(P d).map (C (e a) i) {f (a,i)}:=by
    rw[<- F8 F,<- Ge y];refine A9 rfl λ a _=>?_;have o:(y a).1∈F:=(y a).2;simp only[o,↓reduceDIte];have hr:Pairwise λ i j:I n=>G8 ((λ p=>p+qC (e a)) ⁻¹' B i) ((λ p=>p+qC (e a)) ⁻¹' B j):=λ i j hG=>(hA hG).preimage _;have h5:=zG d (λ i=>(λ p=>p+qC (e a)) ⁻¹' B i) (λ i=>(hB i).1.preimage (By _)) hr (λ i=>f (a,i));have hd:y.symm ⟨(y a).1,o⟩=a:=(by apply y.injective;rw[G2]);simp only[hd];rw[show wb d _ = _ from h5];refine A9 rfl λ i _=>(hD (e a) i (f (a,i))).symm
   rw[hN,H2]
  have h7:Ga (λ(i:I n) (c:qJ)=>(λ a:I m=>C (e a) i c)) (P d):=by
   have hO:∀ i:I n,G0 (λ c (a:I m)=>C (e a) i c):=λ i=>As _ λ a=>l (e a) i;refine ea hO λ g=>?_;let f:I m×I n->O:=λ p=>g p.2 p.1;have hs:{c:qJ | ∀ i:I n,(λ a:I m=>C (e a) i c)=g i}=
    {c:qJ | ∀ p:I m×I n,C (e p.1) p.2 c=f p}:=by
    ext c;simp only[A3,DY,Prod.forall,f];exact⟨λ h a b=>h b a,λ h b a=>h a b⟩
   have h1:=zT (λ p:I m×I n=>l (e p.1) p.2) z f;rw[hs,h1,H2,Finset.prod_comm];refine A9 rfl λ i _=>?_;have hi:Ga (λ a:I m=>C (e a) i) (P d):=z.precomp (g:=λ a:I m=>(a,i)) (λ _ _ h=>by simpa using h);have h2:=zT (λ a:I m=>l (e a) i) hi (g i);have hz:(P d).map (λ c (a:I m)=>C (e a) i c) {g i}=P d {c:qJ | ∀ a:I m,C (e a) i c=g i a}:=(by rw[B4 (hO i) (Ae (g i))];congr 1;ext c;simp[DY]);rw[hz,h2]
  have h8:Ga (λ(i:I n) (c:qJ)=>∑ q∈F,C q i c) (P d):=(by have w:=h7.comp (λ _ (u:I m->O)=>∑ a:I m,u a) (λ _=>BC _ λ a _=>A1 a);have hT:(λ(i:I n)=>(λ u:I m->O=>∑ a:I m,u a) ∘ (λ c (a:I m)=>C (e a) i c))=(λ(i:I n) (c:qJ)=>∑ q∈F,C q i c):=(by funext i c;dsimp only[Hs,e];rw[HQ y (λ q:↥F=>C q.1 i c),Gz F (λ q=>C q i c)]);rwa[hT] at w);have ht:∀ i:I n,(λ c=>BU (qO c) (B i))=ᵐ[P d] (λ c=>∑ q∈F,C q i c):=(by intro i;have hU:B i⊆⋃ q∈F,qL q:=(Set.subset_iUnion B i).trans hF;filter_upwards [t] with c hc;exact hc.cPS hU);exact jd (λ i=>BC _ λ q _=>l q i) h8 ht
lemma eP {c:Type*} [Dx c] {α:Type*} [Ft α] (μ:c->M α) [∀ i,SigmaFinite (μ i)] (f:c->α->Y) (v:∀ i,G0 (f i)):(∫⁻ x:c->α,∏ i:c,f i (x i) ∂(Ai μ))=∏ i:c,∫⁻ t:α,f i t ∂(μ i):=by
 have o:∀(k:O) (l:I k->M α) [∀ i,SigmaFinite (l i)] (g:I k->α->Y),(∀ i,G0 (g i))->(∫⁻ x:I k->α,∏ i:I k,g i (x i) ∂(Ai l))=∏ i:I k,∫⁻ t:α,g i t ∂(l i):=by
  intro k
  induction k with
  | zero=>intro l _ g _;simp only[Finset.univ_eq_empty,Finset.prod_empty,lintegral_const,Bf];have w:(Ai l) Ay=1:=(by have:=Fo l (λ _:I 0=>Ay);simpa using this);exact w
  | succ k ih=>intro l _ g u;have m:=HB l 0;let G:α×(I k->α)->Y:=λ p=>g 0 p.1*∏ i:I k,g i.succ (p.2 i);have q:G0 G:=((u 0).comp Bt).mul (Fp _ λ i _=>(u i.succ).comp ((A1 i).comp BF));have d:(λ x:I (k+1)->α=>∏ i:I (k+1),g i (x i))=λ x=>G (Ky (λ _=>α) 0 x):=(by funext x;simp only[G,MeasurableEquiv.piFinSuccAbove_apply,D4,Fin.removeNth_apply];rfl);rw[d,m.lintegral_comp q];dsimp only[G];rw[lintegral_prod_mul (f:=g 0) (g:=λ y:I k->α=>∏ i:I k,g i.succ (y i)) (u 0).aemeasurable (Fp _ λ i _=>(u i.succ).comp (A1 i)).aemeasurable];simp only[Fin.succAbove_zero];rw[ih (λ i=>l i.succ) (λ i=>g i.succ) (λ i=>u i.succ),D4]
 let e:c ≃ I (AR c):=My c;let a:(c->α)->(I (AR c)->α):=λ f j=>f (e.symm j);have b:G0 a:=As _ λ j=>A1 (e.symm j);have m:At a (Ai μ) (Ai λ i=>μ (e.symm i)):=(by refine⟨b,(Lz λ s z=>?_).symm⟩;rw[B4 b (AH z)];have r:a ⁻¹' Ay.pi s=Ay.pi (λ j=>s (e j)):=(by ext f;simp only[Ao,DD,a];exact⟨λ h j=>by simpa using h (e j),λ h i=>by simpa using h (e.symm i)⟩);rw[r,Fo];exact (Ge e.symm (λ j=>μ j (s (e j)))).symm.trans (A9 rfl λ i _=>by simp));let G':(I (AR c)->α)->Y:=λ y=>∏ j:I (AR c),f (e.symm j) (y j);have n:G0 G':=Fp _ λ j _=>(v (e.symm j)).comp (A1 j);have d:(λ x:c->α=>∏ i:c,f i (x i))=λ x=>G' (a x):=(by funext x;exact (Ge e.symm (λ i=>f i (x i))).symm);rw[d,m.lintegral_comp n];dsimp only[G'];rw[o (AR c) (λ j=>μ (e.symm j)) (λ j=>f (e.symm j)) (λ j=>v (e.symm j))];exact Ge e.symm (λ i=>∫⁻ t,f i t ∂(μ i))
lemma w8 (c:A) (m:O):∫⁻ N:O,(Aw N m:Y) ∂(N0 c)=(c:Y)^m:=by
 rw[GM];simp_rw[Bm];have o:∀ N:O,(Aw N m:Y)*E (H (-(c:J))*(c:J)^N/(N.factorial:J))=if m<=N then (c:Y)^m*N0 c {N-m} else 0:=(by intro N;split_ifs with q;{rw[Bm];have k:Aw N m*(N-m).factorial=N.factorial:=(by simpa[Bq] using Lj q);have e:(0:J)<(N.factorial:J):=(by exact_mod_cast B9 N);have a:(0:J)<((N-m).factorial:J):=(by exact_mod_cast B9 (N-m));have g:(c:Y)^m=E ((c:J)^m):=(by rw[Bo c.coe_nonneg];simp);have b:(Aw N m:Y)=E (Aw N m:J):=(by rw[B6]);rw[b,g,<- Ab (B2 _),<- Ab (HC c.coe_nonneg _)];congr 1;have l:(Aw N m:J)*((N-m).factorial:J)=(N.factorial:J):=(by exact_mod_cast k);have n:(c:J)^N=(c:J)^m*(c:J)^(N-m):=(by conv_lhs=>rw[<- Fj q,L1]);rw[n];have t:(Aw N m:J)=(N.factorial:J)/((N-m).factorial:J):=(by rw[eq_div_iff a.ne'];exact l);rw[t];field_simp[e.ne',a.ne']};{have u:Aw N m=0:=Nat.descFactorial_eq_zero_iff_lt.mpr (by omega);simp[u]});simp_rw[o];have p:=(add_left_injective m).tsum_eq (f:=λ N:O=>if m<=N then (c:Y)^m*N0 c {N-m} else 0)
  (λ N hN=>by
   have r:m<=N:=(by by_contra hlt;exact hN (by simp[hlt]));exact⟨N-m,HU r⟩)
 rw[<- p];simp only[Ly,↓reduceIte,LP];rw[AU];have h:(∑' d:O,N0 c {d})=1:=(by rw[<- Fm (λ i j s=>Fw.mpr s) (λ _=>Ae _)];have:(⋃ d:O,({d}:Set O))=Ay:=(by ext x;simp);rw[this,BH]);rw[h,Bb]
lemma e8 (a:A):∫⁻ N:O,E (((N:J)-(a:J))^2) ∂(N0 a)=(a:Y):=by
 have l:∫⁻ N:O,(N:Y) ∂(N0 a)=(a:Y):=(by simpa[Hj] using w8 a 1);have m:∫⁻ N:O,((N*(N-1):O):Y) ∂(N0 a)=(a:Y)^2:=(by simpa[Kw,Hj,Bq] using w8 a 2);have j:∫⁻ N:O,E ((N:J)^2) ∂(N0 a)=(a:Y)^2+(a:Y):=by
  have e:∀ N:O,E ((N:J)^2)=((N*(N-1):O):Y)+(N:Y):=by
   intro N;have g:N*N=N*(N-1)+N:=by cases N with | zero=>simp | succ k=>simp[Nat.mul_succ]
   rw[sq,<- M9,B6,g,Hd]
  simp_rw[e];rw[lintegral_add_left (by fun_prop),m,l]
 have d:∫⁻ N:O,E (2*(a:J)*(N:J)) ∂(N0 a)=2*(a:Y)^2:=(by have e:∀ N:O,E (2*(a:J)*(N:J))=(2*(a:Y))*(N:Y):=(by intro N;rw[Ab (by positivity),B6,Ab (by norm_num)];simp);simp_rw[e];rw[HY _ (by fun_prop),l,sq,AA]);have c:∀ N:O,E (((N:J)-(a:J))^2)+E (2*(a:J)*(N:J))=E ((N:J)^2)+E ((a:J)^2):=(by intro N;rw[<- Bx (AG _) (by positivity),<- Bx (AG _) (AG _)];congr 1;ring);have b :(∫⁻ N:O,E (((N:J)-(a:J))^2) ∂(N0 a))+(∫⁻ N:O,E (2*(a:J)*(N:J)) ∂(N0 a))=(∫⁻ N:O,E ((N:J)^2) ∂(N0 a))+(∫⁻ _N:O,E ((a:J)^2) ∂(N0 a)):=(by rw[<- lintegral_add_left (by fun_prop),<- lintegral_add_left (by fun_prop)];exact lintegral_congr c);rw[d,j,lintegral_const,BH,Bb] at b;have f:E ((a:J)^2)=(a:Y)^2:=(by rw[Bo a.coe_nonneg];simp);rw[f] at b;have h:(a:Y)^2+(a:Y)+(a:Y)^2=(a:Y)+2*(a:Y)^2:=(by rw[two_mul];ring);rw[h] at b;have i:(2*(a:Y)^2)≠⊤:=(by finiteness);exact (LV i).mp b
lemma eU {r:A} (g:0< r) {a:J} (e:0< a):N0 r {N:O | (N:J)<(1-a)*(r:J)} <=E (1/(a^2*(r:J))):=by
 have h:E ((a*(r:J))^2)*N0 r {N:O | (N:J)<(1-a)*(r:J)}<=(r:Y):=by
  calc
   E ((a*(r:J))^2)*N0 r {N:O | (N:J)<(1-a)*(r:J)} = ∫⁻ N in {N:O | (N:J)<(1-a)*(r:J)},E ((a*(r:J))^2) ∂(N0 r):=by rw[Kd]
   _<=∫⁻ N in {N:O | (N:J)<(1-a)*(r:J)},E (((N:J)-(r:J))^2) ∂(N0 r):=by refine Lm (BW (measurable_from_top) A4) λ N hN=>?_;refine Aj ?_;change (N:J)<(1-a)*(r:J) at hN;have i:a*(r:J)<=(r:J)-(N:J):=(by linarith);nlinarith[FC e (show (0:J)< r from g)]
   _<=∫⁻ N:O,E (((N:J)-(r:J))^2) ∂(N0 r):=Kj _ _
   _ = (r:Y):=e8 r
 have b:0<(a*(r:J))^2:=HK (FC e (show (0:J)< r from g));have d:E ((a*(r:J))^2)≠0:=(KQ.mpr b).ne';have c:E ((a*(r:J))^2)≠⊤:=D6
 calc
  N0 r {N:O | (N:J)<(1-a)*(r:J)} <= (r:Y)/E ((a*(r:J))^2):=(ENNReal.le_div_iff_mul_le (GN d) (GN c)).mpr (by rwa[Bq])
  _ = E (1/(a^2*(r:J))):=by rw[show (r:Y)=E (r:J) by simp,<- Lw b];congr 1;have f:(r:J)≠0:=(show (0:J)< r from g).ne';field_simp[e.ne',f]
lemma jQ {ι:Type*} (s:F ι) (B:ι->Set D) (hB:∀ i∈s,B0 (B i)/\Hk (B i)) {v:J} (hv:0< v) (r:∀ i∈s,v≤(AF (B i)).toReal) {c:A} (z:0< c) {e:J} (h4:0< e) (h7:e<1):P c {f | ∃ i∈s,(BU (qO f) (B i):J)<(1-e)*(c:J)*v} ≤ (s.card:Y)*E (1/(e^2*(c:J)*v)):=by
 have u:{f:qJ | ∃ i∈s,(BU (qO f) (B i):J)<(1-e)*(c:J)*v} ⊆ ⋃ i∈s,{f:qJ | (BU (qO f) (B i):J)<(1-e)*(c:J)*v}:=(by intro f h2;simpa using h2);refine (Dv u).trans ((GY s _).trans ?_);have t:∀ i∈s,P c {f:qJ | (BU (qO f) (B i):J)<(1-e)*(c:J)*v} <=E (1/(e^2*(c:J)*v)):=by
  intro i y;have w:=ex z;let h:A:=c*(AF (B i)).toNNReal;have d:(h:J)=(c:J)*(AF (B i)).toReal:=(by dsimp only[h];rw[Lt];rfl);have n:0< h:=(by have:(0:J)<(h:J):=(by rw[d];exact FC (show (0:J)< c from z) (AV hv (r i y)));exact_mod_cast this);have x:∀ k:O,P c {f | BU (qO f) (B i)=k}=N0 h {k}:=(by intro k;have hk:=w.2.2.1 (B i) (hB i y).1 (hB i y).2 k;rw[Bm,d];exact hk);let K:O:=FQ ((1-e)*(c:J)*v);have o:{f:qJ | (BU (qO f) (B i):J)<(1-e)*(c:J)*v}=
   ⋃ k∈(S K).filter (λ k:O=>(k:J)<(1-e)*(c:J)*v),
    {f:qJ | BU (qO f) (B i)=k}:=by
   ext f;simp only[A3,AB,C,AW];constructor;{intro g;refine⟨BU (qO f) (B i),⟨?_,g⟩,rfl⟩;exact Mr.mpr g};{rintro⟨k,⟨_,g⟩,heq⟩;rwa[heq]}
  have j:{N:O | (N:J)<(1-e)*(c:J)*v}=⋃ k∈(S K).filter (λ k:O=>(k:J)<(1-e)*(c:J)*v),({k}:Set O):=(by ext N;simp only[A3,AB,C,AW,AM];constructor;{intro g;exact⟨N,⟨Mr.mpr g,g⟩,rfl⟩};{rintro⟨k,⟨_,g⟩,rfl⟩;exact g});rw[o];have p:P c (⋃ k∈(S K).filter (λ k:O=>(k:J)<(1-e)*(c:J)*v),
   {f:qJ | BU (qO f) (B i)=k}) <=
   ∑ k∈(S K).filter (λ k:O=>(k:J)<(1-e)*(c:J)*v),P c {f:qJ | BU (qO f) (B i)=k}:=
   GY _ _
  refine p.trans ?_;simp_rw[x];rw[<- Bc (λ a _ b _ h3=>Fw.mpr h3) (λ _ _=>Ae _),<- j];have l:{N:O | (N:J)<(1-e)*(c:J)*v} ⊆
   {N:O | (N:J)<(1-e)*(h:J)}:=by
   intro N hN;simp only[A3] at hN ⊢
   rw[d];have h1:(1-e)*(c:J)*v<=(1-e)*((c:J)*(AF (B i)).toReal):=(by have h0:0<=(1-e)*(c:J):=Dq (by linarith) c.coe_nonneg;nlinarith[r i y]);linarith
  refine (Dv l).trans ((eU n h4).trans ?_);refine Aj ?_;rw[d];have m:0< e^2*(c:J)*v:=(by positivity);have q:e^2*(c:J)*v<=e^2*((c:J)*(AF (B i)).toReal):=(by have h0:0<=e^2*(c:J):=(by positivity);nlinarith[r i y]);exact one_div_le_one_div_of_le m q
 refine (Am t).trans ?_;simp[BM]
lemma jV {n:O} (hn:1<=n) (e:I n->Dp Z) (he:A6 e) {a:J} (r:0< a):PD {b:qu | ∑ k:I n,b (e k)≤ a} ≤ E ((H 1*a/(n:J))^n):=by
 let s:J:=(n:J)/a;have h:0< s:=Hm (by exact_mod_cast hn) r;have c:PD {b:qu | ∑ k:I n,b (e k)≤ a} ≤ E (H (s*a))*∫⁻ b:qu,∏ k:I n,E (H (-s*b (e k))) ∂PD:=by
  have u:∀ b∈{b:qu | ∑ k:I n,b (e k)≤ a},(1:Y)<=E (H (s*a))*∏ k:I n,E (H (-s*b (e k))):=(by intro b h0;simp only[A3] at h0;rw[<- BV (λ k _=>(Ap _).le),<- LY,<- Ab (Ap _).le,<- Bp,<- FY];refine Aj ?_;rw[Mt];rw[<- Ar];nlinarith);have m:B {b:qu | ∑ k:I n,b (e k)≤ a}:=BX (BC _ λ k _=>A1 (e k)) A4
  calc
   PD {b:qu | ∑ k:I n,b (e k)≤ a} = ∫⁻ _ωd in {b:qu | ∑ k:I n,b (e k)≤ a},(1:Y) ∂PD:=by rw[Kd,Bf]
   _≤∫⁻ b in {b:qu | ∑ k:I n,b (e k)≤ a},(E (H (s*a))*∏ k:I n,E (H (-s*b (e k)))) ∂PD:=Lm m u
   _<=∫⁻ b:qu,(E (H (s*a))*∏ k:I n,E (H (-s*b (e k)))) ∂PD:=Kj _ _
   _ = E (H (s*a))*∫⁻ b:qu,∏ k:I n,E (H (-s*b (e k))) ∂PD:=HY _ (Fp _ λ k _=>BG.comp (Du.comp (A4.mul (A1 (e k)))))
 have v:At (λ(b:qu) (k:I n)=>b (e k)) PD (Ai λ _:I n=>q9):=(by refine⟨As _ λ k=>A1 (e k),?_⟩;have o:Ga (λ(k:I n) (b:qu)=>b (e k)) PD:=(iIndepFun_infinitePi (P:=λ _:Dp Z=>q9) (λ _=>measurable_id)).precomp he;have i:∀ k:I n,PD.map (λ b:qu=>b (e k))=q9:=λ k=>Lk (μ:=λ _:Dp Z=>q9) (e k);have w:=(Do (λ k:I n=>(A1 (e k)).aemeasurable)).mp o;simpa[i] using w);have d:(∫⁻ b:qu,∏ k:I n,E (H (-s*b (e k))) ∂PD)=(E (1/(1+s)))^n:=(by have p:G (λ x:I n->J=>∏ k:I n,E (H (-s*x k))):=Fp _ λ k _=>BG.comp (Du.comp (A4.mul (A1 k)));have q:=v.lintegral_comp p;rw[q,eP (μ:=λ _:I n=>q9) (f:=λ(_:I n) (t:J)=>E (H (-s*t)))];{simp only[jl h.le,D9,Be,Bd]};{intro k;fun_prop});refine c.trans ?_;rw[d];have y:s*a=(n:J):=(by dsimp only[s];field_simp[r.ne']);rw[y,<- Bo (by positivity),<- Ab (Ap _).le];refine Aj ?_;have j:H (n:J)=(H 1)^n:=(by rw[<- D7,Bb]);rw[j,<- G3];refine Fd (by positivity) ?_ n;have z:1+s=(a+(n:J))/a:=(by dsimp only[s];field_simp[r.ne']);rw[z,one_div_div];have l:(0:J)<(n:J):=(by exact_mod_cast hn);have g:(n:J)<=a+(n:J):=(by linarith)
 calc
  H 1*(a/(a+(n:J))) <= H 1*(a/(n:J)):=A2 (div_le_div_of_nonneg_left r.le l g) (Ap _).le
  _ = H 1*a/(n:J):=by ring
lemma jR {ρ:A} (v1:0<ρ) (n:O) (f:(I n->D)->Y) (hf:G0 f):∫⁻ c:q4,(∑' (ky:{u:I n->O // A6 u}),f (λ k=>q6 c (ky.1 k))) ∂(PX ρ) <= (ρ:Y)^n*∫⁻ (x:I n->D),f x ∂(Ai λ _:I n=>AF):=by
 let e:={p:(I n->V×V)×(I n->O) // A6 (λ k=>(p.1 k,p.2 k))};have hW:∀ᵐ c ∂(PX ρ),(∑' (ky:{u:I n->O // A6 u}),f (λ k=>q6 c (ky.1 k)))=∑' (p:e),if ∀ k:I n,p.1.2 k<(c (p.1.1 k)).1 then f (λ k=>(c (p.1.1 k)).2 (p.1.2 k)+qC (p.1.1 k)) else 0:=by
  filter_upwards [e9 v1] with c hc;have hg:=hc.1;let hw:Set e:={p | ∀ k:I n,p.1.2 k<(c (p.1.1 k)).1};have d:∀ i:O,∃ q j,j<(c q).1/\i=qg c (qo.symm q)+j:=by
   intro i;let m:=Gw (hg i);have v6:i< qg c (m+1):=FV (hg i);have kS:qg c m<=i:=by
    cases hm:m with
    | zero=>simp[qg]
    | succ s=>have:=GD (hg i) (by omega:s< m);omega
   have kT:qg c (m+1)=qg c m+(c (qo m)).1:=(by simp[qg,A8]);refine⟨qo m,i-qg c m,by omega,?_⟩;simp[Fj kS]
  have h4:∀ ha hr hb ht,hr<(c ha).1->ht<(c hb).1->qg c (qo.symm ha)+hr=qg c (qo.symm hb)+ht->ha=hb/\hr=ht:=by
   intro ha hr hb ht kZ v0 hV;have kD:=wq hg (qo.symm ha) hr (by simpa using kZ);have kU:=wq hg (qo.symm hb) ht (by simpa using v0);rw[hV] at kD;have kE:=kD.symm.trans kU;simp only[G2] at kE;have hX:∀ q j,(c q).2 j+qC q∈qL q:=λ q j=>by
    rw[<- wy];exact⟨(c q).2 j,hc.2.1 q j,rfl⟩
   have kF:ha=hb:=(by by_contra kb;exact Ah.mp (wa kb) (hX ha hr) (kE ▸ hX hb ht));subst kF;exact⟨rfl,add_left_cancel hV⟩
  let kV:hw->{u:I n->O // A6 u}:=λ⟨⟨⟨q,j⟩,hinj⟩,h6⟩=>
   ⟨λ k=>qg c (qo.symm (q k))+j k,λ o r hV=>by
    have:=h4 (q o) (j o) (q r) (j r) (h6 o) (h6 r) hV;exact hinj (An this.1 this.2)⟩
  let kW:{u:I n->O // A6 u}->hw:=λ⟨u,hu⟩=>
   ⟨⟨⟨λ k=>(d (u k)).choose,λ k=>(d (u k)).choose_spec.choose⟩,
    λ o r hE=>by
     have kX:=(d (u o)).choose_spec.choose_spec;have kY:=(d (u r)).choose_spec.choose_spec;have hq:(d (u o)).choose=(d (u r)).choose:=L Bg hE;have hj:(d (u o)).choose_spec.choose=(d (u r)).choose_spec.choose:=L DG hE;apply hu;rw[kX.2,kY.2];exact congrArg₂ (λ a b=>qg c (qo.symm a)+b) hq hj⟩,
    λ k=>(d (u k)).choose_spec.choose_spec.1⟩
  let z:hw ≃ {u:I n->O // A6 u}:=
   {
    toFun:=kV
    invFun:=kW
    left_inv:=λ⟨⟨⟨q,j⟩,hinj⟩,h6⟩=>by
     apply AN;apply AN;apply An<;>funext k;{have hs:=(d (qg c (qo.symm (q k))+j k)).choose_spec.choose_spec;exact (h4 _ _ (q k) (j k) hs.1 (h6 k) hs.2.symm).1};{have hs:=(d (qg c (qo.symm (q k))+j k)).choose_spec.choose_spec;exact (h4 _ _ (q k) (j k) hs.1 (h6 k) hs.2.symm).2}
    right_inv:=λ⟨u,hu⟩=>by
     apply AN;funext k;exact ((d (u k)).choose_spec.choose_spec.2).symm }
  have hP:A6 (λ u:{u:I n->O // A6 u}=>(z.symm u).1):=λ v4 v5 h=>z.symm.injective (AN h);have hQ:=hP.tsum_eq (f:=λ p:e=>if ∀ k:I n,p.1.2 k<(c (p.1.1 k)).1 then f (λ k=>(c (p.1.1 k)).2 (p.1.2 k)+qC (p.1.1 k)) else 0)
   (λ p hp=>by
    have h6:∀ k:I n,p.1.2 k<(c (p.1.1 k)).1:=(by by_contra k7;exact hp (by simp[k7]));exact⟨z ⟨p,h6⟩,by simp⟩)
  rw[<- hQ];refine tsum_congr λ u=>?_;have h6:∀ k:I n,(z.symm u).1.1.2 k<(c ((z.symm u).1.1.1 k)).1:=(z.symm u).2;rw[Fl h6];congr 1;funext k;have kG:u.1 k=qg c (qo.symm ((z.symm u).1.1.1 k))+(z.symm u).1.1.2 k:=(by have h1:=L (λ v:{u:I n->O // A6 u}=>v.1 k) (z.apply_symm_apply u);exact h1.symm);rw[kG];have hj':(z.symm u).1.1.2 k<(c (qo (qo.symm ((z.symm u).1.1.1 k)))).1:=(by simpa using h6 k);rw[wq hg (qo.symm ((z.symm u).1.1.1 k)) ((z.symm u).1.1.2 k) hj'];simp
 rw[lintegral_congr_ae hW];have hA:∀ p:e,G0 λ c:q4=>if ∀ k:I n,p.1.2 k<(c (p.1.1 k)).1 then f (λ k=>(c (p.1.1 k)).2 (p.1.2 k)+qC (p.1.1 k)) else 0:=(by intro⟨⟨q,j⟩,_⟩;have kH:B0 {c:q4 | ∀ k:I n,j k<(c (q k)).1}:=(by have:{c:q4 | ∀ k:I n,j k<(c (q k)).1}=⋂ k:I n,{c:q4 | j k<(c (q k)).1}:=(by ext c;simp);rw[this];exact B5 λ k=>BW A4 (Bt.comp (A1 (q k))));refine FN kH ?_ A4;exact hf.comp (As _ λ k=>((A1 (j k)).comp (BF.comp (A1 (q k)))).add_const _));rw[lintegral_tsum (λ p=>(hA p).aemeasurable)];have hY:∀ p:e,∫⁻ c:q4,(if ∀ k:I n,p.1.2 k<(c (p.1.1 k)).1 then f (λ k=>(c (p.1.1 k)).2 (p.1.2 k)+qC (p.1.1 k)) else 0) ∂(PX ρ)=PX ρ {c | ∀ k:I n,p.1.2 k<(c (p.1.1 k)).1} *∫⁻ x:I n->D,f x ∂(Ai λ k:I n=>volume.restrict (qL (p.1.1 k))):=by
  intro⟨⟨q,j⟩,hinj⟩;let F:F0 (V×V):=U.image q;let l:q4->(↥F->O):=λ c s=>(c s.1).1;let w:q4->(I n->D):=λ c k=>(c (q k)).2 (j k);have hn:G0 l:=As _ λ s=>Bt.comp (A1 s.1);have ho:G0 w:=As _ λ k=>(A1 (j k)).comp (BF.comp (A1 (q k)));have hh:At (λ c=>(l c,w c)) (PX ρ) ((Ai λ _:↥F=>N0 ρ).prod (Ai λ _:I n=>qF)):=by
   refine⟨hn.prodMk ho,?_⟩;refine Measure.ext_prod λ {S₁ S₂} hS₁ hS₂=>?_;have kI:∀(N:↥F->O) (B:I n->Set D),(∀ k,B0 (B k))->((PX ρ).map (λ c=>(l c,w c))) ({N} ×ˢ (Ay.pi B))=(Ai λ _:↥F=>N0 ρ) {N} *(Ai λ _:I n=>qF) (Ay.pi B):=by
    intro N B hB;rw[B4 (hn.prodMk ho) ((Ae N).prod (AH hB))];let h8 (s:V×V):Set wv:=
     if hs:s∈F then
      ({N ⟨s,hs⟩}:Set O) ×ˢ
       {u:O->D | ∀ k:I n,q k=s->u (j k)∈B k}
     else Ay
    have hC:(λ c=>(l c,w c)) ⁻¹' ({N} ×ˢ Ay.pi B)=(F:Set (V×V)).pi h8:=(by ext c;simp only[Ao,FS,AM,Hn,Df,GC,forall_true_left,h8,DY,Subtype.forall,l,w];constructor;{rintro⟨h1,h2⟩ s hs;simp only[hs,↓reduceDIte,FS,AM,A3];exact⟨h1 s hs,λ k hk=>by rw[<- hk];exact h2 k⟩};{intro h;refine⟨λ s hs=>?_,λ k=>?_⟩;{have:=h s hs;simp only[hs,↓reduceDIte,FS,AM] at this;exact this.1};{have kJ:q k∈F:=A5.mpr ⟨k,T0 k,rfl⟩;have:=h (q k) kJ;simp only[kJ,↓reduceDIte,FS,A3] at this;exact this.2 k rfl}});have hZ:∀ s∈F,B0 (h8 s):=(by intro s hs;simp only[h8,hs,↓reduceDIte];refine (Ae _).prod ?_;have:{u:O->D | ∀ k:I n,q k=s->u (j k)∈B k}=⋂ (k:I n),⋂ (_:q k=s),(λ u:O->D=>u (j k)) ⁻¹' B k:=(by ext u;simp);rw[this];exact B5 λ k=>B5 λ _=>(hB k).preimage (A1 (j k)));rw[hC,PX,BA _ hZ,Gn,Fo];rw[<- F8 F];have kK:∀ s:↥F,wb ρ (h8 s.1)=N0 ρ {N s}*∏ k∈U.filter (λ k:I n=>q k=s.1),qF (B k):=by
     intro s;simp only[h8,s.2,↓reduceDIte,wb,Fb];congr 1;let hF:F0 (I n):=U.filter λ k=>q k=s.1;let kL:F0 O:=hF.image j;have h9:N2 j (hF:Set (I n)):=(by intro o hK r hL kQ;have h1:q o=s.1:=(C0.mp hK).2;have h2:q r=s.1:=(C0.mp hL).2;exact hinj (An (h1.trans h2.symm) kQ));let kd:O->Set D:=λ m=>if hm:∃ k∈hF,j k=m then B hm.choose else Ay;have ke:{u:O->D | ∀ k:I n,q k=s.1->u (j k)∈B k}=(kL:Set O).pi kd:=(by ext u;simp only[A3,Hn,Df,kL,A5,kd];constructor;{intro hu m hm;simp only[hm,↓reduceDIte];have k0:=hm.choose_spec;have k1:=hu hm.choose (C0.mp k0.1).2;rwa[k0.2] at k1};{intro hu k hk;have kM:k∈hF:=C0.mpr ⟨T0 k,hk⟩;have he:∃ k'∈hF,j k'=j k:=⟨k,kM,rfl⟩;have h1:=hu (j k) he;simp only[he,↓reduceDIte] at h1;have k2:he.choose=k:=h9 he.choose_spec.1 kM he.choose_spec.2;rwa[k2] at h1});rw[ke,BA _ (λ m hm=>by
      have he:∃ k∈hF,j k=m:=A5.mp hm;simp only[kd,he,↓reduceDIte];exact hB _)]
     rw[Finset.prod_image h9];refine A9 rfl λ k hk=>?_;have he:∃ k'∈hF,j k'=j k:=⟨k,hk,rfl⟩;simp only[kd,he,↓reduceDIte];have k2:he.choose=k:=h9 he.choose_spec.1 hk he.choose_spec.2;rw[k2]
    simp_rw[kK];rw[BQ];congr 1;rw[F8 F (f:=λ s=>∏ k∈U.filter (λ k:I n=>q k=s),qF (B k))];exact H4 (λ k _=>A5.mpr ⟨k,T0 k,rfl⟩) _
   have kf:∀ N:↥F->O,((PX ρ).map (λ c=>(l c,w c))) ({N} ×ˢ S₂)=(Ai λ _:↥F=>N0 ρ) {N} *(Ai λ _:I n=>qF) S₂:=(by intro N;let hy:M (I n->D):=(((PX ρ).map (λ c=>(l c,w c))).restrict ({N} ×ˢ Ay)).map DG;let hi:M (I n->D):=((Ai λ _:↥F=>N0 ρ) {N}) • (Ai λ _:I n=>qF);have h5:∀ T,B0 T->hy T=((PX ρ).map (λ c=>(l c,w c))) ({N} ×ˢ T):=(by intro T hT;dsimp only[hy];rw[B4 BF hT,BZ (BF hT)];congr 1;ext ⟨a,b⟩;simp[and_comm]);have k3:hy=hi:=(by have:IsFiniteMeasure hy:=(by refine⟨?_⟩;rw[h5 Ay Gv];exact measure_lt_top _ _);have:IsFiniteMeasure hi:=(by refine⟨?_⟩;simp only[hi,Measure.smul_apply,GH,BH,Bb];exact measure_lt_top _ _);refine Measure.ext_of_generateFrom_of_iUnion (C:=Set.image (Ay.pi) (Set.pi Ay λ _:I n=>{s:Set D | B0 s})) (B:=λ _:O=>Ay) ?_ ?_ ?_ ?_ ?_ ?_;{exact generateFrom_pi.symm};{exact isPiSystem_pi};{exact Set.iUnion_const Ay};{intro _;exact⟨λ _:I n=>(Ay:Set D),λ _ _=>by show B0 (Ay:Set D);exact Gv,by simp⟩};{intro _;exact (measure_lt_top _ _).ne};{rintro _ ⟨B,hB,rfl⟩;rw[h5 _ (AH λ k=>hB k trivial),kI N B (λ k=>hB k trivial)];simp[hi,GH]});have kn:=L (λ μ:M (I n->D)=>μ S₂) k3;rw[h5 S₂ hS₂] at kn;simpa[hi,GH] using kn);have k4:S₁ ×ˢ S₂=⋃ N:{N:↥F->O // N∈S₁},({N.1} ×ˢ S₂):=(by ext ⟨a,b⟩;simp)
   conv_lhs=>rw[k4]
   rw[Fm (λ a b kx=>by
    rw[Gk,Ah];rintro⟨x,y⟩ ⟨hx1,_⟩ ⟨hx2,_⟩;exact kx (AN (hx1.symm.trans hx2))) (λ a=>(Ae _).prod hS₂)]
   simp_rw[kf];rw[Fn,Fb];congr 1;have kg:S₁=⋃ N:{N:↥F->O // N∈S₁},({N.1}:Set (↥F->O)):=(by ext x;simp)
   conv_rhs=>rw[kg]
   rw[Fm (λ a b kx=>Fw.mpr (λ h=>kx (AN h))) (λ _=>Ae _)]
  let A_cnt:Set (↥F->O):={N | ∀ k:I n,j k< N ⟨q k,A5.mpr ⟨k,T0 k,rfl⟩⟩};let G:(↥F->O)×(I n->D)->Y:=λ p=>if p.1∈A_cnt then f (λ k=>p.2 k+qC (q k)) else 0;have ko:G0 G:=(by refine FN (Bt (Ht (s:=A_cnt))) ?_ A4;exact hf.comp (As _ λ k=>((A1 k).comp BF).add_const _));have hR:(λ c:q4=>if ∀ k:I n,j k<(c (q k)).1 then f (λ k=>(c (q k)).2 (j k)+qC (q k)) else 0)=λ c=>G (l c,w c):=(by funext c;simp[G,A_cnt,l,w]);rw[hR,hh.lintegral_comp ko,lintegral_prod G ko.aemeasurable];have kh:∀ N:↥F->O,∫⁻ u:I n->D,G (N,u) ∂(Ai λ _:I n=>qF)=A_cnt.indicator (λ _=>∫⁻ u:I n->D,f (λ k=>u k+qC (q k)) ∂(Ai λ _:I n=>qF)) N:=(by intro N;by_cases hN:N∈A_cnt<;>simp[G,hN]);simp_rw[kh];rw[lintegral_indicator (Ht (s:=A_cnt)),Kd,Bq];congr 1;{have ki:At l (PX ρ) (Ai λ _:↥F=>N0 ρ):=Br.comp hh;rw[<- ki.measure_preimage (Ht (s:=A_cnt)).nullMeasurableSet];rfl};{have k5:G0 (λ(u:I n->D) (k:I n)=>u k+qC (q k)):=As _ λ k=>(A1 k).add_const _;have kj:At (λ(u:I n->D) (k:I n)=>u k+qC (q k)) (Ai λ _:I n=>qF) (Ai λ k:I n=>volume.restrict (qL (q k))):=(by refine⟨k5,(Lz λ s hs=>?_).symm⟩;rw[B4 k5 (AH hs)];have hC:(λ(u:I n->D) (k:I n)=>u k+qC (q k)) ⁻¹' Ay.pi s=Ay.pi (λ k=>(λ p:D=>p+qC (q k)) ⁻¹' s k):=(by ext u;simp);rw[hC,Fo];refine A9 rfl λ k _=>?_;rw[zF (q k) (hs k),BZ (hs k)]);exact kj.lintegral_comp hf}
 simp_rw[hY];let kp:e ≃ Σ q:I n->V×V,{j:I n->O // A6 (λ k=>(q k,j k))}:=
  {
   toFun:=λ⟨⟨q,j⟩,h⟩=>⟨q,⟨j,h⟩⟩
   invFun:=λ⟨q,⟨j,h⟩⟩=>⟨⟨q,j⟩,h⟩
   left_inv:=λ⟨⟨_,_⟩,_⟩=>rfl
   right_inv:=λ⟨_,⟨_,_⟩⟩=>rfl }
 rw[<- BE kp.symm,Fh];have kk:∀ q:I n->V×V,(∑' (j:{j:I n->O // A6 (λ k=>(q k,j k))}),PX ρ {c | ∀ k:I n,j.1 k<(c (q k)).1})=(ρ:Y)^n:=by
  intro q;let F:F0 (V×V):=U.image q;have k6:(∑' (j:{j:I n->O // A6 (λ k=>(q k,j k))}),PX ρ {c | ∀ k:I n,j.1 k<(c (q k)).1})=∫⁻ c:q4,(∏ s∈F,(Aw (c s).1 ((U.filter λ k:I n=>q k=s).card):Y)) ∂(PX ρ):=by
   have hD:∀ j:{j:I n->O // A6 (λ k=>(q k,j k))},B0 {c:q4 | ∀ k:I n,j.1 k<(c (q k)).1}:=λ j=>by
    have:{c:q4 | ∀ k:I n,j.1 k<(c (q k)).1}=⋂ k:I n,{c:q4 | j.1 k<(c (q k)).1}:=(by ext c;simp);rw[this];exact B5 λ k=>BW A4 (Bt.comp (A1 (q k)))
   have h1:∀ j:{j:I n->O // A6 (λ k=>(q k,j k))},PX ρ {c | ∀ k:I n,j.1 k<(c (q k)).1}=∫⁻ c:q4,({c:q4 | ∀ k:I n,j.1 k<(c (q k)).1}).indicator (λ _=>(1:Y)) c ∂(PX ρ):=λ j=>(lintegral_indicator_one (hD j)).symm;simp_rw[h1];rw[<- lintegral_tsum (λ j=>(A4.indicator (hD j)).aemeasurable)];refine lintegral_congr λ c=>?_;let h0:F0 (I n->O):=(Hf λ k:I n=>S0 (c (q k)).1).filter (λ j=>A6 (λ k=>(q k,j k)));have hG:(∑' (j:{j:I n->O // A6 (λ k=>(q k,j k))}),({ωx':q4 | ∀ k:I n,j.1 k<(ωx' (q k)).1}).indicator (λ _=>(1:Y)) c)=(h0.card:Y):=(by let hH:F0 {j:I n->O // A6 (λ k=>(q k,j k))}:=h0.attach.map ⟨λ x=>⟨x.1,(C0.mp (show x.1∈h0 from x.2)).2⟩,λ a b h=>AN (by simpa using L GP h)⟩;rw[tsum_eq_sum (s:=hH)];{have h1':∀ x∈hH,({ωx':q4 | ∀ k:I n,x.1 k<(ωx' (q k)).1}).indicator (λ _=>(1:Y)) c=1:=(by intro x hx;rcases KA.mp hx with⟨⟨j,hj⟩,_,rfl⟩;have ks:∀ k:I n,j k<(c (q k)).1:=(by intro k;have:=FG.mp (C0.mp hj).1 k;exact AW.mp this);exact FT (show c∈{ωx':q4 | ∀ k:I n,j k<(ωx' (q k)).1} from ks) _);rw[Ac rfl h1',B8,BM,Bb];simp[hH]};{intro x hx;have k7:¬ ∀ k:I n,x.1 k<(c (q k)).1:=(by intro ks;apply hx;have k1:x.1∈h0:=C0.mpr ⟨FG.mpr λ k=>AW.mpr (ks k),x.2⟩;exact KA.mpr ⟨⟨x.1,k1⟩,Finset.mem_attach _ _,AN rfl⟩);simp[k7]});rw[hG];have hI:h0.card=∏ s∈F,Aw (c s).1 ((U.filter λ k:I n=>q k=s).card):=by
    let kN:↥h0 ≃ ∀ s:↥F,{k:I n // q k=s.1} ↪ I (c s.1).1:=
     {
      toFun:=λ⟨j,hj⟩ s=>
       ⟨λ⟨k,hk⟩=>⟨j k,by
        have:=FG.mp (C0.mp hj).1 k;rw[<- hk];exact AW.mp this⟩,
        λ⟨o,hK⟩ ⟨r,hL⟩ hV=>AN ((C0.mp hj).2 (An (hK.trans hL.symm) (L G6 hV)))⟩
      invFun:=λ g=>
       ⟨λ k=>(g ⟨q k,A5.mpr ⟨k,T0 k,rfl⟩⟩ ⟨k,rfl⟩).val,
        C0.mpr
         ⟨FG.mpr λ k=>AW.mpr (g _ _).isLt,
          λ o r hE=>by
           have hq:q o=q r:=L Bg hE;have hj:(g ⟨q o,_⟩ ⟨o,rfl⟩).val=(g ⟨q r,_⟩ ⟨r,rfl⟩).val:=L DG hE;have kO:∀(hd hl:↥F) (hs:hd=hl) (a:{k:I n // q k=hd.1}) (b:{k:I n // q k=hl.1}),(g hd a).val=(g hl b).val->a.1=b.1:=(by rintro s _ rfl a b hv;exact L GP ((g s).injective (DZ hv)));exact kO _ _ (AN hq) ⟨o,rfl⟩ ⟨r,rfl⟩ hj⟩⟩
      left_inv:=λ⟨j,_⟩=>AN (by funext k;rfl)
      right_inv:=λ g=>by
       funext s;ext ⟨k,hk⟩;dsimp only;have kt:∀(hd hl:↥F) (hs:hd=hl) (a:{k:I n // q k=hd.1}),(g hd a).val=(g hl ⟨a.1,hs ▸ a.2⟩).val:=(by rintro s _ rfl a;rfl);exact kt _ s (AN hk) ⟨k,rfl⟩ }
    have h1':h0.card=AR ↥h0:=(Mz h0).symm;rw[h1',HG kN,L8,<- F8 F];refine A9 rfl λ s _=>?_;rw[Fintype.card_embedding_eq,Bd,De]
   rw[hI,Nat.cast_prod]
  rw[k6];have hO:G0 (λ(c:q4) (s:↥F)=>(c s.1).1):=As _ λ s=>Bt.comp (A1 s.1);have k8:At (λ(c:q4) (s:↥F)=>(c s.1).1) (PX ρ) (Ai λ _:↥F=>N0 ρ):=by
   refine⟨hO,?_⟩;refine FJ λ N=>?_;rw[B4 hO (Ae N),Gn];have hC:(λ(c:q4) (s:↥F)=>(c s.1).1) ⁻¹' {N}=(F:Set (V×V)).pi λ s=>if hs:s∈F then ({N ⟨s,hs⟩}:Set O) ×ˢ Ay else Ay:=(by ext c;simp only[Ao,AM,Hn,Df,DY,Subtype.forall];constructor;{intro h s hs;simp only[hs,↓reduceDIte,FS,AM,GC,and_true];exact h s hs};{intro h s hs;have:=h s hs;simp only[hs,↓reduceDIte,FS,AM,GC,and_true] at this;exact this});rw[hC,PX,BA _ (λ s hs=>by
    simp only[hs,↓reduceDIte];exact (Ae _).prod Gv)]
   rw[<- F8 F];refine A9 rfl λ s _=>?_;simp[s.2,wb,Fb]
  let hz:(↥F->O)->Y:=λ N=>∏ s:↥F,(Aw (N s) ((U.filter λ k:I n=>q k=s.1).card):Y);have hU:G0 hz:=Fp _ λ s _=>(measurable_from_top (f:=λ m:O=>(Aw m ((U.filter λ k:I n=>q k=s.1).card):Y))).comp (A1 s);have kP:=k8.lintegral_comp hU;have ku:(λ c:q4=>∏ s∈F,(Aw (c s).1 ((U.filter λ k:I n=>q k=s).card):Y))=λ c=>hz (λ s:↥F=>(c s.1).1):=(by funext c;dsimp only[hz];exact (F8 F _).symm);rw[ku,kP];dsimp only[hz];rw[eP (μ:=λ _:↥F=>N0 ρ)
   (f:=λ(s:↥F) (m:O)=>(Aw m ((U.filter λ k:I n=>q k=s.1).card):Y))]
  {simp_rw[w8];rw[Gr];congr 1;rw[Gz F (f:=λ s=>(U.filter λ k:I n=>q k=s).card)];have k9:=AQ (f:=q) (s:=U) (t:=F) (λ k _=>A5.mpr ⟨k,T0 k,rfl⟩);rw[Be,Bd] at k9;exact k9.symm};{intro s;exact measurable_from_top}
 simp only[kp,BK];simp_rw[Fn,kk,AU];gcongr;have ka:(Ai λ _:I n=>(AF:M D))=Nd (λ q:I n->V×V=>Ai λ k:I n=>volume.restrict (qL (q k))):=by
  have kB:(AF:M D)=Nd (λ s:V×V=>volume.restrict (qL s)):=by
   refine Nf λ S hS=>?_;rw[Mp _ hS];have hJ:S=⋃ s:V×V,S∩qL s:=by
    ext p;simp only[AB,DQ];exact⟨λ hp=>by
     have:p∈⋃ s:V×V,qL s:=(by rw[jA];trivial);rcases AB.mp this with⟨s,hs⟩;exact⟨s,hp,hs⟩,
     λ⟨_,hp,_⟩=>hp⟩
   conv_lhs=>rw[hJ]
   rw[Fm (λ hd hl kb=>(wa kb).mono Gf Gf) (λ s=>hS.inter (zh s))];refine tsum_congr λ s=>(BZ hS).symm
  have kv:∀ q:I n->V×V,(Ai λ k:I n=>volume.restrict (qL (q k)))=(Ai λ _:I n=>(AF:M D)).restrict (Ay.pi λ k=>qL (q k)):=(by intro q;refine Lz λ s hs=>?_;rw[BZ (AH hs)];have kl:Ay.pi s∩Ay.pi (λ k=>qL (q k))=Ay.pi (λ k=>s k∩qL (q k)):=(by ext x;simp[DD];exact⟨λ⟨h1,h2⟩ k=>⟨h1 k,h2 k⟩,λ h=>⟨λ k=>(h k).1,λ k=>(h k).2⟩⟩);rw[kl,Fo];refine A9 rfl λ k _=>(BZ (hs k)).symm);simp_rw[kv];refine Nf λ S hS=>?_;rw[Mp _ hS];have hJ:S=⋃ q:I n->V×V,S∩Ay.pi (λ k=>qL (q k)):=by
   ext x;simp only[AB,DQ,DD];constructor
   .
    intro hx;have hq:∀ k:I n,∃ s:V×V,x k∈qL s:=λ k=>by
     have:x k∈⋃ s:V×V,qL s:=(by rw[jA];trivial);exact AB.mp this
    exact⟨λ k=>(hq k).choose,hx,λ k=>(hq k).choose_spec⟩
   {rintro⟨_,hx,_⟩;exact hx}
  conv_lhs=>rw[hJ]
  rw[Fm (f:=λ q:I n->V×V=>S∩Ay.pi (λ k=>qL (q k)))
   (λ ha hb kb=>by
    rw[Gk,Ah];rintro x ⟨_,h1⟩ ⟨_,h2⟩;apply kb;funext k;by_contra hnek;exact Ah.mp (wa hnek) (h1 k trivial) (h2 k trivial))
   (λ q=>hS.inter (AH λ k=>zh (q k)))]
  refine tsum_congr λ q=>(BZ hS).symm
 rw[ka,lintegral_sum_measure]
def qY (t:J):J:=(1/R)*∫ z in Q (0:D) 1,H (t*z 0)
def wN (t:J):J:=(1/R)*∫ z in Q (0:D) 1,z 0*H (t*z 0)
def wA (k:O):J:=∫ a in (-(R/2))..(R/2),(Av a)^(2*k)*(AT a)^2
lemma u4:wA 0=R/2:=by unfold wA;simp only[GG,pow_zero,Bf];have b:∀ a:J,Fc (λ t=>t/2+Av (2*t)/4) ((AT a)^2) a:=(by intro a;have e:Fc (λ t:J=>t/2) (1/2) a:=(H5 a).div_const 2;have f:Fc (λ t:J=>Av (2*t)/4) (AT (2*a)*2/4) a:=(by have h2':=((KR (2*a)).comp a ((H5 a).const_mul 2)).div_const 4;simpa[HR,Bb] using h2');exact (e.add f).congr_deriv (by rw[Real.cos_two_mul];ring));rw[Dh (λ a _=>b a) ((DS.pow 2).intervalIntegrable _ _)];have c:Av (2*(R/2))=0:=(by rw[show 2*(R/2)=R by ring,NA]);have d:Av (2*-(R/2))=0:=(by rw[show 2*-(R/2)=-R by ring,L2,NA,neg_zero]);rw[c,d];ring
lemma u5 (k:O):(2*(k:J)+4)*wA (k+1)=(2*(k:J)+1)*wA k:=by
 unfold wA;let F:J->J:=λ a=>(Av a)^(2*k+1)*(AT a)^3;have d:∀ a:J,Fc F ((2*(k:J)+1)*((Av a)^(2*k)*(AT a)^2) - (2*(k:J)+4)*((Av a)^(2*(k+1))*(AT a)^2)) a:=by
  intro a;have j:Fc (λ t=>(Av t)^(2*k+1)) ((2*k+1:O)*(Av a)^(2*k)*AT a) a:=(by simpa using (KR a).fun_pow (2*k+1));have l:Fc (λ t=>(AT t)^3) ((3:O)*(AT a)^2*(-Av a)) a:=(by simpa using (Real.hasDerivAt_cos a).fun_pow 3);refine (j.mul l).congr_deriv ?_;have e:(AT a)^2=1-(Av a)^2:=(by linarith[M2 a]);have g:(Av a)^(2*(k+1))=(Av a)^(2*k)*(Av a)^2:=(by rw[show 2*(k+1)=2*k+2 by omega,L1]);have f:(Av a)^(2*k+1)=(Av a)^(2*k)*Av a:=HN _ _;push_cast;rw[g,f]
  calc
   ((2*(k:J)+1)*Av a^(2*k)*AT a)*AT a^3+Av a^(2*k)*Av a*(3*AT a^2*-Av a) = (2*(k:J)+1)*Av a^(2*k)*AT a^2*AT a^2 - 3*Av a^(2*k)*Av a^2*AT a^2:=by ring
   _ = (2*(k:J)+1)*Av a^(2*k)*(1-Av a^2)*AT a^2 - 3*Av a^(2*k)*Av a^2*AT a^2:=by rw[e]
   _ = _:=by ring
 have b:IntervalIntegrable (λ a=>(2*(k:J)+1)*((Av a)^(2*k)*(AT a)^2)) AF (-(R/2)) (R/2):=((DR.pow _).mul (DS.pow 2)).const_mul _ |>.intervalIntegrable _ _;have c:IntervalIntegrable (λ a=>(2*(k:J)+4)*((Av a)^(2*(k+1))*(AT a)^2)) AF (-(R/2)) (R/2):=((DR.pow _).mul (DS.pow 2)).const_mul _ |>.intervalIntegrable _ _;have h:=Dh (λ a _=>d a) (b.sub c);have i:F (R/2)-F (-(R/2))=0:=(by simp[F,Real.cos_pi_div_two]);rw[i,GS b c,Gg,Gg] at h;linarith
lemma jS (k:O):2*wA k/R=((2*k).factorial:J)/((4:J)^k*(k.factorial:J)*((k+1).factorial:J)):=by
 induction k with
 | zero=>rw[u4];have c:R≠0:=Dj;simp only[GG,MO,Kt,pow_zero,Gt,MU,Bb,div_one];field_simp[c]
 | succ k ih=>have g:=u5 k;have c:R≠0:=Dj;have a:(2*(k:J)+4)≠0:=(by positivity);have h:2*wA (k+1)/R=((2*(k:J)+1)/(2*(k:J)+4))*(2*wA k/R):=(by have:wA (k+1)=(2*(k:J)+1)/(2*(k:J)+4)*wA k:=(by rw[DL,eq_div_iff a];linarith);rw[this];ring);rw[h,ih];have d:(2*(k+1)).factorial=(2*k+2)*(2*k+1)*(2*k).factorial:=(by rw[show 2*(k+1)=(2*k+1)+1 by omega,F7,F7];ring);have e:(k+1).factorial=(k+1)*k.factorial:=F7 k;have f:(k+2).factorial=(k+2)*(k+1).factorial:=F7 (k+1);rw[d,f,e];have b:(k.factorial:J)≠0:=(by exact_mod_cast (B9 k).ne');have i:(4:J)^k≠0:=pow_ne_zero _ (by norm_num);push_cast;rw[HN];field_simp[a,b,i];ring
lemma wL {g:J->J} (hg:Continuous g):(∫ z in Q (0:Pl) 1,g (z 0))=2*∫ n in (-(R/2))..(R/2),g (Av n)*(AT n)^2:=by
 let e2:Pl ≃ᵐ J×J:=wT.trans (KN);have o:At e2 AF AF:=(by have h2:At (KN (α:=J)) AF AF:=MeasureTheory.volume_preserving_finTwoArrow J;exact h2.comp z6);have e:Q (0:Pl) 1=e2 ⁻¹' {p:J×J | p.1^2+p.2^2<1}:=(by ext z;simp only[D5,DH,Ao,A3,e2,MeasurableEquiv.trans_apply,wT,GX,MeasurableEquiv.finTwoArrow_apply];rw[AK];simp only[Bw,Au,DF];constructor;{intro h;have u:=Nj (by norm_num:(0:J)<1) |>.mp h;simpa using u};{intro h;exact (Nj (by norm_num:(0:J)<1)).mpr (by simpa using h)});have h1:(∫ z in Q (0:Pl) 1,g (z 0))=∫ p in {p:J×J | p.1^2+p.2^2<1},g p.1:=(by rw[e];exact o.setIntegral_preimage_emb e2.measurableEmbedding (λ p:J×J=>g p.1) _);rw[h1];let D:Set (J×J):={p | p.1^2+p.2^2<1};have c:IsOpen D:=isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) Ad;have q:Hk D:=(by refine Metric.isBounded_iff_subset_ball (0:J×J) |>.mpr ⟨2,λ p hp=>?_⟩;change p.1^2+p.2^2<1 at hp;rw[D5,DH,Prod.norm_def,max_lt_iff];rw[Au,Au];have h1:p.1^2<1:=(by nlinarith[AG p.2]);have h2:p.2^2<1:=(by nlinarith[AG p.1]);exact⟨by rw[abs_lt];constructor<;>nlinarith,by rw[abs_lt];constructor<;>nlinarith⟩);have d:Integrable (D.indicator λ p:J×J=>g p.1) (volume.prod AF):=(by have v:ContinuousOn (λ p:J×J=>g p.1) (closure D):=(hg.comp continuous_fst).continuousOn;have w:IsCompact (closure D):=q.isCompact_closure;have j:Dg (λ p:J×J=>g p.1) (closure D) (volume.prod AF):=v.integrableOn_compact w;exact (j.mono_set subset_closure).integrable_indicator c.measurableSet);rw[<- integral_indicator c.measurableSet,show (AF:M (J×J))=volume.prod AF from rfl,integral_prod _ d];have r:∀ x:J,(∫ y:J,D.indicator (λ p:J×J=>g p.1) (x,y))=(L5 (-1:J) 1).indicator (λ x=>g x*(2*K (1-x^2))) x:=(by intro x;by_cases hx:x∈L5 (-1:J) 1;{simp only[hx,FT];have h4:0<1-x^2:=(by rcases hx with⟨h1,h2⟩;nlinarith);have s:{y:J | (x,y)∈D}=L5 (-K (1-x^2)) (K (1-x^2)):=(by ext y;simp only[D,A3,Set.mem_Ioo];constructor;{intro hy;have h5:y^2<1-x^2:=(by linarith);have k:|y| < K (1-x^2):=(by rw[<- Real.sqrt_sq_eq_abs];exact L3 (AG y) h5);exact abs_lt.mp k};{intro⟨hy1,hy2⟩;have k:|y| < K (1-x^2):=abs_lt.mpr ⟨hy1,hy2⟩;have u:y^2<(K (1-x^2))^2:=(by rw[<- DF];exact sq_lt_sq' (by linarith[Lb (1-x^2),AJ y]) k);rw[H7 h4.le] at u;linarith});have l:(λ y:J=>D.indicator (λ p:J×J=>g p.1) (x,y))=(L5 (-K (1-x^2)) (K (1-x^2))).indicator (λ _=>g x):=(by ext y;by_cases hy:(x,y)∈D;{have hy':y∈L5 (-K (1-x^2)) (K (1-x^2)):=(by rwa[<- s]);simp[hy,hy']};{have hy':y∉L5 (-K (1-x^2)) (K (1-x^2)):=(by rwa[<- s]);simp[hy,hy']});rw[l,integral_indicator measurableSet_Ioo,setIntegral_const,GH,Kc,Real.volume_Ioo,DU (by linarith[Lb (1-x^2)])];ring};{rw[Fk hx];have h0:∀ y:J,D.indicator (λ p:J×J=>g p.1) (x,y)=0:=(by intro y;have h6:(x,y)∉D:=(by intro h7;change x^2+y^2<1 at h7;have hd:x^2<1:=(by nlinarith[AG y]);apply hx;exact⟨by nlinarith,by nlinarith⟩);exact Fk h6 _);simp_rw[h0];exact integral_zero _ _});simp_rw[r];rw[integral_indicator measurableSet_Ioo];have i:(∫ x in L5 (-1:J) 1,g x*(2*K (1-x^2)))=∫ x in (-1:J)..1,g x*(2*K (1-x^2)):=by
  rw[intervalIntegral.integral_of_le (by norm_num:(-1:J)<=1),
   MeasureTheory.integral_Ioc_eq_integral_Ioo]
 rw[i];have t:=intervalIntegral.integral_comp_mul_deriv (f:=Av) (f':=AT) (g:=λ x=>g x*(2*K (1-x^2))) (a:=-(R/2)) (b:=R/2) (λ n _=>KR n) DS.continuousOn (hg.mul (Ad.mul (Real.continuous_sqrt.comp (Ad.sub (AI.pow 2)))));simp only[L2,Real.sin_pi_div_two] at t;rw[<- t,<- Gg];refine intervalIntegral.integral_congr λ n h8=>?_;rw[Set.uIcc_of_le (by linarith[FM])] at h8;have m:0<=AT n:=Real.cos_nonneg_of_mem_Icc h8;have h3:K (1-(Av n)^2)=AT n:=(by have:1-(Av n)^2=(AT n)^2:=(by linarith[M2 n]);rw[this,G5 m]);dsimp only[Hs];rw[h3];ring
lemma zY (k:O):(1/R)*(∫ z in Q (0:D) 1,(z 0)^(2*k))=((2*k).factorial:J)/((4:J)^k*(k.factorial:J)*((k+1).factorial:J)):=by rw[wL (continuous_pow (2*k))];have a:(1/R)*(2*wA k)=2*wA k/R:=(by ring);change (1/R)*(2*wA k)=_;rw[a,jS k]
lemma ey {y:J} (hy:|y|<=3):(∑ k∈S 6,y^(2*k)/((2*k).factorial:J))≤(H y+H (-y))/2/\(H y+H (-y))/2 <=(∑ k∈S 6,y^(2*k)/((2*k).factorial:J))+2*y^12/((12:O).factorial:J):=by
 have g:HasSum (λ n:O=>y^n/(n.factorial:J)) (H y):=(by simpa[Real.exp_eq_exp_ℝ,G1] using (Fa (𝔸:=J) y));have i:HasSum (λ n:O=>(-y)^n/(n.factorial:J)) (H (-y)):=(by simpa[Real.exp_eq_exp_ℝ,G1] using (Fa (𝔸:=J) (-y)));have a:HasSum (λ n:O=>(y^n+(-y)^n)/(2*(n.factorial:J))) ((H y+H (-y))/2):=by
  have s:(λ n:O=>(y^n+(-y)^n)/(2*(n.factorial:J)))=(λ n:O=>(y^n/(n.factorial:J)+(-y)^n/(n.factorial:J))/2):=funext λ n=>by ring
  rw[s];exact (g.add i).div_const 2
 have l:∀ n:O,0≤(y^n+(-y)^n)/(2*(n.factorial:J)):=(by intro n;rcases Kz n with⟨k,rfl⟩ | ⟨k,rfl⟩;{rw[Even.neg_pow ⟨k,rfl⟩,show k+k=2*k by omega,Hl];positivity};{rw[Odd.neg_pow ⟨k,rfl⟩];simp});have b:∀ m:O,(∑ n∈S (2*m),(y^n+(-y)^n)/(2*(n.factorial:J)))=∑ k∈S m,y^(2*k)/((2*k).factorial:J):=by
  intro m;induction m with
  | zero=>simp
  | succ m ih=>
   rw[show 2*(m+1)=(2*m+1)+1 by omega,A8,A8,
    A8,ih,Odd.neg_pow ⟨m,rfl⟩,Even.neg_pow ⟨m,by omega⟩]
   ring
 have c:(∑ n∈S 12,(y^n+(-y)^n)/(2*(n.factorial:J)))=∑ k∈S 6,y^(2*k)/((2*k).factorial:J):=b 6;constructor;{rw[<- c];exact sum_le_hasSum (S 12) (λ n _=>l n) a}
 .
  have f:HasSum (λ m:O=>(y^(m+12)+(-y)^(m+12))/(2*((m+12).factorial:J))) ((H y+H (-y))/2-∑ n∈S 12,(y^n+(-y)^n)/(2*(n.factorial:J))):=(hasSum_nat_add_iff' 12).mpr a;have o:∀ d:O,(12:O).factorial*12^d≤(d+12).factorial:=by
   intro d;induction d with
   | zero=>rw[pow_zero,Bb,Gt]
   | succ d ih=>rw[HN,<- AA,Dr,F7];exact (Nk ih (by omega:12<=d+12+1)).trans_eq (Bq _ _)
  have u:∀ m:O,(y^(m+12)+(-y)^(m+12))/(2*((m+12).factorial:J)) ≤ (y^12/((12:O).factorial:J))*(1/2:J)^m:=by
   intro m;rcases Kz m with⟨j,rfl⟩ | ⟨j,rfl⟩
   .
    have h3:F5 ((j+j)+12):=⟨j+6,by omega⟩;rw[h3.neg_pow];have v:((12:O).factorial:J)*(12:J)^(j+j)<=(((j+j)+12).factorial:J):=(by exact_mod_cast o (j+j));have w:y^(j+j)<=3^(j+j):=by
     have h1:|y|^(j+j)<=3^(j+j):=Fd (AJ y) hy _;rw[show j+j=2*j by omega] at h1 ⊢
     rwa[Hl,DF,<- Hl] at h1
    have r:(0:J)<((12:O).factorial:J):=(by positivity);have t:(0:J)<(((j+j)+12).factorial:J):=(by positivity);have h1:(y^((j+j)+12)+y^((j+j)+12))/(2*(((j+j)+12).factorial:J))=y^12*y^(j+j)/(((j+j)+12).factorial:J):=(by rw[L1];ring);rw[h1];have q:y^(j+j)/(((j+j)+12).factorial:J) <=(1/((12:O).factorial:J))*(1/2:J)^(j+j):=by
     have p:0<((12:O).factorial:J)*(12:J)^(j+j):=(by positivity)
     calc
      y^(j+j)/(((j+j)+12).factorial:J) <= 3^(j+j)/((12:O).factorial:J)*(1/12:J)^(j+j):=by have x:y^(j+j)/(((j+j)+12).factorial:J) <=3^(j+j)/(((12:O).factorial:J)*(12:J)^(j+j)):=div_le_div₀ (by positivity) w p v;convert x using 1;rw[one_div_pow];ring
      _ = (1/((12:O).factorial:J))*(3/12:J)^(j+j):=by rw[Lx,Lx,one_pow];ring
      _<=(1/((12:O).factorial:J))*(1/2:J)^(j+j):=by refine A2 (Fd (by norm_num) (by norm_num) _) (by positivity)
    have e:0<=y^12:=(by rw[show (12:O)=2*6 by rfl,Hl];positivity)
    calc
     y^12*y^(j+j)/(((j+j)+12).factorial:J) = y^12*(y^(j+j)/(((j+j)+12).factorial:J)):=by ring
     _<=y^12*((1/((12:O).factorial:J))*(1/2:J)^(j+j)):=A2 q e
     _ = (y^12/((12:O).factorial:J))*(1/2:J)^(j+j):=by ring
   {have z:Odd ((2*j+1)+12):=⟨j+6,by omega⟩;rw[z.neg_pow];have e:0<=y^12:=(by rw[show (12:O)=2*6 by rfl,Hl];positivity);have:(y^((2*j+1)+12)+-y^((2*j+1)+12))/(2*(((2*j+1)+12).factorial:J))=0:=(by ring);rw[this];positivity}
  have h0:HasSum (λ m:O=>(y^12/((12:O).factorial:J))*(1/2:J)^m) (2*y^12/((12:O).factorial:J)):=by
   have h:=(hasSum_geometric_of_lt_one (by norm_num:(0:J)<=1/2) (by norm_num:(1/2:J)<1)).mul_left
    (y^12/((12:O).factorial:J))
   have s:(y^12/((12:O).factorial:J))*(1-(1/2:J))⁻¹=2*y^12/((12:O).factorial:J):=(by ring);exact s ▸ h
  have h4:=hasSum_le u f h0;rw[c] at h4;linarith
lemma zP {t:J} (h0:0<=t) (h6:t<=3):(∑ k∈S 6,(t^2/4)^k/((k.factorial:J)*((k+1).factorial:J)))≤ qY t/\qY t <=(∑ k∈S 6,(t^2/4)^k/((k.factorial:J)*((k+1).factorial:J)))+2*(t^2/4)^6/(((6:O).factorial:J)*((7:O).factorial:J)):=by
 have p:(∫ z in Q (0:D) 1,H (t*z 0))=∫ z in Q (0:D) 1,(H (t*z 0)+H (-(t*z 0)))/2:=by
  rw[wL (g:=λ x=>H (t*x)) (by fun_prop),
   wL (g:=λ x=>(H (t*x)+H (-(t*x)))/2) (by fun_prop)]
  congr 1;have s:=K9 (a:=-(R/2)) (b:=R/2) (f:=λ i=>H (t*Av i)*(AT i)^2);simp only[ML,L2,Nv,Np] at s;have u:(∫ i in (-(R/2))..(R/2),(H (t*Av i)+H (-(t*Av i)))/2*(AT i)^2)=((∫ i in (-(R/2))..(R/2),H (t*Av i)*(AT i)^2)+(∫ i in (-(R/2))..(R/2),H (-(t*Av i))*(AT i)^2))/2:=(by have y:(λ i=>(H (t*Av i)+H (-(t*Av i)))/2*(AT i)^2)=λ i=>(H (t*Av i)*(AT i)^2+H (-(t*Av i))*(AT i)^2)/2:=(by ext i;ring);rw[y,Kx,intervalIntegral.integral_add];{exact ((Ax.comp (Ad.mul DR)).mul (DS.pow 2)).intervalIntegrable _ _};{exact ((Ax.comp (continuous_neg.comp (Ad.mul DR))).mul (DS.pow 2)).intervalIntegrable _ _});rw[u,s];ring
 have v:0< R:=FM;have c:∀ g:J->J,Continuous g->Dg (λ z:D=>g (z 0)) (Q 0 1) AF:=λ g hg=>(hg.comp (BY 0).continuous).continuousOn.integrableOn_compact (GK (0:D) 1) |>.mono_set F9;have j:∀ k:O,(1/R)*(∫ z in Q (0:D) 1,(t*z 0)^(2*k)/((2*k).factorial:J))=(t^2/4)^k/((k.factorial:J)*((k+1).factorial:J)):=(by intro k;have m:(λ z:D=>(t*z 0)^(2*k)/((2*k).factorial:J))=λ z=>(t^(2*k)/((2*k).factorial:J))*(z 0)^(2*k):=(by ext z;rw[G3];ring);rw[m,Ke,<- AA,Bq (1/R),AA,zY k];have q:((2*k).factorial:J)≠0:=(by exact_mod_cast (B9 _).ne');have r:t^(2*k)=(t^2)^k:=Hl t 2 k;rw[r,Lx];field_simp[q]);have e:(1/R)*(∫ z in Q (0:D) 1,∑ k∈S 6,(t*z 0)^(2*k)/((2*k).factorial:J))=∑ k∈S 6,(t^2/4)^k/((k.factorial:J)*((k+1).factorial:J)):=(by rw[integral_finset_sum (S 6) (f:=λ k (z:D)=>(t*z 0)^(2*k)/((2*k).factorial:J)) (λ k _=>c (λ x=>(t*x)^(2*k)/((2*k).factorial:J)) (by fun_prop)),Ar];exact Ac rfl λ k _=>j k);have o:(1/R)*(∫ z in Q (0:D) 1,2*(t*z 0)^12/((12:O).factorial:J))=2*(t^2/4)^6/(((6:O).factorial:J)*((7:O).factorial:J)):=(by have m:(λ z:D=>2*(t*z 0)^12/((12:O).factorial:J))=λ z=>2*((t*z 0)^(2*6)/((2*6).factorial:J)):=(by ext z;ring);rw[m,Ke,<- AA,Bq (1/R),AA,j 6];ring);have n:∀ z∈Q (0:D) 1,|t*z 0|≤3:=(by intro z w;have h3:|z 0|<=1:=(by have y:‖z 0‖<=‖z‖:=FA z 0;have h2:‖z‖<1:=(by simpa[D5,DH] using w);simpa[Au] using y.trans h2.le);rw[BD,Bl h0];nlinarith);have d:Dg (λ z:D=>∑ k∈S 6,(t*z 0)^(2*k)/((2*k).factorial:J)) (Q 0 1) AF:=c (λ x=>∑ k∈S 6,(t*x)^(2*k)/((2*k).factorial:J)) (by fun_prop);have l:Dg (λ z:D=>2*(t*z 0)^12/((12:O).factorial:J)) (Q 0 1) AF:=c (λ x=>2*(t*x)^12/((12:O).factorial:J)) (by fun_prop);have h:Dg (λ z:D=>(H (t*z 0)+H (-(t*z 0)))/2) (Q 0 1) AF:=c (λ x=>(H (t*x)+H (-(t*x)))/2) (by fun_prop);constructor;{rw[<- e,qY,p];exact A2 (setIntegral_mono_on d h DK λ z w=>(ey (n z w)).1) (by positivity)};{rw[<- e,<- o,<- K2,<- integral_add d l,qY,p];exact A2 (setIntegral_mono_on h (d.add l) DK λ z w=>(ey (n z w)).2) (by positivity)}
lemma u8:qY (12/5:J)<=19152/10000:=by have h:=(zP (by norm_num:(0:J)<=12/5) (by norm_num:(12/5:J)<=3)).2;refine h.trans ?_;norm_num[A8,DP]
def ud (e:D) (g:‖e‖=1):D ≃ₗᵢ[J] D:=by
 have a:e 0^2+e 1^2=1:=by
  have d:=AK e
  rw[g] at d
  simp only[Bw,Au,DF] at d
  have f:K (e 0^2+e 1^2)^2=1^2:=(by rw[<- d])
  rwa[H7 (by positivity),one_pow] at f
 refine LinearIsometryEquiv.ofBounds
  {
   toFun:=λ z=>zs (e 0*z 0-e 1*z 1) (e 1*z 0+e 0*z 1)
   map_add':=λ x y=>by ext i;fin_cases i<;>simp[zs]<;>ring
   map_smul':=λ c x=>by ext i;fin_cases i<;>simp[zs]<;>ring
   invFun:=λ w=>zs (e 0*w 0+e 1*w 1) (-e 1*w 0+e 0*w 1)
   left_inv:=λ z=>by
    ext i;fin_cases i<;>simp only[mP0,mP1]
    .
     calc
      e 0*(e 0*z 0-e 1*z 1)+e 1*(e 1*z 0+e 0*z 1) = (e 0^2+e 1^2)*z 0:=by ring
      _ = z 0:=by rw[a,Bf]
    .
     calc
      -e 1*(e 0*z 0-e 1*z 1)+e 0*(e 1*z 0+e 0*z 1) = (e 0^2+e 1^2)*z 1:=by ring
      _ = z 1:=by rw[a,Bf]
   right_inv:=λ w=>by
    ext i;fin_cases i<;>simp only[mP0,mP1]
    .
     calc
      e 0*(e 0*w 0+e 1*w 1)-e 1*(-e 1*w 0+e 0*w 1) = (e 0^2+e 1^2)*w 0:=by ring
      _ = w 0:=by rw[a,Bf]
    .
     calc
      e 1*(e 0*w 0+e 1*w 1)+e 0*(-e 1*w 0+e 0*w 1) = (e 0^2+e 1^2)*w 1:=by ring
      _ = w 1:=by rw[a,Bf] }
  (λ z=>by
   simp only[LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,Bf]
   rw[AK,AK]
   simp only[Bw,Au,DF,mP0,mP1]
   have b:(e 0*z 0-e 1*z 1)^2+(e 1*z 0+e 0*z 1)^2=z 0^2+z 1^2:=by
    calc
     (e 0*z 0-e 1*z 1)^2+(e 1*z 0+e 0*z 1)^2 = (e 0^2+e 1^2)*(z 0^2+z 1^2):=by ring
     _ = z 0^2+z 1^2:=by rw[a,Bf]
   rw[b])
  (λ w=>by
   simp only[LinearEquiv.coe_symm_mk,Bf]
   rw[AK,AK]
   simp only[Bw,Au,DF,mP0,mP1]
   have b:(e 0*w 0+e 1*w 1)^2+(-e 1*w 0+e 0*w 1)^2=w 0^2+w 1^2:=by
    calc
     (e 0*w 0+e 1*w 1)^2+(-e 1*w 0+e 0*w 1)^2 = (e 0^2+e 1^2)*(w 0^2+w 1^2):=by ring
     _ = w 0^2+w 1^2:=by rw[a,Bf]
   rw[b])
lemma zL {e:D} (j:‖e‖=1) (t:J):∫⁻ z in Q (0:D) 1,E (H (t*@inner J D _ z e))=E (R0*qY t):=by
 let R:=ud e j;have h:At R AF AF:=R.measurePreserving;have b:R ⁻¹' Q (0:D) 1=Q (0:D) 1:=(by ext z;simp[D5,DH]);have a:∀ z:D,@inner J D _ (R z) e=z 0:=by
  intro z;change @inner J D _ (zs (e 0*z 0-e 1*z 1) (e 1*z 0+e 0*z 1)) e=z 0;rw[HX];simp only[Bw,dotProduct,star_trivial,mP0,mP1];have c:e 0^2+e 1^2=1:=(by have d:=AK e;rw[j] at d;simp only[Bw,Au,DF] at d;have k:K (e 0^2+e 1^2)^2=1^2:=(by rw[<- d]);rwa[H7 (by positivity),one_pow] at k)
  calc
   e 0*(e 0*z 0-e 1*z 1)+e 1*(e 1*z 0+e 0*z 1) = (e 0^2+e 1^2)*z 0:=by ring
   _ = z 0:=by rw[c,Bf]
 have f:(∫⁻ z in Q (0:D) 1,E (H (t*@inner J D _ z e)))=∫⁻ z in Q (0:D) 1,E (H (t*z 0)):=by have d:=h.setLIntegral_comp_preimage_emb R.toHomeomorph.toMeasurableEquiv.measurableEmbedding (λ w:D=>E (H (t*@inner J D _ w e))) (Q (0:D) 1);rw[b] at d;rw[<- d];exact setLIntegral_congr_fun DK λ z _=>by rw[a z]
 rw[f];have g:Dg (λ z:D=>H (t*z 0)) (Q 0 1) AF:=(Ax.comp (Ad.mul (BY 0).continuous)).continuousOn.integrableOn_compact (GK 0 1) |>.mono_set F9;rw[<- H6 g (LE _ λ _=>(Ap _).le)];congr 1;unfold qY;have i:R0≠0:=Dj;field_simp[i]
def w0 {n:O} (x:I n->D):Prop:=(∀ h0:0< n,dist (0:D) (x ⟨0,h0⟩)<1)/\∀ k:O,(hk:k+1< n)->dist (x ⟨k,by omega⟩) (x ⟨k+1,hk⟩)<1
lemma wP (n:O):B {x:I n->D | w0 x}:=by have a:{x:I n->D | w0 x}=(⋂ b:0< n,{x:I n->D | dist (0:D) (x ⟨0,b⟩)<1}) ∩ (⋂ k:O,⋂ c:k+1< n,{x:I n->D | dist (x ⟨k,by omega⟩) (x ⟨k+1,c⟩)<1}):=(by ext x;simp[w0]);rw[a];refine (B5 λ b=>?_).inter (B5 λ k=>B5 λ c=>?_);{exact isOpen_lt (Ad.dist (Gd _)) Ad |>.measurableSet};{exact isOpen_lt ((Gd _).dist (Gd _)) Ad |>.measurableSet}
lemma eJ {e:D} (he:‖e‖=1) (t:J):∀ n:O,(hn:0< n)->∫⁻ (x:I n->D),(if w0 x then E (H (t*@inner J D _ (x ⟨n-1,by omega⟩) e)) else 0) ∂(Ai λ _:I n=>(AF:M D))=(E (R*qY t))^n:=by
 intro n
 induction n with
 | zero=>intro hn;omega
 | succ m ih=>
  intro _
  cases m with
  | zero=>let e1:(I 1->D) ≃ᵐ D:=MeasurableEquiv.funUnique (I 1) D;have h5:At e1 (Ai λ _:I 1=>(AF:M D)) AF:=MeasureTheory.volume_preserving_funUnique (I 1) D;have b:(λ x:I 1->D=>if w0 x then E (H (t*@inner J D _ (x ⟨0,by omega⟩) e)) else 0)=λ x=>(Q (0:D) 1).indicator (λ w=>E (H (t*@inner J D _ w e))) (e1 x):=(by funext x;have a:w0 x↔dist (0:D) (x 0)<1:=(by simp only[w0];constructor;{intro h;exact h.1 (by omega)};{intro h;exact⟨λ _=>h,λ k hk=>by omega⟩});by_cases i:w0 x;{have hx':e1 x∈Q (0:D) 1:=(by simpa[e1,D5,dist_comm] using a.mp i);rw[Fl i,FT hx'];rfl};{have hx':e1 x∉Q (0:D) 1:=(by simpa[e1,D5,dist_comm] using mt a.mpr i);rw[F6 i,Fk hx']});have q:G0 (λ z:D=>(Q (0:D) 1).indicator (λ w=>E (H (t*@inner J D _ w e))) z):=(BG.comp (Du.comp (A4.mul (AI.inner Ad).measurable))).indicator DK;rw[b,h5.lintegral_comp q,lintegral_indicator DK,zL he t,pow_one]
  | succ k=>
   let r:(I (k+2)->D) ≃ᵐ D×(I (k+1)->D):=Ky (λ _:I (k+2)=>D) (Hc (k+1));have h6:At r (Ai λ _:I (k+2)=>(AF:M D)) (volume.prod (Ai λ _:I (k+1)=>(AF:M D))):=HB (λ _:I (k+2)=>(AF:M D)) (Hc (k+1));let G:D×(I (k+1)->D)->Y:=λ p=>
    if w0 p.2/\dist (p.2 ⟨k,by omega⟩) p.1<1 then
     E (H (t*@inner J D _ p.1 e))
    else 0
   have l:G0 G:=by
    have h7:B {p:D×(I (k+1)->D) | w0 p.2/\dist (p.2 ⟨k,by omega⟩) p.1<1}:=
     ((wP (k+1)).preimage BF).inter (isOpen_lt ((Gd _ |>.comp continuous_snd).dist continuous_fst) Ad).measurableSet
    refine FN h7 ?_ A4;exact BG.comp (Du.comp (A4.mul ((continuous_fst.inner Ad).measurable)))
   have b:(λ x:I (k+2)->D=>if w0 x then E (H (t*@inner J D _ (x ⟨k+1+1-1,by omega⟩) e)) else 0)=λ x=>G (r x):=by
    funext x;have a:w0 x↔w0 (r x).2/\dist ((r x).2 ⟨k,by omega⟩) (r x).1<1:=by
     have h1:(r x).1=x ⟨k+1,by omega⟩:=rfl;have o:∀(j:I (k+1)),(r x).2 j=x ⟨j.1,by omega⟩:=λ j=>by
      change x ((Hc (k+1)).succAbove j)=x ⟨j.1,by omega⟩;rw[Fin.succAbove_last];rfl
     constructor
     .
      intro i;refine⟨⟨λ h0=>by rw[o];exact i.1 (by omega),
       λ j hj=>by rw[o,o];exact i.2 j (by omega)⟩,?_⟩
      rw[h1,o];exact i.2 k (by omega)
     {rintro⟨ha,hc⟩;refine⟨λ _=>by have:=ha.1 (by omega);rwa[o] at this,λ j hj=>?_⟩;by_cases hjk:j< k;{have:=ha.2 j (by omega);rwa[o,o] at this};{have h8:j=k:=(by omega);subst h8;rwa[h1,o] at hc}}
    dsimp only[G];rw[if_congr a rfl rfl];rfl
   rw[b,h6.lintegral_comp l,lintegral_prod_symm G l.aemeasurable];have f:∀ y:I (k+1)->D,(∫⁻ z:D,G (z,y))=(if w0 y then E (H (t*@inner J D _ (y ⟨k,by omega⟩) e)) else 0)*E (R*qY t):=by
    intro y;by_cases hy:w0 y
    .
     simp only[hy,↓reduceIte,Db,G];have g:At (λ w:D=>w+y ⟨k,by omega⟩) AF AF:=
      measurePreserving_add_right AF (y ⟨k,by omega⟩)
     have s:G0 (λ z:D=>if dist (y ⟨k,by omega⟩) z<1 then E (H (t*@inner J D _ z e)) else 0):=
      FN (isOpen_lt (Ad.dist AI) Ad).measurableSet (BG.comp (Du.comp (A4.mul (AI.inner Ad).measurable))) A4
     have hb:=g.lintegral_comp s;rw[<- hb];have v:(λ w:D=>if dist (y ⟨k,by omega⟩) (w+y ⟨k,by omega⟩)<1 then E (H (t*@inner J D _ (w+y ⟨k,by omega⟩) e)) else 0)=λ w=>E (H (t*@inner J D _ (y ⟨k,by omega⟩) e))*(Q (0:D) 1).indicator (λ u=>E (H (t*@inner J D _ u e))) w:=(by funext w;have c:dist (y ⟨k,by omega⟩) (w+y ⟨k,by omega⟩)<1↔w∈Q (0:D) 1:=(by rw[D5,dist_eq_norm,DH];have:y ⟨k,by omega⟩-(w+y ⟨k,by omega⟩)=-w:=(by abel);rw[this,norm_neg]);by_cases hw:w∈Q (0:D) 1;{rw[Fl (c.mpr hw),FT hw,inner_add_left,K2,Bp,Ab (Ap _).le,Bq]};{rw[F6 (mt c.mp hw),Fk hw,GG]});have d:G0 (λ w:D=>(Q (0:D) 1).indicator (λ u=>E (H (t*@inner J D _ u e))) w):=(BG.comp (Du.comp (A4.mul (AI.inner Ad).measurable))).indicator DK;rw[v,HY _ d,lintegral_indicator DK,zL he t]
    {simp[G,hy]}
   simp_rw[f];have h3:G0 (λ y:I (k+1)->D=>if w0 y then E (H (t*@inner J D _ (y ⟨k,by omega⟩) e)) else 0):=
    FN (wP (k+1)) (BG.comp (Du.comp (A4.mul ((Gd _).inner Ad).measurable))) A4
   rw[lintegral_mul_const _ h3];have h9:=ih (by omega);simp only[Nat.add_sub_cancel] at h9;rw[h9,<- HN]
def wV (m:I 1000):D:=zs (AT (2*R*(m.1:J)/1000)) (Av (2*R*(m.1:J)/1000))
lemma ua (m:I 1000):‖wV m‖=1:=by rw[AK];simp only[Bw,Au,DF,wV,mP0,mP1,Real.cos_sq_add_sin_sq,Ni]
lemma je (v:D):∃ m:I 1000,(99999/100000:J)*‖v‖≤@inner J D _ v (wV m):=by
 by_cases hv:v=0;{subst hv;exact⟨0,by simp⟩};have a:0<‖v‖:=norm_pos_iff.mpr hv;let z:ℂ:=⟨v 0,v 1⟩;have b:‖z‖=‖v‖:=(by rw[Complex.norm_eq_sqrt_sq_add_sq,AK];simp[z,Bw,Au,DF]);have f:z≠0:=(by intro h;apply hv;rw[<- norm_eq_zero,<- b,h,norm_zero]);let l:J:=Complex.arg z;have h6:v 0=‖v‖*AT l:=(by have:=Complex.cos_arg f;rw[b] at this;have:z.re=v 0:=rfl;rw[<- this,Complex.cos_arg f,b];field_simp[a.ne']);have h7:v 1=‖v‖*Av l:=(by have:z.im=v 1:=rfl;rw[<- this,Complex.sin_arg,b];field_simp[a.ne']);let d:J:=if 0<=l then l else l+2*R;have n:0<=d:=(by dsimp only[d];split_ifs with h;{exact h};{linarith[Complex.neg_pi_lt_arg z]});have h4:d<2*R:=(by dsimp only[d];split_ifs with h;{linarith[Complex.arg_le_pi z,FM]};{linarith});have g:AT d=AT l:=(by dsimp only[d];split_ifs with h;{rfl};{exact Real.cos_add_two_pi l});have i:Av d=Av l:=(by dsimp only[d];split_ifs with h;{rfl};{exact Real.sin_add_two_pi l});let q:V:=round (d*1000/(2*R));have c:|d*1000/(2*R)-(q:J)|<=1/2:=abs_sub_round _;let e:O:=(q.natAbs) % 1000;have r:0<=q:=(by have w:0<=d*1000/(2*R):=Gl (Dq n (by norm_num)) (by positivity);have h1:(-1:J)<(q:J):=(by linarith[(BS.mp c).2]);have h2:(-1:V)< q:=(by exact_mod_cast h1);omega);have s:q<=1000:=by
  have x:d*1000/(2*R)<=1000:=(by rw[BT (by positivity:(0:J)<2*R)];linarith);exact Int.le_of_lt_add_one (by
   have:=(BS.mp c).1;have:(q:J)<1000+1:=(by linarith);exact_mod_cast this)
 let m:I 1000:=⟨e,MM _ (by norm_num)⟩;refine⟨m,?_⟩;have o:@inner J D _ v (wV m)=‖v‖*AT (d-2*R*(m.1:J)/1000):=(by rw[HX];simp only[Bw,dotProduct,star_trivial,wV,mP0,mP1];rw[h6,h7,<- g,<- i,Real.cos_sub];ring);rw[o,Bq];refine A2 ?_ a.le;have j:AT (d-2*R*(m.1:J)/1000)=AT (d-2*R*(q:J)/1000):=(by by_cases hq1000:q=1000;{have h9:m.1=0:=(by simp[m,e,hq1000]);rw[h9,hq1000];simp only[LM,GG,zero_div,KG,Int.cast_ofNat];have:d-2*R*(1000:J)/1000=d-2*R:=(by ring);rw[this,Real.cos_sub_two_pi]};{have ha:q<1000:=lt_of_le_of_ne s hq1000;have t:(m.1:J)=(q:J):=(by have y:q.natAbs<1000:=(by omega);have:e=q.natAbs:=Nat.mod_eq_of_lt y;change (e:J)=(q:J);rw[this];have hb:((q.natAbs:O):V)=q:=DI r;rw[<- Ds,hb]);rw[t]});rw[j];let u:J:=d-2*R*(q:J)/1000;have p:|u|<=R/1000:=by
  have h1:u=(d*1000/(2*R)-(q:J))*(2*R/1000):=(by dsimp only[u];field_simp[Dj]);rw[h1,BD,BP (by positivity:0<2*R/1000)]
  calc
   |d*1000/(2*R)-(q:J)| * (2*R/1000)
    <= (1/2)*(2*R/1000):=Aa c (by positivity)
   _ = R/1000:=by ring
 have k:1-u^2/2<=AT u:=Real.one_sub_sq_div_two_le_cos;have h0:u^2<=(R/1000)^2:=(by rw[<- DF];exact FF (by linarith[AJ u,FM]) p);have h5:R<3.15:=Real.pi_lt_d2;have h3:(R/1000)^2<=(3.15/1000:J)^2:=FF (by linarith[FM]) (by linarith);linarith[k,h0,h3,(by norm_num:(99999/100000:J)<=1-(3.15/1000:J)^2/2)]
lemma jW {R n:O} (hR:10000<=R) (h7:1<=n) (w:(n:J)<=(2021/1000:J)*(R:J)):(H 1*((12722/10000:J)*(R:J))*qY (12/5:J)/(n:J))^n*H (-((12/5:J)*(99999/100000:J)*(R:J))) <=H (-(R:J)/1000):=by
 have d:(0:J)<(R:J):=(by exact_mod_cast (by omega:0< R));have g:(0:J)<(n:J):=(by exact_mod_cast h7);have h3:0< qY (12/5:J):=(by have h8:=(zP (by norm_num:(0:J)<=12/5) (by norm_num:(12/5:J)<=3)).1;have h1:(1:J)≤∑ k∈S 6,((12/5:J)^2/4)^k/((k.factorial:J)*((k+1).factorial:J)):=(by norm_num[A8,DP]);linarith);have h5:qY (12/5:J)<=19152/10000:=u8;let r:J:=(n:J)/(R:J);have e:0< r:=Hm g d;have q:r<=2021/1000:=(by dsimp only[r];rw[BT d];exact w);let A:J:=(12722/10000:J)*(19152/10000:J);have x:H 1*((12722/10000:J)*(R:J))*qY (12/5:J)/(n:J) <=H 1*A/r:=(by have h1:H 1*((12722/10000:J)*(R:J))*qY (12/5:J)/(n:J) <=H 1*((12722/10000:J)*(R:J))*(19152/10000:J)/(n:J):=(by gcongr);refine h1.trans_eq ?_;dsimp only[r,A];field_simp[d.ne',g.ne']);let a:J:=2021/1000;have b:0< a:=(by norm_num[a]);have i:1<=A/a:=(by norm_num[A,a]);have s:r*(1+Dt (A/r))<=a*(1+Dt (A/a)):=(by have t:Dt (a/r)<=a/r-1:=Real.log_le_sub_one_of_pos (Hm b e);have u:r*Dt (a/r)<=a-r:=(by have:=A2 t e.le;have h6:r*(a/r-1)=a-r:=(by field_simp[e.ne']);rwa[h6] at this);have f:Dt (A/r)=Dt (A/a)+Dt (a/r):=(by rw[<- Ns (by positivity) (Hm b e).ne'];congr 1;field_simp[b.ne',e.ne']);have j:0<=Dt (A/a):=Real.log_nonneg i;rw[f];nlinarith[q,u,j]);let c:J:=((12/5:J)*(99999/100000:J)-1/1000)/a-1;have p:0<=c:=(by norm_num[c,a]);have l:A/a<=H c:=(by have y:(∑ k∈S 4,c^k/(k.factorial:J))≤ H c:=HZ p 4;refine KH ?_ y;norm_num[A8,DP,A,a,c]);have h:a*(1+Dt (A/a))<=(12/5:J)*(99999/100000:J)-1/1000:=(by have z:Dt (A/a)<=c:=(by rw[Real.log_le_iff_le_exp (by positivity)];exact l);have h1:=A2 (by linarith:1+Dt (A/a)<=1+c) b.le;have h2:a*(1+c)=(12/5:J)*(99999/100000:J)-1/1000:=(by dsimp only[c];field_simp[b.ne'];ring);linarith);have m:r*(1+Dt (A/r))<=(12/5:J)*(99999/100000:J)-1/1000:=s.trans h;have o:(H 1*A/r)^n=H ((R:J)*(r*(1+Dt (A/r)))):=by
  have h0:0< H 1*A/r:=(by positivity);rw[<- Nu h0,<- D7];congr 1;rw[show H 1*A/r=H 1*(A/r) by ring,
   Ns (Ap 1).ne' (by positivity),Real.log_exp]
  have v:(n:J)=(R:J)*r:=(by dsimp only[r];field_simp[d.ne']);rw[v];ring
 calc
  (H 1*((12722/10000:J)*(R:J))*qY (12/5:J)/(n:J))^n*H (-((12/5:J)*(99999/100000:J)*(R:J))) <= (H 1*A/r)^n*H (-((12/5:J)*(99999/100000:J)*(R:J))):=by gcongr
  _ = H ((R:J)*(r*(1+Dt (A/r)))-(12/5:J)*(99999/100000:J)*(R:J)):=by rw[o,<- Bp,<- sub_eq_add_neg]
  _<=H (-(R:J)/1000):=by apply Dk.mpr;nlinarith[m,d]
lemma jv {n:O} (u:I n->O) (j:A6 u):A6 (λ k:I n=>s((if h:k.1=0 then (none:Z) else some (u ⟨k.1-1,by omega⟩)),some (u k))):=by have c:∀(a b:I n),a.1< b.1->s((if h:a.1=0 then (none:Z) else some (u ⟨a.1-1,by omega⟩)),some (u a)) ≠ s((if h:b.1=0 then (none:Z) else some (u ⟨b.1-1,by omega⟩)),some (u b)):=(by intro a b f d;have i:b.1≠0:=(by omega);simp only[i,↓reduceDIte] at d;have e:(some (u b):Z)∈s((if h:a.1=0 then (none:Z) else some (u ⟨a.1-1,by omega⟩)),some (u a)):=(by rw[d];exact K3 _ _);rcases Fq.mp e with g | l;{by_cases ha0:a.1=0;{simp only[ha0,↓reduceDIte] at g;exact Di g (Option.some_ne_none _)};{simp only[ha0,↓reduceDIte] at g;have h1':u b=u ⟨a.1-1,by omega⟩:=AP.inj g;have:=L G6 (j h1');simp at this;omega}};{have h2':u b=u a:=AP.inj l;have:=L G6 (j h2');omega});intro a b d;by_contra hne;rcases GI (Kh hne) with f | hgt;{exact c a b f d};{exact c b a hgt d.symm}
def zZ (b:A) (R n:O) (m:I 1000) (u:I n->O) (a:qJ):Prop:=w0 (λ k=>qO a (u k))/\(∃ _hpos:0< n,(99999/100000:J)*(R:J)≤@inner J D _ (qO a (u ⟨n-1,by omega⟩)) (wV m))/\
 (∑ k:I n,wK s((if h:k.1=0 then (none:Z) else some (u ⟨k.1-1,by omega⟩)),some (u k)) a) ≤
  (12722/10000:J)*(R:J)/(R0*(b:J))
def zB (a:A) (R:O):Set qJ:=
 ⋃ (n:O) (_:1≤ n) (_:(n:J)≤(2021/1000:J)*(R:J)) (m:I 1000) (u:{u:I n->O // A6 u}),
  {b:qJ | zZ a R n m u.1 b}
lemma jf {d:A} (h6:0< d) {R n:O} (hR:10000<=R) (h7:1<=n) (h8:(n:J)<=(2021/1000:J)*(R:J)) (m:I 1000):P d (⋃ u:{u:I n->O // A6 u},{ω | zZ d R n m u.1 ω}) ≤ E (H (-(R:J)/1000)):=by
 have hb:(0:J)<(R:J):=(by exact_mod_cast (by omega:0< R));have o:(0:J)<(d:J):=h6;refine (Km _).trans ?_;let a:J:=(12722/10000:J)*(R:J)/(R0*(d:J));have t:0< a:=(by positivity);have g:∀ u:{u:I n->O // A6 u},P d {ω | zZ d R n m u.1 ω} <=E ((H 1*a/(n:J))^n)*PX d {c | w0 (λ k=>q6 c (u.1 k))/\(99999/100000:J)*(R:J) <=@inner J D _ (q6 c (u.1 ⟨n-1,by omega⟩)) (wV m)}:=by
  intro u;have i:{ω:qJ | zZ d R n m u.1 ω}=
   {c:q4 | w0 (λ k=>q6 c (u.1 k))/\(99999/100000:J)*(R:J) <=@inner J D _ (q6 c (u.1 ⟨n-1,by omega⟩)) (wV m)} ×ˢ
   {h9:qu | ∑ k:I n,h9 s((if h:k.1=0 then (none:Z) else some (u.1 ⟨k.1-1,by omega⟩)),some (u.1 k))≤ a}:=by
   ext ⟨c,h9⟩;simp only[zZ,qO,wK,A3,FS,a];exact⟨λ⟨h1,⟨_,h2⟩,h3⟩=>⟨⟨h1,h2⟩,h3⟩,λ⟨⟨h1,h2⟩,h3⟩=>⟨h1,⟨by omega,h2⟩,h3⟩⟩
  rw[i,P,Fb,Bq];gcongr;exact jV h7 _ (jv u.1 u.2) t
 refine (Bj g).trans ?_;rw[AU];let b:J:=12/5;let f:(I n->D)->Y:=λ x=>if w0 x then E (H (-(b*(99999/100000:J)*(R:J))))*E (H (b*@inner J D _ (x ⟨n-1,by omega⟩) (wV m)))
  else 0
 have w:G f:=(by refine FN (wP n) ?_ A4;exact A4.mul (BG.comp (Du.comp (A4.mul ((Gd _).inner Ad).measurable))));have z:∀ u:{u:I n->O // A6 u},PX d {c | w0 (λ k=>q6 c (u.1 k))/\(99999/100000:J)*(R:J) <=@inner J D _ (q6 c (u.1 ⟨n-1,by omega⟩)) (wV m)} <=∫⁻ c:q4,f (λ k=>q6 c (u.1 k)) ∂(PX d):=by
  intro u;let v:Set q4:={c | w0 (λ k=>q6 c (u.1 k))/\(99999/100000:J)*(R:J) <=@inner J D _ (q6 c (u.1 ⟨n-1,by omega⟩)) (wV m)};have j:G (λ c:q4=>@inner J D _ (q6 c (u.1 ⟨n-1,by omega⟩)) (wV m)):=
   (AI.inner Ad).measurable.comp ((A1 (u.1 ⟨n-1,by omega⟩)).comp wU)
  have h0:B v:=((wP n).preimage (As _ λ k=>(A1 (u.1 k)).comp wU)).inter (BX A4 j)
  calc
   PX d v = ∫⁻ _ωx in v,(1:Y) ∂(PX d):=by rw[Kd,Bf]
   _<=∫⁻ c in v,f (λ k=>q6 c (u.1 k)) ∂(PX d):=by refine Lm h0 λ c h5=>?_;simp only[f,h5.1,↓reduceIte];rw[<- Ab (Ap _).le,<- Bp,<- FY];refine Aj ?_;rw[Mt];have:0<=b:=(by norm_num[b]);nlinarith[h5.2]
   _<=∫⁻ c:q4,f (λ k=>q6 c (u.1 k)) ∂(PX d):=Kj _ _
 have y:(∑' u:{u:I n->O // A6 u},PX d {c | w0 (λ k=>q6 c (u.1 k))/\(99999/100000:J)*(R:J) <=@inner J D _ (q6 c (u.1 ⟨n-1,by omega⟩)) (wV m)}) <=(d:Y)^n*E (H (-(b*(99999/100000:J)*(R:J))))*(E (R0*qY b))^n:=by
  refine (Bj z).trans ?_;have he:=lintegral_tsum (μ:=PX d) (f:=λ(u:{u:I n->O // A6 u}) (c:q4)=>f (λ k=>q6 c (u.1 k))) (λ u=>(w.comp (As _ λ k=>(A1 (u.1 k)).comp wU)).aemeasurable);rw[<- he];refine (jR h6 n f w).trans_eq ?_;have p:(λ x:I n->D=>f x)=λ x=>E (H (-(b*(99999/100000:J)*(R:J))))*(if w0 x then E (H (b*@inner J D _ (x ⟨n-1,by omega⟩) (wV m))) else 0):=(by funext x;by_cases hx:w0 x<;>simp[f,hx]);have q:G (λ x:I n->D=>if w0 x then E (H (b*@inner J D _ (x ⟨n-1,by omega⟩) (wV m))) else 0):=
   FN (wP n) (BG.comp (Du.comp (A4.mul ((Gd _).inner Ad).measurable))) A4
  rw[p,HY _ q,eJ (ua m) b n (by omega),<- AA]
 have e:E ((H 1*a/(n:J))^n)*(∑' u:{u:I n->O // A6 u},PX d {c | w0 (λ k=>q6 c (u.1 k))/\(99999/100000:J)*(R:J) <=@inner J D _ (q6 c (u.1 ⟨n-1,by omega⟩)) (wV m)}) <=E ((H 1*a/(n:J))^n)*((d:Y)^n*E (H (-(b*(99999/100000:J)*(R:J))))*(E (R0*qY b))^n):=(by gcongr);refine e.trans ?_;have hc:0< qY b:=(by have hg:=(zP (by norm_num:(0:J)<=b) (by norm_num:b<=3)).1;have h1:(1:J)≤∑ k∈S 6,(b^2/4)^k/((k.factorial:J)*((k+1).factorial:J)):=(by norm_num[A8,DP,b]);linarith);have l:(d:Y)^n=E ((d:J)^n):=(by rw[Bo d.coe_nonneg];simp);rw[l,<- Bo (by positivity),
  <- Ab (by positivity),<- Ab (by positivity),
  <- Ab (by positivity)]
 refine Aj ?_;have r:(H 1*a/(n:J))^n*((d:J)^n*H (-(b*(99999/100000:J)*(R:J)))*(R0*qY b)^n)=(H 1*((12722/10000:J)*(R:J))*qY b/(n:J))^n*H (-(b*(99999/100000:J)*(R:J))):=(by have h4:(H 1*a/(n:J))^n*(d:J)^n*(R0*qY b)^n=(H 1*((12722/10000:J)*(R:J))*qY b/(n:J))^n:=(by rw[<- G3,<- G3];congr 1;dsimp only[a];have hf:R0≠0:=Dj;field_simp[hf,o.ne']);rw[<- h4];ring);rw[r];exact jW hR h7 h8
lemma jF {h:A} (l:0< h) {R:O} (p:10000<=R):P h (zB h R)<=E (3000*(R:J)*H (-(R:J)/1000)):=by
 let Nmax:O:=3*R;have b:zB h R ⊆ ⋃ n∈(FL 1 Nmax).filter (λ n:O=>(n:J)≤(2021/1000:J)*(R:J)),⋃ m:I 1000,
  ⋃ u:{u:I n->O // A6 u},
   {k:qJ | zZ h R n m u.1 k}:=by
  intro k i;simp only[zB,AB,A3] at i;rcases i with⟨n,g,d,m,u,j⟩;have f:n<=Nmax:=(by have:(n:J)<=(3*R:O):=(by push_cast;linarith);exact_mod_cast this);simp only[AB,C,DM,A3];exact⟨n,⟨⟨g,f⟩,d⟩,m,u,j⟩
 refine (Dv b).trans ((GY _ _).trans ?_);have a:∀ n∈(FL 1 Nmax).filter (λ n:O=>(n:J)≤(2021/1000:J)*(R:J)),P h (⋃ m:I 1000,⋃ u:{u:I n->O // A6 u},{k | zZ h R n m u.1 k}) ≤ (1000:Y)*E (H (-(R:J)/1000)):=(by intro n o;have g:1<=n:=(DM.mp (C.mp o).1).1;have d:(n:J)<=(2021/1000:J)*(R:J):=(C.mp o).2;refine (Km _).trans ?_;rw[tsum_fintype];refine (Am λ m _=>jf l p g d m).trans ?_;simp[BM]);refine (Am a).trans ?_;rw[B8,BM,<- AA];have c:((FL 1 Nmax).filter (λ n:O=>(n:J)<=(2021/1000:J)*(R:J))).card<=Nmax:=(by refine (LT _ _).trans ?_;simp[Nat.card_Icc]);have q:(((FL 1 Nmax).filter (λ n:O=>(n:J)<=(2021/1000:J)*(R:J))).card:Y)*1000 <=E (3000*(R:J)):=by
  have:(((FL 1 Nmax).filter (λ n:O=>(n:J)<=(2021/1000:J)*(R:J))).card:J)*1000 <=3000*(R:J):=(by have e:(((FL 1 Nmax).filter (λ n:O=>(n:J)<=(2021/1000:J)*(R:J))).card:J) <=(Nmax:J):=(by exact_mod_cast c);dsimp only[Nmax] at e;push_cast at e;linarith)
  calc
   (((FL 1 Nmax).filter (λ n:O=>(n:J)<=(2021/1000:J)*(R:J))).card:Y)*1000 = E ((((FL 1 Nmax).filter (λ n:O=>(n:J)<=(2021/1000:J)*(R:J))).card:J)*1000):=by rw[Ab (B2 _),B6];norm_num
   _<=E (3000*(R:J)):=Aj this
 calc
  _<=E (3000*(R:J))*E (H (-(R:J)/1000)):=by gcongr
  _ = E (3000*(R:J)*H (-(R:J)/1000)):=by rw[<- Ab (by positivity)]
lemma eY {w:A} (hv:0< w):∀ᵐ f ∂(P w),∃ R₀:O,∀(i n:O) (p:I (n+1)->Z),(R₀:J)<=‖qO f i‖->IsPath (qO f) (some i) n p->Gb (λ e=>wK e f) p<=(1272/1000:J)*‖qO f i‖/(R0*(w:J))->(101/50:J)*‖qO f i‖<(n:J):=by
 have g:(∑' R:O,P w (zB w R))≠⊤:=by
  have t:∀ R:O,P w (zB w R) ≤ if R<10000 then (1:Y) else E (3000*(R:J)*H (-(R:J)/1000)):=(by intro R;split_ifs with hy;{exact prob_le_one};{exact jF hv (by omega)});refine F2 ?_ (Bj t);have x:∀ R:O,(if R<10000 then (1:Y) else E (3000*(R:J)*H (-(R:J)/1000))) <=(if R<10000 then (1:Y) else 0)+E (6000000*(H (-(1/2000:J)))^R):=(by intro R;split_ifs with hy;{exact le_self_add};{rw[Gt];refine Aj ?_;have hj:(R:J)/2000<=H ((R:J)/2000):=(by linarith[HF ((R:J)/2000)]);have l:H (-(R:J)/1000)=H (-((R:J)/2000))*H (-((R:J)/2000)):=(by rw[<- Bp];congr 1;ring);have hl:(H (-(1/2000:J)))^R=H (-((R:J)/2000)):=(by rw[<- D7];congr 1;ring);rw[hl,l];have hn:(R:J)/2000*H (-((R:J)/2000))<=1:=(by have:=Aa hj (Ap (-((R:J)/2000))).le;rwa[<- Bp,add_neg_cancel,Ho] at this);have h1:3000*(R:J)*(H (-((R:J)/2000))*H (-((R:J)/2000)))=6000000*((R:J)/2000*H (-((R:J)/2000)))*H (-((R:J)/2000)):=(by ring);rw[h1];nlinarith[Ap (-((R:J)/2000))]});refine F2 ?_ (Bj x);rw[Gu];refine Mk.mpr ⟨?_,?_⟩
  .
   rw[tsum_eq_sum (s:=S 10000) (λ R hR=>by
    simp only[AW] at hR;simp[hR])]
   exact Mh.mpr λ _ _=>by split_ifs<;>simp
  {have hc:H (-(1/2000:J))<1:=Mv.mpr (by norm_num);have hd:Summable (λ R:O=>6000000*(H (-(1/2000:J)))^R):=(summable_geometric_of_lt_one (Ap _).le hc).mul_left _;rw[<- L4 (λ R=>by positivity) hd];exact D6}
 have h6:∀ᵐ f ∂(P w),∀ᶠ R in Ff,f∉zB w R:=(by have h0:=measure_limsup_atTop_eq_zero g;rw[ae_iff];have ho:{f:qJ | ¬ ∀ᶠ R in Ff,f∉zB w R}⊆Filter.limsup (zB w) Ff:=(by intro f ht;simp only[A3,Filter.not_eventually,not_not] at ht;exact Filter.mem_limsup_iff_frequently_mem.mpr ht);exact measure_mono_null ho h0);filter_upwards [h6] with f hz;rcases GW.mp hz with⟨R₁,hh⟩;refine⟨max R₁ 10000,λ i n p h4 hp hu=>?_⟩;by_contra hnot;push Not at hnot;let R:O:=NK ‖qO f i‖;have v:R₁<=R:=NB ((Lp.mpr (Dz R₁ 10000)).trans h4);have d:10000<=R:=NB ((Lp.mpr (BN R₁ 10000)).trans h4);have o:(R:J)<=‖qO f i‖:=M8 (norm_nonneg _);have h7:‖qO f i‖<(R:J)+1:=KO _;have hw:(0:J)<(R:J):=(by exact_mod_cast (by omega:0< R));have hx:1<=n:=by
  cases n with
  | zero=>have h0:p 0=none:=hp.1;have h1:p (Hc 0)=some i:=hp.2.1;rw[Fin.last_zero,h0] at h1;cases h1
  | succ k=>omega
 have q:∀ k:I n,∃ j:O,p k.succ=some j:=by
  intro k
  cases hpk:p k.succ with
  | none=>have hq:=hp.2.2.1 (hpk.trans hp.1.symm);exact Di (L G6 hq) (Nat.succ_ne_zero k.1)
  | some j=>exact⟨j,rfl⟩
 let u:I n->O:=λ k=>(q k).choose;have c:∀ k:I n,p k.succ=some (u k):=λ k=>(q k).choose_spec;have h8:A6 u:=(by intro a b hA;have:p a.succ=p b.succ:=(by rw[c a,c b,hA]);exact Fin.succ_injective _ (hp.2.2.1 this));have y:u ⟨n-1,by omega⟩=i:=(by have h1:=c ⟨n-1,by omega⟩;have he:(⟨n-1,by omega⟩:I n).succ=Hc n:=DZ (by simp;omega);rw[he,hp.2.1] at h1;exact AP.inj h1.symm);have h9:w0 (λ k=>qO f (u k)):=(by refine⟨λ _=>?_,λ k hk=>?_⟩;{have h0:=hp.2.2.2 ⟨0,by omega⟩;have ha:(⟨0,by omega⟩:I n).castSucc=0:=DZ rfl;rw[ha,hp.1,c ⟨0,by omega⟩] at h0;simpa[Bn] using h0};{have z:=hp.2.2.2 ⟨k+1,hk⟩;have hf:(⟨k+1,hk⟩:I n).castSucc=(⟨k,by omega⟩:I n).succ:=DZ rfl;rw[hf,c ⟨k,by omega⟩,c ⟨k+1,hk⟩] at z;simpa[Bn] using z});obtain⟨m,hm⟩:=je (qO f i);have r:(99999/100000:J)*(R:J) <=@inner J D _ (qO f (u ⟨n-1,by omega⟩)) (wV m):=(by rw[y];exact (A2 o (by norm_num)).trans hm);have hg:(n:J)<=(2021/1000:J)*(R:J):=(by have hr:(10000:J)<=(R:J):=(by exact_mod_cast d);nlinarith);have h2:(∑ k:I n,wK s((if h:k.1=0 then (none:Z) else some (u ⟨k.1-1,by omega⟩)),some (u k)) f) ≤ (12722/10000:J)*(R:J)/(R0*(w:J)):=(by have h3:(∑ k:I n,wK s((if h:k.1=0 then (none:Z) else some (u ⟨k.1-1,by omega⟩)),some (u k)) f)=Gb (λ e=>wK e f) p:=(by unfold Gb;refine Ac rfl λ k _=>?_;congr 1;rw[c k];split_ifs with hB;{have:k.castSucc=0:=DZ hB;rw[this,hp.1]};{have:k.castSucc=(⟨k.1-1,by omega⟩:I n).succ:=DZ (by simp;omega);rw[this,c ⟨k.1-1,by omega⟩]});rw[h3];refine hu.trans ?_;have hr:(10000:J)<=(R:J):=(by exact_mod_cast d);have hs:(0:J)<(w:J):=hv;refine D0 ?_ (by positivity);nlinarith);apply hh R v;simp only[zB,AB,A3];exact⟨n,hx,hg,m,⟨u,h8⟩,h9,⟨by omega,r⟩,h2⟩
structure q8 where
 St:Type
 [fintype:Dx St]
 [deceq:Kk St]
 dx:St->J
 dy:St->J
 dc:St->J
 lm:St->A
 hdx_le:∀ e,|dx e|≤1
 hdy_le:∀ e,|dy e|≤1
 hdc_nn:∀ e,0≤ dc e
 hdc_le:∀ e,dc e≤8
 t0:J
 s0:J
 ht0_pos:0< t0
 hs0_pos:0< s0
 hlam_pos:0<∑ e:St,(lm e:J)
instance (S:q8):Dx S.St:=S.fintype
instance (S:q8):Kk S.St:=S.deceq
namespace q8
variable (S:q8)
def Zt (a b:J):J:=∑ e:S.St,(S.lm e:J)*H ((S.t0+a)*S.dx e+b*S.dy e-S.s0*S.dc e)
lemma zPs (d f:J):0< S.Zt d f:=by unfold Zt;have a:∀ e:S.St,0≤(S.lm e:J)*H ((S.t0+d)*S.dx e+f*S.dy e-S.s0*S.dc e):=λ e=>Dq (S.lm e).coe_nonneg (Ap _).le;have b:∃ e:S.St,0<(S.lm e:J):=(by by_contra hall;push Not at hall;have h:∑ e:S.St,(S.lm e:J)≤0:=Finset.sum_nonpos λ e _=>hall e;linarith[S.hlam_pos]);rcases b with⟨g,c⟩;exact AV (FC c (Ap _)) (DE (λ e _=>a e) (T g))
def pT (a b:J) (e:S.St):J:=(S.lm e:J)*H ((S.t0+a)*S.dx e+b*S.dy e-S.s0*S.dc e)/S.Zt a b
lemma pTn (a b:J) (e:S.St):0<=S.pT a b e:=Gl (Dq (S.lm e).coe_nonneg (Ap _).le) (S.zPs a b).le
lemma sPt (a b:J):∑ e:S.St,S.pT a b e=1:=by unfold pT;rw[<- Gp];exact div_self (S.zPs a b).ne'
def mX (a b:J):J:=∑ e:S.St,S.pT a b e*S.dx e
def mY (a b:J):J:=∑ e:S.St,S.pT a b e*S.dy e
def mC (a b:J):J:=∑ e:S.St,S.pT a b e*S.dc e
def a0:J:=S.mX 0 0
def m0:J:=S.mC 0 0
def vX:J:=∑ e:S.St,S.pT 0 0 e*(S.dx e-S.a0)^2
def vY:J:=∑ e:S.St,S.pT 0 0 e*(S.dy e)^2
lemma aA1:|S.a0|<=1:=by
 calc
  |S.a0|=|∑ e:S.St,S.pT 0 0 e*S.dx e|:=rfl
  _≤∑ e:S.St,|S.pT 0 0 e*S.dx e|:=DV _ _
  _≤∑ e:S.St,S.pT 0 0 e*1:=by refine Am λ e _=>?_;rw[BD,Bl (S.pTn 0 0 e)];exact A2 (S.hdx_le e) (S.pTn 0 0 e)
  _ = 1:=by simp[S.sPt 0 0]
lemma varX0_le_four:S.vX<=4:=by
 unfold vX
 calc
  ∑ e:S.St,S.pT 0 0 e*(S.dx e-S.a0)^2
   ≤ ∑ e:S.St,S.pT 0 0 e*4:=by
    refine Am λ e _=>A2 ?_ (S.pTn 0 0 e);have b:|S.dx e-S.a0|<=2:=by
     calc
      |S.dx e-S.a0|<=|S.dx e|+|S.a0|:=abs_sub _ _
      _<=1+1:=Bv (S.hdx_le e) S.aA1
      _ = 2:=by norm_num
    have a:|S.dx e-S.a0|^2<=2^2:=FF (by linarith[AJ (S.dx e-S.a0)]) b;rw[DF] at a;linarith
  _ = 4:=by rw[<- Bk,S.sPt 0 0,Bf]
lemma varY0_le_one:S.vY<=1:=by
 unfold vY
 calc
  ∑ e:S.St,S.pT 0 0 e*(S.dy e)^2 ≤ ∑ e:S.St,S.pT 0 0 e*1:=by refine Am λ e _=>A2 ?_ (S.pTn 0 0 e);have h:=BS.mp (S.hdy_le e);nlinarith
  _ = 1:=by simp[S.sPt 0 0]
lemma vXn:0<=S.vX:=KY λ e _=>Dq (S.pTn 0 0 e) (AG _)
lemma varY0_nonneg:0<=S.vY:=KY λ e _=>Dq (S.pTn 0 0 e) (AG _)
def gPh:J:=S.Zt 0 0*H (-S.t0*S.a0+S.s0*S.m0)
lemma Ztilt_jensen_ge (h:S.mY 0 0=0) (a b:J):S.Zt 0 0*H (a*S.a0)<=S.Zt a b:=by
 have d:=S.zPs 0 0;have j:(1:J)≤∑ e:S.St,S.pT 0 0 e*H (a*(S.dx e-S.a0)+b*S.dy e):=by
  calc
   (1:J)=∑ e:S.St,S.pT 0 0 e*(1+(a*(S.dx e-S.a0)+b*S.dy e)):=by
    have f:(∑ e:S.St,S.pT 0 0 e*(1+(a*(S.dx e-S.a0)+b*S.dy e)))=(∑ e:S.St,S.pT 0 0 e)+a*((∑ e:S.St,S.pT 0 0 e*S.dx e)-S.a0*(∑ e:S.St,S.pT 0 0 e))+b*(∑ e:S.St,S.pT 0 0 e*S.dy e):=by
     have i:∀ e:S.St,S.pT 0 0 e*(1+(a*(S.dx e-S.a0)+b*S.dy e))=S.pT 0 0 e+a*(S.pT 0 0 e*S.dx e-S.a0*S.pT 0 0 e)+b*(S.pT 0 0 e*S.dy e):=λ e=>by ring
     simp_rw[i,AO,<- Ar,BJ,<- Ar]
    rw[f,S.sPt 0 0];change 1=1+a*(S.a0-S.a0*1)+b*S.mY 0 0;rw[h];ring
   _≤∑ e:S.St,S.pT 0 0 e*H (a*(S.dx e-S.a0)+b*S.dy e):=by refine Am λ e _=>A2 ?_ (S.pTn 0 0 e);linarith[HF (a*(S.dx e-S.a0)+b*S.dy e)]
 have c:=A2 j (FC d (Ap (a*S.a0))).le;rw[Bb,Ar] at c;refine c.trans_eq ?_;change _ = ∑ e:S.St,(S.lm e:J)*H ((S.t0+a)*S.dx e+b*S.dy e-S.s0*S.dc e);refine Ac rfl λ e _=>?_;unfold pT;have g:=d.ne';rw[show S.Zt 0 0*H (a*S.a0)*((S.lm e:J)*H ((S.t0+0)*S.dx e+0*S.dy e-S.s0*S.dc e)/S.Zt 0 0*H (a*(S.dx e-S.a0)+b*S.dy e))=(S.lm e:J)*(H (a*S.a0)*H ((S.t0+0)*S.dx e+0*S.dy e-S.s0*S.dc e)*H (a*(S.dx e-S.a0)+b*S.dy e)) by field_simp[g]];rw[<- Bp,<- Bp];congr 2;ring
lemma aES {u:J} (b:|u|<=1):|H u-(1+u)|<=u^2:=by have a:=N9 b (n:=2) (by norm_num);norm_num[A8,DP] at a;refine a.trans ?_;nlinarith[AG u]
lemma meanXY_linear_approx (z:S.mY 0 0=0) (t:∑ e:S.St,S.pT 0 0 e*S.dx e*S.dy e=0) {a b:J} (h8:|a|<=1/2) (h9:|b|<=1/2):|S.mX a b-(S.a0+S.vX*a)|<=50*(a^2+b^2)/\|S.mY a b-S.vY*b|<=50*(a^2+b^2):=by
 let u:S.St->J:=λ e=>a*S.dx e+b*S.dy e;have o:∀ e:S.St,|u e|≤1:=λ e=>by
  calc
   |a*S.dx e+b*S.dy e|<=|a*S.dx e|+|b*S.dy e|:=Ka _ _
   _ = |a| * |S.dx e|+|b| * |S.dy e|:=by rw[BD,BD]
   _<=(1/2)*1+(1/2)*1:=Bv (DX h8 (S.hdx_le e) (AJ _) (by norm_num))
    (DX h9 (S.hdy_le e) (AJ _) (by norm_num))
   _ = 1:=by norm_num
 have h0:∀ e:S.St,(u e)^2≤2*(a^2+b^2):=λ e=>by
  have hi:(S.dx e)^2<=1:=(by have h:=BS.mp (S.hdx_le e);nlinarith);have hj:(S.dy e)^2<=1:=(by have h:=BS.mp (S.hdy_le e);nlinarith);have h2:(a*S.dx e+b*S.dy e)^2<=2*((a*S.dx e)^2+(b*S.dy e)^2):=(by nlinarith[AG (a*S.dx e-b*S.dy e)]);have h3:(a*S.dx e)^2<=a^2:=(by rw[G3];nlinarith[AG a]);have h4:(b*S.dy e)^2<=b^2:=(by rw[G3];nlinarith[AG b]);linarith
 let c:S.St->J:=λ e=>H (u e)-(1+u e);have p:∀ e:S.St,|c e|≤2*(a^2+b^2):=λ e=>(aES (o e)).trans (h0 e);let k:J:=∑ e:S.St,S.pT 0 0 e*H (u e);have g:∀ e:S.St,S.pT a b e=S.pT 0 0 e*H (u e)/k:=(by intro e;have hc:=(S.zPs 0 0).ne';have hl:=(S.zPs a b).ne';have v:k=S.Zt a b/S.Zt 0 0:=(by dsimp only[k];simp only[pT];have i:∀ f:S.St,(S.lm f:J)*H ((S.t0+0)*S.dx f+0*S.dy f-S.s0*S.dc f)/S.Zt 0 0*H (u f)=((S.lm f:J)*H ((S.t0+a)*S.dx f+b*S.dy f-S.s0*S.dc f))/S.Zt 0 0:=(by intro f;rw[DL,AA,<- Bp];congr 3;dsimp only[u];ring);simp_rw[i,<- Gp];rfl);rw[v];unfold pT;rw[DL,AA,<- Bp];have h6:(S.t0+0)*S.dx e+0*S.dy e-S.s0*S.dc e+u e=(S.t0+a)*S.dx e+b*S.dy e-S.s0*S.dc e:=(by dsimp only[u];ring);rw[h6,div_div_div_cancel_right₀ hc]);have m:1/3<=k:=by
  have hd:∀ e:S.St,H (-1)≤ H (u e):=λ e=>Dk.mpr (BS.mp (o e)).1;have h1:H (-1)<=k:=by
   calc
    H (-1)=∑ e:S.St,S.pT 0 0 e*H (-1):=by rw[<- Bk,S.sPt 0 0,Bf]
    _<=k:=Am λ e _=>A2 (hd e) (S.pTn 0 0 e)
  have he:H 1<=3:=Real.exp_one_lt_d9.le.trans (by norm_num);have hk:(1/3:J)<=H (-1):=(by rw[LZ,No];exact inv_anti₀ (Ap 1) he);linarith
 have d:0< k:=(by linarith);let RZ:J:=∑ e:S.St,S.pT 0 0 e*c e;let Rx:J:=∑ e:S.St,S.pT 0 0 e*c e*S.dx e;let Ry:J:=∑ e:S.St,S.pT 0 0 e*c e*S.dy e;have n:|RZ|<=2*(a^2+b^2):=by
  calc
   |RZ|≤∑ e:S.St,|S.pT 0 0 e*c e|:=DV _ _
   _≤∑ e:S.St,S.pT 0 0 e*(2*(a^2+b^2)):=by refine Am λ e _=>?_;rw[BD,Bl (S.pTn 0 0 e)];exact A2 (p e) (S.pTn 0 0 e)
   _ = 2*(a^2+b^2):=by rw[<- Bk,S.sPt 0 0,Bf]
 have w:|Rx|<=2*(a^2+b^2):=by
  calc
   |Rx|≤∑ e:S.St,|S.pT 0 0 e*c e*S.dx e|:=DV _ _
   _≤∑ e:S.St,S.pT 0 0 e*(2*(a^2+b^2)):=by refine Am λ e _=>?_;rw[BD,BD,Bl (S.pTn 0 0 e)];have h1:|c e| * |S.dx e|<=2*(a^2+b^2)*1:=DX (p e) (S.hdx_le e) (AJ _) (by positivity);rw[AA];exact A2 (by linarith) (S.pTn 0 0 e)
   _ = 2*(a^2+b^2):=by rw[<- Bk,S.sPt 0 0,Bf]
 have x:|Ry|<=2*(a^2+b^2):=by
  calc
   |Ry|≤∑ e:S.St,|S.pT 0 0 e*c e*S.dy e|:=DV _ _
   _≤∑ e:S.St,S.pT 0 0 e*(2*(a^2+b^2)):=by refine Am λ e _=>?_;rw[BD,BD,Bl (S.pTn 0 0 e)];have h1:|c e| * |S.dy e|<=2*(a^2+b^2)*1:=DX (p e) (S.hdy_le e) (AJ _) (by positivity);rw[AA];exact A2 (by linarith) (S.pTn 0 0 e)
   _ = 2*(a^2+b^2):=by rw[<- Bk,S.sPt 0 0,Bf]
 have j:k=1+a*S.a0+RZ:=by
  have i:∀ e:S.St,S.pT 0 0 e*H (u e)=S.pT 0 0 e+a*(S.pT 0 0 e*S.dx e)+b*(S.pT 0 0 e*S.dy e)+S.pT 0 0 e*c e:=λ e=>by dsimp only[c,u];ring
  unfold k RZ;simp_rw[i,AO,<- Ar];rw[S.sPt 0 0];change 1+a*S.a0+b*S.mY 0 0+_ = _;rw[z];ring
 have h7:∑ e:S.St,S.pT 0 0 e*(S.dx e)^2=S.vX+S.a0^2:=by
  have i:∀ e:S.St,S.pT 0 0 e*(S.dx e-S.a0)^2=S.pT 0 0 e*(S.dx e)^2-2*S.a0*(S.pT 0 0 e*S.dx e)+S.a0^2*S.pT 0 0 e:=λ e=>by ring
  unfold vX;simp_rw[i,AO,BJ,<- Ar];rw[S.sPt 0 0];change _ = (_-2*S.a0*S.a0+S.a0^2*1)+S.a0^2;ring
 have q:S.mX a b*k=S.a0+a*(S.vX+S.a0^2)+Rx:=by
  unfold mX;simp_rw[g,DL,<- Gp];rw[div_mul_cancel₀ _ d.ne'];have i:∀ e:S.St,S.pT 0 0 e*H (u e)*S.dx e=S.pT 0 0 e*S.dx e+a*(S.pT 0 0 e*(S.dx e)^2)+b*(S.pT 0 0 e*S.dx e*S.dy e)+S.pT 0 0 e*c e*S.dx e:=λ e=>by dsimp only[c,u];ring
  simp_rw[i,AO,<- Ar];rw[h7,t];change S.a0+a*(S.vX+S.a0^2)+b*0+Rx=_;ring
 have r:S.mY a b*k=b*S.vY+Ry:=by
  unfold mY;simp_rw[g,DL,<- Gp];rw[div_mul_cancel₀ _ d.ne'];have i:∀ e:S.St,S.pT 0 0 e*H (u e)*S.dy e=S.pT 0 0 e*S.dy e+a*(S.pT 0 0 e*S.dx e*S.dy e)+b*(S.pT 0 0 e*(S.dy e)^2)+S.pT 0 0 e*c e*S.dy e:=λ e=>by dsimp only[c,u];ring
  simp_rw[i,AO,<- Ar];rw[t];change S.mY 0 0+a*0+b*S.vY+Ry=_;rw[z];ring
 constructor
 .
  have l:(S.mX a b-(S.a0+S.vX*a))*k=Rx-(S.a0+S.vX*a)*RZ-S.vX*S.a0*a^2:=(by rw[sub_mul,q,j];ring);have y:|S.a0+S.vX*a|<=3:=by
   calc
    |S.a0+S.vX*a|<=|S.a0|+|S.vX*a|:=Ka _ _
    _ = |S.a0|+S.vX*|a|:=by rw[BD,Bl S.vXn]
    _<=1+4*(1/2):=Bv S.aA1 (DX S.varX0_le_four h8 (AJ _) (by norm_num))
    _ = 3:=by norm_num
  have s:|(S.mX a b-(S.a0+S.vX*a))*k|<=12*(a^2+b^2):=by
   rw[l];have h1:|Rx-(S.a0+S.vX*a)*RZ-S.vX*S.a0*a^2| <=
    |Rx|+|(S.a0+S.vX*a)*RZ|+|S.vX*S.a0*a^2|:=by
    calc
     _<=|Rx-(S.a0+S.vX*a)*RZ|+|S.vX*S.a0*a^2|:=abs_sub _ _
     _<=|Rx|+|(S.a0+S.vX*a)*RZ|+|S.vX*S.a0*a^2|:=Bv (abs_sub _ _) FB
   have h2:|(S.a0+S.vX*a)*RZ|<=6*(a^2+b^2):=by
    rw[BD]
    calc
     |S.a0+S.vX*a| * |RZ|<=3*(2*(a^2+b^2)):=
      DX y n (AJ _) (by norm_num)
     _ = 6*(a^2+b^2):=by ring
   have h3:|S.vX*S.a0*a^2|<=4*(a^2+b^2):=(by rw[BD,BD,Bl S.vXn,Bl (AG a)];have hf:S.vX*|S.a0|<=4:=(by nlinarith[S.vXn,S.varX0_le_four,S.aA1]);nlinarith[AG a,AG b]);linarith[h1,w,h2,h3]
  rw[BD,BP d] at s;nlinarith[m,AJ (S.mX a b-(S.a0+S.vX*a))]
 .
  have l:(S.mY a b-S.vY*b)*k=Ry-S.vY*b*(a*S.a0+RZ):=(by rw[sub_mul,r,j];ring);have s:|(S.mY a b-S.vY*b)*k|<=10*(a^2+b^2):=by
   rw[l];have h1:|Ry-S.vY*b*(a*S.a0+RZ)| <=
    |Ry|+|S.vY*b*a*S.a0|+|S.vY*b*RZ|:=by
    have hg:Ry-S.vY*b*(a*S.a0+RZ)=(Ry-S.vY*b*a*S.a0)-S.vY*b*RZ:=(by ring);rw[hg]
    calc
     _<=|Ry-S.vY*b*a*S.a0|+|S.vY*b*RZ|:=abs_sub _ _
     _<=|Ry|+|S.vY*b*a*S.a0|+|S.vY*b*RZ|:=Bv (abs_sub _ _) FB
   have h2:|S.vY*b*a*S.a0|<=a^2+b^2:=(by rw[BD,BD,BD,Bl S.varY0_nonneg];have hh:|b| * |a|<=(a^2+b^2)/2:=(by have:0<=(|a|-|b|)^2:=AG _;rw[sub_sq,DF,DF] at this;linarith);have hf:S.vY*(|b| * |a|)*|S.a0|<=1*((a^2+b^2)/2)*1:=(by have h1':S.vY*(|b| * |a|)<=1*((a^2+b^2)/2):=DX S.varY0_le_one hh (by positivity) (by norm_num);exact DX h1' S.aA1 (AJ _) (by positivity));rw[AA S.vY];linarith[AG a,AG b]);have h3:|S.vY*b*RZ|<=2*(a^2+b^2):=(by rw[BD,BD,Bl S.varY0_nonneg];have h1':S.vY*|b|<=1*(1/2):=DX S.varY0_le_one h9 (AJ _) (by norm_num);have h2':S.vY*|b| * |RZ|<=(1/2)*(2*(a^2+b^2)):=DX (by linarith) n (AJ _) (by norm_num);linarith[AG a,AG b]);linarith[h1,x,h2,h3,AG a,AG b]
  rw[BD,BP d] at s;nlinarith[m,AJ (S.mY a b-S.vY*b)]
lemma fIC {p:S.St->J} (u:∀ e,0≤ p e) (a:∑ e,p e=1) (g:S.St->J) {B:J} (hB:0≤ B) (hg:∀ e,|g e|≤ B) (n:O) {t:J} (ht:0< t):
 let d:=∑ e,p e*g e
 ∑ w:I n->S.St,(∏ k:I n,p (w k))*(if t< |(∑ k:I n,g (w k))-(n:J)*d| then (1:J) else 0) ≤ (n:J)*B^2/t^2:=by
 intro d;let f:S.St->J:=λ e=>g e-d;have o:∑ e:S.St,p e*f e=0:=(by simp only[f,mul_sub,BJ,<- Bk,a,Bf,d,M6]);have v:∑ e:S.St,p e*(f e)^2≤ B^2:=by
  have h7:∀ e:S.St,p e*(f e)^2=p e*(g e)^2-2*d*(p e*g e)+d^2*p e:=λ e=>by dsimp only[f];ring
  simp_rw[h7,AO,BJ,<- Ar,a,Bb];have hf:∑ e:S.St,p e*(g e)^2≤ B^2:=by
   calc
    ∑ e:S.St,p e*(g e)^2≤∑ e:S.St,p e*B^2:=by refine Am λ e _=>A2 ?_ (u e);rw[<- DF];exact FF (by linarith[AJ (g e)]) (hg e)
    _ = B^2:=by rw[<- Bk,a,Bf]
  have h6:0<=d^2:=AG d;change ∑ e,p e*(g e)^2-2*d*d+d^2≤ B^2;linarith
 have q:∀(T:F (I n)),∑ w:↥T->S.St,(∏ k:↥T,p (w k))=1:=λ T=>by
  rw[<- He (λ(_:↥T) (e:S.St)=>p e)];simp[a]
 have h:∀ i j:I n,∑ w:I n->S.St,(∏ k:I n,p (w k))*(f (w i)*f (w j))=if i=j then ∑ e:S.St,p e*(f e)^2 else 0:=(by intro i j;split_ifs with y;{subst y;have b:∀ w:I n->S.St,(∏ k:I n,p (w k))*(f (w i)*f (w i))=∏ k:I n,(if k=i then p (w k)*(f (w k))^2 else p (w k)):=(by intro w;rw[Li,Finset.filter_eq' U i];simp only[T0,↓reduceIte,Ko];rw[<- Al U (λ k=>p (w k)) (T0 i)];have z:U.filter (λ k:I n=>k≠ i)=U.erase i:=(by ext k;simp[AX]);rw[z];ring);simp_rw[b];rw[<- He (λ(k:I n) (e:S.St)=>if k=i then p e*(f e)^2 else p e)];rw[<- Al U _ (T0 i)];simp only[↓reduceIte];have h0:∏ k∈U.erase i,∑ e:S.St,(if k=i then p e*(f e)^2 else p e)=1:=(by refine DC λ k hk=>?_;simp only[AX] at hk;simp[hk.1,a]);rw[h0,Bb]};{have b:∀ w:I n->S.St,(∏ k:I n,p (w k))*(f (w i)*f (w j))=∏ k:I n,(if k=i then p (w k)*f (w k) else if k=j then p (w k)*f (w k) else p (w k)):=(by intro w;have h1:=Al U (λ k=>p (w k)) (T0 i);have h2:=Al (U.erase i) (λ k=>p (w k)) (AX.mpr ⟨H1 y,T0 j⟩);have h3:=Al U (λ k=>if k=i then p (w k)*f (w k) else if k=j then p (w k)*f (w k) else p (w k)) (T0 i);have h4:=Al (U.erase i) (λ k=>if k=i then p (w k)*f (w k) else if k=j then p (w k)*f (w k) else p (w k)) (AX.mpr ⟨H1 y,T0 j⟩);simp only[↓reduceIte,H1 y] at h3 h4;rw[<- h3,<- h4,<- h1,<- h2];have l:∏ x∈(U.erase i).erase j,(if x=i then p (w x)*f (w x) else if x=j then p (w x)*f (w x) else p (w x))=∏ x∈(U.erase i).erase j,p (w x):=(by refine A9 rfl λ x hx=>?_;simp only[AX] at hx;simp[hx.1,hx.2.1]);rw[l];ring);simp_rw[b];rw[<- He (λ(k:I n) (e:S.St)=>if k=i then p e*f e else if k=j then p e*f e else p e)];rw[<- Al U _ (T0 i)];simp[o]});have m:∑ w:I n->S.St,(∏ k:I n,p (w k))*((∑ k:I n,g (w k))-(n:J)*d)^2 ≤ (n:J)*B^2:=(by have h5:∀ w:I n->S.St,(∑ k:I n,g (w k))-(n:J)*d=∑ k:I n,f (w k):=(by intro w;simp[f,BJ]);have h8:∀ w:I n->S.St,(∑ k:I n,f (w k))^2=(∑ k:I n,f (w k))*(∑ k:I n,f (w k)):=λ w=>sq _;simp_rw[h5,h8,Mn,Ar];rw[Lg];simp_rw[Lg (s:=U (α:=I n->S.St)),h];simp only[Finset.sum_ite_eq,T0,↓reduceIte,B8,Be,Bd,BM];exact A2 v (B2 n));have r:t^2*(∑ w:I n->S.St,(∏ k:I n,p (w k))*(if t< |(∑ k:I n,g (w k))-(n:J)*d| then (1:J) else 0)) ≤ ∑ w:I n->S.St,(∏ k:I n,p (w k))*((∑ k:I n,g (w k))-(n:J)*d)^2:=(by rw[Ar];refine Am λ w _=>?_;have c:0≤∏ k:I n,p (w k):=F1 λ k _=>u (w k);split_ifs with h9;{rw[Bb,Bq (t^2)];refine A2 ?_ c;rw[<- DF (∑ k:I n,g (w k)-(n:J)*d)];exact Fd ht.le h9.le 2};{rw[GG,GG];exact Dq c (AG _)});rw[DN (HK ht),Bq];exact r.trans m
lemma eSB (hB:S.mY 0 0=0) (hN:∑ e:S.St,S.pT 0 0 e*S.dx e*S.dy e=0) (kd:∀ f g,S.mC f g=S.m0) (h9:0< S.vX) (ha:0< S.vY) (hO:0< S.a0) (k5:1< S.gPh) (k7:S.m0/S.a0<1271/1000):∃ n:O,100≤ n/\(S.m0+25/K n)/S.a0<12715/10000/\∀(x0 y0 c:J),|x0|≤5*K n->|y0|≤5*K n->|c|≤ K n->2≤∑ w:I n->S.St,(∏ k:I n,(S.lm (w k):J))*(if |x0+(∑ k:I n,S.dx (w k))-(n:J)*S.a0|≤5*K n/\|y0+(∑ k:I n,S.dy (w k))-c|≤5*K n/\|(∑ k:I n,S.dc (w k))-(n:J)*S.m0|≤25*K n then (1:J) else 0):=by
 let C1:J:=5/S.vX+6/S.vY+1;have hS:0< C1:=(by positivity);let j:J:=50*((5/S.vX)^2+(6/S.vY)^2);let h:J:=10*S.t0+25*S.s0+10*(5/S.vX)+11*(6/S.vY)+1;have hC:0< h:=(by have:=S.ht0_pos;have:=S.hs0_pos;positivity);have h0:0< Dt S.gPh:=Real.log_pos k5;let d:J:=max 10 (max (2*C1) (max j
  (max (25/(S.a0*(12715/10000-S.m0/S.a0))) ((h+10)/Dt S.gPh))))
 let n:O:=FQ (d^2)+1;have hT:10<=d:=Dz _ _;have h4:0< d:=(by linarith);have o:d<=K n:=by
  have l:d^2<=(n:J):=(by have:d^2<=(FQ (d^2):J):=G4 _;dsimp only[n];push_cast;linarith)
  calc
   d=K (d^2):=(G5 h4.le).symm
   _<=K n:=FO l
 have hb:100<=n:=(by have:(100:J)<=(n:J):=(by have l:(10:J)^2<=d^2:=(by nlinarith);have h2:d^2<=(n:J):=(by have:=G4 (d^2);dsimp only[n];push_cast;linarith);linarith);exact_mod_cast this);have b:0< K n:=AV h4 o;have a:(0:J)<(n:J):=(by exact_mod_cast (by omega:0< n));refine⟨n,hb,?_,?_⟩
 .
  have hc:0<12715/10000-S.m0/S.a0:=(by linarith);have hq:25/(S.a0*(12715/10000-S.m0/S.a0))< K n:=by
   have kf:25/(S.a0*(12715/10000-S.m0/S.a0))<=d:=(Dz _ _).trans ((BN _ _).trans ((BN _ _).trans (BN _ _)));have k6:d< K n:=by
    have l:d^2<(n:J):=(by have:=G4 (d^2);dsimp only[n];push_cast;linarith)
    calc
     d=K (d^2):=(G5 h4.le).symm
     _< K n:=L3 (AG _) l
   linarith
  have kg:25/K n< S.a0*(12715/10000-S.m0/S.a0):=(by rw[div_lt_iff₀ b];have l:=(div_lt_iff₀ (FC hO hc)).mp hq;linarith);rw[div_lt_iff₀ hO];have h2:S.a0*(12715/10000-S.m0/S.a0)=12715/10000*S.a0-S.m0:=(by field_simp[hO.ne']);linarith
 .
  intro x0 y0 c k2 k3 hp;let f:J:=-x0/((n:J)*S.vX);let g:J:=(c-y0)/((n:J)*S.vY);have r:|f|<=(5/S.vX)/K n:=by
   dsimp only[f];rw[abs_div,Nq,BP (FC a h9)];have k8:(n:J)=K n*K n:=(Fz a.le).symm;rw[div_le_div_iff₀ (FC a h9) b]
   calc
    |x0| * K n<=(5*K n)*K n:=Aa k2 b.le
    _ = 5*(n:J):=by rw[AA,Fz a.le]
    _ = (5/S.vX)*((n:J)*S.vX):=by field_simp[h9.ne']
  have s:|g|<=(6/S.vY)/K n:=by
   dsimp only[g];rw[abs_div,BP (FC a ha)];have hl:|c-y0|<=6*K n:=by
    calc
     |c-y0|<=|c|+|y0|:=abs_sub _ _
     _<=K n+5*K n:=Bv hp k3
     _ = 6*K n:=by ring
   rw[div_le_div_iff₀ (FC a ha) b]
   calc
    |c-y0| * K n<=(6*K n)*K n:=Aa hl b.le
    _ = 6*(n:J):=by rw[AA,Fz a.le]
    _ = (6/S.vY)*((n:J)*S.vY):=by field_simp[ha.ne']
  have ke:2*C1<=K n:=((Dz _ _).trans (BN _ _)).trans o;have hd:|f|<=1/2:=(by refine r.trans ?_;rw[BT b];have:5/S.vX<=C1:=(by dsimp only[C1];linarith[Hm (by norm_num:(0:J)<6) ha]);linarith);have he:|g|<=1/2:=(by refine s.trans ?_;rw[BT b];have:6/S.vY<=C1:=(by dsimp only[C1];linarith[Hm (by norm_num:(0:J)<5) h9]);linarith);have hz:=S.meanXY_linear_approx hB hN hd he;have hm:50*(f^2+g^2)<=j/(n:J):=(by have kh:f^2<=(5/S.vX)^2/(n:J):=(by rw[<- DF];have:=FF (by linarith[AJ f]) r;rwa[Lx,H7 a.le] at this);have ki:g^2<=(6/S.vY)^2/(n:J):=(by rw[<- DF];have:=FF (by linarith[AJ g]) s;rwa[Lx,H7 a.le] at this);dsimp only[j];rw[mul_div_assoc,add_div,K2];linarith);have t:j<=K n:=((Dz _ _).trans ((BN _ _).trans (BN _ _))).trans o;have v:|x0+(n:J)*S.mX f g-(n:J)*S.a0|<=K n:=by
   have hD:x0+(n:J)*S.mX f g-(n:J)*S.a0=(n:J)*(S.mX f g-(S.a0+S.vX*f)):=(by dsimp only[f];field_simp[a.ne',h9.ne'];ring);rw[hD,BD,BP a]
   calc
    (n:J)*|S.mX f g-(S.a0+S.vX*f)| <= (n:J)*(j/(n:J)):=A2 (hz.1.trans hm) a.le
    _ = j:=mul_div_cancel₀ _ a.ne'
    _<=K n:=t
  have x:|y0+(n:J)*S.mY f g-c|<=K n:=by
   have hD:y0+(n:J)*S.mY f g-c=(n:J)*(S.mY f g-S.vY*g):=(by dsimp only[g];field_simp[a.ne',ha.ne'];ring);rw[hD,BD,BP a]
   calc
    (n:J)*|S.mY f g-S.vY*g| <= (n:J)*(j/(n:J)):=A2 (hz.2.trans hm) a.le
    _ = j:=mul_div_cancel₀ _ a.ne'
    _<=K n:=t
  let p:=S.pT f g;have u:∀ e,0≤ p e:=S.pTn f g;have q:∑ e,p e=1:=S.sPt f g;have hU:=S.fIC u q S.dx (by norm_num) S.hdx_le n (by positivity:0<4*K n);have hV:=S.fIC u q S.dy (by norm_num) S.hdy_le n (by positivity:0<4*K n);have hW:=S.fIC u q S.dc (B:=8) (by norm_num)
   (λ e=>by rw[Bl (S.hdc_nn e)];exact S.hdc_le e) n (by positivity:0<25*K n)
  have hf:∑ w:I n->S.St,(∏ k:I n,p (w k))=1:=(by rw[<- He (λ(_:I n) (e:S.St)=>p e)];simp[q]);let i (w:I n->S.St):Prop:=
   |x0+(∑ k:I n,S.dx (w k))-(n:J)*S.a0|≤5*K n/\
   |y0+(∑ k:I n,S.dy (w k))-c|≤5*K n/\
   |(∑ k:I n,S.dc (w k))-(n:J)*S.m0|≤25*K n
  have y:3/4≤∑ w:I n->S.St,(∏ k:I n,p (w k))*(if i w then (1:J) else 0):=by
   have hr:∀ w:I n->S.St,(1:J)-(if i w then (1:J) else 0) <=(if 4*K n< |(∑ k:I n,S.dx (w k))-(n:J)*S.mX f g| then (1:J) else 0)+(if 4*K n< |(∑ k:I n,S.dy (w k))-(n:J)*S.mY f g| then (1:J) else 0)+(if 25*K n< |(∑ k:I n,S.dc (w k))-(n:J)*S.mC f g| then (1:J) else 0):=by
    intro w;by_cases hg:i w;{simp only[hg,↓reduceIte,M6];split_ifs<;>norm_num}
    .
     simp only[hg,↓reduceIte,KG];by_contra hlt;push Not at hlt;have hE:|(∑ k:I n,S.dx (w k))-(n:J)*S.mX f g|≤4*K n:=(by by_contra l;push Not at l;have hF:(if 4*K n< |(∑ k:I n,S.dx (w k))-(n:J)*S.mX f g| then (1:J) else 0)=1:=Fl l;rw[hF] at hlt;split_ifs at hlt<;>linarith);have hG:|(∑ k:I n,S.dy (w k))-(n:J)*S.mY f g|≤4*K n:=(by by_contra l;push Not at l;have hH:(if 4*K n< |(∑ k:I n,S.dy (w k))-(n:J)*S.mY f g| then (1:J) else 0)=1:=Fl l;rw[hH] at hlt;split_ifs at hlt<;>linarith);have hI:|(∑ k:I n,S.dc (w k))-(n:J)*S.mC f g|≤25*K n:=(by by_contra l;push Not at l;have hJ:(if 25*K n< |(∑ k:I n,S.dc (w k))-(n:J)*S.mC f g| then (1:J) else 0)=1:=Fl l;rw[hJ] at hlt;split_ifs at hlt<;>linarith);apply hg;refine⟨?_,?_,?_⟩
     .
      calc
       |x0+(∑ k:I n,S.dx (w k))-(n:J)*S.a0|
        = |((∑ k:I n,S.dx (w k))-(n:J)*S.mX f g)+(x0+(n:J)*S.mX f g-(n:J)*S.a0)|:=by ring_nf
       _≤|(∑ k:I n,S.dx (w k))-(n:J)*S.mX f g| +
        |x0+(n:J)*S.mX f g-(n:J)*S.a0|:=Ka _ _
       _<=4*K n+K n:=Bv hE v
       _ = 5*K n:=by ring
     .
      calc
       |y0+(∑ k:I n,S.dy (w k))-c|
        = |((∑ k:I n,S.dy (w k))-(n:J)*S.mY f g)+(y0+(n:J)*S.mY f g-c)|:=by ring_nf
       _≤|(∑ k:I n,S.dy (w k))-(n:J)*S.mY f g| +
        |y0+(n:J)*S.mY f g-c|:=Ka _ _
       _<=4*K n+K n:=Bv hG x
       _ = 5*K n:=by ring
     {rwa[kd f g] at hI}
   have hQ:1-(∑ w:I n->S.St,(∏ k:I n,p (w k))*(if i w then (1:J) else 0)) ≤ (n:J)*1^2/(4*K n)^2+(n:J)*1^2/(4*K n)^2+(n:J)*8^2/(25*K n)^2:=by
    calc
     1-(∑ w:I n->S.St,(∏ k:I n,p (w k))*(if i w then (1:J) else 0)) = ∑ w:I n->S.St,(∏ k:I n,p (w k))*(1-(if i w then (1:J) else 0)):=by simp_rw[mul_sub,Bb,BJ,hf]
     _≤∑ w:I n->S.St,(∏ k:I n,p (w k))*((if 4*K n< |(∑ k:I n,S.dx (w k))-(n:J)*S.mX f g| then (1:J) else 0)+(if 4*K n< |(∑ k:I n,S.dy (w k))-(n:J)*S.mY f g| then (1:J) else 0)+(if 25*K n< |(∑ k:I n,S.dc (w k))-(n:J)*S.mC f g| then (1:J) else 0)):=by refine Am λ w _=>A2 (hr w) (F1 λ k _=>u (w k))
     _<=_:=by simp_rw[K2,AO];exact Bv (Bv hU hV) hW
   have k9:(n:J)*1^2/(4*K n)^2+(n:J)*1^2/(4*K n)^2+(n:J)*8^2/(25*K n)^2<=1/4:=(by rw[G3,G3,H7 a.le];have hn:=a.ne';have l:(n:J)*1^2/(4^2*(n:J))=1/16:=(by field_simp[hn];norm_num);have h2:(n:J)*8^2/(25^2*(n:J))=64/625:=(by field_simp[hn];norm_num);rw[l,h2];norm_num);linarith
  have ka:∀ w:I n->S.St,(∏ k:I n,(S.lm (w k):J))=(S.Zt f g)^n*(∏ k:I n,p (w k))*H (-((S.t0+f)*(∑ k:I n,S.dx (w k))+g*(∑ k:I n,S.dy (w k)) - S.s0*(∑ k:I n,S.dc (w k)))):=by
   intro w;have hK:=(S.zPs f g).ne';have l:∏ k:I n,p (w k)=(∏ k:I n,(S.lm (w k):J))*H ((S.t0+f)*(∑ k:I n,S.dx (w k))+g*(∑ k:I n,S.dy (w k)) - S.s0*(∑ k:I n,S.dc (w k)))/(S.Zt f g)^n:=(by unfold p pT;rw[GV,D9,Be,Bd,BQ,<- LY];congr 2;congr 1;simp only[BJ,AO,<- Ar]);rw[l];have kb:(S.Zt f g)^n≠0:=pow_ne_zero n hK
   calc
    (∏ k:I n,(S.lm (w k):J)) = (∏ k:I n,(S.lm (w k):J))*(H ((S.t0+f)*(∑ k:I n,S.dx (w k))+g*(∑ k:I n,S.dy (w k)) - S.s0*(∑ k:I n,S.dc (w k)))*H (-((S.t0+f)*(∑ k:I n,S.dx (w k))+g*(∑ k:I n,S.dy (w k)) - S.s0*(∑ k:I n,S.dc (w k))))):=by rw[<- Bp,add_neg_cancel,Ho,Bb]
    _ = _:=by field_simp[kb]
  have h6:∀ w:I n->S.St,i w->S.gPh^n*H (-h*K n) <=(S.Zt f g)^n*H (-((S.t0+f)*(∑ k:I n,S.dx (w k))+g*(∑ k:I n,S.dy (w k)) - S.s0*(∑ k:I n,S.dc (w k)))):=by
   intro w hw;have hX:(S.Zt 0 0)^n*H ((n:J)*(f*S.a0))<=(S.Zt f g)^n:=(by have l:=Fd (FC (S.zPs 0 0) (Ap _)).le (S.Ztilt_jensen_ge hB f g) n;rwa[G3,<- D7] at l);have hh:S.gPh^n=(S.Zt 0 0)^n*H ((n:J)*(-S.t0*S.a0+S.s0*S.m0)):=(by unfold gPh;rw[G3,<- D7]);rw[hh,AA,<- Bp];refine KH ?_ (Aa hX (Ap _).le);rw[AA,<- Bp];refine A2 (Dk.mpr ?_) (HC (S.zPs 0 0).le n);let z:J:=(∑ k:I n,S.dx (w k))-(n:J)*S.a0;let h7:J:=∑ k:I n,S.dy (w k);let hs:J:=(∑ k:I n,S.dc (w k))-(n:J)*S.m0;have hA:|z|<=10*K n:=by
    calc
     |z|=|(x0+(∑ k:I n,S.dx (w k))-(n:J)*S.a0)-x0|:=by dsimp only[z];ring_nf
     _≤|x0+(∑ k:I n,S.dx (w k))-(n:J)*S.a0|+|x0|:=abs_sub _ _
     _<=5*K n+5*K n:=Bv hw.1 k2
     _ = 10*K n:=by ring
   have hY:|h7|<=11*K n:=by
    calc
     |h7|=|(y0+(∑ k:I n,S.dy (w k))-c)+(c-y0)|:=by dsimp only[h7];ring_nf
     _≤|y0+(∑ k:I n,S.dy (w k))-c|+|c-y0|:=Ka _ _
     _<=5*K n+(|c|+|y0|):=Bv hw.2.1 (abs_sub _ _)
     _<=5*K n+(K n+5*K n):=Bv FB (Bv hp k3)
     _ = 11*K n:=by ring
   have hZ:|hs|<=25*K n:=hw.2.2;have ho:(n:J)*(f*S.a0)+-((S.t0+f)*(∑ k:I n,S.dx (w k))+g*(∑ k:I n,S.dy (w k)) - S.s0*(∑ k:I n,S.dc (w k)))=(n:J)*(-S.t0*S.a0+S.s0*S.m0)-S.t0*z-f*z-g*h7+S.s0*hs:=(by dsimp only[z,h7,hs];ring);rw[ho];have hL:-S.t0*z>=-(10*S.t0*K n):=(by have l:=A2 (BS.mp hA).2 S.ht0_pos.le;linarith);have hM:S.s0*hs>=-(25*S.s0*K n):=(by have l:=A2 (BS.mp hZ).1 S.hs0_pos.le;linarith);have ht:-(f*z)>=-(10*(5/S.vX)):=by
    have l:|f*z|<=10*(5/S.vX):=by
     rw[BD]
     calc
      |f| * |z|<=((5/S.vX)/K n)*(10*K n):=
       DX r hA (AJ _) (Gl (Gl (by norm_num) h9.le) b.le)
      _ = 10*(5/S.vX):=by rw[Bq (10:J),<- AA,div_mul_cancel₀ _ b.ne',Bq]
    linarith[(BS.mp l).2]
   have hu:-(g*h7)>=-(11*(6/S.vY)):=by
    have l:|g*h7|<=11*(6/S.vY):=by
     rw[BD]
     calc
      |g| * |h7|<=((6/S.vY)/K n)*(11*K n):=
       DX s hY (AJ _) (Gl (Gl (by norm_num) ha.le) b.le)
      _ = 11*(6/S.vY):=by rw[Bq (11:J),<- AA,div_mul_cancel₀ _ b.ne',Bq]
    linarith[(BS.mp l).2]
   have m:1<=K n:=(by linarith);have hv:10*(5/S.vX)<=10*(5/S.vX)*K n:=le_mul_of_one_le_right (Dq (by norm_num) (Gl (by norm_num) h9.le)) m;have hx:11*(6/S.vY)<=11*(6/S.vY)*K n:=le_mul_of_one_le_right (Dq (by norm_num) (Gl (by norm_num) ha.le)) m;dsimp only[h];linarith[hL,hM,ht,hu,hv,hx,b]
  have hi:(3/4:J)*(S.gPh^n*H (-h*K n)) <=∑ w:I n->S.St,(∏ k:I n,(S.lm (w k):J))*(if i w then (1:J) else 0):=by
   calc
    (3/4:J)*(S.gPh^n*H (-h*K n)) ≤ (∑ w:I n->S.St,(∏ k:I n,p (w k))*(if i w then (1:J) else 0))*(S.gPh^n*H (-h*K n)):=Aa y (by positivity)
    _ = ∑ w:I n->S.St,(S.gPh^n*H (-h*K n))*(∏ k:I n,p (w k))*(if i w then (1:J) else 0):=by rw[Bk];refine Ac rfl λ w _=>by ring
    _≤∑ w:I n->S.St,(∏ k:I n,(S.lm (w k):J))*(if i w then (1:J) else 0):=by refine Am λ w _=>?_;split_ifs with hw;{rw[Bb,Bb,ka w];have hj:0≤∏ k:I n,p (w k):=F1 λ k _=>u (w k);have l:=Aa (h6 w hw) hj;rw[mul_right_comm (S.Zt f g^n)] at l;exact l};{simp}
  refine KH ?_ hi;have hy:(h+10)/Dt S.gPh<=K n:=((BN _ _).trans ((BN _ _).trans ((BN _ _).trans (BN _ _)))).trans o;have hR:(10:J)+h*K n<=(n:J)*Dt S.gPh:=(by have l:h+10<=K n*Dt S.gPh:=(BT h0).mp hy;have h2:=Aa l b.le;have h3:K n*Dt S.gPh*K n=(n:J)*Dt S.gPh:=(by rw[Bq (K n*Dt S.gPh),<- AA,Fz a.le]);rw[h3] at h2;have m:1<=K n:=(by linarith);have kc:(10:J)<=10*K n:=le_mul_of_one_le_right (by norm_num) m;linarith[h2,kc]);have hk:S.gPh^n=H ((n:J)*Dt S.gPh):=(by conv_lhs=>rw[<- Nu (by linarith:0< S.gPh),<- D7]);rw[hk,<- Bp];have k0:(8/3:J)<=H 10:=(by have:=HF (10:J);linarith);have k1:H 10<=H ((n:J)*Dt S.gPh+-h*K n):=Dk.mpr (by linarith);linarith
end q8
def sT (St:Type):O->Type
 | 0=>PUnit
 | d+1=>St->X (sT St d)
abbrev sT.leaf {St:Type}:sT St 0:=PUnit.unit
abbrev sT.node {St:Type} {d:O} (a:St->X (sT St d)):sT St (d+1):=a
def sT.cast {St:Type} {a b:O} (h:a=b) (T:sT St a):sT St b:=h ▸ T
@[simp] lemma sT.cRf {St:Type} {a:O} (T:sT St a):sT.cast rfl T=T:=rfl
@[simp] lemma sT.cCs {St:Type} {a b c:O} (h1:a=b) (h2:b=c) (T:sT St a):sT.cast h2 (sT.cast h1 T)=sT.cast (h1.trans h2) T:=by subst h1;subst h2;rfl
instance instSubsingletonStepTreeZero {St:Type}:Subsingleton (sT St 0):=
 inferInstanceAs (Subsingleton PUnit)
instance instCountableStepTree {St:Type} [Dx St]:∀ d:O,G9 (sT St d)
 | 0=>inferInstanceAs (G9 PUnit)
 | d+1=>by
  have:G9 (sT St d):=instCountableStepTree d
  exact inferInstanceAs (G9 (St->X (sT St d)))
lemma wQ {α b:Type*} [Kk b] (s:F b) (f:b->α->Y):(∑' a:α,∑ i∈s,f i a)=∑ i∈s,∑' a:α,f i a:=by
 induction s using Finset.induction with
 | empty=>simp
 | insert i s hi ih=>simp_rw[Fe hi];rw[Gu,ih]
def qd {St:Type} [Dx St] (lm:St->A):(d:O)->sT St d->Y
 | 0,_=>1
 | d+1,ch=>∏ e:St,N (lm e) {(ch e).length}*(ch e).foldr (λ t a=>qd lm d t*a) 1
lemma eZ {St:Type} [Dx St] (c:St->A) {a b:O} (h:a=b) (T:sT St a):qd c b (sT.cast h T)=qd c a T:=by subst h;rfl
lemma ez {α:Type*} [G9 α] (p:α->Y) (n:∑' x:α,p x=1) (k:O):(∑' (l:{l:X α // l.length=k}),l.1.foldr (λ t c=>p t*c) 1)=1:=by
 let e:(I k->α) ≃ {l:X α // l.length=k}:=
  {
   toFun:=λ f=>⟨Bs f,Ba⟩
   invFun:=λ⟨l,hl⟩ i=>l.get (i.cast hl.symm)
   left_inv:=λ f=>by funext i;simp
   right_inv:=λ⟨l,hl⟩=>by
    apply AN;apply HJ (by simp[hl]);intro i h j;simp }
 rw[<- BE e];have b:∀ f:I k->α,(Bs f).foldr (λ t c=>p t*c) 1=∏ i:I k,p (f i):=by
  intro f;clear e
  induction k with
  | zero=>simp
  | succ k ih=>rw[HS,Dm,D4,ih (λ i=>f i.succ)]
 simp_rw[e,GQ,b];clear e b
 induction k with
 | zero=>rw[Gc (Ll:I 0->α) (λ x m=>Di (BO x _) m)];simp
 | succ k ih=>
  let d:(I (k+1)->α) ≃ α×(I k->α):=
   {
    toFun:=λ f=>(f 0,λ i=>f i.succ)
    invFun:=λ⟨a,g⟩=>Gh a g
    left_inv:=λ f=>by funext i;refine LX ?_ ?_ i<;>simp
    right_inv:=λ⟨a,g⟩=>by simp }
  rw[<- BE d.symm];simp only[d,BK,D4,LN,LO];rw[Mg];dsimp only;simp_rw[AU,ih,Bb,n]
lemma zt {α:Type*} [G9 α] (r:A) (p:α->Y) (f:∑' x:α,p x=1):(∑' l:X α,N r {l.length}*l.foldr (λ t a=>p t*a) 1)=1:=by
 let e:X α ≃ Σ k:O,{l:X α // l.length=k}:=
  {
   toFun:=λ l=>⟨l.length,⟨l,rfl⟩⟩
   invFun:=λ⟨_,l⟩=>l.1
   left_inv:=λ _=>rfl
   right_inv:=λ⟨_,⟨_,rfl⟩⟩=>rfl }
 rw[<- BE e.symm,Fh];dsimp only[e,BK];have b:∀ k:O,(∑' l:{l:X α // l.length=k},N r {l.1.length}*l.1.foldr (λ t a=>p t*a) 1)=N r {k}:=by
  intro k;have c:∀ l:{l:X α // l.length=k},N r {l.1.length}*l.1.foldr (λ t a=>p t*a) 1=N r {k}*l.1.foldr (λ t a=>p t*a) 1:=λ l=>by rw[l.2]
  simp_rw[c,AU,ez p f k,Bb]
 simp_rw[b];rw[<- Fm (λ i j d=>Fw.mpr d) (λ _=>Ae _)];have:(⋃ k:O,({k}:Set O))=Ay:=(by ext x;simp);rw[this,BH]
lemma we {b α:Type*} [Dx b] [G9 α] (f:b->α->Y):(∑' (x:b->α),∏ i:b,f i (x i))=∏ i:b,∑' a:α,f i a:=by
 have d:∀(m:O) (g:I m->α->Y),(∑' (y:I m->α),∏ k:I m,g k (y k))=∏ k:I m,∑' a:α,g k a:=by
  intro m
  induction m with
  | zero=>intro g;rw[Gc (Ll:I 0->α) (λ x n=>Di (BO x _) n)];simp
  | succ m ih=>
   intro g;let l:(I (m+1)->α) ≃ α×(I m->α):=
    {
     toFun:=λ y=>(y 0,λ k=>y k.succ)
     invFun:=λ⟨a,h⟩=>Gh a h
     left_inv:=λ y=>by funext k;refine LX ?_ ?_ k<;>simp
     right_inv:=λ⟨a,h⟩=>by simp }
   rw[<- BE l.symm];simp only[l,BK,D4,LN,LO];rw[Mg];dsimp only;simp_rw[AU,ih (λ k=>g k.succ)];rw[Fn]
 let e:=My b;let c:(b->α) ≃ (I (AR b)->α):=
  {
   toFun:=λ x k=>x (e.symm k)
   invFun:=λ y i=>y (e i)
   left_inv:=λ x=>by funext i;simp
   right_inv:=λ y=>by funext k;simp }
 rw[<- BE c.symm];have j:∀ y:I (AR b)->α,(∏ i:b,f i (c.symm y i))=∏ k:I (AR b),f (e.symm k) (y k):=(by intro y;rw[<- Ge e.symm];simp[c]);simp_rw[j,<- Ge e.symm];exact d (AR b) (λ k=>f (e.symm k))
lemma wE {St:Type} [Dx St] (b:St->A) (d:O):∑' T:sT St d,qd b d T=1:=by
 induction d with
 | zero=>rw[Gc (sT.leaf:sT St 0) (λ x c=>Di (BO x _) c)];rfl
 | succ d ih=>change (∑' ch:St->X (sT St d),∏ e:St,N (b e) {(ch e).length}*(ch e).foldr (λ t a=>qd b d t*a) 1)=1;rw[we (f:=λ(e:St) (l:X (sT St d))=>N (b e) {l.length}*l.foldr (λ t a=>qd b d t*a) 1)];refine DC λ e _=>?_;exact zt (b e) (qd b d) ih
def w1 {St:Type} [Dx St]:(d:O)->sT St d->O
 | 0,_=>1
 | d+1,ch=>∑ e:St,((ch e).map (w1 d)).sum
lemma zu {α:Type*} [G9 α] (r:A) (p:α->Y) (w:∑' x:α,p x=1) (g:α->Y):(∑' l:X α,(N r {l.length}*l.foldr (λ t b=>p t*b) 1)*(l.map g).sum)=(r:Y)*∑' x:α,p x*g x:=by
 let e:X α ≃ Σ k:O,{l:X α // l.length=k}:=
  {
   toFun:=λ l=>⟨l.length,⟨l,rfl⟩⟩
   invFun:=λ⟨_,l⟩=>l.1
   left_inv:=λ _=>rfl
   right_inv:=λ⟨_,⟨_,rfl⟩⟩=>rfl }
 rw[<- BE e.symm,Fh];dsimp only[e,BK];have h:∀ k:O,(∑' l:{l:X α // l.length=k},(N r {l.1.length}*l.1.foldr (λ t b=>p t*b) 1)*(l.1.map g).sum)=N r {k}*((k:Y)*∑' x:α,p x*g x):=by
  intro k;have d:∀ l:{l:X α // l.length=k},(N r {l.1.length}*l.1.foldr (λ t b=>p t*b) 1)*(l.1.map g).sum=N r {k}*(l.1.foldr (λ t b=>p t*b) 1*(l.1.map g).sum):=λ l=>by rw[l.2,AA]
  simp_rw[d,AU];congr 1;let s:(I k->α) ≃ {l:X α // l.length=k}:=
   {
    toFun:=λ f=>⟨Bs f,Ba⟩
    invFun:=λ⟨l,hl⟩ i=>l.get (i.cast hl.symm)
    left_inv:=λ f=>by funext i;simp
    right_inv:=λ⟨l,hl⟩=>by
     apply AN;apply HJ (by simp[hl]);intro i _ _;simp }
  rw[<- BE s];have m:∀ f:I k->α,(Bs f).foldr (λ t b=>p t*b) 1=∏ i:I k,p (f i):=by
   intro f;clear s d;induction k with
   | zero=>simp
   | succ k ih=>rw[HS,Dm,D4,ih]
  have o:∀ f:I k->α,((Bs f).map g).sum=∑ i:I k,g (f i):=(by intro f;rw[KU,Nm];rfl);simp_rw[s,GQ,m,o,Ar];rw[wQ];have n:∀ i:I k,(∑' f:I k->α,(∏ j:I k,p (f j))*g (f i))=∑' x:α,p x*g x:=by
   intro i;let F:I k->α->Y:=λ j a=>if j=i then p a*g a else p a;have q:∀ f:I k->α,(∏ j:I k,p (f j))*g (f i)=∏ j:I k,F j (f j):=by
    intro f;rw[<- Al U (λ j=>p (f j)) (T i),<- Al U (λ j=>F j (f j)) (T i)];simp only[F,↓reduceIte];have c:∏ x∈U.erase i,(if x=i then p (f x)*g (f x) else p (f x))=∏ x∈U.erase i,p (f x):=A9 rfl λ x v=>by simp[(AX.mp v).1]
    rw[c];ring
   simp_rw[q];rw[we (f:=F),<- Al U _ (T i)];simp only[F,↓reduceIte];have c:∏ x∈U.erase i,∑' a:α,(if x=i then p a*g a else p a)=1:=DC λ x v=>by simp[(AX.mp v).1,w]
   rw[c,Bb]
  simp_rw[n,B8,Be,Bd,BM]
 simp_rw[h,<- AA,Fn];congr 1;have u:=w8 r 1;rw[GM] at u;simp only[Hj] at u;simpa[Bq] using u
lemma j1 {α:Type*} [G9 α] (r:A) (p:α->Y) (hp:∑' x:α,p x=1) (g:α->Y):(∑' l:X α,(N r {l.length}*l.foldr (λ t c=>p t*c) 1)*((l.map g).sum)^2)=(r:Y)*(∑' x:α,p x*(g x)^2)+(r:Y)^2*(∑' x:α,p x*g x)^2:=by
 let e:X α ≃ Σ k:O,{l:X α // l.length=k}:=
  {
   toFun:=λ l=>⟨l.length,⟨l,rfl⟩⟩
   invFun:=λ⟨_,l⟩=>l.1
   left_inv:=λ _=>rfl
   right_inv:=λ⟨_,⟨_,rfl⟩⟩=>rfl }
 rw[<- BE e.symm,Fh];dsimp only[e,BK];have s:∀ k:O,(∑' l:{l:X α // l.length=k},(N r {l.1.length}*l.1.foldr (λ t c=>p t*c) 1)*((l.1.map g).sum)^2)=N r {k}*((k:Y)*(∑' x:α,p x*(g x)^2)+(Aw k 2:Y)*(∑' x:α,p x*g x)^2):=by
  intro k;have d:∀ l:{l:X α // l.length=k},(N r {l.1.length}*l.1.foldr (λ t c=>p t*c) 1)*((l.1.map g).sum)^2=N r {k}*(l.1.foldr (λ t c=>p t*c) 1*((l.1.map g).sum)^2):=λ l=>by rw[l.2,AA]
  simp_rw[d,AU];congr 1;let ef:(I k->α) ≃ {l:X α // l.length=k}:=
   {
    toFun:=λ f=>⟨Bs f,Ba⟩
    invFun:=λ⟨l,hl⟩ i=>l.get (i.cast hl.symm)
    left_inv:=λ f=>by funext i;simp
    right_inv:=λ⟨l,hl⟩=>by
     apply AN;apply HJ (by simp[hl]);intro i _ _;simp }
  rw[<- BE ef];have u:∀ f:I k->α,(Bs f).foldr (λ t c=>p t*c) 1=∏ i:I k,p (f i):=by
   intro f;clear ef d;induction k with
   | zero=>simp
   | succ k ih=>rw[HS,Dm,D4,ih]
  have z:∀ f:I k->α,((Bs f).map g).sum=∑ i:I k,g (f i):=(by intro f;rw[KU,Nm];rfl);have n:∀ f:I k->α,(∑ i:I k,g (f i))^2=∑ i:I k,∑ j:I k,g (f i)*g (f j):=λ f=>by rw[sq,Mn]
  simp_rw[ef,GQ,u,z,n,Ar];rw[wQ];simp_rw[wQ];have v:∀ i j:I k,(∑' f:I k->α,(∏ m:I k,p (f m))*(g (f i)*g (f j)))=if i=j then ∑' x:α,p x*(g x)^2 else (∑' x:α,p x*g x)^2:=by
   intro i j;split_ifs with h
   .
    subst h;let F:I k->α->Y:=λ m a=>if m=i then p a*(g a)^2 else p a;have o:∀ f:I k->α,(∏ m:I k,p (f m))*(g (f i)*g (f i))=∏ m:I k,F m (f m):=by
     intro f;rw[<- Al U (λ m=>p (f m)) (T i),<- Al U (λ m=>F m (f m)) (T i)];simp only[F,↓reduceIte];have b:∏ x∈U.erase i,(if x=i then p (f x)*(g (f x))^2 else p (f x))=∏ x∈U.erase i,p (f x):=A9 rfl λ x q=>by simp[(AX.mp q).1]
     rw[b,sq];ring
    simp_rw[o];rw[we (f:=F),<- Al U _ (T i)];simp only[F,↓reduceIte];have b:∏ x∈U.erase i,∑' a:α,(if x=i then p a*(g a)^2 else p a)=1:=DC λ x q=>by simp[(AX.mp q).1,hp]
    rw[b,Bb]
   .
    let F:I k->α->Y:=λ m a=>if m=i then p a*g a else if m=j then p a*g a else p a;have o:∀ f:I k->α,(∏ m:I k,p (f m))*(g (f i)*g (f j))=∏ m:I k,F m (f m):=by
     intro f;have h1:=Al U (λ m=>p (f m)) (T i);have h2:=Al (U.erase i) (λ m=>p (f m)) (AX.mpr ⟨H1 h,T j⟩);have h3:=Al U (λ m=>F m (f m)) (T i);have h4:=Al (U.erase i) (λ m=>F m (f m)) (AX.mpr ⟨H1 h,T j⟩);simp only[F,↓reduceIte,H1 h] at h3 h4;rw[<- h3,<- h4,<- h1,<- h2];have b:∏ x∈(U.erase i).erase j,F x (f x)=∏ x∈(U.erase i).erase j,p (f x):=
      A9 rfl λ x q=>by
       simp only[AX] at q;simp[F,q.1,q.2.1]
     rw[b];ring
    simp_rw[o];rw[we (f:=F),<- Al U _ (T i),<- Al (U.erase i) _ (AX.mpr ⟨H1 h,T j⟩)];simp only[F,↓reduceIte,H1 h];have b:∏ x∈(U.erase i).erase j,∑' a:α,(if x=i then p a*g a else if x=j then p a*g a else p a)=1:=
     DC λ x q=>by
      simp only[AX] at q;simp[q.1,q.2.1,hp]
    rw[b,Bb,sq]
  simp_rw[v];have w:∀ i:I k,(∑ j:I k,if i=j then (∑' x:α,p x*(g x)^2) else (∑' x:α,p x*g x)^2)=(∑' x:α,p x*(g x)^2)+((k-1:O):Y)*(∑' x:α,p x*g x)^2:=by
   intro i;rw[<- Finset.add_sum_erase U _ (T i)];simp only[↓reduceIte];congr 1;have h7:∀ j∈U.erase i,(if i=j then (∑' x:α,p x*(g x)^2) else (∑' x:α,p x*g x)^2)=(∑' x:α,p x*g x)^2:=λ j hj=>by simp[(AX.mp hj).1.symm]
   rw[Ac rfl h7,B8,LD (T i),Be,Bd,BM]
  simp_rw[w,AO,B8,Be,Bd,BM,<- AA];refine L (λ x:Y=>(k:Y)*(∑' y:α,p y*(g y)^2)+x) ?_;rw[<- M9,show k*(k-1)=k.descFactorial 2 by simp[Kw,L7]]
 simp_rw[s,K2,Gu,<- AA,Fn];congr 1;{congr 1;have h1:=w8 r 1;rw[GM] at h1;simp only[Hj] at h1;simpa[Bq] using h1};{congr 1;have h2:=w8 r 2;rw[GM] at h2;simpa[Bq] using h2}
lemma eA {St:Type} [Dx St] (g:St->A) (d:O):(∑' T:sT St d,qd g d T*((w1 d T:Y)^2))≠⊤:=by
 induction d with
 | zero=>rw[Gc (sT.leaf:sT St 0) (λ x r=>Di (BO x _) r)];simp[qd,w1]
 | succ d u=>
  change (∑' c:St->X (sT St d),(∏ e:St,N (g e) {(c e).length}*(c e).foldr (λ t b=>qd g d t*b) 1)*((∑ e:St,((c e).map (w1 d)).sum:O):Y)^2)≠⊤;have m:∀ c:St->X (sT St d),((∑ e:St,((c e).map (w1 d)).sum:O):Y)^2 ≤ (AR St:Y)*∑ e:St,((((c e).map (w1 d)).sum:O):Y)^2:=(by intro c;have n:((∑ e:St,((c e).map (w1 d)).sum:O):J)^2 ≤ (AR St:J)*∑ e:St,((((c e).map (w1 d)).sum:O):J)^2:=(by simpa[Be] using sq_sum_le_card_mul_sum_sq (s:=U) (f:=λ e:St=>(((c e).map (w1 d)).sum:J)));have k:(∑ e:St,((c e).map (w1 d)).sum)^2 ≤ AR St*∑ e:St,(((c e).map (w1 d)).sum)^2:=(by exact_mod_cast n);exact_mod_cast k);have p:(∑' c:St->X (sT St d),(∏ e:St,N (g e) {(c e).length}*(c e).foldr (λ t b=>qd g d t*b) 1)*((∑ e:St,((c e).map (w1 d)).sum:O):Y)^2) ≤ (AR St:Y)*∑ e:St,∑' c:St->X (sT St d),(∏ h:St,N (g h) {(c h).length}*(c h).foldr (λ t b=>qd g d t*b) 1)*((((c e).map (w1 d)).sum:O):Y)^2:=(by rw[<- wQ,<- AU];refine Bj λ c=>?_;rw[<- Ar,<- AA,Bq (AR St:Y),AA];have:=m c;gcongr);refine F2 ?_ p;refine FZ (LG _) (Mh.mpr λ e _=>?_);let F:St->X (sT St d)->Y:=λ h l=>
   if h=e then (N (g h) {l.length}*l.foldr (λ t b=>qd g d t*b) 1)*(((l.map (w1 d)).sum:O):Y)^2
   else N (g h) {l.length}*l.foldr (λ t b=>qd g d t*b) 1
  have q:∀ c:St->X (sT St d),(∏ h:St,N (g h) {(c h).length}*(c h).foldr (λ t b=>qd g d t*b) 1)*((((c e).map (w1 d)).sum:O):Y)^2=∏ h:St,F h (c h):=by
   intro c;rw[<- Al U _ (T0 e),<- Al U (λ h=>F h (c h)) (T0 e)];simp only[F,↓reduceIte];have i:∏ x∈U.erase e,F x (c x)=∏ x∈U.erase e,N (g x) {(c x).length}*(c x).foldr (λ t b=>qd g d t*b) 1:=A9 rfl λ x r=>by simp[F,(AX.mp r).1]
   rw[i];ring
  simp_rw[q];rw[we (f:=F),<- Al U _ (T0 e)];simp only[F,↓reduceIte];have i:∏ x∈U.erase e,∑' l:X (sT St d),(if x=e then (N (g x) {l.length}*l.foldr (λ t b=>qd g d t*b) 1)*(((l.map (w1 d)).sum:O):Y)^2 else N (g x) {l.length}*l.foldr (λ t b=>qd g d t*b) 1)=1:=
   DC λ x r=>by
    simp only[(AX.mp r).1,↓reduceIte];exact zt (g x) (qd g d) (wE g d)
  rw[i,Bb];have j:∀ l:X (sT St d),(((l.map (w1 d)).sum:O):Y)=(l.map λ t=>(w1 d t:Y)).sum:=by intro l;induction l with | nil=>simp | cons a w u=>simp[u]
  simp_rw[j];rw[j1 (g e) (qd g d) (wE g d) (λ t=>(w1 d t:Y))];have o:(∑' T:sT St d,qd g d T*(w1 d T:Y))≠⊤:=(by refine F2 u (Bj λ T=>?_);have k:w1 d T<=(w1 d T)^2:=(by rw[sq];exact Na _);have v:(w1 d T:Y)<=(w1 d T:Y)^2:=(by exact_mod_cast k);gcongr);exact Mk.mpr ⟨FZ Mj u,FZ (Mi Mj) (Mi o)⟩
def qS {St:Type} [Dx St]:(d:O)->((I d->St)->Prop)->sT St d->O
 | 0,P,_=>if P Ll then 1 else 0
 | d+1,P,ch=>∑ e:St,((ch e).map (qS d (λ w=>P (Gh e w)))).sum
lemma zv {St:Type} [Dx St]:∀(d:O) (P:(I d->St)->Prop) (T:sT St d),qS d P T<=w1 d T
 | 0,P,_=>by simp[qS,w1];split_ifs<;>omega
 | d+1,P,ch=>by
  simp only[qS,w1]
  refine Am λ e _=>?_
  induction (ch e) with
  | nil=>simp
  | cons t b a=>
   simp only[Hp,KT]
   exact Nat.add_le_add (zv d _ t) a
lemma zQ {St:Type} [Dx St] (c:St->A):∀(d:O) (P:(I d->St)->Prop),(∑' T:sT St d,qd c d T*(qS d P T:Y))=∑ w:I d->St,(∏ k:I d,(c (w k):Y))*(if P w then 1 else 0):=by
 intro d
 induction d with
 | zero=>intro P;rw[Gc (sT.leaf:sT St 0) (λ x o=>Di (BO x _) o),KC (Ll:I 0->St) (λ x _ o=>Di (BO x _) o) (λ h=>Di (T0 _) h)];simp[qd,qS]
 | succ d ih=>
  intro P;change (∑' i:St->X (sT St d),(∏ e:St,N (c e) {(i e).length}*(i e).foldr (λ t b=>qd c d t*b) 1)*((∑ e:St,((i e).map (qS d (λ w=>P (Gh e w)))).sum:O):Y))=_;simp only[Nat.cast_sum,Ar];rw[wQ];have n:∀ e:St,(∑' i:St->X (sT St d),(∏ g:St,N (c g) {(i g).length}*(i g).foldr (λ t b=>qd c d t*b) 1)*(((i e).map (qS d (λ w=>P (Gh e w)))).sum:Y))=(c e:Y)*∑ w:I d->St,(∏ k:I d,(c (w k):Y))*(if P (Gh e w) then 1 else 0):=by
   intro e;let F:St->X (sT St d)->Y:=λ g l=>if g=e then (N (c g) {l.length}*l.foldr (λ t b=>qd c d t*b) 1)*(((l.map (qS d (λ w=>P (Gh g w)))).sum:O):Y)
    else N (c g) {l.length}*l.foldr (λ t b=>qd c d t*b) 1
   have p:∀ i:St->X (sT St d),(∏ g:St,N (c g) {(i g).length}*(i g).foldr (λ t b=>qd c d t*b) 1)*(((i e).map (qS d (λ w=>P (Gh e w)))).sum:Y)=∏ g:St,F g (i g):=by
    intro i;rw[<- Al U _ (T0 e),<- Al U (λ g=>F g (i g)) (T0 e)];simp only[F,↓reduceIte];have j:∏ x∈U.erase e,F x (i x)=∏ x∈U.erase e,N (c x) {(i x).length}*(i x).foldr (λ t b=>qd c d t*b) 1:=A9 rfl λ x o=>by simp[F,(AX.mp o).1]
    rw[j];ring
   simp_rw[p];rw[we (f:=F),<- Al U _ (T0 e)];simp only[F,↓reduceIte];have j:∏ x∈U.erase e,∑' l:X (sT St d),F x l=1:=
    DC λ x o=>by
     simp only[F,(AX.mp o).1,↓reduceIte];exact zt (c x) (qd c d) (wE c d)
   rw[j,Bb];have m:∀ l:X (sT St d),(((l.map (qS d (λ w=>P (Gh e w)))).sum:O):Y)=(l.map λ t=>(qS d (λ w=>P (Gh e w)) t:Y)).sum:=by intro l;induction l with | nil=>simp | cons a s q=>simp[q]
   simp_rw[m];rw[zu (c e) (qd c d) (wE c d),ih]
  simp_rw[n];let r:(I (d+1)->St) ≃ St×(I d->St):=
   {
    toFun:=λ w=>(w 0,λ k=>w k.succ)
    invFun:=λ⟨e,w⟩=>Gh e w
    left_inv:=λ w=>by funext k;refine LX ?_ ?_ k<;>simp
    right_inv:=λ⟨e,w⟩=>by simp }
  rw[<- HQ r.symm,Fy];refine Ac rfl λ e _=>?_;rw[Ar];refine Ac rfl λ w _=>?_;simp[r,D4,AA]
lemma j2 {q:J} (c:0<=q) (d:q<=1) (k:O):(1-q)^k<=1-(k:J)*q+(k:J)^2*q^2/2:=by
 induction k with
 | zero=>simp
 | succ k ih=>rw[HN];have b:(1-q)^k*(1-q)<=(1-(k:J)*q+(k:J)^2*q^2/2)*(1-q):=Aa ih (by linarith);refine b.trans ?_;push_cast;have a:0<=(k:J)^2*q^3/2:=(by positivity);nlinarith[AG q,a]
lemma jZ {α:Type*} [G9 α] (p:α->Y) (t:∑' x:α,p x=1) (Z:α->O) {C:J} (u:2<=C) (m:E 2≤∑' x:α,p x*(Z x:Y)) (n:(∑' x:α,p x*((Z x:Y)^2))≤ E C):
 let q:J:=1/C
 (∑' x:α,p x*E ((1-q)^(Z x)))≤ E (1-q):=by
 intro q;have f:0<=q:=(by dsimp only[q];positivity);have j:q<=1:=(by dsimp only[q];rw[div_le_one (by linarith)];linarith);have k:∀ x:α,p x*E ((1-q)^(Z x))+E q*(p x*(Z x:Y)) <=p x+E (q^2/2)*(p x*((Z x:Y)^2)):=by
  intro x;have o:E ((1-q)^(Z x))+E q*(Z x:Y) <=1+E (q^2/2)*((Z x:Y)^2):=by
   have a:(Z x:Y)=E (Z x:J):=(B6 _).symm;have e:((Z x:Y)^2)=E ((Z x:J)^2):=(by rw[a,Bo (B2 _)]);rw[e,a,<- Ab f,<- Ab (by positivity),
    <- Bx (HC (by linarith) _) (by positivity),
    <- FY,<- Bx (by norm_num) (by positivity)]
   refine Aj ?_;linarith[j2 f j (Z x)]
  have r:p x*(E ((1-q)^(Z x))+E q*(Z x:Y)) <=p x*(1+E (q^2/2)*((Z x:Y)^2)):=(by gcongr);simpa[K2,AA,mul_left_comm,Bq] using r
 have b:(∑' x:α,p x*E ((1-q)^(Z x)))+E q*(∑' x:α,p x*(Z x:Y)) ≤ 1+E (q^2/2)*(∑' x:α,p x*((Z x:Y)^2)):=(by rw[<- AU,<- Gu,<- t,<- AU,<- Gu];exact Bj k);have h:(∑' x:α,p x*(Z x:Y))≠⊤:=(by refine F2 (F2 D6 n) (Bj λ x=>?_);have i:Z x<=(Z x)^2:=(by rw[sq];exact Na _);have l:(Z x:Y)<=(Z x:Y)^2:=(by exact_mod_cast i);gcongr);have c:(∑' x:α,p x*E ((1-q)^(Z x)))+E (2*q) ≤ (∑' x:α,p x*E ((1-q)^(Z x)))+E q*(∑' x:α,p x*(Z x:Y)):=(by refine Bv FB ?_;rw[show (2*q:J)=q*2 by ring,Ab f];gcongr);have d:1+E (q^2/2)*(∑' x:α,p x*((Z x:Y)^2)) ≤ E (1-q)+E (2*q):=by
  have o:1+E (q^2/2)*(∑' x:α,p x*((Z x:Y)^2)) ≤ 1+E (q^2/2)*E C:=(by gcongr);refine o.trans ?_;rw[<- Ab (by positivity),<- FY,
   <- Bx (by norm_num) (by positivity),
   <- Bx (by linarith) (by positivity)]
  refine Aj ?_;have s:q^2/2*C=q/2:=(by dsimp only[q];field_simp[(by linarith:C≠0)]);linarith
 have g:=c.trans (b.trans d);exact (ENNReal.add_le_add_iff_right D6).mp g
def qK (S:q8) {m:O} (P:J->J->J->sT S.St m->Prop):(d:O)->J->J->J->sT S.St (d+m)->Prop
 | 0,x,y,c,T=>P x y c (sT.cast (HO m) T)
 | d+1,x,y,c,T=>
  let a:S.St->X (sT S.St (d+m)):=sT.cast (Dr d m) T
  ∃ e:S.St,∃ t∈a e,qK S P d (x+S.dx e) (y+S.dy e) (c+S.dc e) t
def qr (S:q8) (n:O) (y_tgt:J):(a:O)->J->J->sT S.St (a*n)->Prop
 | 0,_,_,_=>True
 | a+1,x0,y0,T=>
  qK S
   (λ b c d e=>
    |b-(n:J)*S.a0|<=5*K n/\
    |c-y_tgt|<=5*K n/\
    |d-(n:J)*S.m0|<=25*K n/\
    qr S n y_tgt a (b-(n:J)*S.a0) (c-y_tgt) e)
   n x0 y0 0 (sT.cast (by rw[L6,KJ]) T)
lemma ei (S:q8) {m:O} (G:J->J->J->Prop) (Q:J->J->J->sT S.St m->Prop) {r:Y} (hr:∀ x y c,G x y c->(∑' o:sT S.St m,qd S.lm m o*(if Q x y c o then 0 else 1))≤ r):∀(d:O) (p q s:J),(∑' T:sT S.St (d+m),qd S.lm (d+m) T*(if qK S (λ x y c o=>G x y c/\Q x y c o) d p q s T then 0 else 1)) <=∑' T0:sT S.St d,qd S.lm d T0*r^(qS d (λ w=>G (p+∑ k,S.dx (w k)) (q+∑ k,S.dy (w k)) (s+∑ k,S.dc (w k))) T0):=by
 intro d
 induction d with
 | zero=>
  intro p q s;rw[Gc (sT.leaf:sT S.St 0) (λ x hx=>Di (BO x _) hx)];let e0:sT S.St m ≃ sT S.St (0+m):=
   {
    toFun:=sT.cast (HO m).symm
    invFun:=sT.cast (HO m)
    left_inv:=λ T=>by simp
    right_inv:=λ T=>by simp }
  rw[<- BE e0];have hn:∀ T:sT S.St m,qd S.lm (0+m) (e0 T)*(if qK S (λ x y c o=>G x y c/\Q x y c o) 0 p q s (e0 T) then 0 else 1)=qd S.lm m T*(if G p q s/\Q p q s T then 0 else 1):=(by intro T;simp only[e0,GQ,qK,eZ,sT.cCs,sT.cRf]);simp_rw[hn];simp only[qd,Bf,qS,Fin.sum_univ_zero,G7];by_cases hG:G p q s;{simp only[hG,Db,↓reduceIte,pow_one];exact hr p q s hG};{simp only[hG,false_and,↓reduceIte,pow_zero,Bb];exact (wE S.lm m).le}
 | succ d ih=>
  intro p q s;let j:(S.St->X (sT S.St (d+m))) ≃ sT S.St (d+1+m):=
   {
    toFun:=λ n=>sT.cast (Dr d m).symm (n:sT S.St ((d+m)+1))
    invFun:=λ T=>(sT.cast (Dr d m) T:sT S.St ((d+m)+1))
    left_inv:=λ n=>(sT.cCs (Dr d m).symm (Dr d m) (n:sT S.St ((d+m)+1))).trans (sT.cRf _)
    right_inv:=λ T=>by simp }
  rw[<- BE j];have h7:∀ n:S.St->X (sT S.St (d+m)),qd S.lm (d+1+m) (j n)*(if qK S (λ x y c o=>G x y c/\Q x y c o) (d+1) p q s (j n) then 0 else 1)=∏ e:S.St,N (S.lm e) {(n e).length} *(n e).foldr (λ t b=>(qd S.lm (d+m) t*(if qK S (λ x y c o=>G x y c/\Q x y c o) d (p+S.dx e) (q+S.dy e) (s+S.dc e) t then 0 else 1))*b) 1:=by
   intro n;have h0:qd S.lm (d+1+m) (j n)=∏ e:S.St,N (S.lm e) {(n e).length}*(n e).foldr (λ t b=>qd S.lm (d+m) t*b) 1:=eZ S.lm (Dr d m).symm (n:sT S.St ((d+m)+1));have h1:(if qK S (λ x y c o=>G x y c/\Q x y c o) (d+1) p q s (j n) then (0:Y) else 1)=∏ e:S.St,(n e).foldr (λ t b=>(if qK S (λ x y c o=>G x y c/\Q x y c o) d (p+S.dx e) (q+S.dy e) (s+S.dc e) t then (0:Y) else 1)*b) 1:=by
    have h8:qK S (λ x y c o=>G x y c/\Q x y c o) (d+1) p q s (j n) ↔ ∃ e:S.St,∃ t∈n e,qK S (λ x y c o=>G x y c/\Q x y c o) d (p+S.dx e) (q+S.dy e) (s+S.dc e) t:=(by have ho:(sT.cast (Dr d m) (sT.cast (Dr d m).symm (n:sT S.St ((d+m)+1))):S.St->X (sT S.St (d+m)))=n:=(sT.cCs (Dr d m).symm (Dr d m) (n:sT S.St ((d+m)+1))).trans (sT.cRf _);exact⟨λ⟨e,t,ht,hg⟩=>⟨e,t,ho ▸ ht,hg⟩,λ⟨e,t,ht,hg⟩=>⟨e,t,ho.symm ▸ ht,hg⟩⟩);rw[if_congr h8 rfl rfl];by_cases hex:∃ e:S.St,∃ t∈n e,qK S (λ x y c o=>G x y c/\Q x y c o) d (p+S.dx e) (q+S.dy e) (s+S.dc e) t
    .
     rw[Fl hex];rcases hex with⟨e0,t0,hw,hh⟩;symm;refine GA (T0 e0) ?_;have hd:∀(l:X (sT S.St (d+m))),t0∈l->l.foldr (λ t b=>(if qK S (λ x y c o=>G x y c/\Q x y c o) d (p+S.dx e0) (q+S.dy e0) (s+S.dc e0) t then (0:Y) else 1)*b) 1=0:=by
      intro l hl;induction l with
      | nil=>cases hl
      | cons a tl h4=>simp only[Dm];rcases Fs.mp hl with rfl | hmem;{simp[hh]};{rw[h4 hmem,GG]}
     exact hd (n e0) hw
    .
     rw[F6 hex];symm;refine DC λ e _=>?_;have hp:∀ t∈n e,¬ qK S (λ x y c o=>G x y c/\Q x y c o) d (p+S.dx e) (q+S.dy e) (s+S.dc e) t:=λ t ht hg=>hex ⟨e,t,ht,hg⟩;have he:∀(l:X (sT S.St (d+m))),(∀ t∈l,¬ qK S (λ x y c o=>G x y c/\Q x y c o) d (p+S.dx e) (q+S.dy e) (s+S.dc e) t)->l.foldr (λ t b=>(if qK S (λ x y c o=>G x y c/\Q x y c o) d (p+S.dx e) (q+S.dy e) (s+S.dc e) t then (0:Y) else 1)*b) 1=1:=by
      intro l hl;induction l with
      | nil=>rfl
      | cons a tl h4=>simp only[Dm,F6 (hl a Ak),Bf];exact h4 λ t ht=>hl t (A7 _ ht)
     exact he (n e) hp
   rw[h0,h1,<- BQ];refine A9 rfl λ e _=>?_;rw[AA];congr 1;have h2:∀(l:X (sT S.St (d+m))) (v z:sT S.St (d+m)->Y),l.foldr (λ t b=>v t*b) 1*l.foldr (λ t b=>z t*b) 1=l.foldr (λ t b=>(v t*z t)*b) 1:=by
    intro l v z;induction l with
    | nil=>simp
    | cons a tl h4=>simp only[Dm,<- h4];ring
   exact h2 (n e) _ _
  have h9:∀ n:S.St->X (sT S.St d),qd S.lm (d+1) n*r^(qS (d+1) (λ w=>G (p+∑ k,S.dx (w k)) (q+∑ k,S.dy (w k)) (s+∑ k,S.dc (w k))) n)=∏ e:S.St,N (S.lm e) {(n e).length} *(n e).foldr (λ t b=>(qd S.lm d t*r^(qS d (λ w=>G ((p+S.dx e)+∑ k,S.dx (w k)) ((q+S.dy e)+∑ k,S.dy (w k)) ((s+S.dc e)+∑ k,S.dc (w k))) t))*b) 1:=by
   intro n;simp only[qd,qS];rw[<- Gr,<- BQ];refine A9 rfl λ e _=>?_;rw[AA];congr 1;have hi:(λ w:I d->S.St=>G (p+∑ k:I (d+1),S.dx ((Gh e w:I (d+1)->S.St) k)) (q+∑ k:I (d+1),S.dy ((Gh e w:I (d+1)->S.St) k)) (s+∑ k:I (d+1),S.dc ((Gh e w:I (d+1)->S.St) k)))=(λ w:I d->S.St=>G ((p+S.dx e)+∑ k:I d,S.dx (w k)) ((q+S.dy e)+∑ k:I d,S.dy (w k)) ((s+S.dc e)+∑ k:I d,S.dc (w k))):=(by funext w;simp only[MY,LN,LO,MC]);rw[hi];have h3:∀(l:X (sT S.St d)) (g:sT S.St d->O),l.foldr (λ t b=>qd S.lm d t*b) 1*r^(l.map g).sum=l.foldr (λ t b=>(qd S.lm d t*r^(g t))*b) 1:=by
    intro l g;induction l with
    | nil=>simp
    | cons a tl h4=>simp only[Hp,KT,L1,Dm,<- h4];ring
   exact h3 (n e) _
  change (∑' n:S.St->X (sT S.St (d+m)),_) ≤ ∑' n:S.St->X (sT S.St d),_;simp_rw[h7,h9];rw[we (f:=λ(e:S.St) (l:X (sT S.St (d+m)))=>N (S.lm e) {l.length} *l.foldr (λ t b=>(qd S.lm (d+m) t*(if qK S (λ x y c o=>G x y c/\Q x y c o) d (p+S.dx e) (q+S.dy e) (s+S.dc e) t then 0 else 1))*b) 1),we (f:=λ(e:S.St) (l:X (sT S.St d))=>N (S.lm e) {l.length} *l.foldr (λ t b=>(qd S.lm d t*r^(qS d (λ w=>G ((p+S.dx e)+∑ k,S.dx (w k)) ((q+S.dy e)+∑ k,S.dy (w k)) ((s+S.dc e)+∑ k,S.dc (w k))) t))*b) 1)];refine Finset.prod_le_prod' λ e _=>?_;have h6:∀ {α β:Type} [G9 α] [G9 β] (v:α->Y) (z:β->Y) (h:(∑' x:α,v x)≤∑' y:β,z y) (r0:A),(∑' l:X α,N r0 {l.length}*l.foldr (λ t b=>v t*b) 1) ≤ (∑' l:X β,N r0 {l.length}*l.foldr (λ t b=>z t*b) 1):=by
   intro α β _ _ v z h r0;have ha:∀ {γ:Type} [G9 γ] (f:γ->Y),(∑' l:X γ,N r0 {l.length}*l.foldr (λ t b=>f t*b) 1)=∑' k:O,N r0 {k}*(∑' x:γ,f x)^k:=by
    intro γ _ f;let eL:X γ ≃ Σ k:O,{l:X γ // l.length=k}:=
     {
      toFun:=λ l=>⟨l.length,⟨l,rfl⟩⟩,invFun:=λ⟨_,l⟩=>l.1,
      left_inv:=λ _=>rfl,right_inv:=λ⟨_,⟨_,rfl⟩⟩=>rfl }
    rw[<- BE eL.symm,Fh];dsimp only[eL,BK];refine tsum_congr λ k=>?_;have h5:∀ l:{l:X γ // l.length=k},N r0 {l.1.length}*l.1.foldr (λ t b=>f t*b) 1=N r0 {k}*l.1.foldr (λ t b=>f t*b) 1:=λ l=>by rw[l.2]
    simp_rw[h5,AU];congr 1;let ef:(I k->γ) ≃ {l:X γ // l.length=k}:=
     {
      toFun:=λ u=>⟨Bs u,Ba⟩
      invFun:=λ⟨l,hl⟩ i=>l.get (i.cast hl.symm)
      left_inv:=λ u=>by funext i;simp
      right_inv:=λ⟨l,hl⟩=>by
       apply AN;apply HJ (by simp[hl]);intro i _ _;simp }
    rw[<- BE ef];have hj:∀ u:I k->γ,(Bs u).foldr (λ t b=>f t*b) 1=∏ i:I k,f (u i):=by
     intro u;clear ef h5;induction k with
     | zero=>simp
     | succ k ihk=>rw[HS,Dm,D4,ihk]
    simp_rw[ef,GQ,hj];rw[we (f:=λ _ x=>f x)];simp[D9]
   rw[ha v,ha z];exact Bj λ k=>by gcongr
  exact h6 _ _ (ih (p+S.dx e) (q+S.dy e) (s+S.dc e)) (S.lm e)
lemma jg (S:q8) {n:O} (h0:∀(d e a:J),|d|≤5*K n->|e|≤5*K n->|a|≤ K n->2≤∑ w:I n->S.St,(∏ k:I n,(S.lm (w k):J))*(if |d+(∑ k:I n,S.dx (w k))-(n:J)*S.a0|≤5*K n/\|e+(∑ k:I n,S.dy (w k))-a|≤5*K n/\|(∑ k:I n,S.dc (w k))-(n:J)*S.m0|≤25*K n then (1:J) else 0)):∃ q:J,0< q/\q≤1/2/\∀(b:O) (d e a:J),|d|<=5*K n->|e|<=5*K n->|a|<=K n->E q≤∑' T:sT S.St (b*n),qd S.lm (b*n) T*(if qr S n a b d e T then 1 else 0):=by
 have m:=eA S.lm n;let C:J:=max 2 (∑' T:sT S.St n,qd S.lm n T*((w1 n T:Y)^2)).toReal;have i:2<=C:=Dz _ _;let q:J:=1/C;have hg:0< q:=(by dsimp only[q];positivity);have hi:q<=1/2:=(by dsimp only[q];exact one_div_le_one_div_of_le (by norm_num) i);refine⟨q,hg,hi,?_⟩;have h6:∀(b:O) (d e a:J),
  |d|<=5*K n->|e|<=5*K n->|a|<=K n->
  (∑' T:sT S.St (b*n),qd S.lm (b*n) T*(if qr S n a b d e T then 0 else 1)) <=
  E (1-q):=by
  intro b
  induction b with
  | zero=>intro d e a _ _ _;simp[qr]
  | succ b ih=>
   intro d e a hd he g;let G:J->J->J->Prop:=λ s t c1=>
    |s-(n:J)*S.a0|<=5*K n/\
    |t-a|<=5*K n/\
    |c1-(n:J)*S.m0|<=25*K n
   let Q:J->J->J->sT S.St (b*n)->Prop:=λ s t _ u=>qr S n a b (s-(n:J)*S.a0) (t-a) u;have hr:∀ s t c1,G s t c1->(∑' u:sT S.St (b*n),qd S.lm (b*n) u*(if Q s t c1 u then 0 else 1)) ≤ E (1-q):=λ s t c1 hG=>ih _ _ a hG.1 hG.2.1 g;have o:(b+1)*n=n+b*n:=(by rw[L6,KJ]);have v:=ei S G Q hr n d e 0;have p:(∑' T:sT S.St ((b+1)*n),qd S.lm ((b+1)*n) T*(if qr S n a (b+1) d e T then 0 else 1))=(∑' T:sT S.St (n+b*n),qd S.lm (n+b*n) T*(if qK S (λ x y c u=>G x y c/\Q x y c u) n d e 0 T then 0 else 1)):=by
    let hh:sT S.St (n+b*n) ≃ sT S.St ((b+1)*n):=
     {
      toFun:=sT.cast o.symm
      invFun:=sT.cast o
      left_inv:=λ T=>by simp
      right_inv:=λ T=>by simp }
    rw[<- BE hh];refine tsum_congr λ T=>?_;simp only[hh,GQ,qr,eZ,sT.cCs,sT.cRf];have h7:(λ s t c1 u=>
     |s-(n:J)*S.a0|<=5*K n/\
     |t-a|<=5*K n/\
     |c1-(n:J)*S.m0|<=25*K n/\
     qr S n a b (s-(n:J)*S.a0) (t-a) u)=
     (λ x y c u=>G x y c/\Q x y c u):=by
     funext s t c1 u;exact propext ⟨λ⟨h1,h2,h3,h4⟩=>⟨⟨h1,h2,h3⟩,h4⟩,λ⟨⟨h1,h2,h3⟩,h4⟩=>⟨h1,h2,h3,h4⟩⟩
    rw[h7]
   rw[p];refine v.trans ?_;let j:(I n->S.St)->Prop:=λ w=>G (d+∑ k:I n,S.dx (w k)) (e+∑ k:I n,S.dy (w k)) (0+∑ k:I n,S.dc (w k));let Z:sT S.St n->O:=qS n j;have r:E 2≤∑' T0:sT S.St n,qd S.lm n T0*(Z T0:Y):=by
    rw[zQ];have h8:=h0 d e a hd he g;have h9:E (∑ w:I n->S.St,(∏ k:I n,(S.lm (w k):J))*(if j w then (1:J) else 0))=∑ w:I n->S.St,(∏ k:I n,(S.lm (w k):Y))*(if j w then 1 else 0):=by
     rw[L9 (λ w _=>by
      refine Dq (F1 λ k _=>(S.lm (w k)).coe_nonneg) ?_;split_ifs<;>norm_num)]
     refine Ac rfl λ w _=>?_;rw[Ab (F1 λ k _=>(S.lm (w k)).coe_nonneg),BV (λ k _=>(S.lm (w k)).coe_nonneg)];congr 1;{exact A9 rfl λ k _=>by simp};{split_ifs<;>simp}
    have ha:∀ w:I n->S.St,j w ↔
     (|d+(∑ k:I n,S.dx (w k))-(n:J)*S.a0|≤5*K n/\
      |e+(∑ k:I n,S.dy (w k))-a|≤5*K n/\
      |(∑ k:I n,S.dc (w k))-(n:J)*S.m0|≤25*K n):=λ w=>by
     simp[j,G]
    refine (Aj (by simpa only[<- ha] using h8)).trans ?_;rw[h9];exact le_of_eq (Ac rfl λ w _=>by congr 1;split_ifs<;>rfl)
   have hb:(∑' T0:sT S.St n,qd S.lm n T0*((Z T0:Y)^2))≤ E C:=by
    have z:(∑' T0:sT S.St n,qd S.lm n T0*((Z T0:Y)^2)) ≤ ∑' T0:sT S.St n,qd S.lm n T0*((w1 n T0:Y)^2):=
     Bj λ T0=>by
      have ho:=Lp (α:=Y).mpr (zv n j T0);gcongr
    refine z.trans ?_;rw[<- Ha m];exact Aj (BN _ _)
   have hj:=jZ (qd S.lm n) (wE S.lm n) Z i r hb;have f:∀ k:O,(E (1-q))^k=E ((1-q)^k):=λ k=>(Bo (by linarith:0<=1-q) k).symm;simpa only[f] using hj
 intro b d e a hd he g;have hc:(∑' T:sT S.St (b*n),qd S.lm (b*n) T*(if qr S n a b d e T then 1 else 0))+(∑' T:sT S.St (b*n),qd S.lm (b*n) T*(if qr S n a b d e T then 0 else 1))=1:=by
  rw[<- Gu];have hk:∀ T:sT S.St (b*n),qd S.lm (b*n) T*(if qr S n a b d e T then 1 else 0)+qd S.lm (b*n) T*(if qr S n a b d e T then 0 else 1)=qd S.lm (b*n) T:=λ T=>by split_ifs<;>simp
  simp_rw[hk];exact wE S.lm (b*n)
 have hf:=h6 b d e a hd he g;have l:E q+E (1-q)=1:=(by rw[<- Bx hg.le (by linarith)];norm_num);by_contra hlt;push Not at hlt;have h:=KZ (F2 D6 hf) hlt hf;rw[hc,l] at h;exact lt_irrefl 1 h
open scoped ENNReal NNReal Classical Pointwise
lemma eb {t x:J} (ht:0<=t) (hx:|x|<=1) (h9:|t*x|<=3):(∑ k∈S 6,t^(2*k+1)*x^(2*k+2)/((2*k+1).factorial:J)) ≤ x*(H (t*x)-H (-(t*x)))/2/\x*(H (t*x)-H (-(t*x)))/2 <=(∑ k∈S 6,t^(2*k+1)*x^(2*k+2)/((2*k+1).factorial:J))+2*t^13*x^14/((13:O).factorial:J):=by
 let y:J:=t*x;have e:HasSum (λ n:O=>y^n/(n.factorial:J)) (H y):=(by simpa[Real.exp_eq_exp_ℝ,G1] using (Fa (𝔸:=J) y));have f:HasSum (λ n:O=>(-y)^n/(n.factorial:J)) (H (-y)):=(by simpa[Real.exp_eq_exp_ℝ,G1] using (Fa (𝔸:=J) (-y)));have a:HasSum (λ n:O=>x*((y^n-(-y)^n)/(2*(n.factorial:J)))) (x*(H y-H (-y))/2):=by
  have w:(λ n:O=>x*((y^n-(-y)^n)/(2*(n.factorial:J))))=(λ i:O=>x*((y^i/(i.factorial:J)-(-y)^i/(i.factorial:J))/2)):=funext λ n=>by ring
  have z:x*(H y-H (-y))/2=x*((H y-H (-y))/2):=(by ring);rw[w,z];exact ((e.sub f).div_const 2).mul_left x
 have g:∀ n:O,0≤ x*((y^n-(-y)^n)/(2*(n.factorial:J))):=(by intro n;rcases Kz n with⟨k,rfl⟩ | ⟨k,rfl⟩;{rw[Even.neg_pow ⟨k,rfl⟩];simp};{rw[Odd.neg_pow ⟨k,rfl⟩];have h1:x*((y^(2*k+1) - -y^(2*k+1))/(2*((2*k+1).factorial:J)))=t^(2*k+1)*x^(2*k+2)/((2*k+1).factorial:J):=(by dsimp only[y];rw[G3,show 2*k+2=(2*k+1)+1 by omega,HN];ring);rw[h1];have h6:0<=x^(2*k+2):=(by rw[show 2*k+2=2*(k+1) by omega,Hl];positivity);exact Gl (Dq (HC ht _) h6) (by positivity)});have c:∀ m:O,(∑ n∈S (2*m+1),x*((y^n-(-y)^n)/(2*(n.factorial:J))))=∑ k∈S m,t^(2*k+1)*x^(2*k+2)/((2*k+1).factorial:J):=by
  intro m;induction m with
  | zero=>simp
  | succ m ih=>
   have s:F5 ((2*m+1)+1):=⟨m+1,by omega⟩;have q:Odd (2*m+1):=⟨m,rfl⟩;rw[show 2*(m+1)+1=((2*m+1)+1)+1 by omega,A8,A8,
    ih,A8,s.neg_pow,q.neg_pow]
   dsimp only[y];rw[G3,show 2*m+2=(2*m+1)+1 by omega,HN];ring
 have b:(∑ n∈S 13,x*((y^n-(-y)^n)/(2*(n.factorial:J))))=∑ k∈S 6,t^(2*k+1)*x^(2*k+2)/((2*k+1).factorial:J):=c 6;constructor;{rw[<- b];exact sum_le_hasSum (S 13) (λ n _=>g n) a}
 .
  have u:HasSum (λ m:O=>x*((y^(m+13)-(-y)^(m+13))/(2*((m+13).factorial:J)))) (x*(H y-H (-y))/2 - ∑ n∈S 13,x*((y^n-(-y)^n)/(2*(n.factorial:J)))):=(hasSum_nat_add_iff' 13).mpr a;have l:∀ d:O,(13:O).factorial*13^d≤(d+13).factorial:=by
   intro d;induction d with
   | zero=>rw[pow_zero,Bb,Gt]
   | succ d ih=>rw[HN,<- AA,Dr,F7];exact (Nk ih (by omega:13<=d+13+1)).trans_eq (Bq _ _)
  have h2:∀ m:O,x*((y^(m+13)-(-y)^(m+13))/(2*((m+13).factorial:J))) ≤ (t^13*x^14/((13:O).factorial:J))*(1/2:J)^m:=by
   intro m;rcases Kz m with⟨j,rfl⟩ | ⟨j,rfl⟩
   .
    have q:Odd ((j+j)+13):=⟨j+6,by omega⟩;rw[q.neg_pow];have h1:x*((y^((j+j)+13) - -y^((j+j)+13))/(2*(((j+j)+13).factorial:J)))=t^13*x^14*(y^(j+j)/(((j+j)+13).factorial:J)):=(by dsimp only[y];rw[L1,G3];ring);rw[h1];have h3:((13:O).factorial:J)*(13:J)^(j+j)<=(((j+j)+13).factorial:J):=(by exact_mod_cast l (j+j));have v:y^(j+j)<=3^(j+j):=by
     have h':|y|^(j+j)<=3^(j+j):=Fd (AJ y) h9 _;rw[show j+j=2*j by omega] at h' ⊢
     rwa[Hl,DF,<- Hl] at h'
    have r:y^(j+j)/(((j+j)+13).factorial:J) <=(1/((13:O).factorial:J))*(1/2:J)^(j+j):=by
     have o:0<((13:O).factorial:J)*(13:J)^(j+j):=(by positivity)
     calc
      y^(j+j)/(((j+j)+13).factorial:J) <= 3^(j+j)/(((13:O).factorial:J)*(13:J)^(j+j)):=div_le_div₀ (by positivity) v o h3
      _ = (1/((13:O).factorial:J))*(3/13:J)^(j+j):=by rw[Lx];ring
      _<=(1/((13:O).factorial:J))*(1/2:J)^(j+j):=A2 (Fd (by norm_num) (by norm_num) _) (by positivity)
    have p:0<=t^13*x^14:=(by have:0<=x^14:=(by rw[show (14:O)=2*7 by rfl,Hl];positivity);exact Dq (HC ht _) this)
    calc
     t^13*x^14*(y^(j+j)/(((j+j)+13).factorial:J)) <= t^13*x^14*((1/((13:O).factorial:J))*(1/2:J)^(j+j)):=A2 r p
     _ = (t^13*x^14/((13:O).factorial:J))*(1/2:J)^(j+j):=by ring
   {have s:F5 ((2*j+1)+13):=⟨j+7,by omega⟩;rw[s.neg_pow];have h0:x*((y^((2*j+1)+13)-y^((2*j+1)+13))/(2*(((2*j+1)+13).factorial:J)))=0:=(by ring);rw[h0];have:0<=x^14:=(by rw[show (14:O)=2*7 by rfl,Hl];positivity);positivity}
  have h4:HasSum (λ m:O=>(t^13*x^14/((13:O).factorial:J))*(1/2:J)^m) (2*t^13*x^14/((13:O).factorial:J)):=by
   have h:=(hasSum_geometric_of_lt_one (by norm_num:(0:J)<=1/2) (by norm_num:(1/2:J)<1)).mul_left
    (t^13*x^14/((13:O).factorial:J))
   have h7:(t^13*x^14/((13:O).factorial:J))*(1-(1/2:J))⁻¹=2*t^13*x^14/((13:O).factorial:J):=(by ring);exact h7 ▸ h
  have h8:=hasSum_le h2 u h4;rw[b] at h8;linarith
lemma jG {t:J} (h0:0<=t) (hd:t<=3):((t/2)*∑ k∈S 6,(t^2/4)^k/((k.factorial:J)*((k+2).factorial:J)))≤ wN t/\wN t <=((t/2)*∑ k∈S 6,(t^2/4)^k/((k.factorial:J)*((k+2).factorial:J)))+2*(t/2)*(t^2/4)^6/(((6:O).factorial:J)*((8:O).factorial:J)):=by have o:(∫ z in Q (0:D) 1,z 0*H (t*z 0))=∫ z in Q (0:D) 1,z 0*(H (t*z 0)-H (-(t*z 0)))/2:=(by have h5:Continuous (λ x:J=>x*H (t*x)):=AI.mul (Ax.comp (Ad.mul AI));have h6:Continuous (λ x:J=>x*(H (t*x)-H (-(t*x)))/2):=(AI.mul ((Ax.comp (Ad.mul AI)).sub (Ax.comp (continuous_neg.comp (Ad.mul AI))))).div_const 2;rw[wL h5,wL h6];congr 1;have s:=K9 (a:=-(R/2)) (b:=R/2) (f:=λ e=>Av e*H (t*Av e)*(AT e)^2);simp only[ML,L2,Nv,Np] at s;have hneg':(∫ e in (-(R/2))..(R/2),-(Av e*H (-(t*Av e))*(AT e)^2))=∫ e in (-(R/2))..(R/2),Av e*H (t*Av e)*(AT e)^2:=(by simpa[NN] using s);rw[intervalIntegral.integral_neg] at hneg';have p:(λ e=>Av e*(H (t*Av e)-H (-(t*Av e)))/2*(AT e)^2)=λ e=>(Av e*H (t*Av e)*(AT e)^2 - Av e*H (-(t*Av e))*(AT e)^2)/2:=(by ext e;ring);rw[p,Kx,GS];{linarith};{exact ((DR.mul (Ax.comp (Ad.mul DR))).mul (DS.pow 2)).intervalIntegrable _ _};{exact ((DR.mul (Ax.comp (continuous_neg.comp (Ad.mul DR)))).mul (DS.pow 2)).intervalIntegrable _ _});have c:∀ g:J->J,Continuous g->Dg (λ z:D=>g (z 0)) (Q 0 1) AF:=λ g hg=>(hg.comp (BY 0).continuous).continuousOn.integrableOn_compact (GK (0:D) 1) |>.mono_set F9;have h:∀ k:O,(1/R)*(∫ z in Q (0:D) 1,t^(2*k+1)*(z 0)^(2*k+2)/((2*k+1).factorial:J))=(t/2)*((t^2/4)^k/((k.factorial:J)*((k+2).factorial:J))):=(by intro k;have m:(λ z:D=>t^(2*k+1)*(z 0)^(2*k+2)/((2*k+1).factorial:J))=λ z=>(t^(2*k+1)/((2*k+1).factorial:J))*(z 0)^(2*(k+1)):=(by ext z;rw[show 2*(k+1)=2*k+2 by omega];ring);rw[m,Ke,<- AA,Bq (1/R),AA,zY (k+1)];have h3:(2*(k+1)).factorial=(2*k+2)*(2*k+1).factorial:=(by rw[show 2*(k+1)=(2*k+1)+1 by omega,F7]);have h7:(k+1).factorial=(k+1)*k.factorial:=F7 k;rw[h3,h7,HN (4:J) k,show t^(2*k+1)=t*(t^2)^k by rw[HN,Hl];ring,Lx];have u:((2*k+1).factorial:J)≠0:=(by exact_mod_cast (B9 _).ne');have v:(k.factorial:J)≠0:=(by exact_mod_cast (B9 _).ne');have w:((k+2).factorial:J)≠0:=(by exact_mod_cast (B9 _).ne');have q:((k:J)+1)≠0:=(by positivity);have h4:(4:J)^k≠0:=pow_ne_zero _ (by norm_num);push_cast;field_simp[u,v,w,q,h4];ring);have d:Dg (λ z:D=>∑ k∈S 6,t^(2*k+1)*(z 0)^(2*k+2)/((2*k+1).factorial:J)) (Q 0 1) AF:=c (λ x=>∑ k∈S 6,t^(2*k+1)*x^(2*k+2)/((2*k+1).factorial:J)) (continuous_finset_sum _ λ k _=>(Ad.mul (continuous_pow _)).div_const _);have j:Dg (λ z:D=>2*t^13*(z 0)^14/((13:O).factorial:J)) (Q 0 1) AF:=c (λ x=>2*t^13*x^14/((13:O).factorial:J)) ((Ad.mul (continuous_pow 14)).div_const _);have i:(1/R)*(∫ z in Q (0:D) 1,∑ k∈S 6,t^(2*k+1)*(z 0)^(2*k+2)/((2*k+1).factorial:J))=(t/2)*∑ k∈S 6,(t^2/4)^k/((k.factorial:J)*((k+2).factorial:J)):=(by have r:∀ k∈S 6,Dg (λ z:D=>t^(2*k+1)*(z 0)^(2*k+2)/((2*k+1).factorial:J)) (Q 0 1) AF:=λ k _=>c (λ x=>t^(2*k+1)*x^(2*k+2)/((2*k+1).factorial:J)) ((Ad.mul (continuous_pow (2*k+2))).div_const _);rw[integral_finset_sum _ r,Ar,Ar];exact Ac rfl λ k _=>h k);have n:(1/R)*(∫ z in Q (0:D) 1,2*t^13*(z 0)^14/((13:O).factorial:J))=2*(t/2)*(t^2/4)^6/(((6:O).factorial:J)*((8:O).factorial:J)):=(by have m:(λ z:D=>2*t^13*(z 0)^14/((13:O).factorial:J))=λ z=>2*(t^(2*6+1)*(z 0)^(2*6+2)/((2*6+1).factorial:J)):=(by ext z;ring);rw[m,Ke,<- AA,Bq (1/R),AA,h 6];ring);have l:∀ z∈Q (0:D) 1,|z 0|≤1/\|t*z 0|≤3:=(by intro z y;have h8:|z 0|<=1:=(by have h1:‖z 0‖<=‖z‖:=FA z 0;have h2:‖z‖<1:=(by simpa[D5,DH] using y);simpa[Au] using h1.trans h2.le);exact⟨h8,by rw[BD,Bl h0];nlinarith⟩);constructor;{rw[<- i,wN,o];refine A2 (setIntegral_mono_on d ?_ DK λ z y=>?_) (by positivity);{exact c (λ x=>x*(H (t*x)-H (-(t*x)))/2) ((AI.mul ((Ax.comp (Ad.mul AI)).sub (Ax.comp (continuous_neg.comp (Ad.mul AI))))).div_const 2)};{exact (eb h0 (l z y).1 (l z y).2).1}};{rw[<- i,<- n,<- K2,<- integral_add d j,wN,o];refine A2 (setIntegral_mono_on ?_ (d.add j) DK λ z y=>?_) (by positivity);{exact c (λ x=>x*(H (t*x)-H (-(t*x)))/2) ((AI.mul ((Ax.comp (Ad.mul AI)).sub (Ax.comp (continuous_neg.comp (Ad.mul AI))))).div_const 2)};{exact (eb h0 (l z y).1 (l z y).2).2}}
lemma jT :174008/100000<=qY (11/5:J)/\qY (11/5:J)<=174009/100000:=by have a:=zP (by norm_num:(0:J)<=11/5) (by norm_num:(11/5:J)<=3);constructor;{refine KH ?_ a.1;norm_num[A8,DP]};{refine a.2.trans ?_;norm_num[A8,DP]}
lemma jh :80823/100000<=wN (11/5:J)/\wN (11/5:J)<=80824/100000:=by have a:=jG (by norm_num:(0:J)<=11/5) (by norm_num:(11/5:J)<=3);constructor;{refine KH ?_ a.1;norm_num[A8,DP]};{refine a.2.trans ?_;norm_num[A8,DP]}
def qa (Q:O) (c:V×V):Set D:=
 let h:J:=1/(Q:J)
 {p | (c.1:J)*h<=p 0/\p 0<((c.1:J)+1)*h/\(c.2:J)*h<=p 1/\p 1<((c.2:J)+1)*h}
lemma z9 (Q:O) (c:V×V):B (qa Q c):=by have a:G (λ p:D=>p 0):=(BY 0).continuous.measurable;have b:G (λ p:D=>p 1):=(BY 1).continuous.measurable;unfold qa;exact (BX A4 a).inter ((BW a A4).inter ((BX A4 b).inter (BW b A4)))
lemma zM {Q:O} (m:0< Q) (c:V×V):AF (qa Q c)=E ((1/(Q:J))^2):=by
 let h:J:=1/(Q:J);have a:0< h:=(by dsimp only[h];positivity);have e:qa Q c=wT ⁻¹' (Ay.pi λ i:I 2=>if i=0 then Ny ((c.1:J)*h) (((c.1:J)+1)*h) else Ny ((c.2:J)*h) (((c.2:J)+1)*h)):=(by ext p;simp only[qa,A3,Ao,DD,NF,wT,GX,h];constructor;{rintro⟨g,j,k,l⟩ i;fin_cases i<;>simp[No] at g j k l ⊢<;>exact⟨‹_›,‹_›⟩};{intro f;exact⟨by simpa using (f 0).1,by simpa using (f 0).2,by simpa using (f 1).1,by simpa using (f 1).2⟩});rw[e,z6.measure_preimage (AH λ i=>by split_ifs<;>exact Nx).nullMeasurableSet,
  volume_pi_pi]
 simp only[Fin.prod_univ_two,↓reduceIte,Fin.one_eq_zero_iff,Nat.succ_ne_self,N3];have b:((c.1:J)+1)*h-(c.1:J)*h=h:=(by ring);have d:((c.2:J)+1)*h-(c.2:J)*h=h:=(by ring);rw[b,d,<- Ab a.le,sq]
lemma z8 {Q:O} (t:0< Q):Pairwise λ a b:V×V=>G8 (qa Q a) (qa Q b):=by intro a b f;rw[Ah];intro p g h;have c:(0:J)<1/(Q:J):=(by positivity);rcases g with⟨k,l,m,n⟩;rcases h with⟨o,q,r,s⟩;have i:a.1=b.1:=(by have d:(a.1:J)<(b.1:J)+1:=(by nlinarith);have e:(b.1:J)<(a.1:J)+1:=(by nlinarith);have ha':a.1< b.1+1:=(by exact_mod_cast d);have hb':b.1< a.1+1:=(by exact_mod_cast e);omega);have j:a.2=b.2:=(by have d:(a.2:J)<(b.2:J)+1:=(by nlinarith);have e:(b.2:J)<(a.2:J)+1:=(by nlinarith);have ha':a.2< b.2+1:=(by exact_mod_cast d);have hb':b.2< a.2+1:=(by exact_mod_cast e);omega);exact f (An i j)
def qi (Q:O):F (V×V):=((FL (-(Q:V)) (Q:V)) ×ˢ (FL (-(Q:V)) (Q:V))).filter (λ z=>(z.1^2+z.2^2:V)<=((Q:V)-3)^2)
lemma e4 {Q:O} (hQ:10<=Q) {c z:V×V} (hz:z∈qi Q) {p q:D} (x:p∈qa Q c) (y:q∈qa Q (c.1+z.1,c.2+z.2)):dist p q<1:=by
 have a:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q));let h:J:=1/(Q:J);have k:0< h:=(by dsimp only[h];positivity);have e:((z.1:J)*h)^2+((z.2:J)*h)^2<=(1-3*h)^2:=(by have l:(z.1^2+z.2^2:V)<=((Q:V)-3)^2:=(C.mp hz).2;have m:(z.1:J)^2+(z.2:J)^2<=((Q:J)-3)^2:=(by exact_mod_cast l);have g:=Aa m (AG h);have i:((Q:J)-3)^2*h^2=(1-3*h)^2:=(by dsimp only[h];field_simp[a.ne']);linarith[g,i]);have n:|q 0-p 0-(z.1:J)*h|<=h:=(by rcases x with⟨l,w,_,_⟩;rcases y with⟨s,t,_,_⟩;rw[BS];push_cast at s t;constructor<;>linarith);have o:|q 1-p 1-(z.2:J)*h|<=h:=(by rcases x with⟨_,_,l,w⟩;rcases y with⟨_,_,s,t⟩;rw[BS];push_cast at s t;constructor<;>linarith);have d:K (((z.1:J)*h)^2+((z.2:J)*h)^2)<=1-3*h:=by
  have r:0<=1-3*h:=(by dsimp only[h];rw[Nh];rw[BL,div_le_one a];exact_mod_cast (by omega:3<=Q))
  calc
   K (((z.1:J)*h)^2+((z.2:J)*h)^2) <= K ((1-3*h)^2):=FO e
   _ = 1-3*h:=G5 r
 let v:D:=zs ((z.1:J)*h) ((z.2:J)*h);have b:dist p q=‖q-p‖:=(by rw[dist_comm,dist_eq_norm]);rw[b];have u:‖q-p‖<=‖v‖+‖(q-p)-v‖:=by
  have:q-p=v+((q-p)-v):=(by abel)
  conv_lhs=>rw[this]
  exact norm_add_le _ _
 have j:‖v‖<=1-3*h:=(by rw[AK];simp only[Bw,Au,DF,v,mP0,mP1];exact d);have f:‖(q-p)-v‖<=2*h:=by
  rw[AK];simp only[Bw,Au,DF,Nc,v,mP0,mP1];have l:(q 0-p 0-(z.1:J)*h)^2<=h^2:=(by rw[<- DF];exact FF (by linarith[AJ (q 0-p 0-(z.1:J)*h)]) n);have w:(q 1-p 1-(z.2:J)*h)^2<=h^2:=(by rw[<- DF];exact FF (by linarith[AJ (q 1-p 1-(z.2:J)*h)]) o)
  calc
   K ((q 0-p 0-(z.1:J)*h)^2+(q 1-p 1-(z.2:J)*h)^2) <= K ((2*h)^2):=FO (by nlinarith)
   _ = 2*h:=G5 (by positivity)
 linarith
def q0 (Q Mc:O) (k:10<=Q) (l:10<=Mc):q8 where
 St:=↥(qi Q)×I Mc
 dx:=λ p=>(p.1.1.1:J)*(1/(Q:J))
 dy:=λ p=>(p.1.1.2:J)*(1/(Q:J))
 dc:=λ p=>((p.2.1+1:O):J)*(8/(Mc:J))
 lm:=λ _=>⟨(999/1000:J)*((1/(Q:J))^2/R)*(8/(Mc:J)),by positivity⟩
 hdx_le:=λ p=>by
  have a:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q))
  have d:(10:J)<=(Q:J):=(by exact_mod_cast k)
  have h:(p.1.1.1^2+p.1.1.2^2:V)<=((Q:V)-3)^2:=(C.mp p.1.2).2
  have i:(p.1.1.1:J)^2<=(Q:J)^2:=by
   have:(p.1.1.1:J)^2+(p.1.1.2:J)^2<=((Q:J)-3)^2:=(by exact_mod_cast h)
   nlinarith[AG (p.1.1.2:J)]
  rw[BD,BP (by positivity:(0:J)<1/(Q:J)),BL,div_le_one a]
  have f:|(p.1.1.1:J)|^2<=(Q:J)^2:=(by rwa[DF])
  nlinarith[AJ (p.1.1.1:J)]
 hdy_le:=λ p=>by
  have a:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q))
  have d:(10:J)<=(Q:J):=(by exact_mod_cast k)
  have h:(p.1.1.1^2+p.1.1.2^2:V)<=((Q:V)-3)^2:=(C.mp p.1.2).2
  have i:(p.1.1.2:J)^2<=(Q:J)^2:=by
   have:(p.1.1.1:J)^2+(p.1.1.2:J)^2<=((Q:J)-3)^2:=(by exact_mod_cast h)
   nlinarith[AG (p.1.1.1:J)]
  rw[BD,BP (by positivity:(0:J)<1/(Q:J)),BL,div_le_one a]
  have f:|(p.1.1.2:J)|^2<=(Q:J)^2:=(by rwa[DF])
  nlinarith[AJ (p.1.1.2:J)]
 hdc_nn:=λ p=>by positivity
 hdc_le:=λ p=>by
  have b:(0:J)<(Mc:J):=(by exact_mod_cast (by omega:0< Mc))
  have j:((p.2.1+1:O):J)<=(Mc:J):=(by exact_mod_cast p.2.isLt)
  calc
   ((p.2.1+1:O):J)*(8/(Mc:J))<=(Mc:J)*(8/(Mc:J)):=Aa j (by positivity)
   _ = 8:=by field_simp[b.ne']
 t0:=11/5
 s0:=339/200
 ht0_pos:=by norm_num
 hs0_pos:=by norm_num
 hlam_pos:=by
  have e:(0,0)∈qi Q:=by
   simp only[qi,C,AE,DM]
   refine⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,?_⟩
   nlinarith
  have c:0< AR (↥(qi Q)×I Mc):=by
   have:Nonempty (↥(qi Q)×I Mc):=⟨(⟨(0,0),e⟩,⟨0,by omega⟩)⟩
   exact Fintype.card_pos
  have g:(0:J)<(AR (↥(qi Q)×I Mc):J):=(by exact_mod_cast c)
  have a:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q))
  have b:(0:J)<(Mc:J):=(by exact_mod_cast (by omega:0< Mc))
  simp only[B8,Be,BM]
  change 0<(AR (↥(qi Q)×I Mc):J)*((999/1000:J)*((1/(Q:J))^2/R)*(8/(Mc:J)))
  positivity
lemma ji (Q Mc:O) (o:10<=Q) (p:10<=Mc):
 let S:=q0 Q Mc o p
 ∀ a b,S.mC a b=S.m0:=by
 intro S;have g:∀ a b:J,S.mC a b=(∑ j:I Mc,H (-S.s0*(((j.1+1:O):J)*(8/(Mc:J))))*(((j.1+1:O):J)*(8/(Mc:J))))/(∑ j:I Mc,H (-S.s0*(((j.1+1:O):J)*(8/(Mc:J))))):=(by intro a b;unfold q8.mC q8.pT q8.Zt;simp_rw[DL];rw[<- Gp];let f:J:=(999/1000:J)*((1/(Q:J))^2/R)*(8/(Mc:J));have c:0< f:=(by have n:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q));have k:(0:J)<(Mc:J):=(by exact_mod_cast (by omega:0< Mc));positivity);let Az:J:=∑ z:↥(qi Q),H ((S.t0+a)*((z.1.1:J)*(1/(Q:J)))+b*((z.1.2:J)*(1/(Q:J))));have d:0< Az:=(by have h:(0,0)∈qi Q:=(by simp only[qi,C,AE,DM];exact⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,by nlinarith⟩);exact AV (Ap _) (DE (λ z _=>(Ap _).le) (T (⟨(0,0),h⟩:↥(qi Q)))));have l:(∑ e:S.St,(S.lm e:J)*H ((S.t0+a)*S.dx e+b*S.dy e-S.s0*S.dc e)*S.dc e)=(f*Az)*∑ j:I Mc,H (-S.s0*(((j.1+1:O):J)*(8/(Mc:J))))*(((j.1+1:O):J)*(8/(Mc:J))):=(by change (∑ e:↥(qi Q)×I Mc,f*H ((11/5+a)*((e.1.1.1:J)*(1/(Q:J)))+b*((e.1.1.2:J)*(1/(Q:J)))-339/200*(((e.2.1+1:O):J)*(8/(Mc:J))))*(((e.2.1+1:O):J)*(8/(Mc:J))))=_;rw[Fy];have i:∀(z:↥(qi Q)) (j:I Mc),f*H ((11/5+a)*((z.1.1:J)*(1/(Q:J)))+b*((z.1.2:J)*(1/(Q:J)))-339/200*(((j.1+1:O):J)*(8/(Mc:J))))*(((j.1+1:O):J)*(8/(Mc:J)))=(f*H ((11/5+a)*((z.1.1:J)*(1/(Q:J)))+b*((z.1.2:J)*(1/(Q:J)))))*(H (-(339/200)*(((j.1+1:O):J)*(8/(Mc:J))))*(((j.1+1:O):J)*(8/(Mc:J)))):=(by intro z j;rw[sub_eq_add_neg,Bp];ring_nf);simp_rw[i,<- Ar,<- Bk,<- Ar];rfl);have m:(∑ e:S.St,(S.lm e:J)*H ((S.t0+a)*S.dx e+b*S.dy e-S.s0*S.dc e))=(f*Az)*∑ j:I Mc,H (-S.s0*(((j.1+1:O):J)*(8/(Mc:J)))):=(by change (∑ e:↥(qi Q)×I Mc,f*H ((11/5+a)*((e.1.1.1:J)*(1/(Q:J)))+b*((e.1.1.2:J)*(1/(Q:J)))-339/200*(((e.2.1+1:O):J)*(8/(Mc:J)))))=_;rw[Fy];have i:∀(z:↥(qi Q)) (j:I Mc),f*H ((11/5+a)*((z.1.1:J)*(1/(Q:J)))+b*((z.1.2:J)*(1/(Q:J)))-339/200*(((j.1+1:O):J)*(8/(Mc:J))))=(f*H ((11/5+a)*((z.1.1:J)*(1/(Q:J)))+b*((z.1.2:J)*(1/(Q:J)))))*H (-(339/200)*(((j.1+1:O):J)*(8/(Mc:J)))):=(by intro z j;rw[sub_eq_add_neg,Bp];ring_nf);simp_rw[i,<- Ar,<- Bk,<- Ar];rfl);rw[l,m,mul_div_mul_left _ _ (FC c d).ne']);intro a b;rw[g a b,q8.m0,g 0 0]
lemma j3 (Q Mc:O) (t:10<=Q) (u:10<=Mc):
 let S:=q0 Q Mc t u
 0< S.vX/\0< S.vY:=by
 intro S;have i:(0,0)∈qi Q:=(by simp only[qi,C,AE,DM];exact⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,by nlinarith⟩);have d:(1,0)∈qi Q:=(by simp only[qi,C,AE,DM];exact⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,by nlinarith⟩);have g:(0,1)∈qi Q:=(by simp only[qi,C,AE,DM];exact⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,by nlinarith⟩);have c:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q));have l:(0:J)<(Mc:J):=(by exact_mod_cast (by omega:0< Mc));have a:∀ e:S.St,0< S.pT 0 0 e:=λ e=>by
  have b:(0:J)<(S.lm e:J):=(by change 0<(999/1000:J)*((1/(Q:J))^2/R)*(8/(Mc:J));positivity);exact Hm (FC b (Ap _)) (S.zPs 0 0)
 have p:0< S.vX:=by
  unfold q8.vX;let k:S.St:=(⟨(0,0),i⟩,⟨0,by omega⟩);let m:S.St:=(⟨(1,0),d⟩,⟨0,by omega⟩);have j:S.dx k≠ S.dx m:=(by have s:S.dx k=0:=(by show ((0:V):J)*(1/(Q:J))=0;simp);have q:S.dx m=1/(Q:J):=(by show ((1:V):J)*(1/(Q:J))=1/(Q:J);simp);rw[s,q];exact (Hm NM c).ne);by_cases h0a:S.dx k=S.a0
  .
   have n:S.dx m-S.a0≠0:=(by rw[<- h0a];exact sub_ne_zero.mpr j.symm);exact AV (FC (a m) (sq_pos_of_ne_zero n))
    (DE (f:=λ e:S.St=>S.pT 0 0 e*(S.dx e-S.a0)^2) (λ e _=>Dq (S.pTn 0 0 e) (AG _)) (T m))
  {have o:S.dx k-S.a0≠0:=sub_ne_zero.mpr h0a;exact AV (FC (a k) (sq_pos_of_ne_zero o)) (DE (f:=λ e:S.St=>S.pT 0 0 e*(S.dx e-S.a0)^2) (λ e _=>Dq (S.pTn 0 0 e) (AG _)) (T k))}
 have r:0< S.vY:=(by unfold q8.vY;let h:S.St:=(⟨(0,1),g⟩,⟨0,by omega⟩);have j:S.dy h≠0:=(by have q:S.dy h=1/(Q:J):=(by show ((1:V):J)*(1/(Q:J))=1/(Q:J);simp);rw[q];exact (Hm NM c).ne');exact AV (FC (a h) (sq_pos_of_ne_zero j)) (DE (f:=λ e:S.St=>S.pT 0 0 e*(S.dy e)^2) (λ e _=>Dq (S.pTn 0 0 e) (AG _)) (T h)));exact⟨p,r⟩
lemma jm (Q Mc:O) (m:10<=Q) (n:10<=Mc):
 let S:=q0 Q Mc m n
 S.mY 0 0=0/\
 (∑ e:S.St,S.pT 0 0 e*S.dx e*S.dy e=0)/\
 (∀ ax ay,S.mC ax ay=S.m0)/\
 0< S.vX/\0< S.vY:=by
 intro S;have b:∀ z∈qi Q,(z.1,-z.2)∈qi Q:=by
  intro⟨x,y⟩ hz;simp only[qi,C,AE,DM] at hz ⊢
  refine⟨⟨hz.1.1,⟨by omega,by omega⟩⟩,?_⟩;simpa using hz.2
 let a:S.St ≃ S.St:=
  {
   toFun:=λ⟨⟨z,hz⟩,j⟩=>(⟨(z.1,-z.2),b z hz⟩,j)
   invFun:=λ⟨⟨z,hz⟩,j⟩=>(⟨(z.1,-z.2),b z hz⟩,j)
   left_inv:=λ⟨⟨⟨x,y⟩,_⟩,j⟩=>An (AN (An rfl (ML y))) rfl
   right_inv:=λ⟨⟨⟨x,y⟩,_⟩,j⟩=>An (AN (An rfl (ML y))) rfl }
 have c:∀ e:S.St,S.pT 0 0 (a e)=S.pT 0 0 e:=(by intro⟨⟨⟨x,y⟩,hz⟩,j⟩;unfold q8.pT;have k:S.dx (a (⟨(x,y),hz⟩,j))=S.dx (⟨(x,y),hz⟩,j):=rfl;have l:S.dc (a (⟨(x,y),hz⟩,j))=S.dc (⟨(x,y),hz⟩,j):=rfl;have o:S.lm (a (⟨(x,y),hz⟩,j))=S.lm (⟨(x,y),hz⟩,j):=rfl;simp only[G7,Gs,k,l,o]);have f:∀ e:S.St,S.dx (a e)=S.dx e:=λ⟨⟨⟨x,y⟩,_⟩,_⟩=>rfl;have d:∀ e:S.St,S.dy (a e)=-S.dy e:=λ⟨⟨⟨x,y⟩,_⟩,_⟩=>by
  change ((-y:V):J)*(1/(Q:J))=-((y:J)*(1/(Q:J)));simp
 have i:S.mY 0 0=0:=(by unfold q8.mY;have k:∑ e:S.St,S.pT 0 0 e*S.dy e=∑ e:S.St,S.pT 0 0 (a e)*S.dy (a e):=(HQ a _).symm;have l:∑ e:S.St,S.pT 0 0 (a e)*S.dy (a e)=-(∑ e:S.St,S.pT 0 0 e*S.dy e):=(by simp_rw[c,d,Np,LJ]);linarith);have h:∑ e:S.St,S.pT 0 0 e*S.dx e*S.dy e=0:=(by have k:∑ e:S.St,S.pT 0 0 e*S.dx e*S.dy e=∑ e:S.St,S.pT 0 0 (a e)*S.dx (a e)*S.dy (a e):=(HQ a _).symm;have l:∑ e:S.St,S.pT 0 0 (a e)*S.dx (a e)*S.dy (a e)=-(∑ e:S.St,S.pT 0 0 e*S.dx e*S.dy e):=(by simp_rw[c,f,d,Np,LJ]);linarith);have g:=j3 Q Mc m n;exact⟨i,h,ji Q Mc m n,g.1,g.2⟩
lemma e5:AF (Q (0:D) 1)=E R:=by have b:=zY 0;simp only[GG,pow_zero,Gt,MO,MU,Kt,Bb,div_one] at b;rw[setIntegral_const,GH,Bb,Kc] at b;have a:AF (Q (0:D) 1)≠⊤:=Kr.measure_lt_top.ne;rw[<- Ha a];congr 1;have c:R≠0:=Dj;field_simp[c] at b;linarith
def M_Q (Q:O):J:=((1/(Q:J))^2/R)*∑ z∈qi Q,H ((11/5:J)*((z.1:J)*(1/(Q:J))))
def u6 (Q:O):J:=((1/(Q:J))^2/R)*∑ z∈qi Q,((z.1:J)*(1/(Q:J)))*H ((11/5:J)*((z.1:J)*(1/(Q:J))))
def ec (Mc:O):J:=∑ j:I Mc,(8/(Mc:J))*H (-(339/200:J)*(((j.1+1:O):J)*(8/(Mc:J))))
def jw (Mc:O):J:=∑ j:I Mc,(8/(Mc:J))*(((j.1+1:O):J)*(8/(Mc:J)))*H (-(339/200:J)*(((j.1+1:O):J)*(8/(Mc:J))))
lemma jn (Q:O) (hQ:100<=Q):
 let U:Set D:=⋃ z∈qi Q,qa Q z
 B U/\
 U⊆Q0 (0:D) 1/\
 (AF (Q0 (0:D) 1 \ U)).toReal<=10*R*(1/(Q:J)):=by
 intro U;let h:J:=1/(Q:J);have a:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q));have d:0< h:=(by dsimp only[h];positivity);have t:h<=1/100:=(by dsimp only[h];rw[one_div_le_one_div a (by norm_num)];exact_mod_cast hQ);have k:B U:=Finset.measurableSet_biUnion _ λ z _=>z9 Q z;have q:U⊆Q0 (0:D) 1:=(by intro p hp;rcases Gi.mp hp with⟨z,hz,l⟩;have r:(0:D)∈qa Q (0,0):=(by simp only[qa,A3,Nw,Gs,Gt,Bf,N7];exact⟨FB,d,FB,d⟩);have u:=e4 (by omega) hz r (by simpa using l);simpa[D5,dist_comm] using u);have f:Q0 (0:D) (1-5*h)⊆U:=by
  intro p hp;have h3:‖p‖<1-5*h:=(by simpa[D5,DH] using hp);let z:V×V:=(⌊p 0*(Q:J)⌋,⌊p 1*(Q:J)⌋);have l:p∈qa Q z:=(by simp only[qa,A3,z];have h9:=GE (p 0*(Q:J));have ha:=DJ (p 0*(Q:J));have hb:=GE (p 1*(Q:J));have hc:=DJ (p 1*(Q:J));refine⟨?_,?_,?_,?_⟩;{rw[BL,BT a];exact h9};{rw[BL,lt_div_iff₀ a];exact ha};{rw[BL,BT a];exact hb};{rw[BL,lt_div_iff₀ a];exact hc});have x:z∈qi Q:=by
   have hd:|(z.1:J)*h-p 0|<=h:=(by rcases l with⟨y,h2,_,_⟩;rw[BS];constructor<;>linarith);have he:|(z.2:J)*h-p 1|<=h:=(by rcases l with⟨_,_,y,h2⟩;rw[BS];constructor<;>linarith);let v:D:=zs ((z.1:J)*h) ((z.2:J)*h);have h4:‖v-p‖<=2*h:=by
    rw[AK];simp only[Bw,Au,DF,Nc,v,mP0,mP1];have y:((z.1:J)*h-p 0)^2<=h^2:=(by rw[<- DF];exact FF (by linarith[AJ ((z.1:J)*h-p 0)]) hd);have h2:((z.2:J)*h-p 1)^2<=h^2:=(by rw[<- DF];exact FF (by linarith[AJ ((z.2:J)*h-p 1)]) he)
    calc
     K (((z.1:J)*h-p 0)^2+((z.2:J)*h-p 1)^2) <= K ((2*h)^2):=FO (by nlinarith)
     _ = 2*h:=G5 (by positivity)
   have e:‖v‖<=1-3*h:=by
    have hj:‖v‖<=‖v-p‖+‖p‖:=calc ‖v‖=‖(v-p)+p‖:=by congr 1;abel
     _<=‖v-p‖+‖p‖:=norm_add_le _ _
    linarith
   have h0:((z.1:J)*h)^2+((z.2:J)*h)^2<=(1-3*h)^2:=(by have y:=AK v;simp only[Bw,Au,DF,v,mP0,mP1] at y;rw[y] at e;have hf:=FF (by linarith[Lb (((z.1:J)*h)^2+((z.2:J)*h)^2)]) e;rwa[H7 (by positivity)] at hf);have m:(z.1^2+z.2^2:V)<=((Q:V)-3)^2:=(by have y:(z.1:J)^2+(z.2:J)^2<=((Q:J)-3)^2:=(by have hk:=Aa h0 (AG (Q:J));have h1':(((z.1:J)*h)^2+((z.2:J)*h)^2)*(Q:J)^2=(z.1:J)^2+(z.2:J)^2:=(by dsimp only[h];field_simp[a.ne']);have h2':(1-3*h)^2*(Q:J)^2=((Q:J)-3)^2:=(by dsimp only[h];field_simp[a.ne']);linarith);exact_mod_cast y);have n:(100:V)<=(Q:V):=(by exact_mod_cast hQ);have hg:|z.1|<=(Q:V):=(by have hl:z.1^2<=(Q:V)^2:=(by nlinarith[AG z.2,n]);exact BS.mpr ⟨by nlinarith,by nlinarith⟩);have hh:|z.2|<=(Q:V):=(by have hm:z.2^2<=(Q:V)^2:=(by nlinarith[AG z.1,n]);exact BS.mpr ⟨by nlinarith,by nlinarith⟩);simp only[qi,C,AE,DM];exact⟨⟨BS.mp hg,BS.mp hh⟩,m⟩
  exact Gi.mpr ⟨z,x,l⟩
 have g:(AF (Q0 (0:D) 1 \ U)).toReal<=10*R*h:=by
  have h5:Q0 (0:D) 1 \ U⊆Q0 (0:D) 1 \ Q0 (0:D) (1-5*h):=Set.diff_subset_diff_right f;have o:AF (Q0 (0:D) 1)=E R:=e5;have h6:Module.finrank J D=2:=(by rw[(WithLp.linearEquiv 2 J (I 2->J)).finrank_eq,Module.finrank_fin_fun]);have s:AF (Q0 (0:D) (1-5*h))=E (R*(1-5*h)^2):=(by have b:0<1-5*h:=(by linarith);have i:=Measure.addHaar_smul AF (1-5*h) (Q0 (0:D) 1);have j:(1-5*h) • Q0 (0:D) 1=Q0 (0:D) (1-5*h):=(by ext p;simp only[Set.mem_smul_set,D5,DH];constructor;{rintro⟨w,hw,rfl⟩;rw[norm_smul,Mu b.le];nlinarith};{intro hp;refine⟨(1-5*h)⁻¹ • p,?_,smul_inv_smul₀ b.ne' p⟩;rw[norm_smul,Mu (inv_nonneg.mpr b.le)];rwa[inv_mul_lt_iff₀ b,Bb]});rw[j] at i;rw[i,o,h6,Bl (AG _),<- Ab (AG _),Bq]);have c:AF (Q0 (0:D) 1 \ Q0 (0:D) (1-5*h))=E (R*(1-(1-5*h)^2)):=by
   rw[measure_diff (Metric.ball_subset_ball (by linarith)) measurableSet_ball.nullMeasurableSet
    (Kr.measure_lt_top.ne),o,s,
    <- KP _ (by positivity)]
   congr 1;ring
  have h7:=KK (by rw[c];exact D6) (Dv h5);rw[c,DU (Dq FM.le (by nlinarith[d,t]))] at h7;refine h7.trans ?_;nlinarith[FM,AG h]
 exact⟨k,q,g⟩
lemma e6 (Q:O) (hQ:100<=Q) (g:J->J) (hg:Continuous g) (B L:J) (hB:0<=B) (hL:0<=L) (hj:∀ x,|x|≤1->|g x|≤ B) (h6:∀ x y,|x|≤1->|y|≤1->|g x-g y|≤ L*|x-y|):|(((1/(Q:J))^2/R)*∑ z∈qi Q,g ((z.1:J)*(1/(Q:J)))) - ((1/R)*∫ p in Q0 (0:D) 1,g (p 0))| <=(L+10*B)*(1/(Q:J)):=by
 have m:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q));have q:(0:J)<1/(Q:J):=(by positivity);obtain⟨o,d,l⟩:=jn Q hQ;let U:Set D:=⋃ z∈qi Q,qa Q z;have e:Dg (λ p:D=>g (p 0)) (Q0 0 1) AF:=
  (hg.comp (BY 0).continuous).continuousOn.integrableOn_compact (GK 0 1) |>.mono_set F9
 have f:Dg (λ p:D=>g (p 0)) U AF:=e.mono_set d;have j:(1/(Q:J))^2*∑ z∈qi Q,g ((z.1:J)*(1/(Q:J)))=∑ z∈qi Q,∫ _p in qa Q z,g ((z.1:J)*(1/(Q:J))):=by
  rw[Ar];refine Ac rfl λ z _=>?_;rw[setIntegral_const,GH,Kc,zM (Q:=Q) (by omega),
   DU (AG _)]
 have r:(∫ p in U,g (p 0))=∑ z∈qi Q,∫ p in qa Q z,g (p 0):=
  integral_biUnion_finset (qi Q) (λ z _=>z9 Q z) (λ a _ b _ h5=>z8 (by omega) h5)
   (λ z hz=>f.mono_set (K4 hz))
 have h:(∫ p in Q0 (0:D) 1,g (p 0))=(∫ p in U,g (p 0))+(∫ p in Q0 (0:D) 1 \ U,g (p 0)):=(by rw[<- setIntegral_union disjoint_sdiff_self_right (measurableSet_ball.diff o) f (e.mono_set N8),Set.union_diff_cancel d]);have s:|((1/(Q:J))^2*∑ z∈qi Q,g ((z.1:J)*(1/(Q:J))))-(∫ p in U,g (p 0))| ≤ L*(1/(Q:J))*R:=by
  rw[j,r,<- BJ]
  calc
   |∑ z∈qi Q,((∫ _p in qa Q z,g ((z.1:J)*(1/(Q:J))))-(∫ p in qa Q z,g (p 0)))|
    ≤ ∑ z∈qi Q,|(∫ _p in qa Q z,g ((z.1:J)*(1/(Q:J))))-(∫ p in qa Q z,g (p 0))|:=DV _ _
   _≤∑ _z∈qi Q,L*(1/(Q:J))*(1/(Q:J))^2:=by
    refine Am λ z hz=>?_;have t:Dg (λ p:D=>g (p 0)) (qa Q z) AF:=f.mono_set (K4 hz);have i:Dg (λ _p:D=>g ((z.1:J)*(1/(Q:J)))) (qa Q z) AF:=continuousOn_const.integrableOn_compact (GK (0:D) 1) |>.mono_set ((K4 hz).trans (d.trans F9));rw[<- integral_sub i t];have hf:∀ p∈qa Q z,|g ((z.1:J)*(1/(Q:J)))-g (p 0)|≤ L*(1/(Q:J)):=λ p hp=>by
     have hh:|(z.1:J)*(1/(Q:J))|<=1:=(by have h1:(z.1^2+z.2^2:V)<=((Q:V)-3)^2:=(C.mp hz).2;have v:(100:J)<=(Q:J):=(by exact_mod_cast hQ);have hi:(z.1:J)^2<=(Q:J)^2:=(by have:(z.1:J)^2+(z.2:J)^2<=((Q:J)-3)^2:=(by exact_mod_cast h1);nlinarith[AG (z.2:J),v]);have ha:|(z.1:J)|<=(Q:J):=abs_le_of_sq_le_sq hi m.le;rw[BD,BP q,BL,div_le_one m];exact ha);have w:|p 0|<=1:=(by have hb:p∈Q0 (0:D) 1:=d (Gi.mpr ⟨z,hz,hp⟩);have h1:‖p 0‖<=‖p‖:=FA p 0;have h2:‖p‖<1:=(by simpa[D5,DH] using hb);simpa[Au] using h1.trans h2.le);have h0:|(z.1:J)*(1/(Q:J))-p 0|<=1/(Q:J):=(by rcases hp with⟨h1,h2,_,_⟩;rw[BS];constructor<;>linarith);exact (h6 _ _ hh w).trans (A2 h0 hL)
    have c:‖∫ p in qa Q z,(g ((z.1:J)*(1/(Q:J)))-g (p 0))‖ <=L*(1/(Q:J))*volume.real (qa Q z):=
     norm_setIntegral_le_of_norm_le_const (by rw[zM (Q:=Q) (by omega)];exact ENNReal.ofReal_lt_top)
      (λ p hp=>by simpa[Au] using hf p hp)
    rw[Kc,zM (Q:=Q) (by omega),DU (AG _),
     Au] at c
    exact c
   _ = L*(1/(Q:J))*((qi Q).card*(1/(Q:J))^2):=by rw[B8,BM];ring
   _<=L*(1/(Q:J))*R:=by
    have u:((qi Q).card:J)*(1/(Q:J))^2<=R:=by
     have hv:AF U=∑ z∈qi Q,AF (qa Q z):=
      Bc (λ a _ b _ h5=>z8 (by omega) h5)
       (λ z _=>z9 Q z)
     have h3:AF U<=AF (Q0 (0:D) 1):=Dv d;rw[hv,e5] at h3;simp_rw[zM (Q:=Q) (by omega),B8,BM] at h3;have n:=KK D6 h3;rw[ENNReal.toReal_mul,ENNReal.toReal_natCast,DU (AG _),DU FM.le] at n;exact n
    exact A2 u (by positivity)
 have k:|∫ p in Q0 (0:D) 1 \ U,g (p 0)|<=10*B*(1/(Q:J))*R:=by
  have hc:AF (Q0 (0:D) 1 \ U)<⊤:=GJ (Dv N8) Kr.measure_lt_top;have c:‖∫ p in Q0 (0:D) 1 \ U,g (p 0)‖ <=B*volume.real (Q0 (0:D) 1 \ U):=
   norm_setIntegral_le_of_norm_le_const hc λ p hp=>by
    have w:|p 0|<=1:=(by have h1:‖p 0‖<=‖p‖:=FA p 0;have h2:‖p‖<1:=(by simpa[D5,DH] using hp.1);simpa[Au] using h1.trans h2.le);simpa[Au] using hj (p 0) w
  rw[Kc,Au] at c
  calc
   |∫ p in Q0 (0:D) 1 \ U,g (p 0)|
    <= B*(AF (Q0 (0:D) 1 \ U)).toReal:=c
   _<=B*(10*R*(1/(Q:J))):=A2 l hB
   _ = 10*B*(1/(Q:J))*R:=by ring
 have h4:|((1/(Q:J))^2*∑ z∈qi Q,g ((z.1:J)*(1/(Q:J)))) - (∫ p in Q0 (0:D) 1,g (p 0))| <=(L+10*B)*(1/(Q:J))*R:=by
  rw[h]
  calc
   |((1/(Q:J))^2*∑ z∈qi Q,g ((z.1:J)*(1/(Q:J)))) -
    ((∫ p in U,g (p 0))+(∫ p in Q0 (0:D) 1 \ U,g (p 0)))|
    = |(((1/(Q:J))^2*∑ z∈qi Q,g ((z.1:J)*(1/(Q:J))))-(∫ p in U,g (p 0))) - (∫ p in Q0 (0:D) 1 \ U,g (p 0))|:=by ring_nf
   _≤|((1/(Q:J))^2*∑ z∈qi Q,g ((z.1:J)*(1/(Q:J))))-(∫ p in U,g (p 0))| +
    |∫ p in Q0 (0:D) 1 \ U,g (p 0)|:=abs_sub _ _
   _<=L*(1/(Q:J))*R+10*B*(1/(Q:J))*R:=Bv s k
   _ = (L+10*B)*(1/(Q:J))*R:=by ring
 have hd:(((1/(Q:J))^2/R)*∑ z∈qi Q,g ((z.1:J)*(1/(Q:J)))) - ((1/R)*∫ p in Q0 (0:D) 1,g (p 0))=(((1/(Q:J))^2*∑ z∈qi Q,g ((z.1:J)*(1/(Q:J)))) - (∫ p in Q0 (0:D) 1,g (p 0)))/R:=(by field_simp[Dj]);rw[hd,abs_div,BP FM,BT FM];exact h4
lemma eo (Q:O) (u:100<=Q):|M_Q Q-qY (11/5:J)|<=400/(Q:J)/\|u6 Q-wN (11/5:J)|<=400/(Q:J):=by
 have l:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q));have a:H (11/5:J)<=10:=by
  have v:H (11/15:J)<=2.15:=(by have w:=N9 (by norm_num:|(11/15:J)|<=1) (n:=4) (by norm_num);have m:=(BS.mp w).2;norm_num[A8,DP] at m;linarith);have h:H (11/5:J)=(H (11/15:J))^3:=(by rw[<- D7];congr 1;norm_num);rw[h];have i:0<=H (11/15:J):=(Ap _).le
  calc
   (H (11/15:J))^3<=(2.15:J)^3:=Fd i v 3
   _<=10:=by norm_num
 have b:∀ x y:J,|x|≤1->|y|≤1->
  |H ((11/5:J)*x)-H ((11/5:J)*y)|<=22*|x-y|:=by
  intro x y e k
  wlog hxy:x<=y generalizing x y
  {rw[FW,FW x y];exact this y x k e (le_of_not_ge hxy)};rcases eq_or_lt_of_le hxy with rfl | hlt
  {simp}
  .
   obtain⟨c,hc,f⟩:=exists_hasDerivAt_eq_slope (λ t=>H ((11/5:J)*t)) (λ t=>(11/5:J)*H ((11/5:J)*t)) hlt (Ax.comp (Ad.mul AI)).continuousOn
    (λ t _=>by
     have j:Fc (λ x=>(11/5:J)*x) (11/5:J) t:=((H5 t).const_mul (11/5:J)).congr_deriv (Bb _);exact ((GF ((11/5:J)*t)).comp t j).congr_deriv (Bq _ _))
   have g:H ((11/5:J)*y)-H ((11/5:J)*x)=(11/5:J)*H ((11/5:J)*c)*(y-x):=(by rw[eq_div_iff (sub_ne_zero.mpr hlt.ne')] at f;linarith);rw[FW,g,BD,BD,BP (by norm_num:(0:J)<11/5),
    BP (Ap _),FW]
   have o:c<=1:=hc.2.le.trans (BS.mp k).2;have p:H ((11/5:J)*c)<=10:=(Dk.mpr (by nlinarith)).trans a;have q:(11/5:J)*H ((11/5:J)*c)<=22:=(by linarith);exact Aa q (AJ _)
 constructor
 .
  have r:=e6 Q u (λ x=>H ((11/5:J)*x)) (Ax.comp (Ad.mul AI)) 10 22 (by norm_num) (by norm_num)
   (λ x e=>by
    rw[BP (Ap _)];exact (Dk.mpr (by linarith[(BS.mp e).2])).trans a)
   b
  refine r.trans ?_;rw[BL];gcongr;norm_num
 .
  have z:=e6 Q u (λ x=>x*H ((11/5:J)*x)) (AI.mul (Ax.comp (Ad.mul AI))) 10 32 (by norm_num) (by norm_num)
   (λ x e=>by
    rw[BD,BP (Ap _)];have s:H ((11/5:J)*x)<=10:=(Dk.mpr (by linarith[(BS.mp e).2])).trans a
    calc
     |x| * H ((11/5:J)*x)<=1*10:=DX e s (Ap _).le (by norm_num)
     _ = 10:=Bf _)
   (λ x y e k=>by
    have d:x*H ((11/5:J)*x)-y*H ((11/5:J)*y)=(x-y)*H ((11/5:J)*x)+y*(H ((11/5:J)*x)-H ((11/5:J)*y)):=(by ring);rw[d];have r:|(x-y)*H ((11/5:J)*x)|<=10*|x-y|:=(by rw[BD,BP (Ap _),Bq];have s:H ((11/5:J)*x)<=10:=(Dk.mpr (by linarith[(BS.mp e).2])).trans a;exact Aa s (AJ _));have h2':|y*(H ((11/5:J)*x)-H ((11/5:J)*y))|<=22*|x-y|:=by
     rw[BD]
     calc
      |y| * |H ((11/5:J)*x)-H ((11/5:J)*y)|
       <= 1*(22*|x-y|):=DX k (b x y e k) (AJ _) (by norm_num)
      _ = 22*|x-y|:=Bf _
    calc
     _<=|(x-y)*H ((11/5:J)*x)| +
      |y*(H ((11/5:J)*x)-H ((11/5:J)*y))|:=Ka _ _
     _<=10*|x-y|+22*|x-y|:=Bv r h2'
     _ = 32*|x-y|:=by ring)
  refine z.trans ?_;rw[BL];gcongr;norm_num
lemma ep (Mc:O) (hM:100000000<=Mc):58990/100000<=ec Mc/\ec Mc<=59000/100000/\58980/100000<=jw Mc/ec Mc/\jw Mc/ec Mc<=59005/100000:=by
 let d:J:=339/200;let e:J:=8/(Mc:J);have h:(0:J)<(Mc:J):=(by exact_mod_cast (by omega:0< Mc));have i:0< e:=(by dsimp only[e];positivity);have hs:e<=8/100000000:=(by dsimp only[e];gcongr;exact_mod_cast hM);have h0:H (-d*8)<=1/500000:=by
  rw[show -d*8=-(8*d) by ring,LZ,No];rw[NP (Ap _) (by norm_num)];have hj:(52/10:J)<=H d:=(by have h1:=HZ (by norm_num[d]:(0:J)<=d) 5;refine KH ?_ h1;norm_num[A8,DP,d]);have hk:H (8*d)=(H d)^8:=(by rw[<- D7];simp);rw[hk]
  calc
   (500000:J)<=(52/10:J)^8:=by norm_num
   _<=(H d)^8:=Fd (by norm_num) hj 8
 have hh:(∫ t in (0:J)..8,H (-d*t))=(1-H (-d*8))/d:=by
  have m:∀ t:J,Fc (λ x=>-H (-d*x)/d) (H (-d*t)) t:=by
   intro t;have p:Fc (λ x=>-d*x) (-d) t:=((H5 t).const_mul (-d)).congr_deriv (Bb _);have h1:=((GF (-d*t)).comp t p).neg.div_const d;exact h1.congr_deriv (by
    have hy:d≠0:=(by norm_num[d]);field_simp[hy])
  rw[Dh (λ t _=>m t) (Ax.comp (Ad.mul AI) |>.intervalIntegrable _ _)];simp only[GG,Ho];ring
 have hi:(∫ t in (0:J)..8,t*H (-d*t))=(1-(1+8*d)*H (-d*8))/d^2:=by
  have m:∀ t:J,Fc (λ x=>-(d*x+1)*H (-d*x)/d^2) (t*H (-d*t)) t:=by
   intro t;have h1:Fc (λ x=>-(d*x+1)) (-d) t:=(((H5 t).const_mul d).add_const 1).neg.congr_deriv (by simp);have p:Fc (λ x=>-d*x) (-d) t:=((H5 t).const_mul (-d)).congr_deriv (Bb _);have h2:Fc (λ x=>H (-d*x)) (H (-d*t)*(-d)) t:=(GF (-d*t)).comp t p;have hg:=(h1.mul h2).div_const (d^2);exact hg.congr_deriv (by
    have h4:d≠0:=(by norm_num[d]);field_simp[h4];ring)
  rw[Dh (λ t _=>m t) ((AI.mul (Ax.comp (Ad.mul AI))).intervalIntegrable _ _)];simp only[GG,Gt,Ho,Bb];ring
 have q:∀(f:J->J) (hf:Continuous f) (L:J),0≤ L->(∀ x y,0≤ x->x≤8->0≤ y->y≤8->|f x-f y|≤ L*|x-y|)->
  |(∑ j:I Mc,e*f (((j.1+1:O):J)*e))-(∫ t in (0:J)..8,f t)|≤8*L*e:=by
  intro f hf L hL hp;have r:(∫ t in (0:J)..8,f t)=∑ j:I Mc,∫ t in ((j.1:J)*e)..(((j.1+1:O):J)*e),f t:=by
   have hm:∀ k:O,(∫ t in (0:J)..((k:J)*e),f t)=∑ j∈S k,∫ t in ((j:J)*e)..(((j+1:O):J)*e),f t:=by
    intro k;induction k with
    | zero=>simp
    | succ k ih=>rw[A8,<- ih,intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
   have h8:((Mc:J)*e)=8:=(by dsimp only[e];field_simp[h.ne']);rw[<- h8,hm Mc,<- K5]
  have s:∀ j:I Mc,e*f (((j.1+1:O):J)*e)=∫ _t in ((j.1:J)*e)..(((j.1+1:O):J)*e),f (((j.1+1:O):J)*e):=(by intro j;rw[intervalIntegral.integral_const,GH];push_cast;ring);rw[r];simp_rw[s];rw[<- BJ]
  calc
   |∑ j:I Mc,((∫ _t in ((j.1:J)*e)..(((j.1+1:O):J)*e),f (((j.1+1:O):J)*e)) -
    (∫ t in ((j.1:J)*e)..(((j.1+1:O):J)*e),f t))|
    ≤ ∑ j:I Mc,|(∫ _t in ((j.1:J)*e)..(((j.1+1:O):J)*e),f (((j.1+1:O):J)*e)) - (∫ t in ((j.1:J)*e)..(((j.1+1:O):J)*e),f t)|:=DV _ _
   _≤∑ _j:I Mc,L*e*e:=by
    refine Am λ j _=>?_;rw[<- GS (Ad.intervalIntegrable _ _) (hf.intervalIntegrable _ _)];have h5:(j.1:J)*e<=((j.1+1:O):J)*e:=(by push_cast;linarith);have z:((j.1+1:O):J)*e<=8:=by
     have h1:((j.1+1:O):J)<=(Mc:J):=(by exact_mod_cast j.isLt)
     calc
      ((j.1+1:O):J)*e<=(Mc:J)*e:=Aa h1 i.le
      _ = 8:=by dsimp only[e];field_simp[h.ne']
    have v:=intervalIntegral.norm_integral_le_of_norm_le_const (C:=L*e) (f:=λ t=>f (((j.1+1:O):J)*e)-f t) (a:=(j.1:J)*e) (b:=((j.1+1:O):J)*e)
     λ t ht=>by
      rw[Set.uIoc_of_le h5] at ht;have u:|((j.1+1:O):J)*e-t|<=e:=(by rw[Bl (by linarith[ht.2])];push_cast;linarith[ht.1]);simpa[Au] using (hp _ _ (by positivity) z (by linarith[ht.1,Dq (B2 j.1) i.le])
       (ht.2.trans z)).trans (A2 u hL)
    have hn:((j.1+1:O):J)*e-(j.1:J)*e=e:=(by push_cast;ring);rw[Au,hn,BP i] at v;exact v
   _ = 8*L*e:=by
    rw[B8,Be,Bd,BM];have h8:(Mc:J)*e=8:=(by dsimp only[e];field_simp[h.ne'])
    calc
     (Mc:J)*(L*e*e)=((Mc:J)*e)*L*e:=by ring
     _ = 8*L*e:=by rw[h8]
 have g:∀ x y:J,0≤ x->x≤8->0≤ y->y≤8->
  |H (-d*x)-H (-d*y)|<=2*|x-y|:=by
  intro x y hb _ hd _
  wlog hxy:x<=y generalizing x y
  {rw[FW,FW x y];exact this y x hd ‹_› hb ‹_› (le_of_not_ge hxy)};rcases eq_or_lt_of_le hxy with rfl | hlt
  {simp}
  .
   obtain⟨c,hc,he⟩:=exists_hasDerivAt_eq_slope (λ t=>H (-d*t)) (λ t=>-d*H (-d*t)) hlt (Ax.comp (Ad.mul AI)).continuousOn
    (λ t _=>by
     have p:Fc (λ x=>-d*x) (-d) t:=((H5 t).const_mul (-d)).congr_deriv (Bb _);exact ((GF (-d*t)).comp t p).congr_deriv (Bq _ _))
   have u:H (-d*y)-H (-d*x)=-d*H (-d*c)*(y-x):=(by rw[eq_div_iff (sub_ne_zero.mpr hlt.ne')] at he;linarith);rw[FW,u,BD,BD,Nq,BP (by norm_num[d]:0< d),
    BP (Ap _),FW]
   have hF:0<=c:=hb.trans hc.1.le;have ho:H (-d*c)<=1:=HE.mpr (by nlinarith[show (0:J)< d by norm_num[d]]);have h2:d*H (-d*c)<=2:=(by nlinarith[show (0:J)< d by norm_num[d],show d<=2 by norm_num[d],Ap (-d*c)]);exact Aa h2 (AJ _)
 have n:=q (λ t=>H (-d*t)) (Ax.comp (Ad.mul AI)) 2 (by norm_num) g;have o:=q (λ t=>t*H (-d*t)) (AI.mul (Ax.comp (Ad.mul AI))) 20 (by norm_num)
  (λ x y hb hE hd hr=>by
   have h6:x*H (-d*x)-y*H (-d*y)=(x-y)*H (-d*x)+y*(H (-d*x)-H (-d*y)):=(by ring);rw[h6];have ho:H (-d*x)<=1:=HE.mpr (by nlinarith[show (0:J)< d by norm_num[d]]);have h1:|(x-y)*H (-d*x)|<=1*|x-y|:=(by rw[BD,BP (Ap _),Bq];exact Aa ho (AJ _));have h2:|y*(H (-d*x)-H (-d*y))|<=16*|x-y|:=by
    rw[BD,Bl hd]
    calc
     y*|H (-d*x)-H (-d*y)|<=8*(2*|x-y|):=DX hr (g x y hb hE hd hr) (AJ _) (by norm_num)
     _ = 16*|x-y|:=by ring
   calc
    _<=|(x-y)*H (-d*x)|+|y*(H (-d*x)-H (-d*y))|:=Ka _ _
    _<=1*|x-y|+16*|x-y|:=Bv h1 h2
    _<=20*|x-y|:=by linarith[AJ (x-y)])
 rw[hh] at n;rw[hi] at o;have h7:ec Mc=∑ j:I Mc,e*H (-d*(((j.1+1:O):J)*e)):=rfl;have h9:jw Mc=∑ j:I Mc,e*((((j.1+1:O):J)*e)*H (-d*(((j.1+1:O):J)*e))):=by unfold jw;refine Ac rfl λ j _=>by ring
 rw[<- h7] at n;rw[<- h9] at o;have w:0<=d:=(by norm_num[d]);have l:0<=d^2:=(by positivity);have hA:58996/100000<=(1-H (-d*8))/d:=(by have:(1-(1/500000:J))/d<=(1-H (-d*8))/d:=D0 (by linarith) w;refine KH ?_ this;norm_num[d]);have hB:(1-H (-d*8))/d<=58998/100000:=(by have:(1-H (-d*8))/d<=1/d:=D0 (by linarith[Ap (-d*8)]) w;refine this.trans ?_;norm_num[d]);have hC:34805/100000<=(1-(1+8*d)*H (-d*8))/d^2:=(by have hg:(1+8*d)*H (-d*8)<=(1+8*d)*(1/500000:J):=A2 h0 (by norm_num[d]);have:(1-(1+8*d)*(1/500000:J))/d^2<=(1-(1+8*d)*H (-d*8))/d^2:=D0 (by linarith) l;refine KH ?_ this;norm_num[d]);have hD:(1-(1+8*d)*H (-d*8))/d^2<=34807/100000:=(by have hG:0<=(1+8*d)*H (-d*8):=(by positivity);have:(1-(1+8*d)*H (-d*8))/d^2<=1/d^2:=D0 (by linarith) l;refine this.trans ?_;norm_num[d]);have hu:58995/100000<=ec Mc:=(by have:=(BS.mp n).1;linarith);have ha:ec Mc<=59000/100000:=(by have:=(BS.mp n).2;linarith);have hv:34803/100000<=jw Mc:=(by have:=(BS.mp o).1;linarith);have hw:jw Mc<=34809/100000:=(by have:=(BS.mp o).2;linarith);refine⟨by linarith,ha,?_,?_⟩;{rw[DN (by linarith)];linarith};{rw[BT (by linarith)];linarith}
lemma eq :
 ∃(Q Mc:O) (hQ:10≤ Q) (hM:10≤ Mc),
  let S:=q0 Q Mc hQ hM
  S.mY 0 0=0/\
  (∑ e:S.St,S.pT 0 0 e*S.dx e*S.dy e=0)/\
  (∀ ax ay,S.mC ax ay=S.m0)/\
  0< S.vX/\0< S.vY/\0< S.a0/\
  1< S.gPh/\S.m0/S.a0<1271/1000:=by
 refine⟨10000000,100000000,by norm_num,by norm_num,?_⟩;intro S;have d:=jm 10000000 100000000 (by norm_num) (by norm_num);have h:=eo 10000000 (by norm_num);have l:=ep 100000000 (by norm_num);have h3:=jT;have h0:=jh;have v:174000/100000<=M_Q 10000000:=(by have:=(BS.mp h.1).1;norm_num at this;linarith);have w:M_Q 10000000<=174015/100000:=(by have:=(BS.mp h.1).2;norm_num at this;linarith);have q:80815/100000<=u6 10000000:=(by have:=(BS.mp h.2).1;norm_num at this;linarith);have r:u6 10000000<=80830/100000:=(by have:=(BS.mp h.2).2;norm_num at this;linarith);have b:S.Zt 0 0=(999/1000:J)*M_Q 10000000*ec 100000000:=(by unfold q8.Zt M_Q ec;change (∑ e:↥(qi 10000000)×I 100000000,(999/1000:J)*((1/(10000000:J))^2/R)*(8/(100000000:J))*H (((11/5:J)+0)*((e.1.1.1:J)*(1/(10000000:J)))+0*((e.1.1.2:J)*(1/(10000000:J))) - (339/200:J)*(((e.2.1+1:O):J)*(8/(100000000:J)))))=_;rw[Fy];simp only[G7,Gs];have f:∀(z:↥(qi 10000000)) (j:I 100000000),(999/1000:J)*((1/(10000000:J))^2/R)*(8/(100000000:J))*H ((11/5:J)*((z.1.1:J)*(1/(10000000:J))) - (339/200:J)*(((j.1+1:O):J)*(8/(100000000:J))))=((999/1000:J)*((1/(10000000:J))^2/R)*H ((11/5:J)*((z.1.1:J)*(1/(10000000:J)))))*((8/(100000000:J))*H (-(339/200:J)*(((j.1+1:O):J)*(8/(100000000:J))))):=(by intro z j;rw[sub_eq_add_neg,Bp];ring_nf);simp_rw[f,<- Ar,<- Bk];rw[<- Ar,Gz (qi 10000000) (λ z:V×V=>H ((11/5:J)*((z.1:J)*(1/(10000000:J)))))];simp only[LF];ring);have c:S.a0=u6 10000000/M_Q 10000000:=(by unfold q8.a0 q8.mX q8.pT;simp_rw[DL];rw[<- Gp,b];have g:(∑ e:S.St,(S.lm e:J)*H ((S.t0+0)*S.dx e+0*S.dy e-S.s0*S.dc e)*S.dx e)=(999/1000:J)*u6 10000000*ec 100000000:=(by unfold u6 ec;change (∑ e:↥(qi 10000000)×I 100000000,(999/1000:J)*((1/(10000000:J))^2/R)*(8/(100000000:J))*H (((11/5:J)+0)*((e.1.1.1:J)*(1/(10000000:J)))+0*((e.1.1.2:J)*(1/(10000000:J))) - (339/200:J)*(((e.2.1+1:O):J)*(8/(100000000:J))))*((e.1.1.1:J)*(1/(10000000:J))))=_;rw[Fy];simp only[G7,Gs];have f:∀(z:↥(qi 10000000)) (j:I 100000000),(999/1000:J)*((1/(10000000:J))^2/R)*(8/(100000000:J))*H ((11/5:J)*((z.1.1:J)*(1/(10000000:J))) - (339/200:J)*(((j.1+1:O):J)*(8/(100000000:J))))*((z.1.1:J)*(1/(10000000:J)))=((999/1000:J)*((1/(10000000:J))^2/R)*(((z.1.1:J)*(1/(10000000:J)))*H ((11/5:J)*((z.1.1:J)*(1/(10000000:J))))))*((8/(100000000:J))*H (-(339/200:J)*(((j.1+1:O):J)*(8/(100000000:J))))):=(by intro z j;rw[sub_eq_add_neg,Bp];ring_nf);simp_rw[f,<- Ar,<- Bk];rw[<- Ar,Gz (qi 10000000) (λ z:V×V=>((z.1:J)*(1/(10000000:J)))*H ((11/5:J)*((z.1:J)*(1/(10000000:J)))))];simp only[LF];ring);rw[g];have i:ec 100000000≠0:=(by linarith);field_simp[i]);have a:S.m0=jw 100000000/ec 100000000:=(by unfold q8.m0 q8.mC q8.pT;simp_rw[DL];rw[<- Gp,b];have g:(∑ e:S.St,(S.lm e:J)*H ((S.t0+0)*S.dx e+0*S.dy e-S.s0*S.dc e)*S.dc e)=(999/1000:J)*M_Q 10000000*jw 100000000:=(by unfold M_Q jw;change (∑ e:↥(qi 10000000)×I 100000000,(999/1000:J)*((1/(10000000:J))^2/R)*(8/(100000000:J))*H (((11/5:J)+0)*((e.1.1.1:J)*(1/(10000000:J)))+0*((e.1.1.2:J)*(1/(10000000:J))) - (339/200:J)*(((e.2.1+1:O):J)*(8/(100000000:J))))*(((e.2.1+1:O):J)*(8/(100000000:J))))=_;rw[Fy];simp only[G7,Gs];have f:∀(z:↥(qi 10000000)) (j:I 100000000),(999/1000:J)*((1/(10000000:J))^2/R)*(8/(100000000:J))*H ((11/5:J)*((z.1.1:J)*(1/(10000000:J))) - (339/200:J)*(((j.1+1:O):J)*(8/(100000000:J))))*(((j.1+1:O):J)*(8/(100000000:J)))=((999/1000:J)*((1/(10000000:J))^2/R)*H ((11/5:J)*((z.1.1:J)*(1/(10000000:J)))))*((8/(100000000:J))*(((j.1+1:O):J)*(8/(100000000:J)))*H (-(339/200:J)*(((j.1+1:O):J)*(8/(100000000:J))))):=(by intro z j;rw[sub_eq_add_neg,Bp];ring_nf);simp_rw[f,<- Ar,<- Bk];rw[<- Ar,Gz (qi 10000000) (λ z:V×V=>H ((11/5:J)*((z.1:J)*(1/(10000000:J)))))];simp only[LF];ring);rw[g];have k:M_Q 10000000≠0:=(by linarith);field_simp[k]);have x:46440/100000<=S.a0:=(by rw[c,DN (by linarith)];linarith);have y:S.a0<=46455/100000:=(by rw[c,BT (by linarith)];linarith);have s:58980/100000<=S.m0:=(by rw[a];exact l.2.2.1);have t:S.m0<=59005/100000:=(by rw[a];exact l.2.2.2);refine⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2,by linarith,?_,?_⟩;{unfold q8.gPh;rw[b];have h2:(999/1000:J)*(174000/100000)*(58990/100000) <=(999/1000:J)*M_Q 10000000*ec 100000000:=(by have h1:(999/1000:J)*(174000/100000)<=(999/1000:J)*M_Q 10000000:=(by linarith);exact DX h1 l.1 (by norm_num) (by linarith));have o:-(11/5:J)*S.a0+(339/200:J)*S.m0>=-(223/10000:J):=(by linarith);have u:1-(223/10000:J)<=H (-(11/5:J)*S.a0+(339/200:J)*S.m0):=(by have:=HF (-(11/5:J)*S.a0+(339/200:J)*S.m0);linarith);have p:(999/1000:J)*(174000/100000)*(58990/100000)*(1-223/10000)>1:=(by norm_num);have m:S.t0=11/5:=rfl;have n:S.s0=339/200:=rfl;rw[m,n];nlinarith};{rw[div_lt_iff₀ (by linarith)];linarith}
lemma wR {n:Type*} {α:Type*} [Ft α] (μ:n->M α) [∀ i,Bz (μ i)] (p:n->Prop):At (λ(f:n->α)=>((λ i:{i // p i}=>f i.1),(λ i:{i // ¬ p i}=>f i.1))) (Af μ) ((Af λ i:{i // p i}=>μ i.1).prod (Af λ i:{i // ¬ p i}=>μ i.1)):=by
 let e:(n->α) ≃ᵐ ({i // p i}->α)×({i // ¬ p i}->α):=
  {
   toEquiv:=BB p (λ _:n=>α)
   measurable_toFun:=(As _ λ i=>A1 i.1).prodMk (As _ λ i=>A1 i.1)
   measurable_invFun:=by
    refine As _ λ i=>?_;by_cases hp:p i;{have o:(λ x:({i // p i}->α)×({i // ¬ p i}->α)=>(BB p (λ _:n=>α)).symm x i)=λ x=>x.1 ⟨i,hp⟩:=(by funext x;simp[BB,hp]);rw[o];exact (A1 (⟨i,hp⟩:{i // p i})).comp Bt}
    . have o:(λ x:({i // p i}->α)×({i // ¬ p i}->α)=>(BB p (λ _:n=>α)).symm x i)=λ x=>x.2 ⟨i,hp⟩:=(by funext x;simp[BB,hp]);rw[o];exact (A1 (⟨i,hp⟩:{i // ¬ p i})).comp BF }
 let a:=Af (λ i:{i // p i}=>μ i.1);let b:=Af (λ i:{i // ¬ p i}=>μ i.1);have q:(a.prod b).map e.symm=Af μ:=(by refine Hb μ λ s t u=>?_;rw[B4 e.symm.measurable (GU s.countable_toSet λ i _=>u i)];let d:F {i // p i}:=s.subtype p;let g:F {i // ¬ p i}:=s.subtype (λ i=>¬ p i);let l:{i // p i}->Set α:=λ i=>t i.1;let m:{i // ¬ p i}->Set α:=λ i=>t i.1;have r:e.symm ⁻¹' ((s:Set n).pi t)=((d:Set {i // p i}).pi l) ×ˢ ((g:Set {i // ¬ p i}).pi m):=(by ext ⟨f₁,f₂⟩;simp only[Ao,Hn,Df,FS,d,g,l,m,GR,e,MeasurableEquiv.coe_mk,BK];constructor;{intro h;refine⟨λ i c=>?_,λ i c=>?_⟩;{have:=h i.1 c;simpa[BB,i.2] using this};{have:=h i.1 c;simpa[BB,i.2] using this}};{rintro⟨o,v⟩ i c;by_cases hp:p i;{simpa[BB,hp] using o ⟨i,hp⟩ c};{simpa[BB,hp] using v ⟨i,hp⟩ c}});rw[r,Fb];dsimp only[a,b];rw[BA _ (λ i _=>u i.1),BA _ (λ i _=>u i.1)];have j:∏ i∈d,μ i.1 (t i.1)=∏ i∈s.filter p,μ i (t i):=(by refine MI (λ i=>i.1) (λ i c=>C.mpr ⟨GR.mp c,i.2⟩) (λ _ _ _ _ h=>AN h) (λ i c=>⟨⟨i,(C.mp c).2⟩,GR.mpr (C.mp c).1,rfl⟩) (λ _ _=>rfl));have k:∏ i∈g,μ i.1 (t i.1)=∏ i∈s.filter (λ i=>¬ p i),μ i (t i):=(by refine MI (λ i=>i.1) (λ i c=>C.mpr ⟨GR.mp c,i.2⟩) (λ _ _ _ _ h=>AN h) (λ i c=>⟨⟨i,(C.mp c).2⟩,GR.mpr (C.mp c).1,rfl⟩) (λ _ _=>rfl));rw[j,k,Finset.prod_filter_mul_prod_filter_not]);refine⟨e.measurable,?_⟩;change (Af μ).map e=a.prod b;have o:(Af μ).map e=((a.prod b).map e.symm).map e:=(by rw[q]);rw[o,Kg e.measurable e.symm.measurable];simp
lemma zy {g:Type*} [Kk g] {α:Type*} [Ft α] (μ:g->M α) [∀ i,Bz (μ i)] (a F:F0 g) (l:G8 F a):At (λ(f:{i:g // i∉a}->α)=>((λ i:↥F=>f ⟨i.1,AY.mp l i.2⟩),(λ i:{i:g // i∉a∪F}=>f ⟨i.1,λ h=>i.2 (B1 F h)⟩))) (Af λ i:{i:g // i∉a}=>μ i.1) ((Ai λ i:↥F=>μ i.1).prod (Af λ i:{i:g // i∉a∪F}=>μ i.1)):=by
 let p:{i:g // i∉a}->Prop:=λ i=>i.1∈F;have z:=wR (μ:=λ i:{i:g // i∉a}=>μ i.1) p;let m:{i:{i:g // i∉a} // p i} ≃ ↥F:=
  {
   toFun:=λ x=>⟨x.1.1,x.2⟩
   invFun:=λ y=>⟨⟨y.1,AY.mp l y.2⟩,y.2⟩
   left_inv:=λ⟨⟨_,_⟩,_⟩=>rfl
   right_inv:=λ⟨_,_⟩=>rfl }
 let n:{i:{i:g // i∉a} // ¬ p i} ≃ {i:g // i∉a∪F}:=
  {
   toFun:=λ x=>⟨x.1.1,λ h=>by
    rcases Hi.mp h with h1 | h2;{exact x.1.2 h1}
    . exact x.2 h2⟩
   invFun:=λ y=>⟨⟨y.1,λ h=>y.2 (B1 F h)⟩,λ h=>y.2 (D1 a h)⟩
   left_inv:=λ⟨⟨_,_⟩,_⟩=>rfl
   right_inv:=λ⟨_,_⟩=>rfl }
 let b:({i:{i:g // i∉a} // p i}->α)->(↥F->α):=λ f j=>f (m.symm j);let c:({i:{i:g // i∉a} // ¬ p i}->α)->({i:g // i∉a∪F}->α):=λ f j=>f (n.symm j);have d:G b:=As _ λ j=>A1 (m.symm j);have e:G c:=As _ λ j=>A1 (n.symm j);have u:At b (Af λ i:{i:{i:g // i∉a} // p i}=>μ i.1.1) (Ai λ i:↥F=>μ i.1):=by rw[<- Measure.infinitePi_eq_pi (λ i:↥F=>μ i.1)];refine⟨d,Hb (λ i:↥F=>μ i.1) λ s t w=>?_⟩;rw[B4 d (GU s.countable_toSet λ i _=>w i)];have k:b ⁻¹' ((s:Set ↥F).pi t)=((s.map m.symm.toEmbedding:F0 _):Set _).pi (λ j=>t (m j)):=(by ext f;simp only[Ao,Hn,Df,KA,LL,b];constructor;{rintro q j ⟨i,r,rfl⟩;simpa using q i r};{intro q i r;simpa using q (m.symm i) ⟨i,r,rfl⟩});rw[k,BA _ (λ j _=>w (m j)),Lh];refine A9 rfl λ i _=>by simp[m]
 have v:At c (Af λ i:{i:{i:g // i∉a} // ¬ p i}=>μ i.1.1) (Af λ i:{i:g // i∉a∪F}=>μ i.1):=by refine⟨e,Hb (λ i:{i:g // i∉a∪F}=>μ i.1) λ s t w=>?_⟩;rw[B4 e (GU s.countable_toSet λ i _=>w i)];have k:c ⁻¹' ((s:Set {i:g // i∉a∪F}).pi t)=((s.map n.symm.toEmbedding:F0 _):Set _).pi (λ j=>t (n j)):=(by ext f;simp only[Ao,Hn,Df,KA,LL,c];constructor;{rintro q j ⟨i,r,rfl⟩;simpa using q i r};{intro q i r;simpa using q (n.symm i) ⟨i,r,rfl⟩});rw[k,BA _ (λ j _=>w (n j)),Lh];refine A9 rfl λ i _=>by simp[n]
 have o:=(u.prod v).comp z;convert o using 1;funext f;ext i<;>rfl
inductive q3 (α:Type*):Type _
 | ret (a:α):q3 α
 | query (F:F0 (Dp Z)) (β:Type) [Dx β]
  (obs:(↥F->J)->β)
  (hobs:∀ b:β,B (obs ⁻¹' {b}))
  (next:β->q3 α):q3 α
namespace q3
def eval {α:Type*}:q3 α->qu->α
 | .ret a,_=>a
 | @q3.query _ _ _ _ obs _ next,b=>(next (obs (λ e=>b e.1))).eval b
def bind {α c:Type*}:q3 α->(α->q3 c)->q3 c
 | .ret a,k=>k a
 | @q3.query _ F γ inst obs hobs next,k=>@q3.query _ F γ inst obs hobs (λ b=>(next b).bind k)
@[simp] lemma eBd {α c:Type*} (p:q3 α) (k:α->q3 c) (ωd:qu):(p.bind k).eval ωd=(k (p.eval ωd)).eval ωd:=by
 induction p with
 | ret a=>rfl
 | query F γ obs hobs next ih=>exact ih (obs (λ e=>ωd e.1))
def Fr {α:Type*}:F0 (Dp Z)->q3 α->Prop
 | _,.ret _=>True
 | avoid,@q3.query _ F _ _ _ _ next=>G8 F avoid/\∀ b,(next b).Fr (avoid∪F)
def IS {α:Type*} (E:Set (Dp Z)):q3 α->Prop
 | .ret _=>True
 | @q3.query _ F _ _ _ _ next=>(∀ e∈F,e∈E)/\∀ b,(next b).IS E
lemma IS.eval_congr {α:Type*} {E:Set (Dp Z)} {p:q3 α} (f:p.IS E) {b c:qu} (d:∀ e∈E,b e=c e):p.eval b=p.eval c:=by
 induction p with
 | ret a=>rfl
 | query F β obs hobs next ih=>have g:(λ e:↥F=>b e.1)=(λ e:↥F=>c e.1):=(by funext e;exact d e.1 (f.1 e.1 e.2));simp only[eval,g];exact ih _ (f.2 _)
lemma IS.bind {α d:Type*} {E:Set (Dp Z)} {p:q3 α} {k:α->q3 d} (c:p.IS E) (e:∀ a,(k a).IS E):(p.bind k).IS E:=by
 induction p with
 | ret a=>exact e a
 | query F γ obs hobs next ih=>exact⟨c.1,λ b=>ih b (c.2 b)⟩
def prob {α:Type*}:q3 α->(α->Prop)->Y
 | .ret a,P=>if P a then 1 else 0
 | @q3.query _ F _ _ obs _ next,P=>∑ b,(Ai λ _:↥F=>q9) (obs ⁻¹' {b})*(next b).prob P
lemma prob_mono {α:Type*} (p:q3 α) {P Q:α->Prop} (h:∀ a,P a->Q a):p.prob P<=p.prob Q:=by
 induction p with
 | ret a=>simp only[prob];split_ifs with c d;{exact FB};{exact Di (h a c) d};{exact bot_le};{exact FB}
 | query F β obs hobs next ih=>exact Am λ b _=>by gcongr;exact ih b
lemma prob_le_one {α:Type*} (p:q3 α) (P:α->Prop):p.prob P<=1:=by
 induction p with
 | ret a=>simp only[prob];split_ifs<;>simp
 | query F β obs hobs next ih=>
  calc
   ∑ b,(Ai λ _:↥F=>q9) (obs ⁻¹' {b})*(next b).prob P ≤ ∑ b,(Ai λ _:↥F=>q9) (obs ⁻¹' {b})*1:=Am λ b _=>by gcongr;exact ih b
   _ = ∑ b,(Ai λ _:↥F=>q9) (obs ⁻¹' {b}):=by simp
   _ = (Ai λ _:↥F=>q9) (⋃ b∈(U:F0 β),obs ⁻¹' {b}):=by exact (Bc (λ e _ f _ d=>Ah.mpr λ x g h=>d (g.symm.trans h)) (λ b _=>hobs b)).symm
   _ = 1:=by have c:(⋃ b∈(U:F0 β),obs ⁻¹' {b})=Ay:=(by ext x;simp);rw[c,BH]
lemma prob_add_compl {α:Type*} (p:q3 α) (P:α->Prop):p.prob P+p.prob (λ a=>¬ P a)=1:=by
 induction p with
 | ret a=>by_cases h:P a<;>simp[prob,h]
 | query F β obs hobs next ih=>
  simp only[prob,<- AO];have d:∀ b:β,(Ai λ _:↥F=>q9) (obs ⁻¹' {b})*(next b).prob P+(Ai λ _:↥F=>q9) (obs ⁻¹' {b})*(next b).prob (λ a=>¬ P a)=(Ai λ _:↥F=>q9) (obs ⁻¹' {b}):=λ b=>by
   rw[<- K2,ih b,Bb]
  simp_rw[d];rw[<- Bc (λ f _ g _ e=>Ah.mpr λ x i j=>e (i.symm.trans j)) (λ b _=>hobs b)];have c:(⋃ b∈(U:F0 β),obs ⁻¹' {b})=Ay:=(by ext x;simp);rw[c,BH]
lemma prob_or_le {α:Type*} (p:q3 α) (P Q:α->Prop):p.prob (λ a=>P a\/Q a)<=p.prob P+p.prob Q:=by
 induction p with
 | ret a=>by_cases h1:P a<;>by_cases h2:Q a<;>simp[prob,h1,h2]
 | query F β obs hobs next ih=>simp only[prob,<- AO];refine Am λ b _=>?_;rw[<- K2];gcongr;exact ih b
lemma prob_bind_le {α c:Type*} (p:q3 α) (k:α->q3 c) (Q:c->Prop) (P:α->Prop) {r:Y} (d:∀ a,P a->(k a).prob Q≤ r):(p.bind k).prob Q<=p.prob (λ a=>¬ P a)+p.prob P*r:=by
 induction p with
 | ret a=>by_cases hP:P a;{simp only[bind,prob,hP,not_true_eq_false,↓reduceIte,Gt,Bf];exact d a hP};{simp only[bind,prob,hP,not_false_eq_true,↓reduceIte,Gs,G7];exact (k a).prob_le_one Q}
 | query F γ obs hobs next ih=>
  simp only[bind,prob]
  calc
   ∑ b,(Ai λ _:↥F=>q9) (obs ⁻¹' {b})*((next b).bind k).prob Q ≤ ∑ b,(Ai λ _:↥F=>q9) (obs ⁻¹' {b})*((next b).prob (λ a=>¬ P a)+(next b).prob P*r):=Am λ b _=>by gcongr;exact ih b
   _ = (∑ b,(Ai λ _:↥F=>q9) (obs ⁻¹' {b})*(next b).prob (λ a=>¬ P a))+(∑ b,(Ai λ _:↥F=>q9) (obs ⁻¹' {b})*(next b).prob P)*r:=by simp_rw[K2,AO,Bk,AA]
lemma pBE {α i:Type*} (p:q3 α) (k:α->q3 i) (Q:i->Prop) {c:Y} (m:∀ a,(k a).prob Q=c):(p.bind k).prob Q=c:=by
 induction p with
 | ret a=>simp[bind,m a]
 | query F γ obs hobs next ih=>simp only[bind,prob,ih];rw[<- Bk];have d:∑ b:γ,(Ai λ _:↥F=>q9) (obs ⁻¹' {b})=1:=(by rw[<- Bc (λ g _ h _ f=>Ah.mpr λ x j l=>f (j.symm.trans l)) (λ b _=>hobs b)];have e:(⋃ b∈(U:F0 γ),obs ⁻¹' {b})=Ay:=(by ext x;simp);rw[e,BH]);rw[d,Bf]
def eRs {α:Type*}:(p:q3 α)->(c:F0 (Dp Z))->p.Fr c->({e:Dp Z // e∉c}->J)->α
 | .ret a,_,_,_=>a
 | @q3.query _ F _ _ obs _ next,c,⟨hdisj,hnext⟩,f=>
  let b:=obs (λ e=>f ⟨e.1,AY.mp hdisj e.2⟩)
  (next b).eRs (c∪F) (hnext b) (λ e=>f ⟨e.1,λ h=>e.2 (B1 F h)⟩)
lemma evalRest_eq_eval {α:Type*} (p:q3 α) (b:F0 (Dp Z)) (f:p.Fr b) (ωd:qu):p.eRs b f (λ e=>ωd e.1)=p.eval ωd:=by
 induction p generalizing b with
 | ret a=>rfl
 | query F β obs hobs next ih=>rcases f with⟨d,c⟩;exact ih (obs (λ e=>ωd e.1)) (b∪F) (c _)
lemma mER {α:Type*} (p:q3 α) (c:F0 (Dp Z)) (v:p.Fr c) (P:α->Prop):B0 {f:{e:Dp Z // e∉c}->J | P (p.eRs c v f)}/\(Af λ _:{e:Dp Z // e∉c}=>q9) {f | P (p.eRs c v f)}=p.prob P:=by
 induction p generalizing c with
 | ret a=>by_cases h:P a<;>simp[eRs,prob,h]
 | query F β obs hobs next ih=>
  rcases v with⟨i,n⟩;let r:=Ai λ _:↥F=>q9;let j:=Af λ _:{e:Dp Z // e∉c∪F}=>q9;let m:=λ(f:{e:Dp Z // e∉c}->J)=>((λ e:↥F=>f ⟨e.1,AY.mp i e.2⟩),(λ e:{e:Dp Z // e∉c∪F}=>f ⟨e.1,λ h=>e.2 (B1 F h)⟩));have s:At m (Af λ _:{e:Dp Z // e∉c}=>q9) (r.prod j):=zy (μ:=λ _:Dp Z=>q9) c F i;let A (b:β):Set (↥F->J):=obs ⁻¹' {b};let B (b:β):Set ({e:Dp Z // e∉c∪F}->J):=
   {g | P ((next b).eRs (c∪F) (n b) g)}
  have t:∀ b:β,B0 (B b)/\j (B b)=(next b).prob P:=λ b=>ih b (c∪F) (n b);have k:{f:{e:Dp Z // e∉c}->J | P ((q3.query F β obs hobs next).eRs c ⟨i,n⟩ f)}=m ⁻¹' (⋃ b:β,A b ×ˢ B b):=(by ext f;simp only[A3,Ao,AB,FS,A,B,AM,eRs,m];constructor;{intro w;exact⟨obs (λ e=>f ⟨e.1,AY.mp i e.2⟩),rfl,w⟩};{rintro⟨b,z,w⟩;rwa[z]});have d:B0 (⋃ b:β,A b ×ˢ B b):=Aq λ b=>(hobs b).prod (t b).1;have l:Pairwise λ o q:β=>G8 (A o ×ˢ B o) (A q ×ˢ B q):=(by intro o q u;rw[Ah];rintro⟨x,y⟩ ⟨hx1,_⟩ ⟨hx2,_⟩;exact u (hx1.symm.trans hx2));refine⟨k ▸ d.preimage s.measurable,?_⟩;rw[k,s.measure_preimage d.nullMeasurableSet,Fm l (λ b=>(hobs b).prod (t b).1),tsum_fintype];refine Ac rfl λ b _=>?_;rw[Fb,(t b).2]
lemma mEP {α:Type*} (p:q3 α) (g:p.Fr ∅) (P:α->Prop):B {ωd:qu | P (p.eval ωd)}/\PD {ωd:qu | P (p.eval ωd)}=p.prob P:=by
 have a:=mER p ∅ g P;let e:qu ≃ᵐ ({e:Dp Z // e∉(∅:F (Dp Z))}->J):=
  MeasurableEquiv.piCongrLeft (λ _=>J)
   {
    toFun:=λ x=>⟨x,DO x⟩
    invFun:=λ y=>y.1
    left_inv:=λ _=>rfl
    right_inv:=λ⟨_,_⟩=>rfl }
 have c:At (λ(ωd:qu) (x:{e:Dp Z // e∉(∅:F (Dp Z))})=>ωd x.1) PD (Af λ _:{e:Dp Z // e∉(∅:F (Dp Z))}=>q9):=(by refine⟨As _ λ x=>A1 x.1,Hb (λ _:{e:Dp Z // e∉(∅:F (Dp Z))}=>q9) λ s t d=>?_⟩;rw[B4 (As _ λ x=>A1 x.1) (GU s.countable_toSet λ i _=>d i)];let s':F (Dp Z):=s.map ⟨GP,Subtype.val_injective⟩;have b:(λ(ωd:qu) (x:{e:Dp Z // e∉(∅:F (Dp Z))})=>ωd x.1) ⁻¹' ((s:Set _).pi t)=(s':Set (Dp Z)).pi (λ x=>t ⟨x,DO x⟩):=(by ext ωd;simp[s']);rw[b,PD,BA _ (λ x _=>d ⟨x,DO x⟩),Lh];rfl);have b:{ωd:qu | P (p.eval ωd)}=
  (λ(ωd:qu) (x:{e:Dp Z // e∉(∅:F (Dp Z))})=>ωd x.1) ⁻¹'
   {f | P (p.eRs ∅ g f)}:=by
  ext ωd;simp only[A3,Ao,evalRest_eq_eval]
 rw[b];exact⟨a.1.preimage c.measurable,by rw[c.measure_preimage a.1.nullMeasurableSet,a.2]⟩
end q3
def qk (Mc:O) (a:A) (t:J):W (I Mc):=if h:∃ j:I Mc,(j.1:J)*(8/((Mc:J)*R*(a:J)))< t/\t<=((j.1+1:O):J)*(8/((Mc:J)*R*(a:J))) then some h.choose else none
lemma wC {Mc:O} (r:0< Mc) {e:A} (i:0< e) (j:I Mc) (t:J):qk Mc e t=some j ↔ (j.1:J)*(8/((Mc:J)*R*(e:J)))< t/\t<=((j.1+1:O):J)*(8/((Mc:J)*R*(e:J))):=by let Δ:J:=8/((Mc:J)*R*(e:J));have hΔ:0<Δ:=(by have l:(0:J)<(Mc:J):=(by exact_mod_cast r);have m:(0:J)<(e:J):=i;dsimp only[Δ];positivity);have d:∀ a b:I Mc,(a.1:J)*Δ< t->t<=((a.1+1:O):J)*Δ->(b.1:J)*Δ< t->t<=((b.1+1:O):J)*Δ->a=b:=(by intro a b n o p q;have l:(a.1:J)<((b.1+1:O):J):=(by nlinarith);have m:(b.1:J)<((a.1+1:O):J):=(by nlinarith);have h1':a.1< b.1+1:=(by exact_mod_cast l);have h2':b.1< a.1+1:=(by exact_mod_cast m);exact DZ (by omega));unfold qk;constructor;{intro f;split_ifs at f with c;injection f with g;subst g;exact c.choose_spec};{intro g;have c:∃ k:I Mc,(k.1:J)*Δ< t/\t≤((k.1+1:O):J)*Δ:=⟨j,g⟩;rw[FK c];congr 1;exact d c.choose j c.choose_spec.1 c.choose_spec.2 g.1 g.2}
lemma wn {Mc:O} (d:0< Mc) {a:A} (c:0< a) (o:W (I Mc)):B (qk Mc a ⁻¹' {o}):=by
 cases o with
 | some j=>have b:qk Mc a ⁻¹' {some j}=FX ((j.1:J)*(8/((Mc:J)*R*(a:J)))) (((j.1+1:O):J)*(8/((Mc:J)*R*(a:J)))):=(by ext t;simp[wC d c]);rw[b];exact Hr
 | none=>
  have b:qk Mc a ⁻¹' {none}=(⋃ j:I Mc,qk Mc a ⁻¹' {some j})ᶜ:=by
   ext t;simp only[Ao,AM,Gq,AB]
   cases qk Mc a t<;>simp
  rw[b];refine (Aq λ j=>?_).compl;have heq':qk Mc a ⁻¹' {some j}=FX ((j.1:J)*(8/((Mc:J)*R*(a:J)))) (((j.1+1:O):J)*(8/((Mc:J)*R*(a:J)))):=(by ext t;simp[wC d c]);rw[heq'];exact Hr
def wk (Mc:O) (a:A) (j:I Mc):J:=H (-((j.1:J)*(8/((Mc:J)*R*(a:J))))) - H (-(((j.1+1:O):J)*(8/((Mc:J)*R*(a:J)))))
lemma ej {Mc:O} (g:0< Mc) {b:A} (c:0< b) (j:I Mc):q9 (qk Mc b ⁻¹' {some j})=E (wk Mc b j):=by let Δ:J:=8/((Mc:J)*R*(b:J));have hΔ:0<Δ:=(by have i:(0:J)<(Mc:J):=(by exact_mod_cast g);have k:(0:J)<(b:J):=c;dsimp only[Δ];positivity);have d:qk Mc b ⁻¹' {some j}=FX ((j.1:J)*Δ) (((j.1+1:O):J)*Δ):=(by ext t;simp[wC g c,Δ]);rw[d];have e:0<=(j.1:J)*Δ:=(by positivity);have f:(j.1:J)*Δ<=((j.1+1:O):J)*Δ:=(by push_cast;linarith);have a:FX ((j.1:J)*Δ) (((j.1+1:O):J)*Δ)=Hu (((j.1+1:O):J)*Δ) \ Hu ((j.1:J)*Δ):=(by ext t;simp only[Gx,Set.mem_diff,Hy,NJ];exact and_comm);rw[a,measure_diff (Set.Iic_subset_Iic.mpr f) measurableSet_Iic.nullMeasurableSet (FH _ _),zf (e.trans f),zf e,<- KP _ (by linarith[HE.mpr (by linarith:-((j.1:J)*Δ)<=0)])];congr 1;unfold wk;dsimp only[Δ];ring
lemma ek {Mc:O} (n:0< Mc) {e:A} (i:0< e):q9 (qk Mc e ⁻¹' {none})=E (H (-(8/(R*(e:J))))):=by
 let Δ:J:=8/((Mc:J)*R*(e:J));have a:(0:J)<(Mc:J):=(by exact_mod_cast n);have b:(0:J)<(e:J):=i;have hΔ:0<Δ:=(by dsimp only[Δ];positivity);have nΔ:(Mc:J)*Δ=8/(R*(e:J)):=(by dsimp only[Δ];field_simp[a.ne',Dj,b.ne']);have k:qk Mc e ⁻¹' {none}=Hu 0∪GB ((Mc:J)*Δ):=by
  ext t;simp only[Ao,AM,Kb,Hy,K6];constructor
  .
   intro f;by_contra hnot;push Not at hnot;rcases hnot with⟨g,l⟩;let m:O:=FQ (t/Δ);have o:1<=m:=by
    have:0< t/Δ:=Hm g hΔ;exact Nat.one_le_iff_ne_zero.mpr (by
     intro v;have d:t/Δ<=(m:J):=G4 (t/Δ);rw[v] at d;norm_num at d;linarith)
   have p:m<=Mc:=Nat.ceil_le.mpr (by rw[BT hΔ];exact l);let j:I Mc:=⟨m-1,by omega⟩;have q:(j.1:J)*Δ< t:=(by have r:(m-1:O)< t/Δ:=(by have:=ME (Hm g hΔ).le;exact Mr.mp (by omega:m-1< m));exact (lt_div_iff₀ hΔ).mp r);have s:t<=((j.1+1:O):J)*Δ:=(by have u:j.1+1=m:=(by dsimp only[j];omega);rw[u];exact (BT hΔ).mp (G4 (t/Δ)));have c:=(wC n i j t).mpr ⟨q,s⟩;rw[f] at c;cases c
  .
   intro w
   cases hval:qk Mc e t with
   | none=>rfl
   | some j=>have x:=(wC n i j t).mp hval;rcases w with g | l;{have:0<=(j.1:J)*Δ:=(by positivity);linarith[x.1]};{have d:((j.1+1:O):J)<=(Mc:J):=(by exact_mod_cast j.isLt);have:((j.1+1:O):J)*Δ<=(Mc:J)*Δ:=Aa d hΔ.le;linarith[x.2]}
 rw[k,measure_union (Ah.mpr λ t u y=>by
  simp only[Hy,K6] at u y;linarith[FC a hΔ]) Hq]
 have v:q9 (Hu 0)=0:=(by simpa using zf FB);rw[v,Gt,nΔ,zr (by positivity)]
def wM {K Mc:O} (b:I K->W (I Mc)) (j:I Mc):O:=(U.filter λ i:I K=>b i=some j).card
def wo (Mc K:O) (a:A) (k:I Mc->O):Y:=
 (Ai λ _:I K=>q9)
  {x:I K->J | ∀ j:I Mc,wM (λ i=>qk Mc a (x i)) j=k j}
lemma j8 {Mc K:O} (hM:0< Mc) {n:A} (hK:0< n) (k:I Mc->O) (hk:∑ j:I Mc,k j≤ K):wo Mc K n k=E (((Aw K (∑ j:I Mc,k j):J)/(∏ j:I Mc,((k j).factorial:J)))*(∏ j:I Mc,(wk Mc n j)^(k j))*H (-(((K-∑ j:I Mc,k j:O):J)*(8/(R*(n:J)))))):=by
 let l:O:=∑ j:I Mc,k j;let d:F (I K->W (I Mc)):=U.filter λ b=>∀ j:I Mc,wM b j=k j;have hq:{x:I K->J | ∀ j:I Mc,wM (λ i=>qk Mc n (x i)) j=k j}=⋃ b∈d,Ay.pi (λ i:I K=>qk Mc n ⁻¹' {b i}):=(by ext x;simp only[A3,AB,d,C,T,Db,DD,Ao,AM];constructor;{intro h;exact⟨λ i=>qk Mc n (x i),h,λ _=>rfl⟩};{rintro⟨b,hb,k1⟩ j;have hN:(λ i=>qk Mc n (x i))=b:=funext k1;rw[hN];exact hb j});have hE:Gy (d:Set (I K->W (I Mc))) (λ b=>Ay.pi (λ i:I K=>qk Mc n ⁻¹' {b i})):=(by intro hS _ hT _ hI;rw[Gk,Ah];intro x y h2;apply hI;funext i;have hX:qk Mc n (x i)=hS i:=y i (GC i);have hY:qk Mc n (x i)=hT i:=h2 i (GC i);exact hX.symm.trans hY);unfold wo;rw[hq,Bc hE (λ b _=>AH λ i=>wn hM hK (b i))];have hF:∀ b∈d,(Ai λ _:I K=>q9) (Ay.pi (λ i:I K=>qk Mc n ⁻¹' {b i}))=E ((∏ j:I Mc,(wk Mc n j)^(k j))*H (-(((K-l:O):J)*(8/(R*(n:J)))))):=by
  intro b hb;have hs:∀ j:I Mc,wM b j=k j:=(C.mp hb).2;rw[Fo];have hZ:∀ i:I K,q9 (qk Mc n ⁻¹' {b i})=match b i with
   | some j=>E (wk Mc n j)
   | none=>E (H (-(8/(R*(n:J))))):=λ i=>by
   cases hQ:b i with
   | some j=>exact ej hM hK j
   | none=>exact ek hM hK
  simp_rw[hZ];have hC:=H4 (s:=(U:F (I K))) (t:=(U:F (W (I Mc)))) (g:=b) (λ _ _=>T _)
   (f:=λ i=>match b i with
    | some j=>E (wk Mc n j)
    | none=>E (H (-(8/(R*(n:J))))))
  rw[<- hC,Hx];have h5:(U.filter λ i:I K=>b i=none).card=K-l:=(by have w:=AQ (s:=(U:F (I K))) (t:=(U:F (W (I Mc)))) (f:=b) (λ _ _=>T _);rw[Be,Bd,Fu] at w;have hd:∑ j:I Mc,(U.filter λ i:I K=>b i=some j).card=l:=(by refine Ac rfl λ j _=>hs j);rw[hd] at w;omega);have h6:(∏ i∈U.filter (λ i:I K=>b i=none),match b i with
   | some j=>E (wk Mc n j)
   | none=>E (H (-(8/(R*(n:J))))))=
   E (H (-(((K-l:O):J)*(8/(R*(n:J)))))):=by
   have h0:∀ i∈U.filter (λ i:I K=>b i=none),(match b i with
    | some j=>E (wk Mc n j)
    | none=>E (H (-(8/(R*(n:J))))))=
    E (H (-(8/(R*(n:J))))):=by
    intro i hi;rw[(C.mp hi).2]
   rw[A9 rfl h0,D9,h5,<- Bo (Ap _).le,<- D7];congr 2;ring
  have h7:(∏ j:I Mc,∏ i∈U.filter (λ i:I K=>b i=some j),match b i with
   | some j'=>E (wk Mc n j')
   | none=>E (H (-(8/(R*(n:J))))))=
   E (∏ j:I Mc,(wk Mc n j)^(k j)):=by
   have hg:∀ j:I Mc,0≤ wk Mc n j:=λ j=>by
    unfold wk;have hΔ:0<=8/((Mc:J)*R*(n:J)):=(by positivity);have hG:(j.1:J)*(8/((Mc:J)*R*(n:J))) <=((j.1+1:O):J)*(8/((Mc:J)*R*(n:J))):=(by push_cast;linarith);linarith[Dk.mpr (neg_le_neg hG)]
   rw[BV (λ j _=>HC (hg j) _)];refine A9 rfl λ j _=>?_;have h0:∀ i∈U.filter (λ i:I K=>b i=some j),(match b i with
    | some j'=>E (wk Mc n j')
    | none=>E (H (-(8/(R*(n:J))))))=
    E (wk Mc n j):=by
    intro i hi;rw[(C.mp hi).2]
   rw[A9 rfl h0,D9,show (U.filter λ i:I K=>b i=some j).card=k j from hs j,Bo (hg j)]
  rw[h6,h7,Bq,<- Ab (F1 λ j _=>by
   refine HC ?_ _;unfold wk;have hΔ:0<=8/((Mc:J)*R*(n:J)):=(by positivity);have hG:(j.1:J)*(8/((Mc:J)*R*(n:J))) <=((j.1+1:O):J)*(8/((Mc:J)*R*(n:J))):=(by push_cast;linarith);linarith[Dk.mpr (neg_le_neg hG)])]
 rw[Ac rfl hF,B8,BM];have hl:(d.card:J)=(Aw K l:J)/(∏ j:I Mc,((k j).factorial:J)):=by
  have hO:d.card*(K-l).factorial*(∏ j:I Mc,(k j).factorial)=K.factorial:=by
   let e:O->O:=λ r=>∑ j∈U.filter (λ j:I Mc=>j.1< r),k j;have h8:∀(r:O) (hr:r< Mc),e (r+1)=e r+k ⟨r,hr⟩:=(by intro r hr;have ht:U.filter (λ j:I Mc=>j.1< r+1)=insert ⟨r,hr⟩ (U.filter (λ j:I Mc=>j.1< r)):=(by ext j;simp only[C,T,Db,AL,Ls];omega);change (∑ j∈U.filter (λ j:I Mc=>j.1< r+1),k j)=(∑ j∈U.filter (λ j:I Mc=>j.1< r),k j)+k ⟨r,hr⟩;rw[ht,Fe (by simp)];ring);have hP:e Mc=l:=(by have ht:U.filter (λ j:I Mc=>j.1< Mc)=U:=(by ext j;simp[j.isLt]);simp[e,ht,l]);let c:I K->W (I Mc):=λ i=>if h:∃ j:I Mc,e j.1≤ i.1/\i.1< e (j.1+1) then some h.choose else none;have v:∀ j:I Mc,∀ i:I K,c i=some j↔e j.1≤ i.1/\i.1< e (j.1+1):=(by have hu:∀ a b:O,a≤ b->e a≤ e b:=λ a b k2=>Da λ x hx=>C.mpr ⟨T _,AV (C.mp hx).2 k2⟩;intro j i;constructor;{intro hJ;unfold c at hJ;split_ifs at hJ with hv;injection hJ with hV;subst hV;exact hv.choose_spec};{intro hD;have hv:∃ j':I Mc,e j'.1≤ i.1/\i.1< e (j'.1+1):=⟨j,hD⟩;unfold c;rw[FK hv];congr 1;by_contra hI;rcases GI (Kh hI) with k7 | hgt;{have:=hu (hv.choose.1+1) j.1 (by omega);omega};{have:=hu (j.1+1) hv.choose.1 (by omega);omega}});have q:c∈d:=by
    simp only[d,C,T,Db];intro j;unfold wM;have hn:e (j.1+1)<=K:=(by have y:e (j.1+1)<=e Mc:=Da λ x hx=>C.mpr ⟨T _,AV (C.mp hx).2 j.isLt⟩;omega);have hQ:(U.filter λ i:I K=>c i=some j).card=(GO (e j.1) (e (j.1+1))).card:=by
     refine Fg (λ i _=>i.1) (λ i hi=>by
      have:=(v j i).mp (C.mp hi).2;exact BI.mpr this)
      (λ _ _ _ _ h=>DZ h)
      (λ m hm=>⟨⟨m,AV (BI.mp hm).2 hn⟩,C.mpr ⟨T _,(v j _).mpr (BI.mp hm)⟩,rfl⟩)
    rw[hQ,Ma,h8 j.1 j.isLt];simp only[Nz];omega
   have u:AR (FR (I K))=∑ b∈d,(U.filter λ σ:FR (I K)=>c ∘ σ=b).card:=(by rw[<- Be];have hH:∀ σ∈(U:F (FR (I K))),c ∘ σ∈d:=(by intro σ _;simp only[d,C,T,Db];intro j;have y:wM (c ∘ σ) j=wM c j:=(by unfold wM;refine Fg (λ i _=>σ i) (λ i hi=>C.mpr ⟨T _,(C.mp hi).2⟩) (λ _ _ _ _ h=>σ.injective h) (λ i hi=>⟨σ.symm i,C.mpr ⟨T _,by simpa using (C.mp hi).2⟩,by simp⟩));rw[y];exact (C.mp q).2 j);exact AQ hH);have h3:∀ b∈d,(U.filter λ σ:FR (I K)=>c ∘ σ=b).card=(K-l).factorial*∏ j:I Mc,(k j).factorial:=by
    intro b hb;have p:∀ j:I Mc,(U.filter λ i:I K=>b i=some j).card=k j:=(C.mp hb).2;have z:∀ j:I Mc,(U.filter λ i:I K=>c i=some j).card=k j:=(C.mp q).2;have h9:∀ o:W (I Mc),(U.filter λ i:I K=>b i=o).card=(U.filter λ i:I K=>c i=o).card:=by
     intro o;cases o with
     | some j=>rw[p j,z j]
     | none=>have y:=AQ (s:=(U:F (I K))) (t:=(U:F (W (I Mc)))) (f:=b) (λ _ _=>T _);have h2:=AQ (s:=(U:F (I K))) (t:=(U:F (W (I Mc)))) (f:=c) (λ _ _=>T _);rw[Fu] at y h2;have k0:∑ j:I Mc,(U.filter λ i:I K=>b i=some j).card=l:=Ac rfl λ j _=>p j;have k6:∑ j:I Mc,(U.filter λ i:I K=>c i=some j).card=l:=Ac rfl λ j _=>z j;omega
    let hh (o:W (I Mc)):={i:I K // b i=o};let hj (o:W (I Mc)):={i:I K // c i=o};have hy:∀ o:W (I Mc),Nonempty (hh o ≃ hj o):=λ o=>by
     refine⟨LI ?_⟩;simp only[hh,hj,De];exact h9 o
    let hR:{σ:FR (I K) // c ∘ σ=b} ≃ (∀ o:W (I Mc),hh o ≃ hj o):=
     {
      toFun:=λ⟨σ,hσ⟩ o=>
       {
        toFun:=λ⟨i,hi⟩=>⟨σ i,by simpa[Hs,hi] using KI hσ i⟩
        invFun:=λ⟨i,hi⟩=>⟨σ.symm i,by
         have y:=KI hσ (σ.symm i);simpa[Hs,hi] using y.symm⟩
        left_inv:=λ⟨i,_⟩=>AN (σ.symm_apply_apply i)
        right_inv:=λ⟨i,_⟩=>AN (σ.apply_symm_apply i) }
      invFun:=λ f=>
       ⟨{
        toFun:=λ i=>(f (b i) ⟨i,rfl⟩).1
        invFun:=λ i=>((f (c i)).symm ⟨i,rfl⟩).1
        left_inv:=λ i=>by
         dsimp only;have he:∀(ha hc:W (I Mc)) (j:I K) (y:c j=ha) (h2:c j=hc),((f ha).symm ⟨j,y⟩).1=((f hc).symm ⟨j,h2⟩).1:=λ _ _ _ y h2=>by cases y.symm.trans h2;rfl
         rw[he (c (f (b i) ⟨i,rfl⟩).1) (b i) (f (b i) ⟨i,rfl⟩).1 rfl (f (b i) ⟨i,rfl⟩).2];exact L GP ((f (b i)).symm_apply_apply ⟨i,rfl⟩)
        right_inv:=λ i=>by
         dsimp only;have he:∀(ha hc:W (I Mc)) (j:I K) (y:b j=ha) (h2:b j=hc),(f ha ⟨j,y⟩).1=(f hc ⟨j,h2⟩).1:=λ _ _ _ y h2=>by cases y.symm.trans h2;rfl
         rw[he (b ((f (c i)).symm ⟨i,rfl⟩).1) (c i) ((f (c i)).symm ⟨i,rfl⟩).1 rfl ((f (c i)).symm ⟨i,rfl⟩).2];exact L GP ((f (c i)).apply_symm_apply ⟨i,rfl⟩) },
        funext λ i=>(f (b i) ⟨i,rfl⟩).2⟩
      left_inv:=λ⟨σ,hσ⟩=>by apply AN;ext i;rfl
      right_inv:=λ f=>by
       funext o;ext ⟨i,hi⟩;dsimp only;subst hi;rfl }
    rw[<- De,HG hR,L8,Hx];have hz:∀ o:W (I Mc),AR (hh o ≃ hj o)=(U.filter λ i:I K=>b i=o).card.factorial:=λ o=>by
     obtain⟨e0⟩:=hy o;rw[HG (Equiv.equivCongr (Equiv.refl _) e0.symm),KV,De]
    simp_rw[hz];have hA:(U.filter λ i:I K=>b i=none).card=K-l:=(by have y:=AQ (s:=(U:F (I K))) (t:=(U:F (W (I Mc)))) (f:=b) (λ _ _=>T _);rw[Be,Bd,Fu] at y;have k0:∑ j:I Mc,(U.filter λ i:I K=>b i=some j).card=l:=Ac rfl λ j _=>p j;omega);rw[hA];congr 1;exact A9 rfl λ j _=>by rw[p j]
   rw[Ac rfl h3,B8,GH,KV,Bd] at u;rw[AA];exact u.symm
  have hB:Aw K l*(K-l).factorial=K.factorial:=(by simpa[Bq] using Lj hk);have ho:0<(K-l).factorial:=B9 _;have hnat':d.card*(∏ j:I Mc,(k j).factorial)=Aw K l:=(by have y:d.card*(∏ j:I Mc,(k j).factorial)*(K-l).factorial=Aw K l*(K-l).factorial:=(by rw[hB,<- hO];ring);exact Nat.eq_of_mul_eq_mul_right ho y);have hp:(0:J)<∏ j:I Mc,((k j).factorial:J):=Hv λ j _=>by exact_mod_cast B9 (k j)
  rw[eq_div_iff hp.ne'];exact_mod_cast hnat'
 rw[<- B6,hl,<- Ab (by positivity)];congr 1;ring
def qh (Q:O) (a:A):O:=NK ((999/1000:J)*(a:J)*(1/(Q:J))^2)
lemma er {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) (k:I Mc->O):Dy (λ a:A=>wo Mc (qh Q a) a k) Ff (𝓝 (∏ j:I Mc,N ⟨(999/1000:J)*((1/(Q:J))^2/R)*(8/(Mc:J)),by positivity⟩ {k j})):=by
 let e:O:=∑ j:I Mc,k j;let z:J:=(999/1000:J)*(1/(Q:J))^2;have h9:0< z:=(by have:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q));dsimp only[z];positivity);let d:J:=(999/1000:J)*((1/(Q:J))^2/R)*(8/(Mc:J));have h2:0< d:=(by have:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q));have:(0:J)<(Mc:J):=(by exact_mod_cast (by omega:0< Mc));dsimp only[d];positivity);have f:Dy (λ a:A=>(a:J)) Ff Ff:=M5.mpr λ b=>GW.mpr ⟨⟨max b 0,BN _ _⟩,λ a l=>(Dz b 0).trans l⟩;have h3:Dy (λ a:A=>(1:J)/(a:J)) Ff (𝓝 0):=(Bi.div_atTop f);have q:Dy (λ a:A=>(qh Q a:J)/(a:J)) Ff (𝓝 z):=(by refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=λ a:A=>z-1/(a:J)) (h:=λ _:A=>z) (by simpa using Bi.sub h3) Bi ?_ ?_;{filter_upwards [BR (0:A)] with a l;have o:(0:J)<(a:J):=l;have hw:z*(a:J)-1<(qh Q a:J):=(by have:=KO (z*(a:J));have hn:(999/1000:J)*(a:J)*(1/(Q:J))^2=z*(a:J):=(by dsimp only[z];ring);unfold qh;rw[hn];linarith);rw[sub_le_iff_le_add,<- add_div,DN o];linarith};{filter_upwards [BR (0:A)] with a l;have o:(0:J)<(a:J):=l;rw[BT o];have hx:=M8 (show 0<=z*(a:J) by positivity);have hn:(999/1000:J)*(a:J)*(1/(Q:J))^2=z*(a:J):=(by dsimp only[z];ring);unfold qh;rwa[hn]});have i:Dy (λ a:A=>(qh Q a:J)) Ff Ff:=(by have hp:=Filter.Tendsto.pos_mul_atTop h9 q f;refine hp.congr' ?_;filter_upwards [BR (0:A)] with a l;exact div_mul_cancel₀ _ (show (a:J)≠0 from (show (0:J)< a from l).ne'));have ht:∀ j:I Mc,Dy (λ a:A=>(qh Q a:J)*wk Mc a j) Ff (𝓝 d):=by
  intro j;let cΔ:J:=8/((Mc:J)*R);have hcΔ_pos:0< cΔ:=(by have:(0:J)<(Mc:J):=(by exact_mod_cast (by omega:0< Mc));dsimp only[cΔ];positivity);have hΔ_zero:Dy (λ a:A=>cΔ/(a:J)) Ff (𝓝 0):=Bi.div_atTop f;have hi:Dy (λ x:J=>(1-H (-x))/x) (𝓝[≠] 0) (𝓝 1):=(by have hd:Fc (λ x:J=>1-H (-x)) 1 0:=(by have h1:=((GF (-(0:J))).comp (0:J) (hasDerivAt_neg (0:J))).const_sub (1:J);simpa using h1);have hj:=hd.tendsto_slope_zero;simpa[slope_def_field,div_eq_inv_mul] using hj);have hΔ_nhds:Dy (λ a:A=>cΔ/(a:J)) Ff (𝓝[≠] 0):=
   tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hΔ_zero
    (by
     filter_upwards [BR (0:A)] with a l;exact (Hm hcΔ_pos (show (0:J)< a from l)).ne')
  have ha:Dy (λ a:A=>(1-H (-(cΔ/(a:J))))/(cΔ/(a:J))) Ff (𝓝 1):=hi.comp hΔ_nhds;have hk:Dy (λ a:A=>H (-((j.1:J)*(cΔ/(a:J))))) Ff (𝓝 1):=(by have h0:Dy (λ a:A=>-((j.1:J)*(cΔ/(a:J)))) Ff (𝓝 0):=(by simpa using (hΔ_zero.const_mul (j.1:J)).neg);simpa only[HR,Ho] using (Ax.tendsto 0).comp h0);have s:=((q.mul (Bi (x:=cΔ))).mul hk).mul ha;have hb:z*cΔ*1*1=d:=(by dsimp only[z,cΔ,d];ring);rw[hb] at s;refine s.congr' ?_;filter_upwards [BR (0:A)] with a l;have n:(a:J)≠0:=(show (0:J)< a from l).ne';have t:(Mc:J)≠0:=(by exact_mod_cast (by omega:Mc≠0));have hΔ_eq:8/((Mc:J)*R*(a:J))=cΔ/(a:J):=(by dsimp only[cΔ];field_simp[t,Dj,n]);unfold wk;rw[hΔ_eq];have ho:H (-((j.1:J)*(cΔ/(a:J))))-H (-(((j.1+1:O):J)*(cΔ/(a:J))))=H (-((j.1:J)*(cΔ/(a:J))))*(1-H (-(cΔ/(a:J)))):=(by push_cast;have:-(((j.1:J)+1)*(cΔ/(a:J)))=-((j.1:J)*(cΔ/(a:J)))+-(cΔ/(a:J)):=(by ring);rw[this,Bp];ring);rw[ho];have hcΔ_ne:cΔ/(a:J)≠0:=(Hm hcΔ_pos (show (0:J)< a from l)).ne';field_simp[n,hcΔ_ne]
 have h4:Dy (λ a:A=>(Aw (qh Q a) e:J)/(qh Q a:J)^e) Ff (𝓝 1):=by
  have s:Dy (λ a:A=>∏ r∈S e,(1-(r:J)/(qh Q a:J))) Ff (𝓝 1):=(by have h1:∏ _r∈S e,(1:J)=1:=Kp;rw[<- h1];refine tendsto_finset_prod _ λ r _=>?_;simpa using Bi.sub (Bi.div_atTop i));refine s.congr' ?_;filter_upwards [i.eventually_ge_atTop (e+1:J)] with a hK;have u:(0:J)<(qh Q a:J):=(by linarith[show (0:J)<=(e:J) from B2 _]);have p:e<=qh Q a:=(by exact_mod_cast (by linarith:(e:J)<=(qh Q a:J)));have w:(Aw (qh Q a) e:J)=∏ r∈S e,((qh Q a:J)-(r:J)):=by
   have hr:∀ m≤ qh Q a,(Aw (qh Q a) m:J)=∏ r∈S m,((qh Q a:J)-(r:J)):=by
    intro m;induction m with
    | zero=>intro _;simp
    | succ m ih=>
     intro hm;rw[Kw,Finset.prod_range_succ,M9,ih (by omega),
      NC (by omega)]
     ring
   exact hr e p
  calc
   ∏ r∈S e,(1-(r:J)/(qh Q a:J)) = ∏ r∈S e,(((qh Q a:J)-(r:J))/(qh Q a:J)):=A9 rfl λ r _=>by field_simp[u.ne']
   _ = (∏ r∈S e,((qh Q a:J)-(r:J)))/(∏ _r∈S e,(qh Q a:J)):=by rw[GV]
   _ = (Aw (qh Q a) e:J)/(qh Q a:J)^e:=by rw[w,D9,MB]
 have h7:Dy (λ a:A=>H (-(((qh Q a-e:O):J)*(8/(R*(a:J)))))) Ff (𝓝 (H (-((Mc:J)*d)))):=(by refine (Ax.tendsto _).comp ?_;have hs:Dy (λ a:A=>-(((qh Q a:J)/(a:J)-(e:J)/(a:J))*(8/R))) Ff (𝓝 (-((Mc:J)*d))):=(by have h1:=((q.sub ((Bi (x:=(e:J))).div_atTop f)).mul (Bi (x:=8/R))).neg;have hb:-((z-0)*(8/R))=-((Mc:J)*d):=(by have t:(Mc:J)≠0:=(by exact_mod_cast (by omega:Mc≠0));dsimp only[z,d];field_simp[t,Dj];ring);rwa[hb] at h1);refine hs.congr' ?_;filter_upwards [i.eventually_ge_atTop (e+1:J),BR (0:A)] with a hK l;have p:e<=qh Q a:=(by exact_mod_cast (by linarith:(e:J)<=(qh Q a:J)));have n:(a:J)≠0:=(show (0:J)< a from l).ne';rw[NC p];field_simp[n,Dj]);have h5:Dy (λ a:A=>((Aw (qh Q a) e:J)/(∏ j:I Mc,((k j).factorial:J)))*(∏ j:I Mc,(wk Mc a j)^(k j))*H (-(((qh Q a-e:O):J)*(8/(R*(a:J)))))) Ff (𝓝 ((∏ j:I Mc,H (-d)*d^(k j)/((k j).factorial:J)))):=(by have h8:Dy (λ a:A=>∏ j:I Mc,((qh Q a:J)*wk Mc a j)^(k j)) Ff (𝓝 (∏ j:I Mc,d^(k j))):=tendsto_finset_prod _ λ j _=>(ht j).pow (k j);have he:=((h4.mul (Bi (x:=(1:J)/∏ j:I Mc,((k j).factorial:J)))).mul h8).mul h7;have hf:1*(1/∏ j:I Mc,((k j).factorial:J))*(∏ j:I Mc,d^(k j))*H (-((Mc:J)*d))=∏ j:I Mc,H (-d)*d^(k j)/((k j).factorial:J):=(by rw[GV,BQ,D9,Be,Bd,<- D7];have hg:H ((Mc:J)*-d)=H (-((Mc:J)*d)):=(by congr 1;ring);rw[hg];ring);rw[hf] at he;refine he.congr' ?_;filter_upwards [i.eventually_ge_atTop (e+1:J)] with a hK;have u:(0:J)<(qh Q a:J):=(by linarith[show (0:J)<=(e:J) from B2 _]);have hl:∏ j:I Mc,((qh Q a:J)*wk Mc a j)^(k j)=(qh Q a:J)^e*∏ j:I Mc,(wk Mc a j)^(k j):=(by simp_rw[G3,BQ,Gr];rfl);rw[hl];have h6:(qh Q a:J)^e≠0:=pow_ne_zero _ u.ne';have hh:(∏ j:I Mc,((k j).factorial:J))≠0:=(Hv λ j _=>by exact_mod_cast B9 (k j)).ne';field_simp[h6,hh]);let v:A:=⟨d,h2.le⟩;have y:(∏ j:I Mc,N v {k j})=E (∏ j:I Mc,H (-d)*d^(k j)/((k j).factorial:J)):=(by have hu:∀ j:I Mc,N v {k j}=E (H (-d)*d^(k j)/((k j).factorial:J)):=λ j=>Bm v (k j);simp_rw[hu];rw[BV (λ j _=>by positivity)]);change Dy (λ a:A=>wo Mc (qh Q a) a k) Ff (𝓝 (∏ j:I Mc,N v {k j}));rw[y];refine ((ENNReal.continuous_ofReal.tendsto _).comp h5).congr' ?_;filter_upwards [i.eventually_ge_atTop (e+1:J),BR (0:A)] with a hK l;have p:e<=qh Q a:=(by exact_mod_cast (by linarith:(e:J)<=(qh Q a:J)));exact (j8 (by omega) l k p).symm
lemma zz {c:Type*} (s:F c) (f:c->A->Y) (a:c->Y) (d:∀ i∈s,a i≠⊤) (e:∀ i∈s,Dy (f i) Ff (𝓝 (a i))):Dy (λ g=>∏ i∈s,f i g) Ff (𝓝 (∏ i∈s,a i)):=by
 induction s using KM with
 | empty=>simp
 | insert x s' hx ih=>simp_rw[Mo hx];exact ENNReal.Tendsto.mul (e x (D2 _ _)) (Fx (FU λ i b=>d i (Bh b))) (ih (λ i b=>d i (Bh b)) (λ i b=>e i (Bh b))) (Fx (d x (D2 _ _)))
def wl (L W:O) (p:O×V):F (V×V):=GO ((p.1:V)*(L:V)) (((p.1:V)+1)*(L:V)) ×ˢ GO (p.2*(W:V)-(W:V)) (p.2*(W:V)+(W:V))
lemma zH {L W:O} (t:1<=L) (u:1<=W) {a b:O×V} (c:F5 ((a.1:V)+a.2)) (d:F5 ((b.1:V)+b.2)) (n:a≠ b):G8 (wl L W a) (wl L W b):=by rw[AY];intro q i j;simp only[wl,AE,BI] at i j;have e:(0:V)<(L:V):=(by omega);have g:(0:V)<(W:V):=(by omega);have r:a.1=b.1:=(by by_contra hnei;rcases GI hnei with k | hgt;{have:((a.1:V)+1)*(L:V)<=(b.1:V)*(L:V):=Aa (by omega) e.le;omega};{have:((b.1:V)+1)*(L:V)<=(a.1:V)*(L:V):=Aa (by omega) e.le;omega});have h:a.2≠ b.2:=λ s=>n (An r s);rcases c with⟨o,l⟩;rcases d with⟨p,m⟩;have f:a.2+2<=b.2\/b.2+2<=a.2:=(by omega);rcases f with k | hgt;{have:a.2*(W:V)+(W:V)<=b.2*(W:V)-(W:V):=(by nlinarith);omega};{have:b.2*(W:V)+(W:V)<=a.2*(W:V)-(W:V):=(by nlinarith);omega}
def qc (L W Q:O):F (V×V):=GO 0 ((L:V)*(Q:V)) ×ˢ GO (-(W:V)*(Q:V)) ((W:V)*(Q:V))
def qn (L W Q:O) (p:O×V):V×V:=((p.1:V)*(L:V)*(Q:V),p.2*(W:V)*(Q:V))
def q5 (a b:V×V):V×V:=(a.1+b.1,a.2+b.2)
def qE (L W Q:O) (p:O×V):F (V×V):=GO ((p.1:V)*(L:V)*(Q:V)) (((p.1:V)+1)*(L:V)*(Q:V)) ×ˢ GO ((p.2*(W:V)-(W:V))*(Q:V)) ((p.2*(W:V)+(W:V))*(Q:V))
lemma qR (L W Q:O) (p c:V×V) (i:O):q5 (qn L W Q (i,p.2)) c∈qE L W Q (i,p.2)↔c∈qc L W Q:=by simp only[q5,qn,qE,qc,AE,BI];constructor<;>rintro⟨⟨a,b⟩,⟨h3,h4⟩⟩<;>refine⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
def wu (Q:O) (c:V×V):V×V:=(c.1/(Q:V),c.2/(Q:V))
lemma zD {Q:O} (r:0< Q) (c:V×V):qa Q c⊆qL (wu Q c):=by intro p l;rcases l with⟨m,n,o,q⟩;have a:(0:J)<(Q:J):=(by exact_mod_cast r);have b:(0:V)<(Q:V):=(by omega);have h:(c.1/(Q:V))*(Q:V)<=c.1:=(Hg b).mp FB;have i:c.1+1<=(c.1/(Q:V)+1)*(Q:V):=(by have:=(Hh b).mp (lt_add_one (c.1/(Q:V)));omega);have j:(c.2/(Q:V))*(Q:V)<=c.2:=(Hg b).mp FB;have k:c.2+1<=(c.2/(Q:V)+1)*(Q:V):=(by have:=(Hh b).mp (lt_add_one (c.2/(Q:V)));omega);have d:((c.1/(Q:V):V):J)<=(c.1:J)*(1/(Q:J)):=(by rw[BL,DN a];exact_mod_cast h);have e:((c.1:J)+1)*(1/(Q:J))<=((c.1/(Q:V):V):J)+1:=(by rw[BL,BT a];exact_mod_cast i);have f:((c.2/(Q:V):V):J)<=(c.2:J)*(1/(Q:J)):=(by rw[BL,DN a];exact_mod_cast j);have g:((c.2:J)+1)*(1/(Q:J))<=((c.2/(Q:V):V):J)+1:=(by rw[BL,BT a];exact_mod_cast k);exact⟨d.trans m,AV n e,f.trans o,AV q g⟩
lemma zI {L W Q:O} (d:0< Q) {p:O×V} {c:V×V} (b:c∈qE L W Q p):wu Q c∈wl L W p:=by simp only[qE,AE,BI] at b;simp only[wl,wu,AE,BI];have a:(0:V)<(Q:V):=(by omega);refine⟨⟨?_,?_⟩,⟨?_,?_⟩⟩;{exact (Hg a).mpr (by linarith[b.1.1])};{exact (Hh a).mpr (by linarith[b.1.2])};{exact (Hg a).mpr (by linarith[b.2.1])};{exact (Hh a).mpr (by linarith[b.2.2])}
def qU (Q:O) (ωx:q4) (c:V×V):X O:=
 let q:=wu Q c
 (NI (ωx q).1).filter (λ k=>decide ((ωx q).2 k+qC q∈qa Q c))
def ql (Q:O) (ωx:q4) (c:V×V):X O:=
 let q:=wu Q c
 (qU Q ωx c).map (λ k=>qg ωx (qo.symm q)+k)
lemma wG (Q:O) (ωx:q4) (c:V×V):(ql Q ωx c).Nodup:=by unfold ql qU;refine LB.map (λ _ _ h=>add_left_cancel h) ?_;exact LB.filter _ MV
lemma j4 (Q:O) (ωx:q4) (c:V×V):(ql Q ωx c).length=(qU Q ωx c).length:=by simp[ql]
def qb (L W:O) (ωx:q4) (p:O×V):Set O:=
 {v:O | ∃ q∈wl L W p,∃ k<(ωx q).1,v=qg ωx (qo.symm q)+k}
lemma qX {L W Q:O} (d:0< Q) {ωx:q4} {p:O×V} {c:V×V} (e:c∈qE L W Q p) {v:O} (b:v∈ql Q ωx c):v∈qb L W ωx p:=by unfold ql qU at b;rcases Dc.mp b with⟨k,a,rfl⟩;rw[AS,LC] at a;exact⟨wu Q c,zI d e,k,a.1,rfl⟩
lemma w9 {Q:O} {ωx:q4} (e:CX ωx) {c:V×V} {v:O} (d:v∈ql Q ωx c):q6 ωx v∈qa Q c:=by unfold ql qU at d;rcases Dc.mp d with⟨k,b,rfl⟩;rw[AS,LC] at b;have a:k<(ωx (qo (qo.symm (wu Q c)))).1:=(by simpa using b.1);rw[wq e.1 (qo.symm (wu Q c)) k a];simpa using of_decide_eq_true b.2
lemma el {L W:O} {ωx:q4} (a:CX ωx) {p:O×V} {v:O} (d:v∈qb L W ωx p):∃ q∈wl L W p,q6 ωx v∈qL q:=by rcases d with⟨q,c,k,b,rfl⟩;refine⟨q,c,?_⟩;have hk':k<(ωx (qo (qo.symm q))).1:=(by simpa using b);rw[wq a.1 (qo.symm q) k hk'];simp only[G2];rw[<- wy];exact⟨(ωx q).2 k,a.2.1 q k,rfl⟩
lemma zU {L W:O} (q:1<=L) (r:1<=W) {ωx:q4} (p:CX ωx) {a b:O×V} (h:F5 ((a.1:V)+a.2)) (i:F5 ((b.1:V)+b.2)) (o:a≠ b):G8 (qb L W ωx a) (qb L W ωx b):=by rw[Ah];intro v l m;rcases el p l with⟨j,d,e⟩;rcases el p m with⟨k,f,g⟩;have c:j≠ k:=λ n=>AY.mp (zH q r h i o) d (n ▸ f);exact Ah.mp (wa c) e g
def w5 (L W:O) (ωx:q4) (p:O×V):Set (Dp Z):=
 {e:Dp Z | ∃ v∈qb L W ωx p,(∃ w∈qb L W ωx p,e=s(some v,some w))\/(p.1=0/\e=s(none,some v))\/(∃ j':V,F5 (((p.1-1:O):V)+j')/\1≤ p.1/\∃ w∈qb L W ωx (p.1-1,j'),e=s(some w,some v))}
lemma et {L W:O} (hL:1<=L) (hW:1<=W) {ωx:q4} (hc:CX ωx) {i j:O×V} (c:F5 ((i.1:V)+i.2)) (d:F5 ((j.1:V)+j.2)) (y:i≠ j):G8 (w5 L W ωx i) (w5 L W ωx j):=by
 have a:∀ {p q:O×V} {v:O},F5 ((p.1:V)+p.2)->F5 ((q.1:V)+q.2)->v∈qb L W ωx p->v∈qb L W ωx q->p=q:=(by intro p q v hp hq r h9;by_contra hne';exact Ah.mp (zU hL hW hc hp hq hne') r h9);have l:∀ {p:O×V} {e:Dp Z} {q:O×V} {w:O},F5 ((p.1:V)+p.2)->F5 ((q.1:V)+q.2)->e∈w5 L W ωx p->(some w:Z)∈e->w∈qb L W ωx q->q.1<=p.1:=by
  intro p e q w hp hq he hw s;rcases he with⟨v,r,⟨v',u,rfl⟩ | ⟨hp0,rfl⟩ | ⟨j',hj',hp1,v',u,rfl⟩⟩;{rcases Fq.mp hw with t | h2;{injection t with m;subst m;exact (L0 Bg (a hq hp s r)).le};{injection h2 with g;subst g;exact (L0 Bg (a hq hp s u)).le}}
  . rcases Fq.mp hw with t | h2;{cases t};{injection h2 with g;subst g;exact (L0 Bg (a hq hp s r)).le}
  {rcases Fq.mp hw with t | h2;{injection t with m;subst m;have:=L0 Bg (a hq hj' s u);omega};{injection h2 with g;subst g;exact (L0 Bg (a hq hp s r)).le}}
 rw[Ah];intro e hb hd;rcases hb with⟨z,b,o⟩;rcases hd with⟨h0,h,k⟩;have f:(some z:Z)∈e:=(by rcases o with⟨_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩<;>simp);have x:(some h0:Z)∈e:=(by rcases k with⟨_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩<;>simp);have h7:i.1<=j.1:=l d c ⟨h0,h,k⟩ f b;have h8:j.1<=i.1:=l c d ⟨z,b,o⟩ x h;have h5:i.1=j.1:=le_antisymm h7 h8;rcases k with⟨h6,n,rfl⟩ | ⟨_,rfl⟩ | ⟨j',hj',hp2,h6,n,rfl⟩;{rcases Fq.mp f with t | h2;{injection t with m;subst m;exact y (a c d b h)};{injection h2 with g;subst g;exact y (a c d b n)}}
 . rcases Fq.mp f with t | h2;{cases t};{injection h2 with g;subst g;exact y (a c d b h)}
 {rcases Fq.mp f with t | h2;{injection t with m;subst m;have:=L0 Bg (a c hj' b n);omega};{injection h2 with g;subst g;exact y (a c d b h)}}
lemma zE {Q:O} (v:0< Q) {ωx:q4} (n:CX ωx) (c:V×V):(qU Q ωx c).length=BU (q6 ωx) (qa Q c):=by
 let q:=wu Q c;have f:{i:O | q6 ωx i∈qa Q c}=((qU Q ωx c).toFinset.image (λ k=>qg ωx (qo.symm q)+k):Set O):=by
  ext i;simp only[A3,Df,A5,Ag,qU,AS,LC,DB];constructor
  .
   intro u;let m:=Gw (n.1 i);have r:i< qg ωx (m+1):=FV (n.1 i);have t:qg ωx m<=i:=by
    cases hm:m with
    | zero=>simp[qg]
    | succ s=>have:=GD (n.1 i) (by omega:s< m);omega
   have o:qg ωx (m+1)=qg ωx m+(ωx (qo m)).1:=(by simp[qg,A8]);let k:=i-qg ωx m;have a:k<(ωx (qo m)).1:=(by omega);have g:i=qg ωx m+k:=(by omega);have p:q6 ωx i=(ωx (qo m)).2 k+qC (qo m):=(by rw[g];exact wq n.1 m k a);have d:q6 ωx i∈qL (qo m):=(by rw[p,<- wy];exact⟨(ωx (qo m)).2 k,n.2.1 (qo m) k,rfl⟩);have e:q6 ωx i∈qL q:=zD v c u;have b:qo m=q:=(by by_contra hne;exact Ah.mp (wa hne) d e);have l:m=qo.symm q:=(by rw[<- b];simp);refine⟨k,⟨?_,?_⟩,?_⟩;{change k<(ωx q).1;rwa[<- b]};{change (ωx q).2 k+qC q∈qa Q c;rwa[<- b,<- p]};{rw[<- l];exact g.symm}
  {rintro⟨k,⟨a,j⟩,rfl⟩;have hk':k<(ωx (qo (qo.symm q))).1:=(by simpa using a);rw[wq n.1 (qo.symm q) k hk'];simpa using j}
 unfold BU;rw[f,Ms,F3 _ (λ _ _ h=>add_left_cancel h)];unfold qU;exact (Go (LB.filter _ MV)).symm
def PF (L W Q Kn:O) (ωx:q4) (p:O×V):Prop:=∀ c∈qE L W Q p,Kn≤(qU Q ωx c).length
lemma wD {L W Q Kn:O} (g:0< Q) (p:O×V) {a b:q4} (f:∀ q∈wl L W p,a q=b q):PF L W Q Kn a p↔PF L W Q Kn b p:=by
 have d:∀ c∈qE L W Q p,qU Q a c=qU Q b c:=(by intro c e;unfold qU;dsimp only;rw[f (wu Q c) (zI g e)]);exact⟨λ h c e=>by rw[<- d c e];exact h c e,
  λ h c e=>by rw[d c e];exact h c e⟩
lemma wW (L W Q Kn:O) (p:O×V):B {a:q4 | PF L W Q Kn a p}:=by
 have b:∀ c:V×V,G λ a:q4=>(qU Q a c).length:=by
  intro c;let q:=wu Q c;have f:(λ a:q4=>(qU Q a c).length)=λ a=>∑ k∈S (a q).1,if (a q).2 k+qC q∈qa Q c then 1 else 0:=by
   funext a;unfold qU;rw[<- List.countP_eq_length_filter];have d:∀ n:O,(NI n).countP (λ k=>decide ((a q).2 k+qC q∈qa Q c))=∑ k∈S n,if (a q).2 k+qC q∈qa Q c then 1 else 0:=by
    intro n;induction n with
    | zero=>simp
    | succ n ih=>rw[List.range_succ,List.countP_append,A8,ih];simp only[List.countP_cons,List.countP_nil,DB];split_ifs<;>omega
   exact d (a q).1
  rw[f];intro s _;have e:(λ a:q4=>∑ k∈S (a q).1,if (a q).2 k+qC q∈qa Q c then (1:O) else 0) ⁻¹' s=⋃ m∈s,(λ a:q4=>∑ k∈S (a q).1,if (a q).2 k+qC q∈qa Q c then (1:O) else 0) ⁻¹' {m}:=(by ext a;simp);rw[e];refine MeasurableSet.biUnion (Set.to_countable s) λ m _=>?_;have g:(λ a:q4=>∑ k∈S (a q).1,if (a q).2 k+qC q∈qa Q c then (1:O) else 0) ⁻¹' {m}=
   ⋃ n:O,{a:q4 | (a q).1=n} ∩
    {a:q4 | (∑ k∈S n,if (a q).2 k+qC q∈qa Q c then (1:O) else 0)=m}:=by
   ext a;simp only[Ao,AM,AB,DQ,A3];exact⟨λ h=>⟨(a q).1,rfl,h⟩,λ⟨n,hn,h⟩=>by rwa[hn]⟩
  rw[g];refine Aq λ n=>?_;refine ((Ae n).preimage (Bt.comp (A1 q))).inter ?_;refine (Ae m).preimage ?_;refine BC _ λ k _=>FN ?_ A4 A4;exact (z9 Q c).preimage (((A1 k).comp (BF.comp (A1 q))).add_const _)
 have i:{a:q4 | PF L W Q Kn a p}=⋂ c∈qE L W Q p,{a:q4 | Kn≤(qU Q a c).length}:=(by ext a;simp[PF]);rw[i];exact Dw _ λ c _=>BX A4 (b c)
lemma jK {L W Q Kn:O} (t:10<=Q) {d:A} (l:0< d) (v:(Kn:J)<=(1-1/2000:J)*(d:J)*(1/(Q:J))^2) (p:O×V):PX d {ωx:q4 | ¬ PF L W Q Kn ωx p} <=((qE L W Q p).card:Y)*E (1/((1/2000:J)^2*(d:J)*(1/(Q:J))^2)):=by
 have a:0< Q:=(by omega);have b:P d {h:qJ | ¬ PF L W Q Kn h.1 p} <=P d {h:qJ | ∃ c∈qE L W Q p,(BU (qO h) (qa Q c):J)<(1-1/2000:J)*(d:J)*(1/(Q:J))^2}:=(by refine measure_mono_ae ?_;filter_upwards [(Br (μ:=PX d) (ν:=PD)).quasiMeasurePreserving.ae (e9 l)] with h q i;simp only[PF,not_forall,NJ] at i;rcases i with⟨c,j,o⟩;refine⟨c,j,?_⟩;change (BU (q6 h.1) (qa Q c):J)< _;rw[<- zE a q c];have n:((qU Q h.1 c).length:J)<(Kn:J):=(by exact_mod_cast o);linarith);have e:PX d {ωx:q4 | ¬ PF L W Q Kn ωx p}=P d {h:qJ | ¬ PF L W Q Kn h.1 p}:=by
  have f:{ωx:q4 | ¬ PF L W Q Kn ωx p}=
   {ωx:q4 | PF L W Q Kn ωx p}ᶜ:=rfl
  rw[f,<- (Br (μ:=PX d) (ν:=PD)).measure_preimage (wW L W Q Kn p).compl.nullMeasurableSet];rfl
 rw[e];refine b.trans ?_;refine jQ (qE L W Q p) (qa Q)
  (λ c _=>⟨z9 Q c,by
   refine (Ln (x:=(0:D)) (r:=‖qC (wu Q c)‖+2)).subset λ x s=>?_;rw[Metric.mem_closedBall,DH];have g:x∈qL (wu Q c):=zD a c s;rw[<- wy] at g;rcases g with⟨u,m,rfl⟩;have k:‖u‖<=2:=by
    rw[AK];simp only[Bw,Au,DF]
    calc
     K (u 0^2+u 1^2)<=K (2^2):=FO (by nlinarith[m.1,m.2.1,m.2.2.1,m.2.2.2])
     _ = 2:=G5 (by norm_num)
   calc
    ‖u+qC (wu Q c)‖<=‖u‖+‖qC (wu Q c)‖:=norm_add_le _ _
    _<=‖qC (wu Q c)‖+2:=by linarith⟩)
  (by positivity)
  (λ c _=>by rw[zM a c,DU (AG _)])
  l (by norm_num) (by norm_num)
def qv {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) (box:F (V×V)):(d:O)->V×V->sT (q0 Q Mc hQ hM).St d->sT (q0 Q Mc hQ hM).St d
 | 0,_,_=>PUnit.unit
 | d+1,c,ch=>
  λ e=>if q5 c e.1.1∈box then (ch e).map (qv hQ hM box d (q5 c e.1.1))
   else []
def wp {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) (box:F (V×V)):(d:O)->V×V->sT (q0 Q Mc hQ hM).St d->Prop
 | 0,_,_=>True
 | d+1,c,ch=>∀ e,(q5 c e.1.1∉box->ch e=[])/\(q5 c e.1.1∈box->∀ t∈ch e,wp hQ hM box d (q5 c e.1.1) t)
lemma j5 {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) (box:F (V×V)):∀(d:O) (c:V×V) (T:sT (q0 Q Mc hQ hM).St d),wp hQ hM box d c (qv hQ hM box d c T)
 | 0,_,_=>trivial
 | d+1,c,ch=>λ e=>by
  constructor
  {intro a;simp[qv,a]}
  .
   intro b t f
   simp only[qv,b,↓reduceIte,Dc] at f
   rcases f with⟨g,_,rfl⟩
   exact j5 hQ hM box d (q5 c e.1.1) g
def qq {St:Type} [Dx St]:(d:O)->sT St d->O
 | 0,_=>0
 | d+1,ch=>∑ e:St,((ch e).length+((ch e).map (qq d)).sum)
def qZ {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) (box:F (V×V)):(d:O)->V×V->sT (q0 Q Mc hQ hM).St d->Y
 | 0,_,_=>1
 | d+1,c,ch=>
  ∏ e:(q0 Q Mc hQ hM).St,if q5 c e.1.1∈box then N ((q0 Q Mc hQ hM).lm e) {(ch e).length} *(ch e).foldr (λ t a=>qZ hQ hM box d (q5 c e.1.1) t*a) 1
   else if ch e=[] then 1 else 0
def qM {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) (box:F (V×V)) (b:A):(d:O)->V×V->sT (q0 Q Mc hQ hM).St d->Y
 | 0,_,_=>1
 | d+1,c,ch=>
  (∏ z:↥(qi Q),if q5 c z.1∈box then wo Mc (qh Q b) b (λ j:I Mc=>(ch (z,j)).length)
   else if ∀ j:I Mc,ch (z,j)=[] then 1 else 0)*
  (∏ e:(q0 Q Mc hQ hM).St,if q5 c e.1.1∈box then (ch e).foldr (λ t a=>qM hQ hM box b d (q5 c e.1.1) t*a) 1
   else 1)
lemma ed {Q Mc:O} (p:10<=Q) (q:10<=Mc) (n:F (V×V)):∀(d:O) (c:V×V) (T_p:sT (q0 Q Mc p q).St d),(∑' T:sT (q0 Q Mc p q).St d,if qv p q n d c T=T_p then qd (q0 Q Mc p q).lm d T else 0)=qZ p q n d c T_p:=by
 let S:=q0 Q Mc p q;intro d
 induction d with
 | zero=>intro c T_p;change (∑' T:PUnit,if qv p q n 0 c T=T_p then qd S.lm 0 T else 0)=_;rw[Gc PUnit.unit (λ x hx=>Di (BO x _) hx)];have ha:PUnit.unit=T_p:=BO _ _;simp[qv,qd,qZ,ha]
 | succ d ih=>
  intro c b;change (∑' u:S.St->X (sT S.St d),if qv p q n (d+1) c u=b then qd S.lm (d+1) u else 0)=_;have hb:∀ u:S.St->X (sT S.St d),(if qv p q n (d+1) c u=b then qd S.lm (d+1) u else 0)=∏ e:S.St,if q5 c e.1.1∈n then if (u e).map (qv p q n d (q5 c e.1.1))=b e then N (S.lm e) {(u e).length}*(u e).foldr (λ t o=>qd S.lm d t*o) 1 else 0 else if b e=[] then N (S.lm e) {(u e).length}*(u e).foldr (λ t o=>qd S.lm d t*o) 1 else 0:=(by intro u;have w:qv p q n (d+1) c u=b ↔ ∀ e:S.St,(if q5 c e.1.1∈n then (u e).map (qv p q n d (q5 c e.1.1)) else [])=b e:=(by simp only[qv];exact DY);rw[if_congr w rfl rfl];by_cases hall:∀ e:S.St,(if q5 c e.1.1∈n then (u e).map (qv p q n d (q5 c e.1.1)) else [])=b e;{rw[Fl hall];simp only[qd];refine A9 rfl λ e _=>?_;have he:=hall e;by_cases hin:q5 c e.1.1∈n;{simp only[hin,↓reduceIte] at he ⊢;rw[Fl he]};{simp only[hin,↓reduceIte] at he ⊢;rw[Fl he.symm]}};{rw[F6 hall];push Not at hall;rcases hall with⟨e0,h4⟩;symm;refine GA (T0 e0) ?_;by_cases hin:q5 c e0.1.1∈n;{simp only[hin,↓reduceIte] at h4 ⊢;rw[F6 h4]};{simp only[hin,↓reduceIte] at h4 ⊢;rw[F6 (H1 h4)]}});simp_rw[hb];rw[we (f:=λ(e:S.St) (l:X (sT S.St d))=>
   if q5 c e.1.1∈n then if l.map (qv p q n d (q5 c e.1.1))=b e then N (S.lm e) {l.length}*l.foldr (λ t o=>qd S.lm d t*o) 1
    else 0
   else if b e=[] then N (S.lm e) {l.length}*l.foldr (λ t o=>qd S.lm d t*o) 1
    else 0)]
  refine A9 rfl λ e _=>?_;by_cases hin:q5 c e.1.1∈n
  .
   simp only[hin,↓reduceIte];let k:=(b e).length;let eL:X (sT S.St d) ≃ Σ m:O,{l:X (sT S.St d) // l.length=m}:=
    {
     toFun:=λ l=>⟨l.length,⟨l,rfl⟩⟩,invFun:=λ⟨_,l⟩=>l.1,
     left_inv:=λ _=>rfl,right_inv:=λ⟨_,⟨_,rfl⟩⟩=>rfl }
   rw[<- BE eL.symm,Fh];dsimp only[eL,BK];have y:∀ m:O,m≠ k->(∑' l:{l:X (sT S.St d) // l.length=m},if l.1.map (qv p q n d (q5 c e.1.1))=b e then N (S.lm e) {l.1.length}*l.1.foldr (λ t o=>qd S.lm d t*o) 1 else 0)=0:=(by intro m hc;refine LU.mpr λ l=>?_;have hne':l.1.map (qv p q n d (q5 c e.1.1))≠ b e:=λ h=>hc (by have:=L Ml h;simp[l.2,k] at this;exact this);rw[F6 hne']);rw[Gc k y];let h5:{l:X (sT S.St d) // l.length=k} ≃ (I k->sT S.St d):=
    {
     toFun:=λ⟨l,hl⟩ i=>l.get (i.cast hl.symm)
     invFun:=λ f=>⟨Bs f,Ba⟩
     left_inv:=λ⟨l,hl⟩=>AN (HJ (by simp[hl]) λ i h1 h2=>by simp)
     right_inv:=λ f=>funext λ i=>by simp }
   rw[<- BE h5.symm];dsimp only[h5,BK];have r:∀ f:I k->sT S.St d,(if (Bs f).map (qv p q n d (q5 c e.1.1))=b e then N (S.lm e) {(Bs f).length}*(Bs f).foldr (λ t o=>qd S.lm d t*o) 1 else 0)=N (S.lm e) {k} *∏ i:I k,if qv p q n d (q5 c e.1.1) (f i)=(b e).get i then qd S.lm d (f i) else 0:=by
    intro f;have v:(Bs f).map (qv p q n d (q5 c e.1.1))=b e ↔ ∀ i:I k,qv p q n d (q5 c e.1.1) (f i)=(b e).get i:=(by constructor;{intro h i;have hi:i.1<(b e).length:=i.isLt;have:=L (λ l=>l[i.1]?) h;simp only[List.getElem?_map,List.getElem?_ofFn,i.isLt,↓reduceDIte,List.getElem?_eq_getElem hi,MN,AP.injEq] at this;simpa[KS] using this};{intro h;apply HJ (by simp[k]);intro i h1 h2;simpa using h ⟨i,by simpa[k] using h2⟩});have s:∀(m:O) (g:I m->sT S.St d),(Bs g).foldr (λ t o=>qd S.lm d t*o) 1=∏ i:I m,qd S.lm d (g i):=by
     intro m;induction m with
     | zero=>intro _;simp
     | succ m ihm=>intro g;rw[HS,Dm,D4,ihm]
    have h6:=s k f;rw[Ba,h6,if_congr v rfl rfl];by_cases hall:∀ i:I k,qv p q n d (q5 c e.1.1) (f i)=(b e).get i;{rw[Fl hall];congr 1;exact A9 rfl λ i _=>(Fl (hall i)).symm};{rw[F6 hall];push Not at hall;rcases hall with⟨i0,hd⟩;symm;rw[mul_eq_zero];right;exact GA (T0 i0) (F6 hd)}
   simp_rw[r,AU];rw[we (f:=λ(i:I k) (t:sT S.St d)=>if qv p q n d (q5 c e.1.1) t=(b e).get i then qd S.lm d t else 0)];congr 1;have h0:∀ i:I k,(∑' t:sT S.St d,if qv p q n d (q5 c e.1.1) t=(b e).get i then qd S.lm d t else 0)=qZ p q n d (q5 c e.1.1) ((b e).get i):=λ i=>ih (q5 c e.1.1) ((b e).get i);simp_rw[h0];have z:∀(l:X (sT S.St d)),(∏ i:I l.length,qZ p q n d (q5 c e.1.1) (l.get i))=l.foldr (λ t o=>qZ p q n d (q5 c e.1.1) t*o) 1:=by
    intro l;induction l with
    | nil=>simp
    | cons a tl hn=>simp only[AZ,D4,KS,Fin.val_zero,List.getElem_cons_zero,Fin.val_succ,M3,Dm];congr 1
   exact z (b e)
  .
   simp only[hin,↓reduceIte];by_cases hnil:b e=[]
   .
    simp only[hnil,↓reduceIte];let eL:X (sT S.St d) ≃ Σ m:O,{l:X (sT S.St d) // l.length=m}:=
     {
      toFun:=λ l=>⟨l.length,⟨l,rfl⟩⟩,invFun:=λ⟨_,l⟩=>l.1,
      left_inv:=λ _=>rfl,right_inv:=λ⟨_,⟨_,rfl⟩⟩=>rfl }
    rw[<- BE eL.symm,Fh];dsimp only[eL,BK];have h7:∀ m:O,(∑' l:{l:X (sT S.St d) // l.length=m},N (S.lm e) {l.1.length}*l.1.foldr (λ t o=>qd S.lm d t*o) 1)=N (S.lm e) {m}:=λ m=>by
     have h3:∀ l:{l:X (sT S.St d) // l.length=m},N (S.lm e) {l.1.length}*l.1.foldr (λ t o=>qd S.lm d t*o) 1=N (S.lm e) {m}*l.1.foldr (λ t o=>qd S.lm d t*o) 1:=λ l=>by rw[l.2]
     simp_rw[h3,AU,ez (qd S.lm d) (wE S.lm d) m,Bb]
    simp_rw[h7];rw[<- Fm (λ i j hf=>Fw.mpr hf) (λ _=>Ae _)];have:(⋃ m:O,({m}:Set O))=Ay:=(by ext x;simp);rw[this,BH]
   {rw[F6 hnil];exact LU.mpr λ _=>F6 hnil}
lemma eB {Q Mc:O} (g:10<=Q) (h:10<=Mc) (f:F (V×V)):∀(d:O) (c:V×V) (T:sT (q0 Q Mc g h).St d),qZ g h f d c T≠⊤:=by
 intro d;induction d with
 | zero=>intro c _;exact Fv
 | succ d ih=>
  intro c i;refine FU λ e _=>?_;split_ifs
  .
   refine FZ (FH _ _) ?_
   clear*- ih
   induction (i e) with
   | nil=>simp
   | cons a j b=>exact FZ (ih _ a) b
  {exact Fv};{simp}
lemma j6 {Q Mc:O} (i:10<=Q) (k:10<=Mc) (b:F (V×V)):∀(d:O) (c:V×V) (T:sT (q0 Q Mc i k).St d),Dy (λ p:A=>qM i k b p d c T) Ff (𝓝 (qZ i k b d c T)):=by
 let S:=q0 Q Mc i k;intro d
 induction d with
 | zero=>intro c _;exact Bi
 | succ d ih=>
  intro c h;have n:Dy (λ p:A=>∏ z:↥(qi Q),if q5 c z.1∈b then wo Mc (qh Q p) p (λ j:I Mc=>(h (z,j)).length) else if ∀ j:I Mc,h (z,j)=[] then 1 else 0) Ff (𝓝 (∏ z:↥(qi Q),if q5 c z.1∈b then ∏ j:I Mc,N (S.lm (z,j)) {(h (z,j)).length} else if ∀ j:I Mc,h (z,j)=[] then 1 else 0)):=by
   refine zz U _ _ (λ z _=>by
    split_ifs;{exact FU λ j _=>FH _ _};{exact Fv}
    . simp) (λ z _=>?_)
   split_ifs;{exact er i k (λ j=>(h (z,j)).length)};{exact Bi};{exact Bi}
  have f:∀(r:V×V) (l:X (sT S.St d)),Dy (λ p:A=>l.foldr (λ t g=>qM i k b p d r t*g) 1) Ff (𝓝 (l.foldr (λ t g=>qZ i k b d r t*g) 1))/\l.foldr (λ t g=>qZ i k b d r t*g) 1≠⊤:=by
   intro r l;induction l with
   | nil=>exact⟨Bi,Fv⟩
   | cons a x s=>simp only[Dm];exact⟨ENNReal.Tendsto.mul (ih r a) (Fx s.2) s.1 (Fx (eB i k b d r a)),FZ (eB i k b d r a) s.2⟩
  have o:Dy (λ p:A=>∏ e:S.St,if q5 c e.1.1∈b then (h e).foldr (λ t g=>qM i k b p d (q5 c e.1.1) t*g) 1 else 1) Ff (𝓝 (∏ e:S.St,if q5 c e.1.1∈b then (h e).foldr (λ t g=>qZ i k b d (q5 c e.1.1) t*g) 1 else 1)):=by
   refine zz U _ _ (λ e _=>by
    split_ifs;{exact (f _ _).2}
    . exact Fv) (λ e _=>?_)
   split_ifs;{exact (f _ _).1};{exact Bi}
  have q:=ENNReal.Tendsto.mul n (Fx (FU λ e _=>by split_ifs<;>[exact (f _ _).2;exact Fv]))
   o
   (Fx (FU λ z _=>by split_ifs<;>[exact FU λ _ _=>FH _ _;exact Fv;simp]))
  have m :(∏ z:↥(qi Q),if q5 c z.1∈b then ∏ j:I Mc,N (S.lm (z,j)) {(h (z,j)).length} else if ∀ j:I Mc,h (z,j)=[] then 1 else 0)*(∏ e:S.St,if q5 c e.1.1∈b then (h e).foldr (λ t g=>qZ i k b d (q5 c e.1.1) t*g) 1 else 1)=qZ i k b (d+1) c h:=by
   have v:(∏ z:↥(qi Q),if q5 c z.1∈b then ∏ j:I Mc,N (S.lm (z,j)) {(h (z,j)).length} else if ∀ j:I Mc,h (z,j)=[] then 1 else 0)=∏ e:S.St,if q5 c e.1.1∈b then N (S.lm e) {(h e).length} else if h e=[] then 1 else 0:=by
    change _ = ∏ e:↥(qi Q)×I Mc,if q5 c e.1.1∈b then N (S.lm e) {(h e).length}
     else if h e=[] then 1 else 0
    rw[H2];refine A9 rfl λ z _=>?_;by_cases hin:q5 c z.1∈b;{simp[hin]};{simp only[hin,↓reduceIte];by_cases hall:∀ j:I Mc,h (z,j)=[];{rw[Fl hall];symm;exact DC λ j _=>Fl (hall j)};{rw[F6 hall];push Not at hall;rcases hall with⟨w,u⟩;symm;exact GA (T0 w) (F6 u)}}
   rw[v,<- BQ];refine A9 rfl λ e _=>?_;by_cases hin:q5 c e.1.1∈b;{simp only[hin,↓reduceIte];rfl};{simp only[hin,↓reduceIte,Bb]}
  rwa[m] at q
lemma eu {Q Mc L W:O} (p:10<=Q) (q:10<=Mc):
 let S:=q0 Q Mc p q
 let i:=qc L W Q
 ∀(m d:O) (P P':J->J->J->sT S.St m->Prop) (x y cost:J) (c:V×V) (T:sT S.St (d+m)),(d:J)+1<=(c.1:J)*(1/(Q:J))->(c.1:J)*(1/(Q:J))+(d:J)+1<=(L:J)->-(W:J)+(d:J)+1<=(c.2:J)*(1/(Q:J))->(c.2:J)*(1/(Q:J))+(d:J)+1<=(W:J)->(∀ r s j u t',(u.1:J)*(1/(Q:J))-(c.1:J)*(1/(Q:J))=r-x->(u.2:J)*(1/(Q:J))-(c.2:J)*(1/(Q:J))=s-y->P r s j t'->P' r s j (qv p q i m u t'))->qK S P d x y cost T->qK S P' d x y cost (qv p q i (d+m) c T):=by
 intro S i m d;have g:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q));have k:∀ c:V×V,0<=(c.1:J)*(1/(Q:J))->(c.1:J)*(1/(Q:J))<(L:J)->-(W:J)<=(c.2:J)*(1/(Q:J))->(c.2:J)*(1/(Q:J))<(W:J)->c∈i:=by
  intro c v w z h4;simp only[i,qc,AE,BI];have h1':(0:J)<=(c.1:J):=(by rw[BL,DN g] at v;linarith);have h2':(c.1:J)<(L:J)*(Q:J):=(by rwa[BL,div_lt_iff₀ g] at w);have h3':-(W:J)*(Q:J)<=(c.2:J):=(by rw[BL,DN g] at z;linarith);have h4':(c.2:J)<(W:J)*(Q:J):=(by rwa[BL,div_lt_iff₀ g] at h4);exact⟨⟨by exact_mod_cast h1',by exact_mod_cast h2'⟩,
   ⟨by exact_mod_cast h3',by exact_mod_cast h4'⟩⟩
 have f:∀ {a b:O} (h:a=b) (c:V×V) (T:sT S.St a),qv p q i b c (sT.cast h T)=sT.cast h (qv p q i a c T):=(by rintro a _ rfl c T;rfl)
 induction d with
 | zero=>
  intro P P' x y cost c T _ _ _ _ hP hex;dsimp only[qK] at hex ⊢
  rw[<- f (HO m)];exact hP x y cost c (sT.cast (HO m) T) (by ring) (by ring) hex
 | succ d ihd=>
  intro P P' x y cost c T v w z h4 hP hex;dsimp only[qK] at hex ⊢
  set ch:S.St->X (sT S.St (d+m)):=sT.cast (Dr d m) T with l;rcases hex with⟨e,t,o,n⟩;have h6:=BS.mp (S.hdx_le e);have h7:=BS.mp (S.hdy_le e);have h8:((q5 c e.1.1).1:J)*(1/(Q:J))=(c.1:J)*(1/(Q:J))+S.dx e:=(by change ((c.1+e.1.1.1:V):J)*(1/(Q:J))=(c.1:J)*(1/(Q:J))+(e.1.1.1:J)*(1/(Q:J));push_cast;ring);have h9:((q5 c e.1.1).2:J)*(1/(Q:J))=(c.2:J)*(1/(Q:J))+S.dy e:=(by change ((c.2+e.1.1.2:V):J)*(1/(Q:J))=(c.2:J)*(1/(Q:J))+(e.1.1.2:J)*(1/(Q:J));push_cast;ring);have ha:q5 c e.1.1∈i:=k (q5 c e.1.1) (by push_cast at v;linarith) (by push_cast at w;linarith)
   (by push_cast at z;linarith) (by push_cast at h4;linarith)
  refine⟨e,qv p q i (d+m) (q5 c e.1.1) t,?_,?_⟩;{rw[<- f (Dr d m),<- l];simp only[qv,ha,↓reduceIte,Dc];exact⟨t,o,rfl⟩}
  .
   refine ihd P P' (x+S.dx e) (y+S.dy e) (cost+S.dc e) (q5 c e.1.1) t (by push_cast at v;linarith) (by push_cast at w;linarith)
    (by push_cast at z;linarith) (by push_cast at h4;linarith)
    (λ r s j u t' hb hc hp=>hP r s j u t' (by linarith) (by linarith) hp)
    n
lemma eV {Q Mc n ℓ L W M_pad:O} (l:10<=Q) (m:10<=Mc) (hp:100<=n) (hq:0<=(q0 Q Mc l m).a0) (i d:J) (c0:V×V) (p:(c0.1:J)*(1/(Q:J))=(M_pad:J)) (q:(c0.2:J)*(1/(Q:J))=i) (h9:(n:J)+5*K n+1<=(M_pad:J)) (ha:(M_pad:J)+(ℓ:J)*(n:J)*(q0 Q Mc l m).a0+5*K n+(n:J)+1<=(L:J)) (s:∀ k:O,k≤ℓ->-(W:J)+(n:J)+5*K n+1≤ i+(k:J)*d) (t:∀ k:O,k≤ℓ->i+(k:J)*d+5*K n+(n:J)+1≤(W:J)) {T:sT (q0 Q Mc l m).St (ℓ*n)} (u:qr (q0 Q Mc l m) n d ℓ 0 0 T):qr (q0 Q Mc l m) n d ℓ 0 0 (qv l m (qc L W Q) (ℓ*n) c0 T):=by
 let S:=q0 Q Mc l m;let o:=qc L W Q;have f:∀ {a b:O} (h:a=b) (c:V×V) (T:sT S.St a),qv l m o b c (sT.cast h T)=sT.cast h (qv l m o a c T):=(by rintro a _ rfl c T;rfl);have x:∀(r k:O) (v w:J) (c:V×V) (T:sT S.St (r*n)),k+r=ℓ->
  |v|<=5*K n->|w|<=5*K n->
  (c.1:J)*(1/(Q:J))=(M_pad:J)+(k:J)*(n:J)*S.a0+v->
  (c.2:J)*(1/(Q:J))=i+(k:J)*d+w->
  qr S n d r v w T->
  qr S n d r v w (qv l m o (r*n) c T):=by
  intro r
  induction r with
  | zero=>intro _ _ _ _ _ _ _ _ _ _ _;trivial
  | succ r ihr=>
   intro k v w c T hg h7 h8 hh hi hs;have j:(r+1)*n=n+r*n:=(by rw[L6,KJ]);have g:k<=ℓ:=(by omega);have y:0<=(k:J)*(n:J)*S.a0:=(by positivity);have z:(k:J)*(n:J)*S.a0<=(ℓ:J)*(n:J)*S.a0:=(by have:(k:J)<=(ℓ:J):=(by exact_mod_cast g);have:0<=(n:J)*S.a0:=(by positivity);nlinarith);have h5:=BS.mp h7;have h6:=BS.mp h8;have h1:(n:J)+1<=(c.1:J)*(1/(Q:J)):=(by linarith);have h2:(c.1:J)*(1/(Q:J))+(n:J)+1<=(L:J):=(by linarith);have h3:-(W:J)+(n:J)+1<=(c.2:J)*(1/(Q:J)):=(by linarith[s k g]);have h4:(c.2:J)*(1/(Q:J))+(n:J)+1<=(W:J):=(by linarith[t k g]);dsimp only[qr] at hs ⊢
   rw[<- f j];exact eu (L:=L) (W:=W) l m (r*n) n _ _ v w 0 c (sT.cast j T) h1 h2 h3 h4
    (λ x1 y1 c1 c' t' hn ho e=>by
     refine⟨e.1,e.2.1,e.2.2.1,?_⟩;refine ihr (k+1) (x1-(n:J)*S.a0) (y1-d) c' t' (by omega) e.1 e.2.1 ?_ ?_ e.2.2.2;{push_cast;linarith}
     . push_cast;linarith) hs
 exact x ℓ 0 0 0 c0 T (by omega) (by simp) (by simp)
  (by rw[LM,Gs,Gs,G7,G7,p])
  (by rw[LM,Gs,G7,G7,q]) u
lemma j9 {Q Mc n ℓ L W M_pad:O} (c:10<=Q) (d:10<=Mc) (hn:100<=n) (y:0<=(q0 Q Mc c d).a0) (f a q:J) (hq:0< q) (e:V×V) (l:(e.1:J)*(1/(Q:J))=(M_pad:J)) (m:(e.2:J)*(1/(Q:J))=f) (o:(n:J)+5*K n+1<=(M_pad:J)) (p:(M_pad:J)+(ℓ:J)*(n:J)*(q0 Q Mc c d).a0+5*K n+(n:J)+1<=(L:J)) (r:∀ k:O,k≤ℓ->-(W:J)+(n:J)+5*K n+1≤ f+(k:J)*a) (t:∀ k:O,k≤ℓ->f+(k:J)*a+5*K n+(n:J)+1≤(W:J)) (u:E q≤∑' T:sT (q0 Q Mc c d).St (ℓ*n),qd (q0 Q Mc c d).lm (ℓ*n) T*(if qr (q0 Q Mc c d) n a ℓ 0 0 T then 1 else 0)):∃ WF:F (sT (q0 Q Mc c d).St (ℓ*n)),(∀ T∈WF,qr (q0 Q Mc c d) n a ℓ 0 0 T/\wp c d (qc L W Q) (ℓ*n) e T)/\E (q/2)≤∑ T∈WF,qZ c d (qc L W Q) (ℓ*n) e T:=by
 let S:=q0 Q Mc c d;let b:=qc L W Q;have g:E q≤∑' T_p:sT S.St (ℓ*n),qZ c d b (ℓ*n) e T_p*(if qr S n a ℓ 0 0 T_p/\wp c d b (ℓ*n) e T_p then 1 else 0):=by
  refine u.trans ?_;have j:(∑' T:sT S.St (ℓ*n),qd S.lm (ℓ*n) T*(if qr S n a ℓ 0 0 T then 1 else 0)) ≤ ∑' T:sT S.St (ℓ*n),qd S.lm (ℓ*n) T*(if qr S n a ℓ 0 0 (qv c d b (ℓ*n) e T)/\wp c d b (ℓ*n) e (qv c d b (ℓ*n) e T) then 1 else 0):=(by refine Bj λ T=>?_;gcongr;by_cases h:qr S n a ℓ 0 0 T;{have z:qr S n a ℓ 0 0 (qv c d b (ℓ*n) e T):=eV c d hn y f a e l m o p r t h;have x:=j5 c d b (ℓ*n) e T;simp[h,z,x]};{simp[h]});refine j.trans_eq ?_;have v:=(ENNReal.tsum_fiberwise (λ T:sT S.St (ℓ*n)=>qd S.lm (ℓ*n) T*(if qr S n a ℓ 0 0 (qv c d b (ℓ*n) e T)/\wp c d b (ℓ*n) e (qv c d b (ℓ*n) e T) then 1 else 0)) (qv c d b (ℓ*n) e)).symm;rw[v];refine tsum_congr λ T_p=>?_;rw[<- ed c d b (ℓ*n) e T_p,<- Fn];rw[tsum_subtype (qv c d b (ℓ*n) e ⁻¹' {T_p})
   (λ T:sT S.St (ℓ*n)=>qd S.lm (ℓ*n) T*(if qr S n a ℓ 0 0 (qv c d b (ℓ*n) e T)/\wp c d b (ℓ*n) e (qv c d b (ℓ*n) e T) then 1 else 0))]
  refine tsum_congr λ T=>?_;by_cases h:qv c d b (ℓ*n) e T=T_p;{simp[Nr,h];rfl};{simp[Nr,h]}
 have w:E (q/2) < ∑' T_p:sT S.St (ℓ*n),qZ c d b (ℓ*n) e T_p*(if qr S n a ℓ 0 0 T_p/\wp c d b (ℓ*n) e T_p then 1 else 0):=AV ((La hq).mpr (by linarith)) g;rw[ENNReal.tsum_eq_iSup_sum] at w;rcases lt_iSup_iff.mp w with⟨s,hs⟩;let WF:=s.filter λ T_p=>qr S n a ℓ 0 0 T_p/\wp c d b (ℓ*n) e T_p;refine⟨WF,λ T hT=>(C.mp hT).2,?_⟩;have i:∑ T_p∈s,qZ c d b (ℓ*n) e T_p*(if qr S n a ℓ 0 0 T_p/\wp c d b (ℓ*n) e T_p then 1 else 0)=∑ T_p∈WF,qZ c d b (ℓ*n) e T_p:=by rw[Gj];refine Ac rfl λ T_p _=>by split_ifs<;>simp
 rw[<- i];exact hs.le
def qw (a:qu):Z->X O->J
 | _,[]=>0
 | u,v::vs=>a s(u,some v)+qw a (some v) vs
def qA (X:O->D):Z->X0 O->Prop
 | _,[]=>True
 | u,v::vs=>dist (Bn X u) (X v)<1/\qA X (some v) vs
def qe (u:Z) (l:X O):Z:=(l.getLast?.map some).getD u
lemma wO (u:Z) (v:O) (vs:X O):qe u (v::vs)=qe (some v) vs:=by
 cases vs with
 | nil=>rfl
 | cons w b=>have a:w::b≠[]:=List.cons_ne_nil _ _;simp[qe,List.getLast?_eq_getLast_of_ne_nil a]
lemma z1 (u:Z) (a b:X O):qe u (a++ b)=qe (qe u a) b:=by
 induction a generalizing u with
 | nil=>simp[qe]
 | cons v d c=>simp only[Lf,wO];exact c (some v)
lemma zg (ωd:qu) (u:Z) (a b:X O):qw ωd u (a++ b)=qw ωd u a+qw ωd (qe u a) b:=by
 induction a generalizing u with
 | nil=>simp[qw,qe]
 | cons v d c=>simp only[Lf,qw,wO,c (some v)];ring
lemma za (X:O->D) (u:Z) (a b:X0 O):qA X u (a++ b)↔qA X u a/\qA X (qe u a) b:=by
 induction a generalizing u with
 | nil=>simp[qA,qe]
 | cons v d c=>simp only[Lf,qA,wO,c (some v),and_assoc]
def qx (a:X O) (b:F Z) (K:O):X O:=(a.filter (λ v=>decide ((some v:Z)∉b))).take K
lemma wY {a:X O} (c:a.Nodup) (b:F Z) (K:O):(qx a b K).Nodup:=(c.filter _).take
lemma qW {a:X O} {b:F Z} {K v:O} (d:v∈qx a b K):v∈a/\(some v:Z)∉b:=by have c:=Hw d;rw[AS] at c;exact⟨c.1,of_decide_eq_true c.2⟩
lemma zV {c:X O} (j:c.Nodup) (b:F Z) (K:O) (m:K+b.card<=c.length):(qx c b K).length=K:=by
 unfold qx;rw[Lc,min_eq_left];have i:c.length=(c.filter (λ v=>decide ((some v:Z)∉b))).length+(c.filter (λ v=>decide ((some v:Z)∈b))).length:=by
  have e:∀ l:X O,l.length=(l.filter (λ v=>decide ((some v:Z)∉b))).length+(l.filter (λ v=>decide ((some v:Z)∈b))).length:=by
   intro l;induction l with
   | nil=>simp
   | cons a o p=>by_cases h:(some a:Z)∈b;{rw[LR (by simp[h]),LQ (by simp[h])];simp only[AZ];omega};{rw[LQ (by simp[h]),LR (by simp[h])];simp only[AZ];omega}
  exact e c
 have f:(c.filter (λ v=>decide ((some v:Z)∈b))).length<=b.card:=by
  let s:=(c.filter (λ v=>decide ((some v:Z)∈b))).toFinset;have d:s.card=(c.filter (λ v=>decide ((some v:Z)∈b))).length:=Go (j.filter _);rw[<- d];have g:s.image (λ v:O=>(some v:Z))⊆b:=(by intro x n;rcases A5.mp n with⟨v,k,rfl⟩;rw[Ag,AS] at k;exact of_decide_eq_true k.2)
  calc
   s.card=(s.image (λ v:O=>(some v:Z))).card:=(F3 s (λ _ _ h=>AP.inj h)).symm
   _<=b.card:=HA g
 omega
def w4 (u:Z) (a:X O):F (Dp Z):=a.toFinset.image (λ v=>s(u,some v))
lemma u0 {u:Z} {S:Set O} (g:∀ v∈S,(some v:Z)≠ u):N2 (λ v:O=>s(u,some v)) S:=by intro a b d f e;dsimp only at e;have c:(some a:Z)∈s(u,some d):=(by rw[<- e];exact K3 _ _);rcases Fq.mp c with h | h2;{exact Di h (g a b)};{exact AP.inj h2}
lemma jo {u:Z} {a:X O} (b:a.Nodup) (c:∀ v∈a,(some v:Z)≠ u):(w4 u a).card=a.length:=by unfold w4;rw[Lv (u0 λ v d=>c v (Ag.mp d)),Go b]
abbrev qy:=F Z×F Z
def qN (a:F Z) (b:F (Dp Z)):Prop:=∀ e∈b,∃ w∈a,w∈e
def qs {α:Type*} (Post:α->qy->Prop):F0 (Dp Z)->q3 (α×qy)->Prop
 | avoid,.ret (a,st')=>Post a st'/\qN st'.1 avoid
 | avoid,@q3.query _ F _ _ _ _ next=>G8 F avoid/\∀ b,qs Post (avoid∪F) (next b)
lemma qs.tFr {α:Type*} {Post:α->qy->Prop} {c:F0 (Dp Z)} {p:q3 (α×qy)} (h:qs Post c p):p.Fr c:=by
 induction p generalizing c with
 | ret a=>trivial
 | query F β obs hobs next ih=>exact⟨h.1,λ b=>ih b (h.2 b)⟩
lemma qs.mono {α:Type*} {P Q:α->qy->Prop} {c:F0 (Dp Z)} {p:q3 (α×qy)} (h:qs P c p) (e:∀ a d,P a d->Q a d):qs Q c p:=by
 induction p generalizing c with
 | ret r=>rcases r with⟨a,d⟩;exact⟨e a d h.1,h.2⟩
 | query F β obs hobs next ih=>exact⟨h.1,λ b=>ih b (h.2 b)⟩
lemma qs.bind {α f:Type*} {P:α->qy->Prop} {Q:f->qy->Prop} {p:q3 (α×qy)} {k:α×qy->q3 (f×qy)} {c:F0 (Dp Z)} (e:qs P c p) (g:∀ a d av,P a d->qN d.1 av->qs Q av (k (a,d))):qs Q c (p.bind k):=by
 induction p generalizing c with
 | ret r=>rcases r with⟨a,d⟩;exact g a d c e.1 e.2
 | query F γ obs hobs next ih=>exact⟨e.1,λ b=>ih b (e.2 b)⟩
lemma qs.ePt {α:Type*} {Post:α->qy->Prop} {b:F0 (Dp Z)} {p:q3 (α×qy)} (h:qs Post b p) (ωd:qu):Post (p.eval ωd).1 (p.eval ωd).2:=by
 induction p generalizing b with
 | ret r=>rcases r with⟨a,c⟩;exact h.1
 | query F β obs hobs next ih=>exact ih _ (h.2 _)
lemma qs.pBE {α f:Type*} {Post:α->qy->Prop} {e:F0 (Dp Z)} {p:q3 (α×qy)} (h:qs Post e p) (k:α×qy->q3 (f×qy)) (P:α×qy->Prop) (Q:f×qy->Prop) {c:Y} (g:∀ a d,Post a d->P (a,d)->(k (a,d)).prob Q=c) (i:∀ a d,Post a d->¬ P (a,d)->(k (a,d)).prob Q=0):(p.bind k).prob Q=p.prob P*c:=by
 induction p generalizing e with
 | ret r=>rcases r with⟨a,d⟩;by_cases hP:P (a,d);{simp only[q3.bind,q3.prob,hP,↓reduceIte,Bf];exact g a d h.1 hP};{simp only[q3.bind,q3.prob,hP,↓reduceIte,Gs];exact i a d h.1 hP}
 | query F γ obs hobs next ih=>simp only[q3.bind,q3.prob,Bk];refine Ac rfl λ b _=>?_;rw[ih b (h.2 b),AA]
lemma qs.pBL {α e:Type*} {Post:α->qy->Prop} {d:F0 (Dp Z)} {p:q3 (α×qy)} (h:qs Post d p) (k:α×qy->q3 (e×qy)) (P:α×qy->Prop) (Q:e×qy->Prop) {r:Y} (f:∀ a c,Post a c->P (a,c)->(k (a,c)).prob Q≤ r):(p.bind k).prob Q<=p.prob (λ x=>¬ P x)+p.prob P*r:=by
 induction p generalizing d with
 | ret x=>rcases x with⟨a,c⟩;by_cases hP:P (a,c);{simp only[q3.bind,q3.prob,hP,not_true_eq_false,↓reduceIte,Gt,Bf];exact f a c h.1 hP};{simp only[q3.bind,q3.prob,hP,not_false_eq_true,↓reduceIte,Gs,G7];exact (k (a,c)).prob_le_one Q}
 | query F γ obs hobs next ih=>
  simp only[q3.bind,q3.prob]
  calc
   ∑ b,(Ai λ _:↥F=>q9) (obs ⁻¹' {b})*((next b).bind k).prob Q ≤ ∑ b,(Ai λ _:↥F=>q9) (obs ⁻¹' {b})*((next b).prob (λ x=>¬ P x)+(next b).prob P*r):=Am λ b _=>by gcongr;exact ih b (h.2 b)
   _ = (∑ b,(Ai λ _:↥F=>q9) (obs ⁻¹' {b})*(next b).prob (λ x=>¬ P x))+(∑ b,(Ai λ _:↥F=>q9) (obs ⁻¹' {b})*(next b).prob P)*r:=by simp_rw[K2,AO,Bk,AA]
lemma qs.iSB {α f:Type*} {Post:α->qy->Prop} {c:F0 (Dp Z)} {E:Set (Dp Z)} {p:q3 (α×qy)} {k:α×qy->q3 (f×qy)} (h:qs Post c p) (e:p.IS E) (g:∀ a d,Post a d->(k (a,d)).IS E):(p.bind k).IS E:=by
 induction p generalizing c with
 | ret x=>rcases x with⟨a,d⟩;exact g a d h.1
 | query F γ obs hobs next ih=>exact⟨e.1,λ b=>ih b (h.2 b) (e.2 b)⟩
lemma z2 {u:Z} {d:X O} {st:qy} {b:F (Dp Z)} (j:st.1⊆st.2) (c:u∉st.1) (g:∀ v∈d,(some v:Z)∉st.2) (k:qN st.1 b):G8 (w4 u d) b:=by rw[AY];intro e h i;rcases A5.mp h with⟨v,l,rfl⟩;rcases k s(u,some v) i with⟨w,a,f⟩;rcases Fq.mp f with rfl | rfl;{exact c a};{exact g v (Ag.mp l) (j a)}
lemma z3 {u:Z} {c:X O} {a:F Z} {b:F (Dp Z)} (f:qN a b):qN (insert u a) (b∪w4 u c):=by intro e g;rcases Hi.mp g with h | h2;{rcases f e h with⟨w,i,d⟩;exact⟨w,Bh i,d⟩};{rcases A5.mp h2 with⟨v,_,rfl⟩;exact⟨u,D2 u a,N1 _ _⟩}
lemma jL {F:F0 (Dp Z)} {t:J} (h:0<=t):(Ai λ _:↥F=>q9) {x:↥F->J | ∀ e:↥F,¬ (0< x e/\x e≤ t)}=E (H (-((F.card:J)*t))):=by
 have b:{x:↥F->J | ∀ e:↥F,¬ (0< x e/\x e≤ t)}=Ay.pi (λ _:↥F=>(FX 0 t)ᶜ):=(by ext x;simp[Gx]);rw[b,Fo];have c:q9 (FX 0 t)ᶜ=E (H (-t)):=by
  have a:(FX 0 t)ᶜ=Hu 0∪GB t:=(by ext r;simp only[Gq,Gx,not_and_or,Ng,NJ,Kb,Hy,K6]);rw[a,measure_union (Ah.mpr λ r f g=>by
   simp only[Hy,K6] at f g;linarith) Hq]
  have d:q9 (Hu 0)=0:=(by simpa using zf FB);rw[d,Gt,zr h]
 simp_rw[c];rw[D9,Be,Mz,<- Bo (Ap _).le,<- D7];congr 2;ring
def wc (Q K:O) (tM:J) (ωx:q4) (u:Z) (cN:V×V) (st:qy):q3 (W O×qy):=
 let c:=qx (ql Q ωx cN) st.2 K
 let F:=w4 u c
 let a:(↥F->J)->(↥F->Bool):=λ x e=>decide (0< x e/\x e<=tM)
 have d:∀ b:↥F->Bool,B (a ⁻¹' {b}):=λ b=>by
  have f:a ⁻¹' {b}=Ay.pi λ e:↥F=>if b e then FX 0 tM else (FX 0 tM)ᶜ:=by
   ext x
   simp only[Ao,AM,DY,DD,a]
   refine forall_congr' λ e=>?_
   cases hbe:b e<;>simp[Gx]
  rw[f]
  exact AH λ e=>by split_ifs<;>[exact Hr;exact measurableSet_Ioc.compl]
 q3.query F (↥F->Bool) a d λ b=>
  let g:=c.filter λ v=>if hv:s(u,some v)∈F then b ⟨s(u,some v),hv⟩ else false
  match g with
  | v::_=>q3.ret (some v,(insert u st.1,insert (some v) st.2))
  | []=>q3.ret (none,(insert u st.1,st.2))
lemma jU {L W Q K:O} (g:0< Q) {tM:J} {ωx:q4} {p:O×V} {u:Z} {cN:V×V} {st:qy} (h:cN∈qE L W Q p) (i:(∃ w∈qb L W ωx p,u=some w)\/(p.1=0/\u=none)\/(∃ j':V,F5 (((p.1-1:O):V)+j')/\1≤ p.1/\∃ w∈qb L W ωx (p.1-1,j'),u=some w)):(wc Q K tM ωx u cN st).IS (w5 L W ωx p):=by unfold wc;refine⟨λ e f=>?_,λ b=>by dsimp only;split<;>trivial⟩;rcases A5.mp f with⟨v,d,rfl⟩;have a:v∈qb L W ωx p:=qX g h (qW (Ag.mp d)).1;rcases i with⟨w,c,rfl⟩ | ⟨hp0,rfl⟩ | ⟨j',hj',hp1,w,c,rfl⟩;{exact⟨v,a,GN ⟨w,c,M1⟩⟩};{exact⟨v,a,Fx (GN ⟨hp0,rfl⟩)⟩};{exact⟨v,a,Fx (Fx ⟨j',hj',hp1,w,c,rfl⟩)⟩}
lemma jp {Q K:O} {tM:J} (w:0<=tM) {ωx:q4} {u:Z} {cN:V×V} {st:qy} (i:u∈st.2) (n:K+st.2.card<=(ql Q ωx cN).length):(wc Q K tM ωx u cN st).prob (λ r=>r.1=none)=E (H (-((K:J)*tM))):=by
 unfold wc q3.prob;set a:=qx (ql Q ωx cN) st.2 K;set F:=w4 u a;have o:a.Nodup:=wY (wG Q ωx cN) st.2 K;have j:a.length=K:=zV (wG Q ωx cN) st.2 K n;have k:∀ v∈a,(some v:Z)≠ u:=λ v g q=>(qW g).2 (q.symm ▸ i);have f:F.card=K:=(by rw[jo o k,j]);have d:∀ b:↥F->Bool,
  ((match a.filter (λ v=>if g:s(u,some v)∈F then b ⟨s(u,some v),g⟩ else false) with
   | v::_=>q3.ret (some v,(insert u st.1,insert (some v) st.2))
   | []=>q3.ret (none,(insert u st.1,st.2))).prob (λ r=>r.1=none))=
  if b=λ _=>false then 1 else 0:=by
  intro b;have c:a.filter (λ v=>if g:s(u,some v)∈F then b ⟨s(u,some v),g⟩ else false)=[] ↔ b=λ _=>false:=by
   rw[M4];constructor
   .
    intro h;funext ⟨e,l⟩;rcases A5.mp l with⟨v,g,rfl⟩;have t:=h v (Ag.mp g);simp only[l,↓reduceDIte] at t
    cases hb:b ⟨s(u,some v),l⟩<;>simp_all
   {rintro rfl v g;have l:s(u,some v)∈F:=A5.mpr ⟨v,Ag.mpr g,rfl⟩;simp[l]}
  cases hg:a.filter (λ v=>if g:s(u,some v)∈F then b ⟨s(u,some v),g⟩ else false) with
  | nil=>rw[Fl (c.mp hg)];simp[q3.prob]
  | cons v y=>
   have p:b≠λ _=>false:=λ h=>by have:=c.mpr h;rw[hg] at this;cases this
   rw[F6 p];simp[q3.prob]
 simp_rw[d,mul_ite,Bb,GG];rw[Finset.sum_ite_eq' U (λ _:↥F=>false)];simp only[T,↓reduceIte];have m:(λ(x:↥F->J) (e:↥F)=>decide (0< x e/\x e<=tM)) ⁻¹' {λ _=>false}=
  {x:↥F->J | ∀ e:↥F,¬ (0< x e/\x e≤ tM)}:=by
  ext x;simp[DY]
 rw[m,jL w,f]
lemma jq {Q K:O} {tM:J} {ωx:q4} {u:Z} {cN:V×V}
 {st:qy} {ωd:qu}:
 let b:=(wc Q K tM ωx u cN st).eval ωd
 b.2.1=insert u st.1/\
 st.2⊆b.2.2/\
 b.2.2.card<=st.2.card+1/\
 (∀ v,b.1=some v->v∈ql Q ωx cN/\(some v:Z)∉st.2/\0<ωd s(u,some v)/\ωd s(u,some v)<=tM/\b.2.2=insert (some v) st.2):=by
 dsimp only[wc,q3.eval];set c:=qx (ql Q ωx cN) st.2 K;set F:=w4 u c
 cases hg:c.filter (λ v=>if hv:s(u,some v)∈F then decide (0<ωd s(u,some v)/\ωd s(u,some v)<=tM) else false) with
 | nil=>dsimp only[q3.eval];refine⟨rfl,Finset.Subset.refl _,NH _,λ _ h=>by cases h⟩
 | cons v i=>dsimp only[q3.eval];have a:v∈c.filter (λ v=>if hv:s(u,some v)∈F then decide (0<ωd s(u,some v)/\ωd s(u,some v)<=tM) else false):=(by rw[hg];exact Ak);rw[AS] at a;have g:s(u,some v)∈F:=A5.mpr ⟨v,Ag.mpr a.1,rfl⟩;have d:=a.2;simp only[g,↓reduceDIte,DB] at d;refine⟨rfl,AD _ _,Kq _ _,λ j f=>?_⟩;injection f with e;subst e;exact⟨(qW a.1).1,(qW a.1).2,d.1,d.2,rfl⟩
def qt (Q K:O) (tM:J) (a:q4):Z->X (V×V)->qy->q3 (W (X O)×qy)
 | _,[],st=>q3.ret (some [],st)
 | u,c::cs,st=>
  (wc Q K tM a u c st).bind λ⟨res,st1⟩=>match res with
   | none=>q3.ret (none,st1)
   | some v=>
    (qt Q K tM a (some v) cs st1).bind λ⟨res2,st2⟩=>match res2 with
     | none=>q3.ret (none,st2)
     | some b=>q3.ret (some (v::b),st2)
lemma zN {L W Q K:O} (k:0< Q) {tM:J} {ωx:q4} {p:O×V} (g:X (V×V)):∀(u:Z) (h:qy),(∀ c∈g,c∈qE L W Q p)->((∃ w∈qb L W ωx p,u=some w)\/(p.1=0/\u=none)\/(∃ j':V,F5 (((p.1-1:O):V)+j')/\1≤ p.1/\∃ w∈qb L W ωx (p.1-1,j'),u=some w))->(qt Q K tM ωx u g h).IS (w5 L W ωx p):=by
 induction g with
 | nil=>intro _ _ _ _;trivial
 | cons c g m=>
  intro u h f l;have j:c∈qE L W Q p:=f c (Ak);unfold qt;unfold wc q3.bind;set a:=qx (ql Q ωx c) h.2 K;set F:=w4 u a;refine⟨(jU (tM:=tM) k j l).1,λ b=>?_⟩;dsimp only
  cases hg:a.filter (λ v=>if hv:s(u,some v)∈F then b ⟨s(u,some v),hv⟩ else false) with
  | nil=>trivial
  | cons v o=>dsimp only[q3.bind];have d:v∈a:=(AS.mp (hg ▸ Ak)).1;have e:v∈qb L W ωx p:=qX k j (qW d).1;exact q3.IS.bind (m (some v) _ (λ n i=>f n (A7 _ i)) (GN ⟨v,e,rfl⟩)) (λ⟨r,_⟩=>by cases r<;>trivial)
lemma zj {Q K:O} {tM:J} (ht:0<=tM) {ωx:q4} (k:X (V×V)):∀(u:Z) (i:qy),u∈i.2->(∀ c∈k,K+i.2.card+k.length≤(ql Q ωx c).length)->(qt Q K tM ωx u k i).prob (λ r=>r.1=none) <=(k.length:Y)*E (H (-((K:J)*tM))):=by
 induction k with
 | nil=>intro _ _ _ _;simp[qt,q3.prob]
 | cons c k ih=>
  intro u i hu n;unfold qt;have f:=jp (Q:=Q) (K:=K) (ωx:=ωx) (cN:=c) ht hu (by have:=n c (Ak);simp only[AZ] at this;omega);let d:W O×qy->Prop:=λ r=>∃ v,r.1=some v/\some v∈r.2.2/\r.2.2.card≤ i.2.card+1;have o:(wc Q K tM ωx u c i).prob (λ r=>¬ d r) <=E (H (-((K:J)*tM))):=by
   rw[<- f];unfold wc q3.prob;set m:=qx (ql Q ωx c) i.2 K;set F:=w4 u m;refine Am λ b _=>?_;gcongr;dsimp only
   cases hg:m.filter (λ v=>if hv:s(u,some v)∈F then b ⟨s(u,some v),hv⟩ else false) with
   | nil=>simp[q3.prob,d]
   | cons v q=>have z:d (some v,(insert u i.1,insert (some v) i.2)):=⟨v,rfl,D2 _ _,Kq _ _⟩;simp[q3.prob,z]
  let l:W O×qy->q3 (W (X O)×qy):=λ⟨w,j⟩=>match w with
   | none=>q3.ret (none,j)
   | some v=>(qt Q K tM ωx (some v) k j).bind λ⟨res2,e⟩=>
    match res2 with
    | none=>q3.ret (none,e)
    | some q=>q3.ret (some (v::q),e)
  have g:∀ r,d r->(l r).prob (λ x:W (X O)×qy=>x.1=none) <=(k.length:Y)*E (H (-((K:J)*tM))):=by
   rintro⟨w,j⟩ ⟨v,rfl,hv_in,hcard1⟩;dsimp only[l] at hv_in hcard1 ⊢
   have h:((qt Q K tM ωx (some v) k j).bind λ⟨res2,e⟩=>match res2 with
    | none=>q3.ret (none,e)
    | some q=>q3.ret (some (v::q),e)).prob (λ x=>x.1=none)=
    (qt Q K tM ωx (some v) k j).prob (λ x=>x.1=none):=by
    have t:∀(p:q3 (W (X O)×qy)),
     (p.bind λ⟨res2,e⟩=>match res2 with
      | none=>q3.ret (none,e)
      | some q=>q3.ret (some (v::q),e)).prob (λ x=>x.1=none)=
     p.prob (λ x=>x.1=none):=by
     intro p;induction p with
     | ret a=>rcases a with⟨r2,e⟩;cases r2<;>simp[q3.bind,q3.prob]
     | query F' γ obs hobs next ihp=>simp only[q3.bind,q3.prob];exact Ac rfl λ b _=>by rw[ihp b]
    exact t _
   rw[h];refine ih (some v) j hv_in λ c' h2=>?_;have h1:=n c' (A7 _ h2);simp only[AZ] at h1;omega
  have h0:=q3.prob_bind_le (wc Q K tM ωx u c i) l (λ x:W (X O)×qy=>x.1=none) d g
  calc
   _<=(wc Q K tM ωx u c i).prob (λ r=>¬ d r)+(wc Q K tM ωx u c i).prob d*((k.length:Y)*E (H (-((K:J)*tM)))):=h0
   _<=E (H (-((K:J)*tM)))+1*((k.length:Y)*E (H (-((K:J)*tM)))):=by have y:=q3.prob_le_one (wc Q K tM ωx u c i) d;gcongr
   _ = ((c::k).length:Y)*E (H (-((K:J)*tM))):=by simp only[AZ,Hd,Kt,Bf];ring
lemma zo {Q K:O} {tM:J} (ht:0<=tM) {ωx:q4} {ωd:qu} (y:X (V×V)):
 ∀(u:Z) (st:qy),st.1⊆st.2->u∈st.2->u∉st.1->
  let l:=(qt Q K tM ωx u y st).eval ωd
  l.2.1⊆l.2.2/\st.1⊆l.2.1/\st.2⊆l.2.2/\
  l.2.2.card<=st.2.card+y.length/\
  (∀ d,l.1=some d->d.length=y.length/\d.Nodup/\(∀ v∈d,(some v:Z)∉st.2/\(some v:Z)∈l.2.2)/\(∀ i (hi1:i< d.length) (hi2:i< y.length),d[i]'hi1∈ql Q ωx (y[i]'hi2))/\qw ωd u d<=(y.length:J)*tM/\qe u d∈l.2.2/\qe u d∉l.2.1):=by
 induction y with
 | nil=>intro u st n f q;refine⟨n,Finset.Subset.refl _,Finset.Subset.refl _,by simp[qt,q3.eval],λ d hp=>?_⟩;injection hp with s;subst s;exact⟨rfl,H8,by simp,λ i hi1 _=>by simp at hi1,by simp[qw],f,q⟩
 | cons c y ih=>
  intro u st n f q;have a:=jq (Q:=Q) (K:=K) (tM:=tM) (ωx:=ωx) (u:=u) (cN:=c) (st:=st) (ωd:=ωd);dsimp only[qt];rw[q3.eBd];rcases hr1:(wc Q K tM ωx u c st).eval ωd with⟨o1,j⟩;rw[hr1] at a;dsimp only at a
  cases o1 with
  | none=>
   dsimp only[q3.eval];have o:j.1⊆j.2:=(by rw[a.1];exact AC.mpr ⟨a.2.1 f,n.trans a.2.1⟩);refine⟨o,by rw[a.1];exact AD _ _,a.2.1,
    a.2.2.1.trans (by simp),λ _ h=>by cases h⟩
  | some v=>
   dsimp only;rw[q3.eBd];obtain⟨t,b,h4,h5,g⟩:=a.2.2.2 v rfl;have o:j.1⊆j.2:=(by rw[a.1,g];exact AC.mpr ⟨Bh f,n.trans (AD _ _)⟩);have m:(some v:Z)∈j.2:=(by rw[g];exact D2 _ _);have r:(some v:Z)∉j.1:=(by rw[a.1];simp only[AL,not_or];exact⟨λ h=>b (h ▸ f),λ h=>b (n h)⟩);have e:=ih (some v) j o m r;rcases hr2:(qt Q K tM ωx (some v) y j).eval ωd with⟨o2,ha⟩;rw[hr2] at e;dsimp only at e
   cases o2 with
   | none=>
    dsimp only[q3.eval];refine⟨e.1,(by rw[a.1];exact AD _ _:st.1⊆j.1).trans e.2.1,
     a.2.1.trans e.2.2.1,by simp only[AZ];have:=a.2.2.1;have:=e.2.2.2.1;omega,
     λ _ h=>by cases h⟩
   | some vs=>
    dsimp only[q3.eval];obtain⟨z,h3,p,x,h6,h2,h0⟩:=e.2.2.2.2 vs rfl;refine⟨e.1,(by rw[a.1];exact AD _ _:st.1⊆j.1).trans e.2.1,
     a.2.1.trans e.2.2.1,by simp only[AZ];have:=a.2.2.1;have:=e.2.2.2.1;omega,
     λ d hp=>?_⟩
    injection hp with s;subst s;refine⟨by simp[z],GT.mpr ⟨λ h1=>(p v h1).1 m,h3⟩,
     λ w hw=>?_,λ i hi1 hi2=>?_,?_,by rwa[wO],by rwa[wO]⟩
    {rcases Fs.mp hw with rfl | hws;{exact⟨b,e.2.2.1 m⟩};{exact⟨λ h=>(p w hws).1 (a.2.1 h),(p w hws).2⟩}}
    .
     cases i with
     | zero=>simpa using t
     | succ k=>simpa using x k (by simp at hi1;omega) (by simp at hi2;omega)
    {simp only[qw,AZ,Hd,Kt];linarith}
def wm (Q m Ks:O) (tM:J) (ωx:q4) (u:Z) (c_ent:V×V) (st:qy):q3 (W (I m->O)×qy):=
 let c:=qx (ql Q ωx c_ent) st.2 (m*Ks)
 let F:=w4 u c
 let a:(↥F->J)->(↥F->Bool):=λ x e=>decide (0< x e/\x e<=tM)
 have g:∀ b:↥F->Bool,B (a ⁻¹' {b}):=λ b=>by
  have i:a ⁻¹' {b}=Ay.pi λ e:↥F=>if b e then FX 0 tM else (FX 0 tM)ᶜ:=by
   ext x
   simp only[Ao,AM,DY,DD,a]
   refine forall_congr' λ e=>?_
   cases hbe:b e<;>simp[Gx]
  rw[i]
  exact AH λ e=>by split_ifs<;>[exact Hr;exact measurableSet_Ioc.compl]
 q3.query F (↥F->Bool) a g λ b=>
  let f (k:I m):X O:=(c.drop (k.1*Ks)).take Ks
  let d (k:I m):X O:=(f k).filter λ v=>if hv:s(u,some v)∈F then b ⟨s(u,some v),hv⟩ else false
  if h:∀ k:I m,(d k)≠[] then
   let r:I m->O:=λ k=>(d k).head (h k)
   q3.ret (some r,(insert u st.1,st.2∪U.image (λ k:I m=>some (r k))))
  else q3.ret (none,(insert u st.1,st.2))
lemma jX {L W Q m Ks:O} (f:0< Q) {tM:J} {ωx:q4} {p:O×V} {u:Z} {c_ent:V×V} {st:qy} (g:c_ent∈qE L W Q p) (h:∃ w∈qb L W ωx p,u=some w):(wm Q m Ks tM ωx u c_ent st).IS (w5 L W ωx p):=by unfold wm;refine⟨λ e d=>?_,λ b=>by dsimp only;split_ifs<;>trivial⟩;rcases A5.mp d with⟨v,a,rfl⟩;rcases h with⟨w,c,rfl⟩;exact⟨v,qX f g (qW (Ag.mp a)).1,GN ⟨w,c,M1⟩⟩
lemma ja {Q m Ks:O} {tM:J} (ht:0<=tM) {ωx:q4} {u:Z} {c_ent:V×V} {st:qy} (y:u∈st.2) (hi:m*Ks+st.2.card<=(ql Q ωx c_ent).length):(wm Q m Ks tM ωx u c_ent st).prob (λ r=>r.1=none) <=(m:Y)*E (H (-((Ks:J)*tM))):=by
 unfold wm q3.prob;set f:=qx (ql Q ωx c_ent) st.2 (m*Ks);set F:=w4 u f;have hj:f.Nodup:=wY (wG Q ωx c_ent) st.2 (m*Ks);have z:f.length=m*Ks:=zV (wG Q ωx c_ent) st.2 (m*Ks) hi;have h6:∀ v∈f,(some v:Z)≠ u:=λ v c hp=>(qW c).2 (hp.symm ▸ y);let g:(↥F->J)->(↥F->Bool):=λ x e=>decide (0< x e/\x e<=tM);have hd:∀ b:↥F->Bool,B (g ⁻¹' {b}):=λ b=>by
  have hf:g ⁻¹' {b}=Ay.pi λ e:↥F=>if b e then FX 0 tM else (FX 0 tM)ᶜ:=(by ext x;simp only[Ao,AM,DY,DD,g];refine forall_congr' λ e=>?_;cases b e<;>simp[Gx]);rw[hf];exact AH λ e=>by split_ifs<;>[exact Hr;exact measurableSet_Ioc.compl]
 let a (k:I m):X O:=(f.drop (k.1*Ks)).take Ks;let BadB:F0 (↥F->Bool):=U.filter λ b=>∃ k:I m,(a k).filter (λ v=>if c:s(u,some v)∈F then b ⟨s(u,some v),c⟩ else false)=[];have o:(∑ b:↥F->Bool,(Ai λ _:↥F=>q9) (g ⁻¹' {b})*((if h:∀ k:I m,(a k).filter (λ v=>if c:s(u,some v)∈F then b ⟨s(u,some v),c⟩ else false)≠[] then q3.ret (some (λ k=>((a k).filter (λ v=>if c:s(u,some v)∈F then b ⟨s(u,some v),c⟩ else false)).head (h k)),(insert u st.1,st.2∪U.image (λ k:I m=>some (((a k).filter (λ v=>if c:s(u,some v)∈F then b ⟨s(u,some v),c⟩ else false)).head (h k))))) else q3.ret (none,(insert u st.1,st.2))).prob (λ r=>r.1=none)))=(Ai λ _:↥F=>q9) (⋃ b∈BadB,g ⁻¹' {b}):=(by rw[Bc (λ hu _ hw _ hq=>Ah.mpr λ x n h2=>hq (n.symm.trans h2)) (λ b _=>hd b)];dsimp only[BadB];rw[Gj];refine Ac rfl λ b _=>?_;by_cases hall:∀ k:I m,(a k).filter (λ v=>if c:s(u,some v)∈F then b ⟨s(u,some v),c⟩ else false)≠[];{have hg:¬ ∃ k:I m,(a k).filter (λ v=>if c:s(u,some v)∈F then b ⟨s(u,some v),c⟩ else false)=[]:=(by push Not;exact hall);rw[FK hall,F6 hg];simp[q3.prob]};{have hl:∃ k:I m,(a k).filter (λ v=>if c:s(u,some v)∈F then b ⟨s(u,some v),c⟩ else false)=[]:=(by push Not at hall;exact hall);rw[HI hall,Fl hl];simp[q3.prob]});rw[o];have h3:(⋃ b∈BadB,g ⁻¹' {b}) ⊆ ⋃ k:I m,{x:↥F->J | ∀ v∈a k,∀ c:s(u,some v)∈F,¬ (0< x ⟨s(u,some v),c⟩/\x ⟨s(u,some v),c⟩≤ tM)}:=(by intro x hx;rcases Gi.mp hx with⟨b,hb,hm⟩;have hbx':g x=b:=hm;rcases (C.mp hb).2 with⟨k,hk⟩;refine AB.mpr ⟨k,λ v c ha=>?_⟩;rw[M4] at hk;have n:=hk v c;simp only[ha,↓reduceDIte,<- hbx',g,DB] at n;exact n);refine (Dv h3).trans ((Km _).trans ?_);rw[tsum_fintype];have h7:∀ k:I m,
  (Ai λ _:↥F=>q9)
   {x:↥F->J | ∀ v∈a k,∀ c:s(u,some v)∈F,¬ (0< x ⟨s(u,some v),c⟩/\x ⟨s(u,some v),c⟩≤ tM)} ≤
  E (H (-((Ks:J)*tM))):=by
  intro k;have d:∀ v∈a k,v∈f:=λ v c=>KL (Hw c);have h8:(a k).Nodup:=hj.drop.take;have h4:(a k).length=Ks:=(by simp only[a,Lc,Ld,z];have hn:k.1+1<=m:=k.isLt;have:(k.1+1)*Ks<=m*Ks:=Dn Ks hn;rw[H3,Bf] at this;omega);let i:F0 (Dp Z):=w4 u (a k);have p:i⊆F:=Finset.image_subset_image (λ v c=>Ag.mpr (d v (Ag.mp c)));have j:i.card=Ks:=(by rw[jo h8 (λ v c=>h6 v (d v c)),h4]);have q:{x:↥F->J | ∀ v∈a k,∀ c:s(u,some v)∈F,¬ (0< x ⟨s(u,some v),c⟩/\x ⟨s(u,some v),c⟩≤ tM)}=Ay.pi (λ e:↥F=>if e.1∈i then (FX 0 tM)ᶜ else Ay):=(by ext x;simp only[A3,DD];constructor;{intro h e;split_ifs with he;{rcases A5.mp he with⟨v,c,w⟩;have n:=h v (Ag.mp c) (w ▸ e.2);have t:(⟨s(u,some v),w ▸ e.2⟩:↥F)=e:=AN w;rw[t] at n;simpa[Gx] using n};{trivial}};{intro h v c ha;have h9:s(u,some v)∈i:=A5.mpr ⟨v,Ag.mpr c,rfl⟩;have n:=h ⟨s(u,some v),ha⟩;simp only[h9,↓reduceIte,Gq,Gx] at n;exact n});rw[q,Fo];have hh:q9 (FX 0 tM)ᶜ=E (H (-tM)):=by
   have h5:(FX 0 tM)ᶜ=Hu 0∪GB tM:=(by ext r;simp only[Gq,Gx,not_and_or,Ng,NJ,Kb,Hy,K6]);rw[h5,measure_union (Ah.mpr λ r n h2=>by
    simp only[Hy,K6] at n h2;linarith) Hq]
   have h0:q9 (Hu 0)=0:=(by simpa using zf FB);rw[h0,Gt,zr ht]
  have l:(∏ e:↥F,q9 (if e.1∈i then (FX 0 tM)ᶜ else Ay))=(E (H (-tM)))^i.card:=by
   have ho:∀ e:↥F,q9 (if e.1∈i then (FX 0 tM)ᶜ else Ay)=if e.1∈i then E (H (-tM)) else 1:=λ e=>by
    split_ifs<;>[exact hh;exact BH]
   simp_rw[ho,Li,Kp,Bb,D9];congr 1;refine Fg (λ e _=>e.1) (λ e he=>(C.mp he).2) (λ _ _ _ _ h=>AN h) (λ e he=>⟨⟨e,p he⟩,C.mpr ⟨T _,he⟩,rfl⟩)
  rw[l,j,<- Bo (Ap _).le,<- D7];exact le_of_eq (by congr 2;ring)
 refine (Am λ k _=>h7 k).trans ?_;simp[BM]
lemma jx {Q m Ks:O} {tM:J} {ωx:q4} {u:Z} {c_ent:V×V}
 {st:qy} {ωd:qu} (p:st.1⊆st.2) (e:u∈st.2):
 let c:=(wm Q m Ks tM ωx u c_ent st).eval ωd
 c.2.1=insert u st.1/\c.2.1⊆c.2.2/\st.2⊆c.2.2/\
 c.2.2.card<=st.2.card+m/\
 (∀ r,c.1=some r->A6 r/\∀ k:I m,r k∈ql Q ωx c_ent/\(some (r k):Z)∉st.2/\(some (r k):Z)∈c.2.2/\(some (r k):Z)∉c.2.1/\0<ωd s(u,some (r k))/\ωd s(u,some (r k))<=tM):=by
 dsimp only[wm,q3.eval];set a:=qx (ql Q ωx c_ent) st.2 (m*Ks);set F:=w4 u a;have h4:a.Nodup:=wY (wG Q ωx c_ent) st.2 (m*Ks);split_ifs with v
 .
  dsimp only[q3.eval];set r:I m->O:=λ k=>(((a.drop (k.1*Ks)).take Ks).filter _).head (v k);have b:∀ k:I m,r k∈(a.drop (k.1*Ks)).take Ks/\(if hv:s(u,some (r k))∈F then decide (0<ωd s(u,some (r k))/\ωd s(u,some (r k))<=tM) else false)=true:=λ k=>AS.mp (Nn (v k));have d:∀ k:I m,r k∈a:=λ k=>KL (Hw (b k).1);have q:A6 r:=(by intro g l h8;have t:∀ k:I m,∃ i,∃(hi:i< a.length),k.1*Ks≤ i/\i<(k.1+1)*Ks/\a[i]'hi=r k:=(by intro k;rcases DT (b k).1 with⟨j,hj,w⟩;have f:j< min Ks (a.length-k.1*Ks):=(by simpa[Lc,Ld] using hj);have hc:j< Ks:=AV f (Nat.min_le_left _ _);have h5:k.1*Ks+j< a.length:=(by have:=AV f (Nat.min_le_right _ _);omega);refine⟨k.1*Ks+j,h5,by omega,by rw[H3,Bf];omega,?_⟩;rw[MP,MR] at w;exact w);rcases t g with⟨x,h9,hf,hg,h1⟩;rcases t l with⟨y,ha,hh,hk,h2⟩;have h6:x=y:=Ls.mp ((List.nodup_iff_injective_get.mp h4) (by simpa[KS] using h1.trans (h8.trans h2.symm):a.get ⟨x,h9⟩=a.get ⟨y,ha⟩));have z:g.1=l.1:=(by by_contra hne;rcases GI hne with hd | hgt;{have:(g.1+1)*Ks<=l.1*Ks:=Dn Ks (by omega);omega};{have:(l.1+1)*Ks<=g.1*Ks:=Dn Ks (by omega);omega});exact DZ z);have n:(st.2∪U.image (λ k:I m=>(some (r k):Z))).card<=st.2.card+m:=by
   calc
    _<=st.2.card+(U.image (λ k:I m=>(some (r k):Z))).card:=KE _ _
    _<=st.2.card+(U:F0 (I m)).card:=HM KF st.2.card
    _ = st.2.card+m:=by simp
  refine⟨rfl,AC.mpr ⟨B1 _ e,p.trans B3⟩,B3,n,λ r' hb=>?_⟩;injection hb with h0;subst h0;refine⟨q,λ k=>?_⟩;have hm:=qW (d k);have h7:s(u,some (r k))∈F:=A5.mpr ⟨r k,Ag.mpr (d k),rfl⟩;have o:=(b k).2;simp only[h7,↓reduceDIte,DB] at o;refine⟨hm.1,hm.2,D1 _ (A5.mpr ⟨k,T k,rfl⟩),?_,o.1,o.2⟩;simp only[AL,not_or];exact⟨λ h=>hm.2 (h ▸ e),λ h=>hm.2 (p h)⟩
 {dsimp only[q3.eval];refine⟨rfl,AC.mpr ⟨e,p⟩,Finset.Subset.refl _,N4 _ _,λ _ h=>by cases h⟩}
def q7 (St:Type):O->Type
 | 0=>Z×(V×V)
 | d+1=>Z×(V×V)×(St->X (q7 St d))
abbrev q7.leaf {St:Type} (v:Z) (c:V×V):q7 St 0:=(v,c)
abbrev q7.node {St:Type} {d:O} (v:Z) (c:V×V) (a:St->X (q7 St d)):q7 St (d+1):=(v,c,a)
def q7.cast {St:Type} {a b:O} (h:a=b) (T:q7 St a):q7 St b:=h ▸ T
@[simp] lemma q7.cRf {St:Type} {a:O} (T:q7 St a):q7.cast rfl T=T:=rfl
@[simp] lemma q7.cCs {St:Type} {a b c:O} (h1:a=b) (h2:b=c) (T:q7 St a):q7.cast h2 (q7.cast h1 T)=q7.cast (h1.trans h2) T:=by subst h1;subst h2;rfl
def q7.tST {St:Type}:{d:O}->q7 St d->sT St d
 | 0,_=>PUnit.unit
 | _+1,(_,_,ch)=>λ e=>(ch e).map q7.tST
lemma q7.tSC {St:Type} {a b:O} (h:a=b) (T:q7 St a):(q7.cast h T).tST=sT.cast h T.tST:=by subst h;rfl
def q7.rVt {St:Type}:{d:O}->q7 St d->Z
 | 0,(v,_)=>v
 | _+1,(v,_,_)=>v
lemma q7.rVc {St:Type} {a b:O} (h:a=b) (T:q7 St a):(q7.cast h T).rVt=T.rVt:=by subst h;rfl
def q7.rCl {St:Type}:{d:O}->q7 St d->V×V
 | 0,(_,c)=>c
 | _+1,(_,c,_)=>c
lemma q7.rKc {St:Type} {a b:O} (h:a=b) (T:q7 St a):(q7.cast h T).rCl=T.rCl:=by subst h;rfl
def q7.Vl {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) (L W:O) (f:A) (b:q4) (a:qu) (p:O×V):{d:O}->q7 (q0 Q Mc hQ hM).St d->F Z->F Z->F Z->Prop
 | 0,(v,c),anc,expFinal,usedFinal=>v∈usedFinal/\v∉expFinal/\c∈qc L W Q
 | d+1,(v,c,ch),anc,expFinal,usedFinal=>
  c∈qc L W Q/\
  ∀ e:(q0 Q Mc hQ hM).St,∀ t∈ch e,∃ w:O,t.rVt=some w/\t.rCl=q5 c e.1.1/\(some w:Z)∉anc/\(some w:Z)∈usedFinal/\w∈ql Q b (q5 (qn L W Q p) (q5 c e.1.1))/\0< a s(v,some w)/\a s(v,some w)<=(q0 Q Mc hQ hM).dc e/(R*(f:J))/\t.Vl hQ hM L W f b a p (insert (some w) anc) expFinal usedFinal
lemma q7.Vl.cast_iff {Q Mc:O} (f:10<=Q) (g:10<=Mc) {L W:O} {i:A} {ωx:q4} {ωd:qu} {p:O×V} {a b:O} (h:a=b) {T:q7 (q0 Q Mc f g).St a} {e d c:F Z}:(q7.cast h T).Vl f g L W i ωx ωd p e d c ↔ T.Vl f g L W i ωx ωd p e d c:=by subst h;rfl
lemma q7.Vl.rootCell_mem {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) {L W:O} {c:A} {a:q4} {b:qu} {p:O×V}:∀ {d:O} {T:q7 (q0 Q Mc hQ hM).St d} {anc expFinal usedFinal:F Z},T.Vl hQ hM L W c a b p anc expFinal usedFinal->T.rCl∈qc L W Q
 | 0,(_,_),_,_,_,h=>h.2.2
 | _+1,(_,_,_),_,_,_,h=>h.1
lemma q7.Vl.mono_anc {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) {L W:O} {n:A} {i:q4} {j:qu} {p:O×V}:∀ {d:O} {T:q7 (q0 Q Mc hQ hM).St d} {anc₁ anc₂ exp₁ exp₂ used₁ used₂:F Z},anc₁⊆anc₂->used₁⊆used₂->(∀ v,v∉exp₁->v∈used₁->v∉exp₂)->T.Vl hQ hM L W n i j p anc₂ exp₁ used₁->T.Vl hQ hM L W n i j p anc₁ exp₂ used₂
 | 0,(v,_),_,_,_,_,_,_,_,hu,hexp,h=>⟨hu h.1,hexp v h.2.1 h.1,h.2.2⟩
 | d+1,(_,_,_),anc₁,anc₂,exp₁,exp₂,used₁,used₂,hanc,hu,hexp,h=>
  ⟨h.1,λ e t o=>by
   rcases h.2 e t o with⟨w,k,l,b,m,a,c,f,g⟩
   exact⟨w,k,l,λ q=>b (hanc q),hu m,a,c,f,g.mono_anc hQ hM (Finset.insert_subset_insert _ hanc) hu hexp⟩⟩
def qm {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) {d:O} (recStep:O->Z->V×V->qy->q3 (W (q7 (q0 Q Mc hQ hM).St d)×qy)) (cN:V×V):O->X O->qy->q3 (W (X (q7 (q0 Q Mc hQ hM).St d))×qy)
 | _,[],st=>q3.ret (some [],st)
 | bg,v::vs,st=>
  (recStep bg (some v) cN st).bind λ⟨res,st1⟩=>match res with
   | none=>q3.ret (none,st1)
   | some t=>
    (qm hQ hM recStep cN (bg-qq d t.tST) vs st1).bind λ⟨res2,st2⟩=>match res2 with
     | none=>q3.ret (none,st2)
     | some a=>q3.ret (some (t::a),st2)
def qG {Q Mc:O} (g:10<=Q) (h:10<=Mc) {d:O} (b:O->Z->V×V->qy->q3 (W (q7 (q0 Q Mc g h).St d)×qy)) (c:V×V) (a:(q0 Q Mc g h).St->X O):O->X (q0 Q Mc g h).St->qy->q3 (W ((q0 Q Mc g h).St->X (q7 (q0 Q Mc g h).St d))×qy)
 | _,[],st=>q3.ret (some (λ _=>[]),st)
 | bg,e::es,st=>
  (qm g h b (q5 c e.1.1) bg (a e) st).bind λ⟨res,st1⟩=>match res with
   | none=>q3.ret (none,st1)
   | some i=>
    let f:=(i.map (λ t=>qq d t.tST)).sum
    (qG g h b c a (bg-f) es st1).bind λ⟨res2,st2⟩=>match res2 with
     | none=>q3.ret (none,st2)
     | some k=>q3.ret (some (λ j=>if j=e then i else k j),st2)
def qD {Q Mc:O} (q:10<=Q) (r:10<=Mc) (L W:O) (n:A) (o:0< n) (ωx:q4) (p:O×V):(d:O)->O->Z->V×V->qy->q3 (W0 (q7 (q0 Q Mc q r).St d)×qy)
 | 0,_,u,c_rel,st=>q3.ret (some (.leaf u c_rel),st)
 | d+1,bg,u,c_rel,st=>
  let S:=q0 Q Mc q r
  let c:F0 ↥(qi Q):=U.filter λ z=>q5 c_rel z.1∈qc L W Q
  let h:↥(qi Q)->X O:=λ z=>qx (ql Q ωx (q5 (qn L W Q p) (q5 c_rel z.1))) st.2 (qh Q n)
  let F:F0 (Dp Z):=c.biUnion λ z=>w4 u (h z)
  let g:(↥F->J)->(↥F->W0 (I Mc)):=λ x e=>qk Mc n (x e)
  have l:∀ b:↥F->W0 (I Mc),B (g ⁻¹' {b}):=λ b=>by
   have m:g ⁻¹' {b}=Ay.pi λ e:↥F=>qk Mc n ⁻¹' {b e}:=(by ext x;simp[g,DY])
   rw[m]
   exact AH λ e=>wn (by omega) o (b e)
  q3.query F (↥F->W0 (I Mc)) g l λ b=>
   let a:S.St->X O:=λ⟨z,j⟩=>if z∈c then (h z).filter λ v=>if hv:s(u,some v)∈F then b ⟨s(u,some v),hv⟩=some j else false
    else []
   let i:O:=∑ e:S.St,(a e).length
   if bg< i then q3.ret (none,(insert u st.1,st.2))
   else
    let f:F0 Z:=(U:F0 S.St).biUnion λ e=>(a e).toFinset.image some
    let t:qy:=(insert u st.1,st.2∪f)
    let k:X S.St:=(U:F0 S.St).toList
    (qG q r (qD q r L W n o ωx p d) c_rel a (bg-i) k t).bind
     λ⟨res,st2⟩=>match res with
      | none=>q3.ret (none,st2)
      | some w=>q3.ret (some (.node u c_rel w),st2)
def ew {Q Mc:O} (e:10<=Q) (f:10<=Mc) (d bg:O) (u:Z) (b:V×V) (st:qy) (c:W (q7 (q0 Q Mc e f).St d)) (a:qy):Prop:=a.1⊆a.2/\st.1⊆a.1/\st.2⊆a.2/\(∀ v∈st.2,v≠ u->v∉st.1->v∉a.1)/\a.2.card<=st.2.card+bg/\(∀ T_v,c=some T_v->T_v.rVt=u/\T_v.rCl=b/\a.2.card<=st.2.card+qq d T_v.tST)
lemma zA {a:Type*} [Dx a] (s:F Z) (f:a->X O):(s∪(U:F a).biUnion λ e=>(f e).toFinset.image some).card <=s.card+∑ e:a,(f e).length:=by
 calc
  _<=s.card+((U:F a).biUnion λ e=>(f e).toFinset.image some).card:=KE _ _
  _≤ s.card+∑ e:a,((f e).toFinset.image some).card:=HM Finset.card_biUnion_le _
  _≤ s.card+∑ e:a,(f e).length:=by refine HM (Am λ e _=>?_) _;exact KF.trans (List.toFinset_card_le _)
def zw {Q Mc:O} (e:10<=Q) (f:10<=Mc) (L W:O) {h:A} (i:0< h) {ωx:q4} (j:CX ωx) (p:O×V) (d:O) (a:O->Z->V×V->qy->q3 (W0 (q7 (q0 Q Mc e f).St d)×qy)):Prop:=
 ∀(c:O) (u:Z) (c_rel:V×V) (st:qy),st.1⊆st.2->u∈st.2->u∉st.1->c_rel∈qc L W Q->(∃ w∈qb L W ωx p,u=some w)->(∀ avoid,qN st.1 avoid->qs (ew e f d c u c_rel st) avoid (a c u c_rel st))/\(a c u c_rel st).IS (w5 L W ωx p)/\
  (∀ g:qu,
   let b:=(a c u c_rel st).eval g
   ∀ T_v,b.1=some T_v->T_v.Vl e f L W h ωx g p st.2 b.2.1 b.2.2)/\
  (∀(Kn:O),PF L W Q Kn ωx p->qh Q h+st.2.card+c≤ Kn->∀(T:sT (q0 Q Mc e f).St d),wp e f (qc L W Q) d c_rel T->qq d T<=c->(a c u c_rel st).prob (λ r=>r.1.map q7.tST=some T)=qM e f (qc L W Q) h d c_rel T)
def u3 {Q Mc:O} (e:10<=Q) (f:10<=Mc) (d:O) (cN:V×V) (vs:X O) (B:O) (b:qy) (c:W (X (q7 (q0 Q Mc e f).St d))) (a:qy):Prop:=a.1⊆a.2/\b.1⊆a.1/\b.2⊆a.2/\(∀ x∈b.2,(∀ v∈vs,x≠ some v)->x∉b.1->x∉a.1)/\a.2.card<=b.2.card+B/\(∀ ts,c=some ts->ts.length=vs.length/\(∀ i (hi1:i< ts.length) (hi2:i< vs.length),(ts[i]'hi1).rVt=some (vs[i]'hi2)/\(ts[i]'hi1).rCl=cN)/\a.2.card<=b.2.card+(ts.map λ t=>qq d t.tST).sum)
lemma eK {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) {L W:O} {ρ:A} (k9:0<ρ) {ωx:q4} (ka:CX ωx) {p:O×V} {d:O} {b:O->Z->V×V->qy->q3 (W0 (q7 (q0 Q Mc hQ hM).St d)×qy)} (kb:zw hQ hM L W k9 ka p d b):∀(cN:V×V) (he:cN∈qc L W Q) (vs:X O) (hN:vs.Nodup) (B:O) (g:qy),g.1⊆g.2->(∀ v∈vs,(some v:Z)∈g.2/\(some v:Z)∉g.1/\v∈qb L W ωx p)->(∀ z,qN g.1 z->qs (u3 hQ hM d cN vs B g) z (qm hQ hM b cN B vs g))/\(qm hQ hM b cN B vs g).IS (w5 L W ωx p)/\(∀ s ts,(qm hQ hM b cN B vs g).eval s=(some ts,((qm hQ hM b cN B vs g).eval s).2)->∀ t∈ts,t.Vl hQ hM L W ρ ωx s p g.2 ((qm hQ hM b cN B vs g).eval s).2.1 ((qm hQ hM b cN B vs g).eval s).2.2)/\(∀(Kn:O),PF L W Q Kn ωx p->qh Q ρ+g.2.card+B≤ Kn->∀(n:X (sT (q0 Q Mc hQ hM).St d)),n.length=vs.length->(∀ t∈n,wp hQ hM (qc L W Q) d cN t)->(n.map (qq d)).sum<=B->(qm hQ hM b cN B vs g).prob (λ r=>r.1.map (LA q7.tST)=some n)=n.foldr (λ t hq=>qM hQ hM (qc L W Q) ρ d cN t*hq) 1):=by
 let S:=q0 Q Mc hQ hM;let hB:=qc L W Q;intro cN he vs
 induction vs with
 | nil=>
  intro _ B g hh _;refine⟨λ z hF=>⟨⟨hh,Finset.Subset.refl _,Finset.Subset.refl _,λ _ _ _ h=>h,by omega,λ ts h2=>by injection h2 with h;subst h;simp⟩,hF⟩,
   trivial,?_,?_⟩
  {intro s ts h2 t ht;dsimp only[qm,q3.eval] at h2;have hL:ts=[]:=(by have:=(DW.inj h2).1;exact (AP.inj this).symm);subst hL;cases ht}
  .
   intro _ _ _ n hf _ _
   cases n with
   | nil=>simp[qm,q3.prob]
   | cons _ _=>simp at hf
 | cons v vs hg=>
  intro hN B g hh u;have hnd':=GT.mp hN;have hC:=u v (Ak);have h8:=kb B (some v) cN g hh hC.1 hC.2.1 he ⟨v,hC.2.2,rfl⟩;have hZ:∀ z,qN g.1 z->qs (u3 hQ hM d cN (v::vs) B g) z (qm hQ hM b cN B (v::vs) g):=by
   intro z hF;unfold qm;refine qs.bind (h8.1 z hF) λ hi o k2 a hz=>?_
   cases hi with
   | none=>exact⟨⟨a.1,a.2.1,a.2.2.1,λ x hx q h0=>a.2.2.2.1 x hx (q v (Ak)) h0,a.2.2.2.2.1,λ _ h=>by cases h⟩,hz⟩
   | some t=>
    have y:=a.2.2.2.2.2 t rfl;have h5:∀ w∈vs,(some w:Z)∈o.2/\(some w:Z)∉o.1/\w∈qb L W ωx p:=(by intro w hw;have l:=u w (A7 _ hw);have q:(some w:Z)≠ some v:=λ h=>hnd'.1 (AP.inj h ▸ hw);exact⟨a.2.2.1 l.1,a.2.2.2.1 _ l.1 q l.2.1,l.2.2⟩);have j:=hg hnd'.2 (B-qq d t.tST) o a.1 h5;refine qs.bind (j.1 k2 hz) λ hX hn kf f hA=>?_
    cases hX with
    | none=>refine⟨⟨f.1,a.2.1.trans f.2.1,a.2.2.1.trans f.2.2.1,λ x hx q h0=>f.2.2.2.1 x (a.2.2.1 hx) (λ w hw=>q w (A7 _ hw)) (a.2.2.2.1 x hx (q v (Ak)) h0),?_,λ _ h=>by cases h⟩,hA⟩;have:=a.2.2.2.2.1;have:=y.2.2;have:=f.2.2.2.2.1;omega
    | some ts=>
     have h6:=f.2.2.2.2.2 ts rfl;refine⟨⟨f.1,a.2.1.trans f.2.1,a.2.2.1.trans f.2.2.1,λ x hx q h0=>f.2.2.2.1 x (a.2.2.1 hx) (λ w hw=>q w (A7 _ hw)) (a.2.2.2.1 x hx (q v (Ak)) h0),by have:=a.2.2.2.2.1;have:=y.2.2;have:=f.2.2.2.2.1;omega,λ kg hY=>?_⟩,hA⟩;injection hY with h;subst h;refine⟨by simp[h6.1],λ i k3 k4=>?_,by simp only[Hp,KT];have:=y.2.2;have:=h6.2.2;omega⟩
     cases i with
     | zero=>exact⟨y.1,y.2.1⟩
     | succ k=>exact h6.2.1 k (by simp at k3;omega) (by simp at k4;omega)
  have hs:(qm hQ hM b cN B (v::vs) g).IS (w5 L W ωx p):=by
   unfold qm;refine qs.iSB (h8.1 ∅ (by simp[qN])) h8.2.1 λ hi o a=>?_
   cases hi with
   | none=>trivial
   | some t=>have h5:∀ w∈vs,(some w:Z)∈o.2/\(some w:Z)∉o.1/\w∈qb L W ωx p:=(by intro w hw;have l:=u w (A7 _ hw);have q:(some w:Z)≠ some v:=λ h=>hnd'.1 (AP.inj h ▸ hw);exact⟨a.2.2.1 l.1,a.2.2.2.1 _ l.1 q l.2.1,l.2.2⟩);exact q3.IS.bind (hg hnd'.2 _ o a.1 h5).2.1 (λ⟨r,_⟩=>by cases r<;>trivial)
  have hO:∀ s ts,(qm hQ hM b cN B (v::vs) g).eval s=(some ts,((qm hQ hM b cN B (v::vs) g).eval s).2)->∀ t∈ts,t.Vl hQ hM L W ρ ωx s p g.2 ((qm hQ hM b cN B (v::vs) g).eval s).2.1 ((qm hQ hM b cN B (v::vs) g).eval s).2.2:=by
   intro s ts h2;have a:=(h8.1 ∅ (by simp[qN])).ePt s;dsimp only[qm] at h2 ⊢
   rw[q3.eBd] at h2 ⊢
   rcases hr1:(b B (some v) cN g).eval s with⟨o1,o⟩;simp only[hr1] at a h2 ⊢
   cases o1 with
   | none=>simp[q3.eval] at h2
   | some t1=>
    have hd:=h8.2.2.1 s t1 (by rw[hr1]);rw[hr1] at hd;have h5:∀ w∈vs,(some w:Z)∈o.2/\(some w:Z)∉o.1/\w∈qb L W ωx p:=(by intro w hw;have l:=u w (A7 _ hw);have q:(some w:Z)≠ some v:=λ h=>hnd'.1 (AP.inj h ▸ hw);exact⟨a.2.2.1 l.1,a.2.2.2.1 _ l.1 q l.2.1,l.2.2⟩);have j:=hg hnd'.2 (B-qq d t1.tST) o a.1 h5;have f:=(j.1 ∅ (by simp[qN])).ePt s;dsimp only at h2 ⊢
    rw[q3.eBd] at h2 ⊢
    rcases hr2:(qm hQ hM b cN (B-qq d t1.tST) vs o).eval s with⟨o2,hn⟩;simp only[hr2] at f h2 ⊢
    cases o2 with
    | none=>simp[q3.eval] at h2
    | some hl=>
     dsimp only[q3.eval] at h2 ⊢
     have hu:ts=t1::hl:=(by simpa using (DW.inj h2).1.symm);subst hu;intro t ht;rcases Fs.mp ht with rfl | ht2
     .
      have hP:∀ {m:O} (T:q7 S.St m) (anc:F Z),g.2⊆anc->(∀ w∈vs,T.rVt≠ some w)->T.Vl hQ hM L W ρ ωx s p anc o.1 o.2->T.Vl hQ hM L W ρ ωx s p anc hn.1 hn.2:=by
       intro m;induction m with
       | zero=>rintro⟨vl,cl⟩ anc _ q hv;exact⟨f.2.2.1 hv.1,f.2.2.2.1 vl hv.1 q hv.2.1,hv.2.2⟩
       | succ m ihm=>rintro⟨vn,cn,ch⟩ anc hanc _ hv;refine⟨hv.1,λ e tc k6=>?_⟩;rcases hv.2 e tc k6 with⟨w,hU,k0,h0,k1,hG,hV,hW,hH⟩;have hD:∀ w'∈vs,tc.rVt≠ some w':=λ w' k8 hJ=>h0 (hanc (by rw[<- hU,hJ];exact (u w' (A7 _ k8)).1));exact⟨w,hU,k0,h0,f.2.2.1 k1,hG,hV,hW,ihm tc (insert (some w) anc) (hanc.trans (AD _ _)) hD hH⟩
      exact hP t g.2 (Finset.Subset.refl _) (λ w hw hJ=>hnd'.1 (AP.inj (hJ.symm.trans (a.2.2.2.2.2 t rfl).1) ▸ hw)) hd
     {have ha:=j.2.2.1 s hl (by rw[hr2]) t ht2;rw[hr2] at ha;exact ha.mono_anc hQ hM a.2.2.1 (Finset.Subset.refl _) (λ _ h _=>h)}
  have hE:∀(Kn:O),PF L W Q Kn ωx p->qh Q ρ+g.2.card+B≤ Kn->∀(n:X (sT S.St d)),n.length=(v::vs).length->(∀ t∈n,wp hQ hM hB d cN t)->(n.map (qq d)).sum<=B->(qm hQ hM b cN B (v::vs) g).prob (λ r=>r.1.map (LA q7.tST)=some n)=n.foldr (λ t hq=>qM hQ hM hB ρ d cN t*hq) 1:=by
   intro Kn hfull hK n hf hin_box hsum_le
   cases n with
   | nil=>simp at hf
   | cons hp h9=>
    simp only[AZ,Nat.succ.injEq,Hp,KT,Dm] at hf hsum_le ⊢
    unfold qm;rw[qs.pBE (h8.1 ∅ (by simp[qN])) _
     (λ r=>r.1.map q7.tST=some hp) _
     (c:=h9.foldr (λ t hq=>qM hQ hM hB ρ d cN t*hq) 1)]
    {rw[h8.2.2.2 Kn hfull hK hp (hin_box hp (Ak)) (by omega)]}
    .
     intro hi o a hj
     cases hi with
     | none=>simp at hj
     | some t1=>
      have hc:t1.tST=hp:=(by simpa using hj);have hk:=(a.2.2.2.2.2 t1 rfl).2.2;have h5:∀ w∈vs,(some w:Z)∈o.2/\(some w:Z)∉o.1/\w∈qb L W ωx p:=(by intro w hw;have l:=u w (A7 _ hw);have q:(some w:Z)≠ some v:=λ h=>hnd'.1 (AP.inj h ▸ hw);exact⟨a.2.2.1 l.1,a.2.2.2.1 _ l.1 q l.2.1,l.2.2⟩);have j:=hg hnd'.2 (B-qq d t1.tST) o a.1 h5;rw[qs.pBE (j.1 ∅ (by simp[qN])) _
       (λ r=>r.1.map (LA q7.tST)=some h9) _ (c:=1)]
      .
       rw[Bb,j.2.2.2 Kn hfull (by rw[hc] at hk ⊢;omega) h9 hf
        (λ t ht=>hin_box t (A7 _ ht)) (by rw[hc];omega)]
      .
       intro r2 hn _ hy
       cases r2 with
       | none=>simp at hy
       | some hl=>have hR:hl.map q7.tST=h9:=(by simpa using hy);simp[q3.prob,hc,hR]
      .
       intro r2 hn _ hy
       cases r2 with
       | none=>simp[q3.prob]
       | some hl=>have q:hl.map q7.tST≠ h9:=(by simpa using hy);simp[q3.prob,q]
    .
     intro hi o a h0
     cases hi with
     | none=>simp[q3.prob]
     | some t1=>have q:t1.tST≠ hp:=(by simpa using h0);have h5:∀ w∈vs,(some w:Z)∈o.2/\(some w:Z)∉o.1/\w∈qb L W ωx p:=(by intro w hw;have l:=u w (A7 _ hw);have hne':(some w:Z)≠ some v:=λ h=>hnd'.1 (AP.inj h ▸ hw);exact⟨a.2.2.1 l.1,a.2.2.2.1 _ l.1 hne' l.2.1,l.2.2⟩);have j:=hg hnd'.2 (B-qq d t1.tST) o a.1 h5;rw[q3.pBE _ _ _ (c:=0) (λ⟨r2,_⟩=>by cases r2<;>simp[q3.prob,q])]
  exact⟨hZ,hs,hO,hE⟩
def ub {Q Mc:O} (g:10<=Q) (h:10<=Mc) (d:O) (f:V×V) (a:(q0 Q Mc g h).St->X O) (j:X (q0 Q Mc g h).St) (B:O) (c:qy) (k:W ((q0 Q Mc g h).St->X (q7 (q0 Q Mc g h).St d))) (b:qy):Prop:=b.1⊆b.2/\c.1⊆b.1/\c.2⊆b.2/\(∀ x∈c.2,(∀ e∈j,∀ v∈a e,x≠ some v)->x∉c.1->x∉b.1)/\b.2.card<=c.2.card+B/\(∀ ch,k=some ch->(∀ e∉j,ch e=[])/\(∀ e∈j,(ch e).length=(a e).length/\∀ i (hi1:i<(ch e).length) (hi2:i<(a e).length),((ch e)[i]'hi1).rVt=some ((a e)[i]'hi2)/\((ch e)[i]'hi1).rCl=q5 f e.1.1)/\b.2.card≤ c.2.card+∑ e∈j.toFinset,((ch e).map λ t=>qq d t.tST).sum)
lemma wX {Q Mc:O} (z:10<=Q) (hM:10<=Mc) {L W:O} {ρ:A} (kr:0<ρ) {ωx:q4} (ks:CX ωx) {p:O×V} {d:O} {f:O->Z->V×V->qy->q3 (W0 (q7 (q0 Q Mc z hM).St d)×qy)} (kE:zw z hM L W kr ks p d f) (b:V×V):∀(a:(q0 Q Mc z hM).St->X O) (s:X (q0 Q Mc z hM).St) (hD:s.Nodup) (hb:∀ hI∈s,∀ hJ∈s,hI≠ hJ->∀ v,v∈a hI->v∉a hJ) (hA:∀ e∈s,(a e).Nodup) (hl:∀ e∈s,a e≠[]->q5 b e.1.1∈qc L W Q) (B:O) (g:qy),g.1⊆g.2->(∀ e∈s,∀ v∈a e,(some v:Z)∈g.2/\(some v:Z)∉g.1/\v∈qb L W ωx p)->(∀ y,qN g.1 y->qs (ub z hM d b a s B g) y (qG z hM f b a B s g))/\(qG z hM f b a B s g).IS (w5 L W ωx p)/\(∀ o ch,(qG z hM f b a B s g).eval o=(some ch,((qG z hM f b a B s g).eval o).2)->∀ e∈s,∀ t∈ch e,t.Vl z hM L W ρ ωx o p g.2 ((qG z hM f b a B s g).eval o).2.1 ((qG z hM f b a B s g).eval o).2.2)/\(∀(Kn:O),PF L W Q Kn ωx p->qh Q ρ+g.2.card+B≤ Kn->∀(l:(q0 Q Mc z hM).St->X (sT (q0 Q Mc z hM).St d)),(∀ e∈s,(l e).length=(a e).length)->(∀ e∈s,q5 b e.1.1∈qc L W Q->∀ t∈l e,wp z hM (qc L W Q) d (q5 b e.1.1) t)->(∑ e∈s.toFinset,((l e).map (qq d)).sum)≤ B->(qG z hM f b a B s g).prob (λ r=>match r.1 with
 | none=>False
 | some ch=>∀ e∈s,(ch e).map q7.tST=l e)=
 ∏ e∈s.toFinset,if q5 b e.1.1∈qc L W Q then (l e).foldr (λ t hB=>qM z hM (qc L W Q) ρ d (q5 b e.1.1) t*hB) 1
  else 1):=by
 let S:=q0 Q Mc z hM;let hj:=qc L W Q;intro a s
 induction s with
 | nil=>
  intro _ _ _ _ B g hr _;refine⟨λ y hS=>⟨⟨hr,Finset.Subset.refl _,Finset.Subset.refl _,λ _ _ _ h=>h,by omega,λ ch hg=>by injection hg with h;subst h;simp⟩,hS⟩,
   trivial,?_,?_⟩
  {intro _ _ _ _ he;cases he};{intro _ _ _ _ _ _ _;simp[qG,q3.prob]}
 | cons e s hH=>
  intro hD hb hA hl B g hr hR;have hnd_es':=GT.mp hD;have h9 :(∀ y,qN g.1 y->qs (u3 z hM d (q5 b e.1.1) (a e) B g) y (qm z hM f (q5 b e.1.1) B (a e) g))/\(qm z hM f (q5 b e.1.1) B (a e) g).IS (w5 L W ωx p)/\(∀ o ts,(qm z hM f (q5 b e.1.1) B (a e) g).eval o=(some ts,((qm z hM f (q5 b e.1.1) B (a e) g).eval o).2)->∀ t∈ts,t.Vl z hM L W ρ ωx o p g.2 ((qm z hM f (q5 b e.1.1) B (a e) g).eval o).2.1 ((qm z hM f (q5 b e.1.1) B (a e) g).eval o).2.2)/\(∀(Kn:O),PF L W Q Kn ωx p->qh Q ρ+g.2.card+B≤ Kn->∀(hc:X (sT S.St d)),hc.length=(a e).length->(q5 b e.1.1∈hj->∀ t∈hc,wp z hM hj d (q5 b e.1.1) t)->(hc.map (qq d)).sum<=B->(qm z hM f (q5 b e.1.1) B (a e) g).prob (λ r=>r.1.map (LA q7.tST)=some hc)=if q5 b e.1.1∈hj then hc.foldr (λ t hB=>qM z hM hj ρ d (q5 b e.1.1) t*hB) 1 else 1):=by
   by_cases k3:a e=[]
   .
    rw[k3];refine⟨λ y hS=>⟨⟨hr,Finset.Subset.refl _,Finset.Subset.refl _,λ _ _ _ h=>h,by omega,λ ts k0=>by injection k0 with h;subst h;simp⟩,hS⟩,
     trivial,?_,?_⟩
    {intro o ts k0 t ht;dsimp only[qm,q3.eval] at k0;have hnil':ts=[]:=(AP.inj (DW.inj k0).1).symm;subst hnil';cases ht}
    .
     intro _ _ _ hc hp _ _
     cases hc with
     | nil=>split_ifs<;>simp[qm,q3.prob]
     | cons _ _=>simp at hp
   {have hq:q5 b e.1.1∈hj:=hl e (Ak) k3;have h:=eK z hM kr ks kE (q5 b e.1.1) hq (a e) (hA e (Ak)) B g hr (hR e (Ak));refine⟨h.1,h.2.1,h.2.2.1,λ Kn hfull hK hc hp kc hsum=>?_⟩;rw[Fl hq];exact h.2.2.2 Kn hfull hK hc hp (kc hq) hsum}
  have hh:∀ {kj h8},u3 z hM d (q5 b e.1.1) (a e) B g kj h8->∀ j∈s,∀ v∈a j,(some v:Z)∈h8.2/\(some v:Z)∉h8.1/\v∈qb L W ωx p:=(by intro kj h8 k j q v hv;have h0:=hR j (A7 _ q) v hv;have k6:j≠ e:=λ h=>hnd_es'.1 (h ▸ q);have k7:∀ w∈a e,(some v:Z)≠ some w:=λ w hw ho=>hb j (A7 _ q) e (Ak) k6 v hv (AP.inj ho ▸ hw);exact⟨k.2.2.1 h0.1,k.2.2.2.1 _ h0.1 k7 h0.2.1,h0.2.2⟩);have h2:=λ hI kf hJ kg u=>hb hI (A7 _ kf) hJ (A7 _ kg) u;have h7:=λ j q=>hA j (A7 _ q);have h3:=λ j q=>hl j (A7 _ q);have ku:∀ y,qN g.1 y->qs (ub z hM d b a (e::s) B g) y (qG z hM f b a B (e::s) g):=by
   intro y hS;unfold qG;refine qs.bind (h9.1 y hS) λ hn h8 kz k k4=>?_
   cases hn with
   | none=>exact⟨⟨k.1,k.2.1,k.2.2.1,λ x hx u h5=>k.2.2.2.1 x hx (u e (Ak)) h5,k.2.2.2.2.1,λ _ h=>by cases h⟩,k4⟩
   | some ts=>
    have n:=k.2.2.2.2.2 ts rfl;let ha:=(ts.map λ t=>qq d t.tST).sum;have h4:=hH hnd_es'.2 h2 h7 h3 (B-ha) h8 k.1 (hh k);refine qs.bind (h4.1 kz k4) λ kp hT kM h6 k5=>?_
    cases kp with
    | none=>refine⟨⟨h6.1,k.2.1.trans h6.2.1,k.2.2.1.trans h6.2.2.1,λ x hx u h5=>h6.2.2.2.1 x (k.2.2.1 hx) (λ j q=>u j (A7 _ q)) (k.2.2.2.1 x hx (u e (Ak)) h5),by have:=k.2.2.2.2.1;have:=n.2.2;have:=h6.2.2.2.2.1;dsimp only[ha] at*;omega,λ _ h=>by cases h⟩,k5⟩
    | some ch=>
     have hd:=h6.2.2.2.2.2 ch rfl;refine⟨⟨h6.1,k.2.1.trans h6.2.1,k.2.2.1.trans h6.2.2.1,λ x hx u h5=>h6.2.2.2.1 x (k.2.2.1 hx) (λ j q=>u j (A7 _ q)) (k.2.2.2.1 x hx (u e (Ak)) h5),by have:=k.2.2.2.2.1;have:=n.2.2;have:=h6.2.2.2.2.1;dsimp only[ha] at*;omega,λ kN kq=>?_⟩,k5⟩;injection kq with h;subst h;refine⟨λ j q=>?_,λ j q=>?_,?_⟩;{have u:j≠ e:=λ ho=>q (ho ▸ Ak);dsimp only;rw[F6 u];exact hd.1 j (λ hm=>q (A7 _ hm))};{rcases Fs.mp q with rfl | hm;{dsimp only;simp only[↓reduceIte];exact⟨n.1,n.2.1⟩};{have u:j≠ e:=λ ho=>hnd_es'.1 (ho ▸ hm);dsimp only;rw[F6 u];exact hd.2.1 j hm}}
     .
      have hE:(e::s).toFinset=insert e s.toFinset:=MF;dsimp only;rw[hE,Fe (by simp[hnd_es'.1]),Fl rfl];have hz:∑ x∈s.toFinset,((if x=e then ts else ch x).map λ t=>qq d t.tST).sum=∑ x∈s.toFinset,((ch x).map λ t=>qq d t.tST).sum:=
       Ac rfl λ x hx=>by
        have u:x≠ e:=λ ho=>hnd_es'.1 (ho ▸ Ag.mp hx);rw[F6 u]
      rw[hz];have:=n.2.2;have:=hd.2.2;omega
  have hX:(qG z hM f b a B (e::s) g).IS (w5 L W ωx p):=by
   unfold qG;refine qs.iSB (h9.1 ∅ (by simp[qN])) h9.2.1 λ hn h8 k=>?_
   cases hn with
   | none=>trivial
   | some ts=>have h4:=hH hnd_es'.2 h2 h7 h3 (B-(ts.map λ t=>qq d t.tST).sum) h8 k.1 (hh k);exact q3.IS.bind h4.2.1 (λ⟨r,_⟩=>by cases r<;>trivial)
  have kh:∀ o ch,(qG z hM f b a B (e::s) g).eval o=(some ch,((qG z hM f b a B (e::s) g).eval o).2)->∀ j∈e::s,∀ t∈ch j,t.Vl z hM L W ρ ωx o p g.2 ((qG z hM f b a B (e::s) g).eval o).2.1 ((qG z hM f b a B (e::s) g).eval o).2.2:=by
   intro o ch hg;have k:=(h9.1 ∅ (by simp[qN])).ePt o;dsimp only[qG] at hg ⊢
   rw[q3.eBd] at hg ⊢
   rcases hr1:(qm z hM f (q5 b e.1.1) B (a e) g).eval o with⟨o1,h8⟩;simp only[hr1] at k hg ⊢
   cases o1 with
   | none=>simp[q3.eval] at hg
   | some ts=>
    have hu:=h9.2.2.1 o ts (by rw[hr1]);rw[hr1] at hu;have n:=k.2.2.2.2.2 ts rfl;let ha:=(ts.map λ t=>qq d t.tST).sum;have h4:=hH hnd_es'.2 h2 h7 h3 (B-ha) h8 k.1 (hh k);have h6:=(h4.1 ∅ (by simp[qN])).ePt o;dsimp only at hg ⊢
    rw[q3.eBd] at hg ⊢
    rcases hr2:(qG z hM f b a (B-ha) s h8).eval o with⟨o2,hT⟩;dsimp only[ha] at hr2 h6;simp only[hr2] at h6 hg ⊢
    cases o2 with
    | none=>simp[q3.eval] at hg
    | some hy=>
     dsimp only[q3.eval] at hg ⊢
     have hY:ch=(λ j=>if j=e then ts else hy j):=(by simpa using (DW.inj hg).1.symm);subst hY;intro j q t ht;rcases Fs.mp q with rfl | hm
     .
      simp only[↓reduceIte] at ht;have hO:∃ v∈a j,t.rVt=some v:=(by rcases DT ht with⟨i,hi,rfl⟩;have hi2:i<(a j).length:=(by rw[<- n.1];exact hi);exact⟨(a j)[i]'hi2,F4 _,(n.2.1 i hi hi2).1⟩);have ki:∀ {m:O} (T:q7 S.St m) (anc:F Z),g.2⊆anc->(∀ hC∈s,∀ w∈a hC,T.rVt≠ some w)->T.Vl z hM L W ρ ωx o p anc h8.1 h8.2->T.Vl z hM L W ρ ωx o p anc hT.1 hT.2:=by
       intro m;induction m with
       | zero=>rintro⟨vl,cl⟩ anc _ u hv;exact⟨h6.2.2.1 hv.1,h6.2.2.2.1 vl hv.1 u hv.2.1,hv.2.2⟩
       | succ m ihm=>rintro⟨vn,cn,kG⟩ anc hanc _ hv;refine⟨hv.1,λ e0 tc kB=>?_⟩;rcases hv.2 e0 tc kB with⟨w,km,kv,h5,kc,kd,kn,ko,ke⟩;have k8:∀ hC∈s,∀ w'∈a hC,tc.rVt≠ some w':=λ hC hL w' kD ho=>h5 (hanc (by rw[<- km,ho];exact (hR hC (A7 _ hL) w' kD).1));exact⟨w,km,kv,h5,h6.2.2.1 kc,kd,kn,ko,ihm tc (insert (some w) anc) (hanc.trans (AD _ _)) k8 ke⟩
      rcases hO with⟨v0,kw,kx⟩;exact ki t g.2 (Finset.Subset.refl _) (λ hC hL w hw ho=>hb j (Ak) hC (A7 _ hL) (λ h=>hnd_es'.1 (h ▸ hL)) v0 kw (AP.inj (kx.symm.trans ho) ▸ hw)) (hu t ht)
     {have u:j≠ e:=λ h=>hnd_es'.1 (h ▸ hm);simp only[u,↓reduceIte] at ht;have hk:=h4.2.2.1 o hy (by rw[hr2]) j hm t ht;rw[hr2] at hk;exact hk.mono_anc z hM k.2.2.1 (Finset.Subset.refl _) (λ _ h _=>h)}
  have k9:∀(Kn:O),PF L W Q Kn ωx p->qh Q ρ+g.2.card+B≤ Kn->
   ∀(l:S.St->X (sT S.St d)),(∀ j∈e::s,(l j).length=(a j).length)->(∀ j∈e::s,q5 b j.1.1∈hj->∀ t∈l j,wp z hM hj d (q5 b j.1.1) t)->(∑ j∈(e::s).toFinset,((l j).map (qq d)).sum)≤ B->
    (qG z hM f b a B (e::s) g).prob
     (λ r=>match r.1 with
      | none=>False
      | some ch=>∀ j∈e::s,(ch j).map q7.tST=l j)=
    ∏ j∈(e::s).toFinset,if q5 b j.1.1∈hj then (l j).foldr (λ t hB=>qM z hM hj ρ d (q5 b j.1.1) t*hB) 1
     else 1:=by
   intro Kn hfull hK l hp hin_box hsum_le;have hE:(e::s).toFinset=insert e s.toFinset:=MF;rw[hE,Fe (by simp[hnd_es'.1])] at hsum_le;rw[hE,Mo (by simp[hnd_es'.1])];unfold qG;rw[qs.pBE (h9.1 ∅ (by simp[qN])) _
    (λ r=>r.1.map (LA q7.tST)=some (l e)) _
    (c:=∏ j∈s.toFinset,if q5 b j.1.1∈hj then (l j).foldr (λ t hB=>qM z hM hj ρ d (q5 b j.1.1) t*hB) 1 else 1)]
   {rw[h9.2.2.2 Kn hfull hK (l e) (hp e (Ak)) (hin_box e (Ak)) (by omega)]}
   .
    intro hn h8 k kk
    cases hn with
    | none=>simp at kk
    | some ts=>
     have hF:ts.map q7.tST=l e:=(by simpa using kk);have hG:(ts.map λ t=>qq d t.tST).sum=((l e).map (qq d)).sum:=(by rw[<- hF,Kl];rfl);have hZ:=(k.2.2.2.2.2 ts rfl).2.2;have h4:=hH hnd_es'.2 h2 h7 h3 (B-(ts.map λ t=>qq d t.tST).sum) h8 k.1 (hh k);rw[qs.pBE (h4.1 ∅ (by simp[qN])) _
      (λ r=>match r.1 with | none=>False | some ch=>∀ j∈s,(ch j).map q7.tST=l j)
      _ (c:=1)]
     .
      rw[Bb];exact h4.2.2.2 Kn hfull (by rw[hG] at hZ ⊢;omega) l
       (λ j q=>hp j (A7 _ q))
       (λ j q=>hin_box j (A7 _ q))
       (by rw[hG];omega)
     .
      intro r2 hT _ k1
      cases r2 with
      | none=>exact False.elim k1
      | some hy=>have hP:∀ j∈e::s,((if j=e then ts else hy j).map q7.tST)=l j:=(by intro j q;rcases Fs.mp q with rfl | hm;{simp[hF]};{have u:j≠ e:=λ h=>hnd_es'.1 (h ▸ hm);simp[u,k1 j hm]});dsimp only[q3.prob];rw[Fl hP]
     .
      intro r2 hT _ k1
      cases r2 with
      | none=>simp[q3.prob]
      | some hy=>have h5:¬ ∀ j∈e::s,((if j=e then ts else hy j).map q7.tST)=l j:=(by intro hU;apply k1;intro j q;have u:j≠ e:=λ h=>hnd_es'.1 (h ▸ q);simpa[u] using hU j (A7 _ q));dsimp only[q3.prob];rw[F6 h5]
   .
    intro hn h8 k kb
    cases hn with
    | none=>simp[q3.prob]
    | some ts=>
     have u:ts.map q7.tST≠ l e:=(by simpa using kb);rw[q3.pBE _ _ _ (c:=0)];rintro⟨r2,_⟩
     cases r2 with
     | none=>simp[q3.prob]
     | some hy=>have h5:¬ ∀ j∈e::s,((if j=e then ts else hy j).map q7.tST)=l j:=λ hU=>u (by simpa using hU e (Ak));dsimp only[q3.prob];rw[F6 h5]
  exact⟨ku,hX,kh,k9⟩
lemma jH {α f:Type} [Dx f] {F:F0 (Dp Z)} {c:(↥F->J)->f} {d:∀ b,B (c ⁻¹' {b})} {a:f->q3 α} (ωd:qu):(q3.query F f c d a).eval ωd=(a (c λ e=>ωd e.1)).eval ωd:=rfl
lemma jM {α:Type*} [Dx α] (P:α->Prop) [DecidablePred P] (f g:α->Y) (c:Y) (a:∀ b,P b->g b=c) (d:∀ b,¬ P b->g b=0):(∑ b:α,f b*g b)=(∑ b∈U.filter P,f b)*c:=by
 calc
  (∑ b:α,f b*g b)
   = ∑ b:α,if P b then f b*c else 0:=Ac rfl λ b _=>by
    by_cases h:P b;{rw[Fl h,a b h]};{rw[F6 h,d b h,GG]}
  _ = ∑ b∈U.filter P,f b*c:=(Gj _ _).symm
  _ = (∑ b∈U.filter P,f b)*c:=(Bk _ _ _).symm
lemma jN {α:Type*} [Dx α] [Kk α] {Mc K:O} (hM:0< Mc) {f:A} (h4:0< f) (F:F0 (Dp Z)) (o:(α×I K) ≃ ↥F) (GoodB:F0 (↥F->W (I Mc))) (t:α->I Mc->O) (u:∀ b:↥F->W (I Mc),b∈GoodB↔∀ z:α,∀ j:I Mc,wM (λ i=>b (o (z,i))) j=t z j):(Ai λ _:↥F=>q9) (⋃ b∈GoodB,(λ(x:↥F->J) (e:↥F)=>qk Mc f (x e)) ⁻¹' {b})=∏ z:α,wo Mc K f (t z):=by
 let m:(↥F->J)->(↥F->W (I Mc)):=λ x e=>qk Mc f (x e);let a (z:α):F0 (I K->W (I Mc)):=U.filter λ k=>∀ j:I Mc,wM k j=t z j;have p:∀ b:↥F->W (I Mc),(Ai λ _:↥F=>q9) (m ⁻¹' {b})=∏ e:↥F,q9 (qk Mc f ⁻¹' {b e}):=λ b=>by
  have q:m ⁻¹' {b}=Ay.pi λ e:↥F=>qk Mc f ⁻¹' {b e}:=(by ext x;simp[m,DY]);rw[q,Fo]
 have r:Gy (GoodB:Set (↥F->W (I Mc))) (λ b=>m ⁻¹' {b}):=λ v _ w _ h0=>Ah.mpr λ x h1 h2=>h0 (h1.symm.trans h2);rw[Bc r (λ b _=>by
  have q:m ⁻¹' {b}=Ay.pi λ e:↥F=>qk Mc f ⁻¹' {b e}:=(by ext x;simp[m,DY]);rw[q];exact AH λ e=>wn hM h4 (b e))]
 simp_rw[p];let c:(↥F->W (I Mc))->(α->I K->W (I Mc)):=λ b z i=>b (o (z,i));have d:∀ b:↥F->W (I Mc),b∈GoodB↔c b∈Hf a:=λ b=>by
  rw[u b];simp only[FG,a,C,T,Db,c]
 have g:(∑ b∈GoodB,∏ e:↥F,q9 (qk Mc f ⁻¹' {b e}))=∑ n∈Hf a,∏ z:α,∏ i:I K,q9 (qk Mc f ⁻¹' {n z i}):=by
  refine Finset.sum_bij (λ b _=>c b) (λ b hb=>(d b).mp hb)
   (λ v _ w _ y=>funext λ e=>by
    have:=KI (KI y (o.symm e).1) (o.symm e).2;dsimp only[c] at this;rwa[o.apply_symm_apply] at this)
   (λ n h7=>by
    refine⟨λ e=>n (o.symm e).1 (o.symm e).2,?_,?_⟩;{have y:c (λ e=>n (o.symm e).1 (o.symm e).2)=n:=(by funext z i;dsimp only[c];rw[o.symm_apply_apply]);exact (d _).mpr (y.symm ▸ h7)}
    . funext z i;dsimp only[c];rw[o.symm_apply_apply])
   (λ b _=>by
    rw[<- Ge o (λ e=>q9 (qk Mc f ⁻¹' {b e})),H2])
 have l:(∑ n∈Hf a,∏ z:α,∏ i:I K,q9 (qk Mc f ⁻¹' {n z i}))=∏ z:α,∑ k∈a z,∏ i:I K,q9 (qk Mc f ⁻¹' {k i}):=by
  have h1:∀ z:α,(∑ k∈a z,∏ i:I K,q9 (qk Mc f ⁻¹' {k i}))=∑ k:I K->W (I Mc),if k∈a z then ∏ i:I K,q9 (qk Mc f ⁻¹' {k i}) else 0:=λ z=>by
   rw[<- Gj];congr 1;ext k;simp
  simp_rw[h1,He];rw[show Hf a=U.filter (λ n=>∀ z:α,n z∈a z) by
   ext n;simp[FG],Gj]
  refine Ac rfl λ n _=>?_;by_cases h:∀ z:α,n z∈a z;{rw[Fl h];exact A9 rfl λ z _=>(Fl (h z)).symm};{rw[F6 h];push Not at h;rcases h with⟨z0,h6⟩;exact (GA (T z0) (F6 h6)).symm}
 rw[g,l];refine A9 rfl λ z _=>?_;unfold wo;have s:{x:I K->J | ∀ j:I Mc,wM (λ i=>qk Mc f (x i)) j=t z j}=⋃ k∈a z,Ay.pi (λ i:I K=>qk Mc f ⁻¹' {k i}):=(by ext x;simp only[A3,AB,a,C,T,Db,DD,Ao,AM];exact⟨λ h=>⟨λ i=>qk Mc f (x i),h,λ _=>rfl⟩,λ⟨k,hbz,hbx⟩ j=>by have:(λ i=>qk Mc f (x i))=k:=funext hbx;rw[this];exact hbz j⟩);rw[s,Bc (λ v _ w _ h0=>by
  rw[Gk,Ah];intro x h1 h2;apply h0;funext i;exact (h1 i (GC i)).symm.trans (h2 i (GC i)))
  (λ k _=>AH λ i=>wn hM h4 (k i))]
 refine Ac rfl λ k _=>(Fo _ _).symm
lemma eC {Q Mc:O} (x:10<=Q) (y:10<=Mc) {L W:O}
 {ρ:A} (h3:0<ρ) {ωx:q4} (hm:CX ωx) {p:O×V} {d:O}
 (hw:zw x y L W h3 hm p d (qD x y L W ρ h3 ωx p d))
 (bg:O) (u:Z) (i:V×V) (st:qy)
 (h1:st.1⊆st.2) (s:u∈st.2)
 (Kn:O) (hn:PF L W Q Kn ωx p) (hK:qh Q ρ+st.2.card+bg<=Kn)
 (b:sT (q0 Q Mc x y).St (d+1))
 (hg:wp x y (qc L W Q) (d+1) i b)
 (h4:qq (d+1) b<=bg)
 (a:(q0 Q Mc x y).St->X O)
 (ha:∀ o q:(q0 Q Mc x y).St,o≠ q->∀ v,v∈a o->v∉a q)
 (hx:∀ e:(q0 Q Mc x y).St,(a e).Nodup)
 (hb:∀ e:(q0 Q Mc x y).St,a e≠[]->q5 i e.1.1∈qc L W Q)
 (hj:∀ e:(q0 Q Mc x y).St,∀ v∈a e,(some v:Z)∉st.2/\v∈qb L W ωx p):
 (let S:=q0 Q Mc x y
  let hh:O:=∑ e:S.St,(a e).length
  let hi:Y:=
   (if bg< hh then q3.ret (none,(insert u st.1,st.2))
    else
     let g:F Z:=(U:F S.St).biUnion λ e=>(a e).toFinset.image some
     let j:qy:=(insert u st.1,st.2∪g)
     (qG x y (qD x y L W ρ h3 ωx p d) i a (bg-hh) (U:F S.St).toList j).bind λ⟨res,h9⟩=>match res with | none=>q3.ret (none,h9) | some ch=>q3.ret (some (.node u i ch),h9)).prob
     (λ r=>r.1.map q7.tST=some b)
  ((∀ e:S.St,(a e).length=(b e).length)->
   hi=∏ e:S.St,if q5 i e.1.1∈qc L W Q then (b e).foldr (λ t hD=>qM x y (qc L W Q) ρ d (q5 i e.1.1) t*hD) 1
    else 1)/\
  ((¬ ∀ e:S.St,(a e).length=(b e).length)->hi=0)):=by
 let S:=q0 Q Mc x y;let hF:=qc L W Q;let hr:=qD x y L W ρ h3 ωx p d;let f:X S.St:=(U:F S.St).toList;have n:f.Nodup:=Me _;have k:∀ e:S.St,e∈f:=λ e=>MA.mpr (T e);dsimp only;have hT_edge':(∑ e:S.St,(b e).length)+(∑ e:S.St,((b e).map (qq d)).sum)≤ bg:=(by simpa only[qq,AO] using h4);constructor
 .
  intro m;have w:∑ e:S.St,(a e).length=∑ e:S.St,(b e).length:=Ac rfl λ e _=>m e;have h5:∑ e:S.St,(a e).length≤ bg:=(by rw[w];omega);rw[F6 (Ng.mpr h5)];let g:F Z:=(U:F S.St).biUnion λ e=>(a e).toFinset.image some;let j:qy:=(insert u st.1,st.2∪g);have z:j.1⊆j.2:=AC.mpr ⟨B1 _ s,h1.trans B3⟩;have h6:∀ e∈f,∀ v∈a e,(some v:Z)∈j.2/\(some v:Z)∉j.1/\v∈qb L W ωx p:=(by intro e _ v hv;have hp:=hj e v hv;refine⟨D1 _ (B7.mpr ⟨e,T e,A5.mpr ⟨v,Ag.mpr hv,rfl⟩⟩),?_,hp.2⟩;simp only[j,AL,not_or];exact⟨λ h=>hp.1 (h ▸ s),λ h=>hp.1 (h1 h)⟩);have h0:=wX x y h3 hm hw i a f n (λ o _ q _ h7=>ha o q h7) (λ e _=>hx e) (λ e _=>hb e) (bg-∑ e:S.St,(a e).length) j z h6;rw[qs.pBE (h0.1 ∅ (by simp[qN])) _
   (λ r=>match r.1 with | none=>False | some ch=>∀ e∈f,(ch e).map q7.tST=b e)
   _ (c:=1)]
  .
   rw[Bb];have l:f.toFinset=U:=(by ext e;simp[f]);have hy:j.2.card≤ st.2.card+∑ e:S.St,(a e).length:=zA st.2 a;have h2:∑ e∈f.toFinset,((b e).map (qq d)).sum≤ bg-∑ e:S.St,(a e).length:=(by rw[l,w];omega);rw[h0.2.2.2 Kn hn (by omega) b (λ e _=>(m e).symm)
    (λ e _ hE=>(hg e).2 hE) h2,l]
  .
   intro r2 h9 _ he
   cases r2 with
   | none=>exact False.elim he
   | some ch=>have hs:(λ e=>(ch e).map q7.tST)=b:=funext λ e=>he e (k e);exact Fl (L0 some hs)
  .
   intro r2 h9 _ he
   cases r2 with
   | none=>simp[q3.prob]
   | some ch=>have h7:(λ e=>(ch e).map q7.tST)≠ b:=λ h=>he λ e _=>KI h e;exact F6 (λ h=>h7 (AP.inj h))
 .
  intro m;have h8:∃ e0:S.St,(a e0).length≠(b e0).length:=not_forall.mp m;rcases h8 with⟨e0,hC⟩;split_ifs with hG;{simp[q3.prob]}
  .
   let g:F Z:=(U:F S.St).biUnion λ e=>(a e).toFinset.image some;let j:qy:=(insert u st.1,st.2∪g);have z:j.1⊆j.2:=AC.mpr ⟨B1 _ s,h1.trans B3⟩;have h6:∀ e∈f,∀ v∈a e,(some v:Z)∈j.2/\(some v:Z)∉j.1/\v∈qb L W ωx p:=(by intro e _ v hv;have hp:=hj e v hv;refine⟨D1 _ (B7.mpr ⟨e,T e,A5.mpr ⟨v,Ag.mpr hv,rfl⟩⟩),?_,hp.2⟩;simp only[j,AL,not_or];exact⟨λ h=>hp.1 (h ▸ s),λ h=>hp.1 (h1 h)⟩);have h0:=wX x y h3 hm hw i a f n (λ o _ q _ h7=>ha o q h7) (λ e _=>hx e) (λ e _=>hb e) (bg-∑ e:S.St,(a e).length) j z h6;rw[qs.pBE (h0.1 ∅ (by simp[qN])) _ (λ _=>False) _ (c:=0)];{simp};{intro _ _ _ hf;exact False.elim hf}
   .
    intro hu h9 hA _
    cases hu with
    | none=>simp[q3.prob]
    | some ch=>have hl:=(hA.2.2.2.2.2 ch rfl).2.1 e0 (k e0);have hd:(λ e=>(ch e).map q7.tST)≠ b:=(by intro hB;have:=L0 Ml (KI hB e0);rw[Dl,hl.1] at this;exact hC this);exact F6 (λ h=>hd (AP.inj h))
lemma eW {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) {L W:O} {ρ:A} (hs:0<ρ) {ωx:q4} (hG:CX ωx) {p:O×V} {d:O} (ka:zw hQ hM L W hs hG p d (qD hQ hM L W ρ hs ωx p d)) (bg:O) (u:Z) (c:V×V) (st:qy) (hZ:st.1⊆st.2) (hA:u∈st.2) (k0:u∉st.1) (k1:c∈qc L W Q) (k2:∃ w∈qb L W ωx p,u=some w):∀(Kn:O),PF L W Q Kn ωx p->qh Q ρ+st.2.card+bg≤ Kn->∀(T:sT (q0 Q Mc hQ hM).St (d+1)),wp hQ hM (qc L W Q) (d+1) c T->qq (d+1) T<=bg->(qD hQ hM L W ρ hs ωx p (d+1) bg u c st).prob (λ r=>r.1.map q7.tST=some T)=qM hQ hM (qc L W Q) ρ (d+1) c T:=by
 let S:=q0 Q Mc hQ hM;let hc:=qc L W Q;let a:F0 ↥(qi Q):=U.filter λ z=>q5 c z.1∈qc L W Q;let k:↥(qi Q)->X O:=λ z=>qx (ql Q ωx (q5 (qn L W Q p) (q5 c z.1))) st.2 (qh Q ρ);let F:F0 (Dp Z):=a.biUnion λ z=>w4 u (k z);let hR:(↥F->J)->(↥F->W0 (I Mc)):=λ x e=>qk Mc ρ (x e);have q:∀ g l:↥(qi Q),g≠ l->∀ v,v∈k g->v∉k l:=(by intro g l h6 v o h3;have h1:=w9 hG (qW o).1;have h2:=w9 hG (qW h3).1;have hH:q5 (qn L W Q p) (q5 c g.1)≠ q5 (qn L W Q p) (q5 c l.1):=(by intro hj;apply h6;apply AN;apply An;{have:=L0 Bg hj;simp only[q5] at this;omega};{have:=L0 DG hj;simp only[q5] at this;omega});exact Ah.mp (z8 (by omega) hH) h1 h2);let n (b:↥F->W0 (I Mc)):S.St->X O:=λ⟨z,j⟩=>if z∈a then (k z).filter λ v=>if hv:s(u,some v)∈F then b ⟨s(u,some v),hv⟩=some j else false
  else []
 let k3:X S.St:=(U:F0 S.St).toList;have m:∀ b:↥F->W0 (I Mc),(∀ e₁ e₂:S.St,e₁≠ e₂->∀ v,v∈n b e₁->v∉n b e₂)/\(∀ e:S.St,(n b e).Nodup)/\(∀ e:S.St,n b e≠[]->q5 c e.1.1∈hc)/\(∀ e:S.St,∀ v∈n b e,(some v:Z)∉st.2/\v∈qb L W ωx p):=by
  intro b;refine⟨?_,?_,?_,?_⟩
  . rintro⟨g,hY⟩ ⟨l,j₂⟩ h6 v o h3;by_cases hz:g=l;{subst hz;have hI:hY≠ j₂:=λ h=>h6 (An rfl h);dsimp only[n] at o h3;split_ifs at o with ha;{simp only[ha,↓reduceIte,AS] at o h3;have he:s(u,some v)∈F:=B7.mpr ⟨g,ha,A5.mpr ⟨v,Ag.mpr o.1,rfl⟩⟩;have h1:=o.2;have h2:=h3.2;simp only[he,↓reduceDIte,DB] at h1 h2;exact hI (AP.inj (h1.symm.trans h2))};{cases o}};{dsimp only[n] at o h3;split_ifs at o with h1<;>split_ifs at h3 with h2;{exact q g l hz v (AS.mp o).1 (AS.mp h3).1};{cases h3};{cases o};{cases o}}
  {rintro⟨z,j⟩;dsimp only[n];split_ifs;{exact (wY (wG Q ωx _) st.2 (qh Q ρ)).filter _};{exact H8}};{rintro⟨z,j⟩ h6;dsimp only[n] at h6;split_ifs at h6 with ha;{exact (C.mp ha).2};{exact Di rfl h6}};{rintro⟨z,j⟩ v hv;dsimp only[n] at hv;split_ifs at hv with ha;{have ht:=(AS.mp hv).1;have hm:=qW ht;have h5:q5 c z.1∈hc:=(C.mp ha).2;have hu:q5 (qn L W Q p) (q5 c z.1)∈qE L W Q p:=(by have:=(qR L W Q (0,p.2) (q5 c z.1) p.1).mpr h5;simpa using this);exact⟨hm.2,qX (by omega) hu hm.1⟩};{cases hv}}
 intro Kn hfull hK ch_T hT_box hT_edge;have h7:∀ z:↥(qi Q),z∉a->∀ j:I Mc,ch_T (z,j)=[]:=(by intro z hz j;have hS:q5 c z.1∉hc:=λ k7=>hz (C.mpr ⟨T0 z,k7⟩);exact (hT_box (z,j)).1 hS);let hq:Y:=∏ e:S.St,if q5 c e.1.1∈hc then (ch_T e).foldr (λ t k8=>qM hQ hM hc ρ d (q5 c e.1.1) t*k8) 1
  else 1
 let Pgood:(↥F->W0 (I Mc))->Prop:=λ b=>∀ e:S.St,(n b e).length=(ch_T e).length;have hT:=λ b:↥F->W0 (I Mc)=>eC hQ hM hs hG ka bg u c st hZ hA Kn hfull hK ch_T hT_box hT_edge (n b) (m b).1 (m b).2.1 (m b).2.2.1 (m b).2.2.2;unfold qD q3.prob;rw[jM Pgood _ _ hq (λ b hb=>(hT b).1 hb) (λ b hb=>(hT b).2 hb)];let hn:F0 (↥F->W0 (I Mc)):=U.filter Pgood;rw[<- Bc (λ kc _ kd _ h6=>Ah.mpr λ x h1 h2=>h6 (h1.symm.trans h2))
  (λ b _=>by
   have hU:hR ⁻¹' {b}=Ay.pi λ e:↥F=>qk Mc ρ ⁻¹' {b e}:=(by ext x;simp[hR,DY]);rw[hU];exact AH λ e=>wn (by omega) hs (b e))]
 unfold qM;refine L0 (·*hq) ?_;have f:∀ z:↥a,(k z.1).length=qh Q ρ:=(by intro z;have h5:q5 c z.1.1∈hc:=(C.mp z.2).2;have hu:q5 (qn L W Q p) (q5 c z.1.1)∈qE L W Q p:=(by have:=(qR L W Q (0,p.2) (q5 c z.1.1) p.1).mpr h5;simpa using this);have hJ:Kn<=(ql Q ωx (q5 (qn L W Q p) (q5 c z.1.1))).length:=(by rw[j4];exact hfull _ hu);exact zV (wG Q ωx _) st.2 (qh Q ρ) (by omega));have h8:∀ z:↥a,(k z.1).Nodup:=λ z=>wY (wG Q ωx _) st.2 (qh Q ρ);have hh:∀ z:↥a,∀ v∈k z.1,(some v:Z)≠ u:=λ z v hv hj=>(qW hv).2 (hj.symm ▸ hA);let hL:↥a×I (qh Q ρ)->↥F:=λ⟨z,i⟩=>
  ⟨s(u,some ((k z.1)[i.1]'(by rw[f z];exact i.isLt))),
   B7.mpr ⟨z.1,z.2,A5.mpr ⟨_,Ag.mpr (F4 _),rfl⟩⟩⟩
 have hr:A6 hL:=(by rintro⟨g,y⟩ ⟨l,h0⟩ hj;have heq':s(u,some ((k g.1)[y.1]'(by rw[f g];exact y.isLt)))=s(u,some ((k l.1)[h0.1]'(by rw[f l];exact h0.isLt))):=L0 GP hj;have hk:(k g.1)[y.1]'(by rw[f g];exact y.isLt)∈k g.1:=F4 _;have hw:(k l.1)[h0.1]'(by rw[f l];exact h0.isLt)∈k l.1:=F4 _;have hV:(some ((k g.1)[y.1]'(by rw[f g];exact y.isLt)):Z) ∈ s(u,some ((k l.1)[h0.1]'(by rw[f l];exact h0.isLt))):=(by rw[<- heq'];exact K3 _ _);rcases Fq.mp hV with h1 | h2;{exact Di h1 (hh g _ hk)};{have hx:=AP.inj h2;have hN:g=l:=(by by_contra h6;exact q g.1 l.1 (λ h=>h6 (AN h)) _ hk (hx ▸ hw));subst hN;have hO:y.1=h0.1:=(h8 g).getElem_inj_iff.mp hx;exact An rfl (DZ hO)});have ho:Function.Surjective hL:=(by rintro⟨e,he⟩;rcases B7.mp he with⟨z,hz,k6⟩;rcases A5.mp k6 with⟨v,hv,rfl⟩;rcases DT (Ag.mp hv) with⟨i,hi,rfl⟩;exact⟨(⟨z,hz⟩,⟨i,by rwa[<- f ⟨z,hz⟩]⟩),AN rfl⟩);let eF:(↥a×I (qh Q ρ)) ≃ ↥F:=Equiv.ofBijective hL ⟨hr,ho⟩;have h9:∀(b:↥F->W0 (I Mc)) (z:↥a) (j:I Mc),wM (λ i=>b (eF (z,i))) j=(n b (z.1,j)).length:=by
  intro b z j;dsimp only[n];rw[Fl z.2];unfold wM;have hy:=h8 z;have hd:=f z;rw[<- Go (hy.filter _)];refine Fg (λ i _=>(k z.1)[i.1]'(by rw[hd];exact i.isLt))
   (λ i hi=>?_)
   (λ y _ h0 _ hj=>DZ (hy.getElem_inj_iff.mp hj))
   (λ v hv=>?_)
  {have k5:b (eF (z,i))=some j:=(C.mp hi).2;have hP:s(u,some ((k z.1)[i.1]'(by rw[hd];exact i.isLt)))∈F:=(eF (z,i)).2;rw[Ag,AS];exact⟨F4 _,by simp only[hP,↓reduceDIte,DB];exact k5⟩};{rw[Ag,AS] at hv;rcases DT hv.1 with⟨i,hi,rfl⟩;refine⟨⟨i,by rwa[<- hd]⟩,C.mpr ⟨T0 _,?_⟩,rfl⟩;have hP:s(u,some ((k z.1)[i]'hi))∈F:=B7.mpr ⟨z.1,z.2,A5.mpr ⟨_,Ag.mpr hv.1,rfl⟩⟩;have h3:=hv.2;simp only[hP,↓reduceDIte,DB] at h3;exact h3}
 have hl:∀ b:↥F->W0 (I Mc),b∈hn↔∀ z:↥a,∀ j:I Mc,wM (λ i=>b (eF (z,i))) j=(ch_T (z.1,j)).length:=(by intro b;simp only[hn,C,T0,Db];constructor;{intro h z j;rw[h9 b z j];exact h (z.1,j)};{intro h ⟨z,j⟩;by_cases hz:z∈a;{rw[<- h9 b ⟨z,hz⟩ j];exact h ⟨z,hz⟩ j};{dsimp only[n];rw[F6 hz,h7 z hz j];rfl}});have hf:=jN (by omega) hs F eF hn
  (λ z j=>(ch_T (z.1,j)).length) hl
 rw[hf];have hX:(∏ z:↥a,wo Mc (qh Q ρ) ρ (λ j:I Mc=>(ch_T (z.1,j)).length))=∏ z∈a,wo Mc (qh Q ρ) ρ (λ j:I Mc=>(ch_T (z,j)).length):=F8 a (λ z:↥(qi Q)=>wo Mc (qh Q ρ) ρ (λ j:I Mc=>(ch_T (z,j)).length));rw[hX];symm;have hD:(∏ z:↥(qi Q),if q5 c z.1∈hc then wo Mc (qh Q ρ) ρ (λ j=>(ch_T (z,j)).length) else if ∀ j:I Mc,ch_T (z,j)=[] then 1 else 0)=∏ z:↥(qi Q),if z∈a then wo Mc (qh Q ρ) ρ (λ j=>(ch_T (z,j)).length) else 1:=(by refine A9 rfl λ z _=>?_;by_cases hz:z∈a;{have h5:q5 c z.1∈hc:=(C.mp hz).2;simp[hz,h5]};{have h5:q5 c z.1∉hc:=λ h=>hz (C.mpr ⟨T0 z,h⟩);simp[hz,h5,h7 z hz]});rw[hD,Li,Kp,Bb];congr 1;ext z;simp[a]
lemma jj {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) {L W:O}
 {ρ:A} (hb:0<ρ) {ωx:q4} (hU:CX ωx) {p:O×V}:
 ∀(d:O) (bg:O) (u:Z) (c:V×V) (st:qy),st.1⊆st.2->u∈st.2->u∉st.1->c∈qc L W Q->(∃ w∈qb L W ωx p,u=some w)->(∀ l,qN st.1 l->qs (ew hQ hM d bg u c st) l (qD hQ hM L W ρ hb ωx p d bg u c st))/\(qD hQ hM L W ρ hb ωx p d bg u c st).IS (w5 L W ωx p)/\
  (∀ ha:qu,
   let hO:=(qD hQ hM L W ρ hb ωx p d bg u c st).eval ha
   ∀ hS,hO.1=some hS->hS.Vl hQ hM L W ρ ωx ha p st.2 hO.2.1 hO.2.2)/\
  (∀(Kn:O),PF L W Q Kn ωx p->qh Q ρ+st.2.card+bg≤ Kn->∀(T:sT (q0 Q Mc hQ hM).St d),wp hQ hM (qc L W Q) d c T->qq d T<=bg->(qD hQ hM L W ρ hb ωx p d bg u c st).prob (λ r=>r.1.map q7.tST=some T)=qM hQ hM (qc L W Q) ρ d c T):=by
 let S:=q0 Q Mc hQ hM;let kc:=qc L W Q;intro d
 induction d with
 | zero=>
  intro bg u c st h5 n hn ho hE;refine⟨λ l hJ=>⟨⟨h5,Finset.Subset.refl _,Finset.Subset.refl _,λ _ _ _ h=>h,by omega,λ hS hT=>?_⟩,hJ⟩,
   trivial,λ ha hS hT=>?_,λ _ _ _ T _ _=>?_⟩
  {injection hT with h;subst h;exact⟨rfl,rfl,by simp[qq]⟩};{dsimp only[qD,q3.eval] at hT;injection hT with h;subst h;exact⟨n,hn,ho⟩};{have kA:T=PUnit.unit:=BO _ _;subst kA;simp[qD,q3.prob,q7.tST,qM];rfl}
 | succ d ih=>
  intro bg u c st h5 n hn ho hE;have kd:zw hQ hM L W hb hU p d (qD hQ hM L W ρ hb ωx p d):=ih;let hq:=qD hQ hM L W ρ hb ωx p d;let hr:F0 ↥(qi Q):=U.filter λ z=>q5 c z.1∈kc;let hG:↥(qi Q)->X O:=λ z=>qx (ql Q ωx (q5 (qn L W Q p) (q5 c z.1))) st.2 (qh Q ρ);let F:F0 (Dp Z):=hr.biUnion λ z=>w4 u (hG z);let ks:(↥F->J)->(↥F->W0 (I Mc)):=λ x e=>qk Mc ρ (x e);have hg:∀ h6 h9:↥(qi Q),h6≠ h9->∀ v,v∈hG h6->v∉hG h9:=(by intro h6 h9 o v hd hF;have h1:=w9 hU (qW hd).1;have h2:=w9 hU (qW hF).1;have ki:q5 (qn L W Q p) (q5 c h6.1)≠ q5 (qn L W Q p) (q5 c h9.1):=(by intro hI;apply o;apply AN;apply An;{have:=L0 Bg hI;simp only[q5] at this;omega};{have:=L0 DG hI;simp only[q5] at this;omega});exact Ah.mp (z8 (by omega) ki) h1 h2);have kg:Gy (hr:Set ↥(qi Q)) (λ z=>w4 u (hG z)):=(by intro h6 _ h9 _ o;rw[Gk,AY];intro e kn ko;rcases A5.mp kn with⟨k9,ka,rfl⟩;rcases A5.mp ko with⟨kw,kq,hI⟩;have kj:(some k9:Z)≠ u:=λ h=>(qW (Ag.mp ka)).2 (h ▸ n);have kt:(some k9:Z)∈s(u,some kw):=(by rw[hI];exact K3 _ _);rcases Fq.mp kt with h1 | h2;{exact kj h1};{exact hg h6 h9 o k9 (Ag.mp ka) (AP.inj h2 ▸ Ag.mp kq)});have hc:∀ l,qN st.1 l->G8 F l/\qN (insert u st.1) (l∪F):=(by intro l hJ;refine⟨AY.mpr λ e kn ko=>?_,?_⟩;{rcases B7.mp kn with⟨z,_,kb⟩;exact AY.mp (z2 h5 hn (λ v hv=>(qW hv).2) hJ) kb ko};intro e he;rcases Hi.mp he with h1 | h2;{rcases hJ e h1 with⟨w,hw,kD⟩;exact⟨w,Bh hw,kD⟩};{rcases B7.mp h2 with⟨z,_,kb⟩;rcases A5.mp kb with⟨v,_,rfl⟩;exact⟨u,D2 _ _,N1 _ _⟩});let f (b:↥F->W0 (I Mc)):S.St->X O:=λ⟨z,j⟩=>if z∈hr then (hG z).filter λ v=>if hv:s(u,some v)∈F then b ⟨s(u,some v),hv⟩=some j else false
   else []
  let g:X S.St:=(U:F0 S.St).toList;have h7:g.Nodup:=Me _;have m:∀ e:S.St,e∈g:=λ e=>MA.mpr (T0 e);have a:∀ b:↥F->W0 (I Mc),(∀ hj hk:S.St,hj≠ hk->∀ v,v∈f b hj->v∉f b hk)/\(∀ e:S.St,(f b e).Nodup)/\(∀ e:S.St,f b e≠[]->q5 c e.1.1∈kc)/\(∀ e:S.St,∀ v∈f b e,v∈ql Q ωx (q5 (qn L W Q p) (q5 c e.1.1))/\(some v:Z)∉st.2/\v∈qb L W ωx p):=by
   intro b;refine⟨?_,?_,?_,?_⟩
   . rintro⟨h6,kx⟩ ⟨h9,j₂⟩ o v hd hF;by_cases hz:h6=h9;{subst hz;have kk:kx≠ j₂:=λ h=>o (An rfl h);dsimp only[f] at hd hF;split_ifs at hd with hh;{simp only[hh,↓reduceIte,AS] at hd hF;have he:s(u,some v)∈F:=B7.mpr ⟨h6,hh,A5.mpr ⟨v,Ag.mpr hd.1,rfl⟩⟩;have h1:=hd.2;have h2:=hF.2;simp only[he,↓reduceDIte,DB] at h1 h2;exact kk (AP.inj (h1.symm.trans h2))};{cases hd}};{dsimp only[f] at hd hF;split_ifs at hd with h1<;>split_ifs at hF with h2;{exact hg h6 h9 hz v (AS.mp hd).1 (AS.mp hF).1};{cases hF};{cases hd};{cases hd}}
   {rintro⟨z,j⟩;dsimp only[f];split_ifs;{exact (wY (wG Q ωx _) st.2 (qh Q ρ)).filter _};{exact H8}};{rintro⟨z,j⟩ o;dsimp only[f] at o;split_ifs at o with hh;{exact (C.mp hh).2};{exact Di rfl o}};{rintro⟨z,j⟩ v hv;dsimp only[f] at hv;split_ifs at hv with hh;{have k2:=(AS.mp hv).1;have hm:=qW k2;have k3:q5 c z.1∈kc:=(C.mp hh).2;have k4:q5 (qn L W Q p) (q5 c z.1)∈qE L W Q p:=(by have:=(qR L W Q (0,p.2) (q5 c z.1) p.1).mpr k3;simpa using this);exact⟨hm.1,hm.2,qX (by omega) k4 hm.1⟩};{cases hv}}
  have hP:∀ b:↥F->W0 (I Mc),(st.2∪(U:F0 S.St).biUnion λ e=>(f b e).toFinset.image some).card <=st.2.card+∑ e:S.St,(f b e).length:=λ b=>zA st.2 (f b);refine⟨?_,?_,?_,?_⟩
  .
   intro l hJ;unfold qD;refine⟨(hc l hJ).1,λ b=>?_⟩;dsimp only;split_ifs with kp
   .
    exact⟨⟨AC.mpr ⟨n,h5⟩,AD _ _,Finset.Subset.refl _,λ v _ o hK=>by simp[AL,o,hK],by dsimp only;omega,λ _ h=>by cases h⟩,
     (hc l hJ).2⟩
   .
    let h3:=∑ e:S.St,(f b e).length;let q:F0 Z:=(U:F0 S.St).biUnion λ e=>(f b e).toFinset.image some;let k:qy:=(insert u st.1,st.2∪q);have kF:h3<=bg:=Ng.mp kp;have kv:k.2.card<=st.2.card+h3:=hP b;have hs:k.1⊆k.2:=AC.mpr ⟨B1 _ n,h5.trans B3⟩;have hy:∀ e∈g,∀ v∈f b e,(some v:Z)∈k.2/\(some v:Z)∉k.1/\v∈qb L W ωx p:=(by intro e _ v hv;have hp:=(a b).2.2.2 e v hv;refine⟨D1 _ (B7.mpr ⟨e,T0 e,A5.mpr ⟨v,Ag.mpr hv,rfl⟩⟩),?_,hp.2.2⟩;simp only[k,AL,not_or];exact⟨λ h=>hp.2.1 (h ▸ n),λ h=>hp.2.1 (h5 h)⟩);have hA:=wX hQ hM hb hU kd c (f b) g h7 (λ hj _ hk _ o=>(a b).1 hj hk o) (λ e _=>(a b).2.1 e) (λ e _=>(a b).2.2.1 e) (bg-h3) k hs hy;refine qs.bind (hA.1 (l∪F) (hc l hJ).2) λ hO hR kH h8 kh=>?_
    cases hO with
    | none=>
     refine⟨⟨h8.1,(AD u st.1).trans h8.2.1,B3.trans h8.2.2.1,λ v hv o hK=>h8.2.2.2.1 v (B1 _ hv) (λ e _ w hw hI=>(a b).2.2.2 e w hw |>.2.1 (hI ▸ hv)) (by simp[k,AL,o,hK]),
      by dsimp only;have hV:hR.2.card<=k.2.card+(bg-h3):=h8.2.2.2.2.1;omega,λ _ h=>by cases h⟩,kh⟩
    | some ch=>
     have y:=h8.2.2.2.2.2 ch rfl;refine⟨⟨h8.1,(AD u st.1).trans h8.2.1,B3.trans h8.2.2.1,λ v hv o hK=>h8.2.2.2.1 v (B1 _ hv) (λ e _ w hw hI=>(a b).2.2.2 e w hw |>.2.1 (hI ▸ hv)) (by simp[k,AL,o,hK]),
      by dsimp only;have hV:hR.2.card<=k.2.card+(bg-h3):=h8.2.2.2.2.1;omega,λ hS hT=>?_⟩,kh⟩
     injection hT with k7;subst k7;refine⟨rfl,rfl,?_⟩;dsimp only;have hH:g.toFinset=U:=(by ext e;simp[g]);have k0:∑ e:S.St,((ch e).map q7.tST).length=h3:=(by refine Ac rfl λ e _=>?_;rw[Dl,(y.2.1 e (m e)).1]);have k6:∑ e∈g.toFinset,((ch e).map λ t=>qq d t.tST).sum=∑ e:S.St,(((ch e).map q7.tST).map (qq d)).sum:=by rw[hH];refine Ac rfl λ e _=>by rw[Kl];rfl
     have kl:qq (d+1) (q7.node u c ch).tST=h3+∑ e∈g.toFinset,((ch e).map λ t=>qq d t.tST).sum:=(by dsimp only[q7.tST,qq,sT.node];rw[AO,k0,<- k6]);have hV:hR.2.card≤ k.2.card+∑ e∈g.toFinset,((ch e).map λ t=>qq d t.tST).sum:=y.2.2;omega
  .
   unfold qD;refine⟨λ e he=>?_,λ b=>?_⟩
   .
    rcases B7.mp he with⟨z,hz,kb⟩;rcases A5.mp kb with⟨v,hv,rfl⟩;rcases hE with⟨w,hw,rfl⟩;have k3:q5 c z.1∈kc:=(C.mp hz).2;have k4:q5 (qn L W Q p) (q5 c z.1)∈qE L W Q p:=(by have:=(qR L W Q (0,p.2) (q5 c z.1) p.1).mpr k3;simpa using this);exact⟨v,qX (by omega) k4 (qW (Ag.mp hv)).1,
     GN ⟨w,hw,M1⟩⟩
   {dsimp only;split_ifs with kp;{trivial};{let q:F0 Z:=(U:F0 S.St).biUnion λ e=>(f b e).toFinset.image some;let k:qy:=(insert u st.1,st.2∪q);have hs:k.1⊆k.2:=AC.mpr ⟨B1 _ n,h5.trans B3⟩;have hy:∀ e∈g,∀ v∈f b e,(some v:Z)∈k.2/\(some v:Z)∉k.1/\v∈qb L W ωx p:=(by intro e _ v hv;have hp:=(a b).2.2.2 e v hv;refine⟨D1 _ (B7.mpr ⟨e,T0 e,A5.mpr ⟨v,Ag.mpr hv,rfl⟩⟩),?_,hp.2.2⟩;simp only[k,AL,not_or];exact⟨λ h=>hp.2.1 (h ▸ n),λ h=>hp.2.1 (h5 h)⟩);have hA:=wX hQ hM hb hU kd c (f b) g h7 (λ hj _ hk _ o=>(a b).1 hj hk o) (λ e _=>(a b).2.1 e) (λ e _=>(a b).2.2.1 e) (bg-∑ e:S.St,(f b e).length) k hs hy;exact q3.IS.bind hA.2.1 (λ⟨r,_⟩=>by cases r<;>trivial)}}
  .
   intro ha;dsimp only;intro hS hT;let b:↥F->W0 (I Mc):=ks (λ e=>ha e.1);let h3:=∑ e:S.St,(f b e).length;let q:F0 Z:=(U:F0 S.St).biUnion λ e=>(f b e).toFinset.image some;let k:qy:=(insert u st.1,st.2∪q);have k1:(qD hQ hM L W ρ hb ωx p (d+1) bg u c st).eval ha=
    (if bg< h3 then q3.ret (none,(insert u st.1,st.2))
     else (qG hQ hM hq c (f b) (bg-h3) g k).bind λ⟨hO,hR⟩=>match hO with | none=>q3.ret (none,hR) | some ch=>q3.ret (some (q7.node u c ch),hR)).eval ha:=by
    unfold qD;exact jH ha
   rw[k1] at hT ⊢
   split_ifs at hT ⊢ with kp;{simp[q3.eval] at hT}
   .
    have hs:k.1⊆k.2:=AC.mpr ⟨B1 _ n,h5.trans B3⟩;have hy:∀ e∈g,∀ v∈f b e,(some v:Z)∈k.2/\(some v:Z)∉k.1/\v∈qb L W ωx p:=(by intro e _ v hv;have hp:=(a b).2.2.2 e v hv;refine⟨D1 _ (B7.mpr ⟨e,T0 e,A5.mpr ⟨v,Ag.mpr hv,rfl⟩⟩),?_,hp.2.2⟩;simp only[k,AL,not_or];exact⟨λ h=>hp.2.1 (h ▸ n),λ h=>hp.2.1 (h5 h)⟩);have hA:=wX hQ hM hb hU kd c (f b) g h7 (λ hj _ hk _ o=>(a b).1 hj hk o) (λ e _=>(a b).2.1 e) (λ e _=>(a b).2.2.1 e) (bg-h3) k hs hy;have h8:=(hA.1 ∅ (by simp[qN])).ePt ha;rw[q3.eBd] at hT ⊢
    rcases hr2:(qG hQ hM hq c (f b) (bg-h3) g k).eval ha with⟨o2,hR⟩;dsimp only[hq] at hr2 hT ⊢
    simp only[hr2] at h8 hT ⊢
    cases o2 with
    | none=>simp[q3.eval] at hT
    | some ch=>
     dsimp only[q3.eval] at hT ⊢
     have k7:hS=q7.node u c ch:=(by simpa using hT.symm);subst k7;have y:=h8.2.2.2.2.2 ch rfl;refine⟨ho,λ e t ht=>?_⟩;rcases DT ht with⟨i,hi,rfl⟩;have ky:=(y.2.1 e (m e)).1;have hi2:i<(f b e).length:=(by omega);have hW:=(y.2.1 e (m e)).2 i hi hi2;let w:=(f b e)[i]'hi2;have h0:w∈f b e:=F4 _;have hB:=(a b).2.2.2 e w h0;have hX:(some w:Z)∈k.2:=(hy e (m e) w h0).1;have hY:0< ha s(u,some w)/\ha s(u,some w)<=S.dc e/(R*(ρ:J)):=(by rcases e with⟨z,j⟩;dsimp only[f] at h0;split_ifs at h0 with hh;{have hf:=(AS.mp h0).2;have kC:s(u,some w)∈F:=B7.mpr ⟨z,hh,A5.mpr ⟨w,Ag.mpr (AS.mp h0).1,rfl⟩⟩;simp only[kC,↓reduceDIte,DB,b,ks] at hf;have k8:=(wC (by omega) hb j (ha s(u,some w))).mp hf;have km:0<=(j.1:J)*(8/((Mc:J)*R*(ρ:J))):=(by have:(0:J)<(Mc:J):=(by exact_mod_cast (by omega:0< Mc));have:(0:J)<(ρ:J):=hb;positivity);refine⟨GJ km k8.1,k8.2.trans_eq ?_⟩;simp only[S,q0];ring};{cases h0});have hC:=hA.2.2.1 ha ch (by rw[hr2]) e (m e) ((ch e)[i]'hi) (F4 hi);rw[hr2] at hC;refine⟨w,hW.1,hW.2,hB.2.1,h8.2.2.1 hX,hB.1,hY.1,hY.2,?_⟩;exact hC.mono_anc hQ hM (AC.mpr ⟨hX,B3⟩) (Finset.Subset.refl _) (λ _ h _=>h)
  {exact eW hQ hM hb hU kd bg u c st h5 n hn ho hE}
def qI {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) (L W:O) (b:A) (hρ:0< b) (a:q4) (p:O×V) (d bg:O) (WF:F (sT (q0 Q Mc hQ hM).St d)) (c_rel:V×V):X O->qy->q3 (W0 (O×q7 (q0 Q Mc hQ hM).St d)×qy)
 | [],st=>q3.ret (none,st)
 | r::rs,st=>
  (qD hQ hM L W b hρ a p d bg (some r) c_rel st).bind λ⟨res,st1⟩=>match res with
   | some T_v=>
    if T_v.tST∈WF then q3.ret (some (r,T_v),st1)
    else qI hQ hM L W b hρ a p d bg WF c_rel rs st1
   | none=>qI hQ hM L W b hρ a p d bg WF c_rel rs st1
lemma wB {Q Mc:O} (w:10<=Q) (y:10<=Mc) {L W:O} {ρ:A} (m:0<ρ) {ωx:q4} (hH:CX ωx) {p:O×V} {d bg:O} (WF:F (sT (q0 Q Mc w y).St d)) {c:V×V} (ho:c∈qc L W Q) (h8:∀ T∈WF,wp w y (qc L W Q) d c T/\qq d T≤ bg):∀(g:X O) (hy:g.Nodup) (n:qy),n.1⊆n.2->(∀ r∈g,(some r:Z)∈n.2/\(some r:Z)∉n.1/\r∈qb L W ωx p)->(∀ q,qN n.1 q->qs (λ z hb=>hb.1⊆hb.2/\n.1⊆hb.1/\n.2⊆hb.2/\(∀ v∈n.2,(∀ r∈g,v≠ some r)->v∉n.1->v∉hb.1)/\hb.2.card<=n.2.card+g.length*bg/\(∀ r j,z=some (r,j)->r∈g/\j.rVt=some r/\j.rCl=c/\j.tST∈WF)) q (qI w y L W ρ m ωx p d bg WF c g n))/\(qI w y L W ρ m ωx p d bg WF c g n).IS (w5 L W ωx p)/\(∀ h3 r j,(qI w y L W ρ m ωx p d bg WF c g n).eval h3=(some (r,j),((qI w y L W ρ m ωx p d bg WF c g n).eval h3).2)->r∈g/\j.tST∈WF/\j.rVt=some r/\j.rCl=c/\j.Vl w y L W ρ ωx h3 p n.2 ((qI w y L W ρ m ωx p d bg WF c g n).eval h3).2.1 ((qI w y L W ρ m ωx p d bg WF c g n).eval h3).2.2)/\(∀(Kn:O) (i:J),0≤ i->i≤1->PF L W Q Kn ωx p->qh Q ρ+n.2.card+g.length*bg<=Kn->E i≤∑ T∈WF,qM w y (qc L W Q) ρ d c T->(qI w y L W ρ m ωx p d bg WF c g n).prob (λ x=>x.1=none) <=E ((1-i)^g.length)):=by
 let S:=q0 Q Mc w y;intro g
 induction g with
 | nil=>
  intro _ n hj _;refine⟨λ q hu=>⟨⟨hj,Finset.Subset.refl _,Finset.Subset.refl _,λ _ _ _ h=>h,by simp,λ _ _ h=>by cases h⟩,hu⟩,
   trivial,λ _ _ _ h=>by simp[qI,q3.eval] at h,
   λ _ _ _ _ _ _ _=>by simp[qI,q3.prob]⟩
 | cons r rs ha=>
  intro hy n hj hc;have hnd':=GT.mp hy;have hr:=hc r (Ak);have h1:=jj w y m hH d bg (some r) c n hj hr.1 hr.2.1 ho ⟨r,hr.2.2,rfl⟩;have h9:∀ {z k},ew w y d bg (some r) c n z k->∀ r'∈rs,(some r':Z)∈k.2/\(some r':Z)∉k.1/\r'∈qb L W ωx p:=(by intro z k e r' he;have h0:=hc r' (A7 _ he);have u:(some r':Z)≠ some r:=λ h=>hnd'.1 (AP.inj h ▸ he);exact⟨e.2.2.1 h0.1,e.2.2.2.1 _ h0.1 u h0.2.1,h0.2.2⟩);refine⟨?_,?_,?_,?_⟩
  .
   intro q hu;unfold qI;refine qs.bind (h1.1 q hu) λ z k hC e hk=>?_;have l:=ha hnd'.2 k e.1 (h9 e)
   cases z with
   | none=>
    refine (l.1 hC hk).mono λ a hG s=>
     ⟨s.1,e.2.1.trans s.2.1,e.2.2.1.trans s.2.2.1,λ v hv u h4=>s.2.2.2.1 v (e.2.2.1 hv) (λ r' he=>u r' (A7 _ he)) (e.2.2.2.1 v hv (u r (Ak)) h4),by simp only[AZ,H3,Bf];have:=e.2.2.2.2.1;have:=s.2.2.2.2.1;omega,
      λ r' j h=>⟨A7 _ (s.2.2.2.2.2 r' j h).1,(s.2.2.2.2.2 r' j h).2⟩⟩
   | some j=>
    dsimp only;split_ifs with h7;{refine⟨⟨e.1,e.2.1,e.2.2.1,λ v hv u h4=>e.2.2.2.1 v hv (u r Ak) h4,by simp only[AZ,H3,Bf];have:=e.2.2.2.2.1;omega,λ r' T' h=>?_⟩,hk⟩;injection h with hs;rcases DW.inj hs with⟨rfl,rfl⟩;exact⟨Ak,(e.2.2.2.2.2 j rfl).1,(e.2.2.2.2.2 j rfl).2.1,h7⟩}
    .
     refine (l.1 hC hk).mono λ a hG s=>
      ⟨s.1,e.2.1.trans s.2.1,e.2.2.1.trans s.2.2.1,λ v hv u h4=>s.2.2.2.1 v (e.2.2.1 hv) (λ r' he=>u r' (A7 _ he)) (e.2.2.2.1 v hv (u r Ak) h4),by simp only[AZ,H3,Bf];have:=e.2.2.2.2.1;have:=s.2.2.2.2.1;omega,
       λ r' j h=>⟨A7 _ (s.2.2.2.2.2 r' j h).1,(s.2.2.2.2.2 r' j h).2⟩⟩
  .
   unfold qI;refine qs.iSB (h1.1 ∅ (by simp[qN])) h1.2.1 λ z k e=>?_
   cases z with
   | none=>exact (ha hnd'.2 k e.1 (h9 e)).2.1
   | some j=>dsimp only;split_ifs<;>[trivial;exact (ha hnd'.2 k e.1 (h9 e)).2.1]
  .
   intro h3 r' j t;have e:=(h1.1 ∅ (by simp[qN])).ePt h3;dsimp only[qI] at t ⊢
   rw[q3.eBd] at t ⊢
   rcases hr1:(qD w y L W ρ m ωx p d bg (some r) c n).eval h3 with⟨o1,k⟩;simp only[hr1] at e t ⊢
   have l:=ha hnd'.2 k e.1 (h9 e)
   cases o1 with
   | none=>have h2:=l.2.2.1 h3 r' j t;exact⟨A7 _ h2.1,h2.2.1,h2.2.2.1,h2.2.2.2.1,h2.2.2.2.2.mono_anc w y e.2.2.1 (Finset.Subset.refl _) (λ _ h _=>h)⟩
   | some T1=>
    dsimp only at t ⊢
    split_ifs at t ⊢ with h7
    .
     dsimp only[q3.eval] at t ⊢
     have hs:=(DW.inj t).1;injection hs with hw;rcases DW.inj hw with⟨rfl,rfl⟩;exact⟨Ak,h7,(e.2.2.2.2.2 T1 rfl).1,(e.2.2.2.2.2 T1 rfl).2.1,by have hv:=h1.2.2.1 h3 T1 (by rw[hr1]);rwa[hr1] at hv⟩
    {have h2:=l.2.2.1 h3 r' j t;exact⟨A7 _ h2.1,h2.2.1,h2.2.2.1,h2.2.2.2.1,h2.2.2.2.2.mono_anc w y e.2.2.1 (Finset.Subset.refl _) (λ _ h _=>h)⟩}
  .
   intro Kn i hp0 hp1_le hfull hK hsum_win
   let f:W0 (q7 S.St d)×qy->Prop:=λ x=>match x.1 with | some j=>j.tST∈WF | none=>False
   have hg:E i<=(qD w y L W ρ m ωx p d bg (some r) c n).prob f:=by
    refine hsum_win.trans ?_;have hh:∑ T∈WF,(qD w y L W ρ m ωx p d bg (some r) c n).prob (λ x=>x.1.map q7.tST=some T)=(qD w y L W ρ m ωx p d bg (some r) c n).prob f:=by
     have hz:∀(pr:q3 (W0 (q7 S.St d)×qy)),∑ T∈WF,pr.prob (λ x=>x.1.map q7.tST=some T)=pr.prob f:=by
      intro pr;induction pr with
      | ret x=>
       rcases x with⟨o,hb⟩;cases o with
       | none=>simp[q3.prob,f]
       | some j=>simp only[q3.prob,MN,AP.injEq,f];by_cases hm:j.tST∈WF;{rw[Fl hm,KC j.tST];{simp};{intro T _ u;simp[u.symm]};{intro h4;exact Di hm h4}};{rw[F6 hm];refine Finset.sum_eq_zero λ T hT=>?_;have u:j.tST≠ T:=λ h=>hm (h ▸ hT);simp[u]}
      | query F' γ obs hobs next ihp=>simp only[q3.prob];rw[Lg];refine Ac rfl λ b _=>?_;rw[<- Ar,ihp b]
     exact hz _
    rw[<- hh];refine Am λ T hT=>?_;have hF:qh Q ρ+n.2.card+bg<=Kn:=(by simp only[AZ,H3,Bf] at hK;omega);rw[h1.2.2.2 Kn hfull hF T (h8 T hT).1 (h8 T hT).2]
   have hE:(qD w y L W ρ m ωx p d bg (some r) c n).prob (λ x=>¬ f x) <=E (1-i):=(by have hA:=q3.prob_add_compl (qD w y L W ρ m ωx p d bg (some r) c n) f;have hd:E i+E (1-i)=1:=(by rw[<- Bx hp0 (by linarith)];norm_num);by_contra hlt;push Not at hlt;have hp:=ENNReal.add_lt_add_of_le_of_lt D6 hg hlt;rw[hA,hd] at hp;exact lt_irrefl 1 hp);unfold qI;have hi:∀(pr:q3 (W0 (q7 (q0 Q Mc w y).St d)×qy)) (q:F (Dp Z)),qs (ew w y d bg (some r) c n) q pr->
    (pr.bind λ⟨z,k⟩=>match z with
     | some j=>if j.tST∈WF then q3.ret (some (r,j),k)
      else qI w y L W ρ m ωx p d bg WF c rs k
     | none=>qI w y L W ρ m ωx p d bg WF c rs k).prob (λ x=>x.1=none) <=
    pr.prob (λ x=>¬ f x)*E ((1-i)^rs.length):=by
    intro pr;induction pr with
    | ret x=>
     intro av hx;rcases x with⟨z,k⟩;have e:=hx.1;have l:=ha hnd'.2 k e.1 (h9 e);have hB:qh Q ρ+k.2.card+rs.length*bg<=Kn:=(by simp only[AZ,H3,Bf] at hK;have:=e.2.2.2.2.1;omega)
     cases z with
     | none=>simp only[q3.bind,q3.prob,f,not_false_eq_true,↓reduceIte,Bf];exact l.2.2.2 Kn i hp0 hp1_le hfull hB hsum_win
     | some j=>by_cases h7:j.tST∈WF;{simp[q3.bind,q3.prob,f,h7]};{simp only[q3.bind,q3.prob,f,h7,not_false_eq_true,↓reduceIte,Bf];exact l.2.2.2 Kn i hp0 hp1_le hfull hB hsum_win}
    | query F' γ obs hobs next ihp=>intro av hx;simp only[q3.bind,q3.prob,Bk];refine Am λ b _=>?_;rw[AA];gcongr;exact ihp b (av∪F') (hx.2 b)
   have ht:=hi _ ∅ (h1.1 ∅ (by simp[qN]));refine ht.trans ?_
   calc
    _<=E (1-i)*E ((1-i)^rs.length):=by gcongr
    _ = E ((1-i)*(1-i)^rs.length):=(Ab (by linarith)).symm
    _ = E ((1-i)^(r::rs).length):=by simp[pow_succ']
def qQ (H:O) (s:I 3):V:=match s with
 | 0=>0
 | 1=>-(H:V)
 | 2=>(H:V)
def w2 (L W Q:O) (p:O×V):V×V:=q5 (qn L W Q p) ((L:V)*(Q:V)-1,((W/2:O):V)*(Q:V))
def wj (L W Q:O) (p:O×V):V×V:=q5 (qn L W Q p) ((L:V)*(Q:V)-1,-((W/2:O):V)*(Q:V))
def wg (L W Q:O) (ωx:q4) (p:O×V) (vs:Z) (s:I 3):Prop:=(p.1=0/\vs=none/\s=0/\p.2=0)\/(1≤ p.1/\s=1/\∃ w∈qb L W ωx (p.1-1,p.2-1),vs=some w/\q6 ωx w∈qa Q (w2 L W Q (p.1-1,p.2-1)))\/(1≤ p.1/\s=2/\∃ w∈qb L W ωx (p.1-1,p.2+1),vs=some w/\q6 ωx w∈qa Q (wj L W Q (p.1-1,p.2+1)))
lemma zp {Q:O} (hQ:10<=Q) {c₁ c₂:V×V} (hx:|c₂.1-c₁.1|<=(Q/2:O)) (hy:|c₂.2-c₁.2|<=(Q/2:O)) (k:c₂.1=c₁.1\/c₂.2=c₁.2) {c d:D} (l:c∈qa Q c₁) (m:d∈qa Q c₂):dist c d<1:=by
 have f:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q));let h:J:=1/(Q:J);have r:0< h:=(by dsimp only[h];positivity);have s:h<=1/10:=(by dsimp only[h];rw[one_div_le_one_div f (by norm_num)];exact_mod_cast hQ);have n:((Q/2:O):J)*h<=1/2:=(by dsimp only[h];rw[BL,BT f];have o:2*(Q/2)<=Q:=Nl Q 2;have hr:2*((Q/2:O):J)<=(Q:J):=(by exact_mod_cast o);linarith);rcases l with⟨v,w,z,h0⟩;rcases m with⟨h3,h4,h5,h6⟩;have e:∀(a b:V) (x y:J),(a:J)*h≤ x->x<((a:J)+1)*h->(b:J)*h<=y->y<((b:J)+1)*h->|y-x|<=((|b-a|:V):J)*h+h:=(by intro a b x y hc hd he hf;have i:y-x<=((b:J)-(a:J))*h+h:=(by linarith);have h2:x-y<=((a:J)-(b:J))*h+h:=(by linarith);have h8:((b:J)-(a:J))<=((|b-a|:V):J):=(by have:((b-a:V):J)<=((|b-a|:V):J):=Lr.mpr (le_abs_self (b-a));simpa using this);have h9:((a:J)-(b:J))<=((|b-a|:V):J):=(by have t:a-b<=|b-a|:=(by have:a-b=-(b-a):=(by ring);rw[this];exact neg_le_abs (b-a));have:((a-b:V):J)<=((|b-a|:V):J):=Lr.mpr t;simpa using this);rw[BS];constructor<;>nlinarith);have p:=e c₁.1 c₂.1 (c 0) (d 0) v w h3 h4;have q:=e c₁.2 c₂.2 (c 1) (d 1) z h0 h5 h6;have j:dist c d=K ((d 0-c 0)^2+(d 1-c 1)^2):=(by rw[dist_comm,dist_eq_norm,AK];simp[Bw,Au,DF]);rw[j];have g:(d 0-c 0)^2+(d 1-c 1)^2<1:=(by rcases k with u | hy0;{have hdx':|d 0-c 0|<=1/10:=(by rw[u,M6,abs_zero] at p;norm_num at p;linarith);have ha:((|c₂.2-c₁.2|:V):J)<=((Q/2:O):J):=(by have i:((|c₂.2-c₁.2|:V):J)<=(((Q/2:O):V):J):=Lr.mpr hy;rw[Ds] at i;exact i);have hdy':|d 1-c 1|<=6/10:=(by nlinarith);have i:(d 0-c 0)^2<=(1/10:J)^2:=(by rw[<- DF];exact FF (by linarith[AJ (d 0-c 0)]) hdx');have h2:(d 1-c 1)^2<=(6/10:J)^2:=(by rw[<- DF];exact FF (by linarith[AJ (d 1-c 1)]) hdy');nlinarith};{have hdy':|d 1-c 1|<=1/10:=(by rw[hy0,M6,abs_zero] at q;norm_num at q;linarith);have hb:((|c₂.1-c₁.1|:V):J)<=((Q/2:O):J):=(by have i:((|c₂.1-c₁.1|:V):J)<=(((Q/2:O):V):J):=Lr.mpr hx;rw[Ds] at i;exact i);have hdx':|d 0-c 0|<=6/10:=(by nlinarith);have i:(d 0-c 0)^2<=(6/10:J)^2:=(by rw[<- DF];exact FF (by linarith[AJ (d 0-c 0)]) hdx');have h2:(d 1-c 1)^2<=(1/10:J)^2:=(by rw[<- DF];exact FF (by linarith[AJ (d 1-c 1)]) hdy');nlinarith})
 calc
  K ((d 0-c 0)^2+(d 1-c 1)^2)< K 1:=L3 (by positivity) g
  _ = 1:=Ni
def wd (c:O) (a b:V):X V:=
 let m:O:=(b-a).natAbs/c
 if a<=b then (Bs λ k:I m=>a+((k.1+1:O):V)*(c:V))++ [b]
 else (Bs λ k:I m=>a-((k.1+1:O):V)*(c:V))++ [b]
lemma zm (c:O) (a b:V):wd c a b≠[]:=by unfold wd;split_ifs<;>simp
lemma jr (c:O) (a b:V):(wd c a b).getLast (zm c a b)=b:=by unfold wd;split_ifs<;>simp
lemma jB (c:O) (a b:V):(wd c a b).length=(b-a).natAbs/c+1:=by unfold wd;split_ifs<;>simp
lemma em {c:O} (n:0< c) (a b x:V) (i:x∈wd c a b):min a b<=x/\x<=max a b:=by unfold wd at i;split_ifs at i with h;{rw[min_eq_left h,max_eq_right h];rcases DA.mp i with l | h2;{rcases Bu.mp l with⟨k,rfl⟩;have e:((k.1+1:O):V)*(c:V)<=b-a:=(by have j:k.1+1<=(b-a).natAbs/c:=k.isLt;have d:(k.1+1)*c<=(b-a).natAbs:=(Dn c j).trans (HL _ _);have:((k.1+1:O):V)*(c:V)<=((b-a).natAbs:V):=(by exact_mod_cast d);rwa[DI (by omega)] at this);have f:(0:V)<=((k.1+1:O):V)*(c:V):=(by positivity);omega};{simp only[MG] at h2;subst h2;omega}};{have g:b<=a:=(by omega);rw[min_eq_right g,max_eq_left g];rcases DA.mp i with l | h2;{rcases Bu.mp l with⟨k,rfl⟩;have e:((k.1+1:O):V)*(c:V)<=a-b:=(by have j:k.1+1<=(b-a).natAbs/c:=k.isLt;have d:(k.1+1)*c<=(b-a).natAbs:=(Dn c j).trans (HL _ _);have:((k.1+1:O):V)*(c:V)<=((b-a).natAbs:V):=(by exact_mod_cast d);have m:((b-a).natAbs:V)=a-b:=(by rw[show (b-a).natAbs=(a-b).natAbs by omega,DI (by omega)]);linarith);have f:(0:V)<=((k.1+1:O):V)*(c:V):=(by positivity);omega};{simp only[MG] at h2;subst h2;omega}}
lemma ee {c:O} (hs:0< c) (a b:V):∀ i (hi:i<(wd c a b).length),|(wd c a b)[i]'hi-(if r:i=0 then a else (wd c a b)[i-1]'(by omega))|<=(c:V):=by intro i hi;let m:=(b-a).natAbs/c;have s:(wd c a b).length=m+1:=jB c a b;have n:i< m+1:=(by rwa[<- s]);unfold wd;split_ifs with h5;{have e:∀ j (y:j< m+1),((Bs λ k:I m=>a+((k.1+1:O):V)*(c:V))++ [b])[j]'(by rw[KX,Ba,Md];exact y)=if hlt:j< m then a+((j+1:O):V)*(c:V) else b:=(by intro j y;by_cases hlt:j< m;{rw[K7 (by rw[Ba];exact hlt),MQ,FK hlt]};{have o:j=m:=(by omega);subst o;rw[K1 (by rw[Ba]),HI hlt];simp});rw[e i n];by_cases r:i=0;{subst r;simp only[↓reduceDIte];by_cases hm:0< m;{rw[FK hm];push_cast;simp[Bl (HV c)]};{rw[HI hm];have g:(b-a).natAbs< c:=(by have:m=0:=(by omega);exact (MD.mp this).resolve_left (by omega));have t:b-a<=(c:V):=(by have:((b-a).natAbs:V)<=(c:V):=(by exact_mod_cast g.le);rwa[DI (by omega)] at this);rw[Bl (by omega)];exact t}};{rw[HI r,e (i-1) (by omega)];have d:i-1< m:=(by omega);rw[FK d];by_cases hi_m:i< m;{rw[FK hi_m];have h:(a+((i+1:O):V)*(c:V))-(a+((i-1+1:O):V)*(c:V))=(c:V):=(by have:i-1+1=i:=(by omega);rw[this];push_cast;ring);rw[h,Bl (HV c)]};{rw[HI hi_m];have l:i=m:=(by omega);subst l;have u:(b-a).natAbs-m*c< c:=(by have v:=Nb (b-a).natAbs c;have z:=MM (b-a).natAbs hs;have w:m*c=c*((b-a).natAbs/c):=L7 _ _;omega);have p:(m:V)*(c:V)<=b-a:=(by have v:m*c<=(b-a).natAbs:=HL _ _;have:(m:V)*(c:V)<=((b-a).natAbs:V):=(by exact_mod_cast v);rwa[DI (by omega)] at this);have q:m-1+1=m:=(by omega);rw[q];have f:b-(a+(m:V)*(c:V))<=(c:V):=(by have:(b-a).natAbs<=m*c+c:=(by omega);have z:((b-a).natAbs:V)<=(m:V)*(c:V)+(c:V):=(by exact_mod_cast this);rw[DI (by omega)] at z;linarith);rw[Bl (by linarith)];exact f}}};{have h4:b< a:=(by omega);have e:∀ j (y:j< m+1),((Bs λ k:I m=>a-((k.1+1:O):V)*(c:V))++ [b])[j]'(by rw[KX,Ba,Md];exact y)=if hlt:j< m then a-((j+1:O):V)*(c:V) else b:=(by intro j y;by_cases hlt:j< m;{rw[K7 (by rw[Ba];exact hlt),MQ,FK hlt]};{have o:j=m:=(by omega);subst o;rw[K1 (by rw[Ba]),HI hlt];simp});rw[e i n];by_cases r:i=0;{subst r;simp only[↓reduceDIte];by_cases hm:0< m;{rw[FK hm];push_cast;simp[Nq,Bl (HV c)]};{rw[HI hm];have g:(b-a).natAbs< c:=(by have:m=0:=(by omega);exact (MD.mp this).resolve_left (by omega));have x:((b-a).natAbs:V)=a-b:=(by rw[show (b-a).natAbs=(a-b).natAbs by omega,DI (by omega)]);have t:a-b<=(c:V):=(by have:((b-a).natAbs:V)<=(c:V):=(by exact_mod_cast g.le);linarith);rw[NL (by omega)];omega}};{rw[HI r,e (i-1) (by omega)];have d:i-1< m:=(by omega);rw[FK d];by_cases hi_m:i< m;{rw[FK hi_m];have h:(a-((i+1:O):V)*(c:V))-(a-((i-1+1:O):V)*(c:V))=-(c:V):=(by have:i-1+1=i:=(by omega);rw[this];push_cast;ring);rw[h,Nq,Bl (HV c)]};{rw[HI hi_m];have l:i=m:=(by omega);subst l;have u:(b-a).natAbs-m*c< c:=(by have v:=Nb (b-a).natAbs c;have z:=MM (b-a).natAbs hs;have w:m*c=c*((b-a).natAbs/c):=L7 _ _;omega);have x:((b-a).natAbs:V)=a-b:=(by rw[show (b-a).natAbs=(a-b).natAbs by omega,DI (by omega)]);have p:(m:V)*(c:V)<=a-b:=(by have v:m*c<=(b-a).natAbs:=HL _ _;have:(m:V)*(c:V)<=((b-a).natAbs:V):=(by exact_mod_cast v);linarith);have q:m-1+1=m:=(by omega);rw[q];have f:(a-(m:V)*(c:V))-b<=(c:V):=(by have:(b-a).natAbs<=m*c+c:=(by omega);have:((b-a).natAbs:V)<=(m:V)*(c:V)+(c:V):=(by exact_mod_cast this);linarith);rw[NL (by linarith)];linarith}}}
def qH (Q:O) (c₁ c₂:V×V):X (V×V):=(wd (Q/2) c₁.1 c₂.1).map (λ x=>(x,c₁.2))++(wd (Q/2) c₁.2 c₂.2).map (λ y=>(c₂.1,y))
lemma zW (Q:O) (c₁ c₂:V×V):qH Q c₁ c₂≠[]:=by unfold qH;simp[zm]
lemma js (Q:O) (c₁ c₂:V×V):(qH Q c₁ c₂).getLast (zW Q c₁ c₂)=c₂:=by simp[qH,zm,jr]
lemma jC (Q:O) (c₁ c₂:V×V):(qH Q c₁ c₂).length=(c₂.1-c₁.1).natAbs/(Q/2)+(c₂.2-c₁.2).natAbs/(Q/2)+2:=by unfold qH;simp[jB];omega
lemma eD (Q:O) (e c₁ c₂:V×V):(qH Q c₁ c₂).map (q5 e)=qH Q (q5 e c₁) (q5 e c₂):=by have f:∀(c:O) (a b d:V),(wd c a b).map (λ x=>d+x)=wd c (d+a) (d+b):=(by intro c a b d;unfold wd;have g:d+b-(d+a)=b-a:=(by ring);rw[g];split_ifs with h i;{simp only[Lu,KU,MH];congr 1;congr 1;funext k;dsimp only[HR];ring};{omega};{omega};{simp only[Lu,KU,MH];congr 1;congr 1;funext k;dsimp only[HR];ring});unfold qH;simp only[Lu,Kl,q5];congr 1;{rw[<- f,Kl];exact Mx λ _ _=>rfl};{rw[<- f,Kl];exact Mx λ _ _=>rfl}
lemma wF {L W Q:O} (i:10<=Q) {c₁ c₂:V×V} (e:c₁∈qc L W Q) (f:c₂∈qc L W Q):∀ c∈qH Q c₁ c₂,c∈qc L W Q:=by
 simp only[qc,AE,BI] at e f ⊢
 intro c d;unfold qH at d;rcases DA.mp d with h | hy;{rcases Dc.mp h with⟨x,a,rfl⟩;have g:=em (by omega:0< Q/2) c₁.1 c₂.1 x a;exact⟨⟨by omega,by omega⟩,e.2⟩};{rcases Dc.mp hy with⟨y,b,rfl⟩;have g:=em (by omega:0< Q/2) c₁.2 c₂.2 y b;exact⟨f.1,⟨by omega,by omega⟩⟩}
lemma eE {Q:O} (hQ:10<=Q) {X:O->D} {u:Z} {c₁ c₂:V×V} {a:X0 O} (ha:a.length=(qH Q c₁ c₂).length) (o:Bn X u∈qa Q c₁) (b:∀ i (hi:i< a.length),X (a[i]'hi)∈qa Q ((qH Q c₁ c₂)[i]'(by omega))):qA X u a:=by
 have l:∀ i (hi:i<(qH Q c₁ c₂).length),
  let g:=if v:i=0 then c₁ else (qH Q c₁ c₂)[i-1]'(by omega);let h:=(qH Q c₁ c₂)[i]'hi
  |h.1-g.1|<=(Q/2:O)/\|h.2-g.2|<=(Q/2:O)/\(h.1=g.1\/h.2=g.2):=by
  intro i hi;set e:=wd (Q/2) c₁.1 c₂.1;set ly:=wd (Q/2) c₁.2 c₂.2;have p:0< Q/2:=(by omega);have c:qH Q c₁ c₂=e.map (λ x=>(x,c₁.2))++ ly.map (λ y=>(c₂.1,y)):=rfl;have w:(qH Q c₁ c₂).length=e.length+ly.length:=(by rw[c,KX,Dl,Dl]);have d:∀ j (hj:j< e.length),(qH Q c₁ c₂)[j]'(by omega)=(e[j]'hj,c₁.2):=(by intro j hj;simp only[c];rw[K7 (by rw[Dl];exact hj),MX]);have f:∀ j (h6:e.length≤ j) (hj2:j<(qH Q c₁ c₂).length),(qH Q c₁ c₂)[j]'hj2=(c₂.1,ly[j-e.length]'(by omega)):=(by intro j h6 hj2;simp only[c];rw[K1 (by rw[Dl];exact h6),MX];simp only[Dl]);by_cases hix:i< e.length;{by_cases v:i=0;{subst v;simp only[↓reduceDIte,d 0 hix];exact⟨by simpa using ee p c₁.1 c₂.1 0 hix,by simp;omega,by simp⟩};{simp only[HI v,d i hix,d (i-1) (by omega)];exact⟨by simpa[v] using ee p c₁.1 c₂.1 i hix,by simp;omega,by simp⟩}};{have q:e.length<=i:=(by omega);have z:i-e.length< ly.length:=(by omega);have h4:0< e.length:=D8.mpr (zm (Q/2) c₁.1 c₂.1);have m:0< ly.length:=D8.mpr (zm (Q/2) c₁.2 c₂.2);have v:i≠0:=(by omega);by_cases hfirst:i=e.length;{subst hfirst;have h1:e[e.length-1]'(by omega)=c₂.1:=(by rw[<- Fi (zm (Q/2) c₁.1 c₂.1)];exact jr _ _ _);simp only[HI v,f e.length FB hi,d (e.length-1) (by omega),h1,Nat.sub_self];exact⟨by simp;omega,by simpa using ee p c₁.2 c₂.2 0 m,by simp⟩};{have h5:e.length<=i-1:=(by omega);have n:i-1-e.length=i-e.length-1:=(by omega);simp only[HI v,f i q hi,f (i-1) h5 (by omega),n];have s:i-e.length≠0:=(by omega);exact⟨by simp;omega,by simpa[s] using ee p c₁.2 c₂.2 (i-e.length) z,by simp⟩}}
 have h2:∀(k:O) (hk:k≤ a.length) (t:Z),Bn X t∈qa Q (if v:k=0 then c₁ else (qH Q c₁ c₂)[k-1]'(by omega))->qA X t (a.drop k):=by
  intro k
  induction hrem:a.length-k generalizing k with
  | zero=>intro hk t _;have:a.drop k=[]:=List.drop_eq_nil_iff.mpr (by omega);rw[this];trivial
  | succ r ih=>intro hk t h8;have hk_lt:k< a.length:=(by omega);rw[List.drop_eq_getElem_cons hk_lt];refine⟨?_,ih (k+1) (by omega) (by omega) (some (a[k]'hk_lt)) ?_⟩;{have hs:=l k (by omega);exact zp hQ hs.1 hs.2.1 hs.2.2 h8 (b k hk_lt)};{simpa[Bn] using b k hk_lt}
 simpa using h2 0 (Lo _) u o
lemma q7.eSP {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) {L W n:O} {h5:J}:∀(s:O) (x0 y0:J) (f:q7 (q0 Q Mc hQ hM).St (s*n)),|x0|<=5*K n->|y0|<=5*K n->qr (q0 Q Mc hQ hM) n h5 s x0 y0 f.tST->∃(g:X O) (h3:V×V),∀(ρ:A) (hi:0<ρ) (h:q4) (hj:CX h) (t:qu) (p:O×V) (o b a:F Z),f.Vl hQ hM L W ρ h t p o b a->Bn (q6 h) f.rVt∈qa Q (q5 (qn L W Q p) f.rCl)->g.length=s*n/\g.Nodup/\(∀ w∈g,(some w:Z)∉o/\(some w:Z)∈a/\w∈qb L W h p)/\qA (q6 h) f.rVt g/\qw t f.rVt g <=(s:J)*((n:J)*(q0 Q Mc hQ hM).m0+25*K n)/(R*(ρ:J))/\qe f.rVt g∈a/\qe f.rVt g∉b/\h3∈qc L W Q/\Bn (q6 h) (qe f.rVt g)∈qa Q (q5 (qn L W Q p) h3)/\|(h3.1:J)*(1/(Q:J))-((f.rCl.1:J)*(1/(Q:J))-x0+(s:J)*(n:J)*(q0 Q Mc hQ hM).a0)| <=5*K n/\|(h3.2:J)*(1/(Q:J))-((f.rCl.2:J)*(1/(Q:J))-y0+(s:J)*h5)| <=5*K n:=by
 let S:=q0 Q Mc hQ hM;have ha:∀(m d:O) (P:J->J->J->sT S.St m->Prop) (x y cost:J) (f:q7 S.St (d+m)),qK S P d x y cost f.tST->∃(g:X O) (sub:q7 S.St m) (x' y' h0:J),P x' y' h0 sub.tST/\∀(ρ:A) (hi:0<ρ) (h:q4) (hj:CX h) (t:qu) (p:O×V) (o b a:F Z),f.Vl hQ hM L W ρ h t p o b a->g.length=d/\g.Nodup/\(∀ w∈g,(some w:Z)∉o/\(some w:Z)∈a/\w∈qb L W h p)/\sub.Vl hQ hM L W ρ h t p (o∪g.toFinset.image some) b a/\sub.rVt=qe f.rVt g/\(sub.rCl.1:J)*(1/(Q:J))-(f.rCl.1:J)*(1/(Q:J))=x'-x/\(sub.rCl.2:J)*(1/(Q:J))-(f.rCl.2:J)*(1/(Q:J))=y'-y/\qw t f.rVt g<=(h0-cost)/(R*(ρ:J))/\(Bn (q6 h) f.rVt∈qa Q (q5 (qn L W Q p) f.rCl)->qA (q6 h) f.rVt g/\Bn (q6 h) sub.rVt∈qa Q (q5 (qn L W Q p) sub.rCl)):=by
  intro m d;induction d with
  | zero=>
   intro P x y cost f hex;refine⟨[],q7.cast (HO m) f,x,y,cost,by rw[q7.tSC];exact hex,
    λ ρ _ h _ t p o b a h7=>
    ⟨rfl,H8,by simp,by rw[q7.Vl.cast_iff];simpa using h7,
     by rw[q7.rVc];rfl,by rw[q7.rKc];ring,by rw[q7.rKc];ring,
     by simp[qw],λ hv=>⟨trivial,by rwa[q7.rVc,q7.rKc]⟩⟩⟩
  | succ d ih=>
   intro P x y cost f hex;have h8:d+1+m=(d+m)+1:=Dr d m;rcases hTeq:(q7.cast h8 f:q7 S.St ((d+m)+1)) with⟨v,c,ch⟩;have hk:f.rVt=v:=(by rw[<- q7.rVc h8,hTeq];rfl);have hs:f.rCl=c:=(by rw[<- q7.rKc h8,hTeq];rfl);dsimp only[qK] at hex;rw[<- q7.tSC h8,hTeq] at hex;rcases hex with⟨e,kB,hl,hu⟩;simp only[q7.tST,Dc] at hl;rcases hl with⟨hx,hy,rfl⟩;obtain⟨g,sub,x',y',h0,hP,hR⟩:=ih P (x+S.dx e) (y+S.dy e) (cost+S.dc e) hx hu;let w:O:=match hx.rVt with | some k=>k | none=>0
   refine⟨w::g,sub,x',y',h0,hP,λ ρ hi h hj t p o b a h7=>?_⟩;have hK:(q7.node v c ch).Vl hQ hM L W ρ h t p o b a:=(by dsimp only[q7.node];rw[<- hTeq,q7.Vl.cast_iff];exact h7);rcases hK.2 e hx hy with⟨w',j,l,hc,hd,he,_,km,hf⟩;have kq:w=w':=(by simp[w,j]);subst kq;obtain⟨k9,kt,hn,q,hS,ka,kb,kc,hC⟩:=hR ρ hi h hj t p (insert (some w) o) b a hf;have hb:q5 (qn L W Q p) (q5 c e.1.1)∈qE L W Q p:=(by have k0:q5 c e.1.1∈qc L W Q:=(by rw[<- l];exact hf.rootCell_mem hQ hM);simpa using (qR L W Q (0,p.2) (q5 c e.1.1) p.1).mpr k0);have hA:w∈qb L W h p:=qX (by omega) hb he;have u:q6 h w∈qa Q (q5 (qn L W Q p) (q5 c e.1.1)):=w9 hj he;have ht:insert (some w) o∪g.toFinset.image some=o∪(w::g).toFinset.image some:=(by ext z;simp[Hi,AL,A5,Ag]);rw[ht] at q;refine⟨by simp[k9],GT.mpr ⟨λ ki=>(hn w ki).1 (D2 _ _),kt⟩,
    λ hZ kj=>?_,q,?_,?_,?_,?_,?_⟩
   {rcases Fs.mp kj with rfl | h';{exact⟨hc,hd,hA⟩};{exact⟨λ hm=>(hn hZ h').1 (Bh hm),(hn hZ h').2.1,(hn hZ h').2.2⟩}};{rw[hk,wO,<- j];exact hS};{rw[hs];rw[l] at ka;simp only[q5,Mb,add_mul,S,q0] at ka ⊢;linarith};{rw[hs];rw[l] at kb;simp only[q5,Mb,add_mul,S,q0] at kb ⊢;linarith};{rw[hk];simp only[qw];rw[j] at kc;have k1:S.dc e/(R*(ρ:J))+(h0-(cost+S.dc e))/(R*(ρ:J))=(h0-cost)/(R*(ρ:J)):=(by ring);linarith};{intro i;rw[hk,hs] at i;have hp:Bn (q6 h) hx.rVt∈qa Q (q5 (qn L W Q p) hx.rCl):=(by rw[j,l];simpa[Bn] using u);have k2:=hC hp;rw[hk];refine⟨⟨?_,by rw[<- j];exact k2.1⟩,k2.2⟩;have hq:q5 (qn L W Q p) (q5 c e.1.1)=((q5 (qn L W Q p) c).1+e.1.1.1,(q5 (qn L W Q p) c).2+e.1.1.2):=(by simp[q5,MC]);rw[hq] at u;exact e4 hQ e.1.2 i u}
 intro s
 induction s with
 | zero=>
  intro x0 y0 f k7 k8 _;rcases hTeq:(q7.cast (M7 n) f:q7 S.St 0) with⟨v,c⟩;have k3:f.rVt=v:=(by rw[<- q7.rVc (M7 n),hTeq];rfl);have k4:f.rCl=c:=(by rw[<- q7.rKc (M7 n),hTeq];rfl);refine⟨[],c,λ ρ _ h _ t p o b a h7 i=>?_⟩;have hg:(q7.leaf v c).Vl hQ hM L W ρ h t p o b a:=(by dsimp only[q7.leaf];rw[<- hTeq,q7.Vl.cast_iff];exact h7);rw[k3,k4] at i ⊢
  exact⟨by simp,H8,by simp,trivial,by simp[qw],
   hg.1,hg.2.1,hg.2.2,i,by simpa using k7,by simpa using k8⟩
 | succ s ih=>
  intro x0 y0 f k7 k8 hL;have h6:(s+1)*n=n+s*n:=(by rw[L6,KJ]);let T_v':q7 S.St (n+s*n):=q7.cast h6 f;have hsurv':qK S
   (λ x1 y1 c1 t'=>
    |x1-(n:J)*S.a0|<=5*K n/\|y1-h5|<=5*K n/\
    |c1-(n:J)*S.m0|<=25*K n/\
    qr S n h5 s (x1-(n:J)*S.a0) (y1-h5) t')
   n x0 y0 0 T_v'.tST:=by rw[q7.tSC];exact hL
  obtain⟨hz,sub,x1,y1,c1,hD,hE⟩:=ha (s*n) n _ x0 y0 0 T_v' hsurv';obtain⟨hT,h3,hF⟩:=ih (x1-(n:J)*S.a0) (y1-h5) sub hD.1 hD.2.1 hD.2.2.2;refine⟨hz++ hT,h3,λ ρ hi h hj t p o b a h7 i=>?_⟩;have hval':T_v'.Vl hQ hM L W ρ h t p o b a:=(q7.Vl.cast_iff hQ hM h6).mpr h7;have hv_cell':Bn (q6 h) T_v'.rVt∈qa Q (q5 (qn L W Q p) T_v'.rCl):=(by rw[q7.rVc,q7.rKc];exact i);obtain⟨hU,kd,hV,q,r,ke,kf,hW,k5⟩:=hE ρ hi h hj t p o b a hval';have hch1':=k5 hv_cell';obtain⟨hX,kg,h9,kh,ku,hY,hI,hh,hJ,hG,hH⟩:=hF ρ hi h hj t p (o∪hz.toFinset.image some) b a q hch1'.2;have j:T_v'.rVt=f.rVt:=q7.rVc h6 f;have l:T_v'.rCl=f.rCl:=q7.rKc h6 f;rw[j] at r hW hch1';rw[l] at ke kf;refine⟨by simp[hU,hX,h6],
   H9.mpr ⟨kd,kg,λ w kw w' kx ky=>(h9 w' kx).1 (D1 _ (A5.mpr ⟨w,Ag.mpr kw,L0 some ky⟩))⟩,
   λ w hw=>?_,?_,?_,by rwa[z1,<- r],by rwa[z1,<- r],
   hh,by rwa[z1,<- r],?_,?_⟩
  {rcases DA.mp hw with h1 | h2;{exact hV w h1};{exact⟨λ hm=>(h9 w h2).1 (B1 _ hm),(h9 w h2).2.1,(h9 w h2).2.2⟩}};{rw[za,<- r];exact⟨hch1'.1,kh⟩};{rw[zg,<- r];have hB:c1<=(n:J)*S.m0+25*K n:=(by linarith[(BS.mp hD.2.2.1).2]);have k6:(0:J)<(ρ:J):=hi;have kr:(c1-0)/(R*(ρ:J))<=((n:J)*S.m0+25*K n)/(R*(ρ:J)):=(by rw[KG];exact D0 hB (by positivity));have k1:((n:J)*S.m0+25*K n)/(R*(ρ:J))+(s:J)*((n:J)*S.m0+25*K n)/(R*(ρ:J))=((s+1:O):J)*((n:J)*S.m0+25*K n)/(R*(ρ:J)):=(by push_cast;ring);linarith};{convert hG using 2;push_cast;linarith};{convert hH using 2;push_cast;linarith}
def q7.pPt {Q Mc:O} (c:10<=Q) (d:10<=Mc) {L W n ℓ:O} {a:J} (T_v:q7 (q0 Q Mc c d).St (ℓ*n)) (b:qr (q0 Q Mc c d) n a ℓ 0 0 T_v.tST):X O×(V×V):=
 let h:=q7.eSP (L:=L) (W:=W) c d ℓ 0 0 T_v (by simp) (by simp) b
 (h.choose,h.choose_spec.choose)
lemma wS {L W Q K:O} (hQ:0< Q) {tM:J} {ωx:q4} {p:O×V}:∀(cs:X (V×V)) (u:Z) (f:qy) (g:F0 (Dp Z)),f.1⊆f.2->u∈f.2->u∉f.1->qN f.1 g->(∀ c∈cs,c∈qE L W Q p)->qs (λ hi t=>t.1⊆t.2/\f.1⊆t.1/\f.2⊆t.2/\t.2.card<=f.2.card+cs.length/\(∀ x∈f.2,x≠ u->x∉f.1->x∉t.1)/\(∀ d,hi=some d->d.length=cs.length/\(∀ i (hi1:i< d.length) (hi2:i< cs.length),d[i]'hi1∈ql Q ωx (cs[i]'hi2))/\qe u d∈t.2/\qe u d∉t.1/\(cs≠[]->∃ w∈qb L W ωx p,qe u d=some w))) g (qt Q K tM ωx u cs f):=by
 intro cs;induction cs with
 | nil=>intro u f g m j n h5 _;refine⟨⟨m,Finset.Subset.refl _,Finset.Subset.refl _,by simp,λ _ _ _ h=>h,λ d hp=>?_⟩,h5⟩;injection hp with h;subst h;exact⟨rfl,λ i hi1 _=>by simp at hi1,j,n,λ h=>Di rfl h⟩
 | cons c cs he=>
  intro u f g m j n h5 h0;unfold qt wc q3.bind;set h4:=qx (ql Q ωx c) f.2 K;set F:=w4 u h4;refine⟨z2 m n (λ v hv=>(qW hv).2) h5,λ b=>?_⟩;dsimp only
  cases hg:h4.filter (λ v=>if hv:s(u,some v)∈F then b ⟨s(u,some v),hv⟩ else false) with
  | nil=>
   exact⟨⟨AC.mpr ⟨j,m⟩,AD _ _,Finset.Subset.refl _,by simp,λ x _ h6 y=>by simp[AL,h6,y],λ _ h=>by cases h⟩,
    z3 h5⟩
  | cons v vs=>
   dsimp only[q3.bind];have z:v∈h4:=(AS.mp (hg ▸ Ak)).1;have o:v∈ql Q ωx c:=(qW z).1;have a:(some v:Z)∉f.2:=(qW z).2;have h7:v∈qb L W ωx p:=qX hQ (h0 c Ak) o;let q:qy:=(insert u f.1,insert (some v) f.2);have ha:q.1⊆q.2:=AC.mpr ⟨Bh j,m.trans (AD _ _)⟩;have r:(some v:Z)∉q.1:=(by simp only[q,AL,not_or];exact⟨λ h=>a (h ▸ j),λ h=>a (m h)⟩);refine qs.bind (he (some v) q (g∪F) ha (D2 _ _) r (z3 h5) (λ c' hl=>h0 c' (A7 _ hl))) λ hf hm hq l h9=>?_;have e:hm.2.card<=f.2.card+(c::cs).length:=(by have h1:=Kq (some v) f.2;have h2:=l.2.2.2.1;simp only[AZ,q] at h2 ⊢;omega)
   cases hf with
   | none=>
    refine⟨⟨l.1,(AD u f.1).trans l.2.1,(AD (some v) f.2).trans l.2.2.1,e,λ x hx h6 y=>l.2.2.2.2.1 x (Bh hx) (λ h=>a (h ▸ hx)) (by simp[q,AL,h6,y]),
     λ _ h=>by cases h⟩,h9⟩
   | some h8=>
    have hr:=l.2.2.2.2.2 h8 rfl;refine⟨⟨l.1,(AD u f.1).trans l.2.1,(AD (some v) f.2).trans l.2.2.1,e,λ x hx h6 y=>l.2.2.2.2.1 x (Bh hx) (λ h=>a (h ▸ hx)) (by simp[q,AL,h6,y]),
     λ d hp=>?_⟩,h9⟩
    injection hp with hd;subst hd;refine⟨by simp[hr.1],λ i hi1 hi2=>?_,by rw[wO];exact hr.2.2.1,
     by rw[wO];exact hr.2.2.2.1,λ _=>?_⟩
    .
     cases i with
     | zero=>simpa using o
     | succ k=>simpa using hr.2.1 k (by simp at hi1;omega) (by simp at hi2;omega)
    .
     rw[wO]
     cases cs with
     | nil=>have hc:h8=[]:=List.eq_nil_of_length_eq_zero hr.1;subst hc;exact⟨v,h7,rfl⟩
     | cons _ _=>exact hr.2.2.2.2 (by simp)
lemma eM {L W Q m Ks:O} (hQ:0< Q) {tM:J} {ωx:q4} {p:O×V} {c_ent:V×V} (hd:c_ent∈qE L W Q p) (u:Z) (st:qy) (r:F0 (Dp Z)) (n:st.1⊆st.2) (f:u∈st.2) (t:u∉st.1) (h0:qN st.1 r):qs (λ hb e=>e.1⊆e.2/\st.1⊆e.1/\st.2⊆e.2/\e.2.card<=st.2.card+m/\(∀ c,hb=some c->A6 c/\∀ k:I m,c k∈ql Q ωx c_ent/\c k∈qb L W ωx p/\(some (c k):Z)∈e.2/\(some (c k):Z)∉e.1)) r (wm Q m Ks tM ωx u c_ent st):=by
 unfold wm;set a:=qx (ql Q ωx c_ent) st.2 (m*Ks);set F:=w4 u a;refine⟨z2 n t (λ v hv=>(qW hv).2) h0,λ b=>?_⟩;dsimp only;have h7:a.Nodup:=wY (wG Q ωx _) st.2 _;split_ifs with x
 .
  set c:I m->O:=λ k=>(((a.drop (k.1*Ks)).take Ks).filter _).head (x k);have d:∀ k,c k∈(a.drop (k.1*Ks)).take Ks:=λ k=>(AS.mp (Nn (x k))).1;have q:∀ k,c k∈a:=λ k=>KL (Hw (d k));have s:A6 c:=(by intro g l ha;have w:∀ k:I m,∃ i,∃ hi:i< a.length,k.1*Ks<=i/\i<(k.1+1)*Ks/\a[i]'hi=c k:=(by intro k;rcases DT (d k) with⟨j,hj,y⟩;have hf:j< Ks:=AV hj (List.length_take_le _ _);have h8:k.1*Ks+j< a.length:=(by have:j<(a.drop (k.1*Ks)).length:=AV hj (List.length_take_le' _ _);rw[Ld] at this;omega);refine⟨k.1*Ks+j,h8,by omega,by rw[H3,Bf];omega,?_⟩;rw[MP,MR] at y;exact y);rcases w g with⟨h2,hh,hk,hl,h3⟩;rcases w l with⟨h4,hn,ho,hp,h5⟩;have h9:h2=h4:=h7.getElem_inj_iff.mp (h3.trans (ha.trans h5.symm));have z:g.1=l.1:=(by by_contra hne;rcases GI hne with hg | hgt;{have:=Dn Ks (by omega:g.1+1<=l.1);omega};{have:=Dn Ks (by omega:l.1+1<=g.1);omega});exact DZ z);have o:(st.2∪U.image (λ k:I m=>(some (c k):Z))).card<=st.2.card+m:=by
   calc
    _<=st.2.card+(U.image (λ k:I m=>(some (c k):Z))).card:=KE _ _
    _<=st.2.card+(U:F0 (I m)).card:=HM KF _
    _ = st.2.card+m:=by simp
  refine⟨⟨AC.mpr ⟨B1 _ f,n.trans B3⟩,AD _ _,B3,o,λ r' hc=>?_⟩,z3 h0⟩;injection hc with h1;subst h1;refine⟨s,λ k=>?_⟩;have hm:=qW (q k);refine⟨hm.1,qX hQ hd hm.1,D1 _ (A5.mpr ⟨k,T k,rfl⟩),?_⟩;simp only[AL,not_or];exact⟨λ h=>hm.2 (h ▸ f),λ h=>hm.2 (n h)⟩
 {exact⟨⟨AC.mpr ⟨f,n⟩,AD _ _,Finset.Subset.refl _,by dsimp only;omega,λ _ h=>by cases h⟩,z3 h0⟩}
lemma j7 {α:Type*} (d:q3 α) (e:d.Fr ∅) (Q:α->Prop) (c:∀ ωd:qu,Q (d.eval ωd)):d.prob (λ a=>¬ Q a)=0:=by rw[<- (q3.mEP d e (λ a=>¬ Q a)).2];have b:{ωd:qu | ¬ Q (d.eval ωd)}=∅:=(by ext ωd;simp[c ωd]);rw[b,Kv]
abbrev qz (n:O):O:=2*n
abbrev qf (n:O):O:=4*n
abbrev wh (n:O):O:=2*n
abbrev wH (n:O):O:=3*wh n+5
abbrev qT (n:O):O:=25*n+10
abbrev wt (n:O):O:=wH n+1+qT n
abbrev wI (Q n Nt:O):J:=((2*Nt+1:O):J)*(Q:J)^2*1000*((wt n+2*Nt+10:O):J)
abbrev zR (n a bg:O):O:=1+wH n+2*a+2*a*bg+2*qT n+20
abbrev zb (n ℓ:O) (s:I 3) (a:Bool):J:=(((if a then (qz n:V) else -(qz n:V))-qQ (qz n) s:V):J)/(ℓ:J)
abbrev qV (Q n:O) (s:I 3):V×V:=((wh n:V)*(Q:V),qQ (qz n) s*(Q:V))
structure qB where
 Q:O
 Mc:O
 hQ:10<=Q
 hM:10<=Mc
 n:O
 h10:100<=n
 ha0:0<(q0 Q Mc hQ hM).a0
 hCR:(q0 Q Mc hQ hM).m0+25/K n < (12715/10000:J)*(q0 Q Mc hQ hM).a0
 q:J
 hqP:0< q
 hqH:q<=1/2
 Nt:O
 hN1:1<=Nt
 hNp:(1-q/3)^Nt<=1/100000
 ℓ:O
 hlG:4*n<=ℓ
 hlC:(wt n:J)*wI Q n Nt <=(3/10000:J)*(ℓ:J)*(n:J)*(q0 Q Mc hQ hM).a0
 L:O
 hLg:(wh n:J)+(ℓ:J)*(n:J)*(q0 Q Mc hQ hM).a0+(wh n:J)<=(L:J)
 hLl:(L:J)<=(wh n:J)+(ℓ:J)*(n:J)*(q0 Q Mc hQ hM).a0+(wh n:J)+1
 WF:I 3->Bool->F (sT (q0 Q Mc hQ hM).St (ℓ*n))
 hWS:∀(s:I 3) (up:Bool),(∀ T∈WF s up,qr (q0 Q Mc hQ hM) n (zb n ℓ s up) ℓ 0 0 T/\wp hQ hM (qc L (qf n) Q) (ℓ*n) (qV Q n s) T)/\E (q/2) <=∑ T∈WF s up,qZ hQ hM (qc L (qf n) Q) (ℓ*n) (qV Q n s) T
 bg:O
 hBg:∀(s:I 3) (up:Bool),∀ T∈WF s up,qq (ℓ*n) T≤ bg
 ρ₀:A
 hRp:0<ρ₀
 hRs:∀ ρ:A,ρ₀≤ρ->((qh Q ρ+zR n Nt bg:O):J)<=(1-1/2000:J)*(ρ:J)*(1/(Q:J))^2/\((qc L (qf n) Q).card:Y)*E (1/((1/2000:J)^2*(ρ:J)*(1/(Q:J))^2))<=E (1/20000)/\(∀(s:I 3) (up:Bool),E (q/3) ≤ ∑ T∈WF s up,qM hQ hM (qc L (qf n) Q) ρ (ℓ*n) (qV Q n s) T)/\E (H (-(((qh Q ρ/(2*Nt):O):J)*(wI Q n Nt/(R*(ρ:J)))))) <=E (1/(1000000*((wt n+2*Nt+10:O):J)))/\E (H (-((qh Q ρ:J)*(wI Q n Nt/(R*(ρ:J)))))) <=E (1/(1000000*((wt n+2*Nt+10:O):J)))
abbrev qB.S (a:qB):q8:=q0 a.Q a.Mc a.hQ a.hM
def qB.Kn (a:qB) (b:A):O:=qh a.Q b+zR a.n a.Nt a.bg
def qB.tD (a:qB) (b:A):J:=wI a.Q a.n a.Nt/(R*(b:J))
def qB.rUp (a:qB):V×V:=((a.L:V)*(a.Q:V)-1,(qz a.n:V)*(a.Q:V))
def qB.rLo (a:qB):V×V:=((a.L:V)*(a.Q:V)-1,-(qz a.n:V)*(a.Q:V))
def qB.eCl (a:qB) (p:O×V) (s:I 3):X (V×V):=((0,qQ (qz a.n) s*(a.Q:V))::qH a.Q (0,qQ (qz a.n) s*(a.Q:V)) (qV a.Q a.n s)).map (q5 (qn a.L (qf a.n) a.Q p))
lemma jI {Q Mc:O} (hQ:10<=Q) (hM:10<=Mc) {n c ℓ L bg:O} (hy:1<=c) {q:J} (hz:0< q) (WF:I 3->Bool->F (sT (q0 Q Mc hQ hM).St (ℓ*n))) (o:∀(s:I 3) (up:Bool),E (q/2) <=∑ T∈WF s up,qZ hQ hM (qc L (qf n) Q) (ℓ*n) (qV Q n s) T):∃ i:A,0< i/\∀ a:A,i≤ a->((qh Q a+zR n c bg:O):J)<=(1-1/2000:J)*(a:J)*(1/(Q:J))^2/\((qc L (qf n) Q).card:Y)*E (1/((1/2000:J)^2*(a:J)*(1/(Q:J))^2))<=E (1/20000)/\(∀(s:I 3) (up:Bool),E (q/3) ≤ ∑ T∈WF s up,qM hQ hM (qc L (qf n) Q) a (ℓ*n) (qV Q n s) T)/\E (H (-(((qh Q a/(2*c):O):J)*(wI Q n c/(R*(a:J)))))) <=E (1/(1000000*((wt n+2*c+10:O):J)))/\E (H (-((qh Q a:J)*(wI Q n c/(R*(a:J)))))) <=E (1/(1000000*((wt n+2*c+10:O):J))):=by
 have d:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q));have g:Dy (λ a:A=>(a:J)) Ff Ff:=
  M5.mpr λ b=>GW.mpr ⟨⟨max b 0,BN _ _⟩,λ a z=>(Dz b 0).trans z⟩
 have h7:∀ᶠ a:A in Ff,((qh Q a+zR n c bg:O):J)<=(1-1/2000:J)*(a:J)*(1/(Q:J))^2:=(by filter_upwards [g.eventually_ge_atTop (20000*(zR n c bg:J)*(Q:J)^2+1)] with a z;have hk:(qh Q a:J)<=(999/1000:J)*(a:J)*(1/(Q:J))^2:=M8 (by positivity);have hq:(zR n c bg:J)<=(5/10000:J)*(a:J)*(1/(Q:J))^2:=(by have h1:(zR n c bg:J)*(Q:J)^2<=(5/10000:J)*(a:J):=(by nlinarith);have h2:(5/10000:J)*(a:J)*(1/(Q:J))^2=(5/10000:J)*(a:J)/(Q:J)^2:=(by ring);rw[h2,DN (HK d)];exact h1);rw[Hd];linarith);have w:∀ᶠ a:A in Ff,((qc L (qf n) Q).card:Y)*E (1/((1/2000:J)^2*(a:J)*(1/(Q:J))^2))<=E (1/20000):=(by filter_upwards [g.eventually_ge_atTop (20000*((qc L (qf n) Q).card:J)*(2000:J)^2*(Q:J)^2+1)] with a z;have m:(0:J)<(a:J):=(by have:(0:J)<=20000*((qc L (qf n) Q).card:J)*(2000:J)^2*(Q:J)^2:=(by positivity);linarith);rw[<- B6,<- Ab (B2 _)];refine Aj ?_;rw[BL,BT (by positivity)];have r:(1/20000:J)*((1/2000:J)^2*(a:J)*(1/(Q:J))^2)=(a:J)/(20000*(2000:J)^2*(Q:J)^2):=(by ring);rw[r,DN (by positivity)];nlinarith);have h4:∀(s:I 3) (up:Bool),∀ᶠ a:A in Ff,E (q/3)≤∑ T∈WF s up,qM hQ hM (qc L (qf n) Q) a (ℓ*n) (qV Q n s) T:=(by intro s up;have t:=tendsto_finset_sum (WF s up) λ T _=>j6 hQ hM (qc L (qf n) Q) (ℓ*n) (qV Q n s) T;have hl:E (q/3)<∑ T∈WF s up,qZ hQ hM (qc L (qf n) Q) (ℓ*n) (qV Q n s) T:=AV ((La (by positivity)).mpr (by linarith)) (o s up);exact (t.eventually (lt_mem_nhds hl)).mono λ a h=>h.le);have l:∀ᶠ a:A in Ff,∀(s:I 3) (up:Bool),E (q/3)≤∑ T∈WF s up,qM hQ hM (qc L (qf n) Q) a (ℓ*n) (qV Q n s) T:=(Filter.eventually_all.mpr λ p:I 3×Bool=>h4 p.1 p.2).mono λ a h s up=>h (s,up);have h5:∀ᶠ a:A in Ff,E (H (-(((qh Q a/(2*c):O):J)*(wI Q n c/(R*(a:J)))))) <=E (1/(1000000*((wt n+2*c+10:O):J)))/\E (H (-((qh Q a:J)*(wI Q n c/(R*(a:J)))))) <=E (1/(1000000*((wt n+2*c+10:O):J))):=by
  filter_upwards [g.eventually_ge_atTop (10000*((2*c+1:O):J)*(Q:J)^2+1)] with a z;have m:(0:J)<(a:J):=(by have:(0:J)<=10000*((2*c+1:O):J)*(Q:J)^2:=(by positivity);linarith);have h6:(0:J)<(c:J):=(by exact_mod_cast (by omega:0< c));have hm:(1/2:J)*(a:J)/(Q:J)^2<=(qh Q a:J):=(by have hk:=KO ((999/1000:J)*(a:J)*(1/(Q:J))^2);have h1:(999/1000:J)*(a:J)*(1/(Q:J))^2=(999/1000:J)*(a:J)/(Q:J)^2:=(by ring);have h2:(1:J)<=(499/1000:J)*(a:J)/(Q:J)^2:=(by rw[DN (HK d)];have:(1:J)<=((2*c+1:O):J):=(by exact_mod_cast (by omega:1<=2*c+1));nlinarith);have hn:(999/1000:J)*(a:J)/(Q:J)^2-(499/1000:J)*(a:J)/(Q:J)^2=(1/2:J)*(a:J)/(Q:J)^2:=(by ring);unfold qh;linarith);have hd:(1/(4*(c:J)))*(a:J)/(Q:J)^2-1<=((qh Q a/(2*c):O):J):=by
   have x:qh Q a<(qh Q a/(2*c)+1)*(2*c):=(by rw[L7];exact Nat.lt_mul_div_succ (qh Q a) (by omega:0<2*c));have hf:(qh Q a:J)<(((qh Q a/(2*c):O)+1:O):J)*((2*c:O):J):=(by exact_mod_cast x);push_cast at hf ⊢
   have h1:(1/2:J)*(a:J)/(Q:J)^2/(2*(c:J))=(1/(4*(c:J)))*(a:J)/(Q:J)^2:=(by field_simp[h6.ne',d.ne'];ring);have h2:(1/2:J)*(a:J)/(Q:J)^2<(((qh Q a/(2*c):O):J)+1)*(2*(c:J)):=(by linarith);have h3:=(div_lt_iff₀ (by positivity:(0:J)<2*(c:J))).mpr h2;linarith
  have u:(1/(8*(c:J)))*(a:J)/(Q:J)^2<=((qh Q a/(2*c):O):J):=(by have h1:(1:J)<=(1/(8*(c:J)))*(a:J)/(Q:J)^2:=(by rw[DN (HK d),Bf];have h2:(Q:J)^2*(8*(c:J))<=(a:J):=(by have:(8*(c:J))<=10000*((2*c+1:O):J):=(by push_cast;linarith);nlinarith[HK d]);rw[DL,Bf,DN (by positivity)];linarith);have ho:(1/(4*(c:J)))*(a:J)/(Q:J)^2=2*((1/(8*(c:J)))*(a:J)/(Q:J)^2):=(by ring);linarith);have y:20*((wt n+2*c+10:O):J) <=((qh Q a/(2*c):O):J)*(wI Q n c/(R*(a:J))):=(by have hg:=Aa u (show 0<=wI Q n c/(R*(a:J)) by positivity);have r:((1/(8*(c:J)))*(a:J)/(Q:J)^2)*(wI Q n c/(R*(a:J)))=(((2*c+1:O):J)/(8*(c:J)))*(1000/R)*((wt n+2*c+10:O):J):=(by dsimp only[wI];field_simp[h6.ne',d.ne',Dj,m.ne']);rw[r] at hg;have hu:(1/4:J)<=((2*c+1:O):J)/(8*(c:J)):=(by rw[DN (by positivity)];push_cast;linarith);have hv:(250:J)<=1000/R:=(by rw[DN FM];linarith[Real.pi_lt_four]);have hr:(20:J)<=(((2*c+1:O):J)/(8*(c:J)))*(1000/R):=(by nlinarith);have hp:(0:J)<=((wt n+2*c+10:O):J):=B2 _;nlinarith);have e:H (-(((qh Q a/(2*c):O):J)*(wI Q n c/(R*(a:J))))) <=1/(1000000*((wt n+2*c+10:O):J)):=by
   let M:J:=((wt n+2*c+10:O):J);have hh:10<=M:=(by dsimp only[M];exact_mod_cast (by omega:10<=wt n+2*c+10));rw[LZ,No,NP (Ap _) (by positivity)];have h1:=Dk.mpr y;have h2:(20*M)^4/(24:J)<=H (20*M):=by
    have ht:=HZ (show 0<=20*M by positivity) 5;have h8:(20*M)^4/((4:O).factorial:J) <=∑ k∈S 5,(20*M)^k/(k.factorial:J):=
     DE (f:=λ k:O=>(20*M)^k/(k.factorial:J)) (λ k _=>by positivity) (by simp)
    norm_num[DP] at h8;linarith
   have hw:100<=M^2:=(by nlinarith);have hx:1000<=M^3:=(by nlinarith);have h3:1000000*M<=(20*M)^4/24:=(by have hi:(20*M)^4=160000*M*M^3:=(by ring);rw[hi];nlinarith);linarith
  have h9:((qh Q a/(2*c):O):J)<=(qh Q a:J):=(by exact_mod_cast Nat.div_le_self (qh Q a) (2*c));have j:H (-((qh Q a:J)*(wI Q n c/(R*(a:J))))) <=1/(1000000*((wt n+2*c+10:O):J)):=(by refine (Dk.mpr ?_).trans e;have:0<=wI Q n c/(R*(a:J)):=(by positivity);nlinarith);exact⟨Aj e,Aj j⟩
 have hj:=(BR (0:A)).and (h7.and (w.and (l.and h5)));rcases GW.mp hj with⟨i,v⟩;exact⟨i,(v i FB).1,λ a z=>(v a z).2⟩
lemma jJ {Q Mc:O} (t:10<=Q) (o:10<=Mc) {n ℓ L:O} (h3:100<=n) (h8:4*n<=ℓ) (h9:0<(q0 Q Mc t o).a0) (hd:(wh n:J)+(ℓ:J)*(n:J)*(q0 Q Mc t o).a0+(wh n:J)<=(L:J)) {q:J} (ha:0< q) (f:∀(p:O) (x0 y0 r:J),|x0|≤5*K n->|y0|≤5*K n->|r|<=K n->E q≤∑' T:sT (q0 Q Mc t o).St (p*n),qd (q0 Q Mc t o).lm (p*n) T*if qr (q0 Q Mc t o) n r p x0 y0 T then 1 else 0) (s:I 3) (c:Bool):∃ WF:F (sT (q0 Q Mc t o).St (ℓ*n)),(∀ T∈WF,qr (q0 Q Mc t o) n (zb n ℓ s c) ℓ 0 0 T/\wp t o (qc L (qf n) Q) (ℓ*n) (qV Q n s) T)/\E (q/2)≤∑ T∈WF,qZ t o (qc L (qf n) Q) (ℓ*n) (qV Q n s) T:=by
 have g:(0:J)<(n:J):=(by exact_mod_cast (by omega:0< n));have y:(100:J)<=(n:J):=(by exact_mod_cast h3);have j:0< K n:=LH.mpr g;have h:10<=K n:=by
  calc
   (10:J)=K (10^2):=(G5 (by norm_num)).symm
   _<=K n:=FO (by linarith)
 have v:K n<=(n:J)/10:=(by have:K n*10<=K n*K n:=A2 h j.le;rw[Fz g.le] at this;linarith);have i:0<ℓ:=(by omega);have a:(0:J)<(ℓ:J):=(by exact_mod_cast i);have l:(Q:J)≠0:=(by exact_mod_cast (by omega:Q≠0));have d:|zb n ℓ s c|<=K n:=by
  have u:(4*n:J)<=(ℓ:J):=(by exact_mod_cast h8);have m:|(((if c then (qz n:V) else -(qz n:V))-qQ (qz n) s:V):J)|<=(4*n:J):=by
   fin_cases s<;>cases c<;>simp only[qQ,qz,MK,↓reduceIte] <;>
    push_cast<;>rw[BS]<;>constructor<;>linarith
  dsimp only[zb];rw[abs_div,BP a,BT a]
  calc
   _<=(4*n:J):=m
   _<=(ℓ:J):=u
   _<=K n*(ℓ:J):=by nlinarith
 refine j9 (M_pad:=wh n) t o h3 h9.le (qQ (qz n) s:J) (zb n ℓ s c) q ha (qV Q n s) ?_ ?_ ?_ ?_ ?_ ?_ (f ℓ 0 0 (zb n ℓ s c) (by simp) (by simp) d);{simp only[HP,Ds];field_simp[l]};{simp only[HP,Ds];field_simp[l]};{dsimp only[wh];push_cast;linarith};{have o:(wh n:J)=2*(n:J):=(by dsimp only[wh];push_cast;ring);linarith};{intro k hk;have b:(k:J)<=(ℓ:J):=(by exact_mod_cast hk);have e:(qQ (qz n) s:J)+(k:J)*zb n ℓ s c=(1-(k:J)/(ℓ:J))*(qQ (qz n) s:J)+((k:J)/(ℓ:J))*((if c then (qz n:V) else -(qz n:V):V):J):=(by dsimp only[zb];push_cast;field_simp[a.ne'];ring);rw[e];have w:0<=1-(k:J)/(ℓ:J):=Nh.mpr ((div_le_one a).mpr b);have x:0<=(k:J)/(ℓ:J):=Gl (B2 k) a.le;have z:-(qz n:J)<=(qQ (qz n) s:J):=(by fin_cases s<;>simp[qQ]<;>positivity);have h0:-(qz n:J)<=((if c then (qz n:V) else -(qz n:V):V):J):=(by cases c<;>simp<;>positivity);have h4:-(qz n:J)<=(1-(k:J)/(ℓ:J))*(qQ (qz n) s:J)+((k:J)/(ℓ:J))*((if c then (qz n:V) else -(qz n:V):V):J):=(by nlinarith);have h5:(qf n:J)=4*(n:J)/\(qz n:J)=2*(n:J):=(by dsimp only[qf,qz];constructor<;>push_cast<;>ring);linarith};{intro k hk;have b:(k:J)<=(ℓ:J):=(by exact_mod_cast hk);have e:(qQ (qz n) s:J)+(k:J)*zb n ℓ s c=(1-(k:J)/(ℓ:J))*(qQ (qz n) s:J)+((k:J)/(ℓ:J))*((if c then (qz n:V) else -(qz n:V):V):J):=(by dsimp only[zb];push_cast;field_simp[a.ne'];ring);rw[e];have w:0<=1-(k:J)/(ℓ:J):=Nh.mpr ((div_le_one a).mpr b);have x:0<=(k:J)/(ℓ:J):=Gl (B2 k) a.le;have h1:(qQ (qz n) s:J)<=(qz n:J):=(by fin_cases s<;>simp[qQ]<;>positivity);have h2:((if c then (qz n:V) else -(qz n:V):V):J)<=(qz n:J):=(by cases c<;>simp<;>positivity);have h6:(1-(k:J)/(ℓ:J))*(qQ (qz n) s:J)+((k:J)/(ℓ:J))*((if c then (qz n:V) else -(qz n:V):V):J)<=(qz n:J):=(by nlinarith);have h5:(qf n:J)=4*(n:J)/\(qz n:J)=2*(n:J):=(by dsimp only[qf,qz];constructor<;>push_cast<;>ring);linarith}
lemma u9:Nonempty qB:=by
 obtain⟨Q,Mc,a,b,x,r,h7,h8,h9,e,y,j⟩:=eq;obtain⟨n,z,ha,l⟩:=(q0 Q Mc a b).eSB x r h7 h8 h9 e y j;obtain⟨q,t,hb,d⟩:=jg (q0 Q Mc a b) l;have h:(0:J)<(n:J):=(by exact_mod_cast (by omega:0< n));obtain⟨Nt,h0,hc⟩:∃ Nt:O,1≤ Nt/\(1-q/3)^Nt≤1/100000:=by have m:Dy (λ k:O=>(1-q/3)^k) Ff (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith);rcases (m.eventually (gt_mem_nhds (by norm_num:(0:J)<1/100000))).exists_forall_of_atTop with⟨N0,hd⟩;exact⟨max N0 1,BN _ _,(hd (max N0 1) (Dz _ _)).le⟩
 obtain⟨ℓ,h3,he⟩:∃ ℓ:O,4*n≤ℓ/\(wt n:J)*wI Q n Nt<=(3/10000:J)*(ℓ:J)*(n:J)*(q0 Q Mc a b).a0:=by let g:O:=max (4*n) (FQ ((wt n:J)*wI Q n Nt/((3/10000:J)*(n:J)*(q0 Q Mc a b).a0))+1);refine⟨g,Dz _ _,?_⟩;have v:FQ ((wt n:J)*wI Q n Nt/((3/10000:J)*(n:J)*(q0 Q Mc a b).a0))<=g:=(NH _).trans (BN _ _);have o:(wt n:J)*wI Q n Nt/((3/10000:J)*(n:J)*(q0 Q Mc a b).a0)<=(g:J):=(G4 _).trans (Lp.mpr v);have i:0<(3/10000:J)*(n:J)*(q0 Q Mc a b).a0:=FC (FC (by norm_num) h) e;have:=(BT i).mp o;linarith
 obtain⟨L,h4,hf⟩:∃ L:O,(wh n:J)+(ℓ:J)*(n:J)*(q0 Q Mc a b).a0+(wh n:J)<=(L:J)/\(L:J)<=(wh n:J)+(ℓ:J)*(n:J)*(q0 Q Mc a b).a0+(wh n:J)+1:=by refine⟨FQ ((wh n:J)+(ℓ:J)*(n:J)*(q0 Q Mc a b).a0)+wh n,?_,?_⟩;{rw[Hd];linarith[G4 ((wh n:J)+(ℓ:J)*(n:J)*(q0 Q Mc a b).a0)]};{rw[Hd];have h6:(0:J)<=(wh n:J)+(ℓ:J)*(n:J)*(q0 Q Mc a b).a0:=add_nonneg (B2 _) (Dq (Dq (B2 _) (B2 _)) e.le);linarith[ME h6]}
 obtain⟨WF,h5⟩:∃ WF:I 3->Bool->F (sT (q0 Q Mc a b).St (ℓ*n)),∀(s:I 3) (c:Bool),(∀ T∈WF s c,qr (q0 Q Mc a b) n (zb n ℓ s c) ℓ 0 0 T/\wp a b (qc L (qf n) Q) (ℓ*n) (qV Q n s) T)/\E (q/2)≤∑ T∈WF s c,qZ a b (qc L (qf n) Q) (ℓ*n) (qV Q n s) T:=by have w:=λ s c=>jJ a b z h3 e h4 t d s c;exact⟨λ s c=>(w s c).choose,λ s c=>(w s c).choose_spec⟩
 obtain⟨bg,hg⟩:∃ bg:O,∀(s:I 3) (c:Bool),∀ T∈WF s c,qq (ℓ*n) T≤ bg:=by refine⟨1+∑ p:I 3×Bool,∑ T∈WF p.1 p.2,qq (ℓ*n) T,λ s c T hT=>?_⟩;have h1:qq (ℓ*n) T≤∑ T'∈WF s c,qq (ℓ*n) T':=DE (λ _ _=>Lo _) hT;have h2:∑ T'∈WF s c,qq (ℓ*n) T' ≤ ∑ p:I 3×Bool,∑ T'∈WF p.1 p.2,qq (ℓ*n) T':=DE (f:=λ p:I 3×Bool=>∑ T'∈WF p.1 p.2,qq (ℓ*n) T') (λ _ _=>Lo _) (T0 (s,c));omega
 obtain⟨u,hh,hi⟩:=jI a b (n:=n) (ℓ:=ℓ) (L:=L) (bg:=bg) h0 t WF (λ s c=>(h5 s c).2);exact⟨⟨Q,Mc,a,b,n,z,e,(div_lt_iff₀ e).mp ha,q,t,hb,Nt,h0,hc,ℓ,h3,he,L,h4,hf,WF,h5,bg,hg,u,hh,hi⟩⟩
lemma qB.hℓ_pos (a:qB):0< a.ℓ:=by have:=a.h10;have:=a.hlG;omega
lemma qB.hLp (a:qB):1<=a.L:=by have c:(200:J)<=(wh a.n:J):=(by have:=a.h10;exact_mod_cast (by omega:200<=2*a.n));have d:(0:J)<=(a.ℓ:J)*(a.n:J)*a.S.a0:=(by have:=a.ha0;positivity);have b:(1:J)<=(a.L:J):=(by linarith[a.hLg]);exact_mod_cast b
lemma qB.hTd (a:qB) {b:A} (c:0< b):0<=a.tD b:=by have:(0:J)<(b:J):=c;dsimp only[qB.tD];positivity
lemma qB.hc0_in (a:qB) (s:I 3):(0,qQ (qz a.n) s*(a.Q:V))∈qc a.L (qf a.n) a.Q:=by simp only[qc,AE,BI];have hLp:(0:V)<(a.L:V):=(by have:=a.hLp;omega);have b:(0:V)<(a.Q:V):=(by have:=a.hQ;omega);have c:(qz a.n:V)<(qf a.n:V):=(by dsimp only[qz,qf];have:=a.h10;omega);refine⟨⟨FB,FC hLp b⟩,?_⟩;fin_cases s<;>simp only[qQ,Gs,NN]<;>constructor<;>nlinarith
lemma qB.hCi (a:qB) (s:I 3):qV a.Q a.n s∈qc a.L (qf a.n) a.Q:=by simp only[qc,AE,BI];have b:(wh a.n:V)<(a.L:V):=(by have e:(0:J)<(wh a.n:J):=(by have:=a.h10;exact_mod_cast (by omega:0<2*a.n));have f:(0:J)<=(a.ℓ:J)*(a.n:J)*a.S.a0:=(by have:=a.ha0;positivity);exact_mod_cast (by linarith[a.hLg]:(wh a.n:J)<(a.L:J)));have c:(0:V)<(a.Q:V):=(by have:=a.hQ;omega);have d:(qz a.n:V)<(qf a.n:V):=(by dsimp only[qz,qf];have:=a.h10;omega);refine⟨⟨by positivity,by nlinarith⟩,?_⟩;fin_cases s<;>simp only[qQ,Gs,NN]<;>constructor<;>nlinarith
lemma qB.hup_in (a:qB):a.rUp∈qc a.L (qf a.n) a.Q:=by simp only[qB.rUp,qc,AE,BI];have hLp:(1:V)<=(a.L:V):=(by have:=a.hLp;omega);have b:(0:V)<(a.Q:V):=(by have:=a.hQ;omega);have c:(qz a.n:V)<(qf a.n:V):=(by dsimp only[qz,qf];have:=a.h10;omega);exact⟨⟨by nlinarith,by omega⟩,⟨by nlinarith,by nlinarith⟩⟩
lemma qB.hdn_in (a:qB):a.rLo∈qc a.L (qf a.n) a.Q:=by simp only[qB.rLo,qc,AE,BI];have hLp:(1:V)<=(a.L:V):=(by have:=a.hLp;omega);have b:(0:V)<(a.Q:V):=(by have:=a.hQ;omega);have c:(qz a.n:V)<(qf a.n:V):=(by dsimp only[qz,qf];have:=a.h10;omega);exact⟨⟨by nlinarith,by omega⟩,⟨by nlinarith,by nlinarith⟩⟩
lemma qB.hCa (a:qB) (p:O×V) (s:I 3):q5 (qn a.L (qf a.n) a.Q p) (qV a.Q a.n s)∈qE a.L (qf a.n) a.Q p:=by simpa using (qR a.L (qf a.n) a.Q (0,p.2) (qV a.Q a.n s) p.1).mpr (a.hCi s)
lemma qB.hent_in (a:qB) (p:O×V) (s:I 3):∀ c∈a.eCl p s,c∈qE a.L (qf a.n) a.Q p:=by intro c f;rcases Dc.mp f with⟨d,e,rfl⟩;have b:d∈qc a.L (qf a.n) a.Q:=(by rcases Fs.mp e with rfl | h2;{exact a.hc0_in s};{exact wF a.hQ (a.hc0_in s) (a.hCi s) d h2});simpa using (qR a.L (qf a.n) a.Q (0,p.2) d p.1).mpr b
lemma qB.hdiv_Q (b:qB) (a:O):a*b.Q/(b.Q/2)<=3*a:=by
 have hQ:=b.hQ;have c:0< b.Q/2:=(by omega);rw[Nat.div_le_iff_le_mul_add_pred c];have:b.Q<=3*(b.Q/2):=(by omega)
 calc
  a*b.Q<=a*(3*(b.Q/2)):=Nat.mul_le_mul_left a this
  _ = b.Q/2*(3*a):=by ring
  _<=b.Q/2*(3*a)+(b.Q/2-1):=N4 _ _
lemma qB.hent_len (a:qB) (p:O×V) (s:I 3):(a.eCl p s).length<=wH a.n:=by simp only[qB.eCl,Dl,AZ,jC,M6,Int.natAbs_zero,Nat.zero_div,G7,KG];have b:((wh a.n:V)*(a.Q:V)).natAbs=wh a.n*a.Q:=(by rw[<- Int.natCast_mul,Int.natAbs_natCast]);rw[b];have:=a.hdiv_Q (wh a.n);dsimp only[wH];omega
lemma qB.hexit_len_bound (a:qB) (d:Bool) (b:V×V) (u:|(b.1:J)*(1/(a.Q:J))-((wh a.n:J)+(a.ℓ:J)*(a.n:J)*a.S.a0)| <=5*K a.n) (w:|(b.2:J)*(1/(a.Q:J))-((if d then (qz a.n:V) else -(qz a.n:V):V):J)| <=5*K a.n):(qH a.Q b (if d then a.rUp else a.rLo)).length<=qT a.n:=by
 have c:(0:J)<(a.Q:J):=(by have:=a.hQ;exact_mod_cast (by omega:0< a.Q));have f:(0:J)<(a.n:J):=(by have:=a.h10;exact_mod_cast (by omega:0< a.n));have g:0< K a.n:=LH.mpr f;have j:K a.n<=(a.n:J)/10:=by
  have k:10<=K a.n:=by
   have:(100:J)<=(a.n:J):=(by exact_mod_cast a.h10)
   calc
    (10:J)=K (10^2):=(G5 (by norm_num)).symm
    _<=K a.n:=FO (by linarith)
  have:K a.n*10<=K a.n*K a.n:=A2 k g.le;rw[Fz f.le] at this;linarith
 have o:(100:J)<=(a.n:J):=(by exact_mod_cast a.h10);have l:|(((if d then a.rUp else a.rLo).1-b.1:V):J)|<=(3*a.n:J)*(a.Q:J):=by
  have s:((if d then a.rUp else a.rLo).1:J)*(1/(a.Q:J))=(a.L:J)-1/(a.Q:J):=(by cases d<;>simp[qB.rUp,qB.rLo]<;>field_simp[c.ne']);have r:|((if d then a.rUp else a.rLo).1:J)*(1/(a.Q:J))-(b.1:J)*(1/(a.Q:J))|<=(3*a.n:J):=by
   rw[s];have x:(wh a.n:J)=2*(a.n:J):=(by dsimp only[wh];push_cast;ring);have v:0<1/(a.Q:J)/\1/(a.Q:J)<=1:=⟨by positivity,div_le_one_of_le₀ (by have:=a.hQ;exact_mod_cast (by omega:1<=a.Q)) c.le⟩;rw[BS] at u ⊢
   constructor<;>linarith[a.hLg,a.hLl]
  have p:=Aa r c.le;have q:|((if d then a.rUp else a.rLo).1:J)*(1/(a.Q:J))-(b.1:J)*(1/(a.Q:J))| * (a.Q:J)=
   |(((if d then a.rUp else a.rLo).1-b.1:V):J)|:=by
   calc
    |((if d then a.rUp else a.rLo).1:J)*(1/(a.Q:J))-(b.1:J)*(1/(a.Q:J))| * (a.Q:J)
     = |(((if d then a.rUp else a.rLo).1:J)*(1/(a.Q:J))-(b.1:J)*(1/(a.Q:J)))*(a.Q:J)|:=by rw[BD,BP c]
    _ = |(((if d then a.rUp else a.rLo).1-b.1:V):J)|:=by congr 1;rw[Ku,sub_mul,AA,AA,one_div_mul_cancel c.ne',Bb,Bb]
  linarith
 have m:|(((if d then a.rUp else a.rLo).2-b.2:V):J)|<=(a.n:J)*(a.Q:J):=by
  have t:((if d then a.rUp else a.rLo).2:J)*(1/(a.Q:J))=((if d then (qz a.n:V) else -(qz a.n:V):V):J):=(by cases d<;>simp[qB.rUp,qB.rLo]<;>field_simp[c.ne']);have r:|((if d then a.rUp else a.rLo).2:J)*(1/(a.Q:J))-(b.2:J)*(1/(a.Q:J))|<=(a.n:J):=(by rw[t,FW];linarith);have p:=Aa r c.le;have q:|((if d then a.rUp else a.rLo).2:J)*(1/(a.Q:J))-(b.2:J)*(1/(a.Q:J))| * (a.Q:J)=
   |(((if d then a.rUp else a.rLo).2-b.2:V):J)|:=by
   calc
    |((if d then a.rUp else a.rLo).2:J)*(1/(a.Q:J))-(b.2:J)*(1/(a.Q:J))| * (a.Q:J)
     = |(((if d then a.rUp else a.rLo).2:J)*(1/(a.Q:J))-(b.2:J)*(1/(a.Q:J)))*(a.Q:J)|:=by rw[BD,BP c]
    _ = |(((if d then a.rUp else a.rLo).2-b.2:V):J)|:=by congr 1;rw[Ku,sub_mul,AA,AA,one_div_mul_cancel c.ne',Bb,Bb]
  linarith
 have h:((if d then a.rUp else a.rLo).1-b.1).natAbs<=(3*a.n)*a.Q:=(by have:(((if d then a.rUp else a.rLo).1-b.1).natAbs:J)<=((3*a.n*a.Q:O):J):=(by rw[<- Ds,MS,ND];have e:((3*a.n*a.Q:O):J)=(3*a.n:J)*(a.Q:J):=(by push_cast;ring);rw[e];exact l);exact_mod_cast this);have i:((if d then a.rUp else a.rLo).2-b.2).natAbs<=a.n*a.Q:=(by have:(((if d then a.rUp else a.rLo).2-b.2).natAbs:J)<=((a.n*a.Q:O):J):=(by rw[<- Ds,MS,ND];have e:((a.n*a.Q:O):J)=(a.n:J)*(a.Q:J):=(by push_cast;ring);rw[e];exact m);exact_mod_cast this);rw[jC];have r:=(Mw h).trans (a.hdiv_Q (3*a.n));have y:=(Mw i).trans (a.hdiv_Q a.n);dsimp only[qT];omega
lemma qB.hseed_box (a:qB) {ωx:q4} {p:O×V} {vs:Z} {s:I 3} (b:F5 ((p.1:V)+p.2)) (c:wg a.L (qf a.n) a.Q ωx p vs s):(∃ w∈qb a.L (qf a.n) ωx p,vs=some w)\/(p.1=0/\vs=none)\/(∃ j':V,F5 (((p.1-1:O):V)+j')/\1≤ p.1/\∃ w∈qb a.L (qf a.n) ωx (p.1-1,j'),vs=some w):=by rcases c with⟨e,d,_,_⟩ | ⟨hp1,_,w,hw,d,_⟩ | ⟨hp1,_,w,hw,d,_⟩;{exact Fx (GN ⟨e,d⟩)};{refine Fx (Fx ⟨p.2-1,?_,hp1,w,hw,d⟩);rcases b with⟨k,f⟩;refine⟨k-1,?_⟩;have:((p.1-1:O):V)=(p.1:V)-1:=(by omega);omega};{refine Fx (Fx ⟨p.2+1,?_,hp1,w,hw,d⟩);rcases b with⟨k,f⟩;refine⟨k,?_⟩;have:((p.1-1:O):V)=(p.1:V)-1:=(by omega);omega}
lemma qB.hseed_cell (a:qB) {ωx:q4} {p:O×V} {vs:Z} {s:I 3} (e:wg a.L (qf a.n) a.Q ωx p vs s):∃ c_seed:V×V,|c_seed.1-(q5 (qn a.L (qf a.n) a.Q p) (0,qQ (qz a.n) s*(a.Q:V))).1|<=1/\c_seed.2=(q5 (qn a.L (qf a.n) a.Q p) (0,qQ (qz a.n) s*(a.Q:V))).2/\Bn (q6 ωx) vs∈qa a.Q c_seed:=by
 have b:qf a.n/2=qz a.n:=(by dsimp only[qf,qz];omega);rcases e with⟨f,rfl,rfl,g⟩ | ⟨hp1,rfl,w,_,rfl,hcell⟩ | ⟨hp1,rfl,w,_,rfl,hcell⟩
 .
  refine⟨(0,0),by simp[q5,qn,f,g,qQ],
   by simp[q5,qn,f,g,qQ],?_⟩
  have h:(0:J)<(a.Q:J):=(by have:=a.hQ;exact_mod_cast (by omega:0< a.Q));simp only[Bn,qa,A3,Nw,Gs,Gt,Bf,N7];exact⟨FB,by positivity,FB,by positivity⟩
 {refine⟨w2 a.L (qf a.n) a.Q (p.1-1,p.2-1),?_,?_,by simpa[Bn] using hcell⟩;{simp only[w2,q5,qn];have c:((p.1-1:O):V)=(p.1:V)-1:=(by omega);rw[c];ring_nf;simp};{simp only[w2,q5,qn,b,qQ];have d:(qf a.n:V)=2*(qz a.n:V):=(by dsimp only[qf,qz];omega);rw[d];ring}};{refine⟨wj a.L (qf a.n) a.Q (p.1-1,p.2+1),?_,?_,by simpa[Bn] using hcell⟩;{simp only[wj,q5,qn];have c:((p.1-1:O):V)=(p.1:V)-1:=(by omega);rw[c];ring_nf;simp};{simp only[wj,q5,qn,b,qQ];have d:(qf a.n:V)=2*(qz a.n:V):=(by dsimp only[qf,qz];omega);rw[d];ring}}
def qB.bCP (a:qB) (r:A) (t:0< r) (ωx:q4) (p:O×V) (vs:Z) (s:I 3):q3 (W0 (X O×X O)×qy):=
 let tD:=a.tD r
 let K:=qh a.Q r
 let Ks:=K/(2*a.Nt)
 let u:qy:=(∅,{vs})
 (qt a.Q K tD ωx vs (a.eCl p s) u).bind λ⟨r_ent,st1⟩=>match r_ent with
  | none=>q3.ret (none,st1)
  | some d=>
   let q:=qe vs d
   (wm a.Q (2*a.Nt) Ks tD ωx q (q5 (qn a.L (qf a.n) a.Q p) (qV a.Q a.n s)) st1).bind λ⟨r_fan,st2⟩=>match r_fan with
    | none=>q3.ret (none,st2)
    | some j=>
     let o:X O:=Bs λ k:I a.Nt=>j ⟨k.1,by omega⟩
     let g:X O:=Bs λ k:I a.Nt=>j ⟨a.Nt+k.1,by omega⟩
     (qI a.hQ a.hM a.L (qf a.n) r t ωx p (a.ℓ*a.n) a.bg (a.WF s true) (qV a.Q a.n s) o st2).bind λ⟨r_up,st3⟩=>match r_up with
      | none=>q3.ret (none,st3)
      | some (root_up,T_up)=>
       if hsurv_up:qr a.S a.n (zb a.n a.ℓ s true) a.ℓ 0 0 T_up.tST then
        let e:=q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_up hsurv_up
        let b:=qe (some root_up) e.1
        let h:=(qH a.Q e.2 a.rUp).map (q5 (qn a.L (qf a.n) a.Q p))
        if hok_up:b∈st3.2/\b∉st3.1/\e.2∈qc a.L (qf a.n) a.Q/\h.length≤ qT a.n/\(∃ w∈qb a.L (qf a.n) ωx p,b=some w)/\(∀ r'∈g,b≠ some r') then
         (qt a.Q K tD ωx b h st3).bind λ⟨r_ex_up,st4⟩=>match r_ex_up with
          | none=>q3.ret (none,st4)
          | some l=>
           (qI a.hQ a.hM a.L (qf a.n) r t ωx p (a.ℓ*a.n) a.bg (a.WF s false) (qV a.Q a.n s) g st4).bind λ⟨r_dn,st5⟩=>match r_dn with
            | none=>q3.ret (none,st5)
            | some (root_dn,T_dn)=>
             if hsurv_dn:qr a.S a.n (zb a.n a.ℓ s false) a.ℓ 0 0 T_dn.tST then
              let f:=q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_dn hsurv_dn
              let c:=qe (some root_dn) f.1
              let i:=(qH a.Q f.2 a.rLo).map (q5 (qn a.L (qf a.n) a.Q p))
              if hok_dn:c∈st5.2/\c∉st5.1/\f.2∈qc a.L (qf a.n) a.Q/\i.length≤ qT a.n/\∃ w∈qb a.L (qf a.n) ωx p,c=some w then
               (qt a.Q K tD ωx c i st5).bind λ⟨r_ex_dn,st6⟩=>match r_ex_dn with
                | none=>q3.ret (none,st6)
                | some m=>q3.ret (some (d++ root_up::(e.1++ l),d++ root_dn::(f.1++ m)),st6)
              else q3.ret (none,st5)
             else q3.ret (none,st5)
        else q3.ret (none,st3)
       else q3.ret (none,st3)
lemma qB.boxCrossProg_sf (d:qB) {ρ:A} (hz:0<ρ) {ωx:q4} {p:O×V} {vs:Z} {s:I 3} (hG:CX ωx):qs (λ _ _=>True) ∅ (d.bCP ρ hz ωx p vs s):=by
 have ha:0< d.Q:=(by have:=d.hQ;omega);have h0:=wS (K:=qh d.Q ρ) (tM:=d.tD ρ) (ωx:=ωx) ha (d.eCl p s) vs (∅,{vs}) ∅ (Hz _) (FE _) (DO _) (by simp[qN]) (d.hent_in p s);dsimp only[qB.bCP];refine qs.bind h0 λ hu hK hL hB hn=>?_
 cases hu with
 | none=>exact⟨trivial,hn⟩
 | some j=>
  have h1:=hB.2.2.2.2.2 j rfl;refine qs.bind (eM ha (d.hCa p s) (qe vs j) hK hL hB.1 h1.2.2.1 h1.2.2.2.1 hn) λ hv hw hN hC ho=>?_
  cases hv with
  | none=>exact⟨trivial,ho⟩
  | some f=>
   obtain⟨q,v⟩:=hC.2.2.2.2 f rfl;set e:X O:=Bs λ k:I d.Nt=>f ⟨k.1,by omega⟩;set i:X O:=Bs λ k:I d.Nt=>f ⟨d.Nt+k.1,by omega⟩;have hb:e.Nodup:=(FI).mpr λ a b h=>DZ (by have:=L0 G6 (q h);simpa using this);have hd:i.Nodup:=(FI).mpr λ a b h=>DZ (by have:=L0 G6 (q h);simpa using this);have he:∀ r∈e,(some r:Z)∈hw.2/\(some r:Z)∉hw.1/\r∈qb d.L (qf d.n) ωx p:=(by intro r hr;rcases Bu.mp hr with⟨k,rfl⟩;have hk:=v ⟨k.1,by omega⟩;exact⟨hk.2.2.1,hk.2.2.2,hk.2.1⟩);have hg:=wB d.hQ d.hM hz hG (d.WF s true) (d.hCi s) (λ T hT=>⟨(d.hWS s true).1 T hT |>.2,d.hBg s true T hT⟩) e hb hw hC.1 he;refine qs.bind (hg.1 hN ho) λ hD hO hP hl w=>?_
   cases hD with
   | none=>exact⟨trivial,w⟩
   | some h6=>
    rcases h6 with⟨h4,T_up⟩;dsimp only;split_ifs with y g
    .
     set h2:=q7.pPt (L:=d.L) (W:=qf d.n) d.hQ d.hM T_up y;set t:=(qH d.Q h2.2 d.rUp).map (q5 (qn d.L (qf d.n) d.Q p));have l:∀ c∈t,c∈qE d.L (qf d.n) d.Q p:=λ c hc=>by
      rcases Dc.mp hc with⟨cr,ht,rfl⟩;simpa using (qR d.L (qf d.n) d.Q (0,p.2) cr p.1).mpr (wF d.hQ g.2.2.1 d.hup_in cr ht)
     refine qs.bind (wS (K:=qh d.Q ρ) (tM:=d.tD ρ) (ωx:=ωx) ha t (qe (some h4) h2.1) hO hP hl.1 g.1 g.2.1 w l) λ h8 hx hS hy hp=>?_
     cases h8 with
     | none=>exact⟨trivial,hp⟩
     | some hm=>
      have hh:∀ r∈i,(some r:Z)∈hx.2/\(some r:Z)∉hx.1/\r∈qb d.L (qf d.n) ωx p:=(by intro r hr;rcases Bu.mp hr with⟨k,rfl⟩;have hk:=v ⟨d.Nt+k.1,by omega⟩;have hi:∀ r'∈e,(some (f ⟨d.Nt+k.1,by omega⟩):Z)≠ some r':=(by intro r' hI hJ;rcases Bu.mp hI with⟨k',rfl⟩;have:=L0 G6 (q (AP.inj hJ));simp at this;omega);have hs:=hl.2.2.2.1 _ hk.2.2.1 hi hk.2.2.2;exact⟨hy.2.2.1 (hl.2.2.1 hk.2.2.1),hy.2.2.2.2.1 _ (hl.2.2.1 hk.2.2.1) (H1 (g.2.2.2.2.2 _ hr)) hs,hk.2.1⟩);have hj:=wB d.hQ d.hM hz hG (d.WF s false) (d.hCi s) (λ T hT=>⟨(d.hWS s false).1 T hT |>.2,d.hBg s false T hT⟩) i hd hx hy.1 hh;refine qs.bind (hj.1 hS hp) λ hE hU hV hW x=>?_
      cases hE with
      | none=>exact⟨trivial,x⟩
      | some h7=>
       rcases h7 with⟨h5,T_dn⟩;dsimp only;split_ifs with z o
       .
        set h3:=q7.pPt (L:=d.L) (W:=qf d.n) d.hQ d.hM T_dn z;set u:=(qH d.Q h3.2 d.rLo).map (q5 (qn d.L (qf d.n) d.Q p));have m:∀ c∈u,c∈qE d.L (qf d.n) d.Q p:=λ c hc=>by
         rcases Dc.mp hc with⟨cr,ht,rfl⟩;simpa using (qR d.L (qf d.n) d.Q (0,p.2) cr p.1).mpr (wF d.hQ o.2.2.1 d.hdn_in cr ht)
        refine qs.bind (wS (K:=qh d.Q ρ) (tM:=d.tD ρ) (ωx:=ωx) ha u (qe (some h5) h3.1) hU hV hW.1 o.1 o.2.1 x m) λ h9 hZ k0 _ hF=>?_
        cases h9<;>exact⟨trivial,hF⟩
       {exact⟨trivial,x⟩};{exact⟨trivial,x⟩}
    {exact⟨trivial,w⟩};{exact⟨trivial,w⟩}
lemma qB.boxCrossProg_inSet (d:qB) {ρ:A} (hx:0<ρ) {ωx:q4} {p:O×V} {vs:Z} {s:I 3} (hH:CX ωx) (hy:F5 ((p.1:V)+p.2)) (hz:wg d.L (qf d.n) d.Q ωx p vs s):(d.bCP ρ hx ωx p vs s).IS (w5 d.L (qf d.n) ωx p):=by
 have y:0< d.Q:=(by have:=d.hQ;omega);have h7:=wS (K:=qh d.Q ρ) (tM:=d.tD ρ) (ωx:=ωx) y (d.eCl p s) vs (∅,{vs}) ∅ (Hz _) (FE _) (DO _) (by simp[qN]) (d.hent_in p s);have u:=zN (K:=qh d.Q ρ) (tM:=d.tD ρ) y (d.eCl p s) vs (∅,{vs}) (d.hent_in p s) (d.hseed_box hy hz);dsimp only[qB.bCP];refine qs.iSB h7 u λ hs hN hC=>?_
 cases hs with
 | none=>trivial
 | some o=>
  have h1:=hC.2.2.2.2.2 o rfl;obtain⟨hp,w,z⟩:=h1.2.2.2.2 (by simp[qB.eCl]);refine qs.iSB (eM y (d.hCa p s) (qe vs o) hN ∅ hC.1 h1.2.2.1 h1.2.2.2.1 (by simp[qN]))
   (jX (m:=2*d.Nt) (Ks:=qh d.Q ρ/(2*d.Nt)) (tM:=d.tD ρ) y (d.hCa p s) ⟨hp,w,z⟩) λ ht hu hD=>?_
  cases ht with
  | none=>trivial
  | some i=>
   obtain⟨t,x⟩:=hD.2.2.2.2 i rfl;set e:X O:=Bs λ k:I d.Nt=>i ⟨k.1,by omega⟩;set j:X O:=Bs λ k:I d.Nt=>i ⟨d.Nt+k.1,by omega⟩;have he:e.Nodup:=(FI).mpr λ a b h=>DZ (by have:=L0 G6 (t h);simpa using this);have hf:j.Nodup:=(FI).mpr λ a b h=>DZ (by have:=L0 G6 (t h);simpa using this);have hg:∀ r∈e,(some r:Z)∈hu.2/\(some r:Z)∉hu.1/\r∈qb d.L (qf d.n) ωx p:=(by intro r hr;rcases Bu.mp hr with⟨k,rfl⟩;have hk:=x ⟨k.1,by omega⟩;exact⟨hk.2.2.1,hk.2.2.2,hk.2.1⟩);have h0:=wB d.hQ d.hM hx hH (d.WF s true) (d.hCi s) (λ T hT=>⟨(d.hWS s true).1 T hT |>.2,d.hBg s true T hT⟩) e he hu hD.1 hg;refine qs.iSB (h0.1 ∅ (by simp[qN])) h0.2.1 λ hE hF hl=>?_
   cases hE with
   | none=>trivial
   | some ha=>
    rcases ha with⟨h9,T_up⟩;dsimp only;split_ifs with h5 g
    .
     set h8:=q7.pPt (L:=d.L) (W:=qf d.n) d.hQ d.hM T_up h5;set l:=(qH d.Q h8.2 d.rUp).map (q5 (qn d.L (qf d.n) d.Q p));have f:∀ c∈l,c∈qE d.L (qf d.n) d.Q p:=λ c hc=>by
      rcases Dc.mp hc with⟨cr,hq,rfl⟩;simpa using (qR d.L (qf d.n) d.Q (0,p.2) cr p.1).mpr (wF d.hQ g.2.2.1 d.hup_in cr hq)
     refine qs.iSB (wS (K:=qh d.Q ρ) (tM:=d.tD ρ) (ωx:=ωx) y l (qe (some h9) h8.1) hF ∅ hl.1 g.1 g.2.1 (by simp[qN]) f)
      (zN (K:=qh d.Q ρ) (tM:=d.tD ρ) y l _ hF f (GN g.2.2.2.2.1))
      λ hd hv hw=>?_
     cases hd with
     | none=>trivial
     | some hm=>
      have hi:∀ r∈j,(some r:Z)∈hv.2/\(some r:Z)∉hv.1/\r∈qb d.L (qf d.n) ωx p:=(by intro r hr;rcases Bu.mp hr with⟨k,rfl⟩;have hk:=x ⟨d.Nt+k.1,by omega⟩;have hj:∀ r'∈e,(some (i ⟨d.Nt+k.1,by omega⟩):Z)≠ some r':=(by intro r' hK hL;rcases Bu.mp hK with⟨k',rfl⟩;have:=L0 G6 (t (AP.inj hL));simp at this;omega);have hn:=hl.2.2.2.1 _ hk.2.2.1 hj hk.2.2.2;exact⟨hw.2.2.1 (hl.2.2.1 hk.2.2.1),hw.2.2.2.2.1 _ (hl.2.2.1 hk.2.2.1) (H1 (g.2.2.2.2.2 _ hr)) hn,hk.2.1⟩);have h2:=wB d.hQ d.hM hx hH (d.WF s false) (d.hCi s) (λ T hT=>⟨(d.hWS s false).1 T hT |>.2,d.hBg s false T hT⟩) j hf hv hw.1 hi;refine qs.iSB (h2.1 ∅ (by simp[qN])) h2.2.1 λ hG hP hS=>?_
      cases hG with
      | none=>trivial
      | some hb=>
       rcases hb with⟨hB,T_dn⟩;dsimp only;split_ifs with h6 h3
       .
        set ho:=q7.pPt (L:=d.L) (W:=qf d.n) d.hQ d.hM T_dn h6;set v:=(qH d.Q ho.2 d.rLo).map (q5 (qn d.L (qf d.n) d.Q p));have q:∀ c∈v,c∈qE d.L (qf d.n) d.Q p:=λ c hc=>by
         rcases Dc.mp hc with⟨cr,hq,rfl⟩;simpa using (qR d.L (qf d.n) d.Q (0,p.2) cr p.1).mpr (wF d.hQ h3.2.2.1 d.hdn_in cr hq)
        exact q3.IS.bind (zN (K:=qh d.Q ρ) (tM:=d.tD ρ) y v _ hP q (GN h3.2.2.2.2)) (λ⟨r,_⟩=>by cases r<;>trivial)
       {trivial};{trivial}
    {trivial};{trivial}
lemma qB.trial_pick_ok (a:qB) {ρ:A} (h9:0<ρ)
 {ωx:q4} {p:O×V} {s:I 3} (y:Bool) (h4:CX ωx)
 {ωd:qu} {h:O} {T_v:q7 a.S.St (a.ℓ*a.n)}
 {l c:qy}
 (h5:T_v.tST∈a.WF s y)
 (h1:h∈ql a.Q ωx (q5 (qn a.L (qf a.n) a.Q p) (qV a.Q a.n s)))
 (h2:T_v.rVt=some h) (h3:T_v.rCl=qV a.Q a.n s)
 (h6:T_v.Vl a.hQ a.hM a.L (qf a.n) ρ ωx ωd p l.2 c.1 c.2):
 ∃ b:qr a.S a.n (zb a.n a.ℓ s y) a.ℓ 0 0 T_v.tST,
  let pc:=q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v b
  let d:=qe (some h) pc.1
  let t:=(qH a.Q pc.2 (if y then a.rUp else a.rLo)).map (q5 (qn a.L (qf a.n) a.Q p))
  d∈c.2/\d∉c.1/\pc.2∈qc a.L (qf a.n) a.Q/\
  t.length<=qT a.n/\
  (∃ w∈qb a.L (qf a.n) ωx p,d=some w/\(some w:Z)∉l.2):=by
 have b:qr a.S a.n (zb a.n a.ℓ s y) a.ℓ 0 0 T_v.tST:=((a.hWS s y).1 _ h5).1;refine⟨b,?_⟩;have h0:=(q7.eSP (L:=a.L) (W:=qf a.n) a.hQ a.hM a.ℓ 0 0 T_v (by simp) (by simp) b).choose_spec.choose_spec;have f:Bn (q6 ωx) T_v.rVt ∈ qa a.Q (q5 (qn a.L (qf a.n) a.Q p) T_v.rCl):=(by rw[h2,h3];simpa[Bn] using w9 h4 h1);obtain⟨x,_,m,_,_,o,i,k,_,u,v⟩:=h0 ρ h9 ωx h4 ωd p l.2 c.1 c.2 h6 f;have hlast_in':qe (some h) (q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v b).1∈c.2:=h2 ▸ o;have hlast_not':qe (some h) (q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v b).1∉c.1:=h2 ▸ i;have q:|((q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v b).2.1:J)*(1/(a.Q:J)) - (((qV a.Q a.n s).1:J)*(1/(a.Q:J))-0+(a.ℓ:J)*(a.n:J)*a.S.a0)|<=5*K a.n:=h3 ▸ u;have r:|((q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v b).2.2:J)*(1/(a.Q:J)) - (((qV a.Q a.n s).2:J)*(1/(a.Q:J))-0+(a.ℓ:J)*zb a.n a.ℓ s y)|<=5*K a.n:=h3 ▸ v;have j:(a.Q:J)≠0:=(by have:=a.hQ;exact_mod_cast (by omega:a.Q≠0));have g:(a.ℓ:J)≠0:=(by exact_mod_cast a.hℓ_pos.ne');have hx_end':|((q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v b).2.1:J)*(1/(a.Q:J)) - ((wh a.n:J)+(a.ℓ:J)*(a.n:J)*a.S.a0)|<=5*K a.n:=(by convert q using 2;simp only[HP,Ds,KG];field_simp[j]);have hy_end':|((q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v b).2.2:J)*(1/(a.Q:J)) - ((if y then (qz a.n:V) else -(qz a.n:V):V):J)|<=5*K a.n:=by
  convert r using 2
  cases y
  {simp only[qV,zb,MK,↓reduceIte,HP,Ds,Ku,Int.cast_neg,KG];field_simp[j,g];ring};{simp only[qV,zb,↓reduceIte,HP,Ds,Ku,KG];field_simp[j,g];ring}
 have e:(q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v b).1≠[]:=(by intro z;dsimp only[q7.pPt] at z;rw[z,N5] at x;have:0< a.ℓ*a.n:=NG a.hℓ_pos (by have:=a.h10;omega);omega);refine⟨hlast_in',hlast_not',k,by simp[a.hexit_len_bound y _ hx_end' hy_end'],
  (q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v b).1.getLast e,
  (m _ (Le e)).2.2,
  by simp[qe,List.getLast?_eq_some_getLast e],
  (m _ (Le e)).1⟩
lemma qB.bPn (d:qB) {ρ:A} (hE:d.ρ₀<=ρ) {ωx:q4} {p:O×V} {vs:Z} {s:I 3} (kg:CX ωx) (hU:PF d.L (qf d.n) d.Q (d.Kn ρ) ωx p):(d.bCP ρ (AV d.hRp hE) ωx p vs s).prob (λ x=>x.1=none) <=E (1/20000):=by
 have hx:0<ρ:=AV d.hRp hE;have ki:0< d.Q:=(by have:=d.hQ;omega);have hTd:=d.hTd hx;obtain⟨_,_,hI,hz,hw⟩:=d.hRs ρ hE;let e:Y:=E (1/(1000000*((wt d.n+2*d.Nt+10:O):J)));have kz:E (H (-(((qh d.Q ρ/(2*d.Nt):O):J)*d.tD ρ)))<=e:=hz;have kj:E (H (-((qh d.Q ρ:J)*d.tD ρ)))<=e:=hw;have hj:E ((1-d.q/3)^d.Nt)<=E (1/100000):=Aj d.hNp;have y:∀ c∈qE d.L (qf d.n) d.Q p,qh d.Q ρ+(1+wH d.n+2*d.Nt+2*d.Nt*d.bg+2*qT d.n+20) <=(ql d.Q ωx c).length:=λ c hc=>by
  rw[j4];exact hU c hc
 let hY:qy:=(∅,{vs});have hZ:=wS (K:=qh d.Q ρ) (tM:=d.tD ρ) (ωx:=ωx) ki (d.eCl p s) vs hY ∅ (Hz _) (FE _) (DO _) (by simp[qN]) (d.hent_in p s);dsimp only[qB.bCP];have hK:(qt d.Q (qh d.Q ρ) (d.tD ρ) ωx vs (d.eCl p s) hY).prob (λ x=>x.1=none)<=(wH d.n:Y)*e:=by
  refine (zj hTd (d.eCl p s) vs hY (FE _)
   (λ c hc=>by
    have k0:=y c (d.hent_in p s c hc);have v0:hY.2.card=1:=LS _;have:=d.hent_len p s;omega)).trans ?_
  calc
   _<=(wH d.n:Y)*E (H (-((qh d.Q ρ:J)*d.tD ρ))):=by gcongr;exact_mod_cast d.hent_len p s
   _<=(wH d.n:Y)*e:=by gcongr
 refine (qs.pBL hZ _ (λ x=>x.1≠ none) (λ x=>x.1=none) (r:=((2*d.Nt+2*qT d.n:O):Y)*e+E (2/100000)) ?_).trans ?_
 .
  intro kr ks kt kD
  cases kr with
  | none=>exact Di rfl kD
  | some l=>
   have h1:=kt.2.2.2.2.2 l rfl;have kk:ks.2.card<=1+wH d.n:=(by have:hY.2.card=1:=LS _;have:=kt.2.2.2.1;have:=d.hent_len p s;omega);have hL:(wm d.Q (2*d.Nt) (qh d.Q ρ/(2*d.Nt)) (d.tD ρ) ωx (qe vs l) (q5 (qn d.L (qf d.n) d.Q p) (qV d.Q d.n s)) ks).prob (λ x=>x.1=none)<=((2*d.Nt:O):Y)*e:=(by refine (ja hTd h1.2.2.1 ?_).trans (by gcongr);have k0:=y _ (d.hCa p s);have kA:2*d.Nt*(qh d.Q ρ/(2*d.Nt))<=qh d.Q ρ:=Nl _ _;omega);refine (qs.pBL (eM ki (d.hCa p s) (qe vs l) ks ∅ kt.1 h1.2.2.1 h1.2.2.2.1 (by simp[qN]))
    _ (λ x=>x.1≠ none) (λ x=>x.1=none)
    (r:=((2*qT d.n:O):Y)*e+E (2/100000)) ?_).trans ?_
   .
    intro ku hW kv kE
    cases ku with
    | none=>exact Di rfl kE
    | some hg=>
     obtain⟨hA,h9⟩:=kv.2.2.2.2 hg rfl;have kl:hW.2.card<=1+wH d.n+2*d.Nt:=(by have:=kv.2.2.1;omega);let f:X O:=Bs λ k:I d.Nt=>hg ⟨k.1,by omega⟩;let g:X O:=Bs λ k:I d.Nt=>hg ⟨d.Nt+k.1,by omega⟩;have k6:f.Nodup:=(FI).mpr λ a b h=>DZ (by have:=L0 G6 (hA h);simpa using this);have k7:g.Nodup:=(FI).mpr λ a b h=>DZ (by have:=L0 G6 (hA h);simpa using this);have k8:∀ r∈f,(some r:Z)∈hW.2/\(some r:Z)∉hW.1/\r∈qb d.L (qf d.n) ωx p:=(by intro r hr;rcases Bu.mp hr with⟨k,rfl⟩;have hk:=h9 ⟨k.1,by omega⟩;exact⟨hk.2.2.1,hk.2.2.2,hk.2.1⟩);have hm:=wB d.hQ d.hM hx kg (d.WF s true) (d.hCi s) (λ T hT=>⟨(d.hWS s true).1 T hT |>.2,d.hBg s true T hT⟩) f k6 hW kv.1 k8;let hh:W0 (O×q7 d.S.St (d.ℓ*d.n))×qy->Prop:=λ x=>match x.1 with
      | none=>False
      | some (i,T_up)=>
       ∃ t:qr d.S d.n (zb d.n d.ℓ s true) d.ℓ 0 0 T_up.tST,
        let h0:=q7.pPt (L:=d.L) (W:=qf d.n) d.hQ d.hM T_up t;let h5:=qe (some i) h0.1;let m:=(qH d.Q h0.2 d.rUp).map (q5 (qn d.L (qf d.n) d.Q p))
        h5∈x.2.2/\h5∉x.2.1/\h0.2∈qc d.L (qf d.n) d.Q/\
        m.length≤ qT d.n/\(∃ w∈qb d.L (qf d.n) ωx p,h5=some w)/\
        (∀ r'∈g,h5≠ some r')
     have hF:∀ hR:qu,
      let r:=(qI d.hQ d.hM d.L (qf d.n) ρ hx ωx p (d.ℓ*d.n) d.bg (d.WF s true) (qV d.Q d.n s) f hW).eval hR
      r.1≠ none->hh r:=by
      intro hR r kF
      cases hr1:r.1 with
      | none=>exact Di hr1 kF
      | some hu=>rcases hu with⟨i,T_up⟩;have hd:=hm.2.2.1 hR i T_up (An hr1 rfl);rcases Bu.mp hd.1 with⟨kN,hS⟩;have hp:i∈ql d.Q ωx (q5 (qn d.L (qf d.n) d.Q p) (qV d.Q d.n s)):=hS ▸ (h9 ⟨kN.1,by omega⟩).1;obtain⟨t,h1,h2,h3,h4,hB,hC,hD,hJ⟩:=d.trial_pick_ok hx true kg hd.2.1 hp hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2;dsimp only[hh];rw[hr1];refine⟨t,h1,h2,h3,h4,⟨hB,hC,hD⟩,λ r' kw ke=>?_⟩;rcases Bu.mp kw with⟨k,rfl⟩;rw[hD] at ke;exact hJ (ke ▸ (h9 ⟨d.Nt+k.1,by omega⟩).2.2.1)
     have hN:(qI d.hQ d.hM d.L (qf d.n) ρ hx ωx p (d.ℓ*d.n) d.bg (d.WF s true) (qV d.Q d.n s) f hW).prob (λ x=>¬ hh x) <=E (1/100000):=by
      have hq:∀ x,¬ hh x->x.1=none\/¬ (x.1≠ none->hh x):=λ x h=>by
       by_cases h1:x.1=none;{exact GN h1};{exact Fx λ ky=>h (ky h1)}
      refine ((q3.prob_mono _ hq).trans (q3.prob_or_le _ _ _)).trans ?_;rw[j7 _ (hm.1 ∅ (by simp[qN])).tFr _ hF,G7];refine (hm.2.2.2 (d.Kn ρ) (d.q/3) (by linarith[d.hqP]) (by linarith[d.hqH])
       hU ?_ (hI s true)).trans ?_
      {have hs:f.length=d.Nt:=Ba;have kU:f.length*d.bg<=2*d.Nt*d.bg:=(by rw[hs];exact Dn _ (by omega));dsimp only[qB.Kn,zR];omega};{simp only[f,Ba];exact hj}
     refine (qs.pBL (hm.1 ∅ (by simp[qN])) _ hh (λ x=>x.1=none)
      (r:=((2*qT d.n:O):Y)*e+E (1/100000)) ?_).trans ?_
     .
      intro kG kc k3 kH
      cases kG with
      | none=>exact False.elim kH
      | some hu=>
       rcases hu with⟨i,T_up⟩;rcases kH with⟨t,z⟩;dsimp only;rw[FK t,FK z];have km:kc.2.card<=1+wH d.n+2*d.Nt+d.Nt*d.bg:=(by have hs:f.length=d.Nt:=Ba;have:=k3.2.2.2.2.1;rw[hs] at this;omega);let h0:=q7.pPt (L:=d.L) (W:=qf d.n) d.hQ d.hM T_up t;let m:=(qH d.Q h0.2 d.rUp).map (q5 (qn d.L (qf d.n) d.Q p));have he:∀ c∈m,c∈qE d.L (qf d.n) d.Q p:=λ c hc=>by
        rcases Dc.mp hc with⟨cr,kx,rfl⟩;simpa using (qR d.L (qf d.n) d.Q (0,p.2) cr p.1).mpr (wF d.hQ z.2.2.1 d.hup_in cr kx)
       have hO:(qt d.Q (qh d.Q ρ) (d.tD ρ) ωx (qe (some i) h0.1) m kc).prob (λ x=>x.1=none)<=(qT d.n:Y)*e:=by
        have hG:m.length<=qT d.n:=z.2.2.2.1;have kQ:d.Nt*d.bg<=2*d.Nt*d.bg:=Dn _ (by omega);refine (zj hTd m _ kc z.1 (λ c hc=>by
         have k0:=y c (he c hc);omega)).trans ?_
        calc
         _<=(qT d.n:Y)*E (H (-((qh d.Q ρ:J)*d.tD ρ))):=by gcongr
         _<=(qT d.n:Y)*e:=by gcongr
       refine (qs.pBL (wS (K:=qh d.Q ρ) (tM:=d.tD ρ) (ωx:=ωx) ki m (qe (some i) h0.1) kc ∅ k3.1 z.1 z.2.1 (by simp[qN]) he)
        _ (λ x=>x.1≠ none) (λ x=>x.1=none)
        (r:=(qT d.n:Y)*e+E (1/100000)) ?_).trans ?_
       .
        intro k4 hX kd kI
        cases k4 with
        | none=>exact Di rfl kI
        | some hl=>
         have kn:hX.2.card<=1+wH d.n+2*d.Nt+d.Nt*d.bg+qT d.n:=(by have hG:m.length<=qT d.n:=z.2.2.2.1;have:=kd.2.2.2.1;omega);have ka:∀ r∈g,(some r:Z)∈hX.2/\(some r:Z)∉hX.1/\r∈qb d.L (qf d.n) ωx p:=(by intro r hr;rcases Bu.mp hr with⟨k,rfl⟩;have hk:=h9 ⟨d.Nt+k.1,by omega⟩;have kb:∀ r'∈f,(some (hg ⟨d.Nt+k.1,by omega⟩):Z)≠ some r':=(by intro r' kw ke;rcases Bu.mp kw with⟨k',rfl⟩;have:=L0 G6 (hA (AP.inj ke));simp at this;omega);have ko:=k3.2.2.2.1 _ hk.2.2.1 kb hk.2.2.2;exact⟨kd.2.2.1 (k3.2.2.1 hk.2.2.1),kd.2.2.2.2.1 _ (k3.2.2.1 hk.2.2.1) (H1 (z.2.2.2.2.2 _ hr)) ko,hk.2.1⟩);have hn:=wB d.hQ d.hM hx kg (d.WF s false) (d.hCi s) (λ T hT=>⟨(d.hWS s false).1 T hT |>.2,d.hBg s false T hT⟩) g k7 hX kd.1 ka;let hi:W0 (O×q7 d.S.St (d.ℓ*d.n))×qy->Prop:=λ x=>match x.1 with
          | none=>False
          | some (j,T_dn)=>
           ∃ u:qr d.S d.n (zb d.n d.ℓ s false) d.ℓ 0 0 T_dn.tST,
            let h6:=q7.pPt (L:=d.L) (W:=qf d.n) d.hQ d.hM T_dn u;let hb:=qe (some j) h6.1;let v:=(qH d.Q h6.2 d.rLo).map (q5 (qn d.L (qf d.n) d.Q p))
            hb∈x.2.2/\hb∉x.2.1/\h6.2∈qc d.L (qf d.n) d.Q/\
            v.length≤ qT d.n/\∃ w∈qb d.L (qf d.n) ωx p,hb=some w
         have hH:∀ hR:qu,
          let r:=(qI d.hQ d.hM d.L (qf d.n) ρ hx ωx p (d.ℓ*d.n) d.bg (d.WF s false) (qV d.Q d.n s) g hX).eval hR
          r.1≠ none->hi r:=by
          intro hR r kK
          cases hr1:r.1 with
          | none=>exact Di hr1 kK
          | some hv=>rcases hv with⟨j,T_dn⟩;have hf:=hn.2.2.1 hR j T_dn (An hr1 rfl);rcases Bu.mp hf.1 with⟨kP,hS⟩;have hp:j∈ql d.Q ωx (q5 (qn d.L (qf d.n) d.Q p) (qV d.Q d.n s)):=hS ▸ (h9 ⟨d.Nt+kP.1,by omega⟩).1;obtain⟨u,h1,h2,h3,h4,hB,hC,hD,_⟩:=d.trial_pick_ok hx false kg hf.2.1 hp hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2;dsimp only[hi];rw[hr1];exact⟨u,h1,h2,h3,h4,hB,hC,hD⟩
         have hP:(qI d.hQ d.hM d.L (qf d.n) ρ hx ωx p (d.ℓ*d.n) d.bg (d.WF s false) (qV d.Q d.n s) g hX).prob (λ x=>¬ hi x) <=E (1/100000):=by
          have hq:∀ x,¬ hi x->x.1=none\/¬ (x.1≠ none->hi x):=λ x h=>by
           by_cases h1:x.1=none;{exact GN h1};{exact Fx λ ky=>h (ky h1)}
          refine ((q3.prob_mono _ hq).trans (q3.prob_or_le _ _ _)).trans ?_;rw[j7 _ (hn.1 ∅ (by simp[qN])).tFr _ hH,G7];refine (hn.2.2.2 (d.Kn ρ) (d.q/3) (by linarith[d.hqP]) (by linarith[d.hqH])
           hU ?_ (hI s false)).trans ?_
          {have ht:g.length=d.Nt:=Ba;have kU:d.Nt*d.bg+g.length*d.bg=2*d.Nt*d.bg:=(by rw[ht];ring);dsimp only[qB.Kn,zR];omega};{simp only[g,Ba];exact hj}
         refine (qs.pBL (hn.1 ∅ (by simp[qN])) _ hi (λ x=>x.1=none)
          (r:=(qT d.n:Y)*e) ?_).trans ?_
         .
          intro kL kf kV kM
          cases kL with
          | none=>exact False.elim kM
          | some hv=>
           rcases hv with⟨j,T_dn⟩;rcases kM with⟨u,ho⟩;dsimp only;rw[FK u,FK ho];have kp:kf.2.card<=1+wH d.n+2*d.Nt+2*d.Nt*d.bg+qT d.n:=(by have ht:g.length=d.Nt:=Ba;have kZ:d.Nt*d.bg+d.Nt*d.bg=2*d.Nt*d.bg:=(by ring);have:=kV.2.2.2.2.1;rw[ht] at this;omega);let h6:=q7.pPt (L:=d.L) (W:=qf d.n) d.hQ d.hM T_dn u;let v:=(qH d.Q h6.2 d.rLo).map (q5 (qn d.L (qf d.n) d.Q p));have hy:∀ c∈v,c∈qE d.L (qf d.n) d.Q p:=λ c hc=>by
            rcases Dc.mp hc with⟨cr,kx,rfl⟩;simpa using (qR d.L (qf d.n) d.Q (0,p.2) cr p.1).mpr (wF d.hQ ho.2.2.1 d.hdn_in cr kx)
           have k1:((qt d.Q (qh d.Q ρ) (d.tD ρ) ωx (qe (some j) h6.1)
            v kf).bind λ⟨r_ex_dn,st6⟩=>match r_ex_dn with
             | none=>q3.ret (none,st6)
             | some ha=>q3.ret (some (l++ i::(h0.1++ hl),
              l++ j::(h6.1++ ha)),st6)).prob (λ x=>x.1=none)=
            (qt d.Q (qh d.Q ρ) (d.tD ρ) ωx (qe (some j) h6.1) v kf).prob (λ x=>x.1=none):=by
            have kB:∀(pr:q3 (W0 (X O)×qy)),
             (pr.bind λ⟨r_ex_dn,st6⟩=>match r_ex_dn with
              | none=>q3.ret (none,st6)
              | some ha=>q3.ret (some (l++ i::(h0.1++ hl),
               l++ j::(h6.1++ ha)),st6)).prob (λ x=>x.1=none)=
             pr.prob (λ x=>x.1=none):=by
             intro pr;induction pr with
             | ret x=>rcases x with⟨o,_⟩;cases o<;>simp[q3.bind,q3.prob]
             | query F' γ obs hobs next ihp=>simp only[q3.bind,q3.prob];exact Ac rfl λ b _=>by rw[ihp b]
            exact kB _
           rw[k1];have kh:v.length<=qT d.n:=ho.2.2.2.1;refine (zj hTd v _ kf ho.1 (λ c hc=>by
            have k0:=y c (hy c hc);omega)).trans ?_
           calc
            _<=(qT d.n:Y)*E (H (-((qh d.Q ρ:J)*d.tD ρ))):=by gcongr
            _<=(qT d.n:Y)*e:=by gcongr
         .
          calc
           _<=E (1/100000)+1*((qT d.n:Y)*e):=by refine Bv hP ?_;gcongr;exact q3.prob_le_one _ _
           _ = (qT d.n:Y)*e+E (1/100000):=by rw[Bf,KJ]
       .
        have h8:(λ x:W0 (X O)×qy=>¬ x.1≠ none)=λ x=>x.1=none:=(by ext x;simp);rw[h8]
        calc
         _<=(qT d.n:Y)*e+1*((qT d.n:Y)*e+E (1/100000)):=Bv hO (by gcongr;exact q3.prob_le_one _ _)
         _ = ((2*qT d.n:O):Y)*e+E (1/100000):=by push_cast;ring
     .
      calc
       _<=E (1/100000)+1*(((2*qT d.n:O):Y)*e+E (1/100000)):=Bv hN (by gcongr;exact q3.prob_le_one _ _)
       _ = ((2*qT d.n:O):Y)*e+E (2/100000):=by rw[Bf,<- MC,KJ (E (1/100000)),MC,<- Bx (by norm_num) (by norm_num)];norm_num
   .
    have h8:(λ x:W0 (I (2*d.Nt)->O)×qy=>¬ x.1≠ none)=λ x=>x.1=none:=(by ext x;simp);rw[h8]
    calc
     _<=((2*d.Nt:O):Y)*e+1*(((2*qT d.n:O):Y)*e+E (2/100000)):=Bv hL (by gcongr;exact q3.prob_le_one _ _)
     _ = ((2*d.Nt+2*qT d.n:O):Y)*e+E (2/100000):=by push_cast;ring
 .
  have h8:(λ x:W0 (X O)×qy=>¬ x.1≠ none)=λ x=>x.1=none:=(by ext x;simp);rw[h8];have k2:(wH d.n:Y)*e+1*(((2*d.Nt+2*qT d.n:O):Y)*e+E (2/100000)) <=E (1/20000):=by
   have kq:((wH d.n+2*d.Nt+2*qT d.n:O):Y)*e <=E (1/100000):=(by rw[<- B6,<- Ab (B2 _)];refine Aj ?_;have kC:((wH d.n+2*d.Nt+2*qT d.n:O):J) <=2*((wt d.n+2*d.Nt+10:O):J):=(by exact_mod_cast (by dsimp only[wt];omega:wH d.n+2*d.Nt+2*qT d.n<=2*(wt d.n+2*d.Nt+10)));rw[BL,BT (by positivity)];have kR:(0:J)<((wt d.n+2*d.Nt+10:O):J):=(by positivity);nlinarith)
   calc
    (wH d.n:Y)*e+1*(((2*d.Nt+2*qT d.n:O):Y)*e+E (2/100000)) = ((wH d.n+2*d.Nt+2*qT d.n:O):Y)*e+E (2/100000):=by push_cast;ring
    _<=E (1/100000)+E (2/100000):=Bv kq FB
    _ = E (3/100000):=by rw[<- Bx (by norm_num) (by norm_num)];norm_num
    _<=E (1/20000):=Aj (by norm_num)
  exact (Bv hK (by gcongr;exact q3.prob_le_one _ _)).trans k2
lemma qB.delay_master (a:qB) {c:A} (l:0< c):(wH a.n:J)*a.tD c+a.tD c+(a.ℓ:J)*((a.n:J)*a.S.m0+25*K a.n)/(R*(c:J))+(qT a.n:J)*a.tD c <=(12718/10000:J)*(a.L:J)/(R*(c:J)):=by
 have h:(0:J)<(c:J):=l;have b:(0:J)<(a.n:J):=(by have:=a.h10;exact_mod_cast (by omega:0< a.n));have e:0< K a.n:=LH.mpr b;have d:0< R*(c:J):=(by positivity);have k:(wH a.n:J)*a.tD c+a.tD c+(qT a.n:J)*a.tD c=(wt a.n:J)*wI a.Q a.n a.Nt/(R*(c:J)):=(by dsimp only[qB.tD];push_cast;ring);have g:(a.n:J)*a.S.m0+25*K a.n<=(12715/10000:J)*((a.n:J)*a.S.a0):=by
  have m:=A2 a.hCR.le b.le;have o:(a.n:J)*(a.S.m0+25/K a.n)=(a.n:J)*a.S.m0+25*K a.n:=by
   have:(a.n:J)/K a.n=K a.n:=(by rw[div_eq_iff e.ne',Fz b.le])
   calc
    (a.n:J)*(a.S.m0+25/K a.n)=(a.n:J)*a.S.m0+25*((a.n:J)/K a.n):=by ring
    _ = (a.n:J)*a.S.m0+25*K a.n:=by rw[this]
  linarith
 have f:(a.ℓ:J)*(a.n:J)*a.S.a0<=(a.L:J):=(by have:(0:J)<=(wh a.n:J):=B2 _;linarith[a.hLg]);have i:(wt a.n:J)*wI a.Q a.n a.Nt+(a.ℓ:J)*((a.n:J)*a.S.m0+25*K a.n)<=(12718/10000:J)*(a.L:J):=(by have j:(0:J)<=(a.ℓ:J):=B2 _;have p:(a.ℓ:J)*((a.n:J)*a.S.m0+25*K a.n) <=(12715/10000:J)*((a.ℓ:J)*(a.n:J)*a.S.a0):=(by nlinarith);linarith[a.hlC])
 calc
  _ = ((wt a.n:J)*wI a.Q a.n a.Nt+(a.ℓ:J)*((a.n:J)*a.S.m0+25*K a.n))/(R*(c:J)):=by dsimp only[qB.tD,wt];push_cast;ring
  _<=(12718/10000:J)*(a.L:J)/(R*(c:J)):=D0 i d.le
lemma qB.arm_ok (a:qB) {ρ:A} (hE:0<ρ) {ωx:q4} {ωd:qu} {p:O×V} {vs:Z} {s:I 3} (hs:CX ωx) {d:X O} {hK:qy} (ht:d≠[]) (hu:d.Nodup) (o:∀ v∈d,(some v:Z)∉({vs}:F Z)/\(some v:Z)∈hK.2) (hg:∀ v∈d,v∈qb a.L (qf a.n) ωx p) (h8:qA (q6 ωx) vs d) (hL:qw ωd vs d<=((a.eCl p s).length:J)*a.tD ρ) (q:Bn (q6 ωx) (qe vs d) ∈ qa a.Q (q5 (qn a.L (qf a.n) a.Q p) (qV a.Q a.n s))) (up:Bool) (e:O) (T_v:q7 a.S.St (a.ℓ*a.n)) (h:qr a.S a.n (zb a.n a.ℓ s up) a.ℓ 0 0 T_v.tST) (l j hw:qy) (b:X O) (hb:hK.2⊆l.2) (hc:l.2⊆j.2) (t:e∈ql a.Q ωx (q5 (qn a.L (qf a.n) a.Q p) (qV a.Q a.n s))) (hx:(some e:Z)∉hK.2) (u:(some e:Z)∈l.2) (hS:ωd s(qe vs d,some e)<=a.tD ρ) (r:T_v.rVt=some e) (hF:T_v.rCl=qV a.Q a.n s) (hy:T_v.Vl a.hQ a.hM a.L (qf a.n) ρ ωx ωd p l.2 j.1 j.2) (hz:((qH a.Q (q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v h).2 (if up then a.rUp else a.rLo)).map (q5 (qn a.L (qf a.n) a.Q p))).length<=qT a.n) (hex_in:∀ c∈(qH a.Q (q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v h).2 (if up then a.rUp else a.rLo)).map (q5 (qn a.L (qf a.n) a.Q p)),c∈qE a.L (qf a.n) a.Q p) (hj:b.length=((qH a.Q (q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v h).2 (if up then a.rUp else a.rLo)).map (q5 (qn a.L (qf a.n) a.Q p))).length) (hnd_ex:b.Nodup) (hmem_ex:∀ v∈b,(some v:Z)∉j.2/\(some v:Z)∈hw.2) (hcells_ex:∀ i (hi1:i< b.length) (hi2:i<((qH a.Q (q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v h).2 (if up then a.rUp else a.rLo)).map (q5 (qn a.L (qf a.n) a.Q p))).length),b[i]'hi1∈ql a.Q ωx (((qH a.Q (q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v h).2 (if up then a.rUp else a.rLo)).map (q5 (qn a.L (qf a.n) a.Q p)))[i]'hi2)) (hdel_ex:qw ωd (qe (some e) (q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v h).1) b <=(((qH a.Q (q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v h).2 (if up then a.rUp else a.rLo)).map (q5 (qn a.L (qf a.n) a.Q p))).length:J)*a.tD ρ):
 let x:=q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v h
 (d++ e::(x.1++ b))≠[]/\
 (d++ e::(x.1++ b)).Nodup/\
 (∀ v∈d++ e::(x.1++ b),v∈qb a.L (qf a.n) ωx p)/\
 qA (q6 ωx) vs (d++ e::(x.1++ b))/\
 qw ωd vs (d++ e::(x.1++ b)) <=(12718/10000:J)*(a.L:J)/(R*(ρ:J))/\
 (∃ w_ex,qe vs (d++ e::(x.1++ b))=some w_ex/\w_ex∈qb a.L (qf a.n) ωx p/\q6 ωx w_ex∈qa a.Q (if up then w2 a.L (qf a.n) a.Q p else wj a.L (qf a.n) a.Q p)):=by
 have hN:0< a.Q:=(by have:=a.hQ;omega);have hh:qf a.n/2=qz a.n:=(by dsimp only[qf,qz];omega);let x:=q7.pPt (L:=a.L) (W:=qf a.n) a.hQ a.hM T_v h;let f:=(qH a.Q x.2 (if up then a.rUp else a.rLo)).map (q5 (qn a.L (qf a.n) a.Q p));have hlen_ex':b.length=f.length:=hj;have hA:e∈qb a.L (qf a.n) ωx p:=qX hN (a.hCa p s) t;have hk:Bn (q6 ωx) T_v.rVt∈qa a.Q (q5 (qn a.L (qf a.n) a.Q p) T_v.rCl):=(by rw[r,hF];simpa[Bn] using w9 hs t);have hG:=(q7.eSP (L:=a.L) (W:=qf a.n) a.hQ a.hM a.ℓ 0 0 T_v (by simp) (by simp) h).choose_spec.choose_spec;obtain⟨_,hD,k,hr,he,_,_,_,z,_,_⟩:=hG ρ hE ωx hs ωd p l.2 j.1 j.2 hy hk;have hB:qA (q6 ωx) (some e) x.1:=r ▸ hr;have hO:qw ωd (some e) x.1 <=(a.ℓ:J)*((a.n:J)*a.S.m0+25*K a.n)/(R*(ρ:J)):=r ▸ he;have h0:Bn (q6 ωx) (qe (some e) x.1) ∈ qa a.Q (q5 (qn a.L (qf a.n) a.Q p) x.2):=r ▸ z;have g:b≠[]:=(by intro hR;rw[hR,N5] at hlen_ex';have hU:0<(qH a.Q x.2 (if up then a.rUp else a.rLo)).length:=D8.mpr (zW a.Q x.2 _);dsimp only[f] at hlen_ex';rw[Dl] at hlen_ex';omega);have m:f=qH a.Q (q5 (qn a.L (qf a.n) a.Q p) x.2) (q5 (qn a.L (qf a.n) a.Q p) (if up then a.rUp else a.rLo)):=eD a.Q _ _ _;have hC:qA (q6 ωx) (qe (some e) x.1) b:=(by have hl:∀ {l₁ l₂:X (V×V)} (heq:l₁=l₂) (i:O) (h1:i< l₁.length) (h2:i< l₂.length),l₁[i]'h1=l₂[i]'h2:=(by rintro _ _ rfl _ _ _;rfl);refine eE a.hQ (c₁:=q5 (qn a.L (qf a.n) a.Q p) x.2) (c₂:=q5 (qn a.L (qf a.n) a.Q p) (if up then a.rUp else a.rLo)) (hlen_ex'.trans (L0 Ml m)) h0 ?_;intro i hi;have hP:=hl m.symm i (by rw[<- m];omega) (by omega);rw[hP];exact w9 hs (hcells_ex i hi (by omega)));have hn:(d++ e::(x.1++ b)).Nodup:=(by refine H9.mpr ⟨hu,GT.mpr ⟨?_,H9.mpr ⟨hD,hnd_ex,?_⟩⟩,?_⟩;{intro hm;rcases DA.mp hm with h1 | h2;{exact (k e h1).1 u};{exact (hmem_ex e h2).1 (hc u)}};{intro w hq w' hI hJ;subst hJ;exact (hmem_ex w hI).1 (k w hq).2.1};{intro w hq w' hI hJ;subst hJ;rcases Fs.mp hI with rfl | hrest;{exact hx (o w hq).2};{rcases DA.mp hrest with h1 | h2;{exact (k w h1).1 (hb (o w hq).2)};{exact (hmem_ex w h2).1 (hc (hb (o w hq).2))}}});have y:∀ v∈d++ e::(x.1++ b),v∈qb a.L (qf a.n) ωx p:=(by intro v hv;rcases DA.mp hv with h1 | h2;{exact hg v h1};{rcases Fs.mp h2 with rfl | h3;{exact hA};{rcases DA.mp h3 with h4 | h5;{exact (k v h4).2.2};{rcases DT h5 with⟨i,hi,rfl⟩;exact qX hN (hex_in _ (F4 (by omega))) (hcells_ex i hi (by omega))}}});have h6:qA (q6 ωx) vs (d++ e::(x.1++ b)):=(by rw[za];refine⟨h8,?_⟩;simp only[qA];refine⟨zp a.hQ (by simp;omega) (by simp;omega) (GN rfl) q (w9 hs t),?_⟩;rw[za];exact⟨hB,hC⟩);have h7:qw ωd vs (d++ e::(x.1++ b)) <=(12718/10000:J)*(a.L:J)/(R*(ρ:J)):=(by rw[zg,qw,zg];have h1:((a.eCl p s).length:J)*a.tD ρ<=(wH a.n:J)*a.tD ρ:=Aa (by exact_mod_cast a.hent_len p s) (a.hTd hE);have h2:(f.length:J)*a.tD ρ<=(qT a.n:J)*a.tD ρ:=Aa (by exact_mod_cast hz) (a.hTd hE);linarith[a.delay_master hE]);have hd:∃ w_ex,qe vs (d++ e::(x.1++ b))=some w_ex/\w_ex∈qb a.L (qf a.n) ωx p/\q6 ωx w_ex∈qa a.Q (if up then w2 a.L (qf a.n) a.Q p else wj a.L (qf a.n) a.Q p):=by
  refine⟨b.getLast g,?_,?_,?_⟩;{rw[z1,wO,z1];simp[qe,List.getLast?_eq_some_getLast g]};{exact y _ (DA.mpr (Fx (A7 _ (DA.mpr (Fx (Le g))))))}
  .
   have ho:=hcells_ex (b.length-1) (by have:=D8.mpr g;omega) (by have:=D8.mpr g;omega);have h9:b[b.length-1]'(by have:=D8.mpr g;omega)=b.getLast g:=
    (Fi g).symm
   rw[h9] at ho;have hp:f[b.length-1]'(by have:=D8.mpr g;omega)=
    (if up then w2 a.L (qf a.n) a.Q p else wj a.L (qf a.n) a.Q p):=by
    have hH:f≠[]:=(by simp[f,zW]);have h1:f[b.length-1]'(by have:=D8.mpr g;omega)=f.getLast hH:=(by rw[Fi];congr 1;omega);rw[h1];dsimp only[f];rw[MW,js]
    cases up<;>simp[qB.rUp,qB.rLo,w2,wj,hh]
   rw[hp] at ho;exact w9 hs ho
 exact⟨by simp[ht],hn,y,h6,h7,hd⟩
lemma qB.bPs (d:qB) {ρ:A} (hN:0<ρ) {ωx:q4} {p:O×V} {vs:Z} {s:I 3} (hS:CX ωx) (ku:wg d.L (qf d.n) d.Q ωx p vs s) {ωd:qu} {pU pD:X O} (e:((d.bCP ρ hN ωx p vs s).eval ωd).1=some (pU,pD)):pU≠[]/\pU.Nodup/\(∀ v∈pU,v∈qb d.L (qf d.n) ωx p)/\qA (q6 ωx) vs pU/\qw ωd vs pU<=(12718/10000:J)*(d.L:J)/(R*(ρ:J))/\(∃ w_up,qe vs pU=some w_up/\w_up∈qb d.L (qf d.n) ωx p/\q6 ωx w_up∈qa d.Q (w2 d.L (qf d.n) d.Q p))/\pD≠[]/\pD.Nodup/\(∀ v∈pD,v∈qb d.L (qf d.n) ωx p)/\qA (q6 ωx) vs pD/\qw ωd vs pD<=(12718/10000:J)*(d.L:J)/(R*(ρ:J))/\(∃ w_dn,qe vs pD=some w_dn/\w_dn∈qb d.L (qf d.n) ωx p/\q6 ωx w_dn∈qa d.Q (wj d.L (qf d.n) d.Q p)):=by
 have ka:0< d.Q:=(by have:=d.hQ;omega);have hTd:=d.hTd hN;dsimp only[qB.bCP] at e;rw[q3.eBd] at e;have hz:=zo (Q:=d.Q) (K:=qh d.Q ρ) hTd (d.eCl p s) vs (∅,{vs}) (Hz _) (FE _) (DO _) (ωx:=ωx) (ωd:=ωd);rcases hr1:(qt d.Q (qh d.Q ρ) (d.tD ρ) ωx vs (d.eCl p s) (∅,{vs})).eval ωd with⟨o1,kz⟩;simp only[hr1] at hz e
 cases o1 with
 | none=>simp[q3.eval] at e
 | some f=>
  dsimp only at e;obtain⟨o,hF,hw,g,hx,hO,_⟩:=hz.2.2.2.2 f rfl;rw[q3.eBd] at e;have h4:=jx (Q:=d.Q) (m:=2*d.Nt) (Ks:=qh d.Q ρ/(2*d.Nt)) (tM:=d.tD ρ) (ωx:=ωx) (u:=qe vs f) (c_ent:=q5 (qn d.L (qf d.n) d.Q p) (qV d.Q d.n s)) (st:=kz) (ωd:=ωd) hz.1 hO;rcases hr2:(wm d.Q (2*d.Nt) (qh d.Q ρ/(2*d.Nt)) (d.tD ρ) ωx (qe vs f) (q5 (qn d.L (qf d.n) d.Q p) (qV d.Q d.n s)) kz).eval ωd with⟨o2,k7⟩;simp only[hr2] at h4 e
  cases o2 with
  | none=>simp[q3.eval] at e
  | some hd=>
   dsimp only at e;obtain⟨hE,hb⟩:=h4.2.2.2.2 hd rfl;set x:X O:=Bs λ k:I d.Nt=>hd ⟨k.1,by omega⟩;set h5:X O:=Bs λ k:I d.Nt=>hd ⟨d.Nt+k.1,by omega⟩;have kb:x.Nodup:=(FI).mpr λ a b h=>DZ (by have:=L0 G6 (hE h);simpa using this);have kc:h5.Nodup:=(FI).mpr λ a b h=>DZ (by have:=L0 G6 (hE h);simpa using this);have kd:∀ r∈x,(some r:Z)∈k7.2/\(some r:Z)∉k7.1/\r∈qb d.L (qf d.n) ωx p:=(by intro r hr;rcases Bu.mp hr with⟨k,rfl⟩;have hk:=hb ⟨k.1,by omega⟩;exact⟨hk.2.2.1,hk.2.2.2.1,qX ka (d.hCa p s) hk.1⟩);have hU:=wB d.hQ d.hM hN hS (d.WF s true) (d.hCi s) (λ T hT=>⟨(d.hWS s true).1 T hT |>.2,d.hBg s true T hT⟩) x kb k7 h4.2.1 kd;have hA:=(hU.1 ∅ (by simp[qN])).ePt ωd;rw[q3.eBd] at e;rcases hr3:(qI d.hQ d.hM d.L (qf d.n) ρ hN ωx p (d.ℓ*d.n) d.bg (d.WF s true) (qV d.Q d.n s) x k7).eval ωd with⟨o3,kh⟩;simp only[hr3] at hA e
   cases o3 with
   | none=>simp[q3.eval] at e
   | some k8=>
    rcases k8 with⟨q,T_up⟩;dsimp only at e;split_ifs at e with ht t
    .
     set hh:=q7.pPt (L:=d.L) (W:=qf d.n) d.hQ d.hM T_up ht;set h6:=(qH d.Q hh.2 d.rUp).map (q5 (qn d.L (qf d.n) d.Q p));have h7:∀ c∈h6,c∈qE d.L (qf d.n) d.Q p:=λ c hc=>by
      rcases Dc.mp hc with⟨cr,ks,rfl⟩;simpa using (qR d.L (qf d.n) d.Q (0,p.2) cr p.1).mpr (wF d.hQ t.2.2.1 d.hup_in cr ks)
     have h8:=zo (Q:=d.Q) (K:=qh d.Q ρ) hTd h6 (qe (some q) hh.1) kh hA.1 t.1 t.2.1 (ωx:=ωx) (ωd:=ωd);have hB:=(wS (K:=qh d.Q ρ) (tM:=d.tD ρ) (ωx:=ωx) ka h6 (qe (some q) hh.1) kh ∅ hA.1 t.1 t.2.1 (by simp[qN]) h7).ePt ωd;rw[q3.eBd] at e;rcases hr4:(qt d.Q (qh d.Q ρ) (d.tD ρ) ωx (qe (some q) hh.1) h6 kh).eval ωd with⟨o4,k0⟩;simp only[hr4] at h8 hB e
     cases o4 with
     | none=>simp[q3.eval] at e
     | some h0=>
      dsimp only at e;obtain⟨hG,hP,hH,hn,hI,_,_⟩:=h8.2.2.2.2 h0 rfl;have kf:∀ r∈h5,(some r:Z)∈k0.2/\(some r:Z)∉k0.1/\r∈qb d.L (qf d.n) ωx p:=(by intro r hr;rcases Bu.mp hr with⟨k,rfl⟩;have hk:=hb ⟨d.Nt+k.1,by omega⟩;have kg:∀ r'∈x,(some (hd ⟨d.Nt+k.1,by omega⟩):Z)≠ some r':=(by intro r' kE kx;rcases Bu.mp kE with⟨k',rfl⟩;have:=L0 G6 (hE (AP.inj kx));simp at this;omega);have kn:=hA.2.2.2.1 _ hk.2.2.1 kg hk.2.2.2.1;exact⟨hB.2.2.1 (hA.2.2.1 hk.2.2.1),hB.2.2.2.2.1 _ (hA.2.2.1 hk.2.2.1) (H1 (t.2.2.2.2.2 _ hr)) kn,qX ka (d.hCa p s) hk.1⟩);have hV:=wB d.hQ d.hM hN hS (d.WF s false) (d.hCi s) (λ T hT=>⟨(d.hWS s false).1 T hT |>.2,d.hBg s false T hT⟩) h5 kc k0 h8.1 kf;have ko:=(hV.1 ∅ (by simp[qN])).ePt ωd;rw[q3.eBd] at e;rcases hr5:(qI d.hQ d.hM d.L (qf d.n) ρ hN ωx p (d.ℓ*d.n) d.bg (d.WF s false) (qV d.Q d.n s) h5 k0).eval ωd with⟨o5,kt⟩;simp only[hr5] at ko e
      cases o5 with
      | none=>simp[q3.eval] at e
      | some k9=>
       rcases k9 with⟨z,T_dn⟩;dsimp only at e;split_ifs at e with hu hg
       .
        set hC:=q7.pPt (L:=d.L) (W:=qf d.n) d.hQ d.hM T_dn hu;set hj:=(qH d.Q hC.2 d.rLo).map (q5 (qn d.L (qf d.n) d.Q p));have hD:∀ c∈hj,c∈qE d.L (qf d.n) d.Q p:=λ c hc=>by
         rcases Dc.mp hc with⟨cr,ks,rfl⟩;simpa using (qR d.L (qf d.n) d.Q (0,p.2) cr p.1).mpr (wF d.hQ hg.2.2.1 d.hdn_in cr ks)
        have hW:=zo (Q:=d.Q) (K:=qh d.Q ρ) hTd hj (qe (some z) hC.1) kt ko.1 hg.1 hg.2.1 (ωx:=ωx) (ωd:=ωd);rw[q3.eBd] at e;rcases hr6:(qt d.Q (qh d.Q ρ) (d.tD ρ) ωx (qe (some z) hC.1) hj kt).eval ωd with⟨o6,kG⟩;simp only[hr6] at hW e
        cases o6 with
        | none=>simp[q3.eval] at e
        | some h3=>
         dsimp only at e;obtain⟨hJ,hR,hK,ho,hL,_,_⟩:=hW.2.2.2.2 h3 rfl;have hX:(f++ q::(hh.1++ h0),f++ z::(hC.1++ h3))=(pU,pD):=(by simpa[q3.eval] using e);rcases DW.inj hX with⟨rfl,rfl⟩;have y:f≠[]:=(by intro ky;rw[ky] at o;simp[qB.eCl] at o);have hq:∀ v∈f,v∈qb d.L (qf d.n) ωx p:=λ v hv=>by
          rcases DT hv with⟨i,hi,rfl⟩;exact qX ka (d.hent_in p s _ (F4 (by omega))) (g i hi (by omega))
         have hf:qA (q6 ωx) vs f:=by
          rcases d.hseed_cell ku with⟨ki,kw,hy,k1⟩
          cases f with
          | nil=>exact Di rfl y
          | cons v0 kJ=>
           simp only[qA];have hs:q6 ωx v0∈qa d.Q (q5 (qn d.L (qf d.n) d.Q p) (0,qQ (qz d.n) s*(d.Q:V))):=(by have:=g 0 (by simp) (by simp[qB.eCl]);simpa[qB.eCl] using w9 hS this);have kK:(1:V)<=((d.Q/2:O):V):=(by have:=d.hQ;omega);have hY:|(q5 (qn d.L (qf d.n) d.Q p) (0,qQ (qz d.n) s*(d.Q:V))).1-ki.1| <=((d.Q/2:O):V):=(by rw[FW];linarith);refine⟨zp d.hQ hY (by rw[hy];simp;omega) (Fx hy.symm) k1 hs,?_⟩;have he:=eD d.Q (qn d.L (qf d.n) d.Q p) (0,qQ (qz d.n) s*(d.Q:V)) (qV d.Q d.n s);have k4:∀ {l₁ l₂:X (V×V)} (kx:l₁=l₂) (i:O) (h1:i< l₁.length) (h2:i< l₂.length),l₁[i]'h1=l₂[i]'h2:=(by rintro _ _ rfl _ _ _;rfl);refine eE d.hQ (c₁:=q5 (qn d.L (qf d.n) d.Q p) (0,qQ (qz d.n) s*(d.Q:V))) (c₂:=q5 (qn d.L (qf d.n) d.Q p) (qV d.Q d.n s)) ?_ (by simpa[Bn] using hs) ?_;{rw[<- he,Dl];simp only[qB.eCl,AZ,Dl] at o;omega}
           .
            intro i hi;have hi_ent:i+1<(d.eCl p s).length:=(by simp[qB.eCl] at o ⊢;omega);have hi_map:i<((qH d.Q (0,qQ (qz d.n) s*(d.Q:V)) (qV d.Q d.n s)).map (q5 (qn d.L (qf d.n) d.Q p))).length:=(by simp only[qB.eCl,AZ,Dl] at o ⊢;omega);have kj:=g (i+1) (by simp;exact hi) hi_ent;have k5:(d.eCl p s)[i+1]'hi_ent=(qH d.Q (q5 (qn d.L (qf d.n) d.Q p) (0,qQ (qz d.n) s*(d.Q:V))) (q5 (qn d.L (qf d.n) d.Q p) (qV d.Q d.n s)))[i]'(by rw[<- he];exact hi_map):=
             (show (d.eCl p s)[i+1]'hi_ent=((qH d.Q (0,qQ (qz d.n) s*(d.Q:V)) (qV d.Q d.n s)).map (q5 (qn d.L (qf d.n) d.Q p)))[i]'hi_map by
              simp only[qB.eCl,Hp,M3]).trans
              (k4 he i hi_map _)
            rw[k5] at kj;exact w9 hS kj
         have w:Bn (q6 ωx) (qe vs f) ∈ qa d.Q (q5 (qn d.L (qf d.n) d.Q p) (qV d.Q d.n s)):=(by have kp:d.eCl p s≠[]:=(by simp[qB.eCl]);have k6:(d.eCl p s).getLast kp=q5 (qn d.L (qf d.n) d.Q p) (qV d.Q d.n s):=(by simp only[qB.eCl,Hp];have kq:(qH d.Q (0,qQ (qz d.n) s*(d.Q:V)) (qV d.Q d.n s)).map (q5 (qn d.L (qf d.n) d.Q p))≠[]:=(by simp[zW]);rw[List.getLast_cons kq,MW,js]);have kv:0< f.length:=D8.mpr y;have kk:=g (f.length-1) (by omega) (by omega);have hZ:qe vs f=some (f[f.length-1]'(by omega)):=(by simp[qe,List.getLast?_eq_some_getLast y,Fi]);have kr:(d.eCl p s)[f.length-1]'(by omega)=q5 (qn d.L (qf d.n) d.Q p) (qV d.Q d.n s):=(by rw[<- k6,Fi];congr 1;omega);rw[kr] at kk;rw[hZ];simpa[Bn] using w9 hS kk);have h9:=hU.2.2.1 ωd q T_up (by rw[hr3]);rw[hr3] at h9;rcases Bu.mp h9.1 with⟨kB,k2⟩;have hl:=hb ⟨kB.1,by omega⟩;rw[k2] at hl;have j:=d.arm_ok hN hS y hF hw hq hf hx w true q T_up ht k7 kh k0 h0 h4.2.2.1 hA.2.2.1 hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.2.2 h9.2.2.1 h9.2.2.2.1 h9.2.2.2.2 t.2.2.2.1 h7 hG hP hH hn hI;have ha:=hV.2.2.1 ωd z T_dn (by rw[hr5]);rw[hr5] at ha;rcases Bu.mp ha.1 with⟨kC,k3⟩;have hm:=hb ⟨d.Nt+kC.1,by omega⟩;rw[k3] at hm;have l:=d.arm_ok hN hS y hF hw hq hf hx w false z T_dn hu k0 kt kG h3 (h4.2.2.1.trans (hA.2.2.1.trans h8.2.2.1)) ko.2.2.1 hm.1 hm.2.1 (h8.2.2.1 (hA.2.2.1 hm.2.2.1)) hm.2.2.2.2.2 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 hg.2.2.2.1 hD hJ hR hK ho hL;exact⟨j.1,j.2.1,j.2.2.1,j.2.2.2.1,j.2.2.2.2.1,by simpa using j.2.2.2.2.2,
          l.1,l.2.1,l.2.2.1,l.2.2.2.1,l.2.2.2.2.1,
          by simpa using l.2.2.2.2.2⟩
       {simp[q3.eval] at e};{simp[q3.eval] at e}
    {simp[q3.eval] at e};{simp[q3.eval] at e}
lemma eN :∃(Q L W:O) (Kn:A->O) (ρ₀:A) (d:A->q4->O×V->Z->I 3->qu->W0 (X O×X O)),10<=Q/\1<=L/\2<=W/\F5 W/\0<ρ₀/\∀(j:A),ρ₀≤ j->(∀ p:O×V,PX j {f | ¬ PF L W Q (Kn j) f p}≤ E (1/20000))/\(∀(f:q4) (p:O×V) (vs:Z) (s:I 3),CX f->F5 ((p.1:V)+p.2)->PF L W Q (Kn j) f p->wg L W Q f p vs s->(∀ m o,(∀ e∈w5 L W f p,m e=o e)->d j f p vs s m=d j f p vs s o)/\B {g | d j f p vs s g=none}/\(∀ a,B {g | d j f p vs s g=a})/\PD {g | d j f p vs s g=none}<=E (1/20000)/\(∀ g z pD,d j f p vs s g=some (z,pD)->z≠[]/\z.Nodup/\(∀ v∈z,v∈qb L W f p)/\qA (q6 f) vs z/\qw g vs z<=(12718/10000:J)*(L:J)/(R*(j:J))/\(∃ w_up,qe vs z=some w_up/\w_up∈qb L W f p/\q6 f w_up∈qa Q (w2 L W Q p))/\pD≠[]/\pD.Nodup/\(∀ v∈pD,v∈qb L W f p)/\qA (q6 f) vs pD/\qw g vs pD<=(12718/10000:J)*(L:J)/(R*(j:J))/\(∃ w_dn,qe vs pD=some w_dn/\w_dn∈qb L W f p/\q6 f w_dn∈qa Q (wj L W Q p)))):=by
 obtain⟨b⟩:=u9;let d (j:A) (f:q4) (p:O×V) (vs:Z) (s:I 3) (g:qu):W0 (X O×X O):=if k:0< j then ((b.bCP j k f p vs s).eval g).1 else none;refine⟨b.Q,b.L,qf b.n,b.Kn,b.ρ₀,d,b.hQ,b.hLp,by dsimp only[qf];have:=b.h10;omega,⟨2*b.n,by dsimp only[qf];omega⟩,b.hRp,?_⟩;intro j l;have k:0< j:=AV b.hRp l;obtain⟨h3,h4,_,_,_⟩:=b.hRs j l;constructor
 .
  intro p;have q:(qE b.L (qf b.n) b.Q p).card=(qc b.L (qf b.n) b.Q).card:=by
   refine Fg (λ c _=>(c.1-(qn b.L (qf b.n) b.Q p).1,c.2-(qn b.L (qf b.n) b.Q p).2))
    (λ c hc=>by
     have:=(qR b.L (qf b.n) b.Q (0,p.2) (c.1-(qn b.L (qf b.n) b.Q p).1,c.2-(qn b.L (qf b.n) b.Q p).2) p.1).mp;simp only[q5,qn,add_sub_cancel] at this;exact this hc)
    (λ h7 _ h8 _ y=>An (by have:=L0 Bg y;omega) (by have:=L0 DG y;omega))
    (λ c hc=>⟨q5 (qn b.L (qf b.n) b.Q p) c,by simpa using (qR b.L (qf b.n) b.Q (0,p.2) c p.1).mpr hc,
     by simp[q5]⟩)
  refine (jK b.hQ k h3 p).trans ?_;rwa[q]
 {intro f p vs s w h1 h2 r;have h:∀ g,d j f p vs s g=((b.bCP j k f p vs s).eval g).1:=λ _=>FK k;have h5:=b.boxCrossProg_sf k w (p:=p) (vs:=vs) (s:=s);have u:=b.boxCrossProg_inSet k w h1 r;have i:=λ P=>q3.mEP (b.bCP j k f p vs s) h5.tFr P;refine⟨?_,?_,?_,?_,?_⟩;{intro m o y;rw[h,h];exact L0 Bg (u.eval_congr y)};{have:{g | d j f p vs s g=none}={g | ((b.bCP j k f p vs s).eval g).1=none}:=(by ext g;simp[h]);rw[this];exact (i (λ x=>x.1=none)).1};{intro a;have:{g | d j f p vs s g=a}={g | ((b.bCP j k f p vs s).eval g).1=a}:=(by ext g;simp[h]);rw[this];exact (i (λ x=>x.1=a)).1};{have:{g | d j f p vs s g=none}={g | ((b.bCP j k f p vs s).eval g).1=none}:=(by ext g;simp[h]);rw[this,(i (λ x=>x.1=none)).2];exact b.bPn l w h2};{intro g z pD t;rw[h] at t;exact b.bPs k w r t}}
def wf (openSite:O×V->Prop):O->V->Prop
 | 0,j=>j=0/\openSite (0,0)
 | i+1,j=>openSite (i+1,j)/\(wf openSite i (j-1)\/wf openSite i (j+1))
lemma wf.abs_le {a:O×V->Prop} {i:O} {j:V} (h:wf a i j):|j|<=(i:V):=by
 induction i generalizing j with
 | zero=>rcases h with⟨rfl,_⟩;simp
 | succ i' ih=>rcases h.2 with b | h2;{have:=ih b;rw[_root_.abs_le] at this ⊢;omega};{have:=ih h2;rw[_root_.abs_le] at this ⊢;omega}
lemma wf.even_sum {a:O×V->Prop} {i:O} {j:V} (h:wf a i j):F5 ((i:V)+j):=by
 induction i generalizing j with
 | zero=>rcases h with⟨rfl,_⟩;simp
 | succ i' ih=>rcases h.2 with b | h2;{rcases ih b with⟨k,c⟩;exact⟨k+1,by omega⟩};{rcases ih h2 with⟨k,c⟩;exact⟨k,by omega⟩}
inductive wi:Type
 | NE | SE | SW | NW
 deriving Kk
instance:Dx wi where
 elems:={.NE,.SE,.SW,.NW}
 complete:=λ d=>by cases d<;>simp
def wi.dx:wi->V
 | .NE=>1 | .SE=>1 | .SW=>-1 | .NW=>-1
def wi.dy:wi->V
 | .NE=>1 | .SE=>-1 | .SW=>-1 | .NW=>1
def wi.turnLeft:wi->wi
 | .NE=>.NW | .SE=>.NE | .SW=>.SE | .NW=>.SW
def wi.tRg:wi->wi
 | .NE=>.SE | .SE=>.SW | .SW=>.NW | .NW=>.NE
def wi.rev:wi->wi
 | .NE=>.SW | .SE=>.NW | .SW=>.NE | .NW=>.SE
abbrev qP:=(V×V)×wi
def qP.head (e:qP):V×V:=(e.1.1+e.2.dx,e.1.2+e.2.dy)
def qP.rDm (e:qP):V×V:=match e.2 with
 | .NE=>(e.1.1+1,e.1.2)
 | .SE=>(e.1.1,e.1.2-1)
 | .SW=>(e.1.1-1,e.1.2)
 | .NW=>(e.1.1,e.1.2+1)
def qP.lDm (e:qP):V×V:=match e.2 with
 | .NE=>(e.1.1,e.1.2+1)
 | .SE=>(e.1.1+1,e.1.2)
 | .SW=>(e.1.1,e.1.2-1)
 | .NW=>(e.1.1-1,e.1.2)
lemma qP.lCR (e:qP):(e.2=.SE->e.lDm=(e.rDm.1+1,e.rDm.2+1))/\(e.2=.SW->e.lDm=(e.rDm.1+1,e.rDm.2-1)):=by
 cases e with | mk u d=>
  cases d<;>simp[qP.lDm,qP.rDm]
def wz (C:F (V×V)):F qP:=
 (C.biUnion λ p=>
  {((p.1-1,p.2),wi.NE),((p.1,p.2+1),wi.SE),((p.1+1,p.2),wi.SW),((p.1,p.2-1),wi.NW)}).filter
  (λ e=>e.rDm∈C/\e.lDm∉C)
lemma z5 (C:F (V×V)) (e:qP):e∈wz C↔e.rDm∈C/\e.lDm∉C:=by
 simp only[wz,C0,B7,AL,KD];constructor;{exact λ h=>h.2}
 .
  rintro⟨a,b⟩;refine⟨⟨e.rDm,a,?_⟩,a,b⟩;rcases e with⟨⟨x,y⟩,d⟩
  cases d<;>simp[qP.rDm]
def w6 (C:F (V×V)) (e:qP):qP:=
 let v:=e.head
 let a:qP:=(v,e.2.turnLeft)
 let b:qP:=(v,e.2)
 let c:qP:=(v,e.2.tRg)
 if a.rDm∈C then a
 else if b.rDm∈C then b
 else c
def z4 (C:F (V×V)) (e:qP):qP:=
 let u:=e.1
 let a (d:wi):qP:=((u.1-d.dx,u.2-d.dy),d)
 let b:=a e.2.tRg
 let c:=a e.2
 let f:=a e.2.turnLeft
 if b.rDm∈C then b
 else if c.rDm∈C then c
 else f
lemma jY {C:F (V×V)} {e:qP} (b:e∈wz C):w6 C e∈wz C:=by
 rw[z5] at b ⊢
 rcases e with⟨⟨x,y⟩,d⟩
 cases d <;>
  simp only[w6,qP.head,wi.dx,wi.dy,wi.turnLeft,wi.tRg,qP.rDm,qP.lDm] at b ⊢
 {by_cases h1:(x+1,y+1+1)∈C;{simp only[h1,↓reduceIte,Db];have a:(x+1-1,y+1)=(x,y+1):=An (by omega) rfl;rw[a];exact b.2};{simp only[h1,↓reduceIte];by_cases h2:(x+1+1,y+1)∈C;{simp only[h2,↓reduceIte,Db];exact h1};{simp only[h2,↓reduceIte];have a:(x+1,y+1-1)=(x+1,y):=An rfl (by omega);rw[a];exact⟨b.1,not_false⟩}}};{by_cases h1:(x+1+1,y+-1)∈C;{simp only[h1,↓reduceIte,Db];have a:(x+1,y+-1+1)=(x+1,y):=An rfl (by omega);rw[a];exact b.2};{simp only[h1,↓reduceIte];by_cases h2:(x+1,y+-1-1)∈C;{simp only[h2,↓reduceIte,Db];exact h1};{simp only[h2,↓reduceIte];have a:(x+1-1,y+-1)=(x,y-1):=An (by omega) (by omega);rw[a];exact⟨b.1,not_false⟩}}};{by_cases h1:(x+-1,y+-1-1)∈C;{simp only[h1,↓reduceIte,Db];have a:(x+-1+1,y+-1)=(x,y-1):=An (by omega) (by omega);rw[a];exact b.2};{simp only[h1,↓reduceIte];by_cases h2:(x+-1-1,y+-1)∈C;{simp only[h2,↓reduceIte,Db];exact h1};{simp only[h2,↓reduceIte];have a:(x+-1,y+-1+1)=(x-1,y):=An (by omega) (by omega);rw[a];exact⟨b.1,not_false⟩}}};{by_cases h1:(x+-1-1,y+1)∈C;{simp only[h1,↓reduceIte,Db];have a:(x+-1,y+1-1)=(x-1,y):=An (by omega) (by omega);rw[a];exact b.2};{simp only[h1,↓reduceIte];by_cases h2:(x+-1,y+1+1)∈C;{simp only[h2,↓reduceIte,Db];exact h1};{simp only[h2,↓reduceIte];have a:(x+-1+1,y+1)=(x,y+1):=An (by omega) rfl;rw[a];exact⟨b.1,not_false⟩}}}
lemma wZ {C:F (V×V)} {e:qP} (f:e∈wz C):z4 C (w6 C e)=e:=by
 rw[z5] at f;rcases e with⟨⟨x,y⟩,d⟩
 cases d <;>
  simp only[w6,z4,qP.head,wi.dx,wi.dy,wi.turnLeft,wi.tRg,qP.rDm,qP.lDm] at f ⊢
 {by_cases h:(x+1,y+1+1)∈C;{simp only[h,↓reduceIte];have g:(x+1-1+1,y+1-1)=(x+1,y):=An (by omega) (by omega);have h1':(x+1-1+1,y+1-1)∈C:=g ▸ f.1;simp only[h1',↓reduceIte];exact An (An (by dsimp only;omega) (by dsimp only;omega)) rfl};{simp only[h,↓reduceIte];by_cases j:(x+1+1,y+1)∈C;{simp only[j,↓reduceIte];have a:(x+1-1,y+1 - -1-1)=(x,y+1):=An (by omega) (by omega);have c:(x+1-1,y+1 - -1-1)∉C:=a ▸ f.2;have b:(x+1-1+1,y+1-1)=(x+1,y):=An (by omega) (by omega);have h2':(x+1-1+1,y+1-1)∈C:=b ▸ f.1;simp only[c,h2',↓reduceIte];exact An (An (by dsimp only;omega) (by dsimp only;omega)) rfl};{simp only[j,↓reduceIte];have a:(x+1 - -1-1,y+1 - -1)=(x+1,y+1+1):=An (by omega) (by omega);have c:(x+1 - -1-1,y+1 - -1)∉C:=a ▸ h;have b:(x+1-1,y+1 - -1-1)=(x,y+1):=An (by omega) (by omega);have i:(x+1-1,y+1 - -1-1)∉C:=b ▸ f.2;simp only[c,i,↓reduceIte];exact An (An (by dsimp only;omega) (by dsimp only;omega)) rfl}}};{by_cases h:(x+1+1,y+-1)∈C;{simp only[h,↓reduceIte];have g:(x+1-1,y+-1 - -1-1)=(x,y-1):=An (by omega) (by omega);have h1':(x+1-1,y+-1 - -1-1)∈C:=g ▸ f.1;simp only[h1',↓reduceIte];exact An (An (by dsimp only;omega) (by dsimp only;omega)) rfl};{simp only[h,↓reduceIte];by_cases j:(x+1,y+-1-1)∈C;{simp only[j,↓reduceIte];have a:(x+1 - -1-1,y+-1 - -1)=(x+1,y):=An (by omega) (by omega);have c:(x+1 - -1-1,y+-1 - -1)∉C:=a ▸ f.2;have b:(x+1-1,y+-1 - -1-1)=(x,y-1):=An (by omega) (by omega);have h2':(x+1-1,y+-1 - -1-1)∈C:=b ▸ f.1;simp only[c,h2',↓reduceIte];exact An (An (by dsimp only;omega) (by dsimp only;omega)) rfl};{simp only[j,↓reduceIte];have a:(x+1 - -1,y+-1-1+1)=(x+1+1,y+-1):=An (by omega) (by omega);have c:(x+1 - -1,y+-1-1+1)∉C:=a ▸ h;have b:(x+1 - -1-1,y+-1 - -1)=(x+1,y):=An (by omega) (by omega);have i:(x+1 - -1-1,y+-1 - -1)∉C:=b ▸ f.2;simp only[c,i,↓reduceIte];exact An (An (by dsimp only;omega) (by dsimp only;omega)) rfl}}};{by_cases h:(x+-1,y+-1-1)∈C;{simp only[h,↓reduceIte];have g:(x+-1 - -1-1,y+-1 - -1)=(x-1,y):=An (by omega) (by omega);have h1':(x+-1 - -1-1,y+-1 - -1)∈C:=g ▸ f.1;simp only[h1',↓reduceIte];exact An (An (by dsimp only;omega) (by dsimp only;omega)) rfl};{simp only[h,↓reduceIte];by_cases j:(x+-1-1,y+-1)∈C;{simp only[j,↓reduceIte];have a:(x+-1 - -1,y+-1-1+1)=(x,y-1):=An (by omega) (by omega);have c:(x+-1 - -1,y+-1-1+1)∉C:=a ▸ f.2;have b:(x+-1 - -1-1,y+-1 - -1)=(x-1,y):=An (by omega) (by omega);have h2':(x+-1 - -1-1,y+-1 - -1)∈C:=b ▸ f.1;simp only[c,h2',↓reduceIte];exact An (An (by dsimp only;omega) (by dsimp only;omega)) rfl};{simp only[j,↓reduceIte];have a:(x+-1-1+1,y+-1-1)=(x+-1,y+-1-1):=An (by omega) (by omega);have c:(x+-1-1+1,y+-1-1)∉C:=a ▸ h;have b:(x+-1 - -1,y+-1-1+1)=(x,y-1):=An (by omega) (by omega);have i:(x+-1 - -1,y+-1-1+1)∉C:=b ▸ f.2;simp only[c,i,↓reduceIte];exact An (An (by dsimp only;omega) (by dsimp only;omega)) rfl}}};{by_cases h:(x+-1-1,y+1)∈C;{simp only[h,↓reduceIte];have g:(x+-1 - -1,y+1-1+1)=(x,y+1):=An (by omega) (by omega);have h1':(x+-1 - -1,y+1-1+1)∈C:=g ▸ f.1;simp only[h1',↓reduceIte];exact An (An (by dsimp only;omega) (by dsimp only;omega)) rfl};{simp only[h,↓reduceIte];by_cases j:(x+-1,y+1+1)∈C;{simp only[j,↓reduceIte];have a:(x+-1-1+1,y+1-1)=(x-1,y):=An (by omega) (by omega);have c:(x+-1-1+1,y+1-1)∉C:=a ▸ f.2;have b:(x+-1 - -1,y+1-1+1)=(x,y+1):=An (by omega) (by omega);have h2':(x+-1 - -1,y+1-1+1)∈C:=b ▸ f.1;simp only[c,h2',↓reduceIte];exact An (An (by dsimp only;omega) (by dsimp only;omega)) rfl};{simp only[j,↓reduceIte];have a:(x+-1-1,y+1 - -1-1)=(x+-1-1,y+1):=An (by omega) (by omega);have c:(x+-1-1,y+1 - -1-1)∉C:=a ▸ h;have b:(x+-1-1+1,y+1-1)=(x-1,y):=An (by omega) (by omega);have i:(x+-1-1+1,y+1-1)∉C:=b ▸ f.2;simp only[c,i,↓reduceIte];exact An (An (by dsimp only;omega) (by dsimp only;omega)) rfl}}}
lemma eO (C:F (V×V)) (e:qP):(w6 C e).1=e.head:=by dsimp only[w6];split_ifs<;>rfl
lemma jt {C:F (V×V)} (h0:(0,0)∈C) (y:∀ p∈C,0≤ p.1):∃(L:O) (c:O->qP),4<=L/\c 0=((-1,0),wi.NE)/\(∀ t< L,c t∈wz C)/\(∀ t< L,(c (t+1)).1=(c t).head)/\c L=c 0/\A6 (λ t:I L=>c t.1):=by
 let z:qP:=((-1,0),wi.NE);have hc:z∈wz C:=(by rw[z5];refine⟨by simpa[z,qP.rDm] using h0,?_⟩;intro hb;have:=y _ hb;simp[z,qP.lDm] at this);let c:O->qP:=λ t=>(w6 C)^[t] z;have d:∀ t:O,c t∈wz C:=by
  intro t;induction t with
  | zero=>exact hc
  | succ t ih=>simpa[c,D3] using jY ih
 have g:∀ t:O,(c (t+1)).1=(c t).head:=λ t=>by
  simpa[c,D3] using eO C (c t)
 have r:∃ k:O,0< k/\c k=z:=by
  have s:¬ A6 c:=by
   intro u;have h6:∀ N:O,N≤(wz C).card:=λ N=>by
    have h8:(S N).image c⊆wz C:=(by intro e he;rcases A5.mp he with⟨t,_,rfl⟩;exact d t)
    calc
     N=(S N).card:=(MB N).symm
     _ = ((S N).image c).card:=(F3 _ u).symm
     _<=(wz C).card:=HA h8
   have:=h6 ((wz C).card+1);omega
  rw[A6] at s;push Not at s;rcases s with⟨a,b,x,h7⟩
  wlog q:a< b generalizing a b
  {exact this b a x.symm (H1 h7) (by omega)};have h:∀ n m:O,c (n+m)=c n->c m=z:=by
   intro n;induction n with
   | zero=>intro m hm;simpa[c] using hm
   | succ n ih=>intro m hm;have h1:c (n+1+m)=w6 C (c (n+m)):=(by rw[show n+1+m=(n+m)+1 by omega];exact D3 _ _ _);have h2:c (n+1)=w6 C (c n):=D3 _ _ _;rw[h1,h2] at hm;have j:=L0 (z4 C) hm;rw[wZ (d _),wZ (d _)] at j;exact ih m j
  exact⟨b-a,by omega,h a (b-a) (by rw[Fj q.le];exact x.symm)⟩
 let L:O:=Gw r;have i:0< L/\c L=z:=FV r;have o:∀ k:O,0< k->k< L->c k≠ z:=λ k hl hh=>by
  have:=GD r hh;tauto
 have h:∀ n m:O,c (n+m)=c n->c m=z:=by
  intro n;induction n with
  | zero=>intro m hm;simpa[c] using hm
  | succ n ih=>intro m hm;have h1:c (n+1+m)=w6 C (c (n+m)):=(by rw[show n+1+m=(n+m)+1 by omega];exact D3 _ _ _);have h2:c (n+1)=w6 C (c n):=D3 _ _ _;rw[h1,h2] at hm;have j:=L0 (z4 C) hm;rw[wZ (d _),wZ (d _)] at j;exact ih m j
 have u:A6 (λ t:I L=>c t.1):=(by intro a b x;by_contra h7;rcases GI (Kh h7) with q | q;{have h0':=h a.1 (b.1-a.1) (by rw[Fj q.le];exact x.symm);exact o (b.1-a.1) (by omega) (by omega) h0'};{have h0':=h b.1 (a.1-b.1) (by rw[Fj q.le];exact x);exact o (a.1-b.1) (by omega) (by omega) h0'});have f:∑ t∈S L,(c t).2.dx=0:=by
  have v:∀ k:O,∑ t∈S k,(c t).2.dx=(c k).1.1-(c 0).1.1:=by
   intro k;induction k with
   | zero=>simp
   | succ k ih=>rw[A8,ih];have hs:=L0 Bg (g k);dsimp only[qP.head] at hs;omega
  rw[v L,i.2];simp[c]
 have l:∑ t∈S L,(c t).2.dy=0:=by
  have v:∀ k:O,∑ t∈S k,(c t).2.dy=(c k).1.2-(c 0).1.2:=by
   intro k;induction k with
   | zero=>simp
   | succ k ih=>rw[A8,ih];have hs:=L0 DG (g k);dsimp only[qP.head] at hs;omega
  rw[v L,i.2];simp[c]
 have w:∀ t:O,(c (t+1)).2≠(c t).2.rev:=by
  intro t;have hw:c (t+1)=w6 C (c t):=D3 _ _ _;rw[hw];dsimp only[w6]
  cases (c t).2<;>split_ifs<;>simp[wi.turnLeft,wi.tRg,wi.rev]
 have hf:4<=L:=by
  by_contra q;have h4:L=1\/L=2\/L=3:=(by omega);rcases h4 with h1 | h2 | h3
  .
   rw[h1,KB] at f
   cases h0d:(c 0).2<;>simp[h0d,wi.dx] at f
  .
   rw[h2,A8,KB] at f l;have hg:=w 0
   cases h0d:(c 0).2<;>cases h1d:(c 1).2 <;>
    simp[h0d,h1d,wi.dx,wi.dy,wi.rev] at f l hg
  .
   rw[h3,A8,A8,KB] at f
   cases h0d:(c 0).2<;>cases h1d:(c 1).2<;>cases h2d:(c 2).2 <;>
    simp[h0d,h1d,h2d,wi.dx] at f
 exact⟨L,c,hf,rfl,λ t _=>d t,λ t _=>g t,i.2,u⟩
lemma jb {c:O×V->Prop} {M:O} (h0:c (0,0)) (hb:∀ j:V,¬ wf c M j):
 ∃(L:O) (b:I L->wi),4<=L/\
  ∃(S:F (O×V)),(∀ p∈S,p.1≤ M/\F5 ((p.1:V)+p.2)/\¬ c p)/\L<=4*S.card/\
   S=((U:F (I L)).filter (λ t=>b t=.SE\/b t=.SW)).image
    (λ t=>
     let u:V×V:=(-1+∑ k∈U.filter (λ k:I L=>k.1< t.1),(b k).dx,∑ k∈U.filter (λ k:I L=>k.1< t.1),(b k).dy)
     let q:V×V:=qP.lDm (u,b t)
     (q.1.toNat,q.2)):=by
 let C:F (V×V):=((S0 M) ×ˢ (FL (-(M:V)) (M:V))).filter (λ p=>wf c p.1 p.2) |>.image (λ p=>((p.1:V),p.2));have g:∀ p:V×V,p∈C↔0≤ p.1/\p.1<(M:V)/\wf c p.1.toNat p.2:=by
  intro⟨x,y⟩;simp only[C,A5,C0,AE,AW,DM];constructor;{rintro⟨⟨i,j⟩,⟨⟨hi,_⟩,d⟩,h7⟩;have hx:(i:V)=x:=L0 Bg h7;have hy:j=y:=L0 DG h7;subst hy;refine⟨by omega,by omega,?_⟩;have:x.toNat=i:=(by omega);rwa[this]}
  .
   rintro⟨k0,k1,d⟩;have hO:=_root_.abs_le.mp d.abs_le;refine⟨(x.toNat,y),⟨⟨by omega,⟨by omega,by omega⟩⟩,d⟩,?_⟩
   ext<;>simp;omega
 have hF:(0,0)∈C:=(g (0,0)).mpr ⟨FB,by
  by_contra hM0;have:M=0:=(by omega);subst this;exact hb 0 ⟨rfl,h0⟩,⟨rfl,h0⟩⟩
 have h8:∀ p∈C,0≤ p.1:=λ p hp=>((g p).mp hp).1;obtain⟨L,a,hM,hN,z,s,v,he⟩:=jt hF h8;let b:I L->wi:=λ t=>(a t.1).2;have o:∀ t:I L,(a t.1).1=(-1+∑ k∈U.filter (λ k:I L=>k.1< t.1),(b k).dx,∑ k∈U.filter (λ k:I L=>k.1< t.1),(b k).dy):=by
  intro⟨t,ht⟩
  induction t with
  | zero=>simp[hN]
  | succ t ih=>
   have hg:U.filter (λ k:I L=>k.1< t+1)=insert ⟨t,by omega⟩ (U.filter (λ k:I L=>k.1< t)):=(by ext k;simp[Ls];omega);have hh:=ih (by omega);have hs:=s t (by omega);rw[hg,Fe (by simp),Fe (by simp)];have h1:(a (t+1)).1=((a t).1.1+(a t).2.dx,(a t).1.2+(a t).2.dy):=hs;rw[h1,hh]
   ext<;>dsimp only[b]<;>ring
 let S:F (O×V):=
  ((U:F (I L)).filter (λ t=>b t=.SE\/b t=.SW)).image
   (λ t=>
    let u:V×V:=(-1+∑ k∈U.filter (λ k:I L=>k.1< t.1),(b k).dx,∑ k∈U.filter (λ k:I L=>k.1< t.1),(b k).dy);let q:V×V:=qP.lDm (u,b t)
    (q.1.toNat,q.2))
 refine⟨L,b,hM,S,?_,?_,rfl⟩;{intro p hp;rcases A5.mp hp with⟨t,ht,rfl⟩;have hz:b t=.SE\/b t=.SW:=(C0.mp ht).2;have w:a t.1∈wz C:=z t.1 t.isLt;rw[z5] at w;have n:=(g _).mp w.1;have r:=w.2;have m:=qP.lCR (a t.1);have hG:(a t.1).lDm=qP.lDm ((-1+∑ k∈U.filter (λ k:I L=>k.1< t.1),(b k).dx,∑ k∈U.filter (λ k:I L=>k.1< t.1),(b k).dy),b t):=(by rw[<- o t]);dsimp only;rw[<- hG];rcases hz with ha | hSW;{have hq:=m.1 ha;have hH:(a t.1).lDm.1=(a t.1).rDm.1+1:=L0 Bg hq;have hI:(a t.1).lDm.2=(a t.1).rDm.2+1:=L0 DG hq;have h:(a t.1).lDm.1.toNat=(a t.1).rDm.1.toNat+1:=(by omega);have h3:=n.2.2.even_sum;refine⟨by omega,?_,?_⟩;{rcases h3 with⟨k,hk⟩;exact⟨k+1,by omega⟩};{intro hl;have d:wf c ((a t.1).rDm.1.toNat+1) (a t.1).lDm.2:=(by refine⟨by rwa[<- h],GN ?_⟩;have:(a t.1).lDm.2-1=(a t.1).rDm.2:=(by omega);rw[this];exact n.2.2);by_cases hM_eq:(a t.1).rDm.1.toNat+1=M;{rw[hM_eq] at d;exact hb _ d};{apply r;rw[g];exact⟨by omega,by omega,by rwa[h]⟩}}};{have hq:=m.2 hSW;have hH:(a t.1).lDm.1=(a t.1).rDm.1+1:=L0 Bg hq;have hI:(a t.1).lDm.2=(a t.1).rDm.2-1:=L0 DG hq;have h:(a t.1).lDm.1.toNat=(a t.1).rDm.1.toNat+1:=(by omega);have h3:=n.2.2.even_sum;refine⟨by omega,?_,?_⟩;{rcases h3 with⟨k,hk⟩;exact⟨k,by omega⟩};{intro hl;have d:wf c ((a t.1).rDm.1.toNat+1) (a t.1).lDm.2:=(by refine⟨by rwa[<- h],Fx ?_⟩;have:(a t.1).lDm.2+1=(a t.1).rDm.2:=(by omega);rw[this];exact n.2.2);by_cases hM_eq:(a t.1).rDm.1.toNat+1=M;{rw[hM_eq] at d;exact hb _ d};{apply r;rw[g];exact⟨by omega,by omega,by rwa[h]⟩}}}}
 .
  let A_se_sw:F (I L):=U.filter (λ t=>b t=.SE\/b t=.SW);have hf:2*A_se_sw.card=L:=by
   have hW:∑ t:I L,(b t).dx=0:=by
    have h9:∀ k:O,k≤ L->∑ t∈S0 k,(a t).2.dx=(a k).1.1-(a 0).1.1:=by
     intro k hk;induction k with
     | zero=>simp
     | succ k ih=>rw[A8,ih (by omega)];have hs:=L0 Bg (s k (by omega));dsimp only[qP.head] at hs;omega
    have h1:=h9 L FB;rw[v] at h1;rw[K5 (λ t=>(a t).2.dx) L];simpa[b] using h1
   have hJ:∑ t:I L,(b t).dy=0:=by
    have h9:∀ k:O,k≤ L->∑ t∈S0 k,(a t).2.dy=(a k).1.2-(a 0).1.2:=by
     intro k hk;induction k with
     | zero=>simp
     | succ k ih=>rw[A8,ih (by omega)];have hs:=L0 DG (s k (by omega));dsimp only[qP.head] at hs;omega
    have h1:=h9 L FB;rw[v] at h1;rw[K5 (λ t=>(a t).2.dy) L];simpa[b] using h1
   have ho:∑ t:I L,(1-(b t).dy)=(2*A_se_sw.card:V):=by
    have hK:∀ t:I L,(1-(b t).dy)=if t∈A_se_sw then (2:V) else 0:=by
     intro t;simp only[A_se_sw,C0,T,Db]
     cases b t<;>simp[wi.dy]
    simp_rw[hK,Finset.sum_ite_mem,Finset.univ_inter,B8,BM];ring
   have hu:∑ t:I L,(1-(b t).dy)=(L:V):=(by rw[BJ,B8,Be,Bd,BM,Bb,hJ,KG]);omega
  let l:I L->O×V:=λ t=>
   let u:V×V:=(-1+∑ k∈U.filter (λ k:I L=>k.1< t.1),(b k).dx,∑ k∈U.filter (λ k:I L=>k.1< t.1),(b k).dy);let q:V×V:=qP.lDm (u,b t)
   (q.1.toNat,q.2)
  have h6:N2 (λ t:I L=>(l t,b t)) (A_se_sw:Set (I L)):=by
   intro e hm f hn h7;dsimp only at h7;have hp:l e=l f:=(DW.inj h7).1;have hd:b e=b f:=(DW.inj h7).2;have h5:(a e.1).lDm=(a f.1).lDm:=(by have h1:l e=((a e.1).lDm.1.toNat,(a e.1).lDm.2):=(by simp only[l,<- o e];rfl);have h2:l f=((a f.1).lDm.1.toNat,(a f.1).lDm.2):=(by simp only[l,<- o f];rfl);rw[h1,h2] at hp;have hP:0<=(a e.1).lDm.1:=(by have hr:=((g _).mp ((z5 _ _).mp (z e.1 e.isLt)).1).1;have m:=qP.lCR (a e.1);rcases (C0.mp hm).2 with ha | hSW;{have:=L0 Bg (m.1 ha);omega};{have:=L0 Bg (m.2 hSW);omega});have hQ:0<=(a f.1).lDm.1:=(by have hr:=((g _).mp ((z5 _ _).mp (z f.1 f.isLt)).1).1;have m:=qP.lCR (a f.1);rcases (C0.mp hn).2 with ha | hSW;{have:=L0 Bg (m.1 ha);omega};{have:=L0 Bg (m.2 hSW);omega});have hx:=L0 Bg hp;have hy:=L0 DG hp;ext;{omega};{exact hy});have hB:a e.1=a f.1:=by
    rcases hw1:a e.1 with⟨⟨hR,hS⟩,d₁⟩;rcases hw2:a f.1 with⟨⟨hT,hU⟩,d₂⟩;have hd':d₁=d₂:=(by simpa[b,hw1,hw2] using hd);subst hd';rw[hw1,hw2] at h5
    cases d₁<;>simp[qP.lDm] at h5<;>(ext<;>simp<;>omega)
   exact he hB
  have h4:A_se_sw.image (λ t=>(l t,b t))⊆S ×ˢ ({wi.SE,wi.SW}:F wi):=(by intro x hx;rcases A5.mp hx with⟨t,ht,rfl⟩;refine AE.mpr ⟨A5.mpr ⟨t,ht,rfl⟩,?_⟩;simp only[AL,KD];exact (C0.mp ht).2);have hv:A_se_sw.card<=2*S.card:=by
   calc
    A_se_sw.card = (A_se_sw.image (λ t=>(l t,b t))).card:=(Lv h6).symm
    _<=(S ×ˢ ({wi.SE,wi.SW}:F wi)).card:=HA h4
    _ = S.card*2:=by rw[Finset.card_product,show ({wi.SE,wi.SW}:F wi).card=2 from rfl]
    _ = 2*S.card:=Bq _ _
  omega
def qp (u:Z) (l:X O):I (l.length+1)->Z
 | ⟨0,_⟩=>u
 | ⟨k+1,hk⟩=>some (l[k]'(by omega))
lemma jy (u:Z) (l:X O) (b:l≠[]):qp u l (Hc l.length)=some (l.getLast b):=by have c:0< l.length:=D8.mpr b;have a:Hc l.length=⟨(l.length-1)+1,by omega⟩:=DZ (by simp;omega);rw[a];simp only[qp,Fi]
@[simp] lemma chainToPathFrom_cons_zero (u:Z) (v:O) (vs:X O):qp u (v::vs) 0=u:=rfl
@[simp] lemma chainToPathFrom_cons_succ (u:Z) (v:O) (vs:X O) (k:I (vs.length+1)):qp u (v::vs) k.succ=qp (some v) vs k:=by
 cases k with | mk m hm=>cases m<;>rfl
lemma e7 (X:O->D):∀(u:Z) (l:X0 O),qA X u l->∀ k:I l.length,dist (Bn X (qp u l k.castSucc)) (Bn X (qp u l k.succ))<1
 | _,[],_,k=>Ll k
 | u,v::vs,⟨h0,hrest⟩,k=>by
  cases k using LX with
  | zero=>
   have a:qp u (v::vs) (0:I (vs.length+1)).castSucc=u:=rfl
   have b:qp u (v::vs) (0:I (vs.length+1)).succ=some v:=rfl
   rw[a,b]
   simpa[Bn] using h0
  | succ k'=>
   have a:qp u (v::vs) k'.succ.castSucc=qp (some v) vs k'.castSucc:=(by rw[MZ];exact chainToPathFrom_cons_succ u v vs k'.castSucc)
   have b:qp u (v::vs) k'.succ.succ=qp (some v) vs k'.succ:=chainToPathFrom_cons_succ u v vs k'.succ
   rw[a,b]
   exact e7 X (some v) vs hrest k'
lemma zJ (D:Dp Z->J):∀(u:Z) (l:X O),Gb D (qp u l)=qw D u l
 | _,[]=>by simp[Gb,qw]
 | u,v::vs=>by
  unfold Gb
  change ∑ i:I (vs.length+1),D s(qp u (v::vs) i.castSucc,qp u (v::vs) i.succ)=qw D u (v::vs)
  rw[MY]
  simp only[qw]
  congr 1
  have a:(∑ x:I vs.length,D s(qp u (v::vs) x.succ.castSucc,qp u (v::vs) x.succ.succ))=∑ x:I vs.length,D s(qp (some v) vs x.castSucc,qp (some v) vs x.succ):=(by refine Ac rfl λ x _=>?_;rw[MZ,chainToPathFrom_cons_succ,chainToPathFrom_cons_succ])
  rw[a];exact zJ D (some v) vs
lemma eG (X:O->D) (l:X0 O) (d:l≠[]) (f:l.Nodup) (e:qA X none l):IsPath X (some (l.getLast d)) l.length (qp none l):=by
 refine⟨rfl,jy none l d,?_,e7 X none l e⟩;intro⟨a,ha⟩ ⟨b,hb⟩ heq
 cases a with
 | zero=>
  cases b with
  | zero=>rfl
  | succ b'=>simp[qp] at heq
 | succ a'=>
  cases b with
  | zero=>simp[qp] at heq
  | succ b'=>simp only[qp,AP.injEq] at heq;have c:a'=b':=(LB.getElem_inj_iff f).mp heq;subst c;rfl
lemma ev {L W Q m:O} (g:1<=Q) (j:V) {x:D} (h:x∈qa Q (w2 L W Q (m,j))):((m+1:O):J)*(L:J)-1<=‖x‖:=by
 have a:(0:J)<(Q:J):=(by exact_mod_cast (by omega:0< Q));have b:(1:J)<=(Q:J):=(by exact_mod_cast g);have d:1/(Q:J)<=1:=div_le_one_of_le₀ b a.le;have e:((w2 L W Q (m,j)).1:J)*(1/(Q:J))<=x 0:=h.1;have f:((w2 L W Q (m,j)).1:J)*(1/(Q:J))=((m+1:O):J)*(L:J)-1/(Q:J):=(by simp only[w2,q5,qn,Mb,Ku,HP,Ds,Int.cast_one,Hd,Kt];field_simp[a.ne'];ring);have c:x 0<=‖x‖:=(le_abs_self (x 0)).trans (by
  simpa[Au] using FA x 0)
 linarith
def ze (a:V×V->Prop) (b:wv) (f:{q:V×V // a q}->wv):q4:=λ q=>if h:a q then f ⟨q,h⟩ else b
lemma eH (a:V×V->Prop) (c:wv):G (ze a c):=by refine As _ λ q=>?_;by_cases h:a q;{have b:(λ f=>ze a c f q)=λ f=>f ⟨q,h⟩:=(by funext f;simp[ze,h]);rw[b];exact A1 (⟨q,h⟩:{q:V×V // a q})};{have b:(λ f=>ze a c f q)=λ _=>c:=(by funext f;simp[ze,h]);rw[b];exact A4}
lemma jk {L W Q K:O} (hL:1<=L) (hW:1<=W) (hQ:0< Q) {s:U0} {δ:J} (h3:0<=δ) (h1:∀ p:O×V,PX s {b | ¬ PF L W Q K b p}≤ E δ) (S:F (O×V)) (m:∀ p∈S,F5 ((p.1:V)+p.2)):PX s {b | ∀ p∈S,¬ PF L W Q K b p}≤ E (δ^S.card):=by
 induction S using KM with
 | empty=>simp only[DO,IsEmpty.forall_iff,implies_true,Set.ofPred_true,BH,Finset.card_empty,pow_zero,FY,le_refl]
 | insert a S' ha ih=>
  have r:F5 ((a.1:V)+a.2):=m a (D2 a S');have he_S':∀ p∈S',F5 ((p.1:V)+p.2):=λ p y=>m p (Bh y);let c:V×V->Prop:=λ q=>q∈wl L W a;let d0:wv:=(0,λ _=>0);have t:=wR (μ:=λ _:V×V=>wb s) c;let d:=Af λ q:{q:V×V // c q}=>wb s;let e:=Af λ q:{q:V×V // ¬ c q}=>wb s;let A₁:Set ({q:V×V // c q}->wv):=ze c d0 ⁻¹' {b | ¬ PF L W Q K b a};let A₂:Set ({q:V×V // ¬ c q}->wv):=ze (λ q=>¬ c q) d0 ⁻¹' {b | ∀ p∈S',¬ PF L W Q K b p};have f:B A₁:=(wW L W Q K a).compl.preimage (eH c d0);have g:B A₂:=(by have u:B {b | ∀ p∈S',¬ PF L W Q K b p}:=(by have h6:{b | ∀ p∈S',¬ PF L W Q K b p}=⋂ p∈S',{b | ¬ PF L W Q K b p}:=(by ext b;simp);rw[h6];exact Dw _ λ p _=>(wW L W Q K p).compl);exact u.preimage (eH (λ q=>¬ c q) d0));have k:{b:q4 | ∀ p∈insert a S',¬ PF L W Q K b p}=(λ b=>((λ q:{q // c q}=>b q.1),(λ q:{q // ¬ c q}=>b q.1))) ⁻¹' (A₁ ×ˢ A₂):=by
   ext b;simp only[A3,AL,forall_eq_or_imp,Ao,FS,A₁,A₂];refine and_congr ?_ (forall₂_congr λ p y=>?_)
   .
    exact not_congr (wD hQ a λ q z=>by
     simp[ze,c,z])
   .
    have v:p≠ a:=λ h=>ha (h ▸ y);have j:=zH hL hW (he_S' p y) r v;exact not_congr (wD hQ p λ q z=>by
     have l:¬ c q:=AY.mp j z;simp[ze,l])
  have n:d A₁=PX s {b | ¬ PF L W Q K b a}:=by
   have h0:=Br (μ:=d) (ν:=e) |>.comp t;have w:(λ b:q4=>λ q:{q // c q}=>b q.1) ⁻¹' A₁=
    {b | ¬ PF L W Q K b a}:=by
    ext b;simp only[Ao,A3,A₁];exact not_congr (wD hQ a λ q z=>by
     simp[ze,c,z]).symm
   rw[<- w,<- h0.measure_preimage f.nullMeasurableSet];rfl
  have o:e A₂=PX s {b | ∀ p∈S',¬ PF L W Q K b p}:=by
   have h2:=FP (μ:=d) (ν:=e) |>.comp t;have x:(λ b:q4=>λ q:{q // ¬ c q}=>b q.1) ⁻¹' A₂=
    {b | ∀ p∈S',¬ PF L W Q K b p}:=by
    ext b;simp only[Ao,A3,A₂];refine forall₂_congr λ p y=>?_;have v:p≠ a:=λ h=>ha (h ▸ y);have j:=zH hL hW (he_S' p y) r v;exact not_congr (wD hQ p λ q z=>by
     have l:¬ c q:=AY.mp j z;simp[ze,l]).symm
   rw[<- x,<- h2.measure_preimage g.nullMeasurableSet];rfl
  rw[k];have i:PX s ((λ b:q4=>((λ q:{q // c q}=>b q.1),(λ q:{q // ¬ c q}=>b q.1))) ⁻¹' (A₁ ×ˢ A₂))=(d.prod e) (A₁ ×ˢ A₂):=t.measure_preimage (f.prod g).nullMeasurableSet;rw[i,Fb,n,o,Finset.card_insert_of_notMem ha,pow_succ',Ab h3];exact mul_le_mul' (h1 a) (ih he_S')
lemma zl {L W Q K:O} (hL:1<=L) (hW:1<=W) (hQ:0< Q) {u:U0} (x:∀ p:O×V,PX u {a | ¬ PF L W Q K a p}≤ E (1/20000)) (S:F (O×V)) (t:∀ p∈S,F5 ((p.1:V)+p.2)):G (λ a:q4=>E ((1/20000:J)^(S.filter (λ p=>PF L W Q K a p)).card))/\(∫⁻ a:q4,E ((1/20000:J)^(S.filter (λ p=>PF L W Q K a p)).card) ∂(PX u)) <=E ((1/10000:J)^S.card):=by
 let b (A:F (O×V)):Set q4:=
  {a | S.filter (λ p=>¬ PF L W Q K a p)=A}
 have c:∀ A:F (O×V),B (b A):=by
  intro A;have y:b A=(⋂ p∈S,if p∈A then {a | ¬ PF L W Q K a p} else {a | PF L W Q K a p}) ∩
   {a:q4 | A⊆S}:=by
   ext a;simp only[b,A3,DQ,HT,Finset.ext_iff,C];constructor;{intro h;refine⟨λ p n=>?_,λ p n=>((h p).mpr n).1⟩;by_cases e:p∈A;{simp only[e,↓reduceIte,A3];exact ((h p).mpr e).2};{simp only[e,↓reduceIte,A3];by_contra d;exact e ((h p).mp ⟨n,d⟩)}};{rintro⟨x,w⟩ p;constructor;{rintro⟨l,d⟩;by_contra e;have:=x p l;simp only[e,↓reduceIte,A3] at this;exact d this};{intro e;have l:p∈S:=w e;have:=x p l;simp only[e,↓reduceIte,A3] at this;exact⟨l,this⟩}}
  rw[y];exact (Dw _ λ p _=>by
   split_ifs;{exact (wW L W Q K p).compl}
   . exact wW L W Q K p).inter (FD _)
 have f:(λ a:q4=>E ((1/20000:J)^(S.filter (λ p=>PF L W Q K a p)).card))=λ a=>∑ A∈S.powerset,(b A).indicator (λ _=>E ((1/20000:J)^(S.card-A.card))) a:=(by funext a;let A0:=S.filter (λ p=>¬ PF L W Q K a p);have j:A0∈S.powerset:=Mf.mpr (Finset.filter_subset _ _);rw[KC A0];{have v:a∈b A0:=rfl;rw[FT v];congr 2;have o:G8 (S.filter (λ p=>PF L W Q K a p)) A0:=(by rw[AY];intro p h0 h2;exact (C.mp h2).2 (C.mp h0).2);have m:S.filter (λ p=>PF L W Q K a p)∪A0=S:=(by ext p;simp only[A0,Hi,C];by_cases n:PF L W Q K a p<;>simp[n]);have h4:(S.filter (λ p=>PF L W Q K a p)).card+A0.card=S.card:=(by rw[<- Finset.card_union_of_disjoint o,m]);omega};{intro A _ hne;have d:a∉b A:=λ h=>hne h.symm;rw[Fk d]};{intro d;exact Di j d});have r:G (λ a:q4=>E ((1/20000:J)^(S.filter (λ p=>PF L W Q K a p)).card)):=(by rw[f];exact BC _ λ A _=>A4.indicator (c A));refine⟨r,?_⟩;rw[f,lintegral_finsetSum _ λ A _=>A4.indicator (c A)];have s:∀ A∈S.powerset,(∫⁻ a:q4,(b A).indicator (λ _=>E ((1/20000:J)^(S.card-A.card))) a ∂(PX u)) <=E ((1/20000:J)^S.card):=by
  intro A hA;have k:A⊆S:=Mf.mp hA;have i:A.card<=S.card:=HA k;rw[lintegral_indicator_const (c A)];have g:b A⊆{a | ∀ p∈A,¬ PF L W Q K a p}:=λ a h3 p n=>by
   have:p∈S.filter (λ q=>¬ PF L W Q K a q):=h3.symm ▸ n;exact (C.mp this).2
  have z:PX u (b A)<=E ((1/20000:J)^A.card):=(Dv g).trans (jk hL hW hQ (by norm_num) x A λ p n=>t p (k n))
  calc
   E ((1/20000:J)^(S.card-A.card))*PX u (b A) <= E ((1/20000:J)^(S.card-A.card))*E ((1/20000:J)^A.card):=by gcongr
   _ = E ((1/20000:J)^(S.card-A.card)*(1/20000:J)^A.card):=(Ab (by positivity)).symm
   _ = E ((1/20000:J)^S.card):=by rw[<- L1,HU i]
 calc
  ∑ A∈S.powerset,∫⁻ a:q4,(b A).indicator (λ _=>E ((1/20000:J)^(S.card-A.card))) a ∂(PX u) ≤ ∑ _A∈S.powerset,E ((1/20000:J)^S.card):=Am s
  _ = (S.powerset.card:Y)*E ((1/20000:J)^S.card):=by rw[B8,BM]
  _ = E ((2:J)^S.card*(1/20000:J)^S.card):=by rw[Finset.card_powerset,<- B6,<- Ab (by positivity)];congr 1;push_cast;ring
  _ = E ((1/10000:J)^S.card):=by rw[<- G3];congr 2;norm_num
def qj (a:A->q4->O×V->Z->I 3->qu->W0 (X O×X O)) (L W Q K:O) (e:A) (ωx:q4) (ωd:qu):O->V->W0 (Z×I 3)×W0 (X O×X O)
 | 0,j=>
  let d:W0 (Z×I 3):=if j=0 then some (none,0) else none
  let f:W0 (X O×X O):=
   if PF L W Q K ωx (0,j) then match d with
    | none=>none
    | some (v,s)=>a e ωx (0,j) v s ωd
   else none
  (d,f)
 | i+1,j=>
  let b:=qj a L W Q K e ωx ωd i (j-1)
  let c:=qj a L W Q K e ωx ωd i (j+1)
  let d:W0 (Z×I 3):=match b.1,b.2 with
   | some (v_p,_),some (pU,_)=>some (qe v_p pU,1)
   | _,_=>
    match c.1,c.2 with
    | some (v_p,_),some (_,pD)=>some (qe v_p pD,2)
    | _,_=>none
  let f:W0 (X O×X O):=
   if PF L W Q K ωx (i+1,j) then match d with
    | none=>none
    | some (v,s)=>a e ωx (i+1,j) v s ωd
   else none
  (d,f)
def ww (a:A->q4->O×V->Z->I 3->qu->W0 (X O×X O)) (L W Q K:O) (b:A) (ωx:q4) (ωd:qu) (p:O×V):Prop:=
 if PF L W Q K ωx p then match (qj a L W Q K b ωx ωd p.1 p.2).1 with
  | none=>True
  | some (v,s)=>a b ωx p v s ωd≠ none
 else True
def zO (a:A->q4->O×V->Z->I 3->qu->W0 (X O×X O)) (L W Q K:O) (c:A) (b:qJ) (p:O×V):Prop:=PF L W Q K b.1 p/\ww a L W Q K c b.1 b.2 p
lemma zk {i:O} {j:V} (b:F5 (((i+1:O):V)+j)):F5 ((i:V)+(j-1))/\F5 ((i:V)+(j+1)):=by rcases b with⟨k,a⟩;refine⟨⟨k-1,by push_cast at a;omega⟩,⟨k,by push_cast at a;omega⟩⟩
lemma zx {a:A->q4->O×V->Z->I 3->qu->W0 (X O×X O)} {L W Q K:O} (hL:1<=L) (hW:1<=W) {ρ:A} (k1:0<ρ) {ωx:q4} (hU:CX ωx) (hd:∀(p:O×V) (z:Z) (s:I 3),F5 ((p.1:V)+p.2)->PF L W Q K ωx p->wg L W Q ωx p z s->∀ ωd pU x,a ρ ωx p z s ωd=some (pU,x)->pU≠[]/\pU.Nodup/\(∀ v∈pU,v∈qb L W ωx p)/\qA (q6 ωx) z pU/\qw ωd z pU<=(12718/10000:J)*(L:J)/(R*(ρ:J))/\(∃ hi,qe z pU=some hi/\hi∈qb L W ωx p/\q6 ωx hi∈qa Q (w2 L W Q p))/\x≠[]/\x.Nodup/\(∀ v∈x,v∈qb L W ωx p)/\qA (q6 ωx) z x/\qw ωd z x<=(12718/10000:J)*(L:J)/(R*(ρ:J))/\(∃ h9,qe z x=some h9/\h9∈qb L W ωx p/\q6 ωx h9∈qa Q (wj L W Q p))) (ωd:qu):∀(i:O) (j:V),F5 ((i:V)+j)->(∀ z s,(qj a L W Q K ρ ωx ωd i j).1=some (z,s)->wg L W Q ωx (i,j) z s/\∃ pref:X O,pref.Nodup/\(∀ v∈pref,∃ k< i,∃ j':V,F5 ((k:V)+j')/\v∈qb L W ωx (k,j'))/\qA (q6 ωx) none pref/\qe none pref=z/\qw ωd none pref<=(i:J)*((12718/10000:J)*(L:J)/(R*(ρ:J))))/\(∀ pU x,(qj a L W Q K ρ ωx ωd i j).2=some (pU,x)->PF L W Q K ωx (i,j)/\∃ z s,(qj a L W Q K ρ ωx ωd i j).1=some (z,s)/\a ρ ωx (i,j) z s ωd=some (pU,x)):=by
 intro i
 induction i with
 | zero=>
  intro j _;constructor;{intro z s e;simp only[qj] at e;split_ifs at e with hE;injection e with f;have hv:none=z:=L0 Bg f;have hs:(0:I 3)=s:=L0 DG f;subst hv;subst hs;subst hE;refine⟨GN ⟨rfl,rfl,rfl,rfl⟩,[],H8,by simp,trivial,rfl,by simp[qw]⟩}
  .
   intro pU x ha;simp only[qj] at ha ⊢
   split_ifs at ha with hl hE;exact⟨hl,none,0,by simp[hE],ha⟩
 | succ i ih=>
  intro j he;obtain⟨hx,hf⟩:=zk he;have hD:=ih (j-1) hx;have hp:=ih (j+1) hf;have ht:∀ z s,(qj a L W Q K ρ ωx ωd (i+1) j).1=some (z,s)->wg L W Q ωx (i+1,j) z s/\∃ pref:X O,pref.Nodup/\(∀ v∈pref,∃ k< i+1,∃ j':V,F5 ((k:V)+j')/\v∈qb L W ωx (k,j'))/\qA (q6 ωx) none pref/\qe none pref=z/\qw ωd none pref<=((i+1:O):J)*((12718/10000:J)*(L:J)/(R*(ρ:J))):=by
   intro z s e;have hj:∀ {hu:V} (hw:F5 ((i:V)+hu)) {d:Z} {b h5:X O},b.Nodup->(∀ v∈b,∃ k< i,∃ j':V,F5 ((k:V)+j')/\v∈qb L W ωx (k,j'))->qA (q6 ωx) none b->qe none b=d->qw ωd none b<=(i:J)*((12718/10000:J)*(L:J)/(R*(ρ:J)))->h5.Nodup->(∀ v∈h5,v∈qb L W ωx (i,hu))->qA (q6 ωx) d h5->qw ωd d h5<=(12718/10000:J)*(L:J)/(R*(ρ:J))->(b++ h5).Nodup/\(∀ v∈b++ h5,∃ k< i+1,∃ j':V,F5 ((k:V)+j')/\v∈qb L W ωx (k,j'))/\qA (q6 ωx) none (b++ h5)/\qe none (b++ h5)=qe d h5/\qw ωd none (b++ h5) <=((i+1:O):J)*((12718/10000:J)*(L:J)/(R*(ρ:J))):=by
    intro hu hw d b h5 t g u c r hF hr hG hQ;refine⟨H9.mpr ⟨t,hF,λ v hH w hM hT=>?_⟩,?_,?_,?_,?_⟩
    .
     subst hT;rcases g v hH with⟨k,hk,j',hI,hy⟩;have hS:((k,j'):O×V)≠(i,hu):=λ h=>by have:=L0 Bg h;omega
     exact Ah.mp (zU hL hW hU hI hw hS) hy (hr v hM)
    {intro v hv;rcases DA.mp hv with hH | hM;{rcases g v hH with⟨k,hk,j',hI,hy⟩;exact⟨k,by omega,j',hI,hy⟩};{exact⟨i,by omega,hu,hw,hr v hM⟩}};{rw[za,c];exact⟨u,hG⟩};{rw[z1,c]};{rw[zg,c];push_cast;linarith}
   dsimp only[qj] at e;set hq:=qj a L W Q K ρ ωx ωd i (j-1);set h2:=qj a L W Q K ρ ωx ωd i (j+1)
   cases hDn1:hq.1 with
   | some hN=>
    rcases hN with⟨d,h6⟩
    cases hDn2:hq.2 with
    | some hO=>
     rcases hO with⟨pU,x⟩;rw[hDn1,hDn2] at e;injection e with f;have h3:qe d pU=z:=L0 Bg f;have h4:(1:I 3)=s:=L0 DG f;subst h3;subst h4;obtain⟨n,hg,hh,l,h7⟩:=hD.2 pU x hDn2;rw[hDn1] at l;injection l with m;have hv':d=hg:=L0 Bg m;have hs':h6=hh:=L0 DG m;subst hv';subst hs';obtain⟨h8,b,t,g,u,c,r⟩:=hD.1 d h6 hDn1;obtain⟨_,hJ,hB,hK,hC,⟨hi,o,y,q⟩,_⟩:=hd (i,j-1) d h6 hx n h8 ωd pU x h7;refine⟨Fx (GN ⟨by omega,rfl,hi,by simpa using y,o,by simpa using q⟩),
      b++ pU,hj hx t g u c r hJ hB hK hC⟩
    | none=>
     rw[hDn1,hDn2] at e
     cases hUp1:h2.1 with
     | none=>rw[hUp1] at e;cases e
     | some hz=>
      rcases hz with⟨d,h6⟩
      cases hUp2:h2.2 with
      | none=>rw[hUp1,hUp2] at e;cases e
      | some hA=>
       rcases hA with⟨pU,x⟩;rw[hUp1,hUp2] at e;injection e with f;have h3:qe d x=z:=L0 Bg f;have h4:(2:I 3)=s:=L0 DG f;subst h3;subst h4;obtain⟨n,hg,hh,l,h7⟩:=hp.2 pU x hUp2;rw[hUp1] at l;injection l with m;have hv':d=hg:=L0 Bg m;have hs':h6=hh:=L0 DG m;subst hv';subst hs';obtain⟨h8,b,t,g,u,c,r⟩:=hp.1 d h6 hUp1;obtain⟨_,_,_,_,_,_,_,hn,hb,ho,hc,⟨h9,o,y,q⟩⟩:=hd (i,j+1) d h6 hf n h8 ωd pU x h7;refine⟨Fx (Fx ⟨by omega,rfl,h9,by simpa using y,o,by simpa using q⟩),
        b++ x,hj hf t g u c r hn hb ho hc⟩
   | none=>
    rw[hDn1] at e
    cases hUp1:h2.1 with
    | none=>rw[hUp1] at e;cases e
    | some hz=>
     rcases hz with⟨d,h6⟩
     cases hUp2:h2.2 with
     | none=>rw[hUp1,hUp2] at e;cases e
     | some hA=>
      rcases hA with⟨pU,x⟩;rw[hUp1,hUp2] at e;injection e with f;have h3:qe d x=z:=L0 Bg f;have h4:(2:I 3)=s:=L0 DG f;subst h3;subst h4;obtain⟨n,hg,hh,l,h7⟩:=hp.2 pU x hUp2;rw[hUp1] at l;injection l with m;have hv':d=hg:=L0 Bg m;have hs':h6=hh:=L0 DG m;subst hv';subst hs';obtain⟨h8,b,t,g,u,c,r⟩:=hp.1 d h6 hUp1;obtain⟨_,_,_,_,_,_,_,hn,hb,ho,hc,⟨h9,o,y,q⟩⟩:=hd (i,j+1) d h6 hf n h8 ωd pU x h7;refine⟨Fx (Fx ⟨by omega,rfl,h9,by simpa using y,o,by simpa using q⟩),
       b++ x,hj hf t g u c r hn hb ho hc⟩
  refine⟨ht,λ pU x ha=>?_⟩;dsimp only[qj] at ha ⊢
  split_ifs at ha with hl
  .
   cases e:(qj a L W Q K ρ ωx ωd (i+1) j).1 with
   | none=>
    have hsd':(match (qj a L W Q K ρ ωx ωd i (j-1)).1,(qj a L W Q K ρ ωx ωd i (j-1)).2 with
     | some (d,_),some (pU,_)=>some (qe d pU,(1:I 3))
     | _,_=>
      match (qj a L W Q K ρ ωx ωd i (j+1)).1,(qj a L W Q K ρ ωx ωd i (j+1)).2 with
      | some (d,_),some (_,x)=>some (qe d x,(2:I 3))
      | _,_=>none)=none:=e
    rw[hsd'] at ha;cases ha
   | some hP=>
    rcases hP with⟨z,s⟩;have hsd':(match (qj a L W Q K ρ ωx ωd i (j-1)).1,(qj a L W Q K ρ ωx ωd i (j-1)).2 with
     | some (d,_),some (pU,_)=>some (qe d pU,(1:I 3))
     | _,_=>
      match (qj a L W Q K ρ ωx ωd i (j+1)).1,(qj a L W Q K ρ ωx ωd i (j+1)).2 with
      | some (d,_),some (_,x)=>some (qe d x,(2:I 3))
      | _,_=>none)=some (z,s):=e
    rw[hsd'] at ha;exact⟨hl,z,s,hsd',ha⟩
lemma zc {a:A->q4->O×V->Z->I 3->qu->W0 (X O×X O)} {L W Q K:O} (hL:1<=L) (hW:1<=W) {g:A} (h9:0< g) {ωx:q4} (h6:CX ωx) (h7:∀(p:O×V) (m:Z) (s:I 3),F5 ((p.1:V)+p.2)->PF L W Q K ωx p->wg L W Q ωx p m s->∀ b c,(∀ e∈w5 L W ωx p,b e=c e)->a g ωx p m s b=a g ωx p m s c) (u:∀(p:O×V) (m:Z) (s:I 3),F5 ((p.1:V)+p.2)->PF L W Q K ωx p->wg L W Q ωx p m s->∀ k pU pD,a g ωx p m s k=some (pU,pD)->pU≠[]/\pU.Nodup/\(∀ v∈pU,v∈qb L W ωx p)/\qA (q6 ωx) m pU/\qw k m pU<=(12718/10000:J)*(L:J)/(R*(g:J))/\(∃ w_up,qe m pU=some w_up/\w_up∈qb L W ωx p/\q6 ωx w_up∈qa Q (w2 L W Q p))/\pD≠[]/\pD.Nodup/\(∀ v∈pD,v∈qb L W ωx p)/\qA (q6 ωx) m pD/\qw k m pD<=(12718/10000:J)*(L:J)/(R*(g:J))/\(∃ w_dn,qe m pD=some w_dn/\w_dn∈qb L W ωx p/\q6 ωx w_dn∈qa Q (wj L W Q p))) {d:O×V} (w:F5 ((d.1:V)+d.2)) {b c:qu} (ha:∀ e,e∉w5 L W ωx d->b e=c e):∀(i:O),i≤ d.1->∀(j:V),F5 ((i:V)+j)->(qj a L W Q K g ωx b i j).1=(qj a L W Q K g ωx c i j).1/\(((i,j):O×V)≠ d->(qj a L W Q K g ωx b i j).2=(qj a L W Q K g ωx c i j).2/\(ww a L W Q K g ωx b (i,j)↔ww a L W Q K g ωx c (i,j))):=by
 have f:∀(i:O) (j:V),F5 ((i:V)+j)->((i,j):O×V)≠ d->(qj a L W Q K g ωx b i j).1=(qj a L W Q K g ωx c i j).1->(qj a L W Q K g ωx b i j).2=(qj a L W Q K g ωx c i j).2/\(ww a L W Q K g ωx b (i,j)↔ww a L W Q K g ωx c (i,j)):=by
  intro i j z o t;have h0:=et hL hW h6 z w o;have q:∀ e∈w5 L W ωx (i,j),b e=c e:=λ e h5=>ha e (Ah.mp h0 h5);have l:∀(k:qu),(qj a L W Q K g ωx k i j).2=
   if PF L W Q K ωx (i,j) then match (qj a L W Q K g ωx k i j).1 with
    | none=>none
    | some (v,s)=>a g ωx (i,j) v s k
   else none:=λ k=>by cases i<;>rfl
  rw[l b,l c,ww,ww,<- t];by_cases hpool:PF L W Q K ωx (i,j)
  .
   simp only[hpool,↓reduceIte]
   cases hsd1:(qj a L W Q K g ωx b i j).1 with
   | none=>exact⟨rfl,NO⟩
   | some m=>rcases m with⟨v,s⟩;have r:=(zx hL hW h9 h6 u b i j z).1 v s hsd1 |>.1;have h8:=h7 (i,j) v s z hpool r b c q;dsimp only;rw[h8];exact⟨rfl,NO⟩
  {simp[hpool]}
 intro i
 induction i with
 | zero=>intro _ j z;have n:(qj a L W Q K g ωx b 0 j).1=(qj a L W Q K g ωx c 0 j).1:=rfl;exact⟨n,λ o=>f 0 j z o n⟩
 | succ i ih=>
  intro hi j z;obtain⟨h3,h4⟩:=zk z;have h1:((i,j-1):O×V)≠ d:=λ h=>by have:=L0 Bg h;omega
  have h2:((i,j+1):O×V)≠ d:=λ h=>by have:=L0 Bg h;omega
  have x:=ih (by omega) (j-1) h3;have y:=ih (by omega) (j+1) h4;have n:(qj a L W Q K g ωx b (i+1) j).1=(qj a L W Q K g ωx c (i+1) j).1:=(by simp only[qj,x.1,(x.2 h1).1,y.1,(y.2 h2).1]);exact⟨n,λ o=>f (i+1) j z o n⟩
lemma en {c:A->q4->O×V->Z->I 3->qu->W0 (X O×X O)} {L W Q K:O} (hL:1<=L) (hW:1<=W) {f:A} (h5:0< f) {ωx:q4} (h6:CX ωx) (q:∀(p:O×V) (m:Z) (s:I 3),F5 ((p.1:V)+p.2)->PF L W Q K ωx p->wg L W Q ωx p m s->∀ a,B {d | c f ωx p m s d=a}) (o:∀(p:O×V) (m:Z) (s:I 3),F5 ((p.1:V)+p.2)->PF L W Q K ωx p->wg L W Q ωx p m s->∀ d pU pD,c f ωx p m s d=some (pU,pD)->pU≠[]/\pU.Nodup/\(∀ v∈pU,v∈qb L W ωx p)/\qA (q6 ωx) m pU/\qw d m pU<=(12718/10000:J)*(L:J)/(R*(f:J))/\(∃ w_up,qe m pU=some w_up/\w_up∈qb L W ωx p/\q6 ωx w_up∈qa Q (w2 L W Q p))/\pD≠[]/\pD.Nodup/\(∀ v∈pD,v∈qb L W ωx p)/\qA (q6 ωx) m pD/\qw d m pD<=(12718/10000:J)*(L:J)/(R*(f:J))/\(∃ w_dn,qe m pD=some w_dn/\w_dn∈qb L W ωx p/\q6 ωx w_dn∈qa Q (wj L W Q p))):∀(i:O) (j:V),F5 ((i:V)+j)->(∀ a,B {d | (qj c L W Q K f ωx d i j).1=a})/\(∀ b,B {d | (qj c L W Q K f ωx d i j).2=b})/\B {d | ¬ ww c L W Q K f ωx d (i,j)}:=by
 have k:∀(i:O) (j:V),F5 ((i:V)+j)->(∀ a,B {d | (qj c L W Q K f ωx d i j).1=a})->(∀ b,B {d | (qj c L W Q K f ωx d i j).2=b})/\B {d | ¬ ww c L W Q K f ωx d (i,j)}:=by
  intro i j r e;have n:∀(d:qu),(qj c L W Q K f ωx d i j).2=
   if PF L W Q K ωx (i,j) then match (qj c L W Q K f ωx d i j).1 with
    | none=>none
    | some (v,s)=>c f ωx (i,j) v s d
   else none:=λ d=>by cases i<;>rfl
  by_cases hpool:PF L W Q K ωx (i,j)
  .
   constructor
   .
    intro b;have l:{d:qu | (qj c L W Q K f ωx d i j).2=b}=({d | (qj c L W Q K f ωx d i j).1=none}∩{d | (none:W0 (X O×X O))=b}) ∪
     ⋃ (v:Z) (s:I 3),
      {d | (qj c L W Q K f ωx d i j).1=some (v,s)} ∩
      (if _h:wg L W Q ωx (i,j) v s then {d | c f ωx (i,j) v s d=b} else ∅):=by
     ext d;rw[A3,n d,Fl hpool];simp only[Kb,DQ,A3,AB]
     cases hsd:(qj c L W Q K f ωx d i j).1 with
     | none=>simp
     | some m=>rcases m with⟨v,s⟩;have g:=(zx hL hW h5 h6 o d i j r).1 v s hsd |>.1;simp only[reduceCtorEq,false_and,false_or,AP.injEq,DW.injEq];constructor;{intro hb;exact⟨v,s,⟨rfl,rfl⟩,by rw[FK g];exact hb⟩};{rintro⟨v',s',⟨rfl,rfl⟩,hb⟩;rwa[FK g] at hb}
    rw[l];refine ((e none).inter (FD _)).union ?_;refine Aq λ v=>Aq λ s=>?_;refine (e (some (v,s))).inter ?_;split_ifs with g;{exact q (i,j) v s r hpool g b};{exact Kf}
   .
    have l:{d:qu | ¬ ww c L W Q K f ωx d (i,j)}=
     ⋃ (v:Z) (s:I 3),
      {d | (qj c L W Q K f ωx d i j).1=some (v,s)} ∩
      (if _h:wg L W Q ωx (i,j) v s then {d | c f ωx (i,j) v s d=none} else ∅):=by
     ext d;simp only[A3,ww,hpool,↓reduceIte,AB,DQ]
     cases hsd:(qj c L W Q K f ωx d i j).1 with
     | none=>simp
     | some m=>rcases m with⟨v,s⟩;have g:=(zx hL hW h5 h6 o d i j r).1 v s hsd |>.1;simp only[not_not,AP.injEq,DW.injEq];constructor;{intro hn;exact⟨v,s,⟨rfl,rfl⟩,by rw[FK g];exact hn⟩};{rintro⟨v',s',⟨rfl,rfl⟩,hn⟩;rwa[FK g] at hn}
    rw[l];refine Aq λ v=>Aq λ s=>?_;refine (e (some (v,s))).inter ?_;split_ifs with g;{exact q (i,j) v s r hpool g none};{exact Kf}
  .
   constructor
   .
    intro b;have l:{d:qu | (qj c L W Q K f ωx d i j).2=b}=
     {d | (none:W0 (X O×X O))=b}:=by
     ext d;rw[A3,n d,F6 hpool];rfl
    rw[l];exact FD _
   {have l:{d:qu | ¬ ww c L W Q K f ωx d (i,j)}=∅:=(by ext d;simp[ww,hpool]);rw[l];exact Kf}
 intro i
 induction i with
 | zero=>
  intro j r;have e:∀ a,B {d | (qj c L W Q K f ωx d 0 j).1=a}:=λ a=>by
   simp only[qj];exact FD _
  exact⟨e,k 0 j r e⟩
 | succ i ih=>
  intro j r;obtain⟨z,h0⟩:=zk r;obtain⟨h1,h2,_⟩:=ih (j-1) z;obtain⟨h3,h4,_⟩:=ih (j+1) h0;have e:∀ a,B {d | (qj c L W Q K f ωx d (i+1) j).1=a}:=by
   intro a;let y:W0 (Z×I 3)->W0 (X O×X O)->W0 (Z×I 3)->W0 (X O×X O)->W0 (Z×I 3):=
    λ t u w x=>match t,u with
     | some (v_p,_),some (pU,_)=>some (qe v_p pU,1)
     | _,_=>
      match w,x with
      | some (v_p,_),some (_,pD)=>some (qe v_p pD,2)
      | _,_=>none
   have l:{d:qu | (qj c L W Q K f ωx d (i+1) j).1=a}=
    ⋃ (t:W0 (Z×I 3)) (u:W0 (X O×X O)) (w:W0 (Z×I 3)) (x:W0 (X O×X O)) (_:y t u w x=a),
     {d | (qj c L W Q K f ωx d i (j-1)).1=t} ∩
     {d | (qj c L W Q K f ωx d i (j-1)).2=u} ∩
     {d | (qj c L W Q K f ωx d i (j+1)).1=w} ∩
     {d | (qj c L W Q K f ωx d i (j+1)).2=x}:=by
    ext d;simp only[A3,AB,DQ];constructor;{intro h;exact⟨_,_,_,_,h,⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩⟩};{rintro⟨t,u,w,x,hc,⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩⟩;exact hc}
   rw[l];exact Aq λ t=>Aq λ u=>Aq λ w=>Aq λ x=>Aq λ _=>(((h1 t).inter (h2 u)).inter (h3 w)).inter (h4 x)
  exact⟨e,k (i+1) j r e⟩
lemma jz {c:A->q4->O×V->Z->I 3->qu->W0 (X O×X O)} {L W Q K:O} (hL:1<=L) (hW:1<=W) {z:A} (hc:0< z) {ωx:q4} (hd:CX ωx) (h7:∀(p:O×V) (u:Z) (s:I 3),F5 ((p.1:V)+p.2)->PF L W Q K ωx p->wg L W Q ωx p u s->∀ ωd₁ ωd₂,(∀ e∈w5 L W ωx p,ωd₁ e=ωd₂ e)->c z ωx p u s ωd₁=c z ωx p u s ωd₂) (hf:∀(p:O×V) (u:Z) (s:I 3),F5 ((p.1:V)+p.2)->PF L W Q K ωx p->wg L W Q ωx p u s->∀ a,B {g | c z ωx p u s g=a}) (hB:∀(p:O×V) (u:Z) (s:I 3),F5 ((p.1:V)+p.2)->PF L W Q K ωx p->wg L W Q ωx p u s->PD {g | c z ωx p u s g=none}<=E (1/20000)) (m:∀(p:O×V) (u:Z) (s:I 3),F5 ((p.1:V)+p.2)->PF L W Q K ωx p->wg L W Q ωx p u s->∀ g pU pD,c z ωx p u s g=some (pU,pD)->pU≠[]/\pU.Nodup/\(∀ v∈pU,v∈qb L W ωx p)/\qA (q6 ωx) u pU/\qw g u pU<=(12718/10000:J)*(L:J)/(R*(z:J))/\(∃ w_up,qe u pU=some w_up/\w_up∈qb L W ωx p/\q6 ωx w_up∈qa Q (w2 L W Q p))/\pD≠[]/\pD.Nodup/\(∀ v∈pD,v∈qb L W ωx p)/\qA (q6 ωx) u pD/\qw g u pD<=(12718/10000:J)*(L:J)/(R*(z:J))/\(∃ w_dn,qe u pD=some w_dn/\w_dn∈qb L W ωx p/\q6 ωx w_dn∈qa Q (wj L W Q p))):∀(n:O) (T:F (O×V)),T.card=n->(∀ p∈T,F5 ((p.1:V)+p.2))->PD {g:qu | ∀ p∈T,¬ ww c L W Q K z ωx g p} ≤ E ((1/20000:J)^n):=by
 intro n
 induction n with
 | zero=>intro T hcard _;have hT:T=∅:=Finset.card_eq_zero.mp hcard;subst hT;simp
 | succ n ih=>
  intro T hcard heven;have hH:T.Nonempty:=Finset.card_pos.mp (by omega);obtain⟨f,t,hh⟩:=Finset.exists_max_image T Bg hH;let T':F (O×V):=T.erase f;have hi:T'.card=n:=(by have:=LD t;dsimp only[T'] at*;omega);have l:F5 ((f.1:V)+f.2):=heven f t;have he_T':∀ p∈T',F5 ((p.1:V)+p.2):=λ p hp=>heven p (K8 hp);let E_max:Set (Dp Z):=w5 L W ωx f;let i:Dp Z->Prop:=λ e=>e∉E_max;have hw:=wR (μ:=λ _:Dp Z=>q9) i;let PD_out:=Af λ _:{e:Dp Z // i e}=>q9;let PD_in:=Af λ _:{e:Dp Z // ¬ i e}=>q9;let h2:qu->({e // i e}->J)×({e // ¬ i e}->J):=λ g=>((λ e=>g e.1),(λ e=>g e.1));let b:({e // i e}->J)×({e // ¬ i e}->J)->qu:=λ x e=>if h:i e then x.1 ⟨e,h⟩ else x.2 ⟨e,h⟩;have q:G b:=(by refine As _ λ e=>?_;by_cases h:i e;{have h8:(λ x=>b x e)=λ x=>x.1 ⟨e,h⟩:=(by funext x;simp[b,h]);rw[h8];exact (A1 (⟨e,h⟩:{e:Dp Z // i e})).comp Bt};{have h8:(λ x=>b x e)=λ x=>x.2 ⟨e,h⟩:=(by funext x;simp[b,h]);rw[h8];exact (A1 (⟨e,h⟩:{e:Dp Z // ¬ i e})).comp BF});have h3:∀ g,b (h2 g)=g:=λ g=>by
   funext e;by_cases h:i e<;>simp[b,h2,h]
  let j:Set qu:={g | ∀ p∈T,¬ ww c L W Q K z ωx g p};have h0:B j:=(by have h8:j=⋂ p∈T,{g | ¬ ww c L W Q K z ωx g p}:=(by ext g;simp[j]);rw[h8];exact Dw _ λ p hp=>(en hL hW hc hd hf m p.1 p.2 (heven p hp)).2.2);have hj:j=h2 ⁻¹' (b ⁻¹' j):=(by ext g;simp[Ao,h3]);have hr:PD (h2 ⁻¹' (b ⁻¹' j))=(PD_out.prod PD_in) (b ⁻¹' j):=hw.measure_preimage (h0.preimage q).nullMeasurableSet;rw[show {g | ∀ p∈T,¬ ww c L W Q K z ωx g p}=j from rfl,hj,hr,HH (h0.preimage q)];let w:{e // ¬ i e}->J:=λ _=>0;let G_out:Set ({e // i e}->J):=
   {d | ∀ p∈T',¬ ww c L W Q K z ωx (b (d,w)) p}
  have h1:B G_out:=(by have hx:B {g:qu | ∀ p∈T',¬ ww c L W Q K z ωx g p}:=(by have h8:{g:qu | ∀ p∈T',¬ ww c L W Q K z ωx g p}=⋂ p∈T',{g | ¬ ww c L W Q K z ωx g p}:=(by ext g;simp);rw[h8];exact Dw _ λ p hp=>(en hL hW hc hd hf m p.1 p.2 (he_T' p hp)).2.2);exact hx.preimage (q.comp (measurable_id.prodMk A4)));have h9:∀ d:{e // i e}->J,PD_in (DW d ⁻¹' (b ⁻¹' j)) <=G_out.indicator (λ _=>E (1/20000)) d:=by
   intro d;have o:∀(k:{e // ¬ i e}->J),∀ e,e∉w5 L W ωx f->b (d,k) e=b (d,w) e:=λ k e he=>by
    simp[b,i,E_max,he]
   by_cases hG:d∈G_out
   .
    rw[FT hG];let y:=b (d,w);by_cases hpool:PF L W Q K ωx f
    .
     cases hsd0:(qj c L W Q K z ωx y f.1 f.2).1 with
     | none=>have r:DW d ⁻¹' (b ⁻¹' j)=∅:=(by ext k;simp only[Ao,j,A3,Ki,iff_false];intro h6;have hn:=h6 f t;have h4:=(zc hL hW hc hd h7 m l (o k) f.1 FB f.2 l).1;simp only[ww,hpool,↓reduceIte,h4,y,hsd0] at hn;exact hn trivial);rw[r,Kv];exact bot_le
     | some u=>
      rcases u with⟨u,s⟩;have h5:=(zx hL hW hc hd m y f.1 f.2 l).1 u s hsd0 |>.1;let B_in:Set ({e // ¬ i e}->J):=
       {k | c z ωx f u s (b (d,k))=none}
      have hs:DW d ⁻¹' (b ⁻¹' j)⊆B_in:=(by intro k hE;have hn:=hE f t;have h4:=(zc hL hW hc hd h7 m l (o k) f.1 FB f.2 l).1;simp only[ww,hpool,↓reduceIte,h4,y,hsd0,not_not] at hn;exact hn);have hC:B B_in:=(hf f u s l hpool h5 none).preimage (q.comp (A4.prodMk measurable_id));have ht:=FP (μ:=PD_out) (ν:=PD_in) |>.comp hw;have ho:(λ g:qu=>λ e:{e // ¬ i e}=>g e.1) ⁻¹' B_in=
       {g | c z ωx f u s g=none}:=by
       ext g;simp only[Ao,B_in,A3];have hu:∀ e∈w5 L W ωx f,b (d,λ x:{x // ¬ i x}=>g x.1) e=g e:=λ e he=>by
        have hI:¬ i e:=(by simp[i,E_max,he]);simp[b,hI]
       rw[h7 f u s l hpool h5 _ _ hu]
      calc
       PD_in (DW d ⁻¹' (b ⁻¹' j)) <= PD_in B_in:=Dv hs
       _ = PD ((λ g:qu=>λ e:{e // ¬ i e}=>g e.1) ⁻¹' B_in):=(ht.measure_preimage hC.nullMeasurableSet).symm
       _ = PD {g | c z ωx f u s g=none}:=by rw[ho]
       _<=E (1/20000):=hB f u s l hpool h5
    {have r:DW d ⁻¹' (b ⁻¹' j)=∅:=(by ext k;simp only[Ao,j,A3,Ki,iff_false];intro h6;exact h6 f t (by simp[ww,hpool]));rw[r,Kv];exact bot_le}
   {rw[Fk hG];have r:DW d ⁻¹' (b ⁻¹' j)=∅:=(by ext k;simp only[Ao,j,A3,Ki,iff_false];intro h6;apply hG;intro p hp;have hg:p∈T:=K8 hp;have ha:p≠ f:=LK hp;have hb:p.1<=f.1:=hh p hg;have hD:=(zc hL hW hc hd h7 m l (o k) p.1 hb p.2 (he_T' p hp)).2 ha |>.2;exact λ h=>h6 p hg (hD.mpr h));rw[r,Kv]}
  have hq:=Br (μ:=PD_out) (ν:=PD_in) |>.comp hw;have hk:(λ g:qu=>λ e:{e // i e}=>g e.1) ⁻¹' G_out=
   {g:qu | ∀ p∈T',¬ ww c L W Q K z ωx g p}:=by
   ext g;simp only[Ao,G_out,A3];refine forall₂_congr λ p hp=>?_;have hg:p∈T:=K8 hp;have ha:p≠ f:=LK hp;have hb:p.1<=f.1:=hh p hg;have hv:∀ e,e∉w5 L W ωx f->b (λ x:{x // i x}=>g x.1,w) e=g e:=λ e he=>by
    have hm:i e:=he;simp[b,hm]
   exact not_congr ((zc hL hW hc hd h7 m l hv p.1 hb p.2 (he_T' p hp)).2 ha |>.2)
  have hy:PD_out G_out=PD ((λ g:qu=>λ e:{e // i e}=>g e.1) ⁻¹' G_out):=(hq.measure_preimage h1.nullMeasurableSet).symm
  calc
   ∫⁻ d,PD_in (DW d ⁻¹' (b ⁻¹' j)) ∂PD_out <= ∫⁻ d,G_out.indicator (λ _=>E (1/20000)) d ∂PD_out:=lintegral_mono h9
   _ = E (1/20000)*PD_out G_out:=lintegral_indicator_const h1 _
   _ = E (1/20000)*PD {g | ∀ p∈T',¬ ww c L W Q K z ωx g p}:=by rw[hy,hk]
   _<=E (1/20000)*E ((1/20000:J)^n):=by gcongr;exact ih T' hi he_T'
   _ = E ((1/20000:J)^(n+1)):=by rw[pow_succ',Ab (by norm_num)]
def zS (L:O) (b:A) (m:O) (a:qJ):Prop:=∃(i:O) (n:O) (p:I (n+1)->Z),((m+1:O):J)*(L:J)-1<=‖qO a i‖/\IsPath (qO a) (some i) n p/\Gb (λ e=>wK e a) p <=(12718/10000:J)*((m+1:O):J)*(L:J)/(R*(b:J))
def wJ (L:O) (a:A) (M:O) (b:qJ):Prop:=∀ m≤ M,zS L a m b
lemma ju (L:O) (f:A) (m:O):B {a:qJ | zS L f m a}:=by
 have b:∀ v:Z,G (λ a:qJ=>Bn (qO a) v):=by
  intro v;cases v with
  | none=>simp[Bn]
  | some j=>exact (A1 j).comp zn
 have g:{a:qJ | zS L f m a}=
  ⋃ (i:O) (n:O) (p:I (n+1)->Z),
   {a:qJ | ((m+1:O):J)*(L:J)-1<=‖qO a i‖} ∩
   {a:qJ | IsPath (qO a) (some i) n p} ∩
   {a:qJ | Gb (λ e=>wK e a) p <=(12718/10000:J)*((m+1:O):J)*(L:J)/(R*(f:J))}:=by
  ext a;simp[zS,and_assoc]
 rw[g];refine Aq λ i=>Aq λ n=>Aq λ p=>?_;have h:B {a:qJ | ((m+1:O):J)*(L:J)-1<=‖qO a i‖}:=BX A4 (continuous_norm.measurable.comp ((A1 i).comp zn));have l:B {a:qJ | IsPath (qO a) (some i) n p}:=by
  have c:{a:qJ | IsPath (qO a) (some i) n p}=
   {a:qJ | p 0=none/\p (Hc n)=some i/\A6 p} ∩
   ⋂ k:I n,{a:qJ | dist (Bn (qO a) (p k.castSucc)) (Bn (qO a) (p k.succ))<1}:=by
   ext a;simp[IsPath,and_assoc]
  rw[c];refine (FD _).inter (B5 λ k=>?_);exact BW (continuous_dist.measurable.comp ((b (p k.castSucc)).prodMk (b (p k.succ)))) A4
 have o:B {a:qJ | Gb (λ e=>wK e a) p <=(12718/10000:J)*((m+1:O):J)*(L:J)/(R*(f:J))}:=(by have d:G (λ a:qJ=>Gb (λ e=>wK e a) p):=BC _ λ k _=>(A1 _).comp BF;exact BX d A4);exact (h.inter l).inter o
lemma zq (L:O) (b:A) (M:O):B {a:qJ | wJ L b M a}:=by have c:{a:qJ | wJ L b M a}=⋂ m∈S (M+1),{a:qJ | zS L b m a}:=(by ext a;simp[wJ]);rw[c];exact Dw _ λ m _=>ju L b m
lemma wf.exists_le {a:O×V->Prop} {M:O} {j:V} (h:wf a M j):∀ m≤ M,∃ j_m:V,wf a m j_m:=by
 induction M generalizing j with
 | zero=>intro m b;have:m=0:=(by omega);subst this;exact⟨j,h⟩
 | succ M ih=>intro m b;by_cases hmeq:m=M+1;{subst hmeq;exact⟨j,h⟩};{rcases h.2 with c | h2;{exact ih c m (by omega)};{exact ih h2 m (by omega)}}
lemma eg {a:A->q4->O×V->Z->I 3->qu->W0 (X O×X O)} {L W Q K:O} {e:A} {b:qJ}:∀(m:O) (j:V),wf (zO a L W Q K e b) m j->(qj a L W Q K e b.1 b.2 m j).1≠ none/\(qj a L W Q K e b.1 b.2 m j).2≠ none:=by
 intro m
 induction m with
 | zero=>intro j o;rcases o with⟨rfl,c,h⟩;have f:(qj a L W Q K e b.1 b.2 0 0).1=some (none,0):=(by simp[qj]);have d:a e b.1 (0,0) none 0 b.2≠ none:=(by simp only[ww,c,↓reduceIte,f] at h;exact h);refine⟨by rw[f];simp,?_⟩;simp only[qj,c,↓reduceIte];exact d
 | succ m ih=>
  intro j o;rcases o with⟨⟨c,h⟩,hprev⟩;have g:(qj a L W Q K e b.1 b.2 (m+1) j).1≠ none:=by
   dsimp only[qj];rcases hprev with k | hrUp
   .
    obtain⟨l,n⟩:=ih (j-1) k
    cases hD1:(qj a L W Q K e b.1 b.2 m (j-1)).1 with
    | none=>exact Di hD1 l
    | some r=>
     rcases r with⟨x,y⟩
     cases hD2:(qj a L W Q K e b.1 b.2 m (j-1)).2 with
     | none=>exact Di hD2 n
     | some t=>rcases t with⟨p,q⟩;simp
   .
    obtain⟨l,n⟩:=ih (j+1) hrUp
    cases hD1:(qj a L W Q K e b.1 b.2 m (j-1)).1 with
    | some r=>
     rcases r with⟨x,y⟩
     cases hD2:(qj a L W Q K e b.1 b.2 m (j-1)).2 with
     | some t=>rcases t with⟨p,q⟩;simp
     | none=>
      cases hU1:(qj a L W Q K e b.1 b.2 m (j+1)).1 with
      | none=>exact Di hU1 l
      | some u=>
       rcases u with⟨z,s2⟩
       cases hU2:(qj a L W Q K e b.1 b.2 m (j+1)).2 with
       | none=>exact Di hU2 n
       | some w=>rcases w with⟨p,q⟩;simp
    | none=>
     cases hU1:(qj a L W Q K e b.1 b.2 m (j+1)).1 with
     | none=>exact Di hU1 l
     | some u=>
      rcases u with⟨z,s2⟩
      cases hU2:(qj a L W Q K e b.1 b.2 m (j+1)).2 with
      | none=>exact Di hU2 n
      | some w=>rcases w with⟨p,q⟩;simp
  refine⟨g,?_⟩
  cases f:(qj a L W Q K e b.1 b.2 (m+1) j).1 with
  | none=>exact Di f g
  | some vs=>
   rcases vs with⟨v,s⟩;have d:a e b.1 (m+1,j) v s b.2≠ none:=(by simp only[ww,c,↓reduceIte,f] at h;exact h);have i:(qj a L W Q K e b.1 b.2 (m+1) j).2=a e b.1 (m+1,j) v s b.2:=by
    dsimp only[qj] at f ⊢
    rw[Fl c,f]
   rw[i];exact d
lemma eX {c:A->q4->O×V->Z->I 3->qu->W0 (X O×X O)} {L W Q K:O} (hQ:1<=Q) (hL:1<=L) (hW:1<=W) {ρ:A} (hy:0<ρ) {g:qJ} (hl:CX g.1) (o:∀(p:O×V) (x:Z) (s:I 3),F5 ((p.1:V)+p.2)->PF L W Q K g.1 p->wg L W Q g.1 p x s->∀ ωd u pD,c ρ g.1 p x s ωd=some (u,pD)->u≠[]/\u.Nodup/\(∀ v∈u,v∈qb L W g.1 p)/\qA (q6 g.1) x u/\qw ωd x u<=(12718/10000:J)*(L:J)/(R*(ρ:J))/\(∃ f,qe x u=some f/\f∈qb L W g.1 p/\q6 g.1 f∈qa Q (w2 L W Q p))/\pD≠[]/\pD.Nodup/\(∀ v∈pD,v∈qb L W g.1 p)/\qA (q6 g.1) x pD/\qw ωd x pD<=(12718/10000:J)*(L:J)/(R*(ρ:J))/\(∃ w_dn,qe x pD=some w_dn/\w_dn∈qb L W g.1 p/\q6 g.1 w_dn∈qa Q (wj L W Q p))) {M:O} {j:V} (h8:wf (zO c L W Q K ρ g) M j):wJ L ρ M g:=by
 intro m hm;obtain⟨n,hg⟩:=h8.exists_le m hm;have t:F5 ((m:V)+n):=hg.even_sum;obtain⟨_,h4⟩:=eg m n hg
 cases hcr:(qj c L W Q K ρ g.1 g.2 m n).2 with
 | none=>exact Di hcr h4
 | some hj=>
  rcases hj with⟨u,pD⟩;have hf:=zx hL hW hy hl o g.2 m n t;obtain⟨h9,x,s,hs,ht⟩:=hf.2 u pD hcr;obtain⟨h5,hh,ha,h6,hb,d,hn⟩:=hf.1 x s hs;obtain⟨hc,hd,h7,he,ho,⟨f,y,_,z⟩,_⟩:=o (m,n) x s t h9 h5 g.2 u pD ht;let a:X O:=hh++ u;have b:a≠[]:=(by simp[a,hc]);have q:a.Nodup:=by
   refine H9.mpr ⟨ha,hd,λ v hv w hw hx=>?_⟩;subst hx;rcases h6 v hv with⟨k,hk,j',hu,hi⟩;have hq:((k,j'):O×V)≠(m,n):=λ h=>by have:=L0 Bg h;omega
   exact Ah.mp (zU hL hW hl hu t hq) hi (h7 v hw)
  have r:qA (q6 g.1) none a:=(by rw[za,d];exact⟨hb,he⟩);have i:a.getLast b=f:=(by have h1:qe none a=some (a.getLast b):=(by simp[qe,List.getLast?_eq_some_getLast b]);have h2:qe none a=some f:=(by rw[z1,d,y]);exact AP.inj (h1.symm.trans h2));have l:qw g.2 none a <=(12718/10000:J)*((m+1:O):J)*(L:J)/(R*(ρ:J)):=by
   rw[zg,d];have hr:((m+1:O):J)*((12718/10000:J)*(L:J)/(R*(ρ:J)))=(12718/10000:J)*((m+1:O):J)*(L:J)/(R*(ρ:J)):=(by ring);push_cast at hr ⊢
   linarith
  refine⟨f,a.length,qp none a,?_,?_,?_⟩;{exact ev hQ n z};{have hp:=eG (q6 g.1) a b q r;rwa[i] at hp};{rw[show (λ e=>wK e g)=g.2 from rfl,zJ];exact l}
lemma jO {g:A->q4->O×V->Z->I 3->qu->W0 (X O×X O)} {L W Q K:O} (hQ:10<=Q) (hL:1<=L) (hW:2<=W) {r:A} (hw:0< r) (y:∀ p:O×V,PX r {c | ¬ PF L W Q K c p}≤ E (1/20000)) (h9:∀(c:q4) (p:O×V) (vs:Z) (s:I 3),CX c->F5 ((p.1:V)+p.2)->PF L W Q K c p->wg L W Q c p vs s->(∀ ωd₁ ωd₂,(∀ e∈w5 L W c p,ωd₁ e=ωd₂ e)->g r c p vs s ωd₁=g r c p vs s ωd₂)/\B {n | g r c p vs s n=none}/\(∀ a,B {n | g r c p vs s n=a})/\PD {n | g r c p vs s n=none}<=E (1/20000)/\(∀ n pU pD,g r c p vs s n=some (pU,pD)->pU≠[]/\pU.Nodup/\(∀ v∈pU,v∈qb L W c p)/\qA (q6 c) vs pU/\qw n vs pU<=(12718/10000:J)*(L:J)/(R*(r:J))/\(∃ w_up,qe vs pU=some w_up/\w_up∈qb L W c p/\q6 c w_up∈qa Q (w2 L W Q p))/\pD≠[]/\pD.Nodup/\(∀ v∈pD,v∈qb L W c p)/\qA (q6 c) vs pD/\qw n vs pD<=(12718/10000:J)*(L:J)/(R*(r:J))/\(∃ w_dn,qe vs pD=some w_dn/\w_dn∈qb L W c p/\q6 c w_dn∈qa Q (wj L W Q p)))) (M:O):E (1/2:J)<=P r {ω:qJ | wJ L r M ω}:=by
 suffices hfail:P r {ω:qJ | ¬ wJ L r M ω}<=E (1/2:J) by
  have hl:{ω:qJ | ¬ wJ L r M ω}={ω:qJ | wJ L r M ω}ᶜ:=rfl;have hy:P r {ω | wJ L r M ω}+P r {ω | ¬ wJ L r M ω}=1:=(by rw[hl];have h:=GZ (μ:=P r) (zq L r M);simpa only[BH] using h);have hs:E (1/2:J)+E (1/2:J)=1:=(by rw[<- Bx (by norm_num) (by norm_num)];norm_num);by_contra hlt;push Not at hlt;have h4:=KZ (FH _ _) hlt hfail;rw[hy,hs] at h4;exact lt_irrefl _ h4
 let i (b:O) (d:I b->wi):F (O×V):=
  ((U:F (I b)).filter (λ t=>d t=.SE\/d t=.SW)).image
   (λ t=>
    let u:V×V:=(-1+∑ k∈U.filter (λ k:I b=>k.1< t.1),(d k).dx,∑ k∈U.filter (λ k:I b=>k.1< t.1),(d k).dy);let q:V×V:=qP.lDm (u,d t)
    (q.1.toNat,q.2))
 let l (b:O):F (I b->wi):=U.filter λ d=>b≤4*(i b d).card/\∀ p∈i b d,p.1≤ M/\F5 ((p.1:V)+p.2);let m (S:F (O×V)) (c:q4):Y:=E ((1/20000:J)^(S.filter (λ p=>PF L W Q K c p)).card);have ha:B {ω:qJ | ¬ wJ L r M ω}:=(zq L r M).compl;rw[P,HH ha];have h7:∀ᵐ c ∂(PX r),PD (DW c ⁻¹' {ω:qJ | ¬ wJ L r M ω}) <=m {(0,0)} c+∑' (b:O),if 4≤ b then ∑ d∈l b,m (i b d) c else 0:=by
  filter_upwards [e9 hw] with c hd;have hz:=λ p v s he h3 h8=>(h9 c p v s hd he h3 h8).1;have ht:=λ p v s he h3 h8=>(h9 c p v s hd he h3 h8).2.2.1;have hJ:=λ p v s he h3 h8=>(h9 c p v s hd he h3 h8).2.2.2.1;have hq:=λ p v s he h3 h8=>(h9 c p v s hd he h3 h8).2.2.2.2;have hf:∀ S:F (O×V),(∀ p∈S,F5 ((p.1:V)+p.2))->PD {n:qu | ∀ p∈S,¬ zO g L W Q K r (c,n) p}≤ m S c:=by
   intro S heS;let h2:=S.filter (λ p=>PF L W Q K c p);have hA:{n:qu | ∀ p∈S,¬ zO g L W Q K r (c,n) p} ⊆
    {n:qu | ∀ p∈h2,¬ ww g L W Q K r c n p}:=by
    intro n hM p hp;rcases C.mp hp with⟨hO,h3⟩;intro hN;exact hM p hO ⟨h3,hN⟩
   exact (Dv hA).trans
    (jz hL (by omega) hw hd hz ht hJ hq h2.card h2 rfl
     λ p hp=>heS p (C.mp hp).1)
  have hm:DW c ⁻¹' {ω:qJ | ¬ wJ L r M ω} ⊆
   {n:qu | ¬ zO g L W Q K r (c,n) (0,0)} ∪
   ⋃ (b:O) (_:4≤ b),⋃ d∈l b,
    {n:qu | ∀ p∈i b d,¬ zO g L W Q K r (c,n) p}:=by
   intro n hF;have hB:∀ j:V,¬ wf (zO g L W Q K r (c,n)) M j:=(by intro j ho;exact hF (eX (by omega) hL (by omega) hw hd hq ho));by_cases h0:zO g L W Q K r (c,n) (0,0)
   .
    right;obtain⟨b,d,o,S,z,hj,hk⟩:=jb h0 hB
    simp only[AB,A3];refine⟨b,o,d,?_,λ p hp=>(z p (hk.symm ▸ hp)).2.2⟩;simp only[l,C,T,Db];rw[show i b d=S from hk.symm];exact⟨hj,λ p hp=>⟨(z p hp).1,(z p hp).2.1⟩⟩
   {exact GN h0}
  refine (Dv hm).trans ((measure_union_le _ _).trans (Bv ?_ ?_));{have h0:=hf {(0,0)} (by simp);simpa only[KD,forall_eq] using h0};{refine (Km _).trans (Bj λ b=>?_);by_cases o:4<=b;{simp only[o,Set.iUnion_true,↓reduceIte];exact (GY _ _).trans (Am λ d w=>hf (i b d) λ p hp=>((C.mp w).2.2 p hp).2)};{simp[o]}}
 have x:∀(S:F (O×V)),(∀ p∈S,F5 ((p.1:V)+p.2))->G (m S):=λ S heS=>(zl hL (by omega) (by omega) y S heS).1;have hg:∀ b:O,G (λ c:q4=>if 4≤ b then ∑ d∈l b,m (i b d) c else 0):=(by intro b;by_cases o:4<=b;{simp only[o,↓reduceIte];exact BC _ λ d w=>x _ λ p hp=>((C.mp w).2.2 p hp).2};{simp only[o,↓reduceIte];exact A4});refine (lintegral_mono_ae h7).trans ?_;rw[lintegral_add_left (x {(0,0)} (by simp)),
  lintegral_tsum (λ b=>(hg b).aemeasurable)]
 have hn:(∫⁻ c,m {(0,0)} c ∂(PX r))<=E (1/10000:J):=(by simpa[m] using (zl hL (by omega) (by omega) y {(0,0)} (by simp)).2);have hb:∀ b:O,(∫⁻ c,(if 4≤ b then ∑ d∈l b,m (i b d) c else 0) ∂(PX r)) ≤ if 4<=b then E ((2/5:J)^b) else 0:=by
  intro b;by_cases o:4<=b
  .
   simp only[o,↓reduceIte];rw[lintegral_finsetSum _ λ d w=>x _ λ p hp=>((C.mp w).2.2 p hp).2];have hh:∀ d∈l b,(∫⁻ c,m (i b d) c ∂(PX r))<=E ((1/10:J)^b):=by
    intro d w;have hi:=(C.mp w).2;refine ((zl hL (by omega) (by omega) y
     (i b d) λ p hp=>(hi.2 p hp).2).2).trans (Aj ?_)
    calc
     (1/10000:J)^(i b d).card = ((1/10:J)^4)^(i b d).card:=by norm_num
     _ = (1/10:J)^(4*(i b d).card):=by rw[<- Hl]
     _<=(1/10:J)^b:=pow_le_pow_of_le_one (by norm_num) (by norm_num) hi.1
   refine (Am hh).trans ?_;rw[B8,BM];have hu:(l b).card<=4^b:=by
    calc
     (l b).card<=(U:F (I b->wi)).card:=LT _ _
     _ = AR (I b->wi):=rfl
     _ = (AR wi)^b:=by rw[Fintype.card_fun,Bd]
     _ = 4^b:=by rw[show AR wi=4 from rfl]
   have hx:((l b).card:Y)<=E ((4:J)^b):=(by rw[<- B6];exact Aj (by exact_mod_cast hu))
   calc
    ((l b).card:Y)*E ((1/10:J)^b) <= E ((4:J)^b)*E ((1/10:J)^b):=by gcongr
    _ = E ((4:J)^b*(1/10:J)^b):=(Ab (by positivity)).symm
    _ = E ((2/5:J)^b):=by rw[<- G3];congr 1;norm_num
  {simp[o]}
 have hc:(∑' b:O,if 4≤ b then E ((2/5:J)^b) else 0)=E (16/375:J):=by
  have hC:=(add_left_injective 4).tsum_eq (f:=λ b:O=>if 4<=b then E ((2/5:J)^b) else 0)
   (λ b hG=>by
    have hK:4<=b:=(by by_contra hlt;exact hG (by simp[hlt]));exact⟨b-4,HU hK⟩)
  rw[<- hC];simp only[Ly,↓reduceIte];have hr:HasSum (λ k:O=>(2/5:J)^(k+4)) (16/375:J):=by
   have h1:=(hasSum_geometric_of_lt_one (by norm_num:(0:J)<=2/5)
    (by norm_num:(2/5:J)<1)).mul_right ((2/5:J)^4)
   have hD:(λ k:O=>(2/5:J)^(k+4))=λ k=>(2/5:J)^k*(2/5:J)^4:=(by ext k;rw[L1]);have hE:(1-2/5:J)⁻¹*(2/5:J)^4=16/375:=(by norm_num);rwa[<- hD,hE] at h1
  rw[<- L4 (λ k=>by positivity) hr.summable,hr.tsum_eq]
 calc
  (∫⁻ c,m {(0,0)} c ∂(PX r))+∑' b:O,∫⁻ c,(if 4≤ b then ∑ d∈l b,m (i b d) c else 0) ∂(PX r) ≤ E (1/10000:J)+∑' b:O,(if 4≤ b then E ((2/5:J)^b) else 0):=Bv hn (Bj hb)
  _ = E (1/10000:J)+E (16/375:J):=by rw[hc]
  _ = E (1/10000+16/375:J):=(Bx (by norm_num) (by norm_num)).symm
  _<=E (1/2:J):=Aj (by norm_num)
lemma prove_disproof:¬ (type_of% @OMA.S_mo_179717.main):=by
 intro hO;obtain⟨Q,L,W,Kn,hl,hS,hQ,hL,hW,_,h9,ht⟩:=eN;obtain⟨ha,l,h4⟩:=hO q9 jD (1/100:J) (by norm_num);let o:A:=max hl ⟨ha,l.le⟩;have t:hl<=o:=Dz _ _;have f:0< o:=AV h9 t;have hb:ha<=(o:J):=(by have:(⟨ha,l.le⟩:A)<=o:=BN _ _;exact_mod_cast this);obtain⟨hu,hv⟩:=ht o t;let d:Set qJ:=⋂ M:O,{a:qJ | wJ L o M a};have g:E (1/2:J)<=P o d:=(by rw[measure_iInter_of_ae_antitone (s:=λ M:O=>{a:qJ | wJ L o M a}) (LE _ λ a k6 k7 hy h8 m hm=>h8 m (hm.trans hy)) (λ M=>(zq L o M).nullMeasurableSet) ⟨0,FH _ _⟩];exact le_iInf λ M=>jO hQ hL hW f hu hv M);have b:d⊆{a:qJ | Dd (qO a)}:=(by intro a h8 R;let M:O:=FQ (max R 0)+1;have hM:zS L o M a:=(HT.mp h8 M) M FB;rcases hM with⟨i,n,p,x,hP,_⟩;have hG:R<=((M+1:O):J)*(L:J)-1:=(by have h1:R<=(FQ (max R 0):J):=(Dz R 0).trans (G4 _);have h2:(1:J)<=(L:J):=(by exact_mod_cast hL);have h3:(FQ (max R 0):J)+2<=((M+1:O):J):=(by dsimp only[M];push_cast;linarith);nlinarith[B2 (α:=J) (FQ (max R 0))]);exact⟨i,hG.trans x,n,p,hP⟩);have z:P o {a:qJ | Dd (qO a)}≠0:=(by intro h0;have hy:E (1/2:J)<=0:=g.trans ((Dv b).trans_eq h0);have hT:(0:Y)< E (1/2:J):=KQ.mpr (by norm_num);exact not_lt_of_ge hy hT);obtain⟨c,hw,he⟩:=h4 (o:J) hb qJ (P o) qO wK (ex f) (u7 o).1 (u7 o).2 (uc o) z;have hc:=eY f;have h6:∀ᵐ a ∂(P o),Dd (qO a)->Gm (qO a) (λ e=>wK e a) c:=by
  rw[ae_iff] at he ⊢
  have hz:{a:qJ | ¬ (Dd (qO a)->Gm (qO a) (λ e=>wK e a) c)} ⊆
   {a:qJ | ¬ Gm (qO a) (λ e=>wK e a) c}∩{a:qJ | Dd (qO a)}:=by
   intro a h8;push Not at h8;exact⟨h8.2,h8.1⟩
  have hZ:((P o).restrict {a | Dd (qO a)})
   {a | ¬ Gm (qO a) (λ e=>wK e a) c}=0:=he
  have hD:B {a:qJ | Dd (qO a)}:=by
   have hk:∀ v:Z,G (λ a:qJ=>Bn (qO a) v):=by
    intro v;cases v with
    | none=>simp[Bn]
    | some j=>exact (A1 j).comp zn
   have k0:{a:qJ | Dd (qO a)}=
    ⋂ R:O,⋃ (i:O) (n:O) (p:I (n+1)->Z),
     {a:qJ | (R:J)<=‖qO a i‖}∩{a:qJ | IsPath (qO a) (some i) n p}:=by
    ext a;simp only[Dd,A3,HT,AB,DQ];constructor;{intro h R;rcases h (R:J) with⟨i,x,n,p,hp⟩;exact⟨i,n,p,x,hp⟩};{intro h R;rcases h (FQ (max R 0)) with⟨i,n,p,x,hp⟩;exact⟨i,((Dz R 0).trans (G4 _)).trans x,n,p,hp⟩}
   rw[k0];refine B5 λ R=>Aq λ i=>Aq λ n=>Aq λ p=>?_;have h1:B {a:qJ | (R:J)<=‖qO a i‖}:=BX A4 (continuous_norm.measurable.comp ((A1 i).comp zn));have h2:B {a:qJ | IsPath (qO a) (some i) n p}:=by
    have hJ:{a:qJ | IsPath (qO a) (some i) n p}=
     {a:qJ | p 0=none/\p (Hc n)=some i/\A6 p} ∩
     ⋂ k:I n,{a:qJ | dist (Bn (qO a) (p k.castSucc)) (Bn (qO a) (p k.succ))<1}:=by
     ext a;simp[IsPath,and_assoc]
    rw[hJ];refine (FD _).inter (B5 λ k=>?_);exact BW (continuous_dist.measurable.comp ((hk (p k.castSucc)).prodMk (hk (p k.succ)))) A4
   exact h1.inter h2
  have hq:P o ({a:qJ | ¬ Gm (qO a) (λ e=>wK e a) c} ∩
   {a:qJ | Dd (qO a)})=0:=by
   have h2:((P o).restrict {a | Dd (qO a)}) {a | ¬ Gm (qO a) (λ e=>wK e a) c}=P o ({a | ¬ Gm (qO a) (λ e=>wK e a) c}∩{a | Dd (qO a)}):=Measure.restrict_apply' hD;rwa[<- h2]
  exact measure_mono_null hz hq
 have hE:∃ a∈d,(Dd (qO a)->Gm (qO a) (λ e=>wK e a) c)/\(∃ R₀:O,∀(i n:O) (p:I (n+1)->Z),(R₀:J)<=‖qO a i‖->IsPath (qO a) (some i) n p->Gb (λ e=>wK e a) p<=(1272/1000:J)*‖qO a i‖/(R0*(o:J))->(101/50:J)*‖qO a i‖<(n:J)):=by
  by_contra hall;have hz:d ⊆
   {a | ¬ (Dd (qO a)->Gm (qO a) (λ e=>wK e a) c)} ∪
   {a | ¬ ∃ R₀:O,∀(i n:O) (p:I (n+1)->Z),(R₀:J)<=‖qO a i‖->IsPath (qO a) (some i) n p->Gb (λ e=>wK e a) p<=(1272/1000:J)*‖qO a i‖/(R0*(o:J))->(101/50:J)*‖qO a i‖<(n:J)}:=by
   intro a h8;by_cases h1:Dd (qO a)->Gm (qO a) (λ e=>wK e a) c;{exact Fx λ h2=>hall ⟨a,h8,h1,h2⟩};{exact GN h1}
  have h0:P o d=0:=measure_mono_null hz (measure_union_null (ae_iff.mp h6) (ae_iff.mp hc));have hy:E (1/2:J)<=0:=g.trans_eq h0;exact not_lt_of_ge hy (KQ.mpr (by norm_num))
 rcases hE with⟨a,hf,hx,R₀,hC⟩;have hU:Gm (qO a) (λ e=>wK e a) c:=hx (b hf);obtain⟨R_hop,hg,hF⟩:=hU (1/100:J) (by norm_num);let M:O:=max (FQ (max R_hop (R₀:J))+2) 10000;have hV:zS L o M a:=(HT.mp hf M) M FB;rcases hV with⟨i,hn,ho,q,w,hi⟩;have hY:(1:J)<=(L:J):=(by exact_mod_cast hL);have hR:(10000:J)<=(M:J):=(by exact_mod_cast BN _ 10000);have hd:max R_hop (R₀:J)<=((M+1:O):J)*(L:J)-1:=(by have h1:max R_hop (R₀:J)<=(FQ (max R_hop (R₀:J)):J):=G4 _;have h2:(FQ (max R_hop (R₀:J)):J)+2<=(M:J):=(by exact_mod_cast (Dz (FQ (max R_hop (R₀:J))+2) 10000));have h3:(0:J)<=(M:J):=(by positivity);push_cast;nlinarith);have u:R_hop<=‖qO a i‖:=((Dz _ _).trans hd).trans q;have hr:(R₀:J)<=‖qO a i‖:=((BN _ _).trans hd).trans q;have hh:0<‖qO a i‖:=AV hg u;obtain⟨⟨r,hj,y,h5⟩,hrate_min⟩:=hF i u ⟨hn,ho,w⟩;have hs:|(r:J)/‖qO a i‖-c| < 1/100:=hrate_min r hj y h5;have hK:(r:J)<(101/50:J)*‖qO a i‖:=(by have k2:c<2+1/100:=(by linarith[(abs_lt.mp hw).2]);have hA:(r:J)/‖qO a i‖<101/50:=(by have:=(abs_lt.mp hs).2;linarith);exact (div_lt_iff₀ hh).mp hA);have h7:Gb (λ e=>wK e a) hj <=(1272/1000:J)*‖qO a i‖/(R0*(o:J)):=(by have hX:=h5 hn ho w;have k3:(0:J)<(o:J):=f;have hB:(12718/10000:J)*((M+1:O):J)*(L:J) <=(1272/1000:J)*‖qO a i‖:=(by have h1:(12718/10000:J)*((M+1:O):J)*(L:J) <=(1272/1000:J)*(((M+1:O):J)*(L:J)-1):=(by push_cast;nlinarith);linarith[A2 q (by norm_num:(0:J)<=1272/1000)]);exact (hX.trans hi).trans (D0 hB (by positivity)));have hN:(101/50:J)*‖qO a i‖<(r:J):=hC i r hj hr y h7;linarith
end MO179717
end
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179717.main) :=MO179717.prove_disproof
