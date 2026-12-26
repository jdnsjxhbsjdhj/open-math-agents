import OMAStatements.S_mo_447210
-- Earlier partial proof by: gemini-4-neon-xhigh
open Set Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate
namespace OMA.S_mo_447210.zz
open _root_ renaming DifferentiableAt->Aa,DifferentiableOn->Ac,TopologicalSpace->Ad,OMA.S_mo_447210.ProjectiveCharts->Ae,OMA.S_mo_447210.Coord->Af,Metric.isOpen_ball->Ag,Metric.ball->Ah,OpenPartialHomeomorph->Ai,ContinuousAt->Aj,differentiableAt_const->Ak,Metric.closedBall->Al,NormedAddCommGroup->Am,Metric.mem_ball_self->An,Complex.exp->Ao,continuous_const->Ap,Complex.I->Aq,Metric.ball_subset_ball->Ar,Metric.eventually_nhds_iff_ball->As,Metric.ball_subset_closedBall->At,DifferentiableAt.comp->Au,IsOpen->Av,Metric.ball_mem_nhds->Aw,dist_eq_norm->Ay,UpperHalfPlane.ofComplex->Az,Continuous->A0,mem_ball_zero_iff->A1,norm_nonneg->A2,ConnectedSpace->A3,congrArg->A4,nhdsWithin_le_nhds->A5,NormedSpace->A6,ModularForm.E₄->A7,HasCompactSupport->A8,CompactSpace->A9,unitInterval->AA,image_eq_zero_of_notMem_tsupport->AB,contDiffAt_const->AC,ModularForm.discriminant->AD,HasFDerivAt->AF,Set.indicator_of_notMem->AG,smul_eq_mul->AH,Complex.normSq_eq_norm_sq->AI,Finset.sum_congr->AJ,ContinuousAt.comp_of_eq->AK,norm_pos_iff->AL,min_le_right->AM,T2Space->AN,ContinuousOn->AO,eventually_nhds_iff->AP,sub_eq_zero->AQ,MeasureTheory.setIntegral_congr_fun->AR,ModularForm.discriminant_ne_zero->AS,HasDerivAt->AT,Complex.norm_real->AU,circleMap->AV,MulZeroClass.zero_mul->AW,self_mem_nhdsWithin->AX,Set.inter_subset_left->AY,OMA.S_mo_447210.Atlas->AZ,Complex.exp_log->Ba,Set.mem_preimage->Bb,Filter.Eventually.of_forall->Bc,MeasureTheory.IntegrableOn->Bd,continuous_snd->Be,ContDiffAt->Bf,min_le_left->Bg,ContinuousAt.comp->Bh,norm_mul->Bi,UpperHalfPlane->Bj,convex_ball->Bk,HasCompactSupport.intro->Bl,Complex.exp_ne_zero->Bm,ContDiff->Bn,Metric.mem_closedBall->Bo,continuousAt_fst->Bp,IsCompact->Bq,one_ne_zero->Br,mul_div_cancel₀->Bs,differentiableOn_const->Bt,MeasureTheory.Integrable->Bu,continuousAt_const->Bv,mul_assoc->Bw,Complex.norm_exp->Bx,norm_sub_le->By,MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero->Bz,div_mul_cancel₀->B0,tsupport->B1,Complex.continuous_ofReal->B2,ContDiffOn->B3,continuous_norm->B4,Differentiable->B5,mul_ne_zero->B6,differentiableAt_pi->B7,add_sub_cancel_left->B8,Complex.differentiableOn_update_limUnder_of_bddAbove->B9,Complex.normSq_apply->BA,mem_closedBall_zero_iff->BB,norm_add_le->BC,meromorphicOrderAt->BD,differentiableAt_complex_iff_differentiableAt_real->BE,continuous_fst->BF,MulZeroClass.mul_zero->BG,norm_zero->BH,continuousAt_snd->BI,contDiffOn_const->BJ,Complex.log->BK,isOpen_lt->BL,Filter.Tendsto->BM,CuspForm.discriminant->BN,IsPreconnected->BO,Finset.mul_sum->BP,ContinuousLinearMap.toSpanSingleton->BQ,Complex.mul_im->BR,MeasureTheory.integral_const_mul->BS,mul_left_cancel₀->BT,abs_of_pos->BU,Metric.nhds_basis_closedBall->BV,map_smul->BW,Nonempty->BX,continuous_iff_continuousAt->BY,MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero->BZ,UpperHalfPlane.coe_specialLinearGroup_apply->Ca,Complex.dist_le_div_mul_dist_of_mapsTo_ball->Cc,sub_self->Cd,Finset.sum_add_distrib->Ce,Complex.ofReal_im->Cf,Complex.ofRealCLM->Cg,Complex.continuous_re->Ch,Metric.mem_ball->Ci,Metric.closedBall_subset_ball->Cj,continuousOn_const->Ck,Metric.mem_closedBall_self->Cl,ContinuousLinearMap.smul_apply->Cm,ContinuousLinearMap.comp_apply->Cn,Complex.real_smul->Co,Complex.add_im->Cq,hasDerivAt_id->Cr,mul_comm->Ct,UpperHalfPlane.denom->Cu,mul_one->Cv,contDiff_iff_contDiffAt->Cw,SlashInvariantForm.slash_action_eqn''->Cy,Complex.ofReal_re->Cz,CompactIccSpace.isCompact_Icc->C0,mul_nonneg->C1,Filter.eventually_of_mem->C2,Complex.mul_re->C3,mul_right_cancel₀->C4,isOpen_iff_mem_nhds->C5,continuous_subtype_val->C6,div_ne_zero->C7,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable->C8,OMA.S_mo_447210.Elliptic->C9,Int.fract->CA,subset_closure->CB,Finset.sum_mul->CC,one_mul->CD,eventually_nhdsWithin_iff->CE,sub_zero->CF,right_ne_zero_of_mul->CG,differentiableAt_fst->CH,Metric.isOpen_iff->CI,ContinuousLinearMap.proj->CK,Complex.sub_re->CL,Complex.analyticAt_iff_eventually_differentiableAt->CM,CompleteSpace->CN,differentiableAt_id->CO,add_zero->CP,DifferentiableOn.analyticOnNhd->CQ,Complex.log_re->CR,Complex.add_re->CS,Subtype.ext->CT,Filter.Eventually.and->CU,Complex.norm_exp_ofReal_mul_I->CV,mul_le_mul->CW,measurableSet_ball->CX,div_mul_eq_mul_div->CY,convex_halfSpace_re_lt->CZ,Complex.I_mul_I->Da,norm_div->Db,contDiffOn_univ->Dc,UpperHalfPlane.denom_ne_zero->Dd,Complex.norm_fderiv_le_div_of_mapsTo_ball->De,lt_min->Df,MeasureTheory.integral_add->Dg,MeasureTheory.AEStronglyMeasurable->Dh,Complex.normSq->Di,one_pos->Dj,UpperHalfPlane.cuspFunction->Dk,MvPolynomial.eval->Dl,Dist.dist->Dm,Set.mem_univ->Dn,MeasureTheory.integrable_indicator_iff->Do,mul_eq_zero->Dp,eq_div_iff->Dr,differentiableAt_snd->Ds,Complex.norm_natCast->Du,Complex.im->Dv,analyticAt_const->Dw,Int.fract_nonneg->Dx,Int.fract_lt_one->Dy,HasFDerivAt.comp->Dz,mul_le_mul_of_nonneg_left->D0,zero_add->D1,norm_inv->D2,Prod.ext->D3,Pi.smul_apply->D4,MeasureTheory.integral_finsetSum->D5,IsLocallyConstant.iff_eventually_eq->D6,Filter.eventually_and->D7,tendsto_const_nhds->D8,Matrix.det_fin_two->D9,Complex.I_re->DA,Complex.I_im->DB,inv_le_one_of_one_le₀->DC,MeasureTheory.ae_of_all->DD,ContinuousLinearMap.mul->DE,ContinuousLinearMap.ext->DF,Complex.ext->DG,Complex.norm_le_abs_re_add_abs_im->DH,Complex.exp_eq_exp_iff_exists_int->DI,intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le->DJ,MeasureTheory.integral_congr_ae->DK,zpow_ne_zero->DL,mem_closure_iff_nhdsWithin_neBot->DM,isCompact_univ->DN,closure->DO,add_sub_cancel->DP,Set.inter_subset_right->DQ,Finset.sum_eq_zero_iff_of_nonneg->DR,Complex.cosh->DS,Complex.abs_re_le_norm->DT,Complex.abs_im_le_norm->DU,intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip->DV,LinearMap.toContinuousLinearMap->DW,norm_sub_norm_le->DX,hasDerivAt_const->DY,continuous_apply->DZ,UpperHalfPlane.ofComplex_apply->Ea,Fin.sum_univ_two->Eb,div_le_iff₀->Ec,MeasureTheory.integral_sub_left_eq_self->Ed,mul_eq_zero_of_right->Ee,le_abs_self->Ef,gt_mem_nhds->Eg,continuous_circleMap->Eh,continuous_add_const->Ei,Matrix.cons_val_zero->Ej,IsClosed->Ek,ContinuousLinearMap.sub_apply->El,ContinuousLinearMap.add_apply->Em,Complex.exp_add->En,Filter.eventually_all->Eo,if_neg->Ep,Finset.mem_univ->Er,tendsto_nhds_unique->Es,left_ne_zero_of_mul->Et,Metric.mem_nhds_iff->Eu,Complex.ofReal_zero->Ev,tendsto_natCast_atTop_atTop->Ew,PreconnectedSpace.isPreconnected_univ->Ey,sq_nonneg->Ez,sub_add_cancel->E0,one_smul->E1,norm_pow->E3,mul_le_mul_of_nonneg_right->E4,mem_nhdsWithin_of_mem_nhds->E5,mem_closure_iff_frequently->E6,lt_of_le_of_lt->E7,lt_add_one->E8,le_rfl->E9,isClosed_singleton->EA,div_le_div_of_nonneg_right->EB,div_eq_mul_inv->EC,add_le_add->ED,Prod.fst->EE,LinearIndependent.pair_iff->EF,Convex->EG,Circle->EH,mem_interior_iff_mem_nhds->EI,MeasureTheory.Measure.volume_eq_prod->EJ,pow_ne_zero->EK,pow_mul->EL,measurableSet_Ioi->EM,isClosed_tsupport->EN,inv_anti₀->EO,differentiable_pi->EP,Complex.mul_conj'->EQ,one_mem_strictPeriods_SL->ER,isManifold_of_contDiffOn->ES,intervalIntegral.integral_eq_sub_of_hasDerivAt->ET,abs_of_nonneg->EU,ModularFormClass.differentiableAt_cuspFunction->EV,Metric.isClosed_closedBall->EW,Filter.eventuallyEq_of_mem->EX,Filter.atTop->EY,DifferentiableAt.fun_sum->EZ,Complex.finrank_real_complex->Fa,measurable_const->Fc,isCompact_sphere->Fd,isClosed_closure->Fe,div_self->Ff,congrFun->Fg,WithLp.ofLp_toLp->Fh,DiscreteTopology->Fi,SmoothPartitionOfUnity.exists_isSubordinate->Fj,mul_le_of_le_one_right->Fk,mul_inv_cancel_left₀->Fl,if_pos->Fm,contMDiffOn_chart_symm->Fo,DifferentiableOn.deriv->Fq,Complex.sub_im->Fr,Complex.re->Fs,Finset.sum_comm->Ft,smul_apply->Fu,UpperHalfPlane.ofComplex_apply_of_im_pos->Fv,Set.uIoc_subset_uIcc->Fw,ModularFormClass.holo->Fx,MeasureTheory.IsFiniteMeasure->Fy,EisensteinSeries.E_qExpansion_coeff_zero->Fz,ContinuousLinearMap.coe_restrictScalars'->F0,Complex.continuous_im->F1,SlashInvariantFormClass.eq_cuspFunction->F2,zero_le_one->F3,map_zero->F4,isOpen_univ->F5,hasFDerivAt_id->F6,div_eq_div_iff->F7,SimplyConnectedSpace->F8,Prod.snd->F9,MeasureTheory.norm_integral_le_of_norm_le->FA,LinearMap.ker_eq_bot->FB,Finset.single_le_sum->FC,DifferentiableOn.mul->FD,DifferentiableAt.congr_of_eventuallyEq->FE,ContDiffAt.sum->FF,smul_smul->FG,pow_succ'->FH,mul_pow->FI,Fin.cases->FJ,Filter.inter_mem->FK,And.imp->FL,tendsto_nhds_unique_of_frequently_eq->FM,UpperHalfPlane.mdifferentiableAt_iff->FN,Module.finrank_prod->FO,Metric.tendsto_nhds->FP,MeasureTheory.integral_mul_const->FQ,Finset.exists_ne_zero_of_sum_ne_zero->FR,Complex.exp_nat_mul->FS,div_lt_iff₀->FT,dist_triangle->FU,continuous_pi->FV,ContinuousLinearMap.smulRight_apply->FW,UpperHalfPlane.mdifferentiable_iff->FX,SemigroupAction.mul_smul->FY,Complex.polarCoord->FZ,Complex.ofReal_ne_zero->Ga,Complex.intCast_re->Gb,sub_mul->Gc,notMem_tsupport_iff_eventuallyEq->Gd,norm_neg->Ge,map_add->Gf,inv_mul_cancel₀->Gg,Pi.sub_apply->Gh,MeasureTheory.isFiniteMeasure_restrict->Gj,MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul->Gk,MeasureTheory.StronglyMeasurable->Gm,IsSimplyConnected->Gn,HasStrictFDerivAt->Go,Fin.succ->Gp,Fin.cons->Gq,Complex.exp_int_mul_two_pi_mul_I->Gr,Complex.eventually_eq_of_isLocalMax_norm->Gs,ChartedSpace->Gt,tendsto_inv_atTop_nhds_zero_nat->Gu,intervalIntegral.integral_of_le->Gv,Set.mem_iUnion₂->Gw,Metric.cthickening->Gx,Complex.re_add_im->Gy,dist_comm->Gz,add_apply->G0,abs_le->G1,UpperHalfPlane.I->G3,Set.mem_iUnion->G4,Set.eq_univ_iff_forall->G5,Pi.single->G6,Or.inr->G7,MeasureTheory.ae_restrict_iff'->G8,IsClopen.eq_univ->G9,Fin.sum_univ_one->GA,ContinuousLinearMap.smulRightL->GB,ContinuousLinearMap.proj_apply->GC,modelWithCornersSelf_coe_symm->GD,isClosed_eq->GF,Subtype.val->GG,Metric.tendstoUniformlyOn_iff->GH,LinearMap.det_restrictScalars->GI,Finset.univ->GJ,Filter.eventually_gt_atTop->GK,ContinuousLinearMap.smul_comp->GM,subset_tsupport->GN,nhdsWithin_mono->GO,dist_zero_right->GP,deriv_circleMap->GQ,continuousAt_id->GR,closure_minimal->GS,Set.mem_setOf_eq->GU,ContDiffAt.comp->GV,Complex.differentiableAt_exp->GW,pow_two->GX,MeasureTheory.integral_nonneg->GY,ContDiffAt.contDiffWithinAt->GZ,subset_rfl->Hh,sub_right_comm->HH,sub_eq_add_neg->Ia,lt_of_lt_of_le->Ib,inv_eq_of_mul_eq_one_right->Ic,fderiv_fun_sum->Ie,div_eq_inv_mul->Ig,dist_pi_lt_iff->Ih,contMDiffOn_iff_contDiffOn->Ii,contDiff_const->Ij,circleIntegral->Ik,add_comm->Il,abs_nonneg->In,MeasureTheory.Measure.prod_restrict->Io,IsManifold->Ip,ContinuousLinearEquiv.refl->Iq,Complex.ofReal_sum->Ir,Circle.exp->It,isPreconnected_closed_iff->Iu,TendstoLocallyUniformlyOn->Iv,LocallyPathConnectedSpace->Iw,Filter.limUnder->Ix,FiberBundle.isCoveringMap->Iy,ContinuousLinearMap.apply->Iz,sq_pos_of_pos->I0,modelWithCornersSelf_coe->I1,measurableSet_closedBall->I2,lt_of_pow_lt_pow_left₀->I3,isPreconnected_singleton->I4,isClosed_univ->I5,intervalIntegrable_const->I6,forall_congr'->I7,finsum_eq_sum_of_fintype->I8,UpperHalfPlane.atImInfty->I9,Submodule.mem_orthogonal->IA,ModularGroup.denom_apply->IB,LinearMap.det->IC,Int.mul_ediv_cancel_left->ID,DifferentiableOn.fun_sum->IE,Complex.im_ofReal_mul->IF,zero_smul->IG,norm_smul->IH,mul_inv_cancel_right₀->II,integral_complex_ofReal->IJ,Metric.continuousAt_iff->IK,MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero->IL,ContinuousLinearMap.snd->IM,ContinuousLinearMap.fst->IN,Algebra.norm_complex_eq->IP,or_iff_right->IQ,one_pow->IR,not_lt->IS,norm_sub_rev->IT,mul_lt_of_lt_one_right->IU,map_mul->IV,isClosed_Icc->IW,inv_mul_cancel_left₀->IX,closure_mono->IY,UpperHalfPlane.ext_iff->IZ,Set.Icc_inter_Icc_eq_singleton->Jh,PeriodPair.mem_lattice->JH,MvPolynomial->Kh,Metric.thickening_subset_cthickening->KH,MeasureTheory.LocallyIntegrableOn->La,LinearMap.range_eq_top->Lb,Finset.univ_sum_single->Lc,Finset.sum_sub_distrib->Ld,Finset->Le,Complex.ofReal_intCast->Lf,Complex.ofReal_eq_zero->Lg,continuous_finsetProd->Lh,UpperHalfPlane.coe_im->Li,Submodule.subset_span->Lj,Metric.closedBall_subset_closedBall->Lk,Finite.bddAbove_range->Ll,Filter.mem_of_superset->Ln,Filter.EventuallyEq.deriv_eq->Lo,DifferentiableAt.clog->Lq,Complex.abs_arg_le_pi->Lr,zero_sub->Ls,two_ne_zero->Lt,mul_inv_rev->Lu,inv_ne_zero->Lv,differentiable_const->Lw,Set.univ_nonempty->Lx,Set.inter_union_distrib_left->Ly,Set.inter_eq_left->Lz,MvPolynomial.eval_eq->L0,MeasureTheory.integral_indicator->L1,DifferentiableAt.mul->L3,Complex.sin->L4,Complex.conjCLE->L5,BddAbove->L6,MulAction.toPermHom->L7,Int.fract_add_floor->L8,ContinuousOn.inv₀->L9,Continuous.tendsto'->LA,Bornology.IsBounded->LB,measurableSet_uIoc->LC,lt_min_iff->LD,eventually_le_nhds->LF,div_lt_one->LG,div_eq_iff->LH,add_sub_right_comm->LI,WithTop.coe_le_coe->LJ,UpperHalfPlane.ext->LK,Set.mem_Ioi->LL,RCLike.inner_apply->LM,PeriodPair->LN,MeasureTheory.setIntegral_const->LO,MeasureTheory.measure_mono_null->LP,MeasureTheory.integral_sub->LQ,MeasureTheory.integral_div->LR,MeasureTheory.Measure->LS,Measurable->LU,Int.abs_lt_one_iff->LV,HasDerivAt.fun_sum->LW,Finset.sum_mul_sum->LX,Finset.sum_eq_zero->LY,DFunLike.congr_fun->LZ,Complex.ofReal_sin->Ma,Complex.ofReal_one->Mb,Complex.ofReal_cos->Mc,Complex.norm_ofNat->Md,Complex.neg_re->Me,Complex.intCast_im->Mf,AnalyticAt->Mg,pow_pos->Mh,mul_sub->Mi,mul_pos->Mj,mul_inv_cancel₀->Ml,measurableSet_Ioo->Mm,measurableSet_Iio->Mn,isCompact_univ_pi->Mo,eq_comm->Mp,convex_closedBall->Mq,continuousOn_univ->Mr,Metric.sphere_subset_closedBall->Ms,IsLocallyConstant->Mt,HasFDerivWithinAt->Mu,Finset.sum_le_sum->Mv,ContractibleSpace->Mw,ContinuousOn.comp->Mx,Circle.exp_eq_exp->My,sum_apply->Mz,sub_apply->M0,norm_ne_zero_iff->M1,isOpen_ne->M2,add_assoc->M3,Units.ext->M4,Subgroup.coe_mul->M5,Set.range->M6,Set.Icc_union_Icc_eq_Icc->M7,Matrix.mul_apply->M8,ContinuousOn.mul->M9,ContinuousMap.id->MJ,zpow_sub_one₀->MK,tendsto_pi_nhds->ML,mul_ne_zero_iff->MN,isOpen_discrete->MO,inv_smul_eq_iff->MP,hasFDerivAt_fst->MQ,deriv_add_const->MR,Nat.le_add_left->MS,LipschitzOnWith->MT,Finset.sum_pos'->MU,FiberBundleCore->MV,Complex.zero_im->MW,sub_sub_cancel->MX,sub_eq_neg_add->MY,pow_succ->MZ,neg_add_cancel->Na,isCompact_uIcc->Nb,half_pos->Nc,fderiv_fun_sub->Nd,fderiv_fun_mul->Nf,ball_prod_same->Ng,Set.MapsTo->Nh,PiLp.ext->Ni,Pi.single_smul->Nj,Or.inl->Nk,Module.finrank->Nl,Finset.sum_div->Nm,Finite->Nn,Filter.tendsto_add_atTop_nat->No,Filter->Np,Dense->Nq,Complex.log_im->Nr,measurable_id->Ns,le_of_tendsto->Nt,isOpen_ne_fun->Nu,inv_smul_smul->Nv,exists_nat_gt->Nw,contDiffAt_pi->Nx,closure_union->Ny,Units.val_mul->N0,Set.mem_singleton_iff->N1,Set.eq_univ_of_forall->N2,Prod.mk.injEq->N3,Nat.cast_succ->N4,MeromorphicOn->N5,MeasureTheory.Measure.restrict_apply_univ->N6,IsCoveringMap->N7,zsmul_eq_mul->N8,zpow_natCast->N9,sub_sub->NA,mul_inv->NB,map_sum->NC,map_sub->ND,le_max_right->NE,dif_pos->NF,add_mul->NG,abs_mul->NH,WithTop->NI,Set.indicator_nonneg->NJ,Pi.mul_apply->NK,Pi.add_apply->NL,MeasureTheory.MemLp->NM,MeasureTheory.Measure.pi->NN,MeasureTheory.Measure.eqOn_open_of_ae_eq->NO,Iio_mem_nhds->NP,Fin.zero_eta->NQ,ContDiffBump->NR,Classical.not_not->NS,sq_lt_sq₀->NT,norm_sum_le->NU,lt_mem_nhds->NV,le_max_left->NW,le_antisymm->NX,isClosed_le->NY,div_le_self->NZ,add_one_mul->Oa,Set.prod_inter_prod->Ob,Set.countable_empty->Oc,Metric.sphere->Od,MeasureTheory.Measure.restrict_restrict->Oe,Inner.inner->Of,AddSubgroup->Og
section z4
structure zU {S:Type} [Ad S] (B:AZ 2 S) where
 U:S→ Set S
 f₀:S→ S->ℂ
 f₁:S→ S->ℂ
 a:S→ S→ S->ℂ
 hU:∀ i,Av (U i)∧i∈U i∧U i⊆(B i).source
 hnonvan:∀ i s,s∈U i→ f₀ i s≠0∨f₁ i s≠0
 hhol₀:∀ i s,s∈U i→ Aa ℂ (λz=>f₀ i ((B i).symm z)) (B i s)
 hhol₁:∀ i s,s∈U i→ Aa ℂ (λz=>f₁ i ((B i).symm z)) (B i s)
 ha_ne:∀ i k s,s∈U i∩U k→ a i k s≠0
 ha_hol:∀ i k s,s∈U i∩U k→ Aa ℂ (λz=>a i k ((B i).symm z)) (B i s)
 htrans₀:∀ i k s,s∈U i∩U k→ f₀ k s=a i k s*f₀ i s
 htrans₁:∀ i k s,s∈U i∩U k→ f₁ k s=a i k s*f₁ i s
def zU.z0 {S:Type} [Ad S] {B:AZ 2 S} (h:zU B):Prop:=
 ∀ s₁ s₂,h.f₀ s₁ s₁*h.f₁ s₂ s₂=h.f₁ s₁ s₁*h.f₀ s₂ s₂
def zT {E:Type} [Ad E] (C:E→ Ai E ℂ):Prop:=
 (∀ x,x∈(C x).source)∧∀ i j x,x∈(C i).source→ x∈(C j).source→
  Aa ℂ (λz=>C j ((C i).symm z)) (C i x)
def zV {E:Type} [Ad E] (C:E→ Ai E ℂ)
 (w:E->ℂ->ℂ):Prop:=
 (∀ i,Ac ℂ (w i) (C i).target)∧
 ∀ i j x,x∈(C i).source→ x∈(C j).source→
  w i (C i x)=w j (C j x)*deriv (λz=>C j ((C i).symm z)) (C i x)
def zS {E:Type} [Ad E] (C:E→ Ai E ℂ)
 (u:E->ℂ):Prop:=∀ i,B3 ℝ ∞ (λz=>u ((C i).symm z)) (C i).target
noncomputable def zX (g:ℂ->ℂ) (z:ℂ):ℂ:=
 (fderiv ℝ g z 1+Aq*fderiv ℝ g z Aq)/2
def zW {E:Type} [Ad E] (C:E→ Ai E ℂ)
 (a:E->ℂ->ℂ):Prop:=
 (∀ i,B3 ℝ ∞ (a i) (C i).target)∧
 ∀ i j x,x∈(C i).source→ x∈(C j).source→
  a i (C i x)=a j (C j x)*conj (deriv (λz=>C j ((C i).symm z)) (C i x))
def zY {X S:Type} [Ad X] [Ad S]
 (A:AZ 3 X) (B:AZ 2 S) (f:X→ S):Set S:=
 {s:S | ∃ x,f x=s∧
  ¬ Function.Surjective (fderiv ℂ (λz=>B s (f ((A x).symm z))) (A x x))}
def zZ {X S:Type} [Ad X] [Ad S]
 (A:AZ 3 X) (B:AZ 2 S) (f:X→ S) (V:Set S) (w₁ w₂:S->ℂ)
 (P:S->ℂ→ X):Prop:=
 (∀ s∈V,0<(w₂ s/w₁ s).im)∧
 (∀ s∈V,Aa ℂ (λz=>w₁ ((B s).symm z)) (B s s))∧
 (∀ s∈V,Aa ℂ (λz=>w₂ ((B s).symm z)) (B s s))∧
 (∀ s∈V,∀ t,f (P s t)=s)∧
 (∀ s∈V,∀ x,f x=s->∃ t,P s t=x)∧
 (∀ s∈V,∀ t t',P s t=P s t'↔∃ m n:ℤ,t-t'=m*w₁ s+n*w₂ s)∧
 (∀ s∈V,∀ t,Aj (λq:S× ℂ=>P q.1 q.2) (s,t))∧
 (∀ s∈V,∀ t i,P s t∈(A i).source→
  Aa ℂ (λq:Af 2× ℂ=>A i (P ((B s).symm q.1) q.2)) (B s s,t))∧
 (∀ s∈V,∀ t,∃ T:X->ℂ,T (P s t)=t∧∀ᶠ x in 𝓝 (P s t),P (f x) (T x)=x∧
  ∀ i,x∈(A i).source→ Aa ℂ (λz=>T ((A i).symm z)) (A i x))
def z2 (τ z:ℂ):Prop:=∃ m n:ℤ,z=m+n*τ
end z4
section
open Set Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate
namespace MP0
lemma h5 {V E:Type*} [Am V] [A6 ℂ V] [Am E]
 [A6 ℂ E] {f:V→ E} {p:V} {ε M:ℝ} (hε:0<ε)
 (hf:Ac ℂ f (Ah p (2*ε))) (hM:∀ q∈Ah p (2*ε),‖f q‖≤ M) :
 MT (Real.nnabs ((2*M+1)/ε)) f (Ah p ε):=by
 have hL:0≤ M:=(A2 _).trans (hM p (An (by linarith)));refine (Bk p ε).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℂ) (λx hx=>?_) λx hx=>?_
 ·exact hf.differentiableAt (Ag.mem_nhds (Ar (by linarith) hx))
 have h8:Ah x ε⊆Ah p (2*ε):=ball_subset_ball' (by rw[Ci] at hx;linarith);rw[← NNReal.coe_le_coe,coe_nnnorm,Real.coe_nnabs,EU (by positivity)];refine De (hf.mono h8) (λy hy=>?_) hε;rw[Bo,Ay];linarith[By (f y) (f x),hM y (h8 hy),hM x (h8 (An hε))]
lemma h4 {m:ℕ} {E:Type*} [Am E] [A6 ℂ E]
 {U:Set (Af m)} (hU:Av U) {F:Af m->ℝ→ E}
 (hb:AO (λq:Af m× ℝ=>F q.1 q.2) (U×ˢ univ))
 (h7:∀ θ,Ac ℂ (λp=>F p θ) U) (a b:ℝ) :
 Ac ℂ (λp=>∫ θ in a..b,F p θ) U:=by
 intro p hp;obtain ⟨δ,hδ,hc⟩:=CI.mp hU p hp;have hε:0<δ/4:=by positivity
 have h8:Al p (2*(δ/4))⊆U:=(Cj (by linarith)).trans hc;obtain ⟨M,hM⟩:=((isCompact_closedBall p (2*(δ/4))).prod
  (Nb (a:=a) (b:=b))).exists_bound_of_continuousOn
  (hb.mono (prod_mono h8 (subset_univ _)));have ha:∀ q∈U,A0 (F q):=λq hq=>Mr.mp
  (hb.comp (f:=λθ:ℝ=>(q,θ)) (by fun_prop) λθ _=>⟨hq,Dn _⟩);have ht:U∈𝓝 p:=hU.mem_nhds hp;have hk:∀ θ,AF (λq=>F q θ) (fderiv ℂ (λq=>F q θ) p) p:=
  λθ=>((h7 θ).differentiableAt ht).hasFDerivAt;have hi:∀ v:Af m,Gm λθ=>fderiv ℂ (λq=>F q θ) p v:=by
  intro v;have ho:BM (λn:ℕ=>p+((n:ℂ))⁻¹•v) EY (𝓝 p):=by
   have h0:BM (λn:ℕ=>((n:ℂ))⁻¹) EY (𝓝 0):=Gu;simpa using D8.add (h0.smul_const v)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (ho.eventually ht);refine stronglyMeasurable_of_tendsto EY
   (f:=λ(n:ℕ) θ=>((n+N:ℕ):ℂ)•(F (p+(((n+N:ℕ):ℂ))⁻¹•v) θ-F p θ))
   (λn=>?_) (ML.mpr λθ=>(hk θ).lim v ?_)
  ·exact (((ha _ (hN _ (MS _ _))).sub (ha p hp)).const_smul
    (((n+N:ℕ):ℂ))).stronglyMeasurable
  ·simp only[Du];exact Ew.comp (No N)
 have hl:Gm λθ=>fderiv ℂ (λq=>F q θ) p:=by
  have:(λθ=>fderiv ℂ (λq=>F q θ) p)=λθ=>∑ i:Fin m,
   (CK (R:=ℂ) (φ:=λ_:Fin m=>ℂ) i).smulRight
    (fderiv ℂ (λq=>F q θ) p (G6 i 1)):=by
   funext θ;refine DF λv=>?_;conv_lhs=>rw[← Lc v]
   simp only[NC,Mz,FW,
    GC];refine AJ rfl λi _=>?_;rw[← BW,← Nj,AH,Cv]
  rw[this];refine Finset.stronglyMeasurable_fun_sum _ λi _=>?_;exact ((GB ℂ (Af m) E
   (CK (R:=ℂ) (φ:=λ_:Fin m=>ℂ) i)).continuous).comp_stronglyMeasurable
   (hi _)
 have key:=DV
  (𝕜:=ℂ) (μ:=MeasureTheory.volume) (F:=F) (F':=λθ=>fderiv ℂ (λq=>F q θ) p) (x₀:=p)
  (a:=a) (b:=b) (bound:=λ_=>(2*M+1)/(δ/4)) (Aw p hε)
  (C2 ht λq hq=>(ha q hq).aestronglyMeasurable)
  ((ha p hp).intervalIntegrable _ _) hl.aestronglyMeasurable
  (Bc λθ hθ=>h5 hε
   ((h7 θ).mono (At.trans h8)) λq hq=>
   hM (q,θ) ⟨At hq,Fw hθ⟩) (by simp)
  (Bc λθ _=>hk θ);exact key.2.differentiableAt.differentiableWithinAt
lemma h6 {m:ℕ} {E:Type*} [Am E]
 [A6 ℂ E] [CN E] {U:Set (Af m)} {f:Af m→ E}
 (hU:Av U) (hf:Ac ℂ f U):Ac ℂ (fderiv ℂ f) U:=by
 have hv:∀ v:Af m,Ac ℂ (λz=>fderiv ℂ f z v) U:=by
  intro v p hp;obtain ⟨δ,hδ,hc⟩:=CI.mp hU p hp;set r:ℝ:=δ/2/(‖v‖+1) with hr;have hQ:0<‖v‖+1:=by positivity
  have hm:0< r:=by positivity
  have h9:∀ z∈Ah p (δ/2),∀ ζ∈Al (0:ℂ) r,z+ζ•v∈U:=by
   intro z hz ζ hζ;refine hc ?_;rw[Ci,Ay] at hz ⊢;rw[BB] at hζ;have h1:‖ζ•v‖≤δ/2:=by
    rw[IH]
    calc ‖ζ‖*‖v‖≤ r*(‖v‖+1):=by gcongr;linarith
     _=δ/2:=by rw[hr];field_simp
   calc ‖z+ζ•v-p‖=‖(z-p)+ζ•v‖:=by congr 1;abel
    _<δ:=by linarith[BC (z-p) (ζ•v)]
  have hA:∀ θ,AV 0 r θ∈Al (0:ℂ) r:=
   λθ=>Ms (circleMap_mem_sphere _ hm.le θ);have hB:∀ θ,AV 0 r θ≠0:=λθ=>circleMap_ne_center hm.ne';have hs:=h4 Ag (U:=Ah p (δ/2))
   (F:=λz θ=>(AV 0 r θ)⁻¹•f (z+AV 0 r θ•v)) (by
    refine ContinuousOn.smul (L9
     ((Eh 0 r).comp Be).continuousOn λq _=>hB _) ?_;exact hf.continuousOn.comp (f:=λq:Af m× ℝ=>q.1+AV 0 r q.2•v)
     (BF.add (((Eh 0 r).comp Be).smul
      Ap)).continuousOn λq hq=>h9 _ hq.1 _ (hA _))
   (λθ=>((hf.comp (f:=λz=>z+AV 0 r θ•v) (by fun_prop)
    λz hz=>h9 z hz _ (hA θ)).const_smul _)) 0 (2*Real.pi)
  have hG:∀ z∈Ah p (δ/2),fderiv ℂ f z v =
   ((2*Real.pi:ℝ):ℂ)⁻¹•∫ θ in (0:ℝ)..2*Real.pi,
    (AV 0 r θ)⁻¹•f (z+AV 0 r θ•v):=by
   intro z hz;have hd:AT (f∘ λζ:ℂ=>z+ζ•v) (fderiv ℂ f z v) 0:=by
    have hK:z+(0:ℂ)•v∈U:=h9 z hz 0 (Cl hm.le);have h1:=(hf.differentiableAt (hU.mem_nhds hK)).hasFDerivAt;have h2:AT (λζ:ℂ=>z+ζ•v) v 0:=by
     simpa using ((Cr (0:ℂ)).smul_const v).const_add z
    have h3:=h1.comp_hasDerivAt (0:ℂ) h2;rwa [IG,CP] at h3
   have hO:Av ((λζ:ℂ=>z+ζ•v) ⁻¹' U):=hU.preimage (by fun_prop);have hn:=Complex.cderiv_eq_deriv (z:=0) hO
    (hf.comp (f:=λζ:ℂ=>z+ζ•v) (by fun_prop) λζ hζ=>hζ) hm (h9 z hz);rw[← hd.deriv];refine hn.symm.trans ?_;rw[Complex.cderiv,Ik];have hI:∀ θ:ℝ,deriv (AV 0 r) θ•((AV 0 r θ-0)^2)⁻¹•
    (f∘ λζ:ℂ=>z+ζ•v) (AV 0 r θ) =
    Aq•((AV 0 r θ)⁻¹•f (z+AV 0 r θ•v)):=by
    intro θ;rw[GQ,FG,FG,CF];congr 1;have h0:=hB θ;rw[GX,NB,Ct (AV 0 r θ),Bw,Fl h0]
   simp only[hI];rw[intervalIntegral.integral_smul,FG];congr 1;push_cast;field_simp
  exact ((hs.const_smul _).congr hG).differentiableAt (Aw p (by positivity))
   |>.differentiableWithinAt
 have:∀ z,fderiv ℂ f z=∑ i:Fin m,
  (CK (R:=ℂ) (φ:=λ_:Fin m=>ℂ) i).smulRight
   (fderiv ℂ f z (G6 i 1)):=by
  intro z;refine DF λv=>?_;conv_lhs=>rw[← Lc v]
  simp only[NC,Mz,FW,
   GC];refine AJ rfl λi _=>?_;rw[← BW,← Nj,AH,Cv]
 rw[show fderiv ℂ f=_ from funext this];refine IE λi _=>?_;exact (GB ℂ (Af m) E
  (CK (R:=ℂ) (φ:=λ_:Fin m=>ℂ) i)).differentiable.comp_differentiableOn (hv _)
lemma zA {m:ℕ} {E:Type*} [Am E]
 [A6 ℂ E] [CN E] {U:Set (Af m)} {f:Af m→ E}
 (hU:Av U) (hf:Ac ℂ f U):B3 ℂ ∞ f U:=by
 rw[contDiffOn_infty];intro k;induction k generalizing E with
 | zero=>exact contDiffOn_zero.mpr hf.continuousOn
 | succ k ih=>
   push_cast
   exact (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr ⟨hf,by simp,ih (h6 hU hf)⟩
abbrev zC {n:ℕ} {M:Type} [Ad M]
 (A:AZ n M) (h9:∀ x,x∈(A x).source):Gt (Af n) M where
 atlas:=Set.range A
 chartAt:=A
 mem_chart_source:=h9
 chart_mem_atlas x:=⟨x,rfl⟩
lemma zB {n r:ℕ} {M:Type} [Ad M]
 (A:AZ n M) (Z:M→ Af (r+1)) (hP:Ae A Z) :
 let _:=zC A hP.1
 Ip 𝓘(ℝ,Af n) ∞ M:=by
 let _:=zC A hP.1;refine ES 𝓘(ℝ,Af n) ∞ M λe e' he hJ=>?_;rcases he with ⟨i,rfl⟩;rcases hJ with ⟨j,rfl⟩;have hj:Av ((A i).symm ≫ₕ A j).source:=((A i).symm ≫ₕ A j).open_source;have h7:Ac ℂ (λz=>A j ((A i).symm z)) ((A i).symm ≫ₕ A j).source:=by
  intro z hz;have h1:z∈(A i).target:=hz.1;have h2:(A i).symm z∈(A j).source:=hz.2;have hu:(A i).symm z∈(A i).source:=(A i).map_target h1;have hw:=hP.2.1 i j ((A i).symm z) hu h2;rw[(A i).right_inv h1] at hw;exact hw.differentiableWithinAt
 have hD:=(zA hj h7).restrict_scalars ℝ;simpa[I1,GD,Function.comp_def] using hD
end MP0
end
export MP0 (zA zB zC)
section
open Set Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate
namespace MPP
lemma hj {U:Set ℂ} (hs:Gn U) (ho:Av U) {g:ℂ->ℂ}
 (hg:Ac ℂ g U) (h0:∀ w∈U,g w≠0) :
 ∃ l:ℂ->ℂ,Ac ℂ l U∧∀ w∈U,Ao (l w)=g w:=by
 obtain ⟨l,K6,hl⟩:=Complex.exists_continuousOn_eqOn_exp_comp hs ho hg.continuousOn
  (by rintro ⟨w,hw,h⟩;exact h0 w hw h);have HA:∀ w∈U,Ao (l w)=g w:=λw hw=>hl hw;refine ⟨l,λw hw=>?_,HA⟩;have hc:Aj l w:=K6.continuousAt (ho.mem_nhds hw);have HY:∀ᶠ y in 𝓝 w,l y=l w+BK (g y/g w):=by
  filter_upwards[ho.mem_nhds hw,FP.mp hc Real.pi Real.pi_pos] with y hy hd;rw[Ay] at hd;have h1:=(DU (l y-l w)).trans_lt hd;rw[← HA y hy,← HA w hw,← Complex.exp_sub,
   Complex.log_exp (by linarith[(abs_lt.mp h1).1]) (abs_lt.mp h1).2.le];ring
 have hd:Aa ℂ (λy=>l w+BK (g y/g w)) w:=by
  refine (Ak _).add (Lq
   ((hg.differentiableAt (ho.mem_nhds hw)).div_const _) ?_);rw[Ff (h0 w hw)];exact Complex.one_mem_slitPlane
 exact (hd.congr_of_eventuallyEq HY).differentiableWithinAt
lemma hD {U:Set ℂ} (hs:Gn U) (ho:Av U) {F:ℂ->ℂ}
 (hF:Ac ℂ F U) (h0:∀ w∈U,F w≠0) (h1:∀ w∈U,F w≠1) :
 ∃ g:ℂ->ℂ,Ac ℂ g U∧∀ w∈U,DS (g w)^2=F w∧
  Real.exp |(g w).re| ≤2*(‖F w‖+1):=by
 obtain ⟨p,hp,HP⟩:=hj hs ho hF h0;obtain ⟨q,hq,HZ⟩:=hj hs ho (hF.sub_const 1) λw hw=>sub_ne_zero.mpr (h1 w hw);set a:ℂ->ℂ:=λw=>Ao (p w/2);set b:ℂ->ℂ:=λw=>Ao (q w/2);have ha:∀ w∈U,a w^2=F w:=λw hw=>by
  rw[← FS,← HP w hw];congr 1;push_cast;ring
 have hb:∀ w∈U,b w^2=F w-1:=λw hw=>by
  rw[← FS,← HZ w hw];congr 1;push_cast;ring
 have HF:∀ w∈U,(a w+b w)*(a w-b w)=1:=λw hw=>by
  linear_combination ha w hw-hb w hw
 obtain ⟨g,hg,HQ⟩:=hj hs ho ((hp.div_const 2).cexp.add (hq.div_const 2).cexp)
  λw hw=>left_ne_zero_of_mul_eq_one (HF w hw);have H5:∀ w∈U,Ao (g w)=a w+b w:=HQ;have Hb:∀ w∈U,Ao (-g w)=a w-b w:=λw hw=>by
  rw[Complex.exp_neg,H5 w hw];exact Ic (HF w hw)
 refine ⟨g,hg,λw hw=>⟨?_,?_⟩⟩
 ·rw[DS,H5 w hw,Hb w hw,← ha w hw];ring
 ·have h2:‖a w‖^2=‖F w‖:=by rw[← E3,ha w hw]
  have h3:‖b w‖^2≤‖F w‖+1:=by
   rw[← E3,hb w hw];simpa using By (F w) 1
  have h4:‖a w‖+‖b w‖≤2*(‖F w‖+1):=by
   nlinarith[Ez (‖a w‖-1),Ez (‖b w‖-1),A2 (F w)]
  rcases abs_cases (g w).re with ⟨h,_⟩ | ⟨h,_⟩ <;> rw[h]
  ·rw[← Bx,H5 w hw];exact (BC _ _).trans h4
  ·rw[← Me,← Bx,Hb w hw];exact (By _ _).trans h4
lemma hS (c:ℂ):∃ p∈Ah c 3,∃ n:ℤ,DS p^2=n:=by
 set x:= |c.re|;have hx:0≤ x:=In _;have Hc:Real.cosh x^2+1≤ Real.cosh (x+1)^2:=by
  have h1:=Real.cosh_sq x;have h2:=Real.self_le_sinh_iff.mpr hx;have h3:=Real.self_le_sinh_iff.mpr (zero_le_one' ℝ);have h4:=Real.one_le_cosh x;have h5:=Real.one_le_cosh (1:ℝ);have h6:Real.cosh x+1*0≤ Real.cosh x*Real.cosh 1:=by nlinarith
  have h7:=Real.cosh_sq (1:ℝ);rw[Real.cosh_add];have h8:0≤ Real.sinh x:=hx.trans h2;have h9:0≤ Real.sinh x*Real.sinh 1:=C1 h8 (by linarith);nlinarith[C1 (C1 (by linarith:0≤ Real.cosh x) (by linarith:0≤ Real.cosh 1)) h9,
   C1 (Ez (Real.cosh x)) (Ez (Real.sinh 1)),
   CW (one_le_pow₀ h4:(1:ℝ)≤ Real.cosh x^2) (one_le_pow₀ h3:(1:ℝ)≤ Real.sinh 1^2)
    F3 (Ez _)]
 obtain ⟨t,ht,K5⟩:=intermediate_value_Icc (by linarith:x≤ x+1)
  ((Real.continuous_cosh.pow 2).continuousOn)
  (show ((⌈Real.cosh x^2⌉:ℤ):ℝ)∈_ from
   ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le.trans Hc⟩);obtain ⟨s,hs,K0⟩:∃ s:ℝ, |s-c.re| ≤1∧Real.cosh s=Real.cosh t:=by
  rcases abs_cases c.re with ⟨h,_⟩ | ⟨h,_⟩
  ·exact ⟨t,by rw[G1];constructor <;> linarith[ht.1,ht.2,show x=c.re from h],rfl⟩
  ·exact ⟨-t,by rw[G1];constructor <;> linarith[ht.1,ht.2,show x=-c.re from h],
    Real.cosh_neg t⟩
 set k:=round (c.im/Real.pi);have hk: |k*Real.pi-c.im| ≤ Real.pi/2:=by
  have h1:=abs_sub_round (c.im/Real.pi);have h2:k*Real.pi-c.im=-((c.im/Real.pi-k)*Real.pi):=by
   field_simp;ring
  rw[h2,abs_neg,NH,BU Real.pi_pos];nlinarith[Real.pi_pos]
 refine ⟨s+(k*Real.pi:ℝ)*Aq,?_,⌈Real.cosh x^2⌉,?_⟩
 ·rw[Ci,Ay];refine (DH _).trans_lt ?_;simp only[CL,CS,Cz,C3,DA,
   DB,Cf,Fr,Cq,BR,BG,
   Cv,D1,CF,CP,AW];linarith[Real.pi_lt_four]
 ·rw[Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,← Mc,
   ← Ma,Real.sin_int_mul_pi];have h1:Real.cos (k*Real.pi)^2=1:=by
   have:=Real.sin_sq_add_cos_sq (k*Real.pi);rw[Real.sin_int_mul_pi] at this;simpa using this
  have h2:Real.cosh s^2=((⌈Real.cosh x^2⌉:ℤ):ℝ):=by rw[K0];exact K5
  rw[← Complex.ofReal_cosh];have h3:(Real.cosh s*Real.cos (k*Real.pi))^2=((⌈Real.cosh x^2⌉:ℤ):ℝ):=by
   rw[FI,h1,h2,Cv]
  have h4:=A4 (λy:ℝ=>(y:ℂ)) h3;push_cast at h4 ⊢;simpa using h4
lemma hZ {h:ℂ->ℂ} {hi:ℂ} {R:ℝ} (hR:0< R) (hd:Ac ℂ h (Ah hi R))
 (HO:∀ c:ℂ,∃ p∈Ah c 3,p∉h '' Ah hi R):‖deriv h hi‖≤288/R:=by
 by_contra hcon;push Not at hcon;have HN:0< R/2:=by positivity
 have HM:Ac ℂ (deriv h) (Ah hi R):=hd.deriv Ag;have hV:Al hi (R/2)⊆Ah hi R:=Cj (by linarith);obtain ⟨p,hp,Hd⟩:=(isCompact_closedBall hi (R/2)).exists_isMaxOn
  ⟨hi,Cl HN.le⟩ (f:=λz=>‖deriv h z‖*(R/2-Dm z hi))
  ((HM.continuousOn.mono hV).norm.mul (by fun_prop));have h0:=Hd (Cl HN.le);simp only[dist_self,CF,GU] at h0;have h1:144<‖deriv h hi‖*(R/2):=by
  rw[FT hR] at hcon;linarith
 set m:=‖deriv h p‖ with hm;set δ:=(R/2-Dm p hi)/2 with hδ;have hW:144< m*(2*δ):=by rw[hδ];linarith[h1.trans_le h0]
 have K3:0≤ m:=A2 _;have Hk:0<δ:=by
  have h2:0≤δ:=by rw[hδ];linarith[Bo.mp hp]
  rcases h2.eq_or_lt with h | h
  ·rw[← h] at hW;norm_num at hW
  ·exact h
 have He:0< m:=by
  rcases K3.eq_or_lt with h | h
  ·rw[← h] at hW;norm_num at hW
  ·exact h
 have hA:Ah p δ⊆Al hi (R/2):=λz hz=>by
  rw[Bo];rw[Ci] at hz;linarith[FU z p hi]
 have K4:∀ z∈Ah p δ,‖deriv h z‖≤2*m:=λz hz=>by
  have h2:‖deriv h z‖*(R/2-Dm z hi)≤ m*(R/2-Dm p hi):=Hd (hA hz);have h3:δ≤ R/2-Dm z hi:=by
   rw[Ci] at hz;linarith[FU z p hi]
  have h4:m*(R/2-Dm p hi)=2*m*δ:=by rw[hδ];ring
  rw[h4] at h2;exact le_of_mul_le_mul_right ((D0 h3 (A2 _)).trans h2) Hk
 have Ht:∀ z∈Ah p δ,Dm (deriv h z) (deriv h p)≤3*m/δ*Dm z p:=λz hz=>
  Cc (HM.mono (hA.trans hV)) (λy hy=>by
   rw[Bo,Ay];linarith[By (deriv h y) (deriv h p),K4 y hy]) hz
 have hr:0<δ/6:=by positivity
 have Ha:Al p (δ/6)⊆Ah p δ:=Cj (by linarith);have H3:∀ z∈Ah p δ,Aa ℂ h z:=λz hz=>
  hd.differentiableAt (Ag.mem_nhds (hV (hA hz)));have HU:∀ z∈Al p (δ/6),
  ‖(h z-deriv h p*z)-(h p-deriv h p*p)‖≤ m/2*‖z-p‖:=λz hz=>by
  refine (Mq p (δ/6)).norm_image_sub_le_of_norm_deriv_le
   (f:=λz=>h z-deriv h p*z) (λy hy=>?_) (λy hy=>?_)
   (Cl hr.le) hz
  ·exact (H3 y (Ha hy)).sub (by fun_prop)
  ·have e:deriv (λz=>h z-deriv h p*z) y=deriv h y-deriv h p:=by
    have h5:=(H3 y (Ha hy)).hasDerivAt.sub ((Cr y).const_mul (deriv h p));rw[Cv] at h5;exact h5.deriv
   rw[e,← Ay];refine (Ht y (Ha hy)).trans ?_;rw[Bo] at hy
   calc 3*m/δ*Dm y p≤3*m/δ*(δ/6):=by gcongr
    _=m/2:=by field_simp;ring
 have Hq:∀ z∈Od p (δ/6),m*(δ/6)/2≤‖h z-h p‖:=λz hz=>by
  have h5:=HU z (Ms hz);rw[mem_sphere,Ay] at hz;have h6:‖deriv h p*(z-p)‖=m*(δ/6):=by rw[Bi,hz]
  have h7:=DX (deriv h p*(z-p)) (-((h z-deriv h p*z)-(h p-deriv h p*p)));have h8:deriv h p*(z-p)- -((h z-deriv h p*z)-(h p-deriv h p*p))=h z-h p:=by ring
  rw[h8,h6,Ge] at h7;rw[hz] at h5;linarith
 have K2:∃ᶠ z in 𝓝 p,h z≠h p:=by
  have h5:=(H3 p (An Hk)).hasDerivAt.eventually_ne (c:=h p) (AL.mp He);exact h5.frequently.filter_mono A5
 have Hp:=(((hd.mono (hA.trans hV)).mono Ha).diffContOnCl_ball E9).ball_subset_image_closedBall
  hr Hq K2;obtain ⟨q,hq,K9⟩:=HO (h p);refine K9 ?_;have h9:3≤ m*(δ/6)/2/2:=by linarith
 obtain ⟨y,hy,rfl⟩:=Hp (Ar h9 hq);exact ⟨y,hV (hA (Ha hy)),rfl⟩
theorem z1 {f:ℂ->ℂ} {R:ℝ} (hR:0< R)
 (hf:Ac ℂ f (Ah 0 R \ {0}))
 (HE:∀ z∈Ah 0 R \ {0},f z≠0∧f z≠1) :
 (∃ r,0< r∧r≤ R∧L6 ((λz=>‖f z‖) '' (Ah 0 r \ {0})))∨
 (∃ r,0< r∧r≤ R∧L6 ((λz=>‖(f z)⁻¹‖) '' (Ah 0 r \ {0}))):=by
 have hO:Av (Ah (0:ℂ) R \ {0}):=Ag.sdiff EA;by_cases hG:∃ ε > 0,∃ r > 0,r≤ R∧∀ z∈Ah (0:ℂ) r \ {0},ε≤‖f z-2‖
 ·obtain ⟨ε,hε,r,hr,Hm,hG⟩:=hG;have Ho:∀ z∈Ah (0:ℂ) r \ {0},f z-2≠0:=λz hz h=>by
   have:=hG z hz;rw[h,BH] at this;linarith
  set k:ℂ->ℂ:=λz=>(f z-2)⁻¹ with hk;have HS:Ac ℂ k (Ah 0 r \ {0}):=
   ((hf.mono (diff_subset_diff_left (Ar Hm))).sub_const 2).inv Ho;have hK:=B9 (Aw (0:ℂ) hr) HS
   ⟨ε⁻¹,by
    rintro _ ⟨z,hz,rfl⟩;simp only[Function.comp,hk,D2];exact EO hε (hG z hz)⟩
  set K:=Function.update k 0 (Ix (𝓝[≠] 0) k);have HI:Aj K 0:=(hK.differentiableAt (Aw _ hr)).continuousAt;have HG:∀ z∈Ah (0:ℂ) r \ {0},K z=(f z-2)⁻¹:=λz hz=>
   Function.update_of_ne hz.2 _ _;by_cases h0:K 0=0
  ·right;obtain ⟨δ,hδ,H8⟩:=IK.mp HI (1/4) (by norm_num);refine ⟨min δ r,Df hδ hr,(AM _ _).trans Hm,1,?_⟩;rintro _ ⟨z,hz,rfl⟩;have Hl:z∈Ah (0:ℂ) r \ {0}:=⟨Ar (AM _ _) hz.1,hz.2⟩
   have h1:=H8 (Ci.mp (Ar (Bg _ _) hz.1));rw[h0,GP,HG z Hl,D2] at h1;have h2:4<‖f z-2‖:=by
    have h3:=AL.mpr (Ho z Hl);rw[inv_lt_comm₀ h3 (by norm_num)] at h1;linarith
   have h3:1≤‖f z‖:=by
    have:=By (f z) 2;rw[show ‖(2:ℂ)‖=2 by simp] at this;linarith
   simp only[D2];exact DC h3
  ·left;obtain ⟨δ,hδ,H8⟩:=IK.mp HI (‖K 0‖/2) (by positivity);refine ⟨min δ r,Df hδ hr,(AM _ _).trans Hm,(‖K 0‖/2)⁻¹+2,?_⟩;rintro _ ⟨z,hz,rfl⟩;have Hl:z∈Ah (0:ℂ) r \ {0}:=⟨Ar (AM _ _) hz.1,hz.2⟩
   have h1:=H8 (Ci.mp (Ar (Bg _ _) hz.1));rw[Ay] at h1;have h2:‖K 0‖/2≤‖f z-2‖⁻¹:=by
    rw[← D2,← HG z Hl];have:=DX (K 0) (K z);rw[IT] at this;linarith
   have h3:‖f z-2‖≤(‖K 0‖/2)⁻¹:=
    (le_inv_comm₀ (by positivity) (AL.mpr (Ho z Hl))).mp h2;have h4:=BC (f z-2) 2;rw[E0,show ‖(2:ℂ)‖=2 by simp] at h4;simp only;linarith
 left;push Not at hG;have hπ:=Real.pi_pos;set X:ℝ:=288*(2*Real.pi) with hX;set M:ℝ:=Real.exp (2*Real.pi*324) with hM;set H:Set ℂ:={w | w.re< Real.log R} with hH;have Hu:Av H:=BL Ch Ap;have HW:EG ℝ H:=CZ _;have HD:Gn H:=by
  have:Mw H:=HW.contractibleSpace ⟨((Real.log R-1:ℝ):ℂ),by simp[hH]⟩;exact (inferInstance:F8 H)
 have H1:∀ w∈H,Ao w∈Ah (0:ℂ) R \ {0}:=λw hw=>by
  refine ⟨?_,Bm w⟩;rw[A1,Bx,← Real.exp_log hR];exact Real.exp_lt_exp.mpr hw
 obtain ⟨l,hl,HT⟩:=hj HD Hu (hf.comp Complex.differentiable_exp.differentiableOn H1)
  λw hw=>(HE _ (H1 w hw)).1;have Hz:(2*Real.pi*Aq:ℂ)≠0:=by simp[Real.pi_ne_zero]
 set F:ℂ->ℂ:=λw=>l w/(2*Real.pi*Aq) with Hf;have Hx:∀ w∈H,Ao (2*Real.pi*Aq*F w)=f (Ao w):=λw hw=>by
  rw[Hf];simp only;rw[Bs _ Hz];exact HT w hw
 have hQ:∀ w∈H,∀ n:ℤ,F w≠n:=λw hw n h=>by
  refine (HE _ (H1 w hw)).2 ?_;rw[← Hx w hw,h,Ct];exact Gr n
 have H9:∀ he:ℂ,he.re+X≤ Real.log R→‖f (Ao he)-2‖<1→
  ∀ w:ℂ,w.re=he.re->|w.im-he.im| ≤2*Real.pi→‖f (Ao w)‖≤ M:=by
  intro he HL Hi w Hy K8;have Hg:0< X:=by positivity
  have hu:he∈H:=by show he.re<_;linarith
  set n:=⌊(F he).re⌋;obtain ⟨g,hg,Hv⟩:=hD HD Hu ((hl.div_const (2*Real.pi*Aq)).sub_const (n:ℂ))
   (λw hw h=>hQ w hw n (AQ.mp h))
   (λw hw h=>hQ w hw (n+1) (by push_cast;linear_combination h));have him: |(F he).im| ≤1:=by
   have h1:‖f (Ao he)‖=Real.exp (-(2*Real.pi*(F he).im)):=by
    rw[← Hx he hu,Bx];congr 1;simp
   have h2:1<‖f (Ao he)‖:=by
    have:=DX (2:ℂ) (f (Ao he));rw[IT,show ‖(2:ℂ)‖=2 by simp] at this;linarith
   have h3:‖f (Ao he)‖< Real.exp 2:=by
    have:=BC (f (Ao he)-2) 2;rw[E0,show ‖(2:ℂ)‖=2 by simp] at this;linarith[Real.add_one_le_exp 2]
   rw[h1] at h2 h3;rw[Real.one_lt_exp_iff] at h2;rw[Real.exp_lt_exp] at h3;rw[G1];constructor <;> nlinarith[Real.pi_gt_three]
  have hF0:‖F he-n‖≤2:=by
   refine (DH _).trans ?_;have h1: |(F he-n).re| ≤1:=by
    simp only[CL,Gb];rw[G1];constructor <;> linarith[Int.floor_le (F he).re,Int.lt_floor_add_one (F he).re]
   have h2:(F he-n).im=(F he).im:=by simp
   rw[h2];linarith
  have Ka:Real.exp |(g he).re| ≤6:=(Hv he hu).2.trans (by linarith[show ‖F he-n‖≤2 from hF0]);have Hr:∀ y∈{y:ℂ | y.re=he.re},‖deriv g y‖≤1/(2*Real.pi):=by
   intro y hy;have Kb:y.re=he.re:=hy;have HB:Ah y X⊆H:=λv hv=>by
    have h1:=(DT (v-y)).trans_lt (by rwa [← Ay]);have h2:=(abs_lt.mp h1).2;rw[CL] at h2;show v.re<_;linarith
   refine (hZ Hg (hg.mono HB) λc=>?_).trans_eq (by rw[hX];field_simp);obtain ⟨p,hp,m,HR⟩:=hS c;refine ⟨p,hp,?_⟩;rintro ⟨v,hv,rfl⟩;have h1:=(Hv v (HB hv)).1;rw[HR] at h1;exact hQ v (HB hv) (m+n) (by push_cast;linear_combination -h1)
  have HJ:w∈H:=by show w.re<_;rw[Hy];exact hu
  have K7:‖g w-g he‖≤1:=by
   have Hj:EG ℝ {y:ℂ | y.re=he.re}:=convex_hyperplane Complex.reLm.isLinear he.re;have h1:=Hj.norm_image_sub_le_of_norm_deriv_le (λy hy=>
    hg.differentiableAt (Hu.mem_nhds (show y.re<_ by rw[show y.re=he.re from hy];exact hu)))
    Hr (show he∈_ from rfl) (show w∈_ from Hy);have h2:‖w-he‖≤2*Real.pi:=by
    refine (DH _).trans ?_;simp only[CL,Fr,Hy,Cd,abs_zero,D1];exact K8
   calc _≤1/(2*Real.pi)*‖w-he‖:=h1
    _≤1/(2*Real.pi)*(2*Real.pi):=by gcongr
    _=1:=by field_simp
  have HX:Real.exp |(g w).re| ≤18:=by
   have h1: |(g w).re| ≤ |(g he).re| +1:=by
    have h2:=(DT (g w-g he)).trans K7;rw[CL] at h2;linarith[abs_sub_abs_le_abs_sub (g w).re (g he).re]
   calc Real.exp |(g w).re| ≤ Real.exp (|(g he).re| +1):=Real.exp_le_exp.mpr h1
    _=Real.exp |(g he).re| *Real.exp 1:=Real.exp_add _ _
    _≤6*3:=by gcongr;linarith[Real.exp_one_lt_d9]
    _=18:=by norm_num
  have HC:‖DS (g w)‖≤18:=by
   rw[DS,Db,show ‖(2:ℂ)‖=2 by simp];have h1:=BC (Ao (g w)) (Ao (-g w));rw[Bx,Bx,Me] at h1;have h2:=Real.exp_le_exp.mpr (Ef (g w).re);have h3:=Real.exp_le_exp.mpr (neg_le_abs (g w).re);linarith
  have K1:‖F w-n‖≤324:=by
   have h1:DS (g w)^2=F w-n:=(Hv w HJ).1;rw[← h1,E3];nlinarith[A2 (DS (g w))]
  rw[← Hx w HJ,Bx,hM];refine Real.exp_le_exp.mpr ?_;have h1:(F w-n).im=(F w).im:=by simp
  have h2:=(DU (F w-n)).trans K1;rw[h1] at h2;have h3:(2*Real.pi*Aq*F w).re=-(2*Real.pi*(F w).im):=by simp
  rw[h3];nlinarith[(G1.mp h2).1]
 have hL:∀ hi z:ℂ,hi≠0→‖hi‖≤ R*Real.exp (-X)→‖f hi-2‖<1→‖z‖=‖hi‖→‖f z‖≤ M:=by
  intro hi z hP H4 Hi hz;have Hw:z≠0:=M1.mp (by rw[hz];exact M1.mpr hP);have h1:=H9 (BK hi) (by
   rw[CR];have:=Real.log_le_log (AL.mpr hP) H4;rw[Real.log_mul hR.ne' (Real.exp_pos _).ne',Real.log_exp] at this;linarith)
   (by rwa [Ba hP]) (BK z) (by rw[CR,CR,hz]) (by
    have:=G1.mp (Lr z);have:=G1.mp (Lr hi);rw[Nr,Nr,G1];constructor <;> linarith)
  rwa [Ba Hw] at h1
 set ρ:=R*Real.exp (-X) with hρ;have Hs:0<ρ:=by positivity
 have H6:ρ≤ R:=by
  rw[hρ];exact Fk hR.le (Real.exp_le_one_iff.mpr (by rw[hX];linarith))
 obtain ⟨hB,hT,H7⟩:=hG 1 Dj ρ Hs H6;have hn:‖hB‖<ρ:=by simpa using hT.1
 have H2:0<‖hB‖:=AL.mpr hT.2;refine ⟨‖hB‖,H2,(hn.le).trans H6,M,?_⟩;rintro _ ⟨z,hz,rfl⟩;have Hn:‖z‖<‖hB‖:=by simpa using hz.1
 have Hw:0<‖z‖:=AL.mpr hz.2;obtain ⟨hJ,hN,H0⟩:=hG 1 Dj ‖z‖ Hw (Hn.le.trans (hn.le.trans H6));have hI:‖hJ‖<‖z‖:=by simpa using hN.1
 set A:Set ℂ:={w | ‖hJ‖<‖w‖∧‖w‖<‖hB‖}
 have HV:Av A:=(BL Ap B4).inter
  (BL B4 Ap);have HK:DO A⊆{w | ‖hJ‖≤‖w‖∧‖w‖≤‖hB‖}:=
  GS (λw hw=>⟨hw.1.le,hw.2.le⟩) ((NY Ap B4).inter
   (NY B4 Ap));have hY:DO A⊆Ah (0:ℂ) R \ {0}:=λw hw=>by
  have:=HK hw;refine ⟨by rw[A1];linarith[this.2],λh=>?_⟩;rw[N1.mp h,GU,BH] at this;linarith[AL.mpr hN.2,this.1]
 refine Complex.norm_le_of_forall_mem_frontier_norm_le (U:=A)
  ((isBounded_ball (x:=(0:ℂ)) (r:=R)).subset λw hw=>(hY (CB hw)).1)
  (hf.mono hY).diffContOnCl (λw hw=>?_) (CB ⟨hI,Hn⟩);have h1:=HK hw.1;have h2:¬ (‖hJ‖<‖w‖∧‖w‖<‖hB‖):=λh=>hw.2 (HV.interior_eq.symm ▸ h);rcases h1.1.eq_or_lt with h3 | h3
 ·exact hL hJ w hN.2 ((hI.trans (Hn.trans hn)).le) H0 h3.symm
 ·exact hL hB w hT.2 hn.le H7 (NX h1.2 (IS.mp λh=>h2 ⟨h3,h⟩))
end MPP
end
export MPP (z1)
section
open scoped Topology Manifold Real ComplexConjugate ContDiff
open Set Filter Metric MeasureTheory Complex
namespace MA
section MultivariableHolomorphic
private lemma he {m:ℕ} {c z:Af m} {R:ℝ} (hR:0< R) :
 z∈Ah c R↔∀ i,z i∈Ah (c i) R:=by
 simp only[Ci,Ih hR]
private lemma h8 {m:ℕ} {c z:Af m} {R:ℝ} (hR:0≤ R) :
 z∈Al c R↔∀ i,z i∈Al (c i) R:=by
 simp only[Bo,dist_pi_le_iff hR]
lemma hB:∀ {m:ℕ} {E:Type*} [Am E] [A6 ℂ E]
 [CN E] {U:Set (Af m)} {f:Af m→ E} {c:Af m} {r:ℝ}
 (_hr:0< r) (_hU:Av U) (_hcl:Al c r⊆U) (_hf:Ac ℂ f U)
 {z:Af m} (_hz:z∈Ah c r),
 f z=∫ θ in Set.univ.pi (λ_:Fin m=>Set.Icc (0:ℝ) (2*Real.pi)),
  ((∏ i:Fin m,(c i+(r:ℂ)*Ao (I*(θ i:ℂ))-z i)⁻¹)*
   ((2*Real.pi:ℂ)⁻¹^m*∏ i:Fin m,((r:ℂ)*Ao (I*(θ i:ℂ)))))•
  f (λi=>c i+(r:ℂ)*Ao (I*(θ i:ℂ)))
 | 0,E,_,_,_,U,f,c,r,hr,hU,K1,hf,z,hz=>by
   have Ka:Set.univ.pi (λ_:Fin 0=>Set.Icc (0:ℝ) (2*Real.pi))=Set.univ:=by
    ext θ;simp
   have Ky:∀ θ:Fin 0->ℝ,
    (λi:Fin 0=>c i+(r:ℂ)*Ao (I*(θ i:ℂ)))=z:=by
    intro θ;ext i;exact Fin.elim0 i
   simp only[Ka,Finset.univ_eq_empty,Finset.prod_empty,pow_zero,Cv,E1,
    Ky,Measure.restrict_univ,integral_const];have hv:(volume:LS (Fin 0->ℝ)).real Set.univ=1:=by
    rw[Measure.real,show (volume:LS (Fin 0->ℝ))=NN (λ_=>volume) from rfl,
     Measure.pi_empty_univ,ENNReal.toReal_one]
   rw[hv,E1]
 | m+1,E,_,_,_,U,f,c,r,hr,hU,K1,hf,z,hz=>by
   set H5:Set ℝ:=Set.Icc (0:ℝ) (2*Real.pi);set HN:Set (Fin m->ℝ):=Set.univ.pi (λ_:Fin m=>H5);set K4:Set (Fin (m+1)->ℝ):=Set.univ.pi (λ_:Fin (m+1)=>H5);set μ1:LS ℝ:=volume.restrict H5;set μm:LS (Fin m->ℝ):=volume.restrict HN;set μS:LS (Fin (m+1)->ℝ):=volume.restrict K4;have HG:μm=NN (λ_:Fin m=>μ1):=by
    exact Measure.restrict_pi_pi (μ:=λ_:Fin m=>(volume:LS ℝ))
     (s:=λ_=>H5)
   have HF:μS=NN (λ_:Fin (m+1)=>μ1):=by
    exact Measure.restrict_pi_pi (μ:=λ_:Fin (m+1)=>(volume:LS ℝ))
     (s:=λ_=>H5)
   have:Fy μ1:=⟨by rw[N6];exact C0.measure_lt_top⟩
   have:Fy μm:=⟨by rw[N6];exact (Mo λ_=>C0).measure_lt_top⟩
   let mp:=(MeasureTheory.measurePreserving_piFinSuccAbove
    (λ_:Fin (m+1)=>μ1) 0).symm;let e:=(MeasurableEquiv.piFinSuccAbove (λ_:Fin (m+1)=>ℝ) 0).symm;let G:(Fin (m+1)->ℝ)→ E:=λθ=>
    ((∏ i:Fin (m+1),(c i+(r:ℂ)*Ao (I*(θ i:ℂ))-z i)⁻¹)*
     ((2*Real.pi:ℂ)⁻¹^(m+1)*
      ∏ i:Fin (m+1),((r:ℂ)*Ao (I*(θ i:ℂ)))))•
    f (λi=>c i+(r:ℂ)*Ao (I*(θ i:ℂ)));change f z=∫ θ,G θ ∂μS;rw[HF,← mp.integral_comp' (g:=G)];have Hx:NN (λ_:Fin m=>μ1)=μm:=HG.symm;rw[Hx];have HP:∀ (t:ℝ) (i:Fin (m+1)),
    c i+(r:ℂ)*Ao (I*(t:ℂ))-z i≠0:=by
    intro t i Hy;have h1:‖c i+(r:ℂ)*Ao (I*(t:ℂ))-c i‖=r:=by
     simp[AU,Real.norm_of_nonneg hr.le,Ct I,
      CV]
    have h2:‖z i-c i‖< r:=by
     simpa[Ci,Ay] using (he hr).mp hz i
    rw[AQ.mp Hy] at h1;linarith
   have Hu:AO (λp:ℝ×(Fin m->ℝ)=>G (e p)) (H5×ˢ HN):=by
    have HE:A0 e:=by
     refine FV λi=>?_;refine FJ ?_ ?_ i
     ·have:(λp:ℝ×(Fin m->ℝ)=>e p 0)=EE:=funext λp=>by simp[e]
      rw[this];exact BF
     ·intro j;have:(λp:ℝ×(Fin m->ℝ)=>e p j.succ)=λp=>p.2 j:=funext λp=>by simp[e]
      rw[this];exact (DZ j).comp Be
    have HL:AO f (Al c r):=(hf.mono K1).continuousOn;have Ht:A0 (λθ:Fin (m+1)->ℝ=>
     λi=>c i+(r:ℂ)*Ao (I*(θ i:ℂ))):=by
     refine FV λi=>?_;fun_prop
    have HM:∀ θ:Fin (m+1)->ℝ,
     (λi=>c i+(r:ℂ)*Ao (I*(θ i:ℂ)))∈Al c r:=by
     intro θ;rw[h8 hr.le];intro i;simp[Bo,Ay,AU,Real.norm_of_nonneg hr.le,
      Ct I,CV]
    have HD:A0 G:=by
     refine Continuous.smul ?_ ?_
     ·refine Continuous.mul ?_ ?_
      ·refine Lh _ λi _=>Continuous.inv₀ ?_ λθ=>HP (θ i) i;fun_prop
      ·refine Ap.mul (Lh _ λi _=>?_);fun_prop
     ·exact (HL.comp_continuous Ht HM)
    exact (HD.comp HE).continuousOn
   have HJ:Bu (λp:ℝ×(Fin m->ℝ)=>G (e p)) (μ1.prod μm):=by
    have Kz:μ1.prod μm=(volume.prod volume).restrict (H5×ˢ HN):=by
     exact Io H5 HN
    rw[Kz];exact Hu.integrableOn_compact (C0.prod (Mo λ_=>C0))
   rw[MeasureTheory.integral_prod _ HJ];have HR:∀ t:ℝ,
    (∫ θ',G (e (t,θ')) ∂μm) =
     (((c 0+(r:ℂ)*Ao (I*(t:ℂ))-z 0)⁻¹*
      ((2*Real.pi:ℂ)⁻¹*((r:ℂ)*Ao (I*(t:ℂ))))))•
      f (Gq (c 0+(r:ℂ)*Ao (I*(t:ℂ))) (z∘ Gp)):=by
    intro t;set H3:ℂ:=c 0+(r:ℂ)*Ao (I*(t:ℂ));have Hv:H3∈Al (c 0) r:=by
     simp[H3,Bo,Ay,AU,Real.norm_of_nonneg hr.le,
      Ct I,CV]
    have Hp:∀ θ':Fin m->ℝ,
     (λi:Fin (m+1)=>c i+(r:ℂ)*Ao (I*((e (t,θ')) i:ℂ))) =
      Gq H3 (λj:Fin m=>c j.succ+(r:ℂ)*Ao (I*(θ' j:ℂ))):=by
     intro θ';ext i;refine FJ ?_ ?_ i
     ·simp[e,H3]
     ·intro j;simp[e]
    have Hl:∀ θ':Fin m->ℝ,
     G (e (t,θ')) =
      ((H3-z 0)⁻¹*((2*Real.pi:ℂ)⁻¹*((r:ℂ)*Ao (I*(t:ℂ)))))•
       (((∏ j:Fin m,(c j.succ+(r:ℂ)*Ao (I*(θ' j:ℂ))-z j.succ)⁻¹)*
        ((2*Real.pi:ℂ)⁻¹^m*
         ∏ j:Fin m,((r:ℂ)*Ao (I*(θ' j:ℂ)))))•
        f (Gq H3 (λj:Fin m=>c j.succ+(r:ℂ)*Ao (I*(θ' j:ℂ))))):=by
     intro θ';have Kv:e (t,θ') 0=t:=by simp[e]
     have Kw:∀ j:Fin m,e (t,θ') j.succ=θ' j:=λj=>by simp[e]
     simp only[G,Hp θ',Fin.prod_univ_succ,FH,FG,Kv,Kw];congr 1;dsimp only[H3];ring
    simp_rw[Hl];rw[integral_smul];congr 1;let ht:Af m→ Af (m+1):=λy=>Gq H3 y;have hZ:B5 ℂ ht:=by
     refine EP.mpr λi=>?_;refine FJ ?_ ?_ i
     ·simpa[ht] using Lw H3
     ·intro j;simpa[ht] using differentiable_apply j
    have Hs:Av (ht ⁻¹' U):=hU.preimage hZ.continuous;have HS:Al (c∘ Gp) r⊆ht ⁻¹' U:=by
     intro y hy;apply K1;rw[h8 hr.le];intro i;refine FJ ?_ ?_ i
     ·simpa[ht] using Hv
     ·intro j;simpa[ht] using (h8 hr.le).mp hy j
    have Hw:Ac ℂ (f∘ ht) (ht ⁻¹' U):=
     hf.comp hZ.differentiableOn (mapsTo_preimage _ _);have Hr:(z∘ Gp)∈Ah (c∘ Gp) r:=by
     rw[he hr];intro j;simpa using (he hr).mp hz j.succ
    exact (hB hr Hs HS Hw Hr).symm
   simp_rw[HR];let hJ:ℂ→ Af (m+1):=λw=>Gq w (z∘ Gp);have hS:B5 ℂ hJ:=by
    refine EP.mpr λi=>?_;refine FJ ?_ ?_ i
    ·simpa[hJ] using differentiable_id
    ·intro j;simpa[hJ] using Lw (z j.succ)
   have hM:Nh hJ (Al (c 0) r) U:=by
    intro w hw;apply K1;rw[h8 hr.le];intro i;refine FJ ?_ ?_ i
    ·simpa[hJ] using hw
    ·intro j;have:=(he hr).mp hz j.succ;exact At this
   have H6:=Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (R:=r) (c:=c 0) (w:=z 0) (f:=f∘ hJ) (s:=∅)
    Oc ((he hr).mp hz 0)
    ((hf.continuousOn.comp hS.continuous.continuousOn hM))
    (λw hw=>(hf (hJ w) (hM (At hw.1))).differentiableAt
     (hU.mem_nhds (hM (At hw.1))) |>.comp w (hS w));have HB:(f∘ hJ) (z 0)=f z:=by
    change f (Gq (z 0) (z∘ Gp))=f z;congr 1;exact Fin.cons_self_tail z
   rw[HB] at H6;rw[← H6];simp only[Ik,AV,GQ,Function.comp_apply,hJ];rw[Gv Real.two_pi_pos.le,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc,← integral_smul];refine AR measurableSet_Icc λt _=>?_;simp only[FG];have KB:(2*Real.pi:ℂ)≠0:=by simp[Real.pi_ne_zero]
   have hI:(I:ℂ)≠0:=I_ne_zero;have Hj:Ao ((t:ℂ)*I)=Ao (I*(t:ℂ)):=by ring_nf
   rw[Hj];congr 1;field_simp [KB,hI];ring
end MultivariableHolomorphic
section ManifoldSetup
end ManifoldSetup
abbrev E2:=Af 2
abbrev R1:=E2->(E2→L[ℝ] ℝ)
abbrev Cs {F:Type*} [Am F] [A6 ℝ F] (f:E2→ F) (z:E2):Prop:=
 Bf ℝ ∞ f z
noncomputable def bs:Module.Basis (Fin 4) ℝ E2:=
 .ofEquivFun
  { toFun z:=![(z 0).re,(z 0).im,(z 1).re,(z 1).im]
    invFun x:=![⟨x 0,x 1⟩,⟨x 2,x 3⟩]
    map_add' z w:=by ext i;fin_cases i <;> simp
    map_smul' c z:=by ext i;fin_cases i <;> simp
    left_inv z:=by ext i;fin_cases i <;> simp
    right_inv x:=by ext i;fin_cases i <;> simp }
lemma Hq:bs 0=![1,0]∧bs 1=![I,0]∧bs 2=![0,1]∧bs 3=![0,I]:=by
 refine ⟨?_,?_,?_,?_⟩ <;> (ext i;fin_cases i <;> apply DG <;> simp[bs])
noncomputable def WW (v w:E2→ E2->ℝ):ℝ:=
 v (bs 0) (bs 1)*w (bs 2) (bs 3)-v (bs 0) (bs 2)*w (bs 1) (bs 3)+
 v (bs 0) (bs 3)*w (bs 1) (bs 2)+v (bs 1) (bs 2)*w (bs 0) (bs 3) -
 v (bs 1) (bs 3)*w (bs 0) (bs 2)+v (bs 2) (bs 3)*w (bs 0) (bs 1)
noncomputable def dd (β:R1) (z a b:E2):ℝ:=fderiv ℝ β z a b-fderiv ℝ β z b a
lemma hW (v w:E2→ E2->ℝ):WW v w=WW w v:=by unfold WW;ring
lemma Ha {ι:Type*} (s:Le ι) (v:ι→ E2→ E2->ℝ) (w:E2→ E2->ℝ) :
 WW (λa b=>∑ k∈s,v k a b) w=∑ k∈s,WW (v k) w:=by
 simp only[WW,CC,← Ld,← Ce]
lemma Hd (c:ℝ) (v w:E2→ E2->ℝ):WW (λa b=>c*v a b) w=c*WW v w:=by
 unfold WW;ring
lemma HI (M N:E2→L[ℝ] E2→L[ℝ] ℝ) (L:E2→L[ℝ] E2) :
 WW (λa b=>M (L a) (L b)-M (L b) (L a)) (λa b=>N (L a) (L b)-N (L b) (L a)) =
  L.det*WW (λa b=>M a b-M b a) (λa b=>N a b-N b a):=by
 let m (a b:E2):=M a b-M b a;let n (a b:E2):=N a b-N b a;let T (v:Fin 4→ E2):=
  m (v 0) (v 1)*n (v 2) (v 3)-m (v 0) (v 2)*n (v 1) (v 3)+m (v 0) (v 3)*n (v 1) (v 2)
  +m (v 1) (v 2)*n (v 0) (v 3)-m (v 1) (v 3)*n (v 0) (v 2)+m (v 2) (v 3)*n (v 0) (v 1);let Ω:E2 [⋀^Fin 4]→ₗ[ℝ] ℝ:=
  { MultilinearMap.mk' T
     (by intro v i x y;fin_cases i <;> simp[T,m,n,Function.update] <;> ring)
     (by intro v i c x;fin_cases i <;> simp[T,m,n,Function.update] <;> ring) with
    map_eq_zero_of_eq':=by
     intro v i j h K6;change T v=0;fin_cases i <;> fin_cases j <;> first | exact absurd rfl K6 | skip
     all_goals (simp only[NQ,Fin.mk_one,Fin.reduceFinMk] at h;simp only[T,m,n,h];ring) }
 refine (A4 (λf=>f (L∘ bs)) (Ω.eq_smul_basis_det bs)).trans ?_;change Ω bs•bs.det (L.toLinearMap∘ bs)=L.det*Ω bs;rw[bs.det_comp,bs.det_self,Cv,AH,Ct]
lemma K9 (l k:E2→L[ℂ] ℂ) :
 WW (λa b=>(conj (l a)*l b).im) (λa b=>(conj (k a)*k b).im) =
  ‖l ![1,0]*k ![0,1]-l ![0,1]*k ![1,0]‖^2:=by
 obtain ⟨h0,h1,h2,h3⟩:=Hq;have h4:(![I,0]:E2)=I•![1,0]:=by simp
 have h5:(![0,I]:E2)=I•![0,1]:=by simp
 rw[← AI,BA];simp only[WW,h0,h1,h2,h3,h4,h5,BW,AH,IV,conj_I,C3,BR,
  CL,Fr,conj_re,conj_im,Me,neg_im,DA,DB];ring
lemma hX {F:Type*} [Am F] [A6 ℝ F] {f:E2→ F} {z:E2}
 (h:Cs f z) (a b:E2):fderiv ℝ (fderiv ℝ f) z a b=fderiv ℝ (fderiv ℝ f) z b a:=
 (contDiffAt_infty.mp h 2).isSymmSndFDerivAt (by simp) a b
lemma Cs.d1 {F:Type*} [Am F] [A6 ℝ F] {f:E2→ F} {z:E2} (h:Cs f z) :
 AF f (fderiv ℝ f z) z:=(h.differentiableAt (by simp)).hasFDerivAt
lemma Cs.fd {F:Type*} [Am F] [A6 ℝ F] {f:E2→ F} {z:E2} (h:Cs f z) :
 Cs (fderiv ℝ f) z:=h.fderiv_right (by simp)
lemma Hm {α:R1} {z:E2} (h:Cs α z) (a b:E2):Cs (λw=>dd α w a b) z:=
 ((h.fd.clm_apply AC).clm_apply AC).sub
  ((h.fd.clm_apply AC).clm_apply AC)
lemma HO {α κ:R1} {z:E2} (h:Cs α z) (h':Cs κ z):Cs (λz=>WW (dd α z) (dd κ z)) z:=by
 have q a b c d:=(Hm h a b).mul (Hm h' c d);exact ((((q _ _ _ _).sub (q _ _ _ _)).add (q _ _ _ _)).add (q _ _ _ _)).sub (q _ _ _ _) |>.add (q _ _ _ _)
lemma K7 {F:E2->ℝ} (hF:∀ z,Cs F z) (hs:A8 F) (v:E2) :
 Bu (λz=>fderiv ℝ F z v)∧∫ z,fderiv ℝ F z v=0:=by
 have hF:=Cw.mpr hF;have hi:Bu (λz=>fderiv ℝ F z v):=((hF.continuous_fderiv (by simp)).clm_apply
  Ap).integrable_of_hasCompactSupport (hs.fderiv_apply (𝕜:=ℝ) v);refine ⟨hi,?_⟩;simpa using C8 (μ:=volume)
  (f:=λ_=>(1:ℝ)) (g:=F) (v:=v) (by simp) (by simpa using hi)
  (by simpa using hF.continuous.integrable_of_hasCompactSupport hs)
  (λ_ _=>Ak _) λx _=>hF.differentiable (by simp) x
lemma H9 {β κ:R1} (hc:A8 β)
 (h:∀ z,(Cs β z∧Cs κ z)∨β =ᶠ[𝓝 z] 0):∫ z,WW (dd β z) (dd κ z)=0:=by
 let F (a b c w:E2):=β w a*dd κ w b c-β w b*dd κ w a c+β w c*dd κ w a b;have h0 {z} (hz:β =ᶠ[𝓝 z] 0) (a b c):F a b c =ᶠ[𝓝 z] λ_=>0:=by
  filter_upwards[hz] with w hw;simp[F,hw]
 have hi (a b c):=K7 (F:=F a b c) (λz=>by
  rcases h z with ⟨hb,hk⟩ | hz
  ·have q a b c:=(hb.clm_apply (AC (c:=a))).mul (Hm hk b c);exact ((q a b c).sub (q b a c)).add (q c a b)
  ·exact AC.congr_of_eventuallyEq (h0 hz a b c))
  (hc.mono' λz hz=>by_contra λhn=>hz (by simp[F,AB hn]))
 have key z:WW (dd β z) (dd κ z) =
  fderiv ℝ (F (bs 1) (bs 2) (bs 3)) z (bs 0)-fderiv ℝ (F (bs 0) (bs 2) (bs 3)) z (bs 1)
  +fderiv ℝ (F (bs 0) (bs 1) (bs 3)) z (bs 2)-fderiv ℝ (F (bs 0) (bs 1) (bs 2)) z (bs 3):=by
  rcases h z with ⟨hb,hk⟩ | hz
  ·let H:=fderiv ℝ (fderiv ℝ κ) z;have hf a b c v:fderiv ℝ (F a b c) z v =
    fderiv ℝ β z v a*dd κ z b c+β z a*(H v b c-H v c b)
    - (fderiv ℝ β z v b*dd κ z a c+β z b*(H v a c-H v c a))
    +(fderiv ℝ β z v c*dd κ z a b+β z c*(H v a b-H v b a)):=by
    have k (x:E2):=hasFDerivAt_const (𝕜:=ℝ) x z;have q a b c:=(hb.d1.clm_apply (k a)).mul (((hk.fd.d1.clm_apply (k b)).clm_apply (k c)).sub
     ((hk.fd.d1.clm_apply (k c)).clm_apply (k b)));rw[show fderiv ℝ (F a b c) z=_ from (((q a b c).sub (q b a c)).add (q c a b)).fderiv];simp[H,dd];ring
   have s:=hX hk;simp only[hf,WW,dd,H,s (bs 1) (bs 0),s (bs 2) (bs 0),s (bs 3) (bs 0),s (bs 2) (bs 1),
    s (bs 3) (bs 1),s (bs 3) (bs 2)];ring
  ·simp[WW,dd,hz.fderiv_eq,(h0 hz _ _ _).fderiv_eq]
 have sb {f g:E2->ℝ} (h:Bu f∧∫ z,f z=0) (h':Bu g∧∫ z,g z=0) :
  Bu (λz=>f z-g z)∧∫ z,(f z-g z)=0:=
  ⟨h.1.sub h'.1,by rw[LQ h.1 h'.1,h.2,h'.2,CF]⟩
 have ad {f g:E2->ℝ} (h:Bu f∧∫ z,f z=0) (h':Bu g∧∫ z,g z=0) :
  Bu (λz=>f z+g z)∧∫ z,(f z+g z)=0:=
  ⟨h.1.add h'.1,by rw[Dg h.1 h'.1,h.2,h'.2,CP]⟩
 simp_rw[key];exact (sb (ad (sb (hi _ _ _ _) (hi _ _ _ _)) (hi _ _ _ _)) (hi _ _ _ _)).2
lemma H1 {κ γ η:R1} {φ:E2→ E2} {z:E2} (hφ:Cs φ z) (hk:Cs γ (φ z)) (hi:Cs κ z)
 (hη:Cs η z) (h0:∀ a b,dd η z a b=0)
 (K0:(λw=>(γ (φ w)).comp (fderiv ℝ φ w)) =ᶠ[𝓝 z] λw=>κ w+η w) (a b:E2) :
 dd κ z a b=dd γ (φ z) (fderiv ℝ φ z a) (fderiv ℝ φ z b):=by
 have h:=((hk.d1.comp z hφ.d1).clm_comp hφ.fd.d1).unique
  ((hi.d1.add hη.d1).congr_of_eventuallyEq K0);have h5:=A4 (λM=>M a b) h;have h6:=A4 (λM=>M b a) h;have h7:=h0 a b;simp[dd,hX hφ a b] at h5 h6 h7 ⊢;linarith
noncomputable def KK {N:ℕ} (G:Fin N→ E2->ℂ) (z:E2):E2→L[ℝ] ℝ:=
 (∑ p,‖G p z‖^2)⁻¹•imCLM.comp (∑ p,conj (G p z)•fderiv ℝ (G p) z)
lemma HA {N:ℕ} {G:Fin N→ E2->ℂ} {z:E2} (hG:∀ p,Cs (G p) z)
 (hN:0<∑ p,‖G p z‖^2):Cs (KK G) z:=
 ((FF λp _=>(hG p).norm_sq ℝ).inv hN.ne').smul (AC.clm_comp
  (FF λp _=>(L5.contDiff.contDiffAt.comp z (hG p)).smul (hG p).fd))
lemma Hf {N:ℕ} {G:Fin N→ E2->ℂ} {z:E2} (hG:∀ p,Cs (G p) z)
 (hN:0<∑ p,‖G p z‖^2) {L:Fin N→ E2→L[ℝ] ℂ} (hL:∀ p,AF (G p) (L p) z)
 (a b:E2):dd (KK G) z a b=((∑ p,‖G p z‖^2)^2)⁻¹*∑ x:Fin N× Fin N,
  (conj (G x.1 z*L x.2 a-G x.2 z*L x.1 a)*(G x.1 z*L x.2 b-G x.2 z*L x.1 b)).im:=by
 let P v:=∑ p,conj (G p z)*L p v;let Q a b:=∑ p,conj (L p a)*L p b;let R a b:=∑ p,conj (G p z)*fderiv ℝ (fderiv ℝ (G p)) z a b;have hd a b:fderiv ℝ (KK G) z a b=(∑ p,‖G p z‖^2)⁻¹*(Q a b+R a b).im
  - ((∑ p,‖G p z‖^2)^2)⁻¹*(2*(P a).re)*(P b).im:=by
  have hz:z+(0:ℝ)•a=z:=by simp
  have hc {E:Type} [Am E] [A6 ℝ E] {f:E2→ E} {f':E2→L[ℝ] E}
   (hf:AF f f' z):AT (λt:ℝ=>f (z+t•a)) (f' a) 0:=
   HasFDerivAt.comp_hasDerivAt (0:ℝ) (by rwa [hz])
    (by simpa using ((Cr (0:ℝ)).smul_const a).const_add z);have hn:AT (λt:ℝ=>∑ p,‖G p (z+t•a)‖^2) (2*(P a).re) 0:=by
   simp only[P,re_sum,BP];refine LW λp _=>?_;have:=(hc (hL p)).norm_sq;simp only[hz,Complex.inner] at this;rwa [Ct (L p a)] at this
  have hs:AT (λt:ℝ=>∑ p,conj (G p (z+t•a))*fderiv ℝ (G p) (z+t•a) b)
   (Q a b+R a b) 0:=by
   simp only[Q,R,← Ce];refine LW λp _=>?_;exact ((hc (hL p)).star.mul ((Iz ℝ ℂ b).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (hc (hG p).fd.d1))).congr_deriv (by simp[hz,(hL p).fderiv])
  have hK:AT (λt:ℝ=>KK G (z+t•a) b) (fderiv ℝ (KK G) z a b) 0:=
   (Iz ℝ ℝ b).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hc (HA hG hN).d1);have hr:=(hn.inv (by simpa using hN.ne')).mul (imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hs);rw[hK.unique (hr.congr_of_eventuallyEq (.of_forall λt=>by simp[KK]))];simp[hz,P,(hL _).fderiv];field_simp;ring
 have hR:R b a=R a b:=AJ rfl λp _=>by rw[hX (hG p)]
 have hQ:Q b a=conj (Q a b):=by simp[Q,Ct]
 have hA:∑ x:Fin N× Fin N,
  (conj (G x.1 z*L x.2 a-G x.2 z*L x.1 a)*(G x.1 z*L x.2 b-G x.2 z*L x.1 b)) =
  2*(((∑ p,‖G p z‖^2:ℝ):ℂ)*Q a b-conj (P a)*P b):=by
  have e1:((∑ p,‖G p z‖^2:ℝ):ℂ)*Q a b =
   ∑ p,∑ q,(conj (G p z)*G p z)*(conj (L q a)*L q b):=by
   simp only[Q,← LX,Ir,← AI,normSq_eq_conj_mul_self]
  have e2:conj (P a)*P b=∑ p,∑ q,(G p z*conj (L p a))*(conj (G q z)*L q b):=by
   simp[P,← LX]
  have sw (f:Fin N→ Fin N->ℂ):2*∑ p,∑ q,f p q=∑ p,∑ q,(f p q+f q p):=by
   simp_rw[Ce];rw[Ft (f:=λp q=>f q p),two_mul]
  rw[Fintype.sum_prod_type,e1,e2];simp_rw[← Ld];rw[sw];exact AJ rfl λp _=>AJ rfl λq _=>by simp only[ND,IV];ring
 rw[← im_sum,hA,dd,hd,hd,hR,hQ];generalize ∑ p,‖G p z‖^2=M at hN ⊢;have:=hN.ne';simp;field_simp;ring
lemma HY {N:ℕ} {G H:Fin N→ E2->ℂ} {φ:E2→ E2} {C:E2->ℂ} {z:E2} (hφ:Cs φ z)
 (hG:∀ p,Cs (G p) (φ z)) (hH:∀ p,Cs (H p) z) (hC:Cs C z) (h0:C z≠0)
 (hN:0<∑ p,‖H p z‖^2) (K0:∀ p,(λw=>G p (φ w)) =ᶠ[𝓝 z] λw=>C w*H p w) :
 (KK G (φ z)).comp (fderiv ℝ φ z)=KK H z+KK (λ_:Fin 1=>C) z:=by
 ext v;have hv p:G p (φ z)=C z*H p z:=(K0 p).eq_of_nhds;have hd p:(conj (C z*H p z)*fderiv ℝ (G p) (φ z) (fderiv ℝ φ z v)).im =
  ‖C z‖^2*(conj (H p z)*fderiv ℝ (H p) z v).im
   +‖H p z‖^2*(conj (C z)*fderiv ℝ C z v).im:=by
  have:=A4 (λM=>M v) (((hG p).d1.comp z hφ.d1).unique
   ((hC.d1.mul (hH p).d1).congr_of_eventuallyEq (K0 p)));rw[show fderiv ℝ (G p) (φ z) (fderiv ℝ φ z v)=C z*fderiv ℝ (H p) z v+H p z*fderiv ℝ C z v
   by simpa using this,← AI,← AI,BA,BA];simp;ring
 have:‖C z‖^2≠0:=by positivity
 simp[KK,hv,hd,FI,Ce,← BP,← CC,
  -IV,-BR];field_simp
lemma HW {u v:E2->ℂ} {z:E2} (hu:Aa ℂ u z) (hv:Aa ℂ v z)
 (u0:u z≠0) (v0:v z≠0) (m n:ℤ):KK (λ_:Fin 1=>λw=>u w^m*v w^n) z =
  (m:ℝ)•KK (λ_:Fin 1=>u) z+(n:ℝ)•KK (λ_:Fin 1=>v) z:=by
 ext x;have one {C:E2->ℂ} {C':E2→L[ℂ] ℂ} (hC:AF C C' z) (h0:C z≠0) :
  KK (λ_:Fin 1=>C) z x=(C' x/C z).im:=by
  simp only[KK,Finset.univ_unique,Finset.sum_singleton,(hC.restrictScalars ℝ).fderiv];rw[Ig,inv_def,AI,Ct (conj _),Bw,IF];simp
 have e (w:ℂ) (n:ℤ) (h:w≠0):=hasDerivAt_zpow (𝕜:=ℂ) n w (.inl h);refine (one (((e _ m u0).comp_hasFDerivAt z hu.hasFDerivAt).mul ((e _ n v0).comp_hasFDerivAt z
  hv.hasFDerivAt)) (B6 (DL m u0) (DL n v0))).trans ?_;have hm:=DL m u0;have hn:=DL n v0;simp only[Em,Cm,one hu.hasFDerivAt u0,
  one hv.hasFDerivAt v0,AH,← IF,← Cq,NK,Function.comp_apply,
  MK u0,MK v0];congr 1;push_cast;field_simp;ring
section Glob
variable {S:Type} [Ad S] {t:ℕ} {B:AZ 2 S} {W:S→ Af (t+1)}
noncomputable abbrev pl (B:AZ 2 S) (i:S) (u:S->ℂ) (z:E2):ℂ:=u ((B i).symm z)
abbrev Ho (B:AZ 2 S) (i:S) (u:S->ℂ) (s:S):Prop:=Aa ℂ (pl B i u) (B i s)
noncomputable abbrev Tr (B:AZ 2 S) (i k:S) (z:E2):E2:=B k ((B i).symm z)
noncomputable abbrev Dt (B:AZ 2 S) (i k s:S):E2→L[ℝ] E2:=fderiv ℝ (Tr B i k) (B i s)
def Sm (B:AZ 2 S) (U:S→ Set S) (κ:S→ R1):Prop:=∀ i,∀ s∈U i,Cs (κ i) (B i s)
def Kc (B:AZ 2 S) (U:S→ Set S) (κ:S→ R1):Prop:=∀ i k,∀ s∈U i,s∈U k->∀ a b,
 dd (κ i) (B i s) a b=dd (κ k) (B k s) (Dt B i k s a) (Dt B i k s b)
structure Pou (B:AZ 2 S) (U:S→ Set S) where
 I:Le S
 ρ:I→ S->ℝ
 sm:∀ p i,∀ s∈(B i).source,Cs (λz=>ρ p ((B i).symm z)) (B i s)
 nn:∀ p s,0≤ρ p s
 su:∀ p,B1 (ρ p)⊆U p
 one:∀ s,∑ p,ρ p s=1
lemma nt {f:S->ℝ} {s:S} (h:s∉B1 f):f s=0:=AB h
lemma h9 {i s:S} {P:S→ Prop} (hs:s∈(B i).source) (h:∀ᶠ y in 𝓝 s,P y) :
 ∀ᶠ z in 𝓝 (B i s),z∈(B i).target∧P ((B i).symm z):=by
 have h1:BM (B i).symm (𝓝 (B i s)) (𝓝 s):=by
  simpa[(B i).left_inv hs] using ((B i).continuousAt_symm ((B i).map_source hs)).tendsto
 exact FK ((B i).open_target.mem_nhds ((B i).map_source hs)) (h1.eventually h)
lemma H2 {U:Set S} (hU:Av U) {i s:S} (hi:U⊆(B i).source) (hs:s∈U) {F:E2->ℂ}
 (h:∀ y∈U,Aa ℂ F (B i y)):Cs F (B i s):=by
 obtain ⟨V,hV,ho,hz⟩:=AP.mp (h9 (hi hs) (hU.mem_nhds hs));refine ((zA ho λw hw=>?_).restrict_scalars ℝ).contDiffAt
  (ho.mem_nhds hz);have:=h _ (hV w hw).2;rw[(B i).right_inv (hV w hw).1] at this;exact this.differentiableWithinAt
lemma hY (hPB:Ae B W) {i k s:S} (hi:s∈(B i).source) (hk:s∈(B k).source) :
 Aa ℂ (Tr B i k) (B i s):=hPB.2.1 i k s hi hk
lemma He (hPB:Ae B W) {i k s:S} (hi:s∈(B i).source) (hk:s∈(B k).source) :
 Cs (Tr B i k) (B i s):=
 Nx.mpr λj=>H2 ((B i).open_source.inter (B k).open_source) (λ_ h=>h.1) ⟨hi,hk⟩
  λ_ hy=>B7.mp (hY hPB hy.1 hy.2) j
lemma Hg (hPB:Ae B W) {i k s:S} (hi:s∈(B i).source) (hk:s∈(B k).source) :
 0<(Dt B i k s).det:=by
 have h1:=hY hPB hi hk;have h2:AF (λz=>Tr B k i (Tr B i k z)) _ (B i s):=Dz (B i s)
  (g:=Tr B k i) (by simp only[Tr,(B i).left_inv hi];exact (hY hPB hk hi).hasFDerivAt) h1.hasFDerivAt;have h4:=h2.unique ((F6 (𝕜:=ℂ) (B i s)).congr_of_eventuallyEq (by
  filter_upwards[h9 hi ((B k).open_source.mem_nhds hk)] with z hz;simp[Tr,(B k).left_inv hz.2,(B i).right_inv hz.1]))
 have h5:=A4 (λM:E2→L[ℂ] E2=>IC M.toLinearMap) h4;have h7:IC (fderiv ℂ (Tr B i k) (B i s)).toLinearMap≠0:=λh=>by simp[h] at h5
 rw[Dt,(h1.hasFDerivAt.restrictScalars ℝ).fderiv];change 0< IC ((fderiv ℂ (Tr B i k) (B i s)).toLinearMap.restrictScalars ℝ);rw[GI,IP];exact normSq_pos.mpr h7
lemma H0 {α β κ γ:R1} {z y:E2} {L:E2→L[ℝ] E2}
 (h:∀ a b,dd α z a b=dd β y (L a) (L b)) (h':∀ a b,dd κ z a b=dd γ y (L a) (L b)) :
 WW (dd α z) (dd κ z)=L.det*WW (dd β y) (dd γ y):=by
 rw[funext₂ h,funext₂ h'];exact HI (fderiv ℝ β y) (fderiv ℝ γ y) L
lemma HK {i:S} {K:Set S} {G:E2->ℝ} (h0:∀ s∈(B i).source,s∉K→ G (B i s)=0) (z:E2)
 (hz:z∉B i '' K):(B i).target.indicator G z=0:=by
 by_cases h:z∈(B i).target
 ·have:=h0 _ ((B i).map_target h) λh'=>hz ⟨_,h',(B i).right_inv h⟩;rwa [(B i).right_inv h,← indicator_of_mem h G] at this
 ·exact AG h _
lemma H4 [AN S] {i:S} {K:Set S} (hK:Bq K) (Ks:K⊆(B i).source) {G:E2->ℝ}
 (hG:∀ s∈K,Cs G (B i s)) (h0:∀ s∈(B i).source,s∉K→ G (B i s)=0) :
 A0 ((B i).target.indicator G)∧A8 ((B i).target.indicator G):=by
 have hc:Bq (B i '' K):=hK.image_of_continuousOn ((B i).continuousOn.mono Ks);refine ⟨BY.mpr λz=>?_,.intro hc (HK h0)⟩;by_cases h:z∈B i '' K
 ·obtain ⟨s,hs,rfl⟩:=h;exact (hG s hs).continuousAt.congr_of_eventuallyEq (EX
   ((B i).open_target.mem_nhds ((B i).map_source (Ks hs))) λw hw=>indicator_of_mem hw _)
 ·exact (Bv (y:=(0:ℝ))).congr_of_eventuallyEq
   (EX (hc.isClosed.isOpen_compl.mem_nhds h) (HK h0))
lemma Hi (hPB:Ae B W) {i k:S} {K:Set S} (hi:K⊆(B i).source)
 (hk:K⊆(B k).source) {G H:E2->ℝ} (HQ:∀ s∈(B i).source,s∉K→ G (B i s)=0)
 (Kn:∀ s∈(B k).source,s∉K→ H (B k s)=0)
 (hG:∀ s∈K,G (B i s)=(Dt B i k s).det*H (B k s)) :
 ∫ z,(B i).target.indicator G z=∫ z,(B k).target.indicator H z:=by
 let T:Ai E2 E2:=(B i).symm ≫ₕ B k;have hT z (hz:z∈T.source):AF T (fderiv ℝ T z) z:=by
  have h:=hY hPB ((B i).map_target hz.1) hz.2;rw[(B i).right_inv hz.1] at h;exact (h.restrictScalars ℝ).hasFDerivAt
 rw[← Bz (s:=T.source) λz hz=>HK HQ z (by
  rintro ⟨s,hs,rfl⟩;exact hz ⟨(B i).map_source (hi hs),by simpa[(B i).left_inv (hi hs)] using hk hs⟩),
  ← Bz (s:=T.target) λz hz=>HK Kn z (by
   rintro ⟨s,hs,rfl⟩;exact hz ⟨(B k).map_source (hk hs),by simpa[(B k).left_inv (hk hs)] using hi hs⟩),
  integral_target_eq_integral_abs_det_fderiv_smul volume hT]
 refine AR T.open_source.measurableSet λz hz=>?_;have h1:z∈(B i).target:=hz.1;have h2:=(B i).map_target h1;have h3:(B i).symm z∈(B k).source:=hz.2;have h4:=Hg hPB h2 h3;have h5:=hG ((B i).symm z);have h6:=HQ _ h2;rw[Dt,(B i).right_inv h1] at h4 h5;rw[(B i).right_inv h1] at h6;change _= |(fderiv ℝ (Tr B i k) z).det| •(B k).target.indicator H (B k ((B i).symm z));rw[indicator_of_mem h1,indicator_of_mem ((B k).map_source h3),BU h4,AH];by_cases hK:(B i).symm z∈K
 ·exact h5 hK
 ·rw[h6 hK,Kn _ h3 hK,BG]
lemma hO [AN S] [A9 S] (hPB:Ae B W) {U:S→ Set S}
 (hU:∀ i,Av (U i)∧U i⊆(B i).source) (P:Pou B U) {β κ:S→ R1} (hβ:Sm B U β)
 (hκ:Sm B U κ) (Hz:∀ i k,∀ s∈U i,s∈U k->(β k (B k s)).comp (Dt B i k s)=β i (B i s))
 (HU:Kc B U κ) {c:ℝ}
 (hc:∀ i,∀ s∈U i,0≤ c*WW (dd (β i) (B i s)) (dd (κ i) (B i s))) {k s:S} (hk:s∈U k) :
 c*WW (dd (β k) (B k s)) (dd (κ k) (B k s))=0:=by
 let γ (p:P.I) (i:S):R1:=λz=>P.ρ p ((B i).symm z)•β i z;let D (α:S→ R1) (i q:S) (g:S->ℝ):=(B q).target.indicator
  λz=>g ((B q).symm z)*WW (dd (α q) z) (dd (κ q) z);have hγ p:Sm B U (γ p):=λi s hs=>(P.sm p i s ((hU i).2 hs)).smul (hβ i s hs);have K8 p i s (hs:s∈(B i).source) (hn:s∉B1 (P.ρ p)):γ p i =ᶠ[𝓝 (B i s)] 0:=by
  filter_upwards[h9 hs ((EN _).isOpen_compl.mem_nhds hn)] with z hz;simp[γ,nt hz.2]
 have Kp {α:R1} {z} (h:α =ᶠ[𝓝 z] 0) (v):WW (dd α z) v=0:=by simp[WW,dd,h.fderiv_eq]
 have Kf p:Kc B U (γ p):=by
  intro i k s hi hk a b;have K5:=(hU i).2 hi;have e:=(B i).left_inv K5;have h:=H1 (κ:=γ p i) (γ:=γ p k) (η:=λ_=>0) (He hPB K5 ((hU k).2 hk))
   (by simp only[Tr,e];exact hγ p k s hk) (hγ p i s hi) AC (by simp[dd]) (by
    filter_upwards[h9 K5 (((hU i).1.inter (hU k).1).mem_nhds ⟨hi,hk⟩)] with w hw;have h1:=Hz i k _ hw.2.1 hw.2.2;rw[Dt,(B i).right_inv hw.1] at h1;simp only[γ,CP,Tr,(B k).left_inv ((hU k).2 hw.2.2),GM];rw[← h1]) a b
  simpa only[Tr,e] using h
 have Kg (p:P.I):Bq (B1 (P.ρ p)):=(EN _).isCompact;have Kb p i s (hs:s∈(B i).source) (hn:s∉B1 (P.ρ p)):=Kp (K8 p i s hs hn) (dd (κ i) (B i s));have HX (q p i:P.I) (h:i=q∨i=p):Bu ((B i).target.indicator
  λz=>P.ρ q ((B i).symm z)*WW (dd (γ p i) z) (dd (κ i) z)):=by
  have h:=H4 (B:=B) (Kg i) ((P.su i).trans (hU i).2)
   (G:=λz=>P.ρ q ((B i).symm z)*WW (dd (γ p i) z) (dd (κ i) z))
   (λs hs=>(P.sm q i s ((hU i).2 (P.su i hs))).mul
    (HO (hγ p i s (P.su i hs)) (hκ i s (P.su i hs))))
   (λs hs hn=>by
    rcases h with rfl | rfl
    ·simp only[(B _).left_inv hs,nt hn,AW]
    ·exact Ee _ (Kb _ _ s hs hn))
  exact h.1.integrable_of_hasCompactSupport h.2
 have Kd (i:S) (z) (hz:z∈(B i).target) (hs:(B i).symm z∈U i) :
  WW (dd (β i) z) (dd (κ i) z)=∑ p,WW (dd (γ p i) z) (dd (κ i) z):=by
  have h1:β i=λw=>∑ p,γ p i w:=by ext1 w;simp only[γ,← Finset.sum_smul,P.one,E1]
  have h2:fderiv ℝ (β i) z=∑ p,fderiv ℝ (γ p i) z:=by
   rw[h1];exact Ie λp _=>by
    have:=(hγ p i _ hs).d1.differentiableAt;rwa [(B i).right_inv hz] at this
  rw[← Ha];congr 1;ext a b;simp[dd,h2]
 have Kx (p:P.I):∫ z,(B p).target.indicator (λz=>WW (dd (γ p p) z) (dd (κ p) z)) z=0:=by
  have Ko:=(Kg p).image_of_continuousOn ((B p).continuousOn.mono ((P.su p).trans (hU p).2));have hz z (h:z∉B p '' B1 (P.ρ p)):(B p).target.indicator (γ p p) z=0:=by
   by_cases h':z∈(B p).target
   ·rw[indicator_of_mem h'];simp only[γ,nt λh1=>h ⟨_,h1,(B p).right_inv h'⟩,IG]
   ·exact AG h' _
  have hn z (h:z∈(B p).target):(B p).target.indicator (γ p p) =ᶠ[𝓝 z] γ p p:=
   EX ((B p).open_target.mem_nhds h) λw hw=>indicator_of_mem hw _;have hf z (h:z∉B p '' B1 (P.ρ p)):(B p).target.indicator (γ p p) =ᶠ[𝓝 z] 0:=
   EX (Ko.isClosed.isOpen_compl.mem_nhds h) hz;rw[← H9 (κ:=κ p) (.intro Ko hz) λz=>?_]
  ·refine DK (.of_forall λz=>?_);by_cases h:z∈(B p).target
   ·simp only[indicator_of_mem h,WW,dd,(hn z h).fderiv_eq]
   ·rw[AG h];exact (Kp (hf z λ⟨s,hs,e⟩=>h (e ▸ (B p).map_source ((hU p).2 (P.su p hs)))) _).symm
  ·by_cases h:z∈B p '' B1 (P.ρ p)
   ·obtain ⟨s,hs,rfl⟩:=h;have hs:=P.su p hs;exact .inl ⟨(hγ p p s hs).congr_of_eventuallyEq (hn _ ((B p).map_source ((hU p).2 hs))),hκ p s hs⟩
   ·exact .inr (hf z h)
 let E (i:P.I):=(B i).target.indicator λz=>P.ρ i ((B i).symm z)*WW (dd (β i) z) (dd (κ i) z);have K3:∑ i,∫ z,E i z=0:=by
  have h1 i:∫ z,E i z=∑ p:P.I,∫ z,(B p).target.indicator
   (λz=>P.ρ i ((B p).symm z)*WW (dd (γ p p) z) (dd (κ p) z)) z:=by
   have h2 (p:P.I):=Hi hPB (i:=i) (k:=p) (K:=B1 (P.ρ i)∩B1 (P.ρ p))
    (G:=λz=>P.ρ i ((B i).symm z)*WW (dd (γ p i) z) (dd (κ i) z))
    (H:=λz=>P.ρ i ((B p).symm z)*WW (dd (γ p p) z) (dd (κ p) z))
    (λs hs=>(hU i).2 (P.su i hs.1)) (λs hs=>(hU p).2 (P.su p hs.2))
    (λs hs hn=>by
     by_cases h:s∈B1 (P.ρ i)
     ·exact Ee _ (Kb p i s hs λh'=>hn ⟨h,h'⟩)
     ·simp only[(B i).left_inv hs,nt h,AW])
    (λs hs hn=>by
     by_cases h:s∈B1 (P.ρ i)
     ·exact Ee _ (Kb p p s hs λh'=>hn ⟨h,h'⟩)
     ·simp only[(B p).left_inv hs,nt h,AW])
    λs hs=>by
     have hi:=P.su i hs.1;have hp:=P.su p hs.2;simp only[H0 (Kf p i p s hi hp) (HU i p s hi hp),(B i).left_inv ((hU i).2 hi),
      (B p).left_inv ((hU p).2 hp)];ring
   simp_rw[← h2];rw[← D5 _ λp _=>HX i p i (.inl rfl)];refine DK (.of_forall λz=>?_);by_cases hz:z∈(B i).target
   ·simp only[E,indicator_of_mem hz,← BP];by_cases hs:(B i).symm z∈B1 (P.ρ i)
    ·rw[Kd i z hz (P.su i hs)]
    ·simp[nt hs]
   ·simp[E,AG hz]
  simp_rw[h1];rw[Ft];refine LY λp _=>?_;rw[← D5 _ λi _=>HX i p p (.inr rfl),← Kx p];refine DK (.of_forall λz=>?_);by_cases hz:z∈(B p).target
  ·simp only[indicator_of_mem hz,← CC,P.one,CD]
  ·simp[AG hz]
 have Kq (i:P.I):=H4 (B:=B) (Kg i) ((P.su i).trans (hU i).2)
  (G:=λz=>P.ρ i ((B i).symm z)*WW (dd (β i) z) (dd (κ i) z))
  (λs hs=>(P.sm i i s ((hU i).2 (P.su i hs))).mul (HO (hβ i s (P.su i hs)) (hκ i s (P.su i hs))))
  λs hs hn=>by simp only[(B i).left_inv hs,nt hn,AW]
 have Kr (i:P.I) z:0≤ c*E i z:=by
  by_cases hz:z∈(B i).target
  ·simp only[E,indicator_of_mem hz];by_cases hs:(B i).symm z∈B1 (P.ρ i)
   ·have:=C1 (P.nn i ((B i).symm z)) (hc i _ (P.su i hs));rw[(B i).right_inv hz] at this;linarith
   ·simp[nt hs]
  ·simp[E,AG hz]
 have Hy (i:P.I) z:c*E i z=0:=by
  by_contra K6;have h1:=(DR (s:=GJ) (f:=λi=>∫ z,c*E i z)
   λi _=>GY (Kr i)).mp
   (by simp_rw[BS];rw[← BP,K3,BG]) i (Er i);exact (((Kq i).1.const_mul c).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ:=volume)
   (Kq i).2.mul_left (Kr i) K6).ne' h1
 obtain ⟨i,-,hi⟩:∃ i∈(GJ:Le P.I),P.ρ i s≠0:=
  FR (by rw[P.one];exact Br);have HZ:=P.su i (GN _ hi);have HT:=(hU i).2 HZ;have h1:=Hy i (B i s);have KC a b:dd (β i) (B i s) a b=dd (β k) (B k s) (Dt B i k s a) (Dt B i k s b):=by
  have e:=(B i).left_inv HT;have h:=H1 (κ:=β i) (γ:=β k) (η:=λ_=>0) (He hPB HT ((hU k).2 hk))
   (by simp only[Tr,e];exact hβ k s hk) (hβ i s HZ) AC (by simp[dd]) (by
    filter_upwards[h9 HT (((hU i).1.inter (hU k).1).mem_nhds ⟨HZ,hk⟩)] with w hw;have h1:=Hz i k _ hw.2.1 hw.2.2;rw[Dt,(B i).right_inv hw.1] at h1;simpa only[CP] using h1) a b
  simpa only[Tr,e] using h
 simp only[E,indicator_of_mem ((B i).map_source HT),(B i).left_inv HT,
  H0 KC (HU i k s HZ hk)] at h1;have:=(Hg hPB HT ((hU k).2 hk)).ne';simpa[hi,this] using h1
end Glob
lemma Hk {n:ℕ} {D:E2→L[ℂ] (Fin n->ℂ)} (hD:Function.Injective D) (l:E2→L[ℂ] ℂ)
 (h:∀ q,l ![1,0]*D ![0,1] q-l ![0,1]*D ![1,0] q=0):l=0:=by
 have h2:=@hD (l ![0,1]•![1,0]-l ![1,0]•![0,1]) 0 (by
  ext q;simp only[ND,BW,F4,Gh,D4,AH,Pi.zero_apply];linear_combination -h q)
 have h3:l ![0,1]=0:=by simpa using Fg h2 0
 have h4:l ![1,0]=0:=by simpa using Fg h2 1
 ext w;rw[show w=w 0•![1,0]+w 1•![0,1] by ext i;fin_cases i <;> simp,Gf,BW,BW,h3,h4];simp
lemma hP {p q:E2->ℂ} {H7:E2} (h0:p H7≠0) (h:∀ᶠ z in 𝓝 H7,Aa ℂ p z∧
 Aa ℂ q z∧∀ v,p z*fderiv ℂ q z v=q z*fderiv ℂ p z v) :
 ∀ᶠ z in 𝓝 H7,p H7*q z=q H7*p z:=by
 obtain ⟨r,hr,hb⟩:=As.mp
  (h.and (h.self_of_nhds.1.continuousAt.eventually_ne h0));have hd y (hy:y∈Ah H7 r):AF (λy=>q y*(p y)⁻¹) (0:E2→L[ℂ] ℂ) y:=by
  obtain ⟨⟨hp,hq,hw⟩,hn⟩:=hb y hy;refine (hq.hasFDerivAt.mul ((hasDerivAt_inv hn).comp_hasFDerivAt y hp.hasFDerivAt)).congr_fderiv ?_;ext v;have:=hw v;simp only[Em,Cm,AH,
   ContinuousLinearMap.zero_apply,Function.comp_apply,neg_mul,mul_neg];field_simp;linear_combination this
 filter_upwards[Aw H7 hr] with z hz;have h2:=(Bk H7 r).is_const_of_fderivWithin_eq_zero (𝕜:=ℂ)
  (λy hy=>(hd y hy).differentiableAt.differentiableWithinAt)
  (λy hy=>by rw[fderivWithin_of_isOpen Ag hy,(hd y hy).fderiv]) hz (An hr);have h3:=(hb z hz).2;field_simp at h2;linear_combination h2
noncomputable def Hb {N:ℕ} (G:Fin N→ E2->ℂ) (z:E2) (x:Fin N× Fin N):E2→L[ℂ] ℂ:=
 G x.1 z•fderiv ℂ (G x.2) z-G x.2 z•fderiv ℂ (G x.1) z
abbrev K2 {N:ℕ} (G:Fin N→ E2->ℂ) (z:E2):Prop:=
 (∀ p,Cs (G p) z)∧(∀ p,Aa ℂ (G p) z)∧0<∑ p,‖G p z‖^2
lemma Hn {N M:ℕ} {G:Fin N→ E2->ℂ} {F:Fin M→ E2->ℂ} {z:E2} (hG:K2 G z) (hF:K2 F z) :
 0≤ WW (dd (KK G) z) (dd (KK F) z)∧(WW (dd (KK G) z) (dd (KK F) z)=0↔
  ∀ x y,Hb G z x ![1,0]*Hb F z y ![0,1]-Hb G z x ![0,1]*Hb F z y ![1,0]=0):=by
 have key {K:ℕ} {H:Fin K→ E2->ℂ} (h:K2 H z) :
  dd (KK H) z=λa b=>((∑ p,‖H p z‖^2)^2)⁻¹*
   ∑ x:Fin K× Fin K,(conj (Hb H z x a)*Hb H z x b).im:=by
  ext a b;rw[Hf h.1 h.2.2 λp=>(h.2.1 p).hasFDerivAt.restrictScalars ℝ];simp only[Hb,F0,El,
   Cm,AH]
 have p1:=hG.2.2;have p2:=hF.2.2;have e:WW (dd (KK G) z) (dd (KK F) z) =
  ((∑ p,‖G p z‖^2)^2)⁻¹*(((∑ p,‖F p z‖^2)^2)⁻¹*∑ x:Fin N× Fin N,∑ y:Fin M× Fin M,
   ‖Hb G z x ![1,0]*Hb F z y ![0,1]-Hb G z x ![0,1]*Hb F z y ![1,0]‖^2):=by
  rw[key hG,key hF,Hd,hW,Hd,hW,Ha];congr 2;refine AJ rfl λx _=>?_;rw[hW,Ha];exact AJ rfl λy _=>by rw[hW,K9]
 have n1:((∑ p,‖G p z‖^2)^2)⁻¹≠0:=by positivity
 have n2:((∑ p,‖F p z‖^2)^2)⁻¹≠0:=by positivity
 rw[e];refine ⟨by positivity,?_⟩;rw[Dp,IQ n1,Dp,IQ n2,
  DR λ_ _=>Finset.sum_nonneg λ_ _=>by positivity];refine I7 λx=>?_;rw[DR λ_ _=>by positivity];simp
lemma Km {C:E2->ℂ} {z:E2} (hC:Cs C z) (h0:C z≠0) (a b:E2) :
 dd (KK λ_:Fin 1=>C) z a b=0:=by
 rw[Hf (λ_=>hC) (by rw[GA];positivity) λ_=>hC.d1];simp
section Main
variable {S:Type} [Ad S] {t:ℕ} {B:AZ 2 S} {W:S→ Af (t+1)}
lemma Hc (hPB:Ae B W) {i k s:S} (hi:s∈(B i).source)
 (hk:s∈(B k).source) {F:S->ℂ} (hF:Ho B k F s):Ho B i F s:=by
 refine (Au (B i s) (g:=pl B k F) (f:=Tr B i k)
  (by simpa only[Tr,(B i).left_inv hi] using hF) (hY hPB hi hk)).congr_of_eventuallyEq ?_;filter_upwards[h9 hi ((B k).open_source.mem_nhds hk)] with z hz;simp only[pl,Tr,Function.comp_apply,(B k).left_inv hz.2]
lemma H8 [AN S] [A9 S] (hPB:Ae B W) (N:S→ Set S)
 (hN:∀ p,Av (N p)∧p∈N p):BX (Pou B N):=by
 let _:Gt E2 S:=zC B hPB.1;have _:Ip 𝓘(ℝ,E2) ∞ S:=zB B W hPB;obtain ⟨I,hI⟩:=CompactSpace.elim_nhds_subcover N λp=>(hN p).1.mem_nhds (hN p).2;obtain ⟨ρ,hρ⟩:=Fj 𝓘(ℝ,E2) I5
  (λi:I=>N i.1) (λi=>(hN i.1).1) λs _=>by
   have:s∈⋃ x∈I,N x:=by rw[hI];trivial
   simpa using this
 refine ⟨⟨I,λp s=>ρ p s,λp i s hs=>?_,λp s=>ρ.nonneg p s,hρ,λs=>?_⟩⟩
 ·have h1:ContMDiffAt 𝓘(ℝ,E2) 𝓘(ℝ,ℝ) ∞ (ρ p) ((B i).symm (B i s)):=(ρ p).contMDiff.contMDiffAt;have h3:=h1.comp_contMDiffWithinAt (B i s)
   (Fo (I:=𝓘(ℝ,E2)) (x:=i) _ ((B i).map_source hs));exact (contMDiffWithinAt_iff_contDiffWithinAt.mp h3).contDiffAt
   ((B i).open_target.mem_nhds ((B i).map_source hs))
 ·have:=ρ.sum_eq_one (Dn s);rwa [I8] at this
lemma hx [A3 S] (h:zU B) (U:S→ Set S)
 (hU:∀ i,Av (U i)∧i∈U i∧U i⊆h.U i)
 (hw:∀ i,∀ s∈U i,∀ v,h.f₀ i s*fderiv ℂ (pl B i (h.f₁ i)) (B i s) v =
  h.f₁ i s*fderiv ℂ (pl B i (h.f₀ i)) (B i s) v):h.z0:=by
 let P a b:=h.f₀ a a*h.f₁ b b=h.f₁ a a*h.f₀ b b;have _:Std.Symm P:=⟨λa b h1=>by dsimp only[P] at*;linear_combination -h1⟩
 refine PreconnectedSpace.induction₂ P (λs₀=>?_) ⟨λa b c h1 h2=>?_⟩
 ·have hs:=(hU s₀).2.1;have hi:=(h.hU s₀).2.2 ((hU s₀).2.2 hs);have e:=(B s₀).left_inv hi;have ev:∀ᶠ z in 𝓝 (B s₀ s₀),Aa ℂ (pl B s₀ (h.f₀ s₀)) z∧
   Aa ℂ (pl B s₀ (h.f₁ s₀)) z∧∀ v,pl B s₀ (h.f₀ s₀) z*
    fderiv ℂ (pl B s₀ (h.f₁ s₀)) z v=pl B s₀ (h.f₁ s₀) z*fderiv ℂ (pl B s₀ (h.f₀ s₀)) z v:=by
   filter_upwards[h9 hi ((hU s₀).1.mem_nhds hs)] with z hz;have h1:=h.hhol₀ s₀ _ ((hU s₀).2.2 hz.2);have h2:=h.hhol₁ s₀ _ ((hU s₀).2.2 hz.2);have h3:=hw s₀ _ hz.2;rw[(B s₀).right_inv hz.1] at h1 h2 h3;exact ⟨h1,h2,h3⟩
  have:∀ᶠ z in 𝓝 (B s₀ s₀),h.f₀ s₀ s₀*pl B s₀ (h.f₁ s₀) z=h.f₁ s₀ s₀*pl B s₀ (h.f₀ s₀) z:=by
   rcases h.hnonvan s₀ s₀ ((hU s₀).2.2 hs) with h0 | h0
   ·simpa only[pl,e] using hP (by simpa only[pl,e] using h0) ev
   ·refine (hP (p:=pl B s₀ (h.f₁ s₀)) (by simpa only[pl,e] using h0)
     (ev.mono λz hz=>⟨hz.2.1,hz.1,λv=>(hz.2.2 v).symm⟩)).mono λz hz=>?_;simp only[pl,e] at hz ⊢;exact hz.symm
  filter_upwards[((B s₀).continuousAt hi).eventually this,(h.hU s₀).1.mem_nhds (h.hU s₀).2.1] with s hs Ke;simp only[pl,(B s₀).left_inv ((h.hU s₀).2.2 Ke)] at hs;dsimp only[P];rw[h.htrans₀ s₀ s s ⟨Ke,(h.hU s).2.1⟩,h.htrans₁ s₀ s s ⟨Ke,(h.hU s).2.1⟩];linear_combination h.a s₀ s s*hs
 ·dsimp only[P] at*
  rcases h.hnonvan b b (h.hU b).2.1 with hb | hb
  ·exact BT hb (by linear_combination h.f₀ a a*h2+h.f₀ c c*h1)
  ·exact BT hb (by linear_combination h.f₁ a a*h2+h.f₁ c c*h1)
noncomputable abbrev KF (B:AZ 2 S) {n:ℕ} (H:S→ Fin n→ S->ℂ) (i:S):R1:=
 KK λq=>pl B i (H i q)
lemma HC (hPB:Ae B W) {U:S→ Set S} (hU:∀ i,Av (U i)∧U i⊆(B i).source)
 {n:ℕ} {H:S→ Fin n→ S->ℂ} {C:S→ S→ S->ℂ} (hc:∀ i,∀ s∈U i,
  (∀ q,Cs (pl B i (H i q)) (B i s))∧0<∑ q,‖pl B i (H i q) (B i s)‖^2)
 (hC:∀ i k,∀ s∈U i,s∈U k->(Ho B i (C i k) s∧C i k s≠0)∧∀ q,H k q s=C i k s*H i q s) :
 Sm B U (KF B H)∧(∀ i k,∀ s∈U i,s∈U k->(KF B H k (B k s)).comp (Dt B i k s) =
  KF B H i (B i s)+KK (λ_:Fin 1=>pl B i (C i k)) (B i s))∧Kc B U (KF B H):=by
 have sm:Sm B U (KF B H):=λi s hs=>HA (hc i s hs).1 (hc i s hs).2;have cC {i k s} (hi:s∈U i) (hk:s∈U k):Cs (pl B i (C i k)) (B i s):=
  H2 ((hU i).1.inter (hU k).1) (λ_ h=>(hU i).2 h.1) ⟨hi,hk⟩ λy hy=>(hC i k y hy.1 hy.2).1.1;have c0 {i k s} (hi:s∈U i) (hk:s∈U k):pl B i (C i k) (B i s)≠0:=by
  simpa only[pl,(B i).left_inv ((hU i).2 hi)] using (hC i k s hi hk).1.2
 have ev {i k s} (hi:s∈U i) (hk:s∈U k):=
  h9 ((hU i).2 hi) (((hU i).1.inter (hU k).1).mem_nhds ⟨hi,hk⟩);have tr i k s (hi:s∈U i) (hk:s∈U k):(KF B H k (B k s)).comp (Dt B i k s) =
  KF B H i (B i s)+KK (λ_:Fin 1=>pl B i (C i k)) (B i s):=by
  have e:=(B i).left_inv ((hU i).2 hi);have:=HY (G:=λq=>pl B k (H k q)) (H:=λq=>pl B i (H i q)) (φ:=Tr B i k)
   (C:=pl B i (C i k)) (z:=B i s) (He hPB ((hU i).2 hi) ((hU k).2 hk))
   (by simpa only[Tr,e] using (hc k s hk).1) (hc i s hi).1 (cC hi hk) (c0 hi hk) (hc i s hi).2 λq=>by
    filter_upwards[ev hi hk] with z hz;simpa only[pl,Tr,(B k).left_inv ((hU k).2 hz.2.2)] using (hC i k _ hz.2.1 hz.2.2).2 q
  simpa only[Tr,e] using this
 refine ⟨sm,tr,λi k s hi hk a b=>?_⟩;have e:=(B i).left_inv ((hU i).2 hi);have h0:=c0 hi hk;have:=H1 (κ:=KF B H i) (γ:=KF B H k) (He hPB ((hU i).2 hi) ((hU k).2 hk))
  (by simpa only[Tr,e] using sm k s hk) (sm i s hi)
  (HA (λ_=>cC hi hk) (by rw[GA];positivity)) (Km (cC hi hk) h0) (by
   filter_upwards[ev hi hk] with z hz;have:=tr i k _ hz.2.1 hz.2.2;rwa [Dt,(B i).right_inv hz.1] at this) a b
 simpa only[Tr,e] using this
end Main
theorem zD {S:Type} [Ad S]
 [AN S] [A9 S] [A3 S]
 {t:ℕ} {B:AZ 2 S} {W:S→ Af (t+1)}
 (hPB:Ae B W) (hRank:RankOne B W) (h:zU B):h.z0:=by
 classical
 choose j hj using hPB.2.2.1;let U:S→ Set S:=λi=>h.U i∩{s | W s (j i)≠0};have hU i:Av (U i)∧U i⊆(B i).source:=
  ⟨(h.hU i).1.inter (hPB.2.2.2.2 (j i)).1,λs hs=>(h.hU i).2.2 hs.1⟩
 have HQ i:i∈U i:=⟨(h.hU i).2.1,hj i⟩
 have el {i s} (hs:s∈U i) (u:S->ℂ):pl B i u (B i s)=u s:=by
  rw[pl,(B i).left_inv ((hU i).2 hs)]
 have ha i k s (hi:s∈U i) (hk:s∈U k):Ho B i (h.a i k) s∧h.a i k s≠0:=
  ⟨h.ha_hol i k s ⟨hi.1,hk.1⟩,h.ha_ne i k s ⟨hi.1,hk.1⟩⟩
 obtain ⟨d,m,b,hd,hb,Ku⟩:=hRank U j h.a (λi=>⟨(hU i).1,HQ i,(hU i).2,λs hs=>hs.2⟩)
  (λi k s hs=>(ha i k s hs.1 hs.2).symm) (λi k l s hs=>by
   have h1:s∈h.U i∩h.U k:=⟨hs.1.1.1,hs.1.2.1⟩
   have h2:s∈h.U k∩h.U l:=⟨hs.1.2.1,hs.2.1⟩
   have h3:s∈h.U i∩h.U l:=⟨h1.1,h2.2⟩
   rcases h.hnonvan i s h1.1 with h0 | h0 <;> refine C4 h0 ?_
   ·rw[← h.htrans₀ i l s h3,h.htrans₀ k l s h2,h.htrans₀ i k s h1,Bw]
   ·rw[← h.htrans₁ i l s h3,h.htrans₁ k l s h2,h.htrans₁ i k s h1,Bw])
 let G:S→ Fin (t+1)→ S->ℂ:=λi q s=>W s q/W s (j i);let F:S→ Fin 2→ S->ℂ:=λi=>![h.f₀ i,h.f₁ i];let w:S→ S→ S->ℂ:=λi k s=>W s (j i)/W s (j k);let c:S→ S→ S->ℂ:=λp i s=>w p i s^m*h.a p i s^(-(d:ℤ));have Kt {i s} k q (hs:s∈U i) (hk:s∈U k):Ho B i (G k q) s:=
  B7.mp ((hPB.2.2.2.2 (j k)).2 i s ((hU i).2 hs) hk.2).1 q;have hw i k s (hi:s∈U i) (hk:s∈U k):Ho B i (w i k) s∧w i k s≠0:=
  ⟨Kt k (j i) hi hk,C7 hi.2 hk.2⟩
 have hc l p i s (hl:s∈U l) (hp:s∈U p) (hi:s∈U i):Ho B l (c p i) s∧c p i s≠0:=by
  have z {F:S->ℂ} (n:ℤ) (hF:Ho B p F s∧F s≠0):=
   (Hc hPB ((hU l).2 hl) ((hU p).2 hp) hF.1).zpow (m:=n) (.inl (by rw[el hl];exact hF.2));exact ⟨(z _ (hw p i s hp hi)).mul (z _ (ha p i s hp hi)),
   B6 (DL _ (hw p i s hp hi).2) (DL _ (ha p i s hp hi).2)⟩
 have Ki {p i s} (hp:s∈U p) (hi:s∈U i):b i s=c p i s*b p s:=by
  have h1:=Ku p i s ⟨hp,hi⟩;have h2:=EK d (ha p i s hp hi).2;simp only[c,w,zpow_neg,N9];field_simp;linear_combination h1
 obtain ⟨P⟩:=H8 hPB (λp=>U p∩(λs=>b p p/b p s) ⁻¹' {z | 0< z.re}) λp=>
  ⟨(Ck.div (hb p).1 (hb p).2).isOpen_inter_preimage (hU p).1
   (BL Ap Ch),HQ p,by simp[Ff ((hb p).2 p (HQ p))]⟩
 let σ:S->ℂ:=λs=>∑ p:P.I,(P.ρ p s:ℂ)*(b p p/b p s)
 let g:S→ Fin 1→ S->ℂ:=λi _ s=>b i s*σ s;have hσ s:σ s≠0:=λh0=>by
  obtain ⟨p,-,hp⟩:=FR ((P.one s).trans_ne Br);have h1:=MU (f:=λp:P.I=>P.ρ p s*(b p p/b p s).re) (s:=GJ)
   (λp _=>by
    by_cases hp:s∈B1 (P.ρ p)
    ·exact C1 (P.nn p s) (P.su p hp).2.le
    ·simp[nt hp])
   ⟨p,Er _,Mj ((P.nn p s).lt_of_ne' hp) (P.su p (GN _ hp)).2⟩
  have h2:=A4 re h0;simp only[σ,re_sum,re_ofReal_mul,zero_re] at h2;exact h1.ne' h2
 have Kj {i s} (hs:s∈U i) q:pl B i (g i q) (B i s)≠0:=by
  rw[el hs];exact B6 ((hb i).2 s hs) (hσ s)
 have Kl {i s} (hi:s∈U i) q:Cs (pl B i (g i q)) (B i s):=by
  have hs:=(hU i).2 hi;have:pl B i (g i q)=λz=>∑ p,(P.ρ p ((B i).symm z):ℂ)*
   (b i ((B i).symm z)*(b p p/b p ((B i).symm z))):=by
   ext z;simp only[pl,g,σ,BP];exact AJ rfl λ_ _=>by ring
  rw[this];refine FF λp _=>?_;by_cases hp:s∈B1 (P.ρ p)
  ·have hp:=(P.su p hp).1;have h1:Cs (pl B i (c p i)) (B i s):=H2 ((hU p).1.inter (hU i).1) (λ_ h=>(hU i).2 h.2)
    ⟨hp,hi⟩ λy hy=>(hc i p i y hy.2 hy.1 hy.2).1;refine (Cg.contDiff.contDiffAt.comp _ (P.sm p i s hs)).mul
    ((h1.mul (AC (c:=b p p))).congr_of_eventuallyEq ?_);filter_upwards[h9 hs (((hU p).1.inter (hU i).1).mem_nhds ⟨hp,hi⟩)] with z hz;have:=(hb p).2 _ hz.2.1;rw[Ki hz.2.1 hz.2.2,pl];field_simp
  ·refine (AC (c:=(0:ℂ))).congr_of_eventuallyEq ?_;filter_upwards[h9 hs ((EN _).isOpen_compl.mem_nhds hp)] with z hz;simp[nt hz.2]
 have fam {n:ℕ} {H:S→ Fin n→ S->ℂ} (h1:∀ i,∀ s∈U i,∀ q,Ho B i (H i q) s)
  (h2:∀ i,∀ s∈U i,0<∑ q,‖H i q s‖^2) i s (hs:s∈U i):K2 (λq=>pl B i (H i q)) (B i s):=
  ⟨λq=>H2 (hU i).1 (hU i).2 hs λy hy=>h1 i y hy q,h1 i s hs,by
   simpa only[pl,(B i).left_inv ((hU i).2 hs)] using h2 i s hs⟩
 have Kk {i s} (hs:s∈U i):G i (j i) s=1:=Ff hs.2;have fG:=fam (H:=G) (λi s hs q=>Kt i q hs hs) λi s hs=>
  MU (λ_ _=>by positivity) ⟨j i,Er _,by rw[Kk hs];simp⟩;have fF:=fam (H:=F) (λi s hs q=>by
  fin_cases q
  ·exact h.hhol₀ i s hs.1
  ·exact h.hhol₁ i s hs.1) λi s hs=>by
  rw[Eb];change 0<‖h.f₀ i s‖^2+‖h.f₁ i s‖^2;rcases h.hnonvan i s hs.1 with h0 | h0 <;> positivity
 obtain ⟨sg,tg,-⟩:=HC hPB hU (H:=g) (C:=c) (λi s hs=>⟨Kl hs,by
  have:=Kj hs 0;rw[GA];positivity⟩) λi k s hi hk=>⟨hc i i k s hi hi hk,λ_=>by simp only[g,Ki hi hk,Bw]⟩
 obtain ⟨sG,tG,cG⟩:=HC hPB hU (H:=G) (C:=w) (λi s hs=>⟨(fG i s hs).1,(fG i s hs).2.2⟩)
  λi k s hi hk=>⟨hw i k s hi hk,λq=>by
   have h1:W s (j i)≠0:=hi.2;have h2:W s (j k)≠0:=hk.2;simp only[G,w];field_simp⟩
 obtain ⟨sF,tF,cF⟩:=HC hPB hU (H:=F) (C:=h.a) (λi s hs=>⟨(fF i s hs).1,(fF i s hs).2.2⟩)
  λi k s hi hk=>⟨ha i k s hi hk,λq=>by
   fin_cases q
   ·exact h.htrans₀ i k s ⟨hi.1,hk.1⟩
   ·exact h.htrans₁ i k s ⟨hi.1,hk.1⟩⟩
 let β:S→ R1:=λi z=>KF B g i z-(m:ℝ)•KF B G i z+(d:ℝ)•KF B F i z;have sβ:Sm B U β:=λi s hs=>
  ((sg i s hs).sub ((sG i s hs).const_smul (m:ℝ))).add ((sF i s hs).const_smul (d:ℝ));have Hz i k s (hi:s∈U i) (hk:s∈U k):(β k (B k s)).comp (Dt B i k s)=β i (B i s):=by
  have t1:=tg i k s hi hk;rw[show KK (λ_:Fin 1=>pl B i (c i k)) (B i s)=_ from HW (hw i k s hi hk).1 (ha i k s hi hk).1
   (by rw[el hi];exact (hw i k s hi hk).2) (by rw[el hi];exact (ha i k s hi hk).2) m (-(d:ℤ))] at t1;simp only[β,ContinuousLinearMap.add_comp,ContinuousLinearMap.sub_comp,GM,
   t1,tG i k s hi hk,tF i k s hi hk];push_cast;module
 have HV {i s} (hs:s∈U i):dd (β i) (B i s)=λa b=>
  -(m:ℝ)*dd (KF B G i) (B i s) a b+(d:ℝ)*dd (KF B F i) (B i s) a b:=by
  have h2:fderiv ℝ (β i) (B i s)=_:=(((sg i s hs).d1.sub ((sG i s hs).d1.const_smul (m:ℝ))).add
   ((sF i s hs).d1.const_smul (d:ℝ))).fderiv;ext x y;have h3:dd (KF B g i) (B i s) x y=0:=Km (Kl hs 0) (Kj hs 0) x y;simp only[dd] at h3 ⊢;rw[h2];simp only[Em,El,Cm,
   AH];linear_combination h3
 have KA {i s} (hs:s∈U i):WW (dd (KF B F i) (B i s)) (dd (KF B F i) (B i s))=0:=by
  refine (Hn (fF i s hs) (fF i s hs)).2.mpr ?_;rintro ⟨x1,x2⟩ ⟨y1,y2⟩;simp only[Hb,El,Cm,AH];fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
   simp only[NQ,Fin.mk_one] <;> ring
 have pos {i s} (hs:s∈U i):=(Hn (fG i s hs) (fF i s hs)).1;let P':Pou B U:={ P with su:=λp=>(P.su p).trans AY }
 have h0 {i s} (hs:s∈U i):WW (dd (KF B G i) (B i s)) (dd (KF B F i) (B i s))=0:=by
  have e1 {i s} (hs:s∈U i):WW (dd (β i) (B i s)) (dd (KF B F i) (B i s)) =
   -m*WW (dd (KF B G i) (B i s)) (dd (KF B F i) (B i s)):=by
   have:=KA hs;rw[HV hs];simp only[WW] at this ⊢;linear_combination (d:ℝ)*this
  by_cases hm:(m:ℝ)=0
  ·have e2 {i s} (hs:s∈U i):WW (dd (β i) (B i s)) (dd (KF B G i) (B i s)) =
    d*WW (dd (KF B G i) (B i s)) (dd (KF B F i) (B i s)):=by
    rw[HV hs,hm];simp only[WW];ring
   have:=hO hPB hU P' sβ sG Hz cG (c:=1) (λi s hs=>by
    rw[e2 hs,CD];exact C1 d.cast_nonneg (pos hs)) hs
   simpa[e2 hs,hd.ne'] using this
  ·have:=hO hPB hU P' sβ sF Hz cF (c:=-m) (λi s hs=>by
    rw[e1 hs,← Bw];exact C1 (mul_self_nonneg _) (pos hs)) hs
   simpa[e1 hs,hm] using this
 refine hx h U (λi=>⟨(hU i).1,HQ i,λs hs=>hs.1⟩) λi s hs v=>?_;have hD:=(hPB.2.2.2.2 (j i)).2 i s ((hU i).2 hs) hs.2;have hl:=Hk (D:=fderiv ℂ (λz k=>pl B i (G i k) z) (B i s)) hD.2
  (Hb (λq=>pl B i (F i q)) (B i s) (0,1)) λq=>by
  have h4:=(Hn (fG i s hs) (fF i s hs)).2.mp (h0 hs) (j i,q) (0,1);have h5 v:Hb (λq=>pl B i (G i q)) (B i s) (j i,q) v =
   fderiv ℂ (λz k=>pl B i (G i k) z) (B i s) v q:=by
   have:pl B i (G i (j i)) =ᶠ[𝓝 (B i s)] λ_=>1:=by
    filter_upwards[h9 ((hU i).2 hs) ((hU i).1.mem_nhds hs)] with z hz using Kk hz.2
   refine Eq.trans ?_ (A4 (λM=>M v) (hasFDerivAt_pi'.mp hD.1.hasFDerivAt q).fderiv);simp[Hb,this.fderiv_eq,this.eq_of_nhds];rfl
  rw[h5,h5] at h4;linear_combination -h4
 have h7:pl B i (h.f₀ i) (B i s)*fderiv ℂ (pl B i (h.f₁ i)) (B i s) v -
  pl B i (h.f₁ i) (B i s)*fderiv ℂ (pl B i (h.f₀ i)) (B i s) v=0:=A4 (λM=>M v) hl;rw[el hs,el hs] at h7;linear_combination h7
end MA
end
export MA (zD)
section
open Set Filter Topology Metric MeasureTheory
open scoped Manifold ContDiff ComplexConjugate
namespace MB
noncomputable def ck (y:ℂ):ℂ:=((Real.pi:ℂ)*y)⁻¹
noncomputable def cT (g:ℂ->ℂ) (z:ℂ):ℂ:=∫ y,ck y*g (z-y)
lemma Hp (y:ℂ):‖ck y‖=Real.pi⁻¹*‖y‖⁻¹:=by
 simp[ck,BU Real.pi_pos,Ct]
lemma KG:Dh ck volume:=by
 unfold ck;exact (Fc.mul Ns).inv.aestronglyMeasurable
lemma Hz (R:ℝ):Bd ck (Ah 0 R):=by
 have h1:Bu (λy:ℂ=>(Iio R).indicator (λr:ℝ=>r⁻¹) ‖y‖):=by
  rw[integrable_fun_norm_addHaar (E:=ℂ) volume (f:=(Iio R).indicator (λr:ℝ=>r⁻¹))];have h2:Bd (λ_:ℝ=>(1:ℝ)) (Ioo 0 R):=by simp
  refine IntegrableOn.congr_fun (f:=(Iio R).indicator λ_=>(1:ℝ)) ?_ ?_ EM
  ·rw[Bd,Do Mn,Bd,
    Oe Mn];refine h2.mono_set ?_;rintro x ⟨hx,QO⟩;exact ⟨QO,hx⟩
  ·intro x hx;have QO:x≠0:=(LL.mp hx).ne';by_cases h:x< R <;> simp[indicator,h,QO,Fa]
 rw[← Do CX];refine (h1.const_mul Real.pi⁻¹).mono' (KG.indicator CX) (DD _ λy=>?_);by_cases h:‖y‖< R <;> simp[indicator,h,Hp]
lemma HG:LocallyIntegrable ck volume:=λx=>
 ⟨Ah 0 (‖x‖+1),Ag.mem_nhds (by simp),Hz _⟩
lemma HF {g h:ℂ->ℂ} {z:ℂ} (hg:Aa ℝ g z) (hh:Aa ℝ h z) :
 zX (λy=>g y+h y) z=zX g z+zX h z:=by
 simp only[zX,fderiv_fun_add hg hh,G0];ring
lemma He {g h:ℂ->ℂ} {z:ℂ} (hg:Aa ℝ g z) (hh:Aa ℝ h z) :
 zX (λy=>g y-h y) z=zX g z-zX h z:=by
 simp only[zX,Nd hg hh,M0];ring
lemma H0 {g h:ℂ->ℂ} {z:ℂ} (hg:Aa ℝ g z) (hh:Aa ℝ h z) :
 zX (λy=>g y*h y) z=g z*zX h z+h z*zX g z:=by
 simp only[zX,Nf hg hh,G0,Fu,
  AH];ring
lemma h6 {g h:ℂ->ℂ} {z:ℂ} (Qw:g =ᶠ[𝓝 z] h):zX g z=zX h z:=by
 simp only[zX,Qw.fderiv_eq]
lemma hP {g:ℂ->ℂ} {z:ℂ} (hg:Aa ℂ g z):zX g z=0:=by
 have h:=(BE.mp hg).2;rw[zX,h,AH,← Bw,Da];ring
lemma Hg {g:ℂ->ℂ} {z:ℂ} (hg:Aa ℝ g z) (h:zX g z=0) :
 Aa ℂ g z:=by
 refine BE.mpr ⟨hg,?_⟩;have h2:fderiv ℝ g z 1+Aq*fderiv ℝ g z Aq=0:=by
  rw[zX,div_eq_zero_iff] at h;simpa using h
 rw[AH];linear_combination (-Aq)*h2+fderiv ℝ g z Aq*Da
lemma H8 {g T:ℂ->ℂ} {z:ℂ} (hg:Aa ℝ g (T z))
 (hT:Aa ℂ T z) :
 zX (λy=>g (T y)) z=zX g (T z)*conj (deriv T z):=by
 have h1:AF T ((BQ ℂ (deriv T z)).restrictScalars ℝ) z:=
  hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ;have h2:=(hg.hasFDerivAt.comp z h1).fderiv;have h3:∀ v:ℂ,fderiv ℝ (λy=>g (T y)) z v=fderiv ℝ g (T z) (v*deriv T z):=by
  intro v;change fderiv ℝ (g∘ T) z v=_;rw[h2];simp
 have h4:∀ v:ℂ,fderiv ℝ g (T z) v=v.re*fderiv ℝ g (T z) 1+v.im*fderiv ℝ g (T z) Aq:=by
  intro v;conv_lhs=>rw[show v=v.re•(1:ℂ)+v.im•Aq by
   simp[Gy]]
  rw[Gf,BW,BW];simp
 rw[zX,h3,h3,h4 (1*_),h4 (Aq*_),zX];have h5:conj (deriv T z)=(deriv T z).re-(deriv T z).im*Aq:=by
  apply DG <;> simp
 rw[h5];simp only[CD,C3,BR,DA,DB,AW,Ls,
  D1,Complex.ofReal_neg];linear_combination ((((deriv T z).im:ℂ)*fderiv ℝ g (T z) Aq)/2)*Da
lemma h8 {g:ℂ->ℂ} {s:Set ℂ} (hs:Av s) (hg:B3 ℝ ∞ g s) :
 B3 ℝ ∞ (zX g) s:=by
 have h:B3 ℝ ∞ (fderiv ℝ g) s:=hg.fderiv_of_isOpen hs (by simp);exact ((h.clm_apply BJ).add
  (BJ.mul (h.clm_apply BJ))).div_const 2
lemma Hv {g:ℂ->ℂ}:B1 (zX g)⊆B1 g:=by
 refine GS (λz hz=>?_) (EN g);by_contra h;apply hz;have h2:g =ᶠ[𝓝 z] λ_=>0:=Gd.mp h;rw[h6 h2];simp[zX]
lemma H5 {g:ℂ->ℂ} (hg:Bn ℝ 1 g) (hc:A8 g) (z:ℂ) :
 ∫ y,ck y*zX g (z-y)=g z:=by
 set e:ℝ->ℂ:=λθ=>Real.cos θ+Real.sin θ*Aq with he;have Je:A0 e:=by fun_prop
 have Jt:∀ θ,‖e θ‖=1:=λθ=>by
  have:=CV θ;rwa [Complex.exp_mul_I,← Mc,← Ma] at this
 have Jo:∀ θ,AT e (Aq*e θ) θ:=λθ=>by
  have h1:=(Real.hasDerivAt_cos θ).ofReal_comp.add
   ((Real.hasDerivAt_sin θ).ofReal_comp.mul_const Aq);refine h1.congr_deriv ?_;simp only[he];push_cast;linear_combination (-(L4 θ))*Da
 set L:ℝ× ℝ->(ℂ→L[ℝ] ℂ):=λp=>fderiv ℝ g (z-p.1*e p.2) with hL;have J5:A0 L:=
  (hg.continuous_fderiv Br).comp (by fun_prop);set Hs:ℝ× ℝ->ℂ:=λp=>L p (e p.2) with HT;set K1:ℝ× ℝ->ℂ:=λp=>L p (Aq*e p.2) with Ky;have Kb:A0 Hs:=J5.clm_apply (Je.comp Be);have Kc:A0 K1:=J5.clm_apply (Ap.mul (Je.comp Be));obtain ⟨R,hR⟩:=hc.isCompact.isBounded.subset_closedBall z;have HX:∀ r θ:ℝ,0< r→ R< r→ z-r*e θ∉B1 g:=λr θ h0 hr Hm=>by
  have:=hR Hm;rw[Bo,Ay] at this;simp[Jt,BU h0] at this;linarith
 have Y2:∀ r θ:ℝ,0< r→ R< r→ L (r,θ)=0:=λr θ h0 hr=>by
  have:=Gd.mp (HX r θ h0 hr);simp only[hL];rw[this.fderiv_eq];simp
 have K3:∀ G:ℝ× ℝ->ℂ,A0 G->(∀ r θ:ℝ,0< r→ R< r→ G (r,θ)=0)→
  Bd G (Ioi (0:ℝ)×ˢ Ioo (-Real.pi) Real.pi):=λG Q9 JC=>by
  have h1:Bd G (Icc (0:ℝ) R×ˢ Icc (-Real.pi) Real.pi):=
   Q9.continuousOn.integrableOn_compact (C0.prod C0);refine h1.of_forall_sdiff_eq_zero (EM.prod Mm) ?_;rintro ⟨r,θ⟩ ⟨⟨h0,h1⟩,h2⟩;refine JC r θ h0 ?_;by_contra h;exact h2 ⟨⟨(LL.mp h0).le,IS.mp h⟩,Ioo_subset_Icc_self h1⟩
 have KR:=K3 Hs Kb λr θ h0 hr=>by simp[HT,Y2 r θ h0 hr]
 have KW:=K3 K1 Kc λr θ h0 hr=>by simp[Ky,Y2 r θ h0 hr]
 have Ql:∫ p in Ioi (0:ℝ)×ˢ Ioo (-Real.pi) Real.pi,Hs p=2*Real.pi*g z:=by
  have a4:∫ p in Ioi (0:ℝ)×ˢ Ioo (-Real.pi) Real.pi,Hs p =
   ∫ θ in Ioo (-Real.pi) Real.pi,∫ r in Ioi (0:ℝ),Hs (r,θ):=by
   rw[EJ,← Io];exact integral_prod_symm _ (by
    rw[Io,← EJ];exact KR)
  have JZ:∀ θ:ℝ,∫ r in Ioi (0:ℝ),Hs (r,θ)=g z:=λθ=>by
   have hd:∀ r:ℝ,AT (λr:ℝ=>-g (z-r*e θ)) (Hs (r,θ)) r:=λr=>by
    have h1:AT (λr:ℝ=>z-(r:ℂ)*e θ) (-(e θ)) r:=by
     simpa using ((Cr r).ofReal_comp.mul_const (e θ)).const_sub z
    have h2:=((hg.differentiable Br) (z-r*e θ)).hasFDerivAt.comp_hasDerivAt r h1;refine h2.neg.congr_deriv ?_;simp[HT,hL]
   have Hl:A0 λr:ℝ=>Hs (r,θ):=Kb.comp (by fun_prop);have QK:Bd (λr:ℝ=>Hs (r,θ)) (Ioi 0):=by
    refine (Hl.continuousOn.integrableOn_compact (C0 (a:=(0:ℝ)) (b:=R))).of_forall_sdiff_eq_zero
     EM ?_;rintro r ⟨h0,h2⟩;have hr:R< r:=by
     by_contra h;exact h2 ⟨(LL.mp h0).le,IS.mp h⟩
    simp[HT,Y2 r θ h0 hr]
   have K0:BM (λr:ℝ=>-g (z-r*e θ)) EY (𝓝 0):=by
    refine D8.congr' ?_;filter_upwards[GK (max R 0)] with r hr;rw[AB
     (HX r θ (E7 (NE _ _) hr) (E7 (NW _ _) hr))];simp
   have:=integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
    (λr _=>hd r) QK K0;rw[this];simp
  rw[a4];simp only[JZ];rw[LO];simp[Real.volume_real_Ioo_of_le (by linarith[Real.pi_pos]:-Real.pi≤ Real.pi)];left;ring
 have Qr:∫ p in Ioi (0:ℝ)×ˢ Ioo (-Real.pi) Real.pi,K1 p=0:=by
  rw[EJ,setIntegral_prod _ (by rw[← EJ];exact KW)];refine IL λr hr=>?_;have KT:(r:ℂ)≠0:=by exact_mod_cast (LL.mp hr).ne'
  have hd:∀ θ:ℝ,AT (λθ:ℝ=>-(r:ℂ)⁻¹*g (z-r*e θ)) (K1 (r,θ)) θ:=λθ=>by
   have h1:AT (λθ:ℝ=>z-(r:ℂ)*e θ) (-((r:ℂ)*(Aq*e θ))) θ:=
    ((Jo θ).const_mul (r:ℂ)).const_sub z;have h2:=((hg.differentiable Br) (z-r*e θ)).hasFDerivAt.comp_hasDerivAt θ h1;refine (h2.const_mul (-(r:ℂ)⁻¹)).congr_deriv ?_;have h3:-((r:ℂ)*(Aq*e θ))=(-r)•(Aq*e θ):=by simp
   rw[h3,BW,Co];simp only[Ky,hL];push_cast;field_simp
  have Hl:A0 λθ:ℝ=>K1 (r,θ):=Kc.comp (by fun_prop);rw[← integral_Ioc_eq_integral_Ioo,← Gv (by linarith[Real.pi_pos]),
   ET (λθ _=>hd θ) (Hl.intervalIntegrable _ _)];simp[he]
 rw[← Complex.integral_comp_polarCoord_symm];have Qj:∀ p∈Ioi (0:ℝ)×ˢ Ioo (-Real.pi) Real.pi,
  p.1•(ck (FZ.symm p)*zX g (z-FZ.symm p)) =
  (2*Real.pi:ℂ)⁻¹*(Hs p+Aq*K1 p):=by
  rintro ⟨r,θ⟩ ⟨hr,-⟩;have KT:(r:ℂ)≠0:=by exact_mod_cast (LL.mp hr).ne'
  have Qv:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have Yw:FZ.symm (r,θ)=r*e θ:=by
   rw[Complex.polarCoord_symm_apply]
  have Jq:e θ*(Real.cos θ-Real.sin θ*Aq)=1:=by
   have:=Complex.sin_sq_add_cos_sq θ;simp only[he];push_cast;linear_combination this-L4 θ^2*Da
  have KM:(e θ)⁻¹=Real.cos θ-Real.sin θ*Aq:=Ic Jq;have h4:∀ v:ℂ,L (r,θ) v=v.re*L (r,θ) 1+v.im*L (r,θ) Aq:=by
   intro v;conv_lhs=>rw[show v=v.re•(1:ℂ)+v.im•Aq by simp[Gy]]
   rw[Gf,BW,BW];simp
  have a9:(e θ).re=Real.cos θ:=by
   simp only[he,CS,Cq,C3,BR,Cz,Cf,DA,DB];ring
  have him:(e θ).im=Real.sin θ:=by
   simp only[he,CS,Cq,C3,BR,Cz,Cf,DA,DB];ring
  have Yg:(Aq*e θ).re=-Real.sin θ:=by
   simp only[he,CS,Cq,C3,BR,Cz,Cf,DA,DB];ring
  have Yi:(Aq*e θ).im=Real.cos θ:=by
   simp only[he,CS,Cq,C3,BR,Cz,Cf,DA,DB];ring
  have Qm:zX g (z-r*e θ)=(L (r,θ) 1+Aq*L (r,θ) Aq)/2:=rfl;simp only[HT,Ky];rw[Yw,Qm,h4 (e θ),h4 (Aq*e θ),a9,him,Yg,Yi,ck,NB,NB,KM,
   Co];push_cast;field_simp;linear_combination (-(L (r,θ) Aq*L4 θ))*Da
 change ∫ p in Ioi (0:ℝ)×ˢ Ioo (-Real.pi) Real.pi,_=_;rw[AR (EM.prod Mm) Qj,BS,
  Dg KR (KW.const_mul _),BS,Ql,Qr];have Qv:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 field_simp;ring
lemma H1 {g:ℂ->ℂ} (hg:Bn ℝ ∞ g) (hc:A8 g) :
 Bn ℝ ∞ (cT g):=
 hc.contDiff_convolution_right (L:=DE ℝ ℂ) (n:=⊤) HG hg
lemma Ha {g:ℂ->ℂ} (hg:Bn ℝ ∞ g) (hc:A8 g) (z:ℂ) :
 zX (cT g) z=g z:=by
 have Yc:Bn ℝ 1 g:=hg.of_le (by simp);have h:=hc.hasFDerivAt_convolution_right (L:=DE ℝ ℂ) HG Yc z;have J7:A8 (fderiv ℝ g):=hc.fderiv ℝ;have Jk:A0 (fderiv ℝ g):=Yc.continuous_fderiv Br;have h2:∀ v:ℂ,fderiv ℝ (cT g) z v=∫ y,ck y*fderiv ℝ g (z-y) v:=λv=>by
  have:fderiv ℝ (cT g) z=_:=h.fderiv;rw[this,convolution_precompR_apply _ HG J7 Jk];rfl
 have hi:∀ v:ℂ,Bu λy=>ck y*fderiv ℝ g (z-y) v:=λv=>by
  have KX:A8 λa=>fderiv ℝ g a v:=
   J7.comp_left (g:=λl:ℂ→L[ℝ] ℂ=>l v) (by simp);exact (KX.convolutionExists_right (DE ℝ ℂ) HG
   (Jk.clm_apply Ap) z)
 rw[← H5 Yc hc z,zX,h2,h2,← BS,
  ← Dg (hi _) ((hi _).const_mul _),← LR];congr 1;ext y;simp only[zX];ring
noncomputable def Hk (ρ:ℝ) (y:ℂ):ℝ:=(Ah (0:ℂ) ρ).indicator (λy=>‖ck y‖) y
lemma Hn (ρ:ℝ):Bu (Hk ρ):=
 (Do CX).mpr (Hz ρ).norm
lemma H2 (ρ:ℝ) (y:ℂ):0≤ Hk ρ y:=NJ (λ_ _=>A2 _) _
lemma HZ {ε:ℝ} (hε:0<ε):∃ ρ > 0,∫ y,Hk ρ y<ε:=by
 have h:=tendsto_setIntegral_of_antitone (μ:=volume) (f:=λy=>‖ck y‖)
  (s:=λn:ℕ=>Ah (0:ℂ) (1/((n:ℝ)+1))) (λ_=>CX)
  (λm n aC=>Ar (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ aC)))
  ⟨0,(Hz _).norm⟩;have h0:∫ y in ⋂ n:ℕ,Ah (0:ℂ) (1/((n:ℝ)+1)),‖ck y‖=0:=by
  refine setIntegral_measure_zero _ (LP (t:={0}) (λy hy=>?_) (by simp));by_contra HV;obtain ⟨n,hn⟩:=exists_nat_one_div_lt (AL.mpr HV);have:=mem_iInter.mp hy n;rw[A1] at this;linarith
 rw[h0] at h;obtain ⟨n,hn⟩:=(h.eventually (Eg hε)).exists;refine ⟨1/((n:ℝ)+1),by positivity,?_⟩;unfold Hk;rwa [L1 CX]
lemma HC {g:ℂ->ℂ} (hg:A0 g) (hc:A8 g) (z:ℂ) :
 Bu λx=>ck (z-x)*g x:=by
 have h:Bu λy=>ck y*g (z-y):=
  hc.convolutionExists_right (DE ℝ ℂ) HG hg z;simpa using h.comp_sub_left z
lemma HP {g:ℂ->ℂ} (z:ℂ):cT g z=∫ x,ck (z-x)*g x:=by
 rw[cT,← Ed _ volume z];simp
lemma HL {g:ℂ->ℂ} {c:ℂ} {R:ℝ} (h:∀ x,x∉Al c R→ g x=0) :
 A8 g:=
 Bl (isCompact_closedBall c R) h
lemma K6 (c:ℂ) (R:ℝ):∃ K > 0,∀ (g:ℂ->ℂ) (M:ℝ),A0 g→
 (∀ x,‖g x‖≤ M)->(∀ x,x∉Al c R→ g x=0)→
 ∀ z∈Al c R,‖cT g z‖≤ K*M:=by
 refine ⟨(∫ y,Hk (2*R+1) y)+1,by
  have:=GY (μ:=volume) (f:=Hk (2*R+1)) (H2 _);linarith[this],?_⟩
 intro g M hg hM hs z hz;have QT:0≤ M:=(A2 _).trans (hM 0);have h1:‖cT g z‖≤∫ y,Hk (2*R+1) y*M:=by
  refine FA ((Hn _).mul_const M) (DD _ λy=>?_);by_cases hy:z-y∈Al c R
  ·have Ka:y∈Ah (0:ℂ) (2*R+1):=by
    rw[Bo,Ay] at hy hz;rw[A1]
    calc ‖y‖=‖(z-c)-(z-y-c)‖:=by congr 1;ring
     _≤‖z-c‖+‖z-y-c‖:=By _ _
     _<2*R+1:=by linarith
   rw[Bi,Hk,indicator_of_mem Ka];exact D0 (hM _) (A2 _)
  ·rw[hs _ hy,BG,BH];exact C1 (H2 _ _) QT
 rw[FQ] at h1;nlinarith
lemma KJ (c:ℂ) (R:ℝ) {η M:ℝ} (hη:0<η) (hM:0< M):∃ δ > 0,∀ g:ℂ->ℂ,
 A0 g->(∀ x,‖g x‖≤ M)->(∀ x,x∉Al c R→ g x=0)→
 ∀ z z':ℂ,Dm z z'<δ→‖cT g z-cT g z'‖≤η:=by
 obtain ⟨ρ',YZ,Qp⟩:=HZ (ε:=η/(3*M)) (by positivity);set ρ:=ρ'/2 with hρ;have Yr:0<ρ:=by positivity
 have Jc:∀ y,Hk ρ y≤ Hk ρ' y:=λy=>
  indicator_le_indicator_of_subset (Ar (by linarith)) (λ_=>A2 _) y;set v:=volume.real (Al c R) with hv;have aF:0≤ v:=measureReal_nonneg;refine ⟨min (ρ/2) (η/(3*M)/(2/ρ^2*(v+1))),by positivity,?_⟩;intro g hg JS hs z z' Qk;have J8:Dm z z'<ρ/2:=Ib Qk (Bg _ _);have Ju:Dm z z'*(2/ρ^2*(v+1))≤η/(3*M):=
  (le_div_iff₀ (by positivity)).mp (Qk.le.trans (AM _ _));have hc:=HL hs;rw[HP,HP,← LQ (HC hg hc z) (HC hg hc z')];set H:ℂ->ℝ:=λx=>(Hk ρ' (z-x)+Hk ρ' (z'-x)+
  (Al c R).indicator (λ_=>Dm z z'*(2/ρ^2)) x)*M with hH;have QU:Bu ((Al c R).indicator λ_:ℂ=>Dm z z'*(2/ρ^2)):=by
  rw[Do I2];exact integrableOn_const (isCompact_closedBall c R).measure_lt_top.ne
 have Qs:=(Hn ρ').comp_sub_left z;have QR:=(Hn ρ').comp_sub_left z';have a8:Bu H:=((Qs.add QR).add QU).mul_const M;have hb:‖∫ x,(ck (z-x)*g x-ck (z'-x)*g x)‖≤∫ x,H x:=by
  refine FA a8 (DD _ λx=>?_);have aG:=H2 ρ' (z-x);have aL:=H2 ρ' (z'-x);by_cases hx:x∈Al c R
  ·rw[← Gc,Bi];refine CW ?_ (JS x) (A2 _) (by
    rw[indicator_of_mem hx];positivity)
   rw[indicator_of_mem hx];by_cases h1:‖z-x‖<ρ
   ·have h2:‖z'-x‖<ρ':=by
     calc ‖z'-x‖=‖(z-x)-(z-z')‖:=by congr 1;ring
      _≤‖z-x‖+‖z-z'‖:=By _ _
      _<ρ':=by rw[Ay] at J8;linarith
    have e1:Hk ρ' (z-x)=‖ck (z-x)‖:=
     indicator_of_mem (A1.mpr (by linarith)) _;have e2:Hk ρ' (z'-x)=‖ck (z'-x)‖:=indicator_of_mem (A1.mpr h2) _;rw[e1,e2];have:0≤ Dm z z'*(2/ρ^2):=by positivity
    linarith[By (ck (z-x)) (ck (z'-x))]
   ·push Not at h1;have h2:ρ/2≤‖z'-x‖:=by
     have:‖z-x‖≤‖z'-x‖+‖z-z'‖:=by
      calc ‖z-x‖=‖(z'-x)+(z-z')‖:=by congr 1;ring
       _≤_:=BC _ _
     rw[Ay] at J8;linarith
    have n1:z-x≠0:=AL.mp (by linarith);have n2:z'-x≠0:=AL.mp (by linarith);have Qv:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
    have e:ck (z-x)-ck (z'-x)=(z'-z)*(Real.pi:ℂ)⁻¹*((z-x)⁻¹*(z'-x)⁻¹):=by
     rw[ck,ck];field_simp;ring
    have h3:‖z-x‖⁻¹*‖z'-x‖⁻¹≤2/ρ^2:=by
     have a1:‖z-x‖⁻¹≤ρ⁻¹:=EO Yr h1;have a2:‖z'-x‖⁻¹≤(ρ/2)⁻¹:=EO (by positivity) h2
     calc _≤ρ⁻¹*(ρ/2)⁻¹:=CW a1 a2 (by positivity) (by positivity)
      _=_:=by field_simp
    have h4:‖ck (z-x)-ck (z'-x)‖≤ Dm z z'*(2/ρ^2):=by
     rw[e,Bi,Bi,Bi,D2,D2,D2,Gz,Ay];have hp:‖(Real.pi:ℂ)‖⁻¹≤1:=by
      rw[AU,Real.norm_of_nonneg Real.pi_pos.le];exact DC (by linarith[Real.pi_gt_three])
     refine CW ?_ h3 (by positivity) (A2 _);exact Fk (A2 _) hp
    linarith
  ·rw[hs x hx];simp only[BG,CF,BH,hH,AG hx,CP];positivity
 refine hb.trans ?_;have YQ:∫ x,H x=((∫ y,Hk ρ' y)+(∫ y,Hk ρ' y)+v*(Dm z z'*(2/ρ^2)))*M:=by
  rw[hH,FQ,
   Dg (f:=λa=>Hk ρ' (z-a)+Hk ρ' (z'-a)) (Qs.add QR) QU,Dg Qs QR,
   Ed (Hk ρ') volume z,Ed (Hk ρ') volume z',
   L1 I2,LO,AH]
 rw[YQ];have h5:v*(Dm z z'*(2/ρ^2))≤η/(3*M):=by
  refine le_trans ?_ Ju;have:0≤ Dm z z'*(2/ρ^2):=by positivity
  nlinarith
 calc _≤(η/(3*M)+η/(3*M)+η/(3*M))*M:=by
       refine E4 ?_ hM.le;linarith
  _=η:=by field_simp;ring
lemma hQ {g:ℂ->ℂ} (hg:Bn ℝ 1 g) (hc:A8 g) (v:ℂ) :
 Bu (λz=>fderiv ℝ g z v):=
 ((hg.continuous_fderiv Br).clm_apply Ap).integrable_of_hasCompactSupport
  ((hc.fderiv ℝ).comp_left (g:=λl:ℂ→L[ℝ] ℂ=>l v) (by simp))
lemma hJ {g:ℂ->ℂ} (hg:Bn ℝ 1 g) (hc:A8 g) (v:ℂ) :
 ∫ z,fderiv ℝ g z v=0:=by
 have h:=C8 (μ:=volume)
  (f:=λ_:ℂ=>(1:ℂ)) (g:=g) (v:=v)
  (by simp) (by simpa using hQ hg hc v)
  (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
  (λx _=>Ak _) (λx _=>hg.differentiable Br x);simpa using h
lemma H3 {g:ℂ->ℂ} (hg:Bn ℝ 1 g) (hc:A8 g) :
 ∫ z,zX g z=0:=by
 simp only[zX];rw[LR,Dg (hQ hg hc 1) ((hQ hg hc _).const_mul _),
  BS,hJ hg hc,hJ hg hc];simp
lemma H4 {T K:Set ℂ} (hT:Av T) (hK:Bq K) (KF:K⊆T)
 {h:ℂ->ℂ} (hh:B3 ℝ ∞ h T) (h0:∀ z∈T,z∉K→ h z=0) :
 ∫ z in T,zX h z=0:=by
 set g:ℂ->ℂ:=T.indicator h with hg;have YV:∀ z,z∉K→ g z=0:=λz hz=>by
  by_cases h1:z∈T
  ·rw[hg,indicator_of_mem h1];exact h0 z h1 hz
  ·rw[hg,AG h1]
 have Ki:∀ z∈T,g =ᶠ[𝓝 z] h:=λz hz=>by
  filter_upwards[hT.mem_nhds hz] with y hy;exact indicator_of_mem hy h
 have J1:∀ z,z∉T→ g =ᶠ[𝓝 z] λ_=>0:=λz hz=>by
  filter_upwards[hK.isClosed.isOpen_compl.mem_nhds (λh'=>hz (KF h'))] with y hy;exact YV y hy
 have KQ:Bn ℝ ∞ g:=by
  refine Cw.mpr λz=>?_;by_cases hz:z∈T
  ·exact (hh.contDiffAt (hT.mem_nhds hz)).congr_of_eventuallyEq (Ki z hz)
  ·exact AC.congr_of_eventuallyEq (J1 z hz)
 have h1:=H3 (KQ.of_le (by simp)) (Bl hK YV);have h2:∫ z in T,zX g z=∫ z,zX g z:=
  Bz λz hz=>by
   rw[h6 (J1 z hz)];simp[zX]
 rw[← h1,← h2];exact AR hT.measurableSet λz hz=>(h6 (Ki z hz)).symm
lemma KB {k ψ:ℂ->ℂ} (hk:Bu k) {c:ℂ} {R:ℝ}
 (a5:∀ x,x∉Al c R→ k x=0) (hψ:Bn ℝ ∞ ψ) (HJ:A8 ψ) :
 ∫ x,k x*cT ψ x=-∫ y,ψ y*∫ x,ck (y-x)*k x:=by
 obtain ⟨Rψ,YI⟩:=HJ.isCompact.isBounded.subset_closedBall 0;obtain ⟨Mψ,QL⟩:=hψ.continuous.bounded_above_of_compact_support HJ;have YO:∀ y,y∉Al 0 Rψ→ψ y=0:=λy hy=>
  AB λh=>hy (YI h);set ρ:=‖c‖+R+Rψ+1 with hρ;set f:ℂ->ℂ->ℂ:=λx y=>k x*(ck (x-y)*ψ y) with hf;have JF:∀ x y,‖f x y‖≤‖k x‖*(Hk ρ (x-y)*Mψ):=λx y=>by
  have aI:0≤ Hk ρ (x-y):=NJ (λ_ _=>A2 _) _;have QT:0≤ Mψ:=(A2 _).trans (QL 0);by_cases hx:x∈Al c R
  ·by_cases hy:y∈Al 0 Rψ
   ·have Jp:x-y∈Ah (0:ℂ) ρ:=by
     rw[Bo,Ay] at hx;rw[Bo,GP] at hy;rw[A1]
     calc ‖x-y‖≤‖x‖+‖y‖:=By _ _
      _≤(‖x-c‖+‖c‖)+‖y‖:=by gcongr;exact norm_le_norm_sub_add x c
      _<ρ:=by linarith
    simp only[hf,Hk,indicator_of_mem Jp,Bi];gcongr;exact QL y
   ·simp only[hf,YO y hy,BG,BH];positivity
  ·simp only[hf,a5 x hx,AW,BH];positivity
 have Qn:LU λp:ℂ× ℂ=>ck (p.1-p.2):=by
  unfold ck;exact (Fc.mul (measurable_fst.sub measurable_snd)).inv
 have HE:Dh (Function.uncurry f) (volume.prod volume):=by
  have h1:Dh (λp:ℂ× ℂ=>k p.1) (volume.prod volume):=
   hk.aestronglyMeasurable.comp_fst;have h2:Dh (λp:ℂ× ℂ=>ψ p.2) (volume.prod volume):=
   (hψ.continuous.comp Be).aestronglyMeasurable;exact h1.mul (Qn.aestronglyMeasurable.mul h2)
 set CJ:=∫ y,Hk ρ y with aK;have K3:Bu (Function.uncurry f) (volume.prod volume):=by
  refine (integrable_prod_iff HE).mpr ⟨DD _ λx=>?_,?_⟩
  ·exact (HC hψ.continuous HJ x).const_mul (k x)
  ·refine (hk.norm.mul_const (CJ*Mψ)).mono' HE.norm.integral_prod_right'
    (DD _ λx=>?_);rw[Real.norm_of_nonneg (GY λy=>A2 _)]
   calc ∫ y,‖f x y‖≤∫ y,‖k x‖*(Hk ρ (x-y)*Mψ):=
         integral_mono ((HC hψ.continuous HJ x).const_mul (k x)).norm
          ((((Hn ρ).comp_sub_left x).mul_const Mψ).const_mul _) (λy=>JF x y)
    _=‖k x‖*(CJ*Mψ):=by
     rw[BS,FQ,Ed (Hk ρ) volume x]
 have QP:=integral_integral_swap K3;have hL:∫ x,k x*cT ψ x=∫ x,∫ y,f x y:=by
  congr 1;funext x;rw[HP,← BS]
 have hR:∀ y,∫ x,f x y=-(ψ y*∫ x,ck (y-x)*k x):=λy=>by
  rw[← BS,← integral_neg];congr 1;funext x;have:ck (x-y)=-ck (y-x):=by
   simp only[ck,show x-y=-(y-x) by ring,mul_neg,inv_neg]
  simp only[hf,this];ring
 rw[hL,QP];simp only[hR,integral_neg]
lemma Hu {k:ℂ->ℂ} (hk:Bu k) {c:ℂ} {R:ℝ} (hR:0< R)
 (QW:∀ x∈Ah c R,k x=0) :
 Ac ℂ (λy=>∫ x,ck (y-x)*k x) (Ah c (R/2)):=by
 intro Kf QN;set s:=Ah c (3*R/4) with hs;have Jl:s∈𝓝 Kf:=Ag.mem_nhds (Ar (by linarith) QN);have KD:∀ y∈s,∀ x,k x≠0→ R/4≤‖y-x‖:=λy hy x hx=>by
  have aM:R≤ Dm x c:=by
   by_contra h';exact hx (QW x (Ci.mpr (not_le.mp h')))
  rw[Ci] at hy;have:=FU x y c;rw[Gz x y,Ay y x] at this;linarith
 have KM:∀ y∈s,∀ x,k x≠0→‖y-x‖⁻¹≤4/R:=λy hy x hx=>
  calc ‖y-x‖⁻¹≤(R/4)⁻¹:=EO (by positivity) (KD y hy x hx)
   _=4/R:=by field_simp
 have Jv:∀ y∈s,∀ x,‖ck (y-x)*k x‖≤(Real.pi⁻¹*(4/R))*‖k x‖:=λy hy x=>by
  by_cases hx:k x=0
  ·simp[hx]
  ·rw[Bi,Hp];exact E4 (D0 (KM y hy x hx) (by positivity))
    (A2 _)
 have Qn:∀ y,LU λx:ℂ=>ck (y-x):=λy=>by
  unfold ck;exact (Fc.mul (Fc.sub Ns)).inv
 have HE:∀ y,Dh (λx=>ck (y-x)*k x):=λy=>
  (Qn y).aestronglyMeasurable.mul hk.aestronglyMeasurable;set F':ℂ->ℂ->ℂ:=λy x=>-(Real.pi:ℂ)*ck (y-x)^2*k x with QX;have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
  (F:=λy x=>ck (y-x)*k x) (x₀:=Kf) (F':=F')
  (bound:=λx=>Real.pi*(Real.pi⁻¹*(4/R))^2*‖k x‖) Jl
  (Bc HE)
  ((hk.norm.const_mul _).mono' (HE Kf) (DD _ λx=>Jv Kf (mem_of_mem_nhds Jl) x))
  ((aestronglyMeasurable_const.mul ((Qn Kf).aestronglyMeasurable.pow 2)).mul
   hk.aestronglyMeasurable)
  (DD _ λx y hy=>by
   by_cases hx:k x=0
   ·simp[QX,hx]
   ·simp only[QX,Bi,Ge,E3,Hp,AU,
     Real.norm_of_nonneg Real.pi_pos.le];have h1:=KM y hy x hx;gcongr)
  (hk.norm.const_mul _)
  (DD _ λx y hy=>by
   by_cases hx:k x=0
   ·simp only[QX,hx,BG];exact DY _ _
   ·have Yv:y-x≠0:=λh0=>by
     have:=KD y hy x hx;rw[h0,BH] at this;linarith
    have Qv:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
    have h1:AT (λy=>(Real.pi:ℂ)*(y-x)) (Real.pi) y:=by
     simpa using ((Cr y).sub_const x).const_mul (Real.pi:ℂ)
    have h2:=(h1.inv (B6 Qv Yv)).mul_const (k x);refine h2.congr_deriv ?_;simp only[QX,ck];field_simp)
 exact h.2.differentiableAt.differentiableWithinAt
theorem YM {U:Set ℂ} (hU:Av U) {h:ℂ->ℂ} (hh:La h U)
 (hw:∀ φ:ℂ->ℂ,Bn ℝ ∞ φ→ A8 φ→ B1 φ⊆U→
  ∫ z,h z*zX φ z=0)
 {hW:ℂ} (Kq:hW∈U) :
 ∃ r > 0,∃ g:ℂ->ℂ,Ac ℂ g (Ah hW r)∧∀ᵐ z,z∈Ah hW r→ h z=g z:=by
 obtain ⟨R,Yn,JW⟩:∃ R > 0,Al hW (3*R)⊆U:=by
  obtain ⟨ε,hε,JD⟩:=BV.mem_iff.mp (hU.mem_nhds Kq);exact ⟨ε/3,by positivity,by rwa [Bs _ (by norm_num:(3:ℝ)≠0)]⟩
 let χb:NR hW:=⟨R,2*R,Yn,by linarith⟩
 set χ:ℂ->ℂ:=λz=>(χb z:ℂ) with hχ;have Q8:Bn ℝ ∞ χ:=Cg.contDiff.comp χb.contDiff;have Ke:∀ z,z∉Al hW (2*R)→χ z=0:=λz hz=>by
  have:χb z=0:=AB (by rwa [χb.tsupport_eq]);simp[hχ,this]
 have Yf:A8 χ:=Bl (isCompact_closedBall _ _) Ke;have Qb:B1 χ⊆Al hW (2*R):=
  GS (λz hz=>by_contra λh'=>hz (Ke z h')) EW;have Qe:∀ z∈Ah hW R,zX χ z=0:=λz hz=>by
  have:χ =ᶠ[𝓝 z] λ_=>1:=by
   filter_upwards[Ag.mem_nhds hz] with y hy;simp[hχ,χb.one_of_mem_closedBall (At hy)]
  rw[h6 this];simp[zX]
 have Yx:Al hW (2*R)⊆U:=(Lk (by linarith)).trans JW;have Y3:Bd h (Al hW (2*R)):=
  hh.integrableOn_compact_subset Yx (isCompact_closedBall _ _);have Kw:A0 (zX χ):=by
  have:=h8 F5 Q8.contDiffOn;exact Dc.mp this |>.continuous
 have HI:∀ x,x∉Al hW (2*R)→ zX χ x=0:=λx hx=>
  AB (λh'=>hx (Qb (Hv h')));set k:ℂ->ℂ:=λx=>h x*zX χ x with hk;have Kn:∀ x,x∉Al hW (2*R)→ k x=0:=λx hx=>by
  simp[hk,HI x hx]
 have HO:Bu k:=by
  have h1:Bd k (Al hW (2*R)):=by
   obtain ⟨Cb,Ja⟩:=(isCompact_closedBall hW (2*R)).exists_bound_of_continuousOn
    Kw.continuousOn;refine Y3.mul_continuousOn Kw.continuousOn (isCompact_closedBall _ _)
  exact h1.integrable_of_forall_notMem_eq_zero Kn
 have QW:∀ x∈Ah hW R,k x=0:=λx hx=>by simp[hk,Qe x hx]
 set G:ℂ->ℂ:=λy=>∫ x,ck (y-x)*k x with hG;refine ⟨R/2,by positivity,G,Hu HO Yn QW,?_⟩;have key:∀ ψ:ℂ->ℂ,Bn ℝ ∞ ψ→ A8 ψ→ B1 ψ⊆Ah hW (R/2)→
  ∫ z,ψ z*h z=∫ z,ψ z*G z:=by
  intro ψ hψ HJ QF;set φ:ℂ->ℂ:=λz=>χ z*cT ψ z with hφ;have KL:=H1 hψ HJ;have Yz:Bn ℝ ∞ φ:=Q8.mul KL;have YP:B1 φ⊆U:=
   (IY (Function.support_mul_subset_left _ _)).trans (Qb.trans Yx);have h1:=hw φ Yz (Yf.mul_right) YP;have YB:∀ z,zX φ z=χ z*ψ z+cT ψ z*zX χ z:=λz=>by
   rw[hφ,H0 (Q8.differentiable (by simp) z) (KL.differentiable (by simp) z),
    Ha hψ HJ]
  have Qx:∀ z,χ z*ψ z=ψ z:=λz=>by
   by_cases hz:z∈B1 ψ
   ·have:=QF hz;simp only[hχ];rw[χb.one_of_mem_closedBall (At
     (Ar (by linarith) this))];simp
   ·rw[AB hz,BG]
  simp only[YB,Qx] at h1;have Q0:∀ z,z∉Al hW (2*R)→ψ z=0:=λz hz=>
   AB λh'=>hz (At
    (Ar (by linarith) (QF h')));have Qs:Bu λz=>h z*ψ z:=
   (Y3.mul_continuousOn hψ.continuous.continuousOn (isCompact_closedBall _ _)).integrable_of_forall_notMem_eq_zero
    λz hz=>by simp[Q0 z hz]
  have QR:Bu λz=>h z*(cT ψ z*zX χ z):=
   (Y3.mul_continuousOn (KL.continuous.mul Kw).continuousOn
    (isCompact_closedBall _ _)).integrable_of_forall_notMem_eq_zero
    λz hz=>by simp[HI z hz]
  rw[show (λz=>h z*(ψ z+cT ψ z*zX χ z)) =
   λz=>h z*ψ z+h z*(cT ψ z*zX χ z) by funext z;ring,
   Dg Qs QR] at h1;have h2:∫ z,h z*(cT ψ z*zX χ z)=∫ x,k x*cT ψ x:=by
   congr 1;funext z;simp only[hk];ring
  rw[h2,KB HO Kn hψ HJ] at h1;simp only[Ct (ψ _) (h _)];linear_combination h1
 have Q9:AO G (Ah hW (R/2)):=(Hu HO Yn QW).continuousOn;have K8:Ah hW (R/2)⊆Al hW (2*R):=
  At.trans (Lk (by linarith));have Hi:La (λz=>h z-G z) (Ah hW (R/2)):=
  (hh.mono_set (K8.trans Yx)).sub (Q9.locallyIntegrableOn CX);have KO:=Ag.ae_eq_zero_of_integral_contDiff_smul_eq_zero Hi (λg hg KQ Yj=>by
  have:=key (λz=>(g z:ℂ)) (Cg.contDiff.comp hg)
   (KQ.comp_left Ev) (by
    refine (IY λz hz=>?_).trans Yj;simp only[Function.mem_support,ne_eq,Lg] at hz ⊢;exact hz)
  simp only[Co,Mi];rw[LQ,this,Cd]
  ·have JT:∀ z,z∉Al hW (2*R)→ g z=0:=λz hz=>
    AB λh'=>hz (K8 (Yj h'));have:=(Y3.mul_continuousOn (B2.comp hg.continuous).continuousOn
    (isCompact_closedBall _ _)).integrable_of_forall_notMem_eq_zero
    λz hz=>by simp[JT z hz]
   simpa only[Ct,Function.comp_apply] using this
  ·have Hl:AO (λz=>(g z:ℂ)*G z) (B1 g):=
    ((B2.comp hg.continuous).continuousOn.mul Q9).mono Yj;exact (Hl.integrableOn_compact KQ.isCompact).integrable_of_forall_notMem_eq_zero
    λz hz=>by simp[AB hz])
 filter_upwards[KO] with z hz QV;exact AQ.mp (hz QV)
section Global
variable {E:Type} [Ad E] (C:E→ Ai E ℂ)
def Q3 (F:E->ℂ->ℂ):Prop:=
 (∀ i,AO (F i) (C i).target)∧
 ∀ i j x,x∈(C i).source→ x∈(C j).source→
  F i (C i x)=F j (C j x)*‖deriv (λz=>C j ((C i).symm z)) (C i x)‖^2
structure POU where
 N:ℕ
 c:Fin N→ E
 ρ:Fin N→ E->ℝ
 supp:∀ k,∃ K,Bq K∧K⊆(C (c k)).target∧∀ x,ρ k x≠0→ x∈(C (c k)).symm '' K
 sum:∀ x,∑ k,ρ k x=1
 smooth:∀ k i,B3 ℝ ∞ (λz=>ρ k ((C i).symm z)) (C i).target
 nonneg:∀ k x,0≤ρ k x
variable {C}
noncomputable def POU.int (P:POU C) (F:E->ℂ->ℂ):ℂ:=
 ∑ k,∫ z in (C (P.c k)).target,(P.ρ k ((C (P.c k)).symm z):ℂ)*F (P.c k) z
def Ko (F:E->ℂ->ℂ) (i:E) (K:Set ℂ):Prop:=
 Bq K∧K⊆(C i).target∧
  ∀ j,∀ z∈(C j).target,(C j).symm z∉(C i).symm '' K→ F j z=0
theorem HN [AN E] [A9 E] (hC:zT C):BX (POU C):=by
 let _:Gt ℂ E:=
  { atlas:=M6 C,chartAt:=C,mem_chart_source:=hC.1,chart_mem_atlas:=λx=>⟨x,rfl⟩ }
 have hM:Ip 𝓘(ℝ,ℂ) ∞ E:=by
  refine ES 𝓘(ℝ,ℂ) ∞ E λe e' he a6=>?_;rcases he with ⟨i,rfl⟩;rcases a6 with ⟨j,rfl⟩;have QC:Av ((C i).symm ≫ₕ C j).source:=((C i).symm ≫ₕ C j).open_source;have Qu:Ac ℂ (λz=>C j ((C i).symm z)) ((C i).symm ≫ₕ C j).source:=by
   intro z hz;have h1:z∈(C i).target:=hz.1;have h2:(C i).symm z∈(C j).source:=hz.2;have YX:=hC.2 i j ((C i).symm z) ((C i).map_target h1) h2;rw[(C i).right_inv h1] at YX;exact YX.differentiableWithinAt
  have a7:=(Qu.contDiffOn (n:=∞) QC).restrict_scalars ℝ;simpa[I1,GD,Function.comp_def] using a7
 have hr:∀ x,∃ r > 0,Al (C x x) r⊆(C x).target:=λx=>
  BV.mem_iff.mp ((C x).open_target.mem_nhds ((C x).map_source (hC.1 x)));choose r KT HQ using hr;let V:E→ Set E:=λx=>(C x).source∩C x ⁻¹' Ah (C x x) (r x);have Jd:∀ x,Av (V x):=λx=>
  (C x).continuousOn.isOpen_inter_preimage (C x).open_source Ag;have JX:∀ x,x∈V x:=λx=>⟨hC.1 x,An (KT x)⟩
 obtain ⟨I,hI⟩:=DN.elim_finite_subcover V Jd (λx _=>G4.mpr ⟨x,JX x⟩);obtain ⟨ρ',Qp⟩:=Fj 𝓘(ℝ,ℂ) I5
  (λi:I=>V i.1) (λi=>Jd i.1) (λx _=>by
   obtain ⟨i,QU,Jn⟩:=Gw.mp (hI (Dn x));exact G4.mpr ⟨⟨i,QU⟩,Jn⟩)
 let e:=Fintype.equivFin I;refine ⟨⟨Fintype.card I,λk=>(e.symm k).1,λk x=>ρ' (e.symm k) x,λk=>?_,λx=>?_,
  λk i=>?_,λk x=>ρ'.nonneg (e.symm k) x⟩⟩
 ·refine ⟨Al (C (e.symm k).1 (e.symm k).1) (r (e.symm k).1),isCompact_closedBall _ _,
   HQ _,λx hx=>?_⟩;have YS:=Qp (e.symm k) (GN _ hx);exact ⟨C (e.symm k).1 x,At YS.2,(C (e.symm k).1).left_inv YS.1⟩
 ·have h1:=ρ'.sum_eq_one (Dn x);rw[I8] at h1;rw[← h1];exact Equiv.sum_comp e.symm (λi=>ρ' i x)
 ·have h1:ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (C i).symm (C i).target:=
   Fo (I:=𝓘(ℝ,ℂ)) (x:=i);have h2:=(ρ' (e.symm k)).contMDiff.comp_contMDiffOn h1;exact Ii.mp h2
lemma HB (c:ℂ) :
 ((BQ ℂ c).restrictScalars ℝ:ℂ→L[ℝ] ℂ).det=‖c‖^2:=by
 simp[ContinuousLinearMap.det,GI,IP,
  AI]
lemma h9 {g:ℂ->ℂ} {T K:Set ℂ} (hT:Av T) (hK:Bq K)
 (KF:K⊆T) (hg:AO g T) (h0:∀ z∈T,z∉K→ g z=0):Bd g T:=
 ((hg.mono KF).integrableOn_compact hK).of_forall_sdiff_eq_zero hT.measurableSet
  (λz hz=>h0 z hz.1 hz.2)
theorem POU.int_local (P:POU C) (hC:zT C) {F:E->ℂ->ℂ} (hF:Q3 C F)
 {i:E} {K:Set ℂ} (hK:Ko (C:=C) F i K) :
 P.int F=∫ z in (C i).target,F i z:=by
 obtain ⟨HA,hY,KC⟩:=hK;have Qg:∀ j,∀ z,(C j).symm z∈(C i).symm '' K->(C j).symm z∈(C i).source:=by
  rintro j z ⟨y,hy,HK⟩;rw[← HK];exact (C i).map_target (hY hy)
 have JU:∀ z∈(C i).target,z∉K→ F i z=0:=λz hz H9=>KC i z hz (by
  rintro ⟨y,hy,HK⟩;have h2:=A4 (C i) HK;rw[(C i).right_inv (hY hy),(C i).right_inv hz] at h2;exact H9 (h2 ▸ hy))
 have QI:∀ k,∫ z in (C (P.c k)).target,(P.ρ k ((C (P.c k)).symm z):ℂ)*F (P.c k) z
  =∫ z in (C i).target,(P.ρ k ((C i).symm z):ℂ)*F i z:=by
  intro k;obtain ⟨Kk,-,Yd,Yt⟩:=P.supp k;set j:=P.c k with hj;set Ωi:=(C i).target∩(C i).symm ⁻¹' (C j).source with aD;set Ωj:=(C j).target∩(C j).symm ⁻¹' (C i).source with JQ;set φ:ℂ->ℂ:=λz=>C j ((C i).symm z) with hφ;have Hx:Av Ωi:=
   (C i).continuousOn_symm.isOpen_inter_preimage (C i).open_target (C j).open_source;have KY:∀ z∈Ωi,Mu φ
   ((BQ ℂ (deriv φ z)).restrictScalars ℝ) Ωi z:=by
   intro z hz;have h:=hC.2 i j ((C i).symm z) ((C i).map_target hz.1) hz.2;rw[(C i).right_inv hz.1] at h;exact (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have Q1:InjOn φ Ωi:=λz hz z' Km h=>by
   have h1:=(C j).injOn hz.2 Km.2 h;have h2:=A4 (C i) h1;rwa [(C i).right_inv hz.1,(C i).right_inv Km.1] at h2
  have Ym:φ '' Ωi=Ωj:=by
   ext y;constructor
   ·rintro ⟨z,hz,rfl⟩;refine ⟨(C j).map_source hz.2,?_⟩;simp only[Bb,hφ];rw[(C j).left_inv hz.2];exact (C i).map_target hz.1
   ·rintro ⟨Q2,Ka⟩;refine ⟨C i ((C j).symm y),⟨(C i).map_source Ka,?_⟩,?_⟩
    ·simp only[Bb];rw[(C i).left_inv Ka];exact (C j).map_target Q2
    ·simp only[hφ];rw[(C i).left_inv Ka,(C j).right_inv Q2]
  have KX:=Gk volume Hx.measurableSet KY
   Q1 (λz=>(P.ρ k ((C j).symm z):ℂ)*F j z);rw[Ym] at KX;have hL:∫ z in (C j).target,(P.ρ k ((C j).symm z):ℂ)*F j z =
   ∫ z in Ωj,(P.ρ k ((C j).symm z):ℂ)*F j z:=by
   refine BZ (C j).open_target.measurableSet
    AY ?_;rintro z ⟨hz,Km⟩;have:F j z=0:=KC j z hz (λhm=>Km ⟨hz,Qg j z hm⟩);rw[this,BG]
  have hR:∫ z in (C i).target,(P.ρ k ((C i).symm z):ℂ)*F i z =
   ∫ z in Ωi,(P.ρ k ((C i).symm z):ℂ)*F i z:=by
   refine BZ (C i).open_target.measurableSet
    AY ?_;rintro z ⟨hz,Km⟩;have:P.ρ k ((C i).symm z)=0:=by
    by_contra HV;obtain ⟨y,hy,HK⟩:=Yt _ HV;exact Km ⟨hz,by rw[Bb,← HK];exact (C j).map_target (Yd hy)⟩
   rw[this,Ev,AW]
  rw[hL,KX,hR];refine AR Hx.measurableSet λz hz=>?_;have hx:=(C i).map_target hz.1;have hd:=hF.2 i j ((C i).symm z) hx hz.2;rw[(C i).right_inv hz.1] at hd;simp only[HB,hφ,(C j).left_inv hz.2];rw[hd,EU (by positivity),Co];push_cast;ring
 unfold POU.int;rw[AJ rfl λk _=>QI k,← D5]
 ·refine AR (C i).open_target.measurableSet λz hz=>?_;rw[← CC,← Ir,P.sum,Mb,CD]
 ·intro k _;refine h9 (C i).open_target HA hY ?_ ?_
  ·exact (B2.comp_continuousOn (P.smooth k i).continuousOn).mul (hF.1 i)
  ·intro z hz H9;rw[JU z hz H9,BG]
theorem POU.int_dbar [AN E] (P:POU C) (hC:zT C) {u:E->ℂ} {w:E->ℂ->ℂ}
 (hu:zS C u) (hw:zV C w) :
 P.int (λi z=>zX (λy=>u ((C i).symm y)) z*w i z)=0:=by
 set r:Fin P.N→ E->ℂ->ℂ:=λk i z=>(P.ρ k ((C i).symm z):ℂ) with hr;have Yb:∀ k i,B3 ℝ ∞ (r k i) (C i).target:=λk i=>
  Cg.contDiff.comp_contDiffOn (P.smooth k i);have hn:∀ i,∀ z∈(C i).target,(C i).target∈𝓝 z:=λi z hz=>(C i).open_target.mem_nhds hz;have YR:∀ i,∀ z∈(C i).target,Aa ℂ (w i) z:=λi z hz=>
  (hw.1 i).differentiableAt (hn i z hz);have J4:∀ i,∀ z∈(C i).target,Aa ℝ (λy=>u ((C i).symm y)) z:=
  λi z hz=>((hu i).differentiableOn (by simp)).differentiableAt (hn i z hz);have QZ:∀ k i,∀ z∈(C i).target,Aa ℝ (r k i) z:=λk i z hz=>
  ((Yb k i).differentiableOn (by simp)).differentiableAt (hn i z hz);set H:Fin P.N→ E->ℂ->ℂ:=λk i z=>u ((C i).symm z)*w i z*zX (r k i) z with hH;choose K HA hY KC using P.supp;set S:Fin P.N→ Set E:=λk=>(C (P.c k)).symm '' K k with hS;have JB:∀ k,Ek (S k):=λk=>
  ((HA k).image_of_continuousOn ((C (P.c k)).continuousOn_symm.mono (hY k))).isClosed;have Hi:∀ k i z,z∈(C i).target->(C i).symm z∉S k→ r k i =ᶠ[𝓝 z] λ_=>0:=by
  intro k i z hz Y5;have hO:Av ((C i).target∩(C i).symm ⁻¹' (S k)ᶜ):=
   (C i).continuousOn_symm.isOpen_inter_preimage (C i).open_target (JB k).isOpen_compl;filter_upwards[hO.mem_nhds ⟨hz,Y5⟩] with y hy;by_contra HV;exact hy.2 (KC k _ λh0=>HV (by simp[hr,h0]))
 have YA:∀ k,∀ z∈(C (P.c k)).target,z∉K k->(C (P.c k)).symm z∉S k:=by
  rintro k z hz H9 ⟨y,hy,HK⟩;have h2:=A4 (C (P.c k)) HK;rw[(C (P.c k)).right_inv (hY k hy),(C (P.c k)).right_inv hz] at h2;exact H9 (h2 ▸ hy)
 have J9:∀ {g:ℂ->ℂ} {z:ℂ},g =ᶠ[𝓝 z] (λ_=>0)→ zX g z=0:=λh=>by
  rw[h6 h];simp[zX]
 have Ys:∀ k i,AO (H k i) (C i).target:=λk i=>
  ((hu i).continuousOn.mul (hw.1 i).continuousOn).mul
   (h8 (C i).open_target (Yb k i)).continuousOn;have Q6:∀ k,Q3 C (H k):=by
  refine λk=>⟨Ys k,λi j x hi hj=>?_⟩
  set φ:ℂ->ℂ:=λz=>C j ((C i).symm z) with hφ;have hx:=(C i).map_source hi;have KY:Aa ℂ φ (C i x):=hC.2 i j x hi hj;have Qq:φ (C i x)=C j x:=by simp only[hφ];rw[(C i).left_inv hi]
  have K4:r k i =ᶠ[𝓝 (C i x)] λy=>r k j (φ y):=by
   have hO:Av ((C i).target∩(C i).symm ⁻¹' (C j).source):=
    (C i).continuousOn_symm.isOpen_inter_preimage (C i).open_target (C j).open_source;filter_upwards[hO.mem_nhds ⟨hx,by simp[(C i).left_inv hi,hj]⟩] with y hy;simp only[hr,hφ];rw[(C j).left_inv hy.2]
  have Qo:=H8 (g:=r k j) (T:=φ)
   (by rw[Qq];exact QZ k j _ ((C j).map_source hj)) KY;simp only[hH];rw[h6 K4,Qo,Qq,hw.2 i j x hi hj,(C i).left_inv hi,(C j).left_inv hj];rw[show ((‖deriv φ (C i x)‖:ℂ))^2=deriv φ (C i x)*conj (deriv φ (C i x)) from
   (EQ _).symm];ring
 have Ku:∀ k,Ko (C:=C) (H k) (P.c k) (K k):=λk=>
  ⟨HA k,hY k,λj z hz Y5=>by simp only[hH];rw[J9 (Hi k j z hz Y5),BG]⟩
 have Qz:∀ i,∀ z∈(C i).target,∑ k,H k i z=0:=by
  intro i z hz;have h1:(λy=>∑ k,r k i y)=λ_=>1:=by
   funext y;simp only[hr];rw[← Ir,P.sum,Mb]
  have h2:∑ k,zX (r k i) z=zX (λy=>∑ k,r k i y) z:=by
   simp only[zX];rw[Ie λk _=>QZ k i z hz];simp only[ContinuousLinearMap.sum_apply,← Nm,BP,
    Ce]
  simp only[hH];rw[← BP,h2,h1];simp[zX]
 have Ht:∀ k,∀ z∈(C (P.c k)).target,z∉K k→ P.ρ k ((C (P.c k)).symm z)=0:=
  λk z hz H9=>by
   by_contra HV;exact YA k z hz H9 (KC k _ HV)
 have KA:∑ k,P.int (H k)=0:=by
  simp only[POU.int];rw[Ft];refine LY λl _=>?_;rw[← D5]
  ·rw[AR (C (P.c l)).open_target.measurableSet
    (g:=λ_=>(0:ℂ)) (λz hz=>by
     simp only;rw[← BP,Qz _ z hz,BG])]
   simp
  ·intro k _;refine h9 (C (P.c l)).open_target (HA l) (hY l) ?_ ?_
   ·exact (B2.comp_continuousOn
     (P.smooth l (P.c l)).continuousOn).mul (Ys k (P.c l))
   ·intro z hz H9;rw[Ht l z hz H9,Ev,AW]
 have YF:∀ k i,∀ z∈(C i).target,r k i z*(zX (λy=>u ((C i).symm y)) z*w i z) =
  zX (λy=>r k i y*u ((C i).symm y)*w i y) z-H k i z:=by
  intro k i z hz;rw[H0 (g:=λy=>r k i y*u ((C i).symm y)) (h:=w i)
   ((QZ k i z hz).mul (J4 i z hz)) ((YR i z hz).restrictScalars ℝ),
   hP (YR i z hz),H0 (g:=r k i) (h:=λy=>u ((C i).symm y))
    (QZ k i z hz) (J4 i z hz)];simp only[hH];ring
 have Qc:∀ k,∫ z in (C (P.c k)).target,(P.ρ k ((C (P.c k)).symm z):ℂ)*
  (zX (λy=>u ((C (P.c k)).symm y)) z*w (P.c k) z)=-P.int (H k):=by
  intro k;have Jb:B3 ℝ ∞ (λy=>r k (P.c k) y*u ((C (P.c k)).symm y)*w (P.c k) y)
   (C (P.c k)).target:=
   ((Yb k _).mul (hu _)).mul (((hw.1 _).contDiffOn (C (P.c k)).open_target).restrict_scalars ℝ);have Y6:=H4 (C (P.c k)).open_target (HA k) (hY k) Jb (λz hz H9=>by
   simp only[hr];rw[Ht k z hz H9];simp)
  rw[P.int_local hC (Q6 k) (Ku k),
   AR (C (P.c k)).open_target.measurableSet (λz hz=>YF k (P.c k) z hz),
   LQ,Y6,Ls]
  ·refine h9 (C (P.c k)).open_target (HA k) (hY k)
    (h8 (C (P.c k)).open_target Jb).continuousOn λz hz H9=>J9 ?_;filter_upwards[Hi k _ z hz (YA k z hz H9)] with y hy;simp[hy]
  ·exact h9 (C (P.c k)).open_target (HA k) (hY k) (Ys k _)
    λz hz H9=>(Ku k).2.2 _ z hz (YA k z hz H9)
 simp only[POU.int];rw[AJ rfl λk _=>Qc k,Finset.sum_neg_distrib,KA,neg_zero]
theorem POU.l2_reduce (P:POU C) {a:E->ℂ->ℂ} (ha:zW C a)
 (h:∀ m:Fin P.N->ℂ->ℂ,(∀ k,NM (m k) 2 (volume.restrict (C (P.c k)).target))→
  (∀ u,zS C u→∑ k,∫ z in (C (P.c k)).target,conj (m k z)*
   ((Real.sqrt (P.ρ k ((C (P.c k)).symm z)):ℂ)*zX (λy=>u ((C (P.c k)).symm y)) z)=0)→
  ∑ k,∫ z in (C (P.c k)).target,conj (m k z)*
   ((Real.sqrt (P.ρ k ((C (P.c k)).symm z)):ℂ)*a (P.c k) z)=0)
 {ε:ℝ} (hε:0<ε) :
 ∃ u,zS C u∧∑ k,∫ z in (C (P.c k)).target,P.ρ k ((C (P.c k)).symm z)*
  ‖zX (λy=>u ((C (P.c k)).symm y)) z-a (P.c k) z‖^2<ε:=by
 set T:Fin P.N→ Set ℂ:=λk=>(C (P.c k)).target with hT;set sq:Fin P.N->ℂ->ℂ:=λk z=>(Real.sqrt (P.ρ k ((C (P.c k)).symm z)):ℂ) with Jf;have Hm:∀ b:E->ℂ->ℂ,(∀ i,AO (b i) (C i).target)→
  ∀ k,NM (λz=>sq k z*b (P.c k) z) 2 (volume.restrict (T k)):=by
  intro b hb k;obtain ⟨K,HA,hY,KC⟩:=P.supp k;have Hl:AO (λz=>sq k z*b (P.c k) z) (T k):=
   (B2.comp_continuousOn
    (P.smooth k (P.c k)).continuousOn.sqrt).mul (hb _);have HX:∀ z∈T k,z∉K→ sq k z*b (P.c k) z=0:=λz hz H9=>by
   have:P.ρ k ((C (P.c k)).symm z)=0:=by
    by_contra HV;obtain ⟨y,hy,HK⟩:=KC _ HV;have h2:=A4 (C (P.c k)) HK;rw[(C (P.c k)).right_inv (hY hy),(C (P.c k)).right_inv hz] at h2;exact H9 (h2 ▸ hy)
   simp[Jf,this]
  obtain ⟨Cb,Ja⟩:=HA.exists_bound_of_continuousOn (Hl.mono hY);have hK:NM (λz=>sq k z*b (P.c k) z) 2 (volume.restrict K):=by
   have:Fy (volume.restrict K):=
    Gj.mpr HA.measure_lt_top.ne;exact MemLp.of_bound ((Hl.mono hY).aestronglyMeasurable HA.measurableSet) Cb
    ((G8 HA.measurableSet).mpr (DD _ Ja))
  have YN:(λz=>sq k z*b (P.c k) z) =ᵐ[volume.restrict (T k)]
   K.indicator (λz=>sq k z*b (P.c k) z):=by
   filter_upwards[ae_restrict_mem (C (P.c k)).open_target.measurableSet] with z hz;by_cases H9:z∈K
   ·rw[indicator_of_mem H9]
   ·rw[AG H9,HX z hz H9]
  refine MemLp.ae_eq YN.symm ?_;rw[memLp_indicator_iff_restrict HA.measurableSet,
   Oe HA.measurableSet,Lz.mpr hY];exact hK
 let J:∀ b:E->ℂ->ℂ,(∀ i,AO (b i) (C i).target)→
  PiLp 2 (λk:Fin P.N=>Lp ℂ 2 (volume.restrict (T k))):=
  λb hb=>WithLp.toLp 2 λk=>(Hm b hb k).toLp _;have Ho:∀ u,zS C u->∀ i,
  AO (λz=>zX (λy=>u ((C i).symm y)) z) (C i).target:=
  λu hu i=>(h8 (C i).open_target (hu i)).continuousOn;have Kj:∀ i,AO (a i) (C i).target:=λi=>(ha.1 i).continuousOn;let R:Submodule ℂ (PiLp 2 (λk:Fin P.N=>Lp ℂ 2 (volume.restrict (T k)))):=
  Submodule.span ℂ {v | ∃ u,∃ hu:zS C u,v=J _ (Ho u hu)};have Qf:∀ v∈R,∃ u,∃ hu:zS C u,v=J _ (Ho u hu):=by
  have Qm:∀ u,zS C u->∀ k,∀ z∈T k,
   Aa ℝ (λy=>u ((C (P.c k)).symm y)) z:=λu hu k z hz=>
   ((hu _).differentiableOn (by simp)).differentiableAt ((C (P.c k)).open_target.mem_nhds hz);have hT:∀ k,∀ᵐ z ∂(volume.restrict (T k)),z∈T k:=λk=>
   ae_restrict_mem (C (P.c k)).open_target.measurableSet;intro v hv;induction hv using Submodule.span_induction with
  | mem x hx=>exact hx
  | zero=>
    refine ⟨0,λi=>BJ,Ni λk=>Lp.ext ?_⟩
    filter_upwards[(Hm _ (Ho 0 λi=>BJ) k).coeFn_toLp,
     Lp.coeFn_zero ℂ 2 (volume.restrict (T k))] with z h2 h1
    simp only[J,Fh,PiLp.zero_apply] at h2 ⊢
    rw[h1,h2]
    simp[zX]
  | add x y _ _ hx hy=>
    obtain ⟨K7,Hf,rfl⟩:=hx
    obtain ⟨Qy,HW,rfl⟩:=hy
    have hu:zS C (λx=>K7 x+Qy x):=λi=>(Hf i).add (HW i)
    refine ⟨_,hu,Ni λk=>Lp.ext ?_⟩
    filter_upwards[(Hm _ (Ho _ hu) k).coeFn_toLp,(Hm _ (Ho _ Hf) k).coeFn_toLp,
     (Hm _ (Ho _ HW) k).coeFn_toLp,Lp.coeFn_add (J _ (Ho _ Hf) k) (J _ (Ho _ HW) k),
     hT k] with z h0 h1 h2 h3 hz
    simp only[J,Fh,PiLp.add_apply] at h0 h1 h2 h3 ⊢
    rw[h3,NL,h0,h1,h2,
     HF (g:=λy=>K7 ((C (P.c k)).symm y)) (h:=λy=>Qy ((C (P.c k)).symm y))
      (Qm _ Hf k z hz) (Qm _ HW k z hz)]
    ring
  | smul c x _ hx=>
    obtain ⟨K7,Hf,rfl⟩:=hx
    have hu:zS C (λx=>c*K7 x):=λi=>BJ.mul (Hf i)
    refine ⟨_,hu,Ni λk=>Lp.ext ?_⟩
    filter_upwards[(Hm _ (Ho _ hu) k).coeFn_toLp,(Hm _ (Ho _ Hf) k).coeFn_toLp,
     Lp.coeFn_smul c (J _ (Ho _ Hf) k),hT k] with z h0 h1 h3 hz
    simp only[J,Fh,PiLp.smul_apply] at h0 h1 h3 ⊢
    rw[h3,D4,h0,h1,
     H0 (g:=λ_=>c) (h:=λy=>K7 ((C (P.c k)).symm y))
      (Ak _) (Qm _ Hf k z hz)]
    simp[zX]
    ring
 have Kl:∀ n b hb,Of ℂ n (J b hb) =
  ∑ k,∫ z in T k,conj ((n k:ℂ->ℂ) z)*(sq k z*b (P.c k) z):=by
  intro n b hb;rw[PiLp.inner_apply];refine AJ rfl λk _=>?_;rw[L2.inner_def];refine DK ?_;filter_upwards[(Hm b hb k).coeFn_toLp] with z hz;simp only[J,hz,LM];ring
 have QD:∀ u (hu:zS C u),‖J a Kj-J _ (Ho u hu)‖^2 =
  ∑ k,∫ z in T k,P.ρ k ((C (P.c k)).symm z)*
   ‖zX (λy=>u ((C (P.c k)).symm y)) z-a (P.c k) z‖^2:=by
  intro u hu;rw[PiLp.norm_sq_eq_of_L2];refine AJ rfl λk _=>?_;apply Complex.ofReal_injective;push_cast;have hi:((‖(J a Kj-J _ (Ho u hu)) k‖:ℝ):ℂ)^2=Of ℂ ((J a Kj-J _ (Ho u hu)) k)
   ((J a Kj-J _ (Ho u hu)) k):=by rw[inner_self_eq_norm_sq_to_K];simp
  rw[hi,L2.inner_def,← IJ];refine DK ?_;have e:(J a Kj-J _ (Ho u hu)) k=J a Kj k-J _ (Ho u hu) k:=rfl;rw[e];filter_upwards[Lp.coeFn_sub (J a Kj k) (J _ (Ho u hu) k),(Hm a Kj k).coeFn_toLp,
   (Hm _ (Ho u hu) k).coeFn_toLp] with z h1 h2 h3;rw[h1];simp only[Gh,J,Fh,PiLp.toLp_apply] at h2 h3 ⊢;rw[h2,h3,LM,Complex.mul_conj,AI];norm_cast;rw[← Mi,Bi,FI,IT,Jf,AU,
   Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (P.nonneg _ _)]
 have YW:J a Kj∈Rᗮᗮ:=by
  rw[IA];intro n hn;rw[Kl n a Kj];refine h (λk=>(n k:ℂ->ℂ)) (λk=>Lp.memLp _) (λu hu=>?_);have h1:=(IA _ _).mp hn _ (Lj ⟨u,hu,rfl⟩);have h2:Of ℂ n (J _ (Ho u hu))=0:=
   calc Of ℂ n (J _ (Ho u hu))=conj (Of ℂ (J _ (Ho u hu)) n):=
         (inner_conj_symm _ _).symm
    _=0:=by rw[show Of ℂ (J _ (Ho u hu)) n=0 from h1,F4]
  exact (Kl n _ (Ho u hu)).symm.trans h2
 rw[Submodule.orthogonal_orthogonal_eq_closure] at YW;have QE:J a Kj∈DO (R:Set _):=by
  rw[← Submodule.topologicalClosure_coe];exact YW
 obtain ⟨v,JL,hv⟩:=Metric.mem_closure_iff.mp QE (Real.sqrt ε) (Real.sqrt_pos.mpr hε);obtain ⟨u,hu,rfl⟩:=Qf v JL;refine ⟨u,hu,?_⟩;rw[← QD u hu,← Ay];have h2:=pow_lt_pow_left₀ hv dist_nonneg Lt;rwa [Real.sq_sqrt hε.le] at h2
end Global
section Up
open Complex
variable {E:Type} [Ad E] {C:E→ Ai E ℂ}
open Classical in
noncomputable def HM (C:E→ Ai E ℂ) (i:E) (A:ℂ->ℂ) (x:E):ℂ:=
 if x∈(C i).source then A (C i x) else 0
open Classical in
noncomputable def h7 (C:E→ Ai E ℂ) (i:E) (A:ℂ->ℂ) (j:E) (y:ℂ):ℂ:=
 if (C j).symm y∈(C i).source then
  A (C i ((C j).symm y))*conj (deriv (λz=>C i ((C j).symm z)) y) else 0
lemma Kx {T K:Set ℂ} (hT:Av T) (hK:Bq K) (KF:K⊆T) {h:ℂ->ℂ}
 (hh:B3 ℝ ∞ h T) (h0:∀ z∈T,z∉K→ h z=0):Bn ℝ ∞ (T.indicator h):=by
 refine Cw.mpr λz=>?_;by_cases hz:z∈T
 ·refine (hh.contDiffAt (hT.mem_nhds hz)).congr_of_eventuallyEq ?_;filter_upwards[hT.mem_nhds hz] with y hy using indicator_of_mem hy h
 ·refine (AC (c:=(0:ℂ))).congr_of_eventuallyEq ?_;filter_upwards[hK.isClosed.isOpen_compl.mem_nhds (λh'=>hz (KF h'))] with y hy;by_cases h1:y∈T
  ·rw[indicator_of_mem h1];exact h0 y h1 hy
  ·rw[AG h1]
lemma K2 {T K:Set ℂ} (hT:Av T) (hK:Bq K) (KF:K⊆T) :
 ∃ (χ:ℂ->ℂ) (K':Set ℂ) (M:ℝ),Bn ℝ ∞ χ∧Bq K'∧K'⊆T∧
  (∀ z,z∉K'→χ z=0∧zX χ z=0)∧(∀ z∈K,χ z=1)∧0≤ M∧
  ∀ (g:ℂ->ℂ) (r:ℂ->ℝ) (t:ℝ),0< t->(∀ z,z∉K→ g z=0)→
   (∀ z∈K,‖g z‖^2≤ r z)->(∀ z∈T,0≤ r z)→ Bd r T→∫ z in T,r z< t^2→
   ∀ z,‖cT g z*zX χ z‖≤ M*t:=by
 obtain ⟨δ,hδ,YJ⟩:=hK.exists_cthickening_subset_open hT KF;obtain ⟨f,Jw,J0,-⟩:=exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ,ℂ) (n:=(⊤:ℕ∞))
  (s:=(thickening δ K)ᶜ) (t:=Gx (δ/2) K)
  isOpen_thickening.isClosed_compl isClosed_cthickening (disjoint_left.2 λx hx QO=>
   hx (cthickening_subset_thickening' hδ (by linarith) K QO));let χ:ℂ->ℂ:=λz=>(f z:ℂ)
 have hχ:Bn ℝ ∞ χ:=Cg.contDiff.comp f.contMDiff.contDiff;have h0:∀ z,z∉Gx δ K→χ z=0:=λz hz=>by
  simp only[χ];rw[Jw λh=>hz (KH δ K h)];simp
 have Kz:Bq (Gx δ K):=hK.cthickening;have QJ:∀ z,z∉Gx δ K→ zX χ z=0:=λz hz=>by
  have:χ =ᶠ[𝓝 z] λ_=>0:=by
   filter_upwards[Kz.isClosed.isOpen_compl.mem_nhds hz] with y hy using h0 y hy
  rw[h6 this,hP (Ak _)]
 have KD:∀ z,zX χ z≠0->∀ w∈K,δ/2≤‖z-w‖:=λz hz w hw=>by
  by_contra! h;refine hz ?_;have:χ =ᶠ[𝓝 z] λ_=>1:=by
   filter_upwards[isOpen_thickening.mem_nhds (mem_thickening_iff.2 ⟨w,hw,by rwa [Ay]⟩)]
    with y hy;simp only[χ];rw[J0 (KH _ K hy)];simp
  rw[h6 this,hP (Ak _)]
 have QA:A0 (zX χ):=
  (Dc.1 (h8 F5 hχ.contDiffOn)).continuous;obtain ⟨m,hm⟩:=QA.bounded_above_of_compact_support (Bl Kz QJ);have Qn:0≤ m:=(A2 _).trans (hm 0);have Qv:=Real.pi_pos;refine ⟨χ,Gx δ K,(Real.pi⁻¹*(δ/2)⁻¹)*(volume.real K+1)*m,hχ,Kz,YJ,
  λz hz=>⟨h0 z hz,QJ z hz⟩,λz hz=>?_,by positivity,?_⟩
 ·simp only[χ];rw[J0 (self_subset_cthickening K hz)];simp
 intro g r t ht Qd JY KT Ji HQ z;by_cases hz:zX χ z=0
 ·rw[hz,BG,BH];positivity
 have Jg:=hK.isClosed.measurableSet;have QG:=Ji.mono_set KF;have J2:Bd (λ_:ℂ=>t) K:=integrableOn_const hK.measure_lt_top.ne;have Jm:Bd (λx=>(Real.pi⁻¹*(δ/2)⁻¹)*(t+r x/t)) K:=
  (J2.add (QG.div_const t)).const_mul _;have h1:‖cT g z‖≤∫ x,K.indicator (λx=>(Real.pi⁻¹*(δ/2)⁻¹)*(t+r x/t)) x:=by
  rw[HP];refine FA ((Do Jg).2 Jm) (DD _ λx=>?_);by_cases hx:x∈K
  ·rw[indicator_of_mem hx,Bi,Hp];have e1:‖z-x‖⁻¹≤(δ/2)⁻¹:=EO (by positivity) (KD z hz x hx);have e2:‖g x‖≤ t+r x/t:=by
    have e3:‖g x‖≤ t+‖g x‖^2/t:=by
     rw[← sub_nonneg];have:t+‖g x‖^2/t-‖g x‖=((t-‖g x‖/2)^2+3/4*‖g x‖^2)/t:=by
      field_simp;ring
     rw[this];positivity
    have:‖g x‖^2/t≤ r x/t:=EB (JY x hx) ht.le;linarith
   gcongr
  ·rw[Qd x hx,BG,BH,AG hx]
 have h2:∫ x,K.indicator (λx=>(Real.pi⁻¹*(δ/2)⁻¹)*(t+r x/t)) x≤
  (Real.pi⁻¹*(δ/2)⁻¹)*((volume.real K+1)*t):=by
  rw[L1 Jg,BS,Dg J2 (QG.div_const t),
   LR,LO,AH];have h3:∫ x in K,r x≤∫ x in T,r x:=
   setIntegral_mono_set Ji ((G8 hT.measurableSet).2 (DD _ KT))
    (LE.le.eventuallyLE KF);have h4:(∫ x in K,r x)/t≤ t:=by rw[Ec ht];nlinarith
  gcongr;linarith
 rw[Bi]
 calc ‖cT g z‖*‖zX χ z‖≤((Real.pi⁻¹*(δ/2)⁻¹)*((volume.real K+1)*t))*m:=
       CW (h1.trans h2) (hm z) (A2 _) (by positivity)
  _=_:=by ring
lemma hV (hC:zT C) {i j:E} {z:ℂ} (hz:z∈(C i).target)
 (hj:(C i).symm z∈(C j).source):Aa ℂ (λz=>C j ((C i).symm z)) z:=by
 have:=hC.2 i j _ ((C i).map_target hz) hj;rwa [(C i).right_inv hz] at this
lemma hZ (hC:zT C) {i j:E} {z:ℂ} (hz:z∈(C i).target)
 (hj:(C i).symm z∈(C j).source) :
 Bf ℝ ∞ (λz=>C j ((C i).symm z)) z∧
 Aj (deriv (λz=>C j ((C i).symm z))) z:=by
 have hs:=((C i).symm ≫ₕ C j).open_source;have hm:=hs.mem_nhds (show z∈((C i).symm ≫ₕ C j).source from ⟨hz,hj⟩);have hd:Ac ℂ (λz=>C j ((C i).symm z)) ((C i).symm ≫ₕ C j).source:=
  λy hy=>(hV hC hy.1 hy.2).differentiableWithinAt;exact ⟨((hd.contDiffOn (n:=∞) hs).contDiffAt hm).restrict_scalars ℝ,
  (hd.deriv hs).continuousOn.continuousAt hm⟩
lemma H6 {u:E->ℂ} (hu:zS C u) {i:E} {z:ℂ} (hz:z∈(C i).target) :
 Bf ℝ ∞ (λy=>u ((C i).symm y)) z:=
 (hu i).contDiffAt ((C i).open_target.mem_nhds hz)
lemma KI (hC:zT C) {u:E->ℂ} (hu:zS C u) {i j:E} {z:ℂ}
 (hz:z∈(C i).target) (hj:(C i).symm z∈(C j).source) :
 zX (λy=>u ((C i).symm y)) z=zX (λy=>u ((C j).symm y)) (C j ((C i).symm z))*
  conj (deriv (λz=>C j ((C i).symm z)) z):=by
 have he:(λy=>u ((C i).symm y)) =ᶠ[𝓝 z]
  λy=>(λy=>u ((C j).symm y)) (C j ((C i).symm y)):=by
  filter_upwards[((C i).continuousAt_symm hz).eventually ((C j).open_source.mem_nhds hj)] with y hy;simp only[(C j).left_inv hy]
 exact (h6 he).trans (H8 (g:=λy=>u ((C j).symm y))
  ((H6 hu ((C j).map_source hj)).differentiableAt (by simp)) (hV hC hz hj))
lemma HR [AN E] {i x:E} {K:Set ℂ} (hK:Bq K) (hY:K⊆(C i).target)
 (hx:x∉(C i).source):∀ᶠ y in 𝓝 x,y∈(C i).source→ C i y∉K:=by
 have QE:Ek ((C i).symm '' K):=
  (hK.image_of_continuousOn ((C i).continuousOn_symm.mono hY)).isClosed;filter_upwards[QE.isOpen_compl.mem_nhds (by
  rintro ⟨z,hz,rfl⟩;exact hx ((C i).map_target (hY hz)))] with y hy JN Jz
 exact hy ⟨_,Jz,(C i).left_inv JN⟩
lemma HU [AN E] (hC:zT C) {i j:E} {K:Set ℂ} (hK:Bq K)
 (hY:K⊆(C i).target) {A:ℂ->ℂ} (KV:∀ z,z∉K→ A z=0) (hA:Bn ℝ ∞ A) {y:ℂ}
 (hy:y∈(C j).target) :
 Bf ℝ ∞ (λy=>HM C i A ((C j).symm y)) y∧
 zX (λy=>HM C i A ((C j).symm y)) y=h7 C i (zX A) j y:=by
 have ht:=(C j).continuousAt_symm hy;by_cases hs:(C j).symm y∈(C i).source
 ·have he:(λy=>HM C i A ((C j).symm y)) =ᶠ[𝓝 y] λy=>A (C i ((C j).symm y)):=by
   filter_upwards[ht.eventually ((C i).open_source.mem_nhds hs)] with y' Yk;exact Fm Yk
  refine ⟨(hA.contDiffAt.comp y (hZ hC hy hs).1).congr_of_eventuallyEq he,?_⟩;rw[h6 he,H8 (hA.contDiffAt.differentiableAt (by simp)) (hV hC hy hs),
   h7,Fm hs]
 ·have he:(λy=>HM C i A ((C j).symm y)) =ᶠ[𝓝 y] λ_=>0:=by
   filter_upwards[ht.eventually (HR hK hY hs)] with y' Yk;by_cases h:(C j).symm y'∈(C i).source
   ·rw[HM,Fm h,KV _ (Yk h)]
   ·exact Ep h
  refine ⟨AC.congr_of_eventuallyEq he,?_⟩;rw[h6 he,hP (Ak _),h7,Ep hs]
lemma Kr [AN E] (hC:zT C) (i e:E) {K:Set ℂ} (hK:Bq K)
 (hY:K⊆(C i).target):∃ D:ℝ,0≤ D∧∀ᶠ z in 𝓝 (C e e),∀ (A:ℂ->ℂ) (M:ℝ),0≤ M→
  (∀ z,z∉K→ A z=0)->(∀ z,‖A z‖≤ M)→‖h7 C i A e z‖≤ D*M:=by
 have hz:=(C e).map_source (hC.1 e);have ht:=(C e).continuousAt_symm hz;by_cases hs:e∈(C i).source
 ·have hc:=(hZ hC hz (j:=i) (by rwa [(C e).left_inv (hC.1 e)])).2.norm;refine ⟨‖deriv (λz=>C i ((C e).symm z)) (C e e)‖+1,by positivity,?_⟩;filter_upwards[hc.eventually (Eg (E8 _))] with z hz A M hM KV hA;rw[h7];split_ifs
  ·rw[Bi,RCLike.norm_conj,Ct];exact CW hz.le (hA _) (A2 _) (by positivity)
  ·rw[BH];positivity
 ·rw[Aj,(C e).left_inv (hC.1 e)] at ht;refine ⟨0,E9,?_⟩;filter_upwards[ht.eventually (HR hK hY hs)] with z hz A M hM KV hA;rw[h7];split_ifs with h
  ·rw[KV _ (hz h),AW,BH,AW]
  ·rw[BH,AW]
lemma HD {n:ℕ} {F:Fin n->ℂ->ℂ} {z:ℂ} (h:∀ k,Aa ℝ (F k) z) :
 zX (λy=>∑ k,F k y) z=∑ k,zX (F k) z:=by
 simp only[zX,Ie λk _=>h k,Mz,BP,
  ← Ce,Nm]
end Up
section Hw
variable {E:Type} [Ad E] {C:E→ Ai E ℂ}
noncomputable def POU.wF (P:POU C) (m:Fin P.N->ℂ->ℂ) (i:E) (z:ℂ):ℂ:=
 ∑ k,({z | (C i).symm z∈(C (P.c k)).source}).indicator (λz=>
  conj (m k (C (P.c k) ((C i).symm z)))*(Real.sqrt (P.ρ k ((C i).symm z)):ℂ)*
   deriv (λy=>C (P.c k) ((C i).symm y)) z) z
lemma Hq (hC:zT C) (i j:E) {z:ℂ}
 (hz:z∈(C i).target∩(C i).symm ⁻¹' (C j).source) :
 Aa ℂ (λy=>C j ((C i).symm y)) z:=by
 have h:=hC.2 i j ((C i).symm z) ((C i).map_target hz.1) hz.2;rwa [(C i).right_inv hz.1] at h
lemma Hc (i j:E):Av ((C i).target∩(C i).symm ⁻¹' (C j).source):=
 (C i).continuousOn_symm.isOpen_inter_preimage (C i).open_target (C j).open_source
lemma H7 (hC:zT C) (i j k:E) {x:E} (hi:x∈(C i).source)
 (hj:x∈(C j).source) (hk:x∈(C k).source) :
 deriv (λy=>C k ((C i).symm y)) (C i x) =
  deriv (λy=>C k ((C j).symm y)) (C j x)*deriv (λy=>C j ((C i).symm y)) (C i x):=by
 have hz:C i x∈(C i).target∩(C i).symm ⁻¹' (C j).source:=
  ⟨(C i).map_source hi,by simp[(C i).left_inv hi,hj]⟩
 have K4:(λy=>C k ((C i).symm y)) =ᶠ[𝓝 (C i x)]
  (λy=>C k ((C j).symm y))∘ λy=>C j ((C i).symm y):=by
  filter_upwards[(Hc i j).mem_nhds hz] with y hy;simp only[Function.comp_apply];rw[(C j).left_inv hy.2]
 have hx:C j ((C i).symm (C i x))=C j x:=by rw[(C i).left_inv hi]
 rw[K4.deriv_eq,deriv_comp _ (by rw[hx];exact hC.2 j k x hj hk) (hC.2 i j x hi hj),hx]
lemma Kp (hC:zT C) (i j:E) {x:E} (hi:x∈(C i).source)
 (hj:x∈(C j).source):deriv (λy=>C j ((C i).symm y)) (C i x)≠0:=by
 intro h0;have h:=H7 hC i j i hi hj hi;have K4:(λy=>C i ((C i).symm y)) =ᶠ[𝓝 (C i x)] id:=by
  filter_upwards[(C i).open_target.mem_nhds ((C i).map_source hi)] with y hy;exact (C i).right_inv hy
 rw[h0,BG,K4.deriv_eq] at h;simp at h
lemma KU (hC:zT C) (i j:E) :
 (∀ z∈(C i).target∩(C i).symm ⁻¹' (C j).source,
  Mu (λy=>C j ((C i).symm y)) ((BQ ℂ
   (deriv (λy=>C j ((C i).symm y)) z)).restrictScalars ℝ)
   ((C i).target∩(C i).symm ⁻¹' (C j).source) z)∧
 InjOn (λy=>C j ((C i).symm y)) ((C i).target∩(C i).symm ⁻¹' (C j).source)∧
 (λy=>C j ((C i).symm y)) '' ((C i).target∩(C i).symm ⁻¹' (C j).source) =
  (C j).target∩(C j).symm ⁻¹' (C i).source:=by
 refine ⟨λz hz=>((Hq hC i j hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt,
  λz hz z' Km h=>?_,?_⟩
 ·have h2:=A4 (C i) ((C j).injOn hz.2 Km.2 h);rwa [(C i).right_inv hz.1,(C i).right_inv Km.1] at h2
 ·ext y;constructor
  ·rintro ⟨z,hz,rfl⟩;refine ⟨(C j).map_source hz.2,?_⟩;simp only[Bb];rw[(C j).left_inv hz.2];exact (C i).map_target hz.1
  ·rintro ⟨Q2,Ka⟩;refine ⟨C i ((C j).symm y),⟨(C i).map_source Ka,?_⟩,?_⟩
   ·simp only[Bb];rw[(C i).left_inv Ka];exact (C j).map_target Q2
   ·simp only[];rw[(C i).left_inv Ka,(C j).right_inv Q2]
noncomputable def Hy (C:E→ Ai E ℂ) (j i:E) (M:ℂ->ℂ):ℂ->ℂ:=
 ((C i).symm ⁻¹' (C j).source).indicator
  λz=>M (C j ((C i).symm z))*deriv (λy=>C j ((C i).symm y)) z
lemma KZ (hC:zT C) (i j:E) (M:ℂ->ℂ) {bi bj:ℂ->ℂ}
 (hb:∀ z∈(C i).target∩(C i).symm ⁻¹' (C j).source,
  bi z=bj (C j ((C i).symm z))*conj (deriv (λz=>C j ((C i).symm z)) z))
 (h0:∀ z∈(C j).target,(C j).symm z∉(C i).source→ bj z=0) :
 ∫ z in (C j).target,M z*bj z=∫ z in (C i).target,Hy C j i M z*bi z:=by
 obtain ⟨hd,Q7,him⟩:=KU hC i j;have KX:=Gk volume (Hc i j).measurableSet hd
  Q7 (λz=>M z*bj z);rw[him] at KX;rw[BZ (C j).open_target.measurableSet
  (AY (t:=(C j).symm ⁻¹' (C i).source)) (λz hz=>by
   rw[h0 z hz.1 λh=>hz.2 ⟨hz.1,h⟩,BG]),KX,
  BZ (C i).open_target.measurableSet
   (AY (t:=(C i).symm ⁻¹' (C j).source)) (λz hz=>by
    rw[Hy,AG λh=>hz.2 ⟨hz.1,h⟩,AW])]
 refine AR (Hc i j).measurableSet λz hz=>?_;have h1:=hb z hz;simp only[HB];rw[Hy,indicator_of_mem hz.2,h1,EU (by positivity),Co];push_cast;rw[← EQ];ring
lemma KS [AN E] (hC:zT C) (i j:E) {M:ℂ->ℂ} (hM:Bd M (C j).target)
 {K:Set ℂ} (hK:Bq K) (hY:K⊆(C j).target) (QT:∀ z∈(C j).target,z∉K→ M z=0)
 {K':Set ℂ} (Kz:Bq K') (K9:K'⊆(C i).target):Bd (Hy C j i M) K':=by
 set φ:ℂ->ℂ:=λy=>C j ((C i).symm y) with hφ;set Ω:=(C i).target∩(C i).symm ⁻¹' (C j).source with hΩ;obtain ⟨hd,Q7,him⟩:=KU hC i j;have hS:Ek ((C j).symm '' K):=
  (hK.image_of_continuousOn ((C j).continuousOn_symm.mono hY)).isClosed;set A:=K'∩(C i).symm ⁻¹' ((C j).symm '' K) with hA;have J6:Bq A:=Kz.of_isClosed_subset
  (((C i).continuousOn_symm.mono K9).preimage_isClosed_of_isClosed Kz.isClosed hS) AY;have Kd:A⊆Ω:=by
  rintro z ⟨hz,y,hy,HK⟩;exact ⟨K9 hz,by rw[Bb,← HK];exact (C j).map_target (hY hy)⟩
 have h1:Bd (λz=> |((BQ ℂ
  (deriv φ z)).restrictScalars ℝ:ℂ→L[ℝ] ℂ).det| •M (φ z)) Ω:=
  (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (Hc i j).measurableSet hd Q7
   M).mp (by rw[him];exact hM.mono_set AY);have QA:AO (deriv φ) Ω:=
  (Fq (λz hz=>(Hq hC i j hz).differentiableWithinAt)
   (Hc i j)).continuousOn;have HV:∀ z∈Ω,deriv φ z≠0:=λz hz=>by
  have:=Kp hC i j ((C i).map_target hz.1) hz.2;rwa [(C i).right_inv hz.1] at this
 have h2:Bd (Hy C j i M) A:=by
  refine ((h1.mono_set Kd).mul_continuousOn (g':=λz=>(conj (deriv φ z))⁻¹)
   ((Complex.continuous_conj.comp_continuousOn (QA.mono Kd)).inv₀ λz hz=>by
    simpa using HV z (Kd hz)) J6).congr_fun (λz hz=>?_) J6.measurableSet
  have hc:conj (deriv φ z)≠0:=by simpa using HV z (Kd hz)
  simp only[HB];rw[Hy,indicator_of_mem (Kd hz).2,EU (by positivity),Co];push_cast;rw[← EQ];field_simp;simp only[hφ];ring
 refine h2.of_forall_sdiff_eq_zero Kz.measurableSet λz hz=>?_;by_cases Y1:(C i).symm z∈(C j).source
 ·rw[Hy,indicator_of_mem (by exact Y1),QT _ ((C j).map_source Y1) λh=>
   hz.2 ⟨hz.1,_,h,(C j).left_inv Y1⟩,AW]
 ·rw[Hy,AG (by exact Y1)]
lemma Qi (hC:zT C) (i j k:E) (M:ℂ->ℂ) {x:E} (hi:x∈(C i).source)
 (hj:x∈(C j).source):Hy C k i M (C i x) =
  Hy C k j M (C j x)*deriv (λy=>C j ((C i).symm y)) (C i x):=by
 by_cases hk:x∈(C k).source
 ·rw[Hy,Hy,indicator_of_mem (by simpa[(C i).left_inv hi] using hk),
   indicator_of_mem (by simpa[(C j).left_inv hj] using hk),H7 hC i j k hi hj hk,
   (C i).left_inv hi,(C j).left_inv hj];ring
 ·rw[Hy,Hy,AG (by simpa[(C i).left_inv hi] using hk),
   AG (by simpa[(C j).left_inv hj] using hk),AW]
noncomputable def POU.MM (P:POU C) (m:Fin P.N->ℂ->ℂ) (k:Fin P.N) (z:ℂ):ℂ:=
 conj (m k z)*(Real.sqrt (P.ρ k ((C (P.c k)).symm z)):ℂ)
lemma POU.wF_eq (P:POU C) (m:Fin P.N->ℂ->ℂ) (i:E) (z:ℂ) :
 P.wF m i z=∑ k,Hy C (P.c k) i (P.MM m k) z:=by
 refine AJ rfl λk _=>?_;by_cases h:(C i).symm z∈(C (P.c k)).source
 ·rw[Hy,indicator_of_mem (by exact h),indicator_of_mem (by exact h),POU.MM,
   (C (P.c k)).left_inv h]
 ·rw[Hy,AG (by exact h),AG (by exact h)]
lemma POU.MM_supp (P:POU C) (m:Fin P.N->ℂ->ℂ)
 (hm:∀ k,NM (m k) 2 (volume.restrict (C (P.c k)).target)) (k:Fin P.N) :
 ∃ K,Bq K∧K⊆(C (P.c k)).target∧(∀ z∈(C (P.c k)).target,z∉K→ P.MM m k z=0)∧
  Bd (P.MM m k) (C (P.c k)).target:=by
 obtain ⟨K,HA,hY,KC⟩:=P.supp k;have h0:∀ z∈(C (P.c k)).target,z∉K→ P.MM m k z=0:=λz hz H9=>by
  have:P.ρ k ((C (P.c k)).symm z)=0:=by
   by_contra HV;obtain ⟨y,hy,HK⟩:=KC _ HV;have h2:=A4 (C (P.c k)) HK;rw[(C (P.c k)).right_inv (hY hy),(C (P.c k)).right_inv hz] at h2;exact H9 (h2 ▸ hy)
  simp[POU.MM,this]
 refine ⟨K,HA,hY,h0,?_⟩;have hf:Fy (volume.restrict K):=Gj.mpr HA.measure_lt_top.ne;have h1:Bd (m k) K:=
  ((hm k).mono_measure (Measure.restrict_mono hY E9)).integrable one_le_two;have h2:Bd (λz=>conj (m k z)) K:=
  (L5:ℂ→L[ℝ] ℂ).integrable_comp h1;have h3:Bd (P.MM m k) K:=h2.mul_continuousOn
  (B2.comp_continuousOn
   ((P.smooth k (P.c k)).continuousOn.mono hY).sqrt) HA;exact h3.of_forall_sdiff_eq_zero (C (P.c k)).open_target.measurableSet λz hz=>h0 z hz.1 hz.2
theorem POU.wF_li [AN E] (P:POU C) (hC:zT C) (m:Fin P.N->ℂ->ℂ)
 (hm:∀ k,NM (m k) 2 (volume.restrict (C (P.c k)).target)) (i:E) :
 La (P.wF m i) (C i).target:=by
 refine (locallyIntegrableOn_iff (C i).open_target.isLocallyClosed).mpr λK hY hK=>?_;rw[show P.wF m i=λz=>∑ k,Hy C (P.c k) i (P.MM m k) z from funext (P.wF_eq m i)];refine integrable_finsetSum _ λk _=>?_;obtain ⟨Kk,h1,h2,h3,h4⟩:=P.MM_supp m hm k;exact KS hC i (P.c k) h4 h1 h2 h3 hK hY
theorem POU.wF_trans (P:POU C) (hC:zT C) (m:Fin P.N->ℂ->ℂ) {i j:E} {z:ℂ}
 (hz:z∈(C i).target) (hj:(C i).symm z∈(C j).source) :
 P.wF m i z=P.wF m j (C j ((C i).symm z))*deriv (λy=>C j ((C i).symm y)) z:=by
 rw[P.wF_eq,P.wF_eq,CC];refine AJ rfl λk _=>?_;have h:=Qi hC i j (P.c k) (P.MM m k) ((C i).map_target hz) hj;rwa [(C i).right_inv hz] at h
theorem POU.wF_pair [AN E] (P:POU C) (hC:zT C) (m:Fin P.N->ℂ->ℂ)
 (hm:∀ k,NM (m k) 2 (volume.restrict (C (P.c k)).target)) (i:E) {A:ℂ->ℂ} (hA:A0 A)
 {K:Set ℂ} (hK:Bq K) (hY:K⊆(C i).target) (Jr:∀ z,z∉K→ A z=0) :
 ∑ k,∫ z in (C (P.c k)).target,conj (m k z)*
  ((Real.sqrt (P.ρ k ((C (P.c k)).symm z)):ℂ)*h7 C i A (P.c k) z) =
  ∫ z in (C i).target,A z*P.wF m i z:=by
 have hk:∀ k,∫ z in (C (P.c k)).target,conj (m k z)*
  ((Real.sqrt (P.ρ k ((C (P.c k)).symm z)):ℂ)*h7 C i A (P.c k) z) =
  ∫ z in (C i).target,Hy C (P.c k) i (P.MM m k) z*A z:=λk=>by
  rw[← KZ hC i (P.c k) (P.MM m k) (bi:=A) (bj:=h7 C i A (P.c k)) ?_ ?_]
  ·congr 1;funext z;rw[POU.MM];ring
  ·intro z hz;have hx:=(C i).map_target hz.1;have h1:=H7 hC i (P.c k) i hx hz.2 hx;have K4:(λy=>C i ((C i).symm y)) =ᶠ[𝓝 (C i ((C i).symm z))] id:=by
    filter_upwards[(C i).open_target.mem_nhds ((C i).map_source hx)] with y hy;exact (C i).right_inv hy
   rw[K4.deriv_eq,deriv_id,(C i).right_inv hz.1] at h1;rw[h7,Fm (by rw[(C (P.c k)).left_inv hz.2];exact hx),(C (P.c k)).left_inv hz.2,
    (C i).right_inv hz.1,Bw,← IV,← h1,map_one,Cv]
  ·intro z _ hz;rw[h7,Ep hz]
 rw[AJ rfl λk _=>hk k,← D5]
 ·congr 1;funext z;rw[P.wF_eq,← CC,Ct]
 ·intro k _;obtain ⟨Kk,h1,h2,h3,h4⟩:=P.MM_supp m hm k;exact ((KS hC i (P.c k) h4 h1 h2 h3 hK hY).mul_continuousOn hA.continuousOn
   hK).of_forall_sdiff_eq_zero (C i).open_target.measurableSet λz hz=>by
    rw[Jr z hz.2,BG]
end Hw
section Hd
open Complex
variable {E:Type} [Ad E] {C:E→ Ai E ℂ}
lemma HY {U:Set ℂ} (hU:Av U) {h:ℂ->ℂ}
 (H:∀ hW∈U,∃ r > 0,∃ g:ℂ->ℂ,Ac ℂ g (Ah hW r)∧
  ∀ᵐ z,z∈Ah hW r→ h z=g z) :
 ∃ w:ℂ->ℂ,Ac ℂ w U∧∀ᵐ z,z∈U->w z=h z:=by
 classical
 choose! r hr g hg Qw using H;have JE:∀ x∈U,∀ y∈U,EqOn (g x) (g y) (Ah x (r x)∩Ah y (r y)):=by
  intro x hx y hy;have ho:Av (Ah x (r x)∩Ah y (r y)):=Ag.inter Ag;refine NO (μ:=volume) ((G8 ho.measurableSet).2 ?_) ho
   ((hg x hx).continuousOn.mono AY) ((hg y hy).continuousOn.mono DQ);filter_upwards[Qw x hx,Qw y hy] with z h1 h2 hz;rw[← h1 hz.1,h2 hz.2]
 have hw:∀ x∈U,∀ y∈U,y∈Ah x (r x)→ g y y=g x y:=λx hx y hy Yv=>
  JE y hy x hx ⟨An (hr y hy),Yv⟩;refine ⟨λz=>g z z,λx hx=>?_,?_⟩
 ·have h1:Aa ℂ (g x) x:=
   (hg x hx).differentiableAt (Ag.mem_nhds (An (hr x hx)));refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt;filter_upwards[hU.mem_nhds hx,Ag.mem_nhds (An (hr x hx))] with y h2 h3;exact hw x hx y h2 h3
 ·rw[ae_iff];refine measure_null_of_locally_null _ λx hx=>?_;have Y8:x∈U:=by
   by_contra h';exact hx λh2=>absurd h2 h'
  refine ⟨_,inter_mem_nhdsWithin _ (Ag.mem_nhds (An (hr x Y8))),?_⟩;refine LP ?_ (ae_iff.1 (Qw x Y8));rintro z ⟨hz,QV⟩ h2;exact hz λJJ=>(hw x Y8 z JJ QV).trans (h2 QV).symm
lemma POU.dual_weak [AN E] (P:POU C) (hC:zT C) (m:Fin P.N->ℂ->ℂ)
 (hm:∀ k,NM (m k) 2 (volume.restrict (C (P.c k)).target))
 (Hb:∀ u,zS C u→∑ k,∫ z in (C (P.c k)).target,conj (m k z)*
  ((Real.sqrt (P.ρ k ((C (P.c k)).symm z)):ℂ)*zX (λy=>u ((C (P.c k)).symm y)) z)=0)
 (i:E) {φ:ℂ->ℂ} (hφ:Bn ℝ ∞ φ) (hc:A8 φ) (ht:B1 φ⊆(C i).target) :
 ∫ z,P.wF m i z*zX φ z=0:=by
 have h0:∀ z,z∉B1 φ→φ z=0:=λz hz=>AB hz;have QJ:∀ z,z∉B1 φ→ zX φ z=0:=λz hz=>
  AB λh=>hz (Hv h);have hF:=λj y hy=>HU hC (i:=i) (j:=j) (y:=y) hc ht h0 hφ hy;have QA:A0 (zX φ):=
  (Dc.1 (h8 F5 hφ.contDiffOn)).continuous;have h1:=P.wF_pair hC m hm i QA hc ht QJ;have h2:=Hb (HM C i φ) λj y hy=>(hF j y hy).1.contDiffWithinAt;have h3:∑ k,∫ z in (C (P.c k)).target,conj (m k z)*
  ((Real.sqrt (P.ρ k ((C (P.c k)).symm z)):ℂ)*h7 C i (zX φ) (P.c k) z)=0:=by
  rw[← h2];refine AJ rfl λk _=>
   AR (C (P.c k)).open_target.measurableSet λz hz=>?_;beta_reduce;rw[(hF _ z hz).2]
 rw[h3,Bz λz hz=>by
  rw[QJ z λh=>hz (ht h),AW]] at h1
 rw[h1];exact DK (DD _ λz=>Ct _ _)
lemma POU.dual_form [AN E] (P:POU C) (hC:zT C) (m:Fin P.N->ℂ->ℂ) {w:E->ℂ->ℂ}
 (hw:∀ i,Ac ℂ (w i) (C i).target)
 (KO:∀ i,∀ᵐ z,z∈(C i).target->w i z=P.wF m i z):zV C w:=by
 refine ⟨hw,λi j x hi hj=>?_⟩;have ho:=((C i).symm ≫ₕ C j).open_source;have aJ:=((C j).symm ≫ₕ C i).open_source;have hT:=λz (hz:z∈((C i).symm ≫ₕ C j).source)=>hZ hC (i:=i) (j:=j) hz.1 hz.2;have QQ:volume ((λy=>C i ((C j).symm y)) ''
  ({y | ¬ (y∈(C j).target->w j y=P.wF m j y)}∩((C j).symm ≫ₕ C i).source))=0:=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (λy hy=>
   ((hV hC hy.2.1 hy.2.2).restrictScalars ℝ).differentiableWithinAt)
   (LP AY (ae_iff.1 (KO j)));have key:EqOn (w i) (λz=>w j (C j ((C i).symm z))*deriv (λy=>C j ((C i).symm y)) z)
  ((C i).symm ≫ₕ C j).source:=by
  refine NO (μ:=volume) ((G8 ho.measurableSet).2 ?_) ho
   ((hw i).continuousOn.mono λz hz=>hz.1) (M9 ?_ λz hz=>(hT z hz).2.continuousWithinAt)
  ·filter_upwards[KO i,measure_eq_zero_iff_ae_notMem.1 QQ] with z h1 h2 hz;rw[h1 hz.1,P.wF_trans hC m hz.1 hz.2];have hl:(C j).symm (C j ((C i).symm z))=(C i).symm z:=(C j).left_inv hz.2;have h3:w j (C j ((C i).symm z))=P.wF m j (C j ((C i).symm z)):=by
    by_contra h4;refine h2 ⟨C j ((C i).symm z),⟨λh5=>h4 (h5 ((C j).map_source hz.2)),
     (C j).map_source hz.2,?_⟩,?_⟩
    ·show (C j).symm (C j ((C i).symm z))∈(C i).source;rw[hl];exact (C i).map_target hz.1
    ·beta_reduce;rw[hl,(C i).right_inv hz.1]
   rw[h3]
  ·exact (hw j).continuousOn.comp (λz hz=>(hT z hz).1.continuousAt.continuousWithinAt)
    λz hz=>(C j).map_source hz.2
 have h:=key (show C i x∈((C i).symm ≫ₕ C j).source from ⟨(C i).map_source hi,by
  show (C i).symm (C i x)∈(C j).source;rwa [(C i).left_inv hi]⟩)
 beta_reduce at h;rwa [(C i).left_inv hi] at h
lemma POU.dual_pair [AN E] (P:POU C) (hC:zT C) (m:Fin P.N->ℂ->ℂ)
 (hm:∀ k,NM (m k) 2 (volume.restrict (C (P.c k)).target)) {w:E->ℂ->ℂ}
 (KO:∀ i,∀ᵐ z,z∈(C i).target->w i z=P.wF m i z) {b:E->ℂ->ℂ} (hb:zW C b) :
 ∑ k,∫ z in (C (P.c k)).target,conj (m k z)*
  ((Real.sqrt (P.ρ k ((C (P.c k)).symm z)):ℂ)*b (P.c k) z) =
   P.int (λi z=>b i z*w i z):=by
 choose K hK hY K5 using P.supp;have Ht:∀ k,∀ z∈(C (P.c k)).target,z∉K k→ P.ρ k ((C (P.c k)).symm z)=0:=by
  intro k z hz H9;by_contra h;obtain ⟨y,hy,HK⟩:=K5 k _ h;exact H9 ((C (P.c k)).symm.injOn (hY k hy) hz HK ▸ hy)
 let A:Fin P.N->ℂ->ℂ:=λl=>(C (P.c l)).target.indicator
  λz=>(P.ρ l ((C (P.c l)).symm z):ℂ)*b (P.c l) z;have Q5:∀ l,Bn ℝ ∞ (A l):=λl=>Kx (C (P.c l)).open_target (hK l) (hY l)
  ((Cg.contDiff.comp_contDiffOn (P.smooth l (P.c l))).mul (hb.1 _)) λz hz H9=>by
   rw[Ht l z hz H9];simp
 have KV:∀ l z,z∉K l→ A l z=0:=λl z hz=>by
  by_cases h:z∈(C (P.c l)).target
  ·simp only[A,indicator_of_mem h,Ht l z h hz];simp
  ·simp only[A,AG h]
 have KK:∀ l j,∀ y∈(C j).target,h7 C (P.c l) (A l) j y =
  (P.ρ l ((C j).symm y):ℂ)*b j y:=by
  intro l j y hy;simp only[h7];split_ifs with hs
  ·have h2:=hb.2 j (P.c l) _ ((C j).map_target hy) hs;rw[(C j).right_inv hy] at h2;simp only[A,indicator_of_mem ((C (P.c l)).map_source hs),(C (P.c l)).left_inv hs];rw[h2];ring
  ·have:P.ρ l ((C j).symm y)=0:=by
    by_contra h;obtain ⟨z,hz,YE⟩:=K5 l _ h;exact hs (YE ▸ (C (P.c l)).map_target (hY l hz))
   rw[this];simp
 have K3:∀ l k,Bd (λz=>conj (m k z)*
  ((Real.sqrt (P.ρ k ((C (P.c k)).symm z)):ℂ)*h7 C (P.c l) (A l) (P.c k) z))
  (C (P.c k)).target:=by
  intro l k;have h1:Bd (λz=>conj (m k z)) (K k):=by
   have:Fy (volume.restrict (K k)):=Gj.2 (hK k).measure_lt_top.ne;exact L5.toContinuousLinearMap.integrable_comp
    (((hm k).mono_measure (Measure.restrict_mono (hY k) E9)).integrable one_le_two)
  have h2:AO (λz=>(Real.sqrt (P.ρ k ((C (P.c k)).symm z)):ℂ)*
   ((P.ρ l ((C (P.c k)).symm z):ℂ)*b (P.c k) z)) (C (P.c k)).target:=
   (B2.comp_continuousOn (P.smooth k (P.c k)).continuousOn.sqrt).mul
    ((B2.comp_continuousOn (P.smooth l (P.c k)).continuousOn).mul
     (hb.1 _).continuousOn);refine IntegrableOn.congr_fun ((h1.mul_continuousOn (h2.mono (hY k)) (hK k)).of_forall_sdiff_eq_zero
   (C (P.c k)).open_target.measurableSet λz hz=>?_) (λz hz=>?_)
   (C (P.c k)).open_target.measurableSet
  ·beta_reduce;rw[Ht k z hz.1 hz.2];simp
  ·beta_reduce;rw[KK l _ z hz]
 have hR:P.int (λi z=>b i z*w i z)=∑ l,∫ z in (C (P.c l)).target,A l z*P.wF m (P.c l) z:=by
  refine AJ rfl λl _=>
   setIntegral_congr_ae (C (P.c l)).open_target.measurableSet ?_;filter_upwards[KO (P.c l)] with z h1 hz;simp only[A,indicator_of_mem hz];rw[h1 hz];ring
 rw[hR,← AJ rfl λl _=>
  P.wF_pair hC m hm (P.c l) (Q5 l).continuous (hK l) (hY l) (KV l),Ft];refine AJ rfl λk _=>?_;rw[← D5 _ λl _=>K3 l k];refine AR (C (P.c k)).open_target.measurableSet λz hz=>?_;beta_reduce;have h1:∑ l,(P.ρ l ((C (P.c k)).symm z):ℂ)=1:=by exact_mod_cast P.sum _
 rw[AJ rfl λl _=>by rw[KK l _ z hz],← BP,← BP,
  ← CC,h1,CD]
theorem POU.dual_holo [AN E] (P:POU C) (hC:zT C) (m:Fin P.N->ℂ->ℂ)
 (hm:∀ k,NM (m k) 2 (volume.restrict (C (P.c k)).target))
 (Hb:∀ u,zS C u→∑ k,∫ z in (C (P.c k)).target,conj (m k z)*
  ((Real.sqrt (P.ρ k ((C (P.c k)).symm z)):ℂ)*zX (λy=>u ((C (P.c k)).symm y)) z)=0) :
 ∃ w,zV C w∧∀ b,zW C b→∑ k,∫ z in (C (P.c k)).target,conj (m k z)*
  ((Real.sqrt (P.ρ k ((C (P.c k)).symm z)):ℂ)*b (P.c k) z) =
   P.int (λi z=>b i z*w i z):=by
 choose w hw KO using λi=>HY (C i).open_target λhW Kq=>
  YM (C i).open_target (P.wF_li hC m hm i) (λφ h1 h2 h3=>P.dual_weak hC m hm Hb i h1 h2 h3) Kq;exact ⟨w,P.dual_form hC m hw KO,λb hb=>P.dual_pair hC m hm KO hb⟩
end Hd
section Gl
variable {E:Type} [Ad E] {C:E→ Ai E ℂ}
theorem POU.l2_dense [AN E] [A9 E] [A3 E] (P:POU C) (hC:zT C)
 {a:E->ℂ->ℂ} (ha:zW C a)
 (Hb:∀ w,zV C w→ P.int (λi z=>a i z*w i z)=0) {ε:ℝ} (hε:0<ε) :
 ∃ u,zS C u∧∑ k,∫ z in (C (P.c k)).target,P.ρ k ((C (P.c k)).symm z)*
  ‖zX (λy=>u ((C (P.c k)).symm y)) z-a (P.c k) z‖^2<ε:=by
 refine P.l2_reduce ha (λm hm JM=>?_) hε;obtain ⟨w,hw,aA⟩:=P.dual_holo hC m hm JM;rw[aA a ha];exact Hb w hw
end Gl
section Rs
open Complex
variable {E:Type} [Ad E] {C:E→ Ai E ℂ}
lemma zM (hC:zT C) {i j:E} {z:ℂ} (hz:z∈(C i).target)
 (hj:(C i).symm z∈(C j).source):Aa ℂ (λz=>C j ((C i).symm z)) z:=by
 have:=hC.2 i j _ ((C i).map_target hz) hj;rwa [(C i).right_inv hz] at this
lemma zN {w:E->ℂ->ℂ} (hw:zV C w) {i j:E} {z:ℂ} (hz:z∈(C i).target)
 (hj:(C i).symm z∈(C j).source) :
 w i z=w j (C j ((C i).symm z))*deriv (λz=>C j ((C i).symm z)) z:=by
 have:=hw.2 i j _ ((C i).map_target hz) hj;rwa [(C i).right_inv hz] at this
lemma zO {i x:E} (hx:x∈(C i).source):BM (C i).symm (𝓝 (C i x)) (𝓝 x):=by
 have:=(C i).continuousAt_symm ((C i).map_source hx);rwa [Aj,(C i).left_inv hx] at this
lemma zP {i j x:E} (hi:x∈(C i).source) (hj:x∈(C j).source) :
 ∀ᶠ z in 𝓝 (C i x),z∈(C i).target∧(C i).symm z∈(C j).source:=
 ((C i).open_target.eventually_mem ((C i).map_source hi)).and
  ((zO hi).eventually ((C j).open_source.eventually_mem hj))
lemma zQ [A9 E] [A3 E] (hC:zT C) (U:E->ℝ)
 (Hi:∀ e,∃ h:ℂ->ℂ,(∀ᶠ z in 𝓝 (C e e),Aa ℂ h z)∧
  ∀ᶠ y in 𝓝 e,U y=‖h (C e y)‖) (e:E) (h:ℂ->ℂ)
 (hd:∀ᶠ z in 𝓝 (C e e),Aa ℂ h z) (hU:∀ᶠ y in 𝓝 e,U y=‖h (C e y)‖) :
 ∀ᶠ z in 𝓝 (C e e),h z=h (C e e):=by
 have key:∀ (e:E) (h:ℂ->ℂ),(∀ᶠ z in 𝓝 (C e e),Aa ℂ h z)→
  (∀ᶠ y in 𝓝 e,U y=‖h (C e y)‖)->(∀ y,U y≤ U e)→
  ∀ᶠ z in 𝓝 (C e e),h z=h (C e e):=by
  intro e h hd hU YD;refine Gs hd ?_;filter_upwards[(zO (hC.1 e)).eventually hU,zP (hC.1 e) (hC.1 e)] with z hz hzt;rw[(C e).right_inv hzt.1] at hz;simp only[Function.comp_apply];rw[← hz,← hU.self_of_nhds];exact YD _
 have YT:A0 U:=by
  refine BY.2 λe=>?_;obtain ⟨h,hd,hU⟩:=Hi e;exact (Bh (g:=h) hd.self_of_nhds.continuousAt
   ((C e).continuousAt (hC.1 e))).norm.congr (hU.mono λy hy=>hy.symm)
 obtain ⟨m,-,hm⟩:=DN.exists_isMaxOn Lx YT.continuousOn;have QE:IsClopen {y | U y=U m}:=by
  refine ⟨GF YT Ap,C5.2 λe (he:U e=U m)=>?_⟩;obtain ⟨h,hd,hU⟩:=Hi e;filter_upwards[hU,((C e).continuousAt (hC.1 e)).eventually
   (key e h hd hU λy=>he ▸ hm (Dn y))] with y hy Q2;rw[hy,Q2,← hU.self_of_nhds,he]
 have Qt:∀ y,U y=U m:=G5.1 (QE.eq_univ ⟨m,rfl⟩);exact key e h hd hU λy=>by rw[Qt y,Qt e]
lemma zR [A9 E] [A3 E] (hC:zT C) (u:E->ℂ)
 (hu:∀ e,∀ᶠ z in 𝓝 (C e e),Aa ℂ (λz=>u ((C e).symm z)) z) (x y:E) :
 u x=u y:=by
 have hs:∀ e,∀ᶠ y in 𝓝 e,(C e).symm (C e y)=y:=λe=>(C e).eventually_left_inverse (hC.1 e);have Hi:∀ e,∀ᶠ y in 𝓝 e,‖u y‖=‖u ((C e).symm (C e y))‖:=λe=>
  (hs e).mono λy hy=>by rw[hy]
 refine IsLocallyConstant.apply_eq_of_preconnectedSpace
  ((D6 u).2 λe=>?_) x y;filter_upwards[((C e).continuousAt (hC.1 e)).eventually (zQ hC (λy=>‖u y‖)
  (λe=>⟨_,hu e,Hi e⟩) e _ (hu e) (Hi e)),hs e] with y hy Ka;rwa [Ka,(C e).left_inv (hC.1 e)] at hy
end Rs
section Up
open Complex
variable {E:Type} [Ad E] {C:E→ Ai E ℂ}
lemma POU.up_one [AN E] (P:POU C) (hC:zT C) :
 ∃ (K':Fin P.N→ Set ℂ) (M:Fin P.N->ℝ),
  (∀ k,Bq (K' k)∧K' k⊆(C (P.c k)).target∧0≤ M k)∧
  ∀ (a:E->ℂ->ℂ) (u:E->ℂ) (t:ℝ),zW C a→ zS C u→0< t→
   (∑ k,∫ z in (C (P.c k)).target,P.ρ k ((C (P.c k)).symm z)*
    ‖zX (λy=>u ((C (P.c k)).symm y)) z-a (P.c k) z‖^2< t^2)→
   ∃ (v:E->ℂ) (e:Fin P.N->ℂ->ℂ),zS C v∧(∀ k z,z∉K' k→ e k z=0)∧
    (∀ k z,‖e k z‖≤ M k*t)∧∀ j,∀ y∈(C j).target,
     zX (λy=>v ((C j).symm y)) y-a j y=-∑ k,h7 C (P.c k) (e k) j y:=by
 choose K hK hY K5 using P.supp;choose χ K' M hχ Kz K9 Ke KN hM hb using λk=>K2 (C (P.c k)).open_target (hK k) (hY k);refine ⟨K',M,λk=>⟨Kz k,K9 k,hM k⟩,λa u t ha hu ht YC=>?_⟩;let b:E->ℂ->ℂ:=λj z=>zX (λy=>u ((C j).symm y)) z-a j z;have Y4:∀ j,B3 ℝ ∞ (b j) (C j).target:=λj=>
  (h8 (C j).open_target (hu j)).sub (ha.1 j);have a3:∀ i j z,z∈(C i).target->(C i).symm z∈(C j).source→
  b i z=b j (C j ((C i).symm z))*conj (deriv (λz=>C j ((C i).symm z)) z):=by
  intro i j z hz hj;have h2:=ha.2 i j _ ((C i).map_target hz) hj;rw[(C i).right_inv hz] at h2;simp only[b];rw[KI hC hu hz hj,h2,Gc]
 have Ht:∀ k,∀ z∈(C (P.c k)).target,z∉K k→ P.ρ k ((C (P.c k)).symm z)=0:=by
  intro k z hz H9;by_contra h;obtain ⟨y,hy,HK⟩:=K5 k _ h;exact H9 ((C (P.c k)).symm.injOn (hY k hy) hz HK ▸ hy)
 have YG:∀ k x,P.ρ k x≤1:=λk x=>
  (FC (λi _=>P.nonneg i x) (Er k)).trans_eq (P.sum x);let g:Fin P.N->ℂ->ℂ:=λk=>(C (P.c k)).target.indicator
  λz=>(P.ρ k ((C (P.c k)).symm z):ℂ)*b (P.c k) z;have YL:∀ k,Bn ℝ ∞ (g k):=λk=>Kx (C (P.c k)).open_target (hK k) (hY k)
  ((Cg.contDiff.comp_contDiffOn (P.smooth k (P.c k))).mul (Y4 _)) λz hz H9=>by
   rw[Ht k z hz H9];simp
 have Qd:∀ k z,z∉K k→ g k z=0:=λk z hz=>by
  by_cases h:z∈(C (P.c k)).target
  ·simp only[g,indicator_of_mem h,Ht k z h hz];simp
  ·simp only[g,AG h]
 have KQ:∀ k,A8 (g k):=λk=>Bl (hK k) (Qd k);let e:Fin P.N->ℂ->ℂ:=λk z=>cT (g k) z*zX (χ k) z;let A:Fin P.N->ℂ->ℂ:=λk z=>χ k z*cT (g k) z;have Q5:∀ k,Bn ℝ ∞ (A k):=λk=>(hχ k).mul (H1 (YL k) (KQ k));have KV:∀ k z,z∉K' k→ A k z=0:=λk z hz=>by simp only[A,(Ke k z hz).1,AW]
 have a0:∀ k,zX (A k)=λz=>g k z+e k z:=λk=>funext λz=>by
  rw[show zX (A k) z=_ from H0 ((hχ k).contDiffAt.differentiableAt (by simp))
   ((H1 (YL k) (KQ k)).contDiffAt.differentiableAt (by simp)),Ha (YL k) (KQ k)];by_cases hz:z∈K k
  ·rw[KN k z hz,CD]
  ·rw[Qd k z hz,BG]
 have KT:∀ k z,0≤ P.ρ k ((C (P.c k)).symm z)*‖b (P.c k) z‖^2:=λk z=>
  C1 (P.nonneg _ _) (by positivity);have KK:∀ k j,∀ y∈(C j).target,h7 C (P.c k) (zX (A k)) j y =
  (P.ρ k ((C j).symm y):ℂ)*b j y+h7 C (P.c k) (e k) j y:=by
  intro k j y hy;simp only[h7,a0];split_ifs with hs
  ·have:g k (C (P.c k) ((C j).symm y)) =
    (P.ρ k ((C j).symm y):ℂ)*b (P.c k) (C (P.c k) ((C j).symm y)):=by
    simp only[g,indicator_of_mem ((C (P.c k)).map_source hs),(C (P.c k)).left_inv hs]
   rw[this,a3 j (P.c k) y hy hs];ring
  ·have:P.ρ k ((C j).symm y)=0:=by
    by_contra h;obtain ⟨z,hz,YE⟩:=K5 k _ h;exact hs (YE ▸ (C (P.c k)).map_target (hY k hz))
   rw[this];simp
 have hF:=λk j y hy=>HU hC (j:=j) (y:=y) (Kz k) (K9 k) (KV k) (Q5 k) hy;refine ⟨λx=>u x-∑ k,HM C (P.c k) (A k) x,e,λj y hy=>?_,λk z hz=>by
  simp only[e,(Ke k z hz).2,BG],λk z=>?_,λj y hy=>?_⟩
 ·exact ((H6 hu hy).sub (FF λk _=>(hF k j y hy).1)).contDiffWithinAt
 ·refine hb k (g k) (λz=>P.ρ k ((C (P.c k)).symm z)*‖b (P.c k) z‖^2) t ht (Qd k)
   (λz hz=>?_) (λz _=>KT k z) ?_ ?_ z
  ·simp only[g,indicator_of_mem (hY k hz),Bi,AU,Real.norm_of_nonneg (P.nonneg _ _),
    FI];have h1:=YG k ((C (P.c k)).symm z);have h2:=P.nonneg k ((C (P.c k)).symm z);exact E4 (by nlinarith) (by positivity)
  ·exact (((((P.smooth k (P.c k)).continuousOn.mul ((Y4 _).continuousOn.norm.pow 2)).mono
    (hY k)).integrableOn_compact (hK k))).of_forall_sdiff_eq_zero
    (C (P.c k)).open_target.measurableSet λz hz=>by
     show P.ρ k ((C (P.c k)).symm z)*‖b (P.c k) z‖^2=0;rw[Ht k z hz.1 hz.2,AW]
  ·exact (FC (f:=λk=>∫ z in (C (P.c k)).target,
    P.ρ k ((C (P.c k)).symm z)*‖b (P.c k) z‖^2)
    (λi _=>GY λz=>KT i z) (Er k)).trans_lt YC
 ·have hd:=λk=>(hF k j y hy).1.differentiableAt (n:=∞) (by simp);rw[He ((H6 hu hy).differentiableAt (by simp))
   (EZ λk _=>hd k),HD hd];simp only[(hF _ j y hy).2,KK _ j y hy,Ce,← CC];have h1:∑ k,(P.ρ k ((C j).symm y):ℂ)=1:=by exact_mod_cast P.sum ((C j).symm y)
  rw[h1];simp only[b];ring
end Up
section Global
variable {E:Type} [Ad E] {C:E→ Ai E ℂ}
def Yy {E:Type} [Ad E] (C:E→ Ai E ℂ) (b:ℕ→ E->ℂ->ℂ):Prop:=
 ∀ e,∃ r > 0,∃ K,Al (C e e) r⊆(C e).target∧∀ (n:ℕ),∀ z∈Al (C e e) r,‖b n e z‖≤ K/((n:ℝ)+1)
theorem POU.upgrade [AN E] [A9 E] (P:POU C) (hC:zT C) {a:E->ℂ->ℂ} (ha:zW C a)
 (h:∀ ε:ℝ,0<ε->∃ u,zS C u∧∑ k,∫ z in (C (P.c k)).target,P.ρ k ((C (P.c k)).symm z)*‖zX (λy=>u ((C (P.c k)).symm y)) z-a (P.c k) z‖^2<ε) :
 ∃ v:ℕ→ E->ℂ,(∀ n,zS C (v n))∧Yy C (λn i z=>zX (λy=>v n ((C i).symm y)) z-a i z):=by
 obtain ⟨K',M,hK,Yo⟩:=P.up_one hC;have hn:∀ n:ℕ,0<1/((n:ℝ)+1):=λn=>by positivity
 choose u hu JR using λn:ℕ=>h ((1/((n:ℝ)+1))^2) (Mh (hn n) 2);choose v e hv JO Jx hve using λn=>Yo a (u n) _ ha (hu n) (hn n) (JR n);refine ⟨v,hv,λx=>?_⟩;choose D hD JK using λk=>Kr hC (P.c k) x (hK k).1 (hK k).2.1;obtain ⟨r,hr,YK⟩:=BV.eventually_iff.1 ((Eo.2 JK).and
  ((C x).open_target.eventually_mem ((C x).map_source (hC.1 x))));refine ⟨r,hr,∑ k,D k*M k,λz hz=>(YK hz).2,λn z hz=>?_⟩;beta_reduce;rw[hve n x z (YK hz).2,Ge,div_eq_mul_one_div,CC];refine (NU _ _).trans (Mv λk _=>?_);rw[Bw];exact (YK hz).1 k (e n k) _ (C1 (hK k).2.2 (hn n).le) (JO n k) (Jx n k)
end Global
section Cp
variable {E:Type} [Ad E] {C:E→ Ai E ℂ}
lemma Kv (c:ℂ) {r:ℝ} (hr:0< r):∃ χ:ℂ->ℂ,Bn ℝ ∞ χ∧
 (∀ z∈Ah c (r/2),χ z=1)∧(∀ z,z∉Al c r→χ z=0)∧∀ z,‖χ z‖≤1:=by
 let f:NR c:=⟨r/2,r,by positivity,by linarith⟩
 refine ⟨λz=>(f z:ℂ),Cg.contDiff.comp f.contDiff,λz hz=>?_,λz hz=>?_,
  λz=>?_⟩
 ·have:f z=1:=f.one_of_mem_closedBall (At hz);simp[this]
 ·have:f z=0:=f.zero_of_le_dist (by
   have:=lt_of_not_ge (λh=>hz (Bo.2 h));exact this.le)
  simp[this]
 ·rw[AU,Real.norm_of_nonneg f.nonneg];exact f.le_one
lemma Hj {T:Set ℂ} (hT:Av T) {c:ℂ} {r:ℝ} (KP:Al c r⊆T) {χ g:ℂ->ℂ}
 (hχ:Bn ℝ ∞ χ) (h0:∀ z,z∉Al c r→χ z=0) (hg:B3 ℝ ∞ g T) :
 Bn ℝ ∞ (λz=>χ z*g z):=by
 rw[Cw];intro z;by_cases hz:z∈T
 ·exact hχ.contDiffAt.mul (hg.contDiffAt (hT.mem_nhds hz))
 ·have h:(λz=>χ z*g z) =ᶠ[𝓝 z] λ_=>0:=by
   filter_upwards[EW.isOpen_compl.mem_nhds (λh=>hz (KP h):z∈(Al c r)ᶜ)]
    with y hy;rw[h0 y hy,AW]
  exact AC.congr_of_eventuallyEq h
lemma KE {T:Set ℂ} (hT:Av T) {c:ℂ} {r:ℝ} (hr:0< r) (KP:Al c r⊆T) (M:ℝ)
 {η:ℝ} (hη:0<η):∃ δ > 0,∀ g:ℂ->ℂ,B3 ℝ ∞ g T→
  (∀ z∈Al c r,‖g z‖≤ M∧‖zX g z‖≤ M)->∀ z,Dm z c<δ→‖g z-g c‖≤η:=by
 obtain ⟨χ,hχ,h1,h0,Y9⟩:=Kv c hr;have Y7:A0 (zX χ):=
  (Dc.1 (h8 F5 (Dc.2 hχ))).continuous;obtain ⟨L,hL⟩:=(isCompact_closedBall c r).exists_bound_of_continuousOn Y7.continuousOn;have JG:c∈Al c r:=Cl hr.le;have Y2:0≤ L:=(A2 _).trans (hL c JG);obtain ⟨δ,hδ,h⟩:=KJ c r hη (M:=(|M| + |M| *L)+1) (by positivity);refine ⟨min δ (r/2),Df hδ (by positivity),λg hg hb z hz=>?_⟩;have hG:=Hj hT KP hχ h0 hg;have Q9:A8 (λz=>χ z*g z):=
  Bl (isCompact_closedBall c r) λz hz=>by rw[h0 z hz,AW]
 have QB:∀ z,cT (zX λz=>χ z*g z) z=χ z*g z:=λz=>
  H5 (hG.of_le (by simp)) Q9 z;have Y6:A0 (zX λz=>χ z*g z):=
  (Dc.1 (h8 F5 (Dc.2 hG))).continuous;have QM:∀ x,x∉Al c r→ zX (λz=>χ z*g z) x=0:=λx hx=>by
  have:(λz=>χ z*g z) =ᶠ[𝓝 x] λ_=>0:=by
   filter_upwards[EW.isOpen_compl.mem_nhds hx] with y hy;rw[h0 y hy,AW]
  rw[h6 this,hP (Ak _)]
 have h2:=h _ Y6 (λx=>?_) QM z c (hz.trans_le (Bg _ _))
 ·rwa [QB,QB,h1 z (hz.trans_le (AM _ _)),h1 c (An (by positivity)),
   CD,CD] at h2
 ·by_cases hx:x∈Al c r
  ·have aB:=(hg.contDiffAt (hT.mem_nhds (KP hx))).differentiableAt (by simp);rw[H0 (hχ.differentiable (by simp) x) aB];have e1:‖χ x*zX g x‖≤1* |M| :=by
    rw[Bi];exact CW (Y9 x) ((hb x hx).2.trans (Ef _)) (A2 _) F3
   have e2:‖g x*zX χ x‖≤ |M| *L:=by
    rw[Bi];exact CW ((hb x hx).1.trans (Ef _)) (hL x hx) (A2 _) (In _)
   linarith[BC (χ x*zX g x) (g x*zX χ x)]
  ·rw[QM x hx,BH];positivity
lemma Ks {T:Set ℂ} (hT:Av T) {c:ℂ} {r:ℝ} (hr:0< r) (KP:Al c r⊆T)
 {a g:ℂ->ℂ} {G:ℕ->ℂ->ℂ} (ha:B3 ℝ ∞ a T) (hG:∀ n,B3 ℝ ∞ (G n) T)
 (h1:∀ ε > 0,∀ᶠ n in EY,∀ z∈Al c r,‖G n z-g z‖≤ε)
 (h2:∀ ε > 0,∀ᶠ n in EY,∀ z∈Al c r,‖zX (G n) z-a z‖≤ε) :
 B3 ℝ ∞ g (Ah c (r/2))∧∀ z∈Ah c (r/2),zX g z=a z:=by
 obtain ⟨χ,hχ,KN,h0,Y9⟩:=Kv c hr;have Q4:Ah c (r/2)⊆Al c r:=
  (Ar (by linarith)).trans At;have KL:∀ f:ℂ->ℂ,A8 (λz=>χ z*f z):=λf=>
  Bl (isCompact_closedBall c r) λz hz=>by rw[h0 z hz,AW]
 have Q5:=Hj hT KP hχ h0 ha;have Y4:∀ n,B3 ℝ ∞ (λz=>zX (G n) z-a z) T:=λn=>
  (h8 hT (hG n)).sub ha;have Yq:=λn=>Hj hT KP hχ h0 (Y4 n);set A:=cT λz=>χ z*a z with hA;set H:ℕ->ℂ->ℂ:=λn=>cT λz=>χ z*(zX (G n) z-a z) with hH;have Jj:Bn ℝ ∞ A:=H1 Q5 (KL _);have JA:∀ n,Bn ℝ ∞ (H n):=λn=>H1 (Yq n) (KL _);have Ya:∀ n,∀ z∈T,Aa ℝ (G n) z:=λn z hz=>
  ((hG n).contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp);have QY:∀ z,Aa ℝ A z:=λz=>Jj.differentiable (by simp) z;have YY:∀ n z,Aa ℝ (H n) z:=λn z=>(JA n).differentiable (by simp) z;have hhol:∀ n,Ac ℂ (λz=>G n z-A z-H n z) (Ah c (r/2)):=by
  intro n z hz;have Qa:=KP (Q4 hz);refine (Hg (((Ya n z Qa).fun_sub (QY z)).fun_sub (YY n z)) ?_).differentiableWithinAt;rw[He ((Ya n z Qa).fun_sub (QY z)) (YY n z),He (Ya n z Qa) (QY z),hA,hH,
   Ha Q5 (KL _),Ha (Yq n) (KL _),KN z hz];ring
 obtain ⟨K,hK,Js⟩:=K6 c r;have QS:TendstoUniformlyOn (λn z=>G n z-A z-H n z) (λz=>g z-A z) EY
  (Ah c (r/2)):=by
  rw[GH];intro ε hε;filter_upwards[h1 (ε/4) (by positivity),h2 (ε/(4*K)) (by positivity)] with n e1 e2 z hz;have f1:=e1 z (Q4 hz);have f2:‖H n z‖≤ K*(ε/(4*K)):=by
   refine Js _ _ (Yq n).continuous (λx=>?_) (λx hx=>by rw[h0 x hx,AW]) z (Q4 hz);by_cases hx:x∈Al c r
   ·rw[Bi]
    calc ‖χ x‖*_≤1*(ε/(4*K)):=CW (Y9 x) (e2 x hx) (A2 _) F3
     _=_:=CD _
   ·rw[h0 x hx,AW,BH];positivity
  have f3:K*(ε/(4*K))=ε/4:=by field_simp
  rw[Ay,show g z-A z-(G n z-A z-H n z)=H n z-(G n z-g z) by ring];linarith[By (H n z) (G n z-g z)]
 have K0:Ac ℂ (λz=>g z-A z) (Ah c (r/2)):=
  QS.tendstoLocallyUniformlyOn.differentiableOn (Bc hhol) Ag;have Jy:B3 ℝ ∞ (λz=>g z-A z) (Ah c (r/2)):=
  (K0.contDiffOn (n:=∞) Ag).restrict_scalars ℝ;have Ki:g=λz=>(g z-A z)+A z:=by funext z;ring
 refine ⟨by rw[Ki];exact Jy.add Jj.contDiffOn,λz hz=>?_⟩;have hd:=K0.differentiableAt (Ag.mem_nhds hz);rw[Ki,HF (hd.restrictScalars ℝ) (QY z),hP hd,hA,Ha Q5 (KL _),KN z hz];ring
lemma HS (hC:zT C) {u:E->ℂ} (hu:zS C u):A0 u:=by
 rw[BY];intro e;have h1:Aj (λz=>u ((C e).symm z)) (C e e):=
  (hu e).continuousOn.continuousAt ((C e).open_target.mem_nhds ((C e).map_source (hC.1 e)));have h2:Aj (λx=>u ((C e).symm (C e x))) e:=
  Bh (f:=C e) (g:=λz=>u ((C e).symm z)) h1 ((C e).continuousAt (hC.1 e));refine h2.congr ?_;filter_upwards[(C e).open_source.mem_nhds (hC.1 e)] with y hy;rw[(C e).left_inv hy]
lemma Hr [AN E] [A9 E] (hC:zT C) {a:E->ℂ->ℂ} (ha:zW C a)
 {v:ℕ→ E->ℂ} (hv:∀ n,zS C (v n)) {M:ℝ} (hM:∀ n x,‖v n x‖≤ M)
 (hb:Yy C λn i z=>zX (λy=>v n ((C i).symm y)) z-a i z) :
 ∃ u,zS C u∧(∀ i,∀ z∈(C i).target,zX (λy=>u ((C i).symm y)) z=a i z)∧
  ∀ ε > 0,∃ n,∀ x,‖v n x-u x‖≤ε:=by
 let F:ℕ→ BoundedContinuousFunction E ℂ:=λn=>
  BoundedContinuousFunction.mkOfCompact ⟨v n,HS hC (hv n)⟩;have hF:∀ n x,F n x=v n x:=λ_ _=>rfl;have YN:Equicontinuous ((↑):M6 F→ E->ℂ):=by
  intro e;rw[Metric.equicontinuousAt_iff_right];intro ε hε;obtain ⟨r,hr,K,HQ,hK⟩:=hb e;obtain ⟨L,hL⟩:=(isCompact_closedBall (C e e) r).exists_bound_of_continuousOn
   ((ha.1 e).continuousOn.mono HQ);obtain ⟨δ,hδ,h⟩:=KE (C e).open_target hr HQ (max M (L+ |K|)) (Nc hε);have K4:=((C e).continuousAt (hC.1 e)).eventually (Aw _ hδ);filter_upwards[K4,(C e).open_source.mem_nhds (hC.1 e)] with x hx hxs;rintro ⟨_,n,rfl⟩;have:=h _ (hv n e) (λz hz=>⟨(hM n _).trans (NW _ _),?_⟩) (C e x) hx
  ·simp only[(C e).left_inv hxs,(C e).left_inv (hC.1 e)] at this;rw[Gz,Ay];exact E7 this (by linarith)
  ·have e1:=hK n z hz;have e2:=hL z hz;have e3:K/((n:ℝ)+1)≤ |K| :=
    (EB (Ef K) (by positivity)).trans
     (NZ (In _) (by linarith[n.cast_nonneg (α:=ℝ)]));refine le_trans ?_ (NE _ _)
   calc _=‖(zX (λy=>v n ((C e).symm y)) z-a e z)+a e z‖:=by rw[E0]
    _≤_:=(BC _ _).trans (by linarith)
 have Yl:=BoundedContinuousFunction.arzela_ascoli (Al (0:ℂ) M) (isCompact_closedBall _ _)
  (M6 F) (by rintro _ x ⟨n,rfl⟩;exact BB.2 (hM n x)) YN;obtain ⟨u,-,φ,hφ,K0⟩:=Yl.tendsto_subseq λn=>CB (mem_range_self (f:=F) n);have hu:∀ ε > 0,∀ᶠ n in EY,∀ x,‖v (φ n) x-u x‖≤ε:=λε hε=>by
  filter_upwards[(FP.1 K0) ε hε] with n hn x;rw[← Ay];exact ((BoundedContinuousFunction.dist_coe_le_dist (f:=F (φ n)) (g:=u) x)).trans hn.le
 have key:∀ e,∃ r > 0,B3 ℝ ∞ (λz=>u ((C e).symm z)) (Ah (C e e) r)∧
  ∀ z∈Ah (C e e) r,zX (λz=>u ((C e).symm z)) z=a e z:=by
  intro e;obtain ⟨r,hr,K,HQ,hK⟩:=hb e;refine ⟨r/2,by positivity,Ks (C e).open_target hr HQ (G:=λn z=>v (φ n) ((C e).symm z))
   (ha.1 e) (λn=>hv (φ n) e) (λε hε=>(hu ε hε).mono λn hn z _=>hn _) λε hε=>?_⟩;have ht:BM (λn:ℕ=>K/(((φ n:ℕ):ℝ)+1)) EY (𝓝 0):=
   D8.div_atTop (tendsto_atTop_add_const_right _ _
    (Ew.comp hφ.tendsto_atTop));filter_upwards[ht.eventually (Eg hε)] with n hn z hz;exact (hK (φ n) z hz).trans hn.le
 have Hi:∀ i,∀ z∈(C i).target,Bf ℝ ∞ (λy=>u ((C i).symm y)) z∧
  zX (λy=>u ((C i).symm y)) z=a i z:=by
  intro i z hz;set e:=(C i).symm z with he;obtain ⟨r,hr,h1,h2⟩:=key e;have J3:e∈(C i).source:=(C i).map_target hz;have Qk:C i e=z:=(C i).right_inv hz;have hT:Aa ℂ (λy=>C e ((C i).symm y)) z:=by
   have:=hC.2 i e e J3 (hC.1 e);rwa [Qk] at this
  have JI:Bf ℝ ∞ (λy=>C e ((C i).symm y)) z:=by
   have hO:Av ((C i).target∩(C i).symm ⁻¹' (C e).source):=
    (C i).continuousOn_symm.isOpen_inter_preimage (C i).open_target (C e).open_source;have hD:Ac ℂ (λy=>C e ((C i).symm y)) ((C i).target∩(C i).symm ⁻¹' (C e).source):=
    λy hy=>by
     have:=hC.2 i e _ ((C i).map_target hy.1) hy.2;rw[(C i).right_inv hy.1] at this;exact this.differentiableWithinAt
   exact ((hD.contDiffOn (n:=∞) hO).restrict_scalars ℝ).contDiffAt (hO.mem_nhds ⟨hz,hC.1 e⟩)
  have hc:Bf ℝ ∞ (λz=>u ((C e).symm z)) (C e e):=
   h1.contDiffAt (Aw _ hr);have K4:(λy=>u ((C i).symm y)) =ᶠ[𝓝 z] λy=>(λz=>u ((C e).symm z)) (C e ((C i).symm y)):=by
   filter_upwards[((C i).continuousAt_symm hz).eventually ((C e).open_source.mem_nhds (hC.1 e))] with y hy;simp only[(C e).left_inv hy]
  refine ⟨(GV z (g:=λz=>u ((C e).symm z)) hc JI).congr_of_eventuallyEq K4,?_⟩;rw[h6 K4,H8 (T:=λy=>C e ((C i).symm y)) (hc.differentiableAt (by simp)) hT];refine (A4 (λt=>t*_) (h2 _ (An hr))).trans ?_;have:=ha.2 i e e J3 (hC.1 e);rw[Qk] at this;exact this.symm
 refine ⟨u,λi z hz=>(Hi i z hz).1.contDiffWithinAt,λi z hz=>(Hi i z hz).2,λε hε=>?_⟩;obtain ⟨n,hn⟩:=(hu ε hε).exists;exact ⟨φ n,hn⟩
lemma Kg [AN E] [A9 E] [A3 E] (hC:zT C) {a:E->ℂ->ℂ}
 (ha:zW C a) {v:ℕ→ E->ℂ} (hv:∀ n,zS C (v n))
 (hb:Yy C λn i z=>zX (λy=>v n ((C i).symm y)) z-a i z) :
 ∃ u,zS C u∧∀ i,∀ z∈(C i).target,zX (λy=>u ((C i).symm y)) z=a i z:=by
 obtain ⟨p⟩:BX E:=inferInstance;have JP:∀ n i,∀ z∈(C i).target,Aa ℝ (λy=>v n ((C i).symm y)) z:=
  λn i z hz=>((hv n i).contDiffAt ((C i).open_target.mem_nhds hz)).differentiableAt (by simp);set q:ℕ→ E->ℂ:=λn x=>v n x-v n p with hq;have Y0:∀ n,zS C (q n):=λn i=>(hv n i).sub BJ;have YU:∀ n i,∀ z∈(C i).target,
  zX (λy=>q n ((C i).symm y)) z=zX (λy=>v n ((C i).symm y)) z:=λn i z hz=>by
  rw[hq,He (JP n i z hz) (Ak _),hP (Ak _),CF]
 by_cases hB:∃ M,∀ n x,‖q n x‖≤ M
 ·obtain ⟨M,hM⟩:=hB;obtain ⟨u,h1,h2,-⟩:=Hr hC ha Y0 hM λe=>by
   obtain ⟨r,hr,K,HQ,hK⟩:=hb e;exact ⟨r,hr,K,HQ,λn z hz=>by simp only[YU n e z (HQ hz)];exact hK n z hz⟩
  exact ⟨u,h1,h2⟩
 ·exfalso;push_neg at hB;have hS:∀ n,∃ x,∀ y,‖q n y‖≤‖q n x‖:=λn=>by
   obtain ⟨x,-,hx⟩:=DN.exists_isMaxOn Lx (HS hC (Y0 n)).norm.continuousOn;exact ⟨x,λy=>hx (Dn y)⟩
  choose X hX using hS;have hN:∀ m:ℕ,∃ n,(m:ℝ)+1<‖q n (X n)‖:=λm=>by
   obtain ⟨n,x,hx⟩:=hB ((m:ℝ)+1);exact ⟨n,hx.trans_le (hX n x)⟩
  choose N hN using hN;set s:ℕ->ℝ:=λm=>‖q (N m) (X (N m))‖ with hs;have Yu:∀ m,0< s m:=λm=>lt_trans (by positivity) (hN m);set w:ℕ→ E->ℂ:=λm x=>((s m)⁻¹:ℂ)*q (N m) x with hw;have JV:∀ m,zS C (w m):=λm i=>BJ.mul (Y0 (N m) i);have Yp:∀ m,‖((s m)⁻¹:ℂ)‖=(s m)⁻¹:=λm=>by
   rw[D2,AU,Real.norm_of_nonneg (Yu m).le]
  have aE:∀ m x,‖w m x‖≤1:=λm x=>by
   rw[hw];simp only;rw[Bi,Yp,inv_mul_le_iff₀ (Yu m),Cv];exact hX _ x
  have h0:zW C λ_ _=>0:=⟨λi=>BJ,λi j x _ _=>by simp⟩
  obtain ⟨u,h1,h2,h3⟩:=Hr hC h0 JV aE λe=>by
   obtain ⟨r,hr,K,HQ,hK⟩:=hb e;obtain ⟨L,hL⟩:=(isCompact_closedBall (C e e) r).exists_bound_of_continuousOn
    ((ha.1 e).continuousOn.mono HQ);refine ⟨r,hr, |K| +L,HQ,λm z hz=>?_⟩;have Qa:=HQ hz;have Ye:Aa ℝ (λy=>q (N m) ((C e).symm y)) z:=
    ((Y0 (N m) e).contDiffAt ((C e).open_target.mem_nhds Qa)).differentiableAt (by simp);have e0:zX (λy=>w m ((C e).symm y)) z =
    ((s m)⁻¹:ℂ)*zX (λy=>v (N m) ((C e).symm y)) z:=by
    rw[hw,← YU (N m) e z Qa];simp only;rw[H0 (g:=λ_=>((s m)⁻¹:ℂ)) (Ak _) Ye,
     hP (Ak _),BG,CP]
   have e1:=hK (N m) z hz;have e2:=hL z hz;have e3:K/((N m:ℝ)+1)≤ |K| :=
    (EB (Ef K) (by positivity)).trans
     (NZ (In _) (by linarith[(N m).cast_nonneg (α:=ℝ)]));have e4:‖zX (λy=>v (N m) ((C e).symm y)) z‖≤ |K| +L:=by
    calc _=‖(zX (λy=>v (N m) ((C e).symm y)) z-a e z)+a e z‖:=by rw[E0]
     _≤_:=(BC _ _).trans (by linarith)
   show ‖zX (λy=>w m ((C e).symm y)) z-0‖≤_;rw[CF,e0,Bi,Yp,Ig];exact CW (EO (by positivity) (hN m).le) e4 (A2 _) (by positivity)
  obtain ⟨c,hc⟩:∃ c,∀ x,u x=c:=⟨u p,λx=>zR hC u (λe=>by
   filter_upwards[(C e).open_target.mem_nhds ((C e).map_source (hC.1 e))] with z hz;exact Hg (((h1 e).contDiffAt ((C e).open_target.mem_nhds hz)).differentiableAt (by simp)) (h2 e z hz)) x p⟩
  obtain ⟨m,hm⟩:=h3 (1/4) (by norm_num);have k1:=hm p;have k2:=hm (X (N m));have k3:w m p=0:=by simp[hw,hq]
  have k4:‖w m (X (N m))‖=1:=by
   rw[hw];simp only;rw[Bi,Yp];exact Gg (Yu m).ne'
  rw[k3,Ls,Ge,hc] at k1;rw[hc] at k2;have:=DX (w m (X (N m))) c;linarith
end Cp
section Global
variable {E:Type} [Ad E] {C:E→ Ai E ℂ}
theorem POU.z5 [AN E] [A9 E] [A3 E] (P:POU C)
 (hC:zT C) {a:E->ℂ->ℂ} (ha:zW C a)
 (Hb:∀ w,zV C w→ P.int (λi z=>a i z*w i z)=0) :
 ∃ u,zS C u∧∀ i,∀ z∈(C i).target,zX (λy=>u ((C i).symm y)) z=a i z:=by
 obtain ⟨v,hv,hb⟩:=P.upgrade hC ha λε hε=>P.l2_dense hC ha Hb hε;exact Kg hC ha hv hb
theorem Kt {a w:E->ℂ->ℂ} (ha:zW C a) (hw:zV C w) :
 Q3 C (λi z=>a i z*w i z):=by
 refine ⟨λi=>(ha.1 i).continuousOn.mul (hw.1 i).continuousOn,λi j x hi hj=>?_⟩;simp only;rw[ha.2 i j x hi hj,hw.2 i j x hi hj,← EQ];ring
end Global
theorem zG {E:Type} [Ad E] [AN E] [A9 E]
 [A3 E] (C:E→ Ai E ℂ) (hC:zT C) :
 ∃ pair:(E->ℂ->ℂ)->(E->ℂ->ℂ)->ℂ,
  (∀ a,zW C a->(∀ w,zV C w→ pair a w=0)→
   ∃ u,zS C u∧∀ i,∀ z∈(C i).target,zX (λy=>u ((C i).symm y)) z=a i z)∧
  (∀ u w,zS C u→ zV C w→
   pair (λi=>zX (λy=>u ((C i).symm y))) w=0)∧
  (∀ a w i K,zW C a→ zV C w→ Bq K→ K⊆(C i).target→
   (∀ j,∀ z∈(C j).target,(C j).symm z∉(C i).symm '' K→ a j z=0)→
   pair a w=∫ z in (C i).target,a i z*w i z):=by
 obtain ⟨P⟩:=HN hC;refine ⟨λa w=>P.int (λi z=>a i z*w i z),λa ha Hb=>P.z5 hC ha Hb,
  λu w hu hw=>P.int_dbar hC hu hw,λa w i K ha hw hK hY hs=>?_⟩;exact P.int_local hC (Kt ha hw) ⟨hK,hY,λj z hz Km=>by simp only;rw[hs j z hz Km,AW]⟩
end MB
end
export MB (zG zM zN zO zP zQ zR)
section
open Set Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate
namespace MC
section ModuleC
open Complex MeasureTheory
variable {E:Type} [Ad E] {C:E→ Ai E ℂ}
lemma H9 [AN E] [A9 E] (hC:zT C)
 (hE:BX (E ≃ₜ (EH× EH))) :
 ∃ g:E->ℂ,zS C g∧(∀ x,g x≠0)∧¬ ∃ u:E->ℂ,A0 u∧∀ x,g x=exp (u x):=by
 obtain ⟨φ⟩:=hE;let _:Gt ℂ E:=⟨M6 C,C,hC.1,λx=>⟨x,rfl⟩⟩
 have hM:Ip 𝓘(ℝ,ℂ) ∞ E:=by
  refine ES 𝓘(ℝ,ℂ) ∞ E λe e' he KX=>?_;rcases he with ⟨i,rfl⟩;rcases KX with ⟨j,rfl⟩;have hd:Ac ℂ (λz=>C j ((C i).symm z)) ((C i).symm ≫ₕ C j).source:=
   λz hz=>(zM hC hz.1 hz.2).differentiableWithinAt;simpa[Function.comp_def] using
   (hd.contDiffOn (n:=∞) ((C i).symm ≫ₕ C j).open_source).restrict_scalars ℝ
 let k:E->ℂ:=λx=>(φ x).1;have hk:A0 k:=C6.comp (BF.comp φ.continuous);have Hv:∀ x,k x≠0:=λx=>Circle.coe_ne_zero _;obtain ⟨g,hg,-⟩:=hk.exists_contMDiff_approx 𝓘(ℝ,ℂ) (⊤:ℕ∞) (ε:=λ_=>(1:ℝ))
  Ap (λ_=>Dj);have hs:∀ x,g x/k x∈slitPlane:=by
  intro x;have h1:=mem_slitPlane_of_norm_lt_one (z:=g x/k x-1) (by
   rw[div_sub_one (Hv x),Db,show ‖k x‖=1 from Circle.norm_coe _,div_one,
    ← Ay];exact hg x)
  rwa [DP] at h1
 have Hy:∀ x,g x≠0:=λx h=>slitPlane_ne_zero (hs x) (by rw[h,zero_div]);refine ⟨g,λi=>Ii.1 ((g.contMDiff.contMDiffOn (s:=univ)).comp
  (Fo (I:=𝓘(ℝ,ℂ)) (x:=i)) λ_ _=>Dn _),Hy,?_⟩;rintro ⟨u,Qa,hu⟩;let c:ℝ→ E:=λs=>φ.symm (It s,1);have HT:A0 c:=φ.symm.continuous.comp (It.continuous.prodMk Ap);let v:ℝ->ℂ:=λs=>u (c s)-log (g (c s)/k (c s));have hv:∀ s:ℝ,exp (v s)=exp (s*I):=by
  intro s;rw[exp_sub,← hu,Ba (C7 (Hy _) (Hv _)),div_div_cancel₀ (Hy _)];simp[k,c,Circle.coe_exp]
 have KT:A0 v:=(Qa.sub ((g.contMDiff.continuous.div hk Hv).clog hs)).comp HT;have h:=Fg (isCoveringMap_exp.eq_of_comp_eq (g₁:=v) (g₂:=λs:ℝ=>v 0+s*I) KT
  (by fun_prop) (funext λs=>CT (by simp[En,hv])) 0 (by simp)) (2*Real.pi);have hp:v (2*Real.pi)=v 0:=by simp[v,c]
 rw[hp] at h;exact two_pi_I_ne_zero (by push_cast at h;linear_combination -h)
lemma hZ (L:AA× AA→ AA× AA->ℂ)
 (N:AA× AA→ Set (AA× AA))
 (hN:∀ x,Av (N x)) (Ki:∀ x,x∈N x)
 (hc:∀ x y,∀ z∈N x∩N y,∀ᶠ z' in 𝓝 z,L x z'-L y z'=L x z-L y z) :
 ∃ F:AA× AA->ℂ,∀ x,∀ z∈N x,∀ᶠ z' in 𝓝 z,
  F z'-L x z'=F z-L x z:=by
 let P:Set (AA× AA)->(AA× AA->ℂ)→ Prop:=λQ F=>
  ∀ x,∀ z∈N x∩Q,∀ᶠ z' in 𝓝[Q] z,F z'-L x z'=F z-L x z;have HL:∀ Q Q' F,Q⊆Q'→ P Q' F→ P Q F:=λQ Q' F h hF x z hz=>
  GO z h (hF x z ⟨hz.1,h hz.2⟩);have HV:∀ H8 Hd,Ek H8→ Ek Hd→ BO (H8∩Hd)→
  (∃ F,P H8 F)->(∃ F,P Hd F)->∃ F,P (H8∪Hd) F:=by
  rintro H8 Hd h1 h2 hp ⟨F₁,Hi⟩ ⟨H2,Hk⟩;obtain ⟨k,hk⟩:∃ k,∀ x∈H8∩Hd,F₁ x=H2 x+k:=by
   rcases (H8∩Hd).eq_empty_or_nonempty with h | ⟨y,hy⟩
   ·exact ⟨0,λx hx=>by simp[h] at hx⟩
   refine ⟨F₁ y-H2 y,λx hx=>?_⟩;have:=hp.induction₂ (λa b=>F₁ a-H2 a=F₁ b-H2 b) (λz hz=>by
    filter_upwards[GO z AY (Hi z z ⟨Ki z,hz.1⟩),
     GO z DQ (Hk z z ⟨Ki z,hz.2⟩)] with z' h h';linear_combination h'-h)
    (λa b c _ _ _ h h'=>h.trans h') (λa b _ _ h=>h.symm) hx hy
   linear_combination this
  classical
  let F:AA× AA->ℂ:=λx=>if x∈H8 then F₁ x else H2 x+k;have ext:∀ Q G c,Ek Q->(∀ x∈Q,F x=G x+c)→ P Q G->∀ x,∀ z∈N x,
   ∀ᶠ z' in 𝓝[Q] z,F z'-L x z'=F z-L x z:=by
   intro Q G c hQ hG hP x z hz;by_cases h:z∈Q
   ·filter_upwards[hP x z ⟨hz,h⟩,AX] with z' h' KV;rw[hG z' KV,hG z h];linear_combination h'
   ·rw[notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [hQ.closure_eq])];exact eventually_bot
  refine ⟨F,λx z hz=>?_⟩;rw[nhdsWithin_union,eventually_sup];refine ⟨ext H8 F₁ 0 h1 (λx hx=>by simp[F,hx]) Hi x z hz.1,
   ext Hd H2 k h2 (λx hx=>?_) Hk x z hz.1⟩;by_cases h:x∈H8
  ·simp only[F,Fm h,hk x ⟨h,hx⟩]
  ·simp only[F,Ep h]
 obtain ⟨t,Q9,K8,⟨n₀,HW⟩,ht⟩:=
  exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hN λx _=>G4.2 ⟨x,Ki x⟩;have ind:∀ R:AA→ AA→ Set (AA× AA),
  (∀ a b,Ek (R a b))->(∀ a b c,a≤ b→ b≤ c→
   R a b∪R b c=R a c∧BO (R a b∩R b c))→
  (∀ n,∃ F,P (R (t n) (t (n+1))) F)->∀ n,∃ F,P (R (t 0) (t n)) F:=by
  intro R hc hR hg n;induction n with
  | zero=>
    exact (hg 0).imp λF hF=>HL _ _ F
     (subset_union_left.trans (hR _ _ _ E9 (K8 F3)).1.subset) hF
  | succ n ih=>
    obtain ⟨h1,h2⟩:=hR _ _ _ (K8 n.zero_le) (K8 n.le_succ)
    rw[← h1]
    exact HV _ _ (hc _ _) (hc _ _) h2 ih (hg n)
 have hu:Icc (t 0) (t n₀)=univ:=by
  rw[Q9,HW n₀ E9];exact N2 λx=>⟨unitInterval.nonneg',unitInterval.le_one'⟩
 obtain ⟨F,hF⟩:=ind (λa b=>univ×ˢ Icc a b) (λa b=>I5.prod IW)
  (λa b c h h'=>⟨by rw[← prod_union,M7 h h'],by
   rw[Ob,inter_self,Jh h h'];exact Ey.prod I4⟩) (λm=>by
  rw[← hu];refine ind (λa b=>Icc a b×ˢ Icc (t m) (t (m+1)))
   (λa b=>IW.prod IW)
   (λa b c h h'=>⟨by rw[← union_prod,M7 h h'],by
    rw[Ob,inter_self,Jh h h'];exact I4.prod isPreconnected_Icc⟩) (λn=>?_) n₀
  obtain ⟨i,hi⟩:=ht n m;exact ⟨L i,λy z hz=>E5 (hc i y z ⟨hi hz.2,hz.1⟩)⟩) n₀
 simp only[hu,univ_prod_univ] at hF;exact ⟨F,λx z hz=>by simpa using hF x z ⟨hz,Dn z⟩⟩
lemma hJ (hC:zT C) {w:E->ℂ->ℂ} (hw:zV C w)
 {q:AA× AA→ E} (hq:A0 q) :
 ∃ F:AA× AA->ℂ,∀ e,∃ h:ℂ->ℂ,
  (∀ᶠ z in 𝓝 (C e e),AT h (w e z) z)∧
  ∀ x,q x=e->∀ᶠ x' in 𝓝 x,F x'-h (C e (q x'))=F x-h (C e (q x)):=by
 choose r hr HM using λe=>
  CI.1 (C e).open_target _ ((C e).map_source (hC.1 e));choose h hh using λe=>((hw.1 e).mono (HM e)).isExactOn_ball;let N:E→ Set E:=λe=>(C e).source∩C e ⁻¹' Ah (C e e) (r e);have KC:∀ e,e∈N e:=λe=>⟨hC.1 e,An (hr e)⟩
 have HQ:∀ e e',∀ y∈N e∩N e',∀ᶠ y' in 𝓝 y,
  h e (C e y')-h e' (C e' y')=h e (C e y)-h e' (C e' y):=by
  intro e e' y ⟨⟨K4,Kc⟩,K2,KQ⟩;have Q4:∀ᶠ z in 𝓝 (C e' y),AT (λz=>h e (C e ((C e').symm z))-h e' z) 0 z:=by
   filter_upwards[zP K2 K4,Ag.mem_nhds KQ,
    (((C e).continuousAt K4).tendsto.comp (zO K2)).eventually (Ag.mem_nhds Kc)]
    with z hz KY KF;change C e ((C e').symm z)∈Ah (C e e) (r e) at KF;have:=((hh e _ KF).comp z (zM hC hz.1 hz.2).hasDerivAt).sub (hh e' z KY);rwa [← zN hw hz.1 hz.2,Cd] at this
  obtain ⟨δ,hδ,HS⟩:=As.1 Q4;filter_upwards[((C e').continuousAt K2).eventually (Aw _ hδ),
   (C e').open_source.mem_nhds K2] with y' h1 h2;have:=Ag.is_const_of_deriv_eq_zero (Bk _ _).isPreconnected
   (λz hz=>(HS z hz).differentiableAt.differentiableWithinAt)
   (λz hz=>(HS z hz).deriv) h1 (An hδ);simpa only[(C e').left_inv h2,(C e').left_inv K2] using this
 obtain ⟨F,hF⟩:=hZ (λx x'=>h (q x) (C (q x) (q x'))) (λx=>q ⁻¹' N (q x))
  (λx=>((C _).isOpen_inter_preimage Ag).preimage hq) (λx=>KC _)
  (λx y z hz=>hq.continuousAt.eventually (HQ (q x) (q y) (q z) hz));refine ⟨F,λe=>⟨h e,?_,?_⟩⟩
 ·filter_upwards[Aw _ (hr e)] with z hz using hh e z hz
 ·rintro x rfl;exact hF x x (KC _)
lemma H3 [AN E] [A9 E] [A3 E] (hC:zT C)
 (hE:BX (E ≃ₜ (EH× EH))) {w₁ w₂:E->ℂ->ℂ} (HX:zV C w₁)
 (HU:zV C w₂) :
 ∃ hS hV:ℂ,(hS≠0∨hV≠0)∧∀ i,∀ z∈(C i).target,hS*w₁ i z+hV*w₂ i z=0:=by
 obtain ⟨φ⟩:=hE;have Q3:=Real.two_pi_pos;let ex:AA→ EH:=λs=>It (2*Real.pi*s);have Ky:A0 ex:=It.continuous.comp (by fun_prop);have Ht:ex 1=ex 0:=by simp[ex]
 have HZ:Function.Surjective ex:=by
  intro c;obtain ⟨θ,rfl⟩:=Circle.exp_surjective c;refine ⟨⟨CA (θ/(2*Real.pi)),Dx _,(Dy _).le⟩,
   My.2 ⟨-⌊θ/(2*Real.pi)⌋,?_⟩⟩;simp only[CA];push_cast;field_simp;ring
 have HR:∀ s s',ex s=ex s'→ s=s'∨(s=0∧s'=1)∨(s=1∧s'=0):=by
  intro s s' h;obtain ⟨m,hm⟩:=My.1 h;have Q1:(s:ℝ)=s'+m:=BT Q3.ne' (by linear_combination hm);obtain ⟨b1,b2⟩:=s.2;obtain ⟨b3,b4⟩:=s'.2;have m1:-1≤ m:=by exact_mod_cast (by linarith:(-1:ℝ)≤ m)
  have m2:m≤1:=by exact_mod_cast (by linarith:(m:ℝ)≤1)
  simp only[Subtype.ext_iff,Icc.coe_zero,Icc.coe_one];interval_cases m <;> push_cast at Q1
  ·exact G7 (Nk ⟨by linarith,by linarith⟩)
  ·exact Nk (by linarith)
  ·exact G7 (G7 ⟨by linarith,by linarith⟩)
 let q:AA× AA→ E:=λx=>φ.symm (ex x.1,ex x.2);have hq:A0 q:=φ.symm.continuous.comp
  ((Ky.comp BF).prodMk (Ky.comp Be));obtain ⟨F₁,Hi⟩:=hJ hC HX hq;obtain ⟨H2,Hk⟩:=hJ hC HU hq;choose g₁ hg₁ Hg using Hi;choose g₂ hg₂ He using Hk;have Hr:∀ (F:AA× AA->ℂ) (g:E->ℂ->ℂ),(∀ e x,q x=e→
  ∀ᶠ x' in 𝓝 x,F x'-g e (C e (q x'))=F x-g e (C e (q x)))→
  ∀ c c':AA→ AA× AA,A0 c→ A0 c'→
  (∀ t,q (c t)=q (c' t))->∃ α,∀ t,F (c t)=F (c' t)+α:=by
  intro F g hF c c' hc KO HT;have hl:Mt λt=>F (c t)-F (c' t):=by
   refine (D6 _).2 λt=>?_;filter_upwards[hc.continuousAt.eventually (hF _ _ (HT t)),
    KO.continuousAt.eventually (hF _ _ rfl)] with t' a b;rw[HT,HT] at a;linear_combination a-b
  exact ⟨F (c 0)-F (c' 0),λt=>by linear_combination hl.apply_eq_of_preconnectedSpace t 0⟩
 have HN:∀ t,q (1,t)=q (0,t):=λt=>by simp only[q,Ht]
 have K5:∀ t,q (t,1)=q (t,0):=λt=>by simp only[q,Ht]
 obtain ⟨α₁,HD⟩:=Hr F₁ g₁ Hg (λt=>(1,t)) (λt=>(0,t)) (by fun_prop) (by fun_prop) HN;obtain ⟨α₂,HB⟩:=Hr H2 g₂ He (λt=>(1,t)) (λt=>(0,t)) (by fun_prop) (by fun_prop) HN;obtain ⟨β₁,Hz⟩:=Hr F₁ g₁ Hg (λt=>(t,1)) (λt=>(t,0)) (by fun_prop) (by fun_prop) K5;obtain ⟨β₂,HE⟩:=Hr H2 g₂ He (λt=>(t,1)) (λt=>(t,0)) (by fun_prop) (by fun_prop) K5;obtain ⟨⟨hS,hV⟩,KS,Kf⟩:=(Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
  (f:=({ toFun:=λc=>((c.1*α₁+c.2*α₂).re,(c.1*β₁+c.2*β₂).re)
         map_add':=λa b=>by ext <;> simp <;> ring
         map_smul':=λa b=>by ext <;> simp <;> ring }:ℂ× ℂ→ₗ[ℝ] ℝ× ℝ))
  (by simp[FO,Fa]));have hT:=LinearMap.mem_ker.1 KS;refine ⟨hS,hV,by by_contra! h;exact Kf (D3 h.1 h.2),?_⟩;let G:AA× AA->ℂ:=λx=>hS*F₁ x+hV*H2 x;have hU:∀ x y a b,F₁ x=F₁ y+a→ H2 x=H2 y+b->(hS*a+hV*b).re=0→
  (G x).re=(G y).re:=by
  intro x y a b h h' h0;have:G x=G y+(hS*a+hV*b):=by simp only[G,h,h'];ring
  rw[this,CS,h0,CP]
 have KE:=λt=>hU _ _ _ _ (HD t) (HB t) (A4 EE hT);have Kv:=λt=>hU _ _ _ _ (Hz t) (HE t) (A4 F9 hT);have KW:∀ x y,q x=q y->(G x).re=(G y).re:=by
  rintro ⟨a,b⟩ ⟨a',b'⟩ h;have h':=φ.symm.injective h;have s1:(G (a,b)).re=(G (a',b)).re:=by
   rcases HR a a' (A4 EE h') with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exacts [rfl,(KE b).symm,KE b]
  rw[s1];rcases HR b b' (A4 F9 h') with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exacts [rfl,(Kv a').symm,Kv a']
 choose p hp using λe=>show ∃ x,q x=e by
  obtain ⟨a,ha⟩:=HZ (φ e).1;obtain ⟨b,hb⟩:=HZ (φ e).2;exact ⟨(a,b),by simp[q,ha,hb]⟩
 let H:E->ℂ->ℂ:=λe z=>exp (hS*g₁ e z+hV*g₂ e z+
  (G (p e)-(hS*g₁ e (C e e)+hV*g₂ e (C e e))));have Kw:∀ e,∀ᶠ z in 𝓝 (C e e),AT (H e) (H e z*(hS*w₁ e z+hV*w₂ e z)) z:=by
  intro e;filter_upwards[hg₁ e,hg₂ e] with z a b;exact (((a.const_mul hS).add (b.const_mul hV)).add_const _).cexp
 have Kt:∀ e,∀ᶠ y in 𝓝 e,Real.exp (G (p y)).re=‖H e (C e y)‖:=by
  intro e;let s:={x | Real.exp (G x).re=‖H e (C e (q x))‖}
  have hs:∀ x,q x=e→ s∈𝓝 x:=by
   rintro x rfl;filter_upwards[Hg _ x rfl,He _ x rfl] with x' a b;have e1:G x'=(hS*g₁ (q x) (C (q x) (q x'))+hV*g₂ (q x) (C (q x) (q x')) -
    (hS*g₁ (q x) (C (q x) (q x))+hV*g₂ (q x) (C (q x) (q x))))+G x:=by
    linear_combination hS*a+hV*b
   change Real.exp (G x').re=_;rw[Bx,e1,CS,KW x _ (hp _).symm,← CS];congr 2;ring
  have hK:Ek (q '' (interior s)ᶜ):=
   (isOpen_interior.isClosed_compl.isCompact.image hq).isClosed;filter_upwards[hK.isOpen_compl.mem_nhds (by
   rintro ⟨x,hx,KZ⟩;exact hx (EI.2 (hs x KZ)))] with y hy
  by_contra KJ;refine hy ⟨p y,λh=>KJ ?_,hp y⟩;have:p y∈s:=interior_subset h;change Real.exp (G (p y)).re=‖H e (C e (q (p y)))‖ at this;rwa [hp] at this
 have hd:∀ e,∀ᶠ z in 𝓝 (C e e),Aa ℂ (H e) z:=λe=>
  (Kw e).mono λz hz=>hz.differentiableAt;intro i z hz;let e:=(C i).symm z;have h0:=(Kw e).self_of_nhds.unique ((DY (C e e) (H e (C e e))).congr_of_eventuallyEq
  (zQ hC _ (λe=>⟨H e,hd e,Kt e⟩) e (H e) (hd e) (Kt e)));rw[zN HX hz (hC.1 e),zN HU hz (hC.1 e)];linear_combination (deriv (λz'=>C e ((C i).symm z')) z)*
  (Dp.1 h0).resolve_left (Bm _)
lemma h4 {g k:ℂ->ℂ} {z:ℂ} (h:g =ᶠ[𝓝 z] k):zX g z=zX k z:=by
 simp only[zX,h.fderiv_eq]
lemma hY {g k:ℂ->ℂ} {z:ℂ} (hg:Aa ℝ g z) (hk:Aa ℝ k z) :
 zX (λy=>g y-k y) z=zX g z-zX k z:=by
 simp only[zX,Nd hg hk,M0];ring
lemma hX {g k:ℂ->ℂ} {z:ℂ} (hg:Aa ℝ g z) (hk:Aa ℝ k z) :
 zX (λy=>g y*k y) z=zX g z*k z+g z*zX k z:=by
 simp only[zX,Nf hg hk,G0,Fu,AH];ring
lemma hn {g:ℂ->ℂ} {z:ℂ} (hg:Aa ℂ g z):zX g z=0:=by
 simp only[zX,(BE.1 hg).2,AH];linear_combination (fderiv ℝ g z 1/2)*Da
lemma h7 (c z:ℂ):zX (λ_=>c) z=0:=hn (Ak _)
lemma ho {g:ℂ->ℂ} {z:ℂ} (hg:Aa ℝ g z) (h:zX g z=0) :
 Aa ℂ g z:=by
 refine BE.2 ⟨hg,?_⟩;simp only[zX] at h;rw[AH];linear_combination (-2*I)*h+(fderiv ℝ g z I)*Da
lemma Hm {g ψ:ℂ->ℂ} {z:ℂ} (hg:Aa ℝ g (ψ z))
 (hψ:Aa ℂ ψ z) :
 zX (λy=>g (ψ y)) z=zX g (ψ z)*conj (deriv ψ z):=by
 have h:AF (λy=>g (ψ y)) _ z:=
  hg.hasFDerivAt.comp z (hψ.hasDerivAt.hasFDerivAt.restrictScalars ℝ);have e:∀ v,fderiv ℝ (λy=>g (ψ y)) z v=(v*deriv ψ z).re*fderiv ℝ g (ψ z) 1+
  (v*deriv ψ z).im*fderiv ℝ g (ψ z) I:=by
  intro v;have hv:v*deriv ψ z=(v*deriv ψ z).re•(1:ℂ)+(v*deriv ψ z).im•I:=by
   simp only[Co,Cv,Gy]
  rw[h.fderiv];change fderiv ℝ g (ψ z) (v*deriv ψ z)=_;conv_lhs=>rw[hv,Gf,BW,BW]
  simp
 have hc:conj (deriv ψ z)=(deriv ψ z).re-(deriv ψ z).im*I:=by
  apply DG <;> simp
 simp only[zX,e,hc,CD,C3,BR,DA,DB,AW,Ls,D1,ofReal_neg];linear_combination ((deriv ψ z).im*(fderiv ℝ g (ψ z)) I/2)*Da
lemma Ho {u:ℂ->ℂ} {z:ℂ} (hu:Aa ℝ u z) :
 zX (λy=>exp (u y)) z=exp (u z)*zX u z:=by
 simp only[zX,hu.hasFDerivAt.cexp.fderiv,Fu,AH];ring
lemma hI {g:ℂ->ℂ} {z:ℂ} (h:Bf ℝ ∞ g z):Bf ℝ ∞ (zX g) z:=by
 have h:=h.fderiv_right (m:=∞) (by simp);exact ((h.clm_apply AC).add
  (AC.mul (h.clm_apply AC))).div_const _
lemma H7 {g:ℂ->ℂ} (hg:Bn ℝ ∞ g) (hc:A8 g) :
 ∫ z,zX g z=0:=by
 have Hq:∀ v,Bu (λz=>fderiv ℝ g z v):=λv=>
  ((hg.continuous_fderiv (by simp)).clm_apply Ap).integrable_of_hasCompactSupport
   (hc.fderiv_apply ℝ v);have h0:∀ v,∫ z,fderiv ℝ g z v=0:=by
  intro v;simpa using C8 (μ:=volume)
   (f:=λ_:ℂ=>(1:ℂ)) (g:=g) (v:=v) (by simp) (by simpa using Hq v)
   (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
   (λ_ _=>Ak _)
   (λx _=>(hg.differentiable (by simp)).differentiableAt)
 simp only[zX];rw[LR,Dg (Hq 1) ((Hq _).const_mul _),BS,h0,h0];simp
noncomputable def bp (d:ℝ) (p z:ℂ):ℂ:=
 ((Real.smoothTransition (2-Di (z-p)/d):ℝ):ℂ)
noncomputable def bd (d:ℝ) (p z:ℂ):ℂ:=
 ((-(deriv Real.smoothTransition (2-Di (z-p)/d)/d):ℝ):ℂ)
lemma hf (p:ℂ):Bn ℝ ∞ λz:ℂ=>Di (z-p):=by
 simp only[AI];exact (contDiff_id.sub Ij).norm_sq ℝ
lemma h9 (d:ℝ) (p:ℂ):Bn ℝ ∞ (bp d p):=
 Cg.contDiff.comp (Real.smoothTransition.contDiff.comp
  (Ij.sub ((hf p).div_const d)))
lemma Ha (d:ℝ) (p:ℂ):Bn ℝ ∞ (bd d p):=
 Cg.contDiff.comp ((((contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2.comp
  (Ij.sub ((hf p).div_const d))).div_const d).neg)
lemma hL {d:ℝ} (hd:0< d) {p z:ℂ} (h:Di (z-p)< d) :
 bp d p z=1∧bd d p z=0:=by
 have h1:(1:ℝ)<2-Di (z-p)/d:=by linarith[(LG hd).2 h]
 have:Real.smoothTransition =ᶠ[𝓝 (2-Di (z-p)/d)] λ_=>1:=by
  filter_upwards[NV h1] with x hx using Real.smoothTransition.one_of_one_le hx.le
 simp[bp,bd,this.deriv_eq,this.eq_of_nhds]
lemma hD {d ρ:ℝ} (hd:0< d) (hρ:0<ρ) (Hf:2*d<ρ^2) {p z:ℂ}
 (hz:z∉Ah p ρ):bd d p z=0∧bp d p =ᶠ[𝓝 z] λ_=>0:=by
 have h:2*d< Di (z-p):=by
  rw[Ci,Ay,IS] at hz;rw[AI];nlinarith
 have h1:∀ y,2*d< Di (y-p)→2-Di (y-p)/d<0:=λy h=>by
  linarith[(lt_div_iff₀ hd).2 h]
 have:Real.smoothTransition =ᶠ[𝓝 (2-Di (z-p)/d)] λ_=>0:=by
  filter_upwards[Eg (h1 z h)] with x hx using Real.smoothTransition.zero_of_nonpos hx.le
 refine ⟨by simp[bd,this.deriv_eq],?_⟩;filter_upwards[(hf p).continuous.continuousAt.eventually (NV h)] with y hy;simp[bp,Real.smoothTransition.zero_of_nonpos (h1 y hy).le]
lemma Hb (d:ℝ) (p z:ℂ):zX (bp d p) z=bd d p z*(z-p):=by
 have KB:AF (λy:ℂ=>(y-p).re) reCLM z:=by
  simpa using (reCLM.hasFDerivAt (x:=z)).sub_const p.re
 have him:AF (λy:ℂ=>(y-p).im) imCLM z:=by
  simpa using (imCLM.hasFDerivAt (x:=z)).sub_const p.im
 have h3:AF (λy:ℂ=>2-Di (y-p)/d) _ z:=
  ((((KB.mul KB).add (him.mul him)).const_smul d⁻¹).const_sub 2).congr_of_eventuallyEq
   (Bc λy=>by simp[Ig,BA]);have h5:AF (bp d p) _ z:=Cg.hasFDerivAt.comp z
  (((Real.smoothTransition.contDiff (n:=1)).differentiable
   (by simp)).differentiableAt.hasDerivAt.comp_hasFDerivAt z h3);simp only[zX,h5.fderiv];conv_rhs=>rw[← Gy (z-p)]
 simp[bd];ring
lemma H4 {d:ℝ} (hd:0< d) (p:ℂ):A8 (bd d p):=
 Bl (isCompact_closedBall p (d+1)) λ_ hz=>(hD hd (by linarith)
  (by nlinarith) λh=>hz (At h)).1
lemma Hc {d:ℝ} (hd:0< d) (p:ℂ):∫ z,bd d p z≠0:=by
 let r:ℂ->ℝ:=λz=>deriv Real.smoothTransition (2-Di (z-p)/d)/d;have hr:bd d p=λz=>-((r z:ℝ):ℂ):=funext λz=>by simp[bd,r]
 have KL:A0 r:=
  (Ch.comp (Ha d p).continuous.neg).congr λz=>by simp[hr]
 have KN:A8 r:=(H4 hd p).mono λz hz=>by
  rw[Function.mem_support,hr];simpa using hz
 rw[hr,integral_neg,IJ,neg_ne_zero,Ga];obtain ⟨x,hx,KP⟩:=exists_deriv_eq_slope Real.smoothTransition (a:=0) (b:=1) Dj
  Real.smoothTransition.continuous.continuousOn
  ((Real.smoothTransition.contDiff (n:=1)).differentiable (by simp)).differentiableOn;refine (KL.integral_pos_of_hasCompactSupport_nonneg_nonzero KN
  (λz=>div_nonneg Real.smoothTransition.monotone.deriv_nonneg hd.le)
  (x:=p+((Real.sqrt (d*(2-x)):ℝ):ℂ)) ?_).ne';have e:2-Di (p+((Real.sqrt (d*(2-x)):ℝ):ℂ)-p)/d=x:=by
  rw[B8,normSq_ofReal,
   Real.mul_self_sqrt (C1 hd.le (by linarith[hx.2]))];field_simp;ring
 simp only[r,e,KP];simp[hd.ne']
lemma Hj {d ρ:ℝ} (hd:0< d) (hρ:0<ρ) (Hf:2*d<ρ^2) {p:ℂ} {s:Set ℂ}
 (hs:Ah p ρ⊆s) {H:ℂ->ℂ} (hH:Ac ℂ H (Ah p ρ)) :
 ∫ z in s,bd d p z*H z=(∫ z,bd d p z)*H p:=by
 have HF:=λz hz=>hD hd hρ Hf (p:=p) (z:=z) hz;rw[Bz λz hz=>by
  rw[(HF z λh=>hz (hs h)).1,AW]]
 have hk:Ac ℂ (dslope H p) (Ah p ρ):=
  (differentiableOn_dslope (Aw p hρ)).2 hH;let Φ:ℂ->ℂ:=λz=>bp d p z*dslope H p z;have Hx:∀ z,z∉Ah p ρ→Φ =ᶠ[𝓝 z] λ_=>0:=λz hz=>
  (HF z hz).2.mono λy hy=>by simp only[Φ,hy,AW]
 have hΦ:Bn ℝ ∞ Φ:=by
  refine Cw.2 λz=>?_;by_cases hz:z∈Ah p ρ
  ·exact (h9 d p).contDiffAt.mul (((hk.contDiffOn (n:=∞) Ag).contDiffAt
    (Ag.mem_nhds hz)).restrict_scalars ℝ)
  ·exact AC.congr_of_eventuallyEq (Hx z hz)
 have Kd:∀ z,bd d p z*H z=bd d p z*H p+zX Φ z:=by
  intro z;by_cases hz:z∈Ah p ρ
  ·have KG:=hk.differentiableAt (Ag.mem_nhds hz);rw[show zX Φ z=_ from hX ((h9 d p).differentiable (by simp)).differentiableAt
    (KG.restrictScalars ℝ),Hb,hn KG];have:=sub_smul_dslope H p z;rw[AH] at this;linear_combination -(bd d p z)*this
  ·rw[(HF z hz).1,h4 (Hx z hz),h7];ring
 have Hu:=λz (hz:z∉Al p ρ)=>Hx z λh=>hz (At h);have hK:=isCompact_closedBall p ρ;simp_rw[Kd];rw[Dg (((Ha d p).continuous.integrable_of_hasCompactSupport
  (H4 hd p)).mul_const _),FQ,
  H7 hΦ (Bl hK λz hz=>(Hu z hz).eq_of_nhds),CP];exact (Cw.2 λz=>
  hI hΦ.contDiffAt).continuous.integrable_of_hasCompactSupport
  (Bl hK λz hz=>by rw[h4 (Hu z hz),h7])
lemma H0 (hC:zT C) {F:E->ℂ} {i j x:E} (hi:x∈(C i).source)
 (hj:x∈(C j).source) (hF:Bf ℝ ∞ (λy=>F ((C j).symm y)) (C j x)) :
 Bf ℝ ∞ (λy=>F ((C i).symm y)) (C i x)∧
 zX (λy=>F ((C i).symm y)) (C i x)=zX (λy=>F ((C j).symm y)) (C j x)*
  conj (deriv (λz=>C j ((C i).symm z)) (C i x)):=by
 have hz:=zP hi hj;have hd:=hz.mono λz hz=>zM hC hz.1 hz.2;have he:(λy=>F ((C i).symm y)) =ᶠ[𝓝 (C i x)] λy=>F ((C j).symm (C j ((C i).symm y))):=
  hz.mono λy hy=>by simp only[(C j).left_inv hy.2]
 have hx:C j ((C i).symm (C i x))=C j x:=by rw[(C i).left_inv hi]
 rw[← hx] at hF;refine ⟨(GV (g:=λy=>F ((C j).symm y)) (C i x) hF
  ((CM.2 hd).contDiffAt.restrict_scalars
   ℝ)).congr_of_eventuallyEq he,?_⟩;rw[h4 he,Hm (g:=λy=>F ((C j).symm y)) (hF.differentiableAt (by simp))
  hd.self_of_nhds,hx]
lemma h8 {u:E->ℂ} (hu:zS C u) {i:E} {z:ℂ} (hz:z∈(C i).target) :
 Bf ℝ ∞ (λy=>u ((C i).symm y)) z:=
 (hu i).contDiffAt ((C i).open_target.mem_nhds hz)
lemma h6 {u:E->ℂ} (hu:zS C u) {i:E} {z:ℂ} (hz:z∈(C i).target) :
 Aa ℝ (λy=>u ((C i).symm y)) z:=
 (h8 hu hz).differentiableAt (by simp)
lemma H1 (hC:zT C) {u:E->ℂ} (hu:zS C u) :
 zW C (λi=>zX (λy=>u ((C i).symm y))):=
 ⟨λ_ _ hz=>(hI (h8 hu hz)).contDiffWithinAt,
  λ_ j _ hi hj=>(H0 hC hi hj (h8 hu ((C j).map_source hj))).2⟩
lemma hW {a:E->ℂ->ℂ} (ha:zW C a) {k:E->ℂ} (hk:zS C k) :
 zW C (λi z=>k ((C i).symm z)*a i z):=by
 refine ⟨λi=>(hk i).mul (ha.1 i),λi j x hi hj=>?_⟩;simp only[(C i).left_inv hi,(C j).left_inv hj,ha.2 i j x hi hj,Bw]
lemma H5 [AN E] (hC:zT C) {i:E} {p:ℂ} {ρ:ℝ}
 (hK:Al p ρ⊆(C i).target) {A:ℂ->ℂ} (hA:∀ z,z∉Al p ρ→ A z=0) :
 ∃ F:E->ℂ,(∀ z∈(C i).target,F ((C i).symm z)=A z)∧
  (∀ x,x∉(C i).symm '' Al p ρ->∀ᶠ y in 𝓝 x,F y=0)∧
  ∀ j,∀ y∈(C j).target,((C j).symm y∈(C i).source→ Bf ℝ ∞ A (C i ((C j).symm y)))→
   Bf ℝ ∞ (λy=>F ((C j).symm y)) y:=by
 classical
 let F:E->ℂ:=λx=>if x∈(C i).source then A (C i x) else 0;have h1:∀ z∈(C i).target,F ((C i).symm z)=A z:=λz hz=>by
  simp only[F,Fm ((C i).map_target hz),(C i).right_inv hz]
 have h2:∀ x,x∉(C i).symm '' Al p ρ->∀ᶠ y in 𝓝 x,F y=0:=by
  intro x hx;filter_upwards[((isCompact_closedBall p ρ).image_of_continuousOn
   ((C i).continuousOn_symm.mono hK)).isClosed.isOpen_compl.mem_nhds hx] with y hy;by_cases hs:y∈(C i).source
  ·simp only[F,Fm hs,hA _ λh=>hy ⟨_,h,(C i).left_inv hs⟩]
  ·exact Ep hs
 refine ⟨F,h1,h2,λj y hy hs=>?_⟩;obtain ⟨x,hx,rfl⟩:∃ x∈(C j).source,C j x=y:=⟨_,(C j).map_target hy,(C j).right_inv hy⟩
 rw[(C j).left_inv hx] at hs;by_cases h:x∈(C i).source
 ·exact (H0 hC hx h ((hs h).congr_of_eventuallyEq
   ((zP h h).mono λy hy=>h1 y hy.1))).1
 ·refine AC.congr_of_eventuallyEq ((zO hx).eventually (h2 x ?_));rintro ⟨z,hz,rfl⟩;exact h ((C i).map_target (hK hz))
lemma H6 [AN E] (hC:zT C) {i:E} {p:ℂ} {ρ:ℝ} (hρ:0<ρ)
 (hK:Al p ρ⊆(C i).target) {d:ℝ} (hd:0< d) (Hf:2*d<ρ^2) :
 ∃ k:E->ℂ,zS C k∧(∀ᶠ y in 𝓝 ((C i).symm p),k y=0)∧
  (∀ x,x∉(C i).symm '' Al p ρ->∀ᶠ y in 𝓝 x,k y=1)∧
  ∀ z∈(C i).target,k ((C i).symm z)=1-bp d p z:=by
 obtain ⟨F,h1,h2,h3⟩:=H5 hC hK (A:=bp d p) λz hz=>
  (hD hd hρ Hf λh=>hz (At h)).2.eq_of_nhds;refine ⟨λx=>1-F x,λj y hy=>(AC.sub (h3 j y hy λ_=>
  (h9 _ _).contDiffAt)).contDiffWithinAt,?_,λx hx=>(h2 x hx).mono λy hy=>by
  simp only[hy,CF],λz hz=>by simp only[h1 z hz]⟩
 have hp:=hK (Cl hρ.le);have hs:=(C i).map_target hp;have hc:=(C i).continuousAt hs;rw[Aj,(C i).right_inv hp] at hc;filter_upwards[(C i).open_source.mem_nhds hs,hc.eventually
  ((hf p).continuous.continuousAt.eventually (Eg (by simpa using hd)))] with y hy Q0;rw[← (C i).left_inv hy,h1 _ ((C i).map_source hy),(hL hd Q0).1,Cd]
lemma hB [AN E] [A9 E] (hC:zT C)
 {pair:(E->ℂ->ℂ)->(E->ℂ->ℂ)->ℂ}
 (P1:∀ a,zW C a->(∀ w,zV C w→ pair a w=0)→
  ∃ u,zS C u∧∀ i,∀ z∈(C i).target,zX (λy=>u ((C i).symm y)) z=a i z)
 (P3:∀ a w i K,zW C a→ zV C w→ Bq K→ K⊆(C i).target→
  (∀ j,∀ z∈(C j).target,(C j).symm z∉(C i).symm '' K→ a j z=0)→
  pair a w=∫ z in (C i).target,a i z*w i z)
 (h0:∀ w,zV C w->∀ i,∀ z∈(C i).target,w i z=0) (a:E->ℂ->ℂ)
 (ha:zW C a) :
 ∃ u,zS C u∧∀ i,∀ z∈(C i).target,zX (λy=>u ((C i).symm y)) z=a i z:=by
 choose ρ hρ hK using λx=>BV.mem_iff.1
  ((C x).open_target.mem_nhds ((C x).map_source (hC.1 x)));choose k Kx Hv KI _ using λx=>H6 hC (hρ x) (hK x) (d:=ρ x^2/4)
  (by have:=hρ x;positivity) (by nlinarith[I0 (hρ x)]);simp only[(C _).left_inv (hC.1 _)] at Hv;obtain ⟨s,-,hs⟩:=DN.elim_nhds_subcover (λx=>{y | k x y=0}) λx _=>Hv x;have Ko:∀ t:Le E,(∃ u,zS C u∧∀ i,∀ z∈(C i).target,
  zX (λy=>u ((C i).symm y)) z=(∏ x∈t,k x ((C i).symm z))*a i z)→
  ∃ u,zS C u∧∀ i,∀ z∈(C i).target,zX (λy=>u ((C i).symm y)) z=a i z:=by
  classical
  intro t;induction t using Finset.induction_on with
  | empty=>exact λ⟨u,hu,h⟩=>⟨u,hu,by simpa using h⟩
  | insert x t hx ih=>
    rintro ⟨u,hu,h⟩
    have hb:=hW (hW ha (k:=λy=>∏ x∈t,k x y)
     λi=>contDiffOn_prod λx _=>Kx x i) (k:=λy=>k x y-1)
     λi=>(Kx x i).sub BJ
    obtain ⟨u',HC,h'⟩:=P1 _ hb λw hw=>by
     rw[P3 _ w x _ hb hw (isCompact_closedBall _ _) (hK x) λj z hz K6=>by
      simp only[(KI x _ K6).self_of_nhds,Cd,AW]]
     exact IL λz hz=>by rw[h0 w hw x z hz,BG]
    refine ih ⟨λy=>u y-u' y,λi=>(hu i).sub (HC i),λi z hz=>?_⟩
    rw[hY (h6 hu hz) (h6 HC hz),h i z hz,h' i z hz,Finset.prod_insert hx]
    ring
 refine Ko s ⟨λ_=>0,λi=>BJ,λi z hz=>?_⟩;obtain ⟨x,hx,KU⟩:=Gw.1 (hs (Dn ((C i).symm z)));rw[h7,Finset.prod_eq_zero hx (show k x ((C i).symm z)=0 from KU),AW]
lemma hO [AN E] [A9 E] [A3 E] (hC:zT C)
 (hE:BX (E ≃ₜ (EH× EH))) :
 ∃ w,zV C w∧¬ ∀ i,∀ z∈(C i).target,w i z=0:=by
 by_contra! Kg;obtain ⟨pair,P1,-,P3⟩:=zG C hC;obtain ⟨g,hg,Hy,K9⟩:=H9 hC hE;obtain ⟨u,hu,HC⟩:=hB hC P1 P3 Kg _ (hW (H1 hC hg)
  (k:=λx=>(g x)⁻¹) λi=>(hg i).inv λz _=>Hy _);have hh:∀ e,∀ᶠ z in 𝓝 (C e e),
  Aa ℂ (λz=>g ((C e).symm z)*exp (0-u ((C e).symm z))) z:=by
  intro e;filter_upwards[(C e).open_target.mem_nhds ((C e).map_source (hC.1 e))] with z hz;have dg:=h6 hg hz;have du:=(h6 hu hz).const_sub 0;refine ho (dg.mul du.cexp) ?_;rw[hX dg du.cexp,Ho du,hY (Ak _) (h6 hu hz),
   h7,HC e z hz];field_simp [Hy ((C e).symm z)];ring
 obtain ⟨x0⟩:BX E:=inferInstance;have Kf:=B6 (Hy x0) (Bm (0-u x0));refine K9 ⟨λx=>log (g x0*exp (0-u x0))+u x,Ap.add
  (BY.2 λx=>?_),λx=>?_⟩
 ·refine (Bh (g:=λy=>u ((C x).symm y)) (h6 hu
   ((C x).map_source (hC.1 x))).continuousAt ((C x).continuousAt (hC.1 x))).congr ?_;filter_upwards[(C x).open_source.mem_nhds (hC.1 x)] with y hy;simp only[Function.comp_apply,(C x).left_inv hy]
 ·rw[En,Ba Kf,← zR hC (λx=>g x*exp (0-u x)) hh x x0,Bw,← En];simp
end ModuleC
theorem zE {E:Type} [Ad E] [AN E] [A9 E]
 [A3 E] (C:E→ Ai E ℂ) (hC:zT C)
 (hE:BX (E ≃ₜ (EH× EH))) :
 ∃ w,zV C w∧∀ i,∀ z∈(C i).target,w i z≠0:=by
 classical
 obtain ⟨pair,P1,P2,P3⟩:=zG C hC;obtain ⟨w,hw,HP⟩:=hO hC hE;refine ⟨w,hw,λHs K7 Hw HG=>?_⟩;have Ks:∀ i x,x∈(C i).source->w x (C x x)=0->w i (C i x)=0:=λi x hx h=>by
  rw[hw.2 i x x hx (hC.1 x),h,AW]
 let N:Set E:={x | w x (C x x)=0}
 have hN:N.Nonempty:=⟨(C Hs).symm K7,by
  change w _ _=0;rw[hw.2 _ Hs _ (hC.1 _) ((C Hs).map_target Hw),(C Hs).right_inv Hw,HG,AW]⟩
 obtain ⟨P,KR,Q2⟩:=nonempty_frontier_iff.2 ⟨hN,λh=>HP λi z hz=>by
  have:=Ks i _ ((C i).map_target hz) (G5.1 h _);rwa [(C i).right_inv hz] at this⟩
 have HI:=hC.1 P;have hp:=(C P).map_source HI;have K3:=(C P).continuousAt HI;generalize hpd:C P P=p at*
 rw[Aj,hpd] at K3;have HJ:(C P).symm p=P:=by rw[← hpd,(C P).left_inv HI]
 have K0:Mg ℂ (w P) p:=(hw.1 P).analyticAt ((C P).open_target.mem_nhds hp);have KK:w P p=0:=by
  by_contra h;obtain ⟨y,hy,K4,Kc⟩:=((E6.1 KR).and_eventually
   ((K3.eventually (K0.continuousAt.eventually_ne h)).and ((C P).open_source.mem_nhds HI))).exists;exact K4 (Ks P y Kc hy)
 obtain ⟨m,k,Kb,Hv,KM⟩:=K0.exists_eventuallyEq_pow_smul_nonzero_iff.2 λh=>
  Q2 (EI.2 (by
   filter_upwards[K3.eventually h,(C P).open_source.mem_nhds HI] with y hy hys;change w y (C y y)=0;rw[hw.2 y P y (hC.1 y) hys,hy,AW]))
 have Km:∀ w',zV C w'->w' P p=0:=by
  intro w' HY;obtain ⟨hS,hV,hc,h⟩:=H3 hC hE hw HY;have:=h P p hp;rw[KK,BG,D1] at this;refine (Dp.1 this).resolve_left ?_;rintro rfl;exact HP λj z hz=>(Dp.1 (by simpa using h j z hz)).resolve_left
   (hc.resolve_right (by simp))
 obtain ⟨ρ,hρ,hK⟩:=BV.mem_iff.1 ((C P).open_target.mem_nhds hp);obtain ⟨d,hd,Hf⟩:∃ d:ℝ,0< d∧2*d<ρ^2:=
  ⟨ρ^2/4,by positivity,by nlinarith[I0 hρ]⟩
 have Ke:=At (x:=p) (ε:=ρ);have Kr:∀ r:ℝ,0< r→ P∈(C P).symm '' Al p r:=λr hr=>
  ⟨p,Cl hr.le,HJ⟩
 have HA:∀ z∈(C P).target,z≠p->(C P).symm z≠P:=λz hz h h'=>
  h ((C P).symm.injOn hz hp (h'.trans HJ.symm));have Kj:∀ᶠ z in 𝓝 p,Di (z-p)< d:=
  (hf p).continuous.continuousAt.eventually (Eg (by simpa using hd));let Q:ℂ->ℂ:=λz=>bp d p z*(z-p)⁻¹;have Ku:∀ z,z≠p→ Bf ℝ ∞ Q z∧zX Q z=bd d p z:=by
  intro z hz;have Q8:=sub_ne_zero.2 hz;have h1:Aa ℂ (λz:ℂ=>(z-p)⁻¹) z:=by fun_prop (disch:=assumption)
  refine ⟨(h9 d p).contDiffAt.mul ((contDiffAt_id.sub AC).inv Q8),?_⟩;rw[show zX Q z=_ from hX ((h9 d p).differentiable (by simp)).differentiableAt
   (h1.restrictScalars ℝ),hn h1,Hb];field_simp;ring
 obtain ⟨q,HN,K5,Q7⟩:=H5 hC hK (A:=Q) λz hz=>by
  simp only[Q,(hD hd hρ Hf λh=>hz (Ke h)).2.eq_of_nhds,AW]
 have hq:∀ j,∀ y∈(C j).target,(C j).symm y≠P→
  Bf ℝ ∞ (λy=>q ((C j).symm y)) y:=λj y hy Hl=>Q7 j y hy λhs=>
  (Ku _ λh=>Hl (by rw[← HJ,← h,(C P).left_inv hs])).1;have Q6:∀ z∈(C P).target,z≠p→ zX (λy=>q ((C P).symm y)) z=bd d p z:=
  λz hz h=>(h4 (((C P).open_target.eventually_mem hz).mono HN)).trans (Ku z h).2;let a:E->ℂ->ℂ:=λj y=>if (C j).symm y=P then 0 else zX (λy=>q ((C j).symm y)) y;have Kn:∀ z∈(C P).target,a P z=bd d p z:=by
  intro z hz;by_cases h:z=p
  ·simp only[a,h,HJ,if_true,(hL hd Kj.self_of_nhds).2]
  ·simp only[a,Ep (HA z hz h),Q6 z hz h]
 have Kq:∀ i j x,x∈(C i).source→ x∈(C j).source→
  a i (C i x)=a j (C j x)*conj (deriv (λz=>C j ((C i).symm z)) (C i x)):=by
  intro i j x hi hj;simp only[a,(C i).left_inv hi,(C j).left_inv hj];split_ifs with h
  ·rw[AW]
  ·exact (H0 hC hi hj (hq j _ ((C j).map_source hj) (by rwa [(C j).left_inv hj]))).2
 have ha:zW C a:=by
  refine ⟨λj y hy=>GZ ?_,Kq⟩;have ht:=(C j).continuousAt_symm hy;by_cases Hl:(C j).symm y=P
  ·refine (AC (c:=(0:ℂ))).congr_of_eventuallyEq ?_;rw[Aj,Hl] at ht;filter_upwards[ht.eventually ((K3.eventually Kj).and ((C P).open_source.mem_nhds HI)),
    (C j).open_target.mem_nhds hy] with y' ⟨h1,h2⟩ h3;have:=Kq j P _ ((C j).map_target h3) h2;rwa [(C j).right_inv h3,Kn _ ((C P).map_source h2),(hL hd h1).2,AW] at this
  ·refine (hI (hq j y hy Hl)).congr_of_eventuallyEq ?_;filter_upwards[ht.eventually_ne Hl] with y' h;exact Ep h
 obtain ⟨u,hu,HC⟩:=P1 a ha λw' HY=>by
  rw[P3 a w' P _ ha HY (isCompact_closedBall p ρ) hK λj z hz K6=>by
   refine (Ep λh=>K6 (by rw[h];exact Kr ρ hρ)).trans ?_;exact (h4 (((C j).continuousAt_symm hz).eventually (K5 _ K6))).trans (h7 _ _),
   AR (g:=λz=>bd d p z*w' P z)
    (C P).open_target.measurableSet λz hz=>by simp only[Kn z hz],
   Hj hd hρ Hf (Ke.trans hK) ((HY.1 P).mono (Ke.trans hK)),Km w' HY,BG]
 let F:E->ℂ:=λx=>q x-u x;have hF:∀ j,∀ y∈(C j).target,(C j).symm y≠P→
  Bf ℝ ∞ (λy=>F ((C j).symm y)) y∧
  Aa ℂ (λy=>F ((C j).symm y)^(m+1)) y:=by
  intro j y hy Hl;have s4:Bf ℝ ∞ (λy=>F ((C j).symm y)) y:=(hq j y hy Hl).sub (h8 hu hy);refine ⟨s4,(ho (s4.differentiableAt (by simp)) ?_).pow _⟩;simp only[F];rw[hY ((hq j y hy Hl).differentiableAt (by simp)) (h6 hu hy),HC j y hy];simp only[a,Ep Hl,Cd]
 obtain ⟨r,hr,Hp⟩:=BV.eventually_iff.1
  ((KM.and Kb.eventually_analyticAt).and (Kj.and ((C P).open_target.eventually_mem hp)));have HM:Al p r⊆(C P).target:=λz hz=>(Hp hz).2.2;obtain ⟨d',HK,Kp⟩:∃ d:ℝ,0< d∧2*d< r^2:=
  ⟨r^2/4,by positivity,by nlinarith[I0 hr]⟩
 obtain ⟨κ,hκ,K1,Kl,Kk⟩:=H6 hC hr HM HK Kp;rw[HJ] at K1;let v:E->ℂ:=λx=>κ x*F x^(m+1);have KA:∀ j,∀ y∈(C j).target,(C j).symm y=P→
  (λy=>v ((C j).symm y)) =ᶠ[𝓝 y] λ_=>0:=by
  intro j y hy Hl;have ht:=(C j).continuousAt_symm hy;rw[Aj,Hl] at ht;filter_upwards[ht.eventually K1] with y' h;simp only[v,h,AW]
 have hv:zS C v:=by
  intro j y hy;refine GZ ?_;by_cases Hl:(C j).symm y=P
  ·exact AC.congr_of_eventuallyEq (KA j y hy Hl)
  ·exact (h8 hκ hy).mul ((hF j y hy Hl).1.pow _)
 have Hn:=P2 v w hv hw;rw[P3 _ w P _ (H1 hC hv) hw (isCompact_closedBall p r) HM λj y hy Kz=>by
  refine (h4 (((C j).continuousAt_symm hy).eventually (Kl _ Kz) |>.mono λx hx=>?_)).trans
   (hn (hF j y hy λh=>Kz (by rw[h];exact Kr r hr)).2);simp only[v,hx,CD]] at Hn
 have Hq:∀ z∈(C P).target,zX (λy=>v ((C P).symm y)) z*w P z =
  bd d' p z*-((1-(z-p)*u ((C P).symm z))^(m+1)*k z):=by
  intro z hz;by_cases HO:z=p
  ·rw[h4 (KA P z hz (by rw[HO,HJ])),h7,(hL HK (by simpa[HO])).2,
    AW,AW]
  have Ka:=(h9 d' p).differentiable (by simp) z;rw[show zX (λy=>v ((C P).symm y)) z=_ from hX (h6 hκ hz)
   ((hF P z hz (HA z hz HO)).2.restrictScalars ℝ),hn (hF P z hz (HA z hz HO)).2,
   h4 (((C P).open_target.eventually_mem hz).mono Kk),
   hY (Ak _) Ka,h7,Hb];by_cases KD:z∈Ah p r
  ·obtain ⟨⟨e1,-⟩,e2,-⟩:=Hp (At KD);have e4:(z-p)*F ((C P).symm z)=1-(z-p)*u ((C P).symm z):=by
    simp only[F,HN z hz,Q,(hL hd e2).1];field_simp [sub_ne_zero.2 HO]
   rw[e1,AH,← e4,FI];ring
  ·rw[(hD HK hr Kp KD).1];ring
 rw[AR (C P).open_target.measurableSet Hq,
  Hj HK hr Kp (At.trans HM) λz hz=>?_] at Hn
 ·exact B6 (Hc HK p) (by simpa using Hv) Hn
 ·obtain ⟨⟨-,e1⟩,e2,e3⟩:=Hp (At hz);have Q5:=ho (h6 hu e3) (by rw[HC P z e3,Kn z e3,(hL hd e2).2]);exact ((((Ak _).sub (((CO).sub_const p).mul Q5)).pow _).mul
   e1.differentiableAt).neg.differentiableWithinAt
end MC
end
export MC (zE)
section
open Set Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate
namespace MD
lemma H3 {α:Type*} (l:Ultrafilter α) {M:ℝ} {d:α->ℂ->ℂ}
 (h:∀ᶠ n in l,Ac ℂ (d n) (Ah 0 3)∧∀ w,‖w‖<3→‖d n w‖≤ M) :
 ∃ H:ℂ->ℂ,Ac ℂ H (Ah 0 3)∧Iv d H l (Ah 0 3):=by
 have hp:∀ w∈Ah (0:ℂ) 3,∃ h:ℂ,BM (λn=>d n w) l (𝓝 h):=by
  intro w hw;obtain ⟨h,-,hh⟩:=(isCompact_closedBall (0:ℂ) M).ultrafilter_le_nhds (l.map (λn=>d n w))
   (le_principal_iff.mpr (h.mono λn hn=>by simpa using hn.2 w (by simpa using hw)));exact ⟨h,hh⟩
 choose! H hH using hp;suffices Kb:Iv d H l (Ah 0 3) from
  ⟨H,Kb.differentiableOn (h.mono λ_ h=>h.1) Ag,Kb⟩;rw[Metric.tendstoLocallyUniformlyOn_iff];intro ε hε z hz;obtain ⟨ρ,hρ,Hm⟩:=CI.mp Ag z hz;have Kd:∀ᶠ n in l,∀ y∈Ah z ρ,Dm (d n y) (d n z)≤2*M/ρ*Dm y z:=by
  filter_upwards[h] with n hn y hy;refine Cc (hn.1.mono Hm) (λx hx=>?_) hy;rw[Bo,Ay];linarith[By (d n x) (d n z),hn.2 x (by simpa using Hm hx),hn.2 z (by simpa using hz)]
 have hs:∀ᶠ y in 𝓝 z,2*M/ρ*Dm y z<ε/3:=
  (show A0 λy=>2*M/ρ*Dm y z by fun_prop).continuousAt.eventually_lt_const
   (by simpa using hε);refine ⟨_,E5 (FK hs (Aw z hρ)),?_⟩;filter_upwards[FP.mp (hH z hz) (ε/3) (by positivity),Kd] with n hn hl y ⟨hy,HI⟩;have h1:Dm (H y) (H z)≤_:=Nt ((hH y (Hm HI)).dist (hH z hz)) (Kd.mono λn h=>h y HI);have h2:=hl y HI;have h3:2*M/ρ*Dm y z<ε/3:=hy;have h4:=dist_triangle4 (H y) (H z) (d n z) (d n y);rw[Gz (H z),Gz (d n z) (d n y)] at h4;linarith
lemma Hj {ι:Type*} [BX ι] (d:ι->ℂ->ℂ) {m:ℝ}
 (hb:∀ a w,‖w‖<3→‖d a w‖≤ m) :
 ∃ hY w₁,‖w₁‖<3∧∀ a w,‖w‖<3→‖d a w‖≤2*‖d hY w₁‖:=by
 let F:ι× Ah (0:ℂ) 3->ℝ:=λp=>‖d p.1 p.2‖;have hB:L6 (M6 F):=⟨m,by rintro _ ⟨p,rfl⟩;exact hb _ _ (A1.mp p.2.2)⟩
 have hS:∀ a w,‖w‖<3→‖d a w‖≤⨆ p,F p:=λa w hw=>le_ciSup hB (a,⟨w,by simpa using hw⟩);have:BX (Ah (0:ℂ) 3):=⟨0,by simp⟩
 rcases le_or_gt (⨆ p,F p) 0 with h | h
 ·exact ⟨Classical.arbitrary ι,0,by simp,λa w hw=>((hS a w hw).trans h).trans (by positivity)⟩
 ·obtain ⟨p,hp⟩:=exists_lt_of_lt_ciSup (half_lt_self h);exact ⟨p.1,p.2,A1.mp p.2.2,λa w hw=>(hS a w hw).trans (by simp only[F] at hp;linarith)⟩
lemma Hd {ι:Type*} [Nn ι] (hW:ι) (N:ι→ι->ℂ→ Prop) (φ J:ι→ι->ℂ->ℂ)
 {M:ℝ} (hφ:∀ a b w,N a b w→‖φ a b w‖≤2) (hJ:∀ a b w,N a b w→‖J a b w‖≤ M)
 (hZ:∀ a w,‖w‖<3->∃ b,N a b w)
 (hU:∀ H:ι->ℂ->ℂ,(∀ a,Ac ℂ (H a) (Ah 0 3))→
  (∀ a b w,‖w‖<3→ N a b w→ H a w=H b (φ a b w)*J a b w)→ H hW 0=0→
  ∀ a w,‖w‖<3→ H a w=0) :
 ∃ C:ℝ,0< C∧∀ (d:ι->ℂ->ℂ) (η m:ℝ),(∀ a,Ac ℂ (d a) (Ah 0 3))→
  (∀ a w,‖w‖<3→‖d a w‖≤ m)→ d hW 0=0→
  (∀ a b w,‖w‖<3→ N a b w→‖d a w-d b (φ a b w)*J a b w‖≤η)→
  ∀ a w,‖w‖<3→‖d a w‖≤ C*η:=by
 have:BX ι:=⟨hW⟩
 by_contra! hcon;obtain ⟨Qf,HC⟩:=hZ hW 0 (by simp);have Qc:=(A2 _).trans (hJ _ _ _ HC);choose d η m HN Qk K5 K6 a w hw Kn using λn:ℕ=>hcon (2*(n+1)) (by positivity);choose hY w₁ Ha Hr using λn=>Hj (d n) (Qk n);let D:ℕ->ℂ:=λn=>d n (hY n) (w₁ n);have hη:∀ n,0≤η n:=λn=>(A2 _).trans (K6 n _ _ _ (by simp) HC);have KA:∀ n:ℕ,((n:ℝ)+1)*η n<‖D n‖:=λn=>by
  linarith[(Kn n).trans_le (Hr n _ _ (hw n))]
 have Kp:∀ n,0<‖D n‖:=λn=>(C1 (by positivity) (hη n)).trans_lt (KA n);let e:ℕ→ι->ℂ->ℂ:=λn a w=>d n a w/D n;have HG:∀ n a b w,‖w‖<3→ N a b w→
  ‖e n a w-e n b (φ a b w)*J a b w‖≤1/((n:ℝ)+1):=λn a b w hw hN=>by
  rw[show e n a w-e n b (φ a b w)*J a b w=(d n a w-d n b (φ a b w)*J a b w)/D n by
   simp only[e];ring,Db,div_le_div_iff₀ (Kp n) (by positivity)]
  nlinarith[K6 n a b w hw hN,KA n,(Nat.cast_nonneg n:(0:ℝ)≤ n)]
 let l:=hyperfilter ℕ;have h0:BM (λn:ℕ=>1/((n:ℝ)+1)) l (𝓝 0):=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop;choose H hHd KO using λa=>H3 l (M:=2) (d:=λn=>e n a) (Bc λn=>
  ⟨(HN n a).div_const _,λw hw=>by
   rw[Db,Ec (Kp n)];exact Hr n a w hw⟩)
 have HF:∀ a w,‖w‖<3→ BM (λn=>e n a w) l (𝓝 (H a w)):=λa w hw=>
  (KO a).tendsto_at (by simpa using hw);have Q1:∀ a w,‖w‖<3→ H a w=0:=by
  refine hU H hHd (λa b w hw hN=>?_) (Es (HF hW 0 (by simp)) (by simp[e,K5]));exact AQ.mp (Es
   ((HF a w hw).sub ((HF b _ ((hφ _ _ _ hN).trans_lt (by norm_num))).mul_const (J a b w)))
   (squeeze_zero_norm (λn=>HG n a b w hw hN) h0))
 have Qp:∀ᶠ n in (l:Np ℕ),∀ a,∀ w∈Al (0:ℂ) 2,‖e n a w‖<1/(4*(M+1)):=by
  refine Eo.mpr λa=>?_;have h1:=(tendstoLocallyUniformlyOn_iff_forall_isCompact Ag).mp (KO a)
   (Al 0 2) (Cj (by norm_num)) (isCompact_closedBall _ _);filter_upwards[GH.mp h1 (1/(4*(M+1))) (by positivity)] with n hn w hw;simpa[Q1 a w ((BB.mp hw).trans_lt (by norm_num))] using hn w hw
 obtain ⟨n,Qb,Qv⟩:=(Qp.and (h0.eventually_lt_const (show (0:ℝ)<1/4 by norm_num))).exists;obtain ⟨b,hb⟩:=hZ (hY n) (w₁ n) (Ha n);have h1:=HG n _ b _ (Ha n) hb;have h4:‖e n (hY n) (w₁ n)‖=1:=by rw[Db];exact Ff (Kp n).ne'
 have h5:‖e n b (φ (hY n) b (w₁ n))*J (hY n) b (w₁ n)‖≤1/4:=by
  rw[Bi]
  calc _≤1/(4*(M+1))*(M+1):=by
        gcongr
        ·exact (Qb b _ (by simpa using hφ _ _ _ hb)).le
        ·linarith[hJ _ _ _ hb]
   _=1/4:=by field_simp
 linarith[DX (e n (hY n) (w₁ n)) (e n b (φ (hY n) b (w₁ n))*J (hY n) b (w₁ n))]
lemma Hg {F:Af 2->ℂ} {y z:Af 2} {δ m:ℝ} (hδ:0<δ)
 (hF:Ac ℂ F (Ah y δ)) (hb:∀ x∈Ah y δ,‖F x‖≤ m) (hz:z∈Ah y δ) :
 ‖F z-F y‖≤2*m/δ*‖z-y‖∧
 ‖F z-F y-fderiv ℂ F y (z-y)‖≤4*m/δ^2*‖z-y‖^2:=by
 have hy:=An (x:=y) hδ;have hm:Nh F (Ah y δ) (Al (F y) (2*m)):=λx hx=>by
  rw[Bo,Ay];linarith[By (F x) (F y),hb x hx,hb y hy]
 have Qq:=De hF hm hδ;refine ⟨by simpa[Ay] using Cc hF hm hz,?_⟩;have h1:=Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n:=1) (R₂:=4*m)
  (f:=λx=>F x-fderiv ℂ F y (x-y)) (hF.sub (by fun_prop)) (λx hx=>?_) ?_ hz
 ·simp only[Cd,F4,CF,Ay] at h1;rw[HH];exact h1.trans_eq (by ring)
 ·have h2:‖fderiv ℂ F y (x-y)‖≤2*m:=by
   refine (ContinuousLinearMap.le_of_opNorm_le _ Qq _).trans ?_;rw[CY,Ec hδ];have:=(A2 _).trans (hb y hy);gcongr;exact (mem_ball_iff_norm.mp hx).le
  have h3:=mem_closedBall_iff_norm.mp (hm hx);simp only[Bo,Ay,Cd,F4,CF];rw[HH];linarith[By (F x-F y) (fderiv ℂ F y (x-y))]
 ·simpa[HH] using
   ((hF.differentiableAt (Aw y hδ)).hasFDerivAt.isLittleO).norm_right
lemma H7 {G:Type*} [Am G] [A6 ℂ G] [CN G]
 {U:Set (Af 2× ℂ)} {f:Af 2× ℂ→ G} (hU:Av U)
 (hf:Ac ℂ f U):B3 ℂ ∞ f U:=by
 let E:(Af 2× ℂ) ≃L[ℂ] Af 3:=ContinuousLinearEquiv.ofFinrankEq (by simp[FO]);exact ((zA (hU.preimage E.symm.continuous)
  (hf.comp E.symm.differentiable.differentiableOn λx hx=>hx)).comp E.contDiff.contDiffOn
  λx hx=>by simpa using hx).congr λx _=>by simp
lemma hX {G:Type*} [Am G] [A6 ℂ G] [CN G]
 {U:Set (Af 2× ℂ)} {f:Af 2× ℂ→ G} (hU:Av U)
 (hf:Ac ℂ f U):Ac ℂ (fderiv ℂ f) U:=
 ((H7 hU hf).fderiv_of_isOpen (m:=1) hU (by norm_cast)).differentiableOn (by simp)
lemma Hl {Dom:Set (Af 2× ℂ)} {φ:Af 2× ℂ->ℂ} (HS:Av Dom)
 (hφ:Ac ℂ φ Dom) {ho:Af 2}
 (hK:Bq {w:ℂ | ‖w‖≤3∧(ho,w)∈Dom∧‖φ (ho,w)‖≤2}) :
 ∃ M:ℝ,∀ᶠ y in 𝓝 ho,∀ w,‖w‖≤3∧(ho,w)∈Dom∧‖φ (ho,w)‖≤2→
  (y,w)∈Dom∧‖φ (y,w)‖<3∧‖fderiv ℂ φ (y,w) (0,1)‖< M:=by
 have KV:AO (λq=>fderiv ℂ φ q (0,1)) Dom:=
  (hX HS hφ).continuousOn.clm_apply Ck;obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn
  (KV.comp (f:=λw=>(ho,w)) (by fun_prop) λw hw=>hw.2.1);obtain ⟨u,v,hu,-,Q7,Q8,Q5⟩:=generalized_tube_lemma isCompact_singleton hK
  ((hφ.continuousOn.norm.isOpen_inter_preimage HS (isOpen_Iio (a:=3))).inter
   (KV.norm.isOpen_inter_preimage HS (isOpen_Iio (a:=M+1)))) (by
   rintro ⟨y,w⟩ ⟨rfl,h⟩;exact ⟨⟨h.2.1,h.2.2.trans_lt (by norm_num)⟩,h.2.1,(hM _ h).trans_lt (by linarith)⟩)
 refine ⟨M+1,?_⟩;filter_upwards[hu.mem_nhds (Q7 rfl)] with y hy w hw;have h4:=Q5 (mk_mem_prod hy (Q8 hw));exact ⟨h4.1.1,h4.1.2,h4.2.2⟩
lemma Hs {ι:Type*} [Nn ι] (hW:ι) (ho:Af 2) {r₀:ℝ} (HZ:0< r₀)
 (Dom:ι→ι→ Set (Af 2× ℂ)) (φ:ι→ι→ Af 2× ℂ->ℂ)
 (HS:∀ a b,Av (Dom a b)) (hφ:∀ a b,Ac ℂ (φ a b) (Dom a b))
 (g:ι→ Af 2->ℂ->ℂ)
 (hg:∀ a,∀ y∈Ah ho r₀,Ac ℂ (g a y) (Ah 0 4))
 (HR:∀ y∈Ah ho r₀,g hW y 0=1)
 (Hp:∀ a b y w,y∈Ah ho r₀->(y,w)∈Dom a b→‖w‖<4→
  g a y w=g b y (φ a b (y,w))*fderiv ℂ (φ a b) (y,w) (0,1))
 (KY:∀ a b,Bq {w:ℂ | ‖w‖≤3∧(ho,w)∈Dom a b∧‖φ a b (ho,w)‖≤2})
 (hZ:∀ a w,‖w‖<3->∃ b,(ho,w)∈Dom a b∧‖φ a b (ho,w)‖≤2)
 (hU:∀ H:ι->ℂ->ℂ,(∀ a,Ac ℂ (H a) (Ah 0 3))→
  (∀ a b w,‖w‖<3->(ho,w)∈Dom a b→‖φ a b (ho,w)‖≤2→
   H a w=H b (φ a b (ho,w))*fderiv ℂ (φ a b) (ho,w) (0,1))→ H hW 0=0→
  ∀ a w,‖w‖<3→ H a w=0) :
 ∀ a w,‖w‖<3→ Aa ℂ (λq:Af 2× ℂ=>g a q.1 q.2) (ho,w):=by
 have:BX ι:=⟨hW⟩
 let J:ι→ι→ Af 2× ℂ->ℂ:=λa b q=>fderiv ℂ (φ a b) q (0,1);have Q4:∀ a b,Ac ℂ (J a b) (Dom a b):=λa b=>
  (hX (HS a b) (hφ a b)).clm_apply (Bt _);let N:ι→ι->ℂ→ Prop:=λa b w=>‖w‖≤3∧(ho,w)∈Dom a b∧‖φ a b (ho,w)‖≤2;choose Kq K0 using λa b=>Hl (HS a b) (hφ a b) (KY a b);obtain ⟨M,hM⟩:=Ll (λp:ι× ι=>Kq p.1 p.2);obtain ⟨δ,hδ,hy⟩:=As.mp (CU (Aw ho HZ)
  (Eo.mpr λa=>Eo.mpr λb=>K0 a b));have HJ:∀ {a b w},N a b w->∀ y∈Ah ho δ,(y,w)∈Dom a b∧‖φ a b (y,w)‖<3∧
  ‖J a b (y,w)‖≤ M:=fun {a b w} h y Qe=>
  have h:=(hy y Qe).2 a b w h
  ⟨h.1,h.2.1,h.2.2.le.trans (hM ⟨(a,b),rfl⟩)⟩;have HL:=An (x:=ho) hδ;have HK:=(hy ho HL).1;have HB:∀ a w,‖w‖<3->∃ b,N a b w:=λa w hw=>(hZ a w hw).imp λb hb=>⟨hw.le,hb⟩
 have Qc:0≤ M:=by
  obtain ⟨b,hb⟩:=HB hW 0 (by simp);exact (A2 _).trans (HJ hb ho HL).2.2
 obtain ⟨C,hC,Ka⟩:=Hd hW N (λa b w=>φ a b (ho,w)) (λa b w=>J a b (ho,w))
  (λa b w h=>h.2.2) (λa b w h=>(HJ h ho HL).2.2) HB
  (λH h1 h2 h3=>hU H h1 (λa b w hw h4 h5=>h2 a b w hw ⟨hw.le,h4,h5⟩) h3);let T:ι→ι->ℂ->(ℂ->ℂ)→ Af 2->ℂ:=λa b w u y=>u (φ a b (y,w))*J a b (y,w);have hT:∀ {a b w},N a b w->∀ {u:ℂ->ℂ} {m:ℝ},Ac ℂ u (Ah 0 3)→
  (∀ x,‖x‖<3→‖u x‖≤ m)->∀ y∈Ah ho δ,
  ‖T a b w u y-T a b w u ho‖≤2*(m*M)/δ*‖y-ho‖∧
  ‖T a b w u y-T a b w u ho-fderiv ℂ (T a b w u) ho (y-ho)‖≤
   4*(m*M)/δ^2*‖y-ho‖^2:=by
  intro a b w hN u m hu hm y Qm;have KG:Ac ℂ (λy:Af 2=>(y,w)) (Ah ho δ):=by fun_prop
  refine Hg hδ (FD (hu.comp ((hφ a b).comp KG λy hy=>(HJ hN y hy).1)
   λy hy=>by simpa using (HJ hN y hy).2.1) ((Q4 a b).comp KG λy hy=>(HJ hN y hy).1))
   (λy hy=>?_) Qm;have h:=HJ hN y hy;rw[Bi];exact CW (hm _ h.2.1) h.2.2 (A2 _) ((A2 _).trans (hm _ h.2.1))
 have HU:∀ y∈Ah ho r₀,∀ a,Ac ℂ (g a y) (Ah 0 3):=λy hy a=>
  (hg a y hy).mono (Ar (by norm_num));have KP:∀ y∈Ah ho r₀,∃ m:ℝ,∀ a w,‖w‖<3→‖g a y w‖≤ m:=by
  intro y hy;choose m hm using λa=>(isCompact_closedBall (0:ℂ) 3).exists_bound_of_continuousOn
   ((hg a y hy).continuousOn.mono (Cj (by norm_num)));obtain ⟨m',Ql⟩:=Ll m;exact ⟨m',λa w hw=>(hm a w (by simpa using hw.le)).trans (Ql ⟨a,rfl⟩)⟩
 obtain ⟨Hb,Hn⟩:=KP ho HK;have Kt:0≤ Hb:=(A2 _).trans (Hn hW 0 (by simp));let d:Af 2→ι->ℂ->ℂ:=λy a w=>g a y w-g a ho w;have HN:∀ y∈Ah ho δ,∀ a,Ac ℂ (d y a) (Ah 0 3):=λy h a=>
  (HU y (hy y h).1 a).sub (HU _ HK a);have K5:∀ y∈Ah ho δ,d y hW 0=0:=λy h=>by simp[d,HR _ (hy y h).1,HR _ HK]
 have HW:∀ y∈Ah ho δ,∀ a b w,N a b w→ d y a w-d y b (φ a b (ho,w))*J a b (ho,w) =
  (T a b w (g b ho) y-T a b w (g b ho) ho)+(T a b w (d y b) y-T a b w (d y b) ho):=by
  intro y h a b w hN;have h4:=hN.1.trans_lt (show (3:ℝ)<4 by norm_num);simp only[d,T,J,Hp a b y w (hy y h).1 (HJ hN y h).1 h4,Hp a b ho w HK hN.2.1 h4];ring
 set k:=C*(2*M/δ) with hk;have Qw:0≤ k:=by positivity
 have Q9:BM (λy=>‖y-ho‖) (𝓝 ho) (𝓝 0):=tendsto_norm_sub_self ho;have K4:∀ᶠ y in 𝓝 ho,y∈Ah ho δ∧∀ a w,‖w‖<3→‖d y a w‖≤4*k*Hb*‖y-ho‖:=by
  have h2:BM (λy=>k*‖y-ho‖) (𝓝 ho) (𝓝 0):=by simpa using Q9.const_mul k
  filter_upwards[Aw ho hδ,h2.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with y h h2;refine ⟨h,λa w hw=>?_⟩;obtain ⟨m,hm⟩:=KP y (hy y h).1;have KD:∀ a w,‖w‖<3→‖d y a w‖≤ m+Hb:=λa w hw=>
   (By _ _).trans (ED (hm a w hw) (Hn a w hw));obtain ⟨hY,w₁,Ha,Hr⟩:=Hj (d y) KD;have h1:=Ka (d y) (2*((Hb+2*‖d y hY w₁‖)*M)/δ*‖y-ho‖) _ (HN y h) KD (K5 y h)
   (λa b w hw hN=>by
    rw[HW y h a b w hN];exact (BC _ _).trans ((ED (hT hN (HU ho HK b) (Hn b) y h).1
     (hT hN (HN y h b) (Hr b) y h).1).trans_eq (by ring))) hY w₁ Ha
  have h3:‖d y hY w₁‖≤ k*‖y-ho‖*Hb+k*‖y-ho‖*(2*‖d y hY w₁‖):=
   h1.trans_eq (by rw[hk];ring);have h4:k*‖y-ho‖*(2*‖d y hY w₁‖)≤1/4*(2*‖d y hY w₁‖):=by gcongr
  linarith[Hr a w hw]
 let Λ:ι→ι->ℂ→ Af 2→L[ℂ] ℂ:=λa b w=>fderiv ℂ (T a b w (g b ho)) ho;obtain ⟨Ho,KB,KU⟩:∃ Ho:ℝ,0≤ Ho∧∀ᶠ y in 𝓝 ho,∀ a b w,N a b w→
  ‖d y a w-d y b (φ a b (ho,w))*J a b (ho,w)-Λ a b w (y-ho)‖≤ Ho*‖y-ho‖^2:=by
  refine ⟨4*(Hb*M)/δ^2+2*(4*k*Hb*M)/δ,by positivity,K4.mono λy ⟨h,h1⟩ a b w hN=>?_⟩;rw[HW y h a b w hN,LI];exact (BC _ _).trans ((ED (hT hN (HU ho HK b) (Hn b) y h).2
   (hT hN (HN y h b) (h1 b) y h).1).trans_eq (by ring))
 have Ku:∀ v:Af 2,∃ (D:ι->ℂ->ℂ) (m:ℝ),(∀ a,Ac ℂ (D a) (Ah 0 3))∧
  (∀ a w,‖w‖<3→‖D a w‖≤ m)∧D hW 0=0∧
  ∀ a b w,‖w‖<3→ N a b w→ D a w-D b (φ a b (ho,w))*J a b (ho,w)=Λ a b w v:=by
  intro v;let l:=Ultrafilter.of (𝓝[≠] (0:ℂ));have hl:(l:Np ℂ)≤𝓝[≠] 0:=Ultrafilter.of_le _;have Kg:BM (λc:ℂ=>ho+c•v) l (𝓝 ho):=
   (LA (by fun_prop) 0 ho (by simp)).mono_left (hl.trans A5);have Ke:∀ᶠ c in (l:Np ℂ),c≠0:=hl AX;let q:ℂ→ι->ℂ->ℂ:=λc a w=>d (ho+c•v) a w/c;have KF:∀ᶠ c in (l:Np ℂ),∀ a w,‖w‖<3→‖q c a w‖≤4*k*Hb*‖v‖:=by
   filter_upwards[Ke,Kg.eventually K4] with c hc h a w hw;have h1:=h.2 a w hw;rw[B8,IH] at h1;rw[Db,Ec (AL.mpr hc)];linarith
  choose D Kk Qu using λa=>H3 l (d:=λc=>q c a)
   ((KF.and (Kg.eventually K4)).mono λc h=>⟨(HN _ h.2.1 a).div_const _,h.1 a⟩);have HF:∀ a w,‖w‖<3→ BM (λc=>q c a w) l (𝓝 (D a w)):=λa w hw=>
   (Qu a).tendsto_at (by simpa using hw);refine ⟨D,_,Kk,λa w hw=>Nt (HF a w hw).norm (KF.mono λc h=>h a w hw),?_,?_⟩
  ·exact Es (HF hW 0 (by simp)) (D8.congr'
    ((Kg.eventually K4).mono λc h=>by simp[q,K5 _ h.1]))
  ·intro a b w hw hN;refine AQ.mp (Es (((HF a w hw).sub
    ((HF b _ (hN.2.2.trans_lt (by norm_num))).mul_const (J a b (ho,w)))).sub_const _)
    (squeeze_zero_norm' (a:=λc:ℂ=>Ho*‖v‖^2*‖c‖) ?_ ?_))
   ·filter_upwards[Ke,Kg.eventually KU] with c hc h;have h1:=h a b w hN;rw[B8,IH,BW,AH] at h1;rw[show q c a w-q c b (φ a b (ho,w))*J a b (ho,w)-Λ a b w v=(d (ho+c•v) a w -
     d (ho+c•v) b (φ a b (ho,w))*J a b (ho,w)-c*Λ a b w v)/c by simp only[q];field_simp,
     Db,Ec (AL.mpr hc)];exact h1.trans_eq (by ring)
   ·exact (LA (by fun_prop) 0 _ (by simp)).mono_left (hl.trans A5)
 choose D m Kk Qj KZ hDe using λj:Fin 2=>Ku (G6 j 1);let e:Af 2→ι->ℂ->ℂ:=λy a w=>d y a w-∑ j,(y j-ho j)*D j a w;have he:∀ᶠ y in 𝓝 ho,∀ a w,‖w‖<3→‖e y a w‖≤ C*(Ho*‖y-ho‖^2):=by
  filter_upwards[K4,KU] with y ⟨h,h1⟩ h2;refine Ka (e y) _ (4*k*Hb*‖y-ho‖+∑ j,‖y j-ho j‖*m j)
   (λa=>(HN y h a).sub (IE λj _=>(Kk j a).const_mul _))
   (λa w hw=>(By _ _).trans (ED (h1 a w hw) ((NU _ _).trans
    (Mv λj _=>by rw[Bi];gcongr;exact Qj j a w hw))))
   (by simp[e,K5 y h,KZ]) λa b w hw hN=>?_;refine (le_of_eq ?_).trans (h2 a b w hN);have h5:y-ho=∑ j,(y j-ho j)•(G6 j 1:Af 2):=by
   ext i;fin_cases i <;> simp
  rw[h5,NC];simp only[BW,AH,← hDe _ a b w hw hN,e,Eb];congr 1;ring
 intro a w hw;have Qn:Ah (0:ℂ) 3∈𝓝 w:=Ag.mem_nhds (by simpa using hw);have hE:AF (λq:Af 2× ℂ=>e q.1 a q.2) (0:Af 2× ℂ→L[ℂ] ℂ) (ho,w):=by
  refine (Asymptotics.IsBigO.of_bound (C*Ho) ?_).hasFDerivAt (n:=2) (by norm_num);filter_upwards[(Bp (p:=(ho,w))).eventually he,
   (Be.norm.continuousAt (x:=(ho,w))).eventually_lt_const hw] with q h1 h2;rw[E3,norm_norm,Bw];exact (h1 a q.2 h2).trans (by gcongr;exact norm_fst_le (q-(ho,w)))
 have hc:∀ {u:ℂ->ℂ},Ac ℂ u (Ah 0 3)→
  Aa ℂ (λq:Af 2× ℂ=>u q.2) (ho,w):=λhu=>
  (hu.differentiableAt Qn).comp (ho,w) Ds;refine (((hc (HU ho HK a)).add (EZ (u:=GJ)
  λj _=>DifferentiableAt.fun_mul (a:=λq:Af 2× ℂ=>q.1 j-ho j) (by fun_prop)
   (hc (Kk j a)))).add hE.differentiableAt).congr_of_eventuallyEq (Bc λq=>?_);simp[e,d]
def Cx {n:ℕ} {X:Type} [Ad X] (A:AZ n X):Prop:=
 (∀ x,x∈(A x).source)∧∀ i j x,x∈(A i).source→ x∈(A j).source→
  Aa ℂ (λz=>A j ((A i).symm z)) (A i x)
section Chain
variable {X G H K:Type*} [Ad X] [Am G] [A6 ℂ G]
 [Am H] [A6 ℂ H] [Am K] [A6 ℂ K]
 (e:Ai X G) (a:Ai X H) {F:X→ K} {x:X}
lemma H5 {u:X→ H} {g:H→ K} (he:x∈e.source) {L:H→L[ℂ] K} {M:G→L[ℂ] H}
 (h1:AF g L (u x)) (h2:AF (λq=>u (e.symm q)) M (e x)) :
 AF (λq=>g (u (e.symm q))) (L.comp M) (e x):=
 Dz (e x) (g:=g) (f:=λq=>u (e.symm q)) (by simpa only[e.left_inv he] using h1) h2
lemma hV (he:x∈e.source) (ha:x∈a.source) {L:H→L[ℂ] K} {M:G→L[ℂ] H}
 (h1:AF (λz=>F (a.symm z)) L (a x))
 (h2:AF (λq=>a (e.symm q)) M (e x)) :
 AF (λq=>F (e.symm q)) (L.comp M) (e x):=by
 refine (H5 e he h1 h2).congr_of_eventuallyEq ?_;filter_upwards[(e.continuousAt_symm (e.map_source he)).eventually_mem
  (by rw[e.left_inv he];exact a.open_source.mem_nhds ha)] with q hq;rw[a.left_inv hq]
lemma H9 (he:x∈e.source) (ha:x∈a.source)
 (h1:Aa ℂ (λz=>e (a.symm z)) (a x))
 (h2:Aa ℂ (λq=>a (e.symm q)) (e x)) (v:G) :
 fderiv ℂ (λz=>e (a.symm z)) (a x) (fderiv ℂ (λq=>a (e.symm q)) (e x) v)=v:=
 LZ ((hV e a he ha h1.hasFDerivAt h2.hasFDerivAt).unique
  ((F6 _).congr_of_eventuallyEq
   (C2 (e.open_target.mem_nhds (e.map_source he)) λ_=>e.right_inv))) v
end Chain
lemma H4 (L:Af 3→L[ℂ] Af 2) (hL:Function.Surjective L) :
 ∃ (l:Af 3→L[ℂ] ℂ) (E:Af 3 ≃L[ℂ] (Af 2× ℂ)),∀ v,E v=(L v,l v):=by
 have hk:Nl ℂ L.ker=Nl ℂ ℂ:=by
  have h1:=LinearMap.finrank_range_add_finrank_ker (L:Af 3→ₗ[ℂ] Af 2);rw[Lb.mpr hL] at h1;simp at h1 ⊢;omega
 let k:=LinearEquiv.ofFinrankEq _ _ hk;obtain ⟨l,hl⟩:=LinearMap.exists_extend (k:L.ker→ₗ[ℂ] ℂ);let F:Af 3→ₗ[ℂ] (Af 2× ℂ):=(L:Af 3→ₗ[ℂ] Af 2).prod l;refine ⟨DW l,(LinearEquiv.ofInjectiveOfFinrankEq F ?_
  (by simp[FO])).toContinuousLinearEquiv,λv=>rfl⟩;refine FB.mp (LinearMap.ker_eq_bot'.mpr λv hv=>?_);have h1:L v=0:=A4 EE hv;have h2:l v=0:=A4 F9 hv;have h3:=LinearMap.congr_fun hl ⟨v,h1⟩;exact A4 GG (k.map_eq_zero_iff.mp (by simpa[h2] using h3.symm))
section Geo
variable {X S:Type} [Ad X] [Ad S] {A:AZ 3 X} {B:AZ 2 S}
 {f:X→ S} {s₀:S} {r:ℝ}
def Hf (A:AZ 3 X) (B:AZ 2 S) (f:X→ S):Prop:=
 A0 f∧∀ i j x,x∈(A i).source→ f x∈(B j).source→
  Aa ℂ (λz=>B j (f ((A i).symm z))) (A i x)
def Km (A:AZ 3 X) (B:AZ 2 S) (f:X→ S) (s₀:S)
 (e:Ai X (Af 2× ℂ)) (x:X):Prop:=
 (f x∈(B s₀).source∧(e x).1=B s₀ (f x))∧∀ i,x∈(A i).source→
  Aa ℂ (λz=>e ((A i).symm z)) (A i x)∧
  Aa ℂ (λq=>A i (e.symm q)) (e x)
def H2 (A:AZ 3 X) (B:AZ 2 S) (f:X→ S) (s₀:S) (r:ℝ)
 (e:Ai X (Af 2× ℂ)):Prop:=
 e.target=Ah (B s₀ s₀) r×ˢ Ah (0:ℂ) 4∧∀ x∈e.source,Km A B f s₀ e x
lemma H6 (hA:Cx A) (hB:Cx B) (hf:Hf A B f) {hI:X} (hx:f hI=s₀) (H8:s₀∉zY A B f) :
 ∃ ρ,0<ρ∧∃ e:Ai X (Af 2× ℂ),hI∈e.source∧
  e hI=(B s₀ s₀,0)∧Ah (B s₀ s₀) ρ×ˢ Ah (0:ℂ) 4⊆e.target∧
  ∀ x∈e.source,e x∈Ah (B s₀ s₀) ρ×ˢ Ah (0:ℂ) 4→ Km A B f s₀ e x:=by
 subst hx;have Hv:=hA.1 hI;generalize hP:A hI=P at*
 generalize hQ:B (f hI)=Q at*
 let G:Af 3→ Af 2:=λz=>Q (f (P.symm z));let U:=P.target∩P.symm ⁻¹' (f ⁻¹' Q.source);have hU:Av U:=P.isOpen_inter_preimage_symm (Q.open_source.preimage hf.1);have h0:P hI∈U:=⟨P.map_source Hv,by
  simp only[Bb,P.left_inv Hv,← hQ];exact hB.1 _⟩
 have hG:∀ z∈U,Aa ℂ G z:=λz hz=>by
  have:=hf.2 hI (f hI) (P.symm z) (hP ▸ P.map_target hz.1) (hQ ▸ hz.2);rwa [hP,hQ,P.right_inv hz.1] at this
 obtain ⟨l,E,hE⟩:=H4 (fderiv ℂ G (P hI))
  (NS.mp λh=>H8 ⟨hI,rfl,by rw[hP,hQ];exact h⟩);let Φ:Af 3→ Af 2× ℂ:=λz=>(G z,l z-l (P hI))
 have hΦ:∀ z∈U,Aa ℂ Φ z:=λz hz=>(hG z hz).prodMk (by fun_prop);have HP:Bf ℂ ∞ Φ (P hI):=(zA hU λz hz=>
  (hΦ z hz).differentiableWithinAt).contDiffAt (hU.mem_nhds h0);have HQ:AF Φ (E:Af 3→L[ℂ] Af 2× ℂ) (P hI):=
  ((hG _ h0).hasFDerivAt.prodMk (l.hasFDerivAt.sub_const _)).congr_fderiv (by ext v <;> simp[hE]);let h:=HP.toOpenPartialHomeomorph Φ HQ (by simp);have hh:P hI∈h.source:=HP.mem_toOpenPartialHomeomorph_source HQ (by simp);have He:Bf ℂ ∞ h.symm (Φ (P hI)):=HP.to_localInverse HQ (by simp);have Kl:∀ᶠ q in 𝓝 (Φ (P hI)),q∈h.target∧h.symm q∈U∧Aa ℂ h.symm q:=
  CU (h.open_target.mem_nhds (h.map_source hh)) (CU
   (He.continuousAt.eventually_mem (hU.mem_nhds (by rw[show h.symm (Φ (P hI))=_ from h.left_inv hh];exact h0)))
   (((He.of_le (show (1:NI ℕ∞)≤∞ by simp)).eventually (by simp)).mono
    λq hq=>hq.differentiableAt (by simp)));obtain ⟨ρ,hρ,hb⟩:=As.mp Kl;rw[show Φ (P hI)=(Q (f hI),0) by simp[Φ,G,P.left_inv Hv],← Ng] at hb;have hc:(4/ρ:ℂ)≠0:=C7 (by norm_num) (by exact_mod_cast hρ.ne');let σ:(Af 2× ℂ) ≃ₜ (Af 2× ℂ):=
  (Homeomorph.refl _).prodCongr (Homeomorph.mulLeft₀ (4/ρ:ℂ) hc);have hσ:∀ q,σ.symm q=(q.1,(4/ρ:ℂ)⁻¹*q.2):=λq=>rfl;have hT:∀ q∈Ah (Q (f hI)) ρ×ˢ Ah (0:ℂ) 4,σ.symm q∈Ah (Q (f hI)) ρ×ˢ Ah (0:ℂ) ρ:=by
  refine λq hq=>⟨hq.1,?_⟩
  have h1:‖q.2‖<4:=by simpa using hq.2
  rw[hσ,A1,Bi,D2,Db,AU,Real.norm_eq_abs,BU hρ];simp only[Md,inv_div];nlinarith
 refine ⟨ρ,hρ,(P.trans h).transHomeomorph σ,⟨Hv,hh⟩,?_,λq hq=>?_,λx hx hq=>?_⟩
 ·show (Q (f (P.symm (P hI))),(4/ρ:ℂ)*(l (P hI)-l (P hI)))=_;rw[P.left_inv Hv,Cd,BG]
 ·have:=hb _ (hT q hq);show σ.symm q∈(P.trans h).target;rw[OpenPartialHomeomorph.trans_target];exact ⟨this.1,this.2.1.1⟩
 ·obtain ⟨Kr,Qa⟩:x∈P.source∧P x∈h.source:=hx;have h2:=hb _ (hT _ hq);have h3:σ.symm ((P.trans h).transHomeomorph σ x)=Φ (P x):=σ.symm_apply_apply _;have h4:h.symm (Φ (P x))=P x:=h.left_inv Qa;rw[h3,h4] at h2;obtain ⟨-,h5,h6⟩:=h2;have h7:=P.left_inv Kr;refine ⟨⟨by simpa only[Bb,h7,hQ] using h5.2,?_⟩,λi hi=>⟨?_,?_⟩⟩
  ·show Q (f (P.symm (P x)))=_;rw[h7,hQ]
  ·have h8:Aa ℂ (λz=>((Φ z).1,(4/ρ:ℂ)*(Φ z).2)) (P x):=by
    have:=hΦ _ h5;fun_prop
   exact (H5 (A i) (u:=P) hi h8.hasFDerivAt
    (hP ▸ hA.2 i hI x hi (hP ▸ Kr)).hasFDerivAt).differentiableAt
  ·refine Au _ (g:=λz=>A i (P.symm z)) (f:=λq=>h.symm (σ.symm q)) ?_
    (Au _ (by rw[h3];exact h6) (show Aa ℂ
     (λq:Af 2× ℂ=>(q.1,(4/ρ:ℂ)⁻¹*q.2)) _ by fun_prop));simpa only[h3,h4,hP] using hA.2 hI i x (hP ▸ Kr) hi
lemma H1 [AN X] [A9 X] [AN S] (hA:Cx A) (hB:Cx B)
 (hf:Hf A B f) (hs₀:s₀∉zY A B f) :
 ∃ (ι:Type) (_:Nn ι) (r:ℝ) (e:ι→ Ai X (Af 2× ℂ)),0< r∧
  (∀ a,H2 A B f s₀ r (e a))∧Ah (B s₀ s₀) r⊆(B s₀).target∧
  ∀ x,f x∈(B s₀).source→ B s₀ (f x)∈Ah (B s₀ s₀) r->∃ a,x∈(e a).source∧‖(e a x).2‖<2:=by
 choose ρ hρ Hu Qg K8 ht KJ using λx:{x //f x=s₀}=>H6 hA hB hf x.2 hs₀;have KR:∀ a b:ℝ,Av (Ah (B s₀ s₀) a×ˢ Ah (0:ℂ) b):=λa b=>Ag.prod Ag;let U:{x //f x=s₀}→ Set X:=λx=>(Hu x).source∩Hu x ⁻¹' (Ah (B s₀ s₀) (ρ x)×ˢ Ah (0:ℂ) 2);have hU:∀ x,Av (U x):=λx=>(Hu x).isOpen_inter_preimage (KR _ _);obtain ⟨t,Qr⟩:=(EA.preimage hf.1).isCompact.elim_finite_subcover U hU λx hx=>
  G4.mpr ⟨⟨x,hx⟩,Qg _,by simp[K8,hρ]⟩;have K7:Av (f '' (⋃ i∈t,U i)ᶜ)ᶜ:=
  ((isOpen_biUnion λi _=>hU i).isClosed_compl.isCompact.image hf.1).isClosed.isOpen_compl;obtain ⟨Hy,HY,HD⟩:=Eu.mp (((B s₀).isOpen_inter_preimage_symm K7).mem_nhds
  ⟨(B s₀).map_source (hB.1 s₀),by
   rw[Bb,(B s₀).left_inv (hB.1 s₀)];rintro ⟨x,hx,Hv⟩;exact hx (Qr Hv)⟩)
 obtain ⟨HA,HX,HM⟩:=((Eo.mpr λi:{i //i∈t}=>
  A5 (s:=Ioi (0:ℝ)) (Iic_mem_nhds (hρ i.1))).and AX).exists;have hb:=Ar (x:=B s₀ s₀) (Bg Hy HA);have hT:∀ i:{i //i∈t},Ah (B s₀ s₀) (min Hy HA)×ˢ Ah (0:ℂ) 4⊆Ah (B s₀ s₀) (ρ i.1)×ˢ Ah (0:ℂ) 4:=
  λi=>prod_mono (Ar ((AM _ _).trans (HX i))) Hh;refine ⟨{i //i∈t},inferInstance,min Hy HA,λi=>((Hu i.1).symm.restrOpen _ (KR (min Hy HA) 4)).symm,
  Df HY HM,λi=>⟨inter_eq_right.mpr ((hT i).trans (ht i.1)),λx hx=>KJ i.1 x hx.1 (hT i hx.2)⟩,
  λy hy=>(HD (hb hy)).1,λx hx KM=>?_⟩;have h2:=(HD (hb KM)).2;rw[Bb,(B s₀).left_inv hx] at h2;obtain ⟨i,hi,Kf⟩:=Gw.mp (NS.mp λh=>h2 ⟨x,h,rfl⟩);have h3:=prod_mono Hh (Ar (show (2:ℝ)≤4 by norm_num)) Kf.2;refine ⟨⟨i,hi⟩,⟨Kf.1,?_,h3.2⟩,by simpa using Kf.2.2⟩;show (Hu i x).1∈_;rw[(KJ i x Kf.1 h3).1.2];exact KM
lemma Hi (hB:Cx B) (hf:Hf A B f)
 {e:Ai X (Af 2× ℂ)} (he:H2 A B f s₀ r e)
 {x:X} (hx:x∈e.source) {i:X} (hi:x∈(A i).source) (v:Af 2× ℂ) :
 fderiv ℂ (λz=>B (f x) (f ((A i).symm z))) (A i x) (fderiv ℂ (λq=>A i (e.symm q)) (e x) v) =
 fderiv ℂ (λy=>B (f x) ((B s₀).symm y)) (B s₀ (f x)) v.1:=by
 have Hv:=(he.2 x hx).1;have h3:=(hB.2 s₀ (f x) (f x) Hv.1 (hB.1 _)).hasFDerivAt;have h5:=Dz (e x) (g:=λy=>B (f x) ((B s₀).symm y)) (f:=EE)
  (by rw[Hv.2];exact h3) MQ;refine LZ ((hV e (A i) (F:=λx'=>B (f x) (f x')) hx hi
  (hf.2 i (f x) x hi (hB.1 _)).hasFDerivAt ((he.2 x hx).2 i hi).2.hasFDerivAt).unique
  (h5.congr_of_eventuallyEq ?_)) v;filter_upwards[e.open_target.mem_nhds (e.map_source hx)] with q Kz;have h8:=(he.2 _ (e.map_target Kz)).1;rw[e.right_inv Kz] at h8;rw[Function.comp_apply,h8.2,(B s₀).left_inv h8.1]
variable {ι:Type} {e:ι→ Ai X (Af 2× ℂ)} {s:S} {y:Af 2}
noncomputable def tr (e:ι→ Ai X (Af 2× ℂ)) (a b:ι) (q:Af 2× ℂ):ℂ:=
 (e b ((e a).symm q)).2
noncomputable def pt (e:ι→ Ai X (Af 2× ℂ)) (y:Af 2) (a:ι) (w:ℂ):X:=
 (e a).symm (y,w)
noncomputable def tt (e:ι→ Ai X (Af 2× ℂ)) (y:Af 2) (a b:ι) (w:ℂ):ℂ:=
 tr e a b (y,w)
lemma Hc {a b:Ai X (Af 2× ℂ)} {x:X} (hA:∀ x,x∈(A x).source)
 (h1:Km A B f s₀ a x) (h2:Km A B f s₀ b x) (ha:x∈a.source) :
 Aa ℂ (λq=>b (a.symm q)) (a x):=
 (hV a (A x) ha (hA x) (h2.2 x (hA x)).1.hasFDerivAt (h1.2 x (hA x)).2.hasFDerivAt).differentiableAt
structure Fb (A:AZ 3 X) (B:AZ 2 S) (f:X→ S) (s₀:S) (r:ℝ)
 (e:ι→ Ai X (Af 2× ℂ)) (s:S) (y:Af 2):Prop where
 hA:∀ x,x∈(A x).source
 he:∀ a,H2 A B f s₀ r (e a)
 hs:s∈(B s₀).source
 hy:B s₀ s=y
 hr:y∈Ah (B s₀ s₀) r
namespace Fb
variable (H:Fb A B f s₀ r e s y) {a b c:ι} {w:ℂ}
include H
lemma mem (a:ι) (hw:‖w‖<4):(y,w)∈(e a).target∧pt e y a w∈(e a).source∧
 e a (pt e y a w)=(y,w)∧f (pt e y a w)=s:=by
 have h1:(y,w)∈(e a).target:=by rw[(H.he a).1];exact ⟨H.hr,by simpa using hw⟩
 have h4:=((H.he a).2 _ ((e a).map_target h1)).1;rw[(e a).right_inv h1] at h4;exact ⟨h1,(e a).map_target h1,(e a).right_inv h1,((B s₀).injOn H.hs h4.1 (H.hy.trans h4.2)).symm⟩
lemma eq {x:X} (hx:f x=s) (HO:x∈(e a).source) :
 ‖(e a x).2‖<4∧pt e y a (e a x).2=x:=by
 have h1:=(e a).map_source HO;rw[(H.he a).1] at h1;have h2:(y,(e a x).2)=e a x:=D3 (by rw[((H.he a).2 x HO).1.2,hx,H.hy]) rfl;exact ⟨by simpa using h1.2,by rw[pt,h2,(e a).left_inv HO]⟩
lemma near (hw:‖w‖<4) (hb:pt e y a w∈(e b).source) :
 ∀ᶠ w' in 𝓝 w,‖w'‖<4∧pt e y a w'∈(e b).source:=
 CU ((BL B4 Ap).mem_nhds hw)
  ((((e a).continuousAt_symm (H.mem a hw).1).comp (f:=λw':ℂ=>(y,w')) (by fun_prop)).eventually_mem
   ((e b).open_source.mem_nhds hb))
lemma tp (hw:‖w‖<4) (hb:pt e y a w∈(e b).source) :
 ‖tt e y a b w‖<4∧pt e y b (tt e y a b w)=pt e y a w:=H.eq (H.mem a hw).2.2.2 hb
lemma der (hw:‖w‖<4) (hb:pt e y a w∈(e b).source) :
 AT (tt e y a b) (fderiv ℂ (tr e a b) (y,w) (0,1)) w:=by
 have h:=H.mem a hw;have h1:=Hc H.hA ((H.he a).2 _ h.2.1) ((H.he b).2 _ hb) h.2.1;rw[h.2.2.1] at h1;exact h1.snd.hasFDerivAt.comp_hasDerivAt w ((DY w y).prodMk (Cr w))
lemma chain (hw:‖w‖<4) (hb:pt e y a w∈(e b).source) (hc:pt e y a w∈(e c).source) :
 tt e y b c (tt e y a b w)=tt e y a c w∧
 deriv (tt e y a c) w=deriv (tt e y b c) (tt e y a b w)*deriv (tt e y a b) w:=by
 have key:∀ w',‖w'‖<4∧pt e y a w'∈(e b).source→
  tt e y a c w'=tt e y b c (tt e y a b w'):=λw' h=>by
  show (e c (pt e y a w')).2=(e c (pt e y b (tt e y a b w'))).2;rw[(H.tp h.1 h.2).2]
 obtain ⟨h4,h5⟩:=H.tp hw hb;have h6:=H.der h4 (b:=c) (by rw[h5];exact hc);have h7:=H.der hw hb;rw[h6.deriv,h7.deriv,← (h6.comp w h7).deriv];exact ⟨(key w ⟨hw,hb⟩).symm,Lo ((H.near hw hb).mono key)⟩
lemma ne (hw:‖w‖<4) (hb:pt e y a w∈(e b).source):deriv (tt e y a b) w≠0:=by
 have ha:=(H.mem a hw).2.1;have h1:tt e y a a =ᶠ[𝓝 w] id:=(H.near hw ha).mono λw' h=>by
  show (e a (pt e y a w')).2=w';rw[(H.mem a h.1).2.2.1]
 have h2:=(H.chain hw hb ha).2;rw[h1.deriv_eq,deriv_id] at h2;exact CG (h2 ▸ Br)
lemma chart (Ke:BX {x:X //f x=s}) (a:ι) :
 ∃ c:Ai {x:X //f x=s} ℂ,c.target=Ah 0 4∧
  (∀ x,x∈c.source↔x.1∈(e a).source)∧(∀ x,c x=(e a x.1).2)∧
  ∀ w,‖w‖<4->(c.symm w).1=pt e y a w:=by
 classical
 let inv:ℂ->{x:X //f x=s}:=λw=>
  if hw:‖w‖<4 then ⟨pt e y a w,(H.mem a hw).2.2.2⟩ else Ke.some;have He:∀ w,‖w‖<4->(inv w).1=pt e y a w:=λw hw=>by simp only[inv,NF hw]
 have hb:∀ w∈Ah (0:ℂ) 4,‖w‖<4:=λw=>A1.mp;exact ⟨{
  toFun:=λx=>(e a x.1).2
  invFun:=inv
  source:=GG ⁻¹' (e a).source
  target:=Ah 0 4
  map_source':=λx hx=>A1.mpr (H.eq x.2 hx).1
  map_target':=λw hw=>by
   rw[Bb,He w (hb w hw)];exact (H.mem a (hb w hw)).2.1
  left_inv':=λx hx=>CT ((He _ (H.eq x.2 hx).1).trans (H.eq x.2 hx).2)
  right_inv':=λw hw=>by
   show (e a (inv w).1).2=w;rw[He w (hb w hw),(H.mem a (hb w hw)).2.2.1]
  open_source:=(e a).open_source.preimage C6
  open_target:=Ag
  continuousOn_toFun:=Be.comp_continuousOn
   ((e a).continuousOn.comp C6.continuousOn λx hx=>hx)
  continuousOn_invFun:=(Topology.IsInducing.subtypeVal (t:={x | f x=s})).continuousOn_iff.mpr
   (((e a).continuousOn_symm.comp (f:=λw:ℂ=>(y,w)) (by fun_prop)
    λw hw=>(H.mem a (hb w hw)).1).congr λw hw=>He w (hb w hw)) },
  rfl,λx=>Iff.rfl,λx=>rfl,He⟩
variable [A9 X] [AN S] (hf:A0 f)
 (hE:BX ({x:X //f x=s} ≃ₜ (EH× EH)))
include hf hE
omit H in
lemma Kc:A9 {x:X //f x=s}∧A3 {x:X //f x=s}:=
 ⟨isCompact_iff_compactSpace.mp (EA.preimage hf).isCompact,
  hE.some.symm.surjective.connectedSpace hE.some.symm.continuous⟩
lemma forms [AN X] (hZ
 :∀ x,f x=s->∃ a,x∈(e a).source) :
  ∃ g:ι->ℂ->ℂ,(∀ a,Ac ℂ (g a) (Ah 0 4))∧(∀ a w,‖w‖<4→ g a w≠0)∧
   ∀ a b w,‖w‖<4→ pt e y a w∈(e b).source→
    g a w=g b (tt e y a b w)*deriv (tt e y a b) w:=by
  obtain ⟨_,_⟩:=Kc hf hE;choose c KW Hz hcv Hx using H.chart inferInstance;choose α hα using λx:{x:X //f x=s}=>hZ x.1 x.2;let C:=λx=>c (α x);have Ky:∀ i j x,x∈(C i).source->(λz=>C j ((C i).symm z)) =ᶠ[𝓝 (C i x)] tt e y (α i) (α j):=by
   intro i j x hi;filter_upwards[(C i).open_target.mem_nhds ((C i).map_source hi)] with z hz;show c (α j) ((c (α i)).symm z)=_;rw[hcv,Hx _ z (by simpa[C,KW] using hz)];rfl
  have hC:zT C:=by
   refine ⟨λx=>(Hz _ x).mpr (hα x),λi j x hi hj=>?_⟩;have h1:=H.eq x.2 ((Hz _ x).mp hi);refine FE ?_ (Ky i j x hi);show Aa ℂ _ (c _ x);rw[hcv];exact (H.der h1.1 (by rw[h1.2];exact (Hz _ x).mp hj)).differentiableAt
  obtain ⟨th,KN,Kv⟩:=zE C hC hE;let q:ι->ℂ->{x:X //f x=s}:=λa w=>(c a).symm w;let g:ι->ℂ->ℂ:=λa w=>th (q a w) (C (q a w) (q a w))*deriv (tt e y a (α (q a w))) w;have Hw:∀ a w,‖w‖<4→ pt e y a w∈(e (α (q a w))).source:=λa w hw=>by
   rw[← Hx a w hw];exact hα _
  have star:∀ a w,‖w‖<4->∀ x',pt e y a w∈(e (α x')).source→
   g a w=th x' (tt e y a (α x') w)*deriv (tt e y a (α x')) w:=by
   intro a w hw x' HT;have h0:∀ b,c b (q a w)=tt e y a b w:=λb=>by rw[hcv,Hx a w hw];rfl
   have h2:=KN.2 (q a w) x' (q a w) (hC.1 _) ((Hz _ _).mpr (by rw[Hx a w hw];exact HT));rw[(Ky _ _ _ (hC.1 _)).deriv_eq] at h2;show th _ (C _ _)*_=_;rw[h2];show th x' (c _ _)*deriv _ (c _ _)*_=_;rw[h0,h0,Bw,← (H.chain hw (Hw a w hw) HT).2]
  refine ⟨g,λa w₁ Ha=>?_,λa w hw=>B6 (Kv _ _ ((C _).map_source (hC.1 _)))
   (H.ne hw (Hw a w hw)),λa b w hw hb=>?_⟩
  ·have Hk:‖w₁‖<4:=by simpa using Ha
   have h1:=Hw a w₁ Hk;have HE:=H.near Hk h1;have hd:=HE.mono λw hw=>(H.der hw.1 hw.2).differentiableAt;refine (FE (L3
    (((KN.1 (q a w₁)).differentiableAt ((C _).open_target.mem_nhds ?_)).comp w₁ hd.self_of_nhds)
    (CM.mpr hd).deriv.differentiableAt)
    (HE.mono λw hw=>star a w hw.1 _ hw.2)).differentiableWithinAt;simpa[C,KW] using (H.tp Hk h1).1
  ·have h1:=Hw a w hw;obtain ⟨h2,h3⟩:=H.tp hw hb;have h5:=H.chain hw hb h1;rw[star a w hw _ h1,star b _ h2 _ (by rw[h3];exact h1),Bw,← h5.2,h5.1]
lemma unique (hZ:∀ x,f x=s->∃ a,x∈(e a).source∧‖(e a x).2‖≤2)
 {g:ι->ℂ->ℂ} (hg:∀ a,Ac ℂ (g a) (Ah 0 4)) (HR:∀ a w,‖w‖<4→ g a w≠0)
 (Q6:∀ a b w,‖w‖<4→ pt e y a w∈(e b).source→
  g a w=g b (tt e y a b w)*deriv (tt e y a b) w)
 (hW:ι) (h:ι->ℂ->ℂ) (hh:∀ a,Ac ℂ (h a) (Ah 0 3))
 (Q3:∀ a b w,‖w‖<3→ pt e y a w∈(e b).source→‖tt e y a b w‖≤2→
  h a w=h b (tt e y a b w)*deriv (tt e y a b) w)
 (Qd:h hW 0=0):∀ a w,‖w‖<3→ h a w=0:=by
 obtain ⟨_,_⟩:=Kc hf hE;choose β hβ K1 using λx:{x:X //f x=s}=>hZ x.1 x.2;have K2:∀ {w:ℂ},‖w‖<3→‖w‖<4:=λh=>h.trans (by norm_num);let u:ι->ℂ->ℂ:=λa w=>h a w/g a w;have hu:∀ a,Ac ℂ (u a) (Ah 0 3):=λa=>
  (hh a).div ((hg a).mono (Ar (by norm_num))) λw hw=>HR a w (K2 (by simpa using hw));let z:{x:X //f x=s}->{x:X //f x=s}->ℂ:=λx x'=>(e (β x) x'.1).2;let F:{x:X //f x=s}->ℂ:=λx=>u (β x) (z x x);have hF:∀ x a w,‖w‖<3→ x.1=pt e y a w→ F x=u a w:=by
  intro x a w hw hx;have h4:pt e y a w∈(e (β x)).source:=hx ▸ hβ x;have h3:tt e y a (β x) w=z x x:=by show (e _ (pt e y a w)).2=_;rw[← hx]
  have h6:=Q6 a _ w (K2 hw) h4;have h7:=HR a w (K2 hw);show _=h a w/g a w;rw[h6] at h7;rw[Q3 a _ w hw h4 (h3 ▸ K1 x),h6,mul_div_mul_right _ _ (CG h7),h3]
 have KX:∀ x,‖z x x‖<3:=λx=>(K1 x).trans_lt (by norm_num);have Ko:∀ x,Aj (z x) x:=λx=>
  (((e _).continuousAt (hβ x)).comp C6.continuousAt).snd;have Kl:∀ x,∀ᶠ x' in 𝓝 x,F x'=u (β x) (z x x'):=λx=>by
  filter_upwards[(Ko x).norm.eventually_lt_const (KX x),
   ((e (β x)).open_source.preimage C6).mem_nhds (hβ x)] with x' h4 h5;exact hF x' _ _ h4 (H.eq x'.2 h5).2.symm
 have K8:∀ a w,‖w‖<3->∃ x,F x=u a w:=λa w hw=>
  ⟨⟨_,(H.mem a (K2 hw)).2.2.2⟩,hF _ a w hw rfl⟩
 have hn:∀ x,Ah (0:ℂ) 3∈𝓝 (z x x):=λx=>Ag.mem_nhds (by simpa using KX x);have KK:A0 F:=BY.mpr λx=>
  (((hu _).continuousOn.continuousAt (hn x)).comp (f:=z x) (Ko x)).congr ((Kl x).mono λ_ h=>h.symm);obtain ⟨Ht,-,K9⟩:=DN.exists_isMaxOn Lx KK.norm.continuousOn;have K3:Av {x | F x=F Ht}:=C5.mpr λx hx=>by
  have h4:=Gs
   (C2 (hn x) λw hw=>(hu (β x)).differentiableAt (Ag.mem_nhds hw)) (by
    filter_upwards[hn x] with w hw;obtain ⟨x',HT⟩:=K8 (β x) w (by simpa using hw);show ‖u _ w‖≤‖F x‖;rw[← HT,show F x=F Ht from hx];exact K9 (Dn x'))
  filter_upwards[Kl x,(Ko x).eventually h4] with x' h5 h6;exact (h5.trans h6).trans hx
 have hconst:∀ x,F x=F Ht:=λx=>
  (G9 ⟨GF KK Ap,K3⟩ ⟨Ht,rfl⟩ ▸ Dn x :
   x∈{x | F x=F Ht})
 intro a w hw;obtain ⟨x,hx⟩:=K8 a w hw;obtain ⟨x',HT⟩:=K8 hW 0 (by simp);rw[hconst x,← hconst x',HT] at hx;simpa[u,Qd,HR a w (K2 hw)] using hx.symm
end Fb
end Geo
section Geometry
variable {X S:Type} [Ad X] [Ad S]
 [AN X] [A9 X] [A3 X] [AN S] [A9 S] [A3 S]
 {A:AZ 3 X} {B:AZ 2 S} {r t:ℕ} {Z:X→ Af (r+1)} {W:S→ Af (t+1)}
 {f:X→ S}
omit [A3 X] [A9 S] [A3 S] in
lemma H0 (hA:Cx A) (hB:Cx B) (hEll:C9 A B f) (hf:Hf A B f) {s₀:S}
 (hs₀:s₀∉zY A B f) :
 ∃ (ι:Type) (r:ℝ) (e:ι→ Ai X (Af 2× ℂ)) (k:ι→ Af 2× ℂ->ℂ),
  0< r∧(∀ a,H2 A B f s₀ r (e a))∧
  (∀ x,f x∈(B s₀).source→ B s₀ (f x)∈Ah (B s₀ s₀) r→
   f x∉zY A B f∧∃ a,x∈(e a).source∧‖(e a x).2‖<2)∧
  ∀ a,∀ q∈(e a).target,k a q≠0∧(‖q.2‖<3→ Aa ℂ (k a) q)∧
   ∀ b,(e a).symm q∈(e b).source→ k b (q.1,tr e a b q)=k a q*fderiv ℂ (tr e a b) q (0,1):=by
 obtain ⟨-,KS,-,-,Ks,-⟩:=hEll;obtain ⟨ι,_,r,e,hr,he,Kx,hZ⟩:=H1 hA hB hf hs₀;have hD:∀ x,f x∈(B s₀).source→ B s₀ (f x)∈Ah (B s₀ s₀) r→ f x∉zY A B f:=by
  rintro x' h1 h2 ⟨x,hx,KT⟩;rw[← hx] at h1 h2 KT;obtain ⟨a,ha,-⟩:=hZ x h1 h2;exact KT λv=>⟨_,(Hi hB hf (he a) ha (hA.1 x)
   (fderiv ℂ (λz=>B s₀ ((B (f x)).symm z)) (B (f x) (f x)) v,0)).trans
   (H9 (B (f x)) (B s₀) (hB.1 _) h1 (hB.2 _ _ _ h1 (hB.1 _)) (hB.2 _ _ _ (hB.1 _) h1) v)⟩
 obtain ⟨hI,H8⟩:=KS s₀;obtain ⟨hW,-⟩:=hZ hI (H8 ▸ hB.1 _) (H8 ▸ An hr);have hH:∀ y∈Ah (B s₀ s₀) r,Fb A B f s₀ r e ((B s₀).symm y) y:=λy hy=>
  ⟨hA.1,he,(B s₀).map_target (Kx hy),(B s₀).right_inv (Kx hy),hy⟩
 have Hz:∀ y∈Ah (B s₀ s₀) r,∀ x,f x=(B s₀).symm y→ f x∈(B s₀).source∧B s₀ (f x)∈Ah (B s₀ s₀) r:=
  λy hy x hx=>by rw[hx,(hH y hy).hy];exact ⟨(hH y hy).hs,hy⟩
 have Hq:∀ y∈Ah (B s₀ s₀) r,∀ x,f x=(B s₀).symm y->∃ a,x∈(e a).source∧‖(e a x).2‖≤2:=
  λy hy x hx=>(hZ x (Hz y hy x hx).1 (Hz y hy x hx).2).imp λa h=>⟨h.1,h.2.le⟩
 have hR:∀ y∈Ah (B s₀ s₀) r,BX ({x:X //f x=(B s₀).symm y} ≃ₜ (EH× EH)):=by
  intro y hy;obtain ⟨x,hx⟩:=KS ((B s₀).symm y);exact Ks _ (hx ▸ hD x (Hz y hy x hx).1 (Hz y hy x hx).2)
 have HV:∀ y∈Ah (B s₀ s₀) r,∃ g:ι->ℂ->ℂ,(∀ a,Ac ℂ (g a) (Ah 0 4))∧
  (∀ a w,‖w‖<4→ g a w≠0)∧(∀ a b w,‖w‖<4→ pt e y a w∈(e b).source→
   g a w=g b (tt e y a b w)*deriv (tt e y a b) w)∧g hW 0=1:=by
  intro y hy;obtain ⟨g,h1,h2,h3⟩:=(hH y hy).forms hf.1 (hR y hy) λx hx=>(Hq y hy x hx).imp λa h=>h.1;have h0:=h2 hW 0 (by simp);refine ⟨λa w=>g a w/g hW 0,λa=>(h1 a).div_const _,λa w hw=>C7 (h2 a w hw) h0,
   λa b w hw hb=>?_,Ff h0⟩;simp only[h3 a b w hw hb];ring
 choose! g KC Ki KE Qs using HV;have Hp:∀ y∈Ah (B s₀ s₀) r,∀ a b w,‖w‖<4->(e a).symm (y,w)∈(e b).source→
  g y a w=g y b (tr e a b (y,w))*fderiv ℂ (tr e a b) (y,w) (0,1):=λy hy a b w hw hb=>by
  rw[← ((hH y hy).der hw hb).deriv];exact KE y hy a b w hw hb
 have hm:∀ {a q},q∈(e a).target↔q.1∈Ah (B s₀ s₀) r∧‖q.2‖<4:=fun {a q}=>by
  rw[(he a).1,mem_prod,A1]
 refine ⟨ι,r,e,λa q=>(g q.1 a q.2)⁻¹,hr,he,λx h1 h2=>⟨hD x h1 h2,hZ x h1 h2⟩,λa q hq=>?_⟩;obtain ⟨y,w⟩:=q;obtain ⟨hy,hw⟩:=hm.mp hq;have H:=hH y hy;refine ⟨Lv (Ki y hy a w hw),λQ0=>?_,λb hb=>?_⟩
 ·have Hm:Ah y (r-Dm y (B s₀ s₀))⊆Ah (B s₀ s₀) r:=ball_subset_ball' (by linarith);refine (Hs hW y (r₀:=r-Dm y (B s₀ s₀)) (by linarith[Ci.mp hy])
   (λa b=>(e a).target∩(e a).symm ⁻¹' (e b).source) (tr e)
   (λa b=>(e a).isOpen_inter_preimage_symm (e b).open_source)
   (λa b q hq=>?_) (λa y w=>g y a w) (λa y hy=>KC y (Hm hy) a) (λy hy=>Qs y (Hm hy))
   (λa b y w hy hq hw=>Hp y (Hm hy) a b w hw hq.2) (λa b=>?_) (λa w hw=>?_)
   (λh h1 h2 h3=>?_) a w Q0).inv (Ki y hy a w hw)
  ·have h1:=(e a).map_target hq.1;have h2:=Hc hA.1 ((he a).2 _ h1) ((he b).2 _ hq.2) h1;rw[(e a).right_inv hq.1] at h2;exact h2.snd.differentiableWithinAt
  ·have hc:∀ (a:ι) (ρ:ℝ),ρ<4→ AO (pt e y a) (Al 0 ρ):=λa ρ hρ=>
    (e a).continuousOn_symm.comp (f:=λw:ℂ=>(y,w)) (by fun_prop) λw hw=>
     hm.mpr ⟨hy,(BB.mp hw).trans_lt hρ⟩;convert (isCompact_closedBall (0:ℂ) 3).of_isClosed_subset ((hc a 3 (by norm_num)).preimage_isClosed_of_isClosed
    EW ((isCompact_closedBall _ _).image_of_continuousOn (hc b 2 (by norm_num))).isClosed)
    AY using 1;ext w;rw[mem_inter_iff,BB];refine and_congr_right λhw=>⟨λh=>⟨tt e y a b w,BB.mpr h.2,
    (H.tp (hw.trans_lt (by norm_num)) h.1.2).2⟩,?_⟩
   rintro ⟨w',Qt,Qo⟩;have Qi:=BB.mp Qt;obtain ⟨-,h3,h4,-⟩:=H.mem b (Qi.trans_lt (by norm_num));rw[Qo] at h3 h4;refine ⟨⟨hm.mpr ⟨hy,hw.trans_lt (by norm_num)⟩,h3⟩,?_⟩;show ‖(e b (pt e y a w)).2‖≤2;rwa [h4]
  ·have h1:=H.mem a (hw.trans (by norm_num));exact (Hq y hy _ h1.2.2.2).imp λb hb=>⟨⟨h1.1,hb.1⟩,hb.2⟩
  ·refine H.unique hf.1 (hR y hy) (Hq y hy) (KC y hy) (Ki y hy) (KE y hy) hW h h1 (λa b w hw hb h4=>?_) h3;have KI:=hw.trans (show (3:ℝ)<4 by norm_num);rw[(H.der KI hb).deriv];exact h2 a b w hw ⟨hm.mpr ⟨hy,KI⟩,hb⟩ h4
 ·have h1:=Ki y hy a w hw;simp only;rw[Hp y hy a b w hw hb] at h1 ⊢;have:=Et h1;have:=CG h1;field_simp
theorem zF (hPA:Ae A Z) (hPB:Ae B W)
 (hEll:C9 A B f) {s₀:S} (hs₀:s₀∉zY A B f) :
 ∃ V:Set S,Av V∧s₀∈V∧V⊆(zY A B f)ᶜ∧∃ v:X→ Af 3→ Af 3,
  (∀ i x,x∈(A i).source→ f x∈V→ Aa ℂ (v i) (A i x))∧
  (∀ i j x,x∈(A i).source→ x∈(A j).source→ f x∈V→
   v j (A j x)=fderiv ℂ (λz=>A j ((A i).symm z)) (A i x) (v i (A i x)))∧
  (∀ i x,x∈(A i).source→ f x∈V→ v i (A i x)≠0∧
   fderiv ℂ (λz=>B (f x) (f ((A i).symm z))) (A i x) (v i (A i x))=0):=by
 have hA:Cx A:=⟨hPA.1,hPA.2.1⟩
 have hB:Cx B:=⟨hPB.1,hPB.2.1⟩
 have hf:Hf A B f:=⟨hEll.1,hEll.2.2.1⟩
 obtain ⟨ι,r,e,k,hr,he,hZ,hk⟩:=H0 hA hB hEll hf hs₀;obtain ⟨hI,H8⟩:=hEll.2.1 s₀;have:BX ι:=⟨(hZ hI (H8 ▸ hB.1 _) (H8 ▸ An hr)).2.choose⟩
 let V:Set S:=(B s₀).source∩B s₀ ⁻¹' Ah (B s₀ s₀) r;let co:X→ι→ Prop:=λx a=>x∈(e a).source∧‖(e a x).2‖<2;have Q2:∀ x,f x∈V->∃ a,co x a:=λx hx=>(hZ x hx.1 hx.2).2;choose! c hc using Q2;let vv:X→ι→ Af 2× ℂ→ Af 3:=λi a q=>fderiv ℂ (λq=>A i ((e a).symm q)) q (0,k a q);let v:X→ Af 3→ Af 3:=λi z=>vv i (c ((A i).symm z)) (e (c ((A i).symm z)) ((A i).symm z));have Kj:∀ {i x a},x∈(A i).source→ f x∈V→ x∈(e a).source→ v i (A i x)=vv i a (e a x):=by
  intro i x a hi hx ha;simp only[v,(A i).left_inv hi];generalize hb':c x=b;have hb:x∈(e b).source:=hb' ▸ (hc x hx).1;have Kw:=(e a).map_source ha;have HO:=(e a).left_inv ha;have h0:=Hc hA.1 ((he a).2 x ha) ((he b).2 x hb) ha;have h8:=(MQ.prodMk h0.snd.hasFDerivAt).congr_of_eventuallyEq
   (f₁:=λq=>e b ((e a).symm q)) (by
    filter_upwards[((e a).isOpen_inter_preimage_symm (e b).open_source).mem_nhds
     ⟨Kw,by rwa [Bb,HO]⟩] with q hq;have h7:=((he a).2 _ ((e a).map_target hq.1)).1;rw[(e a).right_inv hq.1] at h7;exact D3 (by rw[((he b).2 _ hq.2).1.2,h7.2]) rfl)
  have h9:=(hk a _ Kw).2.2 b (by rwa [HO]);rw[show ((e a x).1,tr e a b (e a x))=e b x from
   D3 (by rw[((he a).2 x ha).1.2,((he b).2 x hb).1.2]) (by rw[tr,HO])] at h9;simp only[vv];rw[(hV (e a) (e b) (F:=A i) ha hb (((he b).2 x hb).2 i hi).2.hasFDerivAt h8).fderiv,h9];refine A4 _ (D3 rfl ?_);show _=fderiv ℂ (tr e a b) (e a x) (0,k a (e a x));rw[show ((0:Af 2),k a (e a x))=k a (e a x)•((0:Af 2),(1:ℂ)) by simp,BW,AH]
 refine ⟨V,(B s₀).isOpen_inter_preimage Ag,⟨hB.1 s₀,An hr⟩,?_,v,?_,?_,?_⟩
 ·intro s hs;obtain ⟨x,rfl⟩:=hEll.2.1 s;exact (hZ x hs.1 hs.2).1
 ·intro i x hi hx;obtain ⟨ha,h2⟩:=hc x hx;set a:=c x;have hO:=(e a).isOpen_inter_preimage_symm (A i).open_source;have hq:=(e a).map_source ha;have h1:Ac ℂ (λq=>A i ((e a).symm q)) _:=λq (hq:q∈_∩_)=>by
   have:=(((he a).2 _ ((e a).map_target hq.1)).2 i hq.2).2;rw[(e a).right_inv hq.1] at this;exact this.differentiableWithinAt
  have h3:Aa ℂ (vv i a) (e a x):=
   ((hX hO h1).differentiableAt (hO.mem_nhds ⟨hq,by rwa [Bb,(e a).left_inv ha]⟩)).clm_apply
    ((Ak _).prodMk ((hk a _ hq).2.1 (h2.trans (by norm_num))));refine (H5 (A i) (u:=e a) hi h3.hasFDerivAt
   (((he a).2 x ha).2 i hi).1.hasFDerivAt).differentiableAt.congr_of_eventuallyEq ?_;have KL:=(A i).map_source hi;filter_upwards[((A i).continuousAt_symm KL).eventually_mem (((e a).open_source.inter
   (((B s₀).isOpen_inter_preimage Ag).preimage hf.1)).mem_nhds (by
    rw[(A i).left_inv hi];exact ⟨ha,hx⟩)),(A i).open_target.mem_nhds KL] with z hz KQ
  have h5:=Kj ((A i).map_target KQ) hz.2 hz.1;rwa [(A i).right_inv KQ] at h5
 ·intro i j x hi hj hx;have ha:=(hc x hx).1;rw[Kj hi hx ha,Kj hj hx ha];simp only[vv];rw[(hV (e _) (A i) (F:=A j) ha hi (hA.2 i j x hi hj).hasFDerivAt
   (((he _).2 x ha).2 i hi).2.hasFDerivAt).fderiv];rfl
 ·intro i x hi hx;have ha:=(hc x hx).1;rw[Kj hi hx ha];refine ⟨λh0=>(hk _ _ ((e _).map_source ha)).1 ?_,(Hi hB hf (he _) ha hi _).trans (F4 _)⟩;have h6:=H9 (e _) (A i) ha hi (((he _).2 x ha).2 i hi).1 (((he _).2 x ha).2 i hi).2 (0,k (c x) (e (c x) x));exact A4 F9 (h6.symm.trans ((A4 (fderiv ℂ (λz=>e (c x) ((A i).symm z)) (A i x)) h0).trans (F4 _)))
end Geometry
end MD
end
export MD (zF)
section
open Set Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate
namespace ME
section ModuleE
open ContinuousLinearMap (fst snd inl inr proj)
lemma HR {E:Type} [Am E] [A6 ℂ E] [CN E]
 {U:Set (Af 3)} {f:Af 3→ E} {z:Af 3} (hU:Av U)
 (hf:Ac ℂ f U) (hz:z∈U):Bf ℂ ∞ f z:=
 (zA hU hf).contDiffAt (hU.mem_nhds hz)
lemma H7 {L:Af 3→L[ℂ] Af 2} (hL:Function.Surjective L) {u z:Af 3}
 (hu:L u=0) {l:Af 3→L[ℂ] ℂ} (hl:l u≠0) {T:Af 3→ Af 2× ℂ}
 (hT:Bf ℂ ∞ T z) (h:AF T (L.prod l) z) :
 ∃ Θ:Ai (Af 3) (Af 2× ℂ),⇑Θ=T∧z∈Θ.source∧
  Bf ℂ ∞ Θ.symm (T z):=by
 have hs:Function.Surjective (L.prod l):=λ⟨a,b⟩=>by
  obtain ⟨w,rfl⟩:=hL a;exact ⟨w+((b-l w)/l u)•u,by simp[hu,hl]⟩
 have hi:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
  (f:=(L.prod l:Af 3→ₗ[ℂ] Af 2× ℂ)) (by simp)).2 hs;rw[← ContinuousLinearEquiv.coe_ofBijective (L.prod l) (FB.2 hi)
  (Lb.2 hs)] at h;exact ⟨hT.toOpenPartialHomeomorph T h (by simp),rfl,
  hT.mem_toOpenPartialHomeomorph_source h (by simp),hT.to_localInverse h (by simp)⟩
set_option maxHeartbeats 1000000 in
lemma hv {q:Af 2× ℂ->ℂ} {a:Af 2× ℂ} (hq:Bf ℂ 1 q a) :
 ∃ Q:Af 2× ℂ->ℂ,Q a=0∧
  ∀ᶠ p in 𝓝 a,Aa ℂ Q p∧fderiv ℂ Q p (0,1)=q p:=by
 obtain ⟨r,hr,h⟩:=BV.eventually_iff.1 (hq.eventually (by simp));let G (t:ℝ):Af 2× ℂ→L[ℂ] Af 2× ℂ:=
  (inl ℂ _ _).comp (fst ℂ _ _)+(t:ℂ)•(inr ℂ _ _).comp (snd ℂ _ _);let g (x:(Af 2× ℂ)× ℝ):Af 2× ℂ:=G x.2 x.1+(0,(1-x.2)*a.2)
 have hG:A0 G:=by fun_prop
 have Ke:A0 g:=by fun_prop
 have hm:Nh g (Al a r×ˢ Icc 0 1) (Al a r):=by
  rintro ⟨p,t⟩ ⟨hp,ht⟩;rw[← closedBall_prod_same] at hp ⊢;have h1:=(Mq a.2 r).add_smul_sub_mem (Cl hr.le) hp.2 ht;have h2:g (p,t)=(p.1,a.2+t•(p.2-a.2)):=by
   refine D3 (by simp[g,G]) ?_;simp[g,G];ring
  rw[h2];exact ⟨hp.1,h1⟩
 have c1:AO (λx=>q (g x)) (Al a r×ˢ Icc 0 1):=
  Mx (g:=q) (λp hp=>(h hp).continuousAt.continuousWithinAt) Ke.continuousOn hm;have c2:AO (λx=>fderiv ℂ q (g x)) (Al a r×ˢ Icc 0 1):=
  Mx (g:=fderiv ℂ q)
   (λp hp=>((h hp).continuousAt_fderiv (by simp)).continuousWithinAt) Ke.continuousOn hm;let D (p:Af 2× ℂ) (t:ℝ):Af 2× ℂ→L[ℂ] ℂ:=
  (p.2-a.2)•(fderiv ℂ q (g (p,t))).comp (G t)+q (g (p,t))•snd ℂ _ _;have c3:AO (λx:(Af 2× ℂ)× ℝ=>D x.1 x.2) (Al a r×ˢ Icc 0 1):=by
  have c4:=c2.clm_comp (hG.comp Be).continuousOn;exact ((BF.snd.sub Ap).continuousOn.smul c4).add
   (c1.smul Ck)
 obtain ⟨C,hC⟩:=((isCompact_closedBall a r).prod C0).exists_bound_of_continuousOn c3;have hs {F:Type} [Am F] {k:(Af 2× ℂ)× ℝ→ F} {p} (hp:p∈Ah a r)
  (hk:AO k (Al a r×ˢ Icc 0 1)) :
  AO (λt=>k (p,t)) (uIcc 0 1):=
  hk.comp (by fun_prop) λt ht=>⟨At hp,by simpa using ht⟩
 have hd:∀ p∈Al a r,∀ t∈Icc (0:ℝ) 1,AF q (fderiv ℂ q (g (p,t))) (g (p,t)):=
  λp hp t ht=>((h (hm ⟨hp,ht⟩)).differentiableAt (by simp)).hasFDerivAt;have hF:=(BF.snd.sub (Ap (y:=a.2))).continuousOn.mul c1;have hI:uIoc (0:ℝ) 1⊆Icc 0 1:=by rw[uIoc_of_le F3];exact Ioc_subset_Icc_self
 have Hj:∀ p∈Ah a r,AF (λp=>∫ t in (0:ℝ)..1,(p.2-a.2)*q (g (p,t)))
  (∫ t in (0:ℝ)..1,D p t) p:=λp hp=>by
  refine DJ (F':=D)
   (bound:=λ_=>C) (Ag.mem_nhds hp) ?_ (hs hp hF).intervalIntegrable
   (((hs hp c3).mono Fw).aestronglyMeasurable LC)
   (.of_forall λt ht x hx=>hC (x,t) ⟨At hx,hI ht⟩)
   I6 (.of_forall λt ht x hx=>?_)
  ·filter_upwards[Ag.mem_nhds hp] with x hx;exact ((hs hx hF).mono Fw).aestronglyMeasurable LC
  ·exact ((snd ℂ _ _).hasFDerivAt.sub_const a.2).mul (Dz (g:=q) x
    (hd x (At hx) t (hI ht)) ((G t).hasFDerivAt.add_const _))
 refine ⟨λp=>∫ t in (0:ℝ)..1,(p.2-a.2)*q (g (p,t)),by simp,?_⟩;filter_upwards[Aw a hr] with p hp;have hi:=hs hp c3;refine ⟨(Hj p hp).differentiableAt,?_⟩;rw[(Hj p hp).fderiv,ContinuousLinearMap.intervalIntegral_apply hi.intervalIntegrable,
  ET (f:=λt:ℝ=>(t:ℂ)*q (g (p,t)))
   (λt ht=>?_) (hi.clm_apply Ck).intervalIntegrable]
 ·simp[g,G]
 ·have e0:AT (λt:ℝ=>(t:ℂ)) 1 t:=Cg.hasDerivAt;have e1:AT (λt=>g (p,t)) (0,p.2-a.2) t:=by
   have:=(DY t p.1).prodMk ((e0.mul_const (p.2-a.2)).const_add a.2);rw[CD] at this;refine this.congr_of_eventuallyEq (.of_forall λt=>D3 (by simp[g,G]) ?_);simp[g,G];ring
  refine (e0.mul (((hd p (At hp) t (by simpa using ht)).restrictScalars ℝ).comp_hasDerivAt
   t e1)).congr_deriv ?_;have e2:((0:Af 2),p.2-a.2)=(p.2-a.2)•(0,1):=by simp
  have e3:G t (0,1)=(t:ℂ)•(0,1):=by simp[G]
  simp only[D,G0,Fu,Cn,e2,e3,BW,
   F0,AH,ContinuousLinearMap.coe_snd',Function.comp];ring
set_option maxHeartbeats 1000000 in
lemma H4 {D:Set (Af 3)} (hD:Av D) {g:Af 3→ Af 2}
 {u:Af 3→ Af 3} (hg:Ac ℂ g D) (hu:Ac ℂ u D)
 {a:Af 3} (ha:a∈D) (hs:Function.Surjective (fderiv ℂ g a)) (Ki:u a≠0)
 (Hz:∀ z∈D,fderiv ℂ g z (u z)=0) :
 ∃ Θ:Ai (Af 3) (Af 2× ℂ),a∈Θ.source∧Θ.source⊆D∧
  (∀ z,(Θ z).1=g z)∧(Θ a).2=0∧
  (∀ z∈Θ.source,Aa ℂ Θ z∧fderiv ℂ Θ z (u z)=(0,1))∧
  ∀ p∈Θ.target,Aa ℂ Θ.symm p:=by
 have hd z (hz:z∈D):=(hg.differentiableAt (hD.mem_nhds hz)).hasFDerivAt;obtain ⟨k,hk⟩:=Function.ne_iff.1 Ki;let ℓ:Af 3→L[ℂ] ℂ:=proj k;have hc:=(HR hD hg ha).prodMk ℓ.contDiff.contDiffAt;obtain ⟨Θ,e,h1,hK⟩:=H7 hs (Hz a ha) (l:=ℓ) hk hc ((hd a ha).prodMk ℓ.hasFDerivAt);have K0:Θ.symm (g a,ℓ a)=a:=by simpa[e] using Θ.left_inv h1
 have uc:=HR hD hu ha;obtain ⟨Q,Kt,hQ⟩:=hv ((ContDiffAt.inv (Nx.1 (GV
  (g:=u) _ (by rw[K0];exact uc) hK) k) (by rw[Function.comp,K0];exact hk)).of_le (by simp));obtain ⟨E,hE,Kb,HS⟩:=AP.1 ((hD.eventually_mem ha).and
  ((Θ.open_source.eventually_mem h1).and
   ((((DZ k).continuousAt.comp uc.continuousAt).eventually_ne hk).and
    (hc.continuousAt.eventually hQ))));let Z:Af 3->ℂ:=λz=>Q (g z,ℓ z);have hZ:∀ z∈E,Aa ℂ Z z∧fderiv ℂ Z z (u z)=1:=by
  intro z hz;obtain ⟨h1,h2,h3,h4,h5⟩:=hE z hz;have h6:AF Z _ z:=h4.hasFDerivAt.comp z ((hd z h1).prodMk ℓ.hasFDerivAt);refine ⟨h6.differentiableAt,?_⟩;have h7:((fderiv ℂ g z).prod ℓ) (u z)=u z k•((0:Af 2),(1:ℂ)):=
   D3 (by simp[Hz z h1]) (by simp[ℓ]);have h8:=Θ.left_inv h2;rw[e] at h8;rw[h6.fderiv,Cn,h7,BW,h5];show u z k*(u (Θ.symm (g z,ℓ z)) k)⁻¹=1;rw[h8];exact Ml h3
 have hT z (hz:z∈E):=(hd z (hE z hz).1).prodMk (hZ z hz).1.hasFDerivAt;obtain ⟨Ξ,e',h2,Kw⟩:=H7 hs (Hz a ha) (by rw[(hZ a HS).2];exact Br)
  ((HR hD hg ha).prodMk (HR Kb (λz hz=>(hZ z hz).1.differentiableWithinAt) HS)) (hT a HS);obtain ⟨P,hP,Ku,Kv⟩:=AP.1
  ((Kw.of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp));refine ⟨Ξ.restrOpen (E∩(Ξ.source∩Ξ ⁻¹' P)) (Kb.inter (Ξ.isOpen_inter_preimage Ku)),
  ⟨h2,HS,h2,by rw[Bb,e'];exact Kv⟩,λz hz=>(hE z hz.2.1).1,λz=>?_,?_,λz hz=>?_,
  λp hp=>(hP p ?_).differentiableAt (by simp)⟩
 ·exact A4 EE (Fg e' z)
 ·exact (A4 F9 (Fg e' a)).trans Kt
 ·show Aa ℂ Ξ z∧fderiv ℂ Ξ z (u z)=_;have h:=hT z hz.2.1;rw[e',h.fderiv];exact ⟨h.differentiableAt,D3 (Hz z (hE z hz.2.1).1) (hZ z hz.2.1).2⟩
 ·have h:Ξ (Ξ.symm p)∈P:=(OpenPartialHomeomorph.map_target _ hp).2.2.2;rwa [Ξ.right_inv hp.1] at h
def h9 {n:ℕ} {M:Type} [Ad M] (A:AZ n M) {E:Type}
 [Am E] [A6 ℂ E] (G:E→ M) (q:E):Prop:=
 Aj G q∧∀ i,G q∈(A i).source→ Aa ℂ (λe=>A i (G e)) q
def hJ {n:ℕ} {M:Type} [Ad M] (A:AZ n M):Prop:=
 (∀ x,x∈(A x).source)∧∀ i j x,x∈(A i).source→ x∈(A j).source→
  Aa ℂ (λz=>A j ((A i).symm z)) (A i x)
section h9
variable {n:ℕ} {M:Type} [Ad M] {A:AZ n M} {E F:Type}
 [Am E] [A6 ℂ E] [Am F] [A6 ℂ F]
 {G:E→ M} {q:E}
lemma HF {φ:M→ F} {i:M} (hc:Aj G q) (hi:G q∈(A i).source)
 (hd:Aa ℂ (λe=>A i (G e)) q)
 (h:Aa ℂ (λz=>φ ((A i).symm z)) (A i (G q))) :
 Aa ℂ (λe=>φ (G e)) q:=
 (h.comp (f:=λe=>A i (G e)) q hd).congr_of_eventuallyEq (by
  filter_upwards[hc.eventually ((A i).open_source.mem_nhds hi)] with e he using
   A4 φ ((A i).left_inv he).symm)
lemma h9.of_chart (hA:hJ A) (hc:Aj G q) {j:M}
 (hj:G q∈(A j).source) (hd:Aa ℂ (λe=>A j (G e)) q):h9 A G q:=
 ⟨hc,λi hi=>HF hc hj hd (hA.2 j i _ hj hi)⟩
lemma h9.congr {G':E→ M} (h:h9 A G q) (he:G' =ᶠ[𝓝 q] G):h9 A G' q:=
 ⟨h.1.congr he.symm,λi hi=>(h.2 i (he.eq_of_nhds ▸ hi)).congr_of_eventuallyEq
  (he.mono λe Kg=>by simp only[Kg])⟩
lemma ho (hA:hJ A) {i x:M} (hx:x∈(A i).source) :
 h9 A (A i).symm (A i x):=by
 have ht:=(A i).map_source hx;refine .of_chart hA ((A i).continuousAt_symm ht) (j:=i) (by simpa[hx])
  (CO.congr_of_eventuallyEq ?_);filter_upwards[(A i).open_target.mem_nhds ht] with z hz using (A i).right_inv hz
lemma h9.comp_diff {G:F→ M} {h:E→ F} (hG:h9 A G (h q))
 (hh:Aa ℂ h q):h9 A (λe=>G (h e)) q:=
 ⟨hG.1.comp hh.continuousAt,λi hi=>(hG.2 i hi).comp q hh⟩
end h9
variable {X S:Type} [Ad X] [Ad S] {A:AZ 3 X} {B:AZ 2 S}
 {f:X→ S} {v:X→ Af 3→ Af 3}
def FOK (A:AZ 3 X) (B:AZ 2 S) (f:X→ S):Prop:=
 hJ A∧hJ B∧A0 f∧∀ i j x,x∈(A i).source→ f x∈(B j).source→
  Aa ℂ (λz=>B j (f ((A i).symm z))) (A i x)
lemma FOK.h (hf:FOK A B f) {E:Type} [Am E] [A6 ℂ E] {G:E→ X}
 {q:E} (h:h9 A G q):h9 B (λe=>f (G e)) q:=
 .of_chart hf.2.1 (hf.2.2.1.continuousAt.comp h.1) (hf.2.1.1 _) (HF (φ:=λx=>B _ (f x)) h.1
  (hf.1.1 _) (h.2 _ (hf.1.1 _)) (hf.2.2.2 _ _ _ (hf.1.1 _) (hf.2.1.1 _)))
variable (A f v) in
def VC (s:S) (c:ℂ→ X) (U:Set ℂ):Prop:=
 AO c U∧∀ t∈U,f (c t)=s∧∀ i,c t∈(A i).source→
  AT (λt'=>A i (c t')) (v i (A i (c t))) t
variable (A B f v) in
structure Box (N:Set X) (O:Set S) (δ:ℝ) (ζ:X->ℂ) (Ψ:S->ℂ→ X):Prop where
 oN:Av N
 oO:Av O
 pos:0<δ
 psi:∀ s∈O,∀ t∈Ah (0:ℂ) δ,Ψ s t∈N∧f (Ψ s t)=s∧ζ (Ψ s t)=t
 inv:∀ x∈N,f x∈O∧ζ x∈Ah (0:ℂ) δ∧Ψ (f x) (ζ x)=x
 cont:∀ x∈N,Aj ζ x
 holz:∀ (E:Type) [Am E] [A6 ℂ E] (G:E→ X) (q:E),
  h9 A G q→ G q∈N→ Aa ℂ (λe=>ζ (G e)) q
 holp:∀ (E:Type) [Am E] [A6 ℂ E] (g:E→ S) (T:E->ℂ) (q:E),
  h9 B g q→ Aa ℂ T q→ g q∈O→ T q∈Ah (0:ℂ) δ→
  h9 A (λe=>Ψ (g e) (T e)) q
 curve:∀ s∈O,VC A f v s (Ψ s) (Ah (0:ℂ) δ)
 deriv:∀ s c U t,VC A f v s c U→ t∈U→ c t∈N→ AT (λt'=>ζ (c t')) 1 t
variable (A B f v) in
def HB (V:Set S):Prop:=∀ x,f x∈V->∃ N O δ ζ Ψ,Box A B f v N O δ ζ Ψ∧x∈N∧ζ x=0
lemma H2 (hf:FOK A B f) {V:Set S} (hV:Av V)
 (HX:∀ i x,x∈(A i).source→ f x∈V→ Aa ℂ (v i) (A i x))
 (HT:∀ i j x,x∈(A i).source→ x∈(A j).source→ f x∈V→
  v j (A j x)=fderiv ℂ (λz=>A j ((A i).symm z)) (A i x) (v i (A i x)))
 (HM:∀ i x,x∈(A i).source→ f x∈V→ v i (A i x)≠0∧
  fderiv ℂ (λz=>B (f x) (f ((A i).symm z))) (A i x) (v i (A i x))=0)
 (hs:∀ x,f x∈V→
  Function.Surjective (fderiv ℂ (λz=>B (f x) (f ((A x).symm z))) (A x x))) :
 HB A B f v V:=by
 intro a ha;obtain ⟨hA,hB,HQ,HN⟩:=id hf;let α:=A a;let β:=B (f a);have a1:a∈α.source:=hA.1 a;have a0:α.symm (α a)=a:=α.left_inv a1;let D:Set (Af 3):=α.target∩α.symm ⁻¹' (f ⁻¹' (β.source∩V));have hD:Av D:=α.isOpen_inter_preimage_symm ((β.open_source.inter hV).preimage HQ);let g:Af 3→ Af 2:=λz=>β (f (α.symm z));have Hg:∀ z∈D,α.symm z∈α.source∧α (α.symm z)=z:=λz hz=>
  ⟨α.map_target hz.1,α.right_inv hz.1⟩
 have HG:α a∈D:=⟨α.map_source a1,by
  rw[Bb,Bb,a0];exact ⟨hB.1 _,ha⟩⟩
 have Hz:∀ z∈D,fderiv ℂ g z (v a z)=0:=by
  intro z hz;obtain ⟨h1,h2⟩:=Hg z hz;have h3:=(HM a _ h1 hz.2.2).2;have h4:=HN a _ _ h1 (hB.1 (f (α.symm z)));have h5:=hB.2 _ (f a) _ (hB.1 (f (α.symm z))) hz.2.1;rw[show A a (α.symm z)=z from h2] at h3 h4;have h6:=Dz (f:=λz'=>B (f (α.symm z)) (f (α.symm z'))) z
   h5.hasFDerivAt h4.hasFDerivAt;rw[(h6.congr_of_eventuallyEq ?_).fderiv,Cn,h3,F4];filter_upwards[(HQ.continuousAt.comp (α.continuousAt_symm hz.1)).eventually
   ((B _).open_source.mem_nhds (hB.1 (f (α.symm z))))] with z' K6;exact A4 β ((B _).left_inv K6).symm
 obtain ⟨Θ,hs,Hs,Hu,HD,Ha,Ho⟩:=H4 hD (g:=g) (u:=v a)
  (λz hz=>by
   have:=HN a (f a) _ (Hg z hz).1 hz.2.1;rw[show A a (α.symm z)=z from (Hg z hz).2] at this;exact this.differentiableWithinAt)
  (λz hz=>by
   have:=HX a _ (Hg z hz).1 hz.2.2;rw[show A a (α.symm z)=z from (Hg z hz).2] at this;exact this.differentiableWithinAt) HG (hs a ha) (HM a a a1 ha).1 Hz
 have HC:Θ (α a)=(β (f a),0):=D3 ((Hu _).trans (by simp only[g,a0])) HD;obtain ⟨δ,hδ,Hk⟩:=CI.1 Θ.open_target _ (HC ▸ Θ.map_source hs);rw[← Ng] at Hk;let O:Set S:=β.source∩β ⁻¹' Ah (β (f a)) δ;let N:Set X:=α.source∩α ⁻¹' (Θ.source∩Θ ⁻¹' (Ah (β (f a)) δ×ˢ Ah (0:ℂ) δ));let ζ:X->ℂ:=λx=>(Θ (α x)).2;let Ψ:S->ℂ→ X:=λs t=>α.symm (Θ.symm (β s,t));have hp:∀ s∈O,∀ t∈Ah (0:ℂ) δ,Θ.symm (β s,t)∈Θ.source∧
  Θ (Θ.symm (β s,t))=(β s,t)∧(β s,t)∈Θ.target∧
  Ψ s t∈N∧f (Ψ s t)=s∧ζ (Ψ s t)=t:=by
  intro s Hy t ht;have h1:(β s,t)∈Θ.target:=Hk ⟨Hy.2,ht⟩;have h2:=Θ.map_target h1;have h3:=Θ.right_inv h1;obtain ⟨h5,h6⟩:=Hg _ (Hs h2);have h7:α (Ψ s t)=Θ.symm (β s,t):=h6;refine ⟨h2,h3,h1,⟨h5,?_⟩,β.injOn (Hs h2).2.1 Hy.1 ?_,by simp only[ζ,h7,h3]⟩
  ·rw[Bb,h7];exact ⟨h2,by rw[Bb,h3];exact ⟨Hy.2,ht⟩⟩
  ·exact (Hu _).symm.trans (A4 EE h3)
 have holp:∀ (E:Type) [Am E] [A6 ℂ E] (g:E→ S) (T:E->ℂ) (q:E),
  h9 B g q→ Aa ℂ T q→ g q∈O→ T q∈Ah (0:ℂ) δ→
  h9 A (λe=>Ψ (g e) (T e)) q:=by
  intro E _ _ g T q hg hT Kc Ks;obtain ⟨h1,h2,h3,-⟩:=hp _ Kc _ Ks;have h5:=ho hA (Hg _ (Hs h1)).1;rw[show A a _=_ from (Hg _ (Hs h1)).2] at h5;exact h5.comp_diff (h:=λe=>Θ.symm (β (g e),T e))
   ((Ho _ h3).comp (f:=λe=>(β (g e),T e)) q ((hg.2 _ Kc.1).prodMk hT))
 refine ⟨N,O,δ,ζ,Ψ,⟨α.isOpen_inter_preimage (Θ.isOpen_inter_preimage (Ag.prod
  Ag)),β.isOpen_inter_preimage Ag,hδ,λs hs t ht=>(hp s hs t ht).2.2.2,
  ?_,λx hx=>?_,λE _ _ G q hG hq=>?_,holp,λs Hy=>?_,
  λs c U t hc ht K3=>?_⟩,⟨a1,hs,?_⟩,HD⟩
 ·rintro x ⟨h1,h2,h3,h4⟩;have h6:α.symm (α x)=x:=α.left_inv h1;have h7:=(Hs h2).2.1;rw[h6] at h7;have h8:β (f x)=(Θ (α x)).1:=by simp only[Hu,g,h6]
  refine ⟨⟨h7,by rw[Bb,h8];exact h3⟩,h4,?_⟩;show α.symm (Θ.symm (β (f x),(Θ (α x)).2))=x;rw[h8,Prod.mk.eta,Θ.left_inv h2,h6]
 ·exact BI.comp (((Ha _ hx.2.1).1.continuousAt).comp (α.continuousAt hx.1))
 ·exact ((Ha _ hq.2.1).1.comp (f:=λe=>α (G e)) q (hG.2 _ hq.1)).snd
 ·refine ⟨λt ht=>(holp ℂ (λ_=>s) id t ⟨Bv,λi _=>
   Ak _⟩ CO Hy ht).1.continuousWithinAt,λt ht=>?_⟩;obtain ⟨h1,h2,h3,h4,h5,h6⟩:=hp s Hy t ht;refine ⟨h5,λi hi=>?_⟩;obtain ⟨a1,a2⟩:=Hg _ (Hs h1);let z:=Θ.symm (β s,t);have b1:AF (λz'=>Θ.symm (Θ z')) _ z:=
   Dz z (by rw[h2];exact (Ho _ h3).hasFDerivAt) (Ha z h1).1.hasFDerivAt;have b2:=(b1.congr_of_eventuallyEq (by
   filter_upwards[Θ.open_source.mem_nhds h1] with z' K6;exact (Θ.left_inv K6).symm)).unique (F6 z)
  have b3:=A4 (λL:Af 3→L[ℂ] Af 3=>L (v a z)) b2;simp only[Cn,(Ha z h1).2] at b3;have b4:=(Ho _ h3).hasFDerivAt.comp_hasDerivAt t
   ((DY t (β s)).prodMk (Cr t));rw[b3] at b4;have b5:=hA.2 a i (Ψ s t) a1 hi;have b6:=HT a i (Ψ s t) a1 hi (Hs h1).2.2;rw[show A a (Ψ s t)=z from a2] at b5 b6;rw[b6];exact b5.hasFDerivAt.comp_hasDerivAt (f:=λt'=>Θ.symm (β s,t')) t b4
 ·have h2:=(Ha _ K3.2.1).1.hasFDerivAt.comp_hasDerivAt (f:=λt'=>α (c t')) t
   ((hc.2 t ht).2 a K3.1);rw[(Ha _ K3.2.1).2] at h2;exact (snd ℂ (Af 2) ℂ).hasFDerivAt.comp_hasDerivAt t h2
 ·rw[Bb,HC];exact ⟨An hδ,An hδ⟩
variable [AN X] [A9 X] [AN S]
omit [A9 X] [AN S] in
lemma hX {V:Set S} (hb:HB A B f v V) {s:S} (hs:s∈V) {c c':ℂ→ X} {U:Set ℂ}
 (hU:Av U) (Ko:BO U) (hc:VC A f v s c U) (HP:VC A f v s c' U) {t₀:ℂ}
 (Hm:t₀∈U) (h0:c t₀=c' t₀):∀ t∈U,c t=c' t:=by
 have He {c:ℂ→ X} (h:VC A f v s c U) t (ht:t∈U):=h.1.continuousAt (hU.mem_nhds ht);refine λt ht=>(Ko.subset_of_closure_inter_subset (u:={t | t∈U∧c t=c' t})
  (C5.2 ?_) ⟨t₀,Hm,Hm,h0⟩ ?_ ht).2
 ·rintro H6 ⟨H8,he⟩;obtain ⟨N,O,δ,ζ,Ψ,hb,hN,-⟩:=hb (c H6) (by rwa [(hc.2 H6 H8).1]);obtain ⟨ρ,hρ,h⟩:=As.1 ((hU.eventually_mem H8).and
   (((He hc H6 H8).eventually (hb.oN.mem_nhds hN)).and
    ((He HP H6 H8).eventually (hb.oN.mem_nhds (he ▸ hN)))));have hd t (ht:t∈Ah H6 ρ):=((hb.deriv s c U t hc (h t ht).1 (h t ht).2.1).fun_sub
   (hb.deriv s c' U t HP (h t ht).1 (h t ht).2.2)).congr_deriv (Cd _);filter_upwards[Aw H6 hρ] with t ht;obtain ⟨a1,a2,a3⟩:=h t ht;have h2:=Ag.is_const_of_deriv_eq_zero (Bk H6 ρ).isPreconnected
   (λy hy=>(hd y hy).differentiableAt.differentiableWithinAt)
   (λy hy=>(hd y hy).deriv) ht (An hρ);rw[he,Cd,AQ] at h2;exact ⟨a1,by rw[← (hb.inv _ a2).2.2,← (hb.inv _ a3).2.2,h2,(hc.2 t a1).1,(HP.2 t a1).1]⟩
 ·rintro t ⟨Kj,K8⟩;have:=DM.1 Kj;exact ⟨K8,tendsto_nhds_unique_of_eventuallyEq (l:=𝓝[{t | t∈U∧c t=c' t}] t)
   ((He hc t K8).tendsto.mono_left A5)
   ((He HP t K8).tendsto.mono_left A5)
   (eventually_mem_nhdsWithin.mono λy hy=>hy.2)⟩
lemma H5 {M:Type} [Monoid M] (φ:ℂ→ M) {ε:ℝ} (hε:0<ε) (h0:φ 0=1)
 (Hi:∀ a b:ℂ,‖a‖<ε→‖b‖<ε→‖a+b‖<ε→φ (a+b)=φ a*φ b) :
 ∃ Φ:ℂ→ M,(∀ a b,Φ (a+b)=Φ a*Φ b)∧
  (∀ t,‖t‖<ε→Φ t=φ t)∧
  ∀ t:ℂ,∃ n:ℕ,‖t/n‖<ε∧∀ t':ℂ,‖t'/n‖<ε→Φ t'=φ (t'/n)^n:=by
 have h1:∀ (k:ℕ) (a:ℂ),‖(k:ℂ)*a‖<ε→φ (k*a)=φ a^k:=by
  intro k;induction k with
  | zero=>simp[h0]
  | succ k ih=>
    intro a ha
    have h2:=ha
    rw[Bi,Du,N4] at h2
    have hk:=C1 k.cast_nonneg (A2 a)
    have e1:‖(k:ℂ)*a‖<ε:=by
     rw[Bi,Du];linarith[A2 a]
    rw[N4,Oa] at ha ⊢
    rw[Hi _ _ e1 (by linarith) ha,ih a e1,MZ]
 have h2:∀ (t:ℂ) (n m:ℕ),0< m→‖t/n‖<ε→φ (t/n)^n=φ (t/n/m)^(n*m):=by
  intro t n m hm ht;have e:(m:ℂ)*(t/n/m)=t/n:=Bs _ (by exact_mod_cast hm.ne');rw[← e] at ht;rw[Ct n,EL,← h1 m _ ht,e]
 have hN:∀ t:ℂ,∀ᶠ n:ℕ in EY,‖t/n‖<ε:=λt=>by
  have:=(tendsto_const_div_atTop_nhds_zero_nat t).norm;rw[BH] at this;exact this.eventually_lt_const hε
 choose N HO using λt=>((hN t).and (GK 0)).exists;have h4:∀ (t:ℂ) (n:ℕ),‖t/n‖<ε→0< n→φ (t/N t)^N t=φ (t/n)^n:=
  λt n ht hn=>by
   rw[h2 t _ n hn (HO t).1,h2 t n _ (HO t).2 ht,div_right_comm,Ct]
 refine ⟨λt=>φ (t/N t)^N t,λa b=>?_,λt ht=>by simpa using h4 t 1 (by simpa) Dj,
  λt=>⟨N t,(HO t).1,λt' h=>h4 t' _ h (HO t).2⟩⟩;obtain ⟨n,⟨ha,hb,Hx⟩,hn⟩:=(((hN a).and ((hN b).and (hN (a+b)))).and
  (GK 0)).exists;simp only[h4 a n ha hn,h4 b n hb hn,h4 (a+b) n Hx hn];rw[add_div] at Hx ⊢;rw[Hi _ _ ha hb Hx,Commute.mul_pow];rw[commute_iff_eq,← Hi _ _ ha hb Hx,← Hi _ _ hb ha (by rwa [Il]),Il]
variable (A B f v) in
structure Flow (V:Set S) (ε:ℝ) (Φ:ℂ→ X→ X):Prop where
 pos:0<ε
 zero:∀ y,Φ 0 y=y
 add:∀ a b y,Φ (a+b) y=Φ a (Φ b y)
 fib:∀ t y,f (Φ t y)=f y
 hol:∀ (E:Type) [Am E] [A6 ℂ E] (G:E→ X) (T:E->ℂ) (q:E),
  h9 A G q→ Aa ℂ T q→ f (G q)∈V→ h9 A (λe=>Φ (T e) (G e)) q
 box:∀ N O δ ζ Ψ,Box A B f v N O δ ζ Ψ->∀ y∈N,f y∈V->∀ t:ℂ,‖t‖<ε→
  ‖ζ y+t‖<δ→Φ t y=Ψ (f y) (ζ y+t)
lemma VC.sh {s:S} {c:ℂ→ X} {U W:Set ℂ} (h:VC A f v s c U) (a:ℂ)
 (hW:∀ t∈W,a+t∈U):VC A f v s (λt=>c (a+t)) W:=
 ⟨h.1.comp (by fun_prop) hW,λt ht=>⟨(h.2 _ (hW t ht)).1,λi hi=>
  ((h.2 _ (hW t ht)).2 i hi).comp_const_add a t⟩⟩
theorem H0 (hf:FOK A B f) {V:Set S} (hV:Av V) (hB:HB A B f v V)
 {s:S} (hs:s∈V):∃ V':Set S,Av V'∧s∈V'∧V'⊆V∧∃ ε Φ,
  Flow A B f v V' ε Φ:=by
 classical
 have h:∀ᶠ z:ℝ× S in 𝓝 (0,s),∀ y∈univ,f y=z.2->∃ N O δ ζ Ψ,
  Box A B f v N O δ ζ Ψ∧y∈N∧‖ζ y‖<δ/2∧z.1<δ/2:=by
  refine DN.eventually_forall_of_forall_eventually (P:=λ(z:ℝ× S) y=>
   f y=z.2->∃ N O δ ζ Ψ,Box A B f v N O δ ζ Ψ∧y∈N∧‖ζ y‖<δ/2∧z.1<δ/2)
   λy _=>?_;by_cases hy:f y=s
  ·obtain ⟨N,O,δ,ζ,Ψ,hb,hN,h0⟩:=hB y (by rwa [hy]);have hδ:=Nc hb.pos;filter_upwards[BI.eventually ((hb.oN.eventually_mem hN).and
    ((hb.cont y hN).norm.eventually_lt_const (by simpa only[h0,BH]))),
    Bp.fst.eventually_lt_const hδ] with z h2 h3 _;exact ⟨_,_,_,_,_,hb,h2.1,h2.2,h3⟩
  ·filter_upwards[(Nu (hf.2.2.1.comp Be) BF.snd).mem_nhds
    (x:=((0,s),y)) hy] with z h1 h2 using absurd h2 h1
 obtain ⟨ε,h,hε⟩:=((h.curry_nhds.filter_mono A5).and
  (AX (s:=Ioi 0))).exists;obtain ⟨V',hW,HJ,HI⟩:=AP.1 (h.and (hV.eventually_mem hs));have hu y (hy:f y∈V'):=(hW _ hy).1 y trivial rfl;choose! N O δ ζ Ψ hb hN hζ hδ using hu;let φ:ℂ→ Function.End X:=λt y=>if f y∈V' then Ψ y (f y) (ζ y y+t) else y;have φV t y (h:f y∈V'):φ t y=Ψ y (f y) (ζ y y+t):=Fm h;have φn t y (h:f y∉V'):φ t y=y:=Ep h;have HK y (hy:f y∈V') t (ht:‖t‖<ε):ζ y y+t∈Ah (0:ℂ) (δ y):=by
  rw[A1];linarith[BC (ζ y y) t,hζ y hy,hδ y hy]
 have hi y (hy:f y∈V'):=(hb y hy).inv y (hN y hy);have φ0 y:φ 0 y=y:=by
  by_cases h:f y∈V'
  ·rw[φV _ _ h,CP,(hi y h).2.2]
  ·exact φn _ _ h
 have φfib t y (ht:‖t‖<ε):f (φ t y)=f y:=by
  by_cases h:f y∈V'
  ·rw[φV _ _ h];exact ((hb y h).psi _ (hi y h).1 _ (HK y h t ht)).2.1
  ·rw[φn _ _ h]
 have φbox:∀ N O δ ζ Ψ,Box A B f v N O δ ζ Ψ->∀ y∈N,f y∈V'->∀ t:ℂ,‖t‖<ε→
  ‖ζ y+t‖<δ→φ t y=Ψ (f y) (ζ y+t):=by
  intro N O δ ζ Ψ H9 y hy h t ht K4;obtain ⟨i1,i2,i3⟩:=H9.inv y hy;have hm (t:ℂ):t∈Ah (-ζ y) δ↔ζ y+t∈Ah 0 δ:=by
   rw[Ci,Ay,sub_neg_eq_add,Il,A1]
  rw[φV _ _ h];refine hX hB ((hW _ h).2) (Ag.inter Ag)
   ((Bk (0:ℂ) ε).inter (Bk (-ζ y) δ)).isPreconnected
   (((hb y h).curve _ (hi y h).1).sh _ λt ht=>HK y h t (A1.1 ht.1))
   ((H9.curve _ i1).sh _ λt ht=>(hm t).1 ht.2) (t₀:=0)
   ⟨An hε,(hm 0).2 (by simpa using i2)⟩ (by simp only[CP,i3,(hi y h).2.2])
   t ⟨A1.2 ht,(hm t).2 (A1.2 K4)⟩
 have φadd (a b:ℂ) (ha:‖a‖<ε) (H9:‖b‖<ε) (Hx:‖a+b‖<ε) :
  φ (a+b)=φ a*φ b:=by
  funext y;show _=φ a (φ b y);by_cases h:f y∈V'
  ·obtain ⟨h1,h2,h3⟩:=(hb y h).psi _ (hi y h).1 _ (HK y h b H9);have h4:=HK y h _ Hx;rw[Il a,← M3,← h3,A1] at h4;rw[φV b y h,φbox _ _ _ _ _ (hb y h) _ h1 (by rwa [h2]) a ha h4,h2,h3,φV _ _ h,Il a,
    M3]
  ·rw[φn _ _ h,φn b _ h,φn _ _ h]
 obtain ⟨Φ,Φadd,Φε,Φn⟩:=H5 φ hε (funext φ0) φadd;have pf (a:ℂ) (n:ℕ) y (ha:‖a‖<ε):f ((φ a^n) y)=f y:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw[FH];exact (φfib a _ ha).trans ih
 refine ⟨V',HJ,HI,λs hs=>(hW s hs).2,ε,Φ,hε,λy=>?_,λa b y=>?_,
  λt y=>?_,λE _ _ G T q hG hT hq=>?_,λN O δ ζ Ψ hb y hy h t ht K4=>?_⟩
 ·rw[Φε 0 (by simpa using hε),φ0]
 ·rw[Φadd];rfl
 ·obtain ⟨n,hn,h⟩:=Φn t;rw[h t hn,pf _ n y hn]
 ·obtain ⟨n,hn,h⟩:=Φn (T q);have Kf:Aa ℂ (λe=>T e/n) q:=by
   simpa only[EC] using hT.mul_const ((n:ℂ)⁻¹)
  have Ka:=Kf.continuousAt.norm.eventually_lt_const hn;have K5:∀ k:ℕ,h9 A (λe=>(φ (T e/n)^k) (G e)) q:=by
   intro k;induction k with
   | zero=>exact hG
   | succ k ih=>
     simp only[FH]
     have Hw:f ((φ (T q/n)^k) (G q))∈V':=by rwa [pf _ k _ hn]
     have hB:=hb _ Hw
     have hN:=hN _ Hw
     have hz:=hB.holz E _ q ih hN
     refine (hB.holp E _ (λe=>ζ _ ((φ (T e/n)^k) (G e))+T e/n) q (hf.h ih)
      (hz.add Kf) (hB.inv _ hN).1 (HK _ Hw _ hn)).congr ?_
     filter_upwards[ih.1.eventually (hB.oN.mem_nhds hN),(hf.h ih).1.eventually (HJ.mem_nhds Hw),
      Ka,hz.continuousAt.norm.eventually_lt_const (hζ _ Hw)] with e e1 e2 e3 e4
     refine φbox _ _ _ _ _ hB _ e1 e2 _ e3 ?_
     linarith[BC (ζ ((φ (T q/n)^k) (G q)) ((φ (T e/n)^k) (G e))) (T e/n),
      hδ _ Hw]
  exact (K5 n).congr (Ka.mono λe he=>Fg (h _ he) _)
 ·rw[Φε t ht];exact φbox _ _ _ _ _ hb y hy h t ht K4
omit [AN X] [A9 X] [AN S] in
lemma hS (Λ:Og ℂ) {ε:ℝ} (hε:0<ε) (hd:∀ t∈Λ,‖t‖<ε→ t=0)
 {R:ℝ} (hR:∀ z:ℂ,∃ t∈Λ,‖z-t‖< R) :
 ∃ a∈Λ,∃ b∈Λ,0<(b/a).im∧∀ l∈Λ,∃ m n:ℤ,l=m*a+n*b:=by
 let L:Submodule ℤ ℂ:=AddSubgroup.toIntSubmodule Λ;have:Fi L:=discreteTopology_of_isOpen_singleton_zero
  ⟨Ah 0 ε,Ag,Set.ext λx=>by
   simp only[Bb,A1,N1];exact ⟨λh=>CT (hd _ x.2 h),λh=>by simp[h,hε]⟩⟩
 have:IsZLattice ℝ L:=⟨by
  by_contra h;obtain ⟨g,h0,hg⟩:=Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h);let G:=DW g;refine h0 (LinearMap.ext λz=>by_contra λhz=>?_);obtain ⟨n,hn⟩:=Nw (‖G‖*R/‖g z‖);obtain ⟨t,ht,h1⟩:=hR ((n:ℝ)•z);have h2:=(G.le_opNorm ((n:ℝ)•z-t)).trans
   (D0 h1.le (A2 _));rw[ND,show G t=0 from hg (Lj ht),CF,BW,IH,
   Real.norm_natCast] at h2;rw[FT (AL.2 hz)] at hn;exact h2.not_gt hn⟩
 have:=ZLattice.module_finite ℝ L;let b:=Module.finBasisOfFinrankEq ℤ L ((ZLattice.rank ℝ L).trans Fa);have hl:=(b.ofZLatticeBasis ℝ L).linearIndependent;rw[show (⇑(b.ofZLatticeBasis ℝ L):Fin 2->ℂ)=![(b 0:ℂ),(b 1:ℂ)] from funext λi=>by
  rw[Module.Basis.ofZLatticeBasis_apply];fin_cases i <;> rfl] at hl
 have hg:∀ l∈Λ,∃ m n:ℤ,l=m*(b 0:ℂ)+n*(b 1:ℂ):=λl hl=>by
  have h:=A4 (λx:L=>(x:ℂ)) (b.sum_repr ⟨l,hl⟩);simp only[Eb,Submodule.coe_add,Submodule.coe_smul,N8] at h;exact ⟨_,_,h.symm⟩
 have h0:(b 0:ℂ)≠0:=hl.ne_zero 0;have him:((b 1:ℂ)/b 0).im≠0:=λh=>by
  have h2:=(EF.1 hl ((b 1:ℂ)/b 0).re (-1) (by
   rw[Co,show ((((b 1:ℂ)/b 0).re:ℝ):ℂ)=b 1/b 0 from
    DG (by simp) (by simp[h]),B0 _ h0];simp)).2
  norm_num at h2
 rcases lt_or_gt_of_ne him with h | h
 ·refine ⟨_,(b 0).2,_,Λ.neg_mem (b 1).2,by rwa [neg_div,Complex.neg_im,neg_pos],λl hl=>?_⟩;obtain ⟨m,n,e⟩:=hg l hl;exact ⟨m,-n,by rw[e];push_cast;ring⟩
 ·exact ⟨_,(b 0).2,_,(b 1).2,h,hg⟩
omit [AN X] [A9 X] [AN S] in
lemma H1 {a b:ℂ} (h:0<(b/a).im) (z:ℂ) :
 ∃ m n:ℤ,‖z-(m*a+n*b)‖≤‖a‖+‖b‖:=by
 have ha:a≠0:=by rintro rfl;simp at h
 let y:ℝ:=(z/a).im/(b/a).im;let x:ℝ:=(z/a).re-y*(b/a).re;have e:z/a=x+y*(b/a):=DG (by simp[x]) (by
  simp only[Cq,Cf,IF,D1,y];field_simp)
 field_simp at e;have e2:z-(⌊x⌋*a+⌊y⌋*b)=(CA x:ℝ)*a+(CA y:ℝ)*b:=by
  simp only[CA,Complex.ofReal_sub,Lf];linear_combination e
 refine ⟨⌊x⌋,⌊y⌋,e2 ▸ (BC _ _).trans (ED ?_ ?_)⟩ <;>
 ·rw[Bi,AU,Real.norm_of_nonneg (Dx _)];exact mul_le_of_le_one_left (A2 _) (Dy _).le
theorem hY (hf:FOK A B f) {V:Set S} (hV:Av V) (hB:HB A B f v V)
 (HL:∀ s∈V,BO (f ⁻¹' {s})) {ε:ℝ} {Φ:ℂ→ X→ X}
 (hΦ:Flow A B f v V ε Φ) {a:X} (ha:f a∈V) :
 ∃ V':Set S,Av V'∧f a∈V'∧V'⊆V∧∃ w₁ w₂ P,zZ A B f V' w₁ w₂ P:=by
 obtain ⟨N,O,δ,ζ,Ψ,hb,hN,h0⟩:=hB a ha;have d0:(0:ℂ)∈Ah (0:ℂ) δ:=An hb.pos;let σ:S→ X:=λs=>Ψ s 0;have hσ:∀ s∈O,σ s∈N∧f (σ s)=s∧ζ (σ s)=0:=λs hs=>hb.psi s hs 0 d0;obtain ⟨hO,-,Hd⟩:=hb.inv a hN;rw[h0] at Hd;change σ (f a)=a at Hd;have Hc t s (hs:s∈O):f (Φ t (σ s))=s:=(hΦ.fib _ _).trans (hσ s hs).2.1;let act:AddAction ℂ X:={ vadd:=Φ,zero_vadd:=hΦ.zero,add_vadd:=hΦ.add }
 let Λ (y:X):Og ℂ:=AddAction.stabilizer ℂ y;have hi t t' y:Φ t y=Φ t' y↔t-t'∈Λ y:=by
  show _↔Φ (t-t') y=y;refine ⟨λh=>?_,λh=>?_⟩
  ·rw[MY,hΦ.add,h,← hΦ.add,Na,hΦ.zero]
  ·rw[← DP t' t,hΦ.add,h]
 have Hp {a b y} (ha:a∈Λ y) (hb:b∈Λ y) (m n:ℤ):m*a+n*b∈Λ y:=by
  simpa only[N8] using (Λ y).add_mem ((Λ y).zsmul_mem ha m) ((Λ y).zsmul_mem hb n)
 have HE t s (hs:s∈V∧s∈O) (ht:‖t‖< min ε δ) (h:t∈Λ (σ s)):t=0:=by
  obtain ⟨h1,h2,h3⟩:=hσ s hs.2;obtain ⟨h4,h5⟩:=LD.1 ht;have h6:=hΦ.box _ _ _ _ _ hb _ h1 (by rw[h2];exact hs.1) t h4 (by rwa [h3,D1]);rw[show Φ t (σ s)=σ s from h,h2,h3,D1] at h6;rw[← (hb.psi s hs.2 t (A1.2 h5)).2.2,← h6,h3]
 have Hl y (hy:f y∈V):∀ᶠ y' in 𝓝 y,f y'=f y->∃ t,‖t‖<ε∧Φ t y=y':=by
  obtain ⟨N,O,δ,ζ,Ψ,hb,hN,h0⟩:=hB y hy;filter_upwards[hb.oN.mem_nhds hN,(hb.cont y hN).norm.eventually_lt_const
   (by simpa only[h0,BH] using hΦ.pos)] with y' h1 h2 h3;obtain ⟨-,i2,i3⟩:=hb.inv y' h1;exact ⟨ζ y',h2,by rw[hΦ.box _ _ _ _ _ hb y hN hy _ h2 (by simpa[h0] using i2),
   h0,D1,← h3,i3]⟩
 have Hb s (hs:s∈V) {x y} (hx:f x=s) (hy:f y=s):∃ t,Φ t x=y:=by
  refine (HL s hs).induction₂ (λx y=>∃ t,Φ t x=y) (λx (hx:f x=s)=>?_) ?_ ?_ hx hy
  ·filter_upwards[E5 (Hl x (hx ▸ hs)),AX] with y h1 h2;exact (h1 (h2.trans hx.symm)).imp λt=>And.right
  ·rintro x y z- - -⟨a,rfl⟩ ⟨b,rfl⟩
   exact ⟨b+a,hΦ.add _ _ _⟩
  ·rintro x y- -⟨a,rfl⟩
   exact ⟨-a,by rw[← hΦ.add,Na,hΦ.zero]⟩
 choose! τ hτ using λy (hy:f y=f a)=>Hb _ ha rfl hy;obtain ⟨F,hF,hc⟩:=((EA (x:=f a)).preimage hf.2.2.1).isCompact.elim_nhds_subcover _
  λy hy=>Hl y (by rwa [show f y=f a from hy]);obtain ⟨ω₁,Ht,ω₂,Hq,him,HY⟩:=hS (Λ a) (Df hΦ.pos hb.pos)
  (λt ht h=>HE t _ ⟨ha,hO⟩ h (by rwa [Hd])) (R:=∑ y∈F,‖τ y‖+ε) λz=>by
   have hz:=hΦ.fib z a;obtain ⟨x,hx,h⟩:=Gw.1 (hc hz);obtain ⟨t,h1,h2⟩:=h (hz.trans (hF x hx).symm);refine ⟨z-(t+τ x),(hi _ _ _).1 (by rw[hΦ.add,hτ x (hF x hx),h2]),?_⟩;rw[MX];linarith[BC t (τ x),FC (λy _=>A2 (τ y)) hx]
 have hP s (hs:s∈V∧s∈O) (t:ℂ) :
  h9 A (λq:Af 2× ℂ=>Φ q.2 (σ ((B s).symm q.1))) (B s s,t):=by
  have h1:=(B s).left_inv (hf.2.1.1 s);exact hΦ.hol _ _ _ _ (hb.holp _ _ (λ_=>0) _ ((ho hf.2.1 (hf.2.1.1 s)).comp_diff
   (h:=λq:Af 2× ℂ=>q.1) (q:=(B s s,t)) CH)
   (Ak _) (by simpa only[h1] using hs.2) d0) Ds
   (by simp only[h1];rw[(hσ s hs.2).2.1];exact hs.1)
 have HV s (hs:s∈V∧s∈O) (t:ℂ):Aj (λq:S× ℂ=>Φ q.2 (σ q.1)) (s,t):=by
  have h1:=(B s).continuousAt (hf.2.1.1 s);refine ((hP s hs t).1.comp (f:=λq:S× ℂ=>(B s q.1,q.2)) (x:=(s,t))
   ((h1.comp Bp).prodMk BI)).congr ?_;filter_upwards[Bp.eventually ((B s).open_source.mem_nhds (hf.2.1.1 s))] with q hq;simp only[Function.comp,(B s).left_inv hq]
 have HZ s (hs:s∈V∧s∈O) (t:ℂ):Aj (λs=>Φ t (σ s)) s:=
  (HV s hs t).comp (f:=λs:S=>(s,t)) (GR.prodMk Bv);have K2:∀ᶠ s in 𝓝 (f a),s∈V∧s∈O:=(hV.eventually_mem ha).and (hb.oO.eventually_mem hO);let w:ℂ→ S->ℂ:=λt s=>t-ζ (Φ t (σ s));have hw t (ht:t∈Λ a):w t (f a)=t∧Aj (w t) (f a)∧∀ᶠ s in 𝓝 (f a),
  w t s∈Λ (σ s)∧Aa ℂ (λz=>w t ((B s).symm z)) (B s s):=by
  have e:Φ t (σ (f a))=a:=by rw[Hd];exact ht
  have hc:=HZ _ ⟨ha,hO⟩ t;have hz:Aj (λs=>ζ (Φ t (σ s))) (f a):=
   Bh (g:=ζ) (by rw[e];exact hb.cont a hN) hc;refine ⟨by simp only[w,e,h0,CF],Bv.sub hz,?_⟩;filter_upwards[K2,hc.eventually (p:=(·∈N)) (by simpa only[e] using hb.oN.eventually_mem hN),
   hz.norm.eventually_lt_const (by simpa only[e,h0,BH] using hΦ.pos)] with s hs h1 h2;refine ⟨?_,(Ak _).sub (hb.holz _ _ _ ((hP s hs t).comp_diff
   (h:=λz:Af 2=>(z,t)) (CO.prodMk (Ak _)))
   (by simpa only[(B s).left_inv (hf.2.1.1 s)] using h1))⟩;have h3:=Hc t s hs.2;show Φ (t-ζ (Φ t (σ s))) (σ s)=σ s;rw[MY,hΦ.add,hΦ.box _ _ _ _ _ hb _ h1 (by rw[h3];exact hs.1) _ (by rwa [Ge])
   (by simpa using hb.pos),add_neg_cancel,h3]
 obtain ⟨Hf,c₁,h₁⟩:=hw _ Ht;obtain ⟨Hv,c₂,h₂⟩:=hw _ Hq;have K7:∀ᶠ s in 𝓝 (f a),0<(w ω₂ s/w ω₁ s).im:=
  (F1.continuousAt.comp (c₂.div c₁ (by
   rw[Hf];rintro rfl;simp at him))).eventually_const_lt (by simpa only[Function.comp,Pi.div_apply,Hf,Hv] using him)
 let M:ℝ:=‖ω₁‖+‖ω₂‖+1;have hM:∀ᶠ s in 𝓝 (f a),‖w ω₁ s‖+‖w ω₂ s‖< M:=
  (c₁.norm.add c₂.norm).eventually_lt_const (by
   show ‖w ω₁ (f a)‖+‖w ω₂ (f a)‖< M;rw[Hf,Hv];exact E8 _)
 have HA:∀ᶠ s in 𝓝 (f a),∀ t∈Al (0:ℂ) M,t∈Λ (σ s)→
  ∃ m n:ℤ,t=m*w ω₁ s+n*w ω₂ s:=by
  refine (isCompact_closedBall (0:ℂ) M).eventually_forall_of_forall_eventually
   (P:=λs t=>t∈Λ (σ s)->∃ m n:ℤ,t=m*w ω₁ s+n*w ω₂ s) λt₀ _=>?_;have HU:BM (λq:S× ℂ=>q.1) (𝓝 (f a,t₀)) (𝓝 (f a)):=Bp;have hq {F:Type} [Ad F] {g:S→ F} (h:Aj g (f a)) :
   Aj (λq:S× ℂ=>g q.1) (f a,t₀):=
   Bh (f:=λq:S× ℂ=>q.1) (x:=(f a,t₀)) h Bp;by_cases h:t₀∈Λ a
  ·obtain ⟨m,n,e⟩:=HY t₀ h;have hc:Aj (λq:S× ℂ=>q.2-(m*w ω₁ q.1+n*w ω₂ q.1)) (f a,t₀):=
    BI.sub ((Bv.mul (hq c₁)).add
     (Bv.mul (hq c₂)));filter_upwards[hc.norm.eventually_lt_const (by
    simpa only[Hf,Hv,← e,Cd,BH] using Df hΦ.pos hb.pos),
    HU.eventually (K2.and (h₁.and h₂))] with q h1 h2 h4
   exact ⟨m,n,AQ.1 (HE _ q.1 h2.1 h1 ((Λ _).sub_mem h4 (Hp h2.2.1.1 h2.2.2.1 m n)))⟩
  ·have c:=hq (HZ _ ⟨ha,hO⟩ 0);simp only[hΦ.zero] at c;filter_upwards[((HV _ ⟨ha,hO⟩ t₀).prodMk c).eventually (isClosed_diagonal.isOpen_compl.eventually_mem
    (x:=(Φ t₀ (σ (f a)),σ (f a))) (by rw[Hd];exact h))] with q hq h1 using absurd h1 hq
 obtain ⟨V',hW,HJ,Km⟩:=AP.1
  (K2.and (h₁.and (h₂.and (K7.and (hM.and HA)))));refine ⟨V',HJ,Km,λs hs=>(hW s hs).1.1,w ω₁,w ω₂,λs t=>Φ t (σ s),
  λs hs=>(hW s hs).2.2.2.1,λs hs=>(hW s hs).2.1.2,λs hs=>(hW s hs).2.2.1.2,
  λs hs t=>Hc t s (hW s hs).1.2,λs hs x hx=>Hb s (hW s hs).1.1 (hσ s (hW s hs).1.2).2.1 hx,
  λs hs t t'=>?_,λs hs t=>HV s (hW s hs).1 t,λs hs t i h=>(hP s (hW s hs).1 t).2 i
   (by simpa only[(B s).left_inv (hf.2.1.1 s)] using h),λs hs t=>?_⟩
 ·obtain ⟨-,⟨h2,-⟩,⟨h3,-⟩,h4,h5,h6⟩:=hW s hs;refine (hi _ _ _).trans ⟨λh=>?_,λ⟨m,n,e⟩=>e ▸ Hp h2 h3 m n⟩;obtain ⟨m,n,Kq⟩:=H1 h4 (t-t');obtain ⟨m',n',e⟩:=h6 _ (BB.2 (Kq.trans h5.le))
   ((Λ _).sub_mem h (Hp h2 h3 m n));exact ⟨m'+m,n'+n,by push_cast;linear_combination e⟩
 ·have HI:=(hW s hs).1;have hp:=Hc t s HI.2;obtain ⟨N,O,δ,ζ,Ψ,H9,hN,-⟩:=hB (Φ t (σ s)) (by rw[hp];exact HI.1);have e0:Φ t (σ (f (Φ t (σ s))))=Φ t (σ s):=by rw[hp]
  have Kd:Aj (λx=>Φ t (σ (f x))) (Φ t (σ s)):=
   Bh (g:=λs=>Φ t (σ s)) (by rw[hp];exact HZ s HI t) hf.2.2.1.continuousAt;have HW:=(H9.cont _ hN).sub (Bh (g:=ζ) (by rw[e0];exact H9.cont _ hN) Kd);refine ⟨λx=>ζ x-ζ (Φ t (σ (f x)))+t,by simp only[e0];ring,?_⟩;filter_upwards[HW.norm.eventually_lt_const (by
   simpa only[Gh,Function.comp,e0,Cd,BH] using hΦ.pos),H9.oN.mem_nhds hN,
   Kd.eventually (p:=(·∈N)) (by simpa only[e0] using H9.oN.eventually_mem hN),
   hf.2.2.1.continuousAt.eventually (p:=(·∈V')) (by rw[hp];exact HJ.mem_nhds hs)] with x h1 h2 h3 h4
  change ‖ζ x-ζ (Φ t (σ (f x)))‖<ε at h1;obtain ⟨h5,h6⟩:=(hW _ h4).1;have hx:=H9.inv x h2;refine ⟨?_,λi hi=>?_⟩
  ·show Φ (ζ x-ζ (Φ t (σ (f x)))+t) (σ (f x))=x;rw[hΦ.add,hΦ.box _ _ _ _ _ H9 _ h3 (by rw[Hc _ _ h6];exact h5) _ h1
    (by rw[DP];exact A1.1 hx.2.1),DP,Hc _ _ h6];exact hx.2.2
  ·have K9:=ho hf.1 hi;have ex:=(A i).left_inv hi;exact ((H9.holz _ _ _ K9 (by rwa [ex])).sub (H9.holz _ _ _ (hΦ.hol _ _ (λ_=>t) _
    (hb.holp _ _ (λ_=>0) _ (hf.h K9) (Ak _) (by simpa only[ex] using h6) d0)
    (Ak _) (by simp only[ex];rw[(hσ _ h6).2.1];exact h5))
    (by simpa only[ex] using h3))).add (Ak _)
section Geometry
variable {X S:Type} [Ad X] [Ad S]
 [AN X] [A9 X] [A3 X] [AN S] [A9 S] [A3 S]
 {A:AZ 3 X} {B:AZ 2 S} {r t:ℕ} {Z:X→ Af (r+1)} {W:S→ Af (t+1)}
 {f:X→ S}
theorem zK (hPA:Ae A Z) (hPB:Ae B W)
 (hEll:C9 A B f) {s₀:S} (hs₀:s₀∉zY A B f) :
 ∃ V:Set S,Av V∧s₀∈V∧V⊆(zY A B f)ᶜ∧∃ w₁ w₂ P,zZ A B f V w₁ w₂ P:=by
 obtain ⟨Kr,Hn,Hr,H3,v,HX,HT,HM⟩:=zF hPA hPB hEll hs₀;obtain ⟨HQ,Kn,HN,-,Kl,-⟩:=hEll;have hf:FOK A B f:=⟨⟨hPA.1,hPA.2.1⟩,⟨hPB.1,hPB.2.1⟩,HQ,HN⟩
 have hB:=H2 hf Hn HX HT HM λx hx=>by_contra λh=>H3 hx ⟨x,rfl,h⟩;obtain ⟨V,hV,Kp,K1,ε,Φ,hΦ⟩:=H0 hf Hn hB Hr;obtain ⟨Kk,rfl⟩:=Kn s₀;obtain ⟨V',h1,h2,h3,h4⟩:=hY hf hV (λx hx=>hB x (K1 hx)) (λs hs=>by
  obtain ⟨e⟩:=Kl s (H3 (K1 hs));exact isPreconnected_iff_preconnectedSpace.2
   (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)) hΦ Kp
 exact ⟨V',h1,h2,λs hs=>H3 (K1 (h3 hs)),h4⟩
end Geometry
end ModuleE
end ME
end
export ME (zK)
section
open Set Filter Topology Metric MeasureTheory
open scoped Manifold ContDiff ComplexConjugate MatrixGroups
namespace MF
section ModF
lemma hj (a b c d x y:ℝ) (hV:a*d-b*c=1) (KU:9≤(a+d)^2) :
 5*y^2≤(c*(x^2-y^2)+(d-a)*x-b)^2+(y*(2*c*x+d-a))^2:=by
 have h:(c*(x^2-y^2)+(d-a)*x-b)^2+(y*(2*c*x+d-a))^2 =
  (c*(x^2+y^2)+(d-a)*x-b)^2+y^2*((a+d)^2-4*(a*d-b*c)):=by
  ring
 rw[h,hV];nlinarith[Ez (c*(x^2+y^2)+(d-a)*x-b),Ez y]
lemma hS (u:ℂ->ℂ) (hu:Ac ℂ u {w | w.re<0})
 (him:∀ w:ℂ,w.re<0→0<(u w).im) {w w':ℂ} (hw:w.re<0)
 (hd:Dm w' w< -w.re) :
 ‖(u w'-u w)/(u w'-conj (u w))‖≤ Dm w' w/(-w.re):=by
 have hR:0< -w.re:=by linarith
 have h9:Ah w (-w.re)⊆{w:ℂ | w.re<0}:=by
  intro z hz;have h1: |(z-w).re| ≤‖z-w‖:=DT _;rw[Ci,Ay] at hz;have h2:=Ef (z-w).re;simp only[CL] at h1 h2;show z.re<0;linarith
 have Hj:∀ z:ℂ,0<(u z).im→ u z-conj (u w)≠0:=by
  intro z hz h0;have:=A4 Dv h0;simp at this;linarith[him w hw]
 set φ:ℂ->ℂ:=λz=>(u z-u w)/(u z-conj (u w)) with hφ;have HS:Ac ℂ φ (Ah w (-w.re)):=
  ((hu.mono h9).sub_const _).div ((hu.mono h9).sub_const _)
   λz hz=>Hj z (him z (h9 hz));have HJ:φ w=0:=by simp[hφ]
 have hW:Nh φ (Ah w (-w.re)) (Ah (φ w) 1):=by
  intro z hz;have Kc:=him z (h9 hz);have Q0:=him w hw;rw[HJ,A1,hφ];simp only[Db];rw[LG (AL.mpr (Hj z Kc))];rw[← NT (A2 _) (A2 _),← AI,
   ← AI,BA,BA];simp only[CL,Fr,Complex.conj_re,Complex.conj_im];nlinarith[Mj Kc Q0]
 have:=Cc HS
  (hW.mono_right At) (Ci.mpr hd);rw[HJ,GP] at this
 calc ‖φ w'‖≤1/(-w.re)*Dm w' w:=this
  _=_:=by ring
lemma hX (u:ℂ->ℂ) (a b c d:ℤ) (hV:a*d-b*c=1)
 (hu:Ac ℂ u {w | w.re<0}) (him:∀ w:ℂ,w.re<0→0<(u w).im)
 (hmon:∀ w:ℂ,w.re<0→ u (w+2*Real.pi*Aq) =
  ((a:ℂ)*u w+b)/((c:ℂ)*u w+d)):(a+d)^2<9:=by
 by_contra H4;push Not at H4;have hπ:=Real.pi_pos;set w:ℂ:=((-(4*Real.pi):ℝ):ℂ) with hw;have Hq:w.re=-(4*Real.pi):=by simp[hw]
 have K5:w.re<0:=by rw[Hq];linarith
 have Hl:Dm (w+2*Real.pi*Aq) w=2*Real.pi:=by
  rw[Ay,B8];simp[BU hπ]
 have hs:=hS u hu him (w':=w+2*Real.pi*Aq) K5
  (by rw[Hl,Hq];linarith);rw[Hl,Hq,hmon w K5] at hs;have H2:2*Real.pi/(- -(4*Real.pi))=1/2:=by field_simp;norm_num
 rw[H2] at hs;set z:=u w with hz;have hy:0< z.im:=him w K5;have Hk:(a:ℝ)*d-b*c=1:=by exact_mod_cast hV
 have hI:(c:ℂ)*z+d≠0:=by
  intro h0;have h1:=A4 Dv h0;have h2:=A4 Fs h0;simp at h1 h2;rcases h1 with h1 | h1
  ·simp[h1] at h2;have:(d:ℤ)=0:=by exact_mod_cast h2
   simp[h1,this] at hV
  ·exact hy.ne' h1
 have HU:((a:ℂ)*z+b)/(c*z+d)-z=-(c*z^2+(d-a)*z-b)/(c*z+d):=by
  rw[Dr hI,Gc,B0 _ hI];ring
 have HL:((a:ℂ)*z+b)/(c*z+d)-conj z =
  (a*z+b-conj z*(c*z+d))/(c*z+d):=by
  rw[Dr hI,Gc,B0 _ hI]
 rw[HU,HL,div_div_div_cancel_right₀ hI,Db,Ge] at hs;have key:=hj a b c d z.re z.im Hk (by exact_mod_cast H4);have hP:‖(c:ℂ)*z^2+(d-a)*z-b‖^2 =
  (c*(z.re^2-z.im^2)+(d-a)*z.re-b)^2+(z.im*(2*c*z.re+d-a))^2:=by
  rw[← AI,BA];simp[GX];ring
 have hQ:‖(a:ℂ)*z+b-conj z*(c*z+d)‖^2 =
  ‖(c:ℂ)*z^2+(d-a)*z-b‖^2+4*z.im^2*(a*d-b*c):=by
  rw[hP,← AI,BA];simp[GX];ring
 rw[Hk] at hQ;have HC:0<‖(a:ℂ)*z+b-conj z*(c*z+d)‖:=by
  have:0<‖(a:ℂ)*z+b-conj z*(c*z+d)‖^2:=by rw[hQ];positivity
  exact AL.mpr λh=>by rw[h] at this;simp at this
 rw[Ec HC] at hs;have Hb:=pow_le_pow_left₀ (A2 _) hs 2;rw[FI,hQ] at Hb;rw[← hP] at key;nlinarith[Ez z.im,Mh hy 2]
lemma hK {f:ℂ× ℂ->ℂ} {p:ℂ× ℂ} {ε M:ℝ} (hε:0<ε)
 (hf:Ac ℂ f (Ah p (2*ε))) (hM:∀ q∈Ah p (2*ε),‖f q‖≤ M) :
 MT (Real.nnabs ((2*M+1)/ε)) f (Ah p ε):=by
 have Q1:0≤ M:=(A2 _).trans (hM p (An (by linarith)));have KQ:∀ x∈Ah p ε,‖fderiv ℂ f x‖≤(2*M+1)/ε:=by
  intro x hx;have h9:Ah x ε⊆Ah p (2*ε):=by
   intro y hy;rw[Ci] at*
   calc Dm y p≤ Dm y x+Dm x p:=FU _ _ _
    _<2*ε:=by linarith
  refine De (hf.mono h9) ?_ hε;intro y hy;rw[Bo,Ay]
  calc ‖f y-f x‖≤‖f y‖+‖f x‖:=By _ _
   _≤2*M+1:=by linarith[hM y (h9 hy),hM x (h9 (An hε))]
 refine (Bk p ε).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℂ) (λx hx=>?_) λx hx=>?_
 ·exact hf.differentiableAt (Ag.mem_nhds (Ar (by linarith) hx))
 ·rw[← NNReal.coe_le_coe,coe_nnnorm,Real.coe_nnabs,EU (by positivity)];exact KQ x hx
lemma h5 {U:Set (ℂ× ℂ)} (hU:Av U) {F:ℂ× ℂ->ℝ->ℂ}
 (H3:AO (λq:(ℂ× ℂ)× ℝ=>F q.1 q.2) (U×ˢ univ))
 (Hm:∀ θ,Ac ℂ (λp=>F p θ) U) (a b:ℝ) :
 Ac ℂ (λp=>∫ θ in a..b,F p θ) U:=by
 intro p hp;obtain ⟨δ,hδ,K3⟩:=CI.mp hU p hp;set ε:=δ/4 with Ho;have hε:0<ε:=by positivity
 have h9:Al p (2*ε)⊆U:=
  (Cj (by rw[Ho];linarith)).trans K3;have KL:Bq (Al p (2*ε)×ˢ uIcc a b):=
  (isCompact_closedBall _ _).prod Nb;obtain ⟨M,hM⟩:=KL.exists_bound_of_continuousOn
  (H3.mono (prod_mono h9 (subset_univ _)));have Hi:∀ q∈U,A0 (F q):=λq hq=>by
  have:AO (λθ:ℝ=>F q θ) univ:=
   H3.comp (f:=λθ:ℝ=>(q,θ)) (by fun_prop) λθ _=>⟨hq,Dn _⟩
  exact Mr.mp this
 have HY:U∈𝓝 p:=hU.mem_nhds hp;have HO:∀ θ,AF (λq=>F q θ) (fderiv ℂ (λq=>F q θ) p) p:=
  λθ=>((Hm θ).differentiableAt HY).hasFDerivAt;have Ha:∀ v:ℂ× ℂ,LU λθ=>fderiv ℂ (λq=>F q θ) p v:=by
  intro v;have HT:BM (λn:ℕ=>p+((n:ℂ))⁻¹•v) EY (𝓝 p):=by
   have h0:BM (λn:ℕ=>((n:ℂ))⁻¹) EY (𝓝 0):=Gu;simpa using D8.add (h0.smul_const v)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (HT.eventually HY);refine measurable_of_tendsto_metrizable
   (f:=λ(n:ℕ) θ=>((n+N:ℕ):ℂ)•(F (p+(((n+N:ℕ):ℂ))⁻¹•v) θ-F p θ))
   (λn=>?_) (ML.mpr λθ=>?_)
  ·exact (((Hi _ (hN _ (MS _ _))).sub (Hi p hp)).const_smul
    (((n+N:ℕ):ℂ))).measurable
  ·have hc:BM (λn:ℕ=>‖((n+N:ℕ):ℂ)‖) EY EY:=by
    simp only[Du];exact Ew.comp (No N)
   exact (HO θ).lim v hc
 have KS:∀ θ,fderiv ℂ (λq=>F q θ) p =
  (fderiv ℂ (λq=>F q θ) p (1,0))•IN ℂ ℂ ℂ+
  (fderiv ℂ (λq=>F q θ) p (0,1))•IM ℂ ℂ ℂ:=by
  intro θ;refine DF λv=>?_;have hv:v=v.1•((1,0):ℂ× ℂ)+v.2•((0,1):ℂ× ℂ):=by ext <;> simp
  have h1:=A4 (fderiv ℂ (λq=>F q θ) p) hv;rw[Gf,BW,BW] at h1;rw[h1];simp[Ct]
 have HD:Dh (λθ=>fderiv ℂ (λq=>F q θ) p)
  (volume.restrict (uIoc a b)):=by
  have:(λθ=>fderiv ℂ (λq=>F q θ) p)=λθ=>
   (fderiv ℂ (λq=>F q θ) p (1,0))•IN ℂ ℂ ℂ+
   (fderiv ℂ (λq=>F q θ) p (0,1))•IM ℂ ℂ ℂ:=funext KS;rw[this];exact ((Ha _).aestronglyMeasurable.smul_const _).add
   ((Ha _).aestronglyMeasurable.smul_const _)
 have Ht:Ah p (2*ε)⊆U:=At.trans h9;have key:=DV
  (𝕜:=ℂ) (μ:=volume) (F:=F) (F':=λθ=>fderiv ℂ (λq=>F q θ) p) (x₀:=p)
  (a:=a) (b:=b) (bound:=λ_=>(2*M+1)/ε) (Aw p hε)
  (C2 HY λq hq=>(Hi q hq).aestronglyMeasurable)
  ((Hi p hp).intervalIntegrable _ _) HD
  (Bc λθ hθ=>?_) (by simp)
  (Bc λθ _=>HO θ)
 ·exact key.2.differentiableAt.differentiableWithinAt
 ·exact hK hε ((Hm θ).mono Ht) λq hq=>
   hM (q,θ) ⟨At hq,Fw hθ⟩
lemma ho {ρ:ℝ} (hρ:0<ρ) {f:ℂ× ℂ->ℂ} {M:ℝ}
 (hf:Ac ℂ f {p | p.1≠0∧‖p.1‖<ρ∧‖p.2‖<ρ})
 (hM:∀ p:ℂ× ℂ,p.1≠0→‖p.1‖<ρ→‖p.2‖<ρ→‖f p‖≤ M) :
 ∃ g:ℂ× ℂ->ℂ,Ac ℂ g {p | ‖p.1‖<ρ/2∧‖p.2‖<ρ}∧
  ∀ p:ℂ× ℂ,p.1≠0→‖p.1‖<ρ/2→‖p.2‖<ρ→ g p=f p:=by
 have hr:0<ρ/2:=by positivity
 set c:ℝ->ℂ:=AV 0 (ρ/2) with hc;have HW:∀ θ,‖c θ‖=ρ/2:=λθ=>by simp[hc,BU hr]
 have Km:∀ θ,c θ≠0:=λθ h=>by
  have:=HW θ;rw[h,BH] at this;linarith
 set U:Set (ℂ× ℂ):={p | ‖p.1‖<ρ/2∧‖p.2‖<ρ} with Ke;have KM:∀ R:ℝ,Av {p:ℂ× ℂ | ‖p.1‖< R}:=λR=>
  BL (B4.comp BF) Ap;have KK:∀ R:ℝ,Av {p:ℂ× ℂ | ‖p.2‖< R}:=λR=>
  BL (B4.comp Be) Ap;have hU:Av U:=(KM _).inter (KK _);have H7:∀ p∈U,∀ θ,c θ-p.1≠0:=by
  intro p hp θ h;have:c θ=p.1:=AQ.mp h;have h1:=hp.1;rw[← this,HW] at h1;exact lt_irrefl _ h1
 have Hz:∀ p∈U,∀ θ,((c θ,p.2):ℂ× ℂ)∈
  {p:ℂ× ℂ | p.1≠0∧‖p.1‖<ρ∧‖p.2‖<ρ}:=
  λp hp θ=>⟨Km θ,by simp only[HW];linarith,hp.2⟩
 have Kr:A0 c:=Eh 0 _;let F:ℂ× ℂ->ℝ->ℂ:=λp θ=>deriv c θ*((c θ-p.1)⁻¹*f (c θ,p.2))
 have KB:A0 (deriv c):=by
  have:deriv c=λθ=>AV 0 (ρ/2) θ*Aq:=funext λθ=>by
   simp[hc,GQ]
  rw[this];exact Kr.mul Ap
 have K6:=h5 hU (F:=F) (by
  refine (KB.comp Be).continuousOn.mul (M9 ?_ ?_)
  ·refine L9 (by fun_prop) λq hq=>H7 q.1 hq.1 q.2
  ·exact hf.continuousOn.comp (f:=λq:(ℂ× ℂ)× ℝ=>(c q.2,q.1.2))
    (by fun_prop) λq hq=>Hz q.1 hq.1 q.2)
  (λθ=>by
   refine (Bt _).mul (FD ?_ ?_)
   ·exact DifferentiableOn.inv (by fun_prop) λq hq=>H7 q hq θ
   ·exact hf.comp (f:=λq:ℂ× ℂ=>(c θ,q.2)) (by fun_prop) λq hq=>Hz q hq θ)
  0 (2*Real.pi)
 refine ⟨λp=>(2*Real.pi*Aq)⁻¹*∫ θ in (0:ℝ)..2*Real.pi,F p θ,
  (Bt _).mul K6,λp KN Kt K9=>?_⟩;set h:ℂ->ℂ:=λz=>f (z,p.2) with hh;have Kp:Ac ℂ h (Ah 0 ρ \ {0}):=by
  refine hf.comp (f:=λz:ℂ=>(z,p.2)) (by fun_prop) λz hz=>⟨hz.2,?_,K9⟩
  simpa using hz.1
 have Hg:=B9 (Aw (0:ℂ) hρ) Kp
  ⟨M,by rintro _ ⟨z,hz,rfl⟩;exact hM (z,p.2) hz.2 (by simpa using hz.1) K9⟩;have Hx:=(Hg.mono (Cj (by linarith:ρ/2<ρ))).circleIntegral_sub_inv_smul
  (w:=p.1) (by simpa using Kt);rw[Function.update_of_ne KN,Ik] at Hx;have K2:∀ θ,F p θ=deriv (AV 0 (ρ/2)) θ•(AV 0 (ρ/2) θ-p.1)⁻¹•
  Function.update h 0 (Ix (𝓝[≠] 0) h) (AV 0 (ρ/2) θ):=by
  intro θ;rw[Function.update_of_ne (Km θ)];simp[F,hh,hc]
 simp only[K2];rw[Hx];have:(2*Real.pi*Aq:ℂ)≠0:=by simp[Real.pi_ne_zero]
 simp only[AH];field_simp;simp[hh]
lemma Hd (g:SL(2,ℤ)) (z:Bj) :
 A7 (g•z)=Cu g z^4*A7 z:=by
 have h:=Cy (Γ:=𝒮ℒ) (k:=4) A7
  (γ:=(g:GL (Fin 2) ℝ)) ⟨g,rfl⟩ z;exact_mod_cast h
lemma H5 (g:SL(2,ℤ)) (z:Bj) :
 AD (g•z)=Cu g z^12*AD z:=by
 have h:=Cy (Γ:=𝒮ℒ) (k:=12) BN
  (γ:=(g:GL (Fin 2) ℝ)) ⟨g,rfl⟩ z;exact_mod_cast h
lemma h7 (g:SL(2,ℤ)) (z:Bj) :
 A7 (g•z)^3*AD z =
  AD (g•z)*A7 z^3:=by
 rw[Hd,H5];ring
lemma h6:∃ Eq Dq:ℂ->ℂ,Ac ℂ Eq (Ah 0 1)∧
 Ac ℂ Dq (Ah 0 1)∧(∀ q∈Ah (0:ℂ) 1,Eq q≠0∨Dq q≠0)∧
 ∀ z:Bj,Eq (Ao (2*Real.pi*Aq*z))=A7 z∧
  Dq (Ao (2*Real.pi*Aq*z))=AD z:=by
 have hq:∀ z:Bj,Function.Periodic.qParam 1 z =
  Ao (2*Real.pi*Aq*z):=λz=>by
  simp[Function.Periodic.qParam]
 have h1:=ER;have hE:∀ z:Bj,Dk 1 A7
  (Ao (2*Real.pi*Aq*z))=A7 z:=λz=>by
  rw[← hq];exact F2 A7 z h1 Br
 have hD:∀ z:Bj,Dk 1 BN
  (Ao (2*Real.pi*Aq*z))=AD z:=λz=>by
  rw[← hq];exact F2 BN z h1 Br
 refine ⟨Dk 1 A7,Dk 1 BN,
  λq hq=>(EV A7 Dj h1
   (by simpa using hq)).differentiableWithinAt,
  λq hq=>(EV BN Dj h1
   (by simpa using hq)).differentiableWithinAt,λq Kv=>?_,λz=>⟨hE z,hD z⟩⟩;rcases eq_or_ne q 0 with rfl | Kj
 ·left;have h0:=Fz (k:=4) (by norm_num) ⟨2,rfl⟩;rw[UpperHalfPlane.qExpansion_coeff] at h0;intro h2;simp only[Nat.factorial_zero,Nat.cast_one,inv_one,CD,iteratedDeriv_zero] at h0;exact Br (h0.symm.trans h2)
 ·right;have him:0<(Function.Periodic.invQParam 1 q).im:=
   Function.Periodic.im_invQParam_pos_of_norm_lt_one Dj (by simpa using Kv) Kj;have Ks:Ao (2*Real.pi*Aq*(⟨_,him⟩:Bj))=q:=by
   rw[← hq];exact Function.Periodic.qParam_right_inv Br Kj
  rw[← Ks,hD];exact AS _
lemma h8 (g:SL(2,ℤ)) (h:(g 0 0+g 1 1)^2=4) :
 ∃ k:SL(2,ℤ),(k⁻¹*g*k) 1 0=0:=by
 have hV:g 0 0*g 1 1-g 0 1*g 1 0=1:=by
  have:=g.det_coe;rwa [D9] at this
 obtain ⟨p,r,KP,HV⟩:∃ p r:ℤ,IsCoprime p r∧
  g 1 0*p^2+(g 1 1-g 0 0)*p*r-g 0 1*r^2=0:=by
  by_cases hc:g 1 0=0
  ·exact ⟨1,0,isCoprime_one_left,by simp[hc]⟩
  ·have h2:2*g 1 0≠0:=B6 Lt hc;set d:=GCDMonoid.gcd (g 0 0-g 1 1) (2*g 1 0) with hd;have K1:d≠0:=gcd_ne_zero_of_right h2;obtain ⟨p,hp⟩:d ∣ g 0 0-g 1 1:=GCDMonoid.gcd_dvd_left _ _;obtain ⟨r,hr⟩:d ∣ 2*g 1 0:=GCDMonoid.gcd_dvd_right _ _;have HA:=isCoprime_div_gcd_div_gcd (p:=g 0 0-g 1 1) h2;rw[← hd,hp,hr,ID _ K1,ID _ K1] at HA;refine ⟨p,r,HA,?_⟩;have:d^2*(g 1 0*p^2+(g 1 1-g 0 0)*p*r-g 0 1*r^2)=0:=by
    have e:d^2*(g 1 0*p^2+(g 1 1-g 0 0)*p*r-g 0 1*r^2) =
     g 1 0*(d*p)^2+(g 1 1-g 0 0)*(d*p)*(d*r)-g 0 1*(d*r)^2:=by ring
    rw[e,← hp,← hr];linear_combination (-g 1 0)*h+4*g 1 0*hV
   exact (Dp.mp this).resolve_left (EK 2 K1)
 obtain ⟨k,KJ,Kn⟩:=KP.exists_SL2_col 0;refine ⟨k,?_⟩;simp only[Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
  Matrix.adjugate_fin_two,M8,Eb,Matrix.of_apply,
  Matrix.cons_val',Ej,Matrix.cons_val_one,Matrix.cons_val_fin_one,KJ,Kn];linear_combination HV
lemma hZ (g:SL(2,ℤ)) (h:(g 0 0+g 1 1)^2<4):g^12=1:=by
 have hV:g 0 0*g 1 1-g 0 1*g 1 0=1:=by
  have:=g.det_coe;rwa [D9] at this
 have hl:-2< g 0 0+g 1 1:=by nlinarith
 have hu:g 0 0+g 1 1<2:=by nlinarith
 obtain ⟨s,hs⟩:∃ s:ℤ,s=g 0 0+g 1 1:=⟨_,rfl⟩
 have Hb:(g:Matrix (Fin 2) (Fin 2) ℤ)^2=s•(g:Matrix (Fin 2) (Fin 2) ℤ)-1:=by
  rw[hs];ext i j;simp only[GX,M8,Eb,Matrix.sub_apply,Matrix.smul_apply,
   AH];fin_cases i <;> fin_cases j <;> simp <;> linarith
 apply CT;rw[Matrix.SpecialLinearGroup.coe_pow];set m:Matrix (Fin 2) (Fin 2) ℤ:=g.1 with hm;have Kl:m^12=((m^2)^3)^2:=by rw[← EL,← EL]
 have H6:s=-1∨s=0∨s=1:=by omega
 have KG:m^6=1∨m^4=1:=by
  rcases H6 with h | h | h <;> rw[h] at Hb
  ·left;have h3:m^3=1:=by
    rw[MZ,Hb];simp only[neg_smul,E1,Gc,neg_mul,CD,← GX,Hb];abel
   rw[show 6=3*2 from rfl,EL,h3,IR]
  ·right;rw[show 4=2*2 from rfl,EL,Hb];simp
  ·left;have h3:m^3=-1:=by
    rw[MZ,Hb];simp only[E1,Gc,CD,← GX,Hb];abel
   rw[show 6=3*2 from rfl,EL,h3];simp
 rcases KG with h | h
 ·rw[show 12=6*2 from rfl,EL,h,IR];rfl
 ·rw[show 12=4*3 from rfl,EL,h,IR];rfl
lemma hA {f:ℂ× ℂ->ℂ} {r:ℝ} (hr:0< r)
 (hf:Ac ℂ f {p | ‖p.1‖< r∧‖p.2‖<2*r})
 (h1:∀ p:ℂ× ℂ,p.1≠0→‖p.1‖< r→‖p.2‖<2*r→‖f p‖<1):‖f (0,0)‖<1:=by
 set u:ℂ->ℂ:=λz=>f (z,0) with hu;have KI:Ac ℂ u (Ah 0 r):=hf.comp (f:=λz:ℂ=>(z,(0:ℂ)))
  (by fun_prop) λz hz=>⟨by simpa using hz,by simp[hr]⟩
 have hb:Ah (0:ℂ) r∈𝓝 (0:ℂ):=Aw _ hr;have Ki:∀ z∈Ah (0:ℂ) r,z≠0→‖u z‖<1:=λz hz h0=>
  h1 (z,0) h0 (by simpa using hz) (by simp[hr]);by_contra H4;push Not at H4;have K8:IsLocalMax (norm∘ u) 0:=by
  filter_upwards[hb] with z hz;rcases eq_or_ne z 0 with rfl | h0
  ·exact E9
  ·exact (Ki z hz h0).le.trans H4
 have KD:=Complex.norm_eventually_eq_of_isLocalMax
  (C2 hb λz hz=>KI.differentiableAt (Ag.mem_nhds hz)) K8;obtain ⟨δ,hδ,HR⟩:=As.mp (KD.and (C2 hb λz hz=>hz));have He:((δ/2:ℝ):ℂ)∈Ah (0:ℂ) δ:=by
  simp[BU hδ];linarith
 have:=HR _ He;have Hj:((δ/2:ℝ):ℂ)≠0:=by
  exact_mod_cast (by positivity:(δ/2:ℝ)≠0)
 have h2:=Ki _ this.2 Hj;rw[this.1] at h2;exact absurd H4 (not_le.mpr h2)
lemma H0 {Φ:ℂ× ℂ->ℂ} (hΦ:Ac ℂ Φ {p | p.1.re<0∧‖p.2‖<1})
 (Hp:∀ w t,w.re<0→‖t‖<1→Φ (w+2*Real.pi*Aq,t)=Φ (w,t)) :
 Ac ℂ (λp:ℂ× ℂ=>Φ (BK p.1,p.2))
  {p | p.1≠0∧‖p.1‖<1∧‖p.2‖<1}∧
 ∀ w t,w.re<0→‖t‖<1→Φ (BK (Ao w),t)=Φ (w,t):=by
 have hn:∀ (n:ℕ) w t,w.re<0→‖t‖<1→Φ (w+n*(2*Real.pi*Aq),t)=Φ (w,t):=by
  intro n;induction n with
  | zero=>intro w t _ _;simp
  | succ n ih=>
    intro w t hw ht
    have:=Hp (w+n*(2*Real.pi*Aq)) t (by simpa using hw) ht
    rw[← ih w t hw ht,← this];congr 2;push_cast;ring
 have hz:∀ (n:ℤ) w t,w.re<0→‖t‖<1→Φ (w+n*(2*Real.pi*Aq),t)=Φ (w,t):=by
  intro n w t hw ht;obtain ⟨m,rfl | rfl⟩:=n.eq_nat_or_neg
  ·exact_mod_cast hn m w t hw ht
  ·have:=hn m (w+((-(m:ℤ):ℤ):ℂ)*(2*Real.pi*Aq)) t (by simpa using hw) ht;rw[← this];congr 2;push_cast;ring
 have HG:∀ a b t,a.re<0→‖t‖<1→ Ao b=Ao a→Φ (b,t)=Φ (a,t):=by
  intro a b t ha ht KA;obtain ⟨n,hn⟩:=DI.mp KA;rw[hn];exact hz n a t ha ht
 refine ⟨?_,λw t hw ht=>HG w _ t hw ht (Ba (Bm w))⟩;rintro ⟨z,t⟩ ⟨He,HQ,ht⟩;simp only at He HQ ht;set L:ℂ->ℂ:=λy=>BK z+BK (y/z) with hL;have KE:L z=BK z:=by simp[hL,Ff He]
 have Ku:Aa ℂ L z:=by
  refine (Ak _).add (Lq (by fun_prop) ?_);simp[Ff He]
 have Kf:∀ y:ℂ,y≠0→‖y‖<1->(BK y).re<0:=λy h0 h1=>by
  rw[CR];exact Real.log_neg (AL.mpr h0) h1
 have hO:Av {p:ℂ× ℂ | p.1.re<0∧‖p.2‖<1}:=
  (BL (Ch.comp BF) Ap).inter
   (BL (B4.comp Be) Ap);have Hu:Aa ℂ Φ (L z,t):=
  hΦ.differentiableAt (hO.mem_nhds ⟨by rw[KE];exact Kf z He HQ,ht⟩);have HN:Aa ℂ (λp:ℂ× ℂ=>Φ (L p.1,p.2)) (z,t):=by
  refine Au (z,t) (g:=Φ) (f:=λp:ℂ× ℂ=>(L p.1,p.2)) Hu ?_;exact (Au (z,t) (g:=L) (f:=EE) Ku CH).prodMk
   Ds
 refine (HN.congr_of_eventuallyEq ?_).differentiableWithinAt;have Ky:Av {p:ℂ× ℂ | p.1≠0∧‖p.1‖<1∧‖p.2‖<1}:=
  (Nu BF Ap).inter
   ((BL (B4.comp BF) Ap).inter
   (BL (B4.comp Be) Ap));filter_upwards[Ky.mem_nhds (show ((z,t):ℂ× ℂ)∈_ from ⟨He,HQ,ht⟩)] with p hp;refine (HG _ _ _ (Kf _ hp.1 hp.2.1) hp.2.2 ?_).symm;rw[hL,En,Ba He,Ba (C7 hp.1 He),
  Ba hp.1];field_simp
lemma H1 {E:Type*} [Am E] [A6 ℂ E] {f g:E->ℂ} {s:Set E}
 (hf:Ac ℂ f s) (hg:Ac ℂ g s) (h:∀ x∈s,g x≠0) :
 Ac ℂ (λx=>f x/g x) s:=by
 simp only[EC];exact hf.mul (hg.inv h)
theorem zH (τ:ℂ->ℂ->ℂ) (g:Matrix.SpecialLinearGroup (Fin 2) ℤ)
 (him:∀ w t,w.re<0→‖t‖<1→0<(τ w t).im)
 (hhol:Ac ℂ (λp:ℂ× ℂ=>τ p.1 p.2) {p | p.1.re<0∧‖p.2‖<1})
 (hmon:∀ w t,w.re<0→‖t‖<1→τ (w+2*Real.pi*Aq) t =
  ((g 0 0:ℂ)*τ w t+(g 0 1:ℂ))/((g 1 0:ℂ)*τ w t+(g 1 1:ℂ))) :
 ∃ ρ:ℝ,0<ρ∧∃ F₀ F₁:ℂ× ℂ->ℂ,
  Ac ℂ F₀ {p | ‖p.1‖<ρ∧‖p.2‖<ρ}∧
  Ac ℂ F₁ {p | ‖p.1‖<ρ∧‖p.2‖<ρ}∧
  (∀ p:ℂ× ℂ,‖p.1‖<ρ→‖p.2‖<ρ→ F₀ p≠0∨F₁ p≠0)∧
  ∀ w t,w.re<0→‖Ao w‖<ρ→‖t‖<ρ→
   F₀ (Ao w,t)*AD (Az (τ w t)) =
   F₁ (Ao w,t)*A7 (Az (τ w t))^3:=by
 set T:ℂ->ℂ→ Bj:=λw t=>Az (τ w t) with HF;have hT:∀ w t,w.re<0→‖t‖<1->(T w t:ℂ)=τ w t:=λw t hw ht=>by
  simp only[HF,Fv (him w t hw ht)]
 have K0:∀ w t,w.re<0→‖t‖<1→ T (w+2*Real.pi*Aq) t=g•T w t:=by
  intro w t hw ht;apply IZ.mpr;rw[hT _ _ (by simpa using hw) ht,hmon w t hw ht,Ca,
   hT w t hw ht];simp
 have hV:g 0 0*g 1 1-g 0 1*g 1 0=1:=by
  have:=g.det_coe;rwa [D9] at this
 have KU:(g 0 0+g 1 1)^2<9:=by
  refine hX (λw=>τ w 0) _ _ _ _ hV ?_ (λw hw=>him w 0 hw (by simp))
   λw hw=>hmon w 0 hw (by simp);exact hhol.comp (f:=λw:ℂ=>(w,(0:ℂ))) (by fun_prop) λw hw=>⟨hw,by simp⟩
 have hO:Av {p:ℂ× ℂ | p.1.re<0∧‖p.2‖<1}:=
  (BL (Ch.comp BF) Ap).inter
   (BL (B4.comp Be) Ap);have HI:∀ {P:ℂ× ℂ→ Prop},(∀ᶠ p in 𝓝 ((0,0):ℂ× ℂ),P p)→
  ∃ ρ:ℝ,0<ρ∧ρ≤1/2∧∀ p:ℂ× ℂ,‖p.1‖<ρ→‖p.2‖<ρ→ P p:=by
  intro P hP;obtain ⟨δ,hδ,h⟩:=As.mp hP;refine ⟨min δ (1/2),by positivity,AM _ _,λp h1 h2=>h p ?_⟩;rw[Ci,Ay,Prod.norm_def];simp only[Prod.fst_sub,Prod.snd_sub,CF];exact max_lt (h1.trans_le (Bg _ _)) (h2.trans_le (Bg _ _))
 have H2:Av {p:ℂ× ℂ | ‖p.1‖<1/2∧‖p.2‖<1}:=
  (BL (B4.comp BF) Ap).inter
   (BL (B4.comp Be) Ap);have Kd:∀ w:ℂ,w.re<0→‖Ao w‖<1:=λw hw=>by
  rw[Bx];exact (by simpa using hw)
 have hY:∀ y:ℂ,y≠0→‖y‖<1->(BK y).re<0:=λy h0 h1=>by
  rw[CR];exact Real.log_neg (AL.mpr h0) h1
 have Hg:∀ Φ:ℂ× ℂ->ℂ,Ac ℂ Φ {p | p.1.re<0∧‖p.2‖<1}→
  (∀ w t,w.re<0→‖t‖<1→Φ (w+2*Real.pi*Aq,t)=Φ (w,t))→
  (∀ w t,w.re<0→‖t‖<1→‖Φ (w,t)‖<1)→
  ∃ G:ℂ× ℂ->ℂ,Ac ℂ G {p | ‖p.1‖<1/2∧‖p.2‖<1}∧‖G (0,0)‖<1∧
   ∀ w t,w.re<0→‖Ao w‖<1/2→‖t‖<1→ G (Ao w,t)=Φ (w,t):=by
  intro Φ hΦ Hp Ka;obtain ⟨hd,hv⟩:=H0 hΦ Hp;obtain ⟨G,hG,Hv⟩:=ho Dj hd (M:=1) λp h0 h1 h2=>
   (Ka _ _ (hY _ h0 h1) h2).le;refine ⟨G,hG,?_,λw t hw Hy ht=>?_⟩
  ·refine hA (r:=1/2) (by norm_num) (by convert hG using 5;norm_num) ?_;intro p h0 h1 h2;have Kb:‖p.2‖<1:=by linarith
   rw[Hv p h0 h1 Kb];exact Ka _ _ (hY _ h0 (by linarith)) Kb
  ·rw[Hv _ (Bm w) Hy ht];exact hv w t hw ht
 have KV:Ac ℂ (λz=>A7 (Az z)) {z | 0< z.im}:=
  FX.mp (Fx A7);have KC:Ac ℂ (λz=>AD (Az z))
  {z | 0< z.im}:=
  FX.mp (Fx BN);have H6:(g 0 0+g 1 1)^2=4∨(g 0 0+g 1 1)^2<4:=by
  have h1:g 0 0+g 1 1<3:=by nlinarith
  have h2:-3< g 0 0+g 1 1:=by nlinarith
  generalize g 0 0+g 1 1=m at h1 h2 ⊢;interval_cases m <;> simp
 rcases H6 with h4 | h4
 ·
  obtain ⟨k,hk⟩:=h8 g h4;set u:SL(2,ℤ):=k⁻¹*g*k with hu;have H9:u 0 0*u 1 1=1:=by
   have:=u.det_coe;rw[D9,hk] at this;linarith
  have KT:∀ w t,w.re<0→‖t‖<1→
   ((k⁻¹•T (w+2*Real.pi*Aq) t:Bj):ℂ) =
    (k⁻¹•T w t:Bj)+(u 0 0*u 0 1:ℤ):=by
   intro w t hw ht;have h1:k⁻¹•T (w+2*Real.pi*Aq) t=u•(k⁻¹•T w t):=by
    rw[K0 w t hw ht,hu];simp only[← FY];congr 1;group
   rw[h1,Ca];have Kk:(u 0 0:ℂ)*(u 1 1:ℂ)=1:=by exact_mod_cast H9
   have Hj:(u 1 1:ℂ)≠0:=right_ne_zero_of_mul_eq_one Kk;have Hb:(u 0 0:ℂ)=u 1 1:=by
    have:u 0 0=u 1 1:=by
     rcases Int.eq_one_or_neg_one_of_mul_eq_one H9 with h | h <;> rw[h] at H9 ⊢ <;> linarith
    exact_mod_cast this
   simp only[hk,algebraMap_int_eq,eq_intCast,Int.cast_zero,Ev,AW,
    D1,Lf,Int.cast_mul];rw[LH Hj];linear_combination ((k⁻¹•T w t:Bj):ℂ)*(Hb)+(-(u 0 1:ℂ))*Kk
  have KF:∀ (m:SL(2,ℤ)) (z:Bj),(m 1 0:ℂ)*z+(m 1 1:ℂ)≠0:=
   λm z=>by
    have:=Dd m z;rw[Cu] at this;simpa using this
  set Φ:ℂ× ℂ->ℂ:=λp=>
   Ao (2*Real.pi*Aq*(k⁻¹•T p.1 p.2:Bj)) with hΦ;have Hu:Ac ℂ Φ {p | p.1.re<0∧‖p.2‖<1}:=by
   have hc:Ac ℂ (λp:ℂ× ℂ=>((k⁻¹•T p.1 p.2:Bj):ℂ))
    {p | p.1.re<0∧‖p.2‖<1}:=by
    have he:∀ p∈{p:ℂ× ℂ | p.1.re<0∧‖p.2‖<1},
     ((k⁻¹•T p.1 p.2:Bj):ℂ) =
     (((k⁻¹) 0 0:ℂ)*τ p.1 p.2+((k⁻¹) 0 1:ℂ)) /
      (((k⁻¹) 1 0:ℂ)*τ p.1 p.2+((k⁻¹) 1 1:ℂ)):=by
     intro p hp;rw[Ca,hT p.1 p.2 hp.1 hp.2];simp
    refine DifferentiableOn.congr ?_ he;refine H1 ((hhol.const_mul _).add_const _) ((hhol.const_mul _).add_const _) λp hp=>?_;have:=KF k⁻¹ (T p.1 p.2);rwa [hT p.1 p.2 hp.1 hp.2] at this
   exact (hc.const_mul _).cexp
  obtain ⟨G,hG,HP,Hv⟩:=Hg Φ Hu (λw t hw ht=>by
   simp only[hΦ];rw[KT w t hw ht,mul_add,En];have:Ao (2*Real.pi*Aq*((u 0 0*u 0 1:ℤ):ℂ))=1:=by
    rw[Ct];exact Gr _
   rw[this,Cv])
   (λw t _ _=>by
    simp only[hΦ];rw[Bx];rw[Real.exp_lt_one_iff];have:=(k⁻¹•T w t).im_pos;simp only[C3,BR,Cz,Cf,DA,
     DB,Complex.re_ofNat,Complex.im_ofNat];have KX:=Real.pi_pos;simp only[Li];ring_nf;nlinarith[Mj KX this])
  obtain ⟨ρ,hρ,HE,HZ⟩:=HI (P:=λp=>‖G p‖<1) (by
   have hc:Aj G (0,0):=(hG.differentiableAt (H2.mem_nhds (by simp))).continuousAt;exact hc.norm.eventually (NP HP))
  obtain ⟨Eq,Dq,hE,hD,Hj,HK⟩:=h6;have h9:{p:ℂ× ℂ | ‖p.1‖<ρ∧‖p.2‖<ρ}⊆{p | ‖p.1‖<1/2∧‖p.2‖<1}:=
   λp hp=>⟨hp.1.trans_le HE,hp.2.trans_le (by linarith)⟩
  have hW:Nh G {p:ℂ× ℂ | ‖p.1‖<ρ∧‖p.2‖<ρ} (Ah 0 1):=
   λp hp=>A1.mpr (HZ p hp.1 hp.2);refine ⟨ρ,hρ,λp=>Eq (G p)^3,λp=>Dq (G p),(hE.comp (hG.mono h9) hW).pow 3,
   hD.comp (hG.mono h9) hW,λp h1 h2=>?_,λw t hw Hy ht=>?_⟩
  ·exact (Hj _ (hW ⟨h1,h2⟩)).imp (EK 3) id
  ·simp only;rw[Hv w t hw (Hy.trans_le HE) (ht.trans_le (by linarith))];simp only[hΦ];rw[(HK _).1,(HK _).2];exact h7 _ _
 ·
  have Kl:=hZ g h4;have KY:∀ (n:ℕ) w t,w.re<0→‖t‖<1→
   T (w+n*(2*Real.pi*Aq)) t=g^n•T w t:=by
   intro n;induction n with
   | zero=>intro w t _ _;simp
   | succ n ih=>
     intro w t hw ht
     have h1:=K0 (w+n*(2*Real.pi*Aq)) t (by simpa using hw) ht
     rw[ih w t hw ht,← FY,← FH] at h1
     rw[← h1];congr 1;push_cast;ring
  have hB:∀ w:ℂ,w.re<0->((12:ℂ)*w).re<0:=λw hw=>by simp;linarith
  have K4:∀ w t,w.re<0→‖t‖<1→τ (12*(w+2*Real.pi*Aq)) t=τ (12*w) t:=by
   intro w t hw ht;have h1:=KY 12 (12*w) t (hB w hw) ht;rw[Kl,E1] at h1;have h2:=A4 (λz:Bj=>(z:ℂ)) h1;rw[hT _ _ (by have:=hB w hw;simpa using this) ht,hT _ _ (hB w hw) ht] at h2;rw[← h2];congr 1;push_cast;ring
  have hI:∀ z:ℂ,0< z.im→ z+Aq≠0:=λz hz h0=>by
   have:=A4 Dv h0;simp at this;linarith
  obtain ⟨G,hG,HP,Hv⟩:=Hg
   (λp=>(τ (12*p.1) p.2-Aq)/(τ (12*p.1) p.2+Aq))
   (by
    have hc:Ac ℂ (λp:ℂ× ℂ=>τ (12*p.1) p.2) {p | p.1.re<0∧‖p.2‖<1}:=
     hhol.comp (f:=λp:ℂ× ℂ=>(12*p.1,p.2)) (by fun_prop) λp hp=>⟨hB _ hp.1,hp.2⟩
    exact H1 (hc.sub_const _) (hc.add_const _) λp hp=>hI _ (him _ _ (hB _ hp.1) hp.2))
   (λw t hw ht=>by simp only[K4 w t hw ht])
   (λw t hw ht=>by
    have hi:=him _ _ (hB w hw) ht;simp only[Db];rw[LG (AL.mpr (hI _ hi)),← NT (A2 _) (A2 _),
     ← AI,← AI,BA,
     BA];simp;nlinarith)
  set cay:ℂ->ℂ:=λc=>Aq*(1+c)/(1-c) with Hw;have Hn:∀ c:ℂ,‖c‖<1->(1:ℂ)-c≠0:=λc hc h0=>by
   rw[← AQ.mp h0,norm_one] at hc;exact lt_irrefl _ hc
  have Hr:0<(cay (G (0,0))).im:=by
   have h1:=Hn _ HP;have h2:‖G (0,0)‖^2<1:=by nlinarith[A2 (G (0,0))]
   rw[← AI,BA] at h2;have h3:0< Di (1-G (0,0)):=Complex.normSq_pos.mpr h1;have h4:(cay (G (0,0))).im =
    (1-((G (0,0)).re*(G (0,0)).re+(G (0,0)).im*(G (0,0)).im)) /
     Di (1-G (0,0)):=by
    simp only[Hw,Complex.div_im];field_simp;simp;ring
   rw[h4];exact div_pos (by linarith) h3
  set J:ℂ->ℂ:=λz=>A7 (Az z)^3 /
   AD (Az z) with hJ;have Kg:Ac ℂ J {z | 0< z.im}:=
   (KV.pow 3).div KC λz _=>AS _;have KO:Av {z:ℂ | 0< z.im}:=BL Ap F1;have H3:Aj (λp=>J (cay (G p))) (0,0):=by
   have c1:Aj G (0,0):=(hG.differentiableAt (H2.mem_nhds (by simp))).continuousAt;have c2:Aj cay (G (0,0)):=
    ContinuousAt.div (by fun_prop) (by fun_prop) (Hn _ HP);have c3:Aj J (cay (G (0,0))):=
    (Kg.differentiableAt (KO.mem_nhds Hr)).continuousAt;exact Bh (f:=λp=>cay (G p)) c3 (Bh (f:=G) c2 c1)
  obtain ⟨ρ₀,H8,Hc,Hf⟩:=HI (P:=λp=>‖J (cay (G p))‖<‖J (cay (G (0,0)))‖+1)
   (H3.norm.eventually (NP (by linarith)));set M:=‖J (cay (G (0,0)))‖+1 with hM;have KZ:∀ w t,w.re<0→‖t‖<ρ₀→‖Ao w‖<ρ₀^12→‖J (τ w t)‖≤ M:=by
   intro w t hw ht Kx;have KW:(w/12).re<0:=by
    have:(w/12).re=w.re/12:=by simp
    rw[this];linarith
   have he:‖Ao (w/12)‖<ρ₀:=by
    refine I3 12 H8.le ?_;rw[← E3,← FS];have Hs:((12:ℕ):ℂ)*(w/12)=w:=by push_cast;ring
    rw[Hs];exact Kx
   have h1:=Hf (Ao (w/12),t) he ht;rw[Hv _ t KW (he.trans_le Hc) (ht.trans_le (by linarith))] at h1;have Hs:(12:ℂ)*(w/12)=w:=by ring
   simp only[Hs] at h1;have hi:=hI _ (him w t hw (ht.trans_le (by linarith)));have K7:cay ((τ w t-Aq)/(τ w t+Aq))=τ w t:=by
    have h2:(1:ℂ)-(τ w t-Aq)/(τ w t+Aq)=2*Aq/(τ w t+Aq):=by
     rw[Dr hi,Gc,B0 _ hi];ring
    have h3:(1:ℂ)+(τ w t-Aq)/(τ w t+Aq)=2*τ w t/(τ w t+Aq):=by
     rw[Dr hi,NG,B0 _ hi];ring
    simp only[Hw];rw[h2,h3];field_simp
   rw[K7] at h1;exact h1.le
  have HM:Ac ℂ (λp:ℂ× ℂ=>J (τ p.1 p.2)) {p | p.1.re<0∧‖p.2‖<1}:=
   Kg.comp hhol λp hp=>him _ _ hp.1 hp.2;obtain ⟨KR,Kq⟩:=H0 HM λw t hw ht=>by
   have h1:=h7 g (T w t);rw[← K0 w t hw ht] at h1;simp only[hJ];exact (F7 (AS _) (AS _)).mpr
    (by rw[h1];ring)
  have HB:0<ρ₀^12:=by positivity
  have Kz:ρ₀^12≤ρ₀:=by
   calc ρ₀^12≤ρ₀^1:=pow_le_pow_of_le_one H8.le (by linarith) (by norm_num)
    _=ρ₀:=pow_one _
  obtain ⟨G2,Kw,HX⟩:=ho HB (M:=M)
   (KR.mono λp hp=>⟨hp.1,hp.2.1.trans_le (by linarith),hp.2.2.trans_le (by linarith)⟩)
   λp h0 h1 h2=>KZ _ _ (hY _ h0 (h1.trans_le (by linarith))) (h2.trans_le Kz)
    (by rwa [Ba h0]);refine ⟨ρ₀^12/2,by positivity,G2,λ_=>1,
   Kw.mono λp hp=>⟨hp.1,hp.2.trans (by linarith)⟩,Bt _,
   λ_ _ _=>G7 Br,λw t hw Hy ht=>?_⟩;have Ko:‖t‖<1:=by linarith
  rw[HX _ (Bm w) Hy (by simp only;linarith)];have:=Kq w t hw Ko;simp only at this ⊢;rw[this,CD];simp only[hJ];exact B0 _ (AS _)
end ModF
end MF
end
export MF (zH)
section
open Set Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate UpperHalfPlane MatrixGroups
namespace MG
section LatticeRel
def HE (w₁ w₂ z:ℂ):Prop:=∃ m n:ℤ,z=m*w₁+n*w₂
lemma HL {w₁ w₂:ℂ} (h:0<(w₂/w₁).im) (z:ℂ) :
 ∃ x y:ℝ,z=x*w₁+y*w₂:=by
 have h1:w₁≠0:=by rintro rfl;simp at h
 refine ⟨(z/w₁).re-(z/w₁).im/(w₂/w₁).im*(w₂/w₁).re,(z/w₁).im/(w₂/w₁).im,?_⟩;have key:z/w₁=(((z/w₁).re-(z/w₁).im/(w₂/w₁).im*(w₂/w₁).re:ℝ):ℂ)+
  (((z/w₁).im/(w₂/w₁).im:ℝ):ℂ)*(w₂/w₁):=by
  apply DG
  ·simp
  ·simp only[Cq,Cf,BR,Cz];field_simp;ring
 have k2:=A4 (λq=>q*w₁) key;simp only[NG,Bw,B0 _ h1] at k2;exact k2
lemma HA {w₁ w₂:ℂ} (h:0<(w₂/w₁).im) {x y:ℝ} (h0:(x:ℂ)*w₁+y*w₂=0) :
 x=0∧y=0:=by
 have h1:w₁≠0:=by rintro rfl;simp at h
 have h2:(x:ℂ)+y*(w₂/w₁)=0:=by
  have:((x:ℂ)+y*(w₂/w₁))*w₁=0:=by
   rw[NG,Bw,B0 _ h1];exact h0
  exact (Dp.1 this).resolve_right h1
 have hy:y=0:=by
  have:=A4 Dv h2;simp only[Cq,Cf,BR,Cz,AW,
   MW,D1,CP] at this;exact (Dp.1 this).resolve_right h.ne'
 subst hy;exact ⟨by simpa using h2,rfl⟩
lemma H6 {w₁ w₂:ℂ} (h:0<(w₂/w₁).im) {m n m' n':ℤ}
 (h0:(m:ℂ)*w₁+n*w₂=m'*w₁+n'*w₂):m=m'∧n=n':=by
 have:=HA h (x:=(m:ℝ)-m') (y:=(n:ℝ)-n') (by
  push_cast;linear_combination h0)
 constructor
 ·have:=this.1;rw[AQ] at this;exact_mod_cast this
 ·have:=this.2;rw[AQ] at this;exact_mod_cast this
lemma Hi {w₁ w₂:ℂ} (h:0<(w₂/w₁).im) :
 ∃ δ > 0,∀ z,HE w₁ w₂ z→‖z‖<δ→ z=0:=by
 have h1:w₁≠0:=by rintro rfl;simp at h
 have Km:0<‖w₁‖:=AL.2 h1;refine ⟨‖w₁‖*min 1 (w₂/w₁).im,by positivity,?_⟩;rintro z ⟨m,n,rfl⟩ hz;have e:(m:ℂ)*w₁+n*w₂=w₁*(m+n*(w₂/w₁)):=by field_simp
 rw[e,Bi] at hz;have Yb:=lt_of_mul_lt_mul_left hz Km.le;have one:∀ k:ℤ,k≠0->(1:ℝ)≤ |(k:ℝ)| :=λk hk=>by
  exact_mod_cast Int.one_le_abs hk
 obtain rfl:n=0:=by
  by_contra hn;have h3:=DU ((m:ℂ)+n*(w₂/w₁));rw[show ((m:ℂ)+n*(w₂/w₁)).im=n*(w₂/w₁).im by simp,NH,BU h] at h3;nlinarith[AM 1 (w₂/w₁).im,one n hn]
 obtain rfl:m=0:=by
  by_contra hm;rw[show ‖(m:ℂ)+((0:ℤ):ℂ)*(w₂/w₁)‖= |(m:ℝ)| by simp] at Yb;linarith[Bg 1 (w₂/w₁).im,one m hm]
 simp
lemma HT {w₁ w₂ a b:ℂ} (ha:HE w₁ w₂ a) (hb:HE w₁ w₂ b):HE w₁ w₂ (a-b):=by
 obtain ⟨m,n,rfl⟩:=ha;obtain ⟨m',n',rfl⟩:=hb;exact ⟨m-m',n-n',by push_cast;ring⟩
lemma Hk {X:Type} [Ad X] [AN X] {p p':ℂ→ X}
 {w₁ w₂ ho hG:ℂ} (h:0<(w₂/w₁).im) (h':0<(hG/ho).im)
 (hp:A0 p) (Qe:A0 p')
 (hl:∀ t t',p t=p t'↔HE w₁ w₂ (t-t')) (KB:∀ t t',p' t=p' t'↔HE ho hG (t-t'))
 (Ho:∀ t,∃ φ:ℂ->ℂ,∀ᶠ u in 𝓝 t,p' (φ u)=p u∧Aa ℂ φ u) :
 ∃ c:ℂ,c≠0∧∀ z,HE w₁ w₂ z↔HE ho hG (c*z):=by
 choose φ hφ using Ho;obtain ⟨δ,hδ,Kx⟩:=Hi h';have KC:∀ (ψ χ:ℂ->ℂ) (t:ℂ),Aa ℂ ψ t→ Aa ℂ χ t→
  (∀ᶠ u in 𝓝 t,HE ho hG (ψ u-χ u))→ deriv ψ t=deriv χ t:=by
  intro ψ χ t hψ hχ hL;have h2:ψ =ᶠ[𝓝 t] λu=>χ u+(ψ t-χ t):=by
   filter_upwards[hL,(hψ.sub hχ).continuousAt.eventually (Aw _ hδ)] with u hu Y4;linear_combination AQ.1 (Kx _ (HT hu hL.self_of_nhds)
    (by simpa[Ay] using Y4))
  rw[h2.deriv_eq,MR]
 let c:ℂ->ℂ:=λt=>deriv (φ t) t;have KP:∀ hM,c =ᶠ[𝓝 hM] deriv (φ hM):=by
  intro hM;filter_upwards[(hφ hM).eventually_nhds] with t ht;refine KC _ _ t (hφ t).self_of_nhds.2 ht.self_of_nhds.2 ?_;filter_upwards[hφ t,ht] with u hu hu';rw[← KB,hu.1,hu'.1]
 have Qu:B5 ℂ c:=λhM=>
  (CM.2
   ((hφ hM).mono λu hu=>hu.2)).deriv.differentiableAt.congr_of_eventuallyEq (KP hM);have KZ:∀ t z,HE w₁ w₂ z→ c (t+z)=c t:=by
  intro t z hz;have h1:=(hφ (t+z)).self_of_nhds.2.hasDerivAt.comp_add_const t z;refine h1.deriv.symm.trans (KC _ _ t h1.differentiableAt (hφ t).self_of_nhds.2 ?_);filter_upwards[((Ei z).tendsto t).eventually (hφ (t+z)),hφ t]
   with u hu hu';rw[← KB,hu.1,hu'.1,hl];simpa using hz
 have Y3:LB (M6 c):=by
  have hK:Bq ((λq:ℝ× ℝ=>c (q.1*w₁+q.2*w₂)) '' (Icc 0 1×ˢ Icc 0 1)):=by
   apply (C0.prod C0).image;exact Qu.continuous.comp (by fun_prop)
  refine hK.isBounded.subset ?_;rintro _ ⟨t,rfl⟩;obtain ⟨x,y,rfl⟩:=HL h t;refine ⟨(CA x,CA y),⟨⟨Dx _,(Dy _).le⟩,
   ⟨Dx _,(Dy _).le⟩⟩,?_⟩;have hx:(x:ℂ)=CA x+(⌊x⌋:ℂ):=by exact_mod_cast (L8 x).symm
  have hy:(y:ℂ)=CA y+(⌊y⌋:ℂ):=by exact_mod_cast (L8 y).symm
  have e3:(x:ℂ)*w₁+y*w₂=((CA x:ℝ)*w₁+(CA y:ℝ)*w₂)+
   ((⌊x⌋:ℂ)*w₁+(⌊y⌋:ℂ)*w₂):=by linear_combination w₁*hx+w₂*hy
  show c ((CA x:ℝ)*w₁+(CA y:ℝ)*w₂)=c (x*w₁+y*w₂);rw[e3,KZ _ _ ⟨⌊x⌋,⌊y⌋,rfl⟩]
 obtain ⟨hW,KI⟩:∃ hW,∀ t,c t=hW:=
  ⟨c 0,λt=>Qu.apply_eq_apply_of_bounded Y3 t 0⟩
 let b:=φ 0 0;have HC:∀ t,p' (hW*t+b)=p t:=by
  have Q6:Av {t | p' (hW*t+b)=p t}:=by
   rw[C5];intro hM KJ;obtain ⟨ε,hε,hb⟩:=As.1 ((hφ hM).and (KP hM));filter_upwards[Aw hM hε] with u hu;have h2:φ hM u-hW*u=φ hM hM-hW*hM:=
    Ag.is_const_of_deriv_eq_zero (Bk hM ε).isPreconnected
     (f:=λu=>φ hM u-hW*u)
     (λu hu=>((hb u hu).1.2.sub (by fun_prop)).differentiableWithinAt)
     (λu hu=>by
      have h1:=(hb u hu).1.2.hasDerivAt;rw[← (hb u hu).2,KI] at h1;simpa using (h1.fun_sub ((Cr u).const_mul hW)).deriv) hu (An hε)
   show p' (hW*u+b)=p u;rw[← (hb u hu).1.1,Mp,KB,
    show φ hM u-(hW*u+b)=φ hM hM-(hW*hM+b) by linear_combination h2,← KB,
    (hφ hM).self_of_nhds.1];exact Eq.symm KJ
  exact G5.1 (G9 ⟨GF (Qe.comp (by fun_prop)) hp,Q6⟩
   ⟨0,by show p' (hW*0+φ 0 0)=p 0;simpa using (hφ 0).self_of_nhds.1⟩)
 refine ⟨hW,?_,λz=>?_⟩
 ·rintro rfl;obtain ⟨r,hr,hd⟩:=Hi h;have h1:p ((r/2:ℝ):ℂ)=p 0:=by rw[← HC,← HC];simp
  have:=hd ((r/2:ℝ):ℂ) (by simpa using (hl _ _).1 h1)
   (by rw[AU,Real.norm_of_nonneg (by positivity)];linarith);exact (Nc hr).ne' (Lg.1 this)
 ·have h1:=hl z 0;rw[← HC,← HC,KB] at h1;simpa using h1.symm
lemma Hq {w₁ w₂ ho hG c:ℂ} (h:0<(w₂/w₁).im) (h':0<(hG/ho).im)
 (hc:c≠0) (hL:∀ z,HE w₁ w₂ z↔HE ho hG (c*z)) :
 ∃ g:SL(2,ℤ),(hG/ho)*((g 1 0:ℂ)*(w₂/w₁)+(g 1 1:ℂ)) =
  (g 0 0:ℂ)*(w₂/w₁)+(g 0 1:ℂ):=by
 have h1:w₁≠0:=by rintro rfl;simp at h
 have Km:ho≠0:=by rintro rfl;simp at h'
 obtain ⟨α,β,e1⟩:=(hL w₁).1 ⟨1,0,by simp⟩;obtain ⟨γ,δ,e2⟩:=(hL w₂).1 ⟨0,1,by simp⟩;obtain ⟨α',β',e1'⟩:=(hL (ho/c)).2 (by
  rw[Bs _ hc];exact ⟨1,0,by simp⟩)
 obtain ⟨γ',δ',e2'⟩:=(hL (hG/c)).2 (by
  rw[Bs _ hc];exact ⟨0,1,by simp⟩)
 rw[LH hc] at e1' e2';have i1:=H6 h' (m:=α'*α+β'*γ) (n:=α'*β+β'*δ) (m':=1) (n':=0) (by
  push_cast;linear_combination -e1'-α'*e1-β'*e2)
 have i2:=H6 h' (m:=γ'*α+δ'*γ) (n:=γ'*β+δ'*δ) (m':=0) (n':=1) (by
  push_cast;linear_combination -e2'-γ'*e1-δ'*e2)
 have HW:(δ'*α'-γ'*β')*(α*δ-β*γ)=1:=by
  linear_combination (γ'*β+δ'*δ)*i1.1-(γ'*α+δ'*γ)*i1.2+i2.2
 have HD:(hG/ho)*((β':ℂ)*(w₂/w₁)+(α':ℂ))=(δ':ℂ)*(w₂/w₁)+(γ':ℂ):=by
  have e3:(β':ℂ)*(w₂/w₁)+(α':ℂ)=ho/(c*w₁):=by
   field_simp;linear_combination -e1'
  have e4:(δ':ℂ)*(w₂/w₁)+(γ':ℂ)=hG/(c*w₁):=by
   field_simp;linear_combination -e2'
  rw[e3,e4];field_simp
 have Q7:0<δ'*α'-γ'*β':=by
  set z:=w₂/w₁;set z':=hG/ho;have K5:=A4 Fs HD;have him:=A4 Dv HD;simp only[C3,BR,CS,Cq,Gb,
   Mf] at K5 him;have key:((δ'*α'-γ'*β':ℤ):ℝ)*z.im =
   z'.im*((β'*z.re+α')^2+(β'*z.im)^2):=by
   push_cast;linear_combination -(β'*z.re+α')*him+(β'*z.im)*K5
  have h5:=nonneg_of_mul_nonneg_left (key.symm ▸ by positivity :
   0≤((δ'*α'-γ'*β':ℤ):ℝ)*z.im) h;exact lt_of_le_of_ne (by exact_mod_cast h5) λh6=>by simp[← h6] at HW
 have Qd:δ'*α'-γ'*β'=1:=Int.eq_one_of_mul_eq_one_right Q7.le HW;refine ⟨⟨!![δ',γ';β',α'],by rw[Matrix.det_fin_two_of];exact Qd⟩,?_⟩;simpa using HD
end LatticeRel
section Continuation
lemma hO (g:SL(2,ℤ)) (z:ℍ) :
 ((g•z:ℍ):ℂ)=((g 0 0:ℂ)*z+(g 0 1:ℂ))/((g 1 0:ℂ)*z+(g 1 1:ℂ)):=by
 rw[Ca];simp
lemma HK (g:SL(2,ℤ)) (z:ℍ):(g 1 0:ℂ)*z+(g 1 1:ℂ)≠0:=by
 have:=Dd (g:GL (Fin 2) ℝ) z;rwa [IB] at this
lemma hS (g:SL(2,ℤ)) (z z':ℍ):z'=g•z↔
 (z':ℂ)*((g 1 0:ℂ)*z+(g 1 1:ℂ))-((g 0 0:ℂ)*z+(g 0 1:ℂ))=0:=by
 rw[IZ,hO,Dr (HK g z),AQ]
lemma Hl {g:SL(2,ℤ)} {z z':ℍ} (h:g•z=z) (h':g•z'=z') (Hf:z≠z') :
 ∀ u:ℍ,g•u=u:=by
 have key:∀ z:ℍ,g•z=z→
  ((g 1 0:ℝ)*(2*z.re)+((g 1 1:ℝ)-g 0 0)=0)∧
  ((g 1 0:ℝ)*(z.re^2+z.im^2)+(g 0 1:ℝ)=0):=by
  intro z hz;have h1:=(hS g z z).1 hz.symm;have K5:=A4 Fs h1;have him:=A4 Dv h1;simp only[CL,Fr,C3,BR,CS,
   Cq,Gb,Mf,UpperHalfPlane.coe_re,
   Li,Complex.zero_re,MW] at K5 him;have e1:(g 1 0:ℝ)*(2*z.re)+((g 1 1:ℝ)-g 0 0)=0:=
   C4 z.im_pos.ne' (by linear_combination him);exact ⟨e1,by linear_combination -K5+z.re*e1⟩
 obtain ⟨a1,a2⟩:=key z h;obtain ⟨b1,b2⟩:=key z' h';have hc:(g 1 0:ℝ)=0:=by
  by_contra hc;have K5:z.re=z'.re:=BT hc (by linarith);have him:z.im^2=z'.im^2:=BT hc (by rw[K5] at a2;linarith);exact Hf (LK (DG K5
   ((sq_eq_sq₀ z.im_pos.le z'.im_pos.le).1 him)))
 rw[hc] at a1 a2;have hb:(g 0 1:ℝ)=0:=by linarith
 intro u;rw[Mp,hS,show (g 1 0:ℂ)=0 by exact_mod_cast hc,
  show (g 1 1:ℂ)=g 0 0 by exact_mod_cast (by linarith:(g 1 1:ℝ)=g 0 0),
  show (g 0 1:ℂ)=0 by exact_mod_cast hb];ring
variable {E:Type*} [Am E] [A6 ℂ E]
lemma H7 {Q:Set E} (hQ:Av Q) (hc:EG ℝ Q) (p x:E) :
 ∃ L:ℂ→ E,B5 ℂ L∧L 0=p∧L 1=x∧Av (L ⁻¹' Q)∧
  BO (L ⁻¹' Q):=by
 have hL:B5 ℂ λζ:ℂ=>p+ζ•(x-p):=by fun_prop
 exact ⟨_,hL,by simp,by simp,hQ.preimage hL.continuous,
  ((hc.translate_preimage_right p).is_linear_preimage (f:=λζ:ℂ=>ζ•(x-p))
   ⟨λ_ _=>add_smul _ _ _,λ_ _=>smul_assoc _ _ _⟩).isPreconnected⟩
lemma hj {Q:Set E} (hQ:Av Q) (hc:EG ℝ Q) {h:E->ℂ}
 (hh:∀ x∈Q,Aa ℂ h x) {q:E} (hq:q∈Q) (h0:h =ᶠ[𝓝 q] 0) :
 ∀ x∈Q,h x=0:=by
 intro x hx;obtain ⟨L,hL,rfl,rfl,KS,Qk⟩:=H7 hQ hc q x;exact (CQ (λζ hζ=>
  ((hh _ hζ).comp ζ (hL ζ)).differentiableWithinAt) KS).eqOn_zero_of_preconnected_of_eventuallyEq_zero
  Qk hq ((hL.continuous.tendsto 0).eventually h0) hx
lemma H5 [CN E] {ι:Type} [Countable ι] {Q:Set E} (hQ:Av Q)
 (hc:EG ℝ Q) (Hf:Q.Nonempty) {h:ι→ E->ℂ}
 (hh:∀ i,∀ x∈Q,Aa ℂ (h i) x) (Hs:∀ x∈Q,∃ i,h i x=0) :
 ∃ i,∀ x∈Q,h i x=0:=by
 have:BX Q:=Hf.to_subtype;have:BaireSpace Q:=hQ.baireSpace;obtain ⟨i,x,hx⟩:=nonempty_interior_of_iUnion_of_closed (f:=λi=>{x:Q | h i x=0})
  (λi=>GF (continuousOn_iff_continuous_domRestrict.1 λx hx=>
   (hh i x hx).continuousAt.continuousWithinAt) Ap)
  (N2 λx=>G4.2 (Hs x x.2));refine ⟨i,hj hQ hc (hh i) x.2 ?_⟩;have h1:=EI.1 hx;rw[← map_nhds_subtype_coe_eq_nhds x.2 (hQ.mem_nhds x.2)];exact h1
lemma Hm [CN E] {Q:Set E} (hQ:Av Q) (hc:EG ℝ Q) (Hf:Q.Nonempty)
 {a b:E→ℍ} (ha:∀ x∈Q,Aa ℂ (λy=>(a y:ℂ)) x)
 (hb:∀ x∈Q,Aa ℂ (λy=>(b y:ℂ)) x)
 (QJ:∀ x∈Q,∃ g:SL(2,ℤ),b x=g•a x) :
 ∃ g:SL(2,ℤ),∀ x∈Q,b x=g•a x:=by
 have:Countable SL(2,ℤ):=Function.Injective.countable
  (f:=λg:SL(2,ℤ)=>(g 0 0,g 0 1,g 1 0,g 1 1)) (λg g' h=>by
   simp only[N3] at h;ext i j;fin_cases i <;> fin_cases j <;> simp[h.1,h.2.1,h.2.2.1,h.2.2.2])
 obtain ⟨g,hg⟩:=H5 (ι:=SL(2,ℤ)) hQ hc Hf
  (h:=λg x=>(b x:ℂ)*((g 1 0:ℂ)*a x+(g 1 1:ℂ))-((g 0 0:ℂ)*a x+(g 0 1:ℂ)))
  (λg x hx=>by have:=ha x hx;have:=hb x hx;fun_prop)
  (λx hx=>by obtain ⟨g,hg⟩:=QJ x hx;exact ⟨g,(hS g _ _).1 hg⟩);exact ⟨g,λx hx=>(hS g _ _).2 (hg x hx)⟩
lemma Hx {a:E→ℍ} {x:E} (g:SL(2,ℤ))
 (ha:Aa ℂ (λy=>(a y:ℂ)) x) :
 Aa ℂ (λy=>((g•a y:ℍ):ℂ)) x:=by
 simp only[hO];have:=HK g (a x);fun_prop (disch:=assumption)
theorem He [CN E] {Q:Set E} (hQ:Av Q) (hc:EG ℝ Q)
 (R:E→ℍ→ Prop) (h0:∀ x a,∀ g:SL(2,ℤ),R x a→ R x (g•a))
 (h1:∀ p∈Q,∃ τ:E→ℍ,∀ᶠ x in 𝓝 p,R x (τ x)∧Aa ℂ (λy=>(τ y:ℂ)) x)
 (h2:∀ x∈Q,∀ a b,R x a→ R x b->∃ g:SL(2,ℤ),b=g•a)
 (h3:∀ p∈Q,∀ τ:E→ℍ,
  (∀ᶠ x in 𝓝 p,R x (τ x)∧Aa ℂ (λy=>(τ y:ℂ)) x)→
  ¬ ∀ᶠ x in 𝓝 p,τ x=τ p) :
 ∃ T:E→ℍ,∀ x∈Q,R x (T x)∧Aa ℂ (λy=>(T y:ℂ)) x:=by
 rcases Q.eq_empty_or_nonempty with rfl | ⟨Kg,HR⟩
 ·exact ⟨λ_=>G3,by simp⟩
 choose τ hτ using λp:Q=>h1 p p.2;choose r hr hb using λp:Q=>Eu.1 (FK (hτ p) (hQ.mem_nhds p.2));replace hτ:=λp x hx=>(@hb p x hx).1;let G:Subgroup (Equiv.Perm ℍ):=(L7 SL(2,ℤ) ℍ).range;let _:Ad G:=⊥;have:Fi G:=⟨rfl⟩
 let O:Q→ Q→ Set E:=λp p'=>Ah p.1 (r p)∩Ah p'.1 (r p');have Qz:∀ p p',Av (O p p'):=λp p'=>Ag.inter Ag;have QW:∀ p p':Q,∃ k:G,∀ y∈O p p',τ p' y=k.1 (τ p y):=by
  intro p p';rcases (O p p').eq_empty_or_nonempty with he | Hf
  ·exact ⟨1,by rw[he];simp⟩
  obtain ⟨g,hg⟩:=Hm (Qz p p') ((Bk _ _).inter (Bk _ _)) Hf (λx hx=>(hτ p x hx.1).2)
   (λx hx=>(hτ p' x hx.2).2)
   (λx hx=>h2 x (hb p hx.1).2 _ _ (hτ p x hx.1).1 (hτ p' x hx.2).1);exact ⟨⟨L7 SL(2,ℤ) ℍ g,g,rfl⟩,λy hy=>hg y hy⟩
 choose c KR using QW;have KL:∀ (p:Q) (U:Set E),Av U→ U⊆Ah p.1 (r p)→ U.Nonempty→
  ∀ k k':G,(∀ y∈U,k.1 (τ p y)=k'.1 (τ p y))→ k=k':=by
  rintro p U hU Qy ⟨u,hu⟩ ⟨_,g,rfl⟩ ⟨_,g',rfl⟩ hk;have QZ:=h3 u (hb p (Qy hu)).2 (τ p) (by
   filter_upwards[Ag.mem_nhds (Qy hu)] with x hx using hτ p x hx)
  have Qw:∀ y∈U,(g'⁻¹*g)•τ p y=τ p y:=λy hy=>by
   rw[FY,MP];exact hk y hy
  obtain ⟨y,QI,hy⟩:∃ y∈U,τ p y≠τ p u:=by
   by_contra KD;push Not at KD;exact QZ (by filter_upwards[hU.mem_nhds hu] with y hy using KD y hy)
  have:=Hl (Qw y QI) (Qw u hu) hy;apply CT;ext1 z;show g•z=g'•z;rw[← MP,← FY];exact this z
 have Hn:∀ p p' p'':Q,∀ x:E,x∈Ah p.1 (r p)→ x∈Ah p'.1 (r p')→
  x∈Ah p''.1 (r p'')→ c p' p''*c p p'=c p p'':=by
  intro p p' p'' x h h' QT;refine KL p (Ah p.1 (r p)∩(O p' p'')) (Ag.inter (Qz _ _))
   AY ⟨x,h,h',QT⟩ _ _ λy hy=>?_;show (c p' p'').1 ((c p p').1 (τ p y))=_;rw[← KR p p' y ⟨hy.1,hy.2.1⟩,← KR p' p'' y hy.2,← KR p p'' y ⟨hy.1,hy.2.2⟩]
 have HZ:∀ p:Q,c p p=1:=λp=>by
  simpa using Hn p p p p.1 (An (hr p)) (An (hr p)) (An (hr p))
 let Z:MV Q Q G:=
  { baseSet:=λp=>GG ⁻¹' Ah p.1 (r p)
    isOpen_baseSet:=λp=>Ag.preimage C6
    indexAt:=id
    mem_baseSet_at:=λp=>An (hr p)
    coordChange:=λp p' _ v=>v*(c p p')⁻¹
    coordChange_self:=λp x _ v=>by simp[HZ p]
    continuousOn_coordChange:=λp p'=>by
     have:A0 λv:G=>v*(c p p')⁻¹:=continuous_of_discreteTopology;exact (this.comp Be).continuousOn
    coordChange_comp:=λp p' p'' x hx v=>by
     rw[Bw,← Lu,Hn p p' p'' x.1 hx.1.1 hx.1.2 hx.2] }
 have Hs:N7 Z.proj:=Iy;have:Mw Q:=hc.contractibleSpace ⟨Kg,HR⟩;have:Iw Q:=by
  let _:A6 ℝ E:=NormedSpace.restrictScalars ℝ ℂ E;exact hQ.locallyPathConnectedSpace
 obtain ⟨e,⟨-,he⟩,-⟩:=Hs.existsUnique_continuousMap_lifts (MJ Q) ⟨Kg,HR⟩
  (⟨⟨Kg,HR⟩,(1:G)⟩:Z.TotalSpace) rfl;have Qv:∀ x,(e x).1=x:=λx=>Fg he x;let v:Q→ G:=λx=>(e x).2
 classical
 let T:E→ℍ:=λx=>if hx:x∈Q then (v ⟨x,hx⟩).1 (τ ⟨x,hx⟩ x) else G3;refine ⟨T,λx hx=>?_⟩;let p:Q:=⟨x,hx⟩
 have Ho:∀ᶠ y in 𝓝 p,v y*(c y p)⁻¹=v p*(c p p)⁻¹:=by
  have Y7:Aj (λy=>(Z.localTriv p (e y)).2) p:=
   BI.comp (((Z.localTriv p).continuousAt (by
    rw[Z.mem_localTriv_source,Qv];exact Z.mem_baseSet_at p)).comp e.continuous.continuousAt)
  have h2:∀ y,(Z.localTriv p (e y)).2=v y*(c y p)⁻¹:=λy=>by
   rw[Z.localTriv_apply];show (show G from (e y).2)*(c (e y).1 p)⁻¹=_;rw[Qv]
  filter_upwards[Y7.eventually (MO {(Z.localTriv p (e p)).2} |>.mem_nhds rfl)]
   with y hy;rw[← h2,← h2];exact hy
 rw[HZ] at Ho;obtain ⟨g,hg⟩:=(v p).2;refine (λhT:∀ᶠ y in 𝓝 x,T y=g•τ p y=>⟨by
  rw[hT.self_of_nhds];exact h0 _ _ _ (hτ p x (An (hr p))).1,
  (Hx g (hτ p x (An (hr p))).2).congr_of_eventuallyEq
   (hT.mono λy hy=>A4 (λz:ℍ=>(z:ℂ)) hy)⟩) ?_
 rw[nhds_subtype_eq_comap,eventually_comap] at Ho;filter_upwards[Ho,hQ.mem_nhds hx,Ag.mem_nhds (An (hr p))]
  with y hy KQ Qg;have h3:=hy ⟨y,KQ⟩ rfl;rw[inv_one,Cv,mul_inv_eq_iff_eq_mul] at h3;show (if hx:y∈Q then (v ⟨y,hx⟩).1 (τ ⟨y,hx⟩ y) else G3)=_;rw[NF KQ,h3];show (v p).1 ((c ⟨y,KQ⟩ p).1 (τ ⟨y,KQ⟩ y))=_;rw[← KR _ _ y ⟨An (hr _),Qg⟩,← hg];rfl
end Continuation
section ModularJ
lemma HU (g:SL(2,ℤ)) (z:ℍ) :
 A7 (g•z)=(Cu g z)^(4:ℤ)*A7 z:=by
 have hg:(g:GL (Fin 2) ℝ)∈𝒮ℒ:=⟨g,rfl⟩
 exact Cy A7 hg z
lemma Ht (g:SL(2,ℤ)) (z:ℍ):AD (g•z) =
 (Cu g z)^(12:ℤ)*AD z:=by
 have hg:(g:GL (Fin 2) ℝ)∈𝒮ℒ:=⟨g,rfl⟩
 exact Cy BN hg z
noncomputable def Jm (z:ℍ):ℂ:=A7 z^3/AD z
lemma Hw (g:SL(2,ℤ)) (z:ℍ):Jm (g•z)=Jm z:=by
 have h:=Dd (g:GL (Fin 2) ℝ) z;have h2:=AS z;rw[Jm,Jm,HU,Ht];have e:(Cu g z)^(12:ℤ)=((Cu g z)^(4:ℤ))^3:=by
  rw[← N9,← zpow_mul];norm_num
 rw[e,FI,mul_div_mul_left _ _ (EK _ (DL _ h))]
lemma Hy (z:ℍ) :
 Aa ℂ (λw:ℂ=>A7 (Az w)) z:=
 FN.1 (Fx A7 z)
lemma Hc (z:ℍ) :
 Aa ℂ (λw:ℂ=>AD (Az w)) z:=
 FN.1 (CuspFormClass.holo BN z)
lemma H8 (z:ℍ) :
 Aa ℂ (λw:ℂ=>Jm (Az w)) z:=by
 refine ((Hy z).pow 3).div (Hc z) ?_;exact AS _
lemma Hj (c:ℂ):¬ ∀ z:ℍ,Jm z=c:=by
 intro h;have h1:∀ z:ℍ,A7 z^3=c*AD z:=λz=>by
  rw[← h z,Jm,B0 _ (AS z)]
 have h2:BM (λz:ℍ=>A7 z^3) I9 (𝓝 0):=by
  simp only[h1];have:BM AD I9 (𝓝 0):=
   ModularForm.discriminant_isZeroAtImInfty;simpa using this.const_mul c
 have h3:UpperHalfPlane.IsZeroAtImInfty (A7:ℍ->ℂ):=by
  show BM _ _ _;rw[tendsto_zero_iff_norm_tendsto_zero] at h2 ⊢;have h4:=(Real.continuous_rpow_const (q:=(1/3:ℝ)) (by norm_num)).tendsto 0 |>.comp h2;refine (h4.congr λz=>?_).trans (by simp);simp only[Function.comp_apply,E3];rw[← Real.rpow_natCast,← Real.rpow_mul (A2 _)];norm_num
 have h5:=UpperHalfPlane.qExpansion_coeff_zero Dj
  (ModularFormClass.analyticAt_cuspFunction_zero A7 Dj ER)
  (SlashInvariantFormClass.periodic_comp_ofComplex A7 ER);rw[h3.valueAtInfty_eq_zero,Fz _ ⟨2,rfl⟩] at h5;exact Br h5
lemma H2 {E:Type*} [Am E] [A6 ℂ E] {Q:Set E}
 (hQ:Av Q) (hc:EG ℝ Q) {τ:E→ℍ}
 (hτ:∀ x∈Q,Aa ℂ (λy=>(τ y:ℂ)) x) {c:ℂ} (hJ:∀ x∈Q,Jm (τ x)=c)
 {p x:E} (hp:p∈Q) (hx:x∈Q):τ x=τ p:=by
 obtain ⟨L,hL,rfl,rfl,KS,Qk⟩:=H7 hQ hc p x;rcases (CQ (f:=λζ=>(τ (L ζ):ℂ)) (λζ hζ=>
  (Au ζ (hτ _ hζ) (hL ζ)).differentiableWithinAt) KS).is_constant_or_isOpen Qk
  with ⟨w,hw⟩ | Q6
 ·exact LK ((hw 1 hx).trans (hw 0 hp).symm)
 ·refine absurd (λz=>?_) (Hj c);have:=hj (E:=ℂ) (Q:={z:ℂ | 0< z.im})
   (h:=λw=>Jm (Az w)-c)
   (BL Ap F1) (convex_halfSpace_im_gt 0)
   (λz hz=>(H8 ⟨z,hz⟩).sub_const c) (q:=(τ (L 0):ℂ)) (τ (L 0)).im_pos (by
    filter_upwards[(Q6 _ Hh KS).mem_nhds ⟨0,hp,rfl⟩] with z hz;obtain ⟨ζ,hζ,rfl⟩:=hz;show Jm (Az _)-c=0;rw[Ea,hJ _ hζ,Cd]) z z.im_pos
  rw[Ea] at this;exact AQ.1 this
end ModularJ
section Misc
lemma H1 {z:ℂ} (hz:0< z.im):(Az z:ℂ)=z:=by
 rw[Fv hz]
end Misc
section Geometry
variable {X S:Type} [Ad X] [Ad S]
 [AN X] [A9 X] [A3 X] [AN S] [A9 S] [A3 S]
 {A:AZ 3 X} {B:AZ 2 S} {r t:ℕ} {Z:X→ Af (r+1)} {W:S→ Af (t+1)}
 {f:X→ S}
noncomputable def Lm (c:Af 2) (ε:ℝ) (x:ℂ× ℂ):Af 2:=
 ![c 0+ε*Ao x.1,c 1+ε*x.2]
lemma Ha (c:Af 2) (ε:ℝ):B5 ℂ (Lm c ε):=by
 refine EP.2 λk=>?_;fin_cases k
 ·show B5 ℂ λx:ℂ× ℂ=>c 0+ε*Ao x.1;fun_prop
 ·show B5 ℂ λx:ℂ× ℂ=>c 1+ε*x.2;fun_prop
lemma HO (c:Af 2) {ε:ℝ} (hε:0<ε) {x:ℂ× ℂ} (h1:x.1.re<0) (h2:‖x.2‖<1) :
 Lm c ε x∈Ah c ε:=by
 rw[Ci,Ih hε];intro k;fin_cases k
 ·show Dm (c 0+ε*Ao x.1) (c 0)<ε;rw[Ay,B8,Bi,Bx,AU,
   Real.norm_of_nonneg hε.le];exact IU hε (by rw[← Real.exp_zero];exact Real.exp_lt_exp.2 h1)
 ·show Dm (c 1+ε*x.2) (c 1)<ε;rw[Ay,B8,Bi,AU,Real.norm_of_nonneg hε.le];exact IU hε h2
lemma HY (c:Af 2) {ε:ℝ} (hε:0<ε) (x:ℂ× ℂ):Lm c ε x 0≠c 0:=by
 show c 0+ε*Ao x.1≠c 0;have:(ε:ℂ)≠0:=by exact_mod_cast hε.ne'
 simp[this,Bm]
lemma hX {c z:Af 2} {ε r:ℝ} (hε:0<ε) (hz:z∈Ah c (ε*r)) (k:Fin 2) :
 ‖(z k-c k)/(ε:ℂ)‖< r:=by
 rw[Db,AU,Real.norm_of_nonneg hε.le,div_lt_iff₀' hε,← Ay];exact (dist_le_pi_dist z c k).trans_lt hz
lemma Hb (c:Af 2) {ε ρ:ℝ} (hε:0<ε) (hρ:ρ≤1) {z:Af 2}
 (hz:z∈Ah c (ε*ρ)) (h0:z 0≠c 0):∃ x:ℂ× ℂ,x.1.re<0∧‖x.2‖<1∧
  Lm c ε x=z∧Ao x.1=(z 0-c 0)/ε∧x.2=(z 1-c 1)/ε:=by
 have Ke:(ε:ℂ)≠0:=by exact_mod_cast hε.ne'
 have hk:=λk=>(hX hε hz k).trans_le hρ;have hu:(z 0-c 0)/ε≠0:=C7 (sub_ne_zero.2 h0) Ke;refine ⟨(BK ((z 0-c 0)/ε),(z 1-c 1)/ε),?_,hk 1,?_,Ba hu,rfl⟩
 ·show (BK _).re<0;rw[CR];exact Real.log_neg (AL.2 hu) (hk 0)
 ·funext k;fin_cases k
  ·show c 0+ε*Ao (BK ((z 0-c 0)/ε))=z 0;rw[Ba hu,Bs _ Ke,DP]
  ·show c 1+ε*((z 1-c 1)/ε)=z 1;rw[Bs _ Ke,DP]
lemma hf {M α:Type*} [Ad M] [Ad α]
 (e:Ai M α) {x:M} (hx:x∈e.source) {V:Set M} (hV:V∈𝓝 x) :
 e.target∩e.symm ⁻¹' V∈𝓝 (e x):=
 FK (e.open_target.mem_nhds (e.map_source hx))
  ((e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx]))
lemma H4 (a:ℂ):Nq {z:Af 2 | z 0≠a}:=
 (dense_compl_singleton a).preimage (isOpenMap_eval 0)
lemma H9 (hPB:Ae B W) (hEll:C9 A B f) {s:S}
 (hs:s∈zY A B f):∃ ε > 0,Ah (B s s) ε⊆(B s).target∧
  ∀ z∈Ah (B s s) ε,z 0≠B s s 0->(B s).symm z∉zY A B f:=by
 obtain ⟨U,Qf,QR,-,hc⟩:∃ U:Set S,Av U∧s∈U∧U⊆(B s).source∧
  ((∀ y∈U,y∈zY A B f↔y=s)∨∀ y∈U,y∈zY A B f↔B s y 0=B s s 0):=
  hEll.2.2.2.2.2 s hs;obtain ⟨ε,hε,h⟩:=Eu.1 (hf (B s) (hPB.1 s) (Qf.mem_nhds QR));refine ⟨ε,hε,λz hz=>(h hz).1,λz hz h0 hD=>h0 ?_⟩;rw[← (B s).right_inv (h hz).1];rcases hc with hc | hc
 ·rw[(hc _ (h hz).2).1 hD]
 ·exact (hc _ (h hz).2).1 hD
lemma HG {E:Type*} [Am E] [A6 ℂ E] {c d:E->ℂ} {x:E}
 (hc:Aa ℂ c x) (hd:Aa ℂ d x) (hx:d x≠0) :
 Aa ℂ (λy=>c y/d y) x:=by
 exact (hc.mul (hd.inv hx)).congr_of_eventuallyEq
  (Bc λy=>by simp[EC])
lemma hI (hPB:Ae B W) {g:S->ℂ} {i k s:S}
 (hi:s∈(B i).source) (hk:s∈(B k).source)
 (hg:Aa ℂ (λz=>g ((B k).symm z)) (B k s)) :
 Aa ℂ (λz=>g ((B i).symm z)) (B i s):=by
 have h1:=hPB.2.1 i k s hi hk;have h2:Aa ℂ (λz=>g ((B k).symm z)) (B k ((B i).symm (B i s))):=by
  rwa [(B i).left_inv hi]
 refine (h2.comp (B i s) h1).congr_of_eventuallyEq ?_;filter_upwards[hf (B i) hi ((B k).open_source.mem_nhds hk)] with z hz;simp[(B k).left_inv hz.2]
lemma hB {g:S->ℂ} {i s:S} (hi:s∈(B i).source)
 (hg:Aa ℂ (λz=>g ((B i).symm z)) (B i s)):Aj g s:=by
 have:=hg.continuousAt.comp ((B i).continuousAt hi);refine this.congr ?_;filter_upwards[(B i).open_source.mem_nhds hi] with y hy;simp[(B i).left_inv hy]
lemma Hg (hPA:Ae A Z) (hPB:Ae B W) {V V':Set S}
 {w₁ w₂ ho hG:S->ℂ} {P P':S->ℂ→ X}
 (hU:zZ A B f V w₁ w₂ P) (Qb:zZ A B f V' ho hG P') {s:S} (hs:s∈V) (Kj:s∈V') :
 ∃ g:SL(2,ℤ),Az (hG s/ho s) =
  g•Az (w₂ s/w₁ s):=by
 obtain ⟨h1,-,-,h4,-,h6,h7,h8,-⟩:=hU;obtain ⟨Km,-,-,-,QD,Y8,QG,-,Y5⟩:=Qb;have hc:∀ {Q:S->ℂ→ X} {V:Set S},(∀ s∈V,∀ t,Aj (λq:S× ℂ=>Q q.1 q.2) (s,t))→
  s∈V→ A0 (Q s):=λhQ hs=>BY.2 λt=>
  (hQ s hs t).comp (Bv.prodMk GR);have hp:=hc h7 hs;have Qe:=hc QG Kj;obtain ⟨c,QS,hL⟩:=Hk (h1 s hs) (Km s Kj) hp Qe (h6 s hs) (Y8 s Kj) (by
  intro t;obtain ⟨t',Y9⟩:=QD s Kj (P s t) (h4 s hs t);obtain ⟨T,-,hT⟩:=Y5 s Kj t';refine ⟨λu=>T (P s u),?_⟩;have KU:=hT.eventually_nhds;rw[Y9] at KU;filter_upwards[hp.continuousAt.eventually KU] with u hu;have hx:=hPA.1 (P s u);have QO:Aa ℂ (λv=>A (P s u) (P s v)) u:=by
   simpa[Function.comp_def,(B s).left_inv (hPB.1 s)] using (h8 s hs u (P s u) hx).comp u
    (Ak (B s s) |>.prodMk CO)
  refine ⟨by simpa only[h4 s hs u] using hu.self_of_nhds.1,(Au
   (g:=λz=>T ((A (P s u)).symm z)) u (hu.self_of_nhds.2 _ hx) QO).congr_of_eventuallyEq ?_⟩;filter_upwards[hp.continuousAt.preimage_mem_nhds ((A (P s u)).open_source.mem_nhds hx)]
   with v hv;simp[(A (P s u)).left_inv hv])
 obtain ⟨g,hg⟩:=Hq (h1 s hs) (Km s Kj) QS hL;refine ⟨g,(hS g _ _).2 ?_⟩;rw[H1 (h1 s hs),H1 (Km s Kj),hg,Cd]
lemma HV (hPB:Ae B W) {D:Set S} (hD:Nq Dᶜ) (J:S->ℂ)
 (U:S→ Set S) (f₀ f₁:S→ S->ℂ) (hU:∀ i,Av (U i)∧i∈U i∧U i⊆(B i).source)
 (HF:∀ i s,s∈U i→ f₀ i s≠0∨f₁ i s≠0)
 (HI:∀ i s,s∈U i→ Aa ℂ (λz=>f₀ i ((B i).symm z)) (B i s))
 (HP:∀ i s,s∈U i→ Aa ℂ (λz=>f₁ i ((B i).symm z)) (B i s))
 (hJ:∀ i s,s∈U i→ s∉D→ f₀ i s=J s*f₁ i s) :
 ∃ h:zU B,h.f₀=f₀∧h.f₁=f₁:=by
 classical
 have hm:∀ i k s,s∈U i∩U k→ f₀ i s*f₁ k s=f₁ i s*f₀ k s:=by
  intro i k s hs;have hW:=λi (h:s∈U i)=>hB ((hU i).2.2 h) (HI i s h);have Ks:=λi (h:s∈U i)=>hB ((hU i).2.2 h) (HP i s h);by_contra Hf;obtain ⟨y,KW,Kf,Ko⟩:=((E6.1 (hD s)).and_eventually
   (((((hW i hs.1).mul (Ks k hs.2)).sub ((Ks i hs.1).mul (hW k hs.2))).eventually_ne
    (sub_ne_zero.2 Hf)).and (((hU i).1.inter (hU k).1).mem_nhds hs))).exists;apply Kf;show f₀ i y*f₁ k y-f₁ i y*f₀ k y=0;rw[hJ i y Ko.1 KW,hJ k y Ko.2 KW];ring
 have hk:∀ i k s,s∈U i∩U k→ f₁ i s=0→ f₁ k s=0:=by
  intro i k s hs h0;rcases HF i s hs.1 with h | h
  ·simpa[h0,h] using hm i k s hs
  ·exact absurd h0 h
 have hn:∀ i s,s∈U i→ f₁ i s=0→ f₀ i s≠0:=λi s hs h0=>
  (HF i s hs).resolve_right (NS.2 h0);let a:S→ S→ S->ℂ:=λi k s=>if f₁ i s=0 then f₀ k s/f₀ i s else f₁ k s/f₁ i s;refine ⟨zU.mk U f₀ f₁ a hU HF HI HP ?_ ?_ ?_ ?_,rfl,rfl⟩ <;> intro i k s hs
 ·simp only[a];split_ifs with h
  ·exact C7 (hn k s hs.2 (hk i k s hs h)) (hn i s hs.1 h)
  ·exact C7 (λh1=>h (hk k i s ⟨hs.2,hs.1⟩ h1)) h
 ·have Qc:=(hU i).2.2 hs.1;have hq:∀ u:S→ S->ℂ,
   (∀ i s,s∈U i→ Aa ℂ (λz=>u i ((B i).symm z)) (B i s))→
   u i s≠0->(∀ y∈U i∩U k,u i y≠0→ a i k y=u k y/u i y)→
   Aa ℂ (λz=>a i k ((B i).symm z)) (B i s):=by
   intro u hu h0 ha;have Qt:u i ((B i).symm (B i s))≠0:=by rwa [(B i).left_inv Qc]
   refine (HG (hI hPB Qc ((hU k).2.2 hs.2) (hu k s hs.2)) (hu i s hs.1)
    Qt).congr_of_eventuallyEq ?_;filter_upwards[hf (B i) Qc (((hU i).1.inter (hU k).1).mem_nhds hs),
    (hu i s hs.1).continuousAt.eventually_ne Qt] with z hz h1 using ha _ hz.2 h1
  by_cases h:f₁ i s=0
  ·refine hq f₀ HI (hn i s hs.1 h) λy hy h1=>?_;simp only[a];split_ifs with h2
   ·rfl
   ·rw[F7 h2 h1];linear_combination hm i k y hy
  ·exact hq f₁ HP h λy hy h1=>Ep h1
 ·simp only[a];split_ifs with h
  ·rw[B0 _ (hn i s hs.1 h)]
  ·rw[CY,Dr h];linear_combination -hm i k s hs
 ·simp only[a];split_ifs with h
  ·rw[h,BG,hk i k s hs h]
  ·rw[B0 _ h]
def Hz (A:AZ 3 X) (B:AZ 2 S) (f:X→ S) (J:S->ℂ):Prop:=
 ∀ y∉zY A B f,∃ V:Set S,Av V∧y∈V∧V⊆(zY A B f)ᶜ∧∃ w₁ w₂ P,
  zZ A B f V w₁ w₂ P∧∀ y'∈V,J y'=Jm (Az (w₂ y'/w₁ y'))
lemma hP (hPB:Ae B W) {V:Set S} {w₁ w₂:S->ℂ} {P:S->ℂ→ X}
 (hU:zZ A B f V w₁ w₂ P) {i y:S} (hy:y∈V) (hi:y∈(B i).source) :
 Aa ℂ (λz=>w₂ ((B i).symm z)/w₁ ((B i).symm z)) (B i y):=by
 have Hf:w₁ y≠0:=λh=>by have:=hU.1 y hy;rw[h,div_zero] at this;simp at this
 exact HG (hI hPB hi (hPB.1 y) (hU.2.2.1 y hy))
  (hI hPB hi (hPB.1 y) (hU.2.1 y hy)) (by simpa only[(B i).left_inv hi] using Hf)
lemma Hp (hPB:Ae B W) {J:S->ℂ} (hJ:Hz A B f J) {y i:S}
 (hy:y∉zY A B f) (hi:y∈(B i).source) :
 Aa ℂ (λz=>J ((B i).symm z)) (B i y):=by
 obtain ⟨V,hV,K3,-,w₁,w₂,P,hU,Kq⟩:=hJ y hy;refine (Au (g:=λw:ℂ=>Jm (Az w)) (B i y)
  (by simp only[(B i).left_inv hi];exact H8 ⟨_,hU.1 y K3⟩)
  (hP hPB hU K3 hi)).congr_of_eventuallyEq ?_;filter_upwards[hf (B i) hi (hV.mem_nhds K3)] with z hz;simp[Kq _ hz.2]
def Ka (A:AZ 3 X) (B:AZ 2 S) (f:X→ S) (y:S) (a:ℍ):Prop:=
 ∃ V:Set S,∃ w₁ w₂:S->ℂ,∃ P:S->ℂ→ X,zZ A B f V w₁ w₂ P∧y∈V∧
  ∃ g:SL(2,ℤ),a=g•Az (w₂ y/w₁ y)
lemma HM {y:S} {a:ℍ} (h:Ka A B f y a) (g:SL(2,ℤ)):Ka A B f y (g•a):=by
 obtain ⟨V,w₁,w₂,P,hU,hy,g',rfl⟩:=h;exact ⟨V,w₁,w₂,P,hU,hy,g*g',by rw[FY]⟩
lemma hY (hPA:Ae A Z) (hPB:Ae B W) {y:S} {a b:ℍ}
 (ha:Ka A B f y a) (hb:Ka A B f y b):∃ g:SL(2,ℤ),b=g•a:=by
 obtain ⟨V,w₁,w₂,P,hU,hy,g,rfl⟩:=ha;obtain ⟨V',ho,hG,P',Qb,Kb,g',rfl⟩:=hb;obtain ⟨k,hk⟩:=Hg hPA hPB hU Qb hy Kb;exact ⟨g'*k*g⁻¹,by rw[hk,FY,FY,Nv]⟩
lemma K7 (hPA:Ae A Z) (hPB:Ae B W) {J:S->ℂ}
 (hJ:Hz A B f J) {y:S} (hy:y∉zY A B f) {a:ℍ} (ha:Ka A B f y a):J y=Jm a:=by
 obtain ⟨V,hV,K3,-,w₁,w₂,P,hU,Kq⟩:=hJ y hy;obtain ⟨g,rfl⟩:=hY hPA hPB ⟨V,w₁,w₂,P,hU,K3,1,(E1 _ _).symm⟩ ha;rw[Hw,Kq y K3]
lemma HN (hPB:Ae B W) {J:S->ℂ} (hJ:Hz A B f J) {y:S}
 (hy:y∉zY A B f):∃ V:Set S,Av V∧y∈V∧∃ τ:S→ℍ,∀ y'∈V,Ka A B f y' (τ y')∧
  ∀ i,y'∈(B i).source→ Aa ℂ (λz=>(τ ((B i).symm z):ℂ)) (B i y'):=by
 obtain ⟨V,hV,K3,-,w₁,w₂,P,hU,-⟩:=hJ y hy;refine ⟨V,hV,K3,λy'=>Az (w₂ y'/w₁ y'),λy' Kb=>
  ⟨⟨V,w₁,w₂,P,hU,Kb,1,(E1 _ _).symm⟩,λi hi=>?_⟩⟩;refine (hP hPB hU Kb hi).congr_of_eventuallyEq ?_;filter_upwards[hf (B i) hi (hV.mem_nhds Kb)] with z hz using H1 (hU.1 _ hz.2)
lemma Hr (hPA:Ae A Z) (hPB:Ae B W)
 {J:S->ℂ} (hJ:Hz A B f J) {s:S} {ε:ℝ} (hε:0<ε)
 (hZ:Ah (B s s) ε⊆(B s).target)
 (HJ:∀ z∈Ah (B s s) ε,z 0≠B s s 0->(B s).symm z∉zY A B f) :
 ∃ ρ > 0,ρ≤ε∧∃ F₀ F₁:Af 2->ℂ,Ac ℂ F₀ (Ah (B s s) ρ)∧
  Ac ℂ F₁ (Ah (B s s) ρ)∧(∀ z∈Ah (B s s) ρ,F₀ z≠0∨F₁ z≠0)∧
  ∀ z∈Ah (B s s) ρ,z 0≠B s s 0→ F₀ z=J ((B s).symm z)*F₁ z:=by
 set c:=B s s;let Φ:ℂ× ℂ→ S:=λx=>(B s).symm (Lm c ε x);let Q:Set (ℂ× ℂ):={w:ℂ | w.re<0}×ˢ Ah 0 1;have KG:Av Q:=(BL Ch Ap).prod Ag;have Qa:EG ℝ Q:=(CZ 0).prod (Bk 0 1);have QF:Q.Nonempty:=⟨(-1,0),by simp[Q]⟩
 have KT:∀ x∈Q,Lm c ε x∈Ah c ε:=λx hx=>HO c hε hx.1 (A1.1 hx.2);have HS:∀ x∈Q,Φ x∉zY A B f:=λx hx=>HJ _ (KT x hx) (HY c hε x);have KF:∀ x∈Q,Φ x∈(B s).source:=λx hx=>(B s).map_target (hZ (KT x hx));have Q3:∀ x∈Q,B s (Φ x)=Lm c ε x:=λx hx=>(B s).right_inv (hZ (KT x hx));have Qi:∀ x∈Q,Aj Φ x:=λx hx=>
  Bh (g:=(B s).symm) (f:=Lm c ε)
   ((B s).continuousAt_symm (hZ (KT x hx))) (Ha c ε).continuous.continuousAt;have Hn:∀ (u:S->ℂ) (x:ℂ× ℂ),x∈Q→
  Aa ℂ (λz=>u ((B s).symm z)) (B s (Φ x))→ Aa ℂ (λy=>u (Φ y)) x:=by
  intro u x hx hu;rw[Q3 x hx] at hu;exact Au (g:=λz=>u ((B s).symm z)) (f:=Lm c ε) x hu (Ha c ε x)
 let R:ℂ× ℂ→ℍ→ Prop:=λx a=>Ka A B f (Φ x) a;have Ky:∀ p∈Q,∃ τ:ℂ× ℂ→ℍ,
  ∀ᶠ x in 𝓝 p,R x (τ x)∧Aa ℂ (λy=>(τ y:ℂ)) x:=by
  intro p hp;obtain ⟨V,hV,QL,τ,hτ⟩:=HN hPB hJ (HS p hp);refine ⟨λx=>τ (Φ x),?_⟩;filter_upwards[(Qi p hp).preimage_mem_nhds (hV.mem_nhds QL),KG.mem_nhds hp] with x Kl Qo;exact ⟨(hτ _ Kl).1,Hn (λy=>(τ y:ℂ)) x Qo ((hτ _ Kl).2 s (KF x Qo))⟩
 by_cases h3:∀ p∈Q,∀ τ:ℂ× ℂ→ℍ,
  (∀ᶠ x in 𝓝 p,R x (τ x)∧Aa ℂ (λy=>(τ y:ℂ)) x)→
  ¬ ∀ᶠ x in 𝓝 p,τ x=τ p
 ·obtain ⟨T,hT⟩:=He KG Qa R (λx a g h=>HM h g) Ky
   (λx _ a b ha hb=>hY hPA hPB ha hb) h3;let sh:ℂ× ℂ->ℂ× ℂ:=λx=>(x.1+2*Real.pi*Aq,x.2)
  have Kr:∀ x∈Q,sh x∈Q:=λx hx=>⟨by simpa[sh] using hx.1,hx.2⟩
  have KE:∀ x,Φ (sh x)=Φ x:=λx=>by
   simp only[Φ,Lm,sh,Complex.exp_periodic x.1]
  have Q0:B5 ℂ sh:=(differentiable_fst.add_const _).prodMk differentiable_snd;obtain ⟨g,hg⟩:=Hm KG Qa QF (a:=T) (b:=λx=>T (sh x))
   (λx hx=>(hT x hx).2)
   (λx hx=>Au (g:=λy=>(T y:ℂ)) (f:=sh) x
    (hT _ (Kr x hx)).2 (Q0 x))
   (λx hx=>hY hPA hPB (hT x hx).1 (by
    have h:=(hT _ (Kr x hx)).1;simp only[R,KE] at h;exact h))
  obtain ⟨ρ',Q9,F₀,F₁,Hv,Hu,HF,hF⟩:=zH (λw t=>(T (w,t):ℂ)) g
   (λw t _ _=>(T (w,t)).im_pos) (λx hx=>
    (hT x ⟨hx.1,A1.2 hx.2⟩).2.differentiableWithinAt)
   (λw t hw ht=>by
    have h:=A4 (λz:ℍ=>(z:ℂ)) (hg (w,t) ⟨hw,A1.2 ht⟩);simp only[hO] at h;exact h)
  let N:Af 2->ℂ× ℂ:=λz=>((z 0-c 0)/ε,(z 1-c 1)/ε)
  have hN:B5 ℂ N:=by
   simp only[N,EC];fun_prop
  have hm:0< min ρ' 1:=Df Q9 Dj;have Kt:∀ z∈Ah c (ε*min ρ' 1),‖(N z).1‖<ρ'∧‖(N z).2‖<ρ':=λz hz=>
   ⟨(hX hε hz 0).trans_le (Bg _ _),(hX hε hz 1).trans_le (Bg _ _)⟩
  refine ⟨ε*min ρ' 1,Mj hε hm,Fk hε.le (AM _ _),
   λz=>F₀ (N z),λz=>F₁ (N z),Hv.comp hN.differentiableOn Kt,
   Hu.comp hN.differentiableOn Kt,λz hz=>HF _ (Kt z hz).1 (Kt z hz).2,?_⟩;intro z hz h0;obtain ⟨⟨w,v⟩,hw,hv,Q2,Y1,QC⟩:=Hb c hε (AM ρ' 1) hz h0;have Qs:N z=(Ao w,v):=D3 Y1.symm QC.symm;have hb:=Kt z hz;rw[Qs] at hb;have key:=hF w v hw hb.1 hb.2;rw[Ea] at key;have QA:J ((B s).symm z)=Jm (T (w,v)):=by
   rw[← Q2];have h:=(⟨hw,A1.2 hv⟩:(w,v)∈Q)
   exact K7 hPA hPB hJ (HS _ h) (hT _ h).1
  show F₀ (N z)=J ((B s).symm z)*F₁ (N z);rw[Qs,QA,Jm,CY,Dr (AS _),key];ring
 ·push Not at h3;obtain ⟨p,hp,τ,hτ,Q1⟩:=h3;have HC:=hj KG Qa (h:=λx=>J (Φ x)-Jm (τ p))
   (λx hx=>(Hn J x hx (Hp hPB hJ (HS x hx) (KF x hx))).sub_const _) hp (by
    filter_upwards[hτ,Q1,KG.mem_nhds hp] with x h1 h2 h4;show J (Φ x)-Jm (τ p)=0;rw[K7 hPA hPB hJ (HS x h4) h1.1,h2,Cd])
  refine ⟨ε,hε,E9,λ_=>Jm (τ p),λ_=>1,Bt _,
   Bt _,λ_ _=>G7 Br,λz hz h0=>?_⟩;obtain ⟨x,KM,KN,Q2,-,-⟩:=Hb c hε E9 (by rwa [Cv]) h0;have h5:=HC x ⟨KM,A1.2 KN⟩;simp only[Φ,Q2] at h5;show Jm (τ p)=J ((B s).symm z)*1;rw[Cv];exact (AQ.1 h5).symm
lemma HB (hPA:Ae A Z) (hPB:Ae B W) (hEll:C9 A B f)
 {J:S->ℂ} (hJ:Hz A B f J) {s:S} (hs:s∈zY A B f) :
 ∃ U:Set S,∃ f₀ f₁:S->ℂ,Av U∧s∈U∧U⊆(B s).source∧
  (∀ y∈U,f₀ y≠0∨f₁ y≠0)∧
  (∀ y∈U,Aa ℂ (λz=>f₀ ((B s).symm z)) (B s y))∧
  (∀ y∈U,Aa ℂ (λz=>f₁ ((B s).symm z)) (B s y))∧
  ∀ y∈U,y∉zY A B f→ f₀ y=J y*f₁ y:=by
 obtain ⟨ε,hε,hZ,HJ⟩:=H9 hPB hEll hs;obtain ⟨ρ,hρ,-,F₀,F₁,Hv,Hu,HF,Y0⟩:=Hr hPA hPB hJ hε hZ HJ;have hd:∀ F:Af 2->ℂ,Ac ℂ F (Ah (B s s) ρ)→
  ∀ y∈(B s).source∩B s ⁻¹' Ah (B s s) ρ,
   Aa ℂ (λz=>F (B s ((B s).symm z))) (B s y):=λF hF y hy=>
  ((hF _ hy.2).differentiableAt (Ag.mem_nhds hy.2)).congr_of_eventuallyEq (by
   filter_upwards[hf (B s) hy.1 univ_mem] with z hz;rw[(B s).right_inv hz.1])
 refine ⟨_,λy=>F₀ (B s y),λy=>F₁ (B s y),(B s).isOpen_inter_preimage Ag,
  ⟨hPB.1 s,An hρ⟩,AY,λy hy=>HF _ hy.2,hd F₀ Hv,hd F₁ Hu,
  λy hy KW=>?_⟩;by_contra Hf;have hn:=Ag.mem_nhds hy.2;have hφ:Aj (λz=>F₀ z-J ((B s).symm z)*F₁ z) (B s y):=
  (Hv.continuousOn.continuousAt hn).sub
   ((Hp hPB hJ KW hy.1).continuousAt.mul (Hu.continuousOn.continuousAt hn));have Q4:F₀ (B s y)-J ((B s).symm (B s y))*F₁ (B s y)≠0:=by
  rw[(B s).left_inv hy.1];exact sub_ne_zero.2 Hf
 obtain ⟨z,h0,h1,hz⟩:=((E6.1 (H4 (B s s 0) (B s y))).and_eventually
  ((hφ.eventually_ne Q4).and hn)).exists;exact h1 (AQ.2 (Y0 z hz h0))
lemma H3 (hPB:Ae B W) (hEll:C9 A B f) {x:S}
 (hx:x∈zY A B f):∃ N:Set S,Av N∧x∈N∧BO (N \ zY A B f):=by
 obtain ⟨ε,hε,hZ,HJ⟩:=H9 hPB hEll hx;refine ⟨_,(B x).isOpen_inter_preimage Ag,⟨hPB.1 x,An hε⟩,?_⟩;have hb:∀ p∈{w:ℂ | w.re<0}×ˢ Ah (0:ℂ) 1,Lm (B x x) ε p∈Ah (B x x) ε:=
  λp hp=>HO _ hε hp.1 (by simpa using hp.2);refine (((CZ 0).prod (Bk (0:ℂ) 1)).isPreconnected.image _
  ((B x).continuousOn_symm.comp (Ha (B x x) ε).continuous.continuousOn
   λp hp=>hZ (hb p hp))).subset_closure ?_ ?_
 ·rintro _ ⟨p,hp,rfl⟩;have h:=hb p hp;exact ⟨⟨(B x).map_target (hZ h),by
   simpa[(B x).right_inv (hZ h)] using h⟩,HJ _ h (HY _ hε p)⟩
 ·rintro y ⟨⟨Qm,Qg⟩,-⟩;have h2:=mem_closure_image ((B x).continuousAt_symm ((B x).map_source Qm))
   ((H4 (B x x 0)).open_subset_closure_inter Ag Qg);rw[(B x).left_inv Qm] at h2;refine IY ?_ h2;rintro _ ⟨z,⟨hz,h0⟩,rfl⟩;obtain ⟨p,QX,QV,rfl,-⟩:=Hb (B x x) hε E9 (by rwa [Cv]) h0;exact ⟨p,⟨QX,by simpa using QV⟩,rfl⟩
lemma H0 (hPB:Ae B W) (hEll:C9 A B f)
 (K0:Av (zY A B f)ᶜ):BO (zY A B f)ᶜ:=by
 have hD:Nq (zY A B f)ᶜ:=hEll.2.2.2.1;intro u v hu hv Hs QN HF;by_contra Hf;set Ki:=(zY A B f)ᶜ∩u;set K8:=(zY A B f)ᶜ∩v;have KP:univ⊆DO Ki∪DO K8:=by
  rw[← Ny,← Ly,Lz.2 Hs,hD.closure_eq]
 obtain ⟨x,-,KM,KN⟩:=Iu.1 (Ey (α:=S))
  (DO Ki) (DO K8) Fe Fe KP
  ⟨_,Dn _,CB QN.some_mem⟩ ⟨_,Dn _,CB HF.some_mem⟩;by_cases KV:x∈zY A B f
 ·obtain ⟨N,Kc,Qr,QB⟩:=H3 hPB hEll KV;obtain ⟨Ql,Kd,K6⟩:=mem_closure_iff.1 KM N Kc Qr;obtain ⟨Q5,K9,K1⟩:=mem_closure_iff.1 KN N Kc Qr;obtain ⟨y,hy,QM,QU⟩:=QB u v hu hv (λy hy=>Hs hy.2)
   ⟨Ql,⟨Kd,K6.1⟩,K6.2⟩ ⟨Q5,⟨K9,K1.1⟩,K1.2⟩;exact Hf ⟨y,hy.2,QM,QU⟩
 ·rcases Hs KV with h | h
  ·obtain ⟨y,Kf,Ko⟩:=mem_closure_iff.1 KN Ki (K0.inter hu) ⟨KV,h⟩;exact Hf ⟨y,Kf.1,Kf.2,Ko.2⟩
  ·obtain ⟨y,Kf,Ko⟩:=mem_closure_iff.1 KM K8 (K0.inter hv) ⟨KV,h⟩;exact Hf ⟨y,Kf.1,Ko.2,Kf.2⟩
lemma Hd (hPA:Ae A Z) (hPB:Ae B W) (hEll:C9 A B f)
 {V:Set S} (hV:Av V) {w₁ w₂:S->ℂ} {P:S->ℂ→ X} (hU:zZ A B f V w₁ w₂ P)
 {τ₀:ℍ} {g:SL(2,ℤ)} (hg:∀ y∈V,Az (w₂ y/w₁ y)=g•τ₀) :
 ∃ P',zZ A B f V (λ_=>1) (λ_=>(τ₀:ℂ)) P':=by
 classical
 obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩:=hU;set d:ℂ:=(g 1 0:ℂ)*τ₀+(g 1 1:ℂ) with hd;have Kp:d≠0:=by
  have:=Dd (g:GL (Fin 2) ℝ) τ₀;rwa [IB] at this
 have Qp:∀ y∈V,w₁ y≠0:=λy hy h=>by
  have:=h1 y hy;rw[h,div_zero] at this;simp at this
 have HW:(g 0 0:ℂ)*g 1 1-g 0 1*g 1 0=1:=by
  have:=g.det_coe;rw[D9] at this;exact_mod_cast this
 let κ:S->ℂ:=λy=>w₁ y/d;have HQ:∀ y∈V,κ y≠0:=λy hy=>C7 (Qp y hy) Kp;have KX:∀ y∈V,Aj κ y:=λy hy=>
  (hB (hPB.1 y) (h2 y hy)).div_const d;refine ⟨λy u=>P y (κ y*u),λy hy=>by simpa using τ₀.im_pos,
  λ_ _=>Ak _,λ_ _=>Ak _,
  λy hy u=>h4 y hy _,λy hy x hx=>?_,λy hy u u'=>?_,λy hy u=>?_,
  λy hy u i hi=>?_,λy hy u=>?_⟩
 ·obtain ⟨KY,KK⟩:=h5 y hy x hx;exact ⟨KY/κ y,by simp only[Bs _ (HQ y hy),KK]⟩
 ·rw[h6 y hy];have k1:w₁ y=κ y*d:=(B0 _ Kp).symm;have k2:w₂ y=κ y*((g 0 0:ℂ)*τ₀+(g 0 1:ℂ)):=by
   have e:=A4 (λz:ℍ=>(z:ℂ)) (hg y hy);simp only[H1 (h1 y hy)] at e;rw[hO,F7 (Qp y hy) Kp] at e;show _=w₁ y/d*_;rw[CY,Dr Kp];linear_combination e
  constructor
  ·rintro ⟨m,n,Qj⟩;refine ⟨m*g 1 1+n*g 0 1,m*g 1 0+n*g 0 0,BT (HQ y hy) ?_⟩;push_cast;linear_combination Qj+m*k1+n*k2
  ·rintro ⟨m,n,Qj⟩;refine ⟨g 0 0*m-g 0 1*n,-(g 1 0)*m+g 1 1*n,?_⟩;push_cast;linear_combination κ y*Qj-(g 0 0*m-g 0 1*n:ℂ)*k1 -
    (-(g 1 0)*m+g 1 1*n:ℂ)*k2-κ y*(m+n*τ₀)*HW
 ·exact Bh (f:=λq:S× ℂ=>(q.1,κ q.1*q.2))
   (g:=λq:S× ℂ=>P q.1 q.2) (h7 y hy (κ y*u)) (Bp.prodMk
    ((Bh (g:=κ) (f:=EE) (x:=(y,u)) (KX y hy) Bp).mul
     BI))
 ·have QQ:Aa ℂ (λq:Af 2× ℂ=>κ ((B y).symm q.1)) (B y y,u):=
   Au (g:=λz=>κ ((B y).symm z)) (f:=λq:Af 2× ℂ=>q.1)
    (B y y,u) (HG (h2 y hy) (Ak d) Kp) CH;exact Au (g:=λq:Af 2× ℂ=>A i (P ((B y).symm q.1) q.2))
   (f:=λq:Af 2× ℂ=>(q.1,κ ((B y).symm q.1)*q.2)) (B y y,u)
   (by simpa only[(B y).left_inv (hPB.1 y)] using h8 y hy (κ y*u) i hi)
   (CH.prodMk (QQ.mul Ds))
 ·obtain ⟨T,QK,KU⟩:=h9 y hy (κ y*u);refine ⟨λx=>T x/κ (f x),?_,?_⟩
  ·simp only[QK,h4 y hy];exact mul_div_cancel_left₀ _ (HQ y hy)
  have QE:∀ᶠ x in 𝓝 (P y (κ y*u)),f x∈V:=
   hEll.1.continuousAt.preimage_mem_nhds (by rw[h4 y hy];exact hV.mem_nhds hy);filter_upwards[KU,QE] with x hx Kl;refine ⟨by simp only[Bs _ (HQ _ Kl)];exact hx.1,λi hi=>?_⟩;have Qx:=hPB.1 (f x);have hA:=(A i).left_inv hi;have Ya:Aa ℂ (λz=>w₁ ((B (f x)).symm z))
   ((λz=>B (f x) (f ((A i).symm z))) (A i x)):=by
   simp only[hA];exact h2 _ Kl
  refine HG (hx.2 i hi) (HG ((Ya.comp (A i x) (hEll.2.2.1 i (f x) x hi
   Qx)).congr_of_eventuallyEq ?_) (Ak d) Kp) (by rw[hA];exact HQ _ Kl);filter_upwards[hf (A i) hi (hEll.1.continuousAt.preimage_mem_nhds
   ((B (f x)).open_source.mem_nhds Qx))] with z hz;simp[(B (f x)).left_inv hz.2]
theorem zL (hPA:Ae A Z) (hPB:Ae B W)
 (hEll:C9 A B f) (hconst:∀ h:zU B,h.z0) :
 ∃ τ:ℂ,0<τ.im∧∀ s₀,s₀∉zY A B f->∃ V:Set S,Av V∧s₀∈V∧
  V⊆(zY A B f)ᶜ∧∃ P,zZ A B f V (λ_=>1) (λ_=>τ) P:=by
 classical
 set D:=zY A B f with Qn;have Qq:Nq Dᶜ:=hEll.2.2.2.1;have:BX X:=inferInstance;have hU:=λs₀ (h:s₀∉D)=>zK hPA hPB hEll h;choose! V Kv Kn Kk w₁ w₂ P hU using hU;let τ:S→ S→ℍ:=λs y=>Az (w₂ s y/w₁ s y);let J:S->ℂ:=λs=>Jm (τ s s);have HD:∀ s y,s∉D→ y∈V s->∃ g:SL(2,ℤ),τ y y=g•τ s y:=λs y hs hy=>
  Hg hPA hPB (hU s hs) (hU y (Kk s hs hy)) hy (Kn y (Kk s hs hy));have Kq:∀ s y,s∉D→ y∈V s→ J y=Jm (τ s y):=by
  intro s y hs hy;obtain ⟨g,hg⟩:=HD s y hs hy;simp only[J,hg,Hw]
 have K2:Hz A B f J:=λy hy=>
  ⟨V y,Kv y hy,Kn y hy,Kk y hy,w₁ y,w₂ y,P y,hU y hy,λy' Kb=>Kq y y' hy Kb⟩
 have Y6:∀ s₁ s₂,s₁∉D→ s₂∉D→ J s₁=J s₂:=by
  have Kz:=λi=>if hi:i∈D then HB hPA hPB hEll K2 hi
   else by exact ⟨V i∩(B i).source,J,λ_=>1,(Kv i hi).inter (B i).open_source,
    ⟨Kn i hi,hPB.1 i⟩,DQ,λ_ _=>G7 Br,
    λy hy=>Hp hPB K2 (Kk i hi hy.1) hy.2,λ_ _=>Ak _,
    λ_ _ _=>(Cv _).symm⟩
  choose U f₀ f₁ Qf Ku Y2 HF HI HP hJ using Kz;obtain ⟨h,KA,Kw⟩:=HV hPB Qq J U f₀ f₁ (λi=>⟨Qf i,Ku i,Y2 i⟩) HF HI HP hJ;intro s₁ s₂ HX K4;have key:=hconst h s₁ s₂;rw[KA,Kw] at key;have hn:∀ s,s∉D→ f₁ s s≠0:=λs hs h0=>by
   have:=hJ s s (Ku s) hs;rcases HF s s (Ku s) with h' | h' <;> simp_all
  rw[hJ s₁ s₁ (Ku s₁) HX,hJ s₂ s₂ (Ku s₂) K4] at key;apply C4 (B6 (hn s₁ HX) (hn s₂ K4));linear_combination key
 have Ho:∀ s,s∉D->∃ N:Set S,Av N∧s∈N∧N⊆V s∧∀ y∈N,τ s y=τ s s:=by
  intro s hs;obtain ⟨ε,hε,h⟩:=Eu.1
   (hf (B s) (hPB.1 s) ((Kv s hs).mem_nhds (Kn s hs)));refine ⟨(B s).source∩B s ⁻¹' Ah (B s s) ε∩V s,
   ((B s).isOpen_inter_preimage Ag).inter (Kv s hs),
   ⟨⟨hPB.1 s,An hε⟩,Kn s hs⟩,DQ,λy hy=>?_⟩;simpa only[(B s).left_inv hy.1.1,(B s).left_inv (hPB.1 s)] using
   H2 (τ:=λz=>τ s ((B s).symm z)) (c:=J s) Ag (Bk _ _)
    (λx hx=>by
     have hd:=hP hPB (hU s hs) (h hx).2 ((B s).map_target (h hx).1);rw[(B s).right_inv (h hx).1] at hd;refine hd.congr_of_eventuallyEq ?_;filter_upwards[Ag.mem_nhds hx] with z hz using H1 ((hU s hs).1 _ (h hz).2))
    (λx hx=>by
     rw[← Kq s _ hs (h hx).2];exact Y6 _ _ (Kk s hs (h hx).2) hs)
    (An hε) hy.1.2
 obtain ⟨s₀,hs₀⟩:=Qq.nonempty;refine ⟨τ s₀ s₀,(τ s₀ s₀).im_pos,λs hs=>?_⟩;obtain ⟨N,Kc,Q8,KO,hN⟩:=Ho s hs;obtain ⟨g,hg⟩:=(H0 hPB hEll (isOpen_iff_forall_mem_open.2 λs hs=>
  ⟨V s,Kk s hs,Kv s hs,Kn s hs⟩)).induction₂ (λx y=>∃ g:SL(2,ℤ),τ y y=g•τ x x)
  (λx hx=>by
   obtain ⟨N,Kc,Q8,KO,hN⟩:=Ho x hx;filter_upwards[A5 (Kc.mem_nhds Q8)] with y hy;have:=HD x y hx (KO hy);rwa [hN y hy] at this)
  (λx y z _ _ _ ⟨g,hg⟩ ⟨g',QY⟩=>⟨g'*g,by rw[QY,hg,FY]⟩)
  (λx y _ _ ⟨g,hg⟩=>⟨g⁻¹,by rw[hg,Nv]⟩) hs₀ hs
 have QP:zZ A B f N (w₁ s) (w₂ s) (P s):=by
  refine FL ?_ (FL ?_ (FL ?_ (FL ?_ (FL ?_ (FL ?_ (FL ?_
   (FL ?_ ?_))))))) (hU s hs) <;> exact λh y hy=>h y (KO hy)
 exact ⟨N,Kc,Q8,KO.trans (Kk s hs),Hd hPA hPB hEll Kc QP
  λy hy=>(hN y hy).trans hg⟩
end Geometry
end MG
end
export MG (zL)
section
open Set Filter Topology Metric
open scoped ContDiff
namespace MH
section TorusExt
open Complex (exp log)
section
open PeriodPair
variable (L:LN)
lemma H4 (e:ℂ) {x:ℂ} (hx:x∈L.lattice) :
 BD (λz=>℘[L] z-e) x=-2:=by
 have h1:=L.order_weierstrassP x hx;exact (meromorphicOrderAt_add_eq_left_of_lt (f₂:=λ_=>-e) Dw.meromorphicAt
  (h1 ▸ Ib (by decide) (AnalyticAt.meromorphicOrderAt_nonneg Dw))).trans h1
lemma ht (e:ℂ):N5 (λz=>℘[L] z-e) univ:=
 λx _=>(L.meromorphic_weierstrassP x).sub Dw.meromorphicAt
lemma hD (e x:ℂ):BD (λz=>℘[L] z-e) x≠⊤:=by
 refine (ht L e).meromorphicOrderAt_ne_top_of_isPreconnected (x:=0) Ey
  trivial trivial ?_;rw[H4 L e L.lattice.zero_mem];exact WithTop.coe_ne_top (a:=(-2:ℤ))
lemma Hd {w u:ℂ} (hw:w∈L.lattice) (h2:w/2∉L.lattice)
 (hu:u∉L.lattice) (h:℘[L] u=℘[L] (w/2)):u-w/2∈L.lattice:=by
 by_contra Ho;let k:ℂ->ℂ:=λz=>℘[L] z-℘[L] (w/2);let k2:ℂ->ℂ:=λz=>k (z-w/2);have hA:∀ x∉L.lattice,Mg ℂ k x:=λx hx=>
  (L.analyticOnNhd_weierstrassP x hx).sub Dw;have hd:∀ x,x-w/2∈L.lattice→2≤ BD k x:=by
  intro x hx;have hA:=hA x λhc=>h2 (by simpa using sub_mem hc hx);have h3:=L.derivWeierstrassP_sub_coe (w/2) ⟨w,hw⟩;simp only[show w/2-w=-(w/2) by ring,L.derivWeierstrassP_neg] at h3;have h4:℘'[L] x=℘'[L] (w/2):=by simpa using L.derivWeierstrassP_add_coe (w/2) ⟨_,hx⟩
  have h5:=(natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA (n:=2)).2 λi hi=>by
   interval_cases i
   ·simpa[k,AQ] using L.weierstrassP_add_coe (w/2) ⟨_,hx⟩
   ·rw[iteratedDeriv_one,deriv_sub_const,L.deriv_weierstrassP,h4];exact self_eq_neg.1 h3.symm
  rw[hA.meromorphicOrderAt_eq];exact ENat.monotone_map_iff.2 Nat.mono_cast h5
 have hM:N5 (k*k2) univ:=λx _=>(ht L _ x trivial).mul
  ((ht L _ (x-w/2) trivial).comp_analyticAt (g:=(·-w/2)) (by fun_prop));have Hw:∀ x,BD (k*k2) x =
  BD k x+BD k (x-w/2):=λx=>
  (meromorphicOrderAt_mul (ht L _ x trivial) ((ht L _ (x-w/2) trivial).comp_analyticAt
   (g:=(·-w/2)) (by fun_prop))).trans
   (A4 _ (meromorphicOrderAt_comp_sub_const_eq_meromorphicOrderAt (f:=k)));have Ku:∀ x,0≤ BD (k*k2) x:=by
  intro x;rw[Hw];by_cases hx:x∈L.lattice
  ·rw[show BD k x=-2 from H4 L _ hx];exact (by decide:(0:NI ℤ)=-2+2).le.trans
    (ED E9 (hd _ (by simpa[NA] using sub_mem hx hw)))
  by_cases Hr:x-w/2∈L.lattice
  ·rw[show BD k (x-w/2)=-2 from H4 L _ Hr];exact (by decide:(0:NI ℤ)=2+-2).le.trans (ED (hd x Hr) E9)
  ·exact add_nonneg (hA x hx).meromorphicOrderAt_nonneg (hA _ Hr).meromorphicOrderAt_nonneg
 let H:=toMeromorphicNFOn (k*k2) univ;have HI:B5 ℂ H:=λx=>by
  refine ((meromorphicNFOn_toMeromorphicNFOn _ univ
   trivial).meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_).differentiableAt;rw[meromorphicOrderAt_toMeromorphicNFOn hM trivial];exact Ku x
 have HR:∀ x,H =ᶠ[𝓝[≠] x] k*k2:=λx=>hM.toMeromorphicNFOn_eq_self_on_nhdsNE trivial;have key:∀ x f,Aj f x→ f =ᶠ[𝓝[≠] x] k*k2→ H x=f x:=λx f hf Km=>
  ((HI.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hf).1
   ((HR x).trans Km.symm)).self_of_nhds;have HV:=(IsZLattice.isCompact_range_of_periodic L.lattice _ HI.continuous λz l hl=>by
  refine (key z (λy=>H (y+l)) (HI.continuous.comp (Ei l)).continuousAt ?_).symm;have h4:BM (·+l) (𝓝[≠] z) (𝓝[≠] (z+l)):=
   (Ei l).continuousAt.continuousWithinAt.tendsto_nhdsWithin λy hy=>by
    simpa using hy
  filter_upwards[h4.eventually (HR (z+l))] with y hy;have h5:=L.weierstrassP_add_coe y ⟨l,hl⟩;have h6:=L.weierstrassP_add_coe (y-w/2) ⟨l,hl⟩;simp only at h5 h6;simp only[hy,k2,k,NK,h5,LI,h6]).isBounded
 have Ki:H u=0:=(key u _ ((hA u hu).mul ((hA _ Ho).fun_comp (f:=(·-w/2))
  (by fun_prop))).continuousAt EventuallyEq.rfl).trans (by simp[k,h]);have h7:BD (k*k2) 0=⊤:=by
  rw[meromorphicOrderAt_eq_top_iff];filter_upwards[HR 0] with y hy;rw[← hy,HI.apply_eq_apply_of_bounded HV y u,Ki]
 rw[Hw] at h7;exact (WithTop.add_eq_top.1 h7).elim (hD L _ _) (hD L _ _)
lemma H3 (c:ℂ) (Hg:ℝ) :
 ∃ r,Hg< r∧∀ u:ℂ,‖u‖=r→ u∉L.lattice∧℘[L] u≠c:=by
 by_contra! Hn;let S:Set ℂ:={u | u∉L.lattice→℘[L] u=c}∩Al 0 (Hg+1);have HT:S.Infinite:=λHX=>(Ioo_infinite (E8 Hg)) ((HX.image norm).subset
  λr hr=>by
   obtain ⟨u,hu,Hv⟩:=Hn r hr.1;exact ⟨u,⟨Hv,by simpa[hu] using hr.2.le⟩,hu⟩)
 obtain ⟨x,_,hx⟩:=HT.exists_accPt_of_subset_isCompact (isCompact_closedBall _ _)
  DQ;refine accPt_iff_frequently_nhdsNE.1 hx ?_;filter_upwards[(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (ht L c x trivial)).1
  (hD L c x),A5 (L.compl_lattice_sdiff_singleton_mem_nhds x),
  AX] with u h1 h2 h3 h4;exact h1 (AQ.2 (h4.1 λhc=>h2 ⟨hc,h3⟩))
end
noncomputable def hP {τ:ℂ} (hτ:0<τ.im):LN where
 ω₁:=1
 ω₂:=τ
 indep:=by
  rw[EF];intro s t h;have h1:=A4 Dv h;have h2:=A4 Fs h;simp[hτ.ne'] at h1 h2;exact ⟨by simpa[h1] using h2,h1⟩
lemma hI {τ:ℂ} (hτ:0<τ.im) {z:ℂ}:z∈(hP hτ).lattice↔z2 τ z:=by
 simp[JH,hP,z2,Mp]
variable {τ:ℂ} {x y:ℂ}
lemma lA (hx:z2 τ x) (hy:z2 τ y):z2 τ (x+y):=by
 obtain ⟨m,n,rfl⟩:=hx;obtain ⟨m',n',rfl⟩:=hy;exact ⟨m+m',n+n',by push_cast;ring⟩
lemma lN (hx:z2 τ x):z2 τ (-x):=by
 obtain ⟨m,n,rfl⟩:=hx;exact ⟨-m,-n,by push_cast;ring⟩
lemma lS (hx:z2 τ x) (hy:z2 τ y):z2 τ (x-y):=Ia x y ▸ lA hx (lN hy)
lemma hJ (hτ:0<τ.im):∃ (P:ℂ->ℂ) (C:ℝ),
 (∀ u,¬ z2 τ u→ Aa ℂ P u)∧
 (∀ u l,z2 τ l→ P (u+l)=P u)∧
 (∀ u,¬ z2 τ (2*u)→ P u≠0∧P u≠1)∧
 (∀ c,∃ r,C< r∧∀ u:ℂ,‖u‖=r→¬ z2 τ u∧P u≠c)∧
 ∀ u,∃ l,z2 τ l∧‖u-l‖≤ C:=by
 let L:=hP hτ;have hm {z}:z∈L.lattice↔z2 τ z:=hI hτ;have h1:(1:ℂ)/2∉L.lattice:=L.ω₁_div_two_notMem_lattice;have h2:τ/2∉L.lattice:=L.ω₂_div_two_notMem_lattice;have key:∀ u w,w∈L.lattice->w/2∉L.lattice→¬ z2 τ (2*u)→
  L.weierstrassP u≠L.weierstrassP (w/2):=by
  intro u w hw Kf hu h;have h4:=Hd L hw Kf (λhc=>hu (hm.1 (two_mul u ▸ add_mem hc hc))) h;exact hu (hm.1 (by convert! add_mem (add_mem h4 h4) hw using 1;ring))
 have h3:L.weierstrassP (τ/2)-L.weierstrassP (1/2)≠0:=by
  intro h;obtain ⟨m,n,(h5:τ/2-1/2=m+n*τ)⟩:=hm.1 (Hd L L.ω₁_mem_lattice h1 h2 (AQ.1 h));have h6:=A4 Dv h5;simp at h6;have h7:(1:ℝ)=2*n:=C4 hτ.ne' (by linear_combination 2*h6);have h8:(1:ℤ)=2*n:=by exact_mod_cast h7
  omega
 refine ⟨λu=>(L.weierstrassP u-L.weierstrassP (1/2)) /
  (L.weierstrassP (τ/2)-L.weierstrassP (1/2)),∑ i,‖L.basis i‖,λu hu=>?_,
  λu l hl=>?_,λu hu=>⟨C7 (sub_ne_zero.2 (key u 1 L.ω₁_mem_lattice h1 hu)) h3,
  λh=>?_⟩,λc=>?_,λu=>⟨u-ZSpan.fract L.basis u,?_,?_⟩⟩
 ·exact ((L.analyticOnNhd_weierstrassP u (mt hm.1 hu)).differentiableAt.sub_const _).div_const _
 ·have:=L.weierstrassP_add_coe u ⟨l,hm.2 hl⟩;simp_all
 ·exact key u τ L.ω₂_mem_lattice h2 hu (sub_left_injective ((div_eq_one_iff_eq h3).1 h))
 ·obtain ⟨r,hr,Ht⟩:=H3 L (c*(L.weierstrassP (τ/2)-L.weierstrassP (1/2))+
   L.weierstrassP (1/2)) (∑ i,‖L.basis i‖);exact ⟨r,hr,λu hu=>⟨mt hm.2 (Ht u hu).1,λh=>(Ht u hu).2
   (sub_eq_iff_eq_add.1 ((LH h3).1 h))⟩⟩
 ·rw[← hm,L.lattice_eq_span_range_basis,ZSpan.fract_apply,MX];exact Subtype.mem _
 ·simpa using ZSpan.norm_fract_le L.basis u
lemma HY {α:Type*} [Ad α] (hτ:0<τ.im) {d:α->ℂ} {x:α}
 (hd:Aj d x) (h:∀ᶠ y in 𝓝 x,z2 τ (d y)):∀ᶠ y in 𝓝 x,d y=d x:=by
 have h1:BM (λy=>d y-d x) (𝓝 x) (𝓝 0):=by simpa using hd.sub_const (d x)
 filter_upwards[h,h1.eventually ((hP hτ).compl_lattice_sdiff_singleton_mem_nhds 0)] with y h2 h3;by_contra Ho;exact h3 ⟨(hI hτ).2 (lS h2 h.self_of_nhds),sub_ne_zero.2 Ho⟩
lemma Hj {E:Type*} [Am E] [A6 ℂ E] {g G H:E->ℂ}
 {a:E→ E→L[ℂ] ℂ} {x:E} (hG:∀ᶠ y in 𝓝 x,AF G (a y) y∧z2 τ (g y-G y))
 (hH:∀ᶠ y in 𝓝 x,AF H (a y) y) :
 ∀ᶠ y in 𝓝 x,z2 τ ((g y-H y)-(g x-H x)):=by
 obtain ⟨ε,hε,h⟩:=As.1 (hG.and hH);filter_upwards[Aw x hε] with y hy;have hd:∀ y∈Ah x ε,AF (G-H) (0:E→L[ℂ] ℂ) y:=λy hy=>by
  simpa using (h y hy).1.1.sub (h y hy).2
 have h2:=Ag.is_const_of_fderiv_eq_zero (Bk x ε).isPreconnected
  (λy hy=>(hd y hy).differentiableAt.differentiableWithinAt) (λy hy=>(hd y hy).fderiv)
  hy (An hε);simp only[Gh] at h2;convert! lS (h y hy).1.2 (h x (An hε)).1.2 using 1;linear_combination h2
abbrev hp (ℓ:ℝ):Set ℂ:={ζ | ζ.re<ℓ}
noncomputable abbrev p2:ℂ:=2*Real.pi*Aq
lemma hV (ℓ:ℝ):EG ℝ (hp ℓ):=CZ ℓ
lemma hZ (ℓ:ℝ):Av (hp ℓ):=BL Ch Ap
lemma hB {R:ℝ} (hR:0< R) {ζ:ℂ}:ζ∈hp (Real.log R)↔‖exp ζ‖< R:=by
 rw[Bx,← Real.lt_log_iff_exp_lt hR];rfl
lemma H9 (ζ:ℂ):exp (ζ+p2)=exp ζ:=by
 rw[En,Complex.exp_two_pi_mul_I,Cv]
lemma K1 {Q:ℂ->ℂ} {ℓ:ℝ} {l:ℂ} (h:∀ ζ∈hp ℓ,Q (ζ+p2)=Q ζ+l) (n:ℤ) :
 ∀ ζ∈hp ℓ,Q (ζ+n*p2)=Q ζ+n*l:=by
 induction n using Int.induction_on with
 | zero=>simp
 | succ n ih=>
   intro ζ hζ
   have h1:=h (ζ+(n:ℤ)*p2) (by simpa using hζ)
   rw[ih ζ hζ,M3] at h1
   push_cast at h1 ⊢
   rw[Oa,h1]
   ring
 | pred n ih=>
   intro ζ hζ
   have h1:=h (ζ+(-n-1:ℤ)*p2) (by simpa using hζ)
   rw[show ζ+(-n-1:ℤ)*p2+p2=ζ+(-n:ℤ)*p2 by push_cast;ring,ih ζ hζ] at h1
   push_cast at h1 ⊢
   linear_combination -h1
lemma H6 {Q Q':ℂ->ℂ} {R:ℝ} (hR:0< R)
 (hQ:∀ ζ∈hp (Real.log R),AT Q (Q' ζ) ζ)
 (h:∀ ζ∈hp (Real.log R),Q (ζ+p2)=Q ζ) :
 (∀ ζ∈hp (Real.log R),Q (log (exp ζ))=Q ζ)∧
 ∀ z,‖z‖< R→ z≠0→ AT (λz=>Q (log z)) (Q' (log z)/z) z:=by
 have h1:∀ ζ∈hp (Real.log R),Q (log (exp ζ))=Q ζ:=by
  intro ζ hζ;obtain ⟨n,hn⟩:=DI.1 (Ba (Bm ζ));rw[hn,K1 (Q:=Q) (l:=0) (by simpa using h) n ζ hζ,BG,CP]
 refine ⟨h1,λz hz h0=>?_⟩;have h2:log z∈hp (Real.log R):=(hB hR).2 (by rwa [Ba h0]);have h4:AT (λy=>log z+log (y/z)) (1/z) z:=by
  simpa[h0] using (((Cr z).div_const z).clog (by simp[h0])).const_add (log z)
 have h3:=HasDerivAt.comp_of_eq z (hQ _ h2) h4 (by simp[h0]);rw[mul_one_div] at h3;refine h3.congr_of_eventuallyEq ?_;have h6:=h4.continuousAt.eventually ((hZ (Real.log R)).mem_nhds (by simpa[h0] using h2));filter_upwards[h6,M2.mem_nhds h0] with y hy Kk;simp only[Function.comp_apply];rw[← h1 _ hy,En,Ba h0,Ba (C7 Kk h0),
  Bs _ h0]
lemma H2 {R:ℝ} (hR:0< R) {g a:ℂ->ℂ}
 (hg:∀ z,‖z‖< R→ z≠0->∃ G:ℂ->ℂ,∀ᶠ y in 𝓝 z,AT G (a y) y∧z2 τ (g y-G y)) :
 ∃ Γ:ℂ->ℂ,(∀ ζ∈hp (Real.log R),
  AT Γ (a (exp ζ)*exp ζ) ζ∧z2 τ (g (exp ζ)-Γ ζ))∧
  ∃ l,∀ ζ∈hp (Real.log R),Γ (ζ+p2)=Γ ζ+l:=by
 have ha:∀ z,‖z‖< R→ z≠0→ Aa ℂ a z:=by
  intro z hz h0;obtain ⟨G,hG⟩:=hg z hz h0;obtain ⟨U,hU,HB,HW⟩:=AP.1 hG;refine ((Fq (λy hy=>(hU y hy).1.differentiableAt.differentiableWithinAt)
   HB).differentiableAt (HB.mem_nhds HW)).congr_of_eventuallyEq ?_;filter_upwards[hG] with y hy using hy.1.deriv.symm
 obtain ⟨Γ₀,Hq⟩:=(hV (Real.log R)).exists_forall_hasDerivWithinAt
  (f:=λζ=>a (exp ζ)*exp ζ) λζ hζ=>
   ((Au ζ (ha _ ((hB hR).1 hζ) (Bm ζ))
    GW).mul GW).differentiableWithinAt;have hn:∀ ζ∈hp (Real.log R),hp (Real.log R)∈𝓝 ζ:=λζ=>(hZ _).mem_nhds;have hΓ:∀ ζ∈hp (Real.log R),AT Γ₀ (a (exp ζ)*exp ζ) ζ:=
  λζ hζ=>(Hq ζ hζ).hasDerivAt (hn ζ hζ);have HN:∀ ζ∈hp (Real.log R),∀ᶠ ζ' in 𝓝 ζ,
  z2 τ ((g (exp ζ')-Γ₀ ζ')-(g (exp ζ)-Γ₀ ζ)):=by
  intro ζ hζ;obtain ⟨G,hG⟩:=hg _ ((hB hR).1 hζ) (Bm ζ);refine Hj (g:=λζ=>g (exp ζ)) (G:=G∘ exp)
   (a:=λζ=>.toSpanSingleton ℂ (a (exp ζ)*exp ζ)) ?_ ?_
  ·filter_upwards[Complex.continuous_exp.continuousAt.eventually hG] with y hy;exact ⟨(hy.1.comp y (Complex.hasDerivAt_exp y)).hasFDerivAt,hy.2⟩
  ·filter_upwards[hn ζ hζ] with y hy using (hΓ y hy).hasFDerivAt
 obtain ⟨ζ₀,Hc⟩:∃ ζ₀,ζ₀∈hp (Real.log R):=⟨(Real.log R-1:ℝ),by simp⟩
 have hd:∀ x∈hp (Real.log R),AT (λx=>Γ₀ (x+p2)-Γ₀ x) 0 x:=by
  intro x hx;have h2:=((hΓ (x+p2) (by simpa using hx)).comp_add_const x _).sub (hΓ x hx);rwa [H9,Cd] at h2
 refine ⟨λζ=>Γ₀ ζ+(g (exp ζ₀)-Γ₀ ζ₀),λζ hζ=>⟨(hΓ ζ hζ).add_const _,?_⟩,
  Γ₀ (ζ₀+p2)-Γ₀ ζ₀,λζ hζ=>?_⟩
 ·have:=(hV _).isPreconnected.induction₂
   (λx y=>z2 τ ((g (exp y)-Γ₀ y)-(g (exp x)-Γ₀ x)))
   (λx hx=>A5 (HN x hx)) (λx y z _ _ _ h1 h2=>by simpa using lA h2 h1)
   (λx y _ _ h1=>by simpa using lN h1) Hc hζ;rwa [NA] at this
 ·linear_combination (hZ _).is_const_of_deriv_eq_zero (hV _).isPreconnected
   (λx hx=>(hd x hx).differentiableAt.differentiableWithinAt) (λx hx=>(hd x hx).deriv) hζ Hc
lemma Hf (hτ:0<τ.im) {R:ℝ} (hR:0< R) {g a:ℂ->ℂ}
 (hg:∀ z,‖z‖< R→ z≠0→¬ z2 τ (g z)∧∃ G:ℂ->ℂ,∀ᶠ y in 𝓝 z,
  AT G (a y) y∧z2 τ (g y-G y)) :
 ∃ b:ℂ->ℂ,Ac ℂ b (Ah 0 R)∧∀ z,‖z‖< R→ z≠0→ b z=a z:=by
 obtain ⟨Γ,hΓ,l,hl⟩:=H2 hR λz hz h0=>(hg z hz h0).2;obtain ⟨P,C,K7,HZ,Ks,K2,Kv⟩:=hJ hτ;have Hz:∀ ζ∈hp (Real.log R),¬ z2 τ (Γ ζ):=λζ hζ hc=>
  (hg _ ((hB hR).1 hζ) (Bm ζ)).1 (by simpa using lA (hΓ ζ hζ).2 hc);have Kn:z2 τ l:=by
  obtain ⟨ζ,hζ⟩:∃ ζ,ζ∈hp (Real.log R):=⟨(Real.log R-1:ℝ),by simp⟩
  have h1:=(hΓ (ζ+p2) (by simpa using hζ)).2;rw[H9,hl ζ hζ] at h1;convert! lS (hΓ ζ hζ).2 h1 using 1;ring
 have HL:=Real.sqrt_pos.2 hR;have h2:∀ ζ∈hp (Real.log √R),2*ζ∈hp (Real.log R):=λζ hζ=>by
  simp[Real.log_sqrt hR.le] at hζ ⊢;linarith
 let Q:ℂ->ℂ:=λζ=>P (Γ (2*ζ)/2);obtain ⟨Kj,Kr⟩:=H6 (Q:=Q) (Q':=deriv Q) HL (λζ hζ=>by
  refine (Au ζ (K7 _ λhc=>Hz _ (h2 ζ hζ) (by simpa using lA hc hc))
   (DifferentiableAt.div_const (?_:Aa ℂ (λζ=>Γ (2*ζ)) ζ) 2)).hasDerivAt;exact Au ζ (hΓ _ (h2 ζ hζ)).1.differentiableAt (by fun_prop)) λζ hζ=>by
  simp only[Q];rw[show 2*(ζ+p2)=2*ζ+p2+p2 by ring,hl _ (by simpa using h2 ζ hζ),hl _ (h2 ζ hζ),
   ← HZ (Γ (2*ζ)/2) l Kn];congr 1;ring
 let q:ℂ->ℂ:=λz=>Q (log z);have hq:∀ z∈Ah 0 √R \ {0},Aa ℂ q z∧q z≠0∧q z≠1:=λz hz=>by
  have Ka:‖z‖<√R:=by simpa using hz.1
  refine ⟨(Kr z Ka hz.2).differentiableAt,Ks _ ?_⟩;rw[Bs _ Lt];exact Hz _ (h2 _ ((hB HL).2 (by rwa [Ba hz.2])))
 obtain ⟨r,hr,hS⟩:∃ r,C< r∧∀ᶠ z in 𝓝[≠] (0:ℂ),∀ u∈Od (0:ℂ) r,q z≠P u:=by
  have Hx:∀ u:ℂ->ℂ,(∀ z∈Ah 0 √R \ {0},Aa ℂ u z)→
   (∃ r,0< r∧r≤√R∧L6 ((λz=>‖u z‖) '' (Ah 0 r \ {0})))→
   ∃ c,BM u (𝓝[≠] 0) (𝓝 c):=by
   rintro u hu ⟨r,hr,Kb,hb⟩;exact ⟨_,continuousAt_update_same.1 ((B9
    (Aw (0:ℂ) hr) (λz hz=>(hu z ⟨Ar Kb hz.1,
     hz.2⟩).differentiableWithinAt) hb).differentiableAt (Aw _ hr)).continuousAt⟩
  have K5:∀ c u,¬ z2 τ u→ Aj (λz:ℂ× ℂ=>P z.2) (c,u):=λc u hu=>
   Bh (f:=F9) (x:=(c,u)) (K7 u hu).continuousAt BI;rcases z1 HL (λz hz=>(hq z hz).1.differentiableWithinAt) (λz hz=>(hq z hz).2)
   with hb | hb
  ·obtain ⟨c,hc⟩:=Hx q (λz hz=>(hq z hz).1) hb;obtain ⟨r,hr,Ht⟩:=K2 c;refine ⟨r,hr,hc.eventually ((Fd 0 r).eventually_forall_of_forall_eventually
    (P:=λy u=>y≠P u) λu hu=>?_)⟩;have h3:=Ht u (by simpa using hu);filter_upwards[(Bp.sub (K5 c u h3.1)).eventually_ne
    (sub_ne_zero.2 h3.2.symm)] with z hz using sub_ne_zero.1 hz
  ·obtain ⟨c,hc⟩:=Hx (λz=>(q z)⁻¹) (λz hz=>(hq z hz).1.inv (hq z hz).2.1) hb;obtain ⟨r,hr,Ht⟩:=K2 c⁻¹;have h3:∀ᶠ z in 𝓝[≠] (0:ℂ),∀ u∈Od (0:ℂ) r,(q z)⁻¹*P u≠1:=
    hc.eventually ((Fd 0 r).eventually_forall_of_forall_eventually
     (P:=λy u=>y*P u≠1) λu hu=>by
      have h3:=Ht u (by simpa using hu);exact (Bp.mul (K5 c u h3.1)).eventually_ne λh=>
       h3.2 (eq_inv_of_mul_eq_one_right h))
   refine ⟨r,hr,?_⟩;filter_upwards[h3,AX,A5 (Aw 0 HL)]
    with z h3 h4 h5 u hu h6;exact h3 u hu (by rw[← h6,Gg (hq z ⟨h5,h4⟩).2.1])
 rw[CE,As] at hS;obtain ⟨ρ,hρ,hS⟩:=hS;obtain ⟨M,hM,Kg⟩:∃ M≤ Real.log R,M≤2*Real.log ρ:=⟨_,Bg _ _,AM _ _⟩
 have HO:∀ ζ∈hp M,ζ∈hp (Real.log R):=λζ hζ=>Ib hζ hM;let ζ₁:ℂ:=(M-1:ℝ)
 have H1:ζ₁∈hp M:=by simp[ζ₁]
 obtain ⟨m,hm,Ko⟩:=Kv (Γ ζ₁/2);have hb:∀ ζ∈hp M,‖Γ ζ/2-m‖< r:=by
  intro ζ hζ;by_contra! Kc;obtain ⟨x,hx,h3⟩:=(hV M).isPreconnected.intermediate_value H1 hζ
   (f:=λζ=>‖Γ ζ/2-m‖) (λζ hζ=>(((hΓ ζ (HO ζ hζ)).1.continuousAt.div_const 2).sub
    Bv).norm.continuousWithinAt) ⟨Ko.trans hr.le,Kc⟩;have h4:(x/2).re=x.re/2:=by simp
  have h6:x.re< Real.log R:=HO x hx;have h7:x.re< M:=hx;have h5:x/2∈hp (Real.log √R):=by
   rw[GU,h4,Real.log_sqrt hR.le];linarith
  refine hS (exp (x/2)) (by simpa using (hB hρ).1 (show (x/2).re<_ by
   rw[h4];linarith)) (Bm _) (Γ x/2-m) (by simpa using h3) ?_
  simp only[q];rw[Kj _ h5,Ia,HZ _ _ (lN hm)];simp only[Q,Bs x (two_ne_zero' ℂ)]
 have Kd:l=0:=by
  by_contra Ho;obtain ⟨n,hn⟩:=Nw (4*r/‖l‖);have h1:=hb (ζ₁+(n:ℤ)*p2) (by simpa using H1);rw[K1 hl n ζ₁ (HO _ H1)] at h1;have h3:=By ((Γ ζ₁+(n:ℤ)*l)/2-m) (Γ ζ₁/2-m);rw[show (Γ ζ₁+(n:ℤ)*l)/2-m-(Γ ζ₁/2-m)=n*l/2 by push_cast;ring,
   Db,Bi,Du,Md] at h3;rw[FT (AL.2 Ho)] at hn;linarith[hb ζ₁ H1]
 have hβ:∀ z,‖z‖< R→ z≠0→ AT (λz=>Γ (log z)) (a z) z:=λz hz h0=>by
  simpa[Ba h0,h0] using (H6 hR (λζ hζ=>(hΓ ζ hζ).1)
   (by simpa[Kd] using hl)).2 z hz h0
 have hc:=Complex.differentiableOn_update_limUnder_of_isLittleO (f:=λz=>Γ (log z))
  (Aw (0:ℂ) hR) (λz hz=>(hβ z (by simpa using hz.1)
   hz.2).differentiableAt.differentiableWithinAt) (IsBoundedUnder.isLittleO_sub_self_inv
   ⟨2*(r+‖m‖)+‖Γ (log 0)‖,eventually_map.2 ?_⟩)
 ·refine ⟨_,hc.deriv Ag,λz hz h0=>?_⟩;rw[← (hβ z hz h0).deriv];refine Lo ?_;filter_upwards[M2.mem_nhds h0] with y hy using Function.update_of_ne hy _ _
 ·filter_upwards[AX,A5 (Aw 0 (Real.exp_pos M))]
   with z h0 hz;have h1:=hb (log z) (by
   rw[← Real.log_exp M,hB (Real.exp_pos M),Ba h0];simpa using hz)
  refine norm_sub_le_of_le ?_ E9;have h3:=BC (Γ (log z)/2-m) m;rw[E0,Db] at h3;simp at h3;linarith
section
open MeasureTheory
variable {n:ℕ} {c p v:Af n} {R:ℝ} {F g:Af n->ℂ}
abbrev ho (F:Af n->ℂ) (c:Af n) (R:ℝ):Set (Af n):={z | z∈Ah c R∧F z≠0}
lemma hj (hF:Ac ℂ F (Ah c R)):Av (ho F c R):=
 hF.continuousOn.isOpen_inter_preimage Ag M2
lemma H0 {O:Set (Af n)} (hO:Av O) {u:Af n->ℂ}
 (hu:Ac ℂ u O) {r:ℝ} (h:∀ ζ∈Od (0:ℂ) |r|,p+ζ•v∈O) :
 ∀ᶠ q in 𝓝 p,(∀ θ:ℝ,q+AV 0 r θ•v∈O)∧
  Aa ℂ (λq=>∫ θ in (0:ℝ)..2*Real.pi,u (q+AV 0 r θ•v)) q:=by
 have Hv:AO (fderiv ℂ u) O:=
  (zA hO hu).continuousOn_fderiv_of_isOpen hO (by simp);obtain ⟨C,hC⟩:=(Fd (0:ℂ) |r|).exists_bound_of_continuousOn
  (Hv.comp (f:=λζ:ℂ=>p+ζ•v) (by fun_prop) h);have key:=(Fd (0:ℂ) |r|).eventually_forall_of_forall_eventually (x₀:=p)
  (P:=λq ζ=>q+ζ•v∈O∧‖fderiv ℂ u (q+ζ•v)‖< C+1) λζ hζ=>by
   have h1:Aj (λz:Af n× ℂ=>z.1+z.2•v) (p,ζ):=by fun_prop
   exact h1.eventually (p:=λy=>y∈O∧‖fderiv ℂ u y‖< C+1)
    (FK (hO.mem_nhds (h ζ hζ)) (Tendsto.eventually_lt_const (E7 (hC ζ hζ)
     (E8 C)) (Hv.continuousAt (hO.mem_nhds (h ζ hζ))).norm))
 have hc {W:Type} [Ad W] {w:Af n→ W} (hw:AO w O) {q:Af n}
  (hq:∀ θ:ℝ,q+AV 0 r θ•v∈O):A0 λθ:ℝ=>w (q+AV 0 r θ•v):=
  hw.comp_continuous (Ap.add ((Eh 0 r).smul Ap)) hq;filter_upwards[key.eventually_nhds] with q hq;have hθ:∀ q,(∀ ζ∈Od (0:ℂ) |r|,q+ζ•v∈O∧‖fderiv ℂ u (q+ζ•v)‖< C+1)→
  ∀ θ:ℝ,q+AV 0 r θ•v∈O∧‖fderiv ℂ u (q+AV 0 r θ•v)‖< C+1:=
  λq hq θ=>hq _ (by rw[← range_circleMap];exact mem_range_self θ);have h0:=hθ q hq.self_of_nhds;refine ⟨λθ=>(h0 θ).1,(DJ
  (𝕜:=ℂ) (μ:=volume) (F:=λq θ=>u (q+AV 0 r θ•v))
  (F':=λq θ=>fderiv ℂ u (q+AV 0 r θ•v)) (bound:=λ_=>C+1) hq
  (hq.mono λq hq=>(hc hu.continuousOn λθ=>(hθ q hq θ).1).aestronglyMeasurable)
  ((hc hu.continuousOn λθ=>(h0 θ).1).intervalIntegrable _ _)
  (hc Hv λθ=>(h0 θ).1).aestronglyMeasurable
  (.of_forall λθ _ q hq=>(hθ q hq θ).2.le) I6
  (.of_forall λθ _ q hq=>?_)).differentiableAt⟩;have h1:=(hu.differentiableAt (hO.mem_nhds (hθ q hq θ).1)).hasFDerivAt.comp q
  ((F6 q).add_const (AV 0 r θ•v));rw[ContinuousLinearMap.comp_id] at h1;exact h1
lemma hv (p v:Af n):Av {ζ:ℂ | p+ζ•v∈Ah c R}:=
 Ag.preimage (by fun_prop)
lemma hY (p v:Af n):BO {ζ:ℂ | p+ζ•v∈Ah c R}:=by
 refine Convex.isPreconnected λζ hζ ζ' HQ a b ha hb K4=>?_;simp only[GU];convert! Bk c R hζ HQ ha hb K4 using 1;ext i;have h2:(a:ℂ)+b=1:=by exact_mod_cast K4
 simp only[NL,D4,AH,Co];linear_combination -p i*h2
lemma hW (hF:Ac ℂ F (Ah c R)) {ζ₁ ζ₀:ℂ}
 (h1:p+ζ₁•v∈ho F c R) (h0:p+ζ₀•v∈Ah c R) :
 ∃ ρ > 0,∀ w:ℂ,‖w‖<ρ->w≠0→ p+(ζ₀+w)•v∈ho F c R:=by
 have hA:AnalyticOnNhd ℂ (λζ:ℂ=>F (p+ζ•v)) {ζ:ℂ | p+ζ•v∈Ah c R}:=
  CQ (λζ hζ=>(Au ζ (hF.differentiableAt
   (Ag.mem_nhds hζ)) (by fun_prop)).differentiableWithinAt) (hv p v);have h3:∀ᶠ ζ in 𝓝[≠] ζ₀,p+ζ•v∈ho F c R:=by
  refine CU (A5 ((hv p v).mem_nhds h0) :
   ∀ᶠ ζ in 𝓝[≠] ζ₀,p+ζ•v∈Ah c R) ?_;by_contra Hn;exact h1.2 (hA.eqOn_zero_of_preconnected_of_frequently_eq_zero (hY p v) h0
   (by simpa[not_eventually] using Hn) h1.1)
 rw[CE,As] at h3;obtain ⟨ρ,hρ,h3⟩:=h3;exact ⟨ρ,hρ,λw hw Hu=>h3 _ (by simpa using hw) (by simpa using Hu)⟩
lemma H7 (hF:Ac ℂ F (Ah c R)) {ζ₁ ζ₀:ℂ}
 (h1:p+ζ₁•v∈ho F c R) (h0:p+ζ₀•v∈Ah c R) :
 ζ₀∈DO {ζ:ℂ | p+ζ•v∈ho F c R}:=by
 obtain ⟨ρ,hρ,h⟩:=hW hF h1 h0;have h2:∀ᶠ w in 𝓝[≠] (0:ℂ),p+(ζ₀+w)•v∈ho F c R:=by
  filter_upwards[AX,A5 (Aw 0 hρ)] with w h1 h2;exact h w (by simpa using h2) h1
 exact mem_closure_of_tendsto (((continuous_const_add ζ₀).tendsto' 0 ζ₀ (CP _)).mono_left
  A5) h2
lemma Hb {V W:Type*} [Ad V] [Ad W] [AN W] {O:Set V}
 {ψ:V→ W} {q:V} (hq:q∈O) (h:Aj ψ q) :
 @Ix _ _ _ ⟨ψ q⟩ (𝓝[O] q) ψ=ψ q:=
 have:=DM.1 (CB hq)
 (h.tendsto.mono_left A5).limUnder_eq
lemma Hp {V W:Type*} [Am V] [A6 ℂ V] [Am W]
 [A6 ℂ W] {O:Set V} {ψ h:V→ W} {q:V} (h1:∀ᶠ x in 𝓝 q,
  Aa ℂ h x∧x∈DO O∧(x∈O→ h x=ψ x)) :
 Aa ℂ (λx=>Ix (𝓝[O] x) ψ) q:=by
 refine h1.self_of_nhds.1.congr_of_eventuallyEq ?_;filter_upwards[h1.eventually_nhds] with x hx;have:=DM.1 hx.self_of_nhds.2.1;refine ((hx.self_of_nhds.1.continuousAt.tendsto.mono_left A5).congr' ?_).limUnder_eq;filter_upwards[AX,A5 hx] with y hy HE using HE.2.2 hy
lemma Hl (hF:Ac ℂ F (Ah c R)) {ζ₁:ℂ} (h1:p+ζ₁•v∈ho F c R) {ψ:ℂ->ℂ}
 (hψ:∀ ζ:ℂ,p+ζ•v∈ho F c R→ Aa ℂ ψ ζ)
 (hb:∀ ζ₀:ℂ,∀ ρ > 0,(∀ w:ℂ,‖w‖<ρ->w≠0→ p+(ζ₀+w)•v∈ho F c R)→
  ∃ b,Ac ℂ b (Ah 0 ρ)∧∀ w,‖w‖<ρ->w≠0→ b w=ψ (ζ₀+w)) :
 ∃ e:ℂ->ℂ,(∀ ζ:ℂ,p+ζ•v∈Ah c R→ Aa ℂ e ζ)∧
  ∀ ζ:ℂ,p+ζ•v∈ho F c R→ e ζ=ψ ζ:=by
 have Ke:Av {ζ:ℂ | p+ζ•v∈ho F c R}:=(hj hF).preimage (by fun_prop);refine ⟨λζ=>Ix (𝓝[{ζ:ℂ | p+ζ•v∈ho F c R}] ζ) ψ,λζ hζ=>?_,
  λζ hζ=>Hb (O:={ζ:ℂ | p+ζ•v∈ho F c R}) hζ (hψ ζ hζ).continuousAt⟩;have HK:=((hv p v).mem_nhds hζ)
 by_cases hT:p+ζ•v∈ho F c R
 ·refine Hp (h:=ψ) ?_;filter_upwards[Ke.mem_nhds hT] with x hx using ⟨hψ x hx,CB hx,λ_=>rfl⟩
 ·obtain ⟨ρ,hρ,h3⟩:=hW hF h1 hζ;obtain ⟨b,hb,Kp⟩:=hb ζ ρ hρ h3;refine Hp (h:=λx=>b (x-ζ)) ?_;filter_upwards[HK,Aw ζ hρ] with x hx Hr;have K3:x-ζ∈Ah 0 ρ:=by simpa[Ay] using Hr
  refine ⟨Au (g:=b) x (hb.differentiableAt (Ag.mem_nhds K3))
   (by fun_prop),H7 hF h1 hx,λKl=>?_⟩;simpa using Kp (x-ζ) (by simpa using K3) (sub_ne_zero.2 λh=>hT (h ▸ Kl))
lemma hN (hτ:0<τ.im) {O:Set (Af n)} (hO:Av O)
 (hg:∀ z∈O,∃ G:Af n->ℂ,∀ᶠ y in 𝓝 z,Aa ℂ G y∧z2 τ (g y-G y)) :
 ∃ a:Af n->(Af n→L[ℂ] ℂ),
  (∀ z∈O,∃ G:Af n->ℂ,∀ᶠ y in 𝓝 z,AF G (a y) y∧z2 τ (g y-G y))∧
  Ac ℂ a O∧∀ z∈O,∀ x y,fderiv ℂ a z x y=fderiv ℂ a z y x:=by
 choose! G hG using hg;have key:∀ z∈O,∀ᶠ y in 𝓝 z,AF (G z) (fderiv ℂ (G y) y) y∧z2 τ (g y-G z y):=by
  intro z hz;filter_upwards[hO.mem_nhds hz,(hG z hz).eventually_nhds] with y hy HE;have h1:=hG y hy;have h2:=HY hτ (d:=λx=>G z x-G y x)
   (HE.self_of_nhds.1.continuousAt.sub h1.self_of_nhds.1.continuousAt) (by
    filter_upwards[h1,HE] with x hx1 Hr using by simpa using lS hx1.2 Hr.2)
  refine ⟨(h1.self_of_nhds.1.hasFDerivAt.add_const (G z y-G y y)).congr_of_eventuallyEq ?_,
   HE.self_of_nhds.2⟩;filter_upwards[h2] with x hx using by linear_combination hx
 have HJ:∀ z∈O,Bf ℂ ∞ (G z) z∧(λy=>fderiv ℂ (G y) y) =ᶠ[𝓝 z] fderiv ℂ (G z):=by
  intro z hz;obtain ⟨U,hU,HB,HW⟩:=AP.1 (key z hz);refine ⟨(zA HB λy hy=>
   (hU y hy).1.differentiableAt.differentiableWithinAt).contDiffAt (HB.mem_nhds HW),?_⟩;filter_upwards[key z hz] with y hy using hy.1.fderiv.symm
 refine ⟨_,λz hz=>⟨G z,key z hz⟩,λz hz=>?_,λz hz x y=>?_⟩
 ·have h1:Bf ℂ 1 (fderiv ℂ (G z)) z:=(HJ z hz).1.fderiv_right (by norm_cast);exact ((h1.differentiableAt (by simp)).congr_of_eventuallyEq (HJ z hz).2).differentiableWithinAt
 ·rw[(HJ z hz).2.fderiv_eq];exact (HJ z hz).1.isSymmSndFDerivAt (by
   rw[minSmoothness_of_isRCLikeNormedField];exact LJ.2 (le_top:(2:ℕ∞)≤⊤)) x y
section
variable (hτ:0<τ.im) (hF:Ac ℂ F (Ah c R))
 {a:Af n->(Af n→L[ℂ] ℂ)} (ha:Ac ℂ a (ho F c R))
 (Hy:∀ z∈ho F c R,¬ z2 τ (g z))
 (Hk:∀ z∈ho F c R,∃ G:Af n->ℂ,∀ᶠ y in 𝓝 z,AF G (a y) y∧z2 τ (g y-G y))
include hτ hF ha Hy Hk
lemma Ha {q:Af n} (HS:q∈ho F c R) {r:ℝ} (hr:0< r)
 (hK:∀ ζ∈Al (0:ℂ) r,q+ζ•v∈Ah c R)
 (hS:∀ θ:ℝ,q+AV 0 r θ•v∈ho F c R) :
 (2*Real.pi)⁻¹•∫ θ in (0:ℝ)..2*Real.pi,a (q+AV 0 r θ•v) v=a q v:=by
 have hO:=hj hF;have h0:q+(0:ℂ)•v∈ho F c R:=by simpa using HS
 obtain ⟨e,he,HA⟩:=Hl hF h0 (ψ:=λζ=>a (q+ζ•v) v) (λζ hζ=>by
  have h1:Aa ℂ (λζ:ℂ=>a (q+ζ•v)) ζ:=
   Au ζ (ha.differentiableAt (hO.mem_nhds hζ)) (by fun_prop);exact h1.clm_apply (Ak v)) λζ₀ ρ hρ h4=>
   Hf hτ hρ (g:=λw=>g (q+(ζ₀+w)•v)) λw hw Hu=>by
    refine ⟨Hy _ (h4 w hw Hu),?_⟩;obtain ⟨G,hG⟩:=Hk _ (h4 w hw Hu);have hc:A0 λw:ℂ=>q+(ζ₀+w)•v:=by fun_prop
    refine ⟨G∘ λw=>q+(ζ₀+w)•v,?_⟩;filter_upwards[hc.continuousAt.eventually hG] with y hy;exact ⟨hy.1.comp_hasDerivAt y (by
     simpa using (((Cr y).const_add ζ₀).smul_const v).const_add q),hy.2⟩
 have hm:Real.circleAverage e 0 r=e 0:=by
  refine circleAverage_of_differentiable_on_off_countable Oc (λζ hζ=>
   (he ζ (hK ζ ?_)).continuousAt.continuousWithinAt) λζ hζ=>he ζ (hK ζ ?_)
  ·rwa [BU hr] at hζ
  ·simpa[BU hr] using (At hζ.1)
 have h1:(∫ θ in (0:ℝ)..2*Real.pi,a (q+AV 0 r θ•v) v) =
  ∫ θ in (0:ℝ)..2*Real.pi,e (AV 0 r θ):=
  intervalIntegral.integral_congr λθ _=>(HA _ (hS θ)).symm;rw[Real.circleAverage_def,HA 0 h0,IG,CP] at hm;rw[h1,hm]
variable (hp:p∈Ah c R)
include hp
lemma H5 (h1:p+(1:ℂ)•v∈ho F c R):∃ h:Af n->ℂ,∀ᶠ q in 𝓝 p,
 Aa ℂ h q∧(q∈ho F c R→ h q=a q v):=by
 obtain ⟨Hg,HC,Hs⟩:=hW hF h1 (ζ₀:=0) (by simpa using hp);simp only[D1] at Hs;obtain ⟨r,hr,K0⟩:=exists_between HC;have hu:Ac ℂ (λq=>a q v) (ho F c R):=
  ha.clm_apply (Bt v);have hK:=(isCompact_closedBall (0:ℂ) r).eventually_forall_of_forall_eventually (x₀:=p)
  (P:=λq ζ=>q+ζ•v∈Ah c R) λζ hζ=>by
   have h2:Aj (λz:Af n× ℂ=>z.1+z.2•v) (p,ζ):=by fun_prop
   refine h2.eventually (Ag.mem_nhds ?_);by_cases h0:ζ=0
   ·simpa[h0] using hp
   ·exact (Hs ζ (E7 (by simpa using hζ) K0) h0).1
 refine ⟨λq=>(2*Real.pi)⁻¹•∫ θ in (0:ℝ)..2*Real.pi,a (q+AV 0 r θ•v) v,?_⟩;filter_upwards[H0 (hj hF) hu (r:=r) λζ hζ=>Hs ζ
  ((mem_sphere_zero_iff_norm.1 hζ).trans_lt ((BU hr).trans_lt K0))
  (ne_of_mem_sphere hζ (abs_pos.2 hr.ne').ne'),hK] with q hq hqK;exact ⟨by exact hq.2.const_smul ((2*Real.pi)⁻¹:ℝ),λHS=>
  Ha hτ hF ha Hy Hk HS hr hqK hq.1⟩
lemma He (hF0:∃ z∈Ah c R,F z≠0):∃ h:Af n->(Af n→L[ℂ] ℂ),∀ᶠ q in 𝓝 p,
 Aa ℂ h q∧(q∈ho F c R→ h q=a q):=by
 obtain ⟨z,hz⟩:=hF0;have K8:p+(1:ℂ)•(z-p)∈ho F c R:=by simpa using hz
 have key:∀ e:Af n,∃ h:Af n->ℂ,∀ᶠ q in 𝓝 p,
  Aa ℂ h q∧(q∈ho F c R→ h q=a q e):=by
  intro e;have h1:A0 λη:ℂ=>p+(1:ℂ)•(z-p+η•e):=by fun_prop
  obtain ⟨η,hη,HM⟩:=(((h1.tendsto' 0 _ (by simp)).eventually
   ((hj hF).mem_nhds K8)).filter_mono A5 |>.and
   (AX (s:={(0:ℂ)}ᶜ))).exists;obtain ⟨HP,HF⟩:=H5 hτ hF ha Hy Hk hp K8;obtain ⟨HU,HD⟩:=H5 hτ hF ha Hy Hk hp hη;refine ⟨λq=>η⁻¹*(HU q-HP q),?_⟩;filter_upwards[HF,HD] with q h2 h3;refine ⟨(h3.1.sub h2.1).const_mul _,λhq=>?_⟩;rw[h2.2 hq,h3.2 hq,Gf,B8,BW,AH,IX HM]
 choose h hh using λj:Fin n=>key (G6 j 1);refine ⟨λq=>∑ j,h j q•CK j,?_⟩;filter_upwards[Eo.2 hh] with q hq;refine ⟨EZ λj _=>(hq j).1.smul_const _,λhO=>?_⟩;refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' λi=>LinearMap.ext_ring ?_);simp[(hq _).2 hO,Pi.single_apply]
end
lemma H8 (hF:Ac ℂ F (Ah c R)) {k:Af n->ℂ}
 (hk:∀ z∈ho F c R,∀ᶠ y in 𝓝 z,z2 τ (k y-k z)) {h9 hX:Af n}
 (h1:h9∈ho F c R) (h2:hX∈ho F c R):z2 τ (k hX-k h9):=by
 classical
 let u:ℂ->ℂ:=λζ=>if z2 τ (k (h9+ζ•(hX-h9))-k h9) then 1 else 0;have h0:h9+(0:ℂ)•(hX-h9)∈ho F c R:=by simpa using h1
 have h3:h9+(1:ℂ)•(hX-h9)∈ho F c R:=by simpa using h2
 have hu:∀ ζ:ℂ,h9+ζ•(hX-h9)∈ho F c R→ u =ᶠ[𝓝 ζ] λ_=>u ζ:=by
  intro ζ hζ;have hL:A0 λζ:ℂ=>h9+ζ•(hX-h9):=by fun_prop
  filter_upwards[hL.continuousAt.eventually (hk _ hζ)] with y hy;refine if_congr ⟨λh=>?_,λh=>?_⟩ rfl rfl
  ·simpa using lS h hy
  ·simpa using lA hy h
 have hd:∀ ζ:ℂ,h9+ζ•(hX-h9)∈ho F c R→ Aa ℂ u ζ:=λζ hζ=>
  (Ak (u ζ)).congr_of_eventuallyEq (hu ζ hζ);obtain ⟨e,he,HA⟩:=Hl hF h0 hd λζ₀ ρ hρ h4=>
  ⟨_,B9 (f:=λw=>u (ζ₀+w))
   (Aw 0 hρ) (λw hw=>(Au w (hd _ (h4 w (by simpa using hw.1) hw.2))
    (by fun_prop)).differentiableWithinAt) ⟨1,by
     rintro _ ⟨w,-,rfl⟩;simp only[Function.comp_apply,u];split_ifs <;> simp⟩,λw _ Hu=>Function.update_of_ne Hu _ _⟩
 have h5:=(CQ (λζ hζ=>(he ζ hζ).differentiableWithinAt)
  (hv h9 (hX-h9))).eqOn_of_preconnected_of_eventuallyEq (g:=λ_=>1)
  (λ_ _=>Dw) (hY _ _) h0.1 (by
   filter_upwards[hu 0 h0,((hj hF).preimage (by fun_prop :
    A0 λζ:ℂ=>h9+ζ•(hX-h9))).mem_nhds h0] with ζ h6 h7;rw[HA ζ h7,h6];simp[u,show z2 τ 0 from ⟨0,0,by simp⟩]) h3.1
 rw[HA 1 h3] at h5;by_contra Ho;simp[u,Ho] at h5
end
theorem zI {n:ℕ} {τ:ℂ} (hτ:0<τ.im) {c:Af n} {R:ℝ} (hR:0< R)
 {F:Af n->ℂ} (hF:Ac ℂ F (Ah c R)) (hF0:∃ z∈Ah c R,F z≠0)
 {g:Af n->ℂ}
 (hg:∀ z∈Ah c R,F z≠0→¬ z2 τ (g z)∧∃ G:Af n->ℂ,
  ∀ᶠ y in 𝓝 z,Aa ℂ G y∧z2 τ (g y-G y)) :
 ∃ G:Af n->ℂ,Ac ℂ G (Ah c R)∧
  ∀ z∈Ah c R,F z≠0→ z2 τ (g z-G z):=by
 have hO:=hj hF;obtain ⟨a,Hk,ha,hs⟩:=hN hτ hO λz hz=>(hg z hz.1 hz.2).2;obtain ⟨h9,Hm⟩:=id hF0;have HK:Ah c R⊆DO (ho F c R):=λp hp=>by
  have h1:=H7 hF (p:=p) (v:=h9-p) (ζ₁:=1) (ζ₀:=0) (by simpa using Hm) (by simpa using hp);simpa using map_mem_closure (t:=ho F c R) (f:=λζ:ℂ=>p+ζ•(h9-p)) (by fun_prop) h1 λ_ h=>h
 let e:Af n->(Af n→L[ℂ] ℂ):=λp=>Ix (𝓝[ho F c R] p) a;have he:∀ p∈Ah c R,Aa ℂ e p:=λp hp=>by
  obtain ⟨h,hh⟩:=He hτ hF ha (λz hz=>(hg z hz.1 hz.2).1) Hk hp hF0;refine Hp (h:=h) ?_;filter_upwards[hh,Ag.mem_nhds hp] with q h1 h2 using ⟨h1.1,HK h2,h1.2⟩
 have K9:∀ p∈ho F c R,e p=a p:=λp hp=>
  Hb hp (ha.differentiableAt (hO.mem_nhds hp)).continuousAt;have K6:=(zA Ag λp hp=>
  (he p hp).differentiableWithinAt).continuousOn_fderiv_of_isOpen Ag (by simp);have Kt:∀ x y,EqOn (λq=>fderiv ℂ e q x y) (λq=>fderiv ℂ e q y x) (Ah c R):=by
  intro x y;refine EqOn.of_subset_closure (s:=ho F c R) (λq hq=>?_)
   ((K6.clm_apply Ck).clm_apply Ck)
   ((K6.clm_apply Ck).clm_apply Ck) (λ_ h=>h.1) HK;have h3:e =ᶠ[𝓝 q] a:=by filter_upwards[hO.mem_nhds hq] with z hz using K9 z hz
  simp only[h3.fderiv_eq,hs q hq x y]
 obtain ⟨Hi,HG⟩:=(Bk c R).exists_forall_hasFDerivWithinAt_of_hasFDerivWithinAt_symmetric
  (dω:=λx=>(fderiv ℂ e x).restrictScalars ℝ)
  (λx hx=>((he x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
  λp hp x _ y _=>Kt x y hp;have hG:∀ z∈Ah c R,AF Hi (e z) z:=λz hz=>
  (HG z hz).hasFDerivAt (Ag.mem_nhds hz);refine ⟨λz=>Hi z+(g h9-Hi h9),λz hz=>
  ((hG z hz).differentiableAt.add_const _).differentiableWithinAt,λz hz Kq=>?_⟩;rw[← NA];refine H8 (k:=λz=>g z-Hi z) hF (λz hz=>?_) Hm ⟨hz,Kq⟩;obtain ⟨G,h1⟩:=Hk z hz;refine Hj h1 ?_;filter_upwards[hO.mem_nhds hz] with y hy using K9 y hy ▸ hG y hy.1
end TorusExt
end MH
end
export MH (zI)
section
open Set Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate
namespace MI
section DefsI
def IsU (τ ε:ℂ):Prop:=∀ z,z2 τ (ε*z)↔z2 τ z
def HN {E:Type*} [Am E] [A6 ℂ E] (τ:ℂ) (g:E->ℂ) (z:E):Prop:=
 ∃ G:E->ℂ,∀ᶠ y in 𝓝 z,Aa ℂ G y∧z2 τ (g y-G y)
def Hw {X S:Type} [Ad X] [Ad S]
 (A:AZ 3 X) (B:AZ 2 S) (f:X→ S) (τ:ℂ) (o:S→ X) (V:Set S)
 (P:S->ℂ→ X):Prop:=
 Av V∧V⊆(zY A B f)ᶜ∧zZ A B f V (λ_=>1) (λ_=>τ) P∧∀ s∈V,P s 0=o s
def Ku {X S:Type} [Ad X] [Ad S]
 (A:AZ 3 X) (B:AZ 2 S) (f:X→ S) (σ:S→ X):Prop:=
 ∀ s,s∉zY A B f→ f (σ s)=s∧Aj σ s∧
  ∀ i,σ s∈(A i).source→ Aa ℂ (λz=>A i (σ ((B s).symm z))) (B s s)
end DefsI
section LatticeI
variable {τ:ℂ}
lemma _root_.OMA.S_mo_447210.zz.z2.zero:z2 τ 0:=⟨0,0,by simp⟩
lemma _root_.OMA.S_mo_447210.zz.z2.neg {z:ℂ}:z2 τ z→ z2 τ (-z):=by
 rintro ⟨m,n,rfl⟩;exact ⟨-m,-n,by push_cast;ring⟩
lemma _root_.OMA.S_mo_447210.zz.z2.add {z w:ℂ}:z2 τ z→ z2 τ w→ z2 τ (z+w):=by
 rintro ⟨m,n,rfl⟩ ⟨a,b,rfl⟩;exact ⟨m+a,n+b,by push_cast;ring⟩
lemma _root_.OMA.S_mo_447210.zz.z2.sub {z w:ℂ} (h:z2 τ z) (h':z2 τ w):z2 τ (z-w):=
 Ia z w ▸ h.add h'.neg
lemma _root_.OMA.S_mo_447210.zz.z2.one:z2 τ 1:=⟨1,0,by simp⟩
lemma hY (hτ:0<τ.im):∃ δ > 0,∀ z,z2 τ z→‖z‖<δ→ z=0:=by
 refine ⟨min 1 τ.im,Df Dj hτ,?_⟩;rintro _ ⟨m,n,rfl⟩ hz;obtain ⟨h1,h2⟩:=LD.1 hz;have h3: |(n:ℝ)| *τ.im<1*τ.im:=by
  simpa[NH,BU hτ] using (DU _).trans_lt h2
 obtain rfl:n=0:=LV.1 (by exact_mod_cast lt_of_mul_lt_mul_right h3 hτ.le);have h4:=(DT _).trans_lt h1;simp at h4;obtain rfl:m=0:=LV.1 (by exact_mod_cast h4);simp
lemma HY (hτ:0<τ.im):∃ δ > 0,∀ z w,z2 τ (z-w)→ Dm z w<δ→ z=w:=by
 obtain ⟨δ,hδ,h⟩:=hY hτ;exact ⟨δ,hδ,λz w h1 h2=>AQ.1 (h _ h1 (by rwa [← Ay]))⟩
lemma H4 (hτ:0<τ.im):Ek {z:ℂ | z2 τ z}:=by
 obtain ⟨δ,hδ,h⟩:=HY hτ;exact Metric.isClosed_of_pairwise_le_dist hδ λx hx y hy hn=>
  IS.1 λhl=>hn (h x y (z2.sub hx hy) hl)
lemma hS (hτ:0<τ.im) {E:Type*} [Ad E] {g:E->ℂ} {x:E}
 (hg:Aj g x) (h:∀ᶠ y in 𝓝 x,z2 τ (g y)):∀ᶠ y in 𝓝 x,g y=g x:=by
 obtain ⟨δ,hδ,hd⟩:=HY hτ;filter_upwards[h,hg.eventually (Aw _ hδ)] with y hy K2 using
  hd _ _ (hy.sub h.self_of_nhds) K2
lemma H2 (hτ:0<τ.im):¬ z2 τ (1/2):=by
 rintro ⟨m,n,h⟩;have h1:=A4 Dv h;have h2:=A4 Fs h;simp[hτ.ne'] at h1;simp[h1] at h2;have:(1:ℤ)=2*m:=by exact_mod_cast (by linarith:(1:ℝ)=2*m)
 omega
variable {ε:ℂ}
lemma hI (h:IsU τ ε) (hτ:0<τ.im):ε≠0:=by
 rintro rfl;exact H2 hτ ((h _).1 (by simpa using z2.zero))
lemma HX:IsU τ 1:=λz=>by rw[CD]
lemma IsU.mul {ε':ℂ} (h:IsU τ ε) (h':IsU τ ε'):IsU τ (ε*ε'):=λz=>by
 rw[Bw,h,h']
lemma IsU.inv (h:IsU τ ε) (hτ:0<τ.im):IsU τ ε⁻¹:=λz=>by
 rw[← h (ε⁻¹*z),Fl (hI h hτ)]
lemma K6 (h:IsU τ ε) (hτ:0<τ.im):‖ε‖=1:=by
 have H:∀ {ε},IsU τ ε→1≤‖ε‖:=fun {ε} h=>by
  by_contra! hl;obtain ⟨δ,hδ,hd⟩:=hY hτ;obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one hδ hl;have h1:∀ k:ℕ,z2 τ (ε^k):=λk=>by
   induction k with
   | zero=>simpa using z2.one
   | succ k ih=>rw[FH];exact (h _).2 ih
  exact EK k (hI h hτ) (hd _ (h1 k) (by rwa [E3]))
 have h1:=H (h.inv hτ);rw[D2] at h1;exact NX ((one_le_inv₀ (AL.2 (hI h hτ))).1 h1) (H h)
lemma Hq (hτ:0<τ.im):{ε:ℂ | IsU τ ε}.Finite:=by
 obtain ⟨δ,hδ,hd⟩:=HY hτ;have:Fi ({z | z2 τ z}∩Al (0:ℂ) 1:Set ℂ):=
  .of_forall_le_dist hδ λx y hn=>
   IS.1 λhl=>hn (CT (hd _ _ (x.2.1.sub y.2.1) hl));exact (((isCompact_closedBall 0 1).inter_left (H4 hτ)).finite ⟨this⟩).subset λε h=>
  ⟨by simpa using (h 1).2 z2.one,by simp[K6 h hτ]⟩
def UG (τ:ℂ) (hτ:0<τ.im):Subgroup ℂˣ where
 carrier:={ε | IsU τ ε}
 mul_mem' ha hb:=by simpa using IsU.mul ha hb
 one_mem':=by simpa using HX
 inv_mem' ha:=by simpa using IsU.inv ha hτ
lemma KF (hτ:0<τ.im):∃ N:ℕ,0< N∧∀ u:UG τ hτ,u^N=1:=by
 have:=(Hq hτ).to_subtype;have:Nn (UG τ hτ):=.of_injective
  (λu=>(⟨((u:ℂˣ):ℂ),u.2⟩:{ε:ℂ | IsU τ ε})) λu v h=>
   CT (M4 (A4 GG h));exact ⟨_,Nat.card_pos,λu=>pow_card_eq_one'⟩
lemma Ka (hτ:0<τ.im) {ε:ℂ} (hε:IsU τ ε) {d:ℕ->ℂ}
 (hd:∀ i j,i≠j→¬ z2 τ (d i-d j)) (J0:∀ i,z2 τ (ε*d i-d i)):ε=1:=by
 by_contra HS;obtain ⟨N,hN,h1⟩:=KF hτ;replace h1:ε^N=1:=by
  simpa using A4 (λu:UG τ hτ=>((u:ℂˣ):ℂ))
   (h1 ⟨Units.mk0 ε (hI hε hτ),hε⟩)
 have h2:=mul_geom_sum ε N;rw[h1,Cd] at h2;replace h2:=(Dp.1 h2).resolve_left (sub_ne_zero.2 HS);have h3:∀ i (j:ℕ),z2 τ (ε^j*d i-d i):=λi j=>by
  induction j with
  | zero=>simpa using z2.zero
  | succ j ih=>convert ((hε _).2 ih).add (J0 i) using 1;ring
 have h4:∀ i (k:ℕ),z2 τ ((∑ j∈Finset.range k,ε^j)*d i-k*d i):=λi k=>by
  induction k with
  | zero=>simpa using z2.zero
  | succ k ih=>
    convert ih.add (h3 i k) using 1
    rw[Finset.sum_range_succ];push_cast;ring
 choose m n hm using λi=>h4 i N;have:NeZero N:=⟨hN.ne'⟩
 obtain ⟨i,j,Y6,he⟩:=Finite.exists_ne_map_eq_of_infinite
  λi=>((m i:ZMod N),(n i:ZMod N))
 simp only[N3,ZMod.intCast_eq_intCast_iff_dvd_sub] at he;obtain ⟨⟨a,ha⟩,b,hb⟩:=he;refine hd j i Y6.symm ⟨-a,-b,BT (Nat.cast_ne_zero.2 hN.ne':(N:ℂ)≠0) ?_⟩;have ha:=A4 (Int.cast:ℤ->ℂ) ha;have hb:=A4 (Int.cast:ℤ->ℂ) hb;have h5:=hm i;have h6:=hm j;rw[h2] at h5 h6;push_cast at ha hb ⊢;linear_combination h5-h6-ha-τ*hb
end LatticeI
section InvFnI
def Ki (τ:ℂ) (q:ℂ->ℂ):Prop:=
 (∀ z,¬ z2 τ z→ Aa ℂ q z)∧
 (∀ ε z z',IsU τ ε→ z2 τ (z'-ε*z)→ q z'=q z)∧
 (∀ l,z2 τ l→ BM (λz=>‖q z‖) (𝓝[≠] l) EY)∧
 ∀ z,¬ z2 τ z→¬ ∀ᶠ y in 𝓝 z,q y=q z
lemma HW {τ:ℂ} (hτ:0<τ.im):∃ q,Ki τ q:=by
 let L:LN:=⟨1,τ,by
  refine EF.2 λs t h=>?_;have h1:=A4 Dv h;have h2:=A4 Fs h;simp[hτ.ne'] at h1;simp[h1] at h2;exact ⟨h2,h1⟩⟩
 have hL:∀ z,z∈L.lattice↔z2 τ z:=λz=>by
  rw[JH];exact exists₂_congr λm n=>by simp[L,Mp]
 let U:Le ℂ:=(Hq hτ).toFinset;have hU:∀ ε,ε∈U↔IsU τ ε:=λε=>(Hq hτ).mem_toFinset;let q:ℂ->ℂ:=λz=>∏ ε∈U,L.weierstrassP (ε*z);have Ju:∀ z,¬ z2 τ z→ Aa ℂ q z:=λz hz=>
  DifferentiableAt.fun_finsetProd λε hε=>
   (L.analyticOnNhd_weierstrassP _ λh=>hz (((hU ε).1 hε z).1 ((hL _).1 h))).differentiableAt.comp
    z (by fun_prop);have JD:∀ l,z2 τ l→ BM (λz=>‖q z‖) (𝓝[≠] l) EY:=λl hl=>by
  have hf:∀ ε∈U,BM (λz=>‖L.weierstrassP (ε*z)‖) (𝓝[≠] l) EY:=by
   intro ε hε;have hε:=(hU ε).1 hε;have h2:=tendsto_norm_atTop_iff_cobounded.2 (tendsto_cobounded_of_meromorphicOrderAt_neg
    (by rw[L.order_weierstrassP _ ((hL _).2 ((hε l).2 hl))];decide));refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨((Ap.mul continuous_id).tendsto
    l).mono_left A5,?_⟩);filter_upwards[AX] with z hz h using
    hz (BT (hI hε hτ) h)
  have:∀ s:Le ℂ,s.Nonempty→ s⊆U→
   BM (λz=>∏ ε∈s,‖L.weierstrassP (ε*z)‖) (𝓝[≠] l) EY:=by
   intro s hs;induction hs using Finset.Nonempty.cons_induction with
   | singleton a=>intro h;simpa using hf a (h (by simp))
   | cons a s ha hs ih=>
     intro h
     simp only[Finset.prod_cons]
     exact (hf a (h (by simp))).atTop_mul_atTop₀ (ih λx hx=>h (by simp[hx]))
  simpa[q,norm_prod] using this U ⟨1,(hU 1).2 HX⟩ Hh
 refine ⟨q,Ju,λη z z' hη hz=>?_,JD,λz hz hc=>?_⟩
 ·have h1:∀ ε∈U,L.weierstrassP (ε*z')=L.weierstrassP (ε*η*z):=λε hε=>by
   rw[← L.weierstrassP_add_coe (ε*η*z) ⟨ε*(z'-η*z),(hL _).2 (((hU ε).1 hε _).2 hz)⟩];congr 1;ring
  have h0:=hI hη hτ;exact (Finset.prod_congr rfl h1).trans (Finset.prod_nbij' (·*η) (·*η⁻¹)
   (λε hε=>(hU _).2 (((hU ε).1 hε).mul hη))
   (λε hε=>(hU _).2 (((hU ε).1 hε).mul (hη.inv hτ)))
   (λε _=>by field_simp) (λε _=>by field_simp) λε _=>rfl)
 ·have h1:{z | z2 τ z}.Countable:=by
   refine (countable_range λp:ℤ× ℤ=>(p.1:ℂ)+p.2*τ).mono ?_;rintro x ⟨m,n,h⟩;exact ⟨(m,n),h.symm⟩
  have h2:Ac ℂ q {z | z2 τ z}ᶜ:=λx hx=>(Ju x hx).differentiableWithinAt;have h3:=(h2.analyticOnNhd (H4 hτ).isOpen_compl).eqOn_of_preconnected_of_eventuallyEq
   (g:=λ_=>q z) analyticOnNhd_const (h1.isConnected_compl_of_one_lt_rank
    (by simp[Complex.rank_real_complex])).isPreconnected hz hc;obtain ⟨δ,hδ,hd⟩:=hY hτ;have h0:∀ᶠ y in 𝓝[≠] (0:ℂ),y∈Ah (0:ℂ) δ∧y≠0:=
   FK (A5 (Aw _ hδ)) AX;obtain ⟨y,h4,h5,h6⟩:=(((JD 0 z2.zero).eventually_gt_atTop ‖q z‖).and h0).exists;exact h4.ne' (A4 _ (h3 λh=>h6 (hd y h (by simpa using h5))))
end InvFnI
section MonodromyI
lemma Hz {E G:Type*} [Ad E] [F8 E]
 [Iw E] [Group G] (V:E→ Set E) (hV:∀ p,Av (V p)∧p∈V p)
 (c:E→ E→ E→ G)
 (KP:∀ p q r x,x∈V p→ x∈V q→ x∈V r→ c q r x*c p q x=c p r x)
 (Hp:∀ p q x,x∈V p→ x∈V q->∀ᶠ y in 𝓝 x,c p q y=c p q x) :
 ∃ h:E→ E→ G,(∀ p x,x∈V p->∀ᶠ y in 𝓝 x,h p y=h p x)∧
  ∀ p q x,x∈V p→ x∈V q→ h q x=c p q x*h p x:=by
 let _:Ad G:=⊥;have _:Fi G:=⟨rfl⟩
 let Z:MV E E G:=
  { baseSet:=V
    isOpen_baseSet:=λp=>(hV p).1
    indexAt:=id
    mem_baseSet_at:=λp=>(hV p).2
    coordChange:=λp q x v=>c p q x*v
    coordChange_self:=λp x hx v=>by
     simp[mul_eq_left.1 (KP p p p x hx hx hx)]
    continuousOn_coordChange:=λp q=>by
     rintro ⟨x,v⟩ ⟨⟨hx,Jq⟩,-⟩;refine (Bv.congr (f:=λ_=>c p q x*v) ?_).continuousWithinAt;rw[nhds_prod_eq,nhds_discrete G];filter_upwards[(Hp p q x hx Jq).prod_mk (show ∀ᶠ w in pure v,w=v from rfl)]
      with y hy;rw[hy.1,hy.2]
    coordChange_comp:=λp q r x hx v=>by
     rw[← Bw,KP p q r x hx.1.1 hx.1.2 hx.2] }
 have cov:N7 Z.proj:=Iy (F:=G) (E:=Z.Fiber);obtain ⟨Yf⟩:BX E:=inferInstance;obtain ⟨Φ,⟨-,hΦ⟩,-⟩:=cov.existsUnique_continuousMap_lifts (MJ E) Yf
  ⟨Yf,(1:G)⟩ rfl;have Yd:∀ x,(Φ x).proj=x:=λx=>Fg hΦ x;let u:E→ G:=λx=>(Φ x).snd;have key:∀ p x,Z.localTriv p (Φ x)=(x,c x p x*u x):=λp x=>by
  rw[Z.localTriv_apply];change ((Φ x).proj,c (Φ x).proj p (Φ x).proj*u x)=_;rw[Yd x]
 refine ⟨λp x=>c x p x*u x,λp x hx=>?_,λp q x hp hq=>?_⟩
 ·have h1:Aj (Z.localTriv p) (Φ x):=by
   refine (Z.localTriv p).continuousAt ((Z.localTriv p).mem_source.2 ?_);change (Φ x).proj∈V p;rwa [Yd x]
  filter_upwards[(BI.comp (h1.comp Φ.continuous.continuousAt)).eventually
   ((MO {(Z.localTriv p (Φ x)).2}).mem_nhds rfl)] with y hy;replace hy:(Z.localTriv p (Φ y)).2=(Z.localTriv p (Φ x)).2:=hy;simpa[key] using hy
 ·change c x q x*u x=c p q x*(c x p x*u x)
  rw[← Bw,KP x p q x (hV x).2 hp hq]
end MonodromyI
section LocalExtensionI
open Complex (exp log exp_log exp_add exp_nat_mul)
section
variable {n:ℕ} {F:Af n->ℂ} {c:Af n} {R:ℝ} (hF:Ac ℂ F (Ah c R))
include hF
lemma J6 {hJ:Af n} (HG:hJ∈Ah c R) (h:∀ᶠ z in 𝓝 hJ,F z=0) :
 ∀ z∈Ah c R,F z=0:=by
 intro z hz;let L:ℂ→ Af n:=λζ=>hJ+ζ•(z-hJ);have hL:B5 ℂ L:=by fun_prop
 have hc:EG ℝ (L ⁻¹' Ah c R):=
  ((Bk c R).translate_preimage_right hJ).linear_preimage
   ((LinearMap.toSpanSingleton ℂ (Af n) (z-hJ)).restrictScalars ℝ);have:=((hF.comp hL.differentiableOn λζ h=>h).analyticOnNhd
  (Ag.preimage hL.continuous)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
  hc.isPreconnected (show (0:ℂ)∈L ⁻¹' Ah c R by simpa[L] using HG)
  ((hL.continuous.tendsto' 0 hJ (by simp[L])).eventually h)
  (show (1:ℂ)∈L ⁻¹' Ah c R by simpa[L] using hz);simpa[L] using this
lemma H3 (h0:∃ z∈Ah c R,F z≠0):∀ z∈Ah c R,∃ᶠ y in 𝓝 z,F y≠0:=by
 obtain ⟨w,hw,h'⟩:=h0;exact λz hz h=>h' (J6 hF hz (h.mono λ_=>NS.1) w hw)
lemma Kb {G:Af n->ℂ} (hG:Ac ℂ G (Ah c R))
 (h0:∃ z∈Ah c R,F z≠0) (h1:∃ z∈Ah c R,G z≠0) :
 ∃ z∈Ah c R,F z*G z≠0:=by
 obtain ⟨z,hz,h⟩:=h0;have hb:=Ag.mem_nhds hz;obtain ⟨y,h1,h2,h3⟩:=((H3 hG h1 z hz).and_eventually
  (((hF.differentiableAt hb).continuousAt.eventually_ne h).and hb)).exists;exact ⟨y,h3,B6 h2 h1⟩
end
lemma hW {c z:Af 2} {R:ℝ} (hR:0< R) :
 z∈Ah c R↔‖z 0-c 0‖< R∧‖z 1-c 1‖< R:=by
 rw[Ci,Ih hR,Fin.forall_fin_two,Ay,Ay]
lemma Qb {τ:ℂ} (hτ:0<τ.im) {c:Af 2} {R:ℝ} (hR:0< R) {F:Af 2->ℂ}
 (hF:Ac ℂ F (Ah c R)) (hF0:∃ z∈Ah c R,F z≠0) {q:ℂ->ℂ}
 (hq:Ki τ q) (Ω:Set (Af 2)) (hΩ:Ω={z | z∈Ah c R∧z 0≠c 0})
 (V:Af 2→ Set (Af 2)) (δ:Af 2→ Af 2->ℂ)
 (e:Af 2→ Af 2→ Af 2→ UG τ hτ)
 (hV:∀ p∈Ω,Av (V p)∧p∈V p)
 (hδ:∀ p∈Ω,HN τ (δ p) p)
 (YU:∀ p∈Ω,F p≠0→¬ z2 τ (δ p p))
 (he:∀ p∈Ω,∀ p'∈Ω,∀ x∈Ω,x∈V p→ x∈V p'→
  z2 τ (δ p' x-((e p p' x:ℂˣ):ℂ)*δ p x)∧∀ᶠ y in 𝓝 x,e p p' y=e p p' x)
 (KP:∀ p∈Ω,∀ p'∈Ω,∀ p''∈Ω,∀ x∈Ω,x∈V p→ x∈V p'→ x∈V p''→
  e p' p'' x*e p p' x=e p p'' x) :
 ∃ ρ > 0,(∃ M,∀ p∈Ω,p∈Ah c ρ→ F p≠0→‖q (δ p p)‖≤ M)∨
  (∃ M,∀ p∈Ω,p∈Ah c ρ→ F p≠0→ q (δ p p)≠0∧‖(q (δ p p))⁻¹‖≤ M):=by
 let D:Set (ℂ× ℂ):={z:ℂ | z.re< Real.log R}×ˢ Ah (c 1) R;let π:ℂ× ℂ→ Af 2:=λw=>![c 0+exp w.1,w.2];have hπ:∀ w∈D,π w∈Ω:=λw hw=>by
  rw[hΩ];exact ⟨(hW hR).2 ⟨by
   simpa[π,Bx] using (Real.lt_log_iff_exp_lt hR).1 hw.1,
   by simpa[π,Ay] using hw.2⟩,by simp[π]⟩
 have Hl:Av D:=(BL Ch Ap).prod Ag;obtain ⟨N,hN,hU⟩:=KF hτ;obtain ⟨K,hK,aS,JS⟩:∃ K:ℂ× ℂ->ℂ,(∀ w,IsU τ (K w))∧
  (∀ x:D,∀ᶠ w in 𝓝 (x:ℂ× ℂ),
   z2 τ (K w*δ (π w) (π w)-K x*δ (π x) (π w)))∧
  ∀ (x y:D) (k:ℤ),y.1.1=x.1.1+N*k*(2*Real.pi*Aq)→
   y.1.2=x.1.2→ K y=K x:=by
  classical
  have Ji:EG ℝ D:=(CZ _).prod (Bk _ _);have _:=Hl.locallyPathConnectedSpace;have _:=Ji.contractibleSpace ⟨((Real.log R-1:ℝ),c 1),by simp[D,hR]⟩;have _:F8 D:=.ofContractible D;have Hx:∀ w:D,π w∈Ω:=λw=>hπ w w.2;have QG:A0 λw:D=>π w:=by
   refine FV λi=>?_;fin_cases i <;> simp[π] <;> fun_prop
  have hs:∀ x:D,π x∈V (π x):=λx=>(hV _ (Hx x)).2;have hn:∀ x:D,∀ᶠ y:D in 𝓝 x,π y∈V (π x):=λx=>
   QG.continuousAt.eventually ((hV _ (Hx x)).1.mem_nhds (hs x));obtain ⟨h,h1,h2⟩:=Hz (E:=D) (λp=>(λw:D=>π w) ⁻¹' V (π p))
   (λp=>⟨(hV _ (Hx p)).1.preimage QG,hs p⟩) (λp p' x=>e (π p) (π p') (π x))
   (λp p' p'' x=>KP _ (Hx p) _ (Hx p') _ (Hx p'') _ (Hx x))
   (λp p' x hx Jq=>QG.continuousAt.eventually
    (he _ (Hx p) _ (Hx p') _ (Hx x) hx Jq).2);let H:D→ UG τ hτ:=λx=>h x x;let T:D→ D:=λw=>⟨(w.1.1+2*Real.pi*Aq,w.1.2),
   by simpa using w.2.1,w.2.2⟩
  have aY:A0 T:=by
   apply Continuous.subtype_mk;fun_prop
  have QZ:∀ w:D,π (T w)=π w:=λw=>by simp[π,T,En]
  have aX:Mt λx=>(H x)⁻¹*H (T x):=by
   refine (D6 _).2 λx=>?_;filter_upwards[h1 x x (hs x),aY.continuousAt.eventually (h1 (T x) (T x) (hs (T x))),
    hn x] with y h3 h4 h5;have h6:=h2 (T x) (T y) (T y) (by simpa[QZ] using h5) (hs (T y));simp only[QZ] at h6;simp only[H];rw[h2 x y y h5 (hs y),h6,h3,h4,Lu,Bw,inv_mul_cancel_left]
  obtain ⟨hA⟩:BX D:=inferInstance;obtain ⟨μ,hμ⟩:∃ μ,∀ x,H (T x)=H x*μ:=⟨(H hA)⁻¹*H (T hA),λx=>by
   rw[← aX.apply_eq_of_preconnectedSpace x hA,mul_inv_cancel_left]⟩
  have hT:∀ (k:ℕ) (x y:D),y.1.1=x.1.1+k*(2*Real.pi*Aq)→
   y.1.2=x.1.2→ H y=H x*μ^k:=λk=>by
   induction k with
   | zero=>
     intro x y h3 h4
     rw[show y=x from CT (D3 (by simpa using h3) h4),pow_zero,Cv]
   | succ k ih=>
     intro x y h3 h4
     rw[ih (T x) y (by rw[h3];simp only[T];push_cast;ring) h4,hμ,FH,Bw]
  let K:ℂ× ℂ->ℂ:=λw=>
   (((if h:w∈D then (H ⟨w,h⟩)⁻¹ else 1:UG τ hτ):ℂˣ):ℂ)
  have Yz:∀ x:D,K x=(((H x)⁻¹:UG τ hτ):ℂˣ):=λx=>by
   simp only[K,NF x.2]
  refine ⟨K,λw=>(if h:w∈D then (H ⟨w,h⟩)⁻¹ else 1:UG τ hτ).2,λx=>?_,λx y k h3 h4=>?_⟩
  ·rw[Yz,← Hl.isOpenEmbedding_subtypeVal.map_nhds_eq,eventually_map];filter_upwards[h1 x x (hs x),hn x] with w h3 h4;have h6:=(((H w)⁻¹).2 _).2 (he _ (Hx x) _ (Hx w) _ (Hx w) h4 (hs w)).1;have h7:(H w)⁻¹*e (π x) (π w) (π w)=(H x)⁻¹:=by
    simp only[H];rw[h2 x w w h4 (hs w),h3,Lu,Bw,inv_mul_cancel,Cv]
   have h8:=A4 (λu:UG τ hτ=>((u:ℂˣ):ℂ)) h7;simp only[M5,N0] at h8;rw[Mi,← Bw,h8] at h6;rw[Yz];exact h6
  ·rw[Yz,Yz];obtain ⟨k,rfl | rfl⟩:=k.eq_nat_or_neg
   ·rw[hT (N*k) x y (by rw[h3];push_cast;ring) h4,EL,hU,IR,Cv]
   ·rw[hT (N*k) y x (by rw[h3];push_cast;ring) h4.symm,EL,hU,IR,Cv]
 let Q:Af 2→ Af 2:=λy=>![c 0+y 0^N,y 1];let w:Af 2->ℂ× ℂ:=λy=>(N*log (y 0),y 1)
 let r:ℝ:=min 1 R;have hr:0< r:=Df Dj hR;let c':Af 2:=![0,c 1];have hb:∀ y∈Ah c' r,‖y 0‖^N< R∧‖y 1-c 1‖< R:=λy hy=>by
  obtain ⟨h1,h2⟩:=(hW hr).1 hy;simp[c'] at h1 h2;obtain ⟨h1,h3⟩:=LD.1 h1;exact ⟨(pow_le_of_le_one (A2 _) h1.le hN.ne').trans_lt h3,
   h2.trans_le (AM _ _)⟩
 have JW:∀ y∈Ah c' r,Q y∈Ah c R:=λy hy=>
  (hW hR).2 (by simpa[Q] using hb y hy);have JE:∀ y∈Ah c' r,y 0≠0->w y∈D:=λy hy h0=>by
  have h1:=Real.log_lt_log (Mh (AL.2 h0) N) (hb y hy).1;rw[Real.log_pow] at h1;exact ⟨by simpa[w,CR] using h1,by simpa[w,Ay] using (hb y hy).2⟩
 have QF:∀ y:Af 2,y 0≠0→π (w y)=Q y:=λy h0=>by
  simp[π,w,Q,exp_nat_mul,Ba h0]
 have Jb:B5 ℂ Q:=by
  refine EP.2 λi=>?_;fin_cases i <;> simp[Q] <;> fun_prop
 let g:Af 2->ℂ:=λy=>K (w y)*δ (Q y) (Q y);have Qf:∀ ρ > 0,∀ p∈Ω,p∈Ah c (min (ρ^N) ρ)→
  ∃ y∈Ah c' ρ,y 0≠0∧Q y=p:=by
  intro ρ hρ p hp QO;rw[hΩ] at hp;obtain ⟨a,ha⟩:=IsAlgClosed.exists_pow_nat_eq (p 0-c 0) hN;obtain ⟨h1,h2⟩:=(hW (by positivity)).1 QO;refine ⟨![a,p 1],(hW hρ).2 ⟨?_,?_⟩,?_,?_⟩
  ·rw[← ha,E3] at h1;simpa[c'] using I3 N hρ.le (h1.trans_le (Bg _ _))
  ·simpa[c'] using h2.trans_le (AM _ _)
  ·rintro (rfl:a=0);exact sub_ne_zero.2 hp.2 (by rw[← ha,zero_pow hN.ne'])
  ·ext i;fin_cases i <;> simp[Q,ha]
 have aC:∃ y∈Ah c' r,y 0*F (Q y)≠0:=by
  have hX:Ac ℂ (λz:Af 2=>z 0-c 0) (Ah c R):=by fun_prop
  obtain ⟨p,hp,QO⟩:=((H3 (hF.mul hX) (Kb hF hX hF0
   ⟨![c 0+(R/2:ℝ),c 1],(hW hR).2 ⟨by simp[BU hR,hR],by simp[hR]⟩,
    by simp[hR.ne']⟩) c (An hR)).and_eventually
   (Aw c (Df (Mh hr N) hr))).exists;obtain ⟨h1,h2⟩:=MN.1 hp;obtain ⟨y,hy,h0,rfl⟩:=Qf r hr p (by
   rw[hΩ];exact ⟨Ar ((AM _ _).trans (AM _ _)) QO,
    sub_ne_zero.1 h2⟩) QO
  exact ⟨y,hy,B6 h0 h1⟩
 have Yx:∀ y∈Ah c' r,y 0*F (Q y)≠0→¬ z2 τ (g y)∧∃ G:Af 2->ℂ,
  ∀ᶠ y' in 𝓝 y,Aa ℂ G y'∧z2 τ (g y'-G y'):=by
  intro y hy HS;obtain ⟨h0,JY⟩:=MN.1 HS;have Qq:=JE y hy h0;have QM:=hπ _ Qq;rw[QF y h0] at QM;obtain ⟨G,hG⟩:=hδ _ QM;refine ⟨λh=>YU _ QM JY ((hK _ _).1 h),λy'=>K (w y)*G (Q y'),?_⟩;let v:Af 2->ℂ× ℂ:=λy'=>
   (N*(log (y 0)+log (y' 0/y 0)),y' 1)
  have hv:BM v (𝓝 y) (𝓝 (w y)):=by
   rw[← show v y=w y by simp[v,w,Ff h0]];exact (Bv.mul (Bv.add
    (((DZ 0).continuousAt.div_const _).clog (by simp[h0])))).prodMk
    (DZ 1).continuousAt
  filter_upwards[hv.eventually (aS ⟨w y,Qq⟩),hv.eventually (Hl.mem_nhds Qq),
   (DZ 0).continuousAt.eventually_ne h0,
   Jb.continuous.continuousAt.eventually hG,Ag.mem_nhds hy] with y' h1 h2 h3 h4 h5;refine ⟨(h4.1.comp y' Jb.differentiableAt).const_mul _,?_⟩;have he:exp (log (y' 0)) =
   exp (log (y 0)+log (y' 0/y 0)):=by
   rw[En,Ba h3,Ba h0,
    Ba (C7 h3 h0),Bs _ h0]
  obtain ⟨m,hm⟩:=DI.1 he;have h6:K (w y')=K (v y'):=JS ⟨v y',h2⟩ ⟨w y',JE y' h5 h3⟩ m
   (by simp only[w,v,hm];ring) rfl;have h7:π (v y')=Q y':=by
   rw[← QF y' h3];simp only[π,v,w,exp_nat_mul,he]
  have h8:=h1.add ((hK (w y) _).2 h4.2);simp only[h7,QF y h0,← h6] at h8;convert h8 using 1;simp only[g];ring
 obtain ⟨G,Qs,hG⟩:=zI hτ hr
  (FD (by fun_prop) (hF.comp Jb.differentiableOn JW)) aC Yx;have hf:∀ C:ℂ→ Prop,(∀ᶠ z in 𝓝 (G c'),¬ z2 τ z→ C (q z))→
  ∃ ρ > 0,∀ p∈Ω,p∈Ah c ρ→ F p≠0→ C (q (δ p p)):=λC hC=>by
  obtain ⟨ρ,hρ,h⟩:=As.1
   (((Qs.differentiableAt (Aw _ hr)).continuousAt.eventually hC).and
    (Aw c' hr));refine ⟨min (ρ^N) ρ,by positivity,λp hp QO Yy=>?_⟩;obtain ⟨y,hy,h0,rfl⟩:=Qf ρ hρ p hp QO;obtain ⟨h1,h2⟩:=h y hy;have h3:=hG y h2 (B6 h0 Yy);rw[← hq.2.1 (K (w y)) (δ (Q y) (Q y)) (g y) (hK _) (by rw[Cd];exact z2.zero),
   hq.2.1 1 (G y) (g y) HX (by rwa [CD])];exact h1 λh5=>(Yx y h2 (B6 h0 Yy)).1 (by simpa using h3.add h5)
 by_cases hL:z2 τ (G c')
 ·obtain ⟨ρ,hρ,h⟩:=hf (λz=>z≠0∧‖z⁻¹‖≤1) (by
   filter_upwards[CE.1 ((hq.2.2.1 _ hL).eventually_ge_atTop 1)]
    with z hz hn;have h1:=hz λh:z=G c'=>hn (h ▸ hL);exact ⟨AL.1 (Dj.trans_le h1),by
    rw[D2];exact DC h1⟩)
  exact ⟨ρ,hρ,.inr ⟨1,h⟩⟩
 ·obtain ⟨ρ,hρ,h⟩:=hf (λz=>‖z‖≤‖q (G c')‖+1)
   (((hq.1 _ hL).continuousAt.norm.eventually (LF (E8 _))).mono
    λ_ h _=>h);exact ⟨ρ,hρ,.inl ⟨_,h⟩⟩
end LocalExtensionI
section P1I
lemma Kl {n:ℕ} {c:Af n} {R:ℝ} (hR:0< R) {F:Af n->ℂ}
 (hF:Ac ℂ F (Ah c R)) (hF0:∃ z∈Ah c R,F z≠0) {φ:Af n->ℂ}
 (hφ:∀ z∈Ah c R,F z≠0→ Aa ℂ φ z) {M:ℝ}
 (hM:∀ z∈Ah c R,F z≠0→‖φ z‖≤ M) :
 ∃ ρ > 0,ρ≤ R∧∃ ψ:Af n->ℂ,Ac ℂ ψ (Ah c ρ)∧
  ∀ z∈Ah c ρ,F z≠0→φ z=ψ z:=by
 have hτ:0< Aq.im:=by simp
 obtain ⟨δ,hδ,hd⟩:=hY hτ;obtain ⟨δ₂,Qx,Ys⟩:=CI.1 (H4 hτ).isOpen_compl _ (H2 hτ);let κ:ℝ:=min δ₂ (δ/4);have hκ:0<κ:=Df Qx (by positivity);have aW:κ≤δ/4:=AM _ _;let η:ℝ:=κ/(|M| +1);have hη:0<η:=by positivity
 have hs:∀ z∈Ah c R,F z≠0→‖(η:ℂ)*φ z‖<κ:=λz hz h0=>by
  rw[Bi,AU,Real.norm_eq_abs,BU hη,CY,
   FT (by positivity)];exact mul_lt_mul_of_pos_left (((hM z hz h0).trans (Ef M)).trans_lt (E8 _)) hκ
 obtain ⟨G,Qs,hG⟩:=zI hτ hR hF hF0 (g:=λz=>η*φ z+1/2)
  λz hz h0=>⟨λh=>Ys (by
   rw[Ci,Ay,add_sub_cancel_right];exact (hs z hz h0).trans_le (Bg _ _)) h,λz=>η*φ z+1/2,by
   have hb:=Ag.mem_nhds hz;filter_upwards[(hF.differentiableAt hb).continuousAt.eventually_ne h0,hb] with y hy K2;exact ⟨((hφ y K2 hy).const_mul _).add_const _,by rw[Cd];exact z2.zero⟩⟩
 obtain ⟨ρ,hρ,hb⟩:=As.1
  (((Qs.differentiableAt (Aw c hR)).continuousAt.eventually
   (Aw _ (show 0<δ/4 by positivity))).and (Aw c hR));obtain ⟨a,h0,ha⟩:=((H3 hF hF0 c (An hR)).and_eventually
  (Aw c hρ)).exists;refine ⟨min ρ R,Df hρ hR,AM _ _,
  λz=>(G z+(η*φ a+1/2-G a)-1/2)*(η:ℂ)⁻¹,
  ((Qs.mono (Ar (AM _ _))).add_const _ |>.sub_const _).mul_const _,
  λz hz Hb=>?_⟩;obtain ⟨h4,h1⟩:=hb z (Ar (Bg ρ R) hz);obtain ⟨h5,h2⟩:=hb a ha;replace h4:Dm (G z) (G c)<δ/4:=h4;replace h5:Dm (G a) (G c)<δ/4:=h5;rw[Ay] at h4 h5;have h6:=hd _ ((hG z h1 Hb).sub (hG a h2 h0)) (by
  rw[show (η*φ z+1/2-G z-(η*φ a+1/2-G a):ℂ) =
   (η*φ z-η*φ a)+((G a-G c)-(G z-G c)) by ring];linarith[BC (η*φ z-η*φ a) ((G a-G c)-(G z-G c)),
   By (η*φ z) (η*φ a),By (G a-G c) (G z-G c),hs z h1 Hb,
   hs a h2 h0])
 rw[eq_mul_inv_iff_mul_eq₀ (Ga.2 hη.ne')];linear_combination h6
lemma hZ {n:ℕ} {M:Type} [Ad M] {C:AZ n M}
 {E:Type*} [Am E] [A6 ℂ E] {u:M→ E} {i x:M}
 (hi:x∈(C i).source)
 (h:Aa ℂ (λz=>u ((C i).symm z)) (C i x)):Aj u x:=by
 refine (h.continuousAt.comp (f:=C i) ((C i).continuousAt hi)).congr ?_;filter_upwards[(C i).open_source.mem_nhds hi] with y hy;simp only[Function.comp,(C i).left_inv hy]
variable {S:Type} [Ad S] [A3 S] {B:AZ 2 S} {t:ℕ}
 {W:S→ Af (t+1)}
lemma KN (hPB:Ae B W) (hconst:∀ h:zU B,h.z0) (φ:S->ℂ)
 (hφ:∀ s₀,∃ R > 0,Ah (B s₀ s₀) R⊆(B s₀).target∧∃ F:Af 2->ℂ,
  Ac ℂ F (Ah (B s₀ s₀) R)∧(∃ z∈Ah (B s₀ s₀) R,F z≠0)∧
  (∀ z∈Ah (B s₀ s₀) R,F z≠0→ Aa ℂ (λz=>φ ((B s₀).symm z)) z)∧
  ((∃ M,∀ z∈Ah (B s₀ s₀) R,F z≠0→‖φ ((B s₀).symm z)‖≤ M)∨
   (∃ M,∀ z∈Ah (B s₀ s₀) R,F z≠0→φ ((B s₀).symm z)≠0∧
    ‖(φ ((B s₀).symm z))⁻¹‖≤ M))) :
 ∃ k:ℂ,∀ s₀,∃ R > 0,Ah (B s₀ s₀) R⊆(B s₀).target∧∃ F:Af 2->ℂ,
  Ac ℂ F (Ah (B s₀ s₀) R)∧(∃ z∈Ah (B s₀ s₀) R,F z≠0)∧
  ∀ z∈Ah (B s₀ s₀) R,F z≠0→φ ((B s₀).symm z)=k:=by
 have QX:∀ s₀,∃ (ρ:ℝ) (F u v:Af 2->ℂ),0<ρ∧
  Ah (B s₀ s₀) ρ⊆(B s₀).target∧Ac ℂ F (Ah (B s₀ s₀) ρ)∧
  (∃ z∈Ah (B s₀ s₀) ρ,F z≠0)∧Ac ℂ u (Ah (B s₀ s₀) ρ)∧
  Ac ℂ v (Ah (B s₀ s₀) ρ)∧(u=1∨v=1)∧
  ∀ z∈Ah (B s₀ s₀) ρ,F z≠0→ v z≠0∧u z=φ ((B s₀).symm z)*v z:=by
  intro s₀;obtain ⟨R,hR,K1,F,hF,hF0,hd,hb⟩:=hφ s₀;have HS:∀ ρ > 0,∃ z∈Ah (B s₀ s₀) ρ,F z≠0:=λρ hρ=>by
   obtain ⟨z,hz,Q4⟩:=((H3 hF hF0 _ (An hR)).and_eventually
    (Aw _ hρ)).exists;exact ⟨z,Q4,hz⟩
  rcases hb with ⟨M,hM⟩ | ⟨M,hM⟩
  ·obtain ⟨ρ,hρ,QA,ψ,hψ,h⟩:=Kl hR hF hF0 hd hM;have hs:=Ar (x:=B s₀ s₀) QA;exact ⟨ρ,F,ψ,1,hρ,hs.trans K1,hF.mono hs,HS ρ hρ,hψ,Bt 1,
    G7 rfl,λz hz h0=>⟨Br,by simp[h z hz h0]⟩⟩
  ·obtain ⟨ρ,hρ,QA,ψ,hψ,h⟩:=Kl hR hF hF0 (φ:=λz=>(φ ((B s₀).symm z))⁻¹)
    (λz hz h0=>(hd z hz h0).inv (hM z hz h0).1) λz hz h0=>(hM z hz h0).2;have hs:=Ar (x:=B s₀ s₀) QA;refine ⟨ρ,F,1,ψ,hρ,hs.trans K1,hF.mono hs,HS ρ hρ,Bt 1,hψ,
    Nk rfl,λz hz h0=>?_⟩;have h1:=(hM z (hs hz) h0).1;rw[← h z hz h0];exact ⟨Lv h1,(Ml h1).symm⟩
 choose ρ F u v hρ QN hF hF0 hu hv QP Js using QX;let U:S→ Set S:=λi=>(B i).source∩B i ⁻¹' Ah (B i i) (ρ i);have YE:∀ i,Av (U i):=λi=>(B i).isOpen_inter_preimage Ag;have J8:∀ i,i∈U i:=λi=>⟨hPB.1 i,An (hρ i)⟩
 have KO:∀ i,∀ s∈U i,F i (B i s)≠0→
  v i (B i s)≠0∧u i (B i s)=φ s*v i (B i s):=λi s hs h0=>by
  have:=Js i _ hs.2 h0;rwa [(B i).left_inv hs.1] at this
 have hhol:∀ {G:S→ Af 2->ℂ},(∀ i,Ac ℂ (G i) (Ah (B i i) (ρ i)))→
  ∀ i k s,s∈(B i).source→ s∈U k→
   Aa ℂ (λz=>G k (B k ((B i).symm z))) (B i s):=fun {G} hG i k s hi hk=>
  Au (B i s) (g:=G k) (by
   rw[(B i).left_inv hi];exact (hG k).differentiableAt (Ag.mem_nhds hk.2)) (hPB.2.1 i k s hi hk.1)
 have hc:∀ {G:S→ Af 2->ℂ},(∀ i,Ac ℂ (G i) (Ah (B i i) (ρ i)))→
  ∀ i,∀ s∈U i,Aj (λs=>G i (B i s)) s:=λhG i s hs=>
  hZ hs.1 (hhol hG i i s hs.1 hs);have KR:∀ i,∀ s∈U i,∃ᶠ x in 𝓝 s,x∈U i∧F i (B i x)≠0:=λi s hs=>by
  have h1:=(B i).map_source hs.1;have h2:BM (B i).symm (𝓝 (B i s)) (𝓝 s):=by
   have:=(B i).continuousAt_symm h1;rwa [Aj,(B i).left_inv hs.1] at this
  refine h2.frequently (((H3 (hF i) (hF0 i) _ hs.2).and_eventually
   ((h2.eventually ((YE i).mem_nhds hs)).and ((B i).open_target.mem_nhds h1))).mono ?_);rintro z ⟨h3,h4,h5⟩;exact ⟨h4,by rwa [(B i).right_inv h5]⟩
 have HZ:∀ i k,∀ s∈U i∩U k,
  u i (B i s)*v k (B k s)=v i (B i s)*u k (B k s):=λi k s hs=>by
  have hO:∀ x∈U i∩U k,u i (B i x)*v k (B k x)≠v i (B i x)*u k (B k x)→
   ∀ᶠ y in 𝓝 x,y∈U i∩U k∧
    u i (B i y)*v k (B k y)≠v i (B i y)*u k (B k y):=λx hx h=>
   CU (((YE i).inter (YE k)).mem_nhds hx)
    (((((hc hu i x hx.1).mul (hc hv k x hx.2)).sub ((hc hv i x hx.1).mul
     (hc hu k x hx.2))).eventually_ne (sub_ne_zero.2 h)).mono λ_ h=>sub_ne_zero.1 h);by_contra HS;obtain ⟨x,⟨-,h1⟩,hx,h2⟩:=((KR i s hs.1).and_eventually (hO s hs HS)).exists;obtain ⟨y,⟨hy,h3⟩,⟨K2,h4⟩,h5⟩:=((KR k x hx.2).and_eventually
   ((hO x hx h2).and ((hc hF i x hx.1).eventually_ne h1))).exists;exact h4 (by rw[(KO i y K2.1 h5).2,(KO k y hy h3).2];ring)
 have J3:∀ i z,u i z≠0∨v i z≠0:=λi z=>
  (QP i).imp (λh=>by simp[h]) λh=>by simp[h]
 classical
 let H:zU B:=
  { U:=U
    f₀:=λi s=>u i (B i s)
    f₁:=λi s=>v i (B i s)
    a:=λi k s=>if v i=1 then v k (B k s) else u k (B k s)
    hU:=λi=>⟨YE i,J8 i,AY⟩
    hnonvan:=λi s _=>J3 i _
    hhol₀:=λi s hs=>hhol hu i i s hs.1 hs
    hhol₁:=λi s hs=>hhol hv i i s hs.1 hs
    ha_ne:=λi k s hs h=>by
     have h1:=HZ i k s hs;have h2:=J3 k (B k s);by_cases h3:v i=1
     ·simp only[Fm h3] at h;simp[h3,h] at h1;simp[← h1,h] at h2
     ·simp only[Ep h3] at h;simp[(QP i).resolve_right h3,h] at h1;simp[h1,h] at h2
    ha_hol:=λi k s hs=>by
     by_cases h:v i=1
     ·simp only[Fm h];exact hhol hv i k s hs.1.1 hs.2
     ·simp only[Ep h];exact hhol hu i k s hs.1.1 hs.2
    htrans₀:=λi k s hs=>by
     by_cases h:v i=1
     ·have h1:v i (B i s)=1:=by simp[h]
      simp only[Fm h];linear_combination -HZ i k s hs-u k (B k s)*h1
     ·simp[h,(QP i).resolve_right h]
    htrans₁:=λi k s hs=>by
     by_cases h:v i=1
     ·simp[h]
     ·have h1:u i (B i s)=1:=by simp[(QP i).resolve_right h]
      simp only[Ep h];linear_combination HZ i k s hs-v k (B k s)*h1 }
 have Ks:∀ i,∀ s∈U i,F i (B i s)≠0→
  v s (B s s)≠0∧u s (B s s)=φ s*v s (B s s):=λi s hs h0=>by
  obtain ⟨h1,h2⟩:=KO i s hs h0;have h3:=HZ i s s ⟨hs,J8 s⟩;rw[h2] at h3;have h4:u s (B s s)=φ s*v s (B s s):=BT h1 (by linear_combination -h3);exact ⟨λh5=>(J3 s (B s s)).elim (λh=>h (by rw[h4,h5,BG])) λh=>h h5,h4⟩
 obtain ⟨Q6⟩:BX S:=inferInstance;obtain ⟨s₁,Hn,h₁⟩:=(KR Q6 Q6 (J8 Q6)).exists;refine ⟨φ s₁,λi=>⟨ρ i,hρ i,QN i,F i,hF i,hF0 i,λz hz h0=>?_⟩⟩;have hr:=(B i).right_inv (QN i hz);obtain ⟨h1,h2⟩:=Ks i ((B i).symm z) ⟨(B i).map_target (QN i hz),by
  rwa [Bb,hr]⟩ (by rwa [hr])
 obtain ⟨h3,h4⟩:=Ks Q6 s₁ Hn h₁;have h5:u _ _*v _ _=v _ _*u _ _:=hconst H ((B i).symm z) s₁;rw[h2,h4] at h5;exact C4 (B6 h1 h3) (by linear_combination h5)
end P1I
section FramesI
section
variable {τ:ℂ}
lemma HR {E:Type*} [Ad E] {s:Set E} (hs:BO s)
 {k:E->ℂ} (h:∀ x∈s,∀ᶠ y in 𝓝 x,z2 τ (k y-k x)) :
 ∀ x∈s,∀ y∈s,z2 τ (k y-k x):=λx hx y hy=>
 hs.induction₂ (λa b=>z2 τ (k b-k a)) (λa ha=>A5 (h a ha))
  (λa b c _ _ _ h1 h2=>by simpa using h1.add h2) (λa b _ _ h1=>by simpa using h1.neg)
  hx hy
lemma Ho (hτ:0<τ.im) {g G G':ℂ->ℂ} {t:ℂ}
 (h:∀ᶠ y in 𝓝 t,Aa ℂ G y∧z2 τ (g y-G y))
 (h':∀ᶠ y in 𝓝 t,Aa ℂ G' y∧z2 τ (g y-G' y)):deriv G t=deriv G' t:=by
 have h1:∀ᶠ y in 𝓝 t,G y-G' y=G t-G' t:=hS hτ
  (h.self_of_nhds.1.continuousAt.sub h'.self_of_nhds.1.continuousAt) (by
   filter_upwards[h,h'] with y hy K2;simpa using K2.2.sub hy.2)
 have h3:G =ᶠ[𝓝 t] λy=>G' y+(G t-G' t):=h1.mono λy hy=>by
  linear_combination hy
 rw[h3.deriv_eq,MR]
lemma K4 (hτ:0<τ.im) {g:ℂ->ℂ} (hg:∀ z,HN τ g z)
 (YK:∀ z l,z2 τ l→ z2 τ (g (z+l)-g z)) :
 ∃ ε c,∀ z,z2 τ (g z-(ε*z+c)):=by
 choose G hG using hg;let a:ℂ->ℂ:=λz=>deriv (G z) z;have ha:∀ z,∀ᶠ y in 𝓝 z,a y=deriv (G z) y:=λz=>
  (hG z).eventually_nhds.mono λy hy=>Ho hτ (hG y) hy;have hd:B5 ℂ a:=λz=>by
  obtain ⟨O,hO,Kv,hz⟩:=AP.1 (hG z);exact ((Fq (λy hy=>(hO y hy).1.differentiableWithinAt)
   Kv).differentiableAt (Kv.mem_nhds hz)).congr_of_eventuallyEq (ha z)
 have hp:∀ z l,z2 τ l→ a (z+l)=a z:=λz l hl=>by
  have h1:∀ᶠ y in 𝓝 z,Aa ℂ (λy=>G (z+l) (y+l)) y∧
   z2 τ (g y-G (z+l) (y+l)):=by
   filter_upwards[((Ei l).tendsto z).eventually (hG (z+l))] with y hy;refine ⟨hy.1.comp y (CO.add_const l),?_⟩;convert hy.2.sub (YK y l hl) using 1;ring
  change deriv (G (z+l)) (z+l)=deriv (G z) z;rw[← Ho hτ h1 (hG z),deriv_comp_add_const]
 have hb:LB (M6 a):=by
  refine ((C0.prod C0).image (s:=Icc (0:ℝ) 1×ˢ Icc (0:ℝ) 1)
   (f:=λp:ℝ× ℝ=>a (p.1+p.2*τ))
   (hd.continuous.comp (by fun_prop))).isBounded.subset ?_;rintro _ ⟨z,rfl⟩;let y:ℝ:=z.im/τ.im;let x:ℝ:=z.re-y*τ.re;refine ⟨(CA x,CA y),⟨⟨Dx _,(Dy _).le⟩,
   Dx _,(Dy _).le⟩,?_⟩;refine (hp _ ((⌊x⌋:ℂ)+⌊y⌋*τ) ⟨_,_,rfl⟩).symm.trans (A4 a ?_);rw[show z=(x:ℂ)+y*τ by apply DG <;> simp[x,y,hτ.ne']];simp only[← Int.self_sub_floor];push_cast;ring
 have hc:∀ z,a z=a 0:=λz=>hd.apply_eq_apply_of_bounded hb z 0;refine ⟨a 0,g 0,λz=>?_⟩;have h1:=HR (τ:=τ) Ey (k:=λz=>g z-a 0*z) (λz _=>by
  obtain ⟨ρ,hρ,hb⟩:=As.1 ((hG z).and (ha z));have h0:∀ w∈Ah z ρ,AT (λy=>G z y-a 0*y) 0 w:=λw hw=>by
   have h1:AT (λy=>G z y-a 0*y) (deriv (G z) w-a 0*1) w:=
    (hb w hw).1.1.hasDerivAt.sub ((Cr w).const_mul (a 0));rwa [← (hb w hw).2,hc w,Cv,Cd] at h1
  filter_upwards[Aw z hρ] with y hy;have h2:G z y-a 0*y=G z z-a 0*z:=
   Ag.is_const_of_deriv_eq_zero (Bk z ρ).isPreconnected
    (λw hw=>(h0 w hw).differentiableAt.differentiableWithinAt)
    (λw hw=>(h0 w hw).deriv) hy (An hρ);convert (hb y hy).1.2.sub (hb z (An hρ)).1.2 using 1;linear_combination h2) 0 trivial z trivial
 convert h1 using 1;simp;ring
end
section
variable {n:ℕ} {M E E':Type*} [Ad M] [Am E] [A6 ℂ E]
 [Am E'] [A6 ℂ E']
lemma YA (φ:Ai M (Af n)) {T:M→ E} {p:E'→ M} {e:E'}
 (hp:Aj p e) (hs:p e∈φ.source)
 (hT:Aa ℂ (λz=>T (φ.symm z)) (φ (p e)))
 (h:Aa ℂ (λz=>φ (p z)) e):Aa ℂ (λz=>T (p z)) e:=by
 refine (Au e (g:=λz=>T (φ.symm z)) hT h).congr_of_eventuallyEq ?_;filter_upwards[hp.eventually (φ.open_source.mem_nhds hs)] with z hz;simp only[Function.comp,φ.left_inv hz]
end
variable {X S:Type} [Ad X] [Ad S]
 {A:AZ 3 X} {B:AZ 2 S} {r t:ℕ} {Z:X→ Af (r+1)} {W:S→ Af (t+1)}
 {f:X→ S}
lemma Hc {n m:ℕ} {M:Type} [Ad M] {C:AZ n M} {Y:M→ Af (m+1)}
 (hC:Ae C Y) {E:Type*} [Am E] [A6 ℂ E] {u:M→ E}
 {i j x:M} (hi:x∈(C i).source) (hj:x∈(C j).source)
 (h:Aa ℂ (λz=>u ((C j).symm z)) (C j x)) :
 Aa ℂ (λz=>u ((C i).symm z)) (C i x):=
 YA (C j) ((C i).continuousAt_symm ((C i).map_source hi)) (by rwa [(C i).left_inv hi])
  (by rwa [(C i).left_inv hi]) (hC.2.1 i j x hi hj)
lemma hB {τ:ℂ} {V:Set S} {P:S->ℂ→ X}
 (h:zZ A B f V (λ_=>1) (λ_=>τ) P) {s:S} (hs:s∈V) (a b:ℂ) :
 P s a=P s b↔z2 τ (a-b):=by
 rw[h.2.2.2.2.2.1 s hs a b];simp[z2]
lemma HT (hPA:Ae A Z) (hPB:Ae B W) {τ:ℂ} {V:Set S}
 {P:S->ℂ→ X} (h:zZ A B f V (λ_=>1) (λ_=>τ) P) (hV:Av V)
 (Kp:V⊆(zY A B f)ᶜ) {σ:S→ X} (hσ:Ku A B f σ) {s:S} (hs:s∈V) {H0:ℂ}
 (KJ:P s H0=σ s) :
 ∃ G:S->ℂ,G s=H0∧∀ᶠ s' in 𝓝 s,P s' (G s')=σ s'∧
  Aa ℂ (λz=>G ((B s').symm z)) (B s' s'):=by
 obtain ⟨T,hT,HP⟩:=h.2.2.2.2.2.2.2.2 s hs H0;rw[KJ] at hT HP;refine ⟨λs=>T (σ s),hT,?_⟩;filter_upwards[(hσ s (Kp hs)).2.1.eventually HP,hV.mem_nhds hs] with s h1 h2;obtain ⟨h3,h4,h5⟩:=hσ s (Kp h2);have hi:=hPA.1 (σ s);have hl:=(B s).left_inv (hPB.1 s);refine ⟨by simpa only[h3] using h1.1,YA (A (σ s)) (p:=λz=>σ ((B s).symm z))
  (Bh (g:=σ) (by rwa [hl]) ((B s).continuousAt_symm
   ((B s).map_source (hPB.1 s)))) (by rwa [hl]) (by rw[hl];exact h1.2 _ hi) (h5 _ hi)⟩
lemma HQ (hPA:Ae A Z) (hPB:Ae B W)
 {τ:ℂ} (hτ:0<τ.im) {V V':Set S} {P P':S->ℂ→ X} {s:S} (hs:s∈V) (HA:s∈V')
 (h:zZ A B f V (λ_=>1) (λ_=>τ) P) (h':zZ A B f V' (λ_=>1) (λ_=>τ) P') :
 ∃ ε c,IsU τ ε∧∀ t,P' s t=P s (ε*t+c):=by
 have hu:=hB h' HA;obtain ⟨-,-,-,h4,-,-,h7,h8,-⟩:=h';choose g hg using λt=>h.2.2.2.2.1 s hs _ (h4 s HA t);have hc:∀ t,Aj (P' s) t:=λt=>
  (h7 s HA t).comp (f:=λt=>(s,t)) (by fun_prop);obtain ⟨ε,c,he⟩:=K4 hτ (g:=g) (λz=>by
  obtain ⟨T,hT,HP⟩:=h.2.2.2.2.2.2.2.2 s hs (g z);rw[hg z] at hT HP;refine ⟨λt=>T (P' s t),?_⟩;filter_upwards[(hc z).eventually HP] with y hy;have hi:=hPA.1 (P' s y);refine ⟨YA (A (P' s y)) (hc y) hi (hy.2 _ hi) ?_,?_⟩
  ·simpa[Function.comp_def,(B s).left_inv (hPB.1 s)] using
    (h8 s HA y _ hi).comp y (f:=λt:ℂ=>(B s s,t)) (by fun_prop)
  ·rw[← hB h hs,hg y];simpa only[h4 s HA y] using hy.1.symm) (λz l hl=>by
  rw[← hB h hs,hg,hg,hu];simpa using hl)
 have hf:∀ t,P' s t=P s (ε*t+c):=λt=>by
  rw[← hg t,hB h hs];exact he t
 refine ⟨ε,c,λz=>?_,hf⟩;have h1:=hu z 0;rw[hf z,hf 0,hB h hs] at h1;simpa using h1
lemma Q7 {τ:ℂ} (hτ:0<τ.im) {o:S→ X} {V:Set S} {P:S->ℂ→ X}
 (h:Hw A B f τ o V P) {ε:ℂ} (hε:IsU τ ε):Hw A B f τ o V (λs t=>P s (ε*t)):=by
 obtain ⟨hV,Kp,hU,h0⟩:=h;have hu:=@hB _ _ _ _ _ _ _ _ _ _ hU;obtain ⟨h1,h2,h3,h4,h5,-,h7,h8,h9⟩:=hU;have hc:=Fl (hI hε hτ);refine ⟨hV,Kp,⟨h1,h2,h3,λs hs t=>h4 s hs _,λs hs x hx=>?_,λs hs t t'=>?_,
  λs hs t=>?_,λs hs t i hi=>?_,λs hs t=>?_⟩,λs hs=>by simp[h0 s hs]⟩
 ·obtain ⟨t,ht⟩:=h5 s hs x hx;exact ⟨ε⁻¹*t,by simpa only[hc] using ht⟩
 ·rw[hu hs,← Mi,hε];simp[z2]
 ·exact AK (x:=(s,t)) (g:=λq:S× ℂ=>P q.1 q.2)
   (f:=λq:S× ℂ=>(q.1,ε*q.2)) (h7 s hs (ε*t)) (by fun_prop) rfl
 ·exact (h8 s hs (ε*t) i hi).comp (B s s,t)
   (f:=λq:Af 2× ℂ=>(q.1,ε*q.2)) (by fun_prop)
 ·obtain ⟨T,hT,HP⟩:=h9 s hs (ε*t);refine ⟨λx=>ε⁻¹*T x,by simp only[hT,IX (hI hε hτ)],?_⟩;filter_upwards[HP] with x hx;exact ⟨by simpa only[hc] using hx.1,λi hi=>(hx.2 i hi).const_mul _⟩
lemma Kf (hPA:Ae A Z) (hPB:Ae B W) (hEll:C9 A B f)
 {τ:ℂ} {V:Set S} {P:S->ℂ→ X}
 (h:zZ A B f V (λ_=>1) (λ_=>τ) P) (hV:Av V) (Kp:V⊆(zY A B f)ᶜ)
 {o:S→ X} (ho:Ku A B f o) {s₀:S} (hs₀:s₀∈V) :
 ∃ V' P',s₀∈V'∧V'⊆V∧Hw A B f τ o V' P':=by
 obtain ⟨H0,KJ⟩:=h.2.2.2.2.1 s₀ hs₀ _ (ho s₀ (Kp hs₀)).1;obtain ⟨G,-,hG⟩:=HT hPA hPB h hV Kp ho hs₀ KJ;obtain ⟨Yn,Kk,Qo,Hn⟩:=AP.1 hG;have hu:=@hB _ _ _ _ _ _ _ _ _ _ h;obtain ⟨h1,h2,h3,h4,h5,-,h7,h8,h9⟩:=h;refine ⟨V∩Yn,λs t=>P s (t+G s),⟨hs₀,Hn⟩,AY,hV.inter Qo,
  AY.trans Kp,⟨λs hs=>h1 s hs.1,λs hs=>h2 s hs.1,
   λs hs=>h3 s hs.1,λs hs t=>h4 s hs.1 _,λs hs x hx=>?_,λs hs t t'=>?_,
   λs hs t=>?_,λs hs t i hi=>?_,λs hs t=>?_⟩,λs hs=>?_⟩
 ·obtain ⟨t,ht⟩:=h5 s hs.1 x hx;exact ⟨t-G s,by simpa using ht⟩
 ·rw[hu hs.1,add_sub_add_right_eq_sub];simp[z2]
 ·exact AK (x:=(s,t)) (g:=λq:S× ℂ=>P q.1 q.2)
   (f:=λq:S× ℂ=>(q.1,q.2+G q.1)) (h7 s hs.1 (t+G s))
   (Bp.prodMk (BI.add
    ((hZ (hPB.1 s) (Kk s hs.2).2).comp (f:=λq:S× ℂ=>q.1)
     Bp))) rfl
 ·exact Au (B s s,t)
   (g:=λq:Af 2× ℂ=>A i (P ((B s).symm q.1) q.2))
   (f:=λq:Af 2× ℂ=>(q.1,q.2+G ((B s).symm q.1))) (by
    simpa only[(B s).left_inv (hPB.1 s)] using h8 s hs.1 (t+G s) i hi)
   (CH.prodMk (Ds.add
    (Au (B s s,t) (g:=λz=>G ((B s).symm z)) (Kk s hs.2).2
     CH)))
 ·obtain ⟨T,hT,HP⟩:=h9 s hs.1 (t+G s);have JL:=h4 s hs.1 (t+G s);refine ⟨λx=>T x-G (f x),by simp only[hT,JL];ring,?_⟩;filter_upwards[HP,hEll.1.continuousAt.eventually
   (by rw[JL];exact Qo.mem_nhds hs.2:∀ᶠ y in 𝓝 (f (P s (t+G s))),y∈Yn)] with x hx aJ;refine ⟨by simpa using hx.1,λi hi=>(hx.2 i hi).sub ?_⟩;have hl:=(A i).left_inv hi;exact YA (B (f x)) (p:=λz=>f ((A i).symm z))
   (hEll.1.continuousAt.comp ((A i).continuousAt_symm ((A i).map_source hi)))
   (by rw[hl];exact hPB.1 _) (by rw[hl];exact (Kk _ aJ).2)
   (hEll.2.2.1 i (f x) x hi (hPB.1 _))
 ·simpa using (Kk s hs.2).1
lemma He (hPA:Ae A Z) (hPB:Ae B W) {τ:ℂ} (hτ:0<τ.im)
 {o:S→ X} {V V':Set S} {P P':S->ℂ→ X} (h:Hw A B f τ o V P)
 (h':Hw A B f τ o V' P') {s:S} (hs:s∈V) (HA:s∈V') :
 ∃ u:UG τ hτ,∀ t,P' s t=P s (((u:ℂˣ):ℂ)*t):=by
 obtain ⟨ε,c,hε,hc⟩:=HQ hPA hPB hτ hs HA h.2.2.1 h'.2.2.1;refine ⟨⟨Units.mk0 ε (hI hε hτ),hε⟩,λt=>?_⟩;have h1:=hc 0;rw[h'.2.2.2 s HA,← h.2.2.2 s hs,hB h.2.2.1 hs] at h1;rw[hc t,hB h.2.2.1 hs];simpa using h1.neg
lemma K5 {τ:ℂ} (hτ:0<τ.im) {V:Set S} {P:S->ℂ→ X}
 (h:zZ A B f V (λ_=>1) (λ_=>τ) P) {s:S} (hs:s∈V) {u u':UG τ hτ}
 (JP:∀ t,P s (((u:ℂˣ):ℂ)*t)=P s (((u':ℂˣ):ℂ)*t)):u=u':=by
 apply CT;apply M4;by_contra HS;have h2:=sub_ne_zero.2 HS;apply H2 hτ;convert (hB h hs _ _).1 (JP (1/(2*(((u:ℂˣ):ℂ)-((u':ℂˣ):ℂ))))) using 1;field_simp
lemma KS (hPA:Ae A Z) {τ:ℂ} (hτ:0<τ.im)
 {o:S→ X} {V V':Set S} {P P':S->ℂ→ X} (h:Hw A B f τ o V P)
 (h':Hw A B f τ o V' P') {u:S→ UG τ hτ}
 (hu:∀ s∈V,s∈V'->∀ t,P' s t=P s (((u s:ℂˣ):ℂ)*t)) {s₁:S} (hs:s₁∈V)
 (HA:s₁∈V'):∀ᶠ s in 𝓝 s₁,u s=u s₁:=by
 obtain ⟨δ,hδ,hd⟩:=hY hτ;let b:ℂ:=(δ/3:ℝ)
 have hb:‖b‖=δ/3:=by simp[b,BU hδ]
 have Jp:b≠0:=AL.1 (by rw[hb];positivity);obtain ⟨T,hT,HP⟩:=h.2.2.1.2.2.2.2.2.2.2.2 s₁ hs (((u s₁:ℂˣ):ℂ)*b);rw[← hu s₁ hs HA b] at hT HP;have Qd:Aj (λs=>P' s b) s₁:=
  (h'.2.2.1.2.2.2.2.2.2.1 s₁ HA b).comp (f:=λs=>(s,b)) (by fun_prop);have Yp:Aj (λs=>T (P' s b)) s₁:=AK (g:=T)
  (f:=λs=>P' s b) (hZ (hPA.1 _) (HP.self_of_nhds.2 _ (hPA.1 _))) Qd rfl;have hn:∀ s,‖((u s:ℂˣ):ℂ)*b‖=δ/3:=λs=>by
  rw[Bi,K6 (u s).2 hτ,CD,hb]
 have h1:∀ᶠ s in 𝓝 s₁,T (P' s b)=((u s:ℂˣ):ℂ)*b:=by
  filter_upwards[Qd.eventually HP,h.1.mem_nhds hs,h'.1.mem_nhds HA,Yp.norm.eventually
   (Eg (show ‖T (P' s₁ b)‖<δ/2 by rw[hT,hn];linarith))] with s h1 h2 h3 h4;have h5:=h1.1;rw[h'.2.2.1.2.2.2.1 s h3 b] at h5;refine AQ.1 (hd _ ((hB h.2.2.1 h2 _ _).1 (h5.trans (hu s h2 h3 b)))
   ((By _ _).trans_lt ?_));rw[hn];replace h4:‖T (P' s b)‖<δ/2:=h4;linarith
 have h2:∀ᶠ s in 𝓝 s₁,T (P' s b)*b⁻¹=T (P' s₁ b)*b⁻¹:=
  hS hτ (Yp.mul Bv) (h1.mono λs h=>by
   simpa[h,Jp] using ((u s).2 1).2 z2.one)
 filter_upwards[h1,h2] with s h3 h4;rw[h3,hT,II Jp,II Jp] at h4;exact CT (M4 h4)
end FramesI
section DiscI
def Sep {n:ℕ} {M:Type} [Ad M] (C:AZ n M) (N:M→ Prop):Prop:=
 ∀ s₀,∃ R > 0,Ah (C s₀ s₀) R⊆(C s₀).target∧∃ F:Af n->ℂ,
  Ac ℂ F (Ah (C s₀ s₀) R)∧(∃ z∈Ah (C s₀ s₀) R,F z≠0)∧
  ∀ z∈Ah (C s₀ s₀) R,F z≠0→ N ((C s₀).symm z)
variable {X S:Type} [Ad X] [Ad S]
 {A:AZ 3 X} {B:AZ 2 S} {r t:ℕ} {Z:X→ Af (r+1)} {W:S→ Af (t+1)}
 {f:X→ S}
lemma K9 (c:Af 2) {R:ℝ} (hR:0< R) :
 BO {z | z∈Ah c R∧z 0≠c 0}:=by
 let D:Set (ℂ× ℂ):={w | w.1.re< Real.log R}∩{w | ‖w.2-c 1‖< R};let π:ℂ× ℂ→ Af 2:=λw=>![c 0+Ao w.1,w.2];have Jl:A0 π:=by
  refine FV λi=>?_;fin_cases i <;> simp[π] <;> fun_prop
 have Ji:EG ℝ D:=by
  refine Convex.inter ?_ ?_
  ·exact convex_halfSpace_lt (f:=λw:ℂ× ℂ=>w.1.re)
    ⟨λx y=>by simp,λa x=>by simp⟩ _
  ·have:{w:ℂ× ℂ | ‖w.2-c 1‖< R}=F9 ⁻¹' Ah (c 1) R:=by
    ext w;simp[Ay]
   rw[this];exact (Bk (c 1) R).linear_preimage (LinearMap.snd ℝ ℂ ℂ)
 have him:{z | z∈Ah c R∧z 0≠c 0}=π '' D:=by
  ext z;constructor
  ·rintro ⟨hz,Hb⟩;have h0:z 0-c 0≠0:=sub_ne_zero.mpr Hb;rw[hW hR] at hz;refine ⟨(BK (z 0-c 0),z 1),⟨?_,hz.2⟩,?_⟩
   ·change (BK (z 0-c 0)).re<_;rw[CR];exact Real.log_lt_log (AL.mpr h0) hz.1
   ·ext i;fin_cases i
    ·simp[π,Ba h0]
    ·simp[π]
  ·rintro ⟨w,hw,rfl⟩;refine ⟨(hW hR).mpr ⟨?_,by simpa[π] using hw.2⟩,by simp[π,Bm]⟩;simp only[π,Ej,B8,Bx];exact (Real.lt_log_iff_exp_lt hR).mp hw.1
 rw[him];exact Ji.isPreconnected.image _ Jl.continuousOn
lemma Qm (c:Af 2) {R:ℝ} (hR:0< R):∃ z∈Ah c R,z 0-c 0≠0:=by
 refine ⟨![c 0+(R/2:ℝ),c 1],(hW hR).mpr ⟨?_,by simp[hR]⟩,?_⟩
 ·simp only[Ej,B8,AU,Real.norm_eq_abs];rw[BU (by positivity)];linarith
 ·simp only[Ej,B8];exact Ga.mpr (by positivity)
lemma Ha {n:ℕ} {F:Af n->ℂ} {c:Af n} {R ρ:ℝ} (hR:0< R)
 (hF:Ac ℂ F (Ah c R)) (h0:∃ z∈Ah c R,F z≠0) (hρ:0<ρ) :
 ∃ z∈Ah c ρ,F z≠0:=by
 obtain ⟨z,h1,h2⟩:=((H3 hF h0 _ (An hR)).and_eventually
  (Aw _ hρ)).exists;exact ⟨z,h2,h1⟩
lemma H1 (hPB:Ae B W) (s₀:S) {O:Set S} (hO:O∈𝓝 s₀) :
 ∃ R > 0,Ah (B s₀ s₀) R⊆(B s₀).target∧∀ z∈Ah (B s₀ s₀) R,(B s₀).symm z∈O:=by
 have hs:=hPB.1 s₀;have h1:∀ᶠ z in 𝓝 (B s₀ s₀),z∈(B s₀).target∧(B s₀).symm z∈O:=by
  refine D7.mpr ⟨(B s₀).open_target.mem_nhds ((B s₀).map_source hs),
   (((B s₀).continuousAt_symm ((B s₀).map_source hs)).eventually ?_)⟩;rwa [(B s₀).left_inv hs]
 obtain ⟨R,hR,hb⟩:=As.mp h1;exact ⟨R,hR,λz hz=>(hb z hz).1,λz hz=>(hb z hz).2⟩
lemma HJ (hPB:Ae B W) (hEll:C9 A B f)
 (Hl:Av (zY A B f)ᶜ) (s₀:S) :
 ∃ R > 0,Ah (B s₀ s₀) R⊆(B s₀).target∧
  ∀ z∈Ah (B s₀ s₀) R,z 0≠B s₀ s₀ 0->(B s₀).symm z∉zY A B f:=by
 by_cases hs:s₀∈zY A B f
 ·obtain ⟨U,hU,YW,YZ,KE⟩:=hEll.2.2.2.2.2 s₀ hs;obtain ⟨R,hR,h1,h2⟩:=H1 hPB s₀ (hU.mem_nhds YW);refine ⟨R,hR,h1,λz hz Hb Q9=>?_⟩;rcases KE with hc | hc
  ·have h3:=(hc _ (h2 z hz)).mp Q9;have h4:=(B s₀).right_inv (h1 hz);rw[h3] at h4;exact Hb (by rw[h4])
  ·have h3:=(hc _ (h2 z hz)).mp Q9;rw[(B s₀).right_inv (h1 hz)] at h3;exact Hb h3
 ·obtain ⟨R,hR,h1,h2⟩:=H1 hPB s₀ (Hl.mem_nhds hs);exact ⟨R,hR,h1,λz hz _=>h2 z hz⟩
lemma Hj [A3 S] (hPB:Ae B W)
 (hEll:C9 A B f) (Hl:Av (zY A B f)ᶜ):BO (zY A B f)ᶜ:=by
 have H5:Nq (zY A B f)ᶜ:=hEll.2.2.2.1;intro u v hu hv Ye YJ Jt;by_contra hemp;have Yi:=Hl.inter hu;have Jz:=Hl.inter hv;have aM:(univ:Set S)⊆DO ((zY A B f)ᶜ∩u)∪DO ((zY A B f)ᶜ∩v):=by
  rw[← Ny,← Ly,Lz.mpr Ye,H5.closure_eq]
 obtain ⟨s,-,aI,YB⟩:=Iu.mp (Ey (α:=S)) _ _
  Fe Fe aM
  (by simpa using YJ.mono CB) (by simpa using Jt.mono CB);obtain ⟨R,hR,h1,h2⟩:=HJ hPB hEll Hl s;have Jg:Av ((B s).source∩B s ⁻¹' Ah (B s s) R):=(B s).isOpen_inter_preimage Ag;have Je:s∈(B s).source∩B s ⁻¹' Ah (B s s) R:=⟨hPB.1 s,An hR⟩
 have Yc:=(K9 (B s s) hR).image (B s).symm
  ((B s).continuousOn_symm.mono λz hz=>h1 hz.1);have Qj:∀ O:Set S,Av O→ s∈DO O→
  ((B s).symm '' {z | z∈Ah (B s s) R∧z 0≠B s s 0}∩O).Nonempty:=by
  intro O hO hs;obtain ⟨x,YD,Jc⟩:=mem_closure_iff.mp hs _ Jg Je;have hF:Ac ℂ (λz:Af 2=>z 0-B s s 0) (Ah (B s s) R):=by fun_prop
  have h3:∀ᶠ z in 𝓝 (B s x),z∈Ah (B s s) R∧(B s).symm z∈O:=by
   refine D7.mpr ⟨Ag.mem_nhds YD.2,
    (((B s).continuousAt_symm ((B s).map_source YD.1)).eventually ?_)⟩;rw[(B s).left_inv YD.1];exact hO.mem_nhds Jc
  obtain ⟨z,hz,YX,Jm⟩:=((H3 hF (Qm _ hR) _ YD.2).and_eventually h3).exists;exact ⟨(B s).symm z,⟨z,⟨YX,sub_ne_zero.mp hz⟩,rfl⟩,Jm⟩
 have H7:(B s).symm '' {z | z∈Ah (B s s) R∧z 0≠B s s 0}⊆(zY A B f)ᶜ:=by
  rintro _ ⟨z,⟨hz,Hb⟩,rfl⟩;exact h2 z hz Hb
 obtain ⟨x,hx,JJ,aD⟩:=Yc _ _ Yi Jz (λx hx=>(Ye (H7 hx)).imp
  (⟨H7 hx,·⟩) (⟨H7 hx,·⟩)) (Qj _ Yi aI) (Qj _ Jz YB);exact hemp ⟨x,JJ.1,JJ.2,aD.2⟩
lemma KV {τ:ℂ} {o:S→ X} {V V':Set S} {P:S->ℂ→ X}
 (h:Hw A B f τ o V P) (aE:Av V') (H7:V'⊆V):Hw A B f τ o V' P:=
 let ⟨_,a,⟨b,c,d,e,g,i,j,k,l⟩,m⟩:=h
 ⟨aE,H7.trans a,⟨λs hs=>b s (H7 hs),λs hs=>c s (H7 hs),
  λs hs=>d s (H7 hs),λs hs=>e s (H7 hs),λs hs=>g s (H7 hs),
  λs hs=>i s (H7 hs),λs hs=>j s (H7 hs),λs hs=>k s (H7 hs),
  λs hs=>l s (H7 hs)⟩,λs hs=>m s (H7 hs)⟩
lemma HM [A3 S] (hPA:Ae A Z) (hPB:Ae B W)
 (hEll:C9 A B f) (Hl:Av (zY A B f)ᶜ) {τ:ℂ} (hτ:0<τ.im) {σ:ℕ→ S→ X}
 (hσ:∀ i,Ku A B f (σ i))
 (KW:∀ i V P,Hw A B f τ (σ 0) V P->∀ s₁∈V,∃ d,∀ᶠ s in 𝓝 s₁,σ i s=P s d)
 (Qp:∀ s,s∉zY A B f->∃ V P,s∈V∧Hw A B f τ (σ 0) V P) :
 ∃ d:ℕ->ℂ,∀ s,s∉zY A B f->∃ V P,s∈V∧Hw A B f τ (σ 0) V P∧
  ∀ s'∈V,∀ i,σ i s'=P s' (d i):=by
 have Hp:∀ s,s∉zY A B f->∃ V P,s∈V∧Hw A B f τ (σ 0) V P∧
  ∃ d:ℕ->ℂ,∀ s'∈V,∀ i,σ i s'=P s' (d i):=by
  intro s hs;obtain ⟨V,P,HL,hN⟩:=Qp s hs;obtain ⟨R,hR,h1,h2⟩:=H1 hPB s (hN.1.mem_nhds HL);let V':=(B s).source∩B s ⁻¹' Ah (B s s) R;have Y1:Av V':=(B s).isOpen_inter_preimage Ag;have Jf:V'⊆V:=λx hx=>by
   have:=h2 _ hx.2;rwa [(B s).left_inv hx.1] at this
  have YQ:BO V':=by
   have h3:V'=(B s).symm '' Ah (B s s) R:=by
    ext x;constructor
    ·intro hx;exact ⟨B s x,hx.2,(B s).left_inv hx.1⟩
    ·rintro ⟨z,hz,rfl⟩;exact ⟨(B s).map_target (h1 hz),by rw[Bb,(B s).right_inv (h1 hz)];exact hz⟩
   rw[h3];exact (Bk _ R).isPreconnected.image _ ((B s).continuousOn_symm.mono h1)
  have Y9:s∈V':=⟨hPB.1 s,An hR⟩
  have QJ:=KV hN Y1 Jf;refine ⟨V',P,Y9,QJ,?_⟩;have h4:∀ i,∃ d,∀ s'∈V',σ i s'=P s' d:=by
   intro i;have h5:∀ s',s'∈V'->∃ t,P s' t=σ i s':=λs' HA=>
    QJ.2.2.1.2.2.2.2.1 s' HA _ (hσ i s' (QJ.2.1 HA)).1;choose! g hg using h5;have h6:=HR (τ:=τ) YQ (k:=g) (by
    intro x hx;obtain ⟨d,hd⟩:=KW i V' P QJ x hx;filter_upwards[hd,Y1.mem_nhds hx] with y hy K8;have h7:=(hB QJ.2.2.1 K8 (g y) d).mp (by rw[hg y K8,hy]);have h8:=(hB QJ.2.2.1 hx (g x) d).mp (by rw[hg x hx,hd.self_of_nhds]);simpa using h7.sub h8)
   refine ⟨g s,λs' HA=>?_⟩;rw[← hg s' HA,hB QJ.2.2.1 HA];exact h6 s Y9 s' HA
  choose d hd using h4;exact ⟨d,λs' HA i=>hd i s' HA⟩
 obtain ⟨s₀,hs₀⟩:((zY A B f)ᶜ).Nonempty:=hEll.2.2.2.1.nonempty;obtain ⟨YS,P₀,Qt,QY,d,hd⟩:=Hp s₀ hs₀;refine ⟨d,?_⟩;let N:Set S:={s | ∃ V P,s∈V∧Hw A B f τ (σ 0) V P∧∀ s'∈V,∀ i,σ i s'=P s' (d i)}
 have Jg:Av N:=by
  rw[C5];rintro s ⟨V,P,HL,hN,hV⟩;exact Ln (hN.1.mem_nhds HL) λs' HA=>⟨V,P,HA,hN,hV⟩
 have H7:(zY A B f)ᶜ⊆N:=by
  refine (Hj hPB hEll Hl).subset_of_closure_inter_subset Jg
   ⟨s₀,hs₀,YS,P₀,Qt,QY,hd⟩ ?_;rintro s ⟨Je,Qe⟩;obtain ⟨V,P,HL,hN,d',Yv⟩:=Hp s Qe;obtain ⟨s',QE,V'',P'',Kz,Ja,YV⟩:=mem_closure_iff.mp Je V hN.1 HL;obtain ⟨u,hu⟩:=He hPA hPB hτ hN Ja QE Kz;refine ⟨V,_,HL,Q7 hτ hN u.2,λx hx i=>?_⟩;rw[Yv x hx i,hB hN.2.2.1 hx,← hB hN.2.2.1 QE,← Yv s' QE i,
   YV s' Kz i,hu]
 exact λs hs=>H7 hs
end DiscI
section DiffConstI
variable {X S:Type} [Ad X] [Ad S]
 {A:AZ 3 X} {B:AZ 2 S} {r t:ℕ} {Z:X→ Af (r+1)} {W:S→ Af (t+1)}
 {f:X→ S}
lemma Kt {τ:ℂ} {q:ℂ->ℂ} (hq:Ki τ q) {E:Type*} [Ad E] {G:E->ℂ}
 {x:E} (hG:Aj G x) :
 (∃ M,∀ᶠ y in 𝓝 x,¬ z2 τ (G y)→‖q (G y)‖≤ M)∨
  ∃ M,∀ᶠ y in 𝓝 x,¬ z2 τ (G y)→ q (G y)≠0∧‖(q (G y))⁻¹‖≤ M:=by
 by_cases hL:z2 τ (G x)
 ·right;have h1:∀ᶠ z in 𝓝 (G x),z≠G x→1≤‖q z‖:=
   CE.mp ((hq.2.2.1 _ hL).eventually_ge_atTop 1);refine ⟨1,?_⟩;filter_upwards[hG.eventually h1] with y hy K2;have h4:=hy (λh5=>K2 (by rwa [h5]));refine ⟨AL.mp (Dj.trans_le h4),?_⟩;rw[D2];exact DC h4
 ·left;have h1:Aj (λy=>‖q (G y)‖) x:=((hq.1 _ hL).continuousAt.comp hG).norm;exact ⟨‖q (G x)‖+1,(h1.eventually (LF (E8 ‖q (G x)‖))).mono
   λy hy _=>hy⟩
lemma HD {τ:ℂ} (hτ:0<τ.im) {q:ℂ->ℂ} (hq:Ki τ q) {w:ℂ}
 (hw:¬ z2 τ w):∀ᶠ z in 𝓝[≠] w,q z≠q w:=by
 have hO:Av {z | ¬ z2 τ z}:=(H4 hτ).isOpen_compl;have hd:Ac ℂ q {z | ¬ z2 τ z}:=λz hz=>(hq.1 z hz).differentiableWithinAt;have JX:Mg ℂ q w:=hd.analyticAt (hO.mem_nhds hw);rcases JX.eventually_eq_or_eventually_ne (Dw (v:=q w)) with h | h
 ·exact absurd h (hq.2.2.2 w hw)
 ·exact h
lemma Kc [A3 S] (hPA:Ae A Z) (hPB:Ae B W)
 (hEll:C9 A B f) (Hl:Av (zY A B f)ᶜ)
 (hconst:∀ h:zU B,h.z0) {τ:ℂ} (hτ:0<τ.im)
 {o σ:S→ X} (hσ:Ku A B f σ)
 (Qp:∀ s,s∉zY A B f->∃ V P,s∈V∧Hw A B f τ o V P)
 (hF:Sep B λs=>s∉zY A B f→σ s≠o s)
 {V:Set S} {P:S->ℂ→ X} (h:Hw A B f τ o V P) {s₁:S} (Hn:s₁∈V) :
 ∃ d,∀ᶠ s in 𝓝 s₁,σ s=P s d:=by
 classical
 obtain ⟨q,hq⟩:=HW hτ;haveI:BX X:=⟨o s₁⟩
 choose! Vf Pf Kr using Qp;have QV:∀ (V:Set S) (P:S->ℂ→ X) (s:S),s∈V→ Hw A B f τ o V P->∃ t,P s t=σ s:=
  λV P s h1 h2=>h2.2.2.1.2.2.2.2.1 s h1 _ (hσ s (h2.2.1 h1)).1;choose! dc KW using QV;let φ:S->ℂ:=λs=>q (dc (Vf s) (Pf s) s);have hφ:∀ V P s t,s∈V→ Hw A B f τ o V P→ P s t=σ s→φ s=q t:=by
  intro V P s t hs hN ht;have Qe:=hN.2.1 hs;obtain ⟨h1,h2⟩:=Kr s Qe;obtain ⟨u,hu⟩:=He hPA hPB hτ hN h2 hs h1;have h3:=KW _ _ s h1 h2;rw[hu,← ht,hB hN.2.2.1 hs] at h3;have h4:=h3.neg;rw[neg_sub] at h4;exact (hq.2.1 _ _ _ u.2 h4).symm
 have KX:∀ V P s t,s∈V→ Hw A B f τ o V P→ P s t=σ s→σ s≠o s→¬ z2 τ t:=by
  intro V P s t hs hN ht HS hL;apply HS;rw[← ht,← hN.2.2.2 s hs,hB hN.2.2.1 hs];simpa using hL
 have hG:∀ V P s,s∈V→ Hw A B f τ o V P->∃ G:S->ℂ,∀ᶠ s' in 𝓝 s,s'∈V∧P s' (G s')=σ s'∧
  φ s'=q (G s')∧Aa ℂ (λz=>G ((B s').symm z)) (B s' s'):=by
  intro V P s hs hN;obtain ⟨G,-,hG⟩:=HT hPA hPB hN.2.2.1 hN.1 hN.2.1 hσ hs (KW V P s hs hN);refine ⟨G,?_⟩;filter_upwards[hG,hN.1.mem_nhds hs] with s' h1 h2;exact ⟨h2,h1.1,hφ V P s' _ h2 hN h1.1,h1.2⟩
 have QU:∀ s i,s∉zY A B f→σ s≠o s→ s∈(B i).source→
  Aa ℂ (λz=>φ ((B i).symm z)) (B i s):=by
  intro s i Qe HS hi;obtain ⟨h1,h2⟩:=Kr s Qe;obtain ⟨G,hG⟩:=hG _ _ s h1 h2;have h3:=hG.self_of_nhds;have h4:=Hc hPB hi (hPB.1 s) h3.2.2.2;have h5:Aa ℂ q (G ((B i).symm (B i s))):=by
   rw[(B i).left_inv hi];exact hq.1 _ (KX _ _ _ _ h1 h2 h3.2.1 HS)
  refine (h5.comp (B i s) h4).congr_of_eventuallyEq ?_;have h6:=((B i).continuousAt_symm ((B i).map_source hi)).eventually
   (by rw[(B i).left_inv hi];exact hG);filter_upwards[h6] with z hz;exact hz.2.2.1
 obtain ⟨k,hk⟩:=KN hPB hconst φ (by
  intro s₀;obtain ⟨HV,Hr,Hk,F,Q3,hF0,Kx⟩:=hF s₀;by_cases hs₀:s₀∈zY A B f
  ·obtain ⟨Hv,Hf,-,Y5⟩:=HJ hPB hEll Hl s₀;let R:=min HV Hv;have hR:0< R:=Df Hr Hf;have KK:Ah (B s₀ s₀) R⊆Ah (B s₀ s₀) HV:=Ar (Bg _ _);have K3:Ah (B s₀ s₀) R⊆Ah (B s₀ s₀) Hv:=Ar (AM _ _);let Ω:Set (Af 2):={z | z∈Ah (B s₀ s₀) R∧z 0≠B s₀ s₀ 0}
   let g:Af 2→ S:=(B s₀).symm;have Q0:∀ p∈Ω,g p∉zY A B f:=λp hp=>Y5 p (K3 hp.1) hp.2;have KB:∀ p∈Ω,p∈(B s₀).target:=λp hp=>Hk (KK hp.1);have Jx:∀ p∈Ω,Aj g p:=λp hp=>(B s₀).continuousAt_symm (KB p hp);have Ht:∀ p∈Ω,g p∈Vf (g p)∧Hw A B f τ o (Vf (g p)) (Pf (g p)):=
    λp hp=>Kr _ (Q0 p hp);have Ym:∀ a b s,s∈Vf a→ s∈Vf b→ Hw A B f τ o (Vf a) (Pf a)→
    Hw A B f τ o (Vf b) (Pf b)->∃ u:UG τ hτ,∀ t,Pf a s t=Pf b s (((u:ℂˣ):ℂ)*t):=
    λa b s h1 h2 h3 h4=>He hPA hPB hτ h4 h3 h2 h1;choose! un Yr using Ym;obtain ⟨ρ,hρ,aA⟩:=Qb hτ hR (Q3.mono KK) (Ha Hr Q3 hF0 hR) hq Ω rfl
    (λp=>(B s₀).target∩(B s₀).symm ⁻¹' Vf (g p))
    (λp z=>dc (Vf (g p)) (Pf (g p)) (g z)) (λp p' z=>un (g p) (g p') (g z))
    (λp hp=>⟨(B s₀).isOpen_inter_preimage_symm (Ht p hp).2.1,KB p hp,(Ht p hp).1⟩)
    (by
     intro p hp;obtain ⟨h1,h2⟩:=Ht p hp;obtain ⟨G,hG⟩:=hG _ _ _ h1 h2;refine ⟨λz=>G (g z),?_⟩;filter_upwards[(Jx p hp).eventually hG,(B s₀).open_target.mem_nhds (KB p hp)]
      with z hz Hy;refine ⟨?_,?_⟩
     ·have:=Hc hPB ((B s₀).map_target Hy) (hPB.1 _) hz.2.2.2;rwa [(B s₀).right_inv Hy] at this
     ·rw[← hB h2.2.2.1 hz.1,hz.2.1];exact KW _ _ _ hz.1 h2)
    (by
     intro p hp Yy;obtain ⟨h1,h2⟩:=Ht p hp;exact KX _ _ _ _ h1 h2 (KW _ _ _ h1 h2) (Kx p (KK hp.1) Yy (Q0 p hp)))
    (by
     intro p hp p' Yo x hx QS Kg;obtain ⟨-,h2⟩:=Ht p hp;obtain ⟨-,Qk⟩:=Ht p' Yo;refine ⟨?_,?_⟩
     ·have e1:Pf (g p') (g x) (dc (Vf (g p')) (Pf (g p')) (g x))=σ (g x):=
       KW _ _ _ Kg.2 Qk;have e2:Pf (g p) (g x) (dc (Vf (g p)) (Pf (g p)) (g x))=σ (g x):=
       KW _ _ _ QS.2 h2;exact (hB Qk.2.2.1 Kg.2 _ _).mp
       (e1.trans (e2.symm.trans (Yr (g p) (g p') (g x) QS.2 Kg.2 h2 Qk _)))
     ·exact (Jx x hx).eventually (KS hPA hτ Qk h2
       (λs hs HA=>Yr (g p) (g p') s HA hs h2 Qk) Kg.2 QS.2))
    (by
     intro p hp p' Yo p'' YL x hx QS Kg KL;obtain ⟨-,h2⟩:=Ht p hp;obtain ⟨-,Qk⟩:=Ht p' Yo;obtain ⟨-,Qu⟩:=Ht p'' YL;refine K5 hτ Qu.2.2.1 KL.2 λt=>?_;have a1:=Yr (g p) (g p'') (g x) QS.2 KL.2 h2 Qu t;have a2:=Yr (g p) (g p') (g x) QS.2 Kg.2 h2 Qk t;have a3:=Yr (g p') (g p'') (g x) Kg.2 KL.2 Qk Qu
      (((un (g p) (g p') (g x):ℂˣ):ℂ)*t);have a4:=a3.symm.trans (a2.symm.trans a1);rw[← Bw,← N0,← M5] at a4;exact a4)
   let R':=min ρ R;have Yj:0< R':=Df hρ hR;have Q5:Ah (B s₀ s₀) R'⊆Ah (B s₀ s₀) R:=Ar (AM _ _);have hX:Ac ℂ (λz:Af 2=>z 0-B s₀ s₀ 0) (Ah (B s₀ s₀) R'):=by
    fun_prop
   have Y7:Ac ℂ F (Ah (B s₀ s₀) R'):=Q3.mono (Q5.trans KK);refine ⟨R',Yj,(Q5.trans KK).trans Hk,λz=>F z*(z 0-B s₀ s₀ 0),Y7.mul hX,
    Kb Y7 hX (Ha Hr Q3 hF0 Yj) (Qm _ Yj),?_,?_⟩
   ·intro z hz Hb;have KC:z∈Ω:=⟨Q5 hz,sub_ne_zero.mp (CG Hb)⟩
    have:=QU _ s₀ (Q0 z KC) (Kx z (KK KC.1) (Et Hb) (Q0 z KC))
     ((B s₀).map_target (KB z KC));rwa [(B s₀).right_inv (KB z KC)] at this
   ·have Y2:∀ z∈Ah (B s₀ s₀) R',F z*(z 0-B s₀ s₀ 0)≠0→
     z∈Ω∧z∈Ah (B s₀ s₀) ρ∧F z≠0:=λz hz Hb=>
     ⟨⟨Q5 hz,sub_ne_zero.mp (CG Hb)⟩,
      Ar (Bg _ _) hz,Et Hb⟩
    exact aA.imp (λ⟨M,hM⟩=>⟨M,λz hz Hb=>by
     obtain ⟨h1,h2,h3⟩:=Y2 z hz Hb;exact hM z h1 h2 h3⟩)
     λ⟨M,hM⟩=>⟨M,λz hz Hb=>by
      obtain ⟨h1,h2,h3⟩:=Y2 z hz Hb;exact hM z h1 h2 h3⟩
  ·obtain ⟨h1,h2⟩:=Kr s₀ hs₀;obtain ⟨G,hG⟩:=hG _ _ s₀ h1 h2;have a8:Aj G s₀:=hZ (hPB.1 s₀) hG.self_of_nhds.2.2.2;have QW:∀ Q:S→ Prop,(∀ᶠ s in 𝓝 s₀,¬ z2 τ (G s)→ Q s)->∃ R > 0,
    Ah (B s₀ s₀) R⊆(B s₀).target∧Ac ℂ F (Ah (B s₀ s₀) R)∧
    (∃ z∈Ah (B s₀ s₀) R,F z≠0)∧(∀ z∈Ah (B s₀ s₀) R,F z≠0→
     Aa ℂ (λz=>φ ((B s₀).symm z)) z)∧
    ∀ z∈Ah (B s₀ s₀) R,F z≠0→
     φ ((B s₀).symm z)=q (G ((B s₀).symm z))∧Q ((B s₀).symm z):=by
    intro Q hQ;obtain ⟨Hv,Hf,-,h4⟩:=H1 hPB s₀ (hG.and (hQ.and (Hl.mem_nhds hs₀)));have hR:=Df Hr Hf;have H7:=Ar (x:=B s₀ s₀) (Bg HV Hv);have h5:=λz hz=>h4 z (Ar (AM HV Hv) hz);refine ⟨_,hR,H7.trans Hk,Q3.mono H7,Ha Hr Q3 hF0 hR,
     λz hz Hb=>?_,λz hz Hb=>?_⟩ <;> obtain ⟨h5,h6,h7⟩:=h5 z hz <;>
     have h8:=Kx z (H7 hz) Hb h7
    ·have Hy:=Hk (H7 hz);have:=QU _ s₀ h7 h8 ((B s₀).map_target Hy);rwa [(B s₀).right_inv Hy] at this
    ·exact ⟨h5.2.2.1,h6 (KX _ _ _ _ h5.1 h2 h5.2.1 h8)⟩
   rcases Kt hq a8 with ⟨M,hM⟩ | ⟨M,hM⟩ <;>
    obtain ⟨R,hR,a1,a2,a3,a4,hz⟩:=QW _ hM
   ·exact ⟨R,hR,a1,F,a2,a3,a4,Nk ⟨M,λz h h'=>by
     rw[(hz z h h').1];exact (hz z h h').2⟩⟩
   ·exact ⟨R,hR,a1,F,a2,a3,a4,G7 ⟨M,λz h h'=>by
     rw[(hz z h h').1];exact (hz z h h').2⟩⟩)
 obtain ⟨G,JF⟩:=hG V P s₁ Hn h;obtain ⟨Hv,Hf,KA,F₁,Kw,QL,Ya⟩:=hk s₁;obtain ⟨Y0,Qc,YT,F₂,KI,Qz,Qw⟩:=hF s₁;obtain ⟨Yl,QT,QD,JG⟩:=H1 hPB s₁ JF;let R:=min (min Hv Y0) Yl;have hR:0< R:=Df (Df Hf Qc) QT;have K3:Ah (B s₁ s₁) R⊆Ah (B s₁ s₁) Hv:=
  Ar ((Bg _ _).trans (Bg _ _));have YF:Ah (B s₁ s₁) R⊆Ah (B s₁ s₁) Y0:=
  Ar ((Bg _ _).trans (AM _ _));have J2:Ah (B s₁ s₁) R⊆Ah (B s₁ s₁) Yl:=Ar (AM _ _);have hh:Ac ℂ (λz=>G ((B s₁).symm z)) (Ah (B s₁ s₁) R):=by
  intro z hz;have Hy:=QD (J2 hz);have:=Hc hPB ((B s₁).map_target Hy) (hPB.1 _) (JG z (J2 hz)).2.2.2;rw[(B s₁).right_inv Hy] at this;exact this.differentiableWithinAt
 have HU:∀ z∈Ah (B s₁ s₁) R,F₁ z*F₂ z≠0→
  ¬ z2 τ (G ((B s₁).symm z))∧q (G ((B s₁).symm z))=k:=by
  intro z hz Hb;have h1:=JG z (J2 hz);refine ⟨KX _ _ _ _ h1.1 h h1.2.1
   (Qw z (YF hz) (CG Hb) (h.2.1 h1.1)),?_⟩;rw[← h1.2.2.1];exact Ya z (K3 hz) (Et Hb)
 have J7:=(Kw.mono K3).mul (KI.mono YF);obtain ⟨hJ,HG,KM⟩:=Kb (Kw.mono K3) (KI.mono YF) (Ha Hf Kw QL hR)
  (Ha Qc KI Qz hR);have a7:∀ᶠ z in 𝓝 hJ,G ((B s₁).symm z)-G ((B s₁).symm hJ)=0:=by
  obtain ⟨h1,h2⟩:=HU hJ HG KM;have h3:=CE.mp (HD hτ hq h1);have h4:=(hh.differentiableAt (Ag.mem_nhds HG)).continuousAt.eventually h3;have h5:=(J7.differentiableAt (Ag.mem_nhds HG)).continuousAt.eventually_ne KM;filter_upwards[h4,h5,Ag.mem_nhds HG] with z h6 h7 h8;by_contra h9;exact h6 (λJr=>h9 (AQ.mpr Jr)) (by rw[(HU z h8 h7).2,h2])
 have J4:=J6 (hh.sub_const (G ((B s₁).symm hJ))) HG a7;refine ⟨G ((B s₁).symm hJ),?_⟩;have h1:∀ᶠ s in 𝓝 s₁,B s₁ s∈Ah (B s₁ s₁) R∧s∈(B s₁).source:=
  (((B s₁).continuousAt (hPB.1 s₁)).eventually (Aw _ hR)).and
   ((B s₁).open_source.mem_nhds (hPB.1 s₁));filter_upwards[h1,JF] with s h2 h3;have h4:=AQ.mp (J4 _ h2.1);rw[(B s₁).left_inv h2.2] at h4;rw[← h4];exact h3.2.1.symm
end DiffConstI
section FormI
lemma Hi {τ:ℂ} (hτ:0<τ.im) {E:Type*} [Am E] [A6 ℂ E]
 {g G G':E->ℂ} {t:E}
 (h:∀ᶠ y in 𝓝 t,Aa ℂ G y∧z2 τ (g y-G y))
 (h':∀ᶠ y in 𝓝 t,Aa ℂ G' y∧z2 τ (g y-G' y)) :
 fderiv ℂ G t=fderiv ℂ G' t:=by
 have h1:∀ᶠ y in 𝓝 t,z2 τ (G y-G' y):=by
  filter_upwards[h,h'] with y hy K2;simpa using K2.2.sub hy.2
 have hc:Aj (λy=>G y-G' y) t:=
  h.self_of_nhds.1.continuousAt.sub h'.self_of_nhds.1.continuousAt;have h2:=hS hτ hc h1;have h3:G =ᶠ[𝓝 t] λy=>G' y+(G t-G' t):=by
  filter_upwards[h2] with y hy;linear_combination hy
 rw[h3.fderiv_eq,fderiv_add_const]
variable {X:Type} [Ad X] {A:AZ 3 X} {r:ℕ} {Z:X→ Af (r+1)}
lemma Ko (hPA:Ae A Z) (hIrr:IrregularityZero A) {τ:ℂ} (hτ:0<τ.im)
 {T:X->ℂ} (hT:∀ hA,HN τ (λz=>T ((A hA).symm z)) (A hA hA)) (hA:X) :
 ∃ c,∀ᶠ x in 𝓝 hA,z2 τ (T x-c):=by
 classical
 have Qg:∀ i x (G:Af 3->ℂ) j,x∈(A i).source→ x∈(A j).source→
  (∀ᶠ z in 𝓝 (A j x),Aa ℂ G z∧z2 τ (T ((A j).symm z)-G z))→
  ∀ᶠ z in 𝓝 (A i x),Aa ℂ (λz=>G (A j ((A i).symm z))) z∧
   z2 τ (T ((A i).symm z)-G (A j ((A i).symm z))):=by
  intro i x G j hi hj hG;have h1:Aj (λz=>A j ((A i).symm z)) (A i x):=(hPA.2.1 i j x hi hj).continuousAt;have h0:∀ᶠ z in 𝓝 (A j ((A i).symm (A i x))),Aa ℂ G z∧
   z2 τ (T ((A j).symm z)-G z):=by
   rw[(A i).left_inv hi];exact hG
  have h2:=h1.eventually h0;have h3:∀ᶠ z in 𝓝 (A i x),(A i).symm z∈(A j).source:=by
   refine ((A i).continuousAt_symm ((A i).map_source hi)).eventually ?_;rw[(A i).left_inv hi];exact (A j).open_source.mem_nhds hj
  filter_upwards[h2,h3,(A i).open_target.mem_nhds ((A i).map_source hi)] with z hz Q4 Hy;refine ⟨?_,?_⟩
  ·have h4:=hPA.2.1 i j _ ((A i).map_target Hy) Q4;rw[(A i).right_inv Hy] at h4;exact hz.1.comp z h4
  ·have:=hz.2;rwa [(A j).left_inv Q4] at this
 have Yx:∀ i z,z∈(A i).target->∃ G:Af 3->ℂ,
  ∀ᶠ y in 𝓝 z,Aa ℂ G y∧z2 τ (T ((A i).symm y)-G y):=λi z hz=>by
  obtain ⟨G,hG⟩:=hT ((A i).symm z);have:=Qg i ((A i).symm z) G _ ((A i).map_target hz) (hPA.1 _) hG;rw[(A i).right_inv hz] at this;exact ⟨_,this⟩
 choose! G hG using Yx;let w:X→ Af 3->(Af 3→L[ℂ] ℂ):=λi z=>fderiv ℂ (G i z) z;have hw:∀ i z,z∈(A i).target->∀ᶠ y in 𝓝 z,w i y=fderiv ℂ (G i z) y:=by
  intro i z hz;filter_upwards[(hG i z hz).eventually_nhds,(A i).open_target.mem_nhds hz] with y hy QK;exact Hi hτ (hG i y QK) hy
 have h0:=hIrr w (by
  intro i z hz;obtain ⟨O,hO,Kv,JI⟩:=AP.mp (hG i z hz);have h1:Ac ℂ (G i z) O:=λy hy=>(hO y hy).1.differentiableWithinAt;have h2:=(zA Kv h1).fderiv_of_isOpen (m:=1) Kv (by exact LJ.mpr le_top);have h3:=((h2.differentiableOn Br) z JI).differentiableAt (Kv.mem_nhds JI);exact (h3.congr_of_eventuallyEq (hw i z hz)).differentiableWithinAt) (by
  intro i j x hi hj v;have h1:=Qg i x _ j hi hj (hG j _ ((A j).map_source hj));have h2:=Hi hτ (hG i _ ((A i).map_source hi)) h1;have h3:A j ((A i).symm (A i x))=A j x:=by rw[(A i).left_inv hi]
  have h4:Aa ℂ (G j (A j x)) (A j ((A i).symm (A i x))):=by
   rw[h3];exact (hG j _ ((A j).map_source hj)).self_of_nhds.1
  have h5:=fderiv_comp (A i x) (f:=λz=>A j ((A i).symm z)) h4 (hPA.2.1 i j x hi hj);change fderiv ℂ (G i (A i x)) (A i x) v=_;rw[h2];change fderiv ℂ (G j (A j x)∘ λz=>A j ((A i).symm z)) (A i x) v=_;rw[h5,Cn,h3])
 have J1:=(A hA).map_source (hPA.1 hA);obtain ⟨ρ,hρ,hb⟩:=As.mp ((hG hA _ J1).and
  ((hw hA _ J1).and ((A hA).open_target.mem_nhds J1)));refine ⟨G hA (A hA hA) (A hA hA),?_⟩;have h1:∀ᶠ x in 𝓝 hA,A hA x∈Ah (A hA hA) ρ∧x∈(A hA).source:=
  (((A hA).continuousAt (hPA.1 hA)).eventually (Aw _ hρ)).and
   ((A hA).open_source.mem_nhds (hPA.1 hA));filter_upwards[h1] with x hx;have h2:G hA (A hA hA) (A hA x)=G hA (A hA hA) (A hA hA):=by
  refine Ag.is_const_of_fderiv_eq_zero (𝕜:=ℂ) (Bk _ ρ).isPreconnected
   (λy hy=>(hb y hy).1.1.differentiableWithinAt) (λy hy=>?_) hx.1 (An hρ);rw[← (hb y hy).2.1];exact h0 hA y (hb y hy).2.2
 have h3:=(hb _ hx.1).1.2;rwa [h2,(A hA).left_inv hx.2] at h3
end FormI
section SectionsI
lemma Km {E σ:Type*} [Fintype σ] [Am E] [A6 ℂ E]
 {u:E→σ->ℂ} {z:E} (hu:∀ k,Aa ℂ (λz=>u z k) z)
 (p:Kh σ ℂ):Aa ℂ (λz=>Dl (u z) p) z:=by
 induction p using MvPolynomial.induction_on with
 | C a=>simp
 | add p q hp hq=>simp only[Gf];exact hp.add hq
 | mul_X p i hp=>simp only[IV,MvPolynomial.eval_X];exact hp.mul (hu i)
lemma Ke {σ:Type*} {p:Kh σ ℂ} {d:ℕ} (hp:p.IsHomogeneous d) (c:ℂ)
 (x:σ->ℂ):Dl (λi=>c*x i) p=c^d*Dl x p:=by
 rw[L0,L0,BP];refine AJ rfl λm hm=>?_;have h1:∑ i∈m.support,m i=d:=(hp.degree_eq_sum_deg_support hm).symm;simp only[FI,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,h1];ring
lemma KQ {E:Type*} [Am E] [A6 ℂ E] {m r:ℕ}
 {ρ:Af m→ Af r} {HB:Af m} (hρ:∀ᶠ w in 𝓝 HB,Aa ℂ ρ w)
 (Jd:Function.Injective (fderiv ℂ ρ HB)) {h:E→ Af m} {hJ:E} (hh:Aj h hJ)
 (hw:h hJ=HB) {e:E→ Af r} (he:Aa ℂ e hJ)
 (JN:∀ᶠ z in 𝓝 hJ,ρ (h z)=e z):Aa ℂ h hJ:=by
 obtain ⟨O,hO,Kv,aF⟩:=AP.mp hρ;have h1:Ac ℂ ρ O:=λy hy=>(hO y hy).differentiableWithinAt;have h2:Go ρ (fderiv ℂ ρ HB) HB:=
  ((zA Kv h1).contDiffAt (Kv.mem_nhds aF)).hasStrictFDerivAt
   (by simp);obtain ⟨L,hL⟩:=(fderiv ℂ ρ HB:Af m→ₗ[ℂ] Af r).exists_leftInverse_of_injective
  (FB.mpr Jd);let L':Af r→L[ℂ] Af m:=DW L;have h4:Go (λw=>L' (ρ w)) (L'.comp (fderiv ℂ ρ HB)) HB:=
  L'.hasStrictFDerivAt.comp HB h2;have JQ:L'.comp (fderiv ℂ ρ HB) =
  ((Iq ℂ (Af m):Af m ≃L[ℂ] Af m):Af m→L[ℂ] Af m):=
  DF λv=>A4 (λT:Af m→ₗ[ℂ] Af m=>T v) hL;have h3:Go (λw=>L' (ρ w))
  ((Iq ℂ (Af m):Af m ≃L[ℂ] Af m):Af m→L[ℂ] Af m) HB:=
  JQ ▸ h4;have h5:∀ᶠ z in 𝓝 hJ,h z=h3.localInverse _ _ _ (L' (e z)):=by
  have h6:=hh.eventually (by rw[hw];exact h3.eventually_left_inverse);filter_upwards[h6,JN] with z h7 h8;rw[← h8];exact h7.symm
 have h9:L' (e hJ)=L' (ρ HB):=by rw[← JN.self_of_nhds,hw]
 have Jr:Aa ℂ (h3.localInverse _ _ _) (L' (e hJ)):=by
  rw[h9];exact h3.to_localInverse.hasFDerivAt.differentiableAt
 exact (Jr.comp hJ (L'.differentiableAt.comp hJ he)).congr_of_eventuallyEq h5
def Ql {n:ℕ} {M:Type} [Ad M] (C:AZ n M) (N:M→ Prop):Prop:=
 ∃ ι:Type,∀ s₀,∃ R > 0,Ah (C s₀ s₀) R⊆(C s₀).target∧∃ u:Af n→ι->ℂ,
  (∀ k,Ac ℂ (λz=>u z k) (Ah (C s₀ s₀) R))∧
  ∀ z∈Ah (C s₀ s₀) R,(N ((C s₀).symm z)↔∀ k,u z k=0)
lemma H8 {n m:ℕ} {M:Type} [Ad M] [A3 M] {C:AZ n M}
 {Y:M→ Af (m+1)} (hC:Ae C Y) {N:M→ Prop} (Hp:Ql C N)
 (HS:∃ s,¬ N s) :
 ∀ s₀:M,∃ᶠ s in 𝓝 s₀,¬ N s:=by
 obtain ⟨ι,Hp⟩:=Hp;let K:Set M:={s | ∀ᶠ s' in 𝓝 s,N s'}
 have JR:Av K:=by
  rw[C5];intro s hs;exact hs.eventually_nhds
 have a9:Ek K:=by
  rw[← closure_subset_iff_isClosed];intro s hs;obtain ⟨R,hR,K1,u,hu,hN⟩:=Hp s;have Kv:Av ((C s).source∩C s ⁻¹' Ah (C s s) R):=(C s).isOpen_inter_preimage Ag;obtain ⟨s',KZ,YM⟩:=mem_closure_iff.mp hs _ Kv ⟨hC.1 s,An hR⟩;have h1:∀ᶠ z in 𝓝 (C s s'),N ((C s).symm z):=
   ((C s).continuousAt_symm ((C s).map_source KZ.1)).eventually
    (by rw[(C s).left_inv KZ.1];exact YM);have h2:∀ z∈Ah (C s s) R,∀ k,u z k=0:=by
   intro z hz k;refine J6 (hu k) KZ.2 ?_ z hz;filter_upwards[h1,Ag.mem_nhds KZ.2] with y hy K2;exact (hN y K2).mp hy k
  refine Ln (Kv.mem_nhds ⟨hC.1 s,An hR⟩) λy hy=>?_;have:=(hN _ hy.2).mpr (h2 _ hy.2);rwa [(C s).left_inv hy.1] at this
 intro s₀ h;have hs₀:s₀∈K:=h.mono λs hs=>NS.mp hs;have:=G9 ⟨a9,JR⟩ ⟨s₀,hs₀⟩;obtain ⟨s,hs⟩:=HS;have JU:s∈K:=by rw[this];trivial
 exact hs JU.self_of_nhds
lemma Sep.mono {n:ℕ} {M:Type} [Ad M] {C:AZ n M} {N N':M→ Prop}
 (h:Sep C N) (h':∀ s,N s→ N' s):Sep C N':=λs₀=>by
 obtain ⟨R,hR,K1,F,hF,h0,h1⟩:=h s₀;exact ⟨R,hR,K1,F,hF,h0,λz hz Hb=>h' _ (h1 z hz Hb)⟩
lemma KD {n m:ℕ} {M:Type} [Ad M] [A3 M] {C:AZ n M}
 {Y:M→ Af (m+1)} (hC:Ae C Y) {N:M→ Prop} (Hp:Ql C N)
 (HS:∃ s,¬ N s):Sep C λs=>¬ N s:=by
 have hd:=H8 hC Hp HS;obtain ⟨ι,Hp⟩:=Hp;intro s₀;obtain ⟨R,hR,K1,u,hu,hN⟩:=Hp s₀;obtain ⟨s,hs,h1,h2⟩:=((hd s₀).and_eventually
  (((C s₀).isOpen_inter_preimage Ag).mem_nhds ⟨hC.1 s₀,An hR⟩)).exists;have h3:=hN _ h2;rw[(C s₀).left_inv h1] at h3;obtain ⟨k,hk⟩:=not_forall.mp (mt h3.mpr hs);exact ⟨R,hR,K1,λz=>u z k,hu k,⟨_,h2,hk⟩,λz hz h h'=>h ((hN z hz).mp h' k)⟩
def HE {n:ℕ} (a b:Af n):Prop:=∀ k l,a k*b l=a l*b k
lemma HC {n:ℕ} {a b:Af n} (ha:a≠0) (hb:b≠0) :
 HE a b↔∃ c:ℂ,c≠0∧a=c•b:=by
 constructor
 ·intro h;obtain ⟨j,hj⟩:=Function.ne_iff.mp hb;have aP:b j≠0:=hj;have h1:a=(a j/b j)•b:=by
   ext k;simp only[D4,AH];rw[CY,Dr aP];exact h k j
  refine ⟨a j/b j,λh2=>ha ?_,h1⟩;rw[h1,h2,IG]
 ·rintro ⟨c,-,rfl⟩ k l;simp only[D4,AH];ring
lemma Hu {n:ℕ} {a:ℂ} (ha:a≠0) {u b:Af n}:HE (a•u) b↔HE u b:=
 I7 λk=>I7 λl=>by
  simp only[D4,AH,Bw,mul_right_inj' ha]
lemma K7 {n:ℕ} {a b:Af n}:HE a b↔HE b a:=
 ⟨λh k l=>by linear_combination -h k l,λh k l=>by linear_combination -h k l⟩
lemma H9 {n:ℕ} {u b:Af n} {j:Fin n} (hj:b j≠0) :
 HE u b↔∀ k,u k-u j*(b k/b j)=0:=by
 have h0:∀ k,u k-u j*(b k/b j)=0↔u k*b j=u j*b k:=λk=>by
  rw[AQ,mul_div_assoc',Dr hj]
 simp only[h0];refine ⟨λh k=>h k j,λh k l=>C4 hj ?_⟩;linear_combination b l*h k-b k*h l
lemma QC {n:ℕ} {a b c:Af n} {j:Fin n} (hj:c j≠0) (h:HE a c) (h':HE b c) :
 HE a b:=λk l=>C4 (B6 hj hj) (by
 linear_combination (b l*c j)*h k j+(a j*c k)*h' l j-(b k*c j)*h l j -
  (a j*c l)*h' k j)
variable {X S:Type} [Ad X] [Ad S]
 {A:AZ 3 X} {B:AZ 2 S} {r t:ℕ} {Z:X→ Af (r+1)} {W:S→ Af (t+1)}
 {f:X→ S}
lemma KY (hPA:Ae A Z) (x:X):Z x≠0:=by
 obtain ⟨j,hj⟩:=hPA.2.2.1 x;exact λh=>hj (by rw[h];rfl)
lemma Kd (hPA:Ae A Z) {u:Af (r+1)} (h0:u≠0) {x y:X}
 (h1:HE u (Z x)) (h2:HE u (Z y)):x=y:=by
 obtain ⟨c,hc,Y8⟩:=(HC h0 (KY hPA _)).mp h1;obtain ⟨c',aT,Jn⟩:=(HC h0 (KY hPA _)).mp h2;refine hPA.2.2.2.1 _ _ (c⁻¹*c') (B6 (Lv hc) aT) ?_;rw[FY,← Jn,Y8,FG,Gg hc,E1]
def Yk (B:AZ 2 S) {m:ℕ} (v:S→ Af m):Prop:=
 ∀ s₀,∃ R > 0,Ah (B s₀ s₀) R⊆(B s₀).target∧∃ u:Af 2→ Af m,
  (∀ k,Ac ℂ (λz=>u z k) (Ah (B s₀ s₀) R))∧
  ∀ z∈Ah (B s₀ s₀) R,∃ a:ℂ,a≠0∧v ((B s₀).symm z)=a•u z
def YP (A:AZ 3 X) (B:AZ 2 S) (f:X→ S) (τ:ℂ):Prop:=
 ∀ s₀,s₀∉zY A B f->∃ V:Set S,Av V∧s₀∈V∧
  V⊆(zY A B f)ᶜ∧∃ P,zZ A B f V (λ_=>1) (λ_=>τ) P
lemma H6 {n m:ℕ} {M:Type} [Ad M] {C:AZ n M} {Y:M→ Af (m+1)}
 (hC:Ae C Y) {i x:M} {j:Fin (m+1)} (hi:x∈(C i).source) (hj:Y x j≠0) :
 ∀ᶠ y in 𝓝 (C i x),Y ((C i).symm y) j≠0∧
  Aa ℂ (λz k=>Y ((C i).symm z) k/Y ((C i).symm z) j) y:=by
 have h1:∀ᶠ y in 𝓝 (C i x),Y ((C i).symm y) j≠0:=by
  have h0:∀ᶠ x' in 𝓝 ((C i).symm (C i x)),Y x' j≠0:=by
   rw[(C i).left_inv hi];exact (hC.2.2.2.2 j).1.mem_nhds hj
  exact ((C i).continuousAt_symm ((C i).map_source hi)).eventually h0
 filter_upwards[h1,(C i).open_target.mem_nhds ((C i).map_source hi)] with y hy QK;refine ⟨hy,?_⟩;have:=((hC.2.2.2.2 j).2 i _ ((C i).map_target QK) hy).1;rwa [(C i).right_inv QK] at this
lemma Qa [AN X] [A9 X] (hPA:Ae A Z) {n:ℕ} {u:Af n→ Af (r+1)}
 {σ:Af n→ X} {hJ:Af n} (hu:∀ k,Aa ℂ (λz=>u z k) hJ)
 (h0:u hJ≠0) (hσ:∀ᶠ z in 𝓝 hJ,u z≠0→ HE (u z) (Z (σ z))) :
 Aj σ hJ∧∀ i,σ hJ∈(A i).source→ Aa ℂ (λz=>A i (σ z)) hJ:=by
 have Q2:∀ᶠ z in 𝓝 hJ,u z≠0:=
  ((B7.mpr hu).continuousAt).eventually_ne h0;have Qi:=hσ.self_of_nhds h0;have Kj:Aj σ hJ:=by
  rw[Aj,_root_.tendsto_nhds];intro O hO Jc;have hK:Bq Oᶜ:=hO.isClosed_compl.isCompact;have h1:∀ᶠ z in 𝓝 hJ,∀ y∈Oᶜ,¬ HE (u z) (Z y):=by
   refine hK.eventually_forall_of_forall_eventually (P:=λz y=>¬ HE (u z) (Z y)) ?_;intro y hy;obtain ⟨j,hj⟩:=hPA.2.2.1 y;obtain ⟨k,hk⟩:=not_forall.mp (mt (H9 hj).mpr λh3=>
    hy (by rw[Kd hPA h0 h3 Qi];exact Jc));have Ks:=H6 hPA (hPA.1 y) hj;have h5:Aj (λy'=>Z y' k/Z y' j) y:=by
    refine hZ (C:=A) (hPA.1 y) ?_;exact B7.mp Ks.self_of_nhds.2 k
   have h6:Aj (λp:Af n× X=>u p.1 k-u p.1 j*(Z p.2 k/Z p.2 j)) (hJ,y):=by
    refine ContinuousAt.sub ?_ (ContinuousAt.mul ?_ ?_)
    ·exact AK (g:=λz=>u z k) (hu k).continuousAt Bp rfl
    ·exact AK (g:=λz=>u z j) (hu j).continuousAt Bp rfl
    ·exact AK (g:=λy'=>Z y' k/Z y' j) h5 BI rfl
   have h7:∀ᶠ p:Af n× X in 𝓝 (hJ,y),Z p.2 j≠0:=
    (BI (p:=(hJ,y))).eventually ((hPA.2.2.2.2 j).1.mem_nhds hj);filter_upwards[h6.eventually_ne hk,h7] with p hp Yo QI;exact hp ((H9 Yo).mp QI k)
  filter_upwards[h1,hσ,Q2] with z hz YX Jm;by_contra Q9;exact hz _ Q9 (YX Jm)
 refine ⟨Kj,λi hi=>?_⟩;obtain ⟨j,hj⟩:=hPA.2.2.1 (σ hJ);obtain ⟨c,hc,Y8⟩:=(HC h0 (KY hPA _)).mp Qi;have JO:u hJ j≠0:=by rw[Y8];exact B6 hc hj
 have Ks:=H6 hPA hi hj;have YI:∀ᶠ z in 𝓝 hJ,σ z∈(A i).source:=Kj.eventually ((A i).open_source.mem_nhds hi);have aG:∀ᶠ z in 𝓝 hJ,Z (σ z) j≠0:=Kj.eventually ((hPA.2.2.2.2 j).1.mem_nhds hj);refine KQ (Ks.mono λy hy=>hy.2) ((hPA.2.2.2.2 j).2 i _ hi hj).2
  (((A i).continuousAt hi).comp Kj) rfl (e:=λz k=>u z k/u z j)
  (B7.mpr λk=>by
   change Aa ℂ (λz=>u z k/u z j) hJ;exact (L3 (hu k) ((hu j).inv JO)).congr_of_eventuallyEq
    (Bc λz=>EC _ _)) ?_
 filter_upwards[YI,hσ,Q2,(hu j).continuousAt.eventually_ne JO,aG] with z h1 h2 h3 h4 h5;ext k;change Z ((A i).symm (A i (σ z))) k/Z ((A i).symm (A i (σ z))) j=u z k/u z j;rw[(A i).left_inv h1,F7 h5 h4];linear_combination -(h2 h3 k j)
lemma Kn (hPB:Ae B W) {P:Fin (r+1)→ Kh (Fin (t+1)) ℂ}
 (hP:∃ d,∀ k,(P k).IsHomogeneous d) :
 Yk B λs k=>Dl (W s) (P k):=by
 intro s₀;obtain ⟨d,hd⟩:=hP;obtain ⟨j,hj⟩:=hPB.2.2.1 s₀;obtain ⟨R,hR,hb⟩:=As.mp
  ((H6 hPB (hPB.1 s₀) hj).and ((B s₀).open_target.mem_nhds ((B s₀).map_source (hPB.1 s₀))));refine ⟨R,hR,λz hz=>(hb z hz).2,λz k=>Dl
  (λl=>W ((B s₀).symm z) l/W ((B s₀).symm z) j) (P k),λk z hz=>?_,λz hz=>?_⟩
 ·exact (Km (λl=>B7.mp (hb z hz).1.2 l) (P k)).differentiableWithinAt
 ·have h0:=(hb z hz).1.1;refine ⟨W ((B s₀).symm z) j^d,EK _ h0,?_⟩;ext k;simp only[D4,AH];rw[← Ke (hd k)];congr 2;ext l;field_simp
end SectionsI
section Sections2I
variable {X S:Type} [Ad X] [Ad S]
 {A:AZ 3 X} {B:AZ 2 S} {r t:ℕ} {Z:X→ Af (r+1)} {W:S→ Af (t+1)}
 {f:X→ S}
lemma Hd (hPA:Ae A Z) (hPB:Ae B W) {τ:ℂ} {V:Set S}
 {P:S->ℂ→ X} (h:zZ A B f V (λ_=>1) (λ_=>τ) P) (hV:Av V)
 {s₀:S} {G:Af 2->ℂ} {z:Af 2} (hz:z∈(B s₀).target)
 (QR:(B s₀).symm z∈V) (hG:Aa ℂ G z) :
 Aj (λz=>P ((B s₀).symm z) (G z)) z∧
 ∀ i,P ((B s₀).symm z) (G z)∈(A i).source→
  Aa ℂ (λz=>A i (P ((B s₀).symm z) (G z))) z:=by
 let s:=(B s₀).symm z;have aZ:(B s₀).symm z=s:=rfl;have hs₀:s∈(B s₀).source:=(B s₀).map_target hz;have Q4:B s₀ s=z:=(B s₀).right_inv hz;refine ⟨?_,λi hi=>?_⟩
 ·refine AK (g:=λq:S× ℂ=>P q.1 q.2)
   (f:=λz=>((B s₀).symm z,G z)) (h.2.2.2.2.2.2.1 s QR (G z)) ?_ rfl;exact ((B s₀).continuousAt_symm hz).prodMk hG.continuousAt
 ·have h1:=h.2.2.2.2.2.2.2.1 s QR (G z) i hi;have h2:Aa ℂ (λy=>(B s ((B s₀).symm y),G y)) z:=by
   refine DifferentiableAt.prodMk ?_ hG;have:=hPB.2.1 s₀ s s hs₀ (hPB.1 s);rwa [Q4] at this
  have h3:=Au z
   (g:=λq:Af 2× ℂ=>A i (P ((B s).symm q.1) q.2)) (by exact h1) h2;refine h3.congr_of_eventuallyEq ?_;have h4:∀ᶠ y in 𝓝 z,(B s₀).symm y∈(B s).source:=
   ((B s₀).continuousAt_symm hz).eventually ((B s).open_source.mem_nhds (hPB.1 s));filter_upwards[h4] with y hy;simp only[Function.comp,(B s).left_inv hy]
lemma HK [AN X] [A9 X] [A3 S]
 (hPA:Ae A Z) (hPB:Ae B W) {τ:ℂ} (hτ:0<τ.im)
 {v:S→ Af (r+1)} {p:S→ X} (hp:∀ s,v s≠0→ f (p s)=s∧HE (v s) (Z (p s)))
 (HI:Yk B v)
 (H5:∀ s₀,∃ᶠ s in 𝓝 s₀,v s≠0)
 {V:Set S} {P:S->ℂ→ X} (h:zZ A B f V (λ_=>1) (λ_=>τ) P) (hV:Av V)
 {s₀:S} (hs₀:s₀∈V) :
 ∃ g:S→ X,∀ᶠ y in 𝓝 s₀,f (g y)=y∧Aj g y∧(v y≠0→ g y=p y)∧
  ∀ i,g y∈(A i).source→
   Aa ℂ (λz=>A i (g ((B y).symm z))) (B y y):=by
 obtain ⟨HV,Hr,Hk,u,hu,QP⟩:=HI s₀;obtain ⟨Q8,Yb⟩:=hPA.2.2.1 (P s₀ 0);obtain ⟨Q1,Yt⟩:=hPA.2.2.1 (P s₀ (1/2));have Qd:∀ t,Aj (λs=>P s t) s₀:=λt=>
  AK (g:=λq:S× ℂ=>P q.1 q.2) (f:=λs=>(s,t))
   (h.2.2.2.2.2.2.1 s₀ hs₀ t) (by fun_prop) rfl;obtain ⟨Hv,Hf,KA,hb⟩:=H1 hPB s₀ (O:={s | s∈V∧Z (P s 0) Q8≠0∧
  Z (P s (1/2)) Q1≠0}) (by
  filter_upwards[hV.mem_nhds hs₀,(Qd 0).eventually ((hPA.2.2.2.2 Q8).1.mem_nhds Yb),
   (Qd (1/2)).eventually ((hPA.2.2.2.2 Q1).1.mem_nhds Yt)] with s h1 h2 h3;exact ⟨h1,h2,h3⟩)
 let R:=min HV Hv;have hR:0< R:=Df Hr Hf;have KK:Ah (B s₀ s₀) R⊆Ah (B s₀ s₀) HV:=Ar (Bg _ _);have K3:Ah (B s₀ s₀) R⊆Ah (B s₀ s₀) Hv:=Ar (AM _ _);have HO:∀ z∈Ah (B s₀ s₀) R,(v ((B s₀).symm z)≠0↔u z≠0)∧
  (∀ b,HE (v ((B s₀).symm z)) b→ HE (u z) b):=by
  intro z hz;obtain ⟨a,ha,Qn⟩:=QP z (KK hz);rw[Qn,smul_ne_zero_iff,and_iff_right ha];exact ⟨Iff.rfl,λb hb=>(Hu ha).mp hb⟩
 let σ:Af 2→ X:=λz=>p ((B s₀).symm z);have QQ:∀ z∈Ah (B s₀ s₀) R,∀ k,Aa ℂ (λz=>u z k) z:=λz hz k=>
  (hu k).differentiableAt (Ag.mem_nhds (KK hz));have hσ:∀ z∈Ah (B s₀ s₀) R,u z≠0→ Aj σ z∧
  ∀ i,σ z∈(A i).source→ Aa ℂ (λz=>A i (σ z)) z:=by
  intro z hz Hb;refine Qa hPA (QQ z hz) Hb ?_;filter_upwards[Ag.mem_nhds hz] with y hy YN;exact (HO y hy).2 _ (hp _ ((HO y hy).1.mpr YN)).2
 have Q2:∀ z∈Ah (B s₀ s₀) R,u z≠0->∀ᶠ y in 𝓝 z,u y≠0:=λz hz Hb=>
  ((B7.mpr (QQ z hz)).continuousAt).eventually_ne Hb;have QV:∀ s,s∈V→ v s≠0->∃ t,P s t=p s:=λs h1 h2=>
  h.2.2.2.2.1 s h1 _ (hp s h2).1;choose! tt htt using QV;have J5:∃ (H0:ℂ) (j k:Fin (r+1)),(∀ z∈Ah (B s₀ s₀) R,Z (P ((B s₀).symm z) H0) j≠0)∧
  ∃ z∈Ah (B s₀ s₀) R,u z k-u z j*(Z (P ((B s₀).symm z) H0) k/Z (P ((B s₀).symm z) H0) j)≠0:=by
  obtain ⟨s,YB,h1,HF⟩:=((H5 s₀).and_eventually
   (((B s₀).isOpen_inter_preimage Ag).mem_nhds ⟨hPB.1 s₀,An hR⟩)).exists;set Hg:=B s₀ s;have Ky:u Hg≠0:=(HO Hg HF).1.mp (by rwa [(B s₀).left_inv h1]);have Y3:∀ (H0:ℂ) (j:Fin (r+1)),(∀ z∈Ah (B s₀ s₀) R,Z (P ((B s₀).symm z) H0) j≠0)→
   P ((B s₀).symm Hg) H0≠σ Hg->∃ k,u Hg k-u Hg j*
    (Z (P ((B s₀).symm Hg) H0) k/Z (P ((B s₀).symm Hg) H0) j)≠0:=by
   intro H0 j hj HS;exact not_forall.mp (mt (H9 (hj Hg HF)).mpr λh5=>HS (Kd hPA Ky h5
    ((HO Hg HF).2 _ (hp _ ((HO Hg HF).1.mpr Ky)).2)))
  by_cases h1:P ((B s₀).symm Hg) 0=σ Hg
  ·have h2:P ((B s₀).symm Hg) (1/2)≠σ Hg:=by
    rw[← h1,Ne,hB h (hb Hg (K3 HF)).1,CF];exact H2 hτ
   obtain ⟨k,hk⟩:=Y3 (1/2) Q1 (λz hz=>(hb z (K3 hz)).2.2) h2;exact ⟨1/2,Q1,k,λz hz=>(hb z (K3 hz)).2.2,Hg,HF,hk⟩
  ·obtain ⟨k,hk⟩:=Y3 0 Q8 (λz hz=>(hb z (K3 hz)).2.1) h1;exact ⟨0,Q8,k,λz hz=>(hb z (K3 hz)).2.1,Hg,HF,hk⟩
 obtain ⟨H0,j,k,hj,hF0⟩:=J5;have aK:∀ z∈Ah (B s₀ s₀) R,∀ k,Aa ℂ
  (λz=>Z (P ((B s₀).symm z) H0) k/Z (P ((B s₀).symm z) H0) j) z:=by
  intro z hz k;let x:=P ((B s₀).symm z) H0;obtain ⟨h1,h2⟩:=Hd hPA hPB h hV (G:=λ_=>H0) (Hk (KK hz))
   (hb z (K3 hz)).1 (Ak _);have h3:=h2 x (hPA.1 x);have h4:=B7.mp (H6 hPA (hPA.1 x) (hj z hz)).self_of_nhds.2 k;refine (Au z (g:=λw=>Z ((A x).symm w) k/Z ((A x).symm w) j)
   (by exact h4) h3).congr_of_eventuallyEq ?_;filter_upwards[h1.eventually ((A x).open_source.mem_nhds (hPA.1 x))] with y hy;simp only[Function.comp,(A x).left_inv hy]
 have Q3:Ac ℂ (λz=>u z k-u z j*
  (Z (P ((B s₀).symm z) H0) k/Z (P ((B s₀).symm z) H0) j)) (Ah (B s₀ s₀) R):=
  λz hz=>((QQ z hz k).sub ((QQ z hz j).mul (aK z hz k))).differentiableWithinAt;obtain ⟨G,Qs,hG⟩:=zI hτ hR Q3 hF0
  (g:=λz=>tt ((B s₀).symm z)-H0) (by
   intro z hz JK;have QR:=(hb z (K3 hz)).1;have Hb:u z≠0:=by
    intro h0;apply JK;rw[h0];simp
   have hv:=(HO z hz).1.mpr Hb;have h1:=htt _ QR hv;refine ⟨λhL=>JK ?_,?_⟩
   ·rw[← hB h QR,h1] at hL;have h2:=(HO z hz).2 _ (hp _ hv).2;rw[hL] at h2;exact (H9 (hj z hz)).mp h2 k
   ·obtain ⟨hc,hd⟩:=hσ z hz Hb;obtain ⟨T,hT,HP⟩:=h.2.2.2.2.2.2.2.2 _ QR (tt ((B s₀).symm z));rw[h1] at hT HP;refine ⟨λy=>T (σ y)-H0,?_⟩;have h5:∀ᶠ y in 𝓝 z,P (f (σ y)) (T (σ y))=σ y∧
     ∀ i,σ y∈(A i).source→ Aa ℂ (λz=>T ((A i).symm z)) (A i (σ y)):=
     hc.eventually HP;filter_upwards[h5,Q2 z hz Hb,Ag.mem_nhds hz] with y h6 h7 h8;obtain ⟨Y8,Yv⟩:=hσ y h8 h7;have K8:=(hb y (K3 h8)).1;have YC:=(HO y h8).1.mpr h7;refine ⟨DifferentiableAt.sub_const ?_ _,?_⟩
    ·let x:=σ y;refine (Au y (g:=λz=>T ((A x).symm z)) (h6.2 x (hPA.1 x))
      (Yv x (hPA.1 x))).congr_of_eventuallyEq ?_;filter_upwards[Y8.eventually ((A x).open_source.mem_nhds (hPA.1 x))] with y' K2;simp only[Function.comp,(A x).left_inv K2]
    ·rw[sub_sub_sub_cancel_right,← hB h K8,htt _ K8 YC];have h9:=h6.1;rw[(hp _ YC).1] at h9;exact h9.symm)
 have Hp:∀ z∈Ah (B s₀ s₀) R,Aj (λz=>P ((B s₀).symm z) (G z+H0)) z:=
  λz hz=>(Hd hPA hPB h hV (G:=λz=>G z+H0) (Hk (KK hz))
   (hb z (K3 hz)).1 ((Qs.differentiableAt (Ag.mem_nhds hz)).add_const _)).1;have YR:∀ z∈Ah (B s₀ s₀) R,v ((B s₀).symm z)≠0→
  P ((B s₀).symm z) (G z+H0)=p ((B s₀).symm z):=by
  intro z hz hv;have Hb:=(HO z hz).1.mp hv;have Qp:=(H3 Q3 hF0 z hz).and_eventually (Ag.mem_nhds hz);refine FM (Hp z hz) (hσ z hz Hb).1 (Qp.mono ?_);rintro y ⟨hy,YY⟩;have YN:u y≠0:=by
   intro h0;apply hy;rw[h0];simp
  have K8:=(hb y (K3 YY)).1;have YC:=(HO y YY).1.mpr YN;change P _ (G y+H0)=p _;rw[← htt _ K8 YC,hB h K8];have:=(hG y YY hy).neg;convert this using 1;ring
 refine ⟨λy=>P y (G (B s₀ y)+H0),?_⟩;filter_upwards[((B s₀).isOpen_inter_preimage Ag).mem_nhds
  ⟨hPB.1 s₀,An hR⟩] with y hy;have aR:=(B s₀).left_inv hy.1;have YO:=(B y).left_inv (hPB.1 y);have K8:=(hb _ (K3 hy.2)).1;have h8:=YR _ hy.2;rw[aR] at K8 h8;have hd:=Qs.differentiableAt (Ag.mem_nhds hy.2);have h9:∀ i,P ((B y).symm (B y y)) (G (B s₀ ((B y).symm (B y y)))+H0)∈(A i).source→_:=
  (Hd hPA hPB h hV (s₀:=y) (G:=λz=>G (B s₀ ((B y).symm z))+H0)
   ((B y).map_source (hPB.1 y)) (by rwa [YO]) ((Au _ (g:=G)
    (by rw[YO];exact hd) (hPB.2.1 y s₀ y (hPB.1 y) hy.1)).add_const _)).2;rw[YO] at h9;exact ⟨h.2.2.2.1 y K8 _,AK (g:=λq:S× ℂ=>P q.1 q.2)
  (f:=λy=>(y,G (B s₀ y)+H0)) (h.2.2.2.2.2.2.1 y K8 _) (GR.prodMk
   ((AK (g:=G) hd.continuousAt ((B s₀).continuousAt hy.1) rfl).add_const _))
  rfl,h8,h9⟩
end Sections2I
section GoodI
variable {X S:Type} [Ad X] [Ad S] [A3 X] [A3 S]
 {A:AZ 3 X} {B:AZ 2 S} {r t:ℕ} {Z:X→ Af (r+1)} {W:S→ Af (t+1)}
 {f:X→ S}
lemma Hs (hPA:Ae A Z) (hPB:Ae B W) (hEll:C9 A B f)
 (Hl:Av (zY A B f)ᶜ) (hA:X):∃ R > 0,Ah (A hA hA) R⊆(A hA).target∧
  ∃ u:Af 3→ Fin 2->ℂ,(∀ k,Ac ℂ (λz=>u z k) (Ah (A hA hA) R))∧
  ∀ z∈Ah (A hA hA) R,(f ((A hA).symm z)∈zY A B f↔∀ k,u z k=0):=by
 have hs:=(A hA).map_source (hPA.1 hA);have JM:∀ U∈𝓝 (f hA),∃ R > 0,∀ z∈Ah (A hA hA) R,
  z∈(A hA).target∧f ((A hA).symm z)∈U:=λU hU=>by
  refine As.mp (D7.mpr ⟨(A hA).open_target.mem_nhds hs,
   (AK (g:=f) hEll.1.continuousAt
    ((A hA).continuousAt_symm hs) rfl).eventually ?_⟩);change U∈𝓝 (f ((A hA).symm (A hA hA)));rwa [(A hA).left_inv (hPA.1 hA)]
 by_cases hs:f hA∈zY A B f
 ·obtain ⟨U,hU,YW,YZ,KE⟩:=hEll.2.2.2.2.2 (f hA) hs;obtain ⟨R,hR,hb⟩:=JM U (hU.mem_nhds YW);have hd:∀ k:Fin 2,Ac ℂ (λz=>B (f hA) (f ((A hA).symm z)) k -
   B (f hA) (f hA) k) (Ah (A hA hA) R):=λk z hz=>by
   have:=hEll.2.2.1 hA (f hA) _ ((A hA).map_target (hb z hz).1) (YZ (hb z hz).2);rw[(A hA).right_inv (hb z hz).1] at this;exact ((B7.mp this k).sub_const _).differentiableWithinAt
  rcases KE with hc | hc
  ·refine ⟨R,hR,λz hz=>(hb z hz).1,_,hd,λz hz=>(hc _ (hb z hz).2).trans ?_⟩;simp only[AQ];exact ⟨λh k=>by rw[h],λh=>(B (f hA)).injOn (YZ (hb z hz).2) (hPB.1 _) (funext h)⟩
  ·refine ⟨R,hR,λz hz=>(hb z hz).1,_,λ_=>hd 0,
    λz hz=>(hc _ (hb z hz).2).trans ?_⟩;simp only[AQ,forall_const]
 ·obtain ⟨R,hR,hb⟩:=JM _ (Hl.mem_nhds hs);exact ⟨R,hR,λz hz=>(hb z hz).1,λ_ _=>1,λk=>Bt _,
   λz hz=>⟨λh=>absurd h (hb z hz).2,λh=>absurd (h 0) Br⟩⟩
lemma K0 (hPA:Ae A Z) (hPB:Ae B W) (hEll:C9 A B f)
 (Hl:Av (zY A B f)ᶜ):∀ hA,∃ᶠ x in 𝓝 hA,f x∉zY A B f:=by
 refine H8 hPA (N:=λx=>f x∈zY A B f)
  ⟨_,Hs hPA hPB hEll Hl⟩ ?_;obtain ⟨s,hs⟩:((zY A B f)ᶜ).Nonempty:=hEll.2.2.2.1.nonempty;obtain ⟨x,rfl⟩:=hEll.2.1 s;exact ⟨x,hs⟩
end GoodI
section Good2I
variable {X S:Type} [Ad X] [Ad S] [A3 X]
 {A:AZ 3 X} {B:AZ 2 S} {r t:ℕ} {Z:X→ Af (r+1)} {W:S→ Af (t+1)}
 {f:X→ S}
lemma KG [A3 S] (hPA:Ae A Z) (hPB:Ae B W)
 (hEll:C9 A B f) {τ:ℂ} (hτ:0<τ.im) (Hl:Av (zY A B f)ᶜ)
 (hrig:YP A B f τ) {v:S→ Af (r+1)} (HI:Yk B v)
 (H5:∀ s₀,∃ᶠ s in 𝓝 s₀,v s≠0) :
 Sep A λx=>¬ (f x∈zY A B f∨HE (v (f x)) (Z x)):=by
 refine KD hPA ⟨Fin 2× Fin (r+1),λhA=>?_⟩ ?_
 ·obtain ⟨HV,Hr,Hk,u,hu,Yg⟩:=HI (f hA);obtain ⟨Hv,Hf,KA,ud,QQ,YG⟩:=Hs hPA hPB hEll Hl hA;obtain ⟨j,hj⟩:=hPA.2.2.1 hA;have hs:=(A hA).map_source (hPA.1 hA);have h1:∀ᶠ y in 𝓝 (f ((A hA).symm (A hA hA))),y∈(B (f hA)).source∧
   B (f hA) y∈Ah (B (f hA) (f hA)) HV:=by
   rw[(A hA).left_inv (hPA.1 hA)];exact ((B (f hA)).isOpen_inter_preimage Ag).mem_nhds ⟨hPB.1 _,An Hr⟩
  have aQ:Aj (λz=>f ((A hA).symm z)) (A hA hA):=
   AK (g:=f) hEll.1.continuousAt ((A hA).continuousAt_symm hs) rfl;obtain ⟨R,hR,hb⟩:=As.mp (D7.mpr
   ⟨D7.mpr ⟨(A hA).open_target.mem_nhds hs,aQ.eventually h1⟩,
    D7.mpr ⟨Aw _ Hf,H6 hPA (hPA.1 hA) hj⟩⟩);let w:Af 3→ Af 2:=λz=>B (f hA) (f ((A hA).symm z));have Jw:∀ z∈Ah (A hA hA) R,∀ k,Aa ℂ (λz=>u (w z) k) z:=by
   intro z hz k;have Hy:=(hb z hz).1.1;have:=hEll.2.2.1 hA (f hA) ((A hA).symm z) ((A hA).map_target Hy) (hb z hz).1.2.1;rw[(A hA).right_inv Hy] at this;exact Au z (g:=λy=>u y k) ((hu k).differentiableAt
    (Ag.mem_nhds (hb z hz).1.2.2)) this
  refine ⟨R,hR,λz hz=>(hb z hz).1.1,λz k=>ud z k.1*(u (w z) k.2-u (w z) j*
   (Z ((A hA).symm z) k.2/Z ((A hA).symm z) j)),λk z hz=>
   (((QQ k.1).differentiableAt (Ag.mem_nhds (hb z hz).2.1)).mul ((Jw z hz k.2).sub
    ((Jw z hz j).mul (B7.mp (hb z hz).2.2.2 k.2)))).differentiableWithinAt,
   λz hz=>?_⟩;obtain ⟨a,ha,Qn⟩:=Yg _ (hb z hz).1.2.2;rw[(B (f hA)).left_inv (hb z hz).1.2.1] at Qn;beta_reduce;rw[YG z (hb z hz).2.1,Qn,Hu ha,H9 (hb z hz).2.2.1];refine ⟨?_,λh=>?_⟩
  ·rintro (h | h) k
   ·exact mul_eq_zero_of_left (h _) _
   ·exact Ee _ (h _)
  ·by_contra h';push Not at h';obtain ⟨⟨k,hk⟩,l,hl⟩:=h';exact B6 hk hl (h (k,l))
 ·obtain ⟨s₁,Hn⟩:=hEll.2.2.2.1.nonempty;obtain ⟨s,YB,Qe⟩:=((H5 s₁).and_eventually (Hl.mem_nhds Hn)).exists;obtain ⟨V,hV,HL,Kp,P,hP⟩:=hrig s Qe;by_contra h;push Not at h;have h2:∀ t,HE (v s) (Z (P s t)):=λt=>by
   have:=h (P s t);rw[hP.2.2.2.1 s HL t] at this;exact this.resolve_left Qe
  have h3:=(hB hP HL _ _).mp (Kd hPA YB (h2 (1/2)) (h2 0));rw[CF] at h3;exact H2 hτ h3
end Good2I
section FinalI
variable {X S:Type} [Ad X] [Ad S]
 [AN X] [A9 X] [A3 X] [AN S] [A9 S] [A3 S]
 {A:AZ 3 X} {B:AZ 2 S} {r t:ℕ} {Z:X→ Af (r+1)} {W:S→ Af (t+1)}
 {f:X→ S}
lemma Kq (hPA:Ae A Z) (hPB:Ae B W) {τ:ℂ} (hτ:0<τ.im)
 (Hl:Av (zY A B f)ᶜ) (hrig:YP A B f τ) {v:S→ Af (r+1)} {p:S→ X}
 (hp:∀ s,v s≠0→ f (p s)=s∧HE (v s) (Z (p s))) (HI:Yk B v)
 (H5:∀ s₀,∃ᶠ s in 𝓝 s₀,v s≠0) :
 ∃ σ:S→ X,Ku A B f σ∧∀ s,s∉zY A B f→ HE (v s) (Z (σ s)):=by
 classical
 have Jo:∀ s,s∉zY A B f->∃ g:S→ X,∀ᶠ y in 𝓝 s,f (g y)=y∧Aj g y∧
  (v y≠0→ g y=p y)∧∀ i,g y∈(A i).source→
   Aa ℂ (λz=>A i (g ((B y).symm z))) (B y y):=λs hs=>by
  obtain ⟨V,hV,HL,-,P,hP⟩:=hrig s hs;exact HK hPA hPB hτ hp HI H5 hP hV HL
 choose! g hg using Jo;have JC:∀ s,s∉zY A B f->∀ᶠ y in 𝓝 s,g y y=g s y:=by
  intro s hs;filter_upwards[(hg s hs).eventually_nhds,Hl.mem_nhds hs] with y h1 hy;refine FM (hg y hy).self_of_nhds.2.1 h1.self_of_nhds.2.1
   (((H5 y).and_eventually ((hg y hy).and h1)).mono λy' h=>?_);rw[h.2.1.2.2.1 h.1,h.2.2.2.2.1 h.1]
 refine ⟨λs=>g s s,λs hs=>?_,λs hs=>?_⟩
 ·have h0:=(hg s hs).self_of_nhds;refine ⟨h0.1,h0.2.1.congr ((JC s hs).mono λy h=>h.symm),
   λi hi=>(h0.2.2.2 i hi).congr_of_eventuallyEq ?_⟩;have h1:∀ᶠ y in 𝓝 ((B s).symm (B s s)),g y y=g s y:=by
   rw[(B s).left_inv (hPB.1 s)];exact JC s hs
  filter_upwards[((B s).continuousAt_symm ((B s).map_source (hPB.1 s))).eventually h1] with z hz;rw[hz]
 ·by_cases hv:v s=0
  ·intro k l;simp[hv]
  ·beta_reduce;rw[(hg s hs).self_of_nhds.2.2.1 hv];exact (hp s hv).2
lemma KT (hPA:Ae A Z) (hPB:Ae B W)
 (hEll:C9 A B f) (hInf:InfiniteSections Z W f) {τ:ℂ} (hτ:0<τ.im)
 (Hl:Av (zY A B f)ᶜ) (hrig:YP A B f τ) :
 ∃ σ:ℕ→ S→ X,(∀ i,Ku A B f (σ i))∧
  (∀ i j,i≠j→ Sep B λs=>s∉zY A B f→σ i s≠σ j s)∧
  Sep A λx=>f x∉zY A B f∧x≠σ 0 (f x):=by
 classical
 obtain ⟨Pp,Jj,aL,Y4⟩:=hInf;let v:ℕ→ S→ Af (r+1):=λi s k=>Dl (W s) (Pp i k);have QI:∀ i s,v i s≠0->∃ x,f x=s∧HE (v i s) (Z x):=λi s h0=>by
  obtain ⟨x,hx,a,ha,aO⟩:=aL i s h0;exact ⟨x,hx,(HC h0 (KY hPA x)).mpr ⟨a,ha,aO⟩⟩
 choose! p hp using QI;have HI:∀ i,Yk B (v i):=λi=>Kn hPB (Jj i);have H5:∀ i s₀,∃ᶠ s in 𝓝 s₀,v i s≠0:=by
  intro i;refine H8 hPB (N:=λs=>v i s=0) ⟨Fin (r+1),λs₀=>?_⟩ ?_
  ·obtain ⟨R,hR,K1,u,hu,Yg⟩:=HI i s₀;refine ⟨R,hR,K1,u,hu,λz hz=>?_⟩;obtain ⟨a,ha,Qn⟩:=Yg z hz;change v i _=0↔_;rw[Qn,smul_eq_zero,IQ ha,funext_iff];rfl
  ·obtain ⟨s,k,l,h⟩:=Y4 i (i+1) (by omega);refine ⟨s,λh0=>h ?_⟩;change v i s k*v (i+1) s l=v i s l*v (i+1) s k;rw[h0];simp
 choose σ hσ Qr using λi=>Kq hPA hPB hτ Hl hrig (hp i) (HI i) (H5 i);refine ⟨σ,hσ,λi j Y6=>(KD hPB (N:=λs=>HE (v i s) (v j s))
  ⟨Fin (r+1)× Fin (r+1),λs₁=>?_⟩ ?_).mono λs h hs h'=>h ?_,
  (KG hPA hPB hEll hτ Hl hrig (HI 0) (H5 0)).mono λx h=>
   ⟨λh'=>h (.inl h'),λh'=>h (.inr ?_)⟩⟩
 ·obtain ⟨R,hR,K1,u,hu,Yg⟩:=HI i s₁;obtain ⟨R',Yj,-,u',Yi,Jk⟩:=HI j s₁;have h1:=Ar (x:=B s₁ s₁) (Bg R R');have h2:=Ar (x:=B s₁ s₁) (AM R R');refine ⟨min R R',Df hR Yj,h1.trans K1,λz k=>u z k.1*u' z k.2 -
   u z k.2*u' z k.1,λk=>(((hu _).mono h1).mul ((Yi _).mono h2)).sub
    (((hu _).mono h1).mul ((Yi _).mono h2)),λz hz=>?_⟩;obtain ⟨a,ha,Qn⟩:=Yg z (h1 hz);obtain ⟨b,hb,a6⟩:=Jk z (h2 hz);beta_reduce;rw[Qn,a6,Hu ha,K7,Hu hb,K7];exact ⟨λh k=>AQ.mpr (h k.1 k.2),λh k l=>AQ.mp (h (k,l))⟩
 ·obtain ⟨s,k,l,h⟩:=Y4 i j Y6;exact ⟨s,λhP=>h (hP k l)⟩
 ·obtain ⟨k,hk⟩:=hPA.2.2.1 (σ j s);have:=Qr i s hs;rw[h'] at this;exact QC hk this (Qr j s hs)
 ·have:=Qr 0 (f x) λh'=>h (.inl h');rwa [← h'] at this
lemma Qy (hPA:Ae A Z) (hPB:Ae B W) (hEll:C9 A B f)
 {τ:ℂ} (hτ:0<τ.im) (Hl:Av (zY A B f)ᶜ) {σ:ℕ→ S→ X} {d:ℕ->ℂ}
 (KU:∀ i j,i≠j→¬ z2 τ (d i-d j))
 (hd:∀ s,s∉zY A B f->∃ V P,s∈V∧Hw A B f τ (σ 0) V P∧
  ∀ s'∈V,∀ i,σ i s'=P s' (d i))
 (HU:Sep A λx=>f x∉zY A B f∧x≠σ 0 (f x)) :
 ∃ T:X->ℂ,(∀ hA,HN τ (λz=>T ((A hA).symm z)) (A hA hA))∧
  ∃ s V P,s∈V∧Hw A B f τ (σ 0) V P∧∀ t,z2 τ (T (P s t)-t):=by
 classical
 choose! Vf Pf Kr using hd;have QB:∀ a b s₁,a∉zY A B f→ b∉zY A B f→ s₁∈Vf a→ s₁∈Vf b→
  ∀ t,Pf b s₁ t=Pf a s₁ t:=by
  intro a b s₁ ha hb h1 h2 t;obtain ⟨-,Jy,JZ⟩:=Kr a ha;obtain ⟨-,aV,JV⟩:=Kr b hb;obtain ⟨u,hu⟩:=He hPA hPB hτ Jy aV h1 h2;have aU:((u:ℂˣ):ℂ)=1:=by
   refine Ka hτ u.2 KU λi=>?_;have h3:=JZ s₁ h1 i;rw[JV s₁ h2 i,hu,hB Jy.2.2.1 h1] at h3;exact h3
  rw[hu,aU,CD]
 have QV:∀ x,f x∉zY A B f->∃ t,Pf (f x) (f x) t=x:=λx hx=>
  (Kr _ hx).2.1.2.2.1.2.2.2.2.1 _ (Kr _ hx).1 x rfl;choose! Tf hTf using QV;have Jv:∀ x,f x∉zY A B f->∃ T':X->ℂ,∀ᶠ y in 𝓝 x,f y∉zY A B f∧
  z2 τ (Tf y-T' y)∧
  ∀ i,y∈(A i).source→ Aa ℂ (λz=>T' ((A i).symm z)) (A i y):=by
  intro x hx;obtain ⟨h1,h2,-⟩:=Kr _ hx;obtain ⟨T',-,Yu⟩:=h2.2.2.1.2.2.2.2.2.2.2.2 _ h1 (Tf x);rw[hTf x hx] at Yu;refine ⟨T',?_⟩;have JT:∀ᶠ y in 𝓝 x,f y∈Vf (f x):=hEll.1.continuousAt.eventually (h2.1.mem_nhds h1);filter_upwards[Yu,JT] with y hy K8;have Qq:f y∉zY A B f:=h2.2.1 K8;refine ⟨Qq,?_,hy.2⟩;obtain ⟨h3,-,-⟩:=Kr _ Qq;have h5:=hTf y Qq;rw[QB (f x) (f y) (f y) hx Qq K8 h3] at h5;rw[← hB h2.2.2.1 K8,h5,hy.1]
 have a0:∀ hA,∃ R > 0,Ah (A hA hA) R⊆(A hA).target∧∃ G:Af 3->ℂ,
  Ac ℂ G (Ah (A hA hA) R)∧∀ z∈Ah (A hA hA) R,
   f ((A hA).symm z)∉zY A B f→ z2 τ (Tf ((A hA).symm z)-G z):=by
  intro hA;obtain ⟨R,hR,K1,F,hF,hF0,a5⟩:=HU hA;obtain ⟨G,hG,aN⟩:=zI hτ hR hF hF0 (g:=λz=>Tf ((A hA).symm z)) (by
   intro z hz Hb;obtain ⟨h1,h2⟩:=a5 z hz Hb;refine ⟨λhL=>h2 ?_,?_⟩
   ·obtain ⟨h3,h4,-⟩:=Kr _ h1;have h6:=(hB h4.2.2.1 h3 (Tf ((A hA).symm z)) 0).mpr (by rw[CF];exact hL);rw[hTf _ h1,h4.2.2.2 _ h3] at h6;exact h6
   ·obtain ⟨T',HP⟩:=Jv _ h1;have Hy:=K1 hz;refine ⟨λz=>T' ((A hA).symm z),?_⟩;filter_upwards[((A hA).continuousAt_symm Hy).eventually HP,
     (A hA).open_target.mem_nhds Hy] with y hy QK;have:=hy.2.2 hA ((A hA).map_target QK);rw[(A hA).right_inv QK] at this;exact ⟨this,hy.2.1⟩)
  refine ⟨R,hR,K1,G,hG,λz hz Yw=>?_⟩;have Hy:=K1 hz;obtain ⟨T',HP⟩:=Jv _ Yw;have h0:=HP.self_of_nhds;have h1:=h0.2.2 hA ((A hA).map_target Hy);rw[(A hA).right_inv Hy] at h1;have h2:=(H4 hτ).mem_of_frequently_of_tendsto
   (f:=λy=>T' ((A hA).symm y)-G y) (((H3 hF hF0 z hz).and_eventually
    (D7.mpr ⟨Ag.mem_nhds hz,
     ((A hA).continuousAt_symm Hy).eventually HP⟩)).mono λy hy=>by
    have:=(aN y hy.2.1 hy.1).sub hy.2.2.2.1;change z2 τ (T' _-G y);convert this using 1;ring)
   (h1.continuousAt.sub (hG.differentiableAt (Ag.mem_nhds hz)).continuousAt).tendsto
  change z2 τ (T' ((A hA).symm z)-G z) at h2;convert h0.2.1.add h2 using 1;ring
 choose R hR K1 G hG hK using a0;have key:∀ Hm y,y∈(A Hm).source→ A Hm y∈Ah (A Hm Hm) (R Hm)→
  Aj (λy=>G Hm (A Hm y)) y∧
  ∀ᶠ y' in 𝓝 y,f y'∉zY A B f→ z2 τ (Tf y'-G Hm (A Hm y')):=λHm y h1 h2=>
  ⟨AK (g:=G Hm) ((hG Hm).differentiableAt
   (Ag.mem_nhds h2)).continuousAt ((A Hm).continuousAt h1) rfl,by
   filter_upwards[((A Hm).isOpen_inter_preimage Ag).mem_nhds ⟨h1,h2⟩] with y' K2 hD;have:=hK Hm _ K2.2;rw[(A Hm).left_inv K2.1] at this;exact this hD⟩
 refine ⟨λx=>G x (A x x),λhA=>⟨G hA,?_⟩,?_⟩
 ·filter_upwards[Ag.mem_nhds (An (hR hA))] with z hz;have Hy:=K1 hA hz;refine ⟨(hG hA).differentiableAt (Ag.mem_nhds hz),?_⟩;obtain ⟨c1,e1⟩:=key _ ((A hA).symm z) (hPA.1 _) (An (hR _));obtain ⟨c2,e2⟩:=key hA _ ((A hA).map_target Hy) (by rwa [(A hA).right_inv Hy]);have h1:=(H4 hτ).mem_of_frequently_of_tendsto
   (f:=λy'=>G ((A hA).symm z) (A ((A hA).symm z) y')-G hA (A hA y'))
   (((K0 hPA hPB hEll Hl _).and_eventually (e1.and e2)).mono λy hy=>by
    have:=(hy.2.2 hy.1).sub (hy.2.1 hy.1);change z2 τ (G _ _-G hA _);convert this using 1;ring) (c1.sub c2).tendsto
  change z2 τ (G ((A hA).symm z) (A ((A hA).symm z) ((A hA).symm z)) -
   G hA (A hA ((A hA).symm z))) at h1;rwa [(A hA).right_inv Hy] at h1
 ·obtain ⟨s₀,hs₀⟩:((zY A B f)ᶜ).Nonempty:=hEll.2.2.2.1.nonempty;obtain ⟨h1,h2,-⟩:=Kr s₀ hs₀;refine ⟨s₀,Vf s₀,Pf s₀,h1,h2,λt=>?_⟩;have JA:f (Pf s₀ s₀ t)=s₀:=h2.2.2.1.2.2.2.1 s₀ h1 t;have JB:f (Pf s₀ s₀ t)∉zY A B f:=by rw[JA];exact hs₀
  have h3:=hTf _ JB;rw[JA,hB h2.2.2.1 h1] at h3;convert h3.sub ((key _ _ (hPA.1 _) (An (hR _))).2.self_of_nhds JB) using 1;ring
theorem zJ (hPA:Ae A Z) (hPB:Ae B W)
 (hEll:C9 A B f) (hconst:∀ h:zU B,h.z0)
 (hIrr:IrregularityZero A) (hInf:InfiniteSections Z W f)
 (hrig:∃ τ:ℂ,0<τ.im∧∀ s₀,s₀∉zY A B f->∃ V:Set S,Av V∧s₀∈V∧
  V⊆(zY A B f)ᶜ∧∃ P,zZ A B f V (λ_=>1) (λ_=>τ) P):False:=by
 obtain ⟨τ,hτ,Qv⟩:=hrig;have Hl:Av (zY A B f)ᶜ:=by
  rw[C5];intro s hs;obtain ⟨V,hV,HL,Kp,-⟩:=Qv s hs;exact Ln (hV.mem_nhds HL) Kp
 obtain ⟨σ,hσ,Yq,HU⟩:=KT hPA hPB hEll hInf hτ Hl Qv;have Qp:∀ s,s∉zY A B f->∃ V P,s∈V∧Hw A B f τ (σ 0) V P:=by
  intro s hs;obtain ⟨V,hV,HL,Kp,P,hP⟩:=Qv s hs;obtain ⟨V',P',h1,-,h2⟩:=Kf hPA hPB hEll hP hV Kp (hσ 0) HL;exact ⟨V',P',h1,h2⟩
 have KW:∀ i V P,Hw A B f τ (σ 0) V P->∀ s₁∈V,∃ d,∀ᶠ s in 𝓝 s₁,σ i s=P s d:=by
  intro i V P hN s₁ Hn;by_cases hi:i=0
  ·subst hi;exact ⟨0,C2 (hN.1.mem_nhds Hn) λs hs=>(hN.2.2.2 s hs).symm⟩
  ·exact Kc hPA hPB hEll Hl hconst hτ (hσ i) Qp (Yq i 0 hi) hN Hn
 obtain ⟨d,hd⟩:=HM hPA hPB hEll Hl hτ hσ KW Qp;have KU:∀ i j,i≠j→¬ z2 τ (d i-d j):=by
  intro i j Y6 hL;obtain ⟨s₀,hs₀⟩:((zY A B f)ᶜ).Nonempty:=hEll.2.2.2.1.nonempty;obtain ⟨R,hR,K1,F,hF,hF0,Kx⟩:=Yq i j Y6 s₀;obtain ⟨Hv,Hf,-,h1⟩:=H1 hPB s₀ (Hl.mem_nhds hs₀);obtain ⟨z,Q4,hz⟩:=Ha hR hF hF0 (Df hR Hf);have aB:z∈Ah (B s₀ s₀) R:=Ar (Bg _ _) Q4;have Yw:=h1 z (Ar (AM _ _) Q4);apply Kx z aB hz Yw;obtain ⟨V,P,HL,hN,hV⟩:=hd _ Yw;rw[hV _ HL i,hV _ HL j,hB hN.2.2.1 HL];exact hL
 obtain ⟨T,hT,s,V,P,HL,hN,Yp⟩:=Qy hPA hPB hEll hτ Hl KU hd HU;obtain ⟨c,hc⟩:=Ko hPA hIrr hτ hT (P s 0);have Qd:Aj (P s) 0:=
  AK (g:=λq:S× ℂ=>P q.1 q.2) (f:=λt=>(s,t))
   (hN.2.2.1.2.2.2.2.2.2.1 s HL 0) (by fun_prop) rfl;have h1:∀ᶠ t in 𝓝 (0:ℂ),z2 τ (t-0):=by
  filter_upwards[Qd.eventually hc] with t ht;have h2:=((Yp t).neg.add ht).sub ((Yp 0).neg.add (Qd.eventually hc).self_of_nhds);convert h2 using 1;ring
 obtain ⟨δ,hδ,J9⟩:=hY hτ;have h5:∀ᶠ t in 𝓝[≠] (0:ℂ),False:=by
  filter_upwards[A5 h1,A5 (Aw 0 hδ),
   AX] with t a b c;exact c (J9 t (by simpa using a) (by simpa using b))
 exact h5.exists.choose_spec
end FinalI
end MI
end
export MI (zJ)
theorem z3:¬ Example false:=by
 rintro ⟨X,S,_,_,_,_,_,_,_,_,A,B,r,t,Z,W,f,hPA,hPB,hEll,hRank,hIrr,hInf,_⟩;have hconst:∀ h:zU B,h.z0:=zD hPB hRank;exact zJ hPA hPB hEll hconst hIrr hInf (zL hPA hPB hEll hconst)
end OMA.S_mo_447210.zz
open OMA.S_mo_447210 in
theorem OMA.disproof:¬ (type_of% @OMA.S_mo_447210.main):=
 OMA.S_mo_447210.zz.z3
