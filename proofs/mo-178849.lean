import OMAStatements.S_mo_178849
noncomputable section
open _root_ renaming le_rfl->bA,sub_pos->bB,inv_pos->bC,abs_le->bD,mul_eq_zero->bE,continuous_const->bF,norm_pos_iff->bG,mem_extremePoints_iff_left->bH,pow_succ'->bI,continuous_subtype_val->bJ,isUnit_iff_ne_zero->bK,pow_mul->bM,pow_add->bN,min_eq_left->bO,pow_zero->bP,mul_neg->bQ,nhdsWithin_le_nhds->bR,add_smul->bS,norm_zero->bT,finRotate_last->bU,map_one->bV,if_neg->bW,zero_le_one->bX,le_div_iff₀->bY,div_mul_cancel₀->bZ,lt_of_lt_of_le->b0,sub_smul->b1,smul_sub->b2,abs_of_pos->b3,sub_le_sub_right->b4,div_nonneg->b5,abs_nonneg->b6,le_abs_self->b7,isClosed_iInter->b8,neg_le_neg_iff->b9,lt_of_not_ge->ba,lt_irrefl->bb,div_le_div_of_nonneg_right->bc,le_trans->bd,dist_nonneg->be,sub_mul->bf,continuous_finsetSum->bg,one_pow->bh,inv_one->bi,continuous_pi->bj,LinearEquiv->bk,div_eq_mul_inv->bl,add_le_add_left->bm,measurableSet_Ioo->bq,measurable_fst->br,tsum_eq_sum->bt,continuous_const_smul->bu,connectedComponentIn_subset->bv,isPreconnected_connectedComponentIn->bw,neg_one_mul->bx,le_max_left->bz,le_max_right->nA,sub_eq_add_neg->nB,ite_self->nC,mul_inv_cancel->nD,norm_sum_le->nE,finsum_eq_finsetSum_of_support_subset->nF,mul_right_cancel->nG,isOfFinOrder_iff_pow_eq_one->nH,subset_antisymm->nI,mul_nonpos_of_nonneg_of_nonpos->nJ,inv_nonneg->nK,sub_ne_zero->nL,affineSpan_induction->nM,vsub_eq_sub->nN,vadd_eq_add->nO,add_comm->nP,IsTopologicalAddGroup->nQ,ContinuousSMul->nR,LocallyConvexSpace->nS,closure_convexHull_extremePoints->nT,isClosed_le->nU,not_true_eq_false->nV,and_true->nW,exists_subset_affineIndependent_affineSpan_eq_top->nX,affineIndependent_equiv->nY,image_openSegment->nZ,affineIndependent_of_subsingleton->n0,le_of_eq->n1,PseudoEMetricSpace->n2,affineSpan_le->n3,convexHull_empty->n4,mul_lt_mul_of_pos_left->n5,zero_sub->n6,LipschitzOnWith->n7,div_mul_eq_mul_div->n8,add_nonneg->n9,iff_true->na,continuousOn_iff_continuous_domRestrict->nb,abs_of_nonpos->nc,sq_le_sq₀->nd,finrank_vectorSpan_range_le->nf,vsub_mem_vectorSpan->ng,intrinsicInterior->ni,add_le_add_right->nj,convex_segment->nk,left_mem_segment->nl,right_mem_segment->nm,ite_smul->nn,dist_eq_norm->np,inv_mul_cancel_left->nq,neg_lt_neg_iff->ns,measurable_id->nv,inner_add_right->nw,inner_smul_right->nx,real_inner_self_eq_norm_sq->ny,add_sub_cancel->nz,inner_zero_left->fA,inner_smul_left->fB,disjointed_subset->fC,iUnion_disjointed->fD,disjoint_disjointed->fE,IntervalIntegrable->fG,inv_mul_eq_one->fH,isOpen_iInter_of_finite->fI,mem_connectedComponentIn->fJ,exists_prop->fK,neg_le_neg->fL,mul_inv_cancel_left->fM,min_le_right->fN,div_le_iff₀->fO,algebraMap->fP,neg_smul->fQ,zsmul_eq_mul->fR,AffineSubspace->fS,neg_lt_neg->fT,convex_halfSpace_le->fU,not_le_of_gt->fV,not_lt_of_ge->fW,apply_ite->fX,mul_left_cancel->fY,measurable_of_finite->fZ,finRotate_of_lt->f0,finsum_eq_if->f1,finsum_mem_range->f2,isConj_iff->f3,sub_neg_eq_add->f4,smul_neg->f5,zpow_add->f6,mul_eq_right->f7,mul_inv_cancel_right->f8,smul_comm->f9,IsIdempotentElem->fa,insert->ua,BorelSpace->uc,Module->ud,affineSpan->ue,borel->uh,congrFun->uk,Pairwise->ul,finRotate->ur,T2Space->ut,subset_rfl->uw,Convex->ux,eq_comm->uz,norm_nonneg->uC,mul_add->uD,mul_comm->uE,connectedComponentIn->uG,nsmul_eq_mul->uH,Submodule->uI,map_mul->uL,add_mul->uM,smul_smul->uN,smul_zero->uO,linearOrderOfSTO->uU,WellOrderingRel->uV,Subgroup->uX,norm_smul->u0,zero_add->u1,reduceIte->u2,true_and->u3,dif_pos->u4,tsum_fintype->u7,map_pow->je,Finsupp->jf,sSup->jg,mul_pos->jh,CoeFun->ji,subset_affineSpan->jj,ContinuousOn->jk,mul_inv_rev->jm,smul_inv_smul->jn,measurableSet_le->jo,Matrix->jp,one_ne_zero->jt,Monotone->ju,neg_mul->jy,IsOfFinOrder->jA,Commute->jC,TopologicalSpace->jD,ENNReal->jF,if_pos->jG,segment->jH,and_congr_right->jI,ne_of_lt->jK,le_refl->jM,IsChain->jO,CommRing->jS,lt_of_le_of_lt->jV,dist_comm->j0,measurable_pi_apply->j3,top_unique->j4,vectorSpan->j5,measurableSet_lt->j7,inv_inv->j8,MeasurableSingletonClass->kd,OpensMeasurableSpace->ke,Multiplicative->kf,ZMod->kg,smul_mul_assoc->kj,Decidable->kn,mul_inv_cancel₀->kq,smul_add->kr,div_pos->ks,add_div->ku,IsClosed->kv,AddCommMonoid->ky,map_zsmul->kz,mul_sub->kD,abs_of_nonneg->kE,mul_ite->kF,continuous_subtype_val->kJ,inv_mul_cancel->kL,continuous_apply->kM,direction_affineSpan->kO,affineSpan_convexHull->kP,zero_smul->kR,tsum_congr->kS,measurableSet_singleton->kU,finrank_euclideanSpace_fin->kV,Real->O,Complex->yZ,convexHull->zA,Finset->w,PreAbstractSimplicialComplex->zG,NormedAddCommGroup->zH,ExteriorAlgebra->zI,TopologicalSpace->zJ,SimpleGraph->zK,MulAction->zL,MeasurableSpace->zO,LinearOrder->zQ,DecidableEq->zR,NormedSpace->zT,Countable->zV,subset_convexHull->zW,IsCancelSMul->zZ,Fintype->z2,AddCommGroup->z4,MeasurableSet->z5,map_smul->z6,FiniteDimensional->z7,IsLocallyConstant->z9,convex_convexHull->zc,mul_assoc->zd,convexHull_nonempty_iff->ze,CompactSpace->zf,Group->zi,mul_le_mul_of_nonneg_left->zj,AffineIndependent->zk,smul_eq_mul->zl,convexHull_mono->zn,ContinuousConstSMul->zp,MetricSpace->zt,PseudoMetricSpace->zw,convexHull_subset_affineSpan->qC,convexHull_min->qL,intrinsicInterior_subset->qN,TotallyDisconnectedSpace->qV,lt_of_le_of_ne->q4,Isometry->q7,measurable_const->q9,map_sum->qa,map_add->qb,EuclideanSpace->qd,InnerProductSpace->qg,inv_smul_smul->qj,one_mul->qo,map_sub->qp,map_zero->qs,le_antisymm->qt,one_smul->qv,MonoidAlgebra->qw,LipschitzWith->qx,mul_nonneg->xG,ite_true->xN,mul_smul_comm->xW,ne_of_gt->x0,mul_smul->x1,ite_false->x2,mul_zero->x7,le_of_not_gt->xl,sub_eq_zero->xu,Set->z,Fin->vB,Nat->l,Subtype->vD,Finite->vE,Nonempty->vF,Measurable->vG,Disjoint->vH,Continuous->vI,congrArg->vJ,mul_one->vK,sub_nonneg->vL,sub_self->vM,add_zero->vN,zero_mul->vO,sub_zero->vP,pow_succ->vQ,add_le_add->vR,continuous_const->vS,IsCompact->vT,IsClopen->vU,IsPreconnected->vV,IsConj->vW
open Geometry renaming SimplicialComplex.mem_space_iff->zB,SimplicialComplex.onFinsupp->zC,SimplicialComplex->zD
open Finset renaming Subset.refl->uQ,le_sup'->jl,single_le_sum->jJ,coe_injective->jQ,map_eq_image->jR,induction_on->kw,singleton_nonempty->kB,mem_insert_of_mem->kI,sum_map->kK,sum_attach->kQ,measurable_sum->kW,centroid_def->lj,subset_insert->ll,card_erase_lt_of_mem->ln,mem_preimage->lq,ext->lr,mem_inter->ls,sum_ite_eq'->lB,sum_div->lE,smul_mem_smul_finset->lK,sum_const_zero->lM,card_smul_finset->lO,sup'_le->lW,range->lX,sum_filter->l6,sum_singleton->l8,sum_eq_sum_iff_of_le->rs,affineCombination_eq_linear_combination->rt,map_nonempty->rz,map_inter->rA,map_injective->rC,mem_erase->rE,ne_of_mem_erase->rF,insert_erase->rG,centroid_map->rI,image_congr->rK,powerset->rL,Subset.antisymm->rM,mem_convexHull'->rT,exists_mem_eq_sup'->tu,card_biUnion_le->tD,smul_finset_nonempty->tK,smul_finset_subset_smul_finset->tL,sum_neg_distrib->tT,sum_product->tX,exists_eq_insert_iff->t2,sum_boole->t5,map_map->me,map_refl->mh,sum_fiberwise_of_maps_to->mi,card_le_card_of_injOn->mj,card_singleton->ml,univ->zE,mem_image->zS,mem_filter->zU,sum_congr->zX,coe_image->za,coe_nonempty->zo,univ_nonempty->zs,eq_of_subset_of_card_le->zv,mem_univ->qE,mem_image_of_mem->qJ,card_image_le->qM,sum_le_sum->qQ,not_nonempty_iff_eq_empty->qS,sum_sub_distrib->qT,card_image_of_injective->qZ,mem_map->q1,image_nonempty->q3,mem_insert_self->q6,inter_subset_left->q8,mem_biUnion->qc,card_le_card->qe,sum_add_distrib->qh,mul_sum->qi,coe_inter->qy,mem_powerset->qz,mem_singleton->xD,image_image->xE,coe_map->xJ,card_pos->xM,sum_apply->xS,filter_subset->xT,card_univ->xU,singleton_subset_iff->xV,inter_subset_right->xY,sum_const->x6,sum_eq_single->xb,sum_subset->xd,mem_of_mem_erase->xe,mem_insert->xf,smul_sum->xi,card_insert_of_notMem->xj,sum_mul->xp,sum_eq_zero->xq,mem_singleton_self->xs,sum_insert->vX,sum_image->vY,subset_union_left->vZ,subset_union_right->v0,coe_univ->v1,mem_union_right->v2,mem_union_left->v3,coe_insert->v4,sum_nonneg->v5,finite_toSet->v6,mem_product->v7,sum_comm->v8,card_eq_one->v9,erase_subset->va
open MulAction renaming toPerm_apply->md,compHom->mC,compHom_smul_def->mD,injective->mI,toPerm->zM,stabilizer->zY,orbitRel.Quotient->z1,orbit->xg
open Function renaming Surjective->kN,support->l3,const->re,HasFiniteSupport->rf,not_injective_iff->tQ,Embedding.refl->mf,Embedding.ext->mg,Injective->zN,comp_apply->qF,comp_def->qr
open Set renaming univ->uP,Subset.antisymm->uR,mem_range_self->jq,image_inter->jN,image_image->jP,mem_sdiff->jX,mem_univ->jY,mem_insert->kt,inter_eq_right->kx,preimage->kX,Ioi->k9,image_univ->la,mem_insert_of_mem->lf,not_subset->lm,image_preimage_eq_of_subset->lo,ext_iff->lu,Icc->lC,Finite.biUnion->lF,Finite.preimage->lG,preimage_mono->lI,preimage_iUnion->lJ,inter_comm->lQ,indicator_of_notMem->lT,mem_union->lU,iUnion_inter->lV,disjoint_left->lZ,smul_set_mono->l0,not_nonempty_iff_eq_empty->ru,insert_subset_insert->rv,mem_image->rB,image_insert_eq->rD,inter_subset_inter_right->rH,image_subset_image_iff->rJ,finite_iUnion->r1,countable_iUnion->r2,to_countable->r6,inter_eq_self_of_subset_left->th,indicator_of_mem->tq,eq_empty_of_subset_empty->tt,preimage_inter->tv,preimage_ofPred_eq->tw,piecewise->ty,Subset.refl->tz,ncard_eq_toFinset_card->tH,mem_range->t9,powersetCard->zP,mem_iUnion->z0,inter_subset_left->zb,range->zr,mem_ofPred_eq->qP,mem_iUnion₂->qR,mem_inter_iff->qU,inter_subset_right->q0,powersetCard.ofFinEmbEquiv->ql,eq_empty_iff_forall_notMem->qm,inter_eq_left->qq,mem_empty_iff_false->xB,mem_iInter->xI,inter_assoc->xK,Finite.mem_toFinset->xP,subset_inter->x3,mem_preimage->x4,image_mono->vb,mem_singleton_iff->vc,mem_insert_iff->vd
open Subtype renaming val->uo,dist_eq->kH,val_injective->kY,range_coe_subtype->tl,ext->z3
open Finsupp renaming single_left_injective->k4,mapDomain_equiv_apply->k5,lapply->lD,linearEquivFunOnFinite->lL,mapDomain_comp->rm,mapDomain_apply->rO,basisSingleOne->rR,domLCongr_single->r7,mapDomain_single->t7,single->z8,linearCombination->qA,mem_support_iff->qB,notMem_support_iff->qD,domLCongr->qH,linearCombination_apply->qK,sum->qX,single_apply->xQ,finsetSum_apply->xR,mapDomain->xc,sum_mapDomain_index->xm,lmapDomain->ve,smul_apply->vf
open Real renaming sign_zero->kc,sign_neg->l2,sq_sqrt->te,sqrt_pos->tS,sign_of_neg->t3,sign_of_pos->t4,sqrt->zg,sign->qn,sqrt_nonneg->vg,dist_eq->vh
open Multiplicative renaming ofAdd->rd,toAdd->zh
open Subgroup renaming closure->kl,mem_zpowers_iff->ld,centralizer->zm,zpowers->qI,mem_centralizer_singleton_iff->xC,mem_zpowers->xO
open ENNReal renaming sum_lt_top->j6,toReal_mono->j9,toReal_add->lR,toReal_ofReal->lS,ofReal_one->r9,mul_div_cancel_right->ti,mul_lt_top->tm,ofReal_ne_top->tp,tsum_le_tsum->tx,toReal_mul->tI,toReal_sum->tR,ofReal->zq
open LinearMap renaming id->uW,proj->j1,id_apply->lc,mem_range->lx,map_finsupp_linearCombination->ro,sum_apply->ry,pi->tn,sub_apply->mq,zero_apply->mr,mem_range_self->my,comp_apply->zu,congr_fun->xH,neg_apply->xX
open Fintype renaming equivFin->jL,card_ne_zero->kG,card_of_subtype->rW,card_coe->tk,card_sigma->tC,card->zx,ofFinite->xn,card_fin->xo
open Module renaming Basis->ly,Basis.repr_self->l5,Free.chooseBasis->rc,finrank->qG
open Submodule renaming mul_mem_mul->jU,coe_smul->k8,subtype_apply->ra,Quotient.mk_eq_zero->rn,coe_sum->tW,coe_add->mm,coe_sub->mF,zero_mem->mK,starProjection_eq_self_iff->mN,span_induction->qO,smul_mem->qY,span->qk,subset_span->xr,add_mem->vi,sum_mem->vj
open Matrix renaming trace->un,toLin'->uJ,vecTail->k7,diag->rq,ext->rr,col->tb,mulVec_injective_iff_isUnit->tf,mulVec_surjective_iff_isUnit->tg,det->qW,isUnit_iff_isUnit_det->xh
open Equiv renaming Perm.sign->uA,sum_comp->kA,ext->rp,refl->rN,apply_symm_apply->rU,mulRight->mb,coe_toEmbedding->mc,swap->mB,Perm->q2,symm_apply_apply->xF
open Bornology renaming IsBounded->q5
open ExteriorAlgebra renaming ιMulti_succ_apply->jT,ι_sq_zero->ki,exteriorPower->lw,map_apply_ιMulti->rb,ιMulti_span_fixedDegree->rP,ιMulti_zero_apply->rQ,map->qf,map_apply_ι->xA,ι->vk,ιMulti->vl
open Fin renaming cons->uB,cases->uK,lastCases->uY,elim0->u6,snoc->jc,sum_univ_succ->jr,val_zero->k6,snoc_castSucc->lg,sum_univ_succAbove->lh,succ_ne_zero->l4,sum_univ_one->l9,castSucc_ne_last->rg,induction->rh,succ_succAbove_succ->tU,succAbove_ne_zero_zero->tV,cons_succ->t1,castSucc_succ->mu,snoc_last->mx,val_last->mG,sum_univ_castSucc->mH,last->qu
open Nat renaming cast_one->jv,sqrt->jw,le_induction->kC,cast_mul->kZ,cast_add->k0,find_spec->lz,find_min'->lA,le_antisymm->l1,le_floor_iff->r0,cast_pow->ta,add_sub_cancel->tB,one_le_pow->tE,factorial_succ->tF,pow_le_pow_right->tG,cast_zero->mn,cast_sum->mo,cast_pos->xL,zero_le->x8,card_le_card_of_injective->x9,card->xa,cast_nonneg->xt,card_eq_fintype_card->vm,mul_le_mul_right->vn
open MonoidAlgebra renaming coeff_sum->ms,lift->mL,lift_apply->mM,mapDomainRingHom->x5
open InnerProductSpace renaming toDual->ts,euclideanHausdorffMeasure_eq_volume->xk
abbrev yY(Y:Type*):=Y→₀ O
abbrev yX(Y:Type*):=Y→₀ yZ
abbrev yW(n:l):=vB (n+1)
abbrev yV{Y:Type*}[zR Y](K:zG Y):=zC (𝕜:=O) K
open MeasureTheory renaming lintegral_finsetSum->bL,lintegral_tsum->bn,measure_iUnion->bo,measure_iUnion_le->bp,ae_restrict_of_ae->bs,lintegral_const->nh,lintegral_indicator->nr,lintegral_add_left->nu,ae_all_iff->fF,Measure->ub,Measure.count->ug,volume->ui,MeasurePreserving->uj,IsFiniteMeasure->up,IsProbabilityMeasure->uF,measure_mono->uS,lintegral_mono->uT,SimpleFunc->u9,measure_empty->js,ProbabilityMeasure->km
open Quotient renaming inductionOn->uf,mk->uq,sound->ja,lift->jB,exact->kk,out_eq->li,out->lP,map->rl
open exteriorPower renaming map->us,ιMulti->uZ,ιMulti_apply_coe->jz,map_apply_ιMulti->lb,basis_apply->rS
open Sum renaming elim->uu,inr->lk
open False renaming elim->uy
open Units renaming smul_def->u5,val_neg->tN,val_one->tO,neg_smul->tP
open WithLp renaming toLp->u8,linearEquiv->tj
open QuotientGroup renaming mk->jb,mk_mul_of_mem->ma
open ConjClasses renaming mk->jd,mk_eq_mk_iff_isConj->mJ
open Subsingleton renaming elim->jx
open SimpleGraph renaming card_neighborSet_eq_degree->jE,Iso.comap->lN,dist_le->rX,Embedding.induce->rY,Walk.length_map->rZ
open IsLocallyConstant renaming iff_eventually_eq->jW,const->kh,of_constant->r8
open Metric renaming infDist->jZ,ball->r3,isOpen_ball->r4
open IsCancelSMul renaming right_cancel->j2
open Int renaming cast_one->ka,cast_neg->k2,castRingHom->tc,units_eq_one_or->tM,cast_pow->tY,cast_smul_eq_zsmul->mz,units_mul_self->mA
open Complex renaming ofReal_neg->kb,ofReal_zero->k3,ofReal_one->l7,ofReal_mul->tZ,ofReal_pow->t0,ofReal_sub->t6,ofReal->mE
open AffineMap renaming const->ko,eqOn_affineSpan->kp
open MeasurableSet renaming iUnion->kT,iInter->lH
open TopologicalSpace renaming induced->k1,Clopens->tJ
open Classical renaming decEq->lv,choice->rx,choose_spec->r5
open Filter renaming Eventually.of_forall->lY,Eventually.mono->rV,eventually_all_finite->t8
open List renaming ofFn->ri,ofFn_succ'->rj,prod_concat->rk,mem_toFinset->tA,ofFn_succ->mv,prod_cons->mw
open EuclideanSpace renaming real_norm_sq_eq->td
section
open OMA.S_mo_178849
namespace IX
lemma K7{N G Q:Type}[zi N][zi G][zi Q](i:N→*G)(p:G→*Q)(K:zN i)(F:i.range=p.ker)(L:TorsionFree N)(M:TorsionFree Q):TorsionFree G:=by
 intro g J;obtain⟨k,E,C⟩:=J.exists_pow_eq_one
 have B:g∈p.ker:=by
  apply MonoidHom.mem_ker.mpr;apply M;exact nH.mpr ⟨k,E,by rw[←je,C,bV]⟩
 rw[←F]at B;obtain⟨n,rfl⟩:=B;have D:n^k=1:=K (by rw[je,C,bV])
 rw[L n (nH.mpr ⟨k,E,D⟩),bV]
lemma Tt (kap:∀(G:Type) [zi G],TorsionFree G->HasOnlyTrivialIdempotents G):type_of% @OMA.S_mo_178849.main:=by
 constructor
 ·intro N G Q _ _ _ i p E _ C B F _ _;exact kap G (K7 i p E C B F)
 ·intro N H _ _ Z B D _ _;apply kap
  exact K7 SemidirectProduct.inl SemidirectProduct.rightHom
   SemidirectProduct.inl_injective SemidirectProduct.range_inl_eq_ker_rightHom B D
end IX
end
section
open Set
open scoped Pointwise Classical
namespace OMA.Eh
def H1:Prop:=∀(V:Type) [zH V] [zT O V],let C:=zD O V
 let c (s:w V):=zA O (s:z V);let B (p:z V):=∃(R:V→ₗ[O]O) (r:O),p={x|R x<=r};let act (s:w V) (A:w (z V)):=(A.image (λ p=>c s∩p)).filter (λ q=>q.Nonempty/\q≠c s)
 ∃F:w V->w (z V)->C,∀(K:C) (A:w V->w (z V)),(∀s∈K.faces,∀p∈A s,B p)->(∀s∈K.faces,∀t⊆s,t.Nonempty->act t (A s)=act t (A t))->
 ∃G:C,G.faces={u | ∃s∈K.faces,u∈(F s (A s)).faces}/\G.space=K.space/\∀s∈K.faces,let L:=F s (A s)
 L.faces.Finite/\L.space=c s/\{u∈G.faces|(u:z V)⊆c s}=L.faces/\(∀u∈G.faces,c u∩c s=zA O ((u:z V)∩c s))/\(∀u∈L.faces,∀(R:V→ₗ[O]O) (r:O),{x|R x<=r}∈A s->c u⊆{x|R x<=r}\/c u⊆{x|r<=R x})/\∀e:V ≃L[O] V,(F (s.map e.toEquiv.toEmbedding) ((A s).image (λ p=>e '' p))).faces=(λ u:w V=>u.map e.toEquiv.toEmbedding) '' L.faces
open Set MeasureTheory Finsupp Geometry TopologicalSpace
def H2:Prop:=∀(H Y:Type)(X:Profinite.{0})[zi H][zV H][zV Y][zQ Y][zL H Y][zZ H Y][zL H X][zp H X][zZ H X],letI:=uh X;∀U:km X,(∀h:H,uj (h•·:X->X) U U)->∀(G:zK Y)[G.LocallyFinite],G.Connected->(∀(h:H) u v,G.Adj (h•u) (h•v)↔G.Adj u v)->∀D n:l,2<=D->(∀y,G.degree y<=D)->(4*D^3+D+3)^2<=n->∀T:w (w Y),(∀t∈T,t.card=n+1/\(G.induce ↑t).Connected)->
 (∀(V:Type)[zH V][zT O V],let c (s:w V):=zA O ↑s;let C:=SimplicialComplex O V;let J s (A:w _):=(A.image (c s∩·)).filter λ q↦q.Nonempty/\q≠c s;∃Φ:_->_->C,∀L:C,∀A:_->w (z V),(∀s∈L.faces,∀p∈A s,∃R:V→ₗ[O]O,∃r,p={x|R x<=r})->(∀s∈L.faces,∀t⊆s,t.Nonempty->J t (A s)=J t (A t))->∃M:C,M.space=L.space/\∀s∈L.faces,let N:=Φ s (A s);N.faces.Finite/\N.space=c s/\{u∈M.faces|↑u⊆c s}=N.faces/\(∀u∈M.faces,c u∩c s=zA O (↑u∩c s))/\(∀u∈N.faces,∀(R:V→ₗ[O]O) r,{x|R x<=r}∈A s->c u⊆{x|R x<=r}\/c u⊆{x|r<=R x})/\∀e:V≃L[O]V,(Φ (s.image e) ((A s).image (e ''·))).faces=(·.image e)''N.faces)->
 let V:=yY Y;let S:=SimplicialComplex O V;let c (s:w V):=zA O ↑s;let a (h:H):=mapDomain (M:=O) (h•·)
 ∀K:S,K.faces=(·.image (single · 1))''{s|s.Nonempty/\∃h:H,∃t∈T,s⊆h•t}->
 ∃C:w V->O,∀W>0,∃(Z:l->X->S) (P:_->_->z V),(∀s∈K.faces,s.card=n+1->∫x,((P 0 x∩c s).ncard:O)∂U<=C s*W)/\(∀i x,∀v∈P i x,∃s∈(Z i x).faces,v∈c s/\c s⊆P i x)/\(∀i,∀t∈K.faces,z9 λ x↦({s∈(Z i x).faces|↑s⊆c t},P i x∩c t))/\(∀i h x,(·.image (a h))''(Z i x).faces⊆(Z i (h•x)).faces/\a h ''P i x⊆P i (h•x))/\(∀x,Z n x=K/\P n x=K.space)/\∀i<n,∀x,(Z i x).space=K.space/\(∀t∈(Z (i+1) x).faces,(∀s∈(Z i x).faces,c s∩c t=zA O (↑s∩c t))/\{s∈(Z i x).faces|↑s⊆c t}.Finite)/\P i x⊆P (i+1) x/\(∀t∈(Z (i+1) x).faces,c t⊆P (i+1) x->∀s∈(Z i x).faces,c s⊆c t∩P i x->s.card<t.card)/\∀A⊆P (i+1) x\P i x,vV ((linearCombination O (lp.single 2 · (1:O)))''A)->∀p∈A,∀q∈A,jg {r|∃f:Y->O,(∀u v,f u-f v<=G.dist u v)/\linearCombination O f (p-q)=r}<=8*D^2*√n
def H3:Prop:=∀(H Y:Type)[zi H][zV H][zV Y][zQ Y][zL H Y][zZ H Y](_:Y)(G:zK Y)[G.LocallyFinite],G.Connected->(∀(h:H) u v,G.Adj (h•u) (h•v)↔G.Adj u v)->∀D n:l,2<=D->(∀y,G.degree y<=D)->(4*D^3+D+3)^2<=n->∀T:w (w Y),(∀t∈T,t.card=n+1/\(G.induce ↑t).Connected)->
(∀(X:Profinite.{0})[zL H X][zp H X][zZ H X],letI:=uh X;∀μ:km X,(∀h:H,uj (h•·:X->X) μ μ)->
 let V:=yY Y;let S:=SimplicialComplex O V;let c (s:w V):=zA O ↑s;let a (h:H):=mapDomain (M:=O) (h•·)
 ∀K:S,K.faces=(·.image (single · 1))''{s|s.Nonempty/\∃h:H,∃t∈T,s⊆h•t}->
 ∃C:w V->O,∀ε>0,∃(Z:l->X->S) (P:_->_->z V),(∀s∈K.faces,s.card=n+1->∫x,((P 0 x∩c s).ncard:O)∂μ<=C s*ε)/\(∀i x,∀v∈P i x,∃s∈(Z i x).faces,v∈c s/\c s⊆P i x)/\(∀i,∀t∈K.faces,z9 λ x↦({s∈(Z i x).faces|↑s⊆c t},P i x∩c t))/\(∀i h x,(·.image (a h))''(Z i x).faces⊆(Z i (h•x)).faces/\a h ''P i x⊆P i (h•x))/\(∀x,Z n x=K/\P n x=K.space)/\∀i<n,∀x,(Z i x).space=K.space/\(∀t∈(Z (i+1) x).faces,(∀s∈(Z i x).faces,c s∩c t=zA O (↑s∩c t))/\{s∈(Z i x).faces|↑s⊆c t}.Finite)/\P i x⊆P (i+1) x/\(∀t∈(Z (i+1) x).faces,c t⊆P (i+1) x->∀s∈(Z i x).faces,c s⊆c t∩P i x->s.card<t.card)/\∀A⊆P (i+1) x\P i x,vV ((linearCombination O (lp.single 2 · (1:O)))''A)->∀p∈A,∀q∈A,jg {r|∃f:Y->O,(∀u v,f u-f v<=G.dist u v)/\linearCombination O f (p-q)=r}<=8*D^2*√n)->
 let E:=λ k↦⋀[yZ]^k (Y→₀yZ);let pW:=λ k (v:vB k->Y)↦uZ yZ k λ i↦single (v i) (1:yZ);let S:=λ k↦qk yZ {x|∃v:vB k->Y,(zE.image v∈ua ∅ {s:w Y|s.Nonempty/\∃h:H,∃t∈T,s⊆h•t})/\pW k v=x};let a:=λ k (h:H)↦us k (lmapDomain yZ yZ λ y:Y↦h•y)
 ∀d:∀k,E (k+1)→ₗ[yZ]E k,(∀k v,d k (pW (k+1) v)=∑i:vB (k+1),(-1:yZ)^i.1•pW k (v∘i.succAbove))->∀(c:S (n+1)) (ψ:E (n+1)→ₗ[yZ]yZ) (δ:O),0<δ->∃A:∀k,E k→ₗ[yZ]E k,(∀x,A 0 x=x)/\(∀k x,x∈S (k+1)->d k (A (k+1) x)=A k (d k x))/\(∀k h x,x∈S k->a k h (A k x)=A k (a k h x))/\‖ψ (A (n+1) c)‖<δ
def H4:Prop:=(∀(H Y:Type) [zi H] [zV H] [zV Y] [zQ Y] [zL H Y] [zZ H Y] (_:Y) (G:zK Y) [G.LocallyFinite],G.Connected->(∀(h:H) u v,G.Adj (h•u) (h•v)↔G.Adj u v)->∀(D n:l),2<=D->(∀y,zx (G.neighborSet y)<=D)->(4*D^3+D+3)^2<=n->∀T:w (w Y),(∀t∈T,t.card=n+1/\(G.induce (t:z Y)).Connected)->let E:=λ k=>⋀[yZ]^k (yX Y)
 let R:=λ k (v:vB k->Y)=>uZ yZ k (λ i=>z8 (v i) (1:yZ));let S:=λ k=>qk yZ {x | ∃v:vB k->Y,(zE.image v∈ua ∅ {s:w Y|s.Nonempty/\∃h:H,∃t∈T,s⊆h•t})/\R k v=x}
 let a:=λ k (h:H)=>us k (ve yZ yZ (λ y:Y=>h•y))
 ∀(d:∀k,E (k+1)→ₗ[yZ]E k),(∀k v,d k (R (k+1) v)=∑i:vB (k+1),(-1:yZ)^i.1•R k (v∘i.succAbove))->
 ∀(c:S (n+1)) (U:E (n+1)→ₗ[yZ]yZ) (Z:O),0<Z->
 ∃A:∀k,E k→ₗ[yZ]E k,(∀x,A 0 x=x)/\(∀k x,x∈S (k+1)->d k (A (k+1) x)=A k (d k x))/\(∀k h x,x∈S k->a k h (A k x)=A k (a k h x))/\‖U (A (n+1) c)‖<Z)->∀(G:Type) [zi G],OMA.S_mo_178849.TorsionFree G->OMA.S_mo_178849.HasOnlyTrivialIdempotents G
open OMA.S_mo_178849
lemma main:H1->H2->H3->H4->type_of% @OMA.S_mo_178849.main:=by
 intro g a b K
 have scalar:=K (by
  classical
  intro H Y _ _ _ _ _ _ y G _ S K D n R i U T N;have B:∀y,G.degree y<=D:=λ y=>by simpa only[jE]using i y
  apply b H Y y G S K D n R B U T N;intro X _ _ _ I Q;refine a H Y X I Q G S K D n R B U T N ?_;intro V _ _ c C x;obtain⟨F,d⟩:=g V;refine⟨F,?_⟩;intro L A Z J;obtain⟨M,_,P,h⟩:=d L A Z J;refine⟨M,P,?_⟩;intro t N;obtain⟨j,r,W,k,f,E⟩:=h t N;refine⟨j,r,W,k,f,?_⟩;intro e
  have P (t:w V):t.map e.toEquiv.toEmbedding=t.image e:=by
   ext u;simp only[q1,zS];rfl
  simpa only[P]using E e)
 exact IX.Tt scalar
end OMA.Eh
end
namespace UU
open Set Finset MeasureTheory
open scoped Classical BigOperators ENNReal
lemma Do{c:Prop}{h:kn c}(B:c){Z:Sort*}{t e:Z}:(ite c t e)=t:=jG B
lemma EW{c:Prop}{h:kn c}(B:¬c){Z:Sort*}{t e:Z}:(ite c t e)=e:=bW B
lemma _root_.AffineBasis.U5{Z k V P:Type*}[DivisionRing k][AddCommGroup V][Module k V][AddTorsor V P][FiniteDimensional k V]{s:Set Z}(b:AffineBasis s k P):s.Finite:=b.finite_set
@[simp] lemma _root_.SimpleGraph.XX {V:Type*}(G:SimpleGraph V)(v:V)[Fintype (G.neighborSet v)]:(G.neighborSet v).ncard=G.degree v:=by simp[←Set.fintypeCard_eq_ncard,jE]
namespace Ad.Ab.Aa
section
section
variable{E:Type*}[z4 E][ud O E]
lemma Cp(S:z E)(f:E→ₗ[O]O)(b:O)(a:∀x∈S,f x<=b):zA O S∩{x|f x=b}=zA O (S∩{x|f x=b}):=by
 let T:=zA O (S∩{x|f x=b});let C:={x:E|f x<=b/\(f x=b->x∈T)}
 have V:S⊆C:=by
  intro x B;exact⟨a x B,λ A=>zW O _ ⟨B,A⟩⟩
 have Z:ux O C:=by
  intro x B y P u v X Y W;change f (u•x+v•y)<=b/\(f (u•x+v•y)=b->_);simp only[qb,z6,zl];have Q:u*b+v*b=b:=by rw[←uM,W,qo]
  have R:0<=u*(b-f x):=xG X (vL.mpr B.1);have F:0<=v*(b-f y):=xG Y (vL.mpr P.1);refine⟨?_,?_⟩
  ·nlinarith only[Q,R,F]
  ·intro A;by_cases D:u=0
   ·have M:v=1:=by linarith
    have J:f y=b:=by simpa[D,M]using A
    simpa[D,M]using P.2 J
   by_cases U:v=0
   ·have K:u=1:=by linarith
    have G:f x=b:=by simpa[U,K]using A
    simpa[U,K]using B.2 G
   have L:u*(b-f x)=0:=by nlinarith only[A,Q,R,F]
   have N:v*(b-f y)=0:=by nlinarith only[A,Q,R,F]
   have G:f x=b:=(xu.mp ((bE.mp L).resolve_left D)).symm;have J:f y=b:=(xu.mp ((bE.mp N).resolve_left U)).symm;exact(zc O _) (B.2 G) (P.2 J) X Y W
 apply nI
 ·intro x B;exact(qL V Z B.1).2 B.2
 ·intro x B;refine⟨zn zb B,?_⟩;have A:(S∩{x|f x=b}).EqOn f.toAffineMap (ko O E b):=λ _ P=>P.2;exact kp A (qC _ B)
end
variable{E:Type*}[zH E][zT O E]
def En(K:zD O E)(B:K.faces.Finite)(F:w E):w E:=(B.toFinset.biUnion id).filter (λ u=>u∉F/\ua u F∈K.faces)
@[simp] lemma FH (K:zD O E)(B:K.faces.Finite)(F:w E)(u:E):u∈En K B F↔u∉F/\ua u F∈K.faces:=by simp only[En,zU,qc,xP,id_eq];exact⟨λ h=>h.2,λ h=>⟨⟨ua u F,h.2,q6 _ _⟩,h⟩⟩
end
namespace Af
section
variable{E:Type*}[z4 E][ud O E]
def Ao(s:w E):E:=(s.card:O)⁻¹•∑x∈s,x
lemma Da{s:w E}(B:s.Nonempty):Ao s∈zA O (s:z E):=by
 have h:=s.centerMass_id_mem_convexHull (R:=O) (w:=λ _=>1)
  (λ _ _=>bX) (by simpa using(xL.mpr B.card_pos:(0:O) < s.card))
 simpa[Finset.centerMass,Ao]using h
lemma Sh(f:E→ₗ[O]O)(s:w E):f (Ao s)=(s.card:O)⁻¹*∑x∈s,f x:=by simp[Ao]
lemma Si(f:E→ₗ[O]O){s:w E}(F:s.Nonempty)
  {b:O} (C:∀x∈s,f x<=b):
  f (Ao s)=b↔∀x∈s,f x=b:=by
 have B:(0:O) < s.card:=xL.mpr F.card_pos;rw[Sh];constructor
 ·intro h
  have D:∑x∈s,f x=∑_x∈s,b:=by
   simp only[x6,uH]
   calc
    _=(s.card:O)*((s.card:O)⁻¹*∑x∈s,f x):=by
     rw[←zd,kq (x0 B),qo]
    _=_:=by rw[h]
  exact(rs C).mp D
 ·intro h;rw[zX rfl h];simp[x0 B]
lemma GX{s:w E}(B:s.Nonempty):Ao s=s.centroid O id:=by
 rw[lj,rt _ _ _
  (s.sum_centroidWeights_eq_one_of_nonempty O B)]
 simp only[Finset.centroidWeights_apply,id_eq];exact xi
def As{I:Type*}(a:I->E→ₗ[O]O)(b:I->O):z E:={x | ∀i,a i x<=b i}
lemma P4{I:Type*}[z2 I](a:I->E→ₗ[O]O)(b:I->O){c x:E}(Q:c∈As a b)(L:x∈As a b)(R:∃i,0<a i (x-c)):∃(i:I) (t:O),1<=t/\c+t•(x-c)∈As a b/\a i (c+t•(x-c))=b i/\a i c<b i/\x∈jH O c (c+t•(x-c)):=by
 let S:w I:=Finset.univ.filter (λ i=>0<a i (x-c))
 have T:S.Nonempty:=by
  obtain⟨i,D⟩:=R;exact⟨i,zU.mpr ⟨qE i,D⟩⟩
 obtain⟨i,D,N⟩:=S.exists_min_image (λ i=>(b i-a i c)/a i (x-c)) T;have B:0<a i (x-c):=(zU.mp D).2;let t:=(b i-a i c)/a i (x-c)
 have G:1<=t:=by
  rw[bY B];simp only[qo,qp];linarith[L i]
 have K:t*a i (x-c)=b i-a i c:=by
  exact bZ _ (x0 B)
 have M:c+t•(x-c)∈As a b:=by
  intro j;simp only[qb,z6,zl];by_cases F:0<a j (x-c)
  ·have P:t<=(b j-a j c)/a j (x-c):=N j (zU.mpr ⟨qE j,F⟩)
   have C:=(bY F).mp P;linarith
  ·have C:t*a j (x-c)<=0:=
    nJ (by linarith) (xl F)
   linarith[Q j]
 refine⟨i,t,G,M,?_,?_,?_⟩
 ·simp only[qb,z6,zl];linarith
 ·have:0<a i x-a i c:=by simpa using B
  linarith[L i]
 ·have J:0<t:=b0 zero_lt_one G;refine⟨1-t⁻¹,t⁻¹,?_,nK.mpr J.le,by ring,?_⟩
  ·have:=inv_le_one_of_one_le₀ G;linarith
  ·simp only[kr,uN,inv_mul_cancel₀ (x0 J),qv,b1,qv,b2]
   module
section
variable{V:Type*}[zH V][zT O V]
lemma NA{I:Type*}
  (a:I->V→ₗ[O]O) (b:I->O) (B:q5 (As a b))
  {c v:V} (E:c∈As a b) (M:v≠0):∃i,0<a i v:=by
 by_contra! h;obtain⟨R,D⟩:=B.exists_norm_le;have K:0<=R:=(uC c).trans (D c E)
 have C:0 < ‖v‖:=bG.mpr M;let t:O:=(R+‖c‖+1)/‖v‖;have F:0<t:=ks (by positivity) C
 have J:c+t•v∈As a b:=by
  intro i;simp only[qb,z6,zl];have:=nJ F.le (h i);linarith[E i]
 have L:‖t•v‖<=R+‖c‖:=by
  calc
   ‖t•v‖=‖(c+t•v)-c‖:=by congr 1;abel
   _<=‖c+t•v‖+‖c‖:=norm_sub_le _ _
   _<=R+‖c‖:=vR (D _ J) bA
 rw[u0,Real.norm_eq_abs,b3 F]at L;have G:t*‖v‖=R+‖c‖+1:=bZ _ (x0 C);linarith
lemma NB{I:Type*}[z2 I](a:I->V→ₗ[O]O)(b:I->O)(B:q5 (As a b)){c x:V}(C:c∈As a b)(E:x∈As a b)(D:x≠c):∃(i:I) (t:O),1<=t/\c+t•(x-c)∈As a b/\a i (c+t•(x-c))=b i/\a i c<b i/\x∈jH O c (c+t•(x-c)):=P4 a b C E (NA a b B C (nL.mpr D))
end
lemma Nx{I:Type*}(a:I->E→ₗ[O]O)(b:I->O){c y H:E}(X:y∈As a b)(Y:H∈As a b)(N:∃i,a i y=b i/\a i c<b i)(P:∃i,a i H=b i/\a i c<b i){t u:O}(Q:0<t)(W:0<u)(D:t•(y-c)=u•(H-c)):t=u/\y=H:=by
 obtain⟨i,J,T⟩:=N;obtain⟨j,K,V⟩:=P;have F:=vJ (a i) D;have G:=vJ (a j) D;simp only[z6,qp,zl,J]at F;simp only[z6,qp,zl,K]at G
 have L:t<=u:=by
  have S:=Y i;have C:=zj (b4 S (a i c)) W.le
  nlinarith
 have M:u<=t:=by
  have U:=X j;have C:=zj (b4 U (a j c)) Q.le
  nlinarith
 have h:t=u:=qt L M;refine⟨h,?_⟩;rw[←h]at D
 have B:y-c=H-c:=by
  have R:=vJ ((t⁻¹:O)•·) D;simpa[uN,x0 Q]using R
 exact sub_left_injective B
lemma Gx(f:E→ₗ[O]O){S:z E}{b:O}(B:∀x∈S,f x=b){x:E}(G:x∈ue O S):f x=b:=by
 refine nM G B ?_;intro t u v R C D F
 simp only[nN,nO,qb,z6,qp,C,D,F,vM,uO,u1]
lemma Kg{S:z E}{c x:E}(D:x∈zA O (ua c S))(J:x≠c):∃y∈zA O S,∃t:O,0<t/\t<=1/\x=c+t•(y-c)/\x∈jH O c y:=by
 have L:S.Nonempty:=by
  by_contra h;rw[ru.mp h]at D;have:x=c:=by simpa using D
  exact J this
 rw[convexHull_insert L,convexJoin_singleton_left]at D;obtain⟨y,P,C⟩:=qR.mp D;have B:=C;obtain⟨u,t,Q,M,N,K⟩:=C
 have F:t≠0:=by
  intro F;have G:u=1:=by linarith
  apply J;simpa[F,G]using K.symm
 refine⟨y,P,t,q4 M (Ne.symm F),by linarith,?_,B⟩
 rw[←K,show u=1-t by linarith,b1,qv,b2]
 abel
def Ih{I:Type*}(a:I->E→ₗ[O]O)(b:I->O)(c:E):z E:={y|y∈As a b/\∃i,a i y=b i/\a i c<b i}
lemma Ol{I:Type*}(a:I->E→ₗ[O]O)(b:I->O){c:E}{S T:z E}(P:zA O S⊆Ih a b c)(Q:zA O T⊆Ih a b c)(F:zA O S∩zA O T⊆zA O (S∩T)):zA O (ua c S)∩zA O (ua c T)=zA O (ua c (S∩T)):=by
 apply nI
 ·intro x R;by_cases N:x=c
  ·subst x;exact zW O _ (kt c _)
  obtain⟨y,K,t,U,_,G,C⟩:=Kg R.1 N
  obtain⟨W,M,u,V,_,J,_⟩:=Kg R.2 N
  have B:t•(y-c)=u•(W-c):=by
   exact add_left_cancel (G.symm.trans J)
  have L:=(Nx a b (P K).1 (Q M).1
   (P K).2 (Q M).2 U V B).2
  have D:y∈zA O (S∩T):=F ⟨K,L▸M⟩
  exact(zc O _).segment_subset
   (zW O _ (kt c _))
   (zn (Set.subset_insert c _) D) C
 ·exact x3
   (zn (rv zb))
   (zn (rv q0))
lemma I8{S:z E}{c:E}(D:zk O ((↑):S->E))(F:c∉ue O S):zk O (λ x:(ua c S:z E)=>(x:E)):=by
 let i:(ua c S:z E):=⟨c,kt c S⟩
 let f:{j:(ua c S:z E) // j≠i}->S:=λ j=>
  ⟨j.1.1,by
   rcases j.1.2 with G|M
   ·exact uy (j.2 (z3 G))
   ·exact M⟩
 have J:zN f:=by
  intro j k B;apply z3;apply z3;exact vJ (λ R:S=>(R:E)) B
 have K:zk O (λ j:{j:(ua c S:z E) // j≠i}=>
   (j.1:E)):=D.comp_embedding ⟨f,J⟩
 apply K.affineIndependent_of_notMem_span;intro C;apply F
 apply affineSpan_mono O (s₁:=(λ x:(ua c S:z E)=>(x:E)) '' {j|j≠i})
  (s₂:=S) ?_ C
 rintro x ⟨j,L,rfl⟩;exact(f ⟨j,L⟩).2
section
variable[zR E]
omit [zR E] in
lemma Gj{I:Type*}(a:I->E→ₗ[O]O)(b:I->O):
  ux O (As a b):=by
 intro x F y G r s C D B i;simp only[qb,z6,zl]
 calc
  r*a i x+s*a i y<=r*b i+s*b i:=vR (zj (F i) C)
    (zj (G i) D)
  _=b i:=by rw[←uM,B,qo]
end
def Ay(B:zD O E)(P:z E):zD O E where
 faces:={s|s∈B.faces/\(s:z E)⊆P}
 isRelLowerSet_faces:=by
  intro s C;refine⟨B.nonempty_of_mem_faces C.1,?_⟩;intro t F D;exact⟨B.down_closed C.1 F D,λ _ hx=>C.2 (F hx)⟩
 indep C:=B.indep C.1
 inter_subset_convexHull C D:=B.inter_subset_convexHull C.1 D.1
lemma GH(B:zD O E)(P:z E)(C:B.faces.Finite):(Ay B P).faces.Finite:=C.subset (λ _ Z=>Z.1)
def AR(B:zD O E)(P:z E):Prop:=∀s∈B.faces,zA O (s:z E)∩P=zA O ((s:z E)∩P)
lemma FX(B:zD O E)(P:z E)(h:AR B P):(Ay B P).space=B.space∩P:=by
 ext x;constructor
 ·intro C;obtain⟨s,D,C⟩:=zB.mp C;refine⟨B.convexHull_subset_space D.1 C,?_⟩;have L:(s:z E)∩P=s:=qq.mpr D.2
  have J:x∈zA O (s:z E)∩P:=by
   rw[h s D.1,L];exact C
  exact J.2
 ·rintro⟨C,G⟩;obtain⟨s,D,C⟩:=zB.mp C;let t:=s.filter (·∈P);have M:(t:z E)=(s:z E)∩P:=by ext;simp[t]
  have F:x∈zA O (t:z E):=by
   rw[M,←h s D];exact⟨C,G⟩
  have K:t.Nonempty:=zo.mp (ze.mp ⟨x,F⟩)
  refine zB.mpr
   ⟨t,⟨B.down_closed D (xT _ _) K,?_⟩,F⟩
  intro y N;exact(zU.mp N).2
lemma HM(s:w E)(P Q:z E)
  (C:zA O (s:z E)⊆P) (f:E→ₗ[O]O) (b:O)
  (G:∀x∈P,f x<=b) (D:P∩Q=P∩{x|f x=b}):
  zA O (s:z E)∩Q=zA O ((s:z E)∩Q):=by
 have B (x:E) (Z:x∈P):x∈Q↔f x=b:=by
  constructor
  ·intro J;exact(D.subset ⟨Z,J⟩).2
  ·intro F;exact(D.symm.subset ⟨Z,F⟩).2
 calc
  _=zA O (s:z E)∩{x|f x=b}:=by
   ext x;exact jI (λ Z=>B x (C Z))
  _=zA O ((s:z E)∩{x|f x=b}):=Cp _ f b (λ x Z=>G x (C (zW _ _ Z)))
  _=_:=by
   congr 1;ext x;exact jI (λ Z=>(B x (C (zW _ _ Z))).symm)
section
variable{V:Type*}[zH V][zT O V]
def Ar(Q P:z V):Prop:=∃(f:V→ₗ[O]O) (b:O),(∀x∈P,f x<=b)/\Q=P∩{x|f x=b}
lemma Ar.subset{Q P:z V}(h:Ar Q P):Q⊆P:=by obtain⟨f,b,_,rfl⟩:=h;exact zb
lemma IA(P:z V):Ar P P:=by
 refine⟨0,0,by simp,?_⟩
 simp
lemma HS(s:z V)(f:V→ₗ[O]O)(b:O)
  (C:∀x∈s,f x<=b):∀x∈zA O s,f x<=b:=by
 intro x F;apply qL (s:=s) (t:={y|f y<=b}) C _ F;intro y G R J u v D E B;simp only[qP,qb,z6,zl]at*
 calc
  u*f y+v*f R<=u*b+v*b:=vR (zj G D) (zj J E)
  _=b:=by rw[←uM,B,qo]
lemma Ar.ID{s:w V}{Q R:z V}
  (J:Ar Q (zA O (s:z V)))
  (L:Ar R Q):Ar R (zA O (s:z V)):=by
 obtain⟨f,b,Z,J⟩:=J;obtain⟨g,d,a,L⟩:=L;have K (x:V) (A:x∈s):f x<=b:=Z x (zW O _ A)
 have E (x:V) (A:x∈s) (I:f x=b):g x<=d:=by
  apply a;rw[J];exact⟨zW O _ A,I⟩
 let M:O:=1+∑x∈s,|g x-d|/(b-f x);let k:V→ₗ[O]O:=M•f+g;have N (x:V):k x=M*f x+g x:=by simp[k]
 have B (x:V) (A:x∈s) (I:f x≠b):k x<M*b+d:=by
  have Y:0<b-f x:=bB.mpr (q4 (K x A) I)
  have P:|g x-d|/(b-f x)<=∑y∈s,|g y-d|/(b-f y):=jJ (λ y H=>b5 (b6 (g y-d)) (vL.mpr (K y H))) A
  have D:|g x-d|/(b-f x) < M:=by dsimp[M];linarith
  have c:=(div_lt_iff₀ Y).mp D;rw[N];have U:=b7 (g x-d)
  nlinarith only[c,U]
 have F (x:V) (A:x∈s):k x<=M*b+d:=by
  by_cases I:f x=b
  ·rw[N,I];linarith[E x A I]
  ·exact(B x A I).le
 have C (x:V) (A:x∈s):
   k x=M*b+d↔f x=b/\g x=d:=by
  by_cases I:f x=b
  ·rw[N,I];constructor
   ·intro T;exact⟨rfl,by linarith⟩
   ·rintro⟨_,rfl⟩;rfl
  ·exact iff_of_false (jK (B x A I)) (λ T=>I T.1)
 refine⟨k,M*b+d,HS _ k _ F,?_⟩
 have S:Q=zA O ((s:z V)∩{x|f x=b}):=by
  rw[J,Cp _ f b K]
 calc
  R=zA O ((s:z V)∩{x|f x=b})∩{x|g x=d}:=by rw[L,S]
  _=zA O (((s:z V)∩{x|f x=b})∩{x|g x=d}):=Cp _ g d (λ x A=>E x A.1 A.2)
  _=zA O ((s:z V)∩{x|k x=M*b+d}):=by
   congr 1;ext x;constructor
   ·rintro⟨⟨A,W⟩,X⟩;exact⟨A,(C x A).mpr ⟨W,X⟩⟩
   ·rintro⟨A,G⟩;exact⟨⟨A,((C x A).mp G).1⟩,((C x A).mp G).2⟩
  _=zA O (s:z V)∩{x|k x=M*b+d}:=(Cp _ k _ F).symm
lemma Ar.restrict{Q P S:z V}(h:Ar Q P)(B:S⊆P):Ar (S∩Q) S:=by obtain⟨f,b,D,C⟩:=h;refine⟨f,b,λ x Z=>D x (B Z),?_⟩;ext x;rw[C];exact⟨λ Z=>⟨Z.1,Z.2.2⟩,λ Z=>⟨Z.1,B Z.1,Z.2⟩⟩
lemma Ar.Mc{Q S P:z V}(C:Ar Q P)(D:Ar S P):Ar (Q∩S) P:=by
 obtain⟨f,b,E,C⟩:=C;obtain⟨g,d,F,D⟩:=D;refine⟨f+g,b+d,λ x Z=>vR (E x Z) (F x Z),?_⟩;ext x;simp only[C,D,qU,qP,LinearMap.add_apply];constructor
 ·rintro⟨⟨B,J⟩,_,K⟩;exact⟨B,by rw[J,K]⟩
 ·rintro⟨B,G⟩
  exact⟨⟨B,by linarith[E x B,F x B]⟩,
   B,by linarith[E x B,F x B]⟩
lemma Ar.Fu{s:w V}{Q:z V}(B:Ar Q (zA O (s:z V))):∃t:w V,t⊆s/\Q=zA O (t:z V):=by obtain⟨f,b,D,C⟩:=B;refine⟨s.filter (λ x=>f x=b),xT _ _,?_⟩;rw[C,Cp _ f b (λ x Z=>D x (zW O _ Z))];congr 1;ext x;simp
lemma Q9(s:w V):{Q:z V|Q.Nonempty/\Ar Q (zA O (s:z V))}.Finite:=by
 apply((s.powerset.image (λ t:w V=>zA O (t:z V))).finite_toSet).subset;intro Q B;obtain⟨t,C,rfl⟩:=B.2.Fu
 exact qJ (λ t:w V=>zA O (t:z V))
  (qz.mpr C)
lemma Ar.KI{s:w V}{P Q R S:z V}(F:Ar Q P)(G:Ar R S)(C:Ar (P∩S) P)(J:Q=zA O (s:z V)):Ar (Q∩R) Q:=by
 have B:Ar (Q∩S) Q:=by
  have h:=C.restrict F.subset
  have D:Q∩(P∩S)=Q∩S:=by
   ext x
   exact⟨λ Z=>⟨Z.1,Z.2.2⟩,λ Z=>⟨Z.1,F.subset Z.1,Z.2⟩⟩
  rwa[D]at h
 have E:Ar ((Q∩S)∩R) (Q∩S):=G.restrict q0
 have D:(Q∩S)∩R=Q∩R:=by
  ext x
  exact⟨λ Z=>⟨Z.1.1,Z.2⟩,λ Z=>⟨⟨Z.1,G.subset Z.2⟩,Z.2⟩⟩
 rw[D]at E;rw[J]at B ⊢;exact B.ID (by simpa only[J]using E)
structure Be(P:z V) where
 n:l
 a:vB n->V→ₗ[O]O
 b:vB n->O
 eq_cell:P=As a b
 bounded:q5 P
 center:V
 Dj:center∈P
 center_support:∀(f:V→ₗ[O]O) (d:O),(∀x∈P,f x<=d)->
  f center=d->∀x∈P,f x=d
lemma NM{I J:Type*}(e:I ≃ J)(a:I->V→ₗ[O]O)(b:I->O):As (λ j=>a (e.symm j)) (λ j=>b (e.symm j))=As a b:=by
 ext x;constructor
 ·intro B i;simpa only[xF]using B (e i)
 ·intro B j;exact B (e.symm j)
def Be.Lc{I:Type*}[z2 I]
  (P:z V) (a:I->V→ₗ[O]O) (b:I->O) (E:P=As a b)
  (C:q5 P) (c:V) (D:c∈P)
  (B:∀(f:V→ₗ[O]O) (d:O),(∀x∈P,f x<=d)->
   f c=d->∀x∈P,f x=d):Be P where
 n:=zx I
 a:=λ i=>a ((jL I).symm i)
 b:=λ i=>b ((jL I).symm i)
 eq_cell:=E.trans (NM (jL I) a b).symm
 bounded:=C
 center:=c
 Dj:=D
 center_support:=B
lemma IQ{s:w V}(D:s.Nonempty)(f:V→ₗ[O]O)(d:O)(C:∀x∈zA O (s:z V),f x<=d)(B:f (Ao s)=d):∀x∈zA O (s:z V),f x=d:=by
 have E:=(Si f D (λ x Z=>
  C x (zW O _ Z))).mp B
 intro x Z;exact Gx f E (qC (s:z V) Z)
def Be.Mb{P Q:z V}(p:Be P)(s:w V)(S:P=zA O (s:z V))(M:Ar Q P)(L:Q.Nonempty):Be Q:=by
 refine rx ?_;obtain⟨f,d,N,F⟩:=M;let Z:vB p.n ⊕ Bool->V→ₗ[O]O:=uu p.a (λ j=>if j then -f else f);let b':vB p.n ⊕ Bool->O:=uu p.b (λ j=>if j then -d else d)
 have C:Q=As Z b':=by
  ext x;rw[F];constructor
  ·rintro⟨B,J⟩ i;change f x=d at J;rcases i with i|i
   ·exact(p.eq_cell▸B) i
   ·cases i <;> simp[Z,b',J]
  ·intro B;refine⟨?_,qt (B (lk false)) ?_⟩
   ·rw[p.eq_cell];exact λ i=>B (Sum.inl i)
   ·have R:=B (lk true);simpa[Z,b']using R
 have E:Ar Q (zA O (s:z V)):=S▸⟨f,d,N,F⟩;obtain⟨t,_,G⟩:=E.Fu;have D:t.Nonempty:=zo.mp (ze.mp (G▸L));refine⟨Be.Lc Q Z b' C (p.bounded.subset ?_) (Ao t) ?_ ?_⟩
 ·exact λ x B=>(F.subset B).1
 ·rw[G];exact Da D
 ·intro g c K U x B;rw[G]at K B;exact IQ D g c K U x B
structure IY(F:w (z V)):Prop where
 data:∀P∈F,vF (Be P)
 faces:∀P∈F,∀Q,Ar Q P->Q.Nonempty->Q∈F
 inter:∀P∈F,∀Q∈F,Ar (P∩Q) P
def Go(F:w (z V)):z V:={x | ∃P∈F,x∈P}
structure CB(F:w (z V)) where
 wa:zD O V
 finite:wa.faces.Finite
 space:wa.space=Go F
 trace:∀P∈F,AR wa P
 wd:∀s∈wa.faces,∃P∈F,zA O (s:z V)⊆P
lemma CB.US{F:w (z V)}(B:CB F)(P:z V)(D:∀Q∈F,Ar (Q∩P) Q):AR B.wa P:=by intro s K;obtain⟨Q,E,C⟩:=B.wd s K;obtain⟨f,b,J,G⟩:=D Q E;exact HM s Q P C f b J G
def BD(F:w (z V))(c:z V->V):z (w V):={s | ∃t:w (z V),t.Nonempty/\t⊆F/\(t:z (z V)).Pairwise (λ P Q=>P⊆Q\/Q⊆P)/\s=t.image c}
end
section
open Filter
open scoped Topology
variable{I:Type*}[z2 I]
def CZ(a:I->E→ₗ[O]O)(b:I->O)(x:E):w I:=Finset.univ.filter λ i=>a i x=b i
lemma FE(a:I->E→ₗ[O]O)(b:I->O)(x:E)(i:I):i∈CZ a b x↔a i x=b i:=by simp[CZ]
lemma Hy (a:I->E→ₗ[O]O)(b:I->O){x y:E}(N:x∈As a b)(F:CZ a b x=CZ a b y):∃t:O,0<t/\x+t•(x-y)∈As a b:=by
 have L (i:I):∀ᶠ t:O in 𝓝 0,a i (x+t•(x-y))<=b i:=by
  by_cases h:a i x=b i
  ·have B:a i y=b i:=by
    rw[←FE,←F,FE];exact h
   filter_upwards [] with t
   simp only[qb,z6,qp,zl,h,B,vM,x7,vN,jM]
  ·have D:a i x<b i:=q4 (N i) h;have J:vI (λ t:O=>a i x+t*(a i x-a i y)):=by fun_prop
   have K:∀ᶠ t:O in 𝓝 0,a i x+t*(a i x-a i y) < b i:=
    J.continuousAt.eventually (gt_mem_nhds (by simpa using D))
   filter_upwards [K] with t M;simpa only[qb,z6,qp,zl]using M.le
 have G:∀ᶠ t:O in 𝓝 0,∀i,a i (x+t•(x-y))<=b i:=Filter.eventually_all.mpr L
 obtain⟨Z,P,C⟩:=Metric.mem_nhds_iff.mp G;refine⟨Z/2,by positivity,C ?_⟩
 simp only[Metric.mem_ball,vh,vP];rw[b3 (by positivity:0<Z/2)]
 linarith
lemma G2
  (a:I->E→ₗ[O]O) (b:I->O):
  Set.InjOn (CZ a b) ((As a b).extremePoints O):=by
 intro x C y J F;obtain⟨t,G,K⟩:=Hy a b C.1 F;have D:t+1≠0:=by positivity
 have B:x∈openSegment O y (x+t•(x-y)):=by
  apply mem_openSegment_iff_div.mpr;refine⟨t,1,G,by norm_num,?_⟩
  simp only[kr,b2,uN];rw[show 1/(t+1)*t=t/(t+1) by ring]
  calc
   _=(1/(t+1)+t/(t+1))•x:=by module
   _=x:=by rw[←ku,nP 1 t,div_self D,qv]
 exact(C.2 J.1 K B).symm
lemma QZ (a:I->E→ₗ[O]O)(b:I->O):((As a b).extremePoints O).Finite:=by
 exact Set.Finite.of_injOn (t:=uP) (Set.mapsTo_univ _ _)
  (G2 a b) Set.finite_univ
def CS(a:I->E→ₗ[O]O)(b:I->O):w E:=(QZ a b).toFinset
@[simp] lemma H0 (a:I->E→ₗ[O]O)(b:I->O)(x:E):x∈CS a b↔x∈(As a b).extremePoints O:=xP _
variable[zJ E][ut E][nQ E][nR O E][nS O E]
lemma NL
  (a:I->E→ₗ[O]O) (b:I->O)
  (C:vT (As a b)):
  As a b=zA O (CS a b:z E):=by
 have J:ux O (As a b):=by
  intro x K y L r s F G B i;simp only[qb,z6,zl]
  calc
   r*a i x+s*a i y<=r*b i+s*b i:=vR (zj (K i) F)
     (zj (L i) G)
   _=b i:=by rw[←uM,B,qo]
 have D:(CS a b:z E)=
   (As a b).extremePoints O:=by
  ext x;exact H0 a b x
 have h:=nT C J;rw[←D,((CS a b).finite_toSet.isClosed_convexHull (𝕜:=O)).closure_eq]at h;exact h.symm
end
section
variable{V I J:Type*}[zH V][zT O V][z7 O V][z2 I][z2 J]
omit [z2 I] in
lemma R0(a:I->V→ₗ[O]O)(b:I->O):kv (As a b):=by
 have B:As a b=⋂ i,{x|a i x<=b i}:=by ext x;simp[As]
 rw[B];exact b8 λ i=>nU (a i).continuous_of_finiteDimensional vS
lemma Fo(a:I->V→ₗ[O]O)(b:I->O)(B:q5 (As a b)):As a b=zA O (CS a b:z V):=NL a b (Metric.isCompact_of_isClosed_isBounded (R0 a b) B)
def Be.Lb(a:I->V→ₗ[O]O)(b:I->O)(D:q5 (As a b))(E:(As a b).Nonempty):Be (As a b):=by
 have C:=Fo a b D
 have B:(CS a b).Nonempty:=zo.mp (ze.mp (C▸E))
 exact Be.Lc _ a b rfl D (Ao (CS a b))
  (C▸Da B) (λ f d Z U x W=>
   IQ B f d (C▸Z) U x (C▸W))
def Bs(a:J->V→ₗ[O]O)(s:J->Bool)(j:J):V→ₗ[O]O:=if s j then a j else -a j
def BJ(b:J->O)(s:J->Bool)(j:J):O:=if s j then b j else -b j
def AH(P:z V)(a:J->V→ₗ[O]O)(b:J->O)(s:J->Bool):z V:=P∩As (Bs a s) (BJ b s)
lemma Hr{P:z V}(p:Be P)(a:J->V→ₗ[O]O)(b:J->O)(s:J->Bool)(E:(AH P a b s).Nonempty):vF (Be (AH P a b s))/\∃v:w V,AH P a b s=zA O (v:z V):=by
 let Z:vB p.n ⊕ J->V→ₗ[O]O:=uu p.a (Bs a s);let b':vB p.n ⊕ J->O:=uu p.b (BJ b s)
 have B:AH P a b s=As Z b':=by
  ext x;constructor
  ·rintro⟨C,F⟩ i;cases i with
   | inl i=>exact(p.eq_cell▸C) i
   | inr j=>exact F j
  ·intro C
   exact⟨p.eq_cell.symm▸(show x∈As p.a p.b from λ i=>C (Sum.inl i)),λ j=>C (lk j)⟩
 have D:q5 (As Z b'):=B▸p.bounded.subset zb
 exact⟨⟨B▸Be.Lb Z b' D (B▸E)⟩,CS Z b',B.trans (Fo Z b' D)⟩
omit [z7 O V] in
lemma JW(P:z V)(a:J->V→ₗ[O]O)(b:J->O)(s t:J->Bool):Ar (AH P a b s∩AH P a b t) (AH P a b s):=by
 let T:w J:=Finset.univ.filter λ j=>s j≠t j;let f:V→ₗ[O]O:=∑j∈T,Bs a s j;let d:O:=∑j∈T,BJ b s j
 have F {x:V} (Z:x∈AH P a b s):f x<=d:=by
  simp only[f,ry];exact qQ λ j _=>Z.2 j
 have U {x:V} (Z:x∈AH P a b s):
   f x=d↔∀j∈T,Bs a s j x=BJ b s j:=by
  simp only[f,d,ry];exact rs (λ j _=>Z.2 j)
 refine⟨f,d,λ _ Z=>F Z,?_⟩;ext x;constructor
 ·rintro⟨B,E⟩;refine⟨B,(U B).mpr ?_⟩;intro j K;have C:s j≠t j:=(zU.mp K).2;have L:=B.2 j;have M:=E.2 j
  cases Zc:s j <;> cases ZH:t j <;>
   simp only[Zc,ZH,Bs,BJ,Bool.false_eq_true,↓u2,xX,ne_eq,nV]at C L M ⊢ <;> linarith
 ·rintro⟨B,G⟩;refine⟨B,B.1,?_⟩;intro j;by_cases C:s j=t j
  ·simpa only[Bs,BJ,←C]using B.2 j
  ·have D:=(U B).mp G j (zU.mpr ⟨qE j,C⟩)
   cases Zc:s j <;> cases ZH:t j <;>
    simp only[Zc,ZH,Bs,BJ,Bool.false_eq_true,↓u2,xX,nV]at C D ⊢ <;> linarith
omit [z2 J] [z7 O V] in
lemma O1(P:z V)(a:J->V→ₗ[O]O)(b:J->O):P=⋃ s:J->Bool,AH P a b s:=by
 ext x;constructor
 ·intro B;apply z0.mpr;refine⟨λ j=>decide (a j x<=b j),B,?_⟩;intro j;by_cases h:a j x<=b j
  ·simp[Bs,BJ,h]
  ·simp only[Bs,BJ,h,decide_false,Bool.false_eq_true,↓u2,xX]
   linarith
 ·intro B;obtain⟨s,C⟩:=z0.mp B;exact C.1
end
section
variable{V J:Type*}[zH V][zT O V][z7 O V][z2 J]
omit [z7 O V] in
lemma Ar.Gs{P Q S:z V}(h:Ar (P∩Q) P)(B:S⊆P):Ar (S∩Q) S:=by
 have C:=h.restrict B
 convert C using 1;ext x;exact⟨λ Z=>⟨Z.1,B Z.1,Z.2⟩,λ Z=>⟨Z.1,Z.2.2⟩⟩
omit [z7 O V] in
lemma JV{P Q:z V}(B:Ar (P∩Q) P)(a:J->V→ₗ[O]O)(b:J->O)(s t:J->Bool):Ar (AH P a b s∩AH Q a b t) (AH P a b s):=by
 have C:=B.Gs (show AH P a b s⊆P from zb);have D:=JW P a b s t;have E:=C.Mc D
 convert E using 1;ext x;simp only[AH,qU];tauto
def AJ(A:w (z V))(a:J->V→ₗ[O]O)(b:J->O):w (z V):=by
 exact((A ×ˢ zE).image (λ ps:z V×(J->Bool)=>AH ps.1 a b ps.2)).filter
  Set.Nonempty
omit [z7 O V] in
lemma A8(A:w (z V))(a:J->V→ₗ[O]O)(b:J->O)(Q:z V):Q∈AJ A a b↔ ∃P∈A,∃s:J->Bool,Q=AH P a b s/\Q.Nonempty:=by
 simp only[AJ,zU,zS,v7,qE,nW,Prod.exists]
 constructor
 ·rintro⟨⟨P,s,C,D⟩,B⟩;exact⟨P,C,s,D.symm,B⟩
 ·rintro⟨P,C,s,D,B⟩;exact⟨⟨P,s,C,D.symm⟩,B⟩
end
section
variable{V:Type*}[zH V][zT O V][z7 O V]
omit [z7 O V] in
lemma C0(f:V→ᵃ[O] O)(x:V):f x=f.linear x+f 0:=by exact uk f.decomp x
lemma Vu(s:w V)(Y:s.Nonempty)(e:zk O ((↑):s->V)):vF (Be (zA O (s:z V))):=by
 obtain⟨t,U,K,L⟩:=nX e
 let B:AffineBasis t O V:=⟨uo,K,by simpa using L⟩
 let:vE t:=B.finite;let:z2 t:=xn t;let v:w V:=(B.U5).toFinset;have P:(v:z V)=t:=Set.Finite.coe_toFinset _;have G:zr B=t:=Subtype.range_coe;let a:t->V→ₗ[O]O:=λ i=>-(B.coord i).linear;let b:t->O:=λ i=>B.coord i 0
 have R:zA O (v:z V)=As a b:=by
  have N:zA O (v:z V)=zA O (zr B):=vJ (zA O) (P.trans G.symm)
  rw[N,B.convexHull_eq_nonneg_coord];ext x;constructor
  ·intro F i;have Q:=C0 (B.coord i) x;have d:=F i;change -(B.coord i).linear x<=B.coord i 0;linarith
  ·intro F i;have Q:=C0 (B.coord i) x;have d:-(B.coord i).linear x<=B.coord i 0:=F i;linarith
 have E:(As a b).Nonempty:=by
  apply R▸((ze).mpr ?_);obtain⟨x,F⟩:=Y;exact⟨x,by rw[P];exact U F⟩
 have D:q5 (As a b):=by
  rw[←R];exact(v.finite_toSet.isCompact_convexHull O).isBounded
 let p:Be (zA O (v:z V)):=R▸Be.Lb a b D E
 let S:w t:=Finset.univ.filter λ i=>(i:V)∈s;let f:V→ᵃ[O] O:=∑i∈S,B.coord i
 have C (i:t):f (B i)=if (i:V)∈s then 1 else 0:=by
  have Z (T:w t):(∑j∈T,B.coord j) (B i)=
    ∑j∈T,B.coord j (B i):=by
   induction T using kw with
   | empty=>simp
   | @insert j T A I=>simp[vX A,I]
  rw[Z];simp only[B.coord_apply];simp[S]
 have W:∀x∈(v:z V),f.linear x<=1-f 0:=by
  intro x F;have M:x∈t:=P▸F;have J:=C ⟨x,M⟩;have Q:=C0 f x;change f x=if x∈s then 1 else 0 at J
  split_ifs at J <;> linarith
 have N:(v:z V)∩{x|f.linear x=1-f 0}=(s:z V):=by
  ext x;constructor
  ·rintro⟨F,N⟩;have M:x∈t:=P▸F;have J:=C ⟨x,M⟩;have Q:=C0 f x;change f x=if x∈s then 1 else 0 at J;by_contra X;change x∉s at X;rw[EW X]at J;change f.linear x=1-f 0 at N;linarith
  ·intro F;have M:=U F;refine⟨by rw[P];exact M,?_⟩
   have J:=C ⟨x,M⟩;have Q:=C0 f x;change f x=if x∈s then 1 else 0 at J;change x∈s at F;rw[Do F]at J;change f.linear x=1-f 0;linarith
 have c:Ar (zA O (s:z V))
   (zA O (v:z V)):=by
  refine⟨f.linear,1-f 0,HS _ _ _ W,?_⟩;rw[Cp _ f.linear (1-f 0) W,N]
 exact⟨p.Mb v rfl c (ze.mpr (zo.mpr Y))⟩
omit [z7 O V] in
lemma Vt(s t:w V)(G:zk O ((↑):s->V)):∃f:V→ᵃ[O] O,∀x∈s,f x=if x∈t then 1 else 0:=by
 obtain⟨u,E,C,D⟩:=nX G;let B:AffineBasis u O V:=⟨uo,C,by simpa using D⟩
 let T:w u:=t.preimage uo Subtype.val_injective.injOn;refine⟨∑i∈T,B.coord i,?_⟩;intro x J;let i:u:=⟨x,E J⟩
 have F (R:w u):(∑j∈R,B.coord j) (B i)=
   ∑j∈R,B.coord j (B i):=by
  induction R using kw with
  | empty=>simp
  | @insert j R Z U=>simp[vX Z,U]
 change(∑j∈T,B.coord j) (B i)=_;rw[F];simp[T,B.coord_apply,i]
omit [z7 O V] in
lemma Iw(s t:w V)(L:zk O ((↑):s->V))(J:t⊆s):Ar (zA O (t:z V)) (zA O (s:z V)):=by
 obtain⟨f,D⟩:=Vt s t L
 have F:∀x∈(s:z V),f.linear x<=1-f 0:=by
  intro x B;have C:=D x B;have G:=C0 f x
  split_ifs at C <;> linarith
 refine⟨f.linear,1-f 0,HS _ _ _ F,?_⟩;rw[Cp _ f.linear (1-f 0) F];congr 1;ext x;constructor
 ·intro B;refine⟨J B,?_⟩;have C:=D x (J B);have G:=C0 f x;change x∈t at B;rw[Do B]at C;change f.linear x=1-f 0;linarith
 ·rintro⟨B,K⟩;have C:=D x B;have G:=C0 f x;change f.linear x=1-f 0 at K;by_contra E;change x∉t at E;rw[EW E]at C;linarith
end
section
variable{V W:Type*}[zH V][zT O V][zH W][zT O W]
def DE(P:z V):w V:=if h:(P.extremePoints O).Finite then h.toFinset else ∅
def Au(P:z V):V:=Ao (DE P)
lemma Fp{P:z V}(B:(P.extremePoints O).Finite):(DE P:z V)=P.extremePoints O:=by simp[DE,B]
lemma HD(s:w V):((zA O (s:z V)).extremePoints O).Finite:=s.finite_toSet.subset extremePoints_convexHull_subset
lemma ET(s:w V):zA O (s:z V)=zA O (DE (zA O (s:z V)):z V):=by
 have B:=HD s;rw[Fp B]
 have C:=nT (s.finite_toSet.isCompact_convexHull O)
  (zc O (s:z V))
 rw[(B.isClosed_convexHull O).closure_eq]at C;exact C.symm
lemma DX{s:w V}(D:s.Nonempty):Au (zA O (s:z V))∈zA O (s:z V):=by
 have B:(DE (zA O (s:z V))).Nonempty:=by
  apply zo.mp
  have C:(zA O (s:z V)).Nonempty:=ze.mpr (zo.mpr D)
  exact ze.mp ((ET s)▸C)
 exact(ET s).symm.subset (Da B)
lemma Hc{s:w V}(F:s.Nonempty)(f:V→ₗ[O]O)(d:O)(D:∀x∈zA O (s:z V),f x<=d)(C:f (Au (zA O (s:z V)))=d):∀x∈zA O (s:z V),f x=d:=by
 have B:(DE (zA O (s:z V))).Nonempty:=by
  apply zo.mp
  have E:(zA O (s:z V)).Nonempty:=ze.mpr (zo.mpr F)
  exact ze.mp ((ET s)▸E)
 intro x G
 exact IQ B f d ((ET s)▸D)
  C x ((ET s)▸G)
section
variable[z7 O V]
def Be.NC{P:z V}(p:Be P):Be P:=by
 let v:=CS p.a p.b
 have B:P=zA O (v:z V):=p.eq_cell.trans
  (Fo p.a p.b (p.eq_cell▸p.bounded))
 have C:v.Nonempty:=zo.mp
  (ze.mp (B▸(show P.Nonempty from⟨p.center,p.Dj⟩)))
 exact{p with
  center:=Au P
  Dj:=by rw[B];exact DX C
  center_support:=by rw[B];exact λ f d Z B=>Hc C f d Z B}
omit [z7 O V] [zH V] [zT O V] in
lemma NQ(F:w (z V))(c:z V->V)(P:z V)(G:∀Q∈F,c Q∈P↔Q⊆P)(s:w V):s∈BD F c/\(s:z V)⊆P↔ s∈BD (F.filter λ Q=>Q⊆P) c:=by
 constructor
 ·rintro⟨⟨t,D,B,E,rfl⟩,K⟩;refine⟨t,D,?_,E,rfl⟩;intro Q C
  exact zU.mpr ⟨B C,(G Q (B C)).mp (K (qJ c C))⟩
 ·rintro⟨t,D,B,E,rfl⟩;refine⟨⟨t,D,B.trans (xT _ _),E,rfl⟩,?_⟩;intro x L;obtain⟨Q,C,rfl⟩:=zS.mp L;have J:=zU.mp (B C);exact(G Q J.1).mpr J.2
end
def Fn(P:z V):w (z V):=if h:{Q:z V|Q.Nonempty/\Ar Q P}.Finite then h.toFinset else ∅
def A3(A:w (z V)):w (z V):=A.biUnion Fn
lemma FF{P Q:z V}(B:∃s:w V,P=zA O (s:z V)):Q∈Fn P↔Q.Nonempty/\Ar Q P:=by obtain⟨s,rfl⟩:=B;simp[Fn,Q9 s]
lemma Dq(A:w (z V))(D:∀P∈A,∃s:w V,P=zA O (s:z V))(Q:z V):Q∈A3 A↔∃P∈A,Q.Nonempty/\Ar Q P:=by
 simp only[A3,qc];constructor
 ·rintro⟨P,B,C⟩;exact⟨P,B,(FF (D P B)).mp C⟩
 ·rintro⟨P,B,C⟩;exact⟨P,B,(FF (D P B)).mpr C⟩
lemma Ar.G6{P Q:z V}(h:Ar Q P)(e:V ≃ᵃ[O] W):Ar (e '' Q) (e '' P):=by
 obtain⟨f,d,E,D⟩:=h;let Z:W→ᵃ[O] O:=f.toAffineMap.comp e.symm.toAffineMap
 have C (x:V):Z.linear (e x)=f x-Z 0:=by
  have:=C0 Z (e x);have B:Z (e x)=f x:=by simp[Z]
  rw[B]at this;linarith
 refine⟨Z.linear,d-Z 0,?_,?_⟩
 ·rintro y ⟨x,F,rfl⟩;rw[C];exact b4 (E x F) _
 ·ext y;obtain⟨x,rfl⟩:=e.surjective y;simp only[e.injective.mem_set_image,qU,qP,C];rw[D];simp only[qU,qP,sub_left_inj]
lemma Qp(A:w (z V))(M:∀P∈A,vF (Be P))(G:∀P∈A,∃s:w V,P=zA O (s:z V))(N:∀P∈A,∀Q∈A,Ar (P∩Q) P):IY (A3 A):=by
 have D:=Dq A G;refine⟨?_,?_,?_⟩
 ·intro Q E;obtain⟨P,B,J,C⟩:=(D Q).mp E;obtain⟨p⟩:=M P B;obtain⟨s,F⟩:=G P B;exact⟨p.Mb s F C J⟩
 ·intro Q E R K J;obtain⟨P,B,_,C⟩:=(D Q).mp E;obtain⟨s,F⟩:=G P B;apply(D R).mpr;refine⟨P,B,J,?_⟩;rw[F]at C ⊢;exact C.ID K
 ·intro Q E R T;obtain⟨P,B,_,C⟩:=(D Q).mp E;obtain⟨S,U,_,L⟩:=(D R).mp T;obtain⟨s,F⟩:=G P B;obtain⟨t,_,W⟩:=(F▸C).Fu;exact C.KI L (N P B S U) W
end
variable{E F:Type*}[z4 E][ud O E][z4 F][ud O F]
lemma I9(f:E→ᵃ[O] F)(B:zN f){s:w E}(D:zk O ((↑):s->E)):zk O ((↑):s.map ⟨f,B⟩->F):=by
 have h:=D.map' f B
 have C:f∘((↑):s->E)=((↑):s.map ⟨f,B⟩->F)∘(s.equivMap ⟨f,B⟩):=rfl
 rw[C,nY]at h;exact h
def DW(K:zD O E)
  (f:E→ᵃ[O] F) (B:zN f):zD O F where
 faces:=(λ s:w E=>s.map ⟨f,B⟩) '' K.faces
 isRelLowerSet_faces:=by
  intro s R;obtain⟨t,D,rfl⟩:=R;refine⟨(K.nonempty_of_mem_faces D).map,?_⟩;intro u M C;let t':=t.filter (λ x=>f x∈u)
  have N:t'.map ⟨f,B⟩=u:=by
   ext y;simp only[q1,zU,t'];constructor
   ·rintro⟨x,⟨_,C⟩,rfl⟩;exact C
   ·intro J;obtain⟨x,G,rfl⟩:=q1.mp (M J);exact⟨x,⟨G,J⟩,rfl⟩
  refine⟨t',K.down_closed D (xT _ _) ?_,N⟩;exact rz.mp (N.symm▸C)
 indep:=by
  rintro s ⟨t,D,rfl⟩;exact I9 f B (K.indep D)
 inter_subset_convexHull:=by
  rintro s t ⟨u,C,rfl⟩ ⟨v,S,rfl⟩ x G
  have L (a:w E):
    zA O (a.map ⟨f,B⟩:z F)=f '' zA O (a:z E):=by
   rw[xJ];exact(f.image_convexHull (a:z E)).symm
  rw[L,L,←jN B]at G;obtain⟨y,J,rfl⟩:=G;have Q:=K.inter_subset_convexHull C S J
  have P:((u.map ⟨f,B⟩∩v.map ⟨f,B⟩:w F):z F)=
    ((u∩v).map ⟨f,B⟩:z F):=by rw[rA]
  rw[←qy,P,L];exact⟨y,by simpa only[qy]using Q,rfl⟩
lemma I7(K:zD O E)(f:E→ᵃ[O] F)(C:zN f)(B:K.faces.Finite):(DW K f C).faces.Finite:=B.image _
lemma MS(K:zD O E)(f:E→ᵃ[O] F)(G:zN f):(DW K f G).space=f '' K.space:=by
 ext y;simp only[zB,DW,rB];constructor
 ·rintro⟨s,⟨t,C,rfl⟩,B⟩;rw[xJ]at B;change y∈zA O (f '' (t:z E)) at B;rw[←f.image_convexHull]at B;obtain⟨x,D,rfl⟩:=B;exact⟨x,⟨t,C,D⟩,rfl⟩
 ·rintro⟨x,⟨t,C,D⟩,rfl⟩;refine⟨t.map ⟨f,G⟩,⟨t,C,rfl⟩,?_⟩;rw[xJ];change f x∈zA O (f '' (t:z E));rw[←f.image_convexHull];exact⟨x,D,rfl⟩
lemma Jb(f:E→ᵃ[O] F)(M:zN f)(P:z E):f '' P.extremePoints O=(f '' P).extremePoints O:=by
 ext y;constructor
 ·rintro⟨x,G,rfl⟩;obtain⟨N,J⟩:=bH.mp G;apply bH.mpr;refine⟨⟨x,N,rfl⟩,?_⟩;rintro _ ⟨a,C,rfl⟩ _ ⟨b,D,rfl⟩ B;rw[←nZ O f a b,M.mem_set_image]at B;exact vJ f (J a C b D B)
 ·intro Q;obtain⟨K,L⟩:=bH.mp Q;obtain⟨x,G,rfl⟩:=K;refine⟨x,bH.mpr ⟨G,?_⟩,rfl⟩;intro a C b D B;apply M;apply L _ ⟨a,C,rfl⟩ _ ⟨b,D,rfl⟩;rw[←nZ O f a b];exact⟨x,B,rfl⟩
def G4(K:zD O F)
  (f:E→ᵃ[O] F) (B:zN f):zD O E where
 faces:=(λ s:w E=>s.map ⟨f,B⟩) ⁻¹' K.faces
 isRelLowerSet_faces:=by
  intro s C;refine⟨rz.mp (K.nonempty_of_mem_faces C),?_⟩;intro t N G;exact K.down_closed C (Finset.map_subset_map.mpr N) G.map
 indep:=by
  intro s C;apply AffineIndependent.of_comp f;have h:=(nY (s.equivMap ⟨f,B⟩)).mpr (K.indep C);exact h
 inter_subset_convexHull:=by
  intro s t C G x L
  have D (a:w E):
    zA O (a.map ⟨f,B⟩:z F)=f '' zA O (a:z E):=by
   rw[xJ];exact(f.image_convexHull (a:z E)).symm
  have M:f x∈zA O (s.map ⟨f,B⟩:z F)∩
    zA O (t.map ⟨f,B⟩:z F):=by
   rw[D,D];exact⟨⟨x,L.1,rfl⟩,⟨x,L.2,rfl⟩⟩
  have J:=K.inter_subset_convexHull C G M;rw[←qy,←rA,D,B.mem_set_image]at J;simpa only[qy]using J
lemma MU(K:zD O F)(f:E→ᵃ[O] F)(B:zN f)(C:K.faces.Finite):(G4 K f B).faces.Finite:=by exact C.preimage (rC ⟨f,B⟩).injOn
lemma MT(K:zD O F)(f:E→ᵃ[O] F)(B:zN f)(G:∀s∈K.faces,(s:z F)⊆zr f):DW (G4 K f B) f B=K:=by
 apply Geometry.SimplicialComplex.ext;ext s;constructor
 ·rintro⟨t,C,rfl⟩;exact C
 ·intro J;let t:=s.preimage f B.injOn
  have C:t.map ⟨f,B⟩=s:=by
   ext y;simp only[q1,t,lq];constructor
   ·rintro⟨x,L,rfl⟩;exact L
   ·intro D;obtain⟨x,rfl⟩:=G s J D;exact⟨x,D,rfl⟩
  exact⟨t,show t.map ⟨f,B⟩∈K.faces by rwa[C],C⟩
end
namespace Ff
variable{V I:Type*}[zH V][zT O V][z2 I](a:I->V→ₗ[O]O)(b:I->O)
def face(A:w I):z V:={x∈As a b | ∀i∈A,a i x=b i}
lemma Dj[z7 O V](G:q5 (As a b))(A:w I)(D:(face a b A).Nonempty):Au (face a b A)∈face a b A:=by
 let f:I ⊕ A->V→ₗ[O]O:=uu a (λ i=>-a i.1);let d:I ⊕ A->O:=uu b (λ i=>-b i.1)
 have E:face a b A=As f d:=by
  ext x;constructor
  ·rintro⟨B,F⟩ (i|i)
   ·exact B i
   ·change -(a i.1 x)<=-b i.1;rw[F i.1 i.2]
  ·intro B
   exact⟨λ i=>B (.inl i),λ i Z=>qt (B (.inl i))
    (b9.mp (B (.inr ⟨i,Z⟩)))⟩
 have C:q5 (As f d):=E▸G.subset (show face a b A⊆As a b from λ _ h=>h.1);rw[E,Fo f d C]at D ⊢;exact DX (zo.mp (ze.mp D))
lemma cover[z7 O V](F:q5 (As a b))(A:w I){x:V}(D:x∈face a b A):∃T:w (w I),A∈T/\(∀B∈T,A⊆B/\(face a b B).Nonempty)/\jO (·⊆·) (T:z (w I))/\zk O ((↑):((λ B=>Au (face a b B)) '' (T:z (w I)))->V)/\x∈zA O ((λ B=>Au (face a b B)) '' (T:z (w I))):=by
 let c:=Au (face a b A);have J:c∈face a b A:=Dj a b F A ⟨x,D⟩
 by_cases h:x=c
 ·refine⟨{A},by simp,?_,?_,?_,?_⟩
  ·simpa using And.intro (uQ A) (show(face a b A).Nonempty from⟨x,D⟩)
  ·simp
  ·have:Subsingleton ((λ B=>Au (face a b B)) '' (({A}:w (w I)):z (w I))):=by
    rw[Finset.coe_singleton,Set.image_singleton]
    infer_instance
   exact n0 _ _
  ·simpa[c]using h
 obtain⟨i,t,_,R,P,K,Q⟩:=NB a b F J.1 D.1 h;have S:i∉A:=λ U=>K.ne (J.2 i U)
 have L:c+t•(x-c)∈face a b (ua i A):=by
  refine⟨R,?_⟩;intro j G;rcases xf.mp G with rfl|G
  ·exact P
  ·simp[qb,z6,qp,J.2 j G,D.2 j G]
 obtain⟨T,_,E,M,C,hull⟩:=cover F (ua i A) L;have sub (B) (Z:B∈T):A⊆B:=(ll _ _).trans (E B Z).1;refine⟨ua A T,q6 ..,?_,?_,?_,?_⟩
 ·intro B Z;rcases xf.mp Z with rfl|Z
  ·exact⟨Finset.Subset.rfl,x,D⟩
  ·exact⟨sub B Z,(E B Z).2⟩
 ·rw[v4];exact M.insert λ B Z _=>Or.inl (sub B Z)
 ·rw[v4,rD];apply I8 C;intro N;apply K.ne;apply Gx (a i) _ N;rintro _ ⟨B,Z,rfl⟩;exact(Dj a b F B (E B Z).2).2 i ((E B Z).1 (q6 ..))
 ·apply(zc O _).segment_subset _ _ Q
  ·exact zW _ _ ⟨A,q6 ..,rfl⟩
  ·exact zn (vb (by exact_mod_cast ll A T)) hull
termination_by zx I-A.card
decreasing_by
 rw[xj S];have hh:=Finset.card_le_univ (ua i A);rw[xj S]at hh;omega
lemma Vc{J:Type*}[z2 J][z7 O V](Y:q5 (As a b))(g:J->V→ₗ[O]O)(d:J->O)(σ:J->Bool){x:V}(r:x∈AH (As a b) g d σ):let f:=uu a (Bs g σ)
  let e:=uu b (BJ d σ)
  ∃U:w (z V),(∀P∈U,P.Nonempty/\∃B,P=face f e B)/\jO (·⊆·) (U:z (z V))/\zk O ((↑):(Au '' (U:z (z V)))->V)/\x∈zA O (Au '' (U:z (z V)))/\
   zA O (Au '' (U:z (z V)))⊆AH (As a b) g d σ:=by
 dsimp only;let f:=uu a (Bs g σ)
 let e:=uu b (BJ d σ)
 have L:AH (As a b) g d σ=As f e:=by
  ext y;exact⟨λ⟨h,k⟩=>λ i=>by cases i with|inl i=>exact h i|inr j=>exact k j,λ h=>⟨λ i=>h (.inl i),λ j=>h (.inr j)⟩⟩
 have K:q5 (As f e):=L▸Y.subset zb;have N:x∈face f e ∅:=⟨L▸r,by simp⟩
 obtain⟨T,_,M,S,c,Z⟩:=cover f e K ∅ N;refine⟨T.image (face f e),?_,?_,?_,?_,?_⟩
 ·intro P G;obtain⟨B,E,rfl⟩:=zS.mp G;exact⟨(M B E).2,B,rfl⟩
 ·intro P G Q X R;obtain⟨B,E,rfl⟩:=zS.mp G;obtain⟨C,W,rfl⟩:=zS.mp X
  have mono {D F:w (I ⊕ J)} (h:D⊆F):face f e F⊆face f e D:=λ _ A=>⟨A.1,λ i H=>A.2 i (h H)⟩
  exact(S E W (λ h=>R (vJ _ h))).elim (λ h=>Or.inr (mono h))
   (λ h=>Or.inl (mono h))
 ·have eqv:Au '' ((T.image (face f e):w _):z (z V))=(λ B=>Au (face f e B)) '' (T:z _):=by rw[za,jP]
  rw[eqv];exact c
 ·simpa only[za,jP]using Z
 ·rw[L];apply qL _ (Gj f e);rintro _ ⟨P,G,rfl⟩;obtain⟨B,E,rfl⟩:=zS.mp G;exact(Dj f e K B (M B E).2).1
end Ff
namespace I0
variable{V:Type*}[zH V][zT O V][z7 O V](F:w (z V))(hF:IY F)
include hF in
private lemma FA{P:z V}(B:P∈F):∃u:w V,u.Nonempty/\P=zA O (u:z V):=by
 obtain⟨p⟩:=hF.data P B;have h:=p.eq_cell.trans (Fo p.a p.b (p.eq_cell▸p.bounded));exact⟨_,zo.mp (ze.mp (h▸(show P.Nonempty from⟨_,p.Dj⟩))),h⟩
include hF in
private lemma In{P Q:z V}(G:P∈F)(J:Q∈F){y R:V}(C:y∈P)(D:y∈Q)(B:R∈P)(E:R∉Q):∃(f:V→ₗ[O]O) (d:O),(∀U∈P,f U<=d)/\f y=d/\f R<d:=by obtain⟨f,d,h,e⟩:=hF.inter P G Q J;exact⟨f,d,h,(e.subset ⟨C,D⟩).2,q4 (h R B) (λ Z=>E (e.symm.subset ⟨B,Z⟩).2)⟩
include hF in
private lemma He{P Q:z V}(G:P∈F)(N:Q∈F)(M:¬P⊆Q):Au P∉Q:=by
 obtain⟨u,J,E⟩:=FA F hF G;have L:Au P∈P:=E▸DX J;intro h;obtain⟨R,B,C⟩:=lm.mp M;obtain⟨f,d,D,Z,K⟩:=In F hF G N L h B C;rw[E]at D Z B;exact K.ne (Hc J f d D Z R B)
private abbrev C (S:w (z V)):=Au '' (S:z (z V))
private abbrev H (S:w (z V)):=zA O (C S)
private def Dc (S:w (z V)):=(∀P∈S,P∈F)/\jO (·⊆·) (S:z (z V))
private lemma top{S:w (z V)}(D:Dc F S)(C:S.Nonempty):∃P∈S,∀Q∈S,Q⊆P:=by
 obtain⟨P,h⟩:=S.exists_maximal C;refine⟨P,h.1,λ Q Z=>?_⟩;by_cases B:Q=P
 ·exact B.subset
 ·exact(D.2 Z h.1 B).elim id (h.2 Z)
include hF in
private lemma EV{S:w (z V)}(J:Dc F S){P:z V}(G:P∈F)(C:∀Q∈S,Q⊆P):H S⊆P:=by obtain⟨u,_,E⟩:=FA F hF G;apply qL _ (E▸zc O _);rintro _ ⟨Q,B,rfl⟩;obtain⟨v,K,D⟩:=FA F hF (J.1 Q B);exact C Q B (D▸DX K)
private lemma ES{S:w (z V)}(B:Dc F S)(P:z V):Dc F (S.erase P):=⟨λ Q Z=>B.1 Q (xe Z),λ _ h _ k=>B.2 (xe h) (xe k)⟩
include hF in
private lemma Kc{S:w (z V)}(J:Dc F S){P Q:z V}(X:P∈S)(U:∀R∈S,R⊆P)(G:Q∈F)(W:¬P⊆Q){x:V}(K:x∈H S)(D:x∈Q):x∈H (S.erase P):=by
 have B:=J.1 P X;have E:=EV F hF J B U;obtain⟨u,Z,T⟩:=FA F hF B
 obtain⟨f,d,M,A,L⟩:=In F hF B G (E K) D
  (T▸DX Z) (He F hF B G W)
 have h:=Cp (C S) f d (λ r I=>M r (E (zW O _ I)));apply zn _ (h.subset ⟨K,A⟩);rintro _ ⟨⟨R,Y,rfl⟩,N⟩;refine⟨R,rE.mpr ⟨?_,Y⟩,rfl⟩;rintro rfl;exact L.ne N
private abbrev MI (P:z V):={p:(V→ₗ[O]O)×O // ∀R∈P,p.1 R<=p.2}
include hF in
private lemma Ly{S:w (z V)}(K:Dc F S){P:z V}(Y:P∈S)(W:∀R∈S,R⊆P):H (S.erase P)⊆Ih (λ i:MI P=>i.1.1) (λ i=>i.1.2) (Au P):=by
 intro y L;have D:=ES F K P
 have X:(S.erase P).Nonempty:=by
  by_contra! A;simp[H,C,A]at L
 obtain⟨Q,E,U⟩:=top F D X;have G:=W Q (xe E);have N:¬P⊆Q:=λ h=>(rF E) (Subset.antisymm G h);have B:=EV F hF D (D.1 Q E) U L;have J:=K.1 P Y;obtain⟨v,Z,A⟩:=FA F hF J
 obtain⟨f,d,T,I,M⟩:=In F hF J (D.1 Q E) (G B) B
  (A▸DX Z) (He F hF J (D.1 Q E) N)
 exact⟨λ i=>i.2 _ (G B),⟨⟨(f,d),T⟩,I,M⟩⟩
private lemma Hf{S:w (z V)}{P:z V}(B:P∈S):C S=ua (Au P) (C (S.erase P)):=by unfold C;rw[←rD,←v4,rG B]
private lemma Jt(S:w (z V))(P:z V):C (S.erase P)⊆C S:=vb (λ _ h=>xe h)
include hF in
private lemma Gt(S T:w (z V))(B:Dc F S)(D:Dc F T):H S∩H T⊆zA O (C S∩C T):=by
 by_cases U:S.Nonempty
 ·by_cases W:T.Nonempty
  ·obtain⟨P,G,N⟩:=top F B U;obtain⟨Q,J,M⟩:=top F D W;by_cases R:P⊆Q
   ·by_cases K:Q⊆P
    ·have L:=Subset.antisymm R K;subst Q;have Z:=Gt (S.erase P) (T.erase P) (ES F B P) (ES F D P);have k:=Ol _ _ (Ly F hF B G N) (Ly F hF D J M) Z;unfold H;rw[Hf G,Hf J,←Set.insert_inter_distrib];exact k.subset
    ·have Z:=Gt S (T.erase Q) B (ES F D Q);intro x E;have L:=Kc F hF D J M (B.1 P G) K E.2 (EV F hF B (B.1 P G) N E.1);exact zn (rH _ (Jt T Q)) (Z ⟨E.1,L⟩)
   ·have Z:=Gt (S.erase P) T (ES F B P) D;intro x E;have L:=Kc F hF B G N (D.1 Q J) R E.1 (EV F hF D (D.1 Q J) M E.2);exact zn (Set.inter_subset_inter_left _ (Jt S P)) (Z ⟨L,E.2⟩)
  ·simp[H,C,qS.mp W]
 ·simp[H,C,qS.mp U]
termination_by S.card+T.card
decreasing_by all_goals (have h₁:=ln G;have h₂:=ln J;omega)
include hF in
lemma Vf(S T:w (z V))(D:∀P∈S,P∈F)(E:∀P∈T,P∈F)(B:jO (·⊆·) (S:z (z V)))(C:jO (·⊆·) (T:z (z V))):zA O (Au '' (S:z (z V)))∩zA O (Au '' (T:z (z V)))=zA O ((Au '' (S:z (z V)))∩(Au '' (T:z (z V)))):=Subset.antisymm (Gt F hF S T ⟨D,B⟩ ⟨E,C⟩) (x3 (zn zb) (zn q0))
include hF in
private lemma KD(S:w (z V))(L:Dc F S):zk O ((↑):C S->V):=by
 by_cases T:S.Nonempty
 ·obtain⟨P,M,Z⟩:=top F L T;have B:=ES F L P;have A:=KD (S.erase P) B;rw[Hf M];apply I8 A;intro N;by_cases D:(S.erase P).Nonempty
  ·obtain⟨Q,G,Y⟩:=top F B D;have K:=Z Q (xe G);have E:=He F hF (L.1 P M) (B.1 Q G) (λ h=>(rF G) (Subset.antisymm K h));obtain⟨f,b,h,e⟩:=hF.inter P (L.1 P M) Q (B.1 Q G);have U:=EV F hF B (B.1 Q G) Y;have W:=(rx (hF.data P (L.1 P M))).NC.Dj;apply E;apply(e.symm.subset ⟨W,?_⟩).2;apply Gx f _ N;intro x R;have J:=U (zW O _ R);exact(e.subset ⟨K J,J⟩).2
  ·simp[C,qS.mp D]at N;exact N
 ·have X:C S=∅:=by simp[C,qS.mp T]
  rw[X];exact n0 _ _
termination_by S.card
decreasing_by exact ln M
private lemma QB{I:Type*}[z2 I](a:I->V→ₗ[O]O)(b:I->O)(A:w I):
  Ar (Ff.face a b A) (As a b):=by
 induction A using kw with
 | empty=>simpa[Ff.face]using IA (As a b)
 | @insert i A W Z=>
  have h:Ar (As a b∩{x|a i x=b i}) (As a b):=⟨a i,b i,λ _ U=>U i,rfl⟩
  convert h.Mc Z using 1;ext x;simp[Ff.face]
include hF in
def wa:zD O V where
 faces:=BD F Au
 indep:=by
  rintro s ⟨S,_,C,K,rfl⟩;change zk O ((↑):(↑(S.image Au):z V)->V);rw[za];exact KD F hF S ⟨λ _=>@C _,K⟩
 inter_subset_convexHull:=by
  rintro s t ⟨S,_,L,M,rfl⟩ ⟨T,_,N,P,rfl⟩;simpa only[za]using(Vf F hF S T (λ _=>@L _) (λ _=>@N _) M P).subset
 isRelLowerSet_faces:=by
  rintro s ⟨S,R,C,J,rfl⟩;refine⟨R.image _,?_⟩;intro t W G;let U:=S.filter (λ Q=>Au Q∈t)
  have eq:U.image Au=t:=by
   ext v;constructor
   ·rintro B;obtain⟨Q,D,rfl⟩:=zS.mp B;exact(zU.mp D).2
   ·intro B;obtain⟨Q,D,rfl⟩:=zS.mp (W B);exact zS.mpr ⟨Q,zU.mpr ⟨D,B⟩,rfl⟩
  have E:=xT (λ Q=>Au Q∈t) S;exact⟨U,q3.mp (eq.symm▸G),E.trans C,λ _ hx _ hy=>J (E hx) (E hy),eq.symm⟩
include hF in
lemma UD:∃B:CB F,B.wa.faces=BD F Au:=by
 let K:=wa F hF
 have wd:∀s∈K.faces,∃P∈F,zA O (s:z V)⊆P:=by
  rintro s ⟨S,M,E,J,rfl⟩;have C:Dc F S:=⟨λ _=>@E _,J⟩;obtain⟨P,T,Y⟩:=top F C M;exact⟨P,E T,by simpa only[za]using EV F hF C (E T) Y⟩
 refine⟨⟨K,?_,?_,?_,wd⟩,rfl⟩
 ·apply((F.powerset.image (λ S=>S.image Au)).finite_toSet).subset;rintro s ⟨S,_,C,_,rfl⟩;exact zS.mpr ⟨_,qz.mpr C,rfl⟩
 ·ext x;constructor
  ·intro G;obtain⟨s,C,G⟩:=zB.mp G;obtain⟨P,D,sub⟩:=wd s C;exact⟨P,D,sub G⟩
  ·rintro⟨P,D,G⟩;obtain⟨p⟩:=hF.data P D;let g:Empty->V→ₗ[O]O:=Empty.elim;let d:Empty->O:=Empty.elim;let e:Empty->Bool:=Empty.elim;have U:x∈AH (As p.a p.b) g d e:=⟨p.eq_cell▸G,λ j=>j.elim⟩;obtain⟨S,X,J,_,R,_⟩:=Ff.Vc p.a p.b (p.eq_cell▸p.bounded) g d e U;have M:S.Nonempty:=by by_contra! h;simp[h]at R
   refine zB.mpr ⟨S.image Au,⟨S,M,?_,J,rfl⟩,by simpa only[za]using R⟩
   intro Q L;obtain⟨W,A,eq⟩:=X Q L;apply hF.faces P D Q _ W;rw[eq];have h:=QB (uu p.a (Bs g e)) (uu p.b (BJ d e)) A
   convert h using 1;refine p.eq_cell.trans ?_;ext y;constructor
   ·intro N j;cases j with
    | inl i=>exact N i
    | inr j=>exact j.elim
   ·intro N i;exact N (.inl i)
 ·intro Q L s C;obtain⟨P,D,E⟩:=wd s C;obtain⟨f,b,h,e⟩:=hF.inter P D Q L;exact HM s P Q E f b h e
end I0
section
variable{E:Type*}[z4 E][ud O E]
section
variable{V W:Type*}[zH V][zT O V][zH W][zT O W]
lemma Xe(f:V→ᵃ[O] W)(C:zN f){s:w V}(B:s.Nonempty):Ao (s.map ⟨f,C⟩)=f (Ao s):=by
 rw[GX B,GX B.map,rI];simp only[lj]
 convert (s.map_affineCombination id (s.centroidWeights O)
  (s.sum_centroidWeights_eq_one_of_nonempty O B) f).symm using 1
 rfl
lemma NG(f:V→ᵃ[O] W)(C:zN f)(P:z V)(D:(P.extremePoints O).Finite):DE (f '' P)=(DE P).map ⟨f,C⟩:=by
 have B:((f '' P).extremePoints O).Finite:=(Jb f C P)▸D.image f
 apply jQ;rw[Fp B,xJ,Fp D];exact(Jb f C P).symm
lemma ND(f:V→ᵃ[O] W)(C:zN f)(P:z V)(B:(P.extremePoints O).Finite)(D:(P.extremePoints O).Nonempty):Au (f '' P)=f (Au P):=by unfold Au;rw[NG f C P B];apply Xe f C;apply zo.mp;rwa[Fp B]
lemma Ar.MW{P Q:z V}(h:Ar Q P)(f:V→ᵃ[O] W)(K:zN f):Ar (f '' Q) (f '' P):=by
 obtain⟨a,d,G,F⟩:=h
 obtain⟨g,L⟩:=f.linear.exists_leftInverse_of_injective
  (LinearMap.ker_eq_bot.mpr (f.linear_injective_iff.mpr K))
 let Z:W→ₗ[O]O:=a.comp g
 have D (x:V):Z (f x)=a x+Z (f 0):=by
  have J:=C0 (Z.toAffineMap.comp f) x;have E:=xH L x;change g (f.linear x)=x at E;simpa[Z,E]using J
 refine⟨Z,d+Z (f 0),?_,?_⟩
 ·rintro y ⟨x,C,rfl⟩;rw[D];linarith[G x C]
 ·ext y;constructor
  ·rintro⟨x,C,rfl⟩;rw[F]at C;refine⟨⟨x,C.1,rfl⟩,?_⟩;change Z (f x)=d+Z (f 0);rw[D x];exact vJ (λ R=>R+Z (f 0)) C.2
  ·rintro⟨⟨x,C,rfl⟩,B⟩;refine⟨x,?_,rfl⟩;rw[F];change Z (f x)=d+Z (f 0) at B;rw[D x]at B;exact⟨C,add_right_cancel B⟩
lemma Ar.MX{P Q:z W}(h:Ar Q P)(f:V→ᵃ[O] W):Ar (f ⁻¹' Q) (f ⁻¹' P):=by
 obtain⟨a,d,C,D⟩:=h;let Z:V→ₗ[O]O:=a.comp f.linear
 have B (x:V):a (f x)=Z x+a (f 0):=C0 (a.toAffineMap.comp f) x
 refine⟨Z,d-a (f 0),?_,?_⟩
 ·intro x F;have E:=C (f x) F;rw[B]at E;linarith
 ·ext x;simp only[x4,D,qU,qP];rw[B x];exact jI (λ _=>eq_sub_iff_add_eq.symm)
lemma NK(f:V→ᵃ[O] W)(F:zN f){P:z V}(E:∃s:w V,P=zA O (s:z V)):Fn (f '' P)=(Fn P).image (λ Q=>f '' Q):=by
 have B:∃s:w W,f '' P=zA O (s:z W):=by
  obtain⟨s,rfl⟩:=E;refine⟨s.map ⟨f,F⟩,?_⟩;rw[xJ];exact f.image_convexHull (s:z V)
 ext Q;rw[FF B,zS];constructor
 ·rintro⟨D,C⟩;have G:=C.subset;have L:f '' (f ⁻¹' Q)=Q:=lo (G.trans (Set.image_subset_range f P));refine⟨f ⁻¹' Q,(FF E).mpr ⟨?_,?_⟩,L⟩
  ·obtain⟨y,J⟩:=D;obtain⟨x,_,rfl⟩:=G J;exact⟨x,J⟩
  ·have M:=C.MX f;simpa only[F.preimage_image]using M
 ·rintro⟨R,K,rfl⟩;obtain⟨D,C⟩:=(FF E).mp K;exact⟨D.image _,C.MW f F⟩
lemma AR.G6{K:zD O V}{P:z V}(h:AR K P)(f:V→ᵃ[O] W)(B:zN f):AR (DW K f B) (f '' P):=by
 rintro s ⟨t,C,rfl⟩;rw[xJ]
 change zA O (f '' (t:z V))∩f '' P=zA O ((f '' (t:z V))∩f '' P)
 rw[←f.image_convexHull,←jN B,h t C,f.image_convexHull,jN B]
def CB.I6{A:w (z V)}
  (B:CB A) (f:V→ᵃ[O] W) (E:zN f):CB (A.image λ P=>f '' P) where
 wa:=DW B.wa f E
 finite:=I7 B.wa f E B.finite
 space:=by
  rw[MS,B.space];ext y;constructor
  ·rintro⟨x,⟨P,C,F⟩,rfl⟩;exact⟨f '' P,qJ _ C,x,F,rfl⟩
  ·rintro⟨Q,D,K⟩;obtain⟨P,C,rfl⟩:=zS.mp D;obtain⟨x,F,rfl⟩:=K;exact⟨x,⟨P,C,F⟩,rfl⟩
 trace:=by
  rintro Q D;obtain⟨P,C,rfl⟩:=zS.mp D;exact(B.trace P C).G6 f E
 wd:=by
  rintro s ⟨t,J,rfl⟩;obtain⟨P,C,G⟩:=B.wd t J;refine⟨f '' P,qJ _ C,?_⟩;rw[xJ];change zA O (f '' (t:z V))⊆f '' P;rw[←f.image_convexHull];exact vb G
lemma Kn(f:V→ᵃ[O] W)(D:zN f)(A:w (z V))(B:∀P∈A,∃s:w V,P=zA O (s:z V)):A3 (A.image λ P=>f '' P)=(A3 A).image (λ P=>f '' P):=by unfold A3;rw[Finset.biUnion_image,Finset.image_biUnion];apply Finset.biUnion_congr rfl;intro P C;exact NK f D (B P C)
end
section
variable{V:Type*}[zH V][zT O V][z7 O V]{J:Type*}[z2 J]
lemma RZ(A:w (z V))(N:∀P∈A,vF (Be P))(M:∀P∈A,∃s:w V,P=zA O (s:z V))(S:∀P∈A,∀Q∈A,Ar (P∩Q) P):∃B:CB A,B.wa.faces=BD (A3 A) Au:=by
 have G:=Dq A M
 have D:A⊆A3 A:=by
  intro P E;apply(G P).mpr;obtain⟨p⟩:=N P E;exact⟨P,E,⟨p.center,p.Dj⟩,IA P⟩
 obtain⟨B,T⟩:=I0.UD (A3 A)
  (Qp A N M S)
 let C:CB A:={
  wa:=B.wa
  finite:=B.finite
  space:=by
   rw[B.space];ext x;constructor
   ·rintro⟨Q,J,L⟩;obtain⟨P,E,_,F⟩:=(G Q).mp J;exact⟨P,E,F.subset L⟩
   ·rintro⟨P,E,R⟩;exact⟨P,D E,R⟩
  trace:=λ P E=>B.trace P (D E)
  wd:=by
   intro s U;obtain⟨Q,J,K⟩:=B.wd s U;obtain⟨P,E,_,F⟩:=(G Q).mp J;exact⟨P,E,K.trans F.subset⟩}
 exact⟨C,T⟩
lemma PJ(A:w (z V))(W:∀P∈A,vF (Be P))(X:∀P∈A,∀Q∈A,Ar (P∩Q) P)(a:J->V→ₗ[O]O)(b:J->O):∃B:CB A,B.wa.faces=BD (A3 (AJ A a b)) Au/\∀P∈A,∀s:J->Bool,AR B.wa (AH P a b s):=by
 let C:=AJ A a b
 have L:∀Q∈C,vF (Be Q):=by
  intro Q K;obtain⟨P,E,s,rfl,M⟩:=(A8 A a b Q).mp K;obtain⟨p⟩:=W P E;exact(Hr p a b s M).1
 have D:∀Q∈C,∃v:w V,Q=zA O (v:z V):=by
  intro Q K;obtain⟨P,E,s,rfl,M⟩:=(A8 A a b Q).mp K;obtain⟨p⟩:=W P E;exact(Hr p a b s M).2
 have G:∀Q∈C,∀R∈C,Ar (Q∩R) Q:=by
  intro Q K R e;obtain⟨P,E,s,rfl,_⟩:=(A8 A a b Q).mp K;obtain⟨I,S,t,rfl,_⟩:=(A8 A a b R).mp e;exact JV (X P E I S) a b s t
 obtain⟨B,d⟩:=RZ C L D G
 have Z:Go C=Go A:=by
  ext x;constructor
  ·rintro⟨Q,K,U⟩;obtain⟨P,E,s,rfl,_⟩:=(A8 A a b Q).mp K;exact⟨P,E,U.1⟩
  ·rintro⟨P,E,Y⟩;obtain⟨s,N⟩:=z0.mp ((O1 P a b).subset Y);exact⟨AH P a b s,(A8 A a b _).mpr ⟨P,E,s,rfl,x,N⟩,N⟩
 have c:∀P∈A,AR B.wa P:=by
  intro P E;apply B.US;intro Q K;obtain⟨I,S,s,rfl,_⟩:=(A8 A a b Q).mp K;exact(X I S P E).Gs zb
 have F:∀s∈B.wa.faces,
   ∃P∈A,zA O (s:z V)⊆P:=by
  intro s N;obtain⟨Q,K,T⟩:=B.wd s N;obtain⟨P,E,t,rfl,_⟩:=(A8 A a b Q).mp K;exact⟨P,E,T.trans zb⟩
 refine⟨⟨B.wa,B.finite,B.space.trans Z,c,F⟩,d,?_⟩;intro P E s;by_cases M:(AH P a b s).Nonempty
 ·exact B.trace _ ((A8 A a b _).mpr ⟨P,E,s,rfl,M⟩)
 ·have f:AH P a b s=∅:=ru.mp M;intro t g;simp[f]
end
section
variable{V W:Type*}
lemma NP(A:w (z V))(c:z V->V)(d:z W->W)(f:V->W)(G:zN f)(J:∀P∈A,d (f '' P)=f (c P)):BD (A.image λ P=>f '' P) d=(λ s:w V=>s.map ⟨f,G⟩) '' BD A c:=by
 have F:zN (λ P:z V=>f '' P):=Set.image_injective.mpr G;ext s;constructor
 ·rintro⟨t,R,L,T,rfl⟩;let u:=t.preimage (λ P:z V=>f '' P) F.injOn
  have X:u⊆A:=by
   intro P B;have Y:=L (lq.mp B);obtain⟨Q,C,a⟩:=zS.mp Y;exact F a▸C
  have N:u.image (λ P=>f '' P)=t:=by
   ext Q;simp only[zS,u,lq];constructor
   ·rintro⟨P,B,rfl⟩;exact B
   ·intro C;obtain⟨P,_,rfl⟩:=zS.mp (L C);exact⟨P,C,rfl⟩
  have M:u.Nonempty:=by
   obtain⟨Q,C⟩:=R;rw[←N]at C;obtain⟨P,B,_⟩:=zS.mp C;exact⟨P,B⟩
  have D:(u:z (z V)).Pairwise (λ P Q=>P⊆Q\/Q⊆P):=by
   intro P B Q C S;have E:f '' P≠f '' Q:=λ h=>S (F h);rcases T (lq.mp B) (lq.mp C) E with h|h
   ·exact Or.inl ((rJ G).mp h)
   ·exact Or.inr ((rJ G).mp h)
  refine⟨u.image c,⟨u,M,X,D,rfl⟩,?_⟩;change(u.image c).map ⟨f,G⟩=t.image d;rw[←N,xE,jR,xE];apply rK;intro P B;exact(J P (X B)).symm
 ·rintro⟨s,⟨t,R,L,T,rfl⟩,rfl⟩;refine⟨t.image (λ P=>f '' P),R.image _,Finset.image_subset_image L,?_,?_⟩
  ·intro P B Q C S;obtain⟨I,Z,rfl⟩:=zS.mp B;obtain⟨Q',U,rfl⟩:=zS.mp C;have K:I≠Q':=λ h=>S (h▸rfl);rcases T Z U K with h|h
   ·exact Or.inl (vb h)
   ·exact Or.inr (vb h)
  ·change(t.image c).map ⟨f,G⟩=(t.image λ P=>f '' P).image d;rw[jR,xE,xE];apply rK;intro P B;exact(J P (L B)).symm
end
section
variable{V W:Type*}[zH V][zT O V][zH W][zT O W]{J:Type*}[z2 J]
omit [z2 J] in
lemma Hq(f:V→ₗ[O]W)(P:z V)(a:J->W→ₗ[O]O)(b:J->O)(s:J->Bool):f '' AH P (λ j=>(a j).comp f) b s=AH (f '' P) a b s:=by
 have D (x:V) (j:J):
   Bs (λ j=>(a j).comp f) s j x=Bs a s j (f x):=by
  cases h:s j <;> simp[Bs,h]
 ext y;constructor
 ·rintro⟨x,⟨C,B⟩,rfl⟩;exact⟨⟨x,C,rfl⟩,λ j=>(D x j)▸B j⟩
 ·rintro⟨⟨x,C,rfl⟩,B⟩;exact⟨x,⟨C,λ j=>(D x j).symm▸B j⟩,rfl⟩
lemma JZ(f:V→ₗ[O]W)(A:w (z V))(a:J->W→ₗ[O]O)(b:J->O):AJ (A.image λ P=>f '' P) a b=(AJ A (λ j=>(a j).comp f) b).image (λ P=>f '' P):=by
 ext Q;rw[A8,zS];constructor
 ·rintro⟨P,C,s,rfl,B⟩;obtain⟨R,D,rfl⟩:=zS.mp C;rw[←Hq]at B ⊢
  exact⟨_,(A8 A _ b _).mpr
   ⟨R,D,s,rfl,Set.image_nonempty.mp B⟩,rfl⟩
 ·rintro⟨R,D,rfl⟩;obtain⟨P,C,s,rfl,B⟩:=(A8 A _ b R).mp D;refine⟨f '' P,qJ _ C,s,?_,?_⟩
  ·exact Hq f P a b s
  ·exact B.image _
lemma Jp(F:w (z V))(f:V→ᵃ[O] W)(B:zN f)(D:∀P∈F,∃s:w V,s.Nonempty/\P=zA O (s:z V)):BD (F.image λ P=>f '' P) Au=(λ s:w V=>s.map ⟨f,B⟩) '' BD F Au:=by
 apply NP F Au Au f B;intro P E;obtain⟨s,G,rfl⟩:=D P E;apply ND f B _ (HD s)
 have C:(DE (zA O (s:z V))).Nonempty:=by
  apply zo.mp;apply(ze (𝕜:=O)).mp;rw[←ET];exact ze.mpr (zo.mpr G)
 have:=zo.mpr C;rwa[Fp (HD s)]at this
end
section
variable{V W:Type*}[zH V][zT O V][zH W][zT O W]
lemma HA(A:w (z V))(B:∀P∈A,∃s:w V,P=zA O (s:z V)):∀P∈A3 A,∃s:w V,s.Nonempty/\P=zA O (s:z V):=by intro Q F;obtain⟨P,E,D,C⟩:=(Dq A B Q).mp F;obtain⟨t,rfl⟩:=B P E;obtain⟨s,_,rfl⟩:=C.Fu;exact⟨s,zo.mp (ze.mp D),rfl⟩
variable[z7 O V]{J:Type*}[z2 J]
lemma PR(A:w (z V))(E:∀P∈A,vF (Be P))(L:∀P∈A,∀Q∈A,Ar (P∩Q) P)(f:V→ₗ[O]W)(C:zN f)(a:J->W→ₗ[O]O)(b:J->O):∃B:CB (A.image λ P=>f '' P),B.wa.faces=BD (A3 (AJ (A.image λ P=>f '' P) a b)) Au/\∀P∈A,∀s:J->Bool,AR B.wa (AH (f '' P) a b s):=by
 let Z:J->V→ₗ[O]O:=λ j=>(a j).comp f;obtain⟨B,N,M⟩:=PJ A E L Z b
 have G:∀P∈AJ A Z b,∃s:w V,P=zA O (s:z V):=by
  intro P D;obtain⟨Q,R,s,rfl,K⟩:=(A8 A Z b P).mp D;obtain⟨q⟩:=E Q R;exact(Hr q Z b s K).2
 refine⟨B.I6 f.toAffineMap C,?_,?_⟩
 ·change(λ s:w V=>s.map ⟨f,C⟩) '' B.wa.faces=_;rw[N,JZ]
  change(λ s:w V=>s.map ⟨f.toAffineMap,C⟩) ''
   BD (A3 (AJ A Z b)) Au=BD (A3 ((AJ A Z b).image
    λ P=>f.toAffineMap '' P)) Au
  rw[Kn f.toAffineMap C _ G]
  exact(Jp _ f.toAffineMap C
   (HA _ G)).symm
 ·intro P D s;have F:=(M P D s).G6 f.toAffineMap C;change AR (B.I6 f.toAffineMap C).wa (f '' AH P Z b s) at F;rwa[Hq]at F
end
section
variable{V:Type*}[zH V][zT O V]
lemma PV(K:zD O V)(C:K.faces.Finite):∃U:uI O V,z7 O U/\∀s∈K.faces,(s:z V)⊆zr U.subtype:=by
 let S:w V:=C.toFinset.biUnion id;let U:uI O V:=qk O (S:z V);refine⟨U,FiniteDimensional.span_of_finite O S.finite_toSet,?_⟩;intro s D x E;have B:x∈S:=qc.mpr ⟨s,by simpa using D,E⟩
 exact⟨⟨x,xr B⟩,rfl⟩
end
section
variable{V W:Type*}[zH V][zT O V][zH W][zT O W]
def Bx(K:zD O V)(B:K.faces.Finite):w (z V):=B.toFinset.image λ(s:w V)=>zA O (s:z V)
lemma Ce(K:zD O V)(B:K.faces.Finite)(P:z V):P∈Bx K B↔ ∃s∈K.faces,P=zA O (s:z V):=by simp only[Bx,zS,xP,uz]
lemma N6(K:zD O V)(B:K.faces.Finite)(f:V→ᵃ[O] W)(C:zN f):Bx (DW K f C) (I7 K f C B)=(Bx K B).image (λ P=>f '' P):=by
 apply lr;intro P;rw[Ce,zS];constructor
 ·rintro⟨s,⟨t,D,rfl⟩,rfl⟩;refine⟨zA O (t:z V),(Ce K B _).mpr ⟨t,D,rfl⟩,?_⟩;rw[xJ];exact f.image_convexHull (t:z V)
 ·rintro⟨Q,E,rfl⟩;obtain⟨t,D,rfl⟩:=(Ce K B Q).mp E;refine⟨t.map ⟨f,C⟩,⟨t,D,rfl⟩,?_⟩;rw[xJ];exact f.image_convexHull (t:z V)
lemma JB(K:zD O V)(C:K.faces.Finite):Go (Bx K C)=K.space:=by
 ext x;constructor
 ·rintro⟨P,E,B⟩;obtain⟨s,D,rfl⟩:=(Ce K C P).mp E;exact zB.mpr ⟨s,D,B⟩
 ·intro B;obtain⟨s,D,B⟩:=zB.mp B;exact⟨_,(Ce K C _).mpr ⟨s,D,rfl⟩,B⟩
lemma Ke(K:zD O V)(F:K.faces.Finite){J:Type*}[z2 J](a:J->V→ₗ[O]O)(b:J->O):∃B:CB (Bx K F),B.wa.faces=BD (A3 (AJ (Bx K F) a b)) Au/\∀s∈K.faces,∀e:J->Bool,AR B.wa (AH (zA O (s:z V)) a b e):=by
 obtain⟨U,Y,j⟩:=PV K F;let:z7 O U:=Y;let f:=U.subtype;have G:zN f:=U.subtype_injective;let L:=G4 K f.toAffineMap G;have D:L.faces.Finite:=MU K f.toAffineMap G F
 have W:DW L f.toAffineMap G=K:=MT K f.toAffineMap G j
 have g:(Bx L D).image (λ P=>f '' P)=Bx K F:=by
  have k:=N6 L D f.toAffineMap G;change(Bx L D).image (λ P=>f.toAffineMap '' P)=_;simpa only[W]using k.symm
 have Z:∀P∈Bx L D,vF (Be P):=by
  intro P M;obtain⟨t,S,rfl⟩:=(Ce L D P).mp M;exact Vu t (L.nonempty_of_mem_faces S) (L.indep S)
 have c:∀P∈Bx L D,∀Q∈Bx L D,
   Ar (P∩Q) P:=by
  intro P M Q X;obtain⟨s,R,rfl⟩:=(Ce L D P).mp M;obtain⟨t,S,rfl⟩:=(Ce L D Q).mp X;rw[L.convexHull_inter_convexHull R S,←qy];exact Iw s (s∩t) (L.indep R) q8
 obtain⟨B,h,d⟩:=PR
  (Bx L D) Z c f G a b
 have N:∀P∈(Bx L D).image (λ P=>f '' P),∀e:J->Bool,
   AR B.wa (AH P a b e):=by
  intro P M e;obtain⟨Q,X,rfl⟩:=zS.mp M;exact d Q X e
 have E:∃C:CB ((Bx L D).image (λ P=>f '' P)),C.wa.faces=BD
    (A3 (AJ ((Bx L D).image (λ P=>f '' P)) a b)) Au/\∀P∈(Bx L D).image (λ P=>f '' P),∀e:J->Bool,AR C.wa (AH P a b e):=⟨B,h,N⟩
 rw[g]at E;obtain⟨C,i,T⟩:=E;exact⟨C,i,λ s R e=>T _ ((Ce K F _).mpr ⟨s,R,rfl⟩) e⟩
end
section
variable{V:Type*}[z4 V][ud O V]
def HC(K:zD O V)
  (A:w (w V)) (E:∀s∈A,s∈K.faces):zD O V where
 faces:={s|s.Nonempty/\∃t∈A,s⊆t}
 indep:=by
  rintro s ⟨B,t,C,D⟩;exact K.indep (K.down_closed (E t C) D B)
 isRelLowerSet_faces:=by
  rintro s ⟨B,t,C,D⟩;exact⟨B,λ u hus hu=>⟨hu,t,C,hus.trans D⟩⟩
 inter_subset_convexHull:=by
  rintro s t ⟨B,u,hu,F⟩ ⟨C,v,J,G⟩
  exact K.inter_subset_convexHull (K.down_closed (E u hu) F B)
   (K.down_closed (E v J) G C)
lemma Kv(K:zD O V)(A:w (w V))(C:∀s∈A,s∈K.faces):(HC K A C).faces.Finite:=by apply(A.biUnion rL).finite_toSet.subset;rintro s ⟨_,t,D,B⟩;exact qc.mpr ⟨t,D,qz.mpr B⟩
lemma S8(K:zD O V)(A:w (w V))(B:∀s∈A,s∈K.faces){s:w V}(C:s∈A):s∈(HC K A B).faces:=⟨K.nonempty_of_mem_faces (B s C),s,C,uQ s⟩
end
section
variable{V J:Type*}[zH V][zT O V]
lemma QU(K:zD O V)(D:K.faces.Finite)(E:ux O K.space):∃s:w V,K.space=zA O (s:z V):=by
 let s:w V:=D.toFinset.biUnion id;refine⟨s,uR ?_ ?_⟩
 ·intro x B;obtain⟨t,C,B⟩:=zB.mp B;apply zn (t:=(s:z V)) ?_ B;intro y F;exact qc.mpr ⟨t,by simpa using C,F⟩
 ·apply qL ?_ E;intro x B;obtain⟨t,C,B⟩:=qc.mp B;exact K.subset_space (by simpa using C) B
lemma QV(K:zD O V)(D:K.faces.Finite)(P:z V)(F:ux O P)(E:P⊆K.space)(C:AR K P):∃s:w V,P=zA O (s:z V):=by
 have B:(Ay K P).space=P:=by
  rw[FX K P C];exact kx.mpr E
 obtain⟨s,G⟩:=QU (Ay K P)
  (GH K P D) (B.symm▸F)
 exact⟨s,B.symm.trans G⟩
lemma JY(K:zD O V)(C:K.faces.Finite){I:Type*}[z2 I](a:I->V→ₗ[O]O)(b:I->O):∀P∈AJ (Bx K C) a b,∃s:w V,P=zA O (s:z V):=by
 obtain⟨B,_,E⟩:=Ke K C a b;intro P F;obtain⟨Q,G,e,rfl,_⟩:=(A8 _ _ _ _).mp F;obtain⟨t,D,rfl⟩:=(Ce K C Q).mp G
 apply QV B.wa B.finite _
  ((zc O _).inter (Gj _ _)) ?_ (E t D e)
 rw[B.space,JB];exact zb.trans (K.convexHull_subset_space D)
lemma NE{P Q:z V}(L:Q.Nonempty)(M:∃s:w V,Q=zA O (s:z V))(G:Ar (Q∩P) Q):Au Q∈P↔Q⊆P:=by
 obtain⟨s,rfl⟩:=M;have E:s.Nonempty:=zo.mp (ze.mp L);have C:=DX E;constructor
 ·intro J;obtain⟨f,b,K,D⟩:=G
  have B:f (Au (zA O (s:z V)))=b:=(D.subset ⟨C,J⟩).2
  intro x F;exact(D.symm.subset ⟨F,Hc E f b K B x F⟩).2
 ·exact λ h=>h C
lemma Vw(K:zD O V)(B:K.faces.Finite){P Q:z V}(D:P∈Bx K B)(E:Q∈Bx K B):Ar (P∩Q) P:=by obtain⟨s,C,rfl⟩:=(Ce _ _ _).mp D;obtain⟨t,F,rfl⟩:=(Ce _ _ _).mp E;rw[K.convexHull_inter_convexHull C F,←qy];exact Iw s (s∩t) (K.indep C) q8
lemma J0{I:Type*}[z2 I]{A B:w (z V)}(C:A⊆B)(a:I->V→ₗ[O]O)(b:I->O):AJ A a b⊆AJ B a b:=by intro P D;obtain⟨Q,E,e,F,G⟩:=(A8 _ _ _ _).mp D;exact(A8 _ _ _ _).mpr ⟨Q,C E,e,F,G⟩
lemma Qo{I:Type*}[z2 I](A:w (z V))(a:I->V→ₗ[O]O)(b:I->O)(N:∀Q∈AJ A a b,∃s:w V,Q=zA O (s:z V))(W:∀P∈A,∀Q∈A,Ar (P∩Q) P){P:z V}(L:P∈A):(A3 (AJ A a b)).filter (λ Q=>Q⊆P)=A3 (AJ {P} a b):=by
 have K:AJ {P} a b⊆AJ A a b:=J0 (xV.mpr L) a b
 have D:=λ Q H=>N Q (K H);apply lr;intro Q;rw[zU,Dq _ N,Dq _ D];constructor
 ·rintro⟨⟨R,E,F,B⟩,T⟩;obtain⟨S,G,e,rfl,_⟩:=(A8 _ _ _ _).mp E;let X:=AH P a b e;have C:Q⊆X:=λ x Z=>⟨T Z,(B.subset Z).2⟩
  have M:X∈AJ {P} a b:=(A8 _ _ _ _).mpr ⟨P,xs _,e,rfl,F.mono C⟩
  obtain⟨s,Y⟩:=D X M
  have J:=(IA X).KI B
   (JV (W P L S G) a b e e) Y
  rw[kx.mpr C]at J;exact⟨X,M,F,J⟩
 ·rintro⟨R,E,F,B⟩;refine⟨⟨R,K E,F,B⟩,?_⟩;obtain⟨S,G,e,rfl,_⟩:=(A8 _ _ _ _).mp E;have U:S=P:=xD.mp G;subst S;exact B.subset.trans zb
lemma NH{I:Type*}[z2 I](A:w (z V))(a:I->V→ₗ[O]O)(b:I->O)(C:∀Q∈AJ A a b,∃s:w V,Q=zA O (s:z V))(J:∀P∈A,∀Q∈A,Ar (P∩Q) P){P:z V}(F:P∈A)(s:w V):s∈BD (A3 (AJ A a b)) Au/\(s:z V)⊆P↔ s∈BD (A3 (AJ {P} a b)) Au:=by
 have M:∀Q∈A3 (AJ A a b),Au Q∈P↔Q⊆P:=by
  intro Q K;obtain⟨R,G,N,B⟩:=(Dq _ C Q).mp K;obtain⟨v,E⟩:=C R G
  have D:∃u:w V,Q=zA O (u:z V):=by
   rw[E]at B;obtain⟨u,_,T⟩:=B.Fu;exact⟨u,T⟩
  obtain⟨S,L,e,rfl,_⟩:=(A8 _ _ _ _).mp G
  exact NE N D
   ((J S L P F).Gs (B.subset.trans zb))
 rw[NQ _ _ P M s,Qo A a b C J F]
structure XJ(K:zD O V)(J:Type*) where
 form:J->V→ₗ[O]O
 level:J->O
 positive:∀j,0<=level j
 BS:w V->w J
 wM:∀s∈K.faces,∀j,j∉BS s->
  ∀x∈zA O (s:z V),form j x=0
abbrev ME(K:zD O V):={A:w (w V) // ∀s∈A,s∈K.faces}
end
variable{V:Type*}[zH V][zT O V]{I J:Type*}[z2 I][z2 J]
omit [z2 I] [z2 J] in
lemma JX(P:z V)(a:J->V→ₗ[O]O)(b:J->O)(e:I ≃ J)(s:J->Bool):AH P (a∘e) (b∘e) (s∘e)=AH P a b s:=by
 ext x
 have h (i:I):Bs (a∘e) (s∘e) i x<=BJ (b∘e) (s∘e) i↔
   Bs a s (e i) x<=BJ b s (e i):=Iff.rfl
 change(x∈P/\∀i,Bs (a∘e) (s∘e) i x<=BJ (b∘e) (s∘e) i)↔
  (x∈P/\∀j,Bs a s j x<=BJ b s j)
 simp only[h];constructor
 ·rintro⟨C,B⟩;exact⟨C,λ j=>by simpa using B (e.symm j)⟩
 ·rintro⟨C,B⟩;exact⟨C,λ i=>B (e i)⟩
lemma O2(A:w (z V))(a:J->V→ₗ[O]O)(b:J->O)(e:I ≃ J):AJ A (a∘e) (b∘e)=AJ A a b:=by
 apply lr;intro Q;rw[A8,A8];constructor
 ·rintro⟨P,C,s,rfl,B⟩;let t:J->Bool:=s∘e.symm;have D:t∘e=s:=by funext i;simp[t]
  rw[←D,JX]at B ⊢;exact⟨P,C,t,rfl,B⟩
 ·rintro⟨P,C,s,rfl,B⟩;refine⟨P,C,s∘e,?_,B⟩;exact(JX P a b e s).symm
end
section
variable{E:Type*}[z4 E][ud O E]
def Ak(K:zD O E)(P:z E):Prop:=∀x∈P,∃s∈K.faces,x∈zA O (s:z E)/\zA O (s:z E)⊆P
lemma Ak.subset_space{K:zD O E}{P:z E}(C:Ak K P):P⊆K.space:=by intro x F;obtain⟨s,D,B,_⟩:=C x F;exact K.convexHull_subset_space D B
lemma Ak.inter{K:zD O E}{P Q:z E}(N:Ak K P)(R:Ak K Q):Ak K (P∩Q):=by
 intro x F;obtain⟨s,D,L,M⟩:=N x F.1;obtain⟨t,S,G,C⟩:=R x F.2
 have B:x∈zA O ((s∩t:w E):z E):=by
  rw[qy,←K.convexHull_inter_convexHull D S];exact⟨L,G⟩
 have J:(s∩t).Nonempty:=zo.mp (ze.mp ⟨x,B⟩)
 refine⟨s∩t,K.down_closed D q8 J,B,?_⟩
 exact subset_inter ((zn q8).trans M)
  ((zn xY).trans C)
end
section
variable{V W:Type*}[zH V][zT O V][zH W][zT O W]
lemma Fs(K:zD O V)(s:w V)(D:s∈K.faces){I:Type*}[z2 I](a:I->V→ₗ[O]O)(b:I->O):∀P∈AJ {zA O (s:z V)} a b,∃t:w V,P=zA O (t:z V):=by
 let p:ME K:=⟨{s},by simpa using D⟩
 let L:=HC K p.1 p.2
 have C:{zA O (s:z V)}⊆
   Bx L (Kv K p.1 p.2):=by
  intro P B;have E:=xD.mp B;subst P
  exact(Ce _ _ _).mpr
   ⟨s,S8 K p.1 p.2 (xs _),rfl⟩
 intro P B
 exact JY L (Kv K p.1 p.2) a b P
  (J0 C a b B)
lemma NF(K:zD O V)(s:w V)(M:s∈K.faces)(f:V→ₗ[O]W)(C:zN f){I J:Type*}[z2 I][z2 J](e:I ≃ J)(a:I->V→ₗ[O]O)(b:I->O)(Z:J->W→ₗ[O]O)(U:J->O)(F:∀i,(Z (e i)).comp f=a i)(G:∀i,U (e i)=b i):BD (A3 (AJ {zA O ((s.map ⟨f,C⟩):z W)} Z U)) Au=(λ t:w V=>t.map ⟨f,C⟩) '' BD (A3 (AJ {zA O (s:z V)} a b)) Au:=by
 have L:AJ {zA O ((s.map ⟨f,C⟩):z W)} Z U=
   (AJ {zA O (s:z V)} a b).image (λ P=>f '' P):=by
  rw[←O2 _ Z U e]
  have D:zA O ((s.map ⟨f,C⟩):z W)=f '' zA O (s:z V):=by
   rw[xJ];exact(f.toAffineMap.image_convexHull _).symm
  rw[D,←Finset.image_singleton,JZ];congr 1
  ·congr 1
   ·exact funext F
   ·exact funext G
 rw[L];have E:=Fs K s M a b;have B:=Kn f.toAffineMap C _ E
 change A3 ((AJ {zA O (s:z V)} a b).image
  (λ P=>f '' P))=(A3 (AJ {zA O (s:z V)} a b)).image
  (λ P=>f '' P) at B
 rw[B]
 exact Jp _ f.toAffineMap C
  (HA _ E)
end
variable{V:Type*}[zH V][zT O V]
structure CY(V:Type*)[zH V][zT O V](J:Type*) where
 form:J->V→ₗ[O]O
 level:J->O
 positive:∀j,0<=level j
 BS:w V->w J
 wM:∀s j,j∉BS s->
  ∀x∈zA O (s:z V),form j x=0
end Af
end Ad.Ab.Aa
section
namespace B1
def H:Prop:=∀(V:Type) [zH V] [zT O V],let c:=λ s:w V=>zA O (s:z V)
 let C:=zD O V;let tr:=λ(K:C) (p:z V)=>{u∈K.faces|(u:z V)⊆p}
 let clip:=λ(s:w V) (A:w (z V))=>
  A.image (λ p=>c s∩p)
 ∃F:w V->w (z V)->C,∀(s:w V) (A:w (z V)),zk O ((↑):s->V)->s.Nonempty->
  (∀p∈A,∃(R:V→ₗ[O]O) (r:O),p={v|R v<=r})->
  (F s A).faces.Finite/\(F s A).space=c s/\(∀u∈(F s A).faces,∀(R:V→ₗ[O]O) (r:O),{v|R v<=r}∈A->
   c u⊆{v|R v<=r}\/c u⊆{v|r<=R v})/\(∀t⊆s,t.Nonempty->∀B,(∀p∈B,∃(R:V→ₗ[O]O) (r:O),p={v|R v<=r})->
   (clip t A).filter (λ q=>q.Nonempty/\q≠c t)=(clip t B).filter (λ q=>q.Nonempty/\q≠c t)->
   tr (F s A) (c t)=(F t B).faces)/\(∀e:V ≃L[O] V,(F (s.map e.toEquiv.toEmbedding) (A.image (λ p=>e '' p))).faces=(λ u:w V=>u.map e.toEquiv.toEmbedding) '' (F s A).faces)
variable{V:Type}[zH V][zT O V]
abbrev hull(s:w V):=zA O (s:z V)
abbrev SC(V:Type)[zH V][zT O V]:=zD O V
section
variable(K:SC V)(L:w V->SC V)(space:∀s∈K.faces,(L s).space=hull s)(incl:∀s∈K.faces,∀t⊆s,t.Nonempty->L t<=L s)
private lemma JA{u R:w V}{x:V}(M:SC V)(C:u∈M.faces)(B:R∈M.faces)(D:x∈hull u∩hull R):x∈hull (u∩R)/\u∩R∈M.faces:=by
 have h:x∈hull (u∩R):=by simpa only[hull,qy]using M.inter_subset_convexHull C B D
 exact⟨h,M.down_closed B xY (zo.mp (ze.mp ⟨x,h⟩))⟩
include space incl in
private lemma S4{s t u v:w V}(F:s∈K.faces)(G:t∈K.faces)(P:u∈(L s).faces)(Q:v∈(L t).faces)(restrict:∀a∈K.faces,∀b⊆a,b.Nonempty->∀Y∈(L a).faces,(Y:z V)⊆hull b->Y∈(L b).faces):hull u∩hull v⊆zA O ((u:z V)∩v):=by
 rintro x ⟨M,B⟩
 have sub {a Y:w V} (Z:a∈K.faces) (A:Y∈(L a).faces):hull Y⊆hull a:=space a Z▸(L a).convexHull_subset_space A
 obtain⟨U,C⟩:=JA K F G ⟨sub F P M,sub G Q B⟩;have N:=K.nonempty_of_mem_faces C;obtain⟨H,R,J⟩:=zB.mp ((space _ C).symm▸U)
 have aux {a Y:w V} (Z:a∈K.faces) (X:s∩t⊆a) (A:Y∈(L a).faces)
   (I:x∈hull Y):x∈hull (Y∩H)/\Y∩H∈(L (s∩t)).faces:=by
  obtain⟨D,E⟩:=JA (L a) A (incl a Z _ X N R) ⟨I,J⟩;exact⟨D,restrict a Z _ X N _ E (λ y W=>sub C R (zW O _ (ls.mp W).2))⟩
 obtain⟨D,E⟩:=aux F q8 P M;obtain⟨S,T⟩:=aux G xY Q B
 exact zn (show(((u∩H:w V):z V)∩(v∩H:w V))⊆((u:z V)∩v) from
  λ y W=>⟨(ls.mp W.1).1,(ls.mp W.2).1⟩) ((L _).inter_subset_convexHull E T ⟨D,S⟩)
def wJ(space:∀s∈K.faces,(L s).space=hull s)(incl:∀s∈K.faces,∀t⊆s,t.Nonempty->L t<=L s)(restrict:∀a∈K.faces,∀b⊆a,b.Nonempty->∀pZ∈(L a).faces,(pZ:z V)⊆hull b->pZ∈(L b).faces):SC V where
 faces:={u | ∃s∈K.faces,u∈(L s).faces}
 indep:=by rintro u ⟨s,C,B⟩;exact(L s).indep B
 isRelLowerSet_faces:=by
  rintro u ⟨s,C,B⟩;exact⟨(L s).nonempty_of_mem_faces B,λ t h hn=>⟨s,C,(L s).down_closed B h hn⟩⟩
 inter_subset_convexHull:=by
  rintro u v ⟨s,C,B⟩ ⟨t,D,E⟩;exact S4 K L space incl C D B E restrict
end
abbrev half(p:z V):=∃(R:V→ₗ[O]O) (r:O),p={v|R v<=r}
def Cb(s:w V)(A:w (z V)):=(A.image (λ p=>hull s∩p)).filter (λ q=>q.Nonempty/\q≠hull s)
end B1
open Ad.Ab.Aa.Af
namespace B1
section
variable{V:Type}[zH V][zT O V]
abbrev Cs(f:V→ₗ[O]O)(r:O):={x|f x<=r}
abbrev RH(f:V→ₗ[O]O)(r:O):={x|r<=f x}
def Fj(Q:z V)(f:V→ₗ[O]O)(r:O):=Q⊆Cs f r\/Q⊆RH f r
lemma LS{P Q:z V}(W:ux O Q)(S:Q⊆P){a f:V→ₗ[O]O}{b r:O}(X:P∩Cs a b=P∩Cs f r)(C:Fj Q a b):Fj Q f r:=by
 have iff' {x} (Z:x∈Q):a x<=b↔f x<=r:=by
  have h:=lu.mp X x;simpa only[mem_inter_iff,S Z,u3,mem_setOf_eq]using h
 rcases C with C|C
 ·exact Or.inl λ x Z=>(iff' Z).mp (C Z)
 by_contra! A;change ¬(_\/_) at A;rw[not_or]at A;obtain⟨y,R,B⟩:=lm.mp A.1;obtain⟨x,Z,D⟩:=lm.mp A.2;change ¬f y<=r at B;change ¬r<=f x at D;have U:=ba B
 have T:=ba D;have J:b<a y:=ba (λ h=>B ((iff' R).mp h));let u:=(f y-r)/(f y-f x);let v:=(r-f x)/(f y-f x);have L:0<f y-f x:=by linarith
 have M:0<u:=ks (bB.mpr U) L;have N:0<v:=ks (bB.mpr T) L;have K:u+v=1:=by dsimp[u,v];rw[←ku];field_simp;ring
 have Y:=W Z R M.le N.le K
 have F:f (u•x+v•y)<=r:=by
  simp only[qb,z6,zl];dsimp[u,v];apply n1;field_simp;ring
 have E:=(iff' Y).mpr F;simp only[qb,z6,zl]at E;have G:b<=a x:=C Z
 nlinarith[xG M.le (vL.mpr G),jh N (bB.mpr J),vJ (·*b) K]
section
variable{I J:Type}[z2 I][z2 J]
def wI(a:I->V→ₗ[O]O)(b:I->O):=zE.image (λ i=>Cs (a i) (b i))
lemma J1{P:z V}(a:I->V→ₗ[O]O)(b:I->O)(e:I->Bool)(i:I):
  Fj (AH P a b e) (a i) (b i):=by
 cases h:e i with
 | true=>exact Or.inl λ x Z=>by simpa[Bs,BJ,h]using Z.2 i
 | false=>exact Or.inr λ x Z=>by simpa[Bs,BJ,h]using Z.2 i
lemma Tj(s:w V)(a:I->V→ₗ[O]O)(b:I->O)(f:J->V→ₗ[O]O)(r:J->O)(D:Cb s (wI f r)⊆Cb s (wI a b))(e:I->Bool)(j:J):Fj (AH (hull s) a b e) (f j) (r j):=by
 let p:=Cs (f j) (r j)
 by_cases B:(hull s∩p).Nonempty
 ·by_cases C:hull s∩p=hull s
  ·exact Or.inl (zb.trans (qq.mp C))
  have E:hull s∩p∈Cb s (wI f r):=zU.mpr ⟨qJ _
   (qJ _ (qE j)),B,C⟩
  obtain⟨q,F,Z⟩:=zS.mp (zU.mp (D E)).1;obtain⟨i,_,rfl⟩:=zS.mp F;exact LS ((zc O _).inter (Gj _ _)) zb Z (J1 a b e i)
 ·exact Or.inr λ x U=>(show r j<=f j x from le_of_not_ge λ h=>B ⟨x,U.1,h⟩)
lemma Jx(s:w V)(a:I->V→ₗ[O]O)(b:I->O)(f:J->V→ₗ[O]O)(r:J->O)(G:Cb s (wI f r)⊆Cb s (wI a b))(Q)(F:Q∈AJ {hull s} a b):∃R∈AJ {hull s} f r,Q⊆R:=by
 obtain⟨P,E,e,rfl,K⟩:=(A8 _ _ _ _).mp F;obtain rfl:=xD.mp E;let k:J->Bool:=λ j=>decide (AH (hull s) a b e⊆Cs (f j) (r j))
 have D:AH (hull s) a b e⊆AH (hull s) f r k:=by
  rintro x C;refine⟨C.1,λ j=>?_⟩;have h:=Tj s a b f r G e j
  by_cases B:AH (hull s) a b e⊆Cs (f j) (r j)
  ·simpa[Bs,BJ,k,B]using B C
  ·simpa[Bs,BJ,k,B]using(h.resolve_left B) C
 exact⟨_,(A8 _ _ _ _).mpr ⟨_,xs _,k,rfl,K.mono D⟩,D⟩
lemma Kq(K:SC V)(s:w V)(E:s∈K.faces)(a:I->V→ₗ[O]O)(b:I->O)(f:J->V→ₗ[O]O)(r:J->O)(G:Cb s (wI a b)=Cb s (wI f r)):A3 (AJ {hull s} a b)⊆A3 (AJ {hull s} f r):=by
 intro X W;obtain⟨Q,F,Y,D⟩:=(Dq _ (Fs K s E a b) _).mp W;obtain⟨R,B,M⟩:=Jx s a b f r G.ge Q F;obtain⟨S,U,C⟩:=Jx s f r a b G.le R B;apply(Dq _ (Fs K s E f r) _).mpr;refine⟨R,B,Y,?_⟩;obtain⟨P,T,e,rfl,_⟩:=(A8 _ _ _ _).mp F;obtain⟨H,N,A,rfl,_⟩:=(A8 _ _ _ _).mp U;obtain rfl:=xD.mp T;obtain rfl:=xD.mp N;have L:=(JW (hull s) a b A e).Gs C;rw[kx.mpr M]at L;obtain⟨v,Z⟩:=Fs K s E f r R B;subst R;exact L.ID D
end
section
variable{I:Type}[z2 I]
def simple(s:w V)(C:zk O ((↑):s->V)):SC V where
 faces:={u|u.Nonempty/\u⊆s}
 indep:=by intro u B;exact C.mono B.2
 isRelLowerSet_faces:=λ _ B=>⟨B.1,λ _ ht hn=>⟨hn,ht.trans B.2⟩⟩
 inter_subset_convexHull:=by intro u v B D;exact(C.convexHull_inter B.2 D.2).symm.subset
abbrev wF(s:w V)(a:I->V→ₗ[O]O)(b:I->O):=BD (A3 (AJ {hull s} a b)) Au
lemma realize(s:w V)(M:zk O ((↑):s->V))(N:s.Nonempty)(a:I->V→ₗ[O]O)(b:I->O):∃L:SC V,L.faces.Finite/\L.space=hull s/\∀t⊆s,t.Nonempty->{u∈L.faces|(u:z V)⊆hull t}=wF t a b:=by
 let K:=simple s M;have C:K.faces.Finite:=s.powerset.finite_toSet.subset λ u Z=>qz.mpr Z.2;obtain⟨B,J,_⟩:=Ke K C a b;refine⟨B.wa,B.finite,?_,?_⟩
 ·rw[B.space,JB];ext x;constructor
  ·intro F;obtain⟨t,E,G⟩:=zB.mp F;exact zn E.2 G
  ·exact λ F=>zB.mpr ⟨s,⟨N,uQ _⟩,F⟩
 ·intro t E D;ext u;change u∈B.wa.faces/\_↔_;rw[J]
  exact NH _ _ _ (JY K C a b)
   (λ P U Q W=>Vw K _ U W)
   ((Ce K C _).mpr ⟨t,⟨D,E⟩,rfl⟩) u
lemma Rd(K:SC V)(s:w V)(W:s∈K.faces)(a:I->V→ₗ[O]O)(b:I->O){u}(X:u∈wF s a b)(i:I):Fj (hull u) (a i) (b i):=by
 obtain⟨T,U,G,S,rfl⟩:=X;obtain⟨P,F⟩:=T.exists_maximal U
 have N:∀Q∈T,Q⊆P:=by
  intro Q B;by_cases h:Q=P
  ·exact h.subset
  rcases S B F.1 h with E|E
  ·exact E
  ·exact F.2 B E
 have D:=Fs K s W a b;obtain⟨R,L,_,C⟩:=(Dq _ D _).mp (G F.1);obtain⟨Q,B,e,rfl,_⟩:=(A8 _ _ _ _).mp L;obtain rfl:=xD.mp B
 have J:hull (T.image Au)⊆AH (hull s) a b e:=by
  apply qL _ ((zc O _).inter (Gj _ _));intro x Y;obtain⟨Q,B,rfl⟩:=zS.mp Y;obtain⟨R,L,c,Z⟩:=(Dq _ D _).mp (G B);obtain⟨v,M⟩:=HA _ D Q (G B);apply C.subset;apply N Q B;rw[M.2];exact DX M.1
 exact(J1 a b e i).imp J.trans J.trans
end
def Ew(p:z V):(V→ₗ[O]O)×O:=if h:half p then ⟨h.choose,h.choose_spec.choose⟩ else 0
lemma FQ{p:z V}(B:half p):Cs (Ew p).1 (Ew p).2=p:=by simp only[Ew,u4 B];exact B.choose_spec.choose_spec.symm
abbrev wK(A:w (z V))(i:A):=(Ew i.1).1
abbrev Cr(A:w (z V))(i:A):=(Ew i.1).2
lemma Io{A:w (z V)}(B:∀p∈A,half p):wI (wK A) (Cr A)=A:=by
 ext p;simp only[wI,zS,qE,u3];constructor
 ·rintro⟨i,rfl⟩;rw[show Cs (wK A i) (Cr A i)=i.1 from FQ (B _ i.2)];exact i.2
 ·intro C;exact⟨⟨p,C⟩,FQ (B _ C)⟩
def wG(s:w V)(A:w (z V)):SC V:=if h:zk O ((↑):s->V)/\s.Nonempty then (realize s h.1 h.2 (wK A) (Cr A)).choose else ⊥
lemma Le{s:w V}(B:zk O ((↑):s->V))(C:s.Nonempty)(A:w (z V)):(wG s A).faces.Finite/\(wG s A).space=hull s/\∀t⊆s,t.Nonempty->{u∈(wG s A).faces|(u:z V)⊆hull t}=wF t (wK A) (Cr A):=by rw[wG,u4 (And.intro B C)];exact(realize s B C (wK A) (Cr A)).choose_spec
lemma wH{s:w V}(C:zk O ((↑):s->V))(B:s.Nonempty)(A:w (z V)):(wG s A).faces=wF s (wK A) (Cr A):=by
 have h:=Le C B A;rw[←h.2.2 s (uQ _) B];ext u;exact⟨λ Z=>⟨Z,(zW O _).trans (h.2.1▸(wG s A).convexHull_subset_space Z)⟩,And.left⟩
lemma Kx{I J:Type}[z2 I][z2 J](K:SC V)(s)(C:s∈K.faces)(a:I->V→ₗ[O]O)(b:I->O)(f:J->V→ₗ[O]O)(r:J->O)(B:Cb s (wI a b)=Cb s (wI f r)):wF s a b=wF s f r:=vJ (λ F=>BD F Au) (rM (Kq K s C a b f r B) (Kq K s C f r a b B.symm))
lemma Uk:H:=by
 intro V _ _;dsimp only;refine⟨wG,?_⟩;intro s A E G J;let K:=simple s E;have P:s∈K.faces:=⟨G,uQ _⟩;have h:=Le E G A;refine⟨h.1,h.2.1,?_,?_,?_⟩
 ·intro u Q f r N;let i:A:=⟨Cs f r,N⟩;rw[wH E G]at Q;have D:=Rd K s P (wK A) (Cr A) Q i;exact LS (zc O _) (Set.subset_univ _) (vJ (uP∩·) (FQ (J _ N))) D
 ·intro t M C B L R;rw[h.2.2 t M C,wH (E.mono M) C];apply Kx K t ⟨C,M⟩;simpa only[Io J,Io L]using(show Cb t A=Cb t B from R)
 ·intro e;let f:=e.toLinearEquiv.toLinearMap;let t:=s.map e.toEquiv.toEmbedding;let B:=A.image (λ p=>e '' p);let Z:A->V→ₗ[O]O:=λ i=>(wK A i).comp e.symm.toLinearEquiv.toLinearMap
  have image_eq (i:A):Cs (Z i) (Cr A i)=e '' i.1:=by
   ext x;constructor
   ·intro U;exact⟨e.symm x,(FQ (J _ i.2))▸(show e.symm x∈Cs (wK A i) (Cr A i) from U),e.apply_symm_apply x⟩
   ·rintro⟨y,W,rfl⟩;change(wK A i) (e.symm (e y))<=_;rw[e.symm_apply_apply];exact(show y∈Cs (Ew i.1).1 (Ew i.1).2 from(FQ (J _ i.2)).symm▸W)
  have S:wI Z (Cr A)=B:=by
   ext p;simp only[wI,B,zS,qE,u3];constructor
   ·rintro⟨i,rfl⟩;exact⟨i.1,i.2,(image_eq i).symm⟩
   ·rintro⟨q,F,rfl⟩;exact⟨⟨q,F⟩,image_eq ⟨q,F⟩⟩
  have L:∀p∈B,half p:=by
   intro p T;obtain⟨q,F,rfl⟩:=zS.mp T;exact⟨Z ⟨q,F⟩,Cr A ⟨q,F⟩,(image_eq ⟨q,F⟩).symm⟩
  have it:zk O ((↑):t->V):=I9 f.toAffineMap e.injective E;have nt:t.Nonempty:=G.map;change(wG t B).faces=_;rw[wH it nt,wH E G,Kx (simple t it) t (show t∈(simple t it).faces from⟨nt,uQ _⟩) (wK B) (Cr B) Z (Cr A) (by rw[S,Io L])]
  exact NF K s P f e.injective (rN _) _ _ _ _ (λ i=>by ext x;simp[Z,f]) (λ _=>rfl)
end
def H2:Prop:=∀(V:Type) [zH V] [zT O V],let C:=zD O V
 let c (s:w V):=zA O (s:z V);let tr (K:C) (p:z V):={u∈K.faces|(u:z V)⊆p}
 ∀(K:C) (L:w V->C),(∀s∈K.faces,(L s).space=c s)->
 (∀s∈K.faces,∀t⊆s,t.Nonempty->tr (L s) (c t)=(L t).faces)->
 ∃G:C,G.faces={u | ∃s∈K.faces,u∈(L s).faces}/\G.space=K.space/\∀s∈K.faces,tr G (c s)=(L s).faces/\∀u∈G.faces,c u∩c s=zA O ((u:z V)∩c s)
lemma RD:H2:=by
 intro V _ _;dsimp only;intro K L J eqn;have sp:∀s∈K.faces,(L s).space=hull s:=J
 have sub {s u} (Z:s∈K.faces) (U:u∈(L s).faces):(u:z V)⊆hull s:=(zW O _).trans (show hull u⊆hull s from sp s Z▸(L s).convexHull_subset_space U)
 let G:=wJ K L sp (λ s Z t W R u U=>((eqn s Z t W R).symm▸U:u∈{u∈(L s).faces|(u:z V)⊆hull t}).1)
  (λ s Z t W R u U Yr=>eqn s Z t W R▸(show u∈{u∈(L s).faces|(u:z V)⊆hull t} from⟨U,Yr⟩))
 refine⟨G,rfl,?_,λ s Z=>⟨?_,?_⟩⟩
 ·ext x;constructor
  ·intro B;obtain⟨u,⟨s,Z,U⟩,B⟩:=zB.mp B;exact K.convexHull_subset_space Z (show x∈hull s from sp s Z▸(L s).convexHull_subset_space U B)
  ·intro B;obtain⟨s,Z,B⟩:=zB.mp B;obtain⟨u,U,B⟩:=zB.mp ((sp s Z).symm▸(show x∈hull s from B));exact zB.mpr ⟨u,⟨s,Z,U⟩,B⟩
 ·ext u;constructor
  ·rintro⟨⟨t,W,U⟩,C⟩
   have Yr:(u:z V)⊆hull (s∩t):=by
    intro x B;simpa only[hull,qy]using K.inter_subset_convexHull Z W ⟨C B,sub W U B⟩
   have R:=zo.mp (ze.mp (((L t).nonempty_of_mem_faces U).to_set.mono Yr));have P:u∈(L (s∩t)).faces:=eqn t W _ xY R▸(show u∈{u∈(L t).faces|(u:z V)⊆hull (s∩t)} from⟨U,Yr⟩);exact((eqn s Z _ q8 R).symm▸P:u∈{u∈(L s).faces|(u:z V)⊆hull (s∩t)}).1
  ·exact λ U=>⟨⟨s,Z,U⟩,sub Z U⟩
 ·intro u U;apply qt
  ·rintro x ⟨M,F⟩;obtain⟨X,E,D⟩:=zB.mp ((sp s Z).symm▸(show x∈hull s from F));have N:X∈G.faces:=⟨s,Z,E⟩;exact zn (rH _ (sub Z E)) (G.inter_subset_convexHull U N ⟨M,D⟩)
  ·exact x3 (zn zb) (qL q0 (zc O _))
end B1
namespace Ba
abbrev BC:=OMA.Eh.H1
end Ba
namespace IW
lemma main:B1.H->B1.H2->Ba.BC:=by
 intro h g V _ _;dsimp only;obtain⟨F,C⟩:=h V;refine⟨F,?_⟩;intro K A B D;have spec:=λ s (Z:s∈K.faces)=>C s (A s) (K.indep Z) (K.nonempty_of_mem_faces Z) (B s Z)
 obtain⟨G,faces,space,trace⟩:=g V K (λ s=>F s (A s)) (λ s Z=>(spec s Z).2.1)
  (λ s Z t U W=>(spec s Z).2.2.2.1 t U W _ (B t (K.down_closed Z U W)) (D s Z t U W))
 exact⟨G,faces,space,λ s Z=>⟨(spec s Z).1,(spec s Z).2.1,(trace s Z).1,(trace s Z).2,(spec s Z).2.2.1,(spec s Z).2.2.2.2⟩⟩
end IW
namespace Ba
variable{V I:Type}[zH V][zT O V](a:I->V→ₗ[O]O)(b:I->O)(R:w V->w I)
def Cb(s:w V)(A:w (z V)):=(A.image (λ p=>zA O (s:z V)∩p)).filter (λ q=>q.Nonempty/\q≠zA O (s:z V))
end Ba
lemma Oh(h:B1.H):Ba.BC:=IW.main h B1.RD
open scoped Pointwise
lemma VK:OMA.Eh.H1:=Oh B1.Uk
end
section
open Finsupp Geometry TopologicalSpace
open scoped Pointwise
namespace FT
def MH:Prop:=∀(H Y:Type) (X:Profinite.{0})[zi H][zV H][zV Y][zQ Y][zL H Y][zZ H Y][zL H X][zp H X][zZ H X],letI:=uh X;∀Z:km X,(∀h:H,uj ((h•·):X->X) Z Z)->∀(G:zK Y)[G.LocallyFinite],G.Connected->(∀(h:H) u v,G.Adj (h•u) (h•v)↔G.Adj u v)->∀D n:l,2<=D->(∀y,zx (G.neighborSet y)<=D)->(4*D^3+D+3)^2<=n->∀(F:w (w Y)) (B:zG Y),(∀t∈F,t.card=n+1/\(G.induce ↑t).Connected)->B.faces={s|s.Nonempty/\∃h:H,∃t∈F,s⊆h•t}->
 let K:=SimplicialComplex.onFinsupp (𝕜:=O) B;let V:=yY Y
 letI:=(letI:=lv Y;induced (linearCombination O (λ y↦lp.single 2 y 1):V→ₗ[O]lp (λ _:Y↦O) 2) inferInstance)
 letI:=uh V
 let E (p:V) (f:Y->O):=p.sum λ y r↦r*f y;let ok (U:z V):=∀A⊆U,vV A->∀p∈A,∀q∈A,jg {r|∃f:Y->O,(∀u v,dist (f u) (f v)<=G.dist u v)/\E p f-E q f=r}/zg n<=2*(4*(D:O)^2);let I:={s:w Y//s∈B.faces/\s.card=n+1}
 ∃C:I->O,(∀s,0<=C s)/\∀W:O,0<W->
 let count (P:X->z V):=∀s:I,(∫x,(ug (P x∩zA O ((s.1.image λ y↦single y (1:O)):z V))).toReal ∂Z)<=C s*W;let S:=SimplicialComplex O V;let c (s:w V):=zA O ↑s;let tr (A:z (w V)) (p:z V):={s∈A|↑s⊆p};let sub (L B:S):=L.space=B.space/\(∀s∈L.faces,∃t∈B.faces,c s⊆c t)/\∀t∈B.faces,(∀s∈L.faces,c s∩c t=zA O (↑s∩c t))/\(tr L.faces (c t)).Finite;let a (h:H):=qH (R:=O) (zM h:Y≃Y)
 ∃(T:l->X->S) (P:l->X->z V),count (P 0)/\(∀i x,sub (T i x) K)/\(∀i x v,v∈P i x->∃s∈(T i x).faces,v∈c s/\c s⊆P i x)/\(∀i t,t∈K.faces->z9 (λ x↦tr (T i x).faces (c t))/\z9 (λ x↦tr {s∈(T i x).faces|c s⊆P i x} (c t)))/\(∀i h x s,s∈(T i x).faces->s.map (a h).toEmbedding∈(T i (h•x)).faces)/\(∀i h x v,v∈P i x->a h v∈P i (h•x))/\(∀x,T n x=K/\P n x=K.space)/\∀i,i<n->∀x,sub (T i x) (T (i+1) x)/\P i x⊆P (i+1) x/\(∀t∈(T (i+1) x).faces,c t⊆P (i+1) x->∀s∈(T i x).faces,c s⊆c t∩P i x->s.card<t.card)/\ok (P (i+1) x\P i x)
end FT
end
section
open scoped Pointwise
namespace FT
def MG{H X Y:Type}[zi H][zL H X][zL H Y][zJ X](K:zD O (yY Y))(n:l)(ok:z (yY Y)->Prop)(count:(X->z (yY Y))->Prop):Prop:=let V:=yY Y
 let S:=zD O V;let c:=λ s:w V=>zA O (s:z V);let tr:=λ(A:z (w V)) (p:z V)=>{s∈A|(s:z V)⊆p};let sub:=λ(L B:S)=>L.space=B.space/\(∀s∈L.faces,∃t∈B.faces,c s⊆c t)/\∀t∈B.faces,(∀s∈L.faces,c s∩c t=zA O ((s:z V)∩c t))/\(tr L.faces (c t)).Finite
 let a:=λ h:H=>qH (R:=O) (zM h:Y≃Y)
 ∃(T:l->X->S) (P:l->X->z V),count (P 0)/\(∀i x,sub (T i x) K)/\(∀i x v,v∈P i x->∃s∈(T i x).faces,v∈c s/\c s⊆P i x)/\(∀i t,t∈K.faces->z9 (λ x=>tr (T i x).faces (c t))/\z9 (λ x=>tr {s∈(T i x).faces|c s⊆P i x} (c t)))/\(∀i h x s,s∈(T i x).faces->s.map (a h).toEmbedding∈(T i (h•x)).faces)/\(∀i h x v,v∈P i x->a h v∈P i (h•x))/\(∀x,T n x=K/\P n x=K.space)/\∀i,i<n->∀x,sub (T i x) (T (i+1) x)/\P i x⊆P (i+1) x/\(∀t∈(T (i+1) x).faces,c t⊆P (i+1) x->∀s∈(T i x).faces,c s⊆c t∩P i x->s.card<t.card)/\ok (P (i+1) x \ P i x)
end FT
end
lemma B2{c:Prop}{h:kn c}(B:c){Z:Sort*}{t:c->Z}{e:¬c->Z}:(dite c t e)=t B:=u4 B
lemma _root_.Finsupp.Sz{Z U M:Type*}[AddCommMonoid M]{f:Z->U}(B:f.Injective)(x:Z→₀ M)(a:Z):Finsupp.mapDomain f x (f a)=x a:=Finsupp.mapDomain_apply B x a
def _root_.Set.Pu{Z:Type*}{s t:z Z}(h:s=t):s ≃ t:=Equiv.setCongr h
lemma _root_.Isometry.lipschitzWith{Z U:Type*}[n2 Z][n2 U]{f:Z->U}(h:Isometry f):LipschitzWith 1 f:=h.lipschitz
namespace Ad.Ab
namespace AD
variable{R M N:Type*}[jS R][z4 M][ud R M][z4 N][ud R N]
abbrev wn(Z:M→ₗ[R] R):zI R M→ₗ[R] zI R M:=CliffordAlgebra.contractLeft (Q:=(0:QuadraticForm R M)) Z
@[simp] lemma OF (Z:M→ₗ[R] R):wn Z (1:zI R M)=0:=CliffordAlgebra.contractLeft_one _ Z
lemma Gi(Z:M→ₗ[R] R)(v:M)(x:zI R M):wn Z (vk R v*x)=Z v•x-vk R v*wn Z x:=CliffordAlgebra.contractLeft_ι_mul Z v x
lemma Gh(Z:M→ₗ[R] R){n:l}(v:yW n->M):wn Z (vl R (n+1) v)=Z (v 0)•vl R n (λ i=>v i.succ) - vk R (v 0)*wn Z (vl R n (λ i=>v i.succ)):=by rw[jT,Gi];rfl
lemma OE(Z:M→ₗ[R] R)(n:l)
  {x:zI R M} (B:x∈⋀[R]^(n+1) M):
  wn Z x∈⋀[R]^n M:=by
 rw[←rP R (n+1)]at B;induction B using qO with
 | mem x B=>
  obtain⟨v,rfl⟩:=B;induction n with
  | zero=>
   rw[Gh];simp only[rQ,OF,x7,vP];exact qY _ _ (by simp[lw])
  | succ n U=>
   rw[Gh];apply Submodule.sub_mem
   ·exact qY _ _ (ExteriorAlgebra.ιMulti_range R (n+1) ⟨_,rfl⟩)
   ·have C:=U (λ i=>v i.succ);rw[lw,bI];exact jU (lx.mpr ⟨v 0,rfl⟩) C
 | zero=>simp
 | add x y _ _ B W=>simpa only[qb]using vi _ B W
 | smul a x _ B=>simpa only[z6]using qY _ a B
variable(Y:Type*)
abbrev G1:=yX Y
abbrev Algebra:=zI yZ (G1 Y)
abbrev Ah(n:l):=⋀[yZ]^n (G1 Y)
def wm:G1 Y→ₗ[yZ]yZ:=qA yZ (λ _:Y=>(1:yZ))
def wo:Algebra Y→ₗ[yZ]Algebra Y:=wn (wm Y)
end AD
namespace Aq
variable{Y A:Type*}[z4 A][ud yZ A]
abbrev Ah(Y:Type*)(n:l):=⋀[yZ]^n (yX Y)
def wp(n:l)(v:vB n->Y):Ah Y n:=uZ yZ n (λ i=>z8 (v i) 1)
lemma Fd(n:l)(v:vB n->Y)(Z:q2 (vB n)):wp n (v∘Z)=uA Z•wp n v:=by simpa only[wp,qr]using (uZ yZ n).map_perm (λ i=>z8 (v i) 1) Z
lemma EH(n:l){v:vB n->Y}(B:¬zN v):wp n v=0:=by apply(uZ yZ n).map_eq_zero_of_not_injective;intro h;exact B λ i j Y6=>h (by simpa only using vJ (λ y=>z8 y (1:yZ)) Y6)
structure A9(Y:Type*)(n:l)(A:Type*)[z4 A] where
 toFun:(vB n->Y)->A
 perm:∀v (σ:q2 (vB n)),toFun (v∘σ)=uA σ•toFun v
 zero:∀v,¬zN v->toFun v=0
instance {n:l}:ji (A9 Y n A) (λ _=>(vB n->Y)->A):=⟨A9.toFun⟩
variable[zQ Y]
abbrev basis(n:l):ly (zP Y n) yZ (Ah Y n):=(rR:ly Y yZ (yX Y)).exteriorPower n
lemma Co(n:l)(s:zP Y n):basis n s=wp n (ql.symm s):=by rw[rS];rfl
lemma Kk{n:l}(v:vB n->Y)(D:zN v):∃(s:zP Y n) (σ:q2 (vB n)),v=(ql.symm s)∘σ:=by
 let s:zP Y n:=
  ⟨zE.image v,by simpa using qZ zE D⟩
 let R:vB n ↪o Y:=ql.symm s;have G (i:vB n):v i∈s:=by simp[s]
 have E (i:vB n):∃j,R j=v i:=(Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (v i)).mpr (G i)
 let f:vB n->vB n:=λ i=>(E i).choose;have C (i:vB n):R (f i)=v i:=(E i).choose_spec
 have B:zN f:=by
  intro i j F;apply D;rw[←C i,←C j,F]
 let σ:q2 (vB n):=Equiv.ofBijective f
  ((Fintype.bijective_iff_injective_and_card f).mpr ⟨B,rfl⟩)
 refine⟨s,σ,?_⟩;funext i;exact(C i).symm
def A9.lift{n:l}(f:A9 Y n A):Ah Y n→ₗ[yZ]A:=(basis n).constr yZ λ s=>f (ql.symm s)
@[simp] lemma A9.EX {n:l}(f:A9 Y n A)(v:vB n->Y):f.lift (wp n v)=f v:=by
 by_cases B:zN v
 ·obtain⟨s,Z,rfl⟩:=Kk v B;rw[Fd,f.perm,←Co];simp only[u5,kz,A9.lift,Module.Basis.constr_basis]
 ·rw[EH n B,qs,f.zero v B]
lemma C5{n:l}{f g:Ah Y n→ₗ[yZ]A}(h:∀v,f (wp n v)=g (wp n v)):f=g:=by apply(basis n).ext;intro s;rw[Co];exact h _
end Aq
namespace At
open Aq
variable{Y:Type*}
def wq(n:l)(v:vB n->Y):yX Y:=(n:yZ)⁻¹•∑i,z8 (v i) 1
lemma M9(n:l)(v:vB n->Y)(Z:q2 (vB n)):wq n (v∘Z)=wq n v:=by unfold wq;congr 1;exact kA Z (λ y=>z8 (v y) (1:yZ))
def wr(n:l)(v:yX Y):Ah Y n→ₗ[yZ]Ah Y (n+1) where
 toFun x:=⟨vk yZ v*x,by
  change _∈(vk yZ).range^(n+1);rw[bI];exact jU (lx.mpr ⟨v,rfl⟩) x.2⟩
 map_add' a b:=by ext;exact uD _ _ _
 map_smul' a x:=by ext;exact xW _ _ _
def d(n:l):Ah Y (n+1)→ₗ[yZ]Ah Y n:=((AD.wo Y).comp (Ah Y (n+1)).subtype).codRestrict _ λ x=>AD.OE (AD.wm Y) n x.2
def JI{n:l}(r:Ah Y n→ₗ[yZ]Ah Y n):A9 Y n (Ah Y (n+1)) where
 toFun v:=wr n (wq n v) (r (wp n v))
 perm v σ:=by
  rw[M9,Fd];simp only[u5,kz]
 zero v hv:=by
  rw[EH n hv,qs,qs]
variable[zQ Y]
def El{n:l}(r:Ah Y n→ₗ[yZ]Ah Y n):Ah Y n→ₗ[yZ]Ah Y (n+1):=(JI r).lift
end At
namespace BA
open Aq At
variable{V:Type*}[zQ V]
abbrev vertices{n:l}(s:zP V n):vB n ↪o V:=ql.symm s
lemma DS{n:l}(s:zP V n)(i:vB n):vertices s i∈s.1:=Finset.orderEmbOfFin_mem s.1 s.2 i
def AM{n:l}(s:zP V (n+1))(i:yW n):zP V n:=⟨s.1.erase (vertices s i),by simp[Finset.card_erase_of_mem (DS s i)]⟩
end BA
namespace Aa.Dd
variable{E:Type*}[z4 E][ud O E]
def CL(n:l)(v:vB n->(yW n->O)):(yW n->O)→ₗ[O]O:={toFun:=λ x=>Matrix.detRowAlternating.curryLeft x v,map_add':=λ x y=>by simp,map_smul':=λ c x=>by simp}
end Aa.Dd
namespace Bj
open BA Aq At Aa.Dd
variable{V:Type*}[zQ V]{n:l}
def chain(F:w (zP V (n+1)))(p:V->(yW n->O)):Aq.Ah V (n+1):=∑s∈F,(qn (qW (λ i=>p (vertices s i))):yZ)•basis (n+1) s
end Bj
namespace Aa
section
open scoped Topology
variable{E:Type*}[z4 E][ud O E]
lemma E9(s:w E){R:E->O}(C:∀x∈s,0<=R x)(B:∑x∈s,R x=1):∑x∈s,R x•x∈zA O (s:z E):=(zc O (s:z E)).sum_mem C B (λ _ Z=>zW O (s:z E) Z)
end
open scoped Topology
variable{E:Type*}[zH E][zT O E]
lemma Ln{F T:w E}
  (L:zk O ((↑):F->E)) (B:T⊆F)
  (W:E->O) (R:∀x∈F,0<W x) (K:∑x∈F,W x=1)
  (P:(∑x∈F,W x•x)∈zA O (T:z E)):F⊆T:=by
 obtain⟨a,_,D,C⟩:=rT.mp P;let U:E->O:=λ x=>if x∈T then a x else 0
 have Q:∑x∈F,U x=1:=by
  calc
   _=∑x∈T,U x:=(xd B (λ x _ Z=>by simp[U,Z])).symm
   _=∑x∈T,a x:=zX rfl (λ x Z=>by simp[U,Z])
   _=1:=D
 have N:∑x∈F,U x•x=∑x∈F,W x•x:=by
  calc
   _=∑x∈T,U x•x:=
    (xd B (λ x _ Z=>by simp[U,Z])).symm
   _=∑x∈T,a x•x:=zX rfl (λ x Z=>by simp[U,Z])
   _=_:=C
 have M:=L.eq_of_sum_eq_sum_subtype (Q.trans K.symm) N;intro x Z;by_contra G;have J:W x=0:=by simpa[U,G]using(M x Z).symm
 exact(x0 (R x Z)) J
lemma GN(K:zD O E){F T:w E}(G:F∈K.faces)(L:T∈K.faces)(R:E->O)(J:∀x∈F,0<R x)(D:∑x∈F,R x=1)(M:(∑x∈F,R x•x)∈zA O (T:z E)):F⊆T:=by
 have B:=E9 F (λ x Z=>(J x Z).le) D;have C:=K.inter_subset_convexHull G L ⟨B,M⟩
 have N:=Ln (K.indep G) q8 R J D
  (by simpa only[qy]using C)
 exact N.trans xY
end Aa
namespace Bj
open BA Aq At Aa.Dd
variable{E:Type*}[zH E][zT O E][zQ E]
def faces(K:zD O E)(B:K.faces.Finite)(k:l):w (zP E k):=by exact B.toFinset.subtype λ s:w E=>s∈zP E k
end Bj
namespace At
open Aq
variable{Y Z W:Type*}
def Dy(f:Y->Z):(yX Y)→ₗ[yZ](Z→₀ yZ):=ve yZ yZ f
def ws(n:l)(f:Y->Z):Ah Y n→ₗ[yZ]Ah Z n:=us n (Dy f)
end At
namespace Aq
variable{Y A:Type*}[z4 A][ud yZ A]
instance {n:l}:ji (A9 Y n A) (λ _=>(vB n->Y)->A):=⟨A9.toFun⟩
end Aq
namespace At
open Aq
variable{Y H:Type*}[zQ Y]
lemma IL{n:l}(v:vB n->Y)(Z:q2 (vB n)):zE.image (v∘Z)=zE.image v:=by
 ext y;simp only[zS,qE,u3]
 exact⟨λ⟨i,U⟩=>⟨Z i,U⟩,
  fun⟨i,U⟩=>⟨Z.symm i,by simpa only[qF,rU]using U⟩⟩
end At
namespace BT
open Aq At
variable{V Y:Type*}[zQ V]
def VO{n:l}(b:w V->yX Y)
  (F:Ah V n→ₗ[yZ]Ah Y n):A9 V (n+1) (Ah Y (n+1)) where
 toFun v:=wr n (b (zE.image v)) (F (d n (wp (n+1) v)))
 perm v σ:=by
  rw[IL,Fd];simp only[u5,kz]
 zero v hv:=by
  rw[EH _ hv,qs,qs,qs]
def A5(b:w V->yX Y):∀n,Ah V n→ₗ[yZ]Ah Y n
 | 0=>us 0 (0:(V→₀ yZ)→ₗ[yZ](yX Y))
 | n+1=>(VO b (A5 b n)).lift
end BT
namespace Aa
namespace Af
section
variable{E:Type*}[z4 E][ud O E]
def CM(K:zD O E)(P:z E):zD O E where
 faces:={s|s∈K.faces/\zA O (s:z E)⊆P}
 isRelLowerSet_faces:=by
  intro s B;refine⟨K.nonempty_of_mem_faces B.1,?_⟩;intro t D C;exact⟨K.down_closed B.1 D C,(zn D).trans B.2⟩
 indep B:=K.indep B.1
 inter_subset_convexHull B C:=K.inter_subset_convexHull B.1 C.1
lemma Ak.LL{K:zD O E}{P:z E}(G:Ak K P):(CM K P).space=P:=by
 ext x;constructor
 ·intro D;obtain⟨s,C,B⟩:=zB.mp D;exact C.2 B
 ·intro D;obtain⟨s,C,B,F⟩:=G x D;exact zB.mpr ⟨s,⟨C,F⟩,B⟩
lemma KM(K:zD O E):Ak K K.space:=by intro x D;obtain⟨s,B,C⟩:=zB.mp D;exact⟨s,B,C,K.convexHull_subset_space B⟩
lemma Ak.iUnion{K:zD O E}{I:Sort*}{P:I->z E}(F:∀i,Ak K (P i)):Ak K (⋃ i,P i):=by intro x J;obtain⟨i,B⟩:=z0.mp J;obtain⟨s,G,D,C⟩:=F i x B;exact⟨s,G,D,C.trans (Set.subset_iUnion P i)⟩
lemma Ak.union{K:zD O E}{P Q:z E}(G:Ak K P)(J:Ak K Q):Ak K (P∪Q):=by
 intro x B;rcases B with B|B
 ·obtain⟨s,F,D,C⟩:=G x B;exact⟨s,F,D,C.trans Set.subset_union_left⟩
 ·obtain⟨s,F,D,C⟩:=J x B;exact⟨s,F,D,C.trans Set.subset_union_right⟩
lemma Ak.UF{K L:zD O E}{P:z E}(J:Ak K P)(D:∀s∈K.faces,Ak L (zA O (s:z E))):Ak L P:=by intro x Q;obtain⟨s,M,F,G⟩:=J x Q;obtain⟨t,N,B,C⟩:=D s M x F;exact⟨t,N,B,C.trans G⟩
lemma Jq{s t:w E}(K:zk O ((↑):t->E))(F:(t:z E)⊆zA O (s:z E))(f:E→ₗ[O]O)(b:O)(Z:∀x∈t,f x=b)(D:∃x∈s,f x≠b):t.card < s.card:=by
 apply K.card_lt_card_of_affineSpan_lt_affineSpan
 have G:ue O (t:z E)<=ue O (s:z E):=by
  apply n3.mpr;exact F.trans (qC (s:z E))
 apply q4 G;intro h;have J:(t:z E).EqOn f.toAffineMap (ko O E b):=Z;have C:=kp J;obtain⟨x,L,B⟩:=D;apply B;exact C (by rw[h];exact jj O (s:z E) L)
end
section
variable{V:Type*}[zH V][zT O V]
lemma AR.KL{K:zD O V}{P:z V}(h:AR K P):Ak K (K.space∩P):=by
 intro x G
 have C:x∈(Ay K P).space:=by
  rw[FX K P h];exact G
 obtain⟨s,B,D⟩:=zB.mp C;refine⟨s,B.1,D,λ y Z=>⟨K.convexHull_subset_space B.1 Z,?_⟩⟩;have F:(s:z V)∩P=s:=qq.mpr B.2
 have E:y∈zA O (s:z V)∩P:=by
  rw[h s B.1,F];exact Z
 exact E.2
lemma Kj(K:zD O V){x:V}(N:x∈K.space):∃s∈K.faces,x∈zA O (s:z V)/\∀t∈K.faces,x∈zA O (t:z V)->s⊆t:=by
 let P:l->Prop:=λ n=>∃s∈K.faces,x∈zA O (s:z V)/\s.card=n
 have E:∃n,P n:=by
  obtain⟨s,C,D⟩:=zB.mp N;exact⟨s.card,s,C,D,rfl⟩
 obtain⟨s,C,D,L⟩:=lz E;refine⟨s,C,D,λ t Z YA=>?_⟩
 have B:x∈zA O ((s∩t:w V):z V):=by
  rw[qy,←K.convexHull_inter_convexHull C Z];exact⟨D,YA⟩
 have G:(s∩t).Nonempty:=zo.mp (ze.mp ⟨x,B⟩)
 have J:=K.down_closed C q8 G
 have F:s.card<=(s∩t).card:=by
  rw[L];exact lA E ⟨s∩t,J,B,rfl⟩
 have M:s∩t=s:=zv q8 F;exact M▸xY
section
omit [zH V] [zT O V] in
lemma Ek(s:w V)(P:z V):((s.filter (·∈P):w V):z V)=(s:z V)∩P:=by ext x;simp
lemma FW{K:zD O V}{P:z V}(D:AR K P){s:w V}(C:s∈K.faces)(B:(zA O (s:z V)∩P).Nonempty):s.filter (·∈P)∈K.faces:=by
 apply K.down_closed C (xT _ _);have E:=D s C;rw[E]at B;rw[←Ek s P]at B;exact zo.mp (ze.mp B)
end
structure Bw(K:zD O V) where
 wa:zD O V
 space_eq:wa.space=K.space
 wd:∀s∈wa.faces,∃t∈K.faces,zA O (s:z V)⊆zA O (t:z V)
 we:∀s∈K.faces,AR wa (zA O (s:z V))
 finite:∀s∈K.faces,(Ay wa (zA O (s:z V))).faces.Finite
lemma N8(K:zD O V){t:w V}(F:t∈K.faces):AR K (zA O (t:z V)):=by
 intro s E
 have G:(s:z V)∩zA O (t:z V)=(s:z V)∩t:=by
  ext x;constructor
  ·rintro⟨B,C⟩
   have D:x∈K.vertices:=K.down_closed E (xV.mpr B)
    (kB _)
   exact⟨B,(K.vertex_mem_convexHull_iff D F).mp C⟩
  ·rintro⟨B,C⟩;exact⟨B,zW O _ C⟩
 rw[G,K.convexHull_inter_convexHull E F]
lemma N9(K:zD O V){t:w V}(C:t∈K.faces):(Ay K (zA O (t:z V))).faces.Finite:=by apply(t.powerset.finite_toSet).subset;intro s B;apply qz.mpr;apply(K.face_subset_face_iff B.1 C).mp;exact qL B.2 (zc O _)
namespace Bw
variable{K:zD O V}
def Ev(K:zD O V):Bw K where
 wa:=K
 space_eq:=rfl
 wd:=λ s hs=>⟨s,hs,uw⟩
 we:=λ _ hs=>N8 K hs
 finite:=λ _ hs=>N9 K hs
lemma marked(T:Bw K){s:w V}(C:s∈K.faces):Ak T.wa (zA O (s:z V)):=by
 intro x D;have B:x∈T.wa.space:=T.space_eq.symm▸K.convexHull_subset_space C D;obtain⟨t,F,E⟩:=zB.mp B;have J:=T.we s C t F
 have G:x∈zA O ((t:z V)∩zA O (s:z V)):=by
  rw[←J];exact⟨E,D⟩
 let u:=t.filter (·∈zA O (s:z V));have L:u∈T.wa.faces:=FW (T.we s C) F ⟨x,E,D⟩;refine⟨u,L,?_,?_⟩
 ·simpa only[u,Ek]using G
 ·apply qL
  ·intro y M;exact(zU.mp M).2
  ·exact zc O _
end Bw
structure AW(X:Type*)[zJ X]
  (K:zD O V) where
 val:X->Bw K
 wf:∀s∈K.faces,z9
  (λ x=>(Ay (val x).wa (zA O (s:z V))).faces)
end
section
variable{V X:Type*}[zH V][zT O V][zJ X][zf X]{K:zD O V}
namespace AW
lemma Q1(T:AW X K)(s:w V)(B:s∈K.faces):(⋃ x,(Ay (T.1 x).wa (zA O (s:z V))).faces).Finite:=by
 let f:=λ x=>(Ay (T.1 x).wa (zA O (s:z V))).faces;have C:(zr f).Finite:=(T.wf s B).range_finite
 have D:(⋃ F∈zr f,F).Finite:=C.biUnion (by
  rintro F ⟨x,rfl⟩;exact(T.1 x).finite s B)
 apply D.subset;intro u E;obtain⟨x,G⟩:=z0.mp E;exact qR.mpr ⟨f x,⟨x,rfl⟩,G⟩
lemma O0(T:AW X K)(D:K.faces.Countable):(⋃ x,(T.1 x).wa.faces).Countable:=by
 have E:(⋃ s∈K.faces,⋃ x,(Ay (T.1 x).wa (zA O (s:z V))).faces).Countable:=D.biUnion (λ s Z=>(T.Q1 s Z).countable)
 apply E.mono;intro u F;obtain⟨x,C⟩:=z0.mp F;obtain⟨s,Z,B⟩:=(T.1 x).wd u C
 exact qR.mpr ⟨s,Z,z0.mpr
  ⟨x,C,(zW O _).trans B⟩⟩
lemma Hp(T:AW X K)(C:K.faces.Countable):(⋃ x,(T.1 x).wa.vertices).Countable:=by
 have D:(⋃ s∈(⋃ x,(T.1 x).wa.faces),(s:z V)).Countable:=(T.O0 C).biUnion (λ s _=>s.countable_toSet)
 apply D.mono;intro y E;obtain⟨x,B⟩:=z0.mp E;exact qR.mpr ⟨{y},z0.mpr ⟨x,B⟩,by simp⟩
end AW
end
section
variable{V X:Type*}[zH V][zT O V][zJ X]{K:zD O V}
def BB(L K:zD O V):Prop:=∃S:Bw K,S.wa=L
lemma LF(K:zD O V):BB K K:=⟨Bw.Ev K,rfl⟩
structure A1(T:AW X K) where
 val:X->z V
 marked:∀x,Ak (T.1 x).wa (val x)
 wf:∀s∈K.faces,z9 (λ x=>
  (Ay (CM (T.1 x).wa (val x))
   (zA O (s:z V))).faces)
def Ee(Z:V->V->O)(P:z V)(R:O):Prop:=∀C:z V,vV C->C⊆P->∀p∈C,∀q∈C,Z p q<=R
def Dz(T S:zD O V)(P Z:z V):Prop:=∀F∈T.faces,zA O (F:z V)⊆P->∀E∈S.faces,zA O (E:z V)⊆zA O (F:z V)∩Z->E.card<F.card
structure CA(ρ:V->V->O)(R:O)
  (T:AW X K) (P:A1 T) where
 next:AW X K
 Bg:∀x,BB (next.1 x).wa (T.1 x).wa
 wg:∀x,Ak (next.1 x).wa (P.1 x)
 zero:A1 next
 subset:∀x,zero.1 x⊆P.1 x
 wh:∀x,Dz (T.1 x).wa (next.1 x).wa (P.1 x) (zero.1 x)
 wi:∀x,Ee ρ (P.1 x \ zero.1 x) (2*R)
end
section
variable{V:Type*}[zH V][zT O V]
namespace Bw
variable{K:zD O V}(S:Bw K)
lemma Ds{P:z V}(B:Ak K P):Ak S.wa P:=B.UF (λ _ Z=>S.marked Z)
lemma NJ{P:z V}(B:AR K P){s:w V}(C:s∈S.wa.faces)(J:(s:z V)⊆P):∃t∈K.faces,(t:z V)⊆P/\zA O (s:z V)⊆zA O (t:z V):=by
 obtain⟨t,D,G⟩:=S.wd s C;have E:=x3 ((zW O _).trans G) J;have F:=(S.wa.nonempty_of_mem_faces C).to_set.mono E;refine⟨t.filter (·∈P),FW B D F,?_,?_⟩
 ·intro x L;exact(zU.mp L).2
 ·apply qL _ (zc O _);simpa only[Ek]using(B t D▸E)
lemma Ue{P:z V}(F:AR K P):AR S.wa P:=by
 intro s J;obtain⟨t,L,B⟩:=S.wd s J;by_cases D:(zA O (t:z V)∩P).Nonempty
 ·let u:=t.filter (·∈P);have N:u∈K.faces:=FW F L D
  have G:zA O (u:z V)=zA O (t:z V)∩P:=by
   simpa only[u,Ek]using(F t L).symm
  have M:=S.we u N s J
  have C:zA O (s:z V)∩zA O (u:z V)=
    zA O (s:z V)∩P:=by
   rw[G,←xK,qq.mpr B]
  have E:(s:z V)∩zA O (u:z V)=(s:z V)∩P:=by
   rw[G,←xK,qq.mpr ((zW O _).trans B)]
  simpa only[C,E]using M
 ·have C:zA O (s:z V)∩P=∅:=qm.mpr (λ x Z=>D ⟨x,B Z.1,Z.2⟩)
  have E:(s:z V)∩P=∅:=qm.mpr
   (λ x Z=>D ⟨x,B (zW O _ Z.1),Z.2⟩)
  rw[C,E,n4]
lemma Q5{P:z V}(E:AR K P)(F:(Ay K P).faces.Finite):(Ay S.wa P).faces.Finite:=by
 have G:(⋃ t∈(Ay K P).faces,(Ay S.wa (zA O (t:z V))).faces).Finite:=F.biUnion (λ t Z=>S.finite t Z.1)
 apply G.subset;intro s B;obtain⟨t,Z,D,C⟩:=S.NJ E B.1 B.2;exact qR.mpr ⟨t,⟨Z,D⟩,B.1,(zW O _).trans C⟩
def trans{L:zD O V}(T:Bw L)
  (h:T.wa=K):Bw L where
 wa:=S.wa
 space_eq:=S.space_eq.trans (h▸T.space_eq)
 wd:=by
  intro s B;obtain⟨t,E,D⟩:=S.wd s B;obtain⟨u,F,C⟩:=T.wd t (h.symm▸E);exact⟨u,F,D.trans C⟩
 we:=λ s B=>S.Ue (h▸T.we s B)
 finite:=λ s B=>S.Q5 (h▸T.we s B) (h▸T.finite s B)
end Bw
lemma BB.trans{K L M:zD O V}(C:BB M L)(B:BB L K):BB M K:=by obtain⟨S,rfl⟩:=C;obtain⟨T,D⟩:=B;exact⟨S.trans T D,rfl⟩
lemma BB.Ds{K L:zD O V}(h:BB L K){P:z V}(B:Ak K P):Ak L P:=by obtain⟨S,rfl⟩:=h;exact S.Ds B
lemma Bw.Fm{K:zD O V}(S:Bw K){P:z V}(T:Ak K P){E:w V}(B:E∈S.wa.faces)(Q:zA O (E:z V)⊆P):∃F∈K.faces,zA O (F:z V)⊆P/\zA O (E:z V)⊆zA O (F:z V):=by
 let c:O:=(E.card:O)⁻¹
 have J:0<c:=bC.mpr (xL.mpr
  (S.wa.nonempty_of_mem_faces B).card_pos)
 have L:∑x∈E,c=1:=by
  simp only[x6,uH];exact kq (x0 (bC.mp J))
 have N:=Aa.E9 E (λ _ _=>J.le) L;obtain⟨F,M,G,R⟩:=T _ (Q N);let A:=E.filter (·∈zA O (F:z V))
 have D:(∑x∈E,c•x)∈zA O (A:z V):=by
  simpa only[A,Ek]using(S.we F M E B ▸
   (show(∑x∈E,c•x)∈zA O (E:z V)∩zA O (F:z V) from⟨N,G⟩))
 have C:=Aa.Ln (S.wa.indep B)
  (xT _ _) (λ _=>c) (λ _ _=>J) L D
 refine⟨F,M,R,qL ?_ (zc O _)⟩;intro x U;exact(zU.mp (C U)).2
structure A7(K:zD O V)(n:l) where
 T:l->zD O V
 Z:l->z V
 top:T n=K
 top_space:Z n=K.space
 marked:∀i,i<=n->Ak (T i) (Z i)
 Bg:∀i,i<n->BB (T i) (T (i+1))
 wl:∀i,i<n->Z i⊆Z (i+1)
 drop:∀i,i<n->Dz (T (i+1)) (T i) (Z (i+1)) (Z i)
namespace A7
variable{K:zD O V}{n:l}(Q:A7 K n)
lemma Ey{j i:l}(B:j<= i)(C:i<=n):BB (Q.T j) (Q.T i):=by
 induction i,B using kC with
 | base=>exact LF _
 | succ i B Z=>exact Z (by omega) |>.trans (Q.Bg i (by omega))
lemma subset{j i:l}(B:j<= i)(C:i<=n):Q.Z j⊆Q.Z i:=by
 induction i,B using kC with
 | base=>exact uw
 | succ i B U=>exact(U (by omega)).trans (Q.wl i (by omega))
lemma KN{j i:l}(b:j<= i)(J:i<=n)
  {F:w V} (R:F∈(Q.T i).faces) (_hFZ:zA O (F:z V)⊆Q.Z i)
  {E:w V} (D:E∈(Q.T j).faces)
  (C:zA O (E:z V)⊆zA O (F:z V)∩Q.Z j):
  E.card+(i-j)<=F.card:=by
 generalize A:i-j=d;induction d using Nat.strong_induction_on generalizing j E with
 | h d I=>
  by_cases M:j=i
  ·subst j
   have K:=(Q.T i).indep D |>.card_le_card_of_subset_affineSpan
    ((zW O _).trans ((C.trans zb).trans
     (qC _)))
   have:d=0:=by simpa using A.symm
   simpa[this]using K
  ·have c:j < i:=by omega
   obtain⟨S,X⟩:=Q.Bg j (by omega)
   obtain⟨W,Y⟩:=Q.Ey (show j+1<= i by omega) J
   have a:Ak (Q.T (j+1)) (zA O (F:z V)∩Q.Z (j+1)):=
    (Y▸W.marked R).inter (Q.marked (j+1) (by omega))
   have P:zA O (E:z V)⊆
     zA O (F:z V)∩Q.Z (j+1):=x3 (C.trans zb)
     ((C.trans q0).trans (Q.wl j (by omega)))
   obtain⟨U,L,B,G⟩:=S.Fm a (X.symm▸D) P
   have K:=Q.drop j (by omega) U L (B.trans q0)
    E D (x3 G (C.trans q0))
   have N:=I (i-(j+1)) (by omega) (show j+1<= i by omega) L B rfl
   omega
lemma C3(M:∀F∈K.faces,F.card<=n+1){i:l}(G:i<=n){E:w V}(D:E∈(Q.T i).faces)(B:zA O (E:z V)⊆Q.Z i):E.card<= i+1:=by
 obtain⟨S,N⟩:=Q.Ey G bA;obtain⟨F,C,J⟩:=S.wd E (N.symm▸D)
 have L:zA O (F:z V)⊆Q.Z n:=by
  rw[Q.top_space];exact K.convexHull_subset_space (Q.top▸C)
 have P:=Q.KN G bA C L D (x3 J B);have R:=M F (Q.top▸C);omega
lemma Hd{i:l}(D:i<=n){U:V}(N:U∈Q.Z 0){F:w V}(C:F∈(Q.T i).faces)(K:zA O (F:z V)⊆Q.Z i)(J:U∈zA O (F:z V)):i+1<=F.card:=by
 obtain⟨S,L⟩:=Q.Ey (x8 i) D
 have M:Ak (Q.T 0) (zA O (F:z V)∩Q.Z 0):=(L▸S.marked C).inter (Q.marked 0 (x8 n))
 obtain⟨E,B,_,G⟩:=M U ⟨J,N⟩;have P:=Q.KN (x8 i) D C K B G;have R:=(Q.T 0).nonempty_of_mem_faces B |>.card_pos;omega
end A7
section
variable{K S T:zD O V}
lemma Ak.Oy{P:z V}(L:Ak K P){F:w V}(J:F∈K.faces)(R:V->O)(N:∀x∈F,0<R x)(D:∑x∈F,R x=1)(M:(∑x∈F,R x•x)∈P):zA O (F:z V)⊆P:=by obtain⟨E,G,B,C⟩:=L _ M;exact(zn (Aa.GN K J G R N D B)).trans C
lemma Ak.Kp{I:Type*}{P:I->z V}(G:∀i,Ak K (P i)){F:w V}(B:F∈K.faces)(C:zA O (F:z V)⊆⋃ i,P i):∃i,zA O (F:z V)⊆P i:=by
 let c:O:=(F.card:O)⁻¹;have D:0<c:=bC.mpr (xL.mpr (K.nonempty_of_mem_faces B).card_pos)
 have E:∑x∈F,c=1:=by simp[c,x0 (xL.mpr
  (K.nonempty_of_mem_faces B).card_pos:(0:O) < F.card)]
 obtain⟨i,J⟩:=z0.mp (C (Aa.E9 F
  (λ _ _=>D.le) E))
 exact⟨i,(G i).Oy B _ (λ _ _=>D) E J⟩
lemma Dz.refine{P Z:z V}(h:Dz T S P Z)(X:Ak S Z){L:zD O V}(W:BB L S)(G:BB S T):Dz T L P Z:=by
 obtain⟨A,rfl⟩:=W;obtain⟨B,rfl⟩:=G;intro F K R E J M
 have Y:Ak B.wa (zA O (F:z V)∩Z):=(B.marked K).inter X
 obtain⟨C,U,Q,D⟩:=A.Fm Y J M
 have N:E.card<=C.card:=(A.wa.indep J).card_le_card_of_subset_affineSpan
  ((zW O _).trans (D.trans (qC _)))
 exact jV N (h F K R C U Q)
end
variable{K:zD O V}
lemma Ak.KH{I:Type*}{P:z V}{Q:I->z V}(J:Ak K P)(S:∀i,Ak K (K.space∩Q i)):Ak K (P∩⋂ i,Q i):=by intro x C;obtain⟨F,R,L,M⟩:=Kj K (J.subset_space C.1);obtain⟨E,D,B,N⟩:=J _ C.1;refine⟨F,R,L,λ y Z=>⟨N (zn (M E D B) Z),?_⟩⟩;apply xI.mpr;intro i;obtain⟨E,D,B,G⟩:=S i _ ⟨J.subset_space C.1,xI.mp C.2 i⟩;exact(G (zn (M E D B) Z)).2
namespace CY
variable{J:Type*}(d:CY V J)
def Hj(P:z V)(A:w J):z V:=P∩{x | ∀j∈A,d.form j x<=d.level j}
def CT(P:z V)(A:w J):z V:=d.Hj P A∩{x | ∃j∈A,d.form j x=d.level j}
end CY
end
section
open scoped Topology
section
variable{V X:Type*}[zH V][zT O V][zJ X]{K:zD O V}
namespace A1
lemma GJ{T:AW X K}(P:A1 T)(s:w V)(C:s∈K.faces):z9 (λ x=>P.1 x∩zA O (s:z V)):=by
 let U:z (w V)->z V:=λ A=>⋃ t∈A,zA O (t:z V)
 have D (x:X):P.1 x∩zA O (s:z V)=U
   ((Ay (CM (T.1 x).wa (P.1 x))
    (zA O (s:z V))).faces):=by
  have B:=FX
   (CM (T.1 x).wa (P.1 x)) (zA O (s:z V))
   (λ t Z=>(T.1 x).we s C t Z.1)
  rw[(P.marked x).LL]at B;exact B.symm
 simp_rw [D]
 exact(P.wf s C).comp U
def ofSets(T:AW X K)(P:X->z V)
  (B:∀x,Ak (T.1 x).wa (P x))
  (D:∀s∈K.faces,z9 (λ x=>P x∩zA O (s:z V))):A1 T where
 val:=P
 marked:=B
 wf:=by
  intro s G
  let F:z (w V)->z V->z (w V):=λ A Q=>{t|t∈A/\zA O (t:z V)⊆Q}
  have J (x:X):(Ay (CM (T.1 x).wa (P x))
     (zA O (s:z V))).faces=F
    ((Ay (T.1 x).wa (zA O (s:z V))).faces)
    (P x∩zA O (s:z V)):=by
   ext t
   change((t∈(T.1 x).wa.faces/\zA O (t:z V)⊆P x)/\(t:z V)⊆zA O (s:z V))↔
    ((t∈(T.1 x).wa.faces/\(t:z V)⊆zA O (s:z V))/\zA O (t:z V)⊆P x∩zA O (s:z V))
   constructor
   ·rintro⟨⟨E,B⟩,C⟩;exact⟨⟨E,C⟩,x3 B (qL C (zc _ _))⟩
   ·rintro⟨⟨E,C⟩,B⟩;exact⟨⟨E,λ _ hy=>(B hy).1⟩,C⟩
  simp_rw [J]
  exact(T.wf s G).comp₂ (D s G) F
def refine{T S:AW X K}(P:A1 T)(B:∀x,BB (S.1 x).wa (T.1 x).wa):A1 S:=ofSets S P.1 (λ x=>by obtain⟨W,C⟩:=B x;rw[←C];exact W.Ds (P.marked x)) P.GJ
omit [zH V] [zT O V] in
lemma KW{I:Type*}(A:I->z V)(B:I->z X)(K:∀i,vU (B i))(Q:z V)(L:{i|(A i∩Q).Nonempty}.Finite):z9 (λ x=>(⋃ i,if x∈B i then A i else ∅)∩Q):=by
 apply(jW _).mpr;intro x
 have M (i:I):∀ᶠ y in 𝓝 x,(y∈B i↔x∈B i):=by
  by_cases J:x∈B i
  ·exact rV ((K i).2.mem_nhds J) (by intro y G;exact⟨λ _=>J,λ _=>G⟩)
  ·exact rV ((K i).1.isOpen_compl.mem_nhds J)
    (by intro y G;exact⟨λ h=>uy (G h),λ h=>uy (J h)⟩)
 filter_upwards [L.eventually_all.mpr (λ i _=>M i)] with y G;ext p;simp only[qU,z0];constructor
 ·rintro⟨⟨i,F⟩,C⟩;by_cases E:y∈B i
  ·simp only[E,xN]at F;have D:=(G i ⟨p,F,C⟩).mp E;exact⟨⟨i,by simpa only[D,xN]using F⟩,C⟩
  ·simp only[E,x2,xB]at F
 ·rintro⟨⟨i,F⟩,C⟩;by_cases D:x∈B i
  ·simp only[D,xN]at F;have E:=(G i ⟨p,F,C⟩).mpr D;exact⟨⟨i,by simpa only[E,xN]using F⟩,C⟩
  ·simp only[D,x2,xB]at F
end A1
end
variable{V X I:Type*}[zH V][zT O V][zJ X]{K:zD O V}
def CD(A:I->z V)(B:I->z X)(x:X):z V:=⋃ i,if x∈B i then A i else ∅
def Cw(P Z:z V)(U S:I->z V)(B:I->z X)(x:X):z V:=(Z \ CD U B x)∪(P∩CD S B x)
omit [zJ X] in
lemma MM(T:zD O V)(A:I->z V)(C:∀i,Ak T (A i))(B:I->z X)(x:X):Ak T (CD A B x):=by
 apply Ak.iUnion;intro i
 split_ifs
 ·exact C i
 ·intro p D;exact D.elim
omit [zJ X] in
lemma Pm(T:zD O V){Z:z V}(L:Ak T Z)(U:I->z V)(K:∀i,Ak T (T.space \ U i))(B:I->z X)(x:X):Ak T (Z \ CD U B x):=by
 have M:=L.KH (I:=I)
  (Q:=λ i=>if x∈B i then (U i)ᶜ else uP) (by
   intro i
   split_ifs
   ·exact K i
   ·simpa only[Set.inter_univ]using KM T)
 convert M using 1;ext p
 simp only[jX,CD,z0,qU,xI]
 constructor
 ·rintro⟨G,C⟩;refine⟨G,λ i=>?_⟩;by_cases D:x∈B i
  ·simp only[D,xN,Set.mem_compl_iff];intro J;exact C ⟨i,by simpa only[D,xN]using J⟩
  ·simp only[D,x2,jY]
 ·rintro⟨G,C⟩;refine⟨G,λ⟨i,D⟩=>?_⟩;have E:=C i
  by_cases F:x∈B i
  ·simp only[F,xN]at D E;exact E D
  ·simp only[F,x2,xB]at D
omit [zJ X] in
lemma UK(T:zD O V){P Z:z V}(C:Ak T P)(F:Ak T Z)(U S:I->z V)(E:∀i,Ak T (T.space \ U i))(D:∀i,Ak T (S i))(B:I->z X)(x:X):Ak T (Cw P Z U S B x):=by
 exact(Pm T F U E B x).union
  (C.inter (MM T S D B x))
omit [zH V] [zT O V] [zJ X] in
lemma UM{P Z:z V}(C:Z⊆P)(U S:I->z V)(B:I->z X)(x:X):Cw P Z U S B x⊆P:=by intro p D;exact D.elim (λ h=>C h.1) (λ h=>h.1)
namespace A1
def UJ{T:AW X K}(P Z:A1 T)(U S:I->z V)(B:I->z X)(J:∀i,vU (B i))(N:∀x i,Ak (T.1 x).wa ((T.1 x).wa.space \ U i))(M:∀x i,Ak (T.1 x).wa (S i))(D:∀s∈K.faces,{i|(U i∩zA O (s:z V)).Nonempty}.Finite)(C:∀s∈K.faces,{i|(S i∩zA O (s:z V)).Nonempty}.Finite):A1 T:=ofSets T (λ x=>Cw (P.1 x) (Z.1 x) U S B x) (λ x=>UK (T.1 x).wa (P.marked x) (Z.marked x) U S (N x) (M x) B x) (by
  intro s E;let Q:=zA O (s:z V);have R:=Z.GJ s E;have L:=P.GJ s E;have G:=KW U B J Q (D s E);have F:=KW S B J Q (C s E);have W:=(R.comp₂ G Set.diff).comp₂ (L.comp₂ F Set.inter) Set.union
  convert W using 1;ext x p
  change(((p∈Z.1 x/\p∉CD U B x)\/
   (p∈P.1 x/\p∈CD S B x))/\p∈Q)↔
   (((p∈Z.1 x/\p∈Q)/\¬(p∈CD U B x/\p∈Q))\/
    ((p∈P.1 x/\p∈Q)/\(p∈CD S B x/\p∈Q)))
  tauto)
end A1
end
open scoped Topology
variable{V X I J:Type*}[zH V][zT O V][zJ X]{K:zD O V}
lemma VH(Z:V->V->O)(P:z V)(T:P⊆K.space)(f:I->V->O)(t R:O)(Q:∀i,jk (f i) K.space)(N:∀p∈K.space,∃i,f i p<t)(B:∀i p,p∈K.space->∀q,q∈K.space->Z p q<=f i p+f i q)(X:t<=R):Ee Z (P \ (P∩⋃ i,{p|f i p=t})) (2*R):=by
 intro C S E p G q L;have D:C⊆K.space:=λ y A=>T (E A).1;obtain⟨i,F⟩:=N p (D G)
 have W:f i q<t:=by
  by_contra U
  obtain⟨Y,M,J⟩:=S.intermediate_value G L ((Q i).mono D)
   ⟨F.le,xl U⟩
  exact(E M).2 ⟨(E M).1,z0.mpr ⟨i,J⟩⟩
 exact(B i p (D G) q (D L)).trans (by linarith)
end Af
section
structure Ac(Y:Type*) where
 coeff:yY Y
 wj:∀y,0<=coeff y
 wk:coeff.sum (λ _ r=>r)=1
namespace Ac
variable{Y:Type*}
lemma DK{p q:Ac Y}(h:p.coeff=q.coeff):p=q:=by cases p;cases q;cases h;rfl
def AC(p:Ac Y)(f:Y->O):O:=p.coeff.sum λ y r=>r*f y
lemma Gn(p:Ac Y)(c:O):p.AC (λ _=>c)=c:=by unfold AC qX at*;rw[←xp,show(∑y∈p.coeff.support,p.coeff y)=1 from p.wk,qo]
lemma Qh(p:Ac Y)(f g:Y->O):p.AC (λ y=>f y-g y)=p.AC f-p.AC g:=by simp[AC,qX,kD,qT]
lemma Km(p:Ac Y)(f:Y->O):p.AC (-f)=- p.AC f:=by simp[AC,qX]
lemma Kl(p:Ac Y){f g:Y->O}(h:∀y,f y<=g y):p.AC f<=p.AC g:=by exact qQ λ y _=>zj (h y) (p.wj y)
lemma Qg(p:Ac Y){f:Y->O}(h:∀y,0<=f y):0<=p.AC f:=by exact v5 λ y _=>xG (p.wj y) (h y)
lemma I2(p:Ac Y)(f:Y->O):
  |p.AC f|<=p.AC (λ y=>|f y|):=by
 unfold AC qX
 calc
  |∑y∈p.coeff.support,p.coeff y*f y|
   <=∑y∈p.coeff.support,|p.coeff y*f y|:=Finset.abs_sum_le_sum_abs _ _
  _=∑y∈p.coeff.support,p.coeff y*|f y|:=by
   congr 1;funext y;rw[abs_mul,kE (p.wj y)]
def AS(p q:Ac Y)(f:Y->O):O:=p.AC f-q.AC f
lemma Ky(p q:Ac Y)(c:O):p.AS q (λ _=>c)=0:=by simp[AS,Gn]
lemma Rw(p q:Ac Y)(f:Y->O)(c:O):p.AS q (λ y=>f y-c)=p.AS q f:=by simp only[AS,Qh,Gn];ring
lemma gap_neg(p q:Ac Y)(f:Y->O):p.AS q (-f)=-p.AS q f:=by simp only[AS,Km];ring
lemma Rx(p q r:Ac Y)(f:Y->O):p.AS r f=p.AS q f+q.AS r f:=by simp only[AS];ring
lemma CH(p:Ac Y):p.coeff.support.Nonempty:=by
 by_contra h;have B:=qS.mp h
 have D:p.coeff=0:=Finsupp.support_eq_empty.mp B;have C:=p.wk;simp[D]at C
lemma Rv[zw Y](p q:Ac Y)
  (f:Y->O) (B:qx 1 f) (oZ:Y):
  |p.AS q f|<=p.AC (λ y=>dist y oZ)+
   q.AC (λ y=>dist y oZ):=by
 rw[←Rw p q f (f oZ)];unfold AS
 calc
  |p.AC (λ y=>f y-f oZ)-q.AC (λ y=>f y-f oZ)|
   <=|p.AC (λ y=>f y-f oZ)|+
    |q.AC (λ y=>f y-f oZ)|:=abs_sub _ _
  _<=p.AC (λ y=>dist y oZ)+q.AC (λ y=>dist y oZ):=by
   apply vR
   ·apply(p.I2 _).trans;apply p.Kl;intro y;simpa only[vh,NNReal.coe_one,qo]using B.dist_le_mul y oZ
   ·apply(q.I2 _).trans;apply q.Kl;intro y;simpa only[vh,NNReal.coe_one,qo]using B.dist_le_mul y oZ
def Bi[zw Y](p q:Ac Y):O:=jg {r:O | ∃f:Y->O,qx 1 f/\p.AS q f=r}
lemma Ub[zw Y](p q:Ac Y):{r:O | ∃f:Y->O,qx 1 f/\p.AS q f=r}.Nonempty:=by
 refine⟨0,λ _=>0,(LipschitzWith.const 0).weaken (by norm_num),?_⟩
 exact Ky p q 0
lemma Ua[zw Y](p q:Ac Y):BddAbove {r:O | ∃f:Y->O,qx 1 f/\p.AS q f=r}:=by obtain⟨oZ,_⟩:=p.CH;refine⟨p.AC (λ y=>dist y oZ)+q.AC (λ y=>dist y oZ),?_⟩;rintro r ⟨f,B,rfl⟩;exact(b7 _).trans (Rv p q f B oZ)
lemma DL[zw Y](p q:Ac Y)(f:Y->O)(B:qx 1 f):p.AS q f<=p.Bi q:=le_csSup (Ua p q) ⟨f,B,rfl⟩
lemma I3[zw Y](p q:Ac Y)(f:Y->O)(B:qx 1 f):|p.AS q f|<=p.Bi q:=by
 apply bD.mpr;constructor
 ·have h:=DL p q (-f) B.neg;rw[gap_neg]at h;linarith
 ·exact DL p q f B
lemma WA[zw Y](p q:Ac Y):0<=p.Bi q:=by simpa[Ky]using DL p q (λ _=>0) ((LipschitzWith.const 0).weaken (by norm_num))
lemma F5[zw Y](p q:Ac Y)(b:O)(h:∀f:Y->O,qx 1 f->p.AS q f<=b):p.Bi q<=b:=by apply csSup_le (Ub p q);rintro r ⟨f,B,rfl⟩;exact h f B
lemma IG[zw Y](p:Ac Y):p.Bi p=0:=by apply qt _ (WA p p);apply F5;intro f _;simp[AS]
lemma WC[zw Y](p q r:Ac Y):p.Bi r<=p.Bi q+q.Bi r:=by apply F5;intro f B;rw[Rx p q r f];exact vR (DL p q f B) (DL q r f B)
lemma Wy[zw Y](p q:Ac Y):p.Bi q=q.Bi p:=by
 suffices ∀p q:Ac Y,p.Bi q<=q.Bi p from
  qt (this p q) (this q p)
 intro p q;apply F5;intro f B;have h:=DL q p (-f) B.neg;simp only[AS,Km]at*;linarith
lemma Qi[zR Y](p:Ac Y)(v:Y):p.AC (λ y=>if y=v then (1:O) else 0)=p.coeff v:=by
 simp only[AC,qX,kF,vK,x7,lB]
 split_ifs with h
 ·rfl
 ·exact(qD.mp h).symm
lemma OQ[zt Y](p q:Ac Y)(B:∀y R:Y,y≠R->1<=dist y R)(v:Y):|p.coeff v-q.coeff v|<=p.Bi q:=by
 let f:Y->O:=λ y=>if y=v then 1 else 0
 have E:qx 1 f:=by
  apply LipschitzWith.of_dist_le_mul;intro y R;simp only[NNReal.coe_one,qo];by_cases C:y=v <;> by_cases D:R=v
  ·simp[f,C,D]
  ·simpa[f,C,D]using B y R (λ h=>D (h▸C))
  ·simpa[f,C,D]using B y R (λ h=>C (h.symm▸D))
  ·simp[f,C,D]
 simpa only[AS,f,Qi]using I3 p q f E
lemma Wz[zt Y](p q:Ac Y)(B:∀y R:Y,y≠R->1<=dist y R):p.Bi q=0↔p=q:=by
 constructor
 ·intro h;apply DK;ext v;have C:=OQ p q B v;rw[h]at C;exact xu.mp (abs_eq_zero.mp (qt C (b6 _)))
 ·rintro rfl;exact IG _
lemma Qf(p:Ac Y)(f:Y->O)(B:∀y∈p.coeff.support,f y=0):p.AC f=0:=by
 unfold AC qX;exact xq λ y Z=>by change p.coeff y*f y=0;rw[B y Z,x7]
lemma P8(p:Ac Y)(f:Y->O):∃y∈p.coeff.support,f y<=p.AC f:=by
 by_contra! h
 have C:p.AC (λ _=>p.AC f) < p.AC f:=by
  unfold AC qX;apply Finset.sum_lt_sum
  ·intro y B
   exact(n5 (h y B)
    (q4 (p.wj y) (Ne.symm (qB.mp B)))).le
  ·obtain⟨y,B⟩:=p.CH
   exact⟨y,B,n5 (h y B)
    (q4 (p.wj y) (Ne.symm (qB.mp B)))⟩
 rw[Gn]at C;exact(bb _ C)
lemma Qe[zt Y](c p:Ac Y):p.AC (λ y=>jZ y (c.coeff.support:z Y))<=c.Bi p:=by
 have B:c.AC (λ y=>jZ y (c.coeff.support:z Y))=0:=by
  apply Qf;intro y D;exact Metric.infDist_zero_of_mem D
 have C:0<=p.AC (λ y=>jZ y (c.coeff.support:z Y)):=p.Qg λ _=>Metric.infDist_nonneg
 have h:=I3 c p
  (λ y=>jZ y (c.coeff.support:z Y))
  (Metric.lipschitz_infDist_pt _)
 simpa only[AS,B,n6,abs_neg,kE C]using h
lemma P9[zt Y](c p:Ac Y):∃a∈c.coeff.support,∃v∈p.coeff.support,dist a v<=c.Bi p:=by
 obtain⟨v,E,C⟩:=P8 p
  (λ y=>jZ y (c.coeff.support:z Y))
 obtain⟨a,D,B⟩:=c.coeff.support.finite_toSet.isCompact.exists_infDist_eq_dist
  (by simpa using c.CH) v
 refine⟨a,D,v,E,?_⟩;rw[j0,←B];exact C.trans (Qe c p)
def Aw[zw Y](n:l)(p q:Ac Y):O:=p.Bi q/zg (n:O)
lemma LM[zw Y](n:l)(p q r:Ac Y):Aw n p r<=Aw n p q+Aw n q r:=by unfold Aw;rw[←ku];exact bc (WC p q r) (vg _)
lemma GI[zw Y](n:l)(p q:Ac Y):Aw n p q=Aw n q p:=by rw[Aw,Aw,Wy p q]
lemma L5[zw Y]{n:l}(B:0<n)(p q:Ac Y):zg (n:O)*Aw n p q=p.Bi q:=by
 have C:zg (n:O)≠0:=x0 (Real.sqrt_pos.2 (by exact_mod_cast B))
 unfold Aw;field_simp
lemma Ma[zt Y]{n:l}(B:0<n)(c p:Ac Y):∃a∈c.coeff.support,∃v∈p.coeff.support,dist a v<=zg (n:O)*Aw n c p:=by rw[L5 B];exact P9 c p
end Ac
end
section
open Filter
open scoped Topology
variable{E I:Type*}[z4 E][ud O E][z2 I]
section
variable[zJ E][ut E][nQ E][nR O E][nS O E]
lemma PS{s:z E}(D:vT s)(G:s.Nonempty)(f:E→L[O] O):∃x∈s.extremePoints O,∀y∈s,f y<=f x:=by
 obtain⟨x,J,B⟩:=D.exists_isMaxOn G f.continuous.continuousOn;have C:IsExposed O s {x∈s | ∀y∈s,f y<=f x}:=λ _=>⟨f,rfl⟩;obtain⟨R,F⟩:=(C.isCompact D).extremePoints_nonempty ⟨x,J,B⟩;exact⟨R,C.isExtreme.extremePoints_subset_extremePoints F,F.1.2⟩
end
section
variable{V:Type*}[z2 V][zt V]
def Cu:z (V->O):={R|(∑v,R v)=0/\∀v J,|R v-R J|<=dist v J}
def E3:(V×V) ⊕ Bool->(V->O)→ₗ[O]O
 | .inl (v,J)=>j1 (R:=O) (φ:=λ _:V=>O) v-j1 (R:=O) (φ:=λ _:V=>O) J
 | .inr false=>∑v:V,j1 (R:=O) (φ:=λ _:V=>O) v
 | .inr true=>-∑v:V,j1 (R:=O) (φ:=λ _:V=>O) v
def E2:(V×V) ⊕ Bool->O
 | .inl (v,R)=>dist v R
 | .inr _=>0
lemma T9:(Cu:z (V->O))=Af.As E3 E2:=by
 ext R;constructor
 ·rintro⟨D,B⟩ (⟨v,J⟩ | b)
  ·exact bd (b7 _) (B v J)
  ·cases b <;> simp[E3,E2,D]
 ·intro h;have E:(∑v,R v)<=0:=by simpa[E3,E2]using h (.inr false)
  have C:0<=∑v,R v:=by simpa[E3,E2]using h (.inr true)
  refine⟨qt E C,λ v J=>bD.mpr ⟨?_,?_⟩⟩
  ·have F:R J-R v<=dist v J:=by
    simpa[E3,E2,j0]using h (.inl (J,v))
   linarith
  ·exact h (.inl (v,J))
lemma XG:(0:V->O)∈Cu:=by simp[Cu,be]
lemma R1:kv (Cu:z (V->O)):=by
 have Z:(Cu:z (V->O))=
   {R|(∑v,R v)=0}∩⋂ v,⋂ J,{R | |R v-R J|<=dist v J}:=by
  ext R;simp[Cu]
 rw[Z];apply IsClosed.inter
 ·exact isClosed_eq (by fun_prop) vS
 ·exact b8 λ v=>b8 λ J=>
   nU (by fun_prop) vS
def GV:O:=∑v:V,∑R:V,dist v R
lemma J7(v R:V):dist v R<=GV (V:=V):=by
 apply(jJ (f:=λ Z:V=>dist v Z) (λ _ _=>be) (qE R)).trans
 exact jJ (f:=λ U:V=>∑Z:V,dist U Z)
  (λ _ _=>v5 λ _ _=>be) (qE v)
lemma Lq[vF V]{U:V->O}(C:U∈Cu)(v:V):|U v|<=GV (V:=V):=by
 have E:∃W,U W<=0:=by
  by_contra! h;have B:0 < ∑W,U W:=Finset.sum_pos (λ W _=>h W) zs
  rw[C.1]at B;exact bb 0 B
 have G:∃W,0<=U W:=by
  by_contra! h;have B:∑W,U W<0:=Finset.sum_neg (λ W _=>h W) zs
  rw[C.1]at B;exact bb 0 B
 obtain⟨W,J⟩:=E;obtain⟨R,K⟩:=G;have F:=(C.2 v W).trans (J7 v W);have D:=(C.2 v R).trans (J7 v R);rw[bD]at F D ⊢;constructor <;> linarith
lemma R2[vF V]:vT (Cu:z (V->O)):=by
 apply IsCompact.of_isClosed_subset (s:=lC (λ _:V=>-GV (V:=V))
  (λ _:V=>GV (V:=V))) isCompact_Icc R1
 intro R B;constructor <;> intro v
 ·exact(bD.mp (Lq B v)).1
 ·exact(bD.mp (Lq B v)).2
def Bd:w (V->O):=Af.CS E3 E2
lemma K5(R:V->O):R∈Bd↔R∈(Cu:z (V->O)).extremePoints O:=by rw[Bd,Af.H0,←T9]
lemma Ic(R:V->O)(B:R∈Bd):R∈Cu:=(K5 R).mp B |>.1
lemma Kh[vF V](f:(V->O)→L[O] O):∃R∈Bd,∀k∈Cu,f k<=f R:=by
 simpa only[K5]using
  PS R2 ⟨0,XG⟩ f
def EO(R:V->O)(v:V):O:=R v-(∑J,R J)/zx V
lemma NO[vF V]{R:V->O}(B:qx 1 R):EO R∈Cu:=by
 have C:(zx V:O)≠0:=by exact_mod_cast kG
 constructor
 ·simp only[EO,qT,x6,xU,uH]
  field_simp;ring
 ·intro v J;have h:=B.dist_le_mul v J;simp only[vh,NNReal.coe_one,qo]at h;convert h using 1;unfold EO;congr 1;ring
def FR(k:V->O):(V->O)→L[O] O:=∑v:V,(k v)•ContinuousLinearMap.proj v
omit [zt V] in
lemma Lo(k R:V->O):FR k R=∑v,k v*R v:=by simp[FR]
omit [zt V] in
lemma TO(k R:V->O)(B:∑v,k v=0):FR k (EO R)=FR k R:=by
 simp only[Lo,EO,kD,qT,←xp,B,vO,vP]
end
variable{Y:Type*}[zt Y](S:w Y)
lemma Kf{R:S->O}(F:R∈Cu):∃f:Y->O,qx 1 f/\∀v:S,f v=R v:=by
 let p:Y->O:=λ y=>if h:y∈S then R ⟨y,h⟩ else 0
 have G:n7 1 p (S:z Y):=by
  apply n7.of_dist_le_mul;intro v C J D;change v∈S at C;change J∈S at D
  simpa only[p,B2 C,B2 D,vh,NNReal.coe_one,qo,kH]
   using F.2 ⟨v,C⟩ ⟨J,D⟩
 obtain⟨f,E,B⟩:=G.extend_real;refine⟨f,E,λ v=>?_⟩;have h:=B v.2;simpa[p,v.2,uz]using h
lemma PZ(D:S.Nonempty)(k:S->O)(J:∑v,k v=0):∃R∈(Bd:w (S->O)),(∃f:Y->O,qx 1 f/\∀v:S,f v=R v)/\∀f:Y->O,qx 1 f->(∑v:S,k v*f v)<=∑v:S,k v*R v:=by
 have:vF S:=by
  obtain⟨v,K⟩:=D;exact⟨⟨v,K⟩⟩
 obtain⟨R,B,F⟩:=Kh (FR k);refine⟨R,B,Kf S (Ic R B),?_⟩;intro f G
 have E:qx 1 (λ v:S=>f v):=by
  apply LipschitzWith.of_dist_le_mul;intro v U;simpa only[NNReal.coe_one,qo,kH]using G.dist_le_mul v.1 U.1
 have C:=F (EO (λ v:S=>f v)) (NO E);rw[TO k _ J]at C;simpa only[Lo]using C
end
section
variable{Y:Type*}
private def Ed:(yY Y)→ₗ[O]lp (λ _:Y=>O) 2:=by exact qA O (λ y=>lp.single 2 y 1)
private lemma IM(v:yY Y)(y:Y):Ed v y=v y:=by
 simp only[Ed,qK,qX,lp.coeFn_sum,lp.coeFn_smul,xS,Pi.smul_apply,lp.single_apply]
 simp[Pi.single_apply,uz]
private lemma Xb:zN (Ed (Y:=Y)):=by intro v R h;ext y;simpa only[IM]using vJ (λ f:lp (λ _:Y=>O) 2=>f y) h
scoped instance X5:zH (yY Y):=NormedAddCommGroup.induced _ _ Ed Xb
scoped instance X6:zT O (yY Y):=NormedSpace.induced O _ _ Ed
open scoped Ab.Aa
lemma OR(v:yY Y)(y:Y):‖v y‖<=‖v‖:=by change ‖v y‖<=‖Ed v‖;rw[←IM v y];exact lp.norm_apply_le_norm (by norm_num) _ _
def DY(y:Y):(yY Y)→L[O] O:=(lD y).mkContinuous 1 (λ v=>by simpa using OR v y)
@[simp] lemma OM (y:Y)(v:yY Y):DY y v=v y:=rfl
def Ku(S:w Y)(a:Y->O):(yY Y)→L[O] O:=∑y∈S,a y•DY (y:Y)
@[simp] lemma XV (S:w Y)(a:Y->O)(v:yY Y):Ku S a v=∑y∈S,a y*v y:=by simp[Ku]
end
open scoped Ab.Aa
section
variable{Y Z:Type*}[zR Y][zR Z]
def HE(e:Y ≃ Z):(yY Y) ≃ₗᵢ[O] (Z→₀ O) where
 __:=qH (R:=O) e
 norm_map' v:=by
  change ‖Ed (qH (R:=O) e v)‖=‖Ed v‖;rw[lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num)]
  simp only[IM];congr 1;change(∑' pZ,‖v (e.symm pZ)‖^(2:O))=∑' y,‖v y‖^(2:O);exact e.symm.tsum_eq (λ y:Y=>‖v y‖^(2:O))
end
section
variable{Y:Type*}[zt Y]
namespace Ac
omit [zt Y] in
lemma Hz(p:Ac Y)(S:w Y)(B:p.coeff.support⊆S)(f:Y->O):p.AC f=∑y:S,p.coeff y*f y:=by
 rw[AC,p.coeff.sum_of_support_subset B _ (by intros;simp)]
 exact Finset.sum_subtype S (λ _=>Iff.rfl) _
omit [zt Y] in
lemma IC(p:Ac Y)(S:w Y)(B:p.coeff.support⊆S):∑y:S,p.coeff y=1:=by
 simpa only[vK]using(p.Hz S B (λ _=>1)).symm.trans
  (p.Gn 1)
omit [zt Y] in
lemma HF(c p:Ac Y)(S:w Y)(B:c.coeff.support⊆S)(C:p.coeff.support⊆S)(f:Y->O):c.AS p f=∑y:S,(c.coeff y-p.coeff y)*f y:=by rw[AS,c.Hz S B,p.Hz S C];simp only[bf,qT]
end Ac
def Ej(S:w Y)(c:Ac Y)(R:S->O):O:=∑y:S,c.coeff y*R y
def C1(S:w Y)(c:Ac Y)(n:l)(R:S->O):(yY Y)→L[O] O:=∑y:S,((Ej S c R-R y)/zg n)•DY (y:Y)
omit [zt Y] in
lemma G8(S:w Y)(c:Ac Y)(n:l)(R:S->O)(p:yY Y):C1 S c n R p=∑y:S,((Ej S c R-R y)/zg n)*p y:=by
 simp only[C1,_root_.sum_apply,smul_apply,OM,zl]
omit [zt Y] in
lemma F9(S:w Y)(c p:Ac Y)(B:p.coeff.support⊆S)(n:l)(R:S->O):C1 S c n R p.coeff=(∑y:S,(c.coeff y-p.coeff y)*R y)/zg n:=by
 rw[G8]
 simp_rw [n8,←lE,bf]
 rw[qT,←qi,p.IC S B,vK];simp only[Ej,qT];congr 1;congr 1;apply zX rfl;intro y _;exact uE _ _
lemma Fv(S:w Y)(c p:Ac Y)(C:c.coeff.support⊆S)(B:p.coeff.support⊆S)(n:l):∃R∈(Bd:w (S->O)),Ac.Aw n c p=C1 S c n R p.coeff/\∀Z∈(Bd:w (S->O)),C1 S c n Z p.coeff<=Ac.Aw n c p:=by
 have L:S.Nonempty:=c.CH.mono C;let k:S->O:=λ y=>c.coeff y-p.coeff y
 have N:∑y,k y=0:=by
  simp only[k,qT,c.IC S C,p.IC S B,vM]
 obtain⟨R,P,⟨f,M,E⟩,K⟩:=PZ S L k N
 have U:c.Bi p=∑y:S,k y*R y:=by
  apply qt
  ·apply Ac.F5;intro g F;rw[c.HF p S C B];exact K g F
  ·have D:=c.DL p f M;rw[c.HF p S C B]at D;simpa only[k,E]using D
 refine⟨R,P,?_,?_⟩
 ·rw[Ac.Aw,U,F9 S c p B]
 ·intro Z J;obtain⟨g,F,G⟩:=Kf S (Ic Z J);rw[F9 S c p B,Ac.Aw];apply bc _ (vg _);have D:=c.DL p g F;rw[c.HF p S C B]at D;simpa only[G]using D
end
section
section
variable{Y:Type*}
def DF:(yY Y)→ₗ[O]O:=qA O (λ _:Y=>(1:O))
@[simp] lemma Jz (v:yY Y):DF v=v.sum (λ _ r=>r):=by simp[DF,qK]
@[simp] lemma XL (y:Y)(r:O):DF (z8 y r)=r:=by simp
def AX(s:w Y):z (yY Y):={v|(∀y,0<=v y)/\DF v=1/\v.support⊆s}
lemma OI(s:w Y):ux O (AX s):=by
 intro v C R D a b J K F;refine⟨?_,?_,?_⟩
 ·intro y;change 0<=a*v y+b*R y;exact n9 (xG J (C.1 y)) (xG K (D.1 y))
 ·change DF (a•v+b•R)=1;rw[qb,z6,z6,C.2.1,D.2.1];simpa using F
 ·intro y B;by_contra h;have G:v y=0:=qD.mp (λ B=>h (C.2.2 B));have E:R y=0:=qD.mp (λ B=>h (D.2.2 B));exact(qB.mp B) (by simp[Finsupp.add_apply,vf,G,E])
lemma Vx(s:w Y){y:Y}(B:y∈s):z8 y (1:O)∈AX s:=by
 refine⟨?_,by simp,?_⟩
 ·intro R;simp only[xQ]
  split_ifs <;> norm_num
 ·simpa using xV.mpr B
lemma V4(s:w Y)(v:yY Y)(D:v.support⊆s):∑y∈s,v y•z8 y (1:O)=v:=by
 ext R;simp only[xR,vf,zl,xQ];by_cases C:R∈s
 ·simp[C,uz]
 ·have B:=qD.mp (λ h=>C (D h));simp[C,B,uz]
lemma L7(s:w Y)(v:yY Y)(B:v.support⊆s):∑y∈s,v y=DF v:=by rw[Jz,qX];exact(xd B (λ y _ Z=>qD.mp Z)).symm
lemma CI(s:w Y):zA O ((λ y:Y=>z8 y (1:O)) '' (s:z Y))=AX s:=by
 apply uR
 ·apply qL
  ·rintro _ ⟨y,C,rfl⟩;exact Vx s C
  ·exact OI s
 ·intro v B;rw[←V4 s v B.2.2];apply(zc O _).sum_mem
  ·exact λ y _=>B.1 y
  ·exact(L7 s v B.2.2).trans B.2.1
  ·intro y C;exact zW O _ ⟨y,C,rfl⟩
lemma Ac.Et(p:Ac Y)(s:w Y):p.coeff∈zA O ((λ y:Y=>z8 y (1:O)) '' (s:z Y))↔ p.coeff.support⊆s:=by rw[CI];exact⟨λ h=>h.2.2,λ h=>⟨p.wj,by simpa using p.wk,h⟩⟩
lemma Lr(s:w Y):AX s={v | ∃p:Ac Y,p.coeff=v/\p.coeff.support⊆s}:=by
 ext v;constructor
 ·intro h;exact⟨⟨v,h.1,by simpa using h.2.1⟩,rfl,h.2.2⟩
 ·rintro⟨p,rfl,B⟩;exact⟨p.wj,by simpa using p.wk,B⟩
lemma KA(s:w Y):vT (AX s):=by rw[←CI];exact(s.finite_toSet.image _).isCompact_convexHull O
end
section
variable{Y:Type*}[zR Y]
lemma H7(K:zG Y):(yV K).faces=(λ s:w Y=>s.image (λ y=>z8 y (1:O))) '' K.faces:=rfl
lemma DP(K:zG Y):(yV K).space={v | ∃p:Ac Y,p.coeff=v/\p.coeff.support∈K.faces}:=by
 ext v;rw[zB];constructor
 ·rintro⟨s,D,E⟩;rw[H7]at D;obtain⟨t,F,rfl⟩:=D;rw[za,CI,Lr]at E;obtain⟨p,B,C⟩:=E;exact⟨p,B,(K.isRelLowerSet_faces F).2 C p.CH⟩
 ·rintro⟨p,rfl,B⟩;refine⟨p.coeff.support.image (λ y=>z8 y (1:O)),?_,?_⟩
  ·exact⟨p.coeff.support,B,rfl⟩
  ·rw[za,p.Et]
end
variable{Y:Type*}[zt Y]
abbrev Ac.C7(n:l)(D:0<n)
  (C:∀y pZ:Y,y≠pZ->1<=dist y pZ):zt (Ac Y) where
 dist:=Ac.Aw n
 dist_self p:=by simp[Ac.Aw,Ac.IG]
 dist_comm:=Ac.GI n
 dist_triangle:=Ac.LM n
 eq_of_dist_eq_zero:=by
  intro p q B;apply(Ac.Wz p q C).mp;rw[←Ac.L5 D,B,x7]
def F2(S:w Y)(v:AX S):Ac Y:=⟨v.1,v.2.1,by simpa using v.2.2.1⟩
lemma Lp(S:w Y)(B:S.Nonempty):(Bd:w (S->O)).Nonempty:=by let:vF S:=B.to_subtype;obtain⟨R,C,_⟩:=Kh (V:=S) (0:(S->O)→L[O] O);exact⟨R,C⟩
lemma UX(S:w Y)(E:S.Nonempty)(n:l)(p q:Ac Y)(G:p.coeff.support⊆S)(C:q.coeff.support⊆S):Ac.Aw n p q=(Bd:w (S->O)).sup' (Lp S E) (λ R=>(∑y:S,(p.coeff y-q.coeff y)*R y)/zg n):=by
 obtain⟨R,F,Z,D⟩:=Fv S p q G C n;apply qt
 ·rw[Z,F9 S p q C];exact jl (λ R=>(∑y:S,(p.coeff y-q.coeff y)*R y)/zg n) F
 ·apply(Finset.sup'_le_iff _ _).mpr;intro U B;rw[←F9 S p q C];exact D U B
lemma JQ(S:w Y)(n:l)(D:0<n)(C:∀y R:Y,y≠R->1<=dist y R):let:=Ac.C7 n D C
  vI (F2 S):=by
 let:=Ac.C7 n D C;by_cases B:S.Nonempty
 ·rw[continuous_iff_continuous_dist]
  have Z:(λ p:AX S×AX S=>
    dist (F2 S p.1) (F2 S p.2))=λ p=>(Bd:w (S->O)).sup' (Lp S B)
     (λ J=>(∑y:S,(p.1.1 y-p.2.1 y)*J y)/zg n):=by
   funext p;exact UX S B n _ _ p.1.2.2.2 p.2.2.2.2
  rw[Z];apply Continuous.finset_sup'_apply;intro J _;apply Continuous.div_const;apply bg;intro y _;apply Continuous.mul_const;apply Continuous.sub
  ·exact(DY (y:Y)).continuous.comp (bJ.comp continuous_fst)
  ·exact(DY (y:Y)).continuous.comp (bJ.comp continuous_snd)
 ·have:IsEmpty (AX S):=⟨λ v=>B
    ((F2 S v).CH.mono v.2.2.2)⟩
  exact continuous_iff_continuousAt.mpr (λ v=>isEmptyElim v)
lemma KK(S:w Y)(n:l)(C:0<n)(B:∀y R:Y,y≠R->1<=dist y R):let:=Ac.C7 n C B
  vT {p:Ac Y|p.coeff.support⊆S}:=by
 let:=Ac.C7 n C B;let:zf (AX S):=isCompact_iff_compactSpace.mp (KA S)
 have Z:{p:Ac Y|p.coeff.support⊆S}=
   zr (F2 S):=by
  ext p;constructor
  ·intro D;exact⟨⟨p.coeff,p.wj,by simpa using p.wk,D⟩,rfl⟩
  ·rintro⟨v,rfl⟩;exact v.2.2.2
 rw[Z];exact isCompact_range (JQ S n C B)
end
namespace Ai
section
open Ac
variable{Y:Type*}(o:zK Y)
abbrev Am(B:o.Connected):zt Y where
 dist a b:=(o.dist a b:O)
 dist_self a:=by simp
 dist_comm a b:=by rw[o.dist_comm]
 dist_triangle a b c:=by
  exact_mod_cast (B.preconnected a b).dist_triangle_left c
 eq_of_dist_eq_zero {a b} Yw:=by
  exact(B.preconnected a b).dist_eq_zero_iff.mp (by exact_mod_cast Yw)
lemma Dn(B:o.Connected)(a b:Y)(C:a≠b):(1:O)<=(o.dist a b:O):=by
 have D:o.dist a b≠0:=by
  intro E;exact C ((B.preconnected a b).dist_eq_zero_iff.mp E)
 exact_mod_cast Nat.one_le_iff_ne_zero.mpr D
variable[zR Y][o.LocallyFinite]
def Bq:l->Y->w Y
 | 0,a=>{a}
 | k+1,a=>ua a ((o.neighborFinset a).biUnion (Bq k))
lemma Xo{a b:Y}(p:o.Walk a b)(k:l)
  (B:p.length<=k):b∈Bq o k a:=by
 induction k generalizing a b with
 | zero=>
  have C:a=b:=p.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero B);simp[Bq,C]
 | succ k U=>
  cases p with
  | nil=>simp[Bq]
  | @cons a R b Z p=>
   apply kI;apply qc.mpr;exact⟨R,(o.mem_neighborFinset a R).mpr Z,U p (by simpa using B)⟩
lemma Hv(B:o.Connected){a b:Y}{k:l}(C:o.dist a b<=k):b∈Bq o k a:=by obtain⟨p,_,D⟩:=B.exists_path_of_dist a b;exact Xo o p k (D▸C)
omit [zR Y] [o.LocallyFinite] in
lemma JP(Z:w Y){n:l}(D:Z.card=n+1)
  (J:(o.induce (Z:z Y)).Connected) {a b:Y} (E:a∈Z) (F:b∈Z):
  o.dist a b<=n:=by
 obtain⟨p,L,_⟩:=J.exists_path_of_dist ⟨a,E⟩ ⟨b,F⟩;have K:=L.length_lt
 have C:p.length<n+1:=by
  calc p.length<_:=K
     _=Z.card:=rW Z (λ _=>Iff.rfl)
     _=n+1:=D
 have B:=rX (p.map (rY (G:=o) (Z:z Y)).toHom);rw[rZ]at B;exact B.trans (Nat.le_of_lt_succ C)
lemma HZ(B:o.Connected){n:l}(L:0<n)
  (c p:Ac Y) (Z:w Y) (F:Z.card=n+1)
  (K:(o.induce (Z:z Y)).Connected) (M:p.coeff.support⊆Z)
  (s:O) (N:0<= s)
  (E:@Aw Y (Am o B).toPseudoMetricSpace n c p<= s):Z⊆c.coeff.support.biUnion
   (Bq o (⌊s*zg (n:O)⌋₊+n)):=by
 let:zt Y:=Am o B;obtain⟨a,J,v,P,C⟩:=Ma L c p
 have G:(o.dist a v:O)<= s*zg (n:O):=by
  change(o.dist a v:O)<=zg (n:O)*Aw n c p at C
  calc _<=zg (n:O)*Aw n c p:=C
     _<=zg (n:O)*s:=zj E (vg _)
     _=_:=uE _ _
 have D:o.dist a v<=⌊s*zg (n:O)⌋₊:=(r0 (xG N (vg _))).mpr G
 intro R Q;apply qc.mpr;refine⟨a,J,Hv o B ?_⟩
 exact(B.preconnected a v).dist_triangle_left R |>.trans
  (Nat.add_le_add D (JP o Z F K (M P) Q))
lemma Kw(B:o.Connected){n:l}(F:0<n)(tops:z (w Y))(D:∀Z∈tops,Z.card=n+1/\(o.induce (Z:z Y)).Connected)(c:Ac Y)(s:O)(J:0<= s):{Z|Z∈tops/\∃p:Ac Y,p.coeff.support⊆Z/\@Aw Y (Am o B).toPseudoMetricSpace n c p<= s}.Finite:=by
 let W:=c.coeff.support.biUnion (Bq o (⌊s*zg (n:O)⌋₊+n));apply W.powerset.finite_toSet.subset;rintro Z ⟨C,p,G,E⟩
 exact qz.mpr
  (HZ o B F c p Z (D Z C).1 (D Z C).2 G s J E)
end
open scoped Topology
variable{Y:Type*}[zR Y](o:zK Y)[o.LocallyFinite]
lemma Rb(C:o.Connected){n:l}(tops:z (w Y))(D:∀Z∈tops,Z.card=n+1/\(o.induce (Z:z Y)).Connected)(v:Y):{Z|Z∈tops/\v∈Z}.Finite:=by
 apply(Bq o n v).powerset.finite_toSet.subset;intro Z B;apply qz.mpr;intro R E
 exact Hv o C
  (JP o Z (D Z B.1).1 (D Z B.1).2 B.2 E)
def Ei(tops:z (w Y)):z (yY Y):=⋃ Z∈tops,AX Z
def G5(tops:z (w Y))(v:Ei tops):Ac Y where
 coeff:=v.1
 wj:=by
  obtain⟨σ,_,B⟩:=qR.mp v.2;exact B.1
 wk:=by
  obtain⟨σ,_,B⟩:=qR.mp v.2;simpa using B.2.1
omit [zR Y] in
@[simp] lemma XK (tops:z (w Y))(v:Ei tops):(G5 tops v).coeff=v.1:=rfl
lemma Sx(D:o.Connected){n:l}(tops:z (w Y))(F:∀Z∈tops,Z.card=n+1/\(o.induce (Z:z Y)).Connected):LocallyFinite (λ Z:tops=>{v:Ei tops|v.1∈AX Z.1}):=by
 intro p;let q:=G5 tops p;obtain⟨y,L⟩:=q.CH;have B:0<q.coeff y:=q4 (q.wj y) (qB.mp L).symm;let U:z (Ei tops):={v|0<v.1 y}
 have J:IsOpen U:=isOpen_lt vS
  ((DY y).continuous.comp kJ)
 refine⟨U,J.mem_nhds B,?_⟩;have G:=Rb o D tops F y;apply(G.preimage Subtype.val_injective.injOn).subset;intro Z E;obtain⟨v,K,C⟩:=E;refine⟨Z.2,K.2.2 ?_⟩;exact qB.mpr (x0 C)
lemma Oz(B:o.Connected){n:l}(C:0<n)(tops:z (w Y))(E:∀Z∈tops,Z.card=n+1/\(o.induce (Z:z Y)).Connected):letI:=Am o B
  letI:=Ac.C7 n C (Dn o B)
  vI (G5 tops):=by
 let:=Am o B;let:=Ac.C7 n C (Dn o B);apply(Sx o B tops E).continuous
 ·ext v;simp only[z0,qP,jY,na];obtain⟨Z,D,G⟩:=qR.mp v.2;exact⟨⟨Z,D⟩,G⟩
 ·intro Z;exact(KA Z.1).isClosed.preimage kJ
 ·intro Z;apply nb.mpr
  let f:{v:Ei tops|v.1∈AX Z.1}->AX Z.1:=λ v=>⟨v.1.1,v.2⟩
  have F:vI f:=(bJ.comp kJ).subtype_mk _;exact(JQ Z.1 n C (Dn o B)).comp F
end Ai
namespace Ac
variable{Y Z W:Type*}
def push(e:Y ≃ Z)(p:Ac Y):Ac Z where
 coeff:=Finsupp.equivMapDomain e p.coeff
 wj pZ:=p.wj (e.symm pZ)
 wk:=by
  change ∑pZ∈p.coeff.support.map e.toEmbedding,p.coeff (e.symm pZ)=1;rw[kK];simpa[qX]using p.wk
@[simp] lemma X1 (e:Y ≃ Z)(p:Ac Y)(R:Z):(push e p).coeff R=p.coeff (e.symm R):=rfl
lemma Uq(e:Y ≃ Z)(p:Ac Y):(push e p).coeff.support=p.coeff.support.map e.toEmbedding:=rfl
@[simp] lemma X2 (p:Ac Y):push (rN Y) p=p:=by apply Ac.DK;ext y;rfl
@[simp] lemma X3 (e:Y ≃ Z)(p:Ac Y):push e.symm (push e p)=p:=by apply Ac.DK;ext y;simp
lemma Un(e:Y ≃ Z)(p:Ac Y)(f:Z->O):(push e p).AC f=p.AC (f∘e):=by unfold AC qX;rw[Uq,kK];simp
lemma Uo(e:Y ≃ Z)(p q:Ac Y)(f:Z->O):(push e p).AS (push e q) f=p.AS q (f∘e):=by simp[AS,Un]
lemma Ml[zw Y][zw Z](e:Y ≃ Z)(B:qx 1 e)(p q:Ac Y):(push e p).Bi (push e q)<=p.Bi q:=by apply F5;intro f C;rw[Uo];apply DL;simpa using C.comp B
lemma WB[zw Y][zw Z](e:Y ≃ Z)(C:q7 e)(p q:Ac Y):(push e p).Bi (push e q)=p.Bi q:=by
 apply qt (Ml e C.lipschitzWith p q)
 have B:q7 e.symm:=by
  intro R J;simpa using(C (e.symm R) (e.symm J)).symm
 simpa using Ml e.symm B.lipschitzWith (push e p) (push e q)
lemma UY[zw Y][zw Z](e:Y ≃ Z)(B:q7 e)(n:l)(p q:Ac Y):Aw n (push e p) (push e q)=Aw n p q:=by simp[Aw,WB e B]
end Ac
section
open scoped Pointwise
variable{H Y:Type*}[zi H][zL H Y]
scoped instance XZ:zL H (Ac Y) where
 smul h p:=p.push (zM h)
 one_smul p:=by
  apply Ac.DK;ext y;change p.coeff ((1:H)⁻¹•y)=p.coeff y;simp
 mul_smul h k p:=by
  apply Ac.DK;ext y;change p.coeff ((h*k)⁻¹•y)=p.coeff (k⁻¹•(h⁻¹•y));simp[x1]
@[simp] lemma Ya (h:H)(p:Ac Y)(y:Y):(h•p).coeff y=p.coeff (h⁻¹•y):=rfl
lemma GP(h:H)(p:Ac Y):(h•p).coeff.support=p.coeff.support.map (zM h).toEmbedding:=rfl
lemma GO[zw Y](B:∀h:H,q7 (λ y:Y=>h•y))(h:H)(n:l)(p q:Ac Y):Ac.Aw n (h•p) (h•q)=Ac.Aw n p q:=Ac.UY (zM h) (B h) n p q
end
namespace Ae
variable{H Y I:Type*}[zi H][zL H Y]
def push(h:H):(yY Y) ≃ₗ[O] (yY Y):=qH (zM h)
@[simp] lemma FS (h:H)(p:yY Y)(y:Y):push h p y=p (h⁻¹•y):=by rfl
@[simp] lemma Lx (p:yY Y):push (1:H) p=p:=by ext y;simp
lemma GG(h k:H)(p:yY Y):push (h*k) p=push h (push k p):=by ext y;simp[x1]
@[simp] lemma E5 (h:H)(p:yY Y):push h⁻¹ (push h p)=p:=by rw[←GG,kL,Lx]
structure DU(I:Type*)(Y:Type*) where
 form:I->(yY Y)→ₗ[O]O
 support:I->w Y
 wM:∀i p,(∀y∈support i,p y=0)->form i p=0
variable(d:DU I Y)
def form(j:H×I):(yY Y)→ₗ[O]O:=(d.form j.2).comp (push j.1⁻¹).toLinearMap
lemma Gp(k h:H)(i:I)(p:yY Y):form d (k*h,i) (push k p)=form d (h,i) p:=by change d.form i (push (k*h)⁻¹ (push k p))=d.form i (push h⁻¹ p);rw[jm,GG,E5]
lemma Ri{j:H×I}{p:yY Y}(B:form d j p≠0):∃y∈d.support j.2,j.1•y∈p.support:=by by_contra! Z;apply B;apply d.wM;intro y C;simpa using qD.mp (Z y C)
variable[zZ H Y]
lemma Q2(i:I)(p:yY Y):{h:H|form d (h,i) p≠0}.Finite:=by
 apply(lF (d.support i).finite_toSet (λ y _=>
  lG (λ h _ k _ Z=>j2 h k y Z)
   p.support.finite_toSet)).subset
 intro h C;obtain⟨y,D,B⟩:=Ri d C;exact qR.mpr ⟨y,D,B⟩
variable[z2 I]
lemma Q8(s:w (yY Y)):{j:H×I | ∃p∈s,form d j p≠0}.Finite:=by
 have C:(⋃ i:I,(λ h:H=>(h,i)) ''
   (⋃ p∈(s:z (yY Y)),{h:H|form d (h,i) p≠0})).Finite:=by
  apply r1;intro i
  exact(lF s.finite_toSet
   (λ p _=>Q2 d i p)).image _
 apply C.subset;rintro⟨h,i⟩ ⟨p,D,B⟩;exact z0.mpr ⟨i,h,qR.mpr ⟨p,D,B⟩,rfl⟩
def BS(s:w (yY Y)):w (H×I):=(Q8 d s).toFinset
@[simp] lemma K6 (s:w (yY Y))(j:H×I):j∈BS d s↔∃p∈s,form d j p≠0:=by simp[BS]
lemma KJ(s:w (yY Y))(j:H×I)(C:j∉BS d s):∀p∈zA O (s:z (yY Y)),form d j p=0:=by
 have E:(s:z (yY Y))⊆(form d j).ker:=by
  intro p D;by_contra B;exact C ((K6 d s j).mpr ⟨p,D,B⟩)
 exact qL E (form d j).ker.convex
lemma LI(k h:H)(i:I)(s:w (yY Y)):(k*h,i)∈BS d (s.map (push k).toEmbedding)↔(h,i)∈BS d s:=by
 simp only[K6];constructor
 ·rintro⟨p,C,B⟩;obtain⟨q,D,rfl⟩:=q1.mp C;exact⟨q,D,by simpa[Gp]using B⟩
 ·rintro⟨p,C,B⟩;exact⟨push k p,q1.mpr ⟨p,C,rfl⟩,by simpa[Gp]using B⟩
end Ae
namespace AT
variable{H Y C:Type*}[zi H][zL H Y][zt Y](S:C->w Y)(c:C->Ac Y)(n:l)
abbrev Eg:=Σ i:C,↥(Bd:w (S i->O))
def data:Ae.DU (Eg S) Y where
 form j:=(C1 (S j.1) (c j.1) n j.2.1).toLinearMap
 support j:=S j.1
 wM j p hp:=by
  rw[ContinuousLinearMap.coe_coe,G8];apply xq;intro y _;rw[hp y y.2,x7]
omit [zt Y] in
lemma If(h:H)(p:Ac Y):Ae.push h p.coeff=(h•p).coeff:=by ext y;rfl
lemma Jo(h:H)(j:Eg S)(p:Ac Y):Ae.form (data S c n) (h,j) p.coeff=C1 (S j.1) (c j.1) n j.2.1 (h⁻¹•p).coeff:=by change C1 (S j.1) (c j.1) n j.2.1 (Ae.push h⁻¹ p.coeff)=_;rw[If]
lemma P0(F:∀h:H,q7 (λ y:Y=>h•y))(E:∀i,(c i).coeff.support⊆S i)(h:H)(i:C)(p:Ac Y)(J:(h⁻¹•p).coeff.support⊆S i):∃R:↥(Bd:w (S i->O)),Ac.Aw n (h•c i) p=Ae.form (data S c n) (h,⟨i,R⟩) p.coeff/\∀Z:↥(Bd:w (S i->O)),Ae.form (data S c n) (h,⟨i,Z⟩) p.coeff<=Ac.Aw n (h•c i) p:=by
 have B:Ac.Aw n (h•c i) p=Ac.Aw n (c i) (h⁻¹•p):=by
  simpa only[jn]using GO F h n (c i) (h⁻¹•p)
 obtain⟨R,G,U,D⟩:=Fv (S i) (c i) (h⁻¹•p) (E i) J n;refine⟨⟨R,G⟩,?_,?_⟩
 ·rw[Jo,B];exact U
 ·intro Z;rw[Jo,B];exact D _ Z.2
lemma J8(K:∀h:H,q7 (λ y:Y=>h•y))(J:∀i,(c i).coeff.support⊆S i)(h:H)(i:C)(p:Ac Y)(L:(h⁻¹•p).coeff.support⊆S i)(t:O):Ac.Aw n (h•c i) p=t↔ (∀R:↥(Bd:w (S i->O)),Ae.form (data S c n) (h,⟨i,R⟩) p.coeff<=t)/\∃R:↥(Bd:w (S i->O)),Ae.form (data S c n) (h,⟨i,R⟩) p.coeff=t:=by
 obtain⟨R,B,E⟩:=P0 S c n K J h i p L;constructor
 ·intro D;exact⟨λ Z=>D▸E Z,R,B.symm.trans D⟩
 ·rintro⟨G,Z,F⟩;exact qt (B▸G R) (F▸E Z)
end AT
namespace Ae
section
variable{H Y I X:Type*}[zi H][zL H Y][zZ H Y][z2 I](d:DU I Y){t:O}(ht:0<t)
def Gk:Af.CY (yY Y) (H×I) where
 form:=form d
 level:=λ _=>t
 positive:=λ _=>ht.le
 BS:=BS d
 wM:=KJ d
variable[zJ X][zL H X]
def CW{K:zD O (yY Y)}(T:Af.AW X K):Prop:=∀(k:H) (x:X) s,s∈(T.1 x).wa.faces->s.map (push k).toEmbedding∈(T.1 (k•x)).wa.faces
end
variable{H I Y:Type*}[zi H][zL H Y][zZ H Y][z2 I]
def Fq(d:DU I Y):DU (I×I) Y where
 form j:=d.form j.1-d.form j.2
 support j:=d.support j.1∪d.support j.2
 wM j p hp:=by
  simp[d.wM j.1 p (λ y hy=>hp y (v3 _ hy)),d.wM j.2 p (λ y hy=>hp y (v2 _ hy))]
variable(d:DU I Y)
def MC:Af.CY (yY Y) (H×(I×I)) where
 form:=form (Fq d)
 level:=λ _=>0
 positive:=λ _=>bA
 BS:=BS (Fq d)
 wM:=KJ (Fq d)
end Ae
namespace Af.I1
variable{V X J:Type*}[zH V][zT O V][zJ X][zf X]{K:zD O V}
lemma W5[zV J](T B:AW X K)(C:K.faces.Countable)(a:J->V->O){r R:O}(h:r<R):∃t∈Ioo r R,∀x j,∀v∈(T.1 x).wa.vertices∪(B.1 x).wa.vertices,a j v≠t:=by
 let U:=(⋃ x,(T.1 x).wa.vertices)∪(⋃ x,(B.1 x).wa.vertices);have L:U.Countable:=(T.Hp C).union (B.Hp C);have D:(⋃ j,a j '' U).Countable:=r2 λ j=>L.image _;obtain⟨t,G,F⟩:=(D.dense_compl O).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr h);refine⟨t,F,?_⟩;intro x j v M E;apply G
 exact mem_iUnion.mpr ⟨j,v,M.elim (λ Z=>Or.inl (mem_iUnion.mpr ⟨x,Z⟩))
  (λ Z=>Or.inr (mem_iUnion.mpr ⟨x,Z⟩)),E⟩
end Af.I1
section
variable{H V I:Type*}[zi H][zw V][zL H V]
lemma QY{Q:z V}(J:vT Q){r:O}(L:0<r):∃C:w V,(C:z V)⊆Q/\∀x∈Q,∃c∈C,dist x c<r:=by
 obtain⟨C,G,E,B⟩:=J.elim_finite_subcover_image
  (b:=Q) (c:=λ c=>r3 c r) (λ _ _=>r4) (by
   intro x D;exact qR.mpr ⟨x,D,by simpa using L⟩)
 refine⟨E.toFinset,by simpa using G,?_⟩
 intro x D;obtain⟨c,K,F⟩:=qR.mp (B D);exact⟨c,by simpa using K,F⟩
lemma PW(S:z V)(P:I->z V)(F:w I)(B:∀i∈F,vT (P i))(G:∀i∈F,P i⊆S)(N:∀x∈S,∃h:H,∃i∈F,∃y∈P i,h•y=x)(D:∀h:H,q7 (λ x:V=>h•x)){r:O}(T:0<r):∃C:w V,(C:z V)⊆S/\∀x∈S,∃h:H,∃c∈C,dist x (h•c) < r:=by
 have R:vT (⋃ i∈F,P i):=F.finite_toSet.isCompact_biUnion B;obtain⟨C,Q,E⟩:=QY R T;refine⟨C,?_,?_⟩
 ·intro c J;obtain⟨i,L,K⟩:=qR.mp (Q J);exact G i L K
 ·intro x U;obtain⟨h,i,L,y,W,rfl⟩:=N x U;obtain⟨c,J,M⟩:=E y (qR.mpr ⟨i,L,W⟩);exact⟨h,c,J,by simpa only[(D h).dist_eq]using M⟩
end
namespace Ai
variable{Y:Type*}[zR Y]
lemma Ia(K:zG Y)(v:(yV K).space):∃p:Ac Y,p.coeff=v.1/\p.coeff.support∈K.faces:=by
 exact(show v.1∈{R | ∃p:Ac Y,p.coeff=R/\p.coeff.support∈K.faces} from
  (DP K)▸v.2)
def Br(K:zG Y)(v:(yV K).space):Ac Y:=Classical.choose (Ia K v)
lemma Bm(K:zG Y)(v:(yV K).space):(Br K v).coeff=v.1:=(r5 (Ia K v)).1
lemma B8(K:zG Y)(v:(yV K).space):(Br K v).coeff.support∈K.faces:=(r5 (Ia K v)).2
def L9(K:zG Y)(W:w Y):z (yY Y):={v|v∈(yV K).space/\v.support⊆W}
lemma Wb(K:zG Y)(W:w Y):Af.Ak (yV K) (L9 K W):=by
 intro v D;obtain⟨p,F,C⟩:=(DP K)▸D.1;subst v
 refine⟨p.coeff.support.image (λ y=>z8 y (1:O)),⟨p.coeff.support,C,rfl⟩,?_,?_⟩
 ·rw[za,p.Et]
 ·intro R E;have B:=E;rw[za,CI]at B
  exact⟨(yV K).convexHull_subset_space
   ⟨p.coeff.support,C,rfl⟩ E,B.2.2.trans D.2⟩
variable(o:zK Y)[o.LocallyFinite]
def CF(c:Ac Y)(n:l)(R:O):w Y:=c.coeff.support∪c.coeff.support.biUnion (Bq o (⌊R*zg (n:O)⌋₊+n))
lemma Jg(c:Ac Y)(n:l)(R:O):c.coeff.support⊆CF o c n R:=vZ
lemma Jh(B:o.Connected){n:l}(L:0<n)(K:zG Y)(G:∀s∈K.faces,∃Z∈K.faces,s⊆Z/\Z.card=n+1/\(o.induce (Z:z Y)).Connected)(c p:Ac Y)(M:p.coeff.support∈K.faces){R:O}(J:0<=R)(D:@Ac.Aw Y (Am o B).toPseudoMetricSpace n c p<=R):p.coeff.support⊆CF o c n R:=by
 obtain⟨Z,_,C,F,E⟩:=G _ M
 exact C.trans ((HZ o B L c p Z F E C R J D).trans
  v0)
def FN(K:zG Y)(n:l):z (w Y):={s|s∈K.faces/\s.card=n+1}
lemma Ty(K:zG Y)(n:l)(F:∀s∈K.faces,∃Z∈K.faces,s⊆Z/\Z.card=n+1):(yV K).space=Ei (FN K n):=by
 ext v;rw[DP];constructor
 ·rintro⟨p,rfl,D⟩;obtain⟨Z,B,G,E⟩:=F _ D;exact qR.mpr ⟨Z,⟨B,E⟩,p.wj,by simpa using p.wk,G⟩
 ·intro C;obtain⟨Z,B,C⟩:=qR.mp C;rw[Lr]at C;obtain⟨p,rfl,D⟩:=C;exact⟨p,rfl,(K.isRelLowerSet_faces B.1).2 D p.CH⟩
lemma OB(B:o.Connected){n:l}(C:0<n)(K:zG Y)(E:∀s∈K.faces,∃Z∈K.faces,s⊆Z/\Z.card=n+1)(D:∀Z∈FN K n,(o.induce (Z:z Y)).Connected):letI:=Am o B
  letI:=Ac.C7 n C (Dn o B)
  vI (Br K):=by
 let:=Am o B;let:=Ac.C7 n C (Dn o B)
 let e:(yV K).space->
   Ei (FN K n):=λ v=>
  ⟨v.1,(Ty K n E)▸v.2⟩
 have G:vI e:=bJ.subtype_mk _
 have F:=(Oz o B C (FN K n)
  (λ Z U=>⟨U.2,D Z U⟩)).comp G
 convert F using 1;funext v;apply Ac.DK;exact Bm K v
def Al(B:o.Connected)(K:zG Y)(n:l)(c:Ac Y)(v:yY Y):O:=if Z:v∈(yV K).space then @Ac.Aw Y (Am o B).toPseudoMetricSpace n c (Br K ⟨v,Z⟩) else 0
omit [o.LocallyFinite] in
lemma Di(B:o.Connected)(K:zG Y)(n:l)(c p:Ac Y)(D:p.coeff.support∈K.faces):Al o B K n c p.coeff=@Ac.Aw Y (Am o B).toPseudoMetricSpace n c p:=by
 have C:p.coeff∈(yV K).space:=by
  rw[DP];exact⟨p,rfl,D⟩
 simp only[Al,B2 C];congr 1;apply Ac.DK;exact Bm K ⟨p.coeff,C⟩
lemma Hl(B:o.Connected){n:l}(C:0<n)(K:zG Y)(E:∀s∈K.faces,∃Z∈K.faces,s⊆Z/\Z.card=n+1)(D:∀Z∈FN K n,(o.induce (Z:z Y)).Connected)(c:Ac Y):jk (Al o B K n c) (yV K).space:=by
 let:=Am o B;let:=Ac.C7 n C (Dn o B);apply nb.mpr;have F:=(vS (y:=c)).dist (OB o B C K E D)
 convert F using 1;funext v;change Al o B K n c v.1=_;simp only[Al,B2 v.2];rfl
end Ai
namespace AT
variable{H Y C:Type*}[zi H][zL H Y][zR Y][zt Y](S:C->w Y)(c:C->Ac Y)(n:l)
def CG(h:H)(i:C):w (H×Eg S):=zE.image (λ R:↥(Bd:w (S i->O))=>(h,⟨i,R⟩))
omit [zi H] [zL H Y] [zR Y] in
lemma GA(h:H)(i:C)(j:H×Eg S):j∈CG S h i↔∃R:↥(Bd:w (S i->O)),j=(h,⟨i,R⟩):=by simp[CG,uz]
omit [zR Y] [zt Y] in
lemma HO(h:H)(p:Ac Y)(W:w Y):(h⁻¹•p).coeff.support⊆W↔ p.coeff.support⊆W.map (zM h).toEmbedding:=by
 have B:p.coeff.support=(h⁻¹•p).coeff.support.map (zM h).toEmbedding:=by
  rw[←GP,jn]
 rw[B,Finset.map_subset_map]
def Dw(K:zG Y)(h:H)(i:C):z (yY Y):=Ai.L9 K ((S i).map (zM h).toEmbedding)
omit [zt Y] in
lemma Mj(K:zG Y)(h:H)(i:C):Af.Ak (yV K) (Dw S K h i):=Ai.Wb _ _
omit [zt Y] in
lemma IF(K:zG Y)(h:H)(i:C)(p:Ac Y):p.coeff∈Dw S K h i↔ p.coeff∈(yV K).space/\(h⁻¹•p).coeff.support⊆S i:=by exact jI λ _=>(HO h p (S i)).symm
variable[zZ H Y][z2 C]
lemma L4(J:∀h:H,q7 (λ y:Y=>h•y))(G:∀i,(c i).coeff.support⊆S i)(K:zG Y)(h:H)(i:C)(p:Ac Y){t:O}(M:0<t):p.coeff∈((Ae.Gk (H:=H) (data S c n) M).CT (Dw S K h i) (CG S h i))↔ p.coeff∈Dw S K h i/\Ac.Aw n (h•c i) p=t:=by
 change(p.coeff∈Dw S K h i/\∀j∈CG S h i,Ae.form (data S c n) j p.coeff<=t)/\(∃j∈CG S h i,Ae.form (data S c n) j p.coeff=t)↔_
 constructor
 ·rintro⟨⟨B,D⟩,j,F,E⟩;obtain⟨R,rfl⟩:=(GA S h i j).mp F;refine⟨B,(J8 S c n J G h i p ((IF S K h i p).mp B).2 t).mpr ?_⟩;exact⟨λ Z=>D _ ((GA S h i _).mpr ⟨Z,rfl⟩),R,E⟩
 ·rintro⟨B,E⟩
  obtain⟨D,R,L⟩:=(J8 S c n J G h i p
   ((IF S K h i p).mp B).2 t).mp E
  refine⟨⟨B,?_⟩,(h,⟨i,R⟩),(GA S h i _).mpr ⟨R,rfl⟩,L⟩;intro j F;obtain⟨Z,rfl⟩:=(GA S h i j).mp F;exact D Z
end AT
namespace Ai
section
variable{H Y C:Type*}[zi H][zL H Y][zZ H Y][zR Y][z2 C](o:zK Y)[o.LocallyFinite](m:o.Connected)[mY:zt Y](hm:mY=Am o m){n:l}(hn:0<n)(K:zG Y)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(Yq:∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)(hi:∀h:H,q7 (λ y:Y=>h•y))
include hn hK Yq hi hm
omit [zZ H Y] [z2 C] in
lemma Ji(c:C->Ac Y)(h:H)(i:C)(p:Ac Y)(G:p.coeff.support∈K.faces){R:O}(F:0<=R)(D:Ac.Aw n (h•c i) p<=R):(h⁻¹•p).coeff.support⊆CF o (c i) n R:=by
 subst mY;let:=Am o m
 have E:(h⁻¹•p).coeff.support∈K.faces:=by
  rw[GP];exact Yq h⁻¹ _ G
 apply Jh o m hn K hK _ _ E F;have B:=GO hi h⁻¹ n (h•c i) p;rw[qj]at B;rw[B];exact D
lemma Iy(c:C->Ac Y)(h:H)(i:C){R t:O}(N:0<=R)(G:0<t)(M:t<=R):let S:=λ i=>CF o (c i) n R
  (yV K).space∩{v|Al o m K n (h•c i) v=t}=(Ae.Gk (H:=H) (AT.data S c n) G).CT
    (AT.Dw S K h i) (AT.CG S h i):=by
 subst mY;let:=Am o m;let S:=λ i=>CF o (c i) n R;ext v;constructor
 ·rintro⟨B,E⟩;change Al o m K n (h•c i) v=t at E;let p:=Br K ⟨v,B⟩;have D:p.coeff=v:=Bm K _;have J:=B8 K ⟨v,B⟩
  have L:Ac.Aw n (h•c i) p=t:=by
   rw[←D,Di o m K n _ p J]at E;exact E
  rw[←D];apply(AT.L4 S c n hi (λ i=>Jg o (c i) n R) K h i p G).mpr;refine⟨(AT.IF S K h i p).mpr ⟨D.symm▸B,?_⟩,L⟩;exact Ji o m rfl hn K hK Yq hi c h i p J N (L▸M)
 ·intro B;have F:v∈(yV K).space:=B.1.1.1;let p:=Br K ⟨v,F⟩;have D:p.coeff=v:=Bm K _;rw[←D]at B ⊢
  obtain⟨_,E⟩:=(AT.L4 S c n hi
   (λ i=>Jg o (c i) n R) K h i p G).mp B
  refine⟨D.symm▸F,?_⟩;change Al o m K n (h•c i) p.coeff=t;rw[Di o m K n _ p (B8 K ⟨v,F⟩)];exact E
end
section
variable{H Y X:Type*}[zi H][zL H Y][zR Y](o:zK Y)[o.LocallyFinite](m:o.Connected)[mY:zt Y](hm:mY=Am o m){n:l}(hn:0<n)(K:zG Y)
def Av(n:l)(p q:yY Y):O:=if Z:p∈(yV K).space then if U:q∈(yV K).space then @Ac.Aw Y (Am o m).toPseudoMetricSpace n (Br K ⟨p,Z⟩) (Br K ⟨q,U⟩) else 0 else 0
omit [o.LocallyFinite] [zt Y] in
lemma UE(n:l)(p q:Ac Y)(D:p.coeff.support∈K.faces)(E:q.coeff.support∈K.faces):Av o m K n p.coeff q.coeff=@Ac.Aw Y (Am o m).toPseudoMetricSpace n p q:=by
 have C:p.coeff∈(yV K).space:=(DP K).symm▸⟨p,rfl,D⟩
 have B:q.coeff∈(yV K).space:=(DP K).symm▸⟨q,rfl,E⟩
 simp only[Av,B2 C,B2 B];congr 1 <;> apply Ac.DK <;> exact Bm K _
omit [o.LocallyFinite] [zt Y] in
lemma LD(n:l)(c:Ac Y)(p:yY Y)(B:p∈(yV K).space)(q:yY Y)(C:q∈(yV K).space):Av o m K n p q<=Al o m K n c p+Al o m K n c q:=by let:=Am o m;simp only[Av,Al,B2 B,B2 C];exact(Ac.LM n _ c _).trans_eq (by rw[Ac.GI n _ c])
omit [zR Y] [o.LocallyFinite] in
include hm hn in
lemma P3 (M:∀h:H,q7 (λ y:Y=>h•y))(F:w (w Y))(J:∀s∈F,s∈K.faces)(D:∀s∈K.faces,∃h:H,∃Z∈F,s=Z.map (zM h).toEmbedding){r:O}(N:0<r):∃C:w (Ac Y),(∀c∈C,c.coeff.support∈K.faces)/\∀p:Ac Y,p.coeff.support∈K.faces->∃h:H,∃c∈C,Ac.Aw n p (h•c) < r:=by
 subst mY;let:=Am o m;let:=Ac.C7 n hn (Dn o m);let S:z (Ac Y):={p|p.coeff.support∈K.faces};let P:w Y->z (Ac Y):=λ s=>{p|p.coeff.support⊆s}
 obtain⟨C,G,B⟩:=PW (H:=H) S P F
  (λ s _=>KK s n hn (Dn o m))
  (λ s W p U=>(K.isRelLowerSet_faces (J s W)).2 U p.CH)
  (by
   intro p U;obtain⟨h,Z,E,L⟩:=D p.coeff.support U;refine⟨h,Z,E,h⁻¹•p,?_,jn h p⟩;change(h⁻¹•p).coeff.support⊆Z;rw[AT.HO];exact L.subset)
  (λ h=>Isometry.of_dist_eq (λ p q=>GO M h n p q)) N
 exact⟨C,G,B⟩
end
variable{H Y:Type*}[zi H][zL H Y][zR Y](K:zG Y)(Yq:∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)
include Yq in
lemma GR(h:H)(v:yY Y)(C:v∈(yV K).space):Ae.push h v∈(yV K).space:=by obtain⟨p,rfl,B⟩:=(DP K)▸C;rw[AT.If,DP];refine⟨h•p,rfl,?_⟩;rw[GP];exact Yq h _ B
include Yq in
lemma Gb(o:zK Y)(B:o.Connected)(E:∀h:H,@q7 Y Y (Am o B).toPseudoEMetricSpace (Am o B).toPseudoEMetricSpace (λ y=>h•y))(n:l)(h:H)(c:Ac Y)(v:yY Y)(F:v∈(yV K).space):Al o B K n (h•c) (Ae.push h v)=Al o B K n c v:=by
 let:=Am o B;obtain⟨p,rfl,D⟩:=(DP K)▸F
 have C:(h•p).coeff.support∈K.faces:=by
  rw[GP];exact Yq h _ D
 rw[AT.If,Di o B K n _ _ C,Di o B K n _ _ D]
 exact GO E h n c p
end Ai
namespace Ae
variable{H Y X:Type*}[zi H][zL H Y][zJ X][zL H X]
def DB{K:zD O (yY Y)}{T:Af.AW X K}(P:Af.A1 T):Prop:=∀(k:H) (x:X) v,v∈P.1 x->push k v∈P.1 (k•x)
end Ae
namespace Ai
variable{H Y C X:Type*}[zi H][zL H Y][zZ H Y][zV H][zV Y][zR Y][z2 C][zJ X][zf X][zL H X](o:zK Y)[o.LocallyFinite](m:o.Connected)[mY:zt Y](hm:mY=Am o m){n:l}(hn:0<n)(K:zG Y)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(Yq:∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)(hi:∀h:H,q7 (λ y:Y=>h•y))
omit [zi H] [zL H Y] [zZ H Y] [zV H] [z2 C]
  [zJ X] [zf X] [zL H X]
  [o.LocallyFinite] [zt Y] in
lemma Tw:(yV K).faces.Countable:=by change(w.image (λ y=>z8 y (1:O)) '' K.faces).Countable;exact(r6 K.faces).image _
end Ai
namespace Ae
variable{H Y X:Type*}[zi H][zL H Y][zJ X][zL H X]
structure AB(K:zD O (yY Y)) where
 T:Af.AW X K
 P:Af.A1 T
 equivariant:CW (H:=H) T
 markedEquivariant:DB (H:=H) P
structure AF(K:zD O (yY Y))
  (ρ:(yY Y)->(yY Y)->O) (R:O) (n:l) where
 wb:l->AB (H:=H) (X:=X) K
 top:∀x,((wb n).T.1 x).wa=K
 top_space:∀x,(wb n).P.1 x=K.space
 Bg:∀i,i<n->∀x,Af.BB (((wb i).T.1 x).wa) (((wb (i+1)).T.1 x).wa)
 wl:∀i,i<n->∀x,(wb i).P.1 x⊆(wb (i+1)).P.1 x
 drop:∀i,i<n->∀x,Af.Dz (((wb (i+1)).T.1 x).wa) (((wb i).T.1 x).wa)
   ((wb (i+1)).P.1 x) ((wb i).P.1 x)
 wi:∀i,i<n->∀x,Af.Ee ρ ((wb (i+1)).P.1 x \ (wb i).P.1 x) (2*R)
def AF.wc{K:zD O (yY Y)}
  {ρ:(yY Y)->(yY Y)->O} {R:O} {n:l}
  (Q:AF (H:=H) (X:=X) K ρ R n) (x:X):Af.A7 K n where
 T:=λ i=>((Q.wb i).T.1 x).wa
 Z:=λ i=>(Q.wb i).P.1 x
 top:=Q.top x
 top_space:=Q.top_space x
 marked:=λ i _=>(Q.wb i).P.marked x
 Bg:=λ i hi=>Q.Bg i hi x
 wl:=λ i hi=>Q.wl i hi x
 drop:=λ i hi=>Q.drop i hi x
end Ae
namespace Ai
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X](K:zG Y)(Yq:∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)
include Yq in
lemma Tx(h:H)(s:w (yY Y))(B:s∈(yV K).faces):s.map (Ae.push h).toEmbedding∈(yV K).faces:=by obtain⟨t,C,rfl⟩:=B;refine⟨t.map (zM h).toEmbedding,Yq h t C,?_⟩;simp only[jR,xE];congr 1;funext y;exact(r7 (R:=O) (zM h) y (1:O)).symm
def TJ
  (B:∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces):Ae.AB (H:=H) (X:=X)
  (yV K) where
 T:={
  val:=λ _=>Af.Bw.Ev _
  wf:=λ _ _=>r8 _ (λ _ _=>rfl)}
 P:={
  val:=λ _=>(yV K).space
  marked:=λ _=>Af.KM _
  wf:=λ _ _=>r8 _ (λ _ _=>rfl)}
 equivariant:=λ h _ s hs=>Tx K B h s hs
 markedEquivariant:=λ h _ v hv=>GR K B h v hv
end Ai
section
def E8(n:l):z (vB n->O):={x|(∀i,0<=x i)/\∑i,x i<=1}
def FC(n:l):z (vB n->O):={x | ∑i,|x i|<=1}
def Iq{n:l}(Z:vB n->Bool)(x:vB n->O):vB n->O:=λ i=>if Z i then x i else -x i
def D8{n:l}(Z:vB n->Bool):z (vB n->O):=Iq Z ⁻¹' E8 n
lemma Gz(n:l):z5 (E8 n):=by
 change z5 ({x:vB n->O | ∀i,0<=x i}∩{x | ∑i,x i<=1});apply MeasurableSet.inter
 ·simp only[ofPred_forall]
  exact lH λ i=>
   (show z5 {x:vB n->O|0<=x i} from
    jo q9 (j3 i))
 ·exact jo (by fun_prop) q9
lemma LU{n:l}(Z:vB n->Bool):uj (Iq Z):=by
 unfold Iq;apply volume_preserving_pi (f:=λ i t=>if Z i then t else -t);intro i;cases h:Z i
 ·simpa only[h,Bool.false_eq_true,↓u2]using
   (Measure.measurePreserving_neg (ui:ub O))
 ·simp only[↓u2];exact MeasurePreserving.id (ui:ub O)
lemma SK{n:l}(Z:vB n->Bool):z5 (D8 Z):=(LU Z).measurable (Gz n)
lemma Xl{n:l}(Z:vB n->Bool):ui (D8 Z)=ui (E8 n):=(LU Z).measure_preimage (Gz n).nullMeasurableSet
lemma Ip{n:l}(Z:vB n->Bool)(x:vB n->O):x∈D8 Z↔ (∀i,if Z i then 0<=x i else x i<=0)/\x∈FC n:=by
 change((∀i,0<= if Z i then x i else -x i)/\∑i,(if Z i then x i else -x i)<=1)↔_
 have B:(∀i,0<= if Z i then x i else -x i)↔
   (∀i,if Z i then 0<=x i else x i<=0):=by
  apply forall_congr';intro i;cases Z i <;> simp
 rw[B];constructor
 ·rintro⟨h,D⟩;refine⟨h,?_⟩;change ∑i,|x i|<=1;convert D using 1;apply zX rfl;intro i _;have C:=h i
  cases U:Z i <;> simp only[U,↓u2]at C ⊢
  ·exact nc C
  ·exact kE C
 ·rintro⟨h,D⟩;refine⟨h,?_⟩;change ∑i,|x i|<=1 at D;convert D using 1;apply zX rfl;intro i _;have C:=h i
  cases U:Z i <;> simp only[U,↓u2]at C ⊢
  ·exact(nc C).symm
  ·exact(kE C).symm
lemma Xa(n:l):(⋃ Z:vB n->Bool,D8 Z)=FC n:=by
 ext x;simp only[mem_iUnion,Ip];constructor
 ·rintro⟨Z,_,C⟩;exact C
 ·intro C;refine⟨λ i=>decide (0<=x i),?_,C⟩;intro i;by_cases B:0<=x i
  ·simp[B]
  ·simp[B,(not_le.mp B).le]
lemma U9{n:l}:ul (λ Z U:vB n->Bool=>AEDisjoint (ui:ub (vB n->O)) (D8 Z) (D8 U)):=by
 intro Z U C;obtain⟨i,F⟩:=Function.ne_iff.mp C;change ui (D8 Z∩D8 U)=0;apply measure_mono_null (t:={x|x i=0})
 ·intro x B;have D:=((Ip Z x).mp B.1).1 i;have E:=((Ip U x).mp B.2).1 i
  cases W:Z i <;> cases N:U i <;> simp_all <;> linarith
 ·exact Measure.pi_hyperplane (λ _:vB n=>(ui:ub O)) i 0
lemma Xk(n:l):
  ui (FC n)=zq ((2:O)^n/n.factorial):=by
 cases n with
 | zero=>
  have B:FC 0=uP:=by ext x;simp[FC]
  rw[B,Measure.volume_pi_eq_dirac (λ i:vB 0=>u6 i)];simp
 | succ n=>
  have h:=volume_sum_rpow_le (yW n) (p:=1) (by norm_num) 1
  norm_num only[div_one,Real.rpow_one,xo,r9,bh,qo]at h
  rw[Real.Gamma_two,vK,Real.Gamma_nat_eq_factorial]at h;exact h
lemma Xm(n:l):ui (E8 n)=zq (1/(n.factorial:O)):=by
 have B:=measure_iUnion₀ (U9 (n:=n))
  (λ Z=>(SK Z).nullMeasurableSet)
 rw[Xa,Xk]at B
 simp only[Xl,u7,x6,xU,Fintype.card_fun,Fintype.card_bool,xo,uH,ta,Nat.cast_ofNat]at B
 have C:(2:ℝ≥0∞)^n≠0:=by positivity
 have D:(2:ℝ≥0∞)^n≠⊤:=by finiteness
 apply(ENNReal.mul_right_inj C D).mp;rw[←B]
 conv_rhs=>rw[show(2:ℝ≥0∞)=zq (2:O) by norm_num]
 rw[←ENNReal.ofReal_pow (by norm_num:(0:O)<=2),
  ←ENNReal.ofReal_mul (by positivity)]
 congr 1;ring
end
section
open SimpleGraph
def An{n:l}(o:zK (yW n))(B:o.IsTree):vB n ≃ o.edgeSet:=by
 apply Fintype.equivOfCardEq;have h:=B.card_edgeFinset;rw[o.edgeFinset_card,xo]at h;simp only[xo];omega
def BI{n:l}(v:yW n):vB n->ℤ:=λ i=>if i.succ=v then 1 else 0
lemma LQ(n:l):BI (0:yW n)=0:=by ext i;simp[BI]
lemma LP{n:l}(v:vB n):BI v.succ=Pi.single v 1:=by ext i;simp[BI,Pi.single_apply,uz]
def B7{n:l}(o:zK (yW n))(B:o.IsTree):jp (vB n) (vB n) ℤ:=λ i j=>BI ((An o B j).1.out.1) i - BI ((An o B j).1.out.2) i
lemma MP{n:l}(o:zK (yW n))(B:o.IsTree){u v:yW n}(E:o.Adj u v):BI u-BI v∈qk ℤ (zr (B7 o B).col):=by
 let e:o.edgeSet:=⟨s(u,v),E⟩;let j:=(An o B).symm e;have D:An o B j=e:=(An o B).apply_symm_apply e
 have C:=xr (R:=ℤ) (jq
  (f:=(B7 o B).col) j)
 have F:s(e.1.out.1,e.1.out.2)=s(u,v):=e.1.out_eq;rcases Sym2.eq_iff.mp F with h|h
 ·have Z:BI u-BI v=(B7 o B).col j:=by
   ext i;simp[tb,B7,D,h.1,h.2]
  rw[Z];exact C
 ·have Z:BI u-BI v=-(B7 o B).col j:=by
   ext i;simp[tb,B7,D,h.1,h.2]
  rw[Z];exact Submodule.neg_mem _ C
lemma Xn{n:l}(o:zK (yW n))
  (B:o.IsTree) {u v:yW n} (p:o.Walk u v):BI u-BI v∈
   qk ℤ (zr (B7 o B).col):=by
 induction p with
 | nil=>simp
 | @cons u v R YL p Z=>
  have h:=vi _ (MP o B YL) Z
  convert h using 1;abel
lemma WQ{n:l}(o:zK (yW n))(C:o.IsTree):qk ℤ (zr (B7 o C).col)=⊤:=by
 apply Submodule.eq_top_iff'.mpr;intro x
 have B (i:vB n):Pi.single i (1:ℤ)∈
   qk ℤ (zr (B7 o C).col):=by
  obtain⟨p⟩:=C.connected.preconnected i.succ 0
  simpa only[LQ,vP,LP]using
   Xn o C p
 have D:x=∑i,x i•Pi.single i (1:ℤ):=by
  ext j;simp[xS,Pi.single_apply]
 rw[D];exact vj _ (λ i _=>qY _ (x i) (B i))
lemma WP{n:l}(o:zK (yW n))(B:o.IsTree):IsUnit (B7 o B).det:=by apply(xh _).mp;apply tg.mp;apply(LinearMap.range_eq_top (f:=(B7 o B).mulVecLin)).mp;rw[Matrix.range_mulVecLin,WQ]
lemma Mo{n:l}(o:zK (yW n))(B:o.IsTree):|((B7 o B).map (tc O)).det|=1:=by change |((B7 o B).map (λ x=>(x:O))).det|=1;rw[←Int.cast_det];rcases Int.isUnit_iff.mp (WP o B) with h|h <;> simp[h]
def BW{n:l}(o:zK (yW n))(B:o.IsTree):jp (vB n) (vB n) O:=(B7 o B).map (tc O)
lemma FV{n:l}(o:zK (yW n))(B:o.IsTree):(BW o B).det≠0:=by
 intro h;have C:=Mo o B;change |(BW o B).det|=1 at C;rw[h,abs_zero]at C;exact zero_ne_one C
lemma WL{n:l}(o:zK (yW n))(B:o.IsTree):uj (uJ (BW o B)):=by
 refine⟨(uJ (BW o B)).continuous_of_finiteDimensional.measurable,?_⟩;rw[Real.map_matrix_volume_pi_eq_smul_volume_pi (FV o B)];have C:=Mo o B;change |(BW o B).det|=1 at C;rw[abs_inv,C,bi,r9,qv]
def Ea{n:l}(o:zK (yW n))(B:o.IsTree)(Z:yW n->O):qd O (vB n):=u8 2 (λ j=>(Z ((An o B j).1.out.1)-Z ((An o B j).1.out.2)) /zg n)
lemma WO{n:l}(G:0<n)
  (o:zK (yW n)) (B:o.IsTree) (Z:yW n->O)
  (D:∀u v,o.Adj u v->|Z u-Z v|<=1):
  ‖Ea o B Z‖<=1:=by
 have C:(0:O) < n:=xL.mpr G;apply(nd (uC _) bX).mp;rw[td]
 calc
  ∑i,((Ea o B Z).ofLp i)^2<=∑_i:vB n,(1:O)/n:=by
   apply qQ;intro j _;dsimp[Ea];rw[div_pow,te C.le];apply bc _ C.le
   have F:=D ((An o B j).1.out.1)
    ((An o B j).1.out.2)
    (by
     change s((An o B j).1.out.1,(An o B j).1.out.2)∈o.edgeSet
     have E:s((An o B j).1.out.1,(An o B j).1.out.2)=(An o B j).1:=(An o B j).1.out_eq
     rw[E];exact(An o B j).2)
   simpa only[sq_abs,bh]using
    (nd (b6 _) bX).mpr F
  _=1^2:=by simp[x0 C]
lemma U1{n:l}(Z:yW n->O)(v:yW n):
  (∑i,(Z i.succ-Z 0)*(BI v i:O))=Z v-Z 0:=by
 induction v using uK with
 | zero=>simp[LQ]
 | succ v=>simp[LP,Pi.single_apply]
lemma WM{n:l}(o:zK (yW n))(B:o.IsTree)(Z:yW n->O)(x:vB n->O):(∑i,(Z i.succ-Z 0)*((uJ (BW o B)) x) i) /zg n=∑j,(Ea o B Z).ofLp j*x j:=by
 simp only[Matrix.toLin'_apply,Matrix.mulVec,dotProduct,qi];rw[v8];simp only[BW,Matrix.map_apply,B7,qp]
 have C (j:vB n):(∑i,(Z i.succ-Z 0)*
    (((BI ((An o B j).1.out.1) i:O) -
     (BI ((An o B j).1.out.2) i:O))*x j))=(Z ((An o B j).1.out.1) -
    Z ((An o B j).1.out.2))*x j:=by
  simp only[←zd,←xp,kD,qT,U1]
  ring
 change(∑j,∑i,(Z i.succ-Z 0)*
  (((BI ((An o B j).1.out.1) i:O) -
   (BI ((An o B j).1.out.2) i:O))*x j)) /
    zg n=_
 simp_rw [C]
 rw[lE];apply zX rfl;intro j _;dsimp[Ea];ring
def IK{n:l}(o:zK (yW n))(B:o.IsTree):z (vB n->O):=(uJ (BW o B)) ⁻¹' E8 n
lemma WR{n:l}(o:zK (yW n))(B:o.IsTree):ui (IK o B)=zq (1/(n.factorial:O)):=by
 rw[IK,(WL o B).measure_preimage
  (Gz n).nullMeasurableSet,Xm]
end
section
def Dh{n:l}(x:vB n->O):yW n->O:=uK (1-∑i,x i) x
@[simp] lemma Nn {n:l}(x:vB n->O):Dh x 0=1-∑i,x i:=rfl
@[simp] lemma Nm {n:l}(x:vB n->O)(i:vB n):Dh x i.succ=x i:=rfl
lemma GU{n:l}(x:vB n->O):∑i,Dh x i=1:=by rw[jr];simp
lemma Nj(n:l):zN (@Dh n):=by intro x y h;funext i;exact uk h i.succ
lemma Uw(n:l):zr (@Dh n)={p | ∑i,p i=1}:=by
 ext p;constructor
 ·rintro⟨x,rfl⟩;exact GU x
 ·intro B;refine⟨λ i=>p i.succ,?_⟩;funext v;induction v using uK with
  | zero=>
   change 1-∑i:vB n,p i.succ=p 0;change ∑i,p i=1 at B;rw[jr]at B;linarith
  | succ v=>rfl
lemma OA(n:l):vI (@Dh n):=by
 apply bj;intro i;induction i using uK with
 | zero=>exact bF.sub (bg _ λ _ _=>kM _)
 | succ i=>exact kM i
def AO{n:l}(T:zK (yW n))(B:T.IsTree)(x:qd O (vB n)):yW n->O:=Dh (uJ (BW T B) x.ofLp)
lemma Mq{n:l}(T:zK (yW n))(B:T.IsTree):zN (AO T B):=by
 intro x y h;apply WithLp.ofLp_injective;have C:=Nj n h;apply tf.mpr _ C;exact(xh _).mpr (bK.mpr (FV T B))
lemma Lz{n:l}(T:zK (yW n))(C:T.IsTree):zr (AO T C)={p | ∑i,p i=1}:=by
 have B:kN (λ x:qd O (vB n)=>
   uJ (BW T C) x.ofLp):=by
  apply Function.Surjective.comp _ (WithLp.ofLp_surjective 2)
  exact tg.mpr
   ((xh _).mpr (bK.mpr (FV T C)))
 rw[←Uw n];exact B.range_comp _
lemma Hm{n:l}(T:zK (yW n))(B:T.IsTree):vI (AO T B):=(OA n).comp ((uJ (BW T B)).continuous_of_finiteDimensional.comp (PiLp.continuous_ofLp _ _))
def Bz{n:l}(T:zK (yW n))(B:T.IsTree)(j:l)(Q:z (yW n->O)):ℝ≥0∞:=μHE[j] ((AO T B) ⁻¹' Q)
lemma Mn{n:l}(T:zK (yW n))(B:T.IsTree)(j:l){Q W:z (yW n->O)}(h:Q⊆W):Bz T B j Q<=Bz T B j W:=uS (lI h)
def Cq(n:l):z (yW n->O):={p|(∀i,0<=p i)/\∑i,p i=1}
lemma Nk{n:l}(x:vB n->O):Dh x∈Cq n↔x∈E8 n:=by
 simp only[Cq,qP,GU,nW];constructor
 ·intro h;exact⟨λ i=>h i.succ,by have B:=h 0;dsimp at B;linarith⟩
 ·rintro⟨C,D⟩ i;induction i using uK with
  | zero=>change 0<=1-∑i,x i;linarith
  | succ i=>exact C i
lemma WJ{n:l}(T:zK (yW n))(B:T.IsTree):Bz T B n (Cq n)=zq (1/(n.factorial:O)):=by
 have C:(AO T B) ⁻¹' Cq n=
   WithLp.ofLp ⁻¹' IK T B:=by
  ext x;exact Nk _
 rw[Bz,C,EuclideanSpace.euclideanHausdorffMeasure_eq_volume];rw[(PiLp.volume_preserving_ofLp (vB n)).measure_preimage]
 ·exact WR T B
 ·exact((Gz n).preimage
   (uJ (BW T B)).continuous_of_finiteDimensional.measurable).nullMeasurableSet
lemma RG{E:Type*}[zt E][zO E]
  [uc E] (Q:z E):μH[0] Q=ug Q:=by
 have C (s:w E):μH[0] (s:z E)=(s.card:ℝ≥0∞):=by
  rw[←sum_measure_singleton];simp
 by_cases B:Q.Finite
 ·rw[←B.coe_toFinset,C,Measure.count_apply_finset]
 ·rw[Measure.count_apply_infinite B];apply j4;apply le_of_tendsto' ENNReal.tendsto_nat_nhds_top;intro n;obtain⟨s,F,D⟩:=Set.Infinite.exists_subset_card_eq B n
  calc
   (n:ℝ≥0∞)=μH[0] (s:z E):=by rw[C,D]
   _<=μH[0] Q:=uS F
lemma WK{n:l}(T:zK (yW n))(B:T.IsTree)(Q:z (yW n->O))(C:Q⊆{p | ∑i,p i=1}):Bz T B 0 Q=ug Q:=by rw[Bz,Measure.euclideanHausdorffMeasure_zero,RG];rw[←Measure.count_injective_image (Mq T B)];rw[Set.image_preimage_eq_inter_range,Lz,th C]
def De{n:l}(o:zK (yW n)):={T:zK (yW n) // T<=o/\T.IsTree}
instance {n:l}(o:zK (yW n)):z2 (De o):=by
 unfold De
 infer_instance
lemma H6{n:l}{o:zK (yW n)}(C:o.Connected):vF (De o):=by obtain⟨T,D,B⟩:=C.exists_isTree_le;exact⟨⟨T,D,B⟩⟩
def AZ{n:l}(o:zK (yW n))(j:l)(Q:z (yW n->O)):ℝ≥0∞:=(∑T:De o,Bz T.1 T.2.2 j Q)/zx (De o)
lemma Vi{n:l}(o:zK (yW n))(j:l){Q W:z (yW n->O)}(h:Q⊆W):AZ o j Q<=AZ o j W:=by apply ENNReal.div_le_div_right;exact qQ λ T _=>Mn T.1 T.2.2 j h
lemma Vl{n:l}(o:zK (yW n))(B:o.Connected):AZ o n (Cq n)=zq (1/(n.factorial:O)):=by let:=H6 B;simp only[AZ,WJ,x6,xU,uH];rw[uE];exact ti (by exact_mod_cast kG) (by finiteness)
lemma Vm{n:l}(o:zK (yW n))(B:o.Connected)(Q:z (yW n->O))(C:Q⊆{p | ∑i,p i=1}):AZ o 0 Q=ug Q:=by let:=H6 B;simp only[AZ,WK _ _ Q C,x6,xU,uH];rw[uE];exact ti (by exact_mod_cast kG) (by finiteness)
def IH{n:l}(T:zK (yW n))(B:T.IsTree):(vB n->O) ≃ₗ[O] (vB n->O):=bk.ofBijective (uJ (BW T B)) ⟨tf.mpr ((xh _).mpr (bK.mpr (FV T B))),tg.mpr ((xh _).mpr (bK.mpr (FV T B)))⟩
def RQ(n:l):(yW n->O)→ₗ[O](vB n->O) where
 toFun p:=λ i=>p i.succ
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def B6{n:l}(T:zK (yW n))(B:T.IsTree):(yW n->O)→ₗ[O]qd O (vB n):=(tj 2 O (vB n->O)).symm.toLinearMap.comp ((IH T B).symm.toLinearMap.comp (RQ n))
@[simp] lemma GW {n:l}(T:zK (yW n))(B:T.IsTree)(x:qd O (vB n)):B6 T B (AO T B x)=x:=by
 change(tj 2 O (vB n->O)).symm
  ((IH T B).symm ((IH T B) x.ofLp))=x
 simp
lemma IJ{n:l}(T:zK (yW n))(B:T.IsTree)(p:yW n->O)(C:∑i,p i=1):AO T B (B6 T B p)=p:=by
 obtain⟨x,rfl⟩:=(show p∈zr (AO T B) by rw[Lz];exact C)
 rw[GW]
lemma Ms{n:l}(T:zK (yW n))(B:T.IsTree)(Q:z (yW n->O))(D:Q⊆{p | ∑i,p i=1}):AO T B ⁻¹' Q=B6 T B '' Q:=by
 ext x;constructor
 ·intro E;exact⟨AO T B x,E,GW T B x⟩
 ·rintro⟨p,C,rfl⟩;simpa only[x4,IJ T B p (D C)]using C
lemma OJ(n:l):ux O {p:yW n->O | ∑i,p i=1}:=by intro x B y C a b _ _ D;change ∑i,(a•x+b•y) i=1;simp only[Pi.add_apply,Pi.smul_apply,zl,qh,←qi];change ∑i,x i=1 at B;change ∑i,y i=1 at C;rw[B,C];simpa using D
lemma II{n:l}(T:zK (yW n))(B:T.IsTree)(s:w (yW n->O))(C:∀p∈s,∑i,p i=1):AO T B ⁻¹' zA O (s:z (yW n->O))=zA O (B6 T B '' (s:z (yW n->O))):=by
 rw[Ms T B _ (qL (by exact C) (OJ n))]
 exact(B6 T B).toAffineMap.image_convexHull _
variable{E:Type*}[zH E][qg O E][z7 O E][zO E][uc E]
omit [qg O E] [z7 O E] in
lemma Py{Q:z E}{d:l}(h:dimH Q < (d:ℝ≥0∞)):μHE[d] Q=0:=by
 have B:μH[(d:O)] Q=0:=by
  apply hausdorffMeasure_of_dimH_lt (d:=(d:NNReal));simpa using h
 rw[Measure.euclideanHausdorffMeasure_def,Measure.smul_apply,B,uO]
lemma Pz(s:w E){d:l}(U:s.card<=d+1):μHE[d] (zA O (s:z E)) < ∞:=by
 by_cases J:s.Nonempty
 ·let Q:=zA O (s:z E);let W:=j5 O Q
  have R:W=j5 O (s:z E):=by
   dsimp[W,Q];rw[←kO,kP,kO]
  have N:qG O W<=d:=by
   rw[R]
   have G:zx s=(s.card-1)+1:=by
    rw[tk];have:=xM.mpr J;omega
   have M:=nf O ((↑):s->E) G;rw[tl]at M;exact M.trans (by omega)
  have D:ux O Q:=zc O _;have C:Q.Nonempty:=ze.mpr (zo.mpr J);rcases lt_or_eq_of_le N with P|Z
  ·rw[Py (by
    rw[Real.Convex.dimH_eq_finrank_vectorSpan D C];exact_mod_cast P)]
   exact ENNReal.zero_lt_top
  ·obtain⟨c,G⟩:=C;let f:W->E:=λ X=>(X:E)+c
   have K:q7 f:=by
    apply Isometry.of_dist_eq;intro u v;simp only[f,dist_add_right,kH]
   have F:Q⊆zr f:=by
    intro p T;refine⟨⟨p-c,ng O T G⟩,?_⟩;dsimp[f];abel
   have B:vT (f ⁻¹' Q):=K.isClosedEmbedding.isCompact_preimage (s.finite_toSet.isCompact_convexHull (𝕜:=O))
   have L:=K.euclideanHausdorffMeasure_preimage (d:=d) Q;rw[th F]at L;rw[←L,←Z,xk];exact B.measure_lt_top
 ·have S:s=∅:=qS.mp J;simp[S]
lemma WI{n:l}(T:zK (yW n))(B:T.IsTree)(s:w (yW n->O))(D:∀p∈s,∑i,p i=1){j:l}(C:s.card<=j+1):Bz T B j (zA O (s:z (yW n->O))) < ∞:=by unfold Bz;rw[II T B s D];rw[←za];exact Pz _ ((qM).trans C)
lemma WF{n:l}(T:zK (yW n))(B:T.IsTree){I:Type*}(s:w I)(Q:I->z (yW n->O))(j:l):Bz T B j (⋃ i∈s,Q i)<=∑i∈s,Bz T B j (Q i):=by simp only[Bz,lJ];exact measure_biUnion_finset_le s _
lemma WG{n:l}(T:zK (yW n))(B:T.IsTree)(F:w (w (yW n->O))){j:l}(E:∀s∈F,∀p∈s,∑i,p i=1)(D:∀s∈F,s.card<=j+1){Q:z (yW n->O)}(C:Q⊆⋃ s∈F,zA O (s:z (yW n->O))):Bz T B j Q < ∞:=by
 exact jV ((Mn T B j C).trans (WF T B F _ j))
  (j6.mpr λ s h=>WI T B s (E s h) (D s h))
lemma Vj{n:l}(o:zK (yW n))(B:o.Connected)(F:w (w (yW n->O))){j:l}(E:∀s∈F,∀p∈s,∑i,p i=1)(D:∀s∈F,s.card<=j+1){Q:z (yW n->O)}(C:Q⊆⋃ s∈F,zA O (s:z (yW n->O))):AZ o j Q < ∞:=by
 let:=H6 B;unfold AZ;apply ENNReal.div_lt_top
 ·exact jK (j6.mpr λ T _=>WG T.1 T.2.2 F E D C)
 ·exact_mod_cast kG
end
namespace Af
variable{V X:Type*}[zH V][zT O V][zJ X]{K:zD O V}{T:AW X K}(P:A1 T)
lemma A1.F4(s:w V)(B:s∈K.faces)(x:X):(Ay (CM (T.1 x).wa (P.1 x)) (zA O (s:z V))).space=P.1 x∩zA O (s:z V):=by rw[FX,(P.marked x).LL];intro t C;exact(T.1 x).we s B t C.1
lemma A1.EY(s:w V)(B:s∈K.faces)(W:z V)(D:W⊆zA O (s:z V)):z9 (λ x=>P.1 x∩W):=by
 apply(jW _).mpr;intro x;filter_upwards [(P.wf s B).eventually_eq x] with y F
 have E:P.1 y∩zA O (s:z V)=P.1 x∩zA O (s:z V):=by
  rw[←P.F4 s B y,←P.F4 s B x];congr 1;exact Geometry.SimplicialComplex.ext F
 have C:=vJ (λ Q:z V=>Q∩W) E;simpa only[xK,Set.inter_eq_self_of_subset_right D]using C
def A1.HT{n:l}(o:zK (yW n))(Z:V→ₗ[O](yW n->O))(W:z V)(j:l)(x:X):ℝ≥0∞:=AZ o j (Z '' (P.1 x∩W))
lemma A1.KT{n:l}(o:zK (yW n))(Z:V→ₗ[O](yW n->O))(s:w V)(C:s∈K.faces)(W:z V)(B:W⊆zA O (s:z V))(j:l):z9 (P.HT o Z W j):=(P.EY s C W B).comp (λ Q=>AZ o j (Z '' Q))
lemma A1.Sk{n:l}(o:zK (yW n))(N:o.Connected)(I:V→ₗ[O](yW n->O))(s:w V)(R:s∈K.faces)(Q:∀p∈zA O (s:z V),∑i,I p i=1)(W:z V)(Y:W⊆zA O (s:z V))(j:l)(x:X)(Z:∀t∈(T.1 x).wa.faces,zA O (t:z V)⊆P.1 x->t.card<=j+1):P.HT o I W j x < ∞:=by
 let L:=Ay (CM (T.1 x).wa (P.1 x))
  (zA O (s:z V))
 have C:L.faces.Finite:=((T.1 x).finite s R).subset (λ _ h=>⟨h.1.1,h.2⟩);let F:=C.toFinset;let A:=F.image (λ t=>t.image I)
 have U:∀t∈A,∀p∈t,∑i,p i=1:=by
  rintro t M p E;obtain⟨u,B,rfl⟩:=zS.mp M;obtain⟨v,a,rfl⟩:=zS.mp E;have D:u∈L.faces:=C.mem_toFinset.mp B;exact Q v (D.2 a)
 have S:∀t∈A,t.card<=j+1:=by
  rintro t M;obtain⟨u,B,rfl⟩:=zS.mp M;have D:u∈L.faces:=C.mem_toFinset.mp B;exact(qM).trans (Z u D.1.1 D.1.2)
 apply Vj o N A U S;rintro _ ⟨p,E,rfl⟩
 have G:p∈L.space:=by
  change p∈(Ay (CM (T.1 x).wa (P.1 x))
   (zA O (s:z V))).space
  rw[P.F4 s R x];exact⟨E.1,Y E.2⟩
 obtain⟨u,B,J⟩:=zB.mp G;apply qR.mpr;refine⟨u.image I,zS.mpr ⟨u,C.mem_toFinset.mpr B,rfl⟩,?_⟩;rw[za];change I.toAffineMap p∈zA O (I.toAffineMap '' (u:z V));rw[←I.toAffineMap.image_convexHull];exact⟨p,J,rfl⟩
end Af
section
variable{X:Type*}[zJ X][zf X][zO X][uc X]
omit [uc X] in
lemma IsLocallyConstant.KR{f:X->ℝ≥0∞}(B:z9 f)(C:∀x,f x < ∞)(Z:ub X)[up Z]:∫⁻ x,f x ∂Z < ∞:=by
 let F:=B.range_finite.toFinset
 have D (x:X):f x<=∑t∈F,t:=show f x<=∑t∈B.range_finite.toFinset,(λ t:ℝ≥0∞=>t) t from
   jJ (f:=λ t:ℝ≥0∞=>t) (λ _ _=>bot_le)
    (B.range_finite.mem_toFinset.mpr (jq x))
 apply jV (uT D);rw[nh];apply tm
 ·apply j6.mpr;intro t E;obtain⟨x,rfl⟩:=B.range_finite.mem_toFinset.mp E;exact C x
 ·exact measure_lt_top Z _
end
section
open scoped Pointwise
variable{H Y X:Type*}[zi H][zL H Y][zZ H Y][zR Y][zJ X][zf X][zL H X][zO X][uc X]
def AE{n:l}(s:w Y)(B:s.card=n+1):yW n ≃ s:=(Finset.equivFinOfCardEq B).symm
def Aj(s:w Y):w (yY Y):=s.image (λ y=>z8 y (1:O))
def AN{n:l}(s:w Y)(B:s.card=n+1):(yY Y)→ₗ[O](yW n->O):=tn (λ i=>lD (AE s B i).1)
lemma FZ{n:l}(s:w Y)(C:s.card=n+1)
  {p:yY Y} (D:p∈zA O (Aj s:z (yY Y))):
  ∑i,AN s C p i=1:=by
 have B:p∈AX s:=by
  simpa only[Aj,za,CI]using D
 calc
  (∑i,AN s C p i)=∑y:s,p y:=(AE s C).sum_comp (λ y:s=>p y)
  _=∑y∈s,p y:=kQ s (λ y=>p y)
  _=1:=(L7 s p B.2.2).trans B.2.1
def BZ{n:l}(o:zK Y)(s:w Y)(B:s.card=n+1):zK (yW n):=o.comap (λ i=>(AE s B i).1)
omit [zR Y] in
lemma Iv{n:l}(o:zK Y)(s:w Y)(B:s.card=n+1)(C:(o.induce (s:z Y)).Connected):(BZ o s B).Connected:=by
 let e:BZ o s B ≃g o.induce (s:z Y):={
  toEquiv:=AE s B
  map_rel_iff':=by intro a b;rfl}
 exact e.connected_iff.mpr C
def Ag(K:zG Y)(n:l):={s:w Y // s∈K.faces/\s.card=n+1}
def AL(s:w Y):z (yY Y):=ni O (zA O (Aj s:z (yY Y)))
def DQ{K:zG Y}{n:l}(o:zK Y)(Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(j:l):X->ℝ≥0∞:=Q.P.HT (BZ o Z.1 Z.2.2) (AN Z.1 Z.2.2) (AL Z.1) j
omit [zZ H Y] [zf X] [zO X] [uc X] in
lemma FM{K:zG Y}{n:l}(o:zK Y)(Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(j:l):z9 (DQ o Q Z j):=Q.P.KT _ _ (Aj Z.1) ⟨Z.1,Z.2.1,rfl⟩ _ qN j
omit [zZ H Y] [zf X] [zO X] [uc X] in
lemma Lk{K:zG Y}{n:l}(o:zK Y)(Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(B:(o.induce (Z.1:z Y)).Connected)(j:l)(x:X)(C:∀t∈(Q.T.1 x).wa.faces,zA O (t:z (yY Y))⊆Q.P.1 x->t.card<=j+1):DQ o Q Z j x < ∞:=Q.P.Sk _ (Iv o Z.1 Z.2.2 B) _ (Aj Z.1) ⟨Z.1,Z.2.1,rfl⟩ (λ _ U=>FZ Z.1 Z.2.2 U) _ qN j x C
lemma Vz{K:zG Y}{n:l}(Z:Ag K n):vE (zY H Z.1):=by
 obtain⟨v,D⟩:=xM.mp (by rw[Z.2.2];omega:0<Z.1.card)
 let f:zY H Z.1->Z.1:=λ h=>⟨h.1•v,by
  have B:=lK (a:=h.1) D;rw[h.2]at B;exact B⟩
 apply Finite.of_injective f;intro h k C;apply z3;exact j2 h.1 k.1 v (vJ uo C)
def Ct{K:zG Y}{n:l}(o:zK Y)(U:ub X)(reps:w (Ag K n))(Q:Ae.AB (H:=H) (X:=X) (yV K))(j:l):ℝ≥0∞:=∑Z∈reps,(xa (zY H Z.1):ℝ≥0∞)⁻¹*∫⁻ x,DQ o Q Z j x ∂U
omit [uc X] in
lemma La{K:zG Y}{n:l}(o:zK Y)(U:ub X)[up U](reps:w (Ag K n))(B:∀Z∈reps,(o.induce (Z.1:z Y)).Connected)(Q:Ae.AB (H:=H) (X:=X) (yV K))(j:l)(D:∀x t,t∈(Q.T.1 x).wa.faces->zA O (t:z (yY Y))⊆Q.P.1 x->t.card<=j+1):Ct o U reps Q j < ∞:=by
 apply j6.mpr;intro Z C;apply tm
 ·let:=Vz (H:=H) Z;apply ENNReal.inv_lt_top.mpr;exact_mod_cast (Nat.card_pos:0<xa (zY H Z.1))
 ·exact IsLocallyConstant.KR (FM o Q Z j)
   (λ x=>Lk o Q Z (B Z C) j x (D x)) U
omit [uc X] in
lemma Tk{K:zG Y}{n:l}(o:zK Y)(Z:ub X)[up Z](reps:w (Ag K n))(B:∀U∈reps,(o.induce (U.1:z Y)).Connected){W:(yY Y)->(yY Y)->O}{R:O}(Q:Ae.AF (H:=H) (X:=X) (yV K) W R n)(D:∀s∈K.faces,s.card<=n+1){j:l}(E:j<=n):Ct o Z reps (Q.wb j) j < ∞:=by apply La o Z reps B;intro x t G C;apply(Q.wc x).C3 _ E G C;rintro _ ⟨s,F,rfl⟩;exact qM.trans (D s F)
end
lemma P2{A:Type*}[vF A](f:A->O)(E:∀a,0<=f a){ε:O}(B:0<ε):∃a,∀b,f a<=f b+ε:=by
 have D:BddBelow (zr f):=⟨0,by rintro _ ⟨a,rfl⟩;exact E a⟩
 obtain⟨_,⟨a,rfl⟩,C⟩:=exists_lt_of_csInf_lt (Set.range_nonempty f)
  (lt_add_of_pos_right (sInf (zr f)) B)
 refine⟨a,λ b=>?_⟩;exact C.le.trans (by simpa only[nP]using nj (csInf_le D (jq b)) ε)
namespace Af
lemma Ak.V5{V:Type*}[zH V][zT O V]{K:zD O V}(f:V->O)(r:O)(k:jk f K.space)(e:Ak K (K.space∩{p|f p=r})):Ak K (K.space \ {p|f p<r}):=by
 intro x T;have U:r<=f x:=xl T.2;rcases U.eq_or_lt with Q|Y8
 ·obtain⟨F,C,B,Z⟩:=e x ⟨T.1,Q.symm⟩;exact⟨F,C,B,λ p I=>⟨(Z I).1,not_lt.mpr (Z I).2.ge⟩⟩
 obtain⟨F,C,B⟩:=zB.mp T.1;refine⟨F,C,B,λ y A=>⟨K.convexHull_subset_space C A,?_⟩⟩;intro L;change f y<r at L;have S:=(zc O (F:z V)).segment_subset A B
 obtain⟨H,W,Q⟩:=(nk y x).isPreconnected.intermediate_value
  (nl O y x) (nm O y x) (k.mono (S.trans (K.convexHull_subset_space C))) ⟨L.le,Y8.le⟩
 obtain⟨E,i,Y,M⟩:=e H ⟨K.convexHull_subset_space C (S W),Q⟩;obtain⟨g,b,d,J⟩:=Iw F (F∩E) (K.indep C) q8;rw[qy,←K.convexHull_inter_convexHull C i]at J;have t:g H=b:=(J.subset ⟨S W,Y⟩).2;obtain⟨a,c,j,P,N,X⟩:=W;have D:0<a:=q4 j (by rintro rfl;simp_all)
 have R:=d y A;have h:=d x B;rw[←X,qb,z6,z6,zl,zl]at t
 have G:g y=b:=by
  by_contra s;nlinarith[vJ (λ u:O=>u*b) N,xG P (vL.mpr h),jh D (bB.mpr (q4 R s))]
 exact L.ne (M (J.symm.subset ⟨A,G⟩).2).2
end Af
namespace Ae
section
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zD O (yY Y)}(ρ:(yY Y)->(yY Y)->O)(R:O)
structure Db(Q:AB (H:=H) (X:=X) K) where
 step:Af.CA ρ R Q.T Q.P
 equivariant:CW (H:=H) step.next
 markedEquivariant:DB (H:=H) step.zero
def Db.Cx{Q:AB (H:=H) (X:=X) K}
  (A:Db ρ R Q):AB (H:=H) (X:=X) K where
 T:=A.step.next
 P:=A.step.zero
 equivariant:=A.equivariant
 markedEquivariant:=A.markedEquivariant
def AF.DC{n:l}(Q:AF (H:=H) (X:=X) K ρ R n)(cost:l->AB (H:=H) (X:=X) K->O)(Z:O):Prop:=∀i,i<n->∀A:Db ρ R (Q.wb (i+1)),cost i (Q.wb i)<=cost i A.Cx+Z
omit [zR Y] in
lemma P1{n:l}(Ev:AB (H:=H) (X:=X) K)(G:∀x,(Ev.T.1 x).wa=K)(L:∀x,Ev.P.1 x=K.space)(J:∀Q:AB (H:=H) (X:=X) K,vF (Db ρ R Q))(cost:l->AB (H:=H) (X:=X) K->O)(N:∀i Q,0<=cost i Q){ε:O}(E:0<ε):∃Q:AF (H:=H) (X:=X) K ρ R n,Q.DC ρ R cost ε:=by
 let Pair:=AB (H:=H) (X:=X) K
 have F (i:l) (Q:Pair):∃A:Db ρ R Q,
   ∀B:Db ρ R Q,cost i A.Cx<=cost i B.Cx+ε:=by
  let:=J Q
  exact P2 (λ A:Db ρ R Q=>cost i A.Cx)
   (λ A=>N i A.Cx) E
 let step (i:l) (Q:Pair):=(F i Q).choose;have M (i:l) (Q:Pair):=(F i Q).choose_spec;let seq:l->Pair:=Nat.rec Ev (λ k Q=>(step (n-(k+1)) Q).Cx);have C (k:l):seq (k+1)=(step (n-(k+1)) (seq k)).Cx:=rfl
 let Q:AF (H:=H) (X:=X) K ρ R n:={
  wb:=λ i=>seq (n-i)
  top:=by intro x;rw[Nat.sub_self];exact G x
  top_space:=by intro x;rw[Nat.sub_self];exact L x
  Bg:=by
   intro i D x;rw[show n-i=(n-(i+1))+1 by omega,C]
   exact(step _ _).step.Bg x
  wl:=by
   intro i D x;rw[show n-i=(n-(i+1))+1 by omega,C]
   exact(step _ _).step.subset x
  drop:=by
   intro i D x;rw[show n-i=(n-(i+1))+1 by omega,C]
   exact(step _ _).step.wh x
  wi:=by
   intro i D x;rw[show n-i=(n-(i+1))+1 by omega,C]
   exact(step _ _).step.wi x}
 refine⟨Q,?_⟩;intro i D A;change cost i (seq (n-i))<=cost i A.Cx+ε;rw[show n-i=(n-(i+1))+1 by omega,C,show n-(n-(i+1)+1)=i by omega]
 exact M i (seq (n-(i+1))) A
end
variable{H Y X:Type*}[zi H][zL H Y][zZ H Y][zR Y][zJ X][zf X][zL H X][zO X]{K:zG Y}{n:l}{ρ:(yY Y)->(yY Y)->O}{R:O}
omit [zZ H Y] [zf X] [zO X] in
lemma VP (Q:AF (H:=H) (X:=X) (yV K) ρ R n)(L:∀s∈K.faces,s.card<=n+1){j:l}(U:j<n)(A:Db ρ R (Q.wb (j+1)))(x:X){t:w (yY Y)}(J:t∈(A.Cx.T.1 x).wa.faces)(B:zA O (t:z (yY Y))⊆A.Cx.P.1 x):t.card<=j+1:=by
 obtain⟨S,M⟩:=A.step.Bg x
 obtain⟨F,G,E,D⟩:=S.Fm ((Q.wb (j+1)).P.marked x)
  (M.symm▸J) (B.trans (A.step.subset x))
 have C:=A.step.wh x F G E t J (x3 D B)
 have N:=(Q.wc x).C3
  (λ _ Z=>by
   obtain⟨s,Z,rfl⟩:=Z;exact qM.trans (L s Z)) (by omega:j+1<=n) G E
 omega
lemma Tl (o:zK Y)(Z:ub X)[up Z](reps:w (Ag K n))(B:∀U∈reps,(o.induce (U.1:z Y)).Connected)(Q:AF (H:=H) (X:=X) (yV K) ρ R n)(D:∀s∈K.faces,s.card<=n+1){j:l}(E:j<n)(A:Db ρ R (Q.wb (j+1))):Ct o Z reps A.Cx j < ∞:=by apply La o Z reps B;intro x t F C;exact VP Q D E A x F C
end Ae
namespace Af
section
variable{V X I:Type*}[zH V][zT O V][zJ X]{K:zD O V}
omit [zJ X] in
lemma UP(H:V->V->O)(P Z:z V)(f:I->V->O)(B:I->z X)(x:X){t R:O}(S:P⊆K.space)(M:Ee H (P \ Z) (2*R))(e:∀i,jk (f i) K.space)(N:∀i,∀p∈K.space,∀q∈K.space,H p q<=f i p+f i q)(u:t<=R):Ee H (P \ Cw P Z (λ i=>{p|f i p<t}) (λ i=>{p|f i p=t}) B x) (2*R):=by
 intro C c Q p T q U;have E:∀y∈C,y∈P:=λ y A=>(Q A).1
 have F:∀i,x∈B i->∀y∈C,f i y≠t:=by
  intro i G y A J
  exact(Q A).2 (Or.inr ⟨E y A,z0.mpr ⟨i,by
   simpa only[G,xN,qP]using J⟩⟩)
 by_cases D:∃i,x∈B i/\∃y∈C,f i y<t
 ·obtain⟨i,G,y,A,J⟩:=D
  have b:∀r∈C,f i r<t:=by
   intro r k;by_contra a
   obtain⟨s,W,d⟩:=c.intermediate_value A k
    ((e i).mono (λ s W=>S (E s W))) ⟨J.le,xl a⟩
   exact F i G s W d
  have h:=N i p (S (E p T)) q (S (E q U));have g:=b p T;have j:=b q U;linarith
 ·apply M C c _ p T q U;intro y A;refine⟨E y A,?_⟩;intro Y;apply(Q A).2;apply Or.inl;refine⟨Y,?_⟩;intro L;obtain⟨i,L⟩:=z0.mp L;by_cases G:x∈B i
  ·simp only[G,xN]at L;exact D ⟨i,G,y,A,L⟩
  ·simp only[G,x2,xB]at L
end
variable{V X I J:Type*}[zH V][zT O V][zJ X]{K:zD O V}
omit [zJ X] in
lemma Dz.W9{T S:zD O V}
  {P Z W:z V} (D:Dz T S P Z)
  (Y:Ak S Z) (a:J->V→ₗ[O]O) (b:J->O)
  (N:∀j,Ak S (S.space∩{p|a j p=b j}))
  (R:∀F∈T.faces,∀j,∃v∈F,a j v≠b j)
  (X:W⊆Z∪⋃ j,S.space∩{p|a j p=b j}):
  Dz T S P W:=by
 let A:Option J->z V:=λ oZ=>match oZ with
  | none=>Z
  | some j=>S.space∩{p|a j p=b j}
 have U (j:Option J):Ak S (A j):=by
  cases j with
  | none=>exact Y
  | some j=>exact N j
 intro F M Q E K C
 have L:zA O (E:z V)⊆⋃ j,A j:=by
  intro p B;rcases X (C B).2 with h|h
  ·exact z0.mpr ⟨none,h⟩
  ·obtain⟨j,G⟩:=z0.mp h;exact z0.mpr ⟨some j,G⟩
 obtain⟨j,G⟩:=Ak.Kp U K L;cases j with
 | none=>exact D F M Q E K (λ p B=>⟨(C B).1,G B⟩)
 | some j=>
  exact Jq (S.indep K)
   ((zW O _).trans (λ p B=>(C B).1)) (a j) (b j)
   (λ p B=>(G (zW O _ B)).2) (R F M j)
end Af
section
variable{H Y C:Type*}[zi H][zL H Y][zZ H Y][z2 C]
lemma Ra(S:C->w Y)(s:w Y):{j:H×C | ∃R∈S j.2,j.1•R∈s}.Finite:=by
 have B:(⋃ i:C,(λ h:H=>(h,i)) ''
   (⋃ R∈(S i:z Y),{h:H|h•R∈s})).Finite:=by
  apply r1;intro i;apply Set.Finite.image;apply lF (S i).finite_toSet;intro R _
  exact lG (λ h _ k _ Z=>j2 h k R Z)
   s.finite_toSet
 apply B.subset;rintro⟨h,i⟩ ⟨R,E,D⟩;exact z0.mpr ⟨i,h,qR.mpr ⟨R,E,D⟩,rfl⟩
end
namespace Ai
variable{H Y C:Type*}[zi H][zL H Y][zZ H Y][zR Y][z2 C](o:zK Y)[o.LocallyFinite](m:o.Connected)[mY:zt Y](hm:mY=Am o m){n:l}(hn:0<n)(K:zG Y)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(Yq:∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)(hi:∀h:H,q7 (λ y:Y=>h•y))
include hm hn hK Yq hi
lemma QX(c:C->Ac Y){R:O}(U:0<=R)(s:w (yY Y))(X:s∈(yV K).faces):{j:H×C|({v|Al o m K n (j.1•c j.2) v<=R}∩zA O (s:z (yY Y))).Nonempty}.Finite:=by
 subst mY;let:=Am o m;let S:=λ i=>CF o (c i) n R;obtain⟨σ,J,rfl⟩:=X;apply(Ra (H:=H) S σ).subset;rintro⟨h,i⟩ ⟨v,G,B⟩
 have M:v∈(yV K).space:=(yV K).convexHull_subset_space ⟨σ,J,rfl⟩ B
 let p:=Br K ⟨v,M⟩;have N:p.coeff=v:=Bm K _;have L:=B8 K ⟨v,M⟩
 have E:p.coeff.support⊆σ:=by
  rw[za]at B;have W:=(CI σ)▸B;exact N.symm▸W.2.2
 have Q:Ac.Aw n (h•c i) p<=R:=by
  change Al o m K n (h•c i) v<=R at G;rw[←N,Di o m K n _ p L]at G;exact G
 have T:=Ji o m rfl hn K hK Yq hi c h i p L U Q;obtain⟨y,P⟩:=p.CH;have D:=(AT.HO h p (S i)).mp T P;obtain⟨I,Z,V⟩:=q1.mp D;refine⟨I,Z,?_⟩;have F:h•I=y:=V;rw[F];exact E P
end Ai
namespace Af.AW
variable{V X:Type*}[zH V][zT O V][zJ X][zf X]{K:zD O V}
lemma OZ(T:AW X K)(C:K.faces.Countable){J:Type*}[zV J](a:J->V->O):{t:O | ¬∀x s,s∈(T.1 x).wa.faces->∀j y,y∈s->a j y≠t}.Countable:=by
 let bad:z O:=⋃ j,a j '' (⋃ x,(T.1 x).wa.vertices);have D:bad.Countable:=r2 λ j=>(T.Hp C).image (a j);apply D.mono;intro t B;simp only[qP,not_forall,not_not]at B;obtain⟨x,s,F,j,y,G,E⟩:=B
 exact z0.mpr ⟨j,y,z0.mpr ⟨x,(T.1 x).wa.down_closed F (xV.mpr G)
   (kB _)⟩,E⟩
end Af.AW
section
def Mm{n:l}(T:zK (yW n))(B:T.IsTree)(j:l):ub (yW n->O):=Measure.map (AO T B) μHE[j]
lemma WD{n:l}(T:zK (yW n))(B:T.IsTree)(j:l)(Q:z (yW n->O)):Mm T B j Q=Bz T B j Q:=((Hm T B).measurableEmbedding (Mq T B)).map_apply _ _
def Ir{n:l}(o:zK (yW n))(j:l):ub (yW n->O):=(zx (De o):ℝ≥0∞)⁻¹• ∑T:De o,Mm T.1 T.2.2 j
lemma Vg{n:l}(o:zK (yW n))(j:l)(Q:z (yW n->O)):Ir o j Q=AZ o j Q:=by
 simp only[Ir,Measure.smul_apply,Measure.finsetSum_apply,WD,zl,AZ,bl,uE]
lemma S3{E:Type*}[zO E](W:ub E)
  (P Z U S:z E) (B:z5 U):
  W ((Z \ U)∪(P∩S))+W (Z∩U)<=W Z+W (P∩S):=by
 calc
  _<=(W (Z \ U)+W (P∩S))+W (Z∩U):=bm (measure_union_le _ _) _
  _=(W (Z \ U)+W (Z∩U))+W (P∩S):=by ac_rfl
  _=_:=by rw[measure_sdiff_add_inter Z B]
end
section
section
variable{Y:Type*}[zR Y]
def A0{n:l}(s:w Y)(B:s.card=n+1):(yW n->O)→ₗ[O](yY Y):=(ve O O (λ i=>(AE s B i).1)).comp (lL O O (yW n)).symm.toLinearMap
omit [zR Y] in
lemma EA{n:l}(s:w Y)(B:s.card=n+1)(p:yW n->O):AN s B (A0 s B p)=p:=by
 ext i
 change(xc (λ i=>(AE s B i).1)
  ((lL O O (yW n)).symm p))
  (AE s B i).1=p i
 have C:zN (λ i=>(AE s B i).1):=Subtype.val_injective.comp (AE s B).injective
 rw[Finsupp.Sz C];exact uk ((lL O O (yW n)).apply_symm_apply p) i
omit [zR Y] in
lemma F0{n:l}(s:w Y)(B:s.card=n+1)(p:yW n->O):(A0 s B p).support⊆s:=by
 let f:yW n ↪ Y:=⟨λ i=>(AE s B i).1,Subtype.val_injective.comp (AE s B).injective⟩
 change(xc f _).support⊆s;rw[←Finsupp.embDomain_eq_mapDomain,Finsupp.support_embDomain];intro y C;obtain⟨i,_,rfl⟩:=q1.mp C;exact(AE s B i).2
lemma E7{n:l}(s:w Y)(B:s.card=n+1){p:yY Y}(E:p.support⊆s):A0 s B (AN s B p)=p:=by
 let q:=A0 s B (AN s B p);have F:=F0 s B (AN s B p);ext y;by_cases C:y∈s
 ·obtain⟨i,D⟩:=(AE s B).surjective ⟨y,C⟩;have h:=uk (EA s B (AN s B p)) i;change q (AE s B i).1=p (AE s B i).1 at h;simpa only[D]using h
 ·exact(qD.mp (λ h=>C (F h))).trans
   (qD.mp (λ h=>C (E h))).symm
omit [zR Y] in
lemma LV{n:l}(s:w Y)(B:s.card=n+1):zN (A0 s B):=Function.HasLeftInverse.injective ⟨AN s B,EA s B⟩
lemma Vp{n:l}(s:w Y)(B:s.card=n+1)(Q:z (yY Y))(D:∀p∈Q,p.support⊆s):A0 s B ⁻¹' Q=AN s B '' Q:=by
 ext p;constructor
 ·intro E;exact⟨A0 s B p,E,EA s B p⟩
 ·rintro⟨q,C,rfl⟩;change A0 s B (AN s B q)∈Q;rw[E7 s B (D q C)];exact C
def FL{n:l}(o:zK (yW n))(s:w Y)(B:s.card=n+1)(j:l):@ub (yY Y) (uh (yY Y)):=@Measure.map _ _ _ (uh (yY Y)) (A0 s B) (Ir o j)
lemma Li{n:l}(o:zK (yW n))(s:w Y)(B:s.card=n+1)(j:l)(Q:z (yY Y))(C:∀p∈Q,p.support⊆s):FL o s B j Q=AZ o j (AN s B '' Q):=by
 let:zO (yY Y):=uh (yY Y);let:uc (yY Y):=⟨rfl⟩;unfold FL
 have D:MeasurableEmbedding (A0 s B):=(A0 s B).continuous_of_finiteDimensional.measurableEmbedding
   (LV s B)
 rw[D.map_apply,Vp s B Q C,Vg]
end
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]
lemma EC(s:w Y){p:yY Y}(C:p∈AL s):p.support⊆s:=by
 have B:=qN C
 rw[show(Aj s:z (yY Y))=(λ y=>z8 y (1:O)) '' (s:z Y) from za]at B
 rw[CI s]at B;exact B.2.2
lemma Lj{K:zG Y}{n:l}(o:zK Y)(Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(j:l)(x:X):DQ o Q Z j x=FL (BZ o Z.1 Z.2.2) Z.1 Z.2.2 j (Q.P.1 x∩AL Z.1):=by
 symm
 exact Li _ _ _ _ _
  (λ p U=>EC Z.1 U.2)
end
section
variable{n:l}
def BX(e:q2 (yW n)):(yW n->O) ≃ₗ[O] (yW n->O) where
 toFun p:=p∘e.symm
 invFun p:=p∘e
 left_inv p:=by ext i;simp
 right_inv p:=by ext i;simp
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma V3(e:q2 (yW n))(p:yW n->O):∑i,BX e p i=∑i,p i:=e.symm.sum_comp p
lemma UH(e:q2 (yW n))(i:yW n):BX e (Pi.single i 1)=Pi.single (e i) 1:=by
 ext j;change(Pi.single i 1:yW n->O) (e.symm j)=(Pi.single (e i) 1:yW n->O) j;simp only[Pi.single_apply];by_cases h:e.symm j=i
 ·have B:j=e i:=by simpa using vJ e h
  simp[B]
 ·have B:j≠e i:=λ k=>h (by simp[k])
  simp[h,B]
def BG(u v:yW n):yW n->O:=Pi.single u 1-Pi.single v 1
lemma VW(u v:yW n):∑i,BG u v i=0:=by simp[BG,Pi.sub_apply,qT]
lemma UI(e:q2 (yW n))(u v:yW n):BX e (BG u v)=BG (e u) (e v):=by simp only[BG,qp,UH]
lemma N3{p q:yW n->O}
  (C:∑i,p i=∑i,q i) (B:∀i:vB n,p i.succ=q i.succ):p=q:=by
 ext i;induction i using uK with
 | zero=>
  rw[jr,jr]at C
  have D:=zX (s₁:=zE) (by rfl:(zE:w (vB n))=zE)
   (λ i _=>B i)
  linarith
 | succ i=>exact B i
lemma Mp(T:zK (yW n))(B:T.IsTree)(x y:qd O (vB n)):AO T B x-AO T B y=∑j,(x.ofLp j-y.ofLp j)•BG ((An T B j).1.out.1) ((An T B j).1.out.2):=by
 apply N3
 ·simp only[Pi.sub_apply,qT]
  rw[show(∑i,AO T B x i)=1 from GU _,show(∑i,AO T B y i)=1 from GU _]
  simp only[vM,xS,Pi.smul_apply,zl];rw[v8];simp only[←qi,VW,x7,lM]
 ·intro i;simp only[AO,Dh,Pi.sub_apply,xS,Pi.smul_apply,zl]
  change(∑j,BW T B i j*x.ofLp j) -
   (∑j,BW T B i j*y.ofLp j)=_
  rw[←qT];apply zX rfl;intro j _
  have C:BW T B i j=BG
    ((An T B j).1.out.1) ((An T B j).1.out.2) i.succ:=by
   simp[BW,B7,BI,BG,Pi.single_apply]
  rw[C];ring
lemma WN(T:zK (yW n))(B:T.IsTree)(j:vB n):B6 T B (BG ((An T B j).1.out.1) ((An T B j).1.out.2))=u8 2 (Pi.single j 1):=by
 have D:=Mp T B (u8 2 (Pi.single j 1)) 0
 have C:AO T B (u8 2 (Pi.single j 1))-AO T B 0=
   BG ((An T B j).1.out.1) ((An T B j).1.out.2):=by
  simpa only[WithLp.ofLp_zero,Pi.zero_apply,vP,Pi.single_apply,nn,qv,kR,lB,qE,xN]using D
 rw[←C,qp,GW,GW,vP]
def BM(T U:zK (yW n))(B:T.IsTree)(C:U.IsTree)(e:T ≃g U):q2 (vB n):=(An T B).trans (e.mapEdgeSet.trans (An U C).symm)
lemma SE(T U:zK (yW n))(B:T.IsTree)(C:U.IsTree)(e:T ≃g U)(j:vB n):(e ((An T B j).1.out.1)=(An U C (BM T U B C e j)).1.out.1/\e ((An T B j).1.out.2)=(An U C (BM T U B C e j)).1.out.2)\/(e ((An T B j).1.out.1)=(An U C (BM T U B C e j)).1.out.2/\e ((An T B j).1.out.2)=(An U C (BM T U B C e j)).1.out.1):=by
 apply Sym2.eq_iff.mp
 have E:s((An U C (BM T U B C e j)).1.out.1,(An U C (BM T U B C e j)).1.out.2)=(An U C (BM T U B C e j)).1:=(An U C (BM T U B C e j)).1.out_eq
 rw[E]
 have h:An U C (BM T U B C e j)=
   e.mapEdgeSet (An T B j):=by simp[BM]
 rw[h]
 change s(e ((An T B j).1.out.1),e ((An T B j).1.out.2))=Sym2.map e ((An T B j).1)
 have D:s((An T B j).1.out.1,(An T B j).1.out.2)=(An T B j).1:=(An T B j).1.out_eq
 exact vJ (Sym2.map e) D
lemma Qc(T U:zK (yW n))(B:T.IsTree)(C:U.IsTree)(e:T ≃g U):∃Z:vB n->O,(∀j,Z j^2=1)/\∀j,BX e.toEquiv (BG ((An T B j).1.out.1) ((An T B j).1.out.2))=Z j• BG ((An U C (BM T U B C e j)).1.out.1) ((An U C (BM T U B C e j)).1.out.2):=by
 have F:∀j:vB n,∃a:O,a^2=1/\BX e.toEquiv (BG ((An T B j).1.out.1)
    ((An T B j).1.out.2))=a•
   BG ((An U C (BM T U B C e j)).1.out.1)
    ((An U C (BM T U B C e j)).1.out.2):=by
  intro j;rw[UI]
  change ∃a:O,a^2=1/\BG (e ((An T B j).1.out.1))
    (e ((An T B j).1.out.2))=a•
   BG ((An U C (BM T U B C e j)).1.out.1)
    ((An U C (BM T U B C e j)).1.out.2)
  rcases SE T U B C e j with⟨D,E⟩ | ⟨D,E⟩
  ·refine⟨1,by norm_num,?_⟩
   simpa only[qv]using congrArg₂ BG D E
  ·refine⟨-1,by norm_num,?_⟩
   rw[D,E];simp[BG]
 choose Z W N using F
 exact⟨Z,W,N⟩
def FY(π:q2 (vB n))(ε:vB n->O):qd O (vB n)→ₗ[O]qd O (vB n) where
 toFun x:=u8 2 (λ j=>ε (π.symm j)*x.ofLp (π.symm j))
 map_add' x y:=by ext j;simp[uD]
 map_smul' a x:=by ext j;simp[mul_left_comm]
lemma Va(π:q2 (vB n))(Z:vB n->O)(B:∀j,Z j^2=1):q7 (FY π Z):=by
 apply AddMonoidHomClass.isometry_of_norm;intro x
 have C:‖FY π Z x‖^2=‖x‖^2:=by
  simp only[td];change(∑j,(Z (π.symm j)*x.ofLp (π.symm j))^2)=∑j,x.ofLp j^2
  simp_rw [mul_pow,B,qo]
  exact π.symm.sum_comp (λ j:vB n=>x.ofLp j^2)
 nlinarith[uC (FY π Z x),uC x]
lemma Vb(π:q2 (vB n))(Z:vB n->O)(x:qd O (vB n)):FY π Z x=∑j,(x.ofLp j*Z j)•u8 2 (Pi.single (π j) 1):=by
 ext k
 change Z (π.symm k)*x.ofLp (π.symm k)=(∑j,(x.ofLp j*Z j)•(u8 2 (Pi.single (π j) 1):qd O (vB n))).ofLp k
 simp only[WithLp.ofLp_sum,xS,WithLp.ofLp_smul,Pi.smul_apply,zl,Pi.single_apply]
 rw[xb (π.symm k)]
 ·simp[uE]
 ·intro j _ C;have B:k≠π j:=λ U=>C (by simpa using vJ π.symm U.symm)
  simp[B]
 ·simp
lemma WT(T U:zK (yW n))(B:T.IsTree)(C:U.IsTree)(e:T ≃g U)(Z:vB n->O)(D:∀j,BX e.toEquiv (BG ((An T B j).1.out.1) ((An T B j).1.out.2))=Z j•BG ((An U C (BM T U B C e j)).1.out.1) ((An U C (BM T U B C e j)).1.out.2))(x y:qd O (vB n)):B6 U C (BX e.toEquiv (AO T B x)) - B6 U C (BX e.toEquiv (AO T B y))=FY (BM T U B C e) Z (x-y):=by
 rw[←qp,←qp,Mp]
 simp_rw [qa,z6,D,z6,WN,uN]
 rw[Vb];rfl
lemma WS(T U:zK (yW n))(B:T.IsTree)(C:U.IsTree)(e:T ≃g U):q7 (λ x=>B6 U C (BX e.toEquiv (AO T B x))):=by obtain⟨Z,D,E⟩:=Qc T U B C e;apply Isometry.of_dist_eq;intro x y;rw[np,WT T U B C e Z E,qp,←np];exact(Va _ Z D).dist_eq x y
lemma WH(T U:zK (yW n))(B:T.IsTree)(C:U.IsTree)(e:T ≃g U)(j:l)(Q:z (yW n->O))(F:Q⊆{p | ∑i,p i=1}):Bz U C j (BX e.toEquiv '' Q)=Bz T B j Q:=by
 have G:BX e.toEquiv '' Q⊆{p | ∑i,p i=1}:=by
  rintro _ ⟨p,D,rfl⟩;simpa only[qP,V3]using F D
 unfold Bz;rw[Ms U C _ G]
 have E:B6 U C '' (BX e.toEquiv '' Q)=(λ x=>B6 U C (BX e.toEquiv (AO T B x))) ''
    (AO T B ⁻¹' Q):=by
  ext R;constructor
  ·rintro⟨_,⟨p,D,rfl⟩,rfl⟩;refine⟨B6 T B p,?_,?_⟩
   ·simpa only[x4,IJ T B p (F D)]using D
   ·change B6 U C (BX e.toEquiv (AO T B (B6 T B p)))=_;rw[IJ T B p (F D)]
  ·rintro⟨x,J,rfl⟩;exact⟨_,⟨AO T B x,J,rfl⟩,rfl⟩
 rw[E];exact(WS T U B C e).euclideanHausdorffMeasure_image _
end
section
variable{n:l}
def Ix(o:zK (yW n))(e:q2 (yW n)):De o ≃ De (e.simpleGraph o):=Equiv.subtypeEquiv e.simpleGraph (λ T=>by
  constructor
  ·rintro⟨B,C⟩;exact⟨λ _ _ h=>B h,((lN e.symm T).isTree_iff).mpr C⟩
  ·rintro⟨B,C⟩;refine⟨?_,((lN e.symm T).isTree_iff).mp C⟩;intro v R D;have h:=B (show(e.simpleGraph T).Adj (e v) (e R) by simpa using D)
   simpa using h)
lemma Vk(o:zK (yW n))(e:q2 (yW n))(j:l)(Q:z (yW n->O))(B:Q⊆{p | ∑i,p i=1}):AZ (e.simpleGraph o) j (BX e '' Q)=AZ o j Q:=by
 unfold AZ;rw[←Fintype.card_congr (Ix o e)];congr 1;rw[←(Ix o e).sum_comp];apply zX rfl;intro T _
 exact WH T.1 (e.simpleGraph T.1) T.2.2
  (Ix o e T).2.2 (lN e.symm T.1).symm j Q B
end
section
variable{Y Z:Type*}[zR Y][zR Z]
lemma Rc(e:Y ≃ Z)(y:Y):qH (R:=O) e (z8 y (1:O))=z8 (e y) 1:=by
 ext J;change(z8 y (1:O)) (e.symm J)=(z8 (e y) 1) J;simp only[xQ]
 have B:y=e.symm J↔e y=J:=⟨λ h=>by rw[h,rU],
  λ h=>by rw[←h,xF]⟩
 simp[B]
lemma LW(e:Y ≃ Z)(s:w Y):(Aj (s.map e.toEmbedding):z (Z→₀ O))=qH (R:=O) e '' (Aj s:z (yY Y)):=by simp only[Aj,za,xJ,jP];congr 1;funext y;exact(Rc e y).symm
lemma Vy(e:Y ≃ Z)(s:w Y):AL (s.map e.toEmbedding)=qH (R:=O) e '' AL s:=by
 unfold AL;rw[LW]
 have B:zA O (qH (R:=O) e '' (Aj s:z (yY Y)))=(HE e).toAffineIsometryEquiv.toAffineIsometry ''
    zA O (Aj s:z (yY Y)):=((qH (R:=O) e).toLinearMap.image_convexHull _).symm
 rw[B];exact(HE e).toAffineIsometryEquiv.toAffineIsometry.intrinsicInterior_image _
def B0{n:l}(e:Y ≃ Z)(s:w Y)(B:s.card=n+1):q2 (yW n):=((AE s B).trans (Finset.equivMap e.toEmbedding s)).trans (AE (s.map e.toEmbedding) (by simpa using B)).symm
omit [zR Y] [zR Z] in
lemma Iu{n:l}(e:Y ≃ Z)(s:w Y)(B:s.card=n+1)(i:yW n):(AE (s.map e.toEmbedding) (by simpa using B)
   (B0 e s B i)).1=e (AE s B i).1:=by simp[B0]
omit [zR Y] [zR Z] in
lemma Vn{n:l}(e:Y ≃ Z)(s:w Y)(B:s.card=n+1)(p:yY Y):AN (s.map e.toEmbedding) (by simpa using B) (qH (R:=O) e p)=
   BX (B0 e s B) (AN s B p):=by
 ext j;obtain⟨i,rfl⟩:=(B0 e s B).surjective j
 change p (e.symm (AE (s.map e.toEmbedding) _ (B0 e s B i)).1)=p (AE s B ((B0 e s B).symm (B0 e s B i))).1
 rw[Iu,xF,xF]
omit [zR Y] [zR Z] in
lemma Vr{n:l}(e:Y ≃ Z)(s:w Y)(B:s.card=n+1)(o:zK Y)(Δ:zK Z)(C:∀u v,Δ.Adj (e u) (e v)↔o.Adj u v):BZ Δ (s.map e.toEmbedding) (by simpa using B)=
   (B0 e s B).simpleGraph (BZ o s B):=by
 ext a b;obtain⟨u,rfl⟩:=(B0 e s B).surjective a;obtain⟨v,rfl⟩:=(B0 e s B).surjective b
 change Δ.Adj (AE (s.map e.toEmbedding) _ (B0 e s B u)).1
  (AE (s.map e.toEmbedding) _ (B0 e s B v)).1↔
  o.Adj (AE s B ((B0 e s B).symm (B0 e s B u))).1
   (AE s B ((B0 e s B).symm (B0 e s B v))).1
 rw[Iu,Iu,xF,xF]
 exact C _ _
omit [zR Z] in
lemma TK{n:l}(e:Y ≃ Z)(s:w Y)(B:s.card=n+1)(o:zK Y)(Δ:zK Z)(D:∀u v,Δ.Adj (e u) (e v)↔o.Adj u v)(j:l)(Q:z (yY Y))(C:Q⊆zA O (Aj s:z (yY Y))):AZ (BZ Δ (s.map e.toEmbedding) (by simpa using B)) j
   (AN (s.map e.toEmbedding) (by simpa using B) '' (qH (R:=O) e '' Q))=
   AZ (BZ o s B) j (AN s B '' Q):=by
 rw[Vr e s B o Δ D,jP]
 have E:(λ p=>AN (s.map e.toEmbedding) (by simpa using B)
   (qH (R:=O) e p))=(λ p=>BX (B0 e s B) (AN s B p)):=funext (Vn e s B)
 rw[E,←jP];apply Vk;rintro _ ⟨p,F,rfl⟩;exact FZ s B (C F)
end
section
open scoped Pointwise
variable{H Y:Type*}[zi H][zL H Y][zR Y](K:zG Y)(n:l)(Yq:∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)
lemma F3(h:H)(s:w Y):h•s=s.map (zM h).toEmbedding:=by ext y;simp only[Finset.mem_smul_finset,q1];rfl
abbrev BK:zL H (Ag K n) where
 smul h σ:=⟨h•σ.1,by rw[F3];exact Yq h σ.1 σ.2.1,
  by simpa only[lO]using σ.2.2⟩
 one_smul σ:=z3 (qv H σ.1)
 mul_smul h k σ:=z3 (x1 h k σ.1)
lemma L0(Z:Ag K n):letI:=BK K n Yq
  zY H Z=zY H Z.1:=by let:=BK K n Yq;ext h;change(h•Z=Z)↔h•Z.1=Z.1;exact⟨λ U=>vJ uo U,λ U=>z3 U⟩
lemma Dm[zZ H Y](Z:Ag K n):letI:=BK K n Yq
  vE (zY H Z):=by
 let:=BK K n Yq;rw[L0 K n Yq];obtain⟨v,D⟩:=xM.mp (by rw[Z.2.2];omega:0<Z.1.card)
 let f:zY H Z.1->Z.1:=λ h=>⟨h.1•v,by
  have B:=lK (a:=h.1) D;rw[h.2]at B;exact B⟩
 apply Finite.of_injective f;intro h k C;exact z3 (j2 h.1 k.1 v (vJ uo C))
end
namespace Bv
section
open scoped Pointwise
variable{H T:Type*}[zi H][zL H T]
def Ez(a:T)(b:xg H a):H:=b.2.choose
@[simp] lemma Ij (a:T)(b:xg H a):Ez a b•a=b.1:=b.2.choose_spec
def Lg(a:T):xg H a×zY H a ≃ H where
 toFun p:=Ez a p.1*p.2.1
 invFun h:=(⟨h•a,⟨h,rfl⟩⟩,⟨(Ez a ⟨h•a,⟨h,rfl⟩⟩)⁻¹*h,by
  rw[MulAction.mem_stabilizer_iff,x1];exact(eq_inv_smul_iff.mpr (Ij a ⟨h•a,⟨h,rfl⟩⟩)).symm⟩)
 left_inv p:=by
  have B:(Ez a p.1*p.2.1)•a=p.1.1:=by
   rw[x1,p.2.2,Ij]
  apply Prod.ext
  ·exact z3 B
  ·apply z3;dsimp
   have C:(⟨(Ez a p.1*p.2.1)•a,⟨Ez a p.1*p.2.1,rfl⟩⟩:xg H a)=p.1:=z3 B
   rw[C,nq]
 right_inv h:=by simp
@[simp] lemma TD (a:T)(p:xg H a×zY H a):Lg a p•a=p.1.1:=by change(Ez a p.1*p.2.1)•a=_;rw[x1,p.2.2,Ij]
lemma V1(a:T)[vE (zY H a)](f:T->ℝ≥0∞):(∑' h:H,f (h•a))=(xa (zY H a):ℝ≥0∞)*∑' b:xg H a,f b.1:=by let:=xn (zY H a);rw[←(Lg (H:=H) a).tsum_eq (λ h=>f (h•a))];simp only[TD];rw[ENNReal.tsum_prod (f:=λ(b:xg H a) (_:zY H a)=>f b.1)];simp only[u7,x6,xU,uH];rw[ENNReal.tsum_mul_left,vm]
lemma Ts(a:T)[vE (zY H a)](f:T->ℝ≥0∞):(xa (zY H a):ℝ≥0∞)⁻¹*(∑' h:H,f (h•a))=∑' b:xg H a,f b.1:=by
 rw[V1,←zd];have B:xa (zY H a)≠0:=Nat.card_pos.ne';rw[ENNReal.inv_mul_cancel (by exact_mod_cast B) (by simp),qo]
lemma Tr(a:T)[vE (zY H a)](f:T->ℝ≥0∞):(xa (zY H a):ℝ≥0∞)⁻¹*(∑' h:H,f (h⁻¹•a))=∑' b:xg H a,f b.1:=by
 have B:(∑' h:H,f (h⁻¹•a))=∑' h:H,f (h•a):=(Equiv.inv H).tsum_eq (λ h=>f (h•a))
 rw[B];exact Ts a f
lemma To(f:T->ℝ≥0∞)[∀a:T,vE (zY H a)]:(∑' oZ:z1 H T,(xa (zY H oZ.out):ℝ≥0∞)⁻¹*∑' h:H,f (h⁻¹•oZ.out))=∑' a:T,f a:=by simp only[Tr];rw[←ENNReal.tsum_sigma];exact(MulAction.selfEquivSigmaOrbits H T).symm.tsum_eq f
end
section
variable{H T X:Type*}[zi H][zL H T][zL H X][zV H][zV T][zO X]
def Dr(B:z X)(f:T->X->ℝ≥0∞)(a:T)(h:H)(x:X):ℝ≥0∞:=B.indicator (f (h⁻¹•a)) (h⁻¹•x)
omit [zV H] [zV T] in
lemma SY(Z:ub X)(C:∀h:H,uj (λ x:X=>h•x) Z Z)(B:z X)(D:z5 B)(f:T->X->ℝ≥0∞)(E:∀a,vG (f a))(a:T)(h:H):vG (Dr B f a h):=((E (h⁻¹•a)).indicator D).comp (C h⁻¹).measurable
omit [zV H] [zV T] in
lemma RU(μ:ub X)(C:∀h:H,uj (λ x:X=>h•x) μ μ)(B:z X)(D:z5 B)(f:T->X->ℝ≥0∞)(E:∀a,vG (f a))(a:T)(h:H):(∫⁻ x,Dr B f a h x ∂μ)=∫⁻ x in B,f (h⁻¹•a) x ∂μ:=by unfold Dr;rw[(C h⁻¹).lintegral_comp ((E _).indicator D),nr D]
lemma Tn(μ:ub X)
  (C:∀h:H,uj (λ x:X=>h•x) μ μ)
  (B:z X) (E:z5 B) (f:T->X->ℝ≥0∞)
  (D:∀a,vG (f a))
  [∀a:T,vE (zY H a)]:(∑' oZ:z1 H T,(xa (zY H oZ.out):ℝ≥0∞)⁻¹*
    ∫⁻ x,∑' h:H,Dr B f oZ.out h x ∂μ)=
   ∫⁻ x in B,∑' a:T,f a x ∂μ:=by
 calc
  _=∑' oZ:z1 H T,(xa (zY H oZ.out):ℝ≥0∞)⁻¹*
    ∑' h:H,∫⁻ x in B,f (h⁻¹•oZ.out) x ∂μ:=by
     apply kS;intro oZ;congr 1;rw[bn (λ h=>(SY μ C B E f D oZ.out h).aemeasurable)];exact kS (λ h=>RU μ C B E f D oZ.out h)
  _=∑' a:T,∫⁻ x in B,f a x ∂μ:=To (λ a=>∫⁻ x in B,f a x ∂μ)
  _=_:=(bn (λ a=>(D a).aemeasurable)).symm
end
open scoped Pointwise
variable{H T:Type*}[zi H][zL H T][vE (z1 H T)]
def Cf:w T:=letI:=xn (z1 H T)
 (zE:w (z1 H T)).image lP
lemma V0(f:T->ℝ≥0∞):(∑a∈Cf (H:=H) (T:=T),f a)=∑' oZ:z1 H T,f oZ.out:=by let:=xn (z1 H T);rw[u7];exact vY (λ a _ b _ h=>Quotient.out_injective h)
end Bv
section
lemma S2{E A:Type*}[zO E][zV A]
  (W:ub E) (P Z:z E) (U S:A->z E)
  (B:∀a,z5 (U a))
  (D:ul (λ a b=>vH (U a) (U b))):W ((Z \ ⋃ a,U a)∪(P∩⋃ a,S a))+∑' a,W (Z∩U a)<=
   W Z+∑' a,W (P∩S a):=by
 have C:W (Z∩⋃ a,U a)=∑' a,W (Z∩U a):=by
  calc
   W (Z∩⋃ a,U a)=(W.restrict Z) (⋃ a,U a):=by
    rw[Measure.restrict_apply (kT B),lQ]
   _=∑' a,(W.restrict Z) (U a):=bo D B
   _=_:=by
    apply kS;intro a;rw[Measure.restrict_apply (B a),lQ]
 rw[←C];apply(S3 W P Z _ _ (kT B)).trans;apply nj;rw[Set.inter_iUnion];exact bp _
lemma OY{E:Type*}[zO E](U:ub E)(Z:z E){f:E->O}(B:vG f):{t:O|U (Z∩{p|f p<=t})≠U (Z∩{p|f p<t})}.Countable:=by
 have F:=countable_meas_le_ne_meas_lt (U.restrict Z) (λ p=>(-f p:O))
 have D:{t:O|U (Z∩{p|f p<=t})≠U (Z∩{p|f p<t})}⊆
   Neg.neg ⁻¹' {t:O|(U.restrict Z) {p|t<=-f p}≠
    (U.restrict Z) {p|t < -f p}}:=by
  intro t C;change U (Z∩{p|f p<=t})≠U (Z∩{p|f p<t}) at C;change(U.restrict Z) {p | -t<=-f p}≠(U.restrict Z) {p | -t < -f p}
  simpa only[b9,ns,Measure.restrict_apply (jo B q9),Measure.restrict_apply (j7 B q9),lQ]using C
 exact(F.preimage neg_injective).mono D
lemma Tb{I Z M N ε:ℝ≥0∞}
  (D:I<∞) (C:I<=Z+ε) (B:Z+M<=I+N):M<=N+ε:=by
 have E:I+M<=I+(N+ε):=by
  calc
   I+M<=(Z+ε)+M:=bm C M
   _=(Z+M)+ε:=by ac_rfl
   _<=(I+N)+ε:=bm B ε
   _=I+(N+ε):=by ac_rfl
 exact(ENNReal.add_le_add_iff_left D.ne).mp E
lemma Tq{X T:Type*}[zO X](N:ub X)(reps:w T)(R:T->ℝ≥0∞)(U W removed inserted:T->X->ℝ≥0∞)(D:∀Z∈reps,vG (W Z))(E:∀Z∈reps,vG (U Z))(B:∀Z∈reps,∀x,W Z x+removed Z x<=U Z x+inserted Z x):(∑Z∈reps,R Z*∫⁻ x,W Z x ∂N)+(∑Z∈reps,R Z*∫⁻ x,removed Z x ∂N)<=(∑Z∈reps,R Z*∫⁻ x,U Z x ∂N)+(∑Z∈reps,R Z*∫⁻ x,inserted Z x ∂N):=by rw[←qh,←qh];apply qQ;intro Z C;rw[←uD,←uD];apply mul_le_mul_right;rw[←nu (D Z C) _,←nu (E Z C) _];exact uT (B Z C)
lemma Pt{I Z:ℝ≥0∞}{ε:O}(E:I≠∞)(B:Z≠∞)(C:0<=ε)(D:I.toReal<=Z.toReal+ε):I<=Z+zq ε:=by apply(ENNReal.toReal_le_toReal E (ENNReal.add_ne_top.mpr ⟨B,tp⟩)).mp;rw[lR B tp,lS C];exact D
end
section
open scoped Pointwise
section
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}[Yq:Fact (∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)]
local instance:zL H (Ag K n):=BK K n Yq.out
omit Yq in
lemma SF(Q:Ae.AB (H:=H) (X:=X) (yV K))(h:H)(x:X):Q.P.1 (h•x)=Ae.push h '' Q.P.1 x:=by
 apply uR
 ·intro p B;refine⟨Ae.push h⁻¹ p,?_,?_⟩
  ·simpa only[qj]using Q.markedEquivariant h⁻¹ (h•x) p B
  ·simpa only[j8]using Ae.E5 h⁻¹ p
 ·rintro _ ⟨p,B,rfl⟩;exact Q.markedEquivariant h x p B
def Ax(o:zK Y)(Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(j:l)(W:z (yY Y))(x:X):ℝ≥0∞:=AZ (BZ o Z.1 Z.2.2) j (AN Z.1 Z.2.2 '' (Q.P.1 x∩(AL Z.1∩W)))
omit Yq in
lemma KV(o:zK Y)(Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(j:l)(W:z (yY Y)):z9 (Ax o Q Z j W):=Q.P.KT _ _ (Aj Z.1) ⟨Z.1,Z.2.1,rfl⟩ _ (zb.trans qN) j
include Yq in
lemma So(o:zK Y)(B:∀(h:H) u v,o.Adj (h•u) (h•v)↔o.Adj u v)(Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(j:l)(W:z (yY Y))(h:H)(x:X):Ax o Q (h•Z) j (Ae.push h '' W) (h•x)=Ax o Q Z j W x:=by
 have D:AL (h•Z).1=Ae.push h '' AL Z.1:=by
  change AL (h•Z.1)=_;rw[F3];exact Vy (zM h) Z.1
 have C:Q.P.1 (h•x)∩(AL (h•Z).1∩Ae.push h '' W)=
   Ae.push h '' (Q.P.1 x∩(AL Z.1∩W)):=by
  rw[SF Q h x,D,jN (Ae.push h).injective,jN (Ae.push h).injective]
 unfold Ax;rw[C]
 change AZ (BZ o (h•Z.1) _) j
  (AN (h•Z.1) _ ''
   (Ae.push h '' (Q.P.1 x∩(AL Z.1∩W))))=_
 simpa only[←F3,Ae.push]using TK (zM h) Z.1 Z.2.2 o o
  (B h) j _ (λ _ U=>qN U.2.1)
local instance:zL H (Ag K n):=BK K n Yq.out
omit Yq in
lemma D2(o:zK Y)(Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(j:l)(W:z (yY Y))(x:X):Ax o Q Z j W x=FL (BZ o Z.1 Z.2.2) Z.1 Z.2.2 j ((Q.P.1 x∩AL Z.1)∩W):=by
 rw[Li _ _ _ _ _
  (λ p U=>EC Z.1 U.1.2),xK]
 rfl
omit Yq in
lemma Sq(o:zK Y)(Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(j:l)(x:X):Ax o Q Z j ∅ x=0:=by rw[D2];simp
def Az(B:z X)(W:z (yY Y))(h:H)(x:X):z (yY Y):=if h⁻¹•x∈B then Ae.push h '' W else ∅
include Yq in
lemma MO(o:zK Y)(D:∀(h:H) u v,o.Adj (h•u) (h•v)↔o.Adj u v)(Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(j:l)(B:z X)(W:z (yY Y))(h:H)(x:X):Ax o Q Z j (Az B W h x) x=Bv.Dr B (λ Z x=>Ax o Q Z j W x) Z h x:=by
 by_cases C:h⁻¹•x∈B
 ·simp only[Az,C,Do,Bv.Dr,tq C]
  simpa only[jn]using
   So o D Q (h⁻¹•Z) j W h (h⁻¹•x)
 ·simp only[Az,C,Bv.Dr,lT C];exact Sq o Q Z j x
omit Yq in
lemma Sl[zV H](o:zK Y)(P Z N:Ae.AB (H:=H) (X:=X) (yV K))(W:Ag K n)(j:l)(B:z X)(U S:z (yY Y))(x:X)(D:∀h:H,@z5 _ (uh (yY Y)) (Az B U h x))(E:ul (λ h k:H=>vH (Az B U h x) (Az B U k x)))(C:N.P.1 x=(Z.P.1 x \ ⋃ h:H,Az B U h x)∪ (P.P.1 x∩⋃ h:H,Az B S h x)):DQ o N W j x+∑' h:H,Ax o Z W j (Az B U h x) x<=DQ o Z W j x+∑' h:H,Ax o P W j (Az B S h x) x:=by
 let:zO (yY Y):=uh (yY Y);simp only[Lj,D2]
 have F:N.P.1 x∩AL W.1=((Z.P.1 x∩AL W.1) \ ⋃ h:H,Az B U h x)∪
   ((P.P.1 x∩AL W.1)∩⋃ h:H,Az B S h x):=by
  rw[C];ext p;simp only[qU,lU,jX];tauto
 rw[F];exact S2 _ _ _ _ _ D E
end
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zV H][zV Y][zZ H Y][zJ X][zL H X][zO X][uc X]{K:zG Y}{n:l}[Yq:Fact (∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)]
local instance:zL H (Ag K n):=BK K n Yq.out
local instance:zV (Ag K n):=inferInstanceAs (zV {s:w Y // s∈K.faces/\s.card=n+1})
local instance (σ:Ag K n):vE (zY H σ):=Dm K n Yq.out σ
variable[vE (z1 H (Ag K n))]
lemma MB(o:zK Y)(Q:Ae.AB (H:=H) (X:=X) (yV K))(μ:ub X)(C:∀h:H,uj (λ x:X=>h•x) μ μ)(j:l)(B:z X)(D:z5 B)(W:z (yY Y)):(∑σ∈Bv.Cf (H:=H) (T:=Ag K n),(xa (zY H σ.1):ℝ≥0∞)⁻¹*∫⁻ x,∑' h:H,Bv.Dr B (λ σ x=>Ax o Q σ j W x) σ h x ∂μ)=∫⁻ x in B,∑' σ:Ag K n,Ax o Q σ j W x ∂μ:=by
 have E (σ:Ag K n):zY H σ.1=zY H σ:=(L0 K n Yq.out σ).symm
 simp_rw [E]
 rw[Bv.V0]
 exact Bv.Tn μ C B D _
  (λ σ=>(KV o Q σ j W).continuous.measurable)
lemma Tm(o:zK Y)(E:∀(h:H) u v,o.Adj (h•u) (h•v)↔o.Adj u v)(P Z R:Ae.AB (H:=H) (X:=X) (yV K))(N:ub X)(D:∀h:H,uj (λ x:X=>h•x) N N)(j:l)(B:z X)(F:z5 B)(U S:z (yY Y))(J:∀(x:X) (h:H),@z5 _ (uh (yY Y)) (Az B U h x))(L:∀x,ul (λ h k:H=>vH (Az B U h x) (Az B U k x)))(C:∀x,R.P.1 x=(Z.P.1 x \ ⋃ h:H,Az B U h x)∪ (P.P.1 x∩⋃ h:H,Az B S h x)):Ct o N (Bv.Cf (H:=H) (T:=Ag K n)) R j+(∫⁻ x in B,∑' W:Ag K n,Ax o Z W j U x ∂N)<=Ct o N (Bv.Cf (H:=H) (T:=Ag K n)) Z j+(∫⁻ x in B,∑' W:Ag K n,Ax o P W j S x ∂N):=by
 have G:=Tq N (Bv.Cf (H:=H) (T:=Ag K n))
  (λ W=>(xa (zY H W.1):ℝ≥0∞)⁻¹)
  (λ W x=>DQ o Z W j x) (λ W x=>DQ o R W j x)
  (λ W x=>∑' h:H,Bv.Dr B
   (λ W x=>Ax o Z W j U x) W h x)
  (λ W x=>∑' h:H,Bv.Dr B
   (λ W x=>Ax o P W j S x) W h x)
  (λ W _=>(FM o R W j).continuous.measurable)
  (λ W _=>(FM o Z W j).continuous.measurable)
  (λ W _ x=>by
   simp_rw [←MO o E]
   exact Sl o P Z R W j B U S x (J x) (L x) (C x))
 rw[MB o Z N D j B F U,MB o P N D j B F S]at G
 exact G
end
section
section
lemma Sj(f:O->ℝ≥0∞)(C:vG f)
  {a:O} (B:a≠0) (c:O):
  (∫⁻ t:O,f t)=zq |a| *∫⁻ s:O,f (a*s+c):=by
 calc
  (∫⁻ t:O,f t)=∫⁻ t:O,f (t+c):=(lintegral_add_right_eq_self f c).symm
  _=zq |a| *∫⁻ s:O,f (a*s+c):=by
   conv_lhs=>rw[←Real.smul_map_volume_mul_left B]
   have D:vG (λ x:O=>f (x+c)):=C.comp (nv.add_const c)
   rw[lintegral_smul_measure,lintegral_map D (measurable_const_mul a)];rfl
section
variable{F:Type*}[zO F](ν:ub F)[SFinite ν]
def GD(Q:z (O×F))(a c t:O):z F:={R|((t-c)/a,R)∈Q}
lemma K0{Q:z (O×F)}(B:z5 Q)(a c:O):vG (λ t:O=>ν (GD Q a c t)):=by exact(measurable_measure_prodMk_left B).comp ((nv.sub_const c).div_const a)
lemma MY{Q:z (O×F)}(D:z5 Q){a:O}(E:0<a)(c r b:O):(∫⁻ t in Ioo r b,ν (GD Q a c t))=zq a*(volume.prod ν) (Q∩{p|r<a*p.1+c/\a*p.1+c<b}):=by
 let g:O->ℝ≥0∞:=(Ioo r b).indicator (λ t=>ν (GD Q a c t));have J:vG g:=(K0 ν D a c).indicator bq
 have K:z5 (Q∩{p:O×F|r<a*p.1+c/\a*p.1+c<b}):=by
  exact D.inter ((j7 q9
   ((br.const_mul a).add_const c)).inter
   (j7 ((br.const_mul a).add_const c) q9))
 rw[←nr bq];change(∫⁻ t,g t)=_;rw[Sj g J (x0 E) c,b3 E,Measure.prod_apply K];congr 1;apply lintegral_congr;intro s;have G:(a*s+c-c)/a=s:=by field_simp;ring
 by_cases h:r<a*s+c/\a*s+c<b
 ·have B:Prod.mk s ⁻¹' (Q∩{p:O×F|r<a*p.1+c/\a*p.1+c<b})=
    {R|(s,R)∈Q}:=by ext R;simp[h]
  have C:a*s+c∈Ioo r b:=h;simp only[g,tq C,GD,G,B]
 ·have B:Prod.mk s ⁻¹' (Q∩{p:O×F|r<a*p.1+c/\a*p.1+c<b})=∅:=by
   ext R;simp[h]
  have C:a*s+c∉Ioo r b:=h;simp only[g,lT C,B,js]
end
variable{E:Type*}[zH E][qg O E][z7 O E][zO E][uc E]
open scoped InnerProductSpace
def Th(u:E)(B:‖u‖=1):WithLp 2 (O×(O ∙ u)ᗮ) ≃ₗᵢ[O] E:=(LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.toSpanUnitSingleton u B) (LinearIsometryEquiv.refl O (O ∙ u)ᗮ)).trans (O ∙ u).orthogonalDecomposition.symm
lemma Ti(u:E)(B:‖u‖=1):uj (λ p:O×(O ∙ u)ᗮ=>p.1•u+(p.2:E)) (volume.prod ui) ui:=by
 have h:=(Th u B).measurePreserving.comp
  (WithLp.volume_preserving_toLp O (O ∙ u)ᗮ)
 convert! h using 1
omit [z7 O E] [zO E] [uc E] in
lemma KF(u:E)(B:‖u‖=1)(p:O×(O ∙ u)ᗮ):⟪u,p.1•u+(p.2:E)⟫_ℝ=p.1:=by
 rw[nw,nx,Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.2.2,ny,B]
 ring
def Gm(Q:z E)(u:E)(a c t:O):ℝ≥0∞:=ui {R:(O ∙ u)ᗮ|((t-c)/a)•u+(R:E)∈Q}
lemma PA{Q:z E}(F:z5 Q)
  (u:E) (J:‖u‖=1) {a:O} (K:0<a) (c r b:O):(∫⁻ t in Ioo r b,Gm Q u a c t)=zq a*ui
    (Q∩{p|r<a*⟪u,p⟫_ℝ+c/\a*⟪u,p⟫_ℝ+c<b}):=by
 let Z:O×(O ∙ u)ᗮ->E:=λ p=>p.1•u+(p.2:E);have D:uj Z (volume.prod ui) ui:=Ti u J
 have C:z5
   (Q∩{p|r<a*⟪u,p⟫_ℝ+c/\a*⟪u,p⟫_ℝ+c<b}):=by
  have G:vG (λ p=>a*⟪u,p⟫_ℝ+c):=by fun_prop
  exact F.inter ((j7 q9 G).inter
   (j7 G q9))
 have B:Z ⁻¹' (Q∩{p|r<a*⟪u,p⟫_ℝ+c/\a*⟪u,p⟫_ℝ+c<b})=
   (Z ⁻¹' Q)∩{p|r<a*p.1+c/\a*p.1+c<b}:=by
  ext p
  simp only[x4,qU,qP,Z,KF u J p]
 calc
  _=zq a*(volume.prod ui)
    ((Z ⁻¹' Q)∩{p|r<a*p.1+c/\a*p.1+c<b}):=MY ui (D.measurable F) K c r b
  _=_:=by rw[←B,D.measure_preimage C.nullMeasurableSet]
lemma PB{Q:z E}(C:z5 Q)
  (u:E) (F:‖u‖=1) {a:O} (D:0<a) (B:a<=1) (c r b:O):(∫⁻ t in Ioo r b,Gm Q u a c t)<=
   ui (Q∩{p|a*⟪u,p⟫_ℝ+c<=b}):=by
 rw[PA C u F D]
 calc
  _<=1*ui (Q∩{p|r<a*⟪u,p⟫_ℝ+c/\a*⟪u,p⟫_ℝ+c<b}):=by
   gcongr
   simpa using ENNReal.ofReal_le_ofReal B
  _<=_:=by
   rw[qo];exact uS (λ p Z=>⟨Z.1,Z.2.2.le⟩)
end
open scoped InnerProductSpace
section
variable{E:Type*}[zH E][qg O E][z7 O E][zO E][uc E]
omit [zO E] [uc E] in
lemma TM(u:E)(C:‖u‖=1):qG O (O ∙ u)ᗮ=qG O E-1:=by
 have B:u≠0:=by intro h;simp[h]at C
 have h:=(O ∙ u).finrank_add_finrank_orthogonal;rw[finrank_span_singleton B]at h;omega
lemma Kd(Q:z E)(u:E)(C:‖u‖=1){a:O}(J:a≠0)(c t:O):Gm Q u a c t=μHE[qG O E-1] (Q∩{p|a*⟪u,p⟫_ℝ+c=t}):=by
 let φ:(O ∙ u)ᗮ->E:=λ R=>((t-c)/a)•u+(R:E);have F:q7 φ:=(isometry_add_left (((t-c)/a)•u)).comp isometry_subtype_coe
 have G:φ '' {R|φ R∈Q}=Q∩{p|a*⟪u,p⟫_ℝ+c=t}:=by
  ext p;constructor
  ·rintro⟨R,D,rfl⟩;refine⟨D,?_⟩;dsimp[φ];rw[KF u C (((t-c)/a),R)];field_simp;ring
  ·rintro⟨K,L⟩;change a*⟪u,p⟫_ℝ+c=t at L;have B:⟪u,p⟫_ℝ=(t-c)/a:=by apply(eq_div_iff J).mpr;linarith
   have D:p-((t-c)/a)•u∈(O ∙ u)ᗮ:=by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr;rw[inner_sub_right,nx,ny,C,B];ring
   refine⟨⟨p-((t-c)/a)•u,D⟩,?_,?_⟩
   ·dsimp[φ];simpa only[nz]using K
   ·dsimp[φ];abel
 rw[←G,F.euclideanHausdorffMeasure_image];rw[←TM u C,xk];rfl
lemma PC{Q:z E}(F:z5 Q)(u:E)(D:‖u‖=1){a:O}(C:0<a)(B:a<=1)(c r b:O):(∫⁻ t in Ioo r b,μHE[qG O E-1] (Q∩{p|a*⟪u,p⟫_ℝ+c=t}))<=μHE[qG O E] (Q∩{p|a*⟪u,p⟫_ℝ+c<=b}):=by
 simp_rw [←Kd Q u D C.ne',xk]
 exact PB F u D C B c r b
omit [qg O E] [z7 O E] in
lemma PD(Q:z E)(d:l)(c r b:O):(∫⁻ t in Ioo r b,μHE[d] (Q∩{_p:E|c=t}))=0:=by
 apply lintegral_eq_zero_of_ae_eq_zero;filter_upwards [bs ((ui:ub O).ae_ne c)] with t C;have B:{_p:E|c=t}=∅:=by ext p;simp[Ne.symm C]
 simp only[B,inter_empty,js,Pi.zero_apply]
lemma PF{Q:z E}(D:z5 Q)(g:E)(G:‖g‖<=1)(c r b:O):(∫⁻ t in Ioo r b,μHE[qG O E-1] (Q∩{p | ⟪g,p⟫_ℝ+c=t}))<=μHE[qG O E] (Q∩{p | ⟪g,p⟫_ℝ+c<=b}):=by
 by_cases C:g=0
 ·subst g;simp only[fA,u1];rw[PD];exact bot_le
 ·let u:=(‖g‖⁻¹:O)•g;have B:0 < ‖g‖:=bG.mpr C;have J:‖u‖=1:=by simp[u,u0,B.ne']
  have F (p:E):‖g‖*⟪u,p⟫_ℝ=⟪g,p⟫_ℝ:=by
   dsimp[u];rw[fB];simp[B.ne']
  simpa only[F]using PC D u J B G c r b
lemma SQ{Q:z E}(G:z5 Q)(g:E)(c:O):vG (λ t:O=>μHE[qG O E-1] (Q∩{p | ⟪g,p⟫_ℝ+c=t})):=by
 by_cases L:g=0
 ·subst g
  have C:(λ t:O=>μHE[qG O E-1]
    (Q∩{p:E | ⟪(0:E),p⟫_ℝ+c=t}))=
    λ t=>if t=c then μHE[qG O E-1] Q else 0:=by
   funext t;by_cases D:t=c
   ·simp[D]
   ·simp[D,Ne.symm D]
  rw[C];exact Measurable.ite (kU c) q9 q9
 ·let u:=(‖g‖⁻¹:O)•g;have B:0 < ‖g‖:=bG.mpr L;have K:‖u‖=1:=by simp[u,u0,B.ne']
  have C (p:E):‖g‖*⟪u,p⟫_ℝ=⟪g,p⟫_ℝ:=by
   dsimp[u];rw[fB];simp[B.ne']
  let φ:O×(O ∙ u)ᗮ->E:=λ p=>p.1•u+(p.2:E);have F:vI φ:=by fun_prop
  have J:=K0 (ui:ub (O ∙ u)ᗮ)
   (G.preimage F.measurable) ‖g‖ c
  convert J using 1;funext t;change _=Gm Q u ‖g‖ c t;rw[Kd Q u K B.ne']
  simp_rw [C]
end
variable{E F:Type*}[zH E][qg O E][z7 O E][zO E][uc E][zH F][qg O F][z7 O F][zO F][uc F]
omit [z7 O E] [zO E] [uc E]
 [zO F] [uc F] in
lemma Ki(e:F→ᵃⁱ[O] E)(g:E)(c:O):∃Z:F,‖Z‖<=‖g‖/\∀x,
   ⟪g,e x⟫_ℝ+c=⟪Z,x⟫_ℝ+(⟪g,e 0⟫_ℝ+c):=by
 let R:F→L[O] O:=(innerSL O g).comp e.linearIsometry.toContinuousLinearMap;let Z:=(ts O F).symm R
 have B (x:F):⟪Z,x⟫_ℝ=⟪g,e.linearIsometry x⟫_ℝ:=InnerProductSpace.toDual_symm_apply
 refine⟨Z,?_,?_⟩
 ·calc ‖Z‖=‖R‖:=(ts O F).symm.norm_map R
     _<=‖g‖:=by
      apply ContinuousLinearMap.opNorm_le_bound _ (uC _);intro x;change ‖⟪g,e.linearIsometry x⟫_ℝ‖<=‖g‖*‖x‖;simpa only[e.linearIsometry.norm_map]using norm_inner_le_norm g (e.linearIsometry x)
 ·intro x
  have C:e x=e.linearIsometry x+e 0:=by
   have D:=e.map_vadd (0:F) x;simpa only[nO,vN]using D
  rw[C,nw,B];ring
omit [z7 O E] in
lemma PE{Q:z F}(K:z5 Q)(e:F→ᵃⁱ[O] E)(f:E->O)(g:F)(L:‖g‖<=1)(c:O)(G:∀x∈Q,f (e x)=⟪g,x⟫_ℝ+c)(r b:O):(∫⁻ t in Ioo r b,μHE[qG O F-1] ((e '' Q)∩{p|f p=t}))<=μHE[qG O F] ((e '' Q)∩{p|f p<=b}):=by
 have C (t:O):(e '' Q)∩{p|f p=t}=
   e '' (Q∩{x | ⟪g,x⟫_ℝ+c=t}):=by
  ext p;constructor
  ·rintro⟨⟨x,B,rfl⟩,D⟩;exact⟨x,⟨B,(G x B).symm.trans D⟩,rfl⟩
  ·rintro⟨x,⟨B,D⟩,rfl⟩;exact⟨⟨x,B,rfl⟩,(G x B).trans D⟩
 have J:(e '' Q)∩{p|f p<=b}=
   e '' (Q∩{x | ⟪g,x⟫_ℝ+c<=b}):=by
  ext p;constructor
  ·rintro⟨⟨x,B,rfl⟩,D⟩;exact⟨x,⟨B,by simpa only[qP,←G x B]using D⟩,rfl⟩
  ·rintro⟨x,⟨B,D⟩,rfl⟩;exact⟨⟨x,B,rfl⟩,by simpa only[qP,G x B]using D⟩
 simp_rw [C,J,e.isometry.euclideanHausdorffMeasure_image]
 exact PF K g L c r b
omit [z7 O E] in
lemma SP{Q:z F}(J:z5 Q)(e:F→ᵃⁱ[O] E)(f:E->O)(g:F)(c:O)(G:∀x∈Q,f (e x)=⟪g,x⟫_ℝ+c):vG (λ t:O=>μHE[qG O F-1] ((e '' Q)∩{p|f p=t})):=by
 have B (t:O):(e '' Q)∩{p|f p=t}=
   e '' (Q∩{x | ⟪g,x⟫_ℝ+c=t}):=by
  ext p;constructor
  ·rintro⟨⟨x,C,rfl⟩,D⟩;exact⟨x,⟨C,(G x C).symm.trans D⟩,rfl⟩
  ·rintro⟨x,⟨C,D⟩,rfl⟩;exact⟨⟨x,C,rfl⟩,(G x C).trans D⟩
 simp_rw [B,e.isometry.euclideanHausdorffMeasure_image]
 exact SQ J g c
end
section
open scoped InnerProductSpace
section
variable{E:Type*}[zH E][qg O E][z7 O E][zO E][uc E]
omit [zO E] [uc E] in
lemma Qk(S:uI O E)(d:l)
  (D:qG O S<=d) (J:d<=qG O E):
  ∃W:uI O E,S<=W/\qG O W=d:=by
 induction d,D using kC with
 | base=>exact⟨S,bA,rfl⟩
 | succ k U Z=>
  obtain⟨W,B,F⟩:=Z (by omega)
  obtain⟨v,G⟩:=W.exists_of_finrank_lt (by omega)
  have C:v∉W:=by simpa using G 1 jt
  exact⟨W ⊔ qk O {v},B.trans le_sup_left,by
   rw[Submodule.finrank_sup_span_singleton C,F]⟩
omit [zO E] [uc E] in
lemma LX(s:w E)(G:s.Nonempty)(d:l)(N:s.card<=d+1)(L:d<=qG O E):∃e:qd O (vB d)→ᵃⁱ[O] E,zA O (s:z E)⊆zr e:=by
 have C:zx s=(s.card-1)+1:=by
  rw[tk];have:=xM.mpr G;omega
 have D:=nf O ((↑):s->E) C;rw[tl]at D
 obtain⟨W,K,B⟩:=Qk (j5 O (s:z E)) d
  (D.trans (by omega)) L
 obtain⟨c,C⟩:=G;let b:=(stdOrthonormalBasis O W).reindex (finCongr B);let R:qd O (vB d)→ₗᵢ[O] E:=W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
 let e:qd O (vB d)→ᵃⁱ[O] E:=(AffineIsometryEquiv.vaddConst O c).toAffineIsometry.comp R.toAffineIsometry
 refine⟨e,?_⟩;intro p M
 have F:p-c∈W:=by
  apply K
  have J:j5 O (zA O (s:z E))=j5 O (s:z E):=by
   rw[←kO,kP,kO]
  rw[←J];exact ng O M (zW O (s:z E) C)
 refine⟨b.repr ⟨p-c,F⟩,?_⟩;change(↑(b.repr.symm (b.repr ⟨p-c,F⟩)):E)+c=p;rw[b.repr.symm_apply_apply];simp
lemma Vv(s:w E)(d:l)(J:s.card<=d+1)(R:d<=qG O E){Q:z E}(N:z5 Q)(K:Q⊆zA O (s:z E))(f:E->O)(g:E)(T:‖g‖<=1)(c:O)(S:∀p∈Q,f p=⟪g,p⟫_ℝ+c)(r b:O):(∫⁻ t in Ioo r b,μHE[d-1] (Q∩{p|f p=t}))<=μHE[d] (Q∩{p|f p<=b}):=by
 by_cases L:s.Nonempty
 ·obtain⟨e,D⟩:=LX s L d J R;have C:Q⊆zr e:=K.trans D;have F:e '' (e ⁻¹' Q)=Q:=lo C;obtain⟨Z,G,P⟩:=Ki e g c
  have M:∀x∈e ⁻¹' Q,f (e x)=⟪Z,x⟫_ℝ+(⟪g,e 0⟫_ℝ+c):=by
   intro x V;rw[S _ V,P]
  have U:=PE (e.continuous.measurable N)
   e f Z (G.trans T) (⟪g,e 0⟫_ℝ+c) M r b
  simpa only[F,kV]using U
 ·have D:s=∅:=qS.mp L;have B:Q=∅:=by apply tt;simpa[D]using K
  simp[B]
lemma K2(s:w E)(d:l)(G:s.card<=d+1)(P:d<=qG O E){Q:z E}(M:z5 Q)(J:Q⊆zA O (s:z E))(f:E->O)(g:E)(c:O)(R:∀p∈Q,f p=⟪g,p⟫_ℝ+c):vG (λ t:O=>μHE[d-1] (Q∩{p|f p=t})):=by
 by_cases K:s.Nonempty
 ·obtain⟨e,D⟩:=LX s K d G P;have C:Q⊆zr e:=J.trans D;have F:e '' (e ⁻¹' Q)=Q:=lo C;obtain⟨Z,_,N⟩:=Ki e g c
  have L:∀x∈e ⁻¹' Q,f (e x)=⟪Z,x⟫_ℝ+(⟪g,e 0⟫_ℝ+c):=by
   intro x T;rw[R _ T,N]
  have S:=SP (e.continuous.measurable M)
   e f Z (⟪g,e 0⟫_ℝ+c) L
  simpa only[F,kV]using S
 ·have D:s=∅:=qS.mp K;have B:Q=∅:=by apply tt;simpa[D]using J
  simp only[B,Set.empty_inter,js];exact q9
lemma Q6{k:l}(s:vB k->w E)(d:l)
  (M:∀i,(s i).card<=d+1) (L:d<=qG O E)
  (Q:vB k->z E) (K:∀i,z5 (Q i))
  (J:∀i,Q i⊆zA O (s i:z E)) (f:E->O)
  (g:vB k->E) (U:∀i,‖g i‖<=1) (c:vB k->O)
  (F:∀i p,p∈Q i->f p=⟪g i,p⟫_ℝ+c i) (r b:O):(∫⁻ t in Ioo r b,μHE[d-1] ((⋃ i,Q i)∩{p|f p=t}))<=
   μHE[d] ((⋃ i,Q i)∩{p|f p<=b}):=by
 let W:=disjointed Q
 have G (i:vB k):z5 (W i):=disjointedRec (λ _ j Z=>Z.diff (K j)) (K i)
 have D (i:vB k):W i⊆Q i:=fC Q i;have R:(⋃ i,W i)=⋃ i,Q i:=fD;have N:ul λ i j=>vH (W i) (W j):=fE Q
 have B (t:O):((⋃ i,W i)∩{p|f p=t})=⋃ i,W i∩{p|f p=t}:=lV _ _
 have S:((⋃ i,W i)∩{p|f p<=b})=⋃ i,W i∩{p|f p<=b}:=lV _ _
 have V (i:vB k):z5 (W i∩{p|f p<=b}):=by
  have T:W i∩{p|f p<=b}=W i∩{p | ⟪g i,p⟫_ℝ+c i<=b}:=by
   ext p;constructor <;> rintro⟨C,Z⟩
   ·exact⟨C,by simpa only[qP,←F i p (D i C)]using Z⟩
   ·exact⟨C,by simpa only[qP,F i p (D i C)]using Z⟩
  rw[T];exact(G i).inter (jo (by fun_prop) q9)
 rw[←R]
 calc
  _<=∫⁻ t in Ioo r b,∑i,μHE[d-1] (W i∩{p|f p=t}):=by
   apply uT;intro t;dsimp only;rw[B]
   simpa only[u7]using bp (μ:=μHE[d-1])
    (λ i=>W i∩{p|f p=t})
  _=∑i,∫⁻ t in Ioo r b,μHE[d-1] (W i∩{p|f p=t}):=by
   apply bL;intro i _
   exact K2 (s i) d (M i) L (G i)
    ((D i).trans (J i)) f (g i) (c i) (λ p C=>F i p (D i C))
  _<=∑i,μHE[d] (W i∩{p|f p<=b}):=by
   apply qQ;intro i _
   exact Vv (s i) d (M i) L (G i)
    ((D i).trans (J i)) f (g i) (U i) (c i) (λ p C=>F i p (D i C)) r b
  _=_:=by
   rw[S,bo]
   ·exact(u7 _).symm
   ·intro i j P;exact(N P).mono inter_subset_left inter_subset_left
   ·exact V
lemma QW{I:Type*}[z2 I](s:I->w E)(d:l)(K:∀i,(s i).card<=d+1)(D:d<=qG O E)(Q:I->z E)(C:∀i,z5 (Q i))(B:∀i,Q i⊆zA O (s i:z E))(f:E->O)(g:I->E)(J:∀i,‖g i‖<=1)(c:I->O)(G:∀i p,p∈Q i->f p=⟪g i,p⟫_ℝ+c i)(r b:O):(∫⁻ t in Ioo r b,μHE[d-1] ((⋃ i,Q i)∩{p|f p=t}))<=μHE[d] ((⋃ i,Q i)∩{p|f p<=b}):=by
 let e:=(jL I).symm;have F:(⋃ j,Q (e j))=⋃ i,Q i:=e.surjective.iUnion_comp Q;rw[←F]
 exact Q6 (λ j=>s (e j)) d (λ j=>K (e j)) D
  (λ j=>Q (e j)) (λ j=>C (e j)) (λ j=>B (e j)) f
  (λ j=>g (e j)) (λ j=>J (e j)) (λ j=>c (e j))
  (λ j=>G (e j)) r b
lemma Q3{I J:Type*}[z2 I][z2 J][vF J](s:I->w E)(d:l)(T:∀i,(s i).card<=d+1)(M:d<=qG O E)(Q:I->z E)(K:∀i,z5 (Q i))(D:∀i,Q i⊆zA O (s i:z E))(g:I->J->E)(P:∀i j,‖g i j‖<=1)(c:I->J->O)(f:E->O)(N:∀i p,p∈Q i->f p=Finset.univ.sup' zs (λ j=>⟪g i j,p⟫_ℝ+c i j))(r b:O):(∫⁻ t in Ioo r b,μHE[d-1] ((⋃ i,Q i)∩{p|f p=t}))<=μHE[d] ((⋃ i,Q i)∩{p|f p<=b}):=by
 let W (a:I×J):=Q a.1∩⋂ j,{p | ⟪g a.1 j,p⟫_ℝ+c a.1 j<=⟪g a.1 a.2,p⟫_ℝ+c a.1 a.2}
 have L (a:I×J):z5 (W a):=by
  exact(K a.1).inter (lH λ j=>
   jo (by fun_prop) (by fun_prop))
 have B (a:I×J):W a⊆Q a.1:=inter_subset_left
 have F:(⋃ a,W a)=⋃ i,Q i:=by
  apply uR
  ·simp only[iUnion_subset_iff];intro a;exact(B a).trans (subset_iUnion Q a.1)
  ·intro p C;obtain⟨i,R⟩:=z0.mp C
   obtain⟨j,_,S⟩:=tu zs
    (λ j=>⟪g i j,p⟫_ℝ+c i j)
   apply z0.mpr;refine⟨(i,j),R,xI.mpr ?_⟩;intro U;change ⟪g i U,p⟫_ℝ+c i U<=⟪g i j,p⟫_ℝ+c i j;rw[←S];exact jl (λ j=>⟪g i j,p⟫_ℝ+c i j) (qE U)
 have G (a:I×J) (p:E) (C:p∈W a):
   f p=⟪g a.1 a.2,p⟫_ℝ+c a.1 a.2:=by
  rw[N a.1 p C.1];apply qt
  ·exact lW _ _ (λ j _=>xI.mp C.2 j)
  ·exact jl (λ j=>⟪g a.1 j,p⟫_ℝ+c a.1 j) (qE a.2)
 rw[←F]
 exact QW (λ a=>s a.1) d (λ a=>T a.1) M W L
  (λ a=>(B a).trans (D a.1)) f (λ a=>g a.1 a.2)
  (λ a=>P a.1 a.2) (λ a=>c a.1 a.2) G r b
lemma ST{k:l}(s:vB k->w E)(d:l)(S:∀i,(s i).card<=d+1)(P:d<=qG O E)(Q:vB k->z E)(G:∀i,z5 (Q i))(M:∀i,Q i⊆zA O (s i:z E))(f:E->O)(g:vB k->E)(c:vB k->O)(F:∀i p,p∈Q i->f p=⟪g i,p⟫_ℝ+c i):vG (λ t=>μHE[d-1] ((⋃ i,Q i)∩{p|f p=t})):=by
 let W:=disjointed Q
 have J (i:vB k):z5 (W i):=disjointedRec (λ _ j Z=>Z.diff (G j)) (G i)
 have C (i:vB k):W i⊆Q i:=fC Q i;have N:(⋃ i,W i)=⋃ i,Q i:=fD;have K:ul λ i j=>vH (W i) (W j):=fE Q
 have R (i:vB k) (t:O):z5 (W i∩{p|f p=t}):=by
  have D:W i∩{p|f p=t}=W i∩{p | ⟪g i,p⟫_ℝ+c i=t}:=by
   ext p;constructor <;> rintro⟨B,Z⟩
   ·exact⟨B,by simpa only[qP,←F i p (C i B)]using Z⟩
   ·exact⟨B,by simpa only[qP,F i p (C i B)]using Z⟩
  rw[D];exact(J i).inter (measurableSet_eq_fun (by fun_prop) q9)
 have D (t:O):μHE[d-1] ((⋃ i,Q i)∩{p|f p=t})=
   ∑i,μHE[d-1] (W i∩{p|f p=t}):=by
  rw[←N,lV,bo]
  ·exact u7 _
  ·intro i j L;exact(K L).mono inter_subset_left inter_subset_left
  ·intro i;exact R i t
 simp_rw [D]
 apply kW;intro i _
 exact K2 (s i) d (S i) P (J i)
  ((C i).trans (M i)) f (g i) (c i) (λ p B=>F i p (C i B))
lemma SR{I:Type*}[z2 I](s:I->w E)(d:l)(J:∀i,(s i).card<=d+1)(D:d<=qG O E)(Q:I->z E)(C:∀i,z5 (Q i))(B:∀i,Q i⊆zA O (s i:z E))(f:E->O)(g:I->E)(c:I->O)(G:∀i p,p∈Q i->f p=⟪g i,p⟫_ℝ+c i):vG (λ t=>μHE[d-1] ((⋃ i,Q i)∩{p|f p=t})):=by
 let e:=(jL I).symm;have F:(⋃ j,Q (e j))=⋃ i,Q i:=e.surjective.iUnion_comp Q;rw[←F]
 exact ST (λ j=>s (e j)) d (λ j=>J (e j)) D
  (λ j=>Q (e j)) (λ j=>C (e j)) (λ j=>B (e j)) f
  (λ j=>g (e j)) (λ j=>c (e j)) (λ j=>G (e j))
lemma SS{I J:Type*}[z2 I][z2 J][vF J](s:I->w E)(d:l)(S:∀i,(s i).card<=d+1)(M:d<=qG O E)(Q:I->z E)(K:∀i,z5 (Q i))(D:∀i,Q i⊆zA O (s i:z E))(g:I->J->E)(c:I->J->O)(f:E->O)(N:∀i p,p∈Q i->f p=Finset.univ.sup' zs (λ j=>⟪g i j,p⟫_ℝ+c i j)):vG (λ t=>μHE[d-1] ((⋃ i,Q i)∩{p|f p=t})):=by
 let W (a:I×J):=Q a.1∩⋂ j,{p | ⟪g a.1 j,p⟫_ℝ+c a.1 j<=⟪g a.1 a.2,p⟫_ℝ+c a.1 a.2}
 have L (a:I×J):z5 (W a):=by
  exact(K a.1).inter (lH λ j=>
   jo (by fun_prop) (by fun_prop))
 have B (a:I×J):W a⊆Q a.1:=inter_subset_left
 have F:(⋃ a,W a)=⋃ i,Q i:=by
  apply uR
  ·simp only[iUnion_subset_iff];intro a;exact(B a).trans (subset_iUnion Q a.1)
  ·intro p C;obtain⟨i,P⟩:=z0.mp C
   obtain⟨j,_,R⟩:=tu zs
    (λ j=>⟪g i j,p⟫_ℝ+c i j)
   apply z0.mpr;refine⟨(i,j),P,xI.mpr ?_⟩;intro U;change ⟪g i U,p⟫_ℝ+c i U<=⟪g i j,p⟫_ℝ+c i j;rw[←R];exact jl (λ j=>⟪g i j,p⟫_ℝ+c i j) (qE U)
 have G (a:I×J) (p:E) (C:p∈W a):
   f p=⟪g a.1 a.2,p⟫_ℝ+c a.1 a.2:=by
  rw[N a.1 p C.1];apply qt
  ·exact lW _ _ (λ j _=>xI.mp C.2 j)
  ·exact jl (λ j=>⟪g a.1 j,p⟫_ℝ+c a.1 j) (qE a.2)
 rw[←F]
 exact SR (λ a=>s a.1) d (λ a=>S a.1) M W L
  (λ a=>(B a).trans (D a.1)) f (λ a=>g a.1 a.2)
  (λ a=>c a.1 a.2) G
end
lemma Nl{n:l}(Z:yW n->O)(x:vB n->O):∑i,Z i*Dh x i=Z 0+∑i,(Z i.succ-Z 0)*x i:=by
 rw[jr]
 simp only[Nn,Nm,bf,qT,←qi]
 ring
lemma Mr{n:l}(T:zK (yW n))(B:T.IsTree)(Z:yW n->O)(x:qd O (vB n)):(∑i,Z i*AO T B x i)/zg n=⟪Ea T B Z,x⟫_ℝ+Z 0/zg n:=by rw[AO,Nl,ku,WM];rw[real_inner_comm];simp only[PiLp.inner_apply,RCLike.inner_apply,conj_trivial];ring
lemma WE{n:l}(N:0<n)(T:zK (yW n))(B:T.IsTree){I J:Type*}[z2 I][z2 J][vF J](s:I->w (yW n->O))(d:l)(P:∀i,(s i).card<=d+1)(L:d<=n)(F:∀i p,p∈s i->∑v,p v=1)(Q:I->z (yW n->O))(K:∀i,z5 (Q i))(G:∀i,Q i⊆zA O (s i:z (yW n->O)))(Z:I->J->yW n->O)(D:∀i j u v,T.Adj u v->|Z i j u-Z i j v|<=1)(f:(yW n->O)->O)(M:∀i p,p∈Q i->f p=Finset.univ.sup' zs (λ j=>(∑v,Z i j v*p v)/zg n))(r b:O):(∫⁻ t in Ioo r b,Bz T B (d-1) ((⋃ i,Q i)∩{p|f p=t}))<=Bz T B d ((⋃ i,Q i)∩{p|f p<=b}):=by
 let U i:=(s i).image (B6 T B);let W i:=AO T B ⁻¹' Q i
 have C (i:I):W i⊆zA O (U i:z (qd O (vB n))):=by
  have E:=lI (f:=AO T B) (G i);rw[II T B (s i) (F i)]at E;simpa only[U,za]using E
 have E:=Q3 U d (λ i=>(qM).trans (P i))
  (by simpa only[kV]using L) W
  (λ i=>(K i).preimage (Hm T B).measurable) C
  (λ i j=>Ea T B (Z i j))
  (λ i j=>WO N T B (Z i j) (D i j))
  (λ i j=>Z i j 0/zg n) (f∘AO T B)
  (λ i p R=>by
   rw[qF,M i _ R];congr 1;funext j;exact Mr T B (Z i j) p) r b
 simpa only[Bz,tv,lJ,tw,qF,W]using E
lemma K3{n:l}(T:zK (yW n))(B:T.IsTree){I J:Type*}[z2 I][z2 J][vF J](s:I->w (yW n->O))(d:l)(M:∀i,(s i).card<=d+1)(K:d<=n)(E:∀i p,p∈s i->∑v,p v=1)(Q:I->z (yW n->O))(G:∀i,z5 (Q i))(F:∀i,Q i⊆zA O (s i:z (yW n->O)))(Z:I->J->yW n->O)(f:(yW n->O)->O)(L:∀i p,p∈Q i->f p=Finset.univ.sup' zs (λ j=>(∑v,Z i j v*p v)/zg n)):vG (λ t=>Bz T B (d-1) ((⋃ i,Q i)∩{p|f p=t})):=by
 let U i:=(s i).image (B6 T B);let W i:=AO T B ⁻¹' Q i
 have C (i:I):W i⊆zA O (U i:z (qd O (vB n))):=by
  have D:=lI (f:=AO T B) (F i);rw[II T B (s i) (E i)]at D;simpa only[U,za]using D
 have D:=SS U d (λ i=>(qM).trans (M i))
  (by simpa only[kV]using K) W
  (λ i=>(G i).preimage (Hm T B).measurable) C
  (λ i j=>Ea T B (Z i j))
  (λ i j=>Z i j 0/zg n) (f∘AO T B)
  (λ i p N=>by
   rw[qF,L i _ N];congr 1;funext j;exact Mr T B (Z i j) p)
 simpa only[Bz,tv,lJ,tw,qF,W]using D
lemma Vh{n:l}(M:0<n)(o:zK (yW n)){I J:Type*}[z2 I][z2 J][vF J](s:I->w (yW n->O))(d:l)(L:∀i,(s i).card<=d+1)(F:d<=n)(C:∀i p,p∈s i->∑v,p v=1)(Q:I->z (yW n->O))(E:∀i,z5 (Q i))(D:∀i,Q i⊆zA O (s i:z (yW n->O)))(Z:I->J->yW n->O)(B:∀i j u v,o.Adj u v->|Z i j u-Z i j v|<=1)(f:(yW n->O)->O)(G:∀i p,p∈Q i->f p=Finset.univ.sup' zs (λ j=>(∑v,Z i j v*p v)/zg n))(r b:O):(∫⁻ t in Ioo r b,AZ o (d-1) ((⋃ i,Q i)∩{p|f p=t}))<=AZ o d ((⋃ i,Q i)∩{p|f p<=b}):=by
 have K (T:De o):=K3 T.1 T.2.2
  s d L F C Q E D Z f G
 simp only[AZ,bl]
 rw[lintegral_mul_const _ (kW _ (λ T _=>K T)),bL _ (λ T _=>K T)]
 apply mul_le_mul_left;apply qQ;intro T _
 exact WE M T.1 T.2.2 s d L F C Q E D Z
  (λ i j u v YL=>B i j u v (T.2.1 YL)) f G r b
lemma S0{n:l}(o:zK (yW n)){I J:Type*}[z2 I][z2 J][vF J](s:I->w (yW n->O))(d:l)(G:∀i,(s i).card<=d+1)(E:d<=n)(B:∀i p,p∈s i->∑v,p v=1)(Q:I->z (yW n->O))(D:∀i,z5 (Q i))(C:∀i,Q i⊆zA O (s i:z (yW n->O)))(Z:I->J->yW n->O)(f:(yW n->O)->O)(F:∀i p,p∈Q i->f p=Finset.univ.sup' zs (λ j=>(∑v,Z i j v*p v)/zg n)):vG (λ t=>AZ o (d-1) ((⋃ i,Q i)∩{p|f p=t})):=by
 unfold AZ;apply Measurable.div_const
 exact kW _ (λ T _=>K3 T.1 T.2.2
  s d G E B Q D C Z f F)
end
variable{Y:Type*}[zR Y]
lemma Vo{n:l}(s:w Y)(B:s.card=n+1){p:yW n->O}(E:∀i,0<=p i)(y:Y):0<=A0 s B p y:=by
 by_cases C:y∈s
 ·obtain⟨i,D⟩:=(AE s B).surjective ⟨y,C⟩;have h:=uk (EA s B p) i;change A0 s B p (AE s B i).1=p i at h;rw[D]at h;rw[h];exact E i
 ·rw[qD.mp (λ h=>C (F0 s B p h))]
omit [zR Y] in
lemma Vq{n:l}(s:w Y)(B:s.card=n+1)(p:yW n->O):(A0 s B p).sum (λ _ r=>r)=∑i,p i:=by
 rw[Finsupp.sum_of_support_subset _ (F0 s B p) _ (by intros;rfl)]
 rw[←(kQ s (λ y:Y=>A0 s B p y))];change(∑y:s,A0 s B p y.1)=_;rw[←(AE s B).sum_comp (λ y:s=>A0 s B p y.1)];congr 1;funext i;exact uk (EA s B p) i
def GK{n:l}(s:w Y)(B:s.card=n+1)
  (p:yW n->O) (C:p∈Cq n):Ac Y where
 coeff:=A0 s B p
 wj:=Vo s B C.1
 wk:=(Vq s B p).trans C.2
variable[zt Y]
def Dk{n:l}(s:w Y)(B:s.card=n+1)(c:Ac Y)(p:yW n->O):O:=if Z:p∈Cq n then Ac.Aw n c (GK s B p Z) else 0
lemma Ju{n:l}(s:w Y)(C:s.card=n+1)(c:Ac Y)(p:yW n->O)(B:p∈Cq n):Dk s C c p=Ac.Aw n c (GK s C p B):=by simp only[Dk,B2 B]
omit [zt Y] in
lemma Je{n:l}(s S:w Y)(B:s.card=n+1)(C:s⊆S)(c:Ac Y)(U:S->O)(p:yW n->O):C1 S c n U (A0 s B p)=(∑i,(Ej S c U-U ⟨(AE s B i).1,C (AE s B i).2⟩)*p i)/zg n:=by
 rw[G8]
 have G:∑y:S,((Ej S c U-U y)/zg n)*A0 s B p y=∑y:s,((Ej S c U-U ⟨y.1,C y.2⟩)/zg n)*
    A0 s B p y:=by
  apply Finset.sum_bij_ne_zero (λ y _ _=>⟨y.1,by
   by_contra D
   have E:=qD.mp
    (λ h=>D (F0 s B p h))
   simp[E]at*⟩)
  ·intros;simp
  ·intro a L J b M K F;exact z3 (vJ (λ R:s=>R.1) F)
  ·intro y _ D;exact⟨⟨y.1,C y.2⟩,by simp,by simpa using D,rfl⟩
  ·intros;rfl
 rw[G,←(AE s B).sum_comp]
 simp_rw [show ∀i,A0 s B p (AE s B i).1=p i from
  λ i=>uk (EA s B p) i,n8,lE]
def DJ{n:l}(s S:w Y)(B:s.card=n+1)(C:s⊆S)(c:Ac Y)(R:S->O)(i:yW n):O:=Ej S c R-R ⟨(AE s B i).1,C (AE s B i).2⟩
omit [zR Y] in
lemma Pn{n:l}(s S:w Y)(B:s.card=n+1)(C:s⊆S)(c:Ac Y)(R:S->O)(F:R∈Bd)(u v:yW n)(D:dist (AE s B u).1 (AE s B v).1<=1):|DJ s S B C c R u-DJ s S B C c R v|<=1:=by
 have E:=(Ic R F).2
  ⟨(AE s B v).1,C (AE s B v).2⟩
  ⟨(AE s B u).1,C (AE s B u).2⟩
 unfold DJ;rw[show ∀a b d:O,(a-b)-(a-d)=d-b from by intros;ring]
 exact E.trans (by simpa only[kH,j0]using D)
lemma Jw{n:l}(s S:w Y)(B:s.card=n+1)(C:s⊆S)(c:Ac Y)(J:c.coeff.support⊆S)[vF (Bd:w (S->O))](p:yW n->O)(D:p∈Cq n):Dk s B c p=Finset.univ.sup' zs (λ R:(Bd:w (S->O))=>(∑i,DJ s S B C c R.1 i*p i)/zg n):=by
 have E:(GK s B p D).coeff.support⊆S:=(F0 s B p).trans C
 obtain⟨R,K,Z,G⟩:=Fv S c (GK s B p D) J E n;rw[Ju s B c p D];apply qt
 ·rw[Z];change C1 S c n R (A0 s B p)<=_;rw[Je s S B C];change(∑i,DJ s S B C c R i*p i)/zg n<=_
  exact jl (λ R:(Bd:w (S->O))=>
   (∑i,DJ s S B C c R.1 i*p i)/zg n)
   (qE (⟨R,K⟩:(Bd:w (S->O))))
 ·apply lW;intro R _;have F:=G R.1 R.2;change C1 S c n R.1 (A0 s B p)<=_ at F;simpa only[Je s S B C,DJ]using F
lemma RE{n:l}(N:0<n)(Z:w Y)(B:Z.card=n+1)(c:Ac Y)(o:zK (yW n))(E:∀u v,o.Adj u v->dist (AE Z B u).1 (AE Z B v).1<=1){I:Type*}[z2 I](s:I->w (yW n->O))(d:l)(P:∀i,(s i).card<=d+1)(L:d<=n)(F:∀i p,p∈s i->∑v,p v=1)(Q:I->z (yW n->O))(K:∀i,z5 (Q i))(G:∀i,Q i⊆zA O (s i:z (yW n->O)))(J:∀i,Q i⊆Cq n)(r b:O):(∫⁻ t in Ioo r b,AZ o (d-1) ((⋃ i,Q i)∩{p|Dk Z B c p=t}))<=AZ o d ((⋃ i,Q i)∩{p|Dk Z B c p<=b}):=by
 let S:=Z∪c.coeff.support;have C:Z⊆S:=vZ;have D:c.coeff.support⊆S:=v0;obtain⟨R,M,-⟩:=Fv S c c D D n;let:vF (Bd:w (S->O)):=⟨⟨R,M⟩⟩
 exact Vh N o s d P L F Q K G
  (λ _ (R:(Bd:w (S->O)))=>DJ Z S B C c R.1)
  (λ _ R u v YL=>Pn Z S B C c R.1 R.2 u v (E u v YL))
  (Dk Z B c) (λ i p U=>Jw Z S B C c D p (J i U)) r b
lemma SV{n:l}(Z:w Y)(B:Z.card=n+1)(c:Ac Y)(o:zK (yW n)){I:Type*}[z2 I](s:I->w (yW n->O))(d:l)(M:∀i,(s i).card<=d+1)(K:d<=n)(E:∀i p,p∈s i->∑v,p v=1)(Q:I->z (yW n->O))(J:∀i,z5 (Q i))(F:∀i,Q i⊆zA O (s i:z (yW n->O)))(G:∀i,Q i⊆Cq n):vG (λ t=>AZ o (d-1) ((⋃ i,Q i)∩{p|Dk Z B c p=t})):=by
 let S:=Z∪c.coeff.support;have C:Z⊆S:=vZ;have D:c.coeff.support⊆S:=v0;obtain⟨R,L,-⟩:=Fv S c c D D n;let:vF (Bd:w (S->O)):=⟨⟨R,L⟩⟩
 exact S0 o s d M K E Q J F
  (λ _ (R:(Bd:w (S->O)))=>DJ Z S B C c R.1)
  (Dk Z B c) (λ i p U=>Jw Z S B C c D p (G i U))
end Aa
namespace Aa
section
variable{V:Type*}[zH V][zT O V]
lemma SW[zO V][uc V](s:w V):z5 (ni O (zA O (s:z V))):=by
 have B:kv ((ue O (zA O (s:z V))):z V):=by
  rw[kP];let:=finiteDimensional_direction_affineSpan_of_finite O s.finite_toSet;exact(ue O (s:z V)).closed_of_finiteDimensional
 exact(B.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image).mpr
  isOpen_interior.measurableSet
end
section
open scoped Ab.Aa
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}
lemma Wd(s:w Y){p:yY Y}(C:p∈zA O (Aj s:z (yY Y))):p.support⊆s:=by
 have B:p∈AX s:=by
  simpa only[Aj,za,CI]using C
 exact B.2.2
lemma It{n:l}(s:w Y)(D:s.card=n+1){p:yY Y}(C:p∈zA O (Aj s:z (yY Y))):AN s D p∈Cq n:=by
 have B:p∈AX s:=by
  simpa only[Aj,za,CI]using C
 exact⟨λ i=>B.1 _,FZ s D C⟩
lemma KX(Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(d:l)(x:X)(R:∀t∈(Q.T.1 x).wa.faces,zA O (t:z (yY Y))⊆Q.P.1 x->t.card<=d+1):∃(I:Type) (_:z2 I) (s:I->w (yW n->O)) (A:I->z (yW n->O)),(∀i,(s i).card<=d+1)/\(∀i p,p∈s i->∑v,p v=1)/\(∀i,z5 (A i))/\(∀i,A i⊆zA O (s i:z (yW n->O)))/\(∀i,A i⊆Cq n)/\(⋃ i,A i)=AN Z.1 Z.2.2 '' (Q.P.1 x∩AL Z.1):=by
 let:zO (yY Y):=uh (yY Y);let:uc (yY Y):=⟨rfl⟩;let r:=AN Z.1 Z.2.2;let e:=A0 Z.1 Z.2.2
 let L:=Af.Ay (Af.CM (Q.T.1 x).wa (Q.P.1 x))
  (zA O (Aj Z.1:z (yY Y)))
 have N:L.faces.Finite:=((Q.T.1 x).finite (Aj Z.1)
  ⟨Z.1,Z.2.1,rfl⟩).subset (λ _ h=>⟨h.1.1,h.2⟩)
 let F:=N.toFinset;let I:=vB F.card
 let V:I ≃ {t // t∈L.faces}:=
  (F.equivFin).symm.trans (Set.Pu (by ext t;exact N.mem_toFinset))
 let s (i:I):=(V i).1.image r;let A (i:I):=zA O (s i:z (yW n->O))∩e ⁻¹' AL Z.1
 have B (i:I):zA O ((V i).1:z (yY Y))⊆
   zA O (Aj Z.1:z (yY Y)):=qL (V i).2.2 (zc O _)
 have D (i:I):zA O (s i:z (yW n->O))=
   r '' zA O ((V i).1:z (yY Y)):=by
  change zA O (((V i).1.image r:w (yW n->O)):z (yW n->O))=_;rw[za,←r.image_convexHull]
 have E (i:I) {p:yW n->O}
   (W:p∈zA O (s i:z (yW n->O))):
   e p∈zA O ((V i).1:z (yY Y)):=by
  rw[D i]at W;obtain⟨q,C,rfl⟩:=W;change A0 Z.1 Z.2.2 (AN Z.1 Z.2.2 q)∈_;rw[E7 _ _ (Wd _ (B i C))];exact C
 refine⟨I,inferInstance,s,A,?_,?_,?_,?_,?_,?_⟩
 ·intro i;exact qM.trans (R _ (V i).2.1.1 (V i).2.1.2)
 ·intro i p W;obtain⟨q,C,rfl⟩:=zS.mp W;exact FZ _ _ ((V i).2.2 C)
 ·intro i
  exact((s i).finite_toSet.isCompact_convexHull O).isClosed.measurableSet.inter
   ((SW (Aj Z.1)).preimage
    e.continuous_of_finiteDimensional.measurable)
 ·exact λ _=>zb
 ·intro i p W;have M:=W.1;rw[D i]at M;obtain⟨q,C,rfl⟩:=M;exact It _ _ (B i C)
 ·apply uR
  ·intro p W;obtain⟨i,W⟩:=z0.mp W;refine⟨e p,⟨(V i).2.1.2 (E i W.1),W.2⟩,?_⟩;exact EA _ _ p
  ·rintro _ ⟨p,W,rfl⟩
   have G:p∈L.space:=by
    change p∈(Af.Ay (Af.CM (Q.T.1 x).wa (Q.P.1 x))
     (zA O (Aj Z.1:z (yY Y)))).space
    rw[Q.P.F4 (Aj Z.1) ⟨Z.1,Z.2.1,rfl⟩ x];exact⟨W.1,qN W.2⟩
   obtain⟨t,U,J⟩:=zB.mp G;obtain⟨i,S⟩:=V.surjective ⟨t,U⟩;apply z0.mpr;refine⟨i,?_,?_⟩
   ·rw[D i,S];exact⟨p,J,rfl⟩
   ·change A0 Z.1 Z.2.2 (AN Z.1 Z.2.2 p)∈AL Z.1;rw[E7 _ _ (EC _ W.2)];exact W.2
end
section
lemma IsLocallyConstant.S1{X A Y:Type*}[zJ X][zf X][zO X][uc X][zO Y]{f:X->A}(B:z9 f)(F:A->Y->ℝ≥0∞)(D:∀a∈zr f,vG (F a)):vG (λ p:X×Y=>F (f p.1) p.2):=by
 let S:=B.range_finite.toFinset
 have E:(λ p:X×Y=>F (f p.1) p.2)=
   λ p=>∑a∈S,({q:X×Y|f q.1=a}.indicator (λ q=>F a q.2)) p:=by
  funext p;rw[xb (f p.1)]
  ·simp
  ·intro a _ C;exact lT (by exact Ne.symm C) _
  ·intro h;exact(h (B.range_finite.mem_toFinset.mpr (jq _))).elim
 rw[E];apply kW;intro a C;apply((D a (B.range_finite.mem_toFinset.mp C)).comp measurable_snd).indicator;exact((B.isClopen_fiber a).isOpen.measurableSet.preimage br)
end
namespace Ai
open scoped Ab.Aa
section
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}(o:zK Y)(m:o.Connected)
omit [zi H] [zL H Y] [zJ X] [zL H X] in
lemma Jv(Z:Ag K n)(c:Ac Y){p:yY Y}(B:p∈AL Z.1):letI:=Am o m
  Dk Z.1 Z.2.2 c (AN Z.1 Z.2.2 p)=
   Al o m K n c p:=by
 let:=Am o m
 have C:p∈(yV K).space:=zB.mpr
   ⟨Aj Z.1,⟨Z.1,Z.2.1,rfl⟩,qN B⟩
 rw[Ju _ _ _ _ (It _ _ (qN B))];simp only[Al,B2 C];congr 1;apply Ac.DK;change A0 Z.1 Z.2.2 (AN Z.1 Z.2.2 p)=_;rw[E7 _ _ (EC _ B),Bm]
omit [zi H] [zL H Y] [zJ X] [zL H X] in
lemma Ho(Z:Ag K n)(c:Ac Y)(A:z (yY Y))(E:A⊆AL Z.1)(R:z O):letI:=Am o m
  AN Z.1 Z.2.2 '' (A∩(Al o m K n c ⁻¹' R))=(AN Z.1 Z.2.2 '' A)∩
   (Dk Z.1 Z.2.2 c ⁻¹' R):=by
 let:=Am o m;ext p;constructor
 ·rintro⟨q,⟨B,D⟩,rfl⟩;refine⟨⟨q,B,rfl⟩,?_⟩;simpa only[x4,Jv o m Z c (E B)]using D
 ·rintro⟨⟨q,B,rfl⟩,C⟩;refine⟨q,⟨B,?_⟩,rfl⟩;simpa only[x4,Jv o m Z c (E B)]using C
lemma SG(R:0<n)(Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(c:Ac Y)(d:l)(F:d<=n)(x:X)(M:∀t∈(Q.T.1 x).wa.faces,zA O (t:z (yY Y))⊆Q.P.1 x->t.card<=d+1)(r b:O):(∫⁻ t in Ioo r b,Ax o Q Z (d-1) {v|Al o m K n c v=t} x)<=Ax o Q Z d {v|Al o m K n c v<=b} x:=by
 let:=Am o m;obtain⟨I,L,s,A,S,E,J,C,G,N⟩:=KX Q Z d x M;let:z2 I:=L
 have B (u v:yW n) (YL:(BZ o Z.1 Z.2.2).Adj u v):dist (AE Z.1 Z.2.2 u).1
    (AE Z.1 Z.2.2 v).1<=1:=by
  change(o.dist _ _:O)<=1;exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr (show o.Adj _ _ from YL)).le
 have D:=RE R Z.1 Z.2.2 c
  (BZ o Z.1 Z.2.2) B s d S F E A J C G r b
 rw[N]at D;convert D using 1
 ·congr 1;funext t;unfold Ax;congr 1
  simpa only[xK,kX,vc]using
   Ho o m Z c (Q.P.1 x∩AL Z.1)
    q0 {t}
 ·unfold Ax;congr 1
  simpa only[xK,kX,Set.mem_Iic]using
   Ho o m Z c (Q.P.1 x∩AL Z.1)
    q0 (Iic b)
lemma KZ (Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(c:Ac Y)(d:l)(E:d<=n)(x:X)(L:∀t∈(Q.T.1 x).wa.faces,zA O (t:z (yY Y))⊆Q.P.1 x->t.card<=d+1):vG (λ t=>Ax o Q Z (d-1) {v|Al o m K n c v=t} x):=by
 let:=Am o m;obtain⟨I,J,s,A,N,D,G,B,F,M⟩:=KX Q Z d x L;let:z2 I:=J
 have C:=SV Z.1 Z.2.2 c
  (BZ o Z.1 Z.2.2) s d N E D A G B F
 rw[M]at C;convert C using 1;funext t;unfold Ax;congr 1
 simpa only[xK,kX,vc]using
  Ho o m Z c (Q.P.1 x∩AL Z.1)
   q0 {t}
end
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X][zf X][zO X][uc X]{K:zG Y}{n:l}(o:zK Y)(m:o.Connected)
lemma SX (Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(c:Ac Y)(d:l)(B:d<=n)(D:∀x t,t∈(Q.T.1 x).wa.faces->zA O (t:z (yY Y))⊆Q.P.1 x->t.card<=d+1):vG (λ p:X×O=>Ax o Q Z (d-1) {v|Al o m K n c v=p.2} p.1):=by
 let f (x:X):=Q.P.1 x∩AL Z.1
 have E:z9 f:=Q.P.EY (Aj Z.1)
  ⟨Z.1,Z.2.1,rfl⟩ _ qN
 let F (A:z (yY Y)) (t:O):=AZ (BZ o Z.1 Z.2.2)
  (d-1) (AN Z.1 Z.2.2 ''
   (A∩{v|Al o m K n c v=t}))
 have C:∀A∈zr f,vG (F A):=by
  rintro A ⟨x,rfl⟩
  simpa only[F,f,xK,Ax]using
   KZ o m Q Z c d B x (D x)
 simpa only[F,f,xK,Ax]using Ab.Aa.IsLocallyConstant.S1 E F C
lemma RX[zV Y](Q:Ae.AB (H:=H) (X:=X) (yV K))(μ:ub X)[SFinite μ](B:z X)(c:Ac Y)(F:0<n)(d:l)(C:d<=n)(D:∀x t,t∈(Q.T.1 x).wa.faces->zA O (t:z (yY Y))⊆Q.P.1 x->t.card<=d+1)(r b:O):(∫⁻ t in Ioo r b,∫⁻ x in B,∑' Z:Ag K n,Ax o Q Z (d-1) {v|Al o m K n c v=t} x ∂μ)<=∫⁻ x in B,∑' Z:Ag K n,Ax o Q Z d {v|Al o m K n c v<=b} x ∂μ:=by
 let:zV (Ag K n):=inferInstanceAs (zV {s:w Y // s∈K.faces/\s.card=n+1})
 have E (Z:Ag K n):=SX o m Q Z c d C D;rw[←lintegral_lintegral_swap ((Measurable.tsum E).aemeasurable)];apply uT;intro x;dsimp only;rw[bn (λ Z=>(KZ o m Q Z c d C x (D x)).aemeasurable)];exact tx (λ Z=>SG o m F Q Z c d C x (D x) r b)
end Ai
section
open scoped Ab.Aa
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}
def Ae.AF.MQ
  {ρ:(yY Y)->(yY Y)->O} {R:O}
  (Q:Ae.AF (H:=H) (X:=X)
   (yV K) ρ R n)
  {j:l} (B:j<n):Af.CA ρ R (Q.wb (j+1)).T (Q.wb (j+1)).P where
 next:=(Q.wb j).T
 Bg:=Q.Bg j B
 wg:=λ x=>(Q.Bg j B x).Ds ((Q.wb (j+1)).P.marked x)
 zero:=(Q.wb j).P
 subset:=Q.wl j B
 wh:=Q.drop j B
 wi:=Q.wi j B
end
namespace Ai
open scoped Ab.Aa
section
variable{Y:Type*}[zR Y][zV Y]
local instance:zO (yY Y):=uh (yY Y)
local instance:uc (yY Y):=⟨rfl⟩
variable(K:zG Y)
lemma K1:z5 (yV K).space:=by
 have D:(yV K).space=
   ⋃ s∈K.faces,zA O (Aj s:z (yY Y)):=by
  ext p;rw[zB];simp only[z0];constructor
  ·rintro⟨_,⟨s,C,rfl⟩,B⟩;exact⟨s,C,B⟩
  ·rintro⟨s,C,B⟩;exact⟨Aj s,⟨s,C,rfl⟩,B⟩
 rw[D]
 exact kT λ s=>kT λ _=>
  ((Aj s).finite_toSet.isCompact_convexHull O).isClosed.measurableSet
variable(o:zK Y)[o.LocallyFinite](m:o.Connected){n:l}(hn:0<n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
include hn hK in
lemma KY(c:Ac Y):vG (Al o m K n c):=by
 have J:=Hl o m hn K
  (λ s Z=>by obtain⟨σ,B,C,D,-⟩:=hK s Z;exact⟨σ,B,C,D⟩)
  (λ σ B=>by
   obtain⟨τ,N,G,D,F⟩:=hK σ B.1;have L:σ=τ:=zv G (by rw[D,B.2])
   exact L.symm▸F) c
 have M:=J.measurable_piecewise (vS (y:=(0:O))).continuousOn (K1 K)
 convert M using 1;funext p;by_cases E:p∈(yV K).space
 ·simp only[ty,E,Do]
 ·simp[ty,Al,E]
def A2(c:Ac Y)(J:z O):z (yY Y):=(yV K).space∩Al o m K n c ⁻¹' J
include hn hK in
lemma SN(c:Ac Y)(J:z O)(B:z5 J):z5 (A2 K o m (n:=n) c J):=(K1 K).inter (B.preimage (KY K o m hn hK c))
end
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zV Y][zJ X][zL H X](K:zG Y)(Yq:∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)(o:zK Y)(m:o.Connected)(hi:∀h:H,@q7 Y Y (Am o m).toPseudoEMetricSpace (Am o m).toPseudoEMetricSpace (λ y=>h•y))(n:l)
omit [zV Y] in
include Yq hi in
lemma Jj(c:Ac Y)(J:z O)(h:H):Ae.push h '' A2 K o m (n:=n) c J=A2 K o m (n:=n) (h•c) J:=by
 ext p;constructor
 ·rintro⟨q,⟨B,D⟩,rfl⟩;refine⟨GR K Yq h q B,?_⟩;simpa only[x4,Gb K Yq o m hi n h c q B]using D
 ·rintro⟨F,C⟩;have B:=GR K Yq h⁻¹ p F;refine⟨Ae.push h⁻¹ p,⟨B,?_⟩,?_⟩
  ·have E:=Gb K Yq o m hi n h⁻¹ (h•c) p F;rw[qj]at E;simpa only[x4,E]using C
  ·simpa only[j8]using Ae.E5 h⁻¹ p
omit [zV Y] in
lemma FO (Q:Ae.AB (H:=H) (X:=X) (yV K))(x:X):Q.P.1 x⊆(yV K).space:=by intro p B;exact(Q.T.1 x).space_eq▸((Q.P.marked x).subset_space B)
omit [zV Y] in
lemma Sn (Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:Ag K n)(j:l)(c:Ac Y)(J:z O)(x:X):Ax o Q Z j (A2 K o m (n:=n) c J) x=Ax o Q Z j (Al o m K n c ⁻¹' J) x:=by
 unfold Ax;congr 2;ext p;simp only[A2,qU];constructor
 ·tauto
 ·rintro⟨B,C,D⟩;exact⟨B,C,FO K Q x B,D⟩
omit [zV Y] in
include Yq hi in
lemma UO(P Z:Ae.AB (H:=H) (X:=X) (yV K))(c:Ac Y)(B:z X)(t:O)(x:X):Af.Cw (P.P.1 x) (Z.P.1 x) (λ i:H×Unit=>{v|Al o m K n (i.1•c) v<t}) (λ i:H×Unit=>{v|Al o m K n (i.1•c) v=t}) (λ i:H×Unit=>(λ x=>i.1⁻¹•x)⁻¹' B) x=(Z.P.1 x \ ⋃ h:H,Az B (A2 K o m (n:=n) c (Iio t)) h x)∪ (P.P.1 x∩⋃ h:H,Az B (A2 K o m (n:=n) c {t}) h x):=by
 have G (J:z O) (p:yY Y)
   (U:p∈(yV K).space):p∈Af.CD (λ i:H×Unit=>Al o m K n (i.1•c) ⁻¹' J)
    (λ i:H×Unit=>(λ x=>i.1⁻¹•x)⁻¹' B) x↔
   p∈⋃ h:H,Az B (A2 K o m (n:=n) c J) h x:=by
  simp only[Af.CD,Az,Jj K Yq o m hi n,z0,Prod.exists,x4]
  constructor
  ·rintro⟨h,u,D⟩;refine⟨h,?_⟩
   split_ifs at D ⊢ with W
   ·exact⟨U,D⟩
   ·exact D
  ·rintro⟨h,D⟩;refine⟨h,(),?_⟩
   split_ifs at D ⊢ with W
   ·exact D.2
   ·exact D
 ext p;simp only[Af.Cw,lU,jX,qU];constructor
 ·rintro(⟨F,C⟩ | ⟨U,E⟩)
  ·exact Or.inl ⟨F,λ D=>C ((G (Iio t) p (FO K Z x F)).mpr D)⟩
  ·exact Or.inr ⟨U,(G {t} p (FO K P x U)).mp E⟩
 ·rintro(⟨F,C⟩ | ⟨U,E⟩)
  ·exact Or.inl ⟨F,λ D=>C ((G (Iio t) p (FO K Z x F)).mp D)⟩
  ·exact Or.inr ⟨U,(G {t} p (FO K P x U)).mpr E⟩
end Ai
section
open scoped Ab.Aa
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]
omit [zR Y] [zJ X] in
lemma I4{U V:z (yY Y)}(C:U⊆V)(B:z X)(h:H)(x:X):Az B U h x⊆Az B V h x:=by
 unfold Az
 split_ifs
 ·exact vb C
 ·exact tz _
end
namespace Ai
open scoped Ab.Aa
section
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zV Y][zJ X][zf X][zL H X]{K:zG Y}{n:l}(o:zK Y)[o.LocallyFinite](m:o.Connected)(hn:0<n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
include hn hK in
lemma MR (Q:Ae.AB (H:=H) (X:=X) (yV K))(j:l)(c:Ac Y):∀ᵐ t:O,∀(σ:Ag K n) x,Ax o Q σ j {v|Al o m K n c v<=t} x=Ax o Q σ j {v|Al o m K n c v<t} x:=by
 let:zO (yY Y):=uh (yY Y);let:uc (yY Y):=⟨rfl⟩
 let:zV (Ag K n):=inferInstanceAs (zV {s:w Y // s∈K.faces/\s.card=n+1})
 apply fF.mpr;intro σ;let f (x:X):=Q.P.1 x∩AL σ.1
 have C:z9 f:=Q.P.EY (Aj σ.1)
  ⟨σ.1,σ.2.1,rfl⟩ _ qN
 let:vE (zr f):=C.range_finite.to_subtype;let R:=FL (BZ o σ.1 σ.2.2) σ.1 σ.2.2 j
 have B (A:zr f):∀ᵐ t:O,R (A.1∩{v|Al o m K n c v<=t})=
   R (A.1∩{v|Al o m K n c v<t}):=by
  exact ae_iff.mpr ((OY R A.1
   (KY K o m hn hK c)).measure_zero ui)
 filter_upwards [fF.mpr B] with t D;intro x;simpa only[D2,f,R]using D ⟨f x,jq x⟩
end
section
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X][zO X]{K:zG Y}{n:l}(o:zK Y)(m:o.Connected)
def Bf (Q:Ae.AB (H:=H) (X:=X) (yV K))(Z:ub X)(B:z X)(j:l)(c:Ac Y)(t:O):ℝ≥0∞:=∫⁻ x in B,∑' U:Ag K n,Ax o Q U j {v|Al o m K n c v<=t} x ∂Z
lemma Ng (Q:Ae.AB (H:=H) (X:=X) (yV K))(U:ub X)(B:z X)(j:l)(c:Ac Y):ju (Bf (n:=n) o m Q U B j c):=by intro s t C;unfold Bf;apply uT;intro x;apply tx;intro W;simp only[D2];exact uS λ _ Z=>⟨Z.1,Z.2.trans C⟩
end
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zf X][zL H X][zO X][uc X]{K:zG Y}{n:l}(o:zK Y)[o.LocallyFinite](m:o.Connected)(hn:0<n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
def Gy(c:Ac Y)(b:O):z (Ag K n):={σ|(AL σ.1∩{v|Al o m K n c v<=b}).Nonempty}
include hn hK in
lemma Es(c:Ac Y)(b:O)(N:0<=b):(Gy (K:=K) (n:=n) o m c b).Finite:=by
 have G (σ:w Y) (Z:σ∈K.faces/\σ.card=n+1):
   (o.induce (σ:z Y)).Connected:=by
  obtain⟨τ,Q,M,J,C⟩:=hK σ Z.1;have P:σ=τ:=zv M (by rw[J,Z.2])
  exact P.symm▸C
 have L:=Kw o m hn
  {σ:w Y|σ∈K.faces/\σ.card=n+1} (λ σ Z=>⟨Z.2,G σ Z⟩) c b N
 apply(L.preimage (show zN (λ σ:Ag K n=>σ.1) from kY).injOn).subset;rintro σ ⟨v,F,D⟩;refine⟨σ.2,?_⟩
 have B:=(yV K).convexHull_subset_space
  (show Aj σ.1∈(yV K).faces from
   ⟨σ.1,σ.2.1,rfl⟩) (qN F)
 let p:=Br K ⟨v,B⟩;have E:p.coeff=v:=Bm K ⟨v,B⟩;refine⟨p,?_,?_⟩
 ·rw[E];exact EC σ.1 F
 ·rw[←Di o m K n c p (B8 K ⟨v,B⟩),E];exact D
include hn hK in
lemma Ga (Q:Ae.AB (H:=H) (X:=X) (yV K))(W:ub X)[up W](B:z X)(j:l)(N:∀x t,t∈(Q.T.1 x).wa.faces->zA O (t:z (yY Y))⊆Q.P.1 x->t.card<=j+1)(c:Ac Y)(b:O)(E:0<=b):Bf (n:=n) o m Q W B j c b<∞:=by
 let F:=(Es o m hn hK c b E).toFinset
 have G (σ:Ag K n) (Z:σ∉F) (x:X):
   Ax o Q σ j {v|Al o m K n c v<=b} x=0:=by
  rw[D2]
  have D:(Q.P.1 x∩AL σ.1)∩{v|Al o m K n c v<=b}=∅:=by
   apply qm.mpr;rintro v ⟨⟨_,S⟩,R⟩;exact Z ((Es o m hn hK c b E).mem_toFinset.mpr ⟨v,S,R⟩)
  rw[D,js]
 have L (x:X):(∑' σ:Ag K n,Ax o Q σ j {v|Al o m K n c v<=b} x)<=
   ∑σ∈F,DQ o Q σ j x:=by
  rw[bt (s:=F) (λ σ Z=>G σ Z x)];apply qQ;intro σ _;rw[D2,Lj];exact uS zb
 apply jV (uT L);rw[bL F (λ σ _=>(FM o Q σ j).continuous.measurable)];apply j6.mpr;intro σ _;apply IsLocallyConstant.KR (FM o Q σ j);intro x;apply Lk o Q σ _ j x (N x);obtain⟨τ,U,M,J,C⟩:=hK σ.1 σ.2.1;have D:σ.1=τ:=zv M (by rw[J,σ.2.2])
 exact D.symm▸C
end Ai
namespace DA
open SimpleGraph
variable{Y:Type*}(o:zK Y)
lemma Ql[zR Y]{v a b:Y}(p:o.Walk v v)(B:a∈p.support)(D:o.Adj a b):∃q:o.Walk v v,q.length=p.length+2/\q.support.toFinset=ua b p.support.toFinset:=by
 let q:=(p.takeUntil a B).append
  ((D.toWalk.append D.symm.toWalk).append (p.dropUntil a B))
 refine⟨q,?_,?_⟩
 ·have E:=vJ SimpleGraph.Walk.length (p.take_spec B);simp only[Walk.length_append]at E;simp only[q,Walk.length_append,Adj.length_toWalk];omega
 ·ext y;have F:=vJ (λ r:o.Walk v v=>y∈r.support) (p.take_spec B);simp only[Walk.mem_support_append_iff]at F
  simp only[q,tA,xf,Walk.mem_support_append_iff,Adj.support_toWalk,List.mem_cons]
  have C:a∈(p.takeUntil a B).support:=Walk.end_mem_support _;have G:y=a->y∈(p.takeUntil a B).support:=λ h=>h▸C
  tauto
lemma Qb[z2 Y][zR Y](G:o.Connected)(v:Y)
  (k:l) (N:k<zx Y):
  ∃p:o.Walk v v,p.length=2*k/\p.support.toFinset.card=k+1:=by
 induction k with
 | zero=>exact⟨.nil,by simp,by simp⟩
 | succ k Z=>
  obtain⟨p,P,B⟩:=Z (by omega)
  have M:p.support.toFinset≠zE:=by
   intro L;have C:=vJ Finset.card L;simp only[xU,B]at C;omega
  have J:∃b,b∉p.support.toFinset:=by
   by_contra! U;exact M (Finset.eq_univ_of_forall U)
  obtain⟨b,K⟩:=J;obtain⟨r⟩:=G.preconnected v b
  obtain⟨d,_,D,E⟩:=r.exists_boundary_dart
   (p.support.toFinset:z Y) (by simp) K
  obtain⟨q,Q,F⟩:=Ql o p (by simpa using D) d.adj
  refine⟨q,by omega,?_⟩
  rw[F,xj E,B]
lemma PO[z2 Y][zR Y](C:o.Connected)(v:Y):∃p:o.Walk v v,p.length=2*(zx Y-1)/\p.support.toFinset=zE:=by
 have E:0<zx Y:=Fintype.card_pos_iff.mpr ⟨v⟩;obtain⟨p,D,B⟩:=Qb o C v (zx Y-1) (by omega)
 refine⟨p,D,zv (Finset.subset_univ _) ?_⟩;simp only[xU,B];omega
lemma Hk[zR Y](s:w Y)(E:(o.induce (s:z Y)).Connected)(v:Y)(L:v∈s){n:l}(K:s.card=n+1):∃p:o.Walk v v,p.length=2*n/\p.support.toFinset=s:=by
 obtain⟨p,J,B⟩:=PO (o.induce (s:z Y)) E ⟨v,L⟩;let f:=(rY (G:=o) (s:z Y)).toHom;refine⟨p.map f,?_,?_⟩
 ·change(p.map f).length=2*n;rw[Walk.length_map,J]
  have D:zx (s:z Y)=s.card:=rW s (λ _=>Iff.rfl)
  rw[D,K,tB]
 ·change(p.map f).support.toFinset=s;rw[Walk.support_map];ext y;simp only[tA,List.mem_map];constructor
  ·rintro⟨a,_,rfl⟩;exact a.2
  ·intro C;refine⟨⟨y,C⟩,?_,rfl⟩;have F:(⟨y,C⟩:(s:z Y))∈p.support.toFinset:=B▸qE _;exact tA.mp F
abbrev Ca(v:Y)(n:l):={p:(b:Y)×o.Walk v b // p.2.length=n}
lemma Jl(v:Y):Subsingleton (Ca o v 0):=by
 refine⟨?_⟩;rintro⟨⟨b,p⟩,B⟩ ⟨⟨c,q⟩,C⟩;have D:=p.eq_of_length_eq_zero B;have E:=q.eq_of_length_eq_zero C;subst b;subst c;have F:p=.nil:=Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp B);have G:q=.nil:=Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp C);subst p;subst q;rfl
def Np(v:Y)(n:l):Ca o v (n+1)->(R:o.neighborSet v)×Ca o R n
 | ⟨⟨_,.cons h p⟩,Z⟩=>⟨⟨_,h⟩,⟨⟨_,p⟩,by simpa using Z⟩⟩
def No(v:Y)(n:l):((R:o.neighborSet v)×Ca o R n)->Ca o v (n+1)
 | ⟨⟨R,h⟩,⟨⟨b,p⟩,Z⟩⟩=>⟨⟨b,.cons h p⟩,by change p.length+1=n+1;change p.length=n at Z;omega⟩
lemma Jk(v:Y)(n:l):
  zN (Np o v n):=by
 apply Function.LeftInverse.injective (g:=No o v n);rintro⟨⟨b,p⟩,B⟩;cases p with
 | nil=>simp at B
 | cons h p=>rfl
lemma G9[o.LocallyFinite](v:Y)(n:l):vE (Ca o v n):=by
 induction n generalizing v with
 | zero=>
  let:=Jl o v
  infer_instance
 | succ n Z=>
  let:∀R:o.neighborSet v,vE (Ca o R n):=λ R=>Z R;exact Finite.of_injective _ (Jk o v n)
lemma Nq[o.LocallyFinite](D:l)
  (C:∀v,zx (o.neighborSet v)<=D) (v:Y) (n:l):
  xa (Ca o v n)<=D^n:=by
 induction n generalizing v with
 | zero=>
  let:=Jl o v;rw[Nat.card_of_subsingleton (⟨⟨v,.nil⟩,rfl⟩:Ca o v 0)];simp
 | succ n Z=>
  let:∀R:o.neighborSet v,z2 (Ca o R n):=λ R=>@xn _ (G9 o R n)
  have B:=x9 _ (Jk o v n);rw[vm (α:=(R:o.neighborSet v)×Ca o R n),tC]at B
  calc xa (Ca o v (n+1))<=_:=B
     _<=∑_w:o.neighborSet v,D^n:=qQ λ R _=>by
      simpa only[vm]using Z R
     _=zx (o.neighborSet v)*D^n:=by simp
     _<=D*D^n:=vn _ (C v)
     _=D^(n+1):=by rw[vQ,Nat.mul_comm]
abbrev CV(v:Y)(n:l):={s:w Y // v∈s/\s.card=n+1/\(o.induce (s:z Y)).Connected}
def Fr[zR Y](v:Y)(n:l)(s:CV o v n):o.Walk v v:=(Hk o s.1 s.2.2.2 v s.2.1 s.2.2.1).choose
lemma Oq[zR Y](v:Y)(n:l)(s:CV o v n):(Fr o v n s).length=2*n:=(Hk o s.1 s.2.2.2 v s.2.1 s.2.2.1).choose_spec.1
lemma JN[zR Y](v:Y)(n:l)(s:CV o v n):(Fr o v n s).support.toFinset=s.1:=(Hk o s.1 s.2.2.2 v s.2.1 s.2.2.1).choose_spec.2
def Op[zR Y](v:Y)(n:l):CV o v n->Ca o v (2*n):=λ s=>⟨⟨v,Fr o v n s⟩,Oq o v n s⟩
lemma JM[zR Y](v:Y)(n:l):zN (Op o v n):=by
 intro s t C;have B:=vJ (λ R:Ca o v (2*n)=>R.1.2.support.toFinset) C
 change(Fr o v n s).support.toFinset=(Fr o v n t).support.toFinset at B
 rw[JN,JN]at B;exact z3 B
lemma JO[o.LocallyFinite](v:Y)(n:l):vE (CV o v n):=by let:=G9 o v (2*n);exact Finite.of_injective _ (JM o v n)
lemma Os[o.LocallyFinite](D:l)(B:∀v,zx (o.neighborSet v)<=D)(v:Y)(n:l):xa (CV o v n)<=D^(2*n):=by
 let:=G9 o v (2*n)
 exact(x9 _ (JM o v n)).trans
  (Nq o D B v (2*n))
end DA
namespace Ai
variable{Y:Type*}(o:zK Y)[zR Y][o.LocallyFinite]
lemma Tc(D:l)(F:2<=D)
  (E:∀v,zx (o.neighborSet v)<=D) (k:l) (v:Y):
  (Bq o k v).card+1<=D^(k+1):=by
 induction k generalizing v with
 | zero=>simpa[Bq]using F
 | succ k Z=>
  have K:((o.neighborFinset v).biUnion (Bq o k)).card<=∑R∈o.neighborFinset v,(Bq o k R).card:=tD
  have L:(o.neighborFinset v).card<=D:=by
   rw[SimpleGraph.card_neighborFinset_eq_degree,←jE];exact E v
  have M:=Finset.card_insert_le v ((o.neighborFinset v).biUnion (Bq o k));have B:1<=D^(k+1):=tE _ _ (by omega)
  have C:(Bq o (k+1) v).card+1<=
    2+(o.neighborFinset v).card*(D^(k+1)-1):=by
   change(ua v ((o.neighborFinset v).biUnion (Bq o k))).card+1<=_
   have G:(∑R∈o.neighborFinset v,(Bq o k R).card)<=
     (o.neighborFinset v).card*(D^(k+1)-1):=by
    calc
     _<=∑_w∈o.neighborFinset v,(D^(k+1)-1):=
      qQ λ R _=>by have J:=Z R;omega
     _=_:=by simp
   omega
  calc
   _<=2+(o.neighborFinset v).card*(D^(k+1)-1):=C
   _<=2+D*(D^(k+1)-1):=by gcongr
   _<=D*D^(k+1):=by
    have U:D^(k+1)-1+1=D^(k+1):=Nat.sub_add_cancel B
    nlinarith
   _=D^(k+1+1):=(bI D (k+1)).symm
lemma Td(D:l)(C:2<=D)(B:∀v,zx (o.neighborSet v)<=D)(k:l)(v:Y):(Bq o k v).card<=D^(k+1):=by
 have h:=Tc o D C B k v;omega
lemma Wa(D:l)(C:2<=D)
  (B:∀v,zx (o.neighborSet v)<=D) (k:l) (A:w Y):
  (A.biUnion (Bq o k)).card<=A.card*D^(k+1):=by
 calc
  _<=∑v∈A,(Bq o k v).card:=tD
  _<=∑_v∈A,D^(k+1):=qQ λ v _=>
   Td o D C B k v
  _=_:=by simp
end Ai
namespace DA
variable{Y:Type*}(o:zK Y)[zR Y][o.LocallyFinite]
abbrev Ef(B:w Y)(n:l):={s:w Y // s.card=n+1/\(o.induce (s:z Y)).Connected/\∃v∈B,v∈s}
def Wh(B:w Y)(n:l):Ef o B n->(v:B)×CV o v n:=λ s=>⟨⟨s.2.2.2.choose,s.2.2.2.choose_spec.1⟩,⟨s.1,s.2.2.2.choose_spec.2,s.2.1,s.2.2.1⟩⟩
omit [zR Y] [o.LocallyFinite] in
lemma Md(B:w Y)(n:l):zN (Wh o B n):=by intro s t h;exact z3 (vJ (λ p:(v:B)×CV o v n=>p.2.1) h)
omit [zR Y] in
lemma Ou(B:w Y)(n:l):vE (Ef o B n):=by let:∀v:B,vE (CV o v n):=λ v=>JO o v n;exact Finite.of_injective _ (Md o B n)
omit [zR Y] in
lemma Ot(D:l)
  (E:∀v,zx (o.neighborSet v)<=D) (B:w Y) (n:l):
  xa (Ef o B n)<=B.card*D^(2*n):=by
 let:∀v:B,z2 (CV o v n):=λ v=>@xn _ (JO o v n)
 have C:=x9 _ (Md o B n);rw[vm (α:=(v:B)×CV o v n),tC]at C
 calc
  _<=_:=C
  _<=∑_v:B,D^(2*n):=by
   apply qQ;intro v _;simpa only[vm]using Os o D E v n
  _=_:=by simp
end DA
namespace Ai
open Ac
variable{Y:Type*}(o:zK Y)[zR Y][o.LocallyFinite]
lemma S7(B:o.Connected){n:l}(G:0<n)
  (c p:Ac Y) (σ:w Y) (J:p.coeff.support⊆σ)
  (s:O) (K:0<= s)
  (D:@Aw Y (Am o B).toPseudoMetricSpace n c p<= s):
  ∃v∈c.coeff.support.biUnion (Bq o ⌊s*zg (n:O)⌋₊),v∈σ:=by
 let:zt Y:=Am o B;obtain⟨a,F,v,L,C⟩:=Ma G c p
 have E:(o.dist a v:O)<= s*zg (n:O):=by
  change(o.dist a v:O)<=zg (n:O)*Aw n c p at C
  calc _<=zg (n:O)*Aw n c p:=C
     _<=zg (n:O)*s:=zj D (vg _)
     _=_:=uE _ _
 exact⟨v,qc.mpr ⟨a,F,Hv o B
  ((r0 (xG K (vg _))).mpr E)⟩,J L⟩
abbrev EL(B:o.Connected)(n:l)(tops:z (w Y))(c:Ac Y)(s:O):={Z:w Y // Z∈tops/\∃p:Ac Y,p.coeff.support⊆Z/\@Aw Y (Am o B).toPseudoMetricSpace n c p<= s}
lemma S5(C:o.Connected)(D:l)(J:2<=D)
  (E:∀v,zx (o.neighborSet v)<=D) {n:l} (L:0<n)
  (tops:z (w Y))
  (F:∀Z∈tops,Z.card=n+1/\(o.induce (Z:z Y)).Connected)
  (c:Ac Y) (s:O) (N:0<= s):xa (EL o C n tops c s)<=
   c.coeff.support.card*D^(⌊s*zg (n:O)⌋₊+1)*D^(2*n):=by
 let B:=c.coeff.support.biUnion (Bq o ⌊s*zg (n:O)⌋₊)
 let f:EL o C n tops c s->DA.Ef o B n:=λ Z=>
  ⟨Z.1,(F Z.1 Z.2.1).1,(F Z.1 Z.2.1).2,by
   obtain⟨p,M,G⟩:=Z.2.2;exact S7 o C L c p Z.1 M s N G⟩
 have K:zN f:=by
  intro Z U h;apply z3;exact vJ (λ x:DA.Ef o B n=>x.1) h
 have:vE (DA.Ef o B n):=DA.Ou o B n
 calc
  _<=xa (DA.Ef o B n):=x9 f K
  _<=B.card*D^(2*n):=DA.Ot o D E B n
  _<=_:=vn _ (Wa o D J E _ _)
lemma S6(B:o.Connected)(D:l)(F:2<=D)(C:∀v,zx (o.neighborSet v)<=D){n:l}(J:0<n)(tops:z (w Y))(E:∀Z∈tops,Z.card=n+1/\(o.induce (Z:z Y)).Connected)(c:Ac Y)(G:c.coeff.support.card<=n+1)(s:O)(K:0<= s):xa (EL o B n tops c s)<=(n+1)*D^(⌊s*zg (n:O)⌋₊+1)*D^(2*n):=by
 exact(S5 o B D F C J tops E c s K).trans
  (vn _ (vn _ G))
end Ai
end Aa
open intervalIntegral
namespace Aa
def Bp(n:l)(t:O):O:=t^n/(n.factorial:O)
def B5(n:l)(t:O):O:=∑i∈lX n,Bp (i+1) t
lemma Gg(n:l):vI (Bp n):=by
 unfold Bp
 fun_prop
lemma JR(n:l):vI (B5 n):=by unfold B5;exact bg _ λ _ _=>Gg _
@[simp] lemma XU (t:O):Bp 0 t=1:=by simp[Bp]
@[simp] lemma X9 (t:O):B5 0 t=0:=by simp[B5]
@[simp] lemma Pp (t:O):Bp 1 t=t:=by simp[Bp]
lemma KG(n:l)(b:O):(∫t in 0..b,Bp n t)=Bp (n+1) b:=by
 unfold Bp
 rw[intervalIntegral.integral_div,integral_pow,zero_pow (Nat.succ_ne_zero n),vP,div_div,tF]
 simp only[kZ,k0,jv]
lemma RV(n:l)(b:O):(∫t in 0..b,B5 n t)+b=B5 (n+1) b:=by
 unfold B5
 rw[intervalIntegral.integral_finsetSum (λ i _=>
  (Gg (i+1)).intervalIntegrable 0 b)]
 simp only[KG];rw[Finset.sum_range_succ'];simp only[u1,Pp]
lemma RW(n:l)(b c Z:O):(∫t in 0..b,c*Bp n t-Z*B5 n t)-Z*b=c*Bp (n+1) b-Z*B5 (n+1) b:=by
 have B:fG (λ t=>c*Bp n t) ui 0 b:=(bF.mul (Gg n)).intervalIntegrable 0 b
 have C:fG (λ t=>Z*B5 n t) ui 0 b:=(bF.mul (JR n)).intervalIntegrable 0 b
 rw[intervalIntegral.integral_sub B C,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,KG]
 have h:=RV n b;rw[←h];ring
lemma R5
  (M:l->O->O) (n:l) (L Z:O)
  (D:∀k,ju (M k))
  (G:∀k<n,∀b∈lC 0 L,(∫t in 0..b,M k t)-Z*b<=M (k+1) b):∀k≤n,∀b∈lC 0 L,
   M 0 0*Bp k b-Z*B5 k b<=M k b:=by
 intro k;induction k with
 | zero=>
   intro _ b B;simpa using D 0 B.1
 | succ k U=>
   intro E b B;have C:k<=n:=Nat.le_trans (Nat.le_succ k) E
   have J:(∫t in 0..b,M 0 0*Bp k t-Z*B5 k t)<=
      ∫t in 0..b,M k t:=by
    apply intervalIntegral.integral_mono_on B.1
     (((bF.mul (Gg k)).sub
      (bF.mul (JR k))).intervalIntegrable 0 b)
     (D k).intervalIntegrable
    intro t F;exact U C t ⟨F.1,F.2.trans B.2⟩
   have K:=G k (Nat.lt_of_succ_le E) b B;rw[←RW k b (M 0 0) Z];linarith
lemma MK (A V Z M ε E:O)(D:V<A)(J:0<=V)(C:Z<=M)(K:A*M<=V*Z+ε*E):M<=E/(A-V)*ε:=by
 have B:0<A-V:=bB.mpr D;have F:V*Z<=V*M:=zj C J;have h:(A-V)*M<=ε*E:=by nlinarith
 have G:M<=(ε*E)/(A-V):=(bY B).2 (by nlinarith)
 convert G using 1;ring
def EG(D:l):l:=(4*D^3+D+3)^2
lemma VJ{t:l}(B:6<=t):(t+1)^2<=2^t:=by
 induction t,B using kC with
 | base=>norm_num
 | succ t B Z=>
   rw[vQ (2:l) t];have C:(t+1+1)^2<=2*(t+1)^2:=by nlinarith
   omega
lemma UC(n:l):zg (n:O) < (jw n:O)+1:=by
 have C:=te (xt n:(0:O)<=n)
 have B:(n:O) < ((jw n:O)+1)^2:=by
  exact_mod_cast Nat.lt_succ_sqrt' n
 have D:(0:O)<=jw n:=xt _
 nlinarith[vg (n:O)]
lemma Rg(D n:l):⌊(4*(D:O)^2)*zg (n:O)⌋₊<=4*D^2*(jw n+1):=by
 have B:0<=(4*(D:O)^2)*zg (n:O):=by positivity
 have C:=Nat.floor_le B;have E:=(UC n).le;have F:=zj E (by positivity:(0:O)<=4*(D:O)^2)
 have h:(⌊(4*(D:O)^2)*zg (n:O)⌋₊:O)<=4*(D:O)^2*((jw n:O)+1):=C.trans F
 exact_mod_cast h
lemma Qj(D n:l)(P:2<=D)
  (K:EG D<=n):
  (n+1)*D^(⌊(4*(D:O)^2)*zg (n:O)⌋₊+1) < 2^n:=by
 let t:=jw n;have L:4*D^3+D+3<=t:=Nat.le_sqrt'.mpr K
 have J:6<=t:=by
  have F:1<=D^3:=tE 3 D (by omega)
  omega
 have G:n+1<=2^t:=(Nat.succ_le_succ_sqrt' n).trans (VJ J)
 have B:=Rg D n;have C:D<=2^D:=(Nat.lt_two_pow_self (n:=D)).le
 have E:t+D*(4*D^2*(t+1)+1) < t^2:=by
  have M:(4*D^3+D+3)*t<=t*t:=vn t L;have N:4*D^3+D+3<=3*t:=by omega
  nlinarith
 calc
  (n+1)*D^(⌊(4*(D:O)^2)*zg (n:O)⌋₊+1)
    <=2^t*(2^D)^(4*D^2*(t+1)+1):=by
     apply Nat.mul_le_mul G
     exact(Nat.pow_le_pow_left C _).trans
      (tG (by positivity) (Nat.add_le_add_right B 1))
  _=2^(t+D*(4*D^2*(t+1)+1)):=by
   rw[←bM,←bN]
  _<2^(t^2):=Nat.pow_lt_pow_right (by omega) E
  _<=2^n:=tG (by omega) (Nat.sqrt_le' n)
lemma VS(D n:l)(C:2<=D)(J:EG D<=n):((n+1:l):O)*(D:O)^ (⌊(4*(D:O)^2)*zg (n:O)⌋₊+1)*(D:O)^(2*n)/(n.factorial:O) < (2*(D:O)^2)^n/(n.factorial:O):=by
 have F:(0:O) < n.factorial:=by exact_mod_cast Nat.factorial_pos n
 apply(div_lt_div_iff_of_pos_right F).2;have h:=Qj D n C J
 have E:((n+1:l):O)*(D:O)^
   (⌊(4*(D:O)^2)*zg (n:O)⌋₊+1) < (2:O)^n:=by
  exact_mod_cast h
 have B:(0:O) < (D:O)^(2*n):=by positivity
 have G:=mul_lt_mul_of_pos_right E B;simpa only[mul_pow,bM]using G
namespace Ai
open scoped Ab.Aa
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X][zO X]{K:zG Y}{n:l}(o:zK Y)[o.LocallyFinite](m:o.Connected)(hn:0<n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
omit [zR Y] [o.LocallyFinite] in
include hK in
lemma GQ(σ:Ag K n):(o.induce (σ.1:z Y)).Connected:=by
 obtain⟨τ,_,D,C,B⟩:=hK σ.1 σ.2.1;have E:σ.1=τ:=zv D (by rw[C,σ.2.2])
 exact E.symm▸B
omit [zO X] [o.LocallyFinite] in
include hK in
lemma Ss (Q:Ae.AB (H:=H) (X:=X) (yV K))(σ:Ag K n)(W:z (yY Y))(x:X):Ax o Q σ n W x<=zq (1/(n.factorial:O)):=by
 rw[←Vl (BZ o σ.1 σ.2.2)
  (Iv o σ.1 σ.2.2 (GQ o hK σ))]
 apply Vi;rintro _ ⟨v,⟨_,B,_⟩,rfl⟩;exact It _ _ (qN B)
include hn hK in
lemma St(D:l)(M:2<=D)(J:∀v,zx (o.neighborSet v)<=D)(c:Ac Y)(N:c.coeff.support.card<=n+1)(b:O)(E:0<=b):xa (Gy (K:=K) (n:=n) o m c b)<=(n+1)*D^(⌊b*zg (n:O)⌋₊+1)*D^(2*n):=by
 let tops:z (w Y):={s|s∈K.faces/\s.card=n+1}
 let f:Gy (K:=K) (n:=n) o m c b->EL o m n tops c b:=λ σ=>by
  refine⟨σ.1.1,σ.1.2,?_⟩;obtain⟨v,G,C⟩:=σ.2
  have B:=(yV K).convexHull_subset_space
   (show Aj σ.1.1∈(yV K).faces from
    ⟨σ.1.1,σ.1.2.1,rfl⟩) (qN G)
  let p:=Br K ⟨v,B⟩;have F:p.coeff=v:=Bm K ⟨v,B⟩;refine⟨p,?_,?_⟩
  ·rw[F];exact EC _ G
  ·rw[←Di o m K n c p (B8 K ⟨v,B⟩),F];exact C
 have P:zN f:=by
  intro σ U h;apply z3;apply z3;exact vJ (λ s:EL o m n tops c b=>s.1) h
 have L:=Kw o m hn tops
  (λ s Z=>⟨Z.2,GQ o hK ⟨s,Z⟩⟩) c b E
 let:vE (EL o m n tops c b):=L.to_subtype
 exact(x9 f P).trans
  (S6 o m D M J hn tops
   (λ s Z=>⟨Z.2,GQ o hK ⟨s,Z⟩⟩) c N b E)
include hn hK in
lemma Nh
  (Q:Ae.AB (H:=H) (X:=X)
   (yV K))
  (μ:ub X) (B:z X) (c:Ac Y)
  (M:c.coeff.support.card<=n+1) (b:O) (C:0<=b)
  (D:l) (L:2<=D) (E:∀v,zx (o.neighborSet v)<=D):Bf (n:=n) o m Q μ B n c b<=((n+1)*D^(⌊b*zg (n:O)⌋₊+1)*D^(2*n):l)*
    zq (1/(n.factorial:O))*μ B:=by
 let F:=(Es o m hn hK c b C).toFinset
 have G (σ:Ag K n) (Z:σ∉F) (x:X):
   Ax o Q σ n {v|Al o m K n c v<=b} x=0:=by
  rw[D2]
  have N:(Q.P.1 x∩AL σ.1)∩{v|Al o m K n c v<=b}=∅:=by
   apply qm.mpr;rintro v ⟨⟨_,S⟩,R⟩;exact Z ((Es o m hn hK c b C).mem_toFinset.mpr ⟨v,S,R⟩)
  rw[N,js]
 have J (x:X):(∑' σ:Ag K n,Ax o Q σ n {v|Al o m K n c v<=b} x)<=
   (F.card:ℝ≥0∞)*zq (1/(n.factorial:O)):=by
  rw[bt (s:=F) (λ σ Z=>G σ Z x)];simpa using qQ (s:=F) (λ σ _=>Ss o hK Q σ _ x)
 have T:F.card<=(n+1)*D^(⌊b*zg (n:O)⌋₊+1)*D^(2*n):=by
  have h:=St o m hn hK D L E c M b C;simpa only[Nat.card_coe_set_eq,tH _ (Es o m hn hK c b C),F]using h
 calc
  _<=∫⁻ _x in B,(F.card:ℝ≥0∞)*zq (1/(n.factorial:O)) ∂μ:=uT J
  _=(F.card:ℝ≥0∞)*zq (1/(n.factorial:O))*μ B:=by simp
  _<=_:=by gcongr
end Ai
section
lemma UB(F:O->ℝ≥0∞)(J:ju F)(G:∀t,F t<∞)(r b Z:O)(B:r<=b)(D:0<=Z)(C:ℝ≥0∞)(K:C<∞)(h:(∫⁻ t in Ioo r b,F t)<=C+zq Z*zq (b-r)):(∫t in r..b,(F t).toReal)<=C.toReal+Z*(b-r):=by
 rw[intervalIntegral.integral_of_le B,integral_Ioc_eq_integral_Ioo,integral_toReal J.measurable.aemeasurable (lY G)]
 have L:C+zq Z*zq (b-r)≠∞:=by finiteness
 have E:=j9 L h
 rw[lR K.ne (by finiteness),tI,lS D,lS (vL.mpr B)]at E
 exact E
lemma R4(M:l->O->ℝ≥0∞)(n:l)(r R Z:O)(J:r<=R)(D:0<=Z)(E:∀k,ju (M k))(B:∀k t,M k t<∞)(K:∀k<n,∀b∈Icc r R,(∫⁻ t in Ioo r b,M k t)<=M (k+1) b+zq Z*zq (b-r)):(M 0 r).toReal*Bp n (R-r)-Z*B5 n (R-r)<=(M n R).toReal:=by
 let F:l->O->O:=λ k t=>(M k (r+t)).toReal
 have C k:ju (F k):=λ a b Yw=>
  j9 (B k _).ne (E k (vR bA Yw))
 have G k (W:k<n) b (U:b∈Icc 0 (R-r)):
   (∫t in 0..b,F k t)-Z*b<=F (k+1) b:=by
  have P:=UB (M k) (E k) (B k) r (r+b) Z
   (by linarith[U.1]) D (M (k+1) (r+b)) (B _ _) (K k W _ ⟨by linarith[U.1],by linarith[U.2]⟩)
  have L:(∫t in 0..b,F k t)=∫t in r..r+b,(M k t).toReal:=by
   simpa only[F,vN]using intervalIntegral.integral_comp_add_left (a:=0) (b:=b) (λ t=>(M k t).toReal) r
  rw[L];dsimp[F];linarith
 have N:=R5 F n (R-r) Z C G n bA (R-r)
  ⟨vL.mpr J,bA⟩
 simpa only[F,vN,nz]using N
end
namespace Ai
open scoped Ab.Aa
section
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zV Y][zV H][zZ H Y][zJ X][zf X][zL H X][zp H X][zO X][uc X]{K:zG Y}{n:l}[Yq:Fact (∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)]
local instance:zL H (Ag K n):=BK K n Yq.out
local instance:zV (Ag K n):=inferInstanceAs (zV {s:w Y // s∈K.faces/\s.card=n+1})
local instance (σ:Ag K n):vE (zY H σ):=Dm K n Yq.out σ
variable[vE (z1 H (Ag K n))](o:zK Y)[o.LocallyFinite](m:o.Connected)(YO:∀(h:H) u v,o.Adj (h•u) (h•v)↔o.Adj u v)(hi:∀h:H,@q7 Y Y (Am o m).toPseudoEMetricSpace (Am o m).toPseudoEMetricSpace (λ y=>h•y))(hn:0<n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
def Dg(D n:l)(R:O):O:=((n+1)*D^(⌊R*zg (n:O)⌋₊+1)*D^(2*n):l)/(n.factorial:O)
end
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}(o:zK Y)[o.LocallyFinite](m:o.Connected)(hn:0<n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
def Df (Q:Ae.AB (H:=H) (X:=X) (yV K))(j:l)(c:Ac Y)(t:O)(x:X):ℝ≥0∞:=∑' σ:Ag K n,Ax o Q σ j {v|Al o m K n c v<=t} x
omit [o.LocallyFinite] in
lemma Sr (Q:Ae.AB (H:=H) (X:=X) (yV K))(j:l)(c:Ac Y)(b:O)(σ:Ag K n)(B:σ∉Gy (K:=K) (n:=n) o m c b)(x:X):Ax o Q σ j {v|Al o m K n c v<=b} x=0:=by
 rw[D2]
 have C:(Q.P.1 x∩AL σ.1)∩{v|Al o m K n c v<=b}=∅:=by
  apply qm.mpr;rintro v ⟨⟨_,E⟩,D⟩;exact B ⟨v,E,D⟩
 rw[C,js]
include hn hK in
lemma Jf (Q:Ae.AB (H:=H) (X:=X) (yV K))(j:l)(c:Ac Y)(b:O)(C:0<=b):z9 (Df (n:=n) o m Q j c b):=by
 let F:=(Es o m hn hK c b C).toFinset
 have D (x:X):Df (n:=n) o m Q j c b x=
   ∑σ∈F,Ax o Q σ j {v|Al o m K n c v<=b} x:=by
  apply bt;intro σ B
  exact Sr o m Q j c b σ
   (λ h=>B ((Es o m hn hK c b C).mem_toFinset.mpr h)) x
 apply(jW _).mpr;intro x
 have E:∀ᶠ y in nhds x,∀σ∈F,Ax o Q σ j {v|Al o m K n c v<=b} y=Ax o Q σ j {v|Al o m K n c v<=b} x:=F.eventually_all.mpr λ σ _=>(KV o Q σ j _).eventually_eq x
 filter_upwards [E] with y G;rw[D,D];exact zX rfl G
omit [o.LocallyFinite] in
include hK in
lemma HU (Q:Ae.AB (H:=H) (X:=X) (yV K))(σ:Ag K n)(W:z (yY Y))(x:X):Ax o Q σ 0 W x=ug (AN σ.1 σ.2.2 '' (Q.P.1 x∩(AL σ.1∩W))):=by apply Vm _ (Iv o σ.1 σ.2.2 (GQ o hK σ));rintro _ ⟨v,⟨_,B,_⟩,rfl⟩;exact FZ _ _ (qN B)
omit [o.LocallyFinite] in
include hK in
lemma Tz
  (Q:Ae.AB (H:=H) (X:=X)
   (yV K))
  (c:Ac Y) (b:O) (x:X)
  (E:Df (n:=n) o m Q 0 c b x≠0):
  1<=Df (n:=n) o m Q 0 c b x:=by
 have C:∃σ:Ag K n,
   Ax o Q σ 0 {v|Al o m K n c v<=b} x≠0:=by
  by_contra! h;exact E (by simp only[Df,h,tsum_zero])
 obtain⟨σ,B⟩:=C;rw[HU o hK]at B;obtain⟨v,D⟩:=Measure.count_ne_zero_iff.mp B
 calc
  _=ug ({v}:z (yW n->O)):=(Measure.count_singleton v).symm
  _<=_:=uS (singleton_subset_iff.mpr D)
  _=Ax o Q σ 0 {v|Al o m K n c v<=b} x:=(HU o hK Q σ _ x).symm
  _<=_:=ENNReal.le_tsum (f:=λ Z:Ag K n=>
   Ax o Q Z 0 {v|Al o m K n c v<=b} x) σ
end Ai
section
open TopologicalSpace
open scoped Pointwise Function
variable{H X:Type*}[zi H][zJ X][zL H X]
lemma PL [ut X][zf X][qV X][zp H X][zZ H X](x:X)(g:H)(F:g≠1):∃U:z X,vU U/\x∈U/\vH U (g•U):=by
 have D:x≠g•x:=by
  intro h;exact F (IsCancelSMul.eq_one_of_smul h.symm)
 obtain⟨V,C,G,E⟩:=exists_isClopen_of_totally_separated D
 refine⟨V∩(λ y:X=>g•y) ⁻¹' Vᶜ,C.inter (C.compl.preimage (bu g)),⟨G,E⟩,?_⟩
 apply lZ.mpr;intro y J B;obtain⟨R,K,rfl⟩:=B;exact K.2 J.1
lemma PM
  [ut X] [zf X] [qV X]
  [zp H X] [zZ H X]
  (x:X) (s:w H) (J:1∉s):
  ∃U:z X,vU U/\x∈U/\∀g∈s,vH U (g•U):=by
 induction s using kw with
 | empty=>exact⟨uP,isClopen_univ,jY _,by simp⟩
 | @insert g s Z W=>
   have B:g≠1:=by
    intro M;exact J (by simp[M])
   obtain⟨U,K,F,C⟩:=W (λ h=>J (kI h));obtain⟨V,L,G,D⟩:=PL x g B;refine⟨U∩V,K.inter L,⟨F,G⟩,?_⟩;intro k E;rcases xf.mp E with rfl|E
   ·exact D.mono q0 (l0 q0)
   ·exact(C k E).mono zb
     (l0 zb)
lemma P6 [ut X][zf X][qV X][zp H X][zZ H X](s:w H)(J:1∉s):∃(n:l) (W:vB n->Clopens X),(uP:z X)⊆⋃ j,(W j:z X)/\ul (vH on W)/\∀j g,g∈s->vH (W j:z X) (g•(W j:z X)):=by
 choose U Z N R using λ x:X=>PM x s J
 let V:X->Opens X:=λ x=>⟨U x,(Z x).isOpen⟩
 have F:IsOpenCover V:=by
  apply IsOpenCover.of_sets;apply Set.eq_univ_of_forall;intro x;exact z0.mpr ⟨x,N x⟩
 obtain⟨n,W,D,B,C⟩:=F.exists_finite_nonempty_disjoint_clopen_cover
 refine⟨n,W,B,C,?_⟩;intro j g G;obtain⟨x,E⟩:=(D j).2;exact(R x g G).mono E (l0 E)
end
section
open scoped Pointwise
variable{H Y:Type*}[zi H][zL H Y][zZ H Y]
lemma Q7(W:w Y)(U:z (yY Y))(B:∀p∈U,p≠0/\p.support⊆W):{h:H | ¬vH U (Ae.push h '' U)}.Finite:=by
 have E:(⋃ R∈(W:z Y),{h:H|h•R∈W}).Finite:=by
  apply W.finite_toSet.biUnion;intro R _
  exact lG (λ h _ k _ Z=>j2 h k R Z)
   W.finite_toSet
 apply E.subset;intro h F;obtain⟨p,G,q,C,Z⟩:=Set.not_disjoint_iff.mp F;obtain⟨R,D⟩:=Finsupp.support_nonempty_iff.mpr (B q C).1;apply qR.mpr;refine⟨R,(B q C).2 D,?_⟩;apply(B p G).2;rw[qB,←Z,Ae.FS,qj];exact qB.mp D
variable{X:Type*}[zJ X][zL H X]
omit [zZ H Y] [zJ X] in
lemma MN(A:z X)(U:z (yY Y))(F:∀g:H,g≠1->¬vH U (Ae.push g '' U)->vH A (g•A)):∀x,ul (λ h k:H=>vH (Az A U h x) (Az A U k x)):=by
 intro x h k E;by_cases C:h⁻¹•x∈A
 ·by_cases D:k⁻¹•x∈A
  ·simp only[Az,C,D,Do];apply lZ.mpr;rintro p ⟨u,L,rfl⟩ ⟨v,M,B⟩;have K:h⁻¹*k≠1:=λ B=>E (fH.mp B)
   have J:¬vH U (Ae.push (h⁻¹*k) '' U):=by
    apply Set.not_disjoint_iff.mpr;refine⟨u,L,v,M,?_⟩;rw[Ae.GG,B,Ae.E5]
   have G:=lZ.mp (F _ K J) C;apply G;refine⟨k⁻¹•x,D,?_⟩;simp[x1]
  ·simp[Az,D]
 ·simp[Az,C]
lemma PP [ut X][zf X][qV X][zp H X][zZ H X](W:w Y)(U:z (yY Y))(F:∀p∈U,p≠0/\p.support⊆W):∃(R:l) (A:vB R->tJ X),(univ:z X)⊆⋃ i,(A i:z X)/\ul (λ i j=>vH (A i:z X) (A j:z X))/\∀i x,ul (λ h k:H=>vH (Az (A i:z X) U h x) (Az (A i:z X) U k x)):=by
 let S:=(show({h:H | ¬vH U (Ae.push h '' U)} \ {1}).Finite from
  (Q7 W U F).sdiff).toFinset
 have E:1∉S:=by simp[S]
 obtain⟨R,A,D,C,B⟩:=P6 (X:=X) S E;refine⟨R,A,D,?_,?_⟩
 ·exact λ i j Y6=>TopologicalSpace.Clopens.coe_disjoint.mpr (C Y6)
 ·intro i;apply MN;intro g J G;exact B i g (by simp[S,J,G])
end
namespace Ai
section
open scoped Ab.Aa
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zZ H Y][zJ X][ut X][zf X][qV X][zL H X][zp H X][zZ H X]{K:zG Y}{n:l}(o:zK Y)[o.LocallyFinite](m:o.Connected)(hn:0<n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
include hn hK in
lemma PQ(c:Ac Y){R:O}(F:0<=R):∃(J:l) (A:vB J->tJ X),(univ:z X)⊆⋃ i,(A i:z X)/\ul (λ i j=>vH (A i:z X) (A j:z X))/\∀i x,ul (λ h k:H=>vH (Az (A i:z X) (A2 K o m (n:=n) c (Iic R)) h x) (Az (A i:z X) (A2 K o m (n:=n) c (Iic R)) k x)):=by
 apply PP (CF o c n R);rintro v ⟨E,B⟩;let p:=Br K ⟨v,E⟩;have D:p.coeff=v:=Bm K _;have C:=B8 K ⟨v,E⟩;change Al o m K n c v<=R at B;rw[←D,Di o m K n _ p C]at B;rw[←D]
 exact⟨Finsupp.support_nonempty_iff.mp p.CH,Jh o m hn K hK c p C F B⟩
end
lemma Ni(D n:l)(B:2<=D)(E:EG D<=n):Dg D n (4*(D:O)^2)< Bp n (4*(D:O)^2-2*(D:O)^2):=by
 have C:4*(D:O)^2-2*(D:O)^2=2*(D:O)^2:=by ring
 simpa[Dg,Bp,kZ,ta,k0,C]using
  VS D n B E
end Ai
section
open scoped Ab.Aa
section
variable{Y:Type*}[zR Y]
lemma MV(s:w Y){p:yY Y}(C:p∈ue O (zA O (Aj s:z (yY Y)))):DF p=1/\∀y∉s,p y=0:=by
 rw[kP]at C
 refine nM (p:=λ p:yY Y=>
  DF p=1/\∀y∉s,p y=0) C ?_ ?_
 ·intro q G;obtain⟨y,B,rfl⟩:=zS.mp G;refine⟨by simp,?_⟩
  intro R J;simp[show y≠R from λ Z=>J (Z▸B)]
 ·intro a u v U D E F;change DF (a•(u-v)+U)=1/\∀y∉s,(a•(u-v)+U) y=0;constructor
  ·simp[qb,z6,qp,D.1,E.1,F.1]
  ·intro y B;simp[D.2 y B,E.2 y B,F.2 y B]
lemma S9(s:w Y)(p:Ac Y)(M:p.coeff.support⊆s)(K:∀y∈s,0<p.coeff y):p.coeff∈AL s:=by
 let C:=zA O (Aj s:z (yY Y))
 have G:C=AX s:=by
  dsimp[C,Aj];rw[za,CI]
 have F:p.coeff∈C:=G▸⟨p.wj,by simpa using p.wk,M⟩
 let q:ue O C:=⟨p.coeff,(jj O C F)⟩
 let U:z (ue O C):=⋂ y:s,(λ v:ue O C=>v.1 y.1) ⁻¹' Ioi 0
 have J:IsOpen U:=fI λ y=>isOpen_Ioi.preimage
  ((DY y.1).continuous.comp kJ)
 have L:q∈U:=xI.mpr λ y=>K y.1 y.2
 have D:U⊆(uo ⁻¹' C):=by
  intro v N;have E:=MV s v.2;change v.1∈C;apply(lu.mp G v.1).mpr;refine⟨?_,E.1,?_⟩
  ·intro y;by_cases B:y∈s
   ·exact(xI.mp N ⟨y,B⟩).le
   ·rw[E.2 y B]
  ·intro y B;by_contra h;exact qB.mp B (E.2 y h)
 exact⟨q,mem_interior_iff_mem_nhds.mpr
  (Filter.mem_of_superset (J.mem_nhds L) D),rfl⟩
lemma Uf(p:Ac Y):p.coeff∈AL p.coeff.support:=S9 _ p uw λ y Z=>q4 (p.wj y) (Ne.symm (qB.mp Z))
end
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}{ρ:(yY Y)->(yY Y)->O}{R:O}
open Ai
variable(Q:Ae.AF (H:=H) (X:=X) (yV K) ρ R n)(hK:∀s∈K.faces,s.card<=n+1)
include hK in
lemma XH(x:X){v:yY Y}(G:v∈(Q.wb 0).P.1 x):∃U:Ag K n,v∈AL U.1:=by
 have D:v∈(yV K).space:=((Q.wb 0).T.1 x).space_eq▸((Q.wb 0).P.marked x).subset_space G
 let p:=Br K ⟨v,D⟩;have F:p.coeff=v:=Bm K _;have C:=B8 K ⟨v,D⟩
 have E:Aj p.coeff.support∈(yV K).faces:=⟨_,C,rfl⟩
 have J:v∈zA O (Aj p.coeff.support:z (yY Y)):=by
  rw[←F,Aj,za,p.Et]
 have M:=(Q.wc x).Hd (i:=n) bA G
  (show Aj p.coeff.support∈((Q.wc x).T n).faces by
   change _∈((Q.wb n).T.1 x).wa.faces;rw[Q.top];exact E)
  (show zA O (Aj p.coeff.support:z (yY Y))⊆(Q.wc x).Z n by
   change _⊆(Q.wb n).P.1 x;rw[Q.top_space];exact(yV K).convexHull_subset_space E) J
 have B:n+1<=p.coeff.support.card:=M.trans qM;have L:p.coeff.support.card=n+1:=qt (hK _ C) B;exact⟨⟨p.coeff.support,C,L⟩,F▸Uf p⟩
local instance:zO (yY Y):=uh (yY Y)
local instance:uc (yY Y):=⟨rfl⟩
omit [zi H] [zL H Y] [zJ X] [zL H X] in
lemma OU{n:l}(s:w Y)(B:s.card=n+1)(E:z (yY Y))(C:∀p∈E,p.support⊆s):ug (AN s B '' E)=ug E:=by
 have F:A0 s B '' (AN s B '' E)=E:=by
  ext p;constructor
  ·rintro⟨q,⟨v,G,rfl⟩,rfl⟩;rwa[E7 s B (C v G)]
  ·intro D;exact⟨AN s B p,⟨p,D,rfl⟩,E7 s B (C p D)⟩
 rw[←Measure.count_injective_image (LV s B),F]
end
namespace Ai
open scoped Ab.Aa
section
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zV Y][zJ X][zL H X]{K:zG Y}{n:l}(o:zK Y)(m:o.Connected)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected){ρ:(yY Y)->(yY Y)->O}{R:O}(Q:Ae.AF (H:=H) (X:=X) (yV K) ρ R n)
local instance:zO (yY Y):=uh (yY Y)
local instance:uc (yY Y):=⟨rfl⟩
local instance:zV (Ag K n):=inferInstanceAs (zV {s:w Y // s∈K.faces/\s.card=n+1})
include hK in
lemma XE(x:X)(c:Ac Y)(b:O):ug ((Q.wb 0).P.1 x∩{v|Al o m K n c v<=b})<=
   Df (n:=n) o m (Q.wb 0) 0 c b x:=by
 have G:∀s∈K.faces,s.card<=n+1:=by
  intro s L;obtain⟨U,_,D,F,_⟩:=hK s L;exact(qe D).trans_eq F
 have J:(Q.wb 0).P.1 x∩{v|Al o m K n c v<=b}⊆
   ⋃ σ:Ag K n,(Q.wb 0).P.1 x∩
    (AL σ.1∩{v|Al o m K n c v<=b}):=by
  rintro v ⟨C,E⟩;obtain⟨σ,B⟩:=XH Q G x C;exact z0.mpr ⟨σ,C,B,E⟩
 calc
  _<=_:=uS J
  _<=∑' σ:Ag K n,ug ((Q.wb 0).P.1 x∩(AL σ.1∩{v|Al o m K n c v<=b})):=bp _
  _=_:=by
   unfold Df;apply kS;intro σ;rw[HU o hK,OU];exact λ p Z=>EC _ Z.2.1
end
variable{Y:Type*}[zR Y]{K:zG Y}{n:l}(o:zK Y)(m:o.Connected)(hn:0<n)
include hn in
lemma PX(Z:Ag K n){r:O}(R:0<r):∃C:w (Ac Y),(∀c∈C,c.coeff.support⊆Z.1)/\∀v∈zA O (Aj Z.1:z (yY Y)),∃c∈C,Al o m K n c v<=r:=by
 let:=Am o m;let:=Ac.C7 n hn (Dn o m);let S:z (Ac Y):={p|p.coeff.support⊆Z.1};have E:vT S:=KK Z.1 n hn (Dn o m)
 have Q:S⊆⋃ p∈S,r3 p r:=by
  intro p D;exact qR.mpr ⟨p,D,Metric.mem_ball_self R⟩
 obtain⟨T,G,F,B⟩:=E.elim_finite_subcover_image
  (λ _ _=>r4) Q
 refine⟨F.toFinset,λ c U=>G (F.mem_toFinset.mp U),?_⟩;intro v P
 have M:v∈(yV K).space:=(yV K).convexHull_subset_space
   ⟨Z.1,Z.2.1,rfl⟩ P
 let p:=Br K ⟨v,M⟩;have D:p.coeff=v:=Bm K _
 have L:p.coeff.support⊆Z.1:=by
  have N:=P;rw[Aj,za,CI,←D]at N;exact N.2.2
 obtain⟨c,U,J⟩:=qR.mp (B L);refine⟨c,F.mem_toFinset.mpr U,?_⟩;rw[←D,Di o m K n c p (B8 K ⟨v,M⟩)];exact(Ac.GI n p c)▸J.le
end Ai
open scoped Ab.Aa
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}{ρ:(yY Y)->(yY Y)->O}{R:O}(Q:Ae.AF (H:=H) (X:=X) (yV K) ρ R n)(hK:∀s∈K.faces,s.card<=n+1)
include hK in
lemma IT(U:Ag K n)(x:X):((Q.wb 0).P.1 x∩zA O (Aj U.1:z (yY Y))).Finite:=by
 let L:=Af.Ay (Af.CM ((Q.wb 0).T.1 x).wa
  ((Q.wb 0).P.1 x)) (zA O (Aj U.1:z (yY Y)))
 have B:Aj U.1∈(yV K).faces:=⟨U.1,U.2.1,rfl⟩
 have E:L.faces.Finite:=(((Q.wb 0).T.1 x).finite _ B).subset
  (λ t Z=>⟨Z.1.1,Z.2⟩)
 have J:(⋃ t∈L.faces,(t:z (yY Y))).Finite:=E.biUnion (λ t _=>t.finite_toSet)
 apply J.subset;intro v M
 have C:v∈L.space:=by
  change v∈(Af.Ay (Af.CM ((Q.wb 0).T.1 x).wa
   ((Q.wb 0).P.1 x)) (zA O (Aj U.1:z (yY Y)))).space
  rw[(Q.wb 0).P.F4 _ B];exact M
 obtain⟨t,Z,D⟩:=zB.mp C
 have F:t.card<=0+1:=(Q.wc x).C3
  (by rintro _ ⟨s,B,rfl⟩;exact qM.trans (hK s B))
  (x8 n) Z.1.1 Z.1.2
 obtain⟨W,rfl⟩:=v9.mp (by
  exact l1 F (L.nonempty_of_mem_faces Z).card_pos)
 have G:v=W:=by simpa using D
 exact qR.mpr ⟨{W},Z,by simp[G]⟩
end Aa
end Ad.Ab
section
open Ad Ad.Ab Ad.Ab.Aa Ad.Ab.Aa.Af Ad.Ab.Aa.Ae
open scoped Ab.Aa
namespace FT
variable{H X Y:Type}[zi H][zL H X][zL H Y][zJ X][zR Y]{K:zD O (yY Y)}{n:l}{ρ:(yY Y)->(yY Y)->O}{R:O}{count:(X->z (yY Y))->Prop}
lemma LB:MG (H:=H) K n (λ U=>Ee ρ U (2*R)) count↔ ∃Q:AF (H:=H) (X:=X) K ρ R n,count (Q.wb 0).P.1:=by
 constructor
 ·rintro⟨T,P,D,V,N,E,J,M,F,C⟩
  let mk {L B:zD O (yY Y)} (h:L.space=B.space/\(∀s∈L.faces,∃t∈B.faces,zA O (s:z (yY Y))⊆zA O (t:z (yY Y)))/\∀t∈B.faces,AR L (zA O (t:z (yY Y)))/\(Af.Ay L (zA O (t:z (yY Y)))).faces.Finite):Bw B:=⟨L,h.1,h.2.1,λ t e=>(h.2.2 t e).1,λ t e=>(h.2.2 t e).2⟩
  let A (i:l):AW X K:=⟨λ x=>mk (L:=T i x) (V i x),λ t e=>(E i t e).1⟩
  let B (i:l):AB (H:=H) (X:=X) K:=⟨A i,⟨P i,N i,λ t e=>(E i t e).2⟩,J i,M i⟩
  exact⟨⟨B,λ x=>(F x).1,λ x=>(F x).2,λ i e x=>⟨mk (L:=T i x) ((C i e x).1),rfl⟩,λ i e x=>(C i e x).2.1,λ i e x=>(C i e x).2.2.1,λ i e x=>(C i e x).2.2.2⟩,D⟩
 ·rintro⟨Q,D⟩
  refine⟨λ i x=>((Q.wb i).T.1 x).wa,λ i=>(Q.wb i).P.1,D,?_,λ i=>(Q.wb i).P.marked,λ i t e=>⟨(Q.wb i).T.wf t e,(Q.wb i).P.wf t e⟩,λ i=>(Q.wb i).equivariant,λ i=>(Q.wb i).markedEquivariant,λ x=>⟨Q.top x,Q.top_space x⟩,?_⟩
  ·intro i x;let S:=(Q.wb i).T.1 x;exact⟨S.space_eq,S.wd,λ t e=>⟨S.we t e,S.finite t e⟩⟩
  ·intro i e x;refine⟨?_,Q.wl i e x,Q.drop i e x,Q.wi i e x⟩;obtain⟨S,G⟩:=Q.Bg i e x;dsimp only;rw[←G];exact⟨S.space_eq,S.wd,λ t e=>⟨S.we t e,S.finite t e⟩⟩
end FT
end
section
open scoped Pointwise
namespace FT
def MF:Prop:=
∀(H X Y:Type) [zi H] [zV H] [zV Y] [zQ Y] [zL H Y] [zZ H Y] [zJ X] [zf X] [ut X] [qV X] [zL H X] [zp H X] [zZ H X] [zO X] [uc X] (μ:ub X) [uF μ],(∀h:H,uj (λ x:X=>h•x) μ μ)->∀(G:zK Y) [G.LocallyFinite],G.Connected->(∀(h:H) u v,G.Adj (h•u) (h•v)↔G.Adj u v)->∀D n:l,2<=D->(∀y,zx (G.neighborSet y)<=D)->(4*D^3+D+3)^2<=n->∀(F:w (w Y)) (B:zG Y),(∀t∈F,t.card=n+1/\(G.induce (t:z Y)).Connected)->B.faces={s|s.Nonempty/\∃h:H,∃t∈F,s⊆h•t}->let K:=yV B
 let V:=yY Y
 letI:=(letI:zR Y:=lv Y;k1 (qA O (λ y:Y=>lp.single 2 y (1:O)):V→ₗ[O]lp (λ _:Y=>O) 2) inferInstance)
 letI:=uh V
 let E:=λ(p:V) (f:Y->O)=>p.sum λ y r=>r*f y;let ok:=λ U:z V=>∀A⊆U,vV A->∀p∈A,∀q∈A,jg {r | ∃f:Y->O,(∀u v,dist (f u) (f v)<=G.dist u v)/\E p f-E q f=r}/zg n<=2*(4*(D:O)^2);let I:={s:w Y // s∈B.faces/\s.card=n+1}
 ∃C:I->O,(∀s,0<=C s)/\∀ε:O,0<ε->
 let count:=λ P:X->z V=>∀s:I,(∫x,(ug (P x∩zA O ((s.1.image λ y=>z8 y (1:O)):z V))).toReal ∂μ)<=C s*ε;let S:=zD O V;let c:=λ s:w V=>zA O (s:z V);let tr:=λ(A:z (w V)) (p:z V)=>{s∈A|(s:z V)⊆p};let sub:=λ(L B:S)=>L.space=B.space/\(∀s∈L.faces,∃t∈B.faces,c s⊆c t)/\∀t∈B.faces,(∀s∈L.faces,c s∩c t=zA O ((s:z V)∩c t))/\(tr L.faces (c t)).Finite
 let a:=λ h:H=>qH (R:=O) (zM h:Y≃Y)
 ∃(T:l->X->S) (P:l->X->z V),count (P 0)/\(∀i x,sub (T i x) K)/\(∀i x v,v∈P i x->∃s∈(T i x).faces,v∈c s/\c s⊆P i x)/\(∀i t,t∈K.faces->z9 (λ x=>tr (T i x).faces (c t))/\z9 (λ x=>tr {s∈(T i x).faces|c s⊆P i x} (c t)))/\(∀i h x s,s∈(T i x).faces->s.map (a h).toEmbedding∈(T i (h•x)).faces)/\(∀i h x v,v∈P i x->a h v∈P i (h•x))/\(∀x,T n x=K/\P n x=K.space)/\∀i,i<n->∀x,sub (T i x) (T (i+1) x)/\P i x⊆P (i+1) x/\(∀t∈(T (i+1) x).faces,c t⊆P (i+1) x->∀s∈(T i x).faces,c s⊆c t∩P i x->s.card<t.card)/\ok (P (i+1) x \ P i x)
end FT
end
namespace Ad
namespace Ab
open intervalIntegral
namespace Aa
namespace Af
variable{V:Type*}[zH V][zT O V]{K:zD O V}{n:l}
namespace A7
variable(Q:A7 K n)
def AI:={F:w V // F∈(Q.T 0).faces}
lemma QT(F:Q.AI):Ao F.1∈Q.Z n:=by
 rw[Q.top_space];obtain⟨S,D⟩:=Q.Ey (x8 n) bA;have B:F.1∈S.wa.faces:=D.symm▸F.2
 have C:=S.wa.convexHull_subset_space B
  (Da (S.wa.nonempty_of_mem_faces B))
 rw[S.space_eq,Q.top]at C;exact C
lemma Fw(F:Q.AI):∃i,i<=n/\Ao F.1∈Q.Z i:=⟨n,bA,Q.QT F⟩
def AK(F:Q.AI):l:=Nat.find (Q.Fw F)
lemma BO(F:Q.AI):Q.AK F<=n:=(lz (Q.Fw F)).1
lemma D4(F:Q.AI):Ao F.1∈Q.Z (Q.AK F):=(lz (Q.Fw F)).2
lemma SJ(F:Q.AI){i:l}(B:i<Q.AK F):Ao F.1∉Q.Z i:=by
 intro h
 exact Nat.not_lt_of_ge (lA (Q.Fw F)
  ⟨B.le.trans (Q.BO F),h⟩) B
def below(i:l):z V:=if i=0 then ∅ else Q.Z (i-1)
def wt(i:l):z V:=Q.Z i \ Q.below i
def A4(F:Q.AI):z V:=uG (Q.wt (Q.AK F)) (Ao F.1)
lemma E0(F:Q.AI):Ao F.1∈Q.wt (Q.AK F):=by
 refine⟨Q.D4 F,?_⟩;unfold below
 split_ifs with h
 ·simp
 ·exact Q.SJ F (by omega)
lemma EZ(F:Q.AI):Ao F.1∈Q.A4 F:=fJ (Q.E0 F)
lemma Ko(F:Q.AI):Q.A4 F⊆Q.wt (Q.AK F):=bv _ _
end A7
end Af
section
open scoped Ab.Aa
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}{ρ:(yY Y)->(yY Y)->O}{R:O}(Q:Ae.AF (H:=H) (X:=X) (yV K) ρ R n)(hK:∀s∈K.faces,s.card<=n+1)
include hK in
lemma IU(x:X){v:yY Y}(F:v∈(Q.wb 0).P.1 x):v.support∈K.faces/\v.support.card=n+1:=by
 have C:v∈(yV K).space:=((Q.wb 0).T.1 x).space_eq▸((Q.wb 0).P.marked x).subset_space F
 let p:=Ai.Br K ⟨v,C⟩;have E:p.coeff=v:=Ai.Bm K _;have B:v.support∈K.faces:=E▸Ai.B8 K ⟨v,C⟩
 have D:Aj v.support∈(yV K).faces:=⟨_,B,rfl⟩
 have G:v∈zA O (Aj v.support:z (yY Y)):=by
  rw[←E,Aj,za,p.Et]
 have J:=(Q.wc x).Hd (i:=n) bA F
  (show Aj v.support∈((Q.wc x).T n).faces by
   change _∈((Q.wb n).T.1 x).wa.faces;rw[Q.top];exact D)
  (show zA O (Aj v.support:z (yY Y))⊆(Q.wc x).Z n by
   change _⊆(Q.wb n).P.1 x;rw[Q.top_space];exact(yV K).convexHull_subset_space D) G
 exact⟨B,qt (hK _ B) (J.trans qM)⟩
include hK in
lemma XF(x:X):IsDiscrete ((Q.wb 0).P.1 x):=by
 apply isDiscrete_iff_forall_mem_exists_isOpen.mpr;intro p D;let Z:Ag K n:=⟨p.support,IU Q hK x D⟩;let U:z (yY Y):=⋂ y:p.support,{q|q y.1≠0}
 have S:IsOpen U:=fI λ y=>isOpen_ne.preimage
  (DY y.1).continuous
 have E:p∈U:=xI.mpr λ y=>qB.mp y.2;let A:=(Q.wb 0).P.1 x∩zA O (Aj Z.1:z (yY Y));have R:A.Finite:=IT Q hK Z x
 have N:U∩(Q.wb 0).P.1 x⊆A:=by
  rintro q ⟨F,B⟩
  have V:p.support⊆q.support:=λ y W=>qB.mpr
   (xI.mp F ⟨y,W⟩)
  have L:p.support=q.support:=zv V (by
   rw[(IU Q hK x D).2,(IU Q hK x B).2])
  have C:q∈(yV K).space:=((Q.wb 0).T.1 x).space_eq▸((Q.wb 0).P.marked x).subset_space B
  let r:=Ai.Br K ⟨q,C⟩;refine⟨B,?_⟩;change q∈zA O (Aj p.support:z (yY Y))
  rw[show q=r.coeff from(Ai.Bm K ⟨q,C⟩).symm,Aj,za,r.Et]
  rw[Ai.Bm K ⟨q,C⟩];exact L.symm.subset
 refine⟨U\(A\{p}),S.sdiff (R.sdiff.isClosed),?_⟩;ext q;constructor
 ·rintro⟨⟨J,G⟩,B⟩;by_contra M;exact G ⟨N ⟨J,B⟩,M⟩
 ·intro B;have L:q=p:=B;subst q;exact⟨⟨E,λ h=>h.2 rfl⟩,D⟩
include hK in
lemma XD(x:X)(p:yY Y):(uG ((Q.wb 0).P.1 x) p).Subsingleton:=(bw).isDiscrete_iff_subsingleton.mp ((XF Q hK x).mono (bv _ _))
end
namespace Ai
open Af.A7
open scoped Ab.Aa
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}{R:O}(o:zK Y)[o.LocallyFinite](m:o.Connected)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Av o m K n) R n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
omit [zR Y] [o.LocallyFinite] in
include hK in
lemma TL:∀s∈K.faces,s.card<=n+1:=by intro s D;obtain⟨σ,_,B,C,_⟩:=hK s D;exact(qe B).trans_eq C
omit [o.LocallyFinite] in
lemma Fy(x:X)(F:(Q.wc x).AI){p:yY Y}(D:p∈(Q.wc x).A4 F):p∈(yV K).space:=by
 have C:=((Q.wc x).Ko F D).1;have B:=(Q.wc x).subset ((Q.wc x).BO F) bA C;exact(Q.top_space x)▸B
omit [o.LocallyFinite] in
include hK in
lemma Qq(M:0<=R)(x:X)(F:(Q.wc x).AI){p q:yY Y}(D:p∈(Q.wc x).A4 F)(E:q∈(Q.wc x).A4 F):Av o m K n p q<=2*R:=by
 by_cases G:(Q.wc x).AK F=0
 ·have B:(Q.wc x).A4 F=
    uG ((Q.wb 0).P.1 x) (Af.Ao F.1):=by
   simp only[A4,G,wt,below,xN,Set.sdiff_empty];rfl
  have Z:p=q:=(XD Q (TL o hK) x _) (B▸D) (B▸E);subst q
  have L:Av o m K n p p=0:=by
   simp[Av,Ac.Aw,Ac.IG]
  rw[L];positivity
 ·have J:(Q.wc x).AK F-1<n:=by
   have:=(Q.wc x).BO F;omega
  apply Q.wi _ J x ((Q.wc x).A4 F)
   (bw) ?_ p D q E
  have B:(Q.wc x).wt ((Q.wc x).AK F)=(Q.wb ((Q.wc x).AK F-1+1)).P.1 x\
     (Q.wb ((Q.wc x).AK F-1)).P.1 x:=by
   have C:(Q.wc x).AK F-1+1=(Q.wc x).AK F:=by omega
   rw[C];simp only[wt,below,EW G];rfl
  exact B▸(Q.wc x).Ko F
def Dp(n:l)(R:O)(s:w Y):w Y:=s.biUnion (Bq o (⌊(2*R)*zg (n:O)⌋₊+n))
include hK in
lemma JH(T:0<n)(S:0<=R)(x:X)(F:(Q.wc x).AI)(s:w Y)(E:Af.Ao F.1∈zA O (Aj s:z (yY Y))){v:yY Y}(L:v∈(Q.wc x).A4 F):v.support⊆Dp o n R s:=by
 let p:=Br K ⟨Af.Ao F.1,Fy o m Q x F ((Q.wc x).EZ F)⟩
 let q:=Br K ⟨v,Fy o m Q x F L⟩;have G:p.coeff=Af.Ao F.1:=Bm K _;have J:q.coeff=v:=Bm K _;obtain⟨Z,U,B,P,N⟩:=hK q.coeff.support (B8 K _)
 have C:@Ac.Aw Y (Am o m).toPseudoMetricSpace n p q<=2*R:=by
  rw[←UE o m K n p q (B8 K _) (B8 K _),G,J];exact Qq o m Q hK S x F ((Q.wc x).EZ F) L
 have M:=HZ o m T p q Z P N B (2*R)
  (by positivity) C
 have D:p.coeff.support⊆s:=by
  rw[←G,Aj,za,p.Et]at E;exact E
 rw[←J];exact B.trans (M.trans (Finset.biUnion_subset_biUnion_of_subset_left _ D))
end Ai
open scoped Ab.Aa
variable{Y:Type*}
def Fa(U:z (yY Y)):z Y:={y | ∃p∈U,y∈p.support}
variable{H X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}{R:O}(o:zK Y)[o.LocallyFinite](m:o.Connected)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Ai.Av o m K n) R n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
include hK in
lemma JD(D:0<n)(C:0<=R)(x:X)(F:(Q.wc x).AI)(s:w Y)(B:Af.Ao F.1∈zA O (Aj s:z (yY Y))):Fa ((Q.wc x).A4 F)⊆(Ai.Dp o n R s:z Y):=by rintro y ⟨p,E,G⟩;exact Ai.JH o m Q hK D C x F s B E G
include hK in
lemma Oa(E:0<n)(D:0<=R)(x:X)(F:(Q.wc x).AI):(Fa ((Q.wc x).A4 F)).Finite:=by
 have B:=Ai.Fy o m Q x F ((Q.wc x).EZ F);let p:=Ai.Br K ⟨Af.Ao F.1,B⟩;have G:p.coeff=Af.Ao F.1:=Ai.Bm K _
 have C:Af.Ao F.1∈zA O
   (Aj p.coeff.support:z (yY Y)):=by
  rw[←G,Aj,za,p.Et]
 exact(v6 (Ai.Dp o n R p.coeff.support)).subset
  (JD o m Q hK E D x F p.coeff.support C)
end Aa
end Ab
open intervalIntegral
namespace Ab
namespace Cm
variable{X V W:Type*}[zO X][z4 V][ud O V][z4 W][ud O W](μ:ub X)
def wq(f:u9 X V):V:=∑v∈f.range,μ.real (f⁻¹' {v})•v
end Cm
namespace Aa
section
open scoped Pointwise
variable{H Y:Type*}[zi H][zL H Y]
def Bc(T:w (w Y)):zG Y where
 faces:={s|s.Nonempty/\∃h:H,∃t∈T,s⊆h•t}
 isRelLowerSet_faces:=by
  intro s C;refine⟨C.1,?_⟩;intro t D E;obtain⟨h,u,F,B⟩:=C.2;exact⟨E,h,u,F,D.trans B⟩
lemma Eo(T:w (w Y))(h:H) s (D:s∈(Bc (H:=H) T).faces):s.map (zM h).toEmbedding∈(Bc (H:=H) T).faces:=by rw[←F3];obtain⟨B,k,t,E,C⟩:=D;refine⟨tK.mpr B,h*k,t,E,?_⟩;rw[x1];exact tL C
lemma HJ(T:w (w Y)){t:w Y}(C:t∈T)(B:t.Nonempty):t∈(Bc (H:=H) T).faces:=⟨B,1,t,C,by simp only[qv,uQ]⟩
lemma Ov(o:zK Y)(B:∀(h:H) u v,o.Adj (h•u) (h•v)↔o.Adj u v)(h:H)(t:w Y)(C:(o.induce (t:z Y)).Connected):(o.induce (↑(h•t):z Y)).Connected:=by
 let f:o.induce (t:z Y)→g o.induce (↑(h•t):z Y):={
  toFun:=λ y=>⟨h•y.1,lK (a:=h) y.2⟩
  map_rel':=λ Z=>(B h _ _).mpr Z}
 apply C.map f;intro y;obtain⟨R,E,D⟩:=Finset.mem_smul_finset.mp y.2;exact⟨⟨R,E⟩,z3 D⟩
lemma HI(T:w (w Y))(n:l)(o:zK Y)(F:∀(h:H) u v,o.Adj (h•u) (h•v)↔o.Adj u v)(D:∀t∈T,t.card=n+1/\(o.induce (t:z Y)).Connected):∀s∈(Bc (H:=H) T).faces,∃Z∈(Bc (H:=H) T).faces,s⊆Z/\Z.card=n+1/\(o.induce (Z:z Y)).Connected:=by intro s G;obtain⟨E,h,t,B,C⟩:=G;refine⟨h•t,⟨E.mono C,h,t,B,uw⟩,C,?_,Ov o F h t (D t B).2⟩;simpa only[lO]using(D t B).1
def HK(T:w (w Y)):w (w Y):=(T.biUnion rL).filter (·.Nonempty)
lemma Rz(T:w (w Y)){s:w Y}(B:s∈HK T):s∈(Bc (H:=H) T).faces:=by obtain⟨B,C⟩:=zU.mp B;obtain⟨t,E,D⟩:=qc.mp B;exact⟨C,1,t,E,by simpa only[qv]using qz.mp D⟩
lemma Ry(T:w (w Y)){s:w Y}(E:s∈(Bc (H:=H) T).faces):∃h:H,∃t∈HK T,s=t.map (zM h).toEmbedding:=by
 obtain⟨B,h,t,F,C⟩:=E;refine⟨h,h⁻¹•s,?_,?_⟩
 ·apply zU.mpr
  refine⟨qc.mpr ⟨t,F,qz.mpr ?_⟩,tK.mpr B⟩
  have D:=tL (a:=h⁻¹) C;simpa only[qj]using D
 ·rw[←F3,jn]
lemma Kz(T:w (w Y))(n:l)(B:∀t∈T,t.card=n+1):letI:=BK (Bc (H:=H) T) n (Eo T)
  vE (z1 H (Ag (Bc (H:=H) T) n)):=by
 let:=BK (Bc (H:=H) T) n (Eo T)
 let f:T->z1 H (Ag (Bc (H:=H) T) n):=λ t=>uq _ ⟨t.1,HJ T t.2
   (xM.mp (by rw[B t t.2];omega)),B t t.2⟩
 apply Finite.of_surjective f;intro q
 induction q using uf with|_ Z=>
  obtain⟨F,h,t,C,D⟩:=Z.2.1
  have E:Z.1=h•t:=zv D (by
   rw[lO,B t C,Z.2.2])
  refine⟨⟨t,C⟩,ja ?_⟩;apply MulAction.mem_orbit_iff.mpr;refine⟨h⁻¹,z3 ?_⟩;change h⁻¹•Z.1=t;rw[E,qj]
end
open scoped Ab.Aa
variable{Y:Type*}{H X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}{R:O}(o:zK Y)[o.LocallyFinite](m:o.Connected)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Ai.Av o m K n) R n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(hn:0<n)(hR:0<=R)
def EP(x:X)(F:(Q.wc x).AI):w Y:=(Oa o m Q hK hn hR x F).toFinset
@[simp] lemma GB (x:X)(F:(Q.wc x).AI)(y:Y):y∈EP o m Q hK hn hR x F↔ y∈Fa ((Q.wc x).A4 F):=xP _
end Aa
namespace CX
open scoped Ab.Aa
open Aa Aq At Bj BA
variable{Y:Type*}[zQ Y][zQ (yY Y)]{K:zG Y}(T:Af.Bw (yV K))
def wL{k:l}(v:vB k->Y):(yY Y)→ₗ[O](vB k->O):=tn (λ i=>lD (v i))
omit [zQ Y] [zQ (yY Y)] in
@[simp] lemma NW {k:l}(v:vB k->Y)(p:yY Y)(i:vB k):wL v p i=p (v i):=rfl
def BU(s:w Y):=Af.Ay T.wa (zA O (Aj s:z (yY Y)))
omit [zQ (yY Y)] in
lemma D3(s:w Y)(B:s∈K.faces):(BU T s).faces.Finite:=T.finite (Aj s) ⟨s,B,rfl⟩
def Dx(k:l)(v:vB (k+1)->Y):Ah (yY Y) (k+1):=if Z:zE.image v∈K.faces then chain (faces (BU T (zE.image v)) (D3 T _ Z) (k+1)) (wL v) else 0
omit [zQ Y] in
lemma NR{k:l}(A:w (zP (yY Y) (k+1)))(v:vB (k+1)->Y)(Z:q2 (vB (k+1))):chain A (wL (v∘Z))=(uA Z)•chain A (wL v):=by
 unfold chain;rw[xi];apply zX rfl;intro s _
 have B:qW (λ i=>wL (v∘Z) (vertices s i))=(uA Z:O)*qW (λ i=>wL v (vertices s i)):=
  by exact Matrix.det_permute' Z (λ i j=>vertices s i (v j))
 rw[B];rcases tM (uA Z) with h|h
 ·simp[h]
 ·simp only[h,tN,tO,k2,ka,bx,l2,kb,tP,qv]
  exact _root_.neg_smul (qn (qW (λ i=>wL v (vertices s i))):yZ)
   (basis (k+1) s)
lemma WU(k:l)(v:vB (k+1)->Y)(Z:q2 (vB (k+1))):Dx T k (v∘Z)=(uA Z)•Dx T k v:=by
 unfold Dx;simp only[IL]
 split_ifs with U
 ·exact NR _ v Z
 ·simp
lemma WV(k:l)(v:vB (k+1)->Y)(E:¬zN v):Dx T k v=0:=by
 unfold Dx
 split_ifs with Z
 ·unfold chain;apply xq;intro s _;obtain⟨i,j,B,C⟩:=tQ.mp E
  have D:qW (λ a=>wL v (vertices s a))=0:=Matrix.det_zero_of_column_eq C (λ a=>vJ (vertices s a) B)
  rw[D,kc,k3,kR]
 ·rfl
def L6(k:l):A9 Y (k+1) (Ah (yY Y) (k+1)) where
 toFun:=Dx T k
 perm:=WU T k
 zero:=WV T k
def D9:∀k,Ah Y k→ₗ[yZ]Ah (yY Y) k
 | 0=>ws 0 (λ y=>z8 y (1:O))
 | k+1=>(L6 T k).lift
@[simp] lemma Iz (k:l)(v:vB (k+1)->Y):D9 T (k+1) (wp (k+1) v)=Dx T k v:=(L6 T k).EX v
end CX
namespace Aa.Ai
lemma RF{H Y:Type*}[zi H][zL H Y]
  (o:zK Y) (B:o.Connected)
  (C:∀(h:H) u v,o.Adj (h•u) (h•v)↔o.Adj u v) (h:H):@q7 Y Y (Am o B).toPseudoEMetricSpace
   (Am o B).toPseudoEMetricSpace (λ y=>h•y):=by
 let _:=Am o B
 have D (h:H) (u v:Y):o.dist (h•u) (h•v)<=o.dist u v:=by
  let f:o→g o:=⟨λ y=>h•y,λ Z=>(C h _ _).mpr Z⟩;obtain⟨p,E⟩:=B.exists_walk_length_eq_dist u v
  calc _<=(p.map f).length:=rX _
     _=_:=by rw[rZ,E]
 apply Isometry.of_dist_eq;intro u v;change(o.dist (h•u) (h•v):O)=(o.dist u v:O);congr 1;apply qt (D h u v);simpa only[qj]using D h⁻¹ (h•u) (h•v)
end Aa.Ai
end Ab
end Ad
section
namespace Ba
variable{V I:Type}[zH V][zT O V](a:I->V→ₗ[O]O)(b:I->O)(R:w V->w I)
def G7(s:w V):=(R s).image (λ i=>{x|a i x<=b i})
lemma I5(t:w V)(D:∀i,0<=b i)(L:∀s i,i∉R s->∀x∈zA O (s:z V),a i x=0)(u v:w V)(J:t⊆v):Cb t (G7 a b R u)⊆Cb t (G7 a b R v):=by
 intro q B;obtain⟨B,F,C⟩:=zU.mp B;obtain⟨p,G,rfl⟩:=zS.mp B;obtain⟨i,M,rfl⟩:=zS.mp G
 have E:i∈R v:=by
  by_contra h;apply C;apply qq.mpr;intro x K;change a i x<=b i;rw[L v i h x (zn J K)];exact D i
 exact zU.mpr ⟨qJ _ (qJ _ E),F,C⟩
end Ba
end
namespace Ad.Ab.Aa
namespace Af.Cl
open Ba
variable(g:BC){V J:Type}[zH V][zT O V](d:CY V J)(K:zD O V)
abbrev A:=G7 d.form d.level d.BS
abbrev L(s:w V):=(g V).choose s (A d s)
private def GY:=(g V).choose_spec K (A d) (by
 intro s _ p B;obtain⟨i,_,rfl⟩:=zS.mp B;exact⟨_,_,rfl⟩) (by
 intro s _ t C _;apply rM
 ·exact I5 _ _ _ t d.positive d.wM s t (uQ _)
 ·exact I5 _ _ _ t d.positive d.wM t s C)
def G:=(GY g d K).choose
def spec:=(GY g d K).choose_spec
lemma wd{u}(C:u∈(G g d K).faces):∃s∈K.faces,zA O (u:z V)⊆zA O (s:z V):=by
 obtain⟨s,B,h⟩:=(spec g d K).1▸C;refine⟨s,B,?_⟩;have eq:(L g d s).space=zA O (s:z V):=((spec g d K).2.2 s B).2.1;rw[←eq];exact(L g d s).convexHull_subset_space h
lemma NI{P:z V}(B:AR K P){s:w V}(C:s∈(G g d K).faces)(L:(s:z V)⊆P):∃t∈K.faces,(t:z V)⊆P/\zA O (s:z V)⊆zA O (t:z V):=by
 obtain⟨t,D,J⟩:=wd g d K C
 have E:(s:z V)⊆zA O (t:z V)∩P:=subset_inter ((zW O _).trans J) L
 have F:(zA O (t:z V)∩P).Nonempty:=((G g d K).nonempty_of_mem_faces C).to_set.mono E
 refine⟨t.filter (·∈P),FW B D F,?_,?_⟩
 ·intro x M;exact(zU.mp M).2
 ·apply qL
  ·simpa only[Ek]using(B t D▸E)
  ·exact zc O _
lemma Ud{P:z V}(J:AR K P):AR (G g d K) P:=by
 intro s L;obtain⟨t,M,D⟩:=wd g d K L;by_cases E:(zA O (t:z V)∩P).Nonempty
 ·let u:=t.filter (·∈P);have S:u∈K.faces:=FW J M E
  have B:zA O (u:z V)=zA O (t:z V)∩P:=by
   simpa only[u,Ek]using(J t M).symm
  have Q:=((spec g d K).2.2 u S).2.2.2.1 s L
  have C:zA O (s:z V)∩zA O (u:z V)=
    zA O (s:z V)∩P:=by
   rw[B];rw[←xK,qq.mpr D]
  have F:(s:z V)∩zA O (u:z V)=(s:z V)∩P:=by
   rw[B];have N:=(zW O (s:z V)).trans D;rw[←xK,qq.mpr N]
  simpa only[C,F]using Q
 ·have R:zA O (s:z V)∩P=∅:=qm.mpr (λ y Z=>E ⟨y,D Z.1,Z.2⟩)
  have F:(s:z V)∩P=∅:=qm.mpr (λ y Z=>E ⟨y,D (zW O _ Z.1),Z.2⟩)
  rw[R,F,n4]
lemma LJ(t:w V)(B:t∈K.faces):(Ay (G g d K) (zA O (t:z V))).faces=(L g d t).faces:=((spec g d K).2.2 t B).2.2.1
lemma mem_iff{P:z V}(N:AR K P)(s:w V):s∈(Ay (G g d K) P).faces↔ ∃t∈(Ay K P).faces,s∈(L g d t).faces:=by
 constructor
 ·intro J;obtain⟨t,C,F,E⟩:=NI g d K N J.1 J.2;refine⟨t,⟨C,F⟩,?_⟩
  have D:s∈(Ay (G g d K)
    (zA O (t:z V))).faces:=⟨J.1,(zW O _).trans E⟩
  rwa[LJ g d K t C]at D
 ·rintro⟨t,⟨C,F⟩,E⟩
  have D:s∈(Ay (G g d K)
    (zA O (t:z V))).faces:=by
   rw[LJ g d K t C];exact E
  have M:=N t C
  have B:zA O (t:z V)⊆P:=by
   have Q:(t:z V)∩P=t:=qq.mpr F;rw[Q]at M;exact qq.mp M
  exact⟨D.1,D.2.trans B⟩
lemma UW{K:zD O V}{P:z V}(B:AR K P)(D:(Ay K P).faces.Finite):(Ay (G g d K) P).faces.Finite:=by
 have C:(Ay (G g d K) P).faces=
   ⋃ t∈(Ay K P).faces,(L g d t).faces:=by
  ext s;simp only[mem_iff g d K B,z0,fK]
 rw[C];exact D.biUnion (λ t Z=>((spec g d K).2.2 t (show t∈K.faces from Z.1)).1)
def refine{K:zD O V}(T:Bw K):Bw K where
 wa:=G g d T.wa
 space_eq:=(spec g d T.wa).2.1.trans T.space_eq
 wd:=by
  intro s B;obtain⟨t,E,D⟩:=wd g d T.wa B;obtain⟨u,F,C⟩:=T.wd t E;exact⟨u,F,D.trans C⟩
 we:=λ s B=>Ud g d T.wa (T.we s B)
 finite:=λ s B=>UW g d (T.we s B) (T.finite s B)
variable{X:Type}[zJ X]
def E6{K:zD O V}(T:AW X K):AW X K where
 val:=λ x=>refine g d (T.1 x)
 wf:=by
  intro s B;let F:z (w V)->z (w V):=λ A=>⋃ t∈A,(L g d t).faces
  have C (x:X):(Ay (refine g d (T.1 x)).wa
    (zA O (s:z V))).faces=F
    ((Ay (T.1 x).wa (zA O (s:z V))).faces):=by
   ext u;simp only[refine,mem_iff g d (T.1 x).wa ((T.1 x).we s B),F,z0,fK]
  simp_rw [C]
  exact(T.wf s B).comp F
end Af.Cl
namespace Ae
open scoped Ab.Aa
variable{H I Y:Type}[zi H][zL H Y][zZ H Y][z2 I](d:DU I Y)(k:H)(t:O)
private def half (j:H×I):z (yY Y):={p|form d j p<=t}
lemma Mk(h:H)(i:I):push k '' half d t (h,i)=half d t (k*h,i):=by
 ext p;constructor
 ·rintro⟨q,C,rfl⟩;change form d (k*h,i) (push k q)<=t;rw[Gp];exact C
 ·intro B;refine⟨(push k).symm p,?_,(push k).apply_symm_apply p⟩;change form d (h,i) _<=t;rw[←Gp d k h i,bk.apply_symm_apply];exact B
lemma Wx(s:w (yY Y)):((BS (H:=H) d s).image (half d t)).image (λ A=>push k '' A)=(BS (H:=H) d (s.map (push k).toEmbedding)).image (half d t):=by
 ext A;simp only[zS];constructor
 ·rintro⟨_,⟨⟨h,i⟩,B,rfl⟩,rfl⟩;exact⟨(k*h,i),(LI d k h i s).2 B,(Mk d k t h i).symm⟩
 ·rintro⟨⟨h,i⟩,B,rfl⟩;have C:=(LI d k (k⁻¹*h) i s).1 (by simpa using B)
  exact⟨_,⟨_,C,rfl⟩,by simpa using Mk d k t (k⁻¹*h) i⟩
end Ae
namespace Af.Cl
open Ba CY
variable(g:BC){V J:Type}[zH V][zT O V](d:CY V J)(K:zD O V)
lemma side{u}(E:u∈(G g d K).faces)(j:J):zA O (u:z V)⊆{x|d.form j x<=d.level j}\/zA O (u:z V)⊆{x|d.level j<=d.form j x}:=by
 obtain⟨s,C,h⟩:=(spec g d K).1▸E;by_cases B:j∈d.BS s
 ·exact((spec g d K).2.2 s C).2.2.2.2.1 u h _ _ (qJ _ B)
 ·left;intro x F;change d.form j x<=_;have D:(L g d s).space=zA O (s:z V):=((spec g d K).2.2 s C).2.1
  rw[d.wM s j B x (D▸(L g d s).convexHull_subset_space h F)];exact d.positive j
lemma SH(j:J):Ak (G g d K) (K.space∩{x|d.form j x<=d.level j}):=by
 rw[←(show(G g d K).space=K.space from(spec g d K).2.1)];apply AR.KL;intro s C;rcases side g d K C j with h|h
 ·rw[qq.mpr h,qq.mpr ((zW O _).trans h)]
 ·apply HM s _ _ (tz _) (-d.form j) (-d.level j)
  ·exact λ x Z=>fL (h Z)
  ·ext x;apply jI;intro Z;change d.form j x<=d.level j↔-(d.form j x)=-(d.level j);have B:=h Z;change d.level j<=d.form j x at B;constructor <;> intro <;> linarith
lemma HY(j:J):Ak (G g d K) (K.space∩{x|d.form j x=d.level j}):=by
 rw[←(show(G g d K).space=K.space from(spec g d K).2.1)];apply AR.KL;intro s B;rcases side g d K B j with h|h
 ·exact Cp _ _ _ ((zW O _).trans h)
 ·simpa only[xX,neg_inj]using Cp (s:z V) (-d.form j) (-d.level j) (λ x Z=>fL (h (zW O _ Z)))
lemma Bg{K:zD O V}(T:Bw K):BB (refine g d T).wa T.wa:=⟨refine g d (.Ev T.wa),rfl⟩
lemma N0{S:zD O V}{P:z V}(B:Ak (G g d S) P)(A:w J):Ak (G g d S) (d.Hj P A):=by
 have C:=B.KH (I:=A) (Q:=λ j=>{x|d.form j x<=d.level j})
  (λ j=>by simpa only[(show(G g d S).space=S.space from(spec g d S).2.1)]using SH g d S j)

 convert C using 1;ext x;simp only[Hj,qU,qP,xI,Subtype.forall]
lemma L3{S:zD O V}{P:z V}(F:Ak (G g d S) P)(A:w J):Ak (G g d S) (d.CT P A):=by
 have E:=N0 g d F A;have B:=E.inter (Ak.iUnion (λ j:A=>HY g d S j))
 convert B using 1;ext x;simp only[CT,qU,qP,z0,Subtype.exists];constructor
 ·rintro⟨C,j,D,B⟩;exact⟨C,j,D,(show(G g d S).space=S.space from(spec g d S).2.1)▸E.subset_space C,B⟩
 ·rintro⟨C,j,D,_,B⟩;exact⟨C,j,D,B⟩
end Af.Cl
end Ad.Ab.Aa
section
namespace Ad.Ab.Aa.Af.Cl
open CY
variable{V X I J:Type}[zH V][zT O V][zJ X]{K:zD O V}(g:Ba.BC)(d:CY V J)
def Wg(T B:AW X K)(P:A1 T)(pZ:∀x,BB (B.1 x).wa (T.1 x).wa)(H:V->V->O)(R t:O)(f:I->V->O)(patch:I->z V)(A:I->w J)(N:∀i,Ak K (patch i))(e:∀i,K.space∩{p|f i p=t}=d.CT (patch i) (A i))(u:∀j,d.level j=t)(G:∀x F,F∈(T.1 x).wa.faces->∀j,∃v∈F,d.form j v≠t)(r:∀i,jk (f i) K.space)(pM:∀p∈K.space,∃i,f i p<t)(C:∀i p,p∈K.space->∀q,q∈K.space->H p q<=f i p+f i q)(ht:t<=R):CA H R T P:=by
 let S:=E6 g d B
 have D (x:X):BB (S.1 x).wa (T.1 x).wa:=(Bg g d (B.1 x)).trans (pZ x)
 have M (x:X) (i:I):Ak (S.1 x).wa (patch i):=by
  exact(S.1 x).Ds (N i)
 let W:z V:=⋃ i,d.CT (patch i) (A i)
 have y (x:X):Ak (S.1 x).wa W:=Ak.iUnion λ i=>L3 g d (M x i) (A i)
 have n (x:X):(T.1 x).wa.space=K.space:=(T.1 x).space_eq
 have b (x:X):P.1 x⊆K.space:=by
  rw[←n x];exact(P.marked x).subset_space
 have k (x:X):Ak (S.1 x).wa (P.1 x):=(D x).Ds (P.marked x)
 let Z:A1 S:=A1.ofSets S (λ x=>P.1 x∩W)
  (λ x=>(k x).inter (y x)) (by
   intro s hs;have hh:=(P.GJ s hs).comp (λ Q=>Q∩W)
   convert hh using 1;ext x p;simp only[qF,qU];tauto)
 refine{
      next:=S
      Bg:=D
      wg:=k
      zero:=Z
      subset:=λ _=>zb
      wh:=?_
      wi:=?_}
 ·intro x F pW ZM E pL a;let L:=λ j:J=>(B.1 x).wa.space∩{p|d.form j p=d.level j};have hm (j):Ak (S.1 x).wa (L j):=HY g d (B.1 x).wa j
  obtain⟨j,hj⟩:=Ak.Kp hm pL (by
   intro p U;obtain⟨i,Y⟩:=z0.mp (a U).2.2;obtain⟨j,_,c⟩:=Y.2;exact z0.mpr ⟨j,(B.1 x).space_eq.symm▸b x (a U).2.1,c⟩)
  apply Jq ((S.1 x).wa.indep pL)
   ((zW O _).trans (λ p h=>(a h).1)) (d.form j) t
   (λ p h=>((hj (zW O _ h)).2).trans (u j)) (G x F pW j)
 ·intro x
  have c:P.1 x∩W=P.1 x∩⋃ i,{p|f i p=t}:=by
   ext p;simp only[W,qU,z0];constructor
   ·rintro⟨U,i,Y⟩;exact⟨U,i,((e i).symm▸Y).2⟩
   ·rintro⟨U,i,Y⟩;exact⟨U,i,(e i)▸⟨b x U,Y⟩⟩
  change Ee H (P.1 x \ (P.1 x∩W)) (2*R);rw[c];exact VH H (P.1 x) (b x) f t R r pM C ht
def UN(T:AW X K)(P:A1 T)(y:V->V->O)(R t:O)(H:CA y R T P)(f:I->V->O)(patch:I->z V)(A:I->w J)(B:I->z X)(pL:∀i,vU (B i))(L:∀i,Ak K (patch i))(a:∀i,K.space∩{p|f i p=t}=d.CT (patch i) (A i))(k:∀j,d.level j=t)(D:∀x F,F∈(T.1 x).wa.faces->∀j,∃v∈F,d.form j v≠t)(Y:∀s∈K.faces,{i|({p|f i p<t}∩zA O (s:z V)).Nonempty}.Finite)(W:∀s∈K.faces,{i|(d.CT (patch i) (A i)∩zA O (s:z V)).Nonempty}.Finite)(e:∀i,jk (f i) K.space)(C:∀i,∀p∈K.space,∀q∈K.space,y p q<=f i p+f i q)(u:t<=R):{A:CA y R T P // ∀x,A.zero.1 x=Cw (P.1 x) (H.zero.1 x) (λ i=>{p|f i p<t}) (λ i=>{p|f i p=t}) B x}:=by
 let S:=E6 g d H.next
 have c (x:X):BB (S.1 x).wa (H.next.1 x).wa:=Bg g d (H.next.1 x)
 have U (x:X):BB (S.1 x).wa (T.1 x).wa:=(c x).trans (H.Bg x)
 let P':=P.refine U;let Z':=H.zero.refine c
 have G (x:X) (i:I):Ak (S.1 x).wa (patch i):=(S.1 x).Ds (L i)
 have N (x:X) (i:I):Ak (S.1 x).wa
   (d.CT (patch i) (A i)):=L3 g d (G x i) (A i)
 have n (x:X) (i:I):Ak (S.1 x).wa
   ((S.1 x).wa.space \ {p|f i p<t}):=by
  apply Ak.V5 (f i) t
  ·simpa only[(S.1 x).space_eq]using e i
  ·rw[(S.1 x).space_eq,a i];exact N x i
 let Z:=P'.UJ Z' (λ i=>{p|f i p<t})
  (λ i=>d.CT (patch i) (A i)) B pL n N Y W
 have b (x:X):P.1 x⊆K.space:=by
  rw[←(T.1 x).space_eq];exact(P.marked x).subset_space
 have Q (x:X):Z.1 x=Cw (P.1 x) (H.zero.1 x)
   (λ i=>{p|f i p<t}) (λ i=>{p|f i p=t}) B x:=by
  change Cw (P.1 x) (H.zero.1 x) _ _ _ _=_;unfold Cw CD;ext p;simp only[lU,jX,qU,z0];constructor
  ·rintro(pZ | ⟨pZ,i,E⟩)
   ·exact Or.inl pZ
   ·apply Or.inr;refine⟨pZ,i,?_⟩;by_cases M:x∈B i
    ·simp only[M,xN]at E ⊢;exact((a i).symm▸E).2
    ·simpa only[M,x2]using E
  ·rintro(pZ | ⟨pZ,i,E⟩)
   ·exact Or.inl pZ
   ·apply Or.inr;refine⟨pZ,i,?_⟩;by_cases M:x∈B i
    ·simp only[M,xN]at E ⊢;exact a i▸⟨b x pZ,E⟩
    ·simpa only[M,x2]using E
 refine⟨{
      next:=S
      Bg:=U
      wg:=λ x=>(U x).Ds (P.marked x)
      zero:=Z
      subset:=λ x=>UM (H.subset x) _ _ B x
      wh:=?_
      wi:=?_},Q⟩
 ·intro x
  apply((H.wh x).refine (H.zero.marked x) (c x) (H.Bg x)).W9
   (Z'.marked x) d.form d.level
  ·intro j;have h:=HY g d (H.next.1 x).wa j
   change Ak (S.1 x).wa
    ((H.next.1 x).wa.space∩{p|d.form j p=d.level j}) at h
   simpa only[(H.next.1 x).space_eq,←(S.1 x).space_eq]using h
  ·intro F pM j;simpa only[k j]using D x F pM j
  ·intro p pZ;change p∈Cw (P.1 x) (H.zero.1 x) _ _ _ _ at pZ;rcases pZ with pZ | ⟨pZ,E⟩
   ·exact Or.inl pZ.1
   ·obtain⟨i,E⟩:=z0.mp E;apply Or.inr;by_cases M:x∈B i
    ·simp only[M,xN]at E;obtain⟨j,pW,r⟩:=E.2;exact z0.mpr ⟨j,(S.1 x).space_eq.symm▸b x pZ,r⟩
    ·simp only[M,x2,xB]at E
 ·intro x;rw[Q x]
  exact UP y (P.1 x) (H.zero.1 x) f B x
   (b x) (H.wi x) e C u
end Ad.Ab.Aa.Af.Cl
end
namespace Ad.Ab
namespace Aa
namespace Ae
open Af.Cl
open scoped Ab.Aa
variable(g:Ba.BC){H I Y X:Type}[zi H][zL H Y][zZ H Y][z2 I][zJ X][zL H X](d:DU I Y){K:zD O (yY Y)}
lemma cov(D:Af.CY (yY Y) (H×I))(r:O)(B:∀s,A D s=(BS (H:=H) d s).image (λ j=>{p|form d j p<=r}))(T:Af.AW X K)(G:CW (H:=H) T):CW (H:=H) (E6 g D T):=by
 intro k x u L;let e:=(HE (zM k:Y ≃ Y)).toContinuousLinearEquiv;have F:=spec g D (T.1 x).wa;obtain⟨s,E,h⟩:=F.1▸L;apply(spec g D (T.1 (k•x)).wa).1.symm.subset;refine⟨_,G k x s E,?_⟩
 have J:((A D s).image (λ p=>e '' p))=A D (s.map (push k).toEmbedding):=by
  rw[B,B];exact Wx d k r s
 have C:=((F.2.2 s E).2.2.2.2.2 e).symm.subset (Set.mem_image_of_mem _ h);rw[J]at C;exact C
end Ae
namespace Ai
open scoped Ab.Aa
section
variable{H Y C X:Type}[zi H][zL H Y][zZ H Y][zV H][zV Y][zR Y][z2 C][zJ X][zf X][zL H X](o:zK Y)[o.LocallyFinite](m:o.Connected)[mY:zt Y](hm:mY=Am o m){n:l}(hn:0<n)(K:zG Y)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(Yq:∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)(hi:∀h:H,q7 (λ y:Y=>h•y))
include hm hn hK Yq hi in
lemma QJ(g:Ba.BC)(T:Af.AW X (yV K))(P:Af.A1 T)(I:Ae.CW (H:=H) T)(hP:Ae.DB (H:=H) P)(c:C->Ac Y){R:O}(pL:0<R)(pM:∀p:Ac Y,p.coeff.support∈K.faces->∃h:H,∃i:C,Ac.Aw n p (h•c i) < R/2):∃A:Af.CA (Av o m K n) R T P,Ae.CW (H:=H) A.next/\Ae.DB (H:=H) A.zero:=by
 subst mY;let:=Am o m;let S:=λ i=>CF o (c i) n R;let d:=AT.data S c n;let W:=Ae.MC (H:=H) d;let B:=Af.Cl.E6 g W T
 obtain⟨t,L,y⟩:=Af.I1.W5 T B (Tw K)
  (λ j:H×AT.Eg S=>Ae.form d j) (by linarith:R/2<R)
 have U:0<t:=lt_trans (by linarith) L.1
 let D:=Ae.Gk (H:=H) d U
 let A:Af.CA (Av o m K n) R T P:=by
  refine Af.Cl.Wg g D T B P (λ x=>Af.Cl.Bg g W (T.1 x)) (Av o m K n) R t
   (λ i:H×C=>Al o m K n (i.1•c i.2))
   (λ i:H×C=>AT.Dw S K i.1 i.2)
   (λ i:H×C=>AT.CG S i.1 i.2)
   (λ i=>AT.Mj S K i.1 i.2)
   (λ i=>Iy o m rfl hn K hK Yq hi c i.1 i.2 pL.le U L.2.le)
   (λ _=>rfl) ?_ ?_ ?_ ?_ L.2.le
  ·intro x F f j;obtain⟨v,E⟩:=(T.1 x).wa.nonempty_of_mem_faces f;exact⟨v,E,y x j v (Or.inl ((T.1 x).wa.down_closed f (xV.mpr E) (kB _)))⟩
  ·intro i
   apply Hl o m hn K
    (λ s hs=>by obtain⟨σ,G,J,u,_⟩:=hK s hs;exact⟨σ,G,J,u⟩)
   intro σ G;obtain⟨τ,_,pW,hτ,r⟩:=hK σ G.1;have N:σ.card=n+1:=G.2;have Z:σ=τ:=zv pW (by omega)
   rw[Z];exact r
  ·intro v E;let p:=Br K ⟨v,E⟩;obtain⟨h,i,b⟩:=pM p (B8 K ⟨v,E⟩);refine⟨(h,i),?_⟩;change Al o m K n (h•c i) v<t;have Z:p.coeff=v:=Bm K ⟨v,E⟩;rw[←Z,Di o m K n _ _ (B8 K ⟨v,E⟩)];rw[Ac.GI n (h•c i) p];exact b.trans L.1
  ·intro i p hp q hq;exact LD o m K n (i.1•c i.2) p hp q hq
 refine⟨A,Ae.cov g d D t (λ _=>rfl) B (Ae.cov g (Ae.Fq d) W 0 (λ _=>rfl) T I),?_⟩;intro k x v E
 change Ae.push k v∈P.1 (k•x)∩⋃ i:H×C,D.CT (AT.Dw S K i.1 i.2)
   (AT.CG S i.1 i.2)
 have pZ:v∈P.1 x∩⋃ i:H×C,D.CT (AT.Dw S K i.1 i.2)
   (AT.CG S i.1 i.2):=E
 obtain⟨V,M⟩:=pZ;obtain⟨i,a⟩:=z0.mp M
 have e (j:H×C):=Iy o m rfl hn K hK Yq hi c
  j.1 j.2 pL.le U L.2.le
 have Q:=(e i).symm▸a;refine⟨hP k x v V,z0.mpr ⟨(k*i.1,i.2),?_⟩⟩;rw[←e (k*i.1,i.2)];refine⟨GR K Yq k v Q.1,?_⟩;change Al o m K n ((k*i.1)•c i.2) (Ae.push k v)=t;rw[x1,Gb K Yq o m hi n k (i.1•c i.2) v Q.1];exact Q.2
end
section
variable{H Y X:Type}[zi H][zL H Y][zZ H Y][zV H][zV Y][zR Y][zJ X][zf X][zL H X](o:zK Y)[o.LocallyFinite](m:o.Connected)[mY:zt Y](hm:mY=Am o m){n:l}(hn:0<n)(K:zG Y)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(Yq:∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)(hi:∀h:H,q7 (λ y:Y=>h•y))
include hm hn hK Yq hi in
lemma QK(g:Ba.BC)(F:w (w Y))(E:∀s∈F,s∈K.faces)(D:∀s∈K.faces,∃h:H,∃Z∈F,s=Z.map (zM h).toEmbedding)(T:Af.AW X (yV K))(P:Af.A1 T)(L:Ae.CW (H:=H) T)(G:Ae.DB (H:=H) P){R:O}(J:0<R):∃A:Af.CA (Av o m K n) R T P,Ae.CW (H:=H) A.next/\Ae.DB (H:=H) A.zero:=by
 obtain⟨C,_,B⟩:=P3 o m hm hn K hi F E D
  (by linarith:0<R/2)
 exact QJ o m hm hn K hK Yq hi g T P L G
  (λ c:C=>c.1) J (by intro p Q;obtain⟨h,c,M,N⟩:=B p Q;exact⟨h,⟨c,M⟩,N⟩)
end
variable{H Y C X:Type}[zi H][zL H Y][zZ H Y][zV H][zV Y][zR Y][z2 C][zJ X][zf X][zL H X][zp H X](o:zK Y)[o.LocallyFinite](m:o.Connected)[mY:zt Y](hm:mY=Am o m){n:l}(hn:0<n)(K:zG Y)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(Yq:∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)(hi:∀h:H,q7 (λ y:Y=>h•y))
include hm hn hK Yq hi
omit [zV H] [zV Y] [zf X] in
lemma QL(g:Ba.BC)(T:Af.AW X (yV K))(P:Af.A1 T){R t:O}(pZ:0<R)(ht:0<t)(pL:t<=R)(I:Af.CA (Av o m K n) R T P)(hT:Ae.CW (H:=H) I.next)(hP:Ae.DB (H:=H) P)(hZ:Ae.DB (H:=H) I.zero)(c:C->Ac Y)(B:C->z X)(hB:∀i,vU (B i))(E:∀x F,F∈(T.1 x).wa.faces->∀j:H×AT.Eg (λ i=>CF o (c i) n R),∃v∈F,Ae.form (AT.data (λ i=>CF o (c i) n R) c n) j v≠t):∃A:Af.CA (Av o m K n) R T P,Ae.CW (H:=H) A.next/\Ae.DB (H:=H) A.zero/\∀x,A.zero.1 x=Af.Cw (P.1 x) (I.zero.1 x) (λ j:H×C=>{v|Al o m K n (j.1•c j.2) v<t}) (λ j:H×C=>{v|Al o m K n (j.1•c j.2) v=t}) (λ j:H×C=>(λ x=>j.1⁻¹•x) ⁻¹' B j.2) x:=by
 subst mY;let:=Am o m;let S:=λ i=>CF o (c i) n R;let d:=AT.data S c n;let D:=Ae.Gk (H:=H) d ht;let f:=λ j:H×C=>Al o m K n (j.1•c j.2);let patch:=λ j:H×C=>AT.Dw S K j.1 j.2;let CG:=λ j:H×C=>AT.CG S j.1 j.2;let act:=λ j:H×C=>(λ x=>j.1⁻¹•x) ⁻¹' B j.2
 have y (j:H×C):=Iy o m rfl hn K hK Yq hi c
  j.1 j.2 pZ.le ht pL
 have pW (s) (hs:s∈(yV K).faces):=QX o m rfl hn K hK Yq hi c pZ.le s hs
 let W:=Ae.MC (H:=H) d;let V:=Af.Cl.E6 g W I.next;have u (x:X):=Af.Cl.Bg g W (I.next.1 x)
 let pre:Af.CA (Av o m K n) R T P:={
  next:=V,Bg:=λ x=>(u x).trans (I.Bg x),wg:=λ x=>(u x).Ds (I.wg x),zero:=I.zero.refine u,subset:=I.subset,wh:=λ x=>(I.wh x).refine (I.zero.marked x) (u x) (I.Bg x),wi:=I.wi}
 let packed:{A:Af.CA (Av o m K n) R T P // ∀x,A.zero.1 x=Af.Cw (P.1 x) (I.zero.1 x)
    (λ j=>{v|f j v<t}) (λ j=>{v|f j v=t}) act x}:=by
  refine Af.Cl.UN g D T P (Av o m K n) R t pre
   f patch CG act (λ j=>(hB j.2).preimage (bu j.1⁻¹))
   (λ j=>AT.Mj S K j.1 j.2)
   y (λ _=>rfl) E ?_ ?_ ?_ ?_ pL
  ·intro s hs;apply(pW s hs).subset;rintro j ⟨v,G,U⟩;exact⟨v,G.le.trans pL,U⟩
  ·intro s hs;apply(pW s hs).subset;rintro j ⟨v,G,U⟩;rw[←y j]at G;refine⟨v,?_,U⟩;change Al o m K n (j.1•c j.2) v<=R;rw[G.2];exact pL
  ·intro j
   apply Hl o m hn K
    (λ s hs=>by obtain⟨σ,M,e,Yt,_⟩:=hK s hs;exact⟨σ,M,e,Yt⟩)
   intro σ M;obtain⟨τ,_,ZA,hτ,YT⟩:=hK σ M.1;have h:σ.card=n+1:=M.2;have pM:σ=τ:=zv ZA (by omega)
   rw[pM];exact YT
  ·intro j p r q hq;exact LD o m K n (j.1•c j.2) p r q hq
 let A:=packed.1
 have Z (x:X):P.1 x⊆(yV K).space:=by
  rw[←(T.1 x).space_eq];exact(P.marked x).subset_space
 have J:=packed.2;refine⟨A,?_,?_,J⟩
 ·change Ae.CW (H:=H) (Af.Cl.E6 g D V);exact Ae.cov g d D t (λ _=>rfl) V (Ae.cov g (Ae.Fq d) W 0 (λ _=>rfl) I.next hT)
 intro k x v G;rw[J x]at G;rw[J (k•x)]
 have a (j:H×C) (Yz:v∈(yV K).space):
   f (k*j.1,j.2) (Ae.push k v)=f j v:=by
  dsimp only[f];rw[x1,Gb K Yq o m hi n k (j.1•c j.2) v Yz]
 have Q (j:H×C):k•x∈act (k*j.1,j.2)↔x∈act j:=by
  change(k*j.1)⁻¹•(k•x)∈B j.2↔j.1⁻¹•x∈B j.2;rw[jm,x1,qj]
 rcases G with G | ⟨r,L⟩
 ·refine Or.inl ⟨hZ k x v G.1,?_⟩;intro hh;obtain⟨j,L⟩:=z0.mp hh;by_cases N:k•x∈act j
  ·simp only[N,xN]at L;apply G.2;apply z0.mpr;refine⟨(k⁻¹*j.1,j.2),?_⟩
   have ha:x∈act (k⁻¹*j.1,j.2):=by
    change(k⁻¹*j.1)⁻¹•x∈B j.2;change j.1⁻¹•(k•x)∈B j.2 at N;simpa only[jm,j8,x1]using N
   simp only[ha,xN];have pM:=a (k⁻¹*j.1,j.2) (Z x (I.subset x G.1));simp only[fM]at pM;change f j (Ae.push k v)<t at L;change f (k⁻¹*j.1,j.2) v<t;rw[←pM];exact L
  ·simp only[N,x2,xB]at L
 ·obtain⟨j,L⟩:=z0.mp L;refine Or.inr ⟨hP k x v r,z0.mpr ⟨(k*j.1,j.2),?_⟩⟩;by_cases N:x∈act j
  ·have b:=(Q j).mpr N;simp only[N,xN]at L;simp only[b,xN];change f (k*j.1,j.2) (Ae.push k v)=t;rw[a j (Z x r)];exact L
  ·simp only[N,x2,xB]at L
end Ai
end Aa
open intervalIntegral
namespace Aa.Ai
section
open scoped Ab.Aa
section
variable{H Y X:Type}[zi H][zL H Y][zR Y][zV Y][zV H][zZ H Y][zJ X][zf X][zL H X][zp H X](K:zG Y)(Yq:∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)(o:zK Y)[o.LocallyFinite](m:o.Connected)(hi:∀h:H,@q7 Y Y (Am o m).toPseudoEMetricSpace (Am o m).toPseudoEMetricSpace (λ y=>h•y)){n:l}(hn:0<n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
include hn hK Yq hi in
lemma Rk(g:Ba.BC){R:O}(V:0<R)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Av o m K n) R n){j:l}(a:j<n)(c:Ac Y)(B:z X)(U:vU B):∀ᵐ t:O,0<t->t<=R->∃A:Ae.Db (Av o m K n) R (Q.wb (j+1)),∀x,A.Cx.P.1 x=((Q.wb j).P.1 x \ ⋃ h:H,Az B (A2 K o m (n:=n) c (Iio t)) h x)∪ ((Q.wb (j+1)).P.1 x∩⋃ h:H,Az B (A2 K o m (n:=n) c {t}) h x):=by
 let:=Am o m;let S (_:Unit):=CF o c n R;let d:=AT.data S (λ _:Unit=>c) n
 have C:(yV K).faces.Countable:=(r6 K.faces).image (λ s=>Aj s)
 have Z:=(Q.wb (j+1)).T.OZ C (λ k:H×AT.Eg S=>λ v=>Ae.form d k v)
 have G:∀ᵐ t:O,∀x F,F∈((Q.wb (j+1)).T.1 x).wa.faces->
   ∀k y,y∈F->Ae.form d k y≠t:=ae_iff.mpr (Z.measure_zero ui)
 filter_upwards [G] with t D;intro b M
 obtain⟨A,N,W,E⟩:=QL (g:=g) o m rfl hn K hK Yq hi
  (Q.wb (j+1)).T (Q.wb (j+1)).P V b M (Q.MQ a)
  (Q.wb j).equivariant (Q.wb (j+1)).markedEquivariant (Q.wb j).markedEquivariant
  (λ _:Unit=>c) (λ _:Unit=>B) (λ _=>U) (by
   intro x F J k;obtain⟨v,L⟩:=((Q.wb (j+1)).T.1 x).wa.nonempty_of_mem_faces J;exact⟨v,L,D x F J k v L⟩)
 refine⟨⟨A,N,W⟩,λ x=>?_⟩;change A.zero.1 x=_;rw[E x];exact UO K Yq o m hi n (Q.wb (j+1)) (Q.wb j) c B t x
end
section
variable{H Y X:Type}[zi H][zL H Y][zR Y][zV Y][zV H][zZ H Y][zJ X][zf X][zL H X][zp H X][zO X][uc X]{K:zG Y}{n:l}[Yq:Fact (∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)]
local instance:zL H (Ag K n):=BK K n Yq.out
local instance:zV (Ag K n):=inferInstanceAs (zV {s:w Y // s∈K.faces/\s.card=n+1})
local instance (σ:Ag K n):vE (zY H σ):=Dm K n Yq.out σ
variable[vE (z1 H (Ag K n))](o:zK Y)[o.LocallyFinite](m:o.Connected)(YO:∀(h:H) u v,o.Adj (h•u) (h•v)↔o.Adj u v)(hi:∀h:H,@q7 Y Y (Am o m).toPseudoEMetricSpace (Am o m).toPseudoEMetricSpace (λ y=>h•y))(hn:0<n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
include hi hn hK YO in
lemma Rl(g:Ba.BC)(I:ub X)[up I](V:∀h:H,uj (λ x:X=>h•x) I I){R ε:O}(p:0<R)(U:0<=ε)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Av o m K n) R n)(pL:Q.DC (Av o m K n) R (λ d P=>(Ct o I (Bv.Cf (H:=H) (T:=Ag K n)) P d).toReal) ε){j:l}(J:j<n)(c:Ac Y)(B:z X)(f:vU B)(i:∀x,ul (λ h k:H=>vH (Az B (A2 K o m (n:=n) c (Iic R)) h x) (Az B (A2 K o m (n:=n) c (Iic R)) k x))):∀ᵐ t:O,0<t->t<=R->(∫⁻ x in B,∑' σ:Ag K n,Ax o (Q.wb j) σ j {v|Al o m K n c v<t} x ∂I)<=(∫⁻ x in B,∑' σ:Ag K n,Ax o (Q.wb (j+1)) σ j {v|Al o m K n c v=t} x ∂I)+zq ε:=by
 let:zO (yY Y):=uh (yY Y);let:uc (yY Y):=⟨rfl⟩
 have F (s) (pW:s∈K.faces):s.card<=n+1:=by
  obtain⟨τ,W,L,M,-⟩:=hK s pW;exact(qe L).trans_eq M
 have Z (σ:Ag K n):(o.induce (σ.1:z Y)).Connected:=by
  obtain⟨τ,W,L,M,N⟩:=hK σ.1 σ.2.1;have q:σ.1=τ:=zv L (by rw[M,σ.2.2])
  exact q.symm▸N
 let reps:=Bv.Cf (H:=H) (T:=Ag K n);have b:=Tk o I reps (λ σ _=>Z σ) Q F J.le
 filter_upwards [Rk (g:=g) K Yq.out o m hi hn hK p Q J c B f] with t E;intro r e;obtain⟨A,G⟩:=E r e;have C:=Ae.Tl o I reps (λ σ _=>Z σ) Q F J A
 have D:=Tm (n:=n) o YO (Q.wb (j+1)) (Q.wb j) A.Cx
  I V j B f.isOpen.measurableSet
  (A2 K o m (n:=n) c (Iio t)) (A2 K o m (n:=n) c {t})
  (by
   intro x h;unfold Az
   split_ifs
   ·rw[Jj K Yq.out o m hi n];exact SN K o m hn hK (h•c) (Iio t) measurableSet_Iio
   ·exact MeasurableSet.empty)
  (by
   intro x h k S
   have a:A2 K o m (n:=n) c (Iio t)⊆A2 K o m (n:=n) c (Iic R):=λ _ pZ=>⟨pZ.1,pZ.2.le.trans e⟩
   exact(i x S).mono (I4 a B h x) (I4 a B k x)) G
 have pM:=Tb b
  (Pt b.ne C.ne U (pL j J A)) D
 simpa only[Sn,kX,Set.mem_Iio,vc]using pM
include hi hn hK YO in
lemma Rm(g:Ba.BC)(A:ub X)[up A]
  (L:∀h:H,uj (λ x:X=>h•x) A A)
  {R ε:O} (a:0<R) (J:0<=ε)
  (Q:Ae.AF (H:=H) (X:=X)
   (yV K)
   (Av o m K n) R n)
  (N:Q.DC (Av o m K n) R
   (λ d P=>(Ct o A (Bv.Cf (H:=H) (T:=Ag K n)) P d).toReal) ε)
  {j:l} (pL:j<n) (c:Ac Y) (B:z X) (Z:vU B)
  (M:∀x,ul (λ h k:H=>vH
   (Az B (A2 K o m (n:=n) c (Iic R)) h x)
   (Az B (A2 K o m (n:=n) c (Iic R)) k x)))
  (r b:O) (pM:0<=r) (e:b<=R):(∫⁻ t in Ioo r b,Bf (n:=n) o m (Q.wb j) A B j c t)<=Bf (n:=n) o m (Q.wb (j+1)) A B (j+1) c b+
    zq ε*zq (b-r):=by
 have D:=Rl (g:=g) o m YO hi hn hK A L a J Q N pL c B Z M;have I:=MR o m hn hK (Q.wb j) j c
 have C:∀ᵐ t ∂volume.restrict (Ioo r b),Bf (n:=n) o m (Q.wb j) A B j c t<=(∫⁻ x in B,∑' σ:Ag K n,Ax o (Q.wb (j+1)) σ j
    {v|Al o m K n c v=t} x ∂A)+zq ε:=by
  filter_upwards [bs D,bs I,ae_restrict_mem bq] with t G i F
  have f:=G (pM.trans_lt F.1) (F.2.le.trans e);simpa only[Bf,i]using f
 have S:∀x t,t∈((Q.wb (j+1)).T.1 x).wa.faces->
   zA O (t:z (yY Y))⊆(Q.wb (j+1)).P.1 x->t.card<=j+1+1:=by
  intro x t G U;apply(Q.wc x).C3 _ (by omega) G U
  rintro _ ⟨s,p,rfl⟩;obtain⟨pZ,q,V,W,-⟩:=hK s p;exact qM.trans ((qe V).trans_eq W)
 have E:=RX o m (Q.wb (j+1)) A B c hn
  (j+1) (by omega) S r b
 simp only[tB]at E
 calc
  _<=∫⁻ t in Ioo r b,(∫⁻ x in B,∑' σ:Ag K n,Ax o (Q.wb (j+1)) σ j
      {v|Al o m K n c v=t} x ∂A)+zq ε:=lintegral_mono_ae C
  _=(∫⁻ t in Ioo r b,∫⁻ x in B,∑' σ:Ag K n,Ax o (Q.wb (j+1)) σ j
      {v|Al o m K n c v=t} x ∂A)+
    zq ε*zq (b-r):=by
   rw[lintegral_add_right _ q9,nh,Measure.restrict_apply_univ,Real.volume_Ioo]
  _<=_:=vR E bA
include hi hn hK YO in
lemma Rs(g:Ba.BC)(A:ub X)[up A](F:∀h:H,uj (λ x:X=>h•x) A A){R I:O}(J:0<R)(E:0<=I)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Av o m K n) R n)(S:Q.DC (Av o m K n) R (λ d P=>(Ct o A (Bv.Cf (H:=H) (T:=Ag K n)) P d).toReal) I)(c:Ac Y)(pM:c.coeff.support.card<=n+1)(B:z X)(i:vU B)(L:∀x,ul (λ h k:H=>vH (Az B (A2 K o m (n:=n) c (Iic R)) h x) (Az B (A2 K o m (n:=n) c (Iic R)) k x)))(r:O)(p:0<=r)(e:r<=R)(D:l)(pL:2<=D)(N:∀v,zx (o.neighborSet v)<=D):Bp n (R-r)*(Bf (n:=n) o m (Q.wb 0) A B 0 c r).toReal<=Dg D n R*(A B).toReal+I*B5 n (R-r):=by
 have U j (pZ:j<=n) x t (pW:t∈((Q.wb j).T.1 x).wa.faces)
   (YV:zA O (t:z (yY Y))⊆(Q.wb j).P.1 x):t.card<=j+1:=by
  apply(Q.wc x).C3 _ pZ pW YV;rintro _ ⟨s,q,rfl⟩;obtain⟨τ,_,W,Z,_⟩:=hK s q;exact qM.trans ((qe W).trans_eq Z)
 let M:l->O->ℝ≥0∞:=λ j=>
  Bf (n:=n) o m (Q.wb (min j n)) A B (min j n) c
 have G j:ju (M j):=Ng o m _ _ _ _ _
 have a j t:M j t<∞:=by
  apply jV (G j (bz t 0))
  exact Ga o m hn hK _ A B _ (U _ (fN _ _)) c
   (max t 0) (nA _ _)
 have f j (pZ:j<n) b (hb:b∈Icc r R):
   (∫⁻ t in Ioo r b,M j t)<=M (j+1) b+zq I*zq (b-r):=by
  simpa only[M,bO pZ.le,bO (Nat.succ_le_iff.mpr pZ)]using
   Rm (g:=g) o m YO hi hn hK A F J E Q S pZ c B i L r b p hb.2
 have pW:=R4 M n r R I e E G a f;have V:=Nh o m hn hK (Q.wb n) A B c pM R J.le D pL N;have C:=j9 (by finiteness) V
 have u:(Bf (n:=n) o m (Q.wb n) A B n c R).toReal<=
   Dg D n R*(A B).toReal:=by
  simpa[Dg,tI,lR,bl]using C
 simp only[M,min_self,zero_min]at pW;nlinarith
include hi hn hK YO in
lemma Ru(g:Ba.BC)(μ:ub X)[up μ]
  (N:∀h:H,uj (λ x:X=>h•x) μ μ)
  {R ε:O} (u:0<R) (M:0<=ε)
  (Q:Ae.AF (H:=H) (X:=X)
   (yV K)
   (Av o m K n) R n)
  (e:Q.DC (Av o m K n) R
   (λ d P=>(Ct o μ (Bv.Cf (H:=H) (T:=Ag K n)) P d).toReal) ε)
  (c:Ac Y) (y:c.coeff.support.card<=n+1) (A:z X) (p:vU A)
  (a:∀x,ul (λ h k:H=>vH
   (Az A (A2 K o m (n:=n) c (Iic R)) h x)
   (Az A (A2 K o m (n:=n) c (Iic R)) k x)))
  (r:O) (L:0<=r) (pM:r<=R)
  (D:l) (q:2<=D) (b:∀v,zx (o.neighborSet v)<=D)
  (E:Dg D n R<Bp n (R-r)):(Bf (n:=n) o m (Q.wb 0) μ A 0 c r).toReal<=
   B5 n (R-r)/(Bp n (R-r)-Dg D n R)*ε:=by
 let f:=Df (n:=n) o m (Q.wb 0) 0 c r;let S:z X:={x|f x≠0}
 have V:vU S:=(Jf o m hn hK (Q.wb 0) 0 c r L).isClopen_fiber 0 |>.compl
 let B:=A∩S;have U:vU B:=p.inter V
 have G (h:H) (x:X):Az B (A2 K o m (n:=n) c (Iic R)) h x⊆
   Az A (A2 K o m (n:=n) c (Iic R)) h x:=by
  unfold Az
  split_ifs with I pW
  ·exact uw
  ·exact uy (pW I.1)
  ·exact empty_subset _
  ·exact uw
 have F x:ul (λ h k:H=>vH
   (Az B (A2 K o m (n:=n) c (Iic R)) h x)
   (Az B (A2 K o m (n:=n) c (Iic R)) k x)):=λ h k hk=>(a x hk).mono (G h x) (G k x)
 have pZ:Bf (n:=n) o m (Q.wb 0) μ B 0 c r=
   Bf (n:=n) o m (Q.wb 0) μ A 0 c r:=by
  have W:=setLIntegral_eq_of_support_subset (μ:=μ.restrict A) (s:=S) (f:=f)
   (show l3 f⊆S from uw)
  rw[Measure.restrict_restrict V.isClosed.measurableSet,inter_comm]at W;exact W
 have J:μ B<=Bf (n:=n) o m (Q.wb 0) μ B 0 c r:=by
  calc
   _=∫⁻ _x in B,(1:ℝ≥0∞) ∂μ:=by simp
   _<=_:=setLIntegral_mono' U.isClosed.measurableSet λ x hx=>
    Tz o m hK (Q.wb 0) c r x hx.2
 have i x t (ht:t∈((Q.wb 0).T.1 x).wa.faces)
   (YV:zA O (t:z (yY Y))⊆(Q.wb 0).P.1 x):t.card<=0+1:=by
  apply(Q.wc x).C3 _ (x8 n) ht YV;rintro _ ⟨s,hs,rfl⟩;obtain⟨τ,_,j,pL,_⟩:=hK s hs;exact qM.trans ((qe j).trans_eq pL)
 have hf:=Ga o m hn hK (Q.wb 0) μ B 0 i c r L;have C:=j9 hf.ne J
 have Z:=Rs (g:=g) o m YO hi hn hK μ N u M Q e c y
  B U F r L pM D q b
 rw[pZ]at C Z
 exact MK _ _ _ _ _ _ E
  (by unfold Dg;positivity) C Z
end
variable{H Y X:Type}[zi H][zL H Y][zR Y][zV Y][zV H][zZ H Y][zJ X][ut X][zf X][qV X][zL H X][zp H X][zZ H X][zO X][uc X]{K:zG Y}{n:l}[Yq:Fact (∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)]
local instance:zL H (Ag K n):=BK K n Yq.out
local instance:zV (Ag K n):=inferInstanceAs (zV {s:w Y // s∈K.faces/\s.card=n+1})
local instance (σ:Ag K n):vE (zY H σ):=Dm K n Yq.out σ
variable[vE (z1 H (Ag K n))](o:zK Y)[o.LocallyFinite](m:o.Connected)(YO:∀(h:H) u v,o.Adj (h•u) (h•v)↔o.Adj u v)(hi:∀h:H,@q7 Y Y (Am o m).toPseudoEMetricSpace (Am o m).toPseudoEMetricSpace (λ y=>h•y))(hn:0<n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
include hi hn hK YO in
lemma Rr(g:Ba.BC)(I:ub X)[up I]
  (F:∀h:H,uj (λ x:X=>h•x) I I)
  {R:O} (J:0<R) (c:Ac Y) (f:c.coeff.support.card<=n+1)
  (r:O) (L:0<=r) (G:r<=R)
  (D:l) (e:2<=D) (N:∀v,zx (o.neighborSet v)<=D)
  (B:Dg D n R<Bp n (R-r)):∃C:O,0<=C/\∀(ε:O),0<=ε->
   ∀Q:Ae.AF (H:=H) (X:=X)
    (yV K)
    (Av o m K n) R n,Q.DC (Av o m K n) R
    (λ d P=>(Ct o I (Bv.Cf (H:=H) (T:=Ag K n)) P d).toReal) ε->
   (Bf (n:=n) o m (Q.wb 0) I univ 0 c r).toReal<=C*ε:=by
 obtain⟨pM,A,U,M,a⟩:=PQ (H:=H) (X:=X) o m hn hK c J.le;let C:=B5 n (R-r)/(Bp n (R-r)-Dg D n R)
 have b:0<=C:=by
  apply b5 _ (bB.mpr B).le;apply v5;intro i _;exact b5 (pow_nonneg (vL.mpr G) _) (xt _)
 refine⟨pM*C,xG (xt _) b,?_⟩;intro ε E Q S
 have V x t (q:t∈((Q.wb 0).T.1 x).wa.faces)
   (YV:zA O (t:z (yY Y))⊆(Q.wb 0).P.1 x):t.card<=0+1:=by
  apply(Q.wc x).C3 _ (x8 n) q YV;rintro _ ⟨s,k,rfl⟩;obtain⟨pW,_,W,Z,_⟩:=hK s k;exact qM.trans ((qe W).trans_eq Z)
 have pL:(⋃ i,(A i:z X))=univ:=Set.eq_univ_iff_forall.mpr λ x=>U (jY x)
 have j:Bf (n:=n) o m (Q.wb 0) I univ 0 c r=
   ∑i:vB pM,Bf (n:=n) o m (Q.wb 0) I (A i:z X) 0 c r:=by
  unfold Bf;rw[←pL,lintegral_iUnion (λ i=>(A i).isClosed.measurableSet) M,u7]
 rw[j,tR (λ i _=>(Ga o m hn hK (Q.wb 0) I
  (A i:z X) 0 V c r L).ne)]
 calc
  _<=∑_i:vB pM,C*ε:=qQ λ i _=>
   Ru (g:=g) o m YO hi hn hK I F J E Q S c f
    (A i:z X) (A i).isClopen (a i) r L G D e N B
  _=(pM*C)*ε:=by simp[zd]
end
section
open scoped Ab.Aa
variable{H Y X:Type}[zi H][zL H Y][zZ H Y][zV H][zV Y][zR Y][zJ X][zf X][zL H X][zO X](o:zK Y)[o.LocallyFinite](m:o.Connected)[mY:zt Y](hm:mY=Am o m){n:l}(hn:0<n)(K:zG Y)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(Yq:∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)(hi:∀h:H,q7 (λ y:Y=>h•y))
include hm hn hK Yq hi in
lemma Ro(g:Ba.BC)(F:w (w Y))(E:∀s∈F,s∈K.faces)(B:∀s∈K.faces,∃h:H,∃Z∈F,s=Z.map (zM h).toEmbedding)(U:ub X)(reps:w (Ag K n)){R ε:O}(J:0<R)(C:0<ε):∃Q:Ae.AF (H:=H) (X:=X) (yV K) (Av o m K n) R n,Q.DC (Av o m K n) R (λ j P=>(Ct o U reps P j).toReal) ε:=by
 apply Ae.P1
  (Av o m K n) R (TJ K Yq)
  (λ _=>rfl) (λ _=>rfl)
 ·intro Q
  obtain⟨A,D,G⟩:=QK (g:=g) o m hm hn K hK Yq hi F E B
   Q.T Q.P Q.equivariant Q.markedEquivariant J
  exact⟨⟨A,D,G⟩⟩
 ·exact λ _ _=>ENNReal.toReal_nonneg
 ·exact C
end
open scoped Ab.Aa
variable{H Y X:Type}[zi H][zL H Y][zR Y][zV Y][zV H][zZ H Y][zJ X][ut X][zf X][qV X][zL H X][zp H X][zZ H X][zO X][uc X]{K:zG Y}{n:l}[Yq:Fact (∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)]
local instance:zL H (Ag K n):=BK K n Yq.out
local instance:zV (Ag K n):=inferInstanceAs (zV {s:w Y // s∈K.faces/\s.card=n+1})
local instance (σ:Ag K n):vE (zY H σ):=Dm K n Yq.out σ
variable[vE (z1 H (Ag K n))](o:zK Y)[o.LocallyFinite](m:o.Connected)(YO:∀(h:H) u v,o.Adj (h•u) (h•v)↔o.Adj u v)(hi:∀h:H,@q7 Y Y (Am o m).toPseudoEMetricSpace (Am o m).toPseudoEMetricSpace (λ y=>h•y))(hn:0<n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
local instance:zO (yY Y):=uh (yY Y)
local instance:uc (yY Y):=⟨rfl⟩
include hi hn hK YO in
lemma Rq(g:Ba.BC)(A:ub X)[up A]
  (N:∀h:H,uj (λ x:X=>h•x) A A)
  (D:l) (R:2<=D) (U:∀v,zx (o.neighborSet v)<=D)
  (f:EG D<=n) (σ:Ag K n):∃C:O,0<=C/\∀(ε:O),0<=ε->
   ∀Q:Ae.AF (H:=H) (X:=X)
    (yV K)
    (Av o m K n) (4*(D:O)^2) n,Q.DC (Av o m K n) (4*(D:O)^2)
    (λ d P=>(Ct o A (Bv.Cf (H:=H) (T:=Ag K n)) P d).toReal) ε->
   (∫⁻ x,ug ((Q.wb 0).P.1 x∩
    zA O (Aj σ.1:z (yY Y))) ∂A).toReal<=C*ε:=by
 have j:0<(D:O):=by exact_mod_cast (show 0<D by omega)
 have G:0<4*(D:O)^2:=by positivity
 have B:0<2*(D:O)^2:=by positivity
 have i:2*(D:O)^2<=4*(D:O)^2:=by nlinarith[sq_nonneg (D:O)]
 obtain⟨T,k,W⟩:=PX o m hn σ B
 have E:∀c∈T,c.coeff.support.card<=n+1:=λ c E=>
  (qe (k c E)).trans_eq σ.2.2
 have q:∀c:T,∃C:O,0<=C/\∀(ε:O),0<=ε->
   ∀Q:Ae.AF (H:=H) (X:=X)
    (yV K)
    (Av o m K n) (4*(D:O)^2) n,Q.DC (Av o m K n) (4*(D:O)^2)
    (λ d P=>(Ct o A (Bv.Cf (H:=H) (T:=Ag K n)) P d).toReal) ε->
   (Bf (n:=n) o m (Q.wb 0) A univ 0 c.1 (2*(D:O)^2)).toReal<=C*ε:=λ c=>Rr (g:=g) o m YO hi hn hK A N G c.1
   (E c.1 c.2) _ B.le i D R U (Ni D n R f)
 choose C I ZC using q
 refine⟨∑c:T,C c,v5 (λ c _=>I c),?_⟩;intro ε M Q V
 have Z x t (r:t∈((Q.wb 0).T.1 x).wa.faces)
   (YV:zA O (t:z (yY Y))⊆(Q.wb 0).P.1 x):t.card<=0+1:=by
  apply(Q.wc x).C3 _ (x8 n) r YV;rintro _ ⟨s,L,rfl⟩;obtain⟨pW,_,b,e,_⟩:=hK s L;exact qM.trans ((qe b).trans_eq e)
 have S c:Bf (n:=n) o m (Q.wb 0) A univ 0 c (2*(D:O)^2)<⊤:=Ga o m hn hK (Q.wb 0) A univ 0 Z c _ B.le
 have pM x:ug ((Q.wb 0).P.1 x∩zA O (Aj σ.1:z (yY Y)))<=
   ∑c:T,Df (n:=n) o m (Q.wb 0) 0 c.1 (2*(D:O)^2) x:=by
  have a:(Q.wb 0).P.1 x∩zA O (Aj σ.1:z (yY Y))⊆
    ⋃ c:T,(Q.wb 0).P.1 x∩{v|Al o m K n c.1 v<=2*(D:O)^2}:=by
   rintro v ⟨p,L⟩;obtain⟨c,E,J⟩:=W v L;exact z0.mpr ⟨⟨c,E⟩,p,J⟩
  exact(uS a).trans ((measure_iUnion_fintype_le _ _).trans
   (qQ λ c _=>XE o m hK Q x c.1 _))
 have F:(∫⁻ x,ug ((Q.wb 0).P.1 x∩zA O (Aj σ.1:z (yY Y))) ∂A)<=
   ∑c:T,Bf (n:=n) o m (Q.wb 0) A univ 0 c.1 (2*(D:O)^2):=by
  apply(uT pM).trans_eq
  rw[bL _ (λ c _=>(Jf o m hn hK
   (Q.wb 0) 0 c.1 _ B.le).continuous.measurable)]
  apply zX rfl;intro c _;simp only[Bf,Measure.restrict_univ,Df]
 calc
  _<=(∑c:T,Bf (n:=n) o m (Q.wb 0) A univ 0 c.1 (2*(D:O)^2)).toReal:=
   j9 (by simp[jK (S _)]) F
  _=∑c:T,(Bf (n:=n) o m (Q.wb 0) A univ 0 c.1 (2*(D:O)^2)).toReal:=tR (λ c _=>(S c.1).ne)
  _<=∑c:T,C c*ε:=qQ λ c _=>ZC c ε M Q V
  _=(∑c:T,C c)*ε:=(xp ..).symm
include hi hn hK YO in
lemma Rp(g:Ba.BC)(I:ub X)[up I](M:∀h:H,uj (λ x:X=>h•x) I I)(D:l)(V:2<=D)(N:∀v,zx (o.neighborSet v)<=D)(S:EG D<=n)(F:w (w Y))(Z:∀s∈F,s∈K.faces)(G:∀s∈K.faces,∃h:H,∃r∈F,s=r.map (zM h).toEmbedding):∃C:Ag K n->O,(∀σ,0<=C σ)/\∀ε:O,0<ε->∃Q:Ae.AF (H:=H) (X:=X) (yV K) (Av o m K n) (4*(D:O)^2) n,∀σ:Ag K n,(∫x,(ug ((Q.wb 0).P.1 x∩zA O (Aj σ.1:z (yY Y)))).toReal ∂I)<=C σ*ε:=by
 have U:=Rq (g:=g) o m YO hi hn hK I M D V N S
 choose C i ZC using U
 refine⟨C,i,?_⟩;intro ε J;let:=Am o m;have W:0<(D:O):=by exact_mod_cast (show 0<D by omega)
 have L:0<4*(D:O)^2:=by positivity
 obtain⟨Q,a⟩:=Ro (g:=g) o m rfl hn K hK Yq.out hi
  F Z G I (Bv.Cf (H:=H) (T:=Ag K n)) L J
 refine⟨Q,?_⟩;intro σ
 have E:vG (λ x=>ug ((Q.wb 0).P.1 x∩zA O (Aj σ.1:z (yY Y)))):=(((Q.wb 0).P.EY (Aj σ.1) ⟨_,σ.2.1,rfl⟩
   _ uw).comp (λ A=>ug A)).continuous.measurable
 have c:∀s∈K.faces,s.card<=n+1:=by
  intro s d;obtain⟨r,_,R,b,_⟩:=hK s d;exact(qe R).trans_eq b
 have B x:ug ((Q.wb 0).P.1 x∩zA O (Aj σ.1:z (yY Y)))<⊤:=Measure.count_apply_lt_top.mpr (IT Q c σ x)
 rw[integral_toReal E.aemeasurable (lY B)];exact ZC σ ε J.le Q a
end Aa.Ai
end Ad.Ab
section
open Ad Ad.Ab Ad.Ab.Aa Ad.Ab.Aa.Ai
open scoped Pointwise Ab.Aa
namespace IZ
variable{Y:Type}[zQ Y](G:zK Y)[G.LocallyFinite](hG:G.Connected)(K:zG Y)(n:l)
def dual(p q:yY Y):=jg {r | ∃f:Y->O,(∀u v,dist (f u) (f v)<=G.dist u v)/\(p.sum λ y a=>a*f y)-(q.sum λ y a=>a*f y)=r}/zg n
lemma wu{p q:yY Y}(B:p∈(yV K).space)(C:q∈(yV K).space):dual G n p q=Av G hG K n p q:=by
 rw[Av,u4 B,u4 C]
 letI:=Am G hG
 unfold dual Ac.Aw Ac.Bi;congr 2;ext r;simp only[mem_setOf_eq,lipschitzWith_iff_dist_le_mul,NNReal.coe_one,qo,Ac.AS,Ac.AC,Bm]
 rfl
set_option maxHeartbeats 3000000 in
lemma Rt(g:Ba.BC):FT.MF:=by
 intro H X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ L G _ B E D n r Z M T K N he;have YY:K=Bc (H:=H) T:=by ext s;change s∈K.faces↔_;rw[he];dsimp[Bc];congr!
 subst K;let K:=Bc (H:=H) T
 letI:zQ (yY Y):=uU uV
 letI:Fact (∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces):=⟨Eo T⟩
 let act:zL H (Ag K n):=BK K n (Eo T)
 letI:vE (z1 H (Ag K n)):=by
  convert Kz (H:=H) T n (λ t ht=>(N t ht).1) using 1;congr 3;dsimp only[act];congr 1;exact jx _ _
 have u:=HI T n G E N;have hn:0<n:=b0 (by positivity) M
 obtain⟨C,pM,e⟩:=Rp (g:=g) (H:=H) (X:=X) (K:=K) (n:=n) G B E (RF G B E) hn u μ L D r Z M (HK T) (λ _ I=>Rz T I) (λ _ I=>Ry T I);refine⟨C,pM,?_⟩;intro ε J;obtain⟨Q,pW⟩:=e ε J
 letI:zO (yY Y):=uh _
 have hh:=(FT.LB (count:=λ P=>∀σ:Ag K n,(∫x,(ug (P x∩zA O (Aj σ.1:z (yY Y)))).toReal ∂μ)<=C σ*ε)).mpr ⟨Q,pW⟩;rcases hh with⟨A,P,pL,I,S,hl,F,y,ht,j⟩;refine⟨A,P,?_,I,S,hl,F,y,ht,?_⟩
 ·intro s;convert pL s using 1 <;> congr!
 intro i hi x;obtain⟨a,b,c,d⟩:=j i hi x;refine⟨a,b,c,?_⟩;intro U R pZ p V q W
 have sp {v} (hv:v∈U):v∈(yV K).space:=by
  obtain⟨t,f,k,_⟩:=S _ x v (R hv).1;exact(I _ x).1▸(A _ x).convexHull_subset_space f k
 apply(wu G B K n (sp V) (sp W)).trans_le;apply d U _ R p V q W;convert pZ using 1 <;> congr!
end IZ
end
section
namespace FT
lemma Rn(g:Ba.BC):MH:=by
 intro H Y X _ _ _ _ _ _ _ _ _
 letI:zO X:=uh X
 letI:uc X:=⟨rfl⟩
 intro Z B;exact IZ.Rt g H X Y Z.toMeasure B
end FT
end
section
open Geometry
namespace BN
def MJ:Prop:=∀(V:Type)[zH V][zT O V],let c (s:w V):=zA O ↑s;let C:=SimplicialComplex O V;let J s (A:w _):=(A.image (c s∩·)).filter λ q↦q.Nonempty/\q≠c s;∃Φ:_->_->C,∀L:C,∀A:_->w (z V),(∀s∈L.faces,∀p∈A s,∃R:V→ₗ[O]O,∃r,p={x|R x<=r})->(∀s∈L.faces,∀t⊆s,t.Nonempty->J t (A s)=J t (A t))->∃M:C,M.space=L.space/\∀s∈L.faces,let N:=Φ s (A s);N.faces.Finite/\N.space=c s/\{u∈M.faces|↑u⊆c s}=N.faces/\(∀u∈M.faces,c u∩c s=zA O (↑u∩c s))/\(∀u∈N.faces,∀(R:V→ₗ[O]O) r,{x|R x<=r}∈A s->c u⊆{x|R x<=r}\/c u⊆{x|r<=R x})/\∀e:V≃L[O]V,(Φ (s.image e) ((A s).image (e ''·))).faces=(·.image e)''N.faces
lemma UT(g:MJ):Ba.BC:=by
 intro V _ _ C c E act;obtain⟨F,S⟩:=g V;refine⟨F,?_⟩;intro K A R d;obtain⟨M,T,h⟩:=S K A R d;let U:={u | ∃s∈K.faces,u∈(F s (A s)).faces}
 have sub:U⊆M.faces:=by
  rintro u ⟨s,E,B⟩;have eqn:=(h s E).2.2.1;rw[←eqn]at B;exact B.1
 let N:C:={
        faces:=U
        isRelLowerSet_faces:=by
         rintro u ⟨s,E,B⟩;exact⟨(F s (A s)).nonempty_of_mem_faces B,λ _ Yr Yp=>⟨s,E,(F s (A s)).down_closed B Yr Yp⟩⟩
        indep:=λ h=>M.indep (sub h)
        inter_subset_convexHull:=λ h k=>M.inter_subset_convexHull (sub h) (sub k)}
 refine⟨N,rfl,?_,?_⟩
 ·ext x;constructor
  ·intro D;obtain⟨t,b,D⟩:=SimplicialComplex.mem_space_iff.mp D;exact T▸M.convexHull_subset_space (sub b) D
  ·intro D;obtain⟨s,J,D⟩:=SimplicialComplex.mem_space_iff.mp D;have Y:=(h s J).2.1;have P:x∈(F s (A s)).space:=Y.symm▸D;obtain⟨u,B,D⟩:=SimplicialComplex.mem_space_iff.mp P;exact N.convexHull_subset_space (show u∈U from⟨s,J,B⟩) D
 ·intro s E;obtain⟨X,Q,L,Z,G,a⟩:=h s E;refine⟨X,Q,?_,λ u B=>Z u (sub B),G,?_⟩
  ·ext u;constructor
   ·intro B;exact L▸(show u∈{t∈M.faces|(t:z V)⊆c s} from⟨sub B.1,B.2⟩)
   ·intro B;exact⟨⟨s,E,B⟩,(show u∈{t∈M.faces|(t:z V)⊆c s} from L.symm▸B).2⟩
  ·intro e
   have W (t:w V):t.map e.toEquiv.toEmbedding=t.image e:=by
    ext u;simp only[q1,zS];rfl
   simpa only[W]using a e
end BN
open Finsupp Geometry TopologicalSpace
open scoped Pointwise
namespace BN
abbrev Ha:=OMA.Eh.H2
end BN
open Finsupp
namespace BN
lemma K8{V:Type}[zO V][kd V](u:z V):(u.ncard:O)=(ug u).toReal:=by
 by_cases h:u.Finite
 ·rw[Measure.count_apply_finite u h,←tH u h];simp
 ·rw[Set.Infinite.ncard h,Measure.count_apply_infinite h];simp
lemma KS{Y:Type}(G:zK Y)(p q:yY Y):{r | ∃f:Y->O,(∀u v,f u-f v<=G.dist u v)/\linearCombination O f (p-q)=r}={r | ∃f:Y->O,(∀u v,dist (f u) (f v)<=G.dist u v)/\(p.sum λ y a=>a*f y)-(q.sum λ y a=>a*f y)=r}:=by
 ext r;simp only[mem_setOf_eq,qp,linearCombination_apply,zl,vh,bD];constructor
 ·rintro⟨f,h,k⟩;refine⟨f,λ u v=>⟨?_,h u v⟩,k⟩;have B:=h v u;rw[G.dist_comm (u:=v) (v:=u)]at B;linarith
 ·rintro⟨f,h,k⟩;exact⟨f,λ u v=>(h u v).2,k⟩
end BN
open Geometry
namespace BN
variable{V:Type}[z4 V][ud O V]
lemma Ws(L:SimplicialComplex O V)(P Q:z V)(K:ux O Q)(cov:∀x∈P,∃s∈L.faces,x∈zA O (s:z V)/\zA O (s:z V)⊆P)(M:∀s∈L.faces,zA O (s:z V)∩Q=zA O ((s:z V)∩Q)):P∩Q=⋃ s∈{s∈{s∈L.faces|zA O (s:z V)⊆P} | (s:z V)⊆Q},zA O (s:z V):=by
 ext x;constructor
 ·rintro⟨D,E⟩;obtain⟨s,B,F,J⟩:=cov x D;let u:=s.filter (·∈Q);have eu:(u:z V)=(s:z V)∩Q:=Set.ext λ _=>zU;have G:x∈zA O (u:z V):=by rw[eu,←M s B];exact⟨F,E⟩
  have C:u.Nonempty:=by
   by_contra! C;simp[C]at G
  have su:u⊆s:=xT _ _;exact mem_iUnion₂.mpr ⟨u,⟨⟨L.down_closed B su C,(zn su).trans J⟩,λ _ Z=>(zU.mp Z).2⟩,G⟩
 ·intro F;obtain⟨s,⟨⟨_,D⟩,E⟩,B⟩:=mem_iUnion₂.mp F;exact⟨D B,qL E K B⟩
end BN
open Geometry Finsupp Ad Ad.Ab Ad.Ab.Aa
open scoped Pointwise Ab.Aa
namespace BN
set_option maxHeartbeats 800000 in
lemma Ug:Ha:=by
 intro H Y X _ _ _ _ _ _ _ _ _
 letI:=uh X
 intro μ pL G _ hG he D n hD hd hn T ht g V S c a K hk;let B:=Bc (H:=H) T
 have e:K=SimplicialComplex.onFinsupp (𝕜:=O) B:=by
  ext s;change s∈K.faces↔_;rw[hk,H7];dsimp[B,Bc];congr!
 subst K;have N:∀y,zx (G.neighborSet y)<=D:=by simpa only[jE]using hd
 obtain⟨C,hC,h⟩:=FT.Rn (UT g) H Y X μ pL G hG he D n hD N hn T B ht (by dsimp[B,Bc];congr!)
 let f:=λ s:w Y=>s.image (single · (1:O));let I:={s:w Y // s∈B.faces/\s.card=n+1};let j:I->w V:=λ s=>f s.1;have inj:zN j:=λ s t h=>z3 (Finset.image_injective (k4 (jt:(1:O)≠0)) h);refine⟨λ u=>if h:∃i,j i=u then C h.choose else 0,?_⟩;intro A k;obtain⟨Z,P,h0,hs,hm,hl,hA,hP,hN,Zf⟩:=h A k;refine⟨Z,P,?_,hm,?_,?_,hN,?_⟩
 ·intro u hu J;obtain⟨s,L,rfl⟩:=hu
  have ic:s.card=n+1:=by
   convert J using 1;exact(qZ _ (k4 (jt:(1:O)≠0))).symm
  let b:I:=⟨s,L,ic⟩;have pW:∃i,j i=j b:=⟨b,rfl⟩;change _<=(if h:∃i,j i=j b then C h.choose else 0)*A;rw[u4 pW,inj pW.choose_spec];have Q:=h0 b
  convert Q using 1;apply integral_congr_ae;filter_upwards with x
  letI:=uh (yY Y)
  letI:uc (yY Y):=⟨rfl⟩
  convert K8 (V:=yY Y) (P 0 x∩c (j b)) using 1 <;> congr!
 ·intro i t r;obtain⟨h1,h2⟩:=hl i t r;apply h1.prodMk;convert h2.comp (λ U:z (w V)=>⋃ s∈U,c s) using 1;funext x;dsimp only[qF];exact Ws _ _ _ (zc O _) (hm i x) ((hs i x).2.2 t r).1
 ·intro i h x
  have act (v:V):a h v=(qH (R:=O) (zM h:Y ≃ Y)) v:=by
   ext pZ;exact k5 (f:=zM h) v pZ
  constructor
  ·rintro _ ⟨s,L,rfl⟩;convert hA i h x s L using 1;ext y;simp only[zS,q1,act];rfl
  ·rintro _ ⟨v,hv,rfl⟩;rw[act];exact hP i h x v hv
 ·intro i hi x;obtain⟨Yr,F,J,d⟩:=Zf i hi x;refine⟨(hs i x).1,Yr.2.2,F,J,?_⟩;intro U hU M p hp q hq;let pM:=(linearCombination O (λ y:Y=>lp.single 2 y (1:O)))
  letI:=k1 pM inferInstance
  have E:vV U:=(show Topology.IsInducing pM from⟨rfl⟩).isPreconnected_image.mp M;have Q:=d U hU (by convert E using 1 <;> congr!) p hp q hq
  rw[KS];have W:0<zg n:=tS.mpr (by exact_mod_cast (show 0<n by nlinarith[x8 D]))
  have bound:=(fO W).mp Q
  convert bound using 1 <;> first|ring|congr!
end BN
lemma VL:OMA.Eh.H2:=BN.Ug
end
section
open Geometry
namespace BN
set_option maxHeartbeats 1000000 in
lemma RB{E:Type}[z4 E][ud O E]{F T:w E}
  (L:zk O ((↑):F->E)) (B:T⊆F)
  (W:E->O) (R:∀x∈F,0<W x) (K:∑x∈F,W x=1)
  (P:(∑x∈F,W x•x)∈zA O (T:z E)):F⊆T:=by
 obtain⟨a,_,D,C⟩:=rT.mp P;let U:E->O:=λ x=>if x∈T then a x else 0
 have Q:∑x∈F,U x=1:=by
  calc
   _=∑x∈T,U x:=(xd B (λ x _ Z=>by simp[U,Z])).symm
   _=∑x∈T,a x:=zX rfl (λ x Z=>by simp[U,Z])
   _=1:=D
 have N:∑x∈F,U x•x=∑x∈F,W x•x:=by
  calc
   _=∑x∈T,U x•x:=
    (xd B (λ x _ Z=>by simp[U,Z])).symm
   _=∑x∈T,a x•x:=zX rfl (λ x Z=>by simp[U,Z])
   _=_:=C
 have M:=L.eq_of_sum_eq_sum_subtype (Q.trans K.symm) N;intro x Z;by_contra G;have J:W x=0:=by simpa[U,G]using(M x Z).symm
 exact(x0 (R x Z)) J
lemma wd{V:Type}[z4 V][ud O V](L K:SimplicialComplex O V)(R:L.space=K.space)(W:∀t∈K.faces,∀s∈L.faces,zA O (s:z V)∩zA O (t:z V)=zA O ((s:z V)∩zA O (t:z V)))(s:w V)(E:s∈L.faces):∃t∈K.faces,zA O (s:z V)⊆zA O (t:z V):=by
 let H:=λ _:V=>(s.card:O)⁻¹;have G:(0:O) < s.card:=by exact_mod_cast (L.nonempty_of_mem_faces E).card_pos
 have N (x:V):0<H x:=bC.mpr G;have F:∑x∈s,H x=1:=by simp only[H,x6,uH];exact kq (x0 G)
 have J:(∑x∈s,H x•x)∈zA O (s:z V):=(zc O (s:z V)).sum_mem (λ x _=>(N x).le) F (λ _ Z=>zW O _ Z);have D:(∑x∈s,H x•x)∈L.space:=L.convexHull_subset_space E J;rw[R]at D;obtain⟨t,M,U⟩:=SimplicialComplex.mem_space_iff.mp D;let P:z V:=zA O (t:z V)
 have T:(∑x∈s,H x•x)∈zA O ((s.filter (·∈P):w V):z V):=by
  have C:(∑x∈s,H x•x)∈zA O (s:z V)∩zA O (t:z V):=⟨J,U⟩;have B:=(W t M s E).le C
  have S:((s.filter (·∈P):w V):z V)=(s:z V)∩P:=by
   apply Set.ext;intro y;change y∈s.filter (·∈P)↔y∈s/\y∈P;exact zU
  rw[S];exact B
 have Q:s⊆s.filter (·∈P):=RB (L.indep E) (s.filter_subset (·∈P)) H (λ x _=>N x) F T;refine⟨t,M,qL ?_ (zc O _)⟩;intro x Z;have X:x∈s.filter (·∈P):=Q (show x∈s from Z);have Y:x∈s/\x∈P:=zU.mp X;exact Y.2
end BN
end
section
open Finsupp Geometry TopologicalSpace
open scoped Pointwise
namespace BN
abbrev Hb:=OMA.Eh.H3
end BN
end
lemma Po{c:Prop}{h:kn c}(B:¬c){Z:Sort*}{t:c->Z}{e:¬c->Z}:(dite c t e)=e B:=dif_neg B
lemma _root_.Measurable.GC{Z U:Type*}{X:U->Type*}[MeasurableSpace Z][∀a,MeasurableSpace (X a)]{f:Z->∀a,X a}(B:∀a,Measurable λ c=>f c a):Measurable f:=measurable_pi_lambda f B
namespace Ad
namespace Ab
namespace AD
variable{R M N:Type*}[jS R][z4 M][ud R M][z4 N][ud R N]
lemma OG(Z:M→ₗ[R] R)(x:zI R M):wn Z (wn Z x)=0:=CliffordAlgebra.contractLeft_contractLeft Z x
@[simp] lemma XS (Z:M→ₗ[R] R)(v:M):wn Z (vk R v)=fP R _ (Z v):=CliffordAlgebra.contractLeft_ι _ Z v
lemma Ok(Z:M→ₗ[R] R){v:M}(B:Z v=1)(x:zI R M):wn Z (vk R v*x)+vk R v*wn Z x=x:=by rw[Gi,B,qv,sub_add_cancel]
lemma OH(Z:M→ₗ[R] R)(n:l)(v:yW n->M):wn Z (vl R (n+1) v)=∑i:yW n,((-1:R)^i.1*Z (v i))•
    vl R n (λ j=>v (i.succAbove j)):=by
 induction n with
 | zero=>
  rw[Gh];simp[yW]
 | succ n U=>
  rw[Gh,U]
  conv_rhs=>rw[jr]
  simp only[k6,bP,qo,Fin.succAbove_zero];rw[nB];congr 1;rw[qi,←tT];apply zX rfl;intro i _;rw[jT]
  simp only[Fin.val_succ,vQ,k7,qr,tU,tV (l4 i),xW,bQ,vK,jy,fQ]
variable(Y:Type*)
@[simp] lemma M3 (y:Y)(c:yZ):wm Y (z8 y c)=c:=by simp[wm]
lemma Ny(x:Algebra Y):wo Y (wo Y x)=0:=OG _ x
end AD
namespace Aq
variable{Y A:Type*}[z4 A][ud yZ A]
instance {n:l}:ji (A9 Y n A) (λ _=>(vB n->Y)->A):=⟨A9.toFun⟩
variable[zQ Y]
lemma L1(n:l):qk yZ (zr (wp (Y:=Y) n))=⊤:=by apply j4;rw[←(basis n).span_eq];apply Submodule.span_mono;rintro _ ⟨s,rfl⟩;exact⟨_,(Co n s).symm⟩
end Aq
namespace At
open Aq
variable{Y:Type*}
@[simp] lemma Gf (n:l)(v:yX Y)(x:Ah Y n):(wr n v x:AD.Algebra Y)=vk yZ v*x:=rfl
@[simp] lemma O4 (n:l)(x:Ah Y (n+1)):(d n x:AD.Algebra Y)=AD.wo Y x:=rfl
lemma Ht(n:l)(x:Ah Y (n+2)):d n (d (n+1) x)=0:=by ext;exact AD.Ny _ _
lemma Hs(n:l)(v:yX Y)(C:AD.wm Y v=1)(x:Ah Y n)(D:AD.wo Y x=0):d n (wr n v x)=x:=by
 ext;change AD.wo Y (vk yZ v*(x:AD.Algebra Y))=_
 have B:AD.wo Y (vk yZ v*(x:AD.Algebra Y))+vk yZ v*AD.wo Y x=(x:AD.Algebra Y):=AD.Ok (AD.wm Y) C (x:AD.Algebra Y)
 simpa only[D,x7,vN]using B
variable[zQ Y]
@[simp] lemma JK {n:l}(r:Ah Y n→ₗ[yZ]Ah Y n)(v:vB n->Y):El r (wp n v)=wr n (wq n v) (r (wp n v)):=(JI r).EX v
omit [zQ Y] in
lemma Dl(n:l)(v:yW n->Y):d n (wp (n+1) v)=∑i:yW n,(-1:yZ)^i.1•wp n (λ j=>v (i.succAbove j)):=by
 apply z3
 change AD.wo Y (vl yZ (n+1)
   (λ i=>z8 (v i) 1))=_
 rw[AD.wo,AD.OH]
 simp only[AD.M3,vK,tW,k8,wp,jz]
end At
namespace BA
open Aq At
section
variable{V:Type*}[zQ V]
lemma Fb{n:l}(s:zP V n):zr (vertices s)=s.1:=Finset.range_orderEmbOfFin s.1 s.2
@[simp] lemma Px {n:l}(s:zP V (n+1))(i:yW n):(AM s i).1=s.1.erase (vertices s i):=rfl
lemma Mw{n:l}(s:zP V (n+1))(i:yW n):vertices (AM s i)=i.succAboveOrderEmb.comp (vertices s):=by
 symm
 apply Finset.orderEmbOfFin_unique' (AM s i).2;intro j;apply rE.mpr;exact⟨λ h=>Fin.succAbove_ne i j ((vertices s).injective h),DS s _⟩
lemma Jm(n:l)(s:zP V (n+1)):d n (basis (Y:=V) (n+1) s)=∑i:yW n,(-1:yZ)^i.1•basis n (AM s i):=by rw[Co,Dl];apply zX rfl;intro i _;rw[Co];congr 2;exact vJ (λ e:vB n ↪o V=>(e:vB n->V)) (Mw s i).symm
lemma Ns(n:l)(s:zP V (n+1))(t:zP V n):(basis n).repr (d n (basis (Y:=V) (n+1) s)) t=∑i:yW n,if AM s i=t then (-1:yZ)^i.1 else 0:=by
 simp only[Jm,qa,z6,xR,vf,l5,xQ,zl]
 apply zX rfl;intro i _
 split_ifs <;> simp_all
end
variable{V:Type*}[zQ V]{n:l}
lemma HN(s:zP V (n+1))(i:yW n):ua (vertices s i) (AM s i).1=s.1:=rG (DS s i)
lemma Pw(s:zP V (n+1))(i:yW n):vertices s i∉(AM s i).1:=Finset.notMem_erase _ _
lemma RO(t:zP V n){a b:zP V (n+1)×yW n}(D:AM a.1 a.2=t)(E:AM b.1 b.2=t)(B:vertices a.1 a.2=vertices b.1 b.2):a=b:=by
 have C:a.1=b.1:=by
  apply z3;rw[←HN a.1 a.2,←HN b.1 b.2,D,E,B]
 apply Prod.ext C;exact(vertices b.1).injective (by simpa only[C]using B)
def D0(F:w (zP V (n+1)))(t:zP V n):w (zP V (n+1)×yW n):=(F ×ˢ zE).filter λ p=>AM p.1 p.2=t
def Fl(F:w (zP V (n+1)))(t:zP V n):w V:=(D0 F t).image λ p=>vertices p.1 p.2
lemma K4(F:w (zP V (n+1)))(t:zP V n)(u:V):u∈Fl F t↔u∉t.1/\∃s∈F,s.1=ua u t.1:=by
 constructor
 ·intro h;obtain⟨⟨s,i⟩,B,rfl⟩:=zS.mp h;obtain⟨B,G⟩:=zU.mp B;have C:=(v7.mp B).1;refine⟨G▸Pw s i,s,C,?_⟩;rw[←HN s i,G]
 ·rintro⟨J,s,C,E⟩;have D:u∈s.1:=E▸q6 _ _;obtain⟨i,rfl⟩:=(show u∈zr (vertices s) from(Fb s).symm▸D);apply zS.mpr;refine⟨(s,i),zU.mpr ⟨v7.mpr ⟨C,qE _⟩,?_⟩,rfl⟩;apply z3;simp only[Px,E,Finset.erase_insert J]
lemma VZ(F:w (zP V (n+1)))(t:zP V n){A:Type*}[ky A](f:V->A):∑p∈D0 F t,f (vertices p.1 p.2)=∑u∈Fl F t,f u:=by
 symm
 apply vY;intro a B b C D;exact RO t (zU.mp B).2 (zU.mp C).2 D
lemma Nz(F:w (zP V (n+1)))(R:zP V (n+1)->yZ)(t:zP V n):(basis n).repr (d n (∑s∈F,R s•basis (n+1) s)) t=∑p∈D0 F t,R p.1*(-1:yZ)^p.2.1:=by
 simp only[qa,z6,xR,vf,zl,Ns,qi]
 rw[D0,l6,tX];apply zX rfl;intro s _;apply zX rfl;intro i _
 split_ifs <;> simp
end BA
namespace Aa.Dd
section
variable{E:Type*}[z4 E][ud O E]
@[simp] lemma HB (n:l)(v:vB n->(yW n->O))(x:yW n->O):CL n v x=qW (uB x v):=rfl
lemma Kr(n:l)(v:vB n->(yW n->O))(j:vB n):CL n v (v j)=0:=by rw[HB];apply Matrix.det_zero_of_row_eq (i:=0) (j:=j.succ) (l4 j).symm;simp
end
lemma Pc{n:l}(v:yW n->(yW n->O))(i:yW n):qW (uB (v i) (λ j=>v (i.succAbove j)))=(-1:O)^i.1*qW v:=by
 have h:=Matrix.detRowAlternating.neg_one_pow_smul_map_insertNth i (v i) (i.removeNth v);rw[Fin.insertNth_removeNth,Function.update_eq_self]at h
 change(-1:ℤ)^i.1•qW v=qW (uB (v i) (λ j=>v (i.succAbove j))) at h
 simpa only[fR,tY,k2,ka]using h.symm
lemma LC(k:l)(a:O):
  qn ((-1:O)^k*a)=(-1:O)^k*qn a:=by
 induction k with
 | zero=>simp
 | succ k Z=>
  rw[vQ,mul_neg_one,jy,l2,Z,jy]
lemma Pl{n:l}(v:yW n->(yW n->O))(i:yW n):(qn (qW v):yZ)*(-1:yZ)^i.1=(qn (qW (uB (v i) (λ j=>v (i.succAbove j)))):yZ):=by rw[Pc,LC];simp only[tZ,t0,kb,l7];exact uE _ _
lemma Pd{n:l}(v:vB n->(yW n->O))(i:yW n):qW (uB (Pi.single i 1) v)=
   (-1:O)^i.1*qW (λ j k=>v j (i.succAbove k)):=by
 calc
  _=∑j:yW n,(-1:O)^j.1*(if j=i then 1 else 0)*
    qW (λ a b=>v a (j.succAbove b)):=
   by
    have h:=Matrix.det_succ_row_zero (uB (Pi.single i 1) v)
    change qW (uB (Pi.single i 1) v)=∑j:yW n,(-1:O)^j.1*
      (Pi.single i (1:O):yW n->O) j*
      qW (λ a b=>v a (j.succAbove b)) at h
    simpa only[Pi.single_apply]using h
  _=_:=by
   rw[xb i]
   ·simp
   ·intro j _ B;simp[B]
   ·simp
lemma QE{n:l}(v:vB n->(yW n->O))(i:yW n):CL n v (Pi.single i 1)=(-1:O)^i.1*qW (λ j k=>v j (i.succAbove k)):=Pd v i
lemma QD{n:l}(v:vB n->(yW n->O))
  (i:yW n) (C:∀j,v j i=0) (k:yW n) (B:k≠i):
  CL n v (Pi.single k 1)=0:=by
 rw[HB];apply Matrix.det_eq_zero_of_column_eq_zero i;intro j;cases j using uK with
 | zero=>simp[B.symm]
 | succ j=>exact C j
lemma Sg{n:l}(f:(vB n->O)→ₗ[O]O)(i:vB n)(D:∀k,k≠i->f (Pi.single k 1)=0)(x:vB n->O):f x=x i*f (Pi.single i 1):=by
 have E:x=∑k:vB n,x k•Pi.single k 1:=by
  funext j;simp[xS,Pi.smul_apply,zl,Pi.single_apply]
 have B:=vJ f E;rw[qa]at B;simp only[z6,zl]at B;rw[B,xb i]
 ·intro k _ C;simp[D k C]
 ·simp
lemma QG{n:l}(v:vB n->(yW n->O))(i:yW n):(if ∀k,k≠i->CL n v (Pi.single k 1)=0 then qn (CL n v (Pi.single i 1)) else 0)=(if ∀j,v j i=0 then (-1:O)^i.1*qn (qW (λ j k=>v j (i.succAbove k))) else 0):=by
 by_cases B:∀j,v j i=0
 ·rw[Do B,Do (λ k Z=>QD v i B k Z),QE,LC]
 ·rw[EW B]
  split_ifs with U
  ·have D:CL n v (Pi.single i 1)=0:=by
    by_contra C;apply B;intro j;have h:=Sg (CL n v) i U (v j)
    rw[Kr]at h;exact(bE.mp h.symm).resolve_right C
   simp only[D,kc]
  ·rfl
end Aa.Dd
namespace Bj
open BA Aq At Aa.Dd
variable{V:Type*}[zQ V]{n:l}
lemma Jn(F:w (zP V (n+1)))
  (p:V->(yW n->O)) (t:zP V n):(basis n).repr (d n (chain F p)) t=
   ∑u∈Fl F t,(qn (CL n (λ i=>p (vertices t i)) (p u)):yZ):=by
 rw[chain,Nz];rw[←VZ F t];apply zX rfl;intro a B;have C:=(zU.mp B).2;rw[Pl];congr 2;rw[HB];congr 1;funext i;cases i using uK with
 | zero=>rfl
 | succ i=>
  simp only[t1];have h:=vJ (λ e:vB n ↪o V=>e i) (Mw a.1 a.2);rw[C]at h;exact vJ p h.symm
end Bj
namespace Aa
section
open scoped Topology
variable{E:Type*}[z4 E][ud O E]
lemma Qd{s:w E}{v:E}(G:v∈ue O (s:z E)):∃R:E->O,∑x∈s,R x=1/\v=∑x∈s,R x•x:=by
 have F:v∈ue O (zr (λ x:s=>(x:E))):=by simpa using G
 obtain⟨R,C,B⟩:=eq_affineCombination_of_mem_affineSpan_of_fintype F;let Z:E->O:=λ x=>if h:x∈s then R ⟨x,h⟩ else 0
 have D:∑x∈s,Z x=∑x:s,R x:=by
  rw[←kQ];simp[Z]
 refine⟨Z,D.trans C,?_⟩;rw[rt _ _ _ C]at B;rw[←kQ];simpa[Z]using B
lemma P7{I:Type*}(s:w I)(R:I->O){c:O}(F:0<c):∃δ:O,0<δ/\δ<1/\∀i∈s,0<δ*R i+(1-δ)*c:=by
 have G:∀ᶠ δ:O in 𝓝 0,∀i∈s,0<δ*R i+(1-δ)*c:=by
  apply(s.eventually_all).mpr;intro i _;have E:vI (λ δ:O=>δ*R i+(1-δ)*c):=by fun_prop
  exact E.continuousAt.eventually (eventually_gt_nhds (by simpa using F))
 have D:=G.filter_mono (bR (s:=k9 (0:O)))
 have C:=(eventually_lt_nhds (show(0:O) < 1 by norm_num)).filter_mono
  (bR (s:=k9 (0:O)))
 have B:∀ᶠ δ:O in 𝓝[>] 0,0<δ:=self_mem_nhdsWithin;exact(B.and (C.and D)).exists
end
section
variable{E:Type*}[z4 E][ud O E]
lemma U3[zR E]{F:w E}(W:F.Nonempty){u v:E}(M:u∉F)(C:v∈ue O ((ua u F:w E):z E))(f:E→ₗ[O]O)(b:O)(U:∀x∈F,f x=b)(i:b<f u)(Y:b<f v):∃p,p∈zA O ((ua u F:w E):z E)/\p∈zA O ((ua v F:w E):z E)/\b<f p:=by
 obtain⟨t,Z,V⟩:=Qd C;have a:t u+∑x∈F,t x=1:=by simpa[vX M]using Z
 have d:f v=t u*f u+(∑x∈F,t x)*b:=by
  rw[V,qa,vX M];simp only[z6,zl];rw[zX rfl (λ x A=>vJ (t x*·) (U x A))];rw[xp]
 have S:0<t u:=by
  have e:f v-b=t u*(f u-b):=by linear_combination d+b*a
  have g:0<t u*(f u-b):=e▸bB.mpr Y;exact(mul_pos_iff_of_pos_right (bB.mpr i)).mp g
 let c:O:=(F.card:O)⁻¹;have X:0<c:=bC.mpr (xL.mpr W.card_pos)
 have B:∑_x∈F,c=1:=by
  simp[c,x0 (xL.mpr W.card_pos:(0:O) < F.card)]
 let q:E:=∑x∈F,c•x
 have h:q∈zA O (F:z E):=E9 F (λ _ _=>X.le) B
 have Q:f q=b:=by
  change f (∑x∈F,c•x)=b;simp only[qa,z6,zl]
  rw[zX rfl (λ x A=>vJ (c*·) (U x A)),←xp,B,qo]
 obtain⟨I,L,N,P⟩:=P7 F t X;let r:E->O:=λ x=>if x=u then 0 else c
 have D (x:E) (A:x∈F):r x=c:=by
  simp[r,ne_of_mem_of_not_mem A M]
 have J:r u=0:=by simp[r]
 have G:∑x∈ua u F,r x=1:=by
  rw[vX M,J,u1];rw[zX rfl D];exact B
 have R:∑x∈ua u F,r x•x=q:=by
  rw[vX M,J,kR,u1];exact zX rfl (λ x A=>by rw[D x A])
 let H:E->O:=λ x=>I*t x+(1-I)*r x
 have j:∀x∈ua u F,0<=H x:=by
  intro x A;rcases xf.mp A with rfl|A
  ·simp only[H,J,x7,vN];exact(jh L S).le
  ·simpa only[H,D x A]using(P x A).le
 have K:∑x∈ua u F,H x=1:=by
  simp only[H,qh,←qi,Z,G];ring
 have T:∑x∈ua u F,H x•x=I•v+(1-I)•q:=by
  simp only[H,bS,x1,qh,←xi];rw[←V,R]
 refine⟨I•v+(1-I)•q,?_,?_,?_⟩
 ·rw[←T];exact E9 _ j K
 ·apply(zc O ((ua v F:w E):z E))
   (zW O _ (q6 v F))
   ((zn (show(F:z E)⊆((ua v F:w E):z E) from
    ll _ _)) h) L.le (vL.mpr N.le)
  ring
 ·simp only[qb,z6,zl,Q];nlinarith[jh L (bB.mpr Y)]
end
section
variable{E:Type*}[z4 E][ud O E]
lemma M0{F:w E}{u:E}(M:u∉F)(h:zk O ((↑):↥(ua u F)->E)):u∉ue O (F:z E):=by
 let i:↥(ua u F):=⟨u,q6 _ _⟩;have C:=h.notMem_affineSpan_sdiff i uP
 have J:((↑):↥(ua u F)->E) '' (uP \ {i})=(F:z E):=by
  ext x;constructor
  ·rintro⟨j,L,rfl⟩;rcases xf.mp j.2 with B|B
   ·exact uy (L.2 (vc.mpr (z3 B)))
   ·exact B
  ·intro D;refine⟨⟨x,kI D⟩,⟨jY _,?_⟩,rfl⟩;intro K;have G:x=u:=vJ uo (vc.mp K);exact M (G▸D)
 simpa only[J]using C
lemma PU{F:w E}(L:F.Nonempty){u:E}(N:u∉ue O (F:z E)):∃(f:E→ₗ[O]O) (b:O),(∀x∈F,f x=b)/\f u≠b:=by
 obtain⟨a,M⟩:=L;have C:a∈ue O (F:z E):=jj O _ M
 have G:u-a∉(ue O (F:z E)).direction:=by
  simpa only[←fS.vsub_right_mem_direction_iff_mem C u,nN]using N
 obtain⟨f,D,B⟩:=Submodule.exists_dual_map_eq_bot_of_notMem G inferInstance;refine⟨f,f a,?_,?_⟩
 ·intro x P
  have J:x-a∈(ue O (F:z E)).direction:=(fS.vsub_right_mem_direction_iff_mem C x).mpr
    (jj O _ P)
  have Q:f (x-a)=0:=by
   have K:f (x-a)∈(ue O (F:z E)).direction.map f:=Submodule.mem_map.mpr ⟨x-a,J,rfl⟩
   rw[B,Submodule.mem_bot]at K;exact K
  simpa only[qp,xu]using Q
 ·simpa only[qp,nL]using D
lemma G3{F:w E}(f:E→ₗ[O]O)(b:O)(h:∀x∈F,f x=b){p:E}(C:p∈zA O (F:z E)):f p=b:=by
 have B:(F:z E).EqOn f.toAffineMap (ko O E b):=h;exact kp B (qC _ C)
lemma Hx(K:zD O E){F:w E}(Q:F.Nonempty){u v:E}(M:u∉F)(U:v∉F)(G:ua u F∈K.faces)(L:ua v F∈K.faces)(P:v∈ue O ((ua u F:w E):z E))(f:E→ₗ[O]O)(b:O)(J:∀x∈F,f x=b)(S:b<f u)(T:b<f v):u=v:=by
 by_contra V;obtain⟨p,C,D,R⟩:=U3 Q M P f b J S T
 have N:((ua u F:w E):z E)∩
   ((ua v F:w E):z E)=(F:z E):=by
  ext x;simp only[v4,qU,vd];aesop
 have B:=K.inter_subset_convexHull G L ⟨C,D⟩;rw[N]at B;exact(x0 R) (G3 f b J B)
lemma QF(K:zD O E){F A:w E}(M:F.Nonempty)(D:∀u∈A,ua u F∈K.faces)(C:∀u∈A,u∉F)(B:∀u∈A,∀v∈A,ue O ((ua u F:w E):z E)=ue O ((ua v F:w E):z E)):A.card<=2:=by
 rcases A.eq_empty_or_nonempty with rfl | ⟨a,N⟩
 ·simp
 obtain⟨f,b,L,Y⟩:=PU M
  (M0 (C a N) (K.indep (D a N)))
 have U (u:E) (I:u∈A):f u≠b:=by
  intro Q
  have P:((ua u F:w E):z E).EqOn
    f.toAffineMap (ko O E b):=by
   intro x J;rcases xf.mp J with rfl|J
   ·exact Q
   ·exact L x J
  have Z:=kp P;apply Y;apply Z;rw[B u I a N];exact jj O _ (q6 _ _)
 let side:A->Bool:=λ u=>decide (b<f u)
 have G:zN side:=by
  intro u v X;apply z3
  have W:(b<f u)↔(b<f v):=by
   exact decide_eq_decide.mp X
  have V:(v:E)∈ue O ((ua (u:E) F:w E):z E):=by
   rw[B u u.2 v v.2];exact jj O _ (q6 _ _)
  by_cases I:b<f u
  ·exact Hx K M (C u u.2) (C v v.2)
    (D u u.2) (D v v.2) V f b L I (W.mp I)
  ·have S:¬b<f v:=λ S=>I (W.mpr S);have R:f u<b:=q4 (xl I) (U u u.2);have T:f v<b:=q4 (xl S) (U v v.2)
   exact Hx K M (C u u.2) (C v v.2)
    (D u u.2) (D v v.2) V (-f) (-b)
    (λ x J=>vJ Neg.neg (L x J))
    (fT R) (fT T)
 simpa using Fintype.card_le_of_injective side G
lemma Ja{s t:w E}(F:zk O ((↑):t->E))(C:(t:z E)⊆zA O (s:z E))(J:t.card=s.card):ue O (t:z E)=ue O (s:z E):=by
 have D:ue O (t:z E)<=ue O (s:z E):=n3.mpr (C.trans (qC _))
 by_contra B;have G:=F.card_lt_card_of_affineSpan_lt_affineSpan (q4 D B)
 omega
lemma QH(K:zD O E)
  {F S:w E} {B:w (w E)} (U:F.Nonempty)
  (V:S.card=F.card+1) (R:∀t∈B,t∈K.faces)
  (C:∀t∈B,F⊆t/\t.card=F.card+1)
  (N:∀t∈B,(t:z E)⊆zA O (S:z E)):B.card<=2:=by
 have P (t:B):∃u∉F,ua u F=(t:w E):=t2.mpr ⟨(C t t.2).1,(C t t.2).2.symm⟩
 let apex:B->E:=λ t=>(P t).choose
 have G (t:B):apex t∉F/\ua (apex t) F=(t:w E):=(P t).choose_spec
 let A:w E:=zE.image apex
 have M:∀u∈A,ua u F∈K.faces:=by
  intro u D;obtain⟨t,_,rfl⟩:=zS.mp D;rw[(G t).2];exact R t t.2
 have L:∀u∈A,u∉F:=by
  intro u D;obtain⟨t,_,rfl⟩:=zS.mp D;exact(G t).1
 have Q (u:E) (D:u∈A):
   ue O ((ua u F:w E):z E)=ue O (S:z E):=by
  obtain⟨t,_,rfl⟩:=zS.mp D;rw[(G t).2]
  exact Ja (K.indep (R t t.2)) (N t t.2)
   ((C t t.2).2.trans V.symm)
 have T:=QF K U M L
  (λ u D v I=>(Q u D).trans (Q v I).symm)
 have J:zN apex:=by
  intro t Z X;apply z3
  calc (t:w E)=ua (apex t) F:=(G t).2.symm
     _=ua (apex Z) F:=by rw[X]
     _=(Z:w E):=(G Z).2
 have W:A.card=B.card:=by simp[A,qZ _ J]
 rwa[W]at T
end
section
open scoped Topology
variable{E:Type*}[zH E][zT O E]
lemma PG(K:zD O E)(L:K.faces.Finite){F:w E}(J:F∈K.faces)(R:E->O)(Q:∀x∈F,0<R x)(G:∑x∈F,R x=1):∀ᶠ q in 𝓝 (∑x∈F,R x•x),∀T∈K.faces,q∈zA O (T:z E)->F⊆T:=by
 apply(L.eventually_all).mpr;intro T M;by_cases D:F⊆T
 ·exact lY (λ _ _=>D)
 ·have B:(∑x∈F,R x•x)∉zA O (T:z E):=by
   intro C;exact D (GN K J M R Q G C)
  have N:kv (zA O (T:z E)):=(T.finite_toSet.isCompact_convexHull O).isClosed
  have P:∀ᶠ q in 𝓝 (∑x∈F,R x•x),q∉zA O (T:z E):=N.isOpen_compl.mem_nhds B
  exact P.mono (λ _ C Z=>uy (C Z))
lemma PT(K:zD O E)(p:K.faces.Finite)(pM:ux O K.space){F:w E}(V:F∈K.faces)(i:∀T∈K.faces,T.card<=F.card+1)(f:E→ₗ[O]O)(b:O)(U:∀x∈F,f x=b){v:E}(I:v∈K.space)(n:b<f v):∃u∉F,ua u F∈K.faces/\b<f u:=by
 have G:=K.nonempty_of_mem_faces V;let c:O:=(F.card:O)⁻¹;have g:0<c:=bC.mpr (xL.mpr G.card_pos)
 have J:∑_x∈F,c=1:=by
  simp[c,x0 (xL.mpr G.card_pos:(0:O) < F.card)]
 let q:E:=∑x∈F,c•x
 have N:q∈zA O (F:z E):=E9 F (λ _ _=>g.le) J
 have Z:f q=b:=G3 f b U N;have Y:=PG K p V (λ _=>c) (λ _ _=>g) J;have H:vI (λ δ:O=>δ•v+(1-δ)•q):=by fun_prop
 have L:Filter.Tendsto (λ δ:O=>δ•v+(1-δ)•q) (𝓝 0) (𝓝 q):=by
  simpa using H.continuousAt.tendsto (x:=0)
 have r:=(L.eventually Y).filter_mono (bR (s:=k9 (0:O)))
 have j:=(eventually_lt_nhds (show(0:O)<1 by norm_num)).filter_mono
  (bR (s:=k9 (0:O)))
 have M:∀ᶠ δ:O in 𝓝[>] 0,0<δ:=self_mem_nhdsWithin;obtain⟨δ,P,Q,R⟩:=(M.and (j.and r)).exists
 have S:δ•v+(1-δ)•q∈K.space:=
  pM I (K.convexHull_subset_space V N) P.le (vL.mpr Q.le) (by ring)
 have C:b<f (δ•v+(1-δ)•q):=by
  simp only[qb,z6,zl,Z];nlinarith[jh P (bB.mpr n)]
 obtain⟨T,W,B⟩:=zB.mp S;have e:=R T W B
 have k:F≠T:=by
  intro A;subst T;have A:=G3 f b U B;exact(x0 C) A
 have X:F.card+1=T.card:=by
  have h:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨e,k⟩);have y:=i T W;omega
 obtain⟨u,t,rfl⟩:=t2.mpr ⟨e,X⟩;refine⟨u,t,W,?_⟩;by_contra a
 have D:zA O ((ua u F:w E):z E)⊆{x|f x<=b}:=by
  apply qL _ (fU f.isLinear b);intro x d;rcases xf.mp d with rfl|d
  ·exact xl a
  ·exact(U x d).le
 exact(fV C) (D B)
end
variable{E:Type*}[zH E][zT O E]
lemma Rj(K:zD O E){S T:w E}(C:K.space⊆zA O (S:z E))(B:T∈K.faces)(D:T.card=S.card):ue O (T:z E)=ue O (S:z E):=Ja (K.indep B) ((zW O _).trans ((K.convexHull_subset_space B).trans C)) D
lemma TQ(K:zD O E){S:w E}(C:K.space⊆zA O (S:z E)):∀T∈K.faces,T.card<=S.card:=by
 intro T B
 exact(K.indep B).card_le_card_of_subset_affineSpan ((zW O _).trans
  ((K.convexHull_subset_space B).trans (C.trans (qC _))))
lemma Ks(K:zD O E)(D:K.faces.Finite){S F:w E}(J:K.space=zA O (S:z E))(W:F∈K.faces)(X:F.card+1=S.card)(f:E→ₗ[O]O)(b:O)(R:∀x∈F,f x=b):((En K D F).filter (λ u=>b<f u)).card=if ∃v∈S,b<f v then 1 else 0:=by
 let A:=(En K D F).filter (λ u=>b<f u)
 have a:A.card<=1:=by
  apply Finset.card_le_one.mpr;intro u C v M;obtain⟨G,C⟩:=zU.mp C;obtain⟨P,M⟩:=zU.mp M;obtain⟨V,B⟩:=(FH K D F u).mp G;obtain⟨Q,U⟩:=(FH K D F v).mp P;apply Hx K (K.nonempty_of_mem_faces W) V Q B U _ f b R C M;rw[Rj K J.subset B (by simp[xj V,X])]
  exact qC _ (J▸K.convexHull_subset_space U
   (zW O _ (q6 _ _)))
 have L:A.Nonempty↔∃v∈S,b<f v:=by
  constructor
  ·rintro⟨u,C⟩;obtain⟨G,C⟩:=zU.mp C;have B:=((FH K D F u).mp G).2
   by_contra Y
   push Not at Y
   have c:zA O (S:z E)⊆{x|f x<=b}:=qL Y (fU f.isLinear b)
   exact(fV C) (c (J▸K.convexHull_subset_space B
    (zW O _ (q6 _ _))))
  ·rintro⟨v,M,Z⟩
   obtain⟨u,C,B,N⟩:=PT K D
    (J.symm▸zc O (S:z E)) W
    (λ T I=>X▸TQ K J.subset T I) f b R
    (J.symm▸zW O (S:z E) M) Z
   exact⟨u,zU.mpr ⟨(FH K D F u).mpr ⟨C,B⟩,N⟩⟩
 change A.card=_
 split_ifs with h
 ·have:=(L.mpr h).card_pos;omega
 ·have:=not_congr L |>.mpr h;simp only[qS.mp this,Finset.card_empty]
omit [zH E] [zT O E] in
lemma V2{A:w E}(f:E->O):∑u∈A,qn (f u)=((A.filter (λ u=>0<f u)).card:O)-((A.filter (λ u=>f u<0)).card:O):=by
 have B (u:E):qn (f u)=
   (if 0<f u then (1:O) else 0)-(if f u<0 then 1 else 0):=by
  rcases lt_trichotomy (f u) 0 with h|h|h
  ·simp[t3 h,h,fW h.le]
  ·simp[h]
  ·simp[t4 h,h,fW h.le]
 simp_rw [B]
 rw[qT,t5,t5]
lemma Ve(K:zD O E)(B:K.faces.Finite){S F:w E}(D:K.space=zA O (S:z E))(G:F∈K.faces)(J:F.card+1=S.card)(f:E→ₗ[O]O)(b:O)(C:∀x∈F,f x=b):∑u∈En K B F,qn (f u-b)=(if ∃v∈S,b<f v then (1:O) else 0) - (if ∃v∈S,f v<b then (1:O) else 0):=by
 rw[V2];simp only[bB,sub_neg];rw[Ks K B D G J f b C]
 have L:=Ks K B D G J (-f) (-b)
  (λ x Z=>by simp[C x Z])
 simp only[xX,ns]at L;rw[L]
 split_ifs <;> norm_num
lemma Ld{S F:w E}(U:zk O ((↑):F->E))(X:F.card+1=S.card)(J:(F:z E)⊆zA O (S:z E))(f:E→ₗ[O]O)(b:O)(P:∀x∈F,f x=b)(K:∀x∈S,f x<=b)(Q:∃x∈S,f x≠b):∃! v,v∈S/\f v≠b:=by
 let T:=S.filter (λ x=>f x=b)
 have R:(F:z E)⊆zA O (T:z E):=by
  intro x G;have L:x∈zA O (S:z E)∩{x|f x=b}:=⟨J G,P x G⟩;rw[Cp (S:z E) f b K]at L
  have Z:(S:z E)∩{x|f x=b}=(T:z E):=by
   ext y;simp only[T,qU,Set.mem_ofPred,Finset.mem_coe,zU]
  rw[Z]at L;exact L
 have W:=U.card_le_card_of_subset_affineSpan (R.trans (qC _));have B:=Finset.card_filter_add_card_filter_not (s:=S) (λ x=>f x=b)
 have C:(S.filter (λ x=>f x≠b)).Nonempty:=by
  obtain⟨x,G,M⟩:=Q;exact⟨x,zU.mpr ⟨G,M⟩⟩
 have D:(S.filter (λ x=>f x≠b)).card=1:=by
  have:=C.card_pos;change T.card+(S.filter (λ x=>f x≠b)).card=S.card at B;omega
 obtain⟨v,N⟩:=v9.mp D;refine⟨v,?_,?_⟩
 ·have:v∈S.filter (λ x=>f x≠b):=N▸xs v;exact zU.mp this
 ·intro Y V;have:Y∈S.filter (λ x=>f x≠b):=zU.mpr V;rw[N,xD]at this;exact this
lemma TP{S F:w E}(Z:zk O ((↑):F->E))(a:F.card+1=S.card)(T:(F:z E)⊆zA O (S:z E))(f:E→ₗ[O]O)(b:O)(Y:∀x∈F,f x=b):∑v∈S,(if ∀H∈S,H≠v->f H=b then qn (f v-b) else 0)=(if ∃v∈S,b<f v then (1:O) else 0) - (if ∃v∈S,f v<b then (1:O) else 0):=by
 by_cases U:∃v∈S,b<f v
 ·obtain⟨p,K,V⟩:=U;by_cases N:∃v∈S,f v<b
  ·obtain⟨q,G,L⟩:=N;have c:p≠q:=by intro h;subst q;linarith
   have d (v:E) (_:v∈S):
     (if ∀H∈S,H≠v->f H=b then qn (f v-b) else 0)=0:=by
    have B:¬∀H∈S,H≠v->f H=b:=by
     intro B;by_cases M:p=v
     ·have:=B q G (by simpa[←M]using c.symm)
      linarith
     ·have:=B p K M;linarith
    simp only[B,x2]
   rw[xq d]
   simp only[show ∃v∈S,b<f v from⟨p,K,V⟩,show ∃v∈S,f v<b from⟨q,G,L⟩,xN,vM]
  ·have P:∀H∈S,b<=f H:=by
    intro H C;exact xl (λ B=>N ⟨H,C,B⟩)
   obtain⟨v,⟨M,J⟩,D⟩:=Ld Z a T (-f) (-b)
    (λ x I=>by simp[Y x I])
    (λ x I=>by simpa only[xX,b9]using P x I)
    ⟨p,K,by intro Q;have B:-f p=-b:=Q;linarith⟩
   have X:b<f v:=by
    have W:f v≠b:=by intro Q;apply J;simp only[xX,Q]
    exact q4 (P v M) W.symm
   have R (H:E) (C:H∈S) (A:H≠v):f H=b:=by
    by_contra B;exact A (D H ⟨C,by intro Q;have Q:-f H=-b:=Q;exact B (by linarith)⟩)
   rw[xb v]
   ·rw[Do R]
    simp only[xN,t4 (bB.mpr X),show ∃v∈S,b<f v from⟨p,K,V⟩,N,x2,vP]
   ·intro H C A;simp only[R H C A,vM,kc,nC]
   ·exact λ B=>(B M).elim
 ·by_cases N:∃v∈S,f v<b
  ·obtain⟨q,G,L⟩:=N
   have P:∀H∈S,f H<=b:=by
    intro H C;exact xl (λ B=>U ⟨H,C,B⟩)
   obtain⟨v,⟨M,J⟩,D⟩:=Ld Z a T f b Y P
    ⟨q,G,jK L⟩
   have J:f v<b:=q4 (P v M) J
   have R (H:E) (C:H∈S) (A:H≠v):f H=b:=by
    by_contra B;exact A (D H ⟨C,B⟩)
   rw[xb v]
   ·rw[Do R]
    simp only[xN,t3 (sub_neg.mpr J),U,show ∃v∈S,f v<b from⟨q,G,L⟩,x2,n6]
   ·intro H C A;simp only[R H C A,vM,kc,nC]
   ·exact λ B=>(B M).elim
  ·have P (H:E) (C:H∈S):f H=b:=qt (xl (λ B=>U ⟨H,C,B⟩))
     (xl (λ B=>N ⟨H,C,B⟩))
   rw[xq (λ H C=>by
    simp only[P H C,vM,kc,nC])]
   simp only[U,N,x2,vM]
lemma Vd(K:zD O E)(G:K.faces.Finite){S F:w E}(D:K.space=zA O (S:z E))(B:F∈K.faces)(J:F.card+1=S.card)(f:E→ₗ[O]O)(b:O)(C:∀x∈F,f x=b):∑u∈En K G F,qn (f u-b)=∑v∈S,(if ∀R∈S,R≠v->f R=b then qn (f v-b) else 0):=by
 rw[Ve K G D B J f b C]
 symm
 exact TP (K.indep B) J
  (λ x Z=>D▸K.convexHull_subset_space B (zW O _ Z)) f b C
end Aa
namespace Bj
section
open BA Aq At Aa.Dd
section
variable{E:Type*}[zH E][zT O E][zQ E]
omit [zQ E] in
@[simp] lemma BV (K:zD O E)(B:K.faces.Finite)(k:l)(s:zP E k):s∈faces K B k↔s.1∈K.faces:=by simp only[faces,Finset.mem_subtype,xP]
lemma M1(K:zD O E)(B:K.faces.Finite){n:l}(t:zP E n):Fl (faces K B (n+1)) t=Aa.En K B t.1:=by
 ext u;rw[K4,Aa.FH];constructor
 ·rintro⟨C,s,D,F⟩;refine⟨C,?_⟩;convert (BV K B _ s).mp D using 1;ext x;simp[F]
 ·rintro⟨C,D⟩;refine⟨C,⟨ua u t.1,?_⟩,?_,rfl⟩
  ·simp[xj C]
  ·apply(BV K B _ _).mpr;convert D using 1;ext x;simp
lemma RC(K:zD O E)(C:K.faces.Finite){n:l}{S:w E}(D:K.space=zA O (S:z E))(F:S.card=n+1)(p:E→ₗ[O](yW n->O))(t:zP E n)(J:t.1∈K.faces):(basis n).repr (d n (chain (faces K C (n+1)) p)) t=∑v∈S,(if ∀R∈S,R≠v->CL n (λ i=>p (vertices t i)) (p R)=0 then (qn (CL n (λ i=>p (vertices t i)) (p v)):yZ) else 0):=by
 rw[Jn,M1];let f:E→ₗ[O]O:=(CL n (λ i=>p (vertices t i))).comp p
 have G (x:E) (Z:x∈t.1):f x=0:=by
  obtain⟨i,rfl⟩:=(show x∈zr (vertices t) from(Fb t).symm▸Z);exact Kr n (λ i=>p (vertices t i)) i
 have B:=Aa.Vd K C D J (by rw[t.2,F]) f 0 G
 have B:=vJ (λ r:O=>(r:yZ)) B
 simpa only[Complex.ofReal_sum,t6,k3,vP,f,zu,fX,k3]using B
end
section
variable{V:Type*}[zQ V]
lemma NS{n:l}(F:w (zP V (n+1)))(p:V->(yW n->O))(t:zP V (n+1)):(basis (n+1)).repr (chain F p) t=if t∈F then (qn (qW (λ j=>p (vertices t j))):yZ) else 0:=by
 simp only[chain,qa,z6,xR,vf,l5,xQ,zl,kF,vK,x7,lB]
end
variable{E:Type*}[zH E][zT O E][zQ E]
lemma Nv(K:zD O E)(B:K.faces.Finite){n:l}(p:E->(vB (n+2)->O))(t:zP E (n+1))(G:t.1∉K.faces):(basis (n+1)).repr (d (n+1) (chain (faces K B (n+2)) p)) t=0:=by
 rw[Jn]
 have C:Fl (faces K B (n+2)) t=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr;intro u J;obtain⟨_,s,F,D⟩:=(K4 _ t u).mp J;apply G;apply K.down_closed ((BV K B _ s).mp F)
  ·intro x L;rw[D];exact kI L
  ·exact xM.mp (by rw[t.2];omega)
 rw[C,Finset.sum_empty]
def Fx(K:zD O E)(B:K.faces.Finite){n:l}(p:E->(vB (n+2)->O))(i:vB (n+2)):Ah E (n+1):=by
 exact chain ((faces K B (n+1)).filter λ t=>∀x∈t.1,p x i=0)
  (λ x j=>p x (i.succAbove j))
lemma Qm(K:zD O E)(B:K.faces.Finite){n:l}(p:E->(vB (n+2)->O))(i:vB (n+2))(t:zP E (n+1)):(basis (n+1)).repr (Fx K B p i) t=if t.1∈K.faces/\∀j,p (vertices t j) i=0 then (qn (qW (λ j k=>p (vertices t j) (i.succAbove k))):yZ) else 0:=by
 rw[Fx,NS];congr 1;rw[zU,BV];congr 1;apply propext;constructor
 ·exact λ h j=>h _ (DS t j)
 ·intro h x C;obtain⟨j,rfl⟩:=(show x∈zr (vertices t) from(Fb t).symm▸C);exact h j
end
open BA Aq At Aa.Dd
section
variable{E:Type*}[zH E][zT O E][zQ E]
omit [zH E] [zT O E] in
lemma VX{k:l}(S:w E)(v:vB k ↪ E)(C:zr v=S){A:Type*}[ky A](f:E->A):(∑x∈S,f x)=∑i:vB k,f (v i):=by
 have B:zE.image v=S:=by
  apply jQ;simpa only[za,v1,la]using C
 rw[←B,vY v.injective.injOn]
omit [zH E] [zT O E] [zQ E] in
lemma Rh{k:l}(S:w E)(v:vB k ↪ E)(C:zr v=S)(i:vB k)(P:E->Prop):(∀x∈S,x≠v i->P x)↔∀j,j≠i->P (v j):=by
 constructor
 ·intro h j D;exact h _ (show v j∈(S:z E) from C▸jq j) (λ Z=>D (v.injective Z))
 ·intro h x F B;obtain⟨j,rfl⟩:=(show x∈zr v from C.symm▸F);exact h j (λ Z=>B (vJ v Z))
lemma Nt(K:zD O E)(B:K.faces.Finite){n:l}(S:w E)(v:vB (n+2) ↪ E)(D:zr v=S)(G:K.space=zA O (S:z E))(p:E→ₗ[O](vB (n+2)->O))(M:∀i,p (v i)=Pi.single i 1):d (n+1) (chain (faces K B (n+2)) p)=∑i:vB (n+2),(-1:yZ)^i.1•Fx K B p i:=by
 have F:S.card=n+2:=by
  have J:zE.image v=S:=by
   apply jQ;simpa only[za,v1,la]using D
  rw[←J];simpa using qZ zE v.injective
 apply(basis (n+1)).repr.injective;apply Finsupp.ext;intro t
 simp only[qa,z6,xR,vf,zl,Qm]
 by_cases C:t.1∈K.faces
 ·rw[RC K B G F p t C,VX S v D];simp only[C,u3];apply zX rfl;intro i _;simp only[Rh S v D,M]
  have L:=vJ (λ r:O=>(r:yZ))
   (QG (λ j=>p (vertices t j)) i)
  simpa only[fX,k3,tZ,t0,kb,l7,kF,x7]using L
 ·rw[Nv K B p t C];simp only[C,false_and,x2,x7,lM]
end
section
variable{V:Type*}
def term(n:l)(p:V->(vB n->O))(v:vB n->V):Ah V n:=(qn (qW (λ j=>p (v j))):yZ)•wp n v
lemma Wf(n:l)(p:V->(vB n->O))(v:vB n->V)(Z:q2 (vB n)):term n p (v∘Z)=term n p v:=by
 unfold term
 have B:qW (λ j=>p (v (Z j)))=
   (uA Z:O)*qW (λ j=>p (v j)):=by
  have D:=Matrix.detRowAlternating.map_perm (λ j=>p (v j)) Z
  change qW (λ j=>p (v (Z j)))=(uA Z)•qW (λ j=>p (v j)) at D
  simpa only[u5,fR]using D
 rw[Fd]
 change(qn (qW (λ j=>p (v (Z j)))):yZ)•
  ((uA Z)•wp n v)=_
 rw[B];rcases tM (uA Z) with C|C
 ·simp[C]
 ·simp only[C,k2,ka,tN,tO,bx,l2,kb,neg_smul_neg,tP,qv]
end
variable{E:Type*}[z4 E][ud O E]
lemma TR{n:l}(v:yW n->E)(p:E→ₗ[O](yW n->O))(B:∀j,p (v j)=Pi.single j 1)(i:yW n):zA O (zr v)∩{x|p x i=0}=zA O (zr (λ j=>v (i.succAbove j))):=by
 have J:zr v∩{x|p x i=0}=
   zr (λ j=>v (i.succAbove j)):=by
  ext x;constructor
  ·rintro⟨⟨j,rfl⟩,D⟩
   have F:j≠i:=by
    intro K;subst j;change p (v i) i=0 at D;simp only[B,Pi.single_eq_same,jt]at D
   obtain⟨k,G⟩:=Fin.exists_succAbove_eq F;exact⟨k,vJ v G⟩
  ·rintro⟨j,rfl⟩;exact⟨⟨i.succAbove j,rfl⟩,by simp[B]⟩
 have C:=Aa.Cp (zr v)
  (-((j1 i).comp p)) 0 (by
   rintro _ ⟨j,rfl⟩;change -(p (v j) i)<=0;simp only[B,Pi.single_apply]
   split_ifs <;> norm_num)
 simp only[xX,zu,LinearMap.proj_apply,neg_eq_zero]at C;exact C.trans (vJ (zA O) J)
end Bj
namespace At
open Aq
variable{Y Z W:Type*}
@[simp] lemma IN (f:Y->Z)(y:Y)(a:yZ):Dy f (z8 y a)=z8 (f y) a:=t7
@[simp] lemma Ch (n:l)(f:Y->Z)(v:vB n->Y):ws n f (wp n v)=wp n (f∘v):=by
 simp only[ws,wp,lb,qr,IN]
end At
namespace Bj
open BA Aq At Aa.Dd
variable{V W:Type*}[zQ V][zQ W]
lemma We{n:l}(s:zP V n)(p:V->(vB n->O))(v:vB n->V)(C:zN v)(D:zr v=s.1):term n p v=(qn (qW (λ j=>p (vertices s j))):yZ)•basis n s:=by
 obtain⟨t,Z,B⟩:=Kk v C
 have E:t=s:=by
  apply z3;apply jQ;rw[←Fb t,←D,B];exact(Z.surjective.range_comp (vertices t)).symm
 subst t;rw[B,Wf];rw[Co];rfl
def F1(f:V ↪ W)(n:l):zP V n ↪ zP W n where
 toFun s:=⟨s.1.map f,by simp⟩
 inj':=by
  intro s t h;apply z3;exact rC f (vJ uo h)
omit [zQ W] in
lemma Vs(f:V ↪ W){n:l}(s:zP V n):zr (f∘vertices s)=(F1 f n s).1:=by
 ext y;constructor
 ·rintro⟨j,rfl⟩;exact q1.mpr ⟨vertices s j,DS s j,rfl⟩
 ·intro C;obtain⟨x,B,rfl⟩:=q1.mp C;obtain⟨j,rfl⟩:=(show x∈zr (vertices s) from(Fb s).symm▸B);exact⟨j,rfl⟩
lemma NT{n:l}(F:w (zP V (n+1)))(p:V->(yW n->O))(q:W->(yW n->O))(f:V ↪ W)(B:∀x,q (f x)=p x):ws (n+1) f (chain F p)=chain (F.map (F1 f (n+1))) q:=by
 simp only[chain,qa,kK];apply zX rfl;intro s _;rw[Co,z6,Ch]
 have C:=We (F1 f (n+1) s) q (f∘vertices s)
  (f.injective.comp (vertices s).injective) (Vs f s)
 simpa only[term,qF,B]using C
end Bj
namespace Bj
open BA Aq At Aa.Dd
variable{E:Type*}[zH E][zT O E][zQ E]
lemma Qn(K:zD O E)(B:K.faces.Finite){n:l}(p:E->(vB (n+2)->O))(i:vB (n+2)):Fx K B p i=chain (faces (Aa.Af.Ay K {x|p x i=0}) (Aa.Af.GH K _ B) (n+1)) (λ x j=>p x (i.succAbove j)):=by unfold Fx;congr 1;ext s;simp only[zU,BV,Aa.Af.Ay];rfl
lemma Nu(K:zD O E)(B:K.faces.Finite){n:l}(S:w E)(v:vB (n+2) ↪ E)(F:zr v=S)(C:K.space=zA O (S:z E))(p:E→ₗ[O](vB (n+2)->O))(D:∀i,p (v i)=Pi.single i 1):d (n+1) (chain (faces K B (n+2)) p)=∑i:vB (n+2),(-1:yZ)^i.1•chain (faces (Aa.Af.Ay K {x|p x i=0}) (Aa.Af.GH K _ B) (n+1)) (λ x j=>p x (i.succAbove j)):=by rw[Nt K B S v F C p D];simp only[Qn]
omit [zQ E] in
lemma QC(K:zD O E)(J:K.faces.Finite)(x:E)(F:K.space={x}):faces K J 1={⟨{x},by simp⟩}:=by
 ext s;rw[BV,xD];constructor
 ·intro B;apply z3;apply Finset.eq_singleton_iff_unique_mem.mpr;have D:(s.1:z E)⊆{x}:=F▸K.subset_space B;obtain⟨y,C⟩:=K.nonempty_of_mem_faces B;have G:y=x:=D C;subst y;exact⟨C,λ _ Z=>D Z⟩
 ·rintro rfl;have L:x∈K.space:=F.symm▸Set.mem_singleton x;obtain⟨s,B,M⟩:=zB.mp L;have D:(s:z E)⊆{x}:=F▸K.subset_space B;obtain⟨y,C⟩:=K.nonempty_of_mem_faces B;have G:y=x:=D C;subst y;exact K.down_closed B (xV.mpr C) (kB x)
lemma M2(K:zD O E)(B:K.faces.Finite)(x:E)(C:K.space={x})(p:E->(vB 1->O))(F:p x 0=1):d 0 (chain (faces K B 1) p)=wp 0 (u6:vB 0->E):=by
 rw[QC K B x C];simp only[chain,l8,Co,z6,Dl]
 have G:∀j,vertices (⟨{x},by simp⟩:zP E 1) j=x:=by
  intro j;exact xD.mp (DS (⟨{x},by simp⟩:zP E 1) j)
 have D:qW (show jp (vB 1) (vB 1) O from λ _=>p x)=1:=by
  exact(Matrix.det_fin_one _).trans F
 simp only[G]
 change(qn (qW (λ _:vB 1=>p x)):yZ)•
  (∑i:vB 1,(-1:yZ)^i.1•wp 0 (λ _:vB 0=>x))=_
 rw[D];simp only[Real.sign_one,l7,qv,l9,k6,bP];congr 1;exact jx _ _
end Bj
namespace Aq
variable{Y A:Type*}[z4 A][ud yZ A]
instance {n:l}:ji (A9 Y n A) (λ _=>(vB n->Y)->A):=⟨A9.toFun⟩
end Aq
namespace At
open Aq
section
variable{Y:Type*}[zQ Y]
structure Complex(Y:Type*) where
 faces:z (w Y)
 empty_mem:∅∈faces
 down_closed:∀{s t},s∈faces->t⊆s->t∈faces
def Complex.AA(K:Complex Y)(n:l):uI yZ (Ah Y n):=qk yZ {x | ∃v:vB n->Y,(zE.image v)∈K.faces/\wp n v=x}
end
section
variable{Y Z W:Type*}[zQ Y]
lemma LG(n:l)(f:Y->Z)(x:Ah Y n):(ws n f x:AD.Algebra Z)=qf (Dy f) (x:AD.Algebra Y):=by
 have B:(Ah Z n).subtype.comp (ws n f)=
   (qf (Dy f)).toLinearMap.comp (Ah Y n).subtype:=by
  apply C5;intro v;simp only[zu,ra,AlgHom.toLinearMap_apply];rw[Ch]
  simp only[wp,jz,rb,qr,IN]
 exact xH B x
lemma LH(n:l)(f:Y->Z)(v:yX Y)(x:Ah Y n):ws (n+1) f (wr n v x)=wr n (Dy f v) (ws n f x):=by apply z3;simp only[LG,Gf,uL,xA]
@[simp] lemma X7 (n:l):ws n (id:Y->Y)=uW:=by apply C5;intro v;simp only[Ch,Function.id_comp,lc]
end
variable{Y H:Type*}[zQ Y][Monoid H][zL H Y]
def Complex.Cn(K:Complex Y):Prop:=∀h:H,∀s∈K.faces,s.image (λ y=>h•y)∈K.faces
end At
namespace BT
open Aq At
variable{V Y:Type*}[zQ V]
@[simp] lemma Gv (b:w V->yX Y)(n:l)(v:yW n->V):A5 b (n+1) (wp (n+1) v)=wr n (b (zE.image v)) (A5 b n (d n (wp (n+1) v))):=by rw[A5,A9.EX];rfl
@[simp] lemma Gw (b:w V->yX Y)(v:vB 0->V):A5 b 0 (wp 0 v)=wp 0 (λ i=>u6 i):=by rw[A5,wp,lb];congr 1;exact funext λ i=>u6 i
lemma Gu(b:w V->yX Y)(n:l)(v:yW n->V):A5 b (n+1) (wp (n+1) v)=∑i:yW n,(-1:yZ)^i.1• wr n (b (zE.image v)) (A5 b n (wp n (λ j=>v (i.succAbove j)))):=by rw[Gv,Dl,qa,qa];simp only[z6]
lemma Nw[zQ Y](x:Ah Y 0):AD.wo Y (x:AD.Algebra Y)=0:=by
 have B:(AD.wo Y).comp (Ah Y 0).subtype=0:=by
  apply C5;intro v;simp[wp,jz,AD.wo]
 exact xH B x
lemma R9[zQ Y](b:w V->yX Y)
  (C:∀s:w V,s.Nonempty->AD.wm Y (b s)=1)
  (n:l) (x:Ah V (n+1)):
  d n (A5 b (n+1) x)=A5 b n (d n x):=by
 induction n with
 | zero=>
  have B:(d 0).comp (A5 b 1)=(A5 b 0).comp (d 0):=by
   apply C5;intro v;simp only[zu,Gv]
   exact Hs 0 _ (C _ (q3.mpr zs)) _
    (Nw _)
  exact xH B x
 | succ n Z=>
  have B:(d (n+1)).comp (A5 b (n+2))=(A5 b (n+1)).comp (d (n+1)):=by
   apply C5;intro v;simp only[zu,Gv];apply Hs
   ·exact C _ (q3.mpr zs)
   ·have D:d n (A5 b (n+1) (d (n+1) (wp (n+2) v)))=0:=by
     rw[Z,Ht,qs]
    exact vJ uo D
  exact xH B x
lemma Sb(b c:w V->yX Y)(s:w V)
  (B:∀t:w V,t⊆s->t.Nonempty->b t=c t)
  (n:l) (v:vB n->V) (D:∀i,v i∈s):
  A5 b n (wp n v)=A5 c n (wp n v):=by
 induction n with
 | zero=>simp only[Gw]
 | succ n Z=>
  rw[Gu,Gu]
  have C:zE.image v⊆s:=by
   intro y E;obtain⟨i,_,rfl⟩:=zS.mp E;exact D i
  rw[B _ C (q3.mpr zs)];apply zX rfl;intro i _;rw[Z (λ j=>v (i.succAbove j)) (λ j=>D (i.succAbove j))]
end BT
namespace Aa.Af
section
variable{E:Type*}[z4 E][ud O E]
lemma Xg{F:Type*}[z4 F][ud O F](f:E ≃ᵃ[O] F){s:w E}(B:s.Nonempty):Ao (s.map f.toEquiv.toEmbedding)=f (Ao s):=by
 rw[GX B,GX B.map,rI];simp only[lj]
 convert (s.map_affineCombination id (s.centroidWeights O)
  (s.sum_centroidWeights_eq_one_of_nonempty O B) f.toAffineMap).symm using 1 <;> rfl
end
section
variable{E:Type*}[z4 E][ud O E]
lemma R3(K:zD O E):Ak K ∅:=by intro x B;exact B.elim
end
variable{V:Type*}[zH V][zT O V]
namespace A7
variable{K:zD O V}{n:l}(Q:A7 K n)
lemma XC(S:∀F∈K.faces,F.card<=n+1){i:l}(C:i<=n){H:V}(R:H∈Q.Z 0):∃F∈(Q.T i).faces,zA O (F:z V)⊆Q.Z i/\H∈zA O (F:z V)/\F.card=i+1/\(∀E∈(Q.T i).faces,H∈zA O (E:z V)->F⊆E)/\(∀E∈(Q.T i).faces,H∈zA O (E:z V)->E.card=i+1->E=F):=by
 have D:=Q.subset (x8 i) C R
 obtain⟨F,N,P,G⟩:=Kj (Q.T i)
  ((Q.marked i C).subset_space D)
 obtain⟨E,L,B,M⟩:=Q.marked i C H D;have J:=(zn (G E L B)).trans M;have X:=Q.C3 S C N J;have Y:=Q.Hd C R N J P;have U:F.card=i+1:=by omega
 refine⟨F,N,J,P,U,G,?_⟩;intro E L B W;exact(zv (G E L B) (by omega)).symm
end A7
end Aa.Af
open intervalIntegral
namespace Aa
namespace Af
section
variable{E:Type*}[zH E][zT O E]
omit [zH E] [zT O E] in
lemma IR{F:w E}(B:F.Nonempty):∑_x∈F,(F.card:O)⁻¹=1:=by simp[x0 (xL.mpr B.card_pos:(0:O)<F.card)]
lemma IP(F:w E):Ao F=∑x∈F,(F.card:O)⁻¹•x:=by simp only[Ao,xi]
lemma Xh(K:zD O E){Z:z E}(L:Ak K Z){F:w E}(C:F∈K.faces):Ao F∈Z↔zA O (F:z E)⊆Z:=by
 constructor
 ·intro M;obtain⟨T,J,B,D⟩:=L _ M;rw[IP]at B
  have G:=GN K C J (λ _=>(F.card:O)⁻¹)
   (λ _ _=>bC.mpr (xL.mpr (K.nonempty_of_mem_faces C).card_pos))
   (IR (K.nonempty_of_mem_faces C)) B
  exact(zn G).trans D
 ·exact λ U=>U (Da (K.nonempty_of_mem_faces C))
lemma U4(K:zD O E)
  {Z:z E} (d:Ak K Z) {F G:w E}
  (Y:F∈K.faces) (L:G∈K.faces) (U:F⊆G)
  (Q:Ao F∉Z) (R:Ao G∉Z):
  vH (jH O (Ao F) (Ao G)) Z:=by
 apply lZ.mpr;rintro q ⟨a,b,e,f,V,rfl⟩ S;by_cases C:b=0
 ·have P:a=1:=by linarith
  simp only[P,C,qv,kR,vN]at S;exact Q S
 have B:0<b:=q4 f (Ne.symm C);let u:E->O:=λ x=>if x∈F then (F.card:O)⁻¹ else 0;let H:E->O:=λ x=>a*u x+b*(G.card:O)⁻¹
 have g:∑x∈G,u x=1:=by
  calc
   _=∑x∈F,u x:=(xd U (λ x _ A=>by simp[u,A])).symm
   _=∑_x∈F,(F.card:O)⁻¹:=zX rfl (λ x A=>by simp[u,A])
   _=1:=IR (K.nonempty_of_mem_faces Y)
 have J:∑x∈G,u x•x=Ao F:=by
  calc
   _=∑x∈F,u x•x:=
    (xd U (λ x _ A=>by simp[u,A])).symm
   _=∑x∈F,(F.card:O)⁻¹•x:=
    zX rfl (λ x A=>by simp[u,A])
   _=_:=(IP F).symm
 have h:∀x∈G,0<H x:=by
  intro x _;have W:0<=u x:=by dsimp[u];split_ifs <;> positivity
  exact add_pos_of_nonneg_of_pos (xG e W)
   (jh B (bC.mpr (xL.mpr (K.nonempty_of_mem_faces L).card_pos)))
 have X:∑x∈G,H x=1:=by
  simp only[H,qh,←qi,g,IR (K.nonempty_of_mem_faces L),vK]
  exact V
 have I:∑x∈G,H x•x=a•Ao F+b•Ao G:=by
  simp only[H,bS,x1,qh,←xi,J,←IP]
 obtain⟨T,c,D,N⟩:=d _ S;rw[←I]at D;have M:=GN K L c H h X D;exact R (N (zn M (Da (K.nonempty_of_mem_faces L))))
lemma Xf(K:zD O E){P Z:z E}(R:Ak K Z){F G:w E}(L:F∈K.faces)(M:G∈K.faces)(J:F⊆G)(B:zA O (G:z E)⊆P)(C:Ao F∉Z)(D:Ao G∉Z):uG (P \ Z) (Ao F)=uG (P \ Z) (Ao G):=by
 have Q:jH O (Ao F) (Ao G)⊆P \ Z:=by
  intro q N;refine⟨?_,λ U=>lZ.mp (U4 K R L M J C D) N U⟩
  exact B ((zc O (G:z E)).segment_subset
   (zn J (Da (K.nonempty_of_mem_faces L)))
   (Da (K.nonempty_of_mem_faces M)) N)
 have S:=(nk (Ao F) (Ao G)).isPreconnected.subset_connectedComponentIn
  (nl O _ _) Q (nm O _ _)
 exact connectedComponentIn_eq S
end
variable{V:Type*}[zH V][zT O V]{K:zD O V}{n:l}
namespace A7
variable(Q:A7 K n)
lemma Kt(i:l)(B:i<=n):Ak (Q.T 0) (Q.Z i):=(Q.Ey (x8 i) B).Ds (Q.marked i B)
lemma FD(F:Q.AI){i:l}(B:i<=n):Ao F.1∈Q.Z i↔Q.AK F<= i:=by
 constructor
 ·exact λ h=>lA (Q.Fw F) ⟨B,h⟩
 ·exact λ h=>Q.subset h B (Q.D4 F)
lemma FB(F:Q.AI){i:l}(B:i<=n):zA O (F.1:z V)⊆Q.Z i↔Q.AK F<= i:=by rw[←Xh (Q.T 0) (Q.Kt i B) F.2];exact Q.FD F B
lemma Qv(F G:Q.AI)(B:F.1⊆G.1):Q.AK F<=Q.AK G:=by
 apply(Q.FB F (Q.BO G)).mp
 exact(zn B).trans
  ((Q.FB G (Q.BO G)).mpr bA)
lemma Qr(F G:Q.AI)(C:F.1⊆G.1)(B:Q.AK F=Q.AK G):Q.A4 F=Q.A4 G:=by
 have J:=Q.BO G
 have K:Ak (Q.T 0) (Q.below (Q.AK G)):=by
  unfold below
  split_ifs
  ·exact R3 _
  ·exact Q.Kt _ (by omega)
 have E:zA O (G.1:z V)⊆Q.Z (Q.AK G):=(Q.FB G J).mpr bA
 have D:Ao F.1∉Q.below (Q.AK G):=B▸(Q.E0 F).2
 exact(by
  unfold A4;rw[B]
  exact Xf (Q.T 0) K F.2 G.2 C E D
   (Q.E0 G).2)
lemma QS(D:∀F∈K.faces,F.card<=n+1)(F:Q.AI):F.1.card<=Q.AK F+1:=by
 obtain⟨S,E⟩:=Q.Ey (x8 (Q.AK F)) (Q.BO F)
 obtain⟨T,G,B,C⟩:=S.Fm (Q.marked _ (Q.BO F))
  (E.symm▸F.2)
  ((Q.FB F (Q.BO F)).mpr bA)
 have J:=(Q.T 0).indep F.2 |>.card_le_card_of_subset_affineSpan
  ((zW O _).trans (C.trans (qC _)))
 exact J.trans (Q.C3 D (Q.BO F) G B)
end A7
end Af
section
open scoped Ab.Aa
section
variable{Y:Type*}{H X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}{R:O}(o:zK Y)[o.LocallyFinite](m:o.Connected)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Ai.Av o m K n) R n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
omit [o.LocallyFinite] in
lemma Ob(x:X)(F:(Q.wc x).AI):(Fa ((Q.wc x).A4 F)).Nonempty:=by
 let p:=Ai.Br K ⟨Af.Ao F.1,Ai.Fy o m Q x F ((Q.wc x).EZ F)⟩
 have C:=p.CH;obtain⟨y,D⟩:=C;refine⟨y,Af.Ao F.1,(Q.wc x).EZ F,?_⟩;have B:p.coeff=Af.Ao F.1:=Ai.Bm K _;exact B▸D
end
variable{Y X:Type*}[zR Y][zJ X]{K:zG Y}{T:Af.AW X (yV K)}(P:Af.A1 T)
lemma SI(W:w Y):z9 (λ x=>P.1 x∩AX W):=by
 apply(jW _).mpr;intro x;let A:=W.powerset.filter (λ s=>s∈K.faces)
 have M:∀s∈A,∀ᶠ y in nhds x,
   P.1 y∩AX s=P.1 x∩AX s:=by
  intro s D;have C:=(zU.mp D).2
  have N:=(P.EY (Aj s) ⟨s,C,rfl⟩
   (zA O (Aj s:z (yY Y))) uw).eventually_eq x
  simpa only[Aj,za,CI]using N
 filter_upwards [(t8 (v6 A)).mpr M] with y L
 have G (R Z:X) (U:∀s∈A,P.1 R∩AX s=P.1 Z∩AX s):
   P.1 R∩AX W⊆P.1 Z∩AX W:=by
  rintro p ⟨J,B⟩
  have F:p∈(yV K).space:=(T.1 R).space_eq▸(P.marked R).subset_space J
  let q:=Ai.Br K ⟨p,F⟩;have Q:q.coeff=p:=Ai.Bm K _;have C:p.support∈K.faces:=Q▸Ai.B8 K ⟨p,F⟩
  have D:p.support∈A:=zU.mpr
   ⟨qz.mpr B.2.2,C⟩
  have E:p∈AX p.support:=⟨B.1,B.2.1,uw⟩;exact⟨((U _ D)▸(show p∈P.1 R∩AX p.support from⟨J,E⟩)).1,B⟩
 exact uR (G y x L) (G x y (λ s D=>(L s D).symm))
omit [zR Y] [zJ X] in
lemma JL{V:Type*}[zJ V](S W:z V)(p:V)(C:p∈S)(B:uG S p⊆W):uG (S∩W) p=uG S p:=by
 apply uR (connectedComponentIn_mono p zb)
 exact bw.subset_connectedComponentIn
  (fJ C) (λ _ h=>⟨bv S p h,B h⟩)
end
namespace Af.A7
variable{V:Type*}[zH V][zT O V]{K:zD O V}{n:l}(Q Q':A7 K n)
lemma Qu(F:w V)(C:F∈(Q.T 0).faces)(B:F∈(Q'.T 0).faces)(W:z V)(E:Ao F∈W)(D:∀i,i<=n->Q.Z i∩W=Q'.Z i∩W):Q.AK ⟨F,C⟩=Q'.AK ⟨F,B⟩:=by
 apply l1
 ·apply(Q.FD ⟨F,C⟩ (Q'.BO ⟨F,B⟩)).mp
  exact((D _ (Q'.BO ⟨F,B⟩)).symm ▸
   (show Ao F∈Q'.Z (Q'.AK ⟨F,B⟩)∩W from
    ⟨Q'.D4 ⟨F,B⟩,E⟩)).1
 ·apply(Q'.FD ⟨F,B⟩ (Q.BO ⟨F,C⟩)).mp
  exact((D _ (Q.BO ⟨F,C⟩)) ▸
   (show Ao F∈Q.Z (Q.AK ⟨F,C⟩)∩W from
    ⟨Q.D4 ⟨F,C⟩,E⟩)).1
lemma VR(W:z V)(C:∀i,i<=n->Q.Z i∩W=Q'.Z i∩W)(i:l)(E:i<=n):Q.wt i∩W=Q'.wt i∩W:=by
 have D (A B:z V):(A\B)∩W=(A∩W)\(B∩W):=by ext p;simp;tauto
 unfold wt;rw[D,D,C i E];congr 1;unfold below
 split_ifs with U
 ·rfl
 ·exact C (i-1) (by omega)
lemma Qs(F:w V)(B:F∈(Q.T 0).faces)(C:F∈(Q'.T 0).faces)(W:z V)(G:Q.A4 ⟨F,B⟩⊆W)(E:Q'.A4 ⟨F,C⟩⊆W)(J:∀i,i<=n->Q.Z i∩W=Q'.Z i∩W):Q.A4 ⟨F,B⟩=Q'.A4 ⟨F,C⟩:=by
 have D:=Q.Qu Q' F B C W
  (G (Q.EZ ⟨F,B⟩)) J
 change uG (Q.wt (Q.AK ⟨F,B⟩)) (Ao F)=uG (Q'.wt (Q'.AK ⟨F,C⟩)) (Ao F)
 rw[←Ab.Aa.JL
  (Q.wt (Q.AK ⟨F,B⟩)) W (Ao F)
  (Q.E0 ⟨F,B⟩) G]
 rw[Q.VR Q' W J _ (Q.BO ⟨F,B⟩),D]
 exact Ab.Aa.JL
  (Q'.wt (Q'.AK ⟨F,C⟩)) W (Ao F)
  (Q'.E0 ⟨F,C⟩) E
end Af.A7
namespace Ai
open scoped Ab.Aa
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}{R:O}(o:zK Y)[o.LocallyFinite](m:o.Connected)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Av o m K n) R n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
include hK in
lemma JG(G:0<n)(E:0<=R)(x:X)(F:(Q.wc x).AI)(s:w Y)(D:Af.Ao F.1∈zA O (Aj s:z (yY Y))):(Q.wc x).A4 F⊆AX (Dp o n R s):=by
 intro v C;let p:=Br K ⟨v,Fy o m Q x F C⟩;have J:p.coeff=v:=Bm K _
 have B:v∈AX v.support:=by
  rw[←J];exact⟨p.wj,by simpa only[Jz]using p.wk,uw⟩
 exact⟨B.1,B.2.1,JH o m Q hK G E x F s D C⟩
include hK in
lemma Qt(G:0<n)(D:0<=R)(s:w Y)(N:s∈K.faces)(x:X):∀ᶠ y in nhds x,(Af.Ay ((Q.wb 0).T.1 y).wa (zA O (Aj s:z (yY Y)))).faces=(Af.Ay ((Q.wb 0).T.1 x).wa (zA O (Aj s:z (yY Y)))).faces/\∀(F:w (yY Y)) (B:F∈((Q.wb 0).T.1 x).wa.faces) (C:F∈((Q.wb 0).T.1 y).wa.faces),zA O (F:z (yY Y))⊆zA O (Aj s:z (yY Y))->(Q.wc y).A4 ⟨F,C⟩=(Q.wc x).A4 ⟨F,B⟩:=by
 let W:=AX (Dp o n R s)
 have M:∀i∈lX (n+1),∀ᶠ y in nhds x,
   (Q.wc y).Z i∩W=(Q.wc x).Z i∩W:=by
  intro i _;exact(SI (Q.wb i).P (Dp o n R s)).eventually_eq x
 filter_upwards [((Q.wb 0).T.wf (Aj s) ⟨s,N,rfl⟩).eventually_eq x,(t8 (v6 (lX (n+1)))).mpr M] with y L S
 refine⟨L,?_⟩;intro F B C J
 have E:=J (Af.Da
  (((Q.wb 0).T.1 x).wa.nonempty_of_mem_faces B))
 apply(Q.wc y).Qs (Q.wc x) F C B W
  (JG o m Q hK G D y ⟨F,C⟩ s E)
  (JG o m Q hK G D x ⟨F,B⟩ s E)
 intro i U;exact S i (Finset.mem_range.mpr (by omega))
end Ai
namespace Ae
open scoped Ab.Aa
variable{H Y:Type*}[zi H][zL H Y]
private def Ge:(yY Y)→ₗ[O]lp (λ _:Y=>O) 2:=qA O (λ y=>lp.single 2 y 1)
private lemma Oc(v:yY Y)(y:Y):Ge v y=v y:=by
 simp only[Ge,qK,qX,lp.coeFn_sum,lp.coeFn_smul,xS,Pi.smul_apply,lp.single_apply]
 simp[Pi.single_apply,uz]
lemma Up(h:H)(p:yY Y):‖push h p‖=‖p‖:=by
 change ‖Ge (push h p)‖=‖Ge p‖
 rw[lp.norm_eq_tsum_rpow (by norm_num:0<(2:jF).toReal),
  lp.norm_eq_tsum_rpow (by norm_num:0<(2:jF).toReal)]
 congr 1;simp only[Oc,FS];exact(Equiv.tsum_eq (zM h⁻¹:Y ≃ Y) (λ i=>‖p i‖^(2:jF).toReal))
def Um(h:H):(yY Y) ≃ₗᵢ[O] (yY Y) where
 __:=push h
 norm_map':=Up h
def Ul(h:H):(yY Y) ≃ₜ (yY Y):=(Um h).toHomeomorph
variable{X:Type*}[zJ X][zL H X]{K:zD O (yY Y)}{ρ:(yY Y)->(yY Y)->O}{R:O}{n:l}(Q:AF (H:=H) (X:=X) K ρ R n)
namespace AF
def EE(h:H)(x:X)(F:(Q.wc x).AI):(Q.wc (h•x)).AI:=⟨F.1.map (push h).toEmbedding,(Q.wb 0).equivariant h x F.1 F.2⟩
lemma IE(h:H)(x:X)(F:(Q.wc x).AI):Af.Ao (Q.EE h x F).1=push h (Af.Ao F.1):=Af.Xg (push h).toAffineEquiv (((Q.wb 0).T.1 x).wa.nonempty_of_mem_faces F.2)
lemma GF(h:H)(x:X)(i:l)(p:yY Y):push h p∈(Q.wc (h•x)).Z i↔p∈(Q.wc x).Z i:=by
 constructor
 ·intro C;have B:=(Q.wb i).markedEquivariant h⁻¹ (h•x) (push h p) C;change p∈(Q.wb i).P.1 x;simpa only[E5,qj]using B
 ·exact(Q.wb i).markedEquivariant h x p
lemma Ww(h:H)(x:X)(F:(Q.wc x).AI):(Q.wc (h•x)).AK (Q.EE h x F)=(Q.wc x).AK F:=by
 apply l1
 ·apply((Q.wc (h•x)).FD _ ((Q.wc x).BO F)).mp;rw[Q.IE,Q.GF];exact(Q.wc x).D4 F
 ·apply((Q.wc x).FD F ((Q.wc (h•x)).BO _)).mp;have B:=(Q.wc (h•x)).D4 (Q.EE h x F)
  rwa[Q.IE,Q.GF]at B
lemma Lw(h:H)(x:X)(i:l)(p:yY Y):push h p∈(Q.wc (h•x)).wt i↔p∈(Q.wc x).wt i:=by
 simp only[Af.A7.wt,Af.A7.below,jX,Q.GF]
 split_ifs <;> simp only[xB,Q.GF]
lemma VQ(h:H)(x:X)(i:l):push h '' (Q.wc x).wt i=(Q.wc (h•x)).wt i:=by
 ext p;constructor
 ·rintro⟨q,D,rfl⟩;exact(Q.Lw h x i q).mpr D
 ·intro C;refine⟨push h⁻¹ p,?_,?_⟩
  ·have B:=(Q.Lw h⁻¹ (h•x) i p).mpr C;simpa only[qj]using B
  ·rw[←GG,nD,Lx]
lemma Wv(h:H)(x:X)(F:(Q.wc x).AI):(Q.wc (h•x)).A4 (Q.EE h x F)=push h '' (Q.wc x).A4 F:=by
 unfold Af.A7.A4;rw[Q.Ww,Q.IE];rw[←Q.VQ h x ((Q.wc x).AK F)]
 exact((Ul h).image_connectedComponentIn
  ((Q.wc x).E0 F)).symm
end AF
end Ae
end Aa
end Ab
open intervalIntegral
namespace Ab
namespace Aa.Af
variable{V:Type*}[zH V][zT O V]{K:zD O V}{n:l}
namespace A7
variable(Q:A7 K n)
lemma QA(M:∀F∈K.faces,F.card<=n+1){i:l}(E:i<=n){H:V}(d:H∈Q.Z 0):∃S∈(Q.T i).faces,S.card=i+1/\∀F∈(Q.T 0).faces,F.card=i+1->zA O (F:z V)⊆Q.Z i->H∈F->zA O (F:z V)⊆zA O (S:z V):=by
 obtain⟨S,Y,_,_,a,_,C⟩:=Q.XC M E d;refine⟨S,Y,a,?_⟩;intro F L X R P;obtain⟨D,W⟩:=Q.Ey (x8 i) E;obtain⟨U,N,G,B⟩:=D.Fm (Q.marked i E) (W.symm▸L) R;have e:=Q.C3 M E N G
 have c:=(Q.T 0).indep L |>.card_le_card_of_subset_affineSpan
  ((zW O _).trans (B.trans (qC _)))
 have J:U.card=i+1:=by omega
 have b:U=S:=C U N (B (zW O _ P)) J;exact b▸B
lemma Rf(M:∀F∈K.faces,F.card<=n+1){i:l}(W:i<n){X:V}(U:X∈Q.Z 0){F:w V}(L:F.card=i+1)(J:X∈F)(B:w (w V))(D:∀E∈B,E∈(Q.T 0).faces/\E.card=i+2/\zA O (E:z V)⊆Q.Z (i+1)/\F⊆E):B.card<=2:=by
 obtain⟨S,_,P,N⟩:=Q.QA M (show i+1<=n by omega) U
 apply Ab.Aa.QH (Q.T 0) (S:=S) ⟨X,J⟩
 ·omega
 ·exact λ E A=>(D E A).1
 ·intro E A;obtain⟨_,R,_,C⟩:=D E A;exact⟨C,by omega⟩
 ·intro E A;obtain⟨A,R,G,C⟩:=D E A;exact(zW O _).trans (N E A (by omega) G (C J))
end A7
end Aa.Af
namespace Cm
section
variable(V:Type*)[z4 V][ud O V]
private abbrev G0:=Module.Free.ChooseBasisIndex O V
private def Ft:V→ₗ[O]lp (λ _:G0 V=>O) 2:=(qA O (λ i=>lp.single 2 i 1)).comp (rc O V).repr.toLinearMap
private lemma Pq(v:V)(i:G0 V):Ft V v i=(rc O V).repr v i:=by
 simp only[Ft,zu,bk.coe_toLinearMap,qK,qX,lp.coeFn_sum,lp.coeFn_smul,xS,Pi.smul_apply,lp.single_apply]
 simp[Pi.single_apply,uz]
private lemma Pr:zN (Ft V):=by intro v R h;apply(rc O V).repr.injective;ext i;simpa only[Pq]using vJ (λ f:lp (λ _:G0 V=>O) 2=>f i) h
private abbrev Fk:zH V:=NormedAddCommGroup.induced _ _ (Ft V) (Pr V)
private abbrev F8:letI:=Fk V;zT O V:=NormedSpace.induced O _ _ (Ft V)
end
variable{X V W:Type*}[zO X][z4 V][ud O V][z4 W][ud O W](μ:ub X)
lemma M5[up μ](f g:u9 X V):wq μ (f+g)=wq μ f+wq μ g:=by
 let:=Fk V;let:=F8 V
 simpa only[wq,SimpleFunc.integral_eq]using
  SimpleFunc.integral_add (f.integrable_of_isFiniteMeasure) (g.integrable_of_isFiniteMeasure)
lemma Jd[up μ](L:V→ₗ[O]W)(f:u9 X V):wq μ (f.map L)=L (wq μ f):=by
 let:=Fk V;let:=F8 V;let:=Fk W;let:=F8 W
 rw[wq,←SimpleFunc.integral_eq,SimpleFunc.map_integral f L f.integrable_of_isFiniteMeasure L.map_zero]
 simp only[wq,qa,z6]
lemma M8[uF μ](v:V):wq μ (SimpleFunc.const X v)=v:=by let:=Fk V;let:=F8 V;rw[wq,←SimpleFunc.integral_eq,SimpleFunc.integral_const];simp
lemma Na{Z:Type*}[zO Z](U:ub Z)(h:Z->X)(B:uj h U μ)(D:kN h)(f:u9 X V):wq U (f.comp h B.measurable)=wq μ f:=by
 have C:(f.comp h B.measurable).range=f.range:=by
  ext v;simp only[SimpleFunc.mem_range,t9];constructor
  ·rintro⟨R,rfl⟩;exact⟨h R,rfl⟩
  ·rintro⟨x,rfl⟩;obtain⟨R,rfl⟩:=D x;exact⟨R,rfl⟩
 unfold wq;rw[C];apply zX rfl;intro v _;congr 1;exact B.measureReal_preimage (f.measurableSet_fiber v).nullMeasurableSet
section
variable[zJ X][zf X][ke X]{A:Type*}
def CN(f:X->A)(B:z9 f):u9 X A where
 toFun:=f
 measurableSet_fiber' v:=(B.isClopen_fiber v).isOpen.measurableSet
 finite_range':=B.range_finite
@[simp] lemma XY (f:X->A)(B:z9 f)(x:X):CN f B x=f x:=rfl
end
variable[up μ]
lemma M7(f:u9 X yZ):wq μ f=∫x,f x∂μ:=by rw[wq,←SimpleFunc.integral_eq];exact f.integral_eq_integral f.integrable_of_isFiniteMeasure
lemma Tf(f:u9 X yZ):‖wq μ f‖<=∫x,‖f x‖∂μ:=by rw[M7];exact norm_integral_le_integral_norm _
end Cm
namespace EK
open scoped Pointwise
universe u v
variable{H:Type u}[zi H](S:uX H)
def Dt(t:H):S:=⟨(lP (jb t:H ⧸ S))⁻¹*t,QuotientGroup.leftRel_apply.mp (@Quotient.exact' _ (QuotientGroup.leftRel S) _ _ (Quotient.out_eq' _))⟩
lemma UR(q:H ⧸ S):Dt S q.out=1:=by apply z3;simp[Dt]
lemma UQ(t:H)(s:S):Dt S (t*s)=Dt S t*s:=by apply z3;simp[Dt,ma _ s.2,zd]
lemma TN(t:H):(lP (jb t:H ⧸ S))*Dt S t=t:=by simp[Dt]
variable{C:Type v}[zi C](χ:S→*C)
abbrev BL:=(H ⧸ S)->C
def encode(Z:BL S (C:=C))(t:H):C:=Z (jb t)*χ (Dt S t)
lemma Ps(Z:BL S (C:=C))(q:H ⧸ S):encode S χ Z q.out=Z q:=by simp[encode,UR]
lemma Ka(Z:BL S (C:=C))(t:H)(s:S):encode S χ Z (t*s)=encode S χ Z t*χ s:=by simp[encode,ma _ s.2,UQ,zd]
lemma J9:zN (encode S χ):=by intro Z U h;funext q;simpa only[Ps]using uk h q.out
def shift(h:H)(Z:BL S (C:=C)):BL S (C:=C):=λ q=>encode S χ Z (h⁻¹*q.out)
lemma Hw(h:H)(Z:BL S (C:=C))(t:H):encode S χ (shift S χ h Z) t=encode S χ Z (h⁻¹*t):=by
 change encode S χ Z (h⁻¹*(jb t:H ⧸ S).out)*
  χ (Dt S t)=_
 rw[←Ka,zd,TN]
lemma U8(ω:BL S (C:=C)):shift S χ 1 ω=ω:=by apply J9 S χ;funext t;simp[Hw]
lemma U6(h k:H)(Z:BL S (C:=C)):shift S χ (h*k) Z=shift S χ h (shift S χ k Z):=by apply J9 S χ;funext t;simp[Hw,zd]
lemma U7(a:S)(E:χ a≠1)(ω:BL S (C:=C)):shift S χ (a:H) ω≠ω:=by
 intro h;have B:=vJ (λ Z=>encode S χ Z (a:H)) h;rw[Hw,kL]at B;have D:=Ka S χ ω 1 a;simp only[qo]at D;rw[D]at B;exact E ((fY (a:=encode S χ ω 1)) (by simpa using B.symm))
lemma OC[zJ C][ContinuousMul C](h:H):vI (shift S χ h):=by apply bj;intro q;exact(kM _).mul vS
lemma SZ[zO C][MeasurableMul₂ C](h:H):vG (shift S χ h):=by apply Measurable.GC;intro q;exact(j3 _).mul q9
section
variable[z2 C][zO C][kd C]
def uniform:ub C:=(PMF.uniformOfFintype C).toMeasure
instance Yl:uF (uniform (C:=C)):=by
 unfold uniform
 infer_instance
lemma W8(e:C ≃ C):(uniform (C:=C)).map e=uniform:=by
 apply Measure.ext_of_singleton;intro c;rw[Measure.map_apply (fZ _) (kU c)]
 have B:e ⁻¹' {c}={e.symm c}:=by
  ext x;exact e.eq_symm_apply.symm
 rw[B]
 change(PMF.uniformOfFintype C).toMeasure {e.symm c}=(PMF.uniformOfFintype C).toMeasure {c}
 rw[PMF.toMeasure_apply_singleton _ _ (kU _),PMF.toMeasure_apply_singleton _ _ (kU _)]
 simp
def CO:ub (BL S (C:=C)):=Measure.infinitePi (λ _:H ⧸ S=>uniform (C:=C))
instance Tu:uF (CO S (C:=C)):=by
 unfold CO
 infer_instance
omit [kd C] in
lemma UG(h:H):(CO S (C:=C)).map (λ Z q=>Z (h⁻¹•q))=CO S:=by
 have B:=Measure.infinitePi_map_piCongrLeft
  (λ _:H ⧸ S=>uniform (C:=C)) (zM (β:=H ⧸ S) h)
 unfold CO;rw[←B];congr 1;funext Z q;simp[MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply]
lemma Tv(h:H):(CO S (C:=C)).map (shift S χ h)=CO S:=by
 let R:(H ⧸ S)->C:=λ q=>χ (Dt S (h⁻¹*q.out))
 have E:∀q,vG (λ c:C=>c*R q):=λ _=>fZ _
 have G:(CO S (C:=C)).map (λ Z q=>Z q*R q)=
   CO S:=by
  rw[CO,Measure.infinitePi_map_pi _ E];congr 1;funext q;exact W8 (mb (R q))
 have F:shift S χ h=(λ Z q=>Z q*R q) ∘
   (λ Z q=>Z (h⁻¹•q)):=by
  funext Z q;change Z (jb (h⁻¹*q.out))*_=Z (h⁻¹•q)*_
  rw[show(jb (h⁻¹*q.out):H ⧸ S)=h⁻¹•q from
   MulAction.Quotient.mk_smul_out S h⁻¹ q]
 have B:vG (λ Z:BL S (C:=C)=>λ q=>Z q*R q):=Measurable.GC (λ q=>(E q).comp (j3 q))
 have D:vG (λ Z:BL S (C:=C)=>λ q=>Z (h⁻¹•q)):=Measurable.GC (λ _=>j3 _)
 rw[F,←Measure.map_map B D,UG,G]
end
structure EI(a:H) where
 Color:Type u
 [group:zi Color]
 [finite:vE Color]
 value:qI a→*Color
 detects:value ⟨a,xO a⟩≠1
instance {a:H}(F:EI a):zi F.Color:=F.group
instance {a:H}(F:EI a):vE F.Color:=F.finite
lemma MD(a:H):qI (⟨a,xO a⟩:qI a)=⊤:=by apply j4;intro s _;obtain⟨j,B⟩:=ld.mp s.2;apply ld.mpr;refine⟨j,?_⟩;apply z3;exact B
def Bk(a:H)(D:a≠1):EI a:=by
 by_cases C:jA a
 ·letI:vE (qI a):=C.finite_zpowers
  exact{
      Color:=qI a
      group:=inferInstance
      finite:=inferInstance
      value:=MonoidHom.id _
      detects:=λ h=>D (vJ uo h)}
 ·letI:Infinite (qI a):=(infinite_zpowers.mpr C).to_subtype
  let e:=intEquivOfZPowersEqTop
   (⟨a,xO a⟩:qI a) (MD a)
  let f:qI a→*ULift.{u} (kf (kg 2)):=MulEquiv.ulift.symm.toMonoidHom.comp
    ((AddMonoidHom.toMultiplicative (Int.castAddHom (kg 2))).comp e.symm.toMonoidHom)
  refine{
       Color:=ULift.{u} (kf (kg 2))
       group:=inferInstance
       finite:=inferInstance
       value:=f
       detects:=?_}
  intro E;have B:=vJ (λ R:ULift (kf (kg 2))=>R.down.toAdd) E
  have F:e.symm ⟨a,xO a⟩=rd 1:=intEquivOfZPowersEqTop_symm_self (MD a)
  norm_num[f,F]at B;exact(jt:(1:kg 2)≠0) B
namespace EI
variable{a:H}(F:EI a)
instance XR:zJ F.Color:=⊥
instance XN:DiscreteTopology F.Color:=⟨rfl⟩
instance XP:zO F.Color:=⊤
instance XQ:kd F.Color:=⟨λ _=>trivial⟩
instance XM:uc F.Color:=⟨borel_eq_top_of_discrete.symm⟩
instance XO:z2 F.Color:=xn _
end EI
variable(H)
abbrev Space:=(a:{a:H // a≠1})->BL (qI a.1) (C:=(Bk a.1 a.2).Color)
instance Yi:zJ (Space H):=inferInstanceAs (zJ ((a:{a:H // a≠1})->BL (qI a.1) (C:=(Bk a.1 a.2).Color)))
instance Yg:zO (Space H):=inferInstanceAs (zO ((a:{a:H // a≠1})->BL (qI a.1) (C:=(Bk a.1 a.2).Color)))
instance Yd:zf (Space H):=inferInstanceAs (zf ((a:{a:H // a≠1})->BL (qI a.1) (C:=(Bk a.1 a.2).Color)))
instance Yh:ut (Space H):=inferInstanceAs (ut ((a:{a:H // a≠1})->BL (qI a.1) (C:=(Bk a.1 a.2).Color)))
instance Yj:qV (Space H):=inferInstanceAs (qV ((a:{a:H // a≠1})->BL (qI a.1) (C:=(Bk a.1 a.2).Color)))
instance X4[zV H](S:uX H):zV (H ⧸ S):=(QuotientGroup.mk_surjective (s:=S)).countable
instance Yc[zV H]:uc (Space H):=inferInstanceAs (uc ((a:{a:H // a≠1})->BL (qI a.1) (C:=(Bk a.1 a.2).Color)))
instance Yb:zL H (Space H) where
 smul h ω a:=shift _ (Bk a.1 a.2).value h (ω a)
 one_smul ω:=funext λ a=>U8 _ _ (ω a)
 mul_smul h k ω:=funext λ a=>U6 _ _ h k (ω a)
instance Ye:zp H (Space H) where
 continuous_const_smul h:=by
  apply bj;intro a;exact(OC _ _ h).comp (kM a)
instance Yf:zZ H (Space H):=by
 apply isCancelSMul_iff_eq_one_of_smul_eq.mpr;intro h U W;by_contra Z;let a:{a:H // a≠1}:=⟨h,Z⟩
 exact U7 _ (Bk h Z).value
  ⟨h,xO h⟩ (Bk h Z).detects (U a) (uk W a)
def E4:ub (Space H):=Measure.infinitePi (λ a:{a:H // a≠1}=>CO (qI a.1) (C:=(Bk a.1 a.2).Color))
instance X0:uF (E4 H):=by
 have:∀a:{a:H // a≠1},uF
   (CO (qI a.1) (C:=(Bk a.1 a.2).Color)):=λ a=>Tu _
 unfold E4
 infer_instance
lemma Id(h:H):uj (λ Z:Space H=>h•Z) (E4 H) (E4 H):=by
 have B:∀a:{a:H // a≠1},vG (shift (qI a.1) (Bk a.1 a.2).value h):=λ a=>SZ _ _ h
 refine⟨Measurable.GC (λ a=>(B a).comp (j3 a)),?_⟩
 change Measure.map (λ(Z:Space H) (a:{a:H // a≠1})=>
  shift _ (Bk a.1 a.2).value h (Z a)) _=_
 rw[E4,Measure.infinitePi_map_pi _ B];congr 1;funext a;exact Tv _ _ h
end EK
namespace Aa
open scoped Ab.Aa
section
variable{Y:Type*}
def Cy(s:w Y):yX Y:=∑y∈s,z8 y (s.card:yZ)⁻¹
lemma W7(s:w Y)(C:s.Nonempty):(Cy s).sum (λ _ c=>c)=1:=by
 have B:(qA yZ (λ _:Y=>(1:yZ))) (Cy s)=1:=by
  simp[Cy,Nat.ne_of_gt C.card_pos]
 simpa only[qK,zl,vK]using B
lemma W6(s:w Y){Z:Type*}(e:Y ≃ Z):Cy (s.map e.toEmbedding)=qH (R:=yZ) e (Cy s):=by simp only[Cy,kK,Finset.card_map,qa];apply zX rfl;intro y _;exact(r7 (R:=yZ) e y _).symm
lemma Wc{H:Type*}[zi H][zL H Y](h:H)(U:z (yY Y)):Fa (Ae.push h '' U)=(λ y=>h•y) '' Fa U:=by
 ext y;constructor
 ·rintro⟨p,⟨q,C,rfl⟩,D⟩;refine⟨h⁻¹•y,⟨q,C,?_⟩,jn h y⟩;simpa only[qB,Ae.FS]using D
 ·rintro⟨R,⟨p,B,E⟩,rfl⟩;refine⟨Ae.push h p,⟨p,B,rfl⟩,?_⟩;simpa only[qB,Ae.FS,qj]using E
variable{H X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}{R:O}(o:zK Y)[o.LocallyFinite](m:o.Connected)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Ai.Av o m K n) R n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(hn:0<n)(hR:0<=R)
lemma JE(x:X)(F:(Q.wc x).AI):(EP o m Q hK hn hR x F).Nonempty:=by obtain⟨y,B⟩:=Ob o m Q x F;exact⟨y,(GB o m Q hK hn hR x F y).mpr B⟩
lemma Od(h:H)(x:X)(F:(Q.wc x).AI):EP o m Q hK hn hR (h•x) (Q.EE h x F)=(EP o m Q hK hn hR x F).map (zM h).toEmbedding:=by ext y;simp only[GB,q1,mc,md];rw[Q.Wv,Wc];rfl
def DG(x:X)(F:(Q.wc x).AI):yX Y:=Cy (EP o m Q hK hn hR x F)
lemma Og(x:X)(F:(Q.wc x).AI):(DG o m Q hK hn hR x F).sum (λ _ c=>c)=1:=W7 _ (JE o m Q hK hn hR x F)
lemma Oe(h:H)(x:X)(F:(Q.wc x).AI):DG o m Q hK hn hR (h•x) (Q.EE h x F)=qH (R:=yZ) (zM h) (DG o m Q hK hn hR x F):=by unfold DG;rw[Od,W6]
lemma JF(x y:X)(F:(Q.wc x).AI)(G:(Q.wc y).AI)(h:(Q.wc x).A4 F=(Q.wc y).A4 G):DG o m Q hK hn hR x F=DG o m Q hK hn hR y G:=by unfold DG;congr 1;ext J;simp only[GB,h]
end
variable{H Y X:Type*}[zi H][zL H Y][zR Y][zJ X][zL H X]{K:zG Y}{n:l}{R:O}(o:zK Y)[o.LocallyFinite](m:o.Connected)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Ai.Av o m K n) R n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(hn:0<n)(hR:0<=R)(y₀:Y)
def BP(x:X)(F:w (yY Y)):yX Y:=if Z:F∈((Q.wb 0).T.1 x).wa.faces then DG o m Q hK hn hR x ⟨F,Z⟩ else z8 y₀ 1
lemma Qz(x:X)(F:w (yY Y)):(BP o m Q hK hn hR y₀ x F).sum (λ _ c=>c)=1:=by
 unfold BP
 split_ifs
 ·exact Og o m Q hK hn hR x _
 ·simp
lemma Fz(x:X)(F:(Q.wc x).AI):BP o m Q hK hn hR y₀ x F.1=DG o m Q hK hn hR x F:=by
 unfold BP;have B:F.1∈((Q.wb 0).T.1 x).wa.faces:=F.2;rw[B2 B];rfl
lemma Qx(h:H)(x:X)(F:(Q.wc x).AI):BP o m Q hK hn hR y₀ (h•x) (F.1.map (Ae.push h).toEmbedding)=qH (R:=yZ) (zM h) (BP o m Q hK hn hR y₀ x F.1):=by change BP o m Q hK hn hR y₀ (h•x) (Q.EE h x F).1=_;rw[Fz,Fz,Oe]
lemma Qy(x:X)(F G:(Q.wc x).AI)(C:F.1⊆G.1)(B:(Q.wc x).AK F=(Q.wc x).AK G):BP o m Q hK hn hR y₀ x F.1=BP o m Q hK hn hR y₀ x G.1:=by
 rw[Fz,Fz]
 exact JF o m Q hK hn hR x x F G
  ((Q.wc x).Qr F G C B)
lemma Qw(s:w Y)(E:s∈K.faces)(x:X):∀ᶠ y in nhds x,(Af.Ay ((Q.wb 0).T.1 y).wa (zA O (Aj s:z (yY Y)))).faces=(Af.Ay ((Q.wb 0).T.1 x).wa (zA O (Aj s:z (yY Y)))).faces/\∀F∈(Af.Ay ((Q.wb 0).T.1 x).wa (zA O (Aj s:z (yY Y)))).faces,BP o m Q hK hn hR y₀ y F=BP o m Q hK hn hR y₀ x F:=by
 filter_upwards [Ai.Qt o m Q hK hn hR s E x] with y D;refine⟨D.1,?_⟩;intro F B
 have C:F∈(Af.Ay ((Q.wb 0).T.1 y).wa
   (zA O (Aj s:z (yY Y)))).faces:=D.1.symm▸B
 change F∈((Q.wb 0).T.1 x).wa.faces/\_ at B;change F∈((Q.wb 0).T.1 y).wa.faces/\_ at C;rw[BP,BP,B2 B.1,B2 C.1]
 exact JF o m Q hK hn hR y x ⟨F,C.1⟩ ⟨F,B.1⟩
  (D.2 F B.1 C.1 (qL B.2 (zc O _)))
end Aa
namespace CX
open scoped Ab.Aa
open Aa Aq At Bj BA
variable{Y:Type*}[zQ Y][zQ (yY Y)]{K:zG Y}(T:Af.Bw (yV K))
omit [zQ (yY Y)] in
lemma Hi{k:l}(v:vB k->Y)(B:zN v)(j:vB k):wL v (z8 (v j) 1)=Pi.single j 1:=by ext i;simp[NW,xQ,Pi.single_apply,B.eq_iff,uz]
omit [zQ (yY Y)] in
lemma HV(s:w Y)(B:s∈K.faces):(BU T s).space=zA O (Aj s:z (yY Y)):=by
 rw[BU,Af.FX _ _
  (T.we (Aj s) ⟨s,B,rfl⟩),T.space_eq]
 exact kx.mpr
  ((yV K).convexHull_subset_space ⟨s,B,rfl⟩)
lemma EB(k:l)(v:vB (k+1)->Y)(B:zE.image v∈K.faces):D9 T (k+1) (wp (k+1) v)=chain (faces (BU T (zE.image v)) (D3 T _ B) (k+1)) (wL v):=by rw[Iz,Dx,B2 B]
omit [zQ (yY Y)] in
lemma GM{k:l}(v:vB k->Y):(Aj (zE.image v):z (yY Y))=zr (λ i=>z8 (v i) (1:O)):=by
 ext p
 simp only[Aj,za,v1,la,rB,t9]
 constructor
 ·rintro⟨y,⟨i,rfl⟩,rfl⟩;exact⟨i,rfl⟩
 ·rintro⟨i,rfl⟩;exact⟨v i,⟨i,rfl⟩,rfl⟩
omit [zQ (yY Y)] in
lemma Su{k:l}(v:vB (k+1)->Y)(B:zN v)(i:vB (k+1)):Aa.Af.Ay (BU T (zE.image v)) {p|wL v p i=0}=BU T (zE.image (λ j=>v (i.succAbove j))):=by
 apply Geometry.SimplicialComplex.ext;ext s
 change(s∈T.wa.faces/\(s:z (yY Y))⊆
   zA O (Aj (zE.image v):z (yY Y)))/\(s:z (yY Y))⊆{p|wL v p i=0}↔s∈T.wa.faces/\(s:z (yY Y))⊆zA O
    (Aj (zE.image (λ j=>v (i.succAbove j))):z (yY Y))
 rw[GM,GM]
 rw[←TR (λ j=>z8 (v j) (1:O)) (wL v)
  (Hi v B) i,Set.subset_inter_iff]
 tauto
lemma VT(k:l)(v:vB (k+1)->Y)
  (B:zE.image v∈K.faces):d k (D9 T (k+1) (wp (k+1) v))=
   D9 T k (d k (wp (k+1) v)):=by
 by_cases C:zN v
 swap
 ·rw[EH _ C,qs,qs,qs,qs]
 cases k with
 | zero=>
  rw[EB T 0 v B]
  have F:(BU T (zE.image v)).space=
    {z8 (v 0) (1:O)}:=by
   rw[HV T _ B,GM]
   have G:zr (λ i:vB 1=>z8 (v i) (1:O))=
     {z8 (v 0) (1:O)}:=by simp
   rw[G,convexHull_singleton]
  rw[M2 _ _ _ F _ (by
   simpa only[Pi.single_eq_same]using uk (Hi v C 0) 0)]
  change wp 0 (u6:vB 0->(yY Y))=ws 0 (λ y:Y=>z8 y (1:O)) (d 0 (wp 1 v))
  rw[Dl]
  change _=ws 0 _ (∑i:vB 1,(-1:yZ)^i.1•
   wp 0 (λ j=>v (i.succAbove j)))
  rw[l9];simp only[k6,bP,qv,Ch];congr 1;exact jx _ _
 | succ k=>
  rw[EB T (k+1) v B]
  let R:vB (k+2) ↪ (yY Y):=⟨λ i=>z8 (v i) 1,
   (k4 (by norm_num:(1:O)≠0)).comp C⟩
  have J:zr R=(Aj (zE.image v):z (yY Y)):=(GM v).symm
  rw[Nu _ _ _ R J (HV T _ B)
   (wL v) (Hi v C),Dl,qa]
  apply zX rfl;intro i _;rw[z6];congr 1
  have E:zE.image (λ j=>v (i.succAbove j))⊆zE.image v:=by
   intro y L;obtain⟨j,_,rfl⟩:=zS.mp L;exact zS.mpr ⟨i.succAbove j,qE _,rfl⟩
  have D:=(K.isRelLowerSet_faces B).2 E
   (q3.mpr zs)
  rw[EB T k _ D];congr 2;exact Su T v C i
end CX
namespace BT
open Aq At
variable{V W Y Z:Type*}[zQ V][zQ W][zQ Y]
lemma Sc(b:w V->yX Y)(c:w W->Z→₀ yZ)
  (f:V->W) (g:Y->Z) (s:w V)
  (B:∀t:w V,t⊆s->t.Nonempty->c (t.image f)=Dy g (b t))
  (n:l) (v:vB n->V) (D:∀i,v i∈s):ws n g (A5 b n (wp n v))=
   A5 c n (wp n (f∘v)):=by
 induction n with
 | zero=>
  simp only[Gw,Ch];congr 1;exact funext λ i=>u6 i
 | succ n U=>
  rw[Gu,Gu,qa]
  have C:zE.image v⊆s:=by
   intro y F;obtain⟨i,_,rfl⟩:=zS.mp F;exact D i
  have E:=B _ C (q3.mpr zs);rw[←xE,E];apply zX rfl;intro i _;rw[z6,LH,U (λ j=>v (i.succAbove j)) (λ j=>D (i.succAbove j))];rfl
end BT
namespace Aa
open scoped Ab.Aa
open Aq At Bj BT CX
variable{H Y X:Type*}[zi H][zL H Y][zQ Y][zQ (yY Y)][zJ X][zL H X]{K:zG Y}{n:l}{R:O}(o:zK Y)[o.LocallyFinite](m:o.Connected)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Ai.Av o m K n) R n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(hn:0<n)(hR:0<=R)(y₀:Y)
def By(x:X)(k:l):Ah Y k→ₗ[yZ]Ah Y k:=(A5 (BP o m Q hK hn hR y₀ x) k).comp (D9 ((Q.wb 0).T.1 x) k)
lemma GS(x:X):By o m Q hK hn hR y₀ x 0=uW:=by
 apply C5;intro v
 change A5 (BP o m Q hK hn hR y₀ x) 0
  (ws 0 (λ y:Y=>z8 y (1:O)) (wp 0 v))=wp 0 v
 rw[Ch,Gw];congr 1;exact jx _ _
lemma VD(x:X)(k:l)(v:vB (k+1)->Y)(B:zE.image v∈K.faces):d k (By o m Q hK hn hR y₀ x (k+1) (wp (k+1) v))=By o m Q hK hn hR y₀ x k (d k (wp (k+1) v)):=by
 unfold By;simp only[zu]
 rw[R9 _ (λ s _=>by
  simpa only[AD.wm,qK,zl,vK]
   using Qz o m Q hK hn hR y₀ x s),VT _ k v B]
def AY(K:zG Y):At.Complex Y where
 faces:=ua ∅ K.faces
 empty_mem:=kt _ _
 down_closed:=by
  intro s t B D;by_cases C:t.Nonempty
  ·rcases B with rfl|B
   ·exact uy (C.ne_empty (Finset.subset_empty.mp D))
   ·exact lf _ ((K.isRelLowerSet_faces B).2 D C)
  ·exact vd.mpr (Or.inl (qS.mp C))
lemma VC(x:X)(k:l)(c:Ah Y (k+1))
  (B:c∈(AY K).AA (k+1)):d k (By o m Q hK hn hR y₀ x (k+1) c)=
   By o m Q hK hn hR y₀ x k (d k c):=by
 induction B using qO with
 | mem c B=>
  obtain⟨v,C,rfl⟩:=B
  have D:zE.image v∈K.faces:=by
   rcases C with C|C
   ·exact uy ((q3.mpr zs).ne_empty C)
   ·exact C
  exact VD o m Q hK hn hR y₀ x k v D
 | zero=>simp
 | add c e _ _ B Z=>simp only[qb,B,Z]
 | smul a c _ B=>simp only[z6,B]
lemma VE(k:l)(v:vB (k+1)->Y)(B:zE.image v∈K.faces):z9 (λ x=>By o m Q hK hn hR y₀ x (k+1) (wp (k+1) v)):=by
 rw[jW];intro x;filter_upwards [Qw o m Q hK hn hR y₀ _ B x] with y D;unfold By;simp only[zu,EB _ _ _ B]
 have F:faces (BU ((Q.wb 0).T.1 y) (zE.image v))
   (D3 _ _ B) (k+1)=faces (BU ((Q.wb 0).T.1 x) (zE.image v))
   (D3 _ _ B) (k+1):=by
  ext s;simp only[BV];exact lu.mp D.1 s.1
 rw[F];simp only[chain,qa];apply zX rfl;intro s C;simp only[z6,Co];congr 1;apply Sb _ _ s.1
 ·intro t E G;apply D.2 t
  exact(BU ((Q.wb 0).T.1 x) (zE.image v)).down_closed
   ((BV _ _ _ s).mp C) E G
 ·exact λ i=>BA.DS s i
lemma L2(k:l)(c:Ah Y k):z9
  (λ x=>By o m Q hK hn hR y₀ x k c):=by
 have C:c∈qk yZ (zr (wp (Y:=Y) k)):=by
  rw[L1];trivial
 induction C using qO with
 | mem c C=>
  obtain⟨v,rfl⟩:=C;cases k with
  | zero=>
   have B:(λ x=>By o m Q hK hn hR y₀ x 0 (wp 0 v))=
     re X (wp 0 v):=by funext x;rw[GS];rfl
   rw[B];exact kh _
  | succ k=>
   by_cases D:zE.image v∈K.faces
   ·exact VE o m Q hK hn hR y₀ k v D
   ·have E:∀x,By o m Q hK hn hR y₀ x (k+1) (wp (k+1) v)=0:=by
     intro x
     simp only[By,zu,Iz,Dx,Po D,qs]
    have B:(λ x=>By o m Q hK hn hR y₀ x (k+1) (wp (k+1) v))=re X (0:Ah Y (k+1)):=funext E
    rw[B];exact kh _
 | zero=>
  have B:(λ x=>By o m Q hK hn hR y₀ x k 0)=re X (0:Ah Y k):=funext (λ _=>qs _)
  rw[B];exact kh _
 | add a b _ _ Z U=>simpa only[qb]using Z.comp₂ U (·+·)
 | smul r a _ Z=>simpa only[z6,qr]using Z.comp (r•·)
end Aa
namespace CX
open scoped Ab.Aa
open Aa Aq At Bj BA Aa.Ae
variable{H Y X:Type*}[zi H][zL H Y][zQ Y][zQ (yY Y)][zJ X][zL H X]{K:zG Y}(P:AB (H:=H) (X:=X) (yV K))
omit [zQ (yY Y)] in
lemma TI(h:H)(s:w Y):zA O (Aj (s.map (zM h).toEmbedding):z (yY Y))=push h '' zA O (Aj s:z (yY Y)):=by rw[LW];exact((push h).toLinearMap.image_convexHull _).symm
omit [zQ (yY Y)] in
lemma KU(h:H)(x:X)(s:w Y)(F:w (yY Y))(B:F∈(BU (P.T.1 x) s).faces):F.map (push h).toEmbedding∈(BU (P.T.1 (h•x)) (s.map (zM h).toEmbedding)).faces:=by refine⟨P.equivariant h x F B.1,?_⟩;rw[TI];intro p C;obtain⟨q,D,rfl⟩:=q1.mp C;exact⟨q,B.2 D,rfl⟩
omit [zQ Y] [zQ (yY Y)] in
lemma SB(h:H)(F:w (yY Y)):(F.map (push h).toEmbedding).map (push h⁻¹).toEmbedding=F:=by
 rw[me]
 have B:(push h).toEmbedding.trans (push h⁻¹).toEmbedding=mf (yY Y):=mg (E5 (Y:=Y) h)
 rw[B,mh]
omit [zQ Y] [zQ (yY Y)] in
lemma SA(h:H)(s:w Y):(s.map (zM h).toEmbedding).map (zM h⁻¹).toEmbedding=s:=by
 rw[me]
 have B:(zM h).toEmbedding.trans (zM h⁻¹).toEmbedding=mf Y:=mg (λ y:Y=>qj h y)
 rw[B,mh]
omit [zQ (yY Y)] in
lemma Sv(h:H)(x:X)(s:w Y)(G:s∈K.faces)(J:s.map (zM h).toEmbedding∈K.faces)(k:l):(faces (BU (P.T.1 x) s) (D3 _ _ G) k).map (F1 (push h).toEmbedding k)=faces (BU (P.T.1 (h•x)) (s.map (zM h).toEmbedding)) (D3 _ _ J) k:=by
 ext F;rw[q1,BV];constructor
 ·rintro⟨E,B,rfl⟩;exact KU P h x s E.1 ((BV _ _ _ E).mp B)
 ·intro C;refine⟨⟨F.1.map (push h⁻¹).toEmbedding,by simp⟩,?_,?_⟩
  ·rw[BV]
   have D:=KU P h⁻¹ (h•x) (s.map (zM h).toEmbedding)
    F.1 C
   simpa only[SA,qj]using D
  ·apply z3;change(F.1.map (push h⁻¹).toEmbedding).map (push h).toEmbedding=F.1;simpa only[j8]using SB (Y:=Y) h⁻¹ F.1
lemma VU(h:H)(x:X)(k:l)(v:vB (k+1)->Y)
  (B:zE.image v∈K.faces)
  (E:(zE.image v).map (zM h).toEmbedding∈K.faces):ws (k+1) (push h) (D9 (P.T.1 x) (k+1) (wp (k+1) v))=
   D9 (P.T.1 (h•x)) (k+1) (wp (k+1) (λ i=>h•v i)):=by
 have D:zE.image (λ i=>h•v i)=
   (zE.image v).map (zM h).toEmbedding:=by
  simp only[jR,xE,qr,mc,md]
 have C:zE.image (λ i=>h•v i)∈K.faces:=D.symm▸E;rw[EB _ _ _ B,EB _ _ _ C]
 calc
  _=chain ((faces (BU (P.T.1 x) (zE.image v))
    (D3 _ _ B) (k+1)).map (F1 (push h).toEmbedding (k+1)))
    (wL (λ i=>h•v i)):=by
   exact NT _ _ (wL (λ i=>h•v i)) (push h).toEmbedding (by
    intro p;ext i;change(push h p) (h•v i)=p (v i);rw[FS,qj])
  _=_:=by
   congr 1;simpa only[D]using Sv P h x (zE.image v) B E (k+1)
end CX
namespace Aa
open scoped Ab.Aa
open Aq At Bj BT CX
variable{H Y X:Type*}[zi H][zL H Y][zQ Y][zQ (yY Y)][zJ X][zL H X]{K:zG Y}{n:l}{R:O}(o:zK Y)[o.LocallyFinite](m:o.Connected)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Ai.Av o m K n) R n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(hn:0<n)(hR:0<=R)(y₀:Y)
omit [zQ (yY Y)] [zQ Y] in
lemma Xd(h:H)(b:yX Y):Dy (λ y=>h•y) b=qH (R:=yZ) (zM h) b:=by ext y;change xc (zM h) b y=_;rw[k5];rfl
lemma VG(h:H)(x:X)(k:l)(v:vB (k+1)->Y)
  (E:zE.image v∈K.faces)
  (J:(zE.image v).map (zM h).toEmbedding∈K.faces):ws (k+1) (λ y=>h•y)
    (By o m Q hK hn hR y₀ x (k+1) (wp (k+1) v))=By o m Q hK hn hR y₀ (h•x) (k+1)
    (wp (k+1) (λ i=>h•v i)):=by
 unfold By;simp only[zu];rw[←VU (Q.wb 0) h x k v E J,EB _ _ _ E];simp only[chain,qa];apply zX rfl;intro F G;simp only[z6,Co,Ch];congr 1;apply Sc _ _ _ _ F.1
 ·intro t B D
  have C:t∈((Q.wb 0).T.1 x).wa.faces:=((Q.wb 0).T.1 x).wa.down_closed
    ((BV _ _ _ F).mp G).1 B D
  rw[Xd]
  calc
   _=BP o m Q hK hn hR y₀ (h•x)
     (t.map (Ae.push h).toEmbedding):=by
    apply vJ (BP o m Q hK hn hR y₀ (h•x));ext p;simp only[zS,q1];rfl
   _=_:=Qx o m Q hK hn hR y₀ h x ⟨t,C⟩
 ·exact λ i=>BA.DS F i
lemma VF
  (F:(AY K).Cn (H:=H))
  (h:H) (x:X) (k:l) (c:Ah Y k)
  (B:c∈(AY K).AA k):ws k (λ y=>h•y) (By o m Q hK hn hR y₀ x k c)=
   By o m Q hK hn hR y₀ (h•x) k (ws k (λ y=>h•y) c):=by
 induction B using qO with
 | mem c B=>
  obtain⟨v,D,rfl⟩:=B;cases k with
  | zero=>rw[GS,GS];rfl
  | succ k=>
   have E:zE.image v∈K.faces:=by
    rcases D with D|D
    ·exact uy ((q3.mpr zs).ne_empty D)
    ·exact D
   rw[Ch];apply VG o m Q hK hn hR y₀ h x k v E;have C:=F h (zE.image v) (lf ∅ E);rcases C with C|C
   ·exact uy ((q3.mpr (q3.mpr
     zs)).ne_empty C)
   ·convert C using 1;ext y;simp only[zS,q1];rfl
 | zero=>simp
 | add c d _ _ B Z=>simp only[qb,B,Z]
 | smul a c _ B=>simp only[z6,B]
end Aa
namespace Cm
variable{X V W Z:Type*}[zJ X][zf X][zO X][ke X][z4 V][ud yZ V][z4 W][ud yZ W][z4 Z][ud yZ Z](μ:ub X)[up μ]
def HW(F:X->V→ₗ[yZ]W)
  (B:∀v,z9 (λ x=>F x v)):V→ₗ[yZ]W where
 toFun v:=wq μ (CN _ (B v))
 map_add' a b:=by
  have C:CN (λ x=>F x (a+b)) (B (a+b))=
    CN (λ x=>F x a) (B a)+CN (λ x=>F x b) (B b):=by
   ext x;exact qb (F x) a b
  rw[C,M5]
 map_smul' r v:=by
  let L:W→ₗ[O]W:=(r•(uW:W→ₗ[yZ]W)).restrictScalars O
  have C:CN (λ x=>F x (r•v)) (B (r•v))=
    (CN (λ x=>F x v) (B v)).map L:=by
   ext x;exact z6 (F x) r v
  rw[C,Jd];rfl
lemma HX(F:X->V→ₗ[yZ]W)(B:∀v,z9 (λ x=>F x v))(L:W→ₗ[yZ]Z)(v:V):L (HW μ F B v)=wq μ ((CN (λ x=>F x v) (B v)).map L):=(Jd μ (L.restrictScalars O) _).symm
lemma Sw[uF μ](F:V→ₗ[yZ]W)(v:V):HW μ (λ _=>F) (λ v=>kh (F v)) v=F v:=by
 change wq μ (CN _ _)=F v
 have B:CN (λ _:X=>F v) (kh (F v))=
   SimpleFunc.const X (F v):=by ext;rfl
 rw[B,M8]
end Cm
namespace Aa
open scoped Ab.Aa
open Aq At Bj BT CX Cm
variable{H Y X:Type*}[zi H][zL H Y][zQ Y][zQ (yY Y)][zJ X][zL H X][zf X][zO X][ke X]{K:zG Y}{n:l}{R:O}(o:zK Y)[o.LocallyFinite](m:o.Connected)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Ai.Av o m K n) R n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(hn:0<n)(hR:0<=R)(y₀:Y)(μ:ub X)[uF μ]
def CE(k:l):Ah Y k→ₗ[yZ]Ah Y k:=HW μ (λ x=>By o m Q hK hn hR y₀ x k) (L2 o m Q hK hn hR y₀ k)
lemma Nf(c:Ah Y 0):CE o m Q hK hn hR y₀ μ 0 c=c:=by
 unfold CE
 simp_rw [GS]
 exact Sw μ uW c
lemma Nc(k:l)(c:Ah Y (k+1))(B:c∈(AY K).AA (k+1)):d k (CE o m Q hK hn hR y₀ μ (k+1) c)=CE o m Q hK hn hR y₀ μ k (d k c):=by unfold CE;rw[HX];apply vJ (Cm.wq μ);apply SimpleFunc.ext;intro x;exact VC o m Q hK hn hR y₀ x k c B
lemma Nd (C:(AY K).Cn (H:=H))(B:∀h:H,uj (λ x:X=>h•x) μ μ)(h:H)(k:l)(c:Ah Y k)(D:c∈(AY K).AA k):ws k (λ y=>h•y) (CE o m Q hK hn hR y₀ μ k c)=CE o m Q hK hn hR y₀ μ k (ws k (λ y=>h•y) c):=by
 unfold CE;rw[HX]
 let f:=CN
  (λ x=>By o m Q hK hn hR y₀ x k (ws k (λ y=>h•y) c))
  (L2 o m Q hK hn hR y₀ k _)
 change Cm.wq μ _=Cm.wq μ f
 rw[←Na μ μ (λ x:X=>h•x) (B h)
  (MulAction.bijective h).surjective f]
 apply vJ (Cm.wq μ);apply SimpleFunc.ext;intro x;exact VF o m Q hK hn hR y₀ C h x k c D
end Aa
namespace BT
section
section
open Aq At BA
section
variable{V Y:Type*}[zQ V]
lemma On(k:l)(b:yX Y)(c:Ah Y k):wr (k+1) b (wr k b c)=0:=by apply z3;change vk yZ b*(vk yZ b*(c:AD.Algebra Y))=0;rw[←zd,ki,vO]
lemma Xj{k:l}(s:zP V k):zE.image (vertices s)=s.1:=by apply jQ;simpa only[za,v1,la]using Fb s
lemma HQ(b:w V->yX Y)(k:l)(s:zP V (k+1)):A5 b (k+1) (basis (k+1) s)=wr k (b s.1) (∑i:vB (k+1),(-1:yZ)^i.1•A5 b k (basis k (AM s i))):=by
 rw[Co,Gv,Xj,←Co,Jm,qa]
 simp only[z6]
def DZ(b:w V->yX Y)(Z:w V->l):∀k,zP V (k+1)->Ah Y (k+1)
 | 0,s=>if Z s.1=0 then A5 b 1 (basis 1 s) else 0
 | k+1,s=>if Z s.1=k+1 then wr (k+1) (b s.1)
   (∑i:vB (k+2),(-1:yZ)^i.1•DZ b Z k (AM s i)) else 0
def Bl(Z:w V->l):∀k,zP V (k+1)->l
 | 0,s=>if Z s.1=0 then 1 else 0
 | k+1,s=>if Z s.1=k+1 then ∑i:vB (k+2),Bl Z k (AM s i) else 0
lemma Sa(b:w V->yX Y)(Z:w V->l)
  (P:z (w V))
  (N:∀s∈P,∀t⊆s,t.Nonempty->t∈P)
  (L:∀s∈P,s.card<=Z s+1)
  (M:∀s∈P,∀t∈P,t⊆s->Z t<=Z s)
  (U:∀s∈P,∀t∈P,t⊆s->Z t=Z s->b t=b s)
  (k:l) (s:zP V (k+1)) (G:s.1∈P) (B:Z s.1=k):
  A5 b (k+1) (basis (k+1) s)=DZ b Z k s:=by
 induction k with
 | zero=>simp only[DZ,B,xN]
 | succ k W=>
  rw[DZ,Do B,HQ,qa,qa];apply zX rfl;intro i _;rw[z6,z6];congr 1;have F:(AM s i).1⊆s.1:=va _ _
  have E:(AM s i).1∈P:=N s.1 G _ F
   (xM.mp (by rw[(AM s i).2];omega))
  have D:=L _ E;rw[(AM s i).2]at D;have C:=M s.1 G _ E F;rw[B]at C;by_cases J:Z (AM s i).1=k
  ·rw[W (AM s i) E J]
  ·have K:Z (AM s i).1=k+1:=by omega
   have Q:=U s.1 G _ E F (K.trans B.symm);rw[HQ,Q,On];cases k <;> simp only[DZ,EW J,qs]
end
variable{V:Type*}[zQ V]
lemma Pv{k:l}(s:zP V (k+1)):zN (AM s):=by intro i j B;apply(vertices s).injective;exact(Finset.erase_inj s.1 (DS s i)).mp (vJ uo B)
lemma QM(Z:w V->l)(k:l)(s:zP V (k+1))(B:Z s.1≠k):Bl Z k s=0:=by cases k <;> simp only[Bl,EW B]
lemma QN(Z:w V->l)(k:l)(s:zP V (k+1))(B:0<Bl Z k s):Z s.1=k:=by by_contra h;rw[QM Z k s h]at B;exact Nat.lt_irrefl 0 B
lemma VY(k:l)(A:w (zP V (k+2)))
  (B:w (zP V (k+1)))
  (C:∀s∈A,∀i,AM s i∈B) (R:zP V (k+1)->l):∑s∈A,∑i:vB (k+2),R (AM s i)=
   ∑t∈B,(D0 A t).card*R t:=by
 rw[←tX A zE (λ p=>R (AM p.1 p.2))]
 symm
 calc
  _=∑t∈B,∑p∈D0 A t,R (AM p.1 p.2):=by
   apply zX rfl;intro t _
   rw[←Finset.sum_const_nat (s:=D0 A t)
    (f:=λ p=>R (AM p.1 p.2)) (λ p Z=>vJ R (zU.mp Z).2)]
  _=_:=mi
   (λ p Z=>C p.1 (v7.mp Z).1 p.2) _
lemma RN(k:l)(A:w (zP V (k+2)))(t:zP V (k+1)):(D0 A t).card<=(A.filter (λ s=>t.1⊆s.1)).card:=by
 apply mj (λ p=>p.1)
 ·intro p B;obtain⟨B,C⟩:=zU.mp B;refine zU.mpr ⟨(v7.mp B).1,?_⟩;rw[←C];exact va _ _
 ·intro p B q D C;apply Prod.ext C;obtain⟨_,B⟩:=zU.mp B;obtain⟨_,D⟩:=zU.mp D;apply Pv q.1;simpa only[C]using B.trans D.symm
lemma QO(Z:w V->l)(k:l)(A:w (zP V (k+2)))(B:w (zP V (k+1)))(C:∀s∈A,∀i,AM s i∈B)(D:∀t∈B,0<Bl Z k t->((A.filter (λ s=>Z s.1=k+1)).filter (λ s=>t.1⊆s.1)).card<=2):∑s∈A,Bl Z (k+1) s<=2*∑t∈B,Bl Z k t:=by
 have E:(∑s∈A,Bl Z (k+1) s)=
   ∑s∈A.filter (λ s=>Z s.1=k+1),∑i:vB (k+2),Bl Z k (AM s i):=by
  simp only[Bl,l6]
 rw[E,VY k _ B (λ s U=>C s (zU.mp U).1),qi]
 apply qQ;intro t F;by_cases G:0<Bl Z k t
 ·exact vn _ ((RN k _ t).trans (D t F G))
 ·have J:Bl Z k t=0:=by omega
  simp only[J,x7,jM]
end
section
open BA Bj Aa
variable{V:Type*}[zH V][zT O V][zQ V]{K:zD O V}{n:l}
namespace Bt
variable(Q:Af.A7 K n)
def level(s:w V):l:=if Z:s∈(Q.T 0).faces then Q.AK ⟨s,Z⟩ else 0
omit [zQ V] in
lemma DO(s:w V)(B:s∈(Q.T 0).faces):level Q s=Q.AK ⟨s,B⟩:=B2 B
lemma OV(k:l)(s:zP V (k+1))
  (F:s.1∈(Q.T 0).faces) (B:0<Bl (level Q) k s):
  ∃R∈s.1,R∈Q.Z 0:=by
 induction k with
 | zero=>
  obtain⟨R,C⟩:=v9.mp s.2;have D:=QN (level Q) 0 s B;rw[DO Q s.1 F]at D;have E:=Q.D4 ⟨s.1,F⟩;rw[D,C]at E;simp only[Af.Ao,ml,jv,bi,l8,qv]at E;exact⟨R,C.symm▸xs R,E⟩
 | succ k U=>
  rw[Bl]at B
  split_ifs at B with D
  ·obtain⟨i,_,K⟩:=Finset.sum_pos_iff.mp B
   have G:(AM s i).1∈(Q.T 0).faces:=(Q.T 0).down_closed F (va _ _)
     (xM.mp (by rw[(AM s i).2];omega))
   obtain⟨R,C,J⟩:=U (AM s i) G K;exact⟨R,va _ _ C,J⟩
  ·omega
lemma Sm(L:zD O V)(B:L.faces.Finite)(k:l)(s:zP V (k+2))(C:s∈faces L B (k+2))(i:vB (k+2)):AM s i∈faces L B (k+1):=by
 rw[BV]at C ⊢
 exact L.down_closed C (va _ _)
  (xM.mp (by rw[(AM s i).2];omega))
lemma OX(R:∀s∈K.faces,s.card<=n+1)(L:zD O V)(C:L.faces.Finite)(J:L.faces⊆(Q.T 0).faces)(k:l)(U:k<n):∑s∈faces L C (k+2),Bl (level Q) (k+1) s<=2*∑t∈faces L C (k+1),Bl (level Q) k t:=by
 apply QO (level Q) k _ _ (Sm L C k);intro t X W;obtain⟨H,G,Y⟩:=OV Q k t (J ((BV L C _ t).mp X)) W;let B:=((faces L C (k+2)).filter (λ s=>level Q s.1=k+1)).filter (λ s=>t.1⊆s.1)
 have S:(B.image uo).card<=2:=by
  apply Q.Rf R U Y t.2 G;intro E P;obtain⟨s,D,rfl⟩:=zS.mp P;obtain⟨D,N⟩:=zU.mp D;obtain⟨D,M⟩:=zU.mp D;have F:=J ((BV L C _ s).mp D);refine⟨F,s.2,?_,N⟩;rw[DO Q s.1 F]at M;exact(Q.FB ⟨s.1,F⟩ (show k+1<=n by omega)).mpr M.le
 simpa only[qZ _ kY]using S
lemma OW(D:∀s∈K.faces,s.card<=n+1)
  (L:zD O V) (B:L.faces.Finite)
  (C:L.faces⊆(Q.T 0).faces) (k:l) (E:k<=n):∑s∈faces L B (k+1),Bl (level Q) k s<=
   2^k*((faces L B 1).filter (λ s=>level Q s.1=0)).card:=by
 induction k with
 | zero=>simp[Bl]
 | succ k Z=>
  calc
   _<=2*∑s∈faces L B (k+1),Bl (level Q) k s:=
    OX Q D L B C k (by omega)
   _<=2*(2^k*_):=Nat.mul_le_mul_left 2 (Z (by omega))
   _=_:=by rw[vQ];ac_rfl
end Bt
end
section
open Aq At BA Aa
variable{V Y:Type*}[zQ V]
def Oi(k:l)(c:Ah Y k):(yX Y)→ₗ[yZ]Ah Y (k+1) where
 toFun b:=wr k b c
 map_add' a b:=by ext;simp only[Gf,qb,uM,mm]
 map_smul' r b:=by ext;simp only[Gf,z6,kj,k8,RingHom.id_apply]
lemma Om(k:l)(y:Y)(v:vB k->Y):wr k (z8 y 1) (wp k v)=wp (k+1) (uB y v):=by
 apply z3
 simp only[Gf,wp,jz,jT,Fin.cons_zero,k7,qr,t1]
lemma Oo(k:l)(s:w Y)(v:vB k->Y):wr k (Cy s) (wp k v)=∑y∈s,(s.card:yZ)⁻¹•wp (k+1) (uB y v):=by
 change Oi k (wp k v) (Cy s)=_;rw[Cy,qa];apply zX rfl;intro y _;have B:z8 y (s.card:yZ)⁻¹=(s.card:yZ)⁻¹•z8 y 1:=by simp
 rw[B,z6];exact vJ ((s.card:yZ)⁻¹•·) (Om k y v)
lemma K9(k:l)(W s:w Y)(D:s.Nonempty)(B:s⊆W)
  (Z:Ah Y (k+1)→ₗ[yZ]yZ) (M:O)
  (C:∀v:vB (k+1)->Y,(∀i,v i∈W)->‖Z (wp (k+1) v)‖<=M)
  (v:vB k->Y) (E:∀i,v i∈W):
  ‖Z (wr k (Cy s) (wp k v))‖<=M:=by
 rw[Oo,qa];apply(nE _ _).trans
 calc
  _<=∑_y∈s,(s.card:O)⁻¹*M:=by
   apply qQ;intro y F;rw[z6,u0,norm_inv,Complex.norm_natCast];apply zj (C (uB y v) ?_) (nK.mpr (xt _));intro i;exact uK (B F) E i
  _=M:=by
   rw[x6,uH,←zd,kq,qo];exact_mod_cast D.card_pos.ne'
lemma QP(b:w V->yX Y)(U:w V->l)
  (P:z (w V)) (J:∀s∈P,∀t⊆s,t.Nonempty->t∈P)
  (W:w Y)
  (G:∀s∈P,∃t:w Y,t.Nonempty/\t⊆W/\b s=Cy t)
  (M:O) (_hM0:0<=M)
  (k:l) (s:zP V (k+1)) (D:s.1∈P)
  (Z:Ah Y (k+1)→ₗ[yZ]yZ)
  (F:∀v:vB (k+1)->Y,(∀i,v i∈W)->‖Z (wp (k+1) v)‖<=M):
  ‖Z (DZ b U k s)‖<=M*(Bl U k s:O):=by
 induction k with
 | zero=>
  rw[DZ,Bl]
  split_ifs with N
  ·obtain⟨t,E,C,B⟩:=G s.1 D;rw[HQ,l9];simp only[k6,bP,qv]
   rw[Co,Gw,B,jv,vK]
   exact K9 0 W t E C Z M F _ (λ i=>u6 i)
  ·simp only[qs,bT,mn,x7,jM]
 | succ k R=>
  rw[DZ,Bl]
  split_ifs with N
  ·obtain⟨t,E,C,B⟩:=G s.1 D;rw[qa,qa,mo,qi];apply(nE _ _).trans;apply qQ;intro i _;rw[z6,z6,u0,norm_pow,norm_neg,norm_one,bh,qo]
   apply R (AM s i)
    (J s.1 D _ (va _ _)
     (xM.mp (by rw[(AM s i).2];omega)))
    (Z.comp (wr (k+1) (b s.1)))
   intro v K;change ‖Z (wr (k+1) (b s.1) (wp (k+1) v))‖<=M;rw[B];exact K9 (k+1) W t E C Z M F v K
  ·simpa only[qs,bT,mn,x7]using(jM (0:O))
end
open Aq At BA Aa Bj
variable{V Y:Type*}[zH V][zT O V][zQ V]{K:zD O V}{n:l}
lemma Tg(r:O):‖(qn r:yZ)‖<=1:=by rcases Real.sign_apply_eq r with h|h|h <;> simp[h]
lemma Sd(Q:Af.A7 K n)
  (N:∀s∈K.faces,s.card<=n+1)
  (L:zD O V) (C:L.faces.Finite)
  (B:L.faces⊆(Q.T 0).faces)
  (b:w V->yX Y)
  (X:∀s∈L.faces,∀t∈L.faces,t⊆s->
   Bt.level Q t=Bt.level Q s->b t=b s)
  (W:w Y) (S:∀s∈L.faces,∃t:w Y,t.Nonempty/\t⊆W/\b s=Cy t)
  (p:V->(yW n->O))
  (I:Ah Y (n+1)→ₗ[yZ]yZ) (M:O) (J:0<=M)
  (R:∀v:yW n->Y,(∀i,v i∈W)->‖I (wp (n+1) v)‖<=M):‖I (A5 b (n+1) (chain (faces L C (n+1)) p))‖<=
   M*(2^n*((faces L C 1).filter (λ s=>Bt.level Q s.1=0)).card:l):=by
 have G s (Z:s∈L.faces):s.card<=Bt.level Q s+1:=by
  rw[Bt.DO Q s (B Z)];exact Q.QS N ⟨s,B Z⟩
 have P s (Z:s∈L.faces) t (A:t∈L.faces) (YC:t⊆s):
   Bt.level Q t<=Bt.level Q s:=by
  rw[Bt.DO Q t (B A),Bt.DO Q s (B Z)];exact Q.Qv ⟨t,B A⟩ ⟨s,B Z⟩ YC
 calc
  _<=∑s∈faces L C (n+1),‖I ((A5 b (n+1))
    ((qn (qW (λ i=>p (vertices s i))):yZ)•basis (n+1) s))‖:=by
   rw[chain,qa,qa];exact nE _ _
  _<=∑s∈faces L C (n+1),M*(Bl (Bt.level Q) n s:O):=by
   apply qQ;intro s Z;have E:=(BV L C _ s).mp Z
   have U:Bt.level Q s.1=n:=by
    have F:=G s.1 E;rw[s.2]at F;have D:=Q.BO ⟨s.1,B E⟩;rw[←Bt.DO Q s.1 (B E)]at D;omega
   rw[z6,z6,u0];apply(mul_le_of_le_one_left (uC _) (Tg _)).trans
   rw[Sa b (Bt.level Q) L.faces
    (λ s Z t YC A=>L.down_closed Z YC A) G P X n s E U]
   exact QP b (Bt.level Q) L.faces
    (λ s Z t YC A=>L.down_closed Z YC A) W S M J n s E I R
  _=M*((∑s∈faces L C (n+1),Bl (Bt.level Q) n s:l):O):=by
   rw[mo,qi]
  _<=_:=zj
   (by exact_mod_cast Bt.OW Q N L C B n bA) J
end
namespace Bt
open Aa Bj
variable{V:Type*}[zH V][zT O V]{K:zD O V}{n:l}
lemma LY(s:zP V 1):s.1={Af.Ao s.1}:=by obtain⟨R,B⟩:=v9.mp s.2;simp only[B,Af.Ao,ml,jv,bi,l8,qv]
lemma XA(Q:Af.A7 K n)(L:zD O V)(G:L.faces.Finite)(E:L.faces⊆(Q.T 0).faces)(S:z V)(C:L.space⊆S)(F:(Q.Z 0∩S).Finite):((faces L G 1).filter (λ s=>level Q s.1=0)).card<=F.toFinset.card:=by
 apply mj (λ s=>Af.Ao s.1)
 ·intro s D;obtain⟨D,M⟩:=zU.mp D;have B:=(BV L G _ s).mp D;change Af.Ao s.1∈F.toFinset;rw[xP]
  refine⟨?_,C (L.convexHull_subset_space B
   (Af.Da (L.nonempty_of_mem_faces B)))⟩
  rw[DO Q s.1 (E B)]at M;exact M▸Q.D4 ⟨s.1,E B⟩
 ·intro s _ t _ J;apply z3;dsimp only at J;rw[LY s,LY t,J]
lemma XB[zO V][kd V](Q:Af.A7 K n)(L:zD O V)(D:L.faces.Finite)(E:L.faces⊆(Q.T 0).faces)(S:z V)(B:L.space⊆S)(C:(Q.Z 0∩S).Finite):(((faces L D 1).filter (λ s=>level Q s.1=0)).card:O)<=(ug (Q.Z 0∩S)).toReal:=by rw[Measure.count_apply_finite _ C,ENNReal.toReal_natCast];exact_mod_cast XA Q L D E S B C
end Bt
end BT
namespace Aa
open scoped Ab.Aa
open Aq At Bj BT CX
section
variable{H Y X:Type*}[zi H][zL H Y][zQ Y][zQ (yY Y)][zJ X][zL H X]{K:zG Y}{n:l}{R:O}(o:zK Y)[o.LocallyFinite](m:o.Connected)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Ai.Av o m K n) R n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(hn:0<n)(hR:0<=R)(y₀:Y)
local instance:zO (yY Y):=uh (yY Y)
local instance:uc (yY Y):=⟨rfl⟩
lemma VB(x:X)(v:yW n->Y)(C:zE.image v∈K.faces)(b:zN v)(I:Ah Y (n+1)→ₗ[yZ]yZ)(M:O)(J:0<=M)(Z:∀d:yW n->Y,(∀i,d i∈Ai.Dp o n R (zE.image v))->‖I (wp (n+1) d)‖<=M):‖I (By o m Q hK hn hR y₀ x (n+1) (wp (n+1) v))‖<=M*(2^n:l)*(ug ((Q.wb 0).P.1 x∩zA O (Aj (zE.image v):z (yY Y)))).toReal:=by
 let s:=zE.image v;let L:=BU ((Q.wb 0).T.1 x) s;have G:L.faces.Finite:=D3 ((Q.wb 0).T.1 x) s C;have D:L.faces⊆((Q.wc x).T 0).faces:=λ _ h=>h.1
 have N:∀s∈K.faces,s.card<=n+1:=by
  intro s C;obtain⟨t,_,V,a,_⟩:=hK s C;exact(qe V).trans_eq a
 have U:∀s∈(yV K).faces,s.card<=n+1:=by
  rintro _ ⟨s,C,rfl⟩;exact qM.trans (N s C)
 have B:=HV ((Q.wb 0).T.1 x) s C;have E:s.card=n+1:=by rw[qZ _ b,xU,xo]
 have S:=IT Q N ⟨s,C,E⟩ x
 have W:=Sd (Q.wc x) U L G D
  (BP o m Q hK hn hR y₀ x) (λ s C t r YC u=>by
   rw[Bt.DO (Q.wc x) t (D r),Bt.DO (Q.wc x) s (D C)]at u
   exact Qy o m Q hK hn hR y₀ x
    ⟨t,D r⟩ ⟨s,D C⟩ YC u)
  (Ai.Dp o n R s) (λ F A=>by
   refine⟨EP o m Q hK hn hR x ⟨F,D A⟩,JE o m Q hK hn hR x _,?_,?_⟩
   ·intro y c
    exact JD o m Q hK hn hR x ⟨F,D A⟩ s
     ((qL A.2 (zc O _))
      (Af.Da (L.nonempty_of_mem_faces A)))
     ((GB o m Q hK hn hR x _ y).mp c)
   ·exact Fz o m Q hK hn hR y₀ x ⟨F,D A⟩)
  (wL v) I M J Z
 change ‖I (A5 _ (n+1) (D9 _ (n+1) (wp (n+1) v)))‖<=_;rw[Iz,Dx,B2 C];apply W.trans;rw[kZ,←zd]
 apply zj
  (Bt.XB (Q.wc x) L G D _ B.subset S)
  (xG J (xt _))
end
variable{H Y X:Type*}[zi H][zL H Y][zQ Y][zQ (yY Y)][zJ X][zL H X][zf X][zO X][ke X]{K:zG Y}{n:l}{R:O}(o:zK Y)[o.LocallyFinite](m:o.Connected)(Q:Ae.AF (H:=H) (X:=X) (yV K) (Ai.Av o m K n) R n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(hn:0<n)(hR:0<=R)(y₀:Y)(μ:ub X)[uF μ]
local instance:zO (yY Y):=uh (yY Y)
local instance:uc (yY Y):=⟨rfl⟩
lemma Nb(v:yW n->Y)(B:zE.image v∈K.faces)(F:zN v)(Z:Ah Y (n+1)→ₗ[yZ]yZ)(M:O)(C:0<=M)(D:∀J:yW n->Y,(∀i,J i∈Ai.Dp o n R (zE.image v))->‖Z (wp (n+1) J)‖<=M):‖Z (CE o m Q hK hn hR y₀ μ (n+1) (wp (n+1) v))‖<=M*(2^n:l)*(∫x,(ug ((Q.wb 0).P.1 x∩zA O (Aj (zE.image v):z (yY Y)))).toReal ∂μ):=by
 unfold CE;rw[Cm.HX];apply(Cm.Tf μ _).trans
 have E:z9 (λ x=>(ug ((Q.wb 0).P.1 x∩zA O (Aj (zE.image v):z (yY Y)))).toReal):=((Q.wb 0).P.EY (Aj (zE.image v))
   ⟨_,B,rfl⟩ _ uw).comp (λ A=>(ug A).toReal)
 rw[←MeasureTheory.integral_const_mul];apply MeasureTheory.integral_mono
 ·exact SimpleFunc.integrable_of_isFiniteMeasure _ |>.norm
 ·exact(Cm.CN _ E).integrable_of_isFiniteMeasure.const_mul _
 ·intro x;exact VB o m Q hK hn hR y₀ x v B F Z M C D
end Aa
namespace BT
open Aq At
lemma Q4{I:Type*}[vE I](f:I->yZ):∃M:O,0<=M/\∀i,‖f i‖<=M:=by
 let _:=xn I;refine⟨∑i,‖f i‖,v5 (λ _ _=>uC _),?_⟩;intro i;exact jJ (λ _ _=>uC _) (qE i)
lemma PY{Y:Type*}(k:l)(W:w Y)(Z:Ah Y k→ₗ[yZ]yZ):∃M:O,0<=M/\∀v:vB k->Y,(∀i,v i∈W)->‖Z (wp k v)‖<=M:=by
 let f:(vB k->{y // y∈W})->yZ:=λ v=>Z (wp k (λ i=>(v i).1));obtain⟨M,B,h⟩:=Q4 f;refine⟨M,B,?_⟩;intro v C;exact h (λ i=>⟨v i,C i⟩)
end BT
namespace Aa
section
open scoped Ab.Aa
open Aq At Bj BT CX Ai
variable{H Y X:Type*}[zi H][zL H Y][zQ Y][zQ (yY Y)][zJ X][zL H X][zf X][zO X][ke X]{K:zG Y}{n:l}{R:O}(o:zK Y)[o.LocallyFinite](m:o.Connected)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)(hn:0<n)(hR:0<=R)(y₀:Y)(μ:ub X)[uF μ]
local instance:zO (yY Y):=uh (yY Y)
local instance:uc (yY Y):=⟨rfl⟩
lemma PK(C:Ag K n->O)(Z:∀σ,0<=C σ)
  (I:Ah Y (n+1)→ₗ[yZ]yZ) (c:Ah Y (n+1))
  (T:c∈(AY K).AA (n+1)):∃B:O,0<=B/\∀ε:O,0<ε->
   ∀Q:Ae.AF (H:=H) (X:=X)
    (yV K)
    (Av o m K n) R n,(∀σ:Ag K n,(∫x,(ug ((Q.wb 0).P.1 x∩zA O (Aj σ.1:z (yY Y)))).toReal ∂μ)<=C σ*ε)->
   ‖I (CE o m Q hK hn hR y₀ μ (n+1) c)‖<=B*ε:=by
 induction T using qO with
 | mem c T=>
  obtain⟨v,J,rfl⟩:=T;by_cases D:zN v
  ·have V:zE.image v∈K.faces:=by
    rcases J with J|J
    ·exact uy ((q3.mpr zs).ne_empty J)
    ·exact J
   have U:(zE.image v).card=n+1:=by
    rw[qZ _ D,xU,xo]
   let σ:Ag K n:=⟨zE.image v,V,U⟩;obtain⟨M,L,d⟩:=PY (n+1) (Dp o n R σ.1) I;refine⟨M*(2^n:l)*C σ,xG (xG L (xt _)) (Z σ),?_⟩;intro ε _ Q G;apply(Nb o m Q hK hn hR y₀ μ v V D I M L d).trans
   calc
    _<=M*(2^n:l)*(C σ*ε):=zj (G σ)
     (xG L (xt _))
    _=_:=by ring
  ·refine⟨0,bA,?_⟩;intro ε _ Q _;rw[EH _ D,qs,qs,bT,vO]
 | zero=>
  refine⟨0,bA,?_⟩;intro ε _ Q _;simp only[qs,bT,vO,jM]
 | add a b _ _ u i=>
  obtain⟨A,N,F⟩:=u;obtain⟨B,W,S⟩:=i;refine⟨A+B,n9 N W,?_⟩;intro ε E Q G;rw[qb,qb,uM];exact(norm_add_le _ _).trans (vR (F ε E Q G) (S ε E Q G))
 | smul r a _ u=>
  obtain⟨A,N,F⟩:=u;refine⟨‖r‖*A,xG (uC _) N,?_⟩;intro ε E Q G;rw[z6,z6,u0,zd];exact zj (F ε E Q G) (uC _)
end
namespace Ai
open scoped Ab.Aa
open Aq At
variable{H Y X:Type*}[zi H][zL H Y][zQ Y][zQ (yY Y)][zV Y][zV H][zZ H Y][zJ X][ut X][zf X][qV X][zL H X][zp H X][zZ H X][zO X][uc X]{K:zG Y}{n:l}[Yq:Fact (∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces)]
local instance:zL H (Ag K n):=BK K n Yq.out
local instance:zV (Ag K n):=inferInstanceAs (zV {s:w Y // s∈K.faces/\s.card=n+1})
local instance (σ:Ag K n):vE (zY H σ):=Dm K n Yq.out σ
variable[vE (z1 H (Ag K n))](o:zK Y)[o.LocallyFinite](m:o.Connected)(YO:∀(h:H) u v,o.Adj (h•u) (h•v)↔o.Adj u v)(hi:∀h:H,@q7 Y Y (Am o m).toPseudoEMetricSpace (Am o m).toPseudoEMetricSpace (λ y=>h•y))(hn:0<n)(hK:∀s∈K.faces,∃σ∈K.faces,s⊆σ/\σ.card=n+1/\(o.induce (σ:z Y)).Connected)
omit [zQ (yY Y)] [zV Y] [zV H] [zZ H Y] in
lemma Jc:(AY K).Cn (H:=H):=by
 intro h s B;rcases B with rfl|B
 ·exact vd.mpr (Or.inl (by simp))
 ·apply lf;have C:=Yq.out h s B;rw[jR]at C;exact C
end Ai
end Aa
end Ab
end Ad
section
open Ad Ad.Ab
open Ad.Ab.Aq Ad.Ab.At Ad.Ab.Aa
open Ad.Ab.Aa.Ai
open scoped Pointwise Ab.Aa
namespace BN
set_option maxHeartbeats 2000000 in
lemma Ox:Hb:=by
 intro H Y _ _ _ _ _ _ y G _ F ha D n hD YE Z7 T hT GY;intro E pW S a d' hd c ψ δ u
 have he:d'=d:=by
  funext k;apply C5;intro v;exact(hd k v).trans (Dl k v).symm
 subst d';let K:=Bc (H:=H) T
 letI:zQ (yY Y):=uU uV
 letI:Fact (∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces):=⟨Eo T⟩
 let act:zL H (Ag K n):=BK K n (Eo T)
 letI:vE (z1 H (Ag K n)):=by
  convert Kz (H:=H) T n (λ t A=>(hT t A).1) using 1;congr 3;dsimp only[act];congr 1;exact jx _ _
 let μ:=EK.E4 H
 have J (k:l):S k=(AY K).AA k:=by
  dsimp[S,Complex.AA,AY,K,Bc,pW,wp];congr!
 let cc:(AY K).AA (n+1):=⟨c.1,(J _▸c.2:c.1∈(AY K).AA (n+1))⟩;change Ah Y (n+1)→ₗ[yZ]yZ at ψ;have W:=HI T n G ha hT;have N:0<n:=b0 (by positivity) Z7
 let R:O:=4*(D:O)^2;have g:0<=R:=by dsimp[R];positivity
 let X:=EK.Space H
 letI:zO (yY Y):=uh _
 letI:uc (yY Y):=⟨rfl⟩
 let K':=yV K;let X':=Profinite.of X;have hμ:uj (λ x:X=>(1:H)•x) μ μ:=EK.Id H 1;have wx:=GY X';have eb:uh X'=(inferInstance:zO X):=BorelSpace.measurable_eq.symm
 dsimp only at wx;rw[eb]at wx;obtain⟨C',hz⟩:=wx (⟨μ,inferInstance⟩:km X) (EK.Id H) K' (by rw[H7];dsimp[K,Bc];congr!)
 let C:=λ s:Ag K n=>max (C' (Aj s.1)) 0;have hC:∀s,0<=C s:=λ _=>nA _ _
 have YF (ε:O) (hε:0<ε):∃Q:Ae.AF (H:=H) (X:=X)
   (yV K) (Av G F K n) R n,
   ∀σ:Ag K n,(∫x,(ug ((Q.wb 0).P.1 x∩zA O (Aj σ.1:z (yY Y)))).toReal ∂μ)<=C σ*ε:=by
  apply(FT.LB (count:=λ P=>∀σ:Ag K n,(∫x,(ug (P x∩zA O (Aj σ.1:z (yY Y)))).toReal ∂μ)<=C σ*ε)).mp;obtain⟨Z,P,h0,hm,hl,heq,j,pM⟩:=hz ε hε;let V:=yY Y;let cv (s:w V):=zA O (s:z V)
  have space (i) (I:i<=n) (x:X):(Z i x).space=K'.space:=by
   rcases I.eq_or_lt with e|lt
   ·rw[e,(j x).1]
   ·exact(pM i lt x).1
  have sub (i) (I:i<n) (x:X):Af.BB (Z i x) (Z (i+1) x):=by
   have h:=(pM i I x).2.1;have e:=(space i I.le x).trans (space (i+1) I x).symm;exact⟨⟨_,e,BN.wd _ _ e (λ t A=>(h t A).1),λ t A=>(h t A).1,λ t A=>(h t A).2⟩,rfl⟩
  have subK (i) (I:i<=n) (x:X):Af.BB (Z i x) K':=by
   induction I using Nat.decreasingInduction with
   | self=>rw[(j x).1];exact Af.LF _
   | of_succ i I ih=>exact(sub i I x).trans ih
  let k:=λ i=>min i n;refine⟨λ i=>Z (k i),λ i=>P (k i),?_,?_,λ i=>hm (k i),?_,?_,?_,?_,?_⟩
  ·intro s;have hb:=h0 (Aj s.1) (show Aj s.1∈K'.faces from⟨_,s.2.1,rfl⟩) (by simpa[Aj,qZ _ (k4 (jt:(1:O)≠0))]using s.2.2)
   apply bd _ (mul_le_mul_of_nonneg_right (bz _ _) hε.le);refine bd (n1 ?_) hb;apply integral_congr_ae;filter_upwards with x;exact(K8 _).symm
  ·intro i x;obtain⟨S,J⟩:=subK (k i) (fN ..) x;dsimp only;rw[←J];exact⟨S.space_eq,S.wd,λ t A=>⟨S.we t A,S.finite t A⟩⟩
  ·intro i t A;have loc:=hl (k i) t A;refine⟨loc.comp Prod.fst,?_⟩;convert loc.comp (λ p:z (w V)×z V=>{s∈p.1|cv s⊆p.2}) using 1;funext x;ext s;change((s∈_/\cv s⊆_)/\(s:z V)⊆cv t)↔(s∈_/\(s:z V)⊆cv t)/\cv s⊆_∩cv t;constructor
   ·rintro⟨⟨a,b⟩,c⟩;exact⟨⟨a,c⟩,subset_inter b (qL c (zc O _))⟩
   ·rintro⟨⟨a,b⟩,c⟩;exact⟨⟨a,c.trans inter_subset_left⟩,b⟩
  ·intro i h x s Zc;have pL:=(heq (k i) h x).1 (mem_image_of_mem _ Zc)
   convert pL using 1
   have eqv (v:V):(qH (R:=O) (zM h:Y ≃ Y)) v=xc (h•·) v:=by
    ext pW;exact(k5 (f:=zM h) _ _).symm
   ext pZ;simp only[q1,zS];change(∃v∈s,qH (R:=O) (zM h:Y ≃ Y) v=pZ)↔_;simp only[eqv]
  ·intro i h x v r;have pL:=(heq (k i) h x).2 (mem_image_of_mem _ r)
   convert pL using 1;ext pZ;exact(k5 (f:=zM h) _ _).symm
  ·simpa[k]using j
  ·intro i I x;simp only[k,bO I.le,bO (Nat.succ_le_of_lt I)];obtain⟨S,J⟩:=sub i I x;obtain⟨_,_,M,Yt,L⟩:=pM i I x;refine⟨?_,M,Yt,?_⟩
   ·rw[←J];exact⟨S.space_eq,S.wd,λ t A=>⟨S.we t A,S.finite t A⟩⟩
   intro U hc hU p hp q hq
   have sp {v} (r:v∈U):v∈K'.space:=by
    obtain⟨t,ZH,Zz,_⟩:=hm _ x v (hU r).1;exact space _ I x▸(Z _ x).convexHull_subset_space ZH Zz
   rw[←IZ.wu G F K n (sp hp) (sp hq)];apply(fO (tS.mpr (xL.mpr N))).mpr
   have h:=L U hU (by
    apply hc.image;apply Continuous.continuousOn;convert (continuous_induced_dom (f:=qA O (λ y:Y=>lp.single 2 y (1:O)))) using 1 <;> congr!;change k1 _ _=k1 _ _;congr!;change(letI:=lv Y;qA O (λ y:Y=>lp.single 2 y (1:O)))=_;congr!) p hp q hq
   rw[KS]at h;convert h using 1 <;> first|ring|congr!
 obtain⟨B,hB,ZC⟩:=PK (H:=H) G F W N g y μ C hC ψ cc.1 cc.2;let ε:O:=δ/(B+1);have hε:0<ε:=ks u (by positivity)
 obtain⟨Q,hQ⟩:=YF ε hε
 refine⟨CE G F Q W N g y μ,Nf G F Q W N g y μ,λ k x hx=>Nc G F Q W N g y μ k x (J _▸hx),λ k h x hx=>Nd G F Q W N g y μ Jc
   (EK.Id H) h k x (J _▸hx),(ZC ε hε Q hQ).trans_lt ?_⟩
 have:ε*(B+1)=δ:=bZ _ (by positivity)
 linarith
end BN
end
lemma VM:OMA.Eh.H3:=BN.Ox
namespace Ad
namespace Ab
section
def Cd{G:Type*}[zi G](g:G)(a:qw yZ G):yZ:=a.coeff.sum λ h R=>if vW h g then R else 0
end
namespace AD
variable{R M N:Type*}[jS R][z4 M][ud R M][z4 N][ud R N]
lemma OD(W:M→ₗ[R] R)(Z:N→ₗ[R] R)(f:M→ₗ[R] N)
  (B:∀v,Z (f v)=W v) (x:zI R M):wn Z (qf f x)=
   qf f (wn W x):=by
 induction x using CliffordAlgebra.left_induction with
 | algebraMap r=>simp[wn,AlgHom.commutes]
 | add x y U L=>simp only[qb,U,L]
 | ι_mul x v U=>
  change wn Z (qf f (vk R v*x))=_
  rw[uL,xA,Gi,Gi,B,U,qp,z6,uL,xA]
end AD
namespace Aq
variable{Y A:Type*}[z4 A][ud yZ A]
instance {n:l}:ji (A9 Y n A) (λ _=>(vB n->Y)->A):=⟨A9.toFun⟩
end Aq
namespace At
open Aq
section
variable{Y:Type*}
lemma M6{n:l}(B:n≠0)(v:vB n->Y):AD.wm Y (wq n v)=1:=by simp[wq,Nat.cast_ne_zero.mpr B]
variable[zQ Y]
lemma Complex.Fc(K:Complex Y){n:l}(v:vB n->Y)(B:zE.image v∈K.faces):wp n v∈K.AA n:=xr ⟨v,B,rfl⟩
lemma Complex.DH(K:Complex Y)(n:l){x:Ah Y (n+1)}
  (B:x∈K.AA (n+1)):d n x∈K.AA n:=by
 induction B using qO with
 | mem x B=>
  obtain⟨v,D,rfl⟩:=B;rw[Dl];apply vj;intro i _;apply qY;apply K.Fc;apply K.down_closed D;intro y C;obtain⟨j,_,rfl⟩:=zS.mp C;exact zS.mpr ⟨_,qE _,rfl⟩
 | zero=>simp
 | add x y _ _ B C=>simpa only[qb]using vi _ B C
 | smul a x _ B=>simpa only[z6]using qY _ a B
lemma Complex.JJ(K:Complex Y){n:l}(C:n≠0)
  (r:Ah Y n→ₗ[yZ]Ah Y n)
  (D:∀x∈K.AA n,AD.wo Y (r x:AD.Algebra Y)=0)
  {x:Ah Y n} (B:x∈K.AA n):d n (El r x)=r x:=by
 induction B using qO with
 | mem x B=>
  obtain⟨v,E,rfl⟩:=B;rw[JK];exact Hs n _ (M6 C v) _ (D _ (K.Fc v E))
 | zero=>simp
 | add x y _ _ B Z=>simp only[qb,B,Z]
 | smul a x _ B=>simp only[z6,B]
def C4(F:∀n,Ah Y n→ₗ[yZ]Ah Y n):∀n,Ah Y n→ₗ[yZ]Ah Y (n+1)
 | 0=>0
 | n+1=>El (F (n+1)-uW-(C4 F n).comp (d n))
lemma RJ(K:Complex Y)
  (F:∀n,Ah Y n→ₗ[yZ]Ah Y n)
  (D:F 0=uW)
  (G:∀n x,x∈K.AA (n+1)->d n (F (n+1) x)=F n (d n x))
  (n:l) {x:Ah Y (n+1)} (J:x∈K.AA (n+1)):
  d (n+1) (C4 F (n+1) x)=F (n+1) x-x-C4 F n (d n x):=by
 induction n with
 | zero=>
  apply K.JJ (by omega) _ ?_ J
  intro y C
  simp only[C4,LinearMap.zero_comp,mq,lc,mr,vP]
  change AD.wo Y (F 1 y-y:Ah Y 1)=0;have B:=G 0 y C;rw[D]at B;have E:d 0 (F 1 y-y)=0:=by simp only[qp,B,lc,vM]
  exact vJ uo E
 | succ n Z=>
  apply K.JJ (by omega) _ ?_ J
  intro y C;have B:=G (n+1) y C;have L:=Z (K.DH (n+1) C)
  have E:d (n+1) (F (n+2) y-y-C4 F (n+1) (d (n+1) y))=0:=by
   rw[qp,qp,B,L,Ht,qs,vP,vM]
  exact vJ uo E
end
section
variable{Y Z W:Type*}
lemma Xc(n:l)(f:Y->Z)(v:vB n->Y):Dy f (wq n v)=wq n (f∘v):=by simp only[wq,z6,qa,IN,qF]
lemma M4(f:Y->Z)(x:yX Y):
  AD.wm Z (Dy f x)=AD.wm Y x:=by
 induction x using Finsupp.induction_linear with
 | zero=>simp
 | add x y U N=>simp only[qb,U,N]
 | single y c=>simp
variable[zQ Y]
lemma J2(n:l)(f:Y->Z)(x:Ah Y (n+1)):d n (ws (n+1) f x)=ws n f (d n x):=by
 apply z3;simp only[O4,LG]
 exact AD.OD (AD.wm Y) (AD.wm Z)
  (Dy f) (M4 f) x
lemma Oj[zQ Z]{n:l}(r:Ah Y n→ₗ[yZ]Ah Y n)(s:Ah Z n→ₗ[yZ]Ah Z n)(f:Y->Z)(C:∀x,ws n f (r x)=s (ws n f x))(x:Ah Y n):ws (n+1) f (El r x)=El s (ws n f x):=by
 have B:(ws (n+1) f).comp (El r)=(El s).comp (ws n f):=by
  apply C5;intro v
  simp only[zu,JK,Ch,LH,Xc,C]
 exact xH B x
lemma RK[zQ Z]
  (F:∀n,Ah Y n→ₗ[yZ]Ah Y n)
  (G:∀n,Ah Z n→ₗ[yZ]Ah Z n) (f:Y->Z)
  (B:∀n x,ws n f (F n x)=G n (ws n f x))
  (n:l) (x:Ah Y n):
  ws (n+1) f (C4 F n x)=C4 G n (ws n f x):=by
 induction n with
 | zero=>simp only[C4,mr,qs]
 | succ n U=>
  apply Oj _ _ f ?_ x;intro y
  simp only[mq,lc,zu,qp,B,U,J2]
end
section
variable{Y H:Type*}[zQ Y][Monoid H][zL H Y]
lemma Complex.Ii(K:Complex Y)(C:K.Cn (H:=H))
  (n:l) (h:H) {x:Ah Y n} (B:x∈K.AA n):
  ws n (λ y=>h•y) x∈K.AA n:=by
 induction B using qO with
 | mem x B=>
  obtain⟨v,D,rfl⟩:=B;rw[Ch];apply K.Fc;simpa only[xE]using C h (zE.image v) D
 | zero=>simp
 | add x y _ _ B Z=>simpa only[qb]using vi _ B Z
 | smul a x _ B=>simpa only[z6]using qY _ a B
def Complex.B9(K:Complex Y)(B:K.Cn (H:=H))(n:l):uI yZ (K.AA n):=qk yZ (zr λ p:H×K.AA n=>(⟨ws n (λ y=>p.1•y) p.2,K.Ii B n p.1 p.2.2⟩:K.AA n)-p.2)
lemma N5(K:Complex Y)(J:K.Cn (H:=H))(F:∀n,Ah Y n→ₗ[yZ]Ah Y n)(E:F 0=uW)(N:∀n x,x∈K.AA (n+1)->d n (F (n+1) x)=F n (d n x))(C:∀n (h:H) x,ws n (λ y=>h•y) (F n x)=F n (ws n (λ y=>h•y) x))(n:l)(Z:Ah Y (n+1)→ₗ[yZ]yZ)(G:∀(h:H) x,Z (ws (n+1) (λ y=>h•y) x)=Z x)(D:∀x,Z (d (n+1) x)=0)(c:K.AA (n+1))(P:(⟨d n c,K.DH n c.2⟩:K.AA n)∈K.B9 J n):Z (F (n+1) c)=Z c:=by
 let u:K.AA n→ₗ[yZ]yZ:=(Z.comp (C4 F n)).comp (K.AA n).subtype
 have Q:∀x∈K.B9 J n,u x=0:=by
  intro x B;induction B using qO with
  | mem x B=>
   obtain⟨⟨h,y⟩,rfl⟩:=B;change Z (C4 F n (ws n (λ y=>h•y) (y:Ah Y n)-(y:Ah Y n)))=0
   rw[qp,qp,←RK F F (λ y=>h•y) (λ i=>C i h),G,vM]
  | zero=>exact qs u
  | add x y _ _ B U=>simp only[qb,B,U,vN]
  | smul a x _ B=>simp only[z6,B,uO]
 have M:Z (C4 F n (d n c))=0:=Q ⟨d n c,K.DH n c.2⟩ P
 have L:=vJ Z (RJ K F E N n c.2);rw[D,qp,qp,M,vP]at L;exact xu.mp L.symm
end
variable{Y H:Type*}[zQ Y]
def Complex.Lt(K:Complex Y)(n:l):A9 Y n (K.AA n):=by
 refine{
 toFun:=?_,perm:=?_,zero:=?_}
 ·exact λ v=>if Z:zE.image v∈K.faces then ⟨wp n v,K.Fc v Z⟩ else 0
 ·intro v U;have B:=IL v U
  by_cases Z:zE.image v∈K.faces
  ·simp only[B,u4 Z];apply z3;exact Fd n v U
  ·simp only[B,dif_neg Z,uO]
 ·intro v Z
  split_ifs
  ·apply z3;exact EH n Z
  ·rfl
def Complex.BR(K:Complex Y)(n:l):Ah Y n→ₗ[yZ]K.AA n:=(K.Lt n).lift
open Classical in
lemma Complex.Lv(K:Complex Y)(n:l)(v:vB n->Y):(K.BR n (wp n v):Ah Y n)=if zE.image v∈K.faces then wp n v else 0:=by
 rw[BR,A9.EX];dsimp only[Complex.Lt]
 split_ifs <;> rfl
lemma Complex.Ie(K:Complex Y)(n:l){x:Ah Y n}
  (B:x∈K.AA n):(K.BR n x:Ah Y n)=x:=by
 induction B using qO with
 | mem x B=>
  obtain⟨v,C,rfl⟩:=B;rw[K.Lv,jG C]
 | zero=>simp only[qs,Submodule.coe_zero]
 | add x y _ _ B Z=>simp only[qb,mm,B,Z]
 | smul a x _ B=>simp only[z6,k8,B]
lemma Complex.NU(K:Complex Y):K.AA 0=⊤:=by apply j4;rw[←L1 0];apply Submodule.span_le.mpr;rintro x ⟨v,rfl⟩;apply K.Fc;simpa using K.empty_mem
variable[zi H][zL H Y]
lemma Complex.RM(K:Complex Y)(B:K.Cn (H:=H))(h:H)(s:w Y):s.image (λ y=>h•y)∈K.faces↔s∈K.faces:=by
 constructor
 ·intro D;have C:=B h⁻¹ _ D;simpa only[xE,qr,qj,Finset.image_id']using C
 ·exact B h s
lemma Complex.Lu(K:Complex Y)(D:K.Cn (H:=H))(n:l)(h:H)(x:Ah Y n):(K.BR n (ws n (λ y=>h•y) x):Ah Y n)=ws n (λ y=>h•y) (K.BR n x:Ah Y n):=by
 have B:((K.AA n).subtype.comp (K.BR n)).comp
   (ws n (λ y=>h•y))=
   (ws n (λ y=>h•y)).comp ((K.AA n).subtype.comp (K.BR n)):=by
  apply C5;intro v
  simp only[zu,ra,Ch,K.Lv]
  have B:zE.image ((λ y=>h•y)∘v)∈K.faces↔
    zE.image v∈K.faces:=by
   rw[←xE];exact K.RM D h _
  by_cases C:zE.image v∈K.faces
  ·rw[jG (B.mpr C),jG C,Ch]
  ·rw[bW (mt B.mp C),bW C,qs]
 exact xH B x
lemma VA(K:Complex Y)(J:K.Cn (H:=H))(F:∀n,K.AA n→ₗ[yZ]Ah Y n)(L:∀x,F 0 x=x)(Q:∀n (x:K.AA (n+1)),d n (F (n+1) x)=F n ⟨d n x,K.DH n x.2⟩)(C:∀n (h:H) (x:K.AA n),ws n (λ y=>h•y) (F n x)=F n ⟨ws n (λ y=>h•y) x,K.Ii J n h x.2⟩)(n:l)(Z:Ah Y (n+1)→ₗ[yZ]yZ)(N:∀(h:H) x,Z (ws (n+1) (λ y=>h•y) x)=Z x)(E:∀x,Z (d (n+1) x)=0)(c:K.AA (n+1))(S:(⟨d n c,K.DH n c.2⟩:K.AA n)∈K.B9 J n):Z (F (n+1) c)=Z c:=by
 let G:∀n,Ah Y n→ₗ[yZ]Ah Y n:=λ n=>(F n).comp (K.BR n)
 have M:G 0=uW:=by
  apply LinearMap.ext;intro x;change F 0 (K.BR 0 x)=x;rw[L,K.Ie 0];rw[K.NU];trivial
 have B (n:l) (x:K.AA n):G n x=F n x:=by
  apply vJ (F n);apply z3;exact K.Ie n x.2
 have R (n:l) (x:Ah Y (n+1)) (U:x∈K.AA (n+1)):
   d n (G (n+1) x)=G n (d n x):=by
  rw[B (n+1) ⟨x,U⟩,B n ⟨d n x,K.DH n U⟩];exact Q n ⟨x,U⟩
 have D (n:l) (h:H) (x:Ah Y n):
   ws n (λ y=>h•y) (G n x)=G n (ws n (λ y=>h•y) x):=by
  change ws n (λ y=>h•y) (F n (K.BR n x))=F n (K.BR n (ws n (λ y=>h•y) x))
  rw[C];apply vJ (F n);apply z3;exact(K.Lu J n h x).symm
 have P:=N5 K J G M R D n Z N E c S;rw[B]at P;exact P
end At
end Ab
section
open intervalIntegral
namespace Ab
namespace AP
section
variable{G ι:Type*}[zi G][z2 ι]
abbrev Ap:=jp ι ι (qw yZ G)
abbrev Fi:=jp ι ι yZ
def wy(e:Ap (G:=G) (ι:=ι))(s:G):Fi (ι:=ι):=λ i j=>(e i j).coeff s
def support(e:Ap (G:=G) (ι:=ι)):w G:=by exact Finset.univ.biUnion λ i=>Finset.univ.biUnion λ j=>(e i j).coeff.support
omit [zi G] in
lemma H5(e:Ap (G:=G) (ι:=ι))(s:G):s∈support e↔wy e s≠0:=by
 simp only[support,qc,qE,u3,qB]
 constructor
 ·rintro⟨i,j,h⟩ B;exact h (uk (uk B i) j)
 ·intro h;by_contra B;apply h;ext i j;by_contra C;exact B ⟨i,j,C⟩
omit [zi G] in
lemma Kb(e:Ap (G:=G) (ι:=ι))(i j:ι):(e i j).coeff.support⊆support e:=by intro s B;simp only[support,qc,qE,u3];exact⟨i,j,B⟩
lemma N4(e f:Ap (G:=G) (ι:=ι))(t:G):wy (e*f) t=∑s∈support e,wy e s*wy f (s⁻¹*t):=by
 ext i j
 simp only[wy,Matrix.mul_apply,ms,xR,Matrix.sum_apply,MonoidAlgebra.coeff_mul_apply_left,qX]
 rw[v8];apply zX rfl;intro k _;apply xd (Kb e i k);intro s _ B;rw[qD.mp B,vO]
def wz(e:Ap (G:=G) (ι:=ι))(h k:G):Fi (ι:=ι):=wy e (h⁻¹*k)
lemma R8(e:Ap (G:=G) (ι:=ι))(h:G):rf (wz e h):=by apply(support e).finite_toSet.image (λ s=>h*s) |>.subset;intro k B;refine⟨h⁻¹*k,(H5 e _).mpr B,?_⟩;simp
lemma R6(e:Ap (G:=G) (ι:=ι))(C:e*e=e)(h k:G):(∑s∈support e,wz e h (h*s)*wz e (h*s) k)=wz e h k:=by
 have B:=N4 e e (h⁻¹*k);rw[C]at B;simpa only[wz,jm,nq,zd]using B.symm
lemma R7(e:Ap (G:=G) (ι:=ι))(B:e*e=e)(h k:G):(∑ᶠ u,wz e h u*wz e u k)=wz e h k:=by
 have C:l3 (λ u=>wz e h u*wz e u k)⊆
   (λ s=>h*s) '' (support e:z G):=by
  intro u D;refine⟨h⁻¹*u,(H5 e _).mpr ?_,by simp⟩
  intro E;exact D (by change wy e (h⁻¹*u)*_=0;rw[E,vO])
 rw[nF (f:=λ u:G=>wz e h u*wz e u k) (s:=(support e).image (λ s=>h*s))
  (by simpa only[za]using C)]
 rw[vY (λ a _ b _ Yw=>fY Yw)];exact R6 e B h k
end
section
variable{G:Type*}[zi G]
def D6(g:G)(n:l):Setoid (yW n->G) where
 r h k:=∃c:zm ({g}:z G),∀i,(c:G)*h i=k i
 iseqv:=⟨λ h=>⟨1,by simp⟩,by
  rintro h k ⟨c,B⟩;refine⟨c⁻¹,λ i=>?_⟩;rw[←B i];simp,
  by
  rintro h k pL ⟨c,B⟩ ⟨d,C⟩;refine⟨d*c,λ i=>?_⟩;change((d:G)*(c:G))*h i=pL i;rw[zd,B,C]⟩
abbrev AV(g:G)(n:l):=Quotient (D6 g n)
def BQ(g:G)(n:l)(h:yW n->G)(i:yW n):G:=(h i)⁻¹*(if i=qu n then g*h 0 else h (ur (n+1) i))
lemma Ep(g:G)(n:l)(h:yW n->G)(i:vB n):BQ g n h i.castSucc=(h i.castSucc)⁻¹*h i.succ:=by simp[BQ,rg]
lemma DM(g:G)(n:l)(h:yW n->G):BQ g n h (qu n)=(h (qu n))⁻¹*g*h 0:=by simp[BQ,zd]
lemma KB(g:G)(n:l)(c:zm ({g}:z G))(h:yW n->G):BQ g n (λ i=>c*h i)=BQ g n h:=by
 funext i;have B:=xC.mp c.2
 simp only[BQ]
 split_ifs
 ·rw[←zd g,←B,zd (c:G)];simp[zd]
 ·simp[zd]
lemma RP(g:G)(n:l)(h k:yW n->G)
  (F:BQ g n h=BQ g n k):D6 g n h k:=by
 let c:G:=k 0*(h 0)⁻¹
 have E (i:yW n):k i=c*h i:=by
  induction i using rh with
  | zero=>simp[c]
  | succ i Z=>
   have B:=uk F i.castSucc;rw[Ep,Ep,Z]at B;have L:=vJ (λ R=>(c*h i.castSucc)*R) B;simpa[zd]using L.symm
 have J:=uk F (qu n);rw[DM,DM,E (qu n),E 0]at J;have D:=vJ (λ R=>h (qu n)*R*(h 0)⁻¹) J;have C:g=c⁻¹*g*c:=by simpa[jm,zd]using D
 have K:c*g=g*c:=by
  calc c*g=c*(c⁻¹*g*c):=vJ (c*·) C
     _=g*c:=by group
 exact⟨⟨c,xC.mpr K⟩,λ i=>(E i).symm⟩
def FK(g:G)(n:l):AV g n->(yW n->G):=jB (BQ g n) (by
  rintro h k ⟨c,B⟩;have C:k=λ i=>c*h i:=funext λ i=>(B i).symm;rw[C,KB])
lemma H8(g:G)(n:l):zN (FK g n):=by
 intro q r
 induction q using uf with|_ h=>
  induction r using uf with|_ k=>
   exact λ Z=>ja (RP g n h k Z)
section
variable{ι:Type*}[z2 ι]
def wA(e:Ap (G:=G) (ι:=ι))(g:G)(n:l)(h:yW n->G):yZ:=by exact un (ri (λ i=>wy e (BQ g n h i))).prod
lemma Xp(e:Ap (G:=G) (ι:=ι))(g:G)(n:l)(c:zm ({g}:z G))(h:yW n->G):wA e g n (λ i=>c*h i)=wA e g n h:=by simp only[wA,KB]
lemma My(e:Ap (G:=G) (ι:=ι))(g:G)(n:l)(h:yW n->G)(C:wA e g n h≠0)(i:yW n):BQ g n h i∈support e:=by
 apply(H5 e _).mpr;intro B;apply C
 have D:(0:Fi (ι:=ι))∈
   ri (λ j=>wy e (BQ g n h j)):=by
  exact List.mem_ofFn.mpr ⟨i,B⟩
 simp only[wA,List.prod_eq_zero D,Matrix.trace_zero]
def Eu(e:Ap (G:=G) (ι:=ι))(g:G)(n:l):AV g n->yZ:=jB (wA e g n) (by
 rintro h k ⟨c,B⟩;have C:k=λ i=>c*h i:=funext λ i=>(B i).symm;rw[C,Xp])
lemma TF(e:Ap (G:=G) (ι:=ι))(g:G)(n:l):rf (Eu e g n):=by
 have B:{f:yW n->G | ∀i,f i∈support e}.Finite:=by
  exact Set.Finite.pi' (λ _=>(support e).finite_toSet)
 apply(B.preimage (H8 g n).injOn).subset;intro q C
 induction q using uf with|_ h=>
  exact My e g n h C
def Bh(e:Ap (G:=G) (ι:=ι))(g:G)(n:l):AV g n→₀ yZ:=Finsupp.ofSupportFinite (Eu e g n) (TF e g n)
end
def wB(g:G)(n:l)(h:yW n->G):yW n->G:=jc (λ i:vB n=>h i.succ) (g*h 0)
@[simp] lemma Eb (g:G)(n:l)(h:yW n->G)(i:vB n):wB g n h i.castSucc=h i.succ:=by simp[wB]
@[simp] lemma Ec (g:G)(n:l)(h:yW n->G):wB g n h (qu n)=g*h 0:=by simp[wB]
lemma Il(n:l)(i:vB n):ur (n+1) i.castSucc=i.succ:=f0 i.isLt
lemma KC(g:G)(n:l)(h:yW n->G):
  BQ g n (wB g n h)=BQ g n h∘ur (n+1):=by
 funext i;cases n with
 | zero=>
  have C:i=qu 0:=Fin.ext (by omega)
  subst i;simp only[qF,bU,DM,Ec];have B:(0:vB 1)=qu 0:=rfl;rw[B,DM];simp[zd];exact Ec g 0 h
 | succ n=>
  induction i using uY with
  | last=>
   simp only[DM,Ec,qF,bU];have B:(0:vB (n+1+1))=(0:yW n).castSucc:=rfl;rw[B,Eb,Ep];simp[zd]
  | cast i=>
   rw[Ep];simp only[qF,Il,Eb];induction i using uY with
   | last=>
    simp only[Fin.succ_last,Ec,DM,zd]
   | cast i=>
    rw[←mu,Eb,Ep]
variable{ι:Type*}[z2 ι]
lemma Xs(e:Ap (G:=G) (ι:=ι))(g:G)(n:l)(h:yW n->G):wA e g n (wB g n h)=wA e g n h:=by simp only[wA,KC,qF];rw[rj,mv];simp only[Il,bU,rk,mw];exact Matrix.trace_mul_comm _ _
end
section
variable{G ι:Type*}[zi G][z2 ι]
def Ex(e:Ap (G:=G) (ι:=ι)){n:l}(h:yW n->G):Fi (ι:=ι):=by exact(ri (λ i:vB n=>wz e (h i.castSucc) (h i.succ))).prod
lemma Mx(e:Ap (G:=G) (ι:=ι))(g:G)(n:l)(h:yW n->G):wA e g n h=un (Ex e h*wz e (h (qu n)) (g*h 0)):=by rw[wA,rj,rk];simp only[Ep,DM,Ex,wz,zd]
lemma Uc(e:Ap (G:=G) (ι:=ι))(n:l)(h:yW n->G)(u:G):Ex e (jc h u)=Ex e h*wz e (h (qu n)) u:=by
 unfold Ex;rw[rj,rk];congr 1
 ·congr 2;funext i;simp[←mu]
 ·simp
lemma Xq(e:Ap (G:=G) (ι:=ι))(g:G)(n:l)(h:yW n->G)(u:G):wA e g (n+1) (jc h u)=un (Ex e h*(wz e (h (qu n)) u*wz e u (g*h 0))):=by
 rw[Mx,Uc];have B:(0:vB (n+1+1))=(0:yW n).castSucc:=rfl;simp only[mx,zd,B,lg]
lemma Xr(e:Ap (G:=G) (ι:=ι))(B:e*e=e)(g:G)(n:l)(h:yW n->G):(∑ᶠ u:G,wA e g (n+1) (jc h u))=wA e g n h:=by
 let f:Fi (ι:=ι)→ₗ[yZ]yZ:=(Matrix.traceLinearMap ι yZ yZ).comp (LinearMap.mulLeft yZ (Ex e h))
 have C:rf (λ u=>
   wz e (h (qu n)) u*wz e u (g*h 0)):=by
  apply(R8 e (h (qu n))).subset;intro u D E;apply D;dsimp only;rw[E,vO]
 simp only[Xq];rw[Mx];change(∑ᶠ u:G,f (wz e (h (qu n)) u*wz e u (g*h 0)))=_;rw[←map_finsum f C,R7 e B];rfl
end
lemma Sy{A B C M:Type*}[ky M]
  (v:A→₀ M) (d:A->B) (b:B) (j:C->A)
  (G:zN j) (F:∀a,d a=b↔a∈zr j):
  (v.mapDomain d) b=∑ᶠ c:C,v (j c):=by
 have J:l3 (λ a=>if d a=b then v a else 0)⊆(v.support:z A):=by
  intro a E;by_contra D;apply E;simp[qD.mp D]
 calc
  (v.mapDomain d) b=∑a∈v.support,if d a=b then v a else 0:=by
   simp[xc,qX,xQ,uz]
  _=∑ᶠ a:A,if d a=b then v a else 0:=(nF _ J).symm
  _=∑ᶠ a∈zr j,v a:=by simp only[f1,←F]
  _=∑ᶠ c:C,v (j c):=f2 G
section
variable{G:Type*}[zi G]
def Gl(g:G)(n:l):AV g (n+1)->AV g n:=rl (λ h i=>h i.castSucc) (by rintro h k ⟨c,B⟩;exact⟨c,λ i=>B i.castSucc⟩)
def Gr(g:G)(n:l)(h:yW n->G)(u:G):AV g (n+1):=uq _ (jc h u)
@[simp] lemma O9 (g:G)(n:l)(h:yW n->G)(u:G):Gl g n (Gr g n h u)=uq _ h:=by change uq (D6 g n) (λ i:yW n=>jc (α:=λ _=>G) h u i.castSucc)=uq (D6 g n) h;congr 1;funext i;exact lg (α:=λ _=>G) u h i
lemma RT(g:G)(n:l)(h:yW n->G):zN (Gr g n h):=by
 intro u v E;obtain⟨c,D⟩:=kk E;have C:=D ((0:yW n).castSucc);simp only[lg]at C;have B:(c:G)=1:=nG (C.trans (qo _).symm);have F:=D (qu (n+1));simpa only[mx,B,qo]using F
lemma O8(g:G)(n:l)(h:yW n->G)(q:AV g (n+1)):Gl g n q=uq _ h↔q∈zr (Gr g n h):=by
 constructor
 ·induction q using uf with|_ k=>
   intro C;obtain⟨c,B⟩:=kk C;refine⟨c*k (qu (n+1)),?_⟩;apply Eq.symm;apply ja;refine⟨c,λ i=>?_⟩;induction i using uY with
   | last=>simp
   | cast i=>simpa only[lg]using B i
 ·rintro⟨u,rfl⟩;exact O9 g n h u
variable{ι:Type*}[z2 ι]
lemma Lm(e:Ap (G:=G) (ι:=ι))(B:e*e=e)(g:G)(n:l):(Bh e g (n+1)).mapDomain (Gl g n)=Bh e g n:=by
 ext q
 induction q using uf with|_ h=>
  rw[Sy _ _ _ (Gr g n h)
   (RT g n h) (O8 g n h)]
  change(∑ᶠ u,wA e g (n+1) (jc h u))=wA e g n h;exact Xr e B g n h
end
section
variable{G ι:Type*}[zi G][z2 ι]
def Ck(e:Ap (G:=G) (ι:=ι))(g:G)(n:l):yZ:=(Bh e g n).sum λ _ R=>R
lemma Wq(e:Ap (G:=G) (ι:=ι))(B:e*e=e)(g:G)(n:l):Ck e g (n+1)=Ck e g n:=by
 unfold Ck;rw[←Lm e B g n]
 exact(xm (h:=λ(_:AV g n) (R:yZ)=>R)
  (λ _=>rfl) (λ _ _ _=>rfl)).symm
lemma Wo(e:Ap (G:=G) (ι:=ι))(B:e*e=e)
  (g:G) (n:l):Ck e g n=Ck e g 0:=by
 induction n with
 | zero=>rfl
 | succ n Z=>rw[Wq e B,Z]
def GZ(g:G)(q:AV g 0):G:=FK g 0 q 0
lemma Xz(g h:G):GZ g (uq _ (λ _=>h))=h⁻¹*g*h:=by change BQ g 0 (λ _=>h) (qu 0)=_;exact DM g 0 _
lemma Xy(g:G):zN (GZ g):=by
 intro a b B;apply H8 g 0;funext i;have C:i=(0:vB 1):=Fin.ext (by omega)
 subst i;exact B
lemma Ux(g:G):zr (GZ g)={s|vW s g}:=by
 ext s;constructor
 ·rintro⟨q,rfl⟩
  induction q using uf with|_ h=>
   change vW (BQ g 0 h (qu 0)) g;rw[DM];apply f3.mpr;refine⟨h 0,?_⟩;have C:qu 0=(0:vB 1):=rfl;rw[C]
   group
 ·intro D;obtain⟨h,B⟩:=f3.mp D;refine⟨uq _ (λ _=>h),?_⟩;rw[Xz,←B]
  group
lemma TH(e:Ap (G:=G) (ι:=ι))(g:G)(q:AV g 0):Eu e g 0 q=un (wy e (GZ g q)):=by
 induction q using uf with|_ h=>
  change wA e g 0 h=_;simp only[wA,mv,List.ofFn_zero,mw,List.prod_nil,vK];rfl
lemma Wp(e:Ap (G:=G) (ι:=ι))(g:G)(n:l):Ck e g n=∑ᶠ q,Eu e g n q:=by
 exact(nF _ (by intro q B;exact(qB.mpr B:q∈(Bh e g n).support))).symm
lemma Wm(e:Ap (G:=G) (ι:=ι))(B:e*e=e)(g:G)(n:l):Ck e g n=∑ᶠ s∈{s:G|vW s g},un (wy e s):=by rw[Wo e B,Wp];simp only[TH];rw[←f2 (f:=λ s=>un (wy e s)) (Xy g),Ux]
end
variable{G:Type*}[zi G]
lemma WY(g:G)(n:l)(c:zm ({g}:z G))
  (h:yW n->G):wB g n (λ i=>c*h i)=λ i=>c*wB g n h i:=by
 funext i;induction i using uY with
 | last=>
  simp only[Ec];rw[←zd,←xC.mp c.2,zd]
 | cast i=>simp only[Eb]
def CP(g:G)(n:l):AV g n->AV g n:=rl (wB g n) (by
  rintro h k ⟨c,B⟩;have C:k=λ i=>c*h i:=funext λ i=>(B i).symm;rw[C,WY];exact⟨c,λ _=>rfl⟩)
lemma Lf(g:G)(n:l)(q:AV g n):FK g n (CP g n q)=FK g n q∘ur (n+1):=by induction q using uf with|_ h=>exact KC g n h
lemma Lh(g:G)(n:l):zN (CP g n):=by
 intro a b C;apply H8 g n;have B:=vJ (FK g n) C;rw[Lf,Lf]at B;funext i;obtain⟨j,rfl⟩:=(ur (n+1)).surjective i;exact uk B j
lemma WZ(g:G)(n:l):kN (wB g n):=by
 intro h;refine⟨uB (α:=λ _=>G) (g⁻¹*h (qu n)) (λ i=>h i.castSucc),?_⟩;funext i;induction i using uY with
 | last=>simp
 | cast i=>simp
lemma TE(g:G)(n:l):kN (CP g n):=by
 intro q
 induction q using uf with|_ h=>
  obtain⟨k,rfl⟩:=WZ g n h;exact⟨uq _ k,rfl⟩
variable{ι:Type*}[z2 ι]
lemma TG(e:Ap (G:=G) (ι:=ι))(g:G)(n:l)(q:AV g n):Eu e g n (CP g n q)=Eu e g n q:=by induction q using uf with|_ h=>exact Xs e g n h
lemma FP(e:Ap (G:=G) (ι:=ι))(g:G)(n:l):(Bh e g n).mapDomain (CP g n)=Bh e g n:=by ext q;obtain⟨p,rfl⟩:=TE g n q;rw[rO (Lh g n)];exact(TG e g n p).symm
omit [z2 ι] in
lemma Pa(g:G)(n:l)(h:vB (n+2)->G)(i:yW n):(λ j=>wB g (n+1) h (i.castSucc.succAbove j))=
   wB g n (λ j=>h (i.succ.succAbove j)):=by
 funext j;induction j using uY with
 | last=>simp only[Fin.succAbove_ne_last_last (rg i),Ec,tV (l4 i)]
 | cast j=>
  rw[Fin.castSucc_succAbove_castSucc];simp only[Eb,tU]
def C2(g:G)(n:l)(i:vB (n+2)):AV g (n+1)->AV g n:=rl (λ h j=>h (i.succAbove j)) (by rintro h k ⟨c,B⟩;exact⟨c,λ j=>B (i.succAbove j)⟩)
omit [z2 ι] in
lemma O7(g:G)(n:l):C2 g n 0=Gl g n∘CP g (n+1):=by
 funext q
 induction q using uf with|_ h=>
  change uq (D6 g n) (λ j=>h j.succ)=uq (D6 g n) (λ j=>wB g (n+1) h j.castSucc)
  simp only[Eb]
omit [z2 ι] in
lemma O6(g:G)(n:l)(i:yW n):C2 g n i.castSucc∘CP g (n+1)=CP g n∘C2 g n i.succ:=by
 funext q
 induction q using uf with|_ h=>
  change uq (D6 g n) (λ j=>wB g (n+1) h (i.castSucc.succAbove j))=uq (D6 g n) (wB g n (λ j=>h (i.succ.succAbove j)))
  rw[Pa]
lemma Ll(e:Ap (G:=G) (ι:=ι))(B:e*e=e)
  (g:G) (n:l) (i:vB (n+2)):
  (Bh e g (n+1)).mapDomain (C2 g n i)=Bh e g n:=by
 induction i using rh with
 | zero=>
  rw[O7,rm,FP,Lm e B]
 | succ i Z=>
  apply Finsupp.mapDomain_injective (Lh g n)
  rw[←rm,←O6,rm,FP,Z,FP]
end AP
namespace Bu
section
variable{R M:Type*}[jS R][z4 M][ud R M]
lemma Fe(u v:M):vk R u*vk R v=-(vk R v*vk R u):=eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)
lemma XI(u v J:M):jC (vk R u)
   (vk R v*vk R J):=by
 change _*_=_*_
 calc
  _=(vk R u*vk R v)*vk R J:=(zd _ _ _).symm
  _=-(vk R v*(vk R u*vk R J)):=by
   rw[Fe u v,jy,zd]
  _=vk R v*(vk R J*vk R u):=by
   rw[Fe u J,bQ,neg_neg]
  _=_:=(zd _ _ _).symm
lemma IV(u:M){b:zI R M}(B:b∈⋀[R]^2 M):
  jC (vk R u) b:=by
 rw[←rP R 2]at B;induction B using qO with
 | mem b B=>
  obtain⟨v,rfl⟩:=B
  simpa[jT,rQ,k7]using XI u (v 0) (v 1)
 | zero=>exact Commute.zero_right _
 | add b c _ _ B Z=>exact B.add_right Z
 | smul a b _ B=>
  show vk R u*(a•b)=(a•b)*vk R u
  rw[xW,kj,B.eq]
lemma HG(u v:M){b:zI R M}
  (D:b∈⋀[R]^2 M) (J:l):vk R u*
    (b+vk R u*vk R v)^J=
   vk R u*b^J:=by
 induction J with
 | zero=>simp
 | succ J Z=>
  rw[vQ,←zd,Z,uD,vQ,←zd];have B:=(IV u D).pow_right J
  have C:vk R u*b^J*
    (vk R u*vk R v)=0:=by
   rw[B.eq,zd,←zd (vk R u),ki,vO,x7]
  simp only[zd]at C ⊢;rw[C,vN]
end
section
variable{I:Type*}[z2 I]
abbrev AQ(I:Type*):=I→₀ yZ
abbrev DT(I:Type*):=zI yZ (AQ I)
def AG(i:I):AQ I:=z8 i 1
def Bb(a:I->yZ):AQ I:=∑i,a i•AG i
def Cg(B:I->I->yZ):DT I:=∑i,∑j,B i j•(vk yZ (AG i)*vk yZ (AG j))
def Bo(B:I->I->yZ):DT I:=(2:yZ)⁻¹•Cg B
lemma Uy(A B:I->I->yZ):Cg (λ i j=>A i j+B i j)=Cg A+Cg B:=by simp only[Cg,bS,qh]
lemma UA(A B:I->I->yZ):Cg (λ i j=>A i j-B i j)=Cg A-Cg B:=by simp only[Cg,b1,qT]
lemma LA(a b:I->yZ):Cg (λ i j=>a i*b j)=vk yZ (Bb a)*vk yZ (Bb b):=by
 simp only[Cg,Bb,qa,z6,xp,qi,kj,xW,xi,uN]
 rw[v8];apply zX rfl;intro i _;apply zX rfl;intro j _;rw[uE]
lemma W3(A B:I->I->yZ):Bo (λ i j=>A i j+B i j)=Bo A+Bo B:=by simp only[Bo,Uy,kr]
lemma W4(a b:I->yZ):Bo (λ i j=>a i*b j-b i*a j)=vk yZ (Bb a)*vk yZ (Bb b):=by
 rw[Bo,UA,LA,LA,Fe (Bb b) (Bb a),f4]
 module
lemma EF(B:I->I->yZ):Bo B∈⋀[yZ]^2 (AQ I):=by apply qY;apply vj;intro i _;apply vj;intro j _;apply qY;change _∈(vk yZ).range^2;rw[pow_two];exact jU (my _ _) (my _ _)
lemma Mt(B:I->I->yZ)(r:I->yZ):Bo (λ i j=>B i j+r j-r i)=Bo B+vk yZ (Bb (λ _:I=>1))*vk yZ (Bb r):=by
 have C:(λ i j=>B i j+r j-r i)=
   (λ i j=>B i j+((1:yZ)*r j-r i*1)):=by funext i j;ring
 rw[C,W3,W4]
lemma Pg(B:I->I->yZ)(r:I->yZ)(R:l):vk yZ (Bb (λ _:I=>1))*((R.factorial:yZ)⁻¹•(Bo (λ i j=>B i j+r j-r i))^R)=vk yZ (Bb (λ _:I=>1))*((R.factorial:yZ)⁻¹•(Bo B)^R):=by
 rw[Mt,xW,xW,HG _ _ (EF B)]
def BF{J:Type*}(f:I->J):AQ I→ₗ[yZ]AQ J:=ve yZ yZ f
omit [z2 I] in
@[simp] lemma EQ {J:Type*}(f:I->J)(i:I):BF f (AG i)=AG (f i):=t7
lemma ON{J:Type*}[z2 J](f:I ≃ J)(a:I->yZ):BF f (Bb a)=Bb (a∘f.symm):=by
 simp only[Bb,qa,z6,EQ]
 simpa only[xF,qr]using
  kA f (λ j=>a (f.symm j)•AG j)
lemma Mu{J:Type*}[z2 J](f:I ≃ J)(B:J->J->yZ):qf (BF f) (Bo (λ i j=>B (f i) (f j)))=
   Bo B:=by
 simp only[Bo,Cg,z6,qa,uL,xA,EQ]
 apply vJ (λ x:DT J=>(2:yZ)⁻¹•x)
 calc
  _=∑i:I,∑j:J,B (f i) j•
    (vk yZ (AG (f i))*vk yZ (AG j)):=by
   apply zX rfl;intro i _
   exact kA f (λ j:J=>B (f i) j•
    (vk yZ (AG (f i))*vk yZ (AG j)))
  _=_:=kA f (λ i:J=>∑j:J,B i j•
    (vk yZ (AG i)*vk yZ (AG j)))
end
abbrev OL(n:l):ly (vB n) yZ (AQ (vB n)):=rR
def Dv(n:l):zP (vB n) n:=ql ((OrderIso.refl (vB n)).toOrderEmbedding)
lemma Wj(n:l):(Dv n).1=zE:=by ext i;simp only[qE,na];change i∈ql ((OrderIso.refl (vB n)).toOrderEmbedding);rw[Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range];exact⟨i,rfl⟩
lemma Wi(n:l)(s:zP (vB n) n):s=Dv n:=by apply z3;rw[Wj];apply Finset.eq_univ_of_card;simp only[xo];exact s.2
abbrev C8(n:l):=(OL n).exteriorPower n
def C9(n:l):⋀[yZ]^n (AQ (vB n)):=uZ yZ n AG
lemma Me(n:l):C8 n (Dv n)=C9 n:=by rw[rS];simp only[exteriorPower.ιMulti_family,Dv,xF];rfl
def Cj(n:l):(⋀[yZ]^n (AQ (vB n)))→ₗ[yZ]yZ:=(C8 n).coord (Dv n)
lemma IB(n:l):Cj n (C9 n)=1:=by rw[←Me];change(C8 n).repr (C8 n (Dv n)) (Dv n)=1;rw[l5,Finsupp.single_eq_same]
lemma Mi(n:l)(x:⋀[yZ]^n (AQ (vB n))):
  x=Cj n x•C9 n:=by
 have B:(∑s:zP (vB n) n,(C8 n).repr x s•C8 n s)=
   (C8 n).repr x (Dv n)•C8 n (Dv n):=by
  apply xb (Dv n)
  ·intro s _ C;exact(C (Wi n s)).elim
  ·simp
 calc
  x=∑s,(C8 n).repr x s•C8 n s:=((C8 n).sum_repr x).symm
  _=_:=B
  _=_:=by rw[Me];rfl
lemma RI{I:Type*}{n R:l}{x y:DT I}(B:x∈⋀[yZ]^n (AQ I))(C:y∈⋀[yZ]^R (AQ I)):x*y∈⋀[yZ]^(n+R) (AQ I):=by change _∈(vk yZ).range^(n+R);rw[bN];exact jU B C
lemma HL{I:Type*}{n:l}{x:DT I}
  (B:x∈⋀[yZ]^n (AQ I)) (R:l):
  x^R∈⋀[yZ]^(n*R) (AQ I):=by
 induction R with
 | zero=>simp[lw]
 | succ R Z=>
  rw[vQ,Nat.mul_succ];exact RI Z B
def BH(R:l)(B:vB (2*R)->vB (2*R)->yZ):yZ:=Cj (2*R) ⟨(R.factorial:yZ)⁻¹•(Bo B)^R,qY _ _ (HL (EF B) R)⟩
lemma Wl(n:l)(σ:q2 (vB n)):us n (BF σ) (C9 n)=σ.sign•C9 n:=by
 simp only[C9,lb]
 have B:(BF σ)∘AG=AG∘σ:=by
  funext i;exact EQ _ _
 rw[B];exact(uZ yZ n).map_perm AG σ
lemma Mg(n:l)(Z:q2 (vB n))(x:⋀[yZ]^n (AQ (vB n))):Cj n (us n (BF Z) x)=Z.sign•Cj n x:=by
 conv_lhs=>rw[Mi n x]
 rw[z6,Wl];simp only[u5,kz,z6,IB,zl];ring
lemma Em{M N:Type*}[z4 M][ud yZ M][z4 N][ud yZ N](n:l)(f:M→ₗ[yZ]N)(x:⋀[yZ]^n M):(us n f x:zI yZ N)=qf f (x:zI yZ M):=by
 have B:(⋀[yZ]^n N).subtype.comp (us n f)=
   (qf f).toLinearMap.comp (⋀[yZ]^n M).subtype:=by
  apply exteriorPower.linearMap_ext;ext v
  simp only[LinearMap.compAlternatingMap_apply,zu,ra,AlgHom.toLinearMap_apply,lb,jz,rb]
 exact xH B x
def FI{I:Type*}(n:l)(v:AQ I):(⋀[yZ]^n (AQ I))→ₗ[yZ]⋀[yZ]^(n+1) (AQ I) where
 toFun x:=⟨vk yZ v*x,by
  change _∈(vk yZ).range^(n+1);rw[bI];exact jU (lx.mpr ⟨v,rfl⟩) x.2⟩
 map_add' x y:=by apply z3;exact uD _ _ _
 map_smul' a x:=by apply z3;exact xW _ _ _
@[simp] lemma FJ {I:Type*}(n:l)(v:AQ I)(x:⋀[yZ]^n (AQ I)):(FI n v x:DT I)=vk yZ v*x:=rfl
def D1{n:l}(i:yW n):(⋀[yZ]^n (AQ (vB n)))→ₗ[yZ]⋀[yZ]^(n+1) (AQ (yW n)):=(FI n (AG i)).comp (us n (BF i.succAbove))
lemma RS{n:l}(i:yW n):D1 i (C9 n)=(-1:yZ)^i.1•C9 (n+1):=by
 apply z3
 simp only[D1,zu,FJ,Em,C9,jz,rb,k8]
 have C:(BF i.succAbove)∘AG=λ j=>AG (i.succAbove j):=by
  funext j;exact EQ _ _
 rw[C]
 have D:i.insertNth (AG i) (λ j=>AG (i.succAbove j))=AG:=by
  exact Fin.insertNth_eq_iff.mpr ⟨rfl,rfl⟩
 have B:=(vl yZ (n+1)).neg_one_pow_smul_map_insertNth i
  (AG i) (λ j=>AG (i.succAbove j))
 rw[D,←mz yZ]at B
 simpa only[jT,Matrix.cons_val_zero,Matrix.cons_val_succ,k7,qr,tY,k2,ka]using B.symm
lemma Mf{n:l}(i:yW n)(x:⋀[yZ]^n (AQ (vB n))):Cj (n+1) (D1 i x)=(-1:yZ)^i.1*Cj n x:=by
 conv_lhs=>rw[Mi n x]
 rw[z6,RS,z6,z6,IB];simp only[zl,qo,uE]
def CR{I:Type*}[z2 I](R:l)(B:I->I->yZ):⋀[yZ]^(2*R) (AQ I):=⟨(R.factorial:yZ)⁻¹•(Bo B)^R,qY _ _ (HL (EF B) R)⟩
def DI{I:Type*}[z2 I](R:l)(B:I->I->yZ):⋀[yZ]^(2*R+1) (AQ I):=FI (2*R) (Bb (λ _=>1)) (CR R B)
def BE(R:l)(B:vB (2*R+1)->vB (2*R+1)->yZ):yZ:=Cj (2*R+1) (DI R B)
lemma Ph(R:l)(B:vB (2*R+1)->vB (2*R+1)->yZ)(r:vB (2*R+1)->yZ):BE R (λ i j=>B i j+r j-r i)=BE R B:=by apply vJ (Cj (2*R+1));apply z3;exact Pg B r R
lemma T3{I J:Type*}[z2 I][z2 J](f:I ≃ J)(R:l)(B:J->J->yZ):us (2*R) (BF f) (CR R (λ i j=>B (f i) (f j)))=CR R B:=by apply z3;simp only[Em,CR,z6,je,Mu]
lemma Pe{I J:Type*}[z2 I][z2 J](f:I ≃ J)(R:l)(B:J->J->yZ):us (2*R+1) (BF f) (DI R (λ i j=>B (f i) (f j)))=DI R B:=by
 apply z3
 simp only[Em,DI,FJ,uL,xA,ON,CR,z6,je,Mu]
 rfl
lemma H9(R:l)(B:vB (2*R)->vB (2*R)->yZ)(Z:q2 (vB (2*R))):BH R (λ i j=>B (Z i) (Z j))=Z.sign•BH R B:=by
 have C:=vJ (Cj (2*R)) (T3 Z R B);rw[Mg]at C;change Z.sign•BH R (λ i j=>B (Z i) (Z j))=BH R B at C;rw[←C,uN,mA,qv]
lemma J5(R:l)(B:vB (2*R+1)->vB (2*R+1)->yZ)(Z:q2 (vB (2*R+1))):BE R (λ i j=>B (Z i) (Z j))=Z.sign•BE R B:=by
 have C:=vJ (Cj (2*R+1)) (Pe Z R B);rw[Mg]at C;change Z.sign•BE R (λ i j=>B (Z i) (Z j))=BE R B at C;rw[←C,uN,mA,qv]
end Bu
end Ab
end
namespace Ab
open intervalIntegral
namespace Bu
lemma Uz{I J:Type*}[z2 I](f:I->J)(B:I->I->yZ):qf (BF f) (Cg B)=∑i,∑j,B i j•(vk yZ (AG (f i))*vk yZ (AG (f j))):=by
 simp only[Cg,qa,z6,uL,xA,EQ]
lemma Mv{n:l}(B:yW n->yW n->yZ)(F:∀i j,B i j=-B j i)(i:yW n):Bo B=qf (BF i.succAbove) (Bo (λ k R=>B (i.succAbove k) (i.succAbove R)))+vk yZ (AG i)*vk yZ (Bb (B i)):=by
 let a (k R:yW n):DT (yW n):=B k R•(vk yZ (AG k)*vk yZ (AG R))
 have G (k R):a k R=a R k:=by
  dsimp only[a];rw[F k R,Fe (AG k) (AG R),fQ,f5,neg_neg]
 have D:a i i=0:=by simp only[a,ki,uO]
 have E:(∑k,∑R,a k R)=(∑k:vB n,∑R:vB n,a (i.succAbove k) (i.succAbove R))+
    (∑R,a i R)+(∑R,a i R):=by
  rw[lh (λ k=>∑R,a k R) i]
  have J:(∑k:vB n,∑R,a (i.succAbove k) R)=(∑k:vB n,a (i.succAbove k) i)+
     ∑k:vB n,∑R:vB n,a (i.succAbove k) (i.succAbove R):=by
   simp_rw [lh (λ R=>a (i.succAbove _) R) i]
   rw[qh]
  rw[J]
  have K:(∑k:vB n,a (i.succAbove k) i)=∑R,a i R:=by
   conv_rhs=>rw[lh (a i) i,D,u1]
   exact zX rfl λ k _=>G _ _
  rw[K];abel
 have C:(∑R,a i R)=
   vk yZ (AG i)*vk yZ (Bb (B i)):=by
  simp only[Bb,qa,z6,qi,xW,a]
 simp only[Bo,z6,Uz];change(2:yZ)⁻¹•(∑k,∑R,a k R)=_;rw[E,C]
 change(2:yZ)⁻¹•(_+_+_)=(2:yZ)⁻¹•
  (∑k:vB n,∑R:vB n,a (i.succAbove k) (i.succAbove R))+_
 module
lemma Ta(J:l)(B:vB (2*J+1)->vB (2*J+1)->yZ)(C:∀i j,B i j=-B j i)(i:vB (2*J+1)):FI (2*J) (AG i) (CR J B)=D1 i (CR J (λ k R=>B (i.succAbove k) (i.succAbove R))):=by
 apply z3
 simp only[FJ,D1,zu,Em,CR,z6,je]
 rw[Mv B C i,xW,xW];congr 1;apply HG
 have h:=(us 2 (BF i.succAbove)
  (⟨Bo (λ k R=>B (i.succAbove k) (i.succAbove R)),EF _⟩:⋀[yZ]^2 (AQ (vB (2*J))))).2
 simpa only[Em]using h
lemma Hu(J:l)(B:vB (2*J+1)->vB (2*J+1)->yZ)(C:∀i j,B i j=-B j i):BE J B=∑i:vB (2*J+1),(-1:yZ)^i.1*BH J (λ k R=>B (i.succAbove k) (i.succAbove R)):=by
 have D:DI J B=∑i:vB (2*J+1),
   FI (2*J) (AG i) (CR J B):=by
  apply z3
  simp only[DI,FJ,tW,Bb,qv,qa,xp]
 unfold BE;rw[D,qa];apply zX rfl;intro i _;rw[Ta J B C i,Mf];rfl
end Bu
namespace Aq
variable{Y A:Type*}[z4 A][ud yZ A]
instance {n:l}:ji (A9 Y n A) (λ _=>(vB n->Y)->A):=⟨A9.toFun⟩
end Aq
namespace Bu
lemma LR{Y:Type*}{n:l}(f:(vB n->Y)->yZ)(J:∀v (Z:q2 (vB n)),f (v∘Z)=Z.sign•f v)(v:vB n->Y)(L:¬zN v):f v=0:=by
 obtain⟨i,j,B,F⟩:=tQ.mp L
 have G:v∘mB i j=v:=by
  funext k;by_cases D:k=i
  ·subst k;simp[B]
  by_cases E:k=j
  ·subst k;simp[B]
  simp[Equiv.swap_apply_of_ne_of_ne D E]
 have C:=J v (mB i j);rw[G,Equiv.Perm.sign_swap F]at C;change f v=(-1:ℤ)•f v at C;have K:f v=- f v:=by simpa only[neg_one_zsmul]using C
 linear_combination (1/2:yZ)*K
def T1{Y:Type*}(pM:l)(β:Y->Y->yZ):Aq.A9 Y (2*pM) yZ where
 toFun v:=BH pM (λ i j=>β (v i) (v j))
 perm v σ:=H9 pM (λ i j=>β (v i) (v j)) σ
 zero v hv:=LR (λ pW=>BH pM (λ i j=>β (pW i) (pW j)))
  (λ pW σ=>H9 pM (λ i j=>β (pW i) (pW j)) σ) v hv
def J3{Y:Type*}(pM:l)(β:Y->Y->yZ):Aq.A9 Y (2*pM+1) yZ where
 toFun v:=BE pM (λ i j=>β (v i) (v j))
 perm v σ:=J5 pM (λ i j=>β (v i) (v j)) σ
 zero v hv:=LR (λ pW=>BE pM (λ i j=>β (pW i) (pW j)))
  (λ pW σ=>J5 pM (λ i j=>β (pW i) (pW j)) σ) v hv
open Aq At
variable{Y:Type*}[zQ Y]
def Gd(R:l)(Z:Y->Y->yZ):Ah Y (2*R+1)→ₗ[yZ]yZ:=(J3 R Z).lift
lemma Jy(R:l)(Z:Y->Y->yZ)(v:vB (2*R+1)->Y):Gd R Z (wp (2*R+1) v)=BE R (λ i j=>Z (v i) (v j)):=(J3 R Z).EX v
lemma N2(J:l)(Z:Y->Y->yZ)(B:∀y R,Z y R=-Z R y):Gd J Z=(T1 J Z).lift.comp (d (2*J)):=by
 apply C5;intro v;rw[Jy,Hu J _ (λ i j=>B (v i) (v j))]
 simp only[zu,Dl,qa,z6,A9.EX,zl]
 rfl
lemma N1(J:l)(Z:Y->Y->yZ)(B:∀y R,Z y R=-Z R y)(x:Ah Y (2*J+2)):Gd J Z (d (2*J+1) x)=0:=by rw[N2 J Z B,zu,Ht,qs]
end Bu
namespace F7
lemma PH{L P:Type*}[zi L][zL L P]
  (Z:L->O) (C:∀a b,Z (a*b)=Z a+Z b)
  (D:∀(a:L) (p:P),a•p=p->Z a=0):
  ∃B:P->O,∀(a:L) (p:P),B (a•p)=B p+Z a:=by
 let q (p:P):z1 L P:=uq _ p
 have K (p:P):∃a:L,a•(q p).out=p:=by
  exact kk (li (q p)).symm
 let t (p:P):L:=(K p).choose;have G (p:P):t p•(q p).out=p:=(K p).choose_spec;have Q (a:L) (p:P):q (a•p)=q p:=ja ⟨a,rfl⟩;have M:Z 1=0:=by have F:=C 1 1;simpa using F
 have E (a:L):Z a⁻¹=-Z a:=by
  have F:=C a⁻¹ a;rw[kL,M]at F;linarith
 refine⟨λ p=>Z (t p),?_⟩;intro a p
 have N:((t (a•p))⁻¹*(a*t p))•(q p).out=(q p).out:=by
  rw[x1,x1,G];have J:=G (a•p);rw[Q]at J
  calc
   _=(t (a•p))⁻¹•(t (a•p)•(q p).out):=vJ _ J.symm
   _=_:=qj _ _
 have R:=D _ _ N;rw[C,C,E]at R;linarith
variable{G:Type*}[zi G]
abbrev Fh(g:G):=(kf ℤ×kf ℤ)×zm ({g}:z G)
lemma Gc(g:G)(c:zm ({g}:z G)):jC g (c:G):=(xC.mp c.2).symm
def Ib(g:G):Fh g→*G×G where
 toFun a:=(g^zh a.1.1*a.2,g^zh a.1.2*a.2)
 map_one':=by simp
 map_mul' a b:=by
  apply Prod.ext
  ·change g^(zh a.1.1+zh b.1.1)*
     ((a.2:G)*b.2)=(g^zh a.1.1*a.2)*
     (g^zh b.1.1*b.2)
   rw[f6]
   have B:=(Gc g a.2).symm.zpow_right
    (zh b.1.1)
   simp only[zd];rw[←zd (a.2:G),B.eq,zd]
  ·change g^(zh a.1.2+zh b.1.2)*
     ((a.2:G)*b.2)=(g^zh a.1.2*a.2)*
     (g^zh b.1.2*b.2)
   rw[f6]
   have B:=(Gc g a.2).symm.zpow_right
    (zh b.1.2)
   simp only[zd];rw[←zd (a.2:G),B.eq,zd]
def Bk(g:G)(a:Fh g):O:=((zh a.1.2:ℤ):O)-((zh a.1.1:ℤ):O)
lemma NV(g:G)(a b:Fh g):Bk g (a*b)=Bk g a+Bk g b:=by
 change(((zh a.1.2+zh b.1.2:ℤ):O) -
  ((zh a.1.1+zh b.1.1:ℤ):O))=_
 simp only[Bk,Int.cast_add];ring
lemma PI(g:G)(M:¬jA g):∃Z:G->G->O,(∀h k,Z k h=-Z h k)/\(∀(c:zm ({g}:z G)) h k,Z (c*h) (c*k)=Z h k)/\(∀(r s:ℤ) h k,Z (g^r*h) (g^s*k)=Z h k+s-r):=by
 let:zL (Fh g) (G×G):=mC (G×G) (Ib g)
 have E (a:Fh g) (p:G×G) (h:a•p=p):Bk g a=0:=by
  have D:=vJ Prod.fst h;have C:=vJ Prod.snd h;change(g^zh a.1.1*a.2)*p.1=p.1 at D;change(g^zh a.1.2*a.2)*p.2=p.2 at C;have N:g^zh a.1.1*a.2=1:=by simpa only[f7]using D
  have P:g^zh a.1.2*a.2=1:=by simpa only[f7]using C
  have K:zh a.1.1=zh a.1.2:=injective_zpow_iff_not_isOfFinOrder.mpr M (nG (N.trans P.symm))
  simp[Bk,K]
 obtain⟨B,L⟩:=PH (Bk g) (NV g) E
 have F (c:zm ({g}:z G)) (h k:G):
   B (c*h,c*k)=B (h,k):=by
  have K:=L ((1,1),c) (h,k);simpa[Ib,mD,Bk]using K
 have J (r s:ℤ) (h k:G):B (g^r*h,g^s*k)=B (h,k)+s-r:=by
  have K:=L ((rd r,rd s),1) (h,k);simpa[Ib,mD,Bk,nB,add_assoc]using K
 refine⟨λ h k=>(B (h,k)-B (k,h))/2,?_,?_,?_⟩
 ·intro h k;ring
 ·intro c h k;dsimp only;rw[F,F]
 ·intro r s h k;dsimp only;rw[J,J];ring
end F7
namespace Bu
section
open Aq At
variable{G:Type*}[zi G]
def wC(g:G):=Quotient (QuotientGroup.rightRel (qI g))
def wD(g:G)(h:G):wC g:=uq _ h
def B4(g:G)(y:wC g):G:=y.out
lemma Ls(g:G)(y:wC g):wD g (B4 g y)=y:=li y
lemma D7(g h k:G):wD g h=wD g k↔∃r:ℤ,g^r*h=k:=by
 constructor
 ·intro C;have B:=QuotientGroup.rightRel_apply.mp (kk C);obtain⟨r,B⟩:=ld.mp B;exact⟨r,(eq_mul_inv_iff_mul_eq.mp B)⟩
 ·rintro⟨r,rfl⟩;apply ja;apply QuotientGroup.rightRel_apply.mpr;simp only[f8];exact(qI g).zpow_mem (xO g) r
lemma P5(g h:G):∃r:ℤ,g^r*h=B4 g (wD g h):=by apply(D7 g _ _).mp;exact(Ls g _).symm
def Cc(g:G)(c:zm ({g}:z G)):wC g->wC g:=jB (λ h=>wD g (c*h)) (by
 intro h k B;obtain⟨r,D⟩:=(D7 g h k).mp (ja B);apply(D7 g _ _).mpr;refine⟨r,?_⟩;have C:=(F7.Gc g c).zpow_left r;rw[←zd,C.eq,zd,D])
@[simp] lemma Jr (g:G)(c:zm ({g}:z G))(h:G):Cc g c (wD g h)=wD g (c*h):=rfl
lemma Hh(g:G)(y:wC g):Cc g 1 y=y:=by
 induction y using uf with|_ h=>
  change wD g ((1:G)*h)=wD g h;rw[qo]
lemma Hg(g:G)(c d:zm ({g}:z G))(y:wC g):Cc g (c*d) y=Cc g c (Cc g d y):=by
 induction y using uf with|_ h=>
  change wD g (((c:G)*d)*h)=wD g (c*(d*h));rw[zd]
lemma PN(g:G)(D:¬jA g):∃Z:G->G->yZ,(∀h k,Z h k=-Z k h)/\(∀(c:zm ({g}:z G)) h k,Z (c*h) (c*k)=Z h k)/\(∀(r s:ℤ) h k,Z (g^r*h) (g^s*k)=Z h k+s-r):=by
 obtain⟨Z,B,C,E⟩:=F7.PI g D;refine⟨λ h k=>(Z h k:yZ),?_,?_,?_⟩
 ·intro h k;simpa only[kb]using vJ mE (B k h)
 ·intro c h k;exact vJ mE (C c h k)
 ·intro r s h k;simp only[E,t6,Complex.ofReal_add,Complex.ofReal_intCast]
lemma J6(g:G)(Z:G->G->yZ)(C:∀(r s:ℤ) h k,Z (g^r*h) (g^s*k)=Z h k+s-r)(R:l)(h:vB (2*R+1)->G):BE R (λ i j=>Z (B4 g (wD g (h i))) (B4 g (wD g (h j))))=BE R (λ i j=>Z (h i) (h j)):=by
 choose r U using λ i=>P5 g (h i)
 have B:(λ i j=>Z (B4 g (wD g (h i)))
   (B4 g (wD g (h j))))=
   (λ i j=>Z (h i) (h j)+(r j:yZ)-(r i:yZ)):=by
  funext i j;rw[←U i,←U j,C]
 rw[B];exact Ph R (λ i j=>Z (h i) (h j)) (λ i=>(r i:yZ))
lemma Pj(g:G)(Z:G->G->yZ)(B:∀(c:zm ({g}:z G)) h k,Z (c*h) (c*k)=Z h k)(C:∀(r s:ℤ) h k,Z (g^r*h) (g^s*k)=Z h k+s-r)(R:l)(c:zm ({g}:z G))(v:vB (2*R+1)->wC g):BE R (λ i j=>Z (B4 g (Cc g c (v i))) (B4 g (Cc g c (v j))))=BE R (λ i j=>Z (B4 g (v i)) (B4 g (v j))):=by
 have D (i):Cc g c (v i)=
   wD g (c*B4 g (v i)):=by
  rw[←Jr,Ls]
 simp only[D];rw[J6 g Z C R (λ i=>c*B4 g (v i))];simp only[B]
def CK(g:G)(J:l)(Z:G->G->yZ):Ah (wC g) (2*J+1)→ₗ[yZ]yZ:=by
 letI:zQ (wC g):=uU uV
 exact Gd J (λ y R=>Z (B4 g y) (B4 g R))
lemma JU(g:G)(R:l)(Z:G->G->yZ)(v:vB (2*R+1)->wC g):CK g R Z (wp (2*R+1) v)=BE R (λ i j=>Z (B4 g (v i)) (B4 g (v j))):=by let:zQ (wC g):=uU uV;unfold CK;exact Jy _ _ _
lemma OT(g:G)(R:l)(Z:G->G->yZ)(B:∀(r s:ℤ) h k,Z (g^r*h) (g^s*k)=Z h k+s-r)(h:vB (2*R+1)->G):CK g R Z (wp (2*R+1) (wD g∘h))=BE R (λ i j=>Z (h i) (h j)):=by rw[JU];exact J6 g Z B R h
lemma OS(g:G)(J:l)(Z:G->G->yZ)(B:∀y R,Z y R=-Z R y)(x:Ah (wC g) (2*J+2)):CK g J Z (d (2*J+1) x)=0:=by let:zQ (wC g):=uU uV;unfold CK;exact N1 J _ (λ y R=>B _ _) x
lemma JT(g:G)(R:l)(β:G->G->yZ)(B:∀(c:zm ({g}:z G)) h k,β (c*h) (c*k)=β h k)(D:∀(r s:ℤ) h k,β (g^r*h) (g^s*k)=β h k+s-r)(c:zm ({g}:z G))(x:Ah (wC g) (2*R+1)):CK g R β (ws (2*R+1) (Cc g c) x)=CK g R β x:=by
 let:zQ (wC g):=uU uV
 have C:(CK g R β).comp (ws (2*R+1) (Cc g c))=
   CK g R β:=by
  apply C5;intro v
  simp only[zu,Ch,JU,qF]
  exact Pj g β B D R c v
 exact xH C x
end
lemma VI{R M:Type*}[jS R][z4 M][ud R M](u v:M):(vk R u*vk R v)*(vk R u*vk R v)=0:=by
 rw[zd,←zd (vk R v),Fe v u,jy,bQ,←zd,←zd,ki,vO,vO,neg_zero]
lemma Te{A:Type*}[Ring A](b c:A)(C:jC c b)
  (D:c*c=0) (R:l):
  (b+c)^(R+1)=b^(R+1)+(R+1)•(c*b^R):=by
 induction R with
 | zero=>simp
 | succ R Z=>
  have B:c*b^R*c=0:=by
   rw[(C.pow_right R).eq,zd,D,x7]
  calc
   (b+c)^(R+1+1)=(b^(R+1)+(R+1)•(c*b^R))*(b+c):=by
    rw[vQ,Z]
   _=b^(R+1+1)+c*b^(R+1)+(R+1)•(c*b^(R+1)):=by
    rw[uM,uD,uD,kj,kj,B,nsmul_zero,vN,←vQ,(C.pow_right (R+1)).eq.symm]
    simp only[zd,←vQ]
   _=b^(R+1+1)+(R+1+1)•(c*b^(R+1)):=by
    simp only[add_nsmul,one_nsmul];abel
lemma QI(R:l):((R+1).factorial:yZ)⁻¹*(R+1:yZ)=(R.factorial:yZ)⁻¹:=by rw[tF,kZ,k0,jv,jm];field_simp
lemma Tp{I:Type*}(b:DT I)(B:b∈⋀[yZ]^2 (AQ I))(u v:AQ I)(R:l):((R+1).factorial:yZ)⁻¹•(b+vk yZ u*vk yZ v)^(R+1)=((R+1).factorial:yZ)⁻¹•b^(R+1)+(R.factorial:yZ)⁻¹•(vk yZ u*vk yZ v*b^R):=by
 have C:jC (vk yZ u*vk yZ v) b:=(IV u B).mul_left (IV v B)
 rw[Te _ _ C (VI u v),kr,←Nat.cast_smul_eq_nsmul yZ,uN]
 simp only[k0,jv];rw[QI]
lemma OP{n:l}(i:yW n):Bb (λ _:yW n=>(1:yZ))=AG i+BF i.succAbove (Bb (λ _:vB n=>(1:yZ))):=by simp only[Bb,qv,qa,EQ];exact lh AG i
lemma OO{I:Type*}[z2 I][zR I](i:I):Bb (λ j=>if j=i then (1:yZ) else 0)=AG i:=by simp[Bb,nn]
lemma T2(J:l)(B:vB (2*J+1+1)->vB (2*J+1+1)->yZ)(D:∀k R,B k R=-B R k)(i:vB (2*J+1+1)):CR (J+1) (λ k R=>B k R+(if R=i then 1 else 0) - (if k=i then 1 else 0))=CR (J+1) B-D1 i (DI J (λ k R=>B (i.succAbove k) (i.succAbove R))):=by
 apply z3;let b:=Bo (λ k R=>B (i.succAbove k) (i.succAbove R));let u:=Bb (λ _:vB (2*J+1+1)=>(1:yZ));let Z:=Bb (λ _:vB (2*J+1)=>(1:yZ))
 have F:qf (BF i.succAbove) b∈
   ⋀[yZ]^2 (AQ (vB (2*J+1+1))):=by
  have h:=(us 2 (BF i.succAbove)
   (⟨b,EF _⟩:⋀[yZ]^2 (AQ (vB (2*J+1))))).2
  simpa only[Em]using h
 have E:vk yZ u*vk yZ (AG i)=-(vk yZ (AG i)*
    vk yZ (BF i.succAbove Z)):=by
  rw[Fe,show u=AG i+BF i.succAbove Z from
   OP i,qb,uD,ki,u1]
 have C:vk yZ u*vk yZ (AG i)*(Bo B)^J=-(vk yZ (AG i)*
    (vk yZ (BF i.succAbove Z)*
     (qf (BF i.succAbove) b)^J)):=by
  rw[zd,Mv B D i,HG _ _ F,←zd,E,jy,zd]
 simp only[CR,mF,D1,zu,FJ,Em,DI,uL,z6,je,xA]
 rw[Mt B (λ k=>if k=i then 1 else 0),OO,Tp _ (EF B)]
 change _+(J.factorial:yZ)⁻¹•
   (vk yZ u*vk yZ (AG i)*(Bo B)^J)=_
 rw[C,f5,nB];congr 1;rw[xW,xW]
lemma T7(J:l)(B:vB (2*J+1+1)->vB (2*J+1+1)->yZ)(D:∀k R,B k R=-B R k)(i:vB (2*J+1+1)):BH (J+1) (λ k R=>B k R+(if R=i then 1 else 0) - (if k=i then 1 else 0))=BH (J+1) B-(-1:yZ)^i.1*BE J (λ k R=>B (i.succAbove k) (i.succAbove R)):=by
 have C:=vJ (Cj (2*(J+1))) (T2 J B D i);rw[qp]at C
 change BH (J+1) _=BH (J+1) B -
  Cj (2*J+1+1) (D1 i
   (DI J (λ k R=>B (i.succAbove k) (i.succAbove R)))) at C
 rw[Mf]at C;exact C
variable{G:Type*}[zi G]
def CU(g:G)(n:l)(h:yW n->G)(i:yW n):G:=g^(if i=qu n then (1:ℤ) else 0)*h (ur (n+1) i)
lemma QR{n:l}(i:vB n):ur (n+1) i.castSucc=i.succ:=f0 i.isLt
lemma W0(g:G)(n:l)(h:yW n->G)(i:vB n):CU g n h i.castSucc=h i.succ:=by simp[CU,rg]
lemma W1(g:G)(n:l)(h:yW n->G):CU g n h (qu n)=g*h 0:=by simp[CU]
lemma JC(R:l):(-1:yZ)^(2*R+1)=-1:=by rw[bN,bM];norm_num
lemma U2(R:l)(B:vB (2*R+1+1)->vB (2*R+1+1)->yZ):BH (R+1) (λ i j=>B (ur _ i) (ur _ j))=-BH (R+1) B:=by
 refine(H9 (R+1) B (ur (2*R+1+1))).trans ?_;change uA (ur (2*R+1+1))•BH (R+1) B=_;rw[sign_finRotate];have C:2*R+1+1-1=2*R+1:=by omega
 rw[C,bN,bM];norm_num[u5]
lemma W2(g:G)(Z:G->G->yZ)(D:∀x y,Z x y=-Z y x)(C:∀(r s:ℤ) x y,Z (g^r*x) (g^s*y)=Z x y+s-r)(J:l)(h:vB (2*J+1+1)->G):BH (J+1) (λ i j=>Z (CU g (2*J+1) h i) (CU g (2*J+1) h j))=-BH (J+1) (λ i j=>Z (h i) (h j))+BE J (λ i j=>Z (h i.succ) (h j.succ)):=by
 let B:vB (2*J+1+1)->vB (2*J+1+1)->yZ:=λ i j=>Z (h (ur _ i)) (h (ur _ j))
 have E:(λ i j=>Z (CU g (2*J+1) h i)
   (CU g (2*J+1) h j))=(λ i j=>B i j+(if j=qu (2*J+1) then 1 else 0) -
    (if i=qu (2*J+1) then 1 else 0)):=by
  funext i j;simp only[CU,C,B,Int.cast_ite,ka,Int.cast_zero]
 change BH (J+1) ((λ i j=>Z (CU g (2*J+1) h i)
  (CU g (2*J+1) h j)):vB (2*J+1+1)->vB (2*J+1+1)->yZ)=_
 rw[E];refine(T7 J B (λ i j=>D _ _) (qu (2*J+1))).trans ?_
 have F:(λ i j=>B ((qu (2*J+1)).succAbove i)
   ((qu (2*J+1)).succAbove j))=(λ i j=>Z (h i.succ) (h j.succ)):=by
  simp only[B,Fin.succAbove_last,QR]
 rw[F,mG,JC,bx,f4];exact vJ (λ R=>R+_) (U2 J (λ i j=>Z (h i) (h j)))
end Bu
namespace AP
def A6{A:Type*}(v:A→₀ yZ)(f:A->yZ):yZ:=v.sum λ a R=>R*f a
lemma IS{A:Type*}(v:A→₀ yZ){f g:A->yZ}(h:∀a,f a=g a):A6 v f=A6 v g:=by exact vJ (A6 v) (funext h)
lemma Xt{A:Type*}(v:A→₀ yZ)(f g:A->yZ):A6 v (λ a=>f a+g a)=A6 v f+A6 v g:=by simp only[A6,qX,uD,qh]
lemma Xv{A:Type*}(v:A→₀ yZ)(f:A->yZ):A6 v (λ a=>-f a)=-A6 v f:=by simp only[A6,qX,bQ,tT]
lemma Xw{A I:Type*}(v:A→₀ yZ)(s:w I)(f:I->A->yZ):A6 v (λ a=>∑i∈s,f i a)=∑i∈s,A6 v (f i):=by simp only[A6,qX,qi];rw[v8]
lemma Xu{A:Type*}(v:A→₀ yZ)(c:yZ)(f:A->yZ):A6 v (λ a=>c*f a)=c*A6 v f:=by simp only[A6,qX,qi];apply zX rfl;intro a _;ring
lemma MA{A B:Type*}(v:A→₀ yZ)(f:A->B)(p:B->yZ):A6 (v.mapDomain f) p=A6 v (p∘f):=by exact xm (λ _=>vO _) (λ _ _ _=>uM _ _ _)
variable{G ι:Type*}[zi G][z2 ι]
lemma Xx(e:Ap (G:=G) (ι:=ι))(g:G)(n:l)(p:AV g n->yZ):A6 (Bh e g n) (p∘CP g n)=A6 (Bh e g n) p:=by rw[←MA,FP]
lemma Mz(e:Ap (G:=G) (ι:=ι))(B:e*e=e)(g:G)(n:l)(i:vB (n+2))(p:AV g n->yZ):A6 (Bh e g (n+1)) (p∘C2 g n i)=A6 (Bh e g n) p:=by rw[←MA,Ll e B]
end AP
namespace Bu
open Ab.AP
section
variable{G:Type*}[zi G]
lemma WX(g:G)(n:l)(h:yW n->G):
  wB g n h=CU g n h:=by
 funext i;induction i using uY with
 | last=>simp only[Ec,W1]
 | cast i=>simp only[Eb,W0]
variable(g:G)(β:G->G->yZ)(hc:∀(c:zm ({g}:z G)) h k,β (c*h) (c*k)=β h k)
def D5(R:l):AV g (2*R+1)->yZ:=jB (λ h=>BH (R+1) (λ i j=>β (h i) (h j))) (by
  rintro h k ⟨c,B⟩;have C:k=λ i=>c*h i:=funext λ i=>(B i).symm;rw[C];simp only[hc])
def E1(R:l):AV g (2*R)->yZ:=jB (λ h=>BE R (λ i j=>β (h i) (h j))) (by
  rintro h k ⟨c,B⟩;have C:k=λ i=>c*h i:=funext λ i=>(B i).symm;rw[C];simp only[hc])
lemma TC(B:∀x y,β x y=-β y x)(C:∀(r s:ℤ) x y,β (g^r*x) (g^s*y)=β x y+s-r)(R:l)(q:AV g (2*R+1)):D5 g β hc R (CP g (2*R+1) q)=-D5 g β hc R q+E1 g β hc R (C2 g (2*R) 0 q):=by
 induction q using uf with|_ h=>
  change BH (R+1) (λ i j=>β (wB g (2*R+1) h i) (wB g (2*R+1) h j))=_;rw[WX,W2 g β B C];rfl
variable{ι:Type*}[z2 ι]
def C6(e:Ap (G:=G) (ι:=ι)):l->yZ
 | 0=>Ck e g 0
 | R+1=>A6 (Bh e g (2*R+1)) (D5 g β hc R)
def ER(e:Ap (G:=G) (ι:=ι))(R:l):yZ:=A6 (Bh e g (2*R)) (E1 g β hc R)
lemma T5(e:Ap (G:=G) (ι:=ι))(E:e*e=e)(B:∀x y,β x y=-β y x)(F:∀(r s:ℤ) x y,β (g^r*x) (g^s*y)=β x y+s-r)(R:l):2*C6 g β hc e (R+1)=ER g β hc e R:=by
 have C:=Xx e g (2*R+1) (D5 g β hc R)
 have D:A6 (Bh e g (2*R+1))
   ((D5 g β hc R)∘CP g (2*R+1))=
   -C6 g β hc e (R+1)+ER g β hc e R:=by
  simp only[qr]
  rw[IS _ (λ q=>TC g β hc B F R q),Xt,Xv]
  change -C6 g β hc e (R+1)+A6 _
   (E1 g β hc R∘C2 g (2*R) 0)=_
  rw[Mz e E];rfl
 change _=C6 g β hc e (R+1) at C;rw[C]at D
 linear_combination D
end
lemma T8(B:vB (2*0)->vB (2*0)->yZ):BH 0 B=1:=by
 have C:(⟨((0:l).factorial:yZ)⁻¹•(Bo B)^0,qY _ _ (HL (EF B) 0)⟩:
   ⋀[yZ]^(2*0) (AQ (vB (2*0))))=C9 0:=by
  apply z3;simp[C9]
 exact(vJ (Cj 0) C).trans (IB 0)
lemma Pk(B:vB (2*0+1)->vB (2*0+1)->yZ)(C:∀i j,B i j=-B j i):BE 0 B=1:=by rw[Hu 0 B C];simp[T8]
lemma MZ(R:l):∑i:vB (2*R+1),(-1:yZ)^i.1=1:=by
 induction R with
 | zero=>simp
 | succ R Z=>
  change(∑i:vB (2*R+1+1+1),(-1:yZ)^i.1)=1;rw[mH,mH];simp only[Fin.val_castSucc,mG,Z,vQ];ring
variable{G:Type*}[zi G](g:G)(β:G->G->yZ)(hc:∀(c:zm ({g}:z G)) h k,β (c*h) (c*k)=β h k)
lemma TB(B:∀x y,β x y=-β y x)(q:AV g 0):E1 g β hc 0 q=1:=by
 induction q using uf with|_ h=>
  exact Pk _ (λ i j=>B _ _)
lemma TA(B:∀x y,β x y=-β y x)(R:l)(q:AV g (2*(R+1))):E1 g β hc (R+1) q=∑i:vB (2*(R+1)+1),(-1:yZ)^i.1*D5 g β hc R (C2 g (2*R+1) i q):=by
 induction q using uf with|_ h=>
  exact Hu (R+1) _ (λ i j=>B _ _)
variable{ι:Type*}[z2 ι]
lemma J4(e:Ap (G:=G) (ι:=ι))(C:e*e=e)
  (B:∀x y,β x y=-β y x) (R:l):
  ER g β hc e R=C6 g β hc e R:=by
 cases R with
 | zero=>
  unfold ER;rw[IS _ (TB g β hc B)];simp only[A6,vK,C6,Ck]
 | succ R=>
  unfold ER;rw[IS _ (TA g β hc B R),Xw];simp only[Xu]
  have D (i:vB (2*(R+1)+1)):A6 (Bh e g (2*(R+1)))
    (λ q=>D5 g β hc R (C2 g (2*R+1) i q))=
    C6 g β hc e (R+1):=by
   exact Mz e C g (2*R+1) i (D5 g β hc R)
  simp_rw [D]
  rw[←xp,MZ,qo]
lemma T4(e:Ap (G:=G) (ι:=ι))(C:e*e=e)(B:∀x y,β x y=-β y x)(D:∀(r s:ℤ) x y,β (g^r*x) (g^s*y)=β x y+s-r)(R:l):2*C6 g β hc e (R+1)=C6 g β hc e R:=by rw[T5 g β hc e C B D,J4 g β hc e C B]
lemma T6(e:Ap (G:=G) (ι:=ι))(D:e*e=e)
  (B:∀x y,β x y=-β y x)
  (E:∀(r s:ℤ) x y,β (g^r*x) (g^s*y)=β x y+s-r) (R:l):
  C6 g β hc e R=(2:yZ)⁻¹^R*Ck e g 0:=by
 induction R with
 | zero=>simp[C6]
 | succ R Z=>
  have C:=T4 g β hc e D B E R;rw[Z]at C;rw[vQ]
  linear_combination (1/2:yZ)*C
lemma Pf(e:Ap (G:=G) (ι:=ι))(C:e*e=e)(B:∀x y,β x y=-β y x)(D:∀(r s:ℤ) x y,β (g^r*x) (g^s*y)=β x y+s-r)(R:l):ER g β hc e R=(2:yZ)⁻¹^R*Ck e g 0:=by rw[J4 g β hc e C B,T6 g β hc e C B D]
end Bu
end Ab
section
open intervalIntegral
namespace Ab
namespace EM
open Aq At AP Bu
variable{G:Type*}[zi G]
def B9(g:G)(n:l):uI yZ (Ah (wC g) n):=qk yZ (zr λ p:zm ({g}:z G) × Ah (wC g) n=>ws n (Cc g p.1) p.2-p.2)
abbrev EJ(g:G)(n:l):=Ah (wC g) n ⧸ B9 g n
def Cv(g:G)(n:l):Ah (wC g) n→ₗ[yZ]EJ g n:=(B9 g n).mkQ
lemma Uu(g:G)(n:l)(c:zm ({g}:z G))(x:Ah (wC g) n):Cv g n (ws n (Cc g c) x)=Cv g n x:=by apply xu.mp;rw[←qp];exact(rn _).mpr (xr ⟨(c,x),rfl⟩)
lemma O5(g:G)(n:l){x:Ah (wC g) (n+1)}
  (B:x∈B9 g (n+1)):d n x∈B9 g n:=by
 let:zQ (wC g):=uU uV;induction B using qO with
 | mem x B=>
  obtain⟨⟨c,y⟩,rfl⟩:=B;rw[qp,J2];exact xr ⟨(c,d n y),rfl⟩
 | zero=>simp
 | add x y _ _ B Z=>simpa only[qb]using vi _ B Z
 | smul a x _ B=>simpa only[z6]using qY _ a B
def FU(g:G)(n:l):EJ g (n+1)→ₗ[yZ]EJ g n:=(B9 g (n+1)).liftQ ((Cv g n).comp (d n)) (by intro x B;change Cv g n (d n x)=0;exact(rn _).mpr (O5 g n B))
@[simp] lemma Ut (g:G)(n:l)(x:Ah (wC g) (n+1)):FU g n (Cv g (n+1) x)=Cv g n (d n x):=rfl
def CQ(g:G)(n:l):AV g n->EJ g (n+1):=jB (λ h=>Cv g (n+1) (wp (n+1) (wD g∘h))) (by
  intro h k B;obtain⟨c,C⟩:=B;have D:k=λ i=>(c:G)*h i:=funext λ i=>(C i).symm;rw[D]
  simpa only[Ch,qr,Jr]using
   (Uu g (n+1) c (wp (n+1) (wD g∘h))).symm)
@[simp] lemma TX (g:G)(n:l)(h:yW n->G):CQ g n (uq _ h)=Cv g (n+1) (wp (n+1) (wD g∘h)):=rfl
lemma Uh(g:G)(n:l)(h:yW n->G):wD g∘wB g n h=(wD g∘h)∘ur (n+1):=by
 funext i;refine uY ?_ (λ j=>?_) i
 ·simp only[qF,Ec,bU];apply(D7 g _ _).mpr;exact⟨-1,by simp[←zd]⟩
 ·simp only[qF,Eb,Il]
lemma TY(g:G)(n:l)(q:AV g n):CQ g n (CP g n q)=(-1:yZ)^n•CQ g n q:=by
 induction q using uf with|_ h=>
  change Cv g (n+1) (wp (n+1) (wD g∘wB g n h))=_;rw[Uh,Fd];simp[sign_finRotate,u5,←mz yZ]
section
variable{ι:Type*}[z2 ι]
def B3(e:Ap (G:=G) (ι:=ι))(g:G)(n:l):EJ g (n+1):=qA yZ (CQ g n) (Bh e g n)
lemma TV(e:Ap (G:=G) (ι:=ι))(g:G)(n:l):B3 e g n=(-1:yZ)^n•B3 e g n:=by
 have B:=vJ (qA yZ (CQ g n))
  (FP e g n)
 rw[qK,xm]at B
 swap
 ·intro q;simp
 swap
 ·intro q a b;exact bS a b _
 simp only[TY]at B
 simp_rw [f9 _ ((-1:yZ)^n)]at B
 have C:(Bh e g n).sum (λ a b=>
   (-1:yZ)^n•(b•CQ g n a))=(-1:yZ)^n•B3 e g n:=by
  simp only[B3,qK,qX,xi]
 rw[C]at B;exact B.symm
lemma TU(e:Ap (G:=G) (ι:=ι))(g:G)(R:l):B3 e g (2*R+1)=0:=by
 have B:=TV e g (2*R+1);rw[JC R,neg_one_smul]at B
 have C:(2:yZ)•B3 e g (2*R+1)=0:=by
  rw[two_smul];exact eq_neg_iff_add_eq_zero.mp B
 exact(smul_eq_zero.mp C).resolve_left (by norm_num)
end
lemma TW(g:G)(n:l)(q:AV g (n+1)):FU g (n+1) (CQ g (n+1) q)=∑i:vB (n+2),(-1:yZ)^i.1•CQ g n (C2 g n i q):=by
 induction q using uf with|_ h=>
  change Cv g (n+1) (d (n+1) (wp (n+2) (wD g∘h)))=_;rw[Dl,qa];simp only[z6];rfl
variable{ι:Type*}[z2 ι]
lemma TS(e:Ap (G:=G) (ι:=ι))(B:e*e=e)(g:G)(n:l):FU g (n+1) (B3 e g (n+1))=∑i:vB (n+2),(-1:yZ)^i.1•B3 e g n:=by
 unfold B3;rw[ro];simp only[qF,TW,qK,qX]
 simp_rw [xi]
 rw[v8];apply zX rfl;intro i _
 simp_rw [f9 _ ((-1:yZ)^i.1)]
 have Z:(qA yZ ((CQ g n)∘C2 g n i))
   (Bh e g (n+1))=(qA yZ (CQ g n))
   (Bh e g n):=by
  rw[←Finsupp.linearCombination_mapDomain,Ll e B]
 simp only[qK,qX,qF]at Z;simpa only[xi]using vJ (λ x=>(-1:yZ)^i.1•x) Z
lemma TT(e:Ap (G:=G) (ι:=ι))(B:e*e=e)(g:G)(R:l):FU g (2*R+2) (B3 e g (2*(R+1)))=0:=by change FU g ((2*R+1)+1) (B3 e g ((2*R+1)+1))=0;rw[TS e B];simp only[TU,uO,lM]
variable(g:G)(β:G->G->yZ)(hc:∀(c:zm ({g}:z G)) h k,β (c*h) (c*k)=β h k)(hl:∀(r s:ℤ) h k,β (g^r*h) (g^s*k)=β h k+s-r)
def Ig(R:l):EJ g (2*R+1)→ₗ[yZ]yZ:=(B9 g (2*R+1)).liftQ (CK g R β) (by
  intro x B;change CK g R β x=0;induction B using qO with
  | mem x B=>
   obtain⟨⟨c,y⟩,rfl⟩:=B;rw[qp,JT g R β hc hl,vM]
  | zero=>exact qs _
  | add x y _ _ B Z=>rw[qb,B,Z,vN]
  | smul a x _ B=>rw[z6,B,uO])
lemma Us(R:l)(q:AV g (2*R)):Ig g β hc hl R (CQ g (2*R) q)=E1 g β hc R q:=by
 induction q using uf with|_ h=>
  exact OT g R β hl h
lemma Ur(e:Ap (G:=G) (ι:=ι))(C:e*e=e)(B:∀h k,β h k=-β k h)(R:l):Ig g β hc hl R (B3 e g (2*R))=(2:yZ)⁻¹^R*Ck e g 0:=by unfold B3;rw[ro];simp only[qF,Us,qK,zl];exact Pf g β hc e C B hl R
end EM
namespace Bu
section
variable{G:Type*}[zi G]
abbrev Fg(g:G):=zm ({g}:z G)
def Gq(g:G):Fg g:=⟨g,xC.mpr rfl⟩
lemma RA(g:G)(c:Fg g):jC (Gq g) c:=by apply z3;exact(F7.Gc g c).eq
def wv(g:G):uX (Fg g):=qI (Gq g)
instance XT(g:G):(wv g).Normal where
 conj_mem a ha c:=by
  obtain⟨r,rfl⟩:=ld.mp ha;have hc:=(RA g c).zpow_left r;rw[←hc.eq,f8];exact(qI (Gq g)).zpow_mem (xO _) r
abbrev Cz(g:G):=Fg g ⧸ wv g
def Js(g:G):Fg g→*q2 (wC g) where
 toFun c:={
  toFun:=Cc g c
  invFun:=Cc g c⁻¹
  left_inv y:=by rw[←Hg,kL,Hh]
  right_inv y:=by rw[←Hg,nD,Hh]}
 map_one':=rp (Hh g)
 map_mul' c d:=rp (Hg g c d)
lemma O3(g:G):wv g<=(Js g).ker:=by
 rintro c B;obtain⟨r,rfl⟩:=ld.mp B;apply rp;intro y
 induction y using uf with|_ h=>
  change wD g (g^r*h)=wD g h;apply(D7 g _ _).mpr;refine⟨-r,?_⟩;simp[←zd]
def Uv(g:G):Cz g→*q2 (wC g):=QuotientGroup.lift (wv g) (Js g) (O3 g)
instance Ym(g:G):zL (Cz g) (wC g):=mC (wC g) (Uv g)
lemma Xi(g:G)(a:Cz g)(y:wC g)(B:a•y=y):a=1:=by
 induction a using uf with|_ c=>
  induction y using uf with|_ h=>
   apply(QuotientGroup.eq_one_iff c).mpr;change wD g ((c:G)*h)=wD g h at B;obtain⟨r,E⟩:=(D7 g _ _).mp B
   have D:g^r*(c:G)=1:=by
    apply nG (b:=h);simpa only[zd,qo]using E
   have C:c=(Gq g)^(-r):=by
    apply z3;change(c:G)=g^(-r);rw[zpow_neg];exact eq_inv_of_mul_eq_one_right D
   rw[C];exact(wv g).zpow_mem (xO _) _
lemma ML(g:G)(y:wC g):zN (λ a:Cz g=>a•y):=by
 intro a b B;change a•y=b•y at B;have C:(b⁻¹*a)•y=y:=by rw[x1,B,qj]
 exact(fH.mp (Xi g _ y C)).symm
end
variable{G:Type*}[zi G]
def BY(g s:G):wC g->wC g:=Quotient.map' (λ h=>h*s) (by intro h k B;obtain⟨r,C⟩:=(D7 g h k).mp (ja B);apply kk;apply(D7 g _ _).mpr;exact⟨r,by rw[←zd,C]⟩)
@[simp] lemma X8 (g s h:G):BY g s (wD g h)=wD g (h*s):=rfl
@[simp] lemma LN (g:G)(y:wC g):BY g 1 y=y:=by
 induction y using uf with|_ h=>
  change wD g (h*1)=wD g h;rw[vK]
lemma Ik(g s t:G)(y:wC g):BY g (s*t) y=BY g t (BY g s y):=by
 induction y using uf with|_ h=>
  change wD g (h*(s*t))=wD g ((h*s)*t);rw[zd]
lemma LZ(g:G)(a:Cz g)(s:G)(y:wC g):a•BY g s y=BY g s (a•y):=by
 induction a using uf with|_ c=>
  induction y using uf with|_ h=>
   change wD g ((c:G)*(h*s))=wD g (((c:G)*h)*s);rw[zd]
def Ci(g:G)(S:w G)(C:∀s∈S,s⁻¹∈S):zK (wC g) where
 Adj y pZ:=y≠pZ/\∃s∈S,BY g s y=pZ
 symm:=⟨by
  rintro y pZ ⟨B,s,D,rfl⟩;refine⟨B.symm,s⁻¹,C s D,?_⟩;rw[←Ik,nD,LN]⟩
 loopless:=⟨by rintro y ⟨h,_⟩;exact h rfl⟩
lemma V6(g:G)(S:w G)(B:∀s∈S,s⁻¹∈S)(y R:wC g):(Ci g S B).Adj y R↔y≠R/\∃s∈S,BY g s y=R:=Iff.rfl
lemma L8(g:G)(S:w G)(E:∀s∈S,s⁻¹∈S)(a:Cz g)(y R:wC g):(Ci g S E).Adj (a•y) (a•R)↔(Ci g S E).Adj y R:=by
 simp only[V6,Ne,smul_left_cancel_iff];constructor
 ·rintro⟨B,s,D,C⟩;exact⟨B,s,D,(mI a) (by change a•BY g s y=a•R;rw[LZ];exact C)⟩
 ·rintro⟨B,s,D,C⟩;exact⟨B,s,D,by rw[←LZ,C]⟩
scoped instance Yk (g:G) (S:w G) (hS:∀s∈S,s⁻¹∈S):(Ci g S hS).LocallyFinite:=λ y=>by classical exact((S.image (BY g · y)).finite_toSet.subset
  (by rintro _ ⟨_,s,hs,rfl⟩;exact qJ _ hs)).fintype
open scoped Ab.Bu
lemma V8(g:G)(S:w G)(B:∀s∈S,s⁻¹∈S)
  (y:wC g):(Ci g S B).degree y<=S.card:=by
 calc (Ci g S B).degree y=((Ci g S B).neighborFinset y).card:=rfl
  _<=(S.image (λ s=>BY g s y)).card:=qe (by
   intro R D;obtain⟨_,s,C,rfl⟩:=(SimpleGraph.mem_neighborFinset _ _ _).mp D;exact qJ _ C)
  _<=S.card:=qM
lemma V9(g:G)(S:w G)
  (C:∀s∈S,s⁻¹∈S) (s:G) (B:s∈kl (S:z G)):
  ∀y,(Ci g S C).Reachable y (BY g s y):=by
 induction B using Subgroup.closure_induction with
 | mem s B=>
  intro y;by_cases D:y=BY g s y
  ·rw[←D]
  ·exact(show(Ci g S C).Adj y (BY g s y) from⟨D,s,B,rfl⟩).reachable
 | one=>intro y;rw[LN]
 | mul a b Z U ia ib=>
  intro y;rw[Ik];exact(ia y).trans (ib (BY g a y))
 | inv a Z ia=>
  intro y;have h:=(ia (BY g a⁻¹ y)).symm;simpa[←Ik]using h
lemma V7(g:G)(S:w G)(B:∀s∈S,s⁻¹∈S)(C:kl (S:z G)=⊤):(Ci g S B).Connected:=by
 have:vF (wC g):=⟨wD g 1⟩;refine⟨?_⟩;intro y R
 induction y using uf with|_ a=>
  induction R using uf with|_ b=>
   have h:=V9 g S B (a⁻¹*b) (by rw[C];trivial) (wD g a)
   change(Ci g S B).Reachable (wD g a) (wD g b);simpa[zd]using h
scoped instance Yn (g:G):zZ (Cz g) (wC g) where
 left_cancel' a _ _ he:=(mI a) he
 right_cancel' _ _ x he:=(ML g x) he
end Bu
section
section
variable{G:Type*}[zi G]
omit [zi G] in
lemma Wt{ι:Type*}[z2 ι](e:AP.Ap (G:=G) (ι:=ι))(s:G):(un e).coeff s=un (AP.wy e s):=by simp only[un,rq,ms,xR,AP.wy]
lemma NX(g:G)(a:qw yZ G):Cd g a=∑ᶠ s∈{s:G|vW s g},a.coeff s:=by
 unfold Cd;simp only[qP,f1]
 symm
 apply finsum_eq_sum_of_support_subset;intro s B;by_contra h;have C:=qD.mp h;simp[C]at B
lemma Wn{ι:Type*}[z2 ι](e:AP.Ap (G:=G) (ι:=ι))(B:e*e=e)(g:G):AP.Ck e g 0=Cd g (un e):=by rw[AP.Wm e B g 0,NX];simp only[Wt]
lemma VV(a:qw yZ G)(P:G->Prop)(B:∀h k,vW h k->(P h↔P k))(J:∀h,P h->Cd h a=0):a.coeff.sum (λ h R=>if P h then R else 0)=0:=by
 rw[qX]
 rw[←mi (s:=a.coeff.support)
   (t:=a.coeff.support.image jd)
   (λ i Z=>qJ _ Z)]
 apply xq;intro q F;obtain⟨h,K,rfl⟩:=zS.mp F;by_cases D:P h
 ·have E:(∑i∈a.coeff.support with jd i=jd h,
    if P i then a.coeff i else 0)=Cd h a:=by
   rw[Cd,qX,l6];apply zX rfl;intro i _;simp only[mJ];by_cases C:vW i h
   ·simp only[C,jG,(B i h C).mpr D]
   ·simp only[C,x2]
  rw[E,J h D]
 ·apply xq;intro i Z;have C:=mJ.mp (zU.mp Z).2;simp only[(B i h C).not.mpr D,x2]
end
variable{G:Type*}[zi G]{ι:Type*}[z2 ι]
lemma Qa[Group.FG G](e:AP.Ap (G:=G) (ι:=ι)):∃S:w G,(∀s∈S,s⁻¹∈S)/\kl (S:z G)=⊤/\AP.support e⊆S:=by
 obtain⟨T,D,C⟩:=Group.fg_iff.mp (inferInstance:Group.FG G);let U:=C.toFinset∪AP.support e;let S:=U∪U.image Inv.inv;refine⟨S,?_,?_,?_⟩
 ·intro s B;rcases Finset.mem_union.mp B with B|B
  ·exact v2 _ (qJ _ B)
  ·obtain⟨u,E,rfl⟩:=zS.mp B;exact v3 _ (by simpa only[j8]using E)
 ·apply j4;rw[←D];apply Subgroup.closure_mono;intro s B;exact v3 _ (v3 _ (C.mem_toFinset.mpr B))
 ·intro s B;exact v3 _ (v2 _ B)
def Du(K:uX G)(e:AP.Ap (G:=G) (ι:=ι)):AP.Ap (G:=K) (ι:=ι):=λ i j=>MonoidAlgebra.comapDomain uo kY (e i j)
lemma LK(K:uX G)(e:AP.Ap (G:=G) (ι:=ι))(C:∀s∈AP.support e,s∈K):(Du K e).map (x5 yZ K.subtype)=e:=by apply rr;intro i j;apply MonoidAlgebra.mapDomain_comapDomain;intro s B;exact⟨⟨s,C s (AP.Kb e i j B)⟩,rfl⟩
lemma UV(K:uX G)(e:AP.Ap (G:=G) (ι:=ι))(B:e*e=e)(E:∀s∈AP.support e,s∈K):Du K e*Du K e=Du K e:=by
 have D:=MonoidAlgebra.mapDomain_injective (R:=yZ) (f:=(K.subtype:K->G)) kY
 have C:(Du K e*Du K e).map (x5 yZ K.subtype)=
   (Du K e).map (x5 yZ K.subtype):=by
  rw[Matrix.map_mul,LK K e E,B]
 apply rr;intro i j;apply D;exact uk (uk C i) j
lemma SD(K:uX G)(e:AP.Ap (G:=G) (ι:=ι))(B:∀s∈AP.support e,s∈K):x5 yZ K.subtype (un (Du K e))=un e:=by simp only[un,rq,qa];apply zX rfl;intro i _;exact uk (uk (LK K e B) i) i
lemma NY(K:uX G)(a:qw yZ K)(g:G):Cd g (x5 yZ K.subtype a)=a.coeff.sum (λ h R=>if vW (h:G) g then R else 0):=by
 unfold Cd;rw[MonoidAlgebra.mapDomainRingHom_apply,MonoidAlgebra.coeff_mapDomain];apply xm
 ·intro h;simp
 ·intro h R J;split_ifs <;> simp
end
namespace EM
section
open Aq At AP Bu Aa
open scoped Pointwise Ab.Bu
variable{G:Type*}[zi G]{ι:Type*}[z2 ι]
lemma WW{Y:Type*}(o:zK Y)(n:l)(v:yW n->Y)(D:∀i:vB n,v i.castSucc=v i.succ\/o.Adj (v i.castSucc) (v i.succ)):(o.induce (↑(zE.image v):z Y)).Connected:=by
 let u (i:yW n):(↑(zE.image v):z Y):=⟨v i,qJ v (qE i)⟩
 have B (i:yW n):(o.induce (↑(zE.image v):z Y)).Reachable (u 0) (u i):=by
  induction i using rh with
  | zero=>exact SimpleGraph.Reachable.rfl
  | succ i Z=>
   apply Z.trans;rcases D i with E|U
   ·have C:u i.castSucc=u i.succ:=z3 E;rw[C]
   ·exact(show(o.induce (↑(zE.image v):z Y)).Adj (u i.castSucc) (u i.succ) from U).reachable
 have:vF (↑(zE.image v):z Y):=⟨u 0⟩;refine⟨?_⟩;intro x y;obtain⟨i,_,Z⟩:=zS.mp x.2;obtain⟨j,_,F⟩:=zS.mp y.2;have G:u i=x:=z3 Z;have J:u j=y:=z3 F;rw[←G,←J];exact(B i).symm.trans (B j)
lemma T0(e:Ap (G:=G) (ι:=ι))(g:G)(S:w G)(E:∀s∈S,s⁻¹∈S)(B:support e⊆S)(n:l)(q:AV g n)(F:q∈(Bh e g n).support):((Ci g S E).induce (↑(zE.image (wD g∘q.out)):z (wC g))).Connected:=by
 apply WW;intro i;by_cases C:wD g (q.out i.castSucc)=wD g (q.out i.succ)
 ·exact Or.inl C
 ·apply Or.inr;refine⟨C,BQ g n q.out i.castSucc,B ?_,?_⟩
  ·apply My e g n q.out;have D:Eu e g n q≠0:=qB.mp F;rw[←li q]at D;exact D
  ·rw[Ep];change wD g (q.out i.castSucc*((q.out i.castSucc)⁻¹*q.out i.succ))=wD g (q.out i.succ);rw[fM]
def ED(e:Ap (G:=G) (ι:=ι))(g:G)(n:l):w (w (wC g)):=(((Bh e g n).support).filter (λ q=>zN (wD g∘q.out))).image (λ q=>zE.image (wD g∘q.out))
lemma Wk(e:Ap (G:=G) (ι:=ι))(g:G)(n:l)(q:AV g n)(C:q∈(Bh e g n).support)(B:zN (wD g∘q.out)):zE.image (wD g∘q.out)∈ED e g n:=by exact zS.mpr ⟨q,zU.mpr ⟨C,B⟩,rfl⟩
def DR(e:Ap (G:=G) (ι:=ι))(g:G)(n:l):zG (wC g):=Bc (H:=Cz g) (ED e g n)
lemma Mh(e:Ap (G:=G) (ι:=ι))(g:G)(n:l){t:w (wC g)}(C:t∈ED e g n):t.card=n+1:=by obtain⟨q,B,rfl⟩:=zS.mp C;rw[qZ _ (zU.mp B).2,xU,xo]
lemma TZ(e:Ap (G:=G) (ι:=ι))(g:G)(S:w G)(B:∀s∈S,s⁻¹∈S)(C:support e⊆S)(n:l):∀s∈(DR e g n).faces,∃Z∈(DR e g n).faces,s⊆Z/\Z.card=n+1/\((Ci g S B).induce (Z:z (wC g))).Connected:=by
 apply HI
 ·exact L8 g S B
 ·intro t D;refine⟨Mh e g n D,?_⟩;obtain⟨q,E,rfl⟩:=zS.mp D;exact T0 e g S B C n q (zU.mp E).1
def Er(e:Ap (G:=G) (ι:=ι))(g:G)(n:l):Ah (wC g) (n+1):=qA yZ (λ q:AV g n=>wp (n+1) (wD g∘q.out)) (Bh e g n)
lemma KQ(e:Ap (G:=G) (ι:=ι))(g:G)(n:l):Cv g (n+1) (Er e g n)=B3 e g n:=by unfold Er B3;rw[ro];congr 2;funext q;change Cv g (n+1) (wp (n+1) (wD g∘q.out))=CQ g n q;rw[←TX,li]
lemma HR(e:Ap (G:=G) (ι:=ι))(g:G)(n:l)[zQ (wC g)]:Er e g n∈(AY (DR e g n)).AA (n+1):=by
 unfold Er qA;simp only[Finsupp.lsum_apply,qX];apply vj;intro q C;change(Bh e g n) q•wp (n+1) (wD g∘q.out)∈_;by_cases B:zN (wD g∘q.out)
 ·apply qY;apply Complex.Fc;apply lf;apply HJ (ED e g n)
  ·convert Wk e g n q C B using 1;congr 1;exact jx _ _
  ·exact q3.mpr zs
 ·simp only[EH _ B,uO];exact mK _
end
open Aq At AP Bu Aa
open scoped Ab.Bu
variable{G:Type*}[zi G]
lemma Ui(g:G)[zQ (wC g)]
  (K:Complex (wC g)) (C:K.Cn (H:=Cz g)) (n:l)
  (x:Ah (wC g) n) (B:x∈B9 g n):
  K.BR n x∈K.B9 C n:=by
 induction B using qO with
 | mem x B=>
  obtain⟨⟨c,R⟩,rfl⟩:=B;let h:Cz g:=jb c;change K.BR n (ws n (λ y=>h•y) R-R)∈K.B9 C n
  have D:K.BR n (ws n (λ y=>h•y) R-R)=
    (⟨ws n (λ y=>h•y) (K.BR n R),K.Ii C n h (K.BR n R).2⟩:K.AA n)-K.BR n R:=by
   apply z3;simp only[qp,mF,K.Lu C]
  rw[D];exact xr ⟨(h,K.BR n R),rfl⟩
 | zero=>rw[qs];exact mK _
 | add x y _ _ B Z=>rw[qb];exact vi _ B Z
 | smul a x _ B=>rw[z6];exact qY _ a B
lemma RY{ι:Type*}[z2 ι](e:Ap (G:=G) (ι:=ι))(C:e*e=e)(g:G)(R:l)[zQ (wC g)](B:(AY (DR e g (2*(R+1)))).Cn (H:=Cz g)):(⟨d (2*(R+1)) (Er e g (2*(R+1))),(AY (DR e g (2*(R+1)))).DH _ (HR e g _)⟩:(AY (DR e g (2*(R+1)))).AA (2*(R+1)))∈(AY (DR e g (2*(R+1)))).B9 B (2*(R+1)):=by
 let K:=AY (DR e g (2*(R+1)))
 have J:Cv g (2*(R+1)) (d (2*(R+1)) (Er e g (2*(R+1))))=0:=by
  rw[←Ut,KQ];exact TT e C g R
 have F:=(rn _).mp J;have E:=Ui g K B (2*(R+1)) _ F;have D:=K.DH (2*(R+1)) (HR e g _)
 convert E using 1;apply z3;exact(K.Ie _ D).symm
end EM
end Ab
end
open scoped ComplexInnerProductSpace
namespace EN.F6
abbrev AU(G:Type*):=lp (λ _:G=>yZ) 2
def ww{X:Type*}(s:q2 X):AU X ≃ₗᵢ[yZ] AU X where
 toFun x:=⟨λ i=>x (s.symm i),memℓp_gen <|
  (s.symm.summable_iff).mpr (x.2.summable (by norm_num))⟩
 invFun x:=⟨λ i=>x (s i),memℓp_gen <|
  (s.summable_iff).mpr (x.2.summable (by norm_num))⟩
 left_inv x:=by ext i;simp
 right_inv x:=by ext i;simp
 map_add' x y:=by ext i;rfl
 map_smul' a x:=by ext i;rfl
 norm_map' x:=by
  rw[lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num)]
  congr 1;exact s.symm.tsum_eq (λ i=>‖x i‖^(2:jF).toReal)
variable{G:Type*}[zi G]
def DN(g:G):AU G ≃ₗᵢ[yZ] AU G:=ww (Equiv.mulLeft g)
def Bn(g:G):AU G ≃ₗᵢ[yZ] AU G:=ww (mb g)
@[simp] lemma Se (g:G)(x:AU G)(h:G):DN g x h=x (g⁻¹*h):=rfl
@[simp] lemma UZ (g:G)(x:AU G)(h:G):Bn g x h=x (h*g⁻¹):=rfl
lemma Sf(g h:G)(x:AU G):DN g (Bn h x)=Bn h (DN g x):=by ext k;simp[zd]
@[simp] lemma U0 (g:G)(x:AU G):Bn g (Bn g⁻¹ x)=x:=by ext k;simp[zd]
def KO:G→*(AU G→L[yZ] AU G) where
 toFun g:=(DN g).toContinuousLinearEquiv.toContinuousLinearMap
 map_one':=by ext x h;simp
 map_mul' g h:=by ext x k;simp[zd]
@[simp] lemma XW (g:G)(x:AU G):KO g x=DN g x:=rfl
def CJ:qw yZ G→ₐ[yZ] (AU G→L[yZ] AU G):=mL yZ _ G KO
lemma Hn(a:qw yZ G)(x:AU G):CJ a x=∑g∈a.coeff.support,a.coeff g•DN g x:=by simp[CJ,mM,qX]
lemma OK(a:qw yZ G)(g:G)(x:AU G):CJ a (Bn g x)=Bn g (CJ a x):=by simp only[Hn,qa,z6,Sf]
def wE(g:G):AU G:=lp.single 2 g 1
omit [zi G] in
@[simp] lemma Pb (g h:G):wE g h=if h=g then 1 else 0:=by simp[wE,lp.single_apply,Pi.single_apply]
@[simp] lemma KP (g h:G):DN g (wE h)=wE (g*h):=by ext k;simp[inv_mul_eq_iff_eq_mul]
@[simp] lemma LO (g h:G):Bn g (wE h)=wE (h*g):=by ext k;simp[mul_inv_eq_iff_eq_mul]
lemma JS(a:qw yZ G)(g:G):CJ a (wE 1) g=a.coeff g:=by
 simp only[Hn,KP,vK,lp.coeFn_sum,xS,lp.coeFn_smul,Pi.smul_apply,zl,Pb,kF,vK,x7]
 rw[Finset.sum_ite_eq]
 split_ifs with Z
 ·rfl
 ·exact(qD.mp Z).symm
omit [zi G] in
lemma KE(g:G)(x:AU G):inner yZ (wE g) x=x g:=by simp[wE,lp.inner_single_left]
lemma Wu(a:qw yZ G)(T:AU G→L[yZ] AU G)(B:∀g x,T (Bn g x)=Bn g (T x)):T (CJ a (wE 1)) 1=CJ a (T (wE 1)) 1:=by
 simp only[Hn,qa,z6,KP,vK]
 have C (g:G):T (wE g)=Bn g (T (wE 1)):=by
  simpa only[LO,qo]using B g (wE 1)
 change(∑g∈a.coeff.support,a.coeff g•T (wE g)) 1=(∑g∈a.coeff.support,a.coeff g•DN g (T (wE 1))) 1
 have Z (g:G):T (wE g) 1=DN g (T (wE 1)) 1:=by
  rw[C];simp only[UZ,Se,qo,vK]
 simp only[lp.coeFn_sum,xS,lp.coeFn_smul,Pi.smul_apply,Z]
lemma Uj(M:uI yZ (AU G))[M.HasOrthogonalProjection]
  (B:∀g x,x∈M->Bn g x∈M) (g:G) (x:AU G):
  M.starProjection (Bn g x)=Bn g (M.starProjection x):=by
 apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
 ·exact B g _ (M.starProjection_apply_mem x)
 ·intro R C
  calc
   inner yZ (Bn g x-Bn g (M.starProjection x)) R=inner yZ (Bn g (x-M.starProjection x))
      (Bn g (Bn g⁻¹ R)):=by rw[qp,U0]
   _=inner yZ (x-M.starProjection x) (Bn g⁻¹ R):=(Bn g).inner_map_map _ _
   _=0:=M.starProjection_inner_eq_zero x _ (B _ _ C)
lemma RL(a:qw yZ G)(R:a*a=a)(L:a.coeff 1=0):a=0:=by
 let E:=CJ a
 have K (x:AU G):E (E x)=E x:=by
  change(CJ a*CJ a) x=CJ a x;rw[←uL,R]
 let M:uI yZ (AU G):=(E-1).ker
 have memM (x:AU G):x∈M↔E x=x:=by
  change(E-1) x=0↔_;simp only[sub_apply,one_apply_eq_self,xu]
 have N (x:AU G):E (M.starProjection x)=M.starProjection x:=(memM _).mp (M.starProjection_apply_mem x)
 have F (x:AU G):M.starProjection (E x)=E x:=mN.mpr ((memM _).mpr (K x))
 have P (g:G) (x:AU G) (Z:x∈M):Bn g x∈M:=by
  apply(memM _).mpr;change CJ a (Bn g x)=Bn g x;rw[OK,(memM x).mp Z]
 have B:=Uj M P
 have S:(M.starProjection (wE 1)) 1=0:=by
  have h:=Wu a M.starProjection B;change M.starProjection (E (wE 1)) 1=E (M.starProjection (wE 1)) 1 at h;rw[F,N]at h;rw[←h];exact(JS a 1).trans L
 have J:M.starProjection (wE 1)=0:=by
  apply(inner_self_eq_zero (𝕜:=yZ)).mp;rw[M.inner_starProjection_left_eq_right];rw[mN.mpr (M.starProjection_apply_mem _)];exact(KE _ _).trans S
 have C (g:G):M.starProjection (wE g)=0:=by
  have h:=B g (wE 1);rw[LO,qo,J,qs]at h;exact h
 have Q (x:AU G):M.starProjection x=0:=by
  ext g;have h:=M.inner_starProjection_left_eq_right (wE g) x;rw[C,fA,KE]at h;exact h.symm
 have D:E (wE 1)=0:=(F _).symm.trans (Q _);ext g;change a.coeff g=0;rw[←JS];change E (wE 1) g=0;rw[D];rfl
end EN.F6
end Ad
section
open scoped Pointwise
namespace DV
def H1{A B:Prop}(_:OMA.Eh.H4=(A->B)):Prop:=A
end DV
end
section
open Ad Ad.Ab
open Ad.Ab.Aq Ad.Ab.At Ad.Ab.Aa
open Ad.Ab.Aa.Ai
open scoped Pointwise
namespace DV
set_option maxHeartbeats 1000000 in
lemma Ow(W:H1 rfl){H Y:Type}[zi H][zV H][zV Y][zQ Y][zL H Y][zZ H Y](y:Y)(G:zK Y)[G.LocallyFinite](V:G.Connected)(P:∀(h:H) u v,G.Adj (h•u) (h•v)↔G.Adj u v)(D n:l)(L:2<=D)(R:∀y,zx (G.neighborSet y)<=D)(X:EG D<=n)(T:w (w Y))(N:∀t∈T,t.card=n+1/\(G.induce (t:z Y)).Connected)(K:=Bc (H:=H) T)(b:K=Bc (H:=H) T:=by rfl)
  (f:(AY K).Cn (H:=H))
  (I:Ah Y (n+1)→ₗ[yZ]yZ)
  (g:∀(h:H) x,I (ws (n+1) (λ y=>h•y) x)=I x)
  (i:∀x,I (d (n+1) x)=0)
  (c:(AY K).AA (n+1))
  (r:(⟨d n c,(AY K).DH n c.2⟩:(AY K).AA n)
   ∈(AY K).B9 f n):I c=0:=by
 subst K;by_contra Z;have a:=bG.mpr Z;have Q:=W H Y y G V P D n L R X T N d Dl
 let S:=λ k=>qk yZ {x | ∃v:vB k->Y,(zE.image v∈ua ∅ {s:w Y|s.Nonempty/\∃h:H,∃t∈T,s⊆h•t})/\wp k v=x}
 have M k:S k=(AY (Bc (H:=H) T)).AA k:=by
  dsimp[S,Complex.AA,AY,Bc,wp];congr!
 have E k (x:(AY (Bc (H:=H) T)).AA k):x.1∈S k:=by rw[M];exact x.2
 obtain⟨A,J,F,C,B⟩:=Q ⟨c.1,E _ c⟩ I _ a
 have U:=VA _ f (λ k=>(A k).comp ((AY _).AA k).subtype)
  (λ x=>J x) (λ k x=>F k x (E _ x))
  (λ k h x=>C k h x (E _ x)) n I g i c r
 exact(jK B) (vJ norm U)
end DV
end
namespace Ad
section
open intervalIntegral
namespace Ab
namespace EM
open Aq At AP Bu Aa Aa.Ai
open scoped Pointwise Ab.Bu
variable{G:Type}[zi G][zV G]{ι:Type}[z2 ι]
lemma Wr(d:DV.H1 rfl)(e:Ap (G:=G) (ι:=ι))(T:e*e=e)(S:w G)(F:∀s∈S,s⁻¹∈S)(X:kl (S:z G)=⊤)(P:support e⊆S)(g:G)(b:¬jA g):Ck e g 0=0:=by
 let H:=Cz g;let Y:=wC g;have:zV Y:=inferInstanceAs (zV (Quot _));have:zV H:=inferInstanceAs (zV (Quot _));let _:zQ Y:=uU uV;let D:=max 2 S.card;let M:=EG D;let n:=2*(M+1);let K:=DR e g n
 let _:Fact (∀(h:H) s,s∈K.faces->s.map (zM h).toEmbedding∈K.faces):=⟨Eo (ED e g n)⟩
 let o:=Ci g S F;have Q:o.Connected:=V7 g S F X;have E:∀(h:H) u v,o.Adj (h•u) (h•v)↔o.Adj u v:=L8 g S F;have Z:=TZ e g S F P n;obtain⟨A,N,B,C⟩:=PN g b;let I:=CK g (M+1) A;have R:(AY K).Cn (H:=H):=Jc
 have L (h:H) (c:Ah Y (n+1)):I (ws (n+1) (λ y=>h•y) c)=I c:=by
  induction h using uf with|_ h=>
   exact JT g (M+1) A B C h c
 let c:(AY K).AA (n+1):=⟨Er e g n,HR e g n⟩
 have a (t) (r:t∈ED e g n):t.card=n+1/\(o.induce (t:z Y)).Connected:=by
  have W:=Mh e g n r;obtain⟨s,_,V,f,J⟩:=Z t (HJ _ r (xM.mp (by omega)))
  exact⟨W,(zv V (by omega))▸J⟩
 have i:I c=0:=DV.Ow d (H:=H) (wD g 1) o Q E D n (bz _ _)
  (λ v=>by simpa only[jE]using
   (V8 g S F v).trans (nA 2 _)) (by dsimp[n,M];omega)
  (ED e g n) a K rfl R I L (OS g (M+1) A N) c (RY e T g M R)
 have U:Ig g A B C (M+1) (B3 e g (2*(M+1)))=0:=by
  rw[←KQ];exact i
 rw[Ur g A B C e T N (M+1)]at U;exact(bE.mp U).resolve_left (pow_ne_zero _ (inv_ne_zero (by norm_num)))
end EM
lemma NZ(J:DV.H1 rfl){G:Type}[zi G][zV G][Group.FG G]{ι:Type}[z2 ι](e:AP.Ap (G:=G) (ι:=ι))(C:e*e=e)(g:G)(F:¬jA g):Cd g (un e)=0:=by obtain⟨S,E,D,B⟩:=Qa e;rw[←Wn e C];exact EM.Wr J e C S E D B g F
lemma Nr(E:DV.H1 rfl){G:Type}[zi G]{q:l}(e:jp (vB q) (vB q) (qw yZ G))(J:e*e=e)(g:G)(L:¬jA g):Cd g (un e)=0:=by
 let K:=kl (AP.support e:z G);have D:∀s∈AP.support e,s∈K:=λ _ D=>Subgroup.subset_closure D;let _:Group.FG K:=Group.closure_finset_fg (AP.support e)
 let _:zV K:=by
  dsimp[K];rw[FreeGroup.closure_eq_range];exact(MonoidHom.rangeRestrict_surjective _).countable
 let a:=un (Du K e);rw[←SD K e D,NY];apply VV a (λ h=>vW (h:G) g)
 ·intro h k F;have C:=K.subtype.map_isConj F;exact⟨λ E=>C.symm.trans E,λ Z=>C.trans Z⟩
 ·intro h B
  apply NZ E (Du K e)
   (UV K e J D) h
  intro M;exact L (B.isOfFinOrder (K.subtype.isOfFinOrder M))
end Ab
end
namespace EN
variable{G:Type}[zi G]
def wm:qw yZ G→+*yZ:=(mL yZ yZ G 1).toRingHom
lemma N7(J:DV.H1 rfl)(E:OMA.S_mo_178849.TorsionFree G)(e:qw yZ G)(C:fa e):e=0\/e=1:=by
 have k (f:qw yZ G) (U:fa f) (W:wm f=0):f=0:=by
  refine F6.RL f U (W▸?_)
  have D (g:G):xc jd f.coeff (jd g)=
    Ab.Cd g f:=by
   simp only[Ab.Cd,xc,Finsupp.sum_apply,xQ,mJ]
  have F:wm f=f.coeff.sum λ _ R=>R:=by simp[wm,mM]
  rw[show f.coeff 1=Ab.Cd 1 f by simp[Ab.Cd],←D,F,←xm (f:=jd) (h:=λ _ R=>R) (λ _=>rfl) (λ _ _ _=>rfl),
   Finsupp.sum_eq_single (jd 1) _ (by simp)]
  intro c _ B;obtain⟨g,rfl⟩:=ConjClasses.mk_surjective c;rw[D]
  simpa[un,rq]using Ab.Nr J (q:=1) (λ _ _=>f)
   (rr λ _ _=>by change ∑_:vB 1,f*f=f;simpa using U.eq) g λ Z=>B (by rw[E g Z])
 rcases bE.mp (show wm e*(wm e-1)=0 by
  rw[kD,vK,←uL,C.eq,vM]) with N|Z
 ·exact .inl (k e C N)
 ·exact .inr (xu.mp (k (1-e) C.one_sub (by simp[xu.mp Z]))).symm
end EN
end Ad
lemma VN:OMA.Eh.H4:=by intro D G _ B e C;exact Ad.EN.N7 D B e C
end UU
end
theorem OMA.solution : type_of% @OMA.S_mo_178849.main :=OMA.Eh.main UU.VK UU.VL UU.VM UU.VN
