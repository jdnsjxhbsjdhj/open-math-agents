import OMAStatements.S_oeis_a305058
open _root_ renaming CommRing->Cg,DecidableEq->DE,Disjoint->Dt,Fin->FF,Finset->Fs,Fintype->ff,
 Int->Z,List->Li,Nat->N,NeZero->NZ,Real->R,Set->ST,Squarefree->Sf,ZMod->Zm,abs_le->al,abs_mul->AB,
 abs_nonneg->aN,abs_of_nonneg->Ab,abs_zero->az,add_assoc->aA,add_comm->AC,add_le_add->aL,
 add_mul->aMM,add_nonneg->AD,add_sub_cancel_right->At,add_zero->AZ,congrArg->cG,div_eq_mul_inv->dI,
 div_le_div_iff₀->df,div_le_div_of_nonneg_left->dL,div_le_div_of_nonneg_right->dR,div_le_iff₀->di,
 div_lt_iff₀->DF,div_mul_eq_mul_div->dD,div_nonneg->DN,div_one->de,dvd_mul_left->Dv,
 dvd_mul_of_dvd_left->dv,dvd_mul_of_dvd_right->dr,dvd_mul_right->DR,dvd_pow_self->Df,eq_or_ne->eN,
 harmonic_eq_sum_Icc->Ha,if_neg->iN,if_pos->iP,inv_anti₀->iA,inv_div->ID,le_abs_self->lS,
 le_antisymm->lAA,le_div_iff₀->lI,le_inv_comm₀->lc,le_max_left->LL,le_max_right->lR,
 le_mul_of_one_le_left->lML,le_mul_of_one_le_right->lMR,le_of_mul_le_mul_left->LML,
 le_of_mul_le_mul_right->LMR,le_of_pow_le_pow_left₀->lPL,le_rfl->lr,le_self_pow₀->LW,le_trans->lT,
 lt_irrefl->LI,lt_of_le_of_ne->LN,lt_of_lt_of_le->ll,lt_trans->lTT,mul_add->md,mul_assoc->ma,
 mul_comm->mc,mul_div_assoc->Mu,mul_dvd_mul_left->mD,mul_dvd_mul_right->MT,mul_inv->Mv,
 mul_inv_cancel₀->Ml,mul_le_mul->mM,mul_le_mul_of_nonneg_left->mL,mul_le_mul_of_nonneg_right->mR,
 mul_le_of_le_one_left->mLL,mul_le_of_le_one_right->MLR,mul_left_comm->mLC,
 mul_lt_mul_of_pos_left->ml,mul_lt_mul_of_pos_right->mLR,mul_ne_zero->mZ,mul_nonneg->mN,mul_one->mO,
 mul_pos->mP,mul_pow->MP,mul_right_cancel₀->mRC,mul_right_comm->MRC,ne_zero_of_dvd_ne_zero->nz,
 not_lt->nt,nsmul_eq_mul->nM,one_div->oD,one_div_le_one_div_of_le->OL,one_le_pow₀->oP,one_mul->oM,
 one_ne_zero->oZ,pow_add->pA,pow_le_pow_left₀->pL,pow_le_pow_right₀->Po,pow_mul->PM,pow_ne_zero->pz,
 pow_nonneg->pN,pow_pos->pP,pow_succ->PS,pow_zero->PZ,reduceIte->rI,smul_eq_mul->SM,sq_nonneg->sQ,
 sub_add_cancel->SA,sub_nonneg->sn,sub_self->su,sub_zero->SZ,summable_geometric_of_lt_one->sO,
 tendsto_natCast_atTop_atTop->tT,true_and->tA,tsum_geometric_of_lt_one->tO,zero_add->zA,
 zero_le_one->zo,zero_pow->zP
open Nat renaming Coprime->NC,add_le_add_left->Nad,add_le_add_right->ar,add_right_cancel->ac,
 add_sub_cancel->Na,card_Icc->cI,card_multiples->Nca,cast_add->cA,cast_le->cL,cast_mul->cM,
 cast_nonneg->cN,cast_ofNat->Nc,cast_one->cO,cast_pos->cP,cast_pow->cp,cast_prod->CP,cast_sub->cS,
 cast_zero->cZ,ceil_lt_add_one->nce,coprime_mul_iff_right->co,coprime_primes->CO,div_le_self->nd,
 div_mul_cancel->Dl,div_pos->DP,divisors->dvs,divisors_filter_dvd_of_dvd->Ndi,divisors_mul->dm,
 dvd_gcd_iff->dGI,dvd_of_mem_divisors->ND,dvd_of_mem_primeFactors->dM,dvd_prime->dp,
 eq_of_mul_eq_mul_right->eR,factorial_succ->nf,factorial_zero->fZ,floor_le->fL,floor_natCast->NF,
 gcd->Ng,gcd_dvd_right->ng,le_add_right->LR,le_ceil->lC,le_induction->Nle,le_mul_of_pos_left->Le,
 le_mul_of_pos_right->NR,le_of_dvd->LD,le_self_pow->Lw,le_succ->NS,log->Nl,lt_floor_add_one->lO,
 lt_pow_succ_log_self->ns,lt_two_pow_self->lf,mem_divisors->Nme,mem_primeFactors->mf,
 mul_div_cancel'->Nm,mul_le_mul->NM,mul_le_mul_left->Mt,mul_le_mul_right->mu,mul_left_cancel->MC,
 ne_of_gt->nG,pos_of_dvd_of_pos->po,pos_of_mem_divisors->pD,pos_of_ne_zero->pZ,pow_le_pow_right->NP,
 pow_log_le_self->pS,primeFactors->pF,primeFactors_prod->PP,prime_of_mem_primeFactors->pM,
 prime_two->PT,prod_primeFactors_dvd->PD,squarefree_mul_iff->NI,sub_add_cancel->Ns,sub_le->Nsu,
 sub_pos_of_lt->SL,succ_pos->sP,totient->φ,totient_mul->tM,totient_mul_of_prime_of_dvd->tD,
 totient_mul_prod_primeFactors->Nt,totient_pos->TP,totient_prime->tp,zero_le->zL,zero_lt_one->Nz
open Real renaming add_one_le_exp->ra,exp->ex,exp_add->eA,exp_log->eL,exp_nat_mul->Re,exp_pos->eP,
 log->ln,log_div->ld,log_exp->lE,log_inv->lv,log_le_iff_le_exp->logLE,log_le_log->lL,
 log_le_sub_one_of_pos->rl,log_lt_log->Lg,log_mul->lM,log_natCast_nonneg->Rl,log_nonneg->lN,
 log_pos->lp,log_pow->lP,log_prod->Lo,log_rpow->lw,log_two_gt_d9->l9,log_two_lt_d9->RL,mul_rpow->mw,
 norm_of_nonneg->rn,one_le_exp->ro,one_lt_rpow->oR,pow_div_factorial_le_exp->rp,rpow_add->rA,
 rpow_def_of_pos->rr,rpow_le_rpow->rL,rpow_le_rpow_of_exponent_le->reL,rpow_mul->rM,
 rpow_natCast->rnP,rpow_nonneg->rN,rpow_one->rO,rpow_pos_of_pos->Rr,rpow_zero->rrp,sq_sqrt->Sq,
 sqrt_eq_rpow->rs,sqrt_nonneg->SN
open ArithmeticFunction renaming moebius_apply_of_squarefree->AS,
 moebius_eq_zero_of_not_squarefree->AM
open Finset renaming Icc->Ik,abs_sum_le_sum_abs->Fa,card_filter_le->cl,card_insert_of_notMem->cm,
 card_le_card->Fc,card_range->FR,card_singleton->Fca,card_univ->cU,erase_insert->eI,
 filter_subset->fS,induction_on->iO,mem_Icc->mcI,mem_Ioc->moI,mem_biUnion->Fm,mem_erase->mE,
 mem_filter->mF,mem_image->mi,mem_insert->MI,mem_insert_of_mem->MM,mem_insert_self->fm,
 mem_product->FM,mem_range->MR,mem_union->MU,mem_univ->mU,mul_sum->mS,prod_congr->pC,prod_const->PC,
 prod_div_distrib->pd,prod_dvd_prod_of_dvd->fd,prod_dvd_prod_of_subset->Fp,prod_eq_one->pO,
 prod_eq_zero->fz,prod_insert->pI,prod_mul_distrib->fp,prod_ne_zero_iff->PI,prod_nonneg->PN,
 prod_pos->pp,prod_union->pU,range->rg,subset_insert->Fsu,sum_Icc_succ_top->sT,sum_add_distrib->fs,
 sum_biUnion->fu,sum_bij->SB,sum_comm->sc,sum_congr->sC,sum_const->SC,sum_empty->sE,sum_eq_zero->sZ,
 sum_filter->sF,sum_image->se,sum_insert->St,sum_le_sum->sL,sum_le_sum_of_subset_of_nonneg->FS,
 sum_mul->sM,sum_nonneg->sN,sum_singleton->Sn,sum_sub_distrib->SD,sum_subset->st,sum_union->sU,
 union_comm->uC,univ->Fu
open Set renaming InjOn->SI
open ZMod renaming card->Zc,natCast_eq_zero_iff->zn,natCast_zmod_val->Zn
open NeZero renaming ne->Nn,pos->np
open Filter renaming Tendsto->ft,atTop->FT,eventually_ge_atTop->Fe,eventually_gt_atTop->fe
open Function renaming Injective->FI,update_of_ne->uN
open Chebyshev renaming theta->ct
open Or renaming inl->Oi,inr->oi
open Fintype renaming card->fc,card_coe->cc
open Ne renaming symm->Ss
open Subtype renaming ext->Se
open Nat.Coprime renaming prod_right->pR
open Int renaming cast_zero->IZ
open Rat renaming cast_inv->ci,cast_natCast->Rc,cast_sum->rc
open False renaming elim->FE
open Finset.Subset renaming refl->Sr
open Subsingleton renaming elim->ee
open Prod.mk renaming inj->Ij
open Prod renaming ext->Pe
noncomputable section
/-
A305058. A finite bipartite graph of primes 2*r*n+1 provides a family of
inverse-totient multiplicities. Its density estimates use the beta sieve
and Bombieri–Vinogradov. The analytic dependencies and their credits
follow the elementary counting lemmas. The proof of OMA.solution combines
these ingredients at the end of the file.
-/
section
open Nat renaming factorization_eq_zero_of_not_dvd->Nf,factorization_mul->fM,
 totient_prime_pow_succ->tS
open Function renaming Surjective->FSu
open Subtype renaming val->Sv
open Equiv renaming ofBijective->EB
open Finset
open OMA.S_oeis_a305058
namespace A305058
abbrev Fib(t:N):= ↥{x:N | 0<x∧(φ x)=t}
abbrev F (t:N):=N.card (Fib t)
lemma pred_dvd{x q:N}(hq:q.Prime)(Q:q∣x):q-1∣(φ x):=by
 simpa only[tp hq] using N.totient_dvd_of_dvd Q
instance finiteFib(t:N):Finite (Fib t):=by
 let s:=Ik 1 (t+1)
 refine ST.finite_coe_iff.mpr ((N.divisors (t * ∏p∈s,p)).finite_toSet.subset ?_)
 rintro x ⟨hx,ht⟩
 have T:=TP.mpr hx
 rw[<-ht]
 have S:(pF x) ⊆ s:=by
  intro p hp
  have h:=pM hp
  have hd:=LD (TP.mpr hx) (pred_dvd h (dM hp))
  have:=h.pos
  exact mcI.mpr ⟨this,by omega⟩
 refine Nme.mpr ⟨?_,(mP T (pp fun p hp=>(mcI.mp hp).1)).ne'⟩
 have hd:(φ x) * ∏p∈(pF x),p∣(φ x) * ∏p∈s,p:=
  mD _ (Fp _ _ _ S)
 rw[Nt] at hd
 exact dvd_trans (DR _ _) hd
lemma source{x p:N}(hp:p.Prime)(h:p∣(φ x))(hn:¬p∣x):
  ∃q,q.Prime∧q∣x∧p∣q-1:=by
 have A:p∣x * ∏q∈(pF x),(q-1):=by
  rw[<-Nt]
  exact dv h _
 obtain⟨q,hq,Q⟩:=(hp.prime.dvd_finsetProd_iff _).mp ((hp.dvd_mul.mp A).resolve_left hn)
 exact⟨q,pM hq,dM hq,Q⟩
lemma false_of_pred{p x t:N}(hp:p.Prime)(ht:(φ x)=t)
  (hn:¬p-1∣t):¬p∣x:=
 fun hx=>hn (ht ▸ pred_dvd hp hx)
lemma F_choices{J:Type} [ff J]{u p:N}(hp:p.Prime)
  (B:p∣u)(hn:¬p-1∣u)(q v:J->N)
  (H:∀j,(q j).Prime)(Q:∀j,¬q j∣u)(U:FI q)
  (E:∀j,(q j-1)*v j=u)(d:∀j,p∣q j-1)
  (r:∀j,¬p∣v j)
  (l:∀a:N,a.Prime->a-1∣u->p∣a-1->∃j,a=q j):
  F u = ∑j,F (v j):=by
 classical
 have avoid (i j:J) (y:Fib (v j)):¬q i∣y.val:=by
  refine false_of_pred (H i) y.property.2 ?_
  exact fun h=>r j ((d i).trans h)
 let f:(Σ j,Fib (v j))->Fib u:=fun ⟨j,y⟩ =>
  ⟨q j*y.val,mP (H j).pos y.property.1,by
   rw[tM ((H j).coprime_iff_not_dvd.mpr (avoid j j y)),
    tp (H j),y.property.2,E j]⟩
 have inj:FI f:=by
  rintro⟨i,x⟩ ⟨j,y⟩ hxy
  have eq:q i*x.val=q j*y.val:=cG Sv hxy
  have I:q i∣q j*y.val:=eq ▸ DR _ _
  have D:=U ((N.prime_dvd_prime_iff_eq (H i) (H j)).mp
   (((H i).dvd_mul.mp I).resolve_right (avoid i j y)))
  subst j
  have:x=y:=Se (MC (H i).pos eq)
  subst y
  rfl
 have surj:FSu f:=by
  rintro⟨x,hx,X⟩
  obtain⟨a,ha,A,P⟩:=source hp (X.symm ▸ B) (false_of_pred hp X hn)
  obtain⟨j,eq⟩:=l a ha (X ▸ pred_dvd ha A) P
  subst a
  obtain⟨y,rfl⟩:=A
  have hy:0<y:=pZ (fun e=>by simp[e] at hx)
  have hq:¬q j∣y:=by
   intro h
   rw[tD ha h] at X
   exact Q j (X ▸ DR _ _)
  rw[tM (ha.coprime_iff_not_dvd.mpr hq),tp ha] at X
  have Y:=MC (SL ha.one_lt) (X.trans (E j).symm)
  exact⟨⟨j,y,hy,Y⟩,rfl⟩
 exact(N.card_congr (EB f ⟨inj,surj⟩)).symm.trans N.card_sigma
lemma F_marker{t r e:N}(hr:r.Prime)(I:0<e)(B:¬r∣t)
  (H:¬r-1∣t)
  (A:∀q:N,q.Prime->q-1∣t*((r-1)*r^e)->¬ r∣q-1):
  F (t*((r-1)*r^e))=F t:=by
 let f:Fib t->Fib (t*((r-1)*r^e)):=fun y =>
  ⟨r^(e+1)*y.val,mP (pP hr.pos _) y.property.1,by
   rw[tM ((hr.coprime_iff_not_dvd.mpr
    (false_of_pred hr y.property.2 H)).pow_left _),tS hr,
    y.property.2]
   ac_rfl⟩
 have inj:FI f:=by
  intro y z h
  exact Se (MC (pP hr.pos _) (cG Sv h))
 have surj:FSu f:=by
  rintro⟨x,hx,X⟩
  have G:r∣x:=by
   by_contra h
   have d:r∣(φ x):=by
    rw[X]
    exact dr (dr (Df _ I.ne') _) _
   obtain⟨q,hq,D,Q⟩:=source hr d h
   exact A q hq (X ▸ pred_dvd hq D) Q
  obtain⟨k,y,Y,eq⟩:=N.exists_eq_pow_mul_and_not_dvd hx.ne' r hr.ne_one
  subst x
  cases k with
  | zero => exact(Y (by simpa using G)).elim
  | succ k =>
   have hy:0<y:=pZ (fun hz=>by simp[hz] at hx)
   have n:¬r∣(φ y):=by
    intro hd
    obtain⟨q,hq,E,Q⟩:=source hr hd Y
    exact A q hq (X ▸ pred_dvd hq (dr E _)) Q
   rw[tM ((hr.coprime_iff_not_dvd.mpr Y).pow_left _),
    tS hr] at X
   have eq:r^k*(φ y)=r^e*t:=by
    apply MC (SL hr.one_lt)
    calc
     _=r^k*(r-1)*(φ y):=by ac_rfl
     _=_:=X.trans (by ac_rfl)
   have ht:0<t:=pZ fun h=>B (by simp[h])
   have hk:=cG (fun a:N=>a.factorization r) eq
   simp only[fM (pP hr.pos _).ne' (TP.mpr hy).ne',
    fM (pP hr.pos _).ne' ht.ne',Finsupp.add_apply,
    Nf B,Nf n,
    hr.factorization_pow,Finsupp.single_eq_same,AZ] at hk
   subst k
   exact⟨⟨y,hy,MC (pP hr.pos _) eq⟩,rfl⟩
 exact(N.card_congr (EB f ⟨inj,surj⟩)).symm
def base(t:N)(RR:Fs N)(e:N->N):N:=
 t * ∏r∈RR,((r-1)*r^e r)
def total(t:N)(RR:Fs N)(e:N->N)(rows:Li N):N:=
 base t RR e*(2^rows.length*rows.prod)
lemma base_insert{t r:N}{RR:Fs N}{e:N->N}(hr:r∉RR):
  base t (insert r RR) e=base t RR e*((r-1)*r^e r):=by
 rw[base,base,pI hr]
 ac_rfl
lemma base_mono{t:N}{RR S:Fs N}{e f:N->N}(s:S ⊆ RR)
  (h:∀r∈S,e r<=f r):base t S e∣base t RR f:=by
 apply mD
 exact dvd_trans (fd _ (fun r=>(r-1)*r^f r)
  (fun r hr=>mD _ (pow_dvd_pow _ (h r hr))))
  (Fp _ _ _ s)
lemma F_base{t:N}{RR:Fs N}{e:N->N}
  (hp:∀r∈RR,N.Prime r)(E:∀r∈RR,0<e r)
  (B:∀r∈RR,¬ r∣base t (RR.erase r) e)
  (H:∀r∈RR,¬ r-1∣base t (RR.erase r) e)
  (A:∀r∈RR,∀q:N,q.Prime->q-1∣base t RR e->¬ r∣q-1):
  F (base t RR e)=F t:=by
 induction RR using iO with
 | empty => simp[base]
 | @insert a RR ha ih =>
  have hm:RR ⊆ insert a RR:=Fsu _ _
  have hd (r:N):base t (RR.erase r) e∣base t ((insert a RR).erase r) e:=
   base_mono (erase_subset_erase _ hm) (fun _ _=>lr)
  have s:F (base t RR e)=F t:=
   ih (fun r hr=>hp r (hm hr)) (fun r hr=>E r (hm hr))
    (fun r hr h=>B r (hm hr) (h.trans (hd r)))
    (fun r hr h=>H r (hm hr) (h.trans (hd r)))
    (fun r hr q hq h=>A r (hm hr) q hq
     (h.trans (base_mono hm (fun _ _=>lr))))
  have m:a∈insert a RR:=fm _ _
  rw[base_insert ha,<-s]
  refine F_marker (hp a m) (E a m) ?_ ?_ ?_
  · simpa only[eI ha] using B a m
  · simpa only[eI ha] using H a m
  · rw[<-base_insert ha]
    exact A a m
end A305058
end
section
open List renaming length_cons->Ls,prod_cons->Ps
open Finset
open OMA.S_oeis_a305058
namespace A305058
def lower(e:N->N)(r a:N):N:=if a=r then e r-1 else e a
lemma lower_le(e:N->N)(r a:N):lower e r a<=e a:=by
 unfold lower
 split <;> grind
lemma base_lower{t r:N}{RR:Fs N}{e:N->N}(hr:r∈RR)(E:0<e r):
  base t RR e=base t RR (lower e r)*r:=by
 have build (f:N->N):
   base t RR f=base t (RR.erase r) f*((r-1)*r^f r):=by
  rw[<-base_insert (notMem_erase r RR),insert_erase hr]
 have eq:base t (RR.erase r) (lower e r)=base t (RR.erase r) e:=by
  apply cG (t * ·)
  exact pC rfl fun a ha=>by simp only[lower,iN (mE.mp ha).1]
 rw[build e,build (lower e r),eq]
 have hp:r^lower e r r*r=r^e r:=by
  rw[<-PS,lower,iP rfl,Ns E]
 rw[<-hp]
 ac_rfl
def carrier(n r:N):N:=2*n*r+1
lemma total_cons{t n r:N}{RR:Fs N}{e:N->N}{rows:Li N}
  (hr:r∈RR)(E:0<e r):
  (carrier n r-1)*total t RR (lower e r) rows=total t RR e (n :: rows):=by
 simp only[total,Ls,Ps,PS,carrier,Na,
  base_lower (t:=t) hr E]
 ac_rfl
structure Row(U n:N)(RR:Fs N):Prop where
 pos:0<n
 prime:∀r∈RR,N.Prime (carrier n r)
 absent:∀r∈RR,¬carrier n r∣U
 witness:∃p:N,p.Prime∧p∣n ∧ ¬p*p∣U ∧ ¬p-1∣U ∧
  ∀q:N,q.Prime->q-1∣U->p∣q-1->∃r∈RR,q=carrier n r
structure Columns(t E:N)(RR:Fs N):Prop where
 prime:∀r∈RR,N.Prime r
 absent:∀r∈RR,¬r∣base t (RR.erase r) (fun _=>E)
 pred:∀r∈RR,¬r-1∣base t (RR.erase r) (fun _=>E)
 avoid:∀r∈RR,∀q:N,q.Prime->q-1∣base t RR (fun _=>E)->¬r∣q-1
lemma F_total{t U E:N}{RR:Fs N}(A:Columns t E RR)
  {e:N->N}{rows:Li N}(O:∀n∈rows,Row U n RR)
  (d:total t RR e rows∣U)
  (l:∀r∈RR,rows.length<e r)(H:∀r∈RR,e r<=E):
  F (total t RR e rows)=RR.card^rows.length*F t:=by
 induction rows generalizing e with
 | nil =>
  simp only[total,Li.length_nil,PZ,Li.prod_nil,mO,oM]
  refine F_base A.prime l ?_ ?_ ?_
  · exact fun r hr h=>A.absent r hr
     (h.trans (base_mono (Sr _) (fun i hi=>H i (mE.mp hi).2)))
  · exact fun r hr h=>A.pred r hr
     (h.trans (base_mono (Sr _) (fun i hi=>H i (mE.mp hi).2)))
  · exact fun r hr q hq h=>A.avoid r hr q hq (h.trans (base_mono (Sr _) H))
 | cons n rows ih =>
  have o:=O n (Li.mem_cons_self ..)
  obtain⟨p,hp,P,S,D,L⟩:=o.witness
  let q:RR->N:=fun r=>carrier n r.val
  let v:RR->N:=fun r=>total t RR (lower e r.val) rows
  have B (r:RR):(q r-1)*v r=total t RR e (n :: rows):=
   total_cons r.property (N.zero_lt_of_lt (l _ r.property))
  have hd (r:RR):p∣q r-1:=by
   simp only[q,carrier,Na]
   exact dv (dr P _) _
  have hv (r:RR):v r∣U:=
   dvd_trans (Dv _ (q r-1)) (by rw[B];exact d)
  have u:p∣total t RR e (n :: rows):=by
   rw[total,Ps]
   exact dr (dr (dv P _) _) _
  have inj:FI q:=by
   intro a b h
   exact Se (MC (mP (by decide:0<2) o.pos)
    (ac h))
  have h:=F_choices hp u (fun h=>D (h.trans d)) q v
   (fun r=>o.prime r.val r.property)
   (fun r h=>o.absent _ r.property (h.trans d)) inj B hd
   (fun r h=>S ((mul_dvd_mul (hd r) h).trans (by rw[B];exact d)))
   (by
    intro a ha hd hpa
    obtain⟨r,hr,eq⟩:=L a ha (hd.trans d) hpa
    exact⟨⟨r,hr⟩,eq⟩)
  rw[h]
  have G (r:RR):F (v r)=RR.card^rows.length*F t:=by
   refine ih (fun m hm=>O m (Li.mem_cons_of_mem _ hm)) (hv r) ?_
    (fun s hs=>(lower_le e _ s).trans (H s hs))
   intro s hs
   have h:=l s hs
   rw[Ls] at h
   unfold lower
   split <;> grind
  simp only[G,SC,cU,cc,SM,Ls,
   PS]
  ac_rfl
end A305058
end
section
open Finset
open OMA.S_oeis_a305058
namespace A305058
def support(RR:Fs N)(rows:Li N):N:=
 (∏r∈RR,(r-1)/2)*rows.prod
structure Factors(t:N)(RR:Fs N)(rows:Li N):Prop where
 twice:∀r∈RR,2*((r-1)/2)=r-1
 square:Sf (support RR rows)
 coprime:NC (t*2) (support RR rows)
 separate:∀r∈RR,NC r (t*2*support RR rows)
lemma total_factor{t:N}{RR:Fs N}{rows:Li N}(f:Factors t RR rows)(e:N->N):
  total t RR e rows=t*2^(rows.length+RR.card)*support RR rows *
   ∏r∈RR,r^e r:=by
 have h:(∏r∈RR,(r-1))=2^RR.card * ∏r∈RR,(r-1)/2:=by
  rw[<-PC,<-fp]
  exact pC rfl fun r hr=>(f.twice r hr).symm
 rw[total,base,fp,h,support,pA]
 ac_rfl
abbrev tau(t:N):N:=(dvs t).card
lemma tau_mul{a b:N}(hc:NC a b):tau (a*b)=tau a*tau b:=
 hc.card_divisors_mul
lemma tau_prime{p:N}(hp:p.Prime)(a:N):tau (p^a)=a+1:=by
 simp only[tau,N.divisors_prime_pow hp,card_map,FR]
lemma tau_square{a:N}(ha:Sf a):tau a=2^(pF a).card:=by
 rw[tau,N.card_divisors ha.ne_zero,<-PC]
 exact pC rfl fun p hp=>by
  rw[N.factorization_eq_one_of_squarefree ha (pM hp)
   (dM hp)]
lemma tau_two{t k h:N}(ht:0<t)
  (E:t.factorization 2+k+1=(t.factorization 2+1)*2^h):
  tau (t*2^k)=tau t*2^h:=by
 let b:=t.factorization 2
 let a:=t/2^b
 have e:2^b*a=t:=N.ordProj_mul_ordCompl_eq_self t 2
 have hc:NC 2 a:=N.coprime_ordCompl PT ht.ne'
 have H (i:N):tau (2^i*a)=(i+1)*tau a:=by
  rw[tau_mul (hc.pow_left i),tau_prime PT]
 have c:t*2^k=2^(b+k)*a:=by
  rw[pA,MRC,e]
 rw[c,H,<-e,H]
 change b+k+1=(b+1)*2^h at E
 rw[E]
 ac_rfl
lemma tau_product{RR:Fs N}{e:N->N}(hp:∀r∈RR,N.Prime r):
  tau (∏r∈RR,r^e r) = ∏r∈RR,(e r+1):=by
 induction RR using iO with
 | empty => simp[tau]
 | @insert a RR ha ih =>
  have p (r:N) (hr:r∈RR):=hp r (MM hr)
  have P:=hp a (fm _ _)
  have hc:(NC a) (∏r∈RR,r^e r):=by
   exact N.coprime_prod_right_iff.mpr fun r hr =>
    ((CO P (p r hr)).mpr (by rintro rfl;contradiction)).pow_right _
  rw[pI ha,pI ha,tau_mul (hc.pow_left _),ih p,tau_prime P]
lemma tau_total{t h:N}{RR:Fs N}{rows:Li N}(ht:0<t)
  (f:Factors t RR rows)(hp:∀r∈RR,N.Prime r)(e:N->N)
  (F:t.factorization 2+(rows.length+RR.card)+1=(t.factorization 2+1)*2^h):
  tau (total t RR e rows)=tau t*2^h*2^(support RR rows).primeFactors.card *
   ∏r∈RR,(e r+1):=by
 let k:=rows.length+RR.card
 have hc:NC (t*2^k) (support RR rows):=by
  obtain⟨A,B⟩:=N.coprime_mul_iff_left.mp f.coprime
  exact A.mul_left (B.pow_left _)
 have c:NC (t*2^k*support RR rows) (∏r∈RR,r^e r):=by
  refine N.coprime_prod_right_iff.mpr ?_
  intro r hr
  obtain⟨D,E⟩:=co.mp (f.separate r hr)
  obtain⟨A,B⟩:=co.mp D
  exact((A.mul_right (B.pow_right _)).mul_right E).symm.pow_right _
 rw[total_factor f,tau_mul c,tau_mul hc,tau_product hp,
  tau_square f.square,tau_two ht F]
lemma total_strict{t:N}{RR:Fs N}{rows:Li N}(ht:0<t)
  (f:Factors t RR rows)(hp:∀r∈RR,N.Prime r)(A:0<RR.card)(e:N->N):
  t<total t RR e rows∧t∣total t RR e rows:=by
 have hs:=pZ f.square.ne_zero
 have p:1<(2:N)^(rows.length+RR.card):=
  one_lt_pow₀ (by decide) (by omega)
 have H:0 < ∏r∈RR,r^e r:=pp fun r hr=>pP (hp r hr).pos _
 rw[total_factor f]
 exact⟨ll ((N.lt_mul_iff_one_lt_right ht).mpr p)
  ((NR _ hs).trans (NR _ H)),
  dv (dv (DR _ _) _) _⟩
end A305058
end
section
open Finset
open OMA.S_oeis_a305058
namespace A305058
lemma parameters(b CC L:N):
  ∃h m w:N,0< m∧b+(m+L)+1=(b+1)*2^h ∧
   m+2<=2^w∧h+CC*L+L*w<= m:=by
 let A:=b+L+1+CC*L+L*(b+1)
 let k:=L+1+A
 let h:=2*k
 have hk:0<k:=by unfold k;omega
 have a:A<=2*k*A:=Le _ (by omega)
 have hd:b+L+1+(h+CC*L+L*(h+b+1))<=(b+1)*2^h:=calc
  _=A+2*k*(L+1):=by unfold A h;ring
  _<=2*k*A+2*k*(L+1):=ar a _
  _=2*k^2:=by unfold k;ring
  _<=2^h:=by
   have:=N.two_mul_sq_add_one_le_two_pow_two_mul k
   unfold h
   omega
  _<= _:=Le _ (by omega)
 let m:=(b+1)*2^h-(b+L+1)
 have hm:0<h:=by unfold h;omega
 refine⟨h,m,h+b+1,by unfold m;omega,by unfold m;omega,?_,by unfold m;omega⟩
 rw[aA,pA,mc]
 have hb:b+2<=2^(b+1):=lf
 have D:2<=(2:N)^h:=Lw (by omega) _
 have B:=mu (2^h) hb
 rw[show b+2=b+1+1 by omega,aMM,oM] at B
 unfold m
 omega
lemma rates{a m h s w:N}{RR:Fs N}(A:0<RR.card)
  (hm:m+2<=2^w)(F:h+s+RR.card*w<=a*m):
  ∃e:N->N,(∀r∈RR,m<e r)∧(∀r∈RR,e r<=2^(a*m)) ∧
   2^h*2^s*(∏r∈RR,(e r+1))=(2^a)^m:=by
 obtain⟨p,hp⟩:=card_pos.mp A
 let d:=a*m-(h+s+RR.card*w)
 let f:N->N:=fun r=>w+if r=p then d else 0
 have S:(∑r∈RR,f r)=RR.card*w+d:=by
  simp[f,fs,hp]
 have B:w<=RR.card*w:=Le _ A
 have l (r:N):w<=f r:=LR _ _
 have H (r:N):f r<=a*m:=by
  unfold f d
  split <;> omega
 refine⟨fun r=>2^f r-1,?_,?_,?_⟩
 · intro r _
   change m<2^f r-1
   have:=NP (by decide:0<2) (l r)
   omega
 · intro r _
   exact(Nsu _ _).trans (NP (by decide) (H r))
 · have E:(∏r∈RR,(2^f r-1+1))=2^(∑r∈RR,f r):=by
    rw[<-prod_pow_eq_pow_sum]
    exact pC rfl fun r _=>Ns (pP (by decide:0<2) (f r))
   rw[E,S,<-pA,<-pA,<-PM]
   congr 1
   unfold d
   omega
/-- A finite configuration suffices. No asymptotic estimate is assumed by the counting lemmas. -/
structure Configuration(t CC L m E:N)(RR:Fs N)(rows:Li N):Prop where
 numColumns:RR.card=L
 numRows:rows.length=m
 columns:Columns t E RR
 rows_ok:∀n∈rows,Row (total t RR (fun _=>E) rows) n RR
 factors:Factors t RR rows
 bound:(support RR rows).primeFactors.card<=CC*(m+L)
def Supply:Prop:=
 ∃CC:N,∀t L m E:N,0<t->0<L->0< m->0<E ->
  ∃RR rows,Configuration t CC L m E RR rows
lemma scaled(H:Supply)(t:N)(ht:0<t):
  ∃u k:N,t<u∧t∣u∧tau u=tau t*2^k∧F u=F t*2^k:=by
 obtain⟨CC,supply⟩:=H
 let a:=CC+1
 let L:=2^a
 have hL:0<L:=pP (by decide) _
 obtain⟨h,m,w,hm,E,hw,f⟩:=parameters (t.factorization 2) CC L
 obtain⟨RR,rows,g⟩:=supply t L m (2^(a*m)) ht hL hm (by positivity)
 have r:0<RR.card:=g.numColumns.symm ▸ hL
 have fit:h+(support RR rows).primeFactors.card+RR.card*w<=a*m:=by
  rw[g.numColumns]
  unfold a
  have hb:=g.bound
  rw[md] at hb
  rw[aMM,oM]
  omega
 obtain⟨e,elo,ehi,eq⟩:=rates r hw fit
 have hd:total t RR e rows∣total t RR (fun _=>2^(a*m)) rows:=
  MT (base_mono (Sr _) ehi) _
 have T:=total_strict ht g.factors g.columns.prime r e
 refine⟨total t RR e rows,a*m,T.1,T.2,?_,?_⟩
 · have e':t.factorization 2+(rows.length+RR.card)+1 =
     (t.factorization 2+1)*2^h:=by rw[g.numRows,g.numColumns];exact E
   rw[tau_total ht g.factors g.columns.prime e e',ma (tau t),ma (tau t),eq,
    PM]
 · rw[F_total g.columns g.rows_ok hd (g.numRows.symm ▸ elo) ehi,g.numRows,g.numColumns,
    mc,PM]
lemma of_supply(H:Supply):type_of% @OMA.S_oeis_a305058.main:=by
 rintro t ⟨ht,e⟩
 change tau t=F t at e
 obtain⟨u,_,T,hd,A,f⟩:=scaled H t ht
 refine⟨u,T,hd,ht.trans T,?_⟩
 change tau u=F u
 rw[A,e,f]
end A305058
end
section
open Finset
open OMA.S_oeis_a305058
namespace A305058
section Graph
variable {P NN:Type} [ff P] [ff NN]
lemma sum_pow_count(a:P->N){m:N}(hm:0< m):
  (∑i,a i)^m<=fc P^(m-1) * ∑i,a i^m:=by
 have h:=R.rpow_sum_le_const_mul_sum_rpow_of_nonneg Fu
  (f:=fun i=>(a i:R)) (p:=(m:R)) (by exact_mod_cast hm) (fun i _=>by positivity)
 have e:(m:R)-1=((m-1:N):R):=by rw[cS hm];norm_num
 simp only[e,rnP,cU] at h
 exact_mod_cast h
lemma tuples(a:P->N)(m:N):
  (∑i,a i)^m = ∑f:FF m->P,∏i,a (f i):=by
 simpa using ff.prod_sum (κ:=fun _:FF m=>P) (fun _ i=>a i)
end Graph
end A305058
end
section
open _root_ renaming Bool->BB,le_of_not_gt->lG,not_lt_of_ge->nLG
open Nat renaming exists_eq_succ_of_ne_zero->eZ,gcd_ne_zero_right->gR,
 prod_primeFactors_of_squarefree->Np
open ArithmeticFunction renaming abs_moebius_eq_one_of_squarefree->aa,cardDistinctFactors_apply->cy,
 cardDistinctFactors_eq_cardFactors_iff_squarefree->Aca
open Finset renaming card_union_of_disjoint->FD,mem_cons_of_mem->mCM,sum_range_succ->Sc
open Bool renaming false_eq_true->Bf
open Classical renaming dec->Cde
/-
Portions adapted from Google DeepMind PaperLib, NumberTheory/Sieve,
dededb26c6db71b8847698487a26eecb6cfa095f.
Copyright (c) 2026 The PaperLib contributors.
Apache License, Version 2.0. See https://www.apache.org/licenses/LICENSE-2.0.
Changes include flattening modules, dropping unrelated declarations,
removing module-system annotations and adapting for Mathlib v4.33.1.
-/
open Finset Real
section
namespace Finset
section SiftedSumAndSelbergForms
variable {ι:Type*}
def siftedSum(I:Fs ι)(a:ι->R)(g:ι->N):R:=
 ∑i∈I with g i=1,a i
lemma sv1(I:Fs ι)(a:ι->R)(g:ι->N):
  I.siftedSum a g = ∑i∈I with g i=1,a i:=
 rfl
lemma sv2(I:Fs ι)(a:ι->R)(g:ι->N):
  I.siftedSum a g = ∑i∈I,a i*if g i=1 then 1 else 0:=by
 rw[sv1,sF]
 refine sC rfl fun i _=>?_
 split_ifs <;> ring
end SiftedSumAndSelbergForms
end Finset
end
section
namespace Nat
def sv3{RR:Type*} [MulOneClass RR](P:N)(g:N->RR):Prop:=
 g 1=1 ∧ ∀⦃a b:N⦄,a∣P->b∣P->NC a b->g (a*b)=g a*g b
lemma sv3.mono_dvd{RR:Type*} [MulOneClass RR]{P Q:N}{g:N->RR}
  (G:sv3 P g)(q:Q∣P):
  sv3 Q g:=
 ⟨G.1,fun _ _ ha hb hcop=>G.2 (ha.trans q) (hb.trans q) hcop⟩
lemma sv3.sv4{RR:Type*} [CommMonoid RR]{P d:N}
  {g:N->RR}(E:Sf P)(G:sv3 P g)(hd:d∣P):
  g d = ∏p∈(pF d),g p:=by
 have D:Sf d:=E.squarefree_of_dvd hd
 conv_lhs => rw[<-Np D]
 have u:∀p∈(pF d),p.Prime∧p∣P:=fun p hp =>
  ⟨pM hp,(dM hp).trans hd⟩
 have H:∀S:Fs N,(∀p∈S,p.Prime∧p∣P) ->
   (∏p∈S,p)∣P∧g (∏p∈S,p) = ∏p∈S,g p:=by
  intro S
  induction S using cons_induction with
  | empty => intro _;exact⟨one_dvd P,G.1⟩
  | cons p s hps ih =>
   intro A
   have hp:=A p (mem_cons_self p s)
   obtain⟨B,ihg⟩:=ih fun q hq=>A q (mCM hq)
   have c:NC p (∏q∈s,q):=
    pR fun q hq=>hp.1.coprime_iff_not_dvd.mpr fun hdvd=>hps <| by
     have Q:=(A q (mCM hq)).1
     exact(((dp Q).mp hdvd).resolve_left hp.1.ne_one) ▸ hq
   rw[prod_cons,prod_cons]
   exact⟨c.mul_dvd_of_dvd_of_dvd hp.2 B,by rw[G.2 hp.2 B c,ihg]⟩
 exact(H (pF d) u).2
end Nat
end
section
namespace Nat
open scoped ArithmeticFunction.Moebius
def sv5(upper:BB)(D β:R)(d:N):Prop:=
 Sf d ∧ ∀p∈(pF d),
  (if upper then Even ((pF d).filter (p < ·)).card
   else Odd ((pF d).filter (p < ·)).card) ->
    (∏q∈(pF d) with p<q,(q:R))*(p:R)^(β+1)<D
@[local simp]
lemma sv6{upper:BB}{D β:R}{d:N}:
  sv5 upper D β d↔Sf d ∧ ∀p∈(pF d),
   (if upper then Even ((pF d).filter (p < ·)).card
    else Odd ((pF d).filter (p < ·)).card) ->
     (∏q∈(pF d) with p<q,(q:R))*(p:R)^(β+1)<D:=Iff.rfl
noncomputable instance sv7 (upper:BB) (D β:R) (d:N):
  Decidable (sv5 upper D β d):=
 Cde _
lemma sv8{upper:BB}{D β:R}{a p:N}(ha:Sf a)
  (hp:p.Prime)(g:∀q∈(pF a),p<q):
  sv5 upper D β (a*p) ↔
   sv5 upper D β a ∧
    ((if upper then Even (pF a).card else Odd (pF a).card) ->
     (a:R)*(p:R)^(β+1)<D):=by
 have B:p∉(pF a):=fun hm=>LI p (g p hm)
 have G:¬ p∣a:=fun hd=>B (mf.mpr ⟨hp,hd,ha.ne_zero⟩)
 have c:NC a p:=(hp.coprime_iff_not_dvd.mpr G).symm
 have I:Sf (a*p):=NI.mpr ⟨c,ha,hp.squarefree⟩
 have f:(a*p).primeFactors=insert p (pF a):=by
  rw[c.primeFactors_mul,hp.primeFactors,uC,singleton_union]
 have E:(insert p (pF a)).filter (p < ·)=(pF a):=by
  ext q;simp only[mF,MI]
  exact⟨fun ⟨hq,l⟩=>hq.resolve_left (ne_of_gt l),fun hq=>⟨oi hq,g q hq⟩⟩
 have H:∀r∈(pF a),
   (insert p (pF a)).filter (r < ·)=(pF a).filter (r < ·):=fun r hr=>by
  have J:p<r:=g r hr
  ext q;simp only[mF,MI]
  exact⟨fun ⟨hq,l⟩=>⟨hq.resolve_left (by omega),l⟩,fun ⟨hq,l⟩=>⟨oi hq,l⟩⟩
 have F:(∏q∈(pF a),(q:R))=(a:R):=by
  rw[<-CP,Np ha]
 simp only[sv6,I,ha,tA,f,forall_mem_insert]
 rw[E,F]
 exact⟨fun ⟨P,A⟩=>⟨fun r hr=>by rw[<-H r hr];exact A r hr,P⟩,
  fun ⟨A,P⟩=>⟨P,fun r hr=>by rw[H r hr];exact A r hr⟩⟩
lemma sv9{d:N}(hd:Sf d)(D:d≠1):
  ∃a p:N,d=a*p∧p=d.minFac∧p.Prime∧Sf a ∧
   (∀q∈(pF a),p<q)∧(pF d).card=(pF a).card+1:=by
 let p:=d.minFac
 have hp:p.Prime:=N.minFac_prime D
 rcases N.minFac_dvd d with ⟨a,H⟩
 rw[mc] at H
 change d=a*p at H
 have A:NC a p∧Sf a∧Sf p:=
  NI.mp (H ▸ hd)
 have g:∀q∈(pF a),p<q:=fun q hq=>by
  have P:=pM hq
  have Q:q∣d:=H.symm ▸ (dM hq).trans (DR a p)
  have l:p<=q:=N.minFac_le_of_dvd P.two_le Q
  have n:p≠q:=fun e=>N.Prime.not_coprime_iff_dvd.mpr
   ⟨p,hp,e ▸ dM hq,dvd_rfl⟩ A.1
  omega
 have B:(pF d).card=(pF a).card+1:=by
  rw[H,A.1.primeFactors_mul,
   FD A.1.disjoint_primeFactors,hp.primeFactors,
   Fca]
 exact⟨a,p,H,rfl,hp,A.2.1,g,B⟩
lemma S10{upper:BB}{D β:R}{d:N}(S:1<D)
  (T:1<= β)(hd:sv5 upper D β d)(n:upper=false->¬ d.Prime):
  (d:R)<D:=by
 by_cases B:d=1
 · subst B;simpa using S
 · obtain⟨a,p,rfl,-,hp,H,g,-⟩:=
    sv9 hd.1 B
   obtain⟨i,O⟩:=(sv8 H hp g).mp hd
   have K:(1:R)<(p:R):=by exact_mod_cast hp.one_lt
   have F:(0:R)<(a:R):=by exact_mod_cast pZ H.ne_zero
   by_cases P:if upper then Even (pF a).card else Odd (pF a).card
   · have w:(p:R)<(p:R)^(β+1):=by
      conv_lhs => rw[<-rO (p:R)]
      exact rpow_lt_rpow_of_exponent_lt K (by linarith)
     calc ((a*p:N):R)=(a:R)*(p:R):=by push_cast;ring
       _<(a:R)*(p:R)^(β+1):=ml w F
       _<D:=O P
   · have I:a≠1:=by
      rintro rfl
      cases upper
      · exact n rfl (by simpa using hp)
      · simp at P
     obtain⟨a',q,rfl,-,hq,A,G,c⟩:=
      sv9 H I
     obtain⟨_,Q⟩:=(sv8 A hq G).mp i
     have r:if upper then Even (pF a').card else Odd (pF a').card:=by
      cases upper <;> simp only[Bf,↓rI] at P ⊢
      · rcases N.not_odd_iff_even.mp P with ⟨m,hm⟩
        rw[c] at hm;exact⟨m-1,by omega⟩
      · rcases N.not_even_iff_odd.mp P with ⟨m,hm⟩
        rw[c] at hm;exact⟨m,by omega⟩
     have L:(p:R)<(q:R):=by
      exact_mod_cast g q (mf.mpr ⟨hq,Dv q a',H.ne_zero⟩)
     have M:(1:R)<=(q:R):=by exact_mod_cast hq.pos
     have J:(0:R)<(q:R):=by exact_mod_cast hq.pos
     have o:(0:R)<(a':R):=by exact_mod_cast pZ A.ne_zero
     have E:(q:R)*(p:R)<(q:R)^(β+1):=by
      calc (q:R)*(p:R)<(q:R)*(q:R):=ml L J
        _=(q:R)^((2:N):R):=by rw[rnP];ring
        _<=(q:R)^(β+1):=reL M (by norm_num;linarith)
     calc ((a'*q*p:N):R)=(a':R)*((q:R)*(p:R)):=by push_cast;ring
       _<(a':R)*(q:R)^(β+1):=ml E o
       _<D:=Q r
lemma S11{D β:R}{d:N}(A:1<D)(B:1<= β)
  (hd:sv5 true D β d):(d:R)<D:=
 S10 A B hd (by simp)
lemma S12{D β:R}{d:N}(A:1<D)(B:1<= β)
  (hd:sv5 false D β d)(H:¬ d.Prime):(d:R)<D:=
 S10 A B hd fun _=>H
lemma S13{D β:R}{d:N}(B:1<D)(E:1<= β)
  (hd:sv5 false D β d)(A:∀p∈(pF d),(p:R)<D):
  (d:R)<D:=by
 by_cases P:d.Prime
 · exact A d (mf.mpr ⟨P,dvd_rfl,P.ne_zero⟩)
 · exact S12 B E hd P
def S14 (upper:BB)(P:N)(D β:R)(d:N):R:=
 if d∣P∧sv5 upper D β d then (μ d:R) else 0
lemma S15(upper:BB)(P:N)(D β:R)(d:N):
  S14 upper P D β d =
   if d∣P∧sv5 upper D β d then (μ d:R) else 0:=rfl
@[local simp]
lemma S16(upper:BB)(P:N)(D β:R):
  S14 upper P D β 1=1:=by simp[S15]
lemma S17(d:N):|(μ d:R)|<=1:=by
 by_cases hd:Sf d
 · rw[<-Z.cast_abs,aa hd,Z.cast_one]
 · rw[AM hd,IZ,az]
   exact zo
lemma S18(upper:BB)(P:N)(D β:R)(d:N):
  |S14 upper P D β d|<=1:=by
 rw[S15];split_ifs
 · exact S17 d
 · simp
lemma S19{P d:N}{D β:R}(A:1<D)(B:1<= β)
  (hd:D<=(d:R)):S14 true P D β d=0:=by
 rw[S15];split_ifs with h
 · exact FE (nLG hd (S11 A B h.2))
 · rfl
lemma S20{P d:N}{D β:R}(E:P≠0)(B:1<D)
  (F:1<= β)(A:∀p∈(pF P),(p:R)<D)(hd:D<=(d:R)):
  S14 false P D β d=0:=by
 rw[S15];split_ifs with h
 · exact FE (nLG hd (S13 B F h.2 fun p hp =>
    A p (mf.mpr ⟨pM hp,
     (dM hp).trans h.1,E⟩)))
 · rfl
lemma S21{P:N}{D β:R}(A:1<D)(B:1<= β)
  (f:N->R):
  ∑d∈(dvs P),S14 true P D β d*f d =
   ∑d∈(dvs P).filter (fun d:N=>(d:R)<D),S14 true P D β d*f d:=by
 symm
 refine st (fS _ _) fun d hd hnot=>?_
 have g:D<=(d:R):=lG fun l=>hnot (mF.mpr ⟨hd,l⟩)
 rw[S19 A B g,zero_mul]
lemma S22{P:N}{D β:R}(E:P≠0)
  (B:1<D)(F:1<= β)(A:∀p∈(pF P),(p:R)<D)(f:N->R):
  ∑d∈(dvs P),S14 false P D β d*f d =
   ∑d∈(dvs P).filter (fun d:N=>(d:R)<D),S14 false P D β d*f d:=by
 symm
 refine st (fS _ _) fun d hd hnot=>?_
 have g:D<=(d:R):=lG fun l=>hnot (mF.mpr ⟨hd,l⟩)
 rw[S20 E B F A g,zero_mul]
def S23(upper:BB)(D β:R)(a p:N):Prop:=
 sv5 upper D β a∧p.Prime ∧
  (if upper then Even (pF a).card else Odd (pF a).card) ∧
  D<=(a:R)*(p:R)^(β+1)
noncomputable instance S24 (upper:BB) (D β:R) (a p:N):
  Decidable (S23 upper D β a p):=
 Cde _
lemma S25{d:N}(hd:Sf d):
  (μ d:R)=(-1:R)^(pF d).card:=by
 rw[AS hd,
  <-(Aca hd.ne_zero).mpr hd,
  cy,<-N.toFinset_factors,Li.toFinset_card_of_nodup hd.nodup_primeFactorsList,
  Li.dedup_eq_self.mpr hd.nodup_primeFactorsList]
 norm_cast
lemma S26{m p:N}(M:m≠0)(hp:p.Prime)(E:¬ p∣m)
  (f:N->R):
  ∑d∈(m*p).divisors,f d = ∑a∈(dvs m),(f a+f (a*p)):=by
 have A:p≠0:=hp.ne_zero
 have P:m*p≠0:=mZ M A
 have H:(m*p).divisors=(dvs m) ∪ (dvs m).image (· * p):=by
  ext d;simp only[Nme,MU,mi]
  refine⟨fun ⟨hd,_⟩=>?_,fun h=>?_⟩
  · by_cases D:p∣d
    · rcases D with ⟨a,rfl⟩
      rw[mc] at hd ⊢
      exact oi ⟨a,⟨(N.mul_dvd_mul_iff_right hp.pos).mp hd,M⟩,rfl⟩
    · exact Oi ⟨(hp.coprime_iff_not_dvd.mpr D).symm.dvd_of_dvd_mul_right hd,M⟩
  · rcases h with ⟨hd,_⟩ | ⟨a,⟨ha,_⟩,rfl⟩
    · exact⟨hd.trans (DR m p),P⟩
    · exact⟨MT ha p,P⟩
 have B:Dt (dvs m) ((dvs m).image (· * p)):=by
  refine disjoint_left.mpr fun d hd himg=>?_
  rcases mi.mp himg with ⟨a,_,rfl⟩
  exact E ((Dv p a).trans (ND hd))
 have i:SI (· * p) ((dvs m):ST N):=fun _ _ _ _ h=>mRC A h
 rw[H,sU B,se i,<-fs]
lemma S27{upper:BB}{D β:R}{a p:N}{g:N->R}
  (B:Sf a)(hp:p.Prime)(t:∀q∈(pF a),p<q)
  (L:g (a*p)=g a*g p):
  (if sv5 upper D β a then (μ a:R) else 0)*g a +
   (if sv5 upper D β (a*p) then (μ (a*p):R) else 0)*g (a*p) =
  (1-g p)*((if sv5 upper D β a then (μ a:R) else 0)*g a) +
   (if S23 upper D β a p then
    (if upper then (1:R) else -1)*g p*g a else 0):=by
 have J:p∉(pF a):=fun hm=>LI p (t p hm)
 have O:¬ p∣a:=fun hd=>J (mf.mpr ⟨hp,hd,B.ne_zero⟩)
 have G:NC a p:=(hp.coprime_iff_not_dvd.mpr O).symm
 have Q:Sf (a*p):=NI.mpr ⟨G,B,hp.squarefree⟩
 have I:(μ (a*p):R) = -(μ a:R):=by
  rw[S25 Q,S25 B,
   G.primeFactors_mul,FD G.disjoint_primeFactors,
   hp.primeFactors,Fca,PS,mul_neg_one]
 have i:=sv8 (upper:=upper) (D:=D) (β:= β) B hp t
 rw[L]
 by_cases A:sv5 upper D β a
 · by_cases P:(if upper then Even (pF a).card else Odd (pF a).card)
   · by_cases l:(a:R)*(p:R)^(β+1)<D
     · have E:sv5 upper D β (a*p):=i.mpr ⟨A,fun _=>l⟩
       have H:¬ S23 upper D β a p:=
        fun hs=>nLG hs.2.2.2 l
       simp only[A,E,H,↓rI,I];ring
     · have F:¬ sv5 upper D β (a*p):=
        fun h=>l ((i.mp h).2 P)
       have M:S23 upper D β a p:=
        ⟨A,hp,P,lG l⟩
       have K:(μ a:R)=if upper then (1:R) else -1:=by
        rw[S25 B]
        cases upper <;> simp only[Bf,↓rI] at P ⊢ <;>
         exact P.neg_one_pow
       simp only[A,F,M,↓rI,K];ring
   · have E:sv5 upper D β (a*p):=
      i.mpr ⟨A,fun hp'=>FE (P hp')⟩
     have H:¬ S23 upper D β a p:=fun hs=>P hs.2.2.1
     simp only[A,E,H,↓rI,I];ring
 · have F:¬ sv5 upper D β (a*p):=fun h=>A (i.mp h).1
   have H:¬ S23 upper D β a p:=fun hs=>A hs.1
   simp only[A,F,H,↓rI];ring
lemma S28{upper:BB}{P m p:N}{D β:R}
  (H:Sf m)(hp:p.Prime)(G:∀q∈(pF m),p<q)(M:m*p∣P):
  ∑d∈(m*p).divisors,S14 upper P D β d =
   ∑a∈(dvs m) with S23 upper D β a p,
    (if upper then (1:R) else -1):=by
 have B:p∉(pF m):=fun hm=>LI p (G p hm)
 have J:¬ p∣m:=fun hd=>B (mf.mpr ⟨hp,hd,H.ne_zero⟩)
 rw[S26 H.ne_zero hp J,sF]
 refine sC rfl fun a E=>?_
 have A:a∣m:=ND E
 have I:Sf a:=H.squarefree_of_dvd A
 have K:a∣P:=A.trans ((DR m p).trans M)
 have F:a*p∣P:=(MT A p).trans M
 have t:∀q∈(pF a),p<q:=fun q hq =>
  G q (mf.mpr ⟨pM hq,
   (dM hq).trans A,H.ne_zero⟩)
 have W:S14 upper P D β a =
   if sv5 upper D β a then (μ a:R) else 0:=by
  simp only[S15,K,tA]
 have w:S14 upper P D β (a*p) =
   if sv5 upper D β (a*p) then (μ (a*p):R) else 0:=by
  simp only[S15,F,tA]
 have i:=S27 (upper:=upper) (D:=D) (β:= β)
  (g:=fun _=>(1:R)) I hp t (by ring)
 simp only[mO,su,zero_mul,zA] at i
 rw[W,w,i]
lemma S29{P b:N}{D β:R}(A:Sf P)
  (B:b∣P)(E:2<=b):
  0<=∑d∈(dvs b),S14 true P D β d:=by
 obtain⟨m,p,rfl,-,hp,H,g,-⟩:=
  sv9 (A.squarefree_of_dvd B) (by omega)
 rw[S28 H hp g B]
 exact sN fun _ _=>by norm_num
lemma S30{P b:N}{D β:R}(A:Sf P)
  (B:b∣P)(E:2<=b):
  ∑d∈(dvs b),S14 false P D β d<=0:=by
 obtain⟨m,p,rfl,-,hp,H,g,-⟩:=
  sv9 (A.squarefree_of_dvd B) (by omega)
 rw[S28 H hp g B]
 exact sum_nonpos fun _ _=>by norm_num
lemma sDL{P:N}(p:Sf P)(D β:R)
  (n:N):
  ∑d∈(Ng n P).divisors,S14 false P D β d <=
   if NC n P then 1 else 0:=by
 have g:Ng n P∣P:=ng n P
 have G:Ng n P≠0:=gR p.ne_zero
 split_ifs with hcop
 · rw[show Ng n P=1 from hcop];simp
 · exact S30 p g (by omega)
lemma lST{P:N}(p:Sf P)(D β:R)
  (n:N):
  (if NC n P then (1:R) else 0) <=
   ∑d∈(Ng n P).divisors,S14 true P D β d:=by
 have g:Ng n P∣P:=ng n P
 have G:Ng n P≠0:=gR p.ne_zero
 split_ifs with hcop
 · rw[show Ng n P=1 from hcop];simp
 · exact S29 p g (by omega)
lemma S31{upper:BB}{P:N}(s:Sf P)
  (D β:R){g:N->R}(t:sv3 P g):
  (∑d∈(dvs P),S14 upper P D β d*g d) -
   (∏q∈(pF P),(1-g q)) =
   (if upper then (1:R) else -1) *
    ∑p∈(pF P),g p*(∏q∈(pF P) with q<p,(1-g q)) *
     ∑a∈(∏q∈(pF P) with p<q,q).divisors with
      S23 upper D β a p,g a:=by
 have S:(∑d∈(dvs P),S14 upper P D β d*g d) =
   ∑d∈(dvs P),(if sv5 upper D β d then (μ d:R) else 0)*g d:=
  sC rfl fun d hd=>by
   simp only[S15,ND hd,tA]
 rw[S]
 suffices ∀(n:N) (Q:N),(pF Q).card=n->Sf Q ->
   sv3 Q g ->
   (∑d∈(dvs Q),(if sv5 upper D β d then (μ d:R) else 0)*g d) -
    (∏q∈(pF Q),(1-g q)) =
    (if upper then (1:R) else -1) *
     ∑p∈(pF Q),g p*(∏q∈(pF Q) with q<p,(1-g q)) *
      ∑a∈(∏q∈(pF Q) with p<q,q).divisors with
       S23 upper D β a p,g a from
  this (pF P).card P rfl s t
 intro n
 induction n with
 | zero =>
  intro Q h0 hQ hgQ
  have b:Q=1:=by
   rw[<-Np hQ,Fs.card_eq_zero.mp h0,prod_empty]
  subst b;simp[hgQ.1]
 | succ n ih =>
  intro Q j hQ hgQ
  have I:Q≠1:=by rintro rfl;simp at j
  obtain⟨m,p0,rfl,-,A,H,G,v⟩:=
   sv9 hQ I
  have K:(pF m).card=n:=by omega
  have i:sv3 m g:=hgQ.mono_dvd (DR m p0)
  have o:p0∉(pF m):=fun hm=>LI p0 (G p0 hm)
  have F:¬ p0∣m:=fun hd =>
   o (mf.mpr ⟨A,hd,H.ne_zero⟩)
  have c:NC m p0:=(A.coprime_iff_not_dvd.mpr F).symm
  have E:(m*p0).primeFactors=insert p0 (pF m):=by
   rw[c.primeFactors_mul,A.primeFactors,uC,singleton_union]
  have X:∀a∈(dvs m),
    (if sv5 upper D β a then (μ a:R) else 0)*g a +
     (if sv5 upper D β (a*p0) then (μ (a*p0):R) else 0)*g (a*p0) =
    (1-g p0)*((if sv5 upper D β a then (μ a:R) else 0)*g a) +
     (if S23 upper D β a p0 then
      (if upper then (1:R) else -1)*g p0*g a else 0):=fun a J=>by
   have M:=ND J
   exact S27 (H.squarefree_of_dvd M) A
    (fun q hq=>G q (mf.mpr ⟨pM hq,
     (dM hq).trans M,H.ne_zero⟩))
    (hgQ.2 (M.trans (DR m p0)) (Dv p0 m) (c.coprime_dvd_left M))
  have T :
    (∑d∈(m*p0).divisors,
     (if sv5 upper D β d then (μ d:R) else 0)*g d) -
     (∏q∈(m*p0).primeFactors,(1-g q)) =
    (1-g p0)*((∑a∈(dvs m),
     (if sv5 upper D β a then (μ a:R) else 0)*g a) -
      ∏q∈(pF m),(1-g q)) +
     (if upper then (1:R) else -1)*(g p0 *
      ∑a∈(dvs m) with S23 upper D β a p0,g a):=by
   rw[S26 H.ne_zero A F,
    sC rfl X,fs,<-mS,
    E,pI o,sF]
   have u:(∑a∈(dvs m),if S23 upper D β a p0 then
     (if upper then (1:R) else -1)*g p0*g a else 0) =
     (if upper then (1:R) else -1)*(g p0 *
      ∑a∈(dvs m),if S23 upper D β a p0 then g a else 0):=by
    rw[mS,mS]
    exact sC rfl fun _ _=>by split_ifs <;> ring
   rw[u];ring
  rw[T,ih m K H i,E,St o]
  have L:(insert p0 (pF m)).filter (· < p0) = ∅:=by
   ext q;simp only[mF,MI,notMem_empty,iff_false]
   rintro⟨rfl | hqm,l⟩
   · exact LI q l
   · exact lt_asymm l (G q hqm)
  have f:(insert p0 (pF m)).filter (p0 < ·)=(pF m):=by
   ext q;simp only[mF,MI]
   exact⟨fun ⟨hq,l⟩=>hq.resolve_left (ne_of_gt l),fun hq=>⟨oi hq,G q hq⟩⟩
  have V:∏q∈(pF m),q=m:=Np H
  have r:∀p∈(pF m),
    (1-g p0)*(g p*(∏q∈(pF m) with q<p,(1-g q)) *
     ∑a∈(∏q∈(pF m) with p<q,q).divisors with
      S23 upper D β a p,g a) =
    g p*(∏q∈insert p0 (pF m) with q<p,(1-g q)) *
     ∑a∈(∏q∈insert p0 (pF m) with p<q,q).divisors with
      S23 upper D β a p,g a:=fun p hp=>by
   have Y:p0<p:=G p hp
   have U:(insert p0 (pF m)).filter (· < p) =
     insert p0 ((pF m).filter (· < p)):=by
    ext q;simp only[mF,MI]
    exact⟨fun ⟨hq,l⟩=>hq.elim Oi (fun h=>oi ⟨h,l⟩),
     fun h=>h.elim (fun B=>⟨Oi B,B ▸ Y⟩) (fun ⟨B,k⟩=>⟨oi B,k⟩)⟩
   have O:(insert p0 (pF m)).filter (p < ·) =
     (pF m).filter (p < ·):=by
    ext q;simp only[mF,MI]
    exact⟨fun ⟨hq,l⟩=>⟨hq.resolve_left (by omega),l⟩,
     fun ⟨hq,l⟩=>⟨oi hq,l⟩⟩
   have e:p0∉(pF m).filter (· < p):=
    fun h=>o (mF.mp h).1
   rw[U,pI e,O];ring
  rw[L,prod_empty,mO,f,V]
  have W:(1-g p0)*((if upper then (1:R) else -1) *
    ∑p∈(pF m),g p*(∏q∈(pF m) with q<p,(1-g q)) *
     ∑a∈(∏q∈(pF m) with p<q,q).divisors with
      S23 upper D β a p,g a) =
    (if upper then (1:R) else -1) *
     ∑p∈(pF m),g p*(∏q∈insert p0 (pF m) with q<p,(1-g q)) *
      ∑a∈(∏q∈insert p0 (pF m) with p<q,q).divisors with
       S23 upper D β a p,g a:=by
   rw[<-ma,mc (1-g p0),ma,mS,
    sC rfl r]
  rw[W];ring
lemma S32{Q:N}(D:Sf Q)
  {g:N->R}(f:sv3 Q g)(I:∀q∈(pF Q),0<=g q)
  (m:N):
  (∑a∈(dvs Q) with (pF a).card=m,g a) <=
   (∑q∈(pF Q),g q)^m/(m.factorial:R):=by
 have J:∀(x y:R) (k:N),0<=x->0<=y ->
   x^(k+1)+(k+1:R)*y*x^k<=(x+y)^(k+1):=by
  intro x y k hx hy
  induction k with
  | zero => simp
  | succ k ih =>
   have X:0<=((k:R)+1)*y^2*x^k:=by positivity
   have M:=mR ih (AD hx hy)
   push_cast at ih M ⊢
   calc x^(k+1+1)+((k:R)+1+1)*y*x^(k+1)
       = (x^(k+1)+((k:R)+1)*y*x^k)*(x+y) -
           ((k:R)+1)*y^2*x^k:=by ring
     _<=(x+y)^(k+1)*(x+y)-0:=sub_le_sub M X
     _=(x+y)^(k+1+1):=by ring
 have K:∀(S:Fs N),(∀q∈S,0<=g q)->∀k:N,
   (∑A∈S.powersetCard k,∏q∈A,g q)<=(∑q∈S,g q)^k/(k.factorial:R):=by
  intro S
  induction S using cons_induction with
  | empty =>
   intro _ k;cases k
   · simp
   · rw[powersetCard_eq_empty.mpr (by simp)];simp
  | cons q s hqs ih =>
   intro G k
   have E:=G q (mem_cons_self q s)
   have n:∀r∈s,0<=g r:=fun r hr=>G r (mCM hr)
   cases k with
   | zero => simp
   | succ k =>
    rw[cons_eq_insert,powersetCard_succ_insert hqs]
    have O:Dt (s.powersetCard (k+1))
      ((s.powersetCard k).image (insert q)):=by
     refine disjoint_left.mpr fun A hA1 hA2=>?_
     rcases mi.mp hA2 with ⟨B,_,rfl⟩
     exact hqs ((mem_powersetCard.mp hA1).1 (fm q B))
    have i:SI (insert q) (s.powersetCard k:ST (Fs N)):=
     fun B1 hB1 B2 hB2 e=>by
      have Y:q∉B1:=fun h=>hqs ((mem_powersetCard.mp hB1).1 h)
      have c:q∉B2:=fun h=>hqs ((mem_powersetCard.mp hB2).1 h)
      simpa[eI Y,eI c] using
       cG (fun T:Fs N=>T.erase q) e
    rw[sU O,se i]
    have L:∀B∈s.powersetCard k,
      (∏r∈insert q B,g r)=g q * ∏r∈B,g r:=fun B hB =>
     pI fun h=>hqs ((mem_powersetCard.mp hB).1 h)
    rw[sC rfl L,<-mS,St hqs]
    have ih1:=ih n (k+1)
    have ih0:=mL (ih n k) E
    have P:(∑r∈s,g r)^(k+1)/((k+1).factorial:R) +
      g q*((∑r∈s,g r)^k/(k.factorial:R)) <=
      (g q + ∑r∈s,g r)^(k+1)/((k+1).factorial:R):=by
     rw[nf,cM,cA,cO]
     have j:(0:R)<(k.factorial:R):=by positivity
     have e:(∑r∈s,g r)^(k+1)/(((k:R)+1)*(k.factorial:R)) +
       g q*((∑r∈s,g r)^k/(k.factorial:R)) =
       ((∑r∈s,g r)^(k+1)+((k:R)+1)*g q*(∑r∈s,g r)^k) /
        (((k:R)+1)*(k.factorial:R)):=by field_simp
     rw[e,AC (g q)]
     exact dR
      (J _ _ k (sN n) E) (by positivity)
    exact lT (by linarith) P
 have b:(∑a∈(dvs Q) with (pF a).card=m,g a) =
   ∑A∈(pF Q).powersetCard m,∏q∈A,g q:=by
  refine SB (fun a _=>(pF a)) ?_ ?_ ?_ ?_
  · intro a ha
    rcases mF.mp ha with ⟨W,H⟩
    refine mem_powersetCard.mpr ⟨fun q hq=>?_,H⟩
    exact mf.mpr ⟨pM hq,
     (dM hq).trans (ND W),D.ne_zero⟩
  · intro a1 ha₁ a2 ha2 e
    have U:=D.squarefree_of_dvd (ND (mF.mp ha₁).1)
    have V:=D.squarefree_of_dvd (ND (mF.mp ha2).1)
    rw[<-Np U,<-Np V,
     e]
  · intro A hA
    rcases mem_powersetCard.mp hA with ⟨F,H⟩
    have d:(∏q∈A,q)∣Q:=by
     conv_rhs => rw[<-Np D]
     exact Fp A (pF Q) id F
    have p:(∏q∈A,q).primeFactors=A:=
     PP fun q hq=>pM (F hq)
    exact⟨∏q∈A,q,mF.mpr
     ⟨Nme.mpr ⟨d,D.ne_zero⟩,by rw[p,H]⟩,p⟩
  · intro a ha
    exact f.sv4 D (ND (mF.mp ha).1)
 rw[b]
 exact K (pF Q) I m
lemma S33{upper:BB}{D β z:R}
  (d:0<D)(hz:0<z)(Y:1<β):
  ∀(j:N) {a:N},sv5 upper D β a ->
   (if upper then Even (pF a).card else Odd (pF a).card) ->
   2*j<=(pF a).card ->
   (∀q∈(pF a),(q:R)<z) ->
   (a:R)<=D^(1-((β-1)/(β+1))^j) *
    z^(((β-1)/(β+1))^j*(((pF a).card-2*j:N):R)):=by
 intro j
 induction j with
 | zero =>
  intro a ha _ _ B
  simp only[PZ,su,rrp,oM,mul_zero,tsub_zero,
   rnP]
  have J:(a:R) = ∏q∈(pF a),(q:R):=by
   rw[<-CP,Np ha.1]
  rw[J,<-PC]
  gcongr with q hq
  exact(B q hq).le
 | succ j ih =>
  intro a ha p h2j B
  have m:2<=(pF a).card:=by omega
  have V:a≠1:=by rintro rfl;simp at m
  obtain⟨a1,q1,rfl,-,X,s,g,c⟩:=
   sv9 ha.1 V
  obtain⟨i,-⟩:=(sv8 s X g).mp ha
  have H:a1≠1:=by
   rintro rfl;rw[N.primeFactors_one,card_empty] at c;omega
  obtain⟨a2,q2,rfl,-,E,F,t,G⟩:=
   sv9 s H
  obtain⟨I,o⟩:=(sv8 F E t).mp i
  have P:(if upper then Even (pF a2).card else Odd (pF a2).card):=by
   rw[c,G] at p
   cases upper <;> simp only[Bf,↓rI] at p ⊢ <;>
    rcases p with ⟨k,hk⟩ <;> exact⟨k-1,by omega⟩
  have O:2*j<=(pF a2).card:=by omega
  have U:∀r∈(pF a2),(r:R)<z:=fun r hr =>
   B r (mf.mpr ⟨pM hr,
    ((dM hr).trans (DR a2 q2)).trans
     (DR (a2*q2) q1),ha.1.ne_zero⟩)
  have ih2:=ih I P O U
  have b:(a2:R)*(q2:R)^(β+1)<D:=o P
  have A:(0:R)<(a2:R):=by exact_mod_cast pZ F.ne_zero
  have Q:(0:R)<(q2:R):=by exact_mod_cast E.pos
  have T:(q1:R)<(q2:R):=by
   exact_mod_cast g q2 (mf.mpr ⟨E,Dv q2 a2,s.ne_zero⟩)
  have L:((a2*q2*q1).primeFactors.card-2*(j+1):N) =
    (pF a2).card-2*j:=by omega
  rw[L]
  set θ:=(β-1)/(β+1)
  have M:0<= θ:=DN (by linarith) (by linarith)
  have S:1-θ=2/(β+1):=by simp only[θ];field_simp;ring
  have n:0<=1-θ:=by rw[S];positivity
  have l:((a2*q2*q1:N):R)<=(a2:R)*(q2:R)^(2:R):=by
   have e:(q2:R)^(2:R)=(q2:R)*(q2:R):=by
    rw[show(2:R)=((2:N):R) by norm_num,rnP];ring
   push_cast;rw[e]
   linarith[mL T.le (mP A Q).le]
  have K:(a2:R)*(q2:R)^(2:R) =
    ((a2:R)*(q2:R)^(β+1))^(1-θ)*(a2:R)^θ:=by
   rw[mw A.le (rN Q.le _),<-rM Q.le,
    show(β+1)*(1-θ)=2 by rw[S];field_simp,
    show(a2:R)^(1-θ)*(q2:R)^(2:R)*(a2:R)^θ =
     ((a2:R)^(1-θ)*(a2:R)^θ)*(q2:R)^(2:R) by ring,
    <-rA A,SA,rO]
  have f:((a2:R)*(q2:R)^(β+1))^(1-θ)<=D^(1-θ):=
   rL (mP A (Rr Q _)).le b.le n
  set m2:=(((pF a2).card-2*j:N):R)
  have W:(a2:R)^θ<=D^((1-θ^j)*θ)*z^(θ^(j+1)*m2):=by
   calc (a2:R)^θ<=(D^(1-θ^j)*z^(θ^j*m2))^θ:=
         rL A.le ih2 M
     _=(D^(1-θ^j))^θ*(z^(θ^j*m2))^θ:=
         mw (rN d.le _) (rN hz.le _)
     _=D^((1-θ^j)*θ)*z^(θ^(j+1)*m2):=by
         rw[<-rM d.le,<-rM hz.le,
           show θ^j*m2*θ=θ^(j+1)*m2 by ring]
  calc ((a2*q2*q1:N):R)
     <=((a2:R)*(q2:R)^(β+1))^(1-θ)*(a2:R)^θ:=K ▸ l
    _<=D^(1-θ)*(D^((1-θ^j)*θ)*z^(θ^(j+1)*m2)):=
        mM f W (rN A.le _) (rN d.le _)
    _=(D^(1-θ)*D^((1-θ^j)*θ))*z^(θ^(j+1)*m2):=by ring
    _=D^(1-θ^(j+1))*z^(θ^(j+1)*m2):=by
        rw[<-rA d,show 1-θ+(1-θ^j)*θ=1-θ^(j+1) by ring]
lemma S34{upper:BB}{D β z:R}
  (d:0<D)(hz:0<z)(A:1<β):
  ∀(j:N) {a:N},sv5 upper D β a ->
   (if upper then Even (pF a).card else Odd (pF a).card) ->
   2*j<=(pF a).card ->
   (∀q∈(pF a),(q:R)<z) ->
   ln (a:R)<=(1-((β-1)/(β+1))^j)*ln D +
    ((β-1)/(β+1))^j*(((pF a).card-2*j:N):R)*ln z:=by
 intro j a ha hpar h2j hqz
 have m:=S33 d hz A j ha hpar h2j hqz
 have H:(0:R)<(a:R):=by exact_mod_cast pZ ha.1.ne_zero
 have l:=lL H m
 rwa [lM (Rr d _).ne' (Rr hz _).ne',
  lw d,lw hz] at l
end Nat
namespace Finset
lemma S35{RR:Type*} [Cg RR](S:Fs N)(f:N->RR):
  (∑p∈S,f p * ∏q∈S with q<p,(1-f q))=1 - ∏q∈S,(1-f q):=by
 suffices ∀n:N,∀S:Fs N,S.card=n ->
   (∑p∈S,f p * ∏q∈S with q<p,(1-f q))=1 - ∏q∈S,(1-f q) from
  this S.card S rfl
 intro n
 induction n with
 | zero => intro S h0;rw[Fs.card_eq_zero.mp h0];simp
 | succ n ih =>
  intro S B
  have e:S.Nonempty:=card_pos.mp (by omega)
  let p0:=S.max' e
  have P:p0∈S:=max'_mem S e
  let S':=S.erase p0
  have c:S'.card=n:=by rw[card_erase_of_mem P,B];omega
  rw[<-sum_erase_add _ _ P,<-mul_prod_erase _ _ P]
  have F:S.filter (· < p0)=S':=by
   ext q;simp only[mF,mE,S']
   exact⟨fun ⟨hq,l⟩=>⟨ne_of_lt l,hq⟩,
    fun ⟨E,hq⟩=>⟨hq,LN (le_max' S q hq) E⟩⟩
  have H:∀p∈S',S.filter (· < p)=S'.filter (· < p):=fun p hp'=>by
   have A:p<p0:=LN (le_max' S p (mE.mp hp').2)
    (mE.mp hp').1
   ext q;simp only[mF,mE,S']
   exact⟨fun ⟨hq,Q⟩=>⟨⟨ne_of_lt (Q.trans A),hq⟩,Q⟩,
    fun ⟨⟨_,hq⟩,Q⟩=>⟨hq,Q⟩⟩
  have s:(∑p∈S',f p * ∏q∈S with q<p,(1-f q)) =
    ∑p∈S',f p * ∏q∈S' with q<p,(1-f q):=
   sC rfl fun p hp'=>by rw[H p hp']
  rw[s,ih S' c,F];ring
end Finset
end
section
namespace Nat
def S36(P:N)(g:N->R)(κ K:R):Prop:=
 0<κ∧1<=K∧sv3 P g ∧
  (∀p∈(pF P),0<=g p∧g p<1) ∧
  ∀⦃w z:R⦄,2<=w->w<=z ->
   (∏p∈(pF P).filter (fun p:N=>w<=(p:R)∧(p:R)<z),(1-g p)⁻¹) <=
    K*(ln z/ln w)^κ
lemma S37{P:N}{g:N->R}{κ K w z:R}
  (d:S36 P g κ K)(E:∀p∈(pF P),(p:R)<z)
  (hw:2<=w)(F:w<=z):
  (∑p∈(pF P).filter (fun p:N=>w<=(p:R)),g p) <=
   ln K+κ*ln (ln z/ln w):=by
 rcases d with ⟨_,k,_,G,D⟩
 have f:(pF P).filter (fun p:N=>w<=(p:R)∧(p:R)<z) =
   (pF P).filter (fun p:N=>w<=(p:R)):=by
  ext p;simp only[mF]
  exact⟨fun ⟨hp,W,_⟩=>⟨hp,W⟩,fun ⟨hp,W⟩=>⟨hp,W,E p hp⟩⟩
 have A:ex (∑p∈(pF P).filter (fun p:N=>w<=(p:R)),g p) <=
   K*(ln z/ln w)^κ:=by
  rw[exp_sum,<-f];refine lT ?_ (D hw F)
  gcongr with p hp
  have I:0<1-g p:=sub_pos.mpr (G p (mF.mp hp).1).2
  exact(lc (eP (g p)) I).mpr
   (exp_neg (g p) ▸ by linarith[ra (-g p)])
 have H:0<ln z/ln w:=
  _root_.div_pos (lp (by linarith)) (lp (by linarith))
 have B:0<K:=by linarith
 have l:=lL (eP _) A
 rwa [lE,lM B.ne' (Rr H _).ne',
  lw H] at l
lemma S38{P:N}{g:N->R}{κ K w z:R}
  (d:S36 P g κ K)(J:∀p∈(pF P),(p:R)<z)
  (hw:2<=w)(M:w<=z):
  (∑p∈(pF P).filter (fun p:N=>w<=(p:R)),
   g p * ∏q∈(pF P).filter (· < p),(1-g q)) <=
   (∏q∈(pF P),(1-g q))*(K*(ln z/ln w)^κ-1):=by
 rcases d with ⟨_,_,_,G,I⟩
 let Sw:=(pF P).filter fun p:N=>w<=(p:R)
 let Slt:=(pF P).filter fun p:N=>(p:R)<w
 have a:(pF P)=Slt ∪ Sw:=by
  ext q;simp only[MU,mF,Slt,Sw]
  exact⟨fun hq=>(lt_or_ge (q:R) w).imp (fun h=>⟨hq,h⟩) (fun h=>⟨hq,h⟩),
   fun h=>h.elim And.left And.left⟩
 have H:Dt Slt Sw:=disjoint_left.mpr fun q h1 h2 =>
  nLG (mF.mp h2).2 (mF.mp h1).2
 have F:∀p∈Sw,(pF P).filter (· < p)=Slt ∪ Sw.filter (· < p):=
  fun p hp=>by
   have L:w<=(p:R):=(mF.mp hp).2
   ext q;simp only[mF,MU,Slt,Sw]
   refine⟨fun ⟨hq,A⟩=>?_,fun h=>?_⟩
   · rcases lt_or_ge (q:R) w with Q | Q
     · exact Oi ⟨hq,Q⟩
     · exact oi ⟨⟨hq,Q⟩,A⟩
   · rcases h with ⟨hq,Q⟩ | ⟨⟨hq,_⟩,A⟩
     · exact⟨hq,by exact_mod_cast Q.trans_le L⟩
     · exact⟨hq,A⟩
 have r:(∑p∈Sw,g p * ∏q∈(pF P).filter (· < p),(1-g q)) =
   (∏q∈Slt,(1-g q)) * ∑p∈Sw,g p * ∏q∈Sw.filter (· < p),(1-g q):=by
  rw[mS];refine sC rfl fun p hp=>?_
  rw[F p hp,pU (H.mono_right (fS _ _))];ring
 rw[r,Sw.S35 g]
 have E:(∏q∈(pF P),(1-g q)) =
   (∏q∈Slt,(1-g q)) * ∏q∈Sw,(1-g q):=by
  conv_lhs => rw[a];exact pU H
 have D:(∏q∈Sw,(1-g q))*(∏q∈Sw,(1-g q)⁻¹)=1:=by
  rw[<-fp];exact pO fun q hq =>
   Ml (sub_pos.mpr (G q (mF.mp hq).1).2).ne'
 have B:(∏q∈Slt,(1-g q))*(1 - ∏q∈Sw,(1-g q)) =
   (∏q∈(pF P),(1-g q))*((∏q∈Sw,(1-g q)⁻¹)-1):=by
  rw[E];linear_combination -(∏q∈Slt,(1-g q))*D
 rw[B]
 have f:(pF P).filter (fun p:N=>w<=(p:R)∧(p:R)<z)=Sw:=by
  ext p;simp only[mF,Sw]
  exact⟨fun ⟨hp,W,_⟩=>⟨hp,W⟩,fun ⟨hp,W⟩=>⟨hp,W,J p hp⟩⟩
 exact mL (sub_le_sub_right (f ▸ I hw M) 1)
  (PN fun q hq=>(sub_pos.mpr (G q hq).2).le)
lemma S39(x:R):ex x-1<=x*ex x:=by
 have h:=mR (ra (-x)) (eP x).le
 rw[aMM,oM,neg_mul,<-eA,neg_add_cancel,exp_zero] at h;linarith
lemma S40:(1000/2729:R)<=ex (-1):=by
 have hp:=pL (by norm_num)
  (show(127/128:R)<=ex (-1/128) by linarith[ra (-1/128)]) 128
 rw[<-Re,show(128:N)*(-1/128:R) = -1 by norm_num] at hp
 exact lT (by norm_num) hp
lemma S41:(1000/2729:R)^2<=ex (-2):=by
 have hp:=pL (by norm_num) S40 2
 rwa [<-Re,show(2:N)*(-1:R) = -2 by norm_num] at hp
lemma S42:ex (20/9)/36<=265/1000:=by
 have hp:=pL (by norm_num)
  (show(35/36:R)<=ex (-1/36) by linarith[ra (-1/36)]) 80
 rw[<-Re,show(80:N)*(-1/36:R) = -20/9 by norm_num] at hp
 have hm:=mR hp (eP (20/9)).le
 rw[<-eA,show(-20/9:R)+20/9=0 by norm_num,exp_zero] at hm
 have n:(1000/(265*36):R)<=(35/36:R)^80:=by norm_num
 nlinarith[eP (20/9)]
lemma S43{θ:R}(A:θ<=2):
  ex (10*θ/9)<=(9/7:R)*ex θ:=by
 have p:0<9-θ:=by linarith
 have hm:=mR
  (show(9-θ)/9<=ex (-θ/9) by linarith[ra (-θ/9)])
  (eP (θ/9)).le
 rw[<-eA,show -θ/9+θ/9=0 by ring,exp_zero] at hm
 have H:ex (θ/9)<=9/(9-θ):=(lI p).mpr (by linarith)
 have e:ex (θ/9)<=9/7:=
  H.trans ((df p (by norm_num)).mpr (by linarith))
 calc ex (10*θ/9)=ex (θ/9)*ex θ:=by
       rw[<-eA];congr 1;ring
   _<=(9/7:R)*ex θ:=mR e (eP θ).le
lemma S44{X:R}{m:N}(x:0<=X)(M:1<= m):
  (ex X-1)*X^m/(m.factorial:R) <=
   (4/27:R)*(1/6:R)^m*ex (10*X):=by
 have A:((m:R)+1)<=(4/3:R)*(3/2:R)^m:=by
  induction m with
  | zero => omega
  | succ k ih =>
   rcases eN k 0 with rfl | hk0
   · norm_num
   · obtain⟨k',rfl⟩:=eZ hk0
     have ih':=ih (by omega)
     have p:(1:R)<=(3/2:R)^k':=oP (by norm_num:(1:R)<=3/2)
     push_cast at ih' ⊢
     rw[_root_.pow_succ] at ih';rw[_root_.pow_succ,_root_.pow_succ];linarith
 have E:=rp (9*X) (by positivity) (m+1)
 have B:(ex X-1)*X^m/(m.factorial:R) <=
   X^(m+1)*ex X/(m.factorial:R):=
  dR ((mR (S39 X)
   (pN x m)).trans_eq (by rw[_root_.pow_succ];ring)) (by positivity)
 have H:X^(m+1)/(m.factorial:R)=((m:R)+1)*(1/9:R)^(m+1) *
   ((9*X)^(m+1)/((m+1).factorial:R)):=by
  rw[nf,cM,cA,cO,MP 9 X (m+1),
   oD,inv_pow]
  have:(9:R)^(m+1)≠0:=by positivity
  have:((m:R)+1)≠0:=by positivity
  field_simp
 have D:((m:R)+1)*(1/9:R)^(m+1)<=(4/27:R)*(1/6:R)^m:=by
  calc ((m:R)+1)*(1/9:R)^(m+1)
     <=((4/3:R)*(3/2:R)^m)*((1/9:R)*(1/9:R)^m):=by
        rw[_root_.pow_succ'];exact mR A (by positivity)
    _=(4/27:R)*((3/2*(1/9):R)^m):=by rw[MP];ring
    _=(4/27:R)*(1/6:R)^m:=by norm_num
 calc (ex X-1)*X^m/(m.factorial:R)
    <=(X^(m+1)/(m.factorial:R))*ex X:=by simpa[mul_div_right_comm] using B
   _=((m:R)+1)*(1/9:R)^(m+1) *
         ((9*X)^(m+1)/((m+1).factorial:R))*ex X:=by rw[H]
   _<=((4/27:R)*(1/6:R)^m)*ex (9*X)*ex X:=by gcongr
   _=(4/27:R)*(1/6:R)^m*ex (10*X):=by
       rw[ma,<-eA];congr 2;ring
lemma S45{r:R}(A:0<=r)(B:r<1)(NN:N):
  ∑j∈rg NN,r^j<=1/(1-r):=by
 simpa[oD,tO A B] using
  (sO A B).sum_le_tsum (rg NN) fun _ _=>pN A _
lemma S46{K θ:R}(k:1<=K)(A:0<= θ){ms j:N}
  (m:1<= ms+2*j):
  (ex (ln K+(θ+2*(j:R))/9)-1) *
   (ln K+(θ+2*(j:R))/9)^(ms+2*j)/((ms+2*j).factorial:R) <=
   (4/27:R)*(1/6:R)^ms*K^10*ex (10*θ/9) *
    (ex (20/9)/36)^j:=by
 have H:0<K:=by linarith
 refine(S44
  (AD (lN k) (by positivity)) m).trans (le_of_eq ?_)
 rw[show 10*(ln K+(θ+2*(j:R))/9) =
   (10:N)*ln K+10*θ/9+(j:R)*(20/9) by push_cast;ring,
  eA,eA,Re,eL H,Re,
  _root_.pow_add,_root_.pow_mul,div_pow];norm_num;ring
lemma S47{K θ:R}(A:1<=K)(F:0<= θ)(G:θ<=2)
  (ms M:N):
  (∑j∈rg M,
   (ex (ln K+(θ+2*(j:R))/9)-1) *
    (ln K+(θ+2*(j:R))/9)^(ms+2*j)/((ms+2*j).factorial:R)) <=
   ex (θ-(ms:R)-2)*K^10:=by
 have H:0<K:=by linarith
 set r6:=ex (20/9)/36
 have X:r6<=265/1000:=S42
 have E:0<=r6:=DN (eP _).le (by norm_num)
 have D:r6<1:=by linarith
 by_cases m:ms=0
 · subst m
   cases M with
   | zero => rw[range_zero,sE];positivity
   | succ M' =>
    rw[sum_range_succ']
    simp only[cZ,mul_zero,AZ,_root_.pow_zero,fZ,
     cO,de,mO,SZ]
    have S:(K-1)*K<=(1/23:R)*K^10:=by
     set y:=K-1;have hy:0<=y:=by linarith
     rw[show K=1+y by simp[y]]
     have s:(1+y)^9-(387420489/16777216:R)*y =
       (8*y-1)^2*(1+(32009911/16777216:R)*y +
        (2649783/1048576:R)*y^2+(609317/262144:R)*y^3 +
        (11959/8192:R)*y^4+(2451/4096:R)*y^5 +
        (37/256:R)*y^6+(1/64:R)*y^7):=by ring
     have n:0<=(1+y)^9-(387420489/16777216:R)*y:=by rw[s];positivity
     have u:=mR (by nlinarith:23*y<=(1+y)^9)
      (by linarith:0<=1+y)
     rw[<-_root_.pow_succ] at u;norm_num at u;linarith
    have T:ex (ln K+θ/9)-1 <=
      (1/23+θ/9)*ex (θ/9)*K^10:=by
     have W:ln K<=K-1:=rl H
     have I:K<=K^10:=LW A (by norm_num)
     have P:(K-1)*K+(θ/9)*K<=(1/23)*K^10+(θ/9)*K^10:=by
      linarith[mL I (show 0<= θ/9 by positivity)]
     have L:ex (ln K+θ/9)=K*ex (θ/9):=by
      rw[eA,eL H]
     calc ex (ln K+θ/9)-1
        <=((K-1)+θ/9)*(K*ex (θ/9)):=by
           rw[<-L]
           exact(S39 _).trans
             (mR (by linarith) (eP _).le)
       _=((K-1)*K+(θ/9)*K)*ex (θ/9):=by ring
       _<=((1/23)*K^10+(θ/9)*K^10)*ex (θ/9):=
           mR P (eP _).le
       _=(1/23+θ/9)*ex (θ/9)*K^10:=by ring
    have t:(∑k∈rg M',
      (ex (ln K+(θ+2*((k+1:N):R))/9)-1) *
       (ln K+(θ+2*((k+1:N):R))/9)^(0+2*(k+1)) /
        ((0+2*(k+1)).factorial:R)) <=
      (4/27:R)*(r6/(1-r6))*ex (10*θ/9)*K^10:=by
     refine(sL (g:=fun k =>
      (4/27:R)*K^10*ex (10*θ/9)*r6*r6^k) fun k _=>?_).trans ?_
     · have hb:=S46 A F (ms:=0) (j:=k+1) (by omega)
       change _<=(4/27:R)*(1/6)^0*K^10*ex (10*θ/9) *
        r6^(k+1) at hb
       simp only[_root_.pow_zero,oM,_root_.pow_succ] at hb
       exact hb.trans_eq (by ring)
     · rw[<-mS]
       have d:=mL (S45 E D M')
        (a:=(4/27:R)*K^10*ex (10*θ/9)*r6) (by positivity)
       linarith[show(4/27:R)*K^10*ex (10*θ/9)*r6*(1/(1-r6)) =
        (4/27:R)*(r6/(1-r6))*ex (10*θ/9)*K^10 by ring]
    have b:(1/23+θ/9)*ex (θ/9)<=(131/2000:R)*ex θ:=by
     have hs:=sum_le_exp_of_nonneg (x:=8*θ/9) (by positivity) 4
     rw[Sc,Sc,Sc,
      sum_range_one] at hs
     norm_num [N.factorial] at hs
     have s:(131/2000:R) *
       (1+8*θ/9+(8*θ/9)^2/2+(8*θ/9)^3/6)-(1/23+θ/9) =
       (2096/273375:R)*θ*(θ-3/4)^2 +
        (3406/91125:R)*(θ-10425/13624)^2 +
        (1733143/12690756000:R):=by ring
     have p:(1/23+θ/9)<=(131/2000:R)*ex (8*θ/9):=by
      have:0<=(131/2000:R) *
        (1+8*θ/9+(8*θ/9)^2/2+(8*θ/9)^3/6) -
         (1/23+θ/9):=by rw[s];positivity
      linarith
     exact(mR p (eP _).le).trans_eq
      (by rw[ma,<-eA];congr 2;ring)
    have Y:r6/(1-r6)<=265/735:=by
     rw[di (by linarith:0<1-r6)];linarith
    have c:(4/27:R)*(r6/(1-r6))*ex (10*θ/9) <=
      (4/27:R)*(265/735)*(9/7)*ex θ:=
     (mM (show(4/27:R)*(r6/(1-r6))<=(4/27)*(265/735) by linarith)
      (S43 G) (eP _).le (by positivity)).trans_eq (by ring)
    have J:(1/23+θ/9)*ex (θ/9) +
      (4/27:R)*(r6/(1-r6))*ex (10*θ/9)<=ex (θ-2):=by
     have B:(131/2000:R)+(4/27:R)*(265/735)*(9/7) <=
       (1000/2729:R)^2:=by norm_num
     exact(show _<=(1000/2729:R)^2*ex θ by nlinarith[eP θ]).trans
      ((mR S41 (eP θ).le).trans_eq
       (by rw[<-eA];congr 1;ring))
    nlinarith[t,T,J,pP H 10]
 · refine(sL fun j _ =>
    S46 A F (ms:=ms) (j:=j) (by omega)).trans ?_
   change ∑j∈rg M,
    (4/27:R)*(1/6:R)^ms*K^10*ex (10*θ/9)*r6^j<= _
   rw[<-mS]
   refine(mL (S45 E D M)
    (by positivity)).trans ?_
   have V:(1/6:R)^ms<=(2729/6000:R)*ex (-(ms:R)):=by
    have hp:(1000/2729:R)^ms<=ex (-(ms:R)):=by
     have:=pL (by norm_num) S40 ms
     rwa [<-Re,show(ms:R)*(-1) = -(ms:R) by ring] at this
    obtain⟨k,rfl⟩:=eZ m
    have r:(1/6:R)^(k+1)<=(2729/6000:R)*(1000/2729:R)^(k+1):=by
     rw[_root_.pow_succ',_root_.pow_succ']
     linarith[pL (by norm_num:(0:R)<=1/6)
      (by norm_num:(1/6:R)<=1000/2729) k]
    exact r.trans (mL hp (by norm_num))
   have Q:1/(1-r6)<=1000/735:=by
    rw[df (by linarith:0<1-r6) (by norm_num)];linarith
   have U:=S43 G
   have B:(4/27:R)*(2729/6000)*(9/7)*(1000/735) <=
     (1000/2729:R)^2:=by norm_num
   have O:=S41
   calc (4/27:R)*(1/6:R)^ms*K^10*ex (10*θ/9)*(1/(1-r6))
      <=((4/27:R)*((2729/6000:R)*ex (-(ms:R))) *
           ((9/7:R)*ex θ)*(1000/735))*K^10:=by
         rw[show(4/27:R)*(1/6:R)^ms*K^10*ex (10*θ/9) *
           (1/(1-r6))=((4/27:R)*(1/6:R)^ms*ex (10*θ/9) *
             (1/(1-r6)))*K^10 by ring];gcongr
     _=((4/27:R)*(2729/6000)*(9/7)*(1000/735)) *
           (ex (-(ms:R))*ex θ)*K^10:=by ring
     _<=ex (-2)*(ex (-(ms:R))*ex θ)*K^10:=by
         gcongr;exact B.trans O
     _=ex (θ-(ms:R)-2)*K^10:=by
         rw[<-eA,<-eA];congr 2;ring
lemma S48{upper:BB}{D β z s:R}{a p:N}
  (E:0<D)(L:1<z)(I:1<β)(d:z^s<=D)
  (H:S23 upper D β a p)(j:N)(J:2*j<=(pF a).card)
  (Q:∀q∈(pF a),(q:R)<z):
  ((β-1)/(β+1))^j*(s-(((pF a).card-2*j:N):R))*ln z <=
   (β+1)*ln (p:R):=by
 have A:0<z:=by linarith
 have r:=S34 E A I j
  H.1 H.2.2.1 J Q
 have G:(0:R)<(a:R):=by exact_mod_cast pZ H.1.1.ne_zero
 have B:(0:R)<(p:R):=by exact_mod_cast H.2.1.pos
 have K:ln D<=ln (a:R)+(β+1)*ln (p:R):=by
  have:=lL E H.2.2.2
  rwa [lM G.ne' (Rr B _).ne',lw B] at this
 have F:s*ln z<=ln D:=by
  have:=lL (Rr A s) d
  rwa [lw A] at this
 set γ:=(β-1)/(β+1)
 have P:0<γ:= _root_.div_pos (by linarith) (by linarith)
 change ln (a:R) <=
  (1-γ^j)*ln D+γ^j*(((pF a).card-2*j:N):R)*ln z at r
 linarith[mL F (show 0<= γ^j by positivity)]
lemma S49{a b:R}(ha:0<a)(hb:0<b):
  ln (a/b)<=(a-b)/b:=
 (rl (_root_.div_pos ha hb)).trans_eq (div_sub_one hb.ne')
lemma S50{P:N}(A:Sf P)(p:N):
  (∏q∈(pF P) with p<q,q)∣P:=by
 conv_rhs => rw[<-Np A]
 exact Fp _ _ id (fS _ _)
lemma S51{P:N}(p:Sf P){g:N->R}
  {κ K:R}(d:S36 P g κ K){a:N}(A:a∣P):0<=g a:=by
 rw[d.2.2.1.sv4 p A]
 exact PN fun q hq=>(d.2.2.2.1 q (mf.mpr
  ⟨pM hq,(dM hq).trans A,
   p.ne_zero⟩)).1
lemma S52(upper:BB){P:N}(B:Sf P){g:N->R}
  {κ K z s D:R}(d:S36 P g κ K)(hz:2<=z)
  (F:∀p∈(pF P),(p:R)<z)(U:z^s<=D)(ms j:N)
  (o:0<(ms:R)+2+9*κ-s)(e:(ms:R)+2+9*κ-s<=2):
  (∑p∈(pF P),g p*(∏q∈(pF P) with q<p,(1-g q)) *
   ∑a∈(∏q∈(pF P) with p<q,q).divisors with
    S23 upper D (9*κ+1) a p ∧
     (pF a).card=ms+2*j,g a) <=
  (∏q∈(pF P),(1-g q)) *
   ((ex (ln K+((ms:R)+2+9*κ-s+2*(j:R))/9)-1) *
    (ln K+((ms:R)+2+9*κ-s+2*(j:R))/9)^(ms+2*j) /
     ((ms+2*j).factorial:R)):=by
 rcases d with ⟨H,k,hb,G,he⟩
 have d:S36 P g κ K:= ⟨H,k,hb,G,he⟩
 set β:=9*κ+1
 set θ:=(ms:R)+2+9*κ-s
 set VP:=∏q∈(pF P),(1-g q)
 have L:0<=VP:=PN fun q hq=>(sub_pos.mpr (G q hq).2).le
 have E:1<z:=by linarith
 have hf:0<D:=(Rr (by linarith) s).trans_le U
 have hn:1<β:=by simp only[β];linarith
 let Qgt:N->N:=fun p=>∏q∈(pF P) with p<q,q
 set γ:=(β-1)/(β+1)
 have hp:0<γ:= _root_.div_pos (by linarith) (by linarith)
 have n:9*κ<= s-(ms:R):=by simp only[θ] at e;linarith
 have S:0<s-(ms:R):=by linarith
 set uj:= γ^j*(s-(ms:R))/(β+1)
 have v:0<uj:=by positivity
 have O:∀p∈(pF P),¬ (uj*ln z<=ln (p:R)) ->
   (∑a∈(Qgt p).divisors with
    S23 upper D β a p∧(pF a).card=ms+2*j,g a)=0:=
  fun p _ hnot_le=>sZ fun a ha=>FE <| hnot_le <| by
   rcases mF.mp ha with ⟨hh,hc,hv⟩
   have hg:a∣P:=(ND hh).trans (S50 B p)
   have l:=S48 hf E hn U hc j
    (by omega) fun q hq=>F q (mf.mpr ⟨pM hq,
      (dM hq).trans hg,B.ne_zero⟩)
   rw[show (pF a).card-2*j=ms by omega] at l
   rw[show uj*ln z=γ^j*(s-(ms:R))*ln z/(β+1) by
    simp only[uj];ring]
   exact(di (by linarith)).mpr (by change γ^j*_*_<= _ at l;linarith)
 set Xj:=ln K+(θ+2*(j:R))/9
 have M:0<=Xj:=AD (lN k) (by positivity)
 by_cases u:1<=uj
 · rw[sZ fun p A=>by
    have hd:(0:R)<p:=cP.mpr (pM A).pos
    rw[O p A (by
     linarith[Lg hd (F p A),
      lML (lp E).le u]),
     mul_zero]]
   exact mN L (DN (mN (by linarith[ra Xj])
    (pN M _)) (by positivity))
 · have y:uj<1:=lt_of_not_ge u
   let w:=max 2 (z^uj)
   have W:2<=w:=LL 2 _
   have T:w<=z:=max_le hz (by
    conv_rhs => rw[<-rO z]
    exact reL E.le y.le)
   have J:0<ln w:=lp (by linarith)
   have Y:ln z/ln w<=1/uj:=by
    rw[df J v,oM,mc]
    have h2:=lL (Rr (by linarith) uj) (lR 2 (z^uj))
    rwa [lw (by linarith)] at h2
   have hr:κ*ln (1/uj)<=(θ+2*(j:R))/9:=by
    have f:0<(9*κ+2)/(9*κ):=by positivity
    have V:1/uj=((9*κ+2)/(s-(ms:R)))*((9*κ+2)/(9*κ))^j:=by
     have hs:s-(ms:R)≠0:=S.ne'
     simp only[uj,γ,β,show 9*κ+1-1=9*κ by ring,
      show 9*κ+1+1=9*κ+2 by ring,div_pow];field_simp
    rw[V,lM (by positivity) (pP f j).ne',lP]
    have ht:κ*ln ((9*κ+2)/(s-(ms:R)))<= θ/9:=by
     have hl:=(S49 (by positivity) S).trans
      (show(9*κ+2-(s-(ms:R)))/(s-(ms:R))<= θ/(9*κ) by
       rw[show 9*κ+2-(s-(ms:R))=θ by simp only[θ];ring]
       exact dL o.le (by positivity) n)
     exact(mL hl H.le).trans_eq (by field_simp)
    have hu:κ*((j:R)*ln ((9*κ+2)/(9*κ)))<=2*(j:R)/9:=by
     have hl:=mL
      (S49 (a:=9*κ+2) (b:=9*κ) (by positivity) (by positivity))
      (mN H.le (cN j))
     calc κ*((j:R)*ln ((9*κ+2)/(9*κ)))
         = κ*(j:R)*ln ((9*κ+2)/(9*κ)):=by ring
       _<= κ*(j:R)*((9*κ+2-9*κ)/(9*κ)):=hl
       _=2*(j:R)/9:=by field_simp;ring
    linarith
   have Q:ln K+κ*ln (ln z/ln w)<=Xj:=by
    have hl:=lL (_root_.div_pos (lp E) J) Y
    simp only[Xj];linarith[mL hl H.le]
   have m:K*(ln z/ln w)^κ<=ex Xj:=by
    have X:0<ln z/ln w:= _root_.div_pos (lp E) J
    rw[show K*(ln z/ln w)^κ =
     ex (ln K+κ*ln (ln z/ln w)) by
     rw[eA,eL (by linarith),mc κ,exp_mul,
      eL X]]
    exact exp_le_exp.mpr Q
   have x:(∑p∈(pF P),g p*(∏q∈(pF P).filter (· < p),(1-g q)) *
     ∑a∈(Qgt p).divisors with
      S23 upper D β a p∧(pF a).card=ms+2*j,g a) =
     ∑p∈(pF P).filter (fun p:N=>w<=(p:R)),g p *
      (∏q∈(pF P).filter (· < p),(1-g q)) *
      ∑a∈(Qgt p).divisors with
       S23 upper D β a p∧(pF a).card=ms+2*j,g a:=by
    symm;refine st (fS _ _) fun p A hnot=>?_
    have hk:(p:R)<w:=lt_of_not_ge fun hi=>hnot (mF.mpr ⟨A,hi⟩)
    have hj:(2:R)<=p:=N.ofNat_le_cast.mpr (pM A).two_le
    rw[O p A fun hlow=>not_le_of_gt hk (max_le hj (by
     rw[rr (by linarith),<-eL (by linarith:(0:R)<p)]
     exact exp_le_exp.mpr (by linarith))),mul_zero]
   have i:(∑p∈(pF P),g p *
     (∏q∈(pF P).filter (· < p),(1-g q)) *
     ∑a∈(Qgt p).divisors with
      S23 upper D β a p∧(pF a).card=ms+2*j,g a) <=
     (∑p∈(pF P).filter (fun p:N=>w<=(p:R)),
      g p * ∏q∈(pF P).filter (· < p),(1-g q)) *
      (Xj^(ms+2*j)/((ms+2*j).factorial:R)):=by
    rw[x,sM];refine sL fun p hp_flt=>?_
    rcases mF.mp hp_flt with ⟨A,hm⟩
    refine mL ?_ (mN (G p A).1 (PN fun q hq =>
     (sub_pos.mpr (G q (mF.mp hq).1).2).le))
    have I:(Qgt p).primeFactors=(pF P).filter (p < ·):=
     PP fun _ hq =>
      pM (mF.mp hq).1
    have c:=S32
     (B.squarefree_of_dvd (S50 B p))
     (d.2.2.1.mono_dvd (S50 B p))
     (fun q hq=>(G q (mF.mp (I ▸ hq)).1).1) (ms+2*j)
    have r:(∑q∈(Qgt p).primeFactors,g q)<=Xj:=by
     rw[I]
     exact(FS
      (fun q hq=>mF.mpr ⟨(mF.mp hq).1,
       hm.trans (cL.mpr (mF.mp hq).2.le)⟩)
      fun q hq _=>(G q (mF.mp hq).1).1).trans
      ((S37 d F W T).trans
       Q)
    exact(FS
     (fun a ha=>mF.mpr ⟨(mF.mp ha).1,
      (mF.mp ha).2.2⟩)
     fun a ha _=>S51 B d
      ((ND (mF.mp ha).1).trans
       (S50 B p))).trans (c.trans (dR
     (pL (sN fun q hq =>
      (G q (mF.mp (I ▸ hq)).1).1) r _) (by positivity)))
   have t:=(S38 d F W T).trans
    (mL (sub_le_sub_right m 1) L)
   exact i.trans ((mR t
    (DN (pN M _) (by positivity))).trans_eq (by ring))
lemma aSL(upper:BB){P:N}
  (A:Sf P){g:N->R}{κ K z s D:R}
  (i:S36 P g κ K)(hz:2<=z)
  (F:∀p∈(pF P),(p:R)<z)(hs:9*κ+1<= s)(I:z^s<=D):
  |(∑d∈(dvs P),S14 upper P D (9*κ+1) d*g d) -
   (∏p∈(pF P),(1-g p))| <=
   ex (9*κ-s)*K^10 * ∏p∈(pF P),(1-g p):=by
 rcases i with ⟨hb,O,T,G,n⟩
 have i:S36 P g κ K:= ⟨hb,O,T,G,n⟩
 set β:=9*κ+1
 have y:1<β:=by simp only[β];linarith
 have L:1<z:=by linarith
 have he:0<ln z:=lp L
 have t:0<D:=(Rr (by linarith) s).trans_le I
 rw[S31 A D β T,AB,
  show |(if upper then (1:R) else -1)|=1 by cases upper <;> norm_num,oM]
 let Qgt:N->N:=fun p=>∏q∈(pF P) with p<q,q
 rw[Ab (sN fun p hpP=>mN (mN (G p hpP).1
  (PN fun q hq=>(sub_pos.mpr (G q (mF.mp hq).1).2).le))
  (sN fun a ha=>S51 A i
   ((ND (mF.mp ha).1).trans
    (S50 A p))))]
 let par:N:=if upper then 0 else 1
 have Y:par<=1:=by simp only[par];split_ifs <;> omega
 let k0:N:=if s<(par:R)+(β+1) then 0 else ⌊(s-(β+1)-(par:R))/2⌋₊ + 1
 let ms:N:=2*k0+par
 have W:s<(ms:R)+(β+1):=by
  simp only[ms,k0];split_ifs with hlt <;> push_cast
  · linarith
  · linarith[lO ((s-(β+1)-(par:R))/2)]
 have m:∀k<k0,(2*(k:R)+(par:R))+(β+1)<= s:=fun k hk=>by
  simp only[k0] at hk;split_ifs at hk with hlt
  · omega
  · linarith[(cL.mpr (show k<= ⌊(s-(β+1)-(par:R))/2⌋₊ by omega)).trans
     (fL (DN (by linarith) (by norm_num)))]
 set θ:=(ms:R)+2+9*κ-s
 have o:0<θ:=by simp only[θ,β] at W ⊢;linarith
 have l:θ<=2:=by
  by_cases J:k0=0
  · have hi:(par:R)<=1:=by exact_mod_cast Y
    simp only[θ,ms,J,mul_zero,zA];linarith
  · have r:=m (k0-1) (by omega)
    have hh:(ms:R)=2*((k0-1:N):R)+(par:R)+2:=by
     simp only[ms];rw[cA,cM,Nc,
      cS (pZ J),cO];ring
    simp only[θ,β] at r ⊢;linarith
 have X:∀p∈(pF P),∀a∈(Qgt p).divisors,
   S23 upper D β a p->ms<=(pF a).card:=
  fun p hpP a Q H=>by
   by_contra hlt_ms
   have B:=H.2.2.1
   obtain⟨k,b⟩:∃k,(pF a).card=2*k+par:=by
    cases upper <;> simp only[Bf,↓rI,par] at B ⊢ <;>
     rcases B with ⟨k,hk⟩ <;> exact⟨k,by omega⟩
   have c:=m k (by simp only[ms] at hlt_ms;omega)
   have E:a∣P:=(ND Q).trans (S50 A p)
   have f:=S48 t L y I H 0
    (zL _) fun q hq=>F q (mf.mpr
     ⟨pM hq,(dM hq).trans E,
      A.ne_zero⟩)
   simp only[_root_.pow_zero,oM,mul_zero,tsub_zero] at f
   have hf:(β+1)*ln (p:R)<(β+1)*ln z:=
    ml (Lg (by exact_mod_cast H.2.1.pos) (F p hpP))
     (by linarith)
   have hd:((pF a).card:R)+(β+1)<= s:=by
    rw[b];push_cast;exact c
   nlinarith
 let M:=(pF P).card+1
 have V:∀p∈(pF P),
   (∑a∈(Qgt p).divisors with S23 upper D β a p,g a) <=
    ∑j∈rg M,∑a∈(Qgt p).divisors with
     S23 upper D β a p∧(pF a).card=ms+2*j,g a:=
  fun p hpP=>by
   have u:((Qgt p).divisors.filter fun a=>S23 upper D β a p) ⊆
     (rg M).biUnion fun j=>(Qgt p).divisors.filter fun a =>
      S23 upper D β a p∧(pF a).card=ms+2*j:=by
    intro a ha;rcases mF.mp ha with ⟨Q,H⟩
    have x:=X p hpP a Q H;have B:=H.2.2.1
    obtain⟨j,e⟩:∃j,(pF a).card=ms+2*j:=by
     cases upper <;> simp only[Bf,↓rI,ms,par] at B x ⊢ <;>
      rcases B with ⟨k,hk⟩ <;> exact⟨k-k0,by omega⟩
    have E:a∣P:=(ND Q).trans (S50 A p)
    have hc:(pF a).card<=(pF P).card:=
     Fc fun q hq=>mf.mpr
      ⟨pM hq,(dM hq).trans E,
       A.ne_zero⟩
    exact Fm.mpr ⟨j,MR.mpr (by simp only[M];omega),
     mF.mpr ⟨Q,H,e⟩⟩
   rw[<-fu fun j1 _ j2 _ hne=>disjoint_left.mpr fun a h1 h2=>hne
    (by have e1:=(mF.mp h1).2.2;have e2:=(mF.mp h2).2.2
        omega)]
   exact FS u fun a ha _=>by
    rcases Fm.mp ha with ⟨_,_,v⟩
    exact S51 A i
     ((ND (mF.mp v).1).trans
      (S50 A p))
 have w:(∑p∈(pF P),g p*(∏q∈(pF P) with q<p,(1-g q)) *
   ∑a∈(Qgt p).divisors with S23 upper D β a p,g a) <=
   ∑j∈rg M,∑p∈(pF P),
    g p*(∏q∈(pF P) with q<p,(1-g q)) *
     ∑a∈(Qgt p).divisors with
      S23 upper D β a p∧(pF a).card=ms+2*j,g a:=by
  rw[<-sc];refine sL fun p hpP=>?_
  rw[<-mS];exact mL (V p hpP)
   (mN (G p hpP).1 (PN fun q hq =>
    (sub_pos.mpr (G q (mF.mp hq).1).2).le))
 set VP:=∏q∈(pF P),(1-g q)
 have U:0<=VP:=PN fun q hq=>(sub_pos.mpr (G q hq).2).le
 refine w.trans ((sL fun j _ =>
  S52 upper A i hz F I ms j o l).trans ?_)
 rw[<-mS]
 have S:=S47 O o.le l ms M
 rw[show θ-(ms:R)-2=9*κ-s by simp only[θ];ring] at S
 exact(mL S U).trans_eq (by ring)
lemma S53{P:N}(E:Sf P){g:N->R}
  {κ K z s D:R}(i:S36 P g κ K)(hz:2<=z)
  (A:∀p∈(pF P),(p:R)<z)(hs:9*κ+1<= s)(B:z^s<=D):
  ∑d∈(dvs P),S14 true P D (9*κ+1) d*g d <=
   (1+ex (9*κ-s)*K^10) * ∏p∈(pF P),(1-g p):=by
 linarith[(al.mp
  (aSL true E i hz A hs B)).2]
lemma S54{P:N}(E:Sf P){g:N->R}
  {κ K z s D:R}(i:S36 P g κ K)(hz:2<=z)
  (A:∀p∈(pF P),(p:R)<z)(hs:9*κ+1<= s)(B:z^s<=D):
  (1-ex (9*κ-s)*K^10)*(∏p∈(pF P),(1-g p)) <=
   ∑d∈(dvs P),S14 false P D (9*κ+1) d*g d:=by
 linarith[(al.mp
  (aSL false E i hz A hs B)).1]
end Nat
namespace Finset
lemma S55{I:Fs N}{P:N}(p:P≠0)
  (a g w:N->R)(X:R):
  ∑n∈I,a n*(∑d∈(Ng n P).divisors,w d) =
   X*(∑d∈(dvs P),w d*g d) +
    ∑d∈(dvs P),w d*((∑n∈I with d∣n,a n)-g d*X):=by
 have e:∑n∈I,a n*(∑d∈(Ng n P).divisors,w d) =
   ∑d∈(dvs P),w d * ∑n∈I with d∣n,a n:=by
  have f:∀n∈I,a n*(∑d∈(Ng n P).divisors,w d) =
    ∑d∈(dvs P),if d∣n then a n*w d else 0:=fun n _=>by
   rw[mS,<-sF,
    <-Ndi p (ng n P)]
   exact sC (by ext d;simp +contextual [dGI]) fun _ _=>rfl
  rw[sC rfl f,sc]
  exact sC rfl fun d _=>by
   rw[mS,sF]
   exact sC rfl fun n _=>by split_ifs <;> ring
 rw[e,mS,<-fs]
 exact sC rfl fun d _=>by ring
lemma bSI{P:N}(A:Sf P){a g:N->R}{NN:N}
  (ha:∀n∈Ik 1 NN,0<=a n){X κ K z s D:R}(x:0<=X)
  (i:N.S36 P g κ K)(hz:2<=z)
  (E:∀p∈(pF P),(p:R)<z)(hs:9*κ+1<= s)(B:z^s=D):
  X*(1-ex (9*κ-s)*K^10)*(∏p∈(pF P),(1-g p)) -
   ∑d∈(dvs P).filter (fun d:N=>(d:R)<=D),
    |(∑n∈Ik 1 NN with d∣n,a n)-g d*X| <=
   (Ik 1 NN).siftedSum a (Ng · P):=by
 have M:0<κ:=i.1
 have H:1<D:=B ▸ oR (by linarith) (by linarith)
 have G:∀p∈(pF P),(p:R)<D:=fun p hp=>(E p hp).trans_le (by
  rw[<-B];conv_lhs => rw[<-rO z]
  exact reL (by linarith) (by linarith))
 let w:=N.S14 false P D (9*κ+1)
 have F:∑n∈Ik 1 NN,a n * ∑d∈(Ng n P).divisors,w d <=
   (Ik 1 NN).siftedSum a (Ng · P):=by
  rw[sv2]
  refine sL fun n hn=>mL ?_ (ha n hn)
  simpa[NC] using N.sDL A D (9*κ+1) n
 rw[S55 A.ne_zero a g w X,
  N.S22 A.ne_zero H (by linarith) G
   fun d=>(∑n∈Ik 1 NN with d∣n,a n)-g d*X] at F
 have L:=mL
  (N.S54 A i hz E hs B.le) x
 have I:∑d∈(dvs P).filter (fun d:N=>(d:R)<D),
   |(∑n∈Ik 1 NN with d∣n,a n)-g d*X| <=
   ∑d∈(dvs P).filter (fun d:N=>(d:R)<=D),
    |(∑n∈Ik 1 NN with d∣n,a n)-g d*X|:=
  FS
   (fun d hd=>mF.mpr ⟨(mF.mp hd).1,
    (mF.mp hd).2.le⟩) fun _ _ _=>aN _
 have J:-(∑d∈(dvs P).filter (fun d:N=>(d:R)<D),
   |(∑n∈Ik 1 NN with d∣n,a n)-g d*X|) <=
   ∑d∈(dvs P).filter (fun d:N=>(d:R)<D),
    w d*((∑n∈Ik 1 NN with d∣n,a n)-g d*X):=by
  rw[<-sum_neg_distrib];refine sL fun d _=>?_
  have b:=(AB (w d) ((∑n∈Ik 1 NN with d∣n,a n)-g d*X)).le.trans
   (mLL (aN _) (N.S18 _ _ _ _ _))
  linarith[(al.mp b).1]
 linarith
end Finset
end
end
section
open _root_ renaming AddCommMonoid->Ad,AnalyticOnNhd->AN,ArithmeticFunction->Af,
 CommMonoidWithZero->CZ,Complex->C,ContDiff->Cf,Continuous->Ct,ContinuousAt->CAA,ContinuousOn->COO,
 Differentiable->DD,DifferentiableAt->DA,DifferentiableOn->DO,DirichletCharacter->Dc,HasDerivAt->HA,
 IntervalIntegrable->In,IsCoprime->Ie,IsSimplyConnected->IsSC,LSeries->LS,LSeriesHasSum->Lm,
 LSeriesSummable->ls,LSeries_convolution'->LCC,LSeries_eq_mul_integral->LEI,Summable->ss,
 abs_lt->aLL,abs_neg->ag,abs_of_neg->Ag,abs_of_nonpos->As,abs_of_pos->aP,abs_sub_abs_le_abs_sub->aS,
 add_le_add_right->AT,add_sub_cancel_left->ad,analyticAt_const->aC,continuousOn_const->CT,
 continuous_abs->Cs,continuous_const->cC,convex_halfSpace_re_gt->cH,deriv->dd,
 differentiableAt_const->dC,differentiableAt_id->DI,differentiableOn_univ->dU,dist_eq_norm->dN,
 dist_zero_right->dt,div_eq_one_iff_eq->dE,div_le_div₀->dLD,div_le_one->dO,div_le_self->dS,
 div_pos->dP,div_self->ds,dslope->De,dslope_of_ne->dNN,eq_inv_of_mul_eq_one_left->el,
 finsum_eq_sum_of_support_subset->Fi,gaussSum->gS,gaussSum_mulShift_of_isPrimitive->gP,harmonic->Hh,
 harmonic_le_one_add_log->HL,hasDerivAt_id->HI,id_eq->iE,integrableOn_Ioi_rpow_of_lt->il,
 integral_Ioi_rpow_of_lt->IT,integral_inv_of_pos->IP,inv_inv->Iv,inv_mul_cancel_left₀->IL,
 inv_mul_cancel₀->Il,isOpen_compl_singleton->iOS,isOpen_lt->Is,isOpen_univ->iu,
 isUnit_of_subsingleton->IU,ite_eq_right_iff->it,iteratedDeriv->iD,le_add_of_nonneg_of_le->lA,
 le_div_iff₀'->Lf,logDeriv->lD,map_pow->Mw,measurableSet_Ici->ME,measurableSet_Iio->Mo,
 measurableSet_Ioc->me,measurableSet_Ioi->mI,mellin->mn,meromorphicOrderAt->mA,min_le_left->ML,
 min_le_right->mr,mul_div_cancel_left₀->MD,mul_one_div->mv,mul_one_div_cancel->MO,mul_sub->mSS,
 neg_div->nv,neg_neg->nn,neg_sub->nb,norm_add_le->NL,norm_div->nD,norm_inv->nI,norm_mul->nm,
 norm_neg->NG,norm_nonneg->nN,norm_pow->nw,norm_prod->nPP,norm_sub_le->NO,norm_sub_norm_le->nSL,
 norm_sub_rev->Nv,norm_sum_le->nL,norm_zero->nZ,one_le_div->OD,one_le_two->oT,one_lt_div->od,
 one_lt_two->OT,one_pos->op,riemannZeta->rz,riemannZeta_eq_inv_sub_add->RA,
 riemannZeta_eq_inv_sub_mul->rm,riemannZeta_ne_zero_of_one_le_re->Ri,
 riemannZeta_ne_zero_of_one_lt_re->rR,riemannZeta₀->RZ,riemannZeta₁->rZ,slope_def_field->Sl,
 sub_eq_zero->so,sub_one_lt->SO,sub_sub_cancel_left->sSL,summable_of_ne_finset_zero->sz,
 toArithmeticFunction->AF,tsum_congr->tC,tsum_mul_left->tL,tsum_nonneg->tN,tsum_of_norm_bounded->tB,
 two_ne_zero->TZ,two_pos->tw,zero_le_two->zT,zero_lt_one->zO,zero_lt_two->ZT
open Complex renaming I->Ic,I_sq->Iq,abs_im_le_norm->Cab,abs_re_le_norm->Ca,add_re->aR,
 conj_conj->cj,conj_mul'->Cco,conj_ofReal->Cc,continuous_ofReal->Cl,continuous_re->cR,cpow_add->CA,
 cpow_natCast->cNC,cpow_neg->cg,differentiableOn_dslope->cd,div_ofReal_re->Cd,exp->Ce,exp_add->EA,
 exp_mul_I->EI,exp_ne_zero->EZ,exp_sub->eS,ext->ce,hasSum_re->Ch,im->Im,
 integral_boundary_rect_eq_zero_of_differentiableOn->Ci,inv_re->iR,log->LG,mul_conj->mj,
 mul_conj'->Cm,mul_re->cmu,natCast_log->nCL,ne_zero_of_re_pos->nP,neg_re->Cne,normSq->nq,
 normSq_apply->nA,normSq_eq_norm_sq->nS,normSq_nonneg->nSN,norm_I->ni,norm_conj->nj,
 norm_cpow_eq_rpow_re_of_pos->Cn,norm_deriv_le_of_forall_mem_sphere_norm_le->Cno,
 norm_eq_one_of_pow_eq_one->nO,norm_exp_ofReal_mul_I->CI,norm_intCast->nIC,
 norm_le_abs_re_add_abs_im->CN,norm_natCast->nNC,norm_natCast_cpow_of_pos->cn,norm_real->nR,
 ofReal_cos->Cof,ofReal_cpow->RC,ofReal_div->RD,ofReal_im->ri,ofReal_inv->RI,ofReal_natCast->CR,
 ofReal_neg->Of,ofReal_one->RO,ofReal_pow->OF,ofReal_re->cr,ofReal_sin->cof,ofReal_sub->CS,
 ofReal_sum->RS,ofReal_zero->cz,one_cpow->oC,one_re->OR,re->Cre,reCLM->rC,re_mul_ofReal->rMR,
 re_ofReal_mul->Cr,re_sum->cre,re_tsum->rT,real_smul->rS,slitPlane->sp,star_def->sD,sub_im->sI,
 sub_re->sR,zero_cpow->ZC
open Nat renaming add_sub_cancel_right->AR,card_eq_fintype_card->nca,ceil->Nce,coprime_self->cf,
 dvd_lcm_left->Nd,dvd_lcm_right->DV,eq_zero_or_pos->NE,factorial_pos->fP,isCoprime_iff_coprime->Ni,
 lcm->Nlc,lcm_dvd_mul->Lc,le_div_iff_mul_le->nl,le_floor->lF,mem_divisorsAntidiagonal->NA,
 mul_pos->Nmu,pow_minFac->pf,sum_divisors_prime_pow->SP,two_pos->tP
open Real renaming arctan->Ra,arctan_neg->Ar,coe_toNNReal->Rco,continuous_const_rpow->cw,
 div_rpow->Rd,exp_one_lt_d9->RE,le_log_iff_exp_le->Rle,mul_self_sqrt->Rm,norm_eq_abs->Rn,
 one_le_rpow->Ro,one_rpow->On,one_sub_inv_le_log_of_pos->OP,pi->piR,pi_gt_three->pT,pi_ne_zero->Rp,
 pi_pos->ps,rpow_le_one_of_one_le_of_nonpos->RP,rpow_le_rpow_of_nonpos->Rrp,
 rpow_lt_one_of_one_lt_of_neg->Rg,rpow_neg->RN,rpow_neg_one->rNO,rpow_two->RT,sqrt->rt,
 sqrt_le_sqrt->Rs,sqrt_mul->RM,sqrt_sq->sS,toNNReal->TO,toNNReal_le_toNNReal->NLN,zero_rpow->ZR
open Metric renaming ball->mb,ball_subset_closedBall->Mb,closedBall->cB,closedBall_subset_ball->cb,
 closedBall_subset_closedBall->Mc,closure_ball_subset_closedBall->CB,isOpen_ball->Mi,mem_ball->MB,
 mem_ball_self->Mf,mem_closedBall->Mm,mem_closedBall_self->mm,sphere->Sp,
 sphere_subset_closedBall->sB
open ArithmeticFunction renaming LSeriesHasSum_mul->Ll,LSeriesSummable_vonMangoldt->AL,
 LSeries_vonMangoldt_eq_deriv_riemannZeta_div->Lv,LSeries_zeta_eq_riemannZeta->lz,
 abs_moebius_le_one->Aa,add_apply->ay,coe_mul->Aco,coe_zeta_mul_apply->Ac,log->Al,log_apply->LA,
 moebius->Am,moebius_mul_coe_zeta->MZ,mul_apply->am,natCoe_apply->An,one_apply->OA,pmul_apply->PA,
 pmul_comm->pc,pmul_zeta->Ap,vonMangoldt->vM,vonMangoldt_apply_pow->vP,vonMangoldt_apply_prime->AV,
 vonMangoldt_le_log->av,vonMangoldt_nonneg->Av,zeta->Az,zeta_apply->ZA
open Finset renaming Icc_subset_Icc_right->IR,Ico->FIc,Ioc->Io,Ioc_disjoint_Ioc_of_le->fi,
 Ioc_eq_empty->IE,Ioc_subset_Ioc_right->ir,Ioc_union_Ioc_eq_Ioc->io,analyticAt_fun_prod->fa,
 induction->fin,mem_Ico->mo,mem_coe->mC,mem_sigma->MS,prod_le_prod->PR,sum_eq_single->SE,
 sum_le_card_nsmul->fn,sum_nbij->FN,sum_sigma'->Su,sup_le->fsu
open DirichletCharacter renaming IsPrimitive->Pr,LFunction->LFn,LFunctionTrivChar->LC,
 LFunctionTrivChar_eq_mul_riemannZeta->DZ,LFunctionTrivChar₁->dl,LFunction_apply_one_ne_zero->LZ,
 LFunction_eq_LSeries->LF,LFunction_modOne_eq->DL,LSeriesSummable_twist_vonMangoldt->lm,
 apply_eq_zero_iff->da,card_eq_totient_of_hasEnoughRootsOfUnity->dc,changeLevel->CL,
 changeLevel_eq_cast_of_dvd->cD,changeLevel_one->CH,changeLevel_primitiveCharacter->Dch,
 conductor->Dco,conductor_changeLevel->DC,conductor_one->dco,differentiableAt_LFunction->dAL,
 differentiable_LFunction->Dd,isPrimitive_def->Di,map_zero'->mz,mul->Dm,norm_le_one->Dn,
 primitiveCharacter->prc,primitiveCharacter_one->Dp,sum_char_inv_mul_char_eq->Ds,zetaMul->zM,
 zetaMul_nonneg->Dz
open Set renaming EqOn->EO,Icc->ic,Ici->SIc,Ico->sic,Ioc->si,Ioc_subset_Icc_self->If,
 Ioc_subset_Ioi_self->IF,Ioi->Ii,Ioi_subset_Ioi->ISI,indicator_of_mem->iM,indicator_of_notMem->Si,
 uIcc->uI,uIcc_of_le->SU,uIoc_of_le->uL
open LSeries renaming abscissaOfAbsConv->La,delta->Ld,logMul->LM,norm_term_eq->Ln,term->Lt,
 term_of_ne_zero->tZ
open intervalIntegral renaming integral_add->IA,integral_add_adjacent_intervals->iI,
 integral_comp_add_right->iin,integral_comp_neg->ig,integral_comp_sub_right->Iin,integral_congr->iC,
 integral_const_mul->II,integral_div->iv,integral_eq_sub_of_hasDerivAt->ii,integral_finsetSum->IS,
 integral_mono_on->iMO,integral_nonneg->Ig,integral_of_le->iL,integral_sub->iS,
 norm_integral_le_of_norm_le->ino,norm_integral_le_of_norm_le_const->nC
open ZMod renaming LSeriesSummable_of_one_lt_re->ZL,finEquiv->fE,intCast_eq_intCast_iff->zi,
 inv_mul_of_unit->iU,isPrimitive_stdAddChar->ZI,isUnit_iff_coprime->Zi,stdAddChar->Zs,
 stdAddChar_coe->zs,val_lt->vL,val_natCast_of_lt->Zv
open Filter.Eventually renaming of_forall->EF
open Set.Finite renaming mem_toFinset->MF
open Function renaming HasFiniteSupport->FH,Periodic->FP,comp_apply->FA,mem_support->Fme,onFun->oF
open Chebyshev renaming psi->Cp
open MeasureTheory renaming Ico_ae_eq_Ioc->MIc,IntegrableOn->IntOn,Ioo_ae_eq_Ioc->MIo,
 LocallyIntegrableOn->LO,ae_restrict_mem->Ma,integrable_indicator_iff->iII,
 integral_Ici_eq_integral_Ioi->MIN,integral_congr_ae->ia,integral_const_mul->IM,
 norm_integral_le_of_norm_le->Mn,setIntegral_congr_fun->SF,setIntegral_congr_set->SS,
 setIntegral_indicator->Ms
open MeromorphicOn.AnalyticOnNhd renaming divisor_nonneg->dn
open MeromorphicOn renaming divisor->Md,divisor_apply->dA
open ENNReal renaming ofReal->ER,ofReal_lt_top->er
open Fintype renaming card_ne_zero->FZ
open MulChar renaming IsQuadratic->IQ,map_nonunit->MN,mul_apply->my,one_apply->oA
open Pi renaming mul_apply->Pm
open NNReal renaming coe_le_coe->Co,coe_nonneg->CG
open Int renaming cast_natCast->IC,one_le_abs->oa,toNat_of_nonneg->To
open DifferentiableOn renaming analyticOnNhd->Da
open ContinuousOn renaming aestronglyMeasurable->aM
open Int.ofNat renaming inj->ij
open WithTop renaming coe_untop₀_of_ne_top->Wc
open IsUnit renaming unit_spec->uS
open Summable renaming of_nonneg_of_le->sl
open Function.locallyFinsuppWithin renaming apply_eq_zero_of_notMem->la
open AddChar renaming mulShift_apply->AA
open Units renaming val_one->vO,val_pow_eq_pow_val->Uv
open Filter.EventuallyEq renaming rfl->Er
open SimplyConnectedSpace renaming ofContractible->OC
open Real.HolderConjugate renaming two_two->TT
/-
Portions adapted from Google DeepMind PaperLib,
dededb26c6db71b8847698487a26eecb6cfa095f,
and TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0.
Copyright (c) 2026 The PaperLib contributors.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Includes IsPrimitive.inv adapted from Mathlib NumberTheory/DirichletCharacter/Basic.
Copyright (c) 2023 Ashvni Narayanan. All rights reserved.
Authors: Ashvni Narayanan, Moritz Firsching, Michael Stoll.
Apache License, Version 2.0. See https://www.apache.org/licenses/LICENSE-2.0.
Includes adaptations from the Lean 4.33.1 port of these modules.
Changes include flattening modules, removing module-system annotations,
adapting theorem names and removing unrelated declarations.
-/
open Finset Real
section
namespace AddChar
variable {RR R':Type*} [Cg RR] [Nontrivial RR] [CommMonoid R']
end AddChar
end
section
namespace ZMod
open Fin.CommRing in
@[simp]
lemma bv1{n:N} [NZ n](j:FF n):
  (fE n) j=((j:N):Zm n):=by
 rw[<-map_natCast (fE n),FF.cast_val_eq_self]
@[simp]
lemma bv2{n:N} [NZ n](z:Zm n):
  (((fE n).symm z:FF n):N)=z.val:=by
 rw[<-Zv ((fE n).symm z).isLt,<-bv1,
  RingEquiv.apply_symm_apply]
end ZMod
end
section
open Finset
open scoped Function
namespace ZMod
variable {m n:N}
lemma bv3{M:Type*} [Ad M] [NZ n](f:N->M):
  ∑x:Zm n,f x.val = ∑i∈rg n,f i:=by
 rw[sum_range,<-(fE n).symm.toEquiv.sum_comp]
 simp
end ZMod
end
section
namespace ZMod
variable {v NN:N} [NZ v] [NZ NN]{E:Type*} [AddCommGroup E] [Module C E]
end ZMod
end
section
open AddChar
namespace DirichletCharacter
lemma IsPrimitive.inv{RR:Type*} [CZ RR]{n:N}
  {χ:Dc RR n}(A:(Pr χ)):χ⁻¹.IsPrimitive:=by
 rw[Di,conductor_inv]
 exact A
lemma bv4
  {RR:Type*} [Cg RR] [IsDomain RR]{n:N} [NZ n]
  {χ:Dc RR n}(A:Pr χ)
  {e:AddChar (Zm n) RR}(E:e.IsPrimitive):
  gS χ e*gS χ⁻¹ e⁻¹=fc (Zm n):=by
 classical
 simp only[gS]
 rw[mS]
 calc
  ∑b,gS χ e*(χ⁻¹ b*e⁻¹ b) =
    ∑b,gS χ (e.mulShift b)*e⁻¹ b:=by
   apply sC rfl
   intro b _
   rw[gP e A b]
   ring
  _ = ∑b,∑a,χ a*e (b*a)*e (-b):=by
   apply sC rfl
   intro b _
   simp only[gS,AA,AddChar.inv_apply,sM]
  _ = ∑a,χ a * ∑b,e (b*(a-1)):=by
   rw[sc]
   apply sC rfl
   intro a _
   rw[mS]
   apply sC rfl
   intro b _
   rw[ma,<-e.map_add_eq_mul]
   congr 2
   ring
  _=fc (Zm n):=by
   simp_rw [AddChar.sum_mulShift _ E]
   rw[SE 1]
   · simp
   · intro b _ hb
     simp[so,hb]
   · simp
lemma IsPrimitive.bv5{n:N} [NZ n]
  {χ:Dc C n}(A:(Pr χ))
  {e:AddChar (Zm n) C}(E:e.IsPrimitive):‖gS χ e‖=rt n:=by
 have g:=bv4 A E
 rw[<-star_gaussSum_eq,<-starRingEnd_apply,Cm,Zc] at g
 rw[<-sS (nN (gS χ e))]
 exact cG rt (by exact_mod_cast g)
variable {L:Type*} [Field L] [CharZero L]{NN:N} [NZ NN]
end DirichletCharacter
end
section
lemma bv6{m:N} [NZ m]
  (ψ:Dc C m){y:Zm m}(hy:IsUnit y):
  ‖ψ y‖=1:=by
 have p:(ψ y)^fc (Zm m)ˣ=1:=by
  rw[<-Mw,<-hy.unit_spec,<-Uv,pow_card_eq_one,vO,
   map_one]
 exact nO p FZ
lemma bv7{m:N} [NZ m]
  (ψ:Dc C m)(y:Zm m):
  ‖ψ y‖<=1:=by
 by_cases hy:IsUnit y
 · exact(bv6 ψ hy).le
 · rw[MN ψ hy,nZ]
   exact zo
lemma bv8{m:N} [NZ m]
  (ψ:Dc C m){y:Zm m}(hy:IsUnit y):
  star (ψ y)=ψ y⁻¹:=by
 have H:‖ψ y‖=1:=bv6 ψ hy
 have n:ψ y≠0:=by
  intro h0
  rw[h0,nZ] at H
  norm_num at H
 apply mRC n
 have A:star (ψ y)*ψ y=1:=by
  rw[sD,Cco,H]
  norm_num
 have B:ψ y⁻¹*ψ y=1:=by
  rw[<-map_mul,iU y hy,map_one]
 exact A.trans B.symm
namespace Chebyshev
def psiT {q:N}(χ:Dc C q)(x:R):C:=
 ∑n∈Io 0 ⌊x⌋₊,(vM n:C)*χ n
lemma bv9{q:N}(χ:Dc C q)(x:R):
  psiT χ x = ∑n∈Io 0 ⌊x⌋₊,(vM n:C)*χ n:=by
 rfl
@[simp]
lemma B10(x:R):
  psiT (1:Dc C 1) x=(Cp x:C):=by
 rw[bv9,Cp,RS]
 refine sC rfl fun n _=>?_
 have u:IsUnit (n:Zm 1):=IU _
 rw[oA u,mO]
def psiMod (q:N)(a:Zm q)(x:R):R:=
 ∑n∈Io 0 ⌊x⌋₊ with ((n:N):Zm q)=a,vM n
lemma psiMod_def(q:N)(a:Zm q)(x:R):
  psiMod q a x =
   ∑n∈Io 0 ⌊x⌋₊ with ((n:N):Zm q)=a,vM n:=by
 rfl
lemma B11{q:N} [NZ q]{a:Zm q}
  (ha:IsUnit a)(x:R):
  (psiMod q a x:C) =
   ((φ q):C)⁻¹ * ∑χ:Dc C q,star (χ a)*psiT χ x:=by
 have H:((φ q):C)≠0:=
  N.cast_ne_zero.mpr (TP.mpr (np q)).ne'
 have s :
   ∑χ:Dc C q,star (χ a)*psiT χ x =
    ((φ q):C)*(psiMod q a x:C):=by
  simp_rw [bv9,mS]
  rw[sc]
  have B (n:N):
    ∑χ:Dc C q,
      star (χ a)*((vM n:C)*χ n) =
     if ((n:N):Zm q)=a then ((φ q):C)*(vM n:C)
     else 0:=by
   calc
    ∑χ:Dc C q,
      star (χ a)*((vM n:C)*χ n)
     = (vM n:C) *
       ∑χ:Dc C q,χ a⁻¹*χ (n:Zm q):=by
      rw[mS]
      refine sC rfl fun χ _=>?_
      rw[bv8 χ ha]
      ring
    _=(vM n:C) *
       (if a=(n:Zm q) then ((φ q):C) else 0):=by
      rw[Ds C ha (n:Zm q)]
    _=if ((n:N):Zm q)=a then ((φ q):C)*(vM n:C)
      else 0:=by
      by_cases A:((n:N):Zm q)=a
      · simp[A,mc]
      · have D:a≠(n:Zm q):=Ss A
        simp[A,D]
  simp_rw [B]
  rw[<-sF,<-mS,psiMod_def,RS]
 rw[s,IL H]
lemma B12{q:N}(hq:2<=q):
  ((pF q).card:R)<=2*ln q:=by
 have P:2^(pF q).card<=q:=
  calc
   2^(pF q).card = ∏_p∈(pF q),2:=by simp
   _<=∏p∈(pF q),p:=
    prod_le_prod' fun p hp=>(pM hp).two_le
   _<=q:=LD (by omega) (PD q)
 have B:((pF q).card:R)*ln 2<=ln q:=by
  have H:((2:R)^(pF q).card)<=(q:R):=by exact_mod_cast P
  simpa[lP] using lL (by positivity) H
 have l:(1:R)/2<=ln 2:=by
  have h:=rl (by norm_num:(0:R)<2⁻¹)
  rw[lv] at h
  linarith
 have A:(0:R)<=(pF q).card:=cN _
 nlinarith
lemma B13{q:N}(hq:2<=q){x:R}(hx:2<=x):
  ∑n∈Io 0 ⌊x⌋₊ with ¬ (NC n) q,vM n <=
   2*ln q*ln x:=by
 let S:=filter (fun n=>¬ (NC n) q∧IsPrimePow n) (Io 0 ⌊x⌋₊)
 have s :
   (∑n∈Io 0 ⌊x⌋₊ with ¬ (NC n) q,vM n) =
    ∑n∈S,vM n:=by
  symm
  refine st (fun n hn=>?_) (fun n hn hnot=>?_)
  · simp only[S,mF] at hn ⊢
    exact⟨hn.1,hn.2.1⟩
  · simp only[S,mF] at hn hnot
    have G:¬ IsPrimePow n:=fun P=>hnot ⟨hn.1,hn.2,P⟩
    exact Af.vonMangoldt_eq_zero_iff.mpr G
 let B:N->Fs N:=fun p=>(Ik 1 (Nl p ⌊x⌋₊)).image (p ^ ·)
 have D:S ⊆ (pF q).biUnion B:=by
  intro n hn
  simp only[S,mF,moI] at hn
  obtain⟨⟨_,l⟩,c,P⟩:=hn
  obtain⟨p,k,hp,T,rfl⟩:=(isPrimePow_nat_iff n).mp P
  have Y:p∣q:=by
   by_contra O
   exact c ((hp.coprime_iff_not_dvd.mpr O).pow_left k)
  refine Fm.mpr ⟨p,mf.mpr ⟨hp,Y,by omega⟩,?_⟩
  refine mi.mpr ⟨k,mcI.mpr ⟨T,?_⟩,rfl⟩
  exact N.le_log_of_pow_le hp.one_lt l
 have L:((pF q):ST N).PairwiseDisjoint B:=by
  intro p1 hp₁ p2 hp₂ hpne
  refine disjoint_left.mpr fun m hm₁ hm₂=>hpne ?_
  obtain⟨k1,W,rfl⟩:=mi.mp hm₁
  obtain⟨k2,X,V⟩:=mi.mp hm₂
  have K:k1≠0:=by
   have:=(mcI.mp W).1
   omega
  have e:k2≠0:=by
   have:=(mcI.mp X).1
   omega
  have M:(p1^k1).minFac=p1:=by
   rw[pf K,(pM hp₁).minFac_eq]
  have i:(p2^k2).minFac=p2:=by
   rw[pf e,(pM hp₂).minFac_eq]
  calc
   p1=(p1^k1).minFac:=M.symm
   _=(p2^k2).minFac:=by rw[V]
   _=p2:=i
 have E:⌊x⌋₊ ≠ 0:=
  (N.floor_pos.mpr (by linarith:1<=x)).ne'
 have Q:0<=x:=by linarith
 have F:0<=ln x:=lN (by linarith)
 calc
  (∑n∈Io 0 ⌊x⌋₊ with ¬ (NC n) q,vM n)
   = ∑n∈S,vM n:=s
  _<=∑n∈(pF q).biUnion B,vM n:=
   FS D fun _ _ _=>Av
  _ = ∑p∈(pF q),∑n∈B p,vM n:=
   fu L
  _<=∑_p∈(pF q),ln x:=by
   refine sL fun p hp=>?_
   have H:p.Prime:=pM hp
   rw[se (N.pow_right_injective H.two_le).injOn]
   have A :
     ∑k∈Ik 1 (Nl p ⌊x⌋₊),vM (p^k) =
      (Nl p ⌊x⌋₊:R)*ln p:=by
    calc
     ∑k∈Ik 1 (Nl p ⌊x⌋₊),vM (p^k)
      = ∑_k∈Ik 1 (Nl p ⌊x⌋₊),ln p:=by
       refine sC rfl fun k hk=>?_
       have I:k≠0:=by
        have:=(mcI.mp hk).1
        omega
       rw[vP I,
        AV H]
     _=(Nl p ⌊x⌋₊:R)*ln p:=by simp
   rw[A,<-lP]
   have J:((p:R)^Nl p ⌊x⌋₊)<=x:=by
    calc
     ((p:R)^Nl p ⌊x⌋₊)=((p^Nl p ⌊x⌋₊:N):R):=by norm_cast
     _<=(⌊x⌋₊:R):=by exact_mod_cast pS p E
     _<=x:=fL Q
   have U:(0:R)<(p:R)^Nl p ⌊x⌋₊:=
    pP (cP.mpr H.pos) _
   exact lL U J
  _=((pF q).card:R)*ln x:=by simp
  _<=2*ln q*ln x:=
   mR (B12 hq) F
lemma B14{q:N} [NZ q]
  (χ:Dc C q){x:R}(hx:2<=x):
  ‖psiT χ x-psiT (prc χ) x‖<=2*ln q*ln x:=by
 by_cases hq:q=1
 · subst hq
   have A:psiT χ x-psiT (prc χ) x=0:=by
    rw[bv9,bv9,<-SD]
    refine sZ fun n _=>?_
    have c:χ n=(prc χ) n:=by
     simpa using
      (χ.primitiveCharacter_apply_of_isCoprime (a:=(n:Z)) isCoprime_one_right).symm
    rw[c,su]
   rw[A,nZ,cO,log_one]
   norm_num
 · have Q:2<=q:=by
    have D:q≠0:=Nn q
    omega
   have:NZ χ.conductor:= ⟨χ.conductor_ne_zero⟩
   rw[bv9,bv9,<-SD]
   calc
    ‖∑n∈Io 0 ⌊x⌋₊,
      ((vM n:C)*χ n -
       (vM n:C)*(prc χ) n)‖
     <=∑n∈Io 0 ⌊x⌋₊,
        ‖(vM n:C)*(χ n-(prc χ) n)‖:=by
       simpa[mSS] using
        nL (Io 0 ⌊x⌋₊) fun n =>
         (vM n:C)*(χ n-(prc χ) n)
    _<=∑n∈Io 0 ⌊x⌋₊,
       if ¬ (NC n) q then vM n else 0:=by
      refine sL fun n _=>?_
      by_cases o:(NC n) q
      · have O:Ie (n:Z) (q:Z):=Ni.mpr o
        have c:(prc χ) n=χ n:=by
         simpa using χ.primitiveCharacter_apply_of_isCoprime O
        simp[o,c]
      · have H:¬ Ie (n:Z) (q:Z):=by
         rwa [Ni]
        have B:χ n=0:=by
         simpa using(da χ (n:Z)).mpr H
        simp only[o,not_false_eq_true,↓rI,B,zero_sub,nm,NG,
         nR,rn Av]
        exact MLR Av
         (bv7 (prc χ) n)
    _ = ∑n∈Io 0 ⌊x⌋₊ with ¬ (NC n) q,vM n:=by
      rw[<-sF]
    _<=2*ln q*ln x:=B13 Q hx
end Chebyshev
namespace DirichletCharacter
lemma B15{M:N}(m:1<=M):
  ∑a∈Ik 1 M,(a:R)⁻¹<=1+ln M:=by
 induction M with
 | zero => omega
 | succ k ih =>
  rcases eN k 0 with rfl | hk
  · simp
  · have K:1<=k:=by omega
    rw[sT (by omega)]
    have B:((k+1:N):R)⁻¹<=ln ((k+1:N):R)-ln (k:R):=by
     have H:(0:R)<k:=cP.mpr (by omega)
     have A:(0:R)<(k+1:N):=cP.mpr (by omega)
     have l:=rl (dP H A)
     rw[ld H.ne' A.ne'] at l
     have s:(k:R)/((k+1:N):R)-1 = -(((k+1:N):R)⁻¹):=by
      push_cast
      field_simp
      ring
     linarith
    linarith[ih K]
lemma B16(α:R):
  ‖Ce (((2*α:R):C)*Ic)-1‖=2*|sin α|:=by
 have H :
   Ce (((2*α:R):C)*Ic)-1 =
    Ce ((α:C)*Ic)*(2*(sin α:C)*Ic):=by
  have A :
    Ce ((α:C)*Ic)-Ce ((-(α:C))*Ic) =
     2*(sin α:C)*Ic:=by
   have B:Ce ((α:C)*Ic) =
     (cos α:C)+(sin α:C)*Ic:=by
    simpa[Cof,cof] using EI (α:C)
   have D:Ce ((-(α:C))*Ic) =
     (cos α:C)-(sin α:C)*Ic:=by
    have:=EI (-(α:C))
    rw[C.cos_neg,C.sin_neg] at this
    simpa[Cof,cof,sub_eq_add_neg,neg_mul] using this
   rw[B,D]
   ring
  calc
   Ce (((2*α:R):C)*Ic)-1
    = Ce ((α:C)*Ic+(α:C)*Ic) -
      Ce ((α:C)*Ic+(-(α:C))*Ic):=by
     congr 1
     · congr 1
       push_cast
       ring
     · have hz:(α:C)*Ic + -(α:C)*Ic=0:=by ring
       rw[hz,C.exp_zero]
   _=Ce ((α:C)*Ic) *
      (Ce ((α:C)*Ic)-Ce ((-(α:C))*Ic)):=by
     rw[EA,EA,mSS]
   _=Ce ((α:C)*Ic)*(2*(sin α:C)*Ic):=by
     rw[A]
 rw[H,nm,CI,oM,nm,nm,
  C.norm_ofNat,nR,Rn,ni,mO]
lemma B17(d:N) [NZ d](x:Zm d):
  ‖Zs x‖=1:=by
 rw[Zm.stdAddChar_apply]
 exact Circle.norm_coe _
lemma B18{d:N} [NZ d]{a:N}
  (M:1<=a)(O:a<=d-1)(A B:Z):
  ‖∑n∈Io A B,Zs ((n:Zm d)*(a:Zm d))‖ <=
   (sin (piR*a/d))⁻¹:=by
 have Q:2<=d:=by
  have P:d≠0:=Nn d
  omega
 have p:0<piR*a/d:=by
  have L:(0:R)<a:=cP.mpr (by omega)
  have H:(0:R)<d:=cP.mpr (by omega)
  positivity
 have l:piR*a/d<piR:=by
  have K:(a:R)<d:=by exact_mod_cast(by omega:a<d)
  have H:(0:R)<d:=cP.mpr (by omega)
  rw[DF H]
  nlinarith[ps]
 have G:0<sin (piR*a/d):=sin_pos_of_pos_of_lt_pi p l
 by_cases b:B<=A
 · rw[Ioc_eq_empty_of_le b,sE,nZ]
   positivity
 · push Not at b
   let NN:N:=(B-A).toNat
   have F :
     ∑n∈Io A B,Zs ((n:Zm d)*(a:Zm d)) =
      Zs (((A+1:Z):Zm d)*(a:Zm d)) *
       ∑k∈rg NN,(Zs (a:Zm d))^k:=by
    rw[mS]
    symm
    refine FN (fun k:N=>A+1+(k:Z)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only[MR,NN] at hk
      simp only[moI]
      omega
    · intro k1 _ k2 _ heq
      dsimp only at heq
      omega
    · intro n hn
      simp only[mC,moI] at hn
      refine⟨(n-(A+1)).toNat,?_,?_⟩
      · simp only[mC,MR,NN]
        omega
      · dsimp only
        omega
    · intro k _
      have J :
        (((A+1+(k:Z):Z):Zm d)*(a:Zm d)) =
         ((A+1:Z):Zm d)*(a:Zm d)+k • (a:Zm d):=by
       rw[nM]
       push_cast
       ring
      rw[J,AddChar.map_add_eq_mul,AddChar.map_nsmul_eq_pow]
   have E:Zs (a:Zm d)≠1:=by
    intro h1
    rw[<-(Zs (N:=d)).map_zero_eq_one] at h1
    have I:(a:Zm d)=0:=Zm.injective_stdAddChar h1
    have v:d∣a:=(zn a d).mp I
    have S:d<=a:=LD (by omega) v
    omega
   have D :
     ‖Zs (a:Zm d)-1‖=2*sin (piR*a/d):=by
    have e:Zs (a:Zm d) =
      Ce (((2*(piR*a/d):R):C)*Ic):=by
     rw[<-IC a,zs]
     congr 1
     push_cast
     ring
    rw[e,B16,aP G]
   rw[F,nm,B17,oM,geom_sum_eq E,nD,D]
   have u:‖(Zs (a:Zm d))^NN-1‖<=2:=by
    calc
     ‖(Zs (a:Zm d))^NN-1‖
      <= ‖(Zs (a:Zm d))^NN‖+‖(1:C)‖:=NO _ _
     _=2:=by
      rw[nw,B17,one_pow,norm_one]
      norm_num
   calc
    ‖(Zs (a:Zm d))^NN-1‖/(2*sin (piR*a/d))
     <=2/(2*sin (piR*a/d)):=by gcongr
    _=(sin (piR*a/d))⁻¹:=by field_simp
lemma B19{d:N}(hd:2<=d):
  ∑a∈Ik 1 (d-1),(sin (piR*a/d))⁻¹ <=
   d*(1+ln d):=by
 have H:(0:R)<d:=cP.mpr (by omega)
 have F :
   Ik 1 (d-1)=Ik 1 (d/2) ∪ Ik (d/2+1) (d-1):=by
  ext a
  simp only[mcI,MU]
  omega
 have E:Dt (Ik 1 (d/2)) (Ik (d/2+1) (d-1)):=by
  refine disjoint_left.mpr fun a ha₁ ha2=>?_
  simp only[mcI] at ha₁ ha2
  omega
 have J :
   ∑a∈Ik (d/2+1) (d-1),(sin (piR*a/d))⁻¹ <=
    ∑b∈Ik 1 (d/2),(sin (piR*b/d))⁻¹:=by
  have i :
    ∑a∈Ik (d/2+1) (d-1),(sin (piR*a/d))⁻¹ =
     ∑b∈Ik 1 (d-1-d/2),(sin (piR*b/d))⁻¹:=by
   refine FN (fun a=>d-a) ?_ ?_ ?_ ?_
   · intro a ha
     simp only[mcI] at ha ⊢
     omega
   · intro a1 ha₁ a2 ha2 heq
     simp only[mC,mcI] at ha₁ ha2
     dsimp only at heq
     omega
   · intro b hb
     simp only[mC,mcI] at hb
     refine⟨d-b,?_,?_⟩
     · simp only[mC,mcI]
       omega
     · dsimp only
       omega
   · intro a ha
     simp only[mcI] at ha
     have s:piR*((d-a:N):R)/d=piR-piR*a/d:=by
      rw[cS (by omega)]
      field_simp
     rw[s,sin_pi_sub]
  rw[i]
  refine FS (fun b hb=>?_) (fun b hb _=>?_)
  · simp only[mcI] at hb ⊢
    omega
  · simp only[mcI] at hb
    have G:0<piR*b/d:=by
     have:(0:R)<b:=cP.mpr (by omega)
     positivity
    have B:piR*b/d<=piR:=by
     have:(b:R)<=d:=by exact_mod_cast(by omega:b<=d)
     rw[di H]
     nlinarith[ps]
    exact inv_nonneg.mpr (sin_nonneg_of_nonneg_of_le_pi G.le B)
 have K :
   ∑a∈Ik 1 (d/2),(sin (piR*a/d))⁻¹ <=
    ∑a∈Ik 1 (d/2),(d:R)/(2*a):=by
  refine sL fun a ha=>?_
  simp only[mcI] at ha
  have L:(0:R)<a:=cP.mpr (by omega)
  have x:0<=piR*a/d:=by positivity
  have D:piR*a/d<=piR/2:=by
   have P:(2:R)*a<=d:=by exact_mod_cast(by omega:2*a<=d)
   rw[df H tw]
   nlinarith[ps]
  have A:2*(a:R)/d<= sin (piR*a/d):=by
   have h:=mul_le_sin x D
   have n:2/piR*(piR*a/d)=2*(a:R)/d:=by
    field_simp [Rp]
   linarith
  have p:0<2*(a:R)/d:=by positivity
  have I:=iA p A
  rwa [ID] at I
 have M:1<=d/2:=by omega
 have O:ln ((d/2:N):R)<=ln d:=by
  have p:(0:R)<(d/2:N):=cP.mpr M
  have l:((d/2:N):R)<=d:=by exact_mod_cast nd d 2
  exact lL p l
 calc
  ∑a∈Ik 1 (d-1),(sin (piR*a/d))⁻¹
   = (∑a∈Ik 1 (d/2),(sin (piR*a/d))⁻¹) +
     ∑a∈Ik (d/2+1) (d-1),(sin (piR*a/d))⁻¹:=by
    rw[F,sU E]
  _<=2 * ∑a∈Ik 1 (d/2),(sin (piR*a/d))⁻¹:=by linarith
  _<=2 * ∑a∈Ik 1 (d/2),(d:R)/(2*a):=by gcongr
  _=(d:R) * ∑a∈Ik 1 (d/2),(a:R)⁻¹:=by
    rw[mS,mS]
    refine sC rfl fun a _=>?_
    ring
  _<=(d:R)*(1+ln ((d/2:N):R)):=by
    gcongr
    exact B15 M
  _<=(d:R)*(1+ln d):=by gcongr
lemma IsPrimitive.B20{d:N}(hd:2<=d)
  {χ:Dc C d}(D:(Pr χ))(A B:Z):
  ‖∑n∈Io A B,χ n‖<=rt d*(1+ln d):=by
 have:NZ d:= ⟨by omega⟩
 let e:AddChar (Zm d) C:=Zs
 have J:e.IsPrimitive:=ZI d
 have E:‖gS χ⁻¹ e‖=rt d:=D.inv.bv5 J
 have H :
   (∑n∈Io A B,χ n)*gS χ⁻¹ e =
    ∑a∈Ik 1 (d-1),
     χ⁻¹ a * ∑n∈Io A B,e ((n:Zm d)*(a:Zm d)):=by
  have p (n:Z):
    χ n*gS χ⁻¹ e = ∑x:Zm d,χ⁻¹ x*e ((n:Zm d)*x):=by
   have g:=gP e D.inv (n:Zm d)
   rw[Iv] at g
   simpa[gS,AA] using g.symm
  calc
   (∑n∈Io A B,χ n)*gS χ⁻¹ e
    = ∑n∈Io A B,χ n*gS χ⁻¹ e:=sM _ _ _
   _ = ∑n∈Io A B,∑x:Zm d,χ⁻¹ x*e ((n:Zm d)*x):=by
     simp_rw [p]
   _ = ∑x:Zm d,χ⁻¹ x * ∑n∈Io A B,e ((n:Zm d)*x):=by
     rw[sc]
     refine sC rfl fun x _=>(mS _ _ _).symm
   _ = ∑a∈rg d,
      χ⁻¹ a * ∑n∈Io A B,e ((n:Zm d)*(a:Zm d)):=by
     refine FN Zm.val ?_ ?_ ?_ ?_
     · intro x _
       exact MR.mpr (vL x)
     · intro x1 _ x2 _ hval
       exact Zm.val_injective d hval
     · intro a ha
       exact⟨(a:Zm d),mC.mpr (mU _),
        Zv (MR.mp (mC.mp ha))⟩
     · intro x _
       rw[Zn]
   _ = ∑a∈Ik 1 (d-1),
      χ⁻¹ a * ∑n∈Io A B,e ((n:Zm d)*(a:Zm d)):=by
     have F:rg d=insert 0 (Ik 1 (d-1)):=by
      ext a
      simp only[MR,MI,mcI]
      omega
     rw[F,St (by simp)]
     have I:χ⁻¹ (0:Zm d)=0:=mz χ⁻¹ (by omega)
     simp[I]
 have G:0<rt d:=sqrt_pos.mpr (cP.mpr (by omega))
 refine LMR ?_ G
 calc
  ‖∑n∈Io A B,χ n‖*rt d
   = ‖(∑n∈Io A B,χ n)*gS χ⁻¹ e‖:=by
    rw[nm,E]
  _=‖∑a∈Ik 1 (d-1),
     χ⁻¹ a * ∑n∈Io A B,e ((n:Zm d)*(a:Zm d))‖:=by
    rw[H]
  _<=∑a∈Ik 1 (d-1),
     ‖χ⁻¹ a * ∑n∈Io A B,e ((n:Zm d)*(a:Zm d))‖:=
    nL _ _
  _<=∑a∈Ik 1 (d-1),(sin (piR*a/d))⁻¹:=by
    refine sL fun a ha=>?_
    simp only[mcI] at ha
    rw[nm]
    calc
     ‖χ⁻¹ (a:Zm d)‖*‖∑n∈Io A B,e ((n:Zm d)*(a:Zm d))‖
      <=1*(sin (piR*a/d))⁻¹:=by
        gcongr
        · exact bv7 χ⁻¹ a
        · exact B18 ha.1 ha.2 A B
     _=(sin (piR*a/d))⁻¹:=oM _
  _<=(d:R)*(1+ln d):=B19 hd
  _=(rt d*rt d)*(1+ln d):=by
    nth_rw 1 [<-Rm (cN d)]
  _=rt d*(1+ln d)*rt d:=by ring
lemma B21{m:N}(hm:1<= m):
  ln m = ∑k∈Ik 1 (m-1),(ln ((k+1:N):R)-ln k):=by
 induction m with
 | zero => omega
 | succ n ih =>
  rcases eN n 0 with rfl | hn
  · simp
  · obtain⟨r,rfl⟩:=N.exists_eq_add_one_of_ne_zero hn
    simp only[Na] at ih ⊢
    rw[sT (by omega),<-ih (by omega)]
    ring
lemma IsPrimitive.B22{d:N}(hd:2<=d)
  {χ:Dc C d}(G:(Pr χ)){Y:R}(y:1<=Y):
  ‖∑m∈Ik 1 ⌊Y⌋₊,(ln m:C)*χ m‖ <=
   rt d*(1+ln d)*ln Y:=by
 let M:N:= ⌊Y⌋₊
 have A:1<=M:=N.floor_pos.mpr y
 have s :
   ∑m∈Ik 1 M,(ln m:C)*χ m =
    ∑k∈Ik 1 (M-1),
     ((ln ((k+1:N):R)-ln k:R):C) *
      ∑m∈Ik (k+1) M,χ m:=by
  calc
   ∑m∈Ik 1 M,(ln m:C)*χ m
    = ∑m∈Ik 1 M,
      ∑k∈Ik 1 (M-1),
       if k+1<= m then ((ln ((k+1:N):R)-ln k:R):C)*χ m
       else 0:=by
     refine sC rfl fun m hm=>?_
     simp only[mcI] at hm
     rw[B21 hm.1,RS,sM,
      <-sF]
     have f :
       filter (fun k=>k+1<= m) (Ik 1 (M-1)) =
        Ik 1 (m-1):=by
      ext k
      simp only[mF,mcI]
      omega
     rw[f]
   _ = ∑k∈Ik 1 (M-1),
      ((ln ((k+1:N):R)-ln k:R):C) *
       ∑m∈Ik (k+1) M,χ m:=by
     rw[sc]
     refine sC rfl fun k hk=>?_
     simp only[mcI] at hk
     rw[<-sF,<-mS]
     have f :
       filter (fun m=>k+1<= m) (Ik 1 M)=Ik (k+1) M:=by
      ext m
      simp only[mF,mcI]
      omega
     rw[f]
 have H (k:N):
   ‖∑m∈Ik (k+1) M,χ m‖<=rt d*(1+ln d):=by
  have b :
    ∑m∈Ik (k+1) M,χ m = ∑n∈Io (k:Z) (M:Z),χ n:=by
   refine FN (fun m:N=>(m:Z)) ?_ ?_ ?_ ?_
   · intro m hm
     simp only[mcI] at hm
     simp only[moI]
     omega
   · intro m1 _ m2 _ heq
     exact ij heq
   · intro n hn
     simp only[mC,moI] at hn
     refine⟨n.toNat,?_,?_⟩
     · simp only[mC,mcI]
       omega
     · dsimp only
       omega
   · intro m _
     simp
  rw[b]
  exact G.B20 hd k M
 have B:0<=rt d*(1+ln d):=by
  have:0<=ln d:=lN (by exact_mod_cast(by omega:1<=d))
  positivity
 have E:ln M<=ln Y:=
  lL (cP.mpr A) (fL (by linarith))
 calc
  ‖∑m∈Ik 1 M,(ln m:C)*χ m‖
   = ‖∑k∈Ik 1 (M-1),
     ((ln ((k+1:N):R)-ln k:R):C) *
      ∑m∈Ik (k+1) M,χ m‖:=by rw[s]
  _<=∑k∈Ik 1 (M-1),
     ‖((ln ((k+1:N):R)-ln k:R):C) *
      ∑m∈Ik (k+1) M,χ m‖:=nL _ _
  _<=∑k∈Ik 1 (M-1),
     (ln ((k+1:N):R)-ln k)*(rt d*(1+ln d)):=by
    refine sL fun k hk=>?_
    simp only[mcI] at hk
    have D:0<=ln ((k+1:N):R)-ln k:=by
     have F:(0:R)<k:=cP.mpr hk.1
     have K:(k:R)<=(k+1:N):=by exact_mod_cast NS k
     exact sn.mpr (lL F K)
    rw[nm,nR,rn D]
    gcongr
    exact H k
  _=rt d*(1+ln d) *
     ∑k∈Ik 1 (M-1),(ln ((k+1:N):R)-ln k):=by
    rw[<-sM,mc]
  _=rt d*(1+ln d)*ln M:=by
    rw[<-B21 A]
  _<=rt d*(1+ln d)*ln Y:=
    mL E B
end DirichletCharacter
end
section
namespace Real
def dInt (β:R):R:= |β-round β|
lemma B23(β:R)(m:Z):dInt β<= |β-m|:=round_le β m
lemma B24(β:R):∃m:Z,dInt β=|β-m|:= ⟨round β,rfl⟩
@[simp]
lemma B25(β:R):dInt (-β)=dInt β:=by
 have l:∀x:R,dInt (-x)<=dInt x:=fun x=>by
  calc dInt (-x)<= |-x-(-round x:Z)|:=B23 (-x) (-round x)
    _=|-(x-round x)|:=by push_cast;ring_nf
    _=dInt x:=ag _
 exact lAA (l β) (by simpa using l (-β))
@[simp]
lemma B26(β:R)(m:Z):dInt (β+m)=dInt β:=by
 simp[dInt,round_add_intCast,add_sub_add_right_eq_sub]
lemma B27(β:R):dInt (β+1)=dInt β:=by
 simpa using B26 β 1
lemma B28(α β:R):dInt (α-β)=dInt (β-α):=by
 rw[<-B25,nb]
lemma B29(α β:R):dInt (α+β)<=dInt α+dInt β:=by
 calc dInt (α+β)
    <= |α+β-((round α+round β:Z):R)|:=B23 (α+β) _
   _=|(α-round α)+(β-round β)|:=by push_cast;ring_nf
   _<= |α-round α|+|β-round β|:=abs_add_le _ _
   _=dInt α+dInt β:=rfl
lemma B30(α β γ:R):dInt (α-γ)<=dInt (α-β)+dInt (β-γ):=by
 rw[show α-γ=(α-β)+(β-γ) by ring]
 exact B29 (α-β) (β-γ)
lemma B31:Ct dInt:=by
 refine LipschitzWith.continuous (K:=1) (LipschitzWith.of_dist_le_mul fun α β=>?_)
 simp only[NNReal.coe_one,oM,dist_eq]
 refine abs_sub_le_iff.mpr ⟨?_,?_⟩
 · have A:dInt α<=dInt (α-β)+dInt β:=by simpa using B29 (α-β) β
   have B:dInt (α-β)<= |α-β|:=by simpa using B23 (α-β) 0
   linarith
 · have A:dInt β<=dInt (β-α)+dInt α:=by simpa using B29 (β-α) α
   have B:dInt (β-α)<= |α-β|:=by
    rw[abs_sub_comm]
    simpa using B23 (β-α) 0
   linarith
end Real
namespace CircleMethod
def eStd (α:R):C:=
 Ce (2*piR*Ic*α)
lemma stdExp_def(α:R):eStd α=Ce (2*piR*Ic*α):=by rfl
@[simp] lemma B32:eStd 0=1:=by simp[eStd]
lemma stdExp_add(α β:R):eStd (α+β)=eStd α*eStd β:=by
 rw[stdExp_def,stdExp_def,stdExp_def,<-EA];push_cast;ring_nf
lemma B33(α:R):star (eStd α)=eStd (-α):=by
 rw[stdExp_def,stdExp_def,sD,<-C.exp_conj]
 simp only[map_mul,map_ofNat,Cc,C.conj_I,Of]
 ring_nf
@[simp]
lemma B34(α:R):‖eStd α‖=1:=by
 rw[stdExp_def,show(2*piR*Ic*α:C) =
  ((2*piR*α:R):C)*Ic by push_cast;ring]
 exact CI _
@[simp]
lemma B35(m:Z):eStd m=1:=by
 rw[stdExp_def,show(2*piR*Ic*(m:R):C) =
  m*(2*piR*Ic) by push_cast;ring]
 exact C.exp_int_mul_two_pi_mul_I m
@[simp]
lemma B36(α:R)(m:Z):eStd (α+m)=eStd α:=by
 rw[stdExp_add,B35,mO]
lemma B37(α:R):
  HA eStd (2*piR*Ic*eStd α) α:=by
 have l:HA (fun t:R=>2*(piR:C)*Ic*t)
   (2*piR*Ic*1) α:=
  (C.ofRealCLM.hasDerivAt (x:= α)).const_mul (2*(piR:C)*Ic)
 have c:=l.cexp
 rw[mO,mc (Ce _) _] at c
 exact c
lemma B38{q:N} [NZ q](m:Z):
  eStd ((m:R)/q)=Zs (m:Zm q):=by
 rw[zs,stdExp_def];push_cast;ring_nf
def trigPoly (c:Z->C)(M:Z)(NN:N)(α:R):C:=
 ∑n∈Io M (M+NN),c n*eStd (n*α)
lemma B39(c:Z->C)(M:Z)(NN:N)(α:R):
  trigPoly c M NN α = ∑n∈Io M (M+NN),c n*eStd (n*α):=by rfl
lemma B40(c:Z->C)(M:Z)(NN:N):
  FP (trigPoly c M NN) 1:=by
 intro α
 simp only[B39]
 refine sC rfl fun n _=>?_
 rw[show(n:R)*(α+1)=n*α+(n:R) by ring,B36]
end CircleMethod
end
section
namespace CircleMethod
lemma B41{q q' a a':N}
  (hq:1<=q)(J:1<=q')(ha:1<=a)(I:a<=q)
  (G:1<=a')(B:a'<=q')
  (o:NC a q)(c:NC a' q')
  (e:(q,a)≠(q',a')):
  1/((q:R)*q')<=dInt ((a:R)/q-(a':R)/q'):=by
 have A:(0:R)<q:=cP.mpr hq
 have p:(0:R)<q':=cP.mpr J
 have Q:(0:R)<(q:R)*q':=mP A p
 obtain⟨m,hm⟩:=B24 ((a:R)/q-(a':R)/q')
 rw[hm]
 set NN:Z:=(a:Z)*q'-(a':Z)*q-m*q*q'
 have f:(a:R)/q-(a':R)/q'-m=(NN:R)/((q:R)*q'):=by
  have O:(q:R)≠0:=A.ne'
  have K:(q':R)≠0:=p.ne'
  dsimp[NN]
  field_simp
  push_cast
  ring
 rw[f,abs_div,aP Q]
 refine dR ?_ Q.le
 have n:NN≠0:=by
  intro hN0
  have P:(a:Z)*q'-(a':Z)*q=m*q*q':=by dsimp[NN] at hN0;linarith
  have F:q∣q':=by
   have d:(q:Z)∣((a*q':N):Z):= ⟨(a':Z)+m*q',by push_cast;linarith⟩
   exact o.symm.dvd_of_dvd_mul_left (Z.ofNat_dvd.mp d)
  have D:q'∣q:=by
   have d:(q':Z)∣((a'*q:N):Z):= ⟨(a:Z)-m*q,by push_cast;linarith⟩
   exact c.symm.dvd_of_dvd_mul_left (Z.ofNat_dvd.mp d)
  obtain rfl:q=q':=N.dvd_antisymm F D
  have E:(q:Z)≠0:=by exact_mod_cast A.ne'
  have H:(a:Z)-a'=m*q:=mRC E (by linarith)
  have L:|(a:Z)-a'|<q:=by
   rw[aLL]
   exact⟨by linarith[show(1:Z)<=a by exact_mod_cast ha,
     show(a':Z)<=q by exact_mod_cast B],
    by linarith[show(a:Z)<=q by exact_mod_cast I,
      show(1:Z)<=a' by exact_mod_cast G]⟩
  have M:m=0:=by
   by_contra hm_ne
   have S:(1:Z)<= |m|:=oa hm_ne
   have g:(q:Z)<= |(a:Z)-a'|:=by
    rw[H,AB,Ab (Z.natCast_nonneg q)]
    nlinarith
   linarith
  rw[M,zero_mul] at H
  exact e (Pe rfl (ij (so.mp H)))
 exact_mod_cast oa n
end CircleMethod
end
section
open scoped Finset
namespace LargeSieve
def B42{ι:Type*}(δ:R)(α:ι->R):Prop:=
 Pairwise fun i j=>δ<=dInt (α i-α j)
@[simp]
lemma B43{ι:Type*}{δ:R}{α:ι->R}:
  B42 δ α↔∀⦃i j:ι⦄,i≠j->δ<=dInt (α i-α j):=by rfl
lemma B44{f g:R->R}
  (H:Ct f)(A:Ct g)
  (B:∀t,0<=f t)(G:∀t,0<=g t):
  ∫t in (0:R)..1,f t*g t <=
   (∫t in (0:R)..1,f t^2)^(1/2:R) *
    (∫t in (0:R)..1,g t^2)^(1/2:R):=by
 have hm:∀{h:R->R},Ct h ->
   MeasureTheory.MemLp h (ER 2) (MeasureTheory.volume.restrict (si 0 1)):=by
  intro h hh
  obtain⟨CC,c⟩:=
   isCompact_Icc.exists_bound_of_continuousOn (s:=ic (0:R) 1) hh.continuousOn
  refine MeasureTheory.memLp_of_bounded (a:= -CC) (b:=CC) ?_ hh.aestronglyMeasurable _
  exact(Ma me).mono fun x hx =>
   al.mp (by simpa using c x (If hx))
 simp only[iL zo,<-RT]
 exact MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg TT
  (EF B) (EF G)
  (hm H) (hm A)
lemma B45{F:R->C}(f:Cf R 1 F)
  {δ:R}(B:0<δ)(x:R):
  ‖F x‖^2 <=
   δ⁻¹*(∫t in (x-δ/2)..(x+δ/2),‖F t‖^2) +
    ∫t in (x-δ/2)..(x+δ/2),‖F t‖*‖dd F t‖:=by
 set h:R:= δ/2
 have I:0<h:=half_pos B
 set g:R->R:=fun t=>‖F t‖^2
 have G:Cf R 1 g:=Cf.norm_sq C f
 have A:Ct g:=G.continuous
 have c:Ct (dd g):=G.continuous_deriv lr
 have E:∀t:R,HA g (dd g t) t:=
  fun t=>(G.differentiable oZ t).hasDerivAt
 have L:∀t:R,|dd g t|<=2*(‖F t‖*‖dd F t‖):=fun t=>by
  rw[(HA.norm_sq ((f.differentiable oZ t).hasDerivAt)).deriv,
   AB,aP (tw:(0:R)<2)]
  exact mL (abs_real_inner_le_norm (F t) (dd F t)) zT
 have D:Ct fun t=>‖F t‖*‖dd F t‖:=
  (continuous_norm.comp f.continuous).mul (continuous_norm.comp (f.continuous_deriv lr))
 set U:R->R:=fun t=>g t+2*h*(‖F t‖*‖dd F t‖)
 have H:Ct U:=A.add (cC.mul D)
 have O:h*g x<= ∫t in (x-h)..x,U t:=by
  have K:∀t∈uI (x-h) x,
    HA (fun s=>(s-(x-h))*g s) (g t+(t-(x-h))*dd g t) t:=fun t _=>by
   have l:HA (fun s:R=>s-(x-h)) 1 t:=(HI t).sub_const (x-h)
   convert l.mul (E t) using 1 <;> first | rfl | ring
  have i:In (fun t=>g t+(t-(x-h))*dd g t)
    MeasureTheory.volume (x-h) x:=
   (A.add ((continuous_id.sub cC).mul c)).intervalIntegrable _ _
  have T:=ii K i
  have m:=iMO (by linarith) i
   (H.intervalIntegrable _ _) fun t ht=>by
    have V:(t-(x-h))*dd g t<=h*|dd g t|:=
     (mL (lS _) (by linarith[ht.1])).trans
      (mR (by linarith[ht.2]) (aN _))
    dsimp[U];linarith[mL (L t) I.le]
  linarith[show(x-(x-h))*g x-(x-h-(x-h))*g (x-h)=h*g x by ring]
 have P:h*g x<= ∫t in x..(x+h),U t:=by
  have M:∀t∈uI x (x+h),
    HA (fun s=>-(x+h-s)*g s) (g t-(x+h-t)*dd g t) t:=fun t _=>by
   have l:HA (fun s:R=>-(x+h-s)) (-(-1)) t:=
    ((HI t).const_sub (x+h)).neg
   convert l.mul (E t) using 1 <;> first | rfl | ring
  have n:In (fun t=>g t-(x+h-t)*dd g t)
    MeasureTheory.volume x (x+h):=
   (A.sub ((cC.sub continuous_id).mul c)).intervalIntegrable _ _
  have N:=ii M n
  have S:=iMO (by linarith) n
   (H.intervalIntegrable _ _) fun t ht=>by
    have W:-((x+h-t)*dd g t)<=h*|dd g t|:=by
     rw[show -((x+h-t)*dd g t)=(x+h-t)*(-dd g t) by ring]
     exact(mL (neg_le_abs _) (by linarith[ht.2])).trans
      (mR (by linarith[ht.1]) (aN _))
    dsimp[U];linarith[mL (L t) I.le]
  linarith[show -(x+h-(x+h))*g (x+h) - -(x+h-x)*g x=h*g x by ring]
 have J:δ*g x<=(∫t in (x-h)..(x+h),g t) +
   δ * ∫t in (x-h)..(x+h),‖F t‖*‖dd F t‖:=by
  have a:=iI (μ:=MeasureTheory.volume)
   (H.intervalIntegrable (x-h) x) (H.intervalIntegrable x (x+h))
  have Q:∫t in (x-h)..(x+h),U t=(∫t in (x-h)..(x+h),g t) +
    δ * ∫t in (x-h)..(x+h),‖F t‖*‖dd F t‖:=by
   dsimp[U];rw[IA (A.intervalIntegrable _ _)
    ((D.intervalIntegrable _ _).const_mul (2*h)),
    II,show(2*h:R)=δ by dsimp[h];ring]
  linarith[show δ*g x=h*g x+h*g x by dsimp[h];ring]
 have d:=(Lf B).mpr J
 rwa [add_div,MD _ B.ne',div_eq_inv_mul] at d
lemma B46{w:R->R}
  (A:FP w 1){δ:R}(I:0<δ)(J:δ<=1)(α0:R):
  ∫t in (α0-δ/2)..(α0+δ/2),w t =
   ∫u in {u:R | u∈sic 0 1∧dInt (u-α0)<δ/2},w u:=by
 set h:R:= δ/2
 set D:ST R:= {u:R | dInt (u-α0)<h}
 have H:MeasurableSet D:=
  (by apply B31.comp (f:=fun v:R=>v-α0);fun_prop:Ct fun u:R=>dInt (u-α0)).measurable Mo
 set weightFn:R->R:=D.indicator w
 have E:FP weightFn 1:=fun u=>by
  have hd:dInt (u+1-α0)=dInt (u-α0):=by
   rw[show u+1-α0=(u-α0)+1 by ring,B27]
  simp[weightFn,D,ST.indicator_apply,hd,A u]
 have F:∫u in (0:R)..1,weightFn u = ∫u in (α0-h)..(α0-h+1),weightFn u:=by
  simpa[zA] using E.intervalIntegral_add_eq 0 (α0-h)
 have B:ST.Ioo (α0-h) (α0-h+1) ∩ D=ST.Ioo (α0-h) (α0+h):=by
  ext u;simp only[D,ST.mem_inter_iff,ST.mem_Ioo,ST.mem_ofPred_eq]
  refine⟨fun ⟨⟨U,G⟩,hd⟩=>⟨U,?_⟩,
   fun ⟨U,G⟩=>⟨⟨U,by dsimp[h] at *;linarith⟩,?_⟩⟩
  · obtain⟨k,hk⟩:=B24 (u-α0)
    have a:=aLL.mp (hk ▸ hd)
    have l:k<=0:=by
     by_contra! hc;dsimp[h] at *;linarith[show(1:R)<=k by exact_mod_cast hc]
    have K:(0:Z)<=k:=by
     by_contra! hc
     dsimp[h] at *;linarith[show(k:R)<= -1 by exact_mod_cast Z.le_sub_one_of_lt hc]
    obtain rfl:k=0:=by omega
    simp only[IZ,SZ] at a;linarith
  · refine(B23 (u-α0) 0).trans_lt ?_
    rw[IZ,SZ,aLL];exact⟨by linarith,by linarith⟩
 calc ∫t in (α0-h)..(α0+h),w t
     = ∫u in ST.Ioo (α0-h) (α0+h),w u:=by
         rw[iL (by dsimp[h];linarith),
           SS MIo]
   _ = ∫u in (α0-h)..(α0-h+1),weightFn u:=by
         rw[<-B,<-Ms H,
           SS MIo,
           <-iL (by linarith)]
   _ = ∫u in (0:R)..1,weightFn u:=F.symm
   _ = ∫u in {u:R | u∈sic 0 1∧dInt (u-α0)<h},w u:=by
         rw[iL zo,
           <-SS MIc,
           Ms H]
         rfl
lemma B47{ι:Type*} [ff ι]{δ:R}
  (G:0<δ)(I:δ<=1){α:ι->R}(K:B42 δ α){w:R->R}
  (B:Ct w)(W:∀t,0<=w t)(D:FP w 1):
  ∑i:ι,∫t in (α i-δ/2)..(α i+δ/2),w t<= ∫t in (0:R)..1,w t:=by
 set S:ι->ST R:=fun i=>{u:R | u∈sic 0 1∧dInt (u-α i)<δ/2}
 have H:∀i,S i ⊆ sic 0 1:=fun _ _ h=>h.1
 have F:∀i,MeasurableSet (S i):=fun i=>measurableSet_Ico.inter
  ((by apply B31.comp (f:=fun v:R=>v-α i);fun_prop:Ct fun u:R=>dInt (u-α i)).measurable Mo)
 have E:Pairwise (oF Dt S):=fun i j hij =>
  ST.disjoint_left.mpr fun u hui huj=>by
   have s:=K hij
   have U:dInt (u-α i)<δ/2:=hui.2
   have L:dInt (u-α j)<δ/2:=huj.2
   have T:dInt (α i-α j) <=
     dInt (u-α i)+dInt (u-α j):=by
    rw[<-B28 (α i) u];exact B30 (α i) u (α j)
   linarith
 have A:IntOn w (sic 0 1):=
  (B.continuousOn.integrableOn_Icc).mono_set ST.Ico_subset_Icc_self
 simp_rw [fun i=>B46 D G I (α i)]
 rw[<-MeasureTheory.integral_iUnion_fintype F E (fun i=>A.mono_set (H i))]
 have m:=MeasureTheory.setIntegral_mono_set A (EF W)
  (EF fun _ hu=>by
   rcases ST.mem_iUnion.mp hu with ⟨i,J⟩;exact H i J)
 rwa [SS MIc,
  <-iL zo] at m
lemma B48{ι:Type*} [ff ι]{δ:R}(A:0<δ)(E:δ<=1)
  {α:ι->R}(G:B42 δ α){F:R->C}(B:Cf R 1 F)
  (p:∀t:R,‖F (t+1)‖=‖F t‖)(P:∀t:R,‖dd F (t+1)‖=‖dd F t‖):
  ∑i:ι,‖F (α i)‖^2 <=
   δ⁻¹*(∫t in (0:R)..1,‖F t‖^2) +
    (∫t in (0:R)..1,‖F t‖^2)^(1/2:R) *
     (∫t in (0:R)..1,‖dd F t‖^2)^(1/2:R):=by
 have l:∑i:ι,‖F (α i)‖^2 <=
   δ⁻¹*(∑i:ι,∫t in (α i-δ/2)..(α i+δ/2),‖F t‖^2) +
    ∑i:ι,∫t in (α i-δ/2)..(α i+δ/2),‖F t‖*‖dd F t‖:=by
  rw[mS,<-fs]
  exact sL fun i _=>B45 B A (α i)
 have c:=continuous_norm.comp B.continuous
 have D:=continuous_norm.comp (B.continuous_deriv lr)
 have H:=B47 A E G (c.pow 2)
  (fun _=>sQ _) (fun t=>by simp[p t])
 have I:=B47 A E G (c.mul D)
  (fun _=>mN (nN _) (nN _)) (fun t=>by simp[p t,P t])
 have s:=B44 (f:=fun t=>‖F t‖)
  (g:=fun t=>‖dd F t‖) c D (fun _=>nN _) (fun _=>nN _)
 exact l.trans ((aL (mL H (inv_nonneg.mpr A.le))
  I).trans (AT s _))
end LargeSieve
end
section
open scoped Finset
namespace DirichletCharacter
noncomputable scoped instance instDecidablePredIsPrimitive
  {RR:Type*} [CZ RR] {n:N}:
  DecidablePred (fun χ:Dc RR n=>(Pr χ)):=
 fun χ=>decidable_of_iff (χ.conductor=n) (Di χ).symm
end DirichletCharacter
open scoped DirichletCharacter
namespace LargeSieve
lemma B49(k:Z):
  ∫t in (0:R)..1,CircleMethod.eStd ((k:R)*t)=if k=0 then 1 else 0:=by
 by_cases hk:k=0
 · subst hk;simp
 · simp only[hk,↓rI]
   set c:C:=2*piR*Ic*(k:C)
   have n:c≠0:=mZ (mZ (mZ TZ
    (C.ofReal_ne_zero.mpr Rp)) C.I_ne_zero) (Z.cast_ne_zero.mpr hk)
   have hd:∀t∈uI (0:R) 1,
     HA (fun s=>c⁻¹*CircleMethod.eStd ((k:R)*s))
      (CircleMethod.eStd ((k:R)*t)) t:=fun t _=>by
    have A:HA (fun s:R=>(k:R)*s) (k:R) t:=by
     simpa using(HI t).const_mul (k:R)
    have B:=((CircleMethod.B37 ((k:R)*t)).scomp t A).const_mul c⁻¹
    have v:c⁻¹*((k:R) • (2*piR*Ic*CircleMethod.eStd ((k:R)*t))) =
      CircleMethod.eStd ((k:R)*t):=by
     rw[rS,C.ofReal_intCast,
      show(k:C)*(2*(piR:C)*Ic*CircleMethod.eStd ((k:R)*t)) =
       c*CircleMethod.eStd ((k:R)*t) by dsimp[c];ring,
      IL n]
    rwa [v] at B
   have H:Ct fun t:R=>CircleMethod.eStd ((k:R)*t):=by simp only[CircleMethod.stdExp_def];fun_prop
   rw[ii hd (H.intervalIntegrable 0 1),
    mO,mul_zero,CircleMethod.B35,CircleMethod.B32,su]
lemma B50(I:Fs Z)(d:Z->C)(μ0:R):
  ∫t in (0:R)..1,‖∑n∈I,d n*CircleMethod.eStd (((n:R)-μ0)*t)‖^2 =
   ∑n∈I,‖d n‖^2:=by
 have G:(fun t:R=>‖∑n∈I,d n*CircleMethod.eStd (((n:R)-μ0)*t)‖^2) =
   fun t=>rC (∑n∈I,∑m∈I,
    d n*star (d m)*CircleMethod.eStd (((n-m:Z):R)*t)):=funext fun t=>by
  have e:((‖∑n∈I,d n*CircleMethod.eStd (((n:R)-μ0)*t)‖^2:R):C) =
    ∑n∈I,∑m∈I,d n*star (d m)*CircleMethod.eStd (((n-m:Z):R)*t):=by
   rw[OF,<-Cm,<-sD,star_sum,sM]
   refine sC rfl fun n _=>?_
   rw[mS];refine sC rfl fun m _=>?_
   rw[star_mul,CircleMethod.B33,
    show(d n*CircleMethod.eStd (((n:R)-μ0)*t)) *
      (CircleMethod.eStd (-(((m:R)-μ0)*t))*star (d m)) =
     d n*star (d m)*(CircleMethod.eStd (-(((m:R)-μ0)*t)) *
      CircleMethod.eStd (((n:R)-μ0)*t)) by ring,
    <-CircleMethod.stdExp_add]
   congr 2;push_cast;ring
  have r:=cG Cre e;rwa [cr] at r
 have H:Ct fun t:R =>
   ∑n∈I,∑m∈I,d n*star (d m)*CircleMethod.eStd (((n-m:Z):R)*t):=by
  simp only[CircleMethod.stdExp_def];fun_prop
 rw[G,rC.intervalIntegral_comp_comm
  (H.intervalIntegrable (μ:=MeasureTheory.volume) 0 1)]
 have A:∫t in (0:R)..1,
   (∑n∈I,∑m∈I,d n*star (d m)*CircleMethod.eStd (((n-m:Z):R)*t)) =
   ∑n∈I,((‖d n‖^2:R):C):=by
  rw[IS]
  · refine sC rfl fun n hn=>?_
    rw[IS]
    · trans ∑m∈I,d n*star (d m)*(if n-m=0 then (1:C) else 0)
      · exact sC rfl fun m _=>by
         rw[II,B49]
      · rw[SE n]
        · simp only[su,↓rI,mO,sD,Cm]
          norm_cast
        · intro m _ hmn;simp[sub_ne_zero.mpr (Ss hmn)]
        · intro hnot;exact absurd hn hnot
    · intro m _
      exact(by simp only[CircleMethod.stdExp_def];fun_prop:Ct fun t:R=>d n*star (d m) *
       CircleMethod.eStd (((n-m:Z):R)*t)).intervalIntegrable 0 1
  · intro n _
    exact(by simp only[CircleMethod.stdExp_def];fun_prop:Ct fun t:R=>∑m∈I,d n*star (d m) *
     CircleMethod.eStd (((n-m:Z):R)*t)).intervalIntegrable 0 1
 rw[A]
 change(∑n∈I,((‖d n‖^2:R):C)).re=_
 rw[<-RS,cr]
lemma B51{ι:Type*} [ff ι]{δ:R}(O:0<δ)(Q:δ<=1)
  {α:ι->R}(X:B42 δ α)(c:Z->C)(M:Z){NN:N}(W:1<=NN):
  ∑i:ι,‖CircleMethod.trigPoly c M NN (α i)‖^2 <=
   (δ⁻¹+piR*((NN:R)-1)) * ∑n∈Io M (M+NN),‖c n‖^2:=by
 set I:Fs Z:=Io M (M+NN)
 set μ0:R:=(M:R)+((NN:R)+1)/2
 set F:R->C:=fun t=>CircleMethod.eStd (-μ0*t)*CircleMethod.trigPoly c M NN t
 have E:∀t:R,F t = ∑n∈I,c n*CircleMethod.eStd (((n:R)-μ0)*t):=fun t=>by
  dsimp[F,I];rw[CircleMethod.B39,mS]
  refine sC rfl fun n _=>?_
  rw[mLC,<-CircleMethod.stdExp_add];congr 2;ring
 have H:∀t:R,‖F t‖=‖CircleMethod.trigPoly c M NN t‖:=fun t=>by
  dsimp[F];rw[nm,CircleMethod.B34,oM]
 set d':Z->C:=fun n=>c n*(2*piR*Ic*(((n:R)-μ0):R))
 set F':R->C:=fun t=>∑n∈I,d' n*CircleMethod.eStd (((n:R)-μ0)*t)
 have D:∀t:R,HA F (F' t) t:=fun t=>by
  rw[funext E]
  simpa[sum_fn] using HA.sum fun n (_:n∈I)=>by
   have U:HA (fun s:R=>((n:R)-μ0)*s) ((n:R)-μ0) t:=by
    simpa using(HI t).const_mul ((n:R)-μ0)
   have V:=((CircleMethod.B37 (((n:R)-μ0)*t)).scomp t U).const_mul (c n)
   rwa [rS,show c n*((((n:R)-μ0:R):C) *
     (2*piR*Ic*CircleMethod.eStd (((n:R)-μ0)*t))) =
     d' n*CircleMethod.eStd (((n:R)-μ0)*t) by dsimp[d'];ring] at V
 have A:dd F=F':=funext fun t=>(D t).deriv
 have f:Cf R 1 F:=contDiff_one_iff_deriv.mpr
  ⟨fun t=>(D t).differentiableAt,by rw[A];dsimp[F'];simp only[CircleMethod.stdExp_def];fun_prop⟩
 have P:∀t:R,‖F (t+1)‖=‖F t‖:=fun t=>by
  rw[H,H,CircleMethod.B40 c M NN t]
 have p:∀t:R,‖dd F (t+1)‖=‖dd F t‖:=fun t=>by
  rw[A,show F' (t+1)=CircleMethod.eStd (-μ0)*F' t by
   dsimp[F'];rw[mS];refine sC rfl fun n _=>?_
   rw[show((n:R)-μ0)*(t+1)=(-μ0+((n:R)-μ0)*t)+(n:R) by ring,
    CircleMethod.B36,CircleMethod.stdExp_add];ring,
   nm,CircleMethod.B34,oM]
 have K:∫t in (0:R)..1,‖F t‖^2 = ∑n∈I,‖c n‖^2:=by
  simp_rw [E];exact B50 I c μ0
 have T:∫t in (0:R)..1,‖dd F t‖^2 <=
   (piR*((NN:R)-1))^2 * ∑n∈I,‖c n‖^2:=by
  rw[A];dsimp[F'];rw[B50 I d' μ0,mS]
  refine sL fun n hn=>?_
  have b:=moI.mp hn
  have l:(M:R)+1<=n:=by exact_mod_cast(show M+1<=n by omega)
  have a:(n:R)<=(M:R)+NN:=by exact_mod_cast b.2
  have L:|(n:R)-μ0|<=((NN:R)-1)/2:=by
   rw[al];dsimp[μ0];exact⟨by linarith,by linarith⟩
  rw[show ‖d' n‖=2*piR*|(n:R)-μ0| *‖c n‖ by
   rw[show d' n=c n*(((2*piR*((n:R)-μ0):R):C)*Ic) by
     dsimp[d'];push_cast;ring,
    nm,nm,ni,mO,nR,Rn,
    AB,aP (mP tw ps)];ring,MP]
  refine mR (pL (by positivity) ?_ 2) (sQ _)
  linarith[mL L (mN zT ps.le)]
 set S:R:=∑n∈I,‖c n‖^2
 have B:0<=S:=sN fun _ _=>sQ _
 have J:0<=piR*((NN:R)-1):=
  mN ps.le (by linarith[show(1:R)<=NN by exact_mod_cast W])
 have g:=B48 O Q X f P p
 rw[K] at g;simp_rw [H] at g
 have G:=rL
  (Ig zo fun _ _=>sQ _) T
  (by positivity:(0:R)<=1/2)
 have Y:S^(1/2:R)*(∫t in (0:R)..1,‖dd F t‖^2)^(1/2:R) <=
   piR*((NN:R)-1)*S:=
  (mL G (rN B _)).trans_eq <| by
   rw[<-rs,<-rs,RM (sQ _) S,
    sS J,mc (rt S),ma,Rm B]
 linarith
lemma B52{Q:N}(G:1<=Q)(c:Z->C)(M:Z){NN:N}(F:1<=NN):
  ∑q∈Ik 1 Q,∑a∈(Ik 1 q).filter (NC · q),
    ‖CircleMethod.trigPoly c M NN ((a:R)/q)‖^2 <=
   ((Q:R)^2+piR*NN) * ∑n∈Io M (M+NN),‖c n‖^2:=by
 set idxSet:Fs (Σ _:N,N):=
  (Ik 1 Q).sigma fun q=>(Ik 1 q).filter (NC · q)
 have H:(1:R)<=(Q:R)^2:=by
  have:(1:R)<=Q:=by exact_mod_cast G
  nlinarith
 have J:B42 (((Q:R)^2)⁻¹)
   (fun p:{p // p∈idxSet}=>(p.val.2:R)/p.val.1):=
  B43.mpr fun p p' hne=>by
  obtain⟨hq,ha⟩:=MS.mp p.property
  obtain⟨B,E⟩:=MS.mp p'.property
  obtain⟨i,O⟩:=mF.mp ha
  obtain⟨I,o⟩:=mF.mp E
  rw[mcI] at hq B i I
  have D:(p.val.1,p.val.2)≠(p'.val.1,p'.val.2):=fun e =>
   hne (Se (Sigma.ext (Ij e).1 (heq_of_eq (Ij e).2)))
  have l:(p.val.1:R)*p'.val.1<=(Q:R)^2:=by
   have:(p.val.1:R)<=Q:=by exact_mod_cast hq.2
   have:(p'.val.1:R)<=Q:=by exact_mod_cast B.2
   nlinarith
  exact(oD ((p.val.1:R)*p'.val.1) ▸ iA
   (mP (cP.mpr hq.1) (cP.mpr B.1)) l).trans
   (CircleMethod.B41
    hq.1 B.1 i.1 i.2 I.1 I.2 O o D)
 have A:=B51 (inv_pos.mpr (by positivity))
  (inv_le_one_of_one_le₀ H) J c M F
 rw[univ_eq_attach,
  sum_attach idxSet (fun p=>‖CircleMethod.trigPoly c M NN ((p.2:R)/p.1)‖^2),
  Iv] at A
 dsimp[idxSet] at A;rw[sum_sigma] at A
 exact A.trans (mR (by linarith[ps])
  (sN fun _ _=>sQ _))
lemma B53{q:N} [NZ q](Q:1<=q)
  {M:Type*} [Ad M]{f:R->M}(F:FP f 1):
  ∑a∈(Ik 1 q).filter (NC · q),f ((a:R)/q) =
   ∑u:(Zm q)ˣ,f (((u:Zm q).val:R)/q):=by
 rcases eq_or_lt_of_le Q with rfl | hq2
 · rw[show(Ik 1 1).filter (NC · 1) = {1} by decide,
    Sn,ff.sum_unique,
    N.lt_one_iff.mp (vL ((default:(Zm 1)ˣ):Zm 1))]
   simpa using F 0
 · refine SB (fun a ha=>IsUnit.unit ((Zi a q).mpr
     (mF.mp ha).2)) (fun _ _=>mU _) ?_ ?_ ?_
   · intro a1 ha₁ a2 ha2 heq
     have hv:(a1:Zm q)=(a2:Zm q):=by
      simpa[uS] using cG (Units.val:(Zm q)ˣ->Zm q) heq
     have l:∀{a},a∈(Ik 1 q).filter (NC · q)->a<q:=fun ha =>
      LN (mcI.mp (mF.mp ha).1).2
       fun h=>hq2.ne' <| (cf q).mp (h ▸ (mF.mp ha).2)
     rw[<-Zv (l ha₁),<-Zv (l ha2),hv]
   · intro u _
     have c:NC (u:Zm q).val q:=
      (Zi _ q).mp (by rw[Zn];exact u.isUnit)
     have p:1<=(u:Zm q).val:=pZ fun h0=>by
      rw[h0,N.coprime_zero_left] at c;omega
     exact⟨(u:Zm q).val,mF.mpr
      ⟨mcI.mpr ⟨p,(vL _).le⟩,c⟩,by ext;simp⟩
   · intro a ha
     have l:a<q:=LN (mcI.mp (mF.mp ha).1).2
      fun h=>hq2.ne' <| (cf q).mp (h ▸ (mF.mp ha).2)
     simp[uS,Zv l]
lemma B54{q:N} [NZ q]
  (χ:Dc C q)(n:Z):
  gS χ⁻¹ (Zs.mulShift (n:Zm q)) =
   ∑u:(Zm q)ˣ,χ⁻¹ u*CircleMethod.eStd ((n:R)*(((u:Zm q).val:R)/q)):=by
 rw[gS,show(∑x:Zm q,χ⁻¹ x*(Zs.mulShift (n:Zm q)) x) =
   ∑x∈Fu.filter (fun x:Zm q=>IsUnit x),
    χ⁻¹ x*Zs ((n:Zm q)*x) by
  rw[sF];refine sC rfl fun x _=>?_
  split_ifs with hx
  · rfl
  · rw[MN _ hx,zero_mul]]
 symm
 refine SB (fun (u:(Zm q)ˣ) _=>(u:Zm q))
  (fun u _=>mF.mpr ⟨mU _,u.isUnit⟩)
  (fun _ _ _ _=>Units.ext)
  (fun x hx=>⟨(mF.mp hx).2.unit,mU _,uS _⟩)
  fun u _=>?_
 rw[show(n:R)*(((u:Zm q).val:R)/q) =
    ((n*((u:Zm q).val:Z):Z):R)/q by push_cast;ring,
  CircleMethod.B38]
 push_cast;rw[Zn]
lemma B55{q:N} [NZ q]
  (χ:Dc C q){x:Zm q}(hx:IsUnit x):‖χ x‖=1:=by
 refine nO (n:=fc (Zm q)ˣ) ?_ FZ
 rw[<-Mw,<-hx.unit_spec,<-Uv,pow_card_eq_one,vO,
  map_one]
lemma B56{q:N} [NZ q]
  (χ:Dc C q){x:Zm q}(hx:IsUnit x):
  star (χ⁻¹ x)=χ x:=by
 have H:‖χ⁻¹ x‖=1:=B55 χ⁻¹ hx
 have n:χ⁻¹ x≠0:=fun h0=>by rw[h0,nZ] at H;norm_num at H
 apply mRC n
 have A:star (χ⁻¹ x)*χ⁻¹ x=1:=by rw[sD,Cco,H];norm_num
 have B:χ x*χ⁻¹ x=1:=by rw[<-my,mul_inv_cancel,oA hx]
 exact A.trans B.symm
lemma B57{ι α:Type*} [ff α] [DE ι]
  (S:Fs ι)(w:ι->C)(K:α->ι->C){CC:R}
  (k:∀a∈S,∀b∈S,∑x:α,K x a*star (K x b)=if a=b then (CC:C) else 0):
  ∑x:α,‖∑a∈S,K x a*w a‖^2=CC * ∑a∈S,‖w a‖^2:=by
 have c:(∑x:α,((‖∑a∈S,K x a*w a‖^2:R):C)) =
   (CC:C) * ∑a∈S,((‖w a‖^2:R):C):=by
  have e:∀x:α,((‖∑a∈S,K x a*w a‖^2:R):C) =
    ∑a∈S,∑b∈S,(w a*star (w b))*(K x a*star (K x b)):=fun x=>by
   rw[OF,<-Cm,<-sD,star_sum,sM]
   refine sC rfl fun a _=>?_
   rw[mS]
   exact sC rfl fun b _=>by rw[star_mul];ring
  simp_rw [e];rw[sc,mS]
  refine sC rfl fun a ha=>?_
  rw[sc]
  trans ∑b∈S,(w a*star (w b))*(if a=b then (CC:C) else 0)
  · exact sC rfl fun b hb=>by rw[<-mS,k a ha b hb]
  · rw[SE a]
    · simp[Cm,mc]
    · intro b _ hba;simp[Ss hba]
    · intro hnot;exact absurd ha hnot
 exact_mod_cast c
lemma B58{q:N} [NZ q](w:(Zm q)ˣ->C):
  (∑χ:Dc C q,‖∑u:(Zm q)ˣ,χ⁻¹ u*w u‖^2) =
   ((φ q):R) * ∑u:(Zm q)ˣ,‖w u‖^2:=by
 refine B57 Fu w
  (fun (χ:Dc C q) (u:(Zm q)ˣ)=>χ⁻¹ u) fun u _ v _=>?_
 have H:∀χ:Dc C q,
   χ⁻¹ u*star (χ⁻¹ v)=χ (u:Zm q)⁻¹*χ v:=fun χ=>by
  have U:χ u≠0:=fun h0=>by
   have hn:=B55 χ u.isUnit
   rw[h0,nZ] at hn;norm_num at hn
  have i:χ⁻¹ u=χ (u:Zm q)⁻¹:=mRC U <| by
   rw[<-my,inv_mul_cancel,oA u.isUnit,<-map_mul,
    iU _ u.isUnit,map_one]
  rw[B56 χ v.isUnit,i]
 simp_rw [H]
 rw[Ds C u.isUnit (v:Zm q)]
 simp[Units.val_inj]
lemma B59{q:N}(Q:1<=q)(c:Z->C)(M:Z)(NN:N):
  ((q:R)/(φ q)) *
   ∑χ∈Fu.filter (fun χ:Dc C q=>(Pr χ)),
    ‖∑n∈Io M (M+NN),c n*χ n‖^2 <=
   ∑a∈(Ik 1 q).filter (NC · q),
    ‖CircleMethod.trigPoly c M NN ((a:R)/q)‖^2:=by
 have:NZ q:= ⟨by omega⟩
 rw[B53 Q (f:=fun α=>‖CircleMethod.trigPoly c M NN α‖^2)
  (fun α=>by simp only[CircleMethod.B40 c M NN α])]
 set w:(Zm q)ˣ->C:=fun u=>CircleMethod.trigPoly c M NN (((u:Zm q).val:R)/q)
 have A:∀χ:Dc C q,(Pr χ) ->
   (q:R)*‖∑n∈Io M (M+NN),c n*χ n‖^2 =
    ‖∑u:(Zm q)ˣ,χ⁻¹ u*w u‖^2:=fun χ hχ=>by
  have g:‖gS χ⁻¹ Zs‖^2=(q:R):=by
   rw[hχ.inv.bv5 (ZI q),Sq (cN q)]
  have B:(∑n∈Io M (M+NN),c n*χ n)*gS χ⁻¹ Zs =
    ∑u:(Zm q)ˣ,χ⁻¹ u*w u:=by
   rw[sM]
   trans ∑n∈Io M (M+NN),c n * ∑u:(Zm q)ˣ,
     χ⁻¹ u*CircleMethod.eStd ((n:R)*(((u:Zm q).val:R)/q))
   · refine sC rfl fun n _=>?_
     have H:=gP Zs hχ.inv (n:Zm q)
     rw[Iv] at H;rw[ma,<-H,B54 χ n]
   · simp_rw [mS];rw[sc];refine sC rfl fun u _=>?_
     dsimp[w];rw[CircleMethod.B39,mS]
     exact sC rfl fun _ _=>by ring
  rw[<-B,nm,MP,g,mc]
 rw[dD,div_le_iff₀' (cP.mpr (TP.mpr Q)),
  mS,<-B58 w]
 exact(sC rfl fun χ hχ=>A χ (mF.mp hχ).2).le.trans
  (FS (fS _ _) fun _ _ _=>sQ _)
lemma B60{Q:N}(B:1<=Q)(c:Z->C)(M:Z){NN:N}(A:1<=NN):
  ∑q∈Ik 1 Q,((q:R)/(φ q)) *
   ∑χ∈Fu.filter (fun χ:Dc C q=>(Pr χ)),
    ‖∑n∈Io M (M+NN),c n*χ n‖^2 <=
   ((Q:R)^2+piR*NN) * ∑n∈Io M (M+NN),‖c n‖^2:=
 (sL fun _ hq=>B59 (mcI.mp hq).1 c M NN).trans
  (B52 B c M A)
end LargeSieve
end
section
open Finset DirichletCharacter
namespace LargeSieve
section HyperbolicBilinearSum
variable {RR:Type*} [CommSemiring RR]
def B61(a b:N->RR)(M0 N_M K1 K2 X:N){q:N}
  (χ:Dc RR q):RR:=
 ∑m∈Io M0 (M0+N_M),∑k∈(Io K1 K2).filter (fun k=>m*k<=X),
  a m*b k*χ ((m*k:N):Zm q)
lemma B62(a b:N->RR)(M0 N_M K1 K2 X:N){q:N}
  (χ:Dc RR q):
  B61 a b M0 N_M K1 K2 X χ =
   ∑m∈Io M0 (M0+N_M),∑k∈(Io K1 K2).filter (fun k=>m*k<=X),
    a m*b k*χ ((m*k:N):Zm q):=by rfl
lemma B63(a b:N->RR)
  {M0 N_M K1 K2 X q:N}(χ:Dc RR q)
  (M:∀m∈Io M0 (M0+N_M),∀k∈Io K1 K2,m*k<=X):
  B61 a b M0 N_M K1 K2 X χ =
   ∑m∈Io M0 (M0+N_M),∑k∈Io K1 K2,a m*b k*χ ((m*k:N):Zm q):=by
 rw[B62]
 exact sC rfl fun m hm=>sC (filter_eq_self.mpr (M m hm)) fun _ _=>rfl
lemma B64(a b:N->RR)
  {M0 N_M K1 K2 K₂' X q:N}(χ:Dc RR q)(D:K₂'<=K2)
  (i:∀m∈Io M0 (M0+N_M),∀k∈Io K1 K2,m*k<=X->k<=K₂'):
  B61 a b M0 N_M K1 K2 X χ =
   B61 a b M0 N_M K1 K₂' X χ:=by
 simp only[B62]
 refine sC rfl fun m hm=>sC ?_ fun _ _=>rfl
 ext k;simp only[mF,moI]
 exact⟨fun ⟨⟨K,B⟩,hx⟩=>⟨⟨K,i m hm k (moI.mpr ⟨K,B⟩) hx⟩,hx⟩,
  fun ⟨⟨K,A⟩,hx⟩=>⟨⟨K,A.trans D⟩,hx⟩⟩
lemma B65(a b:N->RR)(l M0 K1 K2 X:N)
  {q:N}(χ:Dc RR q):
  B61 a b M0 (2^(l+1)) K1 K2 X χ =
   (∑m∈Io M0 (M0+2^l),
    ∑k∈Io K1 (min K2 (max K1 (X/(M0+2^l)))),
     a m*b k*χ ((m*k:N):Zm q)) +
   B61 a b M0 (2^l)
    (min K2 (max K1 (X/(M0+2^l)))) K2 X χ +
   B61 a b (M0+2^l) (2^l) K1
    (min K2 (max K1 (X/(M0+2^l)))) X χ:=by
 let M_mid:N:=M0+2^l
 let K_mid:N:=min K2 (max K1 (X/M_mid))
 have E:M_mid+2^l=M0+2^(l+1):=by dsimp[M_mid];ring
 have H:0<M_mid:=by dsimp[M_mid];positivity
 have S:Io M0 (M0+2^(l+1))=Io M0 M_mid ∪ Io M_mid (M_mid+2^l):=by
  rw[<-E]
  exact(io (LR M0 _) (LR M_mid _)).symm
 have D:B61 a b M0 (2^(l+1)) K1 K2 X χ =
   B61 a b M0 (2^l) K1 K2 X χ +
   B61 a b M_mid (2^l) K1 K2 X χ:=by
  simp only[B62]
  rw[S,sU (fi lr)]
 have G:B61 a b M0 (2^l) K1 K2 X χ =
   B61 a b M0 (2^l) K1 K_mid X χ +
   B61 a b M0 (2^l) K_mid K2 X χ:=by
  simp only[B62,<-fs]
  refine sC rfl fun m _=>?_
  have s:(Io K1 K2).filter (fun k=>m*k<=X) =
    (Io K1 K_mid).filter (fun k=>m*k<=X) ∪
     (Io K_mid K2).filter (fun k=>m*k<=X):=by
   ext k;simp only[mF,moI,MU]
   refine⟨fun ⟨⟨A,B⟩,M⟩=>?_,fun h=>?_⟩
   · by_cases K:k<=K_mid
     · exact Oi ⟨⟨A,K⟩,M⟩
     · exact oi ⟨⟨not_le.mp K,B⟩,M⟩
   · rcases h with ⟨⟨A,K⟩,M⟩ | ⟨⟨K,B⟩,M⟩
     · exact⟨⟨A,K.trans (ML _ _)⟩,M⟩
     · exact⟨⟨by dsimp[K_mid] at K;omega,B⟩,M⟩
  rw[s,sU (disjoint_left.mpr fun k D h2=>by
   have:=(moI.mp (mF.mp D).1).2
   have:=(moI.mp (mF.mp h2).1).1;omega)]
 have r:B61 a b M0 (2^l) K1 K_mid X χ =
   ∑m∈Io M0 (M0+2^l),∑k∈Io K1 K_mid,
    a m*b k*χ ((m*k:N):Zm q):=
  B63 a b χ fun m hm k hk=>by
   rcases moI.mp hk with ⟨A,K⟩
   have F:k<=X/M_mid:=by
    rcases le_max_iff.mp (K.trans (mr _ _)) with hle1 | hled
    · omega
    · exact hled
   exact(mu k (moI.mp hm).2).trans
    ((mc k M_mid) ▸ (nl H).mp F)
 have I:B61 a b M_mid (2^l) K1 K2 X χ =
   B61 a b M_mid (2^l) K1 K_mid X χ:=
  B64 a b χ (ML _ _) fun m hm k hk M =>
   le_min (moI.mp hk).2 (le_max_of_le_right ((nl H).mpr
    ((mc M_mid k) ▸ (mu k (moI.mp hm).1.le).trans M)))
 rw[D,G,r,I,aA]
end HyperbolicBilinearSum
lemma B66{u1 u2 a1 a2 v1 v2 b1 b2:R}(U:u1<=u2)(ha:a1<=a2)
  (a:0<=a1)(u:0<=u2)(hv:v1<=v2)(hb:b1<=b2)(b:0<=b1)(v:0<=v2):
  rt (u1*a1)*rt (v1*b1)<=rt (u2*a2)*rt (v2*b2):=
 mM (Rs (mM U ha a u))
  (Rs (mM hv hb b v))
  (SN _) (SN _)
lemma B67{ι:Type*}(s:Fs ι)(u v:ι->R):
  (∑i∈s,u i*v i)<=rt (∑i∈s,u i^2)*rt (∑i∈s,v i^2):=by
 rw[<-RM (sN fun _ _=>sQ _)]
 exact le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq s u v)
lemma B68{M:Type*} [Ad M]{K K':N}(k:K<K')
  (f:N->M)(g:Z->M)(F:∀n∈Io K K',f n=g (n:Z)):
  ∑n∈Io K K',f n = ∑m∈Io (K:Z) ((K:Z)+(K'-K:N)),g m:=by
 rw[show(K:Z)+(K'-K:N)=(K':Z) by omega]
 exact SB (fun (n:N) _=>(n:Z))
  (fun n hn=>moI.mpr ⟨by exact_mod_cast(moI.mp hn).1,
   by exact_mod_cast(moI.mp hn).2⟩)
  (fun _ _ _ _ h=>ij h)
  (fun m hm=>⟨m.toNat,moI.mpr ⟨by have:=(moI.mp hm).1;omega,
   by have:=(moI.mp hm).2;omega⟩,
   To (by have:=(moI.mp hm).1;omega)⟩) F
lemma B69{Q:N}(B:1<=Q)(K K':N)(a:N->C):
  (∑q∈Ik 1 Q,((q:R)/(φ q)) *
   ∑χ∈(Fu:Fs (Dc C q)).filter Pr,
    ‖∑k∈Io K K',a k*χ (k:Zm q)‖^2) <=
   ((Q:R)^2+piR*(K'-K:N)) * ∑k∈Io K K',‖a k‖^2:=by
 by_cases A:K<K'
 · let aZ:Z->C:=fun m=>if 0<= m then a m.toNat else 0
   have l:∀{q:N} (χ:Dc C q),
     (∑k∈Io K K',a k*χ (k:Zm q)) =
      ∑m∈Io (K:Z) ((K:Z)+(K'-K:N)),aZ m*χ m:=fun {q} χ =>
    B68 A (fun k=>a k*χ (k:Zm q)) (fun m=>aZ m*χ m)
     fun k _=>by simp[aZ]
   have r:(∑k∈Io K K',‖a k‖^2) =
     ∑m∈Io (K:Z) ((K:Z)+(K'-K:N)),‖aZ m‖^2:=
    B68 A (fun k=>‖a k‖^2) (fun m=>‖aZ m‖^2) fun k _=>by simp[aZ]
   simp_rw [l,r]
   exact B60 B aZ (K:Z) (SL A)
 · rw[IE A];simp
lemma B70{Q:N}(A:1<=Q)(K K':N)(a:N->C):
  (∑q∈Ik 1 Q,((q:R)/(φ q)) *
   ∑χ∈(Fu:Fs (Dc C q)).filter Pr,
    ‖∑k∈Io K K',a k*χ (k:Zm q)‖^2) <=
   4*((Q:R)^2+(K'-K:N)) * ∑k∈Io K K',‖a k‖^2:=by
 refine(B69 A K K' a).trans ?_
 refine mR ?_ (sN fun _ _=>sQ _)
 nlinarith[pi_le_four,sQ (Q:R),cN (α:=R) (K'-K)]
lemma B71{D1 D2:N}(D:1<=D1)(d:D1<=D2)
  (K1 K2:N)(c:N->C):
  (∑p∈(Ik D1 D2).sigma (fun q=>(Fu:Fs (Dc C q)).filter Pr),
   (rt ((p.1:R)/p.1.totient) *
    ‖∑k∈Io K1 K2,c k*p.2 (k:Zm p.1)‖)^2) <=
   4*((D2:R)^2+(K2-K1:N)) * ∑k∈Io K1 K2,‖c k‖^2:=by
 rw[sum_sigma]
 calc (∑q∈Ik D1 D2,∑χ∈(Fu:Fs (Dc C q)).filter Pr,
       (rt ((q:R)/(φ q))*‖∑k∈Io K1 K2,c k*χ (k:Zm q)‖)^2)
     = ∑q∈Ik D1 D2,((q:R)/(φ q)) *
         ∑χ∈(Fu:Fs (Dc C q)).filter Pr,
           ‖∑k∈Io K1 K2,c k*χ (k:Zm q)‖^2:=by
       refine sC rfl fun q _=>?_
       rw[mS]
       exact sC rfl fun _ _=>by rw[MP,Sq (by positivity)]
   _<=∑q∈Ik 1 D2,((q:R)/(φ q)) *
         ∑χ∈(Fu:Fs (Dc C q)).filter Pr,
           ‖∑k∈Io K1 K2,c k*χ (k:Zm q)‖^2:=
       FS (Icc_subset_Icc_left D) fun _ _ _ =>
         mN (by positivity) (sN fun _ _=>sQ _)
   _<= _:=B70 (D.trans d) K1 K2 c
lemma B72{D1 D2:N}(D:1<=D1)(d:D1<=D2)
  (M0 N_M K1 K2:N)(a b:N->C):
  (∑q∈Ik D1 D2,(((φ q):R)⁻¹) *
   ∑χ∈(Fu:Fs (Dc C q)).filter Pr,
    ‖∑m∈Io M0 (M0+N_M),∑k∈Io K1 K2,
     a m*b k*χ ((m*k:N):Zm q)‖) <=
   (4/(D1:R)) *
    rt (((D2:R)^2+N_M) * ∑m∈Io M0 (M0+N_M),‖a m‖^2) *
    rt (((D2:R)^2+(K2-K1:N)) * ∑k∈Io K1 K2,‖b k‖^2):=by
 have P:(0:R)<D1:=by exact_mod_cast D
 have f:∀{q:N} (χ:Dc C q),
   ‖∑m∈Io M0 (M0+N_M),∑k∈Io K1 K2,a m*b k*χ ((m*k:N):Zm q)‖ =
   ‖∑m∈Io M0 (M0+N_M),a m*χ (m:Zm q)‖ *
    ‖∑k∈Io K1 K2,b k*χ (k:Zm q)‖:=fun {q} χ=>by
  rw[<-nm,sum_mul_sum]
  exact congr_arg norm (sC rfl fun m _=>sC rfl fun k _=>by
   rw[cM,map_mul];ring)
 let S:=(Ik D1 D2).sigma (fun q=>(Fu:Fs (Dc C q)).filter Pr)
 let u:(q:N) × Dc C q->R:=fun p =>
  rt ((p.1:R)/p.1.totient)*‖∑m∈Io M0 (M0+N_M),a m*p.2 (m:Zm p.1)‖
 let v:(q:N) × Dc C q->R:=fun p =>
  rt ((p.1:R)/p.1.totient)*‖∑k∈Io K1 K2,b k*p.2 (k:Zm p.1)‖
 have A:(∑q∈Ik D1 D2,(((φ q):R)⁻¹) *
   ∑χ∈(Fu:Fs (Dc C q)).filter Pr,
    ‖∑m∈Io M0 (M0+N_M),∑k∈Io K1 K2,a m*b k*χ ((m*k:N):Zm q)‖) <=
   (D1:R)⁻¹ * ∑p∈S,u p*v p:=by
  dsimp[S];rw[mS,sum_sigma]
  refine sL fun q hq=>?_
  rcases mcI.mp hq with ⟨Q,_⟩
  have F:(0:R)<q:=by exact_mod_cast(D.trans Q)
  have H:(((φ q):R)⁻¹)<=(D1:R)⁻¹*((q:R)/(φ q)):=by
   rw[show(((φ q):R)⁻¹)=(q:R)⁻¹*((q:R)/(φ q)) by field_simp]
   exact mR (iA P (by exact_mod_cast Q)) (by positivity)
  rw[<-mS]
  calc (((φ q):R)⁻¹) *
        (∑χ∈(Fu:Fs (Dc C q)).filter Pr,
          ‖∑m∈Io M0 (M0+N_M),∑k∈Io K1 K2,a m*b k*χ ((m*k:N):Zm q)‖)
     <=((D1:R)⁻¹*((q:R)/(φ q))) *
          ∑χ∈(Fu:Fs (Dc C q)).filter Pr,
            ‖∑m∈Io M0 (M0+N_M),a m*χ (m:Zm q)‖ *
              ‖∑k∈Io K1 K2,b k*χ (k:Zm q)‖:=by
        simp_rw [<-f]
        exact mR H (sN fun _ _=>nN _)
    _=(D1:R)⁻¹ * ∑χ∈(Fu:Fs (Dc C q)).filter Pr,
          u ⟨q,χ⟩*v ⟨q,χ⟩:=by
        rw[ma,mS];congr 1
        refine sC rfl fun χ _=>?_
        dsimp[u,v]
        have s:=Rm (by positivity:0<=(q:R)/(φ q))
        linear_combination -s*(‖∑m∈Io M0 (M0+N_M),a m*χ (m:Zm q)‖ *
          ‖∑k∈Io K1 K2,b k*χ (k:Zm q)‖)
 have B:(∑p∈S,u p^2) <=
   4*((D2:R)^2+N_M) * ∑m∈Io M0 (M0+N_M),‖a m‖^2:=by
  have h:=B71 D d M0 (M0+N_M) a
  rwa [N.add_sub_cancel_left] at h
 have E:=B71 D d K1 K2 b
 calc _<=(D1:R)⁻¹*(rt (∑p∈S,u p^2)*rt (∑p∈S,v p^2)):=
       A.trans (mL (B67 S u v) (by positivity))
   _<=(D1:R)⁻¹ *
         (rt (4*(((D2:R)^2+N_M) * ∑m∈Io M0 (M0+N_M),‖a m‖^2)) *
           rt (4*(((D2:R)^2+(K2-K1:N)) * ∑k∈Io K1 K2,‖b k‖^2))):=
       mL (mM (Rs (by linarith))
         (Rs (by linarith)) (SN _) (SN _))
         (by positivity)
   _=_:=by
       rw[RM (by norm_num:(0:R)<=4),
         RM (by norm_num:(0:R)<=4),
         show rt 4=2 by rw[show(4:R)=2^2 by norm_num,sS (by norm_num)]]
       ring
lemma B73{D1 D2:N}(d:1<=D1)
  (O:D1<=D2)(l M0 K1 K2 X:N)(a b:N->C):
  (∑q∈Ik D1 D2,(((φ q):R)⁻¹) *
   ∑χ∈(Fu:Fs (Dc C q)).filter Pr,
    ‖B61 a b M0 (2^l) K1 K2 X χ‖) <=
   (4*((l:R)+1)/(D1:R)) *
    rt (((D2:R)^2+(2^l:N)) * ∑m∈Io M0 (M0+2^l),‖a m‖^2) *
    rt (((D2:R)^2+(K2-K1:N)) * ∑k∈Io K1 K2,‖b k‖^2):=by
 induction l generalizing M0 K1 K2 with
 | zero =>
  simp only[PZ,cZ,zA,mO,cO]
  let K₂':N:=min K2 (X/(M0+1))
  have T:∀{q:N} (χ:Dc C q),
    B61 a b M0 1 K1 K2 X χ =
     ∑m∈Io M0 (M0+1),∑k∈Io K1 K₂',
      a m*b k*χ ((m*k:N):Zm q):=fun {q} χ=>by
   rw[B64 a b χ (ML K2 (X/(M0+1)))
    fun m hm k hk hmk=>le_min (moI.mp hk).2
     ((nl (sP M0)).mpr
      ((mc (M0+1) k) ▸ (mu k (moI.mp hm).1).trans hmk))]
   exact B63 a b χ fun m hm k hk =>
    (mu k (moI.mp hm).2).trans
     ((mc k (M0+1)) ▸ (nl (sP M0)).mp
      ((moI.mp hk).2.trans (mr _ _)))
  simp_rw [T]
  refine(B72 d O M0 1 K1 K₂' a b).trans ?_
  simp only[cO]
  refine mL (Rs (mM
   (by gcongr;exact ML _ _)
   (FS (ir (ML _ _))
    fun _ _ _=>sQ _)
   (sN fun _ _=>sQ _) (by positivity))) (by positivity)
 | succ l ih =>
  let M_mid:N:=M0+2^l;let K_mid:N:=min K2 (max K1 (X/M_mid))
  have P:M_mid+2^l=M0+2^(l+1):=by dsimp[M_mid];ring
  let psum (f:(q:N)->Dc C q->R):R:=
   ∑q∈Ik D1 D2,(((φ q):R)⁻¹) *
    ∑χ∈(Fu:Fs (Dc C q)).filter Pr,f q χ
  have t:psum (fun _ χ=>‖B61 a b M0 (2^(l+1)) K1 K2 X χ‖) <=
    psum (fun q χ=>‖∑m∈Io M0 (M0+2^l),∑k∈Io K1 K_mid,
     a m*b k*χ ((m*k:N):Zm q)‖) +
    psum (fun _ χ=>‖B61 a b M0 (2^l) K_mid K2 X χ‖) +
    psum (fun _ χ=>‖B61 a b M_mid (2^l) K1 K_mid X χ‖):=by
   dsimp[psum]
   rw[<-fs,<-fs]
   refine sL fun q _=>?_
   rw[<-md,<-md,<-fs,<-fs]
   refine mL (sL fun χ _=>?_) (by positivity)
   rw[B65]
   exact(NL _ _).trans (aL (NL _ _) lr)
  let A1:R:=∑m∈Io M0 M_mid,‖a m‖^2
  let A2:R:=∑m∈Io M_mid (M_mid+2^l),‖a m‖^2
  let A:R:=∑m∈Io M0 (M0+2^(l+1)),‖a m‖^2
  have e:A1+A2=A:=by
   dsimp[A1,A2,A]
   rw[<-sU (fi lr),
    io (LR M0 _) (LR M_mid _),P]
  have n:0<=A1:=sN fun _ _=>sQ _
  have I:0<=A2:=sN fun _ _=>sQ _
  let B1:R:=∑k∈Io K1 K_mid,‖b k‖^2
  let B2:R:=∑k∈Io K_mid K2,‖b k‖^2
  let B:R:=∑k∈Io K1 K2,‖b k‖^2
  have W:B1+B2<=B:=by
   by_cases K:K1<=K2
   · dsimp[B1,B2,B]
     rw[<-sU (fi lr),
      io (le_min K (LL _ _)) (ML _ _)]
   · have M:K_mid=K2:=min_eq_left ((not_le.mp K).le.trans (LL _ _))
     dsimp[B1,B2,B]
     rw[M,IE fun hlt=>K hlt.le,IE (nt.mpr lr)];simp
  have F:0<=B1:=sN fun _ _=>sQ _
  have J:0<=B2:=sN fun _ _=>sQ _
  let WM:R:=(D2:R)^2+(2^(l+1):N);let WK:R:=(D2:R)^2+(K2-K1:N)
  have D:0<=WM:=by dsimp[WM];positivity
  have H:0<=WK:=by dsimp[WK];positivity
  have G:(D2:R)^2+(2^l:N)<=WM:=by
   have:((2^l:N):R)<=(2^(l+1):N):=
    cL.mpr (NP tP (NS l))
   dsimp[WM];linarith
  have L:(D2:R)^2+(K_mid-K1:N)<=WK:=by
   have:((K_mid-K1:N):R)<=(K2-K1:N):=
    cL.mpr (N.sub_le_sub_right (ML _ _) K1)
   dsimp[WK];linarith
  have Q:(D2:R)^2+(K2-K_mid:N)<=WK:=by
   dsimp[WK]
   by_cases K:K1<=K2
   · have:((K2-K_mid:N):R)<=(K2-K1:N):=
      cL.mpr (N.sub_le_sub_left (le_min K (LL _ _)) K2)
     linarith
   · have M:K_mid=K2:=min_eq_left ((not_le.mp K).le.trans (LL _ _))
     rw[M,N.sub_self,cZ];linarith[cN (α:=R) (K2-K1)]
  have U:(4/(D1:R))*rt (((D2:R)^2+(2^l:N))*A1) *
    rt (((D2:R)^2+(K_mid-K1:N))*B1) <=
    (4/(D1:R))*rt (WM*A)*rt (WK*B):=by
   rw[ma,ma]
   exact mL
    (B66 G (by linarith) n D
     L (by linarith) F H) (by positivity)
  have c:rt (WM*A1)*rt (WK*B2) +
     rt (WM*A2)*rt (WK*B1)<=rt (WM*A)*rt (WK*B):=by
   have E:=B67 (Fu:Fs (FF 2))
    ![rt (WM*A1),rt (WM*A2)] ![rt (WK*B2),rt (WK*B1)]
   simp only[FF.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at E
   rw[Sq (mN D n),Sq (mN D I),
    Sq (mN H J),Sq (mN H F),
    <-md,<-md,e] at E
   exact E.trans (mL
    (Rs (mL (by linarith) H)) (SN _))
  have S:(4*((l:R)+1)/(D1:R)) *
    rt (((D2:R)^2+(2^l:N))*A1) *
     rt (((D2:R)^2+(K2-K_mid:N))*B2) +
    (4*((l:R)+1)/(D1:R))*rt (((D2:R)^2+(2^l:N))*A2) *
     rt (((D2:R)^2+(K_mid-K1:N))*B1) <=
    (4*((l:R)+1)/(D1:R))*rt (WM*A)*rt (WK*B):=by
   have V:=B66 G lr n D Q lr J H
   have E:=B66 G lr I D L lr F H
   rw[ma,ma,<-md,ma]
   exact mL ((aL V E).trans c) (by positivity)
  refine(t.trans (aL (aL
   (B72 d O M0 (2^l) K1 K_mid a b) (ih M0 K_mid K2))
   (ih M_mid K1 K_mid))).trans ?_
  rw[aA]
  refine(aL U S).trans_eq ?_
  dsimp[WM,WK,A,B];rw[cA,cO];ring
lemma B74{D1 D2:N}(D:1<=D1)
  (d:D1<=D2){N_M:N}(n:1<=N_M)(M0 K1 K2 X:N)(a b:N->C):
  (∑q∈Ik D1 D2,(((φ q):R)⁻¹) *
   ∑χ∈(Fu:Fs (Dc C q)).filter Pr,
    ‖B61 a b M0 N_M K1 K2 X χ‖) <=
   (4*((Nl 2 N_M:R)+2)/(D1:R)) *
    rt (((D2:R)^2+(2*N_M:N)) * ∑m∈Io M0 (M0+N_M),‖a m‖^2) *
    rt (((D2:R)^2+(K2-K1:N)) * ∑k∈Io K1 K2,‖b k‖^2):=by
 let l:N:=Nl 2 N_M+1
 have H:N_M<2^l:=ns OT N_M
 have L:2^l<=2*N_M:=by
  dsimp[l];rw[PS,mc]
  exact Mt 2 (pS 2 (N.pos_iff_ne_zero.mp n))
 have s:Io M0 (M0+2^l)=Io M0 (M0+N_M) ∪ Io (M0+N_M) (M0+2^l):=
  (io (LR M0 N_M) (Nad H.le M0)).symm
 let a':N->C:=fun m=>if m<=M0+N_M then a m else 0
 have A:∀{q:N} (χ:Dc C q),
   B61 a b M0 N_M K1 K2 X χ =
    B61 a' b M0 (2^l) K1 K2 X χ:=fun {q} χ=>by
  simp only[B62]
  rw[s,sU (fi lr)]
  have r:(∑m∈Io (M0+N_M) (M0+2^l),
    ∑k∈(Io K1 K2).filter (fun k=>m*k<=X),
     a' m*b k*χ ((m*k:N):Zm q))=0:=
   sZ fun m hm=>sZ fun _ _=>by simp[a',not_le.mpr (moI.mp hm).1]
  rw[r,AZ]
  exact sC rfl fun m hm=>sC rfl fun _ _=>by simp[a',(moI.mp hm).2]
 have B:(∑m∈Io M0 (M0+2^l),‖a' m‖^2) = ∑m∈Io M0 (M0+N_M),‖a m‖^2:=by
  rw[s,sU (fi lr)]
  have r:(∑m∈Io (M0+N_M) (M0+2^l),‖a' m‖^2)=0:=
   sZ fun m hm=>by simp[a',not_le.mpr (moI.mp hm).1]
  rw[r,AZ];exact sC rfl fun m hm=>by simp[a',(moI.mp hm).2]
 simp_rw [A]
 refine(B73 D d l M0 K1 K2 X a' b).trans ?_
 rw[B,show((l:R)+1)=(Nl 2 N_M:R)+2 by dsimp[l];push_cast;ring]
 refine mR (mL (Rs
  (mR (by gcongr) (sN fun _ _=>sQ _)))
  (by positivity)) (SN _)
def B75(j:N):N:=if j=0 then 0 else 2^(j-1)
lemma B76(j:N):B75 j=if j=0 then 0 else 2^(j-1):=by rfl
@[simp] lemma B77:B75 0=0:=by rfl
@[simp]
lemma B78(j:N):B75 (j+1)=2^j:=by
 simp[B76]
lemma B79:Monotone B75:=
 monotone_nat_of_le_succ fun j=>by
  rcases j with _ | j
  · simp
  · simp only[B78];exact NP tP (NS j)
lemma B80(j:N):B75 (j+1)-B75 j<=2^j:=by
 simpa only[B78] using Nsu (B75 (j+1)) (B75 j)
lemma B81{j k:N}
  (hk:k∈Io (B75 j) (B75 (j+1))):2^j<=2*k:=by
 have l:=(moI.mp hk).1
 rcases j with _ | j
 · simp at l;omega
 · rw[B78] at l;rw[pow_succ'];omega
lemma B82(L:N):
  (rg (L+1)).biUnion (fun j=>Io (B75 j) (B75 (j+1))) =
   Io 0 (2^L):=by
 induction L with
 | zero => simp[range_one]
 | succ L ih =>
  rw[range_add_one,biUnion_insert,ih,uC,B78,B78]
  exact io (zL _) (NP tP (NS L))
lemma B83(L:N):
  ((rg (L+1):Fs N):ST N).PairwiseDisjoint
   (fun j=>Io (B75 j) (B75 (j+1))):=by
 intro i _ j _ hij;dsimp[oF]
 rcases lt_or_gt_of_ne hij with hlt | hgt
 · exact fi (B79 hlt)
 · exact(fi (B79 hgt)).symm
lemma B84(M0 L:N):
  (rg (L+1)).biUnion (fun i=>Io (2^i*M0) (2^(i+1)*M0)) =
   Io M0 (2^(L+1)*M0):=by
 induction L with
 | zero => simp[range_one]
 | succ L ih =>
  rw[range_add_one,biUnion_insert,ih,uC]
  exact io (Le M0 (pP tP (L+1)))
   (mu M0 (NP tP (NS (L+1))))
lemma B85(M0 L:N):
  ((rg (L+1):Fs N):ST N).PairwiseDisjoint
   (fun i=>Io (2^i*M0) (2^(i+1)*M0)):=by
 intro i _ j _ hij;dsimp[oF]
 rcases lt_or_gt_of_ne hij with hlt | hgt
 · exact fi (mu M0 (NP tP hlt))
 · exact(fi
    (mu M0 (NP tP hgt))).symm
lemma B86{NN M_min q:N}
  (J:1<=M_min)(α β:N->C)(l:∀m,m<=M_min->α m=0)
  (χ:Dc C q):
  ‖∑m∈Ik 1 NN,∑k∈(Ik 1 NN).filter (fun k=>m*k<=NN),
   α m*β k*χ ((m*k:N):Zm q)‖ <=
   ∑i∈rg (Nl 2 NN+1),∑j∈rg (Nl 2 NN+2),
    ‖B61 α β (2^i*M_min) (2^i*M_min)
     (B75 j) (B75 (j+1)) NN χ‖:=by
 let L_N:N:=Nl 2 NN+1
 have D:NN<2^L_N:=ns OT NN
 have e:(∑m∈Ik 1 NN,∑k∈(Ik 1 NN).filter (fun k=>m*k<=NN),
   α m*β k*χ ((m*k:N):Zm q)) =
   ∑m∈Io M_min (2^L_N*M_min),∑k∈(Io 0 (2^L_N)).filter (fun k=>m*k<=NN),
    α m*β k*χ ((m*k:N):Zm q):=by
  have I:∀m∈Ik 1 NN,
    (∑k∈(Ik 1 NN).filter (fun k=>m*k<=NN),α m*β k*χ ((m*k:N):Zm q)) =
    ∑k∈(Io 0 (2^L_N)).filter (fun k=>m*k<=NN),
     α m*β k*χ ((m*k:N):Zm q):=fun m hm=>by
   have L:1<= m:=(mcI.mp hm).1
   congr 1;ext k;simp only[mF,mcI,moI]
   exact⟨fun ⟨⟨P,n⟩,M⟩=>⟨⟨by omega,n.trans D.le⟩,M⟩,
    fun ⟨⟨O,_⟩,M⟩=>⟨⟨by omega,(Le k L).trans M⟩,M⟩⟩
  rw[sC rfl I]
  let g:N->C:=fun m=>∑k∈(Io 0 (2^L_N)).filter (fun k=>m*k<=NN),
   α m*β k*χ ((m*k:N):Zm q)
  have H:∀m,(m<=M_min∨NN< m)->g m=0:=fun m hm=>by
   rcases hm with hle | hgt
   · exact sZ fun k _=>by rw[l m hle,zero_mul,zero_mul]
   · refine sZ fun k hk=>?_
     rcases mF.mp hk with ⟨K,M⟩
     have:=(NR m (moI.mp K).1).trans M;omega
  symm
  calc (∑m∈Io M_min (2^L_N*M_min),g m)
      = ∑m∈(Io M_min (2^L_N*M_min)).filter (fun m=>m<=NN),g m:=by
        rw[sF]
        exact sC rfl fun m _=>by
          split_ifs with h <;> [rfl;exact H m (oi (not_le.mp h))]
    _ = ∑m∈(Ik 1 NN).filter (fun m=>M_min< m),g m:=by
        congr 1;ext m;simp only[mF,moI,mcI]
        have F:NN<=2^L_N*M_min:=D.le.trans (NR _ J)
        exact⟨fun ⟨⟨B,_⟩,A⟩=>⟨⟨by omega,A⟩,B⟩,
          fun ⟨⟨_,A⟩,B⟩=>⟨⟨B,A.trans F⟩,A⟩⟩
    _ = ∑m∈Ik 1 NN,g m:=by
        rw[sF]
        exact sC rfl fun m _=>by
          split_ifs with h <;> [rfl;exact(H m (Oi (nt.mp h))).symm]
 rw[e,(B84 M_min (Nl 2 NN)).symm,
  fu (B85 M_min (Nl 2 NN))]
 refine(nL _ _).trans (sL fun i _=>?_)
 have b:=(B82 L_N).symm
 have G:=B83 L_N
 have E:(∑m∈Io (2^i*M_min) (2^(i+1)*M_min),
   ∑k∈(Io 0 (2^L_N)).filter (fun k=>m*k<=NN),
    α m*β k*χ ((m*k:N):Zm q)) =
   ∑j∈rg (L_N+1),
    B61 α β (2^i*M_min) (2^i*M_min)
     (B75 j) (B75 (j+1)) NN χ:=by
  rw[show 2^(i+1)*M_min=2^i*M_min+2^i*M_min by ring]
  have s:∀m∈Io (2^i*M_min) (2^i*M_min+2^i*M_min),
    (∑k∈(Io 0 (2^L_N)).filter (fun k=>m*k<=NN),
     α m*β k*χ ((m*k:N):Zm q)) =
    ∑j∈rg (L_N+1),
     ∑k∈(Io (B75 j) (B75 (j+1))).filter (fun k=>m*k<=NN),
      α m*β k*χ ((m*k:N):Zm q):=fun m _=>by
   rw[b,filter_biUnion]
   exact fu fun j1 hj₁ j2 hj₂ hne =>
    (G hj₁ hj₂ hne).mono (fS _ _) (fS _ _)
  rw[sC rfl s,sc];rfl
 rw[E];exact nL _ _
end LargeSieve
end
section
namespace ArithmeticFunction
lemma B87(f g:Af R)(n:N):
  (f-g) n=f n-g n:=rfl
def B88 (V:R):Af R:=
 ⟨fun n=>if (n:R)<=V then (Am n:R) else 0,by simp⟩
@[simp]
lemma B89(V:R)(n:N):
  B88 V n=if (n:R)<=V then (Am n:R) else 0:=by
 rfl
def B90 (U:R):Af R:=
 ⟨fun n=>if (n:R)<=U then vM n else 0,by simp⟩
@[simp]
lemma B91(U:R)(n:N):
  B90 U n=if (n:R)<=U then vM n else 0:=by
 rfl
def moebiusRem (V:R):Af R:=
 (Am:Af R)-B88 V
lemma B92(V:R):
  moebiusRem V=(Am:Af R)-B88 V:=by
 rfl
@[simp]
lemma B93(V:R)(n:N):
  moebiusRem V n=if V<(n:R) then (Am n:R) else 0:=by
 rw[B92,B87,intCoe_apply,B89]
 split_ifs with h1 h2
 · linarith
 · exact su _
 · exact SZ _
 · linarith
def B94 (U:R):Af R:=
 vM-B90 U
lemma B95(U:R):
  B94 U=vM-B90 U:=by
 rfl
@[simp]
lemma B96(U:R)(n:N):
  B94 U n=if U<(n:R) then vM n else 0:=by
 rw[B95,B87,B91]
 split_ifs with h1 h2
 · linarith
 · exact su _
 · exact SZ _
 · linarith
def B97 (U V:R):Af R:=
 B88 V*B90 U
lemma B98(U V:R):
  B97 U V=B88 V*B90 U:=by
 rfl
@[simp]
lemma B99(U V:R)(d:N):
  B97 U V d =
   ∑x∈d.divisorsAntidiagonal,B88 V x.1*B90 U x.2:=by
 rfl
def B100 (V:R):Af R:=
 (Az:Af R)*moebiusRem V
lemma B101(V:R):
  B100 V=(Az:Af R)*moebiusRem V:=by
 rfl
@[simp]
lemma B102(V:R)(m:N):
  B100 V m = ∑d∈(dvs m).filter (fun d:N=>V<(d:R)),(Am d:R):=by
 rw[B101,Ac,sF]
 exact sC rfl fun d _=>B93 V d
lemma B103(V:R)(n:N):|B88 V n|<=1:=by
 rw[B89]
 split_ifs
 · exact_mod_cast Aa
 · simp
lemma B104(U:R)(n:N):0<=B90 U n:=by
 rw[B91]
 split_ifs
 · exact Av
 · exact lr
lemma B105(U:R)(n:N):
  B90 U n<=vM n:=by
 rw[B91]
 split_ifs
 · exact lr
 · exact Av
lemma B106(U V:R){d:N}(hd:1<=d):
  |B97 U V d|<=ln d:=by
 have D:d≠0:=nG hd
 rw[B99]
 calc
  |∑x∈d.divisorsAntidiagonal,B88 V x.1*B90 U x.2|
   <=∑x∈d.divisorsAntidiagonal,|B88 V x.1*B90 U x.2|:=
    Fa _ _
  _<=∑x∈d.divisorsAntidiagonal,vM x.2:=by
   refine sL fun x _=>?_
   rw[AB,Ab (B104 U x.2)]
   calc
    |B88 V x.1| *B90 U x.2
     <=1*vM x.2:=
      mM (B103 V x.1) (B105 U x.2)
       (B104 U x.2) zo
    _=vM x.2:=oM _
  _ = ∑r∈(dvs d),vM r:=by
   refine SB (fun x _=>x.2) ?_ ?_ ?_ (fun _ _=>rfl)
   · intro x hx
     exact Nme.mpr ⟨⟨x.1,by rw[<-(NA.mp hx).1,
      mc]⟩,D⟩
   · intro x1 hx₁ x2 hx₂ h
     have B:=(NA.mp hx₁).1
     have E:=(NA.mp hx₂).1
     have A:x2.2≠0:=N.right_ne_zero_of_mem_divisorsAntidiagonal hx₂
     ext
     · exact eR (pZ A)
        (by simpa[h] using B.trans E.symm)
     · exact h
   · intro r hr
     exact⟨(d/r,r),
      NA.mpr ⟨Dl (ND hr),D⟩,
      rfl⟩
  _=ln d:=vonMangoldt_sum
lemma B107(V:R)(m:N):
  |B100 V m|<=((dvs m).card:R):=by
 rw[B102]
 calc
  |∑d∈(dvs m).filter (fun d:N=>V<(d:R)),(Am d:R)|
   <=∑d∈(dvs m).filter (fun d:N=>V<(d:R)),|(Am d:R)|:=
    Fa _ _
  _<=∑_d∈(dvs m).filter (fun d:N=>V<(d:R)),(1:R):=
   sL fun d _=>by exact_mod_cast Aa
  _<=∑_d∈(dvs m),(1:R):=
   FS (fS _ _) fun _ _ _=>zo
  _=((dvs m).card:R):=by simp
lemma B108{V:R}{m:N}(hm:(m:R)<=V):
  B100 V m=0:=by
 rw[B102]
 refine sZ fun d hd=>?_
 rw[mF] at hd
 have D:(d:R)<=(m:R):=cL.mpr (N.divisor_le hd.1)
 linarith
open scoped Pointwise in
lemma B109(m n:N):
  (m*n).divisors.card<= (dvs m).card*(dvs n).card:=by
 rw[dm]
 exact card_mul_le
lemma B110{M:Type*} [Ad M]
  {X:R}(I:0<=X)(g:N->N->M):
  ∑n∈Ik 1 ⌊X⌋₊,∑x∈n.divisorsAntidiagonal,g x.1 x.2 =
   ∑d∈Ik 1 ⌊X⌋₊,∑k∈Ik 1 ⌊X/d⌋₊,g d k:=by
 rw[Su,Su]
 refine sum_nbij' (fun p=>⟨p.2.1,p.2.2⟩) (fun q=>⟨q.1*q.2,(q.1,q.2)⟩)
  ?_ ?_ ?_ ?_ ?_
 · rintro⟨n,d,k⟩ hp
   rw[MS,mcI,NA] at hp
   rcases hp with ⟨⟨_,G⟩,D,F⟩
   have A:0<d:=pZ (left_ne_zero_of_mul (D.symm ▸ F))
   have E:0<k:=pZ (right_ne_zero_of_mul (D.symm ▸ F))
   have L:d<= ⌊X⌋₊:=(D ▸ NR d E).trans G
   have K:k<= ⌊X/d⌋₊:=by
    refine lF ((Lf (cP.mpr A)).mpr ?_)
    calc
     (d:R)*(k:R)=(n:R):=by exact_mod_cast D
     _<=(⌊X⌋₊:R):=cL.mpr G
     _<=X:=fL I
   exact MS.mpr ⟨mcI.mpr ⟨A,L⟩,mcI.mpr ⟨E,K⟩⟩
 · rintro⟨d,k⟩ hq
   rw[MS,mcI,mcI] at hq
   rcases hq with ⟨⟨B,_⟩,O,K⟩
   have H:1<=d*k:=Nmu B O
   have J:d*k<= ⌊X⌋₊:=by
    refine lF ?_
    rw[cM]
    refine(Lf (cP.mpr B)).mp ?_
    exact(cL.mpr K).trans (fL (DN I (cN d)))
   exact MS.mpr ⟨mcI.mpr ⟨H,J⟩,
    NA.mpr ⟨rfl,nG H⟩⟩
 · rintro⟨n,d,k⟩ hp
   rw[MS,NA] at hp
   ext <;> simp[hp.2.1]
 · rintro⟨d,k⟩ _
   rfl
 · rintro⟨n,d,k⟩ _
   rfl
lemma B111(n:N):
  (dvs n).card=n.divisorsAntidiagonal.card:=by
 rw[<-N.map_div_left_divisors,card_map]
lemma B112{Y:R}(y:1<=Y):
  ∑k∈Ik 1 ⌊Y⌋₊,(k:R)⁻¹<=1+ln Y:=by
 have h:=harmonic_floor_le_one_add_log Y y
 simpa only[Ha,rc,ci,Rc] using h
lemma B113{Y:R}(A:1<=Y):
  ∑k∈Ik 1 ⌊Y⌋₊,((dvs k).card:R)<=Y*(1+ln Y):=by
 have y:0<=Y:=zo.trans A
 calc
  ∑k∈Ik 1 ⌊Y⌋₊,((dvs k).card:R)
   = ∑k∈Ik 1 ⌊Y⌋₊,∑_x∈k.divisorsAntidiagonal,(1:R):=by
   refine sC rfl fun k _=>?_
   rw[B111,SC,nM,mO]
  _ = ∑a∈Ik 1 ⌊Y⌋₊,∑_b∈Ik 1 ⌊Y/a⌋₊,(1:R):=
   B110 y (fun _ _=>(1:R))
  _ = ∑a∈Ik 1 ⌊Y⌋₊,(⌊Y/a⌋₊:R):=by
   refine sC rfl fun a _=>?_
   rw[SC,cI,Na,nM,mO]
  _<=∑a∈Ik 1 ⌊Y⌋₊,Y*(a:R)⁻¹:=by
   refine sL fun a _=>?_
   rw[<-dI]
   exact fL (DN y (cN a))
  _=Y * ∑a∈Ik 1 ⌊Y⌋₊,(a:R)⁻¹:=(mS _ _ _).symm
  _<=Y*(1+ln Y):=mL (B112 A) y
lemma B114{X:R}(B:1<=X):
  ∑n∈Ik 1 ⌊X⌋₊,(((dvs n).card:R)^2)<=X*(1+ln X)^3:=by
 have A:0<=X:=zo.trans B
 have L:0<=1+ln X:=by linarith[lN B]
 calc
  ∑n∈Ik 1 ⌊X⌋₊,(((dvs n).card:R)^2)
   = ∑n∈Ik 1 ⌊X⌋₊,∑_x∈n.divisorsAntidiagonal,((dvs n).card:R):=by
   refine sC rfl fun n _=>?_
   rw[sq,B111,SC,nM]
  _<=∑n∈Ik 1 ⌊X⌋₊,
     ∑x∈n.divisorsAntidiagonal,(x.1.divisors.card:R)*(x.2.divisors.card:R):=by
   refine sL fun n _=>sL fun x hx=>?_
   rw[<-(NA.mp hx).1,<-cM]
   exact cL.mpr (B109 x.1 x.2)
  _ = ∑d∈Ik 1 ⌊X⌋₊,
     ∑k∈Ik 1 ⌊X/d⌋₊,((dvs d).card:R)*((dvs k).card:R):=
   B110 A
    (fun d k=>((dvs d).card:R)*((dvs k).card:R))
  _ = ∑d∈Ik 1 ⌊X⌋₊,
     ((dvs d).card:R) * ∑k∈Ik 1 ⌊X/d⌋₊,((dvs k).card:R):=by
   refine sC rfl fun d _=>(mS _ _ _).symm
  _<=∑d∈Ik 1 ⌊X⌋₊,((dvs d).card:R)*((X/d)*(1+ln X)):=by
   refine sL fun d hd=>?_
   rw[mcI] at hd
   have E:0<(d:R):=cP.mpr hd.1
   have l:(d:R)<=X:=(cL.mpr hd.2).trans (fL A)
   have D:1<=X/d:=(OD E).mpr l
   have H:X/d<=X:=dS A (N.one_le_cast.mpr hd.1)
   have F:1+ln (X/d)<=1+ln X:=
    AT (lL (zO.trans_le D) H) 1
   refine mL ?_ (cN _)
   exact(B113 D).trans
    (mL F (zo.trans D))
  _=X*(1+ln X) * ∑d∈Ik 1 ⌊X⌋₊,((dvs d).card:R)*(d:R)⁻¹:=by
   rw[mS]
   refine sC rfl fun d _=>?_
   ring
  _=X*(1+ln X) *
     ∑d∈Ik 1 ⌊X⌋₊,∑x∈d.divisorsAntidiagonal,(x.1:R)⁻¹*(x.2:R)⁻¹:=by
   congr 1
   refine sC rfl fun d _=>?_
   calc
    ((dvs d).card:R)*(d:R)⁻¹
     = ∑_x∈d.divisorsAntidiagonal,(d:R)⁻¹:=by
     rw[B111,SC,nM]
    _ = ∑x∈d.divisorsAntidiagonal,(x.1:R)⁻¹*(x.2:R)⁻¹:=by
     refine sC rfl fun x hx=>?_
     rw[<-Mv,<-cM,(NA.mp hx).1]
  _=X*(1+ln X) *
     ∑u∈Ik 1 ⌊X⌋₊,∑v∈Ik 1 ⌊X/u⌋₊,(u:R)⁻¹*(v:R)⁻¹:=by
   rw[B110 A (fun u v=>(u:R)⁻¹*(v:R)⁻¹)]
  _<=X*(1+ln X) *
     ∑u∈Ik 1 ⌊X⌋₊,∑v∈Ik 1 ⌊X⌋₊,(u:R)⁻¹*(v:R)⁻¹:=by
   refine mL (sL fun u hu=>?_) (by positivity)
   rw[mcI] at hu
   have s:Ik 1 ⌊X/u⌋₊ ⊆ Ik 1 ⌊X⌋₊:=
    IR
     (N.floor_mono (dS A (N.one_le_cast.mpr hu.1)))
   exact FS s fun _ _ _=>by positivity
  _=X*(1+ln X)*(∑u∈Ik 1 ⌊X⌋₊,(u:R)⁻¹)^2:=by
   congr 1
   rw[sq,sM]
   exact sC rfl fun u _=>(mS _ _ _).symm
  _<=X*(1+ln X)*(1+ln X)^2:=by
   refine mL ?_ (by positivity)
   exact pL (sN fun _ _=>by positivity)
    (B112 B) 2
  _=X*(1+ln X)^3:=by ring
lemma B115(U V:R):
  vM =
   B90 U-B97 U V*(Az:Af R) +
    B88 V*Al+B100 V*B94 U:=by
 have H:(Az:Af R)*(Am:Af R)=1:=
  coe_zeta_mul_coe_moebius
 have l:vM*(Az:Af R)=Al:=
  vonMangoldt_mul_zeta
 rw[B98,B101,B92,B95]
 linear_combination -(vM-B90 U)*H+B88 V*l
section Summatory
variable {E:Type*} [AddCommGroup E] [Module R E]
end Summatory
end ArithmeticFunction
end
section
namespace Nat
variable {M:Type*} [Ad M]
end Nat
namespace Int
variable {n:Z}
end Int
namespace TauCeti
open Finset
variable {NN:N} [NZ NN]
end TauCeti
namespace Nat
open Finset
end Nat
end
section
open Finset
namespace ArithmeticFunction
lemma B116{U V b:N}(hb:U*V<b):
  B97 (U:R) (V:R) b=0:=by
 rw[B99]
 refine sZ fun x hx=>?_
 have H:x.1*x.2=b:=(NA.mp hx).1
 rcases eN x.1 0 with h1 | h1
 · simp[h1]
 rcases eN x.2 0 with h2 | h2
 · simp[h2]
 rw[B89,B91]
 split_ifs with hx1 hx2
 · exfalso
   have X:x.1<=V:=cL.mp hx1
   have A:x.2<=U:=cL.mp hx2
   exact hb.not_ge (H ▸ mc U V ▸ NM X A)
 · exact mul_zero _
 · exact zero_mul _
 · exact zero_mul _
lemma B117(U V:R)(b:N):
  |B97 U V b|<=ln b:=by
 rcases eN b 0 with rfl | hb0
 · simp
 · exact B106 U V (pZ hb0)
lemma B118(f g:Af R)(NN:N){q:N}
  (χ:Dc C q):
  (∑n∈Ik 1 NN,(((f*g) n:R):C)*χ (n:Zm q)) =
   ∑a∈Ik 1 NN,(f a:C)*χ (a:Zm q) *
    ∑b∈Ik 1 (NN/a),(g b:C)*χ (b:Zm q):=by
 simp_rw [am,RS,sM,mS]
 rw[Su,Su]
 refine SB (fun ⟨_,ab⟩ _=>⟨ab.1,ab.2⟩) ?_ ?_ ?_ ?_
 · rintro⟨n,a,b⟩ h
   rcases MS.mp h with ⟨hn,G⟩
   dsimp at hn G ⊢
   rcases mcI.mp hn with ⟨L,I⟩
   have H:a*b=n:=(NA.mp G).1
   have D:0<a:=pZ fun h0=>by simp[h0] at H;omega
   have E:0<b:=pZ fun h0=>by simp[h0] at H;omega
   refine MS.mpr ⟨mcI.mpr ⟨D,(NR a E).trans
    (H.le.trans I)⟩,mcI.mpr ⟨E,?_⟩⟩
   rw[nl D,mc];exact H.le.trans I
 · rintro⟨n1,a1,b1⟩ h₁ ⟨n2,a2,b2⟩ h₂ e
   simp only[Sigma.mk.injEq] at e;rcases e with ⟨rfl,rfl⟩
   have p:a1*b1=n1:=(NA.mp (MS.mp h₁).2).1
   have P:a1*b1=n2:=(NA.mp (MS.mp h₂).2).1
   subst p P;rfl
 · rintro⟨a,b⟩ h
   rcases MS.mp h with ⟨ha,hb⟩
   rcases mcI.mp ha with ⟨F,_⟩
   rcases mcI.mp hb with ⟨K,B⟩
   have J:a*b<=NN:=by rw[nl F,mc] at B;exact B
   have A:1<=a*b:=Nmu F K
   exact⟨⟨a*b,(a,b)⟩,MS.mpr ⟨mcI.mpr ⟨A,J⟩,
    NA.mpr ⟨rfl,N.pos_iff_ne_zero.mp A⟩⟩,rfl⟩
 · rintro⟨n,a,b⟩ h
   have H:a*b=n:=(NA.mp (MS.mp h).2).1
   subst H;push_cast;rw[map_mul];ring
end ArithmeticFunction
namespace Nat
lemma B119{M:N}(B:1<=M):
  (∑m∈Ik 1 M,((dvs m).card:R)^2)<=(M:R)*(1+ln (2*(M:R)))^3:=by
 have A:(1:R)<=M:=N.one_le_cast.mpr B
 have H:(0:R)<M:=cP.mpr B
 have b:=Af.B114 A
 rw[NF] at b
 refine b.trans (mL (pL ?_ ?_ 3) (cN M))
 · linarith[lN A]
 · linarith[lL H (by linarith:(M:R)<=2*M)]
end Nat
namespace DirichletCharacter
lemma B120{M:Type*} [Ad M]
  {NN K:N}{f:N->M}(F:∀n,K<n->f n=0):
  ∑n∈Ik 1 NN,f n = ∑n∈Ik 1 (min NN K),f n:=
 (st (IR (ML _ _)) fun n hn hnot =>
  F n (by simp only[mcI] at hn hnot;omega)).symm
lemma B121{M:Type*} [Ad M]
  {NN K:N}{f:N->M}(F:∀n,n<=K->f n=0):
  ∑n∈Ik 1 NN,f n = ∑n∈Io K NN,f n:=
 (st (fun n hn=>by simp only[moI,mcI] at hn ⊢;omega) fun n hn hnot =>
  F n (by simp only[mcI,moI] at hn hnot;omega)).symm
def B122 (U V NN:N){q:N}(χ:Dc C q):C:=
 (∑a∈Ik 1 (min NN V),((Am a:Z):C)*χ (a:Zm q) *
   ∑m∈Ik 1 (NN/a),(ln m:C)*χ (m:Zm q)) -
  (∑b∈Ik 1 (min NN U),
   (Af.B97 (U:R) (V:R) b:C)*χ (b:Zm q) *
    ∑m∈Ik 1 (NN/b),χ (m:Zm q))
lemma B123(U V NN:N){q:N}(χ:Dc C q):
  B122 U V NN χ =
   (∑a∈Ik 1 (min NN V),((Am a:Z):C)*χ (a:Zm q) *
     ∑m∈Ik 1 (NN/a),(ln m:C)*χ (m:Zm q)) -
    (∑b∈Ik 1 (min NN U),
     (Af.B97 (U:R) (V:R) b:C)*χ (b:Zm q) *
      ∑m∈Ik 1 (NN/b),χ (m:Zm q)):=by rfl
lemma B124(U V NN:N){q:N}(χ:Dc C q):
  (∑n∈Ik 1 NN,(vM n:C)*χ (n:Zm q)) =
   (∑n∈Ik 1 (min NN U),(vM n:C)*χ (n:Zm q)) +
    B122 U V NN χ -
    (∑b∈Io U (min NN (U*V)),
     (Af.B97 (U:R) (V:R) b:C)*χ (b:Zm q) *
      ∑m∈Ik 1 (NN/b),χ (m:Zm q)) +
    (∑m∈Io V NN,∑r∈(Io U NN).filter (fun r=>m*r<=NN),
     (Af.B100 (V:R) m:C) *
      (vM r:C)*χ ((m*r:N):Zm q)):=by
 have p:∀n∈Ik 1 NN,(vM n:C)*χ (n:Zm q) =
   (Af.B90 (U:R) n:C)*χ (n:Zm q) +
   (((Af.B88 (V:R)*Al) n:R):C) *
    χ (n:Zm q) -
   (((Af.B97 (U:R) (V:R) *
    (Az:Af R)) n:R):C)*χ (n:Zm q) +
   (((Af.B100 (V:R) *
    Af.B94 (U:R)) n:R):C)*χ (n:Zm q):=fun n _=>by
  have D:=DFunLike.congr_fun
   (Af.B115 (U:R) (V:R)) n
  simp only[ay,Af.B87] at D
  rw[D];push_cast;ring
 rw[sC rfl p,fs,SD,
  fs]
 have t:(∑n∈Ik 1 NN,
   (Af.B90 (U:R) n:C)*χ (n:Zm q)) =
   ∑n∈Ik 1 (min NN U),(vM n:C)*χ (n:Zm q):=by
  rw[B120 (K:=U) fun n hn=>by
   simp[Af.B91,cL,not_le.mpr hn]]
  exact sC rfl fun n hn=>by
   simp[Af.B91,cL,
    (mcI.mp hn).2.trans (mr _ _)]
 have T:(∑n∈Ik 1 NN,
   (((Af.B88 (V:R)*Al) n:R):C) *
    χ (n:Zm q)) =
   ∑a∈Ik 1 (min NN V),((Am a:Z):C)*χ (a:Zm q) *
    ∑m∈Ik 1 (NN/a),(ln m:C)*χ (m:Zm q):=by
  rw[Af.B118,
   B120 (K:=V) fun a ha=>by
    simp[Af.B89,cL,not_le.mpr ha]]
  exact sC rfl fun a ha=>by
   simp[Af.B89,cL,
    (mcI.mp ha).2.trans (mr _ _),LA]
 have F:(∑n∈Ik 1 NN,
   (((Af.B97 (U:R) (V:R) *
    (Az:Af R)) n:R):C)*χ (n:Zm q)) =
   (∑b∈Ik 1 (min NN U),
    (Af.B97 (U:R) (V:R) b:C)*χ (b:Zm q) *
     ∑m∈Ik 1 (NN/b),χ (m:Zm q)) +
   (∑b∈Io U (min NN (U*V)),
    (Af.B97 (U:R) (V:R) b:C)*χ (b:Zm q) *
     ∑m∈Ik 1 (NN/b),χ (m:Zm q)):=by
  rw[Af.B118]
  have z:∀b∈Ik 1 NN,
    (∑m∈Ik 1 (NN/b),
     (((Az:Af R) m:R):C)*χ (m:Zm q)) =
    ∑m∈Ik 1 (NN/b),χ (m:Zm q):=fun _ _ =>
   sC rfl fun m hm=>by
    simp[ZA,nG (mcI.mp hm).1]
  rw[sC rfl fun a ha=>by rw[z a ha],
   B120 (K:=U*V) fun b hb=>by
    rw[Af.B116 hb];simp]
  by_cases v:V=0
  · subst v
    rw[mul_zero,_root_.min_zero,Icc_eq_empty_of_lt Nz,
     IE (N.not_lt_zero U),sE,AZ]
    symm
    refine sZ fun b hb=>?_
    rw[Af.B116
     (by have:=(mcI.mp hb).1;omega:U*0<b)];simp
  · have s:Ik 1 (min NN (U*V))=Ik 1 (min NN U) ∪ Io (min NN U) (min NN (U*V)):=by
     have:=min_le_min_left NN (NR U (pZ v))
     ext b;simp only[mcI,MU,moI];omega
    rw[s,sU (disjoint_left.mpr fun b B A=>by
     have:=(mcI.mp B).2;have:=(moI.mp A).1;omega)]
    refine congrArg₂ (· + ·) rfl (sC ?_ fun _ _=>rfl)
    ext b;simp only[moI];omega
 have G:(∑n∈Ik 1 NN,
   (((Af.B100 (V:R) *
    Af.B94 (U:R)) n:R):C)*χ (n:Zm q)) =
   ∑m∈Io V NN,∑r∈(Io U NN).filter (fun r=>m*r<=NN),
    (Af.B100 (V:R) m:C) *
     (vM r:C)*χ ((m*r:N):Zm q):=by
  rw[Af.B118,
   B121 (K:=V) fun m hm=>by
    rw[Af.B108 (cL.mpr hm)];simp]
  refine sC rfl fun m hm=>?_
  have H:0< m:=by have:=(moI.mp hm).1;omega
  rw[mS,B121 (K:=U) fun r hr=>by
   simp[Af.B96,nt.mpr (cL.mpr hr)]]
  have E:Io U (NN/m)=(Io U NN).filter (fun r=>m*r<=NN):=by
   ext r;simp only[moI,mF,nl H,mc r m]
   exact⟨fun ⟨B,A⟩=>⟨⟨B,(Le r H).trans A⟩,A⟩,
    fun ⟨⟨B,_⟩,A⟩=>⟨B,A⟩⟩
  rw[E]
  refine sC rfl fun r hr=>?_
  have u:(U:R)<r:=N.cast_lt.mpr (moI.mp (mF.mp hr).1).1
  rw[Af.B96,iP u,cM,map_mul];ring
 rw[t,T,F,G,B123];ring
end DirichletCharacter
end
section
open Finset DirichletCharacter ArithmeticFunction LargeSieve
namespace Chebyshev
def psM (x:R)(q:N)(a:Z):R:=
 ∑n∈(Io 0 ⌊x⌋₊).filter (fun n:N=>(n:Z) ≡ a [ZMOD q]),vM n
lemma B125(x:R)(q:N)(a:Z):
  psM x q a =
   ∑n∈(Io 0 ⌊x⌋₊).filter (fun n:N=>(n:Z) ≡ a [ZMOD q]),vM n:=by rfl
@[simp]
lemma B126(x:R)(q:N)(a:Z):
  psM x q a=psiMod q (a:Zm q) x:=by
 rw[B125,psiMod_def]
 refine sC (ext fun n=>?_) fun _ _=>rfl
 simp only[mF,<-zi,IC]
def thetaMod (q:N)(a:Zm q)(x:R):R:=
 ∑p∈(Io 0 ⌊x⌋₊).filter (fun p:N=>p.Prime∧((p:N):Zm q)=a),ln p
lemma thetaMod_def(q:N)(a:Zm q)(x:R):
  thetaMod q a x =
   ∑p∈(Io 0 ⌊x⌋₊).filter (fun p:N=>p.Prime∧((p:N):Zm q)=a),ln p:=by
 rfl
def thM (x:R)(q:N)(a:Z):R:=
 ∑p∈(Io 0 ⌊x⌋₊).filter (fun p:N=>p.Prime∧(p:Z) ≡ a [ZMOD q]),ln p
lemma thetaIntMod_def(x:R)(q:N)(a:Z):
  thM x q a =
   ∑p∈(Io 0 ⌊x⌋₊).filter (fun p:N=>p.Prime∧(p:Z) ≡ a [ZMOD q]),ln p:=by rfl
def psErr (x:R)(q:N):R:=
 ((((rg q).filter (·.Coprime q)).sup
  fun a:N=>TO |psM x q a-Cp x/(φ q)|:NNReal):R)
lemma B127(x:R)(q:N):psErr x q =
  ((((rg q).filter (·.Coprime q)).sup fun a:N =>
   TO |psM x q a-Cp x/(φ q)|:NNReal):R):=by rfl
def thErr (x:R)(q:N):R:=
 ((((rg q).filter (·.Coprime q)).sup
  fun a:N=>TO |thM x q a-ct x/(φ q)|:NNReal):R)
lemma mTD(x:R)(q:N):thErr x q =
  ((((rg q).filter (·.Coprime q)).sup fun a:N =>
   TO |thM x q a-ct x/(φ q)|:NNReal):R):=by rfl
@[simp] lemma B128 (x:R) (q:N):0<= psErr x q:=
 CG _
@[simp]
lemma tIM(x:R)(q:N)(a:Z):
  thM x q a=thetaMod q (a:Zm q) x:=by
 rw[thetaIntMod_def,thetaMod_def]
 refine sC (ext fun p=>?_) fun _ _=>rfl
 simp only[mF,<-zi,IC]
@[simp] lemma mTN (x:R) (q:N):0<= thErr x q:=
 CG _
lemma B129(x:R)(q:N){a b:Z}(A:a ≡ b [ZMOD q]):
  thM x q a=thM x q b:=by
 simp only[tIM,(zi a b q).mpr A]
lemma B130{q:N}(hq:1<=q){a:Z}(hc:Ie a (q:Z)):
  ∃r∈(rg q).filter (·.Coprime q),(r:Z) ≡ a [ZMOD q]:=by
 have B:(0:Z)<q:=cP.mpr hq
 let r:N:=(a % (q:Z)).toNat
 have A:(r:Z) ≡ a [ZMOD q]:=
  To (Z.emod_nonneg a B.ne') ▸ Z.mod_modEq a q
 refine⟨r,mF.mpr ⟨MR.mpr (by have:=Z.emod_lt_of_pos a B;omega),?_⟩,
  A⟩
 have D:((r:N):Zm q)=(a:Zm q):=by
  simpa using(zi (r:Z) a q).mpr A
 rw[<-Zi,D]
 rcases hc with ⟨u,v,U⟩
 have H:=congr_arg (Z.cast:Z->Zm q) U
 push_cast at H
 rw[Zm.natCast_self,mul_zero,AZ,mc] at H
 exact IsUnit.of_mul_eq_one (u:Zm q) H
lemma aTE(x:R){q:N}(hq:1<=q){a:Z}
  (hc:Ie a (q:Z)):
  |thM x q a-ct x/(φ q)|<= thErr x q:=by
 obtain⟨r,m,H⟩:=B130 hq hc
 rw[<-B129 x q H,mTD]
 have c:=Co.mpr (le_sup
  (f:=fun b:N=>TO |thM x q b-ct x/(φ q)|) m)
 rwa [Rco _ (aN _)] at c
lemma B131{x:R}{q a:N}(ha:a∈(rg q).filter (·.Coprime q)):
  |psM x q a-Cp x/(φ q)|<= psErr x q:=by
 rw[B127]
 have c:=Co.mpr (le_sup
  (f:=fun b:N=>TO |psM x q b-Cp x/(φ q)|) ha)
 rwa [Rco _ (aN _)] at c
lemma B132{x B:R}(b:0<=B){q:N}
  (h:∀a∈(rg q).filter (·.Coprime q),
   |psM x q a-Cp x/(φ q)|<=B):
  psErr x q<=B:=by
 rw[B127,<-Rco B b,Co]
 exact fsu fun a ha=>NLN (h a ha)
lemma B133{x B:R}(b:0<=B){q:N}
  (h:∀a∈(rg q).filter (·.Coprime q),
   |thM x q a-ct x/(φ q)|<=B):
  thErr x q<=B:=by
 rw[mTD,<-Rco B b,Co]
 exact fsu fun a ha=>NLN (h a ha)
lemma B134(x:R)(q:N)(a:Z):
  psM x q a-thM x q a =
   ∑n∈(Io 0 ⌊x⌋₊).filter (fun n:N=>¬ n.Prime∧(n:Z) ≡ a [ZMOD q]),vM n:=by
 rw[B125,thetaIntMod_def,sF,sF,sF,<-SD]
 refine sC rfl fun n _=>?_
 by_cases m:(n:Z) ≡ a [ZMOD q]
 · by_cases hp:n.Prime <;> simp[m,hp,AV]
 · simp[m]
lemma B135(x:R)(q:N)(a:Z):
  thM x q a<=psM x q a:=by
 rw[<-sn,B134]
 exact sN fun _ _=>Av
lemma B136(x:R)(q:N)(a:Z):
  psM x q a-thM x q a<=Cp x-ct x:=by
 rw[B134,Chebyshev.psi_sub_theta_eq_sum_not_prime]
 exact FS
  (fun n hn=>by simp only[mF] at hn ⊢;exact⟨hn.1,hn.2.1⟩)
  fun _ _ _=>Av
lemma B137{x:R}(hx:1<=x){q:N}(hq:1<=q):
  thErr x q<= psErr x q+4*rt x*ln x:=by
 have D:0<=ln x:=lN hx
 have A:=Chebyshev.psi_sub_theta_le hx
 have t:(1:R)<=(φ q):=N.one_le_cast.mpr (TP.mpr hq)
 refine B133 (AD (B128 x q) (by positivity)) fun a ha=>?_
 have B:=al.mp (B131 (x:=x) ha)
 have l:0<=psM x q a-thM x q a:=
  sn.mpr (B135 x q a)
 have H:=B136 x q a
 have E:=(dS (l.trans H) t).trans A
 have F:0<=(Cp x-ct x)/(φ q):=
  DN (l.trans H) (by positivity)
 rw[show thM x q a-ct x/(φ q) =
  (psM x q a-Cp x/(φ q))-(psM x q a-thM x q a) +
   (Cp x-ct x)/(φ q) by ring,al]
 have G:=H.trans A
 constructor <;> linarith
lemma B138{x:R}{K:N}(hx:3<=x)
  (k:(K:R)<=x):(Nl 2 K:R)<=2*ln x:=by
 have D:(1:R)/2<=ln 2:=by linarith[l9]
 rcases NE K with rfl | B
 · have:0<ln x:=lp (by linarith)
   simp only[N.log_zero_right,cZ];positivity
 have p:(2:R)^Nl 2 K<=x:=by
  have A:((2^Nl 2 K:N):R)<=K:=cL.mpr (pS 2 B.ne')
  rw[cp,Nc] at A;exact A.trans k
 have H:=lL (by positivity) p
 rw[lP] at H;nlinarith
lemma B139{w:R}(W:1<=w):
  ((⌊w^4⌋₊ + 1:N):R)<=2*w^4:=by
 push_cast
 linarith[fL (by positivity:0<=w^4),oP W (n:=4)]
lemma B140{x:R}(hx:3<=x):
  ((max ((⌊(x^(1/20:R))^4⌋₊ + 1)^2)
   (⌊x⌋₊ / (⌊(x^(1/20:R))^4⌋₊ + 1)):N):R) <=
   4*(x^(1/20:R))^16:=by
 let w:R:=x^(1/20:R)
 have W:1<=w:=Ro (by linarith) (by norm_num)
 have H:0<w:=by linarith
 have A:w^20=x:=by
  dsimp[w];rw[<-rnP,<-rM (by linarith)];norm_num
 have X:(⌊x⌋₊:R)<=w^20:=(fL (by linarith)).trans_eq A.symm
 let U:N:= ⌊w^4⌋₊ + 1
 have u:w^4<U:=by dsimp[U];push_cast;exact lO (w^4)
 have B:(U:R)<=2*w^4:=B139 W
 rw[N.cast_max,max_le_iff]
 refine⟨?_,?_⟩
 · have D:((U^2:N):R)<=4*w^8:=by push_cast;nlinarith[H]
   linarith[Po W (by decide:8<=16)]
 · have n:(⌊x⌋₊:R)/U<=w^16:=(di (by positivity)).mpr
    (calc (⌊x⌋₊:R)<=w^20:=X
     _=w^16*w^4:=by ring
     _<=w^16*U:=mL u.le (by positivity))
   exact(N.cast_div_le.trans n).trans (by linarith[show(0:R)<=w^16 by positivity])
lemma B141{x:R}(hx:3<=x):
  rt ((⌊x⌋₊:R) *
   (max ((⌊(x^(1/20:R))^4⌋₊ + 1)^2)
    (⌊x⌋₊ / (⌊(x^(1/20:R))^4⌋₊ + 1)):N)) <=
   2*x^(19/20:R):=by
 let w:R:=x^(1/20:R)
 have B:1<=w:=Ro (by linarith) (by norm_num)
 have A:w^20=x:=by
  dsimp[w];rw[<-rnP,<-rM (by linarith)];norm_num
 have W:w^19=x^(19/20:R):=by
  dsimp[w];rw[<-rnP,<-rM (by linarith)];norm_num
 have n:(⌊x⌋₊:R)<=w^20:=(fL (by linarith)).trans_eq A.symm
 rw[<-W]
 calc rt ((⌊x⌋₊:R) *
       (max ((⌊w^4⌋₊ + 1)^2) (⌊x⌋₊ / (⌊w^4⌋₊ + 1)):N))
    <=rt ((2*w^18)^2):=Rs
       ((mM n (B140 hx) (cN _)
         (by positivity)).trans_eq (by ring))
   _=2*w^18:=sS (by positivity)
   _<=2*w^19:=by linarith[Po B (by decide:18<=19)]
lemma B142{x:R}(hx:3<=x){Q0:N}(Q:(Q0:R)<=rt x):
  ((Nl 2 (max ((⌊(x^(1/20:R))^4⌋₊ + 1)^2)
   (⌊x⌋₊ / (⌊(x^(1/20:R))^4⌋₊ + 1)))+2:N):R) *
   (((Nl 2 ⌊x⌋₊ + 2:N):R)^2*((Nl 2 Q0+1:N):R)) <=
   288*(ln x)^4:=by
 let w:R:=x^(1/20:R)
 have F:1<=w:=Ro (by linarith) (by norm_num)
 have W:w^20=x:=by
  dsimp[w];rw[<-rnP,<-rM (by linarith)];norm_num
 have I:1<=ln x:=
  (Rle (by linarith)).mpr (exp_one_lt_three.le.trans hx)
 let M_star:N:=max ((⌊w^4⌋₊ + 1)^2) (⌊x⌋₊ / (⌊w^4⌋₊ + 1))
 have H:(M_star:R)<=4*x:=(B140 hx).trans
  (by linarith[Po F (by decide:16<=20),W])
 have D:((Nl 2 Q0+1:N):R)<=3*ln x:=by
  have q:(Q0:R)<=x:=Q.trans (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  push_cast;linarith[B138 hx q]
 have B:((Nl 2 ⌊x⌋₊ + 2:N):R)<=4*ln x:=by
  push_cast;linarith[B138 hx (fL (by linarith))]
 have A:((Nl 2 M_star+2:N):R)<=6*ln x:=by
  rcases NE M_star with h0 | hMs_pos
  · simp[h0];linarith
  have G:(1:R)/2<=ln 2:=by linarith[l9]
  have p:(2:R)^Nl 2 M_star<=4*x:=
   (by exact_mod_cast pS 2 hMs_pos.ne' :
     (2^Nl 2 M_star:R)<=M_star).trans H
  have l:=lL (by positivity) p
  rw[lP,lM (by norm_num) (by linarith),
   show(4:R)=(2:R)^2 by norm_num,lP] at l
  push_cast at l ⊢;nlinarith[RL]
 have s:((Nl 2 ⌊x⌋₊ + 2:N):R)^2<=16*(ln x)^2:=
  (pL (cN _) B 2).trans_eq (by ring)
 have E:((Nl 2 ⌊x⌋₊ + 2:N):R)^2*((Nl 2 Q0+1:N):R) <=
   48*(ln x)^3:=
  (mM s D (cN _) (by positivity)).trans_eq (by ring)
 exact(mM A E (by positivity) (by positivity)).trans_eq (by ring)
end Chebyshev
end
section
namespace Nat
section Supermultiplicative
lemma B143(a b:N):(φ a)*(φ b)<=(a*b).totient:=
 N.totient_super_multiplicative a b
end Supermultiplicative
section PartialSum
def B144 (NN:N):R:=
 ∑l∈Ik 1 NN,1/((φ l):R)
lemma B145(NN:N):
  B144 NN = ∑l∈Ik 1 NN,1/((φ l):R):=rfl
lemma B146(n:N):Ik 1 (n+1)=insert (n+1) (Ik 1 n):=by
 ext k;simp only[mcI,MI];omega
lemma B147:Monotone B144:=fun _ _ hmn =>
 FS (IR hmn) fun _ _ _=>by positivity
end PartialSum
section LandauBound
lemma B148{T:Fs N}(t:∀p∈T,p.Prime):
  (∏p∈T,p).primeFactors=T:=by
 classical
 induction T using fin with
 | empty => simp
 | @insert q S hq ih =>
  have Q:=t q (fm q S)
  have s:∀p∈S,p.Prime:=fun p hp=>t p (MM hp)
  have n:(∏p∈S,p)≠0:=PI.mpr fun p hp=>(s p hp).ne_zero
  rw[pI hq,N.primeFactors_mul Q.ne_zero n,Q.primeFactors,ih s]
  ext p;simp[MI]
lemma B149{T:Fs N}(t:∀p∈T,p.Prime):
  (∏p∈T,p).divisors.card=2^T.card:=by
 classical
 induction T using fin with
 | empty => simp
 | @insert q S hq ih =>
  have Q:=t q (fm q S)
  have s:∀p∈S,p.Prime:=fun p hp=>t p (MM hp)
  have c:NC q (∏p∈S,p):=pR fun p hp =>
   (CO Q (s p hp)).mpr fun h=>hq (h ▸ hp)
  rw[pI hq,c.card_divisors_mul,Q.divisors,
   card_pair Q.ne_one.symm,ih s,cm hq,pow_succ']
lemma B150{l:N}(hl:l≠0):
  (l:R)/((φ l):R)<=∑d∈(dvs l),((dvs d).card:R)/(d:R):=by
 classical
 have J:(l:R)/((φ l):R) =
   ∏p∈(pF l),(p:R)/((p:R)-1):=by
  have A:(((φ l) * ∏p∈(pF l),p:N):R) =
    ((l * ∏p∈(pF l),(p-1):N):R):=by
   exact_mod_cast(by simp[Nt]:
    (φ l) * ∏p∈(pF l),p=l * ∏p∈(pF l),(p-1))
  push_cast at A
  have r:((φ l):R) * ∏p∈(pF l),(p:R) =
    (l:R) * ∏p∈(pF l),((p:R)-1):=by
   rw[A];congr 1
   exact pC rfl fun p hp=>by
    rw[cS (pM hp).one_le,cO]
  have D:((φ l):R)≠0:=
   N.cast_ne_zero.mpr (TP.mpr (pZ hl)).ne'
  have L:(∏p∈(pF l),((p:R)-1))≠0:=
   PI.mpr fun p hp=>by
    have P:(2:R)<=(p:R):=by exact_mod_cast(pM hp).two_le
    linarith
  rw[pd,div_eq_div_iff D L];linarith
 have K:∏p∈(pF l),(p:R)/((p:R)-1) <=
   ∏p∈(pF l),(1+2/(p:R)):=by
  refine PR (fun p hp=>?_) (fun p hp=>?_)
  · have P:(2:R)<=(p:R):=by exact_mod_cast(pM hp).two_le
    exact DN (by positivity) (by linarith)
  · have P:(2:R)<=(p:R):=by exact_mod_cast(pM hp).two_le
    have H:(0:R)<(p:R):=by linarith
    rw[di (by linarith:0<(p:R)-1)]
    have m:(1+2/(p:R))*((p:R)-1)=(p:R)+((p:R)-2)/(p:R):=by
     field_simp [H.ne'];ring
    have n:0<=((p:R)-2)/(p:R):=DN (by linarith) H.le
    linarith
 have B:∏p∈(pF l),(1+2/(p:R)) =
   ∑T∈(pF l).powerset,((2:R)^T.card)/((∏p∈T,p:N):R):=by
  rw[prod_one_add]
  exact sC rfl fun T _=>by
   rw[pd,PC,cast_prod]
 let g:Fs N->N:=fun T=>∏p∈T,p
 have G:∀T∈(pF l).powerset,g T∈(dvs l):=fun T t =>
  Nme.mpr ⟨(Fp T (pF l) id
   (mem_powerset.mp t)).trans (PD l),hl⟩
 have F:SI g ((pF l).powerset:ST (Fs N)):=by
  intro T1 hT1 T2 hT₂ heq
  have M:=cG pF heq
  rwa [B148 fun p hp =>
     pM (mem_powerset.mp hT1 hp),
    B148 fun p hp =>
     pM (mem_powerset.mp hT₂ hp)] at M
 have E:∑T∈(pF l).powerset,((2:R)^T.card)/((g T:N):R) =
   ∑T∈(pF l).powerset,((g T).divisors.card:R)/((g T:N):R):=
  sC rfl fun T t=>by
   rw[B149 fun p hp =>
    pM (mem_powerset.mp t hp)]
   norm_cast
 have I:∑T∈(pF l).powerset,((g T).divisors.card:R)/((g T:N):R) <=
   ∑d∈(dvs l),((dvs d).card:R)/(d:R):=by
  rw[<-se (f:=fun d:N=>((dvs d).card:R)/(d:R)) F]
  refine FS ?_ fun _ _ _=>by positivity
  rintro d hd;obtain⟨T,t,rfl⟩:=mi.mp hd;exact G T t
 exact J.trans_le (K.trans (by rw[B,E];exact I))
lemma B151(NN:N){f g:N->R}
  (G:∀a,0<=f a)(I:∀b,0<=g b):
  ∑n∈Ik 1 NN,∑d∈(dvs n),f d*g (n/d) <=
   (∑a∈Ik 1 NN,f a)*(∑b∈Ik 1 NN,g b):=by
 let S:Fs (Σ _:N,N):=(Ik 1 NN).sigma fun n=>(dvs n)
 let ψ:(Σ _:N,N)->N × N:=fun p=>(p.2,p.1/p.2)
 have m:∀p∈S,ψ p∈Ik 1 NN ×ˢ Ik 1 NN:=by
  intro p hp
  simp only[S,MS,mcI,Nme] at hp
  obtain⟨⟨J,E⟩,⟨D,_⟩⟩:=hp
  have H:0<p.2:=po D (by omega)
  exact FM.mpr
   ⟨mcI.mpr ⟨H,(LD (by omega) D).trans E⟩,
    mcI.mpr ⟨DP (LD (by omega) D) H,
     (nd p.1 p.2).trans E⟩⟩
 have i:SI ψ (S:ST (Σ _:N,N)):=by
  intro p1 hp₁ p2 hp₂ heq
  have P:p1∈S:=hp₁;have B:p2∈S:=hp₂
  simp only[S,MS,Nme] at P B
  have A:p1.2=p2.2:=cG Prod.fst heq
  have hq:p1.1/p1.2=p2.1/p2.2:=cG Prod.snd heq
  have F:p1.1=p2.1:=by
   rw[<-Nm P.2.1,hq,A,Nm B.2.1]
  cases p1;cases p2;simp only at F A;subst F A;rfl
 calc ∑n∈Ik 1 NN,∑d∈(dvs n),f d*g (n/d)
     = ∑p∈S,f (ψ p).1*g (ψ p).2:=by rw[Su]
   _ = ∑q∈S.image ψ,f q.1*g q.2:=by rw[se i]
   _<=∑q∈Ik 1 NN ×ˢ Ik 1 NN,f q.1*g q.2:=by
       refine FS ?_ fun q _ _=>mN (G q.1) (I q.2)
       rintro q hq;obtain⟨p,hp,rfl⟩:=mi.mp hq;exact m p hp
   _=(∑a∈Ik 1 NN,f a)*(∑b∈Ik 1 NN,g b):=by
       rw[sum_product,sum_mul_sum]
lemma B152(NN:N):
  ∑a∈Ik 1 NN,1/((a:R)^2)<=2:=by
 rcases eN NN 0 with rfl | hN0
 · simp
 · have t:∀n:N,1<=n ->
     ∑a∈Ik 1 n,1/((a:R)^2)<=2-1/(n:R):=by
    intro n hn
    induction n,hn using Nle with
    | base => norm_num
    | succ r hr ihr =>
     rw[B146,St (by simp)]
     have H:(0:R)<(r:R):=cP.mpr hr
     have A:(0:R)<((r+1:N):R):=by positivity
     have B:1/(r:R)-1/((r+1:N):R) =
       1/((r:R)*((r+1:N):R)):=by push_cast;field_simp [H.ne'];ring
     have E:1/(((r+1:N):R)^2)<=1/(r:R)-1/((r+1:N):R):=by
      rw[B]
      exact OL (mP H A) (by push_cast;nlinarith)
     linarith
   have D:=t NN (N.one_le_iff_ne_zero.mpr hN0)
   have p:(0:R)<=1/(NN:R):=by positivity
   linarith
lemma B153(NN:N):
  ∑d∈Ik 1 NN,((dvs d).card:R)/((d:R)^2)<=4:=by
 have H:∑d∈Ik 1 NN,((dvs d).card:R)/((d:R)^2) =
   ∑d∈Ik 1 NN,∑a∈(dvs d),
    (1/((a:R)^2))*(1/(((d/a:N):R)^2)):=by
  refine sC rfl fun d _=>?_
  have A:∀a∈(dvs d),
    (1/((a:R)^2))*(1/(((d/a:N):R)^2))=1/((d:R)^2):=fun a ha=>by
   have m:(a:R)*((d/a:N):R)=(d:R):=by
    exact_mod_cast Nm (ND ha)
   calc (1/((a:R)^2))*(1/(((d/a:N):R)^2))
       = 1/(((a:R)*((d/a:N):R))^2):=by ring
     _=1/((d:R)^2):=by rw[m]
  rw[sC rfl A,SC,nM,mv]
 rw[H]
 have B:=B151 NN
  (f:=fun a=>1/((a:R)^2)) (g:=fun b=>1/((b:R)^2))
  (fun _=>by positivity) (fun _=>by positivity)
 have s:=B152 NN
 have n:0<=∑a∈Ik 1 NN,1/((a:R)^2):=
  sN fun _ _=>by positivity
 exact B.trans ((mM s s n (by norm_num)).trans_eq (by norm_num))
lemma B154{NN:N}(n:1<=NN):
  ∑m∈Ik 1 NN,1/(m:R)<=1+ln (NN:R):=by
 induction NN,n using Nle with
 | base => simp
 | succ k hk ih =>
  rw[B146,St (by simp)]
  have A:(0:R)<(k:R):=cP.mpr hk
  have H:(0:R)<((k+1:N):R):=by positivity
  have e:=ra (-(1/((k+1:N):R)))
  have B:(k:R)/((k+1:N):R) = -(1/((k+1:N):R))+1:=by
   push_cast;field_simp [H.ne'];ring
  rw[<-B] at e
  have l:=lL (_root_.div_pos A H) e
  rw[ld A.ne' H.ne',lE] at l
  linarith
lemma B155{NN:N}(n:1<=NN):
  B144 NN<=4*(1+ln (NN:R)):=by
 have F:B144 NN <=
   ∑l∈Ik 1 NN,
    ∑d∈(dvs l),(((dvs d).card:R)/((d:R)^2))*(1/(((l/d:N):R))):=by
  rw[B145]
  refine sL fun l hl=>?_
  have L:1<=l:=(mcI.mp hl).1
  have A:(0:R)<(l:R):=cP.mpr L
  have i:1/((φ l):R)=((l:R)/((φ l):R))/(l:R):=by
   field_simp [A.ne']
  rw[i]
  calc ((l:R)/((φ l):R))/(l:R)
     <=(∑d∈(dvs l),((dvs d).card:R)/(d:R))/(l:R):=
        dR (B150 (by omega)) A.le
    _ = ∑d∈(dvs l),(((dvs d).card:R)/(d:R))/(l:R):=by
        simp_rw [dI,sM]
    _ = ∑d∈(dvs l),
          (((dvs d).card:R)/((d:R)^2))*(1/(((l/d:N):R))):=by
        refine sC rfl fun d hd=>?_
        have H:=ND hd
        have B:=pD hd
        have D:(d:R)≠0:=N.cast_ne_zero.mpr B.ne'
        have q:((l/d:N):R)≠0:=
          N.cast_ne_zero.mpr (DP (LD L H) B).ne'
        have M:(d:R)*((l/d:N):R)=(l:R):=by
          exact_mod_cast Nm H
        rw[<-M];field_simp [D,q]
 have E:=B151 NN
  (f:=fun d=>((dvs d).card:R)/((d:R)^2)) (g:=fun m=>1/(m:R))
  (fun _=>by positivity) (fun _=>by positivity)
 exact F.trans (E.trans (mM (B153 NN)
  (B154 n) (sN fun _ _=>by positivity) (by norm_num)))
end LandauBound
end Nat
end
section
open Finset DirichletCharacter ArithmeticFunction
namespace LargeSieve
lemma B156{γ:N->C}{B:R}
  (l:∀M:N,1<=M->(∑m∈Ik 1 M,‖γ m‖^2)<=B*M)
  {a b W:N}(A:1<=W)(w:b<=W):
  (∑m∈Io a b,‖γ m‖^2)<=B*W:=
 (FS (fun _ hm=>mcI.mpr
  ⟨by have:=(moI.mp hm).1;omega,(moI.mp hm).2.trans w⟩)
  fun _ _ _=>sQ _).trans (l W A)
lemma B157{D W' W B S:R}(d:0<=D)(w:0<=W)(E:W'<=W)
  (b:0<=B)(s:0<=S)(A:S<=B*W):
  rt ((D^2+W')*S)<=rt B*(D*rt W+W):=by
 calc rt ((D^2+W')*S)
    <=rt ((D^2+W)*(B*W)):=
       Rs (mM (by linarith) A s (by positivity))
   _=rt B*rt (D^2*W+W^2):=by
       rw[show(D^2+W)*(B*W)=B*(D^2*W+W^2) by ring,RM b]
   _<=rt B*(D*rt W+W):=by
       refine mL ?_ (SN _)
       have a:rt (D^2*W+W^2) <=
           rt (D^2*W)+rt (W^2):=by
         simp only[rs]
         exact rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num)
           (by norm_num)
       exact a.trans_eq (by rw[RM (sQ D),sS d,sS w])
lemma B158{r u v X Y:R}(hr:r<=2)(U:0<=u)(hv:0<=v)
  (x:0<=X)(V:u*v<=2*X)(y:v<=2*Y):
  r*(rt u*v)<=4*rt (X*Y):=by
 rw[show rt u*v=rt ((u*v)*v) by
  rw[RM (mN U hv),RM U,ma,Rm hv]]
 have A:rt ((u*v)*v)<=2*rt (X*Y):=
  (Rs (mM V y hv (by positivity))).trans_eq
   (by rw[show(2*X)*(2*Y)=(2:R)^2*(X*Y) by ring,
     RM (by positivity),sS (by norm_num)])
 exact(mM hr A (SN _) (by norm_num)).trans_eq (by ring)
lemma B159{NN P0 Q0 M_min M_star:N}(P:1<=P0)
  (ha:1<=M_min)(α β:N->C){B_α B_β:R}(B:0<=B_α)(n:0<=B_β)
  (c:∀m,M_star< m->α m=0)(o:∀k,M_star<k->β k=0)
  (f:∀M:N,1<=M->(∑m∈Ik 1 M,‖α m‖^2)<=B_α*M)
  (v:∀K:N,1<=K->(∑k∈Ik 1 K,‖β k‖^2)<=B_β*K)
  (r i j:N):
  (∑d∈Io (2^r*P0) (min (2^(r+1)*P0) Q0),
   (((φ d):R)⁻¹) *
    ∑χ∈(Fu:Fs (Dc C d)).filter Pr,
     ‖B61 α β (2^i*M_min) (2^i*M_min)
      (B75 j) (B75 (j+1)) NN χ‖) <=
   64*((Nl 2 M_star+2:N):R)*rt (B_α*B_β) *
    ((NN:R)/P0+2*rt ((NN:R)*M_star)+(Q0:R)*rt NN):=by
 let D1:N:=2^r*P0;let D2:N:=min (2^(r+1)*P0) Q0
 by_cases e:D2<=D1
 · rw[IE (nt.mpr e),sE];positivity
 have l:D1<D2:=not_le.mp e
 have g:P0<=D1:=Le P0 (pP tP r)
 have L:1<=D1:=P.trans g
 have F:D2<=2*D1:=(ML _ _).trans (by dsimp[D1];ring_nf;exact lr)
 let M_i:N:=2^i*M_min;let W_j:N:=2^j
 have O:1<=M_i:=Nmu (pP tP i) ha
 have w:1<=W_j:=pP tP j
 by_cases a:∃m∈Io M_i (M_i+M_i),
   ∃k∈(Io (B75 j) (B75 (j+1))).filter (fun k=>m*k<=NN),
    α m≠0∧β k≠0
 · obtain⟨m0,hi,k0,hh,hj,hl⟩:=a
   rcases mF.mp hh with ⟨I,Y⟩
   have G:M_i< m0:=(moI.mp hi).1
   have S:m0<=M_star:=by by_contra hc;exact hj (c m0 (not_le.mp hc))
   have s:k0<=M_star:=by by_contra hc;exact hl (o k0 (not_le.mp hc))
   have E:M_i<=M_star:=G.le.trans S
   have T:W_j<=2*M_star:=
    (B81 I).trans (Mt 2 s)
   have V:M_i*W_j<=2*NN:=
    ((NM G.le (B81 I)).trans_eq
     (by ring:m0*(2*k0)=2*(m0*k0))).trans (Mt 2 Y)
   rw[show Io D1 D2=Ik (D1+1) D2 by ext d;simp only[moI,mcI];omega]
   refine(B74 (sP D1) l O M_i
    (B75 j) (B75 (j+1)) NN α β).trans ?_
   have ho:(Nl 2 M_i:R)+2<=((Nl 2 M_star+2:N):R):=by
    push_cast;exact_mod_cast ar (N.log_mono_right (b:=2) E) 2
   have u:(∑m∈Io M_i (M_i+M_i),‖α m‖^2)<=B_α*(2*(M_i:R)):=
    (B156 f (W:=2*M_i) (by omega) (by omega)).trans_eq
     (by push_cast;ring)
   have U:(∑k∈Io (B75 j) (B75 (j+1)),‖β k‖^2)<=B_β*W_j:=
    B156 v w (B78 j).le
   have q:rt (((D2:R)^2+(2*M_i:N)) *
     ∑m∈Io M_i (M_i+M_i),‖α m‖^2) <=
     2*rt B_α*((D2:R)*rt M_i+M_i):=by
    refine(B157 (cN D2) (by positivity) (by push_cast;linarith)
     B (sN fun _ _=>sQ _) u).trans ?_
    have he:rt (2*(M_i:R))<=2*rt M_i:=by
     rw[RM (by norm_num:(0:R)<=2)]
     exact mR
      (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (SN _)
    have hb:(D2:R)*rt (2*(M_i:R))+2*(M_i:R) <=
      2*((D2:R)*rt M_i+M_i):=by
     linarith[mL he (cN D2)]
    exact(mL hb (SN _)).trans_eq (by ring)
   have Q:rt (((D2:R)^2 +
     (B75 (j+1)-B75 j:N)) *
     ∑k∈Io (B75 j) (B75 (j+1)),‖β k‖^2) <=
     rt B_β*((D2:R)*rt W_j+W_j):=
    B157 (cN D2) (cN W_j)
     (by exact_mod_cast B80 j) n (sN fun _ _=>sQ _) U
   have D:(0:R)<D1:=by exact_mod_cast L
   have H:(D2:R)/D1<=2:=(di D).mpr (by exact_mod_cast F)
   have A:(M_i:R)*W_j<=2*NN:=by exact_mod_cast V
   have X:rt M_i*rt W_j<=2*rt NN:=by
    rw[<-RM (cN M_i),<-sS (by norm_num:(0:R)<=2),
     <-RM (by positivity)]
    exact Rs (by linarith[cN (α:=R) NN])
   have t:((D1:R)⁻¹)*((D2:R)*rt M_i+M_i) *
     ((D2:R)*rt W_j+W_j) <=
     8*((NN:R)/P0+2*rt ((NN:R)*M_star)+(Q0:R)*rt NN):=by
    rw[show((D1:R)⁻¹)*((D2:R)*rt M_i+M_i) *
      ((D2:R)*rt W_j+W_j) =
      ((D2:R)/D1)*(D2:R)*(rt M_i*rt W_j) +
      ((D2:R)/D1)*(rt M_i*W_j) +
      ((D2:R)/D1)*(M_i*rt W_j) +
      ((M_i:R)*W_j)/D1 by field_simp;ring]
    have x:(D2:R)<=Q0:=cL.mpr (mr _ _)
    have hp:((D2:R)/D1)*(D2:R)*(rt M_i*rt W_j) <=
      4*(Q0:R)*rt NN:=
     (mM (mM H x (cN _) (by norm_num))
      X (by positivity) (by positivity)).trans_eq (by ring)
    have hq:=B158 H (cN _) (cN _)
     (cN _) A (by exact_mod_cast T:(W_j:R)<=2*M_star)
    have hr:((D2:R)/D1)*((M_i:R)*rt W_j) <=
      4*rt ((NN:R)*M_star):=by
     rw[mc (M_i:R) (rt W_j)]
     exact B158 H (cN _) (cN _)
      (cN _) (mc (W_j:R) M_i ▸ A)
      (by linarith[cL (α:=R).mpr E,cN (α:=R) M_star])
    have p:(0:R)<P0:=cP.mpr P
    have J:(P0:R)<=D1:=cL.mpr g
    have hs:((M_i:R)*W_j)/D1<=2*((NN:R)/P0):=
     ((dR A D.le).trans
      (dL (by positivity) p J)).trans_eq (by ring)
    linarith[DN (cN (α:=R) NN) (cN (α:=R) P0),
     SN ((NN:R)*M_star),
     mN (cN (α:=R) Q0) (SN NN)]
   have hf:4*((Nl 2 M_i:R)+2)/((D1+1:N):R) <=
     4*((Nl 2 M_star+2:N):R)/(D1:R):=
    (dL (by positivity) D (by exact_mod_cast NS D1)).trans
     (dR (by linarith) D.le)
   have hg:=mM (mM hf q (SN _) (by positivity))
    Q (SN _) (by positivity)
   have hd:(4*((Nl 2 M_star+2:N):R)/(D1:R)) *
     (2*rt B_α*((D2:R)*rt M_i+M_i)) *
     (rt B_β*((D2:R)*rt W_j+W_j)) =
     8*((Nl 2 M_star+2:N):R)*rt (B_α*B_β) *
      (((D1:R)⁻¹)*((D2:R)*rt M_i+M_i) *
       ((D2:R)*rt W_j+W_j)):=by rw[RM B];ring
   exact(hg.trans_eq hd).trans
    ((mL t (by positivity)).trans_eq (by ring))
 · have y:∀{d:N} (χ:Dc C d),
     B61 α β M_i M_i (B75 j) (B75 (j+1)) NN χ=0:=
    fun {d} χ=>by
     rw[B62]
     refine sZ fun m hm=>sZ fun k hk=>?_
     by_cases z:α m=0
     · simp[z]
     · have hn:β k=0:=by by_contra hc;exact a ⟨m,hm,k,hk,z,hc⟩
       simp[hn]
   rw[sZ fun d _=>by
    rw[sZ fun χ _=>by rw[y χ,nZ],mul_zero]]
   positivity
lemma B160{NN P0 Q0 M_min M_star:N}(P:1<=P0)
  (H:1<=M_min)(α β:N->C){B_α B_β:R}(B:0<=B_α)(b:0<=B_β)
  (S:∀m,m<=M_min∨M_star< m->α m=0)(u:∀k,M_star<k->β k=0)
  (L:∀M:N,1<=M->(∑m∈Ik 1 M,‖α m‖^2)<=B_α*M)
  (J:∀K:N,1<=K->(∑k∈Ik 1 K,‖β k‖^2)<=B_β*K):
  (∑d∈Io P0 Q0,(((φ d):R)⁻¹) *
   ∑χ∈(Fu:Fs (Dc C d)).filter Pr,
    ‖∑m∈Ik 1 NN,∑k∈(Ik 1 NN).filter (fun k=>m*k<=NN),
     α m*β k*χ ((m*k:N):Zm d)‖) <=
   64*((Nl 2 M_star+2:N):R) *
    (((Nl 2 NN+2:N):R)^2*((Nl 2 Q0+1:N):R)) *
    rt (B_α*B_β) *
    ((NN:R)/P0+2*rt ((NN:R)*M_star)+(Q0:R)*rt NN):=by
 let L_N:N:=Nl 2 NN+1;let L_Q:N:=Nl 2 Q0+1
 let shell (r:N):=Io (2^r*P0) (min (2^(r+1)*P0) Q0)
 have G:Io P0 Q0 ⊆ (rg L_Q).biUnion shell:=fun d hd=>by
  rcases moI.mp hd with ⟨g,l⟩
  have D:d∈Io P0 (2^L_Q*P0):=moI.mpr ⟨g,l.trans
   ((ns OT Q0).le.trans (NR _ P))⟩
  rw[<-B84 P0 (Nl 2 Q0),Fm] at D
  rcases D with ⟨r,hr,I⟩
  exact Fm.mpr ⟨r,hr,moI.mpr ⟨(moI.mp I).1,
   le_min (moI.mp I).2 l⟩⟩
 let BlockBound:R:=
  64*((Nl 2 M_star+2:N):R)*rt (B_α*B_β) *
   ((NN:R)/P0+2*rt ((NN:R)*M_star)+(Q0:R)*rt NN)
 let blk (d i j:N) (χ:Dc C d):R:=
  ‖B61 α β (2^i*M_min) (2^i*M_min)
   (B75 j) (B75 (j+1)) NN χ‖
 calc _<=∑d∈Io P0 Q0,(((φ d):R)⁻¹) *
         ∑χ∈(Fu:Fs (Dc C d)).filter Pr,
           ∑i∈rg L_N,∑j∈rg (L_N+1),blk d i j χ:=
       sL fun d _=>mL
         (sL fun χ _=>B86 H α β
           (fun m hm=>S m (Oi hm)) χ) (by positivity)
   _<=∑r∈rg L_Q,∑d∈shell r,(((φ d):R)⁻¹) *
         ∑χ∈(Fu:Fs (Dc C d)).filter Pr,
           ∑i∈rg L_N,∑j∈rg (L_N+1),blk d i j χ:=by
       rw[<-fu (fun r1 hr₁ r2 hr2 hne =>
         (B85 P0 (Nl 2 Q0) hr₁ hr2 hne).mono
           (ir (ML _ _)) (ir (ML _ _)))]
       exact FS G fun _ _ _=>mN (by positivity)
         (sN fun _ _=>sN fun _ _=>sN fun _ _=>nN _)
   _ = ∑r∈rg L_Q,∑i∈rg L_N,∑j∈rg (L_N+1),
         ∑d∈shell r,(((φ d):R)⁻¹) *
           ∑χ∈(Fu:Fs (Dc C d)).filter Pr,blk d i j χ:=by
       refine sC rfl fun r _=>?_
       have A:∀d∈shell r,(((φ d):R)⁻¹) *
           (∑χ∈(Fu:Fs (Dc C d)).filter Pr,
             ∑i∈rg L_N,∑j∈rg (L_N+1),blk d i j χ) =
           ∑i∈rg L_N,∑j∈rg (L_N+1),(((φ d):R)⁻¹) *
             ∑χ∈(Fu:Fs (Dc C d)).filter Pr,
               blk d i j χ:=fun d _=>by
         rw[sc]
         simp_rw [sc (s:=(Fu:Fs (Dc C d)).filter Pr),
           mS]
       rw[sC rfl A,sc];exact sC rfl fun _ _=>sc
   _<=∑_∈rg L_Q,∑_∈rg L_N,∑_∈rg (L_N+1),BlockBound:=
       sL fun r _=>sL fun i _=>sL fun j _ =>
         B159 P H α β B b
           (fun m hm=>S m (oi hm)) u L J r i j
   _<= _:=by
       simp only[SC,FR,nM]
       have F:(L_N:R)<=((Nl 2 NN+2:N):R):=by
         dsimp[L_N];push_cast;linarith
       have E:((L_N+1:N):R)=((Nl 2 NN+2:N):R):=rfl
       rw[E];dsimp[BlockBound,L_Q]
       have A:(L_N:R)*((Nl 2 NN+2:N):R)<=((Nl 2 NN+2:N):R)^2:=by
         rw[sq];exact mR F (cN _)
       have O:((Nl 2 Q0+1:N):R) *
           ((L_N:R)*((Nl 2 NN+2:N):R)) <=
           ((Nl 2 NN+2:N):R)^2*((Nl 2 Q0+1:N):R):=
         (mL A (cN _)).trans_eq (by ring)
       nlinarith[show 0<=64*((Nl 2 M_star+2:N):R)*rt (B_α*B_β) *
         ((NN:R)/P0+2*rt ((NN:R)*M_star)+(Q0:R)*rt NN) by positivity]
end LargeSieve
namespace DirichletCharacter
lemma B161{d:N} [NZ d]{χ:Dc C d}
  (A:χ≠1):3<=d:=by
 by_contra hlt
 have B:d≠0:=Nn d
 have t:(φ d)=1:=by
  have D:d=1∨d=2:=by omega
  rcases D with rfl | rfl <;> decide
 have H:fc (Dc C d)=1:=by
  rw[<-nca,
   dc C d,t]
 exact A (ff.card_le_one_iff.mp H.le χ 1)
lemma B162{d:N}(hd:3<=d):
  1+ln d<=2*ln d:=by
 have D:(3:R)<=d:=by exact_mod_cast hd
 linarith[(Rle (by linarith)).mpr (exp_one_lt_three.le.trans D)]
lemma B163{d:N} [NZ d]
  {χ:Dc C d}(H:(Pr χ))(A:χ≠1)(M:N):
  ‖∑m∈Ik 1 M,χ (m:Zm d)‖<=2*rt d*ln d:=by
 have D:3<=d:=B161 A
 have b:(∑m∈Ik 1 M,χ (m:Zm d)) = ∑n∈Io (0:Z) (M:Z),χ n:=by
  refine FN (fun m:N=>(m:Z)) ?_ ?_ ?_ ?_
  · intro m hm;simp only[mcI] at hm;simp only[moI];omega
  · intro _ _ _ _ heq;exact ij heq
  · intro n hn;simp only[mC,moI] at hn
    exact⟨n.toNat,by simp only[mC,mcI];omega,by dsimp only;omega⟩
  · intro _ _;simp
 rw[b]
 exact(H.B20 (by omega) 0 M).trans
  ((mL (B162 D)
   (SN _)).trans_eq (by ring))
lemma B164{d:N} [NZ d]
  {χ:Dc C d}(H:(Pr χ))(B:χ≠1)(M:N):
  ‖∑m∈Ik 1 M,(ln m:C)*χ (m:Zm d)‖ <=
   2*rt d*ln d*ln M:=by
 rcases NE M with rfl | A
 · simp
 have D:3<=d:=B161 B
 have p:=H.B22 (by omega) (Y:=(M:R))
  (N.one_le_cast.mpr A)
 rw[NF] at p
 exact p.trans ((mR
  (mL (B162 D) (SN _))
  (Rl M)).trans_eq (by ring))
lemma IsPrimitive.B165{d:N} [NZ d]
  {χ:Dc C d}(B:(Pr χ))(D:χ≠1)(NN U V:N):
  ‖B122 U V NN χ‖ <=
   2*((V:R)+U)*ln NN*(rt d*ln d):=by
 rw[B123]
 have A:0<=ln NN:=Rl NN
 have F:‖∑a∈Ik 1 (min NN V),((Am a:Z):C)*χ (a:Zm d) *
   ∑m∈Ik 1 (NN/a),(ln m:C)*χ (m:Zm d)‖ <=
   2*(V:R)*ln NN*(rt d*ln d):=by
  calc _<=∑_a∈Ik 1 (min NN V),(2*rt d*ln d*ln NN):=by
        refine(nL _ _).trans (sL fun a _=>?_)
        rw[nm,nm,nIC]
        have M:‖(Am a:R)‖<=1:=by
          rw[Rn,<-Z.cast_abs];exact_mod_cast Aa
        have c:‖(Am a:R)‖*‖χ (a:Zm d)‖<=1:=
          (MLR (nN _) (Dn χ _)).trans M
        have p:=B164 B D (NN/a)
        have E:ln (NN/a:N)<=ln NN:=by
          rcases NE (NN/a) with h0 | hpos
          · rw[h0,cZ,log_zero];exact A
          · exact lL (cP.mpr hpos) (cL.mpr (nd NN a))
        exact(mM c p (nN _) zo).trans
          ((oM _).trans_le (mL E (by positivity)))
    _<=(V:R)*(2*rt d*ln d*ln NN):=by
        simp only[SC,cI,AR,nM]
        exact mR (cL.mpr (mr NN V)) (by positivity)
    _=2*(V:R)*ln NN*(rt d*ln d):=by ring
 have G:‖∑b∈Ik 1 (min NN U),
   (B97 (U:R) (V:R) b:C)*χ (b:Zm d) *
    ∑m∈Ik 1 (NN/b),χ (m:Zm d)‖ <=
   2*(U:R)*ln NN*(rt d*ln d):=by
  calc _<=∑_b∈Ik 1 (min NN U),(ln NN*(2*rt d*ln d)):=by
        refine(nL _ _).trans (sL fun b hb=>?_)
        rw[nm,nm,nR,Rn]
        have H:1<=b:=(mcI.mp hb).1
        have l:|B97 (U:R) (V:R) b|<=ln NN:=
          (B106 (U:R) (V:R) H).trans
            (lL (cP.mpr H)
              (cL.mpr ((mcI.mp hb).2.trans (ML _ _))))
        have c:|B97 (U:R) (V:R) b| *‖χ (b:Zm d)‖<=ln NN:=
          (MLR (aN _)
            (Dn χ _)).trans l
        exact mM c (B163 B D (NN/b))
          (nN _) A
    _<=(U:R)*(ln NN*(2*rt d*ln d)):=by
        simp only[SC,cI,AR,nM]
        exact mR (cL.mpr (mr NN U)) (by positivity)
    _=2*(U:R)*ln NN*(rt d*ln d):=by ring
 exact(NO _ _).trans ((aL F G).trans_eq (by ring))
end DirichletCharacter
namespace Chebyshev
open LargeSieve
lemma B166{NN P0 Q0 U:N}(P:1<=P0)
  (u:1<=U){L:R}(hL:0<=L)(G:ln NN<=L):
  (∑d∈Io P0 Q0,(((φ d):R)⁻¹) *
   ∑χ∈(Fu:Fs (Dc C d)).filter Pr,
    ‖∑b∈Io U (min NN (U^2)),
     (B97 (U:R) (U:R) b:C)*χ (b:Zm d) *
      ∑m∈Ik 1 (NN/b),χ (m:Zm d)‖) <=
   64*((Nl 2 (max (U^2) (NN/U))+2:N):R) *
    (((Nl 2 NN+2:N):R)^2*((Nl 2 Q0+1:N):R))*L *
    ((NN:R)/P0+2*rt ((NN:R)*max (U^2) (NN/U)) +
     (Q0:R)*rt NN):=by
 let M_star:N:=max (U^2) (NN/U)
 let α3:N->C:=fun b =>
  if U<b∧b<= min NN (U^2) then (B97 (U:R) (U:R) b:C) else 0
 let β3:N->C:=fun m=>if 1<= m∧m<=NN/U then 1 else 0
 have D:∀{d:N} (χ:Dc C d),
   (∑b∈Io U (min NN (U^2)),(B97 (U:R) (U:R) b:C)*χ (b:Zm d) *
    ∑m∈Ik 1 (NN/b),χ (m:Zm d)) =
   ∑b∈Ik 1 NN,∑m∈(Ik 1 NN).filter (fun m=>b*m<=NN),
    α3 b*β3 m*χ ((b*m:N):Zm d):=fun {d} χ=>by
  rw[show Io U (min NN (U^2))=(Ik 1 NN).filter (fun b=>U<b∧b<= min NN (U^2)) by
   ext b;simp only[moI,mF,mcI]
   exact⟨fun ⟨B,A⟩=>⟨⟨by omega,A.trans (ML _ _)⟩,B,A⟩,
    fun ⟨_,B,A⟩=>⟨B,A⟩⟩,sF]
  refine sC rfl fun b _=>?_
  by_cases c:U<b∧b<= min NN (U^2)
  · simp only[c,and_self,↓rI]
    have H:0<b:=by omega
    rw[show Ik 1 (NN/b)=(Ik 1 NN).filter (fun m=>b*m<=NN) by
     ext m;simp only[mcI,mF,nl H,mc m b]
     exact⟨fun ⟨B,A⟩=>⟨⟨B,(Le m H).trans A⟩,A⟩,
      fun ⟨⟨B,_⟩,A⟩=>⟨B,A⟩⟩,mS]
    refine sC rfl fun m hm=>?_
    rcases mF.mp hm with ⟨i,I⟩
    have E:m<=NN/U:=(nl u).mpr
     (mc m U ▸ (mu m c.1.le).trans I)
    simp only[α3,β3,c,and_self,↓rI,(mcI.mp i).1,E,
     cM,map_mul];ring
  · simp only[c,↓rI];symm
    exact sZ fun m _=>by
     dsimp only[α3];rw[it.mpr fun h=>(c h).elim,zero_mul,zero_mul]
 simp_rw [D]
 have s:∀b,b<=U∨M_star<b->α3 b=0:=fun b hb=>by
  simp only[α3,it];rintro⟨B,A⟩
  have:b<=M_star:=(A.trans (mr _ _)).trans (LL _ _)
  rcases hb with _ | _ <;> omega
 have S:∀m,M_star< m->β3 m=0:=fun m hm=>by
  simp only[β3,it];rintro⟨_,_⟩
  have:NN/U<=M_star:=lR _ _;omega
 have l:∀M,1<=M->(∑m∈Ik 1 M,‖α3 m‖^2)<=L^2*M:=fun M _=>by
  calc (∑m∈Ik 1 M,‖α3 m‖^2)<=∑_m∈Ik 1 M,L^2:=sL fun m _=>by
        dsimp[α3];split_ifs with hc
        · rw[nR,Rn]
          exact pL (aN _)
            ((B117 (U:R) (U:R) m).trans
              ((lL (cP.mpr (by omega))
                (cL.mpr (hc.2.trans (ML _ _)))).trans G)) 2
        · rw[nZ,zP TZ];positivity
    _=L^2*M:=by simp[mc]
 have F:∀K,1<=K->(∑k∈Ik 1 K,‖β3 k‖^2)<=1*(K:R):=fun K _=>by
  calc (∑k∈Ik 1 K,‖β3 k‖^2)<=∑_k∈Ik 1 K,(1:R):=
        sL fun k _=>by dsimp[β3];split_ifs <;> simp
    _=1*(K:R):=by simp
 exact(B160 P u α3 β3 (by positivity) (by norm_num)
  s S l F).trans_eq (by rw[mO,sS hL])
lemma B167{NN P0 Q0 U:N}(p:1<=P0)
  (A:1<=U)(E:1<=NN){L:R}(D:1<=L)(Q:ln NN<=L):
  (∑d∈Io P0 Q0,(((φ d):R)⁻¹) *
   ∑χ∈(Fu:Fs (Dc C d)).filter Pr,
    ‖∑m∈Io U NN,∑r∈(Io U NN).filter (fun r=>m*r<=NN),
     (B100 (U:R) m:C)*(vM r:C)*χ ((m*r:N):Zm d)‖) <=
   64*((Nl 2 (max (U^2) (NN/U))+2:N):R) *
    (((Nl 2 NN+2:N):R)^2*((Nl 2 Q0+1:N):R))*(9*L^3) *
    ((NN:R)/P0+2*rt ((NN:R)*max (U^2) (NN/U)) +
     (Q0:R)*rt NN):=by
 let M_star:N:=max (U^2) (NN/U)
 let α4:N->C:=fun m=>if U< m∧m<=NN/U then (B100 (U:R) m:C) else 0
 let β4:N->C:=fun r=>if U<r∧r<=NN/U then (vM r:C) else 0
 have H:∀{d:N} (χ:Dc C d),
   (∑m∈Io U NN,∑r∈(Io U NN).filter (fun r=>m*r<=NN),
    (B100 (U:R) m:C)*(vM r:C)*χ ((m*r:N):Zm d)) =
   ∑m∈Ik 1 NN,∑r∈(Ik 1 NN).filter (fun r=>m*r<=NN),
    α4 m*β4 r*χ ((m*r:N):Zm d):=fun {d} χ=>by
  have I:Io U NN=(Ik 1 NN).filter (fun m=>U< m):=by
   ext m;simp only[moI,mF,mcI];omega
  nth_rw 1 [I];rw[sF]
  refine sC rfl fun m _=>?_
  by_cases u:U< m
  · simp only[u,↓rI]
    rw[show(Io U NN).filter (fun r=>m*r<=NN) =
      (Ik 1 NN).filter (fun r=>m*r<=NN∧U<r) by
     ext r;simp only[mF,moI,mcI];omega,<-filter_filter,sF]
    refine sC rfl fun r hr=>?_
    have F:m*r<=NN:=(mF.mp hr).2
    by_cases B:U<r
    · have G:m<=NN/U:=
       (nl A).mpr ((Mt m B.le).trans F)
      have J:r<=NN/U:=(nl A).mpr
       (mc r U ▸ (mu r u.le).trans F)
      simp[α4,β4,u,B,G,J]
    · simp[β4,B]
  · simp only[u,↓rI];symm;exact sZ fun _ _=>by simp[α4,u]
 simp_rw [H]
 have o:1+ln (2*(NN:R))<=3*L:=by
  rw[lM (by norm_num) (N.cast_ne_zero.mpr (N.pos_iff_ne_zero.mp E))]
  linarith[RL]
 have b:(1+ln (2*(NN:R)))^3<=27*L^3:=by
  have T:0<=1+ln (2*(NN:R)):=by
   linarith[lN (x:=2*(NN:R)) (by exact_mod_cast(by omega:1<=2*NN))]
  exact(pL T o 3).trans_eq (by ring)
 have s:∀m,m<=U∨M_star< m->α4 m=0:=fun m hm=>by
  simp only[α4,it];rintro⟨_,_⟩
  have:NN/U<=M_star:=lR _ _;rcases hm with _ | _ <;> omega
 have S:∀r,M_star<r->β4 r=0:=fun r hr=>by
  simp only[β4,it];rintro⟨_,_⟩
  have:NN/U<=M_star:=lR _ _;omega
 have l:∀M,1<=M->M<=NN->(∑m∈Ik 1 M,‖α4 m‖^2)<=27*L^3*M:=
  fun M hM1 n=>by
   calc (∑m∈Ik 1 M,‖α4 m‖^2)
      <=∑m∈Ik 1 M,((dvs m).card:R)^2:=sL fun m _=>by
           dsimp[α4];split_ifs
           · rw[nR,Rn]
             exact pL (aN _)
               (B107 (U:R) m) 2
           · simp
     _<=(M:R)*(1+ln (2*(M:R)))^3:=
         N.B119 hM1
     _<=(M:R)*(1+ln (2*(NN:R)))^3:=by
         refine mL (pL ?_ ?_ 3) (cN _)
         · linarith[lN (x:=2*(M:R))
             (by exact_mod_cast(by omega:1<=2*M))]
         · exact AT (lL (by positivity)
             (by exact_mod_cast Mt 2 n)) 1
     _<=27*L^3*M:=
         (mL b (cN M)).trans_eq (mc _ _)
 have O:∀M,1<=M->(∑m∈Ik 1 M,‖α4 m‖^2)<=27*L^3*M:=fun M hM1=>by
  by_cases n:M<=NN
  · exact l M hM1 n
  · rw[<-st (IR (not_le.mp n).le) fun m hm1 hm2=>by
     have V:¬ m<=NN/U:=not_le.mpr ((nd NN U).trans_lt
      (by simp only[mcI] at hm1 hm2;omega))
     simp[α4,V]]
    exact(l NN E lr).trans
     (mL (cL.mpr (not_le.mp n).le) (by positivity))
 have P:∀K,1<=K->(∑k∈Ik 1 K,‖β4 k‖^2)<=L^2*K:=fun K _=>by
  calc (∑k∈Ik 1 K,‖β4 k‖^2)<=∑_k∈Ik 1 K,L^2:=sL fun k _=>by
        dsimp[β4];split_ifs with hc
        · rw[nR,rn Av]
          exact pL Av (av.trans
            ((lL (cP.mpr (by omega))
              (cL.mpr (hc.2.trans (nd NN U)))).trans Q)) 2
        · rw[nZ,zP TZ];positivity
    _=L^2*K:=by simp[mc]
 refine(B160 p A α4 β4 (by positivity) (by positivity)
  s S O P).trans ?_
 refine mR (mL ?_ (by positivity)) (by positivity)
 calc rt (27*L^3*L^2)
    <=rt ((9*L^3)^2):=Rs (by
       have W:L^5<=L^6:=Po D (by decide)
       nlinarith[pN (zo.trans D) 5])
   _=9*L^3:=sS (by positivity)
lemma B168(NN P0 Q0 U:N){x w:R}(W:1<=w)
  (Q:w^20=x)(p:1<=P0)(H:(Q0:R)<=w^10)(I:(U:R)<=2*w^4)
  (E:1<=ln x)(F:ln NN<=ln x):
  (∑d∈Io P0 Q0,(((φ d):R)⁻¹) *
   ∑χ∈(Fu:Fs (Dc C d)).filter Pr,
    (‖∑n∈Ik 1 (min NN U),(vM n:C)*χ (n:Zm d)‖ +
     ‖B122 U U NN χ‖)) <=
   20*w^19*(ln x)^7:=by
 let prim (d:N):=(Fu:Fs (Dc C d)).filter Pr
 have J:∀d∈Io P0 Q0,(((φ d):R)⁻¹) *
   (∑χ∈prim d,(‖∑n∈Ik 1 (min NN U),(vM n:C)*χ (n:Zm d)‖ +
    ‖B122 U U NN χ‖))<=10*w^4*w^5*(ln x)^2:=fun d hd=>by
  have X:2<=d:=by have:=(moI.mp hd).1;omega
  have:NZ d:= ⟨by omega⟩
  have B:(d:R)<=w^10:=(cL.mpr (moI.mp hd).2).trans H
  have P:rt d<=w^5:=(Rs B).trans_eq
   (by rw[show w^10=(w^5)^2 by ring,sS (by positivity)])
  have O:ln d<=ln x:=lL (cP.mpr (by omega))
   (B.trans ((Po W (by decide:10<=20)).trans (by rw[Q])))
  have L:((prim d).card:R)<=(φ d):=by
   have A:=cl (Fu:Fs (Dc C d)) Pr
   rw[cU,<-nca,
    dc C d] at A
   exact_mod_cast A
  have M:∀χ∈prim d,
    ‖∑n∈Ik 1 (min NN U),(vM n:C)*χ (n:Zm d)‖ +
     ‖B122 U U NN χ‖<=10*w^4*w^5*(ln x)^2:=fun χ hχ=>by
   have D:(Pr χ):=(mF.mp hχ).2
   have e:χ≠1:=fun A=>by
    have c:=Dc.eq_one_iff_conductor_eq_one.mp A
    rw[(Di χ).mp D] at c;omega
   have T:‖∑n∈Ik 1 (min NN U),(vM n:C)*χ (n:Zm d)‖ <=
     2*w^4*ln x:=by
    calc _<=∑_n∈Ik 1 (min NN U),ln x:=
          (nL _ _).trans (sL fun n hn=>by
            rw[nm,nR,rn Av]
            exact(MLR Av
              (Dn χ _)).trans (av.trans
                ((lL (cP.mpr (mcI.mp hn).1)
                  (cL.mpr ((mcI.mp hn).2.trans (ML _ _)))).trans
                  F)))
      _<=2*w^4*ln x:=by
          simp only[SC,cI,AR,nM]
          exact(mR (cL.mpr (mr NN U))
            (by positivity)).trans (mR I (by positivity))
   have u:2*((U:R)+U)<=8*w^4:=by linarith only[I]
   have V:‖B122 U U NN χ‖<=8*w^4*w^5*(ln x)^2:=
    (D.B165 e NN U U).trans
     ((mM (mM u F (Rl NN) (by positivity))
      (mM P O (Rl d) (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring))
   have l:=mM (oP W:1<=w^5) E zo (by positivity)
   linarith only[T,V,mL l
    (by positivity:(0:R)<=2*w^4*ln x)]
  have G:(0:R)<(φ d):=cP.mpr (TP.mpr (by omega))
  have S:=fn _ _ _ M
  rw[nM] at S
  exact(mL
   (S.trans (mR L (by positivity)))
   (inv_nonneg.mpr G.le)).trans_eq (IL G.ne' _)
 have K:((Io P0 Q0).card:R)<=Q0:=
  cL.mpr ((N.card_Ioc P0 Q0).le.trans (Nsu _ _))
 have s:=fn _ _ _ J
 rw[nM] at s
 calc _<=(Q0:R)*(10*w^4*w^5*(ln x)^2):=
       s.trans (mR K (by positivity))
   _<=w^10*(10*w^4*w^5*(ln x)^2):=
       mR H (by positivity)
   _=10*w^19*(ln x)^2:=by ring
   _<=20*w^19*(ln x)^7:=by
       have m:=mL
         (Po E (by decide:2<=7)) (by positivity:(0:R)<=10*w^19)
       linarith[m,show(0:R)<=w^19*(ln x)^7 by positivity]
lemma B169{P L_fac Core X:R}(p:P<=288*L_fac)
  (L:0<=L_fac)(H:0<=Core)(c:Core<=4*X){W:R}(w:0<=W):
  64*P*W*Core<=73728*X*(L_fac*W):=
 (mM (mR (mL p (by norm_num)) w)
  c H (by positivity)).trans_eq (by ring)
lemma B170{x:R}(hx:3<=x){P0 Q0:N}
  (P:1<=P0)(q:(Q0:R)<=rt x):
  (∑d∈Io P0 Q0,((φ d):R)⁻¹ *
   ∑χ∈(Fu:Fs (Dc C d)).filter
     Pr,
    ‖Chebyshev.psiT χ x‖) <=
   (2^20:R)*(x/P0+x^(19/20:R)+(Q0:R)*rt x) *
    (ln x)^7:=by
 let NN:N:= ⌊x⌋₊
 have G:1<=NN:=by have:3<=NN:=lF hx;omega
 have X:(NN:R)<=x:=fL (by linarith)
 have H:(1:R)<=ln x:=
  (Rle (by linarith)).mpr (exp_one_lt_three.le.trans hx)
 let w:R:=x^(1/20:R)
 have I:1<=w:=Ro (by linarith) (by norm_num)
 have F:w^20=x:=by
  dsimp[w];rw[<-rnP,<-rM (by linarith)];norm_num
 have V:w^10=rt x:=by
  rw[<-show(w^10)^2=x by rw[<-PM];exact F,sS (by positivity)]
 have W:w^19=x^(19/20:R):=by
  dsimp[w];rw[<-rnP,<-rM (by linarith)];norm_num
 let U:N:= ⌊w^4⌋₊ + 1
 have T:(U:R)<=2*w^4:=by
  dsimp[U];push_cast
  linarith[fL (by positivity:0<=w^4),oP I (n:=4)]
 have u:1<=U:=sP _
 let M_star:N:=max (U^2) (NN/U)
 have A:ln NN<=ln x:=lL (cP.mpr G) X
 let prim (d:N):=(Fu:Fs (Dc C d)).filter Pr
 have M:=B168 NN P0 Q0 U I F P (by rwa [V]) T
  H A
 let termA {d:N} (χ:Dc C d):C:=
  ∑n∈Ik 1 (min NN U),(vM n:C)*χ (n:Zm d)
 let termC {d:N} (χ:Dc C d):C:=
  ∑b∈Io U (min NN (U^2)),(B97 (U:R) (U:R) b:C)*χ (b:Zm d) *
   ∑m∈Ik 1 (NN/b),χ (m:Zm d)
 let termD {d:N} (χ:Dc C d):C:=
  ∑m∈Io U NN,∑r∈(Io U NN).filter (fun r=>m*r<=NN),
   (B100 (U:R) m:C)*(vM r:C)*χ ((m*r:N):Zm d)
 have J:Io 0 NN=Ik 1 NN:=by ext n;simp[moI,mcI];omega
 have S:∀d∈Io P0 Q0,((φ d):R)⁻¹ * ∑χ∈prim d,‖psiT χ x‖ <=
   ((φ d):R)⁻¹ * ∑χ∈prim d,(‖termA χ‖+‖B122 U U NN χ‖) +
   ((φ d):R)⁻¹ * ∑χ∈prim d,‖termC χ‖ +
   ((φ d):R)⁻¹ * ∑χ∈prim d,‖termD χ‖:=fun d _=>by
  have Q:(∑χ∈prim d,‖psiT χ x‖) <=
    (∑χ∈prim d,(‖termA χ‖+‖B122 U U NN χ‖)) +
    (∑χ∈prim d,‖termC χ‖)+(∑χ∈prim d,‖termD χ‖):=by
   rw[<-fs,<-fs]
   refine sL fun χ _=>?_
   rw[bv9,J,B124 U U NN χ,show U*U=U^2 by ring]
   exact(NL _ _).trans (aL
    ((NO _ _).trans (aL (NL _ _) lr)) lr)
  linarith only[mL Q (by positivity:0<=((φ d):R)⁻¹)]
 let X0:R:=x/P0+w^19+(Q0:R)*rt x
 have f:0<=X0:=by dsimp[X0];positivity
 have D:=B142 hx q
 have O:rt ((NN:R)*M_star)<=2*w^19:=by
  rw[W];exact B141 hx
 have B :
   (NN:R)/P0+2*rt ((NN:R)*M_star)+(Q0:R)*rt NN<=4*X0:=by
  have a:(NN:R)/P0<=x/P0:=dR X (cN P0)
  have c:(Q0:R)*rt NN<=(Q0:R)*rt x:=
   mL (Rs X) (cN Q0)
  dsimp[X0]
  linarith[a,c,O,show 0<=x/P0 by positivity,
   show 0<=(Q0:R)*rt x by positivity]
 have K:(∑d∈Io P0 Q0,((φ d):R)⁻¹ * ∑χ∈prim d,‖termC χ‖) <=
   73728*X0*(ln x)^7:=by
  refine(B166 (P0:=P0) (Q0:=Q0) P u
   (by positivity:0<=ln x) A).trans ?_
  rw[ma (64:R)]
  refine(B169 D (by positivity) (by positivity) B
   (by positivity)).trans (mL ?_ (by positivity))
  rw[show(ln x)^4*ln x=(ln x)^5 by ring]
  exact Po H (by decide)
 have L:(∑d∈Io P0 Q0,((φ d):R)⁻¹ * ∑χ∈prim d,‖termD χ‖) <=
   663552*X0*(ln x)^7:=by
  refine(B167 (P0:=P0) (Q0:=Q0) P u G H
   A).trans ?_
  rw[ma (64:R)]
  exact(B169 D (by positivity) (by positivity) B
   (by positivity)).trans_eq (by ring)
 have E:=sL S
 rw[fs,fs] at E
 have t:=E.trans (aL (aL M K) L)
 rw[<-W]
 have l:w^19<=X0:=by
  dsimp[X0]
  linarith[show 0<=x/P0 by positivity,show 0<=(Q0:R)*rt x by positivity]
 have Y:20*w^19*(ln x)^7<=20*X0*(ln x)^7:=
  mR (mL l (by norm_num)) (by positivity)
 exact t.trans ((by linarith only[Y]:
  20*w^19*(ln x)^7+73728*X0*(ln x)^7 +
   663552*X0*(ln x)^7<=(20+73728+663552)*X0*(ln x)^7).trans
  (mR
   (mR (by norm_num:(20+73728+663552:R)<=2^20) f)
   (by positivity)))
lemma B171{d:N}(hd:d=1)(x:R):
  psiT (1:Dc C d) x=(Cp x:C):=by
 subst hd;exact B10 x
lemma B172{x:R}(hx:2<=x){q:N}(hq:1<=q):
  Chebyshev.psErr x q <=
   2*ln q*ln x +
    ((φ q):R)⁻¹ *
     ∑d∈(dvs q).erase 1,
      ∑χ∈(Fu:Fs (Dc C d)).filter
        Pr,
       ‖Chebyshev.psiT χ x‖:=by
 classical
 have:NZ q:= ⟨by omega⟩
 have H:(0:R)<(φ q):=cP.mpr (TP.mpr hq)
 have J:((φ q):C)≠0:=by exact_mod_cast H.ne'
 have P:0<=ln x:=lN (by linarith)
 have O:0<=ln q:=Rl q
 let S:=((dvs q).erase 1).sigma fun d =>
  (Fu:Fs (Dc C d)).filter Pr
 refine B132 (AD (by positivity) (mN (by positivity)
  (sN fun _ _=>sN fun _ _=>nN _))) fun a ha=>?_
 have A:IsUnit (a:Zm q):=(Zi a q).mpr (mF.mp ha).2
 have o:(psM x q a:C) =
   ((φ q):C)⁻¹ * ∑χ:Dc C q,star (χ (a:Zm q))*psiT χ x:=by
  rw[B126,IC,B11 A x]
 have G:(∑χ:Dc C q,star (χ (a:Zm q))*psiT χ x) =
   (∑χ:Dc C q,
    star (χ (a:Zm q))*(psiT χ x-psiT (prc χ) x)) +
   (Cp x:C) +
   (∑χ∈(Fu:Fs (Dc C q)).erase 1,
    star (χ (a:Zm q))*psiT (prc χ) x):=by
  have L:(∑χ:Dc C q,star (χ (a:Zm q))*psiT χ x) =
    (∑χ:Dc C q,
     star (χ (a:Zm q))*(psiT χ x-psiT (prc χ) x)) +
    (∑χ:Dc C q,
     star (χ (a:Zm q))*psiT (prc χ) x):=by
   rw[<-fs];exact sC rfl fun _ _=>by ring
  have M:(∑χ:Dc C q,
    star (χ (a:Zm q))*psiT (prc χ) x) =
    (Cp x:C) +
    ∑χ∈(Fu:Fs (Dc C q)).erase 1,
     star (χ (a:Zm q))*psiT (prc χ) x:=by
   rw[<-add_sum_erase Fu _ (mU (1:Dc C q)),
    oA A,star_one,oM,Dp,
    B171 dco x]
  rw[L,M,<-aA]
 have E:((psM x q a-Cp x/(φ q):R):C) =
   ((φ q):C)⁻¹ *
    (∑χ:Dc C q,
     star (χ (a:Zm q))*(psiT χ x-psiT (prc χ) x)) +
   ((φ q):C)⁻¹ *
    (∑χ∈(Fu:Fs (Dc C q)).erase 1,
     star (χ (a:Zm q))*psiT (prc χ) x):=by
  rw[CS,RD,CR,o,G]
  field_simp [J];ring
 have B:=congr_arg norm E
 rw[nR,Rn] at B
 rw[B]
 refine(NL _ _).trans (aL ?_ ?_)
 · rw[nm,nI,nNC]
   have K:(fc (Dc C q):R)=(φ q):=by
    rw[<-nca,
     dc C q]
   have I:‖∑χ:Dc C q,
     star (χ (a:Zm q))*(psiT χ x-psiT (prc χ) x)‖ <=
     ((φ q):R)*(2*ln q*ln x):=by
    calc ‖∑χ:Dc C q,
          star (χ (a:Zm q))*(psiT χ x-psiT (prc χ) x)‖
       <=∑_χ:Dc C q,(2*ln q*ln x):=
          (nL _ _).trans (sL fun χ _=>by
            rw[nm,norm_star]
            exact(mLL (nN _)
              (Dn χ _)).trans
              (B14 χ hx))
      _=((φ q):R)*(2*ln q*ln x):=by simp[K]
   exact(mL I (inv_nonneg.mpr H.le)).trans_eq
    (IL H.ne' _)
 · rw[nm,nI,nNC]
   refine mL ?_ (inv_nonneg.mpr H.le)
   let Φ:Dc C q->Σ d:N,Dc C d:=
    fun χ=>⟨χ.conductor,(prc χ)⟩
   let lift:(Σ d:N,Dc C d)->Dc C q:=
    fun p=>if hd:p.1∣q then CL hd p.2 else 1
   have l:Function.LeftInverse lift Φ:=fun χ=>by
    simp only[lift,Φ,χ.conductor_dvd_level,↓reduceDIte,
     Dch]
   have F:((Fu:Fs (Dc C q)).erase 1).image Φ ⊆ S:=by
    rintro p hp
    obtain⟨χ,m,rfl⟩:=mi.mp hp
    have D:χ.conductor≠1:=
     mt Dc.eq_one_iff_conductor_eq_one.mpr (mE.mp m).1
    exact MS.mpr ⟨mE.mpr ⟨D,
     Nme.mpr ⟨χ.conductor_dvd_level,by omega⟩⟩,
     mF.mpr ⟨mU _,χ.primitiveCharacter_isPrimitive⟩⟩
   calc ‖∑χ∈(Fu:Fs (Dc C q)).erase 1,
           star (χ (a:Zm q))*psiT (prc χ) x‖
      <=∑χ∈(Fu:Fs (Dc C q)).erase 1,
           ‖psiT (prc χ) x‖:=
         (nL _ _).trans (sL fun χ _=>by
           rw[nm,norm_star]
           exact mLL (nN _) (Dn χ _))
     _ = ∑p∈((Fu:Fs (Dc C q)).erase 1).image Φ,
           ‖psiT p.2 x‖:=
         (se (f:=fun p:Σ d:N,Dc C d=>‖psiT p.2 x‖)
           fun _ _ _ _ h=>l.injective h).symm
     _<=∑p∈S,‖psiT p.2 x‖:=
         FS F fun _ _ _=>nN _
     _ = ∑d∈(dvs q).erase 1,
           ∑χ∈(Fu:Fs (Dc C d)).filter Pr,
             ‖psiT χ x‖:=by rw[Su]
lemma B173{Q:N}(U:1<=Q)
  {f:N->R}(F:∀d,0<=f d):
  (∑q∈Ik 1 Q,((φ q):R)⁻¹ * ∑d∈(dvs q).erase 1,f d) <=
   4*(1+ln (Q:R)) * ∑d∈Ik 2 Q,((φ d):R)⁻¹*f d:=by
 classical
 let LHS_set:=(Ik 1 Q).sigma fun q=>(dvs q).erase 1
 let RHS_set:=(Ik 2 Q).sigma fun d=>Ik 1 (Q/d)
 let weightFn_div:(Σ _:N,N)->(Σ _:N,N):=fun p=>⟨p.2,p.1/p.2⟩
 have a:∀p∈LHS_set,weightFn_div p∈RHS_set:=fun p hp=>by
  rcases MS.mp hp with ⟨P,M⟩
  rcases mcI.mp P with ⟨O,B⟩
  rcases mE.mp M with ⟨V,D⟩
  have v:p.2∣p.1:=ND D
  have J:0<p.2:=pD D
  have H:p.2<=p.1:=LD O v
  simp only[RHS_set,weightFn_div,MS,mcI]
  exact⟨⟨by omega,H.trans B⟩,
   ⟨DP H J,N.div_le_div_right B⟩⟩
 have i:SI weightFn_div (LHS_set:ST (Σ _:N,N)):=by
  rintro⟨q1,d1⟩ hp₁ ⟨q2,d2⟩ hp₂ heq
  have K:d1∣q1:=ND (mE.mp (MS.mp hp₁).2).2
  have A:d2∣q2:=ND (mE.mp (MS.mp hp₂).2).2
  have T:d1=d2:=cG Sigma.fst heq
  subst T
  have e:q1/d1=q2/d1:=eq_of_heq (Sigma.ext_iff.mp heq).2
  have S:q1=q2:=by rw[<-Nm K,e,Nm A]
  subst S;rfl
 have I:∀p∈LHS_set,(p.1.totient:R)⁻¹*f p.2 =
   (((weightFn_div p).1*(weightFn_div p).2).totient:R)⁻¹*f (weightFn_div p).1:=fun p hp=>by
  dsimp[weightFn_div]
  rw[Nm (ND (mE.mp (MS.mp hp).2).2)]
 calc (∑q∈Ik 1 Q,((φ q):R)⁻¹ * ∑d∈(dvs q).erase 1,f d)
     = ∑r∈LHS_set.image weightFn_div,(((r.1*r.2).totient:R)⁻¹*f r.1):=by
       simp_rw [mS];rw[Su,sC rfl I,se i]
   _<=∑r∈RHS_set,(((r.1*r.2).totient:R)⁻¹*f r.1):=
       FS (fun r hr=>by
         obtain⟨p,hp,rfl⟩:=mi.mp hr;exact a p hp)
         fun r _ _=>mN (by positivity) (F r.1)
   _ = ∑d∈Ik 2 Q,∑m∈Ik 1 (Q/d),(((d*m).totient:R)⁻¹*f d):=by
       rw[Su]
   _<=∑d∈Ik 2 Q,(((φ d):R)⁻¹*f d)*(4*(1+ln (Q:R))):=by
       refine sL fun d hd=>?_
       have A:2<=d:=(mcI.mp hd).1
       have L:∀m∈Ik 1 (Q/d),
           ((d*m).totient:R)⁻¹*f d<=(((φ d):R)⁻¹*f d)*(1/((φ m):R)):=
         fun m hm=>by
           have E:(0:R)<(φ d):=cP.mpr (TP.mpr (by omega))
           have G:(0:R)< (φ m):=
             cP.mpr (TP.mpr (mcI.mp hm).1)
           have n:((d*m).totient:R)⁻¹<=((φ d):R)⁻¹*((φ m):R)⁻¹:=by
             rw[<-Mv]
             exact iA (mP E G) (by exact_mod_cast N.B143 d m)
           exact(mR n (F d)).trans_eq (by rw[oD];ring)
       refine((sL L).trans_eq (mS _ _ _).symm).trans
         (mL ?_ (mN (by positivity) (F d)))
       rw[<-N.B145]
       exact(N.B147 (nd Q d)).trans
         (N.B155 U)
   _=4*(1+ln (Q:R)) * ∑d∈Ik 2 Q,((φ d):R)⁻¹*f d:=by
       rw[<-sM,mc]
end Chebyshev
end
open Finset DirichletCharacter ArithmeticFunction
namespace Chebyshev
def Small(A:R):Prop:=
 ∃CC:R,0<CC ∧ ∀x:R,3<=x->∀P:N,(P:R)<=ln x^(A+9) ->
  8*ln x*(∑d∈Ik 2 P,((φ d):R)⁻¹ *
   ∑χ∈(Fu:Fs (Dc C d)).filter Pr,‖psiT χ x‖) <=
    CC*x/ln x^A
lemma B174{A x:R}(hx:3<=x){P0 Q:N}
  (P:P0=max 1 ⌊(ln x)^(A+9)⌋₊)
  (L:(Q:R)<=rt x/(ln x)^(A+9)):
  (x/P0+x^(19/20:R)+(Q:R)*rt x)*(ln x)^8 <=
   (3+(20:R)^(⌈A+8⌉₊ + 1)*((⌈A+8⌉₊ + 1).factorial:R))*x/(ln x)^A:=by
 have B:0<x:=by linarith
 have F:1<=ln x:=
  (Rle (by linarith)).mpr (exp_one_lt_three.le.trans hx)
 have H:0<ln x:=by linarith
 let B0:R:=A+9
 let m:N:= ⌈A+8⌉₊ + 1
 have M:A+8<=(m:R):=by dsimp[m];push_cast;linarith[lC (A+8)]
 let C_mid:R:=(20:R)^m*(m.factorial:R)
 have p:1<=P0:=P ▸ LL _ _
 have g:(ln x)^B0/2<=(P0:R):=by
  have I:(⌊(ln x)^B0⌋₊:R)<=P0:=P ▸ cL.mpr (lR _ _)
  linarith[lO ((ln x)^B0),I,
   show(1:R)<=P0 from N.one_le_cast.mpr p]
 have D:(ln x)^B0=(ln x)^(A+1)*(ln x)^8:=by
  dsimp[B0];rw[show A+9=(A+1)+8 by ring,rA H];norm_cast
 have E:(ln x)^A<=(ln x)^(A+1):=
  reL F (by linarith)
 have t:x/(P0:R)*(ln x)^8<=2*x/(ln x)^A:=by
  have d:x/(P0:R)<=2*x/(ln x)^B0:=
   (df (cP.mpr p)
    (Rr H B0)).mpr (by nlinarith)
  calc x/(P0:R)*(ln x)^8
     <=(2*x/(ln x)^B0)*(ln x)^8:=
        mR d (by positivity)
    _=2*x/(ln x)^(A+1):=by rw[D];field_simp
    _<=2*x/(ln x)^A:=
        dL (by positivity) (Rr H A) E
 have T:x^(19/20:R)*(ln x)^8<=C_mid*x/(ln x)^A:=by
  have G:(ln x)^(A+8)=(ln x)^A*(ln x)^8:=by
   rw[rA H];norm_cast
  have K:(ln x)^(A+8)<=(ln x)^m:=by
   rw[<-rnP];exact reL F M
  have e:((ln x/20)^m)/(m.factorial:R)<=x^(1/20:R):=by
   have S:=rp (ln x/20) (by positivity) m
   rwa [show ex (ln x/20)=x^(1/20:R) by
    rw[rr B];congr 1;ring] at S
  have J:(ln x)^m<=C_mid*x^(1/20:R):=by
   rw[div_pow] at e
   have U:=(di (by positivity)).mp
    ((di (cP.mpr (fP m))).mp e)
   linarith[show x^(1/20:R)*(m.factorial:R)*(20:R)^m =
    C_mid*x^(1/20:R) by dsimp[C_mid];ring]
  rw[lI (Rr H A)]
  calc x^(19/20:R)*(ln x)^8*(ln x)^A
      = x^(19/20:R)*(ln x)^(A+8):=by rw[G];ring
    _<=x^(19/20:R)*(C_mid*x^(1/20:R)):=
        mL (K.trans J) (by positivity)
    _=C_mid*x:=by rw[mLC,<-rA B];norm_num
 have O:(Q:R)*rt x*(ln x)^8<=x/(ln x)^A:=by
  calc (Q:R)*rt x*(ln x)^8
     <=(rt x/(ln x)^B0)*rt x*(ln x)^8:=
        mR
          (mR L (SN x)) (by positivity)
    _=x/(ln x)^(A+1):=by
        rw[dD,Rm B.le,D];field_simp
    _<=x/(ln x)^A:=
        dL B.le (Rr H A) E
 calc (x/P0+x^(19/20:R)+(Q:R)*rt x)*(ln x)^8
     = x/P0*(ln x)^8+x^(19/20:R)*(ln x)^8 +
         (Q:R)*rt x*(ln x)^8:=by ring
   _<=2*x/(ln x)^A+C_mid*x/(ln x)^A+x/(ln x)^A:=
       aL (aL t T) O
   _=(3+C_mid)*x/(ln x)^A:=by ring
lemma B175(A:R)(e:0<A)(J:Small A):
  ∃B:R,0<B ∧ ∃CC:R,0<CC ∧ ∀x:R,3<=x ->
   ∀Q:N,(Q:R)<=rt x/(ln x)^B ->
    (∑q∈Ik 1 Q,Chebyshev.psErr x q)<=CC*x/(ln x)^A:=by
 let B0:R:=A+9
 have b:0<B0:=by positivity
 obtain⟨C_sw,c,W⟩:=J
 let C_mid:R:=(20:R)^(⌈A+8⌉₊ + 1)*((⌈A+8⌉₊ + 1).factorial:R)
 have Y:0<C_mid:=by dsimp[C_mid];positivity
 let C_tot:R:=2+C_sw+8*(2^20:R)*(3+C_mid)
 refine⟨B0,b,⟨C_tot,by positivity,fun x hx Q D=>?_⟩⟩
 have V:0<x:=by linarith
 have I:1<=ln x:=
  (Rle (by linarith)).mpr (exp_one_lt_three.le.trans hx)
 have H:0<ln x:=by linarith
 rcases NE Q with rfl | hQ_pos
 · simp only[Icc_eq_empty_of_lt Nz,sE];positivity
 have G:1<=(ln x)^B0:=Ro I b.le
 have F:(Q:R)<=rt x:=
  D.trans (dS (SN x) G)
 have O:rt x<=x:=sqrt_le_iff.mpr ⟨V.le,by nlinarith[hx]⟩
 have X:(Q:R)<=x:=F.trans O
 let f (d:N):R:=
  ∑χ∈(Fu:Fs (Dc C d)).filter Pr,‖psiT χ x‖
 have E:∀d,0<=f d:=fun _=>sN fun _ _=>nN _
 have U:(∑q∈Ik 1 Q,psErr x q) <=
   (∑q∈Ik 1 Q,2*ln q*ln x) +
   8*ln x * ∑d∈Ik 2 Q,((φ d):R)⁻¹*f d:=by
  calc (∑q∈Ik 1 Q,psErr x q)
     <=(∑q∈Ik 1 Q,2*ln q*ln x) +
          ∑q∈Ik 1 Q,((φ q):R)⁻¹ * ∑d∈(dvs q).erase 1,f d:=by
        rw[<-fs]
        exact sL fun q hq =>
          B172 (by linarith) (mcI.mp hq).1
    _<=(∑q∈Ik 1 Q,2*ln q*ln x) +
          8*ln x * ∑d∈Ik 2 Q,((φ d):R)⁻¹*f d:=by
        refine aL lr ((B173 hQ_pos
          E).trans (mR ?_
          (sN fun d _=>mN (by positivity) (E d))))
        linarith[lL (cP.mpr hQ_pos) X]
 have T:(∑q∈Ik 1 Q,2*ln q*ln x)<=2*x/(ln x)^A:=by
  have S:(∑q∈Ik 1 Q,2*ln q*ln x) <=
    (Q:R)*(2*(ln x)^2):=
   (sL (g:=fun _=>2*(ln x)^2) fun q hq=>by
    have a:ln q<=ln x:=
     lL (cP.mpr (mcI.mp hq).1)
      ((cL.mpr (mcI.mp hq).2).trans X)
    nlinarith).trans_eq (by simp)
  rw[lI (Rr H A)]
  calc (∑q∈Ik 1 Q,2*ln q*ln x)*(ln x)^A
     <=2*(Q:R)*(ln x)^(A+2):=
        (mR S (by positivity)).trans_eq
          (by rw[rA H,RT];ring)
    _<=2*(Q:R)*(ln x)^B0:=
        mL
          (reL I (by dsimp[B0];linarith)) (by positivity)
    _<=2*rt x:=by
        have:=(lI (Rr H B0)).mp D;linarith
    _<=2*x:=by linarith
 let P0:N:=max 1 ⌊(ln x)^B0⌋₊
 have p:1<=P0:=LL _ _
 have P:(P0:R)<=(ln x)^B0:=by
  rw[show P0 = ⌊(ln x)^B0⌋₊ from max_eq_right (N.floor_pos.mpr G)]
  exact fL (by positivity)
 have M:(∑d∈Ik 2 Q,((φ d):R)⁻¹*f d) <=
   (∑d∈Ik 2 P0,((φ d):R)⁻¹*f d) +
   (∑d∈Io P0 Q,((φ d):R)⁻¹*f d):=by
  have s:Ik 2 Q ⊆ Ik 2 P0 ∪ Io P0 Q:=fun d hd=>by
   simp only[mcI,MU,moI] at hd ⊢;omega
  exact(FS s fun d _ _ =>
   mN (by positivity) (E d)).trans_eq
   (sU (disjoint_left.mpr fun d h1 h2=>by
    have:=(mcI.mp h1).2;have:=(moI.mp h2).1;omega))
 have L:8*ln x*(∑d∈Ik 2 P0,((φ d):R)⁻¹*f d) <=
   (C_sw)*x/(ln x)^A:=
  W x hx P0 P
 have K:8*ln x*(∑d∈Io P0 Q,((φ d):R)⁻¹*f d) <=
   (8*(2^20:R)*(3+C_mid))*x/(ln x)^A:=by
  have v:=B170 hx p F
  calc 8*ln x*(∑d∈Io P0 Q,((φ d):R)⁻¹*f d)
     <=8*(2^20:R) *
          ((x/P0+x^(19/20:R)+(Q:R)*rt x)*(ln x)^8):=
        (mL v (by positivity)).trans_eq (by ring)
    _<=8*(2^20:R)*((3+C_mid)*x/(ln x)^A):=
        mL (B174 hx rfl D) (by positivity)
    _=(8*(2^20:R)*(3+C_mid))*x/(ln x)^A:=by ring
 calc (∑q∈Ik 1 Q,psErr x q)
    <=(∑q∈Ik 1 Q,2*ln q*ln x) +
         8*ln x*(∑d∈Ik 2 P0,((φ d):R)⁻¹*f d) +
         8*ln x*(∑d∈Io P0 Q,((φ d):R)⁻¹*f d):=
       (U.trans (aL lr (mL M
         (by positivity)))).trans_eq (by ring)
   _<=2*x/(ln x)^A+(C_sw)*x/(ln x)^A +
         (8*(2^20:R)*(3+C_mid))*x/(ln x)^A:=
       aL (aL T L) K
   _=C_tot*x/(ln x)^A:=by dsimp[C_tot];ring
lemma B176(A:R)(J:0<A)(G:Small A):
  ∃B:R,0<B ∧ ∃CC:R,0<CC ∧ ∀x:R,3<=x ->
   ∀Q:N,(Q:R)<=rt x/(ln x)^B ->
    (∑q∈Ik 1 Q,Chebyshev.thErr x q)<=CC*x/(ln x)^A:=by
 obtain⟨B1,b,C1,c,p⟩:=B175 A J G
 let B:R:=max B1 (A+1)
 refine⟨B,lt_max_of_lt_left b,⟨C1+4,by positivity,fun x hx Q E=>?_⟩⟩
 have I:0<x:=by linarith
 have D:1<=ln x:=
  (Rle (by linarith)).mpr (exp_one_lt_three.le.trans hx)
 have H:0<ln x:=by linarith
 have F:(Q:R)<=rt x/(ln x)^B1:=
  E.trans (dL (SN x)
   (Rr H B1) (reL D (LL _ _)))
 have a:(Q:R)<=rt x/(ln x)^(A+1):=
  E.trans (dL (SN x)
   (Rr H (A+1))
   (reL D (lR _ _)))
 have t:(Q:R)*(4*rt x*ln x)<=4*x/(ln x)^A:=
  (mR a (by positivity)).trans_eq (by
   rw[rA H,rO]
   have:rt x*rt x=x:=Rm I.le
   field_simp;nlinarith)
 calc (∑q∈Ik 1 Q,thErr x q)
    <=∑q∈Ik 1 Q,(psErr x q+4*rt x*ln x):=
       sL fun q hq =>
         B137 (by linarith) (mcI.mp hq).1
   _=(∑q∈Ik 1 Q,psErr x q)+(Q:R)*(4*rt x*ln x):=by
       simp[fs]
   _<=C1*x/(ln x)^A+4*x/(ln x)^A:=
       aL (p x hx Q F) t
   _=(C1+4)*x/(ln x)^A:=by ring
end Chebyshev
/-
Adapted from Google DeepMind PaperLib and TauCeti.
PaperLib dededb26c6db71b8847698487a26eecb6cfa095f,
TauCeti 8da081f38942c3b2b4930ac863f772106d6ef9d8.
Copyright (c) 2026 The PaperLib contributors.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Apache License, Version 2.0. See https://www.apache.org/licenses/LICENSE-2.0.
Selected declarations with changes for Lean 4.33.1. New proof for the sign estimate
in the zero-free case, and elementary specializations used in the analytic inputs.
-/
section
open Filter Topology
lemma AnalyticOnNhd.sw1
  {𝕜 E:Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {U:ST 𝕜}{f:𝕜->E}(F:AN 𝕜 f U)(u:IsConnected U)
  (A:∃z∈U,f z≠0){z:𝕜}(hz:z∈U):mA f z ≠ ⊤:=by
 have i:=(F.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall u).mp
 have e:∃z:U,mA f z ≠ ⊤:=by
  obtain⟨z,hz,H⟩:=A
  refine⟨⟨z,hz⟩,?_⟩
  rw[(F z hz).meromorphicOrderAt_eq,(F z hz).analyticOrderAt_eq_zero.mpr H]
  simp
 exact i e ⟨z,hz⟩
namespace TauCeti
open Complex Set
def logBranch (a v:C):C:=a+LG (v/Ce a)
lemma sw2{a v:C}(h:v/Ce a∈sp):
  DA C (logBranch a) v:=
 ((DI.div_const _).clog h).const_add _
lemma sw3{a w:C}(A:-piR<(w-a).im)(h₂:(w-a).im<=piR):
  logBranch a (Ce w)=w:=by
 rw[logBranch,<-eS,C.log_exp A h₂]
 ring
lemma sw4{U:ST C}(u:IsOpen U){L g:C->C}
  (hL:COO L U)(E:EO (Ce ∘ L) g U){z0:C}(A:z0∈U):
  L =ᶠ[nhds z0] logBranch (L z0) ∘ g:=by
 set w0:C:=L z0 with hw₀
 have l:CAA L z0:=(hL.continuousAt (u.mem_nhds A))
 have H:∀ᶠ z in nhds z0,|(L z-w0).im|<piR:=by
  have B:CAA (fun z => |(L z-w0).im|) z0:=by
   exact(Cs.comp C.continuous_im).continuousAt.comp
    (l.sub continuousAt_const)
  have hz:|(L z0-w0).im|<piR:=by
   simp[hw₀,ps]
  exact B (Iio_mem_nhds hz)
 filter_upwards [H,u.mem_nhds A] with z hz hzU
 have G:g z=Ce (L z):=(E hzU).symm
 simp only[FA,G]
 exact(sw3 (by linarith[aLL.mp hz |>.1]) (le_of_lt (aLL.mp hz).2)).symm
lemma sw5{U:ST C}{L g:C->C}
  (E:EO (Ce ∘ L) g U){z0:C}(z:z0∈U):
  g z0/Ce (L z0)∈sp:=by
 rw[<-E z,FA,ds (EZ _)]
 exact C.one_mem_slitPlane
lemma sw6{U:ST C}(u:IsOpen U)
  {L g:C->C}(hL:COO L U)(E:EO (Ce ∘ L) g U)
  (G:DO C g U){z0:C}(z:z0∈U):
  DA C L z0:=
 ((sw2 (sw5 E z)).comp z0
  ((G z0 z).differentiableAt (u.mem_nhds z))).congr_of_eventuallyEq
  (sw4 u hL E z)
lemma sw7{U:ST C}(B:IsSC U)
  (u:IsOpen U){g:C->C}(G:DO C g U)(A:0∉g '' U):
  ∃f:C->C,DO C f U∧EO (Ce ∘ f) g U:=by
 obtain⟨L,c,l⟩:=
  C.exists_continuousOn_eqOn_exp_comp B u G.continuousOn A
 refine⟨L,fun z hz => ?_,l⟩
 exact((sw6 u c l G hz).differentiableWithinAt)
end TauCeti
open Complex DirichletCharacter
open scoped ArithmeticFunction.vonMangoldt
namespace DirichletCharacter
variable {NN:N}(χ:Dc C NN){s:C}
lemma lDL[NZ NN](hs:1<s.re):
  lD (LFunction χ) s = -LS ((fun n:N=>(χ n:C))*(fun n:N=>(vM n:C))) s:=by
 rw[logDeriv_apply,deriv_LFunction_eq_deriv_LSeries χ hs,LF χ hs,
  LSeries_twist_vonMangoldt_eq χ hs,nv,nn]
end DirichletCharacter
namespace TauCeti
lemma sw8{s:R}(hs:1<s):
  HasSum (fun n:N => ((n:R)+1)^(-s)) (rz s).re:=by
 have S:ss fun n:N => ((n:R)+1)^(-s):=by
  simpa using(summable_nat_add_iff 1).2 (R.summable_nat_rpow.2 (by linarith:-s < -1))
 have A:rz s=((∑' n:N,((n:R)+1)^(-s):R):C):=by
  rw[zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs),ofReal_tsum]
  congr 1 with n
  rw[RC (by positivity),oD,<-cg]
  norm_cast
 rw[A,cr]
 exact S.hasSum
lemma sw9{s:R}(hs:1<s):
  HasSum (fun n:N => (n:R)^(-s)) (rz s).re:=by
 rw[<-hasSum_nat_add_iff' 1]
 simpa[ZR (by linarith:-s≠0)] using
  sw8 hs
lemma W10{s:C}(hs:s≠1)(A:rz s≠0):
  lD rz s+(s-1)⁻¹=lD (dl 1) s:=by
 have S:s-1≠0:=sub_ne_zero_of_ne hs
 rw[logDeriv_apply,logDeriv_apply,deriv_LFunctionTrivChar₁_apply_of_ne_one _ hs,
  dl,uN hs,LC,DL]
 field_simp
end TauCeti
lemma IsCompact.W11{K:ST C}
  (A:IsCompact K)(k:K ⊆ {s | 1<= s.re}):
  ∃CC,∀s∈K,s≠1->‖lD rz s+(s-1)⁻¹‖<=CC:=by
 have H:=(continuousOn_neg_logDeriv_LFunctionTrivChar₁ 1).mono fun s hs=>by
  rcases eN s 1 with rfl | _
  · exact .inl rfl
  · refine .inr ?_
    rw[LC,DL]
    exact Ri (k hs)
 obtain⟨CC,c⟩:=A.exists_bound_of_continuousOn H
 refine⟨CC,fun s hs hs₁=>?_⟩
 have:=c s hs
 rwa [nv,NG,<-logDeriv_apply,<-TauCeti.W10 hs₁
  (Ri (k hs))] at this
namespace TauCeti
lemma W12 :
  ∃CC,∀η:R,0<η->η<=1->‖-lD rz (1+η)-(η:C)⁻¹‖<=CC:=by
 obtain⟨CC,c⟩:=((isCompact_Icc (a:=(0:R)) (b:=1)).image
  (cC.add Cl)).W11
   (K:=(fun η:R=>1+(η:C)) '' ic 0 1) (by
    rintro _ ⟨η,A,rfl⟩
    simpa using A.1)
 refine⟨CC,fun η A B=>?_⟩
 have:=c _ ⟨η,⟨A.le,B⟩,rfl⟩ (by simpa using A.ne')
 rwa [ad,<-NG,neg_add] at this
end TauCeti
end
section
section
open Complex ComplexConjugate Finset Filter MeasureTheory Metric Real Set Topology
namespace MeasureTheory.PolynomialSiegelWalfisz
def W13 (s0 ρ:C)(RR:R)(z:C):C:=
 (RR:C)*(z-ρ)/((RR:C)^2-conj (ρ-s0)*(z-s0))
lemma W14{s0 ρ z:C}{RR:R}(r:0<RR)
  (D:ρ∈cB s0 (RR/2))(hz:z∈cB s0 RR):
  RR^2/2<= ‖(RR:C)^2-conj (ρ-s0)*(z-s0)‖:=by
 have B:‖ρ-s0‖<=RR/2:=by simpa[Mm,dN] using D
 have A:‖z-s0‖<=RR:=by simpa[Mm,dN] using hz
 have m:‖conj (ρ-s0)*(z-s0)‖<=RR^2/2:=by
  rw[nm,nj]
  calc
   ‖ρ-s0‖*‖z-s0‖<=(RR/2)*RR:=mM B A (nN _) (by positivity)
   _=RR^2/2:=by ring
 have t:=nSL ((RR:C)^2) (conj (ρ-s0)*(z-s0))
 rw[nw,nR,rn r.le] at t
 linarith
lemma W15{s0 ρ z:C}{RR:R}(r:0<RR)
  (A:ρ∈cB s0 (RR/2))(hz:z∈cB s0 RR):
  (RR:C)^2-conj (ρ-s0)*(z-s0)≠0:=by
 intro h0
 have l:=W14 r A hz
 rw[h0,nZ] at l
 nlinarith[sq_pos_of_pos r]
lemma W16{s0 ρ z:C}{RR:R}(r:0<RR)
  (A:ρ∈cB s0 (RR/2))(hz:z∈cB s0 RR):
  AnalyticAt C (W13 s0 ρ RR) z:=by
 unfold W13
 refine(aC.mul (analyticAt_id.sub aC)).div ?_
  (W15 r A hz)
 exact aC.sub (aC.mul (analyticAt_id.sub aC))
lemma W17{s0 ρ z:C}{RR:R}(E:0<RR)
  (F:ρ∈cB s0 (RR/2))(hz:z∈Sp s0 RR):
  ‖W13 s0 ρ RR z‖=1:=by
 have A:‖z-s0‖=RR:=by simpa[mem_sphere,dN] using hz
 have d:=W15 E F (sB hz)
 unfold W13
 rw[nD,dE (norm_ne_zero_iff.mpr d)]
 have s:‖(RR:C)*(z-ρ)‖^2=‖(RR:C)^2-conj (ρ-s0)*(z-s0)‖^2:=by
  rw[<-nS,<-nS]
  set w:C:=z-s0
  set a:C:= ρ-s0
  have r:z-ρ=w-a:=by simp only[w,a];ring
  rw[r]
  have H:w*conj w=(RR:C)^2:=by
   rw[mj,nS,A]
   norm_cast
  have B:nq ((RR:C)*(w-a)) =
    (((RR:C)*(w-a))*conj ((RR:C)*(w-a))).re:=by
   rw[mj,cr]
  have D:nq ((RR:C)^2-conj a*w) =
    (((RR:C)^2-conj a*w)*conj ((RR:C)^2-conj a*w)).re:=by
   rw[mj,cr]
  rw[B,D]
  congr 1
  simp only[map_mul,map_sub,Mw,Cc,cj]
  linear_combination ((RR:C)^2-a*conj a)*H
 exact(sq_eq_sq₀ (nN _) (nN _)).mp s
lemma W18{s0 ρ:C}{RR:R}(r:0<RR)
  (A:ρ∈cB s0 (RR/2)):
  ‖W13 s0 ρ RR s0‖<=1:=by
 have B:‖ρ-s0‖<=RR/2:=by simpa[Mm,dN] using A
 unfold W13
 simp only[su,mul_zero,SZ,nD,nm,nw,nR,
  rn r.le,Nv s0 ρ]
 rw[dO (sq_pos_of_pos r)]
 nlinarith
lemma W19{s0 ρ z:C}{RR:R}(r:0<RR)
  (A:ρ∈cB s0 (RR/2))(hz:z∈cB s0 RR):
  W13 s0 ρ RR z=0↔z=ρ:=by
 have d:=W15 r A hz
 unfold W13
 simp only[div_eq_zero_iff,d,or_false,mul_eq_zero,C.ofReal_eq_zero,r.ne',
  false_or,so]
lemma W20{s0 ρ z:C}{RR:R}(r:0<RR)
  (A:ρ∈cB s0 (RR/2))(hz:z∈cB s0 RR):
  mA (W13 s0 ρ RR) z=if z=ρ then (1:Z) else (0:Z):=by
 have H:(RR:C)^2-conj (ρ-s0)*(z-s0)≠0:=W15 r A hz
 have B:AnalyticAt C (fun w=>(RR:C)^2-conj (ρ-s0)*(w-s0)) z:=
  aC.sub (aC.mul (analyticAt_id.sub aC))
 split_ifs with hzr
 · subst hzr
   have q:AnalyticAt C (fun w=>(RR:C)/((RR:C)^2-conj (z-s0)*(w-s0))) z:=
    aC.div B H
   have Q:(RR:C)/((RR:C)^2-conj (z-s0)*(z-s0))≠0:=
    div_ne_zero (C.ofReal_ne_zero.mpr r.ne') H
   refine(meromorphicOrderAt_eq_int_iff (W16 r A hz).meromorphicAt).mpr ?_
   refine⟨fun w=>(RR:C)/((RR:C)^2-conj (z-s0)*(w-s0)),q,Q,?_⟩
   filter_upwards with w
   simp only[W13,zpow_one,SM]
   ring
 · exact(W16 r A hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
    ((W19 r A hz).not.mpr hzr)
lemma W21{s0 ρ z:C}{RR:R}(r:0<RR)
  (I:ρ∈cB s0 (RR/2))(hz:z∈cB s0 RR)(E:z≠ρ):
  lD (W13 s0 ρ RR) z =
   (z-ρ)⁻¹+conj (ρ-s0)/((RR:C)^2-conj (ρ-s0)*(z-s0)):=by
 have D:=W15 r I hz
 have B:(RR:C)*(z-ρ)≠0:=
  mZ (C.ofReal_ne_zero.mpr r.ne') (sub_ne_zero.mpr E)
 have A:HA (fun w=>(RR:C)*(w-ρ)) (RR:C) z:=by
  simpa using((HI z).sub_const ρ).const_mul (RR:C)
 have H:HA (fun w=>(RR:C)^2-conj (ρ-s0)*(w-s0))
   (-conj (ρ-s0)) z:=by
  have F:HA (fun w=>conj (ρ-s0)*(w-s0)) (conj (ρ-s0)*1) z:=
   ((HI z).sub_const s0).const_mul (conj (ρ-s0))
  have G:HA (fun w=>(RR:C)^2-conj (ρ-s0)*(w-s0))
    (0-conj (ρ-s0)*1) z:=(hasDerivAt_const z ((RR:C)^2)).fun_sub F
  simpa using G
 have l:lD (W13 s0 ρ RR) z =
   lD (fun w=>(RR:C)*(w-ρ)) z -
    lD (fun w=>(RR:C)^2-conj (ρ-s0)*(w-s0)) z:=
  logDeriv_div z B D A.differentiableAt H.differentiableAt
 rw[l,logDeriv_apply,logDeriv_apply,A.deriv,H.deriv]
 have c:(RR:C)≠0:=C.ofReal_ne_zero.mpr r.ne'
 field_simp
 ring
lemma W22{s0 ρ z:C}{RR:R}(D:0<RR)
  (A:ρ∈cB s0 (RR/2))(hz:z∈cB s0 (RR/4)):
  ‖conj (ρ-s0)/((RR:C)^2-conj (ρ-s0)*(z-s0))‖<=1/RR:=by
 have B:‖ρ-s0‖<=RR/2:=by simpa[Mm,dN] using A
 have r:z∈cB s0 RR:=Mc (by linarith) hz
 have d:=W14 D A r
 rw[nD,nj]
 calc
  ‖ρ-s0‖/‖(RR:C)^2-conj (ρ-s0)*(z-s0)‖
   <=(RR/2)/(RR^2/2):=dLD (by positivity) B (by positivity) d
  _=1/RR:=by field_simp
lemma W23:(1:R)/2<ln 2:=by
 have h:=l9
 linarith
lemma W24{f g:C->C}{z:C}(h:f =ᶠ[𝓝 z] g):
  lD f z=lD g z:=by
 rw[logDeriv_apply,logDeriv_apply,h.deriv_eq,h.eq_of_nhds]
lemma W25{f:C->C}{s0:C}{RR M:R}
  (A:0<RR)(hM:0<M)
  (K:AN C f (cB s0 RR))
  (O:f s0≠0)
  (y:∀z∈cB s0 RR,‖f z‖<=ex M*‖f s0‖):
  ∀z∈cB s0 (RR/4),f z≠0 ->
   ‖lD f z -
    ∑ᶠ ρ,(Md f (cB s0 (RR/2)) ρ:C)/(z-ρ)‖ <=
     50*M/RR:=by
 classical
 let D:=Md f (cB s0 (RR/2))
 have L:FH D:=D.finiteSupport (isCompact_closedBall s0 (RR/2))
 let S:Fs C:=L.toFinset
 have F:cB s0 (RR/2) ⊆ cB s0 RR:=
  Mc (by linarith)
 have P:AN C f (cB s0 (RR/2)):=K.mono F
 have m:∀ρ,0<=D ρ:=fun ρ=>dn P ρ
 have H:∀ρ∈S,ρ∈cB s0 (RR/2):=fun ρ hρ =>
  D.supportWithinDomain ((MF L).mp hρ)
 have U:∀ρ∈S,((D ρ).toNat:Z)=D ρ:=fun ρ _=>To (m ρ)
 let B:C->C:=fun z=>∏ρ∈S,(W13 s0 ρ RR z)^(D ρ).toNat
 have Q:AN C B (cB s0 RR):=fun z hz=>by
  refine fa S fun ρ hρ=>?_
  exact(W16 A (H ρ hρ) hz).pow _
 have k:∀z∈cB s0 RR,
   mA B z=(if z∈cB s0 (RR/2) then D z else 0:Z):=by
  intro z hz
  have hh4:mA B z =
    ∑ρ∈S,mA (fun w=>(W13 s0 ρ RR w)^(D ρ).toNat) z:=by
   refine meromorphicOrderAt_fun_prod fun ρ hρ =>
    ((W16 A (H ρ hρ) hz).pow _).meromorphicAt
  rw[hh4]
  have hU:∀ρ∈S,
    mA (fun w=>(W13 s0 ρ RR w)^(D ρ).toNat) z =
     if z=ρ then (D ρ:Z) else (0:Z):=by
   intro ρ hρ
   have hq:(fun w=>(W13 s0 ρ RR w)^(D ρ).toNat) =
     (W13 s0 ρ RR)^(D ρ).toNat:=rfl
   rw[hq,
    meromorphicOrderAt_pow (W16 A (H ρ hρ) hz).meromorphicAt,
    W20 A (H ρ hρ) hz]
   split_ifs with hzr
   · rw[WithTop.coe_one,mO]
     exact_mod_cast U ρ hρ
   · simp
  rw[sC rfl hU]
  by_cases X:z∈S
  · have I:z∈cB s0 (RR/2):=H z X
    simp only[I,↓rI]
    rw[SE z]
    · simp
    · intro ρ _ hρz
      simp[Ss hρz]
    · intro h;exact(h X).elim
  · have hQ:D z=0:=by
     by_contra N
     exact X ((MF L).mpr N)
    rw[sZ]
    · split_ifs <;> simp[hQ]
    · intro ρ hρ
      have N:z≠ρ:=fun heq=>X (heq ▸ hρ)
      simp[N]
 have i:∀z∈cB s0 RR,mA f z ≠ ⊤:=fun z hz =>
  K.sw1
   ((convex_closedBall s0 RR).isConnected (nonempty_closedBall.mpr A.le))
   ⟨s0,mm A.le,O⟩ hz
 let h:C->C:=toMeromorphicNFOn (fun z=>f z/B z) (cB s0 RR)
 have hg:MeromorphicOn (fun z=>f z/B z) (cB s0 RR):=
  K.meromorphicOn.div Q.meromorphicOn
 have ha:MeromorphicNFOn h (cB s0 RR):=meromorphicNFOn_toMeromorphicNFOn _ _
 have q:∀z∈cB s0 RR,
   0<= mA h z∧(z∈cB s0 (RR/2)->mA h z=0):=by
  intro z hz
  have hL:mA h z=mA f z-mA B z:=by
   dsimp only[h]
   rw[meromorphicOrderAt_toMeromorphicNFOn hg hz,
    fun_meromorphicOrderAt_div (K z hz).meromorphicAt (Q z hz).meromorphicAt]
  rw[hL,k z hz]
  by_cases d:z∈cB s0 (RR/2)
  · have h5:(D z:WithTop Z)=mA f z:=by
     rw[P.meromorphicOn.divisor_apply d,Wc (i z hz)]
    simp only[d,↓rI,h5]
    lift mA f z to Z using(i z hz) with n hn
    simp
  · simp only[d,↓rI,WithTop.coe_zero,SZ]
    exact⟨(K z hz).meromorphicOrderAt_nonneg,FE⟩
 have a:AN C h (cB s0 RR):=fun z hz =>
  (ha hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp (q z hz).1
 have Y:∀z∈cB s0 (RR/2),h z≠0:=fun z hz =>
  (ha (F hz)).meromorphicOrderAt_eq_zero_iff.mp ((q z (F hz)).2 hz)
 have V:∀z∈cB s0 RR,f z=B z*h z:=by
  intro z hz
  have hk:mA B z ≠ ⊤:=by
   rw[k z hz];exact WithTop.coe_ne_top
  have hge:f =ᶠ[𝓝[≠] z] fun w=>B w*h w:=by
   filter_upwards [hg.toMeromorphicNFOn_eq_self_on_nhdsNE hz,
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (Q z hz).meromorphicAt).mp hk]
    with w hqw hBw
   have h4:h w=f w/B w:=hqw
   rw[mc (B w),h4,div_mul_cancel₀ _ hBw]
  exact(((K z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
   ((Q z hz).mul (a z hz)).continuousAt).mp hge).eq_of_nhds
 have hs:∀z∈Sp s0 RR,‖B z‖=1:=by
  intro z hz
  dsimp only[B]
  rw[nPP]
  exact pO fun ρ hρ=>by
   rw[nw,W17 A (H ρ hρ) hz,one_pow]
 have hj:‖B s0‖<=1:=by
  dsimp only[B]
  rw[nPP]
  exact Fs.prod_le_one (fun _ _=>by positivity) fun ρ hρ=>by
   rw[nw]
   exact pow_le_one₀ (nN _) (W18 A (H ρ hρ))
 have e:h s0≠0:=Y s0 (mm (by positivity))
 have hi:‖f s0‖<= ‖h s0‖:=by
  rw[V s0 (mm A.le),nm]
  exact mLL (nN _) hj
 have hH:∀z∈Sp s0 RR,‖h z‖<=ex M*‖h s0‖:=by
  intro z hz
  have W:=y z (sB hz)
  rw[V z (sB hz),nm,hs z hz,oM] at W
  exact W.trans (mL hi (eP M).le)
 have hG:∀z∈cB s0 RR,‖h z‖<=ex M*‖h s0‖:=by
  intro z hz
  refine C.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
   ⟨(a.mono Mb).differentiableOn,
    a.continuousOn.mono CB⟩
   (fun w hw=>hH w (frontier_ball_subset_sphere hw)) ?_
  rwa [closure_ball s0 A.ne']
 have E:0<RR/2:=half_pos A
 have hsc:IsSC (mb s0 (RR/2)):=by
  have:ContractibleSpace (mb s0 (RR/2)):=Metric.contractibleSpace_ball E
  exact OC _
 have hB:DO C (fun z=>h z/h s0) (mb s0 (RR/2)):=
  ((a.mono (Mb.trans F)).differentiableOn).div_const _
 have hD:(0:C)∉(fun z=>h z/h s0) '' mb s0 (RR/2):=by
  rintro⟨w,hw,hw0⟩
  exact Y w (Mb hw) ((div_eq_zero_iff.mp hw0).resolve_right e)
 obtain⟨logBr,h9,l⟩:=
  TauCeti.sw7 hsc Mi hB hD
 let G:C->C:=fun z=>logBr z-logBr s0
 have g:DO C G (mb s0 (RR/2)):=h9.sub_const _
 have h7:G s0=0:=su _
 have p:∀z∈mb s0 (RR/2),Ce (G z)=h z/h s0:=by
  intro z hz
  have h8:Ce (logBr s0)=1:=by
   simpa[ds e] using l (Mf E)
  dsimp only[G]
  rw[eS,h8,de]
  exact l hz
 have hS:∀z∈mb s0 (RR/2),(G z).re<=M:=by
  intro z hz
  have N:‖Ce (G z)‖<=ex M:=by
   rw[p z hz,nD]
   exact(di (norm_pos_iff.mpr e)).mpr
    (hG z (F (Mb hz)))
  rw[C.norm_exp] at N
  exact R.exp_le_exp.mp N
 have hv:∀w∈cB s0 (3*RR/8),‖G w‖<=6*M:=by
  intro w hw
  have hh67:‖w-s0‖<=3*RR/8:=by simpa[Mm,dN] using hw
  have hO:DO C (fun u=>G (s0+u)) (mb 0 (RR/2)):=by
   intro u hu
   have b:s0+u∈mb s0 (RR/2):=by simpa[MB,dN] using hu
   exact((g.differentiableAt (Mi.mem_nhds b)).comp u
    (DI.const_add s0)).differentiableWithinAt
  have hP:ST.MapsTo (fun u=>G (s0+u)) (mb 0 (RR/2)) {z | z.re<=M}:=by
   intro u hu
   have b:s0+u∈mb s0 (RR/2):=by simpa[MB,dN] using hu
   exact hS (s0+u) b
  have hY:w-s0∈mb (0:C) (RR/2):=by
   rw[MB,dt];linarith
  have he:=C.borelCaratheodory_zero hM hO hP E hY
   (by simpa using h7)
  simp only[add_sub_cancel] at he
  refine he.trans ?_
  have hX:0<RR/2-‖w-s0‖:=by linarith
  rw[di hX]
  nlinarith
 have ht:∀z∈cB s0 (RR/4),‖dd G z‖<=48*M/RR:=by
  intro z hz
  have hb:cB z (RR/8) ⊆ cB s0 (3*RR/8):=by
   intro w hw
   rw[Mm,dN] at hz hw ⊢
   calc
    ‖w-s0‖=‖(w-z)+(z-s0)‖:=by ring_nf
    _<= ‖w-z‖+‖z-s0‖:=NL _ _
    _<=RR/8+RR/4:=aL hw hz
    _=3*RR/8:=by ring
  have o:cB z (RR/8) ⊆ mb s0 (RR/2):=
   hb.trans (cb (by linarith))
  have hA:DiffContOnCl C G (mb z (RR/8)):=by
   refine⟨g.mono (Mb.trans o),?_⟩
   exact g.continuousOn.mono (CB.trans o)
  have hT:=Cno (by positivity:0<RR/8)
   hA fun w hw=>hv w (hb (sB hw))
  exact hT.trans_eq (by ring)
 have hy:(∑ρ∈S,((D ρ).toNat:R))<=2*M:=by
  have hF:AN C (fun z=>f z/f s0) (cB s0 |RR|):=by
   rw[aP A]
   exact fun z hz=>(K z hz).div_const
  have j:=AN.sum_divisor_le (c:=s0) (r:=RR/2) (R:=RR) (M:=ex M)
   (by rw[aP E];exact E)
   (by rw[aP E,aP A];linarith)
   (ro hM.le) hF (ds O ▸ oZ)
   (fun z hz=>by
    rw[aP A] at hz
    rw[nD,di (norm_pos_iff.mpr O)]
    exact y z (sB hz))
  rw[aP E] at j
  have hW:Md (fun z=>f z/f s0) (cB s0 (RR/2))=D:=by
   ext w
   by_cases hw:w∈cB s0 (RR/2)
   · have hC:MeromorphicOn (fun z=>f z/f s0) (cB s0 (RR/2)):=
      fun z hz=>((P z hz).div_const).meromorphicAt
     rw[dA hC hw,
      dA P.meromorphicOn hw]
     have ho:mA (fun _:C=>(f s0)⁻¹) w=0:=
      aC.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (inv_ne_zero O)
     have hZ:(fun z=>f z/f s0)=fun z=>f z*(f s0)⁻¹:=by
      funext z;rw[dI]
     rw[hZ,fun_meromorphicOrderAt_mul (P w hw).meromorphicAt
      aC.meromorphicAt,ho,AZ]
   · simp[D,hw]
  rw[hW,ds O,norm_one,de,lE] at j
  have hl:RR/(RR/2)=2:=by field_simp
  rw[hl] at j
  have hV:(∑ρ∈S,((D ρ).toNat:R))=((∑ᶠ ρ,D ρ:Z):R):=by
   rw[Fi _ (s:=S)
    (fun x hx=>(MF L).mpr hx)]
   push_cast
   exact sC rfl fun ρ hρ=>by exact_mod_cast U ρ hρ
  rw[hV]
  refine j.trans ?_
  rw[di (by linarith[W23])]
  nlinarith[W23]
 intro z hz W
 have I:z∈mb s0 (RR/2):=cb (by linarith) hz
 have J:z∈cB s0 RR:=F (Mb I)
 have hc:B z≠0:=by
  intro T
  exact W (by rw[V z J,T,zero_mul])
 have hhz:h z≠0:=Y z (Mb I)
 have hJ:lD f z=lD B z+lD h z:=by
  have v:f =ᶠ[𝓝 z] fun w=>B w*h w:=by
   filter_upwards [Mi.mem_nhds I] with w hw
   exact V w (F (Mb hw))
  rw[W24 v,logDeriv_mul z hc hhz (Q z J).differentiableAt
   (a z J).differentiableAt]
 have hK:lD h z=dd G z:=by
  have v:(fun w=>Ce (G w)) =ᶠ[𝓝 z] fun w=>h w/h s0:=by
   filter_upwards [Mi.mem_nhds I] with w hw
   exact p w hw
  have h1:lD (fun w=>Ce (G w)) z=dd G z:=by
   have hd:HA (fun w=>Ce (G w)) (Ce (G z)*dd G z) z:=
    (C.hasDerivAt_exp (G z)).comp z
     (g.differentiableAt (Mi.mem_nhds I)).hasDerivAt
   rw[logDeriv_apply,hd.deriv,MD _ (EZ _)]
  have h2:lD (fun w=>h w/h s0) z=lD h z:=by
   have hm:(fun w=>h w/h s0)=fun w=>(h s0)⁻¹*h w:=by
    funext w;rw[div_eq_inv_mul]
   rw[hm,logDeriv_const_mul _ _ (inv_ne_zero e)]
  rw[<-h2,<-W24 v,h1]
 have hI:lD B z =
   ∑ρ∈S,(D ρ:C)/(z-ρ) +
    ∑ρ∈S,((D ρ).toNat:C) *
     (conj (ρ-s0)/((RR:C)^2-conj (ρ-s0)*(z-s0))):=by
  have t:∀ρ∈S,W13 s0 ρ RR z≠0:=by
   intro ρ hρ T
   apply hc
   dsimp only[B]
   have h3:0<(D ρ).toNat:=by
    have N:D ρ≠0:=(MF L).mp hρ
    have hlt:0<D ρ:=LN (m ρ) (Ss N)
    have hnat:=U ρ hρ
    omega
   exact fz hρ (by rw[T,zP h3.ne'])
  have hN:lD B z =
    ∑ρ∈S,lD (fun w=>(W13 s0 ρ RR w)^(D ρ).toNat) z:=by
   refine logDeriv_prod (fun ρ hρ=>pz _ (t ρ hρ))
    (fun ρ hρ=>((W16 A (H ρ hρ) J).pow _).differentiableAt)
  rw[hN,<-fs]
  refine sC rfl fun ρ hρ=>?_
  have hzρ:z≠ρ:=(W19 A (H ρ hρ) J).not.mp (t ρ hρ)
  rw[logDeriv_fun_pow (W16 A (H ρ hρ) J).differentiableAt
    (D ρ).toNat,W21 A (H ρ hρ) J hzρ]
  have hh0:((D ρ).toNat:C)=(D ρ:C):=by exact_mod_cast U ρ hρ
  rw[md,hh0]
  ring
 have hp:∑ᶠ ρ,(D ρ:C)/(z-ρ) = ∑ρ∈S,(D ρ:C)/(z-ρ):=by
  refine Fi _ fun ρ hρ=>?_
  rw[Fme] at hρ
  have h6:D ρ≠0:=fun T=>hρ (by simp[T])
  exact(MF L).mpr h6
 rw[hJ,hK,hI,hp]
 have hr :
   (∑ρ∈S,(D ρ:C)/(z-ρ) +
     ∑ρ∈S,((D ρ).toNat:C) *
      (conj (ρ-s0)/((RR:C)^2-conj (ρ-s0)*(z-s0)))+dd G z) -
    ∑ρ∈S,(D ρ:C)/(z-ρ) =
   ∑ρ∈S,((D ρ).toNat:C) *
     (conj (ρ-s0)/((RR:C)^2-conj (ρ-s0)*(z-s0)))+dd G z:=by ring
 rw[hr]
 have hE:‖∑ρ∈S,((D ρ).toNat:C) *
   (conj (ρ-s0)/((RR:C)^2-conj (ρ-s0)*(z-s0)))‖<=2*M/RR:=by
  calc
   ‖∑ρ∈S,((D ρ).toNat:C) *
     (conj (ρ-s0)/((RR:C)^2-conj (ρ-s0)*(z-s0)))‖
    <=∑ρ∈S,‖((D ρ).toNat:C) *
       (conj (ρ-s0)/((RR:C)^2-conj (ρ-s0)*(z-s0)))‖:=nL _ _
   _<=∑ρ∈S,((D ρ).toNat:R)*(1/RR):=by
     refine sL fun ρ hρ=>?_
     rw[nm,nNC]
     exact mL
      (W22 A (H ρ hρ) hz) (cN _)
   _=(∑ρ∈S,((D ρ).toNat:R))*(1/RR):=(sM ..).symm
   _<=(2*M)*(1/RR):=mR hy (by positivity)
   _=2*M/RR:=by ring
 calc
  ‖∑ρ∈S,((D ρ).toNat:C) *
    (conj (ρ-s0)/((RR:C)^2-conj (ρ-s0)*(z-s0)))+dd G z‖
   <= ‖∑ρ∈S,((D ρ).toNat:C) *
      (conj (ρ-s0)/((RR:C)^2-conj (ρ-s0)*(z-s0)))‖+‖dd G z‖:=
     NL _ _
  _<=2*M/RR+48*M/RR:=aL hE (ht z hz)
  _=50*M/RR:=by ring
lemma W26{f:C->C}{s0:C}{RR M:R}
  (r:0<RR)(m:0<M)
  (B:AN C f (cB s0 RR))
  (D:∀z∈cB s0 RR,‖f z‖<=ex M*‖f s0‖)
  (F:∀w∈cB s0 (RR/2),f w≠0):
  ∀z∈cB s0 (RR/4),‖lD f z‖<=50*M/RR:=by
 have s:f s0≠0:=F s0 (mm (by positivity))
 have H:AN C f (cB s0 (RR/2)):=
  B.mono (Mc (by linarith))
 have d:∀ρ,Md f (cB s0 (RR/2)) ρ=0:=by
  intro ρ
  by_cases A:ρ∈cB s0 (RR/2)
  · rw[H.meromorphicOn.divisor_apply A,
     (H ρ A).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (F ρ A)]
    rfl
  · exact la _ A
 intro z hz
 have h:=W25 r m B s D z hz
  (F z (Mc (by linarith) hz))
 simpa[d] using h
lemma W27{f:C->C}{s0:C}{RR M:R}
  (r:0<RR)(m:0<M)
  (G:AN C f (cB s0 RR))
  (s:f s0≠0)
  (U:∀z∈cB s0 RR,‖f z‖<=ex M*‖f s0‖)
  (e:∀ρ∈cB s0 (RR/2),f ρ=0->ρ.re<= s0.re)
  (T:Fs C)(K:∀ρ∈T,ρ∈cB s0 (RR/2)∧f ρ=0):
  -(lD f s0).re<=50*M/RR - ∑ρ∈T,((s0-ρ)⁻¹).re:=by
 classical
 let D:=Md f (cB s0 (RR/2))
 have H:FH D:=D.finiteSupport (isCompact_closedBall s0 (RR/2))
 let S:Fs C:=H.toFinset
 have A:AN C f (cB s0 (RR/2)):=
  G.mono (Mc (by linarith))
 have N:∀z∈cB s0 RR,mA f z ≠ ⊤:=fun z hz =>
  G.sw1
   ((convex_closedBall s0 RR).isConnected (nonempty_closedBall.mpr r.le))
   ⟨s0,mm r.le,s⟩ hz
 have t:T ⊆ S:=by
  intro ρ hρT
  obtain⟨B,E⟩:=K ρ hρT
  have J:ρ∈cB s0 RR:=Mc (by linarith) B
  have P:mA f ρ≠0:=
   (G ρ J).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.not.mpr (not_not.mpr E)
  have n:D ρ≠0:=by
   rw[A.meromorphicOn.divisor_apply B]
   intro F
   have:=Wc (N ρ J)
   rw[F] at this
   exact P this.symm
  exact(MF H).mpr n
 have W:‖lD f s0 - ∑ᶠ ρ,(D ρ:C)/(s0-ρ)‖<=50*M/RR:=
  W25 r m G s U s0 (mm (by positivity)) s
 have Q:-((lD f s0 - ∑ᶠ ρ,(D ρ:C)/(s0-ρ)).re)<=50*M/RR:=
  (neg_le_abs _).trans ((Ca _).trans W)
 have O:∑ᶠ ρ,(D ρ:C)/(s0-ρ) = ∑ρ∈S,(D ρ:C)/(s0-ρ):=by
  refine Fi _ fun ρ hρ=>?_
  rw[Fme] at hρ
  have V:D ρ≠0:=fun F=>hρ (by simp[F])
  exact(MF H).mpr V
 rw[O,sR,cre] at Q
 have I:∀ρ:C,((s0-ρ)⁻¹).re=(s0.re-ρ.re)/nq (s0-ρ):=by
  intro ρ
  rw[iR,sR]
 have L:∀ρ∈S,0<=((D ρ:C)/(s0-ρ)).re:=by
  intro ρ hρS
  have B:ρ∈cB s0 (RR/2):=
   D.supportWithinDomain ((MF H).mp hρS)
  have d:0<D ρ:=
   LN (dn A ρ)
    (Ss ((MF H).mp hρS))
  have E:f ρ=0:=by
   by_contra hne
   have F:D ρ=0:=by
    rw[A.meromorphicOn.divisor_apply B,
     (A ρ B).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne]
    rfl
   exact d.ne' F
  rw[dI,show(D ρ:C)=((D ρ:R):C) by norm_cast,Cr,
   I]
  exact mN (by exact_mod_cast d.le)
   (DN (sn.mpr (e ρ B E)) (nSN _))
 have Y:∑ρ∈T,((s0-ρ)⁻¹).re<=∑ρ∈S,((D ρ:C)/(s0-ρ)).re:=by
  calc
   ∑ρ∈T,((s0-ρ)⁻¹).re
    <=∑ρ∈T,((D ρ:C)/(s0-ρ)).re:=by
      refine sL fun ρ hρT=>?_
      obtain⟨B,E⟩:=K ρ hρT
      have d:0<D ρ:=
       LN (dn A ρ)
        (Ss ((MF H).mp (t hρT)))
      have g:(1:R)<=(D ρ:R):=by
       exact_mod_cast Z.add_one_le_of_lt d
      rw[dI,show(D ρ:C)=((D ρ:R):C) by norm_cast,
       Cr]
      have X:0<=((s0-ρ)⁻¹).re:=by
       rw[I]
       exact DN (sn.mpr (e ρ B E)) (nSN _)
      nlinarith
   _<=∑ρ∈S,((D ρ:C)/(s0-ρ)).re:=
     FS t fun ρ hρS _=>L ρ hρS
 linarith
lemma W28{s:C}(hs:1<s.re):
  ∫t in Ii (1:R),(t:C)^(-s)=(s-1)⁻¹:=by
 have S:1-s≠0:=fun h=>by
  have:=cG Cre h
  simp only[sR,OR,zero_re] at this
  linarith
 have H:∀t∈SIc (1:R),
   HA (fun u:R=>(u:C)^(1-s)/(1-s)) ((t:C)^(-s)) t:=by
  intro t ht
  have B:(0:R)<t:=zO.trans_le ht
  have E:HA (fun u:R=>(u:C)^(1-s))
    ((1-s)*(t:C)^(1-s-1)) t:=by
   have p:=HA.cpow_const (f:=fun z:C=>z) (HI (t:C))
    (c:=1-s) (Oi (by simpa using B))
   simpa using p.comp_ofReal
  have G:=E.div_const (1-s)
  refine G.congr_deriv ?_
  rw[MD _ S,sSL]
 have i:IntOn (fun t:R=>(t:C)^(-s)) (Ii 1):=by
  have A:IntOn (fun t:R=>t^(-s.re)) (Ii 1):=
   il (by linarith) zO
  refine A.mono' ?_ ?_
  · refine aM ?_ mI
    intro t ht
    have p:CAA (fun z:C=>z^(-s)) (t:C):=
     ((HI (t:C)).cpow_const
      (Oi (by simpa using zO.trans ht))).continuousAt
    exact(p.comp C.continuous_ofReal.continuousAt).continuousWithinAt
  · filter_upwards [Ma mI] with t ht
    rw[Cn (zO.trans ht),Cne]
 have T:ft (fun u:R=>(u:C)^(1-s)/(1-s)) FT (𝓝 0):=by
  rw[tendsto_zero_iff_norm_tendsto_zero]
  have D:ft (fun u:R=>u^(1-s.re)/‖1-s‖) FT (𝓝 0):=by
   simpa using(tendsto_rpow_neg_atTop (by linarith:0 < -(1-s.re))).div_const ‖1-s‖
  refine D.congr' ?_
  filter_upwards [fe (0:R)] with u hu
  rw[nD,Cn hu,sR,OR]
 have F:=integral_Ioi_of_hasDerivAt_of_tendsto' H i T
 rw[F,zero_sub,RO,oC]
 have I:s-1≠0:=fun h=>S (by linear_combination -h)
 field_simp
 ring
lemma W29{s:C}(hs:0<s.re):
  RZ s =
   1+s * ∫t in Ii (1:R),(((⌊t⌋₊:R)-t:R):C)*(t:C)^(-(s+1)):=by
 let g:R->C:=fun t=>if 1<=t then (((⌊t⌋₊:R)-t:R):C) else 0
 have H:∀t:R,‖g t‖<=1:=by
  intro t
  dsimp only[g]
  split_ifs with ht
  · rw[nR,Rn]
    have A:(⌊t⌋₊:R)<=t:=fL (zo.trans ht)
    have d:t<(⌊t⌋₊:R)+1:=lO t
    rw[As (by linarith)]
    linarith
  · simp
 have P:Measurable g:=by
  refine Measurable.ite ME ?_ measurable_const
  exact C.continuous_ofReal.measurable.comp
   ((measurable_from_top.comp N.measurable_floor).sub measurable_id)
 have M:LO g (Ii 0) volume:=by
  have l:LocallyIntegrable g volume:=
   (locallyIntegrable_const (1:R)).mono P.aestronglyMeasurable
    (EF fun t=>by simpa using H t)
  exact l.locallyIntegrableOn _
 have Q:g =O[FT] fun t:R=>t^(0:R):=
  Asymptotics.isBigO_iff.mpr ⟨1,EF fun t=>by simpa using H t⟩
 have G:∀b:R,g =O[𝓝[>] (0:R)] fun t:R=>t^b:=by
  intro b
  refine Asymptotics.isBigO_iff.mpr ⟨1,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zO] with t ht
  have X:¬ 1<=t:=not_le.mpr ht.2
  simp[g,X]
 have B:∀z:C,
   mn g (-z) =
    ∫t in Ii (1:R),(((⌊t⌋₊:R)-t:R):C)*(t:C)^(-(z+1)):=by
  intro z
  have q:EO (fun t:R=>(t:C)^(-z-1) • g t)
    ((SIc (1:R)).indicator
     fun t=>(((⌊t⌋₊:R)-t:R):C)*(t:C)^(-(z+1))) (Ii 0):=by
   intro t _
   dsimp only[g]
   by_cases A:1<=t
   · simp only[iM (ST.mem_Ici.mpr A),iP A,SM,
      mc,neg_add']
   · simp only[Si (show t∉SIc (1:R) from A),iN A,
      smul_zero]
  rw[mn,SF mI q,
   Ms ME,
   ST.inter_eq_right.mpr (ST.Ici_subset_Ioi.mpr zO),MIN]
 let F:C->C:=fun z=>1+z*mn g (-z)
 have o:IsOpen {z:C | 0<z.re}:=Is cC cR
 have K:DO C F {z:C | 0<z.re}:=by
  intro z hz
  have hm:DA C (fun w=>mn g (-w)) z:=
   (mellin_differentiableAt_of_isBigO_rpow (a:=0) (b:=(-z).re-1) M
    (by simpa using Q) (by simpa using hz) (G _)
    (SO (-z).re)).comp z DI.neg
  exact((DI.mul hm).const_add 1).differentiableWithinAt
 have L:RZ =ᶠ[𝓝 (2:C)] F:=by
  filter_upwards [(Is cC cR).mem_nhds
   (by norm_num:(2:C)∈ {z:C | 1<z.re})] with z hz
  have D:z≠1:=fun h=>by simp[h] at hz
  have V:(fun n:N=>∑k∈Ik 1 n,(1:N->C) k) =O[FT]
    fun n:N=>(n:R)^(1:R):=
   Asymptotics.isBigO_iff.mpr ⟨1,EF fun n=>by simp⟩
  have I:rz z =
    z * ∫t in Ii (1:R),(⌊t⌋₊:C)*(t:C)^(-(z+1)):=by
   have h:=LEI (1:N->C) zo hz
    (LSeriesSummable_one_iff.mpr hz) V
   rw[LSeries_one_eq_riemannZeta hz] at h
   simpa using h
  have i:IntOn (fun t:R=>(t:C)*(t:C)^(-(z+1))) (Ii 1):=by
   have W:IntOn (fun t:R=>t^(-z.re)) (Ii 1):=
    il (by linarith) zO
   refine W.mono' ?_ ?_
   · refine aM ?_ mI
     intro t ht
     have c:CAA (fun w:C=>w^(-(z+1))) (t:C):=
      ((HI (t:C)).cpow_const
       (Oi (by simpa using zO.trans ht))).continuousAt
     exact(C.continuous_ofReal.continuousAt.mul
      (c.comp C.continuous_ofReal.continuousAt)).continuousWithinAt
   · filter_upwards [Ma mI] with t ht
     have T:0<t:=zO.trans ht
     rw[nm,nR,rn T.le,
      Cn T,Cne,aR,OR,
      <-R.rpow_one_add' T.le (by linarith)]
     ring_nf
     exact lr
  have U:IntOn (fun t:R=>(⌊t⌋₊:C)*(t:C)^(-(z+1))) (Ii 1):=by
   refine i.norm.mono' (f:=fun t:R=>(⌊t⌋₊:C)*(t:C)^(-(z+1))) ?_ ?_
   · exact(by fun_prop:Measurable fun t:R=>(⌊t⌋₊:C)*(t:C)^(-(z+1))).aestronglyMeasurable
   · filter_upwards [Ma mI] with t ht
     have T:0<t:=zO.trans ht
     rw[nm,nm,nNC,nR,rn T.le]
     exact mR (fL T.le) (nN _)
  have J:EO (fun t:R=>(t:C)*(t:C)^(-(z+1)))
    (fun t:R=>(t:C)^(-z)) (Ii 1):=by
   intro t ht
   dsimp only
   have T:(t:C)≠0:=C.ofReal_ne_zero.mpr (zO.trans ht).ne'
   conv_lhs => arg 1;rw[<-C.cpow_one (t:C)]
   rw[<-CA _ _ T]
   congr 1
   ring
  have S:∫t in Ii (1:R),
    (((⌊t⌋₊:R)-t:R):C)*(t:C)^(-(z+1)) =
    (∫t in Ii (1:R),(⌊t⌋₊:C)*(t:C)^(-(z+1))) -
     ∫t in Ii (1:R),(t:C)*(t:C)^(-(z+1)):=by
   rw[<-integral_sub U i]
   refine SF mI fun t _=>?_
   simp[sub_mul]
  have v:∫t in Ii (1:R),(t:C)*(t:C)^(-(z+1))=(z-1)⁻¹:=by
   rw[SF mI J]
   exact W28 hz
  dsimp only[F]
  rw[B z,S,mSS,<-I,v,RA D]
  have Y:z-1≠0:=sub_ne_zero.mpr D
  field_simp
  ring
 have E:AN C RZ {z:C | 0<z.re}:=
  differentiable_riemannZeta₀.differentiableOn.analyticOnNhd o
 have e:=E.eqOn_of_preconnected_of_eventuallyEq
  (K.analyticOnNhd o) (cH 0).isPreconnected
  (by norm_num:(2:C)∈ {z:C | 0<z.re}) L hs
 simpa[F,B s] using e
lemma W30{s:C}(hs:0<s.re):
  ‖RZ s‖<=1+‖s‖/s.re:=by
 rw[W29 hs]
 have i:‖∫t in Ii (1:R),
   (((⌊t⌋₊:R)-t:R):C)*(t:C)^(-(s+1))‖<=1/s.re:=by
  calc
   ‖∫t in Ii (1:R),(((⌊t⌋₊:R)-t:R):C)*(t:C)^(-(s+1))‖
    <= ∫t in Ii (1:R),t^(-(s.re+1)):=by
      refine Mn
       (il (by linarith) zO) ?_
      filter_upwards [Ma mI] with t ht
      have T:0<t:=zO.trans ht
      rw[nm,nR,Rn,
       Cn T,Cne,aR,OR]
      have f:|(⌊t⌋₊:R)-t|<=1:=by
       have A:(⌊t⌋₊:R)<=t:=fL T.le
       have B:t<(⌊t⌋₊:R)+1:=lO t
       rw[As (by linarith)]
       linarith
      exact mLL (rN T.le _) f
   _=1/s.re:=by
     rw[IT (by linarith) zO,On]
     ring
 calc
  ‖1+s * ∫t in Ii (1:R),(((⌊t⌋₊:R)-t:R):C)*(t:C)^(-(s+1))‖
   <= ‖(1:C)‖+‖s‖*‖∫t in Ii (1:R),
      (((⌊t⌋₊:R)-t:R):C)*(t:C)^(-(s+1))‖:=
     (NL _ _).trans (by rw[nm])
  _<=1+‖s‖*(1/s.re):=by rw[norm_one];gcongr
  _=1+‖s‖/s.re:=by ring
lemma W31{s:C}(hs:0<s.re):
  ‖rZ s‖<=1+‖s-1‖*(1+‖s‖/s.re):=by
 rw[rZ]
 calc
  ‖1+(s-1)*RZ s‖<= ‖(1:C)‖+‖(s-1)*RZ s‖:=NL _ _
  _=1+‖s-1‖*‖RZ s‖:=by rw[norm_one,nm]
  _<=1+‖s-1‖*(1+‖s‖/s.re):=by gcongr;exact W30 hs
lemma W32{q:N} [NZ q](χ:Dc C q)
  {s:C}(hs:1<s.re):
  ‖((LFn χ) s)⁻¹‖<=(s.re-1)⁻¹+2:=by
 let g:N->C:=fun n=>χ n*(Am n:C)
 have G:∀n:N,‖g n‖<=1:=by
  intro n
  dsimp only[g]
  rw[nm,nIC]
  have O:|(Am n:R)|<=1:=by
   by_cases S:Sf n
   · rw[AS S];simp
   · rw[AM S];simp
  calc
   ‖χ n‖*|(Am n:R)|<=1*1:=
    mM (χ.norm_le_one n) O (aN _) zo
   _=1:=oM 1
 have A:ls g s:=
  LSeriesSummable_of_bounded_of_one_lt_re (m:=1) (fun n _=>G n) hs
 have u:ls (fun n=>χ n) s:= χ.LSeriesSummable_of_one_lt_re hs
 have F:LS.convolution g (fun n=>χ n)=Ld:=by
  funext n
  rw[LS.convolution_def]
  dsimp only
  rcases eN n 0 with rfl | hn0
  · simp[Ld]
  · have U:∑p∈n.divisorsAntidiagonal,g p.1*χ p.2 =
      χ n * ∑p∈n.divisorsAntidiagonal,(Am p.1:C):=by
     rw[mS]
     refine sC rfl fun p hp=>?_
     have M:p.1*p.2=n:=(NA.mp hp).1
     dsimp only[g]
     rw[<-M,cM,map_mul]
     ring
    rw[U]
    have L:∑p∈n.divisorsAntidiagonal,(Am p.1:C) =
      if n=1 then 1 else 0:=by
     have h:=cG (fun f:Af Z=>(f n:C))
      MZ
     rw[am] at h
     push_cast at h
     have E:∑p∈n.divisorsAntidiagonal,(Am p.1:C) =
       ∑p∈n.divisorsAntidiagonal,
        (Am p.1:C)*((Az p.2:N):C):=by
      refine sC rfl fun p hp=>?_
      have P:p.2≠0:=by
       intro h0
       have M:p.1*p.2=n:=(NA.mp hp).1
       rw[h0,mul_zero] at M
       exact hn0 M.symm
      simp[ZA,P]
     rw[E]
     simpa[OA] using h
    rw[L]
    split_ifs with hn1
    · subst hn1;simp[Ld]
    · simp[Ld,hn1]
 have I:LS g s*(LFn χ) s=1:=by
  rw[χ.LFunction_eq_LSeries hs,<-LCC A u,F]
  simp[LSeries_delta]
 have i:((LFn χ) s)⁻¹=LS g s:=
  inv_eq_of_mul_eq_one_left I
 rw[i,LS]
 have D:=TauCeti.sw9 hs
 have B:‖∑' n,Lt g s n‖<=(rz s.re).re:=by
  refine tB D fun n=>?_
  rcases eN n 0 with rfl | hn0
  · simp[ZR (by linarith:-s.re≠0)]
  · rw[Ln,iN hn0,RN (cN n),<-oD]
    exact dR (G n) (rN (cN n) s.re)
 refine B.trans ?_
 have J:(s.re:C)≠1:=by exact_mod_cast hs.ne'
 rw[RA J,aR]
 have H:(((s.re:C)-1)⁻¹).re=(s.re-1)⁻¹:=by
  rw[<-RO,<-CS,<-RI,cr]
 rw[H]
 have K:=(Ca (RZ s.re)).trans
  (W30 (by simpa using zO.trans hs))
 have r:‖(s.re:C)‖/(s.re:C).re=1:=by
  rw[nR,rn (zO.trans hs).le,cr,
   ds (zO.trans hs).ne']
 rw[r] at K
 linarith[lS (RZ s.re).re]
lemma W33{s:C}(hs:1<s.re):
  ‖(rz s)⁻¹‖<=(s.re-1)⁻¹+2:=by
 have h:=W32 (1:Dc C 1) hs
 simpa[DL] using h
lemma W34{s:C}(hs:1<s.re):
  -lD rz s=LS (fun n=>(vM n:C)) s:=by
 have A:=(1:Dc C 1).lDL hs
 rw[DL] at A
 rw[A,nn]
 refine LSeries_congr (s:=s) fun {n} _=>?_
 simp[oA (IU _)]
lemma W35{σ:R}(A:1<σ):
  HasSum (fun n:N=>vM n/(n:R)^σ)
   (-lD rz σ).re:=by
 rw[W34 (by simpa using A)]
 have H:=(AL (s:=(σ:C)) (by simpa)).hasSum
 refine(Ch H).congr_fun fun n=>?_
 rcases eN n 0 with rfl | hn0
 · simp
 · rw[tZ hn0,<-CR,
    <-RC (cN n),Cd,cr]
lemma W36 :
  ∃CC:R,0<=CC ∧ ∀(q:N) [NZ q] (χ:Dc C q) (s:C),
   1<s.re->‖lD (LFn χ) s‖<=(s.re-1)⁻¹+CC:=by
 obtain⟨C0,c⟩:=TauCeti.W12
 let CC:R:=max (max C0 0) ‖-lD rz 2‖
 refine⟨CC,lT (lR C0 0) (LL _ _),fun q _ χ s hs=>?_⟩
 have t:‖lD (LFn χ) s‖<=(-lD rz s.re).re:=by
  rw[χ.lDL hs,NG,LS]
  refine tB (W35 hs) fun n=>?_
  rcases eN n 0 with rfl | hn0
  · simp
  · rw[Ln,iN hn0,Pm,nm,nR,
     rn Av]
    exact dR
     (mLL Av (χ.norm_le_one n))
     (rN (cN n) s.re)
 refine t.trans ?_
 by_cases l:s.re<=2
 · have B:0<s.re-1:=sub_pos.mpr hs
   have D:s.re-1<=1:=by linarith
   have b:=c (s.re-1) B D
   have a:(1:C)+((s.re-1:R):C)=(s.re:C):=by push_cast;ring
   rw[a] at b
   have r:=(Ca _).trans b
   rw[sR,<-RI,cr] at r
   have L:C0<=CC:=lT (LL _ _) (LL _ _)
   linarith[lS ((-lD rz s.re).re-(s.re-1)⁻¹)]
 · push Not at l
   have m:(-lD rz s.re).re<=(-lD rz (2:R)).re:=by
    have S:=W35 hs
    have A:=W35 (by norm_num:(1:R)<2)
    rw[<-S.tsum_eq,<-A.tsum_eq]
    refine S.summable.tsum_le_tsum (fun n=>?_) A.summable
    rcases eN n 0 with rfl | hn0
    · simp
    · refine dL Av (by positivity) ?_
      exact reL (by exact_mod_cast N.one_le_iff_ne_zero.mpr hn0)
       l.le
   have e:(-lD rz (2:R)).re<=CC:=by
    have H:((2:R):C)=(2:C):=by norm_cast
    rw[H]
    exact(lS _).trans ((Ca _).trans (lR _ _))
   have E:0<=(s.re-1)⁻¹:=inv_nonneg.mpr (sub_pos.mpr hs).le
   linarith
lemma W37{q:N} [NZ q]
  {s:C}(hs:1<s.re):
  ‖lD (1:Dc C q).LFunction s-lD rz s‖ <=
   ln q:=by
 have S:s≠1:=fun h=>by simp[h] at hs
 have n:rz s≠0:=rR hs
 have A:∀p∈(pF q),(1:C)-(p:C)^(-s)≠0:=by
  intro p hp
  have H:p.Prime:=pM hp
  have l:‖(p:C)^(-s)‖<1:=by
   rw[cn H.pos,Cne]
   exact Rg (by exact_mod_cast H.one_lt) (by linarith)
  exact sub_ne_zero.mpr fun h=>by rw[<-h,norm_one] at l;exact LI 1 l
 have G:(∏p∈(pF q),((1:C)-(p:C)^(-s)))≠0:=
  Fs.prod_ne_zero_iff.mpr A
 have e:(1:Dc C q).LFunction =ᶠ[𝓝 s]
   fun z=>(∏p∈(pF q),((1:C)-(p:C)^(-z)))*rz z:=by
  filter_upwards [(Is cC cR).mem_nhds hs] with z hz
  have O:z≠1:=fun h=>by simp[h] at hz
  exact DZ O
 have F :
   DA C (fun z=>∏p∈(pF q),((1:C)-(p:C)^(-z))) s:=by
  refine(fa (pF q) fun p hp=>?_).differentiableAt
  have P:(p:C)≠0:=N.cast_ne_zero.mpr (pM hp).ne_zero
  have E:DD C (fun z:C=>(1:C)-(p:C)^(-z)):=fun z =>
   (dC (1:C)).sub ((DI.neg).const_cpow (Oi P))
  exact E.analyticAt s
 have L:lD (1:Dc C q).LFunction s =
   ∑p∈(pF q),lD (fun z=>(1:C)-(p:C)^(-z)) s +
    lD rz s:=by
  rw[W24 e,
   logDeriv_mul s G n F (differentiableAt_riemannZeta S)]
  congr 1
  refine logDeriv_prod A fun p hp=>?_
  have P:(p:C)≠0:=N.cast_ne_zero.mpr (pM hp).ne_zero
  exact(dC (1:C)).sub ((DI.neg).const_cpow (Oi P))
 rw[L,At]
 calc
  ‖∑p∈(pF q),lD (fun z=>(1:C)-(p:C)^(-z)) s‖
   <=∑p∈(pF q),‖lD (fun z=>(1:C)-(p:C)^(-z)) s‖:=nL _ _
  _<=∑p∈(pF q),ln p:=by
    refine sL fun p hp=>?_
    have H:p.Prime:=pM hp
    have P:(p:C)≠0:=N.cast_ne_zero.mpr H.ne_zero
    have hd:HA (fun z:C=>(1:C)-(p:C)^(-z))
      ((ln p:C)*(p:C)^(-s)) s:=by
     have Q:HA (fun z:C=>(p:C)^(-z))
       ((p:C)^(-s)*LG (p:C)*(-1)) s:=
      (HI s).neg.const_cpow (Oi P)
     have T:=(hasDerivAt_const s (1:C)).fun_sub Q
     refine T.congr_deriv ?_
     rw[nCL]
     ring
    rw[logDeriv_apply,hd.deriv,nD,nm,nR,
     rn (Rl p),
     cn H.pos,Cne]
    have M:(2:R)<=(p:R):=by exact_mod_cast H.two_le
    have J:(p:R)^(-s.re)<=(p:R)⁻¹:=by
     rw[<-rNO (p:R)]
     exact reL (by linarith) (by linarith)
    have D:1-(p:R)⁻¹<= ‖(1:C)-(p:C)^(-s)‖:=by
     have t:=nSL (1:C) ((p:C)^(-s))
     rw[norm_one,cn H.pos,Cne] at t
     linarith
    have i:(p:R)⁻¹<=1/2:=by
     rw[oD]
     exact iA ZT M
    have B:0<1-(p:R)⁻¹:=by linarith
    have r:(p:R)⁻¹/(1-(p:R)⁻¹)<=1:=by
     rw[dO B]
     linarith
    calc
     ln p*(p:R)^(-s.re)/‖(1:C)-(p:C)^(-s)‖
      <=ln p*(p:R)⁻¹/(1-(p:R)⁻¹):=by
        refine dLD (by positivity)
         (mL J (Rl p)) B D
     _=ln p*((p:R)⁻¹/(1-(p:R)⁻¹)):=by ring
     _<=ln p*1:=mL r (Rl p)
     _=ln p:=mO _
  _=ln (∏p∈(pF q),(p:R)):=by
    refine(Lo fun p hp=>?_).symm
    exact N.cast_ne_zero.mpr (pM hp).ne_zero
  _<=ln q:=by
    have I:(0:R) < ∏p∈(pF q),(p:R):=
     pp fun p hp=>cP.mpr (pM hp).pos
    have d:∏p∈(pF q),p∣q:=PD q
    have K:(∏p∈(pF q),(p:R))<=q:=by
     rw[<-CP]
     exact_mod_cast LD (np q) d
    exact lL I K
end MeasureTheory.PolynomialSiegelWalfisz
end
end
section
section
open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology
namespace TauCeti
lemma W38(f:R->C){a:R}(ha:0<a)(s:C):
  mn ((Ici a).indicator f) s = ∫(u:R) in Ioi a,(u:C)^(s-1) • f u:=by
 have e:(fun t:R=>(t:C)^(s-1) • (Ici a).indicator f t) =
   (Ici a).indicator (fun t=>(t:C)^(s-1) • f t):=by
  ext t
  by_cases h:t∈Ici a <;> simp[h]
 rw[mn,e,Ms ME,
   ST.inter_eq_right.mpr (ST.Ici_subset_Ioi.mpr ha),MIN]
lemma W39{g:R->C}{r a:R}(ha:0<a){s:C}
  (G:LO g (Ici a))(o:g =O[FT] fun t=>t^r)
  (hs:r<s.re):
  MellinConvergent ((Ici a).indicator g) (-s) ∧
   MellinConvergent (fun t:R=>ln t • (Ici a).indicator g t) (-s) ∧
   HA (mn ((Ici a).indicator g))
    (mn (fun t:R=>ln t • (Ici a).indicator g t) (-s)) (-s):=by
 have H:LO ((Ici a).indicator g) (Ioi 0):=
  by
   rw[locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
   intro K _ hk
   rw[integrableOn_indicator_iff ME]
   exact G.integrableOn_compact_subset ST.inter_subset_left (hk.inter_left isClosed_Ici)
 have T:(Ici a).indicator g =O[FT] fun t=>t^(-(-r)):=by
  rw[nn]
  refine o.congr' ?_ Er
  filter_upwards [Fe a] with t ht
  exact(iM ht g).symm
 have b:(Ici a).indicator g =O[𝓝[>] 0] fun t=>t^(-((-s).re-1)):=by
  apply IsBigO.of_bound 0
  filter_upwards [Ioo_mem_nhdsGT ha] with t ht
  simp only[Si (ST.notMem_Ici.mpr ht.2) g,
   nZ,zero_mul,le_refl]
 have A:(-s).re < -r:=by simpa using hs
 exact⟨mellinConvergent_of_isBigO_rpow H T A b (SO (-s).re),
  mellin_hasDerivAt_of_isBigO_rpow H T A b (SO (-s).re)⟩
lemma W40{g:R->C}{r a:R}(ha:0<a)
  (o:g =O[FT] fun t=>t^r):
  DO C (fun s:C=>∫t in Ii a,g t*(t:C)^(-(s+1)))
   {s | r<s.re}:=by
 classical
 by_cases G:LO g (SIc a)
 · intro s hs
   have H:DA C (fun z:C=>mn ((SIc a).indicator g) (-z)) s:=
    (W39 ha G o hs).2.2.differentiableAt.comp s DI.neg
   simpa only[W38 _ ha,SM,neg_add',mc] using
    H.differentiableWithinAt
 · have A (s:C):
     (∫t in Ii a,g t*(t:C)^(-(s+1)))=0:=by
    apply integral_undef
    intro hi
    apply G
    have i:IntOn (fun t:R=>g t*(t:C)^(-(s+1))) (SIc a):=
     (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hi
    have hc:COO (fun t:R=>(t:C)^(s+1)) (SIc a):=
     C.continuous_ofReal.continuousOn.cpow_const fun t ht =>
      Oi (by simpa using(ha.trans_le (ST.mem_Ici.mp ht)))
    refine(i.locallyIntegrableOn.mul_continuousOn hc isClosed_Ici.isLocallyClosed).congr ?_
    filter_upwards [Ma ME] with t ht
    rw[ma,<-CA _ _ (C.ofReal_ne_zero.mpr
     (ha.trans_le (ST.mem_Ici.mp ht)).ne')]
    simp
   have e:(fun s:C=>∫t in Ii a,g t*(t:C)^(-(s+1))) =
     fun _=>(0:C):=funext A
   rw[e]
   exact differentiableOn_const 0
lemma W41{g:R->C}{r a:R}(ha:0<a)
  (G:LO g (SIc a))(o:g =O[FT] fun t=>t^r){s:C}
  (hs:r<s.re):
  IntOn (fun t:R=>g t*(t:C)^(-(s+1))) (Ii a):=by
 have H:=(W39 ha G o hs).1
 refine(H.mono_set (ISI ha.le)).congr_fun (fun t ht=>?_)
  mI
 dsimp only
 rw[iM (ST.mem_Ici.mpr (ST.mem_Ioi.mp ht).le),SM,mc,
  neg_add']
lemma W42{g:R->C}{CC a:R}(ha:0<a)
  (G:∀t∈Ii a,‖g t‖<=CC)(s:C):
  ∀ᵐ t ∂volume.restrict (Ii a),‖g t*(t:C)^(-(s+1))‖<=CC*t^(-(s.re+1)):=by
 filter_upwards [Ma mI] with t ht
 rw[nm,Cn (ha.trans ht)]
 simp only[Cne,aR,OR]
 exact mR (G t ht) (rN (ha.trans ht).le _)
lemma W43{g:R->C}{CC a:R}(ha:0<a)
  (G:∀t∈Ii a,‖g t‖<=CC){s:C}(hs:0<s.re):
  ‖∫t in Ii a,g t*(t:C)^(-(s+1))‖<=CC*a^(-s.re)/s.re:=by
 calc
  _<= ∫t in Ii a,CC*t^(-(s.re+1)):=
   Mn ((il
    (by linarith:-(s.re+1) < -1) ha).const_mul CC) (W42 ha G s)
  _=CC*a^(-s.re)/s.re:=by
   have e:-(s.re+1)+1 = -s.re:=by ring
   rw[IM,IT (by linarith) ha,e,neg_div_neg_eq,
    Mu]
end TauCeti
end
section
open Finset Filter MeasureTheory Complex Asymptotics
open scoped Topology
namespace Asymptotics
lemma IsBigO.W44{E:Type*} [Norm E]{u:N->E}{r:R}
  (U:u =O[FT] fun n=>(n:R)^r):
  (fun t:R=>u ⌊t⌋₊) =O[FT] (· ^ r):=by
 have m:(fun t:R=>max t 0) =ᶠ[FT] fun t=>t:=by
  filter_upwards [Fe (0:R)] with t ht
  exact max_eq_left ht
 have H:(fun t:R=>(⌊t⌋₊:R)) ~[FT] fun t=>max t 0:=
  isEquivalent_nat_floor.congr_right m.symm
 exact(U.comp_tendsto tendsto_nat_floor_atTop).trans <|
  (H.rpow fun _=>lR _ _).isBigO.congr' Er
   (m.fun_comp fun t=>t^r)
end Asymptotics
namespace TauCeti.LSeries
open Set in
lemma W45{𝕜:Type*} [RCLike 𝕜](c:N->𝕜)(m:N):
  LO (fun t:R=>∑k∈Ik m ⌊t⌋₊,c k) (Ici 0):=by
 simpa using locallyIntegrableOn_mul_sum_Icc c lr (m:=m) (locallyIntegrableOn_const 1)
lemma W46(f:N->C){r:R}
  (o:(fun n=>∑k∈Ik 1 n,f k) =O[FT] fun n=>(n:R)^r):
  DO C
   (fun s:C=>s * ∫t in Ii (1:R),(∑k∈Ik 1 ⌊t⌋₊,f k)*(t:C)^(-(s+1)))
   {s | r<s.re}:=
 differentiableOn_id.mul <|
  W40 op o.W44
lemma W47(f:N->C){r:R}
  (o:(fun n=>∑k∈Ik 1 n,f k) =O[FT] fun n=>(n:R)^r){s:C}(hs:r<s.re):
  IntOn (fun t:R=>(∑k∈Ik 1 ⌊t⌋₊,f k)*(t:C)^(-(s+1)))
   (Ii 1):=
 W41 op
  ((W45 f 1).mono_set (ST.Ici_subset_Ici.mpr zo))
  o.W44 hs
lemma W48(f:N->C){CC:R}
  (F:∀n,‖∑k∈Ik 1 n,f k‖<=CC){s:C}(hs:0<s.re):
  ‖s * ∫t in Ii (1:R),(∑k∈Ik 1 ⌊t⌋₊,f k) *
   (t:C)^(-(s+1))‖<=CC*‖s‖/s.re:=by
 have h:=W43 (g:=fun t:R=>∑k∈Ik 1 ⌊t⌋₊,f k) op
  (fun _ _=>F _) hs
 rw[On,mO] at h
 rw[nm,mc CC,Mu]
 exact mL h (nN _)
lemma W49(f:N->C){CC:R}
  (F:∀k≠0,‖f k‖<=CC){x:R}(hx:1<=x):
  ∫t in si 1 x,‖∑k∈Ik 1 ⌊t⌋₊,f k‖*t^(-2:R)<=CC*ln x:=by
 have c:0<=CC:=(nN _).trans (F 1 oZ)
 have i:IntOn (fun t:R=>CC*t⁻¹) (si 1 x):=by
  refine Integrable.const_mul ?_ CC
  exact(continuousOn_inv₀.mono fun t (ht:t∈ic 1 x) =>
   (zO.trans_le ht.1).ne').integrableOn_Icc.mono_set If
 calc
  _<= ∫t in si 1 x,CC*t⁻¹:=by
   refine integral_mono_of_nonneg ((ae_restrict_iff' me).2 (ae_of_all _
    fun t ht=>mN (nN _) (rN (zO.trans ht.1).le _)))
    i ((ae_restrict_iff' me).2 (ae_of_all _ fun t ht=>?_))
   have T:0<t:=zO.trans ht.1
   have s:‖∑k∈Ik 1 ⌊t⌋₊,f k‖<=CC*t:=
    calc
     _<=∑_k∈Ik 1 ⌊t⌋₊,CC:=(nL _ _).trans
      (sL fun k hk=>F k (N.one_le_iff_ne_zero.1 (mcI.1 hk).1))
     _<=CC*t:=by
      simpa[mc] using mL (fL T.le) c
   calc
    _<=CC*t*t^(-2:R):=mR s (rN T.le _)
    _=CC*t⁻¹:=by
     rw[RN T.le,RT]
     field_simp
  _=CC*ln x:=by
   rw[IM,<-iL hx,
    IP op (by linarith),de]
end TauCeti.LSeries
end
section
open Finset Filter Asymptotics
namespace DirichletCharacter
variable {NN:N}
lemma W50{RR:Type*} [Field RR]{NN:N}
  (χ:Dc RR NN)(A:χ≠1):
  ∑n∈rg NN,χ n=0:=by
 obtain rfl | _:=eq_zero_or_neZero NN
 · simp
 rw[<-Zm.bv3 (fun n:N=>χ n)]
 simpa only[Zn] using MulChar.sum_eq_zero_of_ne_one A
lemma W51{RR:Type*} [Field RR]
  (χ:Dc RR NN)(A:χ≠1)(n:N):
  ∑k∈rg n,χ k = ∑k∈rg (n % NN),χ k:=by
 have H:FP (fun n:N=>∑k∈rg n,χ k) NN:=by
  intro n
  dsimp only
  rw[AC n NN,sum_range_add,χ.W50 A,zA]
  simp
 exact(H.map_mod_nat n).symm
section Level
variable [NZ NN]
lemma W52{F:Type*} [NormedField F]
  (χ:Dc F NN)(A:χ≠1)(n:N):
  ‖∑k∈Ik 1 n,χ k‖<=(NN:R):=by
 have s:∑k∈Ik 1 n,χ k = ∑k∈rg (n+1),χ k:=by
  rw[N.range_succ_eq_Icc_zero,<-insert_Icc_add_one_left_eq_Icc n.zero_le]
  simp[χ.map_zero' (by rintro rfl;exact A (ee _ _))]
 rw[s,χ.W51 A]
 calc
  _<=∑_∈rg ((n+1) % NN),(1:R):=
   (nL _ _).trans (sL fun k _=>χ.norm_le_one k)
  _<=(NN:R):=by simpa using(cL.mpr (N.mod_lt (n+1) (np NN)).le :
   (((n+1) % NN:N):R)<=NN)
lemma W53{F:Type*} [NormedField F]
  (χ:Dc F NN)(A:χ≠1):
  (fun n:N=>∑k∈Ik 1 n,χ k) =O[FT] fun _=>(1:R):=
 isBigO_iff.mpr ⟨NN,EF fun n=>by simpa using χ.W52 A n⟩
end Level
end DirichletCharacter
end
section
open Finset Filter MeasureTheory Complex Asymptotics
open scoped Topology
namespace DirichletCharacter
variable {NN:N} [NZ NN](χ:Dc C NN)
lemma W54(B:χ≠1){s:C}(hs:0<s.re):
  (LFn χ) s =
   s * ∫t in Ii (1:R),(∑k∈Ik 1 ⌊t⌋₊,χ k)*(t:C)^(-(s+1)):=by
 have A:(fun n:N=>∑k∈Ik 1 n,χ k) =O[FT] fun n=>(n:R)^(0:R):=by
  simpa only[rrp] using χ.W53 B
 have o:IsOpen {z:C | 0<z.re}:=Is cC cR
 have F:=TauCeti.LSeries.W46 _ A
 have e:(LFn χ) =ᶠ[𝓝 (2:C)]
   fun z=>z * ∫t in Ii (1:R),(∑k∈Ik 1 ⌊t⌋₊,χ k) *
    (t:C)^(-(z+1)):=by
  filter_upwards [(Is cC cR).mem_nhds
   (by norm_num:(2:C)∈ {z:C | 1<z.re})] with z hz
  rw[LF χ hz]
  exact LEI _ lr (lTT zO hz)
   (χ.LSeriesSummable_of_one_lt_re hz) A
 have hL:=(Dd B).differentiableOn.analyticOnNhd o
 exact(hL.eqOn_of_preconnected_of_eventuallyEq
  (F.analyticOnNhd o) (cH 0).isPreconnected
  (by norm_num:(2:C)∈ {z:C | 0<z.re}) e) hs
lemma W55(A:χ≠1){s:C}(hs:0<s.re):
  ‖(LFn χ) s‖<=(NN:R)*‖s‖/s.re:=by
 rw[χ.W54 A hs]
 exact TauCeti.LSeries.W48 _ (χ.W52 A) hs
lemma W56(B:χ≠1):
  ‖(LFn χ) 1‖<=1+ln NN:=by
 set f:R->C:=fun t=>(∑k∈Ik 1 ⌊t⌋₊,χ k)*(t:C)^(-((1:C)+1)) with hf
 have A:(1:R)<=NN:=N.one_le_cast.mpr NZ.one_le
 have D:(0:R)<NN:=zO.trans_le A
 have H {t:R} (ht:0<t):‖f t‖=‖∑k∈Ik 1 ⌊t⌋₊,χ k‖*t^(-2:R):=by
  rw[hf,nm,Cn ht]
  norm_num
 have o:(fun n:N=>∑k∈Ik 1 n,χ k) =O[FT] fun n=>(n:R)^(0:R):=by
  simpa only[rrp] using χ.W53 B
 have i:IntOn f (Ii 1):=
  TauCeti.LSeries.W47 _ o (s:=1) (by simp)
 have l:‖∫t in si 1 (NN:R),f t‖<=ln NN:=by
  refine(norm_integral_le_integral_norm _).trans ?_
  rw[SF me fun t ht=>H (zO.trans ht.1)]
  simpa only[oM] using
   TauCeti.LSeries.W49 _ (fun k _=>χ.norm_le_one k) A
 have I:‖∫t in Ii (NN:R),f t‖<=1:=by
  have h:=TauCeti.W43 D
   (fun t _=>χ.W52 B ⌊t⌋₊) (s:=1) (by simp)
  simpa[hf,rNO,D.ne'] using h
 rw[χ.W54 B (by simp),oM,<-ST.Ioc_union_Ioi_eq_Ioi A,
  setIntegral_union (ST.Ioc_disjoint_Ioi lr) mI
   (i.mono_set IF) (i.mono_set (ISI A))]
 exact(NL _ _).trans (by linarith)
end DirichletCharacter
end
section
namespace TauCeti.LSeries
@[simp]
lemma term_star(f:N->C)(s:C)(n:N):
  Lt (star f) ((starRingEnd C) s) n=star (Lt f s n):=by
 rcases eN n 0 with rfl | hn
 · simp
 · simp[tZ hn,
    C.cpow_conj (n:C) s (by simp[Rp.symm])]
lemma W57(f:N->C)(s:C):
  LS (star f) ((starRingEnd C) s)=star (LS f s):=by
 simp only[LS,funext (term_star f s),tsum_star]
end TauCeti.LSeries
end
section
open Complex Filter
open scoped Topology ComplexConjugate
namespace DirichletCharacter
variable {NN:N} [NZ NN](χ:Dc C NN)
lemma W58{s:C}(hs:s≠1):
  χ⁻¹.LFunction (conj s)=conj ((LFn χ) s):=by
 have S {z:C} (hz:1<z.re):
   χ⁻¹.LFunction z=conj ((LFn χ) (conj z)):=by
  rw[LF _ hz,LF _ (by simpa using hz)]
  have B:(fun n:N=>χ⁻¹ n)=star (fun n:N=>χ n):=by
   ext n
   exact(MulChar.star_apply' χ n).symm
  rw[B]
  simpa only[sD,cj] using
   TauCeti.LSeries.W57 (fun n:N=>χ n) (conj z)
 have H:AN C χ⁻¹.LFunction ({1}ᶜ:ST C):=
  Da
   (fun z hz=>(dAL _ _ (.inl hz)).differentiableWithinAt)
   iOS
 have A:AN C (conj ∘ (LFn χ) ∘ conj) ({1}ᶜ:ST C):=by
  apply Da _ iOS
  intro z hz
  have E:conj z≠1:=fun h=>hz (by simpa using cG conj h)
  simpa using(dAL χ (conj z) (.inl E)).conj_conj.differentiableWithinAt
 have e:=H.eqOn_of_preconnected_of_eventuallyEq A
  (isConnected_compl_singleton_of_one_lt_rank
   (rank_real_complex ▸ N.one_lt_ofNat) 1).isPreconnected (by simp:(2:C)∈({1}ᶜ:ST C))
  (eventually_of_mem
   ((Is cC cR).mem_nhds (by norm_num:1<(2:C).re))
   (fun z hz=>S hz))
 have D:conj s∈({1}ᶜ:ST C):=fun h=>hs (by simpa using cG conj h)
 simpa using e D
lemma W59{s:C}(hs:s≠1∨χ≠1):
  χ⁻¹.LFunction (conj s)=conj ((LFn χ) s):=by
 rcases hs with hs | hχ
 · exact W58 χ hs
 · have H:Ct (fun z=>χ⁻¹.LFunction (conj z)):=
    (Dd (inv_ne_one.mpr hχ)).continuous.comp continuous_conj
   have A:Ct (fun z=>conj ((LFn χ) z)):=
    continuous_conj.comp (Dd hχ).continuous
   exact congrFun (H.ext_on (dense_compl_singleton 1) A
    (fun z hz=>W58 χ hz)) s
@[simp]
lemma W60(s:C):
  χ⁻¹.LFunction (conj s)=0↔ (LFn χ) s=0:=by
 by_cases h:s=1∧χ=1
 · rcases h with ⟨rfl,rfl⟩
   simp
 · rw[W59 χ (not_and_or.mp h),map_eq_zero]
variable {χ}
lemma W61(A:(IQ χ)){s:C}
  (hs:s≠1∨χ≠1):(LFn χ) (conj s)=conj ((LFn χ) s):=by
 simpa only[A.inv] using W59 χ hs
@[simp]
lemma W62(A:(IQ χ))(x:R)
  (hx:x≠1∨χ≠1):((LFn χ) x).im=0:=by
 have h:=W61 A (s:=x) (by simpa using hx)
 rw[Cc] at h
 exact conj_eq_iff_im.mp h.symm
lemma W63(A:(IQ χ))(s:C):
  (LFn χ) (conj s)=0↔ (LFn χ) s=0:=by
 simpa only[A.inv] using W60 χ s
end DirichletCharacter
end
end
section
namespace TauCeti.LSeries
def W64 (z:C):R:=3+4*z.re+(z^2).re
lemma W65(z:C):
  W64 z=3+4*z.re+(z^2).re:=rfl
lemma W66{z:C}(hz:‖z‖<=1):
  0<= W64 z:=by
 have h:z.re*z.re+z.im*z.im<=1:=by
  rw[<-nA,nS]
  exact pow_le_one₀ (nN _) hz
 rw[W65,sq,cmu]
 nlinarith[sQ (z.re+1)]
end TauCeti.LSeries
end
section
section
open Complex ComplexConjugate Finset Filter Metric Real Set Topology
namespace MeasureTheory.PolynomialSiegelWalfisz
section ThreeFourOne
lemma W67{q:N} [NZ q](χ:Dc C q)
  {σ:R}(A:1<σ)(t:R):
  0<=3*(-lD rz σ).re +
   4*(-lD (LFn χ) ((σ:C)+t*I)).re +
   (-lD (χ^2).LFunction ((σ:C)+(2*t:R)*I)).re:=by
 have D:1<(σ:C).re:=by simpa using A
 have E:1<((σ:C)+t*I).re:=by simpa using A
 have F:1<((σ:C)+(2*t:R)*I).re:=by simpa using A
 have M:-lD rz σ =
   LS (fun n=>(vM n:C)) σ:=
  W34 D
 have O:-lD (LFn χ) ((σ:C)+t*I) =
   LS ((fun n:N=>(χ n:C))*(fun n:N=>(vM n:C))) ((σ:C)+t*I):=by
  rw[χ.lDL E,nn]
 have L:-lD (χ^2).LFunction ((σ:C)+(2*t:R)*I) =
   LS ((fun n:N=>((χ^2) n:C))*(fun n:N=>(vM n:C))) ((σ:C)+(2*t:R)*I):=by
  rw[(χ^2).lDL F,nn]
 rw[M,O,L]
 have v:ls (fun n=>(vM n:C)) σ:=
  AL D
 have S:=lm χ E
 have s:=lm (χ^2) F
 have H:ss fun n =>
   (Lt (fun n=>(vM n:C)) σ n).re:=
  (Ch v.hasSum).summable
 have B:ss fun n =>
   (Lt ((fun n:N=>(χ n:C))*(fun n:N=>(vM n:C))) ((σ:C)+t*I) n).re:=
  (Ch S.hasSum).summable
 have u:ss fun n =>
   (Lt ((fun n:N=>((χ^2) n:C))*(fun n:N=>(vM n:C)))
    ((σ:C)+(2*t:R)*I) n).re:=
  (Ch s.hasSum).summable
 rw[LS,LS,LS,
  rT v,rT S,rT s,
  <-tL,<-tL,
  <-(H.mul_left 3).tsum_add (B.mul_left 4),
  <-((H.mul_left 3).add (B.mul_left 4)).tsum_add u]
 refine tN fun n=>?_
 rcases eN n 0 with rfl | hn0
 · simp
 · have J:(0:R)<n:=cP.mpr (pZ hn0)
   have c:(n:C)≠0:=N.cast_ne_zero.mpr hn0
   let z:C:= χ n*(n:C)^(-(t*I))
   have G:‖z‖<=1:=by
    dsimp only[z]
    rw[nm,cn (pZ hn0)]
    simp only[Cne,cmu,cr,I_re,mul_zero,ri,I_im,mO,su,
     neg_zero,rrp,mO]
    exact χ.norm_le_one n
   have p:(n:C)^(σ:C)=(((n:R)^σ:R):C):=by
    rw[<-CR,<-RC J.le]
   have T:(Lt (fun n=>(vM n:C)) σ n).re =
     vM n/(n:R)^σ:=by
    rw[tZ hn0,p,Cd,cr]
   have Q:(Lt ((fun n:N=>(χ n:C))*(fun n:N=>(vM n:C))) ((σ:C)+t*I) n).re =
     vM n/(n:R)^σ*z.re:=by
    rw[tZ hn0,Pm,CA _ _ c,p]
    have e:χ n*(vM n:C) /
       ((((n:R)^σ:R):C)*(n:C)^(t*I)) =
      (((vM n/(n:R)^σ:R):C))*z:=by
     dsimp only[z]
     rw[cg,RD]
     ring
    rw[e,Cr]
   have U:(Lt ((fun n:N=>((χ^2) n:C))*(fun n:N=>(vM n:C)))
      ((σ:C)+(2*t:R)*I) n).re =
     vM n/(n:R)^σ*(z^2).re:=by
    rw[tZ hn0,Pm,CA _ _ c,p]
    have V:(χ^2) (n:Zm q)=(χ (n:Zm q))^2:=
     MulChar.pow_apply' χ TZ (n:Zm q)
    have P:(n:C)^(-((2*t:R)*I))=((n:C)^(-(t*I)))^2:=by
     rw[<-C.cpow_nat_mul]
     congr 1
     push_cast
     ring
    have e:(χ^2) n*(vM n:C) /
       ((((n:R)^σ:R):C)*(n:C)^((2*t:R)*I)) =
      (((vM n/(n:R)^σ:R):C))*z^2:=by
     dsimp only[z]
     rw[V,MP,<-P,cg,RD]
     ring
    rw[e,Cr]
   rw[T,Q,U]
   have K:3*(vM n/(n:R)^σ) +
     4*(vM n/(n:R)^σ*z.re) +
     vM n/(n:R)^σ*(z^2).re =
     (vM n/(n:R)^σ) *
      TauCeti.LSeries.W64 z:=by
    rw[TauCeti.LSeries.W65]
    ring
   rw[K]
   exact mN (DN Av (by positivity))
    (TauCeti.LSeries.W66 G)
lemma W68{q:N} [NZ q]{χ:Dc C q}
  (J:(IQ χ)){σ:R}(I:1<σ):
  0<=(-lD rz σ).re+(-lD (LFn χ) σ).re:=by
 have A:1<(σ:C).re:=by simpa using I
 have F:-lD rz σ =
   LS (fun n=>(vM n:C)) σ:=
  W34 A
 have G:-lD (LFn χ) σ=LS ((fun n:N=>(χ n:C))*(fun n:N=>(vM n:C))) σ:=by
  rw[χ.lDL A,nn]
 rw[F,G]
 have S:ls (fun n=>(vM n:C)) σ:=
  AL A
 have s:=lm χ A
 have B:ss fun n =>
   (Lt (fun n=>(vM n:C)) σ n).re:=
  (Ch S.hasSum).summable
 have D:ss fun n =>
   (Lt ((fun n:N=>(χ n:C))*(fun n:N=>(vM n:C))) σ n).re:=
  (Ch s.hasSum).summable
 rw[LS,LS,rT S,rT s,<-B.tsum_add D]
 refine tN fun n=>?_
 rcases eN n 0 with rfl | hn0
 · simp
 · have H:(0:R)<n:=cP.mpr (pZ hn0)
   have p:(n:C)^(σ:C)=(((n:R)^σ:R):C):=by
    rw[<-CR,<-RC H.le]
   rw[tZ hn0,tZ hn0,Pm,p,
    Cd,Cd,cr,rMR]
   have E:0<=1+(χ n).re:=by
    rcases J n with h | h | h <;> simp[h]
   have e:vM n/(n:R)^σ +
     (χ n).re*vM n/(n:R)^σ =
     (1+(χ n).re)*(vM n/(n:R)^σ):=by ring
   rw[e]
   exact mN E (DN Av (by positivity))
end ThreeFourOne
lemma W69(a b:R):
  (((a:C)+(b:C)*I)⁻¹).re=a/(a^2+b^2):=by
 rw[iR,nA]
 simp only[aR,cr,cmu,I_re,mul_zero,ri,I_im,mO,su,
  AZ,add_im,mul_im,zA]
 ring
lemma W70:ln 20<=3:=by
 have e:=R.exp_one_gt_d9
 have A:(2.718:R)^3<=ex 3:=by
  rw[show(3:R)=((3:N):R)*1 by norm_num,Re]
  exact pL (by norm_num) (by linarith) 3
 exact(logLE (by norm_num)).mpr
  (by linarith[show(20:R)<=(2.718:R)^3 by norm_num])
lemma W71:ln 12<=3:=
 (lL (by norm_num) (by norm_num)).trans W70
lemma W72:ln 10<=3:=
 (lL (by norm_num) (by norm_num)).trans W70
lemma W73 :
  dl 1=rZ:=by
 funext z
 by_cases hz:z=1
 · subst hz;simp[dl]
 · simp only[dl,LC,
    uN hz,DL,
    rm hz]
   rw[<-ma,Ml (sub_ne_zero.mpr hz),oM]
lemma W74{α β γ K lg:R}
  (A:0<α)(I:0<= β)(J:0<= γ)(G:1<=K)(g:1<=lg)
  (H:(β+γ)/α<K)
  (B:0<= -α*(K^2*lg)+β*lg+γ*K):False:=by
 have D:α*K^2*lg<= β*lg+γ*K:=by linarith
 have d:(β+γ)*(K*lg)-(β*lg+γ*K) =
   β*lg*(K-1)+γ*K*(lg-1):=by ring
 have n:0<= β*lg*(K-1)+γ*K*(lg-1):=by
  have k:0<=K-1:=by linarith
  have L:0<=lg-1:=by linarith
  positivity
 have E:β*lg+γ*K<=(β+γ)*(K*lg):=by linarith
 have l:β+γ<α*K:=by
  have h:=(DF A).mp H
  linarith
 have p:0<K*lg:=by positivity
 have F:(β+γ)*(K*lg)<α*K^2*lg:=by
  have:=mLR l p
  linarith
 linarith
lemma W75{η t:R}(B:0<η)(j:η<=1/16)
  (T:Fs C)
  (W:∀ρ∈T,ρ∈cB ((1+η:R)+t*I) (1/4)∧rZ ρ=0):
  (-lD rz ((1+η:R)+t*I)).re <=
   (((η:C)+(t:C)*I)⁻¹).re +
    200*ln (6*(|t|+4)/η) -
    ∑ρ∈T,((((1+η:R)+t*I)-ρ)⁻¹).re:=by
 let s0:C:=(1+η:R)+t*I
 have r:s0.re=1+η:=by simp[s0]
 have m:s0.im=t:=by simp[s0]
 have s:1<s0.re:=by linarith
 have S:s0≠1:=fun h=>by simp[h] at s
 have e:rz s0≠0:=rR s
 have n:rZ s0≠0:=by
  intro D
  have:=rm S
  rw[D,mul_zero] at this
  exact e this
 have u:s0-1=(η:C)+(t:C)*I:=by
  apply ce <;> simp[s0]
 have o:η<= ‖s0-1‖:=by
  have A:=Ca (s0-1)
  have V:(s0-1).re=η:=by rw[u];simp
  rw[V] at A
  exact(lS η).trans A
 have i:‖(rZ s0)⁻¹‖<=2/η^2:=by
  have q:(rZ s0)⁻¹=(s0-1)⁻¹*(rz s0)⁻¹:=by
   have h:=rm S
   have A:rZ s0=(s0-1)*rz s0:=by
    rw[h,<-ma,Ml (sub_ne_zero.mpr S),oM]
   rw[A,Mv]
  rw[q,nm,nI]
  have A:‖s0-1‖⁻¹<= η⁻¹:=iA B o
  have E:‖(rz s0)⁻¹‖<=2/η:=by
   have b:=W33 s
   rw[r,ad] at b
   have Y:(2:R)<= η⁻¹:=by rw[lc ZT B];linarith
   calc
    ‖(rz s0)⁻¹‖<= η⁻¹+2:=b
    _<= η⁻¹+η⁻¹:=by linarith
    _=2/η:=by ring
  calc
   ‖s0-1‖⁻¹*‖(rz s0)⁻¹‖<= η⁻¹*(2/η):=
    mM A E (nN _) (by positivity)
   _=2/η^2:=by ring
 let M:R:=2*ln (6*(|t|+4)/η)
 have K:0<M:=by
  dsimp only[M]
  have g:1<6*(|t|+4)/η:=by rw[od B];linarith[aN t]
  exact mP tw (lp g)
 have b:∀z∈cB s0 (1/2),‖rZ z‖<=ex M*‖rZ s0‖:=by
  intro z hz
  have d:‖z-s0‖<=1/2:=by simpa[Mm,dN] using hz
  have c:1/2<=z.re:=by
   have:=(Ca (z-s0)).trans d
   rw[sR,r] at this
   linarith[(al.mp this).1]
  have X:z.re<=2:=by
   have:=(Ca (z-s0)).trans d
   rw[sR,r] at this
   linarith[(al.mp this).2]
  have a:|z.im|<= |t|+1/2:=by
   have:=(Cab (z-s0)).trans d
   rw[sI,m] at this
   linarith[aS z.im t]
  have f:‖z‖<= |t|+3:=by
   calc
    ‖z‖<= |z.re|+|z.im|:=CN z
    _<=2+(|t|+1/2):=by rw[Ab (by linarith)];linarith
    _<= |t|+3:=by linarith
  have P:‖z-1‖<= |t|+2:=by
   calc
    ‖z-1‖<= |z.re-1|+|z.im|:=by
     simpa[sR,sI] using CN (z-1)
    _<=1+(|t|+1/2):=by
     have:|z.re-1|<=1:=al.mpr ⟨by linarith,by linarith⟩
     linarith
    _<= |t|+2:=by linarith
  have L:‖rZ z‖<=18*(|t|+4)^2:=by
   have D:=W31 (by linarith:0<z.re)
   have v:‖z‖/z.re<=2*(|t|+3):=by
    rw[di (by linarith:0<z.re)]
    nlinarith[aN t]
   have A:1+‖z‖/z.re<=2*|t|+7:=by linarith
   have E:‖z-1‖*(1+‖z‖/z.re)<=(|t|+2)*(2*|t|+7):=
    mM P A (by positivity) (by positivity)
   nlinarith[aN t]
  have F:ex M=(6*(|t|+4)/η)^2:=by
   dsimp only[M]
   rw[show(2:R)*ln (6*(|t|+4)/η) =
     ((2:N):R)*ln (6*(|t|+4)/η) by norm_num,
    Re,eL (by positivity)]
  rw[F]
  have p:0<‖rZ s0‖:=norm_pos_iff.mpr n
  rw[<-di p,dI,<-nI]
  calc
   ‖rZ z‖*‖(rZ s0)⁻¹‖
    <=(18*(|t|+4)^2)*(2/η^2):=
      mM L i (nN _) (by positivity)
   _=(6*(|t|+4)/η)^2:=by ring
 have G:∀ρ∈cB s0 ((1/2:R)/2),rZ ρ=0->ρ.re<= s0.re:=by
  intro ρ _ hρ0
  by_contra hgt
  push Not at hgt
  have l:1<ρ.re:=s.trans hgt
  have O:ρ≠1:=fun h=>by simp[h] at l
  have:=rm O
  rw[hρ0,mul_zero] at this
  exact rR l this
 have U:∀ρ∈T,ρ∈cB s0 ((1/2:R)/2)∧rZ ρ=0:=by
  intro ρ hρ
  rw[show(1/2:R)/2=1/4 by norm_num]
  exact W ρ hρ
 have H:=W27 (RR:=1/2) (by norm_num) K
  (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd iu |>.mono (Set.subset_univ _))
  n b G T U
 have J:-lD rz s0=(s0-1)⁻¹-lD rZ s0:=by
  have A:=TauCeti.W10 S e
  rw[W73] at A
  linear_combination -A
 rw[J,sR,u]
 have Q:50*M/(1/2)=200*ln (6*(|t|+4)/η):=by
  dsimp only[M];ring
 rw[Q] at H
 linarith
lemma W76{q:N} [NZ q]
  {χ:Dc C q}(A:χ≠1){η t:R}(B:0<η)(c:η<=1/16)
  (T:Fs C)
  (Q:∀ρ∈T,ρ∈cB ((1+η:R)+t*I) (1/4)∧(LFn χ) ρ=0):
  (-lD (LFn χ) ((1+η:R)+t*I)).re <=
   100*ln (4*(q:R)*(|t|+3)/η) -
    ∑ρ∈T,((((1+η:R)+t*I)-ρ)⁻¹).re:=by
 let s0:C:=(1+η:R)+t*I
 have S:s0.re=1+η:=by simp[s0]
 have m:s0.im=t:=by simp[s0]
 have s:1<s0.re:=by linarith
 have n:(LFn χ) s0≠0:=
  χ.LFunction_ne_zero_of_one_le_re (Oi A) s.le
 have K:(0:R)<q:=cP.mpr (np q)
 have i:‖((LFn χ) s0)⁻¹‖<=2/η:=by
  have b:=W32 χ s
  rw[S,ad] at b
  have l:(2:R)<= η⁻¹:=by rw[lc ZT B];linarith
  calc
   ‖((LFn χ) s0)⁻¹‖<= η⁻¹+2:=b
   _<= η⁻¹+η⁻¹:=by linarith
   _=2/η:=by ring
 let M:R:=ln (4*(q:R)*(|t|+3)/η)
 have F:0<M:=by
  dsimp only[M]
  have Y:(1:R)<=q:=by exact_mod_cast np q
  have g:1<4*(q:R)*(|t|+3)/η:=by
   rw[od B];nlinarith[aN t]
  exact lp g
 have b:∀z∈cB s0 (1/2),‖(LFn χ) z‖<=ex M*‖(LFn χ) s0‖:=by
  intro z hz
  have d:‖z-s0‖<=1/2:=by simpa[Mm,dN] using hz
  have W:1/2<=z.re:=by
   have:=(Ca (z-s0)).trans d
   rw[sR,S] at this
   linarith[(al.mp this).1]
  have U:z.re<=2:=by
   have:=(Ca (z-s0)).trans d
   rw[sR,S] at this
   linarith[(al.mp this).2]
  have V:|z.im|<= |t|+1/2:=by
   have:=(Cab (z-s0)).trans d
   rw[sI,m] at this
   linarith[aS z.im t]
  have O:‖z‖<= |t|+3:=by
   calc
    ‖z‖<= |z.re|+|z.im|:=CN z
    _<=2+(|t|+1/2):=by rw[Ab (by linarith)];linarith
    _<= |t|+3:=by linarith
  have L:‖(LFn χ) z‖<=2*(q:R)*(|t|+3):=by
   have P:= χ.W55 A (by linarith:0<z.re)
   refine P.trans ?_
   rw[di (by linarith:0<z.re)]
   have X:(q:R)*‖z‖<=(q:R)*(|t|+3):=
    mL O K.le
   have u:(q:R)*(|t|+3)<=2*(q:R)*(|t|+3)*z.re:=by
    have a:0<=(q:R)*(|t|+3):=by positivity
    nlinarith
   linarith
  have D:ex M=4*(q:R)*(|t|+3)/η:=eL (by positivity)
  rw[D]
  have p:0<‖(LFn χ) s0‖:=norm_pos_iff.mpr n
  rw[<-di p,dI,<-nI]
  calc
   ‖(LFn χ) z‖*‖((LFn χ) s0)⁻¹‖
    <=(2*(q:R)*(|t|+3))*(2/η):=
      mM L i (nN _) (by positivity)
   _=4*(q:R)*(|t|+3)/η:=by ring
 have E:∀ρ∈cB s0 ((1/2:R)/2),(LFn χ) ρ=0->ρ.re<= s0.re:=by
  intro ρ _ hρ0
  by_contra hgt
  push Not at hgt
  exact χ.LFunction_ne_zero_of_one_le_re (Oi A) (s.trans hgt).le hρ0
 have J:∀ρ∈T,ρ∈cB s0 ((1/2:R)/2)∧(LFn χ) ρ=0:=by
  intro ρ hρ
  rw[show(1/2:R)/2=1/4 by norm_num]
  exact Q ρ hρ
 have H:=W27 (RR:=1/2) (by norm_num) F
  ((Dd A).differentiableOn.analyticOnNhd iu
   |>.mono (Set.subset_univ _))
  n b E T J
 have G:50*M/(1/2)=100*ln (4*(q:R)*(|t|+3)/η):=by
  dsimp only[M];ring
 rw[G] at H
 simpa[s0] using H
lemma W77{a B K:R}
  (F:0<a)(b:1<=B)(k:1<=K)
  (A:a<=12*B):
  ln (a/(1/(K^2*(ln B+2))))<=3*(ln B+2)+2*K:=by
 let lg:R:=ln B+2
 have H:2<=lg:=by
  have:0<=ln B:=lN b
  dsimp only[lg];linarith
 have E:ln lg<=lg:=(rl (by linarith)).trans (by linarith)
 have D:ln (K^2)<=2*K:=by
  rw[lP];push_cast
  linarith[rl (by linarith:0<K)]
 have l:a/(1/(K^2*lg))<=((12*B)*K^2)*lg:=by
  rw[div_div_eq_mul_div,de]
  have m:a*(K^2*lg)<=(12*B)*(K^2*lg):=
   mR A (by positivity)
  linarith
 calc
  ln (a/(1/(K^2*lg)))
   <=ln (((12*B)*K^2)*lg):=lL (by positivity) l
  _=ln 12+ln B+ln (K^2)+ln lg:=by
   rw[lM (by positivity) (by positivity),
    lM (by positivity) (by positivity),
    lM (by positivity) (by positivity)]
  _<=3+(lg-2)+2*K+lg:=by linarith[W71]
  _<=3*lg+2*K:=by linarith
lemma W78{q:N} [NZ q]
  {χ:Dc C q}(j:χ≠1)(A:(IQ χ))
  {s:C}(l:(LFn χ) s=0)(y:s.re<1)(Q:s.im≠0)
  {M0 K:R}(Y:0<=M0)(v:64<=K)(w:100000+20*M0<=K)
  (T:∀u:R,0<u->u<=1 ->
   (-lD rz (1+u:R)).re<=u⁻¹+M0)
  {η:R}(d:η=1/(K^2*(ln ((q:R)*(|s.im|+3))+2)))
  (k:1-s.re<= η/10)(P:|s.im|<2*η):False:=by
 have z:(1:R)<=q:=by exact_mod_cast np q
 have B:1<=(q:R)*(|s.im|+3):=by nlinarith[aN s.im]
 let lg:R:=ln ((q:R)*(|s.im|+3))+2
 have m:2<=lg:=by
  have:0<=ln ((q:R)*(|s.im|+3)):=lN B
  dsimp only[lg];linarith
 have p:0<η:=by rw[d];positivity
 have E:4*η<=1/16:=by
  rw[d,mv,df (by positivity) (by norm_num)]
  nlinarith
 have D:η⁻¹=K^2*lg:=by rw[d];simp[lg]
 have M:conj s≠s:=fun h=>Q (C.conj_eq_iff_im.mp h)
 have J:(LFn χ) (conj s)=0:=
  (Dc.W63 A s).mpr l
 have S:=W68 A (by linarith:1<1+4*η)
 have f:=T (4*η) (by positivity) (by linarith)
 have H:s∈cB (((1+4*η:R):C)+(0:R)*I) (1/4):=by
  rw[Mm,dN]
  simp only[cz,zero_mul,AZ]
  calc
   ‖s-((1+4*η:R):C)‖<= |s.re-(1+4*η)|+|s.im|:=by
    simpa[sR,sI] using
     CN (s-((1+4*η:R):C))
   _=(4*η+(1-s.re))+|s.im|:=by rw[Ag (by linarith)];ring
   _<=1/4:=by linarith
 have O:conj s∈cB (((1+4*η:R):C)+(0:R)*I) (1/4):=by
  rw[Mm,dN] at H ⊢
  simp only[cz,zero_mul,AZ] at H ⊢
  have e:conj s-((1+4*η:R):C)=conj (s-((1+4*η:R):C)):=by
   rw[map_sub,Cc]
  rwa [e,nj]
 have L:=W76 j (η:=4*η) (t:=0)
  (by positivity) E {s,conj s} (fun ρ hρ=>by
    rcases Fs.mem_insert.mp hρ with rfl | hρ'
    · exact⟨H,l⟩
    · rw[Fs.mem_singleton.mp hρ'];exact⟨O,J⟩)
 simp only[cz,zero_mul,AZ,Fs.sum_pair M.symm] at L
 have V:((((1+4*η:R):C)-s)⁻¹).re =
   (4*η+(1-s.re))/((4*η+(1-s.re))^2+s.im^2):=by
  have e:((1+4*η:R):C)-s =
    ((4*η+(1-s.re):R):C)+((-s.im:R):C)*I:=by
   apply ce <;> simp;ring
  rw[e,W69,neg_sq]
 have W:((((1+4*η:R):C)-conj s)⁻¹).re =
   (4*η+(1-s.re))/((4*η+(1-s.re))^2+s.im^2):=by
  have e:((1+4*η:R):C)-conj s =
    ((4*η+(1-s.re):R):C)+(s.im:C)*I:=by
   apply ce <;> simp;ring
  rw[e,W69]
 rw[V,W] at L
 have U:8/(21*η) <=
   2*((4*η+(1-s.re))/((4*η+(1-s.re))^2+s.im^2)):=by
  have r:s.im^2<=4*η^2:=by
   have:=sq_le_sq' (by linarith[aN s.im]) P.le
   rw[sq_abs] at this
   nlinarith
  have n:(4*η+(1-s.re))^2+s.im^2<=21*η^2:=by nlinarith
  have x:0<(4*η+(1-s.re))^2+s.im^2:=by positivity
  calc
   8/(21*η)=2*((4*η)/(21*η^2)):=by field_simp;ring
   _<=2*((4*η+(1-s.re))/((4*η+(1-s.re))^2+s.im^2)):=by gcongr;linarith
 have o:ln (4*(q:R)*(|(0:R)|+3)/(4*η))<=3*lg+2*K:=by
  have G:4*(q:R)*(|(0:R)|+3)/(4*η)=(3*(q:R))/η:=by
   simp;ring
  rw[G,d]
  exact W77 (by positivity) B (by linarith)
   (by nlinarith[aN s.im])
 have X:0<= -(1/10:R)*(K^2*lg)+(300+M0)*lg+200*K:=by
  have g:(4*η)⁻¹=1/4*η⁻¹:=by ring
  have i:8/(21*η)=8/21*η⁻¹:=by ring
  have c:(1/4-8/21:R)<= -(1/10:R):=by norm_num
  have a:(1/4-8/21)*η⁻¹<= -(1/10:R)*η⁻¹:=
   mR c (by positivity)
  have F:M0<=M0*lg:=lMR Y (by linarith)
  rw[<-D]
  linarith only[S,f,L,U,o,g,i,a,F]
 have b:(300+M0+200)/(1/10:R)<K:=by linarith
 exact W74 (by norm_num) (by positivity) (by norm_num)
  (by linarith) (by linarith) b X
lemma W79{q:N} [NZ q]
  {χ:Dc C q}(he:χ≠1)
  {s:C}(z:(LFn χ) s=0)(hg:s.re<1)
  {M0 K:R}(j:0<=M0)(H:64<=K)(v:100000+20*M0<=K)
  (T:∀u:R,0<u->u<=1 ->
   (-lD rz (1+u:R)).re<=u⁻¹+M0)
  {η:R}(d:η=1/(K^2*(ln ((q:R)*(|s.im|+3))+2)))
  (hf:1-s.re<= η/10)
  (V:¬ ((IQ χ)∧|s.im|<2*η)):False:=by
 have G:(0:R)<q:=cP.mpr (np q)
 have Q:(1:R)<=q:=by exact_mod_cast np q
 have A:1<=(q:R)*(|s.im|+3):=by nlinarith[aN s.im]
 let lg:R:=ln ((q:R)*(|s.im|+3))+2
 have B:2<=lg:=by
  have:0<=ln ((q:R)*(|s.im|+3)):=lN A
  dsimp only[lg];linarith
 have p:0<η:=by rw[d];positivity
 have l:η<=1/16:=by
  rw[d,df (by positivity) (by norm_num)]
  nlinarith
 have P:η⁻¹=K^2*lg:=by rw[d];simp[lg]
 have b:=W67 χ (by linarith:1<1+η) s.im
 have hd:=T η p (by linarith)
 have i:s∈cB ((1+η:R)+s.im*I) (1/4):=by
  rw[Mm,dN]
  have e:s-((1+η:R)+s.im*I)=(((s.re-(1+η):R):C)):=by
   apply ce <;> simp
  rw[e,nR,Rn,Ag (by linarith)]
  linarith
 have L:=W76 he p l {s}
  (fun ρ hρ=>by rw[Fs.mem_singleton.mp hρ];exact⟨i,z⟩)
 simp only[Sn] at L
 have Y:((((1+η:R)+s.im*I)-s)⁻¹).re=(η+(1-s.re))⁻¹:=by
  have e:((1+η:R)+s.im*I)-s=(((η+(1-s.re):R):C)):=by
   apply ce <;> simp;ring
  rw[e,<-RI,cr]
 rw[Y] at L
 have X:40/(11*η)<=4*(η+(1-s.re))⁻¹:=by
  have x:0<η+(1-s.re):=by linarith
  rw[di (by positivity)]
  have h2:=(lI x).mpr (by linarith:(10/11:R)*(η+(1-s.re))<= η)
  have:40/11<=4*(η/(η+(1-s.re))):=by linarith
  calc
   40<=4*(η/(η+(1-s.re)))*11:=by linarith
   _=4*(η+(1-s.re))⁻¹*(11*η):=by ring
 have o:ln (4*(q:R)*(|s.im|+3)/η)<=3*lg+2*K:=by
  rw[d]
  exact W77 (by positivity) A (by linarith)
   (by nlinarith[aN s.im])
 have ha:(-lD (χ^2).LFunction ((1+η:R)+(2*s.im:R)*I)).re <=
   1/(17*η)+200*(3*lg+2*K)+lg:=by
  by_cases S:χ^2=1
  · have c:(IQ χ):=MulChar.isQuadratic_iff_sq_eq_one.mpr S
    have E:2*η<= |s.im|:=nt.mp fun hc=>V ⟨c,hc⟩
    rw[S]
    have F:=(Ca _).trans
     (W37 (q:=q)
      (s:=((1+η:R)+(2*s.im:R)*I)) (by simpa using p))
    have J:=W75 (t:=2*s.im) p l ∅ (by simp)
    simp only[sE,SZ] at J
    have a:(((η:C)+((2*s.im:R):C)*I)⁻¹).re<=1/(17*η):=by
     rw[W69,df (by positivity) (by positivity)]
     have y:4*η^2<= s.im^2:=by
      have M:=sq_le_sq' (by linarith only[aN s.im,p,E]) E
      rw[sq_abs] at M
      nlinarith only[M]
     nlinarith only[y,p]
    have D:ln (6*(|2*s.im|+4)/η)<=3*lg+2*K:=by
     rw[d]
     refine W77 (by positivity) A
      (by linarith only[H]) ?_
     rw[AB,aP tw]
     nlinarith only[Q,aN s.im]
    have g:ln q<=lg:=by
     dsimp only[lg]
     have hb:(q:R)<=(q:R)*(|s.im|+3):=
      lMR G.le (by linarith only[aN s.im])
     linarith only[lL G hb]
    rw[sR] at F
    have W:(-lD (1:Dc C q).LFunction
      ((1+η:R)+(2*s.im:R)*I)).re <=
      (-lD rz ((1+η:R)+(2*s.im:R)*I)).re+ln q:=by
     simp only[Cne]
     linarith only[(al.mp F).1]
    linarith only[W,J,a,D,g]
  · have O:=W76 S (t:=2*s.im) p l ∅ (by simp)
    simp only[sE,SZ] at O
    have D:ln (4*(q:R)*(|2*s.im|+3)/η)<=3*lg+2*K:=by
     rw[d]
     refine W77 (by positivity) A
      (by linarith only[H]) ?_
     rw[AB,aP tw]
     nlinarith only[Q,aN s.im]
    have n:0<=1/(17*η):=by positivity
    linarith only[O,D,n,B,H]
 have f:0<= -(1/2:R)*(K^2*lg)+(1801+3*M0)*lg+1200*K:=by
  have r:3*(η⁻¹+M0) +
    (400*(3*lg+2*K)-40/(11*η)) +
    (1/(17*η)+200*(3*lg+2*K)+lg) =
    (3+1/17-40/11)*η⁻¹+3*M0+1801*lg+1200*K:=by
   field_simp;ring
  have w:(3+1/17-40/11:R)<= -(1/2:R):=by norm_num
  have k:(3+1/17-40/11)*η⁻¹<= -(1/2:R)*η⁻¹:=
   mR w (by positivity)
  have U:3*M0<=3*M0*lg:=
   lMR (by positivity) (by linarith only[B])
  rw[<-P]
  linarith only[b,hd,L,X,o,ha,r,k,U]
 have m:(1801+3*M0+1200)/(1/2:R)<K:=by linarith only[v,j]
 exact W74 (by norm_num) (by positivity) (by norm_num)
  (by linarith only[H]) (by linarith only[B]) m f
lemma W80 :
  ∃c:R,0<c ∧ ∀(q:N) [NZ q] (χ:Dc C q),χ≠1 ->
   ∀s:C,1-c/(ln ((q:R)*(|s.im|+3))+2)<= s.re ->
    (¬ (IQ χ)∨s.im≠0)->(LFn χ) s≠0:=by
 obtain⟨Cζ,D⟩:=TauCeti.W12
 let M0:R:=max Cζ 0
 have A:0<=M0:=lR _ _
 let K:R:=max (100000+20*M0) 64
 have H:64<=K:=lR _ _
 have B:100000+20*M0<=K:=LL _ _
 let c:R:=1/(10*K^2)
 refine⟨c,by positivity,fun q _ χ hχ s hs hcond hL0=>?_⟩
 by_cases r:1<= s.re
 · exact χ.LFunction_ne_zero_of_one_le_re (Oi hχ) r hL0
 push Not at r
 let lg:R:=ln ((q:R)*(|s.im|+3))+2
 let η:R:=1/(K^2*lg)
 have S:1-s.re<= η/10:=by
  have:c/lg=η/10:=by dsimp only[c,η];field_simp
  linarith
 have t:∀u:R,0<u->u<=1 ->
   (-lD rz (1+u:R)).re<=u⁻¹+M0:=by
  intro u hu0 hu1
  have b:=D u hu0 hu1
  have e:=(Ca _).trans b
  rw[sR,<-RI,cr] at e
  have E:((1+u:R):C)=1+(u:C):=by push_cast;ring
  rw[E]
  linarith[lS ((-lD rz (1+(u:C))).re-u⁻¹),LL Cζ 0]
 by_cases Q:(IQ χ)∧|s.im|<2*η
 · exact W78 hχ Q.1 hL0 r
    (hcond.resolve_left (not_not.mpr Q.1)) A H B t rfl
    S Q.2
 · exact W79 hχ hL0 r A H B t rfl
    S Q
lemma W81 :
  ∃CC:R,0<CC ∧ ∀(q:N) [NZ q] (χ:Dc C q),χ≠1 ->
   ∀(r T:R),0<r->r<=1/20->1<=T ->
    (∀w:C,1-3*r<=w.re->|w.im|<=T+1->(LFn χ) w≠0) ->
    ∀z:C,1-r<=z.re->z.re<=2->|z.im|<=T ->
     ‖lD (LFn χ) z‖<=CC*(ln ((q:R)*(T+4)/r)+1)/r:=by
 obtain⟨C1,O,F⟩:=W36
 let CC:R:=max 30 (4+C1)
 refine⟨CC,by positivity,fun q _ χ hχ r T hr0 hr20 hT hzf z hz_lo hz_hi Y=>?_⟩
 have f:(1:R)<=q:=by exact_mod_cast np q
 have P:0<=ln ((q:R)*(T+4)/r):=
  lN (by rw[OD hr0];nlinarith)
 by_cases B:1+r/4<=z.re
 · have b:=F q χ z (by linarith)
   have v:(z.re-1)⁻¹<=4/r:=by
    calc
     (z.re-1)⁻¹<=(r/4)⁻¹:=iA (by positivity) (by linarith)
     _=4/r:=by ring
   have U:C1<=C1/r:=by rw[lI hr0];nlinarith
   have c:4+C1<=CC:=lR _ _
   calc
    ‖lD (LFn χ) z‖<=(z.re-1)⁻¹+C1:=b
    _<=4/r+C1/r:=by linarith
    _=(4+C1)*1/r:=by ring
    _<=CC*(ln ((q:R)*(T+4)/r)+1)/r:=by
     refine dR ?_ hr0.le
     exact mM c (by linarith) zo (by positivity)
 · push Not at B
   let s0:C:=((1+r/4:R):C)+(z.im:C)*I
   let RR:R:=5*r
   have K:0<RR:=by positivity
   have s:s0.re=1+r/4:=by simp[s0]
   have i:s0.im=z.im:=by simp[s0]
   have S:1<s0.re:=by linarith
   have E:(LFn χ) s0≠0:=
    χ.LFunction_ne_zero_of_one_le_re (Oi hχ) S.le
   have n:‖((LFn χ) s0)⁻¹‖<=5/r:=by
    have b:=W32 χ S
    rw[s,ad] at b
    have X:(2:R)<=1/r:=by rw[lI hr0];linarith
    calc
     ‖((LFn χ) s0)⁻¹‖<=(r/4)⁻¹+2:=b
     _=4/r+2:=by ring
     _<=4/r+1/r:=by linarith
     _=5/r:=by ring
   let M:R:=ln (10*(q:R)*(T+4)/r)
   have D:0<M:=lp (by rw[od hr0];nlinarith)
   have b:∀w∈cB s0 RR,‖(LFn χ) w‖<=ex M*‖(LFn χ) s0‖:=by
    intro w hw
    have d:‖w-s0‖<=5*r:=by simpa[Mm,dN,RR] using hw
    have e:1/2<=w.re:=by
     have:=(Ca (w-s0)).trans d
     rw[sR,s] at this
     linarith[(al.mp this).1]
    have V:w.re<=2:=by
     have:=(Ca (w-s0)).trans d
     rw[sR,s] at this
     linarith[(al.mp this).2]
    have W:|w.im|<=T+1:=by
     have:=(Cab (w-s0)).trans d
     rw[sI,i] at this
     linarith[aS w.im z.im]
    have G:‖w‖<=T+4:=by
     calc
      ‖w‖<= |w.re|+|w.im|:=CN w
      _<=2+(T+1):=by rw[Ab (by linarith)];linarith
      _<=T+4:=by linarith
    have L:‖(LFn χ) w‖<=2*(q:R)*(T+4):=by
     have J:= χ.W55 hχ (by linarith:0<w.re)
     refine J.trans ?_
     rw[di (by linarith:0<w.re)]
     have a:(q:R)*‖w‖<=(q:R)*(T+4):=
      mL G (by positivity)
     have u:(q:R)*(T+4)<=2*(q:R)*(T+4)*w.re:=by
      have j:0<=(q:R)*(T+4):=by positivity
      nlinarith
     linarith
    rw[eL (by positivity)]
    have p:0<‖(LFn χ) s0‖:=norm_pos_iff.mpr E
    rw[<-di p,dI,<-nI]
    calc
     ‖(LFn χ) w‖*‖((LFn χ) s0)⁻¹‖
      <=(2*(q:R)*(T+4))*(5/r):=
        mM L n (nN _) (by positivity)
     _=10*(q:R)*(T+4)/r:=by ring
   have A:∀w∈cB s0 (RR/2),(LFn χ) w≠0:=by
    intro w hw
    have d:‖w-s0‖<=5*r/2:=by simpa[Mm,dN,RR] using hw
    have e:1-3*r<=w.re:=by
     have:=(Ca (w-s0)).trans d
     rw[sR,s] at this
     linarith[(al.mp this).1]
    have W:|w.im|<=T+1:=by
     have:=(Cab (w-s0)).trans d
     rw[sI,i] at this
     linarith[aS w.im z.im]
    exact hzf w e W
   have H:z∈cB s0 (RR/4):=by
    rw[Mm,dN]
    have Q:z-s0=(((z.re-(1+r/4):R):C)):=by
     apply ce <;> simp[s0]
    rw[Q,nR,Rn,Ag (by linarith)]
    dsimp only[RR];linarith
   have l:=W26 K D
    ((Dd hχ).differentiableOn.analyticOnNhd iu
     |>.mono (Set.subset_univ _))
    b A z H
   have m:M<=ln ((q:R)*(T+4)/r)+3:=by
    dsimp only[M]
    rw[show 10*(q:R)*(T+4)/r=10*((q:R)*(T+4)/r) by ring,
     lM (by norm_num) (by positivity)]
    linarith[W72]
   have g:(30:R)<=CC:=LL _ _
   calc
    ‖lD (LFn χ) z‖<=50*M/(5*r):=l
    _=10*M/r:=by ring
    _<=10*(ln ((q:R)*(T+4)/r)+3)/r:=by gcongr
    _<=30*(ln ((q:R)*(T+4)/r)+1)/r:=by
     refine dR ?_ hr0.le;linarith
    _<=CC*(ln ((q:R)*(T+4)/r)+1)/r:=by gcongr
end MeasureTheory.PolynomialSiegelWalfisz
end
end
section
open Complex
open scoped Real
open Filter Topology
lemma Filter.Tendsto.W82{ι α:Type*} [TopologicalSpace α] [Preorder α]
  [ClosedIciTopology α] [AddZeroClass α] [SeparatelyContinuousAdd α]{l:Filter ι} [l.NeBot]
  {e:ι->α}
  (E:ft e l (𝓝 0)){v K:α}(h:∀ᶠ i in l,v<=K+e i):v<=K:=
 ge_of_tendsto (by simpa using E.const_add K) h
namespace Complex
lemma W83{c:R}(hc:c≠0)(t:R):(c:C)+t*I≠0:=
 fun h=>hc (by simpa using cG Cre h)
end Complex
namespace TauCeti.LSeries
lemma W84(a:N->C)(s:C)(n:N):
  Ct fun t:R=>Lt a (s+t*I) n:=by
 have H:Ct fun t:R=>s+(t:C)*I:=by fun_prop
 exact continuous_iff_continuousAt.mpr fun t=>CAA.comp
  (g:=fun z:C=>Lt a z n)
  (LS.hasDerivAt_term a n (s+(t:C)*I)).continuousAt H.continuousAt
end TauCeti.LSeries
namespace Real
lemma W85{u v:R}(h:0<u/v):
  Ra (u/v)+Ra (v/u)=π/2:=by
 rw[<-ID u v,arctan_inv_of_pos h]
 ring
end Real
namespace TauCeti
lemma W86{c B T:R}(hc:0<c)(D:0<B)
  (t:0<T):
  2*I*((Ra (c/T):C)-(Ra (-B/T):C))
   + I*(2*(Ra (T/c):C))-I*(2*(Ra (T / -B):C))
   = 2*π*I:=by
 have A:(Ra (c/T):C)+Ra (T/c)=π/2:=
  mod_cast R.W85 (dP hc t)
 have b:(Ra (B/T):C)+Ra (T/B)=π/2:=
  mod_cast R.W85 (dP D t)
 rw[nv,Ar,div_neg,Ar]
 simp only[Of]
 linear_combination (2*I)*A+(2*I)*b
end TauCeti
namespace TauCeti
open Complex Filter MeasureTheory Topology
open scoped Real
variable {x c:R}
def W87 (x c t:R):C:=
 (x:C)^((c:C)+t*I)/((c:C)+t*I)
@[simp]
lemma W88(c t:R):W87 1 c t=((c:C)+t*I)⁻¹:=by
 rw[W87,RO,oC,inv_eq_one_div]
lemma W89(x c t:R):
  W87 x c t=(x:C)^((c:C)+t*I)/((c:C)+t*I):=(rfl)
@[simp]
lemma W90(c t:R):W87 0 c t=0:=by
 rw[W89,cz]
 by_cases H:(c:C)+t*I=0
 · rw[H,div_zero]
 · rw[ZC H,zero_div]
lemma W91(hx:0<x)(c t:R):
  ‖W87 x c t‖=x^c/rt (c^2+t^2):=by
 rw[W87,nD,Cn hx,
  C.norm_add_mul_I]
 simp
lemma W92(hx:x≠0)(hc:c≠0):
  Ct (W87 x c):=by
 have H:Ct fun t:R => (c:C)+t*I:=
  cC.add (C.continuous_ofReal.mul cC)
 have p:Ct fun s:C => (x:C)^s:=
  continuous_iff_continuousAt.2 fun _ => continuousAt_const_cpow (mod_cast hx)
 exact(p.comp H).div H fun t => C.W83 hc t
lemma W93(hx:x≠0)(hc:c≠0)(a b:R):
  In (W87 x c) volume a b:=
 (W92 hx hc).intervalIntegrable a b
def W94 (x c T:R):C:=
 ((2*π:R):C)⁻¹ * ∫t in -T..T,W87 x c t
lemma W95(x c T:R):
  W94 x c T=((2*π:R):C)⁻¹ * ∫t in -T..T,W87 x c t:=
 (rfl)
@[simp]
lemma W96(c T:R):W94 0 c T=0:=by
 simp[W95]
lemma W97(hc:c≠0)(t:R):
  HA
   (fun u:R => (Ra (u/c):C)-I/2*(ln (c^2+u^2):C))
   (W87 1 c t) t:=by
 have p:(0:R)<c^2+t^2:=by positivity
 have H:HA (fun u:R => Ra (u/c)) (c/(c^2+t^2)) t:=by
  have h:=((HI t).div_const c).arctan
  simp only[iE] at h
  convert h using 1
  field_simp
 have l:HA (fun u:R => ln (c^2+u^2)) (2*t/(c^2+t^2)) t:=by
  have s:HA (fun u:R => c^2+u^2) (2*t) t:=
   ((hasDerivAt_pow 2 t).const_add (c^2)).congr_deriv (by norm_num)
  exact s.log p.ne'
 have h:=H.ofReal_comp.sub (l.ofReal_comp.const_mul (I/2))
 refine h.congr_deriv ?_
 have P:((c:C)^2+(t:C)^2)≠0:=by
  exact_mod_cast(by exact_mod_cast p.ne':((c^2+t^2:R):C)≠0)
 rw[W88]
 refine el ?_
 push_cast
 field_simp
 ring_nf
 rw[Iq]
 ring
lemma W98(hc:c≠0)(T:R):
  W94 1 c T=(π⁻¹*Ra (T/c):R):=by
 have i:(∫t in -T..T,W87 1 c t)
   = ((Ra (T/c):C)-I/2*(ln (c^2+T^2):C))
    - ((Ra (-T/c):C)-I/2*(ln (c^2+(-T)^2):C)):=
  ii
   (fun u _ => W97 hc u)
   (W93 oZ hc _ _)
 rw[W94,i,nv,Ar,neg_sq]
 have p:(π:C)≠0:=mod_cast Rp
 push_cast
 field_simp
 ring
variable {T a b:R}
def Pf (x:R)(s:C):C:=(x:C)^s/s
lemma W99(x c t:R):
  W87 x c t=Pf x ((c:C)+t*I):=rfl
lemma W100(s:C):Pf 1 s=s⁻¹:=by
 rw[Pf,RO,oC,inv_eq_one_div]
lemma W101(t:T≠0)(σ:R):(σ:C)+T*I≠0:=
 fun h => t (by simpa using cG Im h)
lemma W102(hx:0<x)(s:C):‖Pf x s‖=x^s.re/‖s‖:=by
 rw[Pf,nD,Cn hx]
lemma W103(hx:0<x){s:C}(hs:s.re≠0):
  ‖Pf x s‖<=x^s.re/|s.re|:=by
 rw[W102 hx]
 gcongr
 exact Ca s
lemma W104(hx:0<x){s:C}(hs:s.im≠0):
  ‖Pf x s‖<=x^s.re/|s.im|:=by
 rw[W102 hx]
 gcongr
 exact Cab s
lemma W105(hx:x≠0):
  DD C fun s:C => (x:C)^s:=
 differentiable_id.const_cpow (Oi (C.ofReal_ne_zero.2 hx))
lemma W106(hx:x≠0){s:C}(hs:s≠0):
  DA C (Pf x) s:=
 ((W105 hx) s).div DI hs
lemma W107(hx:x≠0){g:R->C}(G:Ct g)
  (A:∀t,g t≠0):Ct fun t => Pf x (g t):=
 (((W105 hx).continuous).comp G).div G A
lemma W108(hx:x≠0){g:R->C}(A:Ct g)
  (G:∀t,g t≠0)(u v:R):
  In (fun t => Pf x (g t)) volume u v:=
 (W107 hx A G).intervalIntegrable u v
lemma W109(T:R):Ct fun σ:R => (σ:C)+T*I:=
 C.continuous_ofReal.add cC
lemma W110(c:R):Ct fun t:R => (c:C)+t*I:=
 cC.add (C.continuous_ofReal.mul cC)
lemma W111(hx:0<x)(X:x≠1)(a b:R):
  (∫σ in a..b,x^σ)=(x^b-x^a)/ln x:=by
 have l:ln x≠0:=R.log_ne_zero_of_pos_of_ne_one hx X
 have H:∀σ:R,HA (fun u:R => x^u/ln x) (x^σ) σ:=fun σ => by
  refine(((HI σ).const_rpow hx).div_const (ln x)).congr_deriv ?_
  simp only[iE]
  field_simp
 rw[ii (fun σ _ => H σ)
  ((cw hx.ne').intervalIntegrable a b),sub_div]
lemma W112(hx:0<x)(t:T≠0)(A:a<=b):
  ‖∫σ in a..b,Pf x ((σ:C)+T*I)‖<=(∫σ in a..b,x^σ)/|T|:=by
 rw[<-iv]
 refine ino A (.of_forall fun σ _ => ?_)
  (((cw hx.ne').div_const _).intervalIntegrable a b)
 simpa using W104 hx (s:=(σ:C)+T*I) (by simpa using t)
lemma W113(hx:0<x)(hc:c≠0)(A:0<=T):
  ‖∫t in (-T)..T,Pf x ((c:C)+t*I)‖<=x^c/|c| *(2*T):=by
 have h:=nC
  (f:=fun t:R => Pf x ((c:C)+t*I)) (C:=x^c/|c|) (a:= -T) (b:=T)
  fun t _ => by simpa using W103 hx (s:=(c:C)+t*I) (by simpa using hc)
 have l:|T - -T|=2*T:=by
  rw[sub_neg_eq_add,Ab (by linarith:(0:R)<=T+T)]
  ring
 rwa [l] at h
lemma W114(hx:0<x)(hc:0<c)
  (A:0<=T){b:R}
  (hb:c<= |b|):‖∫t in (-T)..T,Pf x ((b:C)+t*I)‖<=x^b/c*(2*T):=by
 have B:b≠0:=by
  rintro rfl
  rw[az] at hb
  linarith
 refine(W113 (c:=b) hx B A).trans ?_
 gcongr
lemma W115(f:C->C)(a b T:R)
  (F:DO C f (uI a b ×ℂ uI (-T) T)):
  ((∫σ in a..b,f ((σ:C)+(-T:R)*I)) - ∫σ in a..b,f ((σ:C)+(T:R)*I))
    + I*(∫t in (-T)..T,f ((b:C)+t*I))-I * ∫t in (-T)..T,f ((a:C)+t*I)
   = 0:=by
 have h:=Ci f ⟨a,-T⟩ ⟨b,T⟩
  (by simpa using F)
 simpa[SM] using h
lemma norm_I_mul(z:C):‖I*z‖=‖z‖:=by
 rw[nm,ni,oM]
lemma W116(u v w:C):‖u-v+I*w‖<= ‖u‖+‖v‖+‖w‖:=by
 refine(NL _ _).trans ?_
 rw[norm_I_mul]
 gcongr
 exact NO u v
lemma W117(hx:x≠0)(hc:0<c){B:R}
  (b:c<=B)(T:R):
  DO C (Pf x) (uI c B ×ℂ uI (-T) T):=by
 intro s hs
 refine(W106 hx ?_).differentiableWithinAt
 have r:s.re∈uI c B:=hs.1
 rw[SU b] at r
 have p:0<s.re:=ll hc r.1
 exact nP p
lemma W118(hx:0<x)(X:x<1)
  (t:0<T){B:R}(b:c<=B){u:R}(a:|u|=T):
  ‖∫σ in c..B,Pf x ((σ:C)+u*I)‖<=x^c/(T*|ln x|):=by
 have U:u≠0:=fun h=>t.ne' (by rw[<-a,h,az])
 have H:ln x<0:=R.log_neg hx X
 refine(W112 hx U b).trans ?_
 have f:(x^B-x^c)/ln x=(x^c-x^B)/|ln x|:=by
  rw[Ag H]
  ring
 rw[a,W111 hx X.ne,f]
 have A:0<=x^B:=rN hx.le B
 calc (x^c-x^B)/|ln x|/T<=x^c/|ln x|/T:=by
       gcongr
       linarith
   _=x^c/(T*|ln x|):=by ring
lemma W119(hx:0<x)(X:x<1)(hc:0<c)
  (A:0<T):
  ‖∫t in (-T)..T,Pf x ((c:C)+t*I)‖<=2*(x^c/(T*|ln x|)):=by
 have key:∀B,c<=B->‖∫t in (-T)..T,Pf x ((c:C)+t*I)‖
   <=2*(x^c/(T*|ln x|))+x^B/c*(2*T):=by
  intro B hcB
  have b:0<B:=ll hc hcB
  have E:=W115 (Pf x) c B T
   (W117 hx.ne' hc hcB T)
  have F:I * ∫t in (-T)..T,Pf x ((c:C)+t*I)
    = ((∫σ in c..B,Pf x ((σ:C)+(-T:R)*I))
      - ∫σ in c..B,Pf x ((σ:C)+(T:R)*I))
     + I * ∫t in (-T)..T,Pf x ((B:C)+t*I):=by
   linear_combination -E
  have H:∀u:R,|u|=T ->
    ‖∫σ in c..B,Pf x ((σ:C)+u*I)‖<=x^c/(T*|ln x|):=
   fun _ habs=>W118 hx X A hcB habs
  have f:‖∫t in (-T)..T,Pf x ((B:C)+t*I)‖<=x^B/c*(2*T):=
   W114 hx hc A.le (by rwa [aP b])
  rw[<-norm_I_mul (∫t in (-T)..T,Pf x ((c:C)+t*I)),F]
  refine(W116 _ _ _).trans ?_
  have G:=H (-T) (by rw[ag,aP A])
  have h₂:=H T (aP A)
  linarith
 have D:ft (fun B:R=>x^B*(2*T/c)) FT (𝓝 0):=by
  simpa using(tendsto_rpow_atTop_of_base_lt_one x (by linarith) X).mul_const (2*T/c)
 refine ft.W82 D ?_
 filter_upwards [Fe c] with B hB
 simpa[dD,Mu] using key B hB
lemma W120(hx:0<x)(X:x<1)(hc:0<c)
  (A:0<T):‖W94 x c T‖<=x^c/(π*T*|ln x|):=by
 have hL:0< |ln x|:=abs_pos.2 (R.log_neg hx X).ne
 have H:‖((2*π:R):C)⁻¹‖=(2*π)⁻¹:=by
  rw[nI,nR,Rn,aP (by positivity)]
 rw[W94,nm,H]
 simp only[W99]
 calc (2*π)⁻¹*‖∫t in (-T)..T,Pf x ((c:C)+t*I)‖
    <=(2*π)⁻¹*(2*(x^c/(T*|ln x|))):=by
       gcongr
       exact W119 hx X hc A
   _=x^c/(π*T*|ln x|):=by
       have D:π≠0:=Rp
       have B:T≠0:=A.ne'
       have L:|ln x|≠0:=hL.ne'
       field_simp
def W121 (x:R):C->C:=De (fun s:C => (x:C)^s) 0
lemma W122{s:C}(hs:s≠0):
  W121 x s=Pf x s-Pf 1 s:=by
 rw[W121,dNN _ hs,Sl,W100,Pf,C.cpow_zero,
  SZ,sub_div,oD]
lemma W123(hx:x≠0):DD C (W121 x):=by
 rw[W121,<-dU]
 exact(cd Filter.univ_mem).2
  (W105 hx).differentiableOn
lemma W124(hx:0<x){g:R->C}(A:Ct g)
  (G:∀t,g t≠0)(u v:R):
  (∫t in u..v,W121 x (g t))
   = (∫t in u..v,Pf x (g t)) - ∫t in u..v,Pf 1 (g t):=by
 rw[<-iS (W108 hx.ne' A G u v)
  (W108 oZ A G u v)]
 exact iC fun t _ => W122 (G t)
lemma W125(hc:c≠0)(T:R):
  (∫t in (-T)..T,Pf 1 ((c:C)+t*I))=2*Ra (T/c):=by
 have h:=W98 hc T
 rw[W94] at h
 simp only[W99] at h
 have p:((2*π:R):C)≠0:=by simp
 have A:=cG (fun z:C => ((2*π:R):C)*z) h
 simp only[<-ma,Ml p,oM] at A
 rw[A]
 have B:(π:C)≠0:=mod_cast Rp
 push_cast
 field_simp
lemma W126(t:T≠0)(a b:R):
  ((∫σ in a..b,Pf 1 ((σ:C)+(-T:R)*I))
    - ∫σ in a..b,Pf 1 ((σ:C)+(T:R)*I))
   = 2*I*((Ra (b/T):C)-(Ra (a/T):C)):=by
 have H:∀u:R,u≠0 ->
   In (fun σ:R => Pf 1 ((σ:C)+u*I)) volume a b:=fun u hu =>
  W108 oZ (W109 u)
   (W101 hu) a b
 rw[<-iS (H _ (neg_ne_zero.2 t)) (H _ t)]
 have A:∀σ:R,HA (fun u:R => 2*I*(Ra (u/T):C))
   (Pf 1 ((σ:C)+(-T:R)*I)-Pf 1 ((σ:C)+(T:R)*I)) σ:=by
  intro σ
  have B:HA (fun u:R => Ra (u/T)) (T/(T^2+σ^2)) σ:=by
   have h:=((HI σ).div_const T).arctan
   simp only[iE] at h
   refine h.congr_deriv ?_
   field_simp
  refine(B.ofReal_comp.const_mul (2*I)).congr_deriv ?_
  have N:((σ:C) + -(T:C)*I)≠0:=by
   simpa using W101 (neg_ne_zero.2 t) σ
  have n:((σ:C)+(T:C)*I)≠0:=W101 t σ
  have s:((T:C)^2+(σ:C)^2)≠0:=by
   have h:(0:R)<T^2+σ^2:=by positivity
   simpa using C.ofReal_ne_zero.2 h.ne'
  have key:((σ:C) + -(T:C)*I)*((σ:C)+(T:C)*I)=(T:C)^2+(σ:C)^2:=by
   linear_combination (-(T:C)^2)*Iq
  rw[W100,W100]
  push_cast
  rw[inv_sub_inv N n,key]
  field_simp
  ring
 rw[ii (fun σ _ => A σ)
  (((H _ (neg_ne_zero.2 t)).sub (H _ t)))]
 ring
lemma W127(X:1<x){a:R}
  (A:a<=c){u:R}(U:u≠0):
  ‖∫σ in a..c,Pf x ((σ:C)+u*I)‖<=x^c/(|u| *|ln x|):=by
 have hx:0<x:=lTT zO X
 have hL:|ln x|=ln x:=aP (lp X)
 refine(W112 hx U A).trans ?_
 rw[hL,W111 hx X.ne']
 have B:0<x^a:=Rr hx _
 have l:0<ln x:=lp X
 calc (x^c-x^a)/ln x/|u|<=x^c/ln x/|u|:=by
       gcongr
       linarith
   _=x^c/(|u| *ln x):=by ring
lemma W128(X:1<x)(hc:0<c)
  (A:0<T){B:R}(E:c<=B):
  ‖(∫t in (-T)..T,Pf x ((c:C)+t*I))-2*π‖
   <=2*(x^c/(T*|ln x|))+x^(-B)/c*(2*T):=by
 have hx:0<x:=lTT zO X
 have b:0<B:=ll hc E
 have a:(-B:R)<=c:=by linarith
 have H:=W115 (W121 x) (-B) c T
  (W123 hx.ne').differentiableOn
 rw[W124 hx (W109 (-T))
   (W101 (neg_ne_zero.2 A.ne')),
  W124 hx (W109 T)
   (W101 A.ne'),
  W124 hx (W110 c)
   (C.W83 hc.ne'),
  W124 hx (W110 (-B))
   (C.W83 (neg_ne_zero.2 b.ne'))] at H
 have e₁:=W126 A.ne' (-B) c
 have e₂:=W125 hc.ne' T
 have e3:=W125 (neg_ne_zero.2 b.ne') T
 have r:=TauCeti.W86 hc b A
 have D:I*((∫t in (-T)..T,Pf x ((c:C)+t*I))-2*π)
   = (∫σ in (-B)..c,Pf x ((σ:C)+(T:R)*I))
    - (∫σ in (-B)..c,Pf x ((σ:C)+(-T:R)*I))
    + I * ∫t in (-T)..T,Pf x (((-B:R):C)+t*I):=by
  linear_combination H+e₁+I*e₂-I*e3+r
 have f:‖∫t in (-T)..T,Pf x (((-B:R):C)+t*I)‖
   <=x^(-B)/c*(2*T):=
  W114 hx hc A.le (by rwa [ag,aP b])
 rw[<-norm_I_mul ((∫t in (-T)..T,Pf x ((c:C)+t*I))-2*π),D]
 refine(W116 _ _ _).trans ?_
 have F:=W127 (u:= -T) X a
  (neg_ne_zero.2 A.ne')
 have h₂:=W127 (u:=T) X a A.ne'
 rw[ag,aP A] at F
 rw[aP A] at h₂
 linarith
lemma W129(X:1<x)(hc:0<c)
  (A:0<T):
  ‖(∫t in (-T)..T,Pf x ((c:C)+t*I))-2*π‖
   <=2*(x^c/(T*|ln x|)):=by
 have H:ft (fun B:R=>x^(-B)*(2*T/c)) FT (𝓝 0):=by
  simpa using((tendsto_rpow_atBot_of_base_gt_one x X).comp
   tendsto_neg_atTop_atBot).mul_const (2*T/c)
 refine ft.W82 H ?_
 filter_upwards [Fe c] with B hB
 simpa[dD,Mu] using
  W128 X hc A hB
lemma W130(X:1<x)(hc:0<c)(A:0<T):
  ‖W94 x c T-1‖<=x^c/(π*T*|ln x|):=by
 have hL:0< |ln x|:=abs_pos.2 (lp X).ne'
 have p:((2*π:R):C)≠0:=by simp
 have D:‖((2*π:R):C)⁻¹‖=(2*π)⁻¹:=by
  rw[nI,nR,Rn,aP (by positivity)]
 have r:W94 x c T-1
   = ((2*π:R):C)⁻¹*((∫t in (-T)..T,Pf x ((c:C)+t*I))-2*π):=by
  have H:((2*π:R):C)⁻¹*(2*(π:C))=1:=by
   have B:(2*(π:C))=((2*π:R):C):=by push_cast;ring
   rw[B,Il p]
  rw[W94]
  simp only[W99]
  rw[mSS,H]
 rw[r,nm,D]
 calc (2*π)⁻¹*‖(∫t in (-T)..T,Pf x ((c:C)+t*I))-2*π‖
    <=(2*π)⁻¹*(2*(x^c/(T*|ln x|))):=by
       gcongr
       exact W129 X hc A
   _=x^c/(π*T*|ln x|):=by
       have F:π≠0:=Rp
       have E:T≠0:=A.ne'
       have L:|ln x|≠0:=hL.ne'
       field_simp
def Pst (x:R):C:=if 1<x then 1 else if x=1 then 1/2 else 0
@[simp]
lemma W131(hx:1<x):Pst x=1:=by
 simp[Pst,hx]
@[simp]
lemma W132:Pst 1=1/2:=by
 simp[Pst]
@[simp]
lemma W133(hx:x<1):Pst x=0:=by
 simp[Pst,nt.2 hx.le,hx.ne]
lemma W134(hx:0<x)(X:x≠1)(hc:0<c)
  (t:0<T):
  ‖W94 x c T-Pst x‖<=x^c/(π*T*|ln x|):=by
 rcases X.lt_or_gt with h | h
 · simpa[W133 h] using W120 hx h hc t
 · simpa[W131 h] using W130 h hc t
lemma W135(hc:0<c)(t:0<=T):
  ‖W94 1 c T-1/2‖<=1/2:=by
 have h:W94 1 c T-1/2=((π⁻¹*Ra (T/c)-1/2:R):C):=by
  rw[W98 hc.ne']
  push_cast
  ring
 have A:0<= π⁻¹*Ra (T/c):=
  mN (inv_nonneg.mpr ps.le) (R.arctan_nonneg.mpr (DN t hc.le))
 have B:π⁻¹*Ra (T/c)<=1/2:=by
  rw[inv_mul_le_iff₀ ps]
  linarith[R.arctan_lt_pi_div_two (T/c)]
 rw[h,nR,Rn,abs_sub_le_iff]
 constructor <;> linarith
end TauCeti
namespace TauCeti
open Complex Filter MeasureTheory Topology
open scoped ENNReal Real
variable {f:N->C}{x c T:R}
lemma W136(hx:0<x)(hc:0<c)(n:N)(t:R):
  ‖Lt f ((c:C)+t*I) n*W87 x c t‖ <=
   ‖Lt f (c:C) n‖*(x^c/c):=by
 have g:c<=rt (c^2+t^2):=
  (sS hc.le).ge.trans (Rs (by nlinarith[sQ t]))
 calc
  _<= ‖Lt f (c:C) n‖*(x^c/rt (c^2+t^2)):=by
   rw[nm,W91 hx]
   gcongr
   exact LS.norm_term_le_of_re_le_re f (by simp) n
  _<= _:=by gcongr
lemma W137(hx:0<x)(hc:0<c)
  (h:ls f (c:C)):
  ∑' n:N,∫⁻ t in si (-T) T,
    ‖Lt f ((c:C)+t*I) n*W87 x c t‖ₑ ≠ ∞:=by
 have H:∀n:N,∫⁻ t in si (-T) T,
   ‖Lt f ((c:C)+t*I) n*W87 x c t‖ₑ <=
    ER (‖Lt f (c:C) n‖*(x^c/c))*ER (2*T):=by
  intro n
  have b:∀t:R,‖Lt f ((c:C)+t*I) n*W87 x c t‖ₑ <=
    ER (‖Lt f (c:C) n‖*(x^c/c)):=by
   intro t
   rw[<-ofReal_norm]
   exact ENNReal.ofReal_le_ofReal (W136 hx hc n t)
  calc ∫⁻ t in si (-T) T,‖Lt f ((c:C)+t*I) n*W87 x c t‖ₑ
     <= ∫⁻ _ in si (-T) T,
          ER (‖Lt f (c:C) n‖*(x^c/c)):=lintegral_mono b
    _=ER (‖Lt f (c:C) n‖*(x^c/c))*ER (2*T):=by
        have l:T - -T=2*T:=by ring
        rw[setLIntegral_const,R.volume_Ioc,l]
 refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum H) ?_)
 rw[ENNReal.tsum_mul_right]
 refine ENNReal.mul_lt_top ?_ er
 rw[<-ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) (h.norm.mul_right _)]
 exact er
lemma W138(hx:0<x)(hc:0<c)
  (h:ls f (c:C)):
  ∫t in si (-T) T,(∑' n:N,Lt f ((c:C)+t*I) n)*W87 x c t
   = ∑' n:N,∫t in si (-T) T,
     Lt f ((c:C)+t*I) n*W87 x c t:=by
 rw[<-MeasureTheory.integral_tsum (fun n=>?_) (W137
  hx hc h)]
 · exact ia (.of_forall fun t=>tsum_mul_right.symm)
 · exact((TauCeti.LSeries.W84 f (c:C) n).mul
    (W92 hx.ne' hc.ne')).aestronglyMeasurable
lemma W139(hx:0<=x)(hc:c≠0)(n:N)(t:R):
  Lt f ((c:C)+t*I) n*W87 x c t =
   f n*W87 (x/n) c t:=by
 have H:(c:C)+t*I≠0:=fun h=>hc (by simpa using cG Cre h)
 rcases eN n 0 with rfl | hn
 · rw[LS.term_zero,zero_mul,cZ,div_zero,W89,
    cz,ZC H,zero_div,mul_zero]
 · rw[tZ hn,W89,W89,
    RD,C.div_cpow_ofReal_nonneg hx (cN n),
    CR]
   ring
lemma W140(hx:0<=x)(hc:0<c)
  (F:ls f (c:C)):
  ss (fun n:N=>f n*W94 (x/n) c T):=by
 rcases hx.eq_or_lt with rfl | hx
 · simp
 refine .of_norm (.of_nonneg_of_le (fun n=>nN _) ?_
  (F.norm.mul_left ((2*π)⁻¹*(x^c/c*|T - -T|))))
 intro n
 rw[W95,mLC,<-II,
  nm,nI,nR,Rn,aP (by positivity:0<2*π)]
 simp_rw [<-W139 hx.le hc.ne']
 calc
  _<=(2*π)⁻¹*(‖Lt f (c:C) n‖*(x^c/c)*|T - -T|):=by
   gcongr
   exact nC fun t _ =>
    W136 hx hc n t
  _=_:=by ring
lemma W141(hx:0<x)(hc:0<c)(A:0<=T)
  (h:ls f (c:C)):
  ((2*π:R):C)⁻¹ * ∫t in -T..T,LS f ((c:C)+t*I)*W87 x c t
   = ∑' n:N,f n*W94 (x/n) c T:=by
 have l:-T<=T:=by linarith
 have H:∀t:R,
   LS f ((c:C)+t*I) = ∑' n:N,Lt f ((c:C)+t*I) n:=fun _=>rfl
 rw[iL l]
 simp only[H]
 rw[W138 hx hc h,<-tL]
 refine tC fun n=>?_
 rw[W95,iL l,
  ia (.of_forall fun t=>W139 hx.le hc.ne' n t),
  IM]
 ring
lemma W142(f:N->C)
  (o:∀n:N,f n≠0->x≠n){n:N}(hn:n∉FIc 1 ⌈x⌉₊):
  f n*Pst (x/n)=0:=by
 rcases eN (f n) 0 with hfn | hfn
 · rw[hfn,zero_mul]
 rcases NE n with rfl | hn0
 · rw[cZ,div_zero,W133 zO,mul_zero]
 · have g:⌈x⌉₊<=n:=by
    simp only[mo,not_and,nt] at hn
    exact hn hn0
   have H:(0:R)<n:=cP.2 hn0
   have X:x<n:=LN (N.ceil_le.1 g) (o n hfn)
   rw[W133 ((div_lt_one H).2 X),mul_zero]
lemma W143(f:N->C)(o:∀n:N,f n≠0->x≠n):
  ∑' n:N,f n*Pst (x/n) = ∑n∈FIc 1 ⌈x⌉₊,f n:=by
 rw[tsum_eq_sum fun n hn=>W142 f o hn]
 refine sC rfl fun n hn=>?_
 simp only[mo] at hn
 have H:(0:R)<n:=cP.2 hn.1
 rw[W131 ((od H).2 (N.lt_ceil.1 hn.2)),mO]
lemma W144(hx:0<x)(t:0<T)(f:N->C){n:N}
  (hn:0<n)(h:(n:R)<=x/2∨2*x<=n):
  ‖f n‖*((x/n)^c/(π*T*|ln (x/n)|)) <=
   x^c/(π*T*ln 2)*‖Lt f (c:C) n‖:=by
 have H:(0:R)<n:=cP.2 hn
 have l:ln 2<= |ln (x/n)|:=by
  rcases h with h | h
  · exact(lL tw ((lI H).mpr (by linarith))).trans
     (lS _)
  · have m:=lL (dP hx H) (show x/n<=2⁻¹ by
     rw[di H];linarith)
    rw[lv] at m
    exact(le_neg.mp m).trans (neg_le_abs _)
 calc
  _<= ‖f n‖*((x/n)^c/(π*T*ln 2)):=by gcongr
  _=_:=by
   simp only[Ln,hn.ne',ite_false,cr,Rd hx.le H.le]
   ring
lemma W145(hx:0<x)(t:0<T)
  (h:ls f (c:C)):
  ss fun n:N=>‖f n‖*((x/n)^c/(π*T*|ln (x/n)|)):=by
 have g:ss fun n:N=>x^c/(π*T*ln 2)*‖Lt f (c:C) n‖:=
  (summable_norm_iff.2 h).mul_left _
 refine ss.of_norm_bounded_eventually_nat g ?_
 filter_upwards [Fe ⌈2*x⌉₊,fe 0] with n hn hn0
 rw[rn (by positivity)]
 exact W144 hx t f hn0 (.inr (N.ceil_le.1 hn))
lemma W146(hx:0<x)(hc:0<c)(t:0<T)
  (f:N->C)(n:N):
  ‖f n*W94 (x/n) c T-f n*Pst (x/n)‖
   <= ‖f n‖*((x/n)^c/(π*T*|ln (x/n)|)) +
     (if x=n then ‖f n‖/2 else 0):=by
 rcases NE n with rfl | hn0
 · simp[W96,hx.ne',ZR hc.ne']
 have hn:(0:R)<n:=cP.2 hn0
 rw[<-mSS,nm]
 by_cases e:x=n
 · rw[(dE hn.ne').2 e,iP e,W132]
   refine lA (by positivity) ?_
   exact(mL (W135 hc t.le)
    (nN _)).trans_eq (by ring)
 · rw[iN e,AZ]
   exact mL
    (W134 (dP hx hn)
     (fun hh=>e ((dE hn.ne').1 hh)) hc t) (nN _)
lemma W147(f:N->C)(x:R):
  ss (fun n:N=>f n*Pst (x/n)):=by
 refine sz (s:=rg (⌊x⌋₊ + 1)) fun n hn=>?_
 have A:⌊x⌋₊ < n:=by simpa using hn
 have X:=N.lt_of_floor_lt A
 have B:(0:R)<n:=cP.mpr ((zL _).trans_lt A)
 rw[W133 ((div_lt_one B).2 X),mul_zero]
lemma W148(hx:0<x)(hc:0<c)(A:0<T)
  (h:ls f (c:C)):
  ‖(((2*π:R):C)⁻¹ * ∫t in -T..T,LS f ((c:C)+t*I)*W87 x c t)
    - ∑' n:N,f n*Pst (x/n)‖
   <=(∑' n:N,‖f n‖*((x/n)^c/(π*T*|ln (x/n)|))) +
     if x = ⌊x⌋₊ then ‖f ⌊x⌋₊‖/2 else 0:=by
 have E:=W145 hx A h
 have q (n:N):x=n↔n = ⌊x⌋₊ ∧ x = ⌊x⌋₊:=by
  constructor
  · intro hn
    simp[hn]
  · rintro⟨rfl,e⟩
    exact e
 have e (n:N):(if x=n then ‖f n‖/2 else 0) =
   (if n = ⌊x⌋₊ then (if x = ⌊x⌋₊ then ‖f ⌊x⌋₊‖/2 else 0) else 0):=by
  by_cases hn:n = ⌊x⌋₊
  · subst n
    rw[iP rfl]
  · rw[iN hn,iN (fun hx'=>hn ((q n).mp hx').1)]
 have B:ss (fun n:N=>if x=n then ‖f n‖/2 else 0):=by
  refine sz (s:= {⌊x⌋₊}) fun n hn=>?_
  rw[e n,iN (by simpa using hn)]
 have H:=sl (fun _=>nN _)
  (W146 hx hc A f) (E.add B)
 have b:=W147 f x
 rw[W141 hx hc A.le h,
  <-(W140 hx.le hc h).tsum_sub b]
 refine(norm_tsum_le_tsum_norm H).trans <| (ss.tsum_le_tsum
  (W146 hx hc A f) H (E.add B)).trans_eq ?_
 rw[E.tsum_add B]
 exact cG (fun v:R=>_+v) ((tC e).trans (tsum_ite_eq _ _))
lemma W149(hx:0<x)(hc:0<c)(A:0<T)
  (o:∀n:N,f n≠0->x≠n)(h:ls f (c:C)):
  ‖(((2*π:R):C)⁻¹ * ∫t in -T..T,LS f ((c:C)+t*I)*W87 x c t)
    - ∑n∈FIc 1 ⌈x⌉₊,f n‖
   <=∑' n:N,‖f n‖*((x/n)^c/(π*T*|ln (x/n)|)):=by
 rw[<-W143 f o]
 have e:(if x = ⌊x⌋₊ then ‖f ⌊x⌋₊‖/2 else 0)=0:=by
  split_ifs with hx'
  · have hz:f ⌊x⌋₊ = 0:=not_ne_iff.mp fun hf=>o ⌊x⌋₊ hf hx'
    simp[hz]
  · rfl
 simpa only[e,AZ] using W148 hx hc A h
end TauCeti
end
section
section
open ArithmeticFunction Complex Finset Filter MeasureTheory Metric Real Topology
namespace MeasureTheory.PolynomialSiegelWalfisz
lemma W150{y t:R}(hy:0<y)(ht:0<t)(i:t<2*y):
  |t-y|/(2*y)<= |ln (y/t)|:=by
 by_cases T:t<=y
 · have A:1-t/y<=ln (y/t):=by
    have:=OP (dP hy ht)
    rwa [ID] at this
   have n:0<=ln (y/t):=lN ((OD ht).mpr T)
   rw[Ab n,As (sub_nonpos.mpr T),nb]
   have B:(y-t)/(2*y)<=(y-t)/y:=
    dL (by linarith) hy (by linarith)
   have D:(y-t)/y=1-t/y:=by field_simp
   linarith
 · push Not at T
   have A:1-y/t<=ln (t/y):=by
    have:=OP (dP ht hy)
    rwa [ID] at this
   have H:ln (y/t) = -ln (t/y):=by
    rw[ld hy.ne' ht.ne',ld ht.ne' hy.ne'];ring
   have p:0<=ln (t/y):=lN ((OD hy).mpr T.le)
   rw[H,ag,Ab p,aP (sub_pos.mpr T)]
   have B:(t-y)/(2*y)<=(t-y)/t:=
    dL (by linarith) ht i.le
   have D:(t-y)/t=1-y/t:=by field_simp
   linarith
lemma W151(NN:N)(L:3<=NN):
  ∑n∈Ik 1 (2*NN+1),|(n:R)-((NN:R)+1/2)|⁻¹ <=
   4*(1+ln ((NN:R)+1)):=by
 have D:Dt (Ik 1 NN) (Ik (NN+1) (2*NN+1)):=by
  rw[Fs.disjoint_left];intro n A h2
  have:=(mcI.mp A).2;have:=(mcI.mp h2).1;omega
 have B:Ik 1 (2*NN+1)=Ik 1 NN ∪ Ik (NN+1) (2*NN+1):=by
  ext n;simp only[mcI,MU];omega
 rw[B,sU D]
 have G:∑n∈Ik 1 NN,|(n:R)-((NN:R)+1/2)|⁻¹<=2*(Hh NN:R):=by
  calc
   ∑n∈Ik 1 NN,|(n:R)-((NN:R)+1/2)|⁻¹
    <=∑n∈Ik 1 NN,(2:R)*((NN+1-n:N):R)⁻¹:=by
      refine sL fun n hn=>?_
      have F:=(mcI.mp hn).2
      have H:((NN+1-n:N):R)=(NN:R)+1-(n:R):=by
       rw[cS (by omega),cA,cO]
      have l:(n:R)<=NN:=cL.mpr F
      rw[Ag (by linarith),nb,H,
       show(2:R)*((NN:R)+1-n)⁻¹=(((NN:R)+1-n)/2)⁻¹ by field_simp]
      exact iA (by linarith) (by linarith)
   _=2 * ∑n∈Ik 1 NN,((NN+1-n:N):R)⁻¹:=by rw[<-mS]
   _=2 * ∑k∈Ik 1 NN,(k:R)⁻¹:=by
     congr 1
     refine FN (fun n=>NN+1-n) ?_ ?_ ?_ (fun _ _=>rfl)
     · intro n hn;simp only[mcI] at hn ⊢;omega
     · intro n1 hn₁ n2 hn2 heq
       simp only[mC,mcI] at hn₁ hn2;dsimp only at heq;omega
     · intro k hk;simp only[mC,mcI] at hk
       exact⟨NN+1-k,mC.mpr (mcI.mpr ⟨by omega,by omega⟩),
        by dsimp only;omega⟩
   _=2*(Hh NN:R):=by
     rw[Ha,rc];simp only[ci,Rc]
 have I:∑n∈Ik (NN+1) (2*NN+1),|(n:R)-((NN:R)+1/2)|⁻¹ <=
   2*(Hh (NN+1):R):=by
  calc
   ∑n∈Ik (NN+1) (2*NN+1),|(n:R)-((NN:R)+1/2)|⁻¹
    <=∑n∈Ik (NN+1) (2*NN+1),(2:R)*((n-NN:N):R)⁻¹:=by
      refine sL fun n hn=>?_
      have E:=(mcI.mp hn).1
      have H:((n-NN:N):R)=(n:R)-(NN:R):=cS (by omega)
      have g:(NN:R)+1<=n:=by exact_mod_cast E
      rw[aP (by linarith),H,
       show(2:R)*((n:R)-NN)⁻¹=(((n:R)-NN)/2)⁻¹ by field_simp]
      exact iA (by linarith) (by linarith)
   _=2 * ∑n∈Ik (NN+1) (2*NN+1),((n-NN:N):R)⁻¹:=by rw[<-mS]
   _=2 * ∑k∈Ik 1 (NN+1),(k:R)⁻¹:=by
     congr 1
     refine FN (fun n=>n-NN) ?_ ?_ ?_ (fun _ _=>rfl)
     · intro n hn;simp only[mcI] at hn ⊢;omega
     · intro n1 hn₁ n2 hn2 heq
       simp only[mC,mcI] at hn₁ hn2;dsimp only at heq;omega
     · intro k hk;simp only[mC,mcI] at hk
       exact⟨NN+k,mC.mpr (mcI.mpr ⟨by omega,by omega⟩),
        by dsimp only;omega⟩
   _=2*(Hh (NN+1):R):=by
     rw[Ha,rc];simp only[ci,Rc]
 have J:(Hh NN:R)<=1+ln ((NN:R)+1):=by
  have A:ln (NN:R)<=ln ((NN:R)+1):=
   lL (by positivity) (by linarith)
  linarith[HL NN]
 have K:(Hh (NN+1):R)<=1+ln ((NN:R)+1):=by
  simpa[cA,cO] using HL (NN+1)
 linarith
lemma W152 :
  ∃C_p:R,0<C_p ∧ ∀(NN:N) (T:R) (f:N->C),
   3<=NN->2<=T->(∀n:N,‖f n‖<=vM n) ->
   let y:R:=(NN:R)+1/2
   let c:R:=1+1/ln y
   ‖((2*π:R):C)⁻¹ *
     (∫t in (-T)..T,LS f ((c:C)+t*I)*TauCeti.W87 y c t) -
     ∑n∈Ik 1 NN,f n‖ <=
    C_p*y*(ln y)^2/T:=by
 obtain⟨Cζ,hh,hc⟩:=W36
 refine⟨2*Cζ+200,by linarith,fun NN T f hN hT F=>?_⟩
 dsimp only
 let y:R:=(NN:R)+1/2
 have hs:(3:R)<=y:=by
  have:(3:R)<=NN:=by exact_mod_cast hN
  dsimp only[y];linarith
 have H:0<y:=by linarith
 have O:1<ln y:=by
  have B:ex 1<y:=by linarith[RE]
  simpa[lE] using Lg (eP 1) B
 have J:0<ln y:=zO.trans O
 let c:R:=1+1/ln y
 have D:1<c:=by dsimp only[c];linarith[dP zO J]
 have M:0<c:=zO.trans D
 have W:c<=2:=by
  have:1/ln y<=1:=(dO J).mpr O.le
  dsimp only[c];linarith
 have P:∀n:N,y≠(n:R):=by
  intro n hyn
  have B:(2*NN+1:N)=2*n:=by
   have:((2*NN+1:N):R)=((2*n:N):R):=by
    push_cast;dsimp only[y] at hyn;linarith
   exact_mod_cast this
  omega
 have e:⌈y⌉₊ = NN+1:=by
  rw[N.ceil_eq_iff (N.succ_ne_zero NN)]
  push_cast;dsimp only[y];constructor <;> linarith
 have Y:FIc 1 ⌈y⌉₊ = Ik 1 NN:=by
  rw[e];ext n;simp only[mo,mcI];omega
 have S:ls (fun n=>(vM n:C)) (c:C):=
  AL (by simpa using D)
 have u:ls f (c:C):=by
  refine ss.of_norm_bounded (summable_norm_iff.mpr S) fun n=>?_
  rcases eN n 0 with rfl | hn0
  · simp
  · rw[tZ hn0,tZ hn0,nD,nD,
     nR,rn Av]
    exact dR (F n) (nN _)
 have Q:=TauCeti.W149 (T:=T) H M
  (by linarith) (fun n _=>P n) u
 rw[Y] at Q
 refine Q.trans ?_
 let near:Fs N:=(Ik 1 (2*NN+1)).filter (fun n=>y/2<(n:R)∧(n:R)<2*y)
 let gFar:N->R:=fun n =>
  (y^c/(π*T*ln 2))*‖Lt (fun k=>(vM k:C)) (c:C) n‖
 let gNear:N->R:=fun n =>
  if n∈near then (16*y*ln y/(π*T))*|(n:R)-y|⁻¹ else 0
 have K:ss gFar:=(summable_norm_iff.mpr S).mul_left _
 have L:ss gNear:=
  sz (s:=near) fun n hn=>by simp[gNear,hn]
 have U:∀n:N,
   ‖f n‖*((y/(n:R))^c/(π*T*|ln (y/(n:R))|))<=gFar n+gNear n:=by
  intro n
  rcases eN n 0 with rfl | hn0
  · have he:‖f 0‖=0:=lAA ((F 0).trans (by simp)) (nN _)
    rw[he,zero_mul]
    exact AD (mN (by positivity) (nN _))
     (by dsimp only[gNear];split_ifs <;> positivity)
  · have A:(0:R)<n:=cP.mpr (pZ hn0)
    by_cases m:n∈near
    · refine lA (mN (by positivity) (nN _)) ?_
      dsimp only[gNear];simp only[m,↓rI]
      have⟨_,hg,i⟩:=mF.mp m
      have v:vM n<=2*ln y:=by
       have B:ln (n:R)<=ln (2*y):=lL A i.le
       rw[lM TZ H.ne'] at B
       have h4:ln 2<=ln y:=lL ZT (by linarith)
       linarith[av (n:=n)]
      have V:(y/(n:R))^c<=4:=by
       have E:y/(n:R)<=2:=(di A).mpr (by linarith)
       calc
        (y/(n:R))^c<=(2:R)^c:=
         rL (by positivity) E M.le
        _<=(2:R)^(2:R):=reL oT W
        _=4:=by norm_num
      have G:|(n:R)-y|/(2*y)<= |ln (y/(n:R))|:=
       W150 H A i
      have hj:0< |(n:R)-y|:=abs_pos.mpr (sub_ne_zero.mpr (P n).symm)
      have X:(π*T*|ln (y/(n:R))|)⁻¹ <=
        (π*T*(|(n:R)-y|/(2*y)))⁻¹:=
       iA (by positivity) (mL G (by positivity))
      calc
       ‖f n‖*((y/(n:R))^c/(π*T*|ln (y/(n:R))|))
        <=(2*ln y)*(4*(π*T*(|(n:R)-y|/(2*y)))⁻¹):=by
          rw[dI]
          exact mM ((F n).trans v)
           (mM V X (by positivity) (by norm_num))
           (by positivity) (by positivity)
       _=(16*y*ln y/(π*T))*|(n:R)-y|⁻¹:=by field_simp;ring
    · refine le_add_of_le_of_nonneg ?_ (by dsimp only[gNear];simp[m])
      have x:(n:R)<=y/2∨2*y<=(n:R):=by
       by_contra o;push Not at o;apply m
       refine mF.mpr ⟨mcI.mpr ⟨pZ hn0,?_⟩,o⟩
       have hq:2*y=(2*NN+1:N):=by dsimp only[y];push_cast;ring
       exact N.le_of_lt (N.cast_lt.mp (by linarith:(n:R)<(2*NN+1:N)))
      have G:ln 2<= |ln (y/(n:R))|:=by
       rcases x with hg | i
       · exact(lL ZT ((lI A).mpr (by linarith))).trans
          (lS _)
       · rw[show ln (y/(n:R)) = -ln ((n:R)/y) by
          rw[ld H.ne' A.ne',ld A.ne' H.ne'];ring,
          ag]
         exact(lL ZT ((lI H).mpr (by linarith))).trans
          (lS _)
      have g:‖Lt (fun k=>(vM k:C)) (c:C) n‖ =
        vM n/(n:R)^c:=by
       rw[tZ hn0,nD,nR,
        rn Av,
        cn (pZ hn0),cr]
      dsimp only[gFar]
      rw[g,Rd H.le A.le]
      have z:‖f n‖*(y^c/(n:R)^c/(π*T*|ln (y/(n:R))|)) <=
        vM n*(y^c/(n:R)^c/(π*T*ln 2)):=by
       refine mM (F n) ?_ (by positivity) Av
       exact dL (by positivity) (by positivity)
        (mL G (by positivity))
      exact z.trans_eq (by ring)
 have q:ss fun n:N =>
   ‖f n‖*((y/(n:R))^c/(π*T*|ln (y/(n:R))|)):=
  sl (fun _=>by positivity) U (K.add L)
 have p:(∑' n:N,‖f n‖*((y/(n:R))^c/(π*T*|ln (y/(n:R))|))) <=
   (∑' n:N,gFar n) + ∑' n:N,gNear n:=by
  rw[<-K.tsum_add L]
  exact q.tsum_le_tsum U (K.add L)
 have r:y^c<=3*y:=by
  dsimp only[c]
  rw[rA H,rO,rr H,
   MO J.ne']
  nlinarith[RE]
 have l:∑' n:N,‖Lt (fun k=>(vM k:C)) (c:C) n‖ <=
   ln y+Cζ:=by
  have j:∀n:N,‖Lt (fun k=>(vM k:C)) (c:C) n‖ =
    (Lt (fun k=>(vM k:C)) (c:C) n).re:=by
   intro n
   rcases eN n 0 with rfl | hn0
   · simp
   · rw[tZ hn0,nD,nR,
      rn Av,
      cn (pZ hn0),cr]
     have w:(n:C)^(c:C)=(((n:R)^c:R):C):=by
      rw[<-CR,RC (cN n)]
     rw[w,Cd,cr]
  simp_rw [j]
  rw[<-rT S]
  have hd:(∑' n:N,Lt (fun k=>(vM k:C)) (c:C) n) =
    -lD rz (c:C):=by
   change LS (fun k=>(vM k:C)) (c:C) = -lD rz (c:C)
   rw[Lv (by simpa using D),
    logDeriv_apply,nv]
  rw[hd]
  have b:=hc 1 (1:Dc C 1) (c:C) (by simpa using D)
  rw[DL] at b
  have hb:(c:C).re-1=(ln y)⁻¹:=by simp[c]
  rw[hb,Iv] at b
  exact((lS _).trans (Ca _)).trans (by rwa [NG])
 have hl:(2:R)<= π*ln 2:=by
  have E:=pT
  have B:(2/3:R)<ln 2:=by linarith[l9]
  nlinarith
 have a:∑' n:N,gFar n<=(2*Cζ+2)*y*(ln y)^2/T:=by
  dsimp only[gFar];rw[tL]
  have E:y^c/(π*T*ln 2)<=(3*y)/(2*T):=
   dLD (by positivity) r (by positivity) (by nlinarith)
  calc
   y^c/(π*T*ln 2) *
     ∑' n:N,‖Lt (fun k=>(vM k:C)) (c:C) n‖
    <=((3*y)/(2*T))*(ln y+Cζ):=
      mM E l (tN fun _=>nN _) (by positivity)
   _<=(2*Cζ+2)*y*(ln y)^2/T:=by
     rw[dD,df (by positivity) (by positivity)]
     have hm:ln y<=(ln y)^2:=by nlinarith
     have hp:1<=(ln y)^2:=by nlinarith
     have hr:3*(ln y+Cζ)<=2*(2*Cζ+2)*(ln y)^2:=by nlinarith
     have ht:0<=y*T:=by positivity
     nlinarith
 have d:∑' n:N,gNear n<=198*y*(ln y)^2/T:=by
  rw[tsum_eq_sum (s:=near) (fun n hn=>by simp[gNear,hn])]
  have ha:∑n∈near,gNear n =
    (16*y*ln y/(π*T)) * ∑n∈near,|(n:R)-y|⁻¹:=by
   rw[mS];exact sC rfl fun n hn=>by simp[gNear,hn]
  rw[ha]
  have hi:∑n∈near,|(n:R)-y|⁻¹<=4*(1+ln ((NN:R)+1)):=
   (FS (fS _ _)
    (fun _ _ _=>by positivity)).trans (W151 NN hN)
  have hk:1+ln ((NN:R)+1)<=3*ln y:=by
   have B:ln ((NN:R)+1)<=ln (2*y):=
    lL (by positivity) (by dsimp only[y];linarith)
   rw[lM TZ H.ne'] at B
   have h3:ln 2<=ln y:=lL ZT (by linarith)
   linarith
  have ho:(3:R)<= π:=pT.le
  calc
   (16*y*ln y/(π*T)) * ∑n∈near,|(n:R)-y|⁻¹
    <=(16*y*ln y/(3*T))*(12*ln y):=by
      refine mM ?_ (by linarith) (sN fun _ _=>by positivity)
       (by positivity)
      exact dL (by positivity) (by positivity) (by nlinarith)
   _=64*y*(ln y)^2/T:=by ring
   _<=198*y*(ln y)^2/T:=
     dR (by nlinarith[sQ (ln y)]) (by positivity)
 exact p.trans ((aL a d).trans_eq (by dsimp only[y];ring))
lemma W153(T:R)(B:0<=T):
  ∫t in (-T)..T,(1+|t|)⁻¹=2*ln (1+T):=by
 have i:∀a b:R,In (fun t:R=>(1+|t|)⁻¹) volume a b:=fun a b =>
  ((cC.add Cs).continuousOn.inv₀
   (fun t _=>by simp only[Pi.add_apply];linarith[aN t])).intervalIntegrable
 rw[<-iI (i (-T) 0) (i 0 T)]
 have p:∫t in (0:R)..T,(1+|t|)⁻¹=ln (1+T):=by
  have H:EO (fun t:R=>(1+|t|)⁻¹) (fun t:R=>(t+1)⁻¹) (uI 0 T):=by
   intro t ht
   rw[SU B] at ht
   dsimp only
   rw[Ab ht.1,AC]
  rw[iC H,iin
   (fun x:R=>x⁻¹),zA,IP zO (by linarith),de,
   AC]
 have n:∫t in (-T)..(0:R),(1+|t|)⁻¹=ln (1+T):=by
  have A:=ig (f:=fun t:R=>(1+|t|)⁻¹) (a:= -T) (b:=0)
  simp only[neg_zero,nn,ag] at A
  linarith
 linarith
lemma W154{b:R}(hb:b≠0)(T:R):
  ∫t in (-T)..T,((b:C)+t*I)⁻¹=2*(Ra (T/b):C):=by
 have h:=TauCeti.W98 hb T
 rw[TauCeti.W95] at h
 have H:(∫t in (-T)..T,TauCeti.W87 1 b t) =
   ∫t in (-T)..T,((b:C)+t*I)⁻¹:=
  iC fun t _=>by
   rw[TauCeti.W88]
 rw[H] at h
 have p:((2*π:R):C)≠0:=by simp[Rp]
 have A:=cG (fun z:C=>((2*π:R):C)*z) h
 simp only[<-ma,Ml p,oM] at A
 rw[A]
 have B:(π:C)≠0:=by exact_mod_cast Rp
 push_cast
 field_simp
lemma W155{T:R}(t:T≠0)(a b:R):
  (∫σ in a..b,((σ:C)+(-T:R)*I)⁻¹)-(∫σ in a..b,((σ:C)+(T:R)*I)⁻¹) =
   2*I*((Ra (b/T):C)-(Ra (a/T):C)):=by
 have n:∀u:R,u≠0->∀σ:R,((σ:C)+(u:C)*I)≠0:=fun u hu σ h=>by
  have:=cG Im h;simp[hu] at this
 have B:∀u:R,u≠0 ->
   In (fun σ:R=>((σ:C)+(u:C)*I)⁻¹) volume a b:=fun u hu =>
  ((C.continuous_ofReal.add cC).continuousOn.inv₀
   fun σ _=>n u hu σ).intervalIntegrable
 have H:In (fun σ:R=>((σ:C)+(-T:R)*I)⁻¹) volume a b:=by
  simpa[Of] using B (-T) (neg_ne_zero.mpr t)
 have A:In (fun σ:R=>((σ:C)+(T:R)*I)⁻¹) volume a b:=
  B T t
 rw[<-iS H A]
 have D:∀σ:R,HA (fun u:R=>2*I*(Ra (u/T):C))
   (((σ:C)+(-T:R)*I)⁻¹-((σ:C)+(T:R)*I)⁻¹) σ:=by
  intro σ
  have E:HA (fun u:R=>Ra (u/T)) (T/(T^2+σ^2)) σ:=by
   have h:=((HI σ).div_const T).arctan
   simp only[iE] at h
   refine h.congr_deriv ?_
   have s:T^2+σ^2≠0:=by positivity
   field_simp
  refine(E.ofReal_comp.const_mul (2*I)).congr_deriv ?_
  have e:((σ:C) + -(T:C)*I)≠0:=by
   simpa[Of] using n (-T) (neg_ne_zero.mpr t) σ
  have N:((σ:C)+(T:C)*I)≠0:=n T t σ
  have s:((T:C)^2+(σ:C)^2)≠0:=by
   have h:(0:R)<T^2+σ^2:=by positivity
   exact_mod_cast h.ne'
  have key:((σ:C) + -(T:C)*I)*((σ:C)+(T:C)*I)=(T:C)^2+(σ:C)^2:=by
   linear_combination (-(T:C)^2)*Iq
  push_cast
  rw[inv_sub_inv e N,key]
  field_simp
  ring
 rw[ii (fun σ _=>D σ)
  (H.sub A)]
 ring
lemma W156{r c T:R}(hr:0<r)(hc:1<c)(B:0<T):
  ((∫σ in (1-r)..c,((σ:C)+(-T:R)*I-1)⁻¹) -
    ∫σ in (1-r)..c,((σ:C)+(T:R)*I-1)⁻¹) +
   I*(∫t in (-T)..T,((c:C)+t*I-1)⁻¹) -
   I*(∫t in (-T)..T,(((1-r:R):C)+t*I-1)⁻¹)=2*π*I:=by
 have H:∀u:R,
   ∫σ in (1-r)..c,((σ:C)+(u:C)*I-1)⁻¹ =
    ∫σ in (-r)..(c-1),((σ:C)+(u:C)*I)⁻¹:=by
  intro u
  have A:=Iin
   (f:=fun σ:R=>((σ:C)+(u:C)*I)⁻¹) (a:=1-r) (b:=c) (1:R)
  simp only[sSL,CS,RO] at A
  refine Eq.trans ?_ A
  exact iC fun σ _=>by congr 1;ring
 have o:∫σ in (1-r)..c,((σ:C)+(-T:R)*I-1)⁻¹ =
   ∫σ in (-r)..(c-1),((σ:C)+(-T:R)*I)⁻¹:=by
  simpa[Of] using H (-T)
 have O:∫σ in (1-r)..c,((σ:C)+(T:R)*I-1)⁻¹ =
   ∫σ in (-r)..(c-1),((σ:C)+(T:R)*I)⁻¹:=H T
 have E:∫t in (-T)..T,((c:C)+t*I-1)⁻¹ =
   2*(Ra (T/(c-1)):C):=by
  have e:(fun t:R=>((c:C)+t*I-1)⁻¹) =
    fun t:R=>(((c-1:R):C)+t*I)⁻¹:=by ext t;congr 1;push_cast;ring
  rw[e,W154 (sub_pos.mpr hc).ne' T]
 have D:∫t in (-T)..T,(((1-r:R):C)+t*I-1)⁻¹ =
   2*(Ra (T / -r):C):=by
  have e:(fun t:R=>(((1-r:R):C)+t*I-1)⁻¹) =
    fun t:R=>(((-r:R):C)+t*I)⁻¹:=by ext t;congr 1;push_cast;ring
  rw[e,W154 (neg_ne_zero.mpr hr.ne') T]
 rw[o,O,W155 B.ne' (-r) (c-1),E,D]
 exact TauCeti.W86 (sub_pos.mpr hc) hr B
lemma W157{H G:C->C}{RR:C}
  {r c T M_v M_h:R}(hr:0<r)(hc:1<c)(B:0<T)
  (J:DO C G (uI (1-r) c ×ℂ uI (-T) T))
  (g:∀s∈uI (1-r) c ×ℂ uI (-T) T,s≠1->G s=H s-RR*(s-1)⁻¹)
  (V:∀t∈ic (-T) T,‖H (((1-r:R):C)+t*I)‖<=M_v/(1+|t|))
  (p:∀σ∈ic (1-r) c,‖H ((σ:C)+(T:R)*I)‖<=M_h)
  (o:∀σ∈ic (1-r) c,‖H ((σ:C)+(-T:R)*I)‖<=M_h):
  ‖((2*π:R):C)⁻¹*(∫t in (-T)..T,H ((c:C)+t*I))-RR‖ <=
   M_v*ln (1+T)/π+M_h*(c-(1-r))/π:=by
 have A:1-r<=c:=by linarith
 have E:=Ci G ⟨1-r,-T⟩ ⟨c,T⟩
  (by simpa using J)
 simp only[SM] at E
 have O:COO G (uI (1-r) c ×ℂ uI (-T) T):=J.continuousOn
 have D:∀(γ:R->C) (u v:R),Ct γ ->
   (∀t∈uI u v,γ t∈uI (1-r) c ×ℂ uI (-T) T) ->
   (∀t∈uI u v,γ t≠1) ->
   ∫t in u..v,G (γ t)=(∫t in u..v,H (γ t))-RR * ∫t in u..v,(γ t-1)⁻¹:=by
  intro γ u v hγ_cont m n
  have L:In (fun t=>G (γ t)) volume u v:=
   (O.comp hγ_cont.continuousOn m).intervalIntegrable
  have F:In (fun t=>RR*(γ t-1)⁻¹) volume u v:=
   (CT.mul ((hγ_cont.continuousOn.sub CT).inv₀
    fun t ht=>sub_ne_zero.mpr (n t ht))).intervalIntegrable
  have e:EO (fun t=>H (γ t)) (fun t=>G (γ t)+RR*(γ t-1)⁻¹) (uI u v):=by
   intro t ht;dsimp only;rw[g (γ t) (m t ht) (n t ht)];ring
  have M:In (fun t=>H (γ t)) volume u v:=
   (L.add F).congr fun t ht=>(e (ST.uIoc_subset_uIcc ht)).symm
  rw[<-II,<-iS M F]
  exact iC fun t ht=>g (γ t) (m t ht) (n t ht)
 have N:=D (fun σ=>(σ:C)+(-T:R)*I) (1-r) c
  (C.continuous_ofReal.add cC)
  (fun σ hσ=>⟨by simpa using hσ,by simp[B.le]⟩)
  (fun σ _ h=>by have:=cG Im h;simp[B.ne'] at this)
 have U:=D (fun σ=>(σ:C)+(T:R)*I) (1-r) c
  (C.continuous_ofReal.add cC)
  (fun σ hσ=>⟨by simpa using hσ,by simp[B.le]⟩)
  (fun σ _ h=>by have:=cG Im h;simp[B.ne'] at this)
 have S:=D (fun t=>(c:C)+t*I) (-T) T
  (cC.add (C.continuous_ofReal.mul cC))
  (fun t ht=>⟨by simp[A],by simpa using ht⟩)
  (fun t _ h=>by have:=cG Cre h;simp[hc.ne'] at this)
 have P:=D (fun t=>((1-r:R):C)+t*I) (-T) T
  (cC.add (C.continuous_ofReal.mul cC))
  (fun t ht=>⟨by simp[A],by simpa using ht⟩)
  (fun t _ h=>by have:=cG Cre h;simp at this;linarith)
 rw[N,U,S,P] at E
 have X:=W156 hr hc B
 have W:I*((∫t in (-T)..T,H ((c:C)+t*I))-((2*π:R):C)*RR) =
   I*(∫t in (-T)..T,H (((1-r:R):C)+t*I)) +
    (∫σ in (1-r)..c,H ((σ:C)+(T:R)*I)) -
    ∫σ in (1-r)..c,H ((σ:C)+(-T:R)*I):=by
  simp only[C.ofReal_mul,C.ofReal_ofNat]
  linear_combination E+RR*X
 have j:‖∫t in (-T)..T,H (((1-r:R):C)+t*I)‖ <=
   2*M_v*ln (1+T):=by
  have d:‖∫t in (-T)..T,H (((1-r:R):C)+t*I)‖ <=
    ∫t in (-T)..T,M_v*(1+|t|)⁻¹:=by
   refine ino (by linarith) ?_ ?_
   · refine EF fun t ht=>?_
     simpa[dI] using V t ⟨ht.1.le,ht.2⟩
   · exact((cC.add Cs).continuousOn.inv₀
      (fun t _=>by simp only[Pi.add_apply];linarith[aN t])).const_mul
       M_v |>.intervalIntegrable
  rw[II,W153 T B.le] at d
  linarith
 have k:‖∫σ in (1-r)..c,H ((σ:C)+(T:R)*I)‖<=M_h*(c-(1-r)):=by
  have:=nC (a:=1-r) (b:=c)
   (C:=M_h) (f:=fun σ:R=>H ((σ:C)+(T:R)*I)) fun σ hσ =>
    p σ (by rw[uL A] at hσ;exact⟨hσ.1.le,hσ.2⟩)
  rwa [Ab (sn.mpr A)] at this
 have Y:‖∫σ in (1-r)..c,H ((σ:C)+(-T:R)*I)‖<=M_h*(c-(1-r)):=by
  have:=nC (a:=1-r) (b:=c)
   (C:=M_h) (f:=fun σ:R=>H ((σ:C)+(-T:R)*I)) fun σ hσ =>
    o σ (by rw[uL A] at hσ;exact⟨hσ.1.le,hσ.2⟩)
  rwa [Ab (sn.mpr A)] at this
 have Q:‖(∫t in (-T)..T,H ((c:C)+t*I))-((2*π:R):C)*RR‖ <=
   2*M_v*ln (1+T)+2*M_h*(c-(1-r)):=by
  calc
   ‖(∫t in (-T)..T,H ((c:C)+t*I))-((2*π:R):C)*RR‖
    = ‖I*((∫t in (-T)..T,H ((c:C)+t*I))-((2*π:R):C)*RR)‖:=by
      rw[nm,ni,oM]
   _<= ‖I * ∫t in (-T)..T,H (((1-r:R):C)+t*I)‖ +
      ‖∫σ in (1-r)..c,H ((σ:C)+(T:R)*I)‖ +
      ‖∫σ in (1-r)..c,H ((σ:C)+(-T:R)*I)‖:=by
      rw[W]
      refine(NO _ _).trans ?_
      gcongr
      exact NL _ _
   _=‖∫t in (-T)..T,H (((1-r:R):C)+t*I)‖ +
      ‖∫σ in (1-r)..c,H ((σ:C)+(T:R)*I)‖ +
      ‖∫σ in (1-r)..c,H ((σ:C)+(-T:R)*I)‖:=by
      rw[nm,ni,oM]
   _<=2*M_v*ln (1+T)+2*M_h*(c-(1-r)):=by linarith
 have K:((2*π:R):C)⁻¹*(∫t in (-T)..T,H ((c:C)+t*I))-RR =
   ((2*π:R):C)⁻¹*((∫t in (-T)..T,H ((c:C)+t*I))-((2*π:R):C)*RR):=by
  have i:((2*π:R):C)≠0:=by simp[Rp]
  rw[mSS,IL i]
 rw[K,nm,nI,nR,rn (by positivity)]
 calc
  (2*π)⁻¹*‖(∫t in (-T)..T,H ((c:C)+t*I))-((2*π:R):C)*RR‖
   <=(2*π)⁻¹*(2*M_v*ln (1+T)+2*M_h*(c-(1-r))):=
     mL Q (by positivity)
  _=M_v*ln (1+T)/π+M_h*(c-(1-r))/π:=by field_simp
lemma W158(α:R)(E:0<α)(k:N):
  ∃K:R,0<K ∧ ∀u:R,0<=u->u^k*ex (-α*rt u)<=K:=by
 let K:R:=((2*k).factorial:R)/α^(2*k)
 refine⟨K,by positivity,fun u hu=>?_⟩
 have A:=rp (α*rt u) (by positivity) (2*k)
 have p:(α*rt u)^(2*k)=α^(2*k)*u^k:=by
  rw[MP,PM (rt u),Sq hu]
 rw[p] at A
 have H:(0:R)<((2*k).factorial:R):=cP.mpr (fP _)
 have D:α^(2*k)*u^k<=((2*k).factorial:R)*ex (α*rt u):=by
  linarith[(di H).mp A]
 have B:u^k<=K*ex (α*rt u):=by
  dsimp only[K];rw[dD,lI (by positivity)];linarith
 calc
  u^k*ex (-α*rt u)
   <=(K*ex (α*rt u))*ex (-α*rt u):=
     mR B (eP _).le
  _=K*ex (α*rt u+(-α*rt u)):=by rw[ma,<-eA]
  _=K:=by simp
lemma W159(α B:R)(F:0<α):
  ∃K:R,0<K ∧ ∀x:R,3<=x ->
   (ln x)^B*ex (-α*rt (ln x))<=K:=by
 let k:N:=Nce (max B 0)
 obtain⟨K,A,E⟩:=W158 α F k
 refine⟨K,A,fun x hx=>?_⟩
 have H:1<=ln x:=by
  have D:ex 1<=x:=by linarith[RE]
  simpa[lE] using lL (eP 1) D
 have p:(ln x)^B<=(ln x)^k:=by
  rw[<-rnP]
  exact reL H ((LL B 0).trans (lC _))
 exact(mR p (eP _).le).trans (E (ln x) (by linarith))
lemma W160{c0 u:R}(c:0<c0)(l:c0<=1)(U:4<=u):
  -ln (c0/rt u)<=2*u/c0:=by
 have H:0<rt u:=R.sqrt_pos.mpr (by linarith)
 rw[ld c.ne' H.ne',nb]
 have E:ln (rt u)<=rt u:=
  (rl H).trans (by linarith)
 have F:-ln c0<=1/c0:=by
  rw[<-lv,oD]
  exact(rl (inv_pos.mpr c)).trans (by linarith)
 have A:rt u<=u:=by
  have:rt u<=rt (u^2):=Rs (by nlinarith)
  rwa [sS (by linarith)] at this
 have B:1/c0<=u/c0:=dR (by linarith) c.le
 have D:u<=u/c0:=le_div_self (by linarith) c l
 have a:u/c0+u/c0=2*u/c0:=by ring
 linarith
lemma W161{a t:R}(ha:3/4<=a):
  ‖((a:C)+t*I)‖⁻¹<=2/(1+|t|):=by
 have A:(1+|t|)/2<= ‖(a:C)+t*I‖:=by
  have s:((1+|t|)/2)^2<=a^2+t^2:=by
   have H:|t|^2=t^2:=sq_abs t
   nlinarith[sQ (|t|-1),H]
  have B:‖(a:C)+t*I‖^2=a^2+t^2:=by
   rw[C.sq_norm,nA];simp[sq]
  exact lPL TZ (nN _) (by linarith)
 rw[show(2:R)/(1+|t|)=((1+|t|)/2)⁻¹ by field_simp]
 exact iA (by positivity) A
lemma W162{C_p:R}(hr:0<C_p)
  (k:∀(NN:N)(T:R)(f:N->C),3<=NN->2<=T ->
   (∀n:N,‖f n‖<=vM n) ->
   let y:R:=(NN:R)+1/2
   let c:R:=1+1/ln y
   ‖((2*π:R):C)⁻¹ *
     (∫t in (-T)..T,LS f ((c:C)+t*I)*TauCeti.W87 y c t) -
     ∑n∈Ik 1 NN,f n‖<=C_p*y*(ln y)^2/T)
  {NN:N} (S:3<=NN) {y u r T c c0 M_coef:R}
  (g:y=(NN:R)+1/2) (U:u=ln y)
  (q:r=c0/rt u) (Q:T=ex (c0*rt u))
  (e:c=1+1/u)
  (hb:0<c0) (V:c0<=1/20) (hj:0<M_coef)
  (hc:4<=u) (ha:2<=T)
  {f:N->C} (l:∀n:N,‖f n‖<=vM n)
  {F G:C->C} {RR:C}
  (w:∀t:R,LS f ((c:C)+t*I)=F ((c:C)+t*I))
  (hG:DO C G (uI (1-r) c ×ℂ uI (-T) T))
  (x:∀s∈uI (1-r) c ×ℂ uI (-T) T,s≠1 ->
   G s=F s*((y:C)^s/s)-RR*(s-1)⁻¹)
  (b:∀z:C,1-r<=z.re->z.re<=c->|z.im|<=T->r<= ‖z-1‖ ->
   ‖F z‖<=M_coef*u^2):
  ‖(∑n∈Ik 1 NN,f n)-RR‖ <=
   (C_p+20*M_coef)*y*u^3*ex (-c0*rt u):=by
 have hy:(3:R)<=y:=by
  have:(3:R)<=NN:=by exact_mod_cast S
  linarith
 have B:0<y:=by linarith
 have hi:2<=rt u:=by
  rw[show(2:R)=rt 4 by
   rw[show(4:R)=2^2 by norm_num,sS zT]]
  exact Rs hc
 have P:0<r:=by rw[q];positivity
 have hs:r<=1/20:=by rw[q];exact(dS hb.le (by linarith)).trans V
 have j:1<c:=by rw[e];linarith[dP zO (by linarith:0<u)]
 have hh:c<=2:=by
  have:1/u<=1:=(dO (by linarith)).mpr (by linarith)
  linarith
 let H:C->C:=fun s=>F s*((y:C)^s/s)
 have o:‖((2*π:R):C)⁻¹ *
   (∫t in (-T)..T,LS f ((c:C)+t*I)*TauCeti.W87 y c t) -
   ∑n∈Ik 1 NN,f n‖<=C_p*y*u^2/T:=by
  simpa[g,U,e] using k NN T f S ha l
 have W:∫t in (-T)..T,LS f ((c:C)+t*I)*TauCeti.W87 y c t =
   ∫t in (-T)..T,H ((c:C)+t*I):=by
  refine iC fun t _=>?_
  dsimp only[H];rw[TauCeti.W89,w t]
 rw[W] at o
 let M_ld:R:=M_coef*u^2
 have L:0<M_ld:=by positivity
 have Y:∀t∈ic (-T) T,
   ‖H (((1-r:R):C)+t*I)‖<=(2*M_ld*y^(1-r))/(1+|t|):=by
  intro t ht
  let z:C:=((1-r:R):C)+t*I
  have E:z.re=1-r:=by simp[z]
  have D:z.im=t:=by simp[z]
  have J:r<= ‖z-1‖:=by
   have A:=Ca (z-1)
   rw[sR,E,OR,show 1-r-1 = -r by ring,ag,
    aP P] at A
   exact A
  have K:=b z (by linarith) (by linarith) (by rw[D];exact al.mpr ht) J
  have p:‖(y:C)^z‖=y^(1-r):=by
   rw[Cn B,E]
  have v:‖z‖⁻¹<=2/(1+|t|):=W161 (by linarith)
  dsimp only[H]
  rw[nm,nD,p,dI]
  calc
   ‖F z‖*(y^(1-r)*‖z‖⁻¹)
    <=M_ld*(y^(1-r)*(2/(1+|t|))):=
      mM K (mL v (by positivity))
       (by positivity) L.le
   _=(2*M_ld*y^(1-r))/(1+|t|):=by ring
 have O:∀(u_im:R),|u_im|=T->∀σ∈ic (1-r) c,
   ‖H ((σ:C)+(u_im:R)*I)‖<=3*M_ld*y/T:=by
  intro u_im hu_im σ hσ
  let z:C:=(σ:C)+(u_im:R)*I
  have E:z.re=σ:=by simp[z]
  have D:z.im=u_im:=by simp[z]
  have J:r<= ‖z-1‖:=by
   have A:=Cab (z-1)
   rw[sI,D,one_im,SZ,hu_im] at A
   linarith
  have K:=b z (by linarith[hσ.1]) (by linarith[hσ.2]) (by rw[D,hu_im]) J
  have p:‖(y:C)^z‖<=3*y:=by
   rw[Cn B,E]
   have A:y^σ<=y^c:=reL (by linarith) hσ.2
   have h2:y^c<=3*y:=by
    rw[e,rA B,rO,rr B,<-U,
     MO (by linarith:u≠0)]
    nlinarith[RE]
   linarith
  have a:T<= ‖z‖:=by rw[<-hu_im,<-D];exact Cab z
  dsimp only[H]
  rw[nm,nD]
  calc
   ‖F z‖*(‖(y:C)^z‖/‖z‖)
    <=M_ld*(3*y/T):=
      mM K (dLD (by positivity) p (by linarith) a)
       (by positivity) L.le
   _=3*M_ld*y/T:=by ring
 have hg:=W157 (RR:=RR) P j
  (by linarith) hG x Y
  (O T (aP (by linarith)))
  (O (-T) (by rw[ag,aP (by linarith)]))
 have d:y^(1-r)=y*ex (-c0*rt u):=by
  rw[R.rpow_sub B,rO,dI,
   <-RN B.le,rr B,<-U,q]
  congr 2
  have m:u * -(c0/rt u) = -c0*(u/rt u):=by ring
  rw[m,R.div_sqrt]
 have M:T⁻¹=ex (-c0*rt u):=by
  rw[Q,<-R.exp_neg,neg_mul]
 have hl:ln (1+T)<=u:=by
  have h2:ln (1+T)<=ln 2+c0*rt u:=by
   calc
    ln (1+T)<=ln (2*T):=lL (by positivity) (by linarith)
    _=ln 2+ln T:=lM TZ (by positivity)
    _=ln 2+c0*rt u:=by rw[Q,lE]
  have hf:rt u<=u:=by
   have:rt u<=rt (u^2):=Rs (by nlinarith)
   rwa [sS (by linarith)] at this
  have hq:ln 2<=1:=by linarith[RL]
  nlinarith
 have i:(1:R)<= π:=by linarith[pT]
 have X:c-(1-r)<=2:=by linarith
 have hu:‖(∑n∈Ik 1 NN,f n)-RR‖ <=
   ‖((2*π:R):C)⁻¹*(∫t in (-T)..T,H ((c:C)+t*I)) - ∑n∈Ik 1 NN,f n‖ +
    ‖((2*π:R):C)⁻¹*(∫t in (-T)..T,H ((c:C)+t*I))-RR‖:=by
  have:=NO
   (((2*π:R):C)⁻¹*(∫t in (-T)..T,H ((c:C)+t*I))-RR)
   (((2*π:R):C)⁻¹*(∫t in (-T)..T,H ((c:C)+t*I)) - ∑n∈Ik 1 NN,f n)
  simpa[sub_sub_sub_cancel_left,AC] using this
 have hn:C_p*y*u^2/T<=C_p*y*u^3*ex (-c0*rt u):=by
  rw[dI,M]
  have hw:0<=C_p*y:=by positivity
  have:u^2<=u^3:=by nlinarith
  exact mR (by nlinarith) (eP _).le
 have hm:0<=ln (1+T):=lN (by linarith)
 have hk:0<=c-(1-r):=by linarith
 have ho:2*M_ld*y^(1-r)*ln (1+T)/π <=
   (2*M_coef)*y*u^3*ex (-c0*rt u):=by
  rw[d]
  have A:2*M_ld*(y*ex (-c0*rt u))*ln (1+T)/π <=
    2*M_ld*(y*ex (-c0*rt u))*u:=
   (dS (by positivity) i).trans (by gcongr)
  refine A.trans_eq ?_
  dsimp only[M_ld];ring
 have hp:(3*M_ld*y/T)*(c-(1-r))/π <=
   (18*M_coef)*y*u^3*ex (-c0*rt u):=by
  rw[dI (3*M_ld*y) T,M]
  have A:(3*M_ld*y*ex (-c0*rt u))*(c-(1-r))/π <=
    6*M_ld*y*ex (-c0*rt u):=by
   refine(dS (by positivity) i).trans ?_
   have:=mL X
    (by positivity:0<=3*M_ld*y*ex (-c0*rt u))
   linarith
  refine A.trans ?_
  have hv:u^2<=u^3:=by nlinarith
  have hx:0<=M_coef*y*u^3*ex (-c0*rt u):=by positivity
  dsimp only[M_ld]
  calc
   6*(M_coef*u^2)*y*ex (-c0*rt u)
    <=6*(M_coef*u^3)*y*ex (-c0*rt u):=by gcongr
   _<=18*M_coef*y*u^3*ex (-c0*rt u):=by linarith
 linarith
end MeasureTheory.PolynomialSiegelWalfisz
end
end
section
namespace Nat
instance neZero_lcm(m n:N) [NZ m] [NZ n]:NZ (lcm m n):=
 ⟨lcm_ne_zero (Nn m) (Nn n)⟩
end Nat
section
open Finset Filter
namespace TauCeti
lemma W163{CC ε:R}(c:1<=CC)(B:0<ε):
  ∃A>0,∀n:N,n≠0->CC^(pF n).card<=A*(n:R)^ε:=by
 obtain⟨P,E⟩:=eventually_atTop.1 <|
  ((tendsto_rpow_atTop B).comp tT).eventually
   (Fe CC)
 refine⟨CC^P,pP (ll zO c) _,fun n hn=>?_⟩
 have H:((pF n).filter (· < P)).card<=P:=by
  have s:(pF n).filter (· < P) ⊆ rg P:=
   fun _ hp=>MR.2 (mF.1 hp).2
  simpa using Fc s
 have F:(∏p∈(pF n),(p:R))<=n:=by
  simpa only[CP] using(cL (α:=R)).mpr
   (LD (pZ hn) (PD n))
 calc
  CC^(pF n).card = ∏_p∈(pF n),CC:=(PC CC).symm
  _<=∏p∈(pF n),(if p<P then CC else 1)*(p:R)^ε:=by
   apply PR (fun _ _=>lT zo c)
   intro p hp
   have D:(1:R)<=p:=by
    exact_mod_cast(pM hp).one_lt.le
   split_ifs with h
   · exact lMR (lT zo c)
      (Ro D B.le)
   · simpa using E p (by omega)
  _=CC^((pF n).filter (· < P)).card*(∏p∈(pF n),(p:R))^ε:=by
   rw[fp,<-prod_filter,PC,R.finsetProd_rpow]
   exact fun _ _=>cN _
  _<=CC^P*(n:R)^ε:=by gcongr
end TauCeti
end
section
lemma MulChar.IsQuadratic.changeLevel{RR:Type*} [Cg RR]
  {n m:N}{χ:Dc RR n}(A:(IQ χ))(h:n∣m):
  (CL h χ).IsQuadratic:=by
 intro a
 by_cases ha:IsUnit a
 · rw[<-ha.unit_spec,cD]
   exact A _
 · exact Oi (MN _ ha)
namespace DirichletCharacter
lemma W164{RR:Type*} [Cg RR]
  {n m:N} [NZ m]{χ:Dc RR n}(h:n∣m):
  (changeLevel h χ).IsQuadratic↔ (IQ χ):=by
 refine⟨?_,fun A=>A.changeLevel h⟩
 intro A a
 by_cases ha:IsUnit a
 · obtain⟨u,U⟩:=Zm.unitsMap_surjective h ha.unit
   have hv:=A (u:Zm m)
   rw[cD] at hv
   rw[<-ha.unit_spec,<-U,Zm.unitsMap_val]
   exact hv
 · exact Oi (MN χ ha)
end DirichletCharacter
end
section
namespace DirichletCharacter
open ArithmeticFunction Finset
variable {RR:Type*} [CZ RR]{M NN:N}
lemma W165(χ:Dc RR M)
  {n:N}(hn:n≠0)(k:N):AF (χ ·) (n^k)=χ n^k:=by
 rw[<-χ.apply_eq_toArithmeticFunction_apply (pz _ hn),cp,Mw]
lemma W166{RR:Type*} [CZ RR]{d n:N}(h:d∣n)
  (χ:Dc RR d){m:N}(hm:(NC m) n):changeLevel h χ m=χ m:=by
 simpa using changeLevel_eq_cast_of_dvd' χ h (a:=(m:Z)) (Ni.mpr hm)
@[simp] lemma W167 {RR:Type*} [CZ RR] {M NN:N}
  (χ:Dc RR M) (ψ:Dc RR NN) (n:N):
  χ.mul ψ n=χ n*ψ n:=by
 by_cases hn:(NC n) (Nlc M NN)
 · rw[Dm,my,
    W166 _ _ hn,W166 _ _ hn]
 · have H:χ.mul ψ n=0:=
    (χ.mul ψ).map_nonunit (by rwa [Zi])
   rw[H]
   have b:¬ (NC n) M ∨ ¬ (NC n) NN:=by
    by_contra! h
    exact hn ((h.1.mul_right h.2).of_dvd_right (Lc M NN))
   rcases b with h | h
   · rw[χ.map_nonunit (by rwa [Zi]),zero_mul]
   · rw[ψ.map_nonunit (by rwa [Zi]),mul_zero]
lemma W168(χ:Dc RR M)(ψ:Dc RR NN):
  AF (χ.mul ψ ·) =
   (AF (χ ·)).pmul (AF (ψ ·)):=by
 ext n
 rw[PA]
 by_cases hn:n=0
 · simp[hn]
 · rw[<-(χ.mul ψ).apply_eq_toArithmeticFunction_apply hn,
    <-χ.apply_eq_toArithmeticFunction_apply hn,
    <-ψ.apply_eq_toArithmeticFunction_apply hn,W167]
lemma W169{NN:N} [NZ NN]
  (χ:Dc C NN){s:C}(hs:1<s.re):
  Lm (AF (χ ·)) s ((LFn χ) s):=by
 rw[χ.LFunction_eq_LSeries hs]
 exact(LSeriesHasSum_congr s _ χ.apply_eq_toArithmeticFunction_apply).mp
  (ZL χ hs).LSeriesHasSum
end DirichletCharacter
end
section
open Finset Complex Filter
open scoped Topology
namespace DirichletCharacter
lemma W170{M p:N}(χ:Dc C M)
  (hp:2<=p){δ:R}(A:0<= δ){s:C}(hs:δ<= s.re):
  ‖χ p*(p:C)^(-s)‖<=(2:R)^(-δ):=by
 have P:1<=p:=(by decide:1<=2).trans hp
 rw[nm,cn P,Cne]
 calc
  ‖χ p‖*(p:R)^(-s.re)<=(p:R)^(-s.re):=
   mLL (by positivity) (χ.norm_le_one p)
  _<=(p:R)^(-δ):=
   reL (by exact_mod_cast P) (by linarith)
  _<=(2:R)^(-δ):=
   Rrp (by norm_num) (by exact_mod_cast hp) (by linarith)
lemma W171{M p:N}
  (χ:Dc C M)(hp:2<=p){δ:R}{s:C}(hs:δ<= s.re):
  1-(2:R)^(-δ)<= ‖1-χ p*(p:C)^(-s)‖:=by
 rcases le_or_gt 0 δ with hδ | hδ
 · have h:=W170 χ hp hδ hs
   have t:=nSL (1:C) (χ p*(p:C)^(-s))
   rw[norm_one] at t
   linarith
 · have h:=Ro (by norm_num:(1:R)<=2) (neg_nonneg.mpr hδ.le)
   exact(sub_nonpos.mpr h).trans (nN _)
lemma W172{M NN:N}(χ:Dc C M)
  {s:C}(hs:s.re≠0):
  (∏p∈(pF NN),(1-χ p*(p:C)^(-s)))≠0:=by
 refine PI.2 fun p hp h=>?_
 have hp:=pM hp
 have A:χ p*(p:C)^(-s)=1:=(so.1 h).symm
 rcases hs.lt_or_gt with hs | hs
 · by_cases u:IsUnit (p:Zm M)
   · have l:1<‖χ p*(p:C)^(-s)‖:=by
      rw[nm,cn hp.pos,<-u.unit_spec,χ.unit_norm_eq_one,
       oM,Cne]
      exact oR (by exact_mod_cast hp.one_lt) (by linarith)
     rw[A,norm_one] at l
     exact LI _ l
   · rw[χ.map_nonunit u,zero_mul] at A
     exact zero_ne_one A
 · have l:=(W170 χ hp.two_le hs.le lr).trans_lt
    (Rg (by norm_num) (neg_neg_of_pos hs))
   rw[A,norm_one] at l
   exact(lt_self_iff_false 1).mp l
lemma W173{δ ε:R}
  (D:0<δ)(E:0<ε):
  ∃A>0,∀(M NN:N),NN≠0->∀(χ:Dc C M) (s:C),δ<= s.re ->
   ‖∏p∈(pF NN),(1-χ p*(p:C)^(-s))‖<=A*(NN:R)^ε ∧
   ‖(∏p∈(pF NN),(1-χ p*(p:C)^(-s)))⁻¹‖<=A*(NN:R)^ε:=by
 let r:R:=2^(-δ)
 have F:0<=r:=by positivity
 have G:r<1:=Rg (by norm_num) (by linarith)
 let K:=max (1+r) (1-r)⁻¹
 have k:1<=K:=lT (by linarith) (LL _ _)
 obtain⟨A,a,B⟩:=TauCeti.W163 k E
 refine⟨A,a,fun M NN hN χ s hs=>?_⟩
 have H (p:N) (hp:p∈(pF NN)):
   ‖1-χ p*(p:C)^(-s)‖<=K∧‖(1-χ p*(p:C)^(-s))⁻¹‖<=K:=by
  have P:=(pM hp).two_le
  have hz:=W170 χ P D.le hs
  have l:1-r<= ‖1-χ p*(p:C)^(-s)‖:=
   W171 χ P hs
  constructor
  · have U:=NO (1:C) (χ p*(p:C)^(-s))
    simp only[norm_one] at U
    have u:‖1-χ p*(p:C)^(-s)‖<=1+r:=by linarith
    exact u.trans (LL _ _)
  · rw[nI]
    exact(iA (by linarith) l).trans (lR _ _)
 constructor
 · rw[nPP]
   exact(PR (fun _ _=>nN _) (fun p hp=>(H p hp).1)).trans
    (by simpa using B NN hN)
 · rw[<-prod_inv_distrib,nPP]
   exact(PR (fun _ _=>nN _) (fun p hp=>(H p hp).2)).trans
    (by simpa using B NN hN)
lemma W174{δ ε:R}(B:0<δ)(D:0<ε):
  ∃A>0,∀(M NN:N) [NZ M] [NZ NN] (χ:Dc C M)
   (m:M∣NN) (s:C),δ<= s.re->(χ≠1∨s≠1) ->
   ‖(changeLevel m χ).LFunction s‖<=A*(NN:R)^ε*‖(LFn χ) s‖ ∧
   ‖(LFn χ) s‖<=A*(NN:R)^ε*‖(changeLevel m χ).LFunction s‖:=by
 obtain⟨A,a,hb⟩:=W173 B D
 refine⟨A,a,fun M NN _ _ χ m s hs h=>?_⟩
 obtain⟨u,i⟩:=hb M NN (Nn NN) χ s hs
 have e:=LFunction_changeLevel m χ h
 have n:=W172 (NN:=NN) χ (B.trans_le hs).ne'
 constructor
 · rw[e,nm,mc]
   exact mR u (nN _)
 · have I:(LFn χ) s=(changeLevel m χ).LFunction s *
     (∏p∈(pF NN),(1-χ p*(p:C)^(-s)))⁻¹:=by
    rw[e,ma,Ml n,mO]
   rw[I,nm,mc]
   exact mR i (nN _)
end DirichletCharacter
end
section
namespace DirichletCharacter
variable {NN:N}
lemma W175{χ:Dc C NN}{p:N}
  (hp:p.Prime)(A:χ p = -1)(k:N):
  χ.zetaMul (p^k)=if _root_.Even k then 1 else 0:=by
 simp only[zM,Ac,SP hp]
 simp_rw [<-χ.apply_eq_toArithmeticFunction_apply (pz _ hp.ne_zero),
  cp,Mw,A,neg_one_geom_sum]
 simp only[N.even_add_one,ite_not]
variable [NZ NN]
lemma W176(χ:Dc C NN){s:C}(hs:1<s.re):
  LS χ.zetaMul s=rz s*(LFn χ) s:=by
 rw[zM,<-Aco,LCC,χ.LFunction_eq_LSeries hs]
 · congr 1
   · simp_rw [<-lz hs,
      <-An]
   · exact(LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
 · exact Af.LSeriesSummable_zeta_iff.mpr hs
 · exact(LSeriesSummable_congr _ fun h=>(χ.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
    ZL χ hs
lemma W177(χ:Dc C NN){s:C}(hs:1<s.re):
  Lm χ.zetaMul s (rz s*(LFn χ) s):=by
 rw[<-W176 χ hs]
 exact(χ.LSeriesSummable_zetaMul hs).LSeriesHasSum
end DirichletCharacter
end
section
open Complex
open scoped ComplexOrder
namespace DirichletCharacter
variable {NN:N}{χ:Dc C NN}
lemma W178(A:(IQ χ)){s:R}(hs:0<= s)
  {n:N}(hn:1<=n):
  (-log (1-χ n*(n:C)^(-(s:C)))).im=0:=by
 have hx:(n:C)^(-(s:C))=((n:R)^(-s):R):=by
  rw[RC n.cast_nonneg,Of,CR]
 have x:0<=(n:R)^(-s):=by positivity
 have X:(n:R)^(-s)<=1:=
  RP (mod_cast hn) (neg_nonpos.mpr hs)
 rw[neg_im,neg_eq_zero,log_im,arg_eq_zero_iff,hx]
 rcases A n with h | h | h <;> simp[h] <;> linarith
variable [NZ NN]
lemma W179(A:(IQ χ)){s:R}(hs:1<s):
  0<(LFn χ) s:=by
 have S:1<(s:C).re:=by rwa [cr]
 rw[LF χ S,<-LSeries_eulerProduct_exp_log χ S]
 set f:N.Primes->C:=fun p=>-log (1-χ p*(p:C)^(-(s:C)))
 have F (p:N.Primes):f p=((f p).re:C):=
  ce (cr _).symm <| by
   rw[ri,W178 A (by linarith) p.prop.one_lt.le]
 rw[tC F,<-ofReal_tsum,<-ofReal_exp]
 exact zero_lt_real.mpr (eP _)
lemma W180(B:(IQ χ))(A:χ≠1):
  0<(LFn χ) 1:=by
 refine LN ?_ (LZ A).symm
 have hc:ContinuousWithinAt (fun s:R=>(LFn χ) s) (Ii 1) 1:=
  ((Dd A).continuous.comp Cl).continuousWithinAt
 rw[<-RO]
 exact ge_of_tendsto hc.tendsto <| eventually_nhdsWithin_of_forall fun s hs =>
  (W179 B hs).le
lemma W181(A:(IQ χ))(B:χ≠1){s:R}(hs:1<= s):
  0<(LFn χ) s:=by
 rcases hs.eq_or_lt with rfl | hs
 · simpa using W180 A B
 · exact W179 A hs
lemma W182(B:(IQ χ))(A:χ≠1){β:R}
  (h:∀σ∈sic β 1,(LFn χ) σ≠0):0<(LFn χ) β:=by
 rcases le_or_gt 1 β with hβ | hβ
 · exact W181 B A hβ
 have i (σ:R):((LFn χ) σ).im=0:=W62 B σ (.inr A)
 have E:=C.pos_iff.mp (W181 B A lr)
 refine C.pos_iff.mpr ⟨?_,(i β).symm⟩
 by_contra hle
 have H:COO (fun σ:R=>((LFn χ) σ).re) (ic β 1):=
  (cR.comp ((Dd A).continuous.comp
   Cl)).continuousOn
 obtain⟨c,hc,D⟩:=intermediate_value_Ico hβ.le H ⟨nt.mp hle,by simpa using E.1⟩
 exact h c hc (ce D (i c))
end DirichletCharacter
end
section
open ArithmeticFunction
open scoped ComplexOrder
namespace DirichletCharacter
variable {M NN:N}
def W183 (χ:Dc C M)
  (ψ:Dc C NN):Af C:=
 (χ.zetaMul*AF (ψ ·))*AF (χ.mul ψ ·)
lemma W184(ψ:Dc C NN)
  (g h:Af C):
  (AF (ψ ·)).pmul (g*h) =
   (AF (ψ ·)).pmul g*(AF (ψ ·)).pmul h:=by
 ext n
 simp only[PA,am,mS]
 refine sC rfl fun x hx=>?_
 obtain⟨e,hn⟩:=NA.mp hx
 have ha:x.1≠0:=by intro h;apply hn;rw[<-e,h,zero_mul]
 have hb:x.2≠0:=by intro h;apply hn;rw[<-e,h,mul_zero]
 rw[<-ψ.apply_eq_toArithmeticFunction_apply hn,<-ψ.apply_eq_toArithmeticFunction_apply ha,
  <-ψ.apply_eq_toArithmeticFunction_apply hb,<-e,cM,map_mul]
 ring
lemma W185(χ:Dc C M)
  (ψ:Dc C NN):
  χ.W183 ψ=χ.zetaMul*(AF (ψ ·)).pmul χ.zetaMul:=by
 rw[W183,zM,W184 ψ,
  Ap,W168,
  pc (AF (ψ ·)),ma]
lemma W186(χ:Dc C M)
  (ψ:Dc C NN){p:N}(hp:p.Prime)(k:N):
  χ.W183 ψ (p^k) = ∑i∈rg (k+1),
   χ.zetaMul (p^i)*(AF (ψ ·)).pmul χ.zetaMul (p^(k-i)):=by
 rw[W185,am,
  N.sum_divisorsAntidiagonal (fun a b =>
   χ.zetaMul a*(AF (ψ ·)).pmul χ.zetaMul b),
  SP hp]
 refine sC rfl fun i hi=>?_
 rw[<-pow_sub_mul_pow p (N.le_of_lt_succ (Fs.mem_range.mp hi)),
  N.mul_div_cancel _ (pP hp.pos _)]
lemma W187(χ:Dc C M)(ψ:Dc C NN):
  χ.W183 ψ=ψ.W183 χ:=by
 simp only[W183,zM,W168]
 rw[pc (AF (χ ·))]
 ring
lemma W188(χ:Dc C M)
  (ψ:Dc C NN):(χ.W183 ψ).IsMultiplicative:=
 (χ.isMultiplicative_zetaMul.mul ψ.isMultiplicative_toArithmeticFunction).mul
  (χ.mul ψ).isMultiplicative_toArithmeticFunction
@[simp] lemma W189 (χ:Dc C M)
  (ψ:Dc C NN):χ.W183 ψ 1=1:=
 (χ.W188 ψ).map_one
lemma W190{χ:Dc C M}
  {ψ:Dc C NN}(B:(IQ ψ)){p:N}(hp:p.Prime)
  (A:χ p = -1)(k:N):
  0<=(AF (ψ ·)).pmul χ.zetaMul (p^k):=by
 rw[PA,W175 hp A]
 split_ifs with hk
 · rw[mO,W165 ψ hp.ne_zero]
   rcases B p with h | h | h
   · simp[h,pN]
   · simp[h]
   · simp[h,hk.neg_one_pow]
 · simp
lemma W191
  {χ:Dc C M}{ψ:Dc C NN}
  (A:(IQ χ))(B:(IQ ψ)){p:N}(hp:p.Prime)
  (P:χ p = -1)(k:N):0<= χ.W183 ψ (p^k):=by
 rw[W186 χ ψ hp]
 refine sN fun i _=>?_
 exact mN (zetaMul_prime_pow_nonneg (MulChar.isQuadratic_iff_sq_eq_one.mp A) hp i)
  (W190 B hp P (k-i))
lemma W192{χ:Dc C M}
  {ψ:Dc C NN}(A:(IQ χ))(B:(IQ ψ))
  {p:N}(hp:p.Prime)(k:N):0<= χ.W183 ψ (p^k):=by
 by_cases P:χ p = -1
 · exact W191 A B hp P k
 by_cases E:ψ p = -1
 · rw[W187]
   exact W191 B A hp E k
 have D:0<= ψ p:=by rcases B p with h | h | h <;> simp_all
 have s:=MulChar.isQuadratic_iff_sq_eq_one.mp A
 rw[W186 χ ψ hp]
 refine sN fun i _=>?_
 rw[PA,W165 ψ hp.ne_zero]
 exact mN (Dz s _)
  (mN (pN D _) (Dz s _))
lemma W193{χ:Dc C M}
  {ψ:Dc C NN}(A:(IQ χ))(B:(IQ ψ))(n:N):
  0<= χ.W183 ψ n:=by
 rcases eN n 0 with rfl | hn
 · simp
 rw[(χ.W188 ψ).multiplicative_factorization _ hn]
 exact PN fun p hp =>
  W192 A B (pM hp) _
lemma W194[NZ M] [NZ NN]
  (χ:Dc C M)(ψ:Dc C NN){s:C}(hs:1<s.re):
  Lm (χ.W183 ψ) s
   (rz s*(LFn χ) s*(LFn ψ) s*(χ.mul ψ).LFunction s):=by
 exact Ll
  (Ll (χ.W177 hs)
   (ψ.W169 hs))
  ((χ.mul ψ).W169 hs)
end DirichletCharacter
end
section
open Complex Metric
namespace DirichletCharacter
variable {M NN:N} [NZ M] [NZ NN]
variable (χ:Dc C M)(ψ:Dc C NN)
lemma W195(D:χ≠1)(E:ψ≠1)
  (A:χ.mul ψ≠1){s:C}(hs:s∈cB (2:C) (3/2)):
  ‖(LFn χ) s*(LFn ψ) s*(χ.mul ψ).LFunction s‖ <=
   343*((M:R)*NN)^2:=by
 have F:‖s-2‖<=3/2:=mem_closedBall_iff_norm.mp hs
 have r:1/2<= s.re:=by
  have l:=neg_abs_le (s-2).re
  have a:=Ca (s-2)
  norm_num [sR] at l a
  linarith
 have G:‖s‖<=7/2:=by
  have:=norm_le_insert (2:C) s
  norm_num [Nv (2:C) s] at this
  linarith
 have H {L:N} [NZ L] (ρ:Dc C L) (B:ρ≠1):
   ‖ρ.LFunction s‖<=7*L:=by
  have hb:= ρ.W55 B (by linarith:0<s.re)
  apply hb.trans
  apply(di (by linarith:0<s.re)).mpr
  nlinarith
 have c:(Nlc M NN:R)<=(M:R)*NN:=by
  exact_mod_cast LD (Nmu (np M) (np NN))
   (Lc M NN)
 rw[nm,nm]
 calc
  _<=(7*(M:R))*(7*NN)*(7*Nlc M NN):=
   mM (mM (H χ D) (H ψ E) (nN _) (by positivity))
    (H (χ.mul ψ) A) (nN _) (by positivity)
  _<=(7*M)*(7*NN)*(7*((M:R)*NN)):=by gcongr
  _=343*((M:R)*NN)^2:=by ring
end DirichletCharacter
end
end
section
section
open Complex Finset Filter MeasureTheory Metric Real Set Topology
open scoped ComplexOrder
namespace MeasureTheory.PolynomialSiegelWalfisz
lemma W196{q:N} [NZ q]
  {χ:Dc C q}(G:χ≠1){z:C}
  (b:1-1/(2*(ln q+2))<=z.re)(J:‖z‖<=2):
  ‖(LFn χ) z‖<=6*(ln q+2):=by
 have Y:q≠1:=fun h=>G (χ.level_one' h)
 have X:2<=q:=by have:=np q;omega
 have B:(1:R)<(q:R):=by exact_mod_cast(by omega:1<q)
 have A:(0:R)<q:=by positivity
 have H:0<=ln q:=lN B.le
 have a:(3:R)/4<=z.re:=by
  have D:1/(2*(ln q+2))<=1/4:=by
   rw[df (by positivity) (by norm_num)]
   linarith
  linarith
 have I:0<z.re:=by linarith
 have L:(q:R)^(1-z.re)<=ex 1:=by
  rw[rr A]
  refine R.exp_le_exp.mpr ?_
  have D:1-z.re<=1/(2*(ln q+2)):=by linarith
  have F:ln q*(1-z.re)<=ln q*(1/(2*(ln q+2))):=
   mL D H
  have c:ln q*(1/(2*(ln q+2)))<=1:=by
   rw[mv,dO (by positivity)]
   linarith
  linarith
 have M:ex 1<=3:=by linarith[RE]
 rw[χ.W54 G I,nm]
 let g1:R->R:=(si 1 (q:R)).indicator (fun t=>ex 1*t⁻¹)
 let g2:R->R:=(Ii (q:R)).indicator (fun t=>(q:R)*t^(-(z.re+1)))
 have g:IntOn g1 (Ii (1:R)):=by
  have D:IntOn (fun t:R=>ex 1*t⁻¹) (si 1 (q:R)):=by
   have W:COO (fun t:R=>ex 1*t⁻¹) (uI 1 (q:R)):=
    CT.mul (continuousOn_id.inv₀ fun t ht=>by
     rw[SU B.le] at ht;simp only[iE];linarith[ht.1])
   exact(intervalIntegrable_iff_integrableOn_Ioc_of_le B.le).mp W.intervalIntegrable
  exact((iII me).mpr D).integrableOn
 have i:IntOn g2 (Ii (1:R)):=by
  have F:IntOn (fun t:R=>(q:R)*t^(-(z.re+1))) (Ii (q:R)):=
   (il (by linarith) A).const_mul (q:R)
  exact((iII mI).mpr F).integrableOn
 have O:‖∫t in Ii (1:R),
   (∑k∈Ik 1 ⌊t⌋₊,χ k)*(t:C)^(-(z+1))‖ <=
   ∫t in Ii (1:R),(g1 t+g2 t):=by
  refine Mn (g.add i) ?_
  filter_upwards [Ma mI] with t ht
  have E:1<t:=ht
  have T:0<t:=zO.trans E
  rw[nm,Cn T,Cne,aR,OR]
  by_cases Q:t<=(q:R)
  · have m:t∈si 1 (q:R):= ⟨E,Q⟩
    have n:t∉Ii (q:R):=nt.mpr Q
    simp only[g1,g2,iM m,Si n,AZ]
    have S:‖∑k∈Ik 1 ⌊t⌋₊,χ k‖<=t:=by
     calc
      ‖∑k∈Ik 1 ⌊t⌋₊,χ k‖<=∑k∈Ik 1 ⌊t⌋₊,‖χ k‖:=nL _ _
      _<=∑_k∈Ik 1 ⌊t⌋₊,(1:R):=sL fun k _=>χ.norm_le_one k
      _=(⌊t⌋₊:R):=by simp
      _<=t:=fL T.le
    have K:t*t^(-(z.re+1))=t^(1-z.re)*t⁻¹:=by
     conv_lhs => arg 1;rw[<-rO t]
     rw[<-rA T,<-rNO t,<-rA T]
     congr 1;ring
    have U:t^(1-z.re)<=ex 1:=by
     by_cases l:z.re<=1
     · exact(rL T.le Q (by linarith)).trans L
     · exact(RP E.le (by linarith)).trans
        (ro zo)
    calc
     ‖∑k∈Ik 1 ⌊t⌋₊,χ k‖*t^(-(z.re+1))
      <=t*t^(-(z.re+1)):=mR S (rN T.le _)
     _=t^(1-z.re)*t⁻¹:=K
     _<=ex 1*t⁻¹:=mR U (by positivity)
  · push Not at Q
    have n:t∉si 1 (q:R):=fun h=>not_le.mpr Q h.2
    simp only[g1,g2,Si n,
     iM (show t∈Ii (q:R) from Q),zA]
    exact mR (χ.W52 G ⌊t⌋₊) (rN T.le _)
 have v:∫t in Ii (1:R),g1 t=ex 1*ln q:=by
  dsimp only[g1]
  rw[Ms me,
   ST.inter_eq_right.mpr IF,
   <-iL B.le,II,
   IP zO A,de]
 have V:∫t in Ii (1:R),g2 t=(q:R)^(1-z.re)/z.re:=by
  dsimp only[g2]
  rw[Ms mI,
   ST.inter_eq_right.mpr (ISI B.le),
   IM,IT (by linarith) A]
  have u:(q:R)*(q:R)^(-z.re)=(q:R)^(1-z.re):=by
   conv_lhs => arg 1;rw[<-rO (q:R)]
   rw[<-rA A,<-sub_eq_add_neg]
  have d:-(z.re+1)+1 = -z.re:=by ring
  rw[d,div_neg,nv,nn,mul_div_assoc',u]
 have P:∫t in Ii (1:R),(g1 t+g2 t)<=3*ln q+6:=by
  rw[integral_add g i,v,V]
  have D:ex 1*ln q<=3*ln q:=
   mR M H
  have F:(q:R)^(1-z.re)/z.re<=4:=by
   rw[di I]
   linarith
  linarith
 calc
  ‖z‖*‖∫t in Ii (1:R),(∑k∈Ik 1 ⌊t⌋₊,χ k)*(t:C)^(-(z+1))‖
   <=2*(3*ln q+6):=
     mM J (O.trans P) (nN _) zT
  _=6*(ln q+2):=by ring
lemma W197{q:N} [NZ q]
  {χ:Dc C q}(B:χ≠1){σ:R}
  (L:1-1/(4*(ln q+2))<= σ)(i:σ<=1):
  ‖dd (LFn χ) (σ:C)‖<=24*(ln q+2)^2:=by
 have Q:(1:R)<=q:=by exact_mod_cast np q
 have G:0<=ln q:=lN Q
 let r:R:=1/(4*(ln q+2))
 have E:0<r:=by positivity
 have l:r<=1/8:=by
  dsimp only[r]
  rw[df (by positivity) (by norm_num)]
  linarith
 have b:∀z∈Sp (σ:C) r,‖(LFn χ) z‖<=6*(ln q+2):=by
  intro z hz
  have d:‖z-(σ:C)‖=r:=by simpa[mem_sphere,dN] using hz
  have F:1-1/(2*(ln q+2))<=z.re:=by
   have A:=(Ca (z-(σ:C))).trans d.le
   rw[sR,cr] at A
   have I:2*r=1/(2*(ln q+2)):=by dsimp only[r];field_simp;ring
   linarith[(al.mp A).1]
  have H:‖z‖<=2:=by
   have n:‖(σ:C)‖<=1:=by
    rw[nR,Rn,Ab (by linarith)]
    exact i
   calc
    ‖z‖=‖(z-(σ:C))+(σ:C)‖:=by ring_nf
    _<= ‖z-(σ:C)‖+‖(σ:C)‖:=NL _ _
    _<=r+1:=aL d.le n
    _<=2:=by linarith
  exact W196 B F H
 have D:=Cno E
  (Dd B).diffContOnCl b
 refine D.trans_eq ?_
 dsimp only[r]
 field_simp
 ring
lemma W198(n:N):
  ∀w:C,w≠1 ->
   iD n (fun z:C=>(1-z)⁻¹) w=(n.factorial:C)*(1-w)^(-(n+1:Z)):=by
 induction n with
 | zero =>
  intro w _
  simp
 | succ n ih =>
  intro w hw
  have E:iD n (fun z:C=>(1-z)⁻¹) =ᶠ[𝓝 w]
    fun z=>(n.factorial:C)*(1-z)^(-(n+1:Z)):=by
   filter_upwards [isOpen_ne.mem_nhds hw] with z hz
   exact ih z hz
  rw[iteratedDeriv_succ,E.deriv_eq]
  have W:1-w≠0:=sub_ne_zero.mpr hw.symm
  have d:HA (fun z:C=>1-z) (-1) w:=by
   simpa using(HI w).const_sub (1:C)
  have D:HA (fun z:C=>(1-z)^(-(n+1:Z)))
    (((-(n+1:Z):Z):C)*(1-w)^(-(n+1:Z)-1)*(-1)) w:=
   HA.comp (h₂:=fun x:C=>x^(-(n+1:Z))) (h:=fun z:C=>1-z) w
    (hasDerivAt_zpow (-(n+1:Z)) (1-w) (Oi W)) d
  have A:=D.const_mul (n.factorial:C)
  rw[A.deriv]
  have e:(-(n+1:Z)-1:Z) = -((n+1:N)+1:Z):=by omega
  rw[e,nf]
  push_cast
  ring
lemma W199(f:N->C)(m n:N):
  (LM^[m] f) n=(LG n)^m*f n:=by
 induction m generalizing f with
 | zero => simp
 | succ m ih =>
  rw[Function.iterate_succ_apply,ih,LM]
  ring
lemma W200{a:N->C}
  (H:∀n,(a n).im=0∧0<=(a n).re)
  (B:∀m:N,ls (LM^[m] a) 2)(m:N):
  (LS (LM^[m] a) 2).im=0∧0<=(LS (LM^[m] a) 2).re:=by
 have A:∀n:N,
   (Lt (LM^[m] a) 2 n).im=0 ∧
    0<=(Lt (LM^[m] a) 2 n).re:=by
  intro n
  rcases eN n 0 with rfl | hn0
  · simp
  · rw[tZ hn0,W199,<-nCL]
    have e:a n=((a n).re:C):=ce rfl (by simp[(H n).1])
    have d:(n:C)^(2:C)=(((n:R)^2:R):C):=by
     rw[show(2:C)=((2:N):C) by norm_num,cNC];norm_cast
    rw[e,d]
    have D:(((ln n:C)^m*((a n).re:C))/(((n:R)^2:R):C)) =
      (((ln n^m*(a n).re/(n:R)^2:R):C)):=by
     push_cast;ring
    rw[D,ri,cr]
    exact⟨rfl,DN (mN (pN (Rl n) m) (H n).2)
     (sQ _)⟩
 have i:(LS (LM^[m] a) 2).im=0:=by
  rw[LS,C.im_tsum (B m)]
  simp[fun n=>(A n).1]
 have r:0<=(LS (LM^[m] a) 2).re:=by
  rw[LS,rT (B m)]
  exact tN fun n=>(A n).2
 exact⟨i,r⟩
lemma W201{P:C->C}{a:N->C}{B0 δ β:R}
  (J:DD C P)
  (E:∀n,(a n).im=0∧0<=(a n).re)
  (hN:a 1=1)
  (V:∀s:C,1<s.re->Lm a s (rz s*P s))
  (hB₀:1<=B0)
  (U:∀s∈cB (2:C) (3/2),‖P s‖<=B0)
  (hW:0<δ)(hδ16:δ<=1/16)
  (h8:1-δ<= β)(hB:β<1)
  (hneg:(rz (β:C)*P (β:C)).re<=0):
  (1-β)/(2*ex (2*δ)*(120*B0)^(4*δ))<=(P 1).re:=by
 let G:C->C:=fun s=>De P 1 s+RZ s*P s
 have hg:DD C G:=by
  have d:DD C (De P 1):=
   dU.mp ((cd univ_mem).mpr J.differentiableOn)
  exact d.add (differentiable_riemannZeta₀.mul J)
 let g:C->C:=fun w=>G (2-w)
 have M:DD C g:=
  hg.comp ((differentiable_const (2:C)).sub differentiable_id)
 have Y:∀s:C,s≠1->rz s*P s=G s+P 1/(s-1):=by
  intro s hs1
  have X:s-1≠0:=sub_ne_zero.mpr hs1
  dsimp only[G]
  rw[dNN P hs1,Sl,RA hs1]
  field_simp
  ring
 let B:R:=15*B0
 have hf:0<B:=by positivity
 have hn:∀w∈Sp (0:C) (3/2),‖g w‖<=B:=by
  intro w hw
  have H:‖w‖=3/2:=by simpa[mem_sphere,dt] using hw
  let s:C:=2-w
  have hG:s∈cB (2:C) (3/2):=by
   rw[Mm,dN]
   have:s-2 = -w:=by dsimp only[s];ring
   rw[this,NG,H]
  have hC:‖P s‖<=B0:=U s hG
  have h9:‖P 1‖<=B0:=U 1 (by rw[Mm,dN];norm_num)
  have Q:(1/2:R)<= ‖s-1‖:=by
   have hP:s-1=1-w:=by dsimp only[s];ring
   rw[hP]
   have hJ:=nSL w 1
   rw[Nv,H,norm_one] at hJ
   linarith
  have hq:s≠1:=fun h=>by rw[h,su,nZ] at Q;linarith
  have h7:(1/2:R)<= s.re:=by
   have A:=(Ca w).trans H.le
   have e:s.re=2-w.re:=by simp[s]
   linarith[(al.mp A).2]
  have h4:‖s‖<=7/2:=by
   calc
    ‖s‖=‖(2:C)-w‖:=rfl
    _<= ‖(2:C)‖+‖w‖:=NO _ _
    _=7/2:=by norm_num [H]
  have hX:‖RZ s‖<=8:=by
   have h0:=W30 (by linarith:0<s.re)
   have hdiv:‖s‖/s.re<=7:=by
    rw[di (by linarith:0<s.re)];linarith
   linarith
  have d:‖De P 1 s‖<=4*B0:=by
   rw[dNN P hq,Sl,nD]
   calc
    ‖P s-P 1‖/‖s-1‖<=(‖P s‖+‖P 1‖)/(1/2):=
     dLD (by positivity) (NO _ _) (by norm_num) Q
    _<=(B0+B0)/(1/2):=by gcongr
    _=4*B0:=by ring
  change ‖De P 1 s+RZ s*P s‖<=B
  calc
   ‖De P 1 s+RZ s*P s‖<= ‖De P 1 s‖+‖RZ s‖*‖P s‖:=
    (NL _ _).trans (by rw[nm])
   _<=4*B0+8*B0:=aL d (mM hX hC (nN _) (by norm_num))
   _<=B:=by dsimp only[B];linarith
 let b:N->C:=fun n=>(n.factorial:C)⁻¹*iD n g 0
 have hj:∀n:N,‖b n‖<=B*(2/3:R)^n:=by
  intro n
  have hO:=C.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
   (by norm_num:(0:R)<3/2) M.diffContOnCl hn
  dsimp only[b]
  rw[nm,nI,nNC]
  have F:(0:R)<(n.factorial:R):=cP.mpr (fP n)
  calc
   (n.factorial:R)⁻¹*‖iD n g 0‖
    <=(n.factorial:R)⁻¹*((n.factorial:R)*B/(3/2)^n):=
      mL hO (by positivity)
   _=B*(2/3:R)^n:=by
     rw[<-Mu,IL F.ne',dI,<-inv_pow]
     norm_num
 have K:La a<=1:=by
  refine LS.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx=>?_
  exact(V (x:C) (by simpa using hx)).LSeriesSummable
 have L:La a<(2:C).re:=
  K.trans_lt (by norm_cast)
 have S:∀m:N,ls (LM^[m] a) 2:=fun m =>
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
   (by
    induction m with
    | zero => exact L
    | succ m ih => rw[Function.iterate_succ_apply',LS.abscissaOfAbsConv_logMul];exact ih)
 let c:N->C:=fun n=>(n.factorial:C)⁻¹*LS (LM^[n] a) 2
 have hb:∀n:N,(c n).im=0∧0<=(c n).re:=by
  intro n
  obtain⟨hT,e⟩:=W200 E S n
  dsimp only[c]
  rw[show(n.factorial:C)⁻¹=(((n.factorial:R)⁻¹:R):C) by push_cast;rfl,
   C.im_ofReal_mul,Cr,hT,mul_zero]
  exact⟨rfl,mN (by positivity) e⟩
 have hl:1<=(c 0).re:=by
  dsimp only[c]
  simp only[fZ,cO,inv_one,oM,Function.iterate_zero,iE]
  have u:ls a 2:=by simpa using S 0
  rw[LS,rT u]
  have ht:ss fun n:N=>(Lt a 2 n).re:=
   (Ch u.hasSum).summable
  have D:∀n:N,0<=(Lt a 2 n).re:=by
   intro n
   rcases eN n 0 with rfl | hn0
   · simp
   · rw[tZ hn0]
     have z:a n=((a n).re:C):=ce rfl (by simp[(E n).1])
     have hD:(n:C)^(2:C)=(((n:R)^2:R):C):=by
      rw[show(2:C)=((2:N):C) by norm_num,cNC];norm_cast
     rw[z,hD,Cd,cr]
     exact DN (E n).2 (sQ _)
  have A:(Lt a 2 1).re<=∑' n,(Lt a 2 n).re:=
   ht.le_tsum 1 fun n _=>D n
  have ht1:(Lt a 2 1).re=1:=by
   rw[tZ oZ,hN];simp
  linarith
 have ha:∀n:N,b n=c n-P 1:=by
  intro n
  have hQ:g =ᶠ[𝓝 (0:C)] fun w=>LS a (2-w)-P 1*(1-w)⁻¹:=by
   filter_upwards [Mi.mem_nhds (Mf zO:(0:C)∈mb 0 1)]
    with w hw
   have H:‖w‖<1:=by simpa[MB,dt] using hw
   have r:1<(2-w).re:=by
    have:=(Ca w).trans_lt H
    simp only[sR,re_ofNat]
    linarith[(aLL.mp this).2]
   have hI:2-w≠1:=fun h=>by simp[h] at r
   have hM:LS a (2-w)=rz (2-w)*P (2-w):=
    (V (2-w) r).LSeries_eq
   have f:=Y (2-w) hI
   have W:2-w-1=1-w:=by ring
   dsimp only[g]
   rw[hM,f,W,dI]
   ring
  have hH:iD n g 0 =
    iD n (fun w=>LS a (2-w)) 0 -
     iD n (fun w=>P 1*(1-w)⁻¹) 0:=by
   rw[hQ.iteratedDeriv_eq n]
   have A:ContDiffAt C n (fun w=>LS a (2-w)) 0:=by
    have hd:DO C (fun w=>LS a (2-w)) (mb 0 1):=fun w hw=>by
     have I:‖w‖<1:=by simpa[MB,dt] using hw
     have r:1<(2-w).re:=by
      have:=(Ca w).trans_lt I
      simp only[sR,re_ofNat];linarith[(aLL.mp this).2]
     have hU:La a<(2-w).re:=
      K.trans_lt (EReal.coe_lt_coe_iff.mpr r)
     exact((LSeries_hasDerivAt hU).differentiableAt.comp w
      ((dC (2:C)).sub DI)).differentiableWithinAt
    exact(hd.contDiffOn Mi).contDiffAt
     (Mi.mem_nhds (Mf zO))
   have i:ContDiffAt C n (fun w=>P 1*(1-w)⁻¹) 0:=by
    have hd:DO C (fun w=>P 1*(1-w)⁻¹) (mb 0 1):=fun w hw=>by
     have I:‖w‖<1:=by simpa[MB,dt] using hw
     have hL:1-w≠0:=by
      intro h;have:w=1:=(so.mp h).symm;simp[this] at I
     exact((dC (P 1)).mul
      (((dC (1:C)).sub DI).inv
       hL)).differentiableWithinAt
    exact(hd.contDiffOn Mi).contDiffAt
     (Mi.mem_nhds (Mf zO))
   exact iteratedDeriv_fun_sub A i
  have hm:iD n (fun w=>LS a (2-w)) 0 =
    LS (LM^[n] a) 2:=by
   rw[iteratedDeriv_comp_const_sub]
   dsimp only
   rw[SZ,SM,LSeries_iteratedDeriv n L,<-ma,<-MP]
   norm_num
  have hr:iD n (fun w=>P 1*(1-w)⁻¹) 0=P 1*(n.factorial:C):=by
   rw[iteratedDeriv_const_mul_field,W198 n 0 zero_ne_one]
   simp
  dsimp only[b,c]
  rw[hH,hm,hr,mSS]
  have F:(n.factorial:C)≠0:=N.cast_ne_zero.mpr (N.factorial_ne_zero n)
  rw[mLC,Il F,mO]
 let w1:R:=2-β
 have t:1<w1:=by dsimp only[w1];linarith
 have h3:w1<=17/16:=by dsimp only[w1];linarith
 have hE:g (w1:C)=rz (β:C)*P (β:C)+P 1/((1-β:R):C):=by
  have W:(2:C)-(w1:C)=(β:C):=by dsimp only[w1];push_cast;ring
  have q:(β:C)≠1:=by exact_mod_cast hB.ne
  have f:=Y (β:C) q
  dsimp only[g]
  rw[W]
  have X:((β:C)-1) = -((1-β:R):C):=by push_cast;ring
  rw[X,div_neg] at f
  linear_combination -f
 have O:HasSum (fun n:N=>b n*(w1:C)^n) (g (w1:C)):=by
  have h:=C.hasSum_taylorSeries_of_entire M 0 (w1:C)
  refine h.congr_fun fun n=>?_
  dsimp only[b]
  simp only[SZ,SM]
  ring
 let NN:N:=Nce (4*ln (8*B))+1
 have hh:0<NN:=sP _
 have hu:‖∑' k:N,b (NN+k)*(w1:C)^(NN+k)‖<=1/2:=by
  have hc:ss fun k:N=>(B*(3/4:R)^NN)*(3/4:R)^k:=
   (sO (by norm_num) (by norm_num)).mul_left _
  have hk:∀k:N,
    ‖b (NN+k)*(w1:C)^(NN+k)‖<=(B*(3/4:R)^NN)*(3/4:R)^k:=by
   intro k
   rw[nm,nw,nR,rn (by linarith)]
   have hK:(2/3:R)*w1<=3/4:=by linarith
   calc
    ‖b (NN+k)‖*w1^(NN+k)
     <=(B*(2/3:R)^(NN+k))*w1^(NN+k):=
       mR (hj (NN+k)) (by positivity)
    _=B*((2/3:R)*w1)^(NN+k):=by rw[MP];ring
    _<=B*(3/4:R)^(NN+k):=
      mL (pL (by positivity) hK _) hf.le
    _=(B*(3/4:R)^NN)*(3/4:R)^k:=by rw[pA];ring
  have hv:‖∑' k:N,b (NN+k)*(w1:C)^(NN+k)‖<=4*B*(3/4:R)^NN:=by
   calc
    ‖∑' k:N,b (NN+k)*(w1:C)^(NN+k)‖
     <=∑' k:N,(B*(3/4:R)^NN)*(3/4:R)^k:=
       tB hc.hasSum hk
    _=(B*(3/4:R)^NN)*(1-3/4:R)⁻¹:=by
      rw[tL,tO (by norm_num) (by norm_num)]
    _=4*B*(3/4:R)^NN:=by ring
  refine hv.trans ?_
  have j:ex (1/4:R)<=4/3:=by
   have A:ex 1<=(4/3:R)^4:=by
    have:=RE
    norm_num at this ⊢
    linarith
   have i:(ex (1/4:R))^4=ex 1:=by
    rw[<-Re];norm_num
   exact lPL (n:=4) (by norm_num) (by norm_num) (by linarith)
  have hY:4*ln (8*B)<=(NN:R):=by
   dsimp only[NN]
   have A:4*ln (8*B)<=(Nce (4*ln (8*B)):R):=lC _
   push_cast;linarith
  have hZ:8*B<=(4/3:R)^NN:=by
   calc
    8*B=ex (ln (8*B)):=(eL (by positivity)).symm
    _<=ex ((NN:R)*(1/4)):=R.exp_le_exp.mpr (by linarith)
    _=(ex (1/4:R))^NN:=Re _ NN
    _<=(4/3:R)^NN:=pL (eP _).le j NN
  have hS:(3/4:R)^NN*(4/3:R)^NN=1:=by rw[<-MP];norm_num
  have hp:0<(4/3:R)^NN:=by positivity
  rw[show(3/4:R)^NN=((4/3:R)^NN)⁻¹ from el hS,
   <-dI,di hp]
  linarith
 have T:g (w1:C) =
   (∑n∈rg NN,b n*(w1:C)^n) + ∑' k:N,b (NN+k)*(w1:C)^(NN+k):=by
  simpa[AC] using(O.tsum_eq ▸ O.summable.sum_add_tsum_nat_add NN).symm
 have ho:∑n∈rg NN,(w1:C)^n=((w1:C)^NN-1)/((1-β:R):C):=by
  have hV:(w1:C)≠1:=by exact_mod_cast t.ne'
  have hA:(w1:C)-1=((1-β:R):C):=by dsimp only[w1];push_cast;ring
  rw[geom_sum_eq hV,hA]
 have hs:∑n∈rg NN,b n*(w1:C)^n =
   (∑n∈rg NN,c n*(w1:C)^n)-P 1*(((w1:C)^NN-1)/((1-β:R):C)):=by
  simp only[ha,sub_mul,SD,<-mS,ho]
 have he:rz (β:C)*P (β:C)+P 1*(w1:C)^NN/((1-β:R):C) =
   (∑n∈rg NN,c n*(w1:C)^n) + ∑' k:N,b (NN+k)*(w1:C)^(NN+k):=by
  have h1β:((1-β:R):C)≠0:=C.ofReal_ne_zero.mpr (by linarith)
  rw[hs,hE] at T
  have hF:P 1/((1-β:R):C)+P 1*(((w1:C)^NN-1)/((1-β:R):C)) =
    P 1*(w1:C)^NN/((1-β:R):C):=by
   field_simp;ring
  linear_combination T-hF
 have h5:1<=(∑n∈rg NN,c n*(w1:C)^n).re:=by
  rw[cre]
  have v:0∈rg NN:=Fs.mem_range.mpr hh
  have D:∀n∈rg NN,0<=(c n*(w1:C)^n).re:=by
   intro n _
   rw[<-OF,rMR]
   exact mN (hb n).2 (by positivity)
  have l:=Fs.single_le_sum D v
  simp only[PZ,mO] at l
  exact hl.trans l
 have h6:-((1:R)/2)<=(∑' k:N,b (NN+k)*(w1:C)^(NN+k)).re:=by
  exact(al.mp ((Ca _).trans hu)).1
 have hi:(1/2:R)*(1-β)/w1^NN<=(P 1).re:=by
  have e:=cG Cre he
  rw[aR,aR,<-OF,Cd,
   rMR] at e
  have hR:(1:R)/2<=(P 1).re*w1^NN/(1-β):=by linarith
  have p:0<1-β:=by linarith
  have hz:0<w1^NN:=by positivity
  rw[lI p] at hR
  rw[di hz]
  linarith
 have y:(NN:R)<=4*ln (8*B)+2:=by
  dsimp only[NN]
  have A:(Nce (4*ln (8*B)):R)<4*ln (8*B)+1:=
   nce (mN (by norm_num) (lN (by dsimp only[B];linarith)))
  push_cast;linarith
 have hy:w1^NN<=ex (2*δ)*(120*B0)^(4*δ):=by
  have o:w1<=ex δ:=by
   have A:1+δ<=ex δ:=by linarith[ra δ]
   dsimp only[w1];linarith
  calc
   w1^NN<=(ex δ)^NN:=pL (by linarith) o NN
   _=ex ((NN:R)*δ):=(Re δ NN).symm
   _<=ex ((4*ln (8*B)+2)*δ):=
     R.exp_le_exp.mpr (mR y hW.le)
   _=ex (2*δ)*ex (4*δ*ln (8*B)):=by
     rw[<-eA];congr 1;ring
   _=ex (2*δ)*(8*B)^(4*δ):=by
     rw[rr (by positivity),mc (4*δ)]
   _=ex (2*δ)*(120*B0)^(4*δ):=by dsimp only[B];congr 2;ring
 refine lT ?_ hi
 have A:(1-β)/(2*ex (2*δ)*(120*B0)^(4*δ)) =
   ((1/2:R)*(1-β))/(ex (2*δ)*(120*B0)^(4*δ)):=by ring
 rw[A]
 exact dL (by linarith) (by positivity) hy
lemma W202{q1 q2:N} [NZ q1] [NZ q2]
  {χ1:Dc C q1}{χ2:Dc C q2}
  (p:(Pr χ1))(P:(Pr χ2))
  (q:(IQ χ1))(l:q1<q2):
  χ1.mul χ2≠1:=by
 intro h1
 have m:CL (Nd q1 q2) χ1 *
   CL (DV q1 q2) χ2=1:=h1
 have s:CL (Nd q1 q2) χ1 *
   CL (Nd q1 q2) χ1=1:=by
  rw[<-sq]
  exact(q.changeLevel (Nd q1 q2)).sq_eq_one
 have e:CL (DV q1 q2) χ2 =
   CL (Nd q1 q2) χ1:=by
  calc
   CL (DV q1 q2) χ2
    = 1*CL (DV q1 q2) χ2:=(oM _).symm
   _=(CL (Nd q1 q2) χ1 *
      CL (Nd q1 q2) χ1) *
      CL (DV q1 q2) χ2:=by rw[s]
   _=CL (Nd q1 q2) χ1*1:=by rw[ma,m]
   _=CL (Nd q1 q2) χ1:=mO _
 have hc:=cG Dco e
 rw[DC,DC,
  (Di χ1).mp p,
  (Di χ2).mp P] at hc
 omega
lemma W203(Q:N):
  ∃c0:R,0<c0 ∧ ∀(q:N) [NZ q],q<=Q ->
   ∀(χ:Dc C q),χ≠1->c0<= ‖(LFn χ) 1‖:=by
 classical
 induction Q with
 | zero => exact⟨1,zO,fun q _ hq=>absurd hq (not_le.mpr (np q))⟩
 | succ Q ih =>
  obtain⟨c1,c,D⟩:=ih
  let S:Fs (Dc C (Q+1)):=Fu.filter (· ≠ 1)
  have H:∃c2:R,0<c2 ∧
    ∀(χ:Dc C (Q+1)),χ≠1->c2<= ‖(LFn χ) 1‖:=by
   by_cases s:S.Nonempty
   · obtain⟨χ0,B,m⟩:=S.exists_min_image (fun χ=>‖(LFn χ) 1‖) s
     have n:χ0≠1:=(mF.mp B).2
     have P:0<‖(LFn χ0) 1‖:=
      norm_pos_iff.mpr (LZ n)
     exact⟨‖(LFn χ0) 1‖,P,fun χ A =>
      m χ (mF.mpr ⟨mU _,A⟩)⟩
   · refine⟨1,zO,fun χ A=>?_⟩
     exact(s ⟨χ,mF.mpr ⟨mU _,A⟩⟩).elim
  obtain⟨c2,p,E⟩:=H
  refine⟨min c1 c2,lt_min c p,fun q _ hq χ A=>?_⟩
  rcases eq_or_lt_of_le hq with rfl | hlt
  · exact(mr c1 c2).trans (E χ A)
  · exact(ML c1 c2).trans (D q (N.lt_succ_iff.mp hlt) χ A)
lemma W204(η:R)(B:0<η){x:R}(hx:1<=x):
  ln x<=x^η/η:=by
 have X:0<x:=zO.trans_le hx
 have A:η*ln x<=ex (η*ln x):=
  (ll (by linarith) (ra (η*ln x))).le
 rw[mc,<-rr X] at A
 exact(lI B).mpr (by linarith)
lemma W205{ε:R}(hu:0<ε):
  ∃CC:R,0<CC ∧ ∀(q:N) [NZ q] (χ:Dc C q),
   (Pr χ)->χ≠1->(IQ χ)->CC*(q:R)^(-ε)<= ‖(LFn χ) 1‖:=by
 let δ:R:=min (ε/16) (1/16)
 have L:0<δ:=lt_min (by positivity) (by norm_num)
 have O:δ<=1/16:=mr _ _
 have hp:8*δ<= ε/2:=by have:δ<= ε/16:=ML _ _;linarith
 by_cases x:∃(q1:N) (_:NZ q1) (χ1:Dc C q1) (β1:R),
   (Pr χ1)∧χ1≠1∧(IQ χ1) ∧
   1-δ<= β1∧β1<1∧(LFn χ1) (β1:C)=0
 · obtain⟨q1,hn,χ1,β1,i,M,u,o,t,z⟩:=x
   obtain⟨c0,c,hf⟩:=W203 q1
   have p:(0:R)<q1:=cP.mpr (np q1)
   have y:(1:R)<=q1:=by exact_mod_cast np q1
   have F:0<2+ln q1:=by linarith[lN y]
   let K1:R:=2*ex (2*δ)*(41160*(q1:R)^2)^(4*δ)*(2+ln q1)
   have hk:0<K1:=by positivity
   let K2:R:=2+ln q1+2/ε
   have hl:0<K2:=by positivity
   let CC:R:=min c0 ((1-β1)/(K1*K2))
   refine⟨CC,lt_min c (by positivity),fun q _ χ G B D=>?_⟩
   have Q:(1:R)<=q:=by exact_mod_cast np q
   have H:(0:R)<q:=by positivity
   by_cases l:q<=q1
   · have E:(q:R)^(-ε)<=1:=
      RP Q (by linarith)
     calc
      CC*(q:R)^(-ε)<=CC*1:=mL E (by positivity)
      _=CC:=mO CC
      _<=c0:=ML _ _
      _<= ‖(LFn χ) 1‖:=hf q l χ B
   · push Not at l
     have K:χ1.mul χ≠1:=W202 i G u l
     let P:C->C:=fun s=>(LFn χ1) s*(LFn χ) s*(χ1.mul χ).LFunction s
     have W:DD C P:=
      ((Dd M).mul
       (Dd B)).mul
       (Dd K)
     have I:∀n:N,(χ1.W183 χ n).im=0 ∧
       0<=(χ1.W183 χ n).re:=fun n=>by
      have h:=Dc.W193 u D n
      exact⟨(C.le_def.mp h).2.symm,(C.le_def.mp h).1⟩
     have J:∀s∈cB (2:C) (3/2),‖P s‖<=343*((q1:R)*q)^2:=
      fun s hs=>Dc.W195 χ1 χ M B
       K hs
     have e:(rz (β1:C)*P (β1:C)).re<=0:=by
      dsimp only[P]
      rw[z,zero_mul,zero_mul,mul_zero,zero_re]
     have Y:(1:R)<=343*((q1:R)*q)^2:=by
      have A:(1:R)<=(q1:R)*q:=by nlinarith
      nlinarith
     have r:=W201 W I
      (Dc.W189 χ1 χ)
      (fun s hs=>by
       simpa[P,ma] using Dc.W194 χ1 χ hs)
      Y J L O o t e
     have j:(120*(343*((q1:R)*q)^2))^(4*δ) =
       (41160*(q1:R)^2)^(4*δ)*(q:R)^(8*δ):=by
      have A:120*(343*((q1:R)*q)^2)=(41160*(q1:R)^2)*(q:R)^2:=by
       ring
      rw[A,mw (by positivity) (by positivity),
       <-rnP (q:R) 2,<-rM H.le]
      congr 2;push_cast;ring
     rw[j] at r
     have a:(P 1).re<=(2+ln q1)*(2+ln ((q1:R)*q)) *
       ‖(LFn χ) 1‖:=by
      have A:(P 1).re<= ‖P 1‖:=(lS _).trans (Ca _)
      have h2:‖(LFn χ1) 1‖<=2+ln q1:=by
       linarith[Dc.W56 χ1 M]
      have h3:‖(χ1.mul χ).LFunction 1‖<=2+ln ((q1:R)*q):=by
       have T:=Dc.W56 (χ1.mul χ) K
       have d:(0:R)<Nlc q1 q:=
        cP.mpr (pZ (N.lcm_ne_zero (Nn q1) (Nn q)))
       have b:(Nlc q1 q:R)<=(q1:R)*q:=by
        exact_mod_cast LD (Nmu (np q1) (np q))
         (Lc q1 q)
       linarith[lL d b]
      have hg:‖P 1‖=(‖(LFn χ1) 1‖*‖(χ1.mul χ).LFunction 1‖)*‖(LFn χ) 1‖:=by
       simp only[P,nm];ring
      rw[hg] at A
      exact A.trans (mR
       (mM h2 h3 (nN _) F.le) (nN _))
     have X:2+ln ((q1:R)*q)<=K2*(q:R)^(ε/2):=by
      rw[lM p.ne' H.ne']
      have k:(1:R)<=(q:R)^(ε/2):=Ro Q (by positivity)
      have m:=W204 (ε/2) (by positivity) Q
      have ha:(q:R)^(ε/2)/(ε/2)=(2/ε)*(q:R)^(ε/2):=by ring
      rw[ha] at m
      have ho:2+ln q1<=(2+ln q1)*(q:R)^(ε/2):=
       lMR F.le k
      dsimp only[K2];linarith
     have f:0<2+ln ((q1:R)*q):=by
      have:1<=(q1:R)*q:=by nlinarith
      linarith[lN this]
     have E:(q:R)^(-ε)<=((q:R)^(8*δ)*(q:R)^(ε/2))⁻¹:=by
      rw[<-rA H,<-RN H.le]
      exact reL Q (by linarith)
     have hd:CC<=(1-β1)/(K1*K2):=mr _ _
     have he:CC*(q:R)^(-ε) <=
       (1-β1)/(2*ex (2*δ) *
        ((41160*(q1:R)^2)^(4*δ)*(q:R)^(8*δ))) /
        ((2+ln q1)*(2+ln ((q1:R)*q))):=by
      calc
       CC*(q:R)^(-ε)
        <=((1-β1)/(K1*K2))*((q:R)^(8*δ)*(q:R)^(ε/2))⁻¹:=
          mM hd E (by positivity) (by positivity)
       _=(1-β1)/(K1*(q:R)^(8*δ)*(K2*(q:R)^(ε/2))):=by field_simp
       _<=(1-β1)/(K1*(q:R)^(8*δ)*(2+ln ((q1:R)*q))):=by
         exact dL (by linarith) (by positivity)
          (mL X (by positivity))
       _=(1-β1)/(2*ex (2*δ) *
          ((41160*(q1:R)^2)^(4*δ)*(q:R)^(8*δ))) /
          ((2+ln q1)*(2+ln ((q1:R)*q))):=by
         dsimp only[K1];field_simp
     exact he.trans ((di (mP F f)).mpr
      (by linarith[r,a]))
 ·
  let CC:R:= δ/(2*ex (2*δ)*(840:R)^(4*δ))
  refine⟨CC,by positivity,fun q _ χ G B D=>?_⟩
  have Q:(1:R)<=q:=by exact_mod_cast np q
  have H:(0:R)<q:=by positivity
  have g:∀σ∈sic (1-δ) 1,(LFn χ) (σ:C)≠0:=by
   intro σ hσ T
   exact x ⟨q,inferInstance,χ,σ,G,B,D,hσ.1,hσ.2,T⟩
  have V:(0:C)<(LFn χ) ((1-δ:R):C):=
   Dc.W182 D B g
  have e:(rz ((1-δ:R):C)*(LFn χ) ((1-δ:R):C)).re<=0:=by
   have S:0<1-δ:=by linarith
   have A:((1-δ:R):C)≠1:=by
    rw[<-RO,Ne,C.ofReal_inj]
    linarith
   have hj:=W30 (s:=((1-δ:R):C)) S
   rw[nR,rn S.le,cr,ds S.ne'] at hj
   have v:(rz ((1-δ:R):C)).re<=0:=by
    rw[RA A,aR,
     show((1-δ:R):C)-1 = -(δ:C) by push_cast;ring,
     inv_neg,Cne,<-RI,cr]
    have hm:(16:R)<= δ⁻¹:=by
     rw[lc (by norm_num) L]
     norm_num
     linarith
    linarith[C.re_le_norm (RZ ((1-δ:R):C))]
   have hr:=C.le_def.mp V.le
   rw[cmu,<-hr.2,C.zero_im,mul_zero,SZ]
   exact mul_nonpos_of_nonpos_of_nonneg v hr.1
  have J:∀s∈cB (2:C) (3/2),‖(LFn χ) s‖<=7*(q:R):=by
   intro s hs
   have hc:‖s-2‖<=3/2:=mem_closedBall_iff_norm.mp hs
   have ht:(1/2:R)<= s.re:=by
    have A:=(Ca (s-2)).trans hc
    simp only[sR,re_ofNat] at A
    linarith[(al.mp A).1]
   have hq:‖s‖<=7/2:=by
    calc
     ‖s‖=‖(s-2)+2‖:=by ring_nf
     _<= ‖s-2‖+‖(2:C)‖:=NL _ _
     _<=3/2+2:=by norm_num;linarith
     _=7/2:=by ring
   have hb:= χ.W55 B (by linarith:0<s.re)
   refine hb.trans ?_
   rw[di (by linarith:0<s.re)]
   nlinarith
  have I:∀n:N,(χ.zetaMul n).im=0∧0<=(χ.zetaMul n).re:=fun n=>by
   have h:=Dz (MulChar.isQuadratic_iff_sq_eq_one.mp D) n
   exact⟨(C.le_def.mp h).2.symm,(C.le_def.mp h).1⟩
  have r:=W201 (Dd B)
   I χ.isMultiplicative_zetaMul.map_one
   (fun s hs=>Dc.W177 χ hs)
   (by linarith:(1:R)<=7*q) J L O lr (by linarith) e
  have U:1-(1-δ)=δ:=by ring
  have w:(120*(7*(q:R)))^(4*δ)=(840:R)^(4*δ)*(q:R)^(4*δ):=by
   rw[show 120*(7*(q:R))=840*(q:R) by ring,
    mw (by norm_num) H.le]
  rw[U,w] at r
  have E:(q:R)^(-ε)<=(q:R)^(-(4*δ)):=
   reL Q (by linarith)
  calc
   CC*(q:R)^(-ε)<=CC*(q:R)^(-(4*δ)):=
    mL E (by positivity)
   _=δ/(2*ex (2*δ)*((840:R)^(4*δ)*(q:R)^(4*δ))):=by
     dsimp only[CC];rw[RN H.le];field_simp
   _<=((LFn χ) 1).re:=r
   _<= ‖(LFn χ) 1‖:=(lS _).trans (Ca _)
lemma eSB{ε:R}(P:0<ε):
  ∃CC:R,0<CC ∧ ∀(q:N) [NZ q] (χ:Dc C q),
   χ≠1->(IQ χ)->CC*(q:R)^(-ε)<= ‖(LFn χ) 1‖:=by
 obtain⟨C0,c,L⟩:=W205 (ε:= ε/2) (by positivity)
 obtain⟨A,a,O⟩:=
  Dc.W174 (δ:=1) (ε:= ε/2)
   zO (by positivity)
 refine⟨C0/A,dP c a,fun q _ χ hχ J=>?_⟩
 let n:NZ χ.conductor:=
  ⟨nz (Nn q) χ.conductor_dvd_level⟩
 let χ0:= (prc χ)
 have I:(Pr χ0):= χ.primitiveCharacter_isPrimitive
 have e:χ0≠1:=by
  intro B
  dsimp only[χ0] at B
  apply hχ
  rw[<-χ.changeLevel_primitiveCharacter,B,CH]
 have Q:(IQ χ0):=by
  rw[<-Dc.W164 χ.conductor_dvd_level,
   χ.changeLevel_primitiveCharacter]
  exact J
 have l:= @L χ.conductor n χ0 I e Q
 have o:=(@O χ.conductor q n _ χ0 χ.conductor_dvd_level 1 (by simp) (Oi e)).2
 rw[χ.changeLevel_primitiveCharacter] at o
 have E:(0:R)<χ.conductor:=cP.mpr (pZ n.out)
 have M:(0:R)<q:=cP.mpr (np q)
 have D:(χ.conductor:R)<=q:=by
  exact_mod_cast LD (np q) χ.conductor_dvd_level
 have H:(q:R)^(-(ε/2))<=(χ.conductor:R)^(-(ε/2)):=
  Rrp E D (by linarith)
 have K:C0*(q:R)^(-(ε/2))<= ‖(LFn χ) 1‖*(A*(q:R)^(ε/2)):=by
  rw[mc ‖(LFn χ) 1‖]
  exact(mL H c.le).trans (l.trans o)
 have F:(q:R)^(-ε)*(q:R)^(ε/2)=(q:R)^(-(ε/2)):=by
  rw[<-rA M];congr 1;ring
 have d:(C0/A)*(q:R)^(-ε)*(A*(q:R)^(ε/2)) =
   C0*(q:R)^(-(ε/2)):=by
  rw[<-F];field_simp
 have G:0<A*(q:R)^(ε/2):=by positivity
 exact LMR (d.symm ▸ K) G
lemma W206{ε:R}(Y:0<ε):
  ∃CC:R,0<CC ∧ ∀(q:N) [NZ q] (χ:Dc C q),
   χ≠1->(IQ χ)->∀σ:R,1-CC*(q:R)^(-ε)<= σ ->
    (LFn χ) (σ:C)≠0:=by
 obtain⟨C1,p,c⟩:=eSB (ε:= ε/2) (by positivity)
 let K:R:=2+4/ε
 have V:0<K:=by positivity
 let CC:R:=min (1/(4*K)) (C1/(48*K^2))
 refine⟨CC,lt_min (by positivity) (by positivity),fun q _ χ hχ G σ hσ B=>?_⟩
 by_cases g:1<= σ
 · exact χ.LFunction_ne_zero_of_one_le_re (Oi hχ) (by simpa using g) B
 push Not at g
 have Q:(1:R)<=q:=by exact_mod_cast np q
 have A:(0:R)<q:=by positivity
 have L:ln q+2<=K*(q:R)^(ε/4):=by
  have O:=W204 (ε/4) (by positivity) Q
  have J:(q:R)^(ε/4)/(ε/4)=(4/ε)*(q:R)^(ε/4):=by ring
  rw[J] at O
  have X:(2:R)<=2*(q:R)^(ε/4):=
   lMR zT (Ro Q (by positivity))
  dsimp only[K];linarith
 have l:1-1/(4*(ln q+2))<= σ:=by
  have H:CC<=1/(4*K):=ML _ _
  have I:(q:R)^(-ε)<=(q:R)^(-(ε/4)):=
   reL Q (by linarith)
  have W:CC*(q:R)^(-ε)<=1/(4*(ln q+2)):=by
   calc
    CC*(q:R)^(-ε)<=(1/(4*K))*(q:R)^(-(ε/4)):=
     mM H I (by positivity) (by positivity)
    _=1/(4*(K*(q:R)^(ε/4))):=by
      rw[RN A.le];field_simp
    _<=1/(4*(ln q+2)):=by
      refine dL zo (by linarith[lN Q]) ?_
      linarith
  linarith
 let f:R->C:=fun t=>(LFn χ) (t:C)
 have D:∀t∈ic σ 1,HA f (dd (LFn χ) (t:C)) t:=fun t _=>by
  have hd:=(Dd hχ (t:C)).hasDerivAt
  simpa[f] using hd.comp_ofReal
 have M:∀t∈ic σ 1,‖dd (LFn χ) (t:C)‖<=24*(ln q+2)^2:=by
  intro t ht
  exact W197 hχ (l.trans ht.1) ht.2
 have m:‖f 1-f σ‖<=(24*(ln q+2)^2)*‖(1:R)-σ‖:=by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (f:=f) (f':=fun t=>dd (LFn χ) (t:C))
   (fun t ht=>(D t ht).hasDerivWithinAt) M (convex_Icc σ 1)
   (ST.left_mem_Icc.mpr g.le) (ST.right_mem_Icc.mpr g.le)
 have E:‖(LFn χ) 1‖<=(24*(ln q+2)^2)*(1-σ):=by
  simpa[f,B,rn (sub_pos.mpr g).le] using m
 have S:=c q χ hχ G
 have T:(ln q+2)^2<=K^2*(q:R)^(ε/2):=by
  calc
   (ln q+2)^2<=(K*(q:R)^(ε/4))^2:=
    pL (by linarith[lN Q]) L 2
   _=K^2*((q:R)^(ε/4))^2:=by ring
   _=K^2*(q:R)^(ε/2):=by
     rw[<-rnP ((q:R)^(ε/4)) 2,<-rM A.le]
     push_cast;ring_nf
 have s:1-σ<=CC*(q:R)^(-ε):=by linarith
 have H:CC<=C1/(48*K^2):=mr _ _
 have F:(q:R)^(ε/2)*(q:R)^(-ε)=(q:R)^(-(ε/2)):=by
  rw[<-rA A];congr 1;ring
 have P:‖(LFn χ) 1‖<=(C1/2)*(q:R)^(-(ε/2)):=by
  calc
   ‖(LFn χ) 1‖<=(24*(ln q+2)^2)*(1-σ):=E
   _<=(24*(K^2*(q:R)^(ε/2)))*(CC*(q:R)^(-ε)):=
     mM (by linarith) s (by linarith) (by positivity)
   _<=(24*(K^2*(q:R)^(ε/2)))*((C1/(48*K^2))*(q:R)^(-ε)):=
     mL (mR H (by positivity))
      (by positivity)
   _=(C1/2)*((q:R)^(ε/2)*(q:R)^(-ε)):=by field_simp;ring
   _=(C1/2)*(q:R)^(-(ε/2)):=by rw[F]
 have U:0<C1*(q:R)^(-(ε/2)):=by positivity
 linarith
lemma W207{ε:R}(E:0<ε):
  ∃c:R,0<c ∧ ∀(q:N) [NZ q] (χ:Dc C q),χ≠1 ->
   ∀s:C,1-min (c/(ln ((q:R)*(|s.im|+3))+2)) (c*(q:R)^(-ε))<= s.re ->
    (LFn χ) s≠0:=by
 obtain⟨c1,p,B⟩:=W80
 obtain⟨c2,P,D⟩:=W206 E
 let c:R:=min c1 c2
 refine⟨c,lt_min p P,fun q _ χ hχ s hs=>?_⟩
 by_cases o:¬ (IQ χ)∨s.im≠0
 · refine B q χ hχ s ?_ o
   have Q:(1:R)<=q:=by exact_mod_cast np q
   have H:0<ln ((q:R)*(|s.im|+3))+2:=by
    have:1<=(q:R)*(|s.im|+3):=by nlinarith[aN s.im]
    linarith[lN this]
   have l:c/(ln ((q:R)*(|s.im|+3))+2) <=
     c1/(ln ((q:R)*(|s.im|+3))+2):=
    dR (ML _ _) H.le
   linarith[ML (c/(ln ((q:R)*(|s.im|+3))+2)) (c*(q:R)^(-ε))]
 · push Not at o
   obtain⟨A,i⟩:=o
   have S:s=(s.re:C):=ce rfl (by simp[i])
   rw[S]
   refine D q χ hχ A s.re ?_
   have l:c*(q:R)^(-ε)<=c2*(q:R)^(-ε):=
    mR (mr _ _) (by positivity)
   linarith[mr (c/(ln ((q:R)*(|s.im|+3))+2))
    (c*(q:R)^(-ε))]
end MeasureTheory.PolynomialSiegelWalfisz
end
end
section
section
open ArithmeticFunction Complex Finset Filter MeasureTheory Metric Real Topology
namespace MeasureTheory.PolynomialSiegelWalfisz
lemma W208{C_r M c0 u K:R}
  (r:0<C_r)(m:0<M)(c:0<c0)(l:c0<=1)
  (U:4<=u)(k:4<=K)
  (L:ln M+2<=2*c0*rt u):
  C_r*(ln (M/(c0/rt u))+1)/(c0/rt u) <=
   (C_r*K/c0^2)*u^2:=by
 have A:0<rt u:=R.sqrt_pos.mpr (by linarith)
 have D:0<c0/rt u:=dP c A
 have H:rt u<=u:=by
  have:rt u<=rt (u^2):=Rs (by nlinarith)
  rwa [sS (by linarith)] at this
 have F:ln (M/(c0/rt u))+1<=K*u/c0:=by
  rw[ld m.ne' D.ne']
  have o:=W160 c l U
  have E:ln M+2<=2*u:=
   L.trans (mM (by linarith:2*c0<=2) H A.le zT)
  have e:2*u<=2*u/c0:=le_div_self (by linarith) c l
  have a:2*u/c0+2*u/c0=4*u/c0:=by ring
  have G:(4:R)*u/c0<=K*u/c0:=
   dR (mR k (by linarith)) c.le
  linarith
 have B:u*rt u<=u^2:=by
  rw[sq];exact mL H (by linarith)
 calc
  C_r*(ln (M/(c0/rt u))+1)/(c0/rt u)
   <=C_r*(K*u/c0)/(c0/rt u):=by gcongr
  _=(C_r*K/c0^2)*(u*rt u):=by field_simp
  _<=(C_r*K/c0^2)*u^2:=mL B (by positivity)
set_option maxHeartbeats 600000 in
lemma ePB(A:R)(hA:0<A):
  ∃CC c:R,0<CC∧0<c ∧ ∀(x:R),3<=x ->
   ∀(q:N) [NZ q],(q:R)<=(ln x)^A ->
   ∀(χ:Dc C q),χ≠1 ->
    ‖Chebyshev.psiT χ x‖<=CC*x*ex (-c*rt (ln x)):=by
 let ε:R:=1/(4*max A 1)
 obtain⟨c_zf,f,hF⟩:=W207 (ε:= ε) (by positivity)
 obtain⟨C_p,P,ho⟩:=W152
 obtain⟨C_r,o,hg⟩:=W81
 let c0:R:=min (c_zf/12) (1/20)
 have p:0<c0:=lt_min (by positivity) (by norm_num)
 have G:c0<=1/20:=mr _ _
 have Q:12*c0<=c_zf:=by have:c0<=c_zf/12:=ML _ _;linarith
 let M_u:R:=(4*A+10)/c0
 let u0:R:=max 8 (max (2*((ln 2/c0)^2+1)) (2*(M_u^4+1)))
 have hK:8<=u0:=LL _ _
 obtain⟨K_abs,hI,k⟩:=W159 (c0/2) 3 (by positivity)
 let M_coef:R:=C_r*(A+10)/c0^2
 let C_big:R:=2*(C_p+20*M_coef)*K_abs
 let C_small:R:=u0*ex (c0/4*rt u0)
 refine⟨max C_big C_small,c0/4,lt_max_of_lt_left (by positivity),by positivity,
  fun x hx q _ hq_le χ hχ=>?_⟩
 have hP:1<ln x:=by
  have:ex 1<x:=by linarith[RE]
  simpa[lE] using Lg (eP 1) this
 by_cases D:ln x<=u0
 · have hh:‖Chebyshev.psiT χ x‖<=x*ln x:=by
    rw[Chebyshev.bv9]
    calc
     ‖∑n∈Io 0 ⌊x⌋₊,(vM n:C)*χ n‖
      <=∑n∈Io 0 ⌊x⌋₊,‖(vM n:C)*χ n‖:=nL _ _
     _<=∑n∈Io 0 ⌊x⌋₊,vM n:=sL fun n _=>by
       rw[nm,nR,rn Av]
       exact MLR Av (χ.norm_le_one n)
     _<=∑_n∈Io 0 ⌊x⌋₊,ln x:=sL fun n hn=>by
       have h0:1<=n:=(moI.mp hn).1
       have hB:(n:R)<=x:=(cL.mpr (moI.mp hn).2).trans
        (fL (by linarith))
       exact av.trans (lL (by positivity) hB)
     _=(⌊x⌋₊:R)*ln x:=by simp
     _<=x*ln x:=mR (fL (by linarith))
       (by linarith)
   have Y:1<=ex (c0/4*rt u0) *
     ex (-(c0/4)*rt (ln x)):=by
    rw[<-eA]
    exact ro (by nlinarith[Rs D])
   calc
    ‖Chebyshev.psiT χ x‖<=x*ln x:=hh
    _<=x*u0:=mL D (by linarith)
    _<=(x*u0)*(ex (c0/4*rt u0) *
       ex (-(c0/4)*rt (ln x))):=
      lMR (by positivity) Y
    _=C_small*x*ex (-(c0/4)*rt (ln x)):=by
      dsimp only[C_small];ring
    _<= max C_big C_small*x*ex (-(c0/4)*rt (ln x)):=by
      gcongr;exact lR _ _
 · push Not at D
   let NN:N:= ⌊x⌋₊
   have L:3<=NN:=lF (by norm_num;linarith)
   let y:R:=(NN:R)+1/2
   have hD:(3:R)<=y:=by
    have:(3:R)<=NN:=by exact_mod_cast L
    dsimp only[y];linarith
   have O:0<y:=by linarith
   have hQ:y<=2*x:=by
    have:(NN:R)<=x:=fL (by linarith)
    dsimp only[y];linarith
   have hd:x<=2*y:=by
    have:x<(NN:R)+1:=lO x
    dsimp only[y];linarith
   let u:R:=ln y
   have l:ln x<=2*u:=by
    have E:ln x<=ln (2*y):=lL (by linarith) hd
    rw[lM TZ O.ne'] at E
    have B:ln 2<=u:=lL ZT (by linarith)
    linarith
   have U:4<=u:=by linarith
   have hM:2<=rt u:=by
    rw[show(2:R)=rt 4 by
     rw[show(4:R)=2^2 by norm_num,sS zT]]
    exact Rs U
   have hb:0<rt u:=by linarith
   have ha:rt (ln x)/2<=rt u:=by
    have B:rt (ln x/4)<=rt u:=Rs (by linarith)
    rw[R.sqrt_div (by linarith),show rt 4=2 by
     rw[show(4:R)=2^2 by norm_num,sS zT]] at B
    exact B
   let r:R:=c0/rt u
   let T:R:=ex (c0*rt u)
   let c:R:=1+1/u
   have hk:0<r:=by positivity
   have hr:r<=1/20:=(dS p.le (by linarith)).trans G
   have ht:2<=T:=by
    have hs:(ln 2/c0)^2<=u:=by
     have:2*((ln 2/c0)^2+1)<=u0:=(LL _ _).trans (lR _ _)
     linarith
    have hC:ln 2/c0<=rt u:=by
     rw[<-sS (DN (lN oT) p.le)]
     exact Rs hs
    have he:ln 2<=c0*rt u:=by
     rwa [di p,mc] at hC
    calc
     (2:R)=ex (ln 2):=(eL ZT).symm
     _<=ex (c0*rt u):=R.exp_le_exp.mpr he
   have J:(q:R)<=(2*u)^A:=
    hq_le.trans (rL (by linarith) l hA.le)
   have M:(0:R)<q:=cP.mpr (np q)
   have g:ln ((q:R)*(T+4))+2<=2*c0*rt u:=by
    have hT:ln ((q:R)*(T+4)) <=
      A*ln (2*u)+c0*rt u+ln 3:=by
     calc
      ln ((q:R)*(T+4))<=ln ((2*u)^A*(3*T)):=
       lL (by positivity)
        (mM J (by linarith) (by positivity) (by positivity))
      _=ln ((2*u)^A)+ln (3*T):=
        lM (by positivity) (by positivity)
      _=A*ln (2*u)+(ln 3+ln T):=by
        rw[lw (by positivity),
         lM (by norm_num:(3:R)≠0) (by positivity)]
      _=A*ln (2*u)+c0*rt u+ln 3:=by
        dsimp only[T];rw[lE];ring
    have hO:ln (2*u)<=4*u^(1/4:R):=by
     rw[lM TZ (by linarith)]
     have hi:=ra ((1/4:R)*ln u)
     rw[mc,<-rr (by linarith)] at hi
     linarith[RL]
    have hU:ln 3<=2:=by
     have h3:(3:R)<=ex 2:=by linarith[ra (2:R)]
     simpa[lE] using lL (by norm_num) h3
    have hL:M_u<=u^(1/4:R):=by
     have hX:M_u^4<=u:=by
      have:2*(M_u^4+1)<=u0:=(lR _ _).trans (lR _ _)
      linarith
     have h4:(u^(1/4:R))^4=u:=by
      rw[<-rnP,<-rM (by linarith)];norm_num
     exact lPL (n:=4) (by norm_num) (by positivity) (by linarith)
    have v:u^(1/4:R)*u^(1/4:R)=rt u:=by
     rw[<-rA (by linarith),show(1/4:R)+1/4=1/2 by norm_num,
      rs]
    have hR:(1:R)<=u^(1/4:R):=Ro (by linarith) (by norm_num)
    have hV:A*ln (2*u)+ln 3+2<=c0*rt u:=by
     calc
      A*ln (2*u)+ln 3+2
       <=(4*A+10)*u^(1/4:R):=by nlinarith
      _=c0*M_u*u^(1/4:R):=by dsimp only[M_u];field_simp
      _<=c0*u^(1/4:R)*u^(1/4:R):=by gcongr
      _=c0*rt u:=by rw[ma,v]
    linarith
   have K:∀w:C,1-3*r<=w.re->|w.im|<=T+1->(LFn χ) w≠0:=by
    intro w hw_re hw_im
    refine hF q χ hχ w ?_
    have E:3*r<=c_zf/(ln ((q:R)*(|w.im|+3))+2):=by
     have i:ln ((q:R)*(|w.im|+3))+2<=2*c0*rt u:=by
      have:ln ((q:R)*(|w.im|+3))<=ln ((q:R)*(T+4)):=
       lL (by positivity) (mL (by linarith) M.le)
      linarith
     have j:0<ln ((q:R)*(|w.im|+3))+2:=by
      have hY:(1:R)<=q:=by exact_mod_cast np q
      linarith[lN (by nlinarith[aN w.im]:1<=(q:R)*(|w.im|+3))]
     have hw:3*r<=c_zf/(2*c0*rt u):=by
      dsimp only[r];rw[mul_div_assoc',df hb (by positivity)]
      have hJ:c0<=1:=by linarith
      nlinarith[Q]
     exact hw.trans (dL f.le j i)
    have B:3*r<=c_zf*(q:R)^(-ε):=by
     have hZ:A*ε<=1/4:=by
      dsimp only[ε];rw[mv,di (by positivity)]
      linarith[LL A 1]
     have m:(2*u)^(-(1/4:R))<=(q:R)^(-ε):=by
      calc
       (2*u)^(-(1/4:R))<=(2*u)^(-(A*ε)):=
        reL (by linarith) (by linarith)
       _=((2*u)^A)^(-ε):=by rw[<-rM (by linarith)];congr 1;ring
       _<=(q:R)^(-ε):=
         Rrp M J (neg_nonpos.mpr (by positivity))
     have W:(1/2:R)*u^(-(1/4:R))<=(2*u)^(-(1/4:R)):=by
      rw[mw zT (by linarith)]
      refine mR ?_ (by positivity)
      rw[RN zT,show(1/2:R)=(2:R)⁻¹ by norm_num]
      exact iA (by positivity)
       ((reL oT (by norm_num:(1/4:R)<=1)).trans_eq
        (rO 2))
     have hc:u^(-(1/2:R))<=u^(-(1/4:R)):=
      reL (by linarith) (by norm_num)
     have hf:r=c0*u^(-(1/2:R)):=by
      dsimp only[r];rw[rs,RN (by linarith),dI]
     rw[hf,<-ma]
     calc
      3*c0*u^(-(1/2:R))<=(c_zf/2)*u^(-(1/4:R)):=
       mM (by linarith) hc (by positivity) (by positivity)
      _=c_zf*((1/2:R)*u^(-(1/4:R))):=by ring
      _<=c_zf*(q:R)^(-ε):=
       mL (W.trans m) f.le
    have hW:=le_min E B
    linarith
   have b:∀z:C,1-r<=z.re->z.re<=c->|z.im|<=T->r<= ‖z-1‖ ->
     ‖-lD (LFn χ) z‖<=M_coef*u^2:=by
    intro z hz_lo hz_hi hl _
    have hv:c<=2:=by
     have:1/u<=1:=(dO (by linarith)).mpr (by linarith)
     dsimp only[c];linarith
    rw[NG]
    refine(hg q χ hχ r T hk hr (by linarith) K z hz_lo (hz_hi.trans hv)
     hl).trans ?_
    exact W208 o (by positivity) p (by linarith) U
     (by linarith) g
   have S:DO C (fun s=>(-lD (LFn χ) s)*((y:C)^s/s))
     (uI (1-r) c ×ℂ uI (-T) T):=by
    intro z hz
    have hu:1-r<=c:=by
     have:0<1/u:=dP zO (by linarith)
     dsimp only[c];linarith
    have e:1-r<=z.re∧z.re<=c:=by simpa[SU hu] using hz.1
    have hy:-T<=z.im∧z.im<=T:=by
     simpa[SU (by linarith:-T<=T)] using hz.2
    have hq:(LFn χ) z≠0:=
     K z (by linarith) ((al.mpr hy).trans (by linarith))
    have hE:z≠0:=nP (by linarith)
    have d:DA C (fun w=>-lD (LFn χ) w) z:=by
     change DA C (fun w=>-(dd (LFn χ) w/(LFn χ) w)) z
     have V:=((Dd hχ).analyticAt z).deriv
     exact(V.differentiableAt.div
      (Dd hχ z) hq).neg
    have X:DA C (fun w=>(y:C)^w/w) z:=
     (DI.const_cpow (Oi (C.ofReal_ne_zero.mpr O.ne'))).div
      DI hE
    exact(d.mul X).differentiableWithinAt
   have hp:∀n:N,‖((fun n:N=>(χ n:C))*(fun n:N=>(vM n:C))) n‖<=vM n:=fun n=>by
    simp only[Pm,nm]
    rw[show ‖((fun n:N=>(vM n:C)):N->C) n‖=vM n by
     simp[nR,rn Av]]
    exact mLL Av (by
     rcases eN n 0 with rfl | hn0
     · simpa using χ.norm_le_one 0
     · simpa using χ.norm_le_one n)
   have H:=W162 P ho L (rfl:y=_) (rfl:u=_)
    (rfl:r=_) (rfl:T=_) (rfl:c=_) p G (by positivity) U ht hp
    (F:=fun s=>-lD (LFn χ) s) (RR:=0)
    (fun t=>by
     have e:1<((c:C)+t*I).re:=by
      simp only[aR,cr,cmu,C.I_re,mul_zero,
       ri,C.I_im,mO,su,AZ]
      dsimp only[c];linarith[dP zO (by linarith:0<u)]
     rw[χ.lDL e,nn])
    S (fun s _ _=>by simp only[zero_mul,SZ]) b
   have hm:∑n∈Ik 1 NN,((fun n:N=>(χ n:C))*(fun n:N=>(vM n:C))) n=Chebyshev.psiT χ x:=by
    rw[Chebyshev.bv9,show Ik 1 NN=Io 0 NN by ext n;simp[mcI,moI];omega]
    exact sC rfl fun n _=>by simp[Pm,mc]
   rw[hm,SZ] at H
   have hS:u^3*ex (-(c0/2)*rt u)<=K_abs:=by
    simpa[u,rnP] using k y hD
   have a:ex (-c0*rt u) =
     ex (-(c0/2)*rt u)*ex (-(c0/2)*rt u):=by
    rw[<-eA];congr 1;ring
   have hN:ex (-(c0/2)*rt u) <=
     ex (-(c0/4)*rt (ln x)):=
    R.exp_le_exp.mpr (by nlinarith[ha])
   have hj:‖Chebyshev.psiT χ x‖ <=
     (C_p+20*M_coef)*y*(u^3*ex (-(c0/2)*rt u)) *
      ex (-(c0/2)*rt u):=by
    rw[a] at H
    exact H.trans_eq (by ring)
   calc
    ‖Chebyshev.psiT χ x‖
     <=(C_p+20*M_coef)*y*(u^3*ex (-(c0/2)*rt u)) *
        ex (-(c0/2)*rt u):=hj
    _<=(C_p+20*M_coef)*(2*x)*K_abs *
       ex (-(c0/4)*rt (ln x)):=by gcongr
    _=C_big*x*ex (-(c0/4)*rt (ln x)):=by
      dsimp only[C_big];ring
    _<= max C_big C_small*x*ex (-(c0/4)*rt (ln x)):=by
      gcongr;exact LL _ _
end MeasureTheory.PolynomialSiegelWalfisz
end
end
section
open Finset DirichletCharacter ArithmeticFunction
namespace Chebyshev
lemma W209{c:R}(hc:0<c)(RR:R):
  ∃K:R,0<K ∧ ∀x:R,3<=x ->
   (ln x)^RR*ex (-c*rt (ln x))<=K:=by
 let k:N:= ⌈2*max RR 0⌉₊
 have g:2*RR<=(k:R):=
  (mL (LL RR 0) zT).trans (lC _)
 refine⟨(k.factorial:R)/c^k,by positivity,fun x hx=>?_⟩
 have B:1<=ln x:=
  (Rle (by linarith)).mpr (R.exp_one_lt_three.le.trans hx)
 have H:(ln x)^RR<=(rt (ln x))^k:=by
  rw[show(ln x)^RR=(rt (ln x))^(2*RR) by
   rw[rs,<-rM (by linarith)];ring_nf,<-rnP]
  exact reL (R.one_le_sqrt.mpr B) g
 have e:=rp (c*rt (ln x)) (by positivity) k
 rw[MP] at e
 have A:(rt (ln x))^k <=
   ((k.factorial:R)/c^k)*ex (c*rt (ln x)):=by
  rw[dD,lI (pP hc k),mc]
  exact((di (cP.mpr (fP k))).mp e).trans_eq (mc _ _)
 exact(mR (H.trans A) (R.exp_nonneg _)).trans_eq
  (by rw[ma,<-eA];simp)
lemma W210{A B0 C_sw c_sw K_sw x:R}
  (hx:3<=x)(w:0<C_sw)
  (S:∀(d:N) [NZ d],(d:R)<=(ln x)^B0 ->
   ∀(χ:Dc C d),χ≠1 ->
    ‖psiT χ x‖<=C_sw*x*ex (-c_sw*rt (ln x)))
  (K:(ln x)^(A+B0+1)*ex (-c_sw*rt (ln x))<=K_sw)
  {P0:N}(P:(P0:R)<=(ln x)^B0):
  8*ln x *
   (∑d∈Ik 2 P0,((φ d):R)⁻¹ *
    ∑χ∈(Fu:Fs (Dc C d)).filter Pr,‖psiT χ x‖) <=
   (8*C_sw*K_sw)*x/(ln x)^A:=by
 have O:0<x:=by linarith
 have H:0<ln x:=lp (by linarith)
 have E:∀d∈Ik 2 P0,
   ((φ d):R)⁻¹ *
    (∑χ∈(Fu:Fs (Dc C d)).filter Pr,‖psiT χ x‖) <=
    C_sw*x*ex (-c_sw*rt (ln x)):=fun d hd=>by
  rcases mcI.mp hd with ⟨Q,p⟩
  have:NZ d:= ⟨by omega⟩
  have G:(d:R)<=(ln x)^B0:=(cL.mpr p).trans P
  have i:∀χ∈(Fu:Fs (Dc C d)).filter Pr,
    ‖psiT χ x‖<=C_sw*x*ex (-c_sw*rt (ln x)):=fun χ hχ=>by
   have J:(Pr χ):=(mF.mp hχ).2
   have e:χ≠1:=fun B=>by
    have L:=Dc.eq_one_iff_conductor_eq_one.mp B
    rw[(Di χ).mp J] at L;omega
   exact S d G χ e
  have M:(((Fu:Fs (Dc C d)).filter Pr).card:R) <=
    (φ d):=by
   have B:=cl (Fu:Fs (Dc C d)) Pr
   rw[cU,<-nca,
    dc C d] at B
   exact_mod_cast B
  have D:(0:R)<(φ d):=cP.mpr (TP.mpr (by omega))
  have s:=fn _ _ _ i
  rw[nM] at s
  exact(mL
   (s.trans (mR M (by positivity)))
   (inv_nonneg.mpr D.le)).trans_eq (IL D.ne' _)
 have c:((Ik 2 P0).card:R)<=(ln x)^B0:=
  (cL.mpr (by simp only[cI];omega:(Ik 2 P0).card<=P0)).trans P
 have n:=fn _ _ _ E
 rw[nM] at n
 have I:=n.trans (mR c (by positivity))
 have F:(ln x)^(A+B0+1) =
   ln x*(ln x)^B0*(ln x)^A:=by
  rw[show A+B0+1=(1+B0)+A by ring,rA H,rA H,
   rO]
 rw[lI (Rr H A)]
 calc 8*ln x*(∑d∈Ik 2 P0,((φ d):R)⁻¹ *
         ∑χ∈(Fu:Fs (Dc C d)).filter Pr,‖psiT χ x‖) *
         (ln x)^A
    <=8*ln x *
         ((ln x)^B0*(C_sw*x*ex (-c_sw*rt (ln x)))) *
         (ln x)^A:=
       mR (mL I (by positivity))
         (by positivity)
   _=8*C_sw*x *
         ((ln x)^(A+B0+1)*ex (-c_sw*rt (ln x))):=by
       rw[F];ring
   _<=8*C_sw*K_sw*x:=
       (mL K (by positivity)).trans_eq (by ring)
lemma W211(A:R)(a:0<A):Small A:=by
 let B:R:=A+9
 have b:0<B:=by positivity
 obtain⟨CC,c,D,hc,S⟩:=
  MeasureTheory.PolynomialSiegelWalfisz.ePB B b
 obtain⟨K,k,hb⟩:=W209 hc (A+B+1)
 exact⟨8*CC*K,by positivity,fun x hx P hP =>
  W210 hx D (fun d _=>S x hx d) (hb x hx) hP⟩
lemma full_theta(A:R)(a:0<A):
  ∃B:R,0<B ∧ ∃CC:R,0<CC ∧ ∀x:R,3<=x ->
   ∀Q:N,(Q:R)<=rt x/(ln x)^B ->
    (∑q∈Ik 1 Q,Chebyshev.thErr x q)<=CC*x/(ln x)^A:=
 B176 A a (W211 A a)
end Chebyshev
end
end
section
open Finset
namespace A305058
lemma sum_via_map{α β:Type*} [DE β]{A:Fs α}{B:Fs β}
  (f:α->β)(u:α->R)(v:β->R)
  (hm:∀x∈A,f x∈B)(i:SI f A)
  (hn:∀y∈B,0<=v y)(l:∀x∈A,u x<=v (f x)):
  ∑x∈A,u x<=∑y∈B,v y:=by
 refine(sL l).trans ?_
 rw[<-se i]
 exact FS (image_subset_iff.mpr hm) fun y hy _=>hn y hy
namespace Sift
open Real
def Pset(P:Fs N):Prop:=∀p∈P,N.Prime p
lemma Pset.sub{P Q:Fs N}(hp:Pset P)(h:Q ⊆ P):Pset Q:=
 fun p hq=>hp p (h hq)
lemma Pset.pos{P:Fs N}(hp:Pset P):0 < ∏p∈P,p:=
 pp fun p h=>(hp p h).pos
lemma log_multiple_sum(NN:N)(P:Fs N)(hp:Pset P):
  ∑p∈P,(NN/p:N)*log p<=NN*log NN:=by
 calc
  _ = ∑p∈P,∑i∈rg NN,if p∣i+1 then log p else 0:=by
   apply sC rfl
   intro p _
   rw[<-sF,SC,Nca,nM]
  _<=∑_∈rg NN,log NN:=by
   rw[sc]
   apply sL
   intro i hi
   have I:i+1<=NN:=MR.mp hi
   rw[<-sF]
   let S:=P.filter fun p=>p∣i+1
   have s:S ⊆ (i+1).primeFactors:=by
    intro p h
    obtain⟨A,B⟩:=mF.mp h
    exact mf.mpr ⟨hp p A,B,by omega⟩
   have d:∏p∈S,p∣i+1:=
    (Fp _ _ _ s).trans (PD _)
   have hs:=hp.sub (fS (fun p=>p∣i+1) P)
   have h:=lL (cP.mpr hs.pos)
    (cL.mpr ((LD (by omega) d).trans I))
   rw[CP,Lo
    (fun p h=>N.cast_ne_zero.mpr (hs p h).ne_zero)] at h
   exact h
  _=_:=by simp
lemma log_prime_sum{NN:N}(hn:0<NN)(P:Fs N)(hp:Pset P)
  (hb:∀p∈P,p<=NN):∑p∈P,log p/p<=2*log NN:=by
 apply LML _ (cP.mpr hn:(0:R)<NN)
 rw[mS]
 calc
  _<=∑p∈P,2*((NN/p:N)*log p):=by
   apply sL
   intro p h
   have o:(0:R)<p:=cP.mpr (hp p h).pos
   have d:0<NN/p:=DP (hb p h) (hp p h).pos
   have m:p<=NN/p*p:=Le _ d
   have l:NN<=2*(NN/p)*p:=by
    rw[ma,two_mul]
    have:=N.lt_div_mul_add (a:=NN) (hp p h).pos
    omega
   have hr:(NN:R)<=2*(NN/p:N)*(p:R):=by exact_mod_cast l
   rw[<-Mu,di o]
   exact(mR hr (Rl _)).trans_eq (by ring)
  _<=2*(NN*log NN):=by rw[<-mS];gcongr;exact log_multiple_sum _ _ hp
  _=_:=by ring
def mass (P:Fs N):R:=∏p∈P,1/((p:R)-1)
def euler (P:Fs N):R:=∏p∈P,(1-(p:R)⁻¹)⁻¹
lemma euler_expand{P:Fs N}(hp:Pset P):
  euler P = ∑S∈P.powerset,mass S:=by
 unfold euler mass
 rw[<-prod_one_add]
 apply pC rfl
 intro p h
 have B:(1:R)<p:=by exact_mod_cast(hp p h).one_lt
 have A:(0:R)<p:=by linarith
 have hn:(p:R)-1≠0:=by linarith
 have e:1-(p:R)⁻¹=((p:R)-1)/p:=by field_simp
 rw[e,ID]
 field_simp;ring
lemma log_mass{P:Fs N}(hp:Pset P):
  ∑S∈P.powerset,mass S*log ↑(∏p∈S,p) =
    euler P * ∑p∈P,log p/p:=by
 induction P using iO with
 | empty => simp[euler]
 | @insert p P ha ih =>
  have A:=hp.sub (Fsu p P)
  have r:=hp p (fm ..)
  have D:(1:R)<p:=by exact_mod_cast r.one_lt
  have B:(0:R)<p:=by linarith
  have n:(∑S∈P.powerset,mass (insert p S)*log ↑(∏q∈insert p S,q)) =
    (1/((p:R)-1))*(log p*euler P+euler P * ∑q∈P,log q/q):=by
   rw[<-ih A,euler_expand A,mS,<-fs,mS]
   apply sC rfl
   intro S hs
   have s:p∉S:=fun h=>ha ((mem_powerset.mp hs) h)
   rw[mass,pI s,pI s,cM,lM B.ne'
    (N.cast_ne_zero.mpr (A.sub (mem_powerset.mp hs)).pos.ne')]
   unfold mass
   ring
  rw[sum_powerset_insert ha,ih A,n,St ha]
  have e:euler (insert p P)=(1-(p:R)⁻¹)⁻¹*euler P:=pI ha
  have hn:(p:R)-1≠0:=by linarith
  have hs:1-(p:R)⁻¹=((p:R)-1)/p:=by field_simp
  rw[e,hs,ID]
  field_simp
  ring
lemma mass_totient{P:Fs N}(hp:Pset P):
  mass P=1/((∏p∈P,p).totient:R):=by
 have h:=Nt (∏p∈P,p)
 rw[PP hp,mc (∏p∈P,p)] at h
 have e:=N.mul_right_cancel hp.pos h
 rw[e,CP,mass,pd,prod_const_one]
 congr 1
 exact pC rfl fun p h=>by rw[cS (hp p h).one_lt.le,cO]
lemma mass_nonneg{P:Fs N}(hp:Pset P):0<= mass P:=by
 refine PN fun p h=>DN zo (sn.mpr ?_)
 exact_mod_cast(hp p h).one_lt.le
lemma euler_le{NN:N}(hn:2<=NN){P:Fs N}(hp:Pset P)
  (hb:∀p∈P,p<=NN):euler P<=8*(1+4*log NN):=by
 have L:0<log NN:=lp (by exact_mod_cast hn)
 have epos:0<=euler P:=by
  rw[euler_expand hp]
  exact sN fun s h=>mass_nonneg (hp.sub (mem_powerset.mp h))
 have small:(∑S∈P.powerset,if (∏p∈S,p)<=NN^4 then mass S else 0) <=
   4*(1+4*log NN):=by
  rw[<-sF]
  refine lT ?_ ((N.B155
   (show 1<=NN^4 from N.one_le_pow 4 _ (by omega))).trans_eq (by
   rw[cp,lP];norm_num))
  rw[N.B145]
  refine sum_via_map (fun S:Fs N=>∏p∈S,p) _ _ ?_ ?_ (fun _ _=>by positivity) ?_
  · intro S h
    obtain⟨hs,l⟩:=mF.mp h
    exact mcI.mpr ⟨(hp.sub (mem_powerset.mp hs)).pos,l⟩
  · intro S hs T ht he
    have a:=hp.sub (mem_powerset.mp (mF.mp hs).1)
    have b:=hp.sub (mem_powerset.mp (mF.mp ht).1)
    exact(PP a).symm.trans
     ((cG pF he).trans (PP b))
  · intro S hs
    exact(mass_totient (hp.sub (mem_powerset.mp (mF.mp hs).1))).le
 have H:4*log NN*euler P <=
   4*log NN*(4*(1+4*log NN))+euler P*(2*log NN):=by
  refine lT ?_ (aL (mL small (by positivity))
   (mL (log_prime_sum (by omega) P hp hb) epos))
  rw[<-log_mass hp,euler_expand hp,mS,mS,<-fs]
  apply sL
  intro S h
  have hs:=hp.sub (mem_powerset.mp h)
  have hm:=mass_nonneg hs
  split
  · exact le_add_of_nonneg_right (mN hm (Rl _))
  · rename_i he
    have l:4*log NN<=log ↑(∏p∈S,p):=by
     have a:=lL (cP.mpr (by positivity:0<NN^4))
      (cL.mpr (le_of_not_ge he))
     rw[cp,lP] at a
     norm_num at a
     simpa using a
    rw[mul_zero,zA,mc]
    exact mL l hm
 apply LML _ L
 nlinarith
end Sift
end A305058
end
namespace A305058.Sift
open _root_ renaming dvd_of_mul_left_dvd->DMD,dvd_of_mul_right_dvd->dMD,eq_neg_iff_add_eq_zero->ez,
 exists_dvd_and_dvd_of_dvd_mul->eM,mul_div_mul_left->mDL,mul_ne_zero_iff->mNI,
 one_le_mul_of_one_le_of_one_le->oL,sub_le_iff_le_add->sA,sub_le_self->sLS,zpow_le_zpow_right₀->zR,
 zpow_natCast->zC,zpow_neg->zN
open Nat renaming add_le_add->na,cast_sum->cs,chineseRemainder->nc,coprime_mul_left_add_left->Nco,
 div_lt_iff_lt_mul->DM,div_mul_le_self->DS,eq_of_mul_eq_mul_left->EL,exists_prime_and_dvd->eD,
 gcd_eq_left->gL,lt_succ_self->lSS,mem_primesBelow->mB,primesBelow->pB,
 squarefree_iff_prime_squarefree->SQ,totient_gcd_mul_totient_mul->NT
open Real renaming log_le_log_iff->li
open Finset renaming card_biUnion_le->fl,card_biUnion_le_card_mul->CM,card_image_le->CE,
 card_image_of_injective->cII,card_le_card_of_injOn->FO,card_product->ca,
 card_sdiff_add_card_eq_card->CD,card_union_le->FL,dvd_prod_of_mem->Fd,mem_sdiff->Me,
 prod_le_pow_card->pr,sdiff_subset->sd,squarefree_prod_of_pairwise_isCoprime->FC,subset_univ->FU
open ZMod renaming chineseRemainder->zc
open Filter renaming eventually_all_finset->eF,tendsto_atTop_mono->Ft
open Function renaming update->uu
open Fintype renaming card_fin->cF,card_fun->CF,sum_prod_type'->sPT
open Nat.Coprime renaming mul_right->Cmu
open Int renaming natAbs_natCast->Ina
open List renaming length_ofFn->Lle,ofFn->Fn,prod_ofFn->PF
open Equiv renaming prodCongr->ep,prodProdProdComm->Ep
section
open Finset Real
def smooth(P:Fs N)(NN:N):Fs N:=
 (Ik 1 NN).filter fun n=>(pF n) ⊆ P
lemma smooth_bound(NN:N){P:Fs N}(hp:Pset P):
  ∑n∈smooth P NN,(n:R)⁻¹<=euler P:=by
 induction P using iO with
 | empty =>
  have hs:smooth ∅ NN ⊆ {1}:=by
   intro n h
   obtain⟨hn,h⟩:=mF.mp h
   have ha:=N.primeFactors_eq_empty.mp (subset_empty.mp h)
   exact mem_singleton.mpr (ha.resolve_left (nG (mcI.mp hn).1))
  exact(FS hs (fun _ _ _=>by positivity)).trans_eq
   (by simp[euler])
 | @insert p P h ih =>
  have B:=hp p (fm ..)
  have D:(1:R)<p:=by exact_mod_cast B.one_lt
  have o:0<1-(p:R)⁻¹:=sub_pos.mpr (inv_lt_one_of_one_lt₀ D)
  let S:=smooth (insert p P) NN
  let f:=fun n:N=>(n:R)⁻¹
  have L:(∑n∈S with p∣n,f n)<=(p:R)⁻¹ * ∑n∈S,f n:=by
   rw[mS]
   refine sum_via_map (fun n=>n/p) f _ ?_ ?_ (fun _ _=>by positivity) ?_
   · intro n hn
     obtain⟨ha,hd⟩:=mF.mp hn
     obtain⟨hb,hs⟩:=mF.mp ha
     obtain⟨A,E⟩:=mcI.mp hb
     refine mF.mpr ⟨mcI.mpr ⟨DP
      (LD A hd) B.pos,(nd n p).trans E⟩,?_⟩
     exact(N.primeFactors_mono (N.div_dvd_of_dvd hd) (nG A)).trans hs
   · intro i hi j hj e
     exact(Dl (mF.mp hi).2).symm.trans
      ((cG (· * p) e).trans (Dl (mF.mp hj).2))
   · intro n hn
     have e:=Nm (mF.mp hn).2
     change(n:R)⁻¹<=(p:R)⁻¹*((n/p:N):R)⁻¹
     rw[<-Mv,<-cM,e]
  have l:(∑n∈S with ¬p∣n,f n)<=euler P:=by
   refine lT ?_ (ih (hp.sub (Fsu _ _)))
   apply FS _ (fun _ _ _=>by positivity)
   intro n hn
   obtain⟨ha,hd⟩:=mF.mp hn
   obtain⟨hb,hs⟩:=mF.mp ha
   refine mF.mpr ⟨hb,?_⟩
   intro r hr
   rcases MI.mp (hs hr) with h | h
   · exact(hd (h ▸ dM hr)).elim
   · exact h
  have ht:∑n∈S,f n<=(p:R)⁻¹*(∑n∈S,f n)+euler P:=
   (sum_filter_add_sum_filter_not S (fun n=>p∣n) f).symm.le.trans (aL L l)
  have e:euler (insert p P)=(1-(p:R)⁻¹)⁻¹*euler P:=pI h
  rw[e,le_inv_mul_iff₀ o]
  change(1-(p:R)⁻¹)*(∑n∈S,f n)<=euler P
  linarith
def below (x:R):=pB ⌈x⌉₊
lemma mem_below{x:R}{p:N}:p∈below x↔(p:R)<x∧N.Prime p:=by
 simp[below,mB,N.lt_ceil]
lemma prime_below(x:R):Pset (below x):=
 fun _ h=>(mem_below.mp h).2
lemma euler_lower{x:R}(hx:2<=x):log x<=euler (below x):=by
 let NN:= ⌈x⌉₊ - 1
 have c:1<= ⌈x⌉₊:=N.ceil_pos.mpr (by linarith)
 have l:x<=((NN+1:N):R):=by
  rw[show NN+1 = ⌈x⌉₊ from Ns c]
  exact lC x
 have hs:Ik 1 NN ⊆ smooth (below x) NN:=by
  intro n hn
  refine mF.mpr ⟨hn,?_⟩
  intro p hp
  have P:=LD (mcI.mp hn).1 (dM hp)
  have A:=(mcI.mp hn).2
  exact mB.mpr ⟨by unfold NN at A;omega,pM hp⟩
 refine(lL (by linarith) l).trans ((log_add_one_le_harmonic NN).trans ?_)
 simp only[Ha,rc,ci,Rc]
 exact(FS hs (fun _ _ _=>by positivity)).trans
  (smooth_bound _ (prime_below x))
lemma euler_upper{x:R}(hx:2<=x):euler (below x)<=80*log x:=by
 have A:2<= ⌈x⌉₊:=by exact_mod_cast(hx.trans (lC x))
 have L:(1/2:R)<=log x:=
  (show(1/2:R)<=log 2 by linarith[l9]).trans
   (lL (by norm_num) hx)
 have e:log ↑⌈x⌉₊<=2*log x:=by
  have l:(⌈x⌉₊:R)<=x^2:=by
   nlinarith[nce (by linarith:0<=x)]
  calc
   _<=log (x^2):=lL (by positivity) l
   _=_:=by rw[lP];norm_num
 refine(euler_le A (prime_below x) (fun _ h=>(mB.mp h).1.le)).trans ?_
 linarith
end
section
open Real Finset
lemma invsq_sum(P:Fs N)(hp:Pset P):
  ∑p∈P,((p:R)⁻¹)^2<=1:=by
 let f (n:N):=((n:R)-1)⁻¹-(n:R)⁻¹
 have point {p:N} (h:2<=p):((p:R)⁻¹)^2<=f p:=by
  have A:(1:R)<p:=by exact_mod_cast h
  have B:0<(p:R)-1:=by linarith
  have D:0<(p:R):=by linarith
  dsimp[f]
  field_simp
  linarith
 have total (n:N):∑p∈Ik 2 (n+1),f p=1-((n:R)+1)⁻¹:=by
  induction n with
  | zero => simp
  | succ n ih =>
   rw[sT (by omega),ih]
   simp only[cA,cO,f,At]
   ring
 let NN:=P.sup id
 have hs:P ⊆ Ik 2 (NN+1):=fun p h =>
  mcI.mpr ⟨(hp p h).two_le,lT (le_sup (f:=id) h) (LR NN 1)⟩
 exact(sL (fun p h=>point (hp p h).two_le)).trans <|
  (FS hs
   (fun p h _=>(sQ _).trans (point (mcI.mp h).1))).trans <|
    (total NN).le.trans (sLS _ (by positivity))
lemma log_bounds{x:R}(_h0:0<=x)(A:x<=1/2):
  x<=log (1-x)⁻¹∧log (1-x)⁻¹<=x+2*x^2:=by
 have h:0<1-x:=by linarith
 constructor
 · rw[lv]
   linarith[rl h]
 · refine(rl (inv_pos.mpr h)).trans ?_
   rw[sA,inv_le_iff_one_le_mul₀ h]
   nlinarith[mN (sQ x) (show 0<=1-2*x by linarith)]
lemma prime_inv{p:N}(hp:p.Prime):((p:R)⁻¹)<=1/2:=by
 rw[oD]
 exact iA (by norm_num) (by exact_mod_cast hp.two_le)
lemma euler_pos{P:Fs N}(hp:Pset P):0<euler P:=by
 apply pp
 intro p h
 exact inv_pos.mpr (by linarith[prime_inv (hp p h)])
lemma euler_mono{P Q:Fs N}(h:P ⊆ Q)(hq:Pset Q):euler P<=euler Q:=by
 apply prod_le_prod_of_subset_of_one_le h
 · intro p hp
   exact(inv_pos.mpr (by linarith[prime_inv (hq p (h hp))])).le
 · intro p hp _
   rw[one_le_inv₀ (by linarith[prime_inv (hq p hp)]:(0:R)<1-(p:R)⁻¹)]
   exact sLS _ (by positivity)
lemma euler_interval{P:Fs N}(hp:Pset P){w z:R}
  (hw:2<=w)(W:w<=z)(hb:∀p∈P,w<=(p:R)∧(p:R)<z):
  euler P<=80*(log z/log w):=by
 have hs:P ∪ below w ⊆ below z:=by
  intro p h
  rcases MU.mp h with h|h
  · exact mem_below.mpr ⟨(hb p h).2,hp p h⟩
  · exact mem_below.mpr ⟨(mem_below.mp h).1.trans_le W,(mem_below.mp h).2⟩
 have hd:Dt P (below w):=
  disjoint_left.mpr fun p h h'=>((hb p h).1).not_gt (mem_below.mp h').1
 rw[<-Mu,lI (lp (by linarith))]
 refine(mL (euler_lower hw) (euler_pos hp).le).trans ?_
 have e:euler (P ∪ below w)=euler P*euler (below w):=pU hd
 rw[<-e]
 exact(euler_mono hs (prime_below z)).trans (euler_upper (hw.trans W))
structure Model(P:Fs N)(g:N->R)(k:N)(CC:R):Prop where
 prime:Pset P
 pos:0<k
 coeff:0<=CC
 low:∀p∈P,0<=g p
 high:∀p∈P,g p<=1/2
 linear:∀p∈P,g p<=2*k*(p:R)⁻¹
 close:∀p∈P,|g p-k*(p:R)⁻¹|<=CC*((p:R)⁻¹)^2
def fac (g:N->R)(P:Fs N):=∏p∈P,(1-g p)⁻¹
def distortion (k:N)(CC:R):=8*(k:R)^2+2*k+CC
namespace Model
variable {P:Fs N}{g:N->R}{k:N}{CC:R}(h:Model P g k CC)
include h
lemma sub{Q:Fs N}(hs:Q ⊆ P):Model Q g k CC:=
 ⟨h.prime.sub hs,h.pos,h.coeff,fun p hp=>h.low p (hs hp),fun p hp=>h.high p (hs hp),
  fun p hp=>h.linear p (hs hp),fun p hp=>h.close p (hs hp)⟩
lemma fac_pos:0<fac g P:=
 pp fun p hp=>inv_pos.mpr (by linarith[h.high p hp])
lemma logs:|log (fac g P)-k*log (euler P)|<=distortion k CC:=by
 have hn:=h.coeff
 have hk:0<=(k:R):=by positivity
 rw[fac,euler,Lo (fun p hp =>
  (inv_pos.mpr (show 0<1-g p by linarith[h.high p hp])).ne'),
  Lo (s:=P) (f:=fun p:N=>(1-(p:R)⁻¹)⁻¹) (fun p hp =>
  (inv_pos.mpr (show 0<1-(p:R)⁻¹ by linarith[prime_inv (h.prime p hp)])).ne'),
  mS,<-SD]
 refine(Fa _ _).trans ?_
 calc
  _<=∑p∈P,distortion k CC*((p:R)⁻¹)^2:=by
   apply sL
   intro p hp
   have ha:=log_bounds (h.low p hp) (h.high p hp)
   have hb:=log_bounds (by positivity) (prime_inv (h.prime p hp))
   have hs:=pL (h.low p hp) (h.linear p hp) 2
   obtain⟨hd,e⟩:=al.mp (h.close p hp)
   have u:=mL hb.2 hk
   have hl:=mL hb.1 hk
   unfold distortion
   rw[al]
   constructor
   · nlinarith[sQ ((k:R)*(p:R)⁻¹)]
   · nlinarith[mN hk (sQ (p:R)⁻¹)]
  _<= _:=by
   rw[<-mS]
   exact MLR (by unfold distortion;positivity) (invsq_sum P h.prime)
lemma fac_le:fac g P<=exp (distortion k CC)*euler P^k:=by
 rw[<-li h.fac_pos (mP (eP _) (pP (euler_pos h.prime) k)),
  lM (eP _).ne' (pP (euler_pos h.prime) k).ne',
  lE,lP]
 exact sA.mp (al.mp h.logs).2
lemma euler_le_fac:euler P^k<=exp (distortion k CC)*fac g P:=by
 rw[<-li (pP (euler_pos h.prime) _) (mP (eP _) h.fac_pos),
  lM (eP _).ne' h.fac_pos.ne',lE,lP]
 linarith[(al.mp h.logs).1]
end Model
end
section
open Finset Real
def betaK (k:N)(CC:R):R:=exp (distortion k CC)*80^k
lemma betaK_one{k:N}{CC:R}(h:0<=CC):1<=betaK k CC:=by
 apply oL
 · exact ro (by unfold distortion;positivity)
 · exact oP (by norm_num)
lemma Model.dimension{D:N}{g:N->R}{k:N}{CC:R}(h:Model (pF D) g k CC)
  (hm:N.sv3 D g):
  D.S36 g k (betaK k CC):=by
 refine⟨cP.mpr h.pos,betaK_one h.coeff,hm,
  (fun p hp=>⟨h.low p hp,by linarith[h.high p hp]⟩),?_⟩
 intro w z hw hwz
 let P:=(pF D).filter (fun p:N=>w<=(p:R)∧(p:R)<z)
 have hb:∀p∈P,w<=(p:R)∧(p:R)<z:=fun _ hp=>(mF.mp hp).2
 have A:Model P g k CC:=h.sub (fS _ _)
 rw[rnP]
 refine A.fac_le.trans ?_
 rw[betaK,ma,<-MP]
 exact mL
  (pL (euler_pos A.prime).le (euler_interval A.prime hw hwz hb) k)
   (eP _).le
def remain (g:N->R)(P:Fs N):=∏p∈P,(1-g p)
lemma remain_eq(g:N->R)(P:Fs N):remain g P=(fac g P)⁻¹:=by
 simp[remain,fac,<-prod_inv_distrib]
lemma Model.remain_lower{P:Fs N}{g:N->R}{k:N}{CC z:R}
  (h:Model P g k CC)(hz:2<=z)(hp:∀p∈P,(p:R)<z):
  (betaK k CC*(log z)^k)⁻¹<=remain g P:=by
 rw[remain_eq,betaK,ma,<-MP]
 apply iA h.fac_pos
 refine h.fac_le.trans (mL ?_ (eP _).le)
 have hs:P ⊆ below z:=fun p hq=>mem_below.mpr ⟨hp p hq,h.prime p hq⟩
 exact pL (euler_pos h.prime).le
  ((euler_mono hs (prime_below _)).trans (euler_upper hz)) _
def oneOverPhi (d:N):R:=1/((φ d):R)
lemma phi_model{P:Fs N}(hp:Pset P)(o:∀p∈P,3<=p):
  Model P oneOverPhi 1 2:=by
 have H (p:N) (h:p∈P):oneOverPhi p=1/((p:R)-1):=by
  simp[oneOverPhi,tp (hp p h),cS (hp p h).one_lt.le]
 have A (p:N) (h:p∈P):(3:R)<=p:=by exact_mod_cast o p h
 refine⟨hp,by decide,by norm_num,fun p h=>by unfold oneOverPhi;positivity,?_,?_,?_⟩
 · intro p h
   rw[H p h]
   exact OL (by norm_num) (by linarith[A p h])
 · intro p h
   have B:0<(p:R):=by linarith[A p h]
   have D:0<(p:R)-1:=by linarith[A p h]
   rw[H p h,cO,mO]
   field_simp
   linarith[A p h]
 · intro p h
   have B:0<(p:R):=by linarith[A p h]
   have D:0<(p:R)-1:=by linarith[A p h]
   rw[H p h,cO,oM,al]
   constructor <;> field_simp <;> nlinarith[A p h]
lemma beta_parameters{k:N}{CC:R}(hc:0<=CC):
  ∃s:N,9*(k:R)+1<= s ∧
   ex (9*(k:R)-s)*(betaK k CC)^10<=1/2:=by
 have hk:=betaK_one (k:=k) hc
 have hp:0<betaK k CC:=by linarith
 obtain⟨s,hs⟩:=exists_nat_gt (max (9*(k:R)+1) (9*k+log (2*betaK k CC^10)))
 refine⟨s,(max_lt_iff.mp hs).1.le,?_⟩
 rw[<-li (by positivity) (by norm_num),lM (eP _).ne'
  (pP hp _).ne',lE,ld oZ (by norm_num),R.log_one]
 have h:=(max_lt_iff.mp hs).2
 rw[lM (by norm_num) (pP hp _).ne'] at h
 linarith
end
section
open Real Finset
lemma prod_squarefree{P:Fs N}(hp:Pset P):Sf (∏p∈P,p):=by
 refine FC (fun p h q hq hpq=>?_)
  fun p h=>(hp p h).squarefree
 exact N.coprime_iff_isRelPrime.mp ((CO (hp p h) (hp q hq)).mpr hpq)
def relPhi (b d:N):=((φ b):R)/(b*d).totient
lemma totient_cross{b d e:N}(hb:0<b)(D:(NC d) e):
  (φ b)*(b*(d*e)).totient=(b*d).totient*(b*e).totient:=by
 have h:=NT (b*d) (b*e)
 rw[N.gcd_mul_left,D.gcd_eq_one,mO,show b*d*(b*e)=b*(b*(d*e)) by ring] at h
 have A:=NT b (b*(d*e))
 rw[gL (DR _ _)] at A
 exact eR hb (A.symm.trans h)
lemma relPhi_mult{b:N}(hb:0<b)(D:N):
  D.sv3 (relPhi b):=by
 refine⟨by simp[relPhi,(TP.mpr hb).ne'],?_⟩
 intro d e hd he hde
 unfold relPhi
 rw[div_mul_div_comm,<-cM (b*d).totient,<-totient_cross hb hde,cM]
 exact(mDL _ _ (show((φ b):R)≠0 by
  exact_mod_cast(TP.mpr hb).ne')).symm
lemma relPhi_model{P:Fs N}{b:N}(hb:0<b)(hp:Pset P)
  (o:∀p∈P,3<=p):Model P (relPhi b) 1 2:=by
 have h:=phi_model hp o
 have f (p:N) (hq:p∈P):relPhi b p=(p:R)⁻¹∨relPhi b p=oneOverPhi p:=by
  have hx:((φ b):R)≠0:=by exact_mod_cast(TP.mpr hb).ne'
  unfold relPhi
  by_cases hd:p∣b
  · left
    rw[mc,tD (hp p hq) hd,cM,mc,
     <-oD,<-mDL 1 (p:R) hx,mO]
  · right
    rw[tM ((hp p hq).coprime_iff_not_dvd.mpr hd).symm,cM,
     oneOverPhi,<-mDL 1 ((φ p):R) hx,mO]
 refine⟨hp,by decide,by norm_num,fun _ _=>by unfold relPhi;positivity,?_,?_,?_⟩
 · intro p hq
   rcases f p hq with h1|h1
   · rw[h1];exact prime_inv (hp p hq)
   · rw[h1];exact h.high p hq
 · intro p hq
   rcases f p hq with h1|h1
   · rw[h1,cO,mO]
     exact lML (by positivity) (by norm_num)
   · rw[h1];exact h.linear p hq
 · intro p hq
   rcases f p hq with h1|h1
   · rw[h1,cO,oM,su,az];positivity
   · rw[h1];exact h.close p hq
end
section
open Finset Real
def Rough(z n:N):Prop:=∀p:N,p.Prime->p∣n->z<=p
open scoped Classical
lemma rough_coprime{P:Fs N}{z n:N}(h:Rough z n)(hp:Pset P)
  (hz:∀p∈P,p<z):(NC n) (∏p∈P,p):=by
 refine N.coprime_prod_right_iff.mpr fun p hq=>((hp p hq).coprime_iff_not_dvd.mpr ?_).symm
 exact fun hn=>(hz p hq).not_ge (h p (hp p hq) hn)
lemma coprime_rough{z w n:N}(hn:(NC n) w)
  (hc:(NC n) (∏p∈(pB z).filter (fun p=>¬p∣w),p)):
  Rough z n:=by
 intro p hp hd
 by_contra! l
 have P:¬p∣w:=hp.coprime_iff_not_dvd.mp (hn.coprime_dvd_left hd)
 have hm:p∈(pB z).filter (fun p=>¬p∣w):=
  mF.mpr ⟨mB.mpr ⟨l,hp⟩,P⟩
 exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hd) (Fd id hm)
def LowS(s:N):Prop:=10<= s∧exp (9-(s:R))*(betaK 1 2)^10<=1/2
lemma lowS_exists:∃s:N,LowS s:=by
 obtain⟨s,A,B⟩:=beta_parameters (k:=1) (CC:=2) (by norm_num)
 norm_num at A B
 exact⟨s,by exact_mod_cast A,B⟩
set_option maxHeartbeats 600000 in
lemma phi_lower{s b z w NN:N}(hs:LowS s)(hb:0<b)(hz:2<=z)
  (hw:2∣w){f:N->R}(J:∀n∈Ik 1 NN,0<=f n)
  (hc:∀n∈Ik 1 NN,f n≠0->(NC n) w)
  {T:R}(B:0<=T){E:N->R}(K:∀d,0<=E d)
  (L:∀d:N,0<d->(NC w) d ->
   |(∑n∈Ik 1 NN with d∣n,f n)-T*(φ b)/(b*d).totient|<=E d):
  T/(2*betaK 1 2*log z)-(∑d∈Ik 1 (z^s),E d) <=
   ∑n∈Ik 1 NN,if _h:Rough z n then f n else 0:=by
 classical
 let P:=(pB z).filter fun p=>¬p∣w
 let D:=∏p∈P,p
 have hp:Pset P:=fun _ h=>(mB.mp (mF.mp h).1).2
 have I:(pF D)=P:=PP hp
 have hl:∀p∈(pF D),(p:R)<(z:R):=by
  rw[I]
  exact fun _ h=>N.cast_lt.mpr (mB.mp (mF.mp h).1).1
 have o:∀p∈P,3<=p:=by
  intro p h
  have M:=(hp p h).two_le
  have hn:p≠2:=fun e=>(mF.mp h).2 (e ▸ hw)
  omega
 have c:(NC w) D:=N.coprime_prod_right_iff.mpr fun p h =>
  ((hp p h).coprime_iff_not_dvd.mpr (mF.mp h).2).symm
 have hm:Model (pF D) (relPhi b) 1 2:=I.symm ▸ relPhi_model hb hp o
 have F:(2:R)<=z:=by exact_mod_cast hz
 have S:9*(↑(1:N):R)+1<= s:=by norm_num;exact_mod_cast hs.1
 have t:=Fs.bSI (P:=D) (prod_squarefree hp)
  J B (hm.dimension (relPhi_mult hb D)) F hl S
  (D:=((z^s:N):R)) (by rw[rnP,cp])
 refine lT (sub_le_sub ?_ ?_) (lT t ?_)
 · have H:=hm.remain_lower F hl
   rw[pow_one] at H
   have hd:0<betaK 1 2:=by linarith[betaK_one (k:=1) (CC:=2) (by norm_num)]
   have l:0<log z:=lp (by linarith)
   have ht:(1:R)/2<=1-exp (9*(↑(1:N):R)-s)*betaK 1 2^10:=by
    rw[cO,mO]
    linarith[hs.2]
   rw[show T/(2*betaK 1 2*log z)=T*(1/2)*(betaK 1 2*log z)⁻¹ by
    field_simp]
   exact mM (mL ht B) H (by positivity)
    (mN B ((by norm_num:(0:R)<=1/2).trans ht))
 · refine(sL (g:=E) ?_).trans (FS ?_ (fun d _ _=>K d))
   · intro d h
     have m:=(mF.mp h).1
     rw[relPhi,dD,mc ((φ b):R)]
     exact L d (pD m) (c.coprime_dvd_right (ND m))
   · intro d h
     exact mcI.mpr ⟨pD (mF.mp h).1,
      cL.mp (mF.mp h).2⟩
 · rw[Fs.sv1,sF]
   refine sL fun n h=>?_
   by_cases G:f n=0
   · simp[G]
   by_cases A:(NC n) D
   · have hr:=coprime_rough (hc n h G) A
     simp[A.gcd_eq_one,hr]
   · simp only[iN (show n.gcd D≠1 from A)]
     split_ifs <;> first | exact J n h | exact lr
end
section
open Finset Real Chebyshev
def apWeight (h w a x n:N):R:=
 if (h*n+1).Prime∧n ≡ a [MOD w]∧h*n+1<=x then log ↑(h*n+1) else 0
lemma apWeight_total{h w a x NN d:N}(H:0<h)(hx:x<=NN)(hc:(NC w) d):
  (∑n∈Ik 1 NN with d∣n,apWeight h w a x n) =
   thM x (h*w*d) (↑(h*(nc hc a 0:N)+1:N)):=by
 let A:=(nc hc a 0:N)
 change _=thM x (h*w*d) (↑(h*A+1:N))
 rw[thetaIntMod_def,NF,ma h w d]
 unfold apWeight
 rw[<-sF]
 refine SB (fun n _=>h*n+1) ?_ ?_ ?_ (fun _ _=>rfl)
 · intro n hn
   obtain⟨hd,hp,D,B⟩:=mF.mp hn
   exact mF.mpr ⟨moI.mpr ⟨by omega,B⟩,hp,Z.natCast_modEq_iff.mpr
    (((N.chineseRemainder_modEq_unique hc D
     (N.modEq_zero_iff_dvd.mpr (mF.mp hd).2)).mul_left' h).add_right 1)⟩
 · intro i _ j _ e
   exact EL H (ac e)
 · intro q hq
   obtain⟨I,hp,D⟩:=mF.mp hq
   have B:=Z.natCast_modEq_iff.mp D
   have E:q ≡ 1 [MOD h]:=(B.of_mul_right _).trans (by simp)
   obtain⟨n,e⟩:=(N.modEq_iff_exists_eq_add hp.one_lt.le).mp E.symm
   rw[AC] at e
   subst q
   have hn:=N.ModEq.mul_left_cancel' H.ne' (N.ModEq.add_right_cancel' 1 B)
   have ha:n ≡ a [MOD w]:=(hn.of_mul_right _).trans (nc hc a 0).prop.1
   have hd:d∣n:=N.modEq_zero_iff_dvd.mp
    ((hn.of_mul_left _).trans (nc hc a 0).prop.2)
   have p:=hp.one_lt
   have l:=(moI.mp I).2
   refine⟨n,mF.mpr ⟨mF.mpr ⟨mcI.mpr ⟨?_,?_⟩,hd⟩,hp,ha,l⟩,rfl⟩
   · by_contra! h0
     simp[show n=0 by omega] at p
   · have:n<=h*n:=Le n H
     omega
lemma apWeight_error{h w a x NN d:N}(H:0<h)(hw:0<w)(hx:x<=NN)
  (ha:(h*a+1).Coprime w)(hd:0<d)(hc:(NC w) d):
  |(∑n∈Ik 1 NN with d∣n,apWeight h w a x n)-ct x/(h*w*d).totient| <=
   thErr x (h*w*d):=by
 rw[apWeight_total H hx hc]
 apply aTE _ (show 0<h*w*d by positivity)
 rw[Z.isCoprime_iff_nat_coprime,Ina,Ina]
 have e:=(nc hc a 0).prop
 rw[co,co,Nco]
 refine⟨⟨by simp,?_⟩,?_⟩
 · unfold NC
   exact((e.1.mul_left h).add_right 1).gcd_eq.trans ha
 · unfold NC
   exact((e.2.mul_left h).add_right 1).gcd_eq.trans (by simp)
end
section
open Finset Real Chebyshev
open scoped Classical
def apSet (h w a lo hi z:N):=(Ik 1 hi).filter fun n =>
 (h*n+1).Prime∧n ≡ a [MOD w]∧lo<h*n+1∧h*n+1<=hi∧Rough z n
def apErr (lo hi q:N):=thErr hi q+thErr lo q
lemma apErr_pos(lo hi q:N):0<=apErr lo hi q:=
 AD (mTN _ _) (mTN _ _)
lemma ap_weight_diff{lo hi:N}(hl:lo<=hi)(h w a n:N):
  apWeight h w a hi n-apWeight h w a lo n =
  if (h*n+1).Prime∧n ≡ a [MOD w]∧lo<h*n+1∧h*n+1<=hi
   then log ↑(h*n+1) else 0:=by
 unfold apWeight
 split_ifs <;> grind
set_option maxHeartbeats 800000 in
lemma ap_lower{s h w a lo hi z:N}(hs:LowS s)(H:0<h)(hw:0<w)
  (B:2∣w)(ha:(NC a) w)(hr:(h*a+1).Coprime w)
  (hl:lo<=hi)(hz:2<=z):
  (ct hi-ct lo)/(h*w).totient/(2*betaK 1 2*log z) <=
   (apSet h w a lo hi z).card*log hi + ∑d∈Ik 1 (z^s),apErr lo hi (h*w*d):=by
 let T:R:=(ct hi-ct lo)/(h*w).totient
 let f:=fun n=>apWeight h w a hi n-apWeight h w a lo n
 have t:0<=T:=DN (sn.mpr (theta_mono (by exact_mod_cast hl))) (by positivity)
 have F:∀n∈Ik 1 hi,0<=f n:=by
  intro n _
  dsimp[f]
  rw[ap_weight_diff hl]
  split_ifs
  · exact lN (by exact_mod_cast(sP (h*n)))
  · exact lr
 have hc:∀n∈Ik 1 hi,f n≠0->(NC n) w:=by
  intro n _ hn
  dsimp[f] at hn
  rw[ap_weight_diff hl] at hn
  split_ifs at hn with h'
  · exact h'.2.1.gcd_eq.trans ha
  · contradiction
 have e (d:N) (hd:0<d) (c:(NC w) d):
   |(∑n∈Ik 1 hi with d∣n,f n)-T*(h*w).totient/(h*w*d).totient| <=
    apErr lo hi (h*w*d):=by
  have hp:(↑(h*w).totient:R)≠0:=by exact_mod_cast(TP.mpr (by positivity:0<h*w)).ne'
  dsimp[f,T]
  rw[SD,div_mul_cancel₀ _ hp,sub_div,sub_sub_sub_comm]
  exact(abs_sub _ _).trans (aL (apWeight_error H hw lr hr hd c)
   (apWeight_error H hw hl hr hd c))
 rw[<-sA]
 refine(phi_lower hs (mP H hw) hz B F hc t (E:=fun d=>apErr lo hi (h*w*d))
  (fun _=>apErr_pos _ _ _) e).trans ?_
 rw[<-nM,<-SC,apSet,sF]
 refine sL fun n _=>?_
 dsimp[f]
 rw[ap_weight_diff hl]
 by_cases hn:(h*n+1).Prime∧n ≡ a [MOD w]∧lo<h*n+1∧h*n+1<=hi
 · simp only[hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,tA]
   split_ifs
   · exact lL (by positivity) (by exact_mod_cast hn.2.2.2)
   · exact lr
 · have A:¬((h*n+1).Prime∧n ≡ a [MOD w]∧lo<h*n+1∧h*n+1<=hi∧Rough z n):=
    fun h'=>hn ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2.1⟩
   simp only[iN hn,iN A,ite_self,le_refl]
end
section
/- Adapted from Google DeepMind PaperLib, Sieve/BetaSieveLemma.lean,
dededb26c6db71b8847698487a26eecb6cfa095f, Apache-2.0.
Replaced the initial interval by an arbitrary finite domain and a value map. -/
variable {ι:Type}
lemma S55{I:Fs ι}{P:N}(p:P≠0)
  (a:ι->R)(H:ι->N)(g w:N->R)(X:R):
  ∑n∈I,a n*(∑d∈(Ng (H n) P).divisors,w d) =
   X*(∑d∈(dvs P),w d*g d) +
    ∑d∈(dvs P),w d*((∑n∈I with d∣H n,a n)-g d*X):=by
 have e:∑n∈I,a n*(∑d∈(Ng (H n) P).divisors,w d) =
   ∑d∈(dvs P),w d * ∑n∈I with d∣H n,a n:=by
  have f:∀n∈I,a n*(∑d∈(Ng (H n) P).divisors,w d) =
    ∑d∈(dvs P),if d∣H n then a n*w d else 0:=fun n _=>by
   rw[mS,<-sF,
    <-Ndi p (ng (H n) P)]
   exact sC (by ext d;simp +contextual [dGI]) fun _ _=>rfl
  rw[sC rfl f,sc]
  exact sC rfl fun d _=>by
   rw[mS,sF]
   exact sC rfl fun n _=>by split_ifs <;> ring
 rw[e,mS,<-fs]
 exact sC rfl fun d _=>by ring
lemma sSP{P:N}(A:Sf P){a:ι->R}{H:ι->N}{g:N->R}{I:Fs ι}
  (ha:∀n∈I,0<=a n){X κ K z s D:R}(x:0<=X)
  (i:N.S36 P g κ K)(hz:2<=z)
  (G:∀p∈(pF P),(p:R)<z)(hs:9*κ+1<= s)(B:z^s=D):
  I.siftedSum a (fun n=>Ng (H n) P) <=
   X*(1+ex (9*κ-s)*K^10)*(∏p∈(pF P),(1-g p)) +
    ∑d∈(dvs P).filter (fun d:N=>(d:R)<=D),
     |(∑n∈I with d∣H n,a n)-g d*X|:=by
 have L:0<κ:=i.1
 have E:1<D:=B ▸ oR (by linarith) (by linarith)
 let w:=N.S14 true P D (9*κ+1)
 have F:I.siftedSum a (fun n=>Ng (H n) P) <=
   ∑n∈I,a n * ∑d∈(Ng (H n) P).divisors,w d:=by
  rw[Fs.sv2]
  refine sL fun n hn=>mL ?_ (ha n hn)
  simpa[NC] using N.lST A D (9*κ+1) (H n)
 rw[S55 A.ne_zero a H g w X,
  N.S21 E (by linarith)
   fun d=>(∑n∈I with d∣H n,a n)-g d*X] at F
 have J:=mL
  (N.S53 A i hz G hs B.le) x
 have r:∑d∈(dvs P).filter (fun d:N=>(d:R)<D),
   w d*((∑n∈I with d∣H n,a n)-g d*X) <=
   ∑d∈(dvs P).filter (fun d:N=>(d:R)<=D),
    |(∑n∈I with d∣H n,a n)-g d*X|:=by
  refine(sL fun d _=>(lS _).trans ?_).trans
   (FS
    (fun d hd=>mF.mpr ⟨(mF.mp hd).1,
     (mF.mp hd).2.le⟩) fun _ _ _=>aN _)
  rw[AB]
  exact mLL (aN _) (N.S18 _ _ _ _ _)
 linarith
end
section
open Finset
structure Form where
 val:N->N->N
 eval:∀d:N,Zm d->Zm d->Zm d
 cast:∀(d x y:N),(val x y:Zm d)=eval d x y
namespace Form
variable (F:Form)
def roots(d:N) [NZ d]:Fs (Zm d × Zm d):=
 Fu.filter fun u=>F.eval d u.1 u.2=0
def nr(d:N):N:=if h:d=0 then 0 else
 haveI:NZ d:= ⟨h⟩
 (F.roots d).card
lemma nr_eq(d:N) [NZ d]:F.nr d=(F.roots d).card:=
 dif_neg (Nn d)
def prob (d:N):=(F.nr d:R)/(d:R)^2
lemma prob_pos(d:N):0<=F.prob d:=by unfold prob;positivity
lemma prob_le(d:N) [NZ d]:F.prob d<=1:=by
 have hd:=np d
 rw[prob,di (by positivity),oM]
 have hn:F.nr d<=d^2:=by
  rw[nr_eq,roots,pow_two]
  simpa[Zc] using(cl (Fu:Fs (Zm d × Zm d))
   (fun u=>F.eval d u.1 u.2=0))
 exact_mod_cast hn
lemma mem_roots{d:N} [NZ d](x y:N):
  ((x:Zm d),(y:Zm d))∈F.roots d↔d∣F.val x y:=by
 simp only[roots,mF,mU,tA,<-F.cast,zn]
lemma nr_mul{a b:N} [NZ a] [NZ b](A:(NC a) b):
  F.nr (a*b)=F.nr a*F.nr b:=by
 let e:=(zc A).toEquiv
 let E:=(ep e e).trans (Ep _ _ _ _)
 rw[nr_eq,nr_eq,nr_eq,<-ca]
 apply card_equiv E
 rintro⟨u,v⟩
 obtain⟨x,rfl⟩:∃x:N,(x:Zm (a*b))=u:= ⟨u.val,Zn _⟩
 obtain⟨y,rfl⟩:∃y:N,(y:Zm (a*b))=v:= ⟨v.val,Zn _⟩
 have B (n:N):e (n:Zm (a*b))=((n:Zm a),(n:Zm b)):=
  map_natCast (zc A) n
 change((x:Zm (a*b)),(y:Zm (a*b)))∈F.roots (a*b) ↔
  ((e x |>.1,e y |>.1),(e x |>.2,e y |>.2))∈F.roots a ×ˢ F.roots b
 rw[B,B,FM,F.mem_roots,F.mem_roots,F.mem_roots]
 exact⟨fun h=>⟨dMD h,DMD h⟩,
  fun h=>A.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
lemma multiplicative{D:N}(d:D≠0):
  D.sv3 F.prob:=by
 constructor
 · have h:F.roots 1=Fu:=by
    ext ⟨x,y⟩
    simp only[roots,mF,mU,tA,iff_true]
    exact ee _ _
   simp[prob,F.nr_eq 1,h]
 intro a b ha hb hab
 have:NZ a:= ⟨nz d ha⟩
 have:NZ b:= ⟨nz d hb⟩
 simp only[prob,F.nr_mul hab,cM,MP,div_mul_div_comm]
end Form
end
section
open Finset
def box(U V:N):=rg U ×ˢ rg V
lemma box_card(U V:N):(box U V).card=U*V:=by simp[box]
lemma mem_box{U V u v:N}:(u,v)∈box U V↔u<U∧v<V:=by simp[box]
namespace Form
variable (F:Form)
def zeroBox(d U V:N):=(box U V).filter fun x=>d∣F.val x.1 x.2
lemma zero_mono{d U V W X:N}(h:U<=W)(A:V<=X):
  (F.zeroBox d U V).card<=(F.zeroBox d W X).card:=by
 apply Fc
 exact filter_subset_filter _ (product_subset_product (range_mono h) (range_mono A))
lemma zero_complete{d:N} [NZ d](U V:N):
  (F.zeroBox d (U*d) (V*d)).card=F.nr d*(U*V):=by
 let e:=N.residueClassesEquiv d
 let E:=(ep e e).trans (Ep _ _ _ _)
 rw[F.nr_eq,<-box_card U V,<-ca]
 apply card_equiv E
 rintro⟨x,y⟩
 change(x,y)∈F.zeroBox d (U*d) (V*d) ↔
  (((x:Zm d),(y:Zm d)),(x/d,y/d))∈F.roots d ×ˢ box U V
 rw[zeroBox,mF,mem_box,FM,F.mem_roots,mem_box,
   DM (np d),DM (np d)]
 exact and_comm
lemma zero_real{d:N} [NZ d](U V:N):
  ((F.zeroBox d (U*d) (V*d)).card:R)=F.prob d*(U*d)*(V*d):=by
 have hd:=np d
 rw[F.zero_complete,prob]
 push_cast
 field_simp
lemma zero_abs{d U V:N} [NZ d]:
  |((F.zeroBox d U V).card:R)-F.prob d*(U*(V:R))| <=
   d*((U:R)+V+d):=by
 let u:=U/d
 let v:=V/d
 have D:u*d<=U:=DS U d
 have hv:v*d<=V:=DS V d
 have A:U<=(u+1)*d:=(DM (np d)).mp (lSS u) |>.le
 have B:V<=(v+1)*d:=(DM (np d)).mp (lSS v) |>.le
 have l:=cL (α:=R) |>.mpr (F.zero_mono (d:=d) D hv)
 have H:=cL (α:=R) |>.mpr (F.zero_mono (d:=d) A B)
 rw[F.zero_real] at l H
 have I:(u:R)*d<=U:=by exact_mod_cast D
 have L:(v:R)*d<=V:=by exact_mod_cast hv
 have J:(U:R)<=(u+1)* (d:R):=by exact_mod_cast A
 have K:(V:R)<=(v+1)* (d:R):=by exact_mod_cast B
 have M:=F.prob_pos d
 have G:=F.prob_le d
 have E:F.prob d*((↑(u+1:N):R)*d)*(↑(v+1:N)* (d:R)) -
   F.prob d*(u*d)*(v*d)<=d*((U:R)+V+d):=by
  push_cast
  calc
   _=F.prob d*(d*(u*d+v*d+(d:R))):=by ring
   _<= _:=(mLL (by positivity) G).trans (by gcongr)
 push_cast at H E
 have e1:F.prob d*(u*d)*(v*d)<=F.prob d*(U*(V:R)):=by
  rw[<-ma (F.prob d) (U:R) (V:R)]
  gcongr
 have e2:F.prob d*(U*(V:R))<=F.prob d*((u+1)*(d:R))*((v+1)* (d:R)):=by
  rw[<-ma (F.prob d) (U:R) (V:R)]
  gcongr
 rw[al]
 constructor <;> linarith
end Form
end
section
open Real Finset
lemma card_large{n p k:N}(hn:0<n)(hp:1<p)(hb:n<=p^k)
  (h:∀a∈(pF n),p<=a):(pF n).card<=k:=by
 have A:p^(pF n).card<=n:=
  (pow_card_le_prod (pF n) id p h).trans (LD hn n.prod_primeFactors_dvd)
 exact(N.pow_le_pow_iff_right hp).mp (A.trans hb)
lemma card_power{n k:N}(hn:0<n)(hb:n<=2^k):(pF n).card<=k:=
 card_large hn (by decide:1<2) hb fun _ h=>(pM h).two_le
lemma euler_sparse{X:Fs N}(hp:Pset X){b B:N}(hb:2<=b)
  (hc:X.card<=B*b):
  euler X<=exp (2*B)*(80*log b):=by
 let Q:=X \ below b
 have hq:Pset Q:=hp.sub sd
 have A:(2:R)<=b:=by exact_mod_cast hb
 have D:(0:R)<b:=by linarith
 have l:log (euler Q)<=2*B:=by
  rw[euler,Lo (s:=Q) (f:=fun p:N=>(1-(p:R)⁻¹)⁻¹) (fun p h =>
   (inv_pos.mpr (show 0<1-(p:R)⁻¹ by linarith[prime_inv (hq p h)])).ne')]
  calc
   _<=∑_p∈Q,2*(b:R)⁻¹:=by
    apply sL
    intro p h
    have E:(b:R)<=p:=nt.mp (fun hl =>
     (Me.mp h).2 (mem_below.mpr ⟨hl,hq p h⟩))
    have u:=prime_inv (hq p h)
    refine(log_bounds (by positivity) u).2.trans ?_
    have n:0<=(p:R)⁻¹:=by positivity
    nlinarith[iA D E]
   _<= _:=by
    rw[SC,nM]
    have H:(Q.card:R)<=B*(b:R):=by
     exact_mod_cast(Fc (show Q ⊆ X from sd)).trans hc
    field_simp
    linarith
 have hs:X ⊆ Q ∪ below b:=by
  intro p h
  by_cases P:p∈below b
  · exact mem_union_right _ P
  · exact mem_union_left _ (Me.mpr ⟨h,P⟩)
 have P:Pset (Q ∪ below b):=fun p h =>
  (MU.mp h).elim (hq p) (prime_below _ p)
 refine(euler_mono hs P).trans ?_
 have S:euler (Q ∪ below b)=euler Q*euler (below b):=
  pU sdiff_disjoint
 rw[S]
 exact mM ((logLE (euler_pos hq)).mp l)
  (euler_upper A) (euler_pos (prime_below _)).le (eP _).le
lemma Model.remain_upper{P:Fs N}{g:N->R}{k:N}{CC z:R}
  (h:Model P g k CC)(hz:2<=z)(hp:P ⊆ below z):
  remain g P*(log z)^k<=exp (distortion k CC)*euler (below z \ P)^k:=by
 have hq:=(prime_below z).sub (show below z \ P ⊆ below z from sd)
 have e:euler (below z \ P)*euler P=euler (below z):=prod_sdiff hp
 have ht:=pL (lN (by linarith:1<=z)) (euler_lower hz) k
 rw[<-e,MP] at ht
 have f:=ht.trans (mL h.euler_le_fac (pP (euler_pos hq) _).le)
 rw[remain_eq,inv_mul_le_iff₀ h.fac_pos]
 exact f.trans_eq (by ring)
end
section
open Finset
def linear(A:Fs N):Form where
 val x _:=x * ∏a∈A,(a*x+1)
 eval _ x _:=x * ∏a∈A,(a*x+1)
 cast d x y:=by simp
def mixed(A:Fs N)(D e:N):Form where
 val x y:=(x*y * ∏a∈A,(a*(x*y)+1))*(D*(2*(x*y)+1)^e*x+1)
 eval _ x y:=(x*y * ∏a∈A,(a*(x*y)+1))*(D*(2*(x*y)+1)^e*x+1)
 cast d x y:=by simp
def regular(A:Fs N)(p:N):Prop:=
 (∀a∈A,(a:Zm p)≠0)∧SI (fun a:N=>(a:Zm p)) A
def live(A:Fs N)(p:N) [NZ p]:=
 Fu.filter fun t:Zm p=>t≠0 ∧ ∀a∈A,(a:Zm p)*t+1≠0
lemma mem_live{A:Fs N}{p:N} [NZ p]{t:Zm p}:
  t∈live A p↔t≠0 ∧ ∀a∈A,(a:Zm p)*t+1≠0:=by simp[live]
lemma card_live{A:Fs N}{p:N} [Fact p.Prime](h:regular A p):
  (live A p).card+(A.card+1)=p:=by
 let f:=fun a:N=>-((a:Zm p)⁻¹)
 let X:=insert 0 (A.image f)
 have F:SI f A:=by
  intro a ha b hb eq
  apply h.2 ha hb
  simpa[f] using eq
 have hn:0∉A.image f:=by
  rintro e
  obtain⟨a,ha,e⟩:=mi.mp e
  exact h.1 _ ha (by simpa[f] using e)
 have x:X.card=A.card+1:=by
  rw[show X=insert 0 (A.image f) from rfl,cm hn,card_image_of_injOn F]
 have E:live A p=Fu \ X:=by
  ext t
  simp only[mem_live,Me,mU,tA]
  rw[show X=insert 0 (A.image f) from rfl,
   MI,not_or,mi,not_exists]
  apply and_congr_right
  intro _
  have e (a:N) (ha:a∈A):f a=t↔(a:Zm p)*t+1=0:=by
   rw[eq_comm,show f a=(a:Zm p)⁻¹*(-1) by simp[f],
    eq_inv_mul_iff_mul_eq₀ (h.1 a ha),ez]
  exact⟨fun ht a ha=>ht a ha.1 ((e a ha.1).mp ha.2),
   fun ht a ha hx=>ht a ⟨ha,(e a ha).mpr hx⟩⟩
 rw[<-x,E,CD (FU _),cU,Zc]
def free(F:Form)(p:N) [NZ p]:=
 Fu.filter (fun u:Zm p × Zm p=>F.eval p u.1 u.2≠0)
lemma nr_free(F:Form)(p:N) [NZ p]:F.nr p+(free F p).card=p*p:=by
 rw[F.nr_eq,Form.roots,free,card_filter_add_card_filter_not]
 simp[Zc]
lemma nr_linear{A:Fs N}{p:N} [Fact p.Prime](h:regular A p):
  (linear A).nr p=(A.card+1)*p:=by
 have e:free (linear A) p=live A p ×ˢ (Fu:Fs (Zm p)):=by
  ext ⟨x,y⟩
  simp[free,linear,mem_live,PI]
 have hn:=nr_free (linear A) p
 rw[e,ca,cU,Zc] at hn
 nlinarith[cG (· * p) (card_live h)]
end
section
open Finset
lemma mem_mixed{A:Fs N}{p D e:N} [Fact p.Prime]{x y:Zm p}:
  (x,y)∈free (mixed A D e) p ↔
   x*y∈live A p∧(D:Zm p)*(2*(x*y)+1)^e*x+1≠0:=by
 simp only[free,mF,mU,tA,mixed,mNI,PI,mem_live]
set_option maxHeartbeats 600000 in
lemma nr_mixed{A:Fs N}{p D e:N} [Fact p.Prime](h:regular A p)
  (hd:(D:Zm p)≠0)(G:e=0∨2∈A):
  (mixed A D e).nr p+2*(A.card+1)=(A.card+3)*p:=by
 let c:=fun t:Zm p=>(D:Zm p)*(2*t+1)^e
 have hc (t:Zm p) (ht:t∈live A p):c t≠0:=by
  apply mZ hd
  rcases G with rfl|ha
  · simp
  · exact pz _ (by simpa using(mem_live.mp ht).2 _ ha)
 let S:=(Fu:Fs (Zm p)) \ {0,-1}
 have memS (x:Zm p):x∈S↔x≠0∧x+1≠0:=by
  simp[S,not_or,<-ez]
 have s:S.card+2=p:=by
  have H:({0,-1}:Fs (Zm p)).card=2:=by simp
  simpa[S,H,Zc] using(CD
   (FU ({0,-1}:Fs (Zm p))))
 have n:(free (mixed A D e) p).card=(live A p ×ˢ S).card:=by
  refine card_bij (fun u _=>(u.1*u.2,c (u.1*u.2)*u.1)) ?_ ?_ ?_
  · rintro⟨x,y⟩ hxy
    obtain⟨ht,B⟩:=mem_mixed.mp hxy
    have hx:=(mNI.mp (mem_live.mp ht).1).1
    exact FM.mpr ⟨ht,(memS _).mpr ⟨mZ (hc _ ht) hx,B⟩⟩
  · rintro⟨x,y⟩ hxy ⟨u,v⟩ _ B
    obtain⟨ht,_⟩:=mem_mixed.mp hxy
    have hx:=(mNI.mp (mem_live.mp ht).1).1
    change(x*y,c (x*y)*x)=(u*v,c (u*v)*u) at B
    obtain⟨E,h₂⟩:=Ij B
    rw[<-E] at h₂
    have X:=mul_left_cancel₀ (hc _ ht) h₂
    subst u
    exact Pe rfl (mul_left_cancel₀ hx E)
  · rintro⟨t,u⟩ htu
    obtain⟨ht,I⟩:=FM.mp htu
    obtain⟨F,U⟩:=(memS u).mp I
    let x:=u/c t
    have hx:x≠0:=div_ne_zero F (hc _ ht)
    have X:c t*x=u:=mul_div_cancel₀ _ (hc _ ht)
    have T:x*(t/x)=t:=mul_div_cancel₀ _ hx
    refine⟨(x,t/x),mem_mixed.mpr ?_,?_⟩
    · change x*(t/x)∈live A p∧c (x*(t/x))*x+1≠0
      rw[T,X]
      exact⟨ht,U⟩
    · change(x*(t/x),c (x*(t/x))*x)=(t,u)
      rw[T,X]
 rw[ca] at n
 have hn:=nr_free (mixed A D e) p
 rw[n] at hn
 have hl:=card_live h
 nlinarith[cG (· * p) hl,cG ((live A p).card * ·) s]
end
section
open Finset
lemma card_power'{n k:N}(hb:n<=2^k):(pF n).card<=k:=by
 rcases n.eq_zero_or_pos with rfl|h
 · simp
 · exact card_power h hb
def excluded(A:Fs N)(D k:N):=
 rg (2*k) ∪ (pF D) ∪ A.biUnion pF ∪
  A.biUnion (fun a=>A.biUnion (fun b=>(a-b).primeFactors))
lemma exclude_card{A:Fs N}{D k NN:N}
  (d:D<=2^NN)(B:∀a∈A,a<=2^NN):
  (excluded A D k).card<=2*k+NN+A.card*NN+A.card*(A.card*NN):=by
 unfold excluded
 apply(FL _ _).trans
 apply na
 · apply(FL _ _).trans
   apply na
   · exact(FL _ _).trans (na (FR _).le (card_power' d))
   · exact CM _ _ _ (fun _ ha=>card_power' (B _ ha))
 · exact CM _ _ _ (fun a ha=>CM _ _ _
    fun b _=>card_power' ((Nsu a b).trans (B a ha)))
lemma regular_of_good{A:Fs N}{D k p:N}
  (ha:∀a∈A,0<a)(G:0<D)(hp:p.Prime)(g:p∉excluded A D k):
  2*k<=p∧(D:Zm p)≠0∧regular A p:=by
 simp only[excluded,MU,not_or,MR,nt] at g
 obtain⟨⟨⟨hk,hd⟩,E⟩,F⟩:=g
 refine⟨hk,fun h=>hd (mf.mpr ⟨hp,
  (zn _ _).mp h,G.ne'⟩),?_,?_⟩
 · intro a B h
   exact E (Fm.mpr ⟨a,B,mf.mpr ⟨hp,
    (zn _ _).mp h,(ha a B).ne'⟩⟩)
 · have l (a b:N) (ha:a∈A) (hb:b∈A) (e:(a:Zm p)=b):a<=b:=by
    by_contra! h
    have d:=((Zm.natCast_eq_natCast_iff _ _ _).mp e).symm.dvd'
    exact F (Fm.mpr ⟨a,ha,Fm.mpr ⟨b,hb,mf.mpr
     ⟨hp,d,(SL h).ne'⟩⟩⟩)
   exact fun a ha b hb h=>lAA (l a b ha hb h) (l b a hb ha h.symm)
lemma model_of_nr{F:Form}{P:Fs N}{k:N}
  (hk:0<k)(hp:Pset P)
  (hn:∀p∈P,2*k<=p∧F.nr p<=k*p∧k*p<=F.nr p+2*k):
  Model P F.prob k (2*k):=by
 have h (p:N) (A:p∈P):(2:R)*k<=p∧(F.nr p:R)<=(k:R)*p ∧
   (k:R)*p<=F.nr p+2*(k:R):=by exact_mod_cast hn p A
 refine⟨hp,hk,by positivity,fun _ _=>F.prob_pos _,?_,?_,?_⟩
 · intro p A
   have B:=(hp p A).pos
   obtain⟨E,D,_⟩:=h p A
   unfold Form.prob
   field_simp
   nlinarith
 · intro p A
   have B:=(hp p A).pos
   obtain⟨_,D,_⟩:=h p A
   unfold Form.prob
   field_simp
   nlinarith
 · intro p A
   have B:=(hp p A).pos
   obtain⟨_,D,G⟩:=h p A
   unfold Form.prob
   rw[al]
   constructor <;> field_simp <;> nlinarith
def GoodModel(F:Form)(A:Fs N)(D k:N):Prop:=
 ∀z:R,Model (below z \ excluded A D k) F.prob k (2*k)
lemma linear_model{A:Fs N}(ha:∀a∈A,0<a):
  GoodModel (linear A) A 1 (A.card+1):=by
 intro z
 refine model_of_nr (by omega) ((prime_below z).sub sd) ?_
 intro p h
 have:Fact p.Prime:= ⟨prime_below z p (Me.mp h).1⟩
 obtain⟨hk,_,hr⟩:=regular_of_good ha (by decide:0<1) ‹Fact p.Prime›.out (Me.mp h).2
 rw[nr_linear hr]
 exact⟨hk,lr,LR _ _⟩
lemma mixed_model{A:Fs N}{D e:N}(ha:∀a∈A,0<a)
  (d:0<D)(E:e=0∨2∈A):GoodModel (mixed A D e) A D (A.card+3):=by
 intro z
 refine model_of_nr (by omega) ((prime_below z).sub sd) ?_
 intro p h
 have:Fact p.Prime:= ⟨prime_below z p (Me.mp h).1⟩
 obtain⟨hk,hd,hr⟩:=regular_of_good ha d ‹Fact p.Prime›.out (Me.mp h).2
 have H:=nr_mixed hr hd E
 exact⟨hk,by omega,by omega⟩
end
section
open Real Finset
def HighS(k s:N):Prop:=9*k+1<= s∧exp (9*(k:R)-s)*(betaK k (2*k))^10<=1/2
lemma high_exists(k:N):∃s,HighS k s:=by
 obtain⟨s,A,B⟩:=beta_parameters (k:=k) (CC:=2*k) (by positivity)
 exact⟨s,by exact_mod_cast A,B⟩
open scoped Classical
namespace Form
variable (F:Form)
def roughBox (z U V:N):=(box U V).filter fun x=>Rough z (F.val x.1 x.2)
lemma remainder{D M:N}(U V:N):
  (∑d∈(dvs D).filter (fun d:N=>(d:R)<=M),
    |(∑x∈box U V with d∣F.val x.1 x.2,(1:R))-F.prob d*(U* (V:R))|) <=
  (M:R)^2*(U+V+(M:R)):=by
 let b:R:=M*(U+V+(M:R))
 have hm:(∑_∈Ik 1 M,b)=(M:R)^2*(U+V+(M:R)):=by
  rw[SC,nM,cI]
  simp[b,pow_two,ma]
 rw[<-hm]
 refine(sL (g:=fun _=>b) ?_).trans (FS ?_
  (fun _ _ _=>by unfold b;positivity))
 · intro d hd
   have:NZ d:= ⟨(pD (mF.mp hd).1).ne'⟩
   rw[SC,nM,mO]
   refine(F.zero_abs (d:=d) (U:=U) (V:=V)).trans ?_
   have hl:=(mF.mp hd).2
   unfold b
   gcongr
 · exact fun d hd=>mcI.mpr ⟨pD (mF.mp hd).1,
    cL.mp (mF.mp hd).2⟩
set_option maxHeartbeats 800000 in
lemma upper{P:Fs N}{k z s:N}(hs:HighS k s)(hz:2<=z)(hp:P ⊆ below z)
  (h:Model P F.prob k (2*k))(U V:N):
  ((F.roughBox z U V).card:R) <=
   (U:R)*V*2*remain F.prob P+((z^s:N):R)^2*(U+V+((z^s:N):R)):=by
 let D:=∏p∈P,p
 have e:(pF D)=P:=PP h.prime
 have hd:Sf D:=prod_squarefree h.prime
 have hl:∀p∈(pF D),(p:R)<z:=by
  rw[e];exact fun _ h'=>(mem_below.mp (hp h')).1
 have hm:Model (pF D) F.prob k (2*k):=e.symm ▸ h
 have A:(9:R)*k+1<= s:=by exact_mod_cast hs.1
 have B:(2:R)<=z:=by exact_mod_cast hz
 have ht:=sSP hd (I:=box U V) (a:=fun _=>1)
  (H:=fun x=>F.val x.1 x.2) (fun _ _=>by norm_num)
  (X:=(U:R)*V) (by positivity) (hm.dimension (F.multiplicative hd.ne_zero))
  B hl A (D:=((z^s:N):R)) (by rw[rnP,cp])
 refine lT ?_ (ht.trans (aL ?_ (F.remainder U V)))
 · rw[Fs.sv1,SC,nM,mO]
   apply cL.mpr
   apply Fc
   intro x hx
   refine mF.mpr ⟨(mF.mp hx).1,?_⟩
   exact(rough_coprime (mF.mp hx).2 h.prime
    (fun p h'=>N.cast_lt.mp (mem_below.mp (hp h')).1)).gcd_eq_one
 · rw[e,remain]
   have t:1+exp (9*(k:R)-s)*betaK k (2*k)^10<=2:=by linarith[hs.2]
   apply mR (mL t (by positivity))
   exact PN (fun p h'=>by linarith[h.high p h'])
end Form
end
section
open Real Filter
def stp(j:N):=2^j
def tower(j a:N):=2^(stp j*a)
lemma step_pos(j:N):0<stp j:=by unfold stp;positivity
lemma twPos(j a:N):0<tower j a:=by unfold tower;positivity
lemma twAdd(j a b:N):tower j (a+b)=tower j a*tower j b:=by
 rw[tower,tower,tower,md,pA]
lemma twMul(j a b:N):tower j (a*b)=tower j a^b:=by
 rw[tower,tower,<-ma,PM]
lemma twLe(j:N){a b:N}(h:a<=b):tower j a<=tower j b:=
 NP (by decide:0<2) (Mt _ h)
lemma tower_log(j a:N):log (tower j a)=(stp j:R)*a*log 2:=by
 simp[tower,lP]
lemma step_log(j:N):log (stp j)=(j:R)*log 2:=by
 simp[stp,lP]
lemma step_lim:ft stp FT FT:=
 Ft (fun n=>(lf (n:=n)).le) tendsto_id
lemma tower_lim{a:N}(ha:0<a):ft (fun j=>tower j a) FT FT:=by
 refine Ft (f:=stp) (fun j=>?_) step_lim
 exact(lf (n:=stp j)).le.trans (by simpa[tower] using twLe j ha)
lemma power_small(CC:R)(k:N):∀ᶠ j:N in FT,CC*(j:R)^k<= stp j:=by
 have ht:=(tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num:(1:R)<2)).const_mul CC
 rw[mul_zero] at ht
 filter_upwards [ht.eventually (gt_mem_nhds (by norm_num:(0:R)<1))] with j hj
 rw[<-Mu,DF (by positivity),oM] at hj
 simpa[stp] using hj.le
lemma step_small(CC:R)(k:N):∀ᶠ j:N in FT,CC*(stp j:R)^k<=tower j 1:=by
 simpa[tower,stp] using step_lim.eventually (power_small CC k)
def rate (j a:N)(b c:Z):R:=
 tower j a*(stp j:R)^b*(j:R)^c
lemma rate_pos{j:N}(J:0<j)(a:N)(b c:Z):0<rate j a b c:=by
 have:=twPos j a
 have:=step_pos j
 unfold rate
 positivity
lemma rate_add{j:N}(J:0<j)(a d:N)(b c f g:Z):
  rate j (a+d) (b+f) (c+g)=rate j a b c*rate j d f g:=by
 have hs:=step_pos j
 rw[rate,rate,rate,twAdd,cM,zpow_add₀ (by positivity),zpow_add₀ (by positivity)]
 ring
lemma rate_pow(j a:N)(b c:Z)(n:N):
  (rate j a b c)^n=rate j (a*n) (b*n) (c*n):=by
 rw[rate,rate,twMul,cp,MP,MP,
  zpow_mul,zpow_mul,zC,zC]
end
section
open Real Finset Filter Chebyshev
lemma theta_quarter:∀ᶠ n:N in FT,(n:R)/4<=ct n:=by
 have hl:=(isLittleO_log_rpow_atTop (by norm_num:(0:R)<1/2)).bound (by norm_num:(0:R)<1/16)
 filter_upwards [Fe (16:N),tT.eventually hl] with n hn h
 have D:(16:R)<=n:=by exact_mod_cast hn
 have B:(1:R)<=n:=by linarith
 have A:(0:R)<n:=by linarith
 change ‖log (n:R)‖<=1/16*‖(n:R)^((1:R)/2)‖ at h
 rw[<-rs,rn (lN B),
  rn (SN _)] at h
 have E:log ((n:R)+1)<=log 2+log n:=by
  rw[<-lM (by norm_num) A.ne']
  exact lL (by positivity) (by linarith)
 have F:√(n:R)<=n:=by
  rw[R.sqrt_le_iff]
  exact⟨A.le,by nlinarith⟩
 refine lT ?_ (theta_ge n)
 nlinarith[Sq A.le,mL h (SN (n:R)),
  ml l9 A,RL]
lemma theta_gap:∀ᶠ n:N in FT,(n:R)<=ct (16*n:N)-ct n:=by
 have ht:ft (fun n:N=>16*n) FT FT:=
  Ft (f:=id) (fun n=>Le n (by decide)) tendsto_id
 filter_upwards [ht.eventually theta_quarter] with n h
 have A:=theta_le_log4_mul_x (cN n)
 rw[show log 4=2*log 2 by
  rw[show(4:R)=2^2 by norm_num,lP];norm_num] at A
 push_cast at h ⊢
 nlinarith[RL]
lemma bv_growth(B:R):
  ∀ᶠ x:R in FT,∀q:R,0<=q->q^4<=x->q<= √x/(log x)^B:=by
 have h:=(isLittleO_log_rpow_rpow_atTop B (by norm_num:(0:R)<1/4)).bound
  (by norm_num:(0:R)<1)
 filter_upwards [h,fe (1:R)] with x hx hx1
 have A:0<x:=by linarith
 have l:=lp hx1
 rw[rn (by positivity),rn (by positivity),oM] at hx
 intro q _hq hqx
 have Q:q<=x^((1:R)/4):=by
  have p:(x^((1:R)/4))^4=x:=by rw[<-R.rpow_mul_natCast A.le];norm_num
  exact lPL (by decide:4≠0) (by positivity) (hqx.trans_eq p.symm)
 rw[lI (by positivity)]
 refine(mM Q hx (by positivity) (by positivity)).trans_eq ?_
 rw[<-rA A,rs];norm_num
lemma bv_bound :
  ∀ᶠ x:N in FT,∀Q:N,Q^4<=x ->
   (∑q∈Ik 1 Q,thErr x q)<=(x:R)/(log x)^10:=by
 obtain⟨B,_,CC,_,h⟩:=Chebyshev.full_theta 11 (by norm_num)
 have l:ft (fun x:N=>log x) FT FT:=
  R.tendsto_log_atTop.comp tT
 filter_upwards [Fe (3:N),tT.eventually (bv_growth B),
  l.eventually_ge_atTop CC] with x hx g hc
 have X:(3:R)<=x:=by exact_mod_cast hx
 have hl:0<log x:=lp (by linarith)
 intro Q hQ
 refine(h x X Q (g Q (by positivity) (by exact_mod_cast hQ))).trans ?_
 rw[show(11:R)=↑(11:N) by norm_num,rnP]
 field_simp
 nlinarith
end
section
open Real Finset Filter
lemma twGe(j:N){a:N}(ha:0<a):2<=tower j a:=
 Lw (mP (step_pos j) ha).ne' _
lemma excl_bound{A:Fs N}{D B k j:N}(hc:A.card<=k)
  (d:D<=tower j B)(E:∀a∈A,a<=tower j B):
  (below (tower j 1) \ (below (tower j 1) \ excluded A D k)).card <=
   (2*k+B+k*B+k*(k*B))*stp j:=by
 have h:below (tower j 1) \ (below (tower j 1) \ excluded A D k) ⊆ excluded A D k:=by
  intro x hx
  exact by_contra (fun hn=>(Me.mp hx).2 (Me.mpr ⟨(Me.mp hx).1,hn⟩))
 refine((Fc h).trans (exclude_card d E)).trans ?_
 have:2*k<=2*k*stp j:=NR _ (step_pos j)
 calc
  _<=2*k*stp j+stp j*B+k*(stp j*B)+k*(k*(stp j*B)):=by gcongr
  _=_:=by ring
def boxCost (k B:N):=
 exp (distortion k (2*k))*(exp (2*((2*k+B+k*B+k*(k*B):N):R))*80)^k
lemma remained{P:Fs N}{g:N->R}{k j B:N}(J:1<=j)
  (hm:Model P g k (2*k))(hp:P ⊆ below (tower j 1))
  (hc:(below (tower j 1) \ P).card<=(2*k+B+k*B+k*(k*B))*stp j):
  remain g P*(stp j:R)^k<=boxCost k B*(j:R)^k:=by
 have hl:(2:R)<=tower j 1:=by exact_mod_cast twGe j (by decide:0<1)
 have hb:2<= stp j:=Lw (by omega) _
 have e:=euler_sparse ((prime_below _).sub sd) hb hc
 have h:=(hm.remain_upper hl hp).trans (mL
  (pL (euler_pos ((prime_below _).sub sd)).le e k) (eP _).le)
 rw[tower_log,step_log] at h
 apply LMR _ (pP (lp (by norm_num:(1:R)<2)) k)
 unfold boxCost
 simp only[cO,mO,MP] at h ⊢
 linarith
lemma volume_err{U V D z:R}(u:D^2*z<=U)(hv:D^2*z<=V)
  (hz:0<z)(d:0<=D)(hd:D<=V):
  D^2*(U+V+D)*z<=3*U*V:=by
 have A:0<=U:=lT (by positivity) u
 have v:0<=V:=d.trans hd
 linarith[mR u v,mR hv A,
  mL hd (by positivity:0<=D^2*z)]
set_option maxHeartbeats 800000 in
lemma upper_box{k s:N}(hs:HighS k s)(B:N):
  ∀ᶠ j:N in FT,∀(F:Form) (A:Fs N) (D U V:N),A.card<=k ->
   GoodModel F A D k->D<=tower j B->(∀a∈A,a<=tower j B) ->
   tower j (2*s+1)<=U->tower j (2*s+1)<=V ->
   ((F.roughBox (tower j 1) U V).card:R)*(stp j:R)^k <=
    (U:R)*V*(j:R)^(k+1):=by
 filter_upwards [Fe (1:N),step_small 1 k,
  (tT (R:=R)).eventually_ge_atTop (2*boxCost k B+3)] with j hj hpow hcost
 intro F A D U V hc hm hD hA hu hv
 let P:=below (tower j 1) \ excluded A D k
 let z:=tower j 1
 have hz:=twGe j (by decide:0<1)
 have h:Model P F.prob k (2*k):=hm z
 have H:=F.upper hs hz sd h U V
 have p:=remained hj h sd (excl_bound hc hD hA)
 have l:tower j (2*s+1)=(z^s)^2*z:=by
  rw[twAdd,mc 2 s,twMul]
  rw[show tower j s=z^s by simpa[z] using twMul j 1 s]
 have G:(0:R)<z:=by exact_mod_cast twPos _ _
 have hd:z^s<=V:=by
  have S:tower j s<=V:=(twLe j (by omega:s<=2*s+1)).trans hv
  simpa[z,<-twMul] using S
 rw[l] at hu hv
 have u:((↑(z^s:N):R)^2)*(z:R)<=U:=by exact_mod_cast hu
 have v:((↑(z^s:N):R)^2)*(z:R)<=V:=by exact_mod_cast hv
 have E:=volume_err u v G (by positivity) (by exact_mod_cast hd)
 rw[oM] at hpow
 have i:(1:R)<=(j:R)^k:=oP (by exact_mod_cast hj)
 have e:=(mL hpow
  (by positivity:0<=((↑(z^s:N):R)^2)*(↑U+↑V+↑(z^s:N)))).trans E
 rw[PS]
 refine(mR H (by positivity:0<=(stp j:R)^k)).trans ?_
 have hx:2*(remain F.prob P*(stp j:R)^k)+3<=(j:R)^k*j:=by
  nlinarith[mL hcost (by positivity:0<=(j:R)^k)]
 dsimp only[z] at e
 dsimp only[P] at hx
 linarith[mL hx (by positivity:0<=(U:R)*V)]
end
section
open Real Finset Filter Chebyshev
lemma log_upper_tower{a j CC:N}(hc:0<CC):
  log (CC*tower j a:N)<=(CC+(a:R))*(stp j:R):=by
 have hp:(0:R)<tower j a:=cP.mpr (twPos _ _)
 rw[cM,lM (by positivity) hp.ne',tower_log]
 have hs:(1:R)<= stp j:=by exact_mod_cast step_pos j
 have c:=rl (cP.mpr hc:(0:R)<CC)
 nlinarith[mL RL.le (by positivity:0<=(stp j:R)*a)]
lemma log_lower_tower{a j CC:N}(ha:2<=a)(hc:0<CC):
  (stp j:R)<=log (CC*tower j a:N):=by
 have hp:(0:R)<tower j a:=cP.mpr (twPos _ _)
 rw[cM,lM (by positivity) hp.ne',tower_log]
 have A:(2:R)<=a:=by exact_mod_cast ha
 have H:1<=(a:R)*log 2:=by nlinarith[l9]
 nlinarith[Rl CC,mL H (cN (α:=R) (stp j))]
lemma scale_limit{CC a:N}(hc:0<CC)(ha:0<a):
  ft (fun j=>CC*tower j a) FT FT:=
 Ft (fun _=>Le _ hc) (tower_lim ha)
lemma scale_err_one{a CC:N}(ha:2<=a)(hc:0<CC):
  ∀ᶠ j:N in FT,∀Q:N,Q^4<=CC*tower j a ->
   (∑q∈Ik 1 Q,thErr (CC*tower j a:N) q)*(stp j:R)^10 <=
    CC*(tower j a:R):=by
 filter_upwards [(scale_limit hc (by omega:0<a)).eventually bv_bound] with j h
 intro Q hQ
 have hs:0<(stp j:R):=cP.mpr (step_pos j)
 have hl:=log_lower_tower (j:=j) ha hc
 have hb:=(lI (pP (hs.trans_le hl) _)).mp (h Q hQ)
 conv at hb => rhs;rw[cM]
 exact(mL (pL hs.le hl 10)
  (sN (fun q _=>mTN _ q))).trans hb
def errors (CC j a q:N):=
 apErr (CC*tower j a) (16*(CC*tower j a)) q
lemma errors_pos(CC j a q:N):0<=errors CC j a q:=apErr_pos _ _ _
lemma scale_err{a CC:N}(ha:2<=a)(hc:0<CC):
  ∀ᶠ j:N in FT,∀Q:N,Q^4<=CC*tower j a ->
   (∑q∈Ik 1 Q,errors CC j a q)*(stp j:R)^10 <=
    (17*CC:R)*tower j a:=by
 filter_upwards [scale_err_one ha hc,scale_err_one ha (show 0<16*CC by positivity)] with j h h'
 intro Q hQ
 have ht:Q^4<=16*CC*tower j a:=by rw[ma];omega
 dsimp only[errors,apErr]
 simp only[<-ma (16:N) CC,fs,aMM]
 have hb:=h' Q ht
 conv at hb => rhs;rw[cM,Nc]
 linarith[h Q hQ]
def starts (CC j a h w r z:N):=
 apSet h w r (CC*tower j a) (16*(CC*tower j a)) (tower j z)
set_option maxHeartbeats 800000 in
lemma scale_lower{s a z CC:N}(hs:LowS s)(ha:0<a)(hz:0<z)(hc:0<CC):
  ∀ᶠ j:N in FT,∀h w r:N,0<h->0<w->2∣w->(NC r) w ->
   (h*r+1).Coprime w ->
  (tower j a:R)<=(h*w:N)*(j:R) *
    (((starts CC j a h w r z).card:R)*(stp j:R)^2 +
     (∑d∈Ik 1 (tower j z^s),errors CC j a (h*w*d))*(stp j:R)):=by
 let RR:R:=2*betaK 1 2*z
 let K:R:=16*CC+a
 filter_upwards [(scale_limit hc ha).eventually theta_gap,
  (tT (R:=R)).eventually_ge_atTop (RR*K)] with j hgap hj
 intro h w r hh hw he hr ht
 let lo:=CC*tower j a
 let i:=16*lo
 let b:=h*w
 let P:=starts CC j a h w r z
 let E:=∑d∈Ik 1 (tower j z^s),errors CC j a (b*d)
 have e:0<=E:=sN (fun _ _=>errors_pos _ _ _ _)
 have hk:0<betaK 1 2:=by linarith[betaK_one (k:=1) (CC:=2) (by norm_num)]
 have l:0<log (tower j z):=lp (by exact_mod_cast twGe j hz)
 have hb:0<((φ b):R):=cP.mpr (TP.mpr (mP hh hw))
 have hL:=ap_lower hs hh hw he hr ht (show lo<=i by unfold i;omega) (twGe j hz)
 change(ct i-ct lo)/(φ b)/(2*betaK 1 2*log (tower j z)) <=
   (P.card:R)*log i+E at hL
 rw[di (by positivity),di hb] at hL
 have H:(tower j a:R)<=lo:=by exact_mod_cast Le (tower j a) hc
 have S:0<(stp j:R):=cP.mpr (step_pos j)
 have G:(1:R)<=K:=by unfold K;have D:(1:R)<=a:=(by exact_mod_cast ha);linarith
 have I:log i<=K*(stp j:R):=by
  unfold i lo K
  rw[<-ma]
  simpa using log_upper_tower (a:=a) (j:=j) (CC:=16*CC) (by positivity)
 have F:log (tower j z)<=z*(stp j:R):=by
  rw[tower_log]
  nlinarith[mL RL.le (by positivity:0<=(stp j:R)*z)]
 have J:0<RR:=by unfold RR;positivity
 have t:2*betaK 1 2*log (tower j z)<=RR*stp j:=by
  unfold RR
  rw[ma (2*betaK 1 2)]
  gcongr
 have p:(P.card:R)*log i+E<=K*((P.card:R)*stp j+E):=by
  nlinarith[mL I (cN (α:=R) P.card)]
 have T:((φ b):R)<=b:=by exact_mod_cast N.totient_le b
 have B:0<K:=by linarith
 have A:=Rl i
 calc
  _<=((P.card:R)*log i+E)*(2*betaK 1 2*log (tower j z))*(φ b):=
   H.trans (hgap.trans hL)
  _<=(K*((P.card:R)*stp j+E))*(RR*stp j)*b:=by gcongr
  _=(b:R)*(RR*K)*((P.card:R)*(stp j:R)^2+E*stp j):=by ring
  _<=(b:R)*(j:R)*((P.card:R)*(stp j:R)^2+E*stp j):=by gcongr
end
section
open Real Finset Filter
lemma sum_fib_bound{α β:Type} [DE β]{s:Fs α}{t:Fs β}
  {f:α->β}{g:β->R}{k:N}(hp:∀y,0<=g y)
  (hm:∀x∈s,f x∈t)(hk:∀y∈t,(s.filter fun x=>f x=y).card<=k):
  (∑x∈s,g (f x))<=k * ∑y∈t,g y:=by
 rw[<-sum_fiberwise_of_maps_to hm,mS]
 refine sL fun y hy=>?_
 calc
  _ = ∑_x∈s with f _x=y,g y:=sC rfl fun x h=>by rw[(mF.mp h).2]
  _<= _:=by
   rw[SC,nM]
   exact mR (cL.mpr (hk y hy)) (hp y)
lemma sum_moduli{P:Fs N}{b r:N->N}{M Q K:N}{g:N->R}
  (hr:∀n∈P,(r n).Prime)(hb:∀n∈P,0<b n∧r n∣b n∧b n*M<=Q)
  (i:SI r P)(I:Q<=2^K)(hp:∀q,0<=g q):
  (∑n∈P,∑d∈Ik 1 M,g (b n*d))<=K * ∑q∈Ik 1 Q,g q:=by
 let f:=fun x:N × N=>b x.1*x.2
 rw[<-sum_product' (f:=fun n d=>g (b n*d))]
 refine sum_fib_bound (f:=f) hp ?_ ?_
 · rintro⟨n,d⟩ h
   obtain⟨hn,hd⟩:=FM.mp h
   obtain⟨E,F⟩:=mcI.mp hd
   exact mcI.mpr ⟨mP (hb n hn).1 E,(Mt _ F).trans (hb n hn).2.2⟩
 · intro q hq
   obtain⟨B,G⟩:=mcI.mp hq
   refine lT ?_ (card_power B (G.trans I))
   apply FO (fun x=>r x.1)
   · rintro⟨n,d⟩ hx
     obtain⟨h,A⟩:=mF.mp hx
     have hn:=(FM.mp h).1
     exact mf.mpr ⟨hr n hn,
      ((hb n hn).2.1.trans (DR (b n) d)).trans (dvd_of_eq A),nG B⟩
   · rintro⟨n,d⟩ hn ⟨n',d'⟩ hn' heq
     obtain⟨h,A⟩:=mF.mp hn
     obtain⟨J,H⟩:=mF.mp hn'
     have D:=(FM.mp h).1
     have e:n=n':=i D (FM.mp J).1 heq
     subst n'
     exact Pe rfl (EL (hb n D).1 (A.trans H.symm))
lemma err_total{a CC K:N}(ha:2<=a)(hc:0<CC)(k:K*4<=a):
  ∀ᶠ j:N in FT,∀(P:Fs N) (b r:N->N) (M:N),(∀n∈P,(r n).Prime) ->
   (∀n∈P,0<b n∧r n∣b n∧b n*M<=tower j K)->SI r P ->
   (∑n∈P,∑d∈Ik 1 M,errors CC j a (b n*d))*(stp j:R)^9 <=
    17*CC*K*(tower j a:R):=by
 filter_upwards [scale_err ha hc] with j h
 intro P b r M hr hb hi
 have H:=h (tower j K) ((twMul j K 4).symm.le.trans
  ((twLe j k).trans (Le _ hc)))
 have hm:=sum_moduli hr hb hi (show tower j K<=2^(stp j*K) from lr) (errors_pos CC j a)
 rw[cM] at hm
 refine(mR hm (by positivity:0<=(stp j:R)^9)).trans ?_
 linarith[mL H (cN (α:=R) K)]
lemma absorb(CC D:R)(c:0<=CC)(k:N):
  ∀ᶠ j:N in FT,∀T H E:R,0<=H->0<=E ->
  T<=CC*(j:R)^k*(H+E*(stp j:R)^3) ->
  E*(stp j:R)^9<=D*T->T<=(j:R)^(k+1)*H:=by
 filter_upwards [power_small (2*CC*D) k,(tT (R:=R)).eventually_ge_atTop
  (2*CC)] with j h hc
 intro T H E hH hE ht he
 have hs:(1:R)<= stp j:=by exact_mod_cast step_pos j
 have s:0<(stp j:R):=by linarith
 by_cases A:T<=0
 · exact A.trans (by positivity)
 have B:2*CC*(j:R)^k*D<=(stp j:R)^6:=by
  rw[MRC]
  exact h.trans (LW hs (by decide))
 have F:2*CC*(j:R)^k*(E*(stp j:R)^3)<=T:=by
  apply LMR _ (pP s 6)
  linarith[mL he (by positivity:0<=2*CC*(j:R)^k),
   mR B (not_le.mp A).le]
 rw[PS]
 linarith[mR hc (by positivity:0<=(j:R)^k*H)]
end
section
open Real Finset Filter
structure Modulus(w:N):Prop where
 pos:0<w
 even:2∣w
 good:NC 3 w
def marker(u:N):=2*u+1
lemma marker_inj:FI marker:=by intro u v h;unfold marker at h;omega
lemma Rough.mul{z m n:N}(hm:Rough z m)(hn:Rough z n):Rough z (m*n):=
 fun p hp h=>(hp.dvd_mul.mp h).elim (hm p hp) (hn p hp)
lemma Rough.of_prime{z p:N}(hp:p.Prime)(hz:z<=p):Rough z p:=by
 intro q hq hd
 rwa [<-(hp.dvd_iff_eq hq.ne_one).mp hd]
lemma Rough.of_dvd{z m n:N}(h:Rough z n)(hd:m∣n):Rough z m:=
 fun p hp hm=>h p hp (hm.trans hd)
lemma Rough.ge{z n:N}(h:Rough z n)(hn:1<n):z<=n:=by
 obtain⟨p,hp,hd⟩:=eD hn.ne'
 exact(h p hp hd).trans (LD (by omega) hd)
lemma Rough.down{z z' n:N}(h:Rough z n)(hz:z'<=z):Rough z' n:=
 fun p hp hd=>hz.trans (h p hp hd)
lemma Rough.coprime_smaller{z n m:N}(h:Rough z n)(hm:0< m)(hx:m<z):
  (NC n) m:=by
 by_contra hh
 obtain⟨p,hp,hn,hd⟩:=N.Prime.not_coprime_iff_dvd.mp hh
 exact hx.not_ge ((h p hp hn).trans (LD hm hd))
def left (w j y z:N):=starts 2 j y 2 w 1 z
open scoped Classical
def right (j x z:N):=
 (rg (257*tower j x)).filter (fun n=>tower j x<=n∧Rough (tower j z) n)
def linked(u n:N):=(2*marker u*n+1).Prime
def nbr (NN:Fs N)(u:N):=NN.filter (linked u)
def edges (P NN:Fs N):=∑u∈P,(nbr NN u).card
lemma left_mem{w j y z u:N}(U:u∈left w j y z):
  (marker u).Prime∧u ≡ 1 [MOD w]∧tower j y<=u ∧
   u<16*tower j y∧Rough (tower j z) u:=by
 obtain⟨_,hp,hr,l,H,r⟩:=mF.mp U
 exact⟨hp,hr,by omega,by omega,r⟩
lemma start_nbr{w j y z u x t:N}(U:u∈left w j y z):
  starts 64 j (y+x) (2*marker u) 2 1 t ⊆ nbr (right j x t) u:=by
 intro n hn
 obtain⟨_,hp,_,l,H,r⟩:=mF.mp hn
 obtain⟨_,_,D,E,_⟩:=left_mem U
 rw[twAdd] at l H
 have Y:=twPos j y
 have X:=twPos j x
 have m:2*tower j y<= marker u∧marker u<=32*tower j y:=by unfold marker;omega
 have B:tower j x<=n:=by
  by_contra! hh
  nlinarith[NM m.2 hh.le]
 have A:n<257*tower j x:=by
  by_contra! hh
  nlinarith[NM m.1 hh]
 exact mF.mpr ⟨mF.mpr ⟨MR.mpr A,B,r⟩,hp⟩
lemma first_lower{s w y z:N}(hs:LowS s)(hw:Modulus w)(hz:0<z)
  (hy:(1+z*s)*4<=y):
  ∀ᶠ j:N in FT,(tower j y:R)<=(j:R)^2*((left w j y z).card*(stp j:R)^2):=by
 let K:=1+z*s
 have Y:2<=y:=by omega
 have W:=hw.pos
 filter_upwards [scale_lower hs (by omega:0<y) hz (by decide:0<2),
  err_total Y (by decide:0<2) hy,
  absorb ((2*w:N):R) (17*(2:N)*K) (by positivity) 1,
  (tower_lim (by decide:0<1)).eventually_ge_atTop (2*w)] with j hl he ha hW
 let M:=tower j z^s
 let E:=∑d∈Ik 1 M,errors 2 j y (2*w*d)
 have B:0<=E:=sN (fun _ _=>errors_pos _ _ _ _)
 have e:E*(stp j:R)^9<=17*(2:N)*K*(tower j y:R):=by
  have hm:2*w*M<=tower j K:=by
   rw[show tower j K=tower j 1*M by simp only[K,M,twAdd,twMul]]
   exact mu _ hW
  simpa only[Sn] using he ({1}:Fs N) (fun _=>2*w) (fun _=>2) M
   (fun _ _=>PT)
   (fun _ _=>⟨by positivity,DR _ _,hm⟩) (by simp[SI])
 have A:=hl 2 w 1 (by decide) hw.pos hw.even (by simp) hw.good
 refine ha _ _ E (by positivity) B (A.trans ?_) e
 rw[pow_one]
 have S:(1:R)<= stp j:=by exact_mod_cast step_pos j
 change _*(_+E*(stp j:R))<= _
 gcongr
 · exact Subset.rfl
 exact LW S (by decide:3≠0)
end
section
open Real Finset Filter
lemma slope_pair{w j y z u:N}(U:u∈left w j y z):
  0<2*marker u∧2*marker u*2<=128*tower j y∧(2*marker u*1+1).Coprime 2:=by
 have h:=(left_mem U).2.2.2.1
 refine⟨by unfold marker;omega,by unfold marker;omega,?_⟩
 rw[mO,Nco]
 simp
set_option maxHeartbeats 800000 in
lemma edge_lower{s w y z x t:N}(hs:LowS s)(hw:Modulus w)(hz:0<z)(ht:0<t)
  (hy:(1+z*s)*4<=y)(hx:(1+y+t*s)*4<=y+x):
  ∀ᶠ j:N in FT,(tower j (y+x):R) <=
   (j:R)^4*(edges (left w j y z) (right j x t)*(stp j:R)^4):=by
 let K:=1+y+t*s
 let a:=y+x
 have ha:2<=a:=by unfold a;omega
 filter_upwards [first_lower hs hw hz hy,
  scale_lower hs (by omega:0<a) ht (by decide:0<64),
  err_total ha (by decide:0<64) hx,
  absorb 128 (17*(64:N)*K) (by norm_num) 3,
  (tower_lim (by decide:0<1)).eventually_ge_atTop 128] with j hp hl he ha' h128
 let P:=left w j y z
 let NN:=right j x t
 let M:=tower j t^s
 let B (u:N):=2*marker u*2
 let E (u:N):=∑d∈Ik 1 M,errors 64 j a (B u*d)
 have e (u:N):0<=E u:=sN fun _ _=>errors_pos _ _ _ _
 have D:(∑u∈P,E u)*(stp j:R)^9<=17*(64:N)*K*(tower j a:R):=by
  refine he P B marker M (fun _ U=>(left_mem U).1) ?_ marker_inj.injOn
  intro u U
  obtain⟨A,h₂,_⟩:=slope_pair U
  refine⟨mP A (by decide),dv (Dv _ _) _,?_⟩
  rw[twAdd,twAdd,twMul]
  exact mu M (h₂.trans (mu _ h128))
 have H (u:N) (U:u∈P):(tower j a:R) <=
   (128*tower j y:R)*j*(((nbr NN u).card:R)*(stp j:R)^2+E u*stp j):=by
  obtain⟨A,h₂,F⟩:=slope_pair U
  have hb:(↑(2*marker u*2:N):R)<=128*(tower j y:R):=by exact_mod_cast h₂
  have hn:starts 64 j a (2*marker u) 2 1 t ⊆ nbr NN u:=start_nbr U
  have G:=e u
  refine(hl _ _ _ A (by decide) (dvd_refl 2) (by simp) F).trans ?_
  change _*(_+E u*stp j)<= _
  gcongr
 have U:=sL H
 rw[SC,nM,<-mS,fs,<-sM,<-sM,<-cs] at U
 refine ha' _ _ _ (by positivity) (sN fun u _=>e u) ?_ D
 have Y:=twPos j y
 apply LML _ (cP.mpr Y:(0:R)<tower j y)
 have A:=mR hp (cN (α:=R) (tower j a))
 have h₂:=mL U (by positivity:0<=(j:R)^2*(stp j:R)^2)
 change(tower j y:R)*tower j a<=(tower j y:R) *
  (128*j^3*((edges P NN:R)*(stp j:R)^4+(∑u∈P,E u)*(stp j:R)^3))
 unfold edges
 change(tower j y:R)<=(j:R)^2*(P.card*(stp j:R)^2) at hp
 dsimp only[P,NN,a] at A h₂ ⊢
 linarith
end
section
open Real Finset Filter
open scoped Classical
def Form.partialSet (F:Form)(z L U:N):=
 (rg U).filter (fun n=>∃a b,n=a*b∧L<=a∧L<=b∧Rough z (F.val a b))
def strip (A:Fs N)(z U:N):=
 (rg U).filter (fun n=>Rough z ((linear A).val n 0))
lemma strip_box(A:Fs N)(z U:N):
  (linear A).roughBox z U U=strip A z U ×ˢ rg U:=by
 ext ⟨n,m⟩
 rw[Form.roughBox,strip,mF,FM,mF,mem_box,MR,MR]
 change(n<U∧m<U)∧Rough z ((linear A).val n 0)↔ _
 tauto
lemma count_strip{k s:N}(hs:HighS k s)(B:N):
  ∀ᶠ j:N in FT,∀(A:Fs N) (U:N),A.card+1=k ->
   (∀a∈A,0<a∧a<=tower j B)->tower j (2*s+1)<=U ->
   ((strip A (tower j 1) U).card:R)*(stp j:R)^k<=U*(j:R)^(k+1):=by
 filter_upwards [upper_box hs B] with j h
 intro A U he D hu
 subst k
 have hn:=h (linear A) A 1 U U (by omega) (linear_model fun a ha=>(D a ha).1)
  (twPos _ _) (fun a ha=>(D a ha).2) hu hu
 rw[strip_box,ca,FR,cM] at hn
 apply LML _ (cP.mpr ((twPos _ _).trans_le hu):(0:R)<U)
 linarith
lemma cover_dyads(F:Form){NN L z:N}(hL:0<L):
  F.partialSet z L (2^NN) ⊆
   ((rg NN).filter fun i=>L<=2^(i+1)∧L<=2^(NN-i)).biUnion
    (fun i=>(F.roughBox z (2^(i+1)) (2^(NN-i))).image fun u=>u.1*u.2):=by
 intro n hn
 obtain⟨h,a,b,rfl,ha,hb,hr⟩:=mF.mp hn
 have D:=MR.mp h
 let i:=Nl 2 a
 have B:=hL.trans_le ha
 have G:=hL.trans_le hb
 have I:i<NN:=N.log_lt_of_lt_pow B.ne' ((NR a G).trans_lt D)
 have A:a<2^(i+1):=ns (by decide) a
 have E:b<2^(NN-i):=by
  apply N.lt_of_mul_lt_mul_left (a:=2^i)
  rw[<-pA,N.add_sub_of_le I.le]
  exact(mu b (pS 2 B.ne')).trans_lt D
 refine Fm.mpr ⟨i,mF.mpr ⟨MR.mpr I,ha.trans A.le,hb.trans E.le⟩,?_⟩
 exact mi.mpr ⟨(a,b),mF.mpr ⟨mem_box.mpr ⟨A,E⟩,hr⟩,rfl⟩
set_option maxHeartbeats 600000 in
lemma count_partial{k s:N}(hs:HighS k s)(B:N):
  ∀ᶠ j:N in FT,∀(F:Form) (A:Fs N) (D NN L:N),A.card<=k ->
   GoodModel F A D k->D<=tower j B->(∀a∈A,a<=tower j B) ->
   tower j (2*s+1)<=L ->
   ((F.partialSet (tower j 1) L (2^NN)).card:R)*(stp j:R)^k <=
    NN*2^(NN+1)*(j:R)^(k+1):=by
 filter_upwards [upper_box hs B] with j h
 intro F A D NN L hc hm hd ha hl
 let I:=(rg NN).filter fun i=>L<=2^(i+1)∧L<=2^(NN-i)
 let S (i:N):=(F.roughBox (tower j 1) (2^(i+1)) (2^(NN-i))).image fun u=>u.1*u.2
 have hv (i:N) (E:i∈I):((S i).card:R)*(stp j:R)^k<=2^(NN+1)*(j:R)^(k+1):=by
  obtain⟨E,U,hv⟩:=mF.mp E
  have G:=h F A D _ _ hc hm hd ha (hl.trans U) (hl.trans hv)
  rw[<-cM,<-pA,show i+1+(NN-i)=NN+1 by have:=MR.mp E;omega] at G
  push_cast at G
  refine lT ?_ G
  exact mR (cL.mpr CE) (by positivity)
 have H:(F.partialSet (tower j 1) L (2^NN)).card<=∑i∈I,(S i).card:=
  (Fc (cover_dyads F ((twPos _ _).trans_le hl))).trans fl
 refine(mR (cL.mpr H) (by positivity:0<=(stp j:R)^k)).trans ?_
 rw[cs,sM]
 refine(sL hv).trans ?_
 rw[SC,nM,ma (NN:R)]
 exact mR (cL.mpr ((cl _ _).trans (FR _).le))
  (by positivity)
end
section
open Real Finset Filter
def width(j a:N):=512*tower j a
lemma width_exp(j a:N):width j a=2^(9+stp j*a):=by
 rw[pA];rfl
def SmSl(j B L:N)(A:Fs N):=
 A.card<=L+1 ∧ ∀a∈A,0<a∧a<=tower j B
structure Bounds(j a B ZZ L:N):Prop where
 whole:∀A,SmSl j B L A ->
  ((strip A (tower j 1) (width j a)).card:R)*(stp j:R)^(A.card+1)
   <=tower j a*(j:R)^(L+6)
 part:∀A,SmSl j B L A ->
  ∀D e,0<D->D<=tower j B->e=0∨2∈A ->
  (((mixed A D e).partialSet (tower j 1) (tower j ZZ) (width j a)).card:R)
   * (stp j:R)^(A.card+2)<=tower j a*(j:R)^(L+6)
set_option maxHeartbeats 900000 in
lemma bounds_exist(L:N):
  ∃ZZ:N,0<ZZ ∧ ∀B a,ZZ<=a->∀ᶠ j:N in FT,Bounds j a B ZZ L:=by
 choose s hs using high_exists
 let I:=rg (L+5)
 let ZZ:=2*I.sup s+1
 refine⟨ZZ,by unfold ZZ;omega,?_⟩
 intro B a ha
 have hw:=(eF I).mpr (fun k _=>count_strip (hs k) B)
 have hp:=(eF I).mpr (fun k _=>count_partial (hs k) B)
 filter_upwards [hw,hp,Fe (1024*(9+a):N)] with j hw hp hj
 have G:(1024:R)*(9+a)<=j:=by exact_mod_cast hj
 have E:(1:R)<=j:=by linarith[cN (α:=R) a]
 have z (k:N) (hk:k∈I):tower j (2*s k+1)<=tower j ZZ:=
  twLe j (ar (Mt 2 (le_sup (f:=s) hk)) _)
 have p (k:N) (hk:k∈I):(j:R)^(k+1)*j<=(j:R)^(L+6):=by
  have:=MR.mp hk
  rw[<-PS]
  exact Po E (by omega)
 constructor
 · intro A hA
   have hk:A.card+1∈I:=MR.mpr (by have:=hA.1;omega)
   have u:tower j (2*s (A.card+1)+1)<=width j a:=
    (z _ hk).trans ((twLe j ha).trans (Le _ (by decide)))
   refine(hw _ hk A _ rfl hA.2 u).trans ?_
   rw[width,cM,Nc]
   calc
    _<=(tower j a:R)*(j^(A.card+1+1)*(j:R)):=by
     have J:(512:R)<=j:=by linarith[cN (α:=R) a]
     linarith[mR J (by positivity:0<=(tower j a:R)*(j:R)^(A.card+1+1))]
    _<= _:=mL (p _ hk) (by positivity)
 · intro A hA D e hd hd' he
   have hk:A.card+3∈I:=MR.mpr (by have:=hA.1;omega)
   let NN:=9+stp j*a
   have u:=hp _ hk (mixed A D e) A D NN _ (by omega)
    (mixed_model (fun _ hx=>(hA.2 _ hx).1) hd he) hd' (fun _ hx=>(hA.2 _ hx).2) (z _ hk)
   rw[width_exp]
   apply LMR _ (cP.mpr (step_pos j):(0:R)<stp j)
   rw[ma,<-PS]
   refine u.trans ?_
   have n:(NN:R)<=(stp j:R)*(9+a):=by
    have F:1<= stp j:=step_pos j
    unfold NN
    exact_mod_cast(by nlinarith:9+stp j*a<= stp j*(9+a))
   have W:(2:R)^(NN+1)=1024*tower j a:=by
    have:(2:N)^(NN+1)=1024*tower j a:=by
     rw[PS,<-width_exp,width]
     ring
    exact_mod_cast this
   rw[W]
   calc
    _<=(stp j:R)*(9+a)*(1024*tower j a)*(j:R)^(A.card+3+1):=by gcongr
    _=(tower j a:R)*((j:R)^(A.card+3+1)*(1024*(9+(a:R))))*stp j:=by ring
    _<=(tower j a:R)*((j:R)^(A.card+3+1)*j)*stp j:=by gcongr
    _<= _:=by gcongr;exact p _ hk
end
section
open Real Finset Filter
def marks(NN p:N):=
 ((rg NN).filter fun n=>p∣n+1).image fun n=>n+1
lemma marks_bound(NN p:N):(marks NN p).card*p<=NN:=by
 have h:(marks NN p).card<=NN/p:=by
  rw[<-Nca]
  exact CE
 exact(mu p h).trans (DS NN p)
lemma mark_mem{n NN p:N}(h:0<n)(hn:n<=NN)(hp:p∣n):
  n∈marks NN p:=by
 refine mi.mpr ⟨n-1,mF.mpr ⟨MR.mpr (by omega),?_⟩,by omega⟩
 rwa [Ns h]
def squareMark(NN z:N):=(Ik z NN).biUnion fun p=>marks NN (p*p)
def commonMark(NN W:N):=(pF W).biUnion fun p=>marks NN p
lemma square_good{n NN z:N}(h:Rough z n)(A:0<n)(hn:n<=NN)
  (hs:n∉squareMark NN z):Sf n:=by
 rw[SQ]
 intro p hp hd
 have B:p∣n:=dMD hd
 exact hs (Fm.mpr ⟨p,mcI.mpr ⟨h p hp B,(LD A B).trans hn⟩,
  mark_mem A hn hd⟩)
lemma common_good{n NN W:N}(w:0<W)(A:0<n)(hn:n<=NN)
  (hc:n∉commonMark NN W):(NC n) W:=by
 by_contra h
 obtain⟨p,hp,B,D⟩:=N.Prime.not_coprime_iff_dvd.mp h
 exact hc (Fm.mpr ⟨p,mf.mpr ⟨hp,D,w.ne'⟩,mark_mem A hn B⟩)
lemma common_count{W z:N}(h:Rough z W)(NN:N):
  (commonMark NN W).card*z<=(pF W).card*NN:=by
 apply(mu z (show(commonMark NN W).card <=
  ∑p∈(pF W),(marks NN p).card from fl)).trans
 rw[sM,<-SM,<-SC]
 refine sL fun p hp=>?_
 exact(Mt _ (h p (pM hp)
  (dM hp))).trans (marks_bound _ _)
lemma tail2{z:N}(hz:2<=z)(NN:N):
  ∑p∈Ik z NN,((p:R)^2)⁻¹<=2/z:=by
 have G:(2:R)<=z:=by exact_mod_cast hz
 have E:0<(z:R)-1:=by linarith
 by_cases h:z<=NN
 · have H (p:N) (hp:z<=p):
     ((p:R)^2)⁻¹<=((p:R)-1)⁻¹-(p:R)⁻¹:=by
    have B:(z:R)<=p:=by exact_mod_cast hp
    have D:0<(p:R)-1:=by linarith
    have P:0<(p:R):=by linarith
    field_simp
    linarith
   suffices ha:∑p∈Ik z NN,((p:R)^2)⁻¹<=((z:R)-1)⁻¹-(NN:R)⁻¹ by
    refine ha.trans ((sLS _ (by positivity)).trans ?_)
    have F:(0:R)<z:=by linarith
    field_simp
    linarith
   induction NN,h using Nle with
   | base => simpa using H z lr
   | succ n hn ih =>
    rw[sT (by omega)]
    have A:=H (n+1) (by omega)
    rw[cA,cO,At] at A
    rw[cA,cO]
    linarith
 · rw[Icc_eq_empty (by omega),sE]
   positivity
lemma square_count{z:N}(hz:2<=z)(NN:N):
  (squareMark NN z).card*z<=2*NN:=by
 have hb:(squareMark NN z).card<=∑p∈Ik z NN,(marks NN (p*p)).card:=fl
 have hx:((squareMark NN z).card:R)<=(NN:R)*(2/z):=by
  refine(cL.mpr hb).trans ?_
  rw[cs]
  refine lT ?_ (mL (tail2 hz NN) (cN _))
  rw[mS]
  refine sL fun p hp=>?_
  have P:0<p:=by have:=(mcI.mp hp).1;omega
  rw[<-dI,lI (by positivity),pow_two]
  exact_mod_cast marks_bound NN (p*p)
 have A:(0:R)<z:=by exact_mod_cast(show 0<z by omega)
 rw[<-Mu,lI A,mc _ (2:R)] at hx
 exact_mod_cast hx
end
section
open Real Finset Filter
open scoped Classical
def Fits(j a ZZ:N)(A:Fs N)(n:N):Prop:=
 1<n∧n<width j a∧Rough (tower j ZZ) n∧Rough (tower j 1) ((linear A).val n 0)
def Safe(E:N)(A:Fs N)(n F G:N):Prop:=
 Sf n∧(NC n) F ∧ ∀d∈(dvs G),∀e:N,e<=E->(e=0∨2∈A) ->
  ∀u:N,1<u->u∣n->(d*u*marker n^e+1).Prime->u=n∧(e=0->d∈A)
def extra (j a ZZ E:N)(A:Fs N)(d:N):=
 (if d∈A then ∅ else strip (insert d A) (tower j 1) (width j a)) ∪
  ((rg (E+1)).filter fun e=>e=0∨2∈A).biUnion
  (fun e=>(mixed A d e).partialSet (tower j 1) (tower j ZZ) (width j a))
def reject (j a ZZ E:N)(A:Fs N)(F G:N):=
 squareMark (width j a) (tower j ZZ) ∪ commonMark (width j a) F ∪
  (dvs G).biUnion (extra j a ZZ E A)
lemma full_mem{n d j a:N}{A:Fs N}(hn:n<width j a)
  (hr:Rough (tower j 1) ((linear A).val n 0))(hd:d∉A)
  (hq:Rough (tower j 1) (d*n+1)):
  n∈strip (insert d A) (tower j 1) (width j a):=by
 refine mF.mpr ⟨MR.mpr hn,?_⟩
 change Rough _ (n * ∏a∈insert d A,(a*n+1))
 rw[pI hd,mLC]
 exact hq.mul hr
lemma safe_of_avoid{j a ZZ E n F G:N}{A:Fs N}
  (hz:0<ZZ)(f:0<F)(h:Fits j a ZZ A n)(hr:n∉reject j a ZZ E A F G):
  Safe E A n F G:=by
 obtain⟨hn,B,r,hL⟩:=h
 simp only[reject,MU,not_or] at hr
 have D:=lTT Nz hn
 refine⟨square_good r D B.le hr.1.1,common_good f D B.le hr.1.2,?_⟩
 intro d hd e he H u hu hud hq
 have hm:n∉extra j a ZZ E A d:=fun K=>hr.2 (Fm.mpr ⟨d,hd,K⟩)
 have U:=(r.of_dvd hud).ge hu
 have hp:0<d:=pD hd
 have m:0< marker n:=by unfold marker;omega
 have q:Rough (tower j 1) (d*u*marker n^e+1):=Rough.of_prime hq
  ((twLe j hz).trans (U.trans (((Le u hp).trans
   (NR _ (pP m e))).trans (NS _))))
 by_cases I:u=n
 · subst u
   refine⟨rfl,?_⟩
   rintro rfl
   by_contra hdn
   apply hm
   refine mem_union_left _ ?_
   rw[iN hdn]
   exact full_mem B hL hdn (by simpa using q)
 · exfalso
   obtain⟨v,hv⟩:=hud
   have V:1<v:=by
    have:v≠0:=fun hv0=>D.ne' (by simpa[hv0] using hv)
    have:v≠1:=fun hv1=>I (by simpa[hv1] using hv.symm)
    omega
   have J:=(r.of_dvd (DMD (show u*v∣n from dvd_of_eq hv.symm))).ge V
   apply hm
   refine mem_union_right _ (Fm.mpr ⟨e,mF.mpr ⟨MR.mpr (by omega),H⟩,
    mF.mpr ⟨MR.mpr B,u,v,hv,U,J,?_⟩⟩)
   have Q:(mixed A d e).val u v=(linear A).val n 0*(d*u*marker n^e+1):=by
    simp only[mixed,linear,marker,hv]
    ring
   rw[Q]
   exact hL.mul q
end
section
open Real Finset Filter
lemma union_cost{α:Type} [DE α]{s t:Fs α}{b x y:R}
  (hb:0<=b)(hs:s.card*b<=x)(ht:t.card*b<=y):(s ∪ t).card*b<=x+y:=by
 refine(mR (cL.mpr (FL s t)) hb).trans ?_
 rw[cA,aMM]
 exact aL hs ht
lemma unions_cost{α β:Type} [DE β]{s:Fs α}{f:α->Fs β}{b x:R}
  (hb:0<=b)(h:∀i∈s,(f i).card*b<=x):
  (s.biUnion f).card*b<= s.card*x:=by
 refine(mR (cL.mpr fl) hb).trans ?_
 rw[cs,sM,<-nM,<-SC]
 exact sL h
lemma Bounds.extra_cost{j a B ZZ L E d:N}{A:Fs N}
  (h:Bounds j a B ZZ L)(G:SmSl j B L A)(hc:A.card<=L)
  (hd:0<d)(F:d<=tower j B):
  ((extra j a ZZ E A d).card:R)*(stp j:R)^(A.card+2) <=
   (E+2:R)*(tower j a*(j:R)^(L+6)):=by
 let T:=tower j a*(j:R)^(L+6)
 have H:0<=T:=by unfold T;positivity
 refine lT (union_cost (x:=T) (y:=((E:R)+1)*T) (by positivity) ?_ ?_) (by unfold T;linarith)
 · by_cases D:d∈A
   · rw[iP D,card_empty,cZ,zero_mul];exact H
   rw[iN D]
   have ha:SmSl j B L (insert d A):=by
    refine⟨by rw[cm D];omega,?_⟩
    intro x hx
    rcases MI.mp hx with rfl|hx
    · exact⟨hd,F⟩
    exact G.2 x hx
   simpa only[cm D] using h.whole _ ha
 · refine(unions_cost (x:=T) (by positivity) ?_).trans ?_
   · intro e he
     exact h.part _ G d e hd F (mF.mp he).2
   · apply mR _ H
     exact_mod_cast(cl _ _).trans (FR _).le
lemma small_sparse(L B:N):
  ∀ᶠ j:N in FT,∀a ZZ k F:N,0<ZZ->k<=L->Rough (tower j ZZ) F->F<=tower j B ->
  ((squareMark (width j a) (tower j ZZ) ∪ commonMark (width j a) F).card:R) *
   (stp j:R)^(k+2)<=tower j a:=by
 filter_upwards [step_small (512*(2+(B:R))) (L+3)] with j h
 intro a ZZ k F hz hk hr hf
 let NN:=width j a
 let z:=tower j ZZ
 let S:=squareMark NN z ∪ commonMark NN F
 have A:1<= stp j:=step_pos j
 have u:S.card*z<=((2+B)*stp j)*NN:=by
  refine(mu z (FL _ _)).trans ?_
  rw[aMM]
  refine(na (square_count (twGe j hz) NN) (common_count hr NN)).trans ?_
  rw[<-aMM]
  exact mu _ (by nlinarith[card_power' (show F<=2^(stp j*B) from hf)])
 have H:512*(2+B)*stp j^(L+3)<=z:=
  (show 512*(2+B)*stp j^(L+3)<=tower j 1 by exact_mod_cast h).trans (twLe j hz)
 suffices S.card*stp j^(k+2)<=tower j a by exact_mod_cast this
 apply N.le_of_mul_le_mul_left _ (show 0<z from twPos _ _)
 calc
  _=S.card*z*stp j^(k+2):=by ring
  _<=((2+B)*stp j)*NN*stp j^(L+2):=by gcongr
  _=tower j a*(512*(2+B)*stp j^(L+3)):=by unfold NN width;ring
  _<= _:=by rw[mc z];exact Mt _ H
lemma reject_cost(B L K E:N):
  ∀ᶠ j:N in FT,∀a ZZ A F G,Bounds j a B ZZ L->0<ZZ ->
   SmSl j B L A->A.card<=L->Rough (tower j ZZ) F->F<=tower j B ->
   G<=tower j B->(dvs G).card<=K ->
   ((reject j a ZZ E A F G).card:R)*(stp j:R)^(A.card+2)<=tower j a*(j:R)^(L+7):=by
 filter_upwards [small_sparse L B,Fe (1+K*(E+2))] with j hs hj
 intro a ZZ A F G h hz hA hc hr hf hg hk
 have D:(1:R)<=j:=by exact_mod_cast(show 1<=j by omega)
 have hq:(1:R)+(dvs G).card*(E+2:R)<=j:=by
  exact_mod_cast(Nad (mu _ hk) 1).trans hj
 let T:=tower j a*(j:R)^(L+6)
 have H:(tower j a:R)<=T:=
  lMR (by positivity) (oP D)
 have t:=(cN (α:=R) (tower j a)).trans H
 have U:=unions_cost (s:=(dvs G)) (f:=extra j a ZZ E A)
  (by positivity:0<=(stp j:R)^(A.card+2)) (x:=((E:R)+2)*T)
  (fun d hd=>h.extra_cost hA hc (pD hd)
   ((LD (pZ (Nme.mp hd).2) (ND hd)).trans hg))
 refine(union_cost (by positivity) (hs a ZZ _ F hz hc hr hf) U).trans ?_
 change _<=(tower j a:R)*(j:R)^(L+6+1)
 rw[PS,<-ma (tower j a:R)]
 change _<=T*j
 linarith[mR hq t]
end
section
open Finset Function
open scoped Classical
section
variable {m:N}{U:Fs N}
def swapAt(i:FF m):((FF m->U) × U) ≃ ((FF m->U) × U) where
 toFun p:=(uu p.1 i p.2,p.1 i)
 invFun p:=(uu p.1 i p.2,p.1 i)
 left_inv:=by rintro⟨r,x⟩;simp
 right_inv:=by rintro⟨r,x⟩;simp
def offenders (bad:FF m->(FF m->U)->Prop):=
 Fu.filter fun r=>∃i,bad i r
def Rare(bad:FF m->(FF m->U)->Prop)(T:R):Prop:=
 ∀i r,((Fu.filter fun x:U=>bad i (uu r i x)).card:R)<=T
lemma Rare.card{bad:FF m->(FF m->U)->Prop}{T:R}(h:Rare bad T):
  ((offenders bad).card:R)*U.card<= m*((U.card:R)^m*T):=by
 have I (i:FF m):
   ((Fu.filter (bad i)).card:R)*U.card<=(U.card:R)^m*T:=by
  let f:=fun r=>if bad i r then (1:R) else 0
  have e:(∑r:FF m->U,∑_x:U,f r) =
    ∑r:FF m->U,∑x:U,f (uu r i x):=by
   rw[<-sPT,<-sPT]
   exact ff.sum_equiv (swapAt i) _ _ (by intro p;simp[swapAt])
  have hl:(∑r:FF m->U,∑_x:U,f r) =
    ((Fu.filter (bad i)).card:R)*U.card:=by
   simp only[SC,cU,cc,nM,<-mS]
   unfold f
   rw[<-sF,SC,nM,mO,mc]
  rw[<-hl,e]
  refine(sL (g:=fun _=>T) ?_).trans_eq ?_
  · intro r _
    unfold f
    rw[<-sF,SC,nM,mO]
    exact h i r
  · simp
 have e:offenders bad=Fu.biUnion (fun i=>Fu.filter (bad i)):=by
  ext r
  simp[offenders]
 rw[e]
 simpa using unions_cost (s:=Fu) (f:=fun i=>Fu.filter (bad i))
  (cN (α:=R) U.card) (fun i _=>I i)
def duplicate(i:FF m)(r:FF m->U):= ∃j,j≠i∧r i=r j
lemma rare_dup:Rare (U:=U) (m:=m) duplicate (m:R):=by
 intro i r
 have h:(Fu.filter fun x:U=>duplicate i (uu r i x)) ⊆ Fu.image r:=by
  intro x hx
  obtain⟨j,J,e⟩:=(mF.mp hx).2
  exact mi.mpr ⟨j,mU _,by simpa[J] using e.symm⟩
 exact cL.mpr ((Fc h).trans (CE.trans (by simp)))
lemma choose_avoiding{bad:FF m->(FF m->U)->Prop}{T:R}
  (h:Rare bad T)(hc:m*T<U.card)(ht:0<=T):
  ∃r,∀i,¬bad i r:=by
 by_contra! A
 have e:offenders bad=Fu:=by ext r;simp[offenders,A r]
 have H:=h.card
 rw[e,cU,CF,cF,cc,cp] at H
 have hp:0<(U.card:R):=lt_of_le_of_lt (by positivity) hc
 linarith[ml hc (pP hp m)]
set_option maxHeartbeats 700000 in
lemma weighted_choice{bad:FF m->(FF m->U)->Prop}{T:R}
  (h:Rare bad T){f:(FF m->U)->R}{W S RR:R}
  (w:0<=W)(B:0<=S)(D:0<=RR)
  (hw:∀r,f r<=W)(hs:∀r,FI r->f r<=S)
  (c:(U.card:R)^m*(U.card*RR+m*(m*W+T*S))<(∑r,f r)*U.card):
  ∃r,(∀i,¬bad i r)∧FI r∧RR<f r:=by
 by_contra! hfail
 have A (r:FF m->U):
   f r<=RR+(if r∈offenders duplicate then W else 0) +
    (if r∈offenders bad then S else 0):=by
  by_cases hd:r∈offenders duplicate
  · rw[iP hd]
    split_ifs <;> linarith[hw r]
  have I:FI r:=by
   intro i j e
   by_contra hij
   exact hd (mF.mpr ⟨mU _,i,j,Ss hij,e⟩)
  rw[iN hd]
  by_cases hb:r∈offenders bad
  · rw[iP hb];linarith[hs r I]
  rw[iN hb]
  have e:∀i,¬bad i r:=fun i H=>hb (mF.mpr ⟨mU _,i,H⟩)
  simpa using hfail r e I
 have H:=sL (s:=Fu) (fun r _=>A r)
 rw[fs,fs,<-sF,<-sF] at H
 simp only[SC,cU,CF,cc,cF,
  nM,cp,filter_mem_eq_inter,univ_inter] at H
 linarith[mR H (cN (α:=R) U.card),
  mR (rare_dup (m:=m) (U:=U)).card w,
  mR h.card B]
end
end
section
open Real Finset Filter
lemma rate_exp(j a k d:N):
  rate j a (-(k:Z)) d=tower j a*(j:R)^d/(stp j:R)^k:=by
 rw[rate,zN,zC,zC]
 ring
lemma rate_low(j a k d:N):
  rate j a (-(k:Z)) (-(d:Z))=tower j a/((j:R)^d*(stp j:R)^k):=by
 rw[rate,zN,zN,zC,zC]
 ring
lemma rate_le{j a k d:N}{x:R}(h:(tower j a:R)<=(j:R)^d*(x*(stp j:R)^k)):
  rate j a (-(k:Z)) (-(d:Z))<=x:=by
 by_cases J:0<j
 · have:=step_pos j
   rw[rate_low,di (by positivity)]
   linarith
 · have:j=0:=by omega
   have hd:d=0:=by
    by_contra hd
    have ht:=twPos j a
    simp[this,zP hd] at h ht
    omega
   subst d
   have:=step_pos j
   simp only[rate_low,PZ,oM] at *
   exact(di (by positivity)).mpr h
lemma le_rate{j a k d:N}{x:R}(h:x*(stp j:R)^k<=tower j a*(j:R)^d):
  x<=rate j a (-(k:Z)) d:=by
 have:=step_pos j
 rw[rate_exp]
 exact(lI (by positivity)).mpr h
lemma zpow_lower{x:R}(hx:1<=x)(b:Z):((x^b.natAbs)⁻¹:R)<=x^b:=by
 rw[<-zC,<-zN]
 exact zR hx (by omega)
lemma rate_unbounded(CC:R){a:N}{b c:Z}(h:0<a∨0<b∨(0<=b∧0<c)):
  ∀ᶠ j:N in FT,CC<rate j a b c:=by
 filter_upwards [Fe (1:N),step_small (CC+1) (b.natAbs+c.natAbs),
  power_small (CC+1) c.natAbs,(tT (R:=R)).eventually_gt_atTop CC]
  with j hj H hp hjc
 have J:(1:R)<=j:=by exact_mod_cast hj
 have A:(j:R)<= stp j:=by exact_mod_cast(lf (n:=j)).le
 have hs:=J.trans A
 have ht:(1:R)<=tower j a:=by exact_mod_cast twPos j a
 have B:(1:R)<=(stp j:R)^b->(0:Z)<c->CC<rate j a b c:=by
  intro hb hc
  have hx:(j:R)<=(j:R)^c:=by
   simpa using zR J (show(1:Z)<=c from hc)
  exact hjc.trans_le (hx.trans (lML (by positivity)
   (oL ht hb)))
 obtain ha|hb|⟨hb,hc⟩:=h
 · refine ll (by linarith:CC<CC+1) ?_
   have e:CC+1<=(tower j a:R)*((stp j:R)^b.natAbs)⁻¹*((stp j:R)^c.natAbs)⁻¹:=by
    rw[ma,<-Mv,<-pA,<-dI,lI (by positivity)]
    exact H.trans (cL.mpr (twLe j ha))
   exact e.trans (mM (mL (zpow_lower hs b) (by positivity))
    ((iA (by positivity) (pL (by positivity) A _)).trans
     (zpow_lower J c)) (by positivity) (by positivity))
 · have D:(stp j:R)<=(stp j:R)^b:=by
    simpa using zR hs (show(1:Z)<=b from hb)
   have t:=D.trans (lML (by positivity) ht)
   have p:CC+1<=(stp j:R)*((j:R)^c.natAbs)⁻¹:=
    by rw[<-dI,lI (by positivity)];exact hp
   exact(show CC<CC+1 by linarith).trans_le (p.trans
    (mM t (zpow_lower J c) (by positivity) (by positivity)))
 · exact B (by simpa using zR hs hb) hc
lemma rate_less(CC:R){a d:N}{b c e f:Z}
  (ha:a<=d)(h:a<d∨b<e∨(b<=e∧c<f)):
  ∀ᶠ j:N in FT,CC*rate j a b c<rate j d e f:=by
 have ht:=rate_unbounded CC (a:=d-a) (b:=e-b) (c:=f-c) (by omega)
 filter_upwards [fe (0:N),ht] with j hj hC
 have H:=mLR hC (rate_pos hj a b c)
 rwa [<-rate_add hj,Ns ha,SA,SA] at H
end
section
open Filter
def penalty(L:N):=(L+6)*(2*L)+4*L+3
def hiRate (j a k L:N):=rate j a (-(k:Z)) ↑(L+6:N)
def badRate (j a k L:N):=rate j a (-(k:Z)) ↑(L+7:N)
def goalRate (j x L:N):=rate j x (-((L+1:N):Z)) (-(penalty L:Z))
lemma goal_gt(m x L:N):
  ∀ᶠ j:N in FT,(m:R)*badRate j x (L+2) L<goalRate j x L:=by
 apply rate_less _ lr
 omega
set_option maxHeartbeats 1200000 in
lemma graph_gap{L y:N}(hL:0<L)(hy:0<y)(x:N):
  ∀ᶠ j:N in FT,
   (hiRate j x 1 L)^(L-1)*(hiRate j y 2 L)^L *
    (hiRate j y 2 L*goalRate j x L+L*(L*hiRate j x 1 L +
     badRate j y 3 L*hiRate j x (L+1) L)) <
     rate j y (-2) (-2)*(rate j (y+x) (-4) (-4))^L:=by
 let d:Z:= ↑(L+6:N)
 let b:=x*(L-1)+y*L
 let e:Z:= -1*((L-1:N):Z) + -2*(L:Z)
 let f:Z:=d*((L-1:N):Z)+d*(L:Z)
 let t:=y+(y+x)*L
 let v:= -2 + -4*(L:Z)
 have ht:t=b+(y+x):=by
  unfold t b
  rw[N.mul_sub_left_distrib,mO]
  have:x<=x*L:=NR x hL
  rw[aMM]
  omega
 have A:=rate_less 3 (a:=b+(y+x)) (b:=e+(-2+ -((L+1:N):Z)))
  (c:=f+(d+ -(penalty L:Z))) (d:=t) (e:=v) (f:=v) ht.ge (by
   right;right
   simp only[e,f,d,v,penalty,cA,cM,Nc,cO,
    cS hL]
   constructor <;> linarith)
 have h₂:=rate_less (3*(L:R)*L) (a:=b+x) (b:=e+ -1) (c:=f+d)
  (d:=t) (e:=v) (f:=v) (by omega) (by left;omega)
 have D:=rate_less (3*(L:R)) (a:=b+(y+x)) (b:=e+(-3+ -((L+1:N):Z)))
  (c:=f+(↑(L+7:N)+d)) (d:=t) (e:=v) (f:=v) ht.ge (by
   right;left;unfold e v;omega)
 filter_upwards [A,h₂,D,fe (0:N)] with j A h₂ D hj
 let B:=(hiRate j x 1 L)^(L-1)*(hiRate j y 2 L)^L
 have E:B=rate j b e f:=by
  simp only[B,hiRate,rate_pow,<-rate_add hj,b,e,f,d,cO,Nc]
 have T:rate j y (-2) (-2)*rate j (y+x) (-4) (-4)^L=rate j t v v:=by
  rw[rate_pow,<-rate_add hj]
 rw[<-T] at A h₂ D
 rw[rate_add hj b,<-E,rate_add hj y] at A D
 rw[rate_add hj b,<-E] at h₂
 simp only[B,hiRate,badRate,goalRate,d,cO,Nc] at A h₂ D ⊢
 linarith
end
section
open Finset Function Filter
open scoped Classical
variable {m:N}{U:Fs N}
def vals(r:FF m->U):=fun i=>(r i).val
def rest(g:N->N)(f:FF m->N)(i:FF m):=
 ∏j∈Fu.erase i,g (f j)
lemma rest_mul(g:N->N)(f:FF m->N)(i:FF m):
  g (f i)*rest g f i = ∏j,g (f j):=mul_prod_erase _ (fun j=>g (f j)) (mU i)
lemma rest_dvd(g:N->N)(f:FF m->N){i k:FF m}(h:k≠i):
  g (f k)∣rest g f i:=
 Fd (fun j=>g (f j)) (mE.mpr ⟨h,mU _⟩)
lemma vals_update(g:N->N)(r:FF m->U)(i:FF m)(x:U):
  rest g (vals (uu r i x)) i=rest g (vals r) i:=by
 refine pC rfl fun j hj=>?_
 simp[vals,(mE.mp hj).1]
def clipped(K G:N):=if (dvs G).card<=K then G else 0
def miss (j a ZZ E M K:N)(A:Fs N)(g:N->N)
  (i:FF m)(r:FF m->U):Prop:=
 let F:=rest g (vals r) i
 (r i).val∈reject j a ZZ E A F (clipped K (M*F))
def Clean(E M:N)(A:Fs N)(g:N->N)(f:FF m->N):Prop:=
 ∀i,Safe E A (f i) (rest g f i) (M*rest g f i)
structure Family(j a B ZZ L M K m:N)(A U:Fs N)(g:N->N):Prop where
 slopes:SmSl j B L A
 card:A.card<=L
 fit:∀n∈U,Fits j a ZZ A n
 dim:∀r:FF m->U,∀i,let F:=rest g (vals r) i
   0<F∧Rough (tower j ZZ) F∧F<=tower j B∧M*F<=tower j B
 divs:∀r:FF m->U,(∀i,Sf (vals r i)) ->
  ∀i,(M*rest g (vals r) i).divisors.card<=K
def Budget(j B ZZ L E K:N):Prop:=
 ∀a A F G,Bounds j a B ZZ L->SmSl j B L A->A.card<=L ->
  Rough (tower j ZZ) F->F<=tower j B->G<=tower j B->(dvs G).card<=K ->
   ((reject j a ZZ E A F G).card:R)<=badRate j a (A.card+2) L
lemma budgets(B L K E:N){ZZ:N}(hz:0<ZZ):
  ∀ᶠ j:N in FT,Budget j B ZZ L E K:=by
 filter_upwards [reject_cost B L K E] with j h
 exact fun a A F G hd ha hc hF hf hg hk=>le_rate (h a ZZ A F G hd hz ha hc hF hf hg hk)
namespace Family
variable {j a B ZZ L E M K:N}{A:Fs N}{g:N->N}
variable (h:Family j a B ZZ L M K m A U g)
include h
lemma rare(hb:Bounds j a B ZZ L)(hc:Budget j B ZZ L E K):
  Rare (m:=m) (U:=U) (miss j a ZZ E M K A g) (badRate j a (A.card+2) L):=by
 intro i r
 let F:=rest g (vals r) i
 let G:=clipped K (M*F)
 obtain⟨_,hr,f,D⟩:=h.dim r i
 have c:G<=tower j B∧(dvs G).card<=K:=by
  unfold G clipped
  split
  · exact⟨D,by assumption⟩
  · simp
 refine lT (cL.mpr ?_) (hc a A F G hb h.slopes h.card hr f c.1 c.2)
 apply FO (fun n:U=>n.val) _ Subtype.val_injective.injOn
 intro x hx
 have H:=(mF.mp hx).2
 simp only[miss,vals_update,update_self] at H
 exact H
lemma clean{r:FF m->U}(hz:0<ZZ)(e:∀i,¬miss j a ZZ E M K A g i r):
  Clean E M A g (vals r):=by
 have hs (i):Safe E A (vals r i) (rest g (vals r) i) (clipped K (M*rest g (vals r) i)):=
  safe_of_avoid hz (h.dim r i).1 (h.fit _ (r i).prop) (e i)
 have hd:=h.divs r (fun i=>(hs i).1)
 intro i
 simpa only[clipped,iP (hd i)] using hs i
end Family
end
section
open Finset Function Filter
open scoped Classical
variable {L:N}{P NN:Fs N}
def common (NN:Fs N)(f:FF L->N):=
 NN.filter fun n=>∀i,linked (f i) n
def slopes(f:FF L->N):=Fu.image fun i=>2*marker (f i)
lemma slopes_card{f:FF L->N}(h:FI f):(slopes f).card=L:=by
 rw[slopes,cII,cU,cF]
 exact fun i j he=>h (marker_inj (EL (by decide:0<2) he))
lemma jensen(P NN:Fs N)(hL:0<L):
  (edges P NN:R)^L<=(NN.card:R)^(L-1) * ∑r:FF L->P,((common NN (vals r)).card:R):=by
 let F:=fun (p:P) (n:NN)=>if linked p.val n.val then (1:N) else 0
 have e:edges P NN = ∑p:P,∑n:NN,F p n:=by
  have e (u:N):(nbr NN u).card = ∑n:NN,if linked u n.val then 1 else 0:=by
   rw[nbr,card_filter]
   exact(NN.sum_attach (fun n=>if linked u n then (1:N) else 0)).symm
  simp only[edges,e]
  exact(P.sum_attach _).symm
 have hm (r:FF L->P):(common NN (vals r)).card = ∑n:NN,∏i,F (r i) n:=by
  rw[common,card_filter,<-sum_attach]
  refine sC rfl fun n _=>?_
  split_ifs with h
  · exact(pO fun i _=>iP (h i)).symm
  · obtain⟨i,I⟩:=not_forall.mp h
    exact(fz (mU i) (iN I)).symm
 have h:edges P NN^L<=NN.card^(L-1) * ∑r:FF L->P,(common NN (vals r)).card:=by
  rw[e,sc]
  refine(sum_pow_count _ hL).trans_eq ?_
  simp only[hm,cc]
  rw[sc (f:=fun (r:FF L->P) n=>∏i,F (r i) n)]
  exact cG (NN.card^(L-1) * ·) (sC rfl fun n _=>tuples (fun u=>F u n) L)
 exact_mod_cast h
lemma Fits.mem_strip{j a ZZ n:N}{A:Fs N}(h:Fits j a ZZ A n):
  n∈strip A (tower j 1) (width j a):=
 mF.mpr ⟨MR.mpr h.2.1,h.2.2.2⟩
lemma Bounds.upper{j a B ZZ:N}{A U:Fs N}
  (h:Bounds j a B ZZ L)(ha:SmSl j B L A)
  (u:∀n∈U,Fits j a ZZ A n):(U.card:R)<=hiRate j a (A.card+1) L:=by
 apply le_rate
 refine lT ?_ (h.whole A ha)
 exact mR (cL.mpr
  (Fc (fun n hn=>(u n hn).mem_strip))) (by positivity)
lemma rough_lines{n z:N}{A:Fs N}(h:Rough z n)
  (ha:∀a∈A,(a*n+1).Prime∧z<=a*n+1):
  Rough z ((linear A).val n 0):=by
 refine h.mul ?_
 intro p hp hd
 obtain⟨a,B,hd⟩:=(hp.prime.dvd_finsetProd_iff _).mp hd
 exact Rough.of_prime (ha a B).1 (ha a B).2 p hp hd
lemma left_fits{j w y z ZZ:N}(B:0<ZZ)(hz:ZZ<=z)(hy:z<=y)
  (n:N)(hn:n∈left w j y z):Fits j y ZZ {2} n:=by
 obtain⟨hp,_,hl,u,hr⟩:=left_mem hn
 have A:=B.trans_le (hz.trans hy)
 refine⟨ll (twGe j A) hl,by unfold width;omega,hr.down (twLe j hz),
  rough_lines (hr.down (twLe j (B.trans_le hz))) ?_⟩
 intro a ha
 obtain rfl:=mem_singleton.mp ha
 exact⟨hp,(twLe j A).trans (by omega)⟩
lemma right_fits{j x t ZZ:N}(z:0<ZZ)(hz:ZZ<=t)(hx:t<=x)
  (n:N)(hn:n∈right j x t):Fits j x ZZ ∅ n:=by
 obtain⟨hn,hl,hr⟩:=mF.mp hn
 have A:=MR.mp hn
 exact⟨ll (twGe j (z.trans_le (hz.trans hx))) hl,by unfold width;omega,
  hr.down (twLe j hz),rough_lines (hr.down (twLe j (z.trans_le hz))) (by simp)⟩
lemma common_fits{j x t ZZ:N}(z:0<ZZ)(hz:ZZ<=t)(hx:t<=x)(f:FF L->N)
  (n:N)(hn:n∈common (right j x t) f):Fits j x ZZ (slopes f) n:=by
 obtain⟨h,D⟩:=mF.mp hn
 obtain⟨B,E,A,_⟩:=right_fits z hz hx n h
 refine⟨B,E,A,rough_lines (A.down (twLe j z)) ?_⟩
 intro a ha
 obtain⟨i,_,rfl⟩:=mi.mp ha
 refine⟨D i,((twLe j z).trans (A.ge B)).trans ?_⟩
 exact(Le _ (by unfold marker;positivity)).trans (NS _)
lemma small_slopes{j B w y z:N}(b:y+1<=B)(J:64<=tower j 1)
  (r:FF L->left w j y z):
  SmSl j B L (slopes (vals r)):=by
 refine⟨CE.trans (by simp),?_⟩
 intro a ha
 obtain⟨i,_,rfl⟩:=mi.mp ha
 have u:=(left_mem (r i).prop).2.2.2.1
 refine⟨by unfold marker;positivity,lT ?_ (twLe j b)⟩
 rw[twAdd]
 unfold marker vals
 nlinarith
end
section
open Real Finset Function Filter
open scoped Classical
def Gap(j L y x:N):Prop:=
 (hiRate j x 1 L)^(L-1)*(hiRate j y 2 L)^L *
  (hiRate j y 2 L*goalRate j x L+L*(L*hiRate j x 1 L +
   badRate j y 3 L*hiRate j x (L+1) L)) <
  rate j y (-2) (-2)*(rate j (y+x) (-4) (-4))^L
set_option maxHeartbeats 900000 in
lemma graph_extract{P NN:Fs N}{j L y x:N}(J:0<j)(hL:0<L)
  (hp:rate j y (-2) (-2)<=P.card)(p:(P.card:R)<=hiRate j y 2 L)
  (hn:(NN.card:R)<=hiRate j x 1 L)
  (H:rate j (y+x) (-4) (-4)<=edges P NN)
  (hc:∀r:FF L->P,FI r->((common NN (vals r)).card:R)<=hiRate j x (L+1) L)
  {bad:FF L->(FF L->P)->Prop}
  (hb:Rare bad (badRate j y 3 L))(g:Gap j L y x):
  ∃r:FF L->P,(∀i,¬bad i r)∧FI r ∧
   goalRate j x L<(common NN (vals r)).card:=by
 let F:=fun r:FF L->P=>((common NN (vals r)).card:R)
 have hw:∀r,F r<=(NN.card:R):=fun r=>cL.mpr (cl _ _)
 have hr:0<goalRate j x L:=rate_pos J _ _ _
 have hs:0<hiRate j x (L+1) L:=rate_pos J _ _ _
 have ht:0<badRate j y 3 L:=rate_pos J _ _ _
 have ha:0<hiRate j x 1 L:=rate_pos J _ _ _
 have hd:0<hiRate j y 2 L:=rate_pos J _ _ _
 refine weighted_choice hb (cN _) hs.le hr.le hw hc ?_
 by_contra! h
 apply g.not_ge
 calc
  _<=(P.card:R)*(edges P NN:R)^L:=mM hp
   (pL (rate_pos J _ _ _).le H _) (pP (rate_pos J _ _ _) _).le (by positivity)
  _<=(NN.card:R)^(L-1)*((∑r,F r)*P.card):=by
   have A:=mL (jensen P NN hL) (cN (α:=R) P.card)
   unfold F
   linarith
  _<=(NN.card:R)^(L-1)*((P.card:R)^L*
    (P.card*goalRate j x L+L*(L*NN.card+badRate j y 3 L*hiRate j x (L+1) L))):=
   mL h (by positivity)
  _<= _:=by rw[<-ma];gcongr
lemma col_extract{j L y z x t w ZZ B E M K:N}{g:N->N}
  (J:0<j)(hL:0<L)(D:0<ZZ)(ht:ZZ<=t)(hx:t<=x)
  (b:y+1<=B)(F:64<=tower j 1)
  (hb:Budget j B ZZ L E K)(Y:Bounds j y B ZZ L)(X:Bounds j x B ZZ L)
  (G:Gap j L y x)
  (hm:Family j y B ZZ L M K L {2} (left w j y z) g)
  (hp:(tower j y:R)<=(j:R)^2*((left w j y z).card*(stp j:R)^2))
  (H:(tower j (y+x):R)<=(j:R)^4 *
   (edges (left w j y z) (right j x t)*(stp j:R)^4)):
  ∃f:FF L->N,(∀i,f i∈left w j y z)∧FI f∧Clean E M {2} g f ∧
   goalRate j x L<(common (right j x t) f).card:=by
 let P:=left w j y z
 let NN:=right j x t
 have p:(P.card:R)<=hiRate j y 2 L:=by
  simpa using Y.upper hm.slopes hm.fit
 have n:(NN.card:R)<=hiRate j x 1 L:=by
  simpa using X.upper (A:=∅) (by simp[SmSl]) (right_fits D ht hx)
 have c (r:FF L->P) (hr:FI r):
   ((common NN (vals r)).card:R)<=hiRate j x (L+1) L:=by
  have h:FI (vals r):=fun i k he=>hr (Se he)
  simpa only[slopes_card h] using X.upper (small_slopes b F r)
   (common_fits D ht hx (vals r))
 have a:Rare (m:=L) (U:=P) (miss j y ZZ E M K {2} g) (badRate j y 3 L):=by
  simpa using hm.rare Y hb
 obtain⟨r,hr,I,hc⟩:=graph_extract J hL (P:=P) (NN:=NN) (y:=y) (x:=x)
  (by simpa using rate_le hp) p n (by simpa using rate_le H) c a G
 exact⟨vals r,fun i=>(r i).prop,fun i k he=>I (Se he),hm.clean D hr,hc⟩
lemma row_extract{j L m x ZZ B E M K:N}{A U:Fs N}{g:N->N}
  (J:0<j)(z:0<ZZ)(hb:Budget j B ZZ L E K)(X:Bounds j x B ZZ L)
  (hm:Family j x B ZZ L M K m A U g)(ha:A.card=L)
  (G:(m:R)*badRate j x (L+2) L<goalRate j x L)(u:goalRate j x L<U.card):
  ∃f:FF m->N,(∀i,f i∈U)∧Clean E M A g f:=by
 have hr:=hm.rare X hb
 rw[ha] at hr
 obtain⟨r,h⟩:=choose_avoiding hr (G.trans u) (rate_pos J _ _ _).le
 exact⟨vals r,fun i=>(r i).prop,hm.clean z h⟩
end
section
open Finset Function Filter
open scoped Classical
lemma Rough.pow{z n:N}(h:Rough z n)(k:N):Rough z (n^k):=
 fun p hp hd=>h p hp (hp.dvd_of_dvd_pow hd)
lemma rough_prod{ι:Type}{s:Fs ι}{f:ι->N}{z:N}
  (h:∀i∈s,Rough z (f i)):Rough z (∏i∈s,f i):=by
 intro p hp hd
 obtain⟨i,I,P⟩:=(hp.prime.dvd_finsetProd_iff _).mp hd
 exact h i I p hp P
open scoped Pointwise in
lemma tau_mul_le(a b:N):tau (a*b)<=tau a*tau b:=by
 rw[tau,dm]
 exact card_mul_le
lemma tau_prod_le{ι:Type}(s:Fs ι)(f:ι->N):
  tau (∏i∈s,f i)<=∏i∈s,tau (f i):=by
 classical
 induction s using iO with
 | empty => simp[tau]
 | @insert a s ha ih =>
  rw[pI ha,pI ha]
  exact(tau_mul_le _ _).trans (Mt _ ih)
lemma omega_bound{j u z CC n:N}(h:Rough (tower j z) n)(hn:0<n)
  (A:n<width j u)(U:u+1<=z*CC)(J:512<=tower j 1)(hz:0<z):
  (pF n).card<=CC:=by
 refine card_large hn (twGe j hz) ?_ (fun p h'=>h p
  (pM h') (dM h'))
 rw[<-twMul]
 refine A.le.trans ((lT ?_ (twLe j U)))
 rw[twAdd,width,mc]
 exact Mt _ J
structure Block(j ZZ a J n b:N):Prop where
 pos:0<b
 rough:Rough (tower j ZZ) b
 bound:b<=tower j a
 divs:Sf n->tau b<=J
variable {j ZZ a J CC L B K M b:N}
def mult(E n:N):=n*marker n^E
lemma left_block{E w y n:N}(hz:0<ZZ)(hy:ZZ<=y)(hc:y+1<=ZZ*CC)
  (J:512<=tower j 1)(hn:n∈left w j y ZZ):
  Block j ZZ ((y+1)*(E+1)) (2^CC*(E+1)) n (mult E n):=by
 obtain⟨hp,_,l,H,hr⟩:=left_mem hn
 have p:=(twPos j y).trans_le l
 have hm:n<= marker n:=by unfold marker;omega
 have m:marker n<=tower j (y+1):=by
  rw[twAdd];unfold marker;nlinarith[twPos j y]
 refine⟨mP p (pP hp.pos _),hr.mul
  ((Rough.of_prime hp ((twLe j hy).trans (l.trans hm))).pow E),?_,?_⟩
 · rw[twMul,pow_succ',mult]
   exact NM (hm.trans m) (N.pow_le_pow_left m _)
 · intro hs
   refine(tau_mul_le _ _).trans ?_
   rw[tau_square hs,tau_prime hp]
   exact mu _ (NP (by decide)
    (omega_bound hr p (by unfold width;omega) hc J hz))
lemma right_block{x t n:N}(hz:0<ZZ)(ht:ZZ<=t)(hc:x+1<=t*CC)
  (J:512<=tower j 1)(hn:n∈right j x t):
  Block j ZZ (x+1) (2^CC) n (id n):=by
 obtain⟨u,hl,hr⟩:=mF.mp hn
 have p:=(twPos j x).trans_le hl
 have A:=MR.mp u
 refine⟨p,hr.down (twLe j ht),?_,?_⟩
 · rw[twAdd,id]
   nlinarith[twPos j x]
 · intro hs
   rw[id,tau_square hs]
   exact NP (by decide)
    (omega_bound hr p (by unfold width;omega) hc J (hz.trans_le ht))
lemma product_bounds{k:N}{g f:FF k->N}(A:0<J)
  (h:∀i,Block j ZZ a J (f i) (g i))(s:Fs (FF k)):
  0<(∏i∈s,g i)∧Rough (tower j ZZ) (∏i∈s,g i) ∧
  (∏i∈s,g i)<=tower j (a*k) ∧
  ((∀i,Sf (f i))->tau (∏i∈s,g i)<=J^k):=by
 have hs:s.card<=k:=by simpa using card_le_univ s
 refine⟨pp fun i _=>(h i).pos,rough_prod fun i _=>(h i).rough,?_,?_⟩
 · rw[twMul]
   exact(pr s g _ (fun i _=>(h i).bound)).trans
    (NP (twPos _ _) hs)
 · intro F
   exact(tau_prod_le s g).trans ((pr _ _ J
    (fun i _=>(h i).divs (F i))).trans (NP A hs))
lemma build_family{m u:N}{A U:Fs N}{g:N->N}
  (O:0<J)(G:SmSl j B L A)(H:A.card<=L)
  (S:∀n∈U,Fits j u ZZ A n)(hb:∀n∈U,Block j ZZ a J n (g n))
  (Q:M<=tower j b)(I:b+a*m<=B)(P:tau M*J^m<=K):
  Family j u B ZZ L M K m A U g:=by
 have hp (r:FF m->U) (i):=product_bounds (f:=vals r) (g:=fun k=>g (vals r k)) O
  (fun k=>hb _ (r k).prop) (Fu.erase i)
 refine⟨G,H,S,?_,?_⟩
 · intro r i
   obtain⟨E,F,D,_⟩:=hp r i
   exact⟨E,F,D.trans (twLe j (by omega)),(NM Q D).trans
    ((twAdd j _ _).symm.le.trans (twLe j I))⟩
 · intro r hs i
   exact(tau_mul_le _ _).trans ((Mt _ ((hp r i).2.2.2 hs)).trans P)
end
section
open Finset Function
def fixed(M E L:N):=
 2 * ∏i∈rg (M*(3^E)^L+1),(3*i+1)
lemma fixed_mod(M E L:N):Modulus (fixed M E L):=by
 refine⟨mP (by decide) (pp (fun _ _=>by omega)),DR _ _,?_⟩
 refine Cmu (by decide) (N.coprime_prod_right_iff.mpr fun i _=>?_)
 simp
lemma fixed_exclude{M E L q z:N}(hq:q.Prime)
  (hl:fixed M E L<q)(hz:0<z)(hb:z<=M*(3^E)^L)(hd:3∣z)
  (e:q ≡ z+1 [MOD fixed M E L]):False:=by
 have hw:z+1∣fixed M E L:=by
  obtain⟨i,rfl⟩:=hd
  exact dr (Fd (fun a=>3*a+1)
   (MR.mpr (show i<M*(3^E)^L+1 by omega))) _
 have Q:=(e.dvd_iff hw).mpr (dvd_refl _)
 have A:=LD (fixed_mod M E L).pos hw
 have:=(dp hq).mp Q
 omega
lemma prod_mod{ι:Type}{s:Fs ι}{f g:ι->N}{w:N}
  (h:∀i∈s,f i ≡ g i [MOD w]):
  (∏i∈s,f i) ≡ (∏i∈s,g i) [MOD w]:=by
 classical
 induction s using iO with
 | empty => rfl
 | @insert i s hi ih =>
  rw[pI hi,pI hi]
  exact(h _ (fm _ _)).mul (ih fun j hj=>h j (MM hj))
lemma decompose{ι:Type}{s:Fs ι}{g:ι->N}{d:N}(h:d∣∏i∈s,g i):
  ∃f:ι->N,(∀i∈s,f i∣g i)∧d = ∏i∈s,f i:=by
 classical
 induction s using iO generalizing d with
 | empty =>
  refine⟨fun _=>1,by simp,?_⟩
  simpa using h
 | @insert i s hi ih =>
  rw[pI hi] at h
  obtain⟨a,b,ha,hb,rfl⟩:=eM h
  obtain⟨f,F,rfl⟩:=ih hb
  refine⟨uu f i a,?_,?_⟩
  · intro j hj
    rcases MI.mp hj with rfl|hj
    · simpa using ha
    simp only[uN (by rintro rfl;contradiction:j≠i)]
    exact F _ hj
  · rw[pI hi,update_self]
    exact cG (a * ·) (pC rfl fun j hj =>
     (uN (by rintro rfl;contradiction:j≠i) a f).symm)
lemma residue{w E M L:N}{f:FF L->N}
  (h:Clean E M {2} (mult E) f)(i:FF L)
  (hp:(marker (f i)).Prime)(I:1<f i)(hr:f i ≡ 1 [MOD w])
  {d r:N}(hd:d∣mult E (f i))(D:r∈(M*rest (mult E) f i).divisors)
  (hq:(r*d+1).Prime):
  ∃z,0<z∧z<=3^E∧d ≡ z [MOD w]∧(marker (f i)∣d->3∣z):=by
 obtain⟨u,v,U,hv,rfl⟩:=eM hd
 obtain⟨e,A,rfl⟩:=(N.dvd_prime_pow hp).mp hv
 have H:0<u:=po U (by omega)
 have F:u ≡ 1 [MOD w]:=by
  by_cases G:u=1
  · rw[G]
  have eq:=((h i).2.2 _ D e A (oi (mem_singleton_self _)) u (by omega) U
   (by rwa [ma])).1
  rwa [eq]
 have B:marker (f i) ≡ 3 [MOD w]:=(hr.mul_left 2).add_right 1
 refine⟨3^e,pP (by decide) _,NP (by decide) A,?_,?_⟩
 · simpa only[oM] using F.mul (B.pow e)
 · intro hdv
   have V:e≠0:=by
    rintro rfl
    rw[PZ,mO] at hdv
    have:marker (f i)<=f i:=LD (by omega) (hdv.trans U)
    unfold marker at this
    omega
   exact Df _ V
end
section
open Finset Function
variable {M E L:N}{f:FF L->N}
def top(M E:N)(f:FF L->N):=M * ∏i,mult E (f i)
lemma top_eq :
  top M E f=(M*∏i,f i) * ∏i,marker (f i)^E:=by
 simp only[top,mult,fp,ma]
lemma top_pos(hm:0<M)(F:∀i,1<f i):0<top M E f:=
 mP hm (pp fun i _=>mP (Nz.trans (F i))
  (pP (by unfold marker;positivity) _))
lemma coprime_no{a b:N}(ha:1<a)(hc:(NC a) b):¬a∣b:=by
 intro h
 have H:=hc.gcd_eq_one
 rw[gL h] at H
 omega
lemma without_pos(hm:0<M)(F:∀i,1<f i)(i:FF L):
  0<M*rest (mult E) f i:=by
 apply mP hm
 exact pp fun k _=>mP (Nz.trans (F k)) (pP
  (by unfold marker;positivity) _)
structure Markers(M E:N)(f:FF L->N):Prop where
 pos:0<M
 large:∀i,1<f i
 prime:∀i,(marker (f i)).Prime
 res:∀i,f i ≡ 1 [MOD fixed M E L]
 exceeds:∀i,fixed M E L< marker (f i)
 inj:FI f
 clean:Clean E M {2} (mult E) f
 sep:∀i,(f i).Coprime M
 larger:∀i,M< marker (f i)
 pow:0<E
namespace Markers
variable (h:Markers M E f)
include h
lemma minj:FI (fun i=>marker (f i)):=
 fun _ _ he=>h.inj (marker_inj he)
lemma split_m(i:FF L):(f i).Coprime (M*rest (mult E) f i):=
 (h.sep i).mul_right (h.clean i).2.1
lemma msep(i:FF L):(marker (f i)).Coprime M:=
 (h.prime i).coprime_iff_not_dvd.mpr fun hd=>(h.larger i).not_ge (LD h.pos hd)
lemma pair(i k:FF L):(marker (f i)).Coprime (f k):=by
 by_cases K:k=i
 · subst k
   exact N.coprime_mul_right_add_left _ _ _ |>.mpr (by simp)
 have hd:marker (f i)∣rest (mult E) f k:=
  ((Df _ h.pow.ne').trans (Dv _ (f i))).trans
   (rest_dvd (mult E) f (Ss K))
 exact((h.clean k).2.1.coprime_dvd_right hd).symm
lemma split_r(i:FF L):(marker (f i)).Coprime (M*rest (mult E) f i):=by
 apply(h.msep i).mul_right
 apply N.coprime_prod_right_iff.mpr
 intro k hk
 apply(h.pair i k).mul_right
 exact((CO (h.prime i) (h.prime k)).mpr
  (fun he=>(mE.mp hk).1 (h.minj he).symm)).pow_right E
set_option maxHeartbeats 800000 in
lemma avoid(i:FF L){q:N}(hq:q.Prime)(hd:q-1∣top M E f):
  ¬marker (f i)∣q-1:=by
 intro hq'
 have hl:fixed M E L<q:=by
  have:=(h.exceeds i).trans_le (LD (by have:=hq.one_lt;omega) hq')
  omega
 obtain⟨D,a,A,ha,B⟩:=eM hd
 obtain⟨u,U,rfl⟩:=decompose ha
 let d (k:FF L):=D * ∏l∈Fu.erase k,u l
 have e (k):q=d k*u k+1:=by
  rw[<-Ns hq.one_lt.le,B]
  unfold d
  rw[ma,prod_erase_mul _ _ (mU _)]
 have v (k):d k∣M*rest (mult E) f k:=
  mul_dvd_mul A (fd u (fun l=>mult E (f l)) (fun l _=>U l (mU _)))
 have m (k):d k∈(M*rest (mult E) f k).divisors:=Nme.mpr
  ⟨v k,(without_pos h.pos h.large k).ne'⟩
 choose z hz hz' he' hr using fun k=>residue h.clean k (h.prime k) (h.large k)
  (h.res k) (U k (mU _)) (m k) (e k ▸ hq:(d k*u k+1).Prime)
 have I:marker (f i)∣u i:=by
  rw[e i,Na] at hq'
  exact((h.split_r i).coprime_dvd_right (v i)).dvd_of_dvd_mul_left hq'
 apply fixed_exclude (z:=D * ∏k,z k) hq hl
 · exact mP (po A h.pos) (pp fun k _=>hz k)
 · apply NM (LD h.pos A)
   simpa using pr Fu z (3^E) (fun k _=>hz' k)
 · exact dr ((hr i I).trans (Fd z (mU i))) _
 · have H:=((prod_mod (s:=Fu) (fun k _=>he' k)).mul_left D).add_right 1
   rw[<-B,Ns hq.one_lt.le] at H
   exact H
lemma pred_small{q:N}(hq:q.Prime)(hd:q-1∣top M E f):
  q-1∣M * ∏i,f i:=by
 have hc:(q-1).Coprime (∏i,marker (f i)^E):=by
  refine N.coprime_prod_right_iff.mpr fun i _=>NC.pow_right _ ?_
  exact((h.prime i).coprime_iff_not_dvd.mpr (h.avoid i hq hd)).symm
 rw[top_eq] at hd
 exact hc.dvd_of_dvd_mul_right hd
end Markers
end
section
open Finset Function
def seed(t L m:N):=t*2^(m+L)
def Rset{L:N}(f:FF L->N):=Fu.image fun i=>marker (f i)
variable {t L m E:N}{f:FF L->N}
lemma base_image{t E:N}(h:FI f)(s:Fs (FF L)):
  base t (s.image (fun i=>marker (f i))) (fun _=>E) =
   (t*2^s.card)*∏i∈s,mult E (f i):=by
 have I:FI (fun i=>marker (f i)):=fun _ _ he=>h (marker_inj he)
 rw[base,prod_image I.injOn,<-PC,ma,<-fp]
 congr 1
 exact pC rfl fun i _=>by simp[marker,mult,ma]
lemma seed_dvd{k:N}(h:k<=L):t*2^k∣seed t L m:=
 mD _ (pow_dvd_pow _ (by omega))
namespace Markers
variable (h:Markers (seed t L m) E f)
include h
lemma base_top:base t (Rset f) (fun _=>E)∣top (seed t L m) E f:=by
 rw[Rset,base_image h.inj,cU,cF,top]
 exact MT (seed_dvd lr) _
lemma erase_top(i:FF L):
  base t ((Rset f).erase (marker (f i))) (fun _=>E)∣seed t L m*rest (mult E) f i:=by
 rw[Rset,<-image_erase h.minj,base_image h.inj]
 exact MT (seed_dvd (card_erase_le.trans (by simp))) _
lemma columns:Columns t E (Rset f):=by
 constructor
 · intro r hr
   obtain⟨i,_,rfl⟩:=mi.mp hr
   exact h.prime i
 · intro r hr hd
   obtain⟨i,_,rfl⟩:=mi.mp hr
   exact coprime_no (h.prime i).one_lt (h.split_r i) (hd.trans (h.erase_top i))
 · intro r hr hd
   obtain⟨i,_,rfl⟩:=mi.mp hr
   have d:f i∣marker (f i)-1:=by simp[marker]
   exact coprime_no (h.large i) (h.split_m i) (d.trans (hd.trans (h.erase_top i)))
 · intro r hr q hq hd
   obtain⟨i,_,rfl⟩:=mi.mp hr
   exact h.avoid i hq (hd.trans h.base_top)
lemma size:(Rset f).card=L:=by
 rw[Rset,cII _ h.minj,cU,cF]
lemma total_top(n:FF m->N):
  total t (Rset f) (fun _=>E) (Fn n)=top (seed t L m) E f * ∏i,n i:=by
 rw[total,Rset,base_image h.inj,cU,cF,Lle,
  PF,top,seed,pA]
 ring
lemma separate:(∏i,f i).Coprime (seed t L m):=
 N.coprime_prod_left_iff.mpr fun i _=>h.sep i
lemma sf:Sf (∏i,f i):=by
 refine FC ?_ (fun i _=>(h.clean i).1)
 intro i _ k _ hik
 apply N.coprime_iff_isRelPrime.mp
 exact(h.clean i).2.1.coprime_dvd_right
  ((DR _ _).trans (rest_dvd (mult E) f (Ss hik)))
lemma sup_eq(n:FF m->N):support (Rset f) (Fn n) =
  (∏i,f i)*(∏i,n i):=by
 rw[support,Rset,prod_image h.minj.injOn,PF]
 simp[marker]
end Markers
end
section
open Finset Function
structure Panel{L m:N}(M E:N)(f:FF L->N)(n:FF m->N):Prop where
 markers:Markers M E f
 pos:∀i,1<n i
 clean:Clean E (top M E f) (slopes f) id n
 prime:∀i j,(carrier (n i) (marker (f j))).Prime
 sep:∀i,(n i).Coprime (top M E f)
 far:∀i p,p.Prime->p∣n i->M*(∏j,f j)<p-1
 sizes:∀i j,marker (f j)<n i
 high:∀i j k,n k<carrier (n i) (marker (f j))
variable {M E L m:N}{f:FF L->N}{n:FF m->N}
def whole(M E:N)(f:FF L->N)(n:FF m->N):=top M E f * ∏i,n i
lemma whole_eq(i:FF m):
  whole M E f n=(top M E f*rest id n i)*n i:=by
 have h:=rest_mul id n i
 simp only[id] at h
 rw[whole,<-h]
 ring
namespace Panel
variable (h:Panel M E f n)
include h
lemma isolate(i:FF m):(n i).Coprime (top M E f*rest id n i):=
 (h.sep i).mul_right (h.clean i).2.1
lemma sf:Sf (∏i,n i):=by
 refine FC ?_ (fun i _=>(h.clean i).1)
 intro i _ k _ hik
 exact N.coprime_iff_isRelPrime.mp ((h.clean i).2.1.coprime_dvd_right
  (rest_dvd id n (Ss hik)))
lemma across:(∏i,n i).Coprime (top M E f):=
 N.coprime_prod_left_iff.mpr fun i _=>h.sep i
lemma touch{q:N}(hq:q.Prime)(hd:q-1∣whole M E f n)(i:FF m)
  (hc:¬ (q-1).Coprime (n i)):∃r∈Rset f,q=carrier (n i) r:=by
 rw[whole_eq i] at hd
 obtain⟨d,u,hd,U,A⟩:=eM hd
 have e:=(Ns hq.one_lt.le).symm
 rw[A] at e
 have hn:=h.pos i
 have B:1<u:=by
  by_contra! hle
  have:=po U (by omega)
  rw[show u=1 by omega,mO] at A
  apply hc
  rw[A]
  exact(h.isolate i).symm.coprime_dvd_left hd
 have hp:0<top M E f*rest id n i:=
  mP (top_pos h.markers.pos h.markers.large) (pp
   fun k _=>Nz.trans (h.pos k))
 obtain⟨rfl,ha⟩:=(h.clean i).2.2 d (Nme.mpr ⟨hd,hp.ne'⟩) 0
  (zL _) (Oi rfl) u B U (by simpa[<-e] using hq)
 obtain⟨j,_,rfl⟩:=mi.mp (ha rfl)
 refine⟨marker (f j),mi.mpr ⟨j,mU _,rfl⟩,e.trans ?_⟩
 unfold carrier
 ring
lemma absent(i:FF m)(j:FF L):
  ¬carrier (n i) (marker (f j))∣whole M E f n:=by
 let q:=carrier (n i) (marker (f j))
 have sep (a:N) (ha:0<a) (H:a<q):(NC q) a:=
  (h.prime i j).coprime_iff_not_dvd.mpr (fun hv=>H.not_ge (LD ha hv))
 apply(h.prime i j).coprime_iff_not_dvd.mp
 refine Cmu (Cmu ?_ ?_) ?_
 · exact sep M h.markers.pos ((h.markers.larger j).trans ((h.sizes i j).trans (h.high i j i)))
 · refine N.coprime_prod_right_iff.mpr fun k _=>?_
   have hq:=(h.sizes i k).trans (h.high i j i)
   exact(sep (f k) (Nz.trans (h.markers.large k))
    (lTT (by unfold marker;omega) hq)).mul_right
    ((sep _ (h.markers.prime k).pos hq).pow_right E)
 · exact N.coprime_prod_right_iff.mpr fun k _ =>
    sep (n k) (Nz.trans (h.pos k)) (h.high i j k)
lemma row(i:FF m):Row (whole M E f n) (n i) (Rset f):=by
 refine⟨Nz.trans (h.pos i),?_,?_,?_⟩
 · intro r hr
   obtain⟨j,_,rfl⟩:=mi.mp hr
   exact h.prime i j
 · intro r hr
   obtain⟨j,_,rfl⟩:=mi.mp hr
   exact h.absent i j
 · obtain⟨p,hp,hd⟩:=eD (h.pos i).ne'
   refine⟨p,hp,hd,?_,?_,?_⟩
   · intro hs
     rw[whole_eq i] at hs
     exact SQ.mp (h.clean i).1 _ hp
      (((h.isolate i).coprime_dvd_left hd).mul_left ((h.isolate i).coprime_dvd_left hd)
       |>.dvd_of_dvd_mul_left hs)
   · intro H
     have hc:(p-1).Coprime (∏k,n k):=by
      refine N.coprime_prod_right_iff.mpr fun k _=>?_
      by_contra hh
      obtain⟨r,hr,e⟩:=h.touch hp H k hh
      obtain⟨j,_,rfl⟩:=mi.mp hr
      exact(h.high k j i).not_ge (e ▸ LD (Nz.trans (h.pos i)) hd)
     have A:=h.markers.pred_small hp (hc.dvd_of_dvd_mul_right H)
     have ht:=mP h.markers.pos (pp (s:=Fu) (f:=f)
      (fun j _=>Nz.trans (h.markers.large j)))
     exact(h.far i p hp hd).not_ge (LD ht A)
   · intro q hq H P
     exact h.touch hq H i (N.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,P,hd⟩)
end Panel
end
section
open Finset
lemma count_product{m CC:N}{n:FF m->N}(hp:∀i,1<n i)
  (h:∀i,(n i).primeFactors.card<=CC):
  (∏i,n i).primeFactors.card<=CC*m:=by
 have hs:(∏i,n i).primeFactors ⊆ Fu.biUnion fun i=>(n i).primeFactors:=by
  intro p hq
  obtain⟨P,hd,_⟩:=mf.mp hq
  obtain⟨i,I,hd⟩:=(P.prime.dvd_finsetProd_iff _).mp hd
  exact Fm.mpr ⟨i,I,mf.mpr
   ⟨P,hd,(Nz.trans (hp i)).ne'⟩⟩
 exact(Fc hs).trans (by
  simpa[mc] using CM (Fu:Fs (FF m))
   (fun i=>(n i).primeFactors) CC (fun i _=>h i))
namespace Panel
variable {t L m E CC:N}{f:FF L->N}{n:FF m->N}
variable (h:Panel (seed t L m) E f n)
include h
lemma cross:(∏j,f j).Coprime (∏i,n i):=by
 have hd:(∏j,f j)∣top (seed t L m) E f:=by
  rw[top_eq]
  exact dv (Dv _ _) _
 exact(h.across.coprime_dvd_right hd).symm
lemma factors(hL:0<L):Factors t (Rset f) (Fn n):=by
 have hd:t*2∣seed t L m:=by simpa using seed_dvd (t:=t) (m:=m) hL
 have ht:seed t L m∣top (seed t L m) E f:=DR _ _
 constructor
 · intro r hr
   obtain⟨i,_,rfl⟩:=mi.mp hr
   simp[marker]
 · rw[h.markers.sup_eq,NI]
   exact⟨h.cross,h.markers.sf,h.sf⟩
 · rw[h.markers.sup_eq]
   exact(h.markers.separate.coprime_dvd_right hd).symm.mul_right
    (h.across.coprime_dvd_right (hd.trans ht)).symm
 · intro r hr
   obtain⟨i,_,rfl⟩:=mi.mp hr
   rw[h.markers.sup_eq]
   refine(h.markers.msep i |>.coprime_dvd_right hd).mul_right
    ((N.coprime_prod_right_iff.mpr fun k _=>h.markers.pair i k).mul_right ?_)
   apply NC.symm
   apply h.across.coprime_dvd_right
   exact dr (((Df _ h.markers.pow.ne').trans (Dv _ _)).trans
    (Fd (fun j=>mult E (f j)) (mU i))) _
lemma config(hL:0<L)(F:∀j,(f j).primeFactors.card<=CC)
  (hn:∀i,(n i).primeFactors.card<=CC):
  Configuration t CC L m E (Rset f) (Fn n):=by
 refine⟨h.markers.size,Lle,h.markers.columns,?_,h.factors hL,?_⟩
 · intro x hx
   obtain⟨i,rfl⟩:=Li.mem_ofFn.mp hx
   rw[h.markers.total_top]
   exact h.row i
 · rw[h.markers.sup_eq,h.cross.primeFactors_mul,md,AC (CC*m)]
   exact(FL _ _).trans (na (count_product h.markers.large F)
    (count_product h.pos hn))
end Panel
end
section
open Finset Function
open scoped Classical
structure Rect(j ZZ y v x M L E:N):Prop where
 dim:0<L
 pos:0<M
 pow:0<E
 hz:0<ZZ
 hy:ZZ<=y
 hv:2+(y+1)*L<=v
 hx:v<=x
 pad:512<=tower j 1
 sm:M<tower j 1
 fix:fixed M E L<tower j 1
namespace Rect
variable {j ZZ y v x M L E CC m:N}
variable (h:Rect j ZZ y v x M L E)
include h
lemma hzy:0<y:=h.hz.trans_le h.hy
lemma hyv:y+1<=v:=(NR (y+1) h.dim).trans (by have:=h.hv;omega)
lemma ybig:512<=tower j y:=h.pad.trans (twLe j h.hzy)
lemma ystep:512*tower j y<=tower j v:=by
 refine lT ?_ (twLe j h.hyv)
 rw[twAdd,mc]
 exact Mt _ h.pad
lemma mark{f:FF L->N}
  (F:∀i,f i∈left (fixed M E L) j y ZZ)(I:FI f)
  (hc:Clean E M {2} (mult E) f):Markers M E f:=by
 have H:=fun i=>left_mem (F i)
 refine⟨h.pos,fun i=>ll (twGe j h.hzy) (H i).2.2.1,fun i=>(H i).1,
  fun i=>(H i).2.1,?_,I,hc,?_,?_,h.pow⟩
 · intro i
   exact h.fix.trans_le ((twLe j h.hzy).trans
    ((H i).2.2.1.trans (by unfold marker;omega)))
 · intro i
   exact(H i).2.2.2.2.coprime_smaller h.pos (h.sm.trans_le (twLe j h.hz))
 · intro i
   exact h.sm.trans_le ((twLe j h.hzy).trans
    ((H i).2.2.1.trans (by unfold marker;omega)))
lemma far{f:FF L->N}(F:∀i,f i∈left (fixed M E L) j y ZZ):
  M*(∏i,f i)+1<tower j v:=by
 have u:(∏i,f i)<=tower j ((y+1)*L):=by
  rw[twMul]
  refine(pr Fu f (tower j (y+1)) ?_).trans_eq (by simp)
  intro i _
  have I:=(left_mem (F i)).2.2.2.1
  rw[twAdd]
  nlinarith[h.pad,twPos j y]
 have hm:=NM h.sm.le u
 refine ll ?_ (twLe j h.hv)
 rw[twAdd,twAdd j 1 1]
 have A:=h.pad
 have H:=twPos j ((y+1)*L)
 have hx:1<=tower j 1*tower j ((y+1)*L):=mP (twPos _ _) H
 nlinarith[mu (tower j 1*tower j ((y+1)*L)) A]
lemma panel{f:FF L->N}{n:FF m->N}
  (F:∀i,f i∈left (fixed M E L) j y ZZ)(I:FI f)
  (hc:Clean E M {2} (mult E) f)
  (hn:∀i,n i∈common (right j x v) f)
  (hd:Clean E (top M E f) (slopes f) id n):Panel M E f n:=by
 have hm:=h.mark F I hc
 have hr (i):=mF.mp (mF.mp (hn i)).1
 have hx:=h.hyv.trans h.hx
 have hv:y<=v:=N.le_of_succ_le h.hyv
 have ht (k):marker (f k)<tower j v:=by
  have u:=(left_mem (F k)).2.2.2.1
  unfold marker
  have:=h.ystep
  omega
 refine⟨hm,fun i=>ll (twGe j (by omega:0<x)) (hr i).2.1,
  hd,?_,?_,?_,?_,?_⟩
 · intro i k
   have H:=(mF.mp (hn i)).2 k
   unfold linked at H
   unfold carrier
   rwa [MRC]
 · intro i
   have u:=(hr i).2.2
   refine(u.coprime_smaller h.pos (h.sm.trans_le (twLe j (h.hzy.trans_le hv)))).mul_right
    (N.coprime_prod_right_iff.mpr fun k _=>?_)
   exact(u.coprime_smaller (Nz.trans (hm.large k))
    (lTT (by unfold marker;omega) (ht k))).mul_right
    ((u.coprime_smaller (hm.prime k).pos (ht k)).pow_right E)
 · intro i p hq hd
   have H:=(h.far F).trans_le ((hr i).2.2 p hq hd)
   omega
 · intro i k
   exact(ht k).trans_le ((twLe j h.hx).trans (hr i).2.1)
 · intro i k l
   have u:=MR.mp (hr l).1
   have hl:=h.ybig.trans (left_mem (F k)).2.2.1
   have hb:512<= marker (f k):=by unfold marker;omega
   unfold carrier
   nlinarith[NM (hr i).2.1 hb]
end Rect
end
section
open Finset Function
open scoped Classical
def rangeCap(y x E L m:N):=1+(y+1)*(E+1)*L+(x+1)*m
def factorCap(M CC E L m:N):=tau M*(2^CC*(E+1))^L*(2^CC)^m
variable {j ZZ y v x M L m E CC:N}
lemma range_large(h:0<L):y+1<=rangeCap y x E L m:=by
 have A:y+1<=(y+1)*(E+1):=NR _ (by omega)
 have B:=NR ((y+1)*(E+1)) h
 unfold rangeCap
 omega
namespace Rect
variable (h:Rect j ZZ y v x M L E)
include h
lemma column_family(hc:y+1<=ZZ*CC):
  Family j y (rangeCap y x E L m) ZZ L M (factorCap M CC E L m) L {2}
   (left (fixed M E L) j y ZZ) (mult E):=by
 have B:=range_large (m:=m) (y:=y) (x:=x) (E:=E) h.dim
 refine build_family (a:=(y+1)*(E+1)) (J:=2^CC*(E+1)) (b:=1)
  (by positivity) ?_ ?_ (left_fits h.hz lr h.hy)
  (fun n hn=>left_block h.hz h.hy hc h.pad hn) h.sm.le
  (by unfold rangeCap;omega) (NR _ (by positivity))
 · refine⟨by simp,?_⟩
   intro a ha
   obtain rfl:=mem_singleton.mp ha
   exact⟨by decide,twGe j (by omega)⟩
 · rw[Fca];exact h.dim
lemma from_f{f:FF L->N}(hc:y+1<=ZZ*CC)(c:x+1<=v*CC)
  (F:∀i,f i∈left (fixed M E L) j y ZZ)(I:FI f)
  (H:Clean E M {2} (mult E) f):
  Family j x (rangeCap y x E L m) ZZ L (top M E f) (factorCap M CC E L m) m (slopes f)
   (common (right j x v) f) id:=by
 have z:=h.hy.trans ((NS y).trans h.hyv)
 have b:=range_large (m:=m) (y:=y) (x:=x) (E:=E) h.dim
 have hp:=product_bounds (f:=f) (g:=fun i=>mult E (f i))
  (by positivity:0<2^CC*(E+1)) (fun i=>left_block h.hz h.hy hc h.pad (F i)) Fu
 obtain⟨_,_,B,ht⟩:=hp
 have hb:top M E f<=tower j (1+(y+1)*(E+1)*L):=by
  rw[twAdd]
  exact NM h.sm.le B
 have t:tau (top M E f)<=tau M*(2^CC*(E+1))^L:=
  (tau_mul_le _ _).trans (Mt _ (ht (fun i=>(H i).1)))
 have A:=lT (by decide:64<=512) h.pad
 exact build_family (J:=2^CC) (a:=x+1) (by positivity)
  (small_slopes b A (fun i=>⟨f i,F i⟩)) (slopes_card I).le
  (common_fits h.hz z h.hx f) (fun _ hn=>right_block h.hz z c h.pad (mF.mp hn).1)
  hb lr (mu _ t)
set_option maxHeartbeats 900000 in
lemma assemble(J:0<j)(hc:y+1<=ZZ*CC)(c:x+1<=v*CC)
  (hb:Budget j (rangeCap y x E L m) ZZ L E (factorCap M CC E L m))
  (Y:Bounds j y (rangeCap y x E L m) ZZ L)
  (X:Bounds j x (rangeCap y x E L m) ZZ L)
  (G:Gap j L y x)(g:(m:R)*badRate j x (L+2) L<goalRate j x L)
  (hp:(tower j y:R)<=(j:R)^2*((left (fixed M E L) j y ZZ).card*(stp j:R)^2))
  (D:(tower j (y+x):R)<=(j:R)^4 *
   (edges (left (fixed M E L) j y ZZ) (right j x v)*(stp j:R)^4)):
  ∃(f:FF L->N) (n:FF m->N),Panel M E f n ∧
   (∀i,(f i).primeFactors.card<=CC) ∧ ∀i,(n i).primeFactors.card<=CC:=by
 have z:=h.hy.trans ((NS y).trans h.hyv)
 obtain⟨f,F,I,H,u⟩:=col_extract J h.dim h.hz z h.hx (range_large h.dim)
  ((by decide:64<=512).trans h.pad) hb Y X G (h.column_family hc) hp D
 obtain⟨n,hn,hd⟩:=row_extract J h.hz hb X (h.from_f hc c F I H)
  (slopes_card I) g u
 refine⟨f,n,h.panel F I H hn hd,?_,?_⟩
 · intro i
   obtain⟨B,A,hr,_⟩:=left_fits h.hz lr h.hy _ (F i)
   exact omega_bound hr (by omega) A hc h.pad h.hz
 · intro i
   obtain⟨B,A,hr,_⟩:=right_fits (h.hz.trans_le z) lr h.hx _
    (mF.mp (hn i)).1
   exact omega_bound hr (by omega) A c h.pad (h.hz.trans_le z)
end Rect
end
section
open Filter
set_option maxHeartbeats 1200000 in
lemma supply:Supply:=by
 obtain⟨s,hs⟩:=lowS_exists
 let a:=4*(s+1)
 refine⟨a+1,?_⟩
 intro t L m E ht hL _hm e
 obtain⟨ZZ,hz,hb⟩:=bounds_exist L
 let M:=seed t L m
 let y:=a*ZZ
 let v:=2+(y+1)*L
 let x:=a*v
 let w:=fixed M E L
 let B:=rangeCap y x E L m
 let K:=factorCap M (a+1) E L m
 have D:0<M:=by unfold M seed;positivity
 have W:Modulus w:=fixed_mod M E L
 have hy:ZZ<=y:=Le _ (by unfold a;omega)
 have hv:y+1<=v:=(NR (y+1) hL).trans (by unfold v;omega)
 have hx:v<=x:=Le _ (by unfold a;omega)
 have V:0<v:=by unfold v;omega
 have F:(1+ZZ*s)*4<=y:=by unfold y a;nlinarith
 have X:(1+y+v*s)*4<=y+x:=by unfold x a;nlinarith
 have hc:y+1<=ZZ*(a+1):=by unfold y;nlinarith
 have c:x+1<=v*(a+1):=by unfold x;nlinarith
 suffices hp:∀ᶠ _j:N in FT,∃RR rows,Configuration t (a+1) L m E RR rows by
  exact hp.exists.choose_spec
 filter_upwards [fe (0:N),
  (tower_lim (by decide:0<1)).eventually_ge_atTop (512+M+w),
  budgets B L K E hz,hb B y hy,hb B x (by omega),graph_gap hL (hz.trans_le hy) x,
  goal_gt m x L,first_lower hs W hz F,edge_lower hs W hz V F X]
  with j hj hbig hbudget H A hg hg' hp he
 have h:Rect j ZZ y v x M L E:=
  ⟨hL,D,e,hz,hy,lr,hx,by omega,by omega,show w<_ by omega⟩
 obtain⟨f,n,hp,G,hn⟩:=h.assemble hj hc c hbudget H A hg hg' hp he
 exact⟨_,_,hp.config hL G hn⟩
end
end A305058.Sift
end
theorem OMA.solution:type_of% @OMA.S_oeis_a305058.main:=
 A305058.of_supply A305058.Sift.supply
