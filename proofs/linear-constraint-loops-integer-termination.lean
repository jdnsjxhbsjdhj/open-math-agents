import OMAStatements.S_linear_constraint_loops_integer_termination
import Mathlib

/-!
Disproof of `linear-constraint-loops-integer-termination`.

Based on T. Karimov, J. Ouaknine, and J. Worrell,
Termination is Undecidable for Linear Constraint Loops over the Integers
(hexagon:2612.07295v1, December 2026), reducing the halting problem
(`ComputablePred.halting_problem 0`) via a register machine, a base-`2^K`
Lucas-mask Diophantine encoding using Mathlib's `Dioph.pow_dioph`, and the
Karimov--Ouaknine--Worrell two-clock linear-constraint loop construction.
-/
namespace bF
open BigOperators
open Primrec renaming beq->gA,cond->jq,const->o,decode->kl,encode->b6,encode_iff->cV,eq->b2,fst->D,id->es,ite->b3,list_append->cd,list_cons->F,list_foldl->b7,list_length->cp,list_map->bD,list_range->br,nat_add->I,nat_bodd->il,nat_div2->gN,nat_iff->kf,nat_lt->ha,nat_max->ke,nat_mul->aP,nat_sub->gd,not->kC,option_casesOn->dG,option_getD->jP,option_some->gj,pair->E,snd->y,succ->bn
open List renaming append_assoc->cJ,filter_cons->fv,flatMap_append->hW,flatMap_singleton->jR,foldl_cons->e6,getD_eq_default->j4,getElem_append_left->aG,getElem_append_right->aT,getElem_cons_succ->jQ,getElem_idxOf->kg,getElem_mem->a7,getElem_of_eq->eZ,getElem_replicate->e7,idxOf_lt_length_of_mem->fp,length_append->dn,length_cons->el,length_flatMap->j7,length_map->eA,length_nil->he,length_replicate->hD,length_singleton->f4,map_append->gk,map_congr_left->dK,map_cons->bs,map_map->fr,map_nil->ca,map_singleton->gE,mem_append->az,mem_cons->an,mem_cons_of_mem->a1,mem_cons_self->fQ,mem_flatMap->a3,mem_iff_getElem->d2,mem_map->g3,mem_nil_iff->ao,mem_range->aj,mem_replicate->dW,mem_singleton->dp,nodup_cons->kx,nodup_nil->kD,not_mem_nil->kq,range->Z,range_succ->e5,replicate->aI,sum_append->gl,sum_cons->bz,sum_nil->cb,sum_singleton->gF,zipIdx_cons->iH
open Finset renaming abs_sum_le_sum_abs->fB,add_sum_erase->jS,mem_erase->kh,mem_filter->bg,mem_range->al,mem_univ->dk,mul_sum->bI,range->C,range_mono->gK,single_le_sum->dt,sum_add_distrib->bh,sum_comm->iI,sum_congr->av,sum_const->iq,sum_eq_single->aQ,sum_eq_zero->aF,sum_le_sum->cx,sum_le_sum_of_subset_of_nonneg->dc,sum_mul->iV,sum_nonneg->d3,sum_pair->dH,sum_range_add->gf,sum_range_succ->ap,sum_range_succ'->jD,sum_sub_distrib->jC,univ->jJ
open Nat renaming add_le_add->kM,add_mod->kU,add_mul_div_left->eI,add_mul_mod_self_left->dX,add_one_ne_zero->fH,add_sub_cancel->cQ,add_sub_cancel_left->bU,add_zero->kQ,bit->gB,bodd_mul->it,bodd_succ->kO,cast_add->gv,cast_nonneg->aX,cast_sub->ir,choose->cu,choose_eq_zero_of_lt->gY,div2_val->is,div_add_mod->kF,div_div_eq_div_mul->dP,div_eq_of_lt->cy,div_one->kV,div_self->kR,exists_testBit_of_ne_zero->bl,find->bv,find_min->eV,find_min'->jE,find_spec->bJ,ge_two_pow_of_testBit->jF,le_add_right->eQ,le_mul_of_pos_left->eo,le_of_not_lt->cj,le_succ->fo,le_succ_of_le->kr,lt_of_lt_of_le->kn,lt_of_succ_lt_succ->hB,lt_succ_self->kz,lt_two_pow_self->eP,mem_rfind->jG,mod_add_div->kG,mod_eq_of_lt->ck,mod_lt->f3,mod_mod_of_dvd->ko,mul_add_div->kH,mul_add_mod->kI,mul_div_cancel_left->jT,mul_le_mul_right->b4,mul_mod_right->iF,one_le_pow->aO,one_pos->iU,pos_of_ne_zero->km,pow_le_pow_right->am,pow_lt_pow_right->dy,pow_pos->da,rfind->kZ,sqrt->i8,sqrt_le->kW,sub_add_cancel->eu,sub_add_comm->kA,sub_le->ki,sub_lt->jc,sub_mul->hK,succ_ne_zero->gg,succ_pos->kP,testBit_eq_decide_div_mod_eq->bB,testBit_lt_two_pow->ff,unpair->cC,zero_le->cI,zero_lt_one->kE,zero_lt_succ->ky,zero_mod->gw
open Option renaming bind_eq_some_iff->bO,bind_some->aL,map_some->iJ
open Part renaming bind->kX,dom_iff_mem->bE,mem_bind_iff->df,mem_map_iff->cG,mem_some_iff->gO,mem_unique->iW
open Encodable renaming decode->cq,encode->aA
open Fin renaming ext->ft,ext_iff->j5,getElem_fin->fO,sum_univ_eq_sum_range->cS
open Bool renaming false_eq_true->aK,not_false->fV,not_true->gP
open Equiv renaming intEquivNat->kj
open Int renaming negSucc->dY
open Option.some renaming injEq->ac
open _root_ renaming abs_add_le->gh,abs_mul->js,abs_nonneg->e4,abs_of_nonneg->ct,add_mul->j6,add_nonneg->iG,add_zero->a8,and_congr_right->cz,and_false->fh,and_self->jH,decide_eq_false_iff_not->fg,decide_eq_true_eq->bd,dif_neg->fC,dif_pos->aM,if_neg->af,if_pos->ay,le_max_left->gu,le_max_right->hP,le_of_eq->iT,le_of_lt->ch,le_trans->W,lt_of_le_of_lt->eW,lt_of_lt_of_le->O,lt_or_gt_of_ne->ee,mul_comm->dJ,mul_le_mul_of_nonneg_left->cD,mul_nonneg->dm,mul_one->hS,mul_zero->iS,one_mul->eF,or_false->bp,pow_add->fS,pow_mul->gM,pow_nonneg->fu,pow_succ->eX,pow_zero->iR,sq_nonneg->jb,true_and->b0,zero_add->gi,zero_mul->jI,zpow_mul->eY,zpow_natCast->cF,zpow_nonneg->fA
abbrev ak:=List
abbrev G {α β:Type} [Primcodable α] [Primcodable β] (f:α->β):Prop:=Primrec f
abbrev gL:=ℤ×ak (ℤ×ℤ)
abbrev QuadSys:=ℕ×ak gL
abbrev X:=QuadSys
def gm (x:ℕ->ℕ) (e:gL):ℤ:=e.1+(e.2.zipIdx.map λp=>p.1.1*(x p.2:ℤ)+p.1.2*(x p.2:ℤ)^2).sum
def QuadSys.HasSol (S:X):Prop:=∃x:ℕ->ℕ,(∀i,S.1<=i->x i=0)/\∀e∈S.2,gm x e=0
def ae (e:gL) (i:ℕ):ℤ×ℤ:=e.2.getD i (0,0)
lemma e8 (k:ℕ) (x:ℕ->ℕ) (e:gL) (D:e.2.length<=k):
 gm x e=e.1+∑ i:Fin k,((ae e i).1*(x i:ℤ)+(ae e i).2*(x i:ℤ)^2):=by
 unfold gm ae;congr 1
 have w:∀(g:ak (ℤ×ℤ)) (d:ℕ),(g.zipIdx d).map (λp=>p.1.1*(x p.2:ℤ)+p.1.2*(x p.2:ℤ)^2)=(Z g.length).map (λi=>
   (g.getD i (0,0)).1*(x (d+i):ℤ)+(g.getD i (0,0)).2*(x (d+i):ℤ)^2):=by
  intro g
  induction g with
  | nil=>intro d;simp
  | cons a t ih=>
   intro d;simp[iH,List.range_succ_eq_map,ih (d+1),add_comm,add_left_comm]
 rw[w e.2 0];simp only[gi]
 have y:((Z e.2.length).map λi=>
  (e.2.getD i (0,0)).1*(x i:ℤ)+(e.2.getD i (0,0)).2*(x i:ℤ)^2).sum=
  ∑ i∈C e.2.length,((e.2.getD i (0,0)).1*(x i:ℤ)+(e.2.getD i (0,0)).2*(x i:ℤ)^2):=by
  let m:ℕ->ℤ:=λi=>(e.2.getD i (0,0)).1*(x i:ℤ)+(e.2.getD i (0,0)).2*(x i:ℤ)^2;change ((Z e.2.length).map m).sum=∑ i∈C e.2.length,m i;generalize e.2.length=d
  induction d with
  | zero=>simp
  | succ d ih=>rw[e5,gk,gl,gE,
   gF,ap,ih]
 have q:∑ i∈C e.2.length,((e.2.getD i (0,0)).1*(x i:ℤ)+(e.2.getD i (0,0)).2*(x i:ℤ)^2)=∑ i∈C k,((e.2.getD i (0,0)).1*(x i:ℤ)+(e.2.getD i (0,0)).2*(x i:ℤ)^2):=by
  apply Finset.sum_subset (gK D);intro i _ o;simp only[al,not_lt] at o;rw[j4 e.2 (0,0) o];simp
 rw[y,q,<-cS]
structure ClockState where
 c6:ℕ
 c7:ℕ
 c8:ℕ
abbrev fn:=ClockState
def ClockState.zero:fn:=⟨0,0,0⟩
def ClockState.sum (s:fn):ℕ:=s.c6+s.c7+s.c8
def eG (s g:fn) (o k m d:ℕ):Prop:=g.c6+d=64*s.c6+o/\g.c7+d=128*s.c7+k/\g.c8+d=256*s.c8+m
lemma gn {T:ℕ} (c g k:ℕ->ℕ) (d:ℚ) (D:0<d) (r:ℤ) (q:c 0=0) (w:c T=0) (E:∀t < T,(c (t+1):ℚ)+(k t:ℚ)=d*(c t:ℚ)+(g t:ℚ)):
 ∑ t∈C T,(k t:ℚ)*d^(r-(t:ℤ))=
 ∑ t∈C T,(g t:ℚ)*d^(r-(t:ℤ)):=by
 have H:d≠0:=ne_of_gt D
 have F:∀t < T,(k t:ℚ)*d^(r-(t:ℤ))-(g t:ℚ)*d^(r-(t:ℤ))=(c t:ℚ)*d^(r+1-(t:ℤ))-(c (t+1):ℚ)*d^(r+1-((t+1:ℕ):ℤ)):=by
  intro t m;have L:=E t m;have o:(k t:ℚ)-(g t:ℚ)=d*(c t:ℚ)-(c (t+1):ℚ):=by linarith
  have I:d*d^(r-(t:ℤ))=d^(r+1-(t:ℤ)):=by
   rw[<-zpow_one_add₀ H];congr 1;ring
  have y:r+1-((t+1:ℕ):ℤ)=r-(t:ℤ):=by push_cast;ring
  rw[<-sub_mul,o,sub_mul,y,dJ d (c t:ℚ),mul_assoc,I]
 have J:∑ t∈C T,((k t:ℚ)*d^(r-(t:ℤ))-(g t:ℚ)*d^(r-(t:ℤ)))=0:=by
  rw[av rfl (λt m=>F t (al.mp m))];rw[Finset.sum_range_sub' (λt=>(c t:ℚ)*d^(r+1-(t:ℤ))) T];simp[q,w]
 rw[jC] at J;linarith
lemma hg {T t₀ j:ℕ} (Y:1<=j) (g:ℕ->ℕ) (aa:∀t,g t<=1) (D:∀t ≤ t₀,g t=0) (r:ℤ):
 ∑ t∈C T,(g t:ℚ)*((2:ℚ)^j)^(r-(t:ℤ))<=((2:ℚ)^j)^(r-(t₀:ℤ))/((2:ℚ)^j-1):=by
 set b:ℚ:=(2:ℚ)^j
 have ar:(2:ℚ)<=b:=by
  dsimp[b];have:(2:ℕ)^1<=2^j:=am (by norm_num) Y;have:((2^1:ℕ):ℚ)<=((2^j:ℕ):ℚ):=Nat.cast_le.mpr this;simpa using this
 have k:0<b:=by linarith
 have E:0<b-1:=by linarith
 have Q:∑ t∈C T,(g t:ℚ)*b^(r-(t:ℤ))<=∑ d∈C T,b^(r-(t₀:ℤ))*(b⁻¹)^(d+1):=by
  have M:∑ t∈C T,(g t:ℚ)*b^(r-(t:ℤ))=∑ t∈(C T).filter (λt=>t₀<t),(g t:ℚ)*b^(r-(t:ℤ)):=by
   symm;apply Finset.sum_filter_of_ne;intro t _ o;by_contra w;have:t<=t₀:=cj w;simp[D t this] at o
  rw[M]
  have I:∑ t∈(C T).filter (λt=>t₀<t),(g t:ℚ)*b^(r-(t:ℤ))<=∑ t∈(C T).filter (λt=>t₀<t),b^(r-(t₀:ℤ))*(b⁻¹)^(t-t₀):=by
   apply cx;intro t m;have q:t₀<t:=(bg.mp m).2;have an:(g t:ℚ)<=1:=by exact_mod_cast aa t
   have H:b^(r-(t:ℤ))=b^(r-(t₀:ℤ))*(b⁻¹)^(t-t₀):=by
    rw[inv_pow,<-cF,<-zpow_neg,<-zpow_add₀ (ne_of_gt k)];congr 1;omega
   rw[H];have ag:0<=b^(r-(t₀:ℤ))*(b⁻¹)^(t-t₀):=dm (fA (ch k) _) (fu (inv_nonneg.mpr (ch k)) _);nlinarith
  refine I.trans ?_
  have ab:∑ t∈(C T).filter (λt=>t₀<t),b^(r-(t₀:ℤ))*(b⁻¹)^(t-t₀)=∑ d∈((C T).filter (λt=>t₀<t)).image (λt=>t-t₀-1),b^(r-(t₀:ℤ))*(b⁻¹)^(d+1):=by
   symm;rw[Finset.sum_image]
   . refine av rfl λt m=>?_
     have q:t₀<t:=(bg.mp m).2;congr 2;omega
   . intro x y J R N
     have ai:t₀<x:=(bg.mp y).2;have ap:t₀<J:=(bg.mp R).2;dsimp only at N;omega
  rw[ab];apply dc
  . intro d ae
    rcases Finset.mem_image.mp ae with⟨t,m,rfl⟩
    have aj:t<T:=al.mp (bg.mp m).1;have q:t₀<t:=(bg.mp m).2;exact al.mpr (by omega)
  . intro d _ _
    exact dm (fA (ch k) _) (fu (inv_nonneg.mpr (ch k)) _)
 refine Q.trans ?_;rw[<-bI]
 have L:∑ d∈C T,(b⁻¹)^(d+1)<=1/(b-1):=by
  have F:∑ d∈C T,(b⁻¹)^d=(1-(b⁻¹)^T)/(1-b⁻¹):=by
   have o:b⁻¹≠1:=by
    intro h;have:b=1:=by rw[<-inv_inv b,h,inv_one]
    linarith
   rw[geom_sum_eq o];have ad:b⁻¹-1≠0:=sub_ne_zero.mpr o;have V:1-b⁻¹≠0:=sub_ne_zero.mpr o.symm;rw[div_eq_div_iff ad V];ring
  have Z:∑ d∈C T,(b⁻¹)^(d+1)=b⁻¹*∑ d∈C T,(b⁻¹)^d:=by
   rw[bI];exact av rfl λd _=>by ring
  rw[Z,F];have ao:(0:ℚ)<=(b⁻¹)^T:=fu (inv_nonneg.mpr (ch k)) T
  have U:b⁻¹*((1-(b⁻¹)^T)/(1-b⁻¹))=(1-(b⁻¹)^T)/(b-1):=by
   field_simp
  rw[U];exact div_le_div_of_nonneg_right (by linarith) (ch E)
 calc b^(r-(t₀:ℤ))*∑ d∈C T,(b⁻¹)^(d+1)
       <=b^(r-(t₀:ℤ))*(1/(b-1)):=cD L (fA (ch k) _)
 _=b^(r-(t₀:ℤ))/(b-1):=by ring
lemma iX (d:ℤ) (m:d≠0):
 max ((2:ℚ)^(6*d)) ((2:ℚ)^(8*d))/4<=((2:ℚ)^d)^6*((2:ℚ)^d-1)^2:=by
 set x:ℚ:=(2:ℚ)^d;have g:0<x:=zpow_pos (by norm_num) d
 have w:(2:ℚ)^(6*d)=x^6:=by
  rw[show (6:ℤ)*d=d*(6:ℕ) by ring,eY,cF]
 have o:(2:ℚ)^(8*d)=x^8:=by
  rw[show (8:ℤ)*d=d*(8:ℕ) by ring,eY,cF]
 rw[w,o];rcases ee m with C|E
 . have y:x<=1/2:=by
    have:(2:ℚ)^d<=(2:ℚ)^(-1:ℤ):=zpow_le_zpow_right₀ (by norm_num) (by omega);norm_num at this;exact this
   have k:max (x^6) (x^8)=x^6:=max_eq_left (by
     have:x^2<=1:=by nlinarith
     nlinarith [fu (ch g) 6])
   rw[k];have q:(1/4:ℚ)<=(x-1)^2:=by nlinarith
   nlinarith [fu (ch g) 6]
 . have D:(2:ℚ)<=x:=by
    have:(2:ℚ)^(1:ℤ)<=(2:ℚ)^d:=zpow_le_zpow_right₀ (by norm_num) (by omega);norm_num at this;exact this
   have k:max (x^6) (x^8)=x^8:=max_eq_right (by
     have:1<=x^2:=by nlinarith
     nlinarith [fu (ch g) 6])
   rw[k];have q:x^2/4<=(x-1)^2:=by nlinarith
   nlinarith [fu (ch g) 6]
lemma iK {T a b c rel0 h:ℕ} (s:ℕ->fn) (H L J d:ℕ->ℕ) (b3:0<h) (b1:b=a+4*h) (bM:c=b+3*h) (bQ:c<rel0) (aj:rel0<T) (Z:s 0=ClockState.zero) (an:s T=ClockState.zero) (D:∀t < T,eG (s t) (s (t+1)) (H t) (L t) (J t) (d t)) (a2:∀t,H t<=1) (_hd7_le:∀t,L t<=1) (bD:∀t,J t<=1) (U:∀t ≤ rel0,H t=if t=a then 1 else 0) (R:∀t ≤ rel0,L t=if t=b then 1 else 0) (N:∀t ≤ rel0,J t=if t=c then 1 else 0) (aC:1<=d rel0):
 let r:=a+28*h
 rel0=r/\(∀t < r,d t=0)/\d r=2^(168*h)/\s (r+1)=ClockState.zero:=by
 intro r;have a6:a<T:=by omega
 have a0:b<T:=by omega
 have be:c<T:=by omega
 have ae:∃t,t<T/\1<=d t:=⟨rel0,aj,aC⟩;let t0:=bv ae;have av:t0<T/\1<=d t0:=bJ ae;have aA:t0<=rel0:=jE ae ⟨aj,aC⟩
 have az:∀t < t0,d t=0:=by
  intro t g;have:=eV ae g;omega
 let w:ℕ->ℕ:=λt=>if t<=rel0 then 0 else H t
 let aa:ℕ->ℕ:=λt=>if t<=rel0 then 0 else L t
 let q:ℕ->ℕ:=λt=>if t<=rel0 then 0 else J t
 have ag:∀j∈({6,7,8}:Finset ℕ),∑ t∈C T,(d t:ℚ)*((2:ℚ)^j)^((r:ℤ)-(t:ℤ))=(2:ℚ)^(168*h)+∑ t∈C T,((match j with|6=>w t|7=>aa t | _=>q t):ℚ)*((2:ℚ)^j)^((r:ℤ)-(t:ℤ)):=by
  intro j bz
  fin_cases bz
  . have g:=gn (T:=T) (λt=>(s t).c6) H d ((2:ℚ)^6) (by norm_num) (r:ℤ)
     (by simp[Z,ClockState.zero]) (by simp[an,ClockState.zero])
     (λt g=>by have:=(D t g).1;exact_mod_cast this)
    rw[g]
    have Q:∀t,(H t:ℚ)=(if t=a then 1 else 0)+(w t:ℚ):=by
     intro t;dsimp[w]
     by_cases o:t<=rel0
     . rw[ay o,U t o];split_ifs<;>norm_num
     . rw[af o,af (show t≠a by omega)];norm_num
    simp_rw [Q,j6,bh]
    congr 1;rw[aQ a]
    . simp only[ite_true,eF]
      rw[<-cF,<-eY,show ((6:ℕ):ℤ)*((r:ℤ)-(a:ℤ))=((168*h:ℕ):ℤ) by push_cast;omega,cF]
    . intro t _ I;rw[af I];ring
    . intro aK;exact absurd (al.mpr a6) aK
  . have g:=gn (T:=T) (λt=>(s t).c7) L d ((2:ℚ)^7) (by norm_num) (r:ℤ)
     (by simp[Z,ClockState.zero]) (by simp[an,ClockState.zero])
     (λt g=>by have:=(D t g).2.1;exact_mod_cast this)
    rw[g]
    have Q:∀t,(L t:ℚ)=(if t=b then 1 else 0)+(aa t:ℚ):=by
     intro t;dsimp[aa]
     by_cases o:t<=rel0
     . rw[ay o,R t o];split_ifs<;>norm_num
     . rw[af o,af (show t≠b by omega)];norm_num
    simp_rw [Q,j6,bh]
    congr 1;rw[aQ b]
    . simp only[ite_true,eF]
      rw[<-cF,<-eY,show ((7:ℕ):ℤ)*((r:ℤ)-(b:ℤ))=((168*h:ℕ):ℤ) by push_cast;omega,cF]
    . intro t _ F;rw[af F];ring
    . intro bA;exact absurd (al.mpr a0) bA
  . have g:=gn (T:=T) (λt=>(s t).c8) J d ((2:ℚ)^8) (by norm_num) (r:ℤ)
     (by simp[Z,ClockState.zero]) (by simp[an,ClockState.zero])
     (λt g=>by have:=(D t g).2.2;exact_mod_cast this)
    rw[g]
    have Q:∀t,(J t:ℚ)=(if t=c then 1 else 0)+(q t:ℚ):=by
     intro t;dsimp[q]
     by_cases o:t<=rel0
     . rw[ay o,N t o];split_ifs<;>norm_num
     . rw[af o,af (show t≠c by omega)];norm_num
    simp_rw [Q,j6,bh]
    congr 1;rw[aQ c]
    . simp only[ite_true,eF]
      rw[<-cF,<-eY,show ((8:ℕ):ℤ)*((r:ℤ)-(c:ℤ))=((168*h:ℕ):ℤ) by push_cast;omega,cF]
    . intro t _ M;rw[af M];ring
    . intro bC;exact absurd (al.mpr be) bC
 set x:ℕ->ℚ:=λt=>(2:ℚ)^((r:ℤ)-(t:ℤ));set k:ℕ->ℚ:=λt=>max ((2:ℚ)^(6*((r:ℤ)-(t:ℤ)))) ((2:ℚ)^(8*((r:ℤ)-(t:ℤ))));set E:ℚ:=∑ t∈C T,(w t:ℚ)*((2:ℚ)^6)^((r:ℤ)-(t:ℤ));set ar:ℚ:=∑ t∈C T,(aa t:ℚ)*((2:ℚ)^7)^((r:ℤ)-(t:ℤ));set ab:ℚ:=∑ t∈C T,(q t:ℚ)*((2:ℚ)^8)^((r:ℤ)-(t:ℤ));have bc:∑ t∈C T,(d t:ℚ)*((2:ℚ)^6)^((r:ℤ)-(t:ℤ))=(2:ℚ)^(168*h)+E:=ag 6 (by simp);have bP:∑ t∈C T,(d t:ℚ)*((2:ℚ)^7)^((r:ℤ)-(t:ℤ))=(2:ℚ)^(168*h)+ar:=ag 7 (by simp);have b2:∑ t∈C T,(d t:ℚ)*((2:ℚ)^8)^((r:ℤ)-(t:ℤ))=(2:ℚ)^(168*h)+ab:=ag 8 (by simp);have bO:0<=E:=d3 λt _=>dm (aX _) (fA (by norm_num) _);have bE:0<=ar:=d3 λt _=>dm (aX _) (fA (by norm_num) _);have bG:0<=ab:=d3 λt _=>dm (aX _) (fA (by norm_num) _)
 have bH:E<=k t0/63:=by
  have:=hg (T:=T) (t₀:=t0) (j:=6) (by norm_num) w (λt=>by dsimp[w];split_ifs<;>[norm_num;exact a2 t]) (λt g=>by dsimp[w];rw[ay (W g aA)]) (r:ℤ)
  have ap:((2:ℚ)^6)^((r:ℤ)-(t0:ℤ))=(2:ℚ)^(6*((r:ℤ)-(t0:ℤ))):=by
   rw[<-cF,<-eY];rfl
  rw[ap,show (2:ℚ)^6-1=63 by norm_num] at this;have aV:(2:ℚ)^(6*((r:ℤ)-(t0:ℤ)))<=k t0:=gu _ _;change ∑ t∈C T,(w t:ℚ)*((2:ℚ)^6)^((r:ℤ)-(t:ℤ))<=k t0/63;linarith
 have bR:ab<=k t0/63:=by
  have:=hg (T:=T) (t₀:=t0) (j:=8) (by norm_num) q (λt=>by dsimp[q];split_ifs<;>[norm_num;exact bD t]) (λt g=>by dsimp[q];rw[ay (W g aA)]) (r:ℤ)
  have ap:((2:ℚ)^8)^((r:ℤ)-(t0:ℤ))=(2:ℚ)^(8*((r:ℤ)-(t0:ℤ))):=by
   rw[<-cF,<-eY];rfl
  rw[ap] at this;have aV:(2:ℚ)^(8*((r:ℤ)-(t0:ℤ)))<=k t0:=hP _ _;have bx:(2:ℚ)^8-1=255:=by norm_num
  rw[bx] at this;have bK:0<=k t0:=W (fA (by norm_num) _) (gu _ _);change ∑ t∈C T,(q t:ℚ)*((2:ℚ)^8)^((r:ℤ)-(t:ℤ))<=k t0/63;linarith
 have bF:∑ t∈C T,(d t:ℚ)*(x t^6*(x t-1)^2)=E-2*ar+ab:=by
  have aN:∀t,(d t:ℚ)*(x t^6*(x t-1)^2)=(d t:ℚ)*((2:ℚ)^6)^((r:ℤ)-(t:ℤ)) -
    2*((d t:ℚ)*((2:ℚ)^7)^((r:ℤ)-(t:ℤ)))+
    (d t:ℚ)*((2:ℚ)^8)^((r:ℤ)-(t:ℤ)):=by
   intro t
   have aT:((2:ℚ)^6)^((r:ℤ)-(t:ℤ))=x t^6:=by
    dsimp[x];rw[<-cF,<-eY,dJ,eY,cF]
   have bm:((2:ℚ)^7)^((r:ℤ)-(t:ℤ))=x t^7:=by
    dsimp[x];rw[<-cF,<-eY,dJ,eY,cF]
   have bf:((2:ℚ)^8)^((r:ℤ)-(t:ℤ))=x t^8:=by
    dsimp[x];rw[<-cF,<-eY,dJ,eY,cF]
   rw[aT,bm,bf];ring
  simp_rw [aN,bh,jC,<-bI]
  linarith
 have bZ:∑ t∈(C T).filter (λt=>t≠r),(d t:ℚ)*k t<=(8/63:ℚ)*k t0:=by
  have o:∑ t∈(C T).filter (λt=>t≠r),(d t:ℚ)*k t/4<=∑ t∈(C T).filter (λt=>t≠r),(d t:ℚ)*(x t^6*(x t-1)^2):=by
   apply cx;intro t g;have ai:t≠r:=(bg.mp g).2;have br:(r:ℤ)-(t:ℤ)≠0:=by omega
   have bj:=iX ((r:ℤ)-(t:ℤ)) br;have bn:(0:ℚ)<=(d t:ℚ):=aX _;have:=cD bj bn;linarith
  have b6:∑ t∈(C T).filter (λt=>t≠r),(d t:ℚ)*(x t^6*(x t-1)^2)<=∑ t∈C T,(d t:ℚ)*(x t^6*(x t-1)^2):=by
   apply dc (Finset.filter_subset _ _);intro t _ _;exact dm (aX _) (dm (fu (fA (by norm_num) _) _) (jb _))
  have b4:(∑ t∈(C T).filter (λt=>t≠r),(d t:ℚ)*k t)/4=∑ t∈(C T).filter (λt=>t≠r),(d t:ℚ)*k t/4:=Finset.sum_div _ _ _;linarith
 have aD:∀t,0<k t:=λt=>O (zpow_pos (by norm_num) _) (gu _ _)
 have aP:t0=r:=by
  by_contra ai;have aY:t0∈(C T).filter (λt=>t≠r):=bg.mpr ⟨al.mpr av.1,ai⟩;have bS:(d t0:ℚ)*k t0<=∑ t∈(C T).filter (λt=>t≠r),(d t:ℚ)*k t:=dt (λt _=>dm (aX _) (ch (aD t))) aY;have bV:(1:ℚ)<=(d t0:ℚ):=by exact_mod_cast av.2
  nlinarith [aD t0]
 have bT:k t0=1:=by simp[k,aP]
 have aB:r<T:=by omega
 have bk:r<=rel0:=by omega
 have ax:d r=2^(168*h):=by
  have ca:(d r:ℚ)+∑ t∈(C T).filter (λt=>t≠r),(d t:ℚ)*((2:ℚ)^6)^((r:ℤ)-(t:ℤ))=(2:ℚ)^(168*h)+E:=by
   rw[<-bc];have aH:=jS (C T) (λt=>(d t:ℚ)*((2:ℚ)^6)^((r:ℤ)-(t:ℤ))) (al.mpr aB);rw[<-aH]
   have a3:(C T).erase r=(C T).filter (λt=>t≠r):=by
    ext t;simp[kh,bg,and_comm]
   rw[a3];simp
  have b9:∑ t∈(C T).filter (λt=>t≠r),(d t:ℚ)*((2:ℚ)^6)^((r:ℤ)-(t:ℤ))<=∑ t∈(C T).filter (λt=>t≠r),(d t:ℚ)*k t:=by
   apply cx;intro t _;apply cD _ (aX _)
   have:((2:ℚ)^6)^((r:ℤ)-(t:ℤ))=(2:ℚ)^(6*((r:ℤ)-(t:ℤ))):=by
    rw[<-cF,<-eY];rfl
   rw[this];exact gu _ _
  have bL:(d r:ℚ)<=(2:ℚ)^(168*h)+E:=by
   have b8:0<=∑ t∈(C T).filter (λt=>t≠r),(d t:ℚ)*((2:ℚ)^6)^((r:ℤ)-(t:ℤ)):=d3 λt _=>dm (aX _) (fA (by norm_num) _);linarith
  have bW:(2:ℚ)^(168*h)-(8/63:ℚ)<=(d r:ℚ):=by linarith
  have cb:E<=1/63:=by linarith
  have bi:(d r:ℚ)<(2^(168*h):ℕ)+1:=by push_cast;linarith
  have aS:((2^(168*h):ℕ):ℚ)-1<(d r:ℚ):=by push_cast;linarith
  have a7:d r<=2^(168*h):=by
   have:(d r:ℤ)<((2^(168*h):ℕ):ℤ)+1:=by exact_mod_cast bi
   omega
  have aU:2^(168*h)<=d r:=by
   have:((2^(168*h):ℕ):ℤ)-1<(d r:ℤ):=by exact_mod_cast aS
   omega
  exact le_antisymm a7 aU
 have aL:∀t ≤ r,(s t).c6=(if a<t then 64^(t-1-a) else 0)/\(s t).c7=(if b<t then 128^(t-1-b) else 0)/\(s t).c8=(if c<t then 256^(t-1-c) else 0):=by
  intro t
  induction t with
  | zero=>intro _;simp[Z,ClockState.zero]
  | succ t ih=>
   intro g;have b7:t<r:=by omega
   have aJ:t<T:=by omega
   have hprev:=ih (by omega);have m:=D t aJ;have aW:d t=0:=az t (by omega);have y:t<=rel0:=by omega
   rw[aW,U t y,R t y,N t y] at m;rcases m with⟨V,ad,Y⟩
   refine⟨?_,?_,?_⟩
   . rcases lt_trichotomy t a with I|I|I
     . rw[af (show¬(a<t+1) by omega)];rw[af (show¬(a<t) by omega)] at hprev
       rw[af (show t≠a by omega)] at V;omega
     . rw[ay (show a<t+1 by omega)];rw[af (show¬(a<t) by omega)] at hprev
       rw[ay I] at V;have:t+1-1-a=0:=by omega
       rw[this,iR];omega
     . rw[ay (show a<t+1 by omega)];rw[ay I] at hprev
       rw[af (show t≠a by omega)] at V;rw[hprev.1] at V;have:t+1-1-a=(t-1-a)+1:=by omega
       rw[this,pow_succ'];omega
   . rcases lt_trichotomy t b with F|F|F
     . rw[af (show¬(b<t+1) by omega)];rw[af (show¬(b<t) by omega)] at hprev
       rw[af (show t≠b by omega)] at ad;omega
     . rw[ay (show b<t+1 by omega)];rw[af (show¬(b<t) by omega)] at hprev
       rw[ay F] at ad;have:t+1-1-b=0:=by omega
       rw[this,iR];omega
     . rw[ay (show b<t+1 by omega)];rw[ay F] at hprev
       rw[af (show t≠b by omega)] at ad;rw[hprev.2.1] at ad;have:t+1-1-b=(t-1-b)+1:=by omega
       rw[this,pow_succ'];omega
   . rcases lt_trichotomy t c with M|M|M
     . rw[af (show¬(c<t+1) by omega)];rw[af (show¬(c<t) by omega)] at hprev
       rw[af (show t≠c by omega)] at Y;omega
     . rw[ay (show c<t+1 by omega)];rw[af (show¬(c<t) by omega)] at hprev
       rw[ay M] at Y;have:t+1-1-c=0:=by omega
       rw[this,iR];omega
     . rw[ay (show c<t+1 by omega)];rw[ay M] at hprev
       rw[af (show t≠c by omega)] at Y;rw[hprev.2.2] at Y;have:t+1-1-c=(t-1-c)+1:=by omega
       rw[this,pow_succ'];omega
 have ao:=aL r le_rfl
 have aE:s (r+1)=ClockState.zero:=by
  have m:=D r aB;have am:r<=rel0:=bk;rw[ax,U r am,R r am,N r am] at m;have aI:(s r).c6=64^(r-1-a):=by simpa[show a<r by omega] using ao.1
  have aG:(s r).c7=128^(r-1-b):=by simpa[show b<r by omega] using ao.2.1
  have bo:(s r).c8=256^(r-1-c):=by simpa[show c<r by omega] using ao.2.2
  have aR:64*64^(r-1-a)=2^(168*h):=by
   rw[<-pow_succ',show r-1-a+1=28*h by omega,show (64:ℕ)=2^6 by norm_num,<-gM];congr 1;ring
  have aO:128*128^(r-1-b)=2^(168*h):=by
   rw[<-pow_succ',show r-1-b+1=24*h by omega,show (128:ℕ)=2^7 by norm_num,<-gM];congr 1;ring
  have a1:256*256^(r-1-c)=2^(168*h):=by
   rw[<-pow_succ',show r-1-c+1=21*h by omega,show (256:ℕ)=2^8 by norm_num,<-gM];congr 1;ring
  dsimp only[eG] at m;rw[aI,aG,bo,aR,aO,a1] at m;have aZ:r≠a:=by omega
  have a5:r≠b:=by omega
  have a9:r≠c:=by omega
  simp only[aZ,a5,a9,ite_false,a8] at m;rcases au:s (r+1) with⟨bq,ba,bl⟩
  simp only[au,ClockState.zero,ClockState.mk.injEq] at m ⊢;omega
 have bb:∀t,r+1<=t->t<=rel0->s t=ClockState.zero:=by
  intro t bU bN
  induction t with
  | zero=>omega
  | succ t ih=>
   by_cases bs:t=r
   . subst bs;exact aE
   . have bB:s t=ClockState.zero:=ih (by omega) (by omega)
     have m:=D t (by omega);have y:t<=rel0:=by omega
     rw[bB,U t y,R t y,N t y] at m
     simp only[show t≠a by omega,show t≠b by omega,show t≠c by omega,ite_false,
      ClockState.zero,eG] at m
     rcases au:s (t+1) with⟨bq,ba,bl⟩
     simp only[au,ClockState.zero,ClockState.mk.injEq] at m ⊢;omega
 have a4:rel0=r:=by
  by_contra ai;have aF:r+1<=rel0:=by omega
  have bw:s rel0=ClockState.zero:=bb rel0 aF le_rfl;have m:=D rel0 aj;rw[bw,U rel0 le_rfl,R rel0 le_rfl,N rel0 le_rfl] at m
  simp only[show rel0≠a by omega,show rel0≠b by omega,show rel0≠c by omega,ite_false,
   ClockState.zero,eG] at m
  omega
 exact⟨a4,λt g=>az t (by omega),ax,aE⟩
namespace ex
open Dioph
inductive DExpr:Type
 | var (i:ℕ)
 | const (z:ℤ)
 | add (a b:DExpr)
 | sub (a b:DExpr)
 | mul (a b:DExpr)
def DExpr.eval (x:ℕ->ℕ):DExpr->ℤ
 | .var i=>(x i:ℤ)
 | .const z=>z
 | .add a b=>a.eval x+b.eval x
 | .sub a b=>a.eval x-b.eval x
 | .mul a b=>a.eval x*b.eval x
def bT (a b:ℕ):Prop:=∀i:ℕ,a.testBit i=true->b.testBit i=true
lemma hX (a b:ℕ):bT a b ↔ cu b a%2=1:=by
 let d:=max a b+1;have k:a<2^d:=eW (gu a b) (O eP (am (by norm_num) (fo _)));have F:b<2^d:=eW (hP a b) (O eP (am (by norm_num) (fo _)));have:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩;have w:cu b a%2=(∏ i∈C d,cu (b/2^i%2) (a/2^i%2))%2:=Choose.choose_modEq_prod_range_choose_nat (p:=2) F k;rw[w]
 have q:∀i,cu (b/2^i%2) (a/2^i%2)=if a.testBit i=true->b.testBit i=true then 1 else 0:=by
  intro i
  have D:a.testBit i=decide (a/2^i%2=1):=by
   rw[bB]
  have m:b.testBit i=decide (b/2^i%2=1):=by
   rw[bB]
  have M:a/2^i%2<2:=f3 _ (by norm_num);have N:b/2^i%2<2:=f3 _ (by norm_num);rw[D,m]
  interval_cases (a/2^i%2)<;>interval_cases (b/2^i%2)<;>decide
 simp_rw [q]
 constructor
 . intro y
   have J:∏ i∈C d,(if a.testBit i=true->b.testBit i=true then (1:ℕ) else 0)=1:=Finset.prod_eq_one λi _=>ay (y i);simp[J]
 . intro I i g
   by_cases H:i<d
   . by_contra o
     have E:∏ j∈C d,(if a.testBit j=true->b.testBit j=true then (1:ℕ) else 0)=0:=Finset.prod_eq_zero (al.mpr H) (by simp[g,o]);simp[E] at I
   . have L:2^d<=a:=
      W (am (by norm_num) (by omega)) (jF g)
     omega
lemma iY (n d:ℕ) (N:d<=n):
 let u:=2^n+1
 (u+1)^n/u^d%u=cu n d:=by
 intro u;have o:0<u:=kP _
 have w:∀j,cu n j<u:=by
  intro j
  have q:cu n j<=∑ i∈C (n+1),cu n i:=by
   by_cases J:j<n+1
   . exact dt (λ_ _=>cI _) (al.mpr J)
   . rw[gY (by omega)];exact cI _
  rw[Nat.sum_range_choose] at q;dsimp[u];omega
 have F:(u+1)^n=∑ j∈C (n+1),cu n j*u^j:=by
  rw[add_pow];exact av rfl λj _=>by simp[one_pow,dJ]
 rw[F];let k:=∑ j∈C d,cu n j*u^j;let m:=∑ j∈C (n-d),cu n (d+1+j)*u^j
 have I:∑ j∈C (n+1),cu n j*u^j=k+u^d*(cu n d+u*m):=by
  have H:∑ j∈C (n+1),cu n j*u^j=∑ j∈C (d+1),cu n j*u^j+∑ j∈C (n-d),cu n (d+1+j)*u^(d+1+j):=by
   rw[show n+1=(d+1)+(n-d) by omega,gf]
  rw[H,ap]
  have L:∑ j∈C (n-d),cu n (d+1+j)*u^(d+1+j)=u^d*(u*m):=by
   dsimp[m];rw[bI,bI];refine av rfl λj _=>?_;rw[fS,fS,pow_one];ring
  rw[L];dsimp[k];ring
 have D:k<u^d:=by
  have q:k<=∑ j∈C d,(u-1)*u^j:=cx λj _=>b4 _ (by have:=w j;omega)
  have E:∀g,(∑ j∈C g,(u-1)*u^j)+1=u^g:=by
   intro g;induction g with
   | zero=>simp
   | succ g ih=>
    rw[ap,eX];have:(u-1)*u^g=u*u^g-u^g:=by rw[hK,eF]
    have Q:1<=u^g:=aO g u o;have R:u^g<=u*u^g:=eo _ o
    have M:(∑ j∈C g,(u-1)*u^j)+(u-1)*u^g+1=((∑ j∈C g,(u-1)*u^j)+1)+(u*u^g-u^g):=by
     rw[this];omega
    rw[M,ih,dJ (u^g) u];omega
  have:=E d;omega
 have y:(k+u^d*(cu n d+u*m))/u^d=cu n d+u*m:=by
  rw[eI _ _ (da o),cy D,gi]
 rw[I,y,dX,ck (w d)]
lemma jd:DiophFn λv:Vector3 ℕ 2=>cu (v &0) (v &1):=by
 have E:Dioph {v:Vector3 ℕ 3|(v &1<v &2/\v &0=0)\/(v &2<=v &1/\
   v &0=((2^(v &1)+1+1)^(v &1)/(2^(v &1)+1)^(v &2))%(2^(v &1)+1))}:=by
  have w:DiophFn λv:Vector3 ℕ 3=>v &0:=proj_dioph_of_nat 0;have d:DiophFn λv:Vector3 ℕ 3=>v &1:=proj_dioph_of_nat 1;have k:DiophFn λv:Vector3 ℕ 3=>v &2:=proj_dioph_of_nat 2;have D:DiophFn λ_:Vector3 ℕ 3=>2:=const_dioph 2;have y:DiophFn λ_:Vector3 ℕ 3=>1:=const_dioph 1;have C:DiophFn λ_:Vector3 ℕ 3=>0:=const_dioph 0;have o:DiophFn λv:Vector3 ℕ 3=>2^(v &1)+1:=add_dioph (pow_dioph D d) y
  have F:DiophFn λv:Vector3 ℕ 3=>
   ((2^(v &1)+1+1)^(v &1)/(2^(v &1)+1)^(v &2))%(2^(v &1)+1):=
   mod_dioph (div_dioph (pow_dioph (add_dioph o y) d) (pow_dioph o k)) o
  exact Dioph.union (Dioph.inter (lt_dioph d k) (eq_dioph w C)) (Dioph.inter (le_dioph k d) (eq_dioph w F))
 exact(diophFn_vec _).2<| Dioph.ext E λv=>by
  change _ ↔ cu (v &1) (v &2)=v &0
  by_cases h:v &1<v &2
  . constructor
    . rintro (⟨_,hv0⟩|⟨m,_⟩)
      . rw[hv0,gY h]
      . omega
    . intro q;left;exact⟨h,by rw[<-q,gY h]⟩
  . have m:v &2<=v &1:=cj h
    have g:=iY (v &1) (v &2) m;dsimp only at g;constructor
    . rintro (⟨hlt,_⟩|⟨_,hv0⟩)
      . omega
      . rw[hv0,g]
    . intro q;right;exact⟨m,by rw[<-q,g]⟩
lemma j8:Dioph {v:Vector3 ℕ 2|bT (v &0) (v &1)}:=by
 have k:DiophFn λv:Vector3 ℕ 2=>v &0:=proj_dioph_of_nat 0;have d:DiophFn λv:Vector3 ℕ 2=>v &1:=proj_dioph_of_nat 1;have g:DiophFn λv:Vector3 ℕ 2=>cu (v &1) (v &0):=diophFn_comp2 d k jd;have m:Dioph {v:Vector3 ℕ 2|cu (v &1) (v &0)%2=1}:=eq_dioph (mod_dioph g (const_dioph 2)) (const_dioph 1);exact Dioph.ext m λv=>(hX (v &0) (v &1)).symm
lemma cR:∀{d:ℕ} (i:Fin2 d),i.toNat<d
 | _,.fz=>ky _
 | _,.fs j=>Nat.succ_lt_succ (cR j)
inductive DExprS (α β:Type):Type
 | inl (a:α)
 | inr (b:β)
 | const (z:ℤ)
 | sub (a b:DExprS α β)
 | mul (a b:DExprS α β)
def DExprS.eval {α β:Type} (x:α ⊕ β->ℕ):DExprS α β->ℤ
 | .inl a=>(x (.inl a):ℤ)
 | .inr b=>(x (.inr b):ℤ)
 | .const z=>z
 | .sub a b=>a.eval x-b.eval x
 | .mul a b=>a.eval x*b.eval x
def DExprS.varsR {α β:Type}:DExprS α β->ak β
 | .inl _=>[]
 | .inr b=>[b]
 | .const _=>[]
 | .sub a b=>a.varsR++b.varsR
 | .mul a b=>a.varsR++b.varsR
noncomputable def DExprS.toDExpr {α β:Type} [DecidableEq β] (g:ℕ) (d:α->ℕ) (k:ak β):DExprS α β->DExpr
 | .inl a=>.var (d a)
 | .inr b=>.var (g+k.idxOf b)
 | .const z=>.const z
 | .sub a b=>.sub (a.toDExpr g d k) (b.toDExpr g d k)
 | .mul a b=>.mul (a.toDExpr g d k) (b.toDExpr g d k)
lemma iL {α β:Type} {f:(α ⊕ β->ℕ)->ℤ} (o:IsPoly f):
 ∃s:DExprS α β,∀x,s.eval x=f x:=by
 induction o with
 | proj i=>
  rcases i with a|b
  . exact⟨.inl a,λ_=>rfl⟩
  . exact⟨.inr b,λ_=>rfl⟩
 | const n=>exact⟨.const n,λ_=>rfl⟩
 | sub _ _ ih1 ih2=>
  rcases ih1 with⟨m,k⟩;rcases ih2 with⟨g,d⟩
  exact⟨.sub m g,λx=>by simp[DExprS.eval,k,d]⟩
 | mul _ _ ih1 ih2=>
  rcases ih1 with⟨m,k⟩;rcases ih2 with⟨g,d⟩
  exact⟨.mul m g,λx=>by simp[DExprS.eval,k,d]⟩
lemma DExprS.eval_toDExpr {α β:Type} [DecidableEq β] (o:ℕ) (q:α->ℕ) (d:ak β) (s:DExprS α β) (k:∀b∈s.varsR,b∈d) (v:α->ℕ) (w:Fin d.length->ℕ) (t:β->ℕ) (y:∀b (m:b∈d),t b=w ⟨d.idxOf b,fp m⟩) (x:ℕ->ℕ) (F:∀a,x (q a)=v a) (D:∀i (E:i<d.length),x (o+i)=w ⟨i,E⟩):(s.toDExpr o q d).eval x=s.eval (Sum.elim v t):=by
 induction s with
 | inl a=>simp[DExprS.toDExpr,DExpr.eval,DExprS.eval,F]
 | inr b=>
  have m:b∈d:=k b (by simp[DExprS.varsR]);have C:d.idxOf b<d.length:=fp m;simp[DExprS.toDExpr,DExpr.eval,DExprS.eval,D (d.idxOf b) C,y b m]
 | const z=>simp[DExprS.toDExpr,DExpr.eval,DExprS.eval]
 | sub a b iha ihb=>
  simp only[DExprS.toDExpr,DExpr.eval,DExprS.eval];rw[iha (λc g=>k c (by simp[DExprS.varsR,g])),ihb (λc g=>k c (by simp[DExprS.varsR,g]))]
 | mul a b iha ihb=>
  simp only[DExprS.toDExpr,DExpr.eval,DExprS.eval];rw[iha (λc g=>k c (by simp[DExprS.varsR,g])),ihb (λc g=>k c (by simp[DExprS.varsR,g]))]
lemma hM {d:ℕ} {P:Vector3 ℕ d->Prop} (h:Dioph {v:Vector3 ℕ d|P v}):
 ∃(y:ℕ) (e:DExpr),∀(v:Fin d->ℕ),P (λi=>v ⟨i.toNat,cR i⟩) ↔∃w:Fin y->ℕ,e.eval (λj=>
   if g:j<d then v ⟨j,g⟩ else if k:j-d<y then w ⟨j-d,k⟩ else 0)=0:=by
 classical
 rcases h with⟨β,p,D⟩
 rcases iL p.isPoly with⟨s,C⟩
 refine⟨s.varsR.length,s.toDExpr d Fin2.toNat s.varsR,λv=>?_⟩
 have E:P (λi:Fin2 d=>v ⟨i.toNat,cR i⟩) ↔
  ∃t,p (Sum.elim (λi:Fin2 d=>v ⟨i.toNat,cR i⟩) t)=0:=D _
 rw[E];constructor
 . rintro⟨t,ht⟩
   refine⟨λi=>t (s.varsR[i]),?_⟩;have o:=s.eval_toDExpr d Fin2.toNat s.varsR (λ_ hc=>hc) (λi=>v ⟨i.toNat,cR i⟩) (λi=>t (s.varsR[i])) t (λb m=>by simp[kg]) (λj=>if g:j<d then v ⟨j,g⟩ else if k:j-d<s.varsR.length then t s.varsR[j-d] else 0) (λa=>by simp[cR a]) (λi q=>by simp[show¬(d+i<d) by omega,q]);dsimp only;simpa only[fO] using o.trans (by rw[C];exact ht)
 . rintro⟨w,hw⟩
   let t:β->ℕ:=λb=>if m:s.varsR.idxOf b<s.varsR.length then w ⟨s.varsR.idxOf b,m⟩ else 0
   refine⟨t,?_⟩;have o:=s.eval_toDExpr d Fin2.toNat s.varsR (λ_ hc=>hc) (λi=>v ⟨i.toNat,cR i⟩) w t (λb m=>by simp[t,fp m]) (λj=>if g:j<d then v ⟨j,g⟩ else if k:j-d<s.varsR.length then w ⟨j-d,k⟩ else 0) (λa=>by simp[cR a]) (λi q=>by simp[show¬(d+i<d) by omega,q]);rw[<-C,<-o];exact hw
lemma f5:
 ∃(d:ℕ) (e:DExpr),∀a b c:ℕ,c=a^b ↔∃g:Fin d->ℕ,e.eval (λj=>
   match j with
   | 0=>c|1=>a|2=>b
   | j+3=>if h:j<d then g ⟨j,h⟩ else 0)=0:=by
 have o:Dioph {v:Vector3 ℕ 3|v &0=v &1^v &2}:=eq_dioph (proj_dioph_of_nat 0) (pow_dioph (proj_dioph_of_nat 1) (proj_dioph_of_nat 2));rcases hM o with⟨d,e,k⟩
 refine⟨d,e,λa b c=>?_⟩;let v:Fin 3->ℕ:=![c,a,b];have w:=k v;rw[show (c=a^b) ↔ (λi:Fin2 3=>v ⟨i.toNat,cR i⟩) &0=(λi:Fin2 3=>v ⟨i.toNat,cR i⟩) &1^(λi:Fin2 3=>v ⟨i.toNat,cR i⟩) &2 from Iff.rfl,w];refine exists_congr λg=>?_
 have q:(λj=>if y:j<3 then v ⟨j,y⟩ else if m:j-3<d then g ⟨j-3,m⟩ else 0)=(λj=>match j with|0=>c|1=>a|2=>b|j+3=>if h:j<d then g ⟨j,h⟩ else 0):=by
  funext j;match j with
  | 0=>simp[v]|1=>simp[v]|2=>simp[v]|j+3=>simp
 rw[q]
lemma fZ:
 ∃(d:ℕ) (e:DExpr),∀a b:ℕ,bT a b ↔∃g:Fin d->ℕ,e.eval (λj=>
   match j with
   | 0=>a|1=>b
   | j+2=>if h:j<d then g ⟨j,h⟩ else 0)=0:=by
 rcases hM j8 with⟨d,e,k⟩
 refine⟨d,e,λa b=>?_⟩;let v:Fin 2->ℕ:=![a,b];have q:=k v;rw[show bT a b ↔ bT ((λi:Fin2 2=>v ⟨i.toNat,cR i⟩) &0) ((λi:Fin2 2=>v ⟨i.toNat,cR i⟩) &1) from Iff.rfl,q];refine exists_congr λg=>?_
 have o:(λj=>if w:j<2 then v ⟨j,w⟩ else if m:j-2<d then g ⟨j-2,m⟩ else 0)=(λj=>match j with|0=>a|1=>b|j+2=>if h:j<d then g ⟨j,h⟩ else 0):=by
  funext j;match j with
  | 0=>simp[v]|1=>simp[v]|j+2=>simp
 rw[o]
end ex
namespace hA
open BigOperators
structure GEdge where
 src:ℕ
 dst:ℕ
 depP:ℕ
 relP:Bool
 depQ:ℕ
 relQ:Bool
 dz:ℤ
 uIdx:Option ℕ
 uDelta:ℤ
 wordStart:Bool
 wordUp:Option ℕ
 isWait:Bool
deriving DecidableEq
abbrev ed:=GEdge
def ab (d:Bool) (p:ℕ):ℕ:=8+(if d then 4 else 0)+p
def aJ (d:Bool):ℕ:=16+(if d then 1 else 0)
def aZ (g:ℕ) (d:Bool) (i:ℕ):ℕ:=18+(if d then 2*g else 0)+2*i
def a6 (g:ℕ) (d:Bool) (i:ℕ):ℕ:=aZ g d i+1
def cv (d:ℕ):ℕ:=18+4*d
def U (s d:ℕ):ed:={src:=s,dst:=d,depP:=0,relP:=false,depQ:=0,relQ:=false,dz:=0,uIdx:=none,uDelta:=0,wordStart:=false,wordUp:=none,isWait:=false}
def b8 (d:Bool):ak ed:=
 let y:=λg=>
  if d then {U (ab d 0) (ab d 1) with depP:=g,dz:=3}
  else {U (ab d 0) (ab d 1) with depQ:=g,dz:=3}
 let m:=U (ab d 0) (ab d 0);let C:=y 6;let D:={U (ab d 1) (ab d 1) with dz:=3}
 let o:=
  if d then {U (ab d 1) (ab d 2) with depP:=7,dz:=-4}
  else {U (ab d 1) (ab d 2) with depQ:=7,dz:=-4}
 let q:={U (ab d 2) (ab d 2) with dz:=-4}
 let k:=
  if d then {U (ab d 2) (ab d 3) with depP:=8,dz:=0}
  else {U (ab d 2) (ab d 3) with depQ:=8,dz:=0}
 let E:=U (ab d 3) (ab d 3)
 let w:=
  if d then {U (ab d 3) (ab (!d) 0) with relQ:=true}
  else {U (ab d 3) (ab (!d) 0) with relP:=true}
 [m,C,D,o,q,k,E,w]
def bV (g:ℕ) (d:Bool):ak ed:=
 let q:={U (ab (!d) 3) (aZ g d 0) with wordStart:=true}
 let y:=(Z g).flatMap λi=>
  let D:={U (aZ g d i) (aZ g d i) with uIdx:=some i,uDelta:=1,wordUp:=some i};let o:=U (aZ g d i) (a6 g d i);let k:={U (a6 g d i) (a6 g d i) with uIdx:=some i,uDelta:=-1}
  let w:=
   if i+1<g then U (a6 g d i) (aZ g d (i+1))
   else if d then {U (a6 g d i) (aJ d) with relP:=true}
   else {U (a6 g d i) (aJ d) with relQ:=true}
  [D,o,k,w]
 let m:=U (aJ d) (aJ d)
 let C:=
  if d then {U (aJ d) 0 with relQ:=true}
  else {U (aJ d) 0 with relP:=true}
 q :: y++[m,C]
def J (d:ℕ):ak ed:=[{U 0 0 with isWait:=true},{U 0 1 with depP:=6},U 1 2,U 2 3,U 3 4,{U 4 5 with depP:=7},U 5 6,U 6 7,{U 7 (ab false 0) with depP:=8}]++b8 false++b8 true++bV d false++bV d true
def k6 (S:X):ℕ:=S.1+S.2.length+11+(J S.1).length
def cl (i:ℕ):ℕ:=i
def dQ (g d:ℕ):ℕ:=g+d
def db (g d:ℕ):ℕ:=g+d
def aD (g d:ℕ):ℕ:=g+d+1
def bb (g d:ℕ):ℕ:=g+d+2
def be (g d:ℕ):ℕ:=g+d+3
def q6Var (g d:ℕ):ℕ:=g+d+4
def bi (g d:ℕ):ℕ:=g+d+5
def bo (g d:ℕ):ℕ:=g+d+6
def rPVar (g d:ℕ):ℕ:=g+d+7
def aH (g d:ℕ):ℕ:=g+d+8
def bG (g d:ℕ):ℕ:=g+d+9
def bw (g d:ℕ):ℕ:=g+d+10
def a0 (g d e:ℕ):ℕ:=g+d+11+e
def bN (m:ℕ) (a b:ak (ℕ×ℤ)) (h:ℤ):ak ℤ×ak ℤ×ℤ:=
 let d:=λ(g:ak (ℕ×ℤ))=>
  (Z m).map λj=>(g.filter (λp=>p.1=j)).foldl (λk p=>k+p.2) 0
 (d a,d b,h)
def bW (d:ℕ) (a b:ak (ℕ×ℤ)) (h:ℤ):ak (ak ℤ×ak ℤ×ℤ):=[bN d a b h,bN d (a.map λp=>(p.1,-p.2)) (b.map λp=>(p.1,-p.2)) (-h)]
def N (S:X):ℕ×ak (ak ℤ×ak ℤ×ℤ):=
 let d:=S.1;let g:=S.2.length;let y:=J d;let w:=y.length;let m:=d+g+11+w;let o:=y.zipIdx
 let aa:=(Z w).flatMap λe=>
  [bN m [(a0 d g e,1)] [] 0,bN m [] [(a0 d g e,1)] 0]
 let Q:=
  bW m ((Z w).map λe=>(a0 d g e,1)) [] 1++
  bW m [] ((Z w).map λe=>(a0 d g e,1)) 1
 let R:=(Z (cv d)).flatMap λv=>
  bW m ((o.filter λp=>p.1.dst=v).map λp=>(a0 d g p.2,1)) ((o.filter λp=>p.1.src=v).map λp=>(a0 d g p.2,-1)) 0
 let ab:=
  [aD d g,bb d g,be d g,q6Var d g,bi d g,bo d g,rPVar d g,aH d g].flatMap
   λv=>[bN m [(v,1)] [] 0,bN m [] [(v,1)] 0]
 let M:=bN m ((rPVar d g,1) :: (o.filter λp=>p.1.relP).map λp=>(a0 d g p.2,-1)) [] 0;let C:=bN m ((aH d g,1) :: (o.filter λp=>p.1.relQ).map λp=>(a0 d g p.2,-1)) [] 0
 let ai:=bW m
  ((aD d g,64) :: (rPVar d g,-1) :: (o.filter λp=>p.1.depP=6).map λp=>(a0 d g p.2,1))
  [(aD d g,-1)] 0
 let ad:=bW m
  ((bb d g,128) :: (rPVar d g,-1) :: (o.filter λp=>p.1.depP=7).map λp=>(a0 d g p.2,1))
  [(bb d g,-1)] 0
 let V:=bW m
  ((be d g,256) :: (rPVar d g,-1) :: (o.filter λp=>p.1.depP=8).map λp=>(a0 d g p.2,1))
  [(be d g,-1)] 0
 let aj:=bW m
  ((q6Var d g,64) :: (aH d g,-1) :: (o.filter λp=>p.1.depQ=6).map λp=>(a0 d g p.2,1))
  [(q6Var d g,-1)] 0
 let D:=bW m
  ((bi d g,128) :: (aH d g,-1) :: (o.filter λp=>p.1.depQ=7).map λp=>(a0 d g p.2,1))
  [(bi d g,-1)] 0
 let I:=bW m
  ((bo d g,256) :: (aH d g,-1) :: (o.filter λp=>p.1.depQ=8).map λp=>(a0 d g p.2,1))
  [(bo d g,-1)] 0
 let L:=bW m
  ((db d g,1) :: o.map λp=>(a0 d g p.2,p.1.dz))
  [(db d g,-1)] 0
 let H:=(Z d).flatMap λi=>
  bW m ((cl i,1) :: (o.filter λp=>p.1.uIdx=some i).map λp=>(a0 d g p.2,p.1.uDelta))
   [(cl i,-1)] 0
 let Y:=S.2.zipIdx.flatMap λ(eq,k)=>
  let βTerms:=(Z d).map λi=>(cl i,(ae eq i).2)
  let δTerms:=o.map λp=>
   let δ:=
    if p.1.wordStart then eq.1
    else match p.1.wordUp with
     | some i=>(ae eq i).1-(ae eq i).2
     | none=>0
   (a0 d g p.2,δ)
  bW m ((dQ d k,1) :: βTerms++δTerms) [(dQ d k,-1)] 0
 let U:=(Z (d+g+1)).flatMap λq=>
  [bN m [(q,1)] [(aD d g,1)] 0,bN m [(q,-1)] [(aD d g,1)] 0,bN m [(q,1)] [(q6Var d g,1)] 0,bN m [(q,-1)] [(q6Var d g,1)] 0]
 let F:=bW m [(bw d g,1)] [(bw d g,-1)] 0
 let al:=
  [bN m [(bG d g,1)] [] 0,bN m [] [(bG d g,1)] 0,bN m [(bw d g,1),(bG d g,-1)] [] 0,bN m [] [(bw d g,1),(bG d g,-1)] 0]
 let E:=bW m
  [(bG d g,1),(aD d g,2),(bb d g,2),(be d g,2),(q6Var d g,2),(bi d g,2),(bo d g,2),(a0 d g 0,-2)]
  [(bG d g,-1)] (-1)
 let ag:=((Z m).filter λq=>q≠bw d g/\q≠bG d g).flatMap λq=>
  [bN m [(bw d g,1),(q,1)] [] 0,bN m [(bw d g,1),(q,-1)] [] 0,bN m [] [(bw d g,1),(q,1)] 0,bN m [] [(bw d g,1),(q,-1)] 0]
 (m,aa++Q++R++ab++[M,C]++ai++ad++V++aj++D++I++L++H++Y++U++F++al++E++ag)
end hA
namespace hA
open BigOperators
lemma kY (d:ℕ) (a b:ak (ℕ×ℤ)) (h:ℤ):(bN d a b h).1.length=d/\(bN d a b h).2.1.length=d:=by
 simp[bN]
def ad {d:ℕ} (g:ak (ℕ×ℤ)) (x:Fin d->ℤ):ℤ:=(g.map λp=>if k:p.1<d then p.2*x ⟨p.1,k⟩ else 0).sum
lemma iZ (d:ak (ℕ×ℤ)) (j:ℕ) (g:ℤ):(d.filter λp=>p.1=j).foldl (λa p=>a+p.2) g=g+(d.map λp=>if p.1=j then p.2 else 0).sum:=by
 induction d generalizing g with
 | nil=>simp
 | cons p t ih=>
  simp only[fv,bs,bz]
  by_cases h:p.1=j
  . simp only[h,decide_true,↓reduceIte,e6,ih];ring
  . simp only[h,decide_false,aK,↓reduceIte,ih];ring
lemma jt {d:ℕ} (g:ak (ℕ×ℤ)) (x:Fin d->ℤ):
 let v:=(Z d).map λj=>(g.filter λp=>p.1=j).foldl (λa p=>a+p.2) 0
 ∑ j:Fin d,v.getD j 0*x j=ad g x:=by
 intro v
 have q:∀j:Fin d,v.getD j 0=(g.map λp=>if p.1=j.val then p.2 else 0).sum:=by
  intro j;dsimp[v];rw[List.getD_eq_getElem _ _ (by simp[j.isLt])];simp[iZ]
 simp_rw [q]
 have o:∀(m:ak (ℕ×ℤ)),∑ j:Fin d,(m.map λp=>if p.1=j.val then p.2 else 0).sum*x j=ad m x:=by
  intro m
  induction m with
  | nil=>simp[ad]
  | cons p t ih=>
   simp only[bs,bz,j6,bh,ih,ad];congr 1
   by_cases k:p.1<d
   . rw[aM k,aQ ⟨p.1,k⟩]
     . simp
     . intro j _ w
       have:p.1≠j.val:=λh=>w (ft h.symm);simp[this]
     . intro h;exact absurd (dk _) h
   . rw[fC k]
     apply aF;intro j _;have:p.1≠j.val:=λh=>k (h ▸ j.isLt);simp[this]
 exact o g
lemma g4 {d:ℕ} (a b:ak (ℕ×ℤ)) (h:ℤ) (x g:Fin d->ℤ):(bN d a b h).2.2<=∑ j:Fin d,((bN d a b h).1.getD (Fin.val j) 0*x j+(bN d a b h).2.1.getD (Fin.val j) 0*g j) ↔
 h<=ad a x+ad b g:=by
 dsimp only[bN];rw[bh,jt,jt]
lemma hY {g:ℕ} (d:ak (ℕ×ℤ)) (x:Fin g->ℤ):
 ad (d.map λp=>(p.1,-p.2)) x=-ad d x:=by
 induction d with
 | nil=>simp[ad]
 | cons p t ih=>
  simp only[bs,ad,bz] at ih ⊢;rw[ih];split_ifs<;>ring
lemma j9 {d:ℕ} (a b:ak (ℕ×ℤ)) (h:ℤ) (x g:Fin d->ℤ):(∀c∈bW d a b h,c.2.2<=∑ j:Fin d,(c.1.getD (Fin.val j) 0*x j+c.2.1.getD (Fin.val j) 0*g j)) ↔
 ad a x+ad b g=h:=by
 simp only[bW,an,ao,bp,forall_eq_or_imp,forall_eq];rw[g4,g4,hY,hY];omega
lemma aR {d:ℕ} (x:Fin d->ℤ):ad [] x=0:=rfl
lemma aC {d:ℕ} (p:ℕ×ℤ) (t:ak (ℕ×ℤ)) (x:Fin d->ℤ):
 ad (p :: t) x=(if g:p.1<d then p.2*x ⟨p.1,g⟩ else 0)+ad t x:=rfl
lemma gZ {d:ℕ} (a b:ak (ℕ×ℤ)) (x:Fin d->ℤ):
 ad (a++b) x=ad a x+ad b x:=by
 simp[ad,gk,gl]
lemma eg {d n:ℕ} (f:ℕ->ℤ) (v:ℕ->ℕ) (x:Fin d->ℤ):
 ad ((Z n).map λi=>(v i,f i)) x=∑ i∈C n,if g:v i<d then f i*x ⟨v i,g⟩ else 0:=by
 simp only[ad,fr,Function.comp_def];generalize n=k
 induction k with
 | zero=>simp
 | succ k ih=>rw[e5,gk,gl,gE,
  gF,ap,ih]
lemma fT {α:Type} {o:ℕ} (k:ak α) (P:α->Bool) (v:ℕ->ℕ) (f:α->ℤ) (x:Fin o->ℤ):
 ad ((k.zipIdx.filter λp=>P p.1).map λp=>(v p.2,f p.1)) x=∑ i:Fin k.length,if P k[i] then (if m:v i.val<o then f k[i]*x ⟨v i.val,m⟩ else 0) else 0:=by
 have y:∀(g:ak α) (d:ℕ),ad ((g.zipIdx d |>.filter λp=>P p.1).map λp=>(v p.2,f p.1)) x=∑ i:Fin g.length,if P g[i] then (if m:v (d+i.val)<o then f g[i]*x ⟨v (d+i.val),m⟩ else 0) else 0:=by
  intro g
  induction g with
  | nil=>intro d;simp[ad]
  | cons a t ih=>
   intro d;simp only[iH,fv,Fin.sum_univ_succ,el,fO,Fin.val_zero,a8,Fin.val_succ,List.getElem_cons_zero,jQ];have w:=ih (d+1);have C:∀i:Fin t.length,d+(i.val+1)=d+1+i.val:=λi=>by omega
   simp_rw [C]
   by_cases q:P a
   . simp only[q,↓reduceIte,bs,aC,w];rfl
   . simp only[q,aK,↓reduceIte,gi,w];rfl
 simpa using y k 0
lemma ks {α:Type} {g:ℕ} (d:ak α) (v:ℕ->ℕ) (f:α->ℤ) (x:Fin g->ℤ):
 ad (d.zipIdx.map λp=>(v p.2,f p.1)) x=∑ i:Fin d.length,if k:v i.val<g then f d[i]*x ⟨v i.val,k⟩ else 0:=by
 simpa using fT d (λ_=>true) v f x
lemma fJ (d:ℕ):(J d)[0]'(by simp[J])={U 0 0 with isWait:=true}:=by
 simp[J]
lemma hE {g:ℕ} (m:1<=g) (e:ed) (d:e∈J g):
 e.src<cv g/\e.dst<cv g:=by
 simp only[J,az,an,ao,bp] at d;rcases d with ((((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|h)|h)|h)|h
 . simp[U,cv]
 . simp[U,cv];omega
 . simp[U,cv];omega
 . simp[U,cv];omega
 . simp[U,cv];omega
 . simp[U,cv];omega
 . simp[U,cv];omega
 . simp[U,cv];omega
 . simp[U,ab,cv];omega
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>(simp[U,ab,cv];try omega)
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>(simp[U,ab,cv];try omega)
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨i,k,d⟩)|(rfl|rfl)
   . simp[U,ab,aZ,cv];omega
   . rcases d with rfl|rfl|rfl|rfl<;>(try split_ifs)<;>(simp[U,aZ,a6,aJ,cv];omega)
   . simp[U,aJ,cv];omega
   . simp[U,aJ,cv];omega
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨i,k,d⟩)|(rfl|rfl)
   . simp[U,ab,aZ,cv];omega
   . rcases d with rfl|rfl|rfl|rfl<;>(try split_ifs)<;>(simp[U,aZ,a6,aJ,cv];omega)
   . simp[U,aJ,cv];omega
   . simp[U,aJ,cv];omega
def k0 {g d:ℕ} (k:ℕ) (x:Fin g->ℤ) (o:Fin d):Prop:=∀e:Fin d,(m:k+e.val<g)->x ⟨k+e.val,m⟩=if e=o then 1 else 0
lemma fP {m k d:ℕ} (N:d+k<=m) (x:Fin m->ℤ) (o:∀e:Fin k,0<=x ⟨d+e.val,by omega⟩) (w:∑ e∈C k,(if H:d+e< m then (1:ℤ)*x ⟨d+e,H⟩ else 0)=1):
 ∃g:Fin k,∀e:Fin k,x ⟨d+e.val,by omega⟩=if e=g then 1 else 0:=by
 have F:∑ e:Fin k,x ⟨d+e.val,by omega⟩=1:=by
  rw[<-cS] at w;convert w using 1;exact av rfl λe _=>by simp[show d+e.val< m by omega]
 have D:∃g:Fin k,0<x ⟨d+g.val,by omega⟩:=by
  by_contra h
  push Not at h
  have M:∑ e:Fin k,x ⟨d+e.val,by omega⟩=0:=aF λe _=>le_antisymm (h e) (o e);omega
 rcases D with⟨g,J⟩
 refine⟨g,λe=>?_⟩;have I:=jS jJ (λj:Fin k=>x ⟨d+j.val,by omega⟩) (dk g);rw[F] at I;have L:0<=∑ j∈jJ.erase g,x ⟨d+j.val,by omega⟩:=d3 λj _=>o j;have y:x ⟨d+g.val,by omega⟩=1:=by omega
 have E:∑ j∈jJ.erase g,x ⟨d+j.val,by omega⟩=0:=by omega
 by_cases q:e=g
 . subst q;simp[y]
 . simp only[q,ite_false]
   exact(Finset.sum_eq_zero_iff_of_nonneg λj _=>o j).mp E e (kh.mpr ⟨q,dk e⟩)
end hA
namespace hA
open BigOperators
lemma g0 (S:X) (x m:Fin (N S).1->ℤ):
 OMA.S_linear_constraint_loops_integer_termination.Step (N S).1 (N S).2 x m ↔
 ((∀e∈Z (J S.1).length,0<=ad [(a0 S.1 S.2.length e,1)] x/\0<=ad [(a0 S.1 S.2.length e,1)] m)/\(ad ((Z (J S.1).length).map λe=>(a0 S.1 S.2.length e,1)) x=1/\ad ((Z (J S.1).length).map λe=>(a0 S.1 S.2.length e,1)) m=1)/\(∀v∈Z (cv S.1),ad (((J S.1).zipIdx.filter λp=>p.1.dst=v).map λp=>(a0 S.1 S.2.length p.2,1)) x+ad (((J S.1).zipIdx.filter λp=>p.1.src=v).map λp=>(a0 S.1 S.2.length p.2,-1)) m=0)/\(∀v∈[aD S.1 S.2.length,bb S.1 S.2.length,be S.1 S.2.length,q6Var S.1 S.2.length,bi S.1 S.2.length,bo S.1 S.2.length,rPVar S.1 S.2.length,aH S.1 S.2.length],0<=ad [(v,1)] x/\0<=ad [(v,1)] m)/\(0<=ad ((rPVar S.1 S.2.length,1) :: ((J S.1).zipIdx.filter λp=>p.1.relP).map λp=>(a0 S.1 S.2.length p.2,-1)) x)/\(0<=ad ((aH S.1 S.2.length,1) :: ((J S.1).zipIdx.filter λp=>p.1.relQ).map λp=>(a0 S.1 S.2.length p.2,-1)) x)/\(ad ((aD S.1 S.2.length,64) :: (rPVar S.1 S.2.length,-1) :: ((J S.1).zipIdx.filter λp=>p.1.depP=6).map λp=>(a0 S.1 S.2.length p.2,1)) x+ad [(aD S.1 S.2.length,-1)] m=0)/\(ad ((bb S.1 S.2.length,128) :: (rPVar S.1 S.2.length,-1) :: ((J S.1).zipIdx.filter λp=>p.1.depP=7).map λp=>(a0 S.1 S.2.length p.2,1)) x+ad [(bb S.1 S.2.length,-1)] m=0)/\(ad ((be S.1 S.2.length,256) :: (rPVar S.1 S.2.length,-1) :: ((J S.1).zipIdx.filter λp=>p.1.depP=8).map λp=>(a0 S.1 S.2.length p.2,1)) x+ad [(be S.1 S.2.length,-1)] m=0)/\(ad ((q6Var S.1 S.2.length,64) :: (aH S.1 S.2.length,-1) :: ((J S.1).zipIdx.filter λp=>p.1.depQ=6).map λp=>(a0 S.1 S.2.length p.2,1)) x+ad [(q6Var S.1 S.2.length,-1)] m=0)/\(ad ((bi S.1 S.2.length,128) :: (aH S.1 S.2.length,-1) :: ((J S.1).zipIdx.filter λp=>p.1.depQ=7).map λp=>(a0 S.1 S.2.length p.2,1)) x+ad [(bi S.1 S.2.length,-1)] m=0)/\(ad ((bo S.1 S.2.length,256) :: (aH S.1 S.2.length,-1) :: ((J S.1).zipIdx.filter λp=>p.1.depQ=8).map λp=>(a0 S.1 S.2.length p.2,1)) x+ad [(bo S.1 S.2.length,-1)] m=0)/\(ad ((db S.1 S.2.length,1) :: (J S.1).zipIdx.map λp=>(a0 S.1 S.2.length p.2,p.1.dz)) x+ad [(db S.1 S.2.length,-1)] m=0)/\(∀i∈Z S.1,ad ((cl i,1) :: ((J S.1).zipIdx.filter λp=>p.1.uIdx=some i).map λp=>(a0 S.1 S.2.length p.2,p.1.uDelta)) x+ad [(cl i,-1)] m=0)/\(∀w∈S.2.zipIdx,ad ((dQ S.1 w.2,1) :: ((Z S.1).map λi=>(cl i,(ae w.1 i).2))++(J S.1).zipIdx.map λp=>(a0 S.1 S.2.length p.2,if p.1.wordStart then w.1.1 else match p.1.wordUp with|some i=>(ae w.1 i).1-(ae w.1 i).2|none=>0)) x+ad [(dQ S.1 w.2,-1)] m=0)/\(∀o∈Z (S.1+S.2.length+1),0<=ad [(o,1)] x+ad [(aD S.1 S.2.length,1)] m/\0<=ad [(o,-1)] x+ad [(aD S.1 S.2.length,1)] m/\0<=ad [(o,1)] x+ad [(q6Var S.1 S.2.length,1)] m/\0<=ad [(o,-1)] x+ad [(q6Var S.1 S.2.length,1)] m)/\(ad [(bw S.1 S.2.length,1)] x+ad [(bw S.1 S.2.length,-1)] m=0)/\(0<=ad [(bG S.1 S.2.length,1)] x/\0<=ad [(bG S.1 S.2.length,1)] m/\0<=ad [(bw S.1 S.2.length,1),(bG S.1 S.2.length,-1)] x/\0<=ad [(bw S.1 S.2.length,1),(bG S.1 S.2.length,-1)] m)/\(ad [(bG S.1 S.2.length,1),(aD S.1 S.2.length,2),(bb S.1 S.2.length,2),(be S.1 S.2.length,2),(q6Var S.1 S.2.length,2),(bi S.1 S.2.length,2),(bo S.1 S.2.length,2),(a0 S.1 S.2.length 0,-2)] x+ad [(bG S.1 S.2.length,-1)] m=-1)/\(∀o∈(Z (N S).1).filter λo=>o≠bw S.1 S.2.length/\o≠bG S.1 S.2.length,0<=ad [(bw S.1 S.2.length,1),(o,1)] x/\0<=ad [(bw S.1 S.2.length,1),(o,-1)] x/\0<=ad [(bw S.1 S.2.length,1),(o,1)] m/\0<=ad [(bw S.1 S.2.length,1),(o,-1)] m)):=by
 have R:∀{α:Type} (A B:ak α) (P:α->Prop),(∀c∈A++B,P c) ↔ (∀c∈A,P c)/\(∀c∈B,P c):=λ_ _ _=>by simp[or_imp,forall_and]
 have M:∀{α:Type} (a:α) (A:ak α) (P:α->Prop),(∀c∈a :: A,P c) ↔ P a/\(∀c∈A,P c):=λ_ _ _=>by simp
 have H:∀{α β:Type} (F:ak α) (f:α->ak β) (P:β->Prop),(∀c∈F.flatMap f,P c) ↔∀a∈F,∀c∈f a,P c:=λ_ _ _=>⟨λh a D c C=>h c (a3.mpr ⟨a,D,C⟩),λh c C=>by rcases a3.mp C with⟨a,D,U⟩;exact h a D c U⟩;let k:=(N S).1;let d:=S.1;let g:=S.2.length;let E:=J d;let y:=E.length;let q:=E.zipIdx
 have I:(N S).2=((Z y).flatMap λe=>[bN k [(a0 d g e,1)] [] 0,bN k [] [(a0 d g e,1)] 0])++(bW k ((Z y).map λe=>(a0 d g e,1)) [] 1++bW k [] ((Z y).map λe=>(a0 d g e,1)) 1)++((Z (cv d)).flatMap λv=>
   bW k ((q.filter λp=>p.1.dst=v).map λp=>(a0 d g p.2,1)) ((q.filter λp=>p.1.src=v).map λp=>(a0 d g p.2,-1)) 0)++
  ([aD d g,bb d g,be d g,q6Var d g,bi d g,bo d g,rPVar d g,aH d g].flatMap λv=>
   [bN k [(v,1)] [] 0,bN k [] [(v,1)] 0])++
  [bN k ((rPVar d g,1) :: (q.filter λp=>p.1.relP).map λp=>(a0 d g p.2,-1)) [] 0,bN k ((aH d g,1) :: (q.filter λp=>p.1.relQ).map λp=>(a0 d g p.2,-1)) [] 0]++
  bW k ((aD d g,64) :: (rPVar d g,-1) :: (q.filter λp=>p.1.depP=6).map λp=>(a0 d g p.2,1)) [(aD d g,-1)] 0++
  bW k ((bb d g,128) :: (rPVar d g,-1) :: (q.filter λp=>p.1.depP=7).map λp=>(a0 d g p.2,1)) [(bb d g,-1)] 0++
  bW k ((be d g,256) :: (rPVar d g,-1) :: (q.filter λp=>p.1.depP=8).map λp=>(a0 d g p.2,1)) [(be d g,-1)] 0++
  bW k ((q6Var d g,64) :: (aH d g,-1) :: (q.filter λp=>p.1.depQ=6).map λp=>(a0 d g p.2,1)) [(q6Var d g,-1)] 0++
  bW k ((bi d g,128) :: (aH d g,-1) :: (q.filter λp=>p.1.depQ=7).map λp=>(a0 d g p.2,1)) [(bi d g,-1)] 0++
  bW k ((bo d g,256) :: (aH d g,-1) :: (q.filter λp=>p.1.depQ=8).map λp=>(a0 d g p.2,1)) [(bo d g,-1)] 0++
  bW k ((db d g,1) :: q.map λp=>(a0 d g p.2,p.1.dz)) [(db d g,-1)] 0++
  ((Z d).flatMap λi=>
   bW k ((cl i,1) :: (q.filter λp=>p.1.uIdx=some i).map λp=>(a0 d g p.2,p.1.uDelta)) [(cl i,-1)] 0)++
  (S.2.zipIdx.flatMap λw=>
   bW k ((dQ d w.2,1) :: ((Z d).map λi=>(cl i,(ae w.1 i).2))++q.map λp=>(a0 d g p.2,if p.1.wordStart then w.1.1 else match p.1.wordUp with|some i=>(ae w.1 i).1-(ae w.1 i).2|none=>0))
    [(dQ d w.2,-1)] 0)++
  ((Z (d+g+1)).flatMap λo=>
   [bN k [(o,1)] [(aD d g,1)] 0,bN k [(o,-1)] [(aD d g,1)] 0,bN k [(o,1)] [(q6Var d g,1)] 0,bN k [(o,-1)] [(q6Var d g,1)] 0])++
  bW k [(bw d g,1)] [(bw d g,-1)] 0++
  [bN k [(bG d g,1)] [] 0,bN k [] [(bG d g,1)] 0,bN k [(bw d g,1),(bG d g,-1)] [] 0,bN k [] [(bw d g,1),(bG d g,-1)] 0]++
  bW k [(bG d g,1),(aD d g,2),(bb d g,2),(be d g,2),(q6Var d g,2),(bi d g,2),(bo d g,2),(a0 d g 0,-2)] [(bG d g,-1)] (-1)++
  (((Z k).filter λo=>o≠bw d g/\o≠bG d g).flatMap λo=>
   [bN k [(bw d g,1),(o,1)] [] 0,bN k [(bw d g,1),(o,-1)] [] 0,bN k [] [(bw d g,1),(o,1)] 0,bN k [] [(bw d g,1),(o,-1)] 0]):=by
  simp[N,cJ,k,d,g,E,y,q]
 have V:∀(a b:ak (ℕ×ℤ)) (h:ℤ),((bN k a b h).2.2<=∑ j:Fin k,((bN k a b h).1.getD (Fin.val j) 0*x j+(bN k a b h).2.1.getD (Fin.val j) 0*m j)) ↔
  h<=ad a x+ad b m:=λa b h=>g4 a b h x m
 have Q:∀(a b:ak (ℕ×ℤ)) (h:ℤ),(∀c∈bW k a b h,c.2.2<=∑ j:Fin k,(c.1.getD (Fin.val j) 0*x j+c.2.1.getD (Fin.val j) 0*m j)) ↔
  ad a x+ad b m=h:=λa b h=>j9 a b h x m
 change (∀c∈(N S).2,c.2.2<=∑ j:Fin k,(c.1.getD (Fin.val j) 0*x j+c.2.1.getD (Fin.val j) 0*m j)) ↔ _;rw[I]
 have L:(∀c∈((Z y).flatMap λe=>[bN k [(a0 d g e,1)] [] 0,bN k [] [(a0 d g e,1)] 0])++(bW k ((Z y).map λe=>(a0 d g e,1)) [] 1++bW k [] ((Z y).map λe=>(a0 d g e,1)) 1)++((Z (cv d)).flatMap λv=>
    bW k ((q.filter λp=>p.1.dst=v).map λp=>(a0 d g p.2,1)) ((q.filter λp=>p.1.src=v).map λp=>(a0 d g p.2,-1)) 0)++
   ([aD d g,bb d g,be d g,q6Var d g,bi d g,bo d g,rPVar d g,aH d g].flatMap λv=>
    [bN k [(v,1)] [] 0,bN k [] [(v,1)] 0])++
   [bN k ((rPVar d g,1) :: (q.filter λp=>p.1.relP).map λp=>(a0 d g p.2,-1)) [] 0,bN k ((aH d g,1) :: (q.filter λp=>p.1.relQ).map λp=>(a0 d g p.2,-1)) [] 0]++
   bW k ((aD d g,64) :: (rPVar d g,-1) :: (q.filter λp=>p.1.depP=6).map λp=>(a0 d g p.2,1)) [(aD d g,-1)] 0++
   bW k ((bb d g,128) :: (rPVar d g,-1) :: (q.filter λp=>p.1.depP=7).map λp=>(a0 d g p.2,1)) [(bb d g,-1)] 0++
   bW k ((be d g,256) :: (rPVar d g,-1) :: (q.filter λp=>p.1.depP=8).map λp=>(a0 d g p.2,1)) [(be d g,-1)] 0++
   bW k ((q6Var d g,64) :: (aH d g,-1) :: (q.filter λp=>p.1.depQ=6).map λp=>(a0 d g p.2,1)) [(q6Var d g,-1)] 0++
   bW k ((bi d g,128) :: (aH d g,-1) :: (q.filter λp=>p.1.depQ=7).map λp=>(a0 d g p.2,1)) [(bi d g,-1)] 0++
   bW k ((bo d g,256) :: (aH d g,-1) :: (q.filter λp=>p.1.depQ=8).map λp=>(a0 d g p.2,1)) [(bo d g,-1)] 0++
   bW k ((db d g,1) :: q.map λp=>(a0 d g p.2,p.1.dz)) [(db d g,-1)] 0++
   ((Z d).flatMap λi=>
    bW k ((cl i,1) :: (q.filter λp=>p.1.uIdx=some i).map λp=>(a0 d g p.2,p.1.uDelta)) [(cl i,-1)] 0)++
   (S.2.zipIdx.flatMap λw=>
    bW k ((dQ d w.2,1) :: ((Z d).map λi=>(cl i,(ae w.1 i).2))++q.map λp=>(a0 d g p.2,if p.1.wordStart then w.1.1 else match p.1.wordUp with|some i=>(ae w.1 i).1-(ae w.1 i).2|none=>0))
     [(dQ d w.2,-1)] 0)++
   ((Z (d+g+1)).flatMap λo=>
    [bN k [(o,1)] [(aD d g,1)] 0,bN k [(o,-1)] [(aD d g,1)] 0,bN k [(o,1)] [(q6Var d g,1)] 0,bN k [(o,-1)] [(q6Var d g,1)] 0])++
   bW k [(bw d g,1)] [(bw d g,-1)] 0++
   [bN k [(bG d g,1)] [] 0,bN k [] [(bG d g,1)] 0,bN k [(bw d g,1),(bG d g,-1)] [] 0,bN k [] [(bw d g,1),(bG d g,-1)] 0]++
   bW k [(bG d g,1),(aD d g,2),(bb d g,2),(be d g,2),(q6Var d g,2),(bi d g,2),(bo d g,2),(a0 d g 0,-2)] [(bG d g,-1)] (-1)++
   (((Z k).filter λo=>o≠bw d g/\o≠bG d g).flatMap λo=>
    [bN k [(bw d g,1),(o,1)] [] 0,bN k [(bw d g,1),(o,-1)] [] 0,bN k [] [(bw d g,1),(o,1)] 0,bN k [] [(bw d g,1),(o,-1)] 0]),
   c.2.2<=∑ j:Fin k,(c.1.getD (Fin.val j) 0*x j+c.2.1.getD (Fin.val j) 0*m j)) ↔
  (∀e∈Z y,0<=ad [(a0 d g e,1)] x/\0<=ad [(a0 d g e,1)] m)/\
  (ad ((Z y).map λe=>(a0 d g e,1)) x=1/\ad ((Z y).map λe=>(a0 d g e,1)) m=1)/\
  (∀v∈Z (cv d),ad ((q.filter λp=>p.1.dst=v).map λp=>(a0 d g p.2,1)) x+ad ((q.filter λp=>p.1.src=v).map λp=>(a0 d g p.2,-1)) m=0)/\
  (∀v∈[aD d g,bb d g,be d g,q6Var d g,bi d g,bo d g,rPVar d g,aH d g],0<=ad [(v,1)] x/\0<=ad [(v,1)] m)/\
  (0<=ad ((rPVar d g,1) :: (q.filter λp=>p.1.relP).map λp=>(a0 d g p.2,-1)) x)/\
  (0<=ad ((aH d g,1) :: (q.filter λp=>p.1.relQ).map λp=>(a0 d g p.2,-1)) x)/\
  (ad ((aD d g,64) :: (rPVar d g,-1) :: (q.filter λp=>p.1.depP=6).map λp=>(a0 d g p.2,1)) x+ad [(aD d g,-1)] m=0)/\
  (ad ((bb d g,128) :: (rPVar d g,-1) :: (q.filter λp=>p.1.depP=7).map λp=>(a0 d g p.2,1)) x+ad [(bb d g,-1)] m=0)/\
  (ad ((be d g,256) :: (rPVar d g,-1) :: (q.filter λp=>p.1.depP=8).map λp=>(a0 d g p.2,1)) x+ad [(be d g,-1)] m=0)/\
  (ad ((q6Var d g,64) :: (aH d g,-1) :: (q.filter λp=>p.1.depQ=6).map λp=>(a0 d g p.2,1)) x+ad [(q6Var d g,-1)] m=0)/\
  (ad ((bi d g,128) :: (aH d g,-1) :: (q.filter λp=>p.1.depQ=7).map λp=>(a0 d g p.2,1)) x+ad [(bi d g,-1)] m=0)/\
  (ad ((bo d g,256) :: (aH d g,-1) :: (q.filter λp=>p.1.depQ=8).map λp=>(a0 d g p.2,1)) x+ad [(bo d g,-1)] m=0)/\
  (ad ((db d g,1) :: q.map λp=>(a0 d g p.2,p.1.dz)) x+ad [(db d g,-1)] m=0)/\
  (∀i∈Z d,ad ((cl i,1) :: (q.filter λp=>p.1.uIdx=some i).map λp=>(a0 d g p.2,p.1.uDelta)) x+ad [(cl i,-1)] m=0)/\
  (∀w∈S.2.zipIdx,ad ((dQ d w.2,1) :: ((Z d).map λi=>(cl i,(ae w.1 i).2))++q.map λp=>(a0 d g p.2,if p.1.wordStart then w.1.1 else match p.1.wordUp with|some i=>(ae w.1 i).1-(ae w.1 i).2|none=>0)) x+ad [(dQ d w.2,-1)] m=0)/\
  (∀o∈Z (d+g+1),0<=ad [(o,1)] x+ad [(aD d g,1)] m/\0<=ad [(o,-1)] x+ad [(aD d g,1)] m/\0<=ad [(o,1)] x+ad [(q6Var d g,1)] m/\0<=ad [(o,-1)] x+ad [(q6Var d g,1)] m)/\
  (ad [(bw d g,1)] x+ad [(bw d g,-1)] m=0)/\
  (0<=ad [(bG d g,1)] x/\0<=ad [(bG d g,1)] m/\0<=ad [(bw d g,1),(bG d g,-1)] x/\0<=ad [(bw d g,1),(bG d g,-1)] m)/\
  (ad [(bG d g,1),(aD d g,2),(bb d g,2),(be d g,2),(q6Var d g,2),(bi d g,2),(bo d g,2),(a0 d g 0,-2)] x+ad [(bG d g,-1)] m=-1)/\
  (∀o∈(Z k).filter λo=>o≠bw d g/\o≠bG d g,0<=ad [(bw d g,1),(o,1)] x/\0<=ad [(bw d g,1),(o,-1)] x/\0<=ad [(bw d g,1),(o,1)] m/\0<=ad [(bw d g,1),(o,-1)] m):=by
  simp only[R,M,kq,IsEmpty.forall_iff,implies_true,and_true,H]
  simp_rw [V,Q]
  simp only[aR,a8,gi,and_assoc]
 exact L
def k7 (S:X) (x:Fin (N S).1->ℤ) (i:ℕ) (d:i<(N S).1):ℤ:=x ⟨i,d⟩
lemma cW (d:ℕ):0<(J d).length:=by
 simp[J]
lemma k4 (S:X):(N S).1=S.1+S.2.length+11+(J S.1).length:=rfl
lemma aU {m:ℕ} {α:Type} (g:ak α) (k:ℕ) (q:k+g.length<=m) (x:Fin m->ℤ) (d:Fin g.length) (hoh:∀e:Fin g.length,x ⟨k+e.val,by omega⟩=if e=d then 1 else 0) (P:α->Bool) (f:α->ℤ):
 ad ((g.zipIdx.filter λp=>P p.1).map λp=>(k+p.2,f p.1)) x=if P g[d] then f g[d] else 0:=by
 rw[fT];rw[aQ d]
 . simp[show k+d.val< m by omega,hoh d]
 . intro e _ o
   simp[show k+e.val< m by omega,hoh e,o]
 . intro h;exact absurd (dk _) h
lemma fK {m:ℕ} {α:Type} (d:ak α) (g:ℕ) (o:g+d.length<=m) (x:Fin m->ℤ) (k:Fin d.length) (hoh:∀e:Fin d.length,x ⟨g+e.val,by omega⟩=if e=k then 1 else 0) (f:α->ℤ):
 ad (d.zipIdx.map λp=>(g+p.2,f p.1)) x=f d[k]:=by
 simpa using aU d g o x k hoh (λ_=>true) f
structure DecStep (S:X) (x x':Fin (N S).1->ℤ) where
 e:Fin (J S.1).length
 e':Fin (J S.1).length
 hoh:∀j:Fin (J S.1).length,x ⟨a0 S.1 S.2.length j.val,by dsimp[a0,N];omega⟩=if j=e then 1 else 0
 hoh':∀j:Fin (J S.1).length,x' ⟨a0 S.1 S.2.length j.val,by dsimp[a0,N];omega⟩=if j=e' then 1 else 0
 hconn:(J S.1)[e].dst=(J S.1)[e'].src
 hclk:∀v∈[aD S.1 S.2.length,bb S.1 S.2.length,be S.1 S.2.length,q6Var S.1 S.2.length,bi S.1 S.2.length,bo S.1 S.2.length,rPVar S.1 S.2.length,aH S.1 S.2.length],(∀hv:v<(N S).1,0<=x ⟨v,hv⟩/\0<=x' ⟨v,hv⟩)
 hrelP:(J S.1)[e].relP=true->1<=x ⟨rPVar S.1 S.2.length,by dsimp[rPVar,N];omega⟩
 hrelQ:(J S.1)[e].relQ=true->1<=x ⟨aH S.1 S.2.length,by dsimp[aH,N];omega⟩
 hP6:x' ⟨aD S.1 S.2.length,by dsimp[aD,N];omega⟩+x ⟨rPVar S.1 S.2.length,by dsimp[rPVar,N];omega⟩=64*x ⟨aD S.1 S.2.length,by dsimp[aD,N];omega⟩+if (J S.1)[e].depP=6 then 1 else 0
 hP7:x' ⟨bb S.1 S.2.length,by dsimp[bb,N];omega⟩+x ⟨rPVar S.1 S.2.length,by dsimp[rPVar,N];omega⟩=128*x ⟨bb S.1 S.2.length,by dsimp[bb,N];omega⟩+if (J S.1)[e].depP=7 then 1 else 0
 hP8:x' ⟨be S.1 S.2.length,by dsimp[be,N];omega⟩+x ⟨rPVar S.1 S.2.length,by dsimp[rPVar,N];omega⟩=256*x ⟨be S.1 S.2.length,by dsimp[be,N];omega⟩+if (J S.1)[e].depP=8 then 1 else 0
 hQ6:x' ⟨q6Var S.1 S.2.length,by dsimp[q6Var,N];omega⟩+x ⟨aH S.1 S.2.length,by dsimp[aH,N];omega⟩=64*x ⟨q6Var S.1 S.2.length,by dsimp[q6Var,N];omega⟩+if (J S.1)[e].depQ=6 then 1 else 0
 hQ7:x' ⟨bi S.1 S.2.length,by dsimp[bi,N];omega⟩+x ⟨aH S.1 S.2.length,by dsimp[aH,N];omega⟩=128*x ⟨bi S.1 S.2.length,by dsimp[bi,N];omega⟩+if (J S.1)[e].depQ=7 then 1 else 0
 hQ8:x' ⟨bo S.1 S.2.length,by dsimp[bo,N];omega⟩+x ⟨aH S.1 S.2.length,by dsimp[aH,N];omega⟩=256*x ⟨bo S.1 S.2.length,by dsimp[bo,N];omega⟩+if (J S.1)[e].depQ=8 then 1 else 0
 hZupd:x' ⟨db S.1 S.2.length,by dsimp[db,N];omega⟩=x ⟨db S.1 S.2.length,by dsimp[db,N];omega⟩+(J S.1)[e].dz
 hUupd:∀i:Fin S.1,x' ⟨cl i.val,by dsimp[cl,N];omega⟩=x ⟨cl i.val,by dsimp[cl,N];omega⟩+if (J S.1)[e].uIdx=some i.val then (J S.1)[e].uDelta else 0
 hVupd:∀k:Fin S.2.length,x' ⟨dQ S.1 k.val,by dsimp[dQ,N];omega⟩=x ⟨dQ S.1 k.val,by dsimp[dQ,N];omega⟩+(∑ i:Fin S.1,(ae S.2[k] i.val).2*x ⟨cl i.val,by dsimp[cl,N];omega⟩)+if (J S.1)[e].wordStart then S.2[k].1
  else match (J S.1)[e].wordUp with
   | some i=>(ae S.2[k] i).1-(ae S.2[k] i).2
   | none=>0
 hGuard:∀q:Fin (S.1+S.2.length+1),
  |x ⟨q.val,by dsimp[N];omega⟩|<=x' ⟨aD S.1 S.2.length,by dsimp[aD,N];omega⟩/\
  |x ⟨q.val,by dsimp[N];omega⟩|<=x' ⟨q6Var S.1 S.2.length,by dsimp[q6Var,N];omega⟩
 hL:x' ⟨bw S.1 S.2.length,by dsimp[bw,N];omega⟩=x ⟨bw S.1 S.2.length,by dsimp[bw,N];omega⟩
 hZB:0<=x ⟨bG S.1 S.2.length,by dsimp[bG,N];omega⟩/\x ⟨bG S.1 S.2.length,by dsimp[bG,N];omega⟩<=x ⟨bw S.1 S.2.length,by dsimp[bw,N];omega⟩/\0<=x' ⟨bG S.1 S.2.length,by dsimp[bG,N];omega⟩/\x' ⟨bG S.1 S.2.length,by dsimp[bG,N];omega⟩<=x' ⟨bw S.1 S.2.length,by dsimp[bw,N];omega⟩
 hBud:x' ⟨bG S.1 S.2.length,by dsimp[bG,N];omega⟩=x ⟨bG S.1 S.2.length,by dsimp[bG,N];omega⟩+2*(x ⟨aD S.1 S.2.length,by dsimp[aD,N];omega⟩+x ⟨bb S.1 S.2.length,by dsimp[bb,N];omega⟩+x ⟨be S.1 S.2.length,by dsimp[be,N];omega⟩+x ⟨q6Var S.1 S.2.length,by dsimp[q6Var,N];omega⟩+x ⟨bi S.1 S.2.length,by dsimp[bi,N];omega⟩+x ⟨bo S.1 S.2.length,by dsimp[bo,N];omega⟩)+1 -
  2*(if e.val=0 then 1 else 0)
lemma jU (S:X) (an:1<=S.1) (x m:Fin (N S).1->ℤ) (V:OMA.S_linear_constraint_loops_integer_termination.Step (N S).1 (N S).2 x m):
 Nonempty (DecStep S x m):=by
 have h:=(g0 S x m).mp V;simp only[a0] at h;have g:S.1+S.2.length+11+(J S.1).length<=(N S).1:=le_rfl;rcases h with⟨Q,⟨L,hXiS'⟩,al,ap,E,H,hP6,hP7,hP8,hQ6,hQ7,hQ8,hZ,hU,hV,hG,hL,hZB,hBud,_⟩
 have au:(N S).1=S.1+S.2.length+11+(J S.1).length:=rfl;rw[eg] at L hXiS'
 have Z:∀j:Fin (J S.1).length,0<=x ⟨S.1+S.2.length+11+j.val,by omega⟩:=λj=>by
  have:=(Q j.val (aj.mpr j.isLt)).1;simp only[aC,aR,a8,eF] at this;rwa[aM (by omega)] at this
 have am:∀j:Fin (J S.1).length,0<=m ⟨S.1+S.2.length+11+j.val,by omega⟩:=λj=>by
  have:=(Q j.val (aj.mpr j.isLt)).2;simp only[aC,aR,a8,eF] at this;rwa[aM (by omega)] at this
 rcases fP g x Z L with⟨e,hoh⟩
 rcases fP g m am hXiS' with⟨e',hoh'⟩
 have hconn:(J S.1)[e].dst=(J S.1)[e'].src:=by
  have ab:=(hE an (J S.1)[e] (a7 e.isLt)).2;have D:=al (J S.1)[e].dst (aj.mpr ab);rw[aU (J S.1) (S.1+S.2.length+11) g x e hoh (λd=>decide (d.dst=(J S.1)[e].dst)) (λ_=>1),aU (J S.1) (S.1+S.2.length+11) g m e' hoh' (λd=>decide (d.src=(J S.1)[e].dst)) (λ_=>-1)] at D;simp only[decide_true,↓reduceIte] at D
  by_cases R:(J S.1)[e'].src=(J S.1)[e].dst
  . exact R.symm
  . rw[af (by simpa using R)] at D;omega
 refine⟨{
  e:=e
  e':=e'
  hoh:=hoh
  hoh':=hoh'
  hconn:=hconn
  hclk:=λv q ag=>by
   have:=ap v q;simp only[aC,aR,a8,aM ag,eF] at this;exact this
  hrelP:=λy=>by
   rw[aC,aU (J S.1) (S.1+S.2.length+11) g x e hoh (λd=>d.relP) (λ_=>-1)] at E;simp only[y,↓reduceIte,eF] at E;rw[aM (by dsimp[rPVar];omega)] at E;omega
  hrelQ:=λy=>by
   rw[aC,aU (J S.1) (S.1+S.2.length+11) g x e hoh (λd=>d.relQ) (λ_=>-1)] at H;simp only[y,↓reduceIte,eF] at H;rw[aM (by dsimp[aH];omega)] at H;omega
  hP6:=by
   simp only[aC,aR,a8] at hP6;rw[aU (J S.1) (S.1+S.2.length+11) g x e hoh (λd=>decide (d.depP=6)) (λ_=>1)] at hP6
   repeat rw[aM (by dsimp[aD,rPVar];omega)] at hP6
   simp only[bd] at hP6;omega
  hP7:=by
   simp only[aC,aR,a8] at hP7;rw[aU (J S.1) (S.1+S.2.length+11) g x e hoh (λd=>decide (d.depP=7)) (λ_=>1)] at hP7
   repeat rw[aM (by dsimp[bb,rPVar];omega)] at hP7
   simp only[bd] at hP7;omega
  hP8:=by
   simp only[aC,aR,a8] at hP8;rw[aU (J S.1) (S.1+S.2.length+11) g x e hoh (λd=>decide (d.depP=8)) (λ_=>1)] at hP8
   repeat rw[aM (by dsimp[be,rPVar];omega)] at hP8
   simp only[bd] at hP8;omega
  hQ6:=by
   simp only[aC,aR,a8] at hQ6;rw[aU (J S.1) (S.1+S.2.length+11) g x e hoh (λd=>decide (d.depQ=6)) (λ_=>1)] at hQ6
   repeat rw[aM (by dsimp[q6Var,aH];omega)] at hQ6
   simp only[bd] at hQ6;omega
  hQ7:=by
   simp only[aC,aR,a8] at hQ7;rw[aU (J S.1) (S.1+S.2.length+11) g x e hoh (λd=>decide (d.depQ=7)) (λ_=>1)] at hQ7
   repeat rw[aM (by dsimp[bi,aH];omega)] at hQ7
   simp only[bd] at hQ7;omega
  hQ8:=by
   simp only[aC,aR,a8] at hQ8;rw[aU (J S.1) (S.1+S.2.length+11) g x e hoh (λd=>decide (d.depQ=8)) (λ_=>1)] at hQ8
   repeat rw[aM (by dsimp[bo,aH];omega)] at hQ8
   simp only[bd] at hQ8;omega
  hZupd:=by
   simp only[aC,aR,a8] at hZ;rw[fK (J S.1) (S.1+S.2.length+11) g x e hoh (λd=>d.dz)] at hZ
   repeat rw[aM (by dsimp[db];omega)] at hZ
   omega
  hUupd:=λi=>by
   have w:=hU i.val (aj.mpr i.isLt);simp only[aC,aR,a8] at w;rw[aU (J S.1) (S.1+S.2.length+11) g x e hoh (λd=>decide (d.uIdx=some i.val)) (λd=>d.uDelta)] at w
   repeat rw[aM (by dsimp[cl];omega)] at w
   simp only[bd] at w;omega
  hVupd:=λk=>by
   have U:(S.2[k],k.val)∈S.2.zipIdx:=by
    rw[d2];refine⟨k.val,by simp[k.isLt],by simp⟩
   have q:=hV (S.2[k],k.val) U;simp only[aC,gZ,aR,a8] at q;rw[eg,fK (J S.1) (S.1+S.2.length+11) g x e hoh (λd=>if d.wordStart then S.2[k].1 else match d.wordUp with|some i=>(ae S.2[k] i).1-(ae S.2[k] i).2|none=>0)] at q
   have hβ:∑ i∈C S.1,(if aa:cl i<(N S).1 then (ae S.2[k] i).2*x ⟨cl i,aa⟩ else 0)=∑ i:Fin S.1,(ae S.2[k] i.val).2*x ⟨cl i.val,by dsimp[cl];omega⟩:=by
    rw[<-cS];exact av rfl λi _=>by rw[aM (by dsimp[cl];omega)]
   rw[hβ] at q
   repeat rw[aM (by dsimp[dQ];omega)] at q
   omega
  hGuard:=λF=>by
   have I:=hG F.val (aj.mpr F.isLt);simp only[aC,aR,a8] at I;have Y:F.val<(N S).1:=by omega
   have ad:aD S.1 S.2.length<(N S).1:=by dsimp[aD];omega
   have ar:q6Var S.1 S.2.length<(N S).1:=by dsimp[q6Var];omega
   simp only[aM Y,aM ad,aM ar] at I;exact⟨abs_le.mpr ⟨by omega,by omega⟩,abs_le.mpr ⟨by omega,by omega⟩⟩
  hL:=by
   simp only[aC,aR,a8] at hL;have o:bw S.1 S.2.length<(N S).1:=by dsimp[bw];omega
   simp only[aM o] at hL;omega
  hZB:=by
   have o:bw S.1 S.2.length<(N S).1:=by dsimp[bw];omega
   have ai:bG S.1 S.2.length<(N S).1:=by dsimp[bG];omega
   have ax:m ⟨bw S.1 S.2.length,o⟩=x ⟨bw S.1 S.2.length,o⟩:=by
    simp only[aC,aR,a8,aM o] at hL;omega
   simp only[aC,aR,a8,aM ai,aM o] at hZB;omega
  hBud:=by
   have M:S.1+S.2.length+11<(N S).1:=by have:=cW S.1;omega
   have ao:x ⟨S.1+S.2.length+11,M⟩=if e.val=0 then 1 else 0:=by
    have:=hoh ⟨0,cW S.1⟩;simpa[j5,eq_comm] using this
   simp only[aC,aR,a8,aM (show bG S.1 S.2.length<(N S).1 by dsimp[bG];omega),aM (show aD S.1 S.2.length<(N S).1 by dsimp[aD];omega),aM (show bb S.1 S.2.length<(N S).1 by dsimp[bb];omega),aM (show be S.1 S.2.length<(N S).1 by dsimp[be];omega),aM (show q6Var S.1 S.2.length<(N S).1 by dsimp[q6Var];omega),aM (show bi S.1 S.2.length<(N S).1 by dsimp[bi];omega),aM (show bo S.1 S.2.length<(N S).1 by dsimp[bo];omega),aM M,ao] at hBud;omega
 }⟩
lemma jV (S:X) (x g:Fin (N S).1->ℤ) (e e':Fin (J S.1).length) (hoh:∀j:Fin (J S.1).length,x ⟨a0 S.1 S.2.length j.val,by dsimp[a0,N];omega⟩=if j=e then 1 else 0) (hoh':∀j:Fin (J S.1).length,g ⟨a0 S.1 S.2.length j.val,by dsimp[a0,N];omega⟩=if j=e' then 1 else 0) (hconn:(J S.1)[e].dst=(J S.1)[e'].src) (hclk:∀v∈[aD S.1 S.2.length,bb S.1 S.2.length,be S.1 S.2.length,q6Var S.1 S.2.length,bi S.1 S.2.length,bo S.1 S.2.length,rPVar S.1 S.2.length,aH S.1 S.2.length],∀w:v<(N S).1,0<=x ⟨v,w⟩/\0<=g ⟨v,w⟩) (hrelP:(J S.1)[e].relP=true->1<=x ⟨rPVar S.1 S.2.length,by dsimp[rPVar,N];omega⟩) (hrelQ:(J S.1)[e].relQ=true->1<=x ⟨aH S.1 S.2.length,by dsimp[aH,N];omega⟩) (hP6:g ⟨aD S.1 S.2.length,by dsimp[aD,N];omega⟩+x ⟨rPVar S.1 S.2.length,by dsimp[rPVar,N];omega⟩=64*x ⟨aD S.1 S.2.length,by dsimp[aD,N];omega⟩+if (J S.1)[e].depP=6 then 1 else 0) (hP7:g ⟨bb S.1 S.2.length,by dsimp[bb,N];omega⟩+x ⟨rPVar S.1 S.2.length,by dsimp[rPVar,N];omega⟩=128*x ⟨bb S.1 S.2.length,by dsimp[bb,N];omega⟩+if (J S.1)[e].depP=7 then 1 else 0) (hP8:g ⟨be S.1 S.2.length,by dsimp[be,N];omega⟩+x ⟨rPVar S.1 S.2.length,by dsimp[rPVar,N];omega⟩=256*x ⟨be S.1 S.2.length,by dsimp[be,N];omega⟩+if (J S.1)[e].depP=8 then 1 else 0) (hQ6:g ⟨q6Var S.1 S.2.length,by dsimp[q6Var,N];omega⟩+x ⟨aH S.1 S.2.length,by dsimp[aH,N];omega⟩=64*x ⟨q6Var S.1 S.2.length,by dsimp[q6Var,N];omega⟩+if (J S.1)[e].depQ=6 then 1 else 0) (hQ7:g ⟨bi S.1 S.2.length,by dsimp[bi,N];omega⟩+x ⟨aH S.1 S.2.length,by dsimp[aH,N];omega⟩=128*x ⟨bi S.1 S.2.length,by dsimp[bi,N];omega⟩+if (J S.1)[e].depQ=7 then 1 else 0) (hQ8:g ⟨bo S.1 S.2.length,by dsimp[bo,N];omega⟩+x ⟨aH S.1 S.2.length,by dsimp[aH,N];omega⟩=256*x ⟨bo S.1 S.2.length,by dsimp[bo,N];omega⟩+if (J S.1)[e].depQ=8 then 1 else 0) (hZupd:g ⟨db S.1 S.2.length,by dsimp[db,N];omega⟩=x ⟨db S.1 S.2.length,by dsimp[db,N];omega⟩+(J S.1)[e].dz) (hUupd:∀i:Fin S.1,g ⟨cl i.val,by dsimp[cl,N];omega⟩=x ⟨cl i.val,by dsimp[cl,N];omega⟩+if (J S.1)[e].uIdx=some i.val then (J S.1)[e].uDelta else 0) (hVupd:∀k:Fin S.2.length,g ⟨dQ S.1 k.val,by dsimp[dQ,N];omega⟩=x ⟨dQ S.1 k.val,by dsimp[dQ,N];omega⟩+(∑ i:Fin S.1,(ae S.2[k] i.val).2*x ⟨cl i.val,by dsimp[cl,N];omega⟩)+if (J S.1)[e].wordStart then S.2[k].1 else match (J S.1)[e].wordUp with
   | some i=>(ae S.2[k] i).1-(ae S.2[k] i).2
   | none=>0)
 (hGuard:∀o:Fin (S.1+S.2.length+1),
  |x ⟨o.val,by dsimp[N];omega⟩|<=g ⟨aD S.1 S.2.length,by dsimp[aD,N];omega⟩/\
  |x ⟨o.val,by dsimp[N];omega⟩|<=g ⟨q6Var S.1 S.2.length,by dsimp[q6Var,N];omega⟩)
 (hL:g ⟨bw S.1 S.2.length,by dsimp[bw,N];omega⟩=x ⟨bw S.1 S.2.length,by dsimp[bw,N];omega⟩)
 (hZB:0<=x ⟨bG S.1 S.2.length,by dsimp[bG,N];omega⟩/\x ⟨bG S.1 S.2.length,by dsimp[bG,N];omega⟩<=x ⟨bw S.1 S.2.length,by dsimp[bw,N];omega⟩/\0<=g ⟨bG S.1 S.2.length,by dsimp[bG,N];omega⟩/\g ⟨bG S.1 S.2.length,by dsimp[bG,N];omega⟩<=g ⟨bw S.1 S.2.length,by dsimp[bw,N];omega⟩)
 (hBud:g ⟨bG S.1 S.2.length,by dsimp[bG,N];omega⟩=x ⟨bG S.1 S.2.length,by dsimp[bG,N];omega⟩+2*(x ⟨aD S.1 S.2.length,by dsimp[aD,N];omega⟩+x ⟨bb S.1 S.2.length,by dsimp[bb,N];omega⟩+x ⟨be S.1 S.2.length,by dsimp[be,N];omega⟩+x ⟨q6Var S.1 S.2.length,by dsimp[q6Var,N];omega⟩+x ⟨bi S.1 S.2.length,by dsimp[bi,N];omega⟩+x ⟨bo S.1 S.2.length,by dsimp[bo,N];omega⟩)+1-2*(if e.val=0 then 1 else 0))
 (ap:∀o:Fin (N S).1,o.val≠bw S.1 S.2.length->o.val≠bG S.1 S.2.length->
  |x o|<=x ⟨bw S.1 S.2.length,by dsimp[bw,N];omega⟩/\
  |g o|<=g ⟨bw S.1 S.2.length,by dsimp[bw,N];omega⟩):
 OMA.S_linear_constraint_loops_integer_termination.Step (N S).1 (N S).2 x g:=by
 rw[g0];simp only[a0] at hoh hoh' ⊢;have ax:(N S).1=S.1+S.2.length+11+(J S.1).length:=rfl;have m:S.1+S.2.length+11+(J S.1).length<=(N S).1:=le_rfl;refine⟨?_,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . intro j q
   have R:j<(J S.1).length:=aj.mp q;simp only[aC,aR,a8,eF];have Y:S.1+S.2.length+11+j<(N S).1:=by omega
   rw[aM Y,aM Y];have L:=hoh ⟨j,R⟩;have I:=hoh' ⟨j,R⟩;rw[L,I];split_ifs<;>omega
 . rw[eg,<-cS,aQ e]
   . rw[aM (show S.1+S.2.length+11+e.val<(N S).1 by omega)];simpa using hoh e
   . intro j _ q;rw[aM (show S.1+S.2.length+11+j.val<(N S).1 by omega)];simp[hoh j,q]
   . intro h;exact absurd (dk _) h
 . rw[eg,<-cS,aQ e']
   . rw[aM (show S.1+S.2.length+11+e'.val<(N S).1 by omega)];simpa using hoh' e'
   . intro j _ q;rw[aM (show S.1+S.2.length+11+j.val<(N S).1 by omega)];simp[hoh' j,q]
   . intro h;exact absurd (dk _) h
 . intro v _
   rw[aU (J S.1) (S.1+S.2.length+11) m x e hoh (λd=>decide (d.dst=v)) (λ_=>1),aU (J S.1) (S.1+S.2.length+11) m g e' hoh' (λd=>decide (d.src=v)) (λ_=>-1)];simp only[bd,hconn];split_ifs<;>omega
 . intro v w
   have D:v<(N S).1:=by
    simp at w;rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
     (dsimp[aD,bb,be,q6Var,bi,bo,rPVar,aH];omega)
   simp only[aC,aR,a8,eF];rw[aM D,aM D];exact hclk v w D
 . rw[aC,aU (J S.1) (S.1+S.2.length+11) m x e hoh (λd=>d.relP) (λ_=>-1),
    aM (show rPVar S.1 S.2.length<(N S).1 by dsimp[rPVar];omega),eF]
   by_cases h:(J S.1)[e].relP=true
   . simp only[h,↓reduceIte];have:=hrelP h;omega
   . simp only[h,aK,↓reduceIte];have:=(hclk (rPVar S.1 S.2.length) (by simp) (by dsimp[rPVar];omega)).1;omega
 . rw[aC,aU (J S.1) (S.1+S.2.length+11) m x e hoh (λd=>d.relQ) (λ_=>-1),
    aM (show aH S.1 S.2.length<(N S).1 by dsimp[aH];omega),eF]
   by_cases h:(J S.1)[e].relQ=true
   . simp only[h,↓reduceIte];have:=hrelQ h;omega
   . simp only[h,aK,↓reduceIte];have:=(hclk (aH S.1 S.2.length) (by simp) (by dsimp[aH];omega)).1;omega
 . simp only[aC,aR,a8]
   rw[aU (J S.1) (S.1+S.2.length+11) m x e hoh (λd=>decide (d.depP=6)) (λ_=>1)]
   repeat rw[aM (by dsimp[aD,rPVar];omega)]
   simp only[bd];omega
 . simp only[aC,aR,a8]
   rw[aU (J S.1) (S.1+S.2.length+11) m x e hoh (λd=>decide (d.depP=7)) (λ_=>1)]
   repeat rw[aM (by dsimp[bb,rPVar];omega)]
   simp only[bd];omega
 . simp only[aC,aR,a8]
   rw[aU (J S.1) (S.1+S.2.length+11) m x e hoh (λd=>decide (d.depP=8)) (λ_=>1)]
   repeat rw[aM (by dsimp[be,rPVar];omega)]
   simp only[bd];omega
 . simp only[aC,aR,a8]
   rw[aU (J S.1) (S.1+S.2.length+11) m x e hoh (λd=>decide (d.depQ=6)) (λ_=>1)]
   repeat rw[aM (by dsimp[q6Var,aH];omega)]
   simp only[bd];omega
 . simp only[aC,aR,a8]
   rw[aU (J S.1) (S.1+S.2.length+11) m x e hoh (λd=>decide (d.depQ=7)) (λ_=>1)]
   repeat rw[aM (by dsimp[bi,aH];omega)]
   simp only[bd];omega
 . simp only[aC,aR,a8]
   rw[aU (J S.1) (S.1+S.2.length+11) m x e hoh (λd=>decide (d.depQ=8)) (λ_=>1)]
   repeat rw[aM (by dsimp[bo,aH];omega)]
   simp only[bd];omega
 . simp only[aC,aR,a8]
   rw[fK (J S.1) (S.1+S.2.length+11) m x e hoh (λd=>d.dz)]
   repeat rw[aM (by dsimp[db];omega)]
   omega
 . intro i V
   simp only[aC,aR,a8];rw[aU (J S.1) (S.1+S.2.length+11) m x e hoh (λd=>decide (d.uIdx=some i)) (λd=>d.uDelta)];have ab:cl i<(N S).1:=by dsimp[cl];have:=aj.mp V;omega
   simp only[aM ab,bd];have h:=hUupd ⟨i,aj.mp V⟩;dsimp only at h;omega
 . intro au Q
   rw[d2] at Q;rcases Q with⟨k,Z,rfl⟩
   have ag:k<S.2.length:=by simpa using Z
   have an:(S.2.zipIdx)[k]'Z=(S.2[k]'ag,k):=by simp
   rw[an];simp only[aC,gZ,aR,a8];rw[eg,fK (J S.1) (S.1+S.2.length+11) m x e hoh (λd=>if d.wordStart then S.2[k].1 else match d.wordUp with|some i=>(ae S.2[k] i).1-(ae S.2[k] i).2|none=>0)]
   have hβ:∑ i∈C S.1,(if q:cl i<(N S).1 then (ae S.2[k] i).2*x ⟨cl i,q⟩ else 0)=∑ i:Fin S.1,(ae S.2[k] i.val).2*x ⟨cl i.val,by dsimp[cl];omega⟩:=by
    rw[<-cS];exact av rfl λi _=>by rw[aM (by dsimp[cl];omega)]
   have D:dQ S.1 k<(N S).1:=by dsimp[dQ];omega
   simp only[hβ,aM D];have h:=hVupd ⟨k,ag⟩;simp only[fO] at h ⊢;rw[h];ring
 . intro o F
   have al:o<S.1+S.2.length+1:=aj.mp F;have H:=hGuard ⟨o,al⟩;dsimp only at H;have E:o<(N S).1:=by omega
   have aa:aD S.1 S.2.length<(N S).1:=by dsimp[aD];omega
   have ai:q6Var S.1 S.2.length<(N S).1:=by dsimp[q6Var];omega
   simp only[aC,aR,a8,aM E,aM aa,aM ai];have L:=abs_le.mp H.1;have I:=abs_le.mp H.2;refine⟨by omega,by omega,by omega,by omega⟩
 . have y:bw S.1 S.2.length<(N S).1:=by dsimp[bw];omega
   simp only[aC,aR,a8,aM y];omega
 . have ao:bG S.1 S.2.length<(N S).1:=by dsimp[bG];omega
   have y:bw S.1 S.2.length<(N S).1:=by dsimp[bw];omega
   simp only[aC,aR,a8,aM ao,aM y];omega
 . have M:S.1+S.2.length+11<(N S).1:=by have:=cW S.1;omega
   have am:x ⟨S.1+S.2.length+11,M⟩=if e.val=0 then 1 else 0:=by
    have:=hoh ⟨0,cW S.1⟩;simpa[j5,eq_comm] using this
   simp only[aC,aR,a8,aM (show bG S.1 S.2.length<(N S).1 by dsimp[bG];omega),aM (show aD S.1 S.2.length<(N S).1 by dsimp[aD];omega),aM (show bb S.1 S.2.length<(N S).1 by dsimp[bb];omega),aM (show be S.1 S.2.length<(N S).1 by dsimp[be];omega),aM (show q6Var S.1 S.2.length<(N S).1 by dsimp[q6Var];omega),aM (show bi S.1 S.2.length<(N S).1 by dsimp[bi];omega),aM (show bo S.1 S.2.length<(N S).1 by dsimp[bo];omega),aM M,am];omega
 . intro o F
   simp only[List.mem_filter,aj,bd] at F;rcases F with⟨E,ar,ad⟩
   have U:=ap ⟨o,E⟩ ar ad;have L:=abs_le.mp U.1;have I:=abs_le.mp U.2;have y:bw S.1 S.2.length<(N S).1:=by dsimp[bw];omega
   simp only[aC,aR,a8,aM y,aM E];refine⟨by omega,by omega,by omega,by omega⟩
end hA
namespace hA
open BigOperators
lemma je {m:ℕ} {d:ed} (k:d∈J m) (hsrc:d.src=0):
 d={U 0 0 with isWait:=true}\/d={U 0 1 with depP:=6}:=by
 simp only[J,az,an,ao,bp] at k;rcases k with ((((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|h)|h)|h)|h
 . left;rfl
 . right;rfl
 . simp[U] at hsrc
 . simp[U] at hsrc
 . simp[U] at hsrc
 . simp[U] at hsrc
 . simp[U] at hsrc
 . simp[U] at hsrc
 . simp[U] at hsrc
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp[U,ab] at hsrc
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp[U,ab] at hsrc
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨i,_,g⟩)|(rfl|rfl)
   . simp[U,ab] at hsrc
   . rcases g with rfl|rfl|rfl|rfl<;>(try split_ifs at hsrc)<;>simp[U,aZ,a6] at hsrc
   . simp[U,aJ] at hsrc
   . simp[U,aJ] at hsrc
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨i,_,g⟩)|(rfl|rfl)
   . simp[U,ab] at hsrc
   . rcases g with rfl|rfl|rfl|rfl<;>(try split_ifs at hsrc)<;>simp[U,aZ,a6] at hsrc
   . simp[U,aJ] at hsrc
   . simp[U,aJ] at hsrc
lemma jf {m v:ℕ} {g:ed} (k:g∈J m) (q:1<=v) (o:v<=7) (hsrc:g.src=v):
 g=(if v=4 then {U 4 5 with depP:=7} else if v=7 then {U 7 (ab false 0) with depP:=8} else U v (v+1)):=by
 simp only[J,az,an,ao,bp] at k;rcases k with ((((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|h)|h)|h)|h
 . simp[U] at hsrc;omega
 . simp[U] at hsrc;omega
 . simp[U] at hsrc;subst hsrc;simp
 . simp[U] at hsrc;subst hsrc;simp
 . simp[U] at hsrc;subst hsrc;simp
 . simp[U] at hsrc;subst hsrc;simp
 . simp[U] at hsrc;subst hsrc;simp
 . simp[U] at hsrc;subst hsrc;simp
 . simp[U] at hsrc;subst hsrc;simp
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>(simp[U,ab] at hsrc;omega)
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>(simp[U,ab] at hsrc;omega)
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨i,_,d⟩)|(rfl|rfl)
   . simp[U,ab] at hsrc;omega
   . rcases d with rfl|rfl|rfl|rfl<;>(try split_ifs at hsrc)<;>(simp[U,aZ,a6] at hsrc;omega)
   . simp[U,aJ] at hsrc;omega
   . simp[U,aJ] at hsrc;omega
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨i,_,d⟩)|(rfl|rfl)
   . simp[U,ab] at hsrc;omega
   . rcases d with rfl|rfl|rfl|rfl<;>(try split_ifs at hsrc)<;>(simp[U,aZ,a6] at hsrc;omega)
   . simp[U,aJ] at hsrc;omega
   . simp[U,aJ] at hsrc;omega
lemma eh {m p:ℕ} {d:Bool} {g:ed} (o:g∈J m) (q:p<=3) (hsrc:g.src=ab d p):(p=0/\(g=U (ab d 0) (ab d 0)\/g=if d then {U (ab d 0) (ab d 1) with depP:=6,dz:=3} else {U (ab d 0) (ab d 1) with depQ:=6,dz:=3}))\/(p=1/\(g={U (ab d 1) (ab d 1) with dz:=3}\/g=if d then {U (ab d 1) (ab d 2) with depP:=7,dz:=-4} else {U (ab d 1) (ab d 2) with depQ:=7,dz:=-4}))\/(p=2/\(g={U (ab d 2) (ab d 2) with dz:=-4}\/g=if d then {U (ab d 2) (ab d 3) with depP:=8,dz:=0} else {U (ab d 2) (ab d 3) with depQ:=8,dz:=0}))\/(p=3/\(g=U (ab d 3) (ab d 3)\/g=(if d then {U (ab d 3) (ab (!d) 0) with relQ:=true} else {U (ab d 3) (ab (!d) 0) with relP:=true})\/g={U (ab d 3) (aZ m (!d) 0) with wordStart:=true})):=by
 simp only[J,az,an,ao,bp] at o;rcases o with ((((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|h)|h)|h)|h
 . simp[U,ab] at hsrc;cases d<;>omega
 . simp[U,ab] at hsrc;cases d<;>omega
 . simp[U,ab] at hsrc;cases d<;>omega
 . simp[U,ab] at hsrc;cases d<;>omega
 . simp[U,ab] at hsrc;cases d<;>omega
 . simp[U,ab] at hsrc;cases d<;>omega
 . simp[U,ab] at hsrc;cases d<;>omega
 . simp[U,ab] at hsrc;cases d<;>omega
 . simp[U,ab] at hsrc;cases d<;>omega
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
    (cases d<;>simp[U,ab] at hsrc ⊢<;>omega)
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
    (cases d<;>simp[U,ab] at hsrc ⊢<;>omega)
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨i,_,k⟩)|(rfl|rfl)
   . cases d<;>simp[U,ab] at hsrc ⊢<;>omega
   . rcases k with rfl|rfl|rfl|rfl<;>(try split_ifs at hsrc)<;>
      (cases d<;>simp[U,ab,aZ,a6] at hsrc<;>omega)
   . cases d<;>simp[U,ab,aJ] at hsrc<;>omega
   . cases d<;>simp[U,ab,aJ] at hsrc<;>omega
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨i,_,k⟩)|(rfl|rfl)
   . cases d<;>simp[U,ab] at hsrc ⊢<;>omega
   . rcases k with rfl|rfl|rfl|rfl<;>(try split_ifs at hsrc)<;>
      (cases d<;>simp[U,ab,aZ,a6] at hsrc<;>omega)
   . cases d<;>simp[U,ab,aJ] at hsrc<;>omega
   . cases d<;>simp[U,ab,aJ] at hsrc<;>omega
lemma h4 {g i:ℕ} {d:Bool} {k:ed} (o:k∈J g) (w:i<g) (hsrc:k.src=aZ g d i):
 k={U (aZ g d i) (aZ g d i) with uIdx:=some i,uDelta:=1,wordUp:=some i}\/
 k=U (aZ g d i) (a6 g d i):=by
 simp only[J,az,an,ao,bp] at o;rcases o with ((((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|h)|h)|h)|h
 . cases d<;>(simp[U,aZ] at hsrc;omega)
 . cases d<;>(simp[U,aZ] at hsrc;omega)
 . cases d<;>(simp[U,aZ] at hsrc;omega)
 . cases d<;>(simp[U,aZ] at hsrc;omega)
 . cases d<;>(simp[U,aZ] at hsrc;omega)
 . cases d<;>(simp[U,aZ] at hsrc;omega)
 . cases d<;>(simp[U,aZ] at hsrc;omega)
 . cases d<;>(simp[U,aZ] at hsrc;omega)
 . cases d<;>(simp[U,aZ] at hsrc;omega)
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
    (cases d<;>simp[U,ab,aZ] at hsrc<;>omega)
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
    (cases d<;>simp[U,ab,aZ] at hsrc<;>omega)
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨j,q,m⟩)|(rfl|rfl)
   . cases d<;>simp[U,ab,aZ] at hsrc<;>omega
   . rcases m with rfl|rfl|rfl|rfl<;>(try split_ifs at hsrc)<;>
      (cases d<;>simp[U,aZ,a6] at hsrc<;>try omega)
     . subst hsrc;left;rfl
     . subst hsrc;right;rfl
   . cases d<;>simp[U,aJ,aZ] at hsrc<;>omega
   . cases d<;>simp[U,aJ,aZ] at hsrc<;>omega
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨j,q,m⟩)|(rfl|rfl)
   . cases d<;>simp[U,ab,aZ] at hsrc<;>omega
   . rcases m with rfl|rfl|rfl|rfl<;>(try split_ifs at hsrc)<;>
      (cases d<;>simp[U,aZ,a6] at hsrc<;>try omega)
     . subst hsrc;left;rfl
     . subst hsrc;right;rfl
   . cases d<;>simp[U,aJ,aZ] at hsrc<;>omega
   . cases d<;>simp[U,aJ,aZ] at hsrc<;>omega
lemma h5 {g i:ℕ} {d:Bool} {m:ed} (q:m∈J g) (y:i<g) (hsrc:m.src=a6 g d i):
 m={U (a6 g d i) (a6 g d i) with uIdx:=some i,uDelta:=-1}\/
 m=(if i+1<g then U (a6 g d i) (aZ g d (i+1)) else if d then {U (a6 g d i) (aJ d) with relP:=true} else {U (a6 g d i) (aJ d) with relQ:=true}):=by
 simp only[J,az,an,ao,bp] at q;rcases q with ((((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|h)|h)|h)|h
 . cases d<;>(simp[U,a6,aZ] at hsrc;try omega)
 . cases d<;>(simp[U,a6,aZ] at hsrc;try omega)
 . cases d<;>(simp[U,a6,aZ] at hsrc;try omega)
 . cases d<;>(simp[U,a6,aZ] at hsrc;try omega)
 . cases d<;>(simp[U,a6,aZ] at hsrc;try omega)
 . cases d<;>(simp[U,a6,aZ] at hsrc;try omega)
 . cases d<;>(simp[U,a6,aZ] at hsrc;try omega)
 . cases d<;>(simp[U,a6,aZ] at hsrc;try omega)
 . cases d<;>(simp[U,a6,aZ] at hsrc;try omega)
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
    (cases d<;>simp[U,ab,a6,aZ] at hsrc<;>omega)
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
    (cases d<;>simp[U,ab,a6,aZ] at hsrc<;>omega)
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨j,w,o⟩)|(rfl|rfl)
   . cases d<;>simp[U,ab,a6,aZ] at hsrc<;>omega
   . rcases o with rfl|rfl|rfl|rfl
     . cases d<;>(simp[U,aZ,a6] at hsrc;omega)
     . cases d<;>(simp[U,aZ,a6] at hsrc;omega)
     . cases d<;>(simp[U,aZ,a6] at hsrc;try omega)
       subst hsrc;left;rfl
     . by_cases k:j+1<g
       . simp only[k,↓reduceIte] at hsrc ⊢
         cases d<;>(simp[U,aZ,a6] at hsrc;try omega)
         subst hsrc;right;simp[k]
       . simp only[k,↓reduceIte] at hsrc ⊢
         cases d<;>(simp[U,aZ,a6] at hsrc;try omega)
         subst hsrc;right;simp[k]
   . cases d<;>simp[U,aJ,a6,aZ] at hsrc<;>omega
   . cases d<;>simp[U,aJ,a6,aZ] at hsrc<;>omega
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨j,w,o⟩)|(rfl|rfl)
   . cases d<;>simp[U,ab,a6,aZ] at hsrc<;>omega
   . rcases o with rfl|rfl|rfl|rfl
     . cases d<;>(simp[U,aZ,a6] at hsrc;omega)
     . cases d<;>(simp[U,aZ,a6] at hsrc;omega)
     . cases d<;>(simp[U,aZ,a6] at hsrc;try omega)
       subst hsrc;left;rfl
     . by_cases k:j+1<g
       . simp only[k,↓reduceIte] at hsrc ⊢
         cases d<;>(simp[U,aZ,a6] at hsrc;try omega)
         subst hsrc;right;simp[k]
       . simp only[k,↓reduceIte] at hsrc ⊢
         cases d<;>(simp[U,aZ,a6] at hsrc;try omega)
         subst hsrc;right;simp[k]
   . cases d<;>simp[U,aJ,a6,aZ] at hsrc<;>omega
   . cases d<;>simp[U,aJ,a6,aZ] at hsrc<;>omega
lemma kJ {o:ℕ} {d:Bool} {g:ed} (m:g∈J o) (hsrc:g.src=aJ d):
 g=U (aJ d) (aJ d)\/
 g=(if d then {U (aJ d) 0 with relQ:=true} else {U (aJ d) 0 with relP:=true}):=by
 simp only[J,az,an,ao,bp] at m;rcases m with ((((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|h)|h)|h)|h
 . cases d<;>(simp[U,aJ] at hsrc;try omega)
 . cases d<;>(simp[U,aJ] at hsrc;try omega)
 . cases d<;>(simp[U,aJ] at hsrc;try omega)
 . cases d<;>(simp[U,aJ] at hsrc;try omega)
 . cases d<;>(simp[U,aJ] at hsrc;try omega)
 . cases d<;>(simp[U,aJ] at hsrc;try omega)
 . cases d<;>(simp[U,aJ] at hsrc;try omega)
 . cases d<;>(simp[U,aJ] at hsrc;try omega)
 . cases d<;>(simp[U,aJ] at hsrc;try omega)
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
    (cases d<;>simp[U,ab,aJ] at hsrc<;>omega)
 . simp only[b8,an,ao,bp] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
    (cases d<;>simp[U,ab,aJ] at hsrc<;>omega)
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨j,_,k⟩)|(rfl|rfl)
   . cases d<;>simp[U,ab,aJ] at hsrc<;>omega
   . rcases k with rfl|rfl|rfl|rfl<;>(try split_ifs at hsrc)<;>
      (cases d<;>simp[U,aZ,a6,aJ] at hsrc<;>omega)
   . cases d<;>simp[U,aJ] at hsrc ⊢
   . cases d<;>simp[U,aJ] at hsrc ⊢
 . simp only[bV,az,an,a3,aj,
    ao,bp] at h
   rcases h with (rfl |⟨j,_,k⟩)|(rfl|rfl)
   . cases d<;>simp[U,ab,aJ] at hsrc<;>omega
   . rcases k with rfl|rfl|rfl|rfl<;>(try split_ifs at hsrc)<;>
      (cases d<;>simp[U,aZ,a6,aJ] at hsrc<;>omega)
   . cases d<;>simp[U,aJ] at hsrc ⊢
   . cases d<;>simp[U,aJ] at hsrc ⊢
lemma dR (d:ℕ) (g:Bool) (i:ℕ) (m:i<d):
 {U (ab (!g) 3) (aZ d g 0) with wordStart:=true}∈J d/\
 {U (aZ d g i) (aZ d g i) with uIdx:=some i,uDelta:=1,wordUp:=some i}∈J d/\
 U (aZ d g i) (a6 d g i)∈J d/\
 {U (a6 d g i) (a6 d g i) with uIdx:=some i,uDelta:=-1}∈J d/\
 (if i+1<d then U (a6 d g i) (aZ d g (i+1)) else if g then {U (a6 d g i) (aJ g) with relP:=true} else {U (a6 d g i) (aJ g) with relQ:=true})∈J d/\
 U (aJ g) (aJ g)∈J d/\
 (if g then {U (aJ g) 0 with relQ:=true} else {U (aJ g) 0 with relP:=true})∈J d:=by
 have k:∀e∈bV d g,e∈J d:=by
  intro e o;cases g<;>simp[J,o]
 refine⟨k _ (by simp[bV]),k _ (by simp only[bV,an,az,a3,aj];left;exact Or.inr ⟨i,m,by simp⟩),k _ (by simp only[bV,an,az,a3,aj];left;exact Or.inr ⟨i,m,by simp⟩),k _ (by simp only[bV,an,az,a3,aj];left;exact Or.inr ⟨i,m,by simp⟩),k _ (by simp only[bV,an,az,a3,aj];left;exact Or.inr ⟨i,m,by simp⟩),k _ (by simp[bV]),k _ (by simp[bV])⟩
lemma im (n:ℕ) (α β:ℤ):(∑ j∈C n,(β*(j:ℤ)+(α-β)))+β*(n:ℤ)+(∑ j∈C n,β*((n-j:ℕ):ℤ))=α*(n:ℤ)+β*(n:ℤ)^2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[ap,jD];have d:∑ j∈C n,β*((n+1-(j+1):ℕ):ℤ)=∑ j∈C n,β*((n-j:ℕ):ℤ):=av rfl λj _=>by simp
  rw[d];push_cast;linarith
def H (i:ℕ):ℕ:=10*2^i-10
def Y (i:ℕ):ℕ:=14*2^i-10
def M (i:ℕ):ℕ:=17*2^i-10
def V (i:ℕ):ℕ:=38*2^i-10
lemma aY (i:ℕ):
 Y i=H i+4*2^i/\
 M i=Y i+3*2^i/\
 V i=H i+28*2^i/\
 M i+1<H (i+1)/\
 M (i+1)<V i/\
 V i+1<H (i+2)/\
 V (i+1)=19*2^(i+2)-10:=by
 have g:1<=2^i:=aO i 2 (by norm_num);have k:2^(i+1)=2*2^i:=by rw[eX];ring
 have d:2^(i+2)=4*2^i:=by rw[eX,eX];ring
 dsimp only[H,Y,M,V];omega
lemma ie (d:ℕ) (g:1<=d):3*d<=64^d:=by
 induction d with
 | zero=>omega
 | succ d ih=>
  cases d with
  | zero=>norm_num
  | succ d=>
   have:=ih (by omega);rw[eX];omega
end hA
namespace hA
open BigOperators
def clkSel (b:Bool) (P d:fn):fn:=if b then d else P
def bq (b:Bool) (d:ed):ℕ:=if b then d.depQ else d.depP
def bM (b:Bool) (d:ed):Bool:=if b then d.relQ else d.relP
lemma eB {t t2 v:ℕ} (k:ℕ->ed) (hconn:∀d,(k d).dst=(k (d+1)).src) (J:t<t2) (hsrc:(k t).src=v) (I:(k t2).src≠v):
 ∃g:ℕ,t<=g/\g<t2/\(∀d,t<=d->d<g->(k d).src=v/\(k d).dst=v)/\(k g).src=v/\(k g).dst≠v:=by
 have q:∃d,t<=d/\d<t2/\(k d).dst≠v:=by
  by_contra h
  push Not at h
  have L:∀d,t<=d->d<=t2->(k d).src=v:=by
   intro d N Q
   induction d with
   | zero=>
    have w:t=0:=by omega
    rw[<-w];exact hsrc
   | succ d _=>
    by_cases y:t<=d
    . rw[<-hconn d];exact h d y (by omega)
    . have D:t=d+1:=by omega
      rw[<-D];exact hsrc
  exact I (L t2 (ch J) le_rfl)
 classical
 let g:=bv q;have E:=bJ q;refine⟨g,E.1,E.2.1,?_,?_,E.2.2⟩
 . have F:∀d,t<=d->d<g->(k d).dst=v:=λd m o=>by
    by_contra C;exact eV q o ⟨m,by omega,C⟩
   have M:∀d,t<=d->d<g->(k d).src=v:=by
    intro d m o
    induction d with
    | zero=>
     have w:t=0:=by omega
     rw[<-w];exact hsrc
    | succ d _=>
     by_cases y:t<=d
     . rw[<-hconn d];exact F d y (by omega)
     . have D:t=d+1:=by omega
       rw[<-D];exact hsrc
   intro d m o;exact⟨M d m o,F d m o⟩
 . by_cases H:g=t
   . rw[H];exact hsrc
   . have hprev:(k (g-1)).dst=v:=by
      by_contra C;exact eV q (by omega:g-1<g) ⟨by omega,by omega,C⟩
     have:=hconn (g-1);rw[show g-1+1=g by omega] at this;rw[<-this,hprev]
structure OpenInv (ℓ m:ℕ) (g:ℕ->ed) (P Q:ℕ->fn) (z:ℕ->ℤ) (u:ℕ->Fin ℓ->ℤ) (v:ℕ->Fin m->ℤ) (s t2:ℕ) (turn:Bool) (t_cur:ℕ):Prop where
 hs_le:s<=t_cur
 ht_lt:t_cur<t2
 hsrc:(g t_cur).src=ab turn 0
 hz0:z t_cur=0
 hu0:∀i,u t_cur i=0
 hv0:∀k,v t_cur k=0
 hprev:∃t0 a b c h:ℕ,s<=t0/\t0<=a/\a<b/\b<c/\c<t_cur/\0<h/\b=a+4*h/\c=b+3*h/\clkSel turn (P t0) (Q t0)=ClockState.zero/\(∀t,t0<=t->t<t_cur->bq turn (g t)=if t=a then 6 else if t=b then 7 else if t=c then 8 else 0)/\(∀t,t0<=t->t<t_cur->bM turn (g t)=false)
 hcur:∃t0':ℕ,s<=t0'/\t0'<=t_cur/\clkSel (!turn) (P t0') (Q t0')=ClockState.zero/\(∀t,t0'<=t->t<t_cur->bq (!turn) (g t)=0/\bM (!turn) (g t)=false)
set_option maxHeartbeats 600000 in
lemma jg (S:X) (cn:1<=S.1) (cj:∀e∈S.2,e.2.length<=S.1) (m:ℕ->ed) (P al:ℕ->fn) (bc aX:ℕ->ℕ) (u:ℕ->Fin S.1->ℤ) (v:ℕ->Fin S.2.length->ℤ) (t2:ℕ) (aP:∀t,m t∈J S.1) (hconn:∀t,(m t).dst=(m (t+1)).src) (cO:∀b t,eG (clkSel b (P t) (al t)) (clkSel b (P (t+1)) (al (t+1))) (if bq b (m t)=6 then 1 else 0) (if bq b (m t)=7 then 1 else 0) (if bq b (m t)=8 then 1 else 0) (if b then aX t else bc t)) (b8:∀b t,bM b (m t)=true->1<=if b then aX t else bc t) (co:∀b t,clkSel b (P (t+1)) (al (t+1))=ClockState.zero->(∀(i:Fin S.1),u t i=0)/\(∀(d:Fin S.2.length),v t d=0)) (hUupd:∀t (i:Fin S.1),u (t+1) i=u t i+(if (m t).uIdx=some i.val then (m t).uDelta else 0)) (hVupd:∀t (d:Fin S.2.length),v (t+1) d=v t d+(∑ i:Fin S.1,(ae S.2[d] i.val).2*u t i)+(if (m t).wordStart then S.2[d].1 else match (m t).wordUp with|some i=>(ae S.2[d] i).1-(ae S.2[d] i).2|none=>0)) (ck:P t2=ClockState.zero) (cu:al t2=ClockState.zero) (aV:(m t2).src=0) (k:Bool) (t_w t0 a b c h:ℕ) (aR:t0<=a) (aO:a<b) (c5:b<c) (dl:c<t_w) (cv:t_w<t2) (cf:0<h) (dq:b=a+4*h) (dh:c=b+3*h) (bL:clkSel (!k) (P t0) (al t0)=ClockState.zero) (a5:∀t,t0<=t->t<t_w->bq (!k) (m t)=if t=a then 6 else if t=b then 7 else if t=c then 8 else 0) (dn:∀t,t0<=t->t<t_w->bM (!k) (m t)=false) (cq:(m t_w).src=aZ S.1 k 0) (a0:∀i,u t_w i=0) (bW:∀d,v t_w d=S.2[d].1):
 S.HasSol:=by
 let g:=S.1;let bz:=S.2.length;have dd:1<=g:=cn
 have cL:∀i (bv:i<=g),∃(q y o:ℕ->ℕ) (t_cur:ℕ),t_w<=t_cur/\t_cur<t2/\(∀j <  i,q j<=y j/\y j<o j/\o j<=t_cur/\(∀t,q j<=t->t<y j->m t={U (aZ g k j) (aZ g k j) with uIdx:=some j,uDelta:=1,wordUp:=some j})/\m (y j)=U (aZ g k j) (a6 g k j)/\(∀t,y j<t->t<o j->m t={U (a6 g k j) (a6 g k j) with uIdx:=some j,uDelta:=-1})/\(j+1< i->q (j+1)=o j+1)/\(j+1<g->m (o j)=U (a6 g k j) (aZ g k (j+1))))/\(i=0->t_cur=t_w)/\(0< i->q 0=t_w)/\(0< i->i<g->t_cur=o (i-1)+1)/\(∀t,t_w<=t->t<t_cur->bq (!k) (m t)=0/\bM (!k) (m t)=false)/\(i<g->(m t_cur).src=aZ g k i)/\(∀j:Fin g,i<=j.val->u t_cur j=0)/\(i=g->0<g/\t_cur=o (g-1)/\m t_cur=(if k then {U (a6 g k (g-1)) (aJ k) with relP:=true} else {U (a6 g k (g-1)) (aJ k) with relQ:=true})):=by
  intro i bv
  induction i with
  | zero=>
   exact⟨λ_=>t_w,λ_=>t_w,λ_=>t_w,t_w,le_rfl,cv,λ_ w=>by omega,λ_=>rfl,λh=>by omega,λh _=>by omega,
    λ_ aR aO=>by omega,λ_=>cq,λj _=>a0 j,λh=>by omega⟩
  | succ i ih=>
   rcases ih (by omega) with⟨q,y,o,t_cur,c3,cX,H,bw,av,bF,ax,b4,a9,_⟩
   have an:i<g:=by omega
   have cM:(m t_cur).src=aZ g k i:=b4 an;have bT:(m t2).src≠aZ g k i:=by rw[aV];cases k<;>(simp[aZ];try omega)
   rcases eB m hconn cX cM bT with⟨p_i,bD,de,cb,c2,cU⟩
   have aU:∀t,t_cur<=t->t<p_i->m t={U (aZ g k i) (aZ g k i) with uIdx:=some i,uDelta:=1,wordUp:=some i}:=by
    intro t h1' h2';have⟨Z,hd'⟩:=cb t h1' h2';rcases h4 (aP t) an Z with hu'|bf
    . exact hu'
    . rw[bf] at hd';cases k<;>simp[U,a6,aZ] at hd'<;>omega
   have aB:m p_i=U (aZ g k i) (a6 g k i):=by
    rcases h4 (aP p_i) an c2 with hu'|bf
    . exact absurd (by rw[hu'];rfl) cU
    . exact bf
   have aY:(m (p_i+1)).src=a6 g k i:=by rw[<-hconn p_i,aB];rfl
   have cT:p_i+1<t2:=by
    by_contra aS;have:p_i+1=t2:=(by omega);rw[this,aV] at aY;cases k<;>(simp[a6,aZ] at aY;try omega)
   have cP:(m t2).src≠a6 g k i:=by rw[aV];cases k<;>(simp[a6,aZ];try omega)
   rcases eB m hconn cT aY cP with⟨q_i,c4,cN,ci,bS,cV⟩
   have aW:∀t,p_i<t->t<q_i->m t={U (a6 g k i) (a6 g k i) with uIdx:=some i,uDelta:=-1}:=by
    intro t h1' h2';have⟨Z,hd'⟩:=ci t (by omega) h2';rcases h5 (aP t) an Z with hd''|be
    . exact hd''
    . rw[be] at hd';split_ifs at hd'<;>cases k<;>simp[U,aZ,a6,aJ] at hd'<;>omega
   have ba:m q_i=(if i+1<g then U (a6 g k i) (aZ g k (i+1)) else if k then {U (a6 g k i) (aJ k) with relP:=true} else {U (a6 g k i) (aJ k) with relQ:=true}):=by
    rcases h5 (aP q_i) an bS with hd''|be
    . exact absurd (by rw[hd''];rfl) cV
    . exact be
   have bB:∀t,t_cur<=t->t<q_i->bq (!k) (m t)=0/\bM (!k) (m t)=false:=by
    intro t h1' h2'
    by_cases V:t<p_i
    . rw[aU t h1' V];cases k<;>simp[U,bq,bM]
    . by_cases ad:t=p_i
      . rw[ad,aB];cases k<;>simp[U,bq,bM]
      . rw[aW t (by omega) h2'];cases k<;>simp[U,bq,bM]
   have cx:∀j:Fin g,i+1<=j.val->∀t,t_cur<=t->t<=q_i+1->u t j=0:=by
    intro j w t V ad
    induction t with
    | zero=>have:t_cur=0:=(by omega);rw[this] at a9;exact a9 j (by omega)
    | succ t iht=>
     by_cases aA:t_cur<=t
     . have aG:=iht aA (by omega)
       have M:=hUupd t j
       have aI:(m t).uIdx≠some j.val:=by
        by_cases cK:t<p_i
        . rw[aU t aA cK];simp;omega
        . by_cases cc:t=p_i
          . rw[cc,aB];simp[U]
          . by_cases bU:t<q_i
            . rw[aW t (by omega) bU];simp;omega
            . have:t=q_i:=(by omega);rw[this,ba];split_ifs<;>simp[U]
       have bQ:¬((m t).uIdx=some j.val):=aI;change u (t+1) j=u t j+(if (m t).uIdx=some j.val then (m t).uDelta else 0) at M;rw[af bQ,a8] at M;omega
     . have:t_cur=t+1:=(by omega);subst this;exact a9 j (by omega)
   let Q:=λj=>if j=i then t_cur else q j
   let L:=λj=>if j=i then p_i else y j
   let I:=λj=>if j=i then q_i else o j
   by_cases a2:i+1<g
   . have a1:m q_i=U (a6 g k i) (aZ g k (i+1)):=by simpa[a2] using ba
     have bh:(m (q_i+1)).src=aZ g k (i+1):=by rw[<-hconn q_i,a1];rfl
     have cG:q_i+1<t2:=by
      by_contra aS;have:q_i+1=t2:=(by omega);rw[this,aV] at bh;cases k<;>simp[aZ] at bh
     refine⟨Q,L,I,q_i+1,by omega,cG,?_,by omega,?_,?_,?_,?_,?_,λh=>by omega⟩
     . intro j w
       by_cases N:j=i
       . subst N
         refine⟨by simp[Q,L];exact bD,by simp[L,I];omega,
          by simp[I],by simpa[Q,L] using aU,
          by simpa[L] using aB,by simpa[L,I] using aW,
          λh=>by omega,
          λbC=>by simp[I];exact a1⟩
       . have bg:j< i:=by omega
         have E:=H j bg
         refine⟨by simp[Q,L,N];exact E.1,by simp[L,I,N];exact E.2.1,
          by simp[I,N];omega,by simpa[Q,L,N] using E.2.2.2.1,
          by simpa[L,N] using E.2.2.2.2.1,by simpa[L,I,N] using E.2.2.2.2.2.1,
          λb7=>by
           by_cases aD:j+1=i
           . simp[Q,I,N,aD]
             exact bF (by omega) an |>λh=>by simpa[show i-1=j by omega] using h
           . simpa[Q,I,N,aD] using E.2.2.2.2.2.2.1 (by omega),
          by simpa[I,N] using E.2.2.2.2.2.2.2⟩
     . intro _
       by_cases ag:i=0
       . simp[Q,ag,bw ag]
       . simp only[Q,af (Ne.symm ag)];exact av (by omega)
     . intro _ _;simp[I]
     . intro t h1' h2'
       by_cases V:t<t_cur
       . exact ax t h1' V
       . by_cases ad:t<q_i
         . exact bB t (by omega) ad
         . have:t=q_i:=(by omega);rw[this,a1];cases k<;>simp[U,bq,bM]
     . intro _;exact bh
     . intro j w;exact cx j w (q_i+1) (by omega) le_rfl
   .
    have bA:i=g-1:=by omega
    have cm:m q_i=if k then {U (a6 g k (g-1)) (aJ k) with relP:=true}
     else {U (a6 g k (g-1)) (aJ k) with relQ:=true}:=by
     rw[ba,af a2,bA]
    refine⟨Q,L,I,q_i,by omega,cN,?_,by omega,?_,λ_ h=>by omega,?_,λh=>by omega,?_,?_⟩
    . intro j w
      by_cases N:j=i
      . subst N
        refine⟨by simp[Q,L];exact bD,by simp[L,I];omega,
         by simp[I],by simpa[Q,L] using aU,
         by simpa[L] using aB,by simpa[L,I] using aW,
         λh=>by omega,
         λbC=>absurd bC a2⟩
      . have bg:j< i:=by omega
        have E:=H j bg
        refine⟨by simp[Q,L,N];exact E.1,by simp[L,I,N];exact E.2.1,
         by simp[I,N];omega,by simpa[Q,L,N] using E.2.2.2.1,
         by simpa[L,N] using E.2.2.2.2.1,by simpa[L,I,N] using E.2.2.2.2.2.1,
         λb7=>by
          by_cases aD:j+1=i
          . simp[Q,I,N,aD]
            exact bF (by omega) an |>λh=>by simpa[show i-1=j by omega] using h
          . simpa[Q,I,N,aD] using E.2.2.2.2.2.2.1 (by omega),
         by simpa[I,N] using E.2.2.2.2.2.2.2⟩
    . intro _
      by_cases ag:i=0
      . simp[Q,ag,bw ag]
      . simp only[Q,af (Ne.symm ag)];exact av (by omega)
    . intro t h1' h2'
      by_cases V:t<t_cur
      . exact ax t h1' V
      . exact bB t (by omega) h2'
    . intro j w;exact absurd w (by have:=j.isLt;omega)
    . intro _;refine⟨by omega,by simp[I,bA],cm⟩
 rcases cL g le_rfl with⟨q,y,o,t_rel,df,dc,H,_,av,_,ax,_,_,aK⟩
 rcases aK rfl with⟨ao,_,bm⟩
 have bP:bM (!k) (m t_rel)=true:=by rw[bm];cases k<;>simp[bM]
 have bi:bq (!k) (m t_rel)=0:=by rw[bm];cases k<;>simp[U,bq]
 have bx:=iK (T:=t2-t0) (a:=a-t0) (b:=b-t0) (c:=c-t0) (rel0:=t_rel-t0) (h:=h) (λd=>clkSel (!k) (P (t0+d)) (al (t0+d))) (λd=>if bq (!k) (m (t0+d))=6 then 1 else 0) (λd=>if bq (!k) (m (t0+d))=7 then 1 else 0) (λd=>if bq (!k) (m (t0+d))=8 then 1 else 0) (λd=>if !k then aX (t0+d) else bc (t0+d))
  cf (by omega) (by omega) (by omega) (by omega)
  (by simpa using bL)
  (by rw[show t0+(t2-t0)=t2 by omega];cases k<;>simp[clkSel,ck,cu])
  (λd _=>by simpa[show t0+(d+1)=t0+d+1 by omega] using cO (!k) (t0+d))
  (λ_=>by split_ifs<;>omega) (λ_=>by split_ifs<;>omega) (λ_=>by split_ifs<;>omega)
  (λd au=>by
   by_cases am:t0+d<t_w
   . rw[a5 (t0+d) (by omega) am]
     by_cases F:t0+d=a
     . rw[ay F,ay rfl,ay (show d=a-t0 by omega)]
     . rw[af F,af (show d≠a-t0 by omega)]
       by_cases D:t0+d=b
       . rw[ay D];decide
       . rw[af D];by_cases ab:t0+d=c<;>simp[ab]
   . by_cases aC:t0+d<t_rel
     . rw[(ax (t0+d) (by omega) aC).1];simp[show d≠a-t0 by omega]
     . have:t0+d=t_rel:=(by omega);rw[this,bi];simp[show d≠a-t0 by omega])
  (λd au=>by
   by_cases am:t0+d<t_w
   . rw[a5 (t0+d) (by omega) am]
     by_cases F:t0+d=a
     . rw[ay F,af (show d≠b-t0 by omega)];decide
     . rw[af F]
       by_cases D:t0+d=b
       . rw[ay D,ay rfl,ay (show d=b-t0 by omega)]
       . rw[af D,af (show d≠b-t0 by omega)]
         by_cases ab:t0+d=c<;>simp[ab]
   . by_cases aC:t0+d<t_rel
     . rw[(ax (t0+d) (by omega) aC).1];simp[show d≠b-t0 by omega]
     . have:t0+d=t_rel:=(by omega);rw[this,bi];simp[show d≠b-t0 by omega])
  (λd au=>by
   by_cases am:t0+d<t_w
   . rw[a5 (t0+d) (by omega) am]
     by_cases F:t0+d=a
     . rw[ay F,af (show d≠c-t0 by omega)];decide
     . rw[af F]
       by_cases D:t0+d=b
       . rw[ay D,af (show d≠c-t0 by omega)];decide
       . rw[af D]
         by_cases ab:t0+d=c
         . rw[ay ab,ay rfl,ay (show d=c-t0 by omega)]
         . rw[af ab,af (show d≠c-t0 by omega)];rfl
   . by_cases aC:t0+d<t_rel
     . rw[(ax (t0+d) (by omega) aC).1];simp[show d≠c-t0 by omega]
     . have:t0+d=t_rel:=(by omega);rw[this,bi];simp[show d≠c-t0 by omega])
  (by rw[show t0+(t_rel-t0)=t_rel by omega];exact b8 (!k) t_rel bP)
 have cl:clkSel (!k) (P (t_rel+1)) (al (t_rel+1))=ClockState.zero:=by
  have:=bx.2.2.2;rwa[show t0+((a-t0+28*h)+1)=t_rel+1 by have:=bx.1;omega] at this
 have⟨hu_rel,hv_rel⟩:=co (!k) t_rel cl;let n:ℕ->ℕ:=λi=>if i<g then y i-q i else 0
 have aL:∀j < g,t_w<=q j:=by
  intro j w;induction j with
  | zero=>rw[av ao]
  | succ j ih=>
   have bb:=H j (by omega);rw[bb.2.2.2.2.2.2.1 (by omega)];have:=ih (by omega);have:=bb.1;have:=bb.2.1;omega
 have aa:∀a b,a<=b->b<g->q a<=q b:=by
  intro a b aN aT;induction b with
  | zero=>have:a=0:=(by omega);subst this;rfl
  | succ b ihb=>
   by_cases F:a<=b
   . have:=ihb F (by omega);have D:=H b (by omega)
     have:=D.2.2.2.2.2.2.1 (by omega);have:=D.1;have:=D.2.1;omega
   . have:a=b+1:=(by omega);subst this;rfl
 have bk:∀t,t_w<=t->t<t_rel->∃j' < g,q j'<=t/\t<=o j':=by
  intro t V ad
  have cp:∀Y r,g-r<=Y->r<g->q r<=t->∃j' < g,q j'<=t/\t<=o j':=by
   intro Y;induction Y with
   | zero=>intro r a4 aj;omega
   | succ Y ihd=>
    intro r a4 aj cC
    by_cases bI:t<=o r
    . exact⟨r,aj,cC,bI⟩
    . have b2:r+1<g:=by
       by_contra aS;have b1:r=g-1:=by omega
       have cr:t_rel=o (g-1):=(aK rfl).2.1;rw[b1] at bI;omega
      exact ihd (r+1) (by omega) b2 (by rw[(H r aj).2.2.2.2.2.2.1 (by omega)];omega)
  exact cp g 0 (by omega) ao (by rw[av ao];exact V)
 have ar:∀j (w:j<g) t,t_w<=t->t<=t_rel->(t<=q j\/o j<=t)->u t ⟨j,w⟩=0:=by
  intro j w t V ad ca;rcases ca with hL|dp
  . induction t with
    | zero=>have:t_w=0:=(by omega);subst this;exact a0 ⟨j,w⟩
    | succ t iht=>
     by_cases bl:t_w<=t
     . have aG:=iht bl (by omega) (by omega)
       have M:=hUupd t ⟨j,w⟩
       have aI:(m t).uIdx≠some j:=by
        rcases bk t bl (by omega) with⟨j',aE,h1',h2'⟩
        have dj:j'<j:=by
         by_contra aS;have:=aa j j' (by omega) aE;omega
        have ai:=H j' aE
        by_cases F:t<y j'
        . rw[ai.2.2.2.1 t h1' F];simp;omega
        . by_cases D:t=y j'
          . rw[D,ai.2.2.2.2.1];simp[U]
          . by_cases ab:t<o j'
            . rw[ai.2.2.2.2.2.1 t (by omega) ab];simp;omega
            . have:t=o j':=(by omega);rw[this,ai.2.2.2.2.2.2.2 (by omega)];simp[U]
       change u (t+1) ⟨j,w⟩=u t ⟨j,w⟩+(if (m t).uIdx=some j then (m t).uDelta else 0) at M;rw[af aI,a8] at M;omega
     . have:t_w=t+1:=(by omega);subst this;exact a0 ⟨j,w⟩
  . have bs:∀Y,o j+Y<=t_rel->u (o j+Y) ⟨j,w⟩=u (o j) ⟨j,w⟩:=by
     intro Y a4;induction Y with
     | zero=>simp
     | succ Y ihd=>
      have aG:=ihd (by omega);let t:=o j+Y
      have aI:(m t).uIdx≠some j:=by
       by_cases dg:Y=0
       . have aA:t=o j:=by dsimp[t];omega
         by_cases cJ:j+1<g
         . rw[aA,(H j w).2.2.2.2.2.2.2 cJ];simp[U]
         . have cg:j=g-1:=by omega
           have cr:t_rel=o (g-1):=(aK rfl).2.1;have:=a4;rw[cg] at this;omega
       . rcases bk t (by have:=aL j w;have:=(H j w).1;have:=(H j w).2.1;omega) (by omega) with⟨j',aE,h1',h2'⟩
         have c9:j<j':=by
          by_contra cy
          by_cases az:j'=j
          . subst az;omega
          . have:=aa (j'+1) j (by omega) w
            have:=(H j' aE).2.2.2.2.2.2.1 (by omega);have:=(H j w).1;have:=(H j w).2.1;omega
         have ai:=H j' aE
         by_cases F:t<y j'
         . rw[ai.2.2.2.1 t h1' F];simp;omega
         . by_cases D:t=y j'
           . rw[D,ai.2.2.2.2.1];simp[U]
           . by_cases ab:t<o j'
             . rw[ai.2.2.2.2.2.1 t (by omega) ab];simp;omega
             . have aA:t=o j':=by omega
               have bR:j'+1<g:=by
                by_contra aS;have:=(aK rfl).2.1;have:j'=g-1:=(by omega);subst this;omega
               rw[aA,ai.2.2.2.2.2.2.2 bR];simp[U]
      have M:=hUupd t ⟨j,w⟩;rw[show o j+(Y+1)=t+1 by omega];change u (t+1) ⟨j,w⟩=u t ⟨j,w⟩+(if (m t).uIdx=some j then (m t).uDelta else 0) at M;rw[af aI,a8] at M;exact M.trans aG
    have aR:=bs (t_rel-o j) (by omega);rw[show o j+(t_rel-o j)=t_rel by omega] at aR;have aO:=bs (t-o j) (by omega);rw[show o j+(t-o j)=t by omega] at aO;rw[aO,<-aR,hu_rel ⟨j,w⟩]
 have br:∀j (w:j<g),∀d:Fin bz,v (o j) d=v (q j) d+(ae S.2[d] j).1*(n j:ℤ)+(ae S.2[d] j).2*(n j:ℤ)^2:=by
  intro j w d;have E:=H j w;have c1:t_w<=q j:=aL j w
  have cd:∀t,q j<=t->t<o j->∀i:Fin g,i.val≠j->u t i=0:=by
   intro t V ad i bn
   by_cases am:i.val<j
   . exact ar i.val i.isLt t (by omega) (by omega) (Or.inr (by
      have cE:∀r,r<j->o r<q j:=by
       intro r aj;induction r with
       | zero=>
        have:q 1=o 0+1:=E.2.2.2.2.2.2.1 |>λ_=>(H 0 (by omega)).2.2.2.2.2.2.1 (by omega)
        have aa:∀a b,a<=b->b<g->q a<=q b:=by
         intro a b aN aT;induction b with
         | zero=>have:a=0:=(by omega);subst this;rfl
         | succ b ihb=>
          by_cases F:a<=b
          . have:=ihb F (by omega)
            have D:=H b (by omega);have:=D.2.2.2.2.2.2.1 (by omega);have:=D.1;have:=D.2.1;omega
          . have:a=b+1:=(by omega);subst this;rfl
        have:=aa 1 j (by omega) w;omega
       | succ r _=>
        have di:q (r+2)=o (r+1)+1:=(H (r+1) (by omega)).2.2.2.2.2.2.1 (by omega);have:=aa (r+2) j (by omega) w;omega
      have:=cE i.val am;omega))
   . exact ar i.val i.isLt t (by omega) (by omega) (Or.inl (by
      have aa:∀a b,a<=b->b<g->q a<=q b:=by
       intro a b aN aT;induction b with
       | zero=>have:a=0:=(by omega);subst this;rfl
       | succ b ihb=>
        by_cases F:a<=b
        . have:=ihb F (by omega)
          have D:=H b (by omega);have:=D.2.2.2.2.2.2.1 (by omega);have:=D.1;have:=D.2.1;omega
        . have:a=b+1:=(by omega);subst this;rfl
      have:=aa (j+1) i.val (by omega) i.isLt;have:=(H j w).2.2.2.2.2.2.1 (by omega);omega))
  have bH:n j=y j-q j:=by simp[n,w]
  have bO:u (q j) ⟨j,w⟩=0:=ar j w (q j) c1 (by omega) (Or.inl le_rfl);have cH:u (o j) ⟨j,w⟩=0:=ar j w (o j) (by omega) (by omega) (Or.inr le_rfl)
  have a3:∀r,r<=y j-q j->u (q j+r) ⟨j,w⟩=r:=by
   intro r aj;induction r with
   | zero=>simpa using bO
   | succ r ihr=>
    have M:=hUupd (q j+r) ⟨j,w⟩;change u (q j+r+1) ⟨j,w⟩=u (q j+r) ⟨j,w⟩+(if (m (q j+r)).uIdx=some j then (m (q j+r)).uDelta else 0) at M;rw[E.2.2.2.1 (q j+r) (by omega) (by omega)] at M;rw[show q j+(r+1)=q j+r+1 by omega];simp at M;push_cast;omega
  have bN:u (y j+1) ⟨j,w⟩=n j:=by
   have M:=hUupd (y j) ⟨j,w⟩;change u (y j+1) ⟨j,w⟩=u (y j) ⟨j,w⟩+(if (m (y j)).uIdx=some j then (m (y j)).uDelta else 0) at M;rw[E.2.2.2.2.1] at M;simp[U] at M;have:=a3 (y j-q j) le_rfl;rw[show q j+(y j-q j)=y j by omega] at this;rw[bH];omega
  have bE:∀r,r<=o j-(y j+1)->u (y j+1+r) ⟨j,w⟩=(n j:ℤ)-r:=by
   intro r aj;induction r with
   | zero=>simpa using bN
   | succ r ihr=>
    have M:=hUupd (y j+1+r) ⟨j,w⟩;change u (y j+1+r+1) ⟨j,w⟩=u (y j+1+r) ⟨j,w⟩+(if (m (y j+1+r)).uIdx=some j then (m (y j+1+r)).uDelta else 0) at M;rw[E.2.2.2.2.2.1 (y j+1+r) (by omega) (by omega)] at M;rw[show y j+1+(r+1)=y j+1+r+1 by omega];simp at M;push_cast;omega
  have db:o j-(y j+1)=n j:=by
   have:=bE (o j-(y j+1)) le_rfl;rw[show y j+1+(o j-(y j+1))=o j by omega,cH] at this;omega
  have bj:∀t,q j<=t->t<o j->v (t+1) d=v t d+(ae S.2[d] j).2*u t ⟨j,w⟩+(if t<y j then (ae S.2[d] j).1-(ae S.2[d] j).2 else 0):=by
   intro t V ad;have R:=hVupd t d
   have cA:∑ i:Fin g,(ae S.2[d] i.val).2*u t i=(ae S.2[d] j).2*u t ⟨j,w⟩:=by
    rw[aQ ⟨j,w⟩]
    . intro i _ bn;have:=cd t V ad i (λcw=>bn (ft cw));simp[this]
    . intro h;exact absurd (dk _) h
   change v (t+1) d=v t d+(∑ i:Fin g,(ae S.2[d] i.val).2*u t i)+(if (m t).wordStart then S.2[d].1 else match (m t).wordUp with|some i=>(ae S.2[d] i).1-(ae S.2[d] i).2|none=>0) at R;rw[cA] at R
   by_cases F:t<y j
   . rw[E.2.2.2.1 t V F] at R;simp[F,U] at R ⊢;omega
   . by_cases D:t=y j
     . subst D;rw[E.2.2.2.2.1] at R;simp[F,U] at R ⊢;exact R
     . rw[E.2.2.2.2.2.1 t (by omega) ad] at R;simp[F,U] at R ⊢;omega
  have cW:∀r,r<=n j->v (q j+r) d=v (q j) d+∑ aH∈C r,((ae S.2[d] j).2*(aH:ℤ)+((ae S.2[d] j).1-(ae S.2[d] j).2)):=by
   intro r aj;induction r with
   | zero=>simp
   | succ r ihr=>
    have Z:=bj (q j+r) (by omega) (by omega);rw[ay (by omega),a3 r (by omega)] at Z;rw[show q j+(r+1)=q j+r+1 by omega,ap,Z,ihr (by omega)];ring
  have cB:v (y j+1) d=v (q j) d+(∑ aH∈C (n j),((ae S.2[d] j).2*(aH:ℤ)+((ae S.2[d] j).1-(ae S.2[d] j).2)))+(ae S.2[d] j).2*(n j:ℤ):=by
   have Z:=bj (y j) (by omega) (by omega);rw[af (by omega),a8] at Z;have bG:=a3 (y j-q j) le_rfl;rw[show q j+(y j-q j)=y j by omega,<-bH] at bG;have bK:=cW (n j) le_rfl;rw[show q j+n j=y j by omega] at bK;rw[Z,bK,bG]
  have bZ:∀r,r<=n j->v (y j+1+r) d=v (y j+1) d+∑ aH∈C r,(ae S.2[d] j).2*((n j-aH:ℕ):ℤ):=by
   intro r aj;induction r with
   | zero=>simp
   | succ r ihr=>
    have Z:=bj (y j+1+r) (by omega) (by omega);rw[af (by omega),a8,bE r (by omega)] at Z;rw[show y j+1+(r+1)=y j+1+r+1 by omega,ap,Z,ihr (by omega)];have:((n j-r:ℕ):ℤ)=(n j:ℤ)-r:=by omega
    rw[this];ring
  have bo:=bZ (n j) le_rfl;rw[show y j+1+n j=o j by omega,cB] at bo;rw[bo];have da:=im (n j) (ae S.2[d] j).1 (ae S.2[d] j).2;linarith
 have cs:∀i (b9:1<=i) (b3:i<=g) (d:Fin bz),v (o (i-1)) d=S.2[d].1+∑ j∈C i,((ae S.2[d] j).1*(n j:ℤ)+(ae S.2[d] j).2*(n j:ℤ)^2):=by
  intro i b9 b3 d;induction i with
  | zero=>omega
  | succ i ihi=>
   by_cases ag:i=0
   . subst ag;simp only[cQ,Finset.range_one,Finset.sum_singleton]
     have:=br 0 ao d;rw[av ao,bW d] at this;simpa[add_assoc] using this
   . have aG:=ihi (by omega) (by omega)
     have E:=H (i-1) (by omega);have cI:q i=o (i-1)+1:=by simpa[show i-1+1=i by omega] using E.2.2.2.2.2.2.1 (by omega)
     have b6:v (q i) d=v (o (i-1)) d:=by
      rw[cI];have R:=hVupd (o (i-1)) d;change v (o (i-1)+1) d=v (o (i-1)) d+(∑ r:Fin g,(ae S.2[d] r.val).2*u (o (i-1)) r)+(if (m (o (i-1))).wordStart then S.2[d].1 else match (m (o (i-1))).wordUp with|some r=>(ae S.2[d] r).1-(ae S.2[d] r).2|none=>0) at R;rw[E.2.2.2.2.2.2.2 (by omega)] at R
      have cZ:∑ r:Fin g,(ae S.2[d] r.val).2*u (o (i-1)) r=0:=by
       apply aF;intro r _
       have cR:u (o (i-1)) r=0:=by
        by_cases cy:r.val<=i-1
        . have aa:∀a b,a<=b->b<g->q a<=q b:=by
           intro a b aN aT;induction b with
           | zero=>have:a=0:=(by omega);subst this;rfl
           | succ b ihb=>
            by_cases F:a<=b
            . have:=ihb F (by omega);have D:=H b (by omega)
              have:=D.2.2.2.2.2.2.1 (by omega);have:=D.1;have:=D.2.1;omega
            . have:a=b+1:=(by omega);subst this;rfl
          have c0:o r.val<=o (i-1):=by
           by_cases az:r.val=i-1
           . rw[az]
           . have:=aa (r.val+1) (i-1) (by omega) (by omega)
             have:=(H r.val r.isLt).2.2.2.2.2.2.1 (by omega);have:=E.1;have:=E.2.1;omega
          exact ar r.val r.isLt (o (i-1)) (by have:=aL (i-1) (by omega);have:=E.1;have:=E.2.1;omega) (by have:=E.2.2.1;omega) (Or.inr c0)
        . have aa:∀a b,a<=b->b<g->q a<=q b:=by
           intro a b aN aT;induction b with
           | zero=>have:a=0:=(by omega);subst this;rfl
           | succ b ihb=>
            by_cases F:a<=b
            . have:=ihb F (by omega);have D:=H b (by omega)
              have:=D.2.2.2.2.2.2.1 (by omega);have:=D.1;have:=D.2.1;omega
            . have:a=b+1:=(by omega);subst this;rfl
          have:=aa i r.val (by omega) r.isLt;exact ar r.val r.isLt (o (i-1)) (by have:=aL (i-1) (by omega);have:=E.1;have:=E.2.1;omega) (by have:=E.2.2.1;omega) (Or.inl (by omega))
       simp[cR]
      rw[cZ] at R;simp[U] at R;omega
     have hcur:=br i (by omega) d;rw[cQ,ap,hcur,b6,aG];ring
 refine⟨n,λi bv=>by simp[n,show¬i<g by omega],?_⟩;intro eq az;rw[d2] at az;rcases az with⟨d,au,rfl⟩
 have bJ:=cs g ao le_rfl ⟨d,au⟩;rw[<-(aK rfl).2.1,hv_rel ⟨d,au⟩] at bJ;have bV:∑ i:Fin g,((ae S.2[d] i.val).1*(n i.val:ℤ)+(ae S.2[d] i.val).2*(n i.val:ℤ)^2)=∑ j∈C g,((ae S.2[d] j).1*(n j:ℤ)+(ae S.2[d] j).2*(n j:ℤ)^2):=cS (λj=>(ae S.2[d] j).1*(n j:ℤ)+(ae S.2[d] j).2*(n j:ℤ)^2) g;rw[e8 g n S.2[d] (cj _ (a7 au))];change S.2[d].1+∑ i:Fin g,((ae S.2[d] i.val).1*(n i.val:ℤ)+(ae S.2[d] i.val).2*(n i.val:ℤ)^2)=0;rw[bV];exact bJ.symm
set_option maxHeartbeats 600000 in
lemma ju (S:X) (bn:1<=S.1) (ba:∀e∈S.2,e.2.length<=S.1) (m:ℕ->ed) (P R:ℕ->fn) (ag aj:ℕ->ℕ) (z:ℕ->ℤ) (u:ℕ->Fin S.1->ℤ) (v:ℕ->Fin S.2.length->ℤ) (s t2:ℕ) (L:∀t,m t∈J S.1) (hconn:∀t,(m t).dst=(m (t+1)).src) (aQ:∀b t,eG (clkSel b (P t) (R t)) (clkSel b (P (t+1)) (R (t+1))) (if bq b (m t)=6 then 1 else 0) (if bq b (m t)=7 then 1 else 0) (if bq b (m t)=8 then 1 else 0) (if b then aj t else ag t)) (a1:∀b t,bM b (m t)=true->1<=if b then aj t else ag t) (aS:∀b t,clkSel b (P (t+1)) (R (t+1))=ClockState.zero->z t=0/\(∀(i:Fin S.1),u t i=0)/\(∀(g:Fin S.2.length),v t g=0)) (hZupd:∀t,z (t+1)=z t+(m t).dz) (hUupd:∀t (i:Fin S.1),u (t+1) i=u t i+(if (m t).uIdx=some i.val then (m t).uDelta else 0)) (hVupd:∀t (g:Fin S.2.length),v (t+1) g=v t g+(∑ i:Fin S.1,(ae S.2[g] i.val).2*u t i)+(if (m t).wordStart then S.2[g].1 else match (m t).wordUp with|some i=>(ae S.2[g] i).1-(ae S.2[g] i).2|none=>0)) (aU:P t2=ClockState.zero) (aV:R t2=ClockState.zero) (I:(m t2).src=0) (ax:ℕ) (d:Bool) (t_cur:ℕ) (bS:t2-t_cur<=ax) (aW:OpenInv S.1 S.2.length m P R z u v s t2 d t_cur):
 S.HasSol:=by
 let N:=S.1;let bP:=S.2.length
 induction ax generalizing d t_cur with
 | zero=>have:=aW.ht_lt;omega
 | succ ax ih=>
  rcases aW with⟨hs_le,ht_lt,bF,hz0,hu0,hv0,⟨t0,a,b,c,h,ht0s,ht0a,hab,hbc,Z,hh,hb,hc,hclk0,hdep0,hrel0⟩,⟨t0',ht0's,ht0't,hclk0',hdep0'⟩⟩
  rcases eB m hconn ht_lt bF (by rw[I];cases d<;>simp[ab]) with⟨q,a5,bJ,bi,bD,bz⟩
  have aC:m q=if d then {U (ab d 0) (ab d 1) with depP:=6,dz:=3}
   else {U (ab d 0) (ab d 1) with depQ:=6,dz:=3}:=by
   rcases eh (L q) (by omega) bD with⟨_,y|C⟩|⟨w,_⟩|⟨w,_⟩|⟨w,_⟩
   . exact absurd (by rw[y];rfl) bz
   . exact C
   . omega
   . omega
   . omega
  have aB:(m (q+1)).src=ab d 1:=by rw[<-hconn q,aC];cases d<;>rfl
  have a9:q+1<t2:=by by_contra ap;have:q+1=t2:=(by omega);rw[this,I] at aB;simp[ab] at aB
  rcases eB m hconn a9 aB (by rw[I];simp[ab]) with⟨k,bR,bI,bm,hb_src',a6⟩
  have aO:m k=if d then {U (ab d 1) (ab d 2) with depP:=7,dz:=-4}
   else {U (ab d 1) (ab d 2) with depQ:=7,dz:=-4}:=by
   rcases eh (L k) (by omega) hb_src' with⟨w,_⟩|⟨_,y|C⟩|⟨w,_⟩|⟨w,_⟩
   . omega
   . exact absurd (by rw[y];rfl) a6
   . exact C
   . omega
   . omega
  have aG:(m (k+1)).src=ab d 2:=by rw[<-hconn k,aO];cases d<;>rfl
  have bj:k+1<t2:=by by_contra ap;have:k+1=t2:=(by omega);rw[this,I] at aG;simp[ab] at aG
  rcases eB m hconn bj aG (by rw[I];simp[ab]) with⟨o,bL,bK,bw,hc_src',bE⟩
  have aI:m o=if d then {U (ab d 2) (ab d 3) with depP:=8,dz:=0}
   else {U (ab d 2) (ab d 3) with depQ:=8,dz:=0}:=by
   rcases eh (L o) (by omega) hc_src' with⟨w,_⟩|⟨w,_⟩|⟨_,y|C⟩|⟨w,_⟩
   . omega
   . omega
   . exact absurd (by rw[y];rfl) bE
   . exact C
   . omega
  have aJ:(m (o+1)).src=ab d 3:=by rw[<-hconn o,aI];cases d<;>rfl
  have bc:o+1<t2:=by by_contra ap;have:o+1=t2:=(by omega);rw[this,I] at aJ;simp[ab] at aJ
  rcases eB m hconn bc aJ (by rw[I];simp[ab]) with⟨t_ex,bQ,bO,a3,be,bH⟩
  have a4:m t_ex=(if d then {U (ab d 3) (ab (!d) 0) with relQ:=true} else {U (ab d 3) (ab (!d) 0) with relP:=true})\/m t_ex={U (ab d 3) (aZ N (!d) 0) with wordStart:=true}:=by
   rcases eh (L t_ex) (by omega) be with⟨w,_⟩|⟨w,_⟩|⟨w,_⟩|⟨_,y|C|ai⟩
   . omega
   . omega
   . omega
   . exact absurd (by rw[y];rfl) bH
   . left;exact C
   . right;exact ai
  have aX:∀t,t_cur<=t->t<q->m t=U (ab d 0) (ab d 0):=λt H E=>by
   have⟨hs',hd'⟩:=bi t H E;rcases eh (L t) (by omega) hs' with⟨_,y|C⟩|⟨w,_⟩|⟨w,_⟩|⟨w,_⟩
   . exact y
   . rw[C] at hd';cases d<;>simp[U,ab] at hd'
   . omega
   . omega
   . omega
  have aR:∀t,q<t->t<k->m t={U (ab d 1) (ab d 1) with dz:=3}:=λt H E=>by
   have⟨hs',hd'⟩:=bm t (by omega) E;rcases eh (L t) (by omega) hs' with⟨w,_⟩|⟨_,y|C⟩|⟨w,_⟩|⟨w,_⟩
   . omega
   . exact y
   . rw[C] at hd';cases d<;>simp[U,ab] at hd'
   . omega
   . omega
  have a0:∀t,k<t->t<o->m t={U (ab d 2) (ab d 2) with dz:=-4}:=λt H E=>by
   have⟨hs',hd'⟩:=bw t (by omega) E;rcases eh (L t) (by omega) hs' with⟨w,_⟩|⟨w,_⟩|⟨_,y|C⟩|⟨w,_⟩
   . omega
   . omega
   . exact y
   . rw[C] at hd';cases d<;>simp[U,ab] at hd'
   . omega
  have aT:∀t,o<t->t<t_ex->m t=U (ab d 3) (ab d 3):=λt H E=>by
   have⟨hs',hd'⟩:=a3 t (by omega) E;rcases eh (L t) (by omega) hs' with⟨w,_⟩|⟨w,_⟩|⟨w,_⟩|⟨_,y|C|ai⟩
   . omega
   . omega
   . omega
   . exact y
   . rw[C] at hd';cases d<;>simp[U,ab] at hd'
   . rw[ai] at hd';cases d<;>simp[U,ab,aZ] at hd'<;>omega
  have Q:∀t,t_cur<=t->t<t_ex->bq d (m t)=0/\bM d (m t)=false/\(m t).uIdx=none/\(m t).wordStart=false/\(m t).wordUp=none/\bq (!d) (m t)=(if t=q then 6 else if t=k then 7 else if t=o then 8 else 0)/\bM (!d) (m t)=false:=by
   intro t H E
   by_cases av:t<q
   . rw[aX t H av];cases d<;>simp[U,bq,bM,show t≠q by omega,show t≠k by omega,show t≠o by omega]
   . by_cases aD:t=q
     . rw[aD,aC];cases d<;>simp[U,bq,bM,show q≠k by omega,show q≠o by omega]
     . by_cases ao:t<k
       . rw[aR t (by omega) ao];cases d<;>simp[U,bq,bM,show t≠q by omega,show t≠k by omega,show t≠o by omega]
       . by_cases aL:t=k
         . rw[aL,aO];cases d<;>simp[U,bq,bM,show k≠q by omega,show k≠o by omega]
         . by_cases al:t<o
           . rw[a0 t (by omega) al];cases d<;>simp[U,bq,bM,show t≠q by omega,show t≠k by omega,show t≠o by omega]
           . by_cases aE:t=o
             . rw[aE,aI];cases d<;>simp[U,bq,bM,show o≠q by omega,show o≠k by omega]
             . rw[aT t (by omega) E];cases d<;>simp[U,bq,bM,show t≠q by omega,show t≠k by omega,show t≠o by omega]
  have aN:∀t,t_cur<=t->t<=t_ex->(∀i,u t i=0)/\(∀g,v t g=0):=by
   intro t H E;induction t with
   | zero=>have:t_cur=0:=(by omega);subst this;exact⟨hu0,hv0⟩
   | succ t iht=>
    by_cases Z:t_cur<=t
    . have⟨hu',hv'⟩:=iht Z (by omega)
      have Y:=Q t Z (by omega);refine⟨λi=>?_,λg=>?_⟩
      . have:=hUupd t i
        change u (t+1) i=u t i+(if (m t).uIdx=some i.val then (m t).uDelta else 0) at this;rw[Y.2.2.1] at this;simp at this;rw[this,hu' i]
      . have:=hVupd t g
        change v (t+1) g=v t g+(∑ i:Fin N,(ae S.2[g] i.val).2*u t i)+(if (m t).wordStart then S.2[g].1 else match (m t).wordUp with|some i=>(ae S.2[g] i).1-(ae S.2[g] i).2|none=>0) at this;have aa:∑ i:Fin N,(ae S.2[g] i.val).2*u t i=0:=aF λi _=>by have:=hu' i;simp[this]
        rw[aa,Y.2.2.2.1,Y.2.2.2.2.1] at this;simp at this;rw[this,hv' g]
    . have:t_cur=t+1:=(by omega);subst this;exact⟨hu0,hv0⟩
  have bx:z t_ex=3*((k:ℤ)-(q:ℤ))-4*((o:ℤ)-(k:ℤ)):=by
   have am:∀t,t_cur<=t->t<t_ex->z (t+1)=z t+(if q<=t/\t<k then 3 else if k<=t/\t<o then -4 else 0):=by
    intro t H E;have aK:=hZupd t
    have aA:(m t).dz=if q<=t/\t<k then 3 else if k<=t/\t<o then -4 else 0:=by
     by_cases av:t<q
     . rw[aX t H av];simp[U,show¬(q<=t) by omega,show¬(k<=t) by omega]
     . by_cases aD:t=q
       . rw[aD,aC];cases d<;>simp[U,show q<k by omega]
       . by_cases ao:t<k
         . rw[aR t (by omega) ao];simp[U,show q<=t by omega,ao]
         . by_cases aL:t=k
           . rw[aL,aO];cases d<;>simp[U,show k<o by omega]
           . by_cases al:t<o
             . rw[a0 t (by omega) al];simp[U,show¬(t<k) by omega,show k<=t by omega,al]
             . by_cases aE:t=o
               . rw[aE,aI];cases d<;>simp[U,show¬(o<k) by omega]
               . rw[aT t (by omega) E];simp[U,show¬(t<k) by omega,show¬(t<o) by omega]
    change z (t+1)=z t+(m t).dz at aK;rw[aA] at aK;exact aK
   have bB:∀t,t_cur<=t->t<=q->z t=0:=by
    intro t H E;induction t with
    | zero=>have:t_cur=0:=(by omega);subst this;exact hz0
    | succ t iht=>
     by_cases Z:t_cur<=t
     . rw[am t Z (by omega),iht Z (by omega)];simp[show¬(q<=t) by omega,show¬(k<=t) by omega]
     . have:t_cur=t+1:=(by omega);subst this;exact hz0
   have a7:∀r,r<=k-q->z (q+r)=3*(r:ℤ):=by
    intro r aP;induction r with
    | zero=>simpa using bB q a5 le_rfl
    | succ r ihr=>
     rw[show q+(r+1)=q+r+1 by omega,am (q+r) (by omega) (by omega),ihr (by omega)];simp[show q<=q+r by omega,show q+r<k by omega];ring
   have bs:∀r,r<=o-k->z (k+r)=3*((k:ℤ)-(q:ℤ))-4*(r:ℤ):=by
    intro r aP;induction r with
    | zero=>have:=a7 (k-q) le_rfl;rw[show q+(k-q)=k by omega] at this;simp[this];omega
    | succ r ihr=>
     rw[show k+(r+1)=k+r+1 by omega,am (k+r) (by omega) (by omega),ihr (by omega)];simp[show¬(k+r<k) by omega,show k<=k+r by omega,show k+r<o by omega];ring
   have bA:∀r,r<=t_ex-o->z (o+r)=3*((k:ℤ)-(q:ℤ))-4*((o:ℤ)-(k:ℤ)):=by
    intro r aP;induction r with
    | zero=>have:=bs (o-k) le_rfl;rw[show k+(o-k)=o by omega] at this;simp[this];omega
    | succ r ihr=>
     rw[show o+(r+1)=o+r+1 by omega,am (o+r) (by omega) (by omega),ihr (by omega)];simp[show¬(o+r<k) by omega,show¬(o+r<o) by omega]
   have:=bA (t_ex-o) le_rfl;rwa[show o+(t_ex-o)=t_ex by omega] at this
  rcases a4 with M|ad
  .
   have bG:bM d (m t_ex)=true:=by rw[M];cases d<;>rfl
   have au:bq d (m t_ex)=0:=by rw[M];cases d<;>rfl
   have Y:=iK (T:=t2-t0) (a:=a-t0) (b:=b-t0) (c:=c-t0) (rel0:=t_ex-t0) (h:=h) (λg=>clkSel d (P (t0+g)) (R (t0+g))) (λg=>if bq d (m (t0+g))=6 then 1 else 0) (λg=>if bq d (m (t0+g))=7 then 1 else 0) (λg=>if bq d (m (t0+g))=8 then 1 else 0) (λg=>if d then aj (t0+g) else ag (t0+g))
    hh (by omega) (by omega) (by omega) (by omega)
    (by simpa using hclk0)
    (by rw[show t0+(t2-t0)=t2 by omega];cases d<;>simp[clkSel,aU,aV])
    (λg _=>by simpa[show t0+(g+1)=t0+g+1 by omega] using aQ d (t0+g))
    (λ_=>by split_ifs<;>omega) (λ_=>by split_ifs<;>omega) (λ_=>by split_ifs<;>omega)
    (λg aY=>by
     by_cases F:t0+g<t_cur
     . rw[hdep0 (t0+g) (by omega) F];split_ifs<;>omega
     . by_cases D:t0+g<t_ex
       . rw[(Q (t0+g) (by omega) D).1];split_ifs<;>omega
       . have:t0+g=t_ex:=(by omega);rw[this,au];split_ifs<;>omega)
    (λg aY=>by
     by_cases F:t0+g<t_cur
     . rw[hdep0 (t0+g) (by omega) F];split_ifs<;>omega
     . by_cases D:t0+g<t_ex
       . rw[(Q (t0+g) (by omega) D).1];split_ifs<;>omega
       . have:t0+g=t_ex:=(by omega);rw[this,au];split_ifs<;>omega)
    (λg aY=>by
     by_cases F:t0+g<t_cur
     . rw[hdep0 (t0+g) (by omega) F];split_ifs<;>omega
     . by_cases D:t0+g<t_ex
       . rw[(Q (t0+g) (by omega) D).1];split_ifs<;>omega
       . have:t0+g=t_ex:=(by omega);rw[this,au];split_ifs<;>omega)
    (by rw[show t0+(t_ex-t0)=t_ex by omega];exact a1 d t_ex bG)
   have a2:clkSel d (P (t_ex+1)) (R (t_ex+1))=ClockState.zero:=by
    have:=Y.2.2.2;rwa[show t0+((a-t0+28*h)+1)=t_ex+1 by have:=Y.1;omega] at this
   have⟨hz_ex,hu_ex,hv_ex⟩:=aS d t_ex a2
   have bN:3*((k:ℤ)-(q:ℤ))=4*((o:ℤ)-(k:ℤ)):=by
    have:=bx.symm.trans hz_ex;omega
   let an:=(k-q)-(o-k);have bb:0<an:=by omega
   have bg:k=q+4*an:=by omega
   have bC:o=k+3*an:=by omega
   have aH:(m (t_ex+1)).src=ab (!d) 0:=by rw[<-hconn t_ex,M];cases d<;>rfl
   have bo:t_ex+1<t2:=by by_contra ap;have:t_ex+1=t2:=(by omega);rw[this,I] at aH;cases d<;>simp[ab] at aH
   apply ih (!d) (t_ex+1) (by omega);refine⟨by omega,bo,aH,?_,?_,?_,?_,?_⟩
   . have:=hZupd t_ex;change z (t_ex+1)=z t_ex+(m t_ex).dz at this
     have aA:(m t_ex).dz=0:=by rw[M];cases d<;>simp[U]
     rw[aA,a8] at this;rw[this,hz_ex]
   . intro i;have:=hUupd t_ex i
     change u (t_ex+1) i=u t_ex i+(if (m t_ex).uIdx=some i.val then (m t_ex).uDelta else 0) at this;have bh:(m t_ex).uIdx=none:=by rw[M];cases d<;>simp[U]
     rw[bh] at this;simp at this;rw[this,hu_ex i]
   . intro g;have:=hVupd t_ex g
     change v (t_ex+1) g=v t_ex g+(∑ i:Fin N,(ae S.2[g] i.val).2*u t_ex i)+(if (m t_ex).wordStart then S.2[g].1 else match (m t_ex).wordUp with|some i=>(ae S.2[g] i).1-(ae S.2[g] i).2|none=>0) at this;have bf:(m t_ex).wordStart=false:=by rw[M];cases d<;>simp[U]
     have bk:(m t_ex).wordUp=none:=by rw[M];cases d<;>simp[U]
     have aa:∑ i:Fin N,(ae S.2[g] i.val).2*u t_ex i=0:=aF λi _=>by have:=hu_ex i;simp[this]
     rw[aa,bf,bk] at this;simp at this;rw[this,hv_ex g]
   . refine⟨t0',q,k,o,an,ht0's,by omega,by omega,by omega,by omega,bb,bg,bC,?_,?_,?_⟩
     . simpa using hclk0'
     . intro t V ar
       by_cases F:t<t_cur
       . have:=(hdep0' t V F).1;simpa[show t≠q by omega,show t≠k by omega,show t≠o by omega] using this
       . by_cases D:t<t_ex
         . simpa using (Q t (by omega) D).2.2.2.2.2.1
         . have:t=t_ex:=(by omega);rw[this,M];cases d<;>simp[U,bq,show t_ex≠q by omega,show t_ex≠k by omega,show t_ex≠o by omega]
     . intro t V ar
       by_cases F:t<t_cur
       . simpa using (hdep0' t V F).2
       . by_cases D:t<t_ex
         . simpa using (Q t (by omega) D).2.2.2.2.2.2
         . have:t=t_ex:=(by omega);rw[this,M];cases d<;>simp[U,bM]
   . exact⟨t_ex+1,by omega,le_rfl,by simpa using a2,λt C ai=>by omega⟩
  .
   have az:(m (t_ex+1)).src=aZ N (!d) 0:=by rw[<-hconn t_ex,ad];rfl
   have bv:t_ex+1<t2:=by by_contra ap;have:t_ex+1=t2:=(by omega);rw[this,I] at az;cases d<;>(simp[aZ] at az;try omega)
   have bl:∀i,u (t_ex+1) i=0:=λi=>by
    have:=hUupd t_ex i;change u (t_ex+1) i=u t_ex i+(if (m t_ex).uIdx=some i.val then (m t_ex).uDelta else 0) at this;rw[ad] at this;simp[U] at this;rw[this,(aN t_ex (by omega) le_rfl).1 i]
   have br:∀g,v (t_ex+1) g=S.2[g].1:=λg=>by
    have:=hVupd t_ex g;change v (t_ex+1) g=v t_ex g+(∑ i:Fin N,(ae S.2[g.val] i.val).2*u t_ex i)+(if (m t_ex).wordStart then S.2[g.val].1 else match (m t_ex).wordUp with|some i=>(ae S.2[g.val] i).1-(ae S.2[g.val] i).2|none=>0) at this;rw[ad] at this;simp[U] at this;have aa:∑ i:Fin N,(ae S.2[g.val] i.val).2*u t_ex i=0:=aF λi _=>by have:=(aN t_ex (by omega) le_rfl).1 i;simp[this]
    rw[aa,(aN t_ex (by omega) le_rfl).2 g] at this;simpa using this
   exact jg S bn ba m P R ag aj u v t2 L hconn aQ a1 (λb t y=>(aS b t y).2) hUupd hVupd aU aV I (!d) (t_ex+1) t0 a b c h ht0a hab hbc (by omega) bv hh hb hc (by simpa using hclk0) (λt V ar=>by
     by_cases F:t<t_cur
     . simpa using hdep0 t V F
     . by_cases D:t<t_ex
       . have:=(Q t (by omega) D).1
         simpa[show t≠a by omega,show t≠b by omega,show t≠c by omega] using this
       . have:t=t_ex:=(by omega);rw[this,ad]
         cases d<;>simp[U,bq,show t_ex≠a by omega,show t_ex≠b by omega,show t_ex≠c by omega])
    (λt V ar=>by
     by_cases F:t<t_cur
     . simpa using hrel0 t V F
     . by_cases D:t<t_ex
       . simpa using (Q t (by omega) D).2.1
       . have:t=t_ex:=(by omega);rw[this,ad];cases d<;>rfl)
    az bl br
lemma kp (S:X) (bm:1<=S.1) (bN:∀e∈S.2,e.2.length<=S.1) (bA:OMA.S_linear_constraint_loops_integer_termination.NonTerminating (N S).1 (N S).2):
 S.HasSol:=by
 classical
 set g:=S.1;set k:=S.2.length;set R:=J g;set a4:=R.length;rcases bA with⟨x,bD⟩
 let o:∀t,DecStep S (x t) (x (t+1)):=λt=>Classical.choice (jU S bm (x t) (x (t+1)) (bD t));let w:ℕ->Fin a4:=λt=>(o t).e;let m:ℕ->ed:=λt=>R[w t];have aJ:∀t,m t∈J g:=λt=>a7 (w t).isLt
 have cb:∀t,(o t).e'=w (t+1):=by
  intro t;have y:=(o t).hoh' (w (t+1));have D:=(o (t+1)).hoh (w (t+1));rw[ay rfl] at D;rw[D] at y;by_contra aP;simp[Ne.symm aP] at y
 have hconn:∀t,(m t).dst=(m (t+1)).src:=λt=>by
  have:=(o t).hconn;rw[cb] at this;exact this
 have ck:(N S).1=g+k+11+a4:=rfl
 let P:ℕ->fn:=λt=>
  ⟨(x t ⟨aD g k,by dsimp[aD];omega⟩).toNat,(x t ⟨bb g k,by dsimp[bb];omega⟩).toNat,(x t ⟨be g k,by dsimp[be];omega⟩).toNat⟩
 let q:ℕ->fn:=λt=>
  ⟨(x t ⟨q6Var g k,by dsimp[q6Var];omega⟩).toNat,(x t ⟨bi g k,by dsimp[bi];omega⟩).toNat,(x t ⟨bo g k,by dsimp[bo];omega⟩).toNat⟩
 let H:ℕ->ℕ:=λt=>(x t ⟨rPVar g k,by dsimp[rPVar];omega⟩).toNat;let F:ℕ->ℕ:=λt=>(x t ⟨aH g k,by dsimp[aH];omega⟩).toNat;let z:ℕ->ℤ:=λt=>x t ⟨db g k,by dsimp[db];omega⟩;let u:ℕ->Fin g->ℤ:=λt i=>x t ⟨cl i.val,by dsimp[cl];omega⟩;let v:ℕ->Fin k->ℤ:=λt d=>x t ⟨dQ g d.val,by dsimp[dQ];omega⟩;let E:ℕ->ℤ:=λt=>x t ⟨bG g k,by dsimp[bG];omega⟩;let au:ℤ:=x 0 ⟨bw g k,by dsimp[bw];omega⟩
 have bU:∀t,x t ⟨bw g k,by dsimp[bw];omega⟩=au:=by
  intro t;induction t with|zero=>rfl|succ t ih=>exact((o t).hL).trans ih
 have hZB:∀t,0<=E t/\E t<=au:=λt=>by
  have:=(o t).hZB;rw[bU t] at this;exact⟨this.1,this.2.1⟩
 have aa:∀t,0<=x t ⟨aD g k,by dsimp[aD];omega⟩/\0<=x t ⟨bb g k,by dsimp[bb];omega⟩/\0<=x t ⟨be g k,by dsimp[be];omega⟩/\0<=x t ⟨q6Var g k,by dsimp[q6Var];omega⟩/\0<=x t ⟨bi g k,by dsimp[bi];omega⟩/\0<=x t ⟨bo g k,by dsimp[bo];omega⟩/\0<=x t ⟨rPVar g k,by dsimp[rPVar];omega⟩/\0<=x t ⟨aH g k,by dsimp[aH];omega⟩:=λt=>
  ⟨((o t).hclk (aD S.1 S.2.length) (by simp) (by dsimp[aD];omega)).1,((o t).hclk (bb S.1 S.2.length) (by simp) (by dsimp[bb];omega)).1,((o t).hclk (be S.1 S.2.length) (by simp) (by dsimp[be];omega)).1,((o t).hclk (q6Var S.1 S.2.length) (by simp) (by dsimp[q6Var];omega)).1,((o t).hclk (bi S.1 S.2.length) (by simp) (by dsimp[bi];omega)).1,((o t).hclk (bo S.1 S.2.length) (by simp) (by dsimp[bo];omega)).1,((o t).hclk (rPVar S.1 S.2.length) (by simp) (by dsimp[rPVar];omega)).1,((o t).hclk (aH S.1 S.2.length) (by simp) (by dsimp[aH];omega)).1⟩
 have aY:∀t,eG (P t) (P (t+1)) (if (m t).depP=6 then 1 else 0) (if (m t).depP=7 then 1 else 0) (if (m t).depP=8 then 1 else 0) (H t):=by
  intro t;have y:=(o t).hP6;have D:=(o t).hP7;have al:=(o t).hP8;rw[show (J S.1)[(o t).e]=m t from rfl] at y D al;have aX:=aa t;have bk:=aa (t+1);have aS:x (t+1) ⟨aD g k,by dsimp[aD];omega⟩+x t ⟨rPVar g k,by dsimp[rPVar];omega⟩=64*x t ⟨aD g k,by dsimp[aD];omega⟩+if (m t).depP=6 then 1 else 0:=y
  have aV:x (t+1) ⟨bb g k,by dsimp[bb];omega⟩+x t ⟨rPVar g k,by dsimp[rPVar];omega⟩=128*x t ⟨bb g k,by dsimp[bb];omega⟩+if (m t).depP=7 then 1 else 0:=D
  have aG:x (t+1) ⟨be g k,by dsimp[be];omega⟩+x t ⟨rPVar g k,by dsimp[rPVar];omega⟩=256*x t ⟨be g k,by dsimp[be];omega⟩+if (m t).depP=8 then 1 else 0:=al
  exact⟨by change (P (t+1)).c6+H t=64*(P t).c6+_;dsimp[P,H];split_ifs at aS ⊢<;>omega,
   by change (P (t+1)).c7+H t=128*(P t).c7+_;dsimp[P,H];split_ifs at aV ⊢<;>omega,
   by change (P (t+1)).c8+H t=256*(P t).c8+_;dsimp[P,H];split_ifs at aG ⊢<;>omega⟩
 have a0:∀t,eG (q t) (q (t+1)) (if (m t).depQ=6 then 1 else 0) (if (m t).depQ=7 then 1 else 0) (if (m t).depQ=8 then 1 else 0) (F t):=by
  intro t;have y:=(o t).hQ6;have D:=(o t).hQ7;have al:=(o t).hQ8;rw[show (J S.1)[(o t).e]=m t from rfl] at y D al;have aX:=aa t;have bk:=aa (t+1);have aS:x (t+1) ⟨q6Var g k,by dsimp[q6Var];omega⟩+x t ⟨aH g k,by dsimp[aH];omega⟩=64*x t ⟨q6Var g k,by dsimp[q6Var];omega⟩+if (m t).depQ=6 then 1 else 0:=y
  have aV:x (t+1) ⟨bi g k,by dsimp[bi];omega⟩+x t ⟨aH g k,by dsimp[aH];omega⟩=128*x t ⟨bi g k,by dsimp[bi];omega⟩+if (m t).depQ=7 then 1 else 0:=D
  have aG:x (t+1) ⟨bo g k,by dsimp[bo];omega⟩+x t ⟨aH g k,by dsimp[aH];omega⟩=256*x t ⟨bo g k,by dsimp[bo];omega⟩+if (m t).depQ=8 then 1 else 0:=al
  exact⟨by change (q (t+1)).c6+F t=64*(q t).c6+_;dsimp[q,F];split_ifs at aS ⊢<;>omega,
   by change (q (t+1)).c7+F t=128*(q t).c7+_;dsimp[q,F];split_ifs at aV ⊢<;>omega,
   by change (q (t+1)).c8+F t=256*(q t).c8+_;dsimp[q,F];split_ifs at aG ⊢<;>omega⟩
 have bx:∀b t,eG (clkSel b (P t) (q t)) (clkSel b (P (t+1)) (q (t+1))) (if bq b (m t)=6 then 1 else 0) (if bq b (m t)=7 then 1 else 0) (if bq b (m t)=8 then 1 else 0) (if b then F t else H t):=by
  intro b t;cases b<;>simp[clkSel,bq,aY t,a0 t]
 have bR:∀b t,bM b (m t)=true->1<=if b then F t else H t:=by
  intro b t bf;cases b
  . have:=(o t).hrelP bf;change 1<=(x t ⟨rPVar S.1 S.2.length,by dsimp[rPVar];omega⟩).toNat;omega
  . have:=(o t).hrelQ bf;change 1<=(x t ⟨aH S.1 S.2.length,by dsimp[aH];omega⟩).toNat;omega
 have a1:∀b t,clkSel b (P (t+1)) (q (t+1))=ClockState.zero->z t=0/\(∀i,u t i=0)/\(∀d,v t d=0):=by
  intro b t L
  have V:∀aN:Fin (g+k+1),x t ⟨aN.val,by dsimp[N];omega⟩=0:=by
   intro aN;have bl:=(o t).hGuard aN;have bk:=aa (t+1)
   cases b
   . simp[clkSel,ClockState.zero,P] at L
     have b3:x (t+1) ⟨aD g k,by dsimp[aD,N];omega⟩=0:=by omega
     have:=bl.1;rw[b3] at this;exact abs_nonpos_iff.mp this
   . simp[clkSel,ClockState.zero,q] at L
     have bT:x (t+1) ⟨q6Var g k,by dsimp[q6Var,N];omega⟩=0:=by omega
     have:=bl.2;rw[bT] at this;exact abs_nonpos_iff.mp this
  refine⟨V ⟨db g k,by dsimp[db];omega⟩,λi=>V ⟨cl i.val,by dsimp[cl];omega⟩,λd=>V ⟨dQ g d.val,by dsimp[dQ];omega⟩⟩
 have hBud:∀t,E (t+1)=E t+2*((P t).sum+(q t).sum:ℤ)+1-2*(if (w t).val=0 then 1 else 0):=by
  intro t;have ad:=(o t).hBud;have aX:=aa t
  change x (t+1) ⟨bG g k,_⟩=x t ⟨bG g k,_⟩+2*(x t ⟨aD g k,_⟩+x t ⟨bb g k,_⟩+x t ⟨be g k,_⟩+x t ⟨q6Var g k,_⟩+x t ⟨bi g k,_⟩+x t ⟨bo g k,_⟩)+1 -
   2*(if (w t).val=0 then 1 else 0) at ad
  dsimp[E,P,q,ClockState.sum] at ad ⊢;omega
 have bs:∀T,∃t,T<=t/\(w t).val=0/\P t=ClockState.zero/\q t=ClockState.zero:=by
  intro T;by_contra h;push Not at h
  have b9:∀d,E (T+d)>=E T+d:=by
   intro d;induction d with
   | zero=>simp
   | succ d ih=>
    have ad:=hBud (T+d);have b2:=h (T+d) (by omega)
    have bI:2*((P (T+d)).sum+(q (T+d)).sum:ℤ)+1 -
     2*(if (w (T+d)).val=0 then 1 else 0)>=1:=by
     by_cases I:(w (T+d)).val=0
     . have cm:(P (T+d)).sum+(q (T+d)).sum>=1:=by
        by_contra br
        have aE:P (T+d)=ClockState.zero:=by
         rcases aC:P (T+d) with⟨a,b,c⟩;simp[ClockState.sum,aC] at br;simp[ClockState.zero];omega
        have aI:q (T+d)=ClockState.zero:=by
         rcases V:q (T+d) with⟨a,b,c⟩;simp[ClockState.sum,V] at br;simp[ClockState.zero];omega
        exact(b2 I aE) aI
       simp[I];omega
     . simp[I];omega
    rw[show T+(d+1)=T+d+1 by omega];push_cast;omega
  have b1:=b9 (au.toNat+1);have b6:=hZB T;have cp:=hZB (T+(au.toNat+1));omega
 have ap:∀t,(w t).val=0->P t=ClockState.zero->q t=ClockState.zero->P (t+1)=ClockState.zero/\q (t+1)=ClockState.zero/\z (t+1)=0/\(∀i,u (t+1) i=0)/\(∀d,v (t+1) d=0)/\(m (t+1)).src=0:=by
  intro t I aE aI
  have M:m t={U 0 0 with isWait:=true}:=by
   dsimp[m];simp_rw [show w t=⟨0,cW g⟩ from ft I];exact fJ g
  have aB:=aY t;have aL:=a0 t;rw[M,aE] at aB;rw[M,aI] at aL;simp[U,ClockState.zero,eG] at aB aL;have am:P (t+1)=ClockState.zero:=by rcases aC:P (t+1) with⟨a,b,c⟩;simp[aC] at aB;simp[ClockState.zero];omega
  have aR:q (t+1)=ClockState.zero:=by rcases V:q (t+1) with⟨a,b,c⟩;simp[V] at aL;simp[ClockState.zero];omega
  have⟨hz0,hu0,hv0⟩:=a1 false t am;refine⟨am,aR,?_,?_,?_,?_⟩
  . have ag:=(o t).hZupd;change z (t+1)=z t+(m t).dz at ag;rw[M] at ag;simp[U] at ag;omega
  . intro i;have ai:=(o t).hUupd i;change u (t+1) i=u t i+_ at ai;rw[show (J S.1)[(o t).e]=m t from rfl,M] at ai;simp[U] at ai;have:=hu0 i;omega
  . intro d;have Q:=(o t).hVupd d;change v (t+1) d=v t d+_+_ at Q;rw[show (J S.1)[(o t).e]=m t from rfl,M] at Q;simp[U] at Q
    have av:∑ i:Fin S.1,(ae S.2[d.val] i.val).2*x t ⟨cl i.val,by dsimp[cl];omega⟩=0:=aF λi _=>by have:=hu0 i;dsimp[u] at this;simp[this]
    rw[show (∑ i:Fin S.1,(ae S.2[d.val] i.val).2*x t ⟨cl i.val,by dsimp[cl];omega⟩)=∑ x_1:Fin S.1,(ae S.2[d.val] x_1.val).2*x t ⟨cl x_1.val,by dsimp[cl];omega⟩ from rfl] at av;have cq:=hv0 d
    have cn:v (t+1) d=v t d:=by
     calc v (t+1) d=v t d+∑ i:Fin S.1,(ae S.2[d.val] i.val).2*x t ⟨cl i.val,by dsimp[cl];omega⟩:=Q
     _=v t d+0:=by rw[av]
     _=v t d:=a8 _
    omega
  . rw[<-hconn t,M];rfl
 rcases bs 0 with⟨t1,_,bh,a2,ba⟩
 have aA:∃s,t1<s/\(w s).val≠0:=by
  by_contra h;push Not at h
  have bB:∀d,E (t1+1+d)=E (t1+1)-d/\P (t1+1+d)=ClockState.zero/\q (t1+1+d)=ClockState.zero:=by
   intro d;induction d with
   | zero=>
    have⟨am,aR,_⟩:=ap t1 bh a2 ba;simp[am,aR]
   | succ d ih=>
    have I:(w (t1+1+d)).val=0:=h (t1+1+d) (by omega);have⟨hP',hQ',_⟩:=ap (t1+1+d) I ih.2.1 ih.2.2;have ad:=hBud (t1+1+d);rw[I,ih.2.1,ih.2.2] at ad;simp[ClockState.zero,ClockState.sum] at ad;rw[show t1+1+(d+1)=t1+1+d+1 by omega];exact⟨by push_cast;omega,hP',hQ'⟩
  have b1:=(bB ((E (t1+1)).toNat+1)).1;have cf:=(hZB (t1+1)).1;have b6:=(hZB (t1+1+((E (t1+1)).toNat+1))).1;omega
 let s:=bv aA;have bg:=bJ aA
 have bE:∀d,t1<d->d<=s->P d=ClockState.zero/\q d=ClockState.zero/\z d=0/\(∀i,u d i=0)/\(∀j,v d j=0)/\(m d).src=0:=by
  intro d cg cj;induction d with
  | zero=>omega
  | succ d ih=>
   by_cases bZ:d=t1
   . rw[bZ];exact ap t1 bh a2 ba
   . have a9:=ih (by omega) (by omega)
     have I:(w d).val=0:=by
      by_contra aP;exact eV aA (by omega:d<s) ⟨by omega,aP⟩
     exact ap d I a9.1 a9.2.1
 have⟨hPs0,hQs0,hzs0,hus0,hvs0,hsrcs0⟩:=bE s bg.1 le_rfl
 have bQ:m s={U 0 1 with depP:=6}:=by
  rcases je (aJ s) hsrcs0 with L|y
  . have bK:∀d (C:d<R.length),0<d->R[d].isWait=false:=by
     intro d C bI
     have ar:R[d]∈(J g).tail:=by
      obtain⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:d≠0)
      have bH:k<(J g).tail.length:=by
       have:=el (a:={U 0 0 with isWait:=true}) (as:=(J g).tail);rw[show {U 0 0 with isWait:=true} :: (J g).tail=R from rfl] at this;omega
      exact a7 bH
     generalize R[d]=ge at ar ⊢;have b4:(J g).tail=[{U 0 1 with depP:=6},U 1 2,U 2 3,U 3 4,{U 4 5 with depP:=7},U 5 6,U 6 7,{U 7 (ab false 0) with depP:=8}]++b8 false++b8 true++bV g false++bV g true:=rfl;rw[b4] at ar;simp only[az] at ar;rcases ar with (((a6|bc)|a5)|bn)|aZ
     . simp only[an,ao,bp] at a6
       rcases a6 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp[U]
     . simp only[b8,an,ao,bp] at bc
       rcases bc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp[U]
     . simp only[b8,an,ao,bp] at a5
       rcases a5 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp[U]
     . simp only[bV,an,az,a3,aj,
        ao,bp] at bn
       rcases bn with (h |⟨_,_,h|h|h|h⟩)|h|h
       . rw[h];rfl
       . rw[h];rfl
       . rw[h];rfl
       . rw[h];rfl
       . split_ifs at h<;>(rw[h];rfl)
       . rw[h];rfl
       . rw[h];rfl
     . simp only[bV,an,az,a3,aj,
        ao,bp] at aZ
       rcases aZ with (h |⟨_,_,h|h|h|h⟩)|h|h
       . rw[h];rfl
       . rw[h];rfl
       . rw[h];rfl
       . rw[h];rfl
       . split_ifs at h<;>(rw[h];rfl)
       . rw[h];rfl
       . rw[h];rfl
    have aT:=bK (w s).val (w s).isLt (km bg.2);change (m s).isWait=false at aT;rw[L] at aT;simp at aT
  . exact y
 rcases bs (s+1) with⟨t2,_,cd,bP,ca⟩
 have aO:(m t2).src=0:=by
  have M:m t2={U 0 0 with isWait:=true}:=by
   dsimp[m];simp_rw [show w t2=⟨0,cW g⟩ from ft cd];exact fJ g
  rw[M];rfl
 have Z:∀d,d<=7->s+d<t2/\m (s+d)=if d=0 then {U 0 1 with depP:=6}
   else if d=4 then {U 4 5 with depP:=7}
   else if d=7 then {U 7 (ab false 0) with depP:=8}
   else U d (d+1):=by
  intro d C;induction d with
  | zero=>exact⟨by omega,by simpa using bQ⟩
  | succ d ih=>
   have⟨hlt,Y⟩:=ih (by omega)
   have bj:(m (s+(d+1))).src=d+1:=by
    rw[show s+(d+1)=s+d+1 by omega,<-hconn (s+d),Y];split_ifs<;>simp[U]<;>try omega
   have bz:s+(d+1)<t2:=by
    by_contra bS;have bW:s+(d+1)=t2:=(by omega);rw[bW,aO] at bj;omega
   refine⟨bz,?_⟩;have b7:=jf (aJ (s+(d+1))) (by omega) (by omega) bj;rw[b7];have ci:d<=6:=by omega
   interval_cases d<;>simp
 have aQ:(m (s+8)).src=ab false 0:=by
  rw[show s+8=s+7+1 by omega,<-hconn (s+7),(Z 7 (by omega)).2];simp[U]
 have cc:s+8<t2:=by
  have ax:=(Z 7 (by omega)).1;by_contra bS;have:s+8=t2:=(by omega);rw[this,aO] at aQ;simp[ab] at aQ
 have aU:∀d,d<=8->z (s+d)=0/\(∀i,u (s+d) i=0)/\(∀j,v (s+d) j=0):=by
  intro d C;induction d with
  | zero=>simpa using ⟨hzs0,hus0,hvs0⟩
  | succ d ih=>
   have⟨hz',hu',hv'⟩:=ih (by omega);have Y:=(Z d (by omega)).2;refine⟨?_,?_,?_⟩
   . have ag:=(o (s+d)).hZupd;change z (s+d+1)=z (s+d)+(m (s+d)).dz at ag
     have bO:(m (s+d)).dz=0:=by rw[Y];split_ifs<;>simp[U]
     rw[show s+(d+1)=s+d+1 by omega,ag,bO,hz'];ring
   . intro i;have ai:=(o (s+d)).hUupd i;change u (s+d+1) i=u (s+d) i+_ at ai
     have bC:(m (s+d)).uIdx=none:=by rw[Y];split_ifs<;>simp[U]
     rw[show s+(d+1)=s+d+1 by omega,ai,bC,hu' i];simp
   . intro j;have Q:=(o (s+d)).hVupd j;change v (s+d+1) j=v (s+d) j+_+_ at Q
     have bF:(m (s+d)).wordStart=false:=by rw[Y];split_ifs<;>simp[U]
     have bL:(m (s+d)).wordUp=none:=by rw[Y];split_ifs<;>simp[U]
     have av:∑ i:Fin g,(ae S.2[j] i.val).2*x (s+d) ⟨cl i.val,by dsimp[cl];omega⟩=0:=aF λi _=>by have:=hu' i;dsimp[u] at this;simp[this]
     rw[show s+(d+1)=s+d+1 by omega,Q,av,bF,bL,hv' j];simp
 have hZupd:∀t,z (t+1)=z t+(m t).dz:=λt=>(o t).hZupd;have hUupd:∀t (i:Fin g),u (t+1) i=u t i+(if (m t).uIdx=some i.val then (m t).uDelta else 0):=λt i=>(o t).hUupd i;have hVupd:∀t (d:Fin k),v (t+1) d=v t d+(∑ i:Fin g,(ae S.2[d] i.val).2*u t i)+(if (m t).wordStart then S.2[d].1 else match (m t).wordUp with|some i=>(ae S.2[d] i).1-(ae S.2[d] i).2|none=>0):=λt d=>(o t).hVupd d
 exact ju S bm bN m P q H F z u v s t2 aJ hconn bx bR a1 hZupd hUupd hVupd bP ca aO (t2-(s+8)) false (s+8) le_rfl {
  hs_le:=by omega
  ht_lt:=cc
  hsrc:=aQ
  hz0:=(aU 8 le_rfl).1
  hu0:=(aU 8 le_rfl).2.1
  hv0:=(aU 8 le_rfl).2.2
  hprev:=⟨s,s,s+4,s+7,1,le_rfl,le_rfl,by omega,by omega,by omega,by norm_num,by omega,by omega,
   hPs0,
   λt y D=>by
    have C:=(Z (t-s) (by omega)).2;rw[show s+(t-s)=t by omega] at C;rw[C];simp only[bq,aK,↓reduceIte];have co:t-s<=7:=by omega
    by_cases L:t-s=0
    . rw[ay L,ay (show t=s by omega)]
    . by_cases aW:t-s=4
      . rw[af L,ay aW,af (show t≠s by omega),ay (show t=s+4 by omega)]
      . by_cases ax:t-s=7
        . rw[af L,af aW,ay ax,af (show t≠s by omega),af (show t≠s+4 by omega),ay (show t=s+7 by omega)]
        . rw[af L,af aW,af ax,af (show t≠s by omega),af (show t≠s+4 by omega),af (show t≠s+7 by omega)];rfl,
   λt y D=>by
    have C:=(Z (t-s) (by omega)).2;rw[show s+(t-s)=t by omega] at C;rw[C];simp only[bM,aK,↓reduceIte];split_ifs<;>rfl⟩
  hcur:=⟨s,le_rfl,by omega,hQs0,λt y D=>by
   have C:=(Z (t-s) (by omega)).2;rw[show s+(t-s)=t by omega] at C;rw[C];simp only[bq,bM,fV,↓reduceIte];split_ifs<;>exact⟨rfl,rfl⟩⟩
 }
end hA
namespace hA
open BigOperators
def gx (d:ℕ) (g:ed):Fin (J d).length:=
 let i:=(J d).idxOf g
 if h:i<(J d).length then ⟨i,h⟩ else ⟨0,cW d⟩
lemma hk {d:ℕ} {g:ed} (m:g∈J d):(J d)[gx d g]=g:=by
 have k:(J d).idxOf g<(J d).length:=fp m;simp only[gx,k,↓reduceDIte];exact kg k
def bf (g:ℕ) (d:Bool) (n:ℕ->ℕ):ak ed:={U (ab (!d) 3) (aZ g d 0) with wordStart:=true} :: (Z g).flatMap λi=>
  aI (n i) {U (aZ g d i) (aZ g d i) with uIdx:=some i,uDelta:=1,wordUp:=some i}++
  [U (aZ g d i) (a6 g d i)]++
  aI (n i) {U (a6 g d i) (a6 g d i) with uIdx:=some i,uDelta:=-1}++
  [if i+1<g then U (a6 g d i) (aZ g d (i+1)) else if d then {U (a6 g d i) (aJ d) with relP:=true} else {U (a6 g d i) (aJ d) with relQ:=true}]
lemma f6 (d:ℕ) (g:Bool) (n:ℕ->ℕ):(bf d g n).length=1+∑ i∈C d,(2*n i+2):=by
 simp only[bf,el,j7,dn,hD,f4,he]
 have k:((Z d).map λi=>n i+1+n i+1).sum=∑ i∈C d,(2*n i+2):=by
  induction d with
  | zero=>simp
  | succ d ih=>
   rw[e5,gk,gl,gE,gF,ap,ih];ring
 rw[k,add_comm]
lemma jh {d:ℕ} (q:1<=d) (g:Bool) (n:ℕ->ℕ) (o:ed) (m:o∈bf d g n):o∈J d:=by
 simp only[bf,an,a3,aj,az,dW,dp,ao,bp] at m;rcases m with rfl |⟨i,k,((⟨_,rfl⟩|rfl) |⟨_,rfl⟩)|rfl⟩
 . exact(dR d g 0 q).1
 . exact(dR d g i k).2.1
 . exact(dR d g i k).2.2.1
 . exact(dR d g i k).2.2.2.1
 . exact(dR d g i k).2.2.2.2.1
lemma eC {g:ℕ} (aP:1<=g) (d:Bool) (n:ℕ->ℕ):
 let D:=bf g d n
 (D[0]'(by rw[f6];omega)).src=ab (!d) 3/\
 (D[D.length-1]'(by rw[f6];omega)).dst=aJ d/\
 (∀k (q:k+1<D.length),(D[k]'(by omega)).dst=(D[k+1]'q).src)/\
 (∀k (q:k<D.length),(D[k]'q).dz=0)/\
 (∀k (q:k<D.length),(D[k]'q).isWait=false)/\
 (∀k (q:k<D.length),(D[k]'q).depP=0/\(D[k]'q).depQ=0)/\
 (∀k (q:k<D.length),bM (!d) (D[k]'q)=decide (k=D.length-1))/\
 (∀k (q:k<D.length),bM d (D[k]'q)=false):=by
 let o:=λ(i:ℕ)=>
  aI (n i) {U (aZ g d i) (aZ g d i) with uIdx:=some i,uDelta:=1,wordUp:=some i}++
  [U (aZ g d i) (a6 g d i)]++
  aI (n i) {U (a6 g d i) (a6 g d i) with uIdx:=some i,uDelta:=-1}++
  [if i+1<g then U (a6 g d i) (aZ g d (i+1)) else if d then {U (a6 g d i) (aJ d) with relP:=true} else {U (a6 g d i) (aJ d) with relQ:=true}]
 have y:∀i,(o i).length=2*n i+2:=λi=>by simp[o];omega
 have aF:∀i,((o i)[0]'(by rw[y];omega)).src=aZ g d i:=λi=>by
  have aU:(aI (n i) {U (aZ g d i) (aZ g d i) with uIdx:=some i,uDelta:=1,wordUp:=some i}++[U (aZ g d i) (a6 g d i)]).length=n i+1:=by simp
  have aB:((o i)[0]'(by rw[y];omega))=(aI (n i) {U (aZ g d i) (aZ g d i) with uIdx:=some i,uDelta:=1,wordUp:=some i}++[U (aZ g d i) (a6 g d i)])[0]'(by omega):=by
   have aR:o i=(aI (n i) {U (aZ g d i) (aZ g d i) with uIdx:=some i,uDelta:=1,wordUp:=some i}++[U (aZ g d i) (a6 g d i)])++(aI (n i) {U (a6 g d i) (a6 g d i) with uIdx:=some i,uDelta:=-1}++[if i+1<g then U (a6 g d i) (aZ g d (i+1)) else if d then {U (a6 g d i) (aJ d) with relP:=true} else {U (a6 g d i) (aJ d) with relQ:=true}]):=by simp[o,cJ]
   have aS:(o i)[0]'(by rw[y];omega)=((aI (n i) {U (aZ g d i) (aZ g d i) with uIdx:=some i,uDelta:=1,wordUp:=some i}++[U (aZ g d i) (a6 g d i)])++(aI (n i) {U (a6 g d i) (a6 g d i) with uIdx:=some i,uDelta:=-1}++[if i+1<g then U (a6 g d i) (aZ g d (i+1)) else if d then {U (a6 g d i) (aJ d) with relP:=true} else {U (a6 g d i) (aJ d) with relQ:=true}]))[0]'(by simp):=by simp only[aR]
   rw[aS,aG (by simp)]
  rw[aB]
  by_cases bb:0<n i
  . rw[aG (by rw[hD];exact bb),e7];rfl
  . rw[aT (by rw[hD];omega)]
    simp[show n i=0 by omega,U]
 have Y:∀i,
  let e:=(o i)[(o i).length-1]'(by rw[y];omega)
  e.dst=(if i+1<g then aZ g d (i+1) else aJ d)/\
  bM (!d) e=decide (¬i+1<g)/\
  bM d e=false:=by
  intro i;have aU:(o i).length-1=(n i+1+n i):=by rw[y];omega
  have aA:(o i)[(o i).length-1]'(by rw[y];omega)=(if i+1<g then U (a6 g d i) (aZ g d (i+1)) else if d then {U (a6 g d i) (aJ d) with relP:=true} else {U (a6 g d i) (aJ d) with relQ:=true}):=by
   dsimp[o];simp[aT]
  rw[aA]
  by_cases ag:i+1<g
  . simp[ag,U,bM]
  . cases d<;>simp[ag,U,bM]
 have aE:∀i k (q:k+1<(o i).length),((o i)[k]'(by omega)).dst=((o i)[k+1]'q).src:=by
  intro i k q;rw[y] at q;let E:=aI (n i) {U (aZ g d i) (aZ g d i) with uIdx:=some i,uDelta:=1,wordUp:=some i};let N:=U (aZ g d i) (a6 g d i);let Q:=aI (n i) {U (a6 g d i) (a6 g d i) with uIdx:=some i,uDelta:=-1}
  let R:=if i+1<g then U (a6 g d i) (aZ g d (i+1))
   else if d then {U (a6 g d i) (aJ d) with relP:=true}
   else {U (a6 g d i) (aJ d) with relQ:=true}
  have aN:o i=(E++[N])++(Q++[R]):=by
   simp[o,E,N,Q,R,cJ]
  have aL:∀j (aa:j<(o i).length),((o i)[j]'aa)=if j<n i then {U (aZ g d i) (aZ g d i) with uIdx:=some i,uDelta:=1,wordUp:=some i}
    else if j=n i then N
    else if j<2*n i+1 then {U (a6 g d i) (a6 g d i) with uIdx:=some i,uDelta:=-1}
    else R:=by
   intro j aa;have bh:j<((E++[N])++(Q++[R])).length:=by rwa[<-aN]
   have C:(o i)[j]'aa=((E++[N])++(Q++[R]))[j]'bh:=by
    simp only[aN]
   rw[C]
   by_cases ap:j<n i
   . simp only[ap,↓reduceIte]
     rw[aG (by simp[E];omega),aG (by simp[E];omega),e7]
   . simp only[ap,↓reduceIte]
     by_cases ai:j=n i
     . simp only[ai,↓reduceIte]
       rw[aG (by simp[E]),aT (by simp[E])];simp[E]
     . simp only[ai,↓reduceIte]
       rw[aT (by simp[E];omega)]
       by_cases M:j<2*n i+1
       . simp only[M,↓reduceIte]
         rw[aG (by simp[E,Q];omega),e7]
       . simp only[M,↓reduceIte]
         rw[aT (by simp[E,Q];omega)];simp[E,Q,show j-(n i+1)-n i=0 by rw[y] at aa;omega]
  rw[aL k (by rw[y];omega),aL (k+1) (by rw[y];omega)]
  by_cases ap:k<n i
  . simp only[ap,↓reduceIte]
    by_cases bg:k+1<n i
    . simp only[bg,↓reduceIte,U]
    . have aA:k+1=n i:=by omega
      simp[aA,N,U]
  . simp only[ap,↓reduceIte]
    by_cases ai:k=n i
    . simp only[ai,↓reduceIte,show¬(n i+1<n i) by omega,show n i+1≠n i by omega]
      by_cases M:n i+1<2*n i+1
      . simp[M,N,U]
      . simp only[M,↓reduceIte,N,R];split_ifs<;>rfl
    . simp only[ai,↓reduceIte,show k<2*n i+1 by omega,show¬(k+1<n i) by omega,
       show k+1≠n i by omega]
      by_cases M:k+1<2*n i+1
      . simp[M,U]
      . simp only[M,↓reduceIte,R];split_ifs<;>rfl
 have aD:∀m,1<=m->0<((Z m).flatMap o).length:=by
  intro m av;have aB:0∈Z m:=aj.mpr (by omega)
  have aQ:(o 0).length<=((Z m).flatMap o).length:=by
   rw[j7];exact List.le_sum_of_mem (List.mem_map_of_mem aB)
  rw[y] at aQ;omega
 have a1:∀m (av:1<=m) (aX:m<=g),
  let F:=(Z m).flatMap o
  0<F.length/\
  (F[0]'(aD m av)).src=aZ g d 0/\
  (F[F.length-1]'(jc (aD m av) iU)).dst=(if m<g then aZ g d m else aJ d)/\
  (∀k (q:k+1<F.length),(F[k]'(by omega)).dst=(F[k+1]'q).src)/\
  (∀k (q:k<F.length),bM (!d) (F[k]'q)=decide (m=g/\k=F.length-1))/\
  (∀k (q:k<F.length),bM d (F[k]'q)=false):=by
  intro m av aX
  induction m with
  | zero=>omega
  | succ m ih=>
   by_cases aV:m=0
   . subst aV
     dsimp only;have be:(Z 1).flatMap o=o 0:=by simp
     simp only[be];refine⟨by rw[y];omega,aF 0,(Y 0).1,aE 0,?_,?_⟩
     . intro k q
       by_cases ae:k=(o 0).length-1
       . simp only[ae,and_true,(Y 0).2.1]
         by_cases aC:1<g<;>simp[aC]<;>omega
       . simp only[ae,fh,decide_false]
         have ag:k<n 0+1+n 0:=by rw[y] at q ae;omega
         have V:(o 0)[k]'q=(aI (n 0) {U (aZ g d 0) (aZ g d 0) with uIdx:=some 0,uDelta:=1,wordUp:=some 0}++[U (aZ g d 0) (a6 g d 0)]++aI (n 0) {U (a6 g d 0) (a6 g d 0) with uIdx:=some 0,uDelta:=-1})[k]'(by simp;omega):=aG (by simp;omega);have H:=V ▸ a7 (l:=aI (n 0) {U (aZ g d 0) (aZ g d 0) with uIdx:=some 0,uDelta:=1,wordUp:=some 0}++[U (aZ g d 0) (a6 g d 0)]++aI (n 0) {U (a6 g d 0) (a6 g d 0) with uIdx:=some 0,uDelta:=-1}) (n:=k) (by simp;omega);simp only[az,dW,dp] at H;rcases H with (⟨_,C⟩|C) |⟨_,C⟩<;>(rw[C];cases d<;>simp[U,bM])
     . intro k q
       by_cases ae:k=(o 0).length-1
       . simp only[ae,(Y 0).2.2]
       . have ag:k<n 0+1+n 0:=by rw[y] at q ae;omega
         have V:(o 0)[k]'q=(aI (n 0) {U (aZ g d 0) (aZ g d 0) with uIdx:=some 0,uDelta:=1,wordUp:=some 0}++[U (aZ g d 0) (a6 g d 0)]++aI (n 0) {U (a6 g d 0) (a6 g d 0) with uIdx:=some 0,uDelta:=-1})[k]'(by simp;omega):=aG (by simp;omega);have H:=V ▸ a7 (l:=aI (n 0) {U (aZ g d 0) (aZ g d 0) with uIdx:=some 0,uDelta:=1,wordUp:=some 0}++[U (aZ g d 0) (a6 g d 0)]++aI (n 0) {U (a6 g d 0) (a6 g d 0) with uIdx:=some 0,uDelta:=-1}) (n:=k) (by simp;omega);simp only[az,dW,dp] at H;rcases H with (⟨_,C⟩|C) |⟨_,C⟩<;>(rw[C];cases d<;>simp[U,bM])
   . have⟨hpos,hhd,hlast,hch,hrelN,hrelT⟩:=ih (by omega) (by omega)
     set w:=(Z m).flatMap o
     have ad:(Z (m+1)).flatMap o=w++o m:=by
      rw[e5,hW,jR]
     have al:(w++o m).length=w.length+(o m).length:=dn;have a9:w.length<=(w++o m).length-1:=by rw[al,y];omega
     have ba:m<g:=by omega
     refine⟨by rw[ad,al,y];omega,
      by simp only[ad,aG hpos];exact hhd,
      by simp only[ad,aT a9]
         simpa[show w.length+(o m).length-1-w.length=(o m).length-1 by rw[y];omega] using (Y m).1,
      ?_,?_,?_⟩
     . intro k q
       simp only[ad,al] at q ⊢
       by_cases L:k+1<w.length
       . rw[aG (by omega),aG L];exact hch k L
       . by_cases aK:k<w.length
         . have C:k=w.length-1:=by omega
           rw[aG aK,aT (by omega)];simp only[C,show w.length-1+1-w.length=0 by omega];rw[hlast,ay ba];exact(aF m).symm
         . have aH:w.length<=k:=cj aK
           have a0:w.length<=k+1:=kr aH;rw[aT aH,aT a0];have aY:=aE m (k-w.length) (by rw[y] at q ⊢;omega)
           have aC:(o m)[k+1-w.length]'(by omega)=(o m)[(k-w.length)+1]'(by rw[y] at q ⊢;omega):=by
            congr 1;omega
           rw[aC];exact aY
     . intro k q
       simp only[ad,al] at q ⊢
       by_cases L:k<w.length
       . rw[aG L,hrelN k L]
         simp only[show m≠g by omega,false_and,decide_false,
          show¬(m+1=g/\k=w.length+(o m).length-1) by rw[y];omega]
       . rw[aT (by omega)]
         have aa:k-w.length<(o m).length:=by omega
         by_cases am:k-w.length=(o m).length-1
         . simp only[am,(Y m).2.1]
           by_cases aO:m+1=g
           . simp[aO,show¬m+1<g by omega,show k=w.length+(o m).length-1 by omega]
           . simp[aO,show m+1<g by omega]
         . have ag:k-w.length<n m+1+n m:=by rw[y] at aa am;omega
           have V:(o m)[k-w.length]'aa=(aI (n m) {U (aZ g d m) (aZ g d m) with uIdx:=some m,uDelta:=1,wordUp:=some m}++[U (aZ g d m) (a6 g d m)]++aI (n m) {U (a6 g d m) (a6 g d m) with uIdx:=some m,uDelta:=-1})[k-w.length]'(by simp;omega):=aG (by simp;omega);have H:=V ▸ a7 (l:=aI (n m) {U (aZ g d m) (aZ g d m) with uIdx:=some m,uDelta:=1,wordUp:=some m}++[U (aZ g d m) (a6 g d m)]++aI (n m) {U (a6 g d m) (a6 g d m) with uIdx:=some m,uDelta:=-1}) (n:=k-w.length) (by simp;omega);simp only[az,dW,dp] at H;have a2:k≠w.length+(o m).length-1:=by omega
           simp only[a2,fh,decide_false];rcases H with (⟨_,C⟩|C) |⟨_,C⟩<;>(rw[C];cases d<;>simp[U,bM])
     . intro k q
       simp only[ad,al] at q ⊢
       by_cases L:k<w.length
       . rw[aG L];exact hrelT k L
       . rw[aT (by omega)]
         have aa:k-w.length<(o m).length:=by omega
         by_cases am:k-w.length=(o m).length-1
         . simp only[am,(Y m).2.2]
         . have ag:k-w.length<n m+1+n m:=by rw[y] at aa am;omega
           have V:(o m)[k-w.length]'aa=(aI (n m) {U (aZ g d m) (aZ g d m) with uIdx:=some m,uDelta:=1,wordUp:=some m}++[U (aZ g d m) (a6 g d m)]++aI (n m) {U (a6 g d m) (a6 g d m) with uIdx:=some m,uDelta:=-1})[k-w.length]'(by simp;omega):=aG (by simp;omega);have H:=V ▸ a7 (l:=aI (n m) {U (aZ g d m) (aZ g d m) with uIdx:=some m,uDelta:=1,wordUp:=some m}++[U (aZ g d m) (a6 g d m)]++aI (n m) {U (a6 g d m) (a6 g d m) with uIdx:=some m,uDelta:=-1}) (n:=k-w.length) (by simp;omega);simp only[az,dW,dp] at H;rcases H with (⟨_,C⟩|C) |⟨_,C⟩<;>(rw[C];cases d<;>simp[U,bM])
 have⟨hpos,hhd,hlast,hch,hrelN,hrelT⟩:=a1 g aP le_rfl;change let D:={U (ab (!d) 3) (aZ g d 0) with wordStart:=true} :: (Z g).flatMap o;_;dsimp only;refine⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
 . have aW:∀(a:ed) (t:ak ed) (ax:0<t.length),
    (a :: t)[(a :: t).length-1]'(by simp)=t[t.length-1]'(jc ax iU):=by
    intro a t ax
    cases t with
    | nil=>simp at ax
    | cons b t'=>simp
   have a5:=aW {U (ab (!d) 3) (aZ g d 0) with wordStart:=true} ((Z g).flatMap o) hpos;exact(congrArg GEdge.dst a5).trans (by rw[hlast,af (lt_irrefl _)])
 . intro k q
   cases k with
   | zero=>exact hhd.symm
   | succ k=>
    have ar:k+1<((Z g).flatMap o).length:=hB q;exact hch k ar
 . intro k q
   have au:∀I∈bf g d n,I.dz=0:=by
    intro I J;simp only[bf,an,a3,aj,az,dW,dp,ao,bp] at J;rcases J with rfl |⟨_,_,((⟨_,rfl⟩|rfl) |⟨_,rfl⟩)|rfl⟩
    . rfl
    . rfl
    . rfl
    . rfl
    . split_ifs<;>rfl
   exact au _ (a7 q)
 . intro k q
   have au:∀I∈bf g d n,I.isWait=false:=by
    intro I J;simp only[bf,an,a3,aj,az,dW,dp,ao,bp] at J;rcases J with rfl |⟨_,_,((⟨_,rfl⟩|rfl) |⟨_,rfl⟩)|rfl⟩
    . rfl
    . rfl
    . rfl
    . rfl
    . split_ifs<;>rfl
   exact au _ (a7 q)
 . intro k q
   have au:∀I∈bf g d n,I.depP=0/\I.depQ=0:=by
    intro I J;simp only[bf,an,a3,aj,az,dW,dp,ao,bp] at J;rcases J with rfl |⟨_,_,((⟨_,rfl⟩|rfl) |⟨_,rfl⟩)|rfl⟩
    . exact⟨rfl,rfl⟩
    . exact⟨rfl,rfl⟩
    . exact⟨rfl,rfl⟩
    . exact⟨rfl,rfl⟩
    . split_ifs<;>exact⟨rfl,rfl⟩
   exact au _ (a7 q)
 . intro k q
   cases k with
   | zero=>
    have bc:(0:ℕ)≠((Z g).flatMap o).length:=by omega
    change bM (!d) {U (ab (!d) 3) (aZ g d 0) with wordStart:=true}=decide (0=((Z g).flatMap o).length);rw[decide_eq_false bc];cases d<;>rfl
   | succ k=>
    have ar:k<((Z g).flatMap o).length:=hB q;change bM (!d) ((Z g).flatMap o)[k]=decide (k+1=((Z g).flatMap o).length);have a4:=hrelN k ar;rw[a4];congr 1;apply propext;exact⟨λ⟨_,h⟩=>by omega,λh=>⟨rfl,by omega⟩⟩
 . intro k q
   cases k with
   | zero=>change bM d {U (ab (!d) 3) (aZ g d 0) with wordStart:=true}=false;cases d<;>rfl
   | succ k=>
    have ar:k<((Z g).flatMap o).length:=hB q;exact hrelT k ar
end hA
namespace hA
open BigOperators
def bj (a b c r t:ℕ):fn:=⟨if a<t/\t<=r then 64^(t-1-a) else 0,if b<t/\t<=r then 128^(t-1-b) else 0,if c<t/\t<=r then 256^(t-1-c) else 0⟩
lemma eJ {i t:ℕ}:
 eG (bj (H i) (Y i) (M i) (V i) t) (bj (H i) (Y i) (M i) (V i) (t+1)) (if t=H i then 1 else 0) (if t=Y i then 1 else 0) (if t=M i then 1 else 0) (if t=V i then 2^(168*2^i) else 0):=by
 have⟨hb,hc,hr,_⟩:=aY i;have C:1<=2^i:=aO i 2 (by norm_num)
 have y:64^(28*2^i)=2^(168*2^i):=by
  rw[show (64:ℕ)=2^6 by norm_num,<-gM];congr 1;ring
 have q:128^(24*2^i)=2^(168*2^i):=by
  rw[show (128:ℕ)=2^7 by norm_num,<-gM];congr 1;ring
 have o:256^(21*2^i)=2^(168*2^i):=by
  rw[show (256:ℕ)=2^8 by norm_num,<-gM];congr 1;ring
 have D:∀w,(if w=V i then 2^(168*2^i) else 0)=_:=λ_=>rfl;refine⟨?_,?_,?_⟩<;>dsimp only[bj]
 . by_cases k:t<H i
   . simp[k,show¬(H i<t) by omega,show¬(H i<t+1) by omega,
      show t≠H i by omega,show t≠V i by omega]
   . by_cases d:t=H i
     . subst d
       simp[show H i<H i+1 by omega,show H i+1<=V i by omega,
        show H i≠V i by omega]
     . by_cases m:t<V i
       . simp[show H i<t by omega,show t<=V i by omega,
          show H i<t+1 by omega,show t+1<=V i by omega,
          d,show t≠V i by omega,
          show t-H i=(t-1-H i)+1 by omega,pow_succ']
       . by_cases g:t=V i
         . subst g
           simp[show H i<V i by omega,show¬(V i+1<=V i) by omega,d,
            show 64*64^(V i-1-H i)=64^(28*2^i) by
             rw[<-pow_succ'];congr 1;omega,y]
         . simp[show¬(t<=V i) by omega,show¬(t+1<=V i) by omega,d,g]
 . by_cases k:t<Y i
   . simp[k,show¬(Y i<t) by omega,show¬(Y i<t+1) by omega,
      show t≠Y i by omega,show t≠V i by omega]
   . by_cases d:t=Y i
     . subst d
       simp[show Y i<Y i+1 by omega,show Y i+1<=V i by omega,
        show Y i≠V i by omega]
     . by_cases m:t<V i
       . simp[show Y i<t by omega,show t<=V i by omega,
          show Y i<t+1 by omega,show t+1<=V i by omega,
          d,show t≠V i by omega,
          show t-Y i=(t-1-Y i)+1 by omega,pow_succ']
       . by_cases g:t=V i
         . subst g
           simp[show Y i<V i by omega,show¬(V i+1<=V i) by omega,d,
            show 128*128^(V i-1-Y i)=128^(24*2^i) by
             rw[<-pow_succ'];congr 1;omega,q]
         . simp[show¬(t<=V i) by omega,show¬(t+1<=V i) by omega,d,g]
 . by_cases k:t<M i
   . simp[k,show¬(M i<t) by omega,show¬(M i<t+1) by omega,
      show t≠M i by omega,show t≠V i by omega]
   . by_cases d:t=M i
     . subst d
       simp[show M i<M i+1 by omega,show M i+1<=V i by omega,
        show M i≠V i by omega]
     . by_cases m:t<V i
       . simp[show M i<t by omega,show t<=V i by omega,
          show M i<t+1 by omega,show t+1<=V i by omega,
          d,show t≠V i by omega,
          show t-M i=(t-1-M i)+1 by omega,pow_succ']
       . by_cases g:t=V i
         . subst g
           simp[show M i<V i by omega,show¬(V i+1<=V i) by omega,d,
            show 256*256^(V i-1-M i)=256^(21*2^i) by
             rw[<-pow_succ'];congr 1;omega,o]
         . simp[show¬(t<=V i) by omega,show¬(t+1<=V i) by omega,d,g]
def ag (i:ℕ):ℕ:=if i=1 then 8 else V (i-2)+1
lemma c0 (i:ℕ) (g:1<=i):ag i<=H i:=by
 dsimp[ag]
 by_cases d:i=1
 . subst d;simp[H]
 . simp only[d,↓reduceIte]
   have:=(aY (i-2)).2.2.2.2.2.1;rw[show i-2+2=i by omega] at this;omega
lemma c1 (i:ℕ) (d:1<=i):M i<V (i-1):=by
 have:=(aY (i-1)).2.2.2.2.1;rwa[show i-1+1=i by omega] at this
lemma gG (i j:ℕ) (w:i<j) (q:i%2=j%2):
 V i<H j:=by
 have g:i+2<=j:=by omega
 have k:∀d,V d<H (d+2):=λd=>by have:=(aY d).2.2.2.2.2.1;omega
 have o:∀a b,a<=b->H a<=H b:=λa b m=>by
  dsimp[H];have:2^a<=2^b:=am (by norm_num) m;omega
 exact O (k i) (o (i+2) j g)
lemma kt (i:ℕ):H i<V i:=by
 have:=(aY i).2.2.1;have:=aO i 2 (by norm_num);omega
lemma eR {i j t:ℕ} (d:i%2=j%2) (g:i≠j) (o:H i<t/\t<=V i) (q:H j<t/\t<=V j):False:=by
 rcases ee g with m|k
 . have:=gG i j m d;omega
 . have:=gG j i k d.symm;omega
def cX (i t:ℕ):ed:=
 let d:=decide (i%2=0)
 if t<H i then U (ab d 0) (ab d 0)
 else if t=H i then
  if d then {U (ab d 0) (ab d 1) with depP:=6,dz:=3}
  else {U (ab d 0) (ab d 1) with depQ:=6,dz:=3}
 else if t<Y i then {U (ab d 1) (ab d 1) with dz:=3}
 else if t=Y i then
  if d then {U (ab d 1) (ab d 2) with depP:=7,dz:=-4}
  else {U (ab d 1) (ab d 2) with depQ:=7,dz:=-4}
 else if t<M i then {U (ab d 2) (ab d 2) with dz:=-4}
 else if t=M i then
  if d then {U (ab d 2) (ab d 3) with depP:=8,dz:=0}
  else {U (ab d 2) (ab d 3) with depQ:=8,dz:=0}
 else if t<V (i-1) then U (ab d 3) (ab d 3)
 else if d then {U (ab d 3) (ab (!d) 0) with relQ:=true}
 else {U (ab d 3) (ab (!d) 0) with relP:=true}
noncomputable def bC (g o:ℕ) (n:ℕ->ℕ) (t:ℕ):ed:=by
 classical
 exact if t<8 then
  if t=0 then {U 0 1 with depP:=6}
  else if t=4 then {U 4 5 with depP:=7}
  else if t=7 then {U 7 (ab false 0) with depP:=8}
  else U t (t+1)
 else if h:∃i,1<=i/\i<g/\ag i<=t/\t<=V (i-1) then
  cX (bv h) t
 else
  let d:=decide (g%2=0);let k:=!d;let m:=bf o k n;let t_ws:=V (g-1)+1-m.length
  if t<H g then U (ab d 0) (ab d 0)
  else if t=H g then
   if d then {U (ab d 0) (ab d 1) with depP:=6,dz:=3}
   else {U (ab d 0) (ab d 1) with depQ:=6,dz:=3}
  else if t<Y g then {U (ab d 1) (ab d 1) with dz:=3}
  else if t=Y g then
   if d then {U (ab d 1) (ab d 2) with depP:=7,dz:=-4}
   else {U (ab d 1) (ab d 2) with depQ:=7,dz:=-4}
  else if t<M g then {U (ab d 2) (ab d 2) with dz:=-4}
  else if t=M g then
   if d then {U (ab d 2) (ab d 3) with depP:=8,dz:=0}
   else {U (ab d 2) (ab d 3) with depQ:=8,dz:=0}
  else if t<t_ws then U (ab d 3) (ab d 3)
  else if q:t-t_ws< m.length then m[t-t_ws]'q
  else if t<V g then U (aJ k) (aJ k)
  else if k then {U (aJ k) 0 with relQ:=true}
  else {U (aJ k) 0 with relP:=true}
end hA
namespace hA
open BigOperators
lemma ci {a b:ℕ} (k:1<=a) (o:a<=b):ag a<=ag b:=by
 induction b with
 | zero=>omega
 | succ b ih=>
  by_cases h:a<=b
  . have:=ih h
    have g:ag b<=ag (b+1):=by
     dsimp[ag]
     by_cases d:b=1
     . subst d;simp[show (2:ℕ)≠1 by omega,V]
     . have m:2<=b:=by omega
       simp only[d,↓reduceIte,show b+1≠1 by omega];have q:2^(b-2)<=2^(b+1-2):=am (by norm_num) (by omega);dsimp[V];omega
    exact W this g
  . have:a=b+1:=(by omega);subst this;rfl
lemma hQ {d i j t:ℕ} (w:1<=i/\i<d/\ag i<=t/\t<=V (i-1)) (m:1<=j/\j<d/\ag j<=t/\t<=V (j-1)):i=j:=by
 by_contra g;rcases ee g with o|q
 . have k:ag (i+1)=V (i-1)+1:=by
    simp[ag,show i+1≠1 by omega,show i≠0 by omega]
   have:=ci (a:=i+1) (b:=j) (by omega) (by omega);omega
 . have k:ag (j+1)=V (j-1)+1:=by
    simp[ag,show j+1≠1 by omega,show j≠0 by omega]
   have:=ci (a:=j+1) (b:=i) (by omega) (by omega);omega
lemma ba {a b:ℕ} (d:a<b):V a<V b:=by
 dsimp[V];have g:2^a<2^b:=dy (by norm_num) d;have k:1<=2^a:=aO a 2 (by norm_num);omega
lemma iu (i t:ℕ) (o:1<=i):
 cX i t∈J k:=by
 have d:∀b e,e∈b8 b->e∈J k:=λb e m=>by
  cases b<;>simp[J,m]
 dsimp only[cX]
 by_cases g:i%2=0
 . simp only[g,decide_true,↓reduceIte]
   split_ifs<;>exact d true _ (by simp[b8])
 . simp only[g,decide_false,aK,↓reduceIte]
   split_ifs<;>exact d false _ (by simp[b8])
lemma eL {g y:ℕ} {n:ℕ->ℕ} {i t:ℕ} (d:1<=i) (o:i<g) (q:ag i<=t) (k:t<=V (i-1)):
 bC g y n t=cX i t:=by
 have w:¬t<8:=by
  have:=ci (by omega:1<=1) d;rw[show ag 1=8 from rfl] at this;omega
 have m:∃j,1<=j/\j<g/\ag j<=t/\t<=V (j-1):=⟨i,d,o,q,k⟩;simp only[bC,w,↓reduceIte,m,↓reduceDIte];congr 1;exact hQ (bJ m) ⟨d,o,q,k⟩
lemma c9 {g o:ℕ} {n:ℕ->ℕ} {t:ℕ} (D:ag g<=t) (y:1<=g):
 let d:=decide (g%2=0);let k:=!d;let m:=bf o k n;let t_ws:=V (g-1)+1-m.length
 bC g o n t=(if t<H g then U (ab d 0) (ab d 0) else if t=H g then if d then {U (ab d 0) (ab d 1) with depP:=6,dz:=3} else {U (ab d 0) (ab d 1) with depQ:=6,dz:=3} else if t<Y g then {U (ab d 1) (ab d 1) with dz:=3} else if t=Y g then if d then {U (ab d 1) (ab d 2) with depP:=7,dz:=-4} else {U (ab d 1) (ab d 2) with depQ:=7,dz:=-4} else if t<M g then {U (ab d 2) (ab d 2) with dz:=-4} else if t=M g then if d then {U (ab d 2) (ab d 3) with depP:=8,dz:=0} else {U (ab d 2) (ab d 3) with depQ:=8,dz:=0} else if t<t_ws then U (ab d 3) (ab d 3) else if F:t-t_ws< m.length then m[t-t_ws]'F else if t<V g then U (aJ k) (aJ k) else if k then {U (aJ k) 0 with relQ:=true} else {U (aJ k) 0 with relP:=true}):=by
 have q:¬t<8:=by
  have:=ci (by omega:1<=1) y;rw[show ag 1=8 from rfl] at this;omega
 have w:¬∃i,1<=i/\i<g/\ag i<=t/\t<=V (i-1):=by
  rintro⟨i,hi1,hiN,_,hti⟩
  have E:V (i-1)<ag g:=by
   have:ag g=V (g-2)+1:=by simp[ag,show g≠1 by omega,show g≠0 by omega]
   rw[this]
   by_cases C:i-1=g-2
   . rw[C];omega
   . have:=ba (show i-1<g-2 by omega);omega
  omega
 simp only[bC,q,↓reduceIte,w,↓reduceDIte]
def bR (d i:ℕ):ℕ:=if d=6 then H i else if d=7 then Y i else M i
lemma eD {g ae:ℕ} {n:ℕ->ℕ} (aX:1<=ae) (az:1<=g) (b:Bool) (o:ℕ) (N:o=6\/o=7\/o=8) {t:ℕ} (bF:t<V g+1):(if bq b (bC g ae n t)=o then (1:ℕ) else 0)=∑ i∈(C (g+1)).filter (.%2=if b then 1 else 0),(if t=bR o i then 1 else 0):=by
 let D:=if b then 1 else 0
 have a6:8<=t->(∃i,1<=i/\i<g/\ag i<=t/\t<=V (i-1))\/ag g<=t:=by
  intro bN
  by_cases av:t<ag g
  . left
    have bz:∀E,1<=E->E<=g->t<ag E->∃i,1<=i/\i<E/\ag i<=t/\t<=V (i-1):=by
     intro E bO bL bk;induction E with
     | zero=>omega
     | succ E ihm=>
      by_cases aT:E=0
      . subst aT;simp[ag] at bk;omega
      . by_cases bD:t<ag E
        . rcases ihm (by omega) (by omega) bD with⟨i,a,b',c,br⟩;exact⟨i,a,by omega,c,br⟩
        . refine⟨E,by omega,by omega,by omega,?_⟩
          have:ag (E+1)=V (E-1)+1:=by simp[ag,show E+1≠1 by omega,aT]
          omega
    exact bz g az le_rfl av
  . right;omega
 have a3:∀i,bR o i<V i:=λi=>by
  have⟨I,h2,h3,_⟩:=aY i;have:=aO i 2 (by norm_num);rcases N with rfl|rfl|rfl<;>dsimp[bR]<;>omega
 have au:∀i,H i<=bR o i:=λi=>by
  have⟨I,h2,_⟩:=aY i;rcases N with rfl|rfl|rfl<;>dsimp[bR]<;>omega
 have aG:∀i,bR o i<=M i:=λi=>by
  have⟨I,h2,_⟩:=aY i;rcases N with rfl|rfl|rfl<;>dsimp[bR]<;>omega
 by_cases bh:t<8
 . have bx:(if bq b (bC g ae n t)=o then (1:ℕ) else 0)=
    if b=false/\t=bR o 0 then 1 else 0:=by
    dsimp[bC];simp only[bh,↓reduceIte]
    rcases N with rfl|rfl|rfl<;>cases b<;>interval_cases t<;>
     simp[bq,U,bR,H,Y,M]
   rw[bx]
   cases aS:b
   . simp only[b0]
     rw[aQ 0]
     . intro i F ai
       simp only[bg,al] at F
       have:8<=bR o i:=by
        have:=au i;have:=c0 i (by omega);have:=ci (by omega:1<=1) (by omega:1<=i);rw[show ag 1=8 from rfl] at this;omega
       exact af (by omega)
     . intro h;exfalso;apply h;simp[D,aS]
   . simp only[Bool.true_eq_false,false_and,↓reduceIte]
     symm;apply aF;intro i F;simp[D,aS] at F
     have:8<=bR o i:=by
      have:=au i;have:=c0 i (by omega);have:=ci (by omega:1<=1) (by omega:1<=i);rw[show ag 1=8 from rfl] at this;omega
     exact af (by omega)
 . rcases a6 (by omega) with aU|bs
   . let d:=bv aU
     have aa:=bJ aU;rw[eL aa.1 aa.2.1 aa.2.2.1 aa.2.2.2]
     have bA:∀i,i≠d->i%2=D->d%2=D->t≠bR o i:=λi ai bl bI aP=>by
      have a2:ag d<=bR o i:=W aa.2.2.1 (iT aP);have bw:bR o i<=V (d-1):=W (iT aP.symm) aa.2.2.2;rcases ee ai with av|a0
      . have aB:bR o i<ag d:=by
         have aL:ag d=if d=1 then 8 else V (d-2)+1:=rfl
         by_cases I:d=1
         . have ao:i=0:=by rw[I] at av;omega
           subst ao;rw[aL,ay I];rcases N with rfl|rfl|rfl<;>simp[bR,H,Y,M]
         . have bH:i<=d-2:=by
            by_contra bM;have bc:i=d-1:=by omega
            rw[bc] at bl;omega
           have:=a3 i
           have:V i<=V (d-2):=by
            by_cases ap:i=d-2
            . rw[ap]
            . exact ch (ba (show i<d-2 by omega))
           simp[aL,I];omega
        omega
      . have aB:V (d-1)<bR o i:=by
         have:=au i;have:=c0 i (by omega)
         have bj:ag (d+1)=V (d-1)+1:=by
          simp[ag,show d+1≠1 by omega,show d≠0 by omega]
         have:=ci (by omega:1<=d+1) (by omega:d+1<=i);omega
        omega
     by_cases aj:d%2=D
     . have ax:(if bq b (cX d t)=o then (1:ℕ) else 0)=
        if t=bR o d then 1 else 0:=by
        dsimp only[cX]
        have aC:decide (d%2=0)=!b:=by
         cases b
         . dsimp[D] at aj;simp only[fV,bd];exact aj
         . dsimp[D] at aj;simp only[gP,fg];omega
        have⟨hbk,hck,_⟩:=aY d;have bK:=aO d 2 (by norm_num)
        have an:bq b (if t<H d then U (ab (!b) 0) (ab (!b) 0) else if t=H d then if (!b) then {U (ab (!b) 0) (ab (!b) 1) with depP:=6,dz:=3} else {U (ab (!b) 0) (ab (!b) 1) with depQ:=6,dz:=3} else if t<Y d then {U (ab (!b) 1) (ab (!b) 1) with dz:=3} else if t=Y d then if (!b) then {U (ab (!b) 1) (ab (!b) 2) with depP:=7,dz:=-4} else {U (ab (!b) 1) (ab (!b) 2) with depQ:=7,dz:=-4} else if t<M d then {U (ab (!b) 2) (ab (!b) 2) with dz:=-4} else if t=M d then if (!b) then {U (ab (!b) 2) (ab (!b) 3) with depP:=8,dz:=0} else {U (ab (!b) 2) (ab (!b) 3) with depQ:=8,dz:=0} else if t<V (d-1) then U (ab (!b) 3) (ab (!b) 3) else if (!b) then {U (ab (!b) 3) (ab (!!b) 0) with relQ:=true} else {U (ab (!b) 3) (ab (!!b) 0) with relP:=true})=if t=H d then 6 else if t=Y d then 7 else if t=M d then 8 else 0:=by
         by_cases L:t<H d
         . simp only[L,↓reduceIte,show t≠H d by omega,show t≠Y d by omega,show t≠M d by omega];cases b<;>rfl
         . by_cases J:t=H d
           . simp only[J,show¬H d<H d by omega,↓reduceIte];cases b<;>rfl
           . by_cases Z:t<Y d
             . simp only[L,J,Z,↓reduceIte,show t≠Y d by omega,show t≠M d by omega];cases b<;>rfl
             . by_cases R:t=Y d
               . simp only[R,show¬Y d<H d by omega,show Y d≠H d by omega,show¬Y d<Y d by omega,↓reduceIte];cases b<;>rfl
               . by_cases ad:t<M d
                 . simp only[L,J,Z,R,ad,↓reduceIte,show t≠M d by omega];cases b<;>rfl
                 . by_cases c6:t=M d
                   . simp only[c6,show¬M d<H d by omega,show M d≠H d by omega,show¬M d<Y d by omega,show M d≠Y d by omega,show¬M d<M d by omega,↓reduceIte];cases b<;>rfl
                   . simp only[L,J,Z,R,ad,c6,↓reduceIte]
                     by_cases c7:t<V (d-1)
                     . simp only[c7,↓reduceIte];cases b<;>rfl
                     . simp only[c7,↓reduceIte];cases b<;>rfl
        simp only[aC];rw[an];rcases N with rfl|rfl|rfl<;>dsimp only[bR]
        . simp only[↓reduceIte]
          by_cases w:t=H d
          . simp only[w,↓reduceIte]
          . by_cases y:t=Y d
            . simp only[y,show Y d≠H d by omega,↓reduceIte,show (7:ℕ)≠6 by omega]
            . by_cases q:t=M d
              . simp only[q,show M d≠H d by omega,show M d≠Y d by omega,↓reduceIte,show (8:ℕ)≠6 by omega]
              . simp only[w,y,q,↓reduceIte,show (0:ℕ)≠6 by omega]
        . simp only[show (7:ℕ)≠6 by omega,↓reduceIte]
          by_cases w:t=H d
          . simp only[w,show H d≠Y d by omega,↓reduceIte,show (6:ℕ)≠7 by omega]
          . by_cases y:t=Y d
            . simp only[y,show Y d≠H d by omega,↓reduceIte]
            . by_cases q:t=M d
              . simp only[q,show M d≠H d by omega,show M d≠Y d by omega,↓reduceIte,show (8:ℕ)≠7 by omega]
              . simp only[w,y,q,↓reduceIte,show (0:ℕ)≠7 by omega]
        . simp only[show (8:ℕ)≠6 by omega,show (8:ℕ)≠7 by omega,↓reduceIte]
          by_cases w:t=H d
          . simp only[w,show H d≠M d by omega,↓reduceIte,show (6:ℕ)≠8 by omega]
          . by_cases y:t=Y d
            . simp only[y,show Y d≠H d by omega,show Y d≠M d by omega,↓reduceIte,show (7:ℕ)≠8 by omega]
            . by_cases q:t=M d
              . simp only[q,show M d≠H d by omega,show M d≠Y d by omega,↓reduceIte]
              . simp only[w,y,q,↓reduceIte,show (0:ℕ)≠8 by omega]
       rw[ax,aQ d]
       . intro i F ai;simp only[bg,al] at F;exact af (bA i ai F.2 aj)
       . intro h;simp only[bg,al,not_and] at h;exact absurd aj (h (by omega))
     . have ax:bq b (cX d t)=0:=by
        dsimp only[cX]
        have aC:decide (d%2=0)=b:=by
         cases b
         . dsimp[D] at aj;simp only[fg];omega
         . dsimp[D] at aj;simp only[bd];omega
        simp only[aC]
        by_cases L:t<H d
        . simp only[L,↓reduceIte];cases b<;>simp[bq,U]
        . simp only[L,↓reduceIte]
          by_cases J:t=H d
          . simp only[J,↓reduceIte];cases b<;>simp[bq,U]
          . simp only[J,↓reduceIte]
            by_cases Z:t<Y d
            . simp only[Z,↓reduceIte];cases b<;>simp[bq,U]
            . simp only[Z,↓reduceIte]
              by_cases R:t=Y d
              . simp only[R,↓reduceIte];cases b<;>simp[bq,U]
              . simp only[R,↓reduceIte]
                by_cases ad:t<M d
                . simp only[ad,↓reduceIte];cases b<;>simp[bq,U]
                . simp only[ad,↓reduceIte]
                  by_cases c6:t=M d
                  . simp only[c6,↓reduceIte];cases b<;>simp[bq,U]
                  . simp only[c6,↓reduceIte]
                    by_cases c7:t<V (d-1)
                    . simp only[c7,↓reduceIte];cases b<;>simp[bq,U]
                    . simp only[c7,↓reduceIte];cases b<;>simp[bq,U]
       rw[ax];simp only[show (0:ℕ)≠o by omega,↓reduceIte];symm;apply aF;intro i F;simp only[bg,al] at F;by_contra a5;have aI:t=bR o i:=by by_contra ai;exact a5 (af ai)
       have be:i<d\/d< i:=by rcases ee (by omega:i≠d) with h|h;exact Or.inl h;exact Or.inr h
       have a2:ag d<=bR o i:=W aa.2.2.1 (iT aI);have bw:bR o i<=V (d-1):=W (iT aI.symm) aa.2.2.2;rcases be with av|a0
       . have aB:bR o i<ag d:=by
          by_cases I:d=1
          . have:i=0:=by omega
            subst this;simp[ag,I];rcases N with rfl|rfl|rfl<;>simp[bR,H,Y,M]
          . by_cases ao:i=0
            . subst ao
              have a7:bR o 0<=7:=by
               rcases N with rfl|rfl|rfl<;>simp[bR,H,Y,M]
              have bB:8<=ag d:=by
               have:=ci (by omega:1<=1) aa.1;rwa[show ag 1=8 from rfl] at this
              omega
            . have bb:=c1 i (by omega)
              have a9:=aG i
              have bn:V (i-1)<=V (d-2):=by
               by_cases ap:i-1=d-2
               . rw[ap]
               . exact ch (ba (show i-1<d-2 by omega))
              simp[ag,I];omega
         omega
       . have:=au i;have:=c0 i (by omega)
         have bj:ag (d+1)=V (d-1)+1:=by
          simp[ag,show d+1≠1 by omega,show d≠0 by omega]
         have:=ci (by omega:1<=d+1) (by omega:d+1<=i);omega
   . rw[c9 bs az]
     have aN:∀i < g,t≠bR o i:=λi F=>by
      have aB:bR o i<ag g:=by
       have aR:ag g=if g=1 then 8 else V (g-2)+1:=rfl
       by_cases I:g=1
       . have:i=0:=(by omega);subst this;rw[aR,ay I]
         rcases N with rfl|rfl|rfl<;>simp[bR,H,Y,M]
       . simp only[I,↓reduceIte] at aR
         by_cases ao:i=0
         . subst ao
           have a7:bR o 0<=7:=by
            rcases N with rfl|rfl|rfl<;>simp[bR,H,Y,M]
           have bB:8<=ag g:=by
            have:=ci (by omega:1<=1) az;rwa[show ag 1=8 from rfl] at this
           omega
         . have bb:=c1 i (by omega)
           have a9:=aG i
           have bn:V (i-1)<=V (g-2):=by
            by_cases ap:i-1=g-2
            . rw[ap]
            . exact ch (ba (show i-1<g-2 by omega))
           omega
      omega
     let k:=decide (g%2=0);let Q:=!k;let ar:=bf ae Q n;let t_ws:=V (g-1)+1-ar.length
     have a1:∀(m:Bool),
      let aD:=bf ae (!m) n;let aA:=V (g-1)+1-aD.length
      let e:=(if t<H g then U (ab m 0) (ab m 0)
       else if t=H g then if m then {U (ab m 0) (ab m 1) with depP:=6,dz:=3} else {U (ab m 0) (ab m 1) with depQ:=6,dz:=3}
       else if t<Y g then {U (ab m 1) (ab m 1) with dz:=3}
       else if t=Y g then if m then {U (ab m 1) (ab m 2) with depP:=7,dz:=-4} else {U (ab m 1) (ab m 2) with depQ:=7,dz:=-4}
       else if t<M g then {U (ab m 2) (ab m 2) with dz:=-4}
       else if t=M g then if m then {U (ab m 2) (ab m 3) with depP:=8,dz:=0} else {U (ab m 2) (ab m 3) with depQ:=8,dz:=0}
       else if t<aA then U (ab m 3) (ab m 3)
       else if aK:t-aA<aD.length then aD[t-aA]'aK
       else if t<V g then U (aJ (!m)) (aJ (!m))
       else if (!m) then {U (aJ (!m)) 0 with relQ:=true}
       else {U (aJ (!m)) 0 with relP:=true})
      bq (!m) e=(if t=H g then 6 else if t=Y g then 7 else if t=M g then 8 else 0)/\
      bq m e=0:=by
      intro m;have⟨hbN,hcN,_⟩:=aY g;have a4:=aO g 2 (by norm_num);dsimp only
      by_cases L:t<H g
      . simp only[L,↓reduceIte,show t≠H g by omega,show t≠Y g by omega,show t≠M g by omega]
        cases m<;>exact⟨rfl,rfl⟩
      . by_cases J:t=H g
        . simp only[J,show¬H g<H g by omega,↓reduceIte];cases m<;>exact⟨rfl,rfl⟩
        . by_cases Z:t<Y g
          . simp only[L,J,Z,↓reduceIte,show t≠Y g by omega,show t≠M g by omega]
            cases m<;>exact⟨rfl,rfl⟩
          . by_cases R:t=Y g
            . simp only[R,show¬Y g<H g by omega,show Y g≠H g by omega,show¬Y g<Y g by omega,↓reduceIte]
              cases m<;>exact⟨rfl,rfl⟩
            . by_cases ad:t<M g
              . simp only[L,J,Z,R,ad,↓reduceIte,show t≠M g by omega]
                cases m<;>exact⟨rfl,rfl⟩
              . by_cases c6:t=M g
                . simp only[c6,show¬M g<H g by omega,show M g≠H g by omega,show¬M g<Y g by omega,show M g≠Y g by omega,show¬M g<M g by omega,↓reduceIte]
                  cases m<;>exact⟨rfl,rfl⟩
                . simp only[L,J,Z,R,ad,c6,↓reduceIte]
                  by_cases c7:t<V (g-1)+1-(bf ae (!m) n).length
                  . simp only[c7,↓reduceIte];cases m<;>exact⟨rfl,rfl⟩
                  . simp only[c7,↓reduceIte]
                    by_cases c8:t-(V (g-1)+1-(bf ae (!m) n).length)<(bf ae (!m) n).length
                    . simp only[c8,↓reduceDIte]
                      have an:=(eC aX (!m) n).2.2.2.2.2.1 _ c8
                      cases m
                      . exact⟨by dsimp[bq];exact an.2,by dsimp[bq];exact an.1⟩
                      . exact⟨by dsimp[bq];exact an.1,by dsimp[bq];exact an.2⟩
                    . simp only[c8,↓reduceDIte]
                      by_cases aW:t<V g
                      . simp only[aW,↓reduceIte];cases m<;>exact⟨rfl,rfl⟩
                      . simp only[aW,↓reduceIte];cases m<;>exact⟨rfl,rfl⟩
     have aH:=a1 k
     by_cases am:g%2=D
     . have aE:k=!b:=by
        cases b
        . dsimp[k,D] at am ⊢;simp only[fV,bd];exact am
        . dsimp[k,D] at am ⊢;simp only[gP,fg];omega
       have aV:b=!k:=by rw[aE];simp
       rw[aV,aH.1];have⟨hbN,hcN,_⟩:=aY g;have a4:=aO g 2 (by norm_num)
       have aZ:(if (if t=H g then 6 else if t=Y g then 7 else if t=M g then 8 else 0)=o then (1:ℕ) else 0)=if t=bR o g then 1 else 0:=by
        rcases N with rfl|rfl|rfl<;>dsimp only[bR]
        . simp only[↓reduceIte]
          by_cases w:t=H g
          . simp only[w,↓reduceIte]
          . by_cases y:t=Y g
            . simp only[y,show Y g≠H g by omega,↓reduceIte,show (7:ℕ)≠6 by omega]
            . by_cases q:t=M g
              . simp only[q,show M g≠H g by omega,show M g≠Y g by omega,↓reduceIte,show (8:ℕ)≠6 by omega]
              . simp only[w,y,q,↓reduceIte,show (0:ℕ)≠6 by omega]
        . simp only[show (7:ℕ)≠6 by omega,↓reduceIte]
          by_cases w:t=H g
          . simp only[w,show H g≠Y g by omega,↓reduceIte,show (6:ℕ)≠7 by omega]
          . by_cases y:t=Y g
            . simp only[y,show Y g≠H g by omega,↓reduceIte]
            . by_cases q:t=M g
              . simp only[q,show M g≠H g by omega,show M g≠Y g by omega,↓reduceIte,show (8:ℕ)≠7 by omega]
              . simp only[w,y,q,↓reduceIte,show (0:ℕ)≠7 by omega]
        . simp only[show (8:ℕ)≠6 by omega,show (8:ℕ)≠7 by omega,↓reduceIte]
          by_cases w:t=H g
          . simp only[w,show H g≠M g by omega,↓reduceIte,show (6:ℕ)≠8 by omega]
          . by_cases y:t=Y g
            . simp only[y,show Y g≠H g by omega,show Y g≠M g by omega,↓reduceIte,show (7:ℕ)≠8 by omega]
            . by_cases q:t=M g
              . simp only[q,show M g≠H g by omega,show M g≠Y g by omega,↓reduceIte]
              . simp only[w,y,q,↓reduceIte,show (0:ℕ)≠8 by omega]
       rw[aZ,aQ g]
       . intro i F ai;simp only[bg,al] at F;exact af (aN i (by omega))
       . intro h;rw[<-aV] at h;exact absurd (bg.mpr ⟨al.mpr (kz g),am⟩) h
     . have aE:k=b:=by
        cases b
        . dsimp[k,D] at am ⊢;simp only[fg];omega
        . dsimp[k,D] at am ⊢;simp only[bd];omega
       have bE:bq b (if t<H g then U (ab k 0) (ab k 0) else if t=H g then if k then {U (ab k 0) (ab k 1) with depP:=6,dz:=3} else {U (ab k 0) (ab k 1) with depQ:=6,dz:=3} else if t<Y g then {U (ab k 1) (ab k 1) with dz:=3} else if t=Y g then if k then {U (ab k 1) (ab k 2) with depP:=7,dz:=-4} else {U (ab k 1) (ab k 2) with depQ:=7,dz:=-4} else if t<M g then {U (ab k 2) (ab k 2) with dz:=-4} else if t=M g then if k then {U (ab k 2) (ab k 3) with depP:=8,dz:=0} else {U (ab k 2) (ab k 3) with depQ:=8,dz:=0} else if t<t_ws then U (ab k 3) (ab k 3) else if aK:t-t_ws<ar.length then ar[t-t_ws]'aK else if t<V g then U (aJ Q) (aJ Q) else if Q then {U (aJ Q) 0 with relQ:=true} else {U (aJ Q) 0 with relP:=true})=0:=by
        rw[<-aE];exact aH.2
       have bi:(0:ℕ)≠o:=by
        rcases N with rfl|rfl|rfl<;>decide
       have bm:(if bq b (if t<H g then U (ab k 0) (ab k 0) else if t=H g then if k then {U (ab k 0) (ab k 1) with depP:=6,dz:=3} else {U (ab k 0) (ab k 1) with depQ:=6,dz:=3} else if t<Y g then {U (ab k 1) (ab k 1) with dz:=3} else if t=Y g then if k then {U (ab k 1) (ab k 2) with depP:=7,dz:=-4} else {U (ab k 1) (ab k 2) with depQ:=7,dz:=-4} else if t<M g then {U (ab k 2) (ab k 2) with dz:=-4} else if t=M g then if k then {U (ab k 2) (ab k 3) with depP:=8,dz:=0} else {U (ab k 2) (ab k 3) with depQ:=8,dz:=0} else if t<t_ws then U (ab k 3) (ab k 3) else if aK:t-t_ws<ar.length then ar[t-t_ws]'aK else if t<V g then U (aJ Q) (aJ Q) else if Q then {U (aJ Q) 0 with relQ:=true} else {U (aJ Q) 0 with relP:=true})=o then (1:ℕ) else 0)=0:=by
        rw[bE,af bi]
       rw[bm];symm;apply aF;intro i F
       have bo:i<g+1/\i%2=D:=by
        have:=bg.mp F;exact⟨al.mp this.1,this.2⟩
       have bG:i≠g:=λh=>am (h ▸ bo.2);exact af (aN i (by omega))
lemma hm {k aa:ℕ} {n:ℕ->ℕ} (aF:1<=aa) (ae:1<=k) (b:Bool) {t:ℕ} (aL:t<V k+1) (aR:M k+1<=V (k-1)+1-(bf aa (!decide (k%2=0)) n).length):
 bM b (bC k aa n t)=true->∃i∈(C (k+1)).filter (.%2=if b then 1 else 0),t=V i:=by
 let aU:=if b then 1 else 0
 have ax:8<=t->(∃i,1<=i/\i<k/\ag i<=t/\t<=V (i-1))\/ag k<=t:=by
  intro aS
  by_cases aE:t<ag k
  . left
    have av:∀q,1<=q->q<=k->t<ag q->∃i,1<=i/\i<q/\ag i<=t/\t<=V (i-1):=by
     intro q aQ aP aA;induction q with
     | zero=>omega
     | succ q ihm=>
      by_cases ap:q=0
      . subst ap;simp[ag] at aA;omega
      . by_cases az:t<ag q
        . rcases ihm (by omega) (by omega) az with⟨i,a,b',c,aH⟩;exact⟨i,a,by omega,c,aH⟩
        . refine⟨q,by omega,by omega,by omega,?_⟩
          have:ag (q+1)=V (q-1)+1:=by simp[ag,show q+1≠1 by omega,ap]
          omega
    exact av k ae le_rfl aE
  . right;omega
 intro d
 by_cases aD:t<8
 . dsimp[bC] at d;simp only[aD,↓reduceIte] at d
   cases b<;>interval_cases t<;>simp[bM,U] at d
 . rcases ax (by omega) with an|aG
   . let o:=bv an
     have D:=bJ an;rw[eL D.1 D.2.1 D.2.2.1 D.2.2.2] at d
     have aC:∀(g:Bool),bM b (if t<H o then U (ab g 0) (ab g 0) else if t=H o then if g then {U (ab g 0) (ab g 1) with depP:=6,dz:=3} else {U (ab g 0) (ab g 1) with depQ:=6,dz:=3} else if t<Y o then {U (ab g 1) (ab g 1) with dz:=3} else if t=Y o then if g then {U (ab g 1) (ab g 2) with depP:=7,dz:=-4} else {U (ab g 1) (ab g 2) with depQ:=7,dz:=-4} else if t<M o then {U (ab g 2) (ab g 2) with dz:=-4} else if t=M o then if g then {U (ab g 2) (ab g 3) with depP:=8,dz:=0} else {U (ab g 2) (ab g 3) with depQ:=8,dz:=0} else if t<V (o-1) then U (ab g 3) (ab g 3) else if g then {U (ab g 3) (ab (!g) 0) with relQ:=true} else {U (ab g 3) (ab (!g) 0) with relP:=true})=true->t=V (o-1)/\b=g:=by
      intro g m
      by_cases Q:t<H o
      . simp only[Q,↓reduceIte] at m;cases b<;>cases m
      . simp only[Q,↓reduceIte] at m
        by_cases L:t=H o
        . simp only[L,↓reduceIte] at m;cases g<;>cases b<;>cases m
        . simp only[L,↓reduceIte] at m
          by_cases Z:t<Y o
          . simp only[Z,↓reduceIte] at m;cases b<;>cases m
          . simp only[Z,↓reduceIte] at m
            by_cases F:t=Y o
            . simp only[F,↓reduceIte] at m;cases g<;>cases b<;>cases m
            . simp only[F,↓reduceIte] at m
              by_cases J:t<M o
              . simp only[J,↓reduceIte] at m;cases b<;>cases m
              . simp only[J,↓reduceIte] at m
                by_cases c6:t=M o
                . simp only[c6,↓reduceIte] at m;cases g<;>cases b<;>cases m
                . simp only[c6,↓reduceIte] at m
                  by_cases c7:t<V (o-1)
                  . simp only[c7,↓reduceIte] at m;cases b<;>cases m
                  . simp only[c7,↓reduceIte] at m
                    have aO:t<=V (o-1):=D.2.2.2;refine⟨by omega,?_⟩
                    cases g<;>cases b<;>first|rfl|cases m
     have⟨hteq,E⟩:=aC (decide (o%2=0)) d;refine⟨o-1,?_,hteq⟩;simp only[bg,al];refine⟨by have:=D.2.1;omega,?_⟩;have aK:1<=o:=D.1
     cases b
     . rw[eq_comm,fg] at E;change (o-1)%2=0;omega
     . rw[eq_comm,bd] at E;change (o-1)%2=1;omega
   . rw[c9 aG ae] at d
     dsimp only at d;set y:=decide (k%2=0);set w:=!y;set R:=bf aa w n;set t_ws:=V (k-1)+1-R.length;have aT:1<=R.length:=by rw[f6];omega
     have aN:t_ws+R.length=V (k-1)+1:=by
      have:=c1 k ae;omega
     by_cases Q:t<H k
     . simp only[Q,↓reduceIte] at d;cases b<;>simp[bM,U] at d
     . simp only[Q,↓reduceIte] at d
       by_cases L:t=H k
       . simp only[L,↓reduceIte] at d;cases b<;>cases N:y<;>simp[N,bM,U] at d
       . simp only[L,↓reduceIte] at d
         by_cases Z:t<Y k
         . simp only[Z,↓reduceIte] at d;cases b<;>simp[bM,U] at d
         . simp only[Z,↓reduceIte] at d
           by_cases F:t=Y k
           . simp only[F,↓reduceIte] at d;cases b<;>cases N:y<;>simp[N,bM,U] at d
           . simp only[F,↓reduceIte] at d
             by_cases J:t<M k
             . simp only[J,↓reduceIte] at d;cases b<;>simp[bM,U] at d
             . simp only[J,↓reduceIte] at d
               by_cases c6:t=M k
               . simp only[c6,↓reduceIte] at d;cases b<;>cases N:y<;>simp[N,bM,U] at d
               . simp only[c6,↓reduceIte] at d
                 by_cases c7:t<t_ws
                 . simp only[c7,↓reduceIte] at d;cases b<;>simp[bM,U] at d
                 . simp only[c7,↓reduceIte] at d
                   by_cases c8:t-t_ws<R.length
                   . simp only[c8,↓reduceDIte] at d
                     have am:=eC aF w n;have au:=am.2.2.2.2.2.2.1 (t-t_ws) c8;have aB:=am.2.2.2.2.2.2.2 (t-t_ws) c8
                     by_cases E:b=w
                     . rw[E,aB] at d;cases d
                     . have ai:b=!w:=by
                        cases b<;>cases ao:w
                        . exfalso;exact E ao.symm
                        . rfl
                        . rfl
                        . exfalso;exact E ao.symm
                       rw[ai,au,bd] at d;refine⟨k-1,?_,by have:t-t_ws=R.length-1:=d;omega⟩;simp only[bg,al];refine⟨by omega,?_⟩
                       by_cases I:k%2=0
                       . have aj:w=false:=by simp[w,y,I]
                         have aI:b=true:=by simp[ai,aj]
                         simp[aI];omega
                       . have ad:w=true:=by simp[w,y,I]
                         have aJ:b=false:=by simp[ai,ad]
                         simp[aJ];omega
                   . simp only[c8,↓reduceDIte] at d
                     by_cases ar:t<V k
                     . simp only[ar,↓reduceIte] at d;cases b<;>simp[bM,U] at d
                     . simp only[ar,↓reduceIte] at d
                       refine⟨k,?_,by omega⟩;simp only[bg,al];refine⟨by omega,?_⟩
                       by_cases I:k%2=0
                       . have aj:w=false:=by simp[w,y,I]
                         cases b<;>simp[aj,bM,U] at d ⊢;omega
                       . have ad:w=true:=by simp[w,y,I]
                         cases b<;>simp[ad,bM,U] at d ⊢;omega
lemma jv (a b:ℤ) (d g:ℕ) (o:g<=d):
 |∑ j∈C g,(b*(j:ℤ)+(a-b))|<=
  (|a|+|b|)*(2*(d:ℤ)^2+2*(d:ℤ)):=by
 refine W (fB _ _) ?_;have m:0<=|a|:=e4 a;have k:0<=|b|:=e4 b;have y:(0:ℤ)<=d:=aX d
 have D:∀j∈C g,|b*(j:ℤ)+(a-b)|<=(|a|+|b|)*((d:ℤ)+1):=λj w=>by
  have q:(j:ℤ)<=d:=by exact_mod_cast W (ch (al.mp w)) o
  have F:=gh (b*(j:ℤ)) (a-b);have J:=abs_sub a b;have I:|b*(j:ℤ)|=|b| *(j:ℤ):=by rw[js,ct (aX (α:=ℤ) j)]
  have E:|b| *(j:ℤ)<=|b| *(d:ℤ):=cD q k;have H:0<=|a| *(d:ℤ):=dm m y;linarith
 calc ∑ j∈C g,_<=∑ _j∈C g,((|a|+|b|)*((d:ℤ)+1)):=cx D
 _=(g:ℤ)*((|a|+|b|)*((d:ℤ)+1)):=by simp[iq]
 _<=(d:ℤ)*((|a|+|b|)*((d:ℤ)+1)):=mul_le_mul_of_nonneg_right (by exact_mod_cast o) (dm (iG m k) (by linarith))
 _=(|a|+|b|)*((d:ℤ)^2+(d:ℤ)):=by ring
 _<=(|a|+|b|)*(2*(d:ℤ)^2+2*(d:ℤ)):=cD (by linarith [jb (d:ℤ)]) (iG m k)
lemma jw (a b:ℤ) (d r:ℕ) (o:r<=d):
 |∑ j∈C d,(b*(j:ℤ)+(a-b))|+|b*(d:ℤ)|+
 |∑ j∈C r,b*((d-j:ℕ):ℤ)|<=
  (|a|+|b|)*(2*(d:ℤ)^2+2*(d:ℤ)):=by
 have m:0<=|a|:=e4 a;have k:0<=|b|:=e4 b;have g:(0:ℤ)<=d:=aX d
 have H:|∑ j∈C d,(b*(j:ℤ)+(a-b))|<=(|a|+|b|)*((d:ℤ)^2+(d:ℤ)):=by
  refine W (fB _ _) ?_
  calc ∑ j∈C d,_<=∑ _j∈C d,((|a|+|b|)*((d:ℤ)+1)):=cx λj y=>by
        have w:(j:ℤ)<=d:=by exact_mod_cast ch (al.mp y)
        have D:=gh (b*(j:ℤ)) (a-b);have J:=abs_sub a b;have M:|b*(j:ℤ)|=|b| *(j:ℤ):=by rw[js,ct (aX (α:=ℤ) j)]
        have L:|b| *(j:ℤ)<=|b| *(d:ℤ):=cD w k;have q:0<=|a| *(d:ℤ):=dm m g;linarith
  _=(|a|+|b|)*((d:ℤ)^2+(d:ℤ)):=by simp[iq];ring
 have F:|b*(d:ℤ)|<=|b| *(d:ℤ):=by rw[js,ct g]
 have I:|∑ j∈C r,b*((d-j:ℕ):ℤ)|<=|b| *(d:ℤ)^2:=by
  refine W (fB _ _) ?_
  calc ∑ j∈C r,_<=∑ _j∈C r,(|b| *(d:ℤ)):=cx λj _=>by
        rw[js,ct (aX (α:=ℤ) (d-j))];exact cD (by exact_mod_cast ki d j) k
  _=(r:ℤ)*(|b| *(d:ℤ)):=by simp[iq]
  _<=(d:ℤ)*(|b| *(d:ℤ)):=mul_le_mul_of_nonneg_right (by exact_mod_cast o) (dm k g)
  _=|b| *(d:ℤ)^2:=by ring
 have E:0<=|a| *(d:ℤ)^2:=dm m (jb (d:ℤ));have q:0<=|a| *(d:ℤ):=dm m g;linarith
set_option maxHeartbeats 600000 in
lemma jW (d o:ℕ) (n:ℕ->ℕ) (aD:1<=o) (Q:1<=d) (aW:∀t,8<=t->(∃i,1<=i/\i<d/\ag i<=t/\t<=V (i-1))\/ag d<=t) (ad:∀i t,1<=i->i<d->ag i<=t->t<=V (i-1)->(bC d o n t).src=ab (decide (i%2=0)) (if t<=H i then 0 else if t<=Y i then 1 else if t<=M i then 2 else 3)/\(bC d o n t).dst=if t<V (i-1) then ab (decide (i%2=0)) (if t<H i then 0 else if t<Y i then 1 else if t<M i then 2 else 3) else ab (!decide (i%2=0)) 0):
 let F:=decide (d%2=0);let N:=!F;let I:=bf o N n;let t_ws:=V (d-1)+1-I.length;let T_pass:=V d+1;let D:ℕ->ed:=bC d o n
 M d+1<=t_ws->
 t_ws+I.length=V (d-1)+1->
 I.length=1+∑ i∈C o,(2*n i+2)->
 ∀t < T_pass,(D t).dst=(if t+1<T_pass then (D (t+1)).src else 0):=by
 intro F N I t_ws T_pass D a5 a1 aT;intro t bb
 by_cases bm:t<7
 . have y:t+1<T_pass:=by dsimp[T_pass,V];have:=aO d 2 (by norm_num);omega
   simp only[y,↓reduceIte,D,bC,show t<8 by omega,show t+1<8 by omega]
   interval_cases t<;>simp[U]
 . by_cases a4:t=7
   . subst a4
     have y:8<T_pass:=by dsimp[T_pass,V];have:=aO d 2 (by norm_num);omega
     simp only[y,↓reduceIte];have a3:(D 7).dst=ab false 0:=by dsimp[D,bC];simp[U]
     rw[a3]
     by_cases aj:d=1
     . have bn:ag d=8:=by simp[ag,aj]
       rw[show D 8=bC d o n 8 from rfl,c9 (by omega) Q];have a9:8<H d:=by simp[aj,H]
       dsimp only;rw[ay a9];simp[aj,U]
     . have a7:1<d:=by omega
       have aX:8<=V 0:=by simp[V]
       have:=(ad 1 8 le_rfl a7 (by simp[ag]) aX).1;rw[this];simp[show 8<=H 1 by simp[H]]
   . rcases aW t (by omega) with aC|a6
     . let i:=bv aC
       have L:1<=i/\i<d/\ag i<=t/\t<=V (i-1):=bJ aC
       have y:t+1<T_pass:=by
        have:=ba (show i-1<d by omega);dsimp[T_pass];omega
       simp only[y,↓reduceIte];have bc:=(ad i t L.1 L.2.1 L.2.2.1 L.2.2.2).2;rw[bc]
       by_cases aH:t<V (i-1)
       . simp only[aH,↓reduceIte]
         rw[(ad i (t+1) L.1 L.2.1 (by omega) (by omega)).1]
         have aB:(if t<H i then 0 else if t<Y i then 1 else if t<M i then 2 else 3)=(if t+1<=H i then 0 else if t+1<=Y i then 1 else if t+1<=M i then 2 else 3):=by
          by_cases q:t<H i
          . simp[q,show t+1<=H i by omega]
          . by_cases w:t<Y i
            . simp[q,w,show¬t+1<=H i by omega,show t+1<=Y i by omega]
            . by_cases E:t<M i
              . simp[q,w,E,show¬t+1<=H i by omega,show¬t+1<=Y i by omega,show t+1<=M i by omega]
              . simp[q,w,E,show¬t+1<=H i by omega,show¬t+1<=Y i by omega,show¬t+1<=M i by omega]
         rw[aB]
       . have bh:t=V (i-1):=by omega
         simp only[aH,↓reduceIte]
         have a0:ag (i+1)=t+1:=by
          have bi:ag (i+1)=V (i-1)+1:=by simp[ag,show i+1≠1 by omega,show i≠0 by omega]
          omega
         by_cases aZ:i+1<d
         . have aN:t+1<=V i:=by
            have:=(aY (i-1)).2.2.2.2.2.1;have:=ba (show i-1< i by omega);omega
           rw[(ad (i+1) (t+1) (by omega) aZ (by omega) aN).1]
           have am:decide ((i+1)%2=0)=!decide (i%2=0):=by
            by_cases h:i%2=0<;>simp[h,show (i+1)%2=0 ↔ i%2≠0 by omega]
           have ao:t+1<=H (i+1):=by
            have:=c0 (i+1) (by omega);omega
           simp[am,ao]
         . have az:i+1=d:=by omega
           rw[show D (t+1)=bC d o n (t+1) from rfl,c9 (by rw[<-az,a0]) Q]
           have ao:t+1<H d:=by
            have:=(aY (i-1)).2.2.2.2.2.1;rw[show i-1+2=d by omega] at this;omega
           have am:decide (d%2=0)=!decide (i%2=0):=by
            rw[<-az];by_cases h:i%2=0<;>simp[h,show (i+1)%2=0 ↔ i%2≠0 by omega]
           dsimp only;rw[ay ao,am];rfl
     . have aE:=eC aD N n
       have bg:(I[I.length-1]'(by omega)).dst=aJ N:=aE.2.1;have bl:(I[0]'(by omega)).src=ab F 3:=by simpa[N] using aE.1
       have⟨hb,hc,hr,_⟩:=aY d;have:=aO d 2 (by norm_num);have bk:=c1 d Q
       let ap:ℕ->ℕ:=λr=>
        if r<=H d then ab F 0
        else if r<=Y d then ab F 1
        else if r<=M d then ab F 2
        else if r<t_ws then ab F 3
        else if ae:r-t_ws<I.length then (I[r-t_ws]'ae).src
        else aJ N
       have aS:∀(g:Bool) (r:ℕ),
        let m:=bf o (!g) n;let k:=V (d-1)+1-m.length
        (if r<H d then U (ab g 0) (ab g 0) else if r=H d then if g then {U (ab g 0) (ab g 1) with depP:=6,dz:=3} else {U (ab g 0) (ab g 1) with depQ:=6,dz:=3} else if r<Y d then {U (ab g 1) (ab g 1) with dz:=3} else if r=Y d then if g then {U (ab g 1) (ab g 2) with depP:=7,dz:=-4} else {U (ab g 1) (ab g 2) with depQ:=7,dz:=-4} else if r<M d then {U (ab g 2) (ab g 2) with dz:=-4} else if r=M d then if g then {U (ab g 2) (ab g 3) with depP:=8,dz:=0} else {U (ab g 2) (ab g 3) with depQ:=8,dz:=0} else if r<k then U (ab g 3) (ab g 3) else if ae:r-k< m.length then m[r-k]'ae else if r<V d then U (aJ (!g)) (aJ (!g)) else if (!g) then {U (aJ (!g)) 0 with relQ:=true} else {U (aJ (!g)) 0 with relP:=true}).src=
        (if r<=H d then ab g 0 else if r<=Y d then ab g 1 else if r<=M d then ab g 2 else if r<k then ab g 3 else if ae:r-k< m.length then (m[r-k]'ae).src else aJ (!g)):=by
        intro g r;dsimp only
        by_cases q:r<H d
        . simp only[q,show r<=H d by omega,↓reduceIte];rfl
        . by_cases w:r=H d
          . simp only[w,show¬H d<H d by omega,le_rfl,↓reduceIte];cases g<;>simp only[aK,↓reduceIte]<;>rfl
          . by_cases E:r<Y d
            . simp only[q,w,E,show¬r<=H d by omega,show r<=Y d by omega,↓reduceIte];rfl
            . by_cases J:r=Y d
              . simp only[J,show¬Y d<H d by omega,show Y d≠H d by omega,show¬Y d<Y d by omega,show¬Y d<=H d by omega,le_rfl,↓reduceIte];cases g<;>simp only[aK,↓reduceIte]<;>rfl
              . by_cases Z:r<M d
                . simp only[q,w,E,J,Z,show¬r<=H d by omega,show¬r<=Y d by omega,show r<=M d by omega,↓reduceIte];rfl
                . by_cases c6:r=M d
                  . simp only[c6,show¬M d<H d by omega,show M d≠H d by omega,show¬M d<Y d by omega,show M d≠Y d by omega,show¬M d<M d by omega,show¬M d<=H d by omega,show¬M d<=Y d by omega,le_rfl,↓reduceIte];cases g<;>simp only[aK,↓reduceIte]<;>rfl
                  . simp only[q,w,E,J,Z,c6,show¬r<=H d by omega,show¬r<=Y d by omega,show¬r<=M d by omega,↓reduceIte]
                    by_cases c7:r<V (d-1)+1-(bf o (!g) n).length
                    . simp only[c7,↓reduceIte];rfl
                    . simp only[c7,↓reduceIte]
                      by_cases c8:r-(V (d-1)+1-(bf o (!g) n).length)<(bf o (!g) n).length
                      . simp only[c8,↓reduceDIte]
                      . simp only[c8,↓reduceDIte]
                        by_cases aa:r<V d
                        . simp only[aa,↓reduceIte];rfl
                        . simp only[aa,↓reduceIte];cases g<;>simp only[fV,gP,aK,↓reduceIte]<;>rfl
       have a2:∀(g:Bool) (r:ℕ),ag d<=r->r<T_pass->
        let m:=bf o (!g) n;let k:=V (d-1)+1-m.length
        M d+1<=k->k+m.length=V (d-1)+1->1<=m.length->
        (if r<H d then U (ab g 0) (ab g 0) else if r=H d then if g then {U (ab g 0) (ab g 1) with depP:=6,dz:=3} else {U (ab g 0) (ab g 1) with depQ:=6,dz:=3} else if r<Y d then {U (ab g 1) (ab g 1) with dz:=3} else if r=Y d then if g then {U (ab g 1) (ab g 2) with depP:=7,dz:=-4} else {U (ab g 1) (ab g 2) with depQ:=7,dz:=-4} else if r<M d then {U (ab g 2) (ab g 2) with dz:=-4} else if r=M d then if g then {U (ab g 2) (ab g 3) with depP:=8,dz:=0} else {U (ab g 2) (ab g 3) with depQ:=8,dz:=0} else if r<k then U (ab g 3) (ab g 3) else if ae:r-k< m.length then m[r-k]'ae else if r<V d then U (aJ (!g)) (aJ (!g)) else if (!g) then {U (aJ (!g)) 0 with relQ:=true} else {U (aJ (!g)) 0 with relP:=true}).dst=
        (if r+1<T_pass then (if r+1<=H d then ab g 0 else if r+1<=Y d then ab g 1 else if r+1<=M d then ab g 2 else if r+1<k then ab g 3 else if ae:r+1-k< m.length then (m[r+1-k]'ae).src else aJ (!g)) else 0):=by
        intro g r _ aF m k bj be ax;have ar:=eC aD (!g) n;have aI:(m[0]'(kn kE ax)).src=ab g 3:=by simpa[m] using ar.1
        have aQ:(m[m.length-1]'(jc (kn kE ax) iU)).dst=aJ (!g):=ar.2.1
        by_cases q:r<H d
        . simp only[q,show r+1<T_pass by omega,show r+1<=H d by omega,↓reduceIte];rfl
        . by_cases w:r=H d
          . simp only[w,show¬H d<H d by omega,show H d+1<T_pass by omega,show¬H d+1<=H d by omega,show H d+1<=Y d by omega,↓reduceIte];cases g<;>simp only[aK,↓reduceIte]<;>rfl
          . by_cases E:r<Y d
            . simp only[q,w,E,show r+1<T_pass by omega,show¬r+1<=H d by omega,show r+1<=Y d by omega,↓reduceIte];rfl
            . by_cases J:r=Y d
              . simp only[J,show¬Y d<H d by omega,show Y d≠H d by omega,show¬Y d<Y d by omega,show Y d+1<T_pass by omega,show¬Y d+1<=H d by omega,show¬Y d+1<=Y d by omega,show Y d+1<=M d by omega,↓reduceIte];cases g<;>simp only[aK,↓reduceIte]<;>rfl
              . by_cases Z:r<M d
                . simp only[q,w,E,J,Z,show r+1<T_pass by omega,show¬r+1<=H d by omega,show¬r+1<=Y d by omega,show r+1<=M d by omega,↓reduceIte];rfl
                . by_cases c6:r=M d
                  . simp only[c6,show¬M d<H d by omega,show M d≠H d by omega,show¬M d<Y d by omega,show M d≠Y d by omega,show¬M d<M d by omega,show M d+1<T_pass by omega,show¬M d+1<=H d by omega,show¬M d+1<=Y d by omega,show¬M d+1<=M d by omega,↓reduceIte]
                    by_cases aG:M d+1<k
                    . rw[ay aG];cases g<;>simp only[aK,↓reduceIte]<;>rfl
                    . have R:M d+1-k=0:=by omega
                      have au:M d+1-k< m.length:=by omega
                      rw[af aG,aM au];have an:(m[M d+1-k]'au).src=ab g 3:=by simpa[R] using aI
                      rw[an];cases g<;>simp only[aK,↓reduceIte]<;>rfl
                  . simp only[q,w,E,J,Z,c6,↓reduceIte]
                    by_cases c7:r<k
                    . have aL:V (d-1)<V d:=ba (by omega)
                      have al:r+1<T_pass:=by dsimp[T_pass];omega
                      rw[ay c7,ay al,af (show¬r+1<=H d by omega),af (show¬r+1<=Y d by omega),af (show¬r+1<=M d by omega)]
                      by_cases aA:r+1<k
                      . rw[ay aA];rfl
                      . have R:r+1-k=0:=by omega
                        have au:r+1-k< m.length:=by omega
                        rw[af aA,aM au];have an:(m[r+1-k]'au).src=ab g 3:=by simpa[R] using aI
                        rw[an];rfl
                    . rw[af c7]
                      by_cases c8:r-k< m.length
                      . have aL:V (d-1)<V d:=ba (by omega)
                        have al:r+1<T_pass:=by dsimp[T_pass];omega
                        rw[aM c8,ay al,af (show¬r+1<=H d by omega),af (show¬r+1<=Y d by omega),af (show¬r+1<=M d by omega),af (show¬r+1<k by omega)]
                        by_cases av:r+1-k< m.length
                        . rw[aM av]
                          have aV:r-k+1< m.length:=by
                           rw[<-kA (cj c7)];exact av
                          have aR:=ar.2.2.1 (r-k) aV;have aB:r-k+1=r+1-k:=(kA (cj c7)).symm;exact aR.trans (by congr 1;congr 1)
                        . rw[fC av]
                          have R:r-k=m.length-1:=by omega
                          simpa[R] using aQ
                      . rw[fC c8]
                        by_cases aa:r<V d
                        . rw[ay aa,ay (show r+1<T_pass by omega),
                           af (show¬r+1<=H d by omega),af (show¬r+1<=Y d by omega),
                           af (show¬r+1<=M d by omega),af (show¬r+1<k by omega),
                           fC (show¬r+1-k< m.length by omega)];rfl
                        . rw[af aa,af (show¬r+1<T_pass by omega)]
                          cases g<;>simp only[fV,gP,aK,↓reduceIte]<;>rfl
       have aU:∀r,ag d<=r->r<T_pass->(D r).src=ap r:=λr ai _=>by
        change (bC d o n r).src=ap r;rw[c9 ai Q];exact aS F r
       have aP:∀r,ag d<=r->r<T_pass->(D r).dst=(if r+1<T_pass then ap (r+1) else 0):=λr ai aF=>by
        change (bC d o n r).dst=_;rw[c9 ai Q];exact a2 F r ai aF a5 a1 (by rw[aT];omega)
       rw[aP t a6 bb]
       by_cases y:t+1<T_pass
       . rw[ay y,ay y,aU (t+1) (by omega) y]
       . rw[af y,af y]
open Classical in
set_option maxHeartbeats 600000 in
lemma jK (g E:ℕ) (n:ℕ->ℕ) (aT:1<=E) (az:1<=g) (aW:∀t,8<=t->(∃i,1<=i/\i<g/\ag i<=t/\t<=V (i-1))\/ag g<=t):
 let T_pass:=V g+1;let ae:ℕ->ed:=bC g E n;let an:ℕ->ℤ:=λt=>Nat.rec 0 (λs aX=>aX+(ae s).dz) t
 ∀t ≤ T_pass,an t=if t<=8 then 0
   else if h:∃i,1<=i/\i<=g/\H i<t/\t<=M i then
    let i:=bv h
    if t<=Y i then 3*(t-H i:ℤ)
    else 12*(2^i:ℤ)-4*(t-Y i:ℤ)
   else 0:=by
 intro T_pass ae an
 have aa:∀a b,a<b->M a<H b:=λa b a1=>by
  have:=(aY a).2.2.2.1
  have a6:H (a+1)<=H b:=by
   dsimp[H];have:=am (n:=2) (by norm_num) (show a+1<=b by omega);omega
  omega
 have ar:∀i j t,1<=i->1<=j->H i<t->t<=M i->H j<t->t<=M j->i=j:=by
  intro i j t _ _ y aC bb a5;by_contra L;rcases ee L with l|Z
  . have:=aa i j l;omega
  . have:=aa j i Z;omega
 have aH:∀(d s:ℕ) (k:Bool),(if s<H d then U (ab k 0) (ab k 0) else if s=H d then if k then {U (ab k 0) (ab k 1) with depP:=6,dz:=3} else {U (ab k 0) (ab k 1) with depQ:=6,dz:=3} else if s<Y d then {U (ab k 1) (ab k 1) with dz:=3} else if s=Y d then if k then {U (ab k 1) (ab k 2) with depP:=7,dz:=-4} else {U (ab k 1) (ab k 2) with depQ:=7,dz:=-4} else if s<M d then {U (ab k 2) (ab k 2) with dz:=-4} else if s=M d then if k then {U (ab k 2) (ab k 3) with depP:=8,dz:=0} else {U (ab k 2) (ab k 3) with depQ:=8,dz:=0} else if s<V (d-1) then U (ab k 3) (ab k 3) else if k then {U (ab k 3) (ab (!k) 0) with relQ:=true} else {U (ab k 3) (ab (!k) 0) with relP:=true}).dz=if H d<=s/\s<M d then if s<Y d then 3 else -4 else 0:=by
  intro d s k;have⟨hb,hc,_⟩:=aY d;have:=aO d 2 (by norm_num)
  by_cases C:s<H d
  . simp only[C,show¬(H d<=s/\s<M d) by omega,↓reduceIte];rfl
  . by_cases D:s=H d
    . simp only[D,show¬H d<H d by omega,show H d<=H d/\H d<M d by omega,show H d<Y d by omega,↓reduceIte];cases k<;>simp only[aK,↓reduceIte]<;>rfl
    . by_cases F:s<Y d
      . simp only[C,D,F,show H d<=s/\s<M d by omega,↓reduceIte];rfl
      . by_cases Q:s=Y d
        . simp only[Q,show¬Y d<H d by omega,show Y d≠H d by omega,show¬Y d<Y d by omega,show H d<=Y d/\Y d<M d by omega,↓reduceIte];cases k<;>simp only[aK,↓reduceIte]<;>rfl
        . by_cases ai:s<M d
          . simp only[C,D,F,Q,ai,show H d<=s/\s<M d by omega,↓reduceIte];rfl
          . by_cases c6:s=M d
            . simp only[c6,show¬M d<H d by omega,show M d≠H d by omega,show¬M d<Y d by omega,show M d≠Y d by omega,show¬M d<M d by omega,show¬(H d<=M d/\M d<M d) by omega,fh,↓reduceIte];cases k<;>simp only[aK,↓reduceIte]<;>rfl
            . simp only[C,D,F,Q,ai,c6,show¬(H d<=s/\s<M d) by omega,fh,↓reduceIte]
              by_cases c7:s<V (d-1)
              . simp only[c7,show¬s<M d by omega,fh,↓reduceIte];rfl
              . simp only[c7,show¬s<M d by omega,fh,↓reduceIte];cases k<;>simp only[aK,↓reduceIte]<;>rfl
 have aP:∀s < T_pass,(ae s).dz=if h:∃i,1<=i/\i<=g/\H i<=s/\s<M i then
   if s<Y (bv h) then 3 else -4
  else 0:=by
  intro s bg
  by_cases aQ:s<8
  . have I:¬∃i,1<=i/\i<=g/\H i<=s/\s<M i:=by
     rintro⟨i,hi1,_,hAi,_⟩;have:=c0 i hi1;have:=ci le_rfl hi1;rw[show ag 1=8 from rfl] at this;omega
    simp only[I,↓reduceDIte,ae,bC,aQ,↓reduceIte]
    interval_cases s<;>simp[U]
  . rcases aW s (by omega) with aA|aR
    . set d:=bv aA
      have o:1<=d/\d<g/\ag d<=s/\s<=V (d-1):=bJ aA;change (bC g E n s).dz=_;rw[eL o.1 o.2.1 o.2.2.1 o.2.2.2];have aN:(cX d s).dz=if H d<=s/\s<M d then if s<Y d then 3 else -4 else 0:=aH d s (decide (d%2=0))
      rw[aN]
      by_cases w:H d<=s/\s<M d
      . have m:∃i,1<=i/\i<=g/\H i<=s/\s<M i:=⟨d,o.1,by omega,w.1,w.2⟩
        have ap:bv m=d:=by
         have q:1<=bv m/\bv m<=g/\H (bv m)<=s/\s<M (bv m):=bJ m;by_contra L;rcases ee L with l|Z
         . have:=aa (bv m) d l;omega
         . have:=aa d (bv m) Z;omega
        rw[ay w,aM m,ap]
      . have I:¬∃i,1<=i/\i<=g/\H i<=s/\s<M i:=by
         rintro⟨i,hi1,_,hAi,hCi⟩
         by_cases ao:i=d
         . subst ao;exact w ⟨hAi,hCi⟩
         . rcases ee ao with l|Z
           . have be:M i<ag d:=by
              by_cases y:d=1
              . have:i=0:=(by omega);subst this;simp[M,ag,y]
              . have:=(aY i).2.2.2.2.1
                have a7:M i<V (i-1):=c1 i hi1
                have bc:V (i-1)<=V (d-2):=by
                 by_cases ad:i-1=d-2
                 . rw[ad]
                 . exact ch (ba (show i-1<d-2 by omega))
                dsimp[ag];simp[y];omega
             omega
           . have:=ci (by omega:1<=d+1) (by omega:d+1<=i)
             have a3:ag (d+1)=V (d-1)+1:=by
              dsimp[ag];rw[af (show d+1≠1 by omega),show d+1-2=d-1 by omega]
             have:=c0 i hi1;omega
        rw[af w,fC I]
    . change (bC g E n s).dz=_
      rw[c9 aR az];dsimp only
      have a0:∀(k:Bool),
       let ax:=bf E (!k) n;let av:=V (g-1)+1-ax.length
       (if s<H g then U (ab k 0) (ab k 0) else if s=H g then if k then {U (ab k 0) (ab k 1) with depP:=6,dz:=3} else {U (ab k 0) (ab k 1) with depQ:=6,dz:=3} else if s<Y g then {U (ab k 1) (ab k 1) with dz:=3} else if s=Y g then if k then {U (ab k 1) (ab k 2) with depP:=7,dz:=-4} else {U (ab k 1) (ab k 2) with depQ:=7,dz:=-4} else if s<M g then {U (ab k 2) (ab k 2) with dz:=-4} else if s=M g then if k then {U (ab k 2) (ab k 3) with depP:=8,dz:=0} else {U (ab k 2) (ab k 3) with depQ:=8,dz:=0} else if s<av then U (ab k 3) (ab k 3) else if a4:s-av<ax.length then ax[s-av]'a4 else if s<V g then U (aJ (!k)) (aJ (!k)) else if (!k) then {U (aJ (!k)) 0 with relQ:=true} else {U (aJ (!k)) 0 with relP:=true}).dz=
       if H g<=s/\s<M g then if s<Y g then 3 else -4 else 0:=by
       intro k;have⟨hb,hc,_⟩:=aY g;have:=aO g 2 (by norm_num);dsimp only
       by_cases C:s<H g
       . simp only[C,show¬(H g<=s/\s<M g) by omega,↓reduceIte];rfl
       . by_cases D:s=H g
         . simp only[D,show¬H g<H g by omega,show H g<=H g/\H g<M g by omega,show H g<Y g by omega,↓reduceIte];cases k<;>simp only[aK,↓reduceIte]<;>rfl
         . by_cases F:s<Y g
           . simp only[C,D,F,show H g<=s/\s<M g by omega,↓reduceIte];rfl
           . by_cases Q:s=Y g
             . simp only[Q,show¬Y g<H g by omega,show Y g≠H g by omega,show¬Y g<Y g by omega,show H g<=Y g/\Y g<M g by omega,↓reduceIte];cases k<;>simp only[aK,↓reduceIte]<;>rfl
             . by_cases ai:s<M g
               . simp only[C,D,F,Q,ai,show H g<=s/\s<M g by omega,↓reduceIte];rfl
               . by_cases c6:s=M g
                 . simp only[c6,show¬M g<H g by omega,show M g≠H g by omega,show¬M g<Y g by omega,show M g≠Y g by omega,show¬M g<M g by omega,show¬(H g<=M g/\M g<M g) by omega,fh,↓reduceIte];cases k<;>simp only[aK,↓reduceIte]<;>rfl
                 . simp only[C,D,F,Q,ai,c6,show¬(H g<=s/\s<M g) by omega,fh,↓reduceIte]
                   by_cases c7:s<V (g-1)+1-(bf E (!k) n).length
                   . simp only[c7,show¬s<M g by omega,fh,↓reduceIte];rfl
                   . simp only[c7,↓reduceIte]
                     by_cases c8:s-(V (g-1)+1-(bf E (!k) n).length)<(bf E (!k) n).length
                     . simp only[c8,↓reduceDIte,show¬s<M g by omega,fh,↓reduceIte];simpa using (eC aT (!k) n).2.2.2.1 _ c8
                     . simp only[c8,↓reduceDIte]
                       by_cases aB:s<V g
                       . simp only[aB,show¬s<M g by omega,fh,↓reduceIte];rfl
                       . simp only[aB,show¬s<M g by omega,fh,↓reduceIte];cases k<;>simp only[fV,gP,aK,↓reduceIte]<;>rfl
      rw[a0 (decide (g%2=0))]
      by_cases w:H g<=s/\s<M g
      . have m:∃i,1<=i/\i<=g/\H i<=s/\s<M i:=⟨g,az,le_rfl,w.1,w.2⟩
        have aV:bv m=g:=by
         have q:=bJ m;by_contra L
         have:M (bv m)<ag g:=by
          by_cases y:g=1
          . have:bv m=0:=(by omega);omega
          . have:=c1 (bv m) q.1
            have:V (bv m-1)<=V (g-2):=by
             by_cases ad:bv m-1=g-2
             . rw[ad]
             . exact ch (ba (show bv m-1<g-2 by omega))
            dsimp[ag];simp[y];omega
         omega
        rw[ay w,aM m,aV]
      . have I:¬∃i,1<=i/\i<=g/\H i<=s/\s<M i:=by
         rintro⟨i,hi1,hiN,hAi,hCi⟩
         by_cases ao:i=g
         . subst ao;exact w ⟨hAi,hCi⟩
         . have:M i<ag g:=by
            by_cases y:g=1
            . omega
            . have:=c1 i hi1
              have:V (i-1)<=V (g-2):=by
               by_cases ad:i-1=g-2
               . rw[ad]
               . exact ch (ba (show i-1<g-2 by omega))
              dsimp[ag];simp[y];omega
           omega
        rw[af w,fC I]
 intro t a9;induction t with
 | zero=>simp[an]
 | succ t ih=>
  change an t+(ae t).dz=_;rw[ih (by omega),aP t (by omega)]
  by_cases aD:t+1<=8
  . have I:¬∃i,1<=i/\i<=g/\H i<=t/\t<M i:=by
     rintro⟨i,hi1,_,hAi,_⟩;have:=c0 i hi1;have:=ci le_rfl hi1;rw[show ag 1=8 from rfl] at this;omega
    simp[aD,show t<=8 by omega,I]
  . simp only[aD,↓reduceIte]
    by_cases R:∃i,1<=i/\i<=g/\H i<=t/\t<M i
    . set d:=bv R
      have o:1<=d/\d<=g/\H d<=t/\t<M d:=bJ R;have⟨hb,hc,_⟩:=aY d;have:=aO d 2 (by norm_num);have J:∃i,1<=i/\i<=g/\H i<t+1/\t+1<=M i:=⟨d,o.1,o.2.1,by omega,by omega⟩
      have ap:bv J=d:=have q:1<=bv J/\bv J<=g/\H (bv J)<t+1/\t+1<=M (bv J):=bJ J
       ar _ _ (t+1) q.1 o.1 q.2.2.1 q.2.2.2 (by omega) (by omega)
      simp only[R,↓reduceDIte,J,ap]
      by_cases aj:t=H d
      . have aI:¬∃i,1<=i/\i<=g/\H i<t/\t<=M i:=by
         rintro⟨i,hi1,_,y,aC⟩;have L:i≠d:=by intro h;subst h;omega
         rcases ee L with l|Z
         . have:=aa i d l;omega
         . have:=aa d i Z;omega
        have a2:H d<Y d:=by omega
        have aE:H d+1<=Y d:=by omega
        have aS:¬∃i,1<=i/\i<=g/\H i<H d/\H d<=M i:=aj ▸ aI;rw[ay (show t<Y d by omega),ay (show t+1<=Y d by omega)];simp only[aj,fC aS,ay aE];split_ifs<;>(push_cast;ring)
      . have hprev:∃i,1<=i/\i<=g/\H i<t/\t<=M i:=⟨d,o.1,o.2.1,by omega,by omega⟩
        have aU:bv hprev=d:=have q:1<=bv hprev/\bv hprev<=g/\H (bv hprev)<t/\t<=M (bv hprev):=bJ hprev
         ar _ _ t q.1 o.1 q.2.2.1 q.2.2.2 (by omega) (by omega)
        have al:¬t<=8:=by have:=c0 d o.1;have:=ci le_rfl o.1;rw[show ag 1=8 from rfl] at this;omega
        simp only[al,↓reduceIte,hprev,↓reduceDIte,aU]
        by_cases au:t<Y d
        . rw[ay au,ay (show t<=Y d by omega),ay (show t+1<=Y d by omega)];push_cast;ring
        . by_cases aG:t=Y d
          . rw[af au,aG,ay le_rfl,af (show¬Y d+1<=Y d by omega)]
            push_cast;rw[show (Y d:ℤ)=(H d:ℤ)+4*2^d by exact_mod_cast hb];ring
          . rw[af au,af (show¬t<=Y d by omega),af (show¬t+1<=Y d by omega)];push_cast;ring
    . have aZ:¬∃i,1<=i/\i<=g/\H i<t+1/\t+1<=M i:=by
       rintro⟨i,hi1,hiN,y,aC⟩;exact R ⟨i,hi1,hiN,by omega,by omega⟩
      simp only[R,↓reduceDIte,aZ,a8]
      by_cases al:t<=8
      . simp[al]
      . simp only[al,↓reduceIte]
        by_cases hprev:∃i,1<=i/\i<=g/\H i<t/\t<=M i
        . set d:=bv hprev
          have o:1<=d/\d<=g/\H d<t/\t<=M d:=bJ hprev
          have aj:t=M d:=by
           by_contra L;exact R ⟨d,o.1,o.2.1,by omega,by omega⟩
          have⟨hb,hc,_⟩:=aY d;have:=aO d 2 (by norm_num);have N:∃i,1<=i/\i<=g/\H i<M d/\M d<=M i:=aj ▸ hprev
          have aL:bv N=d:=have q:1<=bv N/\bv N<=g/\H (bv N)<M d/\M d<=M (bv N):=bJ N
           ar _ _ (M d) q.1 o.1 q.2.2.1 q.2.2.2 (by omega) le_rfl
          have aF:¬M d<=Y d:=by omega
          simp only[aj,aM N,aL,af aF];push_cast;rw[show (M d:ℤ)=(Y d:ℤ)+3*2^d by exact_mod_cast hc];ring
        . simp[hprev]
set_option maxHeartbeats 600000 in
lemma jX (S:X) (aA:ℕ) (n:ℕ->ℕ) (Z:ℕ) (m:Bool) (t_ws:ℕ) (av:∀d:Fin S.2.length,
  |S.2[d].1|+∑ i∈C S.1,(|(ae S.2[d] i).1|+|(ae S.2[d] i).2|)*(2*(n i:ℤ)^2+2*(n i:ℤ))<=Z):
 let k:=S.1;let E:=S.2.length;let q:ℕ->ed:=bC aA k n
 let y:ℕ->Fin k->ℤ:=λt i=>
  Nat.rec 0 (λs Y=>Y+if (q s).uIdx=some i.val then (q s).uDelta else 0) t
 let w:ℕ->Fin E->ℤ:=λt d=>
  Nat.rec 0 (λs Y=>Y+(∑ i:Fin k,(ae S.2[d] i.val).2*y s i)+if (q s).wordStart then S.2[d].1 else match (q s).wordUp with|some i=>(ae S.2[d] i).1-(ae S.2[d] i).2|none=>0) t
 let J:=λ(b:ℕ)=>
  aI (n b) {U (aZ k m b) (aZ k m b) with uIdx:=some b,uDelta:=1,wordUp:=some b}++
  [U (aZ k m b) (a6 k m b)]++
  aI (n b) {U (a6 k m b) (a6 k m b) with uIdx:=some b,uDelta:=-1}++
  [if b+1<k then U (a6 k m b) (aZ k m (b+1)) else if m then {U (a6 k m b) (aJ m) with relP:=true} else {U (a6 k m b) (aJ m) with relQ:=true}]
 let g:ℕ->ℕ:=λb=>t_ws+1+∑ j∈C b,(2*n j+2)
 (∀b,(J b).length=2*n b+2)->
 (∀b (D:b<k) o (N:o<2*n b+2),q (g b+o)=(J b)[o]'(by simp[J];omega))->
 ∀b (D:b<k),(∀i,y (g b) i=0)->(∀d,w (g b) d=S.2[d].1+∑ j∈C b,((ae S.2[d] j).1*n j+(ae S.2[d] j).2*(n j:ℤ)^2))->(∀i,y (g (b+1)) i=0)/\(∀d,w (g (b+1)) d=S.2[d].1+∑ j∈C (b+1),((ae S.2[d] j).1*n j+(ae S.2[d] j).2*(n j:ℤ)^2))/\(∀o < 2*n b+2,(∀i,|y (g b+o) i|<=(n i:ℤ))/\(∀d,|w (g b+o) d|<=(Z:ℤ))):=by
 intro k E q y w J g aK Q b D hu0 hv0
 have an:∀d:Fin E,
  |S.2[d].1|+∑ j∈C b,(|(ae S.2[d] j).1|+|(ae S.2[d] j).2|)*(2*(n j:ℤ)^2+2*(n j:ℤ))+
  (|(ae S.2[d] b).1|+|(ae S.2[d] b).2|)*(2*(n b:ℤ)^2+2*(n b:ℤ))<=(Z:ℤ):=by
  intro d
  have ax:∑ j∈C (b+1),(|(ae S.2[d] j).1|+|(ae S.2[d] j).2|)*(2*(n j:ℤ)^2+2*(n j:ℤ))<=∑ j∈C k,(|(ae S.2[d] j).1|+|(ae S.2[d] j).2|)*(2*(n j:ℤ)^2+2*(n j:ℤ)):=dc (gK (by omega)) (λj _ _=>
    dm (iG (e4 _) (e4 _)) (by positivity))
  rw[ap] at ax;linarith [av d]
 have ag:∀d:Fin E,|w (g b) d|<=
  |S.2[d].1|+∑ j∈C b,(|(ae S.2[d] j).1|+|(ae S.2[d] j).2|)*(2*(n j:ℤ)^2+2*(n j:ℤ)):=by
  intro d;rw[hv0 d];refine W (gh _ _) (add_le_add_right (W (fB _ _) (cx λj _=>?_)) _);refine W (gh _ _) ?_;rw[js,js,ct (by positivity:(0:ℤ)<=n j),ct (by positivity:(0:ℤ)<=(n j:ℤ)^2)];have aE:(0:ℤ)<=n j:=aX _;have H:|(ae S.2[d] j).1| *(n j:ℤ)<=|(ae S.2[d] j).1| *(2*(n j:ℤ)^2+2*(n j:ℤ)):=cD (by linarith [jb (n j:ℤ)]) (e4 _);have aH:|(ae S.2[d] j).2| *(n j:ℤ)^2<=|(ae S.2[d] j).2| *(2*(n j:ℤ)^2+2*(n j:ℤ)):=cD (by linarith [jb (n j:ℤ)]) (e4 _);linarith
 have R:J b=(aI (n b) {U (aZ k m b) (aZ k m b) with uIdx:=some b,uDelta:=1,wordUp:=some b}++[U (aZ k m b) (a6 k m b)])++(aI (n b) {U (a6 k m b) (a6 k m b) with uIdx:=some b,uDelta:=-1}++[if b+1<k then U (a6 k m b) (aZ k m (b+1)) else if m then {U (a6 k m b) (aJ m) with relP:=true} else {U (a6 k m b) (aJ m) with relQ:=true}]):=by simp[J,cJ]
 have I:∀o ≤ n b,(∀i:Fin k,y (g b+o) i=if i.val=b then (o:ℤ) else 0)/\(∀d:Fin E,w (g b+o) d=w (g b) d+∑ j∈C o,((ae S.2[d] b).2*(j:ℤ)+((ae S.2[d] b).1-(ae S.2[d] b).2))):=by
  intro o N;induction o with
  | zero=>exact⟨λi=>by simp[hu0 i],λd=>by simp⟩
  | succ o ih=>
   have⟨hu,hv⟩:=ih (by omega)
   have L:q (g b+o)={U (aZ k m b) (aZ k m b) with uIdx:=some b,uDelta:=1,wordUp:=some b}:=by
    rw[Q b D o (by omega),eZ R,aG (by simp;omega),aG (by simp;omega),e7]
   refine⟨λi=>?_,λd=>?_⟩
   . change y (g b+o) i+(if (q (g b+o)).uIdx=some i.val then (q (g b+o)).uDelta else 0)=_
     rw[hu i,L];dsimp[U]
     by_cases h:i.val=b<;>simp[h]<;>omega
   . change w (g b+o) d+(∑ i:Fin k,(ae S.2[d] i.val).2*y (g b+o) i)+
      (if (q (g b+o)).wordStart then S.2[d].1 else match (q (g b+o)).wordUp with|some i=>(ae S.2[d] i).1-(ae S.2[d] i).2|none=>0)=_
     rw[hv d,L,ap];dsimp[U]
     have F:∑ i:Fin k,(ae S.2[d] i.val).2*y (g b+o) i=(ae S.2[d] b).2*(o:ℤ):=by
      rw[aQ ⟨b,D⟩]
      . simp[hu ⟨b,D⟩]
      . intro i _ M;simp[hu i,show i.val≠b from λh=>M (ft h)]
      . intro h;exact absurd (dk _) h
     simp only[fO] at F ⊢;rw[F];ring
 have ai:q (g b+n b)=U (aZ k m b) (a6 k m b):=by
  rw[Q b D (n b) (by omega),eZ R,aG (by simp),aT (by simp)];simp
 have ao:∀i:Fin k,y (g b+(n b+1)) i=if i.val=b then (n b:ℤ) else 0:=λi=>by
  rw[show g b+(n b+1)=(g b+n b)+1 by omega];change y (g b+n b) i+(if (q (g b+n b)).uIdx=some i.val then (q (g b+n b)).uDelta else 0)=_;rw[(I (n b) le_rfl).1 i,ai];simp[U]
 have aj:∀d:Fin E,w (g b+(n b+1)) d=w (g b) d+(∑ j∈C (n b),((ae S.2[d] b).2*(j:ℤ)+((ae S.2[d] b).1-(ae S.2[d] b).2)))+(ae S.2[d] b).2*(n b:ℤ):=λd=>by
  rw[show g b+(n b+1)=(g b+n b)+1 by omega];change w (g b+n b) d+(∑ i:Fin k,(ae S.2[d] i.val).2*y (g b+n b) i)+_=_;rw[(I (n b) le_rfl).2 d,ai];dsimp[U]
  have F:∑ i:Fin k,(ae S.2[d] i.val).2*y (g b+n b) i=(ae S.2[d] b).2*(n b:ℤ):=by
   rw[aQ ⟨b,D⟩]
   . simp[(I (n b) le_rfl).1 ⟨b,D⟩]
   . intro i _ M;simp[(I (n b) le_rfl).1 i,show i.val≠b from λh=>M (ft h)]
   . intro h;exact absurd (dk _) h
  simp only[fO] at F ⊢;rw[F];ring
 have V:∀r ≤ n b,(∀i:Fin k,y (g b+(n b+1+r)) i=if i.val=b then ((n b-r:ℕ):ℤ) else 0)/\(∀d:Fin E,w (g b+(n b+1+r)) d=w (g b+(n b+1)) d+∑ j∈C r,(ae S.2[d] b).2*((n b-j:ℕ):ℤ)):=by
  intro r aa;induction r with
  | zero=>exact⟨λi=>by simpa using ao i,λd=>by simp⟩
  | succ r ih=>
   have⟨hu,hv⟩:=ih (by omega)
   have L:q (g b+(n b+1+r))={U (a6 k m b) (a6 k m b) with uIdx:=some b,uDelta:=-1}:=by
    rw[Q b D (n b+1+r) (by omega),eZ R,aT (by simp),aG (by simp;omega)];simp[e7]
   refine⟨λi=>?_,λd=>?_⟩
   . rw[show g b+(n b+1+(r+1))=(g b+(n b+1+r))+1 by omega]
     change y (g b+(n b+1+r)) i+(if (q (g b+(n b+1+r))).uIdx=some i.val then (q (g b+(n b+1+r))).uDelta else 0)=_;rw[hu i,L];dsimp[U]
     by_cases h:i.val=b<;>simp[h]<;>omega
   . rw[show g b+(n b+1+(r+1))=(g b+(n b+1+r))+1 by omega]
     change w (g b+(n b+1+r)) d+(∑ i:Fin k,(ae S.2[d] i.val).2*y (g b+(n b+1+r)) i)+_=_;rw[hv d,L,ap];dsimp[U]
     have F:∑ i:Fin k,(ae S.2[d] i.val).2*y (g b+(n b+1+r)) i=(ae S.2[d] b).2*((n b-r:ℕ):ℤ):=by
      rw[aQ ⟨b,D⟩]
      . simp[hu ⟨b,D⟩]
      . intro i _ M;simp[hu i,show i.val≠b from λh=>M (ft h)]
      . intro h;exact absurd (dk _) h
     simp only[fO] at F ⊢;rw[F];ring
 have ad:q (g b+(2*n b+1))=(if b+1<k then U (a6 k m b) (aZ k m (b+1)) else if m then {U (a6 k m b) (aJ m) with relP:=true} else {U (a6 k m b) (aJ m) with relQ:=true}):=by
  rw[Q b D (2*n b+1) (by omega),eZ R,aT (by simp;omega),aT (by simp;omega)];simp[show 2*n b+1-(n b+1)-n b=0 by omega]
 have am:g (b+1)=(g b+(2*n b+1))+1:=by
  dsimp[g];rw[ap];omega
 have al:∀i:Fin k,y (g b+(2*n b+1)) i=0:=λi=>by
  have:=(V (n b) le_rfl).1 i;rw[show n b+1+n b=2*n b+1 by omega] at this;simpa using this
 have az:∀d:Fin E,w (g b+(2*n b+1)) d=S.2[d].1+∑ j∈C (b+1),((ae S.2[d] j).1*n j+(ae S.2[d] j).2*(n j:ℤ)^2):=λd=>by
  have:=(V (n b) le_rfl).2 d;rw[show n b+1+n b=2*n b+1 by omega] at this;rw[this,aj d,hv0 d,ap];have N:=im (n b) (ae S.2[d] b).1 (ae S.2[d] b).2;linarith
 have au:∀o ≤ n b,∀d:Fin E,
  |∑ j∈C o,((ae S.2[d] b).2*(j:ℤ)+((ae S.2[d] b).1-(ae S.2[d] b).2))|<=
   (|(ae S.2[d] b).1|+|(ae S.2[d] b).2|)*(2*(n b:ℤ)^2+2*(n b:ℤ)):=
  λo N d=>jv (ae S.2[d] b).1 (ae S.2[d] b).2 (n b) o N
 have aB:∀r ≤ n b,∀d:Fin E,
  |∑ j∈C (n b),((ae S.2[d] b).2*(j:ℤ)+((ae S.2[d] b).1-(ae S.2[d] b).2))|+
  |(ae S.2[d] b).2*(n b:ℤ)|+
  |∑ j∈C r,(ae S.2[d] b).2*((n b-j:ℕ):ℤ)|<=
   (|(ae S.2[d] b).1|+|(ae S.2[d] b).2|)*(2*(n b:ℤ)^2+2*(n b:ℤ)):=
  λr aa d=>jw (ae S.2[d] b).1 (ae S.2[d] b).2 (n b) r aa
 refine⟨?_,?_,?_⟩
 . intro i;rw[am];change y (g b+(2*n b+1)) i+_=0
   rw[al i,ad];split_ifs<;>(try cases m)<;>simp[U]
 . intro d;rw[am];change w (g b+(2*n b+1)) d+(∑ i:Fin k,(ae S.2[d] i.val).2*y (g b+(2*n b+1)) i)+
    (if (q (g b+(2*n b+1))).wordStart then S.2[d].1 else match (q (g b+(2*n b+1))).wordUp with|some i=>(ae S.2[d] i).1-(ae S.2[d] i).2|none=>0)=_
   have ab:(q (g b+(2*n b+1))).wordStart=false/\(q (g b+(2*n b+1))).wordUp=none:=by
    rw[ad]
    by_cases H:b+1<k
    . rw[ay H];exact⟨rfl,rfl⟩
    . rw[af H];cases m<;>exact⟨rfl,rfl⟩
   rw[az d,ab.1,ab.2];simp[al]
 . intro o N
   by_cases H:o<=n b
   . refine⟨λi=>?_,λd=>?_⟩
     . rw[(I o H).1 i];split_ifs with hi
       . rw[hi,ct (by omega)];omega
       . simp
     . rw[(I o H).2 d]
       linarith [gh (w (g b) d) (∑ j∈C o,((ae S.2[d] b).2*(j:ℤ)+((ae S.2[d] b).1-(ae S.2[d] b).2))),ag d,au o H d,an d]
   . let r:=o-(n b+1)
     have ar:o=n b+1+r:=by omega
     rw[ar];refine⟨λi=>?_,λd=>?_⟩
     . rw[(V r (by omega)).1 i];split_ifs with hi
       . rw[hi,ct (by omega)];omega
       . simp
     . rw[(V r (by omega)).2 d,aj d]
       have aC:=gh (w (g b) d+(∑ j∈C (n b),((ae S.2[d] b).2*(j:ℤ)+((ae S.2[d] b).1-(ae S.2[d] b).2)))+(ae S.2[d] b).2*(n b:ℤ)) (∑ j∈C r,(ae S.2[d] b).2*((n b-j:ℕ):ℤ));have aF:=gh (w (g b) d+∑ j∈C (n b),((ae S.2[d] b).2*(j:ℤ)+((ae S.2[d] b).1-(ae S.2[d] b).2))) ((ae S.2[d] b).2*(n b:ℤ));have aD:=gh (w (g b) d) (∑ j∈C (n b),((ae S.2[d] b).2*(j:ℤ)+((ae S.2[d] b).1-(ae S.2[d] b).2)));linarith [ag d,aB r (by omega) d,an d]
set_option maxHeartbeats 4800000 in
lemma jL (S:X) (aU:1<=S.1) (fm:∀e∈S.2,e.2.length<=S.1) (fG:S.HasSol):
 OMA.S_linear_constraint_loops_integer_termination.NonTerminating (N S).1 (N S).2:=by
 classical
 let d:=S.1;let k:=S.2.length;let aj:=J d;let bB:=aj.length;have gn:(N S).1=d+k+11+bB:=rfl;rcases fG with⟨n,fV,fQ⟩
 let cn:=∑ i∈C d,(2*n i+2)
 let cf:ℕ:=(∑ eq∈S.2.toFinset,
  (|eq.1|+∑ i∈C d,(|(ae eq i).1|+|(ae eq i).2|)*(2*(n i:ℤ)^2+2*(n i:ℤ)))).toNat
 have eN:∀o:Fin k,
  |S.2[o].1|+∑ i∈C d,(|(ae S.2[o] i).1|+|(ae S.2[o] i).2|)*(2*(n i:ℤ)^2+2*(n i:ℤ))<=cf:=by
  intro o;have fj:S.2[o]∈S.2.toFinset:=List.mem_toFinset.mpr (a7 o.isLt)
  have ea:∀eq∈S.2.toFinset,0<=|eq.1|+∑ i∈C d,(|(ae eq i).1|+|(ae eq i).2|)*(2*(n i:ℤ)^2+2*(n i:ℤ)):=λeq _=>iG (e4 _) (d3 λi _=>
    dm (iG (e4 _) (e4 _)) (by positivity))
  have bn:=dt ea fj;have gd:=d3 ea;omega
 let aN:ℕ:=(∑ i∈C d,n i)+cf;let g:ℕ:=max 1 (cn+aN);have aP:1<=g:=gu _ _
 have gb:cn+1<=2*2^g:=by
  have:g<2^g:=eP;have:cn<=g:=W (eQ _ _) (hP _ _);omega
 have cK:(aN:ℤ)<=(64:ℤ)^(7*2^g):=by
  have m:aN<=g:=W (Nat.le_add_left _ _) (hP _ _);have F:g<2^g:=eP;have bH:2^g<=64^(7*2^g):=W (am (by norm_num) (by have:=aO g 2 (by norm_num);omega:g<=7*2^g)) (Nat.pow_le_pow_left (by norm_num) _);exact_mod_cast W (ch (eW m F)) bH
 let dG:=decide (g%2=0);let L:=!dG;let aR:=bf d L n;have dA:aR.length=1+cn:=f6 d L n;let t_ws:=V (g-1)+1-aR.length
 have c2:M g+1<=t_ws:=by
  have eV:=(aY (g-1)).2.2.2.2.2.2;rw[show g-1+1=g by omega] at eV;have:=aO g 2 (by norm_num)
  have f9:V (g-1)=19*2^g-10:=by
   have bz:2^g=2*2^(g-1):=by rw[<-pow_succ',show g-1+1=g by omega]
   dsimp[V];omega
  dsimp[t_ws,M];omega
 have fW:t_ws<=V (g-1):=by
  have:1<=aR.length:=by omega
  have:=c1 g aP;omega
 have d8:t_ws+aR.length=V (g-1)+1:=by omega
 let T_pass:=V g+1;let E:ℕ->ed:=bC g d n
 have d1:∀t,E t∈aj:=by
  have eO:∀b e,e∈b8 b->e∈aj:=λb e ai=>by
   cases b<;>simp[aj,J,ai]
  have ec:∀b e,(e=U (aJ b) (aJ b)\/e=(if b then {U (aJ b) 0 with relQ:=true} else {U (aJ b) 0 with relP:=true}))->e∈aj:=by
   intro b e ai;rcases ai with rfl|rfl
   . exact(dR d b 0 aU).2.2.2.2.2.1
   . exact(dR d b 0 aU).2.2.2.2.2.2
  intro t
  by_cases m:t<8
  . change bC g d n t∈aj
    dsimp only[bC];simp only[m,↓reduceIte]
    interval_cases t<;>simp[aj,J]
  . by_cases F:∃i,1<=i/\i<g/\ag i<=t/\t<=V (i-1)
    . change bC g d n t∈aj
      dsimp only[bC];simp only[m,↓reduceIte,F,↓reduceDIte];exact iu _ t (bJ F).1
    . change bC g d n t∈aj
      dsimp only[bC];simp only[m,↓reduceIte,F,↓reduceDIte]
      have b4:∀b:Bool,∀e,(e=U (ab b 0) (ab b 0)\/e=(if b then {U (ab b 0) (ab b 1) with depP:=6,dz:=3} else {U (ab b 0) (ab b 1) with depQ:=6,dz:=3})\/e={U (ab b 1) (ab b 1) with dz:=3}\/e=(if b then {U (ab b 1) (ab b 2) with depP:=7,dz:=-4} else {U (ab b 1) (ab b 2) with depQ:=7,dz:=-4})\/e={U (ab b 2) (ab b 2) with dz:=-4}\/e=(if b then {U (ab b 2) (ab b 3) with depP:=8,dz:=0} else {U (ab b 2) (ab b 3) with depQ:=8,dz:=0})\/e=U (ab b 3) (ab b 3))->e∈aj:=by
       intro b e ai;apply eO b;rcases ai with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>(cases b<;>simp[b8])
      by_cases a4:t<H g
      . simp only[a4,↓reduceIte];exact b4 _ _ (Or.inl rfl)
      . simp only[a4,↓reduceIte]
        by_cases aW:t=H g
        . simp only[aW,↓reduceIte];exact b4 _ _ (Or.inr (Or.inl rfl))
        . simp only[aW,↓reduceIte]
          by_cases br:t<Y g
          . simp only[br,↓reduceIte];exact b4 _ _ (Or.inr (Or.inr (Or.inl rfl)))
          . simp only[br,↓reduceIte]
            by_cases bc:t=Y g
            . simp only[bc,↓reduceIte];exact b4 _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            . simp only[bc,↓reduceIte]
              by_cases bx:t<M g
              . simp only[bx,↓reduceIte];exact b4 _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
              . simp only[bx,↓reduceIte]
                by_cases c6:t=M g
                . simp only[c6,↓reduceIte];exact b4 _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                . simp only[c6,↓reduceIte]
                  by_cases c7:t<V (g-1)+1-(bf d (!decide (g%2=0)) n).length
                  . simp only[c7,↓reduceIte];exact b4 _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
                  . simp only[c7,↓reduceIte]
                    by_cases c8:t-(V (g-1)+1-(bf d (!decide (g%2=0)) n).length)<(bf d (!decide (g%2=0)) n).length
                    . simp only[c8,↓reduceDIte];exact jh aU L n _ (a7 c8)
                    . simp only[c8,↓reduceDIte]
                      by_cases b1:t<V g
                      . simp only[b1,↓reduceIte];exact ec L _ (Or.inl rfl)
                      . simp only[b1,↓reduceIte];exact ec L _ (Or.inr rfl)
 have fD:∀t < T_pass,(E t).isWait=false:=by
  intro t ax
  by_cases m:t<8
  . change (bC g d n t).isWait=false
    dsimp only[bC];simp only[m,↓reduceIte]
    interval_cases t<;>simp[U]
  . by_cases F:∃i,1<=i/\i<g/\ag i<=t/\t<=V (i-1)
    . change (bC g d n t).isWait=false
      dsimp only[bC];simp only[m,↓reduceIte,F,↓reduceDIte];dsimp only[cX];split_ifs<;>simp[U]
    . change (bC g d n t).isWait=false
      dsimp only[bC];simp only[m,↓reduceIte,F,↓reduceDIte]
      by_cases a4:t<H g
      . simp only[a4,↓reduceIte];rfl
      . simp only[a4,↓reduceIte]
        by_cases aW:t=H g
        . simp only[aW,↓reduceIte];split_ifs<;>rfl
        . simp only[aW,↓reduceIte]
          by_cases br:t<Y g
          . simp only[br,↓reduceIte];rfl
          . simp only[br,↓reduceIte]
            by_cases bc:t=Y g
            . simp only[bc,↓reduceIte];split_ifs<;>rfl
            . simp only[bc,↓reduceIte]
              by_cases bx:t<M g
              . simp only[bx,↓reduceIte];rfl
              . simp only[bx,↓reduceIte]
                by_cases c6:t=M g
                . simp only[c6,↓reduceIte];split_ifs<;>rfl
                . simp only[c6,↓reduceIte]
                  by_cases c7:t<V (g-1)+1-(bf d (!decide (g%2=0)) n).length
                  . simp only[c7,↓reduceIte];rfl
                  . simp only[c7,↓reduceIte]
                    by_cases c8:t-(V (g-1)+1-(bf d (!decide (g%2=0)) n).length)<(bf d (!decide (g%2=0)) n).length
                    . simp only[c8,↓reduceDIte];exact(eC aU L n).2.2.2.2.1 _ c8
                    . simp only[c8,↓reduceDIte]
                      by_cases b1:t<V g
                      . simp only[b1,↓reduceIte];rfl
                      . simp only[b1,↓reduceIte];split_ifs<;>rfl
 have eA:∀t < T_pass,(gx d (E t)).val≠0:=λt ax cN=>by
  have bO:aj[gx d (E t)]=E t:=hk (d1 t);have m:aj[0]'(cW d)={U 0 0 with isWait:=true}:=fJ d
  have dU:(E t).isWait=true:=by
   have D:gx d (E t)=⟨0,cW d⟩:=ft cN;calc (E t).isWait=aj[gx d (E t)].isWait:=by rw[bO]
   _=aj[0].isWait:=by congr 1;exact congrArg (λj:Fin aj.length=>aj[j]) D
   _=true:=by rw[m]
  rw[fD t ax] at dU;cases dU
 have dl:∀t,8<=t->(∃i,1<=i/\i<g/\ag i<=t/\t<=V (i-1))\/ag g<=t:=by
  intro t gr
  by_cases R:t<ag g
  . left
    have ex:∀o,1<=o->o<=g->t<ag o->∃i,1<=i/\i<o/\ag i<=t/\t<=V (i-1):=by
     intro o fZ gk eU;induction o with
     | zero=>omega
     | succ o ihk=>
      by_cases dH:o=0
      . subst dH;simp[ag] at eU;omega
      . by_cases ff:t<ag o
        . rcases ihk (by omega) (by omega) ff with⟨i,a,b',c,eI⟩;exact⟨i,a,by omega,c,eI⟩
        . refine⟨o,by omega,by omega,by omega,?_⟩
          have:ag (o+1)=V (o-1)+1:=by simp[ag,show o+1≠1 by omega,dH]
          omega
    exact ex g aP le_rfl R
  . right;omega
 have eH:∀i t,1<=i->i<g->ag i<=t->t<=V (i-1)->(E t).src=ab (decide (i%2=0)) (if t<=H i then 0 else if t<=Y i then 1 else if t<=M i then 2 else 3)/\(E t).dst=if t<V (i-1) then
   ab (decide (i%2=0)) (if t<H i then 0 else if t<Y i then 1 else if t<M i then 2 else 3)
   else ab (!decide (i%2=0)) 0:=by
  intro i t m F bH cL;have⟨aE,hc,_,_⟩:=aY i;have:=aO i 2 (by norm_num);have fr:=c1 i m;change (bC g d n t).src=_/\(bC g d n t).dst=_;rw[eL m F bH cL];dsimp only[cX]
  have ej:∀(y:Bool),(if t<H i then U (ab y 0) (ab y 0) else if t=H i then if y then {U (ab y 0) (ab y 1) with depP:=6,dz:=3} else {U (ab y 0) (ab y 1) with depQ:=6,dz:=3} else if t<Y i then {U (ab y 1) (ab y 1) with dz:=3} else if t=Y i then if y then {U (ab y 1) (ab y 2) with depP:=7,dz:=-4} else {U (ab y 1) (ab y 2) with depQ:=7,dz:=-4} else if t<M i then {U (ab y 2) (ab y 2) with dz:=-4} else if t=M i then if y then {U (ab y 2) (ab y 3) with depP:=8,dz:=0} else {U (ab y 2) (ab y 3) with depQ:=8,dz:=0} else if t<V (i-1) then U (ab y 3) (ab y 3) else if y then {U (ab y 3) (ab (!y) 0) with relQ:=true} else {U (ab y 3) (ab (!y) 0) with relP:=true}).src=ab y (if t<=H i then 0 else if t<=Y i then 1 else if t<=M i then 2 else 3)/\(if t<H i then U (ab y 0) (ab y 0) else if t=H i then if y then {U (ab y 0) (ab y 1) with depP:=6,dz:=3} else {U (ab y 0) (ab y 1) with depQ:=6,dz:=3} else if t<Y i then {U (ab y 1) (ab y 1) with dz:=3} else if t=Y i then if y then {U (ab y 1) (ab y 2) with depP:=7,dz:=-4} else {U (ab y 1) (ab y 2) with depQ:=7,dz:=-4} else if t<M i then {U (ab y 2) (ab y 2) with dz:=-4} else if t=M i then if y then {U (ab y 2) (ab y 3) with depP:=8,dz:=0} else {U (ab y 2) (ab y 3) with depQ:=8,dz:=0} else if t<V (i-1) then U (ab y 3) (ab y 3) else if y then {U (ab y 3) (ab (!y) 0) with relQ:=true} else {U (ab y 3) (ab (!y) 0) with relP:=true}).dst=if t<V (i-1) then
      ab y (if t<H i then 0 else if t<Y i then 1 else if t<M i then 2 else 3)
     else ab (!y) 0:=by
   intro y
   by_cases a4:t<H i
   . simp only[a4,show t<=H i by omega,show t<V (i-1) by omega,↓reduceIte,U,jH]
   . simp only[a4,↓reduceIte]
     by_cases aW:t=H i
     . simp only[aW,le_rfl,show H i<V (i-1) by omega,show¬H i<H i by omega,show H i<Y i by omega,↓reduceIte];cases y<;>exact⟨rfl,rfl⟩
     . simp only[aW,show¬t<=H i by omega,↓reduceIte]
       by_cases br:t<Y i
       . simp only[br,show t<=Y i by omega,show t<V (i-1) by omega,↓reduceIte,U,jH]
       . simp only[br,↓reduceIte]
         by_cases bc:t=Y i
         . simp only[bc,le_rfl,show Y i<V (i-1) by omega,show¬Y i<Y i by omega,show Y i<M i by omega,↓reduceIte];cases y<;>exact⟨rfl,rfl⟩
         . simp only[bc,show¬t<=Y i by omega,↓reduceIte]
           by_cases bx:t<M i
           . simp only[bx,show t<=M i by omega,show t<V (i-1) by omega,↓reduceIte,U,jH]
           . simp only[bx,↓reduceIte]
             by_cases c6:t=M i
             . simp only[c6,le_rfl,show M i<V (i-1) by omega,show¬M i<M i by omega,↓reduceIte];cases y<;>exact⟨rfl,rfl⟩
             . simp only[c6,show¬t<=M i by omega,↓reduceIte]
               by_cases c7:t<V (i-1)
               . simp only[c7,↓reduceIte,U,jH]
               . simp only[c7,↓reduceIte];cases y<;>exact⟨rfl,rfl⟩
  exact ej (decide (i%2=0))
 have eo:∀t < T_pass,(E t).dst=(if t+1<T_pass then (E (t+1)).src else 0):=jW g d n aU aP dl eH c2 d8 dA
 let ar:ℕ->ℕ:=λt=>∑ i∈(C (g+1)).filter (.%2=0),
  (bj (H i) (Y i) (M i) (V i) t).c6
 let a3:ℕ->ℕ:=λt=>∑ i∈(C (g+1)).filter (.%2=0),
  (bj (H i) (Y i) (M i) (V i) t).c7
 let a1:ℕ->ℕ:=λt=>∑ i∈(C (g+1)).filter (.%2=0),
  (bj (H i) (Y i) (M i) (V i) t).c8
 let aK:ℕ->ℕ:=λt=>∑ i∈(C (g+1)).filter (.%2=1),
  (bj (H i) (Y i) (M i) (V i) t).c6
 let a5:ℕ->ℕ:=λt=>∑ i∈(C (g+1)).filter (.%2=1),
  (bj (H i) (Y i) (M i) (V i) t).c7
 let a2:ℕ->ℕ:=λt=>∑ i∈(C (g+1)).filter (.%2=1),
  (bj (H i) (Y i) (M i) (V i) t).c8
 let bm:ℕ->ℕ:=λt=>∑ i∈(C (g+1)).filter (.%2=0),
  if t=V i then 2^(168*2^i) else 0
 let bl:ℕ->ℕ:=λt=>∑ i∈(C (g+1)).filter (.%2=1),
  if t=V i then 2^(168*2^i) else 0
 have cm:ar 0=0/\a3 0=0/\a1 0=0:=by
  refine⟨aF λ_ _=>by simp[bj],
   aF λ_ _=>by simp[bj],
   aF λ_ _=>by simp[bj]⟩
 have dd:aK 0=0/\a5 0=0/\a2 0=0:=by
  refine⟨aF λ_ _=>by simp[bj],
   aF λ_ _=>by simp[bj],
   aF λ_ _=>by simp[bj]⟩
 have de:ar T_pass=0/\a3 T_pass=0/\a1 T_pass=0:=by
  have bn:∀i∈(C (g+1)).filter (.%2=0),¬T_pass<=V i:=λi D=>by
   simp at D;dsimp[T_pass]
   by_cases ai:i=g
   . rw[ai];omega
   . have:=ba (show i<g by omega);omega
  exact⟨aF λi D=>by simp[bj,bn i D],
   aF λi D=>by simp[bj,bn i D],
   aF λi D=>by simp[bj,bn i D]⟩
 have c4:aK T_pass=0/\a5 T_pass=0/\a2 T_pass=0:=by
  have bn:∀i∈(C (g+1)).filter (.%2=1),¬T_pass<=V i:=λi D=>by
   simp at D;dsimp[T_pass]
   by_cases ai:i=g
   . rw[ai];omega
   . have:=ba (show i<g by omega);omega
  exact⟨aF λi D=>by simp[bj,bn i D],
   aF λi D=>by simp[bj,bn i D],
   aF λi D=>by simp[bj,bn i D]⟩
 have cV:∀t < T_pass,ar (t+1)+bm t=64*ar t+(if (E t).depP=6 then 1 else 0)/\a3 (t+1)+bm t=128*a3 t+(if (E t).depP=7 then 1 else 0)/\a1 (t+1)+bm t=256*a1 t+(if (E t).depP=8 then 1 else 0):=by
  intro t ax;have cv:=eD (n:=n) aU aP false 6 (Or.inl rfl) ax;have b6:=eD (n:=n) aU aP false 7 (Or.inr (Or.inl rfl)) ax;have bA:=eD (n:=n) aU aP false 8 (Or.inr (Or.inr rfl)) ax;dsimp[bq,bR] at cv b6 bA;refine⟨?_,?_,?_⟩
  . rw[show (if (E t).depP=6 then 1 else 0)=_ from cv]
    simp only[ar,bm,bI,<-bh];exact av rfl λi _=>(eJ (i:=i) (t:=t)).1
  . rw[show (if (E t).depP=7 then 1 else 0)=_ from b6]
    simp only[a3,bm,bI,<-bh];exact av rfl λi _=>(eJ (i:=i) (t:=t)).2.1
  . rw[show (if (E t).depP=8 then 1 else 0)=_ from bA]
    simp only[a1,bm,bI,<-bh];exact av rfl λi _=>(eJ (i:=i) (t:=t)).2.2
 have dp:∀t < T_pass,aK (t+1)+bl t=64*aK t+(if (E t).depQ=6 then 1 else 0)/\a5 (t+1)+bl t=128*a5 t+(if (E t).depQ=7 then 1 else 0)/\a2 (t+1)+bl t=256*a2 t+(if (E t).depQ=8 then 1 else 0):=by
  intro t ax;have cv:=eD (n:=n) aU aP true 6 (Or.inl rfl) ax;have b6:=eD (n:=n) aU aP true 7 (Or.inr (Or.inl rfl)) ax;have bA:=eD (n:=n) aU aP true 8 (Or.inr (Or.inr rfl)) ax;dsimp[bq,bR] at cv b6 bA;refine⟨?_,?_,?_⟩
  . rw[show (if (E t).depQ=6 then 1 else 0)=_ from cv]
    simp only[aK,bl,bI,<-bh];exact av rfl λi _=>(eJ (i:=i) (t:=t)).1
  . rw[show (if (E t).depQ=7 then 1 else 0)=_ from b6]
    simp only[a5,bl,bI,<-bh];exact av rfl λi _=>(eJ (i:=i) (t:=t)).2.1
  . rw[show (if (E t).depQ=8 then 1 else 0)=_ from bA]
    simp only[a2,bl,bI,<-bh];exact av rfl λi _=>(eJ (i:=i) (t:=t)).2.2
 have hrelP:∀t < T_pass,(E t).relP=true->1<=bm t:=λt ax Q=>by
  rcases hm aU aP false ax c2 Q with⟨i,D,rfl⟩
  have m:1<=2^(168*2^i):=aO _ 2 (by norm_num)
  exact W m (by
   have:=dt (f:=λj=>if V i=V j then 2^(168*2^j) else 0) (λ_ _=>cI _) D;simpa using this)
 have hrelQ:∀t < T_pass,(E t).relQ=true->1<=bl t:=λt ax Q=>by
  rcases hm aU aP true ax c2 Q with⟨i,D,rfl⟩
  have m:1<=2^(168*2^i):=aO _ 2 (by norm_num)
  exact W m (by
   have:=dt (f:=λj=>if V i=V j then 2^(168*2^j) else 0) (λ_ _=>cI _) D;simpa using this)
 have cO:∀t ≤ T_pass,ar t<=2^(168*2^g)/\a3 t<=2^(168*2^g)/\a1 t<=2^(168*2^g)/\aK t<=2^(168*2^g)/\a5 t<=2^(168*2^g)/\a2 t<=2^(168*2^g)/\bm t<=2^(168*2^g)/\bl t<=2^(168*2^g):=by
  intro t _
  have ca:∀i ≤ g,(bj (H i) (Y i) (M i) (V i) t).c6<=2^(168*2^g)/\(bj (H i) (Y i) (M i) (V i) t).c7<=2^(168*2^g)/\(bj (H i) (Y i) (M i) (V i) t).c8<=2^(168*2^g):=λi D=>by
   have⟨aE,hc,Q,_⟩:=aY i;have gm:2^i<=2^g:=am (by norm_num) D;dsimp[bj];refine⟨?_,?_,?_⟩
   . split_ifs with h
     . calc 64^(t-1-H i)<=64^(28*2^i):=am (by norm_num) (by omega)
        _=2^(168*2^i):=by rw[show (64:ℕ)=2^6 by norm_num,<-gM];congr 1;ring
        _<=2^(168*2^g):=am (by norm_num) (by omega)
     . exact cI _
   . split_ifs with h
     . calc 128^(t-1-Y i)<=128^(24*2^i):=am (by norm_num) (by omega)
        _=2^(168*2^i):=by rw[show (128:ℕ)=2^7 by norm_num,<-gM];congr 1;ring
        _<=2^(168*2^g):=am (by norm_num) (by omega)
     . exact cI _
   . split_ifs with h
     . calc 256^(t-1-M i)<=256^(21*2^i):=am (by norm_num) (by omega)
        _=2^(168*2^i):=by rw[show (256:ℕ)=2^8 by norm_num,<-gM];congr 1;ring
        _<=2^(168*2^g):=am (by norm_num) (by omega)
     . exact cI _
  have bS:∀(bE:ℕ) (f:ℕ->ℕ),(∀i∈(C (g+1)).filter (.%2=bE),f i<=2^(168*2^g))->(∀i j,i%2=bE->j%2=bE->i≠j->f i≠0->f j=0)->∑ i∈(C (g+1)).filter (.%2=bE),f i<=2^(168*2^g):=by
   intro bE f cu fH
   by_cases bP:∃i∈(C (g+1)).filter (.%2=bE),f i≠0
   . rcases bP with⟨i,D,bM⟩
     rw[aQ i]
     . exact cu i D
     . intro j aL fE;exact fH i j (bg.mp D).2 (bg.mp aL).2 (Ne.symm fE) bM
     . intro h;exact absurd D h
   . push Not at bP;rw[aF bP];exact cI _
  have dx:∀i j,i%2=j%2->i≠j->(bj (H i) (Y i) (M i) (V i) t).c6≠0->(bj (H j) (Y j) (M j) (V j) t).c6=0:=λi j bz bM aV=>by
   dsimp only[bj] at aV ⊢
   by_cases m:H i<t/\t<=V i
   . by_cases F:H j<t/\t<=V j
     . exact absurd F (λF=>eR bz bM m F)
     . exact af F
   . rw[af m] at aV;exact absurd rfl aV
  have eg:∀i j,i%2=j%2->i≠j->(bj (H i) (Y i) (M i) (V i) t).c7≠0->(bj (H j) (Y j) (M j) (V j) t).c7=0:=λi j bz bM aV=>by
   have eT:=(aY i).1;have fl:=(aY j).1;dsimp only[bj] at aV ⊢
   by_cases m:Y i<t/\t<=V i
   . by_cases F:Y j<t/\t<=V j
     . exact absurd ⟨by omega,F.2⟩ (λc3=>eR bz bM ⟨by omega,m.2⟩ c3)
     . exact af F
   . rw[af m] at aV;exact absurd rfl aV
  have dK:∀i j,i%2=j%2->i≠j->(bj (H i) (Y i) (M i) (V i) t).c8≠0->(bj (H j) (Y j) (M j) (V j) t).c8=0:=λi j bz bM aV=>by
   have eT:=(aY i).1;have f1:=(aY i).2.1;have fl:=(aY j).1;have gf:=(aY j).2.1;dsimp only[bj] at aV ⊢
   by_cases m:M i<t/\t<=V i
   . by_cases F:M j<t/\t<=V j
     . exact absurd ⟨by omega,F.2⟩ (λc3=>eR bz bM ⟨by omega,m.2⟩ c3)
     . exact af F
   . rw[af m] at aV;exact absurd rfl aV
  have d2:∀i j,i≠j->(if t=V i then 2^(168*2^i) else 0)≠0->(if t=V j then 2^(168*2^j) else 0)=0:=λi j bM aV=>by
   by_cases m:t=V i
   . by_cases F:t=V j
     . rcases ee bM with l|eM
       . have:=ba l;omega
       . have:=ba eM;omega
     . exact af F
   . rw[af m] at aV;exact absurd rfl aV
  refine⟨bS 0 _ (λi D=>(ca i (by simp at D;omega)).1) (λi j D aL=>dx i j (D.trans aL.symm)),bS 0 _ (λi D=>(ca i (by simp at D;omega)).2.1) (λi j D aL=>eg i j (D.trans aL.symm)),bS 0 _ (λi D=>(ca i (by simp at D;omega)).2.2) (λi j D aL=>dK i j (D.trans aL.symm)),bS 1 _ (λi D=>(ca i (by simp at D;omega)).1) (λi j D aL=>dx i j (D.trans aL.symm)),bS 1 _ (λi D=>(ca i (by simp at D;omega)).2.1) (λi j D aL=>eg i j (D.trans aL.symm)),bS 1 _ (λi D=>(ca i (by simp at D;omega)).2.2) (λi j D aL=>dK i j (D.trans aL.symm)),bS 0 _ (λi D=>by
    by_cases h:t=V i
    . rw[ay h];exact am (n:=2) (by norm_num) (by have:=am (n:=2) (by norm_num) (show i<=g by simp at D;omega);omega)
    . rw[af h];exact cI _) (λi j _ _=>d2 i j),
   bS 1 _ (λi D=>by
    by_cases h:t=V i
    . rw[ay h];exact am (n:=2) (by norm_num) (by have:=am (n:=2) (by norm_num) (show i<=g by simp at D;omega);omega)
    . rw[af h];exact cI _) (λi j _ _=>d2 i j)⟩
 have d6:∀i t,1<=i->i<=g->H i<t->t<=V (i-1)->64^(t-1-H i)<=ar t/\64^(t-1-H i)<=aK t:=by
  intro i t f8 dq dO e1
  have fo:64^(t-1-H i)<=64^(t-1-H (i-1)):=am (by norm_num) (by
    dsimp[H];have:2^(i-1)<=2^i:=am (n:=2) (by norm_num) (by omega);have:=aO (i-1) 2 (by norm_num);omega)
  have ga:V (i-1)<V i:=ba (by omega)
  have m:64^(t-1-H i)<=(bj (H i) (Y i) (M i) (V i) t).c6:=by
   simp[bj,dO,show t<=V i by omega]
  have F:64^(t-1-H i)<=(bj (H (i-1)) (Y (i-1)) (M (i-1)) (V (i-1)) t).c6:=by
   have er:H (i-1)<t:=by
    dsimp[H] at dO ⊢;have:2^(i-1)<2^i:=dy (by norm_num) (by omega);have:=aO (i-1) 2 (by norm_num);omega
   simp only[bj,er,e1,jH,↓reduceIte];exact fo
  have cA:∀(bE j:ℕ),j<=g->j%2=bE->64^(t-1-H i)<=(bj (H j) (Y j) (M j) (V j) t).c6->64^(t-1-H i)<=∑ r∈(C (g+1)).filter (.%2=bE),(bj (H r) (Y r) (M r) (V r) t).c6:=λbE j aL fk bn=>
   W bn (dt (f:=λr=>(bj (H r) (Y r) (M r) (V r) t).c6) (λ_ _=>cI _) (bg.mpr ⟨al.mpr (Nat.lt_succ_of_le aL),fk⟩))
  by_cases el:i%2=0
  . exact⟨cA 0 i dq el m,cA 1 (i-1) (by omega) (by omega) F⟩
  . exact⟨cA 0 (i-1) (by omega) (by omega) F,cA 1 i dq (by omega) m⟩
 let bL:ℕ->ℤ:=λt=>Nat.rec 0 (λs cr=>cr+(E s).dz) t
 have dY:∀t ≤ T_pass,bL t=if t<=8 then 0
   else if h:∃i,1<=i/\i<=g/\H i<t/\t<=M i then
    let i:=bv h
    if t<=Y i then 3*(t-H i:ℤ)
    else 12*(2^i:ℤ)-4*(t-Y i:ℤ)
   else 0:=
  jK g d n aU aP dl
 have ep:bL T_pass=0:=by
  rw[dY T_pass le_rfl];have bA:¬T_pass<=8:=by dsimp[T_pass,V];have:=aO g 2 (by norm_num);omega
  have e9:¬∃i,1<=i/\i<=g/\H i<T_pass/\T_pass<=M i:=by
   rintro⟨i,_,dq,_,hC⟩;have⟨aE,hc,Q,_⟩:=aY i;have:=aO i 2 (by norm_num);have:V i<=V g:=by by_cases ai:i=g;rw[ai];exact ch (ba (by omega))
   dsimp[T_pass] at hC;omega
  simp[bA,e9]
 have dP:∀t < T_pass,|bL t|<=(ar (t+1):ℤ)/\|bL t|<=(aK (t+1):ℤ):=by
  intro t ax;rw[dY t (by omega)]
  by_cases bA:t<=8
  . simp[bA]
  . simp only[bA,↓reduceIte]
    by_cases bP:∃i,1<=i/\i<=g/\H i<t/\t<=M i
    . set i:=bv bP
      have D:1<=i/\i<=g/\H i<t/\t<=M i:=bJ bP;have⟨aE,hc,Q,_⟩:=aY i;have:=aO i 2 (by norm_num);have fr:=c1 i D.1;have⟨bz,b2⟩:=d6 i (t+1) D.1 D.2.1 (by omega) (by omega)
      have dE:|if t<=Y i then 3*((t-H i:ℕ):ℤ) else 12*(2^i:ℤ)-4*((t-Y i:ℕ):ℤ)|<=3*((t-H i:ℕ):ℤ):=by
       split_ifs with htb
       . rw[ct (by positivity)]
       . have fY:(Y i:ℤ)=(H i:ℤ)+4*(2^i:ℤ):=by exact_mod_cast aE
         have f0:(M i:ℤ)=(Y i:ℤ)+3*(2^i:ℤ):=by exact_mod_cast hc
         have fP:((t-H i:ℕ):ℤ)=(t:ℤ)-(H i:ℤ):=by exact ir (by omega)
         have fd:((t-Y i:ℕ):ℤ)=(t:ℤ)-(Y i:ℤ):=by exact ir (by omega)
         have f5:(t:ℤ)<=(M i:ℤ):=by exact_mod_cast D.2.2.2
         have gj:(Y i:ℤ)<(t:ℤ):=by exact_mod_cast (show Y i<t by omega)
         rw[fP,fd,ct (by linarith)];linarith
      have du:=ie (t-H i) (by omega);simp only[bP,↓reduceDIte];have en:t+1-1-H i=t-H i:=by omega
      rw[en] at bz b2
      have fM:(if t<=Y i then 3*((t:ℤ)-(H i:ℤ)) else 12*(2^i:ℤ)-4*((t:ℤ)-(Y i:ℤ)))=(if t<=Y i then 3*((t-H i:ℕ):ℤ) else 12*(2^i:ℤ)-4*((t-Y i:ℕ):ℤ)):=by
       split_ifs with htb
       . rw[ir (show H i<=t by omega)]
       . rw[ir (show Y i<=t by omega)]
      rw[fM];exact⟨W dE (by exact_mod_cast W du bz),W dE (by exact_mod_cast W du b2)⟩
    . simp[bP]
 let ao:ℕ->Fin d->ℤ:=λt i=>
  Nat.rec 0 (λs cr=>cr+if (E s).uIdx=some i.val then (E s).uDelta else 0) t
 let aC:ℕ->Fin k->ℤ:=λt o=>
  Nat.rec 0 (λs cr=>cr+(∑ i:Fin d,(ae S.2[o] i.val).2*ao s i)+if (E s).wordStart then S.2[o].1 else match (E s).wordUp with|some i=>(ae S.2[o] i).1-(ae S.2[o] i).2|none=>0) t
 have ei:∀t < T_pass,(t<t_ws\/V (g-1)+1<=t)->(E t).uIdx=none/\(E t).wordStart=false/\(E t).wordUp=none:=by
  intro t ax bK
  by_cases bO:t<8
  . dsimp[E,bC];simp only[bO,↓reduceIte];interval_cases t<;>simp[U]
  . rcases dl t (by omega) with cB|dr
    . rw[show E t=bC g d n t from rfl,eL (bJ cB).1 (bJ cB).2.1 (bJ cB).2.2.1 (bJ cB).2.2.2]
      dsimp[cX];split_ifs<;>simp[U]
    . rw[show E t=bC g d n t from rfl,c9 dr aP];dsimp only
      have cj:∀(aa:Bool),
       let cd:=bf d (!aa) n;let bW:=V (g-1)+1-cd.length
       bW+cd.length=V (g-1)+1->
       (t<bW\/V (g-1)+1<=t)->
       let e:=(if t<H g then U (ab aa 0) (ab aa 0)
        else if t=H g then if aa then {U (ab aa 0) (ab aa 1) with depP:=6,dz:=3} else {U (ab aa 0) (ab aa 1) with depQ:=6,dz:=3}
        else if t<Y g then {U (ab aa 1) (ab aa 1) with dz:=3}
        else if t=Y g then if aa then {U (ab aa 1) (ab aa 2) with depP:=7,dz:=-4} else {U (ab aa 1) (ab aa 2) with depQ:=7,dz:=-4}
        else if t<M g then {U (ab aa 2) (ab aa 2) with dz:=-4}
        else if t=M g then if aa then {U (ab aa 2) (ab aa 3) with depP:=8,dz:=0} else {U (ab aa 2) (ab aa 3) with depQ:=8,dz:=0}
        else if t<bW then U (ab aa 3) (ab aa 3)
        else if gp:t-bW<cd.length then cd[t-bW]'gp
        else if t<V g then U (aJ (!aa)) (aJ (!aa))
        else if (!aa) then {U (aJ (!aa)) 0 with relQ:=true}
        else {U (aJ (!aa)) 0 with relP:=true})
       e.uIdx=none/\e.wordStart=false/\e.wordUp=none:=by
       intro aa cd bW gg hnw';dsimp only
       by_cases a4:t<H g
       . simp only[a4,↓reduceIte];exact⟨rfl,rfl,rfl⟩
       . by_cases aW:t=H g
         . simp only[aW,show¬H g<H g by omega,↓reduceIte];cases aa<;>exact⟨rfl,rfl,rfl⟩
         . by_cases br:t<Y g
           . simp only[a4,aW,br,↓reduceIte];exact⟨rfl,rfl,rfl⟩
           . by_cases bc:t=Y g
             . simp only[bc,show¬Y g<H g by omega,show Y g≠H g by omega,show¬Y g<Y g by omega,↓reduceIte];cases aa<;>exact⟨rfl,rfl,rfl⟩
             . by_cases bx:t<M g
               . simp only[a4,aW,br,bc,bx,↓reduceIte];exact⟨rfl,rfl,rfl⟩
               . by_cases c6:t=M g
                 . simp only[c6,show¬M g<H g by omega,show M g≠H g by omega,show¬M g<Y g by omega,show M g≠Y g by omega,show¬M g<M g by omega,↓reduceIte];cases aa<;>exact⟨rfl,rfl,rfl⟩
                 . simp only[a4,aW,br,bc,bx,c6,↓reduceIte]
                   by_cases c7:t<bW
                   . rw[ay c7];exact⟨rfl,rfl,rfl⟩
                   . have fT:¬t-bW<cd.length:=by omega
                     rw[af c7,fC fT]
                     by_cases b1:t<V g
                     . rw[ay b1];exact⟨rfl,rfl,rfl⟩
                     . rw[af b1];cases aa<;>exact⟨rfl,rfl,rfl⟩
      exact cj dG d8 bK
 have dF:∀t ≤ t_ws,(∀i,ao t i=0)/\(∀o,aC t o=0):=by
  intro t ax;induction t with
  | zero=>exact⟨λ_=>rfl,λ_=>rfl⟩
  | succ t ih=>
   have⟨hu,aB⟩:=ih (by omega);have bK:=ei t (by dsimp[T_pass];have:=ba (show g-1<g by omega);omega) (Or.inl (by omega))
   exact⟨λi=>by change ao t i+_=0;simp[hu i,bK.1],
    λo=>by change aC t o+_+_=0;simp[aB o,hu,bK.2.1,bK.2.2]⟩
 have di:∀j (aL:j<aR.length),E (t_ws+j)=aR[j]'aL:=by
  intro j aL
  have dr:ag g<=t_ws+j:=by
   have:=c0 g aP;have:=(aY g).1;have:=(aY g).2.1;omega
  rw[show E (t_ws+j)=bC g d n (t_ws+j) from rfl,c9 dr aP];dsimp only;have fx:¬t_ws+j<t_ws:=by omega
  have fX:¬t_ws+j<=M g:=by omega
  have⟨aE,hc,_⟩:=aY g;have e3:¬t_ws+j<V (g-1)+1-(bf d (!decide (g%2=0)) n).length:=fx
  have eG:t_ws+j-(V (g-1)+1-(bf d (!decide (g%2=0)) n).length)<(bf d (!decide (g%2=0)) n).length:=by
   change t_ws+j-t_ws<aR.length;omega
  simp only[show¬t_ws+j<H g by omega,show t_ws+j≠H g by omega,
   show¬t_ws+j<Y g by omega,show t_ws+j≠Y g by omega,
   show¬t_ws+j<M g by omega,show t_ws+j≠M g by omega,
   e3,eG,↓reduceIte,↓reduceDIte]
  congr 1;exact bU t_ws j
 let aS:=λ(b:ℕ)=>
  aI (n b) {U (aZ d L b) (aZ d L b) with uIdx:=some b,uDelta:=1,wordUp:=some b}++
  [U (aZ d L b) (a6 d L b)]++
  aI (n b) {U (a6 d L b) (a6 d L b) with uIdx:=some b,uDelta:=-1}++
  [if b+1<d then U (a6 d L b) (aZ d L (b+1)) else if L then {U (a6 d L b) (aJ L) with relP:=true} else {U (a6 d L b) (aJ L) with relQ:=true}]
 have cH:∀b,(aS b).length=2*n b+2:=λb=>by simp[aS];omega
 let ad:ℕ->ℕ:=λb=>t_ws+1+∑ j∈C b,(2*n j+2)
 have dM:∀b (aE:b<d) w (b2:w<2*n b+2),E (ad b+w)=(aS b)[w]'(by rw[cH];exact b2):=by
  intro b aE w b2
  have fv:∀r ≤ d,((Z r).flatMap aS).length=∑ j∈C r,(2*n j+2):=by
   intro r _;induction r with
   | zero=>simp
   | succ r ih=>rw[e5,hW,jR,dn,ap,ih (by omega),cH]
  have eK:1+(∑ j∈C b,(2*n j+2))+w<aR.length:=by
   rw[dA];dsimp[cn]
   have m:(∑ j∈C b,(2*n j+2))+(2*n b+2)<=∑ j∈C d,(2*n j+2):=by
    rw[<-ap];exact dc (gK (by omega)) (λ_ _ _=>cI _)
   omega
  have m:=di (1+(∑ j∈C b,(2*n j+2))+w) eK;have fU:t_ws+(1+(∑ j∈C b,(2*n j+2))+w)=ad b+w:=by dsimp[ad];omega
  rw[fU] at m;rw[m];dsimp only[aR,bf];have fa:1+(∑ j∈C b,(2*n j+2))+w=((∑ j∈C b,(2*n j+2))+w)+1:=by omega
  simp only[fa,jQ]
  have fp:Z d=Z b++[b]++(Z (d-(b+1))).map (b+1+·):=by
   have:d=b+1+(d-(b+1)):=by omega
   conv_lhs=>rw[this]
   rw[List.range_add,e5]
  have df:((Z b).flatMap aS).length=∑ j∈C b,(2*n j+2):=fv b (by omega)
  have fN:(Z d).flatMap aS=(Z b).flatMap aS++aS b++((Z (d-(b+1))).map (b+1+·)).flatMap aS:=by
   rw[fp];simp[hW]
  rw[eZ (show List.flatMap aS (Z d)=(Z b).flatMap aS++aS b++((Z (d-(b+1))).map (b+1+·)).flatMap aS from fN)];rw[aG (by simp[df,cH];omega),aT (by simp[df])];simp[df]
 have dB:(∀i,ao (ad 0) i=0)/\(∀o,aC (ad 0) o=S.2[o].1):=by
  have⟨hu,aB⟩:=dF t_ws le_rfl
  have dT:E t_ws={U (ab (!L) 3) (aZ d L 0) with wordStart:=true}:=by
   have:=di 0 (by omega);rw[kQ] at this;exact this.trans rfl
  have dw:ad 0=t_ws+1:=by simp[ad]
  rw[dw]
  exact⟨λi=>by change ao t_ws i+_=0;simp[hu i,dT,U],
   λo=>by change aC t_ws o+_+_=_;simp[aB o,hu,dT,U]⟩
 have fR:∀b (aE:b<d),(∀i,ao (ad b) i=0)->(∀o,aC (ad b) o=S.2[o].1+∑ j∈C b,((ae S.2[o] j).1*n j+(ae S.2[o] j).2*(n j:ℤ)^2))->(∀i,ao (ad (b+1)) i=0)/\(∀o,aC (ad (b+1)) o=S.2[o].1+∑ j∈C (b+1),((ae S.2[o] j).1*n j+(ae S.2[o] j).2*(n j:ℤ)^2))/\(∀w < 2*n b+2,(∀i,|ao (ad b+w) i|<=(n i:ℤ))/\(∀o,|aC (ad b+w) o|<=(cf:ℤ))):=jX S g n cf L t_ws eN cH dM
 have dk:∀b ≤ d,(∀i,ao (ad b) i=0)/\(∀o,aC (ad b) o=S.2[o].1+∑ j∈C b,((ae S.2[o] j).1*n j+(ae S.2[o] j).2*(n j:ℤ)^2))/\(∀t,ad 0<=t->t<ad b->(∀i,|ao t i|<=(n i:ℤ))/\(∀o,|aC t o|<=(cf:ℤ))):=by
  intro b aE;induction b with
  | zero=>exact⟨dB.1,λo=>by simpa using dB.2 o,λ_ m F=>by omega⟩
  | succ b ih=>
   have⟨hu,aB,b3⟩:=ih (by omega);have⟨hu',hv',hbd'⟩:=fR b (by omega) hu aB;refine⟨hu',hv',λt dC fb=>?_⟩
   by_cases R:t<ad b
   . exact b3 t dC R
   . have f4:ad (b+1)=ad b+(2*n b+2):=by dsimp[ad];rw[ap];omega
     have:=hbd' (t-ad b) (by omega);rwa[show ad b+(t-ad b)=t by omega] at this
 have ey:ad d=V (g-1)+1:=by dsimp[ad];omega
 have cG:∀t,V (g-1)+1<=t->t<=T_pass->(∀i,ao t i=0)/\(∀o,aC t o=0):=by
  intro t dC fb
  induction t with
  | zero=>omega
  | succ t ih=>
   by_cases ai:t+1=V (g-1)+1
   . rw[ai,<-ey]
     refine⟨(dk d le_rfl).1,λo=>?_⟩;rw[(dk d le_rfl).2.1 o];have cN:=e8 d n S.2[o] (fm _ (a7 o.isLt));rw[cS (λj=>(ae S.2[o] j).1*(n j:ℤ)+(ae S.2[o] j).2*(n j:ℤ)^2) d] at cN;rw[<-cN];exact fQ _ (a7 o.isLt)
   . have⟨hu,aB⟩:=ih (by omega) (by omega)
     have bK:=ei t (by omega) (Or.inr (by omega))
     exact⟨λi=>by change ao t i+_=0;simp[hu i,bK.1],
      λo=>by change aC t o+_+_=0;simp[aB o,hu,bK.2.1,bK.2.2]⟩
 have e7:(∀i,ao (V (g-1)) i=0)/\(∀o,aC (V (g-1)) o=0):=by
  have⟨hu1,bF⟩:=cG (V (g-1)+1) le_rfl (by dsimp[T_pass];have:=ba (show g-1<g by omega);omega)
  have dZ:E (V (g-1))=aR[aR.length-1]'(by omega):=by
   have:=di (aR.length-1) (by omega);rwa[show t_ws+(aR.length-1)=V (g-1) by omega] at this
  have cj:(E (V (g-1))).uIdx=none/\(E (V (g-1))).wordStart=false/\(E (V (g-1))).wordUp=none:=by
   rw[dZ]
   have fI:aR[aR.length-1]'(by omega)=(if (d-1)+1<d then U (a6 d L (d-1)) (aZ d L ((d-1)+1)) else if L then {U (a6 d L (d-1)) (aJ L) with relP:=true} else {U (a6 d L (d-1)) (aJ L) with relQ:=true}):=by
    have bO:=dM (d-1) (by omega) (2*n (d-1)+1) (by omega)
    have fy:ad (d-1)+(2*n (d-1)+1)=V (g-1):=by
     have:ad d=ad (d-1)+(2*n (d-1)+2):=by
      conv_lhs=>rw[show d=(d-1)+1 by omega]
      dsimp[ad];rw[ap];omega
     omega
    rw[fy] at bO;rw[<-dZ,bO];have ez:aS (d-1)=(aI (n (d-1)) {U (aZ d L (d-1)) (aZ d L (d-1)) with uIdx:=some (d-1),uDelta:=1,wordUp:=some (d-1)}++[U (aZ d L (d-1)) (a6 d L (d-1))])++(aI (n (d-1)) {U (a6 d L (d-1)) (a6 d L (d-1)) with uIdx:=some (d-1),uDelta:=-1}++[if (d-1)+1<d then U (a6 d L (d-1)) (aZ d L ((d-1)+1)) else if L then {U (a6 d L (d-1)) (aJ L) with relP:=true} else {U (a6 d L (d-1)) (aJ L) with relQ:=true}]):=by simp[aS,cJ]
    rw[eZ ez,aT (by simp;omega),aT (by simp;omega)];simp[show 2*n (d-1)+1-(n (d-1)+1)-n (d-1)=0 by omega]
   rw[fI];rw[af (by omega)];cases L<;>exact⟨rfl,rfl,rfl⟩
  have hu0:∀i,ao (V (g-1)) i=0:=λi=>by
   have h:=hu1 i;change ao (V (g-1)) i+(if (E (V (g-1))).uIdx=some i.val then (E (V (g-1))).uDelta else 0)=0 at h;simp[cj.1] at h;exact h
  refine⟨hu0,λo=>?_⟩;have h:=bF o;change aC (V (g-1)) o+(∑ i:Fin d,(ae S.2[o] i.val).2*ao (V (g-1)) i)+(if (E (V (g-1))).wordStart then S.2[o].1 else match (E (V (g-1))).wordUp with|some i=>(ae S.2[o] i).1-(ae S.2[o] i).2|none=>0)=0 at h;simp[hu0,cj.2.1,cj.2.2] at h;exact h
 have cC:∀t < T_pass,(∀i:Fin d,|ao t i|<=(ar (t+1):ℤ)/\|ao t i|<=(aK (t+1):ℤ))/\(∀o:Fin k,|aC t o|<=(ar (t+1):ℤ)/\|aC t o|<=(aK (t+1):ℤ)):=by
  intro t ax
  by_cases m:t<=t_ws
  . have⟨hu,aB⟩:=dF t m;exact⟨λi=>by simp[hu i],λo=>by simp[aB o]⟩
  . by_cases F:V (g-1)<=t
    . have⟨hu,aB⟩:=if ai:t=V (g-1) then ai ▸ e7 else cG t (by omega) (by omega)
      exact⟨λi=>by simp[hu i],λo=>by simp[aB o]⟩
    . have dw:ad 0=t_ws+1:=by simp[ad]
      have⟨hu_b,hv_b⟩:=(dk d le_rfl).2.2 t (by omega) (by omega);have ev:H g<t+1:=by have:=(aY g).1;have:=(aY g).2.1;omega
      have⟨bz,b2⟩:=d6 g (t+1) aP le_rfl ev (by omega)
      have b6:7*2^g<=t+1-1-H g:=by
       have:=(aY g).1;have:=(aY g).2.1;omega
      have d5:(64:ℤ)^(7*2^g)<=(64:ℤ)^(t+1-1-H g):=by
       exact_mod_cast am (by norm_num) b6
      have dv:(64:ℤ)^(7*2^g)<=ar (t+1):=W d5 (by exact_mod_cast bz);have dN:(64:ℤ)^(7*2^g)<=aK (t+1):=W d5 (by exact_mod_cast b2)
      have d4:∀i:Fin d,(n i:ℤ)<=(aN:ℤ):=λi=>by
       have:=dt (f:=n) (λ_ _=>cI _) (al.mpr i.isLt);dsimp[aN];omega
      have dX:(cf:ℤ)<=(aN:ℤ):=by dsimp[aN];omega
      exact⟨λi=>⟨W (hu_b i) (W (d4 i) (W cK dv)),W (hu_b i) (W (d4 i) (W cK dN))⟩,λo=>⟨W (hv_b o) (W dX (W cK dv)),W (hv_b o) (W dX (W cK dN))⟩⟩
 let bZ:ℕ->ℕ:=λt=>2*(ar t+a3 t+a1 t+aK t+a5 t+a2 t)+1;let az:ℕ:=∑ t∈C T_pass,bZ t;let au:ℕ:=T_pass+az
 have gc:1<=az:=by
  have bO:0∈C T_pass:=al.mpr (by dsimp[T_pass,V];have:=aO g 2 (by norm_num);omega);have bn:bZ 0<=az:=dt (f:=bZ) (λ_ _=>cI _) bO;exact W (by dsimp[bZ];omega) bn
 let b7:ℤ:=(az:ℤ)+(aN:ℤ)+(2:ℤ)^(168*2^g)+1;let bV:ℕ->ℤ:=λt=>∑ s∈C t,(bZ s:ℤ);let bD:ℕ->Fin bB:=λt=>if t<T_pass then gx d (E t) else ⟨0,cW d⟩
 let cg:ℕ->ℤ:=λt=>if t<T_pass then bV t else (az:ℤ)-(t-T_pass:ℤ)
 let aA:ℕ->ℕ->ℤ:=λt v=>
  if t<T_pass then
   if v=aD d k then ar t
   else if v=bb d k then a3 t
   else if v=be d k then a1 t
   else if v=q6Var d k then aK t
   else if v=bi d k then a5 t
   else if v=bo d k then a2 t
   else if v=rPVar d k then bm t
   else bl t
  else 0
 let q:ℕ->Fin (N S).1->ℤ:=λt w=>
  if m:w.val<d then if t<T_pass then ao t ⟨w.val,m⟩ else 0
  else if F:w.val<d+k then if t<T_pass then aC t ⟨w.val-d,by omega⟩ else 0
  else if w.val=db d k then if t<T_pass then bL t else 0
  else if w.val<=aH d k then aA t w.val
  else if w.val=bG d k then cg t
  else if w.val=bw d k then b7
  else if w.val-(d+k+11)=(bD t).val then 1 else 0
 have ci:∀t (i:Fin d),q t ⟨cl i.val,by dsimp[cl];omega⟩=if t<T_pass then ao t i else 0:=λt i=>by simp[q,cl,i.isLt]
 have cy:∀t (o:Fin k),q t ⟨dQ d o.val,by dsimp[dQ];omega⟩=if t<T_pass then aC t o else 0:=λt o=>by simp[q,dQ,show¬d+o.val<d by omega,show d+o.val<d+k by omega]
 have cM:∀t,q t ⟨db d k,by dsimp[db];omega⟩=if t<T_pass then bL t else 0:=λt=>by simp[q,db]
 have c5:∀t v (bF:aD d k<=v) (a9:v<=aH d k),q t ⟨v,by dsimp[aH] at a9;omega⟩=aA t v:=λt v bF a9=>by
   dsimp[q,aD,db,aH] at bF a9 ⊢;simp[show¬v<d by omega,show¬v<d+k by omega,show v≠d+k by omega,a9]
 have cP:∀t,q t ⟨bG d k,by dsimp[bG];omega⟩=cg t:=λt=>by
   dsimp only[q];rw[fC (show¬bG d k<d by dsimp[bG];omega),fC (show¬bG d k<d+k by dsimp[bG];omega),af (show bG d k≠db d k by dsimp[bG,db];omega),af (show¬bG d k<=aH d k by dsimp[bG,aH];omega),ay rfl]
 have b9:∀t,q t ⟨bw d k,by dsimp[bw];omega⟩=b7:=λt=>by
   dsimp only[q];rw[fC (show¬bw d k<d by dsimp[bw];omega),fC (show¬bw d k<d+k by dsimp[bw];omega),af (show bw d k≠db d k by dsimp[bw,db];omega),af (show¬bw d k<=aH d k by dsimp[bw,aH];omega),af (show bw d k≠bG d k by dsimp[bw,bG];omega),ay rfl]
 have da:∀t (j:Fin bB),q t ⟨a0 d k j.val,by dsimp[a0];omega⟩=if j=bD t then 1 else 0:=λt j=>by
   dsimp only[q];rw[fC (show¬a0 d k j.val<d by dsimp[a0];omega),fC (show¬a0 d k j.val<d+k by dsimp[a0];omega),af (show a0 d k j.val≠db d k by dsimp[a0,db];omega),af (show¬a0 d k j.val<=aH d k by dsimp[a0,aH];omega),af (show a0 d k j.val≠bG d k by dsimp[a0,bG];omega),af (show a0 d k j.val≠bw d k by dsimp[a0,bw];omega)];simp only[a0,bU,j5]
 have eb:∀t < au,∀w:Fin (N S).1,w.val≠bw d k->w.val≠bG d k->|q t w|<=b7:=by
  intro t ax w cQ cE
  have bs:(2:ℤ)^(168*2^g)<=b7:=by
   have e2:(0:ℤ)<=az:=aX az;have dS:(0:ℤ)<=aN:=aX aN;change (2:ℤ)^(168*2^g)<=(az:ℤ)+(aN:ℤ)+(2:ℤ)^(168*2^g)+1;linarith
  have fO:(1:ℤ)<=b7:=by
   have e2:(0:ℤ)<=az:=aX az;have dS:(0:ℤ)<=aN:=aX aN;have cm:(0:ℤ)<=(2:ℤ)^(168*2^g):=fu (by norm_num) _;change (1:ℤ)<=(az:ℤ)+(aN:ℤ)+(2:ℤ)^(168*2^g)+1;linarith
  have cx:0<=b7:=by linarith
  by_cases m:w.val<d
  . rw[show w=⟨cl w.val,by dsimp[cl];omega⟩ from rfl,ci t ⟨w.val,m⟩]
    split_ifs with R
    . have b3:=cC t R
      have cs:(ar (t+1):ℤ)<=(2:ℤ)^(168*2^g):=by exact_mod_cast (cO (t+1) (by omega)).1
      exact W (b3.1 ⟨w.val,m⟩).1 (W cs bs)
    . simp[cx]
  . by_cases F:w.val<d+k
    . rw[show w=⟨dQ d (w.val-d),by dsimp[dQ];omega⟩ from ft (by dsimp[dQ];omega),cy t ⟨w.val-d,by omega⟩]
      split_ifs with R
      . have b3:=cC t R
        have cs:(ar (t+1):ℤ)<=(2:ℤ)^(168*2^g):=by exact_mod_cast (cO (t+1) (by omega)).1
        exact W (b3.2 ⟨w.val-d,by omega⟩).1 (W cs bs)
      . simp[cx]
    . by_cases bH:w.val=db d k
      . rw[show w=⟨db d k,by dsimp[db];omega⟩ from ft bH,cM]
        split_ifs with R
        . have b3:=(dP t R).1
          have cs:(ar (t+1):ℤ)<=(2:ℤ)^(168*2^g):=by exact_mod_cast (cO (t+1) (by omega)).1
          exact W b3 (W cs bs)
        . simp[cx]
      . by_cases cL:w.val<=aH d k
        . rw[show w=⟨w.val,w.isLt⟩ from rfl,c5 t w.val (by dsimp[aD,db] at bH ⊢;omega) cL]
          dsimp only[aA]
          by_cases R:t<T_pass
          . rw[ay R]
            have aE:=cO t (by omega);split_ifs
            . rw[ct (aX _)];exact W (by exact_mod_cast aE.1) bs
            . rw[ct (aX _)];exact W (by exact_mod_cast aE.2.1) bs
            . rw[ct (aX _)];exact W (by exact_mod_cast aE.2.2.1) bs
            . rw[ct (aX _)];exact W (by exact_mod_cast aE.2.2.2.1) bs
            . rw[ct (aX _)];exact W (by exact_mod_cast aE.2.2.2.2.1) bs
            . rw[ct (aX _)];exact W (by exact_mod_cast aE.2.2.2.2.2.1) bs
            . rw[ct (aX _)];exact W (by exact_mod_cast aE.2.2.2.2.2.2.1) bs
            . rw[ct (aX _)];exact W (by exact_mod_cast aE.2.2.2.2.2.2.2) bs
          . rw[af R];simp[cx]
        . have f2:d+k+11<=w.val:=by dsimp only[bw,bG,aH] at cL cQ cE;omega
          have ew:w.val-(d+k+11)<bB:=by have:=w.isLt;omega
          rw[show w=⟨a0 d k (w.val-(d+k+11)),by dsimp only[a0];omega⟩ from ft (by dsimp only[a0];omega),da t ⟨w.val-(d+k+11),ew⟩];split_ifs
          . simpa using fO
          . simpa using cx
 refine⟨λt=>q (t%au),λt=>?_⟩;let s:=t%au;let I:=(t+1)%au;have dV:s<au:=f3 t (by omega);have gq:au=T_pass+az:=rfl;have cq:0<T_pass:=by dsimp[T_pass,V];have:=aO g 2 (by norm_num);omega
 have ef:1<au:=by omega
 have bT:I=if s+1<au then s+1 else 0:=by
  dsimp[s,I]
  by_cases h:t%au+1<au
  . rw[ay h,kU,ck ef,ck h]
  . have ai:t%au+1=au:=by omega
    rw[af h,kU,ck ef,ai,Nat.mod_self]
 have d7:I<au:=by rw[bT];split_ifs<;>omega
 have fc:∀i:Fin d,q I ⟨cl i.val,by dsimp[cl];omega⟩=if s+1<T_pass then ao (s+1) i else 0:=λi=>by
  rw[ci I i,bT]
  by_cases m:s+1<au
  . rw[ay m]
  . rw[af m,ay cq,af (by omega)];rfl
 have eS:∀o:Fin k,q I ⟨dQ d o.val,by dsimp[dQ];omega⟩=if s+1<T_pass then aC (s+1) o else 0:=λo=>by
  rw[cy I o,bT]
  by_cases m:s+1<au
  . rw[ay m]
  . rw[af m,ay cq,af (by omega)];rfl
 have eu:q I ⟨db d k,by dsimp[db];omega⟩=if s+1<T_pass then bL (s+1) else 0:=by
  rw[cM I,bT]
  by_cases m:s+1<au
  . rw[ay m]
  . rw[af m,ay cq,af (by omega)];rfl
 have cb:∀(v:ℕ) (bF:aD d k<=v) (a9:v<=aH d k) (f:ℕ->ℕ),(∀r,aA r v=if r<T_pass then (f r:ℤ) else 0)->f 0=0->f T_pass=0->q I ⟨v,by dsimp[aH] at a9;omega⟩=if s<T_pass then (f (s+1):ℤ) else 0:=λv bF a9 f cu eE fF=>by
   rw[c5 I v bF a9,cu I,bT]
   by_cases m:s+1<au
   . rw[ay m]
     by_cases F:s+1<T_pass
     . rw[ay F,ay (show s<T_pass by omega)]
     . rw[af F]
       by_cases bH:s<T_pass
       . rw[ay bH,show s+1=T_pass by omega,fF];rfl
       . rw[af bH]
   . rw[af m,ay cq,af (show¬s<T_pass by omega),eE];rfl
 have ds:q I ⟨aD d k,by dsimp[aD];omega⟩=if s<T_pass then (ar (s+1):ℤ) else 0:=cb (aD d k) le_rfl (by dsimp[aD,aH];omega) ar (λr=>by dsimp only[aA];simp only[↓reduceIte]) cm.1 de.1
 have e6:q I ⟨bb d k,by dsimp[bb];omega⟩=if s<T_pass then (a3 (s+1):ℤ) else 0:=cb (bb d k) (by dsimp[aD,bb];omega) (by dsimp[bb,aH];omega) a3 (λr=>by dsimp only[aA];simp only[show bb d k≠aD d k by dsimp[aD,bb];omega,↓reduceIte]) cm.2.1 de.2.1
 have fi:q I ⟨be d k,by dsimp[be];omega⟩=if s<T_pass then (a1 (s+1):ℤ) else 0:=cb (be d k) (by dsimp[aD,be];omega) (by dsimp[be,aH];omega) a1 (λr=>by dsimp only[aA];simp only[show be d k≠aD d k by dsimp[aD,be];omega,show be d k≠bb d k by dsimp[bb,be];omega,↓reduceIte]) cm.2.2 de.2.2
 have dW:q I ⟨q6Var d k,by dsimp[q6Var];omega⟩=if s<T_pass then (aK (s+1):ℤ) else 0:=cb (q6Var d k) (by dsimp[aD,q6Var];omega) (by dsimp[q6Var,aH];omega) aK (λr=>by dsimp only[aA];simp only[show q6Var d k≠aD d k by dsimp[aD,q6Var];omega,show q6Var d k≠bb d k by dsimp[bb,q6Var];omega,show q6Var d k≠be d k by dsimp[be,q6Var];omega,↓reduceIte]) dd.1 c4.1
 have eB:q I ⟨bi d k,by dsimp[bi];omega⟩=if s<T_pass then (a5 (s+1):ℤ) else 0:=cb (bi d k) (by dsimp[aD,bi];omega) (by dsimp[bi,aH];omega) a5 (λr=>by dsimp only[aA];simp only[show bi d k≠aD d k by dsimp[aD,bi];omega,show bi d k≠bb d k by dsimp[bb,bi];omega,show bi d k≠be d k by dsimp[be,bi];omega,show bi d k≠q6Var d k by dsimp[q6Var,bi];omega,↓reduceIte]) dd.2.1 c4.2.1
 have fe:q I ⟨bo d k,by dsimp[bo];omega⟩=if s<T_pass then (a2 (s+1):ℤ) else 0:=cb (bo d k) (by dsimp[aD,bo];omega) (by dsimp[bo,aH];omega) a2 (λr=>by dsimp only[aA];simp only[show bo d k≠aD d k by dsimp[aD,bo];omega,show bo d k≠bb d k by dsimp[bb,bo];omega,show bo d k≠be d k by dsimp[be,bo];omega,show bo d k≠q6Var d k by dsimp[q6Var,bo];omega,show bo d k≠bi d k by dsimp[bi,bo];omega,↓reduceIte]) dd.2.2 c4.2.2
 have d9:∀j:Fin bB,(J S.1)[j]=aj[j]:=λ_=>rfl
 have eh:∀r:ℕ,aj[bD r]=if r<T_pass then E r else {U 0 0 with isWait:=true}:=by
  intro r
  by_cases R:r<T_pass
  . have Q:bD r=gx d (E r):=ay R
    exact((congrArg (λj:Fin bB=>aj[j]) Q).trans (hk (d1 r))).trans (ay R).symm
  . have Q:bD r=⟨0,cW d⟩:=af R
    exact((congrArg (λj:Fin bB=>aj[j]) Q).trans (fJ d)).trans (af R).symm
 have bQ:∀(v:ℕ) (bF:aD d k<=v) (a9:v<=aH d k) (f:ℕ->ℕ),(∀r,aA r v=if r<T_pass then (f r:ℤ) else 0)->∀r,q r ⟨v,by dsimp[aH] at a9;omega⟩=if r<T_pass then (f r:ℤ) else 0:=λv bF a9 f cu r=>(c5 r v bF a9).trans (cu r)
 have cZ:∀r,q r ⟨aD d k,by dsimp[aD];omega⟩=if r<T_pass then (ar r:ℤ) else 0:=bQ (aD d k) le_rfl (by dsimp[aD,aH];omega) ar (λr=>by dsimp only[aA];by_cases Q:r<T_pass<;>simp[Q])
 have dg:∀r,q r ⟨bb d k,by dsimp[bb];omega⟩=if r<T_pass then (a3 r:ℤ) else 0:=bQ (bb d k) (by dsimp[aD,bb];omega) (by dsimp[bb,aH];omega) a3 (λr=>by dsimp only[aA];by_cases Q:r<T_pass<;>simp[Q,aD,bb])
 have dj:∀r,q r ⟨be d k,by dsimp[be];omega⟩=if r<T_pass then (a1 r:ℤ) else 0:=bQ (be d k) (by dsimp[aD,be];omega) (by dsimp[be,aH];omega) a1 (λr=>by dsimp only[aA];by_cases Q:r<T_pass<;>simp[Q,aD,bb,be])
 have cR:∀r,q r ⟨q6Var d k,by dsimp[q6Var];omega⟩=if r<T_pass then (aK r:ℤ) else 0:=bQ (q6Var d k) (by dsimp[aD,q6Var];omega) (by dsimp[q6Var,aH];omega) aK (λr=>by dsimp only[aA];by_cases Q:r<T_pass<;>simp[Q,aD,bb,be,q6Var])
 have cU:∀r,q r ⟨bi d k,by dsimp[bi];omega⟩=if r<T_pass then (a5 r:ℤ) else 0:=bQ (bi d k) (by dsimp[aD,bi];omega) (by dsimp[bi,aH];omega) a5 (λr=>by dsimp only[aA];by_cases Q:r<T_pass<;>simp[Q,aD,bb,be,q6Var,bi])
 have cT:∀r,q r ⟨bo d k,by dsimp[bo];omega⟩=if r<T_pass then (a2 r:ℤ) else 0:=bQ (bo d k) (by dsimp[aD,bo];omega) (by dsimp[bo,aH];omega) a2 (λr=>by dsimp only[aA];by_cases Q:r<T_pass<;>simp[Q,aD,bb,be,q6Var,bi,bo])
 have cp:∀r,q r ⟨rPVar d k,by dsimp[rPVar];omega⟩=if r<T_pass then (bm r:ℤ) else 0:=bQ (rPVar d k) (by dsimp[aD,rPVar];omega) (by dsimp[rPVar,aH];omega) bm (λr=>by dsimp only[aA];by_cases Q:r<T_pass<;>simp[Q,aD,bb,be,q6Var,bi,bo,rPVar])
 have cw:∀r,q r ⟨aH d k,by dsimp[aH];omega⟩=if r<T_pass then (bl r:ℤ) else 0:=bQ (aH d k) (by dsimp[aD,aH];omega) le_rfl bl (λr=>by dsimp only[aA];by_cases Q:r<T_pass<;>simp[Q,aD,bb,be,q6Var,bi,bo,rPVar,aH])
 have fw:∀(cc co:Fin bB),cc=bD s->co=bD I->OMA.S_linear_constraint_loops_integer_termination.Step (N S).1 (N S).2 (q s) (q I):=by
  intro cc co dh hre_s';have bk:(J S.1)[cc]=if s<T_pass then E s else {U 0 0 with isWait:=true}:=(d9 cc).trans ((congrArg (λj:Fin bB=>aj[j]) dh).trans (eh s))
  have e0:((J S.1)[co]).src=if s+1<T_pass then (E (s+1)).src else 0:=by
   refine(congrArg GEdge.src ((d9 co).trans ((congrArg (λj:Fin bB=>aj[j]) hre_s').trans (eh I)))).trans ?_;rw[bT]
   by_cases m:s+1<au
   . rw[ay m];split_ifs<;>rfl
   . rw[af m,ay cq,af (by omega)];dsimp only[E,bC];simp[U]
  apply jV S (q s) (q I) cc co
  . intro j;rw[dh];exact da s j
  . intro j;rw[hre_s'];exact da I j
  . rw[bk,e0]
    by_cases m:s<T_pass
    . rw[ay m];exact eo s m
    . rw[af m,af (by omega)];rfl
  . intro v aB gl
    simp only[an,kq,bp] at aB
    have dL:∀(r:ℕ) (f:ℕ->ℕ),0<=if r<T_pass then (f r:ℤ) else 0:=λr f=>by
     by_cases Q:r<T_pass
     . rw[ay Q];exact aX _
     . rw[af Q]
    have bN:∀(v:ℕ) (aB:v<(N S).1) (f:ℕ->ℕ),(∀r,q r ⟨v,aB⟩=if r<T_pass then (f r:ℤ) else 0)->0<=q s ⟨v,aB⟩/\0<=q I ⟨v,aB⟩:=λv aB f h=>by
     rw[h s,h I];exact⟨dL s f,dL I f⟩
    rcases aB with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    . exact bN _ _ ar cZ
    . exact bN _ _ a3 dg
    . exact bN _ _ a1 dj
    . exact bN _ _ aK cR
    . exact bN _ _ a5 cU
    . exact bN _ _ a2 cT
    . exact bN _ _ bm cp
    . exact bN _ _ bl cw
  . intro Q;rw[bk] at Q
    change 1<=q s ⟨rPVar d k,_⟩;rw[cp s]
    by_cases m:s<T_pass
    . rw[ay m] at Q ⊢;exact_mod_cast hrelP s m Q
    . rw[af m] at Q;cases Q
  . intro Q;rw[bk] at Q
    change 1<=q s ⟨aH d k,_⟩;rw[cw s]
    by_cases m:s<T_pass
    . rw[ay m] at Q ⊢;exact_mod_cast hrelQ s m Q
    . rw[af m] at Q;cases Q
  . change q I ⟨aD d k,_⟩+q s ⟨rPVar d k,_⟩=64*q s ⟨aD d k,_⟩+_
    rw[ds,cp s,cZ s,bk]
    by_cases m:s<T_pass
    . simp only[m,↓reduceIte];exact_mod_cast (cV s m).1
    . simp only[m,↓reduceIte,U];norm_num
  . change q I ⟨bb d k,_⟩+q s ⟨rPVar d k,_⟩=128*q s ⟨bb d k,_⟩+_
    rw[e6,cp s,dg s,bk]
    by_cases m:s<T_pass
    . simp only[m,↓reduceIte];exact_mod_cast (cV s m).2.1
    . simp only[m,↓reduceIte,U];norm_num
  . change q I ⟨be d k,_⟩+q s ⟨rPVar d k,_⟩=256*q s ⟨be d k,_⟩+_
    rw[fi,cp s,dj s,bk]
    by_cases m:s<T_pass
    . simp only[m,↓reduceIte];exact_mod_cast (cV s m).2.2
    . simp only[m,↓reduceIte,U];norm_num
  . change q I ⟨q6Var d k,_⟩+q s ⟨aH d k,_⟩=64*q s ⟨q6Var d k,_⟩+_
    rw[dW,cw s,cR s,bk]
    by_cases m:s<T_pass
    . simp only[m,↓reduceIte];exact_mod_cast (dp s m).1
    . simp only[m,↓reduceIte,U];norm_num
  . change q I ⟨bi d k,_⟩+q s ⟨aH d k,_⟩=128*q s ⟨bi d k,_⟩+_
    rw[eB,cw s,cU s,bk]
    by_cases m:s<T_pass
    . simp only[m,↓reduceIte];exact_mod_cast (dp s m).2.1
    . simp only[m,↓reduceIte,U];norm_num
  . change q I ⟨bo d k,_⟩+q s ⟨aH d k,_⟩=256*q s ⟨bo d k,_⟩+_
    rw[fe,cw s,cT s,bk]
    by_cases m:s<T_pass
    . simp only[m,↓reduceIte];exact_mod_cast (dp s m).2.2
    . simp only[m,↓reduceIte,U];norm_num
  . change q I ⟨db d k,_⟩=q s ⟨db d k,_⟩+_
    rw[eu,cM,bk]
    by_cases m:s+1<T_pass
    . simp only[m,show s<T_pass by omega,↓reduceIte];rfl
    . by_cases F:s<T_pass
      . have ai:s+1=T_pass:=by omega
        simp only[m,F,↓reduceIte];have:bL (s+1)=0:=by rw[ai];exact ep
        change bL s+(E s).dz=0 at this;exact this.symm
      . simp only[m,F,↓reduceIte,U,a8]
  . intro i
    change q I ⟨cl i.val,_⟩=q s ⟨cl i.val,_⟩+_;rw[fc i,ci s i,bk]
    by_cases m:s+1<T_pass
    . simp only[m,show s<T_pass by omega,↓reduceIte];rfl
    . by_cases F:s<T_pass
      . have ai:s+1=T_pass:=by omega
        simp only[m,F,↓reduceIte];have:=(cG T_pass (by dsimp[T_pass];have:=ba (show g-1<g by omega);omega) le_rfl).1 i;rw[<-ai] at this;change ao s i+_=0 at this;exact this.symm
      . simp only[m,F,↓reduceIte,U,reduceCtorEq,a8]
  . intro o
    change q I ⟨dQ d o.val,_⟩=q s ⟨dQ d o.val,_⟩+(∑ i:Fin d,(ae S.2[o] i.val).2*q s ⟨cl i.val,_⟩)+_;rw[eS o,cy s o,bk]
    simp_rw [ci s]
    by_cases m:s+1<T_pass
    . simp only[m,show s<T_pass by omega,↓reduceIte];rfl
    . by_cases F:s<T_pass
      . have ai:s+1=T_pass:=by omega
        simp only[m,F,↓reduceIte];have:=(cG T_pass (by dsimp[T_pass];have:=ba (show g-1<g by omega);omega) le_rfl).2 o;rw[<-ai] at this;change aC s o+_+_=0 at this;exact this.symm
      . simp[m,F,U]
  . intro w
    rw[ds,dW]
    by_cases m:w.val<d
    . rw[show (⟨w.val,by omega⟩:Fin (N S).1)=⟨cl w.val,by dsimp[cl];omega⟩ from rfl,ci s ⟨w.val,m⟩]
      by_cases R:s<T_pass
      . rw[ay R,ay R,ay R];exact(cC s R).1 ⟨w.val,m⟩
      . rw[af R,af R,af R];simp
    . by_cases F:w.val<d+k
      . rw[show (⟨w.val,by omega⟩:Fin (N S).1)=⟨dQ d (w.val-d),by dsimp[dQ];omega⟩ from ft (by dsimp[dQ];omega),cy s ⟨w.val-d,by omega⟩]
        by_cases R:s<T_pass
        . rw[ay R,ay R,ay R];exact(cC s R).2 ⟨w.val-d,by omega⟩
        . rw[af R,af R,af R];simp
      . have ek:w.val=db d k:=by dsimp[db];omega
        rw[show (⟨w.val,by omega⟩:Fin (N S).1)=⟨db d k,by dsimp[db];omega⟩ from ft ek,cM s]
        by_cases R:s<T_pass
        . rw[ay R,ay R,ay R];exact dP s R
        . rw[af R,af R,af R];simp
  . change q I ⟨bw d k,_⟩=q s ⟨bw d k,_⟩;rw[b9,b9]
  . change 0<=q s ⟨bG d k,_⟩/\q s ⟨bG d k,_⟩<=q s ⟨bw d k,_⟩/\
     0<=q I ⟨bG d k,_⟩/\q I ⟨bG d k,_⟩<=q I ⟨bw d k,_⟩
    rw[cP,cP,b9,b9]
    have dD:∀r < au,0<=cg r/\cg r<=(az:ℤ):=λr Q=>by
     dsimp[cg];split_ifs with R
     . refine⟨d3 λ_ _=>aX _,?_⟩
       dsimp[bV,az];exact_mod_cast dc (gK (by omega)) (λ_ _ _=>cI _)
     . omega
    have d0:(az:ℤ)<=b7:=by
     have dS:(0:ℤ)<=aN:=aX aN;have cm:(0:ℤ)<=(2:ℤ)^(168*2^g):=fu (by norm_num) _;change (az:ℤ)<=(az:ℤ)+(aN:ℤ)+(2:ℤ)^(168*2^g)+1;linarith
    have m:=dD s dV;have F:=dD I d7;exact⟨m.1,W m.2 d0,F.1,W F.2 d0⟩
  . change q I ⟨bG d k,_⟩=q s ⟨bG d k,_⟩+
     2*(q s ⟨aD d k,_⟩+q s ⟨bb d k,_⟩+q s ⟨be d k,_⟩+q s ⟨q6Var d k,_⟩+q s ⟨bi d k,_⟩+q s ⟨bo d k,_⟩)+1 -
     2*(if cc.val=0 then 1 else 0)
    rw[dh,cP,cP,cZ s,dg s,dj s,cR s,cU s,cT s];dsimp[cg,bD]
    by_cases m:s<T_pass
    . have fB:=eA s m
      simp only[m,↓reduceIte,fB];have es:I=s+1:=by rw[bT,ay (by omega)]
      rw[es]
      by_cases F:s+1<T_pass
      . simp only[F,↓reduceIte,bV,ap,bZ];push_cast;ring
      . have ai:s+1=T_pass:=by omega
        rw[af F,ai,sub_self,sub_zero];have fK:(az:ℤ)=bV T_pass:=by simp[az,bV]
        rw[fK,<-ai,show bV (s+1)=bV s+(bZ s:ℤ) from ap _ s];dsimp[bZ];push_cast;ring
    . simp only[m,↓reduceIte]
      rw[bT]
      by_cases F:s+1<au
      . simp[F,show¬s+1<T_pass by omega];omega
      . simp[F,show 0<T_pass by dsimp[T_pass,V];have:=aO g 2 (by norm_num);omega,bV]
        omega
  . intro w cQ cE
    change |q s w|<=q s ⟨bw d k,_⟩/\|q I w|<=q I ⟨bw d k,_⟩;rw[b9,b9];exact⟨eb s dV w cQ cE,eb I d7 w cQ cE⟩
 exact fw (bD s) (bD I) rfl rfl
lemma jY (S:X) (g:1<=S.1) (d:∀e∈S.2,e.2.length<=S.1):
 S.HasSol ↔ OMA.S_linear_constraint_loops_integer_termination.NonTerminating (N S).1 (N S).2:=
 ⟨jL S g d,kp S g d⟩
end hA
namespace ax
open ex
def f7 (γ:ℤ) (d:ak (ℕ×ℤ×ℤ)):gL:=
 let k:=d.foldl (λg t=>max g (t.1+1)) 0
 (γ,(Z k).map λj=>
  (d.filter λt=>t.1=j).foldl (λa t=>(a.1+t.2.1,a.2+t.2.2)) (0,0))
lemma jM (g:ak (ℕ×ℤ×ℤ)) (d:ℕ):
 d<=g.foldl (λa t=>max a (t.1+1)) d:=by
 induction g generalizing d with
 | nil=>exact le_rfl
 | cons t ts ih=>
  exact W (gu _ _) (ih _)
lemma jx (d:ak (ℕ×ℤ×ℤ)) (k:ℕ) (t:ℕ×ℤ×ℤ) (g:t∈d):
 t.1+1<=d.foldl (λa u=>max a (u.1+1)) k:=by
 induction d generalizing k with
 | nil=>cases g
 | cons u us ih=>
  rcases an.mp g with rfl|m
  . exact W (hP _ _) (jM us _)
  . exact ih _ m
lemma jN (g:ak (ℕ×ℤ×ℤ)) (d k:ℕ) (m:d<=k) (o:∀t∈g,t.1<k):
 g.foldl (λa u=>max a (u.1+1)) d<=k:=by
 induction g generalizing d with
 | nil=>exact m
 | cons u us ih=>
  apply ih
  . exact max_le m (o u (fQ ..))
  . intro t q;exact o t (a1 _ q)
lemma jy (γ:ℤ) (g:ak (ℕ×ℤ×ℤ)) (d:ℕ) (h:∀t∈g,t.1<d):(f7 γ g).2.length<=d:=by
 simp only[f7,eA,List.length_range];exact jN g 0 d (cI d) h
lemma iv (d:ak (ℕ×ℤ×ℤ)) (j:ℕ) (a:ℤ×ℤ):(d.filter λt=>t.1=j).foldl (λp t=>(p.1+t.2.1,p.2+t.2.2)) a=(a.1+(d.map λt=>if t.1=j then t.2.1 else 0).sum,a.2+(d.map λt=>if t.1=j then t.2.2 else 0).sum):=by
 induction d generalizing a with
 | nil=>simp
 | cons t ts ih=>
  simp only[fv,bs,bz]
  by_cases h:t.1=j
  . simp only[h,decide_true,↓reduceIte,e6,ih,Prod.mk.injEq]
    constructor<;>ring
  . simp only[h,decide_false,aK,↓reduceIte,ih,Prod.mk.injEq]
    constructor<;>ring
lemma i0 (x:ℕ->ℕ) (γ:ℤ) (d:ak (ℕ×ℤ×ℤ)):
 gm x (f7 γ d)=γ+(d.map λt=>t.2.1*(x t.1:ℤ)+t.2.2*(x t.1:ℤ)^2).sum:=by
 let g:=d.foldl (λa t=>max a (t.1+1)) 0;have o:(f7 γ d).2.length<=g:=by simp[f7,g]
 rw[e8 g x (f7 γ d) o];dsimp only[f7];congr 1
 have C:∀j:Fin g,ae (γ,(Z g).map λj=>
   (d.filter λt=>t.1=j).foldl (λa t=>(a.1+t.2.1,a.2+t.2.2)) (0,0)) j=
  ((d.map λt=>if t.1=j.val then t.2.1 else 0).sum,(d.map λt=>if t.1=j.val then t.2.2 else 0).sum):=by
  intro j;unfold ae;rw[List.getD_eq_getElem _ _ (by simp[j.isLt]),List.getElem_map,List.getElem_range];have F:=iv d j.val (0,0);exact F.trans (by simp)
 rw[av rfl λj _=>by rw[C j]]
 have D:∀(k:ak (ℕ×ℤ×ℤ)),(∀t∈k,t.1<g)->∑ j:Fin g,((k.map λt=>if t.1=j.val then t.2.1 else 0).sum*(x j:ℤ)+(k.map λt=>if t.1=j.val then t.2.2 else 0).sum*(x j:ℤ)^2)=(k.map λt=>t.2.1*(x t.1:ℤ)+t.2.2*(x t.1:ℤ)^2).sum:=by
  intro k hL
  induction k with
  | nil=>simp
  | cons t ts ih=>
   have m:t.1<g:=hL t (fQ ..);have y:∀u∈ts,u.1<g:=λu q=>hL u (a1 _ q);simp only[bs,bz,j6]
   have E:∀j:Fin g,(if t.1=j.val then t.2.1 else 0)*(x j:ℤ)+(ts.map λu=>if u.1=j.val then u.2.1 else 0).sum*(x j:ℤ)+((if t.1=j.val then t.2.2 else 0)*(x j:ℤ)^2+(ts.map λu=>if u.1=j.val then u.2.2 else 0).sum*(x j:ℤ)^2)=((if t.1=j.val then t.2.1 else 0)*(x j:ℤ)+(if t.1=j.val then t.2.2 else 0)*(x j:ℤ)^2)+((ts.map λu=>if u.1=j.val then u.2.1 else 0).sum*(x j:ℤ)+(ts.map λu=>if u.1=j.val then u.2.2 else 0).sum*(x j:ℤ)^2):=by
    intro j;ring
   simp_rw [E]
   rw[bh,ih y];congr 1;rw[aQ ⟨t.1,m⟩]
   . simp
   . intro j _ H
     have w:t.1≠j.val:=λh=>H (ft h.symm);simp[w]
   . intro h;exact absurd (dk _) h
 exact D d (λt m=>Nat.lt_of_succ_le (jx d 0 t m))
def dd (S:X) (x:ℕ->ℕ):Prop:=∀e∈S.2,gm x e=0
def WF (S:X):Prop:=∀e∈S.2,e.2.length<=S.1
def Extends (S d:X):Prop:=S.1<=d.1/\∀e∈S.2,e∈d.2
lemma Extends.refl (S:X):Extends S S:=⟨le_rfl,λ_ h=>h⟩
lemma Extends.trans {g m d:X} (k:Extends g m) (o:Extends m d):
 Extends g d:=⟨W k.1 o.1,λe q=>o.2 e (k.2 e q)⟩
lemma d6 {S:X} (o:WF S) {x d:ℕ->ℕ} (h:∀i < S.1,x i=d i):
 dd S x ↔ dd S d:=by
 have m:∀e∈S.2,gm x e=gm d e:=by
  intro e g;have k:e.2.length<=S.1:=o e g;rw[e8 S.1 x e k,e8 S.1 d e k];congr 1;exact av rfl λi _=>by simp[h i.val i.isLt]
 exact forall₂_congr λe g=>by rw[m e g]
lemma jz {S:X} (m:WF S) {x:ℕ->ℕ} (k:dd S x):S.HasSol:=by
 let d:ℕ->ℕ:=λi=>if i<S.1 then x i else 0
 refine⟨d,λi g=>by simp[d,show¬i<S.1 by omega],?_⟩;exact(d6 m (λi g=>by simp[d,g])).mp k
lemma kN {S:X} (h:S.HasSol):∃x,dd S x:=by
 rcases h with⟨x,_,d⟩;exact⟨x,d⟩
def d7 (S:X) (γ:ℤ) (d:ak (ℕ×ℤ×ℤ)):X:=(S.1,f7 γ d :: S.2)
@[simp] lemma addEq_fst (S:X) (γ:ℤ) (d:ak (ℕ×ℤ×ℤ)):(d7 S γ d).1=S.1:=rfl
lemma bt (S:X) (γ:ℤ) (d:ak (ℕ×ℤ×ℤ)):
 Extends S (d7 S γ d):=
 ⟨le_rfl,λ_ h=>a1 _ h⟩
lemma dx {S:X} (k:WF S) (γ:ℤ) (d:ak (ℕ×ℤ×ℤ)) (m:∀t∈d,t.1<S.1):WF (d7 S γ d):=by
 intro e g;rcases an.mp g with rfl|h
 . exact jy γ d S.1 m
 . exact k e h
lemma cr (S:X) (γ:ℤ) (d:ak (ℕ×ℤ×ℤ)) (x:ℕ->ℕ):
 dd (d7 S γ d) x ↔
  γ+(d.map λt=>t.2.1*(x t.1:ℤ)+t.2.2*(x t.1:ℤ)^2).sum=0/\dd S x:=by
 simp only[dd,d7,an,forall_eq_or_imp,i0]
def bX (S:X) (u v z:ℕ):X:=
 let d:=S.1
 d7 (d7 (S.1+1,S.2) 0 [(d,1,0),(u,-1,0),(v,-1,0)])
  0 [(d,0,1),(u,0,-1),(v,0,-1),(z,-2,0)]
@[simp] lemma emitMulEq_fst (S:X) (u v z:ℕ):(bX S u v z).1=S.1+1:=rfl
lemma bY (S:X) (u v z:ℕ):Extends S (bX S u v z):=⟨fo S.1,λ_ h=>a1 _ (a1 _ h)⟩
lemma eS {S:X} (g:WF S) {u v z:ℕ} (q:u<S.1) (w:v<S.1) (o:z<S.1):WF (bX S u v z):=by
 have k:WF (S.1+1,S.2):=λe m=>W (g e m) (fo _);apply dx
 . apply dx k
   intro t d;simp at d;rcases d with rfl|rfl|rfl<;>omega
 . intro t d;simp at d;simp only[addEq_fst];rcases d with rfl|rfl|rfl|rfl<;>omega
lemma d8 {S:X} {u v z:ℕ} {x:ℕ->ℕ} (d:dd (bX S u v z) x):
 dd S x/\x z=x u*x v:=by
 rw[bX,cr,cr] at d;rcases d with⟨g,q,k⟩
 simp only[bs,ca,bz,cb] at q g;have m:(x S.1:ℤ)=(x u:ℤ)+(x v:ℤ):=by linarith
 have o:(x z:ℤ)=(x u:ℤ)*(x v:ℤ):=by
  have:(x S.1:ℤ)^2=((x u:ℤ)+(x v:ℤ))^2:=by rw[m]
  linarith
 exact⟨k,by exact_mod_cast o⟩
lemma dq {S:X} (k:WF S) {u v z:ℕ} (w:u<S.1) (y:v<S.1) (C:z<S.1) {x:ℕ->ℕ} (o:dd S x) (m:x z=x u*x v):
 ∃d,(∀i < S.1,d i=x i)/\dd (bX S u v z) d:=by
 let d:ℕ->ℕ:=λi=>if i=S.1 then x u+x v else x i
 have g:∀i < S.1,d i=x i:=λi q=>af (by omega);refine⟨d,g,?_⟩;rw[bX,cr,cr];refine⟨?_,?_,(d6 k g).mpr o⟩
 . simp only[bs,ca,bz,cb,
    d,↓reduceIte,af (by omega:u≠S.1),af (by omega:v≠S.1),
    af (by omega:z≠S.1),m,gv,Nat.cast_mul]
   ring
 . simp only[bs,ca,bz,cb,
    d,↓reduceIte,af (by omega:u≠S.1),af (by omega:v≠S.1),gv]
   ring
def dl (d m:ℕ) (k:ak ℕ) (g j:ℕ):ℕ:=if j<d then k.getD j g
 else if j-d< m then g+1+(j-d)
 else g
def bu (m g:ℕ) (e:DExpr) (S:X) (o:ak ℕ) (k:ℕ):
 X×ℕ×ℕ:=
 match e with
 | .var j=>
  let p:=S.1;let n:=S.1+1
  let d:=d7 (d7 (S.1+2,S.2)
   0 [(p,1,0),(dl m g o k j,-1,0)])
   0 [(n,1,0)]
  (d,p,n)
 | .const z=>
  let p:=S.1;let n:=S.1+1;let d:=d7 (S.1+2,S.2) (-z) [(p,1,0),(n,-1,0)]
  (d,p,n)
 | .add a b=>
  let (d,pa,na):=bu m g a S o k;let (S2,pb,nb):=bu m g b d o k;let p:=S2.1;let n:=S2.1+1
  let q:=d7 (d7 (S2.1+2,S2.2)
   0 [(p,1,0),(pa,-1,0),(pb,-1,0)])
   0 [(n,1,0),(na,-1,0),(nb,-1,0)]
  (q,p,n)
 | .sub a b=>
  let (d,pa,na):=bu m g a S o k;let (S2,pb,nb):=bu m g b d o k;let p:=S2.1;let n:=S2.1+1
  let q:=d7 (d7 (S2.1+2,S2.2)
   0 [(p,1,0),(pa,-1,0),(nb,-1,0)])
   0 [(n,1,0),(na,-1,0),(pb,-1,0)]
  (q,p,n)
 | .mul a b=>
  let (d,pa,na):=bu m g a S o k;let (S2,pb,nb):=bu m g b d o k;let w:=S2.1;let C:=S2.1+1;let D:=S2.1+2;let y:=S2.1+3;let p:=S2.1+4;let n:=S2.1+5;let q:=(S2.1+6,S2.2);let I:=bX q pa pb w;let J:=bX I na nb C;let F:=bX J pa nb D;let H:=bX F na pb y
  let E:=d7 (d7 H
   0 [(p,1,0),(w,-1,0),(C,-1,0)])
   0 [(n,1,0),(D,-1,0),(y,-1,0)]
  (E,p,n)
lemma jA (o m:ℕ) (e:DExpr) (S:X) (q:ak ℕ) (k:ℕ) (ai:WF S) (ag:∀j,dl o m q k j<S.1):
 let V:=bu o m e S q k
 Extends S V.1/\WF V.1/\V.2.1<V.1.1/\V.2.2<V.1.1/\
 (∀x,dd V.1 x->dd S x/\(x V.2.1:ℤ)-(x V.2.2:ℤ)=e.eval (λj=>x (dl o m q k j)))/\
 (∀x,dd S x->∃C,(∀i < S.1,C i=x i)/\dd V.1 C):=by
 induction e generalizing S with
 | var j=>
  have bh:dl o m q k j<S.1:=ag j;refine⟨⟨by simp[bu],λ_ h=>a1 _ (a1 _ h)⟩,?_,by simp[bu],by simp[bu],?_,?_⟩
  . have aj:WF (S.1+2,S.2):=λaa ab=>W (ai aa ab) (by omega)
    apply dx
    . apply dx aj;intro t y;simp at y;rcases y with rfl|rfl<;>omega
    . intro t y;simp at y;subst y;simp only[addEq_fst];omega
  . intro x D
    simp only[bu,cr,bs,ca,bz,cb] at D;rcases D with⟨aX,a0,an⟩
    refine⟨an,?_⟩;dsimp only[bu,DExpr.eval];have al:x (S.1+1)=0:=by omega
    have ba:x S.1=x (dl o m q k j):=by omega
    rw[ba,al];simp
  . intro x D
    let C:ℕ->ℕ:=λi=>if i=S.1 then x (dl o m q k j) else if i=S.1+1 then 0 else x i
    have av:∀i < S.1,C i=x i:=λi Q=>by simp[C,show i≠S.1 by omega,show i≠S.1+1 by omega]
    refine⟨C,av,?_⟩;simp only[bu,cr,bs,ca,bz,cb];refine⟨by simp[C],?_,(d6 ai av).mpr D⟩;simp only[C,↓reduceIte,af (by omega:dl o m q k j≠S.1),af (by omega:dl o m q k j≠S.1+1)];ring
 | const z=>
  refine⟨⟨by simp[bu],λ_ h=>a1 _ h⟩,?_,by simp[bu],by simp[bu],?_,?_⟩
  . have aj:WF (S.1+2,S.2):=λaa ab=>W (ai aa ab) (by omega)
    apply dx aj;intro t y;simp at y;rcases y with rfl|rfl<;>omega
  . intro x D
    simp only[bu,cr,bs,ca,bz,cb] at D;refine⟨D.2,?_⟩;dsimp only[bu,DExpr.eval];linarith [D.1]
  . intro x D
    let C:ℕ->ℕ:=λi=>if i=S.1 then z.toNat else if i=S.1+1 then (-z).toNat else x i
    have av:∀i < S.1,C i=x i:=λi Q=>by simp[C,show i≠S.1 by omega,show i≠S.1+1 by omega]
    refine⟨C,av,?_⟩;simp only[bu,cr,bs,ca,bz,cb];refine⟨?_,(d6 ai av).mpr D⟩;simp only[C,↓reduceIte,af (by omega:S.1+1≠S.1)];omega
 | add a b iha ihb=>
  dsimp only[bu];rcases iha S ai ag with⟨L,aH,aJ,aB,az,aF⟩
  set I:=(bu o m a S q k).1;set E:=(bu o m a S q k).2.1;set w:=(bu o m a S q k).2.2;have aG:∀j,dl o m q k j<I.1:=λj=>O (ag j) L.1;rcases ihb I aH aG with⟨J,ae,aL,aK,aI,aC⟩
  set d:=(bu o m b I q k).1;set F:=(bu o m b I q k).2.1;set H:=(bu o m b I q k).2.2;have aP:E<d.1:=O aJ J.1;have aN:w<d.1:=O aB J.1;refine⟨Extends.trans L (Extends.trans J ⟨by simp only[addEq_fst];omega,λ_ h=>a1 _ (a1 _ h)⟩),?_,by simp only[addEq_fst];omega,by simp only[addEq_fst];omega,?_,?_⟩
  . have aj:WF (d.1+2,d.2):=λaa ab=>W (ae aa ab) (by omega)
    apply dx
    . apply dx aj;intro t y;simp at y;rcases y with rfl|rfl|rfl<;>omega
    . intro t y;simp at y;simp only[addEq_fst];rcases y with rfl|rfl|rfl<;>omega
  . intro x D
    simp only[cr,bs,ca,bz,cb] at D;rcases D with⟨aX,a0,Z⟩
    rcases aI x Z with⟨R,aT⟩
    rcases az x R with⟨an,aV⟩
    exact⟨an,by dsimp[DExpr.eval];linarith⟩
  . intro x D
    rcases aF x D with⟨aE,al,R⟩
    rcases aC aE R with⟨g,aD,Z⟩
    let C:ℕ->ℕ:=λi=>
     if i=d.1 then g E+g F else if i=d.1+1 then g w+g H else g i
    have ax:∀i < d.1,C i=g i:=λi Q=>by
     simp[C,show i≠d.1 by omega,show i≠d.1+1 by omega]
    refine⟨C,λi Q=>by rw[ax i (by have:=L.1;have:=J.1;omega),
     aD i (by have:=L.1;omega),al i Q],?_⟩
    simp only[cr,bs,ca,bz,cb];refine⟨?_,?_,(d6 ae ax).mpr Z⟩
    . simp only[C,af (by omega:d.1+1≠d.1),↓reduceIte,
       af (by omega:w≠d.1),af (by omega:w≠d.1+1),
       af (by omega:H≠d.1),af (by omega:H≠d.1+1),gv];ring
    . simp only[C,↓reduceIte,
       af (by omega:E≠d.1),af (by omega:E≠d.1+1),
       af (by omega:F≠d.1),af (by omega:F≠d.1+1),gv];ring
 | sub a b iha ihb=>
  dsimp only[bu];rcases iha S ai ag with⟨L,aH,aJ,aB,az,aF⟩
  set I:=(bu o m a S q k).1;set E:=(bu o m a S q k).2.1;set w:=(bu o m a S q k).2.2;have aG:∀j,dl o m q k j<I.1:=λj=>O (ag j) L.1;rcases ihb I aH aG with⟨J,ae,aL,aK,aI,aC⟩
  set d:=(bu o m b I q k).1;set F:=(bu o m b I q k).2.1;set H:=(bu o m b I q k).2.2;have aP:E<d.1:=O aJ J.1;have aN:w<d.1:=O aB J.1;refine⟨Extends.trans L (Extends.trans J ⟨by simp only[addEq_fst];omega,λ_ h=>a1 _ (a1 _ h)⟩),?_,by simp only[addEq_fst];omega,by simp only[addEq_fst];omega,?_,?_⟩
  . have aj:WF (d.1+2,d.2):=λaa ab=>W (ae aa ab) (by omega)
    apply dx
    . apply dx aj;intro t y;simp at y;rcases y with rfl|rfl|rfl<;>omega
    . intro t y;simp at y;simp only[addEq_fst];rcases y with rfl|rfl|rfl<;>omega
  . intro x D
    simp only[cr,bs,ca,bz,cb] at D;rcases D with⟨aX,a0,Z⟩
    rcases aI x Z with⟨R,aT⟩
    rcases az x R with⟨an,aV⟩
    exact⟨an,by dsimp[DExpr.eval];linarith⟩
  . intro x D
    rcases aF x D with⟨aE,al,R⟩
    rcases aC aE R with⟨g,aD,Z⟩
    let C:ℕ->ℕ:=λi=>
     if i=d.1 then g E+g H else if i=d.1+1 then g w+g F else g i
    have ax:∀i < d.1,C i=g i:=λi Q=>by
     simp[C,show i≠d.1 by omega,show i≠d.1+1 by omega]
    refine⟨C,λi Q=>by rw[ax i (by have:=L.1;have:=J.1;omega),
     aD i (by have:=L.1;omega),al i Q],?_⟩
    simp only[cr,bs,ca,bz,cb];refine⟨?_,?_,(d6 ae ax).mpr Z⟩
    . simp only[C,af (by omega:d.1+1≠d.1),↓reduceIte,
       af (by omega:w≠d.1),af (by omega:w≠d.1+1),
       af (by omega:F≠d.1),af (by omega:F≠d.1+1),gv];ring
    . simp only[C,↓reduceIte,
       af (by omega:E≠d.1),af (by omega:E≠d.1+1),
       af (by omega:H≠d.1),af (by omega:H≠d.1+1),gv];ring
 | mul a b iha ihb=>
  dsimp only[bu];rcases iha S ai ag with⟨L,aH,aJ,aB,az,aF⟩
  set I:=(bu o m a S q k).1;set E:=(bu o m a S q k).2.1;set w:=(bu o m a S q k).2.2;have aG:∀j,dl o m q k j<I.1:=λj=>O (ag j) L.1;rcases ihb I aH aG with⟨J,ae,aL,aK,aI,aC⟩
  set d:=(bu o m b I q k).1;set F:=(bu o m b I q k).2.1;set H:=(bu o m b I q k).2.2;have aP:E<d.1:=O aJ J.1;have aN:w<d.1:=O aB J.1;set ar:X:=(d.1+6,d.2);set au:=bX ar E F d.1;set ao:=bX au w H (d.1+1);set ap:=bX ao E H (d.1+2);set aO:=bX ap w F (d.1+3);have M:ar.1=d.1+6:=rfl;have N:au.1=d.1+7:=by simp[au,M]
  have ad:ao.1=d.1+8:=by simp[ao,N]
  have aA:ap.1=d.1+9:=by simp[ap,ad]
  have bm:aO.1=d.1+10:=by simp[aO,aA]
  have bc:Extends d ar:=⟨by omega,λ_ h=>h⟩;have a9:Extends ar au:=bY ..
  have a7:Extends au ao:=bY ..
  have be:Extends ao ap:=bY ..
  have a4:Extends ap aO:=bY ..
  have a2:WF ar:=λaa ab=>W (ae aa ab) (by omega);have aZ:WF au:=eS a2 (by omega) (by omega) (by omega);have aY:WF ao:=eS aZ (by omega) (by omega) (by omega);have a3:WF ap:=eS aY (by omega) (by omega) (by omega);have a6:WF aO:=eS a3 (by omega) (by omega) (by omega);refine⟨Extends.trans L (Extends.trans J (Extends.trans bc (Extends.trans a9 (Extends.trans a7 (Extends.trans be (Extends.trans a4 ⟨le_rfl,λ_ h=>a1 _ (a1 _ h)⟩)))))),?_,by simp;omega,by simp;omega,?_,?_⟩
  . apply dx
    . apply dx a6;intro t y;simp at y;rcases y with rfl|rfl|rfl<;>omega
    . intro t y;simp at y;simp only[addEq_fst];rcases y with rfl|rfl|rfl<;>omega
  . intro x D
    simp only[cr,bs,ca,bz,cb] at D;rcases D with⟨bn,bk,aR⟩
    rcases d8 aR with⟨aQ,bf⟩
    rcases d8 aQ with⟨aS,bb⟩
    rcases d8 aS with⟨aU,bg⟩
    rcases d8 aU with⟨aW,a5⟩
    rcases aI x aW with⟨R,aT⟩
    rcases az x R with⟨an,aV⟩
    refine⟨an,?_⟩;dsimp only[DExpr.eval];have bo:(x d.1:ℤ)=x E*x F:=by exact_mod_cast a5
    have bi:(x (d.1+1):ℤ)=x w*x H:=by exact_mod_cast bg
    have bl:(x (d.1+2):ℤ)=x E*x H:=by exact_mod_cast bb
    have bj:(x (d.1+3):ℤ)=x w*x F:=by exact_mod_cast bf
    rw[<-aV,<-aT];linarith
  . intro x D
    rcases aF x D with⟨aE,al,R⟩
    rcases aC aE R with⟨g,aD,Z⟩
    let Y:ℕ->ℕ:=λi=>
     if i=d.1 then g E*g F
     else if i=d.1+1 then g w*g H
     else if i=d.1+2 then g E*g H
     else if i=d.1+3 then g w*g F
     else if i=d.1+4 then g E*g F+g w*g H
     else if i=d.1+5 then g E*g H+g w*g F
     else g i
    have U:∀i < d.1,Y i=g i:=λi Q=>by
     simp[Y,show i≠d.1 by omega,show i≠d.1+1 by omega,
      show i≠d.1+2 by omega,show i≠d.1+3 by omega,
      show i≠d.1+4 by omega,show i≠d.1+5 by omega]
    have aW:dd ar Y:=(d6 ae U).mpr Z
    rcases dq (u:=E) (v:=F) (z:=d.1) a2 (by rw[M];omega) (by rw[M];omega) (by rw[M];omega) aW (by
     simp[Y,U E aP,U F aL]) with⟨x4,hx4,aU⟩
    rcases dq (u:=w) (v:=H) (z:=d.1+1) aZ (by rw[N];omega) (by rw[N];omega) (by rw[N];omega) aU (by
     rw[hx4 (d.1+1) (by rw[M];omega),hx4 w (by rw[M];omega),hx4 H (by rw[M];omega)];simp[Y,U w aN,U H aK]) with⟨x5,hx5,aS⟩
    rcases dq (u:=E) (v:=H) (z:=d.1+2) aY (by rw[ad];omega) (by rw[ad];omega) (by rw[ad];omega) aS (by
     rw[hx5 (d.1+2) (by rw[N];omega),hx5 E (by rw[N];omega),hx5 H (by rw[N];omega),hx4 (d.1+2) (by rw[M];omega),hx4 E (by rw[M];omega),hx4 H (by rw[M];omega)];simp[Y,U E aP,U H aK]) with⟨x6,hx6,aQ⟩
    rcases dq (u:=w) (v:=F) (z:=d.1+3) a3 (by rw[aA];omega) (by rw[aA];omega) (by rw[aA];omega) aQ (by
     rw[hx6 (d.1+3) (by rw[ad];omega),hx6 w (by rw[ad];omega),hx6 F (by rw[ad];omega),hx5 (d.1+3) (by rw[N];omega),hx5 w (by rw[N];omega),hx5 F (by rw[N];omega),hx4 (d.1+3) (by rw[M];omega),hx4 w (by rw[M];omega),hx4 F (by rw[M];omega)];simp[Y,U w aN,U F aL]) with⟨x7,hx7,aR⟩
    have am:∀i < d.1+6,x7 i=Y i:=λi Q=>by
     rw[hx7 i (by rw[aA];omega),hx6 i (by rw[ad];omega),hx5 i (by rw[N];omega),hx4 i (by rw[M];omega)]
    refine⟨x7,λi Q=>by
     rw[am i (by have:=L.1;have:=J.1;omega),U i (by have:=L.1;have:=J.1;omega),aD i (by have:=L.1;omega),al i Q],?_⟩
    simp only[cr,bs,ca,bz,cb];refine⟨?_,?_,aR⟩
    . rw[am (d.1+5) (by omega),am (d.1+2) (by omega),am (d.1+3) (by omega)];simp[Y];ring
    . rw[am (d.1+4) (by omega),am d.1 (by omega),am (d.1+1) (by omega)];simp[Y];ring
def cY (o k:ℕ) (e:DExpr) (S:X) (q:ak ℕ):X:=
 let g:=S.1;let m:=d7 (S.1+1+k,S.2) 0 [(g,1,0)];let d:=bu o k e m q g
 d7 d.1 0 [(d.2.1,1,0),(d.2.2,-1,0)]
lemma gH (d g:ℕ) (e:DExpr) (S:X) (k:ak ℕ) (R:WF S) (au:k.length=d) (N:∀a∈k,a<S.1):
 Extends S (cY d g e S k)/\WF (cY d g e S k)/\
 (∀x,dd (cY d g e S k) x->dd S x/\∃w:Fin g->ℕ,e.eval (λj=>
   if j<d then x (k.getD j S.1)
   else if o:j-d<g then w ⟨j-d,o⟩
   else 0)=0)/\
 (∀x,dd S x->(∃w:Fin g->ℕ,e.eval (λj=>
   if j<d then x (k.getD j S.1)
   else if o:j-d<g then w ⟨j-d,o⟩
   else 0)=0)->
  ∃x',(∀i < S.1,x' i=x i)/\dd (cY d g e S k) x'):=by
 let m:=S.1;let q:=d7 (S.1+1+g,S.2) 0 [(m,1,0)];have aa:WF q:=dx (S:=(S.1+1+g,S.2)) (λag ae=>W (R ag ae) (by omega)) 0 [(m,1,0)] (λt D=>by simp at D;subst D;simp[m];omega)
 have Y:∀j,j<d->k.getD j m<S.1+1+g:=by
  intro j _
  by_cases o:j<k.length
  . rw[List.getD_eq_getElem _ _ o]
    exact O (N _ (a7 o)) (by omega)
  . rw[j4 _ _ (cj o)];omega
 have V:∀j,dl d g k m j<q.1:=by
  intro j;unfold dl;dsimp only[q,d7];split_ifs with h1 h2
  . exact Y j h1
  . omega
  . omega
 rcases jA d g e q k m aa V with⟨ao,aj,ax,av,U,ar⟩
 have ab:Extends S q:=⟨by simp[q];omega,λ_ h=>a1 _ h⟩;have ai:Extends q (cY d g e S k):=Extends.trans ao (bt ..);refine⟨Extends.trans ab ai,?_,?_,?_⟩
 . apply dx aj;intro t D;simp at D;rcases D with rfl|rfl<;>assumption
 . intro x I
   rw[cY,cr] at I;rcases I with⟨al,F⟩
   simp only[bs,ca,bz,cb] at al;rcases U x F with⟨H,J⟩
   rw[cr] at H;rcases H with⟨ap,Z⟩
   simp only[bs,ca,bz,cb] at ap;have ad:x m=0:=by omega
   refine⟨Z,λi=>x (m+1+i.val),?_⟩
   have M:(λj=>x (dl d g k m j))=(λj=>if j<d then x (k.getD j S.1) else if o:j-d<g then x (m+1+(j-d)) else 0):=by
    funext j;unfold dl;split_ifs with h1 h2<;>simp[ad,m]
   rw[<-M,<-J];linarith
 . rintro x I ⟨w,hw⟩
   let y:ℕ->ℕ:=λi=>
    if i<S.1 then x i
    else if i=S.1 then 0
    else if C:i-(S.1+1)<g then w ⟨i-(S.1+1),C⟩
    else 0
   have L:∀i < S.1,y i=x i:=λi C=>by simp[y,C]
   have H:dd q y:=by
    rw[cr];refine⟨?_,(d6 R L).mpr I⟩;simp[y,m]
   rcases ar y H with⟨E,Q,F⟩
   refine⟨E,λi C=>by rw[Q i (by dsimp[q,d7];omega),L i C],?_⟩;rw[cY,cr];refine⟨?_,F⟩;rcases U E F with⟨_,J⟩
   have M:(λj=>E (dl d g k m j))=(λj=>if j<d then x (k.getD j S.1) else if o:j-d<g then w ⟨j-d,o⟩ else 0):=by
    funext j;rw[Q _ (V j)];unfold dl;split_ifs with h1 h2
    . have o:j<k.length:=by omega
      rw[List.getD_eq_getElem _ _ o,L _ (N _ (a7 o))]
    . have am:¬(m+1+(j-d)<S.1):=by omega
      have an:m+1+(j-d)≠S.1:=by omega
      simp[y,am,an,m,h2]
    . simp[y,m]
   simp only[bs,ca,bz,cb]
   have:(E (bu d g e q k m).2.1:ℤ)-(E (bu d g e q k m).2.2:ℤ)=0:=by
    rw[J,M,hw]
   linarith
noncomputable def i9:ℕ:=Classical.choose f5
noncomputable def ku:DExpr:=Classical.choose (Classical.choose_spec f5)
lemma ho (a b c:ℕ):
 c=a^b ↔∃w:Fin i9->ℕ,ku.eval (λj=>
  match j with|0=>c|1=>a|2=>b|j+3=>if h:j< i9 then w ⟨j,h⟩ else 0)=0:=
 Classical.choose_spec (Classical.choose_spec f5) a b c
noncomputable def h6:ℕ:=Classical.choose fZ
noncomputable def jZ:DExpr:=Classical.choose (Classical.choose_spec fZ)
lemma g1 (a b:ℕ):
 bT a b ↔∃w:Fin h6->ℕ,jZ.eval (λj=>
  match j with|0=>a|1=>b|j+2=>if h:j<h6 then w ⟨j,h⟩ else 0)=0:=
 Classical.choose_spec (Classical.choose_spec fZ) a b
noncomputable def et (S:X) (c a b:ℕ):X:=cY 3 i9 ku S [c,a,b]
noncomputable def aw (S:X) (a b:ℕ):X:=cY 2 h6 jZ S [a,b]
lemma g5 {S:X} {c a b:ℕ} (q:WF S) (M:c<S.1) (L:a<S.1) (J:b<S.1):
 Extends S (et S c a b)/\WF (et S c a b)/\
 (∀x,dd (et S c a b) x->dd S x/\x c=x a^x b)/\
 (∀x,dd S x->x c=x a^x b->∃x',(∀i < S.1,x' i=x i)/\dd (et S c a b) x'):=by
 have y:∀v∈([c,a,b]:ak ℕ),v<S.1:=by
  intro v o;simp at o;rcases o with rfl|rfl|rfl<;>assumption
 rcases gH 3 i9 ku S [c,a,b] q rfl y with⟨w,H,E,F⟩
 have m:∀(x:ℕ->ℕ) (d:Fin i9->ℕ),(λj=>if j<3 then x (([c,a,b]:ak ℕ).getD j S.1) else if C:j-3< i9 then d ⟨j-3,C⟩ else 0)=(λj=>match j with
   | 0=>x c
   | 1=>x a
   | 2=>x b
   | j+3=>if h:j< i9 then d ⟨j,h⟩ else 0):=by
  intro x d;funext j;match j with
  | 0=>simp|1=>simp|2=>simp|j+3=>simp
 refine⟨w,H,?_,?_⟩
 . intro x g;rcases E x g with⟨I,d,k⟩
   rw[m] at k;exact⟨I,(ho _ _ _).mpr ⟨d,k⟩⟩
 . intro x g D
   rcases (ho _ _ _).mp D with⟨d,k⟩
   exact F x g ⟨d,by rwa[m]⟩
lemma cH {S:X} {a b:ℕ} (E:WF S) (L:a<S.1) (J:b<S.1):
 Extends S (aw S a b)/\WF (aw S a b)/\
 (∀x,dd (aw S a b) x->dd S x/\bT (x a) (x b))/\
 (∀x,dd S x->bT (x a) (x b)->∃x',(∀i < S.1,x' i=x i)/\dd (aw S a b) x'):=by
 have w:∀v∈([a,b]:ak ℕ),v<S.1:=by
  intro v o;simp at o;rcases o with rfl|rfl<;>assumption
 rcases gH 2 h6 jZ S [a,b] E rfl w with⟨q,I,F,H⟩
 have m:∀(x:ℕ->ℕ) (d:Fin h6->ℕ),(λj=>if j<2 then x (([a,b]:ak ℕ).getD j S.1) else if y:j-2<h6 then d ⟨j-2,y⟩ else 0)=(λj=>match j with
   | 0=>x a
   | 1=>x b
   | j+2=>if h:j<h6 then d ⟨j,h⟩ else 0):=by
  intro x d;funext j;match j with
  | 0=>simp|1=>simp|j+2=>simp
 refine⟨q,I,?_,?_⟩
 . intro x g;rcases F x g with⟨D,d,k⟩
   rw[m] at k;exact⟨D,(g1 _ _).mpr ⟨d,k⟩⟩
 . intro x g C
   rcases (g1 _ _).mp C with⟨d,k⟩
   exact H x g ⟨d,by rwa[m]⟩
lemma fL:Primrec₂ ((.+·):ℤ->ℤ->ℤ):=by
 have F:∀n:ℕ,(2*n).div2=n:=λn=>by rw[is];omega
 have L:∀n:ℕ,(2*n+1).div2=n:=λn=>by rw[is];omega
 have H:∀n:ℕ,(2*n).bodd=false:=λn=>by simp[it]
 have J:∀n:ℕ,(2*n+1).bodd=true:=λn=>by simp[kO,it]
 have C:∀n:ℕ,aA (Int.ofNat n)=2*n:=λn=>by
  change Function.uncurry gB (Sum.elim (Prod.mk false) (Prod.mk true) (Sum.inl n))=2*n;simp[Function.uncurry,gB]
 have q:∀n:ℕ,aA (dY n)=2*n+1:=λn=>by
  change Function.uncurry gB (Sum.elim (Prod.mk false) (Prod.mk true) (Sum.inr n))=2*n+1;simp[Function.uncurry,gB]
 let w:ℕ×ℕ->ℕ:=λp=>
  let g:=p.1.div2;let d:=p.2.div2
  match p.1.bodd,p.2.bodd with
  | false,false=>2*(g+d)
  | true,true=>2*(g+d+1)+1
  | false,true=>if d<g then 2*(g-(d+1)) else 2*(d-g)+1
  | true,false=>if g<d then 2*(d-(g+1)) else 2*(g-d)+1
 have N:G w:=by
  have k:G λp:ℕ×ℕ=>p.1.div2:=gN.comp D;have m:G λp:ℕ×ℕ=>p.2.div2:=gN.comp y;have V:G λp:ℕ×ℕ=>p.1.bodd:=il.comp D;have M:G λp:ℕ×ℕ=>p.2.bodd:=il.comp y;have U:G λp:ℕ×ℕ=>2*(p.1.div2+p.2.div2):=aP.comp (o 2) (I.comp k m);have Y:G λp:ℕ×ℕ=>2*(p.1.div2+p.2.div2+1)+1:=bn.comp (aP.comp (o 2) (bn.comp (I.comp k m)))
  have R:G λp:ℕ×ℕ=>
   if p.2.div2<p.1.div2 then 2*(p.1.div2-(p.2.div2+1)) else 2*(p.2.div2-p.1.div2)+1:=
   b3 (ha.comp m k) (aP.comp (o 2) (gd.comp k (bn.comp m))) (bn.comp (aP.comp (o 2) (gd.comp m k)))
  have Q:G λp:ℕ×ℕ=>
   if p.1.div2<p.2.div2 then 2*(p.2.div2-(p.1.div2+1)) else 2*(p.1.div2-p.2.div2)+1:=
   b3 (ha.comp k m) (aP.comp (o 2) (gd.comp m (bn.comp k))) (bn.comp (aP.comp (o 2) (gd.comp k m)))
  exact(jq V (jq M Y Q) (jq M R U)).of_eq λp=>by
    dsimp only[w];cases p.1.bodd<;>cases p.2.bodd<;>rfl
 refine Primrec₂.encode_iff.1 (N.comp (E (b6.comp D) (b6.comp y)) |>.of_eq λ⟨a,b⟩=>?_)
 cases a with
 | ofNat g=>
  cases b with
  | ofNat d=>
   simp only[w,C,H,F];rw[show Int.ofNat g+Int.ofNat d=Int.ofNat (g+d) from rfl,C]
  | negSucc d=>
   simp only[w,C,q,H,J,F,L]
   by_cases h:d<g
   . simp only[h,↓reduceIte]
     rw[show Int.ofNat g+dY d=Int.ofNat (g-(d+1)) by change (g:ℤ)+-(d+1:ℤ)=↑(g-(d+1));omega,C]
   . simp only[h,↓reduceIte]
     rw[show Int.ofNat g+dY d=dY (d-g) by change (g:ℤ)+-(d+1:ℤ)=-(↑(d-g)+1);omega,q]
 | negSucc g=>
  cases b with
  | ofNat d=>
   simp only[w,C,q,H,J,F,L]
   by_cases h:g<d
   . simp only[h,↓reduceIte]
     rw[show dY g+Int.ofNat d=Int.ofNat (d-(g+1)) by change -(g+1:ℤ)+(d:ℤ)=↑(d-(g+1));omega,C]
   . simp only[h,↓reduceIte]
     rw[show dY g+Int.ofNat d=dY (g-d) by change -(g+1:ℤ)+(d:ℤ)=-(↑(g-d)+1);omega,q]
  | negSucc d=>
   simp only[w,q,J,L];rw[show dY g+dY d=dY (g+d+1) by change -(g+1:ℤ)+-(d+1:ℤ)=-(↑(g+d+1)+1);omega,q]
lemma ji {α:Type} [Primcodable α] (γ:ℤ) (d:α->ak (ℕ×ℤ×ℤ)) (m:G d):
 G λa=>f7 γ (d a):=by
 have w:G λa=>(d a).foldl (λg t=>max g (t.1+1)) 0:=b7 m (o 0) (ke.comp (D.comp y) (bn.comp (D.comp (y.comp y)))).to₂
 have C:Primrec₂ λ(a:α) (j:ℕ)=>
  ((d a).filter λt=>t.1=j).foldl (λp t=>(p.1+t.2.1,p.2+t.2.2)) (0,0):=by
  have H:G λq:α×ℕ=>
   (d q.1).foldl (λp t=>if t.1=q.2 then (p.1+t.2.1,p.2+t.2.2) else p) (0,0):=
   b7 (m.comp D) (o ((0:ℤ),(0:ℤ))) (b3 (b2.comp (D.comp (y.comp y)) (y.comp D)) (E (fL.comp (D.comp (D.comp y)) (D.comp (y.comp (y.comp y)))) (fL.comp (y.comp (D.comp y)) (y.comp (y.comp (y.comp y))))) (D.comp y)).to₂
  refine H.of_eq λ⟨a,j⟩=>?_
  have F:∀(k:ak (ℕ×ℤ×ℤ)) (g:ℤ×ℤ),k.foldl (λp t=>if t.1=j then (p.1+t.2.1,p.2+t.2.2) else p) g=(k.filter λt=>decide (t.1=j)).foldl (λp t=>(p.1+t.2.1,p.2+t.2.2)) g:=by
   intro k;induction k with
   | nil=>intro _;rfl
   | cons t ts ih=>
    intro g;simp only[e6,fv]
    by_cases h:t.1=j
    . simp[h,ih]
    . simp[h,ih]
  exact F (d a) (0,0)
 exact E (o γ) (bD (br.comp w) C)
lemma ce {α:Type} [Primcodable α] (γ:ℤ) (f:α->X) (d:α->ak (ℕ×ℤ×ℤ)) (g:G f) (k:G d):
 G λa=>d7 (f a) γ (d a):=
 E (D.comp g) (F.comp (ji γ d k) (y.comp g))
lemma dI:G λp:X×ℕ×ℕ×ℕ=>bX p.1 p.2.1 p.2.2.1 p.2.2.2:=by
 have m:G λp:X×ℕ×ℕ×ℕ=>p.1:=D;have k:G λp:X×ℕ×ℕ×ℕ=>p.2.1:=D.comp y;have g:G λp:X×ℕ×ℕ×ℕ=>p.2.2.1:=D.comp (y.comp y);have C:G λp:X×ℕ×ℕ×ℕ=>p.2.2.2:=y.comp (y.comp y);have d:G λp:X×ℕ×ℕ×ℕ=>p.1.1:=D.comp m;have q:G λp:X×ℕ×ℕ×ℕ=>(p.1.1+1,p.1.2):=E (bn.comp d) (y.comp m)
 have I:G λp:X×ℕ×ℕ×ℕ=>
  [(p.1.1,(1:ℤ),(0:ℤ)),(p.2.1,-1,0),(p.2.2.1,-1,0)]:=
  F.comp (E d (o (1,0))) (F.comp (E k (o (-1,0))) (F.comp (E g (o (-1,0))) (o [])))
 have H:=ce 0 _ _ q I
 have w:G λp:X×ℕ×ℕ×ℕ=>
  [(p.1.1,(0:ℤ),(1:ℤ)),(p.2.1,0,-1),(p.2.2.1,0,-1),(p.2.2.2,-2,0)]:=
  F.comp (E d (o (0,1))) (F.comp (E k (o (0,-1))) (F.comp (E g (o (0,-1))) (F.comp (E C (o (-2,0))) (o []))))
 exact ce 0 _ _ H w
lemma iM (d k j:ℕ):
 G λp:ak ℕ×ℕ=>dl d k p.1 p.2 j:=by
 unfold dl
 by_cases m:j<d
 . simp only[m,↓reduceIte]
   have q:G λp:ak ℕ×ℕ=>p.1[j]?:=Primrec.list_getElem?.comp D (o j);have w:G λp:ak ℕ×ℕ=>p.1[j]?.getD p.2:=jP.comp q y;exact w.of_eq λp=>by simp[List.getD_eq_getElem?_getD]
 . simp only[m,↓reduceIte]
   by_cases g:j-d<k
   . simp only[g,↓reduceIte]
     exact I.comp (bn.comp y) (o (j-d))
   . simp only[g,↓reduceIte]
     exact y
lemma iN (ag ab:ℕ) (e:DExpr):
 G λp:X×ak ℕ×ℕ=>bu ag ab e p.1 p.2.1 p.2.2:=by
 induction e with
 | var j=>
  have U:G λp:X×ak ℕ×ℕ=>p.1:=D;have au:G λp:X×ak ℕ×ℕ=>p.2.1:=D.comp y;have ao:G λp:X×ak ℕ×ℕ=>p.2.2:=y.comp y;have d:G λp:X×ak ℕ×ℕ=>p.1.1:=D.comp U;have g:G λp:X×ak ℕ×ℕ=>p.1.1+1:=bn.comp d;have Y:G λp:X×ak ℕ×ℕ=>(p.1.1+2,p.1.2):=E (I.comp d (o 2)) (y.comp U);have ai:=(iM ag ab j).comp (E au ao);have C:=F.comp (E d (o ((1:ℤ),(0:ℤ)))) (F.comp (E ai (o ((-1:ℤ),(0:ℤ)))) (o []));have w:=ce 0 _ _ Y C;have J:=F.comp (E g (o ((1:ℤ),(0:ℤ)))) (o []);have q:=ce 0 _ _ w J;exact E q (E d g)
 | const z=>
  have U:G λp:X×ak ℕ×ℕ=>p.1:=D;have d:G λp:X×ak ℕ×ℕ=>p.1.1:=D.comp U;have g:G λp:X×ak ℕ×ℕ=>p.1.1+1:=bn.comp d;have Y:G λp:X×ak ℕ×ℕ=>(p.1.1+2,p.1.2):=E (I.comp d (o 2)) (y.comp U);have C:=F.comp (E d (o ((1:ℤ),(0:ℤ)))) (F.comp (E g (o ((-1:ℤ),(0:ℤ)))) (o []));have w:=ce (-z) _ _ Y C;exact E w (E d g)
 | add a b iha ihb=>
  have m:=iha;have w:=D.comp m;have L:=D.comp (y.comp m);have N:=y.comp (y.comp m);have k:=ihb.comp (E w y);have q:=D.comp k;have Q:=D.comp (y.comp k);have M:=y.comp (y.comp k);have d:=D.comp q;have g:=bn.comp d;have Z:=E (I.comp d (o 2)) (y.comp q);have C:=F.comp (E d (o ((1:ℤ),(0:ℤ)))) (F.comp (E L (o ((-1:ℤ),(0:ℤ)))) (F.comp (E Q (o ((-1:ℤ),(0:ℤ)))) (o [])));have V:=ce 0 _ _ Z C;have J:=F.comp (E g (o ((1:ℤ),(0:ℤ)))) (F.comp (E N (o ((-1:ℤ),(0:ℤ)))) (F.comp (E M (o ((-1:ℤ),(0:ℤ)))) (o [])));have R:=ce 0 _ _ V J;exact E R (E d g)
 | sub a b iha ihb=>
  have m:=iha;have w:=D.comp m;have L:=D.comp (y.comp m);have N:=y.comp (y.comp m);have k:=ihb.comp (E w y);have q:=D.comp k;have Q:=D.comp (y.comp k);have M:=y.comp (y.comp k);have d:=D.comp q;have g:=bn.comp d;have Z:=E (I.comp d (o 2)) (y.comp q);have C:=F.comp (E d (o ((1:ℤ),(0:ℤ)))) (F.comp (E L (o ((-1:ℤ),(0:ℤ)))) (F.comp (E M (o ((-1:ℤ),(0:ℤ)))) (o [])));have V:=ce 0 _ _ Z C;have J:=F.comp (E g (o ((1:ℤ),(0:ℤ)))) (F.comp (E N (o ((-1:ℤ),(0:ℤ)))) (F.comp (E Q (o ((-1:ℤ),(0:ℤ)))) (o [])));have R:=ce 0 _ _ V J;exact E R (E d g)
 | mul a b iha ihb=>
  have m:=iha;have w:=D.comp m;have L:=D.comp (y.comp m);have N:=y.comp (y.comp m);have k:=ihb.comp (E w y);have q:=D.comp k;have Q:=D.comp (y.comp k);have M:=y.comp (y.comp k);have H:=D.comp q;have aa:=I.comp H (o 1);have ad:=I.comp H (o 2);have ae:=I.comp H (o 3);have d:=I.comp H (o 4);have g:=I.comp H (o 5);have R:=E (I.comp H (o 6)) (y.comp q);have ap:=dI.comp (E R (E L (E Q H)));have al:=dI.comp (E ap (E N (E M aa)));have am:=dI.comp (E al (E L (E M ad)));have aj:=dI.comp (E am (E N (E Q ae)));have C:=F.comp (E d (o ((1:ℤ),(0:ℤ)))) (F.comp (E H (o ((-1:ℤ),(0:ℤ)))) (F.comp (E aa (o ((-1:ℤ),(0:ℤ)))) (o [])));have ar:=ce 0 _ _ aj C;have J:=F.comp (E g (o ((1:ℤ),(0:ℤ)))) (F.comp (E ad (o ((-1:ℤ),(0:ℤ)))) (F.comp (E ae (o ((-1:ℤ),(0:ℤ)))) (o [])));have an:=ce 0 _ _ ar J;exact E an (E d g)
lemma f8 (m k:ℕ) (e:DExpr):
 G λp:X×ak ℕ=>cY m k e p.1 p.2:=by
 have d:G λp:X×ak ℕ=>p.1.1:=D.comp D;have q:=E (I.comp (bn.comp d) (o k)) (y.comp D);have C:=F.comp (E d (o ((1:ℤ),(0:ℤ)))) (o []);have H:=ce 0 _ _ q C;have g:=(iN m k e).comp (E H (E y d));have w:=F.comp (E (D.comp (y.comp g)) (o ((1:ℤ),(0:ℤ)))) (F.comp (E (y.comp (y.comp g)) (o ((-1:ℤ),(0:ℤ)))) (o []));exact ce 0 _ _ (D.comp g) w
lemma go:G λp:X×ℕ×ℕ×ℕ=>et p.1 p.2.1 p.2.2.1 p.2.2.2:=by
 have d:G λp:X×ℕ×ℕ×ℕ=>[p.2.1,p.2.2.1,p.2.2.2]:=F.comp (D.comp y) (F.comp (D.comp (y.comp y)) (F.comp (y.comp (y.comp y)) (o [])));exact(f8 3 i9 ku).comp (E D d)
lemma b5:G λp:X×ℕ×ℕ=>aw p.1 p.2.1 p.2.2:=by
 have d:G λp:X×ℕ×ℕ=>[p.2.1,p.2.2]:=F.comp (D.comp y) (F.comp (y.comp y) (o []));exact(f8 2 h6 jZ).comp (E D d)
end ax
namespace bL
open ex ax BigOperators
inductive RInstr:Type
 | halt
 | inc (r next:ℕ)
 | decjz (r nz z:ℕ)
deriving DecidableEq
abbrev aq:=RInstr
structure RState where
 pc:ℕ
 regs:ℕ->ℕ
abbrev fq:=RState
def bA (d:ak aq) (s:fq):Option fq:=match d[s.pc]? with
 | none=>none
 | some .halt=>none
 | some (.inc r nxt)=>
  some ⟨nxt,λj=>if j=r then s.regs r+1 else s.regs j⟩
 | some (.decjz r nz z)=>
  if s.regs r=0 then some ⟨z,s.regs⟩
  else some ⟨nz,λj=>if j=r then s.regs r-1 else s.regs j⟩
def aS (d:ak aq):ℕ->fq->Option fq
 | 0,s=>some s
 | t+1,s=>(bA d s).bind (aS d t)
def jr (d:ak aq):Prop:=∃T s,aS d T ⟨0,λ_=>0⟩=some s/\d[s.pc]?=some .halt
def ib (d:ak aq) (g:ℕ):Prop:=0<d.length/\0<g/\∀k∈d,match k with
  | .halt=>True
  | .inc r nxt=>r<g/\nxt<d.length
  | .decjz r nz z=>r<g/\nz<d.length/\z<d.length
lemma h7 (K x t b:ℕ):(x/(2^K)^t%(2^K)).testBit b=(decide (b<K) && x.testBit (t*K+b)):=by
 rw[<-gM,dJ K t]
 by_cases g:b<K
 . simp only[g,decide_true,Bool.true_and,bB]
   rw[fS,<-dP];congr 1;have k:2^K=2^b*2^(K-b):=by rw[<-fS];congr 1;omega
   set d:=x/2^(t*K);have m:d%(2^b*2^(K-b))/2^b=(d/2^b)%2^(K-b):=Nat.mod_mul_right_div_self d (2^b) (2^(K-b));rw[k,m,ko _ (dvd_pow_self 2 (by omega))]
 . simp only[g,decide_false,Bool.false_and]
   apply ff;exact O (f3 _ (da (by norm_num))) (am (by norm_num) (by omega))
lemma fw (K x t b:ℕ) (d:b<K):
 x.testBit (t*K+b)=(x/(2^K)^t%(2^K)).testBit b:=by
 rw[h7 K x t b];simp[d]
lemma k1 (K x t:ℕ):x/(2^K)^t%(2^K)<2^K:=f3 _ (da (by norm_num))
lemma kv {K:ℕ} (g:0<K) {x d:ℕ} (h:∀t,x/(2^K)^t%(2^K)=d/(2^K)^t%(2^K)):x=d:=by
 apply Nat.eq_of_testBit_eq;intro i
 have m:i=(i/K)*K+i%K:=by
  have k:=kF i K;rw[dJ] at k;exact k.symm
 rw[m,fw K x (i/K) (i%K) (f3 i g),fw K d (i/K) (i%K) (f3 i g),h (i/K)]
def a9 (B n:ℕ):ℕ:=∑ t∈C n,B^t
lemma ey (B n:ℕ) (d:2<=B):(B-1)*a9 B n+1=B^n:=by
 induction n with
 | zero=>simp[a9]
 | succ n ih=>
  simp only[a9,ap,mul_add,eX] at ih ⊢;have:(B-1)*B^n=B^n*B-B^n:=by rw[hK,eF,dJ]
  have g:B^n<=B^n*B:=Nat.le_mul_of_pos_right _ (by omega);omega
lemma f9 (K n t:ℕ) (D:0<K):
 a9 (2^K) n/(2^K)^t%(2^K)=if t<n then 1 else 0:=by
 set B:=2^K
 have d:2<=B:=by
  calc 2=2^1:=by norm_num
  _<=2^K:=am (by norm_num) D
 have k:0<B:=by omega
 by_cases g:t<n
 . simp only[g,↓reduceIte]
   have w:a9 B n=a9 B t+B^t*(1+B*a9 B (n-(t+1))):=by
    unfold a9;rw[show n=(t+1)+(n-(t+1)) by omega,gf,ap]
    have q:∑ x∈C (n-(t+1)),B^(t+1+x)=B^t*(B*∑ x∈C (n-(t+1)),B^x):=by
     rw[bI,bI];refine av rfl λx _=>by rw[fS,fS,pow_one];ring
    rw[bU,q];ring
   have m:a9 B t<B^t:=by
    have o:=ey B t d;have:a9 B t<=(B-1)*a9 B t:=eo _ (by omega);omega
   rw[w,eI _ _ (da k),cy m,gi,dX,ck (by omega:1<B)]
 . simp only[g,↓reduceIte]
   have E:a9 B n<B^t:=by
    have o:=ey B n d
    have y:a9 B n<B^n:=by
     have:a9 B n<=(B-1)*a9 B n:=eo _ (by omega);omega
    exact O y (am k (by omega))
   rw[cy E,gw]
lemma iw (K n c t:ℕ) (E:0<K) (o:c<2^K):(c*a9 (2^K) n)/(2^K)^t%(2^K)=if t<n then c else 0:=by
 set B:=2^K
 have d:2<=B:=calc 2=2^1:=by norm_num
  _<=2^K:=am (by norm_num) E
 have k:0<B:=by omega
 by_cases g:t<n
 . simp only[g,↓reduceIte]
   have y:a9 B n=a9 B t+B^t*(1+B*a9 B (n-(t+1))):=by
    unfold a9;rw[show n=(t+1)+(n-(t+1)) by omega,gf,ap]
    have m:∑ x∈C (n-(t+1)),B^(t+1+x)=B^t*(B*∑ x∈C (n-(t+1)),B^x):=by
     rw[bI,bI];refine av rfl λx _=>by rw[fS,fS,pow_one];ring
    rw[bU,m];ring
   have F:c*a9 B t<B^t:=by
    have q:=ey B t d;have:c*a9 B t<=(B-1)*a9 B t:=b4 _ (by omega);omega
   rw[y,show c*(a9 B t+B^t*(1+B*a9 B (n-(t+1))))=c*a9 B t+B^t*(c+B*(c*a9 B (n-(t+1)))) by ring,
    eI _ _ (da k),cy F,gi,
    dX,ck o]
 . simp only[g,↓reduceIte]
   have w:c*a9 B n<B^t:=by
    have q:=ey B n d
    have D:c*a9 B n<B^n:=by
     have:c*a9 B n<=(B-1)*a9 B n:=b4 _ (by omega);omega
    exact O D (am k (by omega))
   rw[cy w,gw]
lemma aE {K x g:ℕ} (w:0<K):
 bT x g ↔∀t,bT (x/(2^K)^t%(2^K)) (g/(2^K)^t%(2^K)):=by
 constructor
 . intro y t b d
   rw[h7] at d ⊢;simp only[Bool.and_eq_true,bd] at d ⊢;exact⟨d.1,y _ d.2⟩
 . intro h i q
   have m:i=(i/K)*K+i%K:=by
    have o:=kF i K;rw[dJ] at o;exact o.symm
   have k:i%K<K:=f3 i w;rw[m,fw K x (i/K) (i%K) k] at q;rw[m,fw K g (i/K) (i%K) k];exact h (i/K) (i%K) q
lemma kK {a b:ℕ} (d:a<=1) (g:b<=1):bT a b ↔ a<=b:=by
 interval_cases a<;>interval_cases b
 . simp[bT]
 . simp[bT]
 . constructor
   . intro h;have:=h 0 (by decide);simp at this
   . intro h;omega
 . simp[bT]
lemma cM {T x:ℕ}:bT x (2^T-1) ↔ x<=2^T-1:=by
 constructor
 . intro w
   have D:x<2^T:=by
    by_contra d;push Not at d
    have C:∃i,T<=i/\x.testBit i=true:=by
     have k:x/2^T≠0:=by
      have:=Nat.div_pos d (da (by norm_num:0<2));omega
     rcases bl k with⟨j,m⟩
     refine⟨T+j,by omega,?_⟩;rw[bB,fS,<-dP];simpa[bB] using m
    rcases C with⟨i,g,y⟩
    have:=w i y;have o:(2^T-1).testBit i=false:=ff (O (jc (da (by norm_num)) iU) (am (by norm_num) g));simp[o] at this
   omega
 . intro E i g
   have q:i<T:=by
    by_contra d;push Not at d;have:2^T<=x:=W (am (by norm_num) d) (jF g);have k:1<=2^T:=aO T 2 (by norm_num);omega
   exact Nat.testBit_two_pow_sub_one T i ▸ decide_eq_true q
lemma dL {K:ℕ} {α:Type} (s:Finset α) (f:α->ℕ) (g:∀t,∑ a∈s,(f a/(2^K)^t%(2^K))<2^K):
 ∀t,(∑ a∈s,f a)/(2^K)^t%(2^K)=∑ a∈s,(f a/(2^K)^t%(2^K)):=by
 set B:=2^K;have H:0<B:=da (by norm_num)
 have y:∀n (d:α->ℕ),(∀t < n,∑ a∈s,(d a/B^t%B)<B)->(∑ a∈s,d a)=(∑ t∈C n,(∑ a∈s,(d a/B^t%B))*B^t)+B^n*(∑ a∈s,d a/B^n):=by
  intro n
  induction n with
  | zero=>intro d _;simp
  | succ n ih=>
   intro d k;rw[ih d (λt J=>k t (by omega)),ap]
   have w:∀a,d a/B^n=d a/B^n%B+B*(d a/B^(n+1)):=by
    intro a;rw[eX,<-dP];have:=kG (d a/B^n) B;omega
   have E:∑ a∈s,d a/B^n=∑ a∈s,(d a/B^n%B)+B*∑ a∈s,(d a/B^(n+1)):=by
    rw[bI,<-bh];exact av rfl λa _=>w a
   rw[E,eX];ring
 by_cases q:K=0
 . subst q;intro t
   have o:∀a,a%1=0:=λa=>Nat.mod_one a;change (∑ a∈s,f a)/(2^0)^t%(2^0)=∑ a∈s,f a/(2^0)^t%(2^0);simp only[iR,o,Finset.sum_const_zero]
 intro t;have m:=y (t+1) f (λj _=>g j);rw[ap] at m
 have D:∑ j∈C t,(∑ a∈s,f a/B^j%B)*B^j<B^t:=by
  have F:2<=B:=calc 2=2^1:=by norm_num
         _<=2^K:=am (by norm_num) (by omega)
  have I:∑ j∈C t,(∑ a∈s,f a/B^j%B)*B^j<=(B-1)*a9 B t:=by
   unfold a9;rw[bI];exact cx λj _=>b4 _ (by have:=g j;omega)
  have k:=ey B t F;omega
 rw[m,show (∑ j∈C t,(∑ a∈s,f a/B^j%B)*B^j)+(∑ a∈s,f a/B^t%B)*B^t+B^(t+1)*(∑ a∈s,f a/B^(t+1))=(∑ j∈C t,(∑ a∈s,f a/B^j%B)*B^j)+B^t*((∑ a∈s,f a/B^t%B)+B*∑ a∈s,f a/B^(t+1)) by rw[eX];ring,
  eI _ _ (da H),cy D,gi,
  dX,ck (g t)]
lemma cK (K n:ℕ) (F:0<K) (d:ℕ->ℕ) (g:∀t,d t<2^K):
 let x:=∑ t∈C n,d t*(2^K)^t
 ∀t,x/(2^K)^t%(2^K)=if t<n then d t else 0:=by
 set B:=2^K
 have k:2<=B:=calc 2=2^1:=by norm_num
  _<=2^K:=am (by norm_num) F
 have o:0<B:=by omega
 intro x t
 by_cases m:t<n
 . simp only[m,↓reduceIte]
   have y:x=(∑ j∈C t,d j*B^j)+B^t*(d t+B*∑ j∈C (n-(t+1)),d (t+1+j)*B^j):=by
    dsimp only[x];rw[show n=(t+1)+(n-(t+1)) by omega,gf,ap]
    have q:∑ j∈C (n-(t+1)),d (t+1+j)*B^(t+1+j)=B^t*(B*∑ j∈C (n-(t+1)),d (t+1+j)*B^j):=by
     rw[bI,bI];refine av rfl λj _=>by rw[fS,fS,pow_one];ring
    rw[bU,q];ring
   have D:∑ j∈C t,d j*B^j<B^t:=by
    have H:∑ j∈C t,d j*B^j<=(B-1)*a9 B t:=by
     unfold a9;rw[bI];exact cx λj _=>b4 _ (by have:=g j;omega)
    have w:=ey B t k;omega
   rw[y,eI _ _ (da o),cy D,gi,dX,ck (g t)]
 . simp only[m,↓reduceIte]
   have E:x<B^t:=by
    have H:x<=(B-1)*a9 B n:=by
     dsimp only[x];unfold a9;rw[bI];exact cx λj _=>b4 _ (by have:=g j;omega)
    have w:=ey B n k;exact O (by omega:x<B^n) (am o (by omega))
   rw[cy E,gw]
lemma ei (K x t:ℕ) (d:0<2^K):(2^K*x)/(2^K)^t%(2^K)=if t=0 then 0 else x/(2^K)^(t-1)%(2^K):=by
 cases t with
 | zero=>simp[iF]
 | succ t=>
  simp only[gg,↓reduceIte,cQ];rw[pow_succ',Nat.mul_div_mul_left _ _ d]
lemma fU (K c x t:ℕ) (w:0<K) (D:c<2^K) (q:∀j,x/(2^K)^j%(2^K)<=1):(c*x)/(2^K)^t%(2^K)=c*(x/(2^K)^t%(2^K)):=by
 set B:=2^K;have k:0<B:=da (by norm_num)
 have o:∀n,(c*x)=(∑ j∈C n,(c*(x/B^j%B))*B^j)+B^n*(c*(x/B^n)):=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[ih,ap]
   have m:x/B^n=x/B^n%B+B*(x/B^(n+1)):=by
    rw[eX,<-dP];have:=kG (x/B^n) B;omega
   rw[show c*(x/B^n)=c*(x/B^n%B+B*(x/B^(n+1))) by rw[<-m],eX];ring
 have y:2<=B:=calc 2=2^1:=by norm_num
  _<=2^K:=am (by norm_num) w
 have g:=o (t+1);rw[ap] at g
 have d:∀j,c*(x/B^j%B)<B:=λj=>
  calc c*(x/B^j%B)<=c*1:=Nat.mul_le_mul_left c (q j)
  _=c:=hS c
  _<B:=D
 have E:∑ j∈C t,(c*(x/B^j%B))*B^j<B^t:=by
  have F:∑ j∈C t,(c*(x/B^j%B))*B^j<=(B-1)*a9 B t:=by
   unfold a9;rw[bI];exact cx λj _=>b4 _ (by have:=d j;omega)
  have H:=ey B t y;omega
 rw[g,show (∑ j∈C t,(c*(x/B^j%B))*B^j)+(c*(x/B^t%B))*B^t+B^(t+1)*(c*(x/B^(t+1)))=(∑ j∈C t,(c*(x/B^j%B))*B^j)+B^t*(c*(x/B^t%B)+B*(c*(x/B^(t+1)))) by rw[eX];ring,
  eI _ _ (da k),cy E,gi,
  dX,ck (d t)]
def vT:ℕ:=0
def vK:ℕ:=1
def vB:ℕ:=2
def d4:ℕ:=3
def vM:ℕ:=4
def ek:ℕ:=5
def d1:ℕ:=6
def cm:ℕ:=7
def dS:ℕ:=8
def e9:ℕ:=9
def gp:ℕ:=10
def vE (s:ℕ):ℕ:=11+s
def vC (P j:ℕ):ℕ:=11+P+j
def fi (P d j:ℕ):ℕ:=11+P+d+j
def de (P d j s:ℕ):ℕ:=11+P+2*d+j*P+s
def dw (P d j s:ℕ):ℕ:=11+P+2*d+d*P+j*P+s
def bK (P d:ℕ):ℕ:=11+P+2*d+2*d*P
def bk (S:X) (a b c:ℕ):X:=d7 S 0 [(a,1,0),(b,1,0),(c,-1,0)]
def cA (S:X) (a d:ℕ):X:=d7 S (-(d:ℤ)) [(a,1,0)]
def dg (S:X) (a b:ℕ):X:=d7 S 0 [(a,1,0),(b,-1,0)]
def d9 (S:X) (a b:ℕ):X:=
 let s:=S.1
 d7 (S.1+1,S.2) 0 [(a,1,0),(s,1,0),(b,-1,0)]
def dh (S:X) (d:ak ℕ) (dst:ℕ):X:=d7 S 0 ((dst,-1,0) :: d.map λv=>(v,1,0))
def a4 (S:X) (a b:ℕ):X×ℕ:=
 let z:=S.1
 (bX (S.1+1,S.2) a b z,z)
noncomputable def dr (P d:ℕ) (S:X) (p:aq×ℕ):X:=
 let I:=p.1;let s:=p.2
 match I with
 | .halt=>
  let k:=aw S (vE s) d4
  (Z d).foldl (λg j=>cA g (dw P d j s) 0) k
 | .inc r nxt=>
  let k:=aw S (vE s) ek;let (o,eb):=a4 k (vE s) vB;let w:=aw o eb (vE nxt)
  (Z d).foldl (λg j=>
   if j=r then bk g (de P d j s) (vE s) (dw P d j s)
   else dg g (dw P d j s) (de P d j s)) w
 | .decjz r nz z=>
  let y:=S.1;let m:=S.1+1;let q:=S.1+2;let J:=(S.1+3,S.2);let k:=aw J (vE s) ek;let o:=bk k y m (vE s);let w:=aw o y (vE s);let F:=aw w m (vE s);let (S5,es0b):=a4 F y vB;let H:=aw S5 es0b (vE z);let (S7,es1b):=a4 H m vB;let E:=aw S7 es1b (vE nz);let (S9,mes1):=a4 E cm m;let C:=aw S9 q mes1;let D:=bk C q m (de P d r s)
  (Z d).foldl (λg j=>
   if j=r then dg g (dw P d j s) q
   else dg g (dw P d j s) (de P d j s)) D
noncomputable def ep (q:ak aq) (w:ℕ):X:=
 let P:=q.length;let d:=w;let R:X:=(bK P d,[]);let g:=cA (cA R dS 1) e9 2;let m:=g.1;let o:=g.1+1;let N:=cA (bk (g.1+2,g.2) vT dS m) o P;let y:=d9 (d9 N m vK) o vK;let M:=et (et (et y vB e9 vK) d4 vB vT) d1 e9 vT;let D:=bk M cm dS d1;let (S6,bm):=a4 D vB vM;let (S7,bbt):=a4 S6 vB d4;let (S8,bm1):=((S7.1+1,S7.2),S7.1);let C:=bk (bk (bk S8 bm dS bm1) vM bbt bm1) ek d4 vM;let J:=bX C cm vM gp;let I:=aw J dS (vE 0);let L:=dh I ((Z P).map vE) vM;let Y:=(Z P).foldl (λk s=>aw k (vE s) vM) L
 let U:=(Z d).foldl (λk j=>
  let Q:=bX k vB (fi P d j) (vC P j);let V:=aw Q (vC P j) gp;let F:=dh V ((Z P).map (de P d j)) (vC P j);let H:=dh F ((Z P).map (dw P d j)) (fi P d j)
  (Z P).foldl (λE s=>
   let (Q'',mes):=a4 E cm (vE s)
   aw (aw Q'' (de P d j s) mes) (dw P d j s) mes) H) Y
 q.zipIdx.foldl (dr P d) U
end bL
namespace bL
open ex ax BigOperators
lemma ez {S:X} (g:WF S) {a b c:ℕ} (o:a<S.1) (k:b<S.1) (m:c<S.1):
 WF (bk S a b c):=
 dx g 0 _ (λt d=>by simp at d;rcases d with rfl|rfl|rfl<;>assumption)
lemma cn {S:X} {a b c:ℕ} {x:ℕ->ℕ}:
 dd (bk S a b c) x ↔ x a+x b=x c/\dd S x:=by
 rw[bk,cr];simp only[bs,ca,bz,cb];constructor<;>intro⟨g,d⟩<;>exact⟨by omega,d⟩
lemma fW {S:X} (g:WF S) {a:ℕ} (k:ℕ) (m:a<S.1):
 WF (cA S a k):=
 dx g _ _ (λt d=>by simp at d;subst d;assumption)
lemma dM {S:X} {a d:ℕ} {x:ℕ->ℕ}:
 dd (cA S a d) x ↔ x a=d/\dd S x:=by
 rw[cA,cr];simp only[bs,ca,bz,cb];constructor<;>intro⟨k,g⟩<;>exact⟨by omega,g⟩
lemma g6 {S:X} (g:WF S) {a b:ℕ} (m:a<S.1) (k:b<S.1):
 WF (dg S a b):=
 dx g 0 _ (λt d=>by simp at d;rcases d with rfl|rfl<;>assumption)
lemma fa {S:X} {a b:ℕ} {x:ℕ->ℕ}:
 dd (dg S a b) x ↔ x a=x b/\dd S x:=by
 rw[dg,cr];simp only[bs,ca,bz,cb];constructor<;>intro⟨g,d⟩<;>exact⟨by omega,d⟩
lemma fj (S:X) (a b:ℕ):Extends S (d9 S a b):=⟨fo S.1,λ_ h=>a1 _ h⟩
lemma ip {S:X} (g:WF S) {a b:ℕ} (q:a<S.1) (o:b<S.1):
 WF (d9 S a b):=
 dx (S:=(S.1+1,S.2)) (λk m=>W (g k m) (fo _)) 0 _ (λt d=>by simp at d;rcases d with rfl|rfl|rfl<;>omega)
lemma hp {S:X} {a b:ℕ} {x:ℕ->ℕ} (d:dd (d9 S a b) x):
 dd S x/\x a<=x b:=by
 rw[d9,cr] at d;simp only[bs,ca,bz,cb] at d;exact⟨d.2,by omega⟩
lemma gI {S:X} (k:WF S) {a b:ℕ} (w:a<S.1) (q:b<S.1)
 {x:ℕ->ℕ} (m:dd S x) (o:x a<=x b):
 ∃d,(∀i < S.1,d i=x i)/\dd (d9 S a b) d:=by
 let d:ℕ->ℕ:=λi=>if i=S.1 then x b-x a else x i
 have g:∀i < S.1,d i=x i:=λi y=>af (by omega);refine⟨d,g,?_⟩;rw[d9,cr];simp only[bs,ca,bz,cb,d,↓reduceIte,af (by omega:a≠S.1),af (by omega:b≠S.1)];exact⟨by omega,(d6 k g).mpr m⟩
lemma g7 {S:X} (k:WF S) {g:ak ℕ} {dst:ℕ} (m:∀v∈g,v<S.1) (o:dst<S.1):WF (dh S g dst):=dx k 0 _ (λt d=>by
  simp only[an,g3] at d;rcases d with rfl |⟨v,q,rfl⟩
  . exact o
  . exact m v q)
lemma fb {S:X} {d:ak ℕ} {dst:ℕ} {x:ℕ->ℕ}:
 dd (dh S d dst) x ↔ x dst=(d.map x).sum/\dd S x:=by
 rw[dh,cr];simp only[bs,bz,fr,Function.comp_def,gi]
 have k:(d.map λv=>(1:ℤ)*(x v:ℤ)+0*(x v:ℤ)^2).sum=((d.map x).sum:ℤ):=by
  induction d with
  | nil=>simp
  | cons v d ih=>simp[Function.comp_def]
 rw[k];constructor<;>intro⟨m,g⟩<;>exact⟨by omega,g⟩
lemma eH {S:X} (w:WF S) {a b:ℕ} (I:a<S.1) (H:b<S.1):
 let d:=a4 S a b
 d.2=S.1/\d.2<d.1.1/\Extends S d.1/\WF d.1/\
 (∀x,dd d.1 x->dd S x/\x d.2=x a*x b)/\
 (∀x,dd S x->∃x',(∀i < S.1,x' i=x i)/\x' d.2=x a*x b/\dd d.1 x'):=by
 dsimp only[a4];have q:WF (S.1+1,S.2):=λE C=>W (w E C) (fo _);have F:Extends S (S.1+1,S.2):=⟨fo _,λ_ h=>h⟩;have m:Extends (S.1+1,S.2) (bX (S.1+1,S.2) a b S.1):=bY ..
 refine⟨rfl,O (kz S.1) m.1,Extends.trans F m,eS q (by omega) (by omega) (by omega),λx k=>d8 (S:=(S.1+1,S.2)) k,λx k=>?_⟩;let g:ℕ->ℕ:=λi=>if i=S.1 then x a*x b else x i
 have y:∀i < S.1,g i=x i:=λi o=>af (by omega);have D:dd (S.1+1,S.2) g:=(d6 w y).mpr k
 rcases dq q (u:=a) (v:=b) (z:=S.1) (by omega) (by omega) (by omega) D (by
  simp[g,af (by omega:a≠S.1),af (by omega:b≠S.1)]) with⟨x',hx',hs'⟩
 exact⟨x',λi o=>by rw[hx' i (by omega),y i o],
  by rw[hx' S.1 (by omega)];simp[g],hs'⟩
lemma ea {α:Type} (g:ak α) (f:X->α->X) (E:ℕ) (P:α->(ℕ->ℕ)->Prop) (S:X) (F:E<=S.1) (I:WF S) (M:∀d a,a∈g->E<=d.1->WF d->Extends d (f d a)/\WF (f d a)/\(∀x,dd (f d a) x->dd d x/\P a x)/\(∀x,dd d x->P a x->∃x',(∀i < d.1,x' i=x i)/\dd (f d a) x')) (N:∀a∈g,∀x J,(∀i < E,x i=J i)->(P a x ↔ P a J)):
 Extends S (g.foldl f S)/\WF (g.foldl f S)/\
 (∀x,dd (g.foldl f S) x->dd S x/\∀a∈g,P a x)/\
 (∀x,dd S x->(∀a∈g,P a x)->∃x',(∀i < S.1,x' i=x i)/\dd (g.foldl f S) x'):=by
 induction g generalizing S with
 | nil=>
  exact⟨Extends.refl S,I,λx m=>⟨m,λ_ h=>by cases h⟩,λx m _=>⟨x,λ_ _=>rfl,m⟩⟩
 | cons a g ih=>
  have o:=M S a (fQ ..) F I;have w:=ih (f S a) (W F o.1.1) o.2.1 (λd b k=>M d b (a1 _ k)) (λb k=>N b (a1 _ k));refine⟨Extends.trans o.1 w.1,w.2.1,?_,?_⟩
  . intro x m
    rcases w.2.2.1 x m with⟨D,C⟩
    rcases o.2.2.1 x D with⟨Y,R⟩
    refine⟨Y,λb k=>?_⟩;rcases an.mp k with rfl|hb'
    . exact R
    . exact C b hb'
  . intro x m L
    rcases o.2.2.2 x m (L a (fQ ..)) with⟨y,H,D⟩
    have C:∀b∈g,P b y:=λb k=>
     (N b (a1 _ k) x y (λi q=>(H i (O q F)).symm)).mp (L b (a1 _ k))
    rcases w.2.2.2 y D C with⟨V,U,Q⟩
    exact⟨V,λi q=>by rw[U i (O q o.1.1),H i q],Q⟩
def eE (P g:ℕ) (p:aq×ℕ) (x:ℕ->ℕ):Prop:=match p.1 with
 | .halt=>bT (x (vE p.2)) (x d4)/\∀j < g,x (dw P g j p.2)=0
 | .inc r nxt=>
  bT (x (vE p.2)) (x ek)/\bT (x (vE p.2)*x vB) (x (vE nxt))/\
  ∀j < g,x (dw P g j p.2)=if j=r then x (de P g j p.2)+x (vE p.2) else x (de P g j p.2)
 | .decjz r nz z=>
  bT (x (vE p.2)) (x ek)/\
  ∃e0 e1 d:ℕ,e0+e1=x (vE p.2)/\bT e0 (x (vE p.2))/\bT e1 (x (vE p.2))/\bT (e0*x vB) (x (vE z))/\bT (e1*x vB) (x (vE nz))/\bT d (x cm*e1)/\x (de P g r p.2)=d+e1/\∀j < g,x (dw P g j p.2)=if j=r then d else x (de P g j p.2)
lemma jj (P d:ℕ) (g:X) (p:aq×ℕ) (m:bK P d<=g.1) (aS:WF g) (k:p.2<P) (bo:match p.1 with
  | .halt=>True
  | .inc r nxt=>r<d/\nxt<P
  | .decjz r nz z=>r<d/\nz<P/\z<P):
 Extends g (dr P d g p)/\WF (dr P d g p)/\
 (∀x,dd (dr P d g p) x->dd g x/\eE P d p x)/\
 (∀x,dd g x->eE P d p x->∃x',(∀i < g.1,x' i=x i)/\dd (dr P d g p) x'):=by
 have C:∀s < P,vE s<bK P d:=λs h=>by dsimp[vE,bK];omega
 have M:∀j s,j<d->s<P->de P d j s<bK P d:=λj s w cq=>by
  dsimp[de,bK]
  have cQ:j*P+s<d*P:=by
   have:j+1<=d:=w;calc j*P+s<j*P+P:=by omega
   _=(j+1)*P:=by ring
   _<=d*P:=b4 P this
  have ck:2*d*P=d*P+d*P:=by ring
  omega
 have L:∀j s,j<d->s<P->dw P d j s<bK P d:=λj s w cq=>by
  dsimp[dw,bK]
  have cQ:j*P+s<d*P:=by
   have:j+1<=d:=w;calc j*P+s<j*P+P:=by omega
   _=(j+1)*P:=by ring
   _<=d*P:=b4 P this
  have ck:2*d*P=d*P+d*P:=by ring
  omega
 have cl:d4<bK P d:=by dsimp[d4,bK];omega
 have be:ek<bK P d:=by dsimp[ek,bK];omega
 have an:vB<bK P d:=by dsimp[vB,bK];omega
 have a1:cm<bK P d:=by dsimp[cm,bK];omega
 rcases p with⟨c2,s⟩;dsimp only at k bo
 cases c2 with
 | halt=>
  dsimp only[dr,eE];rcases cH aS (O (C s k) m) (O cl m) with⟨H,aL,aN,aH⟩
  set ad:=aw g (vE s) d4
  have J:=ea (Z d) (λU j=>cA U (dw P d j s) 0) (bK P d) (λj x=>x (dw P d j s)=0) ad (W m H.1) aL (λU j w al am=>
    have y:=aj.mp w
    ⟨bt ..,fW am 0 (O (L j s y k) al),λx h=>dM.mp h |>.symm,λx h Y=>⟨x,λ_ _=>rfl,dM.mpr ⟨Y,h⟩⟩⟩)
   (λj w x bF aa=>by rw[aa _ (L j s (aj.mp w) k)])
  refine⟨Extends.trans H J.1,J.2.1,?_,?_⟩
  . intro x Q
    rcases J.2.2.1 x Q with⟨N,bf⟩
    rcases aN x N with⟨ao,bg⟩
    exact⟨ao,bg,λj w=>bf j (aj.mpr w)⟩
  . rintro x Q ⟨bg,aK⟩
    rcases aH x Q bg with⟨ap,ae,N⟩
    rcases J.2.2.2 ap N (λj w=>by
     rw[ae _ (O (L j s (aj.mp w) k) m)];exact aK j (aj.mp w)) with⟨aC,aT,ab⟩
    exact⟨aC,λi o=>by rw[aT i (O o H.1),ae i o],ab⟩
 | inc r nxt=>
  rcases bo with⟨aW,a7⟩
  dsimp only[dr,eE];rcases cH aS (O (C s k) m) (O be m) with⟨H,aL,aN,aH⟩
  set ad:=aw g (vE s) ek;have R:=eH aL (O (C s k) (W m H.1)) (O an (W m H.1));set ai:=(a4 ad (vE s) vB).1;set a5:=(a4 ad (vE s) vB).2;have cG:a5<ai.1:=R.2.1;rcases cH R.2.2.2.1 cG (O (C nxt a7) (W m (W H.1 R.2.2.1.1))) with⟨az,a6,bA,a3⟩
  set aJ:=aw ai a5 (vE nxt)
  have J:=ea (Z d) (λU j=>if j=r then bk U (de P d j s) (vE s) (dw P d j s) else dg U (dw P d j s) (de P d j s)) (bK P d) (λj x=>x (dw P d j s)=if j=r then x (de P d j s)+x (vE s) else x (de P d j s))
   aJ (W m (W H.1 (W R.2.2.1.1 az.1))) a6
   (λU j w al am=>by
    have y:=aj.mp w
    by_cases ag:j=r
    . simp only[ag,↓reduceIte]
      exact⟨bt ..,ez am (O (M r s (ag ▸ y) k) al) (O (C s k) al) (O (L r s (ag ▸ y) k) al),λx h=>by rcases cn.mp h with⟨cT,hs'⟩;exact⟨hs',cT.symm⟩,
       λx h Y=>⟨x,λ_ _=>rfl,cn.mpr ⟨Y.symm,h⟩⟩⟩
    . simp only[ag,↓reduceIte]
      exact⟨bt ..,g6 am (O (L j s y k) al) (O (M j s y k) al),λx h=>fa.mp h |>.symm,λx h Y=>⟨x,λ_ _=>rfl,fa.mpr ⟨Y,h⟩⟩⟩)
   (λj w x bF aa=>by
    have y:=aj.mp w;rw[aa _ (L j s y k),aa _ (M j s y k),aa _ (C s k)])
  refine⟨Extends.trans H (Extends.trans R.2.2.1 (Extends.trans az J.1)),J.2.1,?_,?_⟩
  . intro x Q
    rcases J.2.2.1 x Q with⟨ar,bf⟩
    rcases bA x ar with⟨ab,aX⟩
    rcases R.2.2.2.2.1 x ab with⟨N,ci⟩
    rcases aN x N with⟨ao,aB⟩
    rw[ci] at aX;exact⟨ao,aB,aX,λj w=>bf j (aj.mpr w)⟩
  . rintro x Q ⟨aB,aX,aF⟩
    rcases aH x Q aB with⟨ap,ae,N⟩
    rcases R.2.2.2.2.2 ap N with⟨aC,aT,cI,ab⟩
    have bE:∀i < g.1,aC i=x i:=λi o=>by rw[aT i (O o H.1),ae i o]
    have da:bT (aC a5) (aC (vE nxt)):=by
     rw[cI,ae _ (O (C s k) m),ae _ (O an m),aT _ (O (C nxt a7) (W m H.1)),ae _ (O (C nxt a7) m)];exact aX
    rcases a3 aC ab da with⟨V,aY,ar⟩
    have c4:∀j∈Z d,V (dw P d j s)=if j=r then V (de P d j s)+V (vE s) else V (de P d j s):=by
     intro j w;have y:=aj.mp w
     have bc:∀i < bK P d,V i=x i:=λi o=>by
      rw[aY i (O o (W m (W H.1 R.2.2.1.1))),bE i (O o m)]
     rw[bc _ (L j s y k),bc _ (M j s y k),bc _ (C s k)];exact aF j y
    rcases J.2.2.2 V ar c4 with⟨aO,bC,aG⟩
    exact⟨aO,λi o=>by
     rw[bC i (O o (W H.1 (W R.2.2.1.1 az.1))),aY i (O o (W H.1 R.2.2.1.1)),bE i o],aG⟩
 | decjz r nz z=>
  rcases bo with⟨aW,a2,aK⟩
  dsimp only[dr,eE];set D:=g.1;set q:=g.1+1;set F:=g.1+2;have dj:D=g.1:=rfl;have dc:q=g.1+1:=rfl;have dh:F=g.1+2:=rfl;set aI:X:=(g.1+3,g.2);have di:aI.1=g.1+3:=rfl;have bq:Extends g aI:=⟨by omega,λ_ h=>h⟩;have b7:WF aI:=λcV ca=>W (aS cV ca) (by omega);rcases cH b7 (O (C s k) (W m bq.1)) (O be (W m bq.1)) with⟨H,aL,aN,aH⟩
  set ad:=aw aI (vE s) ek;have cj:g.1+3<=ad.1:=W (by omega) H.1;have b1:WF (bk ad D q (vE s)):=ez aL (by omega) (by omega) (O (C s k) (by omega));set ai:=bk ad D q (vE s);have bJ:Extends ad ai:=bt ..
  have cg:g.1+3<=ai.1:=W cj bJ.1;rcases cH b1 (by omega:D<ai.1) (O (C s k) (by omega)) with⟨az,a6,bA,a3⟩
  set aJ:=aw ai D (vE s);have cp:g.1+3<=aJ.1:=W cg az.1;rcases cH a6 (by omega:q<aJ.1) (O (C s k) (by omega)) with⟨bR,cL,cC,cN⟩
  set aV:=aw aJ q (vE s);have cJ:g.1+3<=aV.1:=W cp bR.1;have aE:=eH cL (by omega:D<aV.1) (O an (by omega));set bL:=(a4 aV D vB).1;set b2:=(a4 aV D vB).2;have cX:g.1+3<=bL.1:=W cJ aE.2.2.1.1;rcases cH aE.2.2.2.1 aE.2.1 (O (C z aK) (by omega)) with⟨bI,cZ,c9,cf⟩
  set aQ:=aw bL b2 (vE z);have cu:g.1+3<=aQ.1:=W cX bI.1;have ax:=eH cZ (by omega:q<aQ.1) (O an (by omega));set bW:=(a4 aQ q vB).1;set cB:=(a4 aQ q vB).2;have db:g.1+3<=bW.1:=W cu ax.2.2.1.1;rcases cH ax.2.2.2.1 ax.2.1 (O (C nz a2) (by omega)) with⟨bP,cK,cO,b8⟩
  set a0:=aw bW cB (vE nz);have cd:g.1+3<=a0.1:=W db bP.1;have av:=eH cK (O a1 (by omega)) (by omega:q<a0.1);set bm:=(a4 a0 cm q).1;set cS:=(a4 a0 cm q).2;have bZ:g.1+3<=bm.1:=W cd av.2.2.1.1;rcases cH av.2.2.2.1 (by omega:F<bm.1) av.2.1 with⟨bM,cr,co,cP⟩
  set aP:=aw bm F cS;have cs:g.1+3<=aP.1:=W bZ bM.1;have cc:WF (bk aP F q (de P d r s)):=ez cr (by omega) (by omega) (O (M r s aW k) (by omega));set aA:=bk aP F q (de P d r s);have bN:Extends aP aA:=bt ..
  have df:g.1+3<=aA.1:=W cs bN.1
  have J:=ea (Z d) (λU j=>if j=r then dg U (dw P d j s) F else dg U (dw P d j s) (de P d j s)) aA.1 (λj x=>x (dw P d j s)=if j=r then x F else x (de P d j s))
   aA le_rfl cc
   (λU j w al am=>by
    have y:=aj.mp w
    by_cases ag:j=r
    . simp only[ag,↓reduceIte]
      exact⟨bt ..,g6 am (O (L r s (ag ▸ y) k) (by omega)) (by omega),λx h=>fa.mp h |>.symm,λx h Y=>⟨x,λ_ _=>rfl,fa.mpr ⟨Y,h⟩⟩⟩
    . simp only[ag,↓reduceIte]
      exact⟨bt ..,g6 am (O (L j s y k) (by omega)) (O (M j s y k) (by omega)),λx h=>fa.mp h |>.symm,λx h Y=>⟨x,λ_ _=>rfl,fa.mpr ⟨Y,h⟩⟩⟩)
   (λj w x bF aa=>by
    have y:=aj.mp w;rw[aa _ (O (L j s y k) (by omega)),aa _ (by omega:F<aA.1),aa _ (O (M j s y k) (by omega))])
  refine⟨Extends.trans bq (Extends.trans H (Extends.trans bJ (Extends.trans az (Extends.trans bR (Extends.trans aE.2.2.1 (Extends.trans bI (Extends.trans ax.2.2.1 (Extends.trans bP (Extends.trans av.2.2.1 (Extends.trans bM (Extends.trans bN J.1))))))))))),J.2.1,?_,?_⟩
  . intro x Q
    rcases J.2.2.1 x Q with⟨bl,aF⟩
    rcases cn.mp bl with⟨bj,br⟩
    rcases co x br with⟨bw,aZ⟩
    rcases av.2.2.2.2.1 x bw with⟨bv,cR⟩
    rcases cO x bv with⟨bi,aR⟩
    rcases ax.2.2.2.2.1 x bi with⟨bb,cW⟩
    rcases c9 x bb with⟨bD,aU⟩
    rcases aE.2.2.2.2.1 x bD with⟨aG,c5⟩
    rcases cC x aG with⟨ar,bx⟩
    rcases bA x ar with⟨ab,bh⟩
    rcases cn.mp ab with⟨bB,N⟩
    rcases aN x N with⟨ao,aB⟩
    rw[c5] at aU;rw[cW] at aR;rw[cR] at aZ;exact⟨ao,aB,x D,x q,x F,bB,bh,bx,aU,aR,aZ,bj.symm,λj w=>aF j (aj.mpr w)⟩
  . rintro x Q ⟨aB,e0,e1,dv,bB,bh,bx,aU,aR,aZ,bj,aF⟩
    let E:ℕ->ℕ:=λi=>
     if i=D then e0 else if i=q then e1 else if i=F then dv else x i
    have I:∀i < g.1,E i=x i:=λi o=>by
     simp[E,show i≠D by omega,show i≠q by omega,show i≠F by omega]
    have ao:dd aI E:=(d6 aS I).mpr Q;rcases aH E ao (by rwa[I _ (O (C s k) m),I _ (O be m)]) with⟨ap,ae,N⟩
    have aD:∀i < g.1+3,ap i=E i:=λi o=>ae i (by omega);have bs:vE s<g.1+3:=by have:=O (C s k) m;omega
    have bG:vB<g.1+3:=by have:=O an m;omega
    have cx:vE z<g.1+3:=by have:=O (C z aK) m;omega
    have b6:vE nz<g.1+3:=by have:=O (C nz a2) m;omega
    have b3:cm<g.1+3:=by have:=O a1 m;omega
    have cw:de P d r s<g.1+3:=by have:=O (M r s aW k) m;omega
    have ab:dd ai ap:=cn.mpr ⟨by
     rw[aD D (by omega),aD q (by omega),aD (vE s) bs];simp[E,show q≠D by omega,I _ (O (C s k) m),bB],N⟩
    rcases a3 ap ab (by
     rw[aD D (by omega),aD (vE s) bs];simpa[E,I _ (O (C s k) m)] using bh) with⟨V,aY,ar⟩
    have bn:∀i < g.1+3,V i=E i:=λi o=>by rw[aY i (by omega),aD i o]
    rcases cN V ar (by
     rw[bn q (by omega),bn (vE s) bs];simpa[E,show q≠D by omega,I _ (O (C s k) m)] using bx) with⟨aO,bC,aG⟩
    have a9:∀i < g.1+3,aO i=E i:=λi o=>by rw[bC i (by omega),bn i o]
    rcases aE.2.2.2.2.2 aO aG with⟨bV,cy,cU,bD⟩
    have bS:∀i < g.1+3,bV i=E i:=λi o=>by rw[cy i (by omega),a9 i o]
    rcases cf bV bD (by
     rw[cU,a9 D (by omega),a9 vB bG,bS (vE z) cx];simpa[E,I _ (O an m),I _ (O (C z aK) m)] using aU) with⟨x6,hx6,bb⟩
    have ba:∀i < g.1+3,x6 i=E i:=λi o=>by rw[hx6 i (by omega),bS i o]
    rcases ax.2.2.2.2.2 x6 bb with⟨bH,cv,cE,bi⟩
    have bO:∀i < g.1+3,bH i=E i:=λi o=>by rw[cv i (by omega),ba i o]
    rcases b8 bH bi (by
     rw[cE,ba q (by omega),ba vB bG,bO (vE nz) b6];simpa[E,show q≠D by omega,I _ (O an m),I _ (O (C nz a2) m)] using aR) with⟨x8,hx8,bv⟩
    have bz:∀i < g.1+3,x8 i=E i:=λi o=>by rw[hx8 i (by omega),bO i o]
    rcases av.2.2.2.2.2 x8 bv with⟨bQ,c0,c3,bw⟩
    have bU:∀i < g.1+3,bQ i=E i:=λi o=>by rw[c0 i (by omega),bz i o]
    rcases cP bQ bw (by
     rw[bU F (by omega),c3,bz cm b3,bz q (by omega)];simpa[E,show F≠D by omega,show F≠q by omega,show q≠D by omega,I _ (O a1 m)] using aZ) with⟨x10,hx10,br⟩
    have au:∀i < g.1+3,x10 i=E i:=λi o=>by rw[hx10 i (by omega),bU i o]
    have bl:dd aA x10:=cn.mpr ⟨by
     rw[au F (by omega),au q (by omega),au (de P d r s) cw]
     simp[E,show F≠D by omega,show F≠q by omega,show q≠D by omega,
      I _ (O (M r s aW k) m),bj.symm],br⟩
    have b9:∀j∈Z d,x10 (dw P d j s)=if j=r then x10 F else x10 (de P d j s):=by
     intro j w;have y:=aj.mp w;rw[au _ (O (L j s y k) (by omega)),au F (by omega),au _ (O (M j s y k) (by omega))]
     simpa[E,show F≠D by omega,show F≠q by omega,
      I _ (O (L j s y k) m),
      I _ (O (M j s y k) m)] using aF j y
    rcases J.2.2.2 x10 bl b9 with⟨c1,cb,cM⟩
    exact⟨c1,λi o=>by rw[cb i (by omega),au i (by omega),I i o],cM⟩
end bL
namespace bL
open ex ax BigOperators
lemma hq (T:ℕ):T<=2^T-1:=by
 induction T with
 | zero=>simp
 | succ T ih=>
  have d:1<=2^T:=aO T 2 (by norm_num);rw[eX];omega
lemma ka (n:ℕ):n<2^n:=eP
lemma j0 {o:ak aq} {T:ℕ} {d m:fq} (g:aS o T d=some m):
 ∃k:ℕ->fq,k 0=d/\k T=m/\(∀t < T,bA o (k t)=some (k (t+1))):=by
 induction T generalizing d with
 | zero=>
  simp[aS] at g;subst g;exact⟨λ_=>d,rfl,rfl,λ_ h=>by omega⟩
 | succ T ih=>
  simp only[aS,bO] at g;rcases g with⟨C,q,w⟩
  rcases ih w with⟨st',h0',hT',hst'⟩
  refine⟨λt=>match t with|0=>d|t+1=>st' t,rfl,hT',?_⟩;intro t y;cases t with
  | zero=>simpa[h0'] using q
  | succ t=>exact hst' t (by omega)
lemma jB {k:ak aq} {T:ℕ} (g:ℕ->fq) (h:∀t < T,bA k (g t)=some (g (t+1))):
 aS k T (g 0)=some (g T):=by
 have o:∀d,d<=T->aS k d (g (T-d))=some (g T):=by
  intro d q;induction d with
  | zero=>simp[aS]
  | succ d ih=>
   simp only[aS];have m:=h (T-(d+1)) (by omega);rw[show T-(d+1)+1=T-d by omega] at m;rw[m,aL];exact ih (by omega)
 simpa using o T le_rfl
lemma j1 {k:ak aq} {s m:fq} {q:ℕ} (d:bA k s=some m) (g:∀j,s.regs j<=q):
 ∀j,m.regs j<=q+1:=by
 unfold bA at d
 cases h:k[s.pc]? with
 | none=>simp[h] at d
 | some ins=>
  simp[h] at d
  cases ins with
  | halt=>simp at d
  | inc r nxt=>
   simp at d;subst d;intro j;dsimp only;split_ifs with hj
   . have:=g r;omega
   . have:=g j;omega
  | decjz r nz z=>
   by_cases o:s.regs r=0
   . simp[o] at d;subst d;intro j;exact kr (g j)
   . simp[o] at d;subst d;intro j
     dsimp only;split_ifs with hj
     . have:=g r;omega
     . have:=g j;omega
lemma j2 {g:ak aq} {D:ℕ} (w:ib g D)
 {s q:fq} (d:bA g s=some q):s.pc<g.length/\q.pc<g.length:=by
 unfold bA at d
 cases h:g[s.pc]? with
 | none=>simp[h] at d
 | some ins=>
  have k:s.pc<g.length:=by
   by_contra y;rw[List.getElem?_eq_none (cj y)] at h;cases h
  have C:ins∈g:=by
   rw[List.getElem?_eq_getElem k] at h;simp at h;rw[<-h];exact a7 k
  have m:=w.2.2 ins C;simp[h] at d
  cases ins with
  | halt=>simp at d
  | inc r nxt=>simp at d;subst d;exact⟨k,m.2⟩
  | decjz r nz z=>
   by_cases o:s.regs r=0
   . simp[o] at d;subst d;exact⟨k,m.2.2⟩
   . simp[o] at d;subst d;exact⟨k,m.2.1⟩
def hF (g:ak aq) (k:ℕ) (x:ℕ->ℕ):Prop:=
 let P:=g.length;let d:=k
 x dS=1/\x e9=2/\
 x vT+1<=x vK/\P<=x vK/\
 x vB=2^x vK/\x d4=x vB^x vT/\x d1=2^x vT/\x cm+1=x d1/\
 x vB*x vM+1=x vM+x vB*x d4/\x ek+x d4=x vM/\x gp=x cm*x vM/\
 bT 1 (x (vE 0))/\
 x vM=((Z P).map (λs=>x (vE s))).sum/\
 (∀s < P,bT (x (vE s)) (x vM))/\
 (∀j < d,x (vC P j)=x vB*x (fi P d j)/\bT (x (vC P j)) (x gp)/\x (vC P j)=((Z P).map (λs=>x (de P d j s))).sum/\x (fi P d j)=((Z P).map (λs=>x (dw P d j s))).sum/\(∀s < P,bT (x (de P d j s)) (x cm*x (vE s))/\bT (x (dw P d j s)) (x cm*x (vE s))))/\
 (∀s (m:s<P),eE P d (g[s]'m,s) x)
lemma ev (I:ak aq) (au:ℕ) (bx:ib I au):
 WF (ep I au)/\
 (∀x,dd (ep I au) x->hF I au x)/\
 (∀x,hF I au x->∃x',(∀i < bK I.length au,x' i=x i)/\dd (ep I au) x'):=by
 set P:=I.length;set d:=au;have cP:0<P:=bx.1;have C:∀s < P,vE s<bK P d:=λs h=>by dsimp[vE,bK];omega
 have al:∀j < d,vC P j<bK P d:=λj h=>by dsimp[vC,bK];omega
 have aF:∀j < d,fi P d j<bK P d:=λj h=>by dsimp[fi,bK];omega
 have N:∀j s,j<d->s<P->de P d j s<bK P d:=λj s w dt=>by
  dsimp[de,bK]
  have dj:j*P+s<d*P:=calc j*P+s<j*P+P:=by omega
   _=(j+1)*P:=by ring
   _<=d*P:=b4 P w
  have di:2*d*P=d*P+d*P:=by ring
  omega
 have M:∀j s,j<d->s<P->dw P d j s<bK P d:=λj s w dt=>by
  dsimp[dw,bK]
  have dj:j*P+s<d*P:=calc j*P+s<j*P+P:=by omega
   _=(j+1)*P:=by ring
   _<=d*P:=b4 P w
  have di:2*d*P=d*P+d*P:=by ring
  omega
 have g:vT<bK P d/\vK<bK P d/\vB<bK P d/\d4<bK P d/\vM<bK P d/\ek<bK P d/\d1<bK P d/\cm<bK P d/\dS<bK P d/\e9<bK P d/\gp<bK P d:=by
  dsimp[vT,vK,vB,d4,vM,ek,d1,cm,dS,e9,gp,bK];omega
 dsimp only[ep];set bE:X:=(bK P d,[]);have ey:bE.1=bK P d:=rfl;have dx:WF bE:=λ_ h=>by cases h
 set E:=cA (cA bE dS 1) e9 2;have eO:E.1=bK P d:=rfl;have cQ:WF E:=fW (fW dx 1 g.2.2.2.2.2.2.2.2.1) 2 g.2.2.2.2.2.2.2.2.2.1;set ai:=E.1;set ag:=E.1+1;have eG:ai=E.1:=rfl;have e7:ag=E.1+1:=rfl;set aI:=cA (bk (E.1+2,E.2) vT dS ai) ag P;have eK:aI.1=E.1+2:=rfl
 have cB:WF aI:=by
  have bR:WF (E.1+2,E.2):=λb9 bQ=>W (cQ b9 bQ) (eQ _ 2);have co:WF (bk (E.1+2,E.2) vT dS ai):=ez bR (by omega) (by omega) (by omega)
  exact fW co P (show ag<(bk (E.1+2,E.2) vT dS ai).1 by
   change E.1+1<E.1+2;omega)
 set aU:=d9 aI ai vK;have aV:Extends aI aU:=fj ..
 have cK:WF aU:=ip cB (by omega) (by omega);set ad:=d9 aU ag vK;have dp:Extends aU ad:=fj ..
 have dG:WF ad:=ip cK (by have:=aV.1;omega) (by have:=aV.1;omega);have e0:E.1+2<=ad.1:=by have:=aV.1;have:=dp.1;omega
 have e6:bK P d<=ad.1:=by omega
 rcases g5 dG (by omega:vB<ad.1) (by omega:e9<ad.1) (by omega:vK<ad.1) with⟨d5,cU,ew,dA⟩
 set aQ:=et ad vB e9 vK;have c2:ad.1<=aQ.1:=d5.1;rcases g5 cU (by omega:d4<aQ.1) (by omega:vB<aQ.1) (by omega:vT<aQ.1) with⟨dF,ec,dl,d3⟩
 set ba:=et aQ d4 vB vT;have dE:aQ.1<=ba.1:=dF.1;rcases g5 ec (by omega:d1<ba.1) (by omega:e9<ba.1) (by omega:vT<ba.1) with⟨c9,df,eo,dH⟩
 set bU:=et ba d1 e9 vT;have ex:ad.1<=bU.1:=W c2 (W dE c9.1);set aB:=bk bU cm dS d1;have eV:aB.1=bU.1:=rfl;have dR:WF aB:=ez df (by omega) (by omega) (by omega);have be:=eH dR (by omega:vB<aB.1) (by omega:vM<aB.1);set aJ:=(a4 aB vB vM).1;set aL:=(a4 aB vB vM).2;have dQ:aL<aJ.1:=be.2.1;have eL:aB.1<=aJ.1:=be.2.2.1.1;have aR:=eH be.2.2.2.1 (by omega:vB<aJ.1) (by omega:d4<aJ.1);set L:=(a4 aJ vB d4).1;set bh:=(a4 aJ vB d4).2;have e3:bh<L.1:=aR.2.1;have dc:aJ.1<=L.1:=aR.2.2.1.1;have eJ:aL<L.1:=O dQ dc;set aZ:X:=(L.1+1,L.2);set aA:=L.1;have eB:aZ.1=L.1+1:=rfl;have eT:aA=L.1:=rfl;have dk:WF aZ:=λb9 bQ=>W (aR.2.2.2.1 b9 bQ) (fo _);set aD:=bk (bk (bk aZ aL dS aA) vM bh aA) ek d4 vM;have eZ:aD.1=L.1+1:=rfl
 have cC:WF aD:=by
  have ei:WF (bk aZ aL dS aA):=ez dk (by omega) (by omega) (by omega);have dD:WF (bk (bk aZ aL dS aA) vM bh aA):=ez ei (show vM<L.1+1 by omega) (show bh<L.1+1 by omega) (show aA<L.1+1 by omega);exact ez dD (show ek<L.1+1 by omega) (show d4<L.1+1 by omega) (show vM<L.1+1 by omega)
 have eD:L.1+1<=aD.1:=le_rfl;have dy:WF (bX aD cm vM gp):=eS cC (by omega) (by omega) (by omega);set bj:=bX aD cm vM gp;have eI:aD.1<=bj.1:=(bY ..).1;rcases cH dy (by omega:dS<bj.1) (by have:=C 0 cP;omega:vE 0<bj.1) with⟨dT,en,er,cV⟩
 set bo:=aw bj dS (vE 0);have e1:bj.1<=bo.1:=dT.1;set aG:=dh bo ((Z P).map vE) vM;have eC:aG.1=bo.1:=rfl;have c5:WF aG:=g7 en (λv av=>by simp at av;rcases av with⟨s,k,rfl⟩;have:=C s k;omega) (by omega);have eP:bo.1<=aG.1:=le_rfl
 have bB:=ea (Z P) (λU s=>aw U (vE s) vM) (bK P d) (λs x=>bT (x (vE s)) (x vM)) aG (by omega) c5 (λU s k J aO=>
   have H:=aj.mp k
   cH aO (O (C s H) J) (O g.2.2.2.2.1 J))
  (λs k x bi o=>by rw[o _ (C s (aj.mp k)),o _ g.2.2.2.2.1])
 set bG:=(Z P).foldl (λU s=>aw U (vE s) vM) aG;have e2:aG.1<=bG.1:=bB.1.1
 let cG:=λ(U:X) (j:ℕ)=>
  let b7:=bX U vB (fi P d j) (vC P j);let bD:=aw b7 (vC P j) gp;let bf:=dh bD ((Z P).map (de P d j)) (vC P j);let aS:=dh bf ((Z P).map (dw P d j)) (fi P d j)
  (Z P).foldl (λa1 s=>
   let (aP,Y):=a4 a1 cm (vE s)
   aw (aw aP (de P d j s) Y) (dw P d j s) Y) aS
 let cO:=λ(j:ℕ) (x:ℕ->ℕ)=>
  x (vC P j)=x vB*x (fi P d j)/\
  bT (x (vC P j)) (x gp)/\
  x (vC P j)=((Z P).map (λs=>x (de P d j s))).sum/\
  x (fi P d j)=((Z P).map (λs=>x (dw P d j s))).sum/\
  (∀s < P,bT (x (de P d j s)) (x cm*x (vE s))/\bT (x (dw P d j s)) (x cm*x (vE s)))
 have bm:=ea (Z d) cG (bK P d) cO bG (by omega) bB.2.1 (λU j w J aO=>by
   have m:=aj.mp w;have aa:Extends U (bX U vB (fi P d j) (vC P j)):=bY ..
   have bR:WF (bX U vB (fi P d j) (vC P j)):=eS aO (O g.2.2.1 J) (O (aF j m) J) (O (al j m) J);set b7:=bX U vB (fi P d j) (vC P j);rcases cH bR (O (al j m) (W J aa.1)) (O g.2.2.2.2.2.2.2.2.2.2 (W J aa.1)) with⟨aH,hW2',hS2',hC2'⟩
   set bD:=aw b7 (vC P j) gp;set bf:=dh bD ((Z P).map (de P d j)) (vC P j);have el:WF bf:=g7 hW2' (λv av=>by simp at av;rcases av with⟨s,k,rfl⟩;exact O (N j s m k) (W J (W aa.1 aH.1))) (O (al j m) (W J (W aa.1 aH.1)));set aS:=dh bf ((Z P).map (dw P d j)) (fi P d j);have du:WF aS:=g7 el (λv av=>by simp at av;rcases av with⟨s,k,rfl⟩;exact O (M j s m k) (W J (W aa.1 aH.1))) (O (aF j m) (W J (W aa.1 aH.1)));have ci:Extends bD aS:=Extends.trans (bt ..) (bt ..)
   have bA:=ea (Z P) (λa1 s=>let (aP,Y):=a4 a1 cm (vE s);aw (aw aP (de P d j s) Y) (dw P d j s) Y) (bK P d) (λs x=>bT (x (de P d j s)) (x cm*x (vE s))/\bT (x (dw P d j s)) (x cm*x (vE s)))
    aS (W J (W aa.1 (W aH.1 ci.1))) du
    (λa1 s k aK dO=>by
     have H:=aj.mp k;have ab:=eH dO (O g.2.2.2.2.2.2.2.1 aK) (O (C s H) aK);set aP:=(a4 a1 cm (vE s)).1;set Y:=(a4 a1 cm (vE s)).2;have cv:Y<aP.1:=ab.2.1;rcases cH ab.2.2.2.1 (O (N j s m H) (W aK ab.2.2.1.1)) cv with⟨bF,co,es,dY⟩
     set eU:=aw aP (de P d j s) Y;rcases cH co (O (M j s m H) (W aK (W ab.2.2.1.1 bF.1))) (O cv bF.1) with⟨dU,eh,cX,cW⟩
     refine⟨Extends.trans ab.2.2.1 (Extends.trans bF dU),eh,?_,?_⟩
     . intro x an
       rcases cX x an with⟨dZ,bz⟩;rcases es x dZ with⟨hs'',bC⟩
       rcases ab.2.2.2.2.1 x hs'' with⟨H,dV⟩
       rw[dV] at bC bz;exact⟨H,bC,bz⟩
     . rintro x an ⟨bC,bz⟩
       rcases ab.2.2.2.2.2 x an with⟨aW,a0,cR,ao⟩
       have dL:bT (aW (de P d j s)) (aW Y):=by
        rw[a0 _ (O (N j s m H) aK),cR];exact bC
       rcases dY aW ao dL with⟨F,aT,am⟩
       have c3:bT (F (dw P d j s)) (F Y):=by
        rw[aT _ (O (M j s m H) (W aK ab.2.2.1.1)),a0 _ (O (M j s m H) aK),aT Y cv,cR];exact bz
       rcases cW F am c3 with⟨a3,a9,ar⟩
       exact⟨a3,λi q=>by rw[a9 i (O q (W ab.2.2.1.1 bF.1)),aT i (O q ab.2.2.1.1),a0 i q],ar⟩)
    (λs k x bi o=>by
     have H:=aj.mp k;rw[o _ (N j s m H),o _ (M j s m H),o _ g.2.2.2.2.2.2.2.1,o _ (C s H)])
   refine⟨Extends.trans aa (Extends.trans aH (Extends.trans ci bA.1)),bA.2.1,?_,?_⟩
   . intro x an
     rcases bA.2.2.1 x an with⟨aE,bP⟩
     rcases fb.mp aE with⟨dn,ar⟩
     rcases fb.mp ar with⟨d7,am⟩
     rcases hS2' x am with⟨ao,aN⟩
     rcases d8 ao with⟨bL,ck⟩
     refine⟨bL,ck,aN,?_,?_,λs k=>bP s (aj.mpr k)⟩
     . simpa[fr,Function.comp_def] using d7
     . simpa[fr,Function.comp_def] using dn
   . rintro x an ⟨ck,aN,hcs,hchis,bP⟩
     rcases dq aO (u:=vB) (v:=fi P d j) (z:=vC P j) (O g.2.2.1 J) (O (aF j m) J) (O (al j m) J) an ck with⟨aW,a0,ao⟩
     have cp:∀i < bK P d,aW i=x i:=λi q=>a0 i (O q J);rcases hC2' aW ao (by rw[cp _ (al j m),cp _ g.2.2.2.2.2.2.2.2.2.2];exact aN) with⟨F,aT,am⟩
     have aC:∀i < bK P d,F i=x i:=λi q=>by rw[aT i (O q (W J aa.1)),cp i q]
     have ar:dd bf F:=fb.mpr ⟨by
      have cl:(Z P).map (λs=>F (de P d j s))=(Z P).map (λs=>x (de P d j s)):=dK λs k=>aC _ (N j s m (aj.mp k));rw[aC _ (al j m)];simpa[fr,Function.comp_def,cl] using hcs,am⟩
     have aE:dd aS F:=fb.mpr ⟨by
      have cl:(Z P).map (λs=>F (dw P d j s))=(Z P).map (λs=>x (dw P d j s)):=dK λs k=>aC _ (M j s m (aj.mp k));rw[aC _ (aF j m)];simpa[fr,Function.comp_def,cl] using hchis,ar⟩
     have eu:∀s∈Z P,bT (F (de P d j s)) (F cm*F (vE s))/\bT (F (dw P d j s)) (F cm*F (vE s)):=by
      intro s k;have H:=aj.mp k;rw[aC _ (N j s m H),aC _ (M j s m H),aC _ g.2.2.2.2.2.2.2.1,aC _ (C s H)];exact bP s H
     rcases bA.2.2.2 F aE eu with⟨a3,a9,hs3'⟩
     exact⟨a3,λi q=>by rw[a9 i (O q (W aa.1 (W aH.1 ci.1))),
      aT i (O q aa.1),a0 i q],hs3'⟩)
  (λj w x bi o=>by
   have m:=aj.mp w;have aN:(Z P).map (λs=>x (de P d j s))=(Z P).map (λs=>bi (de P d j s)):=dK λs k=>o _ (N j s m (aj.mp k));have cq:(Z P).map (λs=>x (dw P d j s))=(Z P).map (λs=>bi (dw P d j s)):=dK λs k=>o _ (M j s m (aj.mp k));simp only[cO,o _ (al j m),o _ g.2.2.1,o _ (aF j m),o _ g.2.2.2.2.2.2.2.2.2.2,o _ g.2.2.2.2.2.2.2.1,aN,cq]
   exact cz λ_=>cz λ_=>cz λ_=>
    cz λ_=>forall₂_congr λs k=>by
     rw[o _ (N j s m k),o _ (M j s m k),o _ (C s k)])
 set cE:=(Z d).foldl cG bG;have eN:bG.1<=cE.1:=bm.1.1
 have b6:=ea I.zipIdx (dr P d) (bK P d) (eE P d) cE (by omega) bm.2.1 (λU p ax J aO=>by
   rw[d2] at ax;rcases ax with⟨s,k,rfl⟩
   have y:s<P:=by simpa using k
   have bc:I.zipIdx[s]'k=(I[s]'y,s):=by simp
   rw[bc];exact jj P d U (I[s]'y,s) J aO y (bx.2.2 _ (a7 y)))
  (λp ax x bi o=>by
   rw[d2] at ax;rcases ax with⟨s,k,rfl⟩
   have y:s<P:=by simpa using k
   have bc:I.zipIdx[s]'k=(I[s]'y,s):=by simp
   rw[bc];have R:=bx.2.2 _ (a7 y)
   cases aX:I[s]'y with
   | halt=>
    simp only[eE,o _ (C s y),o _ g.2.2.2.1];exact cz λ_=>forall₂_congr λj w=>by rw[o _ (M j s w y)]
   | inc r nxt=>
    rw[aX] at R;simp only[eE,o _ (C s y),o _ g.2.2.2.2.2.1,o _ g.2.2.1,o _ (C nxt R.2)]
    exact cz λ_=>cz λ_=>forall₂_congr λj w=>by
     rw[o _ (M j s w y),o _ (N j s w y)]
   | decjz r nz z=>
    rw[aX] at R;simp only[eE,o _ (C s y),o _ g.2.2.2.2.2.1,o _ g.2.2.1,o _ (C z R.2.2),o _ (C nz R.2.1),o _ g.2.2.2.2.2.2.2.1,o _ (N r s R.1 y)]
    exact cz λ_=>exists_congr λcI=>exists_congr λcL=>exists_congr λcx=>
     cz λ_=>cz λ_=>cz λ_=>
     cz λ_=>cz λ_=>cz λ_=>
     cz λ_=>forall₂_congr λj w=>by
      rw[o _ (M j s w y),o _ (N j s w y)])
 refine⟨b6.2.1,?_,?_⟩
 .
  intro x an;rcases b6.2.2.1 x an with⟨bI,bV⟩
  rcases bm.2.2.1 x bI with⟨cu,cj⟩
  rcases bB.2.2.1 x cu with⟨b2,b3⟩
  rcases fb.mp b2 with⟨cr,ca⟩
  rcases er x ca with⟨bJ,cs⟩
  rcases d8 bJ with⟨cb,bZ⟩
  rcases cn.mp cb with⟨cf,c1⟩
  rcases cn.mp c1 with⟨eb,dP⟩
  rcases cn.mp dP with⟨c4,dv⟩
  rcases aR.2.2.2.2.1 x dv with⟨bH,dW⟩
  rcases be.2.2.2.2.1 x bH with⟨bS,cZ⟩
  rcases cn.mp bS with⟨cg,aE⟩
  rcases eo x aE with⟨cw,bs⟩
  rcases dl x cw with⟨b1,cc⟩
  rcases ew x b1 with⟨ar,bq⟩
  rcases hp ar with⟨bM,e5⟩
  rcases hp bM with⟨am,e8⟩
  rcases dM.mp am with⟨eA,ds⟩
  rcases cn.mp ds with⟨eM,ao⟩
  rcases dM.mp ao with⟨a2,dN⟩
  rcases dM.mp dN with⟨ae,_⟩
  rw[a2] at bq bs
  refine⟨ae,a2,by omega,by omega,bq,cc,bs,by rw[<-cg,ae],
   by rw[<-cZ,<-dW,<-ae];exact c4.trans eb.symm,
   cf,bZ,by rwa[ae] at cs,by simpa[fr,Function.comp_def] using cr,
   λs k=>b3 s (aj.mpr k),
   λj w=>cj j (aj.mpr w),
   λs k=>by
    have da:(I[s]'k,s)∈I.zipIdx:=by
     rw[d2];exact⟨s,by simpa using k,by simp⟩
    exact bV _ da⟩
 .
  rintro x ⟨ae,a2,hTK,hPK,bq,cc,bs,cg,hMeq,cf,bZ,cs,cr,b3,cj,bV⟩;have bL:dd bE x:=λ_ h=>by cases h
  have ao:dd E x:=dM.mpr ⟨a2,dM.mpr ⟨ae,bL⟩⟩;let F:ℕ->ℕ:=λi=>if i=ai then x vT+1 else if i=ag then P else x i
  have a6:∀i < E.1,F i=x i:=λi q=>by
   simp[F,show i≠ai by omega,show i≠ag by omega]
  have am:dd aI F:=dM.mpr ⟨by simp[F,show ag≠ai by omega],
   cn.mpr ⟨by simp[F,a6 _ (by omega:vT<E.1),a6 _ (by omega:dS<E.1),ae],
    (d6 cQ a6).mpr ao⟩⟩
  rcases gI cB (by omega:ai<aI.1) (by omega:vK<aI.1) am (by simp[F,a6 _ (by omega:vK<E.1)];omega) with⟨eR,cd,bM⟩
  rcases gI cK (by have:=aV.1;omega:ag<aU.1) (by have:=aV.1;omega:vK<aU.1) bM (by
   rw[cd ag (by omega),cd vK (by omega)];simp[F,show ag≠ai by omega,a6 _ (by omega:vK<E.1)];omega) with⟨a3,a9,ar⟩
  have bl:∀i < bK P d,a3 i=x i:=λi q=>by
   rw[a9 i (by have:=aV.1;omega),cd i (by omega),a6 i (by omega)]
  rcases dA a3 ar (by rw[bl _ g.2.2.1,bl _ g.2.2.2.2.2.2.2.2.2.1,bl _ g.2.1,a2];exact bq) with⟨cM,c0,b1⟩
  have bw:∀i < bK P d,cM i=x i:=λi q=>by rw[c0 i (by omega),bl i q]
  rcases d3 cM b1 (by rw[bw _ g.2.2.2.1,bw _ g.2.2.1,bw _ g.1];exact cc) with⟨cy,dg,cw⟩
  have bn:∀i < bK P d,cy i=x i:=λi q=>by rw[dg i (by omega),bw i q]
  rcases dH cy cw (by rw[bn _ g.2.2.2.2.2.2.1,bn _ g.2.2.2.2.2.2.2.2.2.1,bn _ g.1,a2];exact bs) with⟨bN,ej,aE⟩
  have a5:∀i < bK P d,bN i=x i:=λi q=>by rw[ej i (by omega),bn i q]
  have bS:dd aB bN:=cn.mpr ⟨by
   rw[a5 _ g.2.2.2.2.2.2.2.1,a5 _ g.2.2.2.2.2.2.2.2.1,a5 _ g.2.2.2.2.2.2.1,ae];exact cg,aE⟩
  rcases be.2.2.2.2.2 bN bS with⟨cJ,ef,dC,bH⟩
  have b8:∀i < bK P d,cJ i=x i:=λi q=>by rw[ef i (by omega),a5 i q]
  rcases aR.2.2.2.2.2 cJ bH with⟨bW,cN,d0,eg⟩
  have db:∀i < bK P d,bW i=x i:=λi q=>by rw[cN i (by omega),b8 i q]
  let aY:ℕ->ℕ:=λi=>if i=aA then x vB*x vM+1 else bW i
  have bv:∀i < L.1,aY i=bW i:=λi q=>af (by omega);have ap:∀i < bK P d,aY i=x i:=λi q=>by rw[bv i (by omega),db i q]
  have dX:dd aZ aY:=(d6 aR.2.2.2.1 bv).mpr eg
  have cb:dd aD aY:=cn.mpr ⟨by rw[ap _ g.2.2.2.2.2.1,ap _ g.2.2.2.1,ap _ g.2.2.2.2.1];exact cf,
    cn.mpr ⟨by
     rw[ap _ g.2.2.2.2.1,bv bh (by omega),d0,b8 _ g.2.2.1,b8 _ g.2.2.2.1];simp[aY];omega,
     cn.mpr ⟨by
      rw[bv aL (by omega),cN aL (by omega),dC,a5 _ g.2.2.1,a5 _ g.2.2.2.2.1,ap _ g.2.2.2.2.2.2.2.2.1,ae];simp[aY],dX⟩⟩⟩
  rcases dq cC (u:=cm) (v:=vM) (z:=gp) (by omega) (by omega) (by omega) cb (by rw[ap _ g.2.2.2.2.2.2.2.2.2.2,ap _ g.2.2.2.2.2.2.2.1,ap _ g.2.2.2.2.1];exact bZ) with⟨x10,hx10,bJ⟩
  have bO:∀i < bK P d,x10 i=x i:=λi q=>by rw[hx10 i (by omega),ap i q]
  rcases cV x10 bJ (by rw[bO _ g.2.2.2.2.2.2.2.2.1,bO _ (C 0 cP),ae];exact cs) with⟨br,dB,ca⟩
  have bg:∀i < bK P d,br i=x i:=λi q=>by rw[dB i (by omega),bO i q]
  have b2:dd aG br:=fb.mpr ⟨by
   have cT:(Z P).map (λs=>br (vE s))=(Z P).map (λs=>x (vE s)):=dK λs k=>bg _ (C s (aj.mp k));rw[bg _ g.2.2.2.2.1];simpa[fr,Function.comp_def,cT] using cr,ca⟩
  rcases bB.2.2.2 br b2 (λs k=>by
   have H:=aj.mp k;rw[bg _ (C s H),bg _ g.2.2.2.2.1];exact b3 s H) with⟨x13,hx13,cu⟩
  have Q:∀i < bK P d,x13 i=x i:=λi q=>by rw[hx13 i (by omega),bg i q]
  rcases bm.2.2.2 x13 cu (λj w=>by
   have m:=aj.mp w;have aN:(Z P).map (λs=>x13 (de P d j s))=(Z P).map (λs=>x (de P d j s)):=dK λs k=>Q _ (N j s m (aj.mp k));have cq:(Z P).map (λs=>x13 (dw P d j s))=(Z P).map (λs=>x (dw P d j s)):=dK λs k=>Q _ (M j s m (aj.mp k));have bb:=cj j m
   refine⟨by rw[Q _ (al j m),Q _ g.2.2.1,Q _ (aF j m)];exact bb.1,
    by rw[Q _ (al j m),Q _ g.2.2.2.2.2.2.2.2.2.2];exact bb.2.1,
    by rw[Q _ (al j m),aN];exact bb.2.2.1,
    by rw[Q _ (aF j m),cq];exact bb.2.2.2.1,
    λs k=>by
     rw[Q _ (N j s m k),Q _ (M j s m k),Q _ g.2.2.2.2.2.2.2.1,Q _ (C s k)];exact bb.2.2.2.2 s k⟩) with⟨x14,hx14,bI⟩
  have D:∀i < bK P d,x14 i=x i:=λi q=>by rw[hx14 i (by omega),Q i q]
  rcases b6.2.2.2 x14 bI (λp ax=>by
   rw[d2] at ax;rcases ax with⟨s,k,rfl⟩
   have y:s<P:=by simpa using k
   have bc:I.zipIdx[s]'k=(I[s]'y,s):=by simp
   rw[bc];have V:=bV s y;have R:=bx.2.2 _ (a7 y)
   cases aX:I[s]'y with
   | halt=>
    rw[aX] at V;simp only[eE] at V ⊢
    refine⟨by rw[D _ (C s y),D _ g.2.2.2.1];exact V.1,
     λj w=>by rw[D _ (M j s w y)];exact V.2 j w⟩
   | inc r nxt=>
    rw[aX] at V R;simp only[eE] at V ⊢
    refine⟨by rw[D _ (C s y),D _ g.2.2.2.2.2.1];exact V.1,
     by rw[D _ (C s y),D _ g.2.2.1,D _ (C nxt R.2)];exact V.2.1,
     λj w=>by
      rw[D _ (M j s w y),D _ (N j s w y),D _ (C s y)];exact V.2.2 j w⟩
   | decjz r nz z=>
    rw[aX] at V R;simp only[eE] at V ⊢;rcases V with⟨cS,cI,cL,cx,az⟩
    refine⟨by rw[D _ (C s y),D _ g.2.2.2.2.2.1];exact cS,
     cI,cL,cx,by rw[D _ (C s y)];exact az.1,
     by rw[D _ (C s y)];exact az.2.1,
     by rw[D _ (C s y)];exact az.2.2.1,
     by rw[D _ g.2.2.1,D _ (C z R.2.2)];exact az.2.2.2.1,
     by rw[D _ g.2.2.1,D _ (C nz R.2.1)];exact az.2.2.2.2.1,
     by rw[D _ g.2.2.2.2.2.2.2.1];exact az.2.2.2.2.2.1,
     by rw[D _ (N r s R.1 y)];exact az.2.2.2.2.2.2.1,
     λj w=>by rw[D _ (M j s w y),D _ (N j s w y)];exact az.2.2.2.2.2.2.2 j w⟩) with⟨xf,hxf,hsatf⟩
  exact⟨xf,λi q=>by rw[hxf i (by omega),D i q],hsatf⟩
end bL
namespace bL
open RState.mk renaming injEq->ah
open ex ax BigOperators
lemma dZ (n:ℕ) (f:ℕ->ℕ):((Z n).map f).sum=∑ i∈C n,f i:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[e5,gk,gl,gE,gF,ap,ih]
lemma jk {B n d:ℕ} (k:2<=B) (h:B*d+1=d+B^n):
 d=a9 B n:=by
 have o:=ey B n k
 have g:(B-1)*d=(B-1)*a9 B n:=by
  have:(B-1)*d=B*d-d:=by rw[hK,eF]
  have m:d<=B*d:=eo d (by omega);omega
 exact Nat.eq_of_mul_eq_mul_left (by omega) g
lemma i1 (ag:ak aq) (aS:ℕ) (aU:ib ag aS) (cs:(ep ag aS).HasSol):jr ag:=by
 classical
 set P:=ag.length;set y:=aS;rcases cs with⟨x,_,ci⟩
 rcases (ev ag aS aU).2.1 x ci with
  ⟨cO,cN,cP,bU,au,bO,bE,cn,b6,b1,cV,bG,b9,bM,ab,bi⟩
 set K:=x vK;set T:=x vT;set B:=2^K;have w:0<K:=by omega
 have cw:2<=B:=calc 2=2^1:=by norm_num
  _<=2^K:=am (by norm_num) w
 have ao:0<B:=by omega
 have a1:x d4=B^T:=by rw[bO,au]
 have bh:x vM=a9 B (T+1):=by
  apply jk cw;rw[au,a1] at b6;rw[eX];linarith
 have cl:x ek=a9 B T:=by
  have co:x vM=a9 B T+B^T:=by
   rw[bh];dsimp only[a9];exact ap _ T
  rw[co,a1] at b1;omega
 have bj:x cm=2^T-1:=by rw[bE] at cn;omega
 have aV:2^T-1<B:=by
  have:2^T<2^K:=dy (by norm_num) (by omega);omega
 have cB:P<B:=eW bU eP;let e:ℕ->ℕ->ℕ:=λs t=>x (vE s)/B^t%B;let c:ℕ->ℕ->ℕ:=λj t=>x (vC P j)/B^t%B;let aa:ℕ->ℕ->ℕ->ℕ:=λj s t=>x (de P y j s)/B^t%B;let Y:ℕ->ℕ->ℕ->ℕ:=λj s t=>x (dw P y j s)/B^t%B
 have bo:∀t,x vM/B^t%B=if t<T+1 then 1 else 0:=λt=>by
  rw[bh];exact f9 K (T+1) t w
 have bc:∀t,x ek/B^t%B=if t<T then 1 else 0:=λt=>by
  rw[cl];exact f9 K T t w
 have cA:∀t,x d4/B^t%B=if t=T then 1 else 0:=λt=>by
  rw[a1]
  by_cases o:t=T
  . subst o;rw[kR (da ao),ck (by omega:1<B)];simp
  . simp only[o,↓reduceIte]
    by_cases a3:t<T
    . have ax:B^T=B^t*(B*B^(T-t-1)):=by
       rw[<-pow_succ',<-fS];congr 1;omega
      rw[ax,jT _ (da ao),iF]
    . rw[cy (dy (by omega:1<B) (by omega)),gw]
 have J:∀s < P,∀t,e s t<=if t<T+1 then 1 else 0:=λs k t=>by
  have g:=(aE w).mp (bM s k) t;rw[bo t] at g
  by_cases o:t<T+1
  . simp only[o,↓reduceIte] at g ⊢
    by_contra ai;push Not at ai
    have a5:∃b,1<=b/\(e s t).testBit b=true:=by
     have aR:e s t/2≠0:=by omega
     rcases bl aR with⟨j,m⟩
     refine⟨j+1,by omega,?_⟩;rw[bB,pow_succ',<-dP];simpa[bB] using m
    rcases a5 with⟨b,bb,F⟩
    have:=g b F
    have aN:(1:ℕ).testBit b=false:=ff (by
     have:2<=2^b:=calc 2=2^1:=by norm_num
      _<=2^b:=am (by norm_num) bb
     omega)
    simp[aN] at this
  . simp only[o,↓reduceIte] at g ⊢
    by_contra I;rcases bl (by omega:e s t≠0) with⟨b,H⟩
    have:=g b H;simp at this
 have bQ:∀t,∑ s∈C P,e s t=if t<T+1 then 1 else 0:=by
  have aL:∀t,∑ s∈C P,e s t<B:=λt=>by
   have ax:∑ s∈C P,e s t<=∑ _s∈C P,(1:ℕ):=cx λs k=>W (J s (aj.mp (by simpa using k)) t) (by split_ifs<;>omega);simp at ax;omega
  have an:=dL (K:=K) (C P) (λs=>x (vE s)) aL;intro t
  have aH:∑ s∈C P,x (vE s)=x vM:=by
   rw[<-dZ];exact b9.symm
  have:=an t;rw[aH,bo t] at this;exact this.symm
 have aZ:∀t ≤ T,∃! s,s<P/\e s t=1:=by
  intro t o;have cL:∑ s∈C P,e s t=1:=by rw[bQ t,ay (by omega)]
  have bH:∃s∈C P,e s t=1:=by
   by_contra h;push Not at h
   have aJ:∑ s∈C P,e s t=0:=aF λs k=>by
    have R:=J s (al.mp k) t;rw[ay (by omega)] at R;have q:=h s k;omega
   omega
  rcases bH with⟨aX,bv,bC⟩
  refine⟨aX,⟨al.mp bv,bC⟩,λs ⟨k,hes⟩=>?_⟩;by_contra q
  have cJ:e aX t+e s t<=∑ r∈C P,e r t:=by
   have cg:({aX,s}:Finset ℕ) ⊆ C P:=by
    intro r ar;simp at ar;rcases ar with rfl|rfl;exact bv;exact al.mpr k
   have:=Finset.sum_le_sum_of_subset cg (f:=λr=>e r t);rw[dH (Ne.symm q)] at this;exact this
  omega
 let pc:ℕ->ℕ:=λt=>if o:t<=T then (aZ t o).exists.choose else 0
 have E:∀t ≤ T,pc t<P/\e (pc t) t=1/\∀s < P,s≠pc t->e s t=0:=by
  intro t o;have k:=(aZ t o).exists.choose_spec;refine⟨by simp[pc,o];exact k.1,by simp[pc,o];exact k.2,λs bs q=>?_⟩;have R:=J s bs t;rw[ay (by omega)] at R;by_contra I;have aB:e s t=1:=by omega
  have:=(aZ t o).unique ⟨bs,aB⟩ k;exact q (by simp[pc,o,this])
 have bN:pc 0=0:=by
  have bq:=(aE w).mp bG 0;simp only[iR,kV] at bq
  have F:=bq 0 (by
   rw[ck (by change 1<B;omega:1<2^x vK)];decide)
  have cQ:e 0 0=1:=by
   have R:=J 0 aU.1 0;rw[ay (by omega)] at R;by_contra q;have:e 0 0=0:=by omega
   have bz:(e 0 0).testBit 0=true:=by
    simpa[e,B,ko _ (dvd_pow_self 2 (Nat.ne_of_gt w))] using F
   rw[this] at bz;simp at bz
  exact((E 0 (cI T)).2.2 0 aU.1 |>λh=>by
   by_contra q;have:=h (Ne.symm q);omega)
 have aG:∀s < P,∀t,(x cm*x (vE s))/B^t%B=(2^T-1)*e s t:=λs k t=>by
  rw[bj];exact fU K (2^T-1) (x (vE s)) t w aV (λj=>W (J s k j) (by split_ifs<;>omega))
 have aK:∀j < y,∀t ≤ T,aa j (pc t) t=c j t:=by
  intro j m t o
  have az:∀s < P,∀d,d<=T->s≠pc d->aa j s d=0:=by
   intro s k d M q;have g:=(aE w).mp ((ab j m).2.2.2.2 s k).1 d;rw[aG s k d,(E d M).2.2 s k q,iS] at g;by_contra I;rcases bl I with⟨b,H⟩;have:=g b H;simp at this
  have aL:∀d,∑ s∈C P,aa j s d<B:=λd=>by
   by_cases M:d<=T
   . rw[aQ (pc d)]
     . have g:=(aE w).mp ((ab j m).2.2.2.2 (pc d) (E d M).1).1 d
       rw[aG _ (E d M).1 d,(E d M).2.1,hS] at g;exact eW (cM.mp g) aV
     . intro s k q;exact az s (al.mp k) d M q
     . intro h;exact absurd (al.mpr (E d M).1) h
   . have aJ:∀s < P,aa j s d=0:=λs k=>by
      have g:=(aE w).mp ((ab j m).2.2.2.2 s k).1 d;have a2:e s d=0:=by have:=J s k d;rw[af (by omega)] at this;omega
      rw[aG s k d,a2,iS] at g;by_contra I;rcases bl I with⟨b,H⟩;have:=g b H;simp at this
     have:∑ s∈C P,aa j s d=0:=aF λs k=>aJ s (al.mp k);omega
  have an:=dL (K:=K) (C P) (λs=>x (de P y j s)) aL t
  have aH:∑ s∈C P,x (de P y j s)=x (vC P j):=by
   rw[<-dZ];exact(ab j m).2.2.1.symm
  rw[aH] at an;rw[aQ (pc t)] at an
  . exact an.symm
  . intro s k q;exact az s (al.mp k) t o q
  . intro h;exact absurd (al.mpr (E t o).1) h
 have aW:∀j < y,∀t < T,Y j (pc t) t=c j (t+1):=by
  intro j m t o
  have az:∀s < P,∀d,(d<=T->s≠pc d)->Y j s d=0:=by
   intro s k d q;have g:=(aE w).mp ((ab j m).2.2.2.2 s k).2 d
   have a2:e s d=0:=by
    by_cases R:d<=T
    . exact(E d R).2.2 s k (q R)
    . have:=J s k d;rw[af (by omega)] at this;omega
   rw[aG s k d,a2,iS] at g;by_contra I;rcases bl I with⟨b,H⟩;have:=g b H;simp at this
  have aL:∀d,∑ s∈C P,Y j s d<B:=λd=>by
   by_cases M:d<=T
   . rw[aQ (pc d)]
     . have g:=(aE w).mp ((ab j m).2.2.2.2 (pc d) (E d M).1).2 d
       rw[aG _ (E d M).1 d,(E d M).2.1,hS] at g;exact eW (cM.mp g) aV
     . intro s k q;exact az s (al.mp k) d (λ_=>q)
     . intro h;exact absurd (al.mpr (E d M).1) h
   . have:∑ s∈C P,Y j s d=0:=aF λs k=>
      az s (al.mp k) d (λh=>absurd h M)
     omega
  have an:=dL (K:=K) (C P) (λs=>x (dw P y j s)) aL t
  have aH:∑ s∈C P,x (dw P y j s)=x (fi P y j):=by
   rw[<-dZ];exact(ab j m).2.2.2.1.symm
  rw[aH] at an
  have bF:c j (t+1)=x (fi P y j)/B^t%B:=by
   dsimp only[c];rw[(ab j m).1,au,ei K (x (fi P y j)) (t+1) ao];simp[B]
  have b8:∑ s∈C P,Y j s t=Y j (pc t) t:=by
   rw[aQ (pc t)]
   . intro s k q;exact az s (al.mp k) t (λ_=>q)
   . intro h;exact absurd (al.mpr (E t (ch o)).1) h
  rw[bF,an,b8]
 have b7:∀j < y,c j 0=0:=λj m=>by
  dsimp only[c];rw[(ab j m).1,au,ei K (x (fi P y j)) 0 ao];simp
 let ad:ℕ->fq:=λt=>⟨pc t,λj=>if j<y then c j t else 0⟩
 have cu:∀t < T,bA ag (ad t)=some (ad (t+1)):=by
  intro t o;have Z:=(E t (ch o)).1;have Q:=bi (pc t) Z;have aB:e (pc t) t=1:=(E t (ch o)).2.1;have N:=aU.2.2 _ (a7 Z);unfold bA;dsimp only[ad];rw[List.getElem?_eq_getElem Z]
  cases aD:ag[pc t]'Z with
  | halt=>
   rw[aD] at Q;have g:=(aE w).mp Q.1 t;rw[cA t,af (show t≠T by omega)] at g;rw[show x (vE (pc t))/B^t%B=1 from aB] at g;have:=g 0 (by decide);simp at this
  | inc r nxt=>
   rw[aD] at Q N;have bg:=(aE w).mp Q.2.1 (t+1)
   have aP:(x (vE (pc t))*x vB)/B^(t+1)%B=1:=by
    rw[dJ,au,ei K (x (vE (pc t))) (t+1) ao];simpa using aB
   rw[aP] at bg
   have ca:pc (t+1)=nxt:=by
    have cR:1<=e nxt (t+1):=by
     by_contra aJ;have:e nxt (t+1)=0:=by omega
     have F:=bg 0 (by decide);change (e nxt (t+1)).testBit 0=true at F;rw[this] at F;simp at F
    by_contra q;have:=(E (t+1) (by omega)).2.2 nxt N.2 (Ne.symm q);omega
   simp only[ac,ah,ca,b0];funext j
   by_cases m:j<y
   . simp only[m,↓reduceIte]
     have cc:=Q.2.2 j m
     have av:Y j (pc t) t=(if j=r then x (de P y j (pc t))+x (vE (pc t)) else x (de P y j (pc t)))/B^t%B:=by
      dsimp[Y];rw[cc]
     rw[aW j m t o] at av
     by_cases ae:j=r
     . subst ae;simp only[↓reduceIte] at av ⊢
       have b3:∀d,aa j (pc t) d+e (pc t) d<B:=λd=>by
        have aI:=(aE w).mp ((ab j m).2.2.2.2 (pc t) Z).1 d;rw[aG _ Z d] at aI;have bk:=J (pc t) Z d
        by_cases ax:e (pc t) d=0
        . rw[ax,iS] at aI
          have cK:aa j (pc t) d=0:=by
           by_contra I;rcases bl I with⟨b,H⟩;have:=aI b H;simp at this
          omega
        . have:e (pc t) d=1:=by
           have bD:d<T+1:=by
            by_contra b2;rw[af b2] at bk;omega
           rw[ay bD] at bk;omega
          rw[this,hS] at aI;have R:=cM.mp aI;have aR:1<=2^T:=aO T 2 (by norm_num);have a4:2^T<B:=dy (by norm_num) (by omega);calc aa j (pc t) d+e (pc t) d<=(2^T-1)+1:=kM R (iT this)
          _=2^T:=eu aR
          _<B:=a4
       have V:=dL (K:=K) ({0,1}:Finset ℕ) (λL=>if L=0 then x (de P y j (pc t)) else x (vE (pc t))) (λd=>by rw[dH (by decide:(0:ℕ)≠1)];exact b3 d) t;rw[dH (by decide:(0:ℕ)≠1),dH (by decide:(0:ℕ)≠1)] at V;simp only[↓reduceIte,show (1:ℕ)≠0 by decide] at V;change (c j (t+1))=_ at av;rw[V] at av;rw[av,ay m];exact congrArg₂ (.+·) (aK j m t (ch o)).symm aB.symm
     . simp only[ae,↓reduceIte] at av ⊢
       rw[av];exact(aK j m t (ch o)).symm
   . have a0:j≠r:=λa6=>m (a6 ▸ N.1)
     simp[m,a0]
  | decjz r nz z=>
   rw[aD] at Q N;rcases Q with⟨_,U,D,aA,cf,cr,bI,cp,bR,bn,bJ,aY⟩
   have bS:∀d,U/B^d%B<=e (pc t) d:=λd=>by
    have g:=(aE w).mp cr d;change bT (U/B^d%B) (e (pc t) d) at g;have ax:=J (pc t) Z d;have cq:e (pc t) d<=1:=W ax (by split_ifs<;>omega)
    by_cases aC:e (pc t) d=0
    . rw[aC] at g;by_contra ai;push Not at ai
      rcases bl (by omega:U/B^d%B≠0) with⟨b,H⟩;have:=g b H;simp at this
    . have:e (pc t) d=1:=by omega
      rw[this] at g ⊢;by_contra ai;push Not at ai
      have a5:∃b,1<=b/\(U/B^d%B).testBit b=true:=by
       rcases bl (by omega:(U/B^d%B)/2≠0) with⟨L,ba⟩
       refine⟨L+1,by omega,?_⟩;rw[bB,pow_succ',<-dP];simpa[bB] using ba
      rcases a5 with⟨b,bb,F⟩;have:=g b F
      have aN:(1:ℕ).testBit b=false:=ff (by
       have:2<=2^b:=calc 2=2^1:=by norm_num
        _<=2^b:=am (by norm_num) bb
       omega)
      simp[aN] at this
   have aT:∀d,D/B^d%B<=e (pc t) d:=λd=>by
    have g:=(aE w).mp bI d;change bT (D/B^d%B) (e (pc t) d) at g;have cq:e (pc t) d<=1:=W (J (pc t) Z d) (by split_ifs<;>omega)
    by_cases aC:e (pc t) d=0
    . rw[aC] at g;by_contra ai;push Not at ai
      rcases bl (by omega:D/B^d%B≠0) with⟨b,H⟩;have:=g b H;simp at this
    . have:e (pc t) d=1:=by omega
      rw[this] at g ⊢;by_contra ai;push Not at ai;rcases bl (by omega:(D/B^d%B)/2≠0) with⟨L,ba⟩
      have F:(D/B^d%B).testBit (L+1)=true:=by
       rw[bB,pow_succ',<-dP];simpa[bB] using ba
      have:=g (L+1) F
      have aN:(1:ℕ).testBit (L+1)=false:=ff (by
       have:2<=2^(L+1):=calc 2=2^1:=by norm_num
        _<=2^(L+1):=am (by norm_num) (by omega)
       omega)
      simp[aN] at this
   have bK:∀d,U/B^d%B+D/B^d%B=e (pc t) d:=λd=>by
    have V:=dL (K:=K) ({0,1}:Finset ℕ) (λL=>if L=0 then U else D) (λj=>by
      rw[dH (by decide:(0:ℕ)≠1)];simp only[↓reduceIte,show (1:ℕ)≠0 by decide]
      have cG:4<=B:=calc 4=2^2:=by norm_num
       _<=2^K:=am (by norm_num) (by omega)
      have cU:=bS j;have cS:=aT j;have bf:=J (pc t) Z j
      by_cases a3:j<T+1
      . rw[ay a3] at bf;change U/B^j%B+D/B^j%B<B;omega
      . rw[af a3] at bf;change U/B^j%B+D/B^j%B<B;omega) d
    rw[dH (by decide:(0:ℕ)≠1),dH (by decide:(0:ℕ)≠1)] at V;simp only[↓reduceIte,show (1:ℕ)≠0 by decide,cf] at V;exact V.symm
   have br:∀d,(x cm*D)/B^d%B=(2^T-1)*(D/B^d%B):=λd=>by
    rw[bj];exact fU K (2^T-1) D d w aV (λj=>
     W (aT j) (W (J (pc t) Z j) (by split_ifs<;>omega)))
   have cT:aa r (pc t) t=aA/B^t%B+D/B^t%B:=by
    have V:=dL (K:=K) ({0,1}:Finset ℕ) (λL=>if L=0 then aA else D) (λd=>by
      rw[dH (by decide:(0:ℕ)≠1)];simp only[↓reduceIte,show (1:ℕ)≠0 by decide];have g:=(aE w).mp bn d;rw[br d] at g
      by_cases aC:D/B^d%B=0
      . rw[aC,iS] at g
        have bP:aA/B^d%B=0:=by
         by_contra I;rcases bl I with⟨b,H⟩;have:=g b H;simp at this
        rw[bP,aC];exact ao
      . have:D/B^d%B=1:=by
         have:=aT d;have:=J (pc t) Z d;split_ifs at*<;>omega
        rw[this,hS] at g;have R:=cM.mp g;have aR:1<=2^T:=aO T 2 (by norm_num);have a4:2^T<B:=dy (by norm_num) (by omega);calc aA/B^d%B+D/B^d%B<=(2^T-1)+1:=kM R (iT this)
        _=2^T:=eu aR
        _<B:=a4) t
    rw[dH (by decide:(0:ℕ)≠1),dH (by decide:(0:ℕ)≠1)] at V;simp only[↓reduceIte,show (1:ℕ)≠0 by decide,<-bJ] at V;exact V
   have bW:=bK t;rw[aB] at bW;have cC:c r t=aa r (pc t) t:=(aK r N.1 t (ch o)).symm
   have cE:c r (t+1)=aA/B^t%B:=by
    rw[<-aW r N.1 t o];dsimp[Y];rw[aY r N.1];simp
   by_cases aJ:D/B^t%B=0
   . have b4:U/B^t%B=1:=by omega
     have g:=(aE w).mp bn t;rw[br t,aJ,iS] at g
     have cH:aA/B^t%B=0:=by
      by_contra I;rcases bl I with⟨b,H⟩;have:=g b H;simp at this
     have bZ:c r t=0:=by omega
     have bx:=(aE w).mp cp (t+1)
     have aP:(U*x vB)/B^(t+1)%B=1:=by
      rw[dJ,au,ei K U (t+1) ao];simpa using b4
     rw[aP] at bx
     have cj:pc (t+1)=z:=by
      have:1<=e z (t+1):=by
       by_contra I;have:e z (t+1)=0:=by omega
       have F:=bx 0 (by decide);change (e z (t+1)).testBit 0=true at F;rw[this] at F;simp at F
      by_contra q;have:=(E (t+1) (by omega)).2.2 z N.2.2 (Ne.symm q);omega
     simp only[N.1,↓reduceIte,bZ,ac,ah,cj,b0];funext j
     by_cases m:j<y
     . simp only[m,↓reduceIte]
       by_cases ae:j=r
       . subst ae;omega
       . have ar:=aY j m;simp[ae] at ar
         rw[<-aW j m t o];dsimp[Y];rw[ar];exact(aK j m t (ch o)).symm
     . simp[m]
   . have cd:D/B^t%B=1:=by
      have:=aT t;omega
     have bV:c r t≠0:=by omega
     have bw:=(aE w).mp bR (t+1)
     have aP:(D*x vB)/B^(t+1)%B=1:=by
      rw[dJ,au,ei K D (t+1) ao];simpa using cd
     rw[aP] at bw
     have bL:pc (t+1)=nz:=by
      have:1<=e nz (t+1):=by
       by_contra I;have:e nz (t+1)=0:=by omega
       have F:=bw 0 (by decide);change (e nz (t+1)).testBit 0=true at F;rw[this] at F;simp at F
      by_contra q;have:=(E (t+1) (by omega)).2.2 nz N.2.1 (Ne.symm q);omega
     simp only[N.1,↓reduceIte,bV,ac,ah,bL,b0];funext j
     by_cases m:j<y
     . simp only[m,↓reduceIte]
       by_cases ae:j=r
       . subst ae;simp only[↓reduceIte];omega
       . simp only[ae,↓reduceIte]
         have ar:=aY j m;simp[ae] at ar;rw[<-aW j m t o];dsimp[Y];rw[ar];exact(aK j m t (ch o)).symm
     . have a0:j≠r:=λa6=>m (a6 ▸ N.1);simp[m,a0]
 have cv:ad 0=⟨0,λ_=>0⟩:=by
  simp only[ad,bN,ah,b0];funext j;by_cases m:j<y<;>simp[m,b7]
 have cb:ag[(ad T).pc]?=some .halt:=by
  dsimp only[ad];have be:=(E T le_rfl).1;have bm:=(E T le_rfl).2.1;rw[List.getElem?_eq_getElem be];have Q:=bi (pc T) be
  cases aD:ag[pc T]'be with
  | halt=>rfl
  | inc r nxt=>
   rw[aD] at Q;have g:=(aE w).mp Q.1 T;rw[bc T,af (by omega),show x (vE (pc T))/B^T%B=1 from bm] at g;have:=g 0 (by decide);simp at this
  | decjz r nz z=>
   rw[aD] at Q;have g:=(aE w).mp Q.1 T;rw[bc T,af (by omega),show x (vE (pc T))/B^T%B=1 from bm] at g;have:=g 0 (by decide);simp at this
 exact⟨T,ad T,by rw[<-cv];exact jB ad cu,cb⟩
end bL
namespace bL
open ex ax BigOperators
lemma ig (M:ak aq) (ae:ℕ) (ab:ib M ae) (a6:jr M):(ep M ae).HasSol:=by
 set P:=M.length;set d:=ae;rcases a6 with⟨T,bo,bk,aa⟩
 rcases j0 bk with⟨g,aD,aJ,ai⟩
 have aR:∀t ≤ T,(g t).pc<P:=λt k=>by
  by_cases aU:t<T
  . exact(j2 ab (ai t aU)).1
  . have:t=T:=(by omega);subst this;rw[aJ]
    by_contra a3;rw[List.getElem?_eq_none (cj a3)] at aa;cases aa
 have bi:∀t ≤ T,∀j,(g t).regs j<=t:=by
  intro t k;induction t with
  | zero=>intro j;rw[aD]
  | succ t ih=>exact j1 (ai t (by omega)) (ih (by omega))
 have ao:∀t ≤ T,∀j,(g t).regs j<=2^T-1:=λt k j=>
  W (bi t k j) (W k (hq T))
 let K:=max T P+1;let B:=2^K;have w:0<K:=by omega
 have bm:2<=B:=calc 2=2^1:=by norm_num
  _<=2^K:=am (by norm_num) w
 have ad:0<B:=by omega
 have an:2^T-1<B:=by
  have:2^T<2^K:=dy (by norm_num) (by omega);omega
 have aC:∀t ≤ T,∀j,(g t).regs j<B:=λt k j=>
  eW (ao t k j) an
 let x:ℕ->ℕ:=λi=>
  if i=vT then T
  else if i=vK then K
  else if i=vB then B
  else if i=d4 then B^T
  else if i=vM then a9 B (T+1)
  else if i=ek then a9 B T
  else if i=d1 then 2^T
  else if i=cm then 2^T-1
  else if i=dS then 1
  else if i=e9 then 2
  else if i=gp then (2^T-1)*a9 B (T+1)
  else if i<11+P then
   let s:=i-11
   ∑ t∈C (T+1),(if (g t).pc=s then 1 else 0)*B^t
  else if i<11+P+d then
   let j:=i-(11+P)
   ∑ t∈C (T+1),(g t).regs j*B^t
  else if i<11+P+2*d then
   let j:=i-(11+P+d)
   ∑ t∈C T,(g (t+1)).regs j*B^t
  else if i<11+P+2*d+d*P then
   let ax:=i-(11+P+2*d);let j:=ax/P;let s:=ax%P
   ∑ t∈C (T+1),(if (g t).pc=s then (g t).regs j else 0)*B^t
  else if i<bK P d then
   let ax:=i-(11+P+2*d+d*P);let j:=ax/P;let s:=ax%P
   ∑ t∈C T,(if (g t).pc=s then (g (t+1)).regs j else 0)*B^t
  else 0
 have aA:∀s < P,x (vE s)=∑ t∈C (T+1),(if (g t).pc=s then 1 else 0)*B^t:=by
  intro s o;dsimp only[x]
  simp only[vE,vT,vK,vB,d4,vM,ek,d1,cm,dS,e9,gp,show 11+s≠0 by omega,show 11+s≠1 by omega,show 11+s≠2 by omega,show 11+s≠3 by omega,
   show 11+s≠4 by omega,show 11+s≠5 by omega,show 11+s≠6 by omega,show 11+s≠7 by omega,
   show 11+s≠8 by omega,show 11+s≠9 by omega,show 11+s≠10 by omega,
   show 11+s<11+P by omega,↓reduceIte,bU]
 have aN:∀j < d,x (vC P j)=∑ t∈C (T+1),(g t).regs j*B^t:=by
  intro j y;dsimp only[x]
  simp only[vC,vT,vK,vB,d4,vM,ek,d1,cm,dS,e9,gp,show 11+P+j≠0 by omega,show 11+P+j≠1 by omega,show 11+P+j≠2 by omega,show 11+P+j≠3 by omega,
   show 11+P+j≠4 by omega,show 11+P+j≠5 by omega,show 11+P+j≠6 by omega,show 11+P+j≠7 by omega,
   show 11+P+j≠8 by omega,show 11+P+j≠9 by omega,show 11+P+j≠10 by omega,
   show¬(11+P+j<11+P) by omega,show 11+P+j<11+P+d by omega,↓reduceIte,bU]
 have aS:∀j < d,x (fi P d j)=∑ t∈C T,(g (t+1)).regs j*B^t:=by
  intro j y;dsimp only[x]
  simp only[fi,vT,vK,vB,d4,vM,ek,d1,cm,dS,e9,gp,show 11+P+d+j≠0 by omega,show 11+P+d+j≠1 by omega,show 11+P+d+j≠2 by omega,show 11+P+d+j≠3 by omega,
   show 11+P+d+j≠4 by omega,show 11+P+d+j≠5 by omega,show 11+P+d+j≠6 by omega,show 11+P+d+j≠7 by omega,
   show 11+P+d+j≠8 by omega,show 11+P+d+j≠9 by omega,show 11+P+d+j≠10 by omega,
   show¬(11+P+d+j<11+P) by omega,show¬(11+P+d+j<11+P+d) by omega,
   show 11+P+d+j<11+P+2*d by omega,↓reduceIte,
   show 11+P+d+j-(11+P+d)=j by omega]
 have az:∀j s,j<d->s<P->x (de P d j s)=∑ t∈C (T+1),(if (g t).pc=s then (g t).regs j else 0)*B^t:=by
  intro j s y o;have aI:0<P:=by omega
  have bn:j*P+s<d*P:=calc j*P+s<j*P+P:=by omega
   _=(j+1)*P:=by ring
   _<=d*P:=b4 P y
  have aL:(j*P+s)/P=j:=by rw[dJ j P,kH aI,cy o,a8]
  have aH:(j*P+s)%P=s:=by rw[dJ j P,kI,ck o]
  dsimp[x,de,vT,vK,vB,d4,vM,ek,d1,cm,dS,e9,gp]
  simp only[show 11+P+2*d+j*P+s≠0 by omega,
   show 11+P+2*d+j*P+s≠1 by omega,show 11+P+2*d+j*P+s≠2 by omega,
   show 11+P+2*d+j*P+s≠3 by omega,show 11+P+2*d+j*P+s≠4 by omega,
   show 11+P+2*d+j*P+s≠5 by omega,show 11+P+2*d+j*P+s≠6 by omega,
   show 11+P+2*d+j*P+s≠7 by omega,show 11+P+2*d+j*P+s≠8 by omega,
   show 11+P+2*d+j*P+s≠9 by omega,show 11+P+2*d+j*P+s≠10 by omega,
   show¬(11+P+2*d+j*P+s<11+P) by omega,
   show¬(11+P+2*d+j*P+s<11+P+d) by omega,
   show¬(11+P+2*d+j*P+s<11+P+2*d) by omega,
   show 11+P+2*d+j*P+s<11+P+2*d+d*P by linarith,↓reduceIte]
  have aG:11+P+2*d+j*P+s-(11+P+2*d)=j*P+s:=by omega
  rw[aG,aL,aH]
 have au:∀j s,j<d->s<P->x (dw P d j s)=∑ t∈C T,(if (g t).pc=s then (g (t+1)).regs j else 0)*B^t:=by
  intro j s y o;have aI:0<P:=by omega
  have bn:j*P+s<d*P:=calc j*P+s<j*P+P:=by omega
   _=(j+1)*P:=by ring
   _<=d*P:=b4 P y
  have aL:(j*P+s)/P=j:=by rw[dJ j P,kH aI,cy o,a8]
  have aH:(j*P+s)%P=s:=by rw[dJ j P,kI,ck o]
  have bq:2*d*P=d*P+d*P:=by ring
  dsimp[x,dw,bK,vT,vK,vB,d4,vM,ek,d1,cm,dS,e9,gp]
  simp only[show 11+P+2*d+d*P+j*P+s≠0 by omega,
   show 11+P+2*d+d*P+j*P+s≠1 by omega,show 11+P+2*d+d*P+j*P+s≠2 by omega,
   show 11+P+2*d+d*P+j*P+s≠3 by omega,show 11+P+2*d+d*P+j*P+s≠4 by omega,
   show 11+P+2*d+d*P+j*P+s≠5 by omega,show 11+P+2*d+d*P+j*P+s≠6 by omega,
   show 11+P+2*d+d*P+j*P+s≠7 by omega,show 11+P+2*d+d*P+j*P+s≠8 by omega,
   show 11+P+2*d+d*P+j*P+s≠9 by omega,show 11+P+2*d+d*P+j*P+s≠10 by omega,
   show¬(11+P+2*d+d*P+j*P+s<11+P) by omega,
   show¬(11+P+2*d+d*P+j*P+s<11+P+d) by omega,
   show¬(11+P+2*d+d*P+j*P+s<11+P+2*d) by omega,
   show¬(11+P+2*d+d*P+j*P+s<11+P+2*d+d*P) by omega,
   show 11+P+2*d+d*P+j*P+s<11+P+2*d+2*d*P by omega,↓reduceIte]
  have aG:11+P+2*d+d*P+j*P+s-(11+P+2*d+d*P)=j*P+s:=by omega
  rw[aG,aL,aH]
 have F:∀s < P,∀t,x (vE s)/B^t%B=if t<T+1 then (if (g t).pc=s then 1 else 0) else 0:=λs o t=>by
  rw[aA s o];exact cK K (T+1) w _ (λ_=>by split_ifs<;>omega) t
 have bf:∀t,x vM/B^t%B=if t<T+1 then 1 else 0:=λt=>by
  have bc:x vM=a9 B (T+1):=by simp[x,vM,vT,vK,vB,d4]
  rw[bc];exact f9 K (T+1) t w
 have aX:∀t,x ek/B^t%B=if t<T then 1 else 0:=λt=>by
  have be:x ek=a9 B T:=by simp[x,ek,vT,vK,vB,d4,vM]
  rw[be];exact f9 K T t w
 have ba:∀t,x d4/B^t%B=if t=T then 1 else 0:=λt=>by
  have a0:x d4=B^T:=by simp[x,d4,vT,vK,vB]
  rw[a0]
  by_cases k:t=T
  . subst k;rw[kR (da ad),ck (by omega:1<B)];simp
  . simp only[k,↓reduceIte]
    by_cases aU:t<T
    . rw[show B^T=B^t*(B*B^(T-t-1)) by rw[<-pow_succ',<-fS];congr 1;omega,
       jT _ (da ad),iF]
    . rw[cy (dy (by omega:1<B) (by omega)),gw]
 have aW:∀t < T,M[(g t).pc]?≠some .halt:=λt k bj=>by
  have:=ai t k;simp[bA,bj] at this
 have a5:hF M ae x:=by
  refine⟨by simp[x,dS,vT,vK,vB,d4,vM,ek,d1,cm],
   by simp[x,e9,dS,vT,vK,vB,d4,vM,ek,d1,cm],
   by simp[x,vT,vK];omega,by simp[x,vK,vT];omega,
   by simp[x,vB,vK,vT,B],by simp[x,d4,vB,vT,vK,B],by simp[x,d1,e9,vT,vK,vB,d4,vM,ek],
   by simp[x,cm,d1,vT,vK,vB,d4,vM,ek];have:=aO T 2 (by norm_num);omega,
   by simp[x,vB,vM,d4,vT,vK,B];
      have aT:=ey B (T+1) bm;
      have L:(B-1)*a9 B (T+1)=B*a9 B (T+1)-a9 B (T+1):=by rw[hK,eF];
      have a4:a9 B (T+1)<=B*a9 B (T+1):=eo _ ad;
      rw[L,pow_succ'] at aT;
      dsimp only[B] at aT a4;omega,
   by simp[x,ek,d4,vM,vT,vK,vB,a9,ap],
   by simp[x,gp,cm,vM,vT,vK,vB,d4,ek,d1,dS,e9],
   ?_,?_,?_,?_,?_⟩
  .
   rw[aE w];intro t;rw[F 0 ab.1 t]
   cases t with
   | zero=>
    simp only[iR,kV,ck (by omega:1<B),ky,aD,↓reduceIte];simp[bT]
   | succ t=>
    have bb:1<(2^K)^(t+1):=Nat.one_lt_pow (gg t) (by omega:1<2^K);rw[cy bb,gw];intro _ a1;simp at a1
  .
   rw[dZ];calc x vM=∑ t∈C (T+1),1*B^t:=by simp[x,vM,vT,vK,vB,d4,a9]
   _=∑ t∈C (T+1),(∑ s∈C P,if (g t).pc=s then 1 else 0)*B^t:=by
    refine av rfl λt k=>?_
    have L:∑ s∈C P,(if (g t).pc=s then 1 else 0)=1:=by
     rw[aQ (g t).pc]
     . simp
     . intro s _ N;simp[Ne.symm N]
     . intro h;exact absurd (al.mpr (aR t (by have:=al.mp k;omega))) h
    rw[L]
   _=∑ s∈C P,∑ t∈C (T+1),(if (g t).pc=s then 1 else 0)*B^t:=by
    simp_rw [iV];exact iI
   _=∑ s∈C P,x (vE s):=av rfl λs o=>(aA s (al.mp o)).symm
  .
   intro s o;rw[aE w];intro t;rw[F s o t,bf t];split_ifs<;>simp[bT]
  .
   intro j y;refine⟨?_,?_,?_,?_,?_⟩
   . rw[aN j y,aS j y]
     have V:x vB=B:=by simp[x,vB,vT,vK]
     rw[V,jD,aD];simp only[jI,a8,bI];exact av rfl λt _=>by rw[pow_succ'];ring
   . rw[aE w];intro t
     rw[aN j y];have ag:∑ m∈C (T+1),(g m).regs j*B^m=∑ m∈C (T+1),(if m<=T then (g m).regs j else 0)*B^m:=av rfl λm I=>by rw[ay (by have:=al.mp I;omega)]
     rw[ag,cK K (T+1) w _ (λm=>by split_ifs with I;exact aC m I j;omega) t]
     have bg:x gp=(2^T-1)*a9 B (T+1):=by
      simp[x,gp,vT,vK,vB,d4,vM,ek,d1,cm,dS,e9]
     have aV:=iw K (T+1) (2^T-1) t w an;rw[bg];dsimp only[B] at aV ⊢;rw[aV]
     by_cases k:t<T+1
     . simp only[k,↓reduceIte,show t<=T by omega];exact cM.mpr (ao t (by omega) j)
     . simp[k,bT]
   . rw[aN j y,dZ]
     calc ∑ t∈C (T+1),(g t).regs j*B^t=∑ t∈C (T+1),(∑ s∈C P,if (g t).pc=s then (g t).regs j else 0)*B^t:=by
           refine av rfl λt k=>?_;rw[aQ (g t).pc]
           . simp
           . intro s _ N;simp[Ne.symm N]
           . intro h;exact absurd (al.mpr (aR t (by have:=al.mp k;omega))) h
     _=∑ s∈C P,∑ t∈C (T+1),(if (g t).pc=s then (g t).regs j else 0)*B^t:=by
      simp_rw [iV];exact iI
     _=∑ s∈C P,x (de P d j s):=av rfl λs o=>(az j s y (al.mp o)).symm
   . rw[aS j y,dZ]
     calc ∑ t∈C T,(g (t+1)).regs j*B^t=∑ t∈C T,(∑ s∈C P,if (g t).pc=s then (g (t+1)).regs j else 0)*B^t:=by
           refine av rfl λt k=>?_;rw[aQ (g t).pc]
           . simp
           . intro s _ N;simp[Ne.symm N]
           . intro h;exact absurd (al.mpr (aR t (by have:=al.mp k;omega))) h
     _=∑ s∈C P,∑ t∈C T,(if (g t).pc=s then (g (t+1)).regs j else 0)*B^t:=by
      simp_rw [iV];exact iI
     _=∑ s∈C P,x (dw P d j s):=av rfl λs o=>(au j s y (al.mp o)).symm
   . intro s o
     have aK:∀t,(x cm*x (vE s))/B^t%B=(2^T-1)*(if t<T+1 then (if (g t).pc=s then 1 else 0) else 0):=λt=>by
      have:x cm=2^T-1:=by simp[x,cm,vT,vK,vB,d4,vM,ek,d1]
      rw[this,fU K (2^T-1) (x (vE s)) t w an (λm=>by rw[F s o m];split_ifs<;>omega),F s o t]
     constructor
     . rw[aE w];intro t
       rw[az j s y o];have ag:∑ m∈C (T+1),(if (g m).pc=s then (g m).regs j else 0)*B^m=∑ m∈C (T+1),(if m<=T/\(g m).pc=s then (g m).regs j else 0)*B^m:=av rfl λm I=>by simp[show m<=T by have:=al.mp I;omega]
       rw[ag,cK K (T+1) w _ (λm=>by split_ifs with I;exact aC m I.1 j;omega) t,aK t]
       by_cases k:t<T+1
       . simp only[k,show t<=T by omega,b0,↓reduceIte];split_ifs
         . simp only[hS];exact cM.mpr (ao t (by omega) j)
         . simp[bT]
       . simp[k,bT]
     . rw[aE w];intro t
       rw[au j s y o];have ag:∑ m∈C T,(if (g m).pc=s then (g (m+1)).regs j else 0)*B^m=∑ m∈C T,(if m<T/\(g m).pc=s then (g (m+1)).regs j else 0)*B^m:=av rfl λm I=>by simp[al.mp I]
       rw[ag,cK K T w _ (λm=>by split_ifs with I;exact aC (m+1) (by omega) j;omega) t,aK t]
       by_cases k:t<T
       . simp only[k,show t<T+1 by omega,b0,↓reduceIte];split_ifs
         . simp only[hS];exact cM.mpr (ao (t+1) (by omega) j)
         . simp[bT]
       . simp[k,bT]
  .
   intro s o
   have aK:∀t,(x cm*x (vE s))/B^t%B=(2^T-1)*(if t<T+1 then (if (g t).pc=s then 1 else 0) else 0):=λt=>by
    have:x cm=2^T-1:=by simp[x,cm,vT,vK,vB,d4,vM,ek,d1]
    rw[this,fU K (2^T-1) (x (vE s)) t w an (λm=>by rw[F s o m];split_ifs<;>omega),F s o t]
   cases Q:M[s]'o with
   | halt=>
    refine⟨?_,?_⟩
    . rw[aE w];intro t;rw[F s o t,ba t]
      by_cases k:t<T
      . have N:(g t).pc≠s:=λE=>by
         have L:=aW t k;rw[E,List.getElem?_eq_getElem o,Q] at L;exact L rfl
        simp[show t<T+1 by omega,N,show t≠T by omega,bT]
      . by_cases E:t=T
        . subst E;simp;split_ifs<;>simp[bT]
        . simp[show¬t<T+1 by omega,E,bT]
    . intro j y;rw[au j s y o];apply aF;intro t k
      have N:(g t).pc≠s:=λE=>by
       have L:=aW t (al.mp k);rw[E,List.getElem?_eq_getElem o,Q] at L;exact L rfl
      simp[N]
   | inc r nxt=>
    have Y:=ab.2.2 _ (a7 o);rw[Q] at Y
    have R:∀t < T,(g t).pc=s->(g (t+1)).pc=nxt/\∀j,(g (t+1)).regs j=if j=r then (g t).regs j+1 else (g t).regs j:=λt k aP=>by
     have H:=ai t k;unfold bA at H;rw[aP,List.getElem?_eq_getElem o,Q] at H;simp only[ac] at H;exact⟨by rw[<-H],λj=>by rw[<-H];dsimp;split_ifs with y<;>simp[y]⟩
    have J:(g T).pc≠s:=λE=>by
     rw[aJ] at E;rw[E,List.getElem?_eq_getElem o,Q] at aa;cases aa
    refine⟨?_,?_,?_⟩
    . rw[aE w];intro t;rw[F s o t,aX t]
      by_cases k:t<T
      . simp[show t<T+1 by omega,k];split_ifs<;>simp[bT]
      . by_cases E:t=T
        . subst E;simp[J,bT]
        . simp[show¬t<T+1 by omega,k,bT]
    . rw[aE w];intro t
      have V:x vB=B:=by simp[x,vB,vT,vK]
      rw[V,dJ,ei K (x (vE s)) t ad,F nxt Y.2 t]
      cases t with
      | zero=>simp[bT]
      | succ t=>
       simp only[gg,↓reduceIte,cQ];dsimp only[B] at F ⊢;rw[F s o t]
       by_cases k:t<T
       . simp only[show t<T+1 by omega,show t+1<T+1 by omega,↓reduceIte]
         split_ifs with q hn
         . simp[bT]
         . exact absurd ((R t k q).1) hn
         . simp[bT]
         . simp[bT]
       . by_cases E:t=T
         . subst E;simp[J,bT]
         . simp[show¬t<T+1 by omega,show¬t+1<T+1 by omega,bT]
    . intro j y;rw[au j s y o,az j s y o,aA s o]
      rw[ap,af J,ap,af J];simp only[jI,a8]
      by_cases Z:j=r
      . subst Z;simp only[↓reduceIte,<-bh]
        refine av rfl λt k=>?_;split_ifs with q
        . rw[(R t (al.mp k) q).2 j];simp;ring
        . simp
      . simp only[Z,↓reduceIte]
        refine av rfl λt k=>?_;split_ifs with q
        . rw[(R t (al.mp k) q).2 j];simp[Z]
        . rfl
   | decjz r nz z=>
    have Y:=ab.2.2 _ (a7 o);rw[Q] at Y
    have J:(g T).pc≠s:=λE=>by
     rw[aJ] at E;rw[E,List.getElem?_eq_getElem o,Q] at aa;cases aa
    have R:∀t < T,(g t).pc=s->(if (g t).regs r=0 then (g (t+1)).pc=z/\(g (t+1)).regs=(g t).regs else (g (t+1)).pc=nz/\∀j,(g (t+1)).regs j=if j=r then (g t).regs j-1 else (g t).regs j):=by
     intro t k aP;have H:=ai t k;unfold bA at H;rw[aP,List.getElem?_eq_getElem o,Q] at H
     by_cases D:(g t).regs r=0
     . simp only[D,↓reduceIte,ac] at H ⊢
       exact⟨by rw[<-H],by rw[<-H]⟩
     . simp only[D,↓reduceIte,ac] at H ⊢
       exact⟨by rw[<-H],λj=>by rw[<-H];dsimp;split_ifs with y<;>simp[y]⟩
    let aB:=∑ t∈C T,(if (g t).pc=s/\(g t).regs r=0 then 1 else 0)*B^t;let U:=∑ t∈C T,(if (g t).pc=s/\(g t).regs r≠0 then 1 else 0)*B^t;let ar:=∑ t∈C T,(if (g t).pc=s/\(g t).regs r≠0 then (g t).regs r-1 else 0)*B^t;refine⟨?_,aB,U,ar,?_,?_,?_,?_,?_,?_,?_,?_⟩
    . rw[aE w];intro t;rw[F s o t,aX t]
      by_cases k:t<T
      . simp[show t<T+1 by omega,k];split_ifs<;>simp[bT]
      . by_cases E:t=T
        . subst E;simp[J,bT]
        . simp[show¬t<T+1 by omega,k,bT]
    . rw[aA s o,ap,af J];simp only[jI,a8]
      dsimp[aB,U];rw[<-bh];exact av rfl λt _=>by by_cases q:(g t).pc=s<;>by_cases D:(g t).regs r=0<;>simp[q,D]
    . rw[aE w];intro t
      rw[cK K T w _ (λ_=>by split_ifs<;>omega) t,F s o t]
      by_cases k:t<T
      . simp only[k,show t<T+1 by omega,↓reduceIte]
        by_cases q:(g t).pc=s<;>by_cases D:(g t).regs r=0<;>simp[q,D,bT]
      . simp[k,bT]
    . rw[aE w];intro t
      rw[cK K T w _ (λ_=>by split_ifs<;>omega) t,F s o t]
      by_cases k:t<T
      . simp only[k,show t<T+1 by omega,↓reduceIte]
        by_cases q:(g t).pc=s<;>by_cases D:(g t).regs r=0<;>simp[q,D,bT]
      . simp[k,bT]
    . rw[aE w];intro t
      have V:x vB=B:=by simp[x,vB,vT,vK]
      rw[V,dJ,ei K aB t ad,F z Y.2.2 t]
      cases t with
      | zero=>simp[bT]
      | succ t=>
       simp only[gg,↓reduceIte,cQ];dsimp only[aB,B] at*;rw[cK K T w _ (λ_=>by split_ifs<;>omega) t]
       by_cases k:t<T
       . simp only[k,show t+1<T+1 by omega,↓reduceIte]
         split_ifs with q D
         . simp[bT]
         . have:=R t k q.1;simp[q.2] at this;exact absurd this.1 D
         . simp[bT]
         . simp[bT]
       . simp[k,bT]
    . rw[aE w];intro t
      have V:x vB=B:=by simp[x,vB,vT,vK]
      rw[V,dJ,ei K U t ad,F nz Y.2.1 t]
      cases t with
      | zero=>simp[bT]
      | succ t=>
       simp only[gg,↓reduceIte,cQ];dsimp only[U,B] at*;rw[cK K T w _ (λ_=>by split_ifs<;>omega) t]
       by_cases k:t<T
       . simp only[k,show t+1<T+1 by omega,↓reduceIte]
         split_ifs with q hn
         . simp[bT]
         . have:=R t k q.1;simp[q.2] at this;exact absurd this.1 hn
         . simp[bT]
         . simp[bT]
       . simp[k,bT]
    . rw[aE w];intro t
      have aZ:x cm=2^T-1:=by simp[x,cm,vT,vK,vB,d4,vM,ek,d1]
      have a2:ar=∑ m∈C T,(if m<T/\(g m).pc=s/\(g m).regs r≠0 then (g m).regs r-1 else 0)*B^m:=av rfl λm I=>by simp[al.mp I]
      have bl:ar/B^t%B=if t<T then (if (g t).pc=s/\(g t).regs r≠0 then (g t).regs r-1 else 0) else 0:=by
       rw[a2,cK K T w _ (λm=>by split_ifs with I;exact eW (ki _ _) (aC m (ch I.1) r);omega) t]
       by_cases k:t<T<;>simp[k]
      have aY:∀m,U/B^m%B=if m<T then (if (g m).pc=s/\(g m).regs r≠0 then 1 else 0) else 0:=λm=>by
       dsimp only[U];exact cK K T w _ (λ_=>by split_ifs<;>omega) m
      rw[aZ,fU K (2^T-1) U t w an (λm=>by
       rw[aY m];split_ifs<;>omega),
       aY t,bl]
      by_cases k:t<T
      . simp only[k,b0,↓reduceIte];split_ifs
        . simp only[hS];exact cM.mpr (W (ki _ _) (ao t (by omega) r))
        . simp[bT]
      . simp[k,bT]
    . rw[az r s Y.1 o,ap,af J];simp only[jI,a8]
      dsimp[ar,U];rw[<-bh];refine av rfl λt _=>?_
      by_cases q:(g t).pc=s<;>by_cases D:(g t).regs r=0<;>simp[q,D]
      rw[hK,eF,eu (eo _ (km D))]
    . intro j y;rw[au j s y o]
      by_cases Z:j=r
      . subst Z;simp only[↓reduceIte];dsimp[ar]
        refine av rfl λt k=>?_;have aj:=R t (al.mp k)
        by_cases q:(g t).pc=s<;>by_cases D:(g t).regs j=0
        . have:=aj q;simp[D] at this;simp[q,D,this.2]
        . have:=aj q;simp[D] at this;simp[q,D,this.2 j]
        . simp[q,D]
        . simp[q,D]
      . simp only[Z,↓reduceIte]
        rw[az j s y o,ap,af J];simp only[jI,a8];refine av rfl λt k=>?_;have aj:=R t (al.mp k)
        by_cases q:(g t).pc=s<;>by_cases D:(g t).regs r=0
        . have:=aj q;simp[D] at this;simp[q,this.2]
        . have:=aj q;simp[D] at this;simp[q,this.2 j,Z]
        . simp[q]
        . simp[q]
 rcases (ev M ae ab).2.2 x a5 with⟨x',_,hsat'⟩
 exact jz (ev M ae ab).1 hsat'
lemma ix (d:ak aq) (g:ℕ) (k:ib d g):
 jr d ↔ (ep d g).HasSol:=
 ⟨ig d g k,i1 d g k⟩
end bL
namespace bL
open RState.mk renaming injEq->ah
def di (d:ℕ):aq->aq
 | .halt=>.halt
 | .inc r nxt=>.inc r (d+nxt)
 | .decjz r nz z=>.decjz r (d+nz) (d+z)
def ec (roff:ℕ):aq->aq
 | .halt=>.halt
 | .inc r nxt=>.inc (r+roff) nxt
 | .decjz r nz z=>.decjz (r+roff) nz z
def cP (A B:ak aq):ak aq:=A++B.map (di A.length)
def au:ak (ak aq)->ak aq
 | []=>[]
 | B :: Bs=>cP B (au Bs)
def aN (d g k:ℕ) (B:ak aq):ak aq:=B.map λm=>match m with
  | .halt=>.halt
  | .inc r nxt=>.inc r (if nxt=g then k else d+nxt)
  | .decjz r nz z=>
   .decjz r (if nz=g then k else d+nz) (if z=g then k else d+z)
def aB (r:ℕ) (d:ak aq):ak aq:=.decjz r 1 (1+d.length) :: aN 1 d.length 0 d
def cs (r:ℕ) (g k:ak aq):ak aq:=
 let m:=2;let d:=2+g.length;let o:=d+k.length
 [.decjz r 1 m,.inc r d]++aN m g.length o g++k.map (di d)
def cT (B:ak aq):Prop:=∀d∈B,match d with
  | .halt=>False
  | .inc _ nxt=>nxt<=B.length
  | .decjz _ nz z=>nz<=B.length/\z<=B.length
lemma dT (B:ak aq) (roff:ℕ) (h:cT B):
 cT (B.map (ec roff)):=by
 intro k d;simp only[g3] at d;rcases d with⟨i,g,rfl⟩
 have:=h i g;cases i<;>simpa[ec] using this
lemma dC {A B:ak aq} (o:cT A) (k:cT B):
 cT (cP A B):=by
 intro g d;simp only[cP,az,g3,dn,eA] at d ⊢;rcases d with m |⟨i,q,rfl⟩
 . have:=o g m;cases g<;>simp_all<;>omega
 . have:=k i q;cases i<;>simp_all [di]<;>omega
lemma aV {d:ak (ak aq)} (h:∀B∈d,cT B):
 cT (au d):=by
 induction d with
 | nil=>intro _ m;cases m
 | cons B d ih=>
  exact dC (h B (fQ ..)) (ih λg k=>h g (a1 _ k))
lemma eM (r:ℕ) {B:ak aq} (k:cT B):
 cT (aB r B):=by
 intro m d;simp only[aB,an,aN,g3,el,eA] at d ⊢;rcases d with rfl |⟨i,g,rfl⟩
 . omega
 . have:=k i g
   cases i with
   | halt=>exact False.elim this
   | inc r nxt=>dsimp;split_ifs<;>omega
   | decjz r nz z=>dsimp;constructor<;>(split_ifs<;>omega)
lemma fX (r:ℕ) {g m:ak aq} (q:cT g) (o:cT m):
 cT (cs r g m):=by
 intro w k;simp only[cs,az,an,ao,bp,aN,g3,dn,el,eA] at k ⊢;rcases k with ((rfl|rfl) |⟨i,d,rfl⟩) |⟨i,d,rfl⟩
 . omega
 . omega
 . have:=q i d
   cases i with
   | halt=>exact False.elim this
   | inc r nxt=>dsimp;split_ifs<;>omega
   | decjz r nz z=>dsimp;constructor<;>(split_ifs<;>omega)
 . have:=o i d
   cases i with
   | halt=>exact False.elim this
   | inc r nxt=>dsimp[di];omega
   | decjz r nz z=>dsimp[di];omega
def a2 (B:ak aq) (d g:ℕ->ℕ):Prop:=∃T,aS B T ⟨0,d⟩=some ⟨B.length,g⟩
def fD (B:ak aq) (d:ℕ->ℕ):Prop:=∀T,∃s,aS B T ⟨0,d⟩=some s/\s.pc<B.length
lemma b1 (P:ak aq) (a b:ℕ) (s:fq):
 aS P (a+b) s=(aS P a s).bind (aS P b):=by
 induction a generalizing s with
 | zero=>simp[aS]
 | succ a ih=>
  simp only[Nat.succ_add,aS]
  cases bA P s with
  | none=>simp
  | some sm=>exact ih sm
lemma du {B:ak aq} {s:fq} (h:B.length<=s.pc):
 bA B s=none:=by
 simp[bA,List.getElem?_eq_none h]
lemma jl {A B:ak aq} {s g:fq} (k:s.pc<A.length) (d:bA A s=some g):
 bA (cP A B) s=some g:=by
 simp only[bA,cP,List.getElem?_append_left k] at d ⊢;exact d
lemma i2 {A B:ak aq} {s g:fq} (d:bA B s=some g):
 bA (cP A B) ⟨A.length+s.pc,s.regs⟩=some ⟨A.length+g.pc,g.regs⟩:=by
 simp only[bA,cP] at d ⊢;rw[List.getElem?_append_right (eQ _ _),bU,List.getElem?_map]
 cases h:B[s.pc]? with
 | none=>simp[h] at d
 | some ins=>
  simp[h] at d ⊢
  cases ins with
  | halt=>simp at d
  | inc r nxt=>simp[di] at d ⊢;rcases d with rfl;exact⟨rfl,rfl⟩
  | decjz r nz z=>
   simp[di] at d ⊢
   by_cases k:s.regs r=0
   . simp[k] at d ⊢;subst d;exact⟨rfl,rfl⟩
   . simp[k] at d ⊢;subst d;exact⟨rfl,rfl⟩
lemma fc {A B:ak aq} {T:ℕ} {d m:fq} (k:aS A T d=some m):
 aS (cP A B) T d=some m:=by
 induction T generalizing d with
 | zero=>simpa[aS] using k
 | succ t ih=>
  simp only[aS,bO] at k ⊢;rcases k with⟨y,g,w⟩
  have o:d.pc<A.length:=by
   by_contra q;rw[du (cj q)] at g;cases g
  exact⟨y,jl o g,ih w⟩
lemma hN {A B:ak aq} {T:ℕ} {g k:fq} (d:aS B T g=some k):
 aS (cP A B) T ⟨A.length+g.pc,g.regs⟩=some ⟨A.length+k.pc,k.regs⟩:=by
 induction T generalizing g with
 | zero=>simp[aS] at d ⊢;rcases d with rfl;exact⟨rfl,rfl⟩
 | succ t ih=>
  simp only[aS,bO] at d ⊢;rcases d with⟨m,q,o⟩
  exact⟨⟨A.length+m.pc,m.regs⟩,i2 q,ih o⟩
lemma ai {A B:ak aq} {d k g:ℕ->ℕ} (w:a2 A d k) (C:a2 B k g):a2 (cP A B) d g:=by
 rcases w with⟨y,o⟩;rcases C with⟨m,q⟩
 refine⟨y+m,?_⟩;rw[b1,fc o,aL];simpa[cP] using hN (A:=A) q
lemma cZ {A B:ak aq} {d:ℕ->ℕ} (h:fD A d):
 fD (cP A B) d:=by
 intro T;rcases h T with⟨s,g,k⟩
 exact⟨s,fc g,by simp[cP];omega⟩
lemma b9 {A B:ak aq} {k o:ℕ->ℕ} (C:a2 A k o) (E:fD B o):fD (cP A B) k:=by
 rcases C with⟨d,q⟩
 intro T
 by_cases F:T<d
 . have m:=q
   rw[show d=T+(d-T) by omega,b1,bO] at m;rcases m with⟨s,g,w⟩
   have y:s.pc<A.length:=by
    by_contra D
    rw[show d-T=1+(d-T-1) by omega,b1,aS,
     du (cj D)] at w
    simp at w
   exact⟨s,fc g,by simp[cP];omega⟩
 . rcases E (T-d) with⟨s,g,y⟩
   refine⟨⟨A.length+s.pc,s.regs⟩,?_,by simp[cP];omega⟩;rw[show T=d+(T-d) by omega,b1,fc q,aL];exact hN g
lemma cB (r:ℕ->ℕ):a2 [] r r:=⟨0,rfl⟩
lemma kw {B:ak aq} {g k:ℕ->ℕ} (o:a2 B g k) (m:fD B g):False:=by
 rcases o with⟨T,q⟩;rcases m T with⟨s,d,w⟩
 rw[q] at d;simp only[ac] at d;subst d;dsimp only at w;omega
lemma hO {B:ak aq} {roff:ℕ} {s:fq}:
 bA (B.map (ec roff)) s=(bA B ⟨s.pc,λj=>s.regs (j+roff)⟩).map (λm=>⟨m.pc,λj=>if j<roff then s.regs j else m.regs (j-roff)⟩):=by
 simp only[bA,List.getElem?_map]
 cases h:B[s.pc]? with
 | none=>simp
 | some ins=>
  cases ins with
  | halt=>simp[ec]
  | inc r nxt=>
   simp only[ec,iJ,ac,ah,b0];funext j
   by_cases d:j<roff
   . simp[d,show j≠r+roff by omega]
   . simp only[d,↓reduceIte]
     by_cases g:j-roff=r
     . simp[show j=r+roff by omega]
     . simp[g,show j≠r+roff by omega,eu (by omega:roff<=j)]
  | decjz r nz z=>
   simp[ec]
   by_cases k:s.regs (r+roff)=0
   . simp only[k,↓reduceIte,iJ,ac,ah,b0]
     funext j;by_cases d:j<roff
     . simp[d]
     . simp[d,eu (by omega:roff<=j)]
   . simp only[k,↓reduceIte,iJ,ac,ah,b0]
     funext j;by_cases d:j<roff
     . simp[d,show j≠r+roff by omega]
     . simp only[d,↓reduceIte]
       by_cases g:j-roff=r
       . simp[show j=r+roff by omega]
       . simp[g,show j≠r+roff by omega,eu (by omega:roff<=j)]
lemma i3 {B:ak aq} {roff:ℕ} {q w:ℕ->ℕ} (h:a2 B (λj=>q (j+roff)) w):
 a2 (B.map (ec roff)) q (λj=>if j<roff then q j else w (j-roff)):=by
 rcases h with⟨T,E⟩
 refine⟨T,?_⟩
 have F:∀(t:ℕ) (d g:fq),aS B t ⟨d.pc,λj=>d.regs (j+roff)⟩=some g->aS (B.map (ec roff)) t d=some ⟨g.pc,λj=>if j<roff then d.regs j else g.regs (j-roff)⟩:=by
  intro t
  induction t with
  | zero=>
   intro d g m;simp[aS] at m ⊢;rcases m with rfl
   cases d;simp only[ah,b0];funext j
   by_cases o:j<roff
   . simp[o]
   . simp only[o,↓reduceIte,eu (by omega:roff<=j)]
  | succ t ih=>
   intro d g m;simp only[aS,bO] at m ⊢;rcases m with⟨k,C,D⟩
   refine⟨⟨k.pc,λj=>if j<roff then d.regs j else k.regs (j-roff)⟩,by rw[hO,C];rfl,?_⟩
   have y:(λj=>if j+roff<roff then d.regs (j+roff) else k.regs (j+roff-roff))=k.regs:=by
    funext j;simp[show¬j+roff<roff by omega]
   have:=ih ⟨k.pc,λj=>if j<roff then d.regs j else k.regs (j-roff)⟩ g (by simpa[y] using D);convert this using 2;simp only[ah,b0];funext j;by_cases o:j<roff<;>simp[o]
 simpa using F T ⟨0,q⟩ ⟨B.length,w⟩ E
lemma jm {B:ak aq} {roff:ℕ} {m:ℕ->ℕ} (h:fD B (λj=>m (j+roff))):
 fD (B.map (ec roff)) m:=by
 have q:∀(t:ℕ) (d:fq),(∃s,aS B t ⟨d.pc,λj=>d.regs (j+roff)⟩=some s/\s.pc<B.length)->∃s',aS (B.map (ec roff)) t d=some s'/\s'.pc<(B.map (ec roff)).length:=by
  intro t
  induction t with
  | zero=>
   intro d ⟨s,g,o⟩;simp[aS] at g;rcases g with rfl
   exact⟨d,rfl,by simpa using o⟩
  | succ t ih=>
   intro d ⟨s,g,o⟩;simp only[aS,bO] at g;rcases g with⟨k,C,w⟩
   have y:(λj=>if j+roff<roff then d.regs (j+roff) else k.regs (j+roff-roff))=k.regs:=by
    funext j;simp[show¬j+roff<roff by omega]
   rcases ih ⟨k.pc,λj=>if j<roff then d.regs j else k.regs (j-roff)⟩
    ⟨s,by simpa[y] using w,o⟩ with⟨s',hs',hlt'⟩
   exact⟨s',by simp[aS,hO,C,hs'],hlt'⟩
 intro T;exact q T ⟨0,m⟩ (h T)
lemma kk {P B:ak aq} {k q T:ℕ} {g o:fq} (L:∀i (V:i<B.length),P[k+i]?=(aN k B.length q B)[i]?) (w:aS B T g=some o) (D:∀t < T,∃s,aS B t g=some s/\s.pc<B.length) (J:g.pc≠B.length):
 aS P T ⟨k+g.pc,g.regs⟩=some ⟨if o.pc=B.length then q else k+o.pc,o.regs⟩:=by
 induction T generalizing g with
 | zero=>
  simp[aS] at w ⊢;rcases w with rfl
  rw[af J];exact⟨rfl,rfl⟩
 | succ t ih=>
  simp only[aS,bO] at w ⊢;rcases w with⟨m,d,C⟩
  have M:g.pc<B.length:=by
   rcases D 0 (kP _) with⟨s,F,h⟩;simp[aS] at F;rcases F with rfl;exact h
  have I:bA P ⟨k+g.pc,g.regs⟩=some ⟨if m.pc=B.length then q else k+m.pc,m.regs⟩:=by
   simp only[bA,L g.pc M,aN,List.getElem?_map] at d ⊢
   cases h:B[g.pc]? with
   | none=>simp[h] at d
   | some ins=>
    simp[h] at d ⊢
    cases ins with
    | halt=>simp at d
    | inc r nxt=>simp at d ⊢;rcases d with rfl;exact⟨rfl,rfl⟩
    | decjz r nz z=>
     simp at d ⊢
     by_cases E:g.regs r=0
     . simp[E] at d ⊢;subst d;exact⟨rfl,rfl⟩
     . simp[E] at d ⊢;subst d;exact⟨rfl,rfl⟩
  by_cases y:m.pc=B.length
  . cases t with
    | zero=>
     simp[aS] at C;subst C;exact⟨⟨q,m.regs⟩,by simpa[y] using I,by simp[aS,y]⟩
    | succ t'=>
     rcases D 1 (by omega) with⟨s1',hs1',U⟩
     simp[aS,d] at hs1';rcases hs1' with rfl;omega
  . refine⟨⟨k+m.pc,m.regs⟩,by simpa[y] using I,?_⟩
    apply ih C ?_ y;intro u R;rcases D (u+1) (by omega) with⟨N,H,Q⟩
    simp[aS,d] at H;exact⟨N,H,Q⟩
lemma c2 {P B:ak aq} {o q T:ℕ} {C y:ℕ->ℕ} (L:0<B.length) (I:∀i (R:i<B.length),P[o+i]?=(aN o B.length q B)[i]?) (M:aS B T ⟨0,C⟩=some ⟨B.length,y⟩):
 aS P T ⟨o,C⟩=some ⟨q,y⟩:=by
 have J:∀(t:ℕ) (d:fq),aS B t d=some ⟨B.length,y⟩->d.pc<B.length->aS P t ⟨o+d.pc,d.regs⟩=some ⟨q,y⟩:=by
  intro t
  induction t with
  | zero=>intro d w D;simp[aS] at w;exact absurd (congrArg RState.pc w) (ne_of_lt D)
  | succ t ih=>
   intro d w D;simp only[aS,bO] at w ⊢;rcases w with⟨k,g,m⟩
   have H:bA P ⟨o+d.pc,d.regs⟩=some ⟨if k.pc=B.length then q else o+k.pc,k.regs⟩:=by
    simp only[bA,I d.pc D,aN,List.getElem?_map] at g ⊢
    cases h:B[d.pc]? with
    | none=>simp[h] at g
    | some ins=>
     simp[h] at g ⊢
     cases ins with
     | halt=>simp at g
     | inc r nxt=>simp at g ⊢;rcases g with rfl;exact⟨rfl,rfl⟩
     | decjz r nz z=>
      simp at g ⊢
      by_cases F:d.regs r=0
      . simp[F] at g ⊢;subst g;exact⟨rfl,rfl⟩
      . simp[F] at g ⊢;subst g;exact⟨rfl,rfl⟩
   by_cases E:k.pc=B.length
   . cases t with
     | zero=>
      simp[aS] at m;exact⟨⟨q,k.regs⟩,by simpa[E] using H,by simp[aS,congrArg RState.regs m]⟩
     | succ t'=>
      rw[aS,du (by omega:B.length<=k.pc)] at m;simp at m
   . have Q:k.pc<B.length:=by
      cases t with
      | zero=>simp[aS] at m;exact absurd (congrArg RState.pc m) E
      | succ t'=>
       by_contra N;rw[aS,du (cj N)] at m;simp at m
     exact⟨⟨o+k.pc,k.regs⟩,by simpa[E] using H,ih k m Q⟩
 simpa using J T ⟨0,C⟩ M L
lemma fd {P B:ak aq} {k F T:ℕ} {C:ℕ->ℕ} (N:∀i (R:i<B.length),P[k+i]?=(aN k B.length F B)[i]?) (L:∃s,aS B T ⟨0,C⟩=some s/\s.pc<B.length):
 ∃s',aS P T ⟨k,C⟩=some s'/\k<=s'.pc/\s'.pc<k+B.length:=by
 have J:∀(t:ℕ) (d:fq),(∃s,aS B t d=some s/\s.pc<B.length)->∃s',aS P t ⟨k+d.pc,d.regs⟩=some s'/\k<=s'.pc/\s'.pc<k+B.length:=by
  intro t
  induction t with
  | zero=>
   intro d ⟨s,m,w⟩;simp[aS] at m;rcases m with rfl
   exact⟨⟨k+d.pc,d.regs⟩,rfl,eQ _ _,Nat.add_lt_add_left w k⟩
  | succ t ih=>
   intro d ⟨s,m,w⟩;simp only[aS,bO] at m;rcases m with⟨q,g,o⟩
   have I:d.pc<B.length:=by
    by_contra y;rw[du (cj y)] at g;cases g
   have D:q.pc<B.length:=by
    by_contra y
    cases t with
    | zero=>simp[aS] at o;rcases o with rfl;exact y w
    | succ t'=>rw[aS,du (cj y)] at o;simp at o
   have M:bA P ⟨k+d.pc,d.regs⟩=some ⟨k+q.pc,q.regs⟩:=by
    simp only[bA,N d.pc I,aN,List.getElem?_map] at g ⊢
    cases h:B[d.pc]? with
    | none=>simp[h] at g
    | some ins=>
     simp[h] at g ⊢
     cases ins with
     | halt=>simp at g
     | inc r nxt=>simp at g ⊢;rcases g with rfl;simp[show nxt≠B.length by exact ne_of_lt D]
     | decjz r nz z=>
      simp at g ⊢
      by_cases E:d.regs r=0
      . simp[E] at g ⊢;subst g;simp[ne_of_lt D]
      . simp[E] at g ⊢;subst g;simp[ne_of_lt D]
   rcases ih q ⟨s,o,w⟩ with⟨s',hs',H,Q⟩
   exact⟨s',by simp[aS,M,hs'],H,Q⟩
 simpa using J T ⟨0,C⟩ L
def R (r:ℕ->ℕ) (d v:ℕ):ℕ->ℕ:=λj=>if j=d then v else r j
lemma ej (r:ℕ) (regs:ℕ->ℕ):
 a2 [.inc r 1] regs (R regs r (regs r+1)):=
 ⟨1,rfl⟩
lemma a5 (r:ℕ) (regs:ℕ->ℕ):
 a2 [.decjz r 0 1] regs (R regs r 0):=by
 suffices h:∀n (d:ℕ->ℕ),d r=n->∃T,aS [.decjz r 0 1] T ⟨0,d⟩=some ⟨1,R d r 0⟩ by
  exact h (regs r) regs rfl
 intro n
 induction n with
 | zero=>
  intro d k;refine⟨1,?_⟩;simp[aS,bA,k];funext j;by_cases g:j=r<;>simp[R,g,k]
 | succ n ih=>
  intro d q
  have o:bA [.decjz r 0 1] ⟨0,d⟩=some ⟨0,R d r n⟩:=by
   simp only[bA,List.getElem?_cons_zero,q,fH,↓reduceIte,cQ,ac,ah,b0];rfl
  rcases ih (R d r n) (by simp[R]) with⟨T,m⟩
  refine⟨T+1,?_⟩;simp only[aS,o,aL];convert m using 2;simp only[ah,b0];funext j;by_cases g:j=r<;>simp[R,g]
lemma g8 (src dst:ℕ) (m:src≠dst) (regs:ℕ->ℕ):
 a2 [.decjz src 1 2,.inc dst 0] regs (R (R regs src 0) dst (regs dst+regs src)):=by
 suffices h:∀n (d:ℕ->ℕ),d src=n->∃T,aS [.decjz src 1 2,.inc dst 0] T ⟨0,d⟩=some ⟨2,R (R d src 0) dst (d dst+n)⟩ by
  exact h (regs src) regs rfl
 intro n
 induction n with
 | zero=>
  intro d o;refine⟨1,?_⟩;simp[aS,bA,o];funext j;by_cases g:j=dst
  . subst g;simp[R,m.symm]
  . by_cases k:j=src
    . subst k;simp[R,o,g]
    . simp[R,g,k]
 | succ n ih=>
  intro d w
  have D:bA [.decjz src 1 2,.inc dst 0] ⟨0,d⟩=some ⟨1,R d src n⟩:=by
   simp only[bA,List.getElem?_cons_zero,w,fH,↓reduceIte,cQ,ac,ah,b0];rfl
  have y:bA [.decjz src 1 2,.inc dst 0] ⟨1,R d src n⟩=some ⟨0,R (R d src n) dst (d dst+1)⟩:=by
   simp only[bA,List.getElem?_cons_succ,List.getElem?_cons_zero,R,m.symm,↓reduceIte,ac,ah,b0];rfl
  rcases ih (R (R d src n) dst (d dst+1)) (by simp[R,m]) with⟨T,C⟩
  refine⟨T+2,?_⟩;rw[show T+2=2+T by omega,b1];have q:aS [.decjz src 1 2,.inc dst 0] 2 ⟨0,d⟩=some ⟨0,R (R d src n) dst (d dst+1)⟩:=by simp[aS,D,y]
  rw[q,aL,C];simp only[ac,ah,b0];funext j;by_cases g:j=dst
  . subst g;simp[R,m.symm];omega
  . by_cases k:j=src
    . subst k;simp[R,g]
    . simp[R,g,k]
def aa (r:ℕ):ak aq:=[.decjz r 0 1]
def dU (src dst:ℕ):ak aq:=[.decjz src 1 2,.inc dst 0]
def bc (r:ℕ):ak aq:=[.inc r 1]
def cE (src dst:ℕ):ak aq:=cP (aa dst) (dU src dst)
def aW (src dst tmp:ℕ):ak aq:=au [aa dst,[.decjz src 1 3,.inc dst 2,.inc tmp 0],dU tmp src]
def bx (src dst tmp:ℕ):ak aq:=cP [.decjz src 1 3,.inc dst 2,.inc tmp 0] (dU tmp src)
def h8 (a b dst t1 t2:ℕ):ak aq:=au [aa dst,dU a t1,aB t1 (cP (bc a) (bx b dst t2))]
def e2 (a dst t0 t1 t2:ℕ):ak aq:=au [aW a t0 t1,h8 t0 a dst t1 t2,aa t0]
def ga (a b d t1 t2 t3:ℕ):ak aq:=
 let g:ak aq:=
  [.decjz t2 1 4,.decjz t1 0 2,.inc d 3,.decjz t2 3 5,.decjz t1 4 5]
 au [aa d,aW a t1 t3,aW b t2 t3,g]
def fE (a b dst t1 t2:ℕ):ak aq:=au [aW a dst t2,aW b t1 t2,aB t1 [.decjz dst 1 1]]
def bS (a b dst t0 t1 t2 t3 t4 t5:ℕ):ak aq:=
 let d:=au [e2 b dst t1 t2 t3,bx a dst t1];let g:=au [e2 a dst t1 t2 t3,bx a dst t1,bx b dst t1]
 au [ga a b t0 t1 t2 t3,cs t0 (cP g (aa t0)) (cP (aa t0) d)]
def ic (a dst t0 t1 t2 t3 t4 t5 g d:ℕ):ak aq:=
 let k:=au [
  aW t0 t1 t4,bc t1,
  e2 t1 t2 t4 t5 g,
  ga a t2 t3 t4 t5 g,
  aa t2,aa t1,
  cs t3 (cP (bc t0) (bc d)) (aa t3)]
 au [aa t0,aa d,bc d,aB d k,cE t0 dst]
def cN (a d g t0 t1 t2 t3 t4 t5 k m o:ℕ):ak aq:=
 let q:=au [aa t3,cE t2 d,cE t0 g];let w:=au [fE t2 t0 d t4 t5,aa t2,cE t0 g]
 au [ic a t0 t1 t2 t3 t4 t5 k m o,e2 t0 t1 t2 t3 t4,fE a t1 t2 t3 t4,aa t1,ga t2 t0 t3 t4 t5 k,cs t3 (cP (fE t2 t0 g t4 t5) (cP (aa t2) (cE t0 d))) (cP (aa t3) (cP (cE t2 d) (cE t0 g)))]
def cL (d:ak aq) (src dst roff:ℕ):ak aq:=au [aW src roff (roff+1),d.map (ec roff),cE (roff+1) dst,aa roff]
def bH:Nat.Partrec.Code->ak aq
 | .zero=>aa 1
 | .succ=>cP (aW 0 1 2) (bc 1)
 | .left=>
  au [cN 0 1 2 3 4 5 6 7 8 9 10 11,aa 2]
 | .right=>
  au [cN 0 2 1 3 4 5 6 7 8 9 10 11,aa 2]
 | .pair cf cg=>
  let d:=bH cf;let g:=bH cg
  au [cL d 0 2 4,cL g 0 3 4,bS 2 3 1 4 5 6 7 8 9,aa 2,aa 3]
 | .comp cf cg=>
  let d:=bH cf;let g:=bH cg
  au [cL g 0 2 3,cL d 2 1 3,aa 2]
 | .prec cf cg=>
  let d:=bH cf;let g:=bH cg
  let m:=au [
   bS 4 5 6 8 9 10 11 12 13,
   bS 2 6 7 8 9 10 11 12 13,
   cL g 7 5 8,
   aa 7,aa 6,bc 4]
  au [cN 0 2 3 4 5 6 7 8 9 10 11 12,cL d 2 5 8,aB 3 m,cE 5 1,aa 4,aa 2]
 | .rfind' cf=>
  let d:=bH cf
  let k:=au [
   aW 4 5 9,bx 3 5 9,
   bS 2 5 6 9 10 11 12 13 14,
   cL d 6 7 9,
   aa 6,aa 5,
   cs 7 (au [aW 4 1 9,bx 3 1 9]) (au [aa 7,bc 4,bc 8])]
  au [cN 0 2 3 4 5 6 7 8 9 10 11 12,bc 8,aB 8 k,aa 4,aa 3,aa 2]
def cU (c:Nat.Partrec.Code):ak aq:=bH c++[.halt]
def f2 (P:ak aq):ℕ:=P.foldl (λd g=>match g with
  | .halt=>d
  | .inc r _=>max d (r+1)
  | .decjz r _ _=>max d (r+1)) 1
end bL
namespace bL
open RState.mk renaming injEq->ah
lemma jn {P B:ak aq} {d k T:ℕ} {g:ℕ->ℕ} (m:∀i (q:i<B.length),P[d+i]?=(aN d B.length k B)[i]?) (o:fD B g):
 ∃s',aS P T ⟨d,g⟩=some s'/\d<=s'.pc/\s'.pc<d+B.length:=
 fd m (o T)
lemma gq {r:ℕ} {B:ak aq} (M:0<B.length) (k:ℕ->(ℕ->ℕ)->Prop) (C:∀d regs,regs r=d+1->k (d+1) regs->∃regs',regs' r=d/\a2 B (R regs r d) regs'/\k d regs') (m:ℕ->ℕ) (L:k (m r) m):
 ∃g,a2 (aB r B) m g/\g r=0/\k 0 g:=by
 have J:∀i (N:i<B.length),(aB r B)[1+i]?=(aN 1 B.length 0 B)[i]?:=by
  intro i N;simp[aB,show 1+i=i+1 by omega]
 have y:∀d regs,regs r=d->k d regs->∃g,a2 (aB r B) regs g/\g r=0/\k 0 g:=by
  intro d;induction d with
  | zero=>
   intro regs o q;refine⟨regs,⟨1,?_⟩,o,q⟩;simp[aS,bA,aB,o,aN,add_comm]
  | succ d ih=>
   intro regs o q;rcases C d regs o q with⟨regs',hr',⟨w,E⟩,hinv'⟩
   rcases ih regs' hr' hinv' with⟨g,⟨D,F⟩,I,H⟩
   refine⟨g,⟨1+w+D,?_⟩,I,H⟩;rw[b1,b1]
   have Q:aS (aB r B) 1 ⟨0,regs⟩=some ⟨1,R regs r d⟩:=by
    simp only[aS,bA,aB,List.getElem?_cons_zero,o,fH,↓reduceIte,cQ,aL,ac,ah,b0];rfl
   have U:aS (aB r B) w ⟨1,R regs r d⟩=some ⟨0,regs'⟩:=c2 M J E;rw[Q,aL,U,aL,F]
 exact y (m r) m rfl L
lemma fF {r:ℕ} {B:ak aq} (N:ℕ->(ℕ->ℕ)->Prop) (m:ℕ->ℕ) (M:∀D,(∃regs,regs r=D+1/\a2 (aB r B) m regs)->True) (k:ℕ) (regs:ℕ->ℕ) (d:ℕ) (g:aS (aB r B) d ⟨0,m⟩=some ⟨0,regs⟩) (y:regs r=k+1) (q:fD B (R regs r k)):
 fD (aB r B) m:=by
 have I:∀i (w:i<B.length),(aB r B)[1+i]?=(aN 1 B.length 0 B)[i]?:=by
  intro i w;simp[aB,show 1+i=i+1 by omega]
 intro T
 by_cases J:T<d
 . rw[show d=T+(d-T) by omega,b1,bO] at g
   rcases g with⟨s,C,o⟩
   refine⟨s,C,?_⟩;by_contra F
   rw[show d-T=1+(d-T-1) by omega,b1,aS,
    du (cj F)] at o;simp at o
 . by_cases E:T=d
   . subst E;exact⟨⟨0,regs⟩,g,by simp[aB]⟩
   . rcases fd I (q (T-d-1)) with⟨s',hs',_,L⟩
     refine⟨s',?_,by simp[aB,aN];omega⟩;rw[show T=d+(1+(T-d-1)) by omega,b1,g,aL,b1]
     have H:aS (aB r B) 1 ⟨0,regs⟩=some ⟨1,R regs r k⟩:=by
      simp only[aS,bA,aB,List.getElem?_cons_zero,y,fH,↓reduceIte,cQ,aL,ac,ah,b0];rfl
     rw[H,aL,hs']
lemma hs {r:ℕ} {B:ak aq} (N:0<B.length) (k:(ℕ->ℕ)->Prop) (F:∀regs,k regs->∃g regs',regs r=g+1/\a2 B (R regs r g) regs'/\k regs') (m:ℕ->ℕ) (U:k m):
 fD (aB r B) m:=by
 have q:∀i (Q:i<B.length),(aB r B)[1+i]?=(aN 1 B.length 0 B)[i]?:=by
  intro i Q;simp[aB,show 1+i=i+1 by omega]
 have L:∀T regs,k regs->∃s,aS (aB r B) T ⟨0,regs⟩=some s/\s.pc<(aB r B).length:=by
  intro T;induction T using Nat.strong_induction_on with
  | h T ih=>
   intro regs M
   cases T with
   | zero=>exact⟨⟨0,regs⟩,rfl,by simp[aB]⟩
   | succ T=>
    rcases F regs M with⟨g,regs',J,⟨d,E⟩,hinv'⟩
    have C:aS (aB r B) 1 ⟨0,regs⟩=some ⟨1,R regs r g⟩:=by
     simp only[aS,bA,aB,List.getElem?_cons_zero,J,fH,↓reduceIte,cQ,aL,ac,ah,b0];rfl
    by_cases V:T<d
    . have w:=E
      rw[show d=T+(d-T) by omega,b1,bO] at w;rcases w with⟨y,o,D⟩
      have H:y.pc<B.length:=by
       by_contra I
       rw[show d-T=1+(d-T-1) by omega,b1,aS,
        du (cj I)] at D;simp at D
      rcases fd q ⟨y,o,H⟩ with⟨s',hs',_,Y⟩
      refine⟨s',?_,by simp[aB,aN];omega⟩;rw[show T+1=1+T by omega,b1,C,aL,hs']
    . have o:aS (aB r B) d ⟨1,R regs r g⟩=some ⟨0,regs'⟩:=
       c2 N q E
      rcases ih (T-d) (by omega) regs' hinv' with⟨s',hs',hlt'⟩
      refine⟨s',?_,hlt'⟩
      rw[show T+1=1+(d+(T-d)) by omega,b1,C,aL,
       b1,o,aL,hs']
 intro T;exact L T m U
lemma gb {r:ℕ} {d k:ak aq} (L:0<d.length) {regs y:ℕ->ℕ} (h:(regs r=0/\a2 d regs y)\/(regs r≠0/\a2 k regs y)):
 a2 (cs r d k) regs y:=by
 have H:∀i (F:i<d.length),(cs r d k)[2+i]?=(aN 2 d.length (2+d.length+k.length) d)[i]?:=by
  intro i F;simp only[cs,cJ];rw[List.getElem?_append_right (by simp),List.getElem?_append_left (by simp[aN,F])];simp
 have M:∀{T:ℕ} {m o:fq},aS k T m=some o->aS (cs r d k) T ⟨2+d.length+m.pc,m.regs⟩=some ⟨2+d.length+o.pc,o.regs⟩:=by
  intro T;induction T with
  | zero=>intro m o q;simp[aS] at q ⊢;rcases q with rfl;exact⟨rfl,rfl⟩
  | succ T ih=>
   intro m o q;simp only[aS,bO] at q ⊢;rcases q with⟨E,g,Y⟩
   refine⟨⟨2+d.length+E.pc,E.regs⟩,?_,ih Y⟩;simp only[bA,cs,cJ] at g ⊢;rw[List.getElem?_append_right (by simp;omega)];simp only[el,he,dn,aN,eA,bU,List.getElem?_map];rw[show (2+d.length+m.pc)-2=d.length+m.pc by omega];rw[List.getElem?_append_right (by simp[aN]),eA,bU]
   cases C:k[m.pc]? with
   | none=>simp[C] at g
   | some ins=>
    simp[C] at g ⊢;cases ins with
    | halt=>simp at g
    | inc r' nxt=>simp[di] at g ⊢;rcases g with rfl;exact⟨rfl,rfl⟩
    | decjz r' nz z=>
     simp[di] at g ⊢
     by_cases D:m.regs r'=0
     . simp[D] at g ⊢;subst g;exact⟨rfl,rfl⟩
     . simp[D] at g ⊢;subst g;exact⟨rfl,rfl⟩
 rcases h with⟨J,⟨V,aa⟩⟩|⟨R,⟨Q,N⟩⟩
 . refine⟨1+V,?_⟩;rw[b1]
   have Z:aS (cs r d k) 1 ⟨0,regs⟩=some ⟨2,regs⟩:=by simp[aS,bA,cs,J]
   rw[Z,aL];have w:=c2 (P:=cs r d k) L H aa;exact w.trans (by simp[cs,aN];omega)
 . refine⟨2+Q,?_⟩;rw[b1]
   have I:aS (cs r d k) 2 ⟨0,regs⟩=some ⟨2+d.length,regs⟩:=by
    simp[aS,bA,cs,R];funext j;by_cases U:j=r<;>simp[U];omega
   rw[I,aL];have w:=M N;exact w.trans (by simp[cs,aN];omega)
lemma kb {B:ak aq} {d:ak (ak aq)} {g k m:ℕ->ℕ} (q:a2 B g k) (o:a2 (au d) k m):a2 (au (B :: d)) g m:=ai q o
lemma fM {src dst:ℕ} (d:src≠dst) (regs:ℕ->ℕ):
 a2 (cE src dst) regs (R (R regs src 0) dst (regs src)):=by
 have o:=a5 dst regs;have m:=g8 src dst d (R regs dst 0);refine(ai o m).imp λT q=>q.trans ?_;simp only[ac,ah];refine⟨by simp[cE,aa,dU,cP],?_⟩;funext j
 by_cases k:j=dst
 . subst k;simp[R,d]
 . by_cases g:j=src
   . subst g;simp[R,d]
   . simp[R,k,g]
lemma i4 {src dst tmp:ℕ} (g:src≠dst) (k:src≠tmp) (q:dst≠tmp) (regs:ℕ->ℕ):
 a2 [.decjz src 1 3,.inc dst 2,.inc tmp 0] regs (R (R (R regs src 0) dst (regs dst+regs src)) tmp (regs tmp+regs src)):=by
 suffices h:∀n (d:ℕ->ℕ),d src=n->∃T,aS [.decjz src 1 3,.inc dst 2,.inc tmp 0] T ⟨0,d⟩=some ⟨3,R (R (R d src 0) dst (d dst+n)) tmp (d tmp+n)⟩ by
  exact h (regs src) regs rfl
 intro n;induction n with
 | zero=>
  intro d D;refine⟨1,?_⟩;simp[aS,bA,D];funext j
  by_cases o:j=tmp<;>by_cases m:j=dst<;>by_cases w:j=src<;>simp_all [R]
 | succ n ih=>
  intro d y
  have C:aS [.decjz src 1 3,.inc dst 2,.inc tmp 0] 3 ⟨0,d⟩=some ⟨0,R (R (R d src n) dst (d dst+1)) tmp (d tmp+1)⟩:=by
   simp[aS,bA,y,R,g.symm,k.symm,q.symm];rfl
  rcases ih (R (R (R d src n) dst (d dst+1)) tmp (d tmp+1)) (by simp[R,g,k]) with⟨T,hT⟩
  refine⟨3+T,?_⟩;rw[b1,C,aL,hT];simp only[ac,ah,b0];funext j
  by_cases o:j=tmp
  . subst o;simp[R,k.symm,q.symm];omega
  . by_cases m:j=dst
    . subst m;simp[R,g.symm,q];omega
    . by_cases w:j=src
      . subst w;simp[R,g,k]
      . simp[R,o,m,w]
lemma d0 {src dst tmp:ℕ} (k:src≠dst) (d:src≠tmp) (g:dst≠tmp) (regs:ℕ->ℕ) (q:regs tmp=0):
 a2 (bx src dst tmp) regs (R regs dst (regs dst+regs src)):=by
 have y:=i4 k d g regs;have C:=g8 tmp src d.symm (R (R (R regs src 0) dst (regs dst+regs src)) tmp (regs tmp+regs src));refine(ai y C).imp λT D=>D.trans ?_;simp only[ac,ah];refine⟨by simp[aW,aa,bx,dU,au,cP],?_⟩;funext j
 by_cases w:j=src
 . subst w;simp[R,k,d,q]
 . by_cases m:j=dst
   . subst m;simp[R,k.symm,g]
   . by_cases o:j=tmp
     . subst o;simp[R,d.symm,g.symm,q]
     . simp[R,w,m,o]
lemma dD {src dst tmp:ℕ} (k:src≠dst) (m:src≠tmp) (g:dst≠tmp) (regs:ℕ->ℕ) (y:regs tmp=0):
 a2 (aW src dst tmp) regs (R regs dst (regs src)):=by
 have o:=a5 dst regs;have q:=d0 k m g (R regs dst 0) (by simp[R,g.symm,y]);refine(ai o q).imp λT w=>w.trans ?_;simp only[ac,ah];refine⟨by simp[aW,aa,bx,dU,au,cP],?_⟩;funext j
 by_cases d:j=dst
 . subst d;simp[R,k]
 . simp[R,d]
end bL
namespace bL
open RState.mk renaming injEq->ah
lemma k2 {r:ℕ->ℕ} {a b d g:ℕ} (h:a≠b):
 R (R r a d) b g=R (R r b g) a d:=by
 funext j;by_cases k:j=a<;>by_cases m:j=b<;>simp_all [R]
lemma k3 {r:ℕ->ℕ} {a g d:ℕ}:
 R (R r a g) a d=R r a d:=by
 funext j;by_cases k:j=a<;>simp_all [R]
lemma kS {r:ℕ->ℕ} {a:ℕ}:R r a (r a)=r:=by
 funext j;by_cases d:j=a<;>simp_all [R]
lemma kc {a b dst t1 t2:ℕ} (L:a≠b) (E:a≠dst) (C:a≠t1) (M:a≠t2) (F:b≠dst) (N:b≠t1) (Y:b≠t2) (D:dst≠t1) (H:dst≠t2) (I:t1≠t2) (regs:ℕ->ℕ) (V:regs t1=0) (ae:regs t2=0):
 a2 (h8 a b dst t1 t2) regs (R regs dst (regs a*regs b)):=by
 have ao:=a5 dst regs;have aC:=g8 a t1 C (R regs dst 0);have ap:0<(cP (bc a) (bx b dst t2)).length:=by simp[cP,bc]
 let ad:ℕ->(ℕ->ℕ)->Prop:=λy w=>
  w t1=y/\w t2=0/\w b=regs b/\w a+y=regs a/\w dst=(regs a-y)*regs b/\
  ∀j,j≠a->j≠dst->j≠t1->w j=regs j
 have aj:=gq ap ad (λy w aF ar=>by
  rcases ar with⟨_,U,Q,aE,al,ag⟩
  let o:=R w t1 y;have Z:=ej a o;let m:=R o a (o a+1);have az:=d0 F Y H m (by simp[m,o,R,I.symm,M.symm,U]);let q:=R m dst (m dst+m b);refine⟨q,by simp[q,m,o,R,D.symm,C.symm],ai Z az,?_⟩
  refine⟨by simp[q,m,o,R,D.symm,C.symm],
   by simp[q,m,o,R,H.symm,M.symm,I.symm,U],
   by simp[q,m,o,R,F,L.symm,N,Q],
   by simp[q,m,o,R,E,C];omega,
   by simp[q,m,o,R,F,L.symm,N,D,E.symm,Q,al]
      rw[show regs a-y=(regs a-(y+1))+1 by omega,Nat.add_mul,eF],
   λj k d g=>by simp[q,m,o,R,k,d,g,ag j k d g]⟩)
  (R (R (R regs dst 0) a 0) t1 (regs a))
  ⟨by simp[R],by simp[R,I.symm,M.symm,H.symm,ae],
   by simp[R,N,L.symm,F],by simp[R,C],
   by simp[R,D,E.symm],
   λj k d g=>by simp[R,k,d,g]⟩
 rcases aj with⟨aG,am,_,ax⟩
 have aA:=ai ao aC
 have an:a2 (cP (aa dst) (dU a t1)) regs (R (R (R regs dst 0) a 0) t1 (regs a)):=by
  refine aA.imp λT J=>J.trans ?_;simp only[ac,ah];refine⟨by simp[aa,dU,cP],?_⟩;funext j
  by_cases g:j=t1
  . subst g;simp[R,E,C.symm,V,D.symm]
  . by_cases k:j=a
    . subst k;simp[R,E,g]
    . by_cases d:j=dst
      . subst d;simp[R,k,g]
      . simp[R,g,k,d]
 refine(ai an am).imp λT J=>?_;rw[show h8 a b dst t1 t2=au [aa dst,dU a t1,aB t1 (cP (bc a) (bx b dst t2))] from rfl];simp only[au] at*;refine J.trans ?_;simp only[ac,ah];refine⟨by simp[au,cP,aa,dU,aB,aN],?_⟩;funext j;rcases ax with⟨av,_,_,aH,ab,aD⟩
 by_cases d:j=dst
 . subst d;simp[R,ab]
 . by_cases k:j=a
   . subst k;simp[R,d];omega
   . by_cases g:j=t1
     . subst g;simp[R,d,k,av,V]
     . simp[R,d,aD j k d g]
lemma hH {a dst t0 t1 t2:ℕ} (H:a≠dst) (k:a≠t0) (q:a≠t1) (V:a≠t2) (m:dst≠t0) (J:dst≠t1) (I:dst≠t2) (o:t0≠t1) (D:t0≠t2) (E:t1≠t2) (regs:ℕ->ℕ) (L:regs t0=0) (C:regs t1=0) (M:regs t2=0):
 a2 (e2 a dst t0 t1 t2) regs (R regs dst (regs a*regs a)):=by
 have N:=dD k q o regs C;let d:=R regs t0 (regs a);have F:=kc k.symm m.symm o D H q V J I E d (by simp[d,R,o.symm,C]) (by simp[d,R,D.symm,M]);let g:=R d dst (d t0*d a);have Q:=a5 t0 g;refine(ai N (ai F (ai Q (cB _)))).imp λT U=>?_;rw[show e2 a dst t0 t1 t2=au [aW a t0 t1,h8 t0 a dst t1 t2,aa t0] from rfl];simp only[au] at*;refine U.trans ?_;simp only[ac,ah];refine⟨by simp[cP,aa],?_⟩;funext j
 by_cases w:j=t0
 . subst w;simp[R,g,d,m.symm,L]
 . by_cases y:j=dst
   . subst y;simp[R,g,d,m,k.symm]
   . simp[R,g,d,w,y]
lemma iy {a b k t1 t2 t3:ℕ} (aO:a≠b) (aA:a≠k) (aB:a≠t1) (aN:a≠t2) (aI:a≠t3) (aF:b≠k) (aC:b≠t1) (aJ:b≠t2) (ao:b≠t3) (am:k≠t1) (ab:k≠t2) (aj:k≠t3) (Q:t1≠t2) (ag:t1≠t3) (ax:t2≠t3) (regs:ℕ->ℕ) (aD:regs t1=0) (aE:regs t2=0) (al:regs t3=0):
 a2 (ga a b k t1 t2 t3) regs (R regs k (if regs a<regs b then 1 else 0)):=by
 let g:ak aq:=
  [.decjz t2 1 4,.decjz t1 0 2,.inc k 3,.decjz t2 3 5,.decjz t1 4 5]
 have V:∀r pc,r=t2/\pc=3\/r=t1/\pc=4->∀d,∃T,aS g T ⟨pc,d⟩=some ⟨5,R d r 0⟩:=by
  intro r pc ae d
  suffices h:∀n (q:ℕ->ℕ),q r=n->∃T,aS g T ⟨pc,q⟩=some ⟨5,R q r 0⟩ from
   h (d r) d rfl
  intro n;induction n with
  | zero=>
   intro q U;refine⟨1,?_⟩;rcases ae with⟨o,C⟩|⟨o,C⟩
   . rw[o] at U;rw[o,C];simp[aS,bA,g,U];funext j;by_cases M:j=t2<;>simp_all [R]
   . rw[o] at U;rw[o,C];simp[aS,bA,g,U];funext j;by_cases M:j=t1<;>simp_all [R]
  | succ n ih=>
   intro q w;rcases ae with⟨o,C⟩|⟨o,C⟩
   . rw[o] at w;rw[o,C]
     have Y:bA g ⟨3,q⟩=some ⟨3,R q t2 n⟩:=by simp[bA,g,w];rfl
     rcases ih (R q t2 n) (by simp[R,o]) with⟨T,m⟩
     rw[o,C] at m;refine⟨1+T,?_⟩;rw[b1,show aS g 1 ⟨3,q⟩=some ⟨3,R q t2 n⟩ by simp[aS,Y],aL];refine m.trans ?_;simp only[ac,ah,b0];funext j;by_cases M:j=t2<;>simp[R,M]
   . rw[o] at w;rw[o,C]
     have Y:bA g ⟨4,q⟩=some ⟨4,R q t1 n⟩:=by simp[bA,g,w];rfl
     rcases ih (R q t1 n) (by simp[R,o]) with⟨T,m⟩
     rw[o,C] at m;refine⟨1+T,?_⟩;rw[b1,show aS g 1 ⟨4,q⟩=some ⟨4,R q t1 n⟩ by simp[aS,Y],aL];refine m.trans ?_;simp only[ac,ah,b0];funext j;by_cases M:j=t1<;>simp[R,M]
 have an:∀H n (d:ℕ->ℕ),d t1=H->d t2=n->d k=0->a2 g d (R (R (R d t1 0) t2 0) k (if H<n then 1 else 0)):=by
  intro H;induction H with
  | zero=>
   intro n d ad w F
   cases n with
   | zero=>
    have I:bA g ⟨0,d⟩=some ⟨4,d⟩:=by simp[bA,g,w]
    rcases V t1 4 (Or.inr ⟨rfl,rfl⟩) d with⟨T,m⟩
    refine⟨1+T,?_⟩;rw[b1];simp[aS,I];refine m.trans ?_;simp only[ac,ah];refine⟨by simp[g],?_⟩;funext j
    by_cases L:j=t1<;>by_cases E:j=t2<;>by_cases N:j=k<;>simp_all [R]
   | succ n=>
    have I:bA g ⟨0,d⟩=some ⟨1,R d t2 n⟩:=by simp[bA,g,w,R];rfl
    have Z:bA g ⟨1,R d t2 n⟩=some ⟨2,R d t2 n⟩:=by simp[bA,g,R,Q,ad]
    have ar:bA g ⟨2,R d t2 n⟩=some ⟨3,R (R d t2 n) k 1⟩:=by simp[bA,g,R,ab,F];rfl
    rcases V t2 3 (Or.inl ⟨rfl,rfl⟩) (R (R d t2 n) k 1) with⟨T,m⟩
    refine⟨3+T,?_⟩;rw[b1];have N:aS g 3 ⟨0,d⟩=some ⟨3,R (R d t2 n) k 1⟩:=by simp[aS,I,Z,ar]
    rw[N,aL];refine m.trans ?_;simp only[ac,ah];refine⟨by simp[g],?_⟩;funext j
    by_cases L:j=t1<;>by_cases E:j=t2<;>by_cases N:j=k<;>simp_all [R]
  | succ H ih=>
   intro n d ad w F
   cases n with
   | zero=>
    have I:bA g ⟨0,d⟩=some ⟨4,d⟩:=by simp[bA,g,w]
    rcases V t1 4 (Or.inr ⟨rfl,rfl⟩) d with⟨T,m⟩
    refine⟨1+T,?_⟩;rw[b1];simp[aS,I];refine m.trans ?_;simp only[ac,ah];refine⟨by simp[g],?_⟩;funext j
    by_cases L:j=t1<;>by_cases E:j=t2<;>by_cases N:j=k<;>simp_all [R]
   | succ n=>
    have I:bA g ⟨0,d⟩=some ⟨1,R d t2 n⟩:=by simp[bA,g,w,R];rfl
    have Z:bA g ⟨1,R d t2 n⟩=some ⟨0,R (R d t2 n) t1 H⟩:=by
     simp[bA,g,R,Q,ad];rfl
    rcases ih n (R (R d t2 n) t1 H) (by simp[R]) (by simp[R,Q.symm]) (by simp[R,am,ab,F]) with⟨T,m⟩
    refine⟨2+T,?_⟩;rw[b1];have E:aS g 2 ⟨0,d⟩=some ⟨0,R (R d t2 n) t1 H⟩:=by simp[aS,I,Z]
    rw[E,aL];refine m.trans ?_;simp only[ac,ah,b0];funext j
    by_cases L:j=t1<;>by_cases E:j=t2<;>by_cases N:j=k<;>simp_all [R]
 have ap:=a5 k regs;let D:=R regs k 0;have av:=dD aB aI ag D (by simp[D,R,aj.symm,al]);let y:=R D t1 (regs a)
 have aG:a2 (aW a t1 t3) D y:=by
  refine av.imp λT m=>m.trans ?_;simp only[ac,ah,b0];simp[y,D,R,aA]
 have aK:=dD aJ ao ax y (by simp[y,D,R,ag.symm,aj.symm,al]);let J:=R y t2 (regs b)
 have az:a2 (aW b t2 t3) y J:=by
  refine aK.imp λT m=>m.trans ?_;simp only[ac,ah,b0];simp[J,y,D,R,aF,aC]
 have aH:=an (regs a) (regs b) J (by simp[J,y,R,Q]) (by simp[J,R]) (by simp[J,y,D,R,ab,am]);refine(ai ap (ai aG (ai az (ai aH (cB _))))).imp λT m=>?_;rw[show ga a b k t1 t2 t3=au [aa k,aW a t1 t3,aW b t2 t3,g] from rfl];simp only[au] at*;refine m.trans ?_;simp only[ac,ah];refine⟨by simp[cP,aa,aW,g],?_⟩;funext j
 by_cases F:j=k
 . subst F;simp[R]
 . by_cases L:j=t1
   . subst L;simp[R,F,aD]
   . by_cases E:j=t2
     . subst E;simp[R,F,L,aE]
     . simp[R,J,y,D,F,L,E]
lemma ja {a b dst t1 t2:ℕ} (ao:a≠b) (aj:a≠dst) (am:a≠t1) (Q:a≠t2) (ab:b≠dst) (aa:b≠t1) (U:b≠t2) (w:dst≠t1) (D:dst≠t2) (J:t1≠t2) (regs:ℕ->ℕ) (al:regs b<=regs a) (F:regs t1=0) (E:regs t2=0):
 a2 (fE a b dst t1 t2) regs (R regs dst (regs a-regs b)):=by
 have Z:=dD aj Q D regs E;let k:=R regs dst (regs a);have H:=dD aa U J k (by simp[k,R,D.symm,E]);let m:=R k t1 (regs b)
 have Y:a2 (aW b t1 t2) k m:=by
  refine H.imp λT C=>C.trans ?_;simp only[ac,ah,b0];simp[m,k,R,ab]
 have ae:∀d,a2 [.decjz dst 1 1] d (R d dst (d dst-1)):=λd=>by
  cases y:d dst with
  | zero=>exact⟨1,by simp[aS,bA,y];funext j;by_cases ag:j=dst<;>simp[R,ag,y]⟩
  | succ n=>exact⟨1,by simp[aS,bA,y];rfl⟩
 let N:ℕ->(ℕ->ℕ)->Prop:=λo d=>
  d t1=o/\d dst=regs a-(regs b-o)/\o<=regs b/\
  ∀j,j≠dst->j≠t1->d j=regs j
 have L:=gq (by simp:0<([.decjz dst 1 1]:ak aq).length) N (λo d hr ⟨_,hrd,hkb,hoth⟩=>by
   refine⟨R (R d t1 o) dst ((R d t1 o) dst-1),by simp[R,w.symm],ae (R d t1 o),?_⟩
   refine⟨by simp[R,w.symm],by simp[R,w,hrd];omega,by omega,
    λj g q=>by simp[R,g,q,hoth j g q]⟩)
  m ⟨by simp[m,R],by simp[m,k,R,w],by simp[m,R],
   λj g q=>by simp[m,k,R,g,q]⟩
 rcases L with⟨an,ad,_,⟨V,I,_,M⟩⟩
 refine(ai Z (ai Y (ai ad (cB _)))).imp λT C=>?_;rw[show fE a b dst t1 t2=au [aW a dst t2,aW b t1 t2,aB t1 [.decjz dst 1 1]] from rfl];simp only[au] at*;refine C.trans ?_;simp only[ac,ah];refine⟨by simp[cP,aW,aB],?_⟩;funext j
 by_cases g:j=dst
 . subst g;simp[R,I]
 . by_cases q:j=t1
   . subst q;simp[R,g,V,F]
   . simp[R,g,M j g q]
end bL
namespace bL
open RState.mk renaming injEq->ah
lemma er {a b dst t0 t1 t2 t3 t4 t5:ℕ} (av:a≠b) (y:a≠dst) (M:a≠t0) (E:a≠t1) (ap:a≠t2) (an:a≠t3) (Q:b≠dst) (ad:b≠t0) (Z:b≠t1) (ao:b≠t2) (ar:b≠t3) (al:dst≠t0) (m:dst≠t1) (ag:dst≠t2) (aj:dst≠t3) (q:t0≠t1) (ae:t0≠t2) (J:t0≠t3) (H:t1≠t2) (L:t1≠t3) (V:t2≠t3) (regs:ℕ->ℕ) (am:regs t0=0) (o:regs t1=0) (N:regs t2=0) (I:regs t3=0):
 a2 (bS a b dst t0 t1 t2 t3 t4 t5) regs (R regs dst (Nat.pair (regs a) (regs b))):=by
 have aA:=iy av M E ap an ad Z ao ar
  q ae J H L V regs o N I
 let d:=R regs t0 (if regs a<regs b then 1 else 0)
 have ax:a2 (cs t0 (cP (au [e2 a dst t1 t2 t3,bx a dst t1,bx b dst t1]) (aa t0)) (cP (aa t0) (au [e2 b dst t1 t2 t3,bx a dst t1])))
  d (R regs dst (Nat.pair (regs a) (regs b))):=by
  apply gb (by simp[cP,e2,aW,aa,au])
  by_cases h:regs a<regs b
  . right;refine⟨by simp[d,R,h],?_⟩
    have F:=a5 t0 d;let g:=R d t0 0;have Y:=hH Q Z ao ar m ag aj H L V g (by simp[g,d,R,q.symm,o]) (by simp[g,d,R,ae.symm,N]) (by simp[g,d,R,J.symm,I]);let k:=R g dst (g b*g b);have ab:=d0 y E m k (by simp[k,g,d,R,m.symm,q.symm,o]);refine(ai F (ai Y (ai ab (cB _)))).imp λT U=>U.trans ?_;simp only[ac,ah];refine⟨by simp[au,cP,aa,e2,bx],?_⟩;funext j
    by_cases w:j=dst
    . subst w;simp[R,k,g,d,y,M,ad,Nat.pair,h]
    . by_cases C:j=t0
      . subst C;simp[R,k,g,d,w,am]
      . simp[R,k,g,d,w,C]
  . left;refine⟨by simp[d,R,h],?_⟩
    have Y:=hH y E ap an m ag aj H L V d (by simp[d,R,q.symm,o]) (by simp[d,R,ae.symm,N]) (by simp[d,R,J.symm,I]);let g:=R d dst (d a*d a);have ab:=d0 y E m g (by simp[g,d,R,m.symm,q.symm,o]);let k:=R g dst (g dst+g a);have az:=d0 Q Z m k (by simp[k,g,d,R,m.symm,q.symm,o]);let D:=R k dst (k dst+k b);have F:=a5 t0 D;refine(ai (ai Y (ai ab (ai az (cB _)))) F).imp λT U=>U.trans ?_;simp only[ac,ah];refine⟨by simp[au,cP,aa,e2,bx],?_⟩;funext j
    by_cases C:j=t0
    . subst C;simp[R,D,k,g,d,al.symm,am]
    . by_cases w:j=dst
      . subst w;simp[R,D,k,g,d,al,av,Q,y,M,ad,Nat.pair,h]
      . simp[R,D,k,g,d,C,w]
 exact ai aA (ai ax (cB _))
lemma jo {a dst t0 t1 t2 t3 t4 t5 I g:ℕ} (aC:[a,dst,t0,t1,t2,t3,t4,t5,I,g].Nodup) (regs:ℕ->ℕ) (be:regs t0=0) (aZ:regs t1=0) (aV:regs t2=0) (bo:regs t3=0) (aJ:regs t4=0) (aG:regs t5=0) (aI:regs I=0) (a0:regs g=0):
 a2 (ic a dst t0 t1 t2 t3 t4 t5 I g) regs (R regs dst (i8 (regs a))):=by
 simp only[kx,an,ao,bp,not_or,kD,and_true] at aC;rcases aC with⟨⟨bq,az,aP,aD,bf,a7,bk,aH,aj⟩,⟨hdt0',hdt1',hdt2',hdt3',hdt4',hdt5',hdt6',hdt7'⟩,⟨ht01,ht02,ht03,ht04,ht05,ht06,ht07⟩,⟨ht12,ht13,ht14,ht15,ht16,ht17⟩,⟨ht23,ht24,ht25,ht26,ht27⟩,⟨ht34,ht35,ht36,ht37⟩,⟨ht45,ht46,ht47⟩,⟨ht56,ht57⟩,ht67⟩
 let S:=i8 (regs a)
 let w:=au [
  aW t0 t1 t4,bc t1,
  e2 t1 t2 t4 t5 I,
  ga a t2 t3 t4 t5 I,
  aa t2,aa t1,
  cs t3 (cP (bc t0) (bc g)) (aa t3)]
 have ax:∀s (d:ℕ->ℕ),s<=S->d t0=s->d g=0->d t1=0->d t2=0->d t3=0->d t4=0->d t5=0->d I=0->d a=regs a->a2 w d (if regs a<(s+1)*(s+1) then d else R (R d t0 (s+1)) g 1):=by
  intro s d _ N ag Y Z V J ab U ae;have bg:=dD ht01 ht04 ht14 d J;let m:=R d t1 s;have a4:=ej t1 m;let o:=R m t1 (s+1);have bn:=hH ht12 ht14 ht15 ht16 ht24 ht25 ht26 ht45 ht46 ht56 o (by simp[o,m,R,Ne.symm ht14,J]) (by simp[o,m,R,Ne.symm ht15,ab]) (by simp[o,m,R,Ne.symm ht16,U]);let k:=R o t2 ((s+1)*(s+1));have aK:=iy aD bf a7 bk aH ht23 ht24 ht25 ht26 ht34 ht35 ht36 ht45 ht46 ht56 k (by simp[k,o,m,R,Ne.symm ht24,Ne.symm ht14,J]) (by simp[k,o,m,R,Ne.symm ht25,Ne.symm ht15,ab]) (by simp[k,o,m,R,Ne.symm ht26,Ne.symm ht16,U]);let F:=R k t3 (if regs a<(s+1)*(s+1) then 1 else 0);have a1:=a5 t2 F;let H:=R F t2 0;have c6:=a5 t1 H;let q:=R H t1 0
  have c7:a2 (cs t3 (cP (bc t0) (bc g)) (aa t3)) q (if regs a<(s+1)*(s+1) then d else R (R d t0 (s+1)) g 1):=by
   apply gb (by simp[cP,bc])
   by_cases L:regs a<(s+1)*(s+1)
   . right;refine⟨by simp[q,H,F,R,Ne.symm ht13,Ne.symm ht23,L],?_⟩
     refine(a5 t3 q).imp λT y=>y.trans ?_;simp only[ac,ah,ay L];refine⟨by simp[aa],?_⟩;funext j
     by_cases Q:j=t3
     . subst Q;simp[R,V]
     . by_cases M:j=t1
       . subst M;simp[R,q,Q,Y]
       . by_cases ad:j=t2
         . subst ad;simp[R,q,H,Q,M,Z]
         . simp[R,q,H,F,k,o,m,Q,M,ad]
   . left;refine⟨by simp[q,H,F,R,Ne.symm ht13,Ne.symm ht23,L],?_⟩
     have aO:=ej t0 q;have bj:=ej g (R q t0 (q t0+1));refine(ai aO bj).imp λT y=>y.trans ?_;simp only[ac,ah,af L];refine⟨by simp[cP,bc],?_⟩;funext j
     by_cases C:j=g
     . subst C;simp[R,q,H,F,k,o,m,Ne.symm ht07,Ne.symm ht17,Ne.symm ht27,Ne.symm ht37,ag]
     . by_cases D:j=t0
       . subst D;simp[R,q,H,F,k,o,m,C,ht01,ht02,ht03,N]
       . by_cases M:j=t1
         . subst M;simp[R,q,C,D,Y]
         . by_cases ad:j=t2
           . subst ad;simp[R,q,H,C,D,M,Z]
           . by_cases Q:j=t3
             . subst Q;simp[R,q,H,F,C,D,M,ad,L,V]
             . simp[R,q,H,F,k,o,m,C,D,M,ad,Q]
  have a9:a2 (ga a t2 t3 t4 t5 I) k F:=by
   refine aK.imp λT y=>?_;convert y using 2;simp[F,k,o,m,R,aD,aP,ae]
  have aQ:a2 (e2 t1 t2 t4 t5 I) o k:=by
   refine bn.imp λT y=>?_;convert y using 2;simp[k,o,m,R]
  have aF:a2 (bc t1) m o:=by
   refine a4.imp λT y=>y.trans ?_;simp only[ac,ah];refine⟨by simp[bc],?_⟩;funext j;simp[o,m,R]
  have aX:a2 (aW t0 t1 t4) d m:=by
   refine bg.imp λT y=>?_;convert y using 2;simp[m,N]
  exact ai aX (ai aF (ai aQ (ai a9 (ai a1 (ai c6 (ai c7 (cB _)))))))
 have aU:∀s (d:ℕ->ℕ),s<=S->d t0=s->d g=1->d t1=0->d t2=0->d t3=0->d t4=0->d t5=0->d I=0->d a=regs a->a2 (aB g w) d (R (R d t0 S) g 0):=by
  have aE:∀i (bb:i<w.length),(aB g w)[1+i]?=(aN 1 w.length 0 w)[i]?:=by
   intro i bb;simp[aB,show 1+i=i+1 by omega]
  suffices h:∀am s (d:ℕ->ℕ),S-s=am->s<=S->d t0=s->d g=1->d t1=0->d t2=0->d t3=0->d t4=0->d t5=0->d I=0->d a=regs a->a2 (aB g w) d (R (R d t0 S) g 0) from
   λs d N=>h (S-s) s d rfl N
  intro am;induction am with
  | zero=>
   intro s d aY N al ag Y Z V J ab U ae;have aA:s=S:=by omega
   have L:regs a<(s+1)*(s+1):=by rw[aA];exact Nat.lt_succ_sqrt (regs a)
   rcases ax s (R d g 0) N (by simp[R,ht07,al]) (by simp[R]) (by simp[R,ht17,Y]) (by simp[R,ht27,Z]) (by simp[R,ht37,V]) (by simp[R,ht47,J]) (by simp[R,ht57,ab]) (by simp[R,ht67,U]) (by simp[R,aj,ae]) with⟨Tb,hTb⟩
   rw[ay L] at hTb;refine⟨1+Tb+1,?_⟩;rw[b1,b1]
   have av:aS (aB g w) 1 ⟨0,d⟩=some ⟨1,R d g 0⟩:=by
    simp[aS,bA,aB,ag,R];rfl
   have ar:aS (aB g w) Tb ⟨1,R d g 0⟩=some ⟨0,R d g 0⟩:=c2 (by simp[w,au,cP,aW,aa]) aE hTb
   have bi:aS (aB g w) 1 ⟨0,R d g 0⟩=some ⟨(aB g w).length,R d g 0⟩:=by
    simp[aS,bA,aB,R,aN,add_comm]
   rw[av,aL,ar,aL,bi];congr 2;funext j
   by_cases C:j=g
   . subst C;simp[R]
   . by_cases D:j=t0
     . subst D;simp[R,C,al,aA]
     . simp[R,C,D]
  | succ am ih=>
   intro s d aY N al ag Y Z V J ab U ae
   have a3:¬regs a<(s+1)*(s+1):=by
    intro L;have:s+1<=S:=by omega
    have br:(s+1)*(s+1)<=S*S:=Nat.mul_le_mul this this;have bs:S*S<=regs a:=kW (regs a);omega
   rcases ax s (R d g 0) N (by simp[R,ht07,al]) (by simp[R]) (by simp[R,ht17,Y]) (by simp[R,ht27,Z]) (by simp[R,ht37,V]) (by simp[R,ht47,J]) (by simp[R,ht57,ab]) (by simp[R,ht67,U]) (by simp[R,aj,ae]) with⟨Tb,hTb⟩
   rw[af a3] at hTb;let E:=R (R (R d g 0) t0 (s+1)) g 1;rcases ih (s+1) E (by omega) (by omega) (by simp[E,R,ht07]) (by simp[E,R]) (by simp[E,R,ht17,Ne.symm ht01,Y]) (by simp[E,R,ht27,Ne.symm ht02,Z]) (by simp[E,R,ht37,Ne.symm ht03,V]) (by simp[E,R,ht47,Ne.symm ht04,J]) (by simp[E,R,ht57,Ne.symm ht05,ab]) (by simp[E,R,ht67,Ne.symm ht06,U]) (by simp[E,R,aj,az,ae]) with⟨Tf,hTf⟩
   refine⟨1+Tb+Tf,?_⟩;rw[b1,b1]
   have av:aS (aB g w) 1 ⟨0,d⟩=some ⟨1,R d g 0⟩:=by
    simp[aS,bA,aB,ag,R];rfl
   have ar:aS (aB g w) Tb ⟨1,R d g 0⟩=some ⟨0,E⟩:=c2 (by simp[w,au,cP,aW,aa]) aE hTb;rw[av,aL,ar,aL,hTf];congr 2;funext j
   by_cases C:j=g<;>by_cases D:j=t0<;>simp_all [E,R]
 have bm:=a5 t0 regs;have aR:=a5 g (R regs t0 0);have bh:=ej g (R (R regs t0 0) g 0);let k:=R (R (R regs t0 0) g 0) g 1
 have a6:a2 (bc g) (R (R regs t0 0) g 0) k:=by
  refine bh.imp λT y=>y.trans ?_;simp only[ac,ah];refine⟨by simp[bc],?_⟩;funext j;by_cases ba:j=g<;>simp[k,R,ba]
 have bl:=aU 0 k (cI S) (by simp[k,R,ht07]) (by simp[k,R]) (by simp[k,R,ht17,Ne.symm ht01,aZ]) (by simp[k,R,ht27,Ne.symm ht02,aV]) (by simp[k,R,ht37,Ne.symm ht03,bo]) (by simp[k,R,ht47,Ne.symm ht04,aJ]) (by simp[k,R,ht57,Ne.symm ht05,aG]) (by simp[k,R,ht67,Ne.symm ht06,aI]) (by simp[k,R,aj,az]);have aT:=fM (Ne.symm hdt0') (R (R k t0 S) g 0);refine(ai bm (ai aR (ai a6 (ai bl (ai aT (cB _)))))).imp λT y=>y.trans ?_;simp only[ac,ah];refine⟨by simp[ic,w,au,cP,aa,bc,aB,cE,aN,cs,aW,e2,ga],?_⟩;funext j
 by_cases ap:j=dst
 . subst ap;simp[R,k,hdt0',hdt7',S,ht07]
 . by_cases D:j=t0
   . subst D;simp[R,ap,ht07,be]
   . by_cases C:j=g
     . subst C;simp[R,ap,D,a0]
     . simp[R,k,ap,D,C]
end bL
namespace bL
open RState.mk renaming injEq->ah
lemma kT {r:ℕ->ℕ} {a b v:ℕ} (h:b≠a):R r a v b=r b:=by
 simp[R,h]
lemma k5 {r:ℕ->ℕ} {a v:ℕ}:R r a v a=v:=by
 simp[R]
lemma ar (r:ℕ):cT (aa r):=by
 intro i d;simp[aa] at d;subst d;simp[aa]
lemma fk (s g:ℕ):cT (dU s g):=by
 intro i d;simp[dU] at d;rcases d with rfl|rfl<;>simp[dU]
lemma c3 (r:ℕ):cT (bc r):=by
 intro i d;simp[bc] at d;subst d;simp[bc]
lemma cw (s d:ℕ):cT (cE s d):=dC (ar d) (fk s d)
lemma bQ (s k t:ℕ):cT (aW s k t):=by
 apply aV;intro B d;simp at d;rcases d with rfl|rfl|rfl
 . exact ar k
 . intro i g;simp at g;rcases g with rfl|rfl|rfl<;>simp
 . exact fk t s
lemma dN (s g t:ℕ):cT (bx s g t):=dC (by intro i d;simp at d;rcases d with rfl|rfl|rfl<;>simp) (fk t s)
lemma i5 (a b d t1 t2:ℕ):cT (h8 a b d t1 t2):=by
 apply aV;intro B g;simp at g;rcases g with rfl|rfl|rfl
 . exact ar d
 . exact fk a t1
 . exact eM t1 (dC (c3 a) (dN b d t2))
lemma fY (a g t0 t1 t2:ℕ):cT (e2 a g t0 t1 t2):=by
 apply aV;intro B d;simp at d;rcases d with rfl|rfl|rfl
 . exact bQ a t0 t1
 . exact i5 t0 a g t1 t2
 . exact ar t0
lemma gC (a b f t1 t2 t3:ℕ):cT (ga a b f t1 t2 t3):=by
 apply aV;intro B g;simp at g;rcases g with rfl|rfl|rfl|rfl
 . exact ar f
 . exact bQ a t1 t3
 . exact bQ b t2 t3
 . intro i d;simp at d;rcases d with rfl|rfl|rfl|rfl|rfl<;>simp
lemma hy (a b k t1 t2:ℕ):cT (fE a b k t1 t2):=by
 apply aV;intro B d;simp at d;rcases d with rfl|rfl|rfl
 . exact bQ a k t2
 . exact bQ b t1 t2
 . exact eM t1 (by intro i g;simp at g;subst g;simp)
lemma fx (a b d t0 t1 t2 t3 t4 t5:ℕ):
 cT (bS a b d t0 t1 t2 t3 t4 t5):=by
 apply aV;intro B k;simp at k;rcases k with rfl|rfl
 . exact gC a b t0 t1 t2 t3
 . apply fX
   . apply dC _ (ar t0)
     apply aV;intro m g;simp at g;rcases g with rfl|rfl|rfl
     . exact fY a d t1 t2 t3
     . exact dN a d t1
     . exact dN b d t1
   . apply dC (ar t0)
     apply aV;intro m g;simp at g;rcases g with rfl|rfl
     . exact fY b d t1 t2 t3
     . exact dN a d t1
lemma iO (a k t0 t1 t2 t3 t4 t5 g d:ℕ):
 cT (ic a k t0 t1 t2 t3 t4 t5 g d):=by
 apply aV;intro B m;simp at m;rcases m with rfl|rfl|rfl|rfl|rfl
 . exact ar t0
 . exact ar d
 . exact c3 d
 . apply eM
   apply aV;intro q o;simp at o;rcases o with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   . exact bQ t0 t1 t4
   . exact c3 t1
   . exact fY t1 t2 t4 t5 g
   . exact gC a t2 t3 t4 t5 g
   . exact ar t2
   . exact ar t1
   . exact fX t3 (dC (c3 t0) (c3 d)) (ar t3)
 . exact cw t0 k
lemma e3 (a d g t0 t1 t2 t3 t4 t5 k m o:ℕ):
 cT (cN a d g t0 t1 t2 t3 t4 t5 k m o):=by
 apply aV;intro B q;simp at q;rcases q with rfl|rfl|rfl|rfl|rfl|rfl
 . exact iO a t0 t1 t2 t3 t4 t5 k m o
 . exact fY t0 t1 t2 t3 t4
 . exact hy a t1 t2 t3 t4
 . exact ar t1
 . exact gC t2 t0 t3 t4 t5 k
 . exact fX t3
    (dC (hy t2 t0 g t4 t5) (dC (ar t2) (cw t0 d)))
    (dC (ar t3) (dC (cw t2 d) (cw t0 g)))
lemma gz (c:Nat.Partrec.Code):cT (bH c):=by
 induction c with
 | zero=>exact ar 1
 | succ=>exact dC (bQ 0 1 2) (c3 1)
 | left=>
  apply aV;intro B g;simp at g;rcases g with rfl|rfl
  . apply e3
  . exact ar 2
 | right=>
  apply aV;intro B g;simp at g;rcases g with rfl|rfl
  . apply e3
  . exact ar 2
 | pair cf cg ihf ihg=>
  apply aV;intro B g;simp at g;rcases g with rfl|rfl|rfl|rfl|rfl
  . apply aV;intro m d;simp at d
    rcases d with rfl|rfl|rfl|rfl
    . apply bQ
    . exact dT _ _ ihf
    . apply cw
    . apply ar
  . apply aV;intro m d;simp at d
    rcases d with rfl|rfl|rfl|rfl
    . apply bQ
    . exact dT _ _ ihg
    . apply cw
    . apply ar
  . apply fx
  . exact ar 2
  . exact ar 3
 | comp cf cg ihf ihg=>
  apply aV;intro B g;simp at g;rcases g with rfl|rfl|rfl
  . apply aV;intro m d;simp at d
    rcases d with rfl|rfl|rfl|rfl
    . apply bQ
    . exact dT _ _ ihg
    . apply cw
    . apply ar
  . apply aV;intro m d;simp at d
    rcases d with rfl|rfl|rfl|rfl
    . apply bQ
    . exact dT _ _ ihf
    . apply cw
    . apply ar
  . exact ar 2
 | prec cf cg ihf ihg=>
  apply aV;intro B g;simp at g;rcases g with rfl|rfl|rfl|rfl|rfl|rfl
  . apply e3
  . apply aV;intro m d;simp at d
    rcases d with rfl|rfl|rfl|rfl
    . apply bQ
    . exact dT _ _ ihf
    . apply cw
    . apply ar
  . apply eM
    apply aV;intro m d;simp at d;rcases d with rfl|rfl|rfl|rfl|rfl|rfl
    . apply fx
    . apply fx
    . apply aV;intro o k;simp at k
      rcases k with rfl|rfl|rfl|rfl
      . apply bQ
      . exact dT _ _ ihg
      . apply cw
      . apply ar
    . exact ar 7
    . exact ar 6
    . exact c3 4
  . exact cw 5 1
  . exact ar 4
  . exact ar 2
 | rfind' cf ihf=>
  apply aV;intro B g;simp at g;rcases g with rfl|rfl|rfl|rfl|rfl|rfl
  . apply e3
  . exact c3 8
  . apply eM
    apply aV;intro m d;simp at d;rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    . apply bQ
    . apply dN
    . apply fx
    . apply aV;intro o k;simp at k
      rcases k with rfl|rfl|rfl|rfl
      . apply bQ
      . exact dT _ _ ihf
      . apply cw
      . apply ar
    . exact ar 6
    . exact ar 5
    . apply fX
      . apply aV;intro o k;simp at k
        rcases k with rfl|rfl
        . apply bQ
        . apply dN
      . apply aV;intro o k;simp at k
        rcases k with rfl|rfl|rfl
        . exact ar 7
        . exact c3 4
        . exact c3 8
  . exact ar 4
  . exact ar 3
  . exact ar 2
lemma jp (c:Nat.Partrec.Code):ib (cU c) (f2 (cU c)):=by
 have y:∀P k,k∈P->match k with
  | RInstr.halt=>True
  | RInstr.inc r _=>r<f2 P
  | RInstr.decjz r _ _=>r<f2 P:=by
  intro P k m
  have H:∀(g:ak aq) d,(d<=g.foldl (λa i=>match i with|RInstr.halt=>a|RInstr.inc r _=>max a (r+1)|RInstr.decjz r _ _=>max a (r+1)) d)/\(∀i∈g,match i with
    | RInstr.halt=>True
    | RInstr.inc r _=>r<g.foldl (λa i=>match i with|RInstr.halt=>a|RInstr.inc r _=>max a (r+1)|RInstr.decjz r _ _=>max a (r+1)) d
    | RInstr.decjz r _ _=>r<g.foldl (λa i=>match i with|RInstr.halt=>a|RInstr.inc r _=>max a (r+1)|RInstr.decjz r _ _=>max a (r+1)) d):=by
   intro g;induction g with
   | nil=>intro d;exact⟨le_rfl,λ_ h=>by cases h⟩
   | cons i g ih=>
    intro d;let o:=match i with|RInstr.halt=>d|RInstr.inc r _=>max d (r+1)|RInstr.decjz r _ _=>max d (r+1)
    have C:d<=o:=by cases i<;>simp[o]
    have⟨h1,h2⟩:=ih o;refine⟨W C h1,λj I=>?_⟩;rcases an.mp I with rfl|F
    . cases j with
      | halt=>trivial
      | inc r nxt=>exact O (by simp[o]) h1
      | decjz r nz z=>exact O (by simp[o]) h1
    . exact h2 j F
  exact(H P 1).2 k m
 have E:=gz c;refine⟨by simp[cU],?_,?_⟩
 . have D:∀(g:ak aq) d,1<=d->
    1<=g.foldl (λa i=>match i with|RInstr.halt=>a|RInstr.inc r _=>max a (r+1)|RInstr.decjz r _ _=>max a (r+1)) d:=by
    intro g;induction g with
    | nil=>intro d h;exact h
    | cons i g ih=>intro d h;apply ih;cases i<;>simp<;>omega
   exact D (cU c) 1 le_rfl
 . intro k m
   have w:=y (cU c) k m;simp only[cU,az,dp] at m;rcases m with J|rfl
   . have q:=E k J
     cases k with
     | halt=>exact False.elim q
     | inc r nxt=>
      change nxt<=(bH c).length at q;exact⟨w,by simp only[cU,dn,f4];omega⟩
     | decjz r nz z=>
      change nz<=(bH c).length/\z<=(bH c).length at q
      exact⟨w,by simp only[cU,dn,f4];omega,
       by simp only[cU,dn,f4];omega⟩
   . trivial
lemma fe {a H F t0 t1 t2 t3 t4 t5 U Z Y:ℕ} (ap:[a,H,F,t0,t1,t2,t3,t4,t5,U,Z,Y].Nodup) (regs:ℕ->ℕ) (ax:regs t0=0) (ad:regs t1=0) (V:regs t2=0) (N:regs t3=0) (Q:regs t4=0) (ag:regs t5=0) (av:regs U=0) (aU:regs Z=0) (aD:regs Y=0):
 a2 (cN a H F t0 t1 t2 t3 t4 t5 U Z Y) regs (R (R regs H (cC (regs a)).1) F (cC (regs a)).2):=by
 simp only[kx,an,ao,bp,not_or,kD,and_true] at ap;rcases ap with⟨⟨aX,aV,aj,ab,ar,aA,az,aJ,aR,aB,aF⟩,⟨ho12,ho1t0,ho1t1,ho1t2,ho1t3,ho1t4,ho1t5,ho1t6,ho1t7,ho1t8⟩,⟨ho2t0,ho2t1,ho2t2,ho2t3,ho2t4,ho2t5,ho2t6,ho2t7,ho2t8⟩,⟨ht01,ht02,ht03,ht04,ht05,ht06,ht07,ht08⟩,⟨ht12,ht13,ht14,ht15,ht16,ht17,ht18⟩,⟨ht23,ht24,ht25,ht26,ht27,ht28⟩,⟨ht34,ht35,ht36,ht37,ht38⟩,⟨ht45,ht46,ht47,ht48⟩,⟨ht56,ht57,ht58⟩,⟨ht67,ht68⟩,ht78⟩
 set s:=i8 (regs a);set r:=regs a-s*s
 have aG:[a,t0,t1,t2,t3,t4,t5,U,Z,Y].Nodup:=by
  simp[aj,ab,ar,aA,az,aJ,aR,aB,aF,ht01,ht02,ht03,ht04,ht05,ht06,ht07,ht08,ht12,ht13,ht14,ht15,ht16,ht17,ht18,ht23,ht24,ht25,ht26,ht27,ht28,ht34,ht35,ht36,ht37,ht38,ht45,ht46,ht47,ht48,ht56,ht57,ht58,ht67,ht68,ht78]
 have aH:=jo aG regs ad V N Q ag av aU aD;let d:=R regs t0 s;have aQ:=hH ht01 ht02 ht03 ht04 ht12 ht13 ht14 ht23 ht24 ht34 d (by simp[d,R,Ne.symm ht02,V]) (by simp[d,R,Ne.symm ht03,N]) (by simp[d,R,Ne.symm ht04,Q]);let g:=R d t1 (s*s);have aL:s*s<=regs a:=kW (regs a);have aK:=ja ab ar aA az ht12 ht13 ht14 ht23 ht24 ht34 g (by simp[g,d,R,ab,aj,aL]) (by simp[g,d,R,Ne.symm ht13,Ne.symm ht03,N]) (by simp[g,d,R,Ne.symm ht14,Ne.symm ht04,Q]);let o:=R g t2 r;have aS:=a5 t1 o;let m:=R o t1 0;have aN:=iy (Ne.symm ht02) ht23 ht24 ht25 ht26 ht03 ht04 ht05 ht06 ht34 ht35 ht36 ht45 ht46 ht56 m (by simp[m,o,g,d,R,Ne.symm ht14,Ne.symm ht24,Ne.symm ht04,Q]) (by simp[m,o,g,d,R,Ne.symm ht15,Ne.symm ht25,Ne.symm ht05,ag]) (by simp[m,o,g,d,R,Ne.symm ht16,Ne.symm ht26,Ne.symm ht06,av]);let k:=R m t3 (if r<s then 1 else 0)
 have aE:a2 (cs t3 (cP (fE t2 t0 F t4 t5) (cP (aa t2) (cE t0 H))) (cP (aa t3) (cP (cE t2 H) (cE t0 F)))) k (R (R regs H (cC (regs a)).1) F (cC (regs a)).2):=by
  apply gb (by simp[cP,fE,au,aW,aa])
  by_cases J:r<s
  . right;refine⟨by simp[k,R,J],?_⟩
    have am:=a5 t3 k;let q:=R k t3 0;have al:=fM (Ne.symm ho1t2) q;let w:=R (R q t2 0) H r
    have aT:a2 (cE t2 H) q w:=al.imp λT D=>D.trans (by
      simp only[ac,ah,b0];simp[w,q,k,m,o,g,d,R,ht23,Ne.symm ht12])
    have ae:=fM (Ne.symm ho2t0) w;refine(ai am (ai aT ae)).imp λT D=>D.trans ?_;simp only[ac,ah];refine⟨by simp[cP,aa,cE],?_⟩;funext j;simp only[cC,show i8 (regs a)=s from rfl,show regs a-s*s=r from rfl,J,↓reduceIte]
    by_cases y:j=F
    . subst y;simp[R,w,q,k,m,o,g,d,Ne.symm ho12,ho2t0,ho2t2,ho2t3,ho2t1,Ne.symm ho1t0,ht02,ht03,ht01]
    . by_cases C:j=H
      . subst C;simp[R,w,q,k,m,o,g,d,y,ho1t0,ho1t2,ho1t3,ho1t1]
      . by_cases E:j=t0
        . subst E;simp[R,y,C,ax]
        . by_cases L:j=t1
          . subst L;simp[R,y,C,E,w,q,k,m,ht12,ht13,Ne.symm ht01,ad]
          . by_cases I:j=t2
            . subst I;simp[R,w,q,y,C,E,V]
            . by_cases M:j=t3
              . subst M;simp[R,w,q,k,m,o,g,d,y,C,E,I,N]
              . simp[R,w,q,k,m,o,g,d,y,C,E,L,I,M]
  . left;refine⟨by simp[k,R,J],?_⟩
    have am:=ja (Ne.symm ht02) (Ne.symm ho2t2) ht24 ht25 (Ne.symm ho2t0) ht04 ht05 ho2t4 ho2t5 ht45 k (by simp[k,m,o,g,d,R,ht03,ht01,ht02,ht23,Ne.symm ht12];omega) (by simp[k,m,o,g,d,R,Ne.symm ht34,Ne.symm ht14,Ne.symm ht24,Ne.symm ht04,Q]) (by simp[k,m,o,g,d,R,Ne.symm ht35,Ne.symm ht15,Ne.symm ht25,Ne.symm ht05,ag]);let q:=R k F (r-s)
    have aP:a2 (fE t2 t0 F t4 t5) k q:=am.imp λT D=>D.trans (by
      simp only[ac,ah,b0];simp[q,k,m,o,g,d,R,ht03,ht01,ht02,ht23,Ne.symm ht12])
    have al:=a5 t2 q;let w:=R q t2 0;have ae:=fM (Ne.symm ho1t0) w;refine(ai aP (ai al ae)).imp λT D=>D.trans ?_;simp only[ac,ah];refine⟨by simp[cP,fE,aa,cE,au],?_⟩;funext j;simp only[cC,show i8 (regs a)=s from rfl,show regs a-s*s=r from rfl,J,↓reduceIte]
    by_cases y:j=F
    . subst y;simp[R,w,q,k,m,o,g,d,Ne.symm ho12,ho2t0,Ne.symm ho2t0,ho2t2,ho2t3,ho2t1,ht02,ht03,ht01,ht23]
    . by_cases C:j=H
      . subst C;simp[R,w,q,k,m,o,g,d,y,ho1t0,ho1t2,ho1t3,ho1t1,Ne.symm ho2t0,ht02,ht03,ht01]
      . by_cases E:j=t0
        . subst E;simp[R,y,C,ax]
        . by_cases L:j=t1
          . subst L;simp[R,y,C,E,w,q,k,m,ht12,ht13,Ne.symm ht01,ad]
          . by_cases I:j=t2
            . subst I;simp[R,w,q,y,C,E,V]
            . by_cases M:j=t3
              . subst M;simp[R,w,q,k,m,o,g,d,y,C,E,I,J,N]
              . simp[R,w,q,k,m,o,g,d,y,C,E,L,I,M]
 have aO:a2 (fE a t1 t2 t3 t4) g o:=by
  refine aK.imp λT D=>D.trans ?_;simp only[ac,ah,b0];simp[o,g,d,R,ab,aj,r,s]
 have aC:a2 (ga t2 t0 t3 t4 t5 U) m k:=by
  refine aN.imp λT D=>D.trans ?_;simp only[ac,ah,b0];simp[k,m,o,g,d,R,Ne.symm ht12,ht01,ht02,ht23]
 have aI:a2 (e2 t0 t1 t2 t3 t4) d g:=by
  refine aQ.imp λT D=>D.trans ?_;simp only[ac,ah,b0];simp[g,d,R]
 exact ai aH (ai aI (ai aO (ai aS (ai aC (ai aE (cB _))))))
def i6 (c:Nat.Partrec.Code) (B:ak aq):Prop:=(∀r d,(∀j ≥ 2,r j=0)->d∈c.eval (r 0)->a2 B r (R (R r 1 d) 0 (r 0)))/\(∀r,(∀j ≥ 2,r j=0)->¬(c.eval (r 0)).Dom->fD B r)
lemma dA {c:Nat.Partrec.Code} {w:ak aq} (E:i6 c w)
 {src dst roff q:ℕ} (hsrc:src<roff) (J:dst<roff) (V:src≠dst)
 (r:ℕ->ℕ) (g:∀j ≥ roff,r j=0) (M:q∈c.eval (r src)):
 a2 (cL w src dst roff) r (R r dst q):=by
 have F:=dD (by omega:src≠roff) (by omega:src≠roff+1) (by omega:roff≠roff+1)
  r (g (roff+1) (by omega))
 let d:=R r roff (r src)
 have U:∀j ≥ 2,d (j+roff)=0:=λj o=>by
  simp[d,R,show j≠0 by omega,g (j+roff) (by omega)]
 have Y:d (0+roff)=r src:=by simp[d,R]
 have N:=i3 (B:=w) (roff:=roff) (E.1 (λj=>d (j+roff)) q U (by simpa[d,R] using M));let k:=λj=>if j<roff then d j else R (R (λH=>d (H+roff)) 1 q) 0 (d (0+roff)) (j-roff)
 have Q:=fM (by omega:roff+1≠dst) k;let m:=R (R k (roff+1) 0) dst (k (roff+1));have I:=a5 roff m;refine(ai F (ai N (ai Q (ai I (cB _))))).imp λT L=>L.trans ?_;simp only[ac,ah];refine⟨by simp[cL,au,cP,aW,cE,aa],?_⟩;funext j
 by_cases o:j=dst
 . rw[o]
   simp[R,m,k,d,J,show dst≠roff by omega,show dst≠roff+1 by omega,
    show¬roff+1<roff by omega,show roff+1-roff=1 by omega]
 . by_cases D:j<roff
   . simp[R,m,k,d,o,D,show j≠roff by omega,show j≠roff+1 by omega]
   . by_cases C:j=roff
     . rw[C];simp[R,show roff≠dst by omega,g roff (by omega)]
     . by_cases y:j=roff+1
       . rw[y];simp[R,m,show roff+1≠dst by omega,g (roff+1) (by omega)]
       . simp[R,m,k,d,o,D,C,y,show j-roff≠0 by omega,show j-roff≠1 by omega,
          show j-roff+roff≠roff by omega,g (j-roff+roff) (by omega),g j (by omega)]
lemma eT {c:Nat.Partrec.Code} {g:ak aq} (q:i6 c g)
 {src dst roff:ℕ} (hsrc:src<roff) (C:dst<roff) (E:src≠dst)
 (r:ℕ->ℕ) (k:∀j ≥ roff,r j=0) (o:¬(c.eval (r src)).Dom):
 fD (cL g src dst roff) r:=by
 have m:=dD (by omega:src≠roff) (by omega:src≠roff+1) (by omega:roff≠roff+1)
  r (k (roff+1) (by omega))
 let d:=R r roff (r src)
 have y:∀j ≥ 2,d (j+roff)=0:=λj F=>by
  simp[d,R,show j≠0 by omega,k (j+roff) (by omega)]
 have D:d (0+roff)=r src:=by simp[d,R]
 have w:=jm (B:=g) (roff:=roff) (q.2 (λj=>d (j+roff)) y (by simpa[d,R] using o));exact b9 m (cZ w)
lemma eN {r:ℕ} {B:ak aq} (D:0<B.length) (C:∀i (H:i<B.length),(aB r B)[1+i]?=(aN 1 B.length 0 B)[i]?)
 {k o:ℕ} {m d q:ℕ->ℕ} {g:ℕ}
 (y:aS (aB r B) k ⟨0,m⟩=some ⟨0,d⟩)
 (w:d r=g+1)
 (E:aS B o ⟨0,R d r g⟩=some ⟨B.length,q⟩):
 aS (aB r B) (k+(1+o)) ⟨0,m⟩=some ⟨0,q⟩:=by
 rw[b1,y,aL,b1]
 have F:aS (aB r B) 1 ⟨0,d⟩=some ⟨1,R d r g⟩:=by
  simp[aS,bA,aB,w];rfl
 rw[F,aL,c2 D C E]
lemma kB {r:ℕ} {g o:ak aq} {regs:ℕ->ℕ} (J:regs r≠0) (I:fD o regs):fD (cs r g o) regs:=by
 have L:∀{T:ℕ} {k q:fq},aS o T k=some q->aS (cs r g o) T ⟨2+g.length+k.pc,k.regs⟩=some ⟨2+g.length+q.pc,q.regs⟩:=by
  intro T;induction T with
  | zero=>intro k q m;simp[aS] at m ⊢;rcases m with rfl;exact⟨rfl,rfl⟩
  | succ T ih=>
   intro k q m;simp only[aS,bO] at m ⊢;rcases m with⟨w,d,F⟩
   refine⟨⟨2+g.length+w.pc,w.regs⟩,?_,ih F⟩;simp only[bA,cs,cJ] at d ⊢;rw[List.getElem?_append_right (by simp;omega)];simp only[el,he,aN,eA,bU,List.getElem?_map];rw[show (2+g.length+k.pc)-2=g.length+k.pc by omega];rw[List.getElem?_append_right (by simp[aN]),eA,bU]
   cases C:o[k.pc]? with
   | none=>simp[C] at d
   | some ins=>
    simp[C] at d ⊢;cases ins with
    | halt=>simp at d
    | inc r' nxt=>simp[di] at d ⊢;rcases d with rfl;exact⟨rfl,rfl⟩
    | decjz r' nz z=>
     simp[di] at d ⊢
     by_cases D:k.regs r'=0
     . simp[D] at d ⊢;subst d;exact⟨rfl,rfl⟩
     . simp[D] at d ⊢;subst d;exact⟨rfl,rfl⟩
 intro T
 match T with
 | 0=>exact⟨⟨0,regs⟩,rfl,by simp[cs]⟩
 | 1=>
  refine⟨⟨1,R regs r (regs r-1)⟩,?_,by simp[cs]⟩;have:∃y,regs r=y+1:=⟨regs r-1,by omega⟩;rcases this with⟨y,M⟩
  simp[aS,bA,cs,M];rfl
 | T+2=>
  rcases I T with⟨s,m,N⟩
  refine⟨⟨2+g.length+s.pc,s.regs⟩,?_,by simp[cs,aN];omega⟩;rw[show T+2=2+T by omega,b1]
  have E:aS (cs r g o) 2 ⟨0,regs⟩=some ⟨2+g.length,regs⟩:=by
   simp[aS,bA,cs,J];funext j;by_cases H:j=r<;>simp[H];omega
  rw[E,aL];exact L m
lemma h9 (c:Nat.Partrec.Code):i6 c (bH c):=by
 induction c with
 | zero=>
  constructor
  . intro r J d I
    change J∈Part.some 0 at I;rw[gO] at I;subst I;refine(a5 1 r).imp λT y=>y.trans ?_;simp only[ac,ah];refine⟨by simp[bH,aa],?_⟩;funext j;by_cases ab:j=0<;>by_cases aK:j=1<;>simp_all [R]
  . intro r _ U;exact absurd (by trivial:(Part.some 0).Dom) U
 | succ=>
  constructor
  . intro r J d I
    change J∈Part.some (r 0+1) at I;rw[gO] at I;subst I;have M:=dD (by decide:0≠1) (by decide:0≠2) (by decide:1≠2) r (d 2 (by omega));have Q:=ej 1 (R r 1 (r 0));refine(ai M Q).imp λT y=>y.trans ?_;simp only[ac,ah];refine⟨by simp[bH,cP,aW,bc],?_⟩;funext j;by_cases ab:j=0<;>by_cases aK:j=1<;>simp_all [R]
  . intro r _ U;exact absurd (by trivial:(Part.some (r 0+1)).Dom) U
 | left=>
  constructor
  . intro r J d I
    change J∈Part.some (cC (r 0)).1 at I;rw[gO] at I;subst I;have M:=fe (by decide:[0,1,2,3,4,5,6,7,8,9,10,11].Nodup) r (d 3 (by omega)) (d 4 (by omega)) (d 5 (by omega)) (d 6 (by omega)) (d 7 (by omega)) (d 8 (by omega)) (d 9 (by omega)) (d 10 (by omega)) (d 11 (by omega));have Q:=a5 2 (R (R r 1 (cC (r 0)).1) 2 (cC (r 0)).2);refine(ai M (ai Q (cB _))).imp λT y=>y.trans ?_;simp only[ac,ah];refine⟨by simp[bH,au,cP,cN,aa],?_⟩;funext j
    by_cases ab:j=0<;>by_cases aK:j=1<;>by_cases an:j=2<;>simp_all [R,d 2 (by omega)]
  . intro r _ U;exact absurd (by trivial:(Part.some (cC (r 0)).1).Dom) U
 | right=>
  constructor
  . intro r J d I
    change J∈Part.some (cC (r 0)).2 at I;rw[gO] at I;subst I;have M:=fe (by decide:[0,2,1,3,4,5,6,7,8,9,10,11].Nodup) r (d 3 (by omega)) (d 4 (by omega)) (d 5 (by omega)) (d 6 (by omega)) (d 7 (by omega)) (d 8 (by omega)) (d 9 (by omega)) (d 10 (by omega)) (d 11 (by omega));have Q:=a5 2 (R (R r 2 (cC (r 0)).1) 1 (cC (r 0)).2);refine(ai M (ai Q (cB _))).imp λT y=>y.trans ?_;simp only[ac,ah];refine⟨by simp[bH,au,cP,cN,aa],?_⟩;funext j
    by_cases ab:j=0<;>by_cases aK:j=1<;>by_cases an:j=2<;>simp_all [R,d 2 (by omega)]
  . intro r _ U;exact absurd (by trivial:(Part.some (cC (r 0)).2).Dom) U
 | pair cf cg ihf ihg=>
  constructor
  . intro r J d I
    change J∈Nat.pair<$>cf.eval (r 0)<*>cg.eval (r 0) at I;rcases df.mp I with⟨dB,b8,hy'⟩
    rcases (cG _).mp b8 with⟨aU,a1,rfl⟩
    rcases (cG _).mp hy' with⟨aO,a0,rfl⟩
    have M:=dA ihf (by decide:0<4) (by decide:2<4) (by decide) r (λj E=>d j (by omega)) a1;let g:=R r 2 aU;have Q:=dA ihg (by decide:0<4) (by decide:3<4) (by decide) g (λj E=>by simp[g,R,show j≠2 by omega,d j (by omega)]) (by simpa[g,R] using a0);let m:=R g 3 aO;have cn:=er (a:=2) (b:=3) (dst:=1) (t0:=4) (t1:=5) (t2:=6) (t3:=7) (t4:=8) (t5:=9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m (by simp[m,g,R,d 4 (by omega)]) (by simp[m,g,R,d 5 (by omega)]) (by simp[m,g,R,d 6 (by omega)]) (by simp[m,g,R,d 7 (by omega)]);let H:=R m 1 (Nat.pair aU aO);have bC:=a5 2 H;have bm:=a5 3 (R H 2 0)
    have c3:a2 (bS 2 3 1 4 5 6 7 8 9) m H:=by
     refine cn.imp λT y=>y.trans ?_;simp only[ac,ah,b0];simp[H,m,g,R]
    refine(ai M (ai Q (ai c3 (ai bC (ai bm (cB _)))))).imp λT y=>y.trans ?_;simp only[ac,ah];refine⟨by simp[bH,au,cP,cL,bS,aa],?_⟩;funext j
    by_cases ab:j=0<;>by_cases aK:j=1<;>by_cases an:j=2<;>by_cases bl:j=3<;>
     simp_all [R,H,m,g,d 2 (by omega),d 3 (by omega)]
  . intro r d U
    change¬(Nat.pair<$>cf.eval (r 0)<*>cg.eval (r 0)).Dom at U
    by_cases bI:(cf.eval (r 0)).Dom
    . rcases bE.mp bI with⟨aU,a1⟩
      have bM:¬(cg.eval (r 0)).Dom:=λb8=>by
       rcases bE.mp b8 with⟨aO,a0⟩
       apply U;apply bE.mpr;refine⟨Nat.pair aU aO,df.mpr ⟨Nat.pair aU,(cG _).mpr ⟨aU,a1,rfl⟩,(cG _).mpr ⟨aO,a0,rfl⟩⟩⟩
      have M:=dA ihf (by decide:0<4) (by decide:2<4) (by decide) r (λj E=>d j (by omega)) a1;let g:=R r 2 aU;have Q:=eT ihg (by decide:0<4) (by decide:3<4) (by decide) g (λj E=>by simp[g,R,show j≠2 by omega,d j (by omega)]) (by simpa[g,R] using bM);exact b9 M (cZ Q)
    . exact cZ (eT ihf (by decide:0<4) (by decide:2<4) (by decide) r (λj E=>d j (by omega)) bI)
 | comp cf cg ihf ihg=>
  constructor
  . intro r J d I
    change J∈kX (cg.eval (r 0)) cf.eval at I;rcases df.mp I with⟨aO,a0,a1⟩
    have M:=dA ihg (by decide:0<3) (by decide:2<3) (by decide) r (λj E=>d j (by omega)) a0;let g:=R r 2 aO;have Q:=dA ihf (by decide:2<3) (by decide:1<3) (by decide) g (λj E=>by simp[g,R,show j≠2 by omega,d j (by omega)]) (by simpa[g,R] using a1);let m:=R g 1 J;have cn:=a5 2 m;refine(ai M (ai Q (ai cn (cB _)))).imp λT y=>y.trans ?_;simp only[ac,ah];refine⟨by simp[bH,au,cP,cL,aa],?_⟩;funext j
    by_cases ab:j=0<;>by_cases aK:j=1<;>by_cases an:j=2<;>
     simp_all [R,m,g,d 2 (by omega)]
  . intro r d U
    change¬(kX (cg.eval (r 0)) cf.eval).Dom at U
    by_cases bM:(cg.eval (r 0)).Dom
    . rcases bE.mp bM with⟨aO,a0⟩
      have bI:¬(cf.eval aO).Dom:=λbo=>by
       rcases bE.mp bo with⟨aU,a1⟩
       exact U (bE.mpr ⟨aU,df.mpr ⟨aO,a0,a1⟩⟩)
      have M:=dA ihg (by decide:0<3) (by decide:2<3) (by decide) r (λj E=>d j (by omega)) a0;let g:=R r 2 aO;have Q:=eT ihf (by decide:2<3) (by decide:1<3) (by decide) g (λj E=>by simp[g,R,show j≠2 by omega,d j (by omega)]) (by simpa[g,R] using bI);exact b9 M (cZ Q)
    . exact cZ (eT ihg (by decide:0<3) (by decide:2<3) (by decide) r (λj E=>d j (by omega)) bM)
 | prec cf cg ihf ihg=>
  let aQ:=au [
   bS 4 5 6 8 9 10 11 12 13,
   bS 2 6 7 8 9 10 11 12 13,
   cL (bH cg) 7 5 8,
   aa 7,aa 6,bc 4]
  have cr:0<aQ.length:=by simp[aQ,au,cP,bS,ga]
  have cK:∀(a:ℕ) (k:ℕ->ℕ) (o J bL:ℕ),k 2=a->k 4=o->k 5=J->(∀j ≥ 6,k j=0)->bL∈cg.eval (Nat.pair a (Nat.pair o J))->a2 aQ k (R (R k 4 (o+1)) 5 bL):=by
   intro a k o J bL an av ax d hy';have cc:=er (a:=4) (b:=5) (dst:=6) (t0:=8) (t1:=9) (t2:=10) (t3:=11) (t4:=12) (t5:=13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k (d 8 (by omega)) (d 9 (by omega)) (d 10 (by omega)) (d 11 (by omega));let g:=R k 6 (Nat.pair o J)
   have cm:a2 (bS 4 5 6 8 9 10 11 12 13) k g:=by
    refine cc.imp λT y=>?_;convert y using 2;simp[g,av,ax]
   have bQ:=er (a:=2) (b:=6) (dst:=7) (t0:=8) (t1:=9) (t2:=10) (t3:=11) (t4:=12) (t5:=13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g (by simp[g,R,d 8 (by omega)]) (by simp[g,R,d 9 (by omega)]) (by simp[g,R,d 10 (by omega)]) (by simp[g,R,d 11 (by omega)]);let m:=R g 7 (Nat.pair a (Nat.pair o J))
   have bW:a2 (bS 2 6 7 8 9 10 11 12 13) g m:=by
    refine bQ.imp λT y=>?_;convert y using 2;simp[m,g,R,an]
   have b3:=dA ihg (by decide:7<8) (by decide:5<8) (by decide) m (λj E=>by simp[m,g,R,show j≠7 by omega,show j≠6 by omega,d j (by omega)]) (by simpa[m,R] using hy');let H:=R m 5 bL;have dx:=a5 7 H;have dj:=a5 6 (R H 7 0);have cQ:=ej 4 (R (R H 7 0) 6 0);refine(ai cm (ai bW (ai b3 (ai dx (ai dj (ai cQ (cB _))))))).imp λT y=>y.trans ?_;simp only[ac,ah];refine⟨by simp[aQ,au,cP,bS,cL,aa,bc],?_⟩;funext j
   by_cases aj:j=4
   . subst aj;simp[R,H,m,g,av]
   . by_cases ar:j=5
     . subst ar;simp[R,H,m,g,aj]
     . by_cases a4:j=6
       . subst a4;simp[R,aj,ar,d 6 (by omega)]
       . by_cases bi:j=7
         . subst bi;simp[R,aj,ar,a4,d 7 (by omega)]
         . simp[R,H,m,g,aj,ar,a4,bi]
  constructor
  . intro r J d I
    let C:=(cC (r 0)).1;let q:=(cC (r 0)).2;let Y:ℕ->Part ℕ:=λo=>Nat.rec (cf.eval C) (λj b2=>b2.bind λi=>cg.eval (Nat.pair C (Nat.pair j i))) o
    have cA:J∈Y q:=by
     simpa[Nat.Partrec.Code.eval,Y,C,q] using I
    have cu:∀o ≤ q,∃bh,bh∈Y o:=by
     intro o co;suffices h:∀bO,o+bO=q->∃bh,bh∈Y o from h (q-o) (by omega)
     have cR:∀j,(Y (j+1)).Dom->(Y j).Dom:=λj h=>by
      rcases bE.mp h with⟨v,aT⟩
      simp[Y,df] at aT;exact bE.mpr ⟨aT.choose,aT.choose_spec.1⟩
     intro bO;induction bO generalizing o with
     | zero=>intro cb;simp at cb;subst cb;exact⟨J,cA⟩
     | succ bO ih=>
      intro cb;rcases ih (o+1) (by omega) (by omega) with⟨v,aT⟩
      exact bE.mp (cR o (bE.mpr ⟨v,aT⟩))
    rcases cu 0 (cI _) with⟨bg,hv0⟩
    have M:=fe (by decide:[0,2,3,4,5,6,7,8,9,10,11,12].Nodup) r (d 4 (by omega)) (d 5 (by omega)) (d 6 (by omega)) (d 7 (by omega)) (d 8 (by omega)) (d 9 (by omega)) (d 10 (by omega)) (d 11 (by omega)) (d 12 (by omega));let g:=R (R r 2 C) 3 q;have Q:=dA ihf (by decide:2<8) (by decide:5<8) (by decide) g (λj E=>by simp[g,R,show j≠2 by omega,show j≠3 by omega,d j (by omega)]) (by change bg∈cf.eval C at hv0;simpa[g,R,C] using hv0);let m:=R g 5 bg
    let cd:ℕ->(ℕ->ℕ)->Prop:=λaE k=>
     k 0=r 0/\k 2=C/\k 3=aE/\k 4=q-aE/\aE<=q/\
     k 5∈Y (q-aE)/\(∀j ≥ 6,k j=0)
    have bD:=gq cr cd (λaE k hr ⟨ab,an,_,av,hle,ax,hrhi⟩=>by
     have cJ:q-aE=(q-(aE+1))+1:=by omega
     rcases cu (q-aE) (by omega) with⟨cq,bZ⟩
     rw[cJ] at bZ;simp only[Y,df] at bZ;rcases bZ with⟨a3,aX,a9⟩
     have cW:a3=k 5:=iW aX ax;rw[cW] at a9;have cU:=cK C (R k 3 aE) (q-(aE+1)) (k 5) cq (by simp[R,an]) (by simp[R,av]) (by simp[R]) (λj E=>by rw[kT (by omega)];exact hrhi j E) a9
     exact⟨R (R (R k 3 aE) 4 (q-(aE+1)+1)) 5 cq,by simp[R],cU,
      by simp[R,ab],by simp[R,an],by simp[R],by simp[R];omega,by omega,
      by simp[R];rw[cJ];exact df.mpr ⟨k 5,ax,a9⟩,
      λj E=>by simp[R,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,hrhi j E]⟩)
     m ⟨by simp[m,g,R],by simp[m,g,R],by simp[m,g,R],
      by simp[m,g,R,d 4 (by omega)],le_rfl,
      by simp[m,g,R,Nat.sub_self];exact hv0,
      λj E=>by simp[m,g,R,show j≠5 by omega,show j≠3 by omega,show j≠2 by omega,d j (by omega)]⟩
    rcases bD with⟨V,c1,da,⟨dy,dE,_,dC,_,dq,c4⟩⟩
    have dn:V 5=J:=iW (by simpa using dq) cA;have bC:=fM (by decide:5≠1) V;have bm:=a5 4 (R (R V 5 0) 1 (V 5));have cp:=a5 2 (R (R (R V 5 0) 1 (V 5)) 4 0);refine(ai M (ai Q (ai c1 (ai bC (ai bm (ai cp (cB _))))))).imp λT y=>y.trans ?_;simp only[ac,ah];refine⟨by simp[bH,aQ,au,cP,cN,cL,aB,cE,aa],?_⟩;funext j
    by_cases Z:j=0
    . subst Z;simp[R,dy]
    . by_cases al:j=1
      . subst al;simp[R,dn]
      . by_cases ao:j=2
        . subst ao;simp[R,Z,al,d 2 (by omega)]
        . by_cases aG:j=3
          . subst aG;simp[R,Z,al,ao,da,d 3 (by omega)]
          . by_cases aj:j=4
            . subst aj;simp[R,Z,al,ao,aG,d 4 (by omega)]
            . by_cases ar:j=5
              . subst ar;simp[R,Z,al,ao,aG,aj,d 5 (by omega)]
              . simp[R,Z,al,ao,aG,aj,ar,c4 j (by omega),d j (by omega)]
  . intro r d U
    let C:=(cC (r 0)).1;let q:=(cC (r 0)).2;let Y:ℕ->Part ℕ:=λo=>Nat.rec (cf.eval C) (λj b2=>b2.bind λi=>cg.eval (Nat.pair C (Nat.pair j i))) o;have cH:¬(Y q).Dom:=by simpa[Nat.Partrec.Code.eval,Y,C,q] using U
    have M:=fe (by decide:[0,2,3,4,5,6,7,8,9,10,11,12].Nodup) r (d 4 (by omega)) (d 5 (by omega)) (d 6 (by omega)) (d 7 (by omega)) (d 8 (by omega)) (d 9 (by omega)) (d 10 (by omega)) (d 11 (by omega)) (d 12 (by omega));let g:=R (R r 2 C) 3 q
    by_cases bo:(cf.eval C).Dom
    . rcases bE.mp bo with⟨bg,hv0⟩
      have Q:=dA ihf (by decide:2<8) (by decide:5<8) (by decide) g (λj E=>by simp[g,R,show j≠2 by omega,show j≠3 by omega,d j (by omega)]) (by simpa[g,R,C] using hv0);let m:=R g 5 bg
      have bz:∀i (be:i<aQ.length),(aB 3 aQ)[1+i]?=(aN 1 aQ.length 0 aQ)[i]?:=by
       intro i be;simp[aB,show 1+i=i+1 by omega]
      classical
      haveI:DecidablePred (λn=>¬(Y n).Dom):=Classical.decPred _
      have bN:∃o,¬(Y o).Dom:=⟨q,cH⟩;let N:=bv bN;have bq:¬(Y N).Dom:=bJ bN
      have dF:1<=N:=by
       by_contra h;have:N=0:=by omega
       rw[this] at bq;exact bq bo
      have dG:N<=q:=jE bN cH
      have bB:∀o < N,∃ag k,aS (aB 3 aQ) ag ⟨0,m⟩=some ⟨0,k⟩/\k 2=C/\k 3=q-o/\k 4=o/\k 5∈Y o/\(∀j ≥ 6,k j=0):=by
       intro o co
       induction o with
       | zero=>
        exact⟨0,m,rfl,by simp[m,g,R],by simp[m,g,R],
         by simp[m,g,R,d 4 (by omega)],by simpa[m,R,Y] using hv0,
         λj E=>by simp[m,g,R,show j≠5 by omega,show j≠3 by omega,show j≠2 by omega,d j (by omega)]⟩
       | succ o ih=>
        rcases ih (by omega) with⟨ag,k,aP,an,bl,av,ax,D⟩
        have de:(Y (o+1)).Dom:=by
         by_contra bs;exact eV bN (by omega) bs
        rcases bE.mp de with⟨bF,bG⟩
        simp only[Y,df] at bG;rcases bG with⟨a3,aX,a9⟩
        rw[iW aX ax] at a9;rcases cK C (R k 3 (q-(o+1))) o (k 5) bF (by simp[R,an]) (by simp[R,av]) (by simp[R]) (λj E=>by simp[R,show j≠3 by omega,D j E]) a9 with⟨Tb,hTb⟩
        refine⟨ag+(1+Tb),R (R (R k 3 (q-(o+1))) 4 (o+1)) 5 bF,eN cr bz aP (by omega:k 3=(q-(o+1))+1) hTb,by simp[R,an],by simp[R],by simp[R],
         by simp[R];exact df.mpr ⟨k 5,ax,a9⟩,
         λj E=>by simp[R,show j≠5 by omega,show j≠4 by omega,show j≠3 by omega,D j E]⟩
      rcases bB (N-1) (by omega) with⟨ag,k,aP,an,bl,av,ax,D⟩
      have ds:¬(cg.eval (Nat.pair C (Nat.pair (N-1) (k 5)))).Dom:=by
       intro cO;rcases bE.mp cO with⟨bF,bG⟩
       apply bq;rw[show N=(N-1)+1 by omega];exact bE.mpr ⟨bF,df.mpr ⟨k 5,ax,bG⟩⟩
      have dg:fD aQ (R k 3 (q-N)):=by
       let F:=R k 3 (q-N);have cc:=er (a:=4) (b:=5) (dst:=6) (t0:=8) (t1:=9) (t2:=10) (t3:=11) (t4:=12) (t5:=13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) F (by simp[F,R,D 8 (by omega)]) (by simp[F,R,D 9 (by omega)]) (by simp[F,R,D 10 (by omega)]) (by simp[F,R,D 11 (by omega)]);let aI:=R F 6 (Nat.pair (N-1) (k 5))
       have cm:a2 (bS 4 5 6 8 9 10 11 12 13) F aI:=by
        refine cc.imp λT y=>?_;convert y using 2;simp[aI,F,R,av]
       have bQ:=er (a:=2) (b:=6) (dst:=7) (t0:=8) (t1:=9) (t2:=10) (t3:=11) (t4:=12) (t5:=13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) aI (by simp[aI,F,R,D 8 (by omega)]) (by simp[aI,F,R,D 9 (by omega)]) (by simp[aI,F,R,D 10 (by omega)]) (by simp[aI,F,R,D 11 (by omega)]);let bw:=R aI 7 (Nat.pair C (Nat.pair (N-1) (k 5)))
       have bW:a2 (bS 2 6 7 8 9 10 11 12 13) aI bw:=by
        refine bQ.imp λT y=>?_;convert y using 2;simp[bw,aI,F,R,an]
       have b3:=eT ihg (by decide:7<8) (by decide:5<8) (by decide) bw (λj E=>by simp[bw,aI,F,R,show j≠7 by omega,show j≠6 by omega,show j≠3 by omega,D j (by omega)]) (by simpa[bw,R] using ds);exact b9 cm (b9 bW (cZ b3))
      have bU:=fF (λ_ _=>True) m (λ_ _=>trivial) (q-N) k ag aP (by omega:k 3=(q-N)+1) dg;exact b9 M (b9 Q (cZ bU))
    . exact b9 M (cZ
       (eT ihf (by decide:2<8) (by decide:5<8) (by decide) g (λj E=>by simp[g,R,show j≠2 by omega,show j≠3 by omega,d j (by omega)]) (by simpa[g,R,C] using bo)))
 | rfind' cf ihf=>
  let am:=au [
   aW 4 5 9,bx 3 5 9,
   bS 2 5 6 9 10 11 12 13 14,
   cL (bH cf) 6 7 9,
   aa 6,aa 5,
   cs 7 (au [aW 4 1 9,bx 3 1 9]) (au [aa 7,bc 4,bc 8])]
  have bK:∀(k:ℕ->ℕ) (a aH o v:ℕ),k 2=a->k 3=aH->k 4=o->k 5=0->k 6=0->k 7=0->k 8=0->(∀j ≥ 9,k j=0)->v∈cf.eval (Nat.pair a (o+aH))->a2 am k (if v=0 then R k 1 (o+aH) else R (R k 4 (o+1)) 8 1):=by
   intro k a aH o v an bl av ax cv cx dr d aT;have b4:=dD (src:=4) (dst:=5) (tmp:=9) (by decide) (by decide) (by decide) k (d 9 (by omega));let g:=R k 5 o;have ci:=d0 (src:=3) (dst:=5) (tmp:=9) (by decide) (by decide) (by decide) g (by simp[g,R,d 9 (by omega)]);let m:=R g 5 (o+aH);have b7:=er (a:=2) (b:=5) (dst:=6) (t0:=9) (t1:=10) (t2:=11) (t3:=12) (t4:=13) (t5:=14) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m (by simp[m,g,R,d 9 (by omega)]) (by simp[m,g,R,d 10 (by omega)]) (by simp[m,g,R,d 11 (by omega)]) (by simp[m,g,R,d 12 (by omega)]);let H:=R m 6 (Nat.pair a (o+aH));have bT:=dA ihf (by decide:6<9) (by decide:7<9) (by decide) H (λj E=>by simp[H,m,g,R,show j≠6 by omega,show j≠5 by omega,d j (by omega)]) (by simpa[H,R] using aT);let ad:=R H 7 v;have dk:=a5 6 ad;have di:=a5 5 (R ad 6 0);let L:=R (R ad 6 0) 5 0
   have dt:a2 (cs 7 (au [aW 4 1 9,bx 3 1 9]) (au [aa 7,bc 4,bc 8]))
    L (if v=0 then R k 1 (o+aH) else R (R k 4 (o+1)) 8 1):=by
    apply gb (by simp[au,cP,aW,aa])
    by_cases hv0:v=0
    . left;refine⟨by simp[L,ad,R,hv0],?_⟩
      have cM:=dD (src:=4) (dst:=1) (tmp:=9) (by decide) (by decide) (by decide) L (by simp[L,ad,H,m,g,R,d 9 (by omega)]);let aR:=R L 1 o
      have db:a2 (aW 4 1 9) L aR:=cM.imp λT y=>y.trans (by
       simp only[ac,ah,b0];simp[aR,L,ad,H,m,g,R,av])
      have cT:=d0 (src:=3) (dst:=1) (tmp:=9) (by decide) (by decide) (by decide) aR (by simp[aR,L,ad,H,m,g,R,d 9 (by omega)]);refine(ai db (ai cT (cB _))).imp λT y=>y.trans ?_;simp only[ac,ah,hv0,↓reduceIte];refine⟨by simp[au,cP,aW,bx],?_⟩;funext j
      by_cases aK:j=1
      . subst aK;simp[R,aR,L,ad,H,m,g,bl,av]
      . by_cases aV:j=5
        . subst aV;simp[R,aR,L,ad,H,m,g,aK,ax]
        . by_cases a6:j=6
          . subst a6;simp[R,aR,L,ad,aK,aV,cv]
          . by_cases bn:j=7
            . subst bn;simp[R,aR,L,ad,aK,aV,a6,hv0,cx]
            . simp[R,aR,L,ad,H,m,g,aK,aV,a6,bn]
    . right;refine⟨by simp[L,ad,R,hv0],?_⟩
      have dw:=a5 7 L;have dl:=ej 4 (R L 7 0);have dh:=ej 8 (R (R L 7 0) 4 ((R L 7 0) 4+1));refine(ai dw (ai dl (ai dh (cB _)))).imp λT y=>y.trans ?_;simp only[ac,ah,hv0,↓reduceIte];refine⟨by simp[au,cP,aa,bc],?_⟩;funext j
      by_cases bj:j=8
      . subst bj;simp[R,L,ad,H,m,g,dr]
      . by_cases br:j=4
        . subst br;simp[R,L,ad,H,m,g,bj,av]
        . by_cases aV:j=5
          . subst aV;simp[R,L,ad,bj,br,ax]
          . by_cases a6:j=6
            . subst a6;simp[R,L,ad,bj,br,aV,cv]
            . by_cases bn:j=7
              . subst bn;simp[R,bj,br,aV,a6,cx]
              . simp[R,L,ad,H,m,g,bj,br,aV,a6,bn]
   have cj:a2 (aW 4 5 9) k g:=by refine b4.imp λT y=>?_;convert y using 2;simp[g,av]
   have bR:a2 (bx 3 5 9) g m:=by refine ci.imp λT y=>?_;convert y using 2;simp[m,g,R,bl]
   have b6:a2 (bS 2 5 6 9 10 11 12 13 14) m H:=by refine b7.imp λT y=>?_;convert y using 2;simp[H,m,g,R,an]
   exact ai cj (ai bR (ai b6 (ai bT (ai dk (ai di (ai dt (cB _)))))))
  have bz:∀i (be:i<am.length),(aB 8 am)[1+i]?=(aN 1 am.length 0 am)[i]?:=by
   intro i be;simp[aB,show 1+i=i+1 by omega]
  constructor
  . intro r J d I
    let C:=(cC (r 0)).1;let q:=(cC (r 0)).2;change J∈(kZ λn=>(λaH=>decide (aH=0))<$>cf.eval (Nat.pair C (n+q))).map (.+q) at I;rcases (cG _).mp I with⟨o,co,rfl⟩
    rcases jG.mp co with⟨ab,hprev⟩
    rcases (cG _).mp ab with⟨bg,hv0,du⟩
    have cX:bg=0:=of_decide_eq_true du;subst cX;have M:=fe (by decide:[0,2,3,4,5,6,7,8,9,10,11,12].Nodup) r (d 4 (by omega)) (d 5 (by omega)) (d 6 (by omega)) (d 7 (by omega)) (d 8 (by omega)) (d 9 (by omega)) (d 10 (by omega)) (d 11 (by omega)) (d 12 (by omega));let g:=R (R r 2 C) 3 q;have Q:=ej 8 g;let m:=R g 8 1
    have bB:∀j ≤ o,∃ag k,aS (aB 8 am) ag ⟨0,m⟩=some ⟨0,k⟩/\k 0=r 0/\k 2=C/\k 3=q/\k 4=j/\k 5=0/\k 6=0/\k 7=0/\k 8=1/\(∀w ≥ 9,k w=0):=by
     intro j E;induction j with
     | zero=>
      exact⟨0,m,rfl,by simp[m,g,R],by simp[m,g,R],by simp[m,g,R],
       by simp[m,g,R,d 4 (by omega)],by simp[m,g,R,d 5 (by omega)],
       by simp[m,g,R,d 6 (by omega)],by simp[m,g,R,d 7 (by omega)],
       by simp[m,g,R],λw ae=>by simp[m,g,R,show w≠8 by omega,show w≠3 by omega,show w≠2 by omega,d w (by omega)]⟩
     | succ j ih=>
      rcases ih (by omega) with⟨ag,k,aP,bV,az,aC,bb,aF,aA,aD,aY,D⟩
      have cS:=hprev (show j<o by omega);rcases (cG _).mp cS with⟨ba,a7,dd⟩
      have cl:ba≠0:=of_decide_eq_false dd;rcases bK (R k 8 0) C q j ba (by simp[R,az]) (by simp[R,aC]) (by simp[R,bb]) (by simp[R,aF]) (by simp[R,aA]) (by simp[R,aD]) (by simp[R]) (λw ae=>by simp[R,show w≠8 by omega,D w ae]) a7 with⟨Tb,hTb⟩
      rw[af cl] at hTb
      refine⟨ag+(1+Tb),R (R (R k 8 0) 4 (j+1)) 8 1,eN (by simp[am,au,cP,aW,aa]) bz aP aY hTb,by simp[R,bV],by simp[R,az],by simp[R,aC],by simp[R],
       by simp[R,aF],by simp[R,aA],by simp[R,aD],by simp[R],
       λw ae=>by simp[R,show w≠8 by omega,show w≠4 by omega,D w ae]⟩
    rcases bB o le_rfl with⟨ag,k,aP,bV,az,aC,bb,aF,aA,aD,aY,D⟩
    rcases bK (R k 8 0) C q o 0 (by simp[R,az]) (by simp[R,aC]) (by simp[R,bb]) (by simp[R,aF]) (by simp[R,aA]) (by simp[R,aD]) (by simp[R]) (λw ae=>by simp[R,show w≠8 by omega,D w ae]) hv0 with⟨Tb,hTb⟩
    rw[ay rfl] at hTb;let V:=R (R k 8 0) 1 (o+q)
    have bD:a2 (aB 8 am) m V:=by
     refine⟨ag+(1+Tb)+1,?_⟩;rw[b1,eN (by simp[am,au,cP,aW,aa]) bz aP aY hTb,aL];simp[aS,bA,aB,V,R,aN];omega
    have bC:=a5 4 V;have bm:=a5 3 (R V 4 0);have cp:=a5 2 (R (R V 4 0) 3 0)
    have bP:a2 (bc 8) g m:=Q.imp λT y=>y.trans (by
     simp only[ac,ah];refine⟨by simp[bc],?_⟩;simp[m,g,R,d 8 (by omega)])
    refine(ai M (ai bP (ai bD (ai bC (ai bm (ai cp (cB _))))))).imp λT y=>y.trans ?_;simp only[ac,ah];refine⟨by simp[bH,am,au,cP,cN,bc,aB,aa],?_⟩;funext j
    by_cases Z:j=0
    . subst Z;simp[R,V,bV]
    . by_cases al:j=1
      . subst al;simp[R,V]
      . by_cases ao:j=2
        . subst ao;simp[R,Z,al,d 2 (by omega)]
        . by_cases aG:j=3
          . subst aG;simp[R,Z,al,ao,d 3 (by omega)]
          . by_cases aj:j=4
            . subst aj;simp[R,Z,al,ao,aG,d 4 (by omega)]
            . by_cases ar:j=5
              . subst ar;simp[R,V,Z,al,ao,aG,aj,aF,d 5 (by omega)]
              . by_cases a4:j=6
                . subst a4;simp[R,V,Z,al,ao,aG,aj,ar,aA,d 6 (by omega)]
                . by_cases bi:j=7
                  . subst bi;simp[R,V,Z,al,ao,aG,aj,ar,a4,aD,d 7 (by omega)]
                  . by_cases cy:j=8
                    . subst cy;simp[R,V,Z,al,ao,aG,aj,ar,a4,bi,d 8 (by omega)]
                    . simp[R,V,Z,al,ao,aG,aj,ar,a4,bi,cy,D j (by omega),d j (by omega)]
  . intro r d U
    let C:=(cC (r 0)).1;let q:=(cC (r 0)).2;change¬((kZ λn=>(λaH=>decide (aH=0))<$>cf.eval (Nat.pair C (n+q))).map (.+q)).Dom at U;have M:=fe (by decide:[0,2,3,4,5,6,7,8,9,10,11,12].Nodup) r (d 4 (by omega)) (d 5 (by omega)) (d 6 (by omega)) (d 7 (by omega)) (d 8 (by omega)) (d 9 (by omega)) (d 10 (by omega)) (d 11 (by omega)) (d 12 (by omega));let g:=R (R r 2 C) 3 q;have Q:=ej 8 g;let m:=R g 8 1
    have bP:a2 (bc 8) g m:=Q.imp λT y=>y.trans (by
     simp only[ac,ah];refine⟨by simp[bc],?_⟩;simp[m,g,R,d 8 (by omega)])
    by_cases bf:∀o,(cf.eval (Nat.pair C (o+q))).Dom
    .
     have dp:∀o,∃v≠0,v∈cf.eval (Nat.pair C (o+q)):=by
      intro o;by_contra dv
      classical
      have aZ:∃j,0∈cf.eval (Nat.pair C (j+q)):=by
       rcases bE.mp (bf o) with⟨bh,cw⟩
       by_cases ab:bh=0
       . exact⟨o,ab ▸ cw⟩
       . exact absurd ⟨bh,ab,cw⟩ dv
      let Z:=bv aZ;have dc:=bJ aZ
      exact U (bE.mpr ⟨Z+q,(cG _).mpr ⟨Z,jG.mpr ⟨(cG _).mpr ⟨0,dc,by decide⟩,λ{i} be=>by
        rcases bE.mp (bf i) with⟨a3,aX⟩
        have ca:a3≠0:=λab=>eV aZ be (ab ▸ aX);exact(cG _).mpr ⟨a3,aX,decide_eq_false ca⟩⟩,rfl⟩⟩)
     let cd:(ℕ->ℕ)->Prop:=λk=>
      k 2=C/\k 3=q/\k 5=0/\k 6=0/\k 7=0/\k 8=1/\(∀w ≥ 9,k w=0)
     have bD:=hs (r:=8) (B:=am) (by simp[am,au,cP,aW,aa]) cd (λk ⟨az,aC,aF,aA,aD,aY,D⟩=>by
      rcases dp (k 4) with⟨v,c5,aT⟩
      rcases bK (R k 8 0) C q (k 4) v (by simp[R,az]) (by simp[R,aC]) (by simp[R]) (by simp[R,aF]) (by simp[R,aA]) (by simp[R,aD]) (by simp[R]) (λw ae=>by simp[R,show w≠8 by omega,D w ae]) aT with hTb
      rw[af c5] at hTb
      exact⟨0,R (R (R k 8 0) 4 (k 4+1)) 8 1,aY,hTb,by simp[R,az],by simp[R,aC],by simp[R,aF],by simp[R,aA],
       by simp[R,aD],by simp[R],λw ae=>by simp[R,show w≠8 by omega,show w≠4 by omega,D w ae]⟩)
      m ⟨by simp[m,g,R],by simp[m,g,R],by simp[m,g,R,d 5 (by omega)],
       by simp[m,g,R,d 6 (by omega)],by simp[m,g,R,d 7 (by omega)],
       by simp[m,g,R],λw ae=>by simp[m,g,R,show w≠8 by omega,show w≠3 by omega,show w≠2 by omega,d w (by omega)]⟩
     exact b9 M (b9 bP (cZ bD))
    .
     classical
     push Not at bf
     let N:=bv bf;have bq:¬(cf.eval (Nat.pair C (N+q))).Dom:=bJ bf
     have hprev:∀j < N,∃v≠0,v∈cf.eval (Nat.pair C (j+q)):=by
      intro j E
      have c9:(cf.eval (Nat.pair C (j+q))).Dom:=by
       by_contra bs;exact eV bf E bs
      rcases bE.mp c9 with⟨ba,a7⟩
      by_cases ab:ba=0
      .
       have aZ:∃i,0∈cf.eval (Nat.pair C (i+q)):=⟨j,ab ▸ a7⟩;let ck:=bv aZ;have dH:ck<=j:=jE aZ (ab ▸ a7)
       exact absurd (bE.mpr ⟨ck+q,(cG _).mpr ⟨ck,jG.mpr ⟨(cG _).mpr ⟨0,bJ aZ,by decide⟩,λ{i} be=>by
         have cV:(cf.eval (Nat.pair C (i+q))).Dom:=by
          by_contra bs;exact eV bf (by omega) bs
         rcases bE.mp cV with⟨a3,aX⟩
         have ca:a3≠0:=λc0=>eV aZ be (c0 ▸ aX);exact(cG _).mpr ⟨a3,aX,decide_eq_false ca⟩⟩,rfl⟩⟩) U
      . exact⟨ba,ab,a7⟩
     have bB:∀j ≤ N,∃ag k,aS (aB 8 am) ag ⟨0,m⟩=some ⟨0,k⟩/\k 2=C/\k 3=q/\k 4=j/\k 5=0/\k 6=0/\k 7=0/\k 8=1/\(∀w ≥ 9,k w=0):=by
      intro j E;induction j with
      | zero=>
       exact⟨0,m,rfl,by simp[m,g,R],by simp[m,g,R],
        by simp[m,g,R,d 4 (by omega)],by simp[m,g,R,d 5 (by omega)],
        by simp[m,g,R,d 6 (by omega)],by simp[m,g,R,d 7 (by omega)],
        by simp[m,g,R],λw ae=>by simp[m,g,R,show w≠8 by omega,show w≠3 by omega,show w≠2 by omega,d w (by omega)]⟩
      | succ j ih=>
       rcases ih (by omega) with⟨ag,k,aP,az,aC,bb,aF,aA,aD,aY,D⟩
       rcases hprev j (by omega) with⟨ba,cl,a7⟩
       rcases bK (R k 8 0) C q j ba (by simp[R,az]) (by simp[R,aC]) (by simp[R,bb]) (by simp[R,aF]) (by simp[R,aA]) (by simp[R,aD]) (by simp[R]) (λw ae=>by simp[R,show w≠8 by omega,D w ae]) a7 with⟨Tb,hTb⟩
       rw[af cl] at hTb
       refine⟨ag+(1+Tb),R (R (R k 8 0) 4 (j+1)) 8 1,eN (by simp[am,au,cP,aW,aa]) bz aP aY hTb,by simp[R,az],by simp[R,aC],by simp[R],
        by simp[R,aF],by simp[R,aA],by simp[R,aD],by simp[R],
        λw ae=>by simp[R,show w≠8 by omega,show w≠4 by omega,D w ae]⟩
     rcases bB N le_rfl with⟨ag,k,aP,az,aC,bb,aF,aA,aD,aY,D⟩
     have c2:fD am (R k 8 0):=by
      let F:=R k 8 0;have b4:=dD (src:=4) (dst:=5) (tmp:=9) (by decide) (by decide) (by decide) F (by simp[F,R,D 9 (by omega)]);let ap:=R F 5 N;have cj:a2 (aW 4 5 9) F ap:=by refine b4.imp λT y=>?_;convert y using 2;simp[ap,F,R,bb]
      have ci:=d0 (src:=3) (dst:=5) (tmp:=9) (by decide) (by decide) (by decide) ap (by simp[ap,F,R,D 9 (by omega)]);let aJ:=R ap 5 (N+q);have bR:a2 (bx 3 5 9) ap aJ:=by refine ci.imp λT y=>?_;convert y using 2;simp[aJ,ap,F,R,aC]
      have b7:=er (a:=2) (b:=5) (dst:=6) (t0:=9) (t1:=10) (t2:=11) (t3:=12) (t4:=13) (t5:=14) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) aJ (by simp[aJ,ap,F,R,D 9 (by omega)]) (by simp[aJ,ap,F,R,D 10 (by omega)]) (by simp[aJ,ap,F,R,D 11 (by omega)]) (by simp[aJ,ap,F,R,D 12 (by omega)]);let bk:=R aJ 6 (Nat.pair C (N+q));have b6:a2 (bS 2 5 6 9 10 11 12 13 14) aJ bk:=by refine b7.imp λT y=>?_;convert y using 2;simp[bk,aJ,ap,F,R,az]
      have bT:=eT ihf (by decide:6<9) (by decide:7<9) (by decide) bk (λw ae=>by simp[bk,aJ,ap,F,R,show w≠6 by omega,show w≠5 by omega,show w≠8 by omega,D w ae]) (by simpa[bk,R] using bq);exact b9 cj (b9 bR (b9 b6 (cZ bT)))
     have bU:=fF (λ_ _=>True) m (λ_ _=>trivial) 0 k ag aP aY c2;exact b9 M (b9 bP (cZ bU))
lemma ii (c:Nat.Partrec.Code):jr (cU c) ↔ (c.eval 0).Dom:=by
 have o:=h9 c;have L:=gz c;constructor
 . intro⟨T,y,J,d⟩
   by_contra w;have F:=o.2 (λ_=>0) (λ_ _=>rfl) w;rcases F T with⟨k,E,g⟩
   have D:aS (cU c) T ⟨0,λ_=>0⟩=some k:=by
    have:cU c=cP (bH c) [.halt]:=by
     simp[cU,cP,di]
    rw[this];exact fc E
   have C:y=k:=Option.some.inj (J.symm.trans D);rw[C] at d;have m:=L ((bH c)[k.pc]'g) (a7 g);rw[cU,List.getElem?_append_left g,List.getElem?_eq_getElem g] at d;simp only[ac] at d;rw[d] at m;exact m
 . intro I
   rcases bE.mp I with⟨q,M⟩
   rcases o.1 (λ_=>0) q (λ_ _=>rfl) M with⟨T,H⟩
   refine⟨T,⟨(bH c).length,R (R (λ_=>0) 1 q) 0 0⟩,?_,?_⟩
   . have:cU c=cP (bH c) [.halt]:=by simp[cU,cP,di]
     rw[this];exact fc H
   . simp[cU]
end bL
lemma iz:G (λn:ℕ=>(n:ℤ)):=by
 have d:∀n:ℕ,aA (Int.ofNat n)=2*n:=λn=>by
  change Function.uncurry gB (Sum.elim (Prod.mk false) (Prod.mk true) (Sum.inl n))=2*n;simp[Function.uncurry,gB]
 exact cV.1 ((aP.comp (o 2) es).of_eq λn=>(d n).symm)
lemma fN:G (Neg.neg:ℤ->ℤ):=by
 have y:∀n:ℕ,(2*n).div2=n:=λn=>by rw[is];omega
 have D:∀n:ℕ,(2*n+1).div2=n:=λn=>by rw[is];omega
 have C:∀n:ℕ,(2*n).bodd=false:=λn=>by simp[it]
 have w:∀n:ℕ,(2*n+1).bodd=true:=λn=>by simp[kO,it]
 have g:∀n:ℕ,aA (Int.ofNat n)=2*n:=λn=>by
  change Function.uncurry gB (Sum.elim (Prod.mk false) (Prod.mk true) (Sum.inl n))=2*n;simp[Function.uncurry,gB]
 have k:∀n:ℕ,aA (dY n)=2*n+1:=λn=>by
  change Function.uncurry gB (Sum.elim (Prod.mk false) (Prod.mk true) (Sum.inr n))=2*n+1;simp[Function.uncurry,gB]
 let d:ℕ->ℕ:=λn=>
  if n=0 then 0
  else if n.bodd then 2*(n.div2+1)
  else 2*(n.div2-1)+1
 have q:G d:=b3 (b2.comp es (o 0)) (o 0) (b3 (b2.comp il (o true)) (aP.comp (o 2) (bn.comp gN)) (bn.comp (aP.comp (o 2) (gd.comp gN (o 1)))));refine cV.1 ((q.comp b6).of_eq λa=>?_)
 cases a with
 | ofNat m=>
  cases m with
  | zero=>simp[d,show aA (0:ℤ)=0 from g 0]
  | succ m=>
   simp only[d,g,C,y,show 2*(m+1)≠0 by omega,aK,↓reduceIte];rw[show -(Int.ofNat (m+1))=dY m by change -((m+1:ℕ):ℤ)=-(m+1:ℤ);omega,k];congr 1
 | negSucc m=>
  simp only[d,k,w,D,show 2*m+1≠0 by omega,↓reduceIte];rw[show -(dY m)=Int.ofNat (m+1) by change -(-(m+1:ℤ))=(m+1:ℤ);omega,g]
lemma i7:Primrec₂ ((.-·):ℤ->ℤ->ℤ):=(ax.fL.comp D (fN.comp y)).of_eq λ⟨a,b⟩=>by
  exact(sub_eq_add_neg a b).symm
lemma fG {α:Type} [Primcodable α]:
 G (λd:ak α=>d.zipIdx):=by
 let I:α->ak (α×ℕ)×ℕ->ak (α×ℕ)×ℕ:=λa p=>(p.1++[(a,p.2)],p.2+1);have w:G λq:α×(ak (α×ℕ)×ℕ)=>(q.2.1++[(q.1,q.2.2)],q.2.2+1):=E (cd.comp (D.comp y) (F.comp (E D (y.comp y)) (o []))) (bn.comp (y.comp y))
 have H:G λd:ak α=>
  (d.foldl (λp a=>(p.1++[(a,p.2)],p.2+1)) (([]:ak (α×ℕ)),0)).1:=
  D.comp (b7 es (o (([]:ak (α×ℕ)),0)) (w.comp (E (y.comp y) (D.comp y))).to₂)
 refine H.of_eq λd=>?_
 have C:∀(k:ak α) (m:ak (α×ℕ)) (g:ℕ),(k.foldl (λp a=>(p.1++[(a,p.2)],p.2+1)) (m,g)).1=m++k.zipIdx g:=by
  intro k;induction k with
  | nil=>intro m g;simp
  | cons a t ih=>
   intro m g;simp only[e6,iH,ih,cJ,List.singleton_append]
 simpa using C d [] 0
lemma dO {α β:Type} [Primcodable α] [Primcodable β]
 {m:α->ak β} {P:α->β->Bool}
 (hL:G m) (C:Primrec₂ P):
 G λa=>(m a).filter (P a):=by
 have q:G λd:α×ak β×β=>
  if P d.1 d.2.2 then d.2.1++[d.2.2] else d.2.1:=
  b3 (b2.comp (C.comp D (y.comp y)) (o true)) (cd.comp (D.comp y) (F.comp (y.comp y) (o []))) (D.comp y)
 refine(b7 hL (o ([]:ak β)) q.to₂).of_eq λa=>?_
 have w:∀(g k:ak β),g.foldl (λr x=>if P a x then r++[x] else r) k=k++g.filter (P a):=by
  intro g;induction g with
  | nil=>intro k;simp
  | cons x t ih=>
   intro k;simp only[e6,fv]
   cases P a x<;>simp[ih,cJ]
 simpa using w (m a) []
lemma cO {α β γ:Type} [Primcodable α] [Primcodable β] [Primcodable γ]
 {m:α->ak β} {f:α->β->ak γ}
 (hL:G m) (C:Primrec₂ f):
 G λa=>(m a).flatMap (f a):=by
 have q:G λk:α×ak γ×β=>k.2.1++f k.1 k.2.2:=cd.comp (D.comp y) (C.comp D (y.comp y));refine(b7 hL (o ([]:ak γ)) q.to₂).of_eq λa=>?_
 have w:∀(d:ak β) (g:ak γ),d.foldl (λr x=>r++f a x) g=g++d.flatMap (f a):=by
  intro d;induction d with
  | nil=>intro g;simp
  | cons x t ih=>intro g;simp[e6,List.flatMap_cons,ih,cJ]
 simpa using w (m a) []
lemma kd {α β:Type} [Primcodable α] [Primcodable β]
 {d:α->ak β} (hL:G d):G λa=>(d a).length:=
 cp.comp hL
namespace hA
def dE (d:ed):ak ℕ:=[d.src,d.dst,d.depP,aA d.relP,d.depQ,aA d.relQ,aA d.dz,aA d.uIdx,aA d.uDelta,aA d.wordStart,aA d.wordUp,aA d.isWait]
def hI (x:ℕ):ℤ:=(cq (α:=ℤ) x).getD 0
def gQ (x:ℕ):Option ℕ:=(cq (α:=Option ℕ) x).getD none
def fl:ak ℕ->Option ed
 | [a,b,c,d,e,f,g,h,i,j,k,l]=>
  if d<2/\f<2/\j<2/\l<2 then
   some (GEdge.mk a b c (decide (d=1)) e (decide (f=1)) (hI g) (gQ h) (hI i) (decide (j=1)) (gQ k) (decide (l=1)))
  else none
 | _=>none
lemma iA (z:ℤ):hI (aA z)=z:=Equiv.symm_apply_apply kj z
lemma iB (d:Option ℕ):gQ (aA d)=d:=by
 simp[gQ]
lemma g9 (m:ed):fl (dE m)=some m:=by
 cases m with
 | mk a b c d e f m h i j k l=>
  have g:∀x:Bool,aA x<2/\decide (aA x=1)=x:=by
   intro x;cases x<;>decide
  simp[dE,fl,(g d).1,(g d).2,(g f).1,(g f).2,(g j).1,(g j).2,(g l).1,(g l).2,iA,iB]
instance:Encodable ed where
 encode g:=aA (dE g)
 decode n:=(cq (α:=ak ℕ) n).bind fl
 encodek g:=by simp[g9]
lemma hJ:PrimrecPred λd:ak ℕ=>
 d.length=12/\d.getD 3 2<2/\d.getD 5 2<2/\d.getD 9 2<2/\d.getD 11 2<2:=by
 have m:∀g:ℕ,G λd:ak ℕ=>d.getD g 2:=λg=>
  (dG (Primrec.list_getElem?.comp es (o g)) (o 2) (y.to₂)).of_eq λd=>by
    rw[List.getD_eq_getElem?_getD];cases h:d[g]?<;>simp[h]
 have k:∀g:ℕ,PrimrecPred λd:ak ℕ=>d.getD g 2<2:=λg=>
  PrimrecRel.comp ha (m g) (o 2)
 have q:PrimrecPred λd:ak ℕ=>d.length=12:=PrimrecRel.comp b2 cp (o 12);exact q.and ((k 3).and ((k 5).and ((k 9).and (k 11))))
instance:Primcodable ed where
 prim:=by
  have hL:G λn:ℕ=>@cq (ak ℕ) _ n:=kl
  have hval:G λL:ak ℕ=>
   if L.length=12/\L.getD 3 2<2/\L.getD 5 2<2/\L.getD 9 2<2/\L.getD 11 2<2
   then aA L+1 else 0:=
   b3 hJ (bn.comp b6) (o 0)
  have hval':G λn:ℕ=>
   match @cq (ak ℕ) _ n with
   | none=>0
   | some L=>if L.length=12/\L.getD 3 2<2/\L.getD 5 2<2/\L.getD 9 2<2/\L.getD 11 2<2
    then aA L+1 else 0:=
   (dG hL (o 0) (hval.comp y).to₂).of_eq λn=>by
    cases @cq (ak ℕ) _ n<;>rfl
  refine kf.1 (hval'.of_eq λn=>?_);change _=aA ((@cq (ak ℕ) _ n).bind fl)
  cases h:@cq (ak ℕ) _ n with
  | none=>rfl
  | some L=>
   have hre:∀(l:ak ℕ),l=L->(if l.length=12/\l.getD 3 2<2/\l.getD 5 2<2/\l.getD 9 2<2/\l.getD 11 2<2 then aA l+1 else 0)=aA (fl l):=by
    intro l _
    match l with
    | [a,b,c,d,e,f,g,h,i,j,k,l]=>
     simp only[el,he,b0,List.getD_cons_zero,List.getD_cons_succ,fl];split_ifs with hv
     . rcases hv with⟨hd,hf,hj,hl⟩
       change aA _+1=aA (dE _)+1;congr 2
       have hbe:∀x:ℕ,x<2->aA (decide (x=1))=x:=by
        intro x hx;interval_cases x<;>decide
       have hie:∀x:ℕ,aA (hI x)=x:=λx=>
        Equiv.apply_symm_apply kj x
       have hoe:∀x:ℕ,aA (gQ x)=x:=λx=>by
        cases x with
        | zero=>rfl
        | succ m=>rfl
       simp[dE,hbe d hd,hbe f hf,hbe j hj,hbe l hl,hie,hoe]
     . rfl
    |[]|[_]|[_,_]|[_,_,_]|[_,_,_,_]|[_,_,_,_,_]|[_,_,_,_,_,_]
    |[_,_,_,_,_,_,_]|[_,_,_,_,_,_,_,_]|[_,_,_,_,_,_,_,_,_]
    | [_,_,_,_,_,_,_,_,_,_]|[_,_,_,_,_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_::_::_::_::_=>
     simp[fl]
   exact hre L rfl
lemma hR:G dE:=cV.1 ((@b6 ed _).of_eq λ_=>rfl)
lemma en {α:Type} [Primcodable α]
 {src dst depP depQ:α->ℕ} {relP relQ wordStart isWait:α->Bool}
 {dz uDelta:α->ℤ} {uIdx wordUp:α->Option ℕ}
 (H:G src) (m:G dst) (q:G depP) (g:G relP)
 (L:G depQ) (y:G relQ) (C:G dz) (w:G uIdx)
 (D:G uDelta) (k:G wordStart) (I:G wordUp) (J:G isWait):
 G λa=>GEdge.mk (src a) (dst a) (depP a) (relP a) (depQ a) (relQ a) (dz a) (uIdx a) (uDelta a) (wordStart a) (wordUp a) (isWait a):=by
 have d:∀{f:α->ℕ} {t:α->ak ℕ},G f->G t->G λa=>f a :: t a:=λM E=>F.comp M E;have hL:G λa=>dE (GEdge.mk (src a) (dst a) (depP a) (relP a) (depQ a) (relQ a) (dz a) (uIdx a) (uDelta a) (wordStart a) (wordUp a) (isWait a)):=d H (d m (d q (d (b6.comp g) (d L (d (b6.comp y) (d (b6.comp C) (d (b6.comp w) (d (b6.comp D) (d (b6.comp k) (d (b6.comp I) (d (b6.comp J) (o []))))))))))));exact cV.1 ((@b6 (ak ℕ) _).comp hL)
lemma ds (d:ℕ):G λg:ed=>(dE g).getD d 0:=((dG (Primrec.list_getElem?.comp hR (o d)) (o 0) (y.to₂)).of_eq λg=>by
   rw[List.getD_eq_getElem?_getD];cases (dE g)[d]?<;>rfl)
lemma co:
 G GEdge.src/\G GEdge.dst/\G GEdge.depP/\G GEdge.relP/\
 G GEdge.depQ/\G GEdge.relQ/\G GEdge.dz/\G GEdge.uIdx/\
 G GEdge.uDelta/\G GEdge.wordStart/\G GEdge.wordUp/\G GEdge.isWait:=by
 have m:∀d (f:ed->Bool),(∀g,(dE g).getD d 0=aA (f g))->G f:=λd f k=>cV.1 ((ds d).of_eq k);have q:∀d (f:ed->ℤ),(∀g,(dE g).getD d 0=aA (f g))->G f:=λd f k=>cV.1 ((ds d).of_eq k);have o:∀d (f:ed->Option ℕ),(∀g,(dE g).getD d 0=aA (f g))->G f:=λd f k=>cV.1 ((ds d).of_eq k);exact⟨(ds 0).of_eq λ_=>rfl,(ds 1).of_eq λ_=>rfl,(ds 2).of_eq λ_=>rfl,m 3 _ λ_=>rfl,(ds 4).of_eq λ_=>rfl,m 5 _ λ_=>rfl,q 6 _ λ_=>rfl,o 7 _ λ_=>rfl,q 8 _ λ_=>rfl,m 9 _ λ_=>rfl,o 10 _ λ_=>rfl,m 11 _ λ_=>rfl⟩
lemma gR (d:Bool):G λg:ℕ=>bV g d:=by
 have k:G λp:ℕ×ℕ=>aZ p.1 d p.2:=by
  cases d
  . exact(I.comp (o 18) (aP.comp (o 2) y)).of_eq λp=>by simp[aZ]
  . exact(I.comp
     (I.comp (o 18) (aP.comp (o 2) D))
     (aP.comp (o 2) y)).of_eq λp=>by simp[aZ]
 have m:G λp:ℕ×ℕ=>a6 p.1 d p.2:=bn.comp k;have N:G λg:ℕ=>aZ g d 0:=k.comp (E es (o 0));have M:=en (o (ab (!d) 3)) N (o 0) (o false) (o 0) (o false) (o 0) (o none) (o 0) (o true) (o none) (o false);have H:=en k k (o 0) (o false) (o 0) (o false) (o 0) (gj.comp y) (o 1) (o false) (gj.comp y) (o false);have L:=en k m (o 0) (o false) (o 0) (o false) (o 0) (o none) (o 0) (o false) (o none) (o false);have C:=en m m (o 0) (o false) (o 0) (o false) (o 0) (gj.comp y) (o (-1)) (o false) (o none) (o false);have R:=en m (k.comp (E D (bn.comp y))) (o 0) (o false) (o 0) (o false) (o 0) (o none) (o 0) (o false) (o none) (o false);have J:=en m (o (aJ d)) (o 0) (o d) (o 0) (o (!d)) (o 0) (o none) (o 0) (o false) (o none) (o false);have q:=b3 (ha.comp (bn.comp y) D) R J
 have Q:Primrec₂ λg i=>
  [{U (aZ g d i) (aZ g d i) with uIdx:=some i,uDelta:=1,wordUp:=some i},U (aZ g d i) (a6 g d i),{U (a6 g d i) (a6 g d i) with uIdx:=some i,uDelta:=-1},if i+1<g then U (a6 g d i) (aZ g d (i+1)) else if d then {U (a6 g d i) (aJ d) with relP:=true} else {U (a6 g d i) (aJ d) with relQ:=true}]:=
  (F.comp H (F.comp L (F.comp C (F.comp q (o []))))).of_eq λ⟨g,i⟩=>by
   cases d<;>by_cases h:i+1<g<;>simp[h,U]
 have w:=cO br Q;exact(F.comp M (cd.comp w (o [U (aJ d) (aJ d),if d then {U (aJ d) 0 with relQ:=true} else {U (aJ d) 0 with relP:=true}]))).of_eq λg=>rfl
lemma ij:G J:=by
 have k:=gR false;have d:=gR true
 have g:G λ_:ℕ=>
  [{U 0 0 with isWait:=true},{U 0 1 with depP:=6},U 1 2,U 2 3,U 3 4,{U 4 5 with depP:=7},U 5 6,U 6 7,{U 7 (ab false 0) with depP:=8}]++b8 false++b8 true:=o _
 exact cd.comp (cd.comp g k) d
lemma bZ {α:Type} [Primcodable α]
 {m:α->ℕ} {a b:α->ak (ℕ×ℤ)} {h:α->ℤ}
 (C:G m) (L:G a) (F:G b) (I:G h):
 G λx=>bN (m x) (a x) (b x) (h x):=by
 have q:∀(g:α->ak (ℕ×ℤ)),G g->G λx=>(Z (m x)).map λj=>((g x).filter λp=>p.1=j).foldl (λd p=>d+p.2) 0:=by
  intro g H
  have M:Primrec₂ λ(x:α) (j:ℕ)=>
   (g x).foldl (λd p=>if p.1=j then d+p.2 else d) (0:ℤ):=
   b7 (H.comp D) (o (0:ℤ)) (b3 (b2.comp (D.comp (y.comp y)) (y.comp D)) (ax.fL.comp (D.comp y) (y.comp (y.comp y))) (D.comp y)).to₂
  refine bD (br.comp C) (Primrec.of_eq M (λp:α×ℕ=>?_));rcases p with⟨x,j⟩
  have w:∀(k:ak (ℕ×ℤ)) (d:ℤ),k.foldl (λr p=>if p.1=j then r+p.2 else r) d=(k.filter λp=>decide (p.1=j)).foldl (λr p=>r+p.2) d:=by
   intro k;induction k with
   | nil=>intro _;rfl
   | cons p t ih=>intro d;simp only[e6,fv];by_cases J:p.1=j<;>simp[J,ih]
  exact w (g x) 0
 exact E (q a L) (E (q b F) I)
lemma dF {α:Type} [Primcodable α]
 {g:α->ℕ} {a b:α->ak (ℕ×ℤ)} {h:α->ℤ}
 (k:G g) (q:G a) (w:G b) (m:G h):
 G λx=>bW (g x) (a x) (b x) (h x):=by
 have d:G λC:ak (ℕ×ℤ)=>C.map λp=>(p.1,-p.2):=bD es (E (D.comp y) (fN.comp (y.comp y))).to₂;exact F.comp (bZ k q w m) (F.comp (bZ k (d.comp q) (d.comp w) (fN.comp m)) (o []))
lemma gD:Primrec₂ ae:=(jP.comp (Primrec.list_getElem?.comp (y.comp D) y) (o ((0:ℤ),(0:ℤ)))).of_eq λ⟨e,i⟩=>by simp[ae,List.getD_eq_getElem?_getD]
lemma iC:G N:=by
 have C:G λS:X=>S.1:=D;have ai:G λS:X=>S.2.length:=cp.comp y;have aA:G λS:X=>J S.1:=ij.comp C;have al:G λS:X=>(J S.1).length:=cp.comp aA;have g:G λS:X=>S.1+S.2.length+11+(J S.1).length:=I.comp (I.comp (I.comp C ai) (o 11)) al;have H:G λS:X=>(J S.1).zipIdx:=fG.comp aA
 have w:∀{α:Type} [Primcodable α] {S:α->X} {e:α->ℕ},G S->G e->G λa=>a0 (S a).1 (S a).2.length (e a):=λaC bf=>
  I.comp (I.comp (I.comp (C.comp aC) (ai.comp aC)) (o 11)) bf
 have d:G λS:X=>S.1+S.2.length:=I.comp C ai;have hsrc:=co.1;have a1:=co.2.1;have aI:=co.2.2.1;have hrelP:=co.2.2.2.1;have aN:=co.2.2.2.2.1;have hrelQ:=co.2.2.2.2.2.1;have a4:=co.2.2.2.2.2.2.1;have ba:=co.2.2.2.2.2.2.2.1;have a5:=co.2.2.2.2.2.2.2.2.1;have bx:=co.2.2.2.2.2.2.2.2.2.1;have bC:=co.2.2.2.2.2.2.2.2.2.2.1
 have m:∀{α:Type} [Primcodable α] {v:α->ℕ} {c:α->ℤ},G v->G c->G λa=>[(v a,c a)]:=λaW aQ=>
  F.comp (E aW aQ) (o [])
 have M:∀{α:Type} [Primcodable α] {ax ao:α->ℕ} {aB av:α->ℤ},G ax->G aB->G ao->G av->G λa=>[(ax a,aB a),(ao a,av a)]:=λbl aX aJ aG=>F.comp (E bl aX) (m aJ aG);have aU:=cO (br.comp al) (F.comp (bZ (g.comp D) (m (w D y) (o 1)) (o []) (o 0)) (F.comp (bZ (g.comp D) (o []) (m (w D y) (o 1)) (o 0)) (o []))).to₂;have ar:G λS:X=>(Z (J S.1).length).map λe=>(a0 S.1 S.2.length e,(1:ℤ)):=bD (br.comp al) (E (w D y) (o (1:ℤ))).to₂;have aF:=cd.comp (dF g ar (o []) (o 1)) (dF g (o []) ar (o 1))
 have aZ:Primrec₂ λ(S:X) (v:ℕ)=>
  ((J S.1).zipIdx.filter λp=>decide (p.1.dst=v)).map λp=>(a0 S.1 S.2.length p.2,(1:ℤ)):=
  bD (dO (H.comp D) (gA.comp (a1.comp (D.comp y)) (y.comp D)).to₂) (E (w (D.comp D) (y.comp y)) (o (1:ℤ))).to₂
 have aV:Primrec₂ λ(S:X) (v:ℕ)=>
  ((J S.1).zipIdx.filter λp=>decide (p.1.src=v)).map λp=>(a0 S.1 S.2.length p.2,(-1:ℤ)):=
  bD (dO (H.comp D) (gA.comp (hsrc.comp (D.comp y)) (y.comp D)).to₂) (E (w (D.comp D) (y.comp y)) (o (-1:ℤ))).to₂
 have a9:=cO (br.comp (I.comp (o 18) (aP.comp (o 4) C))) (dF (g.comp D) aZ aV (o 0)).to₂
 have bh:G λS:X=>
  [aD S.1 S.2.length,bb S.1 S.2.length,be S.1 S.2.length,q6Var S.1 S.2.length,bi S.1 S.2.length,bo S.1 S.2.length,rPVar S.1 S.2.length,aH S.1 S.2.length]:=
  F.comp (I.comp d (o 1))
  (F.comp (I.comp d (o 2)) (F.comp (I.comp d (o 3)) (F.comp (I.comp d (o 4)) (F.comp (I.comp d (o 5)) (F.comp (I.comp d (o 6)) (F.comp (I.comp d (o 7)) (F.comp (I.comp d (o 8)) (o []))))))))
 have aT:=cO bh (F.comp (bZ (g.comp D) (m y (o 1)) (o []) (o 0)) (F.comp (bZ (g.comp D) (o []) (m y (o 1)) (o 0)) (o []))).to₂
 have az:∀(isQ:Bool) (L:X->ℕ),G L->G λS:X=>bN (S.1+S.2.length+11+(J S.1).length) ((L S,1) :: ((J S.1).zipIdx.filter λp=>if isQ then p.1.relQ else p.1.relP).map λp=>(a0 S.1 S.2.length p.2,-1)) [] 0:=by
  intro isQ L ad
  have ag:Primrec₂ λ(_:X) (p:ed×ℕ)=>if isQ then p.1.relQ else p.1.relP:=by
   cases isQ
   . exact(hrelP.comp (D.comp y)).to₂
   . exact(hrelQ.comp (D.comp y)).to₂
  exact bZ g (F.comp (E ad (o 1)) (bD (dO H ag) (E (w D (y.comp y)) (o (-1:ℤ))).to₂)) (o []) (o 0)
 have bg:=az false (λS=>rPVar S.1 S.2.length) (I.comp d (o 7));have aO:=az true (λS=>aH S.1 S.2.length) (I.comp d (o 8))
 have Q:∀(isQ:Bool) (U:ℕ) (an:ℤ) (Y L:X->ℕ),G Y->G L->G λS:X=>bW (S.1+S.2.length+11+(J S.1).length) ((Y S,an) :: (L S,-1) :: ((J S.1).zipIdx.filter λp=>decide ((if isQ then p.1.depQ else p.1.depP)=U)).map λp=>(a0 S.1 S.2.length p.2,1))
   [(Y S,-1)] 0:=by
  intro isQ U an Y L aE ad
  have ag:Primrec₂ λ(_:X) (p:ed×ℕ)=>decide ((if isQ then p.1.depQ else p.1.depP)=U):=by
   cases isQ
   . exact(gA.comp (aI.comp (D.comp y)) (o U)).to₂
   . exact(gA.comp (aN.comp (D.comp y)) (o U)).to₂
  exact dF g (F.comp (E aE (o an)) (F.comp (E ad (o (-1))) (bD (dO H ag) (E (w D (y.comp y)) (o (1:ℤ))).to₂))) (m aE (o (-1))) (o 0)
 have bs:=Q false 6 64 (λS=>aD S.1 S.2.length) (λS=>rPVar S.1 S.2.length) (I.comp d (o 1)) (I.comp d (o 7));have bF:=Q false 7 128 (λS=>bb S.1 S.2.length) (λS=>rPVar S.1 S.2.length) (I.comp d (o 2)) (I.comp d (o 7));have a2:=Q false 8 256 (λS=>be S.1 S.2.length) (λS=>rPVar S.1 S.2.length) (I.comp d (o 3)) (I.comp d (o 7));have bz:=Q true 6 64 (λS=>q6Var S.1 S.2.length) (λS=>aH S.1 S.2.length) (I.comp d (o 4)) (I.comp d (o 8));have a7:=Q true 7 128 (λS=>bi S.1 S.2.length) (λS=>aH S.1 S.2.length) (I.comp d (o 5)) (I.comp d (o 8));have bE:=Q true 8 256 (λS=>bo S.1 S.2.length) (λS=>aH S.1 S.2.length) (I.comp d (o 6)) (I.comp d (o 8));have aR:=dF g (F.comp (E d (o 1)) (bD H (E (w D (y.comp y)) (a4.comp (D.comp y))).to₂)) (m d (o (-1))) (o 0);have bA:=cO (br.comp C) (dF (g.comp D) (F.comp (E y (o 1)) (bD (dO (H.comp D) (PrimrecPred.decide (PrimrecRel.comp b2 (ba.comp (D.comp y)) (gj.comp (y.comp D)))).to₂) (E (w (D.comp D) (y.comp y)) (a5.comp (D.comp y))).to₂)) (m y (o (-1))) (o 0)).to₂
 have hβ:Primrec₂ λ(S:X) (V:gL×ℕ)=>
  (Z S.1).map λi=>(cl i,(ae V.1 i).2):=
  bD (br.comp (C.comp D)) (E y (y.comp (gD.comp (D.comp (y.comp D)) y))).to₂
 have hδVal:G λk:(X×(gL×ℕ))×(ed×ℕ)=>
  if k.2.1.wordStart then k.1.2.1.1
  else match k.2.1.wordUp with
   | some i=>(ae k.1.2.1 i).1-(ae k.1.2.1 i).2
   | none=>0:=
  b3 (b2.comp (bx.comp (D.comp y)) (o true)) (D.comp (D.comp (y.comp D))) ((dG (bC.comp (D.comp y)) (o (0:ℤ)) (i7.comp (D.comp (gD.comp (D.comp (y.comp (D.comp D))) y)) (y.comp (gD.comp (D.comp (y.comp (D.comp D))) y))).to₂).of_eq λ⟨⟨_,_⟩,⟨aj,_⟩⟩=>by cases aj.wordUp<;>rfl)
 have hδ:Primrec₂ λ(S:X) (V:gL×ℕ)=>
  (J S.1).zipIdx.map λp=>(a0 S.1 S.2.length p.2,if p.1.wordStart then V.1.1 else match p.1.wordUp with|some i=>(ae V.1 i).1-(ae V.1 i).2|none=>0):=
  bD (H.comp D) (E (w (D.comp D) (y.comp y)) hδVal).to₂
 have a3:=cO (fG.comp y) (dF (g.comp D) (F.comp (E (I.comp (C.comp D) (y.comp y)) (o 1)) (cd.comp hβ hδ)) (m (I.comp (C.comp D) (y.comp y)) (o (-1))) (o 0)).to₂;have au:G λk:X×ℕ=>k.1.1+k.1.2.length+1:=I.comp (d.comp D) (o 1);have ap:G λk:X×ℕ=>k.1.1+k.1.2.length+4:=I.comp (d.comp D) (o 4);have aL:=cO (br.comp (bn.comp d)) (F.comp (bZ (g.comp D) (m y (o 1)) (m au (o 1)) (o 0)) (F.comp (bZ (g.comp D) (m y (o (-1))) (m au (o 1)) (o 0)) (F.comp (bZ (g.comp D) (m y (o 1)) (m ap (o 1)) (o 0)) (F.comp (bZ (g.comp D) (m y (o (-1))) (m ap (o 1)) (o 0)) (o []))))).to₂;have R:=I.comp d (o 9);have ab:=I.comp d (o 10);have aY:=dF g (m ab (o 1)) (m ab (o (-1))) (o 0);have bc:=F.comp (bZ g (m R (o 1)) (o []) (o 0)) (F.comp (bZ g (o []) (m R (o 1)) (o 0)) (F.comp (bZ g (M ab (o 1) R (o (-1))) (o []) (o 0)) (F.comp (bZ g (o []) (M ab (o 1) R (o (-1))) (o 0)) (o []))));have bv:=dF g (F.comp (E R (o 1)) (F.comp (E (I.comp d (o 1)) (o 2)) (F.comp (E (I.comp d (o 2)) (o 2)) (F.comp (E (I.comp d (o 3)) (o 2)) (F.comp (E (I.comp d (o 4)) (o 2)) (F.comp (E (I.comp d (o 5)) (o 2)) (F.comp (E (I.comp d (o 6)) (o 2)) (F.comp (E (I.comp d (o 11)) (o (-2))) (o []))))))))) (m R (o (-1))) (o (-1));have aa:G λk:X×ℕ=>k.1.1+k.1.2.length+10:=I.comp (d.comp D) (o 10);have bq:=cO (dO (br.comp g) (Primrec.and.comp (kC.comp (gA.comp y (I.comp (d.comp D) (o 10)))) (kC.comp (gA.comp y (I.comp (d.comp D) (o 9))))).to₂) (F.comp (bZ (g.comp D) (M aa (o 1) y (o 1)) (o []) (o 0)) (F.comp (bZ (g.comp D) (M aa (o 1) y (o (-1))) (o []) (o 0)) (F.comp (bZ (g.comp D) (o []) (M aa (o 1) y (o 1)) (o 0)) (F.comp (bZ (g.comp D) (o []) (M aa (o 1) y (o (-1))) (o 0)) (o []))))).to₂
 have q:=λ{f aj:X->ak (ak ℤ×ak ℤ×ℤ)} (aS:G f) (bj:G aj)=>
  cd.comp aS bj
 have bB:=q aU (q aF (q a9 (q aT (q (F.comp bg (F.comp aO (o []))) (q bs (q bF (q a2 (q bz (q a7 (q bE (q aR (q bA (q a3 (q aL (q aY (q bc (q bv bq)))))))))))))))))
 exact(E g bB).of_eq λS=>by
  have a6:∀(am:ak ℕ) (a b:ℕ),am.filter (λk=>!k==a && !k==b)=am.filter (λk=>decide (k≠a/\k≠b)):=λam a b=>List.filter_congr λk _=>by
    by_cases bm:k=a<;>by_cases bk:k=b<;>simp[bm,bk]
  simp only[N,cJ,List.cons_append,List.nil_append,aD,bb,be,q6Var,bi,bo,rPVar,aH,bG,bw,a0,dQ,cl,db,cv,aK,↓reduceIte,Nat.succ_eq_add_one,kQ,a6];refine Prod.ext rfl ?_;refine congrArg₂ (.++·) rfl (congrArg₂ (.++·) rfl (congrArg₂ (.++·) rfl (congrArg₂ (.++·) rfl ?_)));congr 1
end hA
namespace bL
def c4:aq->ak ℕ
 | .halt=>[0]
 | .inc r nxt=>[1,r,nxt]
 | .decjz r nz z=>[2,r,nz,z]
def eU:ak ℕ->Option aq
 | [0]=>some .halt
 | [1,r,nxt]=>some (.inc r nxt)
 | [2,r,nz,z]=>some (.decjz r nz z)
 | _=>none
instance:Encodable aq where
 encode ins:=aA (c4 ins)
 decode n:=(cq (α:=ak ℕ) n).bind eU
 encodek ins:=by cases ins<;>simp[c4,eU]
instance:Primcodable aq where
 prim:=by
  have hL:G λn:ℕ=>@cq (ak ℕ) _ n:=kl;have hlen:G λL:ak ℕ=>L.length:=cp
  have h0:G λL:ak ℕ=>L.getD 0 9:=(dG (Primrec.list_getElem?.comp es (o 0)) (o 9) y.to₂).of_eq λL=>by
     rw[List.getD_eq_getElem?_getD];cases h:L[0]?<;>simp[h]
  have hok:PrimrecPred λL:ak ℕ=>
   (L.getD 0 9=0/\L.length=1)\/
   (L.getD 0 9=1/\L.length=3)\/
   (L.getD 0 9=2/\L.length=4):=
   ((PrimrecRel.comp b2 h0 (o 0)).and (PrimrecRel.comp b2 hlen (o 1))).or (((PrimrecRel.comp b2 h0 (o 1)).and (PrimrecRel.comp b2 hlen (o 3))).or ((PrimrecRel.comp b2 h0 (o 2)).and (PrimrecRel.comp b2 hlen (o 4))))
  have hval:G λL:ak ℕ=>
   if (L.getD 0 9=0/\L.length=1)\/(L.getD 0 9=1/\L.length=3)\/(L.getD 0 9=2/\L.length=4)
   then aA L+1 else 0:=
   b3 hok (bn.comp b6) (o 0)
  have hval':G λn:ℕ=>
   match @cq (ak ℕ) _ n with
   | none=>0
   | some L=>if (L.getD 0 9=0/\L.length=1)\/(L.getD 0 9=1/\L.length=3)\/(L.getD 0 9=2/\L.length=4)
    then aA L+1 else 0:=
   (dG hL (o 0) (hval.comp y).to₂).of_eq λn=>by
    cases @cq (ak ℕ) _ n<;>rfl
  refine kf.1 (hval'.of_eq λn=>?_);change _=aA ((@cq (ak ℕ) _ n).bind eU)
  cases h:@cq (ak ℕ) _ n with
  | none=>rfl
  | some L=>
   match L with
   | [0]=>rfl
   | [1,r,nxt]=>rfl
   | [2,r,nz,z]=>rfl
   | [a]=>
    by_cases h0:a=0
    . subst h0;rfl
    . simp[eU,h0]
   | [a,b,c]=>
    by_cases h0:a=1
    . subst h0;rfl
    . simp[eU,h0]
   | [a,b,c,d]=>
    by_cases h0:a=2
    . subst h0;rfl
    . simp[eU,h0]
   | []|[_,_] | _::_::_::_::_::_=>
    simp[eU]
lemma bP {α:Type} [Primcodable α] {g:α->ak ℕ} (hL:G g) (d k:ℕ):G λa=>(g a).getD d k:=(dG (Primrec.list_getElem?.comp hL (o d)) (o k) (y.to₂)).of_eq λa=>by
   rw[List.getD_eq_getElem?_getD];cases h:(g a)[d]?<;>simp[h]
lemma d5:G c4:=cV.1 ((@b6 aq _).of_eq λ_=>rfl)
lemma ew {α:Type} [Primcodable α] {r d:α->ℕ} (g:G r) (k:G d):G λa=>RInstr.inc (r a) (d a):=cV.1 ((@b6 (ak ℕ) _).comp (F.comp (o 1) (F.comp g (F.comp k (o [])))))
lemma dB {α:Type} [Primcodable α] {r d z:α->ℕ} (g:G r) (m:G d) (k:G z):
 G λa=>RInstr.decjz (r a) (d a) (z a):=
 cV.1 ((@b6 (ak ℕ) _).comp (F.comp (o 2) (F.comp g (F.comp m (F.comp k (o []))))))
lemma dj {α:Type} [Primcodable α]
 {S:α->X} {a b c:α->ℕ}
 (k:G S) (d:G a) (g:G b) (m:G c):
 G λx=>bk (S x) (a x) (b x) (c x):=
 ax.ce 0 S _ k (F.comp (E d (o ((1:ℤ),(0:ℤ)))) (F.comp (E g (o ((1:ℤ),(0:ℤ)))) (F.comp (E m (o ((-1:ℤ),(0:ℤ)))) (o []))))
lemma eO {α:Type} [Primcodable α]
 {S:α->X} {a d:α->ℕ}
 (k:G S) (g:G a) (H:G d):
 G λx=>cA (S x) (a x) (d x):=by
 have m:G λx=>-((d x:ℤ)):=fN.comp (iz.comp H);have J:G λx=>[(a x,(1:ℤ),(0:ℤ))]:=F.comp (E g (o ((1:ℤ),(0:ℤ)))) (o [])
 have q:G λx=>ax.f7 (-((d x:ℤ))) [(a x,1,0)]:=by
  have w:G λx=>([(a x,(1:ℤ),(0:ℤ))]).foldl (λC t=>max C (t.1+1)) 0:=bn.comp g
  have I:Primrec₂ λ(x:α) (j:ℕ)=>
   if a x=j then ((1:ℤ),(0:ℤ)) else ((0:ℤ),(0:ℤ)):=
   b3 (b2.comp (g.comp D) y) (o (1,0)) (o (0,0))
  refine(E m (bD (br.comp w) I)).of_eq λx=>?_;simp only[ax.f7];congr 1;apply dK;intro j _
  by_cases h:a x=j<;>simp[h]
 exact E (D.comp k) (F.comp q (y.comp k))
lemma f0 {α:Type} [Primcodable α]
 {S:α->X} {a b:α->ℕ} (k:G S) (d:G a) (g:G b):
 G λx=>dg (S x) (a x) (b x):=
 ax.ce 0 S _ k (F.comp (E d (o ((1:ℤ),(0:ℤ)))) (F.comp (E g (o ((-1:ℤ),(0:ℤ)))) (o [])))
lemma gS {α:Type} [Primcodable α]
 {S:α->X} {a b:α->ℕ} (d:G S) (g:G a) (k:G b):
 G λx=>d9 (S x) (a x) (b x):=
 ax.ce 0 (λx=>((S x).1+1,(S x).2)) _ (E (bn.comp (D.comp d)) (y.comp d)) (F.comp (E g (o ((1:ℤ),(0:ℤ)))) (F.comp (E (D.comp d) (o ((1:ℤ),(0:ℤ)))) (F.comp (E k (o ((-1:ℤ),(0:ℤ)))) (o []))))
lemma f1 {α:Type} [Primcodable α]
 {S:α->X} {d:α->ak ℕ} {dst:α->ℕ}
 (m:G S) (k:G d) (g:G dst):
 G λx=>dh (S x) (d x) (dst x):=
 ax.ce 0 S _ m (F.comp (E g (o ((-1:ℤ),(0:ℤ)))) (bD k (E y (o ((1:ℤ),(0:ℤ)))).to₂))
lemma dV {α:Type} [Primcodable α]
 {S:α->X} {a b:α->ℕ} (d:G S) (g:G a) (m:G b):
 G λx=>a4 (S x) (a x) (b x):=
 let z:=D.comp d;let k:=E (bn.comp z) (y.comp d)
 E (ax.dI.comp (E k (E g (E m z)))) z
set_option maxHeartbeats 2400000 in
lemma iD:G λd:(ℕ×ℕ)×X×aq×ℕ=>
 dr d.1.1 d.1.2 d.2.1 d.2.2:=by
 have H:G λd:(ℕ×ℕ)×X×aq×ℕ=>d.1.1:=D.comp D;have Q:G λd:(ℕ×ℕ)×X×aq×ℕ=>d.1.2:=y.comp D;have aO:G λd:(ℕ×ℕ)×X×aq×ℕ=>d.2.1:=D.comp y;have aI:G λd:(ℕ×ℕ)×X×aq×ℕ=>d.2.2.2:=y.comp (y.comp y);have k:∀{α:Type} [Primcodable α] {t:α->ℕ},G t->G λx=>vE (t x):=λR=>I.comp (o 11) R
 have aa:∀{α:Type} [Primcodable α] {P g j t:α->ℕ},G P->G g->G j->G t->G λx=>de (P x) (g x) (j x) (t x):=λH Q an R=>
   I.comp (I.comp (I.comp (I.comp (o 11) H) (aP.comp (o 2) Q)) (aP.comp an H)) R
 have M:∀{α:Type} [Primcodable α] {P g j t:α->ℕ},G P->G g->G j->G t->G λx=>dw (P x) (g x) (j x) (t x):=λH Q an R=>
   I.comp (I.comp (I.comp (I.comp (I.comp (o 11) H) (aP.comp (o 2) Q)) (aP.comp Q H)) (aP.comp an H)) R
 have a6:G λd:(ℕ×ℕ)×X×ℕ=>
  (Z d.1.2).foldl (λF j=>cA F (dw d.1.1 d.1.2 j d.2.2) 0) (ax.aw d.2.1 (vE d.2.2) d4):=by
  have N:G λd:(ℕ×ℕ)×X×ℕ=>ax.aw d.2.1 (vE d.2.2) d4:=ax.b5.comp (E (D.comp y) (E (k (y.comp y)) (o d4)))
  have a2:G λp:((ℕ×ℕ)×X×ℕ)×X×ℕ=>
   cA p.2.1 (dw p.1.1.1 p.1.1.2 p.2.2 p.1.2.2) 0:=
   eO (D.comp y) (M (D.comp (D.comp D)) (y.comp (D.comp D)) (y.comp y) (y.comp (y.comp D))) (o 0)
  exact b7 (br.comp (y.comp D)) N a2.to₂
 have a9:G λd:((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ)=>
  let ap:=ax.aw d.1.2.1 (vE d.1.2.2) ek;let (am,eb):=a4 ap (vE d.1.2.2) vB;let aj:=ax.aw am eb (vE d.2.2)
  (Z d.1.1.2).foldl (λF j=>
   if j=d.2.1 then bk F (de d.1.1.1 d.1.1.2 j d.1.2.2) (vE d.1.2.2) (dw d.1.1.1 d.1.1.2 j d.1.2.2)
   else dg F (dw d.1.1.1 d.1.1.2 j d.1.2.2) (de d.1.1.1 d.1.1.2 j d.1.2.2)) aj:=by
  have N:G λd:((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ)=>ax.aw d.1.2.1 (vE d.1.2.2) ek:=ax.b5.comp (E (D.comp (y.comp D)) (E (k (y.comp (y.comp D))) (o ek)));have aD:G λd:((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ)=>a4 (ax.aw d.1.2.1 (vE d.1.2.2) ek) (vE d.1.2.2) vB:=dV N (k (y.comp (y.comp D))) (o vB)
  have ai:G λd:((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ)=>
   ax.aw (a4 (ax.aw d.1.2.1 (vE d.1.2.2) ek) (vE d.1.2.2) vB).1 (a4 (ax.aw d.1.2.1 (vE d.1.2.2) ek) (vE d.1.2.2) vB).2 (vE d.2.2):=
   ax.b5.comp (E (D.comp aD) (E (y.comp aD) (k (y.comp y))))
  have C:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ))×X×ℕ=>p.1.1.1.1:=D.comp (D.comp (D.comp D));have w:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ))×X×ℕ=>p.1.1.1.2:=y.comp (D.comp (D.comp D));have q:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ))×X×ℕ=>p.1.1.2.2:=y.comp (y.comp (D.comp D));have ab:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ))×X×ℕ=>p.1.2.1:=D.comp (y.comp D);have m:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ))×X×ℕ=>p.2.2:=y.comp y;have Y:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ))×X×ℕ=>p.2.1:=D.comp y
  have aR:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ))×X×ℕ=>
   if p.2.2=p.1.2.1 then bk p.2.1 (de p.1.1.1.1 p.1.1.1.2 p.2.2 p.1.1.2.2) (vE p.1.1.2.2) (dw p.1.1.1.1 p.1.1.1.2 p.2.2 p.1.1.2.2)
   else dg p.2.1 (dw p.1.1.1.1 p.1.1.1.2 p.2.2 p.1.1.2.2) (de p.1.1.1.1 p.1.1.1.2 p.2.2 p.1.1.2.2):=
   b3 (b2.comp m ab) (dj Y (aa C w m q) (k q) (M C w m q)) (f0 Y (M C w m q) (aa C w m q))
  exact b7 (br.comp (y.comp (D.comp D))) ai aR.to₂
 have aK:G λd:((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ)=>
  let S:=d.1.2.1;let s:=d.1.2.2;let P:=d.1.1.1;let g:=d.1.1.2;let r:=d.2.1;let aZ:=d.2.2.1;let z:=d.2.2.2;let al:=S.1;let V:=S.1+1;let ao:=S.1+2;let aY:=(S.1+3,S.2);let ap:=ax.aw aY (vE s) ek;let am:=bk ap al V (vE s);let aj:=ax.aw am al (vE s);let aU:=ax.aw aj V (vE s);let (S5,es0b):=a4 aU al vB;let aV:=ax.aw S5 es0b (vE z);let (S7,es1b):=a4 aV V vB;let aH:=ax.aw S7 es1b (vE aZ);let (S9,mes1):=a4 aH cm V;let aG:=ax.aw S9 ao mes1;let aS:=bk aG ao V (de P g r s)
  (Z g).foldl (λF j=>
   if j=r then dg F (dw P g j s) ao
   else dg F (dw P g j s) (de P g j s)) aS:=by
  have aC:G λd:((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ)=>d.1.2.1:=D.comp (y.comp D);have L:G λd:((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ)=>d.1.2.2:=y.comp (y.comp D);have aA:G λd:((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ)=>d.1.1.1:=D.comp (D.comp D);have ad:G λd:((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ)=>d.1.1.2:=y.comp (D.comp D);have az:G λd:((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ)=>d.2.1:=D.comp y;have a7:G λd:((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ)=>d.2.2.1:=D.comp (y.comp y);have aX:G λd:((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ)=>d.2.2.2:=y.comp (y.comp y);have J:=D.comp aC;have U:=bn.comp J;have ae:=I.comp J (o 2);have aT:=E (I.comp J (o 3)) (y.comp aC);have N:=ax.b5.comp (E aT (E (k L) (o ek)));have aJ:=dj N J U (k L);have ai:=ax.b5.comp (E aJ (E J (k L)));have aQ:=ax.b5.comp (E ai (E U (k L)));have au:=dV aQ J (o vB);have aW:=ax.b5.comp (E (D.comp au) (E (y.comp au) (k aX)));have aE:=dV aW U (o vB);have a0:=ax.b5.comp (E (D.comp aE) (E (y.comp aE) (k a7)));have aB:=dV a0 (o cm) U;have a3:=ax.b5.comp (E (D.comp aB) (E ae (y.comp aB)));have aL:=dj a3 ae U (aa aA ad az L);have C:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ))×X×ℕ=>p.1.1.1.1:=aA.comp D;have w:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ))×X×ℕ=>p.1.1.1.2:=ad.comp D;have q:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ))×X×ℕ=>p.1.1.2.2:=L.comp D;have ab:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ))×X×ℕ=>p.1.2.1:=az.comp D;have a5:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ))×X×ℕ=>p.1.1.2.1.1+2:=ae.comp D;have m:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ))×X×ℕ=>p.2.2:=y.comp y;have Y:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ))×X×ℕ=>p.2.1:=D.comp y
  have a1:G λp:(((ℕ×ℕ)×X×ℕ)×(ℕ×ℕ×ℕ))×X×ℕ=>
   if p.2.2=p.1.2.1 then dg p.2.1 (dw p.1.1.1.1 p.1.1.1.2 p.2.2 p.1.1.2.2) (p.1.1.2.1.1+2)
   else dg p.2.1 (dw p.1.1.1.1 p.1.1.1.2 p.2.2 p.1.1.2.2) (de p.1.1.1.1 p.1.1.1.2 p.2.2 p.1.1.2.2):=
   b3 (b2.comp m ab) (f0 Y (M C w m q) a5) (f0 Y (M C w m q) (aa C w m q))
  exact b7 (br.comp ad) aL a1.to₂
 have ag:G λd:(ℕ×ℕ)×X×aq×ℕ=>(d.1,d.2.1,d.2.2.2):=E D (E aO aI);have hL:G λd:(ℕ×ℕ)×X×aq×ℕ=>c4 d.2.2.1:=d5.comp (D.comp (y.comp y));have aF:=bP hL 0 0;have ar:=bP hL 1 0;have av:=bP hL 2 0;have aN:=bP hL 3 0
 exact(b3 (b2.comp aF (o 0)) (a6.comp ag) (b3 (b2.comp aF (o 1)) (a9.comp (E ag (E ar av))) (aK.comp (E ag (E ar (E av aN)))))).of_eq
  λ⟨⟨P,g⟩,⟨S,ins,s⟩⟩=>by cases ins<;>simp[c4,dr]
lemma iE:Primrec₂ ep:=by
 have k:G λd:ak aq×ℕ=>d.1.length:=cp.comp D;have q:G λd:ak aq×ℕ=>d.2:=y;have ap:G λd:ak aq×ℕ=>bK d.1.length d.2:=I.comp (I.comp (I.comp (o 11) k) (aP.comp (o 2) q)) (aP.comp (aP.comp (o 2) q) k);have aC:=E ap (o ([]:ak gL));have U:=eO (eO aC (o dS) (o 1)) (o e9) (o 2);have F:=D.comp U;have R:=bn.comp F;have ag:=eO (dj (E (I.comp F (o 2)) (y.comp U)) (o vT) (o dS) F) R k;have az:=gS (gS ag F (o vK)) R (o vK);have aA:=ax.go.comp (E (ax.go.comp (E (ax.go.comp (E az (o (vB,e9,vK)))) (o (d4,vB,vT)))) (o (d1,e9,vT)));have an:=dj aA (o cm) (o dS) (o d1);have Y:=dV an (o vB) (o vM);have N:=dV (D.comp Y) (o vB) (o d4);have J:=D.comp (D.comp N);have aj:=E (bn.comp J) (y.comp (D.comp N));have aG:=dj (dj (dj aj (y.comp Y) (o dS) J) (o vM) (y.comp N) J) (o ek) (o d4) (o vM);have aF:=ax.dI.comp (E aG (o (cm,vM,gp)));have ab:=ax.b5.comp (E aF (o (dS,vE 0)));have ai:=f1 ab (bD (br.comp k) (I.comp (o 11) y).to₂) (o vM);have al:=b7 (br.comp k) ai (ax.b5.comp (E (D.comp y) (E (I.comp (o 11) (y.comp y)) (o vM)))).to₂;have g:G λd:((ak aq×ℕ)×X×ℕ)=>d.1.1.length:=k.comp D;have w:G λd:((ak aq×ℕ)×X×ℕ)=>d.1.2:=q.comp D;have m:G λd:((ak aq×ℕ)×X×ℕ)=>d.2.2:=y.comp y;have Q:=I.comp (I.comp (o 11) g) m;have V:=I.comp (I.comp (I.comp (o 11) g) w) m;have ar:=ax.dI.comp (E (D.comp y) (E (o vB) (E V Q)));have aD:=ax.b5.comp (E ar (E Q (o gp)));have aE:=bD (br.comp g) (I.comp (I.comp (I.comp (I.comp (o 11) (g.comp D)) (aP.comp (o 2) (w.comp D))) (aP.comp (m.comp D) (g.comp D))) y).to₂;have av:=bD (br.comp g) (I.comp (I.comp (I.comp (I.comp (I.comp (o 11) (g.comp D)) (aP.comp (o 2) (w.comp D))) (aP.comp (w.comp D) (g.comp D))) (aP.comp (m.comp D) (g.comp D))) y).to₂;have aB:=f1 aD aE Q;have au:=f1 aB av V
 have ao:G λp:((ak aq×ℕ)×X×ℕ)×X×ℕ=>
  let (Q'',mes):=a4 p.2.1 cm (vE p.2.2)
  ax.aw (ax.aw Q'' (de p.1.1.1.length p.1.1.2 p.1.2.2 p.2.2) mes) (dw p.1.1.1.length p.1.1.2 p.1.2.2 p.2.2) mes:=by
  have C:G λp:((ak aq×ℕ)×X×ℕ)×X×ℕ=>p.1.1.1.length:=g.comp D;have L:G λp:((ak aq×ℕ)×X×ℕ)×X×ℕ=>p.1.1.2:=w.comp D;have Z:G λp:((ak aq×ℕ)×X×ℕ)×X×ℕ=>p.1.2.2:=m.comp D;have M:G λp:((ak aq×ℕ)×X×ℕ)×X×ℕ=>p.2.2:=y.comp y;have H:G λp:((ak aq×ℕ)×X×ℕ)×X×ℕ=>a4 p.2.1 cm (vE p.2.2):=dV (D.comp y) (o cm) (I.comp (o 11) M);have ae:=I.comp (I.comp (I.comp (I.comp (o 11) C) (aP.comp (o 2) L)) (aP.comp Z C)) M;have am:=I.comp (I.comp (I.comp (I.comp (I.comp (o 11) C) (aP.comp (o 2) L)) (aP.comp L C)) (aP.comp Z C)) M;exact ax.b5.comp (E (ax.b5.comp (E (D.comp H) (E ae (y.comp H)))) (E am (y.comp H)))
 have ad:=b7 (br.comp g) au ao.to₂;have aa:=b7 (br.comp q) al ad.to₂;exact b7 (fG.comp D) aa (iD.comp (E (E (k.comp D) (q.comp D)) y)).to₂
lemma gJ:Primrec₂ di:=by
 have hL:G λk:ℕ×aq=>c4 k.2:=d5.comp y;have d:=λC=>bP hL C 0;have w:=d 0;have m:=d 1;have q:=d 2;have E:=d 3;have g:G λk:ℕ×aq=>k.1:=D
 refine(b3 (b2.comp w (o 0)) (o RInstr.halt) (b3 (b2.comp w (o 1)) (ew m (I.comp g q)) (dB m (I.comp g q) (I.comp g E)))).of_eq
  λ⟨off,ins⟩=>by cases ins<;>simp[c4,di]
lemma iP:Primrec₂ ec:=by
 have hL:G λg:ℕ×aq=>c4 g.2:=d5.comp y;have d:=λC=>bP hL C 0;have w:=d 0;have k:=d 1;have q:=d 2;have E:=d 3;have m:G λg:ℕ×aq=>g.1:=D
 refine(b3 (b2.comp w (o 0)) (o RInstr.halt) (b3 (b2.comp w (o 1)) (ew (I.comp k m) q) (dB (I.comp k m) q E))).of_eq
  λ⟨roff,ins⟩=>by cases ins<;>simp[c4,ec]
lemma cc:Primrec₂ cP:=cd.comp D (bD y (gJ.comp (cp.comp (D.comp D)) y).to₂)
set_option maxHeartbeats 600000 in
lemma gc:
 G λd:(ℕ×ℕ×ℕ)×ak aq=>aN d.1.1 d.1.2.1 d.1.2.2 d.2:=by
 have L:G λp:(ℕ×ℕ×ℕ)×aq=>
  match p.2 with
  | .halt=>RInstr.halt
  | .inc r nxt=>.inc r (if nxt=p.1.2.1 then p.1.2.2 else p.1.1+nxt)
  | .decjz r nz z=>.decjz r (if nz=p.1.2.1 then p.1.2.2 else p.1.1+nz)
   (if z=p.1.2.1 then p.1.2.2 else p.1.1+z):=by
  have hL:G λp:(ℕ×ℕ×ℕ)×aq=>c4 p.2:=d5.comp y;have w:=bP hL 0 0;have k:=bP hL 1 0;have q:=bP hL 2 0;have J:=bP hL 3 0;have F:G λp:(ℕ×ℕ×ℕ)×aq=>p.1.1:=D.comp D;have C:G λp:(ℕ×ℕ×ℕ)×aq=>p.1.2.1:=D.comp (y.comp D);have H:G λp:(ℕ×ℕ×ℕ)×aq=>p.1.2.2:=y.comp (y.comp D);have g:∀{x:(ℕ×ℕ×ℕ)×aq->ℕ},G x->G λp=>if x p=p.1.2.1 then p.1.2.2 else p.1.1+x p:=λm=>b3 (b2.comp m C) H (I.comp F m)
  refine(b3 (b2.comp w (o 0)) (o RInstr.halt) (b3 (b2.comp w (o 1)) (ew k (g q)) (dB k (g q) (g J)))).of_eq
   λ⟨⟨_,_,_⟩,ins⟩=>by cases ins<;>simp[c4]
 exact bD y (L.comp (E (D.comp D) y)).to₂
lemma g2:Primrec₂ aB:=(F.comp (dB D (o 1) (bn.comp (cp.comp y))) (gc.comp (E (E (o 1) (E (cp.comp y) (o 0))) y))).of_eq
  λ⟨r,B⟩=>by simp[aB,Nat.add_comm]
lemma kL:G λd:ℕ×ak aq×ak aq=>cs d.1 d.2.1 d.2.2:=by
 have m:G λd:ℕ×ak aq×ak aq=>d.1:=D;have g:G λd:ℕ×ak aq×ak aq=>d.2.1:=D.comp y;have q:G λd:ℕ×ak aq×ak aq=>d.2.2:=y.comp y;have k:=I.comp (o 2) (cp.comp g);have H:=I.comp k (cp.comp q);have w:=F.comp (dB m (o 1) (o 2)) (F.comp (ew m k) (o []));have J:=gc.comp (E (E (o 2) (E (cp.comp g) H)) g);have C:=bD q (gJ.comp (k.comp D) y).to₂;exact cd.comp (cd.comp w J) C
lemma gT (src dst roff:ℕ):
 G λB:ak aq=>cL B src dst roff:=by
 have d:G λB:ak aq=>B.map (ec roff):=bD es (iP.comp (o roff) y).to₂;exact cc.comp (o (aW src roff (roff+1))) (cc.comp d (o (cP (cE (roff+1) dst) (cP (aa roff) []))))
lemma eK {α:Type} [Primcodable α] (src dst roff:ℕ)
 {d:α->ak aq} (g:G d):
 G λa=>cL (d a) src dst roff:=
 (gT src dst roff).comp g
lemma gV:
 G λp:ak aq×ak aq=>
  au [cL p.1 0 2 4,cL p.2 0 3 4,bS 2 3 1 4 5 6 7 8 9,aa 2,aa 3]:=
 cc.comp (eK 0 2 4 D) (cc.comp (eK 0 3 4 y) (o (au [bS 2 3 1 4 5 6 7 8 9,aa 2,aa 3])))
lemma gW:
 G λp:ak aq×ak aq=>
  au [cL p.2 0 2 3,cL p.1 2 1 3,aa 2]:=
 cc.comp (eK 0 2 3 y) (cc.comp (eK 2 1 3 D) (o (au [aa 2])))
set_option maxHeartbeats 600000 in
lemma gX:
 G λp:ak aq×ak aq=>
  let d:=au [bS 4 5 6 8 9 10 11 12 13,bS 2 6 7 8 9 10 11 12 13,
   cL p.2 7 5 8,aa 7,aa 6,bc 4]
  au [cN 0 2 3 4 5 6 7 8 9 10 11 12,cL p.1 2 5 8,aB 3 d,cE 5 1,aa 4,aa 2]:=by
 have g:G λp:ak aq×ak aq=>
  au [bS 4 5 6 8 9 10 11 12 13,bS 2 6 7 8 9 10 11 12 13,cL p.2 7 5 8,aa 7,aa 6,bc 4]:=
  cc.comp (o (bS 4 5 6 8 9 10 11 12 13)) (cc.comp (o (bS 2 6 7 8 9 10 11 12 13)) (cc.comp (eK 7 5 8 y) (o (au [aa 7,aa 6,bc 4]))))
 exact cc.comp (o (cN 0 2 3 4 5 6 7 8 9 10 11 12)) (cc.comp (eK 2 5 8 D) (cc.comp (g2.comp (o 3) g) (o (au [cE 5 1,aa 4,aa 2]))))
set_option maxHeartbeats 600000 in
lemma gU:
 G λB:ak aq=>
  let g:=au [aW 4 5 9,bx 3 5 9,bS 2 5 6 9 10 11 12 13 14,
   cL B 6 7 9,aa 6,aa 5,
   cs 7 (au [aW 4 1 9,bx 3 1 9]) (au [aa 7,bc 4,bc 8])]
  au [cN 0 2 3 4 5 6 7 8 9 10 11 12,bc 8,aB 8 g,aa 4,aa 3,aa 2]:=by
 have d:G λB:ak aq=>
  au [aW 4 5 9,bx 3 5 9,bS 2 5 6 9 10 11 12 13 14,cL B 6 7 9,aa 6,aa 5,cs 7 (au [aW 4 1 9,bx 3 1 9]) (au [aa 7,bc 4,bc 8])]:=
  cc.comp (o (aW 4 5 9)) (cc.comp (o (bx 3 5 9)) (cc.comp (o (bS 2 5 6 9 10 11 12 13 14)) (cc.comp (gT 6 7 9) (cc.comp (o (aa 6)) (cc.comp (o (aa 5)) (o (cP (cs 7 (au [aW 4 1 9,bx 3 1 9]) (au [aa 7,bc 4,bc 8])) [])))))))
 exact cc.comp (o (cN 0 2 3 4 5 6 7 8 9 10 11 12)) (cc.comp (o (bc 8)) (cc.comp (g2.comp (o 8) d) (o (au [aa 4,aa 3,aa 2]))))
set_option maxHeartbeats 1200000 in
lemma ia:G bH:=by
 let D:=aa 1;let H:=cP (aW 0 1 2) (bc 1);let F:=au [cN 0 1 2 3 4 5 6 7 8 9 10 11,aa 2];let m:=au [cN 0 2 1 3 4 5 6 7 8 9 10 11,aa 2]
 let w:ak aq->ak aq->ak aq:=λd g=>
  au [cL d 0 2 4,cL g 0 3 4,bS 2 3 1 4 5 6 7 8 9,aa 2,aa 3]
 let E:ak aq->ak aq->ak aq:=λd g=>
  au [cL g 0 2 3,cL d 2 1 3,aa 2]
 let q:ak aq->ak aq->ak aq:=λd g=>
  let M:=au [bS 4 5 6 8 9 10 11 12 13,bS 2 6 7 8 9 10 11 12 13,
   cL g 7 5 8,aa 7,aa 6,bc 4]
  au [cN 0 2 3 4 5 6 7 8 9 10 11 12,cL d 2 5 8,aB 3 M,cE 5 1,aa 4,aa 2]
 let C:ak aq->ak aq:=λd=>
  let L:=au [aW 4 5 9,bx 3 5 9,bS 2 5 6 9 10 11 12 13 14,
   cL d 6 7 9,aa 6,aa 5,
   cs 7 (au [aW 4 1 9,bx 3 1 9]) (au [aa 7,bc 4,bc 8])]
  au [cN 0 2 3 4 5 6 7 8 9 10 11 12,bc 8,aB 8 L,aa 4,aa 3,aa 2]
 have k:G λa:Nat.Partrec.Code×Nat.Partrec.Code×Nat.Partrec.Code×ak aq×ak aq=>a.2.2.2:=y.comp (y.comp (y.comp es));have J:G λa:Nat.Partrec.Code×Nat.Partrec.Code×ak aq=>a.2.2:=y.comp (y.comp es);have I:=@Nat.Partrec.Code.primrec_recOn Nat.Partrec.Code (ak aq) _ _ id es (λ_=>D) (o D) (λ_=>H) (o H) (λ_=>F) (o F) (λ_=>m) (o m) (λ_ _ _ d g=>w d g) (gV.comp k) (λ_ _ _ d g=>E d g) (gW.comp k) (λ_ _ _ d g=>q d g) (gX.comp k) (λ_ _ d=>C d) (gU.comp J);refine I.of_eq λc=>?_
 induction c with
 | zero=>rfl
 | succ=>rfl
 | left=>rfl
 | right=>rfl
 | pair cf cg ihf ihg=>exact congrArg₂ w ihf ihg
 | comp cf cg ihf ihg=>exact congrArg₂ E ihf ihg
 | prec cf cg ihf ihg=>exact congrArg₂ q ihf ihg
 | rfind' cf ihf=>exact congrArg C ihf
lemma hz:G cU:=cd.comp ia (o [RInstr.halt])
lemma iQ:G f2:=by
 have q:G λd:ak aq×ℕ×aq=>
  match d.2.2 with | .halt=>d.2.1 | .inc r _=>max d.2.1 (r+1) | .decjz r _ _=>max d.2.1 (r+1):=by
  have hL:G λd:ak aq×ℕ×aq=>c4 d.2.2:=d5.comp (y.comp y);have m:=bP hL 0 0;have k:=bP hL 1 0;have g:G λd:ak aq×ℕ×aq=>d.2.1:=D.comp y
  refine(b3 (b2.comp m (o 0)) g (ke.comp g (bn.comp k))).of_eq λ⟨_,_,ins⟩=>by
    cases ins<;>simp[c4]
 exact b7 es (o 1) q.to₂
lemma j3 (g m:ℕ) (e:ex.DExpr) (S:X) (k:ak ℕ) (d:ℕ):
 S.1<=(ax.bu g m e S k d).1.1:=by
 induction e generalizing S with
 | var _|const _=>exact W (by dsimp;omega) (ax.bt ..).1
 | add a b iha ihb|sub a b iha ihb=>
  exact W (iha S) (W (ihb _) (W (by dsimp;omega) (W (ax.bt ..).1 (ax.bt ..).1)))
 | mul a b iha ihb=>
  exact W (iha S) (W (ihb _) (W (by dsimp;omega) (W (ax.bY ..).1 (W (ax.bY ..).1 (W (ax.bY ..).1 (W (ax.bY ..).1 (W (ax.bt ..).1 (ax.bt ..).1)))))))
lemma fy (d g:ℕ) (e:ex.DExpr) (S:X) (k:ak ℕ):
 S.1<=(ax.cY d g e S k).1:=
 W (by dsimp[ax.cY];omega) (W (ax.bt ..).1 (W (j3 d g e _ k S.1) (ax.bt ..).1))
lemma fm (S:X) (a b:ℕ):S.1<=(a4 S a b).1.1:=W (by dsimp[a4];omega) (ax.bY ..).1
lemma gr {α:Type} (g:ak α) (f:X->α->X) (k:∀d x,d.1<=(f d x).1) (S:X):S.1<=(g.foldl f S).1:=by
 induction g generalizing S with
 | nil=>exact le_rfl
 | cons x t ih=>exact W (k S x) (ih (f S x))
lemma jO (P k:ℕ) (d:X) (p:aq×ℕ):
 d.1<=(dr P k d p).1:=by
 have g:∀S a b,S.1<=(ax.aw S a b).1:=λ_ _ _=>fy ..
 have Y:∀S c a b,S.1<=(ax.et S c a b).1:=λ_ _ _ _=>fy ..
 have D:∀S a b c,S.1<=(bk S a b c).1:=λ_ _ _ _=>(ax.bt ..).1;rcases p with⟨N,s⟩
 cases N with
 | halt=>
  dsimp only[dr];exact W (g ..) (gr _ _ (λ_ _=>(ax.bt ..).1) _)
 | inc r nxt=>
  dsimp only[dr];have R:=g d (vE s) ek;have Q:=fm (ax.aw d (vE s) ek) (vE s) vB;have V:=g (a4 (ax.aw d (vE s) ek) (vE s) vB).1 (a4 (ax.aw d (vE s) ek) (vE s) vB).2 (vE nxt);have M:=gr (Z k) (λm j=>if j=r then bk m (de P k j s) (vE s) (dw P k j s) else dg m (dw P k j s) (de P k j s)) (λm j=>by by_cases h:j=r<;>simp only[h,↓reduceIte]<;>exact(ax.bt ..).1) (ax.aw (a4 (ax.aw d (vE s) ek) (vE s) vB).1 (a4 (ax.aw d (vE s) ek) (vE s) vB).2 (vE nxt));exact W R (W Q (W V M))
 | decjz r nz z=>
  dsimp only[dr];set L:X:=(d.1+3,d.2);set y:=ax.aw L (vE s) ek;set I:=bk y d.1 (d.1+1) (vE s);set F:=ax.aw I d.1 (vE s);set H:=ax.aw F (d.1+1) (vE s);set q:=a4 H d.1 vB;set C:=ax.aw q.1 q.2 (vE z);set w:=a4 C (d.1+1) vB;set J:=ax.aw w.1 w.2 (vE nz);set o:=a4 J cm (d.1+1);set E:=ax.aw o.1 (d.1+2) o.2;set U:=bk E (d.1+2) (d.1+1) (de P k r s);exact W (eQ d.1 3) (W (g L ..) (W (D y ..) (W (g I ..) (W (g F ..) (W (fm H ..) (W (g q.1 ..) (W (fm C ..) (W (g w.1 ..) (W (fm J ..) (W (g o.1 ..) (W (D E ..) (gr _ _ (λm j=>by by_cases h:j=r<;>simp[h]<;>exact(ax.bt ..).1) U))))))))))))
lemma ik (Y:ak aq) (ag:ℕ):
 bK Y.length ag<=(ep Y ag).1:=by
 have E:∀S a b,S.1<=(ax.aw S a b).1:=λ_ _ _=>fy ..
 have aa:∀S c a b,S.1<=(ax.et S c a b).1:=λ_ _ _ _=>fy ..
 have F:∀S a b c,S.1<=(bk S a b c).1:=λ_ _ _ _=>(ax.bt ..).1;have ad:∀S a az,S.1<=(cA S a az).1:=λ_ _ _=>(ax.bt ..).1;dsimp only[ep];set P:=Y.length;set d:=ag;set ae:X:=(bK P d,[]);set g:=cA (cA ae dS 1) e9 2;set V:=cA (bk (g.1+2,g.2) vT dS g.1) (g.1+1) P;set H:=d9 (d9 V g.1 vK) (g.1+1) vK;set J:=ax.et (ax.et (ax.et H vB e9 vK) d4 vB vT) d1 e9 vT;set D:=bk J cm dS d1;set C:=(a4 D vB vM).1;set k:=(a4 C vB d4).1;set N:X:=(k.1+1,k.2);set Q:=bk (bk (bk N (a4 D vB vM).2 dS k.1) vM (a4 C vB d4).2 k.1) ek d4 vM;set M:=ax.bX Q cm vM gp;set I:=ax.aw M dS (vE 0);set U:=dh I ((Z P).map vE) vM;set R:=(Z P).foldl (λm s=>ax.aw m (vE s) vM) U;have aA:ae.1<=g.1:=W (ad ae ..) (ad _ ..);have aD:g.1<=V.1:=W (eQ g.1 2) (W (F (g.1+2,g.2) ..) (ad _ ..));have aG:V.1<=H.1:=W (fj V ..).1 (fj _ ..).1;have an:H.1<=J.1:=W (aa H ..) (W (aa _ ..) (aa _ ..));have aF:J.1<=D.1:=F J ..
 have au:D.1<=C.1:=fm D ..
 have ap:C.1<=k.1:=fm C ..
 have aH:k.1<=N.1:=eQ k.1 1;have aC:N.1<=Q.1:=W (F N ..) (W (F _ ..) (F _ ..));have av:Q.1<=M.1:=(ax.bY Q ..).1;have aJ:M.1<=I.1:=E M ..
 have ao:I.1<=U.1:=(ax.bt I ..).1;have aj:U.1<=R.1:=gr _ _ (λ_ _=>E ..) U
 set ab:X->ℕ->X:=λm j=>
  let q:=ax.bX m vB (fi P d j) (vC P j);let y:=ax.aw q (vC P j) gp;let o:=dh y ((Z P).map (de P d j)) (vC P j);let L:=dh o ((Z P).map (dw P d j)) (fi P d j)
  (Z P).foldl (λw s=>
   let (Q'',mes):=a4 w cm (vE s)
   ax.aw (ax.aw Q'' (de P d j s) mes) (dw P d j s) mes) L
 set ai:=(Z d).foldl ab R
 have am:R.1<=ai.1:=gr (Z d) ab (λm j=>by
   dsimp only[ab];set q:=ax.bX m vB (fi P d j) (vC P j);set y:=ax.aw q (vC P j) gp;set o:=dh y ((Z P).map (de P d j)) (vC P j);set L:=dh o ((Z P).map (dw P d j)) (fi P d j);have aI:m.1<=q.1:=(ax.bY m vB (fi P d j) (vC P j)).1;have ar:q.1<=y.1:=E q (vC P j) gp;have aE:y.1<=o.1:=(ax.bt y 0 _).1;have al:o.1<=L.1:=(ax.bt o 0 _).1;refine W aI (W ar (W aE (W al ?_)))
   exact gr (Z P) (λw s=>let (Q'',mes):=a4 w cm (vE s);ax.aw (ax.aw Q'' (de P d j s) mes) (dw P d j s) mes) (λw s=>by
     dsimp only;set p:=a4 w cm (vE s);exact W (fm w cm (vE s)) (W (E p.1 (de P d j s) p.2) (E (ax.aw p.1 (de P d j s) p.2) (dw P d j s) p.2))) L) R
 have aB:=gr Y.zipIdx (dr P d) (jO P d) ai;exact W aA (W aD (W aG (W an (W aF (W au (W ap (W aH (W aC (W av (W aJ (W ao (W aj (W am aB)))))))))))))
end bL
end bF
theorem OMA.disproof:¬(type_of% @OMA.S_linear_constraint_loops_integer_termination.main):=by
 rintro⟨dec,hcomp⟩
 let f:Nat.Partrec.Code->ℕ×List (List ℤ×List ℤ×ℤ):=λc=>
  bF.hA.N (bF.bL.ep (bF.bL.cU c) (bF.bL.f2 (bF.bL.cU c)))
 have hf_comp:Computable f:=(bF.hA.iC.comp (bF.bL.iE.comp bF.bL.hz (bF.bL.iQ.comp bF.bL.hz))).to_comp
 have hiff:∀c:Nat.Partrec.Code,(c.eval 0).Dom ↔ OMA.S_linear_constraint_loops_integer_termination.NonTerminating (f c).1 (f c).2:=by
  intro c;have hwf:=bF.bL.jp c;have hreg:=bF.bL.ev (bF.bL.cU c) (bF.bL.f2 (bF.bL.cU c)) hwf
  have hℓ:1<=(bF.bL.ep (bF.bL.cU c) (bF.bL.f2 (bF.bL.cU c))).1:=by
   have h1:1<=bF.bL.bK (bF.bL.cU c).length (bF.bL.f2 (bF.bL.cU c)):=by
    dsimp[bF.bL.bK];omega
   exact le_trans h1 (bF.bL.ik _ _)
  exact(bF.bL.ii c).symm.trans ((bF.bL.ix _ _ hwf).trans (bF.hA.jY _ hℓ hreg.1))
 apply ComputablePred.halting_problem 0;refine⟨λc=>decidable_of_iff _ (hiff c).symm,?_⟩
 exact(hcomp.comp hf_comp).of_eq λc=>by
  have:(decide (OMA.S_linear_constraint_loops_integer_termination.NonTerminating (f c).1 (f c).2))=@decide ((c.eval 0).Dom) (decidable_of_iff _ (hiff c).symm):=by
   by_cases h:OMA.S_linear_constraint_loops_integer_termination.NonTerminating (f c).1 (f c).2
   . simp[h,(hiff c).mpr h]
   . simp[h,mt (hiff c).mp h]
  exact this
