import OMAStatements.S_relevant_variables_bounded_degree_boolean_functions
-- Source: https://github.com/paatai/MaximalRelevantVariables (commit 41ce784520960cafa1d8132f8fa00d0c483cbc34, Apache-2.0)
noncomputable section
open Finset Fintype Function Sum Int Real
open _root_.Nat (zero_le lt_two_pow_self one_le_two_pow findGreatest le_findGreatest findGreatest_spec sSup_mem sub_le even_iff odd_iff find find_spec find_min' le_add_left le_one_iff_eq_zero_or_eq_one pow_le_pow_left sInf_mem)
abbrev Z:=ℤˣ
abbrev O:=ℝ
abbrev Y:=Finset
abbrev I(a:Type*):=a->ℤˣ
abbrev dE:=DecidableEq
abbrev fT:=Fintype
section
abbrev QW:=@Nonempty
abbrev QX:=@Function.Embedding.inl
abbrev QY:=@Function.Embedding.inr
open Finset renaming mem_image->WW
abbrev WX:=@Function.Injective
abbrev WY:=@inferInstance
abbrev WZ:=@congrArg
abbrev WK:=@_root_.mul_eq_zero
variable {ι:Type*} [fT ι] [dE ι] {κ:Type*} [fT κ] [dE κ]
open _root_.Nat renaming cast_sub->va,pow_le_pow_right->vb,one_le_two_pow->vc,le_induction->vd,lt_or_ge->ve,cast_sum->vf,mul_le_mul_right->vg,find->vh,strong_induction_on->vi,mul_le_mul_left->vj,cast_nonneg->vk,eq_zero_or_pos->vl,add_sub_cancel->vm,pow_le_pow_iff_right->vn,cast_zero->vo,zero_le->vp,sub_self->vq,le_of_mul_le_mul_left->vr,findGreatest_spec->vs,le_findGreatest->vt,sub_le->vu,le_of_mul_le_mul_right->vv,find_spec->vw,find_min->vx,pow_right_injective->vy,eq_of_mul_eq_mul_left->vz,findGreatest->vA,pow_le_pow_left->vB,cast_one->vC,le_floor->vD,mul_le_mul->vE,sSup_mem->vF,even_or_odd->vG,cast_pos->vH,le_add_left->vI,mul_pos->vJ,one_pos->vK,lt_two_pow_self->vL,cast_ofNat->vM,cast_le->vN
open Fintype renaming card->fc
open Finset renaming mem_filter->lE,sum_congr->lH,mem_sdiff->lJ,mem_univ->lK,disjoint_left->lL,card_le_card->lM,mem_singleton->lN,sum_add_distrib->lO,card_insert_of_notMem->lP,sum_le_sum_of_subset_of_nonneg->lU,mul_sum->lV,sum_le_sum->lY,nonempty_iff_ne_empty->ma,sum_const->mb,mem_insert->mc,mem_insert_self->md,mem_insert_of_mem->mh,card_pos->mj,sum_eq_single->mo,prod_congr->mq,mem_inter->ms,card_map->mu,card_univ->mv,sum_eq_zero->mw,sum_filter->my,card_union_of_disjoint->mA,card_union_le->mD,mem_map->mF,sdiff_subset->mG,mem_symmDiff->mI,prod_mul_distrib->mJ,exists_ne_zero_of_sum_ne_zero->mL,not_disjoint_iff->mN,sum_comm->mO,card_sdiff_add_card_eq_card->mP,card_filter_add_card_filter_not->mQ,card_singleton->mV,sum_sub_distrib->mW,mem_union_right->mX,mem_biUnion->mY,mem_union->na,eq_of_subset_of_card_le->nb,notMem_empty->nf,subset_univ->nh,inter_subset_right->nk,insert_erase->nl,prod_insert->nn,ne_of_mem_erase->np,card_sdiff_add_card_inter->nw,sum_mul->nx,card_erase_of_mem->ny,sum_nonneg->nA,single_le_sum->nB,natCast_card_filter->nC,filter_mem_eq_inter->nD,prod_ne_zero_iff->nF,card_eq_sum_ones->nG,univ_inter->nK,sum_neg_distrib->nM,mem_erase->nN,sdiff_union_inter->nQ,inter_subset_left->nR,prod_const->nT,card_filter->nV,mem_map_equiv->oc,sdiff_singleton_eq_erase->od,card_pair->oi,disjoint_of_subset_left->ok,erase_insert->oo,map_injective->os,sum_nbij->ot,sum_ite_mem->ow,card_erase_lt_of_mem->oy,union_subset->oA,induction_on->oB,mem_compl->oD,sdiff_disjoint->oE,disjoint_right->oF,erase_eq_of_notMem->oG,sum_div->oH,card_image_le->oL,sum_boole->oN,mem_of_mem_erase->oP,mem_coe->oQ,sum_subset->oR,notMem_erase->oW,card_le_univ->oX,card_eq_zero->oY,inr_mem_disjSum->pa,inl_mem_disjSum->pb,mul_prod_erase->ph,prod_pair->pl,add_sum_erase->pn,card_empty->po,prod_ite_mem->pt,prod_eq_zero->pu,erase_subset->pw,card_lt_card->px
open Function renaming update_of_ne->lF,update->lI,update_self->mi,update_eq_self->mz,update_comm->ov,update_idem->pg,update_apply->ps
open Fintype renaming card_units_int->no,card_coe->nr,sum_prod_type->nO,card_fin->nZ,card_fun->oM,sum_sum_type->oV,card_sum->pf
open Sum renaming inl_injective->nm,elim_inl->nL,inl_ne_inr->nU,elim_lam_const_lam_const->oe,inr_ne_inl->oS
open _root_.Int renaming units_eq_one_or->lQ,units_ne_iff_eq_neg->lW,units_mul_self->lZ
open Real renaming rpow_le_rpow_of_exponent_le->ns,rpow_lt_rpow_of_exponent_lt->nS,rpow_natCast->nY,rpow_add->pp
abbrev lG:=@mul_le_mul_of_nonneg_left
abbrev lR:=@if_pos
abbrev lS:=@if_neg
abbrev lT:=@mul_le_mul_of_nonneg_right
abbrev lX:=@nsmul_eq_mul
abbrev me:=@mul_zero
abbrev mf:=@true_and
abbrev mg:=@mul_assoc
abbrev ml:=@one_mul
abbrev mm:=@mul_one
abbrev mn:=@zero_mul
abbrev mr:=@le_antisymm
abbrev mx:=@pow_succ
abbrev mB:=@two_ne_zero
abbrev mC:=@mul_ne_zero
abbrev mE:=@pow_add
abbrev mH:=@neg_neg
abbrev mK:=@neg_one_pow_eq_pow_mod_two
abbrev mM:=@mul_nonneg
abbrev mS:=@mul_comm
abbrev mT:=@pow_ne_zero
abbrev mU:=@mem_union_left
abbrev mZ:=@sq_nonneg
abbrev nc:=@neg_mul
abbrev nd:=@zero_add
abbrev ng:=@div_le_div_of_nonneg_right
abbrev ni:=@div_le_div_of_nonneg_left
abbrev nj:=@add_zero
abbrev nq:=@mul_left_cancel
abbrev nt:=@subset_rfl
abbrev nu:=@lt_of_lt_of_le
abbrev nv:=@not_le
abbrev nz:=@right_ne_zero_of_mul
abbrev nE:=@le_rfl
abbrev nH:=@mul_lt_mul_of_pos_right
abbrev nI:=@smul_eq_mul
abbrev nJ:=@sum_filter_add_sum_filter_not
abbrev nP:=@dif_neg
abbrev nW:=@pow_le_pow_of_le_one
abbrev nX:=@dif_pos
abbrev oa:=@mul_left_comm
abbrev ob:=@mul_div_assoc
abbrev og:=@disjoint_of_subset_right
abbrev oh:=@mul_pow
abbrev oj:=@div_ne_zero
abbrev ol:=@two_pos
abbrev om:=@mem_powerset
abbrev op:=@card_insert_le
abbrev oq:=@not_or
abbrev ou:=@ite_true
abbrev ox:=@sum_eq_single_of_mem
abbrev oz:=@imp_congr_right
abbrev oC:=@forall_congr
abbrev oI:=@not_not
abbrev oJ:=@one_ne_zero
abbrev oK:=@iff_of_true
abbrev oO:=@mul_mul_mul_comm
abbrev oT:=@div_nonneg
abbrev oU:=@div_le_one
abbrev oZ:=@pow_eq_zero_iff
abbrev pc:=@sub_zero
abbrev pd:=@le_trans
abbrev pe:=@if_congr
abbrev pj:=@pow_mul
abbrev pk:=@mul_neg
abbrev pm:=@ite_false
abbrev pq:=@pow_zero
abbrev pr:=@le_of_eq
abbrev pv:=@iff_of_false
section
abbrev Cube (n:ℕ):Type:=Fin n->Z
abbrev BooleanFunction (n:ℕ):Type:=Cube n->Z
def kZ {n:ℕ} (T:Y (Fin n)) (x:Cube n):O:=∏ j∈T,((x j:ℤ):O)
def ea {n:ℕ} (f:BooleanFunction n) (T:Y (Fin n)):O:=(2^n:O)⁻¹*∑ x:Cube n,((f x:ℤ):O)*kZ T x
def J2 {n:ℕ} (f:BooleanFunction n):Y (Y (Fin n)):=univ.filter fun T=>ea f T≠0
def jQ {n:ℕ} (f:BooleanFunction n):ℕ:=(J2 f).sup Finset.card
def jR {n:ℕ} (f:BooleanFunction n) (i:Fin n):Prop:=∃ x:Cube n,f (lI x i (-x i))≠f x
open Classical in
def ci {n:ℕ} (f:BooleanFunction n):Y (Fin n):=univ.filter fun i=>jR f i
def A4 (d:ℕ):Set ℕ:={v5 | ∃ n:ℕ,1<=n/\∃ f:BooleanFunction n,jQ f<=d/\(ci f).card=v5}
def cj (d:ℕ):ℕ:=sSup (A4 d)
end
section
def sG (u:Z):O:=((u:ℤ):O)
@[simp] lemma j3:sG 1=1:=by simp[sG]
@[simp] lemma m5 (u:Z):sG (-u)=-sG u:=by simp[sG]
lemma n3 (u v:Z):sG (u*v)=sG u*sG v:=by simp[sG]
lemma l8 (u:Z):sG u=1\/sG u=-1:=by rcases lQ u with rfl|rfl <;> simp[sG]
@[simp] lemma m6 (u:Z):sG u*sG u=1:=by rcases l8 u with h|h <;> rw[h] <;> norm_num
@[simp] lemma ck (u:Z):sG u^2=1:=by rw[sq,m6]
lemma sgn_ne_zero (u:Z):sG u≠0:=by rcases l8 u with h|h <;> rw[h] <;> norm_num
lemma l9:WX sG:=by
 intro u v h;rcases lQ u with rfl|rfl <;> rcases lQ v with rfl|rfl;all_goals first | rfl | (exfalso;norm_num[sG] at h)
lemma d5 (u:Z):u≠-u:=by
 intro h;have:=WZ sG h;rw[m5] at this;exact sgn_ne_zero u (by linarith)
lemma c9 (u:Z) : -u≠u:=fun h=>d5 u h.symm
lemma m7 {u v:Z} (h:u≠v):sG v=-sG u:=by
 rcases lQ u with rfl|rfl <;> rcases lQ v with rfl|rfl;all_goals first | exact absurd rfl h | simp
def U (S:Y ι) (x:ι->Z):O:=∏ i∈S,sG (x i)
@[simp] lemma e5 (x:ι->Z):U ∅ x=1:=by simp[U]
lemma i3 (i:ι) (x:ι->Z):U {i} x=sG (x i):=by simp[U]
lemma y3 (S:Y ι) (x:ι->Z):U S x=∏ i,if i∈S then sG (x i) else 1:=by
 rw[U,pt univ S];simp
lemma z9 (S T:Y ι) (x:ι->Z):U S x*U T x=U (symmDiff S T) x:=by
 rw[y3,y3,y3,<- mJ];refine mq rfl fun i _=>?_;by_cases b:i∈S <;> by_cases a:i∈T <;> simp[b,a,mI]
lemma q4 (S:Y ι) (x:ι->Z):U S x*U S x=1:=by rw[z9,symmDiff_self,bot_eq_empty,e5]
lemma P8 (S:Y ι) (x:ι->Z):U S x=1\/U S x=-1:=by
 have h:=q4 S x;have:(U S x-1)*(U S x+1)=0:=by ring_nf;linarith
 rcases WK.mp this with a|a
 . left;linarith
 . right;linarith
lemma Z6 (S:Y ι) (x:ι->Z):U S x≠0:=by rcases P8 S x with h|h <;> rw[h] <;> norm_num
lemma E4 {S:Y ι} {i:ι} (b:i∈S) (x:ι->Z) (v:Z):U S (lI x i v)=sG v*U (S.erase i) x:=by
 rw[U,<- ph S _ b,mi];congr 1;refine mq rfl fun j a=>?_;rw[lF (np a)]
lemma y6 {S:Y ι} {i:ι} (b:i∉S) (x:ι->Z) (v:Z):U S (lI x i v)=U S x:=by
 refine mq rfl fun j a=>?_;rw[lF (fun h:j=i=>b (h ▸ a))]
lemma w9 {S:Y ι} {i:ι} (a:i∈S) (x:ι->Z):U S x=sG (x i)*U (S.erase i) x:=by
 rw[U,<- ph S _ a];rfl
def a4 (i:ι) (x:ι->Z):ι->Z:=lI x i (-x i)
lemma D4 (i:ι) (x:ι->Z):a4 i (a4 i x)=x:=by
 funext j;by_cases h:j=i
 . subst h;simp[a4]
 . simp[a4,lF h]
def V3 (i:ι):(ι->Z) ≃ (ι->Z) where
 toFun:=a4 i
 invFun:=a4 i
 left_inv:=D4 i
 right_inv:=D4 i
lemma m0 {S:Y ι} {i:ι} (a:i∈S) (x:ι->Z):U S (a4 i x)=-U S x:=by
 rw[a4,E4 a,w9 a x,m5];ring
lemma V4 {S:Y ι} {i:ι} (a:i∉S) (x:ι->Z):U S (a4 i x)=U S x:=y6 a x _
lemma i9 (i:ι) (g:(ι->Z)->O) (a:∀ x,g (a4 i x)=-g x):∑ x,g x=0:=by
 have h:=(V3 i).sum_comp g;simp only[V3,Equiv.coe_fn_mk,a,nM] at h;linarith
lemma m8:fc (ι->Z)=2^fc ι:=by rw[oM,no]
lemma eB (S:Y ι):∑ x:ι->Z,U S x=if S=∅ then (2:O)^fc ι else 0:=by
 split_ifs with h
 . subst h
   simp only[e5,mb,mv,m8,lX,mm];push_cast;ring
 . obtain ⟨i,a⟩:=ma.mpr h
   exact i9 i _ (m0 a)
lemma bF (S T:Y ι):∑ x:ι->Z,U S x*U T x=if S=T then (2:O)^fc ι else 0:=by
 simp_rw [z9,eB,symmDiff_eq_empty]
lemma cl (x y:ι->Z):∑ S:Y ι,U S x*U S y=if x=y then (2:O)^fc ι else 0:=by
 have h:∀ S:Y ι,U S x*U S y=∏ i∈S,(sG (x i)*sG (y i)):=by
  intro S;simp[U,mJ]
 simp_rw [h];rw[<- powerset_univ,<- prod_one_add];split_ifs with a
 . subst a
   simp only[m6,nT,mv];norm_num
 . obtain ⟨i,d⟩:∃ i,x i≠y i:=by
    by_contra hc;push Not at hc;exact a (funext hc)
   apply pu (lK i);rcases lQ (x i) with c|c <;>
    rcases lQ (y i) with b|b <;>
    simp_all [sG]
def N (φ:(ι->Z)->O) (S:Y ι):O:=((2:O)^fc ι)⁻¹*∑ x,φ x*U S x
lemma a9:(0:O)<(2:O)^fc ι:=by positivity
lemma e6:((2:O)^fc ι)≠0:=a9.ne'
lemma j7 (φ:(ι->Z)->O) (S:Y ι):∑ x,φ x*U S x=(2:O)^fc ι*N φ S:=by
 rw[N,<- mg,mul_inv_cancel₀ e6,ml]
lemma fE (φ:(ι->Z)->O) (x:ι->Z):φ x=∑ S:Y ι,N φ S*U S x:=by
 have h:∀ S:Y ι,N φ S*U S x =((2:O)^fc ι)⁻¹*∑ y,φ y*(U S y*U S x):=by
  intro S;rw[N,mg,nx];congr 1;refine lH rfl fun y _=>by ring
 simp_rw [h];rw[<- lV,mO]
 simp_rw [<- lV,cl,mul_ite,me,Finset.sum_ite_eq',lK,ou]
 field_simp
lemma Z7 {φ:(ι->Z)->O} {c:Y ι->O} (h:∀ x,φ x=∑ S,c S*U S x) (T:Y ι):N φ T=c T:=by
 have a:∑ x,φ x*U T x=∑ S,c S*∑ x,U S x*U T x:=by
  simp_rw [h,nx];rw[mO];refine lH rfl fun S _=>?_;rw[lV];refine lH rfl fun x _=>by ring
 rw[N,a]
 simp_rw [bF,mul_ite,me,Finset.sum_ite_eq',lK,ou];field_simp
lemma V5 {φ:(ι->Z)->O} (h:∀ S,N φ S=0) (x:ι->Z):φ x=0:=by
 rw[fE φ x];simp[h]
lemma q5 {φ:(ι->Z)->O} {x:ι->Z} (a:φ x≠0):∃ S,N φ S≠0:=by
 by_contra h;push Not at h;exact a (V5 h x)
lemma g8 {φ:(ι->Z)->O} {S:Y ι} (h:N φ S≠0):∃ x,φ x≠0:=by
 by_contra hc;push Not at hc;apply h;simp[N,hc]
lemma V6 (φ a:(ι->Z)->O):∑ x,φ x*a x=(2:O)^fc ι*∑ S,N φ S*N a S:=by
 have b:∑ x,φ x*a x=∑ S,N φ S*∑ x,U S x*a x:=by
  conv_lhs=>arg 2;ext x;rw[fE φ x]
  simp_rw [nx];rw[mO];refine lH rfl fun S _=>?_;rw[lV];refine lH rfl fun x _=>by ring
 rw[b,lV];refine lH rfl fun S _=>?_;have:∑ x,U S x*a x=(2:O)^fc ι*N a S:=by
  rw[<- j7];refine lH rfl fun x _=>by ring
 rw[this];ring
lemma aG (φ:(ι->Z)->O):∑ x,φ x^2=(2:O)^fc ι*∑ S,N φ S^2:=by
 simp_rw [sq];exact V6 φ φ
lemma Z8 (φ a:(ι->Z)->O) (S:Y ι):N (fun x=>φ x+a x) S=N φ S+N a S:=by
 simp only[N,add_mul,lO,mul_add]
lemma g0 (a:O) (φ:(ι->Z)->O) (S:Y ι):N (fun x=>a*φ x) S=a*N φ S:=by
 simp only[N,mg,<- lV];ring
lemma Q1 {α:Type*} (s:Y α) (φ:α->(ι->Z)->O) (S:Y ι):N (fun x=>∑ j∈s,φ j x) S=∑ j∈s,N (φ j) S:=by
 simp only[N,nx,<- lV];rw[mO]
lemma bn (S:Y ι):N (fun _=>(0:O)) S=0:=by simp[N]
lemma y7 (S T:Y ι):N (U S) T=if S=T then 1 else 0:=by
 rw[N,bF];split_ifs
 . field_simp
 . simp
def G (φ:(ι->Z)->O) (k:ℕ):Prop:=∀ S:Y ι,k<S.card->N φ S=0
lemma G.mono {φ:(ι->Z)->O} {k k':ℕ} (h:G φ k) (a:k<=k'):G φ k':=fun S b=>h S (lt_of_le_of_lt a b)
lemma G.congr {φ a:(ι->Z)->O} {k:ℕ} (h:G φ k) (hφa:∀ x,φ x=a x):G a k:=by
 have:φ=a:=funext hφa;exact this ▸ h
lemma G.add {φ a:(ι->Z)->O} {k:ℕ} (hφ:G φ k) (hψ:G a k):G (fun x=>φ x+a x) k:=fun S b=>by rw[Z8,hφ S b,hψ S b,nj]
lemma G.const_mul {φ:(ι->Z)->O} {k:ℕ} (hφ:G φ k) (a:O):G (fun x=>a*φ x) k:=fun S b=>by rw[g0,hφ S b,me]
lemma G.sum {α:Type*} {s:Y α} {φ:α->(ι->Z)->O} {k:ℕ} (h:∀ j∈s,G (φ j) k):G (fun x=>∑ j∈s,φ j x) k:=fun S b=>by
 rw[Q1];exact mw fun j a=>h j a S b
lemma l1 (k:ℕ):G (fun _:ι->Z=>(0:O)) k:=fun S _=>bn S
lemma i5 (S:Y ι):G (U S) S.card:=fun T b=>by
 have a:S≠T:=by
  rintro rfl;exact lt_irrefl _ b
 simp[y7,a]
lemma dC (c:O) (k:ℕ):G (fun _:ι->Z=>c) k:=by
 have h:=(i5 (∅:Y ι)).const_mul c;refine (h.congr fun x=>by simp).mono (by simp)
lemma ff (S T:Y ι):(symmDiff S T).card<=S.card+T.card:=by
 calc (symmDiff S T).card<=(S∪T).card:=lM (by
       intro i a;rw[mI] at a;rw[na];tauto)
  _ <= S.card+T.card:=mD S T
lemma G.mul {φ c:(ι->Z)->O} {a b:ℕ} (hφ:G φ a) (hψ:G c b):G (fun x=>φ x*c x) (a+b):=by
 have d:∀ x,φ x*c x =∑ S:Y ι,∑ T:Y ι,N φ S*N c T*U (symmDiff S T) x:=by
  intro x;rw[fE φ x,fE c x,Finset.sum_mul_sum];refine lH rfl fun S _=>lH rfl fun T _=>?_;rw[<- z9];ring
 refine G.congr ?_ (fun x=>(d x).symm);refine G.sum fun S _=>G.sum fun T _=>?_;by_cases i:N φ S=0
 . exact (l1 _).congr fun x=>by rw[i];ring
 by_cases g:N c T=0
 . exact (l1 _).congr fun x=>by rw[g];ring
 have f:S.card<=a:=by
  by_contra h;exact i (hφ S (nv.mp h))
 have e:T.card<=b:=by
  by_contra h;exact g (hψ T (nv.mp h))
 exact ((i5 _).mono ((ff S T).trans (Nat.add_le_add f e))).const_mul _
lemma l2 (e:ι ↪ κ) (S:Y ι) (w:κ->Z):U S (fun i=>w (e i))=U (S.map e) w:=by
 rw[U,U,prod_map]
lemma G.comp_embedding {φ:(ι->Z)->O} {k:ℕ} (hφ:G φ k) (e:ι ↪ κ):G (fun w:κ->Z=>φ (fun i=>w (e i))) k:=by
 have a:∀ w:κ->Z,φ (fun i=>w (e i))=∑ S:Y ι,N φ S*U (S.map e) w:=by
  intro w;rw[fE φ]
  simp_rw [l2]
 refine G.congr ?_ (fun w=>(a w).symm);refine G.sum fun S _=>?_;by_cases c:N φ S=0
 . exact (l1 _).congr fun x=>by rw[c];ring
 have b:S.card<=k:=by
  by_contra h;exact c (hφ S (nv.mp h))
 exact ((i5 _).mono (by rw[mu];exact b)).const_mul _
end
section
def a8 (A:Y ι) (a y:ι->Z):ι->Z:=fun j=>if j∈A then a j else y j
lemma gk (S A:Y ι) (a y:ι->Z):U S (a8 A a y)=U (S∩A) a*U (S \ A) y:=by
 rw[y3,y3,y3,<- mJ];refine mq rfl fun i _=>?_;by_cases b:i∈S <;> by_cases c:i∈A <;> simp[a8,b,c]
lemma d6 (φ:(ι->Z)->O) (A:Y ι) (a:ι->Z) (v6:Y ι):N (fun y=>φ (a8 A a y)) v6 =∑ S∈univ.filter (fun S=>S \ A=v6),N φ S*U (S∩A) a:=by
 have b:(fun y=>φ (a8 A a y)) =fun y=>∑ S:Y ι,(N φ S*U (S∩A) a)*U (S \ A) y:=by
  funext y;rw[fE φ];refine lH rfl fun S _=>?_;rw[gk];ring
 rw[b,Q1,my];refine lH rfl fun S _=>?_;rw[g0,y7];split_ifs <;> ring
lemma F0 (S T:Y ι):S \ Tᶜ=S∩T:=by
 ext i;simp
def E (i:ι) (φ:(ι->Z)->O) (x:ι->Z):O:=(φ (lI x i 1) - φ (lI x i (-1)))/2
lemma cm (i:ι) (g:Y ι->O):∑ T:Y ι,(if i∈T then g T else 0) =∑ S:Y ι,(if i∈S then 0 else g (insert i S)):=by
 rw[<- my,sum_ite,sum_const_zero,nd]
 symm;refine sum_nbij' (fun S=>insert i S) (fun T=>T.erase i) ?_ ?_ ?_ ?_ ?_
 . intro S b
   simp
 . intro T a
   simp
 . intro S b
   simp only[lE,lK,mf] at b;exact oo b
 . intro T a
   simp only[lE,lK,mf] at a;exact nl a
 . intro S _
   rfl
lemma U7 (i:ι) (φ:(ι->Z)->O) (x:ι->Z):E i φ x=∑ S:Y ι,(if i∈S then 0 else N φ (insert i S))*U S x:=by
 have c:E i φ x =∑ T:Y ι,(if i∈T then N φ T*U (T.erase i) x else 0):=by
  rw[E,fE φ (lI x i 1),fE φ (lI x i (-1)),<- mW,oH]
  refine lH rfl fun T _=>?_;split_ifs with a
  . rw[E4 a,E4 a]
    simp only[j3,m5];ring
  . rw[y6 a,y6 a]
    ring
 rw[c,cm];refine lH rfl fun S _=>?_;split_ifs with b
 . ring
 . rw[oo b]
lemma q1 (i:ι) (φ:(ι->Z)->O) (S:Y ι):N (E i φ) S=if i∈S then 0 else N φ (insert i S):=Z7 (U7 i φ) S
lemma G.deriv {φ:(ι->Z)->O} {k:ℕ} (h:G φ k) (i:ι):G (E i φ) (k-1):=by
 intro S b;rw[q1];split_ifs with a
 . rfl
 . apply h
   rw[lP a];omega
lemma U8 (i:ι) (φ:(ι->Z)->O):∑ x,E i φ x^2 =(2:O)^fc ι*∑ T:Y ι,(if i∈T then N φ T^2 else 0):=by
 rw[aG,cm];congr 1;refine lH rfl fun S _=>?_;rw[q1];split_ifs <;> ring
lemma s9 (i:ι) (φ:(ι->Z)->O):(∃ x,E i φ x≠0)↔∃ T,i∈T/\N φ T≠0:=by
 constructor
 . rintro ⟨x,c⟩
   obtain ⟨S,a⟩:=q5 c;rw[q1] at a;split_ifs at a with e
   . exact absurd rfl a
   . exact ⟨insert i S,md i S,a⟩
 . rintro ⟨T,b,d⟩
   apply g8 (S:=T.erase i);simp[q1,nl b,d]
lemma j8 {φ:(ι->Z)->O} {k:ℕ} (hφ:G φ k) {x₀:ι->Z} (hx₀:φ x₀≠0):2^fc ι<=2^k*(univ.filter fun x=>φ x≠0).card:=by
 obtain ⟨S₀,hS₀⟩:=q5 hx₀;have hne:(univ.filter fun S:Y ι=>N φ S≠0).Nonempty:=⟨S₀,by simp[hS₀]⟩
 obtain ⟨T,l,a⟩:=exists_max_image _ Finset.card hne;simp only[lE,lK,mf] at l a;have j:T.card<=k:=by
  by_contra h;exact l (hφ T (nv.mp h))
 have f:∀ z:ι->Z,∃ y,φ (a8 Tᶜ z y)≠0:=by
  intro z;have b:N (fun y=>φ (a8 Tᶜ z y)) T=N φ T:=by
   rw[d6,mo T]
   . rw[inter_compl,e5,mm]
   . intro S n m
     simp only[lE,lK,mf] at n;rw[F0] at n;have c:T⊆S:=by
      rw[<- n];exact nR
     have g:T.card<S.card:=px (Finset.ssubset_iff_subset_ne.mpr ⟨c,fun h=>m h.symm⟩)
     by_cases d:N φ S=0
     . simp[d]
     . exact absurd (a S d) (nv.mpr g)
   . intro h
     simp at h
  exact g8 (b ▸ l)
 choose y p using f;let ext:({i // i∉T}->Z)->(ι->Z):=fun w i=>if h:i∈T then 1 else w ⟨i,h⟩;let e:({i // i∉T}->Z)->(ι->Z):=fun w=>a8 Tᶜ (ext w) (y (ext w));have hcard:(univ:Y ({i // i∉T}->Z)).card <=(univ.filter fun x=>φ x≠0).card:=by
  apply card_le_card_of_injOn e
  . intro w _
    simp only[oQ,lE,lK,mf];exact p _
  . intro w _ w' _ h
    funext ⟨i,q⟩;have:=congrFun h i;simpa[e,a8,ext,q] using this
 have hc:(univ:Y ({i // i∉T}->Z)).card=2^(fc ι - T.card):=by
  rw[mv,oM,no,card_subtype_compl,nr]
 have r:T.card<=fc ι:=oX T
 calc 2^fc ι=2^T.card*2^(fc ι - T.card):= by
       rw[<- mE];congr 1;omega
  _ <= 2^k*(univ.filter fun x=>φ x≠0).card:=vE (vb (by norm_num) j) (hc ▸ hcard)
end
section
def X (f:(ι->Z)->Z):(ι->Z)->O:=fun x=>sG (f x)
def iR (f:(ι->Z)->Z) (i:ι):Prop:=∃ x,f (lI x i (-x i))≠f x
open Classical in
def M (f:(ι->Z)->Z):Y ι:=univ.filter fun i=>iR f i
lemma mR {f:(ι->Z)->Z} {i:ι}:i∈M f↔iR f i:=by simp[M]
lemma iA (f:(ι->Z)->Z) (x:ι->Z):X f x^2=1:=ck _
lemma N8 (f:(ι->Z)->Z):∑ S,N (X f) S^2=1:=by
 have h:=aG (X f);simp only[iA,mb,mv,m8,lX,mm] at h
 push_cast at h;have a:=a9 (ι:=ι);field_simp at h;linarith
lemma u8 (f:(ι->Z)->Z) (i:ι) (x:ι->Z):E i (X f) x =(sG (f (lI x i 1))-sG (f (lI x i (-1))))/2:=rfl
lemma B7 (f:(ι->Z)->Z) (i:ι) (x:ι->Z):E i (X f) x=0\/E i (X f) x=1\/E i (X f) x=-1:=by
 rw[u8];rcases l8 (f (lI x i 1)) with b|b <;>
  rcases l8 (f (lI x i (-1))) with a|a <;>
  rw[b,a] <;> norm_num
lemma k2 (f:(ι->Z)->Z) (i:ι) (x:ι->Z):E i (X f) x≠0↔f (lI x i 1)≠f (lI x i (-1)):=by
 rw[u8,Ne,div_eq_zero_iff,sub_eq_zero];constructor
 . intro h h'
   exact h (Or.inl (by rw[h']))
 . rintro h (h' | h')
   . exact h (l9 h')
   . norm_num at h'
lemma fQ (f:(ι->Z)->Z) (i:ι) (x:ι->Z):E i (X f) x^2=if E i (X f) x=0 then 0 else 1:=by
 rcases B7 f i x with h|h|h <;> rw[h] <;> norm_num
lemma a5 (f:(ι->Z)->Z) (i:ι):iR f i↔∃ x,E i (X f) x≠0:=by
 simp only[k2];constructor
 . rintro ⟨x,b⟩
   refine ⟨x,?_⟩;rcases lQ (x i) with h|h
   . have a:lI x i 1=x:=by rw[<- h,mz]
     rw[h] at b;rw[a];exact b.symm
   . have a:lI x i (-1)=x:=by rw[<- h,mz]
     rw[h,mH] at b;rw[a];exact b
 . rintro ⟨x,b⟩
   refine ⟨lI x i 1,?_⟩;rw[mi,pg];exact fun h=>b h.symm
lemma E5 (f:(ι->Z)->Z) (i:ι):iR f i↔∃ T,i∈T/\N (X f) T≠0:=by
 rw[a5,s9]
lemma i8 {f:(ι->Z)->Z} {T:Y ι} (b:N (X f) T≠0) {i:ι} (a:i∈T):i∈M f:=mR.mpr ((E5 f i).mpr ⟨T,a,b⟩)
lemma O6 {f:(ι->Z)->Z} {d:ℕ} (hf:G (X f) d) {S:Y ι} (a:N (X f) S≠0):S.card<=d:=by
 by_contra h;exact a (hf S (nv.mp h))
lemma E6 (f:(ι->Z)->Z) (i:ι):∑ x,E i (X f) x^2=((univ.filter fun x=>E i (X f) x≠0).card:O):=by
 simp_rw [fQ];rw[nV];push_cast;refine lH rfl fun x _=>?_;split_ifs <;> simp_all
lemma iM (f:(ι->Z)->Z) {d:ℕ} (hf:G (X f) d) {i:ι} (g:iR f i):1<=(2:O)^(d-1)*∑ T:Y ι,(if i∈T then N (X f) T^2 else 0):=by
 obtain ⟨x₀,hx₀⟩:=(a5 f i).mp g;have c:=j8 (hf.deriv i) hx₀;have b:=U8 i (X f);rw[E6] at b;have a:((2:O)^fc ι) <=(2:O)^(d-1)*((univ.filter fun x=>E i (X f) x≠0).card:O):=by
  exact_mod_cast c
 rw[b] at a;have e:=a9 (ι:=ι);nlinarith
lemma bo (g:Y ι->O):∑ i,∑ T:Y ι,(if i∈T then g T else 0)=∑ T:Y ι,(T.card:O)*g T:=by
 rw[mO];refine lH rfl fun T _=>?_;rw[ow,nK,mb,lX]
lemma V7 (f:(ι->Z)->Z) {d:ℕ} (hf:G (X f) d):∑ i,∑ T:Y ι,(if i∈T then N (X f) T^2 else 0)<=d:=by
 rw[bo]
 calc ∑ T:Y ι,(T.card:O)*N (X f) T^2 <= ∑ T:Y ι,(d:O)*N (X f) T^2:= by
       refine lY fun T _=>?_;by_cases a:N (X f) T=0
       . simp[a]
       . have:=O6 hf a
         have:(T.card:O)<=d:=by exact_mod_cast this
         nlinarith [mZ (N (X f) T)]
  _ = d:=by rw[<- lV,N8,mm]
lemma V8 (f:(ι->Z)->Z) {d:ℕ} (hf:G (X f) d):(M f).card<=d*2^(d-1):=by
 have g:((M f).card:O) <=(2:O)^(d-1)*∑ i∈M f,∑ T:Y ι,(if i∈T then N (X f) T^2 else 0):=by
  rw[lV]
  calc ((M f).card:O)=∑ i∈M f,(1:O):=by simp
   _ <= _:=lY fun i b=>iM f hf (mR.mp b)
 have e:∑ i∈M f,∑ T:Y ι,(if i∈T then N (X f) T^2 else 0) <=∑ i,∑ T:Y ι,(if i∈T then N (X f) T^2 else 0):=by
  apply lU (nh _);intro i _ _;exact nA fun T _=>by split_ifs <;> positivity
 have c:=V7 f hf;have:((M f).card:O)<=(d:O)*2^(d-1):=by
  have a:(0:O)<=2^(d-1):=by positivity
  nlinarith
 exact_mod_cast this
def comap (e:ι ≃ κ) (f:(ι->Z)->Z):(κ->Z)->Z:=fun w=>f (fun i=>w (e i))
lemma G.comap {f:(ι->Z)->Z} {d:ℕ} (hf:G (X f) d) (e:ι ≃ κ):G (X (comap e f)) d:=hf.comp_embedding e.toEmbedding
lemma Z9 (e:ι ≃ κ) (f:(ι->Z)->Z) (i:ι):iR (comap e f) (e i)↔iR f i:=by
 have a:∀ (w:κ->Z) (v:Z),(fun j=>lI w (e i) v (e j))=lI (fun j=>w (e j)) i v:=by
  intro w v;exact update_comp_eq_of_injective w e.injective i v
 constructor
 . rintro ⟨w,d⟩
   refine ⟨fun j=>w (e j),?_⟩;simpa[comap,a] using d
 . rintro ⟨x,c⟩
   refine ⟨fun k=>x (e.symm k),?_⟩;simp only[comap];convert c using 2
   . funext j
     by_cases b:j=i
     . subst b
       simp
     . rw[lF (e.injective.ne b),lF b]
       simp
   . funext j
     simp
lemma iN (e:ι ≃ κ) (f:(ι->Z)->Z):M (comap e f)=(M f).map e.toEmbedding:=by
 ext k;rw[oc,mR,mR,<- Z9 e f,Equiv.apply_symm_apply]
lemma y8 (e:ι ≃ κ) (f:(ι->Z)->Z):(M (comap e f)).card=(M f).card:=by
 rw[iN,mu]
lemma N9 {n:ℕ} (f:BooleanFunction n) (T:Y (Fin n)):ea f T=N (X f) T:=by
 simp[ea,N,kZ,U,X,sG,nZ]
lemma P9 {n:ℕ} (f:BooleanFunction n) (d:ℕ):jQ f<=d↔G (X f) d:=by
 constructor
 . intro h S c
   by_contra hne;have a:S∈J2 f:=by simp[J2,N9,hne]
   have:=le_sup (f:=Finset.card) a;unfold jQ at h;omega
 . intro h
   apply Finset.sup_le;intro S c;simp only[J2,lE,lK,mf,N9] at c
   by_contra b;exact c (h S (nv.mp b))
lemma D8 {n:ℕ} (f:BooleanFunction n):ci f=M f:=by
 ext i;rw[mR];simp only[ci,lE,lK,mf];rfl
lemma K6 (d:ℕ):BddAbove (A4 d):=by
 refine ⟨d*2^(d-1),?_⟩
 rintro v5 ⟨n,-,f,hf,rfl⟩;rw[D8];exact V8 f ((P9 f d).mp hf)
lemma aH (d:ℕ):(A4 d).Nonempty:=by
 refine ⟨_,1,nE,fun _=>1,?_,rfl⟩;rw[P9];exact (dC 1 d).congr fun x=>by simp[X,sG]
lemma fR (d:ℕ):cj d∈A4 d:=vF (aH d) (K6 d)
lemma gl {d v5:ℕ} (h:v5∈A4 d):v5<=cj d:=le_csSup (K6 d) h
def R (d:ℕ):ℕ:=cj d
lemma cR (f:(ι->Z)->Z) {d:ℕ} (hf:G (X f) d):(M f).card<=R d:=by
 rcases vl (fc ι) with c|b
 . have:IsEmpty ι:=card_eq_zero_iff.mp c
   have:M f=∅:=eq_empty_of_forall_notMem fun i=>isEmptyElim i;simp[this]
 . let e:=equivFin ι
   have a:(M (comap e f)).card∈A4 d:=⟨fc ι,b,comap e f,(P9 _ d).mpr (hf.comap e),by rw[D8]⟩
   rw[y8] at a;exact gl a
lemma eX (d:ℕ):∃ (n:ℕ) (f:BooleanFunction n),G (X f) d /\ (M f).card=R d:=by
 obtain ⟨n,-,f,hf,hcard⟩:=fR d;exact ⟨n,f,(P9 f d).mp hf,by rw[<- D8];exact hcard⟩
lemma gm {d v8:ℕ} (h:∀ (n:ℕ) (f:BooleanFunction n),G (X f) d->(M f).card<=v8):R d<=v8:=by
 obtain ⟨n,f,hf,hcard⟩:=eX d;rw[<- hcard];exact h n f hf
lemma gn {d:ℕ} (a:1<=d):1<=R d:=by
 let f:BooleanFunction 1:=fun x=>x 0;have hdeg:G (X f) d:=by
  have h:=i5 ({0}:Y (Fin 1));rw[mV] at h;exact (h.congr fun x=>by simp[X,f,i3]).mono a
 have hrel:(0:Fin 1)∈M f:=by
  rw[mR];refine ⟨fun _=>1,?_⟩;simp only[f,mi];exact c9 1
 have b:1<=(M f).card:=mj.mpr ⟨0,hrel⟩;exact b.trans (cR f hdeg)
end
section
open Classical in
def a1 (φ:(ι->Z)->O) (y:ι):ℕ:=(univ.filter fun S:Y ι=>y∈S/\N φ S≠0).sup Finset.card
def d7 (φ:(ι->Z)->O) (y:ι):Prop:=∃ S,y∈S/\N φ S≠0
open Classical in
def a7 (φ:(ι->Z)->O) (y:ι):O:=if d7 φ y then (1/2:O)^a1 φ y else 0
lemma d9 {φ:(ι->Z)->O} {y:ι} {S:Y ι} (a:y∈S) (b:N φ S≠0):S.card<=a1 φ y:=by
 classical
 unfold a1;exact le_sup (f:=Finset.card) (by simp[a,b])
lemma w4 {φ:(ι->Z)->O} {y:ι} {m:ℕ} (h:∀ S,y∈S->N φ S≠0->S.card<=m):a1 φ y<=m:=by
 classical
 unfold a1;refine Finset.sup_le fun S a=>?_;simp only[lE,lK,mf] at a;exact h S a.1 a.2
lemma o4 {φ:(ι->Z)->O} {y:ι} (d:d7 φ y):∃ S,y∈S/\N φ S≠0/\S.card=a1 φ y:=by
 classical
 obtain ⟨T,b,e⟩:=d;have hne:(univ.filter fun S:Y ι=>y∈S/\N φ S≠0).Nonempty:=⟨T,by simp[b,e]⟩
 obtain ⟨S,c,a⟩:=exists_mem_eq_sup _ hne Finset.card;simp only[lE,lK,mf] at c;exact ⟨S,c.1,c.2,by unfold a1;rw[a]⟩
lemma d8 {φ:(ι->Z)->O} {d:ℕ} (hφ:G φ d) (y:ι):a1 φ y<=d:=w4 fun S _ a=>by
  by_contra h;exact a (hφ S (nv.mp h))
lemma o0 (φ:(ι->Z)->O) (y:ι):0<=a7 φ y:=by
 unfold a7;split_ifs <;> positivity
lemma e9 {φ:(ι->Z)->O} {y:ι} (a:d7 φ y):a7 φ y=(1/2:O)^a1 φ y:=by
 simp[a7,a]
lemma f5 {φ:(ι->Z)->O} {y:ι} (a:¬ d7 φ y):a7 φ y=0:=by simp[a7,a]
lemma b0 (f:(ι->Z)->Z) (y:ι):d7 (X f) y↔y∈M f:=by
 rw[mR,E5];rfl
def Y6 (φ:(ι->Z)->O) (j:ι) (v:Z):(ι->Z)->O:=fun x=>φ (lI x j v)
lemma iO (φ:(ι->Z)->O) (j:ι) (v:Z):Y6 φ j v=fun x=>φ (a8 {j} (fun _=>v) x):=by
 funext x;simp only[Y6];congr 1;funext i;by_cases h:i=j
 . subst h
   simp[a8]
 . simp[a8,h]
lemma u9 (φ:(ι->Z)->O) (j:ι) (v:Z) (S:Y ι):N (Y6 φ j v) S =if j∈S then 0 else N φ S+sG v*N φ (insert j S):=by
 rw[iO,d6];by_cases a:j∈S
 . rw[lR a]
   refine mw fun T d=>?_;simp only[lE,lK,mf] at d;exfalso;rw[<- d] at a;simp at a
 . rw[lS a]
   have b:univ.filter (fun T:Y ι=>T \ {j}=S)={S,insert j S}:=by
    ext T;simp only[lE,lK,mf,mc,lN]
    constructor
    . intro h
      by_cases c:j∈T
      . right
        rw[<- h,od,nl c]
      . left
        rw[<- h,od,oG c]
    . rintro (rfl|rfl)
      . rw[od,oG a]
      . rw[od,oo a]
   rw[b,sum_pair (ne_insert_of_notMem S S a)];have g:S∩{j}=∅:=by
    ext i;simp only[ms,lN,nf,iff_false,not_and]
    rintro e rfl;exact a e
   have f:insert j S∩{j}={j}:=by
    ext i;simp only[ms,mc,lN];constructor
    . exact fun h=>h.2
    . intro h
      exact ⟨Or.inl h,h⟩
   rw[g,f,e5,i3];ring
lemma aI (φ:(ι->Z)->O) (j y:ι) (v:Z):a1 (Y6 φ j v) y<=a1 φ y:=by
 refine w4 fun S a b=>?_;rw[u9] at b;split_ifs at b with c
 . exact absurd rfl b
 . by_cases d:N φ S=0
   . rw[d,nd] at b
     have e:N φ (insert j S)≠0:=fun h=>b (by rw[h,me]);have:=d9 (mh a) e;rw[lP c] at this;omega
   . exact d9 a d
lemma eb (φ:(ι->Z)->O) {j y:ι} (q:j≠y):a7 φ y<=(a7 (Y6 φ j 1) y+a7 (Y6 φ j (-1)) y)/2:=by
 by_cases s:d7 φ y
 swap
 . rw[f5 s]
   have:=o0 (Y6 φ j 1) y;have:=o0 (Y6 φ j (-1)) y;linarith
 rw[e9 s];have c:∀ m n:ℕ,m<=n->(1/2:O)^n<=(1/2:O)^m:=fun m n h =>
  nW (by norm_num) (by norm_num) h
 by_cases k:d7 (Y6 φ j 1) y <;> by_cases l:d7 (Y6 φ j (-1)) y
 . rw[e9 k,e9 l]
   have r:=c _ _ (aI φ j y 1);have t:=c _ _ (aI φ j y (-1));linarith
 ·
  rw[e9 k,f5 l];have e:a1 (Y6 φ j 1) y+1<=a1 φ y:=by
   obtain ⟨S,a,d,hcard⟩:=o4 k;rw[u9] at d;split_ifs at d with b
   . exact absurd rfl d
   . have i:N (Y6 φ j (-1)) S=0:=by
      by_contra h;exact l ⟨S,a,h⟩
     rw[u9,lS b,m5,j3] at i;have f:N φ (insert j S)≠0:=by
      intro h;rw[h] at d i;simp at d i;exact d i
     have:=d9 (mh a) f;rw[lP b] at this;omega
  have r:=c _ _ e;rw[mx] at r;linarith
 . rw[f5 k,e9 l]
   have e:a1 (Y6 φ j (-1)) y+1<=a1 φ y:=by
    obtain ⟨S,a,d,hcard⟩:=o4 l;rw[u9] at d;split_ifs at d with b
    . exact absurd rfl d
    . have g:N (Y6 φ j 1) S=0:=by
       by_contra h;exact k ⟨S,a,h⟩
      rw[u9,lS b,j3] at g;rw[m5,j3] at d;have f:N φ (insert j S)≠0:=by
       intro h;rw[h] at d g;simp at d g;exact d g
      have:=d9 (mh a) f;rw[lP b] at this;omega
   have r:=c _ _ e;rw[mx] at r;linarith
 . exfalso
   obtain ⟨S,a,d⟩:=s;by_cases b:j∈S
   . have p:N (Y6 φ j 1) (S.erase j)≠0 \/
       N (Y6 φ j (-1)) (S.erase j)≠0:=by
      by_contra hc;push Not at hc;rw[u9,lS (oW j S),nl b,j3] at hc
      rw[u9,lS (oW j S),nl b,m5,j3] at hc
      apply d;linarith [hc.1,hc.2]
     rcases p with h|h
     . exact k ⟨S.erase j,nN.mpr ⟨q.symm,a⟩,h⟩
     . exact l ⟨S.erase j,nN.mpr ⟨q.symm,a⟩,h⟩
   . have p:N (Y6 φ j 1) S≠0\/N (Y6 φ j (-1)) S≠0:=by
      by_contra hc;push Not at hc;rw[u9,lS b,j3] at hc;rw[u9,lS b,m5,j3] at hc;apply d;linarith [hc.1,hc.2]
     rcases p with h|h
     . exact k ⟨S,a,h⟩
     . exact l ⟨S,a,h⟩
lemma cn (A:Y ι) (j:ι) (a x:ι->Z) (c:j∉A):a8 A a (lI x j (a j))=a8 (insert j A) a x:=by
 funext i;by_cases b:i=j
 . subst b
   simp[a8,c]
 . simp[a8,b]
lemma H2 (A:Y ι) {j:ι} (d:j∉A) (a x:ι->Z):a8 A (a4 j a) x=a8 A a x:=by
 funext i;by_cases c:i∈A
 . have b:i≠j:=fun h=>d (h ▸ c)
   simp[a8,c,a4,lF b]
 . simp[a8,c]
lemma j6 (φ:(ι->Z)->O) (A:Y ι) {y:ι} (l:y∉A):a7 φ y*2^fc ι<=∑ a:ι->Z,a7 (fun x=>φ (a8 A a x)) y:=by
 induction A using oB with
 | empty =>
  have m:∀ a x:ι->Z,a8 ∅ a x=x:=fun a x=>by
   funext i;simp[a8]
  simp only[m,mb,mv,m8,lX];push_cast;rw[mS]
 | insert j A c ih =>
  have g:y∉A:=fun h=>l (mh h);have k:j≠y:=fun h=>l (h ▸ md j A);refine (ih g).trans ?_;have b:∀ a:ι->Z,a7 (fun x=>φ (a8 A a x)) y <=(a7 (fun x=>φ (a8 (insert j A) a x)) y +
     a7 (fun x=>φ (a8 (insert j A) (a4 j a) x)) y)/2:=by
   intro a;have h:=eb (fun x=>φ (a8 A a x)) k;have f:Y6 (fun x=>φ (a8 A a x)) j (a j) =fun x=>φ (a8 (insert j A) a x):=by
    funext x;simp only[Y6];rw[cn A j a x c]
   have e:Y6 (fun x=>φ (a8 A a x)) j (-a j) =fun x=>φ (a8 (insert j A) (a4 j a) x):=by
    funext x;simp only[Y6];rw[<- H2 A c a,show -a j=a4 j a j by simp[a4],cn A j (a4 j a) x c]
   rcases lQ (a j) with d|d
   . rw[d] at f e
     rw[f,e] at h;exact h
   . rw[d] at f e
     rw[mH] at e;rw[f,e] at h;linarith
  calc ∑ a:ι->Z,a7 (fun x=>φ (a8 A a x)) y <= ∑ a:ι->Z,(a7 (fun x=>φ (a8 (insert j A) a x)) y + a7 (fun x=>φ (a8 (insert j A) (a4 j a) x)) y)/2:=lY fun a _=>b a
   _ = ∑ a:ι->Z,a7 (fun x=>φ (a8 (insert j A) a x)) y:= by
        rw[<- oH,lO];have:=(V3 j).sum_comp (fun a=>a7 (fun x=>φ (a8 (insert j A) a x)) y);simp only[V3,Equiv.coe_fn_mk] at this;rw[this];ring
end
section
lemma e7 {α:Type*} (s:Y α) (c:α->O) (m:α->Y ι) {φ:(ι->Z)->O} (hφ:∀ x,φ x=∑ t∈s,c t*U (m t) x) (T:Y ι):N φ T=∑ t∈s.filter (fun t=>m t=T),c t:=by
 have:φ=fun x=>∑ t∈s,c t*U (m t) x:=funext hφ;rw[this,Q1,my];refine lH rfl fun t _=>?_;rw[g0,y7];split_ifs <;> ring
lemma f9 {α:Type*} (s:Y α) (c:α->O) (m:α->Y ι) {φ:(ι->Z)->O} (hφ:∀ x,φ x=∑ t∈s,c t*U (m t) x) {T:Y ι} (d:N φ T≠0):∃ t∈s,m t=T/\c t≠0:=by
 rw[e7 s c m hφ] at d;obtain ⟨t,a,b⟩:=mL d;rw[lE] at a;exact ⟨t,a.1,a.2,b⟩
open Classical in
def t0 (d:ℕ) (φ:(ι->Z)->O):ℕ:=∑ y,if d7 φ y then 2^(d-a1 φ y) else 0
def m9 (φ:(ι->Z)->O):O:=∑ y,a7 φ y
lemma n7 {φ:(ι->Z)->O} {d:ℕ} (hφ:G φ d):(t0 d φ:O)=2^d*m9 φ:=by
 classical
 unfold t0 m9;push_cast;rw[lV];refine lH rfl fun y _=>?_;unfold a7;split_ifs with b
 . have a:=d8 hφ y
   rw[show (2:O)^d=2^(d-a1 φ y)*2^a1 φ y by rw[<- mE];congr 1;omega];rw[mg,<- oh];norm_num
 . ring
lemma kU (φ:(ι->Z)->O) (d:ℕ) (f:(ι->Z)->Z) (hφ:φ=X f):t0 d φ<=2^d*(M f).card:=by
 classical
 unfold t0
 calc ∑ y,(if d7 φ y then 2^(d-a1 φ y) else 0) <= ∑ y,(if y∈M f then 2^d else 0):= by
       refine lY fun y _=>?_;by_cases a:d7 φ y
       . have:y∈M f:=by rw[<- b0,<- hφ];exact a
         rw[lR a,lR this];exact vb (by norm_num) (vu _ _)
       . rw[lS a]
         exact vp _
  _ = 2^d*(M f).card:= by
       rw[<- my,mb,nI,mS];congr 2;ext y;simp
lemma dK (e:ι ≃ κ) (f:(ι->Z)->Z) (T:Y κ):N (X (comap e f)) T=N (X f) (T.map e.symm.toEmbedding):=by
 have b:∀ w:κ->Z,X (comap e f) w =∑ S:Y ι,N (X f) S*U (S.map e.toEmbedding) w:=by
  intro w;rw[show X (comap e f) w=X f (fun i=>w (e.toEmbedding i)) from rfl,fE (X f)]
  simp_rw [l2]
 have a:(univ.filter fun S:Y ι=>S.map e.toEmbedding=T) ={T.map e.symm.toEmbedding}:=by
  ext S;simp only[lE,lK,mf,lN];constructor
  . rintro rfl
    rw[Finset.map_map];ext i;simp
  . rintro rfl
    rw[Finset.map_map];ext k;simp
 rw[e7 univ _ _ b T,a,sum_singleton]
lemma iP (e:ι ≃ κ) (f:(ι->Z)->Z) (i:ι):d7 (X (comap e f)) (e i)↔d7 (X f) i:=by
 rw[b0,b0,mR,mR,Z9]
lemma go (e:ι ≃ κ) (f:(ι->Z)->Z) (i:ι):a1 (X (comap e f)) (e i)=a1 (X f) i:=by
 apply mr
 . refine w4 fun T c h=>?_
   rw[dK] at h;have a:i∈T.map e.symm.toEmbedding:=mF.mpr ⟨e i,c,by simp⟩;have:=d9 a h;rwa[mu] at this
 . refine w4 fun S d h=>?_
   have g:N (X (comap e f)) (S.map e.toEmbedding)≠0:=by
    rw[dK,Finset.map_map];convert h using 2;ext i;simp
   have b:e i∈S.map e.toEmbedding:=mem_map_of_mem _ d;have:=d9 b g;rwa[mu] at this
lemma gp (e:ι ≃ κ) (f:(ι->Z)->Z) (d:ℕ):t0 d (X (comap e f))=t0 d (X f):=by
 classical
 unfold t0;rw[<- e.sum_comp];refine lH rfl fun i _=>?_;simp only[iP,go]
section Duplicate
variable (L:Y ι)
abbrev o5:=ι ⊕ ({y // y∈L} ⊕ Unit)
def o1:o5 L:=inr (inr ())
def m4:ι ↪ o5 L:=QX
def J3 (i:ι):o5 L:=if h:i∈L then inr (inl ⟨i,h⟩) else inl i
lemma eC:WX (J3 L):=by
 intro i j a;unfold J3 at a;by_cases c:i∈L <;> by_cases b:j∈L
 . rw[nX c,nX b] at a
   simpa using a
 . rw[nX c,nP b] at a
   simp at a
 . rw[nP c,nX b] at a
   simp at a
 . rw[nP c,nP b] at a
   simpa using a
def s8:ι ↪ o5 L:=⟨J3 L,eC L⟩
def ap (g:(ι->Z)->Z) (w:o5 L->Z):Z:=if w (o1 L)=1 then g (fun i=>w (m4 L i)) else g (fun i=>w (s8 L i))
end Duplicate
lemma dM (L:Y ι) (x:ι):m4 L x≠o1 L:=by simp[m4,o1]
lemma gV (L:Y ι) (x:ι):s8 L x≠o1 L:=by
 simp only[s8,Embedding.coeFn_mk,J3,o1];split_ifs <;> simp
lemma b7 (L:Y ι) (S:Y ι):o1 L∉S.map (m4 L):=by simp[o1,m4]
lemma d3 (L:Y ι) (S:Y ι):o1 L∉S.map (s8 L):=by
 simp only[mF,not_exists,not_and];intro i _ h;simp only[s8,Embedding.coeFn_mk,J3,o1] at h;split_ifs at h;simp at h
def q6 (L:Y ι) (v7:(ι->Z)->O) (t:Y ι × Fin 4):O:=if Disjoint t.1 L then (if t.2=0 then N v7 t.1 else 0)
 else (if t.2=3 then -1 else 1)*(N v7 t.1/2)
def v9 (L:Y ι) (t:Y ι × Fin 4):Y (o5 L):=match t.2 with
 | 0=>t.1.map (m4 L)
 | 1=>insert (o1 L) (t.1.map (m4 L))
 | 2=>t.1.map (s8 L)
 | 3=>insert (o1 L) (t.1.map (s8 L))
@[simp] lemma w0 (L S:Y ι):v9 L (S,0)=S.map (m4 L):=rfl
@[simp] lemma w5 (L S:Y ι):v9 L (S,1)=insert (o1 L) (S.map (m4 L)):=rfl
@[simp] lemma y9 (L S:Y ι):v9 L (S,2)=S.map (s8 L):=rfl
@[simp] lemma q2 (L S:Y ι):v9 L (S,3)=insert (o1 L) (S.map (s8 L)):=rfl
lemma q3 (L:Y ι) (g:(ι->Z)->Z) (w:o5 L->Z):X (ap L g) w=∑ t∈(univ:Y (Y ι × Fin 4)),q6 L (X g) t*U (v9 L t) w:=by
 have d:X (ap L g) w =(1+U {o1 L} w)/2*X g (fun i=>w (m4 L i)) + (1-U {o1 L} w)/2*X g (fun i=>w (s8 L i)):=by
  simp only[X,ap,i3];split_ifs with h
  . rw[h,j3]
    ring
  . have:w (o1 L)=-1:=(lQ _).resolve_left h
    rw[this,m5,j3];ring
 rw[d,fE (X g) (fun i=>w (m4 L i)),fE (X g) (fun i=>w (s8 L i))]
 simp_rw [l2];rw[nO];rw[lV,lV,<- lO];refine lH rfl fun S _=>?_;rw[Fin.sum_univ_four];have b:U {o1 L} w*U (S.map (m4 L)) w =U (insert (o1 L) (S.map (m4 L))) w:=by
  rw[z9];congr 1;ext v;by_cases c:v=o1 L
  . subst c
    simp[mI,dM]
  . simp[mI,c]
 have a:U {o1 L} w*U (S.map (s8 L)) w =U (insert (o1 L) (S.map (s8 L))) w:=by
  rw[z9];congr 1;ext v;by_cases c:v=o1 L
  . subst c
    simp[mI,gV]
  . simp[mI,c]
 simp only[q6,w0,w5,y9,q2];by_cases j:Disjoint S L
 . have e:S.map (s8 L)=S.map (m4 L):=by
    ext v;simp only[mF];constructor
    . rintro ⟨i,f,rfl⟩
      have:i∉L:=lL.mp j f;refine ⟨i,f,?_⟩;simp[m4,s8,J3,this]
    . rintro ⟨i,f,rfl⟩
      have:i∉L:=lL.mp j f;refine ⟨i,f,?_⟩;simp[m4,s8,J3,this]
   simp only[j,ou,Fin.isValue];rw[<- b,<- a,e];simp;ring
 . simp only[j,pm,Fin.isValue]
   rw[<- b,<- a];simp;ring
lemma C7 {L:Y ι} {S:Y ι} {i:ι} (b:i∈L):(inl i:o5 L)∉S.map (s8 L):=by
 rw[mF]
 rintro ⟨j,_,h⟩;simp only[s8,Embedding.coeFn_mk,J3] at h;by_cases a:j∈L
 . rw[nX a] at h
   simp at h
 . rw[nP a] at h
   simp only[inl.injEq] at h;exact a (h ▸ b)
lemma k3 {L S:Y ι} {i:ι}:(inl i:o5 L)∈S.map (m4 L)↔i∈S:=by
 simp[m4]
lemma B8 {L S:Y ι} {i:ι} (b:i∈L):(inr (inl ⟨i,b⟩):o5 L)∈S.map (s8 L)↔i∈S:=by
 rw[mF];constructor
 . rintro ⟨j,c,h⟩
   simp only[s8,Embedding.coeFn_mk,J3] at h;by_cases a:j∈L
   . rw[nX a] at h
     simp only[inr.injEq,inl.injEq,Subtype.mk.injEq] at h;exact h ▸ c
   . rw[nP a] at h
     simp at h
 . intro h
   refine ⟨i,h,?_⟩;simp only[s8,Embedding.coeFn_mk,J3];rw[nX b]
lemma D9 {L S:Y ι} {i:ι} (a:i∈L):(inr (inl ⟨i,a⟩):o5 L)∉S.map (m4 L):=by
 simp[m4]
lemma B9 {L:Y ι} {A B:Y (o5 L)} (b:o1 L∉A) (a:o1 L∉B) (h:insert (o1 L) A=insert (o1 L) B):A=B:=by
 rw[<- oo b,h,oo a]
lemma q7 {L S S':Y ι} (b:¬ Disjoint S' L):S.map (m4 L)≠S'.map (s8 L):=by
 intro h;rw[mN] at b;obtain ⟨x,hxS',a⟩:=b;have c:(inr (inl ⟨x,a⟩):o5 L)∈S'.map (s8 L):= (B8 a).mpr hxS'
 rw[<- h] at c;exact D9 a c
lemma F1 {L:Y ι} {v7:(ι->Z)->O} {t:Y ι × Fin 4} (h:N v7 t.1=0):q6 L v7 t=0:=by
 simp only[q6,h];split_ifs <;> ring
lemma aJ (L:Y ι) (g:(ι->Z)->Z) {S:Y ι} (b:Disjoint S L):N (X (ap L g)) (S.map (m4 L))=N (X g) S:=by
 rw[e7 univ _ _ (q3 L g),mo (S,0)]
 . simp[q6,b]
 . rintro ⟨S',j⟩ hS' hne
   simp only[lE,lK,mf] at hS'
   fin_cases j
   . simp only[Fin.zero_eta,w0] at hS'
     exact absurd (by rw[os (m4 L) hS'];rfl) hne
   . exfalso
     simp only[Fin.mk_one,w5] at hS';exact b7 L S (hS' ▸ md _ _)
   . by_cases a:Disjoint S' L
     . simp[q6,a]
     . exfalso
       simp only[Fin.reduceFinMk,y9] at hS';exact q7 a hS'.symm
   . exfalso
     simp only[Fin.reduceFinMk,q2] at hS';exact b7 L S (hS' ▸ md _ _)
 . simp
lemma S2 (L:Y ι) (g:(ι->Z)->Z) {S:Y ι} (a:¬ Disjoint S L):N (X (ap L g)) (insert (o1 L) (S.map (m4 L)))=N (X g) S/2 /\N (X (ap L g)) (insert (o1 L) (S.map (s8 L))) =-(N (X g) S/2):=by
 constructor
 . rw[e7 univ _ _ (q3 L g),mo (S,1)]
   . simp[q6,a]
   . rintro ⟨S',j⟩ hS' hne
     simp only[lE,lK,mf] at hS'
     fin_cases j
     . exfalso
       simp only[Fin.zero_eta,w0] at hS';exact b7 L S' (hS' ▸ md _ _)
     . simp only[Fin.mk_one,w5] at hS'
       have h:=B9 (b7 L S') (b7 L S) hS';exact absurd (by rw[os (m4 L) h];rfl) hne
     . exfalso
       simp only[Fin.reduceFinMk,y9] at hS';exact d3 L S' (hS' ▸ md _ _)
     . by_cases b:Disjoint S' L
       . simp[q6,b]
       . exfalso
         simp only[Fin.reduceFinMk,q2] at hS';have h:=B9 (d3 L S') (b7 L S) hS';exact q7 b h.symm
   . simp
 . rw[e7 univ _ _ (q3 L g),mo (S,3)]
   . simp[q6,a]
   . rintro ⟨S',j⟩ hS' hne
     simp only[lE,lK,mf] at hS'
     fin_cases j
     . exfalso
       simp only[Fin.zero_eta,w0] at hS';exact b7 L S' (hS' ▸ md _ _)
     . exfalso
       simp only[Fin.mk_one,w5] at hS';have h:=B9 (b7 L S') (d3 L S) hS';exact q7 a h
     . exfalso
       simp only[Fin.reduceFinMk,y9] at hS';exact d3 L S' (hS' ▸ md _ _)
     . simp only[Fin.reduceFinMk,q2] at hS'
       have h:=B9 (d3 L S') (d3 L S) hS';exact absurd (by rw[os (s8 L) h];rfl) hne
   . simp
lemma co (g:(ι->Z)->Z) {d:ℕ} (hg:G (X g) d) (L:Y ι) (c:∀ y,y∈L↔d7 (X g) y/\a1 (X g) y<d) (hne:L.Nonempty):G (X (ap L g)) d/\t0 d (X g)<t0 d (X (ap L g)):=by
 classical
 set v7:=X g;set q:=X (ap L g);have V:=q3 L g;have s:∀ S,¬ Disjoint S L->N v7 S≠0->S.card+1<=d:=fun S m c0=>by
  obtain ⟨y,p,b⟩:=mN.mp m;have:=d9 p c0;have:=((c y).mp b).2;omega
 have J:∀ t,q6 L v7 t≠0->N v7 t.1≠0:=fun _ A h=>A (F1 h);have B:∀ T,N q T≠0->∃ t,v9 L t=T/\q6 L v7 t≠0:=fun T W =>
  let ⟨t,_,K,h2⟩:=f9 univ _ _ V W;⟨t,K,h2⟩
 have C:∀ S (j:Fin 4),j≠0->q6 L v7 (S,j)≠0->¬ Disjoint S L:=fun _ _ hj A hd=>by simp[q6,hd,hj] at A
 have hcard:∀ t,q6 L v7 t≠0->(v9 L t).card<=d:=fun ⟨S,j⟩ A=>by
  have m:=J _ A;have e2:S.card<=d:=by_contra fun h=>m (hg S (nv.mp h))
  fin_cases j
  . simpa using e2
  . have:=s S (C S 1 (by decide) A) m;simp only[Fin.mk_one,w5];rw[lP (b7 L S),mu];omega
  . simpa using e2
  . have:=s S (C S 3 (by decide) A) m;simp only[Fin.reduceFinMk,q2];rw[lP (d3 L S),mu];omega
 refine ⟨fun T W=>by_contra fun hne=>by obtain ⟨t,rfl,A⟩:=B T hne;exact absurd (hcard t A) (nv.mpr W),?_⟩
 have r:∀ y,d7 v7 y->y∉L->a1 v7 y=d:=fun y e b=>by have:=d8 hg y;by_contra h;exact b ((c y).mpr ⟨e,by omega⟩)
 have i:∀ (v:o5 L) (y:ι),v≠o1 L ->(∀ S:Y ι,v∈S.map (m4 L)\/v∈S.map (s8 L)->y∈S) ->a1 q v<=a1 v7 y+1:=fun v y hv u=>w4 fun T k W=>by
  obtain ⟨⟨S,j⟩,rfl,A⟩:=B T W;have m:=J _ A
  fin_cases j
  . simp only[Fin.zero_eta,w0] at k ⊢;have:=d9 (u S (.inl k)) m;rw[mu];omega
  . simp only[Fin.mk_one,w5,mc] at k ⊢;have:=d9 (u S (.inl (k.resolve_left hv))) m;rw[lP (b7 L S),mu];omega
  . simp only[Fin.reduceFinMk,y9] at k ⊢;have:=d9 (u S (.inr k)) m;rw[mu];omega
  . simp only[Fin.reduceFinMk,q2,mc] at k ⊢;have:=d9 (u S (.inr (k.resolve_left hv))) m;rw[lP (d3 L S),mu];omega
 have Q:∀ y (e:y∈L),a1 q (inl y)<=a1 v7 y+1 /\a1 q (inr (inl ⟨y,e⟩))<=a1 v7 y+1:=fun y e =>
  ⟨i _ y (by simp[o1]) fun _ h=>k3.mp (h.resolve_right (C7 e)),i _ y (by simp[o1]) fun _ h=>(B8 e).mp (h.resolve_left (D9 e))⟩
 have w:∀ y,d7 v7 y->y∉L->d7 q (inl y):=fun y e b=>by
  obtain ⟨S,p,m,h6⟩:=o4 e;have h4:=r y e b;refine ⟨S.map (m4 L),k3.mpr p,by rw[aJ L g (lL.mpr fun x e3 e4=>by have:=d9 e3 m;have:=((c x).mp e4).2;omega)];exact m⟩
 have f:∀ y (e:y∈L),d7 q (inl y)/\d7 q (inr (inl ⟨y,e⟩))/\d7 q (o1 L):=fun y e=>by
  obtain ⟨S,p,m⟩:=((c y).mp e).1;obtain ⟨h3,h0⟩:=S2 L g (mN.mpr ⟨y,p,e⟩);have K:N q (insert (o1 L) (S.map (m4 L)))≠0:=by rw[h3];exact oj m mB
  exact ⟨⟨_,mh (k3.mpr p),K⟩,⟨_,mh ((B8 e).mpr p),by rw[h0];exact neg_ne_zero.mpr (oj m mB)⟩,⟨_,md _ _,K⟩⟩
 let l:ι->ℕ:=fun y=>if d7 v7 y then 2^(d-a1 v7 y) else 0;let a:o5 L->ℕ:=fun v=>if d7 q v then 2^(d-a1 q v) else 0;let H:ι->ℕ:=fun y=>if h:y∈L then a (inr (inl ⟨y,h⟩)) else 0;have F:t0 d q=∑ y,a (inl y)+(∑ y:{y // y∈L},a (inr (inl y))+a (o1 L)):=by unfold t0;rw[oV,oV];simp[a,o1]
 have hz:1<=a (o1 L):=by obtain ⟨y,e⟩:=hne;simp only[a,lR (f y e).2.2];exact vc
 have D:∑ y:{y // y∈L},a (inr (inl y))=∑ y,H y:= (lH rfl fun y _=>by simp[H,y.2]).trans ((sum_coe_sort L H).trans (oR (nh _) fun y _ e=>nP e))
 have P:∀ y,l y<=a (inl y)+H y:=fun y =>
  if z:d7 v7 y then
    if b:y∈L then by
     obtain ⟨K,h2,_⟩:=f y b;obtain ⟨b1,b2⟩:=Q y b;have h5:=((c y).mp b).2;simp only[l,a,H,lR z,lR K,nX b,lR h2];have e1:2^(d-a1 v7 y)=2^(d-a1 v7 y-1)+2^(d-a1 v7 y-1):=by rw[<- two_mul,<- pow_succ'];congr 1;omega
     have p1:=vb (n:=2) (by omega) (show d-a1 v7 y-1<=d-a1 q (inl y) by omega);have p2:=vb (n:=2) (by omega) (show d-a1 v7 y-1<=d-a1 q (inr (inl ⟨y,b⟩)) by omega);omega
    else by
     simp only[l,a,H,lR z,lR (w y z b),nP b,r y z b,vq,pq,nj];exact vc
  else by simp[l,z]
 calc t0 d v7=∑ y,l y:=rfl
  _ <= ∑ y,(a (inl y)+H y):=lY fun y _=>P y
  _ = ∑ y,a (inl y)+∑ y,H y:=lO
  _ < ∑ y,a (inl y)+(∑ y,H y+a (o1 L)):=by omega
  _ = t0 d q:=by rw[F,D]
lemma fg (f:(ι->Z)->Z) {d:ℕ} (hf:G (X f) d):t0 d (X f)<=R d:=by
 classical
 set b:Set ℕ:={m | ∃ (n:ℕ) (g:BooleanFunction n),G (X g) d /\t0 d (X g)=m} with z
 have i:BddAbove b:=⟨2^d*(d*2^(d-1)),by
  rintro m ⟨n,g,p,rfl⟩;exact (kU _ d g rfl).trans (vj _ (V8 g p))⟩
 have hne:b.Nonempty:=⟨_,0,fun _=>1,(dC 1 d).congr (fun x=>by simp[X]),rfl⟩
 obtain ⟨n,g,p,s⟩:=vF hne i;have c:∀ (u:ℕ) (t:BooleanFunction u),G (X t) d ->t0 d (X t)<=sSup b:=fun u t hg'=>le_csSup i ⟨u,t,hg',rfl⟩
 have q:∀ y,d7 (X g) y->a1 (X g) y=d:=by
  intro y v;by_contra hne';have w:a1 (X g) y<d:=lt_of_le_of_ne (d8 p y) hne';set L:=univ.filter fun y=>d7 (X g) y/\a1 (X g) y<d with hL;have j:∀ y,y∈L↔d7 (X g) y/\a1 (X g) y<d:=fun y=>by simp[L]
  have r:L.Nonempty:=⟨y,by simp[L,v,w]⟩;obtain ⟨k,A⟩:=co g p L j r;let e:=equivFin (o5 L);have C:=c _ (comap e (ap L g)) (k.comap e);rw[gp] at C;omega
 have a:t0 d (X g)=(M g).card:=by
  unfold t0;rw[<- my];have l:∑ y∈univ.filter (fun y=>d7 (X g) y),2^(d-a1 (X g) y)=∑ y∈univ.filter (fun y=>d7 (X g) y),1:=by
   refine lH rfl fun y v=>?_;rw[q y (lE.mp v).2,vq,pq]
  rw[l,mb,nI,mm];congr 1;ext y;simp[b0]
 have B:t0 d (X g)<=R d:=a ▸ cR g p;let e:=equivFin ι;have h:=c _ (comap e f) (hf.comap e);rw[gp] at h;omega
lemma L3 (f:(ι->Z)->Z) {d:ℕ} (hf:G (X f) d):m9 (X f)<=R d/2^d:=by
 have b:=n7 hf;have a:(t0 d (X f):O)<=R d:=by exact_mod_cast fg f hf
 rw[le_div_iff₀ (by positivity)];linarith
end
section
def r5 (d:ℕ) (f:(ι->Z)->Z) (w:ι ⊕ Unit->Z):Z:=w (inr ())^d*f (fun i=>w (inr ())*w (inl i))
def q8 (d:ℕ) (S:Y ι):Y (ι ⊕ Unit):=if (d+S.card) % 2=1 then insert (inr ()) (S.map QX)
 else S.map QX
lemma ki (u:Z) (m:ℕ):sG u^m=if m % 2=1 then sG u else 1:=by
 rcases l8 u with h|h <;> rw[h]
 . simp
 . rcases vG m with b|a
   . rw[b.neg_one_pow,lS (by rw[Nat.even_iff.mp b];norm_num)]
   . rw[a.neg_one_pow,lR (Nat.odd_iff.mp a)]
lemma A5 (d:ℕ) (f:(ι->Z)->Z) (w:ι ⊕ Unit->Z):X (r5 d f) w =∑ S:Y ι,N (X f) S*U (q8 d S) w:=by
 have b:∀ S:Y ι,U S (fun i=>w (inr ())*w (inl i)) =sG (w (inr ()))^S.card*U (S.map QX) w:=by
  intro S;rw[U,U,prod_map];simp only[n3,mJ,nT,Embedding.inl_apply]
 simp only[X,r5,n3];rw[show sG (f fun i=>w (inr ())*w (inl i)) =X f (fun i=>w (inr ())*w (inl i)) from rfl,fE (X f)]
 rw[show (sG (w (inr ())^d))=sG (w (inr ()))^d by simp[sG]];rw[lV];refine lH rfl fun S _=>?_;rw[b,q8];have a:(inr ():ι ⊕ Unit)∉S.map QX:=by simp
 split_ifs with h
 . rw[show U (insert (inr ()) (S.map QX)) w =sG (w (inr ()))*U (S.map QX) w by
    rw[U,nn a];rfl]
   have:=ki (w (inr ())) (d+S.card);rw[lR h] at this
   calc sG (w (inr ()))^d*(N (X f) S * (sG (w (inr ()))^S.card*U (S.map QX) w)) = N (X f) S*(sG (w (inr ()))^(d+S.card) * U (S.map QX) w):=by rw[mE];ring
    _ = N (X f) S*(sG (w (inr ()))*U (S.map QX) w):=by rw[this]
 . have:=ki (w (inr ())) (d+S.card)
   rw[lS h] at this;rw[show sG (w (inr ()))^d*(N (X f) S * (sG (w (inr ()))^S.card*U (S.map QX) w)) =N (X f) S*(sG (w (inr ()))^(d+S.card) *
      U (S.map QX) w) by rw[mE];ring,this,ml]
lemma C0 (d:ℕ) (S:Y ι) (i:ι):(inl i:ι ⊕ Unit)∈q8 d S↔i∈S:=by
 unfold q8;split_ifs <;> simp
lemma F2 (d:ℕ) {S S':Y ι} (h:q8 d S=q8 d S'):S=S':=by
 ext i;rw[<- C0 d S i,<- C0 d S' i,h]
lemma bG {f:(ι->Z)->Z} {d:ℕ} (hf:G (X f) d):G (X (r5 d f)) d:=by
 refine G.congr ?_ (fun w=>(A5 d f w).symm);refine G.sum fun S _=>?_;by_cases b:N (X f) S=0
 . exact (l1 _).congr fun w=>by rw[b,mn]
 . have a:S.card<=d:=by
    by_contra h;exact b (hf S (by omega))
   have hcard:(q8 d S).card<=d:=by
    unfold q8;split_ifs with h
    . rw[lP (by simp),mu]
      have:S.card≠d:=by
       intro c;rw[c] at h;omega
      omega
    . rw[mu]
      exact a
   exact ((i5 _).mono hcard).const_mul _
def n4 (x:ι->Z):ι ⊕ Unit->Z:=Sum.elim x (fun _=>1)
lemma T8 {f:(ι->Z)->Z} {d:ℕ} {i:ι} (e:iR f i):iR (r5 d f) (inl i):=by
 obtain ⟨x,c⟩:=e;refine ⟨n4 x,?_⟩;have h:(fun j=>n4 x (inr ())*n4 x (inl j))=x:=by
  funext j;simp[n4]
 have g:(fun j=>lI (n4 x) (inl i) (-n4 x (inl i)) (inr ())*lI (n4 x) (inl i) (-n4 x (inl i)) (inl j))=lI x i (-x i):=by
  funext j;rw[lF (show (inr ():ι ⊕ Unit)≠inl i by simp)];by_cases b:j=i
  . subst b
    simp[n4]
  . rw[lF (show (inl j:ι ⊕ Unit)≠inl i by simpa using b),lF b]
    simp[n4]
 have a:lI (n4 x) (inl i) (-n4 x (inl i)) (inr ())=1:=by
  rw[lF (show (inr ():ι ⊕ Unit)≠inl i by simp)];simp[n4]
 simp only[r5];rw[g,h,a];simp only[n4,elim_inr,one_pow,ml];exact c
lemma r6 {f:(ι->Z)->Z} {d:ℕ} (hf:G (X f) d) (j:(M f).card=R d) {S:Y ι} (m:N (X f) S≠0):S.card % 2=d % 2:=by
 by_contra h;have c:(d+S.card) % 2=1:=by omega
 set g:=r5 d f;have hdeg:=bG (d:=d) hf;have k:inr ()∈M g:=by
  apply i8 (T:=q8 d S)
  . rw[e7 univ _ _ (A5 d f),mo S]
    . exact m
    . intro S' hS' hne
      simp only[lE,lK,mf] at hS';exfalso;exact hne (F2 d hS')
    . simp
  . simp[q8,c]
 have b:(M f).map QX∪{inr ()}⊆M g:=by
  intro v e;simp only[na,mF,Embedding.inl_apply,lN] at e
  rcases e with ⟨i,l,rfl⟩|rfl
  . exact mR.mpr (T8 (mR.mp l))
  . exact k
 have a:Disjoint ((M f).map QX) ({inr ()}:Y (ι ⊕ Unit)):=by
  simp
 have hcard:=lM b;rw[mA a,mu,mV] at hcard;have n:=cR g hdeg;omega
end
section
lemma z0 (L:Y ι) (g:(ι->Z)->Z) {S:Y ι} (c:¬ Disjoint S L):N (X (ap L g)) (S.map (m4 L))=N (X g) S/2:=by
 obtain ⟨x,a,b⟩:=mN.mp c;rw[e7 univ _ _ (q3 L g),mo (S,0)]
 . simp[q6,c]
 . rintro ⟨S',j⟩ hS' hne
   simp only[lE,lK,mf] at hS';exfalso
   fin_cases j
   . simp only[Fin.zero_eta,w0] at hS'
     exact hne (by rw[os (m4 L) hS'];rfl)
   . simp only[Fin.mk_one,w5] at hS'
     exact b7 L S (hS' ▸ md _ _)
   . simp only[Fin.reduceFinMk,y9] at hS'
     exact C7 b (hS' ▸ k3.mpr a)
   . simp only[Fin.reduceFinMk,q2] at hS'
     exact b7 L S (hS' ▸ md _ _)
 . simp
lemma H3 (f:(ι->Z)->Z) {d:ℕ} (b:∀ y∈M f,a1 (X f) y=d):t0 d (X f)=(M f).card:=by
 classical
 unfold t0;rw[<- my];have a:univ.filter (fun y=>d7 (X f) y)=M f:=by
  ext y;simp[b0]
 rw[a,nG];refine lH rfl fun y c=>?_;rw[b y c,vq,pq]
lemma S3 (g:(ι->Z)->Z) {k:ℕ} (j:1<=k) (f:G (X g) k) (c:(2:O)^k*m9 (X g)=R k) {y:ι} (h:y∈M g):a1 (X g) y=k:=by
 classical
 by_contra hne;have e:a1 (X g) y<k:=lt_of_le_of_ne (d8 f y) hne;set L:=univ.filter fun y=>d7 (X g) y/\a1 (X g) y<k;have a:∀ y,y∈L↔d7 (X g) y/\a1 (X g) y<k:=fun y=>by simp[L]
 have d:L.Nonempty:=⟨y,(a y).mpr ⟨(b0 g y).mpr h,e⟩⟩;obtain ⟨b,i⟩:=co g f L a d;have m:=fg (ap L g) b;have l:t0 k (X g)=R k:=by
  have:(t0 k (X g):O)=R k:=by rw[n7 f,c]
  exact_mod_cast this
 omega
lemma iQ (g:(ι->Z)->Z) {k:ℕ} (x:2<=k) (n:G (X g) k) {y:ι} (m:y∈M g) (f:a1 (X g) y<k):(2:O)^k*m9 (X g)<=R k-2:=by
 classical
 set L:=univ.filter fun y=>d7 (X g) y/\a1 (X g) y<k;have c:∀ y,y∈L↔d7 (X g) y/\a1 (X g) y<k:=fun y=>by simp[L]
 have e:y∈L:=(c y).mpr ⟨(b0 g y).mpr m,f⟩;obtain ⟨a,s⟩:=co g n L c ⟨y,e⟩;have z:=fg (ap L g) a;have hne:t0 k (X (ap L g))≠R k:=by
  intro h;have d:(2:O)^k*m9 (X (ap L g))=R k:=by rw[<- n7 a,h]
  have b:(M (ap L g)).card=R k:=by
   rw[<- h,H3];exact fun v r=>S3 _ (by omega) a d r
  obtain ⟨S,l,t⟩:=(b0 g y).mpr m;have i:¬ Disjoint S L:=mN.mpr ⟨y,l,e⟩;have j:N (X g) S/2≠0:=oj t mB;have q:=r6 a b (by rw[z0 L g i];exact j)
  have p:=r6 a b (by rw[(S2 L g i).1];exact j)
  rw[mu] at q;rw[lP (b7 L S),mu] at p;omega
 have w:t0 k (X g)+2<=R k:=by omega
 have u:((t0 k (X g)+2:ℕ):O)<=R k:=by exact_mod_cast w
 push_cast at u;rw[<- n7 n];linarith
end
section
open Classical in
def O0 (f:(ι->Z)->Z) (i:ι):Y ι:=univ.filter fun j=>j≠i/\∃ S,i∈S/\j∈S/\N (X f) S≠0
lemma dh {f:(ι->Z)->Z} {i j:ι}:j∈O0 f i↔j≠i/\∃ S,i∈S/\j∈S/\N (X f) S≠0:=by
 simp[O0]
lemma eD (f:(ι->Z)->Z) (i:ι):O0 f i⊆M f:=by
 intro j b;obtain ⟨_,S,_,a,c⟩:=dh.mp b;exact i8 c a
lemma F3 (f:(ι->Z)->Z) (i:ι) {x y:ι->Z} (a:∀ j∈O0 f i,x j=y j):E i (X f) x=E i (X f) y:=by
 rw[U7,U7];refine lH rfl fun S _=>?_;split_ifs with c
 . ring
 . by_cases hc:N (X f) (insert i S)=0
   . rw[hc]
     ring
   . congr 1
     refine mq rfl fun j d=>?_;have b:j∈O0 f i:=dh.mpr
      ⟨fun h=>c (h ▸ d),insert i S,md i S,mh d,hc⟩
     rw[a j b]
lemma C1 (f:(ι->Z)->Z) (i:ι) (x:ι->Z) (h:E i (X f) x≠0):X f x=E i (X f) x*sG (x i):=by
 have hne:=(k2 f i x).mp h;have b:sG (f (lI x i (-1)))=-sG (f (lI x i 1)):=m7 hne
 rw[u8,b];rcases lQ (x i) with a|a
 . have d:lI x i 1=x:=by rw[<- a,mz]
   have c:X f x=sG (f (lI x i 1)):=by rw[d];rfl
   rw[c,a,j3];ring
 . have d:lI x i (-1)=x:=by rw[<- a,mz]
   have c:X f x=sG (f (lI x i (-1))):=by rw[d];rfl
   rw[c,b,a,m5,j3];ring
end
section
def c5 (f:(ι->Z)->Z) (H:Y ι) (a:ι->Z):(ι->Z)->Z:=fun x=>f (a8 H a x)
lemma l3 (f:(ι->Z)->Z) (H:Y ι) (a:ι->Z):X (c5 f H a)=fun x=>X f (a8 H a x):=rfl
lemma O7 (H:Y ι) (a x:ι->Z):∀ j∈H,a8 H a x j=a j:=by
 intro j b;simp[a8,b]
lemma gq {H:Y ι} {j:ι} (b:j∉H) (a x:ι->Z):a8 H a x j=x j:=by simp[a8,b]
lemma ec (f:(ι->Z)->Z) (i:ι) {a:ι->Z} (e:E i (X f) a≠0) (x:ι->Z):X (c5 f (O0 f i) a) x=E i (X f) a*U {i} x:=by
 have c:i∉O0 f i:=fun h=>(dh.mp h).1 rfl;have b:E i (X f) (a8 (O0 f i) a x)=E i (X f) a:=F3 f i (fun j d=>O7 _ a x j d)
 have hne:E i (X f) (a8 (O0 f i) a x)≠0:=by rw[b];exact e
 rw[l3];simp only;rw[C1 f i _ hne,b,i3,gq c]
lemma H4 (f:(ι->Z)->Z) (i:ι) {a:ι->Z} (b:E i (X f) a≠0) (v6:Y ι):N (X (c5 f (O0 f i) a)) v6=if v6={i} then E i (X f) a else 0:=by
 have:X (c5 f (O0 f i) a)=fun x=>E i (X f) a*U {i} x:=funext (ec f i b)
 rw[this,g0,y7];by_cases h:v6={i}
 . subst h
   simp
 . rw[lS (Ne.symm h),lS h,me]
lemma s6 (f:(ι->Z)->Z) {d:ℕ} (hf:G (X f) d) (H:Y ι) (a:ι->Z) {v6:Y ι} (j:v6.card=d) (c:Disjoint v6 H):N (X (c5 f H a)) v6=N (X f) v6:=by
 rw[l3,d6,mo v6]
 . rw[disjoint_iff_inter_eq_empty.mp c,e5,mm]
 . intro S g e
   simp only[lE,lK,mf] at g;have b:v6⊆S:=by
    rw[<- g];exact mG
   have i:v6.card<S.card:=px (Finset.ssubset_iff_subset_ne.mpr ⟨b,fun h=>e h.symm⟩)
   rw[hf S (by omega),mn]
 . intro h
   exfalso;apply h;simp only[lE,lK,mf];rw[Finset.sdiff_eq_self_iff_disjoint];exact c
lemma gr (f:(ι->Z)->Z) {k:ℕ} (h:1<=k) (hf:G (X f) (k+1)) (i:ι) {a₀:ι->Z} (ha₀:E i (X f) a₀≠0) (a:ι->Z):G (X (c5 f (O0 f i) a)) k:=by
 intro v6 j;by_cases g:k+1<v6.card
 . rw[l3,d6]
   refine mw fun S d=>?_;simp only[lE,lK,mf] at d;have:v6.card<=S.card:=by
    rw[<- d];exact lM mG
   rw[hf S (by omega),mn]
 . have b:v6.card=k+1:=by omega
   by_cases c:Disjoint v6 (O0 f i)
   . rw[s6 f hf _ a b c]
     have e:=H4 f i ha₀ v6;rw[s6 f hf _ a₀ b c] at e;rw[e,lS]
     rintro rfl;rw[mV] at b;omega
   . rw[l3,d6]
     refine mw fun S d=>?_;exfalso;simp only[lE,lK,mf] at d;apply c;rw[<- d];exact oE
lemma ed (f:(ι->Z)->Z) (i:ι) {a:ι->Z} (e:E i (X f) a≠0) {y:ι} (b:y≠i):a7 (X (c5 f (O0 f i) a)) y=0:=by
 apply f5
 rintro ⟨v6,c,d⟩;rw[H4 f i e v6] at d;split_ifs at d with h
 . subst h
   exact b (lN.mp c)
 . exact d rfl
def f6 (f:(ι->Z)->Z) (i:ι):Y ι:=M f \ insert i (O0 f i)
lemma dN (f:(ι->Z)->Z) {i:ι} (c:i∈M f):(f6 f i).card+(O0 f i).card+1=(M f).card:=by
 have b:i∉O0 f i:=fun h=>(dh.mp h).1 rfl;have a:insert i (O0 f i)⊆M f:=insert_subset c (eD f i)
 have:=mP a;rw[lP b] at this;unfold f6;omega
open Classical in
end
section
def t4 (φ:(ι->Z)->O):Prop:=∀ x,∃ z:ℤ,φ x=z
def x1 (φ:(ι->Z)->O):Prop:=∀ x,φ x=0\/φ x=1\/φ x=-1
lemma x1.isIntValued {φ:(ι->Z)->O} (h:x1 φ):t4 φ:=by
 intro x;rcases h x with h|h|h
 . exact ⟨0,by simp[h]⟩
 . exact ⟨1,by simp[h]⟩
 . exact ⟨-1,by simp[h]⟩
lemma x1.sq {φ:(ι->Z)->O} (h:x1 φ) (x:ι->Z):φ x^2=if φ x=0 then 0 else 1:=by
 rcases h x with h|h|h <;> rw[h] <;> norm_num
lemma bp (f:(ι->Z)->Z) (i:ι):x1 (E i (X f)):=B7 f i
lemma C2 {φ:(ι->Z)->O} (h:x1 φ):(2:O)^fc ι*∑ S,N φ S^2=(univ.filter fun x=>φ x≠0).card:=by
 rw[<- aG]
 simp_rw [h.sq];rw[nV];push_cast;refine lH rfl fun x _=>?_;split_ifs <;> simp_all
lemma t4.two_mul_deriv {φ:(ι->Z)->O} (h:t4 φ) (i:ι):t4 (fun x=>2*E i φ x):=by
 intro x;obtain ⟨a,d⟩:=h (lI x i 1);obtain ⟨b,c⟩:=h (lI x i (-1));refine ⟨a-b,?_⟩;show (2:O)*((φ (lI x i 1) - φ (lI x i (-1)))/2)=_;rw[d,c];push_cast;ring
lemma J8 (φ:(ι->Z)->O):∑ S,N φ S=φ (fun _=>1):=by
 rw[fE φ (fun _=>1)];refine lH rfl fun S _=>?_;simp[U]
lemma cp {φ:(ι->Z)->O} {k:ℕ} (hφ:t4 φ) (i:G φ k) (S:Y ι):∃ z:ℤ,(2:O)^k*N φ S=z:=by
 induction k generalizing φ S with
 | zero =>
  by_cases e:S=∅
  . subst e
    obtain ⟨z,f⟩:=hφ (fun _=>1);refine ⟨z,?_⟩;rw[<- f,<- J8 φ,mo ∅]
    . simp
    . intro T _ c
      exact i T (mj.mpr (ma.mpr c))
    . simp
  . exact ⟨0,by rw[i S (mj.mpr (ma.mpr e))];simp⟩
 | succ k ih =>
  have d:∀ T:Y ι,T≠∅->∃ z:ℤ,(2:O)^(k+1)*N φ T=z:=by
   intro T c;obtain ⟨j,m⟩:=ma.mpr c;have hψ:G (fun x=>2*E j φ x) k:=by
    have:=(i.deriv j).const_mul 2;simpa using this
   obtain ⟨z,f⟩:=ih (hφ.two_mul_deriv j) hψ (T.erase j);refine ⟨z,?_⟩;rw[<- f,g0,q1,lS (oW j T),nl m,mx]
   ring
  by_cases e:S=∅
  . subst e
    obtain ⟨z₀,hz₀⟩:=hφ (fun _=>1);have b:∃ w:ℤ,∑ T∈univ.erase (∅:Y ι),(2:O)^(k+1)*N φ T=w:=by
     choose! g n using d;refine ⟨∑ T∈univ.erase (∅:Y ι),g T,?_⟩;push_cast;refine lH rfl fun T c=>n T (np c)
    obtain ⟨w,l⟩:=b;refine ⟨2^(k+1)*z₀ - w,?_⟩;have a:=J8 φ;rw[<- pn _ _ (lK ∅)] at a;have:(2:O)^(k+1)*N φ ∅ =(2:O)^(k+1)*φ (fun _=>1) -
       ∑ T∈univ.erase (∅:Y ι),(2:O)^(k+1)*N φ T:=by
     rw[<- lV,<- a];ring
    rw[this,l,hz₀];push_cast;ring
  . exact d S e
lemma aK {φ:(ι->Z)->O} {k:ℕ} (hφ:t4 φ) (l:G φ k) (j:1<=k):∃ z:ℤ,∑ S,((2:O)^k*N φ S)^2=2*z:=by
 choose a g using cp hφ l;obtain ⟨c,hc⟩:=hφ (fun _=>1);have e:∑ S,(a S:O)=2^k*c:=by
  simp_rw [<- g];rw[<- lV,J8,hc]
 have b:∑ S,a S=2^k*c:=by exact_mod_cast e
 have d:Even (∑ S,a S):=by
  rw[b];exact (even_pow.mpr ⟨even_two,by omega⟩).mul_right c
 have f:Even (∑ S,a S^2):=by
  have:∑ S,a S^2=∑ S,a S+∑ S,(a S^2-a S):=by
   rw[<- lO];exact lH rfl fun S _=>by ring
  rw[this];refine d.add (even_sum _ fun S _=>?_);have:a S^2-a S=a S*(a S-1):=by ring
  rw[this];exact even_mul_pred_self (a S)
 obtain ⟨z,i⟩:=f;refine ⟨z,?_⟩
 simp_rw [g];have:∑ S,(a S:O)^2=((∑ S,a S^2:ℤ):O):=by push_cast;rfl
 rw[this,i];push_cast;ring
lemma js {φ:(ι->Z)->O} {k:ℕ} (hφ:x1 φ) (f:G φ k) (c:1<=k):∃ z:ℕ,(univ.filter fun x=>φ x≠0).card*2^(2*k-1)=z*2^fc ι:=by
 obtain ⟨z,e⟩:=aK hφ.isIntValued f c;have g:=C2 hφ;have b:0<=z:=by
  have:(0:O)<=2*z:=e ▸ nA fun S _=>mZ _;exact_mod_cast (by linarith:(0:O)<=z)
 refine ⟨z.toNat,?_⟩;have d:(2:O)^(2*k)=2*2^(2*k-1):=by
  rw[<- pow_succ'];congr 1;omega
 have a:((univ.filter fun x=>φ x≠0).card:O)*2^(2*k) =2*z*2^fc ι:=by
  rw[<- g,<- e]
  simp_rw [oh,<- lV];rw[<- pj];ring_nf
 rw[d] at a;have:((univ.filter fun x=>φ x≠0).card:O)*2^(2*k-1) =(z.toNat:O)*2^fc ι:=by
  rw[show ((z.toNat:ℕ):O)=(z:O) by exact_mod_cast toNat_of_nonneg b];linarith
 exact_mod_cast this
lemma A0 (i:ι) (φ:(ι->Z)->O) {S:Y ι} (a:i∈S):N (E i φ) (S.erase i)=N φ S:=by
 rw[q1,lS (oW i S),nl a]
lemma S4 {f:(ι->Z)->Z} {i j:ι} (d:j∈O0 f i):∃ T,j∈T/\N (E i (X f)) T≠0:=by
 obtain ⟨a,S,c,b,e⟩:=dh.mp d;exact ⟨S.erase i,nN.mpr ⟨a,b⟩,by rw[A0 i _ c];exact e⟩
lemma Q2 {φ:(ι->Z)->O} (hφ:x1 φ) (j:ι) (x:ι->Z) (a:E j φ x≠0):1/4<=E j φ x^2:=by
 have e:E j φ x=(φ (lI x j 1) - φ (lI x j (-1)))/2:=rfl;rw[e] at a ⊢;rcases hφ (lI x j 1) with c|c|c <;>
  rcases hφ (lI x j (-1)) with b|b|b <;>
  rw[c,b] at a ⊢ <;> revert a <;> norm_num
lemma dn {φ:(ι->Z)->O} {k:ℕ} (hφ:x1 φ) (l:G φ k) (J:Y ι) (hJ:∀ j∈J,∃ T,j∈T/\N φ T≠0):(J.card:O)*2^fc ι <=2^(k+1)*k*(univ.filter fun x=>φ x≠0).card:=by
 have c:=a9 (ι:=ι);have d:∀ j∈J,(2:O)^fc ι <=2^(k+1)*∑ x,E j φ x^2:=by
  intro j q;obtain ⟨T,e,f⟩:=hJ j q;obtain ⟨x₀,hx₀⟩:=(s9 j φ).mpr ⟨T,e,f⟩;have a:=j8 (l.deriv j) hx₀;have g:((2:O)^fc ι) <=2^(k-1)*((univ.filter fun x=>E j φ x≠0).card:O):=by
   exact_mod_cast a
  have r:((univ.filter fun x=>E j φ x≠0).card:O)/4<=∑ x,E j φ x^2:=by
   rw[nV];push_cast;rw[oH];refine lY fun x _=>?_;split_ifs with p
   . linarith [Q2 hφ j x p]
   . rw[zero_div]
     exact mZ _
  have b:(2:O)^(k+1)=4*2^(k-1)\/k=0:=by
   rcases vl k with h|h
   . right;exact h
   . left
     rw[show k+1=(k-1)+2 by omega,mE];ring
  rcases b with b|i
  . rw[b]
    nlinarith [pow_pos (ol:(0:O)<2) (k-1)]
  . subst i
    exfalso;exact f (l T (mj.mpr ⟨j,e⟩))
 have n:(J.card:O)*2^fc ι <=2^(k+1)*∑ j∈J,∑ x,E j φ x^2:=by
  rw[lV]
  calc (J.card:O)*2^fc ι=∑ j∈J,(2:O)^fc ι:= by
        rw[mb,lX]
   _ <= _:=lY d
 have m:∑ j∈J,∑ x,E j φ x^2<=k*(univ.filter fun x=>φ x≠0).card:=by
  calc ∑ j∈J,∑ x,E j φ x^2 <= ∑ j,∑ x,E j φ x^2:=lU (nh _) (fun j _ _=>nA fun x _=>mZ _)
   _ = (2:O)^fc ι*∑ T:Y ι,(T.card:O)*N φ T^2:= by
        simp_rw [U8];rw[<- lV,bo]
   _ <= (2:O)^fc ι*∑ T:Y ι,(k:O)*N φ T^2:= by
        refine lG (lY fun T _=>?_) c.le;by_cases f:N φ T=0
        . simp[f]
        . have:T.card<=k:= by
           by_contra h;exact f (l T (nv.mp h))
          have:(T.card:O)<=k:=by exact_mod_cast this
          nlinarith [mZ (N φ T)]
   _ = k*(univ.filter fun x=>φ x≠0).card:= by
        rw[<- lV,<- C2 hφ];ring
 have s:(0:O)<=2^(k+1):=by positivity
 nlinarith
end
section
lemma jt (S:Y ι):N (fun _:ι->Z=>(1:O)) S=if S=∅ then 1 else 0:=by
 have h:=y7 (∅:Y ι) S;have hf:U (∅:Y ι)=fun _=>(1:O):=funext e5;rw[hf] at h;rw[h];by_cases a:S=∅
 . simp[a]
 . simp[a,Ne.symm a]
lemma d1 {A:Y ι} {φ:(ι->Z)->O} (hφ:∀ x y,(∀ i∈A,x i=y i)->φ x=φ y) {S:Y ι} (f:¬ S⊆A):N φ S=0:=by
 obtain ⟨i,c,d⟩:=not_subset.mp f;have a:∑ x,φ x*U S x=0:=by
  refine i9 i _ fun x=>?_;rw[m0 c];have:φ (a4 i x)=φ x:=by
   refine hφ _ _ fun j e=>?_;have b:j≠i:=fun h=>d (h ▸ e);simp[a4,lF b]
  rw[this];ring
 rw[N,a,me]
lemma bH (φ:(ι->Z)->O) (v6 T:Y ι):N (fun x=>φ x*U v6 x) T=N φ (symmDiff T v6):=by
 unfold N;congr 1;refine lH rfl fun x _=>?_;rw[mg,z9,symmDiff_comm]
lemma cq {A:Y ι} {φ a:(ι->Z)->O} (hφ:∀ x y,(∀ i∈A,x i=y i)->φ x=φ y) (hψ:∀ x y,(∀ i∉A,x i=y i)->a x=a y):∑ x,φ x*a x=(2:O)^fc ι*(N φ ∅*N a ∅):=by
 rw[V6,mo ∅]
 . intro S _ e
   by_cases c:S⊆A
   . obtain ⟨i,d⟩:=ma.mpr e
     have hψ':∀ x y,(∀ i∈Aᶜ,x i=y i)->a x=a y:=fun x y h=>hψ x y fun i d=>h i (oD.mpr d)
     have b:¬ S⊆Aᶜ:=fun h=>oD.mp (h d) (c d);rw[d1 hψ' b,me]
   . rw[d1 hφ c,mn]
 . simp
lemma aq {A:Y ι} {φ a:(ι->Z)->O} (hφ:∀ x y,(∀ i∈A,x i=y i)->φ x=φ y) (hψ:∀ x y,(∀ i∉A,x i=y i)->a x=a y) (S:Y ι):N (fun x=>φ x*a x) S=N φ (S∩A)*N a (S \ A):=by
 have b:∀ x,U S x=U (S∩A) x*U (S \ A) x:=by
  intro x;have h:=gk S A x x;have f:a8 A x x=x:=funext fun i=>by simp[a8]
  rwa[f] at h
 have d:=cq (A:=A) (φ:=fun x=>φ x*U (S∩A) x) (a:=fun x=>a x*U (S \ A) x) (fun x y h=>by
   show φ x*U (S∩A) x=φ y*U (S∩A) y;rw[hφ x y h];congr 1;refine mq rfl fun i c=>?_;rw[h i (ms.mp c).2]) (fun x y h=>by
   show a x*U (S \ A) x=a y*U (S \ A) y;rw[hψ x y h];congr 1;refine mq rfl fun i c=>?_;rw[h i (lJ.mp c).2])
 have e:∀ (g:(ι->Z)->O) (v6:Y ι),N (fun x=>g x*U v6 x) ∅=N g v6:=by
  intro g v6;rw[bH];congr 1;simp
 rw[e,e] at d;have j:∑ x,φ x*a x*U S x=∑ x,φ x*U (S∩A) x*(a x*U (S \ A) x):=lH rfl fun x _=>by rw[b x];ring
 rw[N,j,d,<- mg,inv_mul_cancel₀ e6,ml]
lemma Y7 {α:Type*} [dE α] (s:Y α) (D:α->Y ι) (t:∀ a∈s,∀ b∈s,a≠b->Disjoint (D a) (D b)) (g:α->(ι->Z)->O) (q:∀ a∈s,∀ x y,(∀ i∈D a,x i=y i)->g a x=g a y) (S:Y ι):N (fun x=>∏ a∈s,g a x) S =if S⊆s.biUnion D then ∏ a∈s,N (g a) (S∩D a) else 0:=by
 induction s using oB generalizing S with
 | empty =>
  simp only[Finset.prod_empty,biUnion_empty,subset_empty,jt]
 | insert a s r ih =>
  have n:∀ a∈s,∀ b∈s,a≠b->Disjoint (D a) (D b):=fun a' ha' b d hab =>
   t a' (mh ha') b (mh d) hab
  have j:∀ a∈s,∀ x y,(∀ i∈D a,x i=y i)->g a x=g a y:=fun a' ha' =>
   q a' (mh ha')
  have c:∀ b∈s,Disjoint (D a) (D b):=fun b d =>
   t a (md a s) b (mh d) (by rintro rfl;exact r d)
  simp_rw [nn r];rw[aq (A:=D a) (q a (md a s)) ?_ S,ih n j]
  . have e:∀ b∈s,(S \ D a)∩D b=S∩D b:=by
     intro b d;ext i;simp only[ms,lJ];constructor
     . rintro ⟨⟨p,_⟩,l⟩
       exact ⟨p,l⟩
     . rintro ⟨p,l⟩
       exact ⟨⟨p,oF.mp (c b d) l⟩,l⟩
    have f:S \ D a⊆s.biUnion D↔S⊆(insert a s).biUnion D:=by
     rw[biUnion_insert];simp
    by_cases k:S⊆(insert a s).biUnion D
    . rw[lR (f.mpr k),lR k]
      congr 1;exact mq rfl fun b d=>by rw[e b d]
    . rw[lS (fun h=>k (f.mp h)),lS k,me]
  . intro x y m
    refine mq rfl fun b d=>j b d x y fun i u=>m i ?_;exact oF.mp (c b d) u
lemma ju (j:ι) (u:Z) (S:Y ι):N (fun x=>if x j=u then (1:O) else 0) S =(if S=∅ then 1/2 else 0)+(if S={j} then sG u/2 else 0):=by
 have a:(fun x:ι->Z=>if x j=u then (1:O) else 0) =fun x=>(fun x=>1/2*U ∅ x) x+(fun x=>sG u/2*U {j} x) x:=by
  funext x;simp only[e5,i3];by_cases h:x j=u
  . rw[lR h,h]
    have:=m6 u;linarith
  . rw[lS h,m7 (Ne.symm h)]
    have:=m6 u;linarith
 rw[a,Z8,g0,g0,y7,y7];by_cases c:S=∅
 . subst c
   have:({j}:Y ι)≠∅:=singleton_ne_empty j;simp[this]
 . by_cases b:S={j}
   . subst b
     simp
   . simp[c,b,Ne.symm c,Ne.symm b]
lemma symmDiff_singleton_of_notMem {T:Y ι} {a:ι} (h:a∉T):symmDiff T {a}=insert a T:=by
 ext i;simp only[mI,lN,mc];constructor
 . rintro (⟨b,_⟩ | ⟨b,_⟩)
   . exact Or.inr b
   . exact Or.inl b
 . rintro (b | b)
   . exact Or.inr ⟨b,b ▸ h⟩
   . exact Or.inl ⟨b,fun h'=>h (h' ▸ b)⟩
def w6 (P:Y ι) (c:ι->Z) (Bs:Y (Y ι)) (ε:ι->Z) (x:ι->Z):Prop:=(∀ j∈P,x j=c j)/\∀ B∈Bs,∀ j∈B,∀ j'∈B,ε j*x j=ε j'*x j'
instance (P:Y ι) (c:ι->Z) (Bs:Y (Y ι)) (ε:ι->Z) (x:ι->Z):Decidable (w6 P c Bs ε x):=inferInstanceAs (Decidable ((∀ j∈P,x j=c j) /\∀ B∈Bs,∀ j∈B,∀ j'∈B,ε j*x j=ε j'*x j'))
def ar (P:Y ι) (Bs:Y (Y ι)):Prop:=(∀ B∈Bs,2<=B.card)/\(∀ B∈Bs,∀ B'∈Bs,B≠B'->Disjoint B B') /\∀ B∈Bs,Disjoint B P
lemma fh {φ:(ι->Z)->O} {T:Y ι} (a:∀ S,N φ S≠0->S.card<=T.card) (z:ι->Z):N (fun y=>φ (a8 Tᶜ z y)) T=N φ T:=by
 rw[d6,mo T]
 . rw[inter_compl,e5,mm]
 . intro S f e
   simp only[lE,lK,mf] at f;rw[F0] at f;have b:T⊆S:=by
    rw[<- f];exact nR
   have d:T.card<S.card:=px (Finset.ssubset_iff_subset_ne.mpr ⟨b,fun h=>e h.symm⟩)
   by_cases c:N φ S=0
   . simp[c]
   . exact absurd (a S c) (nv.mpr d)
 . intro h
   simp at h
lemma jv {T:Y ι} {s:Y (ι->Z)} (a:∀ z:ι->Z,∃ x∈s,∀ i∉T,x i=z i) (hcard:2^T.card*s.card<=2^fc ι) {x x':ι->Z} (f:x∈s) (c:x'∈s) (h:∀ i∉T,x i=x' i):x=x':=by
 have hc:(univ:Y ({i // i∉T}->Z)).card=2^(fc ι - T.card):=by
  rw[mv,oM,no,card_subtype_compl,nr]
 have d:s.card<=(univ:Y ({i // i∉T}->Z)).card:=by
  rw[hc];have j:T.card<=fc ι:=oX T;have k:2^fc ι=2^T.card*2^(fc ι - T.card):=by
   rw[<- mE];congr 1;omega
  rw[k] at hcard;exact vr hcard (by positivity)
 refine inj_on_of_surj_on_of_card_le (s:=s) (t:=univ) (fun x _=>fun i:{i // i∉T}=>x i) (fun _ _=>lK _) ?_ d f c ?_
 . intro w _
   obtain ⟨y,e,b⟩:=a (fun i=>if g:i∈T then 1 else w ⟨i,g⟩);refine ⟨y,e,funext fun i=>?_⟩;rw[b i i.2];simp[i.2]
 . funext i
   exact h i i.2
lemma fS {w:(ι->Z)->Z} (j:G (fun x=>sG (w x)) 1):(∃ s,∀ x,w x=s)\/∃ m s,∀ x,w x=s*x m:=by
 by_cases h:∃ m,N (fun x=>sG (w x)) {m}≠0
 . right
   obtain ⟨m,k⟩:=h;have e:∀ x,E m (fun x=>sG (w x)) x=N (fun x=>sG (w x)) {m}:=by
    intro x;rw[U7,mo ∅]
    . simp
    . intro S _ g
      by_cases c:m∈S
      . simp[c]
      . rw[lS c,j (insert m S) ?_,mn]
        rw[lP c];have:=mj.mpr (ma.mpr g);omega
    . simp
   have b:∀ x,sG (w (lI x m 1))=N (fun x=>sG (w x)) {m} /\sG (w (lI x m (-1)))=-N (fun x=>sG (w x)) {m}:=by
    intro x;have a:=e x;simp only[E] at a;rcases l8 (w (lI x m 1)) with n|n <;>
     rcases l8 (w (lI x m (-1))) with l|l <;>
     rw[n,l] at a ⊢
    . exact absurd (by linarith) k
    . constructor <;> linarith
    . constructor <;> linarith
    . exact absurd (by linarith) k
   refine ⟨m,w (lI (fun _=>1) m 1),fun x=>l9 ?_⟩;rw[n3,(b _).1];rcases lQ (x m) with d|d
   . have f:lI x m 1=x:=by
      rw[<- d];exact mz m x
     rw[<- (b x).1,f,d,j3,mm]
   . have f:lI x m (-1)=x:=by
      rw[<- d];exact mz m x
     have a:=(b x).2;rw[f] at a;rw[a,d,m5,j3];ring
 . left
   push Not at h;have hconst:∀ x,sG (w x)=N (fun x=>sG (w x)) ∅:=by
    intro x;rw[show sG (w x)=∑ S,N (fun x=>sG (w x)) S*U S x from
     fE (fun x=>sG (w x)) x,mo ∅]
    . simp
    . intro S _ g
      rw[show N (fun x=>sG (w x)) S=0 from ?_,mn];rcases ve 1 S.card with a|a
      . exact j S a
      . obtain ⟨i,p⟩:=card_eq_one.mp (mr a (mj.mpr (ma.mpr g)))
        rw[p];exact h i
    . simp
   exact ⟨w (fun _=>1),fun x=>l9 ((hconst x).trans (hconst _).symm)⟩
lemma dO {φ:(ι->Z)->O} {T:Y ι} (e:∀ x x',φ x≠0->φ x'≠0->(∀ i∉T,x i=x' i)->x=x') {x:ι->Z} (p:φ x≠0) {v6:Y ι} (n:v6⊆T):N (fun y=>φ (a8 Tᶜ x y)) v6=φ x*U v6 x/2^T.card:=by
 have k:(fun y=>φ (a8 Tᶜ x y)) =fun y=>φ x*∏ i∈T,(if y i=x i then (1:O) else 0):=by
  funext y;by_cases m:∀ i∈T,y i=x i
  . have q:a8 Tᶜ x y=x:=funext fun i=>by
     by_cases c:i∈T
     . simp[a8,c,m i c]
     . simp[a8,c]
    rw[q,Finset.prod_eq_one (fun i c=>lR (m i c)),mm]
  . push Not at m
    obtain ⟨i,c,hne⟩:=m;rw[pu c (lS hne),me];by_contra t;have l:=e _ _ t p (fun i' hi'=>by simp[a8,hi']);apply hne;have s:=congrFun l i;simpa[a8,c] using s
 have g:v6⊆T.biUnion (fun i=>({i}:Y ι)):=by
  intro i c;simp only[mY,lN];exact ⟨i,n c,rfl⟩
 have f:N (fun y=>∏ i∈T,if y i=x i then (1:O) else 0) v6 =∏ i∈T,N (fun y=>if y i=x i then (1:O) else 0) (v6∩{i}):=by
  have h:=Y7 T (fun i=>({i}:Y ι)) (fun a _ b _ hab=>disjoint_singleton.mpr hab) (fun i y=>if y i=x i then (1:O) else 0) (fun i _ y y' h=>by rw[h i (mem_singleton_self i)]) v6
  rw[lR g] at h;exact h
 have j:∀ i∈T,N (fun y=>if y i=x i then (1:O) else 0) (v6∩{i}) =(if i∈v6 then sG (x i) else 1)/2:=by
  intro i _;rw[ju];by_cases d:i∈v6
  . have l:v6∩{i}={i}:=by
     ext a;simp only[ms,lN];constructor
     . exact fun h=>h.2
     . rintro rfl
       exact ⟨d,rfl⟩
    rw[l,lS (singleton_ne_empty i),lR rfl,lR d,nd]
  . have l:v6∩{i}=∅:=by
     ext a;simp only[ms,lN,nf,iff_false,not_and]
     rintro r rfl;exact d r
    rw[l,lR rfl,lS (singleton_ne_empty i).symm,lS d,nj]
 rw[k,g0,f,mq rfl j,prod_div_distrib,pt,inter_eq_right.mpr n,nT]
 simp only[U];ring
lemma dp [QW ι] {φ:(ι->Z)->O} (T:Y ι) (a:ι->ι) (F:ι->Z) (C₀:O) (hC₀:C₀≠0) (v:∀ x,φ x≠0↔∀ j∈T,x j=if a j∈T then F j else F j*x (a j)) (h:∀ x,φ x≠0->φ x=C₀*U T x):∃ (P:Y ι) (c:ι->Z) (Bs:Y (Y ι)) (D:ι->Z) (n5:Y ι->ι) (C:O),C≠0/\ar P Bs/\(∀ B∈Bs,n5 B∈B) /\P.card+∑ B∈Bs,(B.card-1)=T.card /\∀ x,φ x=if w6 P c Bs D x then
    C*∏ B∈Bs,sG (D (n5 B)*x (n5 B))^(B.card-1) else 0:=by
 obtain ⟨P,hP⟩:∃ P:Y ι,P=T.filter (fun j=>a j∈T):=⟨_,rfl⟩;obtain ⟨Q,hQ⟩:∃ Q:Y ι,Q=T.filter (fun j=>a j∉T):=⟨_,rfl⟩;have q:∀ j,j∈P↔j∈T/\a j∈T:=fun j=>by rw[hP,lE]
 have d:∀ j,j∈Q↔j∈T/\a j∉T:=fun j=>by rw[hQ,lE]
 obtain ⟨b,S⟩:∃ b:ι->Y ι,∀ m,b m=insert m (Q.filter (fun j=>a j=m)):=⟨_,fun m=>rfl⟩
 have mem_blk:∀ m i,i∈b m↔i=m\/(i∈Q/\a i=m):=fun m i=>by rw[S,mc,lE]
 have self_mem_blk:∀ m,m∈b m:=fun m=>(mem_blk m m).mpr (Or.inl rfl);have l:∀ m,∀ i∈b m,i∉T->i=m:=by
  intro m i K J;rcases (mem_blk m i).mp K with h | ⟨h,_⟩
  . exact h
  . exact absurd ((d i).mp h).1 J
 have g:∀ m∈Q.image a,m∉T:=by
  intro m f;obtain ⟨j,e,rfl⟩:=WW.mp f;exact ((d j).mp e).2
 have r:Set.InjOn b (Q.image a:Y ι):=by
  intro m f H hm' h;have n:m∈b H:=by
   rw[<- h];exact self_mem_blk m
  exact l H m n (g m f)
 have k:∀ m∈Q.image a,(b m).card-1=(Q.filter (fun j=>a j=m)).card:=by
  intro m f;have c0:m∉Q.filter (fun j=>a j=m):=fun h =>
   g m f ((d m).mp (lE.mp h).1).1
  rw[S,lP c0,vm]
 have s:∀ j∈Q,a j∈Q.image a:=fun j e=>mem_image_of_mem a e;obtain ⟨D,εT,εnT⟩:∃ D:ι->Z,(∀ j∈T,D j=F j)/\∀ j,j∉T->D j=1:=⟨fun j=>if j∈T then F j else 1,fun j e=>lR e,fun j e=>lS e⟩
 obtain ⟨n5,rep_blk⟩:∃ n5:Y ι->ι,∀ m,m∉T->n5 (b m)=m:=by
  refine ⟨fun B=>Classical.epsilon (fun m=>m∈B/\m∉T),fun m f=>?_⟩;have w:=Classical.epsilon_spec (p:=fun H=>H∈b m/\H∉T)
   ⟨m,self_mem_blk m,f⟩
  exact l m _ w.1 w.2
 refine ⟨P,F,(Q.image a).image b,D,n5,C₀*((∏ j∈P,sG (F j))*∏ j∈Q,sG (F j)),?_,⟨?_,?_,?_⟩,?_,?_,?_⟩
 . exact mC hC₀ (mC (nF.mpr fun j _=>sgn_ne_zero _) (nF.mpr fun j _=>sgn_ne_zero _))
 . intro B L
   obtain ⟨m,f,rfl⟩:=WW.mp L;obtain ⟨j,e,h5⟩:=WW.mp f;have h2:j∈b m:=(mem_blk m j).mpr (Or.inr ⟨e,h5⟩);have hne:j≠m:=fun h=>g m f (h ▸ ((d j).mp e).1);exact one_lt_card.mpr ⟨j,h2,m,self_mem_blk m,hne⟩
 . intro B L B' hB' hne
   obtain ⟨m,f,rfl⟩:=WW.mp L;obtain ⟨H,hm',rfl⟩:=WW.mp hB';have e1:m≠H:=fun h=>hne (by rw[h]);refine lL.mpr fun i K hi'=>?_;rcases (mem_blk m i).mp K with n | ⟨n,h2⟩ <;>
    rcases (mem_blk H i).mp hi' with V | ⟨V,h4⟩
   . exact e1 (n.symm.trans V)
   . exact g m f (n ▸ ((d i).mp V).1)
   . exact g H hm' (V ▸ ((d i).mp n).1)
   . exact e1 (h2.symm.trans h4)
 . intro B L
   obtain ⟨m,f,rfl⟩:=WW.mp L;refine lL.mpr fun i K e3=>?_;rcases (mem_blk m i).mp K with n | ⟨n,_⟩
   . exact g m f (n ▸ ((q i).mp e3).1)
   . exact ((d i).mp n).2 ((q i).mp e3).2
 . intro B L
   obtain ⟨m,f,rfl⟩:=WW.mp L;rw[rep_blk m (g m f)];exact self_mem_blk m
 . have A:∑ m∈Q.image a,(Q.filter (fun j=>a j=m)).card=Q.card:=(card_eq_sum_card_fiberwise (fun j e=>s j e)).symm
   rw[sum_image r,lH rfl k,A,hP,hQ];exact mQ _
 . intro x
   have z:w6 P F ((Q.image a).image b) D x↔φ x≠0:=by
    rw[v x];constructor
    . rintro ⟨h6,h7⟩ j e
      by_cases u:a j∈T
      . rw[lR u]
        exact h6 j ((q j).mpr ⟨e,u⟩)
      . rw[lS u]
        have e2:j∈Q:=(d j).mpr ⟨e,u⟩;have n:=h7 (b (a j)) (mem_image_of_mem b (s j e2)) j ((mem_blk _ j).mpr (Or.inr ⟨e2,rfl⟩)) (a j) (self_mem_blk _)
        rw[εT j e,εnT _ u,ml] at n;rw[<- n,<- mg,lZ,ml]
    . intro h
      refine ⟨fun j e=>?_,fun B L i K i' hi'=>?_⟩
      . obtain ⟨y,u⟩:=(q j).mp e
        have n:=h j y;rwa[lR u] at n
      . obtain ⟨m,f,rfl⟩:=WW.mp L
        have b1:∀ i∈b m,D i*x i=x m:=by
         intro i K;rcases (mem_blk m i).mp K with n | ⟨n,h2⟩
         . rw[n,εnT m (g m f),ml]
         . obtain ⟨J,h0⟩:=(d i).mp n
           have V:=h i J;rw[lS h0,h2] at V;rw[εT i J,V,<- mg,lZ,ml]
        rw[b1 i K,b1 i' hi']
   by_cases W:φ x≠0
   . rw[lR (z.mpr W),h x W]
     have b2:=(v x).mp W;have e4:U T x=(∏ j∈P,sG (F j)) * ((∏ j∈Q,sG (F j))*∏ j∈Q,sG (x (a j))):=by
      rw[U,<- prod_filter_mul_prod_filter_not T (fun j=>a j∈T),<- hP,<- hQ];congr 1
      . refine mq rfl fun j e=>?_
        obtain ⟨y,u⟩:=(q j).mp e;rw[b2 j y,lR u]
      . rw[<- mJ]
        refine mq rfl fun j e=>?_;obtain ⟨y,u⟩:=(d j).mp e;rw[b2 j y,lS u,n3]
     have A:∏ m∈Q.image a,∏ j∈Q.filter (fun j=>a j=m),sG (x (a j)) =∏ j∈Q,sG (x (a j)):=prod_fiberwise_of_maps_to s _
     have t:∏ B∈(Q.image a).image b,sG (D (n5 B)*x (n5 B))^(B.card-1)=∏ j∈Q,sG (x (a j)):=by
      rw[prod_image r,<- A];refine mq rfl fun m f=>?_;rw[rep_blk m (g m f),k m f,εnT m (g m f),ml,<- nT];refine mq rfl fun j e=>?_;rw[(lE.mp e).2]
     rw[t,e4];ring
   . rw[oI] at W
     rw[lS (fun h=>z.mp h W),W]
lemma C8 {φ:(ι->Z)->O} {k:ℕ} (a:2^k*(univ.filter fun x=>φ x≠0).card=2^fc ι):∃ x,φ x≠0:=by
 by_contra h;push Not at h;have b:(univ.filter fun x=>φ x≠0)=∅:=filter_eq_empty_iff.mpr fun x _=>oI.mpr (h x)
 rw[b,po,me] at a;exact absurd a.symm (mT _ mB)
lemma cr [QW ι] {φ:(ι->Z)->O} {k:ℕ} (hk:G φ k) (l:2^k*(univ.filter fun x=>φ x≠0).card=2^fc ι):∃ (P:Y ι) (c:ι->Z) (K:Y (Y ι)) (ε:ι->Z) (n5:Y ι->ι) (C:O),C≠0/\ar P K/\(∀ B∈K,n5 B∈B) /\P.card+∑ B∈K,(B.card-1)=k /\∀ x,φ x=if w6 P c K ε x then
    C*∏ B∈K,sG (ε (n5 B)*x (n5 B))^(B.card-1) else 0:=by
 obtain ⟨x₀,hx₀⟩:=C8 l;obtain ⟨S₀,hS₀⟩:=q5 hx₀;have hne:(univ.filter fun S:Y ι=>N φ S≠0).Nonempty:=⟨S₀,by simp[hS₀]⟩;obtain ⟨T,hT,e⟩:=exists_max_image _ Finset.card hne;simp only[lE,lK,mf] at hT e;have h3:T.card<=k:=by
  by_contra h;exact hT (hk T (nv.mp h))
 have F:G φ T.card:=fun S hS=>by
  by_contra h;exact absurd (e S h) (nv.mpr hS)
 have e4:k<=T.card:=by
  have f:=j8 F hx₀;rw[<- l] at f;have b2:0<(univ.filter fun x=>φ x≠0).card:=mj.mpr ⟨x₀,by simp[hx₀]⟩
  have J:2^k<=2^T.card:=vv f b2;exact (vn (by norm_num)).mp J
 have d:T.card=k:=mr h3 e4;have A:∀ z,N (fun y=>φ (a8 Tᶜ z y)) T=N φ T:=fh e;have g:∀ z:ι->Z,∃ x∈(univ.filter fun x=>φ x≠0),∀ i∉T,x i=z i:=by
  intro z;have hz:N (fun y=>φ (a8 Tᶜ z y)) T≠0:=by
   rw[A z];exact hT
  obtain ⟨y,hy⟩:=g8 hz;exact ⟨a8 Tᶜ z y,by simpa using hy,fun i q=>by simp[a8,q]⟩
 have b:∀ x x',φ x≠0->φ x'≠0->(∀ i∉T,x i=x' i)->x=x':=by
  intro x x' V hx' h;exact jv g (by rw[d,l]) (by simpa using V) (by simpa using hx') h
 have h:∀ x,φ x≠0->φ x=N φ T*2^k*U T x:=by
  intro x V;have f:=dO b V (subset_refl T);rw[A x,d] at f;rw[f,div_mul_cancel₀ _ (mT _ mB),mg,q4,mm]
 choose p u a using g;have L:∀ z,φ (p z)≠0:=fun z=>(lE.mp (u z)).2;have H:∀ z,∀ j∈T,sG (p z j)=(N φ T)⁻¹ *
   ∑ S∈univ.filter (fun S=>S \ Tᶜ=T.erase j),N φ S*U (S∩Tᶜ) z:=by
  intro z j n;have f:=dO b (L z) (pw j T);rw[d6] at f;have J:∀ S,U (S∩Tᶜ) (p z)=U (S∩Tᶜ) z:=fun S =>
   mq rfl fun i q=>by rw[a z i (oD.mp (ms.mp q).2)]
  simp_rw [J] at f;rw[f,h (p z) (L z),w9 n (p z),d];have c0:=q4 (T.erase j) (p z);have h5:(2:O)^k≠0:=mT _ mB
  calc sG (p z j)=(N φ T)⁻¹*N φ T*(2^k/2^k)*sG (p z j) * (U (T.erase j) (p z)*U (T.erase j) (p z)):= by
        rw[inv_mul_cancel₀ hT,div_self h5,c0];ring
   _ = _:=by ring
 have hdeg:∀ j∈T,G (fun z=>sG (p z j)) 1:=by
  intro j n;refine G.congr ?_ (fun z=>(H z j n).symm);refine G.const_mul (G.sum fun S hS=>?_) _;by_cases e1:N φ S=0
  . exact (l1 _).congr fun x=>by rw[e1,mn]
  . have h6:S.card<=k:=by
     by_contra h;exact e1 (hk S (nv.mp h))
    have h4:S∩T=T.erase j:=by
     have:=(lE.mp hS).2;rwa[F0] at this
    have hcard:(S∩Tᶜ).card<=1:=by
     have f:=card_inter_add_card_sdiff S T;have J:S∩Tᶜ=S \ T:=by
      ext i;simp
     rw[h4,ny n,d] at f;rw[J];omega
    exact ((i5 _).mono hcard).const_mul _
 have w:∀ j∈T,∃ t s,(t∈T/\∀ z,p z j=s)\/(t∉T/\∀ z,p z j=s*z t):=by
  intro j n;rcases fS (hdeg j n) with ⟨s,r⟩ | ⟨m,s,r⟩
  . exact ⟨j,s,Or.inl ⟨n,r⟩⟩
  . refine ⟨m,s,Or.inr ⟨fun hm=>?_,r⟩⟩
    have e3:p (fun _=>1)=p (lI (fun _=>1) m (-1)):=by
     refine b _ _ (L _) (L _) fun i q=>?_;rw[a _ i q,a _ i q];have h0:i≠m:=fun h=>q (h ▸ hm);simp[lF h0]
    have f:=r (fun _=>1);have J:=r (lI (fun _=>1) m (-1));rw[e3,J,mi] at f;exact d5 1 (nq f).symm
 choose! tgt sg W using w;have D:∀ x,φ x≠0↔∀ j∈T,x j=if tgt j∈T then sg j else sg j*x (tgt j):=by
  intro x;have Q:∀ j∈T,p x j=if tgt j∈T then sg j else sg j*x (tgt j):=by
   intro j n;rcases W j n with ⟨ht,r⟩ | ⟨ht,r⟩
   . rw[lR ht,r]
   . rw[lS ht,r]
  constructor
  . intro V j n
    rw[<- Q j n,b _ _ (L x) V (a x)]
  . intro h
    have e2:p x=x:=funext fun i=>by
     by_cases q:i∈T
     . rw[Q i q,h i q]
     . exact a x i q
    rw[<- e2];exact L x
 obtain ⟨P,c,K,ε,n5,C,hC,hB,b1,v,hφ⟩:=dp T tgt sg (N φ T*2^k) (mC hT (mT _ mB)) D h
 exact ⟨P,c,K,ε,n5,C,hC,hB,b1,v.trans d,hφ⟩
lemma s7 [QW ι] {φ:(ι->Z)->O} {k:ℕ} (n:G φ k) (d:2^k*(univ.filter fun x=>φ x≠0).card=2^fc ι) (i:∀ x,φ (fun j=>-x j)≠0↔φ x≠0):∃ (c:ι->Z) (e:Y (Y ι)) (f:ι->Z) (n5:Y ι->ι) (C:O),C≠0/\ar ∅ e/\(∀ B∈e,n5 B∈B) /\∑ B∈e,(B.card-1)=k /\∀ x,φ x=if w6 ∅ c e f x then
    C*∏ B∈e,sG (f (n5 B)*x (n5 B))^(B.card-1) else 0:=by
 obtain ⟨P,c,e,f,n5,C,q,r,g,b,hφ⟩:=cr n d;obtain ⟨x₀,hx₀⟩:=C8 d;have a:∀ x,φ x≠0->w6 P c e f x:=by
  intro x l;by_contra h;rw[hφ x,lS h] at l;exact l rfl
 have p:P=∅:=by
  rw[eq_empty_iff_forall_notMem];intro j m;have t:=(a x₀ hx₀).1 j m;have s:=(a _ ((i x₀).mpr hx₀)).1 j m;exact d5 (x₀ j) (t.trans s.symm)
 subst p;exact ⟨c,e,f,n5,C,q,r,g,by simpa using b,hφ⟩
end
section
namespace SupportGap
def S5 (T:Y ι) (z:ι->Z):Y (ι->Z):=piFinset fun i=>if i∈T then univ else {z i}
lemma aa {T:Y ι} {z x:ι->Z}:x∈S5 T z↔∀ i,i∉T->x i=z i:=by
 simp only[S5,mem_piFinset];refine forall_congr' fun i=>?_;by_cases a:i∈T
 . simp only[a,ou,lK,not_true_eq_false,false_implies]
 . simp only[a,pm,lN,not_false_eq_true,true_implies]
lemma iS {T:Y ι} {z x:ι->Z}:x∈S5 T z↔z∈S5 T x:=by
 simp only[aa];exact forall_congr' fun i=>oz fun _=>eq_comm
lemma gW {T:Y ι} {z x:ι->Z} (h:x∈S5 T z):S5 T x=S5 T z:=by
 ext y;simp only[aa] at h ⊢;exact forall_congr' fun i=>oz fun a=>by rw[h i a]
lemma jw (T:Y ι) (z:ι->Z):(S5 T z).card=2^T.card:=by
 rw[S5,card_piFinset];have h:∀ i,(if i∈T then (univ:Y Z) else {z i}).card =if i∈T then 2 else 1:=by
  intro i;split_ifs
  . rw[mv,no]
  . rw[mV]
 simp_rw [h];rw[pt,nK,nT]
lemma jx {v8:Type*} [AddCommMonoid v8] (T:Y ι) (F:(ι->Z)->v8):∑ z,∑ x∈S5 T z,F x=2^T.card • ∑ x,F x:=by
 rw[sum_comm' (t':=univ) (s':=fun x=>S5 T x) (fun z x=>by simp only[lK,mf,and_true];exact iS)]
 simp only[mb,jw,smul_sum]
lemma eE (T:Y ι) (p:(ι->Z)->Prop) [DecidablePred p]:∑ z,((S5 T z).filter p).card=2^T.card*(univ.filter p).card:=by
 have h:=jx T (fun x=>if p x then 1 else 0);simp only[<- nV,nI] at h;exact h
lemma iT {T:Y ι} {z x:ι->Z} {i:ι} (d:i∈T) (b:x∈S5 T z):a4 i x∈S5 T z:=by
 rw[aa] at b ⊢;intro k c;have a:k≠i:=fun h=>c (h ▸ d);rw[a4,lF a];exact b k c
lemma gs {T:Y ι} {z x:ι->Z} (h:x∈S5 T z) (S:Y ι):U S x=U (S∩T) x*U (S \ T) z:=by
 rw[U,U,U,<- prod_inter_mul_prod_sdiff S T];congr 1;refine mq rfl fun i a=>?_;rw[aa.mp h i (lJ.mp a).2]
lemma jy {T V:Y ι} (d:V⊆T) (z:ι->Z):∑ x∈S5 T z,U V x=if V=∅ then 2^T.card else 0:=by
 split_ifs with h
 . subst h
   simp[jw]
 . obtain ⟨i,b⟩:=ma.mpr h
   have a:∀ x∈S5 T z,a4 i x∈S5 T z:=fun x c=>iT (d b) c;have e:∑ x∈S5 T z,U V (a4 i x)=∑ x∈S5 T z,U V x:=sum_nbij' (a4 i) (a4 i) a a (fun x _=>D4 i x) (fun x _=>D4 i x) (fun x _=>rfl)
   simp only[m0 b,nM] at e;linarith
lemma bI {T v6:Y ι} (b:v6⊆T) (φ:(ι->Z)->O) (z:ι->Z):∑ x∈S5 T z,U v6 x*φ x =2^T.card*∑ S,if S∩T=v6 then N φ S*U (S \ T) z else 0:=by
 have c:∀ x∈S5 T z,U v6 x*φ x =∑ S,N φ S*U (S \ T) z*U (symmDiff v6 (S∩T)) x:=by
  intro x a;rw[fE φ x,lV];refine lH rfl fun S _=>?_;rw[gs a S,<- z9];ring
 rw[lH rfl c,mO,lV];refine lH rfl fun S _=>?_;rw[<- lV,jy (symmDiff_le_sup.trans (oA b
  nk))]
 simp only[symmDiff_eq_empty];by_cases h:S∩T=v6
 . simp only[h,ou]
   ring
 . simp only[Ne.symm h,h,pm]
   ring
lemma V9 {y:O} (h:y^2=1):y=1\/y=-1:=by
 have:(y-1)*(y+1)=0:=by linear_combination h
 rcases WK.mp this with a|a
 . left;linarith
 . right;linarith
lemma sgn_eq_of_add_ne_zero {u:Z} {l:O} (b:l^2=1) (h:sG u+l≠0):sG u=l:=by
 rcases V9 b with rfl|rfl <;>
  rcases l8 u with a|a <;> rw[a] at h ⊢ <;> norm_num at h
lemma sq_eq_one_of_degLE_one {L:(ι->Z)->O} (hL:G L 1) (hcard:4*(univ.filter fun x=>L x^2≠1).card<2^fc ι) (x:ι->Z):L x^2=1:=by
 by_contra c;have hdeg:G (fun y=>L y*L y+-1) 2:= ((hL.mul hL).mono (by norm_num)).add (dC _ _)
 have a:L x*L x+-1≠0:=fun h=>c (by linear_combination h);have d:=j8 hdeg a;have b:(univ.filter fun y=>L y*L y+-1≠0)=univ.filter fun y=>L y^2≠1:=by
  ext y;simp only[lE,lK,mf];constructor
  . exact fun h h'=>h (by linear_combination h')
  . exact fun h h'=>h (by linear_combination h')
 rw[b,show (2:ℕ)^2=4 by norm_num] at d;omega
lemma degLE_prod_card {α:Type*} [dE α] (s:Y α) {f:α->(ι->Z)->O} (h:∀ j∈s,G (f j) 1):G (fun x=>∏ j∈s,f j x) s.card:=by
 induction s using oB with
 | empty=>exact (dC 1 0).congr fun x=>by simp
 | insert a s b ih =>
  rw[lP b];have d:=(h a (md a s)).mul (ih fun j c=>h j (mh c))
  refine (d.congr fun x=>?_).mono (by omega);rw[nn b]
section MaxMask
variable {φ:(ι->Z)->O} {T:Y ι}
lemma eF (a:∀ S,N φ S≠0->S.card<=T.card):G φ T.card:=fun S b=>by
  by_contra h;exact absurd (a S h) (nv.mpr b)
lemma S6 (b:∀ S,N φ S≠0->S.card<=T.card) (z:ι->Z):∑ x∈S5 T z,U T x*φ x=2^T.card*N φ T:=by
 rw[bI nt,mo T]
 . simp
 . intro S _ c
   by_cases h:S∩T=T
   . have a:T⊆S:=h ▸ nR
     have d:N φ S=0:=by
      by_contra hne;exact c (nb a (b S hne)).symm
     simp[d]
   . simp[h]
 . simp
lemma bq (c:N φ T≠0) (a:∀ S,N φ S≠0->S.card<=T.card) (z:ι->Z):∃ x∈S5 T z,φ x≠0:=by
 by_contra hc;push Not at hc;have h:=S6 a z;rw[mw fun x b=>by rw[hc x b,me]] at h
 exact mC (mT _ mB) c h.symm
lemma dq (a:∀ S,N φ S≠0->S.card<=T.card) {j:ι} (b:j∈T):G (fun z=>∑ x∈S5 T z,U (T.erase j) x*φ x) 1:=by
 refine G.congr ?_ (fun z=>(bI (pw j T) φ z).symm);refine G.const_mul (G.sum fun S _=>?_) _;by_cases h:S∩T=T.erase j
 . by_cases c:N φ S=0
   . exact (l1 1).congr fun z=>by simp[c]
   . have hcard:(S \ T).card<=1:=by
      have d:=nw S T;have f:=a S c;have e:1<=T.card:=mj.mpr ⟨j,b⟩;rw[h,ny b] at d;omega
     exact (((i5 (S \ T)).mono hcard).const_mul (N φ S)).congr fun z=>by simp[h]
 . exact (l1 1).congr fun z=>by simp[h]
def S7 (φ:(ι->Z)->O) (T:Y ι) (j:ι) (z:ι->Z):O:=(2^T.card*N φ T)⁻¹*∑ x∈S5 T z,U (T.erase j) x*φ x
def z1 (φ:(ι->Z)->O) (T:Y ι) (x:ι->Z):O:=N φ T*∏ j∈T,(sG (x j)+S7 φ T j x)
lemma dP {z x:ι->Z} (h:x∈S5 T z) (j:ι):S7 φ T j x=S7 φ T j z:=by
 rw[S7,S7,gW h]
lemma eG (a:∀ S,N φ S≠0->S.card<=T.card) {j:ι} (b:j∈T):G (S7 φ T j) 1:=(dq a b).const_mul _
lemma gt (a:∀ S,N φ S≠0->S.card<=T.card):G (z1 φ T) T.card:=by
 refine (degLE_prod_card T fun j b=>?_).const_mul (N φ T);have c:G (U {j}) 1:=by simpa using i5 ({j}:Y ι)
 exact (c.add (eG a b)).congr fun x=>by rw[i3]
lemma W0 {z v:ι->Z} (c:v∈S5 T z) (e:∀ x∈S5 T z,x≠v->φ x=0) (g:(ι->Z)->O->O) (d:∀ x,g x 0=0):∑ x∈S5 T z,g x (φ x)=g v (φ v):=by
 refine mo v (fun x b a=>?_) (fun h=>absurd c h);rw[e x b a,d]
lemma aL (a:∀ S,N φ S≠0->S.card<=T.card) (g:N φ T≠0) {z v:ι->Z} (c:v∈S5 T z) (e:∀ x∈S5 T z,x≠v->φ x=0) {j:ι} (d:j∈T):S7 φ T j z=sG (v j):=by
 have b:=S6 a z;rw[W0 c e (fun x q=>U T x*q) (fun x=>me _)] at b;have f:=W0 c e (fun x q=>U (T.erase j) x*q) (fun x=>me _);rw[S7,f,<- b,w9 d v];have hne:sG (v j)*U (T.erase j) v*φ v≠0:=by
  rw[<- w9 d v,b];exact mC (mT _ mB) g
 rw[inv_mul_eq_iff_eq_mul₀ hne]
 linear_combination (-(U (T.erase j) v*φ v))*m6 (v j)
lemma ee (b:∀ S,N φ S≠0->S.card<=T.card) (m:N φ T≠0) {z v:ι->Z} (e:v∈S5 T z) (g:∀ x∈S5 T z,x≠v->φ x=0) {x:ι->Z} (d:x∈S5 T z):z1 φ T x=φ x:=by
 have hL:∀ j∈T,S7 φ T j x=sG (v j):=fun j f=>by rw[dP d,aL b m e g f]
 rw[z1,mq rfl fun j f=>by rw[hL j f]]
 by_cases c:x=v
 . subst c
   have k:=S6 b z;rw[W0 e g (fun x q=>U T x*q) (fun x=>me _)] at k;have l:∏ j∈T,(sG (x j)+sG (x j))=2^T.card*U T x:=by
    rw[U,<- nT,<- mJ];exact mq rfl fun j _=>by ring
   rw[l,<- mg,mS (N φ T),<- k]
   linear_combination (φ x)*q4 T x
 . obtain ⟨i,h⟩:∃ i,x i≠v i:=by
    by_contra hc;push Not at hc;exact c (funext hc)
   have a:i∈T:=by
    by_contra a;exact h ((aa.mp d i a).trans (aa.mp e i a).symm)
   rw[pu a (by rw[m7 h];ring),me,g x d c]
lemma L4 {z x y:ι->Z} (hL:∀ j∈T,S7 φ T j z^2=1) (h:x∈S5 T z) (g:y∈S5 T z) (e:z1 φ T x≠0) (d:z1 φ T y≠0):x=y:=by
 have b:∀ w∈S5 T z,z1 φ T w≠0->∀ j∈T,sG (w j)=S7 φ T j z:=by
  intro w l f j k;have a:=nz f;rw[nF] at a;have:=a j k;rw[dP l] at this;exact sgn_eq_of_add_ne_zero (hL j k) this
 funext i;by_cases c:i∈T
 . exact l9 ((b x h e i c).trans (b y g d i c).symm)
 . exact (aa.mp h i c).trans (aa.mp g i c).symm
lemma C9 {z:ι->Z} (h:((S5 T z).filter fun x=>φ x≠0).card=1):∃ v∈S5 T z,∀ x∈S5 T z,x≠v->φ x=0:=by
 obtain ⟨v,d⟩:=card_eq_one.mp h;have a:v∈(S5 T z).filter fun x=>φ x≠0:=by
  rw[d];exact mem_singleton_self v
 refine ⟨v,(lE.mp a).1,fun x e b=>?_⟩;by_contra c;have:x∈(S5 T z).filter fun x=>φ x≠0:=lE.mpr ⟨e,c⟩;rw[d,lN] at this;exact b this
lemma jS (J:N φ T≠0) (a:∀ S,N φ S≠0->S.card<=T.card):2^T.card*(univ.filter fun x=>φ x≠0).card=2^fc ι \/
   5*2^fc ι<=4*(2^T.card*(univ.filter fun x=>φ x≠0).card):=by
 set v5:=(univ.filter fun x=>φ x≠0).card with hN;set c:(ι->Z)->ℕ:=fun z=>((S5 T z).filter fun x=>φ x≠0).card with hc;have e:∑ z,c z=2^T.card*v5:=eE T _;have u:∀ z,1<=c z:=by
  intro z;obtain ⟨x,b,C⟩:=bq J a z;exact mj.mpr ⟨x,lE.mpr ⟨b,C⟩⟩
 have f:∑ _z:ι->Z,(1:ℕ)=2^fc ι:=by simp
 set B:=univ.filter fun z=>c z≠1 with W;have K:2^fc ι+B.card<=2^T.card*v5:=by
  rw[<- e,<- f,W,nV,<- lO];refine lY fun z _=>?_;have:=u z;split_ifs <;> omega
 by_cases s:5*2^fc ι<=4*(2^T.card*v5)
 . exact Or.inr s
 left;push Not at s;have L:4*B.card<2^fc ι:=by omega
 have g:∀ z,z∉B->∃ v∈S5 T z,∀ x∈S5 T z,x≠v->φ x=0:=by
  intro z i;refine C9 ?_;simpa[W] using i
 have hL:∀ j∈T,∀ z,S7 φ T j z^2=1:=by
  intro j q;refine sq_eq_one_of_degLE_one (eG a q) (lt_of_le_of_lt ?_ L);refine vj _ (lM fun z i=>?_);simp only[lE,lK,mf] at i;by_contra A;obtain ⟨v,D,P⟩:=g z A;exact i (by rw[aL a J D P q,ck])
 have V:∀ x,φ x=z1 φ T x:=by
  by_contra k;push Not at k;obtain ⟨x₀,hx₀⟩:=k;have p:G (fun x=>φ x+(-1)*z1 φ T x) T.card:=(eF a).add ((gt a).const_mul (-1))
  have hx₀':φ x₀+(-1)*z1 φ T x₀≠0:=fun h=>hx₀ (by linarith);have F:=j8 p hx₀';set v8:=(univ.filter fun x=>φ x+(-1)*z1 φ T x≠0).card with hM;set d:(ι->Z)->ℕ:=fun z=>((S5 T z).filter fun x=>φ x+(-1)*z1 φ T x≠0).card with hd
  have m:∑ z,d z=2^T.card*v8:=eE T _;have H:∀ z,d z+1<=c z+2*(if c z≠1 then 1 else 0):=by
   intro z;by_cases i:c z=1
   . obtain ⟨v,D,P⟩:=C9 i
     have t:d z=0:=by
      refine oY.mpr (filter_eq_empty_iff.mpr fun x b=>?_);rw[ee a J D P b];simp
     rw[t,i];simp
   . have r:((S5 T z).filter fun x=>φ x+(-1)*z1 φ T x≠0) ⊆ ((S5 T z).filter fun x=>φ x≠0) ∪ ((S5 T z).filter fun x=>z1 φ T x≠0):=by
      intro x b;simp only[lE,na] at b ⊢;by_cases h1:φ x=0
      . right
        refine ⟨b.1,fun w=>b.2 ?_⟩;rw[h1,w];ring
      . left
        exact ⟨b.1,h1⟩
     have Q:((S5 T z).filter fun x=>z1 φ T x≠0).card<=1:=by
      rw[card_le_one];intro x b y l;simp only[lE] at b l;exact L4 (fun j q=>hL j q z) b.1 l.1 b.2 l.2
     have w:=(lM r).trans (mD _ _);rw[lR i];simp only[hd,hc] at w ⊢;omega
  have w:=lY fun z (_:z∈(univ:Y (ι->Z)))=>H z;have e1:∑ z,(d z+1)=2^T.card*v8+2^fc ι:=by rw[lO,m,f]
  have e2:∑ z,(c z+2*(if c z≠1 then 1 else 0))=2^T.card*v5+2*B.card:=by rw[lO,<- lV,<- nV,e]
  rw[e1,e2] at w;linarith
 have n:∀ z,c z<=1:=by
  intro z;rw[card_le_one];intro x b y l;simp only[lE] at b l;exact L4 (fun j q=>hL j q z) b.1 l.1 (by rw[<- V];exact b.2) (by rw[<- V];exact l.2)
 rw[<- e,<- f];exact lH rfl fun z _=>mr (n z) (u z)
end MaxMask
end SupportGap
open SupportGap
lemma fy {φ:(ι->Z)->O} {s:ℕ} (f:G φ s) {x₀:ι->Z} (hx₀:φ x₀≠0):2^s*(univ.filter fun x=>φ x≠0).card=2^fc ι \/
   5*2^fc ι<=4*(2^s*(univ.filter fun x=>φ x≠0).card):=by
 obtain ⟨S₀,hS₀⟩:=q5 hx₀;have hne:(univ.filter fun S:Y ι=>N φ S≠0).Nonempty:=⟨S₀,by simp[hS₀]⟩;obtain ⟨T,e,a⟩:=exists_max_image _ Finset.card hne;simp only[lE,lK,mf] at e a;have d:T.card<=s:=by
  by_contra h;exact e (f T (nv.mp h))
 rcases ve T.card s with b|c
 . right
   have j:=j8 (eF a) hx₀;have i:2*2^T.card<=2^s:=by
    rw[<- pow_succ'];exact vb (by norm_num) b
   have g:=vg (univ.filter fun x=>φ x≠0).card i;rw[mg] at g;omega
 . rw[<- mr d c]
   exact jS e a
end
section
def a6 (T:Y ι) (z:ι->Z):Y (ι->Z):=piFinset fun i=>if i∈T then univ else {z i}
lemma w7 {T:Y ι} {z x:ι->Z}:x∈a6 T z↔∀ i,i∉T->x i=z i:=by
 simp only[a6,mem_piFinset];refine forall_congr' fun i=>?_;by_cases a:i∈T
 . simp only[a,ou,lK,not_true_eq_false,false_implies]
 . simp only[a,pm,lN,not_false_eq_true,true_implies]
lemma ef {T:Y ι} {z x:ι->Z}:x∈a6 T z↔z∈a6 T x:=by
 simp only[w7];exact forall_congr' fun i=>oz fun _=>eq_comm
lemma dr {T:Y ι} {z x:ι->Z} (h:x∈a6 T z):a6 T x=a6 T z:=by
 ext y;simp only[w7] at h ⊢;exact forall_congr' fun i=>oz fun a=>by rw[h i a]
lemma cs (T:Y ι) (z:ι->Z):(a6 T z).card=2^T.card:=by
 rw[a6,card_piFinset];have h:∀ i,(if i∈T then (univ:Y Z) else {z i}).card =if i∈T then 2 else 1:=by
  intro i;split_ifs
  . rw[mv,no]
  . rw[mV]
 simp_rw [h];rw[pt,nK,nT]
lemma ab (T:Y ι) (F:(ι->Z)->O):∑ z,∑ x∈a6 T z,F x=2^T.card*∑ x,F x:=by
 rw[sum_comm' (t':=univ) (s':=fun x=>a6 T x) (fun z x=>by simp only[lK,mf,and_true];exact ef)]
 simp only[mb,cs,lX,lV];push_cast;rfl
lemma eg {T:Y ι} {z x:ι->Z} {i:ι} (d:i∈T) (b:x∈a6 T z):a4 i x∈a6 T z:=by
 rw[w7] at b ⊢;intro k c;have a:k≠i:=fun h=>c (h ▸ d);rw[a4,lF a];exact b k c
lemma ct {T:Y ι} {z x:ι->Z} (h:x∈a6 T z) (S:Y ι):U S x=U (S∩T) x*U (S \ T) z:=by
 rw[U,U,U,<- prod_inter_mul_prod_sdiff S T];congr 1;refine mq rfl fun i a=>?_;rw[w7.mp h i (lJ.mp a).2]
lemma eH {T V:Y ι} (d:V⊆T) (z:ι->Z):∑ x∈a6 T z,U V x=if V=∅ then 2^T.card else 0:=by
 split_ifs with h
 . subst h
   simp[cs]
 . obtain ⟨i,b⟩:=ma.mpr h
   have a:∀ x∈a6 T z,a4 i x∈a6 T z:=fun x c =>
    eg (d b) c
   have e:∑ x∈a6 T z,U V (a4 i x)=∑ x∈a6 T z,U V x:=sum_nbij' (a4 i) (a4 i) a a (fun x _=>D4 i x) (fun x _=>D4 i x) (fun x _=>rfl)
   simp only[m0 b,nM] at e;linarith
lemma O1 {T v6:Y ι} (b:v6⊆T) (φ:(ι->Z)->O) (z:ι->Z):∑ x∈a6 T z,U v6 x*φ x =2^T.card*∑ S,if S∩T=v6 then N φ S*U (S \ T) z else 0:=by
 have c:∀ x∈a6 T z,U v6 x*φ x =∑ S,N φ S*U (S \ T) z*U (symmDiff v6 (S∩T)) x:=by
  intro x a;rw[fE φ x,lV];refine lH rfl fun S _=>?_;rw[ct a S,<- z9];ring
 rw[lH rfl c,mO,lV];refine lH rfl fun S _=>?_;rw[<- lV,eH (symmDiff_le_sup.trans (oA b
  nk))]
 simp only[symmDiff_eq_empty];by_cases h:S∩T=v6
 . simp only[h,ou]
   ring
 . simp only[Ne.symm h,h,pm]
   ring
lemma K7 {y:O} (b:∃ z:ℤ,y=z) (h:y≠0):1<=y^2:=by
 obtain ⟨z,rfl⟩:=b;have a:z≠0:=by exact_mod_cast h
 have:(1:ℤ)<=z^2:=by rcases lt_or_gt_of_ne a with c|c <;> nlinarith
 exact_mod_cast this
lemma p8 {y:O} (h:y^2=1):y=1\/y=-1:=by
 have:(y-1)*(y+1)=0:=by linear_combination h
 rcases WK.mp this with a|a
 . left;linarith
 . right;linarith
lemma sgn_eq_of_add_ne_zero {u:Z} {l:O} (b:l^2=1) (h:sG u+l≠0):sG u=l:=by
 rcases p8 b with rfl|rfl <;>
  rcases l8 u with a|a <;> rw[a] at h ⊢ <;> norm_num at h
lemma au (q:ℤ) {c:O} (hc:c=1\/c=-1):∃ m:ℤ,(q:O)^2-c*q=2*m:=by
 rcases hc with rfl|rfl
 . obtain ⟨m,a⟩:=even_mul_pred_self q
   refine ⟨m,?_⟩;have:((q*(q-1):ℤ):O)=((m+m:ℤ):O):=by rw[a]
   push_cast at this
   linear_combination this
 . obtain ⟨m,a⟩:=even_mul_succ_self q
   refine ⟨m,?_⟩;have:((q*(q+1):ℤ):O)=((m+m:ℤ):O):=by rw[a]
   push_cast at this
   linear_combination this
lemma sq_eq_one_of_degLE_one {L:(ι->Z)->O} (hL:G L 1) (hcard:4*((univ.filter fun x=>L x^2≠1).card:O)<2^fc ι) (x:ι->Z):L x^2=1:=by
 by_contra d;have hdeg:G (fun y=>L y*L y+-1) 2:= ((hL.mul hL).mono (by norm_num)).add (dC _ _)
 have a:L x*L x+-1≠0:=fun h=>d (by linear_combination h);have c:=j8 hdeg a;have b:(univ.filter fun y=>L y*L y+-1≠0)=univ.filter fun y=>L y^2≠1:=by
  ext y;simp only[lE,lK,mf];constructor
  . exact fun h h'=>h (by linear_combination h')
  . exact fun h h'=>h (by linear_combination h')
 rw[b] at c;have e:((2^fc ι:ℕ):O) <=((2^2*(univ.filter fun y=>L y^2≠1).card:ℕ):O):=by
  exact_mod_cast c
 push_cast at e;linarith
lemma G.prod_card {α:Type*} [dE α] (s:Y α) {f:α->(ι->Z)->O} (h:∀ j∈s,G (f j) 1):G (fun x=>∏ j∈s,f j x) s.card:=by
 induction s using oB with
 | empty=>exact (dC 1 0).congr fun x=>by simp
 | insert a s b ih =>
  rw[lP b];have d:=(h a (md a s)).mul (ih fun j c=>h j (mh c))
  refine (d.congr fun x=>?_).mono (by omega);rw[nn b]
section MaxMask
variable {Q:(ι->Z)->O} {T:Y ι}
lemma ac (a:∀ S,N Q S≠0->S.card<=T.card):G Q T.card:=fun S b=>by
  by_contra h;exact absurd (a S h) (nv.mpr b)
lemma n8 (b:∀ S,N Q S≠0->S.card<=T.card) (z:ι->Z):∑ x∈a6 T z,U T x*Q x=2^T.card*N Q T:=by
 rw[O1 nt,mo T]
 . simp
 . intro S _ c
   by_cases h:S∩T=T
   . have a:T⊆S:=h ▸ nR
     have d:N Q S=0:=by
      by_contra hne;exact c (nb a (b S hne)).symm
     simp[d]
   . simp[h]
 . simp
lemma Y8 (a:∀ S,N Q S≠0->S.card<=T.card) {j:ι} (b:j∈T):G (fun z=>∑ x∈a6 T z,U (T.erase j) x*Q x) 1:=by
 refine G.congr ?_ (fun z=>(O1 (pw j T) Q z).symm);refine G.const_mul (G.sum fun S _=>?_) _;by_cases h:S∩T=T.erase j
 . by_cases c:N Q S=0
   . exact (l1 1).congr fun z=>by simp[c]
   . have hcard:(S \ T).card<=1:=by
      have d:=nw S T;have f:=a S c;have e:1<=T.card:=mj.mpr ⟨j,b⟩;rw[h,ny b] at d;omega
     exact (((i5 (S \ T)).mono hcard).const_mul (N Q S)).congr fun z=>by simp[h]
 . exact (l1 1).congr fun z=>by simp[h]
def x4 (Q:(ι->Z)->O) (T:Y ι) (j:ι) (z:ι->Z):O:=(2^T.card*N Q T)⁻¹*∑ x∈a6 T z,U (T.erase j) x*Q x
def i4 (Q:(ι->Z)->O) (T:Y ι) (x:ι->Z):O:=N Q T*∏ j∈T,(sG (x j)+x4 Q T j x)
lemma bJ {z x:ι->Z} (h:x∈a6 T z) (j:ι):x4 Q T j x=x4 Q T j z:=by
 rw[x4,x4,dr h]
lemma cu (a:∀ S,N Q S≠0->S.card<=T.card) {j:ι} (b:j∈T):G (x4 Q T j) 1:=(Y8 a b).const_mul _
lemma fi (a:∀ S,N Q S≠0->S.card<=T.card):G (i4 Q T) T.card:=by
 refine (G.prod_card T fun j b=>?_).const_mul (N Q T);have c:G (U {j}) 1:=by simpa using i5 ({j}:Y ι)
 exact (c.add (cu a b)).congr fun x=>by rw[i3]
lemma t5 {z v:ι->Z} (c:v∈a6 T z) (e:∀ x∈a6 T z,x≠v->Q x=0) (g:(ι->Z)->O->O) (d:∀ x,g x 0=0):∑ x∈a6 T z,g x (Q x)=g v (Q v):=by
 refine mo v (fun x b a=>?_) (fun h=>absurd c h);rw[e x b a,d]
lemma W1 (a:∀ S,N Q S≠0->S.card<=T.card) (g:N Q T≠0) {z v:ι->Z} (c:v∈a6 T z) (e:∀ x∈a6 T z,x≠v->Q x=0) {j:ι} (d:j∈T):x4 Q T j z=sG (v j):=by
 have b:=n8 a z;rw[t5 c e (fun x q=>U T x*q) (fun x=>me _)] at b;have f:=t5 c e (fun x q=>U (T.erase j) x*q) (fun x=>me _);rw[x4,f,<- b,w9 d v];have hne:sG (v j)*U (T.erase j) v*Q v≠0:=by
  rw[<- w9 d v,b];exact mC (mT _ mB) g
 rw[inv_mul_eq_iff_eq_mul₀ hne]
 linear_combination (-(U (T.erase j) v*Q v))*m6 (v j)
lemma cv (b:∀ S,N Q S≠0->S.card<=T.card) (m:N Q T≠0) {z v:ι->Z} (e:v∈a6 T z) (g:∀ x∈a6 T z,x≠v->Q x=0) {x:ι->Z} (d:x∈a6 T z):i4 Q T x=Q x:=by
 have hL:∀ j∈T,x4 Q T j x=sG (v j):=fun j f=>by rw[bJ d,W1 b m e g f]
 rw[i4,mq rfl fun j f=>by rw[hL j f]]
 by_cases c:x=v
 . subst c
   have k:=n8 b z;rw[t5 e g (fun x q=>U T x*q) (fun x=>me _)] at k;have l:∏ j∈T,(sG (x j)+sG (x j))=2^T.card*U T x:=by
    rw[U,<- nT,<- mJ];exact mq rfl fun j _=>by ring
   rw[l,<- mg,mS (N Q T),<- k]
   linear_combination (Q x)*q4 T x
 . obtain ⟨i,h⟩:∃ i,x i≠v i:=by
    by_contra hc;push Not at hc;exact c (funext hc)
   have a:i∈T:=by
    by_contra a;exact h ((w7.mp d i a).trans (w7.mp e i a).symm)
   rw[pu a (by rw[m7 h];ring),me,g x d c]
lemma H9 {z x y:ι->Z} (hL:∀ j∈T,x4 Q T j z^2=1) (h:x∈a6 T z) (g:y∈a6 T z) (e:i4 Q T x≠0) (d:i4 Q T y≠0):x=y:=by
 have b:∀ w∈a6 T z,i4 Q T w≠0->∀ j∈T,sG (w j)=x4 Q T j z:=by
  intro w l f j k;have a:=nz f;rw[nF] at a;have:=a j k;rw[bJ l] at this;exact sgn_eq_of_add_ne_zero (hL j k) this
 funext i;by_cases c:i∈T
 . exact l9 ((b x h e i c).trans (b y g d i c).symm)
 . exact (w7.mp h i c).trans (w7.mp g i c).symm
lemma A6 (e:t4 Q) {z:ι->Z} (h:∑ x∈a6 T z,Q x^2=1):∃ v∈a6 T z,∀ x∈a6 T z,x≠v->Q x=0:=by
 obtain ⟨v,d,c⟩:∃ v∈a6 T z,Q v≠0:=by
  by_contra hc;push Not at hc;rw[mw fun x b=>by rw[hc x b];ring] at h
  exact zero_ne_one h
 refine ⟨v,d,fun x b a=>?_⟩;have i:Q x^2+Q v^2<=1:=by
  rw[<- h,<- sum_pair (f:=fun y=>Q y^2) a];exact lU (insert_subset b (singleton_subset_iff.mpr d)) fun y _ _=>mZ _
 have g:=K7 (e v) c;exact (oZ mB).mp (mr (by linarith) (mZ _))
lemma aM (c:t4 Q) (T:Y ι) (z:ι->Z):∃ m:ℤ,∑ x∈a6 T z,Q x^2 - ∑ x∈a6 T z,U T x*Q x=2*m:=by
 have h:∀ x∈a6 T z,∃ m:ℤ,Q x^2-U T x*Q x=2*m:=by
  intro x _;obtain ⟨q,a⟩:=c x;rw[a];exact au q (P8 T x)
 choose! m b using h;refine ⟨∑ x∈a6 T z,m x,?_⟩;rw[<- mW,lH rfl b];push_cast;rw[lV]
lemma W2 (L:t4 Q) (K:N Q T≠0) (a:∀ S,N Q S≠0->S.card<=T.card) (u:4*((univ.filter fun z=>∑ x∈a6 T z,Q x^2≠1).card:O) <
   2^fc ι):2*2^fc ι<=∑ z,∑ x∈a6 T z,Q x^2 +
    2*((univ.filter fun z=>∑ x∈a6 T z,Q x^2≠1).card:O) \/
   ∀ z,∑ x∈a6 T z,Q x^2=(2^T.card*N Q T)^2:=by
 have V:(2:O)^T.card*N Q T≠0:=mC (mT _ mB) K;have d:∀ j∈T,∀ z,∑ x∈a6 T z,Q x^2=1->x4 Q T j z^2=1:=by
  intro j g z f;obtain ⟨v,k,p⟩:=A6 L f;rw[W1 a K k p g,ck]
 have hL:∀ j∈T,∀ z,x4 Q T j z^2=1:=by
  intro j g;refine sq_eq_one_of_degLE_one (cu a g) (lt_of_le_of_lt ?_ u);have s:(univ.filter fun z=>x4 Q T j z^2≠1) ⊆
    univ.filter fun z=>∑ x∈a6 T z,Q x^2≠1:=by
   intro z f;simp only[lE,lK,mf] at f ⊢;exact fun h=>f (d j g z h)
  have P:((univ.filter fun z=>x4 Q T j z^2≠1).card:O) <=((univ.filter fun z=>∑ x∈a6 T z,Q x^2≠1).card:O):=by
   exact_mod_cast lM s
  linarith
 have W:G (fun x=>Q x+(-1)*i4 Q T x) T.card:= (ac a).add ((fi a).const_mul (-1))
 by_cases n:∃ x₀,Q x₀+(-1)*i4 Q T x₀≠0
 . left
   obtain ⟨x₀,hx₀⟩:=n;have l:=j8 W hx₀;have t:∀ z,1+∑ x∈a6 T z,(if Q x+(-1)*i4 Q T x≠0 then (1:O) else 0) <=∑ x∈a6 T z,Q x^2 +
      2*(if ∑ x∈a6 T z,Q x^2≠1 then (1:O) else 0):=by
    intro z;by_cases f:∑ x∈a6 T z,Q x^2=1
    . obtain ⟨v,k,p⟩:=A6 L f
      have i:∀ x∈a6 T z,(if Q x+(-1)*i4 Q T x≠0 then (1:O) else 0)=0:=by
       intro x b;rw[cv a K k p b];simp
      rw[mw i,f];simp
    . rw[lR f]
      have P:∀ x∈a6 T z,(if Q x+(-1)*i4 Q T x≠0 then (1:O) else 0) - (if i4 Q T x≠0 then 1 else 0)<=Q x^2:=by
       intro x _;by_cases B:i4 Q T x=0
       . have e:Q x+(-1)*i4 Q T x=Q x:=by rw[B];ring
         rw[e];by_cases J:Q x=0
         . simp[B,J]
         . rw[lR J,lS (oI.mpr B),pc]
           exact K7 (L x) J
       . have h':(if Q x+(-1)*i4 Q T x≠0 then (1:O) else 0)<=1:=by
          split_ifs <;> norm_num
         rw[lR B];linarith [mZ (Q x)]
      have h2:∑ x∈a6 T z,(if i4 Q T x≠0 then (1:O) else 0)<=1:=by
       rw[oN];have:((a6 T z).filter fun x=>i4 Q T x≠0).card<=1:=by
        rw[card_le_one];intro x b y C;simp only[lE] at b C;exact H9 (fun j g=>hL j g z) b.1 C.1 b.2 C.2
       exact_mod_cast this
      have h3:=lY P;rw[mW] at h3;linarith
   have r:=lY fun z (_:z∈(univ:Y (ι->Z)))=>t z;rw[lO,lO] at r;have e1:∑ _z:ι->Z,(1:O)=2^fc ι:=by
    rw[mb,mv,m8,lX,mm];push_cast;ring
   have e2:∑ z,∑ x∈a6 T z,(if Q x+(-1)*i4 Q T x≠0 then (1:O) else 0) =2^T.card*((univ.filter fun x=>Q x+(-1)*i4 Q T x≠0).card:O):=by
    rw[ab,oN]
   have e3:∑ z:ι->Z,2*(if ∑ x∈a6 T z,Q x^2≠1 then (1:O) else 0) =2*((univ.filter fun z=>∑ x∈a6 T z,Q x^2≠1).card:O):=by
    rw[<- lV,oN]
   have c:((2^fc ι:ℕ):O) <=((2^T.card*(univ.filter fun x=>Q x+(-1)*i4 Q T x≠0).card:ℕ):O):=by
    exact_mod_cast l
   push_cast at c;linarith
 . right
   push Not at n;intro z;by_cases m:∃ v∈a6 T z,Q v≠0
   . obtain ⟨v,k,H⟩:=m
     have A:∀ x,i4 Q T x=Q x:=fun x=>by linarith [n x]
     have p:∀ x∈a6 T z,x≠v->Q x=0:=by
      intro x b D;by_contra F;exact D (H9 (fun j g=>hL j g z) b k (by rw[A];exact F) (by rw[A];exact H))
     have w:=n8 a z;rw[t5 k p (fun x q=>U T x*q) (fun x=>me _)] at w;rw[t5 k p (fun x q=>q^2) (fun x=>by ring),<- w]
     linear_combination (-(Q v^2))*q4 T v
   . push Not at m
     exfalso;apply V;rw[<- n8 a z];exact mw fun x b=>by rw[m x b,me]
lemma br {v8:ℤ} (b:Even v8) (d:(0:O)<=v8) (hne:(v8:O)≠0):(2:O)<=v8:=by
 have c:0<=v8:=by exact_mod_cast d
 have a:v8≠0:=by exact_mod_cast hne
 obtain ⟨k,rfl⟩:=b;have:(2:ℤ)<=k+k:=by omega
 exact_mod_cast this
lemma Y9 {v8:ℤ} (a:Odd v8) (c:(0:O)<=v8):1+2*(if (v8:O)≠1 then (1:O) else 0)<=v8:=by
 have b:0<=v8:=by exact_mod_cast c
 by_cases h:(v8:O)=1
 . simp[h]
 . have e:v8≠1:=fun h''=>h (by rw[h''];simp)
   obtain ⟨k,rfl⟩:=a;have:(3:ℤ)<=2*k+1:=by omega
   have d:(3:O)<=((2*k+1:ℤ):O):=by exact_mod_cast this
   rw[lR h];linarith
lemma eI (r:t4 Q) (w:N Q T≠0) (a:∀ S,N Q S≠0->S.card<=T.card):2^T.card*∑ x,Q x^2=2^fc ι \/
   3*2^fc ι<=2*(2^T.card*∑ x,Q x^2):=by
 rw[<- ab];obtain ⟨A,p⟩:=cp r (ac a) T;have u:(A:O)≠0:=by
  rw[<- p];exact mC (mT _ mB) w
 have e:∀ z,∃ m:ℤ,∑ x∈a6 T z,Q x^2=((A+2*m:ℤ):O):=by
  intro z;obtain ⟨m,f⟩:=aM r T z;rw[n8 a z,p] at f;exact ⟨m,by push_cast;linarith⟩
 have l:∀ z,0<=∑ x∈a6 T z,Q x^2:=fun z =>
  nA fun x _=>mZ _
 have hne:∀ z,∑ x∈a6 T z,Q x^2≠0:=by
  intro z h;apply u;rw[<- p,<- n8 a z];refine mw fun x B=>?_;have:Q x^2=0:=(sum_eq_zero_iff_of_nonneg fun y _=>mZ (Q y)).mp h x B;rw[(oZ mB).mp this,me]
 have s:∀ c:O,∑ _z:ι->Z,c=2^fc ι*c:=fun c=>by
  rw[mb,mv,m8,lX];push_cast;ring
 have d:=a9 (ι:=ι);rcases Int.even_or_odd A with t|n
 . right
   have D:∀ z,(2:O)<=∑ x∈a6 T z,Q x^2:=by
    intro z;obtain ⟨m,f⟩:=e z;rw[f];exact br (t.add (even_two_mul m)) (f ▸ l z) (f ▸ hne z)
   have q:=lY fun z (_:z∈(univ:Y (ι->Z)))=>D z;rw[s] at q;linarith
 . have j:∀ z,1+2*(if ∑ x∈a6 T z,Q x^2≠1 then (1:O) else 0) <=∑ x∈a6 T z,Q x^2:=by
    intro z;obtain ⟨m,f⟩:=e z;rw[f];exact Y9 (n.add_even (even_two_mul m)) (f ▸ l z)
   have q:=lY fun z (_:z∈(univ:Y (ι->Z)))=>j z;rw[lO,s,<- lV,oN] at q;by_cases g:4*((univ.filter fun z=>∑ x∈a6 T z,Q x^2≠1).card:O) <
     2^fc ι
   . rcases W2 r w a g with h|h
     . right
       linarith
     . have b:∑ z,∑ x∈a6 T z,Q x^2=2^fc ι*(A:O)^2:=by
        rw[lH rfl fun z _=>h z,p,s]
       obtain ⟨k,F⟩:=n;rcases (by omega:A=1\/A=-1\/3<=A\/A<=-3) with i|i | i|i
       . left
         rw[b,i];push_cast;ring
       . left
         rw[b,i];push_cast;ring
       . right
         have C:(3:O)<=A:=by exact_mod_cast i
         have v:(9:O)<=(A:O)^2:=by nlinarith
         have:=lG v d.le;rw[b];linarith
       . right
         have C:(A:O)<=-3:=by exact_mod_cast i
         have v:(9:O)<=(A:O)^2:=by nlinarith
         have:=lG v d.le;rw[b];linarith
   . right
     push Not at g;linarith
end MaxMask
lemma jT {Q:(ι->Z)->O} {r:ℕ} (m:t4 Q) (l:G Q r) {x₀:ι->Z} (hx₀:Q x₀≠0):2^r*∑ x,Q x^2=2^fc ι \/
   3*2^fc ι<=2*(2^r*∑ x,Q x^2):=by
 obtain ⟨S₀,hS₀⟩:=q5 hx₀;have hne:(univ.filter fun S:Y ι=>N Q S≠0).Nonempty:=⟨S₀,by simp[hS₀]⟩;obtain ⟨T,i,a⟩:=exists_max_image _ Finset.card hne;simp only[lE,lK,mf] at i a;have g:T.card<=r:=by
  by_contra h;exact i (l T (nv.mp h))
 have b:=eI m i a;rcases ve T.card r with e|f
 . right
   have j:=a9 (ι:=ι);have k:2^fc ι<=2^T.card*∑ x,Q x^2:=by rcases b with h|h <;> linarith
   have d:(2:O)*2^T.card<=2^r:=by
    rw[<- pow_succ'];exact pow_le_pow_right₀ (by norm_num) e
   have c:0<=∑ x,Q x^2:=nA fun x _=>mZ _;have:=lT d c;linarith
 . rw[<- mr g f]
   exact b
end
section
end
section
abbrev u0 (ι:Type*):=(ι ⊕ ι) ⊕ Fin 2
def E0 (g:(ι->Z)->Z) (w:u0 ι->Z):Z:=if w (inr 0)=w (inr 1) then w (inr 0)*g (fun i=>w (inl (inl i)))
 else w (inr 0)*g (fun i=>w (inl (inr i)))
lemma gX (g:(ι->Z)->Z) (w:u0 ι->Z):X (E0 g) w =(U {inr 0} w+U {inr 1} w)/2*X g (fun i=>w (inl (inl i))) + (U {inr 0} w-U {inr 1} w)/2 *
    X g (fun i=>w (inl (inr i))):=by
 simp only[X,E0,i3];split_ifs with h
 . rw[h,n3]
   ring
 . rw[n3,m7 h]
   ring
lemma eK {g:(ι->Z)->Z} {d:ℕ} (f:G (X g) d):G (X (E0 g)) (d+1):=by
 have e:∀ a:u0 ι,G (U {a}) 1:=fun a=>by simpa using i5 ({a}:Y (u0 ι))
 have c:G (fun w:u0 ι->Z=>(U {inr 0} w+U {inr 1} w)/2) 1:= (((e (inr 0)).add (e (inr 1))).const_mul (1/2)).congr fun w=>by ring
 have b:G (fun w:u0 ι->Z=>(U {inr 0} w-U {inr 1} w)/2) 1:= (((e (inr 0)).add ((e (inr 1)).const_mul (-1))).const_mul (1/2)).congr
   fun w=>by ring
 have k:G (fun w:u0 ι->Z=>X g (fun i=>w (inl (inl i)))) d:= (f.comp_embedding (QX.trans QX)).congr fun w=>rfl
 have j:G (fun w:u0 ι->Z=>X g (fun i=>w (inl (inr i)))) d:= (f.comp_embedding (QY.trans QX)).congr fun w=>rfl
 have h:=(c.mul k).add (b.mul j);exact (h.congr fun w=>(gX g w).symm).mono (by omega)
def j4 (x y:ι->Z) (s t:Z):u0 ι->Z
 | inl (inl i)=>x i
 | inl (inr i)=>y i
 | inr j=>if j=0 then s else t
@[simp] lemma L5 (x y:ι->Z) (s t:Z) (i:ι):j4 x y s t (inl (inl i))=x i:=rfl
@[simp] lemma L6 (x y:ι->Z) (s t:Z) (i:ι):j4 x y s t (inl (inr i))=y i:=rfl
@[simp] lemma gY (x y:ι->Z) (s t:Z):j4 x y s t (inr 0)=s:=rfl
@[simp] lemma gZ (x y:ι->Z) (s t:Z):j4 x y s t (inr 1)=t:=rfl
lemma l4 (g:(ι->Z)->Z) (x y:ι->Z) (s t:Z):E0 g (j4 x y s t)=if s=t then s*g x else s*g y:=rfl
lemma bW (x y:ι->Z) (s t:Z) (i:ι) (v:Z):lI (j4 x y s t) (inl (inl i)) v =j4 (lI x i v) y s t:=by
 funext p;rcases p with (j | j)|j
 . by_cases h:j=i
   . subst h
     rw[mi,L5,mi]
   . rw[lF (fun e=>h (by simpa using e)),L5,L5,lF h]
 . rw[lF (fun e=>by simp at e)]
   rfl
 . rw[lF (fun e=>by simp at e)]
   rfl
lemma bX (x y:ι->Z) (s t:Z) (i:ι) (v:Z):lI (j4 x y s t) (inl (inr i)) v =j4 x (lI y i v) s t:=by
 funext p;rcases p with (j | j)|j
 . rw[lF (fun e=>by simp at e)]
   rfl
 . by_cases h:j=i
   . subst h
     rw[mi,L6,mi]
   . rw[lF (fun e=>h (by simpa using e)),L6,L6,lF h]
 . rw[lF (fun e=>by simp at e)]
   rfl
lemma cw (x y:ι->Z) (s t:Z) (v:Z):lI (j4 x y s t) (inr 0) v=j4 x y v t:=by
 funext p;rw[ps];split_ifs with h
 . rw[h]
   rfl
 . rcases p with (j | j)|j
   . rfl
   . rfl
   . have a:j≠0:=fun a=>h (by rw[a])
     show (if j=0 then s else t)=(if j=0 then v else t);rw[lS a,lS a]
lemma cx (x y:ι->Z) (s t:Z) (v:Z):lI (j4 x y s t) (inr 1) v=j4 x y s v:=by
 funext p;rw[ps];split_ifs with h
 . rw[h]
   rfl
 . rcases p with (j | j)|j
   . rfl
   . rfl
   . have b:j≠1:=fun b=>h (by rw[b])
     show (if j=0 then s else t)=(if j=0 then s else v);by_cases a:j=0
     . rw[lR a,lR a]
     . exfalso
       fin_cases j <;> simp_all
lemma bK {g:(ι->Z)->Z} {i:ι} (b:iR g i):iR (E0 g) (inl (inl i)):=by
 obtain ⟨x,a⟩:=b;refine ⟨j4 x x 1 1,?_⟩;rw[L5,bW,l4,l4,lR rfl,lR rfl,ml,ml]
 exact a
lemma fU {g:(ι->Z)->Z} {i:ι} (b:iR g i):iR (E0 g) (inl (inr i)):=by
 obtain ⟨y,a⟩:=b;refine ⟨j4 y y 1 (-1),?_⟩;rw[L6,bX,l4,l4,lS (d5 1),lS (d5 1),ml,ml]
 exact a
lemma gu (g:(ι->Z)->Z):iR (E0 g) (inr 0):=by
 let x:ι->Z:=fun _=>1;refine ⟨j4 x x 1 1,?_⟩;rw[gY,cw,l4,l4,lS (c9 1),lR rfl]
 simp only[nc,ml];exact c9 (g x)
lemma gv {g:(ι->Z)->Z} {x y:ι->Z} (a:g x≠g y):iR (E0 g) (inr 1):=by
 refine ⟨j4 x y 1 1,?_⟩;rw[gZ,cx,l4,l4,lS (d5 1),lR rfl,ml,ml]
 exact fun h=>a h.symm
lemma W3 (g:(ι->Z)->Z) {x y:ι->Z} (k:g x≠g y):2*(M g).card+2<=(M (E0 g)).card:=by
 let q:ι ↪ u0 ι:=QX.trans QX;let n:ι ↪ u0 ι:=QY.trans QX;let A:=(M g).map q;let B:=(M g).map n;let C:Y (u0 ι):={inr 0,inr 1};have a:A∪B∪C⊆M (E0 g):=by
  intro p e;simp only[A,B,C,na,mF,mc,lN] at e
  rw[mR];rcases e with (⟨i,l,rfl⟩ | ⟨i,l,rfl⟩) | rfl|rfl
  . exact bK (mR.mp l)
  . exact fU (mR.mp l)
  . exact gu g
  . exact gv k
 have m:Disjoint A B:=by
  rw[lL];intro p d c;simp only[A,B,mF] at d c;obtain ⟨i,_,rfl⟩:=d;obtain ⟨j,_,h⟩:=c;simp[q,n] at h
 have f:Disjoint (A∪B) C:=by
  rw[lL];intro p e b;simp only[A,B,C,na,mF,mc,lN] at e b
  rcases e with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ <;> rcases b with h|h <;> simp[q,n] at h
 have r:C.card=2:=by simp[C]
 calc 2*(M g).card+2=A.card+B.card+C.card:= by
       simp only[A,B,mu,r];ring
  _ = (A∪B∪C).card:=by rw[mA f,mA m]
  _ <= (M (E0 g)).card:=lM a
lemma iB {d:ℕ} (h:1<=d):2*R d+2<=R (d+1):=by
 obtain ⟨n,g,f,hcard⟩:=eX d;have a:0<(M g).card:=by
  rw[hcard];exact gn h
 obtain ⟨i,e⟩:=mj.mp a;obtain ⟨x,c⟩:=mR.mp e;have b:=W3 g c;have j:=cR (E0 g) (eK f);rw[hcard] at b;exact b.trans j
end
section
def a3 (φ:(ι->Z)->O):Y (ι->Z):=univ.filter fun x=>φ x≠0
lemma b4 {φ:(ι->Z)->O} {x:ι->Z}:x∈a3 φ↔φ x≠0:=by simp[a3]
open Classical in
def c3 (φ:(ι->Z)->O):Y ι:=univ.filter fun j=>∃ x,φ (a4 j x)≠φ x
lemma k1 {φ:(ι->Z)->O} {j:ι}:j∈c3 φ↔∃ x,φ (a4 j x)≠φ x:=by simp[c3]
lemma o6 {φ:(ι->Z)->O} {j:ι}:j∈c3 φ↔d7 φ j:=by
 rw[k1,d7,<- s9];constructor
 . rintro ⟨x,b⟩
   refine ⟨x,fun a=>b ?_⟩;have e:φ (lI x j 1)=φ (lI x j (-1)):=by
    rw[E] at a;linarith
   rcases lQ (x j) with h|h
   . rw[show lI x j 1=x by rw[<- h,mz],show lI x j (-1)=a4 j x by rw[a4,h]] at e
     exact e.symm
   . rw[show lI x j 1=a4 j x by rw[a4,h,mH],show lI x j (-1)=x by rw[<- h,mz]] at e
     exact e
 . rintro ⟨x,b⟩
   refine ⟨lI x j 1,fun a=>b ?_⟩;rw[a4,mi,pg] at a;rw[E,a,sub_self,zero_div]
lemma eh (f:(ι->Z)->Z):c3 (X f)=M f:=by
 ext j;rw[o6,b0]
def e8 (f:(ι->Z)->Z) (i:ι):O:=((a3 (E i (X f))).card:O)/2^fc ι
lemma Q3 (f:(ι->Z)->Z) (i:ι):e8 f i=(∑ x,E i (X f) x^2)/2^fc ι:=by
 rw[E6];rfl
lemma r7 (f:(ι->Z)->Z) (i:ι):e8 f i=∑ S∈univ.filter (fun S:Y ι=>i∈S),N (X f) S^2:=by
 rw[Q3,U8,mul_div_cancel_left₀ _ e6,my]
lemma C3 (f:(ι->Z)->Z) (i:ι):0<e8 f i↔i∈M f:=by
 rw[e8,div_pos_iff_of_pos_right a9,vH,mj,mR,a5]
 exact ⟨fun ⟨x,a⟩=>⟨x,b4.mp a⟩,fun ⟨x,a⟩=>⟨x,b4.mpr a⟩⟩
def j5 (φ:(ι->Z)->O) (J:Y ι):Prop:=∀ x y:ι->Z,(∀ j∈J,x j=y j)->φ x=φ y
lemma K8 {φ:(ι->Z)->O} {J:Y ι} (h:j5 φ J):c3 φ⊆J:=by
 intro j d;obtain ⟨x,c⟩:=k1.mp d;by_contra a;refine c (h _ _ fun i e=>?_);have b:i≠j:=fun h=>a (h ▸ e);simp[a4,lF b]
lemma D5 (φ:(ι->Z)->O):j5 φ (c3 φ):=by
 intro x y a;rw[fE φ x,fE φ y];refine lH rfl fun S _=>?_;by_cases b:N φ S=0
 . rw[b,mn,mn]
 . congr 1
   unfold U;refine mq rfl fun j c=>?_;rw[a j (o6.mpr ⟨S,c,b⟩)]
def b3 (S:Y (ι->Z)) (a b:ι):Prop:=∀ x∈S,∀ y∈S,x a*x b=y a*y b
open Classical in
def c2 (S:Y (ι->Z)):Y (ι->Z):=univ.filter fun z=>∀ a b,b3 S a b->∀ x∈S,z a*z b=x a*x b
open Classical in
def n2 (S:Y (ι->Z)):Y (Y ι):=univ.image fun a=>univ.filter fun b=>b3 S a b
def a2 (S:Y (ι->Z)):ℕ:=fc ι - (n2 S).card
open Classical in
def d2 (S:Y (ι->Z)):Y ι:=univ.filter fun a=>∃ b,b≠a/\b3 S a b
def k5 (A:Y (ι->Z)):Prop:=A.Nonempty/\c2 A=A
def f0 (B:Y ι) (x:ι->Z):ι->Z:=fun j=>if j∈B then -x j else x j
lemma f7 (p q r s:Z):p*q=r*s↔p*r=q*s:=by
 have a:∀ p q r s:Z,p*q=r*s->p*r=q*s:=by
  intro p q r s h
  calc p*r=p*q*(q*r):= by
        rw[mg,<- mg q,lZ,ml]
   _ = r*s*(q*r):=by rw[h]
   _ = q*s*(r*r):=by ac_rfl
   _ = q*s:=by rw[lZ,mm]
 exact ⟨a p q r s,a p r q s⟩
lemma B3 (S:Y (ι->Z)) (a:ι):b3 S a a:=fun x _ y _=>by rw[lZ,lZ]
lemma b3.symm {S:Y (ι->Z)} {a b:ι} (h:b3 S a b):b3 S b a:=fun x d y c=>by rw[mS (x b),mS (y b)];exact h x d y c
lemma b3.trans {S:Y (ι->Z)} {a b c:ι} (h:b3 S a b) (f:b3 S b c):b3 S a c:=fun x e y d => (f7 _ _ _ _).mpr <| ((f7 _ _ _ _).mp (h x e y d)).trans ((f7 _ _ _ _).mp (f x e y d))
lemma b3.mono {S T:Y (ι->Z)} {a b:ι} (h:b3 T a b) (c:S⊆T):b3 S a b:=fun x e y d=>h x (c e) y (c d)
lemma f3 {S:Y (ι->Z)} {z:ι->Z}:z∈c2 S↔∀ a b,b3 S a b->∀ x∈S,z a*z b=x a*x b:=by
 unfold c2;simp only[lE,lK,mf]
lemma A1 {S:Y (ι->Z)} {x₀:ι->Z} (hx₀:x₀∈S) {z:ι->Z}:z∈c2 S↔∀ a b,b3 S a b->z a*x₀ a=z b*x₀ b:=by
 rw[f3];constructor
 . exact fun h a b hab=>(f7 _ _ _ _).mp (h a b hab x₀ hx₀)
 . intro h a b hab x c
   rw[<- hab x₀ hx₀ x c];exact (f7 _ _ _ _).mpr (h a b hab)
lemma d0 (S:Y (ι->Z)):S⊆c2 S:=fun z a =>
 f3.mpr fun _ _ hab x b=>hab z a x b
lemma u3 {S:Y (ι->Z)} (e:S.Nonempty) {a b:ι}:b3 (c2 S) a b↔b3 S a b:=by
 refine ⟨fun h=>h.mono (d0 S),fun h z c w d=>?_⟩;obtain ⟨x₀,hx₀⟩:=e;rw[f3.mp c a b h x₀ hx₀,f3.mp d a b h x₀ hx₀]
lemma ko {S:Y (ι->Z)} (e:S.Nonempty):c2 (c2 S)=c2 S:=by
 refine Subset.antisymm (fun z c=>f3.mpr fun a b hab x d=>?_) (d0 _);exact f3.mp c a b ((u3 e).mpr hab) x (d0 S d)
lemma Q4 {S:Y (ι->Z)} (a:S.Nonempty):k5 (c2 S):=⟨a.mono (d0 S),ko a⟩
lemma kp {S T:Y (ι->Z)} (f:S.Nonempty) (c:S⊆T):c2 S⊆c2 T:=by
 intro z d;refine f3.mpr fun a b hab x e=>?_;obtain ⟨x₀,hx₀⟩:=f;rw[f3.mp d a b (hab.mono c) x₀ hx₀];exact hab x₀ (c hx₀) x e
open Classical in
lemma q9 {S:Y (ι->Z)} {B:Y ι}:B∈n2 S↔∃ a,B=univ.filter fun b=>b3 S a b:=by
 unfold n2;simp only[WW,lK,mf];exact ⟨fun ⟨a,h⟩=>⟨a,h.symm⟩,fun ⟨a,h⟩=>⟨a,h.symm⟩⟩
lemma av {S:Y (ι->Z)} {B:Y ι} (e:B∈n2 S) {a b:ι} (d:a∈B):b∈B↔b3 S a b:=by
 obtain ⟨c,rfl⟩:=q9.mp e;simp only[lE,lK,mf] at d ⊢;exact ⟨fun h=>d.symm.trans h,fun h=>d.trans h⟩
lemma L9 {S:Y (ι->Z)} {B:Y ι} (b:B∈n2 S):B.Nonempty:=by
 classical
 obtain ⟨a,rfl⟩:=q9.mp b;exact ⟨a,lE.mpr ⟨lK a,B3 S a⟩⟩
open Classical in
lemma A7 {S:Y (ι->Z)} {B:Y ι} (d:B∈n2 S) {a:ι} (c:a∈B):(univ.filter fun b=>b3 S a b)=B:=by
 ext b;rw[lE,av d c];exact and_iff_right (lK b)
lemma fz {S:Y (ι->Z)} (c:S.Nonempty):n2 (c2 S)=n2 S:=by
 unfold n2;refine image_congr fun a _=>?_;ext b;simp only[lE,lK,mf,u3 c]
lemma z2 {S:Y (ι->Z)} (a:S.Nonempty):a2 (c2 S)=a2 S:=by rw[a2,a2,fz a]
lemma J9 {S:Y (ι->Z)} (b:S.Nonempty):d2 (c2 S)=d2 S:=by
 ext a;simp only[d2,lE,lK,mf,u3 b]
lemma aN (S:Y (ι->Z)):a2 S+(n2 S).card=fc ι:=by
 have h:(n2 S).card<=fc ι:=by
  unfold n2;exact oL.trans_eq mv
 unfold a2;omega
lemma fV (S:Y (ι->Z)):∑ B∈n2 S,B.card=fc ι:=by
 classical
 rw[<- mv,card_eq_sum_card_image (fun a=>univ.filter fun b=>b3 S a b)]
 refine lH rfl fun B d=>?_;congr 1;ext a;simp only[lE,lK,mf];refine ⟨fun c=>A7 d c,fun h=>?_⟩;rw[<- h];exact lE.mpr ⟨lK a,B3 S a⟩
lemma W4 (S:Y (ι->Z)):a2 S=∑ B∈n2 S,(B.card-1):=by
 rw[sum_tsub_distrib _ fun B a=>mj.mpr (L9 a),fV,<- nG]
 rfl
lemma c7 {S:Y (ι->Z)} {a:ι}:a∈d2 S↔∃ b,b≠a/\b3 S a b:=by
 unfold d2;simp only[lE,lK,mf]
lemma kq {S:Y (ι->Z)} (l:S.Nonempty):(c2 S).card=2^(n2 S).card:=by
 classical
 obtain ⟨x₀,hx₀⟩:=l;have f:∀ a,(univ.filter fun b=>b3 S a b)∈n2 S:=fun a =>
  q9.mpr ⟨a,rfl⟩
 have hc:∀ B:{B // B∈n2 S},∃ c,c∈B.1:=fun B=>L9 B.2
 choose c hc using hc;have j:∀ a,b3 S a (c ⟨_,f a⟩):=fun a=>(lE.mp (hc ⟨_,f a⟩)).2;have k:∀ B:{B // B∈n2 S},(⟨_,f (c B)⟩:{B // B∈n2 S})=B:=fun B =>
  Subtype.ext (A7 B.2 (hc B))
 have i:∀ a b,b3 S a b ->(⟨_,f a⟩:{B // B∈n2 S})=⟨_,f b⟩:=fun a b hab=>by
  refine Subtype.ext (ext fun d=>?_);simp only[lE,lK,mf];exact ⟨hab.symm.trans,hab.trans⟩
 let e:{z // z∈c2 S} ≃ ({B // B∈n2 S}->Z):= {
   toFun:=fun z B=>z.1 (c B)*x₀ (c B)
   invFun:=fun g=>⟨fun a=>g ⟨_,f a⟩*x₀ a,(A1 hx₀).mpr fun a b hab=>by simp only[i a b hab,mg,lZ,mm]⟩
   left_inv:=fun z=>Subtype.ext <| funext fun a=>by
    have h:=(A1 hx₀).mp z.2 _ _ (j a);dsimp only;rw[<- h,mg,lZ,mm]
   right_inv:=fun g=>funext fun B=>by simp only[k B,mg,lZ,mm] }
 rw[<- nr,card_congr e,oM,no,nr]
lemma g6 {S:Y (ι->Z)} (a:S.Nonempty):(c2 S).card*2^a2 S=2^fc ι:=by
 rw[kq a,<- mE,add_comm,aN]
lemma A8 {S:Y (ι->Z)} {B:Y ι} (g:B∈n2 S) {x:ι->Z} (e:x∈c2 S):f0 B x∈c2 S:=by
 rw[f3] at e ⊢;intro a b hab y f;have c:a∈B↔b∈B:=⟨fun d=>(av g d).mpr hab,fun h=>(av g h).mpr hab.symm⟩
 unfold f0;by_cases d:a∈B
 . rw[lR d,lR (c.mp d),neg_mul_neg]
   exact e a b hab y f
 . rw[lS d,lS (mt c.mpr d)]
   exact e a b hab y f
lemma u1 {S:Y (ι->Z)} (f:S.Nonempty) {j:ι} (c:j∉d2 S) {x:ι->Z}:a4 j x∈c2 S↔x∈c2 S:=by
 obtain ⟨x₀,hx₀⟩:=f;rw[A1 hx₀,A1 hx₀];refine forall₂_congr fun a b=>oz fun hab=>?_;rcases eq_or_ne a b with rfl | hne
 . exact oK rfl rfl
 have e:a≠j:=by
  rintro rfl;exact c (c7.mpr ⟨b,hne.symm,hab⟩)
 have d:b≠j:=by
  rintro rfl;exact c (c7.mpr ⟨a,hne,hab.symm⟩)
 rw[a4,lF e,lF d]
def B4 (d:ℕ) (f:(ι->Z)->Z):Prop:=G (X f) d/\(M f).card=R d
structure l0 (k:ℕ):Prop where
 one_le:1<=k
 formula:∀ j,1<=j->j<=k->R j+2=3*2^(j-1)
 bad:3*2^k<=R (k+1)+1
end
section
namespace NumericCore
lemma O2:(2:O)/3<log 2:=by have:=log_two_gt_d9;linarith
lemma T9 {t:O} (a:0<=t):1+2*t/3<=(2:O)^t:=by
 rw[rpow_def_of_pos ol];nlinarith [add_one_le_exp (log 2*t),O2,lT O2.le a]
lemma fj (A x:O):(2:O)^A*(1+(x-A)*log 2)<=(2:O)^x:=by
 rw[show (2:O)^x=2^A*2^(x-A) by rw[<- pp ol];congr 1;ring];gcongr;rw[rpow_def_of_pos ol];linarith [add_one_le_exp (log 2*(x-A))]
lemma cy {ι:Type*} (J:Y ι) (x:ι->O) {A:O} (a:J.card*A<=∑ y∈J,x y):J.card*(2:O)^A<=∑ y∈J,(2:O)^x y:=by
 have h:=lY fun y (_:y∈J)=>fj A (x y);rw[<- lV,lO,<- nx,mW] at h;simp only[mb,lX,mm] at h;nlinarith [mM (rpow_pos_of_pos ol A).le (mM (sub_nonneg.mpr a) (log_pos one_lt_two).le)]
lemma u2 {t₀ t:O} (h:t₀<=t):(2:O)^t₀*(1+2*(t-t₀)/3)<=2^t:=by
 rw[show (2:O)^t=2^t₀*2^(t-t₀) by rw[<- pp ol];congr 1;ring];gcongr;exact T9 (by linarith)
lemma jz (x:O):x<(2:O)^x:=by
 rcases le_or_gt x 0 with b|b
 . linarith [rpow_pos_of_pos ol x]
 . rw[show (2:O)^x=2^(x/2)*2^(x/2) by rw[<- pp ol];congr 1;ring]
   have a:=T9 (t:=x/2) (by linarith);nlinarith [mZ (x/3-1/2),mul_le_mul a a (by positivity) (by positivity)]
lemma U1 {r:O} (a:2<=r):2*r<=(2:O)^r:=by have h:=u2 a;rw[rpow_two] at h;nlinarith
lemma K0 {c x:O} {n:ℕ} (a:n≠0) (hc:0<=c) (h:c^n<=2^(x*n)):c<=2^x:=by
 rw[rpow_mul_natCast (by norm_num)] at h;exact (pow_le_pow_iff_left₀ hc (by positivity) a).mp h
lemma ad {x y r:O} (c:0<=x) (a:x<=y) (b:0<=r):x*(2:O)^(r*x)<=y*(2:O)^(r*y):=mul_le_mul a (ns (by norm_num) (lG a b)) (by positivity) (by linarith)
lemma x2 {x:O} {v7 n:ℕ} (h:x<2^v7) (b:(2:O)^n<=x):n<v7:=by by_contra! a;linarith [pow_le_pow_right₀ (by norm_num:(1:O)<=2) a]
lemma M0 {k v7 j:ℕ} {x:O} (a:((k:O)+3)^2<2^v7) (g:(2:O)^x<2^j*(k+1)) (f:(v7:O)+2*j<2*x):False:=by
 have h:((2:O)^x)^2=2^(2*x):=by rw[<- nY,<- rpow_mul (by norm_num)];ring_nf
 have d:(2:O)^(((v7+2*j:ℕ):O))<2^(2*x):=nS (by norm_num) (by push_cast;linarith);rw[nY,mE,pow_mul'] at d;have e:((2:O)^x)^2<(2^j*(k+1))^2:=by gcongr
 have b:(0:O)<(2^j)^2:=by positivity
 have c:((k:O)+1)^2<=((k:O)+3)^2:=by nlinarith [vk (α:=O) k]
 nlinarith [nH a b,lT c b.le]
lemma ia {ι:Type*} (J:Y ι) (d:ι->O) (e:∀ y∈J,0<d y) (a:O):2*a*J.card-a^2*∑ y∈J,1/d y<=∑ y∈J,d y:=by
 rw[show 2*a*J.card-a^2*∑ y∈J,1/d y=∑ y∈J,(2*a-a^2*(1/d y)) by rw[mW,lV,mb,lX];ring];refine lY fun y c=>?_;have b:=e y c;rw[show 2*a-a^2*(1/d y)=d y-(d y-a)^2/d y by field_simp;ring];linarith [oT (mZ (d y-a)) b.le]
lemma U9 {α:Type*} (k c:ℕ) {r a:O} (m:0<r) (hσ:0<a) (J:Y α) (dd t:α->ℕ) (e:α->O) (d:∀ y∈J,r<=2^k*e y) (i:∀ y∈J,1<=dd y) (g:∀ y∈J,(2:O)^dd y*2^c<=2^(k+1)*t y) (hJ:∑ y∈J,e y/dd y<=a):J.card*(2:O)^(r*J.card/(2^k*a))*2^c<=2^(k+1)*∑ y∈J,(t y:O):=by
 have b:∀ y∈J,(0:O)<dd y:=fun y f=>vH.mpr (i y f);have l:r/2^k*∑ y∈J,1/(dd y:O)<=a:=by
  rw[lV];refine (lY fun y f=>?_).trans hJ;rw[mul_one_div];exact ng ((div_le_iff₀ (by positivity)).mpr (by linarith [d y f])) (b y f).le
 have p:=ia J (fun y=>(dd y:O)) b (r*J.card/(2^k*a));have n:(r*J.card/(2^k*a))^2*∑ y∈J,1/(dd y:O)<=J.card*(r*J.card/(2^k*a)):=by
  rw[show (r*J.card/(2^k*a))^2*∑ y∈J,1/(dd y:O)=(J.card*(r*J.card/(2^k*a))/a)*(r/2^k*∑ y∈J,1/(dd y:O)) by field_simp];exact (lG l (by positivity)).trans_eq (by field_simp)
 have j:=cy J (fun y=>(dd y:O)) (A:=r*J.card/(2^k*a)) (by linarith);simp only[nY] at j
 calc J.card*(2:O)^(r*J.card/(2^k*a))*2^c <= (∑ y∈J,(2:O)^dd y)*2^c:=by gcongr
  _ = ∑ y∈J,(2:O)^dd y*2^c:=nx ..
  _ <= ∑ y∈J,2^(k+1)*(t y:O):=lY g
  _ = 2^(k+1)*∑ y∈J,(t y:O):=(lV ..).symm
lemma jA (k:ℕ) (a:4<=k):20*k+9<=9*2^k:=by induction k,a using vd with | base=>norm_num | succ n _ ih=>rw[mx];omega
lemma jB (k:ℕ) (b:4<=k):10*k^2<=9*2^k+k+12:=by induction k,b using vd with | base=>norm_num | succ n a ih=>have:=jA n a;rw[mx 2 n];nlinarith
lemma i1 {m:O} {c n:ℕ} (a:m=2^c) (hc:n<=c):(2:O)^n<=m:=a ▸ pow_le_pow_right₀ (by norm_num) hc
lemma kG (k c v7:ℕ) (r h m:O) (b:c+2=k) (n:4<=k) (i:m=2^c) (v:h<=4*r) (e:((k:O)+3)^2<2^v7) (u:5/4*(2:O)^(5/2*r)<=5*h-7+8*c-11*r) (s:21-3*m+5*(m-1)*v7<=r*(8*m+4)):False:=by
 have l:(4:O)<=k:=by exact_mod_cast n
 have p:(6:O)<=v7:=by exact_mod_cast x2 e (by norm_num;nlinarith)
 have g:4<=m:=by have:=i1 i (show 2<=c by omega);norm_num at this;linarith
 have f:12/5<r:=by nlinarith [mM (by linarith:(0:O)<=m-1) (by linarith:(0:O)<=v7-6)]
 have q:=u2 (t₀:=5) (t:=5/2*r) (by linarith);norm_num at q;have d:(c:O)+2=k:=by exact_mod_cast b
 refine M0 (j:=3) e (by norm_num;nlinarith) ?_;by_contra! a;push_cast at a;nlinarith [mM (by linarith:(0:O)<=m-1) (by linarith:(0:O)<=v7+6-5*r),mul_pos (by linarith:(0:O)<r-12/5) (by linarith:(0:O)<17*m-29)]
lemma jU (k c v7:ℕ) (r h m:O) (i:c+3=k) (A:4<=k) (f:m=2^c) (J:h<=6*r) (b:((3:O)*2^k-1)*r<=(k+1)*2^k) (l:((k:O)+3)^2<2^v7) (H:11/8*(2:O)^(11/4*r)<=5*h-7+8*c-11*r) (F:9*m+21+5*(m-1)*v7<=r*(18*m+2)):False:=by
 have z:(4:O)<=k:=by exact_mod_cast A
 have C:(6:O)<=v7:=by exact_mod_cast x2 l (by norm_num;nlinarith)
 have y:2<=m:=by have:=i1 f (show 1<=c by omega);norm_num at this;linarith
 have w:9/5<r:=by nlinarith [mM (by linarith:(0:O)<=m-1) (by linarith:(0:O)<=v7-6)]
 have a:5<=k:=by
  by_contra! a;obtain rfl:k=4:=by omega
  norm_num at b;linarith
 have s:(5:O)<=k:=by exact_mod_cast a
 have B:(7:O)<=v7:=by exact_mod_cast x2 l (by norm_num;nlinarith)
 have x:4<=m:=by have:=i1 f (show 2<=c by omega);norm_num at this;linarith
 have v:24/11<r:=by nlinarith [mM (by linarith:(0:O)<=m-1) (by linarith:(0:O)<=v7-7)]
 have p:(45:O)<=2^((11:O)/2):=K0 (n:=2) mB (by norm_num) (by norm_num);have K:2^((11:O)/2)*(1+2*(11/4*r-11/2)/3)<=(2:O)^(11/4*r):=u2 (by linarith);have t:(c:O)+3=k:=by exact_mod_cast i
 have D:(2:O)^(11/4*r)+9<=8*(k+1):=by nlinarith [lT p (by linarith:(0:O)<=1+2*(11/4*r-11/2)/3)]
 have e:(2:O)^(6:O)<2^(11/4*r):=nS (by norm_num) (by linarith);norm_num at e;have g:9<=k:=by by_contra! g;linarith [show (k:O)<=8 by exact_mod_cast (by omega:k<=8)]
 have q:64<=m:=by have:=i1 f (show 6<=c by omega);norm_num at this;linarith
 have u:7/3<=r:=by nlinarith [mM (by linarith:(0:O)<=m-1) (by linarith:(0:O)<=v7-7)]
 refine M0 (j:=3) l (show (2:O)^(11/4*r)<2^3*(k+1) by norm_num;linarith) ?_;by_contra! d;push_cast at d;nlinarith [mM (by linarith:(0:O)<=m-1) (by linarith:(0:O)<=v7+6-11/2*r),mM (by linarith:(0:O)<=r-7/3) (by linarith:(0:O)<=19/2*m-59/2)]
lemma kr (k c v7:ℕ) (r h m:O) (e:c+4=k) (hc:1<=c) (i:m=2^c) (z:3/2<=r) (s:r<=16) (A:h<=8*r) (q:((k:O)+3)^2<2^v7) (y:23/16*(2:O)^(23/8*r)<=5*h-7+8*c-11*r) (x:33*m+21+5*(m-1)*v7<=r*(28*m+1)):False:=by
 have l:(5:O)<=k:=by exact_mod_cast (show 5<=k by omega)
 have v:(7:O)<=v7:=by exact_mod_cast x2 q (by norm_num;nlinarith)
 have u:2<=m:=by have:=i1 i hc;norm_num at this;linarith
 have t:48/23<r:=by nlinarith [mM (by linarith:(0:O)<=m-1) (by linarith:(0:O)<=v7-7)]
 have f:(48:O)<=2^((23:O)/4):=K0 (n:=4) (by norm_num) (by norm_num) (by norm_num);have B:2^((23:O)/4)*(1+2*(23/8*r-23/4)/3)<=(2:O)^(23/8*r):=u2 (by linarith);have p:(c:O)+4=k:=by exact_mod_cast e
 have w:(2:O)^(23/8*r)+9<=8*(k+1):=by nlinarith [lT f (by linarith:(0:O)<=1+2*(23/8*r-23/4)/3)]
 have b:(2:O)^(6:O)<2^(23/8*r):=nS (by norm_num) (by linarith);norm_num at b;have d:9<=k:=by by_contra! d;linarith [show (k:O)<=8 by exact_mod_cast (by omega:k<=8)]
 have g:32<=m:=by have:=i1 i (show 5<=c by omega);norm_num at this;linarith
 refine M0 (j:=3) q (show (2:O)^(23/8*r)<2^3*(k+1) by norm_num;linarith) ?_;by_contra! a;push_cast at a;nlinarith [mM (by linarith:(0:O)<=m-1) (by linarith:(0:O)<=v7+6-23/4*r),mM (by linarith:(0:O)<=r) (by linarith:(0:O)<=m-32)]
lemma dQ (s:ℕ) (a:5<=s):80*s<=12*2^s+125:=by induction s,a using vd with | base=>norm_num | succ n _ ih=>rw[mx];omega
lemma iU (s:ℕ) (a:5<=s):5*s^2<3*2^s+10+5*s:=by induction s,a using vd with | base=>norm_num | succ n b ih=>have:=dQ n b;rw[mx 2 n];nlinarith
lemma iV (s:ℕ) (a:5<=s):40*s^2+205<12*2^s+165*s:=by induction s,a using vd with | base=>norm_num | succ n b ih=>have:=dQ n b;rw[mx 2 n];nlinarith
lemma jC (s:ℕ) (a:6<=s):40*s<=3*2^s+80:=by induction s,a using vd with | base=>norm_num | succ n _ ih=>rw[mx];omega
lemma ib (s:ℕ) (b:5<=s):20*s^2+70<3*2^s+100*s:=by
 rcases Nat.eq_or_lt_of_le b with rfl|a
 . norm_num
 . induction s,a using vd with | base=>norm_num | succ n c ih=>have e:=jC n c;have d:=ih (by omega);rw[mx 2 n];nlinarith
set_option maxHeartbeats 800000 in
lemma iW (k c s:ℕ) (r h m P v7:O) (n:c+s=k) (i:5<=s) (y:2<=m) (z:m=2^c) (v:P=2^s) (S:3/2<=r) (T:h<=2*s*r) (C:6<=v7) (Q:(3-2/P)*2^((3-2/P)*r)/2<=5*h-7+8*c-11*r) (K:3*m*P+12*r*m-15*m+21-16*(r/P)<=5*m*h-5*(m-1)*v7):(2:O)^((3-2/P)*r)<2^3*(k+1)/\4*h< m:=by
 have w:(5:O)<=s:=by exact_mod_cast i
 have a:32<=P:=by have:=i1 v i;norm_num at this;linarith
 have d:0<r:=by linarith
 have x:r/P<=r/32:=ni d.le (by norm_num) a;have H:3*P+10+12*r-8*(r/P)<=5*h:=by
  have g:m*(3*P+10+12*r-8*(r/P))<=m*(5*h):=by
   nlinarith [mM (by linarith:(0:O)<=m-1) (by linarith:(0:O)<=v7-6),mM (oT d.le (by linarith:0<=P)) (by linarith:(0:O)<=m-2)]
  exact le_of_mul_le_mul_left g (by linarith)
 have j:5*(s:O)^2<3*P+10+5*s:=by rw[v];exact_mod_cast iU s i
 have f:(s:O)<2*r:=by by_contra! u;nlinarith [mM (by linarith:(0:O)<=s-2*r) (by linarith:(0:O)<=s-1)]
 have B:47/16<=3-2/P:=by linarith [ni (by norm_num:(0:O)<=2) (by norm_num) a]
 have e:(2:O)^(2*r+2)=2^r*2^r*2^2:=by rw[<- rpow_two,<- pp ol,<- pp ol];ring_nf
 have F:(2:O)^(2*r+2)<=2^((3-2/P)*r):=ns (by norm_num) (by nlinarith)
 have D:512/9*(r-1)^2<=(2:O)^(2*r+2):=by
  have g:=u2 (t₀:=5/2) (t:=r) (by linarith);have L:((2:O)^((5:O)/2))^2=32:=by rw[<- nY,<- rpow_mul (by norm_num)];norm_num
  have J:=mul_le_mul g g (mM (by positivity) (by linarith)) (by positivity);rw[show (2:O)^((5:O)/2)*(1+2*(r-5/2)/3)*((2:O)^((5:O)/2)*(1+2*(r-5/2)/3))=32*(1+2*(r-5/2)/3)^2 by rw[<- L];ring] at J;rw[e];nlinarith
 have A:(c:O)+s=k:=by exact_mod_cast n
 have q:(2:O)^((3-2/P)*r)<2^3*(k+1):=by
  nlinarith [lT B (by positivity:(0:O)<=2^((3-2/P)*r)),nH f (by linarith:(0:O)<10*r-8),mZ (r-79/40)]
 have p:2*r+2<(c:O):=by nlinarith [mM (by linarith:(0:O)<=r-5/2) (by linarith:(0:O)<=512*r-32)]
 have b:2*r<=(2:O)^r:=U1 (by linarith);have l:(2:O)^(2*r+2)< m:=by rw[z,<- nY];exact nS (by norm_num) p
 refine ⟨q,?_⟩;rw[e] at l;nlinarith [mul_le_mul b b (by linarith) (by positivity),nH f d]
lemma kj (r h m P v7:O) (b:r<=P) (e:0<P) (f:v7<=h) (c:0< m) (d:4*h< m) (g:3*m*P+12*r*m-15*m+21-16*(r/P)<=5*m*h-5*(m-1)*v7):v7<h-3*P/5-12*r/5+13/4:=by
 have:=(oU e).mpr b;by_contra! a;nlinarith [lG a c.le]
lemma kH (k s g:ℕ) (r h m P:O) (c:5<=s) (p:P=2^s) (d:r<=s) (e:r<=P) (y:h<=2*s*r) (l:(g:O)-2<=h) (z:2<=g) (u:0< m) (w:((k:O)+3)^2<2^(g-1)) (x:(2:O)^((3-2/P)*r)<2^3*(k+1)) (i:4*h< m) (n:3*m*P+12*r*m-15*m+21-16*(r/P)<=5*m*h-5*(m-1)*(g-2)):False:=by
 have q:(5:O)<=s:=by exact_mod_cast c
 have a:32<=P:=by linarith [i1 p c]
 have b:0<P:=by linarith
 have v:=kj r h m P (g-2) e b l u i n;have f:40*(s:O)^2+205<12*P+165*s:=by rw[p];exact_mod_cast iV s c
 have t:r/P<=s/32:=(ng d b.le).trans (ni (by linarith) (by norm_num) a);refine M0 (j:=3) w x ?_;rw[show ((g-1:ℕ):O)=g-1 by rw[va (by omega)];simp,show (3-2/P)*r=3*r-2*(r/P) by ring];push_cast;nlinarith [mM (by linarith:(0:O)<=s-r) (by linarith:(0:O)<=2*s-42/5)]
lemma jV (s:ℕ) (r h P b:O) (j:5<=s) (e:P=2^s) (p:h<=2*s*r) (q:b*2^(r*b)<=2*h) (c:3/5+(12*r/5-3)/P<b):r<2*s:=by
 have i:(5:O)<=s:=by exact_mod_cast j
 have d:0<P:=by rw[e];positivity
 by_contra! m;have a:0<r:=by linarith
 have g:0<(12*r/5-3)/P:=div_pos (by linarith) d;have t:=ad (x:=3/5+(12*r/5-3)/P) (by positivity) c.le a.le;have n:(2:O)^(r*(3/5+(12*r/5-3)/P))=2^(3*r/5)*2^(r*((12*r/5-3)/P)):=by rw[<- pp ol];ring_nf
 have l:=jz (r*((12*r/5-3)/P));have k:2*P<=(2:O)^(3*r/5):=by
  have:(2:O)^(((s+1:ℕ):O))<=2^(3*r/5):=ns (by norm_num) (by push_cast;linarith);rw[nY,mx,<- e] at this;linarith
 have f:=mul_le_mul (mul_le_mul (by linarith:3/5<=3/5+(12*r/5-3)/P) k (by positivity) (by positivity)) l.le (by positivity) (by positivity);rw[mg _ (2^(3*r/5):O),<- n] at f;rw[show 3/5*(2*P)*(r*((12*r/5-3)/P))=6/5*r*(12*r/5-3) by field_simp;ring] at f;nlinarith [mul_pos a (show (0:O)<72/25*r-18/5-4*s by linarith)]
lemma gw (k c s g:ℕ) (r h m P:O) (n:c+s=k) (v:5<=s) (x:P=2^s) (b:(s:O)<r) (w:r<2*s) (d:r<=P) (J:h<=2*s*r) (i:(g:O)-2<=h) (K:2<=g) (z:0< m) (f:4*h< m) (H:((k:O)+3)^2<2^(g-1)) (L:19/16*(2:O)^(19/5*r)<=5*h-7+8*c-11*r) (u:3*m*P+12*r*m-15*m+21-16*(r/P)<=5*m*h-5*(m-1)*(g-2)):False:=by
 have y:(5:O)<=s:=by exact_mod_cast v
 have q:0<P:=by rw[x];positivity
 have a:0<r:=by linarith
 have A:=kj r h m P (g-2) d q i z f u;have e:20*(s:O)^2+70<3*P+100*s:=by rw[x];exact_mod_cast ib s v
 have t:2*r<=(2:O)^r:=U1 (by linarith);have F:(2:O)^(3*r)<=2^(19/5*r):=ns (by norm_num) (by linarith);have D:(2:O)^(3*r)=(2^r)^3:=by rw[<- nY,<- rpow_mul (by norm_num)];ring_nf
 have C:20*r^2<(2:O)^(19/5*r):=by
  have:(2*r)^3<=((2:O)^r)^3:=pow_le_pow_left₀ (by linarith) t 3;nlinarith [mul_pos (pow_pos a 2) (by linarith:(0:O)<2*r-5)]
 have B:(c:O)+s=k:=by exact_mod_cast n
 have p:(2:O)^(19/5*r)<2^4*(k+1):=by
  norm_num;nlinarith [nH b a,(vk c:(0:O)<=c)]
 have l:((g-1:ℕ):O)=g-1:=by rw[va (by omega)];simp
 refine M0 (j:=4) H p ?_;rw[l];push_cast;nlinarith [mM (by linarith:(0:O)<=s-5) (by linarith:(0:O)<=2*s-r)]
lemma gx {α:Type*} (k c:ℕ) (r h:O) (hk:4<=k) (e1:5<r) (P:h<2*r^2) (C D:Y α) (T:D⊆C) (dd t:α->ℕ) (d:α->O) (H:47/16*(2:O)^k<=C.card) (F:9/16*(2:O)^k<=D.card) (b1:∑ y∈C,d y/dd y<=1) (j:∀ y∈C,r<=2^k*d y) (x:∀ y∈C,1<=dd y) (w:∀ y∈C,(2:O)^dd y*2^c<=2^(k+1)*t y) (S:∑ y∈D,(t y:O)<=2^c*h):19/16*(2:O)^(19/5*r)*2^c<=∑ y∈C,(t y:O):=by
 classical
 have p:0<r:=by linarith
 have v:(2:O)^k=16*2^(k-4):=by rw[show (16:O)=2^4 by norm_num,<- mE];congr 1;omega
 obtain ⟨J,A,m⟩:=exists_subset_card_eq (show 9*2^(k-4)<=D.card by exact_mod_cast (by push_cast;linarith:((9*2^(k-4):ℕ):O)<=D.card));have e:J⊆C:=A.trans T;have a:(J.card:O)=9/16*2^k:=by rw[m,v];push_cast;ring
 have q:∀ y,(0:O)<=t y:=fun _=>vk _;have Q:=(lU A (fun y _ _=>q y)).trans S;have z:64/9*r^2<=(2:O)^(3/2*r):=by
  have W:(40/3:O)<=2^((15:O)/4):=K0 (n:=4) (by norm_num) (by norm_num) (by norm_num);have h2:=u2 (t₀:=15/4) (t:=3/4*r) (by linarith);have h3:8/3*r<=(2:O)^(3/4*r):=by nlinarith [lT W (by linarith:(0:O)<=1+2*(3/4*r-15/4)/3)]
  rw[show (2:O)^(3/2*r)=(2^(3/4*r))^2 by rw[<- nY,<- rpow_mul (by norm_num)];ring_nf];nlinarith [mul_le_mul h3 h3 (by positivity) (by positivity)]
 have c0:3/8<=∑ y∈J,d y/dd y:=by
  by_contra! L;have l:=U9 k c p (by norm_num:(0:O)<3/8) J dd t d (fun y g=>j y (e g)) (fun y g=>x y (e g)) (fun y g=>w y (e g)) L.le
  rw[a,show r*(9/16*2^k)/(2^k*(3/8))=3/2*r by field_simp;ring] at l;have B:(2:O)^(k+1)=2*2^k:=by rw[mx];ring
  rw[B] at l;have i:(0:O)<2^k*2^c:=by positivity
  have W:9/16*(2:O)^(3/2*r)*(2^k*2^c)<=2*h*(2^k*2^c):=calc
   9/16*(2:O)^(3/2*r)*(2^k*2^c)=9/16*2^k*2^(3/2*r)*2^c:=by ring
   _<=2*2^k*∑ y∈J,(t y:O):=l
   _<=2*2^k*(2^c*h):=lG Q (by positivity)
   _=2*h*(2^k*2^c):=by ring
  have h2:9/16*(2:O)^(3/2*r)<=2*h:=le_of_mul_le_mul_right W i;linarith [z,P]
 have V:∑ y∈C \ J,d y/dd y<=5/8:=by linarith [sum_sdiff e (f:=fun y=>d y/dd y)]
 have b:19/8*(2:O)^k<=(C \ J).card:=by rw[card_sdiff_of_subset e,va (lM e),a];linarith
 have l:=U9 k c p (by norm_num:(0:O)<5/8) (C \ J) dd t d (fun y g=>j y (mG g)) (fun y g=>x y (mG g)) (fun y g=>w y (mG g)) V
 have K:19/8*2^k*(2:O)^(19/5*r)<=(C \ J).card*2^(r*(C \ J).card/(2^k*(5/8))):=mul_le_mul b (ns (by norm_num) ((le_div_iff₀ (by positivity)).mpr (by nlinarith [lG b p.le]))) (by positivity) (by positivity)
 have b2:=lU (mG (s:=C) (t:=J)) (fun y _ _=>q y);have u:(2*2^k)*(19/16*(2:O)^(19/5*r)*2^c)<=(2*2^k)*∑ y∈C,(t y:O):=by
  calc (2*2^k)*(19/16*(2:O)^(19/5*r)*2^c) = 19/8*2^k*(2:O)^(19/5*r)*2^c:=by ring
   _ <= (C \ J).card*2^(r*(C \ J).card/(2^k*(5/8)))*2^c:=by gcongr
   _ <= 2^(k+1)*∑ y∈C \ J,(t y:O):=l
   _ <= 2^(k+1)*∑ y∈C,(t y:O):=by gcongr
   _ = (2*2^k)*∑ y∈C,(t y:O):=by ring
 exact le_of_mul_le_mul_left u (by positivity)
lemma jW (k c s g:ℕ) (r h m P:O) (b:c+s=k) (u:2<=s) (q:s<5) (hc:1<=c) (p:4<=k) (j:m=2^c) (e:P=2^s) (t:3/2<=r) (i:r<=P) (l:h<=2*s*r) (f:((3:O)*2^k-1)*r<=(k+1)*2^k) (n:((k:O)+3)^2<2^(g-1)) (d:(3-2/P)*2^((3-2/P)*r)/2<=5*h-7+8*c-11*r) (a:3*m*P+12*r*m-15*m+21-16*(r/P)<=10*s*r*m-5*(m-1)*((g-1:ℕ):O)):False:=by
 obtain rfl|rfl | rfl:s=2\/s=3\/s=4:=by omega
 . norm_num at e l a;subst e;rw[show (3:O)-2/4=5/2 by norm_num] at d
   exact kG k c (g-1) r h m b p j (by linarith) n (by linarith) (by linarith)
 . norm_num at e l a;subst e;rw[show (3:O)-2/8=11/4 by norm_num] at d
   exact jU k c (g-1) r h m b p j (by linarith) f n (by linarith) (by linarith)
 . norm_num at e l a;subst e;rw[show (3:O)-2/16=23/8 by norm_num] at d
   exact kr k c (g-1) r h m b hc j t i (by linarith) n (by linarith) (by linarith)
lemma jX {α:Type*} (k s c g:ℕ) (r h m P v8 v5:O) (L:c+s=k) (a:5<=s) (hc:1<=c) (hM:v8=2^k) (W:m=2^c) (z:P=2^s) (u:v8=m*P) (b2:2<=m) (hr:3/2<=r) (x:r<=P) (hh:h<=2*s*r) (hG:((k:O)+3)^2<2^(g-1)) (H:(g:O)-2<=h) (hN:3*v8-1<=v5) (C D:Y α) (f:D⊆C) (dd t:α->ℕ) (b:α->O) (hC:v5-2*(m-1)<=C.card) (q:∑ y∈C,b y/dd y<=1) (b1:∀ y∈C,0<=b y/dd y) (e:∀ y∈C,r<=2^k*b y) (K:∀ y∈C,1<=dd y) (J:∀ y∈C,(2:O)^dd y*2^c<=2^(k+1)*t y) (V:∑ y∈D,(t y:O)<=m*h) (hT:∑ y∈C,(t y:O)<=m*(5*h-7+8*c-11*r)) (e3:(3-2/P)*2^((3-2/P)*r)/2<=5*h-7+8*c-11*r) (h6:3*m*P+12*r*m-15*m+21-16*(r/P)<=5*(D.card:O)) (hD:(D.card:O)<=m*h-(m-1)*(g-2)):False:=by
 have h2:(6:O)<=k:=by exact_mod_cast (show 6<=k by omega)
 have h5:6<g-1:=x2 hG (by norm_num;nlinarith);have e1:(6:O)<=g-2:=by linarith [show (8:O)<=g by exact_mod_cast (show 8<=g by omega)]
 have d:0< m:=by linarith
 have i:3*m*P+12*r*m-15*m+21-16*(r/P)<=5*m*h-5*(m-1)*(g-2):=by linarith
 obtain ⟨e2,F⟩:=iW k c s r h m P (g-2) L a b2 W z hr hh e1 e3 i;rcases le_or_gt r (s:O) with j|j
 . exact kH k s g r h m P a z j x hh H (by omega) d hG e2 F i
 . have e4:(5:O)<=s:=by exact_mod_cast a
   have B:0<r:=by linarith
   have T:0<P:=by rw[z];positivity
   have l:0<v8:=by rw[hM];positivity
   have w:=(lU f (fun y v _=>b1 y v)).trans q;have hb:(D.card/v8)*(2:O)^(r*(D.card/v8))<=2*h:=by
    have c0:=U9 k c B one_pos D dd t b (fun y v=>e y (f v)) (fun y v=>K y (f v)) (fun y v=>J y (f v)) w
    rw[mm,mx,<- hM,<- W,show r*(D.card:O)/v8=r*(D.card/v8) by ring] at c0;exact le_of_mul_le_mul_right (by
     rw[show (D.card/v8)*(2:O)^(r*(D.card/v8))*(v8*m)=D.card*2^(r*(D.card/v8))*m by field_simp];nlinarith [lG V (by positivity:(0:O)<=2*v8)]) (mul_pos l d)
   have h4:r/P<=1:=(oU T).mpr x;have Q:3/5+(12*r/5-3)/P<D.card/v8:=by rw[lt_div_iff₀ l,show (3/5+(12*r/5-3)/P)*v8=3/5*v8+(12*r/5-3)*m by rw[u];field_simp];linarith
   have A:=jV s r h P (D.card/v8) a z hh hb Q;have S:32<=P:=by linarith [i1 z a]
   have p:47/16*(2:O)^k<=C.card:=by
    have h3:32*m<=v8:=by rw[u];linarith [lG S d.le]
    rw[<- hM];linarith
   have n:9/16*(2:O)^k<=D.card:=by
    have h0:0<=(12*r/5-3)/P*v8:=mM (oT (by linarith) T.le) l.le;have h1:(3/5+(12*r/5-3)/P)*v8<D.card:=(lt_div_iff₀ l).mp Q;rw[<- hM];linarith
   have hX:=gx k c r h (by omega) (by linarith) (by nlinarith [nH j B]) C D f dd t b p n q e K J (by rw[<- W];exact V);rw[<- W] at hX;exact gw k c s g r h m P L a z j A x hh H (by omega) d F hG (le_of_mul_le_mul_right (by linarith [hX,hT]) d) i
end NumericCore
open NumericCore
lemma Q5 (k v5:ℕ) (r:O) (e:(3:O)*2^k-1<=v5) (b:3/2<=r) (a:(v5:O)*r<=(k+1)*2^k):4<=k:=by
 by_contra! d;have c:((3:O)*2^k-1)*(3/2)<=(k+1)*2^k:=by nlinarith [lG b (vk (α:=O) v5)]
 interval_cases k <;> norm_num at c
lemma gy (k h v5 f:ℕ) (r:O) (u:1<=k) (s:(f:O)+2=3*2^(k-1)) (i:(3:O)*2^k-1<=v5) (q:3/2<=r) (v:(h:O)<=2*k*r) (d:(v5:O)*r<=(k+1)*2^k) (g:5*((v5:O)-h-1)<=8*f*(1-r/2^k)):False:=by
 have c:=Q5 k v5 r i q d;set v1:O:=2^k;have m:16<=v1:=by linarith [show (2:O)^4<=2^k from pow_le_pow_right₀ (by norm_num) c]
 have a:0<v1:=by linarith
 have e:2*(f:O)=3*v1-4:=by
  have:v1=2*2^(k-1):=by dsimp[v1];rw[<- pow_succ'];congr 1;omega
  linarith
 have b:(10*(k:O)-11)*(k+1)<=9*v1+1:=by
  have:10*(k:O)^2<=9*2^k+k+12:=by exact_mod_cast jB k c
  dsimp[v1];nlinarith
 have l:5*((v5:O)-h-1)*v1<=4*(3*v1-4)*(v1-r):=by
  have t:=lT g a.le;rw[show 8*(f:O)*(1-r/v1)*v1=4*(2*f)*(v1-r) by field_simp;ring,e] at t;linarith
 have j:(4:O)<=k:=by exact_mod_cast c
 have p:3*v1+6<=(10*k-11)*r:=le_of_mul_le_mul_left (by nlinarith [lT i a.le]) a;have n:(3*v1-1)*r<=(k+1)*v1:=by nlinarith [lT i (by linarith:(0:O)<=r)]
 nlinarith [lT p (by linarith:(0:O)<=3*v1-1),lG n (by linarith:(0:O)<=10*k-11),lT b a.le]
lemma iX {α:Type*} (k s c h g v5 v:ℕ) (r:O) (q:c+s=k) (hs:2<=s) (hc:1<=c) (h6:(v:O)+2=3*2^(k-1)) (hN:(3:O)*2^k-1<=v5) (Q:3/2<=r) (x:r<=2^s) (V:(h:O)<=2*s*r) (z:(v5:O)*r<=(k+1)*2^k) (h2:5<=k+1->((k:O)+3)^2<2^(g-1)) (W:(g:O)-2<=h) (C D:Y α) (e2:D⊆C) (dd t:α->ℕ) (b:α->O) (hC:(v5:O)-2*(2^c-1)<=C.card) (j:∑ y∈C,b y/dd y<=1) (a:∀ y∈C,r<=2^k*b y) (B:∀ y∈C,1<=dd y) (A:∀ y∈C,(2:O)^dd y*2^c<=2^(k+1)*t y) (e1:∑ y∈D,(t y:O)<=2^c*h) (e4:∑ y∈C,(t y:O)<=2^c*(h+1+4*(2*v*(1-r/2^k)-(v5-1-2*c-h)))) (w:5*((v5:O)+2-D.card-3*2^c)<=8*v*(1-r/2^s)) (hD:(D.card:O)<=2^c*h-(2^c-1)*(g-2)) (e3:s<=4->(D.card:O)<=2^c*h-(2^c-1)*(g-1)):False:=by
 have n:=Q5 k v5 r hN Q z;have h3:(4:O)<=k:=by exact_mod_cast n
 have hG:=h2 (by omega);have h5:5<g-1:=x2 hG (by norm_num;nlinarith);have b1:((g-1:ℕ):O)=g-1:=by rw[va (by omega)];simp
 have f:0<r:=by linarith
 have p:((3:O)*2^k-1)*r<=(k+1)*2^k:=by nlinarith [lT hN f.le]
 have S:∀ y∈C,0<=b y/dd y:=fun y hy=>oT (by by_contra! h4;nlinarith [a y hy,mul_neg_of_pos_of_neg (by positivity:(0:O)<2^k) h4]) (vk _);set v8:O:=2^k;set m:O:=2^c;set P:O:=2^s;have e:v8=m*P:=by dsimp[v8,m,P];rw[<- mE,q]
 have J:16<=v8:=by linarith [i1 (rfl:v8=2^k) n]
 have T:2<=m:=by linarith [i1 (rfl:m=2^c) hc]
 have c0:4<=P:=by linarith [i1 (rfl:P=2^s) hs]
 have u:0<v8:=by linarith
 have i:0< m:=by linarith
 have h7:0<P:=by linarith
 have H:2*(v:O)=3*v8-4:=by
  have:v8=2*2^(k-1):=by dsimp[v8];rw[<- pow_succ'];congr 1;omega
  linarith
 have hT:∑ y∈C,(t y:O)<=m*(5*h-7+8*c-11*r):=by
  refine e4.trans (lG ?_ i.le);rw[show 2*(v:O)*(1-r/v8)=3*v8-4-3*r+4*(r/v8) by rw[H];field_simp;ring];linarith [ni f.le (by norm_num) J]
 have b2:0<=3-2/P:=by linarith [ni (by norm_num:(0:O)<=2) (by norm_num) c0]
 have h0:3-2/P<=C.card/v8:=by
  rw[le_div_iff₀ u];have:2/P*v8=2*m:=by rw[e];field_simp
  nlinarith
 have K:(3-2/P)*2^((3-2/P)*r)/2<=5*h-7+8*c-11*r:=by
  have F:=U9 k c f one_pos C dd t b a B A j;rw[mm,mx,show r*(C.card:O)/v8=r*(C.card/v8) by ring] at F;have d:=ad b2 h0 f.le;rw[mS r (3-2/P)] at d;have h9:(3-2/P)*2^((3-2/P)*r)*m<=2*∑ y∈C,(t y:O):=by
   have L:(3-2/P)*2^((3-2/P)*r)*m*v8<=2*(∑ y∈C,(t y:O))*v8:=calc (3-2/P)*2^((3-2/P)*r)*m*v8 <= (C.card/v8)*2^(r*(C.card/v8))*m*v8:=lT (lT d i.le) u.le
    _ = C.card*2^(r*(C.card/v8))*m:=by field_simp
    _ <= v8*2*∑ y∈C,(t y:O):=F
    _ = 2*(∑ y∈C,(t y:O))*v8:=by ring
   exact le_of_mul_le_mul_right L u
  exact le_of_mul_le_mul_right (by linarith) i
 have h1:3*m*P+12*r*m-15*m+21-16*(r/P)<=5*(D.card:O):=by
  have h8:8*(v:O)=12*(m*P)-16:=by rw[<- e];linarith
  rw[show 8*(v:O)*(1-r/P)=12*m*P-16-12*r*m+16*(r/P) by rw[h8];field_simp;ring] at w;linarith
 rcases ve s 5 with l|l
 . exact jW k c s g r h m P q hs l hc n rfl rfl Q x V p hG K (by rw[b1];linarith [lG V i.le,e3 (by omega)])
 . exact jX k s c g r h m P v8 v5 q l hc rfl rfl rfl e T Q x V hG W hN C D e2 dd t b hC j S a B A e1 hT K h1 hD
end
section
def b8 (A:Y (ι->Z)) (a:ι):Y ι:=by classical exact univ.filter fun b=>b3 A a b
lemma c8 {A:Y (ι->Z)} {a b:ι}:b∈b8 A a↔b3 A a b:=by simp[b8]
lemma j0 (A:Y (ι->Z)) (a:ι):a∈b8 A a:=c8.mpr (B3 A a)
def n5 (A:Y (ι->Z)) (a:ι):ι:=Classical.choose (⟨a,j0 A a⟩:∃ b,b∈b8 A a)
def ds (A:Y (ι->Z)):Y ι:=univ.image (n5 A)
open Classical in
def g1 (A:Y (ι->Z)) (a:ι):Z:=if h:A.Nonempty then h.choose a*h.choose (n5 A a) else 1
def t9 (A:Y (ι->Z)) (x:ι->Z):ι->Z:=fun a=>g1 A a*x (n5 A a)
def j9 (A:Y (ι->Z)) (x:ι->Z):O:=∏ b∈univ.filter (fun b=>n5 A b≠b),(sG (x b)+sG (g1 A b*x (n5 A b)))/2
def f8 (A:Y (ι->Z)) (φ:(ι->Z)->O) (x:ι->Z):O:=φ (t9 A x)*j9 A (t9 A x)
lemma fW (A:Y (ι->Z)) (a:ι):n5 A a∈b8 A a:=Classical.choose_spec _
lemma u4 (A:Y (ι->Z)) (a:ι):b3 A a (n5 A a):=c8.mp (fW A a)
lemma t6 {A:Y (ι->Z)} {a b:ι}:n5 A a=n5 A b↔b3 A a b:=by
 refine ⟨fun h=>?_,fun h=>?_⟩
 . have g:=u4 A a
   rw[h] at g;exact g.trans (u4 A b).symm
 . have hab:b8 A a=b8 A b:=by
    ext c;rw[c8,c8];exact ⟨h.symm.trans,h.trans⟩
   have d:∀ (s t:Y ι) (f:∃ c,c∈s) (e:∃ c,c∈t),s=t ->Classical.choose f=Classical.choose e:=by
    rintro s t f e rfl;rfl
   unfold n5;exact d _ _ _ _ hab
lemma di (A:Y (ι->Z)) (a:ι):n5 A (n5 A a)=n5 A a:=t6.mpr (u4 A a).symm
lemma z3 {A:Y (ι->Z)} {a:ι}:a∈ds A↔n5 A a=a:=by
 refine ⟨fun h=>?_,fun h=>WW.mpr ⟨a,lK a,h⟩⟩;obtain ⟨b,-,rfl⟩:=WW.mp h;exact di A b
lemma ks (A:Y (ι->Z)):(ds A).card=(n2 A).card:=by
 refine card_bij (fun r _=>b8 A r) (fun r _=>q9.mpr ⟨r,?_⟩) (fun r c r' hr' h=>?_) (fun B d=>?_)
 . ext b
   simp only[c8,lE,lK,mf]
 . have f:b8 A r=b8 A r':=h
   have e:r'∈b8 A r:=by
    rw[f];exact j0 A r'
   rw[<- z3.mp c,<- z3.mp hr'];exact t6.mpr (c8.mp e)
 . obtain ⟨a,rfl⟩:=q9.mp d
   refine ⟨n5 A a,z3.mpr (di A a),?_⟩;show b8 A (n5 A a)=_;ext b;simp only[c8,lE,lK,mf];exact ⟨(u4 A a).trans,(u4 A a).symm.trans⟩
lemma j1 (A:Y (ι->Z)):a2 A=(univ.filter fun b=>n5 A b≠b).card:=by
 have h:(univ.filter fun b=>n5 A b≠b)=(ds A)ᶜ:=by
  ext a;simp[z3]
 rw[h,card_compl,ks];rfl
lemma i6 {A:Y (ι->Z)} {a:ι} (b:a∉d2 A):n5 A a=a:=by
 by_contra h;exact b (c7.mpr ⟨n5 A a,h,u4 A a⟩)
lemma fA (A:Y (ι->Z)) (a:ι):g1 A (n5 A a)=1:=by
 unfold g1;split_ifs with h
 . rw[di,lZ]
 . rfl
lemma M1 {A:Y (ι->Z)} {x:ι->Z} (b:x∈A) (a:ι):x a=g1 A a*x (n5 A a):=by
 have c:A.Nonempty:=⟨x,b⟩;rw[g1,nX c,u4 A a _ c.choose_spec x b,mg,lZ,mm]
lemma M2 {A:Y (ι->Z)} (f:k5 A) (x:ι->Z):t9 A x∈A:=by
 have c:∀ (a b:ι) (z:ι->Z),g1 A a*z (n5 A b)*(g1 A b*z (n5 A b))=g1 A a*g1 A b:=fun a b z=>by rw[oO,lZ,mm]
 have h:t9 A x∈c2 A:=by
  refine f3.mpr fun a b hab y d=>?_;have e:n5 A a=n5 A b:=t6.mpr hab;show g1 A a*x (n5 A a)*(g1 A b*x (n5 A b))=y a*y b;rw[M1 d a,M1 d b,e,c a b x,c a b y]
 rwa[f.2] at h
lemma fB {A:Y (ι->Z)} {x:ι->Z} (b:x∈A):t9 A x=x:=funext fun a=>(M1 b a).symm
lemma gz (A:Y (ι->Z)) (x:ι->Z) (a:ι):t9 A x (n5 A a)=x (n5 A a):=by
 show g1 A (n5 A a)*x (n5 A (n5 A a))=x (n5 A a);rw[fA,di,ml]
lemma bs {A:Y (ι->Z)} {x:ι->Z} (a:x∈A):j9 A x=∏ b∈univ.filter (fun b=>n5 A b≠b),sG (x b):=mq rfl fun b _=>by rw[<- M1 a b];ring
lemma S8 {A:Y (ι->Z)} (f:k5 A) {x:ι->Z} (e:x∉A):j9 A x=0:=by
 by_contra h;have b:t9 A x=x:=by
  funext a;show g1 A a*x (n5 A a)=x a;by_cases c:n5 A a=a
  . have d:=fA A a
    rw[c] at d ⊢;rw[d,ml]
  . by_contra hne
    refine nF.mp h a (lE.mpr ⟨lK a,c⟩) ?_;rw[m7 hne];ring
 exact e (b ▸ M2 f x)
lemma Q6 {A:Y (ι->Z)} (c:k5 A) (x:ι->Z):j9 A x^2=if x∈A then 1 else 0:=by
 split_ifs with a
 . rw[bs a,<- prod_pow]
   exact Finset.prod_eq_one fun b _=>ck _
 . rw[S8 c a]
   ring
lemma y4 (A:Y (ι->Z)):j5 (j9 A) (d2 A):=by
 intro x y a;refine mq rfl fun b d=>?_;have c:n5 A b≠b:=(lE.mp d).2;rw[a b (c7.mpr ⟨n5 A b,c,u4 A b⟩),a (n5 A b) (c7.mpr ⟨b,c.symm,(u4 A b).symm⟩)]
lemma fD (A:Y (ι->Z)):G (j9 A) (a2 A):=by
 rw[j1];refine G.prod_card _ fun b _=>?_;have c:=i5 {b};have a:=i5 {n5 A b};rw[mV] at c a;refine ((c.const_mul (1/2)).add (a.const_mul (sG (g1 A b)/2))).congr fun x=>?_;simp only[i3,n3];ring
lemma r9 (A:Y (ι->Z)) (φ:(ι->Z)->O):j5 (f8 A φ) (ds A):=by
 intro x y b;have h:t9 A x=t9 A y:=funext fun a=>by
  show g1 A a*x (n5 A a)=g1 A a*y (n5 A a);rw[b (n5 A a) (z3.mpr (di A a))]
 simp only[f8,h]
lemma g2 {A:Y (ι->Z)} (b:k5 A) {φ:(ι->Z)->O} (hφ:∀ x,x∉A->φ x=0) (x:ι->Z):φ x=j9 A x*f8 A φ x:=by
 by_cases a:x∈A
 . have h:=Q6 b x
   rw[lR a] at h;rw[f8,fB a]
   linear_combination (-φ x)*h
 . rw[hφ x a,S8 b a,mn]
lemma M3 (A:Y (ι->Z)) (x:ι->Z) {r:ι} (a:r∈ds A):t9 A x r=x r:=by
 have h:=gz A x r;rwa[z3.mp a] at h
lemma S9 (i:ι) (x:ι->Z):a4 i x i=-x i:=by simp[a4]
lemma o7 {i j:ι} (h:j≠i) (x:ι->Z):a4 i x j=x j:=by simp[a4,lF h]
lemma O3 {S T:Y ι} (h:Disjoint S T) (x:ι->Z):U (S∪T) x=U S x*U T x:=prod_union h
lemma ic (A:Y (ι->Z)) (x:ι->Z):j9 A x*U (univ.filter fun b=>n5 A b≠b) x =∏ b∈univ.filter (fun b=>n5 A b≠b),(1+sG (x b)*sG (g1 A b*x (n5 A b)))/2:=by
 rw[j9,U,<- mJ];refine mq rfl fun b _=>?_
 linear_combination (1/2:O)*m6 (x b)
lemma F4 (A:Y (ι->Z)) {v5:Y ι} (f:∀ b∈v5,n5 A b≠b) {g:(ι->Z)->O} (i:∀ b∈v5,∀ x,g (a4 b x)=g x):∑ x,(∏ b∈v5,(1+sG (x b)*sG (g1 A b*x (n5 A b)))/2)*g x =(1/2)^v5.card*∑ x,g x:=by
 induction v5 using oB generalizing g with
 | empty=>simp
 | insert b v5 e ih =>
  have c:n5 A b≠b:=f b (md b v5);have l:∑ x,sG (x b)*sG (g1 A b*x (n5 A b))*g x=0:=by
   refine i9 b _ fun x=>?_;show sG (a4 b x b)*sG (g1 A b*a4 b x (n5 A b))*g (a4 b x) =-(sG (x b)*sG (g1 A b*x (n5 A b))*g x)
   rw[i b (md b v5) x,S9,o7 c,m5];ring
  have d:=ih (fun b' hb'=>f b' (mh hb')) (g:=fun x=>(1+sG (x b)*sG (g1 A b*x (n5 A b)))/2*g x)
   fun b' hb' x=>by
    have k:b≠b':=fun h=>e (by rw[h];exact hb');have j:n5 A b≠b':=fun h=>f b' (mh hb') (by rw[<- h,di]);show (1+sG (a4 b' x b)*sG (g1 A b*a4 b' x (n5 A b)))/2 *
      g (a4 b' x)=(1+sG (x b)*sG (g1 A b*x (n5 A b)))/2*g x
    rw[o7 k,o7 j,i b' (mh hb') x]
  have a:∀ x,(1+sG (x b)*sG (g1 A b*x (n5 A b)))/2*g x =1/2*g x+1/2*(sG (x b)*sG (g1 A b*x (n5 A b))*g x):=fun x=>by ring
  calc ∑ x,(∏ b'∈insert b v5,(1+sG (x b')*sG (g1 A b'*x (n5 A b')))/2) * g x = ∑ x,(∏ b'∈v5,(1+sG (x b')*sG (g1 A b'*x (n5 A b')))/2) * ((1+sG (x b)*sG (g1 A b*x (n5 A b)))/2*g x):=lH rfl fun x _=>by rw[nn e];ring
   _ = (1/2)^v5.card *
      ∑ x,(1+sG (x b)*sG (g1 A b*x (n5 A b)))/2*g x:=d
   _ = (1/2)^(insert b v5).card*∑ x,g x:= by
        rw[lP e,mx,lH rfl fun x _=>a x,lO,<- lV,<- lV,l]
        ring
lemma K9 (A:Y (ι->Z)) {a:(ι->Z)->O} (hψ:j5 a (ds A)) {T:Y ι} (l:T⊆ds A):N (fun x=>j9 A x*a x) (T∪univ.filter fun b=>n5 A b≠b) =(1/2)^a2 A*N a T:=by
 have k:∀ b∈univ.filter (fun b=>n5 A b≠b),b∉ds A:=fun b c hb'=>(lE.mp c).2 (z3.mp hb')
 have i:Disjoint T (univ.filter fun b=>n5 A b≠b):=oF.mpr fun b c f=>k b c (l f)
 have e:=F4 A (v5:=univ.filter fun b=>n5 A b≠b) (fun b c=>(lE.mp c).2) (g:=fun x=>a x*U T x) fun b c x=>by
   show a (a4 b x)*U T (a4 b x)=a x*U T x;rw[V4 fun h=>k b c (l h),hψ (a4 b x) x fun j m=>o7 (fun h:j=b=>k b c (h ▸ m)) x]
 have d:∑ x,j9 A x*a x*U (T∪univ.filter fun b=>n5 A b≠b) x =∑ x,(∏ b∈univ.filter (fun b=>n5 A b≠b),(1+sG (x b)*sG (g1 A b*x (n5 A b)))/2)*(a x*U T x):=lH rfl fun x _=>by rw[<- ic,O3 i];ring
 simp only[N];rw[d,e,j1];ring
lemma U2 {A:Y (ι->Z)} (k:k5 A) {c:(ι->Z)->O} (hψ:j5 c (ds A)) (e:ℕ):G (fun x=>j9 A x*c x) (a2 A+e)↔G c e:=by
 refine ⟨fun h T j=>?_,fun h=>(fD A).mul h⟩;by_cases a:T⊆ds A
 . have f:Disjoint T (univ.filter fun b=>n5 A b≠b):=oF.mpr fun b i d=>(lE.mp i).2 (z3.mp (a d))
   have g:=K9 A hψ a;rw[h _ (by rw[mA f,<- j1];omega)] at g;exact (WK.mp g.symm).resolve_left (by positivity)
 . exact d1 hψ a
lemma y5 {A:Y (ι->Z)} (a:k5 A) {φ:(ι->Z)->O} (hφ:∀ x,x∉A->φ x=0) (e:ℕ):G φ (a2 A+e)↔G (f8 A φ) e:=by
 rw[<- U2 a (r9 A φ) e];exact ⟨fun h=>h.congr (g2 a hφ),fun h=>h.congr fun x=>(g2 a hφ x).symm⟩
def coefIn (S V:Y ι) (h:(ι->Z)->O) (x:ι->Z):O:=∑ W∈univ.filter (fun W:Y ι=>Disjoint W S),N h (V∪W)*U W x
lemma fk {φ a:(ι->Z)->O} (h:∀ S,N φ S=N a S) (x:ι->Z):φ x=a x:=by
 rw[fE φ x,fE a x];exact lH rfl fun S _=>by rw[h S]
lemma j5.mul {φ b:(ι->Z)->O} {J:Y ι} (hφ:j5 φ J) (hψ:j5 b J):j5 (fun x=>φ x*b x) J:=fun x y a=>by simp only[hφ x y a,hψ x y a]
lemma cz (S V:Y ι) (h:(ι->Z)->O) (W:Y ι):N (coefIn S V h) W=if Disjoint W S then N h (V∪W) else 0:=by
 have e:coefIn S V h=fun x=>∑ W'∈univ.filter (fun W':Y ι=>Disjoint W' S),N h (V∪W')*U W' x:=rfl
 rw[e,Q1]
 simp_rw [g0,y7];simp[Finset.sum_ite_eq']
lemma aO (S V:Y ι) (h:(ι->Z)->O):j5 (coefIn S V h) Sᶜ:=by
 intro x y a;refine lH rfl fun W d=>?_;congr 1;exact mq rfl fun i c=>by rw[a i (oD.mpr fun b=>lL.mp (lE.mp d).2 c b)]
lemma j5.coefIn {h:(ι->Z)->O} {R:Y ι} (e:j5 h R) (S V:Y ι):j5 (coefIn S V h) R:=by
 intro x y c;refine lH rfl fun W _=>?_;by_cases b:W⊆R
 . congr 1
   exact mq rfl fun i d=>by rw[c i (b d)]
 . rw[d1 e fun a=>b (subset_union_right.trans a),mn,mn]
lemma G.coefIn {h:(ι->Z)->O} {k:ℕ} (b:G h k) (S:Y ι) {V:Y ι} (c:V⊆S):G (coefIn S V h) (k-V.card):=by
 intro W d;rw[cz];split_ifs with a
 . refine b _ ?_
   rw[mA (ok c a.symm)];omega
 . rfl
lemma iY {S V:Y ι} {h h':(ι->Z)->O} (a:∀ W,Disjoint W S->N h (V∪W)=N h' (V∪W)) (x:ι->Z):coefIn S V h x=coefIn S V h' x:=lH rfl fun W b=>by rw[a W (lE.mp b).2]
lemma O8 {S V:Y ι} {h h':(ι->Z)->O} (a:∀ x,h x=h' x) (x:ι->Z):coefIn S V h x=coefIn S V h' x:=by
 rw[funext a]
lemma ei (S V:Y ι) (h h':(ι->Z)->O) (x:ι->Z):coefIn S V (fun y=>h y+h' y) x=coefIn S V h x+coefIn S V h' x:=by
 simp only[coefIn,Z8,add_mul,lO]
lemma fl (S V:Y ι) (a:O) (h:(ι->Z)->O) (x:ι->Z):coefIn S V (fun y=>a*h y) x=a*coefIn S V h x:=by
 simp only[coefIn,g0,lV,mg]
lemma p3 {S V:Y ι} {h:(ι->Z)->O} (d:j5 h Sᶜ) (e:V⊆S) (b:V.Nonempty) (x:ι->Z):coefIn S V h x=0:=by
 obtain ⟨i,c⟩:=b;refine mw fun W _=>?_;rw[d1 d fun a =>
  oD.mp (a (mU W c)) (e c),mn]
lemma O9 (S:Y ι) (h:(ι->Z)->O) (x:ι->Z):h x=∑ V∈S.powerset,U V x*coefIn S V h x:=by
 have a:∀ V∈S.powerset,∀ W∈univ.filter (fun W:Y ι=>Disjoint W S),Disjoint V W:=fun V c W b =>
  ok (om.mp c) (lE.mp b).2.symm
 rw[fE h x]
 calc ∑ v6,N h v6*U v6 x = ∑ p∈S.powerset ×ˢ univ.filter (fun W:Y ι=>Disjoint W S),N h (p.1∪p.2)*U (p.1∪p.2) x:= by
       refine (sum_nbij' (fun p=>p.1∪p.2) (fun v6=>(v6∩S,v6 \ S)) ?_ ?_ ?_ ?_ ?_).symm
       . exact fun _ _=>lK _
       . intro v6 _
         simp only[mem_product,om,lE,lK,mf];exact ⟨nk,oE⟩
       . rintro ⟨V,W⟩ g
         obtain ⟨c,b⟩:=mem_product.mp g;have f:∀ i,i∈V->i∈S:=fun i d=>om.mp c d;have e:∀ i,i∈W->i∉S:=fun i d=>lL.mp (lE.mp b).2 d;show ((V∪W)∩S,(V∪W) \ S)=(V,W);rw[Prod.mk.injEq];constructor <;> ext i <;> simp only[ms,na,lJ] <;>
          have:=f i <;> have:=e i <;> tauto
       . intro v6 _
         show v6∩S∪v6 \ S=v6;ext i;simp only[na,ms,lJ];tauto
       . exact fun _ _=>rfl
  _ = ∑ V∈S.powerset,∑ W∈univ.filter (fun W:Y ι=>Disjoint W S),N h (V∪W)*U (V∪W) x:=sum_product _ _ _
  _ = ∑ V∈S.powerset,U V x*coefIn S V h x:= by
       refine lH rfl fun V c=>?_;rw[coefIn,lV];refine lH rfl fun W b=>?_;rw[O3 (a V c W b)];ring
lemma dt {S v8:Y ι} (l:v8⊆S) {h:(ι->Z)->O} {v7:Y ι->(ι->Z)->O} (n:∀ V∈S.powerset,j5 (v7 V) Sᶜ) (p:∀ x,h x=∑ V∈S.powerset,U V x*v7 V x) (x:ι->Z):coefIn S v8 h x=v7 v8 x:=by
 have e:v8∈S.powerset:=om.mpr l;have d:∀ (V:Y ι) (φ:(ι->Z)->O) (v6:Y ι),N (fun y=>U V y*φ y) v6=N φ (symmDiff v6 V):=fun V φ v6=>by
  rw[<- bH];congr 1;funext y;ring
 refine fk (fun W=>?_) x;rw[cz];split_ifs with j
 . rw[funext p,Q1,ox v8 e,d]
   . congr 1
     ext i;simp only[mI,na];have:=fun b:i∈W=>fun g:i∈v8=>lL.mp j b (l g);tauto
   . intro V m k
     rw[d];refine d1 (n V m) fun a=>?_;obtain ⟨i,q⟩:∃ i,¬ (i∈V↔i∈v8):=by
      by_contra hc;push Not at hc;exact k (ext hc)
     have c:i∈S:=by
      by_cases f:i∈V
      . exact om.mp m f
      . exact l (by tauto)
     have b:i∉W:=fun h=>lL.mp j h c;refine oD.mp (a ?_) c;rw[mI,na];tauto
 . exact (d1 (n v8 e) fun a =>
    j (lL.mpr fun i b c=>oD.mp (a b) c)).symm
lemma Z1 {S:Y ι} {h:(ι->Z)->O} (b:j5 h Sᶜ) (x:ι->Z):coefIn S ∅ h x=h x:=by
 rw[O9 S h x,ox ∅ (empty_mem_powerset S) fun V c a=>by
  rw[p3 b (om.mp c) (ma.mpr a),me],e5,ml]
lemma W5 {φ:(ι->Z)->O} {j:ι} (hφ:∀ x,φ (a4 j x)=φ x) {v6:Y ι} (a:j∈v6):N φ v6=0:=by
 have h:∑ x,φ x*U v6 x=0:=by
  refine i9 j _ fun x=>?_;show φ (a4 j x)*U v6 (a4 j x)=-(φ x*U v6 x);rw[hφ,m0 a];ring
 simp only[N,h,me]
lemma T0 {S v8:Y ι} (b:v8⊆S) {u:(ι->Z)->O} (a:j5 u Sᶜ) (h:(ι->Z)->O) (x:ι->Z):coefIn S v8 (fun y=>u y*h y) x=u x*coefIn S v8 h x:=dt (v7:=fun V y=>u y*coefIn S V h y) b (fun V _=>a.mul (aO S V h)) (fun y=>by
   show u y*h y=∑ V∈S.powerset,U V y*(u y*coefIn S V h y);rw[O9 S h y,lV];exact lH rfl fun V _=>by ring) x
lemma du (f:(ι->Z)->Z) {d:ℕ} (hf:G (X f) d) {F:Y (ι->Z)} (l:k5 F) {S:Y ι} (hS:S.card+a2 F=d) (b2:0<S.card) (b1:Disjoint S (d2 F)) (v:∀ j∈S,∀ x,x∉F->f (a4 j x)=f x) {a:O} (C:a≠0) (B:∀ v6:Y ι,Disjoint v6 S->N (X f) (S∪v6)=a*N (j9 F) v6):G (fun x=>if x∈F then X f x else 0) d:=by
 obtain ⟨φ,hφ⟩:∃ φ:(ι->Z)->O,φ=fun x=>if x∈F then X f x else 0:=⟨_,rfl⟩
 obtain ⟨J,hρ⟩:∃ J:(ι->Z)->O,J=fun x=>if x∈F then 0 else X f x:=⟨_,rfl⟩
 rw[<- hφ,show d=a2 F+S.card by omega];have hφ0:∀ x,x∉F->φ x=0:=fun x n=>by simp[hφ,n]
 have c:S.Nonempty:=mj.mp b2;have H:∀ j∈S,j∉d2 F:=fun j T=>lL.mp b1 T;have A:j5 (j9 F) Sᶜ:=fun x y K =>
  y4 F x y fun j T=>K j (oD.mpr fun q=>H j q T)
 have hρ0:∀ v6:Y ι,¬ Disjoint v6 S->N J v6=0:=fun v6 hU=>by
  obtain ⟨j,L,q⟩:=mN.mp hU;have s:∀ x,a4 j x∈F↔x∈F:=fun x=>by
   have h:=u1 l.1 (H j q) (x:=x);rwa[l.2] at h
  refine W5 (fun x=>?_) L;by_cases n:x∈F
  . simp[hρ,n,(s x).mpr n]
  . simp[hρ,n,(s x).not.mpr n,X,v j q x n]
 have p:∀ v6,N (X f) v6=N φ v6+N J v6:=fun v6=>by
  rw[<- Z8];congr 1;funext x;by_cases n:x∈F <;> simp[hφ,hρ,n]
 have hcoefφ:∀ V,V⊆S->V.Nonempty->∀ x,coefIn S V φ x=coefIn S V (X f) x:=fun V e g=>iY fun W _=>by
   obtain ⟨i,hi⟩:=g;rw[p,hρ0 _ (mN.mpr ⟨i,mU W hi,e hi⟩),nj]
 have k:j5 (f8 F φ) (ds F):=r9 F φ;have hφP:∀ V,V⊆S->∀ x,coefIn S V φ x=j9 F x*coefIn S V (f8 F φ) x:=fun V e x=>by rw[O8 (g2 l hφ0),T0 e A]
 have t:∀ V,V⊆S->V.Nonempty ->G (coefIn S V (f8 F φ)) (S.card-V.card):=fun V e g=>by
  have u:=lM e;refine (U2 l (k.coefIn S V) _).mp ?_;exact ((hf.coefIn S e).congr fun x=>by rw[<- hcoefφ V e g,hφP V e]).mono (by omega)
 have e1:∀ x,coefIn S S (f8 F φ) x=a:=fun x=>by
  have z:coefIn S S (X f) (t9 F x)=a*j9 F (t9 F x):=by
   rw[<- Z1 A,coefIn,coefIn,lV];exact lH rfl fun W hW=>by rw[B W (lE.mp hW).2,empty_union];ring
  have hu:j9 F (t9 F x)≠0:=fun h=>by
   have m:=Q6 l (t9 F x);rw[lR (M2 l x),h] at m;norm_num at m
  rw[<- hcoefφ S nt c,hφP S nt] at z;rw[<- (k.coefIn S S) _ _ fun r hr=>M3 F x hr];exact mul_left_cancel₀ hu (z.trans (mS _ _))
 have e2:∀ x,f8 F φ x*f8 F φ x=1:=fun x=>by
  have z:=iA f (t9 F x);have m:=Q6 l (t9 F x);rw[lR (M2 l x)] at m;have h3:f8 F φ x=X f (t9 F x)*j9 F (t9 F x):=by simp[f8,hφ,M2 l x]
  rw[h3]
  linear_combination j9 F (t9 F x)^2*z+m
 obtain ⟨Q,hQ⟩:∃ Q:(ι->Z)->O,∀ x,Q x=∑ V∈S.powerset.erase ∅,U V x*coefIn S V (f8 F φ) x:=⟨_,fun _=>rfl⟩
 have w:∀ x,f8 F φ x=coefIn S ∅ (f8 F φ) x+Q x:=fun x=>by
  rw[hQ,O9 S (f8 F φ) x,<- pn _ _ (empty_mem_powerset S),e5,ml]
 have b:G Q S.card:=by
  have h:∀ V∈S.powerset.erase ∅,G (fun x=>U V x*coefIn S V (f8 F φ) x) S.card:=fun V e=>by
   obtain ⟨g,e⟩:=nN.mp e;have u:=om.mp e;have:=lM u;exact ((i5 V).mul (t V u (ma.mpr g))).mono (by omega)
  exact (G.sum h).congr fun x=>(hQ x).symm
 have hP₀dep:j5 (coefIn S ∅ (f8 F φ)) Sᶜ:=aO S ∅ _;have c0:∀ x,coefIn S S Q x=a:=fun x=>by
  have h:=O8 (S:=S) (V:=S) w x;rw[ei,p3 hP₀dep nt c,nd,e1] at h;exact h.symm
 have D:∀ x,coefIn S ∅ (f8 F φ) x*(2*a) +
   coefIn S S (fun y=>Q y*Q y) x=0:=fun x=>by
  have z:∀ y,(1:O)=coefIn S ∅ (f8 F φ) y*coefIn S ∅ (f8 F φ) y +
    coefIn S ∅ (f8 F φ) y*(2*Q y)+Q y*Q y:=fun y=>by
   have h:=e2 y;rw[w y] at h
   linear_combination -h
  have m:=O8 (S:=S) (V:=S) z x;rw[ei,ei,T0 nt hP₀dep,T0 nt hP₀dep,fl,c0,p3 hP₀dep nt c,p3 (h:=fun _=>(1:O)) (fun _ _ _=>rfl) nt c]
   at m
  linear_combination -m
 have hP₀deg:G (coefIn S ∅ (f8 F φ)) S.card:=by
  have h:=((b.mul b).coefIn S nt).const_mul (-(2*a)⁻¹);rw[show S.card+S.card-S.card=S.card by omega] at h;have m:(2*a)⁻¹*(2*a)=1:=inv_mul_cancel₀ (mC mB C);exact h.congr fun x=>by linear_combination (-(2*a)⁻¹)*D x+coefIn S ∅ (f8 F φ) x*m
 exact (y5 l hφ0 S.card).mpr ((hP₀deg.add b).congr fun x=>(w x).symm)
end
section
section Rename
def dj (e:ι ≃ κ):(ι->Z) ↪ (κ->Z):=⟨fun x k=>x (e.symm k),fun x y h=>funext fun i=>by simpa using congrFun h (e i)⟩
lemma Q0 (e:ι ≃ κ) (x:ι->Z) (k:κ):dj e x k=x (e.symm k):=rfl
lemma iC (e:ι ≃ κ) (φ:(ι->Z)->O):a3 (fun w:κ->Z=>φ (fun j=>w (e j)))=(a3 φ).map (dj e):=by
 ext w;simp only[b4,mF];constructor
 . exact fun b=>⟨fun j=>w (e j),b,funext fun k=>by simp[Q0]⟩
 . rintro ⟨x,a,rfl⟩
   simpa[Q0] using a
lemma kI (e:ι ≃ κ) (φ:(ι->Z)->O):c3 (fun w:κ->Z=>φ (fun j=>w (e j)))=(c3 φ).map e.toEmbedding:=by
 ext k;have a:∀ w:κ->Z,(fun j=>a4 k w (e j))=a4 (e.symm k) (fun j=>w (e j)):=fun w=>by
  funext j;by_cases b:j=e.symm k
  . subst b
    simp[a4]
  . have f:e j≠k:=fun h=>b (by rw[<- h,Equiv.symm_apply_apply])
    simp[a4,lF b,lF f]
 rw[oc,k1,k1];simp only[a];constructor
 . rintro ⟨w,d⟩
   exact ⟨_,d⟩
 . rintro ⟨x,c⟩
   refine ⟨dj e x,?_⟩;simpa[Q0] using c
lemma W6 (e:ι ≃ κ) (S:Y (ι->Z)) (a b:κ):b3 (S.map (dj e)) a b↔b3 S (e.symm a) (e.symm b):=by
 simp only[b3,forall_mem_map,Q0]
lemma aP (e:ι ≃ κ) (S:Y (ι->Z)):(n2 (S.map (dj e))).card=(n2 S).card:=by
 classical
 refine card_nbij' (fun B=>B.map e.symm.toEmbedding) (fun B=>B.map e.toEmbedding) (fun B c=>?_) (fun B c=>?_) (fun B _=>?_) (fun B _=>?_)
 . obtain ⟨a,rfl⟩:=q9.mp (oQ.mp c)
   refine oQ.mpr (q9.mpr ⟨e.symm a,?_⟩);ext b;simp[oc,W6]
 . obtain ⟨a,rfl⟩:=q9.mp (oQ.mp c)
   refine oQ.mpr (q9.mpr ⟨e a,?_⟩);ext b;simp[oc,W6]
 . ext b
   simp[oc]
 . ext b
   simp[oc]
lemma dv (e:ι ≃ κ) (S:Y (ι->Z)):a2 (S.map (dj e))=a2 S:=by
 unfold a2;rw[aP,card_congr e]
lemma C4 (e:ι ≃ κ) (f:(ι->Z)->Z) (i:ι):E (e i) (X (comap e f))=fun w=>E i (X f) (fun j=>w (e j)):=by
 funext w;have a:∀ v:Z,(fun j=>lI w (e i) v (e j)) =lI (fun j=>w (e j)) i v:=fun v =>
  update_comp_eq_of_injective w e.injective i v
 simp only[E,X,comap,a]
end Rename
lemma C5 (e:ι ≃ κ) (f:(ι->Z)->Z) (i:ι) [fT κ] [dE κ]:e8 (comap e f) (e i)=e8 f i:=by
 unfold e8;rw[C4,iC,mu,card_congr e]
lemma l5 (e:ι ≃ κ) (f:(ι->Z)->Z) (i:ι) [fT κ] [dE κ]:(c3 (E (e i) (X (comap e f)))).card=(c3 (E i (X f))).card:=by
 rw[C4,kI,mu]
lemma o2 (e:ι ≃ κ) (f:(ι->Z)->Z) (i:ι) [fT κ] [dE κ]:a2 (a3 (E (e i) (X (comap e f)))) =a2 (a3 (E i (X f))):=by
 rw[C4,iC,dv]
section Extremal
lemma F5 (g:(κ->Z)->Z) {d:ℕ} (c:G (X g) d) (j:κ):∃ z:ℕ,e8 g j*2^(2*d+1)=z:=by
 obtain ⟨z,b⟩:=js (bp g j) ((c.deriv j).mono (by omega:d-1<=d+1)) (vI 1 d)
 rw[show 2*(d+1)-1=2*d+1 by omega] at b;have a:((a3 (E j (X g))).card:O)*2^(2*d+1) =z*2^fc κ:=by
  exact_mod_cast b
 refine ⟨z,?_⟩;rw[e8,div_mul_eq_mul_div,a,mul_div_cancel_right₀ _ e6]
lemma x9 (g:(κ->Z)->Z) {k:ℕ} (c:G (X g) (k+1)) {j:κ} (b:j∈M g):a2 (a3 (E j (X g)))<=k:=by
 obtain ⟨x₀,hx₀⟩:=(a5 g j).mp (mR.mp b);have hne:(a3 (E j (X g))).Nonempty:=⟨x₀,b4.mpr hx₀⟩;have d:G (E j (X g)) k:=by simpa using c.deriv j
 have i:2^fc κ<=2^k*(a3 (E j (X g))).card:=j8 d hx₀
 have h:=g6 hne;have f:=lM (d0 (a3 (E j (X g))));have a:0<(c2 (a3 (E j (X g)))).card:=mj.mpr (hne.mono (d0 _))
 have e:(c2 (a3 (E j (X g)))).card*2^a2 (a3 (E j (X g))) <=(c2 (a3 (E j (X g)))).card*2^k:=by
  rw[h,mS];exact i.trans (vj _ f)
 exact (vn one_lt_two).mp (vr e a)
end Extremal
structure r4 (k:ℕ) where
 n:ℕ
 f:(Fin n->Z)->Z
 i:Fin n
 deg:G (X f) (k+1)
 card_rel:(M f).card=R (k+1)
 irel:i∈M f
 min_infl:∀ {κ:Type} [fT κ] [dE κ] (g:(κ->Z)->Z) (j:κ),G (X g) (k+1)->(M g).card=R (k+1)->j∈M g ->e8 f i<=e8 g j
 min_relDeriv:∀ {κ:Type} [fT κ] [dE κ] (g:(κ->Z)->Z) (j:κ),G (X g) (k+1)->(M g).card=R (k+1)->j∈M g ->e8 g j<=e8 f i -> (c3 (E i (X f))).card<=(c3 (E j (X g))).card
 max_c:∀ {κ:Type} [fT κ] [dE κ] (g:(κ->Z)->Z) (j:κ),G (X g) (k+1)->(M g).card=R (k+1)->j∈M g ->e8 g j<=e8 f i->(c3 (E j (X g))).card<=(c3 (E i (X f))).card ->a2 (a3 (E j (X g)))<=a2 (a3 (E i (X f)))
lemma fX (k:ℕ):QW (r4 k):=by
 classical
 let P₁:ℕ->Prop:=fun m=>∃ (κ:Type) (_:fT κ) (_:dE κ) (g:(κ->Z)->Z) (j:κ),G (X g) (k+1)/\(M g).card=R (k+1) /\j∈M g/\e8 g j*2^(2*(k+1)+1)=m
 have h₁:∃ m,P₁ m:=by
  obtain ⟨n,f,hf,hcard⟩:=eX (k+1);obtain ⟨j,d⟩:(M f).Nonempty:=by
   rw[<- mj,hcard];exact gn (vI 1 k)
  obtain ⟨z,l⟩:=F5 f hf j;exact ⟨z,Fin n,WY,WY,f,j,hf,hcard,d,l⟩
 let P₂:ℕ->Prop:=fun m=>∃ (κ:Type) (_:fT κ) (_:dE κ) (g:(κ->Z)->Z) (j:κ),G (X g) (k+1)/\(M g).card=R (k+1) /\j∈M g/\e8 g j*2^(2*(k+1)+1)=vh h₁ /\(c3 (E j (X g))).card=m
 have h₂:∃ m,P₂ m:=by
  obtain ⟨κ,_,_,g,j,q,hcard,d,l⟩:=vw h₁;exact ⟨_,κ,WY,WY,g,j,q,hcard,d,l,rfl⟩
 let P₃:ℕ->Prop:=fun m=>∃ (κ:Type) (_:fT κ) (_:dE κ) (g:(κ->Z)->Z) (j:κ),G (X g) (k+1)/\(M g).card=R (k+1) /\j∈M g/\e8 g j*2^(2*(k+1)+1)=vh h₁ /\(c3 (E j (X g))).card=vh h₂/\a2 (a3 (E j (X g)))=m
 obtain ⟨m,t⟩:∃ m,P₃ m:=by
  obtain ⟨κ,_,_,g,j,q,hcard,d,l,r⟩:=vw h₂;exact ⟨_,κ,WY,WY,g,j,q,hcard,d,l,r,rfl⟩
 have s:m<=k:=by
  obtain ⟨κ,_,_,g,j,q,-,d,-,-,rfl⟩:=t;exact x9 g q d
 obtain ⟨κ,_,_,g,j,q,hcard,d,l,r,hc⟩:=vs s t;have p:∀ {κ':Type} [fT κ'] [dE κ'] (a:(κ'->Z)->Z) (b:κ'),G (X a) (k+1)->(M a).card=R (k+1)->b∈M a ->e8 g j<=e8 a b:=by
  intro κ' _ _ a b hg' hcard' hj';obtain ⟨u,hz'⟩:=F5 a hg' b;have c:vh h₁<=u:=Nat.find_min' h₁ ⟨κ',WY,WY,a,b,hg',hcard',hj',hz'⟩
  refine le_of_mul_le_mul_right ?_ (by positivity:(0:O)<2^(2*(k+1)+1));rw[l,hz'];exact_mod_cast c
 have hinfl:∀ {κ':Type} [fT κ'] [dE κ'] (a:(κ'->Z)->Z) (b:κ'),G (X a) (k+1)->(M a).card=R (k+1)->b∈M a ->e8 a b<=e8 g j->e8 a b*2^(2*(k+1)+1)=vh h₁:=by
  intro κ' _ _ a b hg' hcard' hj' c;rw[mr c (p a b hg' hcard' hj'),l]
 have hrel:∀ {κ':Type} [fT κ'] [dE κ'] (a:(κ'->Z)->Z) (b:κ'),G (X a) (k+1)->(M a).card=R (k+1)->b∈M a ->e8 a b<=e8 g j->vh h₂<=(c3 (E b (X a))).card:=by
  intro κ' _ _ a b hg' hcard' hj' c;exact Nat.find_min' h₂ ⟨κ',WY,WY,a,b,hg',hcard',hj',hinfl a b hg' hcard' hj' c,rfl⟩
 obtain ⟨e⟩:QW (κ ≃ Fin (fc κ)):=⟨equivFin κ⟩;refine ⟨{
  n:=fc κ
  f:=comap e g
  i:=e j
  deg:=q.comap e
  card_rel:=(y8 e g).trans hcard
  irel:=mR.mpr ((Z9 e g j).mpr (mR.mp d))
  min_infl:=?_
  min_relDeriv:=?_
  max_c:=?_ }⟩
 . intro κ' _ _ a b hg' hcard' hj'
   rw[C5];exact p a b hg' hcard' hj'
 . intro κ' _ _ a b hg' hcard' hj' c
   rw[C5] at c;rw[l5,r];exact hrel a b hg' hcard' hj' c
 . intro κ' _ _ a b hg' hcard' hj' c hle'
   rw[C5] at c;rw[l5,r] at hle';rw[o2,hc];exact vt (x9 a hg' hj')
    ⟨κ',WY,WY,a,b,hg',hcard',hj',hinfl a b hg' hcard' hj' c,mr hle' (hrel a b hg' hcard' hj' c),rfl⟩
namespace r4
variable {k:ℕ} (cfg:r4 k)
def d:Y (Fin cfg.n->Z):=a3 (E cfg.i (X cfg.f))
def deriv1:(Fin cfg.n->Z)->O:=E cfg.i (X cfg.f)
def A:Y (Fin cfg.n->Z):=c2 cfg.d
def c:ℕ:=a2 cfg.d
def s:ℕ:=k-cfg.c
def P:(Fin cfg.n->Z)->O:=f8 cfg.A cfg.deriv1
def h:ℕ:=(c3 cfg.P).card
def r:O:=2^k*e8 cfg.f cfg.i
lemma derivSupp_nonempty:cfg.d.Nonempty:=by
 obtain ⟨x,a⟩:=(a5 cfg.f cfg.i).mp (mR.mp cfg.irel);exact ⟨x,b4.mpr a⟩
lemma isFlat_Aset:k5 cfg.A:=Q4 cfg.derivSupp_nonempty
lemma derivSupp_subset_Aset:cfg.d⊆cfg.A:=d0 _
lemma cval_le:cfg.c<=k:=x9 cfg.f cfg.deg cfg.irel
lemma cval_add_sval:cfg.c+cfg.s=k:=by
 have h:=cfg.cval_le;show cfg.c+(k-cfg.c)=k;omega
end r4
end
section
variable {ι:Type*} [fT ι] [dE ι] {α:Type*}
def c6 (a b:ι) (ε:Z) (φ:(ι->Z)->α):(ι->Z)->α:=fun x=>φ (lI x a (ε*x b))
def a0 (f:(ι->Z)->Z) (a b:ι) (ε:Z):Y ι:=(M (c6 a b ε f) \ M (c6 a b (-ε) f)) \ {a,b}
def W7 (f:(ι->Z)->Z) (a b:ι):Y ι:=(M (c6 a b 1 f)∩M (c6 a b (-1) f)) \ {a,b}
def c1 (a:ι) (V:Y ι) (w:ι ⊕ V->Z):ι->Z:=fun j=>if h:j∈V then w (inr ⟨j,h⟩) else if j=a then -w (inl a) else w (inl j)
def g9 (a b:ι) (ε:Z) (V:Y ι) (φ:(ι->Z)->α) (w:ι ⊕ V->Z):α:=if w (inl a)*w (inl b)=ε then φ (fun j=>w (inl j)) else φ (c1 a V w)
lemma g5 {u v e:Z}:u*v=e↔u=e*v:=by constructor <;> rintro rfl <;> rw[mg,lZ,mm]
lemma p4 {u v e:Z}:u*v≠e↔u=-e*v:=by rw[lW,g5]
lemma k4 (φ:(ι->Z)->α) {a b:ι} {c:Z} {x:ι->Z} (d:x a*x b=c):c6 a b c φ x=φ x:=by
 rw[c6,<- g5.mp d,mz]
lemma j2 (f:(ι->Z)->Z) {a b:ι} (hab:a≠b) (d:Z) {j:ι} (c:j≠a) (e:j≠b):iR (c6 a b d f) j↔∃ x:ι->Z,x a*x b=d/\f (a4 j x)≠f x:=by
 constructor
 . rintro ⟨z,i⟩
   refine ⟨lI z a (d*z b),?_,?_⟩
   . rw[mi,lF hab.symm,mg,lZ,mm]
   . have h:lI (lI z j (-z j)) a (d*lI z j (-z j) b)=a4 j (lI z a (d*z b)):=by
      rw[lF e.symm,a4,lF c,ov c]
     simp only[c6] at i;rwa[h] at i
 . rintro ⟨x,k,hne⟩
   refine ⟨x,?_⟩;have g:a4 j x a*a4 j x b=d:=by rwa[a4,lF c.symm,lF e.symm]
   rw[k4 f k];exact (k4 f g).trans_ne hne
lemma p5 {g:(ι->Z)->Z} {D:Y ι} (c:Disjoint D (M g)) {x y:ι->Z} (b:∀ k∉D,x k=y k):g x=g y:=by
 induction D using oB generalizing x with
 | empty=>exact WZ g (funext fun k=>b k (nf k))
 | insert j D f ih =>
  obtain ⟨d,c⟩:=disjoint_insert_left.mp c;rw[mR,iR,not_exists] at d;have i:g (lI x j (y j))=g y:=by
   refine ih c fun k e=>?_;by_cases a:k=j
   . rw[a,mi]
   . rw[lF a]
     exact b k (by simp[a,e])
  rw[<- i];rcases eq_or_ne (y j) (x j) with h|h
  . rw[h,mz]
  . rw[lW.mp h]
    exact (oI.mp (d x)).symm
lemma d4 (φ:(ι->Z)->α) {a b:ι} {c:Z} {V:Y ι} {w:ι ⊕ V->Z} (h:w (inl a)*w (inl b)=c):g9 a b c V φ w=φ (fun j=>w (inl j)):=lR h
lemma f1 (φ:(ι->Z)->α) {a b:ι} {c:Z} {V:Y ι} {w:ι ⊕ V->Z} (h:w (inl a)*w (inl b)≠c):g9 a b c V φ w=φ (c1 a V w):=lS h
lemma g3 (a:ι) {V:Y ι} (w:ι ⊕ V->Z) {j:ι} (b:j∈V):c1 a V w j=w (inr ⟨j,b⟩):=nX b
lemma k6 {a:ι} {V:Y ι} (b:a∉V) (w:ι ⊕ V->Z):c1 a V w a=-w (inl a):=by
 simp[c1,b]
lemma c4 {a:ι} {V:Y ι} (w:ι ⊕ V->Z) {j:ι} (c:j∉V) (b:j≠a):c1 a V w j=w (inl j):=by
 simp only[c1,nP c,lS b]
lemma g7 {a b:ι} (hab:a≠b) {V:Y ι} (d:a∉V) (c:b∉V) (w:ι ⊕ V->Z):c1 a V w a*c1 a V w b=-(w (inl a)*w (inl b)):=by
 rw[k6 d,c4 w c hab.symm,nc]
lemma F6 {V:Y ι} (w:ι ⊕ V->Z) (j:ι) (v:Z):(fun k=>lI w (inl j) v (inl k)) =lI (fun k=>w (inl k)) j v:=update_comp_eq_of_injective w nm j v
lemma cA {V:Y ι} (w:ι ⊕ V->Z) (j:V) (v:Z):(fun k=>lI w (inr j) v (inl k))=fun k=>w (inl k):=funext fun _=>lF nU _ _
lemma J4 {a b:ι} {V:Y ι} (w:ι ⊕ V->Z) {j:ι} (d:j≠a) (c:j≠b) (v:Z):lI w (inl j) v (inl a)*lI w (inl j) v (inl b) =w (inl a)*w (inl b):=by
 rw[lF (by simpa using d.symm),lF (by simpa using c.symm)]
lemma fY {a b:ι} {V:Y ι} (w:ι ⊕ V->Z) (j:V) (v:Z):lI w (inr j) v (inl a)*lI w (inr j) v (inl b) =w (inl a)*w (inl b):=by
 rw[lF nU,lF nU]
lemma H0 (a:ι) {V:Y ι} (w:ι ⊕ V->Z) {j:ι} (e:j∈V) (v:Z):c1 a V (lI w (inl j) v)=c1 a V w:=by
 funext k;by_cases b:k∈V
 . rw[g3 a _ b,g3 a _ b,lF oS]
 . have hne:∀ l,l∉V->(inl l:ι ⊕ V)≠inl j:=fun l d h=>d (nm h ▸ e)
   simp only[c1,nP b];split_ifs with c
   . rw[lF (hne a (c ▸ b))]
   . rw[lF (hne k b)]
lemma T1 {a:ι} {V:Y ι} (w:ι ⊕ V->Z) {j:ι} (g:j∉V) (f:j≠a) (v:Z):c1 a V (lI w (inl j) v)=lI (c1 a V w) j v:=by
 funext k;by_cases c:k=j
 . rw[c,mi,c4 _ g f,mi]
 . have b:(inl k:ι ⊕ V)≠inl j:=by simpa using c
   rw[lF c];by_cases e:k∈V
   . rw[g3 a _ e,g3 a _ e,lF oS]
   . by_cases d:k=a
     . rw[d] at e b ⊢
       rw[k6 e,k6 e,lF b]
     . rw[c4 _ e d,c4 _ e d,lF b]
lemma ej (a:ι) {V:Y ι} (w:ι ⊕ V->Z) (j:V) (v:Z):c1 a V (lI w (inr j) v)=lI (c1 a V w) j v:=by
 funext k;by_cases c:k=j
 . rw[c,mi,g3 a _ j.2,mi]
 . rw[lF c]
   by_cases b:k∈V
   . have hne:(inr ⟨k,b⟩:ι ⊕ V)≠inr j:=fun h=>c (WZ Subtype.val (inr_injective h))
     rw[g3 a _ b,g3 a _ b,lF hne]
   . by_cases d:k=a
     . rw[d] at b ⊢
       rw[k6 b,k6 b,lF nU]
     . rw[c4 _ b d,c4 _ b d,lF nU]
lemma t1 (φ:(ι->Z)->α) {a b:ι} (f:Z) {V:Y ι} {j:ι} (c:j≠a) (d:j≠b) (e:j∉V) (w:ι ⊕ V->Z) (v:Z):g9 a b f V φ (lI w (inl j) v) =g9 a b f V (fun y=>φ (lI y j v)) w:=by
 simp only[g9,J4 w c d,F6,T1 w e c]
lemma n9 (φ:(ι->Z)->α) {a b:ι} (i:Z) {V:Y ι} (g:a∉V) (f:b∉V) {j:ι} (c:j∈V) (w:ι ⊕ V->Z) (v:Z):g9 a b i V φ (lI w (inl j) v) =if w (inl a)*w (inl b)=i then φ (lI (fun k=>w (inl k)) j v)
   else φ (c1 a V w):=by
 have e:j≠a:=fun h=>g (h ▸ c);have d:j≠b:=fun h=>f (h ▸ c);simp only[g9,J4 w e d,F6,H0 a w c]
lemma F7 (φ:(ι->Z)->α) (a b:ι) (c:Z) {V:Y ι} (w:ι ⊕ V->Z) (j:V) (v:Z):g9 a b c V φ (lI w (inr j) v) =if w (inl a)*w (inl b)=c then φ (fun k=>w (inl k))
   else φ (lI (c1 a V w) j v):=by
 simp only[g9,fY,cA,ej]
lemma eM {a:ι} {V:Y ι} (c:a∉V) (x:ι->Z):c1 a V (Sum.elim (lI x a (-x a)) fun k=>x k)=x:=by
 funext k;by_cases d:k∈V
 . rw[g3 a _ d]
   rfl
 . by_cases b:k=a
   . rw[b,k6 c,nL,mi,mH]
   . rw[c4 _ d b,nL,lF b]
lemma G.comp_of_degLE_chi {κ:Type*} [fT κ] [dE κ] {a:(κ->Z)->O} {k:ℕ} (hψ:G a k) (g:(ι->Z)->κ->Z) (c:∀ S:Y κ,G (fun x=>U S (g x)) S.card):G (fun x=>a (g x)) k:=by
 refine G.congr ?_ (fun x=>(fE a (g x)).symm);refine G.sum fun S _=>?_;by_cases b:N a S=0
 . exact (l1 _).congr fun x=>by rw[b,mn]
 . exact ((c S).mono (not_lt.mp fun h=>b (hψ S h))).const_mul _
lemma gA (i:ι) (S:Y ι):G (fun x=>U S (a4 i x)) S.card:=by
 by_cases a:i∈S
 . exact ((i5 S).const_mul (-1)).congr fun x=>by rw[m0 a];ring
 . exact (i5 S).congr fun x=>(V4 a x).symm
lemma gB (V:Y ι) (z:ι->Z) (S:Y ι):G (fun x=>U S (a8 V z x)) S.card:=(((i5 (S \ V)).const_mul (U (S∩V) z)).congr fun x=>(gk S V z x).symm).mono (lM mG)
lemma P0 (a b:ι) (d:Z) (S:Y ι):G (fun x=>U S (lI x a (d*x b))) S.card:=by
 by_cases c:a∈S
 . have h:=((i5 {b}).mul (i5 (S.erase a))).const_mul (sG d)
   refine (h.congr fun x=>?_).mono ?_
   . rw[E4 c,n3,i3]
     ring
   . rw[mV,ny c]
     have:=mj.mpr ⟨a,c⟩;omega
 . exact (i5 S).congr fun x=>(y6 c x _).symm
def W8 (V:Y ι) (φ:(ι->Z)->O) (x:ι->Z):O:=((2:O)^fc ι)⁻¹*∑ z,φ (a8 V z x)
lemma iZ {φ:(ι->Z)->O} {k:ℕ} (hφ:G φ k) (V:Y ι):G (W8 V φ) k:=(G.sum fun z _=>hφ.comp_of_degLE_chi (a8 V z) (gB V z)).const_mul _
lemma ja (V:Y ι) (φ:(ι->Z)->O) {x y:ι->Z} (a:∀ k∉V,x k=y k):W8 V φ x=W8 V φ y:=by
 unfold W8;congr 1;refine lH rfl fun z _=>WZ φ (funext fun k=>?_);unfold a8;split_ifs with b
 . rfl
 . exact a k b
lemma gC (V:Y ι) (φ:(ι->Z)->O) {x:ι->Z} (a:∀ z,φ (a8 V z x)=φ x):W8 V φ x=φ x:=by
 rw[W8,lH rfl fun z _=>a z,mb,mv,m8,lX];push_cast;field_simp
def f2 (V:Y ι):ι ↪ ι ⊕ V where
 toFun j:=if h:j∈V then inr ⟨j,h⟩ else inl j
 inj' j k hjk:=by by_cases hj:j∈V <;> by_cases hk:k∈V <;> simp_all
lemma w1 (V:Y ι) (j:ι):f2 V j=if h:j∈V then inr ⟨j,h⟩ else inl j:=rfl
lemma M4 {a:ι} {V:Y ι} (c:a∉V) (w:ι ⊕ V->Z):c1 a V w=a4 a (fun j=>w (f2 V j)):=by
 funext k;by_cases b:k=a
 . rw[b,k6 c,a4,mi,w1,nP c]
 . rw[a4,lF b,w1]
   by_cases d:k∈V
   . rw[g3 a w d,nX d]
   . rw[c4 w d b,nP d]
lemma x5 (a b:ι) (c:Z) (V:Y ι) (f:(ι->Z)->Z):X (g9 a b c V f)=g9 a b c V (X f):=by
 funext w;simp only[X,g9];split_ifs <;> rfl
lemma fm (f:(ι->Z)->Z) {d:ℕ} (hf:G (X f) d) {a b:ι} (hab:a≠b) (e:Z) {V:Y ι} (g:a∉V) (m:b∉V) (v:Disjoint V (M (c6 a b (-e) f))):G (X (g9 a b e V f)) d:=by
 have s:=iZ hf V;have r:G (fun x=>X f x-W8 V (X f) x) d:= (hf.add (s.const_mul (-1))).congr fun x=>by ring
 have c:∀ x:ι->Z,x a*x b≠e->W8 V (X f) x=X f x:=by
  intro x p;have l:x a*x b=-e:=lW.mp p;refine gC V _ fun z=>?_;have u:a8 V z x a*a8 V z x b=-e:=by simpa only [a8,lS g,lS m] using l
  simp only[X];rw[<- k4 f u,<- k4 f l];exact WZ sG (p5 v fun k q=>lS q)
 have B:G (fun w:ι ⊕ V->Z =>
   W8 V (X f) (lI (fun j=>w (inl j)) a (e*w (inl b)))) d:= (s.comp_of_degLE_chi (fun x=>lI x a (e*x b)) (P0 a b e)).comp_embedding QX
 have A:G (fun w:ι ⊕ V->Z=>X f (fun j=>w (inl j)) -
   W8 V (X f) (fun j=>w (inl j))) d:=r.comp_embedding QX
 have y:G (fun w:ι ⊕ V->Z =>
   X f (c1 a V w)-W8 V (X f) (c1 a V w)) d:= ((r.comp_of_degLE_chi (a4 a) (gA a)).comp_embedding (f2 V)).congr
   fun w=>by simp only[M4 g]
 refine ((B.add A).add y).congr fun w=>?_;rw[x5];by_cases h:w (inl a)*w (inl b)=e
 . have p:lI (fun j=>w (inl j)) a (e*w (inl b)) =fun j=>w (inl j):=by
    rw[<- g5.mp h];exact mz _ _
   have t:c1 a V w a*c1 a V w b≠e:=by
    rw[g7 hab g m,h];exact c9 e
   rw[d4 _ h,p,c (c1 a V w) t];ring
 . have n:∀ k∉V,lI (fun j=>w (inl j)) a (e*w (inl b)) k =c1 a V w k:=by
    intro k q;by_cases i:k=a
    . rw[i,mi,k6 g,p4.mp h,nc,mH]
    . rw[lF i,c4 w q i]
   rw[f1 _ h,c (fun j=>w (inl j)) h,ja V _ n];ring
lemma t2 (f:(ι->Z)->Z) {a b:ι} (hab:a≠b) (e:Z) {V:Y ι} (l:a∉V) (k:b∉V) {j:ι} (d:j≠a) (g:j≠b):inl j∈M (g9 a b e V f)↔j∈M (c6 a b e f):=by
 rw[mR,mR,j2 f hab e d g];constructor
 . rintro ⟨w,c⟩
   by_cases i:j∈V
   . rw[n9 f e l k i] at c
     by_cases h:w (inl a)*w (inl b)=e
     . rw[lR h,d4 f h] at c
       exact ⟨_,h,c⟩
     . rw[lS h,f1 f h] at c
       exact absurd rfl c
   . rw[t1 f e d g i] at c
     by_cases h:w (inl a)*w (inl b)=e
     . rw[d4 _ h,d4 _ h] at c
       exact ⟨_,h,c⟩
     . rw[f1 _ h,f1 _ h] at c
       refine ⟨c1 a V w,?_,?_⟩
       . rw[g7 hab l k,lW.mp h,mH]
       . rwa[a4,c4 w i d]
 . rintro ⟨x,m,hne⟩
   refine ⟨Sum.elim x fun _=>1,?_⟩;have c:(Sum.elim x fun _=>1:ι ⊕ V->Z) (inl a) * (Sum.elim x fun _=>1:ι ⊕ V->Z) (inl b)=e:=m
   rw[d4 f ((J4 _ d g _).trans c),d4 f c,F6]
   exact hne
lemma aw (f:(ι->Z)->Z) {a b:ι} (hab:a≠b) (e:Z) {V:Y ι} (d:a∉V) (g:b∉V) (j:V):inr j∈M (g9 a b e V f)↔(j:ι)∈M (c6 a b e f):=by
 have l:(j:ι)≠a:=fun h=>d (h ▸ j.2);have i:(j:ι)≠b:=fun h=>g (h ▸ j.2);rw[mR,mR,j2 f hab e l i];constructor
 . rintro ⟨w,c⟩
   rw[F7] at c;by_cases h:w (inl a)*w (inl b)=e
   . rw[lR h,d4 f h] at c
     exact absurd rfl c
   . rw[lS h,f1 f h] at c
     refine ⟨c1 a V w,?_,?_⟩
     . rw[g7 hab d g,lW.mp h,mH]
     . rwa[a4,g3 a w j.2]
 . rintro ⟨x,m,hne⟩
   refine ⟨Sum.elim (lI x a (-x a)) fun k=>x k,?_⟩;have c:(Sum.elim (lI x a (-x a)) fun k=>x k:ι ⊕ V->Z) (inl a) * (Sum.elim (lI x a (-x a)) fun k=>x k:ι ⊕ V->Z) (inl b)≠e:=by
    rw[nL,nL,mi,lF hab.symm,nc,m]
    exact c9 e
   rw[F7,lS c,f1 f c,eM d];exact hne
lemma cB (f:(ι->Z)->Z) {a b:ι} (hab:a≠b) (e:Z) {V:Y ι} (l:a∉V) (i:b∉V) (y:(V∩M (c6 a b e f)).Nonempty):inl a∈M (g9 a b e V f)/\inl b∈M (g9 a b e V f):=by
 obtain ⟨j,m⟩:=y;rw[ms] at m;have q:j≠a:=fun h=>l (h ▸ m.1);have p:j≠b:=fun h=>i (h ▸ m.1);obtain ⟨x,s,hne⟩:=(j2 f hab e q p).mp (mR.mp m.2);obtain ⟨w,rfl⟩:∃ w:ι ⊕ V->Z,(fun k=>w (inl k))=x:=⟨Sum.elim x fun _=>1,rfl⟩
 have n:∀ c,(c=a\/c=b)->inl c∈M (g9 a b e V f):=by
  intro c hc;have r:(inl c:ι ⊕ V)≠inl j:=by
   rcases hc with rfl|rfl
   . simpa using q.symm
   . simpa using p.symm
  have g:∀ u:ι ⊕ V->Z,lI u (inl c) (-u (inl c)) (inl a) *
     lI u (inl c) (-u (inl c)) (inl b) =-(u (inl a)*u (inl b)):=by
   intro u;rcases hc with rfl|rfl
   . rw[mi,lF (by simpa using hab.symm),nc]
   . rw[mi,lF (by simpa using hab),pk]
  rw[mR];by_contra d;simp only[iR,not_exists,oI] at d;have hs₁:lI w (inl c) (-w (inl c)) (inl a) *
    lI w (inl c) (-w (inl c)) (inl b)≠e:=by
   rw[g,s];exact c9 e
  have v:=d w;rw[f1 f hs₁,d4 f s] at v;have t:=d (lI w (inl j) (-w (inl j)));rw[n9 f e l i m.1,lR s,lF r,ov r.symm,n9 f e l i m.1,lS hs₁,v] at t
  exact hne t.symm
 exact ⟨n a (Or.inl rfl),n b (Or.inr rfl)⟩
lemma Q7 (f:(ι->Z)->Z) {a b:ι} (hab:a≠b):(M f).card <=2+(W7 f a b).card+(a0 f a b 1).card+(a0 f a b (-1)).card:=by
 have d:M f⊆({a,b}∪W7 f a b)∪a0 f a b 1∪a0 f a b (-1):=by
  intro j i;by_cases c:j=a\/j=b
  . simp only[na,mc,lN]
    tauto
  push Not at c;obtain ⟨x,g⟩:=mR.mp i;have i7:∀ e:Z,x a*x b=e->j∈M (c6 a b e f):=fun e hε =>
   mR.mpr ((j2 f hab e c.1 c.2).mpr ⟨x,hε,g⟩)
  have k:j∈M (c6 a b 1 f)\/j∈M (c6 a b (-1) f):=by
   rcases lQ (x a*x b) with h|h
   . exact Or.inl (i7 1 h)
   . exact Or.inr (i7 (-1) h)
  simp only[W7,a0,mH,na,lJ,ms,mc,lN]
  tauto
 calc (M f).card <= (({a,b}∪W7 f a b)∪a0 f a b 1∪a0 f a b (-1)).card:=lM d
  _ <= ({a,b}∪W7 f a b∪a0 f a b 1).card+(a0 f a b (-1)).card:=mD _ _
  _ <= ({a,b}∪W7 f a b).card+(a0 f a b 1).card+(a0 f a b (-1)).card:= by
       gcongr;exact mD _ _
  _ <= ({a,b}:Y ι).card+(W7 f a b).card+(a0 f a b 1).card + (a0 f a b (-1)).card:= by
       gcongr;exact mD _ _
  _ <= 2+(W7 f a b).card+(a0 f a b 1).card+(a0 f a b (-1)).card:= by
       gcongr;exact card_le_two
lemma b6 (f:(ι->Z)->Z) (a b:ι) (c:Z):a∉a0 f a b c:=by simp[a0]
lemma b5 (f:(ι->Z)->Z) (a b:ι) (c:Z):b∉a0 f a b c:=by simp[a0]
lemma I0 (f:(ι->Z)->Z) (a b:ι) (c:Z):a0 f a b c⊆M (c6 a b c f):=fun j d=>by
 simp only[a0,lJ] at d;exact d.1.1
lemma s0 (f:(ι->Z)->Z) (a b:ι) (c:Z):Disjoint (a0 f a b c) (M (c6 a b (-c) f)):=by
 rw[lL];intro j d;simp only[a0,lJ] at d;exact d.1.2
lemma bL (f:(ι->Z)->Z) {a b:ι} (hab:a≠b) (c:Z) (hne:(a0 f a b c).Nonempty):(M (g9 a b c (a0 f a b c) f)).card =2+(W7 f a b).card+2*(a0 f a b c).card:=by
 have m:=b6 f a b c;have l:=b5 f a b c;have e:=I0 f a b c;have g:=cB f hab c m l (by rwa[inter_eq_left.mpr e]);have hrel:M (g9 a b c (a0 f a b c) f) =(insert a (insert b (M (c6 a b c f) \ {a,b}))).disjSum univ:=by
  ext i;rcases i with k|k
  . rw[pb]
    by_cases j:k=a
    . rw[j]
      simp[g.1]
    by_cases h:k=b
    . rw[h]
      simp[g.2]
    rw[t2 f hab c m l j h];simp[j,h]
  . rw[pa,aw f hab c m l]
    simp[e k.2]
 have d:(M (c6 a b c f) \ {a,b}).card =(W7 f a b).card+(a0 f a b c).card:=by
  rw[<- card_inter_add_card_sdiff (M (c6 a b c f) \ {a,b}) (M (c6 a b (-c) f))]
  congr 2
  . ext k
    rcases lQ c with rfl|rfl <;>
     simp only[W7,mH,ms,lJ] <;> tauto
  . ext k
    simp only[a0,lJ];tauto
 rw[hrel,card_disjSum,mv,nr,lP,lP,d]
 . ring
 . simp
 . simp[hab]
lemma cC (f:(ι->Z)->Z) {d:ℕ} (hf:B4 d f) {a b:ι} (hab:a≠b) (c:Z):(a0 f a b c).card<=(a0 f a b (-c)).card:=by
 rcases (a0 f a b c).eq_empty_or_nonempty with h|hne
 . simp[h]
 have g:=cR _ (fm f hf.1 hab c (b6 f a b c) (b5 f a b c) (s0 f a b c))
 rw[bL f hab c hne] at g;have e:=Q7 f hab;rw[hf.2] at e;rcases lQ c with rfl|rfl
 . omega
 . rw[mH]
   omega
lemma M5 (f:(ι->Z)->Z) {d:ℕ} (hf:B4 d f) {a b:ι} (hab:a≠b):(a0 f a b 1).card=(a0 f a b (-1)).card:=mr (cC f hf hab 1) (by simpa using cC f hf hab (-1))
lemma fn (f:(ι->Z)->Z) {d:ℕ} (hf:B4 d f) {a b:ι} (hab:a≠b) (c:Z) (hne:(a0 f a b c).Nonempty):B4 d (g9 a b c (a0 f a b c) f):=by
 have hdeg:=fm f hf.1 hab c (b6 f a b c) (b5 f a b c) (s0 f a b c)
 refine ⟨hdeg,mr (cR _ hdeg) ?_⟩;rw[bL f hab c hne,<- hf.2];have g:=Q7 f hab;have e:=M5 f hf hab;rcases lQ c with rfl|rfl <;> omega
lemma G5 (φ:(ι->Z)->O) {a b:ι} (hab:a≠b) (d:Z) {T:Y ι} (g:a∉T) (f:b∉T):(2:O)/2^fc ι*∑ x∈univ.filter (fun x:ι->Z=>x a*x b=d),φ x*U T x=N φ T+sG d*N φ (insert a (insert b T)):=by
 have c:∀ x:ι->Z,U (insert a (insert b T)) x=sG (x a)*sG (x b)*U T x:=by
  intro x;rw[U,nn (by simp[hab,g]),nn f,<- mg];rfl
 have e:∀ x:ι->Z,(if x a*x b=d then φ x*U T x else 0) =(φ x*U T x+sG d*(φ x*U (insert a (insert b T)) x))/2:=by
  intro x;have j:=m6 (x a);have i:=m6 (x b);rw[c];split_ifs with h
  . rw[<- h,n3]
    linear_combination (-(φ x*U T x)/2*sG (x b)^2)*j + (-(φ x*U T x)/2)*i
  . rw[m7 h,n3]
    linear_combination (φ x*U T x/2*sG (x b)^2)*j+(φ x*U T x/2)*i
 rw[my,lH rfl fun x _=>e x,<- oH,lO,<- lV,j7,j7]
 field_simp
lemma D0 (V:Y ι) (v7:(ι->Z)->O):∑ w:ι ⊕ V->Z,v7 (fun j=>w (inl j))=2^V.card*∑ x,v7 x:=by
 rw[<- (Equiv.sumArrowEquivProdArrow ι V Z).symm.sum_comp,nO];simp only[Equiv.sumArrowEquivProdArrow_symm_apply_inl,mb,mv,oM,no,nr,lX,<- lV]
 push_cast;ring
def jb (a:ι) (V:Y ι) (w:ι ⊕ V->Z):ι ⊕ V->Z:=Sum.elim (c1 a V w) fun j:V=>w (inl (j:ι))
lemma ek {a:ι} {V:Y ι} (c:a∉V):Involutive (jb a V):=by
 intro w;funext i;rcases i with k|k
 . simp only[jb,nL]
   by_cases d:k∈V
   . rw[g3 a _ d]
     rfl
   . by_cases b:k=a
     . rw[b,k6 c,nL,k6 c,mH]
     . rw[c4 _ d b,nL,c4 _ d b]
 . simp only[jb,elim_inr]
   exact g3 a w k.2
lemma W9 {a b:ι} (hab:a≠b) {V:Y ι} (c:a∉V) (d:b∉V) (H:Z->(ι->Z)->O):∑ w:ι ⊕ V->Z,H (w (inl a)*w (inl b)) (c1 a V w) =∑ w:ι ⊕ V->Z,H (-(w (inl a)*w (inl b))) (fun j=>w (inl j)):=by
 refine sum_equiv ((ek c).toPerm _) _ _ fun w=>?_;show _=H (-(c1 a V w a*c1 a V w b)) (c1 a V w);rw[g7 hab c d,mH]
lemma bM (φ:(ι->Z)->O) (a b:ι) (d:Z) (V:Y ι) (T:Y ι):∑ w,g9 a b d V φ w*U (T.map QX) w =2^V.card*∑ x:ι->Z,(if x a*x b=d then φ x*U T x else 0) +
   ∑ w:ι ⊕ V->Z,(if w (inl a)*w (inl b)=d then 0
    else φ (c1 a V w)*U T (fun j=>w (inl j))):=by
 have c:∀ w:ι ⊕ V->Z,g9 a b d V φ w*U (T.map QX) w =(if w (inl a)*w (inl b)=d then
    φ (fun j=>w (inl j))*U T (fun j=>w (inl j)) else 0) + (if w (inl a)*w (inl b)=d then 0
    else φ (c1 a V w)*U T (fun j=>w (inl j))):=by
  intro w;have e:U (T.map QX) w=U T (fun j=>w (inl j)):=(l2 _ T w).symm
  rw[e];by_cases h:w (inl a)*w (inl b)=d
  . rw[d4 φ h,lR h,lR h,nj]
  . rw[f1 φ h,lS h,lS h,nd]
 rw[lH rfl fun w _=>c w,lO,<-D0 V fun x=>if x a*x b=d then φ x*U T x else 0]
lemma o8 (φ:(ι->Z)->O) {a b:ι} (hab:a≠b) (c:Z) {V:Y ι} (l:a∉V) (i:b∉V) {T:Y ι} (f:a∉T) (m:b∉T) (n:Disjoint T V):N (g9 a b c V φ) (T.map QX) =N φ T+sG c*N φ (insert a (insert b T)):=by
 have e:∀ w:ι ⊕ V->Z,U T (fun j=>w (inl j))=U T (c1 a V w):=by
  intro w;refine mq rfl fun k p=>?_;have g:k≠a:=fun h=>f (h ▸ p);rw[c4 w (lL.mp n p) g]
 have d:∑ w:ι ⊕ V->Z,(if w (inl a)*w (inl b)=c then 0
    else φ (c1 a V w)*U T (fun j=>w (inl j))) =2^V.card*∑ x:ι->Z,(if x a*x b=c then φ x*U T x else 0):=by
  calc ∑ w:ι ⊕ V->Z,(if w (inl a)*w (inl b)=c then 0
     else φ (c1 a V w)*U T (fun j=>w (inl j)))
   = ∑ w:ι ⊕ V->Z,(fun s y=>if s=c then (0:O) else φ y*U T y) (w (inl a)*w (inl b)) (c1 a V w):=lH rfl fun w _=>by rw[e]
   _ = ∑ w:ι ⊕ V->Z,(fun s y=>if s=c then (0:O) else φ y*U T y) (-(w (inl a)*w (inl b))) (fun j=>w (inl j)):=W9 hab l i fun s y=>if s=c then (0:O) else φ y*U T y
   _ = ∑ w:ι ⊕ V->Z,(fun x=>if x a*x b=c then φ x*U T x else 0) (fun j=>w (inl j)):= by
        refine lH rfl fun w _=>?_;by_cases h:w (inl a)*w (inl b)=c
        . simp[h]
        . simp[lW.mp h]
   _ = 2^V.card*∑ x:ι->Z,(if x a*x b=c then φ x*U T x else 0):=D0 V fun x=>if x a*x b=c then φ x*U T x else 0
 rw[<- G5 φ hab c f m,N,bM,d,my,pf,nr]
 field_simp;ring
lemma p6 (φ:(ι->Z)->O) {a b:ι} (hab:a≠b) (e:Z) {V:Y ι} (m:a∉V) (l:b∉V) {T:Y ι} (p:a∉T) (n:b∉T) (q:¬ Disjoint T V):N (g9 a b e V φ) (T.map QX) =(N φ T+sG e*N φ (insert a (insert b T)))/2:=by
 obtain ⟨j,i,d⟩:=mN.mp q;have g:j≠a:=fun h=>m (h ▸ d);have f:j≠b:=fun h=>l (h ▸ d);have c:∑ w:ι ⊕ V->Z,(if w (inl a)*w (inl b)=e then 0
   else φ (c1 a V w)*U T (fun k=>w (inl k)))=0:=by
  refine i9 (inl j) _ fun w=>?_;have r:a4 (inl j) w (inl a)*a4 (inl j) w (inl b) =w (inl a)*w (inl b):=J4 w g f _
  have s:c1 a V (a4 (inl j) w)=c1 a V w:=H0 a w d _
  have hc:U T (fun k=>a4 (inl j) w (inl k)) =-U T (fun k=>w (inl k)):=by
   rw[show (fun k=>a4 (inl j) w (inl k))=a4 j (fun k=>w (inl k)) from
    F6 w j _,m0 i]
  simp only[r,s,hc];split_ifs <;> ring
 rw[<- G5 φ hab e p n,N,bM,c,nj,my,pf,nr]
 field_simp;ring
lemma z7 (φ:(ι->Z)->O) {a b:ι} (f:Z) (V:Y ι) {j:ι} (d:j≠a) (c:j≠b) (e:j∉V):E (inl j) (g9 a b f V φ)=g9 a b f V (E j φ):=by
 funext w;rw[E,t1 φ f d c e,t1 φ f d c e];unfold g9 E;split_ifs <;> rfl
lemma ae (φ:(ι->Z)->O) {a b:ι} (f:Z) {V:Y ι} (e:a∉V) (d:b∉V) {j:ι} (c:j∈V) (w:ι ⊕ V->Z):E (inl j) (g9 a b f V φ) w =if w (inl a)*w (inl b)=f then E j φ (fun l=>w (inl l)) else 0:=by
 rw[E,n9 φ f e d c,n9 φ f e d c];split_ifs
 . rfl
 . ring
lemma ie (φ:(ι->Z)->O) {a b:ι} (c:Z) {V:Y ι} (e:a∉V) (d:b∉V) (j:V) (w:ι ⊕ V->Z):E (inr j) (g9 a b c V φ) w =if w (inl a)*w (inl b)=c then 0 else E (j:ι) φ (c1 a V w):=by
 rw[E,F7,F7];split_ifs
 . ring
 . rfl
end
section
namespace PartitionBound
open Module Submodule
section Field
variable (K:Type*) {V:Type*} [Field K] [AddCommGroup V] [Module K V]
def o9 (A:Set V):Submodule K (Dual K V) where
 carrier:={ℓ | ∀ x∈A,∀ y∈A,ℓ x=ℓ y}
 add_mem' {ℓ ℓ'} h h' x hx y hy:=by simp[h x hx y hy,h' x hx y hy]
 zero_mem':=by simp
 smul_mem' c ℓ h x hx y hy:=by simp[h x hx y hy]
def cD (A:Set V):Prop:=∀ a∈A,∀ v,(∀ ℓ∈o9 K A,ℓ v=ℓ a)->v∈A
variable {K}
def af (L:Submodule K (Dual K V)) (S:Set V):Prop:=∀ v w,(∀ ℓ∈L,ℓ v=ℓ w)->v∈S->w∈S
lemma cE {A B:Set V} (h:A⊆B):o9 K B<=o9 K A:=fun _ hℓ x b y a=>hℓ x (h b) y (h a)
lemma cD.mem_of_apply_eq {A:Set V} (c:cD K A) {L:Submodule K (Dual K V)} (hL:o9 K A<=L) {v w:V} (a:∀ ℓ∈L,ℓ v=ℓ w) (b:w∈A):v∈A:=c w b v fun ℓ hℓ=>a ℓ (hL hℓ)
lemma Z2 [FiniteDimensional K V] {L:Submodule K (Dual K V)} {β:Dual K V} (hβ:β∉L) {S:Set V} (e:S.Nonempty) (hL:af L S) (c:K):∃ v∈S,β v=c:=by
 obtain ⟨u,b,hβu⟩:∃ u,(∀ ℓ∈L,ℓ u=0)/\β u≠0:=by
  by_contra! h;apply hβ;rw[<- Subspace.dualCoannihilator_dualAnnihilator_eq (W:=L)];exact (mem_dualAnnihilator _).2 fun w a=>h w ((mem_dualCoannihilator _).1 a)
 obtain ⟨s,d⟩:=e;refine ⟨s+((c - β s)/β u) • u,hL s _ (fun ℓ hℓ=>?_) d,?_⟩
 . simp[b ℓ hℓ]
 . simp[hβu]
lemma bt [FiniteDimensional K V] {κ:Type*} (J:Y κ) (A:κ->Set V) (L:Submodule K (Dual K V)) (S:Set V) (hS:S.Nonempty) (hL:af L S) (hA:∀ j∈J,(A j).Nonempty/\cD K (A j)) (g:∀ i∈J,∀ j∈J,i≠j->Disjoint (A i) (A j)) (e:∀ v,v∈S↔∃ j∈J,v∈A j):finrank K ↥(L ⊔ J.sup fun j=>o9 K (A j))+1<=finrank K L+#J:=by
 classical
 obtain ⟨n,hn⟩:∃ n,#J=n:=⟨_,rfl⟩;rw[hn];induction n using vi generalizing J A L S with
 | _ n ih =>
  by_cases W:∀ j∈J,o9 K (A j)<=L
  . rw[sup_eq_left.2 (Finset.sup_le W)]
    obtain ⟨s,hs⟩:=hS;obtain ⟨j,b,-⟩:=(e s).1 hs;have:=mj.2 ⟨j,b⟩;omega
  push Not at W;obtain ⟨j₀,hj₀,hj₀L⟩:=W;obtain ⟨β,hβ,hβL⟩:∃ β∈o9 K (A j₀),β∉L:=by by_contra h;push Not at h;exact hj₀L fun β hβ=>h β hβ
  obtain ⟨a₀,ha₀⟩:=(hA j₀ hj₀).1;set c:=β a₀+1 with hc;set z:=L ⊔ K ∙ β;set q:κ->Set V:=fun j=>{v | v∈A j/\β v=c};set m:=J.filter fun j=>(q j).Nonempty with hJ';set v1:=z ⊔ m.sup fun j=>o9 K (q j);set l:=J.filter fun j=>¬ (q j).Nonempty;have hβz:β∈z:=mem_sup_right (mem_span_singleton_self β);have u:L<=z:=le_sup_left;have H:z<=v1:=le_sup_left;have p:∀ j,q j⊆A j:=fun j v k=>k.1;have P:∀ j∈m,o9 K (A j)<=v1:=fun j b => (cE (p j)).trans ((le_sup (f:=fun j=>o9 K (q j)) b).trans le_sup_right)
  have hj₀J':¬ (q j₀).Nonempty:=by
   rintro ⟨v,k,hβv⟩;have h:=(hβ v k a₀ ha₀).symm.trans hβv;simp[hc] at h
  have e2:{v | v∈S/\β v=c}.Nonempty:=Z2 hβL hS hL c;have T:af z {v | v∈S/\β v=c}:=fun v w r k =>
   ⟨hL v w (fun ℓ hℓ=>r ℓ (u hℓ)) k.1,(r β hβz).symm.trans k.2⟩
  have F:∀ j∈m,(q j).Nonempty/\cD K (q j):=by
   intro j b;rw[hJ',lE] at b;refine ⟨b.2,fun a ha v k =>
    ⟨(hA j b.1).2 a ha.1 v fun ℓ hℓ=>k ℓ (cE (p j) hℓ),?_⟩⟩
   have hβj:β∈o9 K (q j):=fun x hx y hy=>hx.2.trans hy.2.symm;exact (k β hβj).trans ha.2
  have C:∀ i∈m,∀ j∈m,i≠j->Disjoint (q i) (q j):=fun i hi j b h5 => (g i (lE.1 hi).1 j (lE.1 b).1 h5).mono (p i) (p j)
  have b1:∀ v,v∈{v | v∈S/\β v=c}↔∃ j∈m,v∈q j:=by
   intro v;constructor
   . rintro ⟨k,hβv⟩
     obtain ⟨j,b,d⟩:=(e v).1 k;exact ⟨j,lE.2 ⟨b,v,d,hβv⟩,d,hβv⟩
   . rintro ⟨j,b,d,hβv⟩
     exact ⟨(e v).2 ⟨j,(lE.1 b).1,d⟩,hβv⟩
  have hcard:#m+#l=n:=hn ▸ mQ _;have e4:0<#m:=by
   obtain ⟨v,k,hβv⟩:=e2;obtain ⟨j,b,d⟩:=(e v).1 k;exact mj.2 ⟨j,lE.2 ⟨b,v,d,hβv⟩⟩
  have b2:#m<n:=hn ▸ px (filter_ssubset.2 ⟨j₀,hj₀,hj₀J'⟩);have h1:finrank K v1+1<=finrank K z+#m:=ih #m b2 m q z _ e2 T F C b1 rfl
  have h2:finrank K z<=finrank K L+1:=by
   have hβ0:β≠0:=fun h=>hβL (h ▸ L.zero_mem)
   calc finrank K z<=finrank K L+finrank K (K ∙ β):=finrank_add_le_finrank_add_finrank _ _
    _ = finrank K L+1:=by rw[finrank_span_singleton hβ0]
  have e1:{v | v∈S/\∀ j∈m,v∉A j}.Nonempty:=by
   refine ⟨a₀,(e a₀).2 ⟨j₀,hj₀,ha₀⟩,fun j b ha=>?_⟩;have hne:j₀≠j:=by
    rintro rfl;exact hj₀J' (lE.1 b).2
   exact Set.disjoint_left.1 (g j₀ hj₀ j (lE.1 b).1 hne) ha₀ ha
  have B:af v1 {v | v∈S/\∀ j∈m,v∉A j}:=by
   rintro v w r ⟨k,Q⟩;refine ⟨hL v w (fun ℓ hℓ=>r ℓ (H (u hℓ))) k,fun j b hw=>Q j b ?_⟩;exact (hA j (lE.1 b).1).2.mem_of_apply_eq (P j b) r hw
  have e3:∀ j∈l,(A j).Nonempty/\cD K (A j):=fun j b =>
   hA j (lE.1 b).1
  have t:∀ i∈l,∀ j∈l,i≠j->Disjoint (A i) (A j):=fun i hi j b =>
   g i (lE.1 hi).1 j (lE.1 b).1
  have D:∀ v,v∈{v | v∈S/\∀ j∈m,v∉A j}↔∃ j∈l,v∈A j:=by
   intro v;constructor
   . rintro ⟨k,Q⟩
     obtain ⟨j,b,d⟩:=(e v).1 k;exact ⟨j,lE.2 ⟨b,fun hne=>Q j (lE.2 ⟨b,hne⟩) d⟩,d⟩
   . rintro ⟨j,b,d⟩
     refine ⟨(e v).2 ⟨j,(lE.1 b).1,d⟩,fun i hi h0=>?_⟩;have hne:i≠j:=by
      rintro rfl;exact (lE.1 b).2 (lE.1 hi).2
     exact Set.disjoint_left.1 (g i (lE.1 hi).1 j (lE.1 b).1 hne) h0 d
  have h3:=ih #l (by omega) l A v1 _ e1 B e3 t D rfl;have h4:finrank K ↥(L ⊔ J.sup fun j=>o9 K (A j)) <=finrank K ↥(v1 ⊔ l.sup fun j=>o9 K (A j)):=by
   apply Submodule.finrank_mono;refine _root_.sup_le (u.trans (H.trans le_sup_left)) (Finset.sup_le fun j b=>?_);by_cases c0:(q j).Nonempty
   . exact (P j (lE.2 ⟨b,c0⟩)).trans le_sup_left
   . exact (le_sup (f:=fun j=>o9 K (A j)) (lE.2 ⟨b,c0⟩)).trans
      le_sup_right
  omega
lemma aQ {ι:Type*} [fT ι] [dE ι] (W:Submodule K (Dual K (ι->K))) (v0:Y ι) (m:∀ a∈v0,∃ b,b≠a/\((LinearMap.proj a:Dual K (ι->K))-LinearMap.proj b)∈W):#v0<=2*finrank K W:=by
 classical
 let s:Setoid ι:= {
   r:=fun a b=>((LinearMap.proj a:Dual K (ι->K))-LinearMap.proj b)∈W
   iseqv:=⟨fun a=>by simp,fun h=>by simpa using W.neg_mem h,fun h h'=>by simpa using W.add_mem h h'⟩ }
 let r:ι->ι:=fun a=>(Quotient.mk s a).out;have i (a:ι):s (r a) a:=Quotient.mk_out a;have hr' {a b:ι} (h:s a b):r a=r b:=WZ Quotient.out (Quotient.sound h);set v5:=univ.filter fun a=>r a≠a;have d:LinearIndependent K
   fun a:v5=>((LinearMap.proj a.1:Dual K (ι->K))-LinearMap.proj (r a.1)):=by
  rw[Fintype.linearIndependent_iff];intro g j a;have hne:∀ b:v5,r b.1≠a.1:=by
   intro b k;have:=(lE.1 a.2).2;rw[<- k,hr' (i b.1)] at this;exact this rfl
  have h:=LinearMap.congr_fun j (Pi.single a.1 1);simpa[Pi.single_apply,hne] using h
 have p:#v5<=finrank K W:=by
  rw[<- nr v5,<- finrank_span_eq_card d];apply Submodule.finrank_mono;rw[Submodule.span_le]
  rintro _ ⟨a,rfl⟩;simpa using W.neg_mem (i a.1)
 have n:v0⊆v5∪v5.image r:=by
  intro a l;by_cases h:r a=a
  . obtain ⟨b,e,hab⟩:=m a l
    have c:r b=a:=(hr' hab).symm.trans h;refine mX _ (WW.2 ⟨b,lE.2 ⟨lK _,?_⟩,c⟩);rw[c];exact e.symm
  . exact mU _ (lE.2 ⟨lK _,h⟩)
 calc #v0<=#(v5∪v5.image r):=lM n
  _ <= #v5+#(v5.image r):=mD _ _
  _ <= #v5+#v5:=Nat.add_le_add_left (oL (s:=v5) (f:=r)) _
  _ <= 2*finrank K W:=by omega
end Field
def fo (z:ZMod 2):Z:=if z=0 then 1 else -1
lemma I1:∀ p q p' q':ZMod 2,fo p*fo q=fo p'*fo q'↔p-q=p'-q':=by
 decide
lemma fp (u:Z):∃ z,fo z=u:=by
 rcases lQ u with rfl|rfl
 . exact ⟨0,rfl⟩
 . exact ⟨1,rfl⟩
end PartitionBound
open Module PartitionBound
lemma bY {m:ℕ} (A:Fin m->Y (ι->Z)) (F:∀ j,k5 (A j)) (k:∀ j l,j≠l->Disjoint (A j) (A l)) (p:∀ x,∃ j,x∈A j):(univ.biUnion fun j=>d2 (A j)).card<=2*(m-1):=by
 classical
 let r:(ι->ZMod 2)->ι->Z:=fun v i=>fo (v i);let B:Fin m->Set (ι->ZMod 2):=fun j=>{v | r v∈A j};have e:∀ j a b,b3 (A j) a b ->((LinearMap.proj a:Dual (ZMod 2) (ι->ZMod 2))-LinearMap.proj b) ∈
    o9 (ZMod 2) (B j):=by
  intro j a b h x n y J;exact (I1 _ _ _ _).1 (h _ n _ J)
 have g:=bt (K:=ZMod 2) univ B ⊥ Set.univ Set.univ_nonempty (fun _ w _ _=>Set.mem_univ w) ?_ ?_ ?_
 . have Q:=aQ (univ.sup fun j=>o9 (ZMod 2) (B j)) (univ.biUnion fun j=>d2 (A j)) fun a D=>?_
   . rw[bot_sup_eq,finrank_bot,mv,nZ,nd] at g
     omega
   obtain ⟨j,-,t⟩:=mY.1 D;obtain ⟨b,C,hab⟩:=c7.1 t;exact ⟨b,C,le_sup (f:=fun j=>o9 (ZMod 2) (B j)) (lK j) (e j a b hab)⟩
 . intro j _
   refine ⟨?_,fun a D v L=>?_⟩
   . obtain ⟨x,n⟩:=(F j).1
     choose z H using fp;refine ⟨fun i=>z (x i),?_⟩;have:r (fun i=>z (x i))=x:=funext fun i=>H (x i);simpa[B,this] using n
   . have s:r v∈c2 (A j):=by
      refine f3.2 fun c d q x n=>?_;have h:=L _ (e j c d q);simp only[LinearMap.sub_apply,LinearMap.proj_apply] at h;exact ((I1 _ _ _ _).2 h).trans (q _ D x n)
     simpa[B,(F j).2] using s
 . intro i _ j _ u
   exact Set.disjoint_left.2 fun v P t=>lL.1 (k i j u) P t
 . intro v
   simpa[B] using p (r v)
end
section
structure b9 (f:(ι->Z)->Z) (c m:ℕ) where
 idx:Fin m->ι
 A:Fin m->Y (ι->Z)
 flat:∀ j,k5 (A j)
 eq_hull:∀ j,A j=c2 (a3 (E (idx j) (X f)))
 idx_rel:∀ j,idx j∈M f
 idx_notMem_eqIdx:∀ j,idx j∉d2 (A j)
 pD:∀ j l,j≠l->Disjoint (A j) (A l)
 cover:∀ x,∃ j,x∈A j
 eqCount_eq:∀ j,a2 (A j)=c
def b9.zS {f:(ι->Z)->Z} {c m:ℕ} (P:b9 f c m):Y ι:=univ.biUnion fun j=>d2 (P.A j)
lemma b9.card_Z_le {f:(ι->Z)->Z} {c m:ℕ} (P:b9 f c m):P.zS.card<=2*(m-1):=bY P.A P.flat P.pD P.cover
lemma H5 (f:(ι->Z)->Z) (i:ι) (x:ι->Z) (k:E i (X f) x≠0):X f x=sG (x i)*E i (X f) x:=by
 have hne:f (lI x i 1)≠f (lI x i (-1)):= (k2 f i x).mp k
 have c:sG (f (lI x i 1))=-sG (f (lI x i (-1))):=by
  rcases l8 (f (lI x i 1)) with g|g <;>
   rcases l8 (f (lI x i (-1))) with e|e
  . exact absurd (l9 (g.trans e.symm)) hne
  . rw[g,e];norm_num
  . rw[g,e]
  . exact absurd (l9 (g.trans e.symm)) hne
 show sG (f x)=sG (x i)*E i (X f) x;rw[u8];rcases lQ (x i) with a|a
 . have b:lI x i 1=x:=by
    funext j;rw[ps];split_ifs with h
    . subst h;exact a.symm
    . rfl
   have d:f x=f (lI x i 1):=by rw[b]
   rw[d,a,c];simp only[j3];ring
 . have b:lI x i (-1)=x:=by
    funext j;rw[ps];split_ifs with h
    . subst h;exact a.symm
    . rfl
   have d:f x=f (lI x i (-1)):=by rw[b]
   rw[d,a,c];simp only[j3,m5];ring
section Transport
variable {κ κ':Type*} [fT κ] [dE κ] [fT κ'] [dE κ']
def s1 (ρ:κ ↪ κ') (s:κ->Z) (w:κ'->Z):κ->Z:=fun k=>s k*w (ρ k)
lemma aR (a:κ ↪ κ') (s:κ->Z) (x:κ->Z):∃ w,s1 a s w=x:=by
 refine ⟨extend a (fun k=>s k*x k) 1,funext fun k=>?_⟩;simp only[s1];rw[a.injective.extend_apply,<- mg,lZ,ml]
lemma cF (a:κ ↪ κ') (s:κ->Z) (w:κ'->Z) (k:κ):s1 a s (a4 (a k) w)=a4 k (s1 a s w):=by
 funext j;simp only[s1,a4];by_cases b:j=k
 . subst b
   simp
 . rw[lF (a.injective.ne b),lF b]
   rfl
lemma dw (a:κ ↪ κ') (s:κ->Z) (w:κ'->Z) {α:κ'} (hα:∀ k,a k≠α):s1 a s (a4 α w)=s1 a s w:=by
 funext j;simp only[s1,a4,lF (hα j)]
lemma Q8 (c:κ ↪ κ') (s:κ->Z) (w:κ'->Z) (a b:κ):s1 c s w a*s1 c s w b=s a*s b*(w (c a)*w (c b)):=by
 simp only[s1];exact oO _ _ _ _
lemma w8 {φ:(κ->Z)->O} {a:(κ'->Z)->κ->Z} {w:κ'->Z}:w∈a3 (fun w=>φ (a w))↔a w∈a3 φ:=by
 rw[b4,b4]
lemma t3 (a:κ ↪ κ') (s:κ->Z) (φ:(κ->Z)->O):c3 (fun w=>φ (s1 a s w))=(c3 φ).map a:=by
 ext α;rw[k1,mF];constructor
 . rintro ⟨w,b⟩
   by_cases hα:∃ k,a k=α
   . obtain ⟨k,rfl⟩:=hα
     refine ⟨k,k1.mpr ⟨s1 a s w,?_⟩,rfl⟩;rwa[cF] at b
   . push Not at hα
     exact absurd (by rw[dw a s w hα]) b
 . rintro ⟨k,c,rfl⟩
   obtain ⟨x,d⟩:=k1.mp c;obtain ⟨w,rfl⟩:=aR a s x;exact ⟨w,by rwa[cF]⟩
lemma mem_rel_of_linked {φ:(κ->Z)->O} {α β:κ} (hne:α≠β) (h:b3 (a3 φ) α β) (d:(a3 φ).Nonempty):α∈c3 φ:=by
 by_contra hα;obtain ⟨x,c⟩:=d;have b:φ (a4 α x)=φ x:=by
  by_contra hc;exact hα (k1.mpr ⟨x,hc⟩)
 have a:a4 α x∈a3 φ:=b4.mpr (by rw[b];exact b4.mp c);have:=h _ a x c;rw[a4,mi,lF hne.symm,nc] at this;exact c9 _ this
abbrev XA:=@mem_rel_of_linked
lemma J5 (c:κ ↪ κ') (s:κ->Z) (φ:(κ->Z)->O) (a b:κ):b3 (a3 fun w=>φ (s1 c s w)) (c a) (c b)↔b3 (a3 φ) a b:=by
 constructor
 . intro h x f y e
   obtain ⟨w,rfl⟩:=aR c s x;obtain ⟨d,rfl⟩:=aR c s y;rw[Q8,Q8,h w (w8.mpr f) d (w8.mpr e)]
 . intro h w g d hw'
   have:=h _ (w8.mp g) _ (w8.mp hw');rw[Q8,Q8] at this;exact nq this
lemma jD (a:κ ↪ κ') (s:κ->Z) (S:Y κ) (w:κ'->Z):U S (s1 a s w)=U S s*U (S.map a) w:=by
 rw[<- l2,U,U,U,<- mJ];refine mq rfl fun k _=>?_;simp only[s1,n3]
lemma dR (a:κ ↪ κ') (s:κ->Z) (v7:(κ->Z)->O):(∑ w,v7 (s1 a s w))*2^fc κ=(∑ x,v7 x)*2^fc κ':=by
 have e:∀ w,v7 (s1 a s w)=∑ S,N v7 S*U S s*U (S.map a) w:=by
  intro w;rw[fE v7 (s1 a s w)];refine lH rfl fun S _=>?_;rw[jD];ring
 have d:∑ w,v7 (s1 a s w)=N v7 ∅*2^fc κ':=by
  simp_rw [e];rw[mO]
  simp_rw [<- lV,eB,map_eq_empty];rw[mo ∅]
  . simp
  . intro S _ b
    simp[b]
  . simp
 have c:∑ x,v7 x=N v7 ∅*2^fc κ:=by
  have:=j7 v7 ∅;simp only[e5,mm] at this;rw[this];ring
 rw[d,c];ring
lemma X0 (a:κ ↪ κ') (s:κ->Z) (v1:Y (κ->Z)):(univ.filter fun w=>s1 a s w∈v1).card*2^fc κ =v1.card*2^fc κ':=by
 have h:=dR a s (fun x=>if x∈v1 then (1:O) else 0);rw[oN,oN,nD,nK] at h;exact_mod_cast h
lemma gD (a:κ ↪ κ') (s:κ->Z) (φ:(κ->Z)->O):a3 (fun w=>φ (s1 a s w))=univ.filter fun w=>s1 a s w∈a3 φ:=by
 ext w;rw[w8,lE];simp
lemma cG (c:κ ↪ κ') (s:κ->Z) (φ:(κ->Z)->O):c2 (a3 fun w=>φ (s1 c s w))=univ.filter fun w=>s1 c s w∈c2 (a3 φ):=by
 ext z;rw[lE,f3,f3];simp only[lK,mf];constructor
 . intro h a b hab x f
   obtain ⟨w,rfl⟩:=aR c s x;rw[Q8,Q8,h _ _ ((J5 c s φ a b).mpr hab) w (w8.mpr f)]
 . intro h α β hαβ w e
   by_cases d:α=β
   . subst d
     rw[lZ,lZ]
   have hne:(a3 fun w=>φ (s1 c s w)).Nonempty:=⟨w,e⟩;have hα:=XA d hαβ hne;have hβ:=XA (Ne.symm d) hαβ.symm hne;rw[t3,mF] at hα hβ;obtain ⟨a,-,rfl⟩:=hα;obtain ⟨b,-,rfl⟩:=hβ;have:=h a b ((J5 c s φ a b).mp hαβ) _ (w8.mp e);rw[Q8,Q8] at this;exact nq this
lemma X1 (a:κ ↪ κ') (s:κ->Z) {φ:(κ->Z)->O} (hne:(a3 φ).Nonempty):(a3 fun w=>φ (s1 a s w)).Nonempty:=by
 obtain ⟨x,b⟩:=hne;obtain ⟨w,rfl⟩:=aR a s x;exact ⟨w,w8.mpr b⟩
lemma eN (a:κ ↪ κ') (s:κ->Z) {φ:(κ->Z)->O} (hne:(a3 φ).Nonempty):a2 (a3 fun w=>φ (s1 a s w))=a2 (a3 φ):=by
 have e:=g6 hne;have d:=g6 (X1 a s hne);have c:=X0 a s (c2 (a3 φ));rw[<- cG] at c;have b:0<(c2 (a3 φ)).card*2^fc κ':=vJ (mj.mpr (hne.mono (d0 _))) (by positivity)
 apply vy (le_refl 2);apply vz b
 calc (c2 (a3 φ)).card*2^fc κ' * 2^a2 (a3 fun w=>φ (s1 a s w)) = (c2 (a3 fun w=>φ (s1 a s w))).card * 2^a2 (a3 fun w=>φ (s1 a s w))*2^fc κ:= by
       rw[<- c];ring
  _ = 2^fc κ'*((c2 (a3 φ)).card*2^a2 (a3 φ)):=by rw[d,e,mS]
  _ = (c2 (a3 φ)).card*2^fc κ'*2^a2 (a3 φ):=by ring
lemma I2 {L:Type*} (d:κ ↪ κ') (s:κ->Z) {φ:(κ->Z)->O} (hne:(a3 φ).Nonempty) (lab:κ->L) (c:κ'->L) (e:∀ k∈c3 φ,c (d k)=lab k):((a3 fun w=>φ (s1 d s w)).card:O)/2^fc κ' =(a3 φ).card/2^fc κ /\(c3 fun w=>φ (s1 d s w)).card=(c3 φ).card /\a2 (a3 fun w=>φ (s1 d s w))=a2 (a3 φ) /\((∀ α β,α≠β->b3 (a3 φ) α β->lab α=lab β) ->∀ α β,α≠β->b3 (a3 fun w=>φ (s1 d s w)) α β->c α=c β) /\((∀ α∈c3 φ,∀ β∈c3 φ,lab α=lab β->b3 (a3 φ) α β) ->∀ α∈c3 (fun w=>φ (s1 d s w)),∀ β∈c3 (fun w=>φ (s1 d s w)),c α=c β->b3 (a3 fun w=>φ (s1 d s w)) α β):=by
 refine ⟨?_,by rw[t3,mu],eN d s hne,?_,?_⟩
 . have h:=X0 d s (a3 φ)
   rw[<- gD] at h;rw[div_eq_div_iff e6 e6];exact_mod_cast h
 . intro h α β hαβ g
   have f:=X1 d s hne;have hα:=XA hαβ g f;have hβ:=XA (Ne.symm hαβ) g.symm f;rw[t3,mF] at hα hβ;obtain ⟨a,j,rfl⟩:=hα;obtain ⟨b,i,rfl⟩:=hβ;rw[e a j,e b i];exact h a b (fun h'=>hαβ (WZ d h')) ((J5 d s φ a b).mp g)
 . intro h α hα β hβ g
   rw[t3,mF] at hα hβ;obtain ⟨a,j,rfl⟩:=hα;obtain ⟨b,i,rfl⟩:=hβ;rw[e a j,e b i] at g;exact (J5 d s φ a b).mpr (h a j b i g)
lemma A2 {a:(κ'->Z)->O} {φ:(κ->Z)->O} {b:κ ↪ κ'} {s:κ->Z} (h:a=fun w=>φ (s1 b s w)) (w:κ'->Z):w∈c2 (a3 a)↔s1 b s w∈c2 (a3 φ):=by
 rw[h,cG,lE];simp
end Transport
section Sides
lemma deriv_ne_zero_iff_flip (f:(κ->Z)->Z) (l:κ) (y:κ->Z):E l (X f) y≠0↔f (a4 l y)≠f y:=by
 rw[k2];rcases lQ (y l) with h|h
 . have b:lI y l 1=y:=by rw[<- h,mz]
   have a:lI y l (-1)=a4 l y:=by rw[a4,h]
   rw[b,a,ne_comm]
 . have b:lI y l (-1)=y:=by rw[<- h,mz]
   have a:lI y l 1=a4 l y:=by rw[a4,h,mH]
   rw[b,a]
lemma notMem_rel_deriv (l:κ) (φ:(κ->Z)->O):l∉c3 (E l φ):=by
 rw[k1];push Not;intro x;simp only[E,a4,pg]
lemma K1 {f:(κ->Z)->Z} {a b:κ} (hab:a≠b) {c:Z} {l:κ} (g:l∈a0 f a b c) {x:κ->Z} (h:x∈a3 (E l (X f))):x a*x b=c:=by
 simp only[a0,lJ,mc,lN,oq] at g;obtain ⟨⟨-,e⟩,hla,hlb⟩:=g;by_contra d;apply e;rw[mR,j2 f hab (-c) hla hlb];exact ⟨x,lW.mp d,(deriv_ne_zero_iff_flip f l x).mp (b4.mp h)⟩
lemma C6 {f:(κ->Z)->Z} {a b:κ} (hab:a≠b) (c:Z) {l:κ} (hla:l≠a) (hlb:l≠b) (hne:(a3 (E l (X f))).Nonempty) (i7:∀ x∈a3 (E l (X f)),x a*x b=c):l∈a0 f a b c:=by
 obtain ⟨x₀,hx₀⟩:=hne;simp only[a0,lJ,mc,lN,oq];refine ⟨⟨?_,?_⟩,hla,hlb⟩
 . rw[mR,j2 f hab c hla hlb]
   exact ⟨x₀,i7 x₀ hx₀,(deriv_ne_zero_iff_flip f l x₀).mp (b4.mp hx₀)⟩
 . rw[mR,j2 f hab (-c) hla hlb]
   rintro ⟨y,e,d⟩;have:=i7 y (b4.mpr ((deriv_ne_zero_iff_flip f l y).mpr d));rw[e] at this;exact c9 c this
lemma aS {S:Y (κ->Z)} (g:S.Nonempty) {a b:κ} {c:Z} (h:∀ x∈S,x a*x b=c):∀ z∈c2 S,z a*z b=c:=by
 obtain ⟨x₀,hx₀⟩:=g;intro z d;rw[f3.mp d a b (fun x f y e=>(h x f).trans (h y e).symm) x₀ hx₀,h x₀ hx₀]
lemma cI {φ:(κ->Z)->O} (hne:(a3 φ).Nonempty) {x y:κ->Z} (a:∀ k∈c3 φ,x k=y k):x∈c2 (a3 φ)↔y∈c2 (a3 φ):=by
 have b:∀ x y:κ->Z,(∀ k∈c3 φ,x k=y k) ->x∈c2 (a3 φ)->y∈c2 (a3 φ):=by
  intro x y a d;rw[f3] at d ⊢;intro α β hαβ z e;by_cases c:α=β
  . subst c
    rw[lZ,lZ]
  rw[<- a α (XA c hαβ hne),<-a β (XA (Ne.symm c) hαβ.symm hne)]
  exact d α β hαβ z e
 exact ⟨b x y a,b y x fun k f=>(a k f).symm⟩
lemma mem_relSet_onSide_of_deriv {f:(κ->Z)->Z} {a b:κ} (hab:a≠b) {g:Z} {l k:κ} (hla:l≠a) (hlb:l≠b) (i:k≠a) (h:k≠b) (e:k≠l) {y:κ->Z} (j:y a*y b=g) (hne:E l (X f) (a4 k y)≠E l (X f) y):k∈M (c6 a b g f):=by
 rw[mR,j2 f hab g i h];by_contra c;push Not at c;apply hne;have d:∀ v,lI (a4 k y) l v=a4 k (lI y l v):=by
  intro v;simp only[a4];rw[lF e,ov e]
 have i7:∀ v,lI y l v a*lI y l v b=g:=by
  intro v;rw[lF hla.symm,lF hlb.symm];exact j
 simp only[E,d];simp only[X];rw[c _ (i7 1),c _ (i7 (-1))]
lemma r0 {φ:(κ->Z)->O} {a:κ} (b:a∉c3 φ) (z:κ->Z) (v:Z):φ (lI z a v)=φ z:=by
 rcases eq_or_ne v (z a) with h|h
 . rw[h,mz]
 . rw[lW.mp h]
   by_contra hc;exact b (k1.mpr ⟨z,hc⟩)
lemma I3 {f:(κ->Z)->Z} {a b:κ} (hab:a≠b) {l k:κ} (hla:l≠a) (hlb:l≠b) (d:k≠a) (c:k≠b) (g:k≠l) (p:k∈c3 (E l (X f))) (h:a∉c3 (E l (X f))\/b∉c3 (E l (X f))) (e:Z):k∈M (c6 a b e f):=by
 obtain ⟨y,j⟩:=k1.mp p;rcases h with n|m
 . refine mem_relSet_onSide_of_deriv hab hla hlb d c g (y:=lI y a (e*y b)) ?_ ?_
   . rw[mi,lF hab.symm,mg,lZ,mm]
   . have i:a4 k (lI y a (e*y b)) =lI (a4 k y) a (e*y b):=by
      simp only[a4];rw[lF d,ov d]
     rw[i,r0 n,r0 n];exact j
 . refine mem_relSet_onSide_of_deriv hab hla hlb d c g (y:=lI y b (e*y a)) ?_ ?_
   . rw[mi,lF hab,mS e,<- mg,lZ,ml]
   . have i:a4 k (lI y b (e*y a)) =lI (a4 k y) b (e*y a):=by
      simp only[a4];rw[lF c,ov c]
     rw[i,r0 m,r0 m];exact j
end Sides
section Families
def p9 (f:(κ->Z)->Z) (J:Y κ) (x:κ->Z):O:=∑ j∈J,if x∈c2 (a3 (E j (X f))) then 1 else 0
structure Good {L:Type*} (I₀:O) (r₀ c:ℕ) (f:(κ->Z)->Z) (J:Y κ) (lab:κ->L):Prop where
 infl_eq:∀ j∈J,e8 f j=I₀
 card_rel:∀ j∈J,(c3 (E j (X f))).card=r₀
 eqCount_eq:∀ j∈J,a2 (a3 (E j (X f)))=c
 le_one:∀ x,p9 f J x<=1
 lab_of_linked:∀ j∈J,∀ α β,α≠β->b3 (a3 (E j (X f))) α β ->lab α=lab β
 linked_of_lab:∀ j∈J,∀ α∈c3 (E j (X f)),∀ β∈c3 (E j (X f)),lab α=lab β->b3 (a3 (E j (X f))) α β
 notMem_rel:∀ j∈J,∀ l∈J,j∉c3 (E l (X f))
variable {L:Type*} {I₀:O} {r₀ c:ℕ} {f:(κ->Z)->Z} {J:Y κ} {lab:κ->L}
lemma Good.supp_nonempty (hJ:Good I₀ r₀ c f J lab) (hI:0<I₀) {j:κ} (a:j∈J):(a3 (E j (X f))).Nonempty:=by
 have h:=hJ.infl_eq j a;rw[<- h,e8] at hI;rw[<- mj];exact_mod_cast (div_pos_iff_of_pos_right a9).mp hI
lemma eO (f:(κ->Z)->Z) (J:Y κ) (v7:(κ->Z)->O):∑ x,p9 f J x*v7 x=∑ j∈J,∑ x∈c2 (a3 (E j (X f))),v7 x:=by
 unfold p9
 simp_rw [nx,ite_mul,ml,mn];rw[mO];refine lH rfl fun j _=>?_;rw[<- my,nD,nK]
lemma Good.fourier_empty (hJ:Good I₀ r₀ c f J lab) (hI:0<I₀):N (p9 f J) ∅*2^c=J.card:=by
 have d:∀ j∈J,(∑ _x∈c2 (a3 (E j (X f))),(1:O))*2^c =2^fc κ:=by
  intro j a;have:=g6 (hJ.supp_nonempty hI a);rw[hJ.eqCount_eq j a] at this;rw[mb,lX,mm];exact_mod_cast this
 have b:=eO f J (fun _=>1);simp only[mm] at b;rw[N];simp only[e5,mm];rw[b,mg,nx,lH rfl d,mb,lX];field_simp
lemma Good.card_le (hJ:Good I₀ r₀ c f J lab) (hI:0<I₀):J.card<=2^c:=by
 have h:=hJ.fourier_empty hI;have a:N (p9 f J) ∅<=1:=by
  rw[N];simp only[e5,mm];have:∑ x,p9 f J x<=∑ _x:κ->Z,(1:O):=lY fun x _=>hJ.le_one x;rw[mb,mv,m8,lX,mm] at this;push_cast at this;rw[inv_mul_le_iff₀ a9];linarith
 have:(J.card:O)<=2^c:=by
  rw[<- h];have:(0:O)<2^c:=by positivity
  nlinarith
 exact_mod_cast this
lemma Good.one_of_fourier (hJ:Good I₀ r₀ c f J lab) (hI:0<I₀) (a:J.Nonempty) (h:∀ S:Y κ,S.Nonempty->N (p9 f J) S=0):∀ x,p9 f J x=1:=by
 have hconst:∀ x,p9 f J x=N (p9 f J) ∅:=by
  intro x;rw[fE (p9 f J) x,mo ∅]
  . rw[e5,mm]
  . intro S _ d
    rw[h S (ma.mpr d),mn]
  . simp
 obtain ⟨j,b⟩:=a;obtain ⟨x₀,hx₀⟩:=hJ.supp_nonempty hI b;have hx₀':x₀∈c2 (a3 (E j (X f))):=d0 _ hx₀;have g:1<=p9 f J x₀:=by
  unfold p9
  calc (1:O)=if x₀∈c2 (a3 (E j (X f))) then 1 else 0:=by simp[hx₀']
   _ <= _:=nB (f:=fun j=>if x₀∈c2 (a3 (E j (X f))) then (1:O) else 0) (fun i _=>by split_ifs <;> norm_num) b
 have e:p9 f J x₀=1:=mr (hJ.le_one x₀) g;intro x;rw[hconst x,<- hconst x₀,e]
lemma iD (f₀:(κ->Z)->Z) (i₀:κ):Good (e8 f₀ i₀) (c3 (E i₀ (X f₀))).card (a2 (a3 (E i₀ (X f₀))))
   f₀ {i₀} (b8 (a3 (E i₀ (X f₀)))) where
 infl_eq j a:=by rw[lN.mp a]
 card_rel j a:=by rw[lN.mp a]
 eqCount_eq j a:=by rw[lN.mp a]
 le_one x:=by
  unfold p9;rw[sum_singleton];split_ifs <;> norm_num
 lab_of_linked j a α β _ h:=by
  rw[lN.mp a] at h;ext c;rw[c8,c8];exact ⟨h.symm.trans,h.trans⟩
 linked_of_lab j a α _ β _ h:=by
  rw[lN.mp a];have:β∈b8 (a3 (E i₀ (X f₀))) α:=by
   rw[h];exact j0 _ β
  exact c8.mp this
 notMem_rel j a l b:=by
  rw[lN.mp a,lN.mp b];exact notMem_rel_deriv _ _
lemma z8 {A:Y (κ->Z)} {S:Y κ} (r:S.Nonempty) (h:∑ x∈c2 A,U S x≠0):∃ a∈S,∃ b∈S,a≠b/\b3 A a b:=by
 obtain ⟨a,l⟩:=r;by_contra e;push Not at e;apply h;have c:b8 A a∈n2 A:=by
  refine q9.mpr ⟨a,?_⟩;ext b;simp only[c8,lE,lK,mf]
 have j:∀ k∈S,k∈b8 A a↔k=a:=by
  intro k f;rw[c8];constructor
  . intro q
    by_contra n;exact e a l k f (Ne.symm n) q
  . rintro rfl
    exact B3 A k
 have d:∀ x,f0 (b8 A a) (f0 (b8 A a) x)=x:=by
  intro x;funext k;by_cases f:k∈b8 A a <;> simp[f0,f]
 have i:∀ x,U S (f0 (b8 A a) x)=-U S x:=by
  intro x;rw[U,U,<- ph S _ l,<- ph S _ l];have t:f0 (b8 A a) x a=-x a:=by simp[f0,(j a l).mpr rfl]
  have s:∏ k∈S.erase a,sG (f0 (b8 A a) x k)=∏ k∈S.erase a,sG (x k):=by
   refine mq rfl fun k f=>?_;have p:k∉b8 A a:=fun h' =>
    np f ((j k (oP f)).mp h')
   simp[f0,p]
  rw[t,s,m5,nc]
 have g:∑ x∈c2 A,U S x=∑ x∈c2 A,-U S x:=sum_nbij' (f0 (b8 A a)) (f0 (b8 A a)) (fun x m=>A8 c m) (fun x m=>A8 c m) (fun x _=>d x) (fun x _=>d x) (fun x _=>by rw[i,mH])
 rw[nM] at g;linarith
end Families
section Doubling
variable {κ:Type*} [fT κ] [dE κ] {L:Type*} {I₀:O} {r₀ c:ℕ} {f:(κ->Z)->Z} {J:Y κ} {lab:κ->L}
lemma jE {κ':Type*} [fT κ'] [dE κ'] (hJ:Good I₀ r₀ c f J lab) (hI:0<I₀) {g:(κ'->Z)->Z} {n:Y κ'} {b:κ'->L} (d:∀ l'∈n,∃ l∈J,∃ (i:κ ↪ κ') (s:κ->Z),E l' (X g)=(fun w=>E l (X f) (s1 i s w)) /\(∀ k∈c3 (E l (X f)),b (i k)=lab k)/\(∀ k,i k∈n->k∈J)) (p:∀ w,p9 g n w<=1):Good I₀ r₀ c g n b where
 infl_eq l' hl':=by
  obtain ⟨l,e,i,s,m,a,-⟩:=d l' hl';have h:=(I2 i s (hJ.supp_nonempty hI e) lab b a).1;rw[<- hJ.infl_eq l e,e8,e8,m,h]
 card_rel l' hl':=by
  obtain ⟨l,e,i,s,m,a,-⟩:=d l' hl';rw[m,(I2 i s (hJ.supp_nonempty hI e) lab b a).2.1,hJ.card_rel l e]
 eqCount_eq l' hl':=by
  obtain ⟨l,e,i,s,m,a,-⟩:=d l' hl';rw[m,(I2 i s (hJ.supp_nonempty hI e) lab b a).2.2.1,hJ.eqCount_eq l e]
 le_one:=p
 lab_of_linked l' hl' α β hαβ j:=by
  obtain ⟨l,e,i,s,m,a,-⟩:=d l' hl';rw[m] at j;exact (I2 i s (hJ.supp_nonempty hI e) lab b a).2.2.2.1 (hJ.lab_of_linked l e) α β hαβ j
 linked_of_lab l' hl' α hα β hβ hαβ:=by
  obtain ⟨l,e,i,s,m,a,-⟩:=d l' hl';rw[m] at hα hβ ⊢;exact (I2 i s (hJ.supp_nonempty hI e) lab b a).2.2.2.2 (hJ.linked_of_lab l e) α hα β hβ hαβ
 notMem_rel j' hj' l' hl':=by
  obtain ⟨l,e,i,s,m,-,hρJ⟩:=d l' hl';rw[m,t3,mF]
  rintro ⟨k,q,rfl⟩;exact hJ.notMem_rel k (hρJ k hj') l e q
def aT (a b:κ) (ε:Z) (V:Y κ) (w:κ ⊕ V->Z):κ->Z:=if w (inl a)*w (inl b)=ε then fun k=>w (inl k) else c1 a V w
lemma G6 {α:Type*} (a b:κ) (c:Z) (V:Y κ) (φ:(κ->Z)->α) (w:κ ⊕ V->Z):g9 a b c V φ w=φ (aT a b c V w):=by
 unfold g9 aT;split_ifs <;> rfl
lemma Q9 {a b:κ} {c:Z} {V:Y κ} {w:κ ⊕ V->Z} (h:w (inl a)*w (inl b)=c):aT a b c V w=fun k=>w (inl k):=lR h
lemma R0 {a b:κ} {c:Z} {V:Y κ} {w:κ ⊕ V->Z} (h:w (inl a)*w (inl b)≠c):aT a b c V w=c1 a V w:=lS h
lemma jY {a b:κ} (hab:a≠b) (c:Z) {V:Y κ} (e:a∉V) (d:b∉V) (w:κ ⊕ V->Z):aT a b c V w a*aT a b c V w b=c:=by
 by_cases h:w (inl a)*w (inl b)=c
 . rw[Q9 h]
   exact h
 . rw[R0 h,g7 hab e d,lW.mp h,mH]
lemma bu {V:Y κ} (w:κ ⊕ V->Z):s1 QX 1 w=fun k=>w (inl k):=by
 funext k;simp[s1]
lemma fF {a:κ} {V:Y κ} (b:a∉V) (w:κ ⊕ V->Z):s1 (f2 V) (lI 1 a (-1)) w=c1 a V w:=by
 rw[M4 b];funext k;by_cases c:k=a
 . rw[c]
   simp[s1,a4]
 . simp[s1,a4,lF c]
def ag (a b:κ) (V:Y κ):κ ↪ κ ⊕ V:=(Equiv.swap a b).toEmbedding.trans QX
lemma I4 (a b:κ) (V:Y κ) (k:κ):ag a b V k=inl (Equiv.swap a b k):=rfl
def i2 (J V V':Y κ):Y (κ ⊕ V):=(J.filter (·∉V')).disjSum (J.subtype (·∈V))
lemma X2 {J V V':Y κ} {l:κ}:(inl l:κ ⊕ V)∈i2 J V V'↔l∈J/\l∉V':=by
 rw[i2,pb,lE]
lemma cJ {J V V':Y κ} {v:V}:(inr v:κ ⊕ V)∈i2 J V V'↔v.1∈J:=by
 rw[i2,pa,mem_subtype]
lemma gE {d:ℕ} (hf:B4 d f) (hJ:Good I₀ r₀ c f J lab) (hI:0<I₀) {j₀:κ} (hj₀:j₀∈J) {a b:κ} (hab:a≠b) (u:b3 (a3 (E j₀ (X f))) a b) (m:Z) {V:Y κ} (hV:V=a0 f a b m):B4 d (g9 a b m V f) /\Good I₀ r₀ c (g9 a b m V f) (i2 J V (a0 f a b (-m))) (Sum.elim lab fun v=>lab v.1) /\(∀ (K:κ->O) (w:κ ⊕ V->Z),∑ l'∈i2 J V (a0 f a b (-m)),Sum.elim K (fun v=>K v.1) l' * (if w∈c2 (a3 (E l' (X (g9 a b m V f)))) then 1 else 0) =∑ l∈J,K l * (if aT a b m V w∈c2 (a3 (E l (X f))) then 1 else 0)) /\(∀ l∈J,l∉a0 f a b (-m)->(l∈V\/a∉c3 (E l (X f))) ->c3 (E (inl l) (X (g9 a b m V f))) =(c3 (E l (X f))).map QX) /\(∀ l∈J,l∉a0 f a b (-m)->l∉V->a∈c3 (E l (X f)) ->c3 (E (inl l) (X (g9 a b m V f))) =(c3 (E l (X f))).map (ag a b V)) /\(∀ v:V,c3 (E (inr v) (X (g9 a b m V f))) =(c3 (E v.1 (X f))).map (f2 V)):=by
 obtain ⟨F,hV'⟩:∃ F,F=a0 f a b (-m):=⟨_,rfl⟩;rw[<- hV'];have hne:∀ l∈J,(a3 (E l (X f))).Nonempty:=fun _ i=>hJ.supp_nonempty hI i;have haJ:a∉J:=fun h=>hJ.notMem_rel a h j₀ hj₀ (XA hab u (hne j₀ hj₀));have hbJ:b∉J:=fun h=>hJ.notMem_rel b h j₀ hj₀ (XA hab.symm u.symm (hne j₀ hj₀));have hla:∀ l∈J,l≠a:=fun _ i h=>haJ (h ▸ i);have hlb:∀ l∈J,l≠b:=fun _ i h=>hbJ (h ▸ i);have hlabab:=hJ.lab_of_linked j₀ hj₀ a b hab u;have A:a∉V:=hV ▸ b6 f a b m;have H:b∉V:=hV ▸ b5 f a b m;have h3:∀ l∈V,l∉F:=fun _ e g =>
  lL.mp (s0 f a b m) (hV ▸ e) (I0 f a b (-m) (hV' ▸ g))
 have t:∀ l∈V,∀ x∈a3 (E l (X f)),x a*x b=m:=fun _ i _ hx =>
  K1 hab (hV ▸ i) hx
 have L:∀ l∈F,∀ x∈a3 (E l (X f)),x a*x b=-m:=fun _ i _ hx =>
  K1 hab (hV' ▸ i) hx
 have h1:V.Nonempty:=by
  obtain ⟨x₀,hx₀⟩:=hne j₀ hj₀;have h0:0<(a0 f a b (x₀ a*x₀ b)).card:=mj.mpr
   ⟨j₀,C6 hab _ (hla j₀ hj₀) (hlb j₀ hj₀) (hne j₀ hj₀) fun x hx=>u x hx x₀ hx₀⟩
  have hc:=M5 f hf hab;rw[<- mj,hV];rcases lQ m with h|h <;> rcases lQ (x₀ a*x₀ b) with D|D <;> rw[h] <;> rw[D] at h0 <;> omega
 have p:∀ l∈J,l∉V->l∉F->a∉c3 (E l (X f))\/b∉c3 (E l (X f)):=fun l i e g=>by
  by_contra Q;push Not at Q;have h5:=hJ.linked_of_lab l i a Q.1 b Q.2 hlabab;obtain ⟨x₀,hx₀⟩:=hne l i;have n:=C6 hab (x₀ a*x₀ b) (hla l i) (hlb l i) (hne l i) fun x hx=>h5 x hx x₀ hx₀;rcases eq_or_ne (x₀ a*x₀ b) m with h|h
  . exact e (by rwa[h,<- hV] at n)
  . exact g (by rwa[lW.mp h,<- hV'] at n)
 have B:∀ l∈J,l∉V->l∉F->∀ k∈c3 (E l (X f)),k∉V:=fun l i e g k z b2 =>
  lL.mp (s0 f a b m) (hV ▸ b2) (I3 hab (hla l i) (hlb l i) (fun h=>A (h ▸ b2)) (fun h=>H (h ▸ b2)) (fun h=>notMem_rel_deriv l _ (h ▸ z)) z (p l i e g) (-m))
 have e4:∀ l∈V,E (inl l) (X (g9 a b m V f))=fun w=>E l (X f) (s1 QX 1 w):=fun l e=>by
  funext w;rw[x5,ae (X f) m A H e w,bu];split_ifs with h
  . rfl
  . by_contra hne';exact h (t l e _ (b4.mpr (Ne.symm hne')))
 have e3:∀ v:V,E (inr v) (X (g9 a b m V f))=fun w=>E (v:κ) (X f) (s1 (f2 V) (lI 1 a (-1)) w):=fun v=>by
  funext w;rw[x5,ie (X f) m A H v w,fF A];split_ifs with h
  . by_contra hne';have D:=t v.1 v.2 _ (b4.mpr (Ne.symm hne'))
    rw[g7 hab A H,h] at D;exact c9 m D
  . rfl
 have q:∀ l∈J,l∉V->∀ (ρ:κ ↪ κ ⊕ V) (s:κ->Z),(∀ w,∀ k∈c3 (E l (X f)),s1 ρ s w k=aT a b m V w k) ->E (inl l) (X (g9 a b m V f))=fun w=>E l (X f) (s1 ρ s w):=fun l i e ρ s h7=>by
  funext w;rw[x5,z7 (X f) m V (hla l i) (hlb l i) e,G6];exact D5 _ _ _ fun k z=>(h7 w k z).symm
 have T:∀ l∈J,l∉V->l∉F->a∉c3 (E l (X f))->∀ w:κ ⊕ V->Z,∀ k∈c3 (E l (X f)),s1 QX 1 w k=aT a b m V w k:=fun l i e g W w k z=>by
  rw[bu];by_cases h:w (inl a)*w (inl b)=m
  . rw[Q9 h]
  . rw[R0 h,c4 w (B l i e g k z) (fun D=>W (by rwa[<- D]))]
 have S:∀ l∈J,l∉V->l∉F->b∉c3 (E l (X f))->∀ w:κ ⊕ V->Z,∀ k∈c3 (E l (X f)),s1 (ag a b V) (lI 1 a m) w k=aT a b m V w k:=fun l i e g hb w k z=>by
  simp only[s1,I4];by_cases y:k=a
  . rw[y,Equiv.swap_apply_left,mi]
    by_cases h:w (inl a)*w (inl b)=m
    . rw[Q9 h];exact (g5.mp h).symm
    . rw[R0 h,k6 A,p4.mp h,nc,mH]
  . rw[Equiv.swap_apply_of_ne_of_ne y (fun D=>hb (by rwa[<- D])),lF y,Pi.one_apply,ml]
    by_cases h:w (inl a)*w (inl b)=m
    . rw[Q9 h]
    . rw[R0 h,c4 w (B l i e g k z) y]
 have C:∀ k,(inl k:κ ⊕ V)∈i2 J V F->k∈J:=fun _ z=>(X2.mp z).1;have b1:∀ w:κ ⊕ V->Z,∀ l∈J,((if l∉F then (if w∈c2 (a3 (E (inl l) (X (g9 a b m V f)))) then (1:O) else 0) else 0) + (if l∈V then (if c1 a V w∈c2 (a3 (E l (X f))) then 1 else 0) else 0)) =if aT a b m V w∈c2 (a3 (E l (X f))) then 1 else 0:=fun w l i=>by
  by_cases e:l∈V
  . have hA:=aS (hne l i) (t l e)
    have e1:w∈c2 (a3 (E (inl l) (X (g9 a b m V f))))↔(fun k=>w (inl k))∈c2 (a3 (E l (X f))):=by rw[A2 (e4 l e) w,bu]
    rw[lR (h3 l e),lR e];by_cases h:w (inl a)*w (inl b)=m
    . have P:c1 a V w∉c2 (a3 (E l (X f))):=fun n =>
       c9 m (by have D:=hA _ n;rwa[g7 hab A H,h] at D)
      rw[lS P,nj,Q9 h];exact pe e1 rfl rfl
    . have P:w∉c2 (a3 (E (inl l) (X (g9 a b m V f)))):=fun n =>
       h (hA _ (e1.mp n))
      rw[lS P,nd,R0 h]
  . rw[lS e,nj]
    by_cases g:l∈F
    . rw[lS (oI.mpr g),lS (fun n=>c9 m (by have D:=aS (hne l i) (L l g) _ n;rw[jY hab m A H] at D;exact D.symm))]
    . rw[lR g]
      rcases p l i e g with W|hb
      . exact pe ((A2 (q l i e _ _ (T l i e g W)) w).trans (cI (hne l i) (T l i e g W w))) rfl rfl
      . exact pe ((A2 (q l i e _ _ (S l i e g hb)) w).trans (cI (hne l i) (S l i e g hb w))) rfl rfl
 have h4:∀ (K:κ->O) (w:κ ⊕ V->Z),∑ l'∈i2 J V F,Sum.elim K (fun v=>K v.1) l'*(if w∈c2 (a3 (E l' (X (g9 a b m V f)))) then 1 else 0) =∑ l∈J,K l*(if aT a b m V w∈c2 (a3 (E l (X f))) then 1 else 0):=fun K w=>by
  rw[i2,sum_disjSum];simp only[nL,elim_inr];have h2:∑ v∈J.subtype (·∈V),K v.1*(if w∈c2 (a3 (E (inr v) (X (g9 a b m V f)))) then (1:O) else 0) =∑ l∈J.filter (·∈V),K l*(if c1 a V w∈c2 (a3 (E l (X f))) then 1 else 0):=by
   rw[<- sum_subtype_eq_sum_filter (fun l=>K l*(if c1 a V w∈c2 (a3 (E l (X f))) then (1:O) else 0))];exact lH rfl fun v _=>WZ (K v.1*·) (pe (by rw[A2 (e3 v) w,fF A]) rfl rfl)
  rw[h2,my,my,<- lO];exact lH rfl fun l i=>by rw[<- b1 w l i];split_ifs <;> ring
 have hF:∀ w,p9 (g9 a b m V f) (i2 J V F) w=g9 a b m V (p9 f J) w:=fun w=>by have h:=h4 (fun _=>1) w;simp only[oe,ml] at h;rwa[G6]
 have e2:Good I₀ r₀ c (g9 a b m V f) (i2 J V F) (Sum.elim lab fun v=>lab v.1):=jE hJ hI (fun l' hl'=>by
   rcases l' with l|v
   . obtain ⟨i,g⟩:=X2.mp hl'
     by_cases e:l∈V
     . exact ⟨l,i,QX,1,e4 l e,fun _ _=>rfl,C⟩
     . rcases p l i e g with W|hb
       . exact ⟨l,i,QX,1,q l i e _ _ (T l i e g W),fun _ _=>rfl,C⟩
       . refine ⟨l,i,ag a b V,lI 1 a m,q l i e _ _ (S l i e g hb),fun k z=>?_,fun k z=>?_⟩
         . rw[I4,nL]
           by_cases y:k=a
           . rw[y,Equiv.swap_apply_left,hlabab]
           . rw[Equiv.swap_apply_of_ne_of_ne y (fun h=>hb (by rwa[<- h]))]
         . rw[I4] at z;have c0:=C _ z
           have y:k≠a:=fun h=>hbJ (by rwa[h,Equiv.swap_apply_left] at c0);have h6:k≠b:=fun h=>haJ (by rwa[h,Equiv.swap_apply_right] at c0);rwa[Equiv.swap_apply_of_ne_of_ne y h6] at c0
   . exact ⟨v.1,cJ.mp hl',f2 V,lI 1 a (-1),e3 v,fun _ _=>by rw[w1];split_ifs <;> rfl,fun k z=>by
       rw[w1] at z;split_ifs at z
       . exact cJ.mp z
       . exact C k z⟩) (fun w=>by rw[hF w,G6];exact hJ.le_one _)
 refine ⟨by subst hV;exact fn f hf hab m h1,e2,h4,fun l i g h=>by
   by_cases e:l∈V
   . rw[e4 l e,t3]
   . rw[q l i e _ _ (T l i e g (h.resolve_left e)),t3],fun l i g e W=>by rw[q l i e _ _ (S l i e g ((p l i e g).resolve_left (oI.mpr W))),t3],fun v=>by rw[e3 v,t3]⟩
end Doubling
section Descent
variable {κ:Type} [fT κ] [dE κ] {L:Type*} {I₀:O} {r₀ c:ℕ} {f:(κ->Z)->Z} {J:Y κ} {lab:κ->L}
lemma kk {d v8:ℕ} (hf:B4 d f) (hJ:Good I₀ r₀ c f J lab) (hI:0<I₀) (V:J.card=v8) (s:∀ (κ':Type) [fT κ'] [dE κ'] (g:(κ'->Z)->Z) (l:Y κ'),B4 d g->∀ i:κ'->L,Good I₀ r₀ c g l i->l.card<=v8) {S:Y κ} (Q:S.Nonempty) (hS:N (p9 f J) S≠0):∃ (κ':Type) (_:fT κ') (_:dE κ') (g:(κ'->Z)->Z) (l:Y κ') (i:κ'->L),B4 d g/\Good I₀ r₀ c g l i/\l.card=v8 /\∃ T:Y κ',T.Nonempty/\T.card<S.card/\N (p9 g l) T≠0:=by
 have B:∑ j∈J,∑ x∈c2 (a3 (E j (X f))),U S x≠0:=by
  rw[<- eO];intro h0;apply hS;rw[N,h0,me]
 obtain ⟨j,hj,b1⟩:=mL B;obtain ⟨a,ha,b,hb,hab,n⟩:=z8 Q b1;have z:=b6 f a b;have y:=b5 f a b;have m:∀ (k:Z) (l:Y (κ ⊕ a0 f a b k)) (i:κ ⊕ a0 f a b k->L),Good I₀ r₀ c (g9 a b k (a0 f a b k) f) l i ->(∀ w,p9 (g9 a b k (a0 f a b k) f) l w =g9 a b k (a0 f a b k) (p9 f J) w) ->(N (p9 f J) ∅+sG k*N (p9 f J) {a,b})*2^c=l.card:=by
  intro k l i hJ' hF;have A:p9 (g9 a b k (a0 f a b k) f) l=g9 a b k (a0 f a b k) (p9 f J):=funext hF
  have h:=o8 (p9 f J) hab k (z k) (y k) (T:=∅) (nf a) (nf b) (disjoint_empty_left _)
  rw[map_empty,<- A,insert_empty] at h;rw[<- h];exact hJ'.fourier_empty hI
 obtain ⟨hg₁,hJ₁,hFw₁,_,_,_⟩:=gE hf hJ hI hj hab n 1 rfl;obtain ⟨hg₂,hJ₂,hFw₂,_,_,_⟩:=gE hf hJ hI hj hab n (-1) rfl;let J₁:=i2 J (a0 f a b 1) (a0 f a b (-1));let J₂:=i2 J (a0 f a b (-1)) (a0 f a b (-(-1)));have hF₁:∀ w,p9 (g9 a b 1 (a0 f a b 1) f) J₁ w=g9 a b 1 (a0 f a b 1) (p9 f J) w:=fun w=>by have h:=hFw₁ (fun _=>1) w;simp only[oe,ml] at h;rwa[G6]
 have hF₂:∀ w,p9 (g9 a b (-1) (a0 f a b (-1)) f) J₂ w=g9 a b (-1) (a0 f a b (-1)) (p9 f J) w:=fun w=>by have h:=hFw₂ (fun _=>1) w;simp only[oe,ml] at h;rwa[G6]
 have h₀:=hJ.fourier_empty hI;rw[V] at h₀;have h₁:=m 1 J₁ _ hJ₁ hF₁;have h₂:=m (-1) J₂ _ hJ₂ hF₂;have hle₁:(J₁.card:O)<=v8:=by exact_mod_cast s _ _ J₁ hg₁ _ hJ₁
 have hle₂:(J₂.card:O)<=v8:=by exact_mod_cast s _ _ J₂ hg₂ _ hJ₂
 have C:(0:O)<2^c:=by positivity
 rw[j3,ml,add_mul] at h₁;rw[m5,j3,neg_one_mul,add_mul,nc] at h₂;have t:N (p9 f J) {a,b}=0:=by
  have e:N (p9 f J) {a,b}*2^c=0:=mr (by linarith) (by linarith);exact (WK.mp e).resolve_right C.ne'
 have hJ₁M:J₁.card=v8:=by
  rw[t,mn,nj,h₀] at h₁;exact_mod_cast h₁.symm
 have H:({a,b}:Y κ)≠S:=fun h=>hS (h ▸ t);have F:b∈S.erase a:=nN.mpr ⟨hab.symm,hb⟩;obtain ⟨T,W⟩:∃ T,T=(S.erase a).erase b:=⟨_,rfl⟩;have K:a∉T:=fun h =>
  np (oP (W ▸ h)) rfl
 have D:b∉T:=fun h=>np (W ▸ h) rfl;have p:insert a (insert b T)=S:=by rw[W,nl F,nl ha]
 have v:T.card<S.card:=by
  rw[W];exact (oy F).trans (oy ha)
 have u:T.Nonempty:=by
  rw[ma];intro q;apply H;rw[<- p,q,insert_empty]
 by_cases q:N (p9 f J) T=0
 . refine ⟨κ ⊕ a0 f a b 1,WY,WY,_,J₁,_,hg₁,hJ₁,hJ₁M,T.map QX,u.map,by rw[mu];exact v,?_⟩
   have A:p9 (g9 a b 1 (a0 f a b 1) f) J₁=g9 a b 1 (a0 f a b 1) (p9 f J):=funext hF₁
   rw[A];by_cases P:Disjoint T (a0 f a b 1)
   . rw[o8 (p9 f J) hab 1 (z 1) (y 1) K D P,p,q,j3,nd,ml]
     exact hS
   . rw[p6 (p9 f J) hab 1 (z 1) (y 1) K D P,p,q,j3,nd,ml]
     exact oj hS mB
 . exact ⟨κ,WY,WY,f,J,lab,hf,hJ,V,T,u,v,q⟩
end Descent
lemma lc {d:ℕ} {f₀:(ι->Z)->Z} (hf₀:G (X f₀) d) (hN₀:(M f₀).card=R d) {i₀:ι} (hi₀:i₀∈M f₀):∃ (κ:Type) (_:fT κ) (_:dE κ) (f:(κ->Z)->Z) (P:b9 f (a2 (a3 (E i₀ (X f₀)))) (2^a2 (a3 (E i₀ (X f₀))))),G (X f) d/\(M f).card=R d /\(∀ j,e8 f (P.idx j)=e8 f₀ i₀) /\(∀ j,(c3 (E (P.idx j) (X f))).card=(c3 (E i₀ (X f₀))).card):=by
 classical
 set c:=a2 (a3 (E i₀ (X f₀))) with hc;set I₀:=e8 f₀ i₀ with hI₀;set r₀:=(c3 (E i₀ (X f₀))).card with hr₀;have hI:0<I₀:=(C3 f₀ i₀).mpr hi₀;let e:ι ≃ Fin (fc ι):=equivFin ι;let P:ℕ->Prop:=fun m=>∃ (κ:Type) (_:fT κ) (_:dE κ) (f:(κ->Z)->Z) (J:Y κ) (lab:κ->Y (Fin (fc ι))),B4 d f/\Good I₀ r₀ c f J lab/\J.card=m
 have w:P 1:=by
  have h:=iD (comap e f₀) (e i₀);rw[C5,l5,o2] at h;exact ⟨Fin (fc ι),WY,WY,comap e f₀,{e i₀},_,⟨hf₀.comap e,(y8 e f₀).trans hN₀⟩,h,mV _⟩
 have v:∀ m,P m->m<=2^c:=by
  rintro m ⟨κ,_,_,f,J,lab,-,hJ,rfl⟩;exact hJ.card_le hI
 obtain ⟨v8,hM⟩:∃ v8,v8=vA P (2^c):=⟨_,rfl⟩;have p:∀ m,P m->m<=v8:=fun m hm=>by
  rw[hM];exact vt (v m hm) hm
 have b2:P v8:=by
  rw[hM];exact vs (v 1 w) w
 have B:∀ (κ':Type) [fT κ'] [dE κ'] (g:(κ'->Z)->Z) (z:Y κ'),B4 d g->∀ lab':κ'->Y (Fin (fc ι)),Good I₀ r₀ c g z lab'->z.card<=v8:=fun κ' _ _ g z hg lab' hJ' =>
   p _ ⟨κ',WY,WY,g,z,lab',hg,hJ',rfl⟩
 have hQ:∀ s:ℕ,¬ ∃ (κ:Type) (_:fT κ) (_:dE κ) (f:(κ->Z)->Z) (J:Y κ) (lab:κ->Y (Fin (fc ι))),B4 d f/\Good I₀ r₀ c f J lab/\J.card=v8 /\∃ S:Y κ,S.Nonempty/\S.card=s/\N (p9 f J) S≠0:=by
  intro s;induction s using vi with
  | _ s ih =>
   rintro ⟨κ,_,_,f,J,lab,hf,hJ,t,S,F,rfl,hS⟩;obtain ⟨κ',_,_,g,z,lab',hg,hJ',K,T,C,D,hT⟩:=kk hf hJ hI t B F hS
   exact ih T.card D ⟨κ',_,_,g,z,lab',hg,hJ',K,T,C,rfl,hT⟩
 obtain ⟨κ,_,_,f,J,lab,hf,hJ,t⟩:=b2;have H:J.Nonempty:=by
  rw[<- mj,t];exact nu vK (p 1 w)
 have u:∀ x,p9 f J x=1:=by
  refine hJ.one_of_fourier hI H fun S hS=>?_;by_contra b1;exact hQ S.card ⟨κ,_,_,f,J,lab,hf,hJ,t,S,hS,rfl,b1⟩
 have q:J.card=2^c:=by
  have h1:=hJ.fourier_empty hI;have h2:N (p9 f J) ∅=1:=by
   rw[N];simp only[e5,mm,u,mb,mv,m8,lX]
   push_cast;field_simp
  rw[h2,ml] at h1;exact_mod_cast h1.symm
 let n:J ≃ Fin (2^c):=Finset.equivFinOfCardEq q;have a:∀ j,(n.symm j).1∈J:=fun j=>(n.symm j).2;have b:∀ j,(a3 (E (n.symm j).1 (X f))).Nonempty:=fun j =>
  hJ.supp_nonempty hI (a j)
 refine ⟨κ,WY,WY,f, {
   idx:=fun j=>(n.symm j).1
   A:=fun j=>c2 (a3 (E (n.symm j).1 (X f)))
   flat:=fun j=>Q4 (b j)
   eq_hull:=fun j=>rfl
   idx_rel:=fun j => (C3 f _).mp (lt_of_lt_of_eq hI (hJ.infl_eq _ (a j)).symm)
   idx_notMem_eqIdx:=fun j=>by
    rw[J9 (b j),c7]
    rintro ⟨β,hβ,hl⟩;exact notMem_rel_deriv _ _ (XA (Ne.symm hβ) hl (b j))
   pD:=fun j l W=>by
    rw[lL];intro x V L;have hne:(n.symm j).1≠(n.symm l).1:=fun h =>
     W (n.symm.injective (Subtype.ext h))
    have h2:(2:O)<=p9 f J x:=by
     unfold p9
     calc (2:O)=∑ k∈{(n.symm j).1,(n.symm l).1},if x∈c2 (a3 (E k (X f))) then (1:O) else 0:= by
           rw[sum_pair hne,lR V,lR L];norm_num
      _ <= _:= by
           refine lU ?_ fun k _ _=>by split_ifs <;> norm_num
           intro k y;rcases mc.mp y with rfl|y
           . exact a j
           . rw[lN.mp y]
             exact a l
    linarith [hJ.le_one x]
   cover:=fun x=>by
    have h:(∑ k∈J,if x∈c2 (a3 (E k (X f))) then (1:O) else 0)≠0:= by
     have h':=u x;unfold p9 at h';rw[h'];exact oJ
    obtain ⟨k,y,Q⟩:=mL h;refine ⟨n ⟨k,y⟩,?_⟩;show x∈c2 (a3 (E (n.symm (n ⟨k,y⟩)).1 (X f)));rw[Equiv.symm_apply_apply];by_contra hx;exact Q (lS hx)
   eqCount_eq:=fun j=>by
    rw[z2 (b j)];exact hJ.eqCount_eq _ (a j) },hf.1,hf.2,fun j=>hJ.infl_eq _ (a j),fun j=>hJ.card_rel _ (a j)⟩
end
section
namespace Lemma5
lemma eqCount_le_of_subset {S T:Y (ι->Z)} (c:S.Nonempty) (b:S⊆T):a2 T<=a2 S:=by
 have g:=g6 c;have f:=g6 (c.mono b);have e:(c2 S).card<=(c2 T).card:=lM (kp c b);have a:0<(c2 S).card:=mj.mpr (c.mono (d0 S));have d:(c2 S).card*2^a2 T<=(c2 S).card*2^a2 S:=calc (c2 S).card*2^a2 T<=(c2 T).card*2^a2 T:=vg _ e
  _ = (c2 S).card*2^a2 S:=by rw[g,f]
 exact (vn one_lt_two).mp (vr d a)
lemma gF {S:Y (ι->Z)} (b:S.Nonempty) (h:c2 S≠univ):1<=a2 S:=by
 by_contra c;have a:=g6 b;rw[show a2 S=0 by omega,pq,mm] at a;exact h (eq_univ_of_card _ (a.trans m8.symm))
section Prod
def y1 (A:Y (ι->Z)) (B:Y (κ->Z)):Y (ι ⊕ κ->Z):=(A ×ˢ B).map (Equiv.sumArrowEquivProdArrow ι κ Z).symm.toEmbedding
lemma t7 {A:Y (ι->Z)} {B:Y (κ->Z)} {w:ι ⊕ κ->Z}:w∈y1 A B↔(fun a=>w (inl a))∈A/\(fun b=>w (inr b))∈B:=by
 rw[y1,oc,Equiv.symm_symm,mem_product];rfl
lemma jc (A:Y (ι->Z)) (B:Y (κ->Z)):(y1 A B).card=A.card*B.card:=by
 rw[y1,mu,card_product]
lemma aU {A:Y (ι->Z)} {B:Y (κ->Z)} (d:A.Nonempty) (c:B.Nonempty):(y1 A B).Nonempty:=by
 obtain ⟨x,b⟩:=d;obtain ⟨y,a⟩:=c;exact ⟨Sum.elim x y,t7.mpr ⟨b,a⟩⟩
lemma dx {A:Y (ι->Z)} {B:Y (κ->Z)} (i:A.Nonempty) (h:B.Nonempty):c2 (y1 A B)⊆y1 (c2 A) (c2 B):=by
 intro z d;rw[f3] at d;obtain ⟨x₀,hx₀⟩:=i;obtain ⟨y₀,hy₀⟩:=h;rw[t7,f3,f3];constructor
 . intro a b hab x g
   have c:b3 (y1 A B) (inl a) (inl b):=fun w e w' hw' =>
    hab _ (t7.mp e).1 _ (t7.mp hw').1
   exact d _ _ c (Sum.elim x y₀) (t7.mpr ⟨g,hy₀⟩)
 . intro a b hab y f
   have c:b3 (y1 A B) (inr a) (inr b):=fun w e w' hw' =>
    hab _ (t7.mp e).2 _ (t7.mp hw').2
   exact d _ _ c (Sum.elim x₀ y) (t7.mpr ⟨hx₀,f⟩)
lemma eqCount_prodSet {A:Y (ι->Z)} {B:Y (κ->Z)} (c:A.Nonempty) (b:B.Nonempty):a2 A+a2 B<=a2 (y1 A B):=by
 have h:=g6 c;have g:=g6 b;have d:=g6 (aU c b);rw[pf,mE] at d;have f:(c2 (y1 A B)).card<=(c2 A).card*(c2 B).card:= (lM (dx c b)).trans_eq (jc _ _)
 have a:0<(c2 A).card*(c2 B).card:=vJ (mj.mpr (c.mono (d0 A))) (mj.mpr (b.mono (d0 B)))
 have e:(c2 A).card*(c2 B).card*2^(a2 A+a2 B) <=(c2 A).card*(c2 B).card*2^a2 (y1 A B):=calc (c2 A).card*(c2 B).card*2^(a2 A+a2 B) = ((c2 A).card*2^a2 A)*((c2 B).card*2^a2 B):=by ring
  _ = (c2 (y1 A B)).card*2^a2 (y1 A B):=by rw[h,g,d]
  _ <= (c2 A).card*(c2 B).card*2^a2 (y1 A B):=vg _ f
 exact (vn one_lt_two).mp (vr e a)
end Prod
def bv:Y (Fin 2->Z):=univ.filter fun v=>v 0=v 1
lemma bN:bv.Nonempty:=⟨fun _=>1,by simp[bv]⟩
lemma bZ:1<=a2 bv:=by
 refine gF bN fun h=>?_;have a:b3 bv 0 1:=by
  intro x c y b;simp only[bv,lE,lK,mf] at c b;rw[c,b,lZ,lZ]
 have d:(fun j:Fin 2=>if j=0 then (1:Z) else -1)∈c2 bv:=by
  rw[h];exact lK _
 have e:=f3.mp d 0 1 a (fun _=>1) (by simp[bv]);simp at e
section Switch
lemma aV (v7:(κ->Z)->Z) (w:u0 κ->Z) (i:κ) (v:Z):E0 v7 (lI w (inl (inl i)) v) =if w (inr 0)=w (inr 1) then
    w (inr 0)*v7 (lI (fun a=>w (inl (inl a))) i v)
   else w (inr 0)*v7 (fun a=>w (inl (inr a))):=by
 have f:lI w (inl (inl i)) v (inr 0)=w (inr 0):=lF oS _ _
 have e:lI w (inl (inl i)) v (inr 1)=w (inr 1):=lF oS _ _
 have d:(fun a=>lI w (inl (inl i)) v (inl (inl a))) =lI (fun a=>w (inl (inl a))) i v:=by
  funext a;by_cases b:a=i
  . subst b
    simp
  . rw[lF b,lF (by simpa using b)]
 have c:(fun a=>lI w (inl (inl i)) v (inl (inr a))) =fun a=>w (inl (inr a)):=by
  funext a;exact lF (by simp) _ _
 unfold E0;rw[f,e,d,c]
lemma ax (v7:(κ->Z)->Z) (i:κ):a3 (E (inl (inl i)) (X (E0 v7))) ⊆
   y1 (y1 (a3 (E i (X v7))) univ) bv:=by
 intro w a;rw[b4,u8,aV,aV] at a;rw[t7,t7,b4,u8];split_ifs at a with b
 . rw[n3,n3] at a
   refine ⟨⟨fun h=>a ?_,lK _⟩,by simp[bv,b]⟩
   linear_combination sG (w (inr 0))*h
 . rw[sub_self,zero_div] at a
   exact absurd rfl a
end Switch
lemma exists_tree (e:ℕ) (d:1<=e):∃ (κ:Type) (_:fT κ) (_:dE κ) (v7:(κ->Z)->Z) (i:κ),G (X v7) e/\3*2^(e-1)<=(M v7).card+2/\i∈M v7 /\e-1<=a2 (a3 (E i (X v7))):=by
 induction e,d using vd with
 | base =>
  have hrel:()∈M (fun w:Unit->Z=>w ()):=by
   refine mR.mpr ⟨fun _=>1,?_⟩;simp only[mi];exact c9 1
  refine ⟨Unit,WY,WY,fun w=>w (),(),?_,?_,hrel,by simp⟩
  . have h:=i5 ({()}:Y Unit)
    rw[mV] at h;exact h.congr fun x=>by simp[X,i3]
  . have:=mj.mpr ⟨_,hrel⟩
    rw[show (1:ℕ)-1=0 from rfl,pq];omega
 | succ e d ih =>
  obtain ⟨κ,_,_,v7,i,j,hcard,c,hc⟩:=ih;obtain ⟨x,g⟩:=mR.mp c;have hrel:inl (inl i)∈M (E0 v7):=mR.mpr (bK (mR.mp c))
  refine ⟨u0 κ,WY,WY,E0 v7,inl (inl i),eK j,?_,hrel,?_⟩
  . have h:=W3 v7 g
    have k:2^(e+1-1)=2*2^(e-1):=by
     rw[<- pow_succ'];congr 1;omega
    omega
  . have hne:(a3 (E (inl (inl i)) (X (E0 v7)))).Nonempty:=by
     obtain ⟨w,b⟩:=(a5 _ _).mp (mR.mp hrel);exact ⟨w,b4.mpr b⟩
    have a:(a3 (E i (X v7))).Nonempty:=by
     obtain ⟨w,b⟩:=(a5 v7 i).mp (mR.mp c);exact ⟨w,b4.mpr b⟩
    have f:(univ:Y (κ->Z)).Nonempty:=univ_nonempty;have p:=eqCount_le_of_subset hne (ax v7 i);have n:=eqCount_prodSet (aU a f) bN;have m:=eqCount_prodSet a f;have l:=bZ;omega
section NewFun
def flatSign (F:Y (ι->Z)) (x:ι->Z):Z:=∏ b∈univ.filter (fun b=>n5 F b≠b),x b
lemma sgn_flatSign {F:Y (ι->Z)} {x:ι->Z} (a:x∈F):sG (flatSign F x)=j9 F x:=by
 rw[bs a,flatSign];simp only[sG,Units.coe_prod,cast_prod]
def restr (f:(ι->Z)->Z) (F:Y (ι->Z)) (x:ι->Z):O:=if x∈F then X f x else 0
def newFun (f:(ι->Z)->Z) (F:Y (ι->Z)) (v7:(κ->Z)->Z) (w:ι ⊕ κ->Z):Z:=if (fun a=>w (inl a))∈F then
  flatSign F (fun a=>w (inl a))*v7 (fun b=>w (inr b))
 else f (fun a=>w (inl a))
lemma B5 (f:(ι->Z)->Z) (F:Y (ι->Z)) (v7:(κ->Z)->Z) (x:ι->Z) (y:κ->Z):newFun f F v7 (Sum.elim x y)=if x∈F then flatSign F x*v7 y else f x:=rfl
lemma ig {f:(ι->Z)->Z} {F:Y (ι->Z)} (d:k5 F) (v7:(κ->Z)->Z) (w:ι ⊕ κ->Z):X (newFun f F v7) w =(X f (fun a=>w (inl a))-restr f F (fun a=>w (inl a))) +
    j9 F (fun a=>w (inl a))*X v7 (fun b=>w (inr b)):=by
 by_cases c:(fun a=>w (inl a))∈F
 . simp only[X,newFun,restr,lR c,n3,sgn_flatSign c]
   ring
 . simp only[X,newFun,restr,lS c,S8 d c]
   ring
lemma degLE_newFun {f:(ι->Z)->Z} {F:Y (ι->Z)} (c:k5 F) {v7:(κ->Z)->Z} {d e:ℕ} (hf:G (X f) d) (hdeg:G (restr f F) d) (b:G (X v7) e) (a:a2 F+e<=d):G (X (newFun f F v7)) d:=by
 have h:G (fun x=>X f x-restr f F x) d:= (hf.add (hdeg.const_mul (-1))).congr fun x=>by ring
 have g:=(h.comp_embedding (QX:ι ↪ ι ⊕ κ)).add ((((fD F).comp_embedding (QX:ι ↪ ι ⊕ κ)).mul (b.comp_embedding (QY:κ ↪ ι ⊕ κ))).mono a)
 exact g.congr fun w=>(ig c v7 w).symm
lemma rel_newFun_inr {f:(ι->Z)->Z} {F:Y (ι->Z)} (d:k5 F) {v7:(κ->Z)->Z} {b:κ} (c:b∈M v7):inr b∈M (newFun f F v7):=by
 obtain ⟨y,a⟩:=mR.mp c;obtain ⟨x₀,hx₀⟩:=d.1;refine mR.mpr ⟨Sum.elim x₀ y,?_⟩;rw[elim_inr,update_elim_inr,B5,B5,lR hx₀,lR hx₀]
 exact fun h=>a (nq h)
lemma rel_newFun_of_mem_eqIdx {f:(ι->Z)->Z} {F:Y (ι->Z)} (l:k5 F) {v7:(κ->Z)->Z} {y₁ y₂:κ->Z} (k:v7 y₁≠v7 y₂) {j:ι} (i:j∈d2 F):inl j∈M (newFun f F v7):=by
 obtain ⟨b,d,a⟩:=c7.mp i;obtain ⟨x₀,hx₀⟩:=l.1;have c:lI x₀ j (-x₀ j)∉F:=by
  intro h;have e:=a _ h x₀ hx₀;rw[mi,lF d,nc] at e;exact c9 _ e
 obtain ⟨y,g⟩:∃ y,flatSign F x₀*v7 y≠f (lI x₀ j (-x₀ j)):=by
  by_contra h;push Not at h;exact k (nq ((h y₁).trans (h y₂).symm))
 refine mR.mpr ⟨Sum.elim x₀ y,?_⟩;rw[nL,update_elim_inl,B5,B5,lS c,lR hx₀]
 exact fun h=>g h.symm
lemma rel_newFun_of_notMem {f:(ι->Z)->Z} {F:Y (ι->Z)} (i:k5 F) (v7:(κ->Z)->Z) {j:ι} (g:j∉d2 F) (l:j∈M f) (k:j∉c3 (f8 F (restr f F))):inl j∈M (newFun f F v7):=by
 obtain ⟨x,p⟩:=mR.mp l;have c:∀ z,a4 j z∈F↔z∈F:=fun z=>by
  have h:=u1 i.1 g (x:=z);rwa[i.2] at h
 have hφ0:∀ z,z∉F->restr f F z=0:=fun z q=>lS q;have b:x∉F:=by
  intro b;have d:a4 j x∈F:=(c x).mpr b;have s:j9 F (a4 j x)=j9 F x:=y4 F _ _ fun a m=>by
   have e:a≠j:=fun h=>g (h ▸ m);exact lF e _ _
  have r:f8 F (restr f F) (a4 j x)=f8 F (restr f F) x:=D5 _ _ _ fun a m=>by
    have e:a≠j:=fun h=>k (h ▸ m);exact lF e _ _
  have n:=g2 i hφ0 (a4 j x);rw[s,r,<- g2 i hφ0 x] at n;simp only[restr,X,d,b,ou] at n;exact p (l9 n)
 have d:lI x j (-x j)∉F:=(c x).not.mpr b;obtain ⟨y⟩:QW (κ->Z):=⟨fun _=>1⟩;refine mR.mpr ⟨Sum.elim x y,?_⟩;rw[nL,update_elim_inl,B5,B5,lS d,lS b]
 exact p
lemma eP (f:(ι->Z)->Z) (F:Y (ι->Z)) (v7:(κ->Z)->Z) (b:κ) (x:ι->Z) (y:κ->Z):E (inr b) (X (newFun f F v7)) (Sum.elim x y) =if x∈F then sG (flatSign F x)*E b (X v7) y else 0:=by
 rw[u8,u8,update_elim_inr,update_elim_inr,B5,B5]
 split_ifs
 . rw[n3,n3]
   ring
 . ring
lemma supp_deriv_newFun_subset (f:(ι->Z)->Z) (F:Y (ι->Z)) (v7:(κ->Z)->Z) (b:κ):a3 (E (inr b) (X (newFun f F v7)))⊆y1 F (a3 (E b (X v7))):=by
 intro w d;have g:Sum.elim (fun a=>w (inl a)) (fun c=>w (inr c))=w:=elim_comp_inl_inr w
 rw[b4,<- g,eP] at d;rw[t7,b4];by_cases e:(fun a=>w (inl a))∈F
 . rw[lR e] at d
   exact ⟨e,nz d⟩
 . rw[lS e] at d
   exact absurd rfl d
end NewFun
lemma fZ {k c m:ℕ} {α:Type*} [fT α] [dE α] {f:(α->Z)->Z} (hf:G (X f) (k+1)) (P:b9 f c m) (p:k<=c) (j:Fin m):j5 (E (P.idx j) (X f)) (d2 (P.A j)) /\∀ x∈P.A j,E (P.idx j) (X f) x≠0:=by
 have g:=P.flat j;have b:∀ x,x∉P.A j->E (P.idx j) (X f) x=0:=by
  intro x e;by_contra h;apply e;rw[P.eq_hull j];exact d0 _ (b4.mpr h)
 have hdeg:G (E (P.idx j) (X f)) (a2 (P.A j)+0):=by
  rw[P.eqCount_eq j,nj];exact (hf.deriv (P.idx j)).mono (by omega)
 have r:=(y5 g b 0).mp hdeg;have hconst:∀ x,f8 (P.A j) (E (P.idx j) (X f)) x =N (f8 (P.A j) (E (P.idx j) (X f))) ∅:=fun x=>by
  rw[fE (f8 (P.A j) (E (P.idx j) (X f))) x,mo ∅ (fun S _ q=>by rw[r S (mj.mpr (ma.mpr q)),mn]) (by simp),e5,mm]
 have a:∀ x,E (P.idx j) (X f) x =j9 (P.A j) x*N (f8 (P.A j) (E (P.idx j) (X f))) ∅:=fun x=>by
  rw[g2 g b x,hconst x]
 refine ⟨fun x y d=>by rw[a x,a y,y4 (P.A j) x y d],fun x e=>?_⟩
 obtain ⟨y,i⟩:=(a5 f (P.idx j)).mp (mR.mp (P.idx_rel j));rw[a] at i;rw[a];have n:j9 (P.A j) x≠0:=by
  intro h;have l:=Q6 g x;rw[lR e,h] at l;norm_num at l
 exact mC n (nz i)
lemma V0 {k c m:ℕ} {α:Type*} [fT α] [dE α] {f:(α->Z)->Z} (hf:G (X f) (k+1)) (P:b9 f c m) (r:k<=c):(M f).card<=m+2*(m-1):=by
 have i:M f⊆univ.image P.idx∪P.zS:=by
  intro v y;by_contra b;rw[na,oq] at b;obtain ⟨p,q⟩:=b;obtain ⟨x,w⟩:=mR.mp y;obtain ⟨j,e⟩:=P.cover x;have g:v∉d2 (P.A j):=fun h=>q (mY.mpr ⟨j,lK j,h⟩);have hne:P.idx j≠v:=fun h=>p (WW.mpr ⟨j,lK j,h⟩);obtain ⟨n,l⟩:=fZ hf P r j;have d:a4 v x∈P.A j:=by
   have h:=u1 (P.flat j).1 g (x:=x);rw[(P.flat j).2] at h;exact h.mpr e
  have A:E (P.idx j) (X f) (a4 v x)=E (P.idx j) (X f) x:=n _ _ fun a z=>by
    have s:a≠v:=fun h=>g (h ▸ z);exact lF s _ _
  have u:=H5 f (P.idx j) x (l x e);have t:=H5 f (P.idx j) (a4 v x) (l _ d);have B:a4 v x (P.idx j)=x (P.idx j):=lF hne _ _;rw[A,B,<- u] at t;exact w (l9 t)
 calc (M f).card<=(univ.image P.idx∪P.zS).card:=lM i
  _ <= (univ.image P.idx).card+P.zS.card:=mD _ _
  _ <= m+2*(m-1):= by
       have u:(univ.image P.idx).card<=m:=oL.trans (by simp);have t:=P.card_Z_le;omega
lemma upper_of_witness {k:ℕ} {α:Type*} [fT α] [dE α] (g:(α->Z)->Z) (d:G (X g) (k+1)) (e:(M g).card=R (k+1)) {i₀:α} (hi₀:i₀∈M g) (hc:k<=a2 (a3 (E i₀ (X g)))):R (k+1)+2<=3*2^k:=by
 have a:a2 (a3 (E i₀ (X g)))=k:=mr (x9 g d hi₀) hc
 obtain ⟨κ,_,_,f,P,hf,b,-,-⟩:=lc d e hi₀;have h:=V0 hf P hc;rw[b,a] at h;have c:1<=2^k:=vc;omega
end Lemma5
lemma kJ {k:ℕ} (a:∀ j,1<=j->j<=k->R j+2=3*2^(j-1)) (f:(ι->Z)->Z) (hf:G (X f) (k+1)) (hN:(M f).card=R (k+1)) {F:Y (ι->Z)} (e:k5 F) (C:0<a2 F) (B:a2 F<=k) (hdeg:G (fun x=>if x∈F then X f x else 0) (k+1)):R (k+1)+2=2^a2 F*(R (k+1-a2 F)+2):=by
 have n:1<=k:=pd C B;have r:1<=k+1-a2 F:=by omega
 have H:=a (k+1-a2 F) r (by omega);obtain ⟨κ,_,_,v7,i,hG,t,D,b1⟩:=Lemma5.exists_tree (k+1-a2 F) r;have d:G (Lemma5.restr f F) (k+1):=hdeg;have hφ0:∀ x,x∉F->Lemma5.restr f F x=0:=fun x P=>lS P;have S:G (f8 F (Lemma5.restr f F)) (k+1-a2 F):= (y5 e hφ0 _).mp (d.mono (by omega))
 have q:∀ x,X (fun z=>f (t9 F z)*Lemma5.flatSign F (t9 F z)) x =f8 F (Lemma5.restr f F) x:=fun x=>by
  simp only[X,f8,Lemma5.restr,lR (M2 e x),n3,Lemma5.sgn_flatSign (M2 e x)]
 have s:(c3 (f8 F (Lemma5.restr f F))).card<=R (k+1-a2 F):=by
  have u:=cR _ (S.congr fun x=>(q x).symm);rwa[<- eh,funext q] at u
 obtain ⟨y,L⟩:=mR.mp D;have c:G (X (Lemma5.newFun f F v7)) (k+1):=Lemma5.degLE_newFun e hf d hG (by omega)
 have l:((M f) \ c3 (f8 F (Lemma5.restr f F))).disjSum (M v7) ⊆
   M (Lemma5.newFun f F v7):=by
  intro v g;rcases v with j|b
  . rw[pb,lJ] at g
    by_cases p:j∈d2 F
    . exact Lemma5.rel_newFun_of_mem_eqIdx e L p
    . exact Lemma5.rel_newFun_of_notMem e v7 p g.1 g.2
  . rw[pa] at g
    exact Lemma5.rel_newFun_inr e g
 have J:(M (Lemma5.newFun f F v7)).card=R (k+1):=by
  refine mr (cR _ c) ?_;have u:=lM l;rw[card_disjSum] at u;have h2:=le_card_sdiff (c3 (f8 F (Lemma5.restr f F))) (M f);omega
 have hi₀:inr i∈M (Lemma5.newFun f F v7):=Lemma5.rel_newFun_inr e D;have hc:k<=a2 (a3 (E (inr i) (X (Lemma5.newFun f F v7)))):=by
  have hne:(a3 (E (inr i) (X (Lemma5.newFun f F v7)))).Nonempty:=by
   obtain ⟨w,A⟩:=(a5 _ _).mp (mR.mp hi₀);exact ⟨w,b4.mpr A⟩
  have m:(a3 (E i (X v7))).Nonempty:=by
   obtain ⟨w,A⟩:=(a5 v7 i).mp (mR.mp D);exact ⟨w,b4.mpr A⟩
  have u:=Lemma5.eqCount_le_of_subset hne (Lemma5.supp_deriv_newFun_subset f F v7 i);have h2:=Lemma5.eqCount_prodSet e.1 m;omega
 have Q:=Lemma5.upper_of_witness _ c J hi₀ hc;have K:=iB n;have W:=a k n nE;have V:2^a2 F*2^(k+1-a2 F-1)=2^k:=by
  rw[<- mE];congr 1;omega
 have T:2^k=2*2^(k-1):=by
  rw[<- pow_succ'];congr 1;omega
 rw[H]
 calc R (k+1)+2=3*2^k:=by omega
  _ = 2^a2 F*(3*2^(k+1-a2 F-1)):=by rw[<- V];ring
end
section
namespace OddLinear
lemma eq_sum_fourier_singleton_mul_sgn {P:(ι->Z)->O} (hdeg:G P 1) (c:N P ∅=0) (x:ι->Z):P x=∑ j,N P {j}*sG (x j):=by
 have b:univ.map ⟨singleton,singleton_injective⟩⊆(univ:Y (Y ι)):=nh _
 rw[fE P x,<- oR b,sum_map]
 . simp[i3]
 . intro S _ d
   rcases ve 1 S.card with h|h
   . rw[hdeg S h,mn]
   . rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h|h
     . rw[oY.mp h,c,mn]
     . obtain ⟨a,rfl⟩:=card_eq_one.mp h
       exact absurd (mem_map_of_mem _ (lK a)) d
end OddLinear
open OddLinear
lemma eQ {P:(ι->Z)->O} (d:x1 P) (hdeg:G P 1) (a:N P ∅=0):(∀ j:ι,N P {j}≠0->1/2<=|N P {j}|) /\ (∑ j:ι,|N P {j}|)<=1:=by
 refine ⟨fun j f=>?_,?_⟩
 . obtain ⟨z,c⟩:=cp d.isIntValued hdeg {j}
   have b:z≠0:=by
    rintro rfl;exact f (by simpa using c)
   have g:(1:O)<=|(z:O)|:=by
    rw[<- cast_abs];exact_mod_cast one_le_abs b
   rw[<- c,abs_mul,pow_one,abs_two] at g;linarith
 . set x:ι->Z:=fun j=>if 0<=N P {j} then 1 else -1
   have e:P x=∑ j,|N P {j}|:=by
    rw[eq_sum_fourier_singleton_mul_sgn hdeg a x];refine lH rfl fun j _=>?_;by_cases h:0<=N P {j}
    . simp[x,h,abs_of_nonneg h]
    . simp[x,h,abs_of_neg (nv.mp h)]
   rw[<- e];rcases d x with h|h|h <;> rw[h] <;> norm_num
end
section
section Aux
lemma lu (i:ι) (x:ι->Z):a4 i x i=-x i:=by simp[a4]
lemma lv {i j:ι} (h:j≠i) (x:ι->Z):a4 i x j=x j:=lF h _ _
lemma chi_neg (S:Y ι) (x:ι->Z):U S (fun j=>-x j)=(-1)^S.card*U S x:=by
 simp only[U,m5];exact prod_neg _
lemma u5 {φ:(ι->Z)->O} {m:ℕ} (h:∀ S,N φ S≠0->S.card % 2=m % 2) (x:ι->Z):φ (fun j=>-x j)=(-1)^m*φ x:=by
 rw[fE φ (fun j=>-x j),fE φ x,lV];refine lH rfl fun S _=>?_;by_cases a:N φ S=0
 . simp[a]
 . rw[chi_neg,mK (R:=O) S.card,h S a,<-mK]
   ring
lemma P1 (A:Y (ι->Z)) (x:ι->Z):j9 A x^2=∏ b∈univ.filter (fun b=>n5 A b≠b),(1+sG (x b)*sG (g1 A b*x (n5 A b)))/2:=by
 rw[j9,<- prod_pow];refine mq rfl fun b _=>?_
 linear_combination (1/4:O)*ck (x b) + (1/4:O)*ck (g1 A b*x (n5 A b))
lemma M6 {A:Y (ι->Z)} (i:k5 A) {φ:(ι->Z)->O} (hφ:∀ x,x∉A->φ x=0):∑ x,φ x^2=(1/2)^a2 A*∑ x,f8 A φ x^2:=by
 have a:=F4 A (v5:=univ.filter fun b=>n5 A b≠b) (fun b e=>(lE.mp e).2) (g:=fun x=>f8 A φ x^2) fun b e x=>by
   have d:b∉ds A:=fun h=>(lE.mp e).2 (z3.mp h);have h:f8 A φ (a4 b x)=f8 A φ x:=r9 A φ _ _ fun j f =>
    lv (fun c:j=b=>d (c ▸ f)) x
   show f8 A φ (a4 b x)^2=f8 A φ x^2;rw[h]
 rw[<- j1] at a;rw[<- a];refine lH rfl fun x _=>?_;show φ x^2=_*f8 A φ x^2;rw[<- P1 A x,<- oh,<- g2 i hφ x]
end Aux
namespace r4
variable {k:ℕ}
section Params
variable (cfg:r4 k)
lemma deriv1_eq_zero_of_notMem {x:Fin cfg.n->Z} (a:x∉cfg.A):cfg.deriv1 x=0:=by
 by_contra h;exact a (cfg.derivSupp_subset_Aset (b4.mpr h))
lemma eqCount_Aset:a2 cfg.A=cfg.c:=z2 cfg.derivSupp_nonempty
lemma degLE_deriv1:G cfg.deriv1 k:=by
 have h:=cfg.deg.deriv cfg.i;rw[vm] at h;exact h
lemma deriv1_eq_uFlat_mul (x:Fin cfg.n->Z):cfg.deriv1 x=j9 cfg.A x*cfg.P x:=g2 cfg.isFlat_Aset (fun _ a=>cfg.deriv1_eq_zero_of_notMem a) x
lemma degLE_Pfun:G cfg.P cfg.s:=by
 refine (y5 cfg.isFlat_Aset (fun _ a=>cfg.deriv1_eq_zero_of_notMem a)
  cfg.s).mp ?_
 rw[cfg.eqCount_Aset,cfg.cval_add_sval];exact cfg.degLE_deriv1
lemma deriv1_cases (x:Fin cfg.n->Z):cfg.deriv1 x=0\/cfg.deriv1 x=1\/cfg.deriv1 x=-1:=B7 cfg.f cfg.i x
lemma uFlat_lift_sq (x:Fin cfg.n->Z):j9 cfg.A (t9 cfg.A x)^2=1:=by
 have h:=Q6 cfg.isFlat_Aset (t9 cfg.A x);rw[lR (M2 cfg.isFlat_Aset x)] at h;exact h
lemma isTernary_Pfun:x1 cfg.P:=by
 intro x;show cfg.deriv1 (t9 cfg.A x)*j9 cfg.A (t9 cfg.A x)=0 \/
  cfg.deriv1 (t9 cfg.A x)*j9 cfg.A (t9 cfg.A x)=1 \/
  cfg.deriv1 (t9 cfg.A x)*j9 cfg.A (t9 cfg.A x)=-1
 rcases p8 (cfg.uFlat_lift_sq x) with h|h <;>
  rcases cfg.deriv1_cases (t9 cfg.A x) with a|a|a <;>
  simp[h,a]
lemma sum_sq_deriv1:∑ x,cfg.deriv1 x^2=(1/2)^cfg.c*∑ x,cfg.P x^2:=by
 rw[<- cfg.eqCount_Aset];exact M6 cfg.isFlat_Aset fun _ a=>cfg.deriv1_eq_zero_of_notMem a
lemma rval_mul:cfg.r*2^fc (Fin cfg.n)=2^cfg.s*∑ x,cfg.P x^2:=by
 have b:e8 cfg.f cfg.i=(∑ x,cfg.deriv1 x^2)/2^fc (Fin cfg.n):=Q3 cfg.f cfg.i
 have a:(2:O)^k=2^cfg.c*2^cfg.s:=by rw[<- mE,cfg.cval_add_sval]
 have hc:(2:O)^cfg.c*(1/2)^cfg.c=1:=by
  rw[<- oh];norm_num
 show 2^k*e8 cfg.f cfg.i*2^fc (Fin cfg.n)=_;rw[b,mg,div_mul_cancel₀ _ e6,cfg.sum_sq_deriv1,a]
 linear_combination (2^cfg.s*∑ x,cfg.P x^2)*hc
lemma sum_sq_Pfun:∑ x,cfg.P x^2=((univ.filter fun x=>cfg.P x≠0).card:O):=by
 rw[aG,C2 cfg.isTernary_Pfun]
lemma Pfun_ne_zero_of_mem {x:Fin cfg.n->Z} (b:x∈cfg.d):cfg.P x≠0:=by
 have a:cfg.deriv1 x≠0:=b4.mp b;intro h;apply a;rw[cfg.deriv1_eq_uFlat_mul x,h,me]
lemma exists_Pfun_ne_zero:∃ x,cfg.P x≠0:=by
 obtain ⟨x,a⟩:=cfg.derivSupp_nonempty;exact ⟨x,cfg.Pfun_ne_zero_of_mem a⟩
lemma uFlat_ne_zero_of_mem {x:Fin cfg.n->Z} (b:x∈cfg.A):j9 cfg.A x≠0:=by
 intro h;have a:=Q6 cfg.isFlat_Aset x;rw[lR b,h] at a;norm_num at a
lemma toReal_eq_deriv1 {x:Fin cfg.n->Z} (h:cfg.deriv1 x≠0):X cfg.f x=cfg.deriv1 x*sG (x cfg.i):=C1 cfg.f cfg.i x h
lemma not_forall_mem_Aset (e:l0 k):¬ ∀ x∈cfg.A,cfg.deriv1 x≠0:=by
 intro c;have hc:=cfg.cval_le;rcases vl cfg.c with d|d
 . have a:cfg.A=univ:=by
    apply eq_univ_of_card;have s:cfg.A.card*2^cfg.c=2^fc (Fin cfg.n):=g6 cfg.derivSupp_nonempty
    rw[d,pq,mm] at s;rw[s,m8]
   have hne:∀ x,cfg.deriv1 x≠0:=fun x=>c x (by rw[a];exact lK x);obtain ⟨g,q⟩:∃ g:(Fin cfg.n->Z)->Z,∀ x,X g x=cfg.deriv1 x:=⟨fun x=>cfg.f (lI x cfg.i 1),fun x=>by
     have i:=m7 ((k2 cfg.f cfg.i x).mp (hne x));show sG (cfg.f (lI x cfg.i 1))=E cfg.i (X cfg.f) x;rw[u8,i];ring⟩
   have w:=cR g (cfg.degLE_deriv1.congr fun x=>(q x).symm);have f:M cfg.f⊆insert cfg.i (M g):=by
    intro j u;by_cases l:j=cfg.i
    . rw[l]
      exact md _ _
    . refine mh (mR.mpr ?_)
      obtain ⟨x,n⟩:=mR.mp u;refine ⟨x,fun p=>n (l9 ?_)⟩;have B:=cfg.toReal_eq_deriv1 (hne (lI x j (-x j)));have A:=cfg.toReal_eq_deriv1 (hne x);have t:X g (lI x j (-x j))=X g x:=WZ sG p;rw[q,q] at t;have v:lI x j (-x j) cfg.i=x cfg.i:=lF (fun h=>l h.symm) _ _
      show X cfg.f (lI x j (-x j))=X cfg.f x;rw[B,A,t,v]
   have z:=lM f;have s:=op cfg.i (M g);rw[cfg.card_rel] at z;have hf:=e.formula k e.one_le nE;have y:=e.bad;have b:2^k=2*2^(k-1):=by rw[<- pow_succ',show k-1+1=k by have:=e.one_le;omega]
   omega
 . have m:∀ x,(if x∈cfg.A then X cfg.f x else 0) =U {cfg.i} x*cfg.deriv1 x:=by
    intro x;rw[i3];split_ifs with n
    . rw[cfg.toReal_eq_deriv1 (c x n)]
      ring
    . rw[cfg.deriv1_eq_zero_of_notMem n,me]
   have hdeg:G (fun x=>if x∈cfg.A then X cfg.f x else 0) (k+1):=by
    have h:=(i5 {cfg.i}).mul cfg.degLE_deriv1;rw[mV,add_comm] at h;exact h.congr fun x=>(m x).symm
   have r:=kJ e.formula cfg.f cfg.deg cfg.card_rel cfg.isFlat_Aset (by rw[cfg.eqCount_Aset];exact d) (by rw[cfg.eqCount_Aset];exact hc) hdeg
   rw[cfg.eqCount_Aset] at r;have hf:=e.formula (k+1-cfg.c) (by omega) (by omega);rw[hf] at r;have b:2^cfg.c*2^(k+1-cfg.c-1)=2^k:=by rw[<- mE,show cfg.c+(k+1-cfg.c-1)=k by omega]
   have y:=e.bad;have C:R (k+1)+2=3*2^k:=by
    rw[r,<- b];ring
   omega
lemma not_forall_Pfun_ne_zero (b:l0 k):¬ ∀ x,cfg.P x≠0:=fun h =>
 cfg.not_forall_mem_Aset b fun x a=>by
  rw[cfg.deriv1_eq_uFlat_mul x];exact mC (cfg.uFlat_ne_zero_of_mem a) (h x)
lemma one_le_sval (a:l0 k):1<=cfg.s:=by
 by_contra c;have b:G cfg.P 0:=by
  have h:=cfg.degLE_Pfun;rw[show cfg.s=0 by omega] at h;exact h
 have hconst:∀ x,cfg.P x=N cfg.P ∅:=fun x=>by
  rw[fE cfg.P x,mo ∅ (fun S _ a=>by
   rw[b S (mj.mpr (ma.mpr a)),mn]) (by simp),e5,mm]
 obtain ⟨x₀,hx₀⟩:=cfg.exists_Pfun_ne_zero;rw[hconst x₀] at hx₀;exact cfg.not_forall_Pfun_ne_zero a fun x=>by rw[hconst x];exact hx₀
lemma parity_deriv1 {S:Y (Fin cfg.n)} (b:N cfg.deriv1 S≠0):S.card % 2=k % 2:=by
 have h:N (E cfg.i (X cfg.f)) S≠0:=b;rw[q1] at h;split_ifs at h with a
 . exact absurd rfl h
 . have:=r6 cfg.deg cfg.card_rel h
   rw[lP a] at this;omega
lemma parity_Pfun {T:Y (Fin cfg.n)} (e:N cfg.P T≠0):T.card % 2=cfg.s % 2:=by
 have c:T⊆ds cfg.A:=by
  by_contra h;exact e (d1 (r9 cfg.A cfg.deriv1) h)
 have a:Disjoint T (univ.filter fun b=>n5 cfg.A b≠b):=oF.mpr fun b f d=>(lE.mp f).2 (z3.mp (c d))
 have hne:N cfg.deriv1 (T∪univ.filter fun b=>n5 cfg.A b≠b)≠0:=by
  have i:=K9 cfg.A (r9 cfg.A cfg.deriv1) c;have g:N cfg.deriv1 (T∪univ.filter fun b=>n5 cfg.A b≠b) =N (fun x=>j9 cfg.A x*f8 cfg.A cfg.deriv1 x) (T∪univ.filter fun b=>n5 cfg.A b≠b):=by
   congr 1;funext x;exact cfg.deriv1_eq_uFlat_mul x
  rw[g,i];exact mC (mT _ (by norm_num)) e
 have h:=cfg.parity_deriv1 hne;rw[mA a,<- j1,cfg.eqCount_Aset] at h;have:=cfg.cval_add_sval;omega
lemma Pfun_neg (x:Fin cfg.n->Z):cfg.P (fun j=>-x j)=(-1)^cfg.s*cfg.P x:=u5 (fun _ a=>cfg.parity_Pfun a) x
lemma not_linked_supp_Pfun {a b:Fin cfg.n} (hab:a≠b) (h:∀ x y,cfg.P x≠0->cfg.P y≠0->x a*x b=y a*y b):False:=by
 obtain ⟨x₀,hx₀⟩:=cfg.exists_Pfun_ne_zero;have d:∀ a b,a≠b ->(∀ x y,cfg.P x≠0->cfg.P y≠0->x a*x b=y a*y b) ->a∈ds cfg.A:=by
  intro a b hab h;by_contra k;have j:cfg.P (a4 a x₀)=cfg.P x₀:=r9 cfg.A cfg.deriv1 _ _ fun r m =>
    lv (fun i:r=a=>k (i ▸ m)) x₀
  have l:=h (a4 a x₀) x₀ (by rw[j];exact hx₀) hx₀;rw[lu,lv (Ne.symm hab)] at l;exact c9 (x₀ a) (mul_right_cancel l)
 have k:=d a b hab h;have n:=d b a (Ne.symm hab) fun x y g f=>by
  rw[mS (x b),mS (y b)];exact h x y g f
 have e:b3 cfg.d a b:=fun x g y f =>
  h x y (cfg.Pfun_ne_zero_of_mem g) (cfg.Pfun_ne_zero_of_mem f)
 have c:n5 cfg.A a=n5 cfg.A b:=t6.mpr ((u3 cfg.derivSupp_nonempty).mpr e)
 rw[z3.mp k,z3.mp n] at c;exact hab c
lemma three_halves_le_rval (w:l0 k):(3:O)/2<=cfg.r:=by
 obtain ⟨x₀,hx₀⟩:=cfg.exists_Pfun_ne_zero;have g:=a9 (ι:=Fin cfg.n);have v:=cfg.rval_mul;rcases jT cfg.isTernary_Pfun.isIntValued cfg.degLE_Pfun hx₀ with h|h
 . exfalso
   have l:2^cfg.s*(univ.filter fun x=>cfg.P x≠0).card =2^fc (Fin cfg.n):=by
    rw[cfg.sum_sq_Pfun] at h;exact_mod_cast h
   have:QW (Fin cfg.n):=⟨cfg.i⟩;have i:∀ x,cfg.P (fun j=>-x j)≠0↔cfg.P x≠0:=fun x=>by
    rw[cfg.Pfun_neg x];exact ⟨fun n=>nz n,fun n=>mC (mT _ (by norm_num)) n⟩
   obtain ⟨c,Bs,f,rp,C,-,A,-,e,m⟩:=s7 cfg.degLE_Pfun l i
   have H:=cfg.one_le_sval w;obtain ⟨B,d⟩:Bs.Nonempty:=by
    rw[ma]
    rintro rfl;rw[Finset.sum_empty] at e;omega
   have z:=A.1 B d;obtain ⟨a,s,b,r,hab⟩:=one_lt_card.mp (by omega:1<B.card);refine cfg.not_linked_supp_Pfun hab fun x y u t=>?_;have q:w6 ∅ c Bs f x:=by
    by_contra hc;exact u (by rw[m x,lS hc])
   have p:w6 ∅ c Bs f y:=by
    by_contra hc;exact t (by rw[m y,lS hc])
   have F:=q.2 B d a s b r;have D:=p.2 B d a s b r;rw[f7]
   calc x a*y a=f a*x a*(f a*y a):= by
         rw[oO,lZ,ml]
    _ = f b*x b*(f b*y b):=by rw[F,D]
    _ = x b*y b:=by rw[oO,lZ,ml]
 . rw[<- v] at h
   have n:(3/2:O)*2^fc (Fin cfg.n) <=cfg.r*2^fc (Fin cfg.n):=by
    linarith
   exact le_of_mul_le_mul_right n g
lemma two_le_sval (q:l0 k):2<=cfg.s:=by
 have B:=cfg.one_le_sval q;by_contra z;have g:cfg.s=1:=by omega
 have hdeg:G cfg.P 1:=by
  have h:=cfg.degLE_Pfun;rw[g] at h;exact h
 have b:N cfg.P ∅=0:=by
  by_contra h;have:=cfg.parity_Pfun h;rw[g,po] at this;norm_num at this
 obtain ⟨n,s⟩:=eQ cfg.isTernary_Pfun hdeg b;have c:=OddLinear.eq_sum_fourier_singleton_mul_sgn hdeg b;have l:∑ x,cfg.P x^2 =2^fc (Fin cfg.n)*∑ j,N cfg.P {j}^2:=by
  have y:∀ x,cfg.P x^2 =∑ j,N cfg.P {j}*(cfg.P x*U {j} x):=by
   intro x
   calc cfg.P x^2=cfg.P x*∑ j,N cfg.P {j}*sG (x j):= by
         rw[<- c x,sq]
    _ = _:= by
         rw[lV];refine lH rfl fun j _=>?_;rw[i3];ring
  rw[lH rfl fun x _=>y x,mO,lV];refine lH rfl fun j _=>?_;rw[<- lV,j7];ring
 have t:=cfg.rval_mul;rw[g,pow_one,l] at t;have i:=a9 (ι:=Fin cfg.n);have v:cfg.r=2*∑ j,N cfg.P {j}^2:=by
  have r:cfg.r*2^fc (Fin cfg.n) =(2*∑ j,N cfg.P {j}^2)*2^fc (Fin cfg.n):=by
   rw[t];ring
  exact mul_right_cancel₀ i.ne' r
 have w:=cfg.three_halves_le_rval q;by_cases d:∃ j₀,1/2 < |N cfg.P {j₀}|
 . obtain ⟨j₀,hj₀⟩:=d
   have e:∀ j,j≠j₀->N cfg.P {j}=0:=by
    intro j m;by_contra p;have r:=n j p;have A:|N cfg.P {j₀}|+|N cfg.P {j}| <=∑ j,|N cfg.P {j}|:=by
     have u:=lU (nh {j₀,j}) (f:=fun j=>|N cfg.P {j}|) fun _ _ _=>abs_nonneg _
     rw[sum_pair (Ne.symm m)] at u;exact u
    linarith
   apply cfg.not_forall_Pfun_ne_zero q;intro x;rw[c x,mo j₀ (fun j _ m=>by rw[e j m,mn]) (by simp)];refine mC (fun h=>?_) (sgn_ne_zero _);rw[h,abs_zero] at hj₀;linarith
 . have a:∀ j,|N cfg.P {j}|<=1/2:=fun j =>
    le_of_not_gt fun h=>d ⟨j,h⟩
   have r:∑ j,N cfg.P {j}^2<=1/2:=by
    calc ∑ j,N cfg.P {j}^2<=∑ j,1/2*|N cfg.P {j}|:=lY fun j _=>by
          rw[<- sq_abs];nlinarith [a j,abs_nonneg (N cfg.P {j})]
     _ = 1/2*∑ j,|N cfg.P {j}|:=by rw[lV]
     _ <= 1/2:=by linarith
   linarith
lemma rval_le_two_pow:cfg.r<=2^cfg.s:=by
 have c:=cfg.rval_mul;have a:=a9 (ι:=Fin cfg.n);have b:∑ x,cfg.P x^2<=2^fc (Fin cfg.n):=by
  calc ∑ x,cfg.P x^2<=∑ _x:Fin cfg.n->Z,(1:O):=lY fun x _=>by
        rw[cfg.isTernary_Pfun.sq x];split_ifs <;> norm_num
   _ = 2^fc (Fin cfg.n):= by
        rw[mb,mv,m8,lX,mm];norm_num
 have d:cfg.r*2^fc (Fin cfg.n) <=2^cfg.s*2^fc (Fin cfg.n):=by
  rw[c];exact lG b (by positivity)
 exact le_of_mul_le_mul_right d a
lemma hval_le:(cfg.h:O)<=2*cfg.s*cfg.r:=by
 have h:=dn cfg.isTernary_Pfun cfg.degLE_Pfun (c3 cfg.P) (fun j c=>o6.mp c)
 rw[<- cfg.sum_sq_Pfun] at h;have b:=cfg.rval_mul;have a:=a9 (ι:=Fin cfg.n);have d:(cfg.h:O)*2^fc (Fin cfg.n) <=2*cfg.s*cfg.r*2^fc (Fin cfg.n):=by
  calc (cfg.h:O)*2^fc (Fin cfg.n) <= 2^(cfg.s+1)*cfg.s*∑ x,cfg.P x^2:=h
   _ = 2*cfg.s*(2^cfg.s*∑ x,cfg.P x^2):=by ring
   _ = 2*cfg.s*cfg.r*2^fc (Fin cfg.n):= by
        rw[<- b];ring
 exact le_of_mul_le_mul_right d a
lemma card_mul_rval_le:(R (k+1):O)*cfg.r<=(k+1)*2^k:=by
 have hinfl:∀ j,e8 cfg.f j =∑ T:Y (Fin cfg.n),(if j∈T then N (X cfg.f) T^2 else 0):=fun j=>by rw[r7,my]
 have c:((M cfg.f).card:O)*e8 cfg.f cfg.i<=∑ j∈M cfg.f,e8 cfg.f j:=by
  rw[<- lX,<- mb];exact lY fun j a=>cfg.min_infl cfg.f j cfg.deg cfg.card_rel a
 have e:∑ j∈M cfg.f,e8 cfg.f j<=∑ j,e8 cfg.f j:=lU (nh _) fun j _ _=>by
   unfold e8;positivity
 have d:∑ j,e8 cfg.f j<=(k:O)+1:=by
  simp_rw [hinfl];have:=V7 cfg.f cfg.deg;push_cast at this;exact this
 rw[cfg.card_rel] at c;have b:(R (k+1):O)*e8 cfg.f cfg.i<=k+1:=by linarith
 show (R (k+1):O)*(2^k*e8 cfg.f cfg.i)<=(k+1)*2^k
 calc (R (k+1):O)*(2^k*e8 cfg.f cfg.i) = 2^k*((R (k+1):O)*e8 cfg.f cfg.i):=by ring
  _ <= 2^k*(k+1):=lG b (by positivity)
  _ = (k+1)*2^k:=by ring
end Params
lemma params (cfg:r4 k) (a:l0 k):2<=cfg.s/\(3:O)/2<=cfg.r/\cfg.r<=2^cfg.s /\(cfg.h:O)<=2*cfg.s*cfg.r /\(R (k+1):O)*cfg.r<=(k+1)*2^k:=⟨cfg.two_le_sval a,cfg.three_halves_le_rval a,cfg.rval_le_two_pow,cfg.hval_le,cfg.card_mul_rval_le⟩
end r4
end
section
def D6 (f:(ι->Z)->Z) (d:ℕ) (S:Y ι):Prop:=∀ T:Y ι,T.card=d->N (X f) T≠0->(T∩S).Nonempty
def R1 (d:ℕ):ℕ:=sInf {g | ∃ f:(Fin (R d)->Z)->Z,G (X f) d/\M f=univ /\∃ S:Y (Fin (R d)),S.card=g/\D6 f d S}
end
section
namespace Lemma9
def jd (d g:ℕ) (V:ℕ->O):Prop:=2*V 1<=(g:O)-5 /\(∀ j:ℕ,1<=j->j+4<=d->3*V j<=2*(((d:O)-j-1)/2^j) ->V (j+1)<=V j-1+max 0 (3*V j-((d:O)-j-1)/2^j)/2) /\(∀ j:ℕ,1<=j->j+3<=d->0<=V j)
def M7 (g d₀:ℕ):Prop:=∀ d,d₀<=d->∀ V:ℕ->O,jd d g V->False
lemma ay {g d₀ d₁:ℕ} (h:M7 g d₀) (a:d₀<=d₁):M7 g d₁:=fun d hd' V b=>h d (a.trans hd') V b
lemma K2 {d g j:ℕ} {V:ℕ->O} {a b:O} (h:jd d g V) (e:1<=j) (c:j+4<=d) (i:V j<=a) (f:0<=b) (l:3*a<=2*(((d:O)-j-1)/2^j)) (k:3*a-((d:O)-j-1)/2^j<=b):V (j+1)<=a-1+b/2:=by
 have:=h.2.1 j e c (by linarith);have:=max_le f (show 3*V j-((d:O)-j-1)/2^j<=b by linarith);linarith
lemma ga {g:ℕ} (c:g<=6):M7 g 5:=by
 intro d e V h;have:(g:O)<=6:=by exact_mod_cast c
 have:(5:O)<=d:=by exact_mod_cast e
 have f:=K2 h nE (by omega) (a:=1/2) (b:=0) (by linarith [h.1]) nE (by norm_num;linarith) (by norm_num;linarith)
 linarith [h.2.2 2 (by norm_num) (by omega)]
lemma cK:M7 7 6:=by
 intro d b V h;have:(6:O)<=d:=by exact_mod_cast b
 have a:V 1<=1:=by have:=h.1;norm_num at this;linarith
 have e:=K2 h nE (by omega) a (by norm_num:(0:O)<=1) (by norm_num;linarith) (by norm_num;linarith)
 have c:=K2 h (by norm_num) (by omega) (show V 2<=1/2 by linarith) (by norm_num:(0:O)<=3/4) (by norm_num;linarith) (by norm_num;linarith)
 linarith [h.2.2 3 (by norm_num) (by omega)]
lemma gG:M7 8 10:=by
 intro d b V h;have:(10:O)<=d:=by exact_mod_cast b
 have a:V 1<=3/2:=by have:=h.1;norm_num at this;linarith
 have f:=K2 h nE (by omega) a (by norm_num:(0:O)<=1/2) (by norm_num;linarith) (by norm_num;linarith)
 have e:=K2 h (by norm_num) (by omega) (show V 2<=3/4 by linarith) (by norm_num:(0:O)<=1/2) (by norm_num;linarith) (by norm_num;linarith)
 have c:=K2 h (by norm_num) (by omega) (show V 3<=0 by linarith) nE (by norm_num;linarith) (by norm_num;linarith)
 linarith [h.2.2 4 (by norm_num) (by omega)]
lemma az {g d₀:ℕ} (s:3<=g) (hd₀:5<=d₀) (h:M7 g d₀):M7 (g+2) (max (2*d₀ - 1) (3*g-7)):=by
 intro d m V a;have l:(2:O)*d₀<=d+1:=by have:=pd (le_max_left _ _) m;exact_mod_cast (by omega:2*d₀<=d+1)
 have k:(3:O)*g<=d+7:=by have:=pd (le_max_right _ _) m;exact_mod_cast (by omega:3*g<=d+7)
 have hd₀':(5:O)<=d₀:=by exact_mod_cast hd₀
 refine h d₀ nE (fun j=>V (j+1)) ⟨?_,?_,fun j f p=>a.2.2 (j+1) (by omega) (by omega)⟩
 . have b:V 1<=((g:O)-3)/2:=by have:=a.1;push_cast at this;linarith
   have r:=K2 a nE (by omega) b nE (by norm_num;linarith) (by norm_num;linarith);show 2*V (1+1)<=(g:O)-5;linarith
 . intro j f n i
   have c:(0:O)<2^j:=by positivity
   have q:(1:O)<=j:=by exact_mod_cast f
   have hc:((d₀:O)-j-1)/2^j<=((d:O)-((j+1:ℕ):O)-1)/2^(j+1):=by rw[mx,div_le_div_iff₀ c (by positivity)];push_cast;nlinarith
   have t:=a.2.1 (j+1) (by omega) (by omega) (by linarith);have e:=max_le_max (le_refl (0:O)) (show 3*V (j+1)-((d:O)-((j+1:ℕ):O)-1)/2^(j+1) <=3*V (j+1)-((d₀:O)-j-1)/2^j by linarith)
   show V (j+1+1)<=V (j+1)-1+max 0 (3*V (j+1)-((d₀:O)-j-1)/2^j)/2;linarith
lemma ii (m:ℕ):M7 (8+2*m) (9*2^m+1):=by
 induction m with
 | zero=>exact gG
 | succ m ih =>
  have h:=az (by omega) (by have:=vc (n:=m);omega) ih;exact ay (by convert h using 1;omega) (by have:=vL (n:=m);rw[mx];omega)
lemma je (m:ℕ):M7 (9+2*m) (13*2^m+1):=by
 induction m with
 | zero=>exact ay (az (by norm_num) (by norm_num) cK) (by norm_num)
 | succ m ih =>
  have h:=az (by omega) (by have:=vc (n:=m);omega) ih;exact ay (by convert h using 1;omega) (by have:=vL (n:=m);rw[mx];omega)
lemma ij {d g:ℕ} {V:ℕ->O} (i:5<=d) (h:jd d g V):((d:O)+2)^2<2^(g-1):=by
 by_contra c;push Not at c;have a:2^(g-1)<=(d+2)^2:=by exact_mod_cast c
 rcases ve g 7 with f|f
 . exact ga (by omega) d i V h
 obtain ⟨m,rfl|rfl⟩:∃ m,g=7+2*m\/g=8+2*m:=⟨(g-7)/2,by omega⟩
 . rcases m with _|m
   . exact cK d (by nlinarith [show 2^6<=(d+2)^2 by simpa using a]) V h
   . rw[show 7+2*(m+1)=9+2*m by ring] at h a
     refine je m d ?_ V h;by_contra e;push Not at e;have b:2^(9+2*m-1)=256*(2^m)^2:=by rw[show 9+2*m-1=8+2*m by omega,mE,pow_mul'];norm_num
     nlinarith [vB (show d+2<=13*2^m+2 by omega) 2,vc (n:=m),b ▸ a]
 . refine ii m d ?_ V h
   by_contra e;push Not at e;have b:2^(8+2*m-1)=128*(2^m)^2:=by rw[show 8+2*m-1=7+2*m by omega,mE,pow_mul'];norm_num
   nlinarith [vB (show d+2<=9*2^m+2 by omega) 2,vc (n:=m),b ▸ a]
lemma gH (d:ℕ):∃ f:(Fin (R d)->Z)->Z,G (X f) d/\M f=univ:=by
 obtain ⟨n,f,hf,hcard⟩:=eX d;set K:=M f with p;let e:Fin (R d) ≃ {i // i∈K}:= (Fintype.equivFinOfCardEq (by rw[nr,hcard])).symm
 let ext:(Fin (R d)->Z)->(Fin n->Z):=fun y i=>if h:i∈K then y (e.symm ⟨i,h⟩) else 1
 refine ⟨fun y=>f (ext y),?_,?_⟩
 . refine hf.comp_of_degLE_chi ext fun S=>?_
   refine SupportGap.degLE_prod_card S fun i _=>?_;by_cases h:i∈K
   . refine (i5 {e.symm ⟨i,h⟩}).congr fun y=>?_
     simp[ext,h,i3]
   . refine (dC 1 1).congr fun y=>?_
     simp[ext,h,sG]
 . refine eq_univ_of_forall fun m=>?_
   have k:((e m):Fin n)∈M f:=(e m).2;obtain ⟨x,g⟩:=mR.mp k;have b:∀ (z:Fin n->Z) (w:Fin (R d)->Z),(∀ m',w m'=z (e m')) ->f (ext w)=f z:=by
    intro z w j;refine p5 (D:=Kᶜ) disjoint_compl_left fun i l=>?_;have c:i∈K:=by simpa using l
    simp only[ext,nX c,j,Equiv.apply_symm_apply]
   refine mR.mpr ⟨fun m'=>x (e m'),?_⟩;dsimp only;rw[b (lI x _ (-x _)) _ ?_,b x _ (fun _=>rfl)]
   . exact g
   . intro m'
     by_cases a:m'=m
     . subst a
       simp
     . rw[lF a,lF]
       intro h;exact a (e.injective (Subtype.ext h))
lemma kK {d:ℕ} (a:1<=d):∃ f:(Fin (R d)->Z)->Z,G (X f) d/\M f=univ /\∃ S:Y (Fin (R d)),S.card=R1 d/\D6 f d S:=by
 obtain ⟨f,hf,hrel⟩:=gH d;have hne:{g | ∃ f:(Fin (R d)->Z)->Z,G (X f) d/\M f=univ /\∃ S:Y (Fin (R d)),S.card=g/\D6 f d S}.Nonempty:=⟨_,f,hf,hrel,univ,rfl,fun T b _=>by
   rw[inter_univ];exact mj.mp (by omega)⟩
 exact Nat.sInf_mem hne
variable {ι:Type} [fT ι] [dE ι]
def iE (d e:ℕ) (F:(ι->Z)->Z) (T:Y ι):Prop:=G (X F) d/\(M F).card=R d/\∀ c,G (X (c5 F T c)) e
open Classical in
def el (φ:(ι->Z)->O):O:=if ∃ y,d7 φ y then 1 else 0
def dl (F:(ι->Z)->Z) (T:Y ι):O:=(∑ c,el (X (c5 F T c)))/2^fc ι
def k8 (F:(ι->Z)->Z) (T:Y ι):Y ι:=M F \ T
def cL (j:ℕ) (F:(ι->Z)->Z) (T:Y ι):O:=(k8 F T).card/(2^j*dl F T)
def eS (F:(ι->Z)->Z) (T:Y ι) (a:ι):O:=(∑ c,a7 (X (c5 F T c)) a)/2^fc ι
def Wv (d:ℕ) (F:(ι->Z)->Z) (T:Y ι) (a:ι):O:=2^d*eS F T a
def Qv (d:ℕ) (F:(ι->Z)->Z) (T:Y ι):O:=∑ a∈k8 F T,Wv d F T a^2
def gI (d j:ℕ):Set O:={r | ∃ (κ:Type) (_:fT κ) (_:dE κ) (v7:(κ->Z)->Z) (v6:Y κ),iE d (d-j) v7 v6/\cL j v7 v6=r}
def Mx (d j:ℕ):O:=sSup (gI d j)
def Vv (d j:ℕ):O:=(R (d-j):O)-1-Mx d j
def ll (d j:ℕ):Set O:={q | ∃ (κ:Type) (_:fT κ) (_:dE κ) (v7:(κ->Z)->Z) (v6:Y κ),iE d (d-j) v7 v6/\cL j v7 v6=Mx d j/\Qv d v7 v6=q}
lemma cM (K:Y ι) (v7:(ι->Z)->O) (b:∀ x y:ι->Z,(∀ i∈K,x i=y i)->v7 x=v7 y):∑ c,v7 c=2^(fc ι - K.card) *
   ∑ u:{i // i∈K}->Z,v7 (fun i=>if h:i∈K then u ⟨i,h⟩ else 1):=by
 rw[<- (Equiv.piEquivPiSubtypeProd (fun i=>i∈K) (fun _=>Z)).symm.sum_comp,nO,lV]
 refine lH rfl fun u _=>?_;rw[lH rfl fun v _=>b _ (fun i=>if h:i∈K then u ⟨i,h⟩ else 1) (fun i a=>by simp[Equiv.piEquivPiSubtypeProd,a])]
 rw[mb,mv,oM,no,lX];push_cast;congr 2;rw[card_subtype_compl,nr]
lemma cP {α:Type*} [fT α] (f:α->O) (B:ℕ) (hf:∀ a,∃ n:ℕ,f a=n/\n<=B):∃ m:ℕ,∑ a,f a=m/\m<=fc α*B:=by
 choose n c b using hf;refine ⟨∑ a,n a,?_,?_⟩
 . rw[vf]
   exact lH rfl fun a _=>c a
 . calc ∑ a,n a<=∑ _a:α,B:=lY fun a _=>b a
    _=fc α*B:=by rw[mb,mv,nI]
lemma T2 (F:(ι->Z)->Z) (T:Y ι) {c c':ι->Z} (h:∀ i∈T∩M F,c i=c' i):c5 F T c=c5 F T c':=by
 funext x;refine p5 (D:=T \ M F) disjoint_sdiff_self_left fun i d=>?_;simp only[a8];by_cases a:i∈T
 . have b:i∈M F:=by
    by_contra hc;exact d (lJ.mpr ⟨a,hc⟩)
   rw[lR a,lR a,h i (ms.mpr ⟨a,b⟩)]
 . rw[lS a,lS a]
lemma kV (φ:(ι->Z)->O):∃ n:ℕ,el φ=n/\n<=1:=by
 unfold el;split_ifs
 . exact ⟨1,by norm_num,nE⟩
 . exact ⟨0,by norm_num,zero_le_one⟩
lemma em {φ:(ι->Z)->O} {e:ℕ} (hφ:G φ e) (y:ι):∃ n:ℕ,a7 φ y*2^e=n/\n<=2^e:=by
 by_cases a:d7 φ y
 . have b:=d8 hφ y
   refine ⟨2^(e-a1 φ y),?_,vb (by norm_num) (vu _ _)⟩;rw[e9 a];push_cast;rw[show (2:O)^e=2^(e-a1 φ y)*2^a1 φ y by rw[<- mE];congr 1;omega];rw[<- mg,mS ((1/2:O)^_),mg,<- oh];norm_num
 . exact ⟨0,by rw[f5 a,mn,vo],vp _⟩
lemma cQ {b n v5:ℕ} (d:b<=n) (a:b<=v5) (x:O):2^(n-b)*x/2^n=x*2^(v5-b)/2^v5:=by
 rw[div_eq_div_iff (by positivity) (by positivity)];have c:(2:O)^(n-b)*2^v5=2^(v5-b)*2^n:=by
  rw[<- mE,<- mE];congr 1;omega
 calc 2^(n-b)*x*2^v5=x*(2^(n-b)*2^v5):=by ring
  _ = x*(2^(v5-b)*2^n):=by rw[c]
  _ = x*2^(v5-b)*2^n:=by ring
lemma kt {d e:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:iE d e F T):∃ m:ℕ,dl F T=m/2^R d/\m<=2^R d:=by
 set K:=T∩M F with c;have f:K.card<=R d:=h.2.1 ▸ lM nk;have fι:K.card<=fc ι:=oX K;rw[dl,cM K _ (fun x y b=>by rw[T2 F T b])];obtain ⟨m,g,a⟩:=cP _ 1 fun u:{i // i∈K}->Z =>
  kV (X (c5 F T (fun i=>if h:i∈K then u ⟨i,h⟩ else 1)))
 rw[oM,no,nr,mm] at a;refine ⟨m*2^(R d-K.card),?_,?_⟩
 . rw[g,cQ (v5:=R d) fι f]
   push_cast;ring
 . calc m*2^(R d-K.card)<=2^K.card*2^(R d-K.card):=vg _ a
    _=2^R d:=by rw[<- mE];congr 1;omega
lemma ku {d e:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:iE d e F T) (r:e<=d) (a:ι):∃ n:ℕ,Wv d F T a=n/2^R d/\n<=2^(d+R d):=by
 set K:=T∩M F with k;have l:K.card<=R d:=h.2.1 ▸ lM nk;have lι:K.card<=fc ι:=oX K;have b:=cM K (fun c=>a7 (X (c5 F T c)) a*2^e) (fun x y g=>by simp only[T2 F T g])
 obtain ⟨m,q,j⟩:=cP _ (2^e) fun u:{i // i∈K}->Z =>
  em (h.2.2 (fun i=>if h:i∈K then u ⟨i,h⟩ else 1)) a
 rw[oM,no,nr] at j;rw[q,<- nx] at b;refine ⟨m*2^(d-e)*2^(R d-K.card),?_,?_⟩
 . have p:(2:O)^d=2^(d-e)*2^e:=by rw[<- mE];congr 1;omega
   have f:∑ c,a7 (X (c5 F T c)) a =2^(fc ι - K.card)*m/2^e:=by
    rw[eq_div_iff (by positivity),b]
   rw[Wv,eS,f,p];have:=cQ (v5:=R d) lι l (m*2^(d-e):O);push_cast;field_simp;field_simp at this
   linear_combination this
 . calc m*2^(d-e)*2^(R d-K.card)
    <=2^K.card*2^e*2^(d-e)*2^(R d-K.card):=by gcongr
    _=2^(d+R d):=by rw[<- mE,<- mE,<- mE];congr 1;omega
lemma kv {d e:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:iE d e F T) (f:e<=d):∃ s:ℕ,Qv d F T=s/4^R d/\s<=R d*4^(d+R d):=by
 choose n c b using ku h f;refine ⟨∑ a∈k8 F T,n a^2,?_,?_⟩
 . have i:((2:O)^R d)^2=4^R d:=by
    rw[<- pj,mS,pj];norm_num
   rw[Qv,vf,oH];refine lH rfl fun a _=>?_;rw[c a,div_pow,i];push_cast;ring
 . have g:(k8 F T).card<=R d:=h.2.1 ▸ lM mG
   calc ∑ a∈k8 F T,n a^2<=∑ _a∈k8 F T,(2^(d+R d))^2:=lY fun a _=>vB (b a) 2
    _ = (k8 F T).card*4^(d+R d):= by
         rw[mb,nI,<- pj,mS (d+R d),pj];norm_num
    _ <= R d*4^(d+R d):=vg _ g
lemma bO (d j:ℕ):(gI d j).Finite:=by
 refine Set.Finite.subset ((Finset.range (R d+1) ×ˢ Finset.range (2^R d+1)).image
  fun p:ℕ × ℕ=>(p.1:O)/(2^j*((p.2:O)/2^R d))).finite_toSet ?_
 rintro r ⟨κ,_,_,v7,v6,a,rfl⟩;obtain ⟨m,c,b⟩:=kt a;have e:(k8 v7 v6).card<=R d:=a.2.1 ▸ lM mG;simp only[coe_image,Set.mem_image,oQ,mem_product,mem_range];exact ⟨((k8 v7 v6).card,m),⟨by omega,by omega⟩,by rw[cL,c]⟩
lemma fG (d j:ℕ):(ll d j).Finite:=by
 refine Set.Finite.subset ((Finset.range (R d*4^(d+R d)+1)).image
  fun s:ℕ=>(s:O)/4^R d).finite_toSet ?_
 rintro q ⟨κ,_,_,v7,v6,a,-,rfl⟩;obtain ⟨s,c,b⟩:=kv a (vu d j);simp only[coe_image,Set.mem_image,oQ,mem_range];exact ⟨s,by omega,c.symm⟩
lemma aW (d j:ℕ):0<=Mx d j:=by
 refine sSup_nonneg fun r ⟨κ,_,_,v7,v6,_,a⟩=>?_;rw[<- a,cL];have:0<=dl v7 v6:=by
  unfold dl;refine oT (nA fun c _=>?_) (by positivity);unfold el;split_ifs <;> norm_num
 positivity
lemma jF {d j:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:iE d (d-j) F T):cL j F T<=Mx d j:=le_csSup (bO d j).bddAbove ⟨ι,_,_,F,T,h,rfl⟩
structure Good (d j:ℕ) (F:(ι->Z)->Z) (T:Y ι):Prop where
 adm:iE d (d-j) F T
 att:cL j F T=Mx d j
 qmax:∀ (κ:Type) [fT κ] [dE κ] (v7:(κ->Z)->Z) (v6:Y κ),iE d (d-j) v7 v6->cL j v7 v6=Mx d j->Qv d v7 v6<=Qv d F T
lemma fH {d j:ℕ} (c:0<Mx d j):∃ (ι:Type) (_:fT ι) (_:dE ι) (F:(ι->Z)->Z) (T:Y ι),Good d j F T:=by
 have hne:(gI d j).Nonempty:=by
  by_contra h;rw[Set.not_nonempty_iff_eq_empty] at h;rw[Mx,h,sSup_empty] at c;exact lt_irrefl _ c
 obtain ⟨κ,_,_,v7,v6,a,e⟩:=hne.csSup_mem (bO d j);have b:(ll d j).Nonempty:=⟨_,κ,_,_,v7,v6,a,e,rfl⟩;obtain ⟨κ',_,_,G',U',hadm',hr',hq'⟩:=b.csSup_mem (fG d j);refine ⟨κ',_,_,G',U',hadm',hr',fun κ'' _ _ G'' U'' g f=>?_⟩;rw[hq'];exact le_csSup (fG d j).bddAbove ⟨κ'',_,_,G'',U'',g,f,rfl⟩
lemma iF (T:Y ι) (x:ι->Z):a8 T x x=x:=by
 funext i;simp only[a8];split_ifs <;> rfl
lemma bP {T:Y ι} {a:ι} (e:a∉T) (c z:ι->Z):a8 T c (a4 a z)=a4 a (a8 T c z):=by
 funext i;by_cases b:i=a
 . subst b
   simp[a8,a4,e]
 . by_cases d:i∈T
   . simp[a8,a4,d,lF b]
   . simp[a8,a4,d,lF b]
lemma dy {T:Y ι} {a:ι} (e:a∈T) (c z:ι->Z):a8 T c (a4 a z)=a8 T c z:=by
 funext i;by_cases d:i∈T
 . simp[a8,d]
 . have b:i≠a:=fun h=>d (h ▸ e)
   simp[a8,a4,d,lF b]
lemma kw (T A:Y ι) (c c' x:ι->Z):a8 T c (a8 A c' x)=a8 (T∪A) (a8 T c c') x:=by
 funext i;by_cases a:i∈T
 . simp[a8,a]
 . by_cases b:i∈A
   . simp[a8,a,b]
   . simp[a8,a,b]
lemma iG (F:(ι->Z)->Z) (T A:Y ι) (c c':ι->Z):c5 (c5 F T c) A c'=c5 F (T∪A) (a8 T c c'):=by
 funext x;simp only[c5,kw]
lemma en (F:(ι->Z)->Z) (T A:Y ι) (c:ι->Z):c5 F (T∪A) c=c5 (c5 F T c) A c:=by
 rw[iG,iF]
lemma gJ {g:(ι->Z)->Z} {a:ι}:iR g a↔∃ x,g (a4 a x)≠g x:=Iff.rfl
lemma u7 {F:(ι->Z)->Z} {T:Y ι} {c:ι->Z} {a:ι}:a∈M (c5 F T c)↔a∉T/\∃ z,F (a4 a (a8 T c z))≠F (a8 T c z):=by
 rw[mR,gJ];constructor
 . rintro ⟨z,d⟩
   have b:a∉T:=fun b=>d (by simp only[c5,dy b]);exact ⟨b,z,by simpa only [c5,bP b] using d⟩
 . rintro ⟨b,z,d⟩
   exact ⟨z,by simpa only [c5,bP b] using d⟩
lemma x6 (F:(ι->Z)->Z) (T:Y ι) (c:ι->Z):M (c5 F T c)⊆k8 F T:=by
 intro a e;obtain ⟨b,z,d⟩:=u7.mp e;exact lJ.mpr ⟨mR.mpr ⟨_,d⟩,b⟩
lemma L1 (g:(ι->Z)->Z) (A:Y ι) (c:ι->Z):M (c5 g A c)⊆M g:=by
 intro a d;obtain ⟨-,z,b⟩:=u7.mp d;exact mR.mpr ⟨_,b⟩
lemma z4 {F:(ι->Z)->Z} {T:Y ι} {a:ι} (b:a∉T) {x:ι->Z} (c:F (a4 a x)≠F x):a∈M (c5 F T x):=u7.mpr ⟨b,x,by rwa[iF]⟩
lemma H6 {g:(ι->Z)->Z} {e:ℕ} (b:G (X g) e) (A:Y ι) (c:ι->Z):G (X (c5 g A c)) e:=by
 intro v6 d;rw[l3,d6];refine mw fun S a=>?_;simp only[lE,lK,mf] at a;have:v6.card<=S.card:=by
  rw[<- a];exact lM mG
 rw[b S (by omega),mn]
lemma bw (φ:(ι->Z)->O):0<=el φ:=by
 unfold el;split_ifs <;> norm_num
lemma jZ (φ:(ι->Z)->O):el φ<=1:=by
 unfold el;split_ifs <;> norm_num
lemma r1 {g:(ι->Z)->Z} {a:ι} (b:a∈M g):el (X g)=1:=by
 unfold el;rw[lR ⟨a,(b0 g a).mpr b⟩]
lemma A3 {g:(ι->Z)->Z} (h:M g=∅):el (X g)=0:=by
 unfold el;refine lS fun ⟨a,b⟩=>?_;have:=(b0 g a).mp b;rw[h] at this;exact nf a this
lemma ik {g g':(ι->Z)->Z} (h:M g⊆M g'):el (X g)<=el (X g'):=by
 rcases (M g).eq_empty_or_nonempty with c | ⟨a,b⟩
 . rw[A3 c]
   exact bw _
 . rw[r1 b,r1 (h b)]
lemma dk (F:(ι->Z)->Z) (T:Y ι):0<=dl F T:=oT (nA fun c _=>bw _) (by positivity)
lemma iH (F:(ι->Z)->Z) (T:Y ι):dl F T<=1:=by
 rw[dl,oU (by positivity)]
 calc ∑ c,el (X (c5 F T c))<=∑ _c:ι->Z,(1:O):=lY fun c _=>jZ _
  _ = 2^fc ι:=by simp
lemma il {F:(ι->Z)->Z} {T:Y ι} {a:ι} (f:a∈k8 F T):0<dl F T:=by
 obtain ⟨d,b⟩:=lJ.mp f;obtain ⟨x,e⟩:=mR.mp d;refine div_pos (nu ?_ (nB (fun c _=>bw _) (lK x))) (by positivity)
 rw[r1 (z4 b e)];norm_num
lemma dm {d j:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:iE d (d-j) F T):((k8 F T).card:O)<=2^j*dl F T*Mx d j:=by
 rcases (k8 F T).eq_empty_or_nonempty with f | ⟨a,e⟩
 . rw[f,po,vo]
   have:=dk F T;have:=aW d j;positivity
 . have c:=il e
   have b:=jF h;rw[cL,div_le_iff₀ (by positivity)] at b;linarith
lemma Good.dl_pos {d j:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:Good d j F T) (c:0<Mx d j):0<dl F T:=by
 rcases (dk F T).lt_or_eq with a|b
 . exact a
 . have:=h.att
   rw[cL,<- b,me,div_zero] at this;exact absurd this c.ne
lemma Good.card_Y {d j:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:Good d j F T) (b:0<Mx d j):((k8 F T).card:O)=2^j*dl F T*Mx d j:=by
 have a:=h.dl_pos b;have:=h.att;rw[cL,div_eq_iff (by positivity)] at this;linarith
lemma P2 {g:(ι->Z)->Z} {d:ℕ} (b:G (X g) d) {a:ι} (c:a∈M g):(1/2:O)^d<=a7 (X g) a:=by
 rw[e9 ((b0 g a).mpr c)];exact nW (by norm_num) (by norm_num) (d8 b a)
lemma p0 {g:(ι->Z)->Z} {a:ι} (b:a∉M g):a7 (X g) a=0:=f5 fun h=>b ((b0 g a).mp h)
lemma fq {g:(ι->Z)->Z} {e:ℕ} (c:G (X g) e):m9 (X g)<=el (X g)*(R e/2^e):=by
 rcases (M g).eq_empty_or_nonempty with b | ⟨a,d⟩
 . rw[A3 b,mn,m9]
   refine pr (mw fun y _=>p0 ?_);rw[b];exact nf y
 . rw[r1 d,ml]
   exact L3 g c
lemma aX (φ:(ι->Z)->O) (v2:Y ι):∑ a∈v2,a7 φ a<=m9 φ:=sum_le_univ_sum_of_nonneg fun a=>o0 φ a
lemma iI {d e:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:iE d e F T) {a:ι} (f:a∈k8 F T):1<=Wv d F T a:=by
 obtain ⟨c,b⟩:=lJ.mp f;have j:=j6 (X F) T b;have i:=P2 h.1 c;have g:(1/2:O)^d<=eS F T a:=by
  rw[eS,le_div_iff₀ (by positivity)];exact pd (lT i (by positivity)) j
 calc (1:O)=2^d*(1/2)^d:=by rw[<- oh];norm_num
  _ <= 2^d*eS F T a:=lG g (by positivity)
lemma iJ {d e:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:iE d e F T) (f:e<=d):∑ a∈k8 F T,Wv d F T a<=2^(d-e)*dl F T*R e:=by
 have g:(2:O)^d=2^(d-e)*2^e:=by rw[<- mE];congr 1;omega
 have b:∑ a∈k8 F T,∑ c,a7 (X (c5 F T c)) a <=∑ c,el (X (c5 F T c))*(R e/2^e):=by
  rw[mO];exact lY fun c _ => (aX _ _).trans (fq (h.2.2 c))
 simp only[Wv,eS,<- lV,<- oH];rw[dl,g,<- nx] at *;rw[mul_div_assoc',div_le_iff₀ (by positivity)]
 calc 2^(d-e)*2^e*∑ a∈k8 F T,∑ c,a7 (X (c5 F T c)) a <= 2^(d-e)*2^e*((∑ c,el (X (c5 F T c)))*(R e/2^e)):=lG b (by positivity)
  _ = 2^(d-e)*((∑ c,el (X (c5 F T c)))/2^fc ι)*R e *
     2^fc ι:= by
    field_simp
lemma R2 {g:(ι->Z)->Z} {A:Y ι} {c:ι->Z} {v6:Y ι} (b:¬ Disjoint v6 A):N (X (c5 g A c)) v6=0:=by
 rw[l3,d6];refine mw fun S a=>absurd ?_ b;simp only[lE,lK,mf] at a;rw[<- a];exact oE
lemma ka {k:ℕ} (j:l0 k):2*Vv (k+1) 1<=(R1 (k+1):O)-5:=by
 obtain ⟨f,hf,hrel,S,hcard,b⟩:=kK (d:=k+1) (by omega);have g:iE (k+1) (k+1-1) f S:=by
  refine ⟨hf,by rw[hrel,mv,nZ],fun c v6 x=>?_⟩;rcases ve (k+1) v6.card with r|r
  . exact H6 hf S c v6 r
  . have h:v6.card=k+1:=by omega
    by_cases a:Disjoint v6 S
    . rw[s6 f hf S c h a]
      by_contra hne;obtain ⟨i,n⟩:=b v6 h hne;exact lL.mp a (ms.mp n).1 (ms.mp n).2
    . exact R2 a
 have w:=dm g;have e:R1 (k+1)<=R (k+1):=by
  rw[<- hcard];exact (oX S).trans (by rw[nZ])
 have t:((k8 f S).card:O)=R (k+1)-R1 (k+1):=by rw[k8,hrel,card_univ_sdiff,nZ,hcard,va e]
 have s:=iH f S;have p:=dk f S;have y:=aW (k+1) 1;have l:=j.formula k j.one_le nE;have q:=j.bad;have m:2^k=2*2^(k-1):=by
  rw[<- pow_succ'];congr 1;have:=j.one_le;omega
 have v:2*R k+3<=R (k+1):=by omega
 have u:(2:O)*R k+3<=R (k+1):=by exact_mod_cast v
 have z:(2:O)^1*dl f S*Mx (k+1) 1<=2*Mx (k+1) 1:=by
  rw[pow_one];nlinarith
 rw[Vv,show k+1-1=k from rfl];linarith
def gK (e:ℕ) (F:(ι->Z)->Z) (T:Y ι) (S:Y ι):Prop:=S⊆k8 F T/\S.card=e/\∃ c,N (X (c5 F T c)) S≠0
open Classical in
def Iset (d:ℕ) (F:(ι->Z)->Z) (T:Y ι):Y ι:=(k8 F T).filter fun a=>2<=Wv d F T a
open Classical in
def gL (d e:ℕ) (F:(ι->Z)->Z) (T:Y ι):Y ι:=(k8 F T).filter fun a=>∃ S,gK e F T S/\Disjoint S (Iset d F T)/\a∈S
def kL (d e:ℕ) (F:(ι->Z)->Z) (T:Y ι):Prop:=∀ S,gK e F T S->(∀ a∈S,5/4<=Wv d F T a)\/(∃ a∈S,2<=Wv d F T a)
lemma mem_Iset {d:ℕ} {F:(ι->Z)->Z} {T:Y ι} {a:ι}:a∈Iset d F T↔a∈k8 F T/\2<=Wv d F T a:=by
 unfold Iset;rw[lE]
open Classical in
lemma cS {d e:ℕ} {F:(ι->Z)->Z} {T:Y ι} {a:ι}:a∈gL d e F T↔∃ S,gK e F T S/\Disjoint S (Iset d F T)/\a∈S:=by
 unfold gL;rw[lE];exact ⟨fun h=>h.2,fun ⟨S,f,c,b⟩=>⟨f.1 b,S,f,c,b⟩⟩
lemma fI (d:ℕ) (F:(ι->Z)->Z) (T:Y ι):Iset d F T⊆k8 F T:=fun _ a=>(mem_Iset.mp a).1
lemma fJ (d e:ℕ) (F:(ι->Z)->Z) (T:Y ι):gL d e F T⊆k8 F T:=by
 intro a c;obtain ⟨S,f,-,b⟩:=cS.mp c;exact f.1 b
lemma X3 (d e:ℕ) (F:(ι->Z)->Z) (T:Y ι):Disjoint (gL d e F T) (Iset d F T):=by
 rw[lL];intro a g c;obtain ⟨S,-,f,b⟩:=cS.mp g;exact lL.mp f b c
lemma kL.five_fourths {d e:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:kL d e F T) {a:ι} (k:a∈gL d e F T):5/4<=Wv d F T a:=by
 obtain ⟨S,i,g,f⟩:=cS.mp k;rcases h S i with l | ⟨b,c,j⟩
 . exact l a f
 . exact absurd (mem_Iset.mpr ⟨i.1 c,j⟩) (lL.mp g c)
lemma Good.adm' {d j e:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:Good d j F T) (a:e+j=d):iE d e F T:=by
 have:=h.adm;rwa[show d-j=e by omega] at this
lemma lm {k e:ℕ} (c:l0 k) (d:2<=e) (a:e<=k):(R e:O)=2*R (e-1)+2:=by
 have g:=c.formula e (by omega) a;have f:=c.formula (e-1) (by omega) (by omega);have b:2^(e-1)=2*2^(e-1-1):=by
  rw[<- pow_succ'];congr 1;omega
 have:R e=2*R (e-1)+2:=by omega
 exact_mod_cast this
lemma kx {k e:ℕ} (c:l0 k) (b:1<=e) (a:e<=k):(R e:O)=3*2^(e-1)-2:=by
 have d:=c.formula e b a;have:((R e+2:ℕ):O)=((3*2^(e-1):ℕ):O):=by rw[d]
 push_cast at this;linarith
lemma ld {k j e:ℕ} (K:l0 k) (x:e+j=k+1) (P:1<=j) (H:2<=e) {F:(ι->Z)->Z} {T:Y ι} (h:Good (k+1) j F T) (C:0<Mx (k+1) j) {J:Y ι} (u:J⊆gL (k+1) e F T) (hJ:∀ S,gK e F T S->Disjoint S (Iset (k+1) F T)->¬ Disjoint S J):2^(j+1)*dl F T*(Vv (k+1) (j+1)-Vv (k+1) j+1) <=J.card - ∑ a∈gL (k+1) e F T,(Wv (k+1) F T a-1):=by
 set d:=k+1;set v3:=Iset d F T;set L:=gL d e F T;have b:=h.adm' x;have p:iE d (d-(j+1)) F (T∪(v3∪J)):=⟨b.1,b.2.1,fun c v6 Q=>by
  rw[en];have B:=b.2.2 c;rcases ve e v6.card with w|w
  . exact H6 B _ c v6 w
  . by_cases f:Disjoint v6 (v3∪J)
    . rw[s6 (c5 F T c) B (v3∪J) c (by omega) f]
      by_contra hne;exact hJ v6 ⟨fun _ r=>x6 F T c (i8 hne r),by omega,c,hne⟩ (disjoint_union_right.mp f).1 (disjoint_union_right.mp f).2
    . exact R2 f⟩
 have v:=fI d F T;have s:=fJ d e F T;have t:=X3 d e F T;have m:((k8 F (T∪(v3∪J))).card:O)=(k8 F T).card-v3.card-J.card:=by
  rw[show k8 F (T∪(v3∪J))=k8 F T \ (v3∪J) by ext a;simp only[k8,lJ,na];tauto];linarith [show ((k8 F T \ (v3∪J)).card:O)+(v3.card+J.card)=(k8 F T).card by
   exact_mod_cast (mA (ok u t).symm) ▸
    mP (oA v (u.trans s))]
 have q:dl F (T∪(v3∪J))<=dl F T:=by unfold dl;gcongr with c;rw[en F T (v3∪J) c];exact ik (L1 _ _ _)
 have g:((k8 F T).card:O)-v3.card-J.card<=2^(j+1)*dl F T*Mx d (j+1):=by
  have w:=dm p;rw[m] at w;exact w.trans (lT (lG q (by positivity)) (aW d (j+1)))
 have l:=iJ b (by omega:e<=d);rw[show d-e=j by omega] at l;have i:=h.card_Y C;have n:∑ a∈v3,(Wv d F T a-1)+∑ a∈L,(Wv d F T a-1)<=∑ a∈k8 F T,Wv d F T a-(k8 F T).card:=by
  rw[<- sum_union t.symm,<- show ∑ a∈k8 F T,(Wv d F T a-1)=∑ a∈k8 F T,Wv d F T a-(k8 F T).card by rw[mW,mb,lX,mm]];exact lU (oA v s) fun _ r _=>by linarith [iI b r]
 have z:(v3.card:O)<=∑ a∈v3,(Wv d F T a-1):=by rw[nG,vf];exact lY fun _ r=>by have:=(mem_Iset.mp r).2;norm_num;linarith
 have y:=lm K H (by omega:e<=k);rw[show Mx d j=R e-1-Vv d j by rw[Vv,show d-j=e by omega];ring] at i;rw[show Mx d (j+1)=R (e-1)-1-Vv d (j+1) by rw[Vv,show d-(j+1)=e-1 by omega];ring,mx] at g;rw[mx];set D:=(2:O)^j*dl F T;have A:D*R e=2*D*R (e-1)+2*D:=by rw[y];ring
 nlinarith [g,n,z,l,i,A,h.dl_pos C]
lemma sum_sum_glue (T:Y ι) (v7:(ι->Z)->O):∑ c,∑ c',v7 (a8 T c c')=2^fc ι*∑ u,v7 u:=by
 let b:(ι->Z) × (ι->Z) ≃ (ι->Z) × (ι->Z):= {
   toFun:=fun p=>(a8 T p.1 p.2,a8 T p.2 p.1)
   invFun:=fun p=>(a8 T p.1 p.2,a8 T p.2 p.1)
   left_inv:=fun p=>by ext i <;> by_cases a:i∈T <;> simp[a8,a]
   right_inv:=fun p=>by ext i <;> by_cases a:i∈T <;> simp[a8,a] }
 have d:∑ c,∑ c',v7 (a8 T c c')=∑ p:(ι->Z) × (ι->Z),v7 (b p).1:=by
  rw[nO];rfl
 rw[d,b.sum_comp (fun p=>v7 p.1),nO,mO];simp only[mb,mv,m8,lX,lV];push_cast;rfl
lemma eo (F:(ι->Z)->Z) (T A:Y ι) {a:ι} (b:a∉A):∑ c,a7 (X (c5 F T c)) a<=∑ u,a7 (X (c5 F (T∪A) u)) a:=by
 have e:∀ c,a7 (X (c5 F T c)) a*2^fc ι <=∑ c',a7 (X (c5 F (T∪A) (a8 T c c'))) a:=fun c=>by
  have:=j6 (X (c5 F T c)) A b;convert this using 3 with c';rw[<- iG];rfl
 have d:=lY fun c (_:c∈univ)=>e c;rw[sum_sum_glue T (fun u=>a7 (X (c5 F (T∪A) u)) a),<- nx] at d;nlinarith [a9 (ι:=ι)]
lemma aY (g:(ι->Z)->Z) {v2:Y ι} (c:M g⊆v2):m9 (X g)=∑ a∈v2,a7 (X g) a:=by
 rw[m9];refine (oR (nh v2) fun a _ b=>p0 ?_).symm;exact fun h=>b (c h)
lemma ca {e:ℕ} (Q:2<=e) {F:(ι->Z)->Z} {T v3 L L0:Y ι} (hL:∀ v6:Y ι,v6.card=e->(∃ c,N (X (c5 F T c)) v6≠0) ->v6⊆k8 F T->Disjoint v6 v3->v6⊆L) (J:(L0.card:O)<=R e-5) (c:ι->Z) (A:G (X (c5 F T c)) e):2^e*(m9 (X (c5 F (T∪v3) c)) -
   2/5*∑ a∈L \ L0,a7 (X (c5 F (T∪v3) c)) a) <=(R e-2)*el (X (c5 F T c)):=by
 set g:=c5 F T c;set H:=c5 F (T∪v3) c;have m:H=c5 g v3 c:=en F T v3 c;have s:G (X H) e:=by rw[m];exact H6 A v3 c
 have D:(5:O)<=R e:=by linarith [(L0.card).cast_nonneg (α:=O)]
 have u:0<=∑ a∈L \ L0,a7 (X H) a:=nA fun _ _=>o0 _ _;rcases (M H).eq_empty_or_nonempty with K | ⟨y0,k⟩
 . rw[show m9 (X H)=0 by rw[aY H (v2:=∅) (by rw[K]),Finset.sum_empty],mw fun _ _=>p0 (by rw[K];exact nf _)]
   nlinarith [bw (X g)]
 rw[r1 (L1 g v3 c (by rwa[<- m])),mm];by_cases b:∃ y∈M H,a1 (X H) y<e
 . obtain ⟨y,i,v⟩:=b;nlinarith [iQ H Q s i v,pow_pos (ol (α:=O)) e]
 push Not at b;have d:∀ y∈M H,a1 (X H) y=e:=fun y i=>mr (d8 s y) (b y i);have n:(2:O)^e*m9 (X H)=(M H).card:=by rw[<- n7 s,H3 H d]
 have z:M H⊆L:=fun y i=>by
  obtain ⟨v6,t,C,l⟩:=o4 ((b0 H y).mpr i);rw[d y i] at l;have f:v6⊆k8 F (T∪v3):=fun a p=>x6 F (T∪v3) c (i8 C p);have q:Disjoint v6 v3:=lL.mpr fun a j w=>(lJ.mp (f j)).2 (mX _ w);have x:v6⊆k8 F T:=fun a j=>lJ.mpr ⟨(lJ.mp (f j)).1,fun h=>(lJ.mp (f j)).2 (mU _ h)⟩;exact hL v6 l ⟨c,by rwa[m,s6 g A v3 c l q] at C⟩ x q t
 have P:(2:O)^e*∑ a∈L \ L0,a7 (X H) a=((L \ L0)∩M H).card:=by
  rw[show ∑ a∈L \ L0,a7 (X H) a=∑ a∈L \ L0,if a∈M H then (1/2:O)^e else 0 from lH rfl fun a _=>by
   split_ifs with p
   . rw[e9 ((b0 H a).mpr p),d a p]
   . exact p0 p,<-my,mb,nD,lX,oa,<- oh];norm_num
 have r:((M H).card:O)<=R e:=by exact_mod_cast cR H s
 have B:((M H).card:O)<=((L \ L0)∩M H).card+L0.card:=by
  have:M H⊆((L \ L0)∩M H)∪L0:=by
   intro y i;by_cases k:y∈L0
   . exact mX _ k
   . exact mU _ (ms.mpr ⟨lJ.mpr ⟨z i,k⟩,i⟩)
  exact_mod_cast (lM this).trans (mD _ _)
 have:(2:O)^e*(m9 (X H)-2/5*∑ a∈L \ L0,a7 (X H) a) =(M H).card-2/5*((L \ L0)∩M H).card:=by
  rw[<- n,<- P];ring
 rw[this];linarith
lemma kM {k j e:ℕ} (J:e+j=k+1) (he:3<=e) {F:(ι->Z)->Z} {T:Y ι} (h:Good (k+1) j F T) (hM:0<Mx (k+1) j) (hD:kL (k+1) e F T) {i:Y ι} (B:i⊆gL (k+1) e F T) (A:(i.card:O)<=R e-5):∑ a∈i,(Wv (k+1) F T a-1)<=2^j*dl F T*Vv (k+1) j:=by
 set d:=k+1;set v3:=Iset d F T;set L:=gL d e F T;have m:=h.adm' J;have b2:=fI d F T;have z:=fJ d e F T;have r:=X3 d e F T;have Q:∀ a∈k8 F T,1<=Wv d F T a:=fun _ y=>iI m y;set b:ι->O:=fun a=>(if a∈v3 then 0 else 1)-(if a∈L \ i then 2/5 else 0);have n:∀ a,0<=b a:=fun a=>by
  simp only[b];by_cases f:a∈L \ i
  . rw[lS (lL.mp r (lJ.mp f).1),lR f];norm_num
  . rw[lS f];split_ifs <;> norm_num
 set H:=fun u=>c5 F (T∪v3) u;have P:∀ a∈k8 F T,b a*Wv d F T a<=b a*(2^d*((∑ u,a7 (X (H u)) a)/2^fc ι)):=fun a _=>by
  by_cases g:a∈v3
  . have q:a∉L \ i:=fun h'=>lL.mp r (lJ.mp h').1 g
    simp only[b,lR g,lS q,pc,mn,le_refl]
  . exact lG (by rw[Wv,eS];exact lG (ng (eo F T v3 g) (by positivity)) (by positivity)) (n a)
 have v:∀ u,∑ a∈k8 F T,b a*a7 (X (H u)) a=m9 (X (H u))-2/5*∑ a∈L \ i,a7 (X (H u)) a:=fun u=>by
  rw[aY (H u) (v2:=k8 F T \ v3) (fun a y=>by have:=x6 F (T∪v3) u y;simp only[k8,lJ,na] at this ⊢;exact ⟨⟨this.1,fun h'=>this.2 (Or.inl h')⟩,fun h'=>this.2 (Or.inr h')⟩)]
  rw[show ∑ a∈k8 F T \ v3,a7 (X (H u)) a=∑ a∈k8 F T,(if a∈v3 then 0 else 1)*a7 (X (H u)) a by
     simp only[ite_mul,mn,ml];rw[sum_ite,sum_const_zero,nd];refine lH (by ext a;simp[lJ,lE]) fun _ _=>rfl,show ∑ a∈L \ i,a7 (X (H u)) a=∑ a∈k8 F T,(if a∈L \ i then 1 else 0)*a7 (X (H u)) a by
     simp only[ite_mul,ml,mn];rw[<- my];refine lH (by ext a;simp only[lE];exact ⟨fun h'=>⟨z (lJ.mp h').1,h'⟩,fun h'=>h'.2⟩) fun _ _=>rfl,lV,<- mW]
  exact lH rfl fun _ _=>by simp only[b];split_ifs <;> ring
 have w:∀ u,2^e*(m9 (X (H u))-2/5*∑ a∈L \ i,a7 (X (H u)) a)<=(R e-2)*el (X (c5 F T u)):=fun u=>ca (by omega) (fun v6 S ⟨c,hc⟩ V W _ K=>cS.mpr ⟨v6,⟨V,S,c,hc⟩,W,K⟩) A u (m.2.2 u)
 have b1:∑ a∈k8 F T,b a*Wv d F T a<=2^j*dl F T*(R e-2):=by
  refine (lY P).trans ?_;have h2:(2:O)^d=2^j*2^e:=by rw[<- mE];congr 1;omega
  have t:∑ a∈k8 F T,b a*(2^d*((∑ u,a7 (X (H u)) a)/2^fc ι)) =2^j/2^fc ι*∑ u,2^e*(m9 (X (H u))-2/5*∑ a∈L \ i,a7 (X (H u)) a):=by
   simp_rw [show ∀ u,2^e*(m9 (X (H u))-2/5*∑ a∈L \ i,a7 (X (H u)) a)=∑ a∈k8 F T,2^e*(b a*a7 (X (H u)) a) from fun u=>by rw[<- v u,lV]]
   rw[mO,lV];exact lH rfl fun _ _=>by rw[<- lV,<- lV,h2];ring
  rw[t,dl];exact (lG (lY fun u _=>w u) (by positivity)).trans_eq (by rw[<- lV];ring)
 have D:∀ a∈k8 F T,2+2*(if a∈i then Wv d F T a-1 else 0) <=b a*Wv d F T a+Wv d F T a:=fun a y=>by
  have hW:=Q a y;simp only[b];by_cases g:a∈v3
  . have f:a∉L:=fun h'=>lL.mp r h' g
    rw[lR g,lS (fun h'=>f (lJ.mp h').1),lS (fun h'=>f (B h'))];linarith [(mem_Iset.mp g).2]
  . rw[lS g]
    by_cases l:a∈i
    . rw[lS (fun h'=>(lJ.mp h').2 l),lR l];linarith
    . rw[lS l]
      by_cases f:a∈L
      . rw[lR (lJ.mpr ⟨f,l⟩)];linarith [hD.five_fourths f]
      . rw[lS (fun h'=>f (lJ.mp h').1)];linarith
 have p:=iJ m (by omega:e<=d);rw[show d-e=j by omega] at p;have C:=h.card_Y hM;have x:∑ a∈k8 F T,(2+2*(if a∈i then Wv d F T a-1 else 0)) =2*(k8 F T).card+2*∑ a∈i,(Wv d F T a-1):=by
  rw[lO,mb,lX,<- lV,<- my,nD,inter_eq_right.mpr (B.trans z)];ring
 have s:=lY D;rw[x,lO] at s;rw[Vv,show d-j=e by omega];nlinarith
section Pull
variable {κ:Type} [fT κ] [dE κ]
def t8 (e:ι->κ) (y:κ->Z):ι->Z:=fun i=>y (e i)
lemma kN (e:ι->κ) (a:WX e) (S:Y ι) (y:κ->Z):U S (t8 e y)=U (S.map ⟨e,a⟩) y:=by
 rw[U,U,prod_map];rfl
lemma bQ (e:ι->κ) (b:WX e) (a:(ι->Z)->O) (v6:Y κ):N (fun y=>a (t8 e y)) v6 =∑ S∈univ.filter (fun S:Y ι=>S.map ⟨e,b⟩=v6),N a S:=e7 univ (N a) (fun S=>S.map ⟨e,b⟩) (fun y=>by
  rw[fE a (t8 e y)];exact lH rfl fun S _=>by rw[kN e b]) v6
lemma aZ (e:ι->κ) (a:WX e) (b:(ι->Z)->O) (S:Y ι):N (fun y=>b (t8 e y)) (S.map ⟨e,a⟩)=N b S:=by
 rw[bQ e a];have:univ.filter (fun S':Y ι=>S'.map ⟨e,a⟩=S.map ⟨e,a⟩)={S}:=by
  ext S';simp[map_inj]
 rw[this,sum_singleton]
lemma n0 (e:ι->κ) (b:WX e) {a:(ι->Z)->O} {v6:Y κ} (h:N (fun y=>a (t8 e y)) v6≠0):∃ S,S.map ⟨e,b⟩=v6/\N a S≠0:=by
 rw[bQ e b] at h;obtain ⟨S,c,hne⟩:=mL h;exact ⟨S,(lE.mp c).2,hne⟩
lemma kb (e:ι->κ) (c:WX e) {a:(ι->Z)->O} {m:ℕ} (hψ:G a m):G (fun y=>a (t8 e y)) m:=by
 intro v6 b;by_contra hne;obtain ⟨S,rfl,d⟩:=n0 e c hne;rw[mu] at b;exact d (hψ S b)
lemma T3 (e:ι->κ) (a:WX e) (d:(ι->Z)->O) (i:ι):d7 (fun y=>d (t8 e y)) (e i)↔d7 d i:=by
 constructor
 . rintro ⟨v6,b,g⟩
   obtain ⟨S,rfl,f⟩:=n0 e a g;exact ⟨S,(mem_map' ⟨e,a⟩).mp b,f⟩
 . rintro ⟨S,c,f⟩
   exact ⟨S.map ⟨e,a⟩,(mem_map' ⟨e,a⟩).mpr c,by rwa[aZ e a]⟩
lemma bR (e:ι->κ) (f:WX e) (b:(ι->Z)->O) {k:κ} (c:∀ i,e i≠k):¬ d7 (fun y=>b (t8 e y)) k:=by
 rintro ⟨v6,a,g⟩;obtain ⟨S,rfl,-⟩:=n0 e f g;obtain ⟨i,-,d⟩:=mF.mp a;exact c i d
lemma im (e:ι->κ) (a:WX e) (d:(ι->Z)->O) (i:ι):a1 (fun y=>d (t8 e y)) (e i)=a1 d i:=by
 apply mr
 . refine w4 fun v6 b g=>?_
   obtain ⟨S,rfl,f⟩:=n0 e a g;rw[mu];exact d9 ((mem_map' ⟨e,a⟩).mp b) f
 . refine w4 fun S c f=>?_
   rw[<- mu ⟨e,a⟩];exact d9 ((mem_map' ⟨e,a⟩).mpr c) (by rwa[aZ e a])
lemma K3 (e:ι->κ) (a:WX e) (g:(ι->Z)->Z) (i:ι):a7 (X (fun y=>g (t8 e y))) (e i)=a7 (X g) i:=by
 show a7 (fun y=>X g (t8 e y)) (e i)=a7 (X g) i;by_cases h:d7 (X g) i
 . rw[e9 ((T3 e a _ i).mpr h),e9 h,im e a]
 . rw[f5 (fun h'=>h ((T3 e a _ i).mp h')),f5 h]
lemma D1 (e:ι->κ) (b:WX e) (g:(ι->Z)->Z) {k:κ} (a:∀ i,e i≠k):a7 (X (fun y=>g (t8 e y))) k=0:=f5 (bR e b (X g) a)
lemma u6 (e:ι->κ) (a:WX e) (g:(ι->Z)->Z) (i:ι):e i∈M (fun y=>g (t8 e y))↔i∈M g:=by
 rw[<- b0,<- b0];exact T3 e a (X g) i
lemma K4 (e:ι->κ) (b:WX e) (g:(ι->Z)->Z) {k:κ} (a:∀ i,e i≠k):k∉M (fun y=>g (t8 e y)):=by
 rw[<- b0];exact bR e b (X g) a
lemma jG (e:ι->κ) (b:WX e) (g:(ι->Z)->Z):el (X (fun y=>g (t8 e y)))=el (X g):=by
 rcases (M g).eq_empty_or_nonempty with d | ⟨i,c⟩
 . rw[A3 d,A3]
   rw[eq_empty_iff_forall_notMem];intro k a;by_cases h:∃ i,e i=k
   . obtain ⟨i,rfl⟩:=h
     rw[u6 e b,d] at a;exact nf i a
   . push Not at h
     exact K4 e b g h a
 . rw[r1 c,r1 ((u6 e b g i).mpr c)]
lemma ah (e:ι->κ) (b:WX e) {g:(ι->Z)->Z} {m:ℕ} (a:G (X g) m):G (X (fun y=>g (t8 e y))) m:=kb e b a
end Pull
def M8 (T V:Y ι):Y (ι ⊕ V):=T.disjSum (T.subtype (·∈V))
lemma V1 {T V:Y ι} {i:ι}:(inl i:ι ⊕ V)∈M8 T V↔i∈T:=by simp[M8]
lemma eT {T V:Y ι} {v:V}:(inr v:ι ⊕ V)∈M8 T V↔(v:ι)∈T:=by
 simp[M8]
lemma I5 {T V:Y ι} (w y:ι ⊕ V->Z) (i:ι):a8 (M8 T V) w y (inl i)=a8 T (t8 inl w) (t8 inl y) i:=by
 simp only[a8,t8,V1]
lemma r8 (u s:Z) : -u=s↔u≠s:=by rw[lW,neg_eq_iff_eq_neg]
lemma I6 {V:Y ι} {i:ι} (a:i∈V):f2 V i=inr ⟨i,a⟩:=by rw[w1,nX a]
lemma G7 {V:Y ι} {i:ι} (a:i∉V):f2 V i=inl i:=by rw[w1,nP a]
lemma dS {V:Y ι} {i:ι} (c:i∈V) (b:ι):f2 V b≠inl i:=by
 by_cases a:b∈V
 . rw[I6 a]
   exact oS
 . rw[G7 a]
   intro h;exact a (nm h ▸ c)
section DblSect
variable (F:(ι->Z)->Z) {p q:ι} {s:Z} {T V:Y ι}
lemma F8 (c:p∈T) (b:q∈T) {w:ι ⊕ V->Z} (a:w (inl p)*w (inl q)=s):c5 (g9 p q s V F) (M8 T V) w=fun y=>c5 F T (t8 inl w) (t8 inl y):=by
 funext y;have i7:a8 (M8 T V) w y (inl p)*a8 (M8 T V) w y (inl q)=s:=by
  rw[I5,I5];simpa[a8,t8,c,b] using a
 simp only[c5];rw[d4 F i7];congr 1;funext i;exact I5 w y i
lemma eU (d:p∈T) (w y:ι ⊕ V->Z):c1 p V (a8 (M8 T V) w y)=a8 T (c1 p V w) (t8 (f2 V) y):=by
 funext i;by_cases a:i∈V
 . rw[g3 p _ a]
   by_cases b:i∈T
   . simp[a8,eT,b,g3 p w a]
   . simp[a8,eT,b,t8,I6 a]
 . by_cases c:i=p
   . subst c
     rw[k6 a];simp[a8,V1,d,k6 a]
   . rw[c4 _ a c]
     by_cases b:i∈T
     . simp[a8,V1,b,c4 w a c]
     . simp[a8,V1,b,t8,G7 a]
lemma F9 (a:p∈T) (c:q∈T) {w:ι ⊕ V->Z} (b:w (inl p)*w (inl q)≠s):c5 (g9 p q s V F) (M8 T V) w =fun y=>c5 F T (c1 p V w) (t8 (f2 V) y):=by
 funext y;have i7:a8 (M8 T V) w y (inl p)*a8 (M8 T V) w y (inl q)≠s:=by
  rw[I5,I5];simpa[a8,t8,a,c] using b
 simp only[c5];rw[f1 F i7,eU a]
lemma eV (c:p≠q) (f:p∈T) (e:q∈T) (d:p∉V) (b:q∉V) (Φ:((ι ⊕ V->Z)->Z)->O):∑ w,Φ (c5 (g9 p q s V F) (M8 T V) w) =2^V.card*∑ x:ι->Z,if x p*x q=s then
    Φ (fun y=>c5 F T x (t8 inl y))+Φ (fun y=>c5 F T x (t8 (f2 V) y))
   else 0:=by
 have j:∀ w:ι ⊕ V->Z,Φ (c5 (g9 p q s V F) (M8 T V) w) =(if w (inl p)*w (inl q)=s then
    Φ (fun y=>c5 F T (t8 inl w) (t8 inl y)) else 0) + (if w (inl p)*w (inl q)=s then 0 else
    Φ (fun y=>c5 F T (c1 p V w) (t8 (f2 V) y))):=by
  intro w;by_cases a:w (inl p)*w (inl q)=s
  . rw[F8 F f e a,lR a,lR a,nj]
  . rw[F9 F f e a,lS a,lS a,nd]
 have i:∑ w:ι ⊕ V->Z,(if w (inl p)*w (inl q)=s then
   Φ (fun y=>c5 F T (t8 inl w) (t8 inl y)) else 0) =2^V.card*∑ x:ι->Z,(if x p*x q=s then
    Φ (fun y=>c5 F T x (t8 inl y)) else 0):=D0 V (fun x=>if x p*x q=s then
   Φ (fun y=>c5 F T x (t8 inl y)) else 0)
 have h:∑ w:ι ⊕ V->Z,(if w (inl p)*w (inl q)=s then 0 else
   Φ (fun y=>c5 F T (c1 p V w) (t8 (f2 V) y))) =∑ w:ι ⊕ V->Z,(if w (inl p)*w (inl q)=s then
    Φ (fun y=>c5 F T (t8 inl w) (t8 (f2 V) y)) else 0):=by
  refine (W9 c d b (fun u x=>if u=s then 0 else
   Φ (fun y=>c5 F T x (t8 (f2 V) y)))).trans ?_
  refine lH rfl fun w _=>?_;by_cases a:w (inl p)*w (inl q)=s
  . have : -(w (inl p)*w (inl q))≠s:=by
     rw[Ne,r8,oI];exact a
    show (if -(w (inl p)*w (inl q))=s then 0 else _)=_;rw[lS this,lR a];rfl
  . have : -(w (inl p)*w (inl q))=s:=(r8 _ _).mpr a
    show (if -(w (inl p)*w (inl q))=s then 0 else _)=_;rw[lR this,lS a]
 have g:∑ w:ι ⊕ V->Z,(if w (inl p)*w (inl q)=s then
   Φ (fun y=>c5 F T (t8 inl w) (t8 (f2 V) y)) else 0) =2^V.card*∑ x:ι->Z,(if x p*x q=s then
    Φ (fun y=>c5 F T x (t8 (f2 V) y)) else 0):=D0 V (fun x=>if x p*x q=s then
   Φ (fun y=>c5 F T x (t8 (f2 V) y)) else 0)
 rw[lH rfl fun w _=>j w,lO,i,h,g,<- mul_add,<- lO];congr 1;refine lH rfl fun x _=>?_;split_ifs <;> ring
end DblSect
lemma eW {F:(ι->Z)->Z} {T:Y ι} {a:ι}:a∈k8 F T↔∃ c,a∈M (c5 F T c):=by
 constructor
 . intro f
   obtain ⟨d,b⟩:=lJ.mp f;obtain ⟨x,e⟩:=mR.mp d;exact ⟨x,z4 b e⟩
 . rintro ⟨c,hc⟩
   exact x6 F T c hc
open Classical in
def Zs (F:(ι->Z)->Z) (T:Y ι) (p q:ι) (s:Z):Y ι:=univ.filter fun i=>∃ x:ι->Z,x p*x q=s/\i∈M (c5 F T x)
open Classical in
lemma X4 {F:(ι->Z)->Z} {T:Y ι} {p q:ι} {s:Z} {i:ι}:i∈Zs F T p q s↔∃ x:ι->Z,x p*x q=s/\i∈M (c5 F T x):=by
 unfold Zs;rw[lE];exact and_iff_right (lK i)
lemma ba (F:(ι->Z)->Z) (T:Y ι) (p q:ι) (s:Z):Zs F T p q s⊆k8 F T:=fun i b=>by
 obtain ⟨x,-,a⟩:=X4.mp b;exact x6 F T x a
lemma io (F:(ι->Z)->Z) (T:Y ι) (p q:ι):k8 F T=Zs F T p q 1∪Zs F T p q (-1):=by
 ext i;rw[na,eW,X4,X4];constructor
 . rintro ⟨c,hc⟩
   rcases lQ (c p*c q) with h|h
   . exact Or.inl ⟨c,h,hc⟩
   . exact Or.inr ⟨c,h,hc⟩
 . rintro (⟨c,-,hc⟩ | ⟨c,-,hc⟩) <;> exact ⟨c,hc⟩
lemma E1 {F:(ι->Z)->Z} {T:Y ι} {p q:ι} (c:p≠q) (g:p∈T) (f:q∈T) (s:Z) {i:ι} (a:i∉T):i∈M (c6 p q s F)↔i∈Zs F T p q s:=by
 have e:i≠p:=fun h=>a (h ▸ g);have d:i≠q:=fun h=>a (h ▸ f);rw[mR,j2 F c s e d,X4];constructor
 . rintro ⟨x,b,hne⟩
   exact ⟨x,b,z4 a hne⟩
 . rintro ⟨x,b,hrel⟩
   obtain ⟨-,z,j⟩:=u7.mp hrel;refine ⟨a8 T x z,?_,j⟩;simpa[a8,g,f] using b
lemma G0 {F:(ι->Z)->Z} {T:Y ι} {p q:ι} (b:p≠q) (d:p∈T) (c:q∈T) (s:Z) {i:ι} (a:i∉T):i∈a0 F p q s↔i∈Zs F T p q s/\i∉Zs F T p q (-s):=by
 have f:i≠p:=fun h=>a (h ▸ d);have e:i≠q:=fun h=>a (h ▸ c);rw[<- E1 b d c s a,<- E1 b d c (-s) a];simp[a0,f,e]
def i7 (F:(ι->Z)->Z) (T:Y ι) (p q:ι) (s:Z) (a:ι):O:=(∑ x:ι->Z,if x p*x q=s then a7 (X (c5 F T x)) a else 0) /
  2^fc ι
lemma D7 {F:(ι->Z)->Z} {T:Y ι} {p q:ι} {s:Z} {a:ι} (c:a∉Zs F T p q s):i7 F T p q s a=0:=by
 rw[i7];refine div_eq_zero_iff.mpr (Or.inl (mw fun x _=>?_));split_ifs with b
 . exact p0 fun h=>c (X4.mpr ⟨x,b,h⟩)
 . rfl
lemma cT (u:Z) (A:O):A=(if u=1 then A else 0)+(if u=-1 then A else 0):=by
 rcases lQ u with rfl|rfl
 . rw[lR rfl,lS (d5 1),nj]
 . rw[lS (c9 1),lR rfl,nd]
lemma dT (F:(ι->Z)->Z) (T:Y ι) (p q:ι) (a:ι):eS F T a=i7 F T p q 1 a+i7 F T p q (-1) a:=by
 rw[eS,i7,i7,<- add_div,<- lO];congr 1;exact lH rfl fun x _=>cT _ _
lemma jH (F:(ι->Z)->Z) (T:Y ι) (p q:ι):dl F T=(∑ x:ι->Z,if x p*x q=1 then el (X (c5 F T x)) else 0) /
    2^fc ι + (∑ x:ι->Z,if x p*x q=-1 then el (X (c5 F T x)) else 0) /
    2^fc ι:=by
 rw[dl,<- add_div,<- lO];congr 1;exact lH rfl fun x _=>cT _ _
section DblData
variable (F:(ι->Z)->Z) {p q:ι} {s:Z} {T V:Y ι}
lemma jI (c:p≠q) (f:p∈T) (e:q∈T) (d:p∉V) (g:q∉V):k8 (g9 p q s V F) (M8 T V) =(Zs F T p q s).disjSum ((Zs F T p q s).subtype (·∈V)):=by
 ext k;rw[eW];rcases k with i|v
 . rw[pb,X4]
   constructor
   . rintro ⟨w,a⟩
     by_cases b:w (inl p)*w (inl q)=s
     . rw[F8 F f e b] at a
       exact ⟨t8 inl w,b,(u6 inl nm _ i).mp a⟩
     . rw[F9 F f e b] at a
       by_cases j:i∈V
       . exact absurd a (K4 (f2 V) (f2 V).injective _ (dS j))
       . rw[<- G7 j] at a
         refine ⟨c1 p V w,?_,(u6 (f2 V) (f2 V).injective _ i).mp a⟩;rw[g7 c d g];exact (r8 _ _).mpr b
   . rintro ⟨x,l,hrel⟩
     refine ⟨Sum.elim x fun _=>1,?_⟩;have b:(Sum.elim x fun _=>1:ι ⊕ V->Z) (inl p) * (Sum.elim x fun _=>1:ι ⊕ V->Z) (inl q)=s:=l
     rw[F8 F f e b];exact (u6 inl nm (c5 F T x) i).mpr hrel
 . rw[pa,mem_subtype,X4]
   constructor
   . rintro ⟨w,a⟩
     by_cases b:w (inl p)*w (inl q)=s
     . rw[F8 F f e b] at a
       exact absurd a (K4 inl nm _
        fun i h=>nU h)
     . rw[F9 F f e b] at a
       have m:f2 V v=inr v:=I6 v.2;rw[<- m] at a;refine ⟨c1 p V w,?_,(u6 (f2 V) (f2 V).injective _ v).mp a⟩;rw[g7 c d g];exact (r8 _ _).mpr b
   . rintro ⟨x,l,hrel⟩
     refine ⟨Sum.elim (lI x p (-x p)) fun k=>x k,?_⟩;have b:(Sum.elim (lI x p (-x p)) fun k=>x k:ι ⊕ V->Z) (inl p) * (Sum.elim (lI x p (-x p)) fun k=>x k:ι ⊕ V->Z) (inl q)≠s:=by
      rw[nL,nL,mi,lF c.symm,nc,l]
      exact c9 s
     rw[F9 F f e b,eM d];have m:f2 V v=inr v:=I6 v.2;rw[<- m];exact (u6 (f2 V) (f2 V).injective (c5 F T x) v).mpr hrel
lemma jJ (b:p≠q) (e:p∈T) (d:q∈T) (c:p∉V) (a:q∉V) (k:ι ⊕ V):eS (g9 p q s V F) (M8 T V) k =(∑ x:ι->Z,if x p*x q=s then
    a7 (X (fun y=>c5 F T x (t8 inl y))) k +
     a7 (X (fun y=>c5 F T x (t8 (f2 V) y))) k else 0) /
    2^fc ι:=by
 rw[eS,eV F b e d c a (fun g=>a7 (X g) k),pf,nr,mE]
 field_simp
lemma jf (c:p≠q) (f:p∈T) (e:q∈T) (d:p∉V) (b:q∉V) (i:ι):eS (g9 p q s V F) (M8 T V) (inl i) =(if i∈V then 1 else 2)*i7 F T p q s i:=by
 rw[jJ F c f e d b,i7,mul_div_assoc',lV];congr 1;refine lH rfl fun x _=>?_;have h:a7 (X (fun y:ι ⊕ V->Z=>c5 F T x (t8 inl y))) (inl i) =a7 (X (c5 F T x)) i:=K3 inl nm _ i
 have g:a7 (X (fun y=>c5 F T x (t8 (f2 V) y))) (inl i) =if i∈V then 0 else a7 (X (c5 F T x)) i:=by
  split_ifs with a
  . exact D1 (f2 V) (f2 V).injective _ (dS a)
  . rw[<- G7 a]
    exact K3 (f2 V) (f2 V).injective _ i
 rw[h,g];split_ifs <;> ring
lemma jg (b:p≠q) (e:p∈T) (d:q∈T) (c:p∉V) (a:q∉V) (v:V):eS (g9 p q s V F) (M8 T V) (inr v)=i7 F T p q s v:=by
 rw[jJ F b e d c a,i7];congr 1;refine lH rfl fun x _=>?_;have g:a7 (X (fun y:ι ⊕ V->Z=>c5 F T x (t8 inl y))) (inr v)=0:=D1 inl nm _ fun i h=>nU h
 have f:a7 (X (fun y=>c5 F T x (t8 (f2 V) y))) (inr v) =a7 (X (c5 F T x)) v:=by
  rw[<- I6 v.2];exact K3 (f2 V) (f2 V).injective _ v
 rw[g,f,nd]
lemma lf (b:p≠q) (e:p∈T) (d:q∈T) (c:p∉V) (a:q∉V):dl (g9 p q s V F) (M8 T V) =2*((∑ x:ι->Z,if x p*x q=s then el (X (c5 F T x)) else 0) /
    2^fc ι):=by
 rw[dl,eV F b e d c a (fun g=>el (X g)),pf,nr,mE]
 have:∀ x:ι->Z,(if x p*x q=s then
   el (X fun y=>c5 F T x (t8 inl y)) +
    el (X fun y=>c5 F T x (t8 (f2 V) y)) else 0) =2*(if x p*x q=s then el (X (c5 F T x)) else 0):=fun x=>by
  rw[jG (inl:ι->ι ⊕ V) nm,jG (f2 V) (f2 V).injective]
  split_ifs <;> ring
 rw[lH rfl fun x _=>this x,<- lV];field_simp
end DblData
lemma kW {d e:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:iE d e F T) {p q:ι} (a:p≠q) (g:p∈T) (f:q∈T) (s:Z) (hne:(a0 F p q s).Nonempty):iE d e (g9 p q s (a0 F p q s) F) (M8 T (a0 F p q s)):=by
 have b:=b6 F p q s;refine ⟨fm F h.1 a s b (b5 F p q s) (s0 F p q s), (fn F ⟨h.1,h.2.1⟩ a s hne).2,fun w=>?_⟩
 by_cases c:w (inl p)*w (inl q)=s
 . rw[F8 F g f c]
   exact ah inl nm (h.2.2 _)
 . rw[F9 F g f c]
   exact ah (f2 _) (f2 _).injective (h.2.2 _)
lemma P3 {F:(ι->Z)->Z} {T:Y ι} {p q:ι} {s:Z} {i:ι} (a:i∈Zs F T p q s):i∉T:=(lJ.mp (ba F T p q s a)).2
lemma lg {d:ℕ} (F:(ι->Z)->Z) {p q:ι} (b:p≠q) {s:Z} {T V:Y ι} (f:p∈T) (e:q∈T) (c:p∉V) (a:q∉V):Qv d (g9 p q s V F) (M8 T V) =∑ i∈Zs F T p q s,(2^d*((if i∈V then 1 else 2)*i7 F T p q s i))^2 +
   ∑ i∈(Zs F T p q s).filter (·∈V),(2^d*i7 F T p q s i)^2:=by
 rw[Qv,jI F b f e c a,sum_disjSum];congr 1
 . refine lH rfl fun i _=>?_
   rw[Wv,jf F b f e c a]
 . rw[<- sum_subtype_eq_sum_filter]
   refine lH rfl fun v _=>?_;rw[Wv,jg F b f e c a]
lemma ip (F:(ι->Z)->Z) {p q:ι} (b:p≠q) {s:Z} {T V:Y ι} (e:p∈T) (d:q∈T) (c:p∉V) (a:q∉V):(k8 (g9 p q s V F) (M8 T V)).card =(Zs F T p q s).card+((Zs F T p q s).filter (·∈V)).card:=by
 rw[jI F b e d c a,card_disjSum,card_subtype]
lemma iq {d j:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:Good d j F T) {κ:Type} [fT κ] [dE κ] {v7:(κ->Z)->Z} {v6:Y κ} (c:iE d (d-j) v7 v6) (hc:((k8 v7 v6).card:O)=2^j*dl v7 v6*Mx d j):Qv d v7 v6<=Qv d F T:=by
 rcases (dk v7 v6).lt_or_eq with b|e
 . refine h.qmax κ v7 v6 c ?_
   rw[cL,hc,mul_div_cancel_left₀ _ (mul_pos (by positivity) b).ne']
 . rw[<- e,me,mn,Nat.cast_eq_zero,oY] at hc
   rw[Qv,hc,Finset.sum_empty];exact nA fun a _=>mZ _
lemma kl {d j:ℕ} {F:(ι->Z)->Z} {T:Y ι} (h:Good d j F T) (hM:0<Mx d j) {p q:ι} (b:p≠q) (w:p∈T) (v:q∈T) {σ:Z} (hV:(a0 F p q σ).Nonempty) {a:ι} (H:a∈Zs F T p q 1) (W:a∈Zs F T p q (-1)):i7 F T p q 1 a=i7 F T p q (-1) a:=by
 have m:=h.adm;have P:=M5 F ⟨m.1,m.2.1⟩ b;have hne:∀ s:Z,(a0 F p q s).Nonempty:=fun s=>by
  have:=mj.mpr hV;rw[<- mj];rcases lQ σ with rfl|rfl <;> rcases lQ s with rfl|rfl <;> omega
 have C:=fun s=>b6 F p q s;have B:=fun s=>b5 F p q s;have f:=fun s=>kW m b w v s (hne s);have D:∀ s:Z,(Zs F T p q s).filter (·∈a0 F p q s)=Zs F T p q s \ Zs F T p q (-s):=fun s=>by
  ext i;rw[lE,lJ];exact ⟨fun ⟨g,Q⟩=>⟨g,((G0 b w v s (P3 g)).mp Q).2⟩,fun ⟨g,hi'⟩=>⟨g,(G0 b w v s (P3 g)).mpr ⟨g,hi'⟩⟩⟩
 have k:∀ s:Z,((k8 (g9 p q s (a0 F p q s) F) (M8 T (a0 F p q s))).card:O) =(Zs F T p q s).card+(Zs F T p q s \ Zs F T p q (-s)).card:=fun s=>by
  rw[ip F b w v (C s) (B s),D s];push_cast;ring
 have e1:((k8 (g9 p q 1 (a0 F p q 1) F) (M8 T (a0 F p q 1))).card:O) + (k8 (g9 p q (-1) (a0 F p q (-1)) F) (M8 T (a0 F p q (-1)))).card=2*(k8 F T).card:=by
  rw[k,k,mH,io F T p q];have e:((Zs F T p q 1 \ Zs F T p q (-1)).card:O)+(Zs F T p q (-1)).card=(Zs F T p q 1∪Zs F T p q (-1)).card:=by exact_mod_cast card_sdiff_add_card (Zs F T p q 1) (Zs F T p q (-1))
  have c:((Zs F T p q (-1) \ Zs F T p q 1).card:O)+(Zs F T p q 1).card=(Zs F T p q 1∪Zs F T p q (-1)).card:=by exact_mod_cast (union_comm (Zs F T p q (-1)) _ ▸ card_sdiff_add_card (Zs F T p q (-1)) (Zs F T p q 1))
  linarith
 have y:∀ s:Z,dl (g9 p q s (a0 F p q s) F) (M8 T (a0 F p q s)) =2*((∑ x,if x p*x q=s then el (X (c5 F T x)) else 0)/2^fc ι):=fun s=>lf F b w v (C s) (B s)
 have V:=jH F T p q;have b1:=h.card_Y hM;have S:∀ s,((k8 (g9 p q s (a0 F p q s) F) (M8 T (a0 F p q s))).card:O) =2^j*dl (g9 p q s (a0 F p q s) F) (M8 T (a0 F p q s))*Mx d j:=by
  have e:=dm (f 1);have c:=dm (f (-1));rw[y] at e c;rw[V] at b1;intro s;rw[y];rcases lQ s with rfl|rfl <;> linarith
 have z:=fun s=>iq h (f s) (S s);have b2:∀ s,Qv d (g9 p q s (a0 F p q s) F) (M8 T (a0 F p q s)) =∑ i∈k8 F T,((2^d*((if i∈a0 F p q s then 1 else 2)*i7 F T p q s i))^2 +
    if i∈a0 F p q s then (2^d*i7 F T p q s i)^2 else 0):=fun s=>by
  rw[lg F b w v (C s) (B s),lO];exact congrArg₂ (·+·) (oR (ba F T p q s) fun _ _ g=>by rw[D7 g];ring) (by rw[my];exact oR (ba F T p q s) fun _ _ g=>by simp[D7 g])
 have c0:Qv d F T=∑ i∈k8 F T,(2^d*(i7 F T p q 1 i+i7 F T p q (-1) i))^2:=by rw[Qv];exact lH rfl fun _ _=>by rw[Wv,dT F T p q]
 set t:ι->O:=fun i => ((2^d*((if i∈a0 F p q 1 then 1 else 2)*i7 F T p q 1 i))^2 +
   if i∈a0 F p q 1 then (2^d*i7 F T p q 1 i)^2 else 0) + ((2^d*((if i∈a0 F p q (-1) then 1 else 2)*i7 F T p q (-1) i))^2 +
   if i∈a0 F p q (-1) then (2^d*i7 F T p q (-1) i)^2 else 0) -
  2*(2^d*(i7 F T p q 1 i+i7 F T p q (-1) i))^2
 have A:∑ i∈k8 F T,t i<=0:=by
  have e:=z 1;have c:=z (-1);rw[b2,c0] at e c;simp only[t];rw[mW,lO,<- lV];linarith
 have K:∀ i∈k8 F T,t i=if i∈Zs F T p q 1/\i∈Zs F T p q (-1) then
   2*(2^d)^2*(i7 F T p q 1 i-i7 F T p q (-1) i)^2 else 0:=fun i g=>by
  have L:=(lJ.mp g).2;have u:=G0 (F:=F) b w v 1 L;have r:=G0 (F:=F) b w v (-1) L;rw[mH] at r;simp only[t];by_cases e:i∈Zs F T p q 1 <;> by_cases c:i∈Zs F T p q (-1)
  . simp only[show i∉a0 F p q 1 from fun h'=>(u.mp h').2 c,show i∉a0 F p q (-1) from fun h'=>(r.mp h').2 e,e,c,and_self,↓reduceIte];ring
  . simp only[u.mpr ⟨e,c⟩,show i∉a0 F p q (-1) from fun h'=>c (r.mp h').1,e,c,and_false,↓reduceIte,D7 c];ring
  . simp only[show i∉a0 F p q 1 from fun h'=>e (u.mp h').1,r.mpr ⟨c,e⟩,e,c,false_and,↓reduceIte,D7 e];ring
  . simp only[show i∉a0 F p q 1 from fun h'=>e (u.mp h').1,show i∉a0 F p q (-1) from fun h'=>c (r.mp h').1,e,c,and_false,↓reduceIte,D7 e,D7 c];ring
 have J:∀ i∈k8 F T,0<=t i:=fun i g=>by rw[K i g];split_ifs <;> positivity
 have l:=(sum_eq_zero_iff_of_nonneg J).mp (mr A (nA J)) a (ba F T p q 1 H);rw[K a (ba F T p q 1 H),lR ⟨H,W⟩] at l;linarith [oZ (n:=2) (by norm_num) |>.mp ((WK.mp l).resolve_left (by positivity:(2*(2^d)^2:O)≠0))]
def q0 (F:(ι->Z)->Z) (T S:Y ι) (c:ι->Z):O:=N (X (c5 F T c)) S
lemma aA (F:(ι->Z)->Z) {T S:Y ι} (d:Disjoint S T) (c:ι->Z):q0 F T S c =∑ W:Y ι,(if W⊆T then N (X F) (S∪W) else 0)*U W c:=by
 rw[q0,l3,d6]
 simp_rw [ite_mul,mn];rw[<- my];refine sum_nbij' (fun v6=>v6∩T) (fun W=>S∪W) (fun v6 _=>?_) (fun W a=>?_) (fun v6 b=>?_) (fun W a=>?_) (fun v6 b=>?_)
 . simp[nk]
 . simp only[lE,lK,mf] at a ⊢
   rw[union_sdiff_distrib,sdiff_eq_self_of_disjoint d,sdiff_eq_empty_iff_subset.mpr a,union_empty]
 . simp only[lE,lK,mf] at b
   rw[<- b,nQ]
 . simp only[lE,lK,mf] at a
   rw[union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp d,empty_union,inter_eq_left.mpr a]
 . simp only[lE,lK,mf] at b
   rw[<- b,nQ]
lemma X5 (F:(ι->Z)->Z) {T S:Y ι} (a:Disjoint S T) (W:Y ι):N (q0 F T S) W=if W⊆T then N (X F) (S∪W) else 0:=Z7 (c:=fun W=>if W⊆T then N (X F) (S∪W) else 0) (aA F a) W
lemma jh {d e j:ℕ} {F:(ι->Z)->Z} (f:G (X F) d) {T S:Y ι} (a:Disjoint S T) (h:S.card=e) (c:e+j=d):G (q0 F T S) j:=by
 intro W g;rw[X5 F a];split_ifs with b
 . refine f _ ?_
   rw[mA (og b a)];omega
 . rfl
lemma ji (W:Y ι) (x:ι->Z):U W (fun i=>-x i)=(-1)^W.card*U W x:=by
 have h:∀ i,sG (-x i)=-1*sG (x i):=fun i=>by rw[m5];ring
 rw[U,U]
 simp_rw [h];rw[mJ,nT]
lemma kc {d e j:ℕ} {F:(ι->Z)->Z} (f:B4 d F) {T S:Y ι} (a:Disjoint S T) (k:S.card=e) (h:e+j=d) (x:ι->Z):q0 F T S (fun i=>-x i)=(-1)^j*q0 F T S x:=by
 rw[aA F a,aA F a,lV];refine lH rfl fun W _=>?_;rw[ji];split_ifs with c
 . by_cases g:N (X F) (S∪W)=0
   . rw[g]
     ring
   . have b:=r6 f.1 f.2 g
     rw[mA (og c a)] at b;have:(-1:O)^W.card=(-1)^j:=by
      rw[mK,mK (n:=j)];congr 1;omega
     rw[this];ring
 . ring
lemma jj (F:(ι->Z)->Z) (T S:Y ι) {x y:ι->Z} (h:∀ i∈T,x i=y i):q0 F T S x=q0 F T S y:=by
 rw[q0,q0,T2 F T fun i a=>h i (ms.mp a).1]
lemma M9 {d e:ℕ} {F:(ι->Z)->Z} {T:Y ι} (b:iE d e F T) {S:Y ι} {a:ι} (f:a∈S) (P:Y (ι->Z)) (g:∀ x∈P,q0 F T S x≠0):(P.card:O)*(1/2)^e<=∑ x∈P,a7 (X (c5 F T x)) a:=by
 rw[<- lX,<- mb];exact lY fun x c=>P2 (b.2.2 x) (i8 (g x c) f)
lemma R3 {d e j:ℕ} (a:e+j=d):(2:O)^d*(1/2)^e=2^j:=by
 rw[<- a,mE,mul_right_comm,<- oh];norm_num
lemma fr {d e j:ℕ} {F:(ι->Z)->Z} {T:Y ι} (b:iE d e F T) (c:e+j=d) {S:Y ι} {a:ι} (f:a∈S) (P:Y (ι->Z)) (g:∀ x∈P,q0 F T S x≠0):2^j*(P.card:O)/2^fc ι<=Wv d F T a:=by
 have i:=M9 b f P g;have h:∑ x∈P,a7 (X (c5 F T x)) a<=∑ x,a7 (X (c5 F T x)) a:=sum_le_univ_sum_of_nonneg fun x=>o0 _ a
 rw[Wv,eS,mul_div_assoc'];refine ng ?_ (by positivity)
 calc 2^j*(P.card:O)=2^d*((P.card:O)*(1/2)^e):= by
       rw[<- R3 c];ring
  _ <= _:=lG (i.trans h) (by positivity)
lemma dz {d e j:ℕ} {F:(ι->Z)->Z} {T:Y ι} (b:iE d e F T) (f:e+j=d) {S:Y ι} {a:ι} (i:a∈S) {p q:ι} {c:Z} (P:Y (ι->Z)) (g:∀ x∈P,q0 F T S x≠0) (gσ:∀ x∈P,x p*x q=c):2^j*(P.card:O)/2^fc ι<=2^d*i7 F T p q c a:=by
 have l:=M9 b i P g;have k:∑ x∈P,a7 (X (c5 F T x)) a <=∑ x:ι->Z,if x p*x q=c then a7 (X (c5 F T x)) a else 0:=by
  rw[<- my];exact lU (fun x h=>lE.mpr ⟨lK x,gσ x h⟩) (fun x _ _=>o0 _ a)
 rw[i7,mul_div_assoc'];refine ng ?_ (by positivity)
 calc 2^j*(P.card:O)=2^d*((P.card:O)*(1/2)^e):= by
       rw[<- R3 f];ring
  _ <= _:=lG (l.trans k) (by positivity)
lemma fK (d:ℕ) (F:(ι->Z)->Z) (T:Y ι) (p q:ι) (b:Z) (a:ι):Wv d F T a=2^d*i7 F T p q b a+2^d*i7 F T p q (-b) a:=by
 rw[Wv,dT F T p q,mul_add];rcases lQ b with rfl|rfl
 . rfl
 . rw[mH,add_comm]
lemma sum_update_side {p q:ι} (a:p≠q) (s:Z) (Φ:(ι->Z)->O):∑ c:ι->Z,Φ (lI c p (s*c q)) =2*∑ c:ι->Z,if c p*c q=s then Φ c else 0:=by
 have d:∀ c:ι->Z,Φ (lI c p (s*c q)) =(if c p*c q=s then Φ c else 0)+(if c p*c q=s then 0 else Φ (a4 p c)):=by
  intro c;by_cases hc:c p*c q=s
  . rw[lR hc,lR hc,<- g5.mp hc,mz,nj]
  . rw[lS hc,lS hc,nd,a4,p4.mp hc,nc,mH]
 have b:∑ c:ι->Z,(if c p*c q=s then 0 else Φ (a4 p c)) =∑ c:ι->Z,if c p*c q=s then Φ c else 0:=by
  refine sum_equiv (V3 p) _ _ fun c=>?_;show (if c p*c q=s then 0 else Φ (a4 p c)) =if a4 p c p*a4 p c q=s then Φ (a4 p c) else 0
  have f:a4 p c p=-c p:=by simp[a4]
  have e:a4 p c q=c q:=by simp[a4,lF a.symm]
  rw[f,e,nc];by_cases hc:c p*c q=s
  . rw[lR hc,lS fun h=>(r8 _ _).mp h hc]
  . rw[lS hc,lR ((r8 _ _).mpr hc)]
 rw[lH rfl fun c _=>d c,lO,b];ring
lemma jK (F:(ι->Z)->Z) {T:Y ι} {p q:ι} (e:p∈T) (d:q∈T) (s:Z) (c:ι->Z):c5 (c6 p q s F) T c=c5 F T (lI c p (s*c q)):=by
 funext y;simp only[c5,c6];congr 1;funext i;by_cases a:i=p
 . subst a
   simp[a8,e,d]
 . by_cases b:i∈T
   . simp[a8,b,lF a,d]
   . simp[a8,b,lF a]
lemma gb {d:ℕ} {F:(ι->Z)->Z} (r:G (X F) d) {T:Y ι} {p q:ι} (e:p≠q) (j:p∈T) (i:q∈T) {s:Z} {a:ι} (k:a∈Zs F T p q s):1/2<=2^d*i7 F T p q s a:=by
 have f:=P3 k;have g:=(E1 e j i s f).mpr k;have n:G (X (c6 p q s F)) d:=r.comp_of_degLE_chi (fun x=>lI x p (s*x q)) (P0 p q s)
 have m:=P2 n g;have l:=j6 (X (c6 p q s F)) T f;have b:∑ c:ι->Z,a7 (fun x=>X (c6 p q s F) (a8 T c x)) a =2*∑ c:ι->Z,if c p*c q=s then a7 (X (c5 F T c)) a else 0:=by
  rw[<- sum_update_side e s (fun c=>a7 (X (c5 F T c)) a)];refine lH rfl fun c _=>?_;rw[<- jK F j i s c];rfl
 rw[b] at l;have t:=(lT m (by positivity:(0:O)<=2^fc ι)).trans l
 have u:=lG t (by positivity:(0:O)<=2^d);have h:(2:O)^d*(1/2)^d=1:=by
  rw[<- oh];norm_num
 rw[<- mg,h,ml] at u;rw[i7,mul_div_assoc',le_div_iff₀ (by positivity)];linarith
lemma ep [QW ι] {j:ℕ} {φ:(ι->Z)->O} (hφ:G φ j) (c:2^j*(univ.filter fun x=>φ x≠0).card=2^fc ι) (p:∀ x,φ (fun i=>-x i)≠0↔φ x≠0):k5 (univ.filter fun x=>φ x≠0)/\a2 (univ.filter fun x=>φ x≠0)=j:=by
 obtain ⟨H,Bs,u,n5,C,D,-,-,-,hφeq⟩:=s7 hφ c p;set d:=univ.filter fun x=>φ x≠0 with s;have b:∀ x,x∈d↔w6 ∅ H Bs u x:=by
  intro x;rw[s,lE,hφeq x];simp only[lK,mf];split_ifs with h
  . simp only[h,iff_true]
    exact mC D (nF.mpr fun B _=>mT _ (sgn_ne_zero _))
  . simp[h]
 have hcard:d.card≠0:=fun F=>by
  rw[F,me] at c;have:0<2^fc ι:=by positivity
  omega
 obtain ⟨r,e⟩:=card_ne_zero.mp hcard;have f:∀ B∈Bs,∀ i∈B,∀ i'∈B,b3 d i i':=by
  intro B q i g i' hi' x A y w;have m:=((b x).mp A).2 B q i g i' hi';have l:=((b y).mp w).2 B q i g i' hi';rw[f7] at m l;rw[<- m,<- l]
 have k:c2 d⊆d:=by
  intro z v;rw[b];refine ⟨fun i g=>absurd g (nf i),fun B q i g i' hi'=>?_⟩;have m:=f3.mp v i i' (f B q i g i' hi') r e;have l:=((b r).mp e).2 B q i g i' hi';rw[f7] at l ⊢;rw[l,m]
 have a:k5 d:=⟨⟨r,e⟩,Subset.antisymm k (d0 d)⟩;refine ⟨a,?_⟩;have m:=g6 a.1;rw[a.2] at m;have n:0<d.card:=Nat.pos_of_ne_zero hcard;have l:2^a2 d=2^j:=by
  have t:=m.trans c.symm;rw[mS (2^j)] at t;exact vz n t
 exact vy nE l
lemma cU {A:Y (ι->Z)} (k:A.Nonempty) {T:Y ι} (j:∀ x i,i∉T->(a4 i x∈A↔x∈A)):d2 A⊆T:=by
 intro i g;by_contra e;obtain ⟨b,h,a⟩:=c7.mp g;obtain ⟨d,c⟩:=k;have f:=a d c (a4 i d) ((j d i e).mpr c);rw[a4,mi,lF h,nc] at f;exact d5 _ f
lemma aB {A:Y (ι->Z)} (h:k5 A) {T:Y ι} (b:d2 A⊆T) {x:ι->Z} (d:x∉A):∃ p q:ι,∃ e:Z,p≠q/\p∈T/\q∈T/\x p*x q=-e /\∀ y∈A,y p*y q=e:=by
 rw[<- h.2,f3] at d;push Not at d;obtain ⟨p,q,a,z,f,hne⟩:=d;have c:p≠q:=by
  rintro rfl;exact hne (by rw[lZ,lZ])
 exact ⟨p,q,z p*z q,c,b (c7.mpr ⟨q,c.symm,a⟩),b (c7.mpr ⟨p,c,a.symm⟩),lW.mp hne,fun y g=>a y g z f⟩
lemma R4 {e:ℕ} {F:(ι->Z)->Z} {T:Y ι} (b:∀ c,G (X (c5 F T c)) e) {S:Y ι} (h:Disjoint S T) (k:S.card=e) {v6:Y ι} (j:Disjoint v6 S) (f:¬ v6⊆T):N (X F) (S∪v6)=0:=by
 have g:(v6 \ T).Nonempty:=by
  rw[ma,Ne,sdiff_eq_empty_iff_subset];exact f
 have d:Disjoint (S∪v6 \ T) T:=disjoint_union_left.mpr ⟨h,oE⟩;have a:e<(S∪v6 \ T).card:=by
  rw[mA (og mG j.symm)];have:=mj.mpr g;omega
 have i:=X5 F d (v6∩T);rw[lR nk,union_assoc,nQ] at i;rw[<- i];have:q0 F T (S∪v6 \ T)=fun _=>0:=funext fun x=>b x _ a;rw[this,bn]
lemma lr {k j e:ℕ} (hS:l0 k) (D:e+j=k+1) (hj:1<=j) (he:3<=e) {F:(ι->Z)->Z} {T:Y ι} (h:Good (k+1) j F T) (hM:0<Mx (k+1) j):kL (k+1) e F T:=by
 intro S ⟨h9,g,c₀,hc₀⟩;have b:=h.adm' D;have h7:B4 (k+1) F:=⟨b.1,b.2.1⟩;have K:Disjoint S T:=lL.mpr fun _ r=>(lJ.mp (h9 r)).2;have e1:∀ a∈S,a∉T:=fun _ r=>(lJ.mp (h9 r)).2;have hφdeg:=jh b.1 K g D;rcases fy hφdeg hc₀ with b1|h8
 swap
 . left;intro a r
   have h1:=fr b D r (univ.filter fun x=>q0 F T S x≠0) fun _ B=>(lE.mp B).2;refine pd ?_ h1;rw[le_div_iff₀ (by positivity)];linarith [show (5:O)*2^fc ι<=4*(2^j*((univ.filter fun x=>q0 F T S x≠0).card:O)) by exact_mod_cast h8]
 obtain ⟨a₁,ha₁⟩:S.Nonempty:=mj.mp (by omega);have:QW ι:=⟨a₁⟩;have h3:∀ x,q0 F T S (fun i=>-x i)≠0↔q0 F T S x≠0:=fun x=>by
  rw[kc h7 K g D x];exact ⟨fun h' h0=>h' (by rw[h0,me]),mC (mT _ (by norm_num))⟩
 obtain ⟨l,f⟩:=ep hφdeg b1 h3;set n:=univ.filter fun x=>q0 F T S x≠0;have d:∀ x,x∈n↔q0 F T S x≠0:=fun x=>by simp[n]
 have C:d2 n⊆T:=cU l.1 fun x i hi=>by
  have A:q0 F T S (a4 i x)=q0 F T S x:=jj F T S fun i' hi'=>by simp[a4,lF (fun h':i'=i=>hi (h' ▸ hi'))]
  rw[d,d,A]
 have hc₀FB:c₀∈n:=(d c₀).mpr hc₀;have h4:2^j*(n.card:O)/2^fc ι=1:=by rw[show (2:O)^j*n.card=2^fc ι by exact_mod_cast b1,div_self (by positivity)]
 have P:∀ a∈S,∀ x,x∉n->F (a4 a x)≠F x ->∃ p q:ι,∃ s:Z,p≠q/\p∈T/\q∈T/\(∀ y∈n,y p*y q=s) /\a∈Zs F T p q s/\a∈Zs F T p q (-s)/\1<=2^(k+1)*i7 F T p q s a:=fun a r x B m=>by
  obtain ⟨p,q,s,v,V,Q,Bσ,hFBσ⟩:=aB l C B;refine ⟨p,q,s,v,V,Q,hFBσ,X4.mpr ⟨c₀,hFBσ c₀ hc₀FB,i8 hc₀ r⟩,X4.mpr ⟨x,Bσ,z4 (e1 a r) m⟩,?_⟩
  rw[<- h4];exact dz b D r n (fun _ hy=>(d _).mp hy) hFBσ
 by_cases H:∀ a∈S,∀ x,x∉n->F (a4 a x)=F x
 . exfalso
   have hφ0':∀ x,x∉n->q0 F T S x=0:=fun x B=>by by_contra h';exact B ((d x).mpr h')
   have L:G (f8 n (q0 F T S)) 0:=(y5 l hφ0' 0).mp (by rwa[nj,f]);have hconst:∀ x,f8 n (q0 F T S) x=N (f8 n (q0 F T S)) ∅:=fun x=>by
    rw[fE (f8 n (q0 F T S)) x,mo ∅]
    . rw[e5,mm]
    . exact fun W _ hW=>by rw[L W (mj.mpr (ma.mpr hW)),mn]
    . exact fun h'=>absurd (lK _) h'
   set e4:=N (f8 n (q0 F T S)) ∅;have hφu:∀ x,q0 F T S x=e4*j9 n x:=fun x=>by rw[g2 l hφ0' x,hconst,mS]
   have h2:∀ v6:Y ι,Disjoint v6 S->N (X F) (S∪v6)=e4*N (j9 n) v6:=fun v6 hU=>by
    by_cases e3:v6⊆T
    . have h1:=X5 F K v6;rw[lR e3] at h1
      rw[<- h1,<- g0];exact WZ (fun φ=>N φ v6) (funext hφu)
    . rw[d1 (y4 n) fun h'=>e3 (h'.trans C),me]
      exact R4 b.2.2 K g hU e3
   have hdeg:=du F b.1 l (S:=S) (by rw[g,f];omega) (by rw[g];omega) (og C K) H (fun h0=>hc₀ (by change q0 F T S c₀=0;rw[hφu,h0,mn])) h2
   have h5:=kJ hS.formula F b.1 b.2.1 l (by rw[f];omega) (by rw[f];omega) hdeg;rw[f,show k+1-j=e by omega,hS.formula e (by omega) (by omega),show 2^j*(3*2^(e-1))=3*2^k by rw[oa,<- mE,show j+(e-1)=k by omega]] at h5
   have:=hS.bad;omega
 push Not at H;by_cases t:∃ a'∈S,∀ x,x∉n->F (a4 a' x)=F x
 . right
   obtain ⟨a,J,x,B,m⟩:=H;obtain ⟨a',c0,ha'⟩:=t;obtain ⟨p,q,s,v,V,Q,hFBσ,rσ,rσ',e2⟩:=P a J x B m;have hV:(a0 F p q s).Nonempty:=⟨a',(G0 v V Q s (e1 a' c0)).mpr
    ⟨X4.mpr ⟨c₀,hFBσ c₀ hc₀FB,i8 hc₀ c0⟩,fun hz=>by
     obtain ⟨z,hzσ,hrel⟩:=X4.mp hz;obtain ⟨-,w,hw⟩:=u7.mp hrel;exact hw (ha' _ fun h6=>c9 s (by have:=hFBσ _ h6;rwa[O7 T z w p V,O7 T z w q Q,hzσ] at this))⟩⟩
   have b2:i7 F T p q 1 a=i7 F T p q (-1) a:=by
    rcases lQ s with rfl|rfl
    . exact kl h hM v V Q hV rσ rσ'
    . rw[mH] at rσ';exact kl h hM v V Q hV rσ' rσ
   refine ⟨a,J,?_⟩;rw[fK (k+1) F T p q s a];rcases lQ s with rfl|rfl
   . rw[<- b2];linarith [e2]
   . rw[mH,b2];linarith [e2]
 . left;push Not at t;intro a J
   obtain ⟨x,B,m⟩:=t a J;obtain ⟨p,q,s,v,V,Q,-,-,rσ',e2⟩:=P a J x B m;rw[fK (k+1) F T p q s a];linarith [gb b.1 v V Q rσ']
def gj (k:ℕ):Prop:=∀ j e:ℕ,e+j=k+1->1<=j->3<=e->∀ (κ:Type) [fT κ] [dE κ] (F:(κ->Z)->Z) (T:Y κ),Good (k+1) j F T->0<Mx (k+1) j ->kL (k+1) e F T
lemma eq {n:ℕ} (a:2<=n):2*n<=2^n:=by
 induction n,a using vd with
 | base=>norm_num
 | succ n a ih =>
  have:2<=2^n:=by
   calc 2=2^1:=by norm_num
    _ <= 2^n:=vb (by norm_num) (by omega)
  rw[mx];omega
lemma ls {k e:ℕ} (b:l0 k) (c:3<=e) (a:e<=k):10<=R e:=by
 have d:=b.formula e (by omega) a;have:2^2<=2^(e-1):=vb (by norm_num) (by omega);omega
lemma ln {k j:ℕ} (m:l0 k) (q:gj k) (l:1<=j) (i:j+3<=k+1):0<=Vv (k+1) j:=by
 set e:=k+1-j with d;have c:e+j=k+1:=by omega
 have p:=ls m (by omega:3<=e) (by omega);have n:(10:O)<=R e:=by exact_mod_cast p
 rcases (aW (k+1) j).lt_or_eq with a|a
 . obtain ⟨ι,_,_,F,T,h⟩:=fH a
   have f:=kM c (by omega) h a (q j e c l (by omega) ι F T h a) (empty_subset _) (by rw[po,vo];linarith)
   rw[Finset.sum_empty] at f;have g:0<2^j*dl F T:=mul_pos (by positivity) (h.dl_pos a);by_contra b;push Not at b;nlinarith
 . rw[Vv,<- a]
   linarith
lemma lh {k j:ℕ} (x:l0 k) (hD:gj k) (V:1<=j) (h5:j+4<=k+1) (K:3*Vv (k+1) j<=2*((((k+1:ℕ):O)-j-1)/2^j)):Vv (k+1) (j+1)<=Vv (k+1) j-1 +
   max 0 (3*Vv (k+1) j-(((k+1:ℕ):O)-j-1)/2^j)/2:=by
 set e:=k+1-j with i;have q:e+j=k+1:=by omega
 have W:4<=e:=by omega
 have y:e<=k:=by omega
 have r:(((k+1:ℕ):O)-j-1)=(e:O)-1:=by rw[i,va (by omega:j<=k+1)]
 rw[r] at K ⊢;have C:=kx x (by omega:1<=e) y;have Q:2*(e-1)<=2^(e-1):=eq (by omega);have e4:(2:O)*((e:O)-1)<=2^(e-1):=by
  have:((2*(e-1):ℕ):O)<=((2^(e-1):ℕ):O):=by exact_mod_cast Q
  push_cast [va (by omega:1<=e)] at this;linarith
 have h9:(2:O)<=2^j:=by
  calc (2:O)=2^1:=by norm_num
   _ <= 2^j:=pow_le_pow_right₀ (by norm_num) V
 have h6:(3:O)<=(e:O)-1:=by
  have:(4:O)<=e:=by exact_mod_cast W
  linarith
 rcases (aW (k+1) j).lt_or_eq with s|s
 . obtain ⟨ι,_,_,F,T,h⟩:=fH s
   have g:=hD j e q V (by omega) ι F T h s;have z:=iH F T;have l:=h.dl_pos s;set D:=(2:O)^j*dl F T with c;have b:0<D:=mul_pos (by positivity) l;set L:=gL (k+1) e F T with hL;have h2:22<=R e:=by
    have h1:=x.formula e (by omega) y;have:2^3<=2^(e-1):=vb (by norm_num) (by omega);omega
   obtain ⟨w,f,p⟩:=exists_subset_card_eq (min_le_left L.card (R e-5));have u:(w.card:O)<=R e-5:=by
    have:w.card<=R e-5:=p ▸ min_le_right _ _;have:((w.card:ℕ):O)<=((R e-5:ℕ):O):=by exact_mod_cast this
    rwa[va (by omega:5<=R e),vM] at this
   have e3:=kM q (by omega) h s g f u;have d:∀ {A:Y ι},A⊆L->(A.card:O)/4<=∑ a∈A,(Wv (k+1) F T a-1):=fun hA=>by
    rw[div_eq_mul_inv,nG,vf,nx];exact lY fun _ J=>by linarith [g.five_fourths (hA J)]
   have P:=d f;have b2:0<=Vv (k+1) j:=by by_contra n;push Not at n;nlinarith [mul_neg_of_pos_of_neg b n,(w.card).cast_nonneg (α:=O)]
   have h8:3*(D*Vv (k+1) j)<=2*((e:O)-1):=by
    have h1:D*Vv (k+1) j<=2^j*Vv (k+1) j:=by rw[c,mg,mS (dl F T),<- mg];exact mul_le_of_le_one_right (by positivity) z
    have h3:=lG K (by positivity:(0:O)<=2^j);rw[show (2:O)^j*(2*(((e:O)-1)/2^j))=2*((e:O)-1) by field_simp] at h3;linarith
   have h4:w.card<R e-5:=by exact_mod_cast (show ((w.card:ℕ):O)<((R e-5:ℕ):O) by rw[va (by omega:5<=R e),vM];linarith [C])
   have t:w=L:=nb f (by rcases min_choice L.card (R e-5) with h' | h' <;> rw[p,h'] at*<;> omega);rw[t] at e3 P;obtain ⟨A,e2,H⟩:=exists_subset_card_eq (min_le_left L.card (e-1));have hJ:∀ S,gK e F T S->Disjoint S (Iset (k+1) F T)->¬ Disjoint S (L \ A):=fun S x e1 B=>by
    have:=lM (fun a J=>by by_contra b1;exact lL.mp B J (lJ.mpr ⟨cS.mpr ⟨S,x,e1,J⟩,b1⟩):S⊆A)
    rw[x.2.1,H] at this;have:=min_le_right L.card (e-1);omega
   have v:=ld x q V (by omega) h s mG hJ;rw[card_sdiff_of_subset e2,H,show (2:O)^(j+1)*dl F T=2*D by rw[c,mx];ring] at v;set m:=max 0 (3*Vv (k+1) j-((e:O)-1)/2^j);have h7:D*(((e:O)-1)/2^j)=dl F T*((e:O)-1):=by rw[c];field_simp
   have h0:2*D*(Vv (k+1) (j+1)-Vv (k+1) j+1)<=D*m:=by
    rcases le_or_gt L.card (e-1) with hc|hc
    . rw[min_eq_left hc,vq,vo] at v
      nlinarith [(L.card).cast_nonneg (α:=O),le_max_left 0 (3*Vv (k+1) j-((e:O)-1)/2^j)]
    . rw[min_eq_right hc.le,va hc.le,va (by omega:1<=e),vC] at v
      nlinarith [lG (le_max_right 0 (3*Vv (k+1) j-((e:O)-1)/2^j)) b.le]
   linarith [le_of_mul_le_mul_left (show D*(2*(Vv (k+1) (j+1)-Vv (k+1) j+1))<=D*m by linarith) b]
 . exfalso
   have c0:Vv (k+1) j=R e-1:=by rw[Vv,<- s];ring
   rw[c0,C] at K;have h3:2*((e:O)-1)/2^j<=(e:O)-1:=(div_le_iff₀ (by positivity)).mpr (by nlinarith);rw[mul_div_assoc'] at K;nlinarith
lemma lemma9_of_dich {k:ℕ} (d:l0 k) (e:gj k) (f:5<=k+1):((k:O)+3)^2<2^(R1 (k+1)-1):=by
 have b:jd (k+1) (R1 (k+1)) (Vv (k+1)):=⟨ka d,fun j c a g=>lh d e c a g,fun j c a=>ln d e c a⟩
 have:=ij f b;push_cast at this;convert this using 2;ring
lemma dichAll {k:ℕ} (d:l0 k):gj k:=fun _ _ a b c _ _ _ _ _ h e=>lr d a b c h e
end Lemma9
lemma kO {k:ℕ} (a:l0 k):5<=k+1->((k:O)+3)^2<2^(R1 (k+1)-1):=fun b=>Lemma9.lemma9_of_dich a (Lemma9.dichAll a) b
end
section
section Bind
variable {κ:Type*} [fT κ] [dE κ] {f:(κ->Z)->Z} {c m:ℕ}
open Classical in
def b9.bind (P:b9 f c m) (y:κ) (x:κ->Z):O:=if ∃ j,y∈c3 (E (P.idx j) (X f))/\x∈P.A j then 1 else 0
end Bind
namespace L7
section Maps
lemma H7 {a b:κ} {R V:Y κ} {y:κ}:(inl y:κ ⊕ V)∈R.map (ag a b V)↔Equiv.swap a b y∈R:=by
 have h:(inl y:κ ⊕ V)=ag a b V (Equiv.swap a b y):=by rw[I4,Equiv.swap_apply_self]
 rw[h,mem_map']
lemma bx {a b:κ} {R V:Y κ} (u:V):(inr u:κ ⊕ V)∉R.map (ag a b V):=by
 rw[mF]
 rintro ⟨k,-,c⟩;rw[I4] at c;exact nU c
lemma er {R V:Y κ} (u:V):(inr u:κ ⊕ V)∉R.map QX:=by
 rw[mF]
 rintro ⟨k,-,a⟩;exact nU a
lemma D2 {R V:Y κ} {y:κ}:(inl y:κ ⊕ V)∈R.map QX↔y∈R:=by
 have h:(inl y:κ ⊕ V)=QX y:=rfl;rw[h,mem_map']
lemma x7 {R V:Y κ} {y:κ}:(inl y:κ ⊕ V)∈R.map (f2 V)↔y∈R/\y∉V:=by
 rw[mF];constructor
 . rintro ⟨k,e,a⟩
   rw[w1] at a;by_cases b:k∈V
   . rw[nX b] at a
     exact absurd a oS
   . rw[nP b] at a
     obtain rfl:=nm a;exact ⟨e,b⟩
 . rintro ⟨d,c⟩
   exact ⟨y,d,by rw[w1,nP c]⟩
lemma es {R V:Y κ} (u:V):(inr u:κ ⊕ V)∈R.map (f2 V)↔u.1∈R:=by
 have h:(inr u:κ ⊕ V)=f2 V u.1:=by rw[w1,nX u.2]
 rw[h,mem_map']
end Maps
section Y5
variable {κ:Type*} [fT κ] [dE κ] {L:Type*} {I₀:O} {r₀ c d:ℕ} {f:(κ->Z)->Z} {J:Y κ} {lab:κ->L} {a b:κ}
structure Y5 (d:ℕ) (I₀:O) (r₀ c:ℕ) (f:(κ->Z)->Z) (J:Y κ) (lab:κ->L) (a b:κ):Prop where
 hf:B4 d f
 hJ:Good I₀ r₀ c f J lab
 hI:0<I₀
 hab:a≠b
 link:∃ j₀∈J,b3 (a3 (E j₀ (X f))) a b
namespace Y5
variable (H:Y5 d I₀ r₀ c f J lab a b)
include H
lemma hne {l:κ} (a:l∈J):(a3 (E l (X f))).Nonempty:=H.hJ.supp_nonempty H.hI a
lemma haJ:a∉J:=by
 obtain ⟨j₀,hj₀,b⟩:=H.link;exact fun h=>H.hJ.notMem_rel a h j₀ hj₀ (XA H.hab b (H.hne hj₀))
lemma hbJ:b∉J:=by
 obtain ⟨j₀,hj₀,a⟩:=H.link;exact fun h =>
  H.hJ.notMem_rel b h j₀ hj₀ (XA H.hab.symm a.symm (H.hne hj₀))
lemma hla {l:κ} (b:l∈J):l≠a:=fun h=>H.haJ (h ▸ b)
lemma hlb {l:κ} (a:l∈J):l≠b:=fun h=>H.hbJ (h ▸ a)
lemma hlabab:lab a=lab b:=by
 obtain ⟨j₀,hj₀,c⟩:=H.link;exact H.hJ.lab_of_linked j₀ hj₀ a b H.hab c
lemma side {c:Z} {l:κ} (e:l∈a0 f a b c) {x:κ->Z} (d:x∈a3 (E l (X f))):x a*x b=c:=K1 H.hab e d
lemma ab_mem {g:Z} {l:κ} (e:l∈J) (d:l∈a0 f a b g):a∈c3 (E l (X f))/\b∈c3 (E l (X f)):=by
 have c:b3 (a3 (E l (X f))) a b:=fun x i z h => (H.side d i).trans (H.side d h).symm
 exact ⟨XA H.hab c (H.hne e),XA H.hab.symm c.symm (H.hne e)⟩
lemma other {g:Z} {l:κ} (e:l∈J) (m:l∉a0 f a b g) (k:l∉a0 f a b (-g)):a∉c3 (E l (X f))\/b∉c3 (E l (X f)):=by
 by_contra d;push Not at d;have i:=H.hJ.linked_of_lab l e a d.1 b d.2 H.hlabab;obtain ⟨x₀,hx₀⟩:=H.hne e;have c:=C6 H.hab (x₀ a*x₀ b) (H.hla e) (H.hlb e) (H.hne e)
  fun x j=>i x j x₀ hx₀
 rcases eq_or_ne (x₀ a*x₀ b) g with h|h
 . rw[h] at c
   exact m c
 . rw[lW.mp h] at c
   exact k c
lemma onSide_of_rel {i:Z} {y l:κ} (n:y∈a0 f a b i) (m:l∈J) (k:y∈c3 (E l (X f))):l∈a0 f a b i:=by
 have g:y≠a:=fun h=>b6 f a b i (h ▸ n);have e:y≠b:=fun h=>b5 f a b i (h ▸ n);have c:y≠l:=fun h=>notMem_rel_deriv l _ (h ▸ k);have j:y∉M (c6 a b (-i) f):=fun h =>
  lL.mp (s0 f a b i) n h
 by_contra r;by_cases d:l∈a0 f a b (-i)
 . obtain ⟨x,q⟩:=k1.mp k
   apply j;by_cases t:E l (X f) x=0
   . have p:a4 y x∈a3 (E l (X f)):=b4.mpr fun h=>q (h.trans t.symm)
     have s:=H.side d p;rw[a4,lF g.symm,lF e.symm] at s;exact mem_relSet_onSide_of_deriv H.hab (H.hla m) (H.hlb m) g e c s q
   . exact mem_relSet_onSide_of_deriv H.hab (H.hla m) (H.hlb m) g e c (H.side d (b4.mpr t)) q
 . exact j (I3 H.hab (H.hla m) (H.hlb m) g e c k (H.other m r d) (-i))
lemma dbl_ex (e:Z) {V:Y κ} (i:V=a0 f a b e):B4 d (g9 a b e V f) /\Good I₀ r₀ c (g9 a b e V f) (i2 J V (a0 f a b (-e))) (Sum.elim lab fun v=>lab v.1) /\(∀ (h:κ->O) (w:κ ⊕ V->Z),∑ l'∈i2 J V (a0 f a b (-e)),Sum.elim h (fun v=>h v.1) l' * (if w∈c2 (a3 (E l' (X (g9 a b e V f)))) then 1 else 0) =∑ l∈J,h l * (if aT a b e V w∈c2 (a3 (E l (X f))) then 1 else 0)) /\(∀ l∈J,l∉a0 f a b (-e)->(l∈V\/a∉c3 (E l (X f))) ->c3 (E (inl l) (X (g9 a b e V f))) =(c3 (E l (X f))).map QX) /\(∀ l∈J,l∉a0 f a b (-e)->l∉V->a∈c3 (E l (X f)) ->c3 (E (inl l) (X (g9 a b e V f))) =(c3 (E l (X f))).map (ag a b V)) /\(∀ v:V,c3 (E (inr v) (X (g9 a b e V f))) =(c3 (E v.1 (X f))).map (f2 V)):=by
 obtain ⟨j₀,hj₀,g⟩:=H.link;exact gE H.hf H.hJ H.hI hj₀ H.hab g e i
lemma rel_inl_of_ne (d:Z) {l:κ} (k:l∈J) (c:l∉a0 f a b (-d)) {y:κ} (g:y≠a) (e:y≠b):(inl y:κ ⊕ a0 f a b d) ∈
    c3 (E (inl l) (X (g9 a b d (a0 f a b d) f))) ↔
   y∈c3 (E l (X f)):=by
 obtain ⟨-,-,-,j,i,-⟩:=H.dbl_ex d rfl;by_cases h:l∈a0 f a b d\/a∉c3 (E l (X f))
 . rw[j l k c h,D2]
 . push Not at h
   rw[i l k c h.1 h.2,H7,Equiv.swap_apply_of_ne_of_ne g e]
lemma rel_inl_a (e:Z) {l:κ} (g:l∈J) (d:l∉a0 f a b (-e)):(inl a:κ ⊕ a0 f a b e) ∈
    c3 (E (inl l) (X (g9 a b e (a0 f a b e) f))) ↔
   l∈a0 f a b e:=by
 obtain ⟨-,-,-,h,j,-⟩:=H.dbl_ex e rfl;by_cases c:l∈a0 f a b e
 . rw[h l g d (Or.inl c),D2]
   exact oK (H.ab_mem g c).1 c
 . by_cases i:a∈c3 (E l (X f))
   . rw[j l g d c i,H7,Equiv.swap_apply_left]
     exact pv ((H.other g c d).resolve_left (oI.mpr i)) c
   . rw[h l g d (Or.inr i),D2]
     exact pv i c
lemma rel_inl_b (e:Z) {l:κ} (i:l∈J) (c:l∉a0 f a b (-e)):(inl b:κ ⊕ a0 f a b e) ∈
    c3 (E (inl l) (X (g9 a b e (a0 f a b e) f))) ↔
   l∈a0 f a b e\/a∈c3 (E l (X f))\/b∈c3 (E l (X f)):=by
 obtain ⟨-,-,-,h,j,-⟩:=H.dbl_ex e rfl;by_cases d:l∈a0 f a b e
 . rw[h l i c (Or.inl d),D2]
   exact oK (H.ab_mem i d).2 (Or.inl d)
 . by_cases g:a∈c3 (E l (X f))
   . rw[j l i c d g,H7,Equiv.swap_apply_right]
     exact oK g (Or.inr (Or.inl g))
   . rw[h l i c (Or.inr g),D2]
     simp[d,g]
lemma rel_inl_inr (d:Z) {l:κ} (i:l∈J) (c:l∉a0 f a b (-d)) (u:a0 f a b d):(inr u:κ ⊕ a0 f a b d) ∉
   c3 (E (inl l) (X (g9 a b d (a0 f a b d) f))):=by
 obtain ⟨-,-,-,g,e,-⟩:=H.dbl_ex d rfl;by_cases h:l∈a0 f a b d\/a∉c3 (E l (X f))
 . rw[g l i c h]
   exact er u
 . push Not at h
   rw[e l i c h.1 h.2];exact bx u
end Y5
end Y5
section Counts
def gM (f:(κ->Z)->Z) (J:Y κ) (y:κ):ℕ:=∑ l∈J,if y∈c3 (E l (X f)) then 1 else 0
def fL (f:(κ->Z)->Z) (J:Y κ):ℕ:=∑ y,gM f J y^2
def l6 (f:(κ->Z)->Z) (J V:Y κ) (y:κ):ℕ:=∑ l∈J,if l∈V/\y∈c3 (E l (X f)) then 1 else 0
def E2 (f:(κ->Z)->Z) (J V V':Y κ) (y:κ):ℕ:=∑ l∈J,if l∉V/\l∉V'/\y∈c3 (E l (X f)) then 1 else 0
lemma ai (f:(κ->Z)->Z) (J V V':Y κ) (y:κ):E2 f J V V' y=E2 f J V' V y:=lH rfl fun _ _=>pe (by tauto) rfl rfl
lemma e0 {f:(κ->Z)->Z} {a b l:κ} {c:Z} (h:l∈a0 f a b c):l∉a0 f a b (-c):=fun d =>
 lL.mp (s0 f a b c) h (I0 f a b (-c) d)
lemma kd (f:(κ->Z)->Z) (J:Y κ) (a b:κ) (c:Z) (y:κ):gM f J y=l6 f J (a0 f a b c) y+l6 f J (a0 f a b (-c)) y +
   E2 f J (a0 f a b c) (a0 f a b (-c)) y:=by
 rw[gM,l6,l6,E2,<- lO,<- lO];refine lH rfl fun l _=>?_;by_cases e:l∈a0 f a b c
 . have d:=e0 e
   simp[e,d]
 . by_cases d:l∈a0 f a b (-c)
   . simp[e,d]
   . simp[e,d]
lemma jL (f:(κ->Z)->Z) (J:Y κ) (y:κ):gM f J y<=J.card:=by
 unfold gM
 calc ∑ l∈J,(if y∈c3 (E l (X f)) then 1 else 0) <= ∑ _l∈J,1:=lY fun l _=>by split_ifs <;> omega
  _ = J.card:=by rw[mb,nI,mm]
lemma kP {L:Type*} {I₀:O} {r₀ c:ℕ} {f:(κ->Z)->Z} {J:Y κ} {lab:κ->L} (hJ:Good I₀ r₀ c f J lab) (hI:0<I₀):fL f J<=2^c*(2^c*r₀):=by
 have d:∑ y,gM f J y=J.card*r₀:=by
  unfold gM;rw[mO];have:∀ l∈J,∑ y,(if y∈c3 (E l (X f)) then 1 else 0)=r₀:=by
   intro l b;rw[oN,Nat.cast_id,nD,nK,hJ.card_rel l b]
  rw[lH rfl this,mb,nI]
 have a:=hJ.card_le hI
 calc fL f J=∑ y,gM f J y*gM f J y:= by
       rw[fL];exact lH rfl fun y _=>sq _
  _ <= ∑ y,gM f J y*J.card:=lY fun y _=>vj _ (jL f J y)
  _ = J.card*(J.card*r₀):=by rw[<- nx,d];ring
  _ <= 2^c*(2^c*r₀):=vE a (vg _ a)
lemma X6 {v8:Type*} [AddCommMonoid v8] (V:Y κ) (F:κ->v8):∑ y∈V,F y=∑ y,if y∈V then F y else 0:=by
 rw[ow,nK]
end Counts
section DblCounts
variable {κ:Type*} [fT κ] [dE κ] {L:Type*} {I₀:O} {r₀ c d:ℕ} {f:(κ->Z)->Z} {J:Y κ} {lab:κ->L} {a b:κ}
namespace Y5
variable (H:Y5 d I₀ r₀ c f J lab a b)
include H
lemma cnt_dbl (c:Z) (d:κ ⊕ a0 f a b c):gM (g9 a b c (a0 f a b c) f) (i2 J (a0 f a b c) (a0 f a b (-c))) d =∑ l∈J,((if l∉a0 f a b (-c) then (if d∈c3 (E (inl l) (X (g9 a b c (a0 f a b c) f))) then 1
      else 0) else 0) + (if l∈a0 f a b c then (if d∈(c3 (E l (X f))).map (f2 (a0 f a b c)) then 1 else 0)
     else 0)):=by
 obtain ⟨-,-,-,-,-,e⟩:=H.dbl_ex c rfl;unfold gM;rw[i2,sum_disjSum,lO];have h:∑ l∈J.filter (·∉a0 f a b (-c)),(if d∈c3 (E (inl l) (X (g9 a b c (a0 f a b c) f))) then 1
    else 0) =∑ l∈J,(if l∉a0 f a b (-c) then (if d∈c3 (E (inl l) (X (g9 a b c (a0 f a b c) f))) then 1
     else 0) else 0):=my _ _
 have g:∑ v∈J.subtype (·∈a0 f a b c),(if d∈c3 (E (inr v) (X (g9 a b c (a0 f a b c) f))) then 1
    else 0) =∑ l∈J,(if l∈a0 f a b c then (if d∈(c3 (E l (X f))).map (f2 (a0 f a b c)) then 1 else 0)
    else 0):=by
  calc _=∑ l∈J.filter (·∈a0 f a b c),(if d∈(c3 (E l (X f))).map (f2 (a0 f a b c)) then 1 else 0):= by
        rw[<- sum_subtype_eq_sum_filter];exact lH rfl fun v _=>by rw[e v]
   _ = _:=my _ _
 rw[h,g]
lemma cnt_dbl_inl (c:Z) {y:κ} (g:y≠a) (e:y≠b):gM (g9 a b c (a0 f a b c) f) (i2 J (a0 f a b c) (a0 f a b (-c))) (inl y) =l6 f J (a0 f a b c) y+E2 f J (a0 f a b c) (a0 f a b (-c)) y + (if y∈a0 f a b c then 0 else l6 f J (a0 f a b c) y):=by
 rw[H.cnt_dbl c];by_cases h:y∈a0 f a b c
 . rw[lR h,nj,l6,E2,<- lO]
   refine lH rfl fun l j=>?_;simp only[x7];by_cases i:l∈a0 f a b c
   . have d:=e0 i
     rw[lR d];simp only[H.rel_inl_of_ne c j d g e];simp[i,h]
   . by_cases d:l∈a0 f a b (-c)
     . simp[i,d]
     . rw[lR d]
       simp only[H.rel_inl_of_ne c j d g e];simp[i,d]
 . rw[lS h,l6,E2,<- lO,<- lO]
   refine lH rfl fun l j=>?_;simp only[x7];by_cases i:l∈a0 f a b c
   . have d:=e0 i
     rw[lR d];simp only[H.rel_inl_of_ne c j d g e];simp[i,h]
   . by_cases d:l∈a0 f a b (-c)
     . simp[i,d]
     . rw[lR d]
       simp only[H.rel_inl_of_ne c j d g e];simp[i,d]
lemma cnt_dbl_inr (c:Z) (u:a0 f a b c):gM (g9 a b c (a0 f a b c) f) (i2 J (a0 f a b c) (a0 f a b (-c))) (inr u)=l6 f J (a0 f a b c) u.1:=by
 rw[H.cnt_dbl c,l6];refine lH rfl fun l g=>?_;simp only[es];by_cases e:l∈a0 f a b (-c)
 . have d:l∉a0 f a b c:=fun d=>e0 d e
   simp[d,e]
 . rw[lR e,lS (H.rel_inl_inr c g e u)]
   by_cases d:l∈a0 f a b c
   . simp[d]
   . simp[d]
lemma cnt_dbl_a (c:Z):gM (g9 a b c (a0 f a b c) f) (i2 J (a0 f a b c) (a0 f a b (-c))) (inl a)=2*l6 f J (a0 f a b c) a:=by
 rw[H.cnt_dbl c,l6,lV];refine lH rfl fun l g=>?_;simp only[x7];have h:=b6 f a b c;by_cases e:l∈a0 f a b c
 . have d:=e0 e
   have i:=(H.ab_mem g e).1;rw[lR d];simp only[H.rel_inl_a c g d];simp[e,i,h]
 . by_cases d:l∈a0 f a b (-c)
   . simp[e,d]
   . rw[lR d]
     simp only[H.rel_inl_a c g d];simp[e]
lemma cnt_dbl_b (c:Z):gM (g9 a b c (a0 f a b c) f) (i2 J (a0 f a b c) (a0 f a b (-c))) (inl b)=2*l6 f J (a0 f a b c) b +
   E2 f J (a0 f a b c) (a0 f a b (-c)) a +
   E2 f J (a0 f a b c) (a0 f a b (-c)) b:=by
 rw[H.cnt_dbl c,l6,E2,E2,lV,<- lO,<-lO]
 refine lH rfl fun l g=>?_;simp only[x7];have h:=b5 f a b c;by_cases e:l∈a0 f a b c
 . have d:=e0 e
   have i:=(H.ab_mem g e).2;rw[lR d];simp only[H.rel_inl_b c g d];simp[e,i,h]
 . by_cases d:l∈a0 f a b (-c)
   . simp[e,d]
   . rw[lR d]
     simp only[H.rel_inl_b c g d];by_cases j:a∈c3 (E l (X f))
     . have i:b∉c3 (E l (X f)):=(H.other g e d).resolve_left (oI.mpr j)
       simp[e,d,j,i]
     . simp[e,d,j]
lemma cntIn_a_eq_b (d:Z):l6 f J (a0 f a b d) a=l6 f J (a0 f a b d) b:=by
 unfold l6;refine lH rfl fun l e=>?_;by_cases c:l∈a0 f a b d
 . simp[c,(H.ab_mem e c).1,(H.ab_mem e c).2]
 . simp[c]
lemma cnt_zero_of_mem {d:Z} {y:κ} (g:y∈a0 f a b d):l6 f J (a0 f a b (-d)) y=0 /\E2 f J (a0 f a b d) (a0 f a b (-d)) y=0:=by
 constructor
 . refine mw fun l e=>lS ?_
   rintro ⟨h,c⟩;exact e0 (H.onSide_of_rel g e c) h
 . refine mw fun l e=>lS ?_
   rintro ⟨i,-,c⟩;exact i (H.onSide_of_rel g e c)
lemma pot_dbl (c:Z):fL (g9 a b c (a0 f a b c) f) (i2 J (a0 f a b c) (a0 f a b (-c))) =∑ y,gM (g9 a b c (a0 f a b c) f) (i2 J (a0 f a b c) (a0 f a b (-c))) (inl y)^2 +
    ∑ y∈a0 f a b c,l6 f J (a0 f a b c) y^2:=by
 rw[fL,oV];congr 1;rw[<- sum_coe_sort (a0 f a b c)];exact lH rfl fun u _=>by rw[H.cnt_dbl_inr c u]
lemma pot_dbl_sum:((fL (g9 a b 1 (a0 f a b 1) f) (i2 J (a0 f a b 1) (a0 f a b (-1))):ℤ) +
    fL (g9 a b (-1) (a0 f a b (-1)) f) (i2 J (a0 f a b (-1)) (a0 f a b (-(-1))))) =2*fL f J + (4*((l6 f J (a0 f a b 1) a:ℤ)-l6 f J (a0 f a b (-1)) a)^2 +
     4*(E2 f J (a0 f a b 1) (a0 f a b (-1)) a:ℤ) *
      E2 f J (a0 f a b 1) (a0 f a b (-1)) b) +
    ∑ y∈(univ.erase a).erase b,(if y∈a0 f a b 1\/y∈a0 f a b (-1) then 0 else
      2*((l6 f J (a0 f a b 1) y:ℤ)-l6 f J (a0 f a b (-1)) y)^2):=by
 set v1:κ->ℤ:=fun y => ((gM (g9 a b 1 (a0 f a b 1) f) (i2 J (a0 f a b 1) (a0 f a b (-1))) (inl y):ℤ)^2 + (if y∈a0 f a b 1 then (l6 f J (a0 f a b 1) y:ℤ)^2 else 0)) + ((gM (g9 a b (-1) (a0 f a b (-1)) f) (i2 J (a0 f a b (-1)) (a0 f a b (-(-1)))) (inl y):ℤ)^2 + (if y∈a0 f a b (-1) then (l6 f J (a0 f a b (-1)) y:ℤ)^2 else 0))
 have n:((fL (g9 a b 1 (a0 f a b 1) f) (i2 J (a0 f a b 1) (a0 f a b (-1))):ℤ) +
   fL (g9 a b (-1) (a0 f a b (-1)) f) (i2 J (a0 f a b (-1)) (a0 f a b (-(-1)))))=∑ y,v1 y:=by
  rw[H.pot_dbl 1,H.pot_dbl (-1)];push_cast;rw[X6 (a0 f a b 1),X6 (a0 f a b (-1)),<-lO,<- lO,<- lO]
 have c:∀ F:κ->ℤ,∑ y,F y=F a+F b+∑ y∈(univ.erase a).erase b,F y:=fun F=>by rw[<- pn _ F (lK a),<- pn _ F (nN.mpr ⟨H.hab.symm,lK b⟩)];ring
 have d:∀ y∈(univ.erase a).erase b,v1 y=2*(gM f J y:ℤ)^2 + (if y∈a0 f a b 1\/y∈a0 f a b (-1) then 0 else 2*((l6 f J (a0 f a b 1) y:ℤ)-l6 f J (a0 f a b (-1)) y)^2):=fun y m=>by
  have g:=np (oP m);have e:=np m;dsimp only[v1];rw[H.cnt_dbl_inl 1 g e,H.cnt_dbl_inl (-1) g e,kd f J a b 1 y];simp only[mH];rw[ai f J (a0 f a b (-1)) (a0 f a b 1)];by_cases j:y∈a0 f a b 1
  . obtain ⟨k,h⟩:=H.cnt_zero_of_mem j;simp only[k,h,j,e0 j,↓reduceIte,true_or];push_cast;ring
  . by_cases l:y∈a0 f a b (-1)
    . obtain ⟨k,h⟩:=H.cnt_zero_of_mem l;simp only[mH] at k h;rw[ai] at h
      simp only[k,h,j,l,↓reduceIte,or_true];push_cast;ring
    . simp only[j,l,↓reduceIte,or_self];push_cast;ring
 have i:v1 a+v1 b=2*(gM f J a:ℤ)^2+2*(gM f J b:ℤ)^2 + (4*((l6 f J (a0 f a b 1) a:ℤ)-l6 f J (a0 f a b (-1)) a)^2 +
    4*(E2 f J (a0 f a b 1) (a0 f a b (-1)) a:ℤ)*E2 f J (a0 f a b 1) (a0 f a b (-1)) b):=by
  dsimp only[v1];rw[H.cnt_dbl_a 1,H.cnt_dbl_a (-1),H.cnt_dbl_b 1,H.cnt_dbl_b (-1),kd f J a b 1 a,kd f J a b 1 b];simp only[mH];rw[ai f J (a0 f a b (-1)) (a0 f a b 1) a,ai f J (a0 f a b (-1)) (a0 f a b 1) b,<-H.cntIn_a_eq_b 1,<- H.cntIn_a_eq_b (-1)]
  simp only[b6 f a b 1,b6 f a b (-1),b5 f a b 1,b5 f a b (-1),↓reduceIte];push_cast;ring
 rw[n,show (fL f J:ℤ)=∑ y,(gM f J y:ℤ)^2 by rw[fL];push_cast;rfl,c v1,c _,lH rfl d,lO,<- lV];linear_combination i
lemma pot_dbl_ge:2*(fL f J:ℤ) <=(fL (g9 a b 1 (a0 f a b 1) f) (i2 J (a0 f a b 1) (a0 f a b (-1))):ℤ) +
     fL (g9 a b (-1) (a0 f a b (-1)) f) (i2 J (a0 f a b (-1)) (a0 f a b (-(-1)))) /\∀ y,y≠a->y≠b->y∉a0 f a b 1->y∉a0 f a b (-1) ->2*(fL f J:ℤ) +
      2*((l6 f J (a0 f a b 1) y:ℤ)-l6 f J (a0 f a b (-1)) y)^2 <=(fL (g9 a b 1 (a0 f a b 1) f) (i2 J (a0 f a b 1) (a0 f a b (-1))):ℤ) +
      fL (g9 a b (-1) (a0 f a b (-1)) f) (i2 J (a0 f a b (-1)) (a0 f a b (-(-1)))):=by
 rw[H.pot_dbl_sum];have i:0<=4*((l6 f J (a0 f a b 1) a:ℤ)-l6 f J (a0 f a b (-1)) a)^2 +
   4*(E2 f J (a0 f a b 1) (a0 f a b (-1)) a:ℤ) *
    E2 f J (a0 f a b 1) (a0 f a b (-1)) b:=by positivity
 have e:∀ y∈(univ.erase a).erase b,(0:ℤ) <=(if y∈a0 f a b 1\/y∈a0 f a b (-1) then 0 else
    2*((l6 f J (a0 f a b 1) y:ℤ)-l6 f J (a0 f a b (-1)) y)^2):=fun y _=>by split_ifs <;> positivity
 refine ⟨by linarith [nA e],fun y d c k j=>?_⟩;have g:y∈(univ.erase a).erase b:=nN.mpr ⟨c,nN.mpr ⟨d,lK y⟩⟩
 have h:=nB e g;rw[lS (by tauto:¬ (y∈a0 f a b 1\/y∈a0 f a b (-1)))] at h;linarith
lemma full_dbl (c:Z) (d:∀ x,p9 f J x=1) (w:κ ⊕ a0 f a b c->Z):p9 (g9 a b c (a0 f a b c) f) (i2 J (a0 f a b c) (a0 f a b (-c))) w =1:=by
 obtain ⟨-,-,e,-,-,-⟩:=H.dbl_ex c rfl;have h:=e (fun _=>1) w;simp only[oe,ml] at h;unfold p9;rw[h];exact d _
end Y5
end DblCounts
section BindF
variable {κ:Type*} [fT κ] [dE κ] {L:Type*} {I₀:O} {r₀ c:ℕ} {f:(κ->Z)->Z} {J:Y κ} {lab:κ->L}
def k0 (f:(κ->Z)->Z) (J:Y κ) (y:κ) (x:κ->Z):O:=∑ l∈J,(if y∈c3 (E l (X f)) then (1:O) else 0) * (if x∈c2 (a3 (E l (X f))) then 1 else 0)
lemma dU (f:(κ->Z)->Z) (J:Y κ) (y:κ) (v7:(κ->Z)->O):∑ x,k0 f J y x*v7 x=∑ l∈J,(if y∈c3 (E l (X f)) then (1:O) else 0) *
   ∑ x∈c2 (a3 (E l (X f))),v7 x:=by
 unfold k0
 simp_rw [nx];rw[mO];refine lH rfl fun l _=>?_;rw[lV];have h:∀ x,(if y∈c3 (E l (X f)) then (1:O) else 0) * (if x∈c2 (a3 (E l (X f))) then 1 else 0)*v7 x =if x∈c2 (a3 (E l (X f))) then (if y∈c3 (E l (X f)) then (1:O) else 0)*v7 x else 0:=by
  intro x;split_ifs <;> ring
 rw[lH rfl fun x _=>h x,ow,nK]
lemma bb {y:κ} {x:κ->Z} (h:k0 f J y x≠0):∃ l∈J,y∈c3 (E l (X f))/\x∈c2 (a3 (E l (X f))):=by
 obtain ⟨l,a,hne⟩:=mL h;refine ⟨l,a,?_,?_⟩
 . by_contra h'
   rw[lS h',mn] at hne;exact hne rfl
 . by_contra h'
   rw[lS h',me] at hne;exact hne rfl
lemma aj (b:∀ x,p9 f J x<=1) {x:κ->Z} {l l':κ} (g:l∈J) (c:l'∈J) (e:x∈c2 (a3 (E l (X f)))) (a:x∈c2 (a3 (E l' (X f)))):l=l':=by
 by_contra hne;have h:(2:O)<=p9 f J x:=by
  unfold p9
  calc (2:O)=∑ k∈{l,l'},if x∈c2 (a3 (E k (X f))) then (1:O) else 0:= by
        rw[sum_pair hne,lR e,lR a];norm_num
   _ <= _:= by
        refine lU ?_ fun k _ _=>by split_ifs <;> norm_num
        intro k d;rcases mc.mp d with rfl|d
        . exact g
        . rw[lN.mp d]
          exact c
 linarith [b x]
lemma ak (a:∀ x,p9 f J x=1) (x:κ->Z):∃ l∈J,x∈c2 (a3 (E l (X f))):=by
 have h:p9 f J x≠0:=by
  rw[a x];exact oJ
 obtain ⟨l,d,b⟩:=mL h;exact ⟨l,d,by_contra fun c=>b (lS c)⟩
lemma gN (a:∀ x,p9 f J x<=1) (y:κ) {x:κ->Z} {l:κ} (c:l∈J) (b:x∈c2 (a3 (E l (X f)))):k0 f J y x=if y∈c3 (E l (X f)) then 1 else 0:=by
 unfold k0;rw[mo l]
 . rw[lR b,mm]
 . intro l' hl' hne
   have:x∉c2 (a3 (E l' (X f))):=fun h=>hne (aj a hl' c h b);rw[lS this,me]
 . intro h
   exact absurd c h
lemma ke (hJ:Good I₀ r₀ c f J lab) (hI:0<I₀) (b:∀ x,p9 f J x=1) (y:κ) (x:κ->Z):k0 f J y (a4 y x)=k0 f J y x:=by
 obtain ⟨l₁,hl₁,hx₁⟩:=ak b x;obtain ⟨l₂,d₂,hx₂⟩:=ak b (a4 y x);rw[gN hJ.le_one y d₂ hx₂,gN hJ.le_one y hl₁ hx₁];have e:∀ {l l':κ} {z:κ->Z},l∈J->l'∈J ->z∈c2 (a3 (E l (X f)))->a4 y z∈c2 (a3 (E l' (X f))) ->y∉c3 (E l (X f))->l=l':=by
  intro l l' z d hl' n hz' p;have j:y∉d2 (a3 (E l (X f))):=by
   intro a;rw[c7] at a;obtain ⟨β,hβ,k⟩:=a;exact p (XA (Ne.symm hβ) k (hJ.supp_nonempty hI d))
  have g:a4 y z∈c2 (a3 (E l (X f))):=(u1 (hJ.supp_nonempty hI d) j).mpr n
  exact aj hJ.le_one d hl' g hz'
 by_cases m:y∈c3 (E l₁ (X f))
 . by_cases i:y∈c3 (E l₂ (X f))
   . rw[lR m,lR i]
   . have h:=e d₂ hl₁ hx₂ (by rwa[D4]) i
     rw[h] at i;exact absurd m i
 . have h:=e hl₁ d₂ hx₁ hx₂ m
   rw[h]
lemma cb (hJ:Good I₀ r₀ c f J lab) (hI:0<I₀) (a:∀ x,p9 f J x=1) {y:κ} {S:Y κ} (b:y∈S):N (k0 f J y) S=0:=by
 rw[N];have h:=i9 y (fun x=>k0 f J y x*U S x) fun x=>by rw[ke hJ hI a,m0 b,pk]
 rw[h,me]
end BindF
section BindDbl
variable {κ:Type*} [fT κ] [dE κ] {L:Type*} {I₀:O} {r₀ c d:ℕ} {f:(κ->Z)->Z} {J:Y κ} {lab:κ->L} {a b:κ}
namespace Y5
variable (H:Y5 d I₀ r₀ c f J lab a b)
include H
lemma bindF_dbl (c:Z) {y:κ} (e:y≠a) (d:y≠b) (g:y∉a0 f a b c) (w:κ ⊕ a0 f a b c->Z):k0 (g9 a b c (a0 f a b c) f) (i2 J (a0 f a b c) (a0 f a b (-c))) (inl y) w=g9 a b c (a0 f a b c) (k0 f J y) w:=by
 obtain ⟨-,-,i,-,-,k⟩:=H.dbl_ex c rfl;rw[G6];have h:=i (fun l=>if y∈c3 (E l (X f)) then 1 else 0) w;unfold k0;rw[<- h];refine lH rfl fun l' hl'=>?_;congr 1;rcases l' with l|v
 . obtain ⟨j,hlV'⟩:=X2.mp hl'
   simp only[nL];exact pe (H.rel_inl_of_ne c j hlV' e d) rfl rfl
 . simp only[elim_inr]
   rw[k v];exact pe (by rw[x7];exact and_iff_left g) rfl rfl
lemma sum_hull_pair {l:κ} (g:l∈J):∑ x∈c2 (a3 (E l (X f))),U {a,b} x =((if l∈a0 f a b 1 then (1:O) else 0) - (if l∈a0 f a b (-1) then 1 else 0)) * (c2 (a3 (E l (X f)))).card:=by
 have d:∀ x:κ->Z,U {a,b} x=sG (x a*x b):=fun x=>by rw[U,pl H.hab,n3]
 by_cases j:l∈a0 f a b 1
 . have i:l∉a0 f a b (-1):=e0 j
   rw[lR j,lS i,pc,ml,nG,vf,vC]
   refine lH rfl fun x k=>?_;rw[d,aS (H.hne g) (fun z n=>H.side j n) x k,j3]
 . by_cases i:l∈a0 f a b (-1)
   . rw[lS j,lR i,zero_sub,neg_one_mul,nG,vf,vC,<- nM]
     refine lH rfl fun x k=>?_;rw[d,aS (H.hne g) (fun z n=>H.side i n) x k,m5,j3]
   . rw[lS j,lS i,pc,mn]
     by_contra hne;obtain ⟨r,ha',b',hb',hab',e⟩:=z8 ⟨a,md a {b}⟩ hne
     have m:b3 (a3 (E l (X f))) a b:=by
      rw[mc,lN] at ha' hb';rcases ha' with q|q <;> rcases hb' with p|p <;> rw[q,p] at e hab'
      . exact absurd rfl hab'
      . exact e
      . exact e.symm
      . exact absurd rfl hab'
     obtain ⟨x₀,hx₀⟩:=H.hne g;have c:=C6 H.hab (x₀ a*x₀ b) (H.hla g) (H.hlb g) (H.hne g)
      fun x k=>m x k x₀ hx₀
     rcases lQ (x₀ a*x₀ b) with h|h
     . rw[h] at c
       exact j c
     . rw[h] at c
       exact i c
lemma fourier_pair_eq_zero {y:κ} (h:l6 f J (a0 f a b 1) y=l6 f J (a0 f a b (-1)) y):N (k0 f J y) {a,b}=0:=by
 rw[N,dU];have hcard:∀ l∈J,((c2 (a3 (E l (X f)))).card:O) =2^fc κ/2^c:=by
  intro l d;have g:=g6 (H.hne d);rw[H.hJ.eqCount_eq l d] at g;rw[eq_div_iff (by positivity)];exact_mod_cast g
 have e:∑ l∈J,(if y∈c3 (E l (X f)) then (1:O) else 0) *
   ∑ x∈c2 (a3 (E l (X f))),U {a,b} x =((l6 f J (a0 f a b 1) y:O)-l6 f J (a0 f a b (-1)) y) * (2^fc κ/2^c):=by
  rw[l6,l6,vf,vf,<- mW,nx];refine lH rfl fun l d=>?_;rw[H.sum_hull_pair d,hcard l d];by_cases i:y∈c3 (E l (X f)) <;>
   by_cases k:l∈a0 f a b 1 <;> by_cases j:l∈a0 f a b (-1) <;>
   simp[i,k,j]
 rw[e,h,sub_self,mn,me]
end Y5
end BindDbl
section Optimal
variable {κ:Type} [fT κ] [dE κ] {L:Type} {I₀:O} {r₀ c d Q:ℕ} {f:(κ->Z)->Z} {J:Y κ} {lab:κ->L} {a b:κ}
def la (d:ℕ) (I₀:O) (r₀ c Q:ℕ) (f:(κ->Z)->Z) (J:Y κ) (lab:κ->L):Prop:=B4 d f/\Good I₀ r₀ c f J lab/\(∀ x,p9 f J x=1)/\fL f J=Q
def cV (d:ℕ) (I₀:O) (r₀ c Q:ℕ) (L:Type):Prop:=∀ (κ:Type) [fT κ] [dE κ] (f:(κ->Z)->Z) (J:Y κ) (lab:κ->L),B4 d f->Good I₀ r₀ c f J lab->(∀ x,p9 f J x=1)->fL f J<=Q
def gO (f:(κ->Z)->Z) (J:Y κ) (y:κ) (S:Y κ):Prop:=∃ σ:O,(∀ x,k0 f J y x≠0->U S x=σ) /\ (∀ x,E y (X f) x≠0->U S x=σ)
def li (d:ℕ) (I₀:O) (r₀ c Q:ℕ) (L:Type) (s:ℕ):Prop:=∀ (κ:Type) [fT κ] [dE κ] (f:(κ->Z)->Z) (J:Y κ) (lab:κ->L),la d I₀ r₀ c Q f J lab->∀ (y:κ) (T:Y κ),T.card<s ->N (k0 f J y) T≠0->gO f J y T
lemma al (hab:a≠b) {S:Y κ} (i:a∈S) (j:b∈S):∃ T:Y κ,a∉T/\b∉T/\insert a (insert b T)=S/\T.card<S.card /\∀ x:κ->Z,U S x=sG (x a*x b)*U T x:=by
 have e:b∈S.erase a:=nN.mpr ⟨hab.symm,j⟩;have g:a∉(S.erase a).erase b:=fun h =>
  np (oP h) rfl
 have d:b∉(S.erase a).erase b:=fun h=>np h rfl;have c:insert a (insert b ((S.erase a).erase b))=S:=by rw[nl e,nl i]
 refine ⟨(S.erase a).erase b,g,d,c, (oy e).trans (oy i),fun x=>?_⟩
 have f:a∉insert b ((S.erase a).erase b):=by
  rw[mc,oq];exact ⟨hab,g⟩
 conv_lhs=>rw[<- c]
 rw[n3,U,U,nn f,nn d,mg]
namespace Y5
variable (H:Y5 d I₀ r₀ c f J lab a b)
include H
lemma opt_dbl (s:la d I₀ r₀ c Q f J lab) (z:cV d I₀ r₀ c Q L):(∀ e:Z,la d I₀ r₀ c Q (g9 a b e (a0 f a b e) f) (i2 J (a0 f a b e) (a0 f a b (-e))) (Sum.elim lab fun v=>lab v.1)) /\∀ {y:κ},y≠a->y≠b->y∉a0 f a b 1->y∉a0 f a b (-1) ->l6 f J (a0 f a b 1) y=l6 f J (a0 f a b (-1)) y:=by
 have g:∀ e:Z,B4 d (g9 a b e (a0 f a b e) f) /\Good I₀ r₀ c (g9 a b e (a0 f a b e) f) (i2 J (a0 f a b e) (a0 f a b (-e))) (Sum.elim lab fun v=>lab v.1) /\∀ w,p9 (g9 a b e (a0 f a b e) f) (i2 J (a0 f a b e) (a0 f a b (-e))) w=1:=fun e=>by
  obtain ⟨k,j,-⟩:=H.dbl_ex e rfl;exact ⟨k,j,H.full_dbl e s.2.2.1⟩
 have i:∀ e:Z,fL (g9 a b e (a0 f a b e) f) (i2 J (a0 f a b e) (a0 f a b (-e)))<=Q:=fun e=>by
  obtain ⟨k,j,A⟩:=g e;exact z _ _ _ _ k j A
 obtain ⟨x,hge'⟩:=H.pot_dbl_ge;have u:=s.2.2.2;have k:=i 1;have j:=i (-1);refine ⟨fun e=>?_,fun {y} m l p n=>?_⟩
 . have hε:fL (g9 a b e (a0 f a b e) f) (i2 J (a0 f a b e) (a0 f a b (-e)))=Q:=by
    rcases lQ e with rfl|rfl <;> omega
   exact ⟨(g e).1,(g e).2.1,(g e).2.2,hε⟩
 . have h:=hge' y m l p n
   have C:(fL (g9 a b 1 (a0 f a b 1) f) (i2 J (a0 f a b 1) (a0 f a b (-1))):ℤ)<=Q:=by exact_mod_cast k
   have B:(fL (g9 a b (-1) (a0 f a b (-1)) f) (i2 J (a0 f a b (-1)) (a0 f a b (-(-1)))):ℤ)<=Q:=by
    exact_mod_cast j
   have t:(fL f J:ℤ)=Q:=by exact_mod_cast u
   have q:((l6 f J (a0 f a b 1) y:ℤ)-l6 f J (a0 f a b (-1)) y)^2<=0:=by linarith
   have D:(l6 f J (a0 f a b 1) y:ℤ)-l6 f J (a0 f a b (-1)) y=0:=(oZ mB).mp (mr q (mZ _))
   omega
lemma step_side {y:κ} {S:Y κ} (v:a∈S) (u:b∈S) {g:Z} (q:y∈a0 f a b g) (w:N (k0 f J y) S≠0) (A:∀ T:Y κ,T.card<S.card->N (k0 f J y) T≠0->gO f J y T):gO f J y S:=by
 obtain ⟨T,-,-,-,k,d⟩:=al H.hab v u;have c:∀ x,k0 f J y x≠0->x a*x b=g:=by
  intro x e;obtain ⟨l,r,m,n⟩:=bb e;exact aS (H.hne r) (fun z t=>H.side (H.onSide_of_rel q r m) t) x n
 have i:∑ x,k0 f J y x*U T x=sG g*∑ x,k0 f J y x*U S x:=by
  rw[lV];refine lH rfl fun x _=>?_;by_cases e:k0 f J y x=0
  . rw[e,mn,mn,me]
  . rw[d x,c x e]
    linear_combination (-(k0 f J y x*U T x))*m6 g
 have p:N (k0 f J y) T=sG g*N (k0 f J y) S:=by
  rw[N,N,i];ring
 have j:N (k0 f J y) T≠0:=by
  rw[p];exact mC (sgn_ne_zero g) w
 obtain ⟨s,hσ1,hσ2⟩:=A T k j;refine ⟨sG g*s,fun x e=>?_,fun x e=>?_⟩
 . rw[d x,c x e,hσ1 x e]
 . rw[d x,H.side q (b4.mpr e),hσ2 x e]
lemma step_main (V:la d I₀ r₀ c Q f J lab) (hQ:cV d I₀ r₀ c Q L) {y:κ} {S:Y κ} (ha:a∈S) (hb:b∈S) (t:y≠a) (s:y≠b) (C:y∉a0 f a b 1) (B:y∉a0 f a b (-1)) (P:N (k0 f J y) S≠0) (IH:li d I₀ r₀ c Q L S.card):gO f J y S:=by
 obtain ⟨T,v,u,n,q,p⟩:=al H.hab ha hb;have he:=H.fourier_pair_eq_zero ((H.opt_dbl V hQ).2 t s C B);have hα:∀ e:Z,(2:O)/2^fc κ*∑ x∈univ.filter (fun x:κ->Z=>x a*x b=e),k0 f J y x=N (k0 f J y) ∅:=fun e=>by
  have h:=G5 (k0 f J y) H.hab e (T:=∅) (nf a) (nf b);rw[insert_empty,he,me,nj] at h;simpa only [e5,mm] using h
 have hβ:∀ e:Z,(2:O)/2^fc κ*∑ x∈univ.filter (fun x:κ->Z=>x a*x b=e),k0 f J y x*U T x=N (k0 f J y) T+sG e*N (k0 f J y) S:=fun e=>by have h:=G5 (k0 f J y) H.hab e v u;rwa[n] at h
 have g:∀ (e:Z) (k:O),(∀ x,x a*x b=e->k0 f J y x≠0->U T x=k) ->∑ x∈univ.filter (fun x:κ->Z=>x a*x b=e),k0 f J y x*U T x=k*∑ x∈univ.filter (fun x:κ->Z=>x a*x b=e),k0 f J y x:=fun e k h=>by
  rw[lV];refine lH rfl fun x i=>?_;by_cases j:k0 f J y x=0
  . rw[j];ring
  . rw[h x (lE.mp i).2 j];ring
 have m:N (k0 f J y) T=0:=by
  by_contra m;obtain ⟨k,hσ,-⟩:=IH κ f J lab V y T q m;have z:=hβ 1;have K:=hβ (-1);rw[g 1 k (fun x _ i=>hσ x i),oa,hα 1,j3,ml] at z;rw[g (-1) k (fun x _ i=>hσ x i),oa,hα (-1),m5,j3] at K;exact P (by linarith)
 have i7:∀ e:Z,∃ k:O,∀ x:κ->Z,x a*x b=e->(k0 f J y x≠0->U T x=k)/\(E y (X f) x≠0->U T x=k):=fun e=>by
  have A:y∉a0 f a b e:=by rcases lQ e with rfl|rfl <;> [exact C;exact B]
  have F:k0 (g9 a b e (a0 f a b e) f) (i2 J (a0 f a b e) (a0 f a b (-e))) (inl y)=g9 a b e (a0 f a b e) (k0 f J y):=funext fun w=>H.bindF_dbl e t s A w;have b2:E (inl y) (X (g9 a b e (a0 f a b e) f))=g9 a b e (a0 f a b e) (E y (X f)):=by rw[x5,z7 (X f) e _ t s A]
  have W:N (k0 (g9 a b e (a0 f a b e) f) (i2 J (a0 f a b e) (a0 f a b (-e))) (inl y)) (T.map QX)≠0:=by
   rw[F];have h:N (k0 f J y) T+sG e*N (k0 f J y) (insert a (insert b T))≠0:=by rw[n,m,nd];exact mC (sgn_ne_zero e) P
   by_cases D:Disjoint T (a0 f a b e)
   . rwa[o8 (k0 f J y) H.hab e (b6 f a b e) (b5 f a b e) v u D]
   . rw[p6 (k0 f J y) H.hab e (b6 f a b e) (b5 f a b e) v u D];exact oj h mB
  obtain ⟨k,hσ1,hσ2⟩:=IH _ _ _ _ ((H.opt_dbl V hQ).1 e) (inl y) (T.map QX) (by rw[mu];exact q) W;refine ⟨k,fun x i=>?_⟩;have l:U (T.map QX) (Sum.elim x fun _=>1:κ ⊕ a0 f a b e->Z)=U T x:=by rw[<- l2];rfl
  exact ⟨fun j=>l ▸ hσ1 (Sum.elim x fun _=>1) (by rw[F,d4 _ i];exact j),fun b1=>l ▸ hσ2 (Sum.elim x fun _=>1) (by rw[b2,d4 _ i];exact b1)⟩
 obtain ⟨σ₁,h₁⟩:=i7 1;obtain ⟨k₂,h₂⟩:=i7 (-1);have z:=hβ 1;have K:=hβ (-1);rw[g 1 σ₁ (fun x i j=>(h₁ x i).1 j),oa,hα 1,m,j3,ml,nd] at z;rw[g (-1) k₂ (fun x i j=>(h₂ x i).1 j),oa,hα (-1),m,m5,j3,nd] at K;have hσ:k₂=-σ₁:=by linarith [(WK.mp (show (k₂+σ₁)*N (k0 f J y) ∅=0 by linear_combination K+z)).resolve_right fun h=>P (by rw[h,me] at z;exact z.symm)]
 exact ⟨σ₁,fun x i=>by rw[p x];rcases lQ (x a*x b) with h|h <;> [rw[h,j3,ml,(h₁ x h).1 i];(rw[h,m5,j3,(h₂ x h).1 i,hσ];ring)],fun x i=>by rw[p x];rcases lQ (x a*x b) with h|h <;> [rw[h,j3,ml,(h₁ x h).2 i];(rw[h,m5,j3,(h₂ x h).2 i,hσ];ring)]⟩
end Y5
lemma lt (i:la d I₀ r₀ c Q f J lab) (hI:0<I₀) (F:cV d I₀ r₀ c Q L) {y:κ} {S:Y κ} (s:N (k0 f J y) S≠0) (B:li d I₀ r₀ c Q L S.card):gO f J y S:=by
 rcases S.eq_empty_or_nonempty with rfl|q
 . exact ⟨1,fun x _=>e5 x,fun x _=>e5 x⟩
 have p:∑ l∈J,(if y∈c3 (E l (X f)) then (1:O) else 0) *
   ∑ x∈c2 (a3 (E l (X f))),U S x≠0:=by
  rw[<- dU];intro K;apply s;rw[N,K,me]
 obtain ⟨j₀,hj₀,hj₀S⟩:=mL p;have e:∑ x∈c2 (a3 (E j₀ (X f))),U S x≠0:=by
  intro h;rw[h,me] at hj₀S;exact hj₀S rfl
 obtain ⟨a,v,b,u,hab,g⟩:=z8 q e;have H:Y5 d I₀ r₀ c f J lab a b:=⟨i.1,i.2.1,hI,hab,⟨j₀,hj₀,g⟩⟩;have k:y∉S:=fun C=>s (cb i.2.1 hI i.2.2.1 C);have z:y≠a:=fun h=>k (by rw[h];exact v);have w:y≠b:=fun h=>k (by rw[h];exact u);have t:∀ T:Y κ,T.card<S.card->N (k0 f J y) T≠0->gO f J y T:=fun T D A=>B κ f J lab i y T D A
 by_cases n:y∈a0 f a b 1
 . exact H.step_side v u n s t
 by_cases m:y∈a0 f a b (-1)
 . exact H.step_side v u m s t
 exact H.step_main i F v u z w n m s B
lemma lo (hI:0<I₀) (h:cV d I₀ r₀ c Q L) (s:ℕ):li d I₀ r₀ c Q L s:=by
 induction s using vi with
 | _ s ih =>
  intro κ _ _ f J lab i y T e b;exact lt i hI h b fun κ' _ _ g J' lab' hO' y' T' hT' a =>
   ih T.card e κ' g J' lab' hO' y' T' hT' a
end Optimal
lemma jM {ι:Type} [fT ι] [dE ι] {d:ℕ} {f₀:(ι->Z)->Z} (hf₀:G (X f₀) d) (hN₀:(M f₀).card=R d) {i₀:ι} (hi₀:i₀∈M f₀):∃ (κ:Type) (_:fT κ) (_:dE κ) (f:(κ->Z)->Z) (J:Y κ) (lab:κ->Y (Fin (fc ι))),B4 d f/\Good (e8 f₀ i₀) (c3 (E i₀ (X f₀))).card (a2 (a3 (E i₀ (X f₀)))) f J lab/\∀ x,p9 f J x=1:=by
 classical
 set c:=a2 (a3 (E i₀ (X f₀))) with hc;set I₀:=e8 f₀ i₀ with hI₀;set r₀:=(c3 (E i₀ (X f₀))).card with hr₀;have hI:0<I₀:=(C3 f₀ i₀).mpr hi₀;let e:ι ≃ Fin (fc ι):=equivFin ι;let P:ℕ->Prop:=fun m=>∃ (κ:Type) (_:fT κ) (_:dE κ) (f:(κ->Z)->Z) (J:Y κ) (lab:κ->Y (Fin (fc ι))),B4 d f/\Good I₀ r₀ c f J lab/\J.card=m
 have k:P 1:=by
  have h:=iD (comap e f₀) (e i₀);rw[C5,l5,o2] at h;exact ⟨Fin (fc ι),WY,WY,comap e f₀,{e i₀},_,⟨hf₀.comap e,(y8 e f₀).trans hN₀⟩,h,mV _⟩
 have j:∀ m,P m->m<=2^c:=by
  rintro m ⟨κ,_,_,f,J,lab,-,hJ,rfl⟩;exact hJ.card_le hI
 obtain ⟨v8,C⟩:∃ v8,v8=vA P (2^c):=⟨_,rfl⟩;have a:∀ m,P m->m<=v8:=fun m B=>by
  rw[C];exact vt (j m B) B
 have A:P v8:=by
  rw[C];exact vs (j 1 k) k
 have n:∀ (κ':Type) [fT κ'] [dE κ'] (g:(κ'->Z)->Z) (l:Y κ'),B4 d g->∀ lab':κ'->Y (Fin (fc ι)),Good I₀ r₀ c g l lab'->l.card<=v8:=fun κ' _ _ g l w lab' hJ' =>
   a _ ⟨κ',WY,WY,g,l,lab',w,hJ',rfl⟩
 have F:∀ s:ℕ,¬ ∃ (κ:Type) (_:fT κ) (_:dE κ) (f:(κ->Z)->Z) (J:Y κ) (lab:κ->Y (Fin (fc ι))),B4 d f/\Good I₀ r₀ c f J lab/\J.card=v8 /\∃ S:Y κ,S.Nonempty/\S.card=s/\N (p9 f J) S≠0:=by
  intro s;induction s using vi with
  | _ s ih =>
   rintro ⟨κ,_,_,f,J,lab,hf,hJ,b,S,t,rfl,z⟩;obtain ⟨κ',_,_,g,l,lab',w,hJ',v,T,p,q,D⟩:=kk hf hJ hI b n t z
   exact ih T.card q ⟨κ',_,_,g,l,lab',w,hJ',v,T,p,rfl,D⟩
 obtain ⟨κ,_,_,f,J,lab,hf,hJ,b⟩:=A;have u:J.Nonempty:=by
  rw[<- mj,b];exact nu vK (a 1 k)
 refine ⟨κ,WY,WY,f,J,lab,hf,hJ,hJ.one_of_fourier hI u fun S z=>?_⟩
 by_contra y;exact F S.card ⟨κ,_,_,f,J,lab,hf,hJ,b,S,z,rfl,y⟩
end L7
open L7 in
lemma lj {ι:Type} [fT ι] [dE ι] {d:ℕ} {f₀:(ι->Z)->Z} (hf₀:G (X f₀) d) (hN₀:(M f₀).card=R d) {i₀:ι} (hi₀:i₀∈M f₀):∃ (κ:Type) (_:fT κ) (_:dE κ) (f:(κ->Z)->Z) (P:b9 f (a2 (a3 (E i₀ (X f₀)))) (2^a2 (a3 (E i₀ (X f₀))))) (lab:κ->Y (Fin (fc ι))),G (X f) d/\(M f).card=R d /\(∀ j,e8 f (P.idx j)=e8 f₀ i₀) /\(∀ j,(c3 (E (P.idx j) (X f))).card=(c3 (E i₀ (X f₀))).card) /\(∀ j α β,α≠β->b3 (a3 (E (P.idx j) (X f))) α β->lab α=lab β) /\(∀ j,∀ α∈c3 (E (P.idx j) (X f)),∀ β∈c3 (E (P.idx j) (X f)),lab α=lab β->b3 (a3 (E (P.idx j) (X f))) α β) /\(∀ y S,N (P.bind y) S≠0->∃ H:O,(∀ x,P.bind y x≠0->U S x=H) /\(∀ x,E y (X f) x≠0->U S x=H)):=by
 classical
 set c:=a2 (a3 (E i₀ (X f₀)));set I₀:=e8 f₀ i₀;set r₀:=(c3 (E i₀ (X f₀))).card;have hI:0<I₀:=(C3 f₀ i₀).mpr hi₀;obtain ⟨κ₁,_,_,f₁,J₁,lab₁,hf₁,hJ₁,hcov₁⟩:=jM hf₀ hN₀ hi₀;let F:ℕ->Prop:=fun q=>∃ (κ:Type) (_:fT κ) (_:dE κ) (f:(κ->Z)->Z) (J:Y κ) (lab:κ->Y (Fin (fc ι))),la d I₀ r₀ c q f J lab
 have w:∀ q,F q->q<=2^c*(2^c*r₀):=by rintro q ⟨_,_,_,_,_,_,-,hJ,-,rfl⟩;exact kP hJ hI
 have hPq₁:F (fL f₁ J₁):=⟨κ₁,WY,WY,f₁,J₁,lab₁,hf₁,hJ₁,hcov₁,rfl⟩;set Q:=vA F (2^c*(2^c*r₀));obtain ⟨κ,_,_,f,J,lab,B⟩:=vs (w _ hPq₁) hPq₁;have W:cV d I₀ r₀ c Q (Y (Fin (fc ι))):=fun κ' _ _ g J' lab' V hJ' hcov' =>
  vt (kP hJ' hI) ⟨κ',WY,WY,g,J',lab',V,hJ',hcov',rfl⟩
 have hf:=B.1;have hJ:=B.2.1;have m:=B.2.2.1;have hconst:∀ y S,N (k0 f J y) S≠0->gO f J y S:=fun y S z =>
  lo hI W (S.card+1) κ f J lab B y S (Nat.lt_succ_self _) z
 have s:J.card=2^c:=by
  have L:=hJ.fourier_empty hI;rw[show N (p9 f J) ∅=1 by rw[N];simp only[e5,mm,m,mb,mv,m8,lX];push_cast;field_simp,ml] at L;exact_mod_cast L.symm
 let e:J ≃ Fin (2^c):=Finset.equivFinOfCardEq s;have a:∀ j,(e.symm j).1∈J:=fun j=>(e.symm j).2;have b:∀ j,(a3 (E (e.symm j).1 (X f))).Nonempty:=fun j=>hJ.supp_nonempty hI (a j);let P:b9 f c (2^c):= {
   idx:=fun j=>(e.symm j).1
   A:=fun j=>c2 (a3 (E (e.symm j).1 (X f)))
   flat:=fun j=>Q4 (b j)
   eq_hull:=fun _=>rfl
   idx_rel:=fun j=>(C3 f _).mp (lt_of_lt_of_eq hI (hJ.infl_eq _ (a j)).symm)
   idx_notMem_eqIdx:=fun j=>by
    rw[J9 (b j),c7];rintro ⟨β,hβ,p⟩;exact notMem_rel_deriv _ _ (XA (Ne.symm hβ) p (b j))
   pD:=fun j l D=>lL.mpr fun _ u n =>
    D (e.symm.injective (Subtype.ext (aj hJ.le_one (a j) (a l) u n)))
   cover:=fun x=>let ⟨k,K,T⟩:=ak m x;⟨e ⟨k,K⟩,by show x∈c2 (a3 (E (e.symm (e ⟨k,K⟩)).1 (X f)));rwa[Equiv.symm_apply_apply]⟩
   eqCount_eq:=fun j=>by rw[z2 (b j)];exact hJ.eqCount_eq _ (a j) }
 have v:∀ y,P.bind y=k0 f J y:=fun y=>funext fun x=>by
  obtain ⟨l,p,n⟩:=ak m x;rw[gN hJ.le_one y p n,b9.bind];by_cases t:y∈c3 (E l (X f))
  . rw[lR t];exact lR ⟨e ⟨l,p⟩,by show y∈c3 (E (e.symm (e ⟨l,p⟩)).1 (X f));rwa[Equiv.symm_apply_apply],by show x∈c2 (a3 (E (e.symm (e ⟨l,p⟩)).1 (X f)));rwa[Equiv.symm_apply_apply]⟩
  . rw[lS t];exact lS fun ⟨j,C,u⟩=>t (aj hJ.le_one (a j) p u n ▸ C)
 exact ⟨κ,WY,WY,f,P,lab,hf.1,hf.2,fun j=>hJ.infl_eq _ (a j),fun j=>hJ.card_rel _ (a j),fun j α β hαβ p=>hJ.lab_of_linked _ (a j) α β hαβ p,fun j α hα β hβ hαβ=>hJ.linked_of_lab _ (a j) α hα β hβ hαβ,fun y S z=>by rw[v y] at z ⊢;exact hconst y S z⟩
end
section
section Aux
lemma T4 (φ:(ι->Z)->O) (i j:ι):d7 (E i φ) j↔j≠i/\∃ T,i∈T/\j∈T/\N φ T≠0:=by
 constructor
 . rintro ⟨S,a,b⟩
   rw[q1] at b;split_ifs at b with f
   . exact absurd rfl b
   . exact ⟨fun h=>f (h ▸ a),insert i S,md i S,mh a,b⟩
 . rintro ⟨c,T,e,d,g⟩
   refine ⟨T.erase i,nN.mpr ⟨c,d⟩,?_⟩;rw[q1,lS (oW i T),nl e];exact g
lemma n6 (φ:(ι->Z)->O) (i j:ι):j∈c3 (E i φ)↔j≠i/\∃ T,i∈T/\j∈T/\N φ T≠0:=by
 rw[o6,T4]
lemma G1 {α:Type*} [fT α] (c:α->O) (m:α->Y ι) {φ:(ι->Z)->O} (hφ:∀ x,φ x=∑ t,c t*U (m t) x) (d:∀ t t',c t≠0->c t'≠0->m t=m t'->t=t') (P:Y ι->Prop) [DecidablePred P]:∑ T∈univ.filter P,N φ T^2=∑ t∈univ.filter (fun t=>P (m t)),c t^2:=by
 have e:∀ T,N φ T^2=∑ t∈univ.filter (fun t=>m t=T),c t^2:=by
  intro T;rw[e7 univ c m hφ T];by_cases h:∃ t∈univ.filter (fun t=>m t=T),c t≠0
  . obtain ⟨t₀,ht₀,hc₀⟩:=h
    have b:∀ t∈univ.filter (fun t=>m t=T),t≠t₀->c t=0:=by
     intro t a hne;by_contra hc;exact hne (d t t₀ hc hc₀ ((lE.mp a).2.trans (lE.mp ht₀).2.symm))
    rw[ox t₀ ht₀ b,ox t₀ ht₀ fun t a hne=>by rw[b t a hne];ring]
  . push Not at h
    rw[mw h,mw fun t a=>by rw[h t a];ring]
    ring
 simp_rw [e];rw[sum_fiberwise_eq_sum_filter];congr 1;ext t;simp
lemma g4 {L:Y ι} {v7:(ι->Z)->O} {t:Y ι × Fin 4} (a:q6 L v7 t≠0):N v7 t.1≠0:=fun h=>a (F1 h)
lemma s4 {L:Y ι} {v7:(ι->Z)->O} {t:Y ι × Fin 4} (a:q6 L v7 t≠0) (b:t.2≠0):¬ Disjoint t.1 L:=fun c=>a (by simp[q6,c,b])
lemma cW (L:Y ι) (t:Y ι × Fin 4):(v9 L t).card<=t.1.card+1:=by
 obtain ⟨S,j⟩:=t
 fin_cases j
 . simp
 . simpa using op (o1 L) (S.map (m4 L))
 . simp
 . simpa using op (o1 L) (S.map (s8 L))
lemma O4 {L:Y ι} {g:(ι->Z)->Z} {b:ℕ} (hL:∀ y∈L,a1 (X g) y<=b) {t:Y ι × Fin 4} (d:q6 L (X g) t≠0):v9 L t=t.1.map (m4 L)\/(v9 L t).card<=b+1:=by
 have h:=g4 d;have f:=s4 d;obtain ⟨S,j⟩:=t;by_cases e:j=0
 . subst e
   exact Or.inl rfl
 . obtain ⟨y,a,c⟩:=mN.mp (f e)
   have l:S.card<=a1 (X g) y:=d9 a h;have k:=hL y c;have i:(v9 L (S,j)).card<=S.card+1:=cW L (S,j);exact Or.inr (by omega)
lemma J6 {L:Y ι} {g:(ι->Z)->Z} {b:ℕ} (hL:∀ y∈L,a1 (X g) y<=b) (v:o5 L) {m:ℕ} (e:b+1<=m) (d:∀ S,v∈S.map (m4 L)->N (X g) S≠0->S.card<=m):a1 (X (ap L g)) v<=m:=by
 refine w4 fun T a f=>?_;obtain ⟨t,-,rfl,c⟩:=f9 univ _ _ (q3 L g) f;rcases O4 hL c with h|h
 . rw[h] at a ⊢
   rw[mu];exact d _ a (g4 c)
 . omega
lemma aC {L:Y ι} {g:(ι->Z)->Z} {b d:ℕ} (e:G (X g) d) (hL:∀ y∈L,a1 (X g) y<=b) (f:b<d):G (X (ap L g)) d:=by
 intro T c;by_contra hne;obtain ⟨t,-,rfl,a⟩:=f9 univ _ _ (q3 L g) hne;rcases O4 hL a with h|h
 . rw[h,mu] at c
   exact g4 a (e _ c)
 . omega
lemma N0 {L:Y ι} {t:Y ι × Fin 4} {y:ι} (h:(inl y:o5 L)∈v9 L t):y∈t.1:=by
 obtain ⟨S,j⟩:=t;have hc:(inl y:o5 L)∈S.map (s8 L)->y∈S:=by
  intro c;obtain ⟨x,d,a⟩:=mF.mp c;by_cases b:x∈L
  . simp[s8,J3,b] at a
  . simp only[s8,Embedding.coeFn_mk,J3,nP b,inl.injEq] at a
    exact a ▸ d
 fin_cases j <;>
  simp only[Fin.zero_eta,w0,Fin.mk_one,w5,Fin.reduceFinMk,y9,q2] at h ⊢
 . exact k3.mp h
 . rcases mc.mp h with h|h
   . simp[o1] at h
   . exact k3.mp h
 . exact hc h
 . rcases mc.mp h with h|h
   . simp[o1] at h
   . exact hc h
lemma Z3 {L:Y ι} {t:Y ι × Fin 4} {y:ι} (a:y∈L) (h:(inl y:o5 L)∈v9 L t):v9 L t⊆insert (o1 L) (t.1.map (m4 L)):=by
 obtain ⟨S,j⟩:=t
 fin_cases j <;>
  simp only[Fin.zero_eta,w0,Fin.mk_one,w5,Fin.reduceFinMk,y9,q2] at h ⊢
 . exact subset_insert _ _
 . exact Subset.rfl
 . exact absurd h (C7 a)
 . rcases mc.mp h with h|h
   . simp[o1] at h
   . exact absurd h (C7 a)
lemma R5 (L S:Y ι) (j:Fin 4):o1 L∈v9 L (S,j)↔j=1\/j=3:=by
 fin_cases j
 . exact pv (b7 L S) (by decide)
 . exact oK (md _ _) (by decide)
 . exact pv (d3 L S) (by decide)
 . exact oK (md _ _) (by decide)
lemma et (L S:Y ι) (j:Fin 4):(v9 L (S,j)).erase (o1 L) =if j=0\/j=1 then S.map (m4 L) else S.map (s8 L):=by
 fin_cases j
 . exact oG (b7 L S)
 . exact oo (b7 L S)
 . exact oG (d3 L S)
 . exact oo (d3 L S)
lemma fs {L:Y ι} {v7:(ι->Z)->O} {t t':Y ι × Fin 4} (m:q6 L v7 t≠0) (f:q6 L v7 t'≠0) (h:v9 L t=v9 L t'):t=t':=by
 obtain ⟨S,j⟩:=t;obtain ⟨l,j'⟩:=t';have n:j≠0->¬ Disjoint S L:=s4 m;have g:j'≠0->¬ Disjoint l L:=s4 f;have k:(j=1\/j=3)↔(j'=1\/j'=3):=by rw[<- R5 L S,<- R5 L l,h]
 have d:=WZ (erase · (o1 L)) h;simp only[et] at d;have key₁:∀ a b:Fin 4,(a=0\/a=1)->(b=0\/b=1) ->((a=1\/a=3)↔(b=1\/b=3))->a=b:=by decide
 have key₂:∀ a b:Fin 4,¬ (a=0\/a=1)->¬ (b=0\/b=1) ->((a=1\/a=3)↔(b=1\/b=3))->a=b:=by decide
 by_cases e:j=0\/j=1 <;> by_cases c:j'=0\/j'=1
 . rw[lR e,lR c] at d
   exact Prod.ext (os _ d) (key₁ j j' e c k)
 . rw[lR e,lS c] at d
   exact absurd d (q7 (g fun i=>c (Or.inl i)))
 . rw[lS e,lR c] at d
   exact absurd d.symm (q7 (n fun i=>e (Or.inl i)))
 . rw[lS e,lS c] at d
   exact Prod.ext (os _ d) (key₂ j j' e c k)
lemma I7 {L:Y ι} {g:(ι->Z)->Z} {y:ι} (h:d7 (X (ap L g)) (inl y)):d7 (X g) y:=by
 obtain ⟨T,a,c⟩:=h;obtain ⟨t,-,rfl,b⟩:=f9 univ _ _ (q3 L g) c;exact ⟨t.1,N0 a,g4 b⟩
lemma eY {L:Y ι} {g:(ι->Z)->Z} {y:ι} (h:y∈L) (e:d7 (X g) y) {v:o5 L} (l:v=inl y\/v=inr (inl ⟨y,h⟩)\/v=o1 L):d7 (X (ap L g)) v/\a1 (X g) y+1<=a1 (X (ap L g)) v:=by
 obtain ⟨S,d,k,hcard⟩:=o4 e;have j:¬ Disjoint S L:=mN.mpr ⟨y,d,h⟩;obtain ⟨n,m⟩:=S2 L g j;have a:N (X (ap L g)) (insert (o1 L) (S.map (m4 L)))≠0:=by
  rw[n];exact oj k mB
 have b:N (X (ap L g)) (insert (o1 L) (S.map (s8 L)))≠0:=by
  rw[m];exact neg_ne_zero.mpr (oj k mB)
 have f:(insert (o1 L) (S.map (m4 L))).card=a1 (X g) y+1:=by rw[lP (b7 L S),mu,hcard]
 have i:(insert (o1 L) (S.map (s8 L))).card=a1 (X g) y+1:=by rw[lP (d3 L S),mu,hcard]
 rcases l with rfl|rfl|rfl
 . have c:(inl y:o5 L)∈insert (o1 L) (S.map (m4 L)):=mh (k3.mpr d)
   exact ⟨⟨_,c,a⟩,f ▸ d9 c a⟩
 . have c:(inr (inl ⟨y,h⟩):o5 L)∈insert (o1 L) (S.map (s8 L)):=mh ((B8 h).mpr d)
   exact ⟨⟨_,c,b⟩,i ▸ d9 c b⟩
 . have c:o1 L∈insert (o1 L) (S.map (m4 L)):=md _ _
   exact ⟨⟨_,c,a⟩,f ▸ d9 c a⟩
lemma cX {L:Y ι} {g:(ι->Z)->Z} {b:ℕ} (hL:∀ y∈L,a1 (X g) y<=b) {y:ι} (c:d7 (X g) y) (d:b+1<=a1 (X g) y):d7 (X (ap L g)) (inl y) /\a1 (X (ap L g)) (inl y)=a1 (X g) y:=by
 obtain ⟨S,e,k,hcard⟩:=o4 c;have i:Disjoint S L:=by
  rw[lL];intro x f h;have m:=d9 f k;have l:=hL x h;omega
 have hne:N (X (ap L g)) (S.map (m4 L))≠0:=by
  rw[aJ L g i];exact k
 have j:(inl y:o5 L)∈S.map (m4 L):=k3.mpr e;refine ⟨⟨_,j,hne⟩,mr ?_ ?_⟩
 . exact J6 hL _ d fun S' hS' a =>
    d9 (k3.mp hS') a
 . have:=d9 j hne
   rwa[mu,hcard] at this
lemma jk (L:Y ι) (g:(ι->Z)->Z) {i:ι} (d:i∈L):e8 (ap L g) (inl i)*2=e8 g i:=by
 rw[r7,r7,G1 (q6 L (X g)) (v9 L) (q3 L g) (fun t t' j ht' h=>fs j ht' h) (fun T=>inl i∈T),my,my,nO,nx]
 refine lH rfl fun S _=>?_;have c:(inl i:o5 L)≠o1 L:=dM L i;have f:(inl i:o5 L)∈insert (o1 L) (S.map (m4 L))↔i∈S:=by rw[mc,k3,or_iff_right c]
 have b:(inl i:o5 L)∉S.map (s8 L):=C7 d;have e:(inl i:o5 L)∉insert (o1 L) (S.map (s8 L)):=by
  rw[mc,oq];exact ⟨c,b⟩
 rw[Fin.sum_univ_four];simp only[w0,w5,y9,q2,k3,f,b,e,↓reduceIte,nj]
 by_cases a:i∈S
 . have k:¬ Disjoint S L:=mN.mpr ⟨i,a,d⟩
   simp[a,q6,k];ring
 . simp only[a,↓reduceIte,nj,mn]
lemma cY (L:Y ι) (g:(ι->Z)->Z) {i:ι} (j:i∈L):c3 (E (inl i) (X (ap L g))) ⊆
   insert (o1 L) ((c3 (E i (X g))).map (m4 L)):=by
 intro v f;obtain ⟨c,T,a,d,k⟩:=(n6 _ _ _).mp f;obtain ⟨t,-,rfl,h⟩:=f9 univ _ _ (q3 L g) k;have e:=N0 a;rcases mc.mp (Z3 j a d) with rfl | hv'
 . exact md _ _
 . obtain ⟨y,b,rfl⟩:=mF.mp hv'
   refine mh (mem_map_of_mem _ ((n6 _ _ _).mpr
    ⟨?_,t.1,e,b,g4 h⟩))
   rintro rfl;exact c rfl
lemma T5 (d:ℕ) (f:(ι->Z)->Z) (S:Y ι):N (X (r5 d f)) (q8 d S)=N (X f) S:=by
 rw[e7 univ _ _ (A5 d f),mo S]
 . intro S' hS' hne
   simp only[lE,lK,mf] at hS';exact absurd (F2 d hS') hne
 . simp
lemma eu (d:ℕ) (f:(ι->Z)->Z) (i:ι):e8 (r5 d f) (inl i)=e8 f i:=by
 rw[r7,r7,G1 (N (X f)) (q8 d) (A5 d f) (fun S S' _ _ h=>F2 d h) (fun T=>inl i∈T)]
 simp_rw [C0]
lemma X7 (d:ℕ) (f:(ι->Z)->Z) (i:ι):c3 (E (inl i) (X (r5 d f))) ⊆
   insert (inr ()) ((c3 (E i (X f))).map QX):=by
 intro v e;obtain ⟨c,T,b,a,g⟩:=(n6 _ _ _).mp e;obtain ⟨S,-,rfl,j⟩:=f9 univ _ _ (A5 d f) g;rcases v with y | ⟨⟩
 . rw[C0] at b a
   exact mh (mF.mpr ⟨y,(n6 _ _ _).mpr
    ⟨fun h=>c (h ▸ rfl),S,b,a,j⟩,rfl⟩)
 . exact md _ _
lemma aD {d:ℕ} {f:(ι->Z)->Z} {S:Y ι} (h:N (X f) S≠0) (b:(d+S.card) % 2=1):(M f).card<(M (r5 d f)).card:=by
 have e:inr ()∈M (r5 d f):=i8 (T:=q8 d S) (by rw[T5];exact h) (by simp[q8,b])
 have a:insert (inr ()) ((M f).map QX) ⊆
   M (r5 d f):=by
  intro v c;rcases mc.mp c with rfl|c
  . exact e
  . obtain ⟨j,g,rfl⟩:=mF.mp c
    exact mR.mpr (T8 (mR.mp g))
 have:=lM a;rwa[lP (by simp),mu] at this
end Aux
lemma fM {ι:Type} [fT ι] [dE ι] (h:(ι->Z)->Z) {d b:ℕ} (V:b<d) (hh:G (X h) d) (D:∀ j∈M h,b<=a1 (X h) j) {i:ι} (hi:i∈M h) (F:a1 (X h) i=b):∃ (κ:Type) (_:fT κ) (_:dE κ) (p:(κ->Z)->Z) (z:κ),G (X p) d/\(∀ j∈M p,b+1<=a1 (X p) j) /\z∈M p/\a1 (X p) z=b+1 /\t0 d (X p)=t0 d (X h)+2^(d-(b+1)) /\e8 p z*2=e8 h i /\(c3 (E z (X p))).card<=(c3 (E i (X h))).card+1 /\∃ S,z∈S/\N (X p) S≠0/\S.card=b:=by
 classical
 obtain ⟨L,c⟩:∃ L:Y ι,∀ y,y∈L↔d7 (X h) y/\a1 (X h) y<=b:=⟨univ.filter fun y=>d7 (X h) y/\a1 (X h) y<=b,fun y=>by simp⟩
 have hL:∀ y∈L,a1 (X h) y<=b:=fun y f=>((c y).mp f).2;have r:∀ y∈L,a1 (X h) y=b:=fun y f =>
  mr (hL y f) (D y ((b0 h y).mp ((c y).mp f).1))
 have k:d7 (X h) i:=(b0 h i).mpr hi;have g:i∈L:=(c i).mpr ⟨k,F.le⟩;have e:∀ y (f:y∈L) (v:o5 L),(v=inl y\/v=inr (inl ⟨y,f⟩)\/v=o1 L) ->d7 (X (ap L h)) v/\a1 (X (ap L h)) v=b+1:=by
  intro y f v P;obtain ⟨C,J⟩:=eY f ((c y).mp f).1 P;rw[r y f] at J;refine ⟨C,mr ?_ J⟩;rcases P with rfl|rfl|rfl
  . exact J6 hL _ nE fun S w K => ((d9 (k3.mp w) K).trans (hL y f)).trans (Nat.le_succ b)
  . exact J6 hL _ nE fun S w _=>absurd w (D9 f)
  . exact J6 hL _ nE fun S w _=>absurd w (b7 L S)
 have n:∀ y,d7 (X h) y->y∉L ->d7 (X (ap L h)) (inl y) /\a1 (X (ap L h)) (inl y)=a1 (X h) y /\b+1<=a1 (X h) y:=by
  intro y f a;have B:b+1<=a1 (X h) y:=by
   by_contra hc;exact a ((c y).mpr ⟨f,by omega⟩)
  obtain ⟨q,l⟩:=cX hL f B;exact ⟨q,l,B⟩
 have hdeg:G (X (ap L h)) d:=aC hh hL V;have t:∀ v∈M (ap L h),b+1<=a1 (X (ap L h)) v:=by
  intro v P;have T:=(b0 _ v).mpr P;rcases v with y | ⟨y,f⟩ | ⟨⟩
  . by_cases a:y∈L
    . exact (e y a _ (Or.inl rfl)).2.ge
    . obtain ⟨-,l,h3⟩:=n y (I7 T) a
      omega
  . exact (e y f _ (Or.inr (Or.inl rfl))).2.ge
  . exact (e i g _ (Or.inr (Or.inr rfl))).2.ge
 have s:t0 d (X (ap L h))=t0 d (X h)+2^(d-(b+1)):=by
  set A:=2^(d-(b+1)) with Q;have W:2^(d-b)=A+A:=by
   rw[Q,<- two_mul,<- pow_succ'];congr 1;omega
  let x:ι->ℕ:=fun y =>
   if d7 (X h) y then 2^(d-a1 (X h) y) else 0
  let m:o5 L->ℕ:=fun v =>
   if d7 (X (ap L h)) v then 2^(d-a1 (X (ap L h)) v) else 0
  have e1:t0 d (X (ap L h))=∑ y,m (inl y) + (∑ y:{y // y∈L},m (inr (inl y))+m (o1 L)):=by
   unfold t0;rw[oV,oV];simp[m,o1]
  have e2:t0 d (X h)=∑ y,x y:=rfl;have hz:m (o1 L)=A:=by
   obtain ⟨q,l⟩:=e i g (o1 L) (Or.inr (Or.inr rfl));simp only[m,lR q,l,Q]
  have hc:∀ y:{y // y∈L},m (inr (inl y))=A:=by
   rintro ⟨y,f⟩;obtain ⟨q,l⟩:=e y f _ (Or.inr (Or.inl rfl));simp only[m,lR q,l,Q]
  have hl:∀ y,m (inl y)=if y∈L then A else x y:=by
   intro y;by_cases a:y∈L
   . obtain ⟨q,l⟩:=e y a _ (Or.inl rfl)
     simp only[m,lR q,l,lR a,Q]
   . rw[lS a]
     by_cases f:d7 (X h) y
     . obtain ⟨q,l,-⟩:=n y f a
       simp only[m,x,lR q,lR f,l]
     . have:¬ d7 (X (ap L h)) (inl y):=fun p =>
        f (I7 p)
       simp only[m,x,lS this,lS f]
  have ho:∀ y,x y=(if y∈L then A else x y)+(if y∈L then A else 0):=by
   intro y;by_cases a:y∈L
   . simp only[x,lR a,lR ((c y).mp a).1,r y a,W]
   . simp only[lS a,nj]
  rw[e1,e2]
  simp_rw [hl,hc,hz]
  conv_rhs=>rw[lH rfl fun y _=>ho y]
  rw[lO];simp[ow];ring
 obtain ⟨S,H,w,hcard⟩:=o4 k;have u:N (X (ap L h)) (S.map (m4 L))≠0:=by
  rw[z0 L h (mN.mpr ⟨i,H,g⟩)];exact oj w mB
 have hrel:(c3 (E (inl i) (X (ap L h)))).card <=(c3 (E i (X h))).card+1:=by
  have q:=lM (cY L h g);have l:=op (o1 L) ((c3 (E i (X h))).map (m4 L));rw[mu] at l;omega
 exact ⟨o5 L,WY,WY,ap L h,inl i,hdeg,t, (b0 _ _).mp (e i g _ (Or.inl rfl)).1,(e i g _ (Or.inl rfl)).2,s,jk L h g,hrel,S.map (m4 L),k3.mpr H,u,by rw[mu,hcard,F]⟩
lemma jN (m:ℕ) {ι:Type} [fT ι] [dE ι] (h:(ι->Z)->Z) {d b:ℕ} (t:d=b+m+1) (p:G (X h) d) (c:∀ j∈M h,b<=a1 (X h) j) {i:ι} (n:i∈M h) (f:a1 (X h) i=b):∃ (κ:Type) (_:fT κ) (_:dE κ) (a:(κ->Z)->Z) (e:κ),G (X a) d/\(∀ j∈M a,a1 (X a) j=d) /\t0 d (X a)+1=t0 d (X h)+2^(m+1) /\e8 a e*2^(m+1)=e8 h i /\(c3 (E e (X a))).card<=(c3 (E i (X h))).card+(m+1) /\∃ S,e∈S/\N (X a) S≠0/\S.card+1=d:=by
 induction m generalizing ι b with
 | zero =>
  obtain ⟨κ,hκ,hκ',h₁,i₁,hdeg₁,hmin₁,-,-,hspot₁,hinfl₁,hrel₁,S,g,s,r⟩:=fM h (by omega) p c n f
  have l:d-(b+1)=0:=by omega
  refine ⟨κ,hκ,hκ',h₁,i₁,hdeg₁,fun j q=>mr (d8 hdeg₁ j) (by have:=hmin₁ j q;omega),?_,by simpa using hinfl₁,by simpa using hrel₁,S,g,s,by omega⟩
  rw[hspot₁,l];simp
 | succ m ih =>
  obtain ⟨κ,hκ,hκ',h₁,i₁,hdeg₁,hmin₁,hi₁,hib₁,hspot₁,hinfl₁,hrel₁,-⟩:=fM h (by omega) p c n f
  obtain ⟨κ',hκ₂,hκ₂',a,e,hdeg',hall',hspot',hinfl',hrel',hmask'⟩:=ih h₁ (b:=b+1) (by omega) hdeg₁ hmin₁ hi₁ hib₁
  have k:d-(b+1)=m+1:=by omega
  rw[k] at hspot₁;refine ⟨κ',hκ₂,hκ₂',a,e,hdeg',hall',?_,?_,by omega,hmask'⟩
  . rw[hspot',hspot₁,mx 2 (m+1)]
    ring
  . rw[mx,<- mg,hinfl',hinfl₁]
lemma H8 {ι:Type} [fT ι] [dE ι] (u:(ι->Z)->Z) {d:ℕ} (p:G (X u) d) {i:ι} (q:i∈M u) (b:∀ j∈M u,a1 (X u) i<=a1 (X u) j) (v:a1 (X u) i<d):∃ (κ:Type) (_:fT κ) (_:dE κ) (F:(κ->Z)->Z) (k:κ),G (X F) d /\t0 d (X u)+2^(d-a1 (X u) i)<=(M F).card /\e8 F k*2^d=e8 u i*2^a1 (X u) i /\(c3 (E k (X F))).card <=(c3 (E i (X u))).card+(d-a1 (X u) i)+1:=by
 obtain ⟨m,l⟩:∃ m,d=a1 (X u) i+m+1:=⟨d-a1 (X u) i-1,by omega⟩
 obtain ⟨κ,hκ,hκ',h,i₁,hdeg,f,g,hinfl,hrel,S,-,s,r⟩:=jN m u l p b q rfl
 have e:d-a1 (X u) i=m+1:=by omega
 have hcard:t0 d (X u)+2^(d-a1 (X u) i) <=(M (r5 d h)).card:=by
  have t:=aD (d:=d) s (by omega);have n:=H3 h f;rw[e];omega
 have c:e8 (r5 d h) (inl i₁)*2^d =e8 u i*2^a1 (X u) i:=by
  rw[eu,<- hinfl,l];ring
 have a:(c3 (E (inl i₁) (X (r5 d h)))).card <=(c3 (E i (X u))).card+(d-a1 (X u) i)+1:=by
  have t:=lM (X7 d h i₁);have n:=op (inr ():κ ⊕ Unit) ((c3 (E i₁ (X h))).map QX)
  rw[mu] at n;rw[e];omega
 exact ⟨κ ⊕ Unit,WY,WY,r5 d h,inl i₁,bG hdeg,hcard,c,a⟩
lemma jl {ι:Type} [fT ι] [dE ι] (u:(ι->Z)->Z) {d:ℕ} (c:G (X u) d) {i:ι} (b:i∈M u) {t:ℕ} (k:1<=t) (hdeg:a1 (X u) i+t<=d):t0 d (X u)+2^t<=R d:=by
 obtain ⟨j,f,a⟩:=exists_min_image (M u) (fun j=>a1 (X u) j) ⟨i,b⟩;have e:=a i b;obtain ⟨κ,hκ,hκ',F,-,g,hcard,-,-⟩:=H8 u c f a (by omega);have m:=cR F g;have l:2^t<=2^(d-a1 (X u) j):=vb (by norm_num) (by omega)
 omega
lemma ky {ι:Type} [fT ι] [dE ι] (u:(ι->Z)->Z) {d:ℕ} (q:G (X u) d) {i:ι} (m:i∈M u) {t:ℕ} (z:1<=t) (hdeg:a1 (X u) i+t<=d) (x:t0 d (X u)+2^t=R d):a1 (X u) i+t=d /\∃ (κ:Type) (_:fT κ) (_:dE κ) (F:(κ->Z)->Z) (b:κ),B4 d F/\b∈M F/\e8 F b*2^t=e8 u i /\(c3 (E b (X F))).card<=(c3 (E i (X u))).card+t+1:=by
 obtain ⟨j,w,a⟩:=exists_min_image (M u) (fun j=>a1 (X u) j) ⟨i,m⟩;have v:=a i m;have s:d-a1 (X u) j<=t:=by
  obtain ⟨κ,hκ,hκ',F,-,n,hcard,-,-⟩:=H8 u q w a (by omega);have B:=cR F n;have y:2^(d-a1 (X u) j)<=2^t:=by omega
  exact (vn (by norm_num)).mp y
 have l:a1 (X u) i+t=d:=by omega
 have e:∀ k∈M u,a1 (X u) i<=a1 (X u) k:=fun k r=>by
  have:=a k r;omega
 obtain ⟨κ,hκ,hκ',F,b,n,hcard,hinfl,hrel⟩:=H8 u q m e (by omega)
 have p:d-a1 (X u) i=t:=by omega
 rw[p] at hcard hrel;have A:=cR F n;have c:e8 F b*2^t=e8 u i:=by
  have f:(2:O)^d=2^t*2^a1 (X u) i:=by
   rw[<- mE];congr 1;omega
  rw[f,<- mg] at hinfl;exact mul_right_cancel₀ (by positivity) hinfl
 have g:0<e8 F b*2^t:=by
  rw[c];exact (C3 u i).mpr m
 refine ⟨l,κ,hκ,hκ',F,b,⟨n,by omega⟩,?_,c,hrel⟩;exact (C3 F b).mp (pos_of_mul_pos_left g (by positivity))
end
section
namespace b9
variable {κ:Type*} [fT κ] [dE κ] {f:(κ->Z)->Z} {c m:ℕ}
def par (P:b9 f c m) (j:Fin m):(κ->Z)->O:=f8 (P.A j) (E (P.idx j) (X f))
def U (P:b9 f c m):Y κ:=univ.filter fun y=>∀ j,y∈c3 (E (P.idx j) (X f))
def G (P:b9 f c m) (j:Fin m):ℕ:=(c3 (P.par j) \ ((c3 (E (P.idx j) (X f)) \ P.zS) \ P.U)).card
def v6 (P:b9 f c m):Y κ:=univ.filter fun y=>∀ j,y∈c3 (E (P.idx j) (X f))
def v7 (P:b9 f c m) (j:Fin m):ℕ:=(c3 (P.par j) \ ((c3 (E (P.idx j) (X f)) \ P.zS) \ P.U)).card
end b9
lemma b9.exists_of_deriv_ne_zero {κ:Type*} [fT κ] [dE κ] {f:(κ->Z)->Z} {c m:ℕ} (P:b9 f c m) (hconst:∀ y S,N (P.bind y) S≠0->∃ d:O,(∀ x,P.bind y x≠0->_root_.U S x=d) /\(∀ x,E y (X f) x≠0->_root_.U S x=d)) {y:κ} {x:κ->Z} (h:E y (X f) x≠0) (g:∃ j,y∈c3 (E (P.idx j) (X f))):∃ j,y∈c3 (E (P.idx j) (X f))/\x∈P.A j:=by
 classical
 obtain ⟨j₀,hj₀⟩:=g;obtain ⟨x₀,hx₀⟩:=(a5 f (P.idx j₀)).mp (mR.mp (P.idx_rel j₀));have hx₀A:x₀∈P.A j₀:=by
  rw[P.eq_hull j₀];exact d0 _ (b4.mpr hx₀)
 have hb₀:P.bind y x₀=1:=by
  unfold b9.bind;rw[lR ⟨j₀,hj₀,hx₀A⟩]
 have a:P.bind y x=P.bind y x₀:=by
  rw[fE (P.bind y) x,fE (P.bind y) x₀];refine lH rfl fun S _=>?_;by_cases e:N (P.bind y) S=0
  . simp[e]
  . obtain ⟨d,k,i⟩:=hconst y S e
    rw[i x h,k x₀ (by rw[hb₀];exact oJ)]
 rw[hb₀] at a;unfold b9.bind at a;by_contra b;rw[lS b] at a;exact zero_ne_one a
namespace L8
section Generic
lemma bS (B:Y ι) (x:ι->Z):f0 B (f0 B x)=x:=by
 funext j;unfold f0;split_ifs <;> simp
lemma fN (W B:Y ι) (x:ι->Z):U W (f0 B x)=(-1)^(W∩B).card*U W x:=by
 have h:∀ i∈W,sG (f0 B x i)=(if i∈B then -1 else 1)*sG (x i):=by
  intro i _;unfold f0;split_ifs <;> simp[m5]
 rw[U,mq rfl h,mJ,prod_ite,nT,prod_const_one,mm,nD,U]
lemma N1 {c:Y (ι->Z)} {B W:Y ι} (b:∀ x∈c,f0 B x∈c) (a:Odd (W∩B).card):∑ x∈c,U W x=0:=by
 have h:∑ x∈c,U W x=∑ x∈c,-U W x:=by
  refine sum_nbij' (f0 B) (f0 B) b b (fun x _=>bS B x) (fun x _=>bS B x) fun x _=>?_
  rw[fN,a.neg_one_pow];ring
 rw[nM] at h;linarith
lemma lw (S:Y ι) (x:ι->Z):U S (fun j=>-x j)=(-1)^S.card*U S x:=by
 simp only[U,m5];exact prod_neg _
lemma lx {φ:(ι->Z)->O} {m:ℕ} (h:∀ S,N φ S≠0->S.card % 2=m % 2) (x:ι->Z):φ (fun j=>-x j)=(-1)^m*φ x:=by
 rw[fE φ (fun j=>-x j),fE φ x,lV];refine lH rfl fun S _=>?_;by_cases a:N φ S=0
 . simp[a]
 . rw[lw,mK (R:=O) S.card,h S a,<-mK]
   ring
lemma ft {f:(ι->Z)->Z} {d:ℕ} (hf:G (X f) d) (c:(M f).card=R d) (i:ι) (x:ι->Z):E i (X f) (fun j=>-x j)=(-1)^(d+1)*E i (X f) x:=by
 refine lx (fun S a=>?_) x;rw[q1] at a;split_ifs at a with b
 . exact absurd rfl a
 . have:=r6 hf c a
   rw[lP b] at this;omega
lemma X8 {f:(ι->Z)->Z} {d:ℕ} (hf:G (X f) d) (b:(M f).card=R d) (i:ι) {x:ι->Z} (a:x∈a3 (E i (X f))):(fun j=>-x j)∈a3 (E i (X f)):=by
 rw[b4] at a ⊢;rw[ft hf b];exact mC (mT _ (by norm_num)) a
lemma ly {H:Y ι} {y:ι} (c:y∉H) (a x:ι->Z) (v:Z):a8 H a (lI x y v)=lI (a8 H a x) y v:=by
 funext l;by_cases b:l=y
 . subst b
   simp[a8,c]
 . simp[a8,lF b]
lemma bT {H:Y ι} {y:ι} (b:y∉H) (φ:(ι->Z)->O) (a:ι->Z):E y (fun x=>φ (a8 H a x))=fun x=>E y φ (a8 H a x):=by
 funext x;simp only[E,ly b]
lemma cd {H:Y ι} {a x:ι->Z} (h:∀ i∈H,x i=a i):a8 H a x=x:=by
 funext i;unfold a8;split_ifs with b
 . exact (h i b).symm
 . rfl
lemma fu {H:Y ι} {y:ι} (b:y∈H) (a x:ι->Z):a8 H a (a4 y x)=a8 H a x:=by
 funext l;unfold a8;split_ifs with c
 . rfl
 . rw[a4,lF (fun h=>c (by rw[h];exact b))]
lemma lz {H:Y ι} {y:ι} (b:y∉H) (a x:ι->Z):a8 H a (a4 y x)=a4 y (a8 H a x):=by
 rw[a4,ly b,a4];congr 1;simp[a8,b]
lemma ir (φ:(ι->Z)->O) (H:Y ι) (a:ι->Z):c3 (fun x=>φ (a8 H a x))⊆c3 φ \ H:=by
 intro y d;obtain ⟨x,c⟩:=k1.mp d;by_cases b:y∈H
 . exact absurd (by simp only[fu b]) c
 . refine lJ.mpr ⟨k1.mpr ⟨a8 H a x,?_⟩,b⟩
   simpa only [lz b] using c
lemma T6 {φ:(ι->Z)->O} {k:ℕ} (hφ:G φ k) (H:Y ι) (a:ι->Z):G (fun x=>φ (a8 H a x)) k:=by
 intro v6 c;rw[d6];refine mw fun S d=>?_;have b:=(lE.mp d).2;have hcard:v6.card<=S.card:=by
  rw[<- b];exact lM mG
 rw[hφ S (nu c hcard),mn]
lemma N2 (H:Y ι) (a x:ι->Z):a8 H (a8 H a x) (a8 H x a)=a:=by
 funext t;unfold a8;split_ifs <;> rfl
lemma sum_sum_glue (g:(ι->Z)->O) (H:Y ι):∑ a,∑ x,g (a8 H a x)=2^fc ι*∑ z,g z:=by
 rw[<- sum_product' (f:=fun a x=>g (a8 H a x))];have h:∑ p∈(univ:Y (ι->Z)) ×ˢ (univ:Y (ι->Z)),g (a8 H p.1 p.2) =∑ p∈(univ:Y (ι->Z)) ×ˢ (univ:Y (ι->Z)),g p.1:=by
  refine sum_nbij' (fun p=>(a8 H p.1 p.2,a8 H p.2 p.1)) (fun p=>(a8 H p.1 p.2,a8 H p.2 p.1)) (fun _ _=>by simp) (fun _ _=>by simp) (fun p _=>?_) (fun p _=>?_) fun p _=>rfl
  . ext1
    . exact N2 H p.1 p.2
    . exact N2 H p.2 p.1
  . ext1
    . exact N2 H p.1 p.2
    . exact N2 H p.2 p.1
 rw[h,sum_product];simp only[mb,mv,m8,lX];rw[<- lV];push_cast;ring
lemma symmDiff_singleton_of_notMem {v:ι} {v2:Y ι} (a:v∉v2):symmDiff {v} v2=insert v v2:=by
 ext t;simp only[mI,lN,mc];constructor
 . rintro (⟨rfl,-⟩ | ⟨c,-⟩)
   . exact Or.inl rfl
   . exact Or.inr c
 . rintro (rfl | h)
   . exact Or.inl ⟨rfl,a⟩
   . by_cases b:t=v
     . subst b
       exact absurd h a
     . exact Or.inr ⟨h,b⟩
lemma kz {e₁ e₂ V:Y ι} (n:e₁.card=2) (m:e₂.card=2) (hne:e₁≠e₂):2<=V.card\/2<=(symmDiff V e₁).card\/2<=(symmDiff V e₂).card \/
   2<=(symmDiff (symmDiff V e₁) e₂).card:=by
 by_contra b;push Not at b;obtain ⟨l,d,f,c⟩:=b;rcases Nat.lt_succ_iff.mp l |>.lt_or_eq with k|hV1'
 . have:V=∅:=oY.mp (by omega)
   subst this;have j:symmDiff (∅:Y ι) e₁=e₁:=by
    ext t;simp[mI]
   rw[j] at d;omega
 . obtain ⟨v,rfl⟩:=card_eq_one.mp hV1'
   have i:v∈e₁:=by
    by_contra h;rw[symmDiff_singleton_of_notMem h,lP h] at d;omega
   have g:v∈e₂:=by
    by_contra h;rw[symmDiff_singleton_of_notMem h,lP h] at f;omega
   have a:v∉symmDiff e₁ e₂:=by
    rw[mI];tauto
   rw[symmDiff_assoc,symmDiff_singleton_of_notMem a,lP a]
    at c
   have:symmDiff e₁ e₂=∅:=oY.mp (by omega);exact hne (symmDiff_eq_bot.mp this)
lemma dA {φ:(ι->Z)->O} {k:ℕ} (hφ:G φ k) {e₁ e₂:Y ι} (n:e₁.card=2) (r:e₂.card=2) (hne:e₁≠e₂) {σ₁ f₂:O} (hσ₁:∀ x,φ x*U e₁ x=σ₁*φ x) (hσ₂:∀ x,φ x*U e₂ x=f₂*φ x) (hs₁:σ₁^2=1) (m₂:f₂^2=1) (a:ι->Z):G (fun x=>φ (a8 (e₁∪e₂) a x)) (k-2):=by
 have hrel:∀ (e:Y ι) (f:O),(∀ x,φ x*U e x=f*φ x)->f^2=1 ->∀ S,N φ S=f*N φ (symmDiff S e):=by
  intro e f d m S;have h:N φ (symmDiff S e)=f*N φ S:=by
   have n:∑ x,φ x*U (symmDiff S e) x=f*∑ x,φ x*U S x:=by
    rw[lV];refine lH rfl fun x _=>?_;rw[<- z9,<- mg,mul_right_comm,d x];ring
   rw[j7,j7] at n;exact mul_left_cancel₀ e6 (by rw[n];ring)
  rw[h,<- mg,<- sq,m,ml]
 intro v6 s;rw[d6];refine mw fun S q=>?_;have j:S \ (e₁∪e₂)=v6:=(lE.mp q).2;suffices p:N φ S=0 by rw[p,mn]
 have g:∀ S':Y ι,S' \ (e₁∪e₂)=v6 ->S'.card=v6.card+(S'∩(e₁∪e₂)).card:=by
  intro S' hS';rw[<- hS',<- mA (disjoint_sdiff_inter _ _),nQ]
 have i:∀ (S' e:Y ι),e⊆e₁∪e₂->symmDiff S' e \ (e₁∪e₂)=S' \ (e₁∪e₂):=by
  intro S' e d;ext t;simp only[lJ,mI];constructor
  . rintro ⟨h | ⟨h,-⟩,l⟩
    . exact ⟨h.1,l⟩
    . exact absurd (d h) l
  . rintro ⟨h,l⟩
    exact ⟨Or.inl ⟨h,fun h'=>l (d h')⟩,l⟩
 have he₁:e₁⊆e₁∪e₂:=subset_union_left;have d₂:e₂⊆e₁∪e₂:=subset_union_right;have b:∀ (S' e:Y ι),e⊆e₁∪e₂ ->symmDiff S' e∩(e₁∪e₂)=symmDiff (S'∩(e₁∪e₂)) e:=by
  intro S' e d;ext t;simp only[ms,mI];constructor
  . rintro ⟨h | h,l⟩
    . exact Or.inl ⟨⟨h.1,l⟩,h.2⟩
    . exact Or.inr ⟨h.1,fun h'=>h.2 h'.1⟩
  . rintro (h | h)
    . exact ⟨Or.inl ⟨h.1.1,h.2⟩,h.1.2⟩
    . exact ⟨Or.inr ⟨h.1,fun h'=>h.2 ⟨h',d h.1⟩⟩,d h.1⟩
 have c:∀ S':Y ι,S' \ (e₁∪e₂)=v6->2<=(S'∩(e₁∪e₂)).card ->N φ S'=0:=by
  intro S' hS' h2';exact hφ S' (by rw[g S' hS'];omega)
 rcases kz (V:=S∩(e₁∪e₂)) n r hne with h|h | h|h
 . exact c S j h
 . rw[hrel e₁ σ₁ hσ₁ hs₁ S,c _ (by rw[i S e₁ he₁,j]) (by rw[b S e₁ he₁];exact h),me]
 . rw[hrel e₂ f₂ hσ₂ m₂ S,c _ (by rw[i S e₂ d₂,j]) (by rw[b S e₂ d₂];exact h),me]
 . rw[hrel e₁ σ₁ hσ₁ hs₁ S,hrel e₂ f₂ hσ₂ m₂ (symmDiff S e₁),c _ (by rw[i _ e₂ d₂,i S e₁ he₁,j]) (by rw[b _ e₂ d₂,b S e₁ he₁];exact h),me,me]
end Generic
section Generic2
lemma bc {φ:(ι->Z)->O} {e:Y ι} {a:O} (d:∀ x,φ x*U e x=a*φ x) (c:a^2=1) (S:Y ι):N φ S=a*N φ (symmDiff S e):=by
 have h:N φ (symmDiff S e)=a*N φ S:=by
  have b:∑ x,φ x*U (symmDiff S e) x=a*∑ x,φ x*U S x:=by
   rw[lV];refine lH rfl fun x _=>?_;rw[<- z9,<- mg,mul_right_comm,d x];ring
  rw[j7,j7] at b;exact mul_left_cancel₀ e6 (by rw[b];ring)
 rw[h,<- mg,<- sq,c,ml]
lemma V2 {g:(ι->Z)->O} {u:ι} (b:∀ x,g (a4 u x)=g x) {S:Y ι} (a:u∈S):N g S=0:=by
 have h:∑ x,g x*U S x=0:=i9 u _ fun x=>by
  rw[b,m0 a];ring
 rw[j7] at h;exact (WK.mp h).resolve_left e6
lemma bd {b:Y (ι->Z)} {B S:Y ι} {a:O} {x:ι->Z} (f:x∈b) (j:f0 B x∈b) (hσ:∀ y∈b,U S y=a):Even (S∩B).card:=by
 have e:=hσ x f;have d:=hσ _ j;rw[fN,e] at d;have hσ0:a≠0:=by
  rw[<- e];exact Z6 S x
 have c:((-1:O))^(S∩B).card=1:=mul_right_cancel₀ hσ0 (d.trans (ml a).symm)
 rcases vG (S∩B).card with i|g
 . exact i
 . rw[g.neg_one_pow] at c
   norm_num at c
lemma E7 {V T B:Y ι} {t:ι} (c:T∩B={t}) (b:Disjoint V B):symmDiff V T∩B={t}:=by
 ext q;simp only[ms,mI];constructor
 . rintro ⟨h | h,d⟩
   . exact absurd d (lL.mp b h.1)
   . rw[<- c]
     exact ms.mpr ⟨h.1,d⟩
 . intro d
   have g:q∈T∩B:=by
    rw[c];exact d
   obtain ⟨f,a⟩:=ms.mp g;exact ⟨Or.inr ⟨f,fun e=>lL.mp b e a⟩,a⟩
lemma N3 {d:Y (ι->Z)} {V T B:Y ι} {t:ι} (c:∀ x∈d,f0 B x∈d) (b:T∩B={t}) (a:Disjoint V B):∑ x∈d,U V x*U T x=0:=by
 simp_rw [z9];refine N1 c ?_;rw[E7 b a,mV];exact odd_one
lemma ce {F:(ι->Z)->O} {b:Y (ι->Z)} {T:Y ι} (a:∀ S,S≠T->N F S≠0 ->∃ B:Y ι,(∀ x∈b,f0 B x∈b)/\Odd (symmDiff S T∩B).card):∑ x∈b,F x*U T x=N F T*b.card:=by
 have f:∀ x,F x*U T x=∑ S,N F S*U (symmDiff S T) x:=by
  intro x;rw[fE F x,nx];refine lH rfl fun S _=>?_;rw[mg,z9]
 rw[lH rfl fun x _=>f x,mO,mo T]
 . rw[<- lV,symmDiff_self,bot_eq_empty]
   simp
 . intro S _ c
   by_cases d:N F S=0
   . simp[d]
   . obtain ⟨B,e,hodd'⟩:=a S c d
     rw[<- lV,N1 e hodd',me]
 . intro h
   exact absurd (lK T) h
lemma gc (i:ι) (φ:(ι->Z)->O) (x:ι->Z):E i φ (a4 i x)=E i φ x:=by
 simp only[E,a4,pg]
lemma notMem_rel_deriv (i:ι) (φ:(ι->Z)->O):i∉c3 (E i φ):=by
 intro h;obtain ⟨x,a⟩:=k1.mp h;exact a (gc i φ x)
lemma I8 {A:Y (ι->Z)} {φ:(ι->Z)->O} {r:ι} (e:r∉d2 A) (h:r∈c3 (f8 A φ)):r∈c3 φ:=by
 obtain ⟨x,i⟩:=k1.mp h;have c:n5 A r=r:=i6 e;have b:t9 A (a4 r x)=a4 r (t9 A x):=by
  funext a;by_cases g:a=r
  . subst g
    simp only[t9,c,a4,mi];rw[pk]
  . have d:n5 A a≠r:=by
     intro h;apply e;have l:b3 A a r:=h ▸ u4 A a;exact c7.mpr ⟨a,g,l.symm⟩
    simp only[t9,a4,lF d,lF g]
 have j:j9 A (a4 r (t9 A x))=j9 A (t9 A x):=y4 A _ _ fun q k=>by
   have f:q≠r:=fun h=>e (h ▸ k);simp[a4,lF f]
 refine k1.mpr ⟨t9 A x,fun hφ=>i ?_⟩;simp only[f8,b,j,hφ]
lemma G2 {S:Y (ι->Z)} (d:∀ x∈S,(fun j=>-x j)∈S) {a a':ι} (l:¬ b3 S a a') (s s':Z):∃ x∈S,x a=s/\x a'=s':=by
 have c:∀ x∈S,x a*x a'=s*s'->∃ x∈S,x a=s/\x a'=s':=by
  intro x e b;by_cases i:x a=s
  . refine ⟨x,e,i,?_⟩
    rw[i] at b;exact nq b
  . have f:x a=-s:=lW.mp i
    have k:x a'=-s':=by
     rw[f] at b;have n:s*x a'=s*-s':=by rw[pk,<- b,nc,mH]
     exact nq n
    exact ⟨fun j=>-x j,d x e,by simp[f],by simp[k]⟩
 simp only[b3,not_forall] at l;obtain ⟨x,e,y,m,g⟩:=l;by_cases h:x a*x a'=s*s'
 . exact c x e h
 . refine c y m ?_
   have f:=lW.mp h;have k:=lW.mp g;exact (neg_inj.mp (f.symm.trans k)).symm
lemma fv {S:Y (ι->Z)} (hne:S.Nonempty) (b:∀ x∈S,(fun j=>-x j)∈S) (a:ι) (s:Z):∃ x∈S,x a=s:=by
 obtain ⟨x,c⟩:=hne;by_cases d:x a=s
 . exact ⟨x,c,d⟩
 . exact ⟨fun j=>-x j,b x c,by simp[lW.mp d]⟩
lemma gP {a b:ι} (hab:a≠b) {S:Y (ι->Z)} (e:b3 S a b) {x y:ι->Z} (d:x∈S) (c:y∈S):U {a,b} x=U {a,b} y:=by
 rw[U,U,pl hab,pl hab,<- n3,<- n3,e x d y c]
lemma lA (A:Y (ι->Z)) (x:ι->Z):j9 A x^2=∏ b∈univ.filter (fun b=>n5 A b≠b),(1+sG (x b)*sG (g1 A b*x (n5 A b)))/2:=by
 rw[j9,<- prod_pow];refine mq rfl fun b _=>?_
 linear_combination (1/4:O)*ck (x b) + (1/4:O)*ck (g1 A b*x (n5 A b))
lemma lB {A:Y (ι->Z)} (i:k5 A) {φ:(ι->Z)->O} (hφ:∀ x,x∉A->φ x=0):∑ x,φ x^2=(1/2)^a2 A*∑ x,f8 A φ x^2:=by
 have c:=F4 A (v5:=univ.filter fun b=>n5 A b≠b) (fun b e=>(lE.mp e).2) (g:=fun x=>f8 A φ x^2) fun b e x=>by
   have d:b∉ds A:=fun h=>(lE.mp e).2 (z3.mp h);have h:f8 A φ (a4 b x)=f8 A φ x:=r9 A φ _ _ fun j f=>by
    have a:j≠b:=fun a=>d (a ▸ f);simp[a4,lF a]
   show f8 A φ (a4 b x)^2=f8 A φ x^2;rw[h]
 rw[<- j1] at c;rw[<- c];refine lH rfl fun x _=>?_;show φ x^2=_*f8 A φ x^2;rw[<- lA A x,<- oh,<- g2 i hφ x]
lemma N4 {φ:(ι->Z)->O} {p:ι} (h:∀ x,φ x*φ (a4 p x)=0):∑ x,E p φ x^2=(∑ x,φ x^2)/2:=by
 have c:∀ x,E p φ x^2=(φ x^2+φ (a4 p x)^2)/4:=by
  intro x;have e:E p φ x=(φ (lI x p 1) - φ (lI x p (-1)))/2:=rfl;have g:=h x;rcases lQ (x p) with a|a
  . have f:lI x p 1=x:=by
     rw[<- a];exact mz p x
    have d:lI x p (-1)=a4 p x:=by rw[a4,a]
    rw[e,f,d]
    linear_combination (-1/2:O)*g
  . have f:lI x p (-1)=x:=by
     rw[<- a];exact mz p x
    have d:lI x p 1=a4 p x:=by rw[a4,a,mH]
    rw[e,f,d]
    linear_combination (-1/2:O)*g
 rw[lH rfl fun x _=>c x,<- oH,lO];have b:∑ x,φ (a4 p x)^2=∑ x,φ x^2:= (V3 p).sum_comp (fun x=>φ x^2)
 rw[b];ring
lemma jm {φ:(ι->Z)->O} {k:ℕ} (hφ:x1 φ) (t:G φ k) {J J₀:Y ι} (hJ₀:J₀⊆J) (hJ:∀ j∈J,∃ T,j∈T/\N φ T≠0) (y:∀ p∈J₀,∀ x,φ x*φ (a4 p x)=0):((J.card:O)-J₀.card)*2^fc ι+J₀.card*2^k*∑ x,φ x^2 <=2^(k+1)*k*∑ x,φ x^2:=by
 have g:=a9 (ι:=ι);have i:∀ j∈J,(2:O)^fc ι<=2^(k+1)*∑ x,E j φ x^2:=by
  intro j u;obtain ⟨T,l,m⟩:=hJ j u;obtain ⟨x₀,hx₀⟩:=(s9 j φ).mpr ⟨T,l,m⟩;have d:=j8 (t.deriv j) hx₀;have n:((2:O)^fc ι) <=2^(k-1)*((univ.filter fun x=>E j φ x≠0).card:O):=by
   exact_mod_cast d
  have w:((univ.filter fun x=>E j φ x≠0).card:O)/4<=∑ x,E j φ x^2:=by
   rw[nV];push_cast;rw[oH];refine lY fun x _=>?_;split_ifs with v
   . linarith [Q2 hφ j x v]
   . rw[zero_div]
     exact mZ _
  have a:(2:O)^(k+1)=4*2^(k-1)\/k=0:=by
   rcases vl k with h|h
   . right
     exact h
   . left
     rw[show k+1=(k-1)+2 by omega,mE];ring
  rcases a with a|s
  . rw[a]
    nlinarith [pow_pos (ol:(0:O)<2) (k-1)]
  . subst s
    exfalso;exact m (t T (mj.mpr ⟨j,l⟩))
 have e:∑ j∈J,∑ x,E j φ x^2<=k*∑ x,φ x^2:=by
  calc ∑ j∈J,∑ x,E j φ x^2 <= ∑ j,∑ x,E j φ x^2:=lU (nh _) (fun j _ _=>nA fun x _=>mZ _)
   _ = (2:O)^fc ι*∑ T:Y ι,(T.card:O)*N φ T^2:= by
        simp_rw [U8];rw[<- lV,bo]
   _ <= (2:O)^fc ι*∑ T:Y ι,(k:O)*N φ T^2:= by
        refine lG (lY fun T _=>?_) g.le;by_cases m:N φ T=0
        . simp[m]
        . have:T.card<=k:= by
           by_contra h;exact m (t T (nv.mp h))
          have:(T.card:O)<=k:=by exact_mod_cast this
          nlinarith [mZ (N φ T)]
   _ = k*∑ x,φ x^2:= by
        rw[<- lV,aG];ring
 have b:=sum_sdiff hJ₀ (f:=fun j=>∑ x,E j φ x^2);have c:∑ j∈J₀,∑ x,E j φ x^2=J₀.card*((∑ x,φ x^2)/2):=by
  rw[lH rfl fun p r=>N4 (y p r),mb,lX]
 have q:((J \ J₀).card:O)*2^fc ι <=2^(k+1)*∑ j∈J \ J₀,∑ x,E j φ x^2:=by
  rw[lV]
  calc ((J \ J₀).card:O)*2^fc ι=∑ j∈J \ J₀,(2:O)^fc ι:= by
        rw[mb,lX]
   _ <= _:=lY fun j u=>i j (mG u)
 have hcard:((J \ J₀).card:O)=J.card-J₀.card:=by
  have:=mP hJ₀;rw[<- this];push_cast;ring
 have a:(2:O)^(k+1)=2*2^k:=by ring
 have r:(0:O)<=2^(k+1):=by positivity
 rw[<- hcard]
 calc ((J \ J₀).card:O)*2^fc ι+J₀.card*2^k*∑ x,φ x^2 <= 2^(k+1)*∑ j∈J \ J₀,∑ x,E j φ x^2 + 2^(k+1)*∑ j∈J₀,∑ x,E j φ x^2:= by
       rw[c];have z:(2:O)^(k+1)*(J₀.card*((∑ x,φ x^2)/2)) =J₀.card*2^k*∑ x,φ x^2:= by
        rw[a];ring
       linarith
  _ = 2^(k+1)*∑ j∈J,∑ x,E j φ x^2:=by rw[<- mul_add,b]
  _ <= 2^(k+1)*(k*∑ x,φ x^2):=lG e r
  _ = 2^(k+1)*k*∑ x,φ x^2:=by ring
end Generic2
section PartitionBasics
variable {κ:Type*} [fT κ] [dE κ] {f:(κ->Z)->Z} {c m:ℕ} (P:b9 f c m)
def Iset (y:κ):Y (Fin m):=univ.filter fun j=>y∈c3 (E (P.idx j) (X f))
lemma mem_Iset {y:κ} {j:Fin m}:j∈Iset P y↔y∈c3 (E (P.idx j) (X f)):=by simp[Iset]
lemma km {y:κ}:y∈P.U↔∀ j,y∈c3 (E (P.idx j) (X f)):=by simp[b9.U]
lemma supp_nonempty (j:Fin m):(a3 (E (P.idx j) (X f))).Nonempty:=by
 obtain ⟨x,a⟩:=(a5 f (P.idx j)).mp (mR.mp (P.idx_rel j));exact ⟨x,b4.mpr a⟩
lemma am (j:Fin m) {x:κ->Z} (a:E (P.idx j) (X f) x≠0):x∈P.A j:=by
 rw[P.eq_hull j];exact d0 _ (b4.mpr a)
lemma ev (j:Fin m):(P.A j).Nonempty:=by
 obtain ⟨x,a⟩:=supp_nonempty P j;exact ⟨x,am P j (b4.mp a)⟩
lemma A9 (j:Fin m) {x:κ->Z} (a:x∉P.A j):E (P.idx j) (X f) x=0:=by
 by_contra h;exact a (am P j h)
lemma w2 (j:Fin m) {a b:κ}:b3 (P.A j) a b↔b3 (a3 (E (P.idx j) (X f))) a b:=by
 rw[P.eq_hull j];exact u3 (supp_nonempty P j)
lemma fO {j l:Fin m} {x:κ->Z} (b:x∈P.A j) (a:x∈P.A l):j=l:=by
 by_contra h;exact lL.mp (P.pD j l h) b a
lemma aE {φ:(κ->Z)->O} {a b:κ} (hab:a≠b) (hne:(a3 φ).Nonempty) (g:a∉c3 φ):¬ b3 (a3 φ) a b:=by
 intro f;obtain ⟨x,e⟩:=hne;have d:φ (a4 a x)=φ x:=by
  by_contra h;exact g (k1.mpr ⟨x,h⟩)
 have c:a4 a x∈a3 φ:=by
  rw[b4] at e ⊢;rwa[d]
 have h:=f x e (a4 a x) c;simp only[a4,mi,lF hab.symm] at h;rw[nc] at h;exact d5 _ h
lemma X9 (j:Fin m):d2 (P.A j)⊆c3 (E (P.idx j) (X f)):=by
 intro a e;obtain ⟨b,c,d⟩:=c7.mp e;by_contra h;exact aE (Ne.symm c) (supp_nonempty P j) h ((w2 P j).mp d)
lemma XA (j:Fin m) {a b:κ} (hab:a≠b) (c:b3 (P.A j) a b):a∈c3 (E (P.idx j) (X f)):=X9 P j (c7.mpr ⟨b,Ne.symm hab,c⟩)
lemma Y0 (j:Fin m):P.idx j∉c3 (E (P.idx j) (X f)):=notMem_rel_deriv _ _
lemma blockOf_mem_blocks (j:Fin m) (t:κ):b8 (P.A j) t∈n2 (a3 (E (P.idx j) (X f))):=by
 rw[<- fz (supp_nonempty P j),<- P.eq_hull j];refine q9.mpr ⟨t,?_⟩;ext b;simp[c8]
lemma U3 (j:Fin m) (t:κ) {x:κ->Z} (a:x∈P.A j):f0 (b8 (P.A j) t) x∈P.A j:=by
 have h:=blockOf_mem_blocks P j t;rw[P.eq_hull j] at h a ⊢;exact A8 h a
lemma cZ {y:κ} {x:κ->Z} {j:Fin m} (a:y∈c3 (E (P.idx j) (X f))) (b:x∈P.A j):P.bind y x=1:=by
 unfold b9.bind;rw[lR ⟨j,a,b⟩]
lemma jn {y:κ} {x:κ->Z} {l:Fin m} (d:x∈P.A l) (c:y∉c3 (E (P.idx l) (X f))):P.bind y x=0:=by
 unfold b9.bind;rw[lS]
 rintro ⟨j,b,a⟩;rw[fO P a d] at b;exact c b
lemma ew {y z:κ} (h:Iset P y=Iset P z):P.bind y=P.bind z:=by
 funext x;have a:∀ j,y∈c3 (E (P.idx j) (X f)) ↔
   z∈c3 (E (P.idx j) (X f)):=fun j=>by
  rw[<- mem_Iset P,<- mem_Iset P,h]
 unfold b9.bind;simp only[a]
lemma gQ (u:κ) (x:κ->Z):P.bind u (a4 u x)=P.bind u x:=by
 have b:∀ x:κ->Z,(∃ j,u∈c3 (E (P.idx j) (X f))/\x∈P.A j) ->∃ j,u∈c3 (E (P.idx j) (X f))/\a4 u x∈P.A j:=by
  rintro x ⟨j,g,i⟩;obtain ⟨l,e⟩:=P.cover (a4 u x);by_cases a:u∈c3 (E (P.idx l) (X f))
  . exact ⟨l,a,e⟩
  . exfalso
    have d:u∉d2 (a3 (E (P.idx l) (X f))):=by
     intro h;apply a;apply X9 P l;rw[P.eq_hull l,J9 (supp_nonempty P l)];exact h
    have c:x∈P.A l:=by
     rw[P.eq_hull l] at e ⊢;exact (u1 (supp_nonempty P l) d).mp e
    rw[fO P i c] at g;exact a g
 unfold b9.bind;by_cases h:∃ j,u∈c3 (E (P.idx j) (X f))/\x∈P.A j
 . rw[lR h,lR (b x h)]
 . rw[lS h,lS]
   intro h';apply h;have:=b (a4 u x) h';rwa[D4] at this
def Y1 (a b:κ):Prop:=a≠b/\∀ j,b3 (P.A j) a b
open Classical in
def CI:Y κ:=univ.filter fun a=>∃ b,Y1 P a b
lemma Y2 {a:κ}:a∈CI P↔∃ b,Y1 P a b:=by simp[CI]
lemma da:CI P⊆P.U:=by
 intro a d;obtain ⟨b,hab,c⟩:=(Y2 P).mp d;exact (km P).mpr fun j=>XA P j hab (c j)
end PartitionBasics
section l7
variable {κ:Type*} [fT κ] [dE κ] {f:(κ->Z)->Z} {c m:ℕ}
structure l7 (P:b9 f c m) {L:Type*} (lab:κ->L):Prop where
 hlab1:∀ j α β,α≠β->b3 (a3 (E (P.idx j) (X f))) α β->lab α=lab β
 hlab2:∀ j,∀ α∈c3 (E (P.idx j) (X f)),∀ β∈c3 (E (P.idx j) (X f)),lab α=lab β->b3 (a3 (E (P.idx j) (X f))) α β
 hconst:∀ y S,N (P.bind y) S≠0->∃ σ:O,(∀ x,P.bind y x≠0->U S x=σ) /\ (∀ x,E y (X f) x≠0->U S x=σ)
variable {P:b9 f c m} {L:Type*} {lab:κ->L}
lemma l7.common_of_U (c:l7 P lab) {u u':κ} (d:u∈P.U) (b:u'∈P.U) (hne:u≠u') {j:Fin m} (e:b3 (P.A j) u u'):Y1 P u u':=by
 refine ⟨hne,fun l=>?_⟩;have a:=c.hlab1 j u u' hne ((w2 P j).mp e);exact (w2 P l).mpr (c.hlab2 l u ((km P).mp d l) u' ((km P).mp b l) a)
lemma l7.mem_U_of_term (HL:l7 P lab) {d:ℕ} (hdeg:G (X f) d) {T:Y κ} (hT:T.card=d) (b2:N (X f) T≠0) (c0:Disjoint T (CI P)) {y:κ} (g:y∈T) {j₁:Fin m} (hy:y∈c3 (E (P.idx j₁) (X f))):y∈P.U:=by
 classical
 by_contra L;set Zs:=univ.filter fun z=>Iset P y⊆Iset P z/\z∉P.U;obtain ⟨z,v,n⟩:=Zs.exists_max_image (fun z=>(Iset P z).card) ⟨y,by simp[Zs,L]⟩;simp only[Zs,lE,lK,mf] at v;obtain ⟨p,K⟩:=v;have hj₁:=(mem_Iset P).mp (p ((mem_Iset P).mpr hy));obtain ⟨l,C⟩:∃ l,z∉c3 (E (P.idx l) (X f)):=by by_contra h;push Not at h;exact K ((km P).mpr h)
 obtain ⟨x₁,hx₁⟩:=ev P j₁;obtain ⟨x₂,q₂⟩:=ev P l;have hb₁:=cZ P hj₁ hx₁;have hb₂:=jn P q₂ C;obtain ⟨S,D,J⟩:∃ S:Y κ,S≠∅/\N (P.bind z) S≠0:=by
  by_contra h;push Not at h;have hc:∀ x,P.bind z x=N (P.bind z) ∅:=fun x=>by
   rw[fE (P.bind z) x,mo ∅]
   . rw[e5,mm]
   . exact fun S _ J=>by rw[h S (ma.mpr J),mn]
   . exact fun h'=>absurd (lK _) h'
  have:=(hc x₁).trans (hc x₂).symm;rw[hb₁,hb₂] at this;norm_num at this
 obtain ⟨H,hσB,-⟩:=HL.hconst z S J;have s:∀ j∈Iset P z,∀ t,Even (S∩b8 (P.A j) t).card:=fun j r t=>by
  obtain ⟨x,q⟩:=ev P j;exact bd (b:=P.A j) (a:=H) q (U3 P j t q)
   fun w hw=>hσB w (by rw[cZ P ((mem_Iset P).mp r) hw];exact oJ)
 have a:∀ u∈S,∀ j∈Iset P z,∃ k∈S,k≠u/\b3 (P.A j) u k:=fun u e j r=>by
  have h2:1<(S∩b8 (P.A j) u).card:=by
   by_contra! h;have h1:(S∩b8 (P.A j) u).card=1:=mr h (mj.mpr ⟨u,ms.mpr ⟨e,j0 _ u⟩⟩);have:=s j r u;rw[h1] at this;exact absurd this (by decide)
  obtain ⟨k,hu',hne⟩:=exists_mem_ne h2 u;exact ⟨k,(ms.mp hu').1,hne,c8.mp (ms.mp hu').2⟩
 have i:∀ u∈S,Iset P z⊆Iset P u:=fun u e j r =>
  let ⟨_,_,hne,C⟩:=a u e j r;(mem_Iset P).mpr (XA P j hne.symm C)
 have F:∀ u∈S,u∈P.U:=fun u e=>by
  by_contra V;have b1:=nb (i u e) (n u (by simp[Zs,V,p.trans (i u e)]));exact J (ew P b1 ▸ V2 (gQ P u) e)
 have e1:Disjoint S T:=lL.mpr fun u e W =>
  let ⟨k,A,hne,C⟩:=a u e j₁ ((mem_Iset P).mpr hj₁)
  lL.mp c0 W ((Y2 P).mpr ⟨k,HL.common_of_U (F u e) (F k A) hne.symm C⟩)
 have e2:∀ x,E y (X f) x*U S x=H*E y (X f) x:=fun x=>by
  by_cases q:E y (X f) x=0
  . rw[q,mn,me]
  . obtain ⟨j,r,Q⟩:=P.exists_of_deriv_ne_zero HL.hconst q ⟨j₁,hy⟩
    rw[hσB x (by rw[cZ P ((mem_Iset P).mp (p ((mem_Iset P).mpr r))) Q];exact oJ),mS]
 have hσ2:H^2=1:=by rw[<- hσB x₁ (by rw[hb₁];exact oJ),sq,q4]
 have c:=ok (pw y T) e1.symm;have hcard:d<=(symmDiff (T.erase y) S).card:=by
  rw[Disjoint.symmDiff_eq_sup c,sup_eq_union,mA c,ny g,hT];have:=mj.mpr (ma.mpr D);have:=hT ▸ mj.mpr ⟨y,g⟩;omega
 have b:=(hdeg.deriv y) _ (by have:=hT ▸ mj.mpr ⟨y,g⟩;omega:d-1<(symmDiff (T.erase y) S).card);rw[bc e2 hσ2,symmDiff_symmDiff_cancel_right,A0 y _ g] at b;exact b2 ((WK.mp b).resolve_left fun h=>by rw[h] at hσ2;norm_num at hσ2)
lemma l7.term_linked_eq (h:l7 P lab) {d:ℕ} (hdeg:G (X f) d) {T:Y κ} (k:T.card=d) (b:N (X f) T≠0) (a:Disjoint T (CI P)) (j:Fin m) {t t':κ} (i:t∈T) (e:t'∈T) (g:b3 (P.A j) t t'):t=t':=by
 by_contra hne;have l:=h.mem_U_of_term hdeg k b a i (XA P j hne g);have c:=h.mem_U_of_term hdeg k b a e (XA P j (Ne.symm hne) g.symm);exact lL.mp a i ((Y2 P).mpr ⟨t',h.common_of_U l c hne g⟩)
lemma l7.blockOf_disjoint_CI (i:l7 P lab) {d:ℕ} (hdeg:G (X f) d) {T:Y κ} (n:T.card=d) (g:N (X f) T≠0) (b:Disjoint T (CI P)) (j:Fin m) {t:κ} (e:t∈T):Disjoint (b8 (P.A j) t) (CI P):=by
 rw[lL];intro q l c;have h:=c8.mp l;by_cases a:t=q
 . subst a
   exact lL.mp b e c
 . have k:=i.mem_U_of_term hdeg n g b e (XA P j a h)
   exact lL.mp b e ((Y2 P).mpr ⟨q,i.common_of_U k (da P c) a h⟩)
lemma l7.card_inter_eqIdx_le (z:l7 P lab) {d:ℕ} (hdeg:G (X f) d) {T:Y κ} (w:T.card=d) (r:N (X f) T≠0) (s:Disjoint T (CI P)) (j:Fin m):(T.filter (·∈d2 (P.A j))).card<=a2 (P.A j):=by
 classical
 set g:=T.filter (·∈d2 (P.A j)) with hT';have e:Set.InjOn (b8 (P.A j)) g:=by
  intro t k t' ht' h;have y:t'∈b8 (P.A j) t:=by
   rw[h];exact j0 _ _
  exact z.term_linked_eq hdeg w r s j (lE.mp k).1 (lE.mp ht').1 (c8.mp y)
 have c:g.image (b8 (P.A j))⊆(n2 (P.A j)).filter (fun B=>2<=B.card):=by
  intro B x;obtain ⟨t,k,rfl⟩:=WW.mp x;have i:=(lE.mp k).2;obtain ⟨b,p,v⟩:=c7.mp i;refine lE.mpr ⟨q9.mpr ⟨t,?_⟩,?_⟩
  . ext q
    simp[c8]
  . have a:({t,b}:Y κ)⊆b8 (P.A j) t:=by
     intro q l;rcases mc.mp l with rfl|l
     . exact j0 _ _
     . rw[lN.mp l]
       exact c8.mpr v
    have u:=lM a;rw[oi p.symm] at u;exact u
 have n:((n2 (P.A j)).filter (fun B=>2<=B.card)).card<=a2 (P.A j):=by
  rw[W4,nG,my];refine lY fun B _=>?_;split_ifs with h <;> omega
 calc g.card=(g.image (b8 (P.A j))).card:=(card_image_of_injOn e).symm
  _ <= _:=lM c
  _ <= _:=n
lemma l7.exists_free_index (l:l7 P lab) {d:ℕ} (hdeg:G (X f) d) {T:Y κ} (h:T.card=d) (e:N (X f) T≠0) (g:Disjoint T (CI P)) (j:Fin m) (hc:a2 (P.A j)+3<=d) (i p:κ):∃ t∈T,t∉d2 (P.A j)/\t≠i/\t≠p:=by
 classical
 have r:=l.card_inter_eqIdx_le hdeg h e g j;have q:=mQ (s:=T) (fun t=>t∈d2 (P.A j))
 set b:=T.filter (fun t=>t∉d2 (P.A j)) with hT'';have n:3<=b.card:=by omega
 have k:1<=((b.erase i).erase p).card:=by
  have:=pred_card_le_card_erase (s:=b.erase i) (a:=p);have:=pred_card_le_card_erase (s:=b) (a:=i);omega
 obtain ⟨t,c⟩:=mj.mp k;simp only[nN,hT'',lE] at c;exact ⟨t,c.2.2.1,c.2.2.2,c.2.1,c.1⟩
lemma l7.gh (v:l7 P lab) {d:ℕ} (hdeg:G (X f) d) {T:Y κ} (p:T.card=d) (g:N (X f) T≠0) (i:Disjoint T (CI P)) (j:Fin m) (Φ:Y κ) (pΦ:∀ t∈T,Disjoint (b8 (P.A j) t) Φ) {C:κ->Z} (H:C∈P.A j) {W W':Y κ} {α β:O} (hF:∀ x∈P.A j,(∀ q∈Φ,x q=C q)->X f x=α*U W x+β*U W' x) (hW:∃ t∈T,Disjoint W (b8 (P.A j) t)) (b2:∃ t∈T,Disjoint W' (b8 (P.A j) t)):False:=by
 classical
 set A':=(P.A j).filter fun x=>∀ q∈Φ,x q=C q;have b:∀ t∈T,∀ x∈A',f0 (b8 (P.A j) t) x∈A':=fun t a x u=>by
  rw[lE] at u ⊢;exact ⟨U3 P j t u.1,fun q l=>by simp only[f0,show q∉b8 (P.A j) t from fun h=>lL.mp (pΦ t a) h l,pm];exact u.2 q l⟩
 have z:∀ t∈T,T∩b8 (P.A j) t={t}:=fun t a=>by
  ext q;simp only[ms,lN];exact ⟨fun ⟨l,Q⟩=>(v.term_linked_eq hdeg p g i j a l (c8.mp Q)).symm,by rintro rfl;exact ⟨a,j0 _ _⟩⟩
 have c:∀ V:Y κ,(∃ t∈T,Disjoint V (b8 (P.A j) t))->∑ x∈A',U V x*U T x=0:=fun _ ⟨t,a,hV⟩=>N3 (b t a) (z t a) hV
 have k:∀ S,S≠T->N (X f) S≠0->∃ B:Y κ,(∀ x∈A',f0 B x∈A')/\Odd (symmDiff S T∩B).card:=fun S c0 hS=>by
  suffices ∃ t∈T,Disjoint S (b8 (P.A j) t) from
   let ⟨t,a,y⟩:=this;⟨b8 (P.A j) t,b t a,by rw[E7 (z t a) y,mV];exact odd_one⟩
  by_contra n;push Not at n;have e3:S.card<=d:=by by_contra h;exact hS (hdeg S (nv.mp h))
  have b1:∀ t∈T,∀ t'∈T,t≠t'->Disjoint (S∩b8 (P.A j) t) (S∩b8 (P.A j) t'):=fun t a t' ht' hne=>lL.mpr fun _ l hq'=>hne (v.term_linked_eq hdeg p g i j a ht' ((c8.mp (ms.mp l).2).trans (c8.mp (ms.mp hq').2).symm))
  set F:=T.biUnion fun t=>b8 (P.A j) t;have D:d<=(S∩F).card:=by
   rw[inter_biUnion,card_biUnion b1]
   calc d=∑ _t∈T,1:=by rw[mb,nI,mm,p]
    _ <= ∑ t∈T,(S∩b8 (P.A j) t).card:=lY fun t a=>mj.mpr (not_disjoint_iff_nonempty_inter.mp (n t a))
  have e2:=lM (nR:S∩F⊆S);have e:S.card=d:=by omega
  have A:S⊆F:=(nb (nR:S∩F⊆S) (by omega)) ▸ nk;obtain ⟨s,w,K⟩:∃ s∈S,s∉T:=by by_contra h;push Not at h;exact c0 (nb h (by rw[p,e]))
  obtain ⟨t,a,J⟩:=mY.mp (A w);have r:t≠s:=fun h=>K (h ▸ a);have hl:=c8.mp J;have e1:Disjoint S (CI P):=lL.mpr fun _ l L =>
   let ⟨_,ht',hqt'⟩:=mY.mp (A l);lL.mp (v.blockOf_disjoint_CI hdeg p g i j ht') hqt' L
  exact lL.mp i a ((Y2 P).mpr ⟨s,v.common_of_U (v.mem_U_of_term hdeg p g i a (XA P j r hl)) (v.mem_U_of_term hdeg e hS e1 w (XA P j (Ne.symm r) hl.symm)) r hl⟩)
 have h1:=ce (b:=A') k;rw[show ∑ x∈A',X f x*U T x=0 by
  rw[lH rfl fun x u=>show X f x*U T x=α*(U W x*U T x)+β*(U W' x*U T x) by
   rw[hF x (lE.mp u).1 (lE.mp u).2];ring,lO,<- lV,<- lV,c W hW,c W' b2];ring] at h1
 exact g ((WK.mp h1.symm).resolve_right (by exact_mod_cast (mj.mpr ⟨C,lE.mpr ⟨H,fun _ _=>rfl⟩⟩).ne'))
end l7
lemma G3 {κ:Type*} [fT κ] [dE κ] {A:Y (κ->Z)} {t:κ} (d:t∉d2 A) {V:Y κ} (a:t∉V):Disjoint V (b8 A t):=by
 rw[lL];intro q b c;have e:q=t:=by
  by_contra hne;exact d (c7.mpr ⟨q,hne,c8.mp c⟩)
 exact a (e ▸ b)
section HitSection
variable {κ:Type*} [fT κ] [dE κ] {f:(κ->Z)->Z} {c m:ℕ} (P:b9 f c m)
def v1 (j:Fin m):Y κ:=univ.filter fun u=>n5 (P.A j) u∈c3 (P.par j)
def db (j:Fin m):Y κ:=insert (P.idx j) (univ.filter fun b=>n5 (P.A j) b≠b)
lemma mem_X {j:Fin m} {u:κ}:u∈v1 P j↔n5 (P.A j) u∈c3 (P.par j):=by simp[v1]
lemma U4 (j:Fin m):c3 (P.par j)⊆ds (P.A j):=K8 (r9 _ _)
lemma K5 {j:Fin m} {r:κ} (a:r∈c3 (P.par j)):n5 (P.A j) r=r:=z3.mp (U4 P j a)
lemma be (j:Fin m):c3 (P.par j)⊆v1 P j:=fun r a => (mem_X P).mpr (by rw[K5 P a];exact a)
lemma bU {j:Fin m} {u t:κ} (a:u∈v1 P j) (b:b3 (P.A j) u t):t∈v1 P j:=by
 rw[mem_X] at a ⊢;rwa[<- t6.mpr b]
lemma T7 {j:Fin m} {x y:κ->Z} (h:∀ r∈c3 (P.par j),x r=y r):P.par j x=P.par j y:=D5 _ x y h
lemma R6 {j:Fin m} {x:κ->Z} (d:x∈P.A j):E (P.idx j) (X f) x =U (univ.filter fun b=>n5 (P.A j) b≠b) x*P.par j x:=by
 have a:=g2 (P.flat j) (fun y c=>A9 P j c) x;rw[bs d] at a;exact a
lemma dc {j:Fin m} {x:κ->Z} (a:E (P.idx j) (X f) x≠0):P.par j x≠0:=by
 intro h;rw[R6 P (am P j a),h,me] at a;exact a rfl
lemma O5 {j:Fin m} {x:κ->Z} (d:x∈P.A j) (g:P.par j x≠0):X f x=P.par j x*U (db P j) x:=by
 have a:=R6 P d;have hne:E (P.idx j) (X f) x≠0:=by
  rw[a];exact mC (Z6 _ _) g
 have c:P.idx j∉univ.filter (fun b=>n5 (P.A j) b≠b):=by simp[i6 (P.idx_notMem_eqIdx j)]
 have e:U (db P j) x =sG (x (P.idx j))*U (univ.filter fun b=>n5 (P.A j) b≠b) x:=by
  unfold db U;rw[nn c]
 rw[H5 f (P.idx j) x hne,a,e];ring
variable {P} {L:Type*} {lab:κ->L}
lemma l7.meets (L:l7 P lab) {d:ℕ} (hdeg:G (X f) d) (hc:c+3<=d) (j:Fin m) {v2:Y κ} (J:v2⊆v1 P j) (n:∀ u∈v2,∀ t,b3 (P.A j) u t->t∈v2) (p:κ) {Q:κ->Z} (C:Q∈P.A j) {α β:O} (hF:∀ x∈P.A j,(∀ q∈v2,x q=Q q) ->X f x=α*U (db P j) x+β*U (insert p (db P j)) x):D6 f d (CI P∪(P.U∩v2)):=by
 intro T B r;by_contra g;have e:Disjoint T (CI P∪(P.U∩v2)):=by
  rw[disjoint_iff_inter_eq_empty];exact not_nonempty_iff_eq_empty.mp g
 have s:Disjoint T (CI P):=e.mono_right subset_union_left;have K:∀ t∈T,t∉v2:=by
  intro t k v;by_cases A:t∈P.U
  . exact lL.mp e k (mX _ (ms.mpr ⟨A,v⟩))
  . have S:∀ l,t∉c3 (E (P.idx l) (X f)):=fun l W =>
     A (L.mem_U_of_term hdeg B r s k W)
    have a:t∉d2 (P.A j):=fun h=>S j (X9 P j h);have b:=i6 a;have w:=(mem_X P).mp (J v);rw[b] at w;exact S j (I8 a w)
 have BΦ:∀ t∈T,Disjoint (b8 (P.A j) t) v2:=by
  intro t k;rw[lL];intro q V H;exact K t k (n q H t (c8.mp V).symm)
 have i:a2 (P.A j)+3<=d:=by
  rw[P.eqCount_eq j];exact hc
 obtain ⟨t,k,a,F,D⟩:=L.exists_free_index hdeg B r s j i (P.idx j) p;have b:=i6 a;have z:t∉db P j:=by simp[db,F,b]
 have y:t∉insert p (db P j):=by
  simp only[mc,oq];exact ⟨D,fun h=>z (by simpa[db] using h)⟩
 exact L.gh hdeg B r s j v2 BΦ C hF ⟨t,k,G3 a z⟩
  ⟨t,k,G3 a y⟩
lemma l7.card_UX_le (k:l7 P lab) (j:Fin m):((P.U∩v1 P j) \ CI P).card<=P.G j:=by
 have c:Set.InjOn (n5 (P.A j)) ((P.U∩v1 P j) \ CI P:Y κ):=by
  intro u a u' hu' h;by_contra hne;simp only[coe_sdiff,coe_inter,Set.mem_sdiff,Set.mem_inter_iff,oQ] at a hu'
  have g:b3 (P.A j) u u':=t6.mp h;exact a.2 ((Y2 P).mpr ⟨u',k.common_of_U a.1.1 hu'.1.1 hne g⟩)
 have b:((P.U∩v1 P j) \ CI P).image (n5 (P.A j)) ⊆
   c3 (P.par j) \ ((c3 (E (P.idx j) (X f)) \ P.zS) \ P.U):=by
  intro r e;obtain ⟨u,a,rfl⟩:=WW.mp e;simp only[lJ,ms] at a;refine lJ.mpr ⟨(mem_X P).mp a.1.2,?_⟩;rw[lJ,lJ]
  rintro ⟨⟨-,i⟩,d⟩;by_cases h:n5 (P.A j) u=u
  . rw[h] at d
    exact d a.1.1
  . exact i (mY.mpr ⟨j,lK _,c7.mpr ⟨u,Ne.symm h,(u4 _ u).symm⟩⟩)
 calc ((P.U∩v1 P j) \ CI P).card=(((P.U∩v1 P j) \ CI P).image (n5 (P.A j))).card:=(card_image_of_injOn c).symm
  _ <= _:=lM b
lemma bf (v2:Y κ):(CI P∪(P.U∩v2)).card<=(CI P).card+((P.U∩v2) \ CI P).card:=by
 rw[<- union_sdiff_self_eq_union];exact mD _ _
end HitSection
section GvalTransport
lemma eZ {f:(κ->Z)->Z} {d:ℕ} (hf:G (X f) d) (L:(M f).card=R d) {H:Y κ} (P:D6 f d H):R1 d<=H.card:=by
 classical
 set K:=M f with hK;let e:Fin (R d) ≃ {i // i∈K}:= (Fintype.equivFinOfCardEq (by rw[nr,L])).symm
 let a:Fin (R d) ↪ κ:=e.toEmbedding.trans (Embedding.subtype _);let ext:(Fin (R d)->Z)->(κ->Z):=fun y i=>if h:i∈K then y (e.symm ⟨i,h⟩) else 1
 let g:(Fin (R d)->Z)->Z:=fun y=>f (ext y);have l:∀ z:κ->Z,f z=g (s1 a 1 z):=by
  intro z;refine p5 (D:=Kᶜ) disjoint_compl_left fun i J=>?_;have u:i∈K:=by simpa using J
  simp[ext,s1,a,u]
 have b:∀ T:Y (Fin (R d)),N (X g) T=N (X f) (T.map a):=by
  intro T;have h:=dR a 1 (fun y=>X g y*U T y);have V:∀ z:κ->Z,X g (s1 a 1 z)*U T (s1 a 1 z) =X f z*U (T.map a) z:=by
   intro z;rw[jD];have W:U T (1:Fin (R d)->Z)=1:=by simp[U,sG]
   rw[W,ml];simp only[X,<- l z]
  simp only[V] at h;rw[j7,j7,nZ] at h;have F:(0:O)<2^fc κ:=a9;have C:(0:O)<2^R d:=by positivity
  have Q:(2:O)^fc κ*2^R d * (N (X f) (T.map a)-N (X g) T)=0:=by
   linear_combination h
  rcases WK.mp Q with B|B
  . exact absurd B (by positivity)
  . linarith
 have hdeg:G (X g) d:=by
  intro T x;rw[b];exact hf _ (by rwa[mu])
 have hrel:M g=univ:=by
  refine eq_univ_of_forall fun m=>?_;rw[<- b0];have t:a m∈M f:=(e m).2;obtain ⟨S,s,A⟩:=(b0 f (a m)).mpr t;have w:∀ y∈S,∃ c,a c=y:=fun y j =>
   ⟨e.symm ⟨y,(b0 f y).mp ⟨S,j,A⟩⟩,by simp[a]⟩
  have v:(univ.filter fun c=>a c∈S).map a=S:=by
   ext y;simp only[mF,lE,lK,mf];constructor
   . rintro ⟨c,hm',rfl⟩
     exact hm'
   . intro j
     obtain ⟨c,rfl⟩:=w y j;exact ⟨c,j,rfl⟩
  refine ⟨univ.filter fun c=>a c∈S,by simp[s],?_⟩;rw[b,v];exact A
 have k:D6 g d (univ.filter fun m=>a m∈H):=by
  intro T x n;rw[b] at n;obtain ⟨y,j⟩:=P (T.map a) (by rw[mu,x]) n;obtain ⟨p,q⟩:=ms.mp j;obtain ⟨m,r,rfl⟩:=mF.mp p;exact ⟨m,ms.mpr ⟨r,by simp[q]⟩⟩
 have hcard:(univ.filter fun m=>a m∈H).card<=H.card:=by
  rw[<- mu a];refine lM fun y j=>?_;obtain ⟨m,t,rfl⟩:=mF.mp j;simpa using t
 refine pd ?_ hcard;exact Nat.sInf_le ⟨g,hdeg,hrel,_,rfl,k⟩
lemma kQ {f:(κ->Z)->Z} {d:ℕ} (hf:G (X f) d) (A:(M f).card=R d) (a:Y κ) (t:ℕ) (h:∀ α,t0 d (X (fun x=>f (a8 a α x)))+t<=R d):t<=a.card/\(a.card<=t->∀ α,t0 d (X (fun x=>f (a8 a α x)))+t=R d):=by
 classical
 set n:=fc κ with H;have g:∀ α,(t0 d (X (fun x=>f (a8 a α x))):O) =2^d*∑ y,a7 (fun x=>X f (a8 a α x)) y:=fun α =>
  n7 (T6 hf a α)
 set K:=M f \ a with u;have J:(R d:O)-a.card<=K.card:=by
  have i:=card_le_card_sdiff_add_card (s:=M f) (t:=a);rw[A] at i;have P:(R d:O)<=K.card+a.card:=by exact_mod_cast i
  linarith
 have z:∀ y∈M f,(1/2:O)^d<=a7 (X f) y:=by
  intro y j;rw[e9 ((b0 f y).mpr j)];exact nW (by norm_num) (by norm_num) (d8 hf y)
 have e:(0:O)<2^n:=a9;have p:(K.card:O)*2^n*(1/2)^d <=∑ α:κ->Z,∑ y,a7 (fun x=>X f (a8 a α x)) y:=by
  calc (K.card:O)*2^n*(1/2)^d=∑ _y∈K,(1/2:O)^d*2^n:= by
        rw[mb,lX];ring
   _ <= ∑ y∈K,a7 (X f) y*2^n:=lY fun y j =>
     lT (z y (lJ.mp j).1) e.le
   _ <= ∑ y∈K,∑ α:κ->Z,a7 (fun x=>X f (a8 a α x)) y:=lY fun y j =>
      j6 (X f) a (lJ.mp j).2
   _ = ∑ α:κ->Z,∑ y∈K,a7 (fun x=>X f (a8 a α x)) y:=mO
   _ <= ∑ α:κ->Z,∑ y,a7 (fun x=>X f (a8 a α x)) y:=lY fun α _=>lU (nh K) fun y _ _=>o0 _ y
 have c:(K.card:O)*2^n <=∑ α:κ->Z,(t0 d (X (fun x=>f (a8 a α x))):O):=by
  have v:(0:O)<2^d:=by positivity
  have F:∑ α:κ->Z,(t0 d (X (fun x=>f (a8 a α x))):O) =2^d*∑ α:κ->Z,∑ y,a7 (fun x=>X f (a8 a α x)) y:=by
   rw[lV];exact lH rfl fun α _=>g α
  rw[F];have D:(K.card:O)*2^n=2^d*((K.card:O)*2^n*(1/2)^d):=by
   have:(2:O)^d*(1/2)^d=1:=by
    rw[<- oh];norm_num
   linear_combination (-(K.card:O)*2^n)*this
  rw[D];exact lG p v.le
 have k:∀ α,(t0 d (X (fun x=>f (a8 a α x))):O)<=R d-t:=by
  intro α;have i:((t0 d (X (fun x=>f (a8 a α x)))+t:ℕ):O)<=R d:=by exact_mod_cast h α
  push_cast at i;linarith
 have hconst:∑ _α:κ->Z,((R d:O)-t)=2^n*((R d:O)-t):=by
  rw[mb,mv,m8,lX];push_cast;ring
 have l:∑ α:κ->Z,(t0 d (X (fun x=>f (a8 a α x))):O) <=2^n*((R d:O)-t):= (lY fun α _=>k α).trans hconst.le
 have B:(K.card:O)<=R d-t:=by
  have i:=c.trans l;nlinarith
 refine ⟨by exact_mod_cast (by linarith:(t:O)<=a.card),fun r α=>?_⟩;by_contra hne;have q:t0 d (X (fun x=>f (a8 a α x)))+t+1<=R d:=by
  have:=h α;omega
 have m:(t0 d (X (fun x=>f (a8 a α x))):O)<R d-t:=by
  have i:((t0 d (X (fun x=>f (a8 a α x)))+t+1:ℕ):O)<=R d:=by exact_mod_cast q
  push_cast at i;linarith
 have b:∑ α:κ->Z,(t0 d (X (fun x=>f (a8 a α x))):O) <
   2^n*((R d:O)-t):= (sum_lt_sum (fun α _=>k α) ⟨α,lK _,m⟩).trans_le hconst.le
 have w:(a.card:O)<=t:=by exact_mod_cast r
 have C:(R d:O)-t<=K.card:=by linarith
 have L:=lT C e.le;linarith [c.trans_lt b]
lemma cf {a b a' b':κ} (hab:a≠b) (f:a'≠b') (hne:({a,b}:Y κ)≠{a',b'}) (σ₁ c₂:Z):((univ.filter fun α:κ->Z=>α a*α b=σ₁/\α a'*α b'=c₂).card:O)*4 =2^fc κ:=by
 have d:∀ u c:Z,(if u=c then (1:O) else 0)=(1+sG c*sG u)/2:=by
  intro u c;split_ifs with h
  . rw[h,m6]
    norm_num
  . rw[m7 (Ne.symm h),pk,m6]
    norm_num
 have g:∀ α:κ->Z,(if α a*α b=σ₁/\α a'*α b'=c₂ then (1:O) else 0) =(1+sG σ₁*U {a,b} α+sG c₂*U {a',b'} α +
    sG σ₁*sG c₂*U (symmDiff {a,b} {a',b'}) α)/4:=by
  intro α;have e:(if α a*α b=σ₁/\α a'*α b'=c₂ then (1:O) else 0) =(if α a*α b=σ₁ then (1:O) else 0)*(if α a'*α b'=c₂ then (1:O) else 0):=by
   split_ifs <;> simp_all
  rw[e,d,d,<- z9,U,U,pl hab,pl f];simp only[n3];ring
 rw[nC,lH rfl fun α _=>g α,<- oH,lO,lO,lO,<- lV,<-lV,<- lV,eB,eB,eB]
 have k:({a,b}:Y κ)≠∅:=ma.mp ⟨a,by simp⟩;have j:({a',b'}:Y κ)≠∅:=ma.mp ⟨a',by simp⟩;have i:symmDiff ({a,b}:Y κ) {a',b'}≠∅:=fun h =>
  hne (symmDiff_eq_bot.mp h)
 rw[lS k,lS j,lS i];simp[mv]
end GvalTransport
structure Hyp {k:ℕ} (cfg:r4 k) {κ:Type} [fT κ] [dE κ] {f:(κ->Z)->Z} (P:b9 f cfg.c (2^cfg.c)) {L:Type*} (lab:κ->L):Prop where
 setting:l0 k
 hdeg:G (X f) (k+1)
 hcard:(M f).card=R (k+1)
 hinfl:∀ j,e8 f (P.idx j)=e8 cfg.f cfg.i
 hrel:∀ j,(c3 (E (P.idx j) (X f))).card=(c3 (E cfg.i (X cfg.f))).card
 hL:l7 P lab
section Main
variable {k:ℕ} {cfg:r4 k} {κ:Type} [fT κ] [dE κ] {f:(κ->Z)->Z} {P:b9 f cfg.c (2^cfg.c)} {L:Type*} {lab:κ->L}
lemma R7 {r t:κ} {x y:κ->Z} (a:x r*x t=y r*y t) (h:x r=y r):x t=y t:=by
 rw[h] at a;exact nq a
lemma Hyp.two_le_k (H:Hyp cfg P lab):2<=k:=by
 have b:=(r4.params cfg H.setting).1;have a:=cfg.cval_add_sval;omega
lemma J7 {a b:κ} (h:Y1 P a b) (j:Fin (2^cfg.c)):({a,b}:Y κ)⊆c3 (E (P.idx j) (X f)):=by
 intro t c;rcases mc.mp c with rfl | h'
 . exact XA P j h.1 (h.2 j)
 . rw[lN.mp h']
   exact XA P j h.1.symm (h.2 j).symm
lemma Hyp.restrict (H:Hyp cfg P lab) {a b a' b':κ} (s:Y1 P a b) (r:Y1 P a' b') (hne:({a,b}:Y κ)≠{a',b'}) (j:Fin (2^cfg.c)) {α xs:κ->Z} (p:xs∈a3 (E (P.idx j) (X f))) (m:∀ t∈({a,b}∪{a',b'}:Y κ),xs t=α t):P.idx j∈M (fun x=>f (a8 ({a,b}∪{a',b'}) α x)) /\a1 (X (fun x=>f (a8 ({a,b}∪{a',b'}) α x))) (P.idx j)+2<=k+1:=by
 set e:Y κ:={a,b}∪{a',b'} with z;set D:=E (P.idx j) (X f) with C;have n:e⊆c3 D:=oA (J7 s j) (J7 r j);have l:P.idx j∉e:=fun h=>Y0 P j (n h);have c:E (P.idx j) (X (fun x=>f (a8 e α x))) =fun x=>D (a8 e α x):=bT l (X f) α
 refine ⟨?_,?_⟩
 . rw[mR,a5,c]
   refine ⟨xs,?_⟩;show D (a8 e α xs)≠0;rw[cd m];exact b4.mp p
 . obtain ⟨x₀,hx₀⟩:=supp_nonempty P j
   have q:G D k:=by
    have:=H.hdeg.deriv (P.idx j);simpa using this
   have hσ:∀ a b:κ,Y1 P a b->∀ x,D x*U {a,b} x=U {a,b} x₀*D x:=by
    intro a b hab x;by_cases u:D x=0
    . rw[u,mn,me]
    . rw[gP hab.1 ((w2 P j).mp (hab.2 j)) (b4.mpr u) hx₀,mS]
   have g:∀ a b:κ,(U {a,b} x₀)^2=1:=fun a b=>by rw[sq,q4]
   have d:=dA q (oi s.1) (oi r.1) hne (hσ a b s) (hσ a' b' r) (g a b) (g a' b') α
   have B:=H.two_le_k;have v:a1 (X (fun x=>f (a8 e α x))) (P.idx j)<=k-1:=by
    refine w4 fun S i y=>?_;have A:N (fun x=>D (a8 e α x)) (S.erase (P.idx j))≠0:=by
     rw[<- c,A0 _ _ i];exact y
    by_contra w;exact A (d _ (by rw[ny i];omega))
   omega
lemma Hyp.two_pairs (H:Hyp cfg P lab) {a b a' b':κ} (B:Y1 P a b) (A:Y1 P a' b') (hne:({a,b}:Y κ)≠{a',b'}):({a,b}∪{a',b'}:Y κ).card=4 /\∀ α,t0 (k+1) (X (fun x=>f (a8 ({a,b}∪{a',b'}) α x)))+4 =R (k+1):=by
 set q:Y κ:={a,b}∪{a',b'} with F;have n:∀ α,t0 (k+1) (X (fun x=>f (a8 q α x)))+4<=R (k+1):=by
  intro α;obtain ⟨j,D⟩:=P.cover α;set S:=a3 (E (P.idx j) (X f)) with z;have hαS:α∈c2 S:=by
   rw[<- P.eq_hull j];exact D
  have g:∀ x∈S,(fun t=>-x t)∈S:=fun x C =>
   X8 H.hdeg H.hcard (P.idx j) C
  have m:b3 S a b:=(w2 P j).mp (B.2 j);have l:b3 S a' b':=(w2 P j).mp (A.2 j);have y:∃ d∈S,∀ t∈q,d t=α t:=by
   by_cases u:b3 S a a'
   . obtain ⟨d,c,e⟩:=fv (supp_nonempty P j) g a (α a)
     refine ⟨d,c,fun t r=>?_⟩;have w:b3 S a t:=by
      rcases na.mp r with h|h
      . rcases mc.mp h with rfl|h
        . exact B3 S _
        . rw[lN.mp h]
          exact m
      . rcases mc.mp h with rfl|h
        . exact u
        . rw[lN.mp h]
          exact u.trans l
     exact R7 (f3.mp hαS a t w d c).symm e
   . obtain ⟨d,c,e,hxa'⟩:=G2 g u (α a) (α a')
     refine ⟨d,c,fun t r=>?_⟩;rcases na.mp r with h|h
     . rcases mc.mp h with rfl|h
       . exact e
       . rw[lN.mp h]
         exact R7 (f3.mp hαS a b m d c).symm e
     . rcases mc.mp h with rfl|h
       . exact hxa'
       . rw[lN.mp h]
         exact R7 (f3.mp hαS a' b' l d c).symm hxa'
  obtain ⟨d,c,p⟩:=y;obtain ⟨hrel,i⟩:=H.restrict B A hne j c p;have h:=jl _ (T6 H.hdeg q α) hrel (t:=2) (by norm_num) i;norm_num at h;exact h
 have hcard:q.card<=4:=(mD _ _).trans (by rw[oi B.1,oi A.1])
 obtain ⟨s,v⟩:=kQ H.hdeg H.hcard q 4 n;exact ⟨mr hcard s,v hcard⟩
lemma Hyp.common_unique (H:Hyp cfg P lab) {a b a' b':κ} (m:Y1 P a b) (v:Y1 P a' b'):({a,b}:Y κ)={a',b'}:=by
 by_contra hne;obtain ⟨h4,s⟩:=H.two_pairs m v hne;set c:Y κ:={a,b}∪{a',b'};have k:Disjoint ({a,b}:Y κ) {a',b'}:=by rw[<- card_union_eq_card_add_card,h4,oi m.1,oi v.1]
 have K:a≠a':=fun h=>lL.mp k (md a _) (by rw[h];exact md a' _);have W:∀ j,¬ b3 (P.A j) a a':=fun j L=>by
  have hc:=H.hL.common_of_U (da P ((Y2 P).mpr ⟨b,m⟩)) (da P ((Y2 P).mpr ⟨b',v⟩)) K L;have y:({a,b}:Y κ)≠{a,a'}:=fun h=>by
   rcases mc.mp (show b∈({a,a'}:Y κ) by rw[<- h];simp) with S|S
   . exact m.1 S.symm
   . rw[lN] at S
     exact lL.mp k (mh (mem_singleton_self b)) (by rw[S];exact md a' _)
  have h3:=(H.two_pairs m hc y).1;have Q:({a,b}∪{a,a'}:Y κ).card<=3:=by
   rw[show ({a,b}∪{a,a'}:Y κ)={a,b,a'} by ext q;simp only[na,mc,lN];tauto];exact card_le_three
  omega
 let j₀:Fin (2^cfg.c):=⟨0,by positivity⟩;set D:=E (P.idx j₀) (X f);obtain ⟨x₀,hx₀⟩:=supp_nonempty P j₀;have hl₁:=(w2 P j₀).mp (m.2 j₀);have L₂:=(w2 P j₀).mp (v.2 j₀);have hnl₀:¬ b3 (a3 D) a a':=fun h=>W j₀ ((w2 P j₀).mpr h);set M₀:=univ.filter fun α:κ->Z=>α a*α b=x₀ a*x₀ b/\α a'*α b'=x₀ a'*x₀ b';have hM₀card:=cf m.1 v.1 hne (x₀ a*x₀ b) (x₀ a'*x₀ b');have p:∀ α∉M₀,∀ x,D (a8 c α x)=0:=fun α hα x=>by
  by_contra V;have e:=b4.mpr V;exact hα (lE.mpr ⟨lK _,by simpa only [a8,show a∈c by simp[c],show b∈c by simp[c],ou] using hl₁ _ e x₀ hx₀,by simpa only [a8,show a'∈c by simp[c],show b'∈c by simp[c],ou] using L₂ _ e x₀ hx₀⟩)
 set v4:(κ->Z)->O:=fun α=>∑ x,D (a8 c α x)^2;have u:∑ α∈M₀,v4 α=2^fc κ*∑ z,D z^2:=by
  rw[<- sum_sum_glue (fun z=>D z^2) c];exact oR (nh M₀) fun α _ hα=>mw fun x _=>by rw[p α hα x];ring
 obtain ⟨α,hαv8,hαmin⟩:=exists_min_image M₀ v4 ⟨x₀,by simp[M₀]⟩;have r:(0:O)<2^fc κ:=a9;have B:(M₀.card:O)*v4 α<=2^fc κ*∑ z,D z^2:=by rw[<- u,<- lX,<- mb];exact lY hαmin
 have hEα:v4 α<=4*∑ z,D z^2:=by
  have A:(2:O)^fc κ*v4 α<=2^fc κ*(4*∑ z,D z^2):=by
   have m:(M₀.card:O)*4*v4 α<=2^fc κ*(4*∑ z,D z^2):=by linarith [B]
   rwa[hM₀card] at m
  exact le_of_mul_le_mul_left A r
 have hαM':=(lE.mp hαv8).2;obtain ⟨T,e,w,hxa'⟩:=G2 (fun _ V=>X8 H.hdeg H.hcard (P.idx j₀) V) hnl₀ (α a) (α a');have J:∀ t∈c,T t=α t:=fun t ht=>by
  rcases na.mp ht with h|h <;> rcases mc.mp h with rfl|h
  . exact w
  . rw[lN.mp h];exact R7 ((hl₁ T e x₀ hx₀).trans hαM'.1.symm) w
  . exact hxa'
  . rw[lN.mp h];exact R7 ((L₂ T e x₀ hx₀).trans hαM'.2.symm) hxa'
 obtain ⟨hrelα,C⟩:=H.restrict m v hne j₀ e J;obtain ⟨-,κ',_,_,F,i',hF,hi',n,g⟩:=ky _ (T6 H.hdeg c α) hrelα (t:=2) (by norm_num) C (by rw[show (2:ℕ)^2=4 by norm_num];exact s α);have l:c⊆c3 D:=oA (J7 m j₀) (J7 v j₀);have d:E (P.idx j₀) (X (fun x=>f (a8 c α x)))=fun x=>D (a8 c α x):=bT (fun h=>Y0 P j₀ (l h)) (X f) α
 have i:e8 F i'<=e8 cfg.f cfg.i:=by
  rw[<- H.hinfl j₀,Q3 f _];have Q:e8 F i'*4=v4 α/2^fc κ:=by rw[show (4:O)=2^2 by norm_num,n,Q3,d]
  linarith [show v4 α/2^fc κ<=4*((∑ z,D z^2)/2^fc κ) by rw[mul_div_assoc'];exact ng hEα r.le]
 have b1:=cfg.min_relDeriv F i' hF.1 hF.2 hi' i;have Q:=lM (ir D c α);rw[card_sdiff_of_subset l,h4] at Q;have h6:=lM l;rw[h4] at h6;have h7:=H.hrel j₀;rw[d] at g;dsimp only[D] at Q h6 g;omega
lemma Hyp.card_CI_le (H:Hyp cfg P lab):(CI P).card<=2:=by
 by_cases h:(CI P).Nonempty
 . obtain ⟨a,e⟩:=h
   obtain ⟨b,hab⟩:=(Y2 P).mp e;have c:CI P⊆{a,b}:=by
    intro q d;obtain ⟨f,hq'⟩:=(Y2 P).mp d;rw[<- H.common_unique hq' hab];simp
   exact (lM c).trans card_le_two
 . rw[not_nonempty_iff_eq_empty.mp h]
   simp
lemma Hyp.hc (H:Hyp cfg P lab):cfg.c+3<=k+1:=by
 have b:=(r4.params cfg H.setting).1;have a:=cfg.cval_add_sval;omega
lemma Hyp.gval_le_UX (H:Hyp cfg P lab) (j:Fin (2^cfg.c)):R1 (k+1)<=2+((P.U∩v1 P j) \ CI P).card:=by
 obtain ⟨x₀,hx₀⟩:=supp_nonempty P j;have hx₀':=b4.mp hx₀;have hx₀A:=am P j hx₀';have d:=dc P hx₀';have a:=H.hL.meets H.hdeg H.hc j (v2:=v1 P j) nt (fun u f t h=>bU P f h) (P.idx j) hx₀A (α:=P.par j x₀) (β:=0) (fun x e c=>by
   have b:P.par j x=P.par j x₀:=T7 P fun r g=>c r (be P j g)
   rw[O5 P e (by rw[b];exact d),b];ring)
 have m:=eZ H.hdeg H.hcard a;have l:=bf (P:=P) (v1 P j);have i:=H.card_CI_le;omega
lemma Hyp.refine (H:Hyp cfg P lab) (j:Fin (2^cfg.c)) (hG:((P.U∩v1 P j) \ CI P).card+2<=R1 (k+1)) {u:κ} (K:u∈(P.U∩v1 P j) \ CI P) (x:κ->Z):P.par j x*P.par j (a4 (n5 (P.A j) u) x)=0:=by
 by_contra hne;set r:=n5 (P.A j) u with hr;set v2:=v1 P j \ b8 (P.A j) u with hY;set D:=t9 (P.A j) x with F;have s:D∈P.A j:=M2 (P.flat j) x;have e2:P.par j x≠0:=left_ne_zero_of_mul hne;have e1:P.par j (a4 r x)≠0:=nz hne;have J:u∈v1 P j:=(ms.mp (lJ.mp K).1).2;have b:r∈c3 (P.par j):=(mem_X P).mp J;have Q:n5 (P.A j) r=r:=K5 P b;have S:r≠P.idx j:=by
  intro h;rw[h] at b;exact Y0 P j (I8 (P.idx_notMem_eqIdx j) b)
 have T:r∉db P j:=by simp[db,S,Q]
 have c:∀ y∈P.A j,(∀ q∈v2,y q=D q) ->∀ q∈c3 (P.par j),q≠r->y q=x q:=by
  intro y C i q g a;have l:q∈v2:=by
   refine lJ.mpr ⟨be P j g,fun e=>a ?_⟩;have B:n5 (P.A j) q=n5 (P.A j) u:=t6.mpr (c8.mp e).symm;rw[K5 P g] at B;exact B
  rw[i q l,F,M3 _ _ (U4 P j g)]
 have hs:sG (x r)*sG (x r)=1:=m6 _;have hF:∀ y∈P.A j,(∀ q∈v2,y q=D q) ->X f y=(P.par j x+P.par j (a4 r x))/2*U (db P j) y +
    sG (x r)*(P.par j x-P.par j (a4 r x))/2*U (insert r (db P j)) y:=by
  intro y C i;have A:P.par j y=if y r=x r then P.par j x else P.par j (a4 r x):=by
   split_ifs with d
   . exact T7 P fun q g=>by
      by_cases a:q=r
      . rw[a]
        exact d
      . exact c y C i q g a
   . exact T7 P fun q g=>by
      by_cases a:q=r
      . rw[a]
        simp only[a4,mi];exact lW.mp d
      . rw[c y C i q g a]
        simp[a4,lF a]
  have z:P.par j y≠0:=by
   rw[A];split_ifs <;> assumption
  rw[O5 P C z];have w:U (insert r (db P j)) y=sG (y r)*U (db P j) y:=by
   unfold U;rw[nn T]
  rw[w,A];split_ifs with d
  . rw[d]
    linear_combination (-(P.par j x-P.par j (a4 r x))/2*U (db P j) y)*hs
  . have B:sG (y r)=-sG (x r):=by
     rw[lW.mp d,m5]
    rw[B]
    linear_combination ((P.par j x-P.par j (a4 r x))/2*U (db P j) y)*hs
 have b2:v2⊆v1 P j:=mG;have p:∀ q∈v2,∀ t,b3 (P.A j) q t->t∈v2:=by
  intro q g t hl;obtain ⟨m,e⟩:=lJ.mp g;refine lJ.mpr ⟨bU P m hl,fun L=>e ?_⟩;exact c8.mpr ((c8.mp L).trans hl.symm)
 have n:=H.hL.meets H.hdeg H.hc j b2 p r s hF;have B:=eZ H.hdeg H.hcard n;have h2:=bf (P:=P) v2;have h3:=H.card_CI_le;have h4:((P.U∩v2) \ CI P).card+1<=((P.U∩v1 P j) \ CI P).card:=by
  have v:(P.U∩v2) \ CI P⊆((P.U∩v1 P j) \ CI P).erase u:=by
   intro q g;obtain ⟨b1,W⟩:=lJ.mp g;obtain ⟨V,l⟩:=ms.mp b1;obtain ⟨m,e⟩:=lJ.mp l;refine nN.mpr ⟨?_,lJ.mpr ⟨ms.mpr ⟨V,m⟩,W⟩⟩
   rintro rfl;exact e (j0 _ _)
  have h5:=lM v;rw[ny K] at h5;have c0:0<((P.U∩v1 P j) \ CI P).card:=mj.mpr ⟨u,K⟩;omega
 omega
lemma it (j:Fin (2^cfg.c)):x1 (P.par j):=by
 intro x;have b:=Q6 (P.flat j) (t9 (P.A j) x);rw[lR (M2 (P.flat j) x)] at b;show E (P.idx j) (X f) (t9 (P.A j) x)*j9 (P.A j) (t9 (P.A j) x)=0 \/
  E (P.idx j) (X f) (t9 (P.A j) x)*j9 (P.A j) (t9 (P.A j) x)=1 \/
  E (P.idx j) (X f) (t9 (P.A j) x)*j9 (P.A j) (t9 (P.A j) x)=-1
 rcases p8 b with h|h <;>
  rcases B7 f (P.idx j) (t9 (P.A j) x) with a|a|a <;>
  simp[h,a]
lemma Hyp.degLE_par (H:Hyp cfg P lab) (j:Fin (2^cfg.c)):G (P.par j) cfg.s:=by
 have b:G (E (P.idx j) (X f)) (a2 (P.A j)+cfg.s):=by
  rw[P.eqCount_eq j,cfg.cval_add_sval];have:=H.hdeg.deriv (P.idx j);simpa using this
 exact (y5 (P.flat j) (fun y a=>A9 P j a) _).mp b
lemma Hyp.rval_mul (H:Hyp cfg P lab) (j:Fin (2^cfg.c)):cfg.r*2^fc κ=2^cfg.s*∑ x,P.par j x^2:=by
 have d:e8 f (P.idx j) =(∑ x,E (P.idx j) (X f) x^2)/2^fc κ:=Q3 f _
 have c:∑ x,E (P.idx j) (X f) x^2 =(1/2)^cfg.c*∑ x,P.par j x^2:=by
  have:=lB (P.flat j) (fun y a=>A9 P j a);rw[P.eqCount_eq j] at this;exact this
 have b:(2:O)^k=2^cfg.c*2^cfg.s:=by rw[<- mE,cfg.cval_add_sval]
 have hc:(2:O)^cfg.c*(1/2)^cfg.c=1:=by
  rw[<- oh];norm_num
 show 2^k*e8 cfg.f cfg.i*2^fc κ=_;rw[<- H.hinfl j,d,mg,div_mul_cancel₀ _ e6,c,b]
 linear_combination (2^cfg.s*∑ x,P.par j x^2)*hc
lemma Hyp.energy (H:Hyp cfg P lab) (j:Fin (2^cfg.c)) {J₀:Y κ} (hJ₀:J₀⊆c3 (P.par j)) (d:∀ p∈J₀,∀ x,P.par j x*P.par j (a4 p x)=0):((c3 (P.par j)).card:O)+(cfg.r-1)*J₀.card<=2*cfg.s*cfg.r:=by
 have hJ:∀ q∈c3 (P.par j),∃ T,q∈T/\N (P.par j) T≠0:=fun q c =>
  o6.mp c
 have h:=jm (it j) (H.degLE_par j) hJ₀ hJ d;have b:(2:O)^cfg.s*∑ x,P.par j x^2=cfg.r*2^fc κ:= (H.rval_mul j).symm
 have a:(0:O)<2^fc κ:=a9;have k:(J₀.card:O)*2^cfg.s*∑ x,P.par j x^2 =J₀.card*(cfg.r*2^fc κ):=by
  rw[mg,b]
 have i:(2:O)^(cfg.s+1)*cfg.s*∑ x,P.par j x^2 =2*cfg.s*(cfg.r*2^fc κ):=by
  rw[<- b];ring
 rw[k,i] at h;have e:(((c3 (P.par j)).card:O)+(cfg.r-1)*J₀.card)*2^fc κ <=(2*cfg.s*cfg.r)*2^fc κ:=by
  have g:(((c3 (P.par j)).card:O)+(cfg.r-1)*J₀.card)*2^fc κ =(((c3 (P.par j)).card:O)-J₀.card)*2^fc κ +
     J₀.card*(cfg.r*2^fc κ):=by ring
  have f:(2*cfg.s*cfg.r:O)*2^fc κ =2*cfg.s*(cfg.r*2^fc κ):=by ring
  rw[g,f];exact h
 exact le_of_mul_le_mul_right e a
lemma l7.injOn_rep (b:l7 P lab) (j:Fin (2^cfg.c)):Set.InjOn (n5 (P.A j)) ((P.U∩v1 P j) \ CI P:Y κ):=by
 intro u a u' hu' h;by_contra hne;simp only[coe_sdiff,coe_inter,Set.mem_sdiff,Set.mem_inter_iff,oQ] at a hu'
 exact a.2 ((Y2 P).mpr ⟨u',b.common_of_U a.1.1 hu'.1.1 hne (t6.mp h)⟩)
end Main
end L8
lemma lk {k:ℕ} (cfg:r4 k) (i:l0 k) {κ:Type} [fT κ] [dE κ] {f:(κ->Z)->Z} (P:b9 f cfg.c (2^cfg.c)) {L:Type*} (lab:κ->L) (b:G (X f) (k+1)) (a:(M f).card=R (k+1)) (hinfl:∀ j,e8 f (P.idx j)=e8 cfg.f cfg.i) (hrel:∀ j,(c3 (E (P.idx j) (X f))).card =(c3 (E cfg.i (X cfg.f))).card) (hlab1:∀ j α β,α≠β->b3 (a3 (E (P.idx j) (X f))) α β->lab α=lab β) (hlab2:∀ j,∀ α∈c3 (E (P.idx j) (X f)),∀ β∈c3 (E (P.idx j) (X f)),lab α=lab β->b3 (a3 (E (P.idx j) (X f))) α β) (hconst:∀ y S,N (P.bind y) S≠0->∃ h:O,(∀ x,P.bind y x≠0->U S x=h) /\(∀ x,E y (X f) x≠0->U S x=h)) (j:Fin (2^cfg.c)):R1 (k+1)<=2+P.G j /\(P.G j+2<=R1 (k+1) ->((c3 (P.par j)).card:O)+(cfg.r-1)*((R1 (k+1):O)-2) <=2*cfg.s*cfg.r) /\((c3 (P.par j)).card:O)<=2*cfg.s*cfg.r:=by
 have H:L8.Hyp cfg P lab:=⟨i,b,a,hinfl,hrel,⟨hlab1,hlab2,hconst⟩⟩;have n:=H.gval_le_UX j;have r:=H.hL.card_UX_le j;have v:=(r4.params cfg i).2.1;refine ⟨by omega,fun w=>?_,?_⟩
 . set J₀:=((P.U∩L8.v1 P j) \ L8.CI P).image (n5 (P.A j)) with hJ₀def
   have hJ₀card:J₀.card=((P.U∩L8.v1 P j) \ L8.CI P).card:=card_image_of_injOn (H.hL.injOn_rep j)
   have hJ₀:J₀⊆c3 (P.par j):=by
    intro q l;obtain ⟨u,c,rfl⟩:=WW.mp l;exact (L8.mem_X P).mp (ms.mp (lJ.mp c).1).2
   have t:∀ p∈J₀,∀ x,P.par j x*P.par j (a4 p x)=0:=by
    intro p m x;obtain ⟨u,c,rfl⟩:=WW.mp m;exact H.refine j (by omega) c x
   have g:=H.energy j hJ₀ t;have e:(R1 (k+1):O)-2<=J₀.card:=by
    have s:R1 (k+1)<=2+J₀.card:=by
     rw[hJ₀card];exact n
    have A:(R1 (k+1):O)<=2+J₀.card:=by exact_mod_cast s
    linarith
   have d:(0:O)<=cfg.r-1:=by linarith
   have z:=lG e d;linarith
 . have g:=H.energy j (J₀:=∅) (empty_subset _) (by simp)
   rw[po,vo,me,nj] at g;exact g
end
section
namespace Sec6
section Generic
def k9 (S:Y ι) (v1:Y (ι->Z)):Prop:=∀ x∈v1,∀ x'∈v1,U S x=U S x'
lemma k9.symmDiff {S T:Y ι} {v1:Y (ι->Z)} (c:k9 S v1) (b:k9 T v1):k9 (symmDiff S T) v1:=fun x a x' hx'=>by
 rw[<- z9,<- z9,c x a x' hx',b x a x' hx']
lemma gR {a b:ι} (hab:a≠b) (x:ι->Z):U {a,b} x=sG (x a*x b):=by rw[U,pl hab,n3]
lemma P4 {a b:ι} (hab:a≠b) {v1:Y (ι->Z)}:k9 {a,b} v1↔b3 v1 a b:=by
 simp only[k9,b3,gR hab];constructor
 . intro h x c x' hx'
   exact l9 (h x c x' hx')
 . intro h x c x' hx'
   rw[h x c x' hx']
lemma kA {S:Y ι} {x y:ι->Z} (h:∀ j∈S,x j=y j):U S x=U S y:=mq rfl fun j a=>by rw[h j a]
lemma blockOf_mem_blocks (A:Y (ι->Z)) (a:ι):b8 A a∈n2 A:=q9.mpr ⟨a,by ext b;simp[c8]⟩
lemma I9 {B:Y (ι->Z)} (l:k5 B) {S:Y ι} (n:k9 S B) (hne:S.Nonempty):∃ a∈S,∃ b∈S,a≠b/\b3 B a b:=by
 by_contra c;push Not at c;obtain ⟨a,k⟩:=hne;obtain ⟨x,i⟩:=l.1;have f:f0 (b8 B a) x∈B:=by
  have h:=A8 (blockOf_mem_blocks B a) (d0 B i);rwa[l.2] at h
 have e:U S (f0 (b8 B a) x)=U S (a4 a x):=by
  refine kA fun j m=>?_;by_cases d:j=a
  . subst d
    simp[f0,a4,j0]
  . have g:j∉b8 B a:=fun h=>c a k j m (Ne.symm d) (c8.mp h)
    simp[f0,g,a4,lF d]
 have p:=n x i _ f;rw[e,m0 k] at p;exact Z6 S x (by linarith)
def an (v x:ι->Z):ι->Z:=fun j=>v j*x j
lemma B0 {B:Y (ι->Z)} (q:k5 B) {S:Y ι} (m:¬ k9 S B):∑ x∈B,U S x=0:=by
 simp only[k9,not_forall] at m;obtain ⟨x,p,x',hx',hne⟩:=m;set v:ι->Z:=fun j=>x j*x' j with l;have c:∀ z∈B,an v z∈B:=by
  intro z n;have h:an v z∈c2 B:=by
   refine f3.mpr fun a b hab w k=>?_;have t:=hab x p w k;have s:=hab x' hx' w k;have r:=hab z n w k
   calc an v z a*an v z b=(x a*x b)*(x' a*x' b)*(z a*z b):= by
         simp only[an,l];ac_rfl
    _ = (w a*w b)*(w a*w b)*(w a*w b):=by rw[t,s,r]
    _ = w a*w b:=by rw[lZ,ml]
  rwa[q.2] at h
 have d:∀ z,an v (an v z)=z:=fun z=>funext fun j=>by
  simp only[an,l]
  calc x j*x' j*(x j*x' j*z j)=(x j*x j)*(x' j*x' j)*z j:=by ac_rfl
   _ = z j:=by rw[lZ,lZ,ml,ml]
 have i:U S x*U S x'=-1:=by
  rcases P8 S x with h|h <;> rcases P8 S x' with g|g
  . exact absurd (h.trans g.symm) hne
  . rw[h,g];norm_num
  . rw[h,g];norm_num
  . exact absurd (h.trans g.symm) hne
 have f:∀ z,U S (an v z)=-U S z:=fun z=>by
  have:U S (an v z)=U S x*U S x'*U S z:=by simp only[U,an,l,n3,mJ]
  rw[this,i];ring
 have e:∑ z∈B,U S (an v z)=∑ z∈B,U S z:=sum_nbij' (an v) (an v) c c (fun z _=>d z) (fun z _=>d z) (fun z _=>rfl)
 simp only[f,nM] at e;linarith
lemma B6 {S:Y (ι->Z)} (h:a2 S=0) {a b:ι} (hab:a≠b):¬ b3 S a b:=by
 intro e;have i:2<=(b8 S a).card:=by
  have d:({a,b}:Y ι)⊆b8 S a:=by
   intro c hc;rcases mc.mp hc with rfl|hc
   . exact j0 S c
   . rw[lN.mp hc]
     exact c8.mpr e
  have:=lM d;rwa[oi hab] at this
 have g:=nB (f:=fun B:Y ι=>B.card-1) (fun _ _=>vp _) (blockOf_mem_blocks S a)
 rw[<- W4,h] at g;omega
lemma i0 {v1:Y (ι->Z)} {a b:ι} (h:¬ b3 v1 a b) (c:Z):∃ x∈v1,x a*x b=c:=by
 by_contra hc;push Not at hc;apply h;intro x d x' hx';rw[lW.mp (hc x d),lW.mp (hc x' hx')]
def fP (φ:(ι->Z)->O):(ι->Z)->O:=fun x=>if φ x=0 then 0 else 1
lemma kn (a b:ι) (c:Z) (V:Y ι) (φ:(ι->Z)->O):fP (g9 a b c V φ)=g9 a b c V (fP φ):=by
 funext w;by_cases h:w (inl a)*w (inl b)=c
 . rw[d4 _ h]
   simp only[fP,d4 _ h]
 . rw[f1 _ h]
   simp only[fP,f1 _ h]
lemma iu (v1:Y (ι->Z)) (a b:ι):(v1.filter fun x=>x a*x b=1).card+(v1.filter fun x=>x a*x b=-1).card =v1.card:=by
 have h:(v1.filter fun x=>x a*x b=-1)=v1.filter fun x=>¬ (x a*x b=1):=filter_congr fun x _=>lW.symm
 rw[h,mQ]
lemma jo (v1:Y (ι->Z)) (a b:ι):∑ x∈v1,sG (x a*x b) =((v1.filter fun x=>x a*x b=1).card:O) - (v1.filter fun x=>x a*x b=-1).card:=by
 rw[<- nJ v1 (fun x=>x a*x b=1)];have e:∑ x∈v1.filter (fun x=>x a*x b=1),sG (x a*x b) =(v1.filter fun x=>x a*x b=1).card:=by
  rw[lH rfl fun x c=>by rw[(lE.mp c).2,j3]]
  simp
 have d:∑ x∈v1.filter (fun x=>¬ x a*x b=1),sG (x a*x b) =-((v1.filter fun x=>x a*x b=-1).card:O):=by
  have hf:v1.filter (fun x=>¬ x a*x b=1)=v1.filter (fun x=>x a*x b=-1):=filter_congr fun x _=>lW
  rw[hf,lH rfl fun x c=>by rw[(lE.mp c).2,m5,j3]]
  simp
 rw[e,d];ring
lemma fw (φ:(ι->Z)->O) {a b:ι} (hab:a≠b):N (fP φ) {a,b}=((2:O)^fc ι)⁻¹ * (((a3 φ).filter fun x=>x a*x b=1).card - ((a3 φ).filter fun x=>x a*x b=-1).card:O):=by
 rw[N,<- jo];congr 1;rw[a3,my];refine lH rfl fun x _=>?_;rw[gR hab];simp only[fP];split_ifs <;> simp_all
lemma dW (φ:(ι->Z)->O) {a b:ι} (hab:a≠b) (c:Z) {V:Y ι} (g:a∉V) (f:b∉V):((a3 (g9 a b c V φ)).card:O) =2*2^V.card*((a3 φ).filter fun x=>x a*x b=c).card:=by
 set v7:(ι->Z)->O:=fun x=>if x a*x b=c/\φ x≠0 then 1 else 0 with e;set H:Z->(ι->Z)->O:=fun s y=>if s≠c/\φ y≠0 then 1 else 0 with i;have d:∀ w:ι ⊕ V->Z,(if g9 a b c V φ w≠0 then (1:O) else 0) =v7 (fun j=>w (inl j))+H (w (inl a)*w (inl b)) (c1 a V w):=by
  intro w;by_cases h:w (inl a)*w (inl b)=c
  . rw[d4 φ h]
    simp[e,i,h]
  . rw[f1 φ h]
    simp[e,i,h]
 have n:((a3 (g9 a b c V φ)).card:O) =∑ w,(if g9 a b c V φ w≠0 then (1:O) else 0):=by
  rw[a3,nC]
 have m:=W9 hab g f H;have l:∀ w:ι ⊕ V->Z,H (-(w (inl a)*w (inl b))) (fun j=>w (inl j)) =v7 (fun j=>w (inl j)):=by
  intro w;have : -(w (inl a)*w (inl b))≠c↔w (inl a)*w (inl b)=c:=by rw[lW,neg_inj]
  simp only[i,e,this]
 have k:(((a3 φ).filter fun x=>x a*x b=c).card:O)=∑ x,v7 x:=by
  rw[e,<- nC];congr 2;ext x;simp[a3,and_comm]
 rw[n,lH rfl fun w _=>d w,lO,m,lH rfl fun w _=>l w,D0,k]
 ring
lemma kR (g:(ι->Z)->Z) {a b j:ι} (hab:a≠b) (c:Z) {V:Y ι} (i:a∉V) (h:b∉V) (e:j≠a) (d:j≠b) (f:j∉V):e8 (g9 a b c V g) (inl j) =2*((a3 (E j (X g))).filter fun x=>x a*x b=c).card /
    2^fc ι:=by
 unfold e8;rw[x5,z7 _ c V e d f,dW _ hab c i h,pf,nr,mE]
 field_simp
lemma deriv_ne_zero_iff_flip (g:(ι->Z)->Z) (y:ι) (z:ι->Z):E y (X g) z≠0↔g (a4 y z)≠g z:=by
 rw[k2];rcases lQ (z y) with h|h
 . have b:lI z y 1=z:=by rw[<- h,mz]
   have a:lI z y (-1)=a4 y z:=by rw[a4,h]
   rw[b,a];exact ne_comm
 . have b:lI z y (-1)=z:=by rw[<- h,mz]
   have a:lI z y 1=a4 y z:=by rw[a4,h,mH]
   rw[b,a]
lemma mem_relSet_onSide_of_deriv (g:(ι->Z)->Z) {a b j:ι} (hab:a≠b) (f:j≠a) (e:j≠b) {c:Z} {x:ι->Z} (d:E j (X g) x≠0) (dε:x a*x b=c):j∈M (c6 a b c g):=by
 rw[mR,j2 g hab c f e];exact ⟨x,dε,(deriv_ne_zero_iff_flip g j x).mp d⟩
lemma R8 (g:(ι->Z)->Z) {a b y:ι} (hab:a≠b) (d:y≠a) (c:y≠b) (p:y∈M g) {B:Y (ι->Z)} (f:∀ x,x∉B->E y (X g) x=0) {i:Z} (hBε:∀ x∈B,x a*x b=i):y∈a0 g a b i:=by
 obtain ⟨x,m⟩:=(a5 g y).mp (mR.mp p);have l:x∈B:=by
  by_contra h;exact m (f x h)
 simp only[a0,lJ,mc,lN,oq];refine ⟨⟨mem_relSet_onSide_of_deriv g hab d c m (hBε x l),fun h=>?_⟩,d,c⟩;rw[mR,j2 g hab (-i) d c] at h;obtain ⟨z,n,e⟩:=h;have j:=(deriv_ne_zero_iff_flip g y z).mpr e;have k:z∈B:=by
  by_contra h;exact j (f z h)
 have:=hBε z k;rw[n] at this;exact d5 i this.symm
lemma k7 (i:ι) (x:ι->Z):a4 i x i=-x i:=by simp[a4]
lemma f4 {i j:ι} (h:j≠i) (x:ι->Z):a4 i x j=x j:=by simp[a4,lF h]
lemma kB (i j:ι) (x:ι->Z):a4 i (a4 j x)=a4 j (a4 i x):=by
 funext l;by_cases b:l=i <;> by_cases a:l=j
 . subst b;subst a;rfl
 . subst b;simp[k7,f4 a]
 . subst a;simp[k7,f4 b]
 . simp[f4 b,f4 a]
lemma P5 {a c:ι} (d:c≠a) (x:ι->Z) (v:Z):lI (a4 c x) a v=a4 c (lI x a v):=by
 funext l;by_cases e:l=a
 . subst e
   rw[mi,f4 (Ne.symm d),mi]
 . rw[lF e]
   by_cases b:l=c
   . subst b
     rw[k7,k7,lF d]
   . rw[f4 b,f4 b,lF e]
lemma P6 (a:ι) (x:ι->Z) (v:Z):lI (a4 a x) a v=lI x a v:=by
 rw[a4,pg]
lemma o3 {φ:(ι->Z)->O} {c:ι} {x:ι->Z} (h:φ (a4 c x)≠φ x):c∈c3 φ:=k1.mpr ⟨x,h⟩
lemma N5 (φ:(ι->Z)->O) {a b:ι} (hab:a≠b) (c:Z):a∉c3 (c6 a b c φ):=by
 intro h;obtain ⟨x,d⟩:=k1.mp h;apply d;simp only[c6];rw[P6,f4 (Ne.symm hab)]
lemma n1 (φ:(ι->Z)->O) {a b c:ι} (g:Z) (f:c≠a) (e:c≠b) (h:c∈c3 (c6 a b g φ)):c∈c3 φ:=by
 obtain ⟨x,d⟩:=k1.mp h;simp only[c6] at d;rw[f4 (Ne.symm e),P5 f] at d;exact o3 d
lemma r3 (φ:(ι->Z)->O) {a b c:ι} {d:Z} (g:c≠a) (f:c≠b) {y:ι->Z} (i:y a*y b=d) (h:φ (a4 c y)≠φ y):c∈c3 (c6 a b d φ):=by
 have e:a4 c y a*a4 c y b=d:=by rw[f4 (Ne.symm g),f4 (Ne.symm f),i]
 refine o3 (x:=y) ?_;rw[k4 φ e,k4 φ i];exact h
lemma ex (φ:(ι->Z)->O) {a b:ι} (hab:a≠b) (e:Z):(c3 (c6 a b e φ)).card<=(c3 φ).card:=by
 have f:c3 (c6 a b e φ)⊆(c3 φ).image fun c=>if c=a then b else c:=by
  intro c hc;rw[WW];by_cases d:c=a
  . exact absurd (d ▸ hc) (N5 φ hab e)
  by_cases g:c=b
  . rw[g] at hc ⊢
    obtain ⟨x,i⟩:=k1.mp hc;simp only[c6] at i;set z:=lI x a (e*x b) with h;have j:lI (a4 b x) a (e*a4 b x b)=a4 a (a4 b z):=by
     funext l;by_cases hla:l=a
     . rw[hla,mi,k7,k7,f4 hab,h,mi,pk]
     . rw[lF hla,f4 hla]
       by_cases hlb:l=b
       . rw[hlb,k7,k7,h,lF (Ne.symm hab)]
       . rw[f4 hlb,f4 hlb,h,lF hla]
    rw[j] at i;by_cases k:φ (a4 b z)=φ z
    . refine ⟨a,o3 (x:=a4 b z) ?_,by simp⟩
      rw[k];exact i
    . exact ⟨b,o3 k,by simp⟩
  . exact ⟨c,n1 φ e d g hc,by simp[d]⟩
 exact (lM f).trans oL
lemma jp (φ:(ι->Z)->O) {a b i:ι} (d:i≠a) (c:i≠b) (e:Z):c6 a b e (E i φ)=E i (c6 a b e φ):=by
 funext x;simp only[c6,E];rw[lF (Ne.symm c),lF (Ne.symm c),ov d,ov d]
lemma bg (φ:(ι->Z)->O) (i:ι):c3 (E i φ)⊆c3 φ:=by
 intro c hc;obtain ⟨x,d⟩:=k1.mp hc;by_cases b:c=i
 . subst b
   apply absurd _ d;simp only[E];rw[P6,P6]
 . simp only[E] at d
   rw[P5 b,P5 b] at d;by_contra a;have f:φ (a4 c (lI x i 1))=φ (lI x i 1):=by
    by_contra h;exact a (o3 h)
   have e:φ (a4 c (lI x i (-1)))=φ (lI x i (-1)):=by
    by_contra h;exact a (o3 h)
   rw[f,e] at d;exact d rfl
lemma L2 (g:(ι->Z)->Z) {a b i:ι} (e:i≠a) (d:i≠b) (c:Z):c3 (c6 a b c (E i (X g)))⊆M (c6 a b c g):=by
 rw[jp _ e d];refine (bg _ i).trans ?_;have:c6 a b c (X g)=X (c6 a b c g):=rfl;rw[this,eh]
lemma bz {a b:ι} (hab:a≠b) {e:Z} {V:Y ι} (d:a∉V) (c:b∉V) {w:ι ⊕ V->Z} (h:w (inl a)*w (inl b)≠e):c1 a V w a*c1 a V w b=e:=by
 rw[g7 hab d c,lW.mp h,mH]
lemma iv {V:Y ι} (w:ι ⊕ V->Z) (c:ι):(fun j=>a4 (inl c) w (inl j))=a4 c (fun j=>w (inl j)):=F6 w c _
lemma dX {V:Y ι} (w:ι ⊕ V->Z) (v:V):(fun j=>a4 (inr v) w (inl j))=fun j=>w (inl j):=cA w v _
lemma cg (φ:(ι->Z)->O) {a b:ι} (hab:a≠b) (g:Z) {V:Y ι} (f:a∉V) (e:b∉V) {v:V} (h:inr v∈c3 (g9 a b g V φ)):(v:ι)∈c3 (c6 a b g φ):=by
 have j:(v:ι)≠a:=fun h=>f (h ▸ v.2);have i:(v:ι)≠b:=fun h=>e (h ▸ v.2);obtain ⟨w,c⟩:=k1.mp h;rw[a4,F7] at c;by_cases d:w (inl a)*w (inl b)=g
 . rw[lR d,d4 φ d] at c
   exact absurd rfl c
 . rw[lS d,f1 φ d] at c
   have k:lI (c1 a V w) (v:ι) (-w (inr v)) =a4 (v:ι) (c1 a V w):=by
    rw[a4,g3 a w v.2]
   rw[k] at c;exact r3 φ j i (bz hab f e d) c
lemma E3 (φ:(ι->Z)->O) {a b:ι} (hab:a≠b) (j:Z) {V:Y ι} (l:a∉V) (k:b∉V) {c:ι} (f:c≠a) (g:c≠b) (h:inl c∈c3 (g9 a b j V φ)):c∈c3 (c6 a b j φ):=by
 obtain ⟨w,e⟩:=k1.mp h;by_cases i:c∈V
 . rw[a4,n9 φ j l k i] at e
   by_cases d:w (inl a)*w (inl b)=j
   . rw[lR d,d4 φ d] at e
     exact r3 φ f g d e
   . rw[lS d,f1 φ d] at e
     exact absurd rfl e
 . rw[a4,t1 φ j f g i] at e
   by_cases d:w (inl a)*w (inl b)=j
   . rw[d4 _ d,d4 φ d] at e
     exact r3 φ f g d e
   . rw[f1 _ d,f1 φ d] at e
     have m:lI (c1 a V w) c (-w (inl c))=a4 c (c1 a V w):=by rw[a4,c4 w i f]
     rw[m] at e;exact r3 φ f g (bz hab l k d) e
lemma Z4 (φ:(ι->Z)->O) {a b:ι} (hab:a≠b) (c:Z) {V:Y ι} (i:a∉V) (g:b∉V) (l:Disjoint V (c3 (c6 a b c φ))) (w:ι ⊕ V->Z):g9 a b c V φ w=c6 a b c φ (fun j=>w (inl j)):=by
 by_cases d:w (inl a)*w (inl b)=c
 . rw[d4 φ d,k4 φ d]
 . rw[f1 φ d,<- k4 φ (bz hab i g d)]
   refine D5 _ _ _ fun j k=>?_;have f:j∉V:=fun h=>lL.mp l h k;have e:j≠a:=fun h=>N5 φ hab c (h ▸ k);exact c4 w f e
lemma dB {V:Y ι} (b:(ι->Z)->O):c3 (fun w:ι ⊕ V->Z=>b (fun j=>w (inl j))) ⊆ (c3 b).map QX:=by
 intro p d;obtain ⟨w,a⟩:=k1.mp d;rcases p with c|v
 . rw[iv] at a
   exact mF.mpr ⟨c,o3 a,rfl⟩
 . rw[dX] at a
   exact absurd rfl a
lemma E8 (φ:(ι->Z)->O) {a b:ι} (hab:a≠b) (c:Z) {V:Y ι} (e:a∉V) (d:b∉V) (f:Disjoint V (c3 (c6 a b c φ))):(c3 (g9 a b c V φ)).card<=(c3 φ).card:=by
 have:g9 a b c V φ=fun w=>c6 a b c φ (fun j=>w (inl j)):=funext (Z4 φ hab c e d f)
 rw[this];refine (lM (dB _)).trans ?_;rw[mu];exact ex φ hab c
lemma ch (φ:(ι->Z)->O) {a b:ι} (hab:a≠b) (d:Z) {V:Y ι} (g:a∉V) (f:b∉V):(c3 (g9 a b d V φ)).card <=2+(c3 (c6 a b d φ) \ {a,b}).card+(V∩c3 (c6 a b d φ)).card:=by
 set W:=c3 (c6 a b d φ);have e:c3 (g9 a b d V φ) ⊆ ({inl a,inl b}∪(W \ {a,b}).map QX) ∪ ((univ.filter fun v:V=>(v:ι)∈W).map QY):=by
  intro p i;rcases p with c|v
  . by_cases hc:c=a\/c=b
    . rcases hc with rfl|rfl <;> simp
    . push Not at hc
      have:=E3 φ hab d g f hc.1 hc.2 i;refine mU _ (mX _ (mF.mpr ⟨c,?_,rfl⟩));simp[W,this,hc.1,hc.2]
  . have:=cg φ hab d g f i
    refine mX _ (mF.mpr ⟨v,?_,rfl⟩);simp[W,this]
 have n:=(lM e).trans (mD _ _);have k:=mD ({inl a,inl b}:Y (ι ⊕ V)) ((W \ {a,b}).map (QX:ι ↪ ι ⊕ V))
 have m:({inl a,inl b}:Y (ι ⊕ V)).card<=2:=card_le_two;have l:((univ.filter fun v:V=>(v:ι)∈W).map (QY:V ↪ ι ⊕ V)).card<=(V∩W).card:=by
  rw[mu];have:((univ.filter fun v:V=>(v:ι)∈W).map (Embedding.subtype _)) ⊆
    V∩W:=by
   intro x h;simp only[mF,lE,lK,mf,Embedding.coe_subtype] at h;obtain ⟨v,j,rfl⟩:=h;exact ms.mpr ⟨v.2,j⟩
  have:=lM this;rwa[mu] at this
 rw[mu] at k;omega
lemma dF (g:(ι->Z)->Z) (φ:(ι->Z)->O) {a b:ι} (hab:a≠b) (hφ:∀ d,c3 (c6 a b d φ)⊆M (c6 a b d g)):(c3 (g9 a b 1 (a0 g a b 1) φ)).card + (c3 (g9 a b (-1) (a0 g a b (-1)) φ)).card<=2*(c3 φ).card:=by
 have t:∀ d:Z,∀ c∈a0 g a b d,c∉c3 (c6 a b (-d) φ):=fun d c hc h =>
  lL.mp (s0 g a b d) hc (hφ (-d) h)
 have q:∀ d:Z,∀ c∈a0 g a b d,c≠a/\c≠b:=fun d c hc =>
  ⟨fun h=>b6 g a b d (h ▸ hc),fun h=>b5 g a b d (h ▸ hc)⟩
 by_cases e:a∈c3 φ/\b∈c3 φ
 ·
  set p:=c3 φ \ {a,b};have B:p.card+2=(c3 φ).card:=by
   have s:({a,b}:Y ι)⊆c3 φ:=by
    intro c hc;rcases mc.mp hc with rfl|hc
    . exact e.1
    . rw[lN.mp hc];exact e.2
   have:=mP s;rw[oi hab] at this;exact this
  have f:∀ d:Z,(c3 (g9 a b d (a0 g a b d) φ)).card+(p∩a0 g a b (-d)).card
   <=2+p.card+(p∩a0 g a b d).card:=by
   intro d;have L:=ch φ hab d (b6 g a b d) (b5 g a b d)
   have D:c3 (c6 a b d φ) \ {a,b}⊆p \ a0 g a b (-d):=by
    intro c hc;simp only[lJ,mc,lN,oq] at hc;simp only[p,lJ,mc,lN,oq];refine ⟨⟨n1 φ d hc.2.1 hc.2.2 hc.1,hc.2.1,hc.2.2⟩,fun h=>?_⟩;have:=t (-d) c h;rw[mH] at this;exact this hc.1
   have C:a0 g a b d∩c3 (c6 a b d φ)⊆p∩a0 g a b d:=by
    intro c hc;rw[ms] at hc;obtain ⟨m,l⟩:=q d c hc.1;simp only[p,ms,lJ,mc,lN,oq];exact ⟨⟨n1 φ d m l hc.2,m,l⟩,hc.1⟩
   have K:=lM D;have J:=lM C;have H:=nw p (a0 g a b (-d));omega
  have F:=f 1;have A:=f (-1);rw[mH] at A;omega
 ·
  have r:∀ d:Z,∀ c,c≠a->c≠b->c∈c3 (c6 a b d φ) ->c∈c3 (c6 a b (-d) φ):=by
   intro d c m l hc;by_cases z:a∈c3 φ
   . have w:b∉c3 φ:=fun w=>e ⟨z,w⟩
     have n:∀ x,c6 a b d φ x=c6 a b (-d) φ (a4 b x):=by
      intro x;simp only[c6];refine D5 φ _ _ fun j v=>?_;have u:j≠b:=fun h=>w (h ▸ v);by_cases i:j=a
      . rw[i,mi,mi,k7,pk,nc,mH]
      . rw[lF i,lF i,f4 u]
     obtain ⟨x,y⟩:=k1.mp hc;rw[n,n,kB] at y;exact o3 y
   . have n:∀ ε':Z,c6 a b ε' φ=φ:=by
      intro ε';funext x;simp only[c6];refine D5 φ _ _ fun j v=>?_;have i:j≠a:=fun h=>z (h ▸ v);rw[lF i]
     rw[n] at hc ⊢;exact hc
  have k:∀ d:Z,Disjoint (a0 g a b d) (c3 (c6 a b d φ)):=by
   intro d;rw[lL];intro c hc hc';obtain ⟨m,l⟩:=q d c hc;exact t d c hc (r d c m l hc')
  have F:=E8 φ hab 1 (b6 g a b 1) (b5 g a b 1) (k 1)
  have A:=E8 φ hab (-1) (b6 g a b (-1)) (b5 g a b (-1)) (k (-1))
  omega
def bh (V:Y ι) (B:Y (ι->Z)):Y (ι ⊕ V->Z):=univ.filter fun w=>(fun j=>w (inl j))∈B
lemma G8 {V:Y ι} {B:Y (ι->Z)} {w:ι ⊕ V->Z}:w∈bh V B↔(fun j=>w (inl j))∈B:=by
 simp[bh]
lemma G4 {V:Y ι} {B:Y (ι->Z)} {x:ι->Z} (a:x∈B):(Sum.elim x (fun _=>1):ι ⊕ V->Z)∈bh V B:=G8.mpr a
lemma R9 {V:Y ι} {B:Y (ι->Z)} {p q:ι}:b3 (bh V B) (inl p) (inl q)↔b3 B p q:=by
 constructor
 . intro h x a x' hx'
   exact h _ (G4 (V:=V) a) _ (G4 (V:=V) hx')
 . intro h w b w' hw'
   exact h _ (G8.mp b) _ (G8.mp hw')
lemma de {V:Y ι} {B:Y (ι->Z)} (e:B.Nonempty) (v:V) {q:ι ⊕ V} (d:q≠inr v):¬ b3 (bh V B) (inr v) q:=by
 intro h;obtain ⟨x,c⟩:=e;set w:ι ⊕ V->Z:=Sum.elim x (fun _=>1);have b:w∈bh V B:=G4 c;have a:a4 (inr v) w∈bh V B:=by
  rw[G8,dX];exact G8.mp b
 have:=h w b _ a;rw[k7,f4 d,nc] at this;exact d5 _ this
lemma fa (V:Y ι) {B:Y (ι->Z)} (b:k5 B):k5 (bh V B):=by
 obtain ⟨x₀,hx₀⟩:=b.1;refine ⟨⟨_,G4 hx₀⟩,Subset.antisymm (fun z c=>?_) (d0 _)⟩;rw[G8,<- b.2,f3];intro p q a x d;exact f3.mp c _ _ (R9.mpr a) _ (G4 d)
lemma w3 {V:Y ι} {B:Y (ι->Z)} (d:B.Nonempty) {j:ι} (c:j∉d2 B):(inl j:ι ⊕ V)∉d2 (bh V B):=by
 intro h;obtain ⟨q,b,a⟩:=c7.mp h;rcases q with q|v
 . exact c (c7.mpr ⟨q,fun h=>b (by rw[h]),R9.mp a⟩)
 . exact de d v nU a.symm
lemma dY {V:Y ι} {B:Y (ι->Z)} {T:Y ι} (b:k9 T B):k9 (T.map QX) (bh V B):=by
 intro w a w' hw';rw[<- l2,<- l2];exact b _ (G8.mp a) _ (G8.mp hw')
lemma bi (g:(ι->Z)->Z) {a b y:ι} (i:Z) {V:Y ι} (f:a∉V) (e:b∉V) (d:y∈V) {B:Y (ι->Z)} (c:∀ x,x∉B->E y (X g) x=0):∀ w,w∉bh V B->E (inl y) (X (g9 a b i V g)) w=0:=by
 intro w j;rw[x5,ae _ i f e d];split_ifs
 . exact c _ (fun h=>j (G8.mpr h))
 . rfl
lemma sgn_ne_zero (u:Z):sG u≠0:=by rcases l8 u with h|h <;> rw[h] <;> norm_num
lemma B1 (g:(ι->Z)->Z) (i:ι):c3 (E i (X g))=O0 g i:=by
 apply Subset.antisymm
 . exact K8 fun x y a=>F3 g i a
 . intro j b
   exact o6.mpr (S4 b)
def s5 (g:(ι->Z)->Z) (H V:Y ι) (a:ι->Z):O:=N (X (c5 g H a)) V
lemma bA (g:(ι->Z)->Z) (H V:Y ι) (a:ι->Z):s5 g H V a =∑ S∈univ.filter (fun S=>S \ H=V),N (X g) S*U (S∩H) a:=by
 rw[s5,l3,d6]
lemma bV (g:(ι->Z)->Z) (H S₀:Y ι):N (s5 g H (S₀ \ H)) (S₀∩H)=N (X g) S₀:=by
 rw[e7 _ (N (X g)) (fun S=>S∩H) (bA g H (S₀ \ H)),mo S₀]
 . intro S a hne
   simp only[lE,lK,mf] at a;exfalso;apply hne;rw[<- nQ S H,<- nQ S₀ H,a.1,a.2]
 . intro h
   exfalso;apply h;simp
lemma dZ (g:(ι->Z)->Z) {d:ℕ} (e:G (X g) d) (H V:Y ι):G (s5 g H V) (d-V.card):=by
 refine G.congr ?_ (fun a=>(bA g H V a).symm);refine G.sum fun S i=>?_;by_cases b:N (X g) S=0
 . exact (l1 _).congr fun x=>by rw[b,mn]
 . have f:S.card<=d:=by
    by_contra h;exact b (e S (nv.mp h))
   have c:S \ H=V:=(lE.mp i).2;have hcard:=nw S H;rw[c] at hcard;exact ((i5 (S∩H)).mono (by omega)).const_mul _
lemma chi_neg (S:Y ι) (a:ι->Z):U S (fun l=>-a l)=(-1)^S.card*U S a:=by
 simp only[U,m5];exact prod_neg _
lemma jO (g:(ι->Z)->Z) {d:ℕ} (f:G (X g) d) (c:∀ S,N (X g) S≠0->S.card % 2=d % 2) (H V:Y ι) (a:ι->Z):s5 g H V (fun l=>-a l)=(-1)^(d-V.card)*s5 g H V a:=by
 rw[bA,bA,lV];refine lH rfl fun S j=>?_;by_cases b:N (X g) S=0
 . rw[b,mn,mn,me]
 . have i:S.card<=d:=by
    by_contra h;exact b (f S (nv.mp h))
   have e:S \ H=V:=(lE.mp j).2;have hcard:=nw S H;rw[e] at hcard;have k:=c S b;rw[chi_neg,mK,mK (n:=d-V.card)];have:(S∩H).card % 2=(d-V.card) % 2:=by omega
   rw[this];ring
lemma iw (g:(ι->Z)->Z) (H V:Y ι) {a a':ι->Z} (h:∀ l∈H,a l=a' l):s5 g H V a=s5 g H V a':=by
 have:c5 g H a=c5 g H a':=by
  funext x;simp only[c5];congr 1;funext l;by_cases b:l∈H
  . simp[a8,b,h l b]
  . simp[a8,b]
 rw[s5,s5,this]
lemma ey {H:Y ι} {p:ι} (c:p∈H) (a x:ι->Z) (v:Z):a8 H (lI a p v) x=lI (a8 H a x) p v:=by
 funext l;by_cases b:l=p
 . subst b
   simp[a8,c]
 . simp[a8,lF b]
lemma sum_update_side (v7:(ι->Z)->O) {p q:ι} (c:p≠q) (s:Z):∑ a,v7 (lI a p (s*a q)) =2*∑ a∈univ.filter (fun a:ι->Z=>a p*a q=s),v7 a:=by
 rw[<- nJ univ (fun a:ι->Z=>a p*a q=s)];have e:∑ a∈univ.filter (fun a:ι->Z=>a p*a q=s),v7 (lI a p (s*a q)) =∑ a∈univ.filter (fun a:ι->Z=>a p*a q=s),v7 a:=by
  refine lH rfl fun a b=>?_;have:=(lE.mp b).2;rw[<- g5.mp this,mz]
 have d:∑ a∈univ.filter (fun a:ι->Z=>¬ a p*a q=s),v7 (lI a p (s*a q)) =∑ a∈univ.filter (fun a:ι->Z=>a p*a q=s),v7 a:=by
  refine sum_nbij' (a4 p) (a4 p) ?_ ?_ (fun a _=>D4 p a) (fun a _=>D4 p a)
   ?_
  . intro a b
    have:=(lE.mp b).2;simp only[lE,lK,mf];rw[k7,f4 (Ne.symm c),nc,lW.mp this,mH]
  . intro a b
    have:=(lE.mp b).2;simp only[lE,lK,mf];rw[k7,f4 (Ne.symm c),nc,this];exact (d5 s).symm
  . intro a b
    have:=(lE.mp b).2;rw[a4,p4.mp this,nc,mH]
 rw[e,d];ring
def kF (a b:ι) (ε:Z) (V:Y ι) (w:ι ⊕ V->Z):ι->Z:=if w (inl a)*w (inl b)=ε then fun j=>w (inl j) else c1 a V w
lemma kf {α:Type*} (a b:ι) (c:Z) (V:Y ι) (φ:(ι->Z)->α) (w:ι ⊕ V->Z):g9 a b c V φ w=φ (kF a b c V w):=by
 by_cases h:w (inl a)*w (inl b)=c
 . rw[d4 φ h,kF,lR h]
 . rw[f1 φ h,kF,lS h]
lemma U5 {a b:ι} {e:Z} {V:Y ι} {p:ι} (d:p∉V) (w:ι ⊕ V->Z):kF a b e V w p=(if p=a then e else 1)*w (inl (if p=a then b else p)):=by
 by_cases h:w (inl a)*w (inl b)=e
 . rw[kF,lR h]
   by_cases c:p=a
   . subst c
     rw[lR rfl,lR rfl];exact g5.mp h
   . rw[lS c,lS c,ml]
 . rw[kF,lS h]
   by_cases c:p=a
   . subst c
     rw[lR rfl,lR rfl,k6 d,g5.mp (lW.mp h),nc,mH]
   . rw[lS c,lS c,ml,c4 w d c]
lemma x3 {φ:(ι->Z)->O} {a b:ι} {c:Z} {V:Y ι} {w:ι ⊕ V->Z}:w∈a3 (g9 a b c V φ)↔kF a b c V w∈a3 φ:=by
 rw[b4,b4,kf]
def G9 (A:Y (ι->Z)):(ι->Z)->O:=fun x=>if x∈A then 1 else 0
lemma fx (A:Y (ι->Z)):a3 (G9 A)=A:=by
 ext x;simp[a3,G9]
lemma df {φ:(ι->Z)->O} {a b:ι} {d:Z} {V:Y ι} (j:∀ p∈d2 (a3 φ),p∉V) (hne:(a3 (g9 a b d V φ)).Nonempty):c2 (a3 (g9 a b d V φ))⊆a3 (g9 a b d V (G9 (c2 (a3 φ)))):=by
 obtain ⟨w₁,hw₁⟩:=hne;have hw₁X:kF a b d V w₁∈a3 φ:=x3.mp hw₁;intro w l;rw[x3,fx];refine f3.mpr fun p q e x k=>?_;by_cases c:p=q
 . subst c
   rw[lZ,lZ]
 have i:p∉V:=j p (c7.mpr ⟨q,Ne.symm c,e⟩);have h:q∉V:=j q (c7.mpr ⟨p,c,e.symm⟩);have g:∀ w':ι ⊕ V->Z,kF a b d V w' p*kF a b d V w' q =((if p=a then d else 1)*(if q=a then d else 1)) * (w' (inl (if p=a then b else p))*w' (inl (if q=a then b else q))):=fun w'=>by
   rw[U5 i,U5 h]
   ac_rfl
 have f:b3 (a3 (g9 a b d V φ)) (inl (if p=a then b else p)) (inl (if q=a then b else q)):=by
  intro u m u' hu';have:=e _ (x3.mp m) _ (x3.mp hu');rw[g,g] at this;exact nq this
 rw[g w,f3.mp l _ _ f w₁ hw₁,<- g w₁];exact e _ hw₁X x k
lemma gS {v1:Y (ι->Z)} {a b:ι} (i:¬ b3 v1 a b) (m:Z):((c2 v1).filter fun x=>x a*x b=m).card =((c2 v1).filter fun x=>x a*x b=-m).card:=by
 have n:v1.Nonempty:=by
  by_contra h;apply i;intro x g;exact absurd ⟨x,g⟩ h
 have hab:a≠b:=fun h=>i (h ▸ B3 v1 a);have j:b∉b8 v1 a:=fun h=>i (c8.mp h);have k:a∈b8 v1 a:=j0 v1 a;have i7:∀ x:ι->Z,f0 (b8 v1 a) x a*f0 (b8 v1 a) x b =-(x a*x b):=fun x=>by
  simp[f0,k,j]
 have d:∀ x:ι->Z,f0 (b8 v1 a) (f0 (b8 v1 a) x)=x:=fun x=>by
  funext l;by_cases p:l∈b8 v1 a <;> simp[f0,p]
 have c:∀ x∈c2 v1,f0 (b8 v1 a) x∈c2 v1:=fun x g =>
  A8 (blockOf_mem_blocks v1 a) g
 refine card_nbij' (f0 (b8 v1 a)) (f0 (b8 v1 a)) ?_ ?_ (fun x _=>d x) (fun x _=>d x)
 . intro x g
   obtain ⟨f,e⟩:=lE.mp g;exact lE.mpr ⟨c x f,by rw[i7,e]⟩
 . intro x g
   obtain ⟨f,e⟩:=lE.mp g;exact lE.mpr ⟨c x f,by rw[i7,e,mH]⟩
lemma bB {v1:Y (ι->Z)} {a b:ι} (d:¬ b3 v1 a b) (c:Z):2*((c2 v1).filter fun x=>x a*x b=c).card=(c2 v1).card:=by
 have h:=mQ (s:=c2 v1) (fun x:ι->Z=>x a*x b=c);have hf:((c2 v1).filter fun x=>¬ x a*x b=c) =(c2 v1).filter fun x=>x a*x b=-c:=filter_congr fun x _=>lW
 rw[hf,<- gS d c] at h;omega
lemma ez {A:Y (ι->Z)} (H:k5 A) {a b:ι} (hab:a≠b) (n:¬ b3 A a b) (d:Z) {T:Y ι} (D:a∉T) (C:b∉T) (F:k9 T (A.filter fun x=>x a*x b=d)):k9 T A\/k9 (insert a (insert b T)) A:=by
 have i:∀ x∈A,∀ x'∈A,∀ z∈A,(fun l=>x l*x' l*z l)∈A:=by
  intro x f x' hx' z s;have h:(fun l=>x l*x' l*z l)∈c2 A:=by
   refine f3.mpr fun p q j w v=>?_;have L:=j x f w v;have K:=j x' hx' w v;have J:=j z s w v
   calc x p*x' p*z p*(x q*x' q*z q)=(x p*x q)*(x' p*x' q)*(z p*z q):= by
         ac_rfl
    _ = (w p*w q)*(w p*w q)*(w p*w q):=by rw[L,K,J]
    _ = w p*w q:=by rw[lZ,ml]
  rwa[H.2] at h
 have m:∀ x x' z:ι->Z,U T (fun l=>x l*x' l*z l) =U T x*U T x'*U T z:=fun x x' z=>by
  simp only[U,n3,mJ]
 obtain ⟨x₀,hx₀,hx₀d⟩:=i0 n d;obtain ⟨u₀,hu₀,hu₀d⟩:=i0 n (-d);have hx₀':x₀∈A.filter fun x=>x a*x b=d:=lE.mpr ⟨hx₀,hx₀d⟩;have e:∀ u∈A,u a*u b=-d->U T u=U T u₀:=by
  intro u y yε;have s:(fun l=>u l*u₀ l*x₀ l)∈A.filter fun x=>x a*x b=d:=by
   refine lE.mpr ⟨i u y u₀ hu₀ x₀ hx₀,?_⟩
   calc u a*u₀ a*x₀ a*(u b*u₀ b*x₀ b)=(u a*u b)*(u₀ a*u₀ b)*(x₀ a*x₀ b):= by
         ac_rfl
    _ = d:=by rw[yε,hu₀d,hx₀d,neg_mul_neg,lZ,ml]
  have h:=F _ s _ hx₀';rw[m] at h;have t:U T x₀≠0:=Z6 T x₀;have Q:U T u*U T u₀=1:=by
   have:U T u*U T u₀*U T x₀=1*U T x₀:=by rw[h,ml]
   exact mul_right_cancel₀ t this
  calc U T u=U T u*(U T u₀*U T u₀):=by rw[q4,mm]
   _ = (U T u*U T u₀)*U T u₀:=by ring
   _ = U T u₀:=by rw[Q,ml]
 have i7:∀ x∈A,x a*x b=d\/x a*x b=-d:=fun x _=>by
  by_cases h:x a*x b=d
  . exact Or.inl h
  . exact Or.inr (lW.mp h)
 have k:∀ x:ι->Z,U (insert a (insert b T)) x=sG (x a*x b)*U T x:=by
  intro x;rw[U,nn (by simp[hab,D]),nn C,<- mg,<- n3];rfl
 by_cases g:U T u₀=U T x₀
 . left
   have c:∀ x∈A,U T x=U T x₀:=by
    intro x f;rcases i7 x f with h|h
    . exact F _ (lE.mpr ⟨f,h⟩) _ hx₀'
    . rw[e x f h,g]
   intro x f x' hx';rw[c x f,c x' hx']
 . right
   have r:U T u₀=-U T x₀:=by
    have B:U T u₀*U T u₀=U T x₀*U T x₀:=by rw[q4,q4]
    have P:(U T u₀ - U T x₀)*(U T u₀+U T x₀)=0:=by linear_combination B
    rcases WK.mp P with h|h
    . exact absurd (sub_eq_zero.mp h) g
    . linarith
   have c:∀ x∈A,U (insert a (insert b T)) x=sG d*U T x₀:=by
    intro x f;rw[k];rcases i7 x f with h|h
    . rw[h,F _ (lE.mpr ⟨f,h⟩) _ hx₀']
    . rw[h,e x f h,r,m5]
      ring
   intro x f x' hx';rw[c x f,c x' hx']
lemma z5 (φ:(ι->Z)->O) (T v6:Y ι) (b:O) (hτ:∀ x,φ x≠0->U T x=b):N (fP φ) (symmDiff T v6)=b*N (fP φ) v6:=by
 have a:∑ x,fP φ x*U (symmDiff T v6) x=b*∑ x,fP φ x*U v6 x:=by
  rw[lV];refine lH rfl fun x _=>?_;rw[<- z9];by_cases c:φ x=0
  . simp[fP,c]
  . rw[hτ x c]
    ring
 rw[N,N,a];ring
lemma ix (S:Y (ι->Z)):(d2 S).card<=2*a2 S:=by
 classical
 set v5:=(n2 S).filter fun B=>2<=B.card with i;have d:d2 S⊆v5.biUnion id:=by
  intro a g;obtain ⟨b,e,hab⟩:=c7.mp g;have f:(univ.filter fun c=>b3 S a c)∈n2 S:=q9.mpr ⟨a,rfl⟩;refine mY.mpr ⟨univ.filter fun c=>b3 S a c,lE.mpr ⟨f,?_⟩,lE.mpr ⟨lK _,B3 S a⟩⟩
  have h:({a,b}:Y ι)⊆univ.filter fun c=>b3 S a c:=by
   intro c hc;rcases mc.mp hc with hc|hc
   . rw[hc]
     exact lE.mpr ⟨lK _,B3 S _⟩
   . rw[lN.mp hc]
     exact lE.mpr ⟨lK _,hab⟩
  have:=lM h;rwa[oi e.symm] at this
 calc (d2 S).card<=(v5.biUnion id).card:=lM d
  _ <= ∑ B∈v5,(id B).card:=card_biUnion_le
  _ <= ∑ B∈v5,2*(B.card-1):=lY fun B f=>by
    have:=(lE.mp f).2;simp only[id];omega
  _ <= ∑ B∈n2 S,2*(B.card-1):=lU (filter_subset _ _) fun _ _ _=>vp _
  _ = 2*a2 S:=by rw[<- lV,W4]
lemma bj {φ:(ι->Z)->O} (hne:(a3 φ).Nonempty):d2 (a3 φ)⊆c3 φ:=by
 intro a f;obtain ⟨b,d,hab⟩:=c7.mp f;obtain ⟨x,e⟩:=hne;refine k1.mpr ⟨x,fun h=>?_⟩;have c:a4 a x∈a3 φ:=b4.mpr (by rw[h];exact b4.mp e);have:=hab _ c x e;rw[a4,mi,lF d,nc] at this;exact c9 _ this
lemma dG {A:Y (ι->Z)} {y:ι} (e:y∉d2 A) (x:ι->Z):t9 A (a4 y x)=a4 y (t9 A x):=by
 have c:n5 A y=y:=i6 e;funext a;by_cases b:a=y
 . subst b
   simp only[t9,a4,c,mi,pk]
 . have d:n5 A a≠y:=by
    intro h;apply b;by_contra hne;exact e (c7.mpr ⟨a,hne,by rw[<- h];exact (u4 A a).symm⟩)
   simp only[t9,a4,lF d,lF b]
lemma z6 {A:Y (ι->Z)} (d:k5 A) {φ:(ι->Z)->O} (hφ:∀ x,x∉A->φ x=0):c3 φ \ d2 A⊆c3 (f8 A φ):=by
 intro y l;obtain ⟨e,c⟩:=lJ.mp l;obtain ⟨z,j⟩:=k1.mp e;have b:z∈A:=by
  by_contra b;have i:a4 y z∉A:=by
   intro h;have k:a4 y z∈c2 A:=by
    rw[d.2];exact h
   rw[u1 d.1 c,d.2] at k;exact b k
  exact j (by rw[hφ z b,hφ _ i])
 refine k1.mpr ⟨z,fun h=>j ?_⟩;have g:=Q6 d z;rw[lR b] at g;simp only[f8,dG c,fB b] at h;have f:j9 A (a4 y z)=j9 A z:=y4 A _ _ fun a m=>by rw[a4,lF (fun (h:a=y)=>c (h ▸ m))]
 rw[f] at h
 calc φ (a4 y z)=φ (a4 y z)*j9 A z*j9 A z:= by
       rw[mg,<- sq,g,mm]
  _ = φ z*j9 A z*j9 A z:=by rw[h]
  _ = φ z:=by rw[mg,<- sq,g,mm]
end Generic
section Rename
variable {α β:Type*} [fT α] [dE α] [fT β] [dE β]
lemma N6 (e:α ≃ β) (φ:(α->Z)->O) (a b:β):b3 (a3 fun w:β->Z=>φ (fun j=>w (e j))) a b ↔
   b3 (a3 φ) (e.symm a) (e.symm b):=by
 constructor
 . intro h x k y i
   have c:∀ z:α->Z,z∈a3 φ ->(fun l=>z (e.symm l))∈a3 fun w:β->Z=>φ (fun j=>w (e j)):=by
    intro z g;rw[b4];simpa using b4.mp g
   exact h _ (c x k) _ (c y i)
 . intro h w m w' hw'
   have p:=b4.mp m;have n:=b4.mp hw';have f:(fun j=>w (e j))∈a3 φ:=b4.mpr p;have d:(fun j=>w' (e j))∈a3 φ:=b4.mpr n;have:=h _ f _ d;simpa using this
lemma Y3 (e:α ≃ β) (φ:(α->Z)->O):(d2 (a3 fun w:β->Z=>φ (fun j=>w (e j)))).card=(d2 (a3 φ)).card:=by
 refine card_bij' (fun a _=>e.symm a) (fun a _=>e a) (fun a d=>?_) (fun a d=>?_) (fun a _=>by simp) (fun a _=>by simp)
 . obtain ⟨b,c,hab⟩:=c7.mp d
   exact c7.mpr ⟨e.symm b,fun h=>c (e.symm.injective h),(N6 e φ a b).mp hab⟩
 . obtain ⟨b,c,hab⟩:=c7.mp d
   refine c7.mpr ⟨e b,fun h=>c (e.injective h),?_⟩;rw[N6];simpa using hab
end Rename
section la
variable {k:ℕ}
def J1 (cfg:r4 k) {κ:Type} [fT κ] [dE κ] (g:(κ->Z)->Z) (j:κ):Prop:=G (X g) (k+1)/\(M g).card=R (k+1)/\j∈M g /\e8 g j<=e8 cfg.f cfg.i /\ (c3 (E j (X g))).card<=(c3 (E cfg.i (X cfg.f))).card
variable {cfg:r4 k} {κ:Type} [fT κ] [dE κ] {g:(κ->Z)->Z} {j:κ}
lemma J1.infl_eq (h:J1 cfg g j):e8 g j=e8 cfg.f cfg.i:=mr h.2.2.2.1 (cfg.min_infl g j h.1 h.2.1 h.2.2.1)
lemma J1.card_rel_eq (h:J1 cfg g j):(c3 (E j (X g))).card=(c3 (E cfg.i (X cfg.f))).card:=mr h.2.2.2.2 (cfg.min_relDeriv g j h.1 h.2.1 h.2.2.1 h.2.2.2.1)
lemma J1.eqCount_le (h:J1 cfg g j):a2 (a3 (E j (X g)))<=cfg.c:=cfg.max_c g j h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
lemma gT (cfg:r4 k):J1 cfg cfg.f cfg.i:=⟨cfg.deg,cfg.card_rel,cfg.irel,nE,nE⟩
lemma p7 {a b:κ} (hab:a≠b) (f:j≠a) (e:j≠b) (d:¬ b3 (a3 (E j (X g))) a b) (i:Z):j∉a0 g a b i:=by
 obtain ⟨x,c,cε⟩:=i0 d (-i);have:=mem_relSet_onSide_of_deriv g hab f e (b4.mp c) cε;simp only[a0,lJ];exact fun h=>h.1.2 this
lemma iK (t:J1 cfg g j) {a b:κ} (hab:a≠b) (m:j≠a) (l:j≠b) (w:¬ b3 (a3 (E j (X g))) a b) (hne:(a0 g a b 1).Nonempty\/(a0 g a b (-1)).Nonempty):N (fP (E j (X g))) {a,b}=0 /\∀ d:Z,J1 cfg (g9 a b d (a0 g a b d) g) (inl j):=by
 have q:B4 (k+1) g:=⟨t.1,t.2.1⟩;have i:=M5 g q hab;have y:∀ d:Z,(a0 g a b d).Nonempty:=by
  have u:(a0 g a b 1).Nonempty:=by
   rcases hne with h|h
   . exact h
   . rw[<- mj,i,mj];exact h
  have H:(a0 g a b (-1)).Nonempty:=by rw[<- mj,<- i,mj];exact u
  intro d;rcases lQ d with rfl|rfl
  . exact u
  . exact H
 have z:=p7 hab m l w;have p:∀ d:Z,j∈M (c6 a b d g):=fun d=>by
  obtain ⟨x,C,Cε⟩:=i0 w d;exact mem_relSet_onSide_of_deriv g hab m l (b4.mp C) Cε
 have e:∀ d:Z,B4 (k+1) (g9 a b d (a0 g a b d) g):=fun d =>
  fn g q hab d (y d)
 have s:∀ d:Z,inl j∈M (g9 a b d (a0 g a b d) g):=fun d => (t2 g hab d (b6 g a b d) (b5 g a b d)
   m l).mpr (p d)
 set c:Z->ℕ:=fun d=>((a3 (E j (X g))).filter fun x=>x a*x b=d).card
  with hc
 have hinfl:∀ d:Z,e8 (g9 a b d (a0 g a b d) g) (inl j) =2*(c d:O)/2^fc κ:=fun d =>
  kR g hab d (b6 g a b d) (b5 g a b d) m l (z d)
 have v:c 1+c (-1)=(a3 (E j (X g))).card:=iu _ a b;have A:∀ d:Z,((a3 (E j (X g))).card:O)<=2*c d:=by
  intro d;have u:=cfg.min_infl _ _ (e d).1 (e d).2 (s d);rw[hinfl,<- t.infl_eq,e8] at u;exact (div_le_div_iff_of_pos_right a9).mp u
 have u:=A 1;have H:=A (-1);have D:(c 1:O)+c (-1)=(a3 (E j (X g))).card:=by exact_mod_cast v
 have B:(c 1:O)=c (-1):=by linarith
 refine ⟨?_,fun d=>?_⟩
 . rw[fw _ hab]
   simp only[hc] at B;rw[B,sub_self,me]
 have n:e8 (g9 a b d (a0 g a b d) g) (inl j)=e8 g j:=by
  rw[hinfl,e8];congr 1;rcases lQ d with rfl|rfl <;> linarith
 have f:∀ ε':Z,E (inl j) (X (g9 a b ε' (a0 g a b ε') g)) =g9 a b ε' (a0 g a b ε') (E j (X g)):=fun ε'=>by
  rw[x5,z7 _ ε' _ m l (z ε')]
 have F:=dF g (E j (X g)) hab (fun ε'=>L2 g m l ε')
 have r:∀ ε':Z,(c3 (E cfg.i (X cfg.f))).card <=(c3 (g9 a b ε' (a0 g a b ε') (E j (X g)))).card:=by
  intro ε';have h:=cfg.min_relDeriv _ _ (e ε').1 (e ε').2 (s ε') (by
    have:e8 (g9 a b ε' (a0 g a b ε') g) (inl j)=e8 g j:=by
     rw[hinfl,e8];congr 1;rcases lQ ε' with rfl|rfl <;> linarith
    rw[this];exact t.2.2.2.1)
  rwa[f] at h
 refine ⟨(e d).1,(e d).2,s d,n.trans_le t.2.2.2.1,?_⟩;rw[f];have L:=r 1;have K:=r (-1);have J:=t.card_rel_eq;rcases lQ d with rfl|rfl <;> omega
lemma bC (hc:cfg.c=0) (n:ℕ):∀ {κ:Type} [fT κ] [dE κ] (g:(κ->Z)->Z) (j y:κ) (B:Y (κ->Z)) (S:Y κ),S.card=n->J1 cfg g j->y∈M g ->y∉c3 (E j (X g))->k5 B->j∉d2 B->y∉d2 B ->(∀ x,x∉B->E y (X g) x=0)->S.Nonempty->k9 S B ->N (fP (E j (X g))) S=0:=by
 induction n using vi with
 | _ n ih =>
 intro κ _ _ g j y B S h5 hg hy W P D C m h0 hconst;obtain ⟨a,e1,b,b2,hab,e⟩:=I9 P hconst h0;have e2:a∈d2 B:=c7.mpr ⟨b,Ne.symm hab,e⟩;have c0:b∈d2 B:=c7.mpr ⟨a,hab,e.symm⟩;have K:j≠a:=fun h=>D (h ▸ e2);have J:j≠b:=fun h=>D (h ▸ c0);have z:y≠a:=fun h=>C (h ▸ e2);have w:y≠b:=fun h=>C (h ▸ c0);obtain ⟨x₀,hx₀⟩:=P.1;set d:=x₀ a*x₀ b;have A:y∈a0 g a b d:=R8 g hab z w hy m fun x hx=>e x hx x₀ hx₀;have b1:=B6 (Nat.le_zero.mp (hc ▸ hg.eqCount_le)) hab;obtain ⟨H,L⟩:=iK hg hab K J b1 (by rcases lQ d with h|h <;> [exact Or.inl ⟨y,h ▸ A⟩;exact Or.inr ⟨y,h ▸ A⟩]);set T:=S \ {a,b};have v:a∉T:=by simp[T]
 have u:b∉T:=by simp[T]
 have i:S=insert a (insert b T):=by
  ext c;simp only[T,mc,lJ,lN,oq];exact ⟨fun hc=>if q:c=a then Or.inl q else if p:c=b then Or.inr (Or.inl p) else Or.inr (Or.inr ⟨hc,q,p⟩),by rintro (rfl|rfl | ⟨hc,-⟩) <;> [exact e1;exact b2;exact hc]⟩
 by_cases e3:T=∅
 . rw[i,e3];simpa using H
 have F:T.Nonempty:=ma.mpr e3;have l:T.card<n:=by
  have:=lP (a:=a) (s:=insert b T) (by simp[hab,v]);rw[lP u] at this;rw[<- i] at this;omega
 have f:k9 T B:=by
  rw[<- show symmDiff S {a,b}=T by
   ext c;simp only[mI,T,lJ,mc,lN];by_cases q:c=a
   . subst q;simp[e1,v,u]
   . by_cases p:c=b
     . subst p;simp[b2,v,u,hab.symm]
     . simp[q,p]]
  exact hconst.symmDiff ((P4 hab).mpr e)
 have h1:=ih T.card l g j y B T rfl hg hy W P D C m F f;set V:=a0 g a b d;have t:=b6 g a b d;have r:=b5 g a b d;have h4:=p7 hab K J b1 d;have h3:(inl y:κ ⊕ V)∈M (g9 a b d V g):=(t2 g hab d t r z w).mpr (I0 g a b d A);have k:E (inl j) (X (g9 a b d V g))=g9 a b d V (E j (X g)):=by rw[x5,z7 _ d _ K J h4]
 have Q:(inl y:κ ⊕ V)∉c3 (E (inl j) (X (g9 a b d V g))):=fun h =>
  W (n1 _ d z w (E3 _ hab d t r z w (k ▸ h)))
 have h2:=ih T.card l (g9 a b d V g) (inl j) (inl y) (bh V B) (T.map QX) (mu _) (L d) h3 Q (fa V P) (w3 P.1 D) (w3 P.1 C) (bi g d t r A m) F.map (dY f)
 rw[k,kn] at h2;rw[i];by_cases e4:Disjoint T V
 . rw[o8 _ hab d t r v u e4,h1,nd] at h2
   exact (WK.mp h2).resolve_left (sgn_ne_zero d)
 . rw[p6 _ hab d t r v u e4,h1,nd] at h2
   exact (WK.mp (show sG d*N (fP (E j (X g))) (insert a (insert b T))=0 by linarith)).resolve_left (sgn_ne_zero d)
lemma eA (hc:cfg.c=0) (r:J1 cfg g j) {y:κ} (s:y∈M g) (l:y∉c3 (E j (X g))) {B:Y (κ->Z)} (p:k5 B) (n:j∉d2 B) (m:y∉d2 B) (d:∀ x,x∉B->E y (X g) x=0):∃ x∈B,E j (X g) x≠0:=by
 by_contra b;push Not at b;set φ:=fP (E j (X g)) with hφ;set a:(κ->Z)->O:=fun x=>if x∈B then 1 else 0 with hψ;have i:∑ x,φ x*a x=0:=mw fun x _=>by
  by_cases q:x∈B
  . simp[hφ,fP,b x q]
  . simp[hψ,q]
 have f:∑ S,N φ S*N a S=N φ ∅*N a ∅:=by
  refine mo ∅ (fun S _ t=>?_) (fun h=>absurd (lK _) h);by_cases k:k9 S B
  . rw[hφ,bC hc S.card g j y B S rfl r s l p n m d (ma.mpr t) k,mn]
  . have e:∑ x,a x*U S x=∑ x∈B,U S x:=by
     simp only[hψ,ite_mul,ml,mn];rw[ow,nK]
    have hψS:N a S=0:=by rw[N,e,B0 p k,me]
    rw[hψS,me]
 have h:=V6 φ a;rw[i,f] at h;obtain ⟨x₁,hx₁⟩:=(a5 g j).mp (mR.mp r.2.2.1);obtain ⟨x₀,hx₀⟩:=p.1;have hφ0:0<N φ ∅:=by
  rw[N];refine mul_pos (inv_pos.mpr a9) ?_;have c:∀ x∈(univ:Y (κ->Z)),0<=φ x*U ∅ x:=fun x _=>by
   simp only[hφ,fP,e5,mm];split_ifs <;> norm_num
  refine nu ?_ (nB c (lK x₁));simp[hφ,fP,hx₁]
 have hψ0:0<N a ∅:=by
  rw[N];refine mul_pos (inv_pos.mpr a9) ?_;have c:∀ x∈(univ:Y (κ->Z)),0<=a x*U ∅ x:=fun x _=>by
   simp only[hψ,e5,mm];split_ifs <;> norm_num
  refine nu ?_ (nB c (lK x₀));simp[hψ,hx₀]
 have:=mul_pos (a9 (ι:=κ)) (mul_pos hφ0 hψ0);rw[<- h] at this;exact lt_irrefl 0 this
lemma Y4 {a b:κ} (m:j≠a) (l:j≠b) (k:¬ b3 (a3 (E j (X g))) a b) (c:Z) {p:κ} (r:p∈d2 (a3 (E j (X g)))):p∉a0 g a b c:=by
 by_cases e:p=a
 . rw[e]
   exact b6 g a b c
 by_cases d:p=b
 . rw[d]
   exact b5 g a b c
 obtain ⟨q,i,s⟩:=c7.mp r;obtain ⟨x,f,fε⟩:=i0 k (-c);have n:E j (X g) (a4 p x)=0:=by
  by_contra h;have:=s _ (b4.mpr h) _ f;rw[k7,f4 i,nc] at this;exact d5 _ this.symm
 have hne:E j (X g) (a4 p x)≠E j (X g) x:=by
  rw[n];exact (b4.mp f).symm
 have hrel:p∈M (c6 a b (-c) g):=L2 g m l (-c) (r3 _ e d fε hne)
 simp only[a0,lJ];exact fun h=>h.1.2 hrel
lemma kS (F:a2 (a3 (E j (X g)))=cfg.c) {a b:κ} (hab:a≠b) (u:j≠a) (t:j≠b) (l:¬ b3 (a3 (E j (X g))) a b) (c:Z) (hG:J1 cfg (g9 a b c (a0 g a b c) g) (inl j)):a2 (a3 (E (inl j) (X (g9 a b c (a0 g a b c) g))))=cfg.c /\∀ T:Y κ,a∉T->b∉T ->k9 (T.map QX) (c2 (a3 (E (inl j) (X (g9 a b c (a0 g a b c) g))))) ->k9 T (c2 (a3 (E j (X g)))) \/
    k9 (insert a (insert b T)) (c2 (a3 (E j (X g)))):=by
 have K:a∉a0 g a b c:=b6 g a b c;have H:b∉a0 g a b c:=b5 g a b c;have D:j∉a0 g a b c:=p7 hab u t l c;have i:E (inl j) (X (g9 a b c (a0 g a b c) g)) =g9 a b c (a0 g a b c) (E j (X g)):=by
  rw[x5,z7 _ c _ u t D]
 have C:a2 (a3 (g9 a b c (a0 g a b c) (E j (X g))))<=cfg.c:=by
  have:=hG.eqCount_le;rwa[i] at this
 rw[i];set V:=a0 g a b c with hV;set φ:=E j (X g) with hφ;have n:(a3 φ).Nonempty:=by
  obtain ⟨x,s,-⟩:=i0 l c;exact ⟨x,s⟩
 have m:∀ z∈(c2 (a3 φ)).filter (fun x=>x a*x b=c),(Sum.elim z (fun _=>(1:Z)):κ ⊕ V->Z)∈a3 (g9 a b c V (G9 (c2 (a3 φ)))):=by
  intro z W;obtain ⟨B,A⟩:=lE.mp W;refine x3.mpr ?_;rw[fx,kF,lR (by simpa using A)];simpa using B
 have f:(a3 (g9 a b c V φ)).Nonempty:=by
  obtain ⟨x,s,sε⟩:=i0 l c;refine ⟨Sum.elim x (fun _=>(1:Z)),x3.mpr ?_⟩;rw[kF,lR (by simpa using sε)];simpa using s
 have w:=df (fun p hp=>Y4 (g:=g) u t l c hp) f
 set L:=a3 (g9 a b c V (G9 (c2 (a3 φ)))) with hL;have d:L.card*2^cfg.c=2^fc (κ ⊕ V):=by
  have y:=dW (G9 (c2 (a3 φ))) hab c K H;rw[fx] at y;have h2:=bB l c;have S:=g6 n;rw[F] at S;have Q:L.card=2^V.card*(c2 (a3 φ)).card:=by
   have:(L.card:O)=2^V.card*(c2 (a3 φ)).card:=by
    rw[y,<- h2];push_cast;ring
   exact_mod_cast this
  rw[Q,mg,S,pf,nr,mE,mS]
 have e:=g6 f;have k:L.card<=(c2 (a3 (g9 a b c V φ))).card:=by
  have:L.card*2^a2 (a3 (g9 a b c V φ)) <=(c2 (a3 (g9 a b c V φ))).card*2^a2 (a3 (g9 a b c V φ)):=by
   rw[e,<- d];exact vj _ (vb (by norm_num) C)
  exact vv this (by positivity)
 have q:c2 (a3 (g9 a b c V φ))=L:=nb w k;refine ⟨?_,fun T P J hT=>?_⟩
 . have y:L.card*2^a2 (a3 (g9 a b c V φ))=L.card*2^cfg.c:=by
    rw[<- q] at d ⊢;rw[e,d]
   have v:0<L.card:=by
    rw[<- q];exact mj.mpr (f.mono (d0 _))
   exact vy nE (vz v y)
 . refine ez (Q4 n) hab (by rwa[u3 n]) c P J ?_
   have r:∀ z:κ->Z,U (T.map QX) (Sum.elim z (fun _=>(1:Z)):κ ⊕ V->Z)=U T z:=by
    intro z;simp[U,prod_map]
   intro x s x' hx';have:=hT _ (q ▸ m x s) _ (q ▸ m x' hx');rwa[r,r] at this
lemma dH (n:ℕ):∀ {κ:Type} [fT κ] [dE κ] (g:(κ->Z)->Z) (j y:κ) (B:Y (κ->Z)) (S:Y κ),S.card=n->J1 cfg g j ->a2 (a3 (E j (X g)))=cfg.c->y∈M g ->y∉c3 (E j (X g))->k5 B->j∉d2 B->y∉d2 B ->(∀ x,x∉B->E y (X g) x=0)->k9 S B ->¬ k9 S (c2 (a3 (E j (X g)))) ->N (fP (E j (X g))) S=0:=by
 induction n using vi with
 | _ n ih =>
 intro κ _ _ g j y B S p1 hg e1 hy Q hB u r l hconst b2;have m1:S.Nonempty:=by
  rw[ma]
  rintro rfl;exact b2 fun x _ x' _=>by rw[e5,e5]
 obtain ⟨a,h7,b,h5,hab,f⟩:=I9 hB hconst m1;have h8:a∈d2 B:=c7.mpr ⟨b,Ne.symm hab,f⟩;have h6:b∈d2 B:=c7.mpr ⟨a,hab,f.symm⟩;have P:j≠a:=fun h=>u (h ▸ h8);have L:j≠b:=fun h=>u (h ▸ h6);have H:y≠a:=fun h=>r (h ▸ h8);have F:y≠b:=fun h=>r (h ▸ h6);obtain ⟨x₀,hx₀⟩:=hB.1;set d:=x₀ a*x₀ b;have J:y∈a0 g a b d:=R8 g hab H F hy l fun x W=>f x W x₀ hx₀;set T:=S \ {a,b};have q:a∉T:=by simp[T]
 have p:b∉T:=by simp[T]
 have k:S=insert a (insert b T):=by
  ext c;simp only[T,mc,lJ,lN,oq];exact ⟨fun hc=>if w:c=a then Or.inl w else if v:c=b then Or.inr (Or.inl v) else Or.inr (Or.inr ⟨hc,w,v⟩),by rintro (rfl|rfl | ⟨hc,-⟩) <;> [exact h7;exact h5;exact hc]⟩
 have i:T.card<n:=by
  have:=lP (a:=a) (s:=insert b T) (by simp[hab,q]);rw[lP p] at this;rw[<- k] at this;omega
 have h3:symmDiff S {a,b}=T:=by
  ext c;simp only[mI,T,lJ,mc,lN];by_cases w:c=a
  . subst w;simp[h7,q,p]
  . by_cases v:c=b
    . subst v;simp[h5,q,p,hab.symm]
    . simp[w,v]
 have D:symmDiff T {a,b}=S:=by rw[<- h3,symmDiff_symmDiff_cancel_right]
 have e:k9 T B:=h3 ▸ hconst.symmDiff ((P4 hab).mpr f);have C:(a3 (E j (X g))).Nonempty:=let ⟨x,W⟩:=(a5 g j).mp (mR.mp hg.2.2.1);⟨x,b4.mpr W⟩
 by_cases t:b3 (a3 (E j (X g))) a b
 . have K:=(P4 hab).mpr ((u3 C).mpr t)
   have h1:=ih T.card i g j y B T rfl hg e1 hy Q hB u r l e (fun h=>b2 (D ▸ h.symmDiff K))
   obtain ⟨x₁,hx₁⟩:=C;rw[<- D,symmDiff_comm,z5 _ {a,b} T _ (fun x W=>by rw[gR hab,t x (b4.mpr W) x₁ hx₁]),h1,me]
 obtain ⟨b1,e4⟩:=iK hg hab P L t (by rcases lQ d with h|h <;> [exact Or.inl ⟨y,h ▸ J⟩;exact Or.inr ⟨y,h ▸ J⟩])
 by_cases e2:k9 T (c2 (a3 (E j (X g))))
 . obtain ⟨x₁,hx₁⟩:=C
   rw[<- D,z5 _ T {a,b} _ (fun x W=>e2 x (d0 _ (b4.mpr W)) x₁ (d0 _ hx₁)),b1,me]
 have h1:=ih T.card i g j y B T rfl hg e1 hy Q hB u r l e e2;have hG:=e4 d;obtain ⟨h4,c0⟩:=kS e1 hab P L t d hG;set V:=a0 g a b d;have A:=b6 g a b d;have z:=b5 g a b d;have m3:=p7 hab P L t d;have m2:(inl y:κ ⊕ V)∈M (g9 a b d V g):=(t2 g hab d A z H F).mpr (I0 g a b d J);have m:E (inl j) (X (g9 a b d V g))=g9 a b d V (E j (X g)):=by rw[x5,z7 _ d _ P L m3]
 have h0:(inl y:κ ⊕ V)∉c3 (E (inl j) (X (g9 a b d V g))):=fun h =>
  Q (n1 _ d H F (E3 _ hab d A z H F (m ▸ h)))
 have e3:¬ k9 (T.map QX) (c2 (a3 (E (inl j) (X (g9 a b d V g))))):=fun h=>by
  rcases c0 T q p h with h' | h'
  . exact e2 h'
  . exact b2 (k ▸ h')
 have h2:=ih T.card i (g9 a b d V g) (inl j) (inl y) (bh V B) (T.map QX) (mu _) hG h4 m2 h0 (fa V hB) (w3 hB.1 u) (w3 hB.1 r) (bi g d A z J l) (dY e) e3
 rw[m,kn] at h2;rw[k];by_cases h9:Disjoint T V
 . rw[o8 _ hab d A z q p h9,h1,nd] at h2
   exact (WK.mp h2).resolve_left (sgn_ne_zero d)
 . rw[p6 _ hab d A z q p h9,h1,nd] at h2
   exact (WK.mp (show sG d*N (fP (E j (X g))) (insert a (insert b T))=0 by linarith)).resolve_left (sgn_ne_zero d)
lemma bD {A:Y (κ->Z)} (b:A.Nonempty):0<N (G9 A) ∅:=by
 rw[N];refine mul_pos (inv_pos.mpr a9) ?_;obtain ⟨x₀,hx₀⟩:=b;have a:∀ x∈(univ:Y (κ->Z)),0<=G9 A x*U ∅ x:=fun x _=>by
  simp only[G9,e5,mm];split_ifs <;> norm_num
 refine nu ?_ (nB a (lK x₀));simp[G9,hx₀]
lemma E9 {A:Y (κ->Z)} (c:k5 A) {S:Y κ} (b:¬ k9 S A):N (G9 A) S=0:=by
 have a:∑ x,G9 A x*U S x=∑ x∈A,U S x:=by
  simp only[G9,ite_mul,ml,mn];rw[ow,nK]
 rw[N,a,B0 c b,me]
lemma lC (S:Y κ):symmDiff S (∅:Y κ)=S:=by
 ext c;simp[mI]
lemma gd (w:J1 cfg g j) (r:a2 (a3 (E j (X g)))=cfg.c) {y:κ} (F:y∈M g) (n:y∉c3 (E j (X g))) {B:Y (κ->Z)} (z:k5 B) (q:j∉d2 B) (p:y∉d2 B) (k:∀ x,x∉B->E y (X g) x=0) (s:∃ x∈B,x∈c2 (a3 (E j (X g)))):∃ x∈B,E j (X g) x≠0:=by
 by_contra d;push Not at d;have e:(a3 (E j (X g))).Nonempty:=by
  obtain ⟨x,a⟩:=(a5 g j).mp (mR.mp w.2.2.1);exact ⟨x,b4.mpr a⟩
 have b:=Q4 e;set A:=c2 (a3 (E j (X g))) with J;set φ:=fP (E j (X g)) with hφ;have v:∑ x,φ x*G9 B x=0:=mw fun x _=>by
  by_cases a:x∈B
  . simp[hφ,fP,d x a]
  . simp[G9,a]
 obtain ⟨x₁,hx₁⟩:=e;have hα0:=bD b.1;have hφ0:0<N φ ∅:=by
  rw[N];refine mul_pos (inv_pos.mpr a9) ?_;have f:∀ x∈(univ:Y (κ->Z)),0<=φ x*U ∅ x:=fun x _=>by
   simp only[hφ,fP,e5,mm];split_ifs <;> norm_num
  refine nu ?_ (nB f (lK x₁));simp[hφ,fP,b4.mp hx₁]
 have i:fP (G9 A)=G9 A:=funext fun x=>by by_cases a:x∈A <;> simp[fP,G9,a]
 have l:∀ S,N φ S*N (G9 B) S =(N φ ∅/N (G9 A) ∅)*(N (G9 A) S*N (G9 B) S):=by
  intro S;by_cases c:k9 S A
  . have C:=z5 (E j (X g)) S ∅ (U S x₁) fun x a =>
     c x (d0 _ (b4.mpr a)) x₁ (d0 _ hx₁)
    have t:=z5 (G9 A) S ∅ (U S x₁) fun x a =>
     c x (by by_contra h;simp[G9,h] at a) x₁ (d0 _ hx₁)
    rw[lC] at C t;rw[i] at t;rw[hφ,C,t];field_simp
  . rw[E9 b c,mn,me]
    by_cases m:k9 S B
    . rw[hφ,dH S.card g j y B S rfl w r F n z q p k m c,mn]
    . rw[E9 z m,me]
 have h:=V6 φ (G9 B);have H:=V6 (G9 A) (G9 B);rw[lH rfl fun S _=>l S,<- lV] at h;have hαD:0<∑ x,G9 A x*G9 B x:=by
  obtain ⟨x₂,a₂B,a₂A⟩:=s;have f:∀ x∈(univ:Y (κ->Z)),0<=G9 A x*G9 B x:=fun x _=>by
   simp only[G9];split_ifs <;> norm_num
  refine nu ?_ (nB f (lK x₂));simp[G9,a₂A,a₂B]
 have u:0<∑ x,φ x*G9 B x:=by
  rw[h,oa,<- H];exact mul_pos (div_pos hφ0 hα0) hαD
 linarith
lemma U6 (hS:l0 k) (hg:J1 cfg g j) {y:κ} (hy:y∈f6 g j) (h4:∀ B:Y (κ->Z),k5 B->j∉d2 B->y∉d2 B ->(∀ x,x∉B->E y (X g) x=0)->∃ x∈B,E j (X g) x≠0):5*(2:O)^fc κ <=4*∑ a:κ->Z,2^(k+1)*a7 (X (c5 g (O0 g j) a)) y:=by
 simp only[f6,lJ,mc,oq] at hy;obtain ⟨L,h8,r⟩:=hy;have p1:j∉O0 g j:=fun h=>(dh.mp h).1 rfl;obtain ⟨a₀,ha₀⟩:=(a5 g j).mp (mR.mp hg.2.2.1);have e1:=gr g hS.one_le hg.1 j ha₀;have h0:(0:O)<2^fc κ:=a9;have J:∀ v1:Y (κ->Z),∑ a∈v1,(2:O)^(k+1) *
   a7 (X (c5 g (O0 g j) a)) y <=∑ a,2^(k+1)*a7 (X (c5 g (O0 g j) a)) y:=fun v1 =>
  lU (nh v1) fun _ _ _=>mM (by positivity) (o0 _ y)
 set 𝒱:=univ.filter fun V:Y κ=>y∈V/\∃ a,s5 g (O0 g j) V a≠0;have h𝒱ne:𝒱.Nonempty:=by
  obtain ⟨S₀,hyS₀,hS₀⟩:=(E5 g y).mp (mR.mp L);rw[<- bV g (O0 g j) S₀] at hS₀;exact ⟨S₀ \ O0 g j,lE.mpr ⟨lK _,lJ.mpr ⟨hyS₀,r⟩,g8 hS₀⟩⟩
 obtain ⟨V,hV,e3⟩:=exists_max_image 𝒱 card h𝒱ne;obtain ⟨n,a₁,ha₁⟩:=(lE.mp hV).2;have v:∀ a,a1 (X (c5 g (O0 g j) a)) y<=V.card:=fun a =>
  w4 fun W h9 hW=>e3 W (lE.mpr ⟨lK _,h9,a,hW⟩)
 have P:∀ a,s5 g (O0 g j) V a≠0 ->a7 (X (c5 g (O0 g j) a)) y=(1/2:O)^V.card:=fun a ha=>by
  rw[e9 ⟨V,n,ha⟩,mr (v a) (d9 n ha)]
 have x0:V.card<=k:=(d9 n ha₁).trans (d8 (e1 a₁) y);have w:G (s5 g (O0 g j) V) (k+1-V.card):=dZ g hg.1 _ V;have s3:(2:O)^(k+1)*(1/2)^V.card=2^(k+1-V.card):=by
  rw[show k+1=(k+1-V.card)+V.card by omega,mE,one_div_pow,mg,mul_one_div_cancel (mT _ mB),mm,vm]
 set b:=univ.filter fun a=>s5 g (O0 g j) V a≠0;have ha₁B:a₁∈b:=lE.mpr ⟨lK _,ha₁⟩;have s:∑ a∈b,(2:O)^(k+1)*a7 (X (c5 g (O0 g j) a)) y =(b.card:O)*2^(k+1-V.card):=by
  rw[lH rfl fun a ha=>by rw[P a (lE.mp ha).2,s3],mb,lX]
 rcases fy w ha₁ with K|h5
 swap
 . have:=J b;rw[s] at this
   linarith [show (5:O)*2^fc κ<=4*(2^(k+1-V.card)*b.card) by exact_mod_cast h5]
 have b1:(2:O)^(k+1-V.card)*b.card=2^fc κ:=by exact_mod_cast K
 have:QW κ:=⟨j⟩;have T:∀ a,s5 g (O0 g j) V (fun l=>-a l)≠0↔s5 g (O0 g j) V a≠0:=fun a=>by
  rw[jO g hg.1 (fun S hS=>r6 hg.1 hg.2.1 hS)];exact ⟨fun h h'=>h (by rw[h',me]),mC (mT _ (by norm_num))⟩
 obtain ⟨c,Bs,ε,n5,C,hC,-,-,-,hφ⟩:=s7 w K T;have d:∀ a,a∈b↔w6 ∅ c Bs ε a:=fun a=>by
  rw[lE,hφ a];simp only[lK,mf];exact ⟨fun h=>by by_contra h';rw[lS h'] at h;exact h rfl,fun h=>by rw[lR h];exact mC hC (nF.mpr fun _ _=>mT _ (sgn_ne_zero _))⟩
 have m:k5 b:=⟨⟨a₁,ha₁B⟩,Subset.antisymm (fun z hz=>(d z).mpr
  ⟨fun _ H=>absurd H (nf _),fun B hB l H l' hl'=>by
   have b2:b3 b l l':=fun x hx x' hx'=>by
    have h1:=((d x).mp hx).2 B hB l H l' hl';have h2:=((d x').mp hx').2 B hB l H l' hl';rw[f7] at h1 h2;rw[<- h1,<- h2]
   have h1:=((d a₁).mp ha₁B).2 B hB l H l' hl';rw[f7] at h1 ⊢;rw[h1];exact (f3.mp hz l l' b2 a₁ ha₁B).symm⟩) (d0 _)⟩
 have hE:∀ p,p∈d2 b->p∈O0 g j:=fun p hp=>by
  by_contra F;obtain ⟨q,m3,H⟩:=c7.mp hp;have p2:a4 p a₁∈b:=lE.mpr ⟨lK _,by rwa[iw g _ V (a':=a₁) (fun l H=>f4 (fun h:l=p=>F (h ▸ H)) a₁)]⟩;have:=H _ p2 _ ha₁B;rw[k7,f4 m3,nc] at this;exact d5 _ this.symm
 by_cases i:∀ x,x∉b->E y (X g) x=0
 . exfalso
   obtain ⟨x,m1,hx⟩:=h4 b m (fun h=>p1 (hE j h)) (fun h=>r (hE y h)) i;refine (lE.mp m1).2 (by rw[s5,H4 g j hx V,lS];intro s2;rw[s2,lN] at n;exact h8 n)
 push Not at i;obtain ⟨x₀,hx₀B,hx₀⟩:=i;have hx₀hull:x₀∉c2 b:=by rwa[m.2]
 rw[f3] at hx₀hull;push Not at hx₀hull;obtain ⟨p,q,Q,x₁,hx₁,hne⟩:=hx₀hull;have u:p≠q:=fun h=>hne (by rw[h,lZ,lZ]);have F:p∈O0 g j:=hE p (c7.mpr ⟨q,Ne.symm u,Q⟩);have e4:q∈O0 g j:=hE q (c7.mpr ⟨p,u,Q.symm⟩);have h7:y≠p:=fun h=>r (h ▸ F);have h6:y≠q:=fun h=>r (h ▸ e4);set e:=x₁ p*x₁ q;have hσB:∀ x∈b,x p*x q=e:=fun x hx=>Q x hx x₁ hx₁;have hx₀e:x₀ p*x₀ q=-e:=lW.mp hne;set g':=c6 p q (-e) (X g);have e2:G g' (k+1):=hg.1.comp_of_degLE_chi _ (P0 p q (-e));have A:y∈c3 g':=o3 (x:=x₀) (by
  have f:a4 y x₀ p*a4 y x₀ q=-e:=by rw[f4 (Ne.symm h7),f4 (Ne.symm h6),hx₀e]
  change c6 p q (-e) (X g) (a4 y x₀)≠c6 p q (-e) (X g) x₀;rw[k4 _ f,k4 _ hx₀e];exact fun h=>(deriv_ne_zero_iff_flip g y x₀).mp hx₀ (l9 h))
 have m2:(1/2:O)^(k+1)<=a7 g' y:=by
  rw[e9 (o6.mp A)];exact nW (by norm_num) (by norm_num) (d8 e2 y)
 have t:=j6 g' (O0 g j) r;simp only[show ∀ a,(fun x=>g' (a8 (O0 g j) a x))=X (c5 g (O0 g j) (lI a p (-e*a q))) from fun a=>by funext x;rw[l3];simp only[g',c6];rw[O7 _ a x q e4,ey F]] at t
 rw[sum_update_side (fun a=>a7 (X (c5 g (O0 g j) a)) y) u (-e)] at t;have c0:Disjoint b (univ.filter fun a:κ->Z=>a p*a q=-e):=lL.mpr fun a ha ha'=>d5 e (by rw[<- (lE.mp ha').2];exact (hσB a ha).symm)
 have D:=J (b∪univ.filter fun a:κ->Z=>a p*a q=-e);rw[sum_union c0,s,<- lV,mS (b.card:O),b1] at D;have h3:=lG ((lT m2 h0.le).trans t) (by positivity:(0:O)<=2^(k+1));rw[<- mg,show (2:O)^(k+1)*(1/2)^(k+1)=1 by rw[<- oh];norm_num,ml] at h3;linarith
lemma D3 {y:κ} (a:y∈f6 g j):y∈M g/\y∉c3 (E j (X g)):=by
 simp only[f6,lJ,mc,oq] at a;refine ⟨a.1,?_⟩;rw[B1];exact a.2.2
lemma gf (l:l0 k) (hc:cfg.c=0) (i:J1 cfg g j) {y:κ} (h:y∈f6 g j):5*(2:O)^fc κ <=4*∑ a:κ->Z,2^(k+1)*a7 (X (c5 g (O0 g j) a)) y:=by
 obtain ⟨b,d⟩:=D3 h;exact U6 l i h fun B m f e c =>
  eA hc i b d m f e c
lemma fb (r:l0 k) (p:J1 cfg g j) (m:a2 (a3 (E j (X g)))=cfg.c) {y:κ} (n:y∈f6 g j) (f:∃ x∈c2 (a3 (E j (X g))),E y (X g) x≠0):5*(2:O)^fc κ <=4*∑ a:κ->Z,2^(k+1)*a7 (X (c5 g (O0 g j) a)) y:=by
 obtain ⟨c,d⟩:=D3 n;refine U6 r p n fun B s l e b =>
  gd p m c d s l e b ?_
 obtain ⟨x,i,q⟩:=f;refine ⟨x,?_,i⟩;by_contra h;exact q (b x h)
lemma kT (j:l0 k) (hc:cfg.c=0):5*((R (k+1):O)-(O0 cfg.f cfg.i).card-1)<=8*R k*(1-cfg.r/2^k):=by
 have p:=gT cfg;set n:=fc (Fin cfg.n) with q;have d:(0:O)<2^n:=a9;have r:((f6 cfg.f cfg.i).card:O)+(O0 cfg.f cfg.i).card+1=R (k+1):=by
  have:=dN cfg.f cfg.irel;rw[cfg.card_rel] at this;exact_mod_cast this
 obtain ⟨a₀,ha₀⟩:=(a5 cfg.f cfg.i).mp (mR.mp cfg.irel);have h:∀ a:Fin cfg.n->Z,∑ y∈f6 cfg.f cfg.i,a7 (X (c5 cfg.f (O0 cfg.f cfg.i) a)) y <=(R k:O)/2^k-(R k:O)/2^k * (if E cfg.i (X cfg.f) a≠0 then 1 else 0):=by
  intro a;by_cases i:E cfg.i (X cfg.f) a≠0
  . rw[lR i,mm,sub_self]
    refine pr (mw fun y g=>ed cfg.f cfg.i i ?_);simp only[f6,lJ,mc,oq] at g;exact g.2.1
  . rw[lS i,me,pc]
    refine pd ?_ (L3 _ (gr cfg.f j.one_le cfg.deg cfg.i ha₀ a));exact lU (nh _) fun y _ _=>o0 _ y
 have f:∑ a:Fin cfg.n->Z,(if E cfg.i (X cfg.f) a≠0 then (1:O) else 0) =cfg.r/2^k*2^n:=by
  rw[<- nC,r4.r];have:(univ.filter fun a=>E cfg.i (X cfg.f) a≠0) =a3 (E cfg.i (X cfg.f)):=rfl
  rw[this,e8];field_simp;rfl
 have c:∑ y∈f6 cfg.f cfg.i,∑ a:Fin cfg.n->Z,(2:O)^(k+1)*a7 (X (c5 cfg.f (O0 cfg.f cfg.i) a)) y <=2^(k+1)*((R k:O)/2^k*2^n-(R k:O)/2^k*(cfg.r/2^k*2^n)):=by
  rw[mO]
  simp_rw [<- lV];refine lG ?_ (by positivity);refine (lY fun a _=>h a).trans (pr ?_);rw[mW,<- lV,f,mb,mv,m8,lX];push_cast;ring
 have e:((f6 cfg.f cfg.i).card:O)*(5*2^n) <=4*∑ y∈f6 cfg.f cfg.i,∑ a:Fin cfg.n->Z,(2:O)^(k+1)*a7 (X (c5 cfg.f (O0 cfg.f cfg.i) a)) y:=by
  rw[lV,<- lX,<- mb];exact lY fun y g=>gf j hc p g
 have m:(2:O)^(k+1)=2*2^k:=by rw[mx];ring
 have l:(0:O)<2^k:=by positivity
 have b:((f6 cfg.f cfg.i).card:O)*(5*2^n) <=8*R k*(1-cfg.r/2^k)*2^n:=by
  refine e.trans ((lG c (by norm_num)).trans (pr ?_));rw[m];field_simp;ring
 have s:((f6 cfg.f cfg.i).card:O)*5<=8*R k*(1-cfg.r/2^k):=by
  have:=(mul_le_mul_iff_of_pos_right d).mp (by linarith [b]:((f6 cfg.f cfg.i).card:O)*5*2^n<=8*R k*(1-cfg.r/2^k)*2^n)
  exact this
 linarith
lemma bk (hc:cfg.c=0):cfg.h=(O0 cfg.f cfg.i).card:=by
 have l:∀ a,a∉d2 cfg.A:=by
  intro a g;rw[r4.A,J9 cfg.derivSupp_nonempty] at g;obtain ⟨b,f,j⟩:=c7.mp g;exact B6 hc (Ne.symm f) j
 have c:∀ a,n5 cfg.A a=a:=fun a=>i6 (l a);have d:∀ a,g1 cfg.A a=1:=by
  intro a;unfold g1;split_ifs with h
  . rw[c a,lZ]
  . rfl
 have e:∀ x,t9 cfg.A x=x:=fun x=>funext fun a=>by simp only[t9,d a,c a,ml]
 have i:∀ x,j9 cfg.A x=1:=by
  intro x;unfold j9;have:(univ.filter fun b=>n5 cfg.A b≠b)=∅:=filter_eq_empty_iff.mpr fun b _=>by rw[c b];exact fun h=>h rfl
  rw[this,Finset.prod_empty]
 have k:cfg.P=E cfg.i (X cfg.f):=by
  funext x;simp only[r4.P,f8,e,i,mm,r4.deriv1]
 rw[r4.h,k,B1]
def lb (cfg:r4 k):Prop:=∀ {κ:Type} [fT κ] [dE κ] (g:(κ->Z)->Z) (j:κ),J1 cfg g j ->a2 (a3 (E j (X g)))=cfg.c -> (d2 cfg.d).card<=(d2 (a3 (E j (X g)))).card
lemma dI (k:ℕ):∃ cfg:r4 k,lb cfg:=by
 classical
 obtain ⟨cfg₀⟩:=fX k;let Q:ℕ->Prop:=fun m=>∃ (κ:Type) (_:fT κ) (_:dE κ) (g:(κ->Z)->Z) (j:κ),J1 cfg₀ g j /\a2 (a3 (E j (X g)))=cfg₀.c /\(d2 (a3 (E j (X g)))).card=m
 have l:∃ m,Q m:=⟨_,Fin cfg₀.n,WY,WY,cfg₀.f,cfg₀.i,gT cfg₀,rfl,rfl⟩
 obtain ⟨κ,_,_,g,j,a,hc,p⟩:=vw l;have hinfl:=a.infl_eq;have hrel:=a.card_rel_eq;let e:κ ≃ Fin (fc κ):=equivFin κ;let cfg:r4 k:= {
   n:=fc κ
   f:=comap e g
   i:=e j
   deg:=a.1.comap e
   card_rel:=(y8 e g).trans a.2.1
   irel:=mR.mpr ((Z9 e g j).mpr (mR.mp a.2.2.1))
   min_infl:=by
    intro κ' _ _ g' j' hg' hcard' hj';rw[C5,hinfl];exact cfg₀.min_infl g' j' hg' hcard' hj'
   min_relDeriv:=by
    intro κ' _ _ g' j' hg' hcard' hj' b;rw[C5,hinfl] at b;rw[l5,hrel];exact cfg₀.min_relDeriv g' j' hg' hcard' hj' b
   max_c:=by
    intro κ' _ _ g' j' hg' hcard' hj' b hle';rw[C5,hinfl] at b;rw[l5,hrel] at hle';rw[o2,hc];exact cfg₀.max_c g' j' hg' hcard' hj' b hle' }
 have c:e8 cfg.f cfg.i=e8 cfg₀.f cfg₀.i:=(C5 e g j).trans hinfl;have d:(c3 (E cfg.i (X cfg.f))).card =(c3 (E cfg₀.i (X cfg₀.f))).card:= (l5 e g j).trans hrel
 have h:cfg.c=cfg₀.c:=(o2 e g j).trans hc;refine ⟨cfg,?_⟩;intro κ' _ _ g' j' hopt' hc'';have q:(d2 cfg.d).card=vh l:=by
  rw[<- p];show (d2 (a3 (E (e j) (X (comap e g))))).card=_;rw[C4];exact Y3 e _
 rw[q];refine Nat.find_min' l ⟨κ',WY,WY,g',j',?_,hc''.trans h,rfl⟩;exact ⟨hopt'.1,hopt'.2.1,hopt'.2.2.1,hopt'.2.2.2.1.trans c.le,hopt'.2.2.2.2.trans d.le⟩
lemma bl (b:lb cfg) (d:J1 cfg g j) (e:a2 (a3 (E j (X g)))=cfg.c):(c3 (E j (X g)) \ d2 (a3 (E j (X g)))).card<=cfg.h:=by
 have hne:(a3 (E j (X g))).Nonempty:=by
  obtain ⟨x,c⟩:=(a5 g j).mp (mR.mp d.2.2.1);exact ⟨x,b4.mpr c⟩
 have p:=mP (bj hne);have n:=b g j d e;have m:=d.card_rel_eq;have l:(c3 cfg.deriv1).card <=(c3 cfg.deriv1 \ d2 cfg.A).card+(d2 cfg.A).card:=by
  calc (c3 cfg.deriv1).card<=(c3 cfg.deriv1 \ d2 cfg.A∪d2 cfg.A).card:= by
        refine lM fun y f=>?_;by_cases a:y∈d2 cfg.A
        . exact mX _ a
        . exact mU _ (lJ.mpr ⟨f,a⟩)
   _ <= _:=mD _ _
 have h:(d2 cfg.A).card=(d2 cfg.d).card:=by rw[r4.A,J9 cfg.derivSupp_nonempty]
 have k:(c3 cfg.deriv1 \ d2 cfg.A).card<=cfg.h:=by
  refine lM (z6 cfg.isFlat_Aset fun x c=>?_);by_contra hne';exact c (cfg.derivSupp_subset_Aset (b4.mpr hne'))
 have i:(c3 cfg.deriv1).card=(c3 (E cfg.i (X cfg.f))).card:=rfl;omega
end la
section Part
variable {κ:Type} [fT κ] [dE κ]
lemma fd {A:Y (κ->Z)} (e:k5 A) {x x':κ->Z} (d:x∈A) (h:∀ l∈d2 A,x' l=x l):x'∈A:=by
 rw[<- e.2,f3];intro p q b z c;by_cases a:p=q
 . subst a
   rw[lZ,lZ]
 . rw[h p (c7.mpr ⟨q,Ne.symm a,b⟩),h q (c7.mpr ⟨p,a,b.symm⟩)]
   exact b x d z c
lemma y2 {H:Y κ} {y:κ} (c:y∉H) (a x:κ->Z) (v:Z):a8 H a (lI x y v)=lI (a8 H a x) y v:=by
 funext l;by_cases b:l=y
 . subst b
   simp[a8,c]
 . simp[a8,lF b]
lemma Z5 (g:(κ->Z)->Z) {H:Y κ} {A:Y (κ->Z)} (k:k5 A) (e:d2 A⊆H) {y:κ} (d:y∉H) (b:∀ x∈A,E y (X g) x=0) {T:Y κ} (c:y∈T) {a:κ->Z} (i:a∈A):s5 g H T a=0:=by
 have j:E y (X (c5 g H a))=fun _=>0:=by
  funext z;have f:a8 H a z∈A:=fd k i fun l h=>O7 H a z l (e h);have:=b _ f;simp only[E,l3,y2 d] at this ⊢;exact this
 rw[s5,<- A0 y _ c,j,bn]
variable {f:(κ->Z)->Z} {c m:ℕ}
def aF (f:(κ->Z)->Z) (v0:Y κ) (y:κ):ℕ:=(univ.filter fun F:Y κ=>y∈F/\N (X f) F≠0).sup fun F=>(F \ v0).card
def x8 (P:b9 f c m) (y:κ):ℕ:=(univ.filter fun j=>∃ x∈P.A j,E y (X f) x≠0).card
lemma gU (f:(κ->Z)->Z) (v0:Y κ) {y:κ} (e:y∈M f):∃ F,y∈F/\N (X f) F≠0/\aF f v0 y=(F \ v0).card:=by
 set 𝓕:=univ.filter fun F:Y κ=>y∈F/\N (X f) F≠0 with h𝓕;have hne:𝓕.Nonempty:=by
  obtain ⟨F,a,c⟩:=(E5 f y).mp (mR.mp e);exact ⟨F,lE.mpr ⟨lK _,a,c⟩⟩
 obtain ⟨F,c,b⟩:=exists_max_image 𝓕 (fun F=>(F \ v0).card) hne;obtain ⟨-,a,d⟩:=lE.mp c;exact ⟨F,a,d,mr (Finset.sup_le fun v7 g=>b v7 g) (le_sup (f:=fun F=>(F \ v0).card) c)⟩
lemma iL {v0 F:Y κ} {y:κ} (a:y∈F) (b:N (X f) F≠0):(F \ v0).card<=aF f v0 y:=le_sup (f:=fun F=>(F \ v0).card) (lE.mpr ⟨lK _,a,b⟩)
lemma iy {v0:Y κ} {y:κ} (c:y∈M f) (b:y∉v0):1<=aF f v0 y:=by
 obtain ⟨F,a,d,-⟩:=gU f v0 c;exact (mj.mpr ⟨y,lJ.mpr ⟨a,b⟩⟩).trans_le (iL a d)
lemma bE (v0 C:Y κ) (j:∀ y∈C,y∉v0):∑ y∈C,e8 f y/(aF f v0 y:O)<=1:=by
 calc ∑ y∈C,e8 f y/(aF f v0 y:O) = ∑ y∈C,∑ F,(if y∈F then N (X f) F^2/(aF f v0 y:O) else 0):= by
       refine lH rfl fun y _=>?_;rw[r7,oH,my]
  _ = ∑ F,∑ y∈C,(if y∈F then N (X f) F^2/(aF f v0 y:O) else 0):=mO
  _ <= ∑ F,N (X f) F^2:=lY fun F _=>?_
  _ = 1:=N8 f
 rw[<- my];by_cases i:N (X f) F=0
 . rw[i]
   simp
 set Q:=C.filter fun y=>y∈F with k;have h:Q⊆F \ v0:=fun y e=>by
  obtain ⟨d,c⟩:=lE.mp e;exact lJ.mpr ⟨c,j y d⟩
 rcases Q.eq_empty_or_nonempty with g|b
 . rw[g,Finset.sum_empty]
   positivity
 have a:(0:O)<Q.card:=by exact_mod_cast mj.mpr b
 calc ∑ y∈Q,N (X f) F^2/(aF f v0 y:O) <= ∑ y∈Q,N (X f) F^2/(Q.card:O):= by
       refine lY fun y e=>?_;refine ni (mZ _) a ?_;exact_mod_cast (lM h).trans (iL (lE.mp e).2 i)
  _ = N (X f) F^2:= by
       rw[mb,lX];field_simp
lemma kg (P:b9 f c m) (j:Fin m):(P.A j).card*2^c=2^fc κ:=by
 have hne:(a3 (E (P.idx j) (X f))).Nonempty:=by
  obtain ⟨x,a⟩:=(a5 f (P.idx j)).mp (mR.mp (P.idx_rel j));exact ⟨x,b4.mpr a⟩
 have h:=g6 hne;rw[<- z2 hne,<- P.eq_hull j,P.eqCount_eq j] at h;exact h
lemma dg (P:b9 f c m) (j:Fin m):d2 (P.A j)⊆P.zS:=subset_biUnion_of_mem (fun j=>d2 (P.A j)) (lK j)
lemma jq (P:b9 f c m) {d:ℕ} (hdeg:G (X f) d) {y:κ} (r:y∈M f) (e:y∉P.zS):2^aF f P.zS y*2^c<=2^d*x8 P y:=by
 obtain ⟨F,l,i,n⟩:=gU f P.zS r;set T:=F \ P.zS with t;have k:y∈T:=lJ.mpr ⟨l,e⟩;have p:T.card<=d:= (lM mG).trans (not_lt.mp fun h=>i (hdeg F h))
 have b:N (s5 f P.zS T) (F∩P.zS)≠0:=by
  rw[t,bV];exact i
 obtain ⟨x₀,hx₀⟩:=g8 b;have z:=j8 (dZ f hdeg P.zS T) hx₀;set J:=univ.filter fun j=>∃ x∈P.A j,E y (X f) x≠0 with hJ;have g:(univ.filter fun x=>s5 f P.zS T x≠0)⊆J.biUnion P.A:=by
  intro x s;obtain ⟨j,q⟩:=P.cover x;refine mY.mpr ⟨j,lE.mpr ⟨lK _,?_⟩,q⟩;by_contra a;push Not at a;exact (lE.mp s).2 (Z5 f (P.flat j) (dg P j) e a k q)
 have A:=(lM g).trans card_biUnion_le;have w:(∑ j∈J,(P.A j).card)*2^c=x8 P y*2^fc κ:=by
  rw[nx,lH rfl fun j _=>kg P j,mb,nI];rfl
 have v:2^c*2^fc κ<=2^(d-T.card)*x8 P y*2^fc κ:=by
  calc 2^c*2^fc κ=2^fc κ*2^c:=mS _ _
   _ <= 2^(d-T.card)*(univ.filter fun x=>s5 f P.zS T x≠0).card*2^c:=vg _ z
   _ <= 2^(d-T.card)*(∑ j∈J,(P.A j).card)*2^c:=by gcongr
   _ = 2^(d-T.card)*x8 P y*2^fc κ:=by rw[mg,w,mg]
 have u:2^c<=2^(d-T.card)*x8 P y:=vv v (by positivity)
 rw[n]
 calc 2^T.card*2^c<=2^T.card*(2^(d-T.card)*x8 P y):=vj _ u
  _ = 2^d*x8 P y:=by rw[<- mg,<- mE,Nat.add_sub_cancel' p]
lemma dJ {H J:Y κ} (e:H⊆J) (a b x:κ->Z):a8 H a (a8 J b x)=a8 J (a8 H a b) x:=by
 funext l;by_cases c:l∈H
 . simp[a8,c,e c]
 . by_cases d:l∈J
   . simp[a8,c,d]
   . simp[a8,c,d]
lemma iz (H:Y κ) (W:(κ->Z)->O):∑ a,∑ b,W (a8 H a b)=2^fc κ*∑ a,W a:=by
 have d:∀ a b:κ->Z,a8 H (a8 H a b) (a8 H b a)=a:=fun a b=>by
  funext l;by_cases f:l∈H <;> simp[a8,f]
 have c:∀ a b:κ->Z,a8 H (a8 H b a) (a8 H a b)=b:=fun a b=>by
  funext l;by_cases f:l∈H <;> simp[a8,f]
 let e:(κ->Z) × (κ->Z) ≃ (κ->Z) × (κ->Z):= {
   toFun:=fun p=>(a8 H p.1 p.2,a8 H p.2 p.1)
   invFun:=fun p=>(a8 H p.1 p.2,a8 H p.2 p.1)
   left_inv:=fun p=>Prod.ext (d p.1 p.2) (c p.1 p.2)
   right_inv:=fun p=>Prod.ext (d p.1 p.2) (c p.1 p.2) }
 have h:∑ p:(κ->Z) × (κ->Z),W (a8 H p.1 p.2) =∑ p:(κ->Z) × (κ->Z),W p.1:=sum_equiv e _ _ fun p=>rfl
 rw[nO,nO] at h;simp only at h;rw[h,lV];refine lH rfl fun a _=>?_;rw[mb,mv,m8,lX];push_cast;ring
lemma S0 (f:(κ->Z)->Z) {H J:Y κ} (d:H⊆J) {y:κ} (c:y∉J):∑ a,a7 (X (c5 f H a)) y<=∑ a,a7 (X (c5 f J a)) y:=by
 have h:∀ a,a7 (X (c5 f H a)) y*2^fc κ <=∑ b,a7 (X (c5 f J (a8 H a b))) y:=by
  intro a;have g:∀ b,(fun x=>X (c5 f H a) (a8 J b x)) =X (c5 f J (a8 H a b)):=fun b=>by
   funext x;rw[l3,l3];simp only;rw[dJ d]
  have:=j6 (X (c5 f H a)) J c;simp only[g] at this;exact this
 have e:=lY fun a (_:a∈(univ:Y (κ->Z)))=>h a;rw[<- nx,iz H (fun z=>a7 (X (c5 f J z)) y),mS] at e;exact le_of_mul_le_mul_left e a9
lemma H1 (c:O) {v6:Y κ} (a:v6.Nonempty):N (fun _:κ->Z=>c) v6=0:=by
 have:(fun _:κ->Z=>c)=fun x=>c*U ∅ x:=funext fun x=>by rw[e5,mm]
 rw[this,g0,y7,lS,me];intro h;rw[<- h] at a;exact not_nonempty_empty a
lemma fe (c:O) (y:κ):a7 (fun _:κ->Z=>c) y=0:=by
 apply f5
 rintro ⟨v6,a,b⟩;exact b (H1 c ⟨y,a⟩)
lemma N7 {f:(κ->Z)->Z} {i:κ} {J:Y κ} (hJ:insert i (O0 f i)⊆J) {a:κ->Z} (d:E i (X f) a≠0) (x:κ->Z):X (c5 f J a) x=X f a:=by
 have c:i∈J:=hJ (md i _);have b:E i (X f) (a8 J a x)=E i (X f) a:=F3 f i (fun l e=>O7 J a x l (hJ (mh e)))
 have hne:E i (X f) (a8 J a x)≠0:=by
  rw[b];exact d
 rw[l3];simp only;rw[C1 f i _ hne,b,O7 J a x i c,C1 f i a d]
lemma S1 (f:(κ->Z)->Z) {k:ℕ} (hf:G (X f) (k+1)) {i:κ} {J:Y κ} (hJ:insert i (O0 f i)⊆J) {a₀:κ->Z} (ha₀:E i (X f) a₀≠0) (a:κ->Z):G (X (c5 f J a)) k:=by
 intro v6 h;by_cases g:k+1<v6.card
 . rw[l3,d6]
   refine mw fun S d=>?_;simp only[lE,lK,mf] at d;have:v6.card<=S.card:=by
    rw[<- d];exact lM mG
   rw[hf S (by omega),mn]
 . have c:v6.card=k+1:=by omega
   by_cases b:Disjoint v6 J
   . rw[s6 f hf J a c b]
     have e:=s6 f hf J a₀ c b;have hconst:X (c5 f J a₀)=fun _=>X f a₀:=funext (N7 hJ ha₀)
     rw[hconst,H1 _ (mj.mp (by omega))] at e;exact e.symm
   . rw[l3,d6]
     refine mw fun S d=>?_;exfalso;simp only[lE,lK,mf] at d;apply b;rw[<- d];exact oE
end Part
section Count
variable {k:ℕ} {cfg:r4 k} {κ:Type} [fT κ] [dE κ] {f:(κ->Z)->Z}
lemma kX (T:l0 k) (P:b9 f cfg.c (2^cfg.c)) (i:G (X f) (k+1)) (d:(M f).card=R (k+1)) (hinfl:∀ j,e8 f (P.idx j)=e8 cfg.f cfg.i) (hrel:∀ j,(c3 (E (P.idx j) (X f))).card =(c3 (E cfg.i (X cfg.f))).card):5*((R (k+1):O)+2 - ((univ.biUnion fun j=>c3 (E (P.idx j) (X f))) \ P.zS).card -
    3*2^cfg.c)<=8*R k*(1-cfg.r/2^cfg.s):=by
 set D:=(univ.biUnion fun j=>c3 (E (P.idx j) (X f))) \ P.zS;set J:=P.zS∪D∪univ.image P.idx;set v2:=M f \ J;have u:(0:O)<2^fc κ:=a9;have c:∀ l,(a3 (E (P.idx l) (X f))).Nonempty:=fun l =>
  let ⟨x,A⟩:=(a5 f (P.idx l)).mp (mR.mp (P.idx_rel l))
  ⟨x,b4.mpr A⟩
 have F:∀ l,a2 (a3 (E (P.idx l) (X f)))=cfg.c:=fun l=>by rw[<- z2 (c l),<- P.eq_hull l,P.eqCount_eq l]
 have b:∀ l,insert (P.idx l) (O0 f (P.idx l))⊆J:=fun l y p=>by
  rcases mc.mp p with rfl|p
  . exact mX _ (mem_image_of_mem _ (lK l))
  . rw[<- B1] at p
    exact if t:y∈P.zS then mU _ (mU _ t)
     else mU _ (mX _ (lJ.mpr ⟨mY.mpr ⟨l,lK _,p⟩,t⟩))
 have v:∀ y∈v2,5*(2:O)^fc κ <=4*∑ a:κ->Z,2^(k+1)*a7 (X (c5 f J a)) y:=fun y p=>by
  obtain ⟨e,g⟩:=lJ.mp p;obtain ⟨x,A⟩:=(a5 f y).mp (mR.mp e);obtain ⟨l,z⟩:=P.cover x;have Q:=fb T ⟨i,d,P.idx_rel l,(hinfl l).le,(hrel l).le⟩ (F l) (lJ.mpr ⟨e,fun h=>g (b l h)⟩) ⟨x,P.eq_hull l ▸ z,A⟩
  have h2:=S0 f ((subset_insert _ _).trans (b l)) g;rw[<- lV] at Q ⊢;linarith [lG h2 (by positivity:(0:O)<=2^(k+1))]
 set v6:=univ.biUnion fun l=>a3 (E (P.idx l) (X f));have l₀:Fin (2^cfg.c):=⟨0,by positivity⟩;obtain ⟨a₀,ha₀⟩:=c l₀;have B:∀ a:κ->Z,∑ y∈v2,a7 (X (c5 f J a)) y <=(R k:O)/2^k-(R k:O)/2^k*(if a∈v6 then 1 else 0):=fun a=>by
  by_cases K:a∈v6
  . rw[lR K,mm,sub_self];obtain ⟨l,-,H⟩:=mY.mp K
    exact pr (mw fun y _=>by rw[show X (c5 f J a)=fun _=>X f a from funext (N7 (b l) (b4.mp H)),fe])
  . rw[lS K,me,pc]
    exact (lU (nh _) fun _ _ _=>o0 _ _).trans (L3 _ (S1 f i (b l₀) (b4.mp ha₀) a))
 have m:(v6.card:O)=cfg.r/2^cfg.s*2^fc κ:=by
  rw[card_biUnion fun l _ l' _ hll'=>(P.pD l l' hll').mono (P.eq_hull l ▸ d0 _) (P.eq_hull l' ▸ d0 _)];push_cast;have q:∀ l:Fin (2^cfg.c),((a3 (E (P.idx l) (X f))).card:O)=e8 cfg.f cfg.i*2^fc κ:=fun l=>by have:=hinfl l;rw[e8] at this;field_simp at this ⊢;linarith
  rw[lH rfl fun l _=>q l,mb,mv,nZ,lX,r4.r,show (2:O)^k=2^cfg.c*2^cfg.s by rw[<- mE,cfg.cval_add_sval]]
  push_cast;field_simp
 have r:(v2.card:O)*(5*2^fc κ)<=4*∑ y∈v2,∑ a:κ->Z,2^(k+1)*a7 (X (c5 f J a)) y:=by rw[lV,<- lX,<- mb];exact lY v
 have s:∑ y∈v2,∑ a:κ->Z,(2:O)^(k+1)*a7 (X (c5 f J a)) y <=2^(k+1)*((R k:O)/2^k*2^fc κ - (R k:O)/2^k*v6.card):=by
  rw[mO];simp_rw [<- lV];refine lG ((lY fun a _=>B a).trans_eq ?_) (by positivity);rw[mW,<- lV,mb,mv,m8,lX,ow,nK,mb,lX,mm];push_cast;ring
 have C:(v2.card:O)*(5*2^fc κ)<=8*R k*(1-cfg.r/2^cfg.s)*2^fc κ:=r.trans ((lG s (by norm_num)).trans_eq (by rw[m,mx];field_simp;ring))
 have h5:=le_of_mul_le_mul_right (show (v2.card:O)*5*2^fc κ<=8*R k*(1-cfg.r/2^cfg.s)*2^fc κ by linarith) u;have w:(R (k+1):O)+2-D.card-3*2^cfg.c<=v2.card:=by
  have hZ:=P.card_Z_le;have V:J.card<=P.zS.card+D.card+2^cfg.c:=by
   have b2:=mD P.zS D;have b1:=mD (P.zS∪D) (univ.image P.idx);have W:(univ.image P.idx).card<=2^cfg.c:=oL.trans (by simp);change (P.zS∪D∪univ.image P.idx).card<=_;omega
  have L:(M f).card<=v2.card+J.card:=(lM fun y p=>if g:y∈J then mX _ g else mU _ (lJ.mpr ⟨p,g⟩)).trans (mD _ _)
  rw[d] at L;have Q:=vc (n:=cfg.c);have S:P.zS.card<=2*2^cfg.c-2:=by have:=P.card_Z_le;omega
  have h3:((R (k+1)+2:ℕ):O)<=((v2.card+D.card+3*2^cfg.c:ℕ):O):=by exact_mod_cast (by omega:R (k+1)+2<=v2.card+D.card+3*2^cfg.c)
  push_cast at h3;linarith
 linarith
lemma bm {g:(κ->Z)->Z} {d:ℕ} (b:G (X g) d) {a:κ} (c:a∈M g):(1/2:O)^d<=a7 (X g) a:=by
 rw[e9 ((b0 g a).mpr c)];exact nW (by norm_num) (by norm_num) (d8 b a)
lemma kC (L:l0 k) (P:b9 f cfg.c (2^cfg.c)) (b:G (X f) (k+1)) (c:(M f).card=R (k+1)) (hinfl:∀ j,e8 f (P.idx j)=e8 cfg.f cfg.i) (hrel:∀ j,(c3 (E (P.idx j) (X f))).card =(c3 (E cfg.i (X cfg.f))).card) (l:Fin (2^cfg.c)):(((f6 f (P.idx l)).filter fun y=>∃ x∈P.A l,E y (X f) x≠0).card:O) <=4*(2*R k*(1-cfg.r/2^k) - (R (k+1)-1-(c3 (E cfg.i (X cfg.f))).card)):=by
 set H:=insert (P.idx l) (O0 f (P.idx l));set v4:=(f6 f (P.idx l)).filter fun y=>∃ x∈P.A l,E y (X f) x≠0;set F:=(f6 f (P.idx l)).filter fun y=>¬ ∃ x∈P.A l,E y (X f) x≠0;have g:(0:O)<2^fc κ:=a9;have q:J1 cfg f (P.idx l):=⟨b,c,P.idx_rel l,(hinfl l).le,(hrel l).le⟩;obtain ⟨a₀,ha₀⟩:=(a5 f (P.idx l)).mp (mR.mp (P.idx_rel l));have z:a2 (a3 (E (P.idx l) (X f)))=cfg.c:=by rw[<- z2 ⟨a₀,b4.mpr ha₀⟩,<- P.eq_hull l,P.eqCount_eq l]
 have t:((f6 f (P.idx l)).card:O)=R (k+1)-1-(c3 (E cfg.i (X cfg.f))).card:=by
  have:=dN f (P.idx_rel l);rw[c,<- B1,hrel l] at this;linarith [show ((f6 f (P.idx l)).card:O)+(c3 (E cfg.i (X cfg.f))).card+1=R (k+1) by exact_mod_cast this]
 have n:∀ y∈f6 f (P.idx l),(2:O)^fc κ <=∑ a:κ->Z,2^(k+1)*a7 (X (c5 f H a)) y:=fun y e=>by
  have S:=(lT (bm b (lJ.mp e).1) g.le).trans (j6 (X f) H (lJ.mp e).2)
  rw[<- lV];have Q:=lG S (by positivity:(0:O)<=2^(k+1));rwa[<- mg,show (2:O)^(k+1)*(1/2)^(k+1)=1 by rw[<- oh];norm_num,ml] at Q
 have m:∀ y∈v4,5*(2:O)^fc κ <=4*∑ a:κ->Z,2^(k+1)*a7 (X (c5 f H a)) y:=fun y e=>by
  obtain ⟨d,x,v,J⟩:=lE.mp e;have D:=fb L q z d ⟨x,P.eq_hull l ▸ v,J⟩;have C:=S0 f (subset_insert (P.idx l) (O0 f (P.idx l))) (lJ.mp d).2;rw[<- lV] at D ⊢;linarith [lG C (by positivity:(0:O)<=2^(k+1))]
 have w:∀ a:κ->Z,∑ y∈f6 f (P.idx l),a7 (X (c5 f H a)) y <=(R k:O)/2^k-(R k:O)/2^k*(if E (P.idx l) (X f) a≠0 then 1 else 0):=fun a=>by
  by_cases A:E (P.idx l) (X f) a≠0
  . rw[lR A,mm,sub_self]
    exact pr (mw fun _ _=>by rw[show X (c5 f H a)=fun _=>X f a from funext (N7 nt A),fe])
  . rw[lS A,me,pc]
    exact (lU (nh _) fun _ _ _=>o0 _ _).trans (L3 _ (S1 f b nt ha₀ a))
 have u:∑ a:κ->Z,(if E (P.idx l) (X f) a≠0 then (1:O) else 0) =cfg.r/2^k*2^fc κ:=by
  rw[<- nC,r4.r,show (univ.filter fun a=>E (P.idx l) (X f) a≠0)=a3 (E (P.idx l) (X f)) from rfl,<- hinfl l,e8];field_simp
 have p:∑ y∈f6 f (P.idx l),∑ a:κ->Z,(2:O)^(k+1)*a7 (X (c5 f H a)) y <=2^(k+1)*((R k:O)/2^k*2^fc κ - (R k:O)/2^k*(cfg.r/2^k*2^fc κ)):=by
  rw[mO];simp_rw [<- lV];refine lG ((lY fun a _=>w a).trans_eq ?_) (by positivity);rw[mW,<- lV,u,mb,mv,m8,lX];push_cast;ring
 have r:(((f6 f (P.idx l)).card:O)+v4.card/4)*2^fc κ <=∑ y∈f6 f (P.idx l),∑ a:κ->Z,(2:O)^(k+1)*a7 (X (c5 f H a)) y:=by
  rw[<- nJ (f6 f (P.idx l)) (fun y=>∃ x∈P.A l,E y (X f) x≠0)];have D:=card_nsmul_le_sum v4 (fun y=>∑ a:κ->Z,(2:O)^(k+1)*a7 (X (c5 f H a)) y) (5/4*2^fc κ) fun y e=>by linarith [m y e]
  have C:=card_nsmul_le_sum F (fun y=>∑ a:κ->Z,(2:O)^(k+1)*a7 (X (c5 f H a)) y) (2^fc κ) fun y e=>n y (lE.mp e).1;rw[lX] at D C;have K:(v4.card:O)*2^fc κ+F.card*2^fc κ=(f6 f (P.idx l)).card*2^fc κ:=by rw[<- add_mul];congr 1;exact_mod_cast mQ (s:=f6 f (P.idx l)) (fun y=>∃ x∈P.A l,E y (X f) x≠0)
  linarith
 have B:(2:O)^k≠0:=by positivity
 have i:∑ y∈f6 f (P.idx l),∑ a:κ->Z,(2:O)^(k+1)*a7 (X (c5 f H a)) y <=2*(R k:O)*(1-cfg.r/2^k)*2^fc κ:=p.trans_eq (by rw[mx];field_simp [B])
 have h:=le_of_mul_le_mul_right (r.trans i) g;rw[t] at h;linarith
lemma kY (w:l0 k) (P:b9 f cfg.c (2^cfg.c)) (g:G (X f) (k+1)) (b:(M f).card=R (k+1)) (hinfl:∀ j,e8 f (P.idx j)=e8 cfg.f cfg.i) (hrel:∀ j,(c3 (E (P.idx j) (X f))).card =(c3 (E cfg.i (X cfg.f))).card) (i:∀ j,(c3 (E (P.idx j) (X f)) \
   d2 (a3 (E (P.idx j) (X f)))).card<=cfg.h):∑ y∈M f \ P.zS,(x8 P y:O) <=2^cfg.c*(cfg.h+1+4*(2*R k*(1-cfg.r/2^k) - (R (k+1)-1-2*cfg.c-cfg.h))):=by
 set C:=M f \ P.zS with H;have e:∑ y∈C,(x8 P y:O)=∑ l:Fin (2^cfg.c),((C.filter fun y=>∃ x∈P.A l,E y (X f) x≠0).card:O):=by
  simp only[x8,nC];exact mO
 rw[e];have c:∀ l:Fin (2^cfg.c),((C.filter fun y=>∃ x∈P.A l,E y (X f) x≠0).card:O) <=cfg.h+1+4*(2*R k*(1-cfg.r/2^k) - (R (k+1)-1-2*cfg.c-cfg.h)):=by
  intro l;have a:(a3 (E (P.idx l) (X f))).Nonempty:=by
   obtain ⟨x,v⟩:=(a5 f (P.idx l)).mp (mR.mp (P.idx_rel l));exact ⟨x,b4.mpr v⟩
  have s:a2 (a3 (E (P.idx l) (X f)))=cfg.c:=by rw[<- z2 a,<- P.eq_hull l,P.eqCount_eq l]
  have t:d2 (P.A l)=d2 (a3 (E (P.idx l) (X f))):=by rw[P.eq_hull l,J9 a]
  set K:=c3 (E (P.idx l) (X f)) \ d2 (a3 (E (P.idx l) (X f)))
   with D
  set v4:=(f6 f (P.idx l)).filter fun y=>∃ x∈P.A l,E y (X f) x≠0
   with F
  have n:(C.filter fun y=>∃ x∈P.A l,E y (X f) x≠0) ⊆
    insert (P.idx l) K∪v4:=by
   intro y u;obtain ⟨r,p⟩:=lE.mp u;obtain ⟨d,q⟩:=lJ.mp r;by_cases m:y∈insert (P.idx l) (O0 f (P.idx l))
   . refine mU _ ?_
     rcases mc.mp m with h|h
     . rw[h]
       exact md _ _
     . refine mh (lJ.mpr ⟨?_,fun hy'=>q ?_⟩)
       . rw[B1]
         exact h
       . rw[<- t] at hy'
         exact dg P l hy'
   . exact mX _ (lE.mpr ⟨lJ.mpr ⟨d,m⟩,p⟩)
  have V:=lM n;have T:=mD (insert (P.idx l) K) v4;have S:=op (P.idx l) K;have Q:K.card<=cfg.h:=i l;have L:=kC w P g b hinfl hrel l;have A:(c3 (E cfg.i (X cfg.f))).card<=2*cfg.c+cfg.h:=by
   have e1:K.card+(d2 (a3 (E (P.idx l) (X f)))).card =(c3 (E (P.idx l) (X f))).card:=mP (bj a)
   have B:=ix (a3 (E (P.idx l) (X f)));rw[s] at B;have W:=hrel l;omega
  have J:((C.filter fun y=>∃ x∈P.A l,E y (X f) x≠0).card:O) <=cfg.h+1+v4.card:=by
   have:(C.filter fun y=>∃ x∈P.A l,E y (X f) x≠0).card <=cfg.h+1+v4.card:=by
    omega
   exact_mod_cast this
  have z:((c3 (E cfg.i (X cfg.f))).card:O)<=2*cfg.c+cfg.h:=by exact_mod_cast A
  linarith
 calc ∑ l:Fin (2^cfg.c),((C.filter fun y=>∃ x∈P.A l,E y (X f) x≠0).card:O) <= ∑ _l:Fin (2^cfg.c),((cfg.h:O)+1+4*(2*R k * (1-cfg.r/2^k)-(R (k+1)-1-2*cfg.c-cfg.h))):=lY fun l _=>c l
  _ = 2^cfg.c*(cfg.h+1+4*(2*R k*(1-cfg.r/2^k) - (R (k+1)-1-2*cfg.c-cfg.h))):= by
       rw[mb,mv,nZ,lX];push_cast;ring
end Count
section Final
variable {κ:Type} [fT κ] [dE κ] {f:(κ->Z)->Z} {c m:ℕ}
def B2 (P:b9 f c m) (y:κ):Y (Fin m):=univ.filter fun j=>y∈c3 (E (P.idx j) (X f))
lemma ao (P:b9 f c m) (j:Fin m):((univ.biUnion fun l=>c3 (E (P.idx l) (X f))) \ P.zS).filter (fun y=>y∈c3 (E (P.idx j) (X f))) =c3 (E (P.idx j) (X f)) \ P.zS:=by
 ext y;simp only[lE,lJ,mY,lK,mf];constructor
 . rintro ⟨⟨-,a⟩,b⟩
   exact ⟨b,a⟩
 . rintro ⟨b,a⟩
   exact ⟨⟨⟨j,b⟩,a⟩,b⟩
lemma gg (P:b9 f c m):(((univ.biUnion fun j=>c3 (E (P.idx j) (X f))) \ P.zS).card:O) =∑ j,∑ y∈c3 (E (P.idx j) (X f)) \ P.zS,1/((B2 P y).card:O):=by
 set D:=(univ.biUnion fun j=>c3 (E (P.idx j) (X f))) \ P.zS with e;have g:∀ y∈D,∑ j∈B2 P y,1/((B2 P y).card:O)=1:=by
  intro y a;obtain ⟨j,-,d⟩:=mY.mp (lJ.mp a).1;have b:(0:O)<(B2 P y).card:=by exact_mod_cast mj.mpr ⟨j,lE.mpr ⟨lK _,d⟩⟩
  rw[mb,lX];field_simp
 calc (D.card:O)=∑ y∈D,(1:O):=by rw[mb,lX,mm]
  _ = ∑ y∈D,∑ j∈B2 P y,1/((B2 P y).card:O):=lH rfl fun y a=>(g y a).symm
  _ = ∑ y∈D,∑ j,if y∈c3 (E (P.idx j) (X f)) then
     1/((B2 P y).card:O) else 0:= by
    refine lH rfl fun y _=>?_;rw[B2,my]
  _ = ∑ j,∑ y∈D,if y∈c3 (E (P.idx j) (X f)) then
     1/((B2 P y).card:O) else 0:=mO
  _ = _:= by
       refine lH rfl fun j _=>?_;rw[<- my,e,ao]
lemma gi (P:b9 f c m):∑ y∈(univ.biUnion fun j=>c3 (E (P.idx j) (X f))) \ P.zS,(B2 P y).card =∑ j,(c3 (E (P.idx j) (X f)) \ P.zS).card:=by
 simp_rw [B2,nV];rw[mO];refine lH rfl fun j _=>?_;rw[<- nV,ao]
lemma kh (P:b9 f c m) (z:1<=m) (j:Fin m) (e:c3 (E (P.idx j) (X f)) \ P.zS⊆c3 (P.par j)):∑ y∈c3 (E (P.idx j) (X f)) \ P.zS,1/((B2 P y).card:O) <=(c3 (P.par j)).card-(1-1/(m:O))*P.G j:=by
 set Q:=c3 (E (P.idx j) (X f)) \ P.zS with v;have x:(1:O)<=m:=by exact_mod_cast z
 have a:=nJ Q (fun y=>y∈P.U) (fun y=>1/((B2 P y).card:O))
 have A:∀ y∈Q.filter (fun y=>y∈P.U),1/((B2 P y).card:O)=1/m:=by
  intro y k;have g:=(lE.mp k).2;have:B2 P y=univ:=by
   refine eq_univ_of_forall fun l=>lE.mpr ⟨lK _,?_⟩;exact (lE.mp g).2 l
  rw[this,mv,nZ]
 have s:∀ y∈Q.filter (fun y=>y∉P.U),1/((B2 P y).card:O)<=1:=by
  intro y k;have i:=(lE.mp k).1;have n:(1:O)<=(B2 P y).card:=by exact_mod_cast mj.mpr ⟨j,lE.mpr ⟨lK _,(lJ.mp i).1⟩⟩
  rw[oU (by linarith)];exact n
 have t:Q.filter (fun y=>y∉P.U)=Q \ P.U:=by
  ext y;simp[lE,lJ]
 have d:(Q \ P.U).card+P.G j=(c3 (P.par j)).card:=by
  rw[b9.G,<- v,add_comm];exact mP (mG.trans e)
 have b:(Q.filter (fun y=>y∈P.U)).card<=P.G j:=by
  rw[b9.G,<- v];refine lM fun y k=>?_;obtain ⟨i,g⟩:=lE.mp k;refine lJ.mpr ⟨e i,fun h=>(lJ.mp h).2 g⟩
 have q:((Q \ P.U).card:O)+P.G j=(c3 (P.par j)).card:=by exact_mod_cast d
 have p:((Q.filter (fun y=>y∈P.U)).card:O)<=P.G j:=by exact_mod_cast b
 have r:∑ y∈Q.filter (fun y=>y∈P.U),1/((B2 P y).card:O) =(Q.filter (fun y=>y∈P.U)).card*(1/m):=by
  rw[lH rfl A,mb,lX]
 have w:∑ y∈Q.filter (fun y=>y∉P.U),1/((B2 P y).card:O)<=(Q \ P.U).card:=by
  calc _<=∑ y∈Q.filter (fun y=>y∉P.U),(1:O):=lY s
   _ = _:=by rw[mb,lX,mm,t]
 have u:0<=1/(m:O):=by positivity
 rw[<- a,r];nlinarith
lemma P7 {m:ℕ} (c:1<=m) (v1 Rj Gj:Fin m->O) (h g:O) (e:∀ j,v1 j<=Rj j-(1-1/(m:O))*Gj j) (f:∀ j,Rj j<=h) (i:∀ j,g-2<=Gj j):∑ j,v1 j<=m*h-(m-1)*(g-2):=by
 have b:(1:O)<=m:=by exact_mod_cast c
 have a:(0:O)<=1-1/(m:O):=by
  rw[sub_nonneg,oU (by linarith)];exact b
 have d:∀ j,v1 j<=h-(1-1/(m:O))*(g-2):=by
  intro j;have:=lG (i j) a;linarith [e j,f j]
 calc ∑ j,v1 j<=∑ _j:Fin m,(h-(1-1/(m:O))*(g-2)):=lY fun j _=>d j
  _ = m*h-(m-1)*(g-2):= by
       rw[mb,mv,nZ,lX];field_simp
lemma lD {m:ℕ} (i:1<=m) (v1 Rj Gj:Fin m->O) (h g:O) (f:∀ j,v1 j<=Rj j-(1-1/(m:O))*Gj j) (n:∀ j,Rj j<=h) (p:∀ j,g-1<=Gj j\/(g-2<=Gj j/\Rj j+1<=h)):∑ j,v1 j<=m*h-(m-1)*(g-1):=by
 have c:(1:O)<=m:=by exact_mod_cast i
 have a:(0:O)<=1-1/(m:O):=by
  rw[sub_nonneg,oU (by linarith)];exact c
 have b:1-1/(m:O)<=1:=by
  have:(0:O)<=1/(m:O):=by positivity
  linarith
 have k:∀ j,v1 j<=h-(1-1/(m:O))*(g-1):=by
  intro j;rcases p j with e | ⟨d,l⟩
  . have:=lG e a
    linarith [f j,n j]
  . have:=lG d a
    linarith [f j]
 calc ∑ j,v1 j<=∑ _j:Fin m,(h-(1-1/(m:O))*(g-1)):=lY fun j _=>k j
  _ = m*h-(m-1)*(g-1):= by
       rw[mb,mv,nZ,lX];field_simp
lemma kD {k v5:ℕ} {r:O} (f:(3:O)*2^k-1<=v5) (c:3/2<=r) (b:(v5:O)*r<=(k+1)*2^k):4<=k:=by
 by_contra! e;have a:(0:O)<=v5:=vk v5;have d:((3:O)*2^k-1)*(3/2)<=(k+1)*2^k:=by nlinarith [lG c a]
 interval_cases k <;> norm_num at d
lemma kE {k g:ℕ} (d:4<=k) (e:((k:O)+3)^2<2^(g-1)):4<=g:=by
 by_contra! b;have a:(2:O)^(g-1)<=2^2:=pow_le_pow_right₀ (by norm_num) (by omega);have c:(4:O)<=k:=by exact_mod_cast d
 nlinarith
end Final
end Sec6
open Sec6
set_option maxHeartbeats 800000 in
lemma jr (k:ℕ) (z:l0 k):(∃ (h:ℕ) (r:O),3/2<=r/\(h:O)<=2*k*r /\(R (k+1):O)*r<=(k+1)*2^k /\5*((R (k+1):O)-h-1)<=8*R k*(1-r/2^k)) \/ (∃ (s c h g:ℕ) (r:O) (α:Type) (_:fT α) (_:dE α) (C D:Y α) (dd t:α->ℕ) (J:α->O),c+s=k/\2<=s/\1<=c /\3/2<=r/\r<=2^s/\(h:O)<=2*s*r /\(R (k+1):O)*r<=(k+1)*2^k /\(5<=k+1->((k:O)+3)^2<2^(g-1))/\(g:O)-2<=h /\D⊆C/\(R (k+1):O)-2*(2^c-1)<=C.card /\(∑ y∈C,J y/dd y<=1)/\(∀ y∈C,r<=2^k*J y) /\(∀ y∈C,1<=dd y)/\(∀ y∈C,(2:O)^dd y*2^c<=2^(k+1)*t y) /\(∑ y∈D,(t y:O)<=2^c*h) /\(∑ y∈C,(t y:O) <=2^c*(h+1+4*(2*R k*(1-r/2^k)-(R (k+1)-1-2*c-h)))) /\5*((R (k+1):O)+2-D.card-3*2^c)<=8*R k*(1-r/2^s) /\(D.card:O)<=2^c*h-(2^c-1)*(g-2) /\(s<=4->(D.card:O)<=2^c*h-(2^c-1)*(g-1))):=by
 obtain ⟨cfg,S⟩:=dI k;have m:=cfg.params z;by_cases hc:cfg.c=0
 . left
   have e2:cfg.s=k:=by have:=cfg.cval_add_sval;omega
   have q:(cfg.h:O)<=2*(k:O)*cfg.r:=by
    have L:=m.2.2.2.1;rwa[show (cfg.s:O)=k by exact_mod_cast e2] at L
   exact ⟨cfg.h,cfg.r,m.2.1,q,m.2.2.2.2,bk hc ▸ kT z hc⟩
 . right
   have h1:1<=cfg.c:=Nat.one_le_iff_ne_zero.mpr hc;obtain ⟨κ,_,_,f,P,lab,b,a,hinfl,hrel,hlab1,hlab2,hconst⟩:=lj cfg.deg cfg.card_rel cfg.irel
   change b9 f cfg.c (2^cfg.c) at P;have h8:=fun j=>lk cfg z P lab b a hinfl hrel hlab1 hlab2 hconst j;set C:=M f \ P.zS;set D:=(univ.biUnion fun j=>c3 (E (P.idx j) (X f))) \ P.zS with hD;have h9:∀ y∈C,y∉P.zS:=fun _ d=>(lJ.mp d).2;have h6:D⊆C:=fun y d=>by
    obtain ⟨b2,i⟩:=lJ.mp d;obtain ⟨j,-,hj⟩:=mY.mp b2;exact lJ.mpr ⟨eh (f:=f) ▸ bg _ _ hj,i⟩
   have u:1<=2^cfg.c:=vc;have v:(R (k+1):O)-2*(2^cfg.c-1)<=C.card:=by
    have W:(M f).card<=C.card+P.zS.card:=(lM fun y d=>if i:y∈P.zS then mX _ i
      else mU _ (lJ.mpr ⟨d,i⟩)).trans (mD _ _)
    rw[a] at W;have p1:(P.zS.card:O)<=2*((2:O)^cfg.c-1):=by
     have:(P.zS.card:O)<=((2*(2^cfg.c-1):ℕ):O):=by exact_mod_cast P.card_Z_le
     rw[Nat.cast_mul,va u] at this;push_cast at this;exact this
    linarith [show (R (k+1):O)<=C.card+P.zS.card by exact_mod_cast W]
   have e:∀ j,(a3 (E (P.idx j) (X f))).Nonempty:=fun j =>
    let ⟨x,K⟩:=(a5 f (P.idx j)).mp (mR.mp (P.idx_rel j))
    ⟨x,b4.mpr K⟩
   have p:∀ j,(c3 (E (P.idx j) (X f)) \
     d2 (a3 (E (P.idx j) (X f)))).card<=cfg.h:=fun j =>
    bl S ⟨b,a,P.idx_rel j,(hinfl j).le,(hrel j).le⟩ (by rw[<- z2 (e j),<- P.eq_hull j,P.eqCount_eq j])
   have h7:=kY z P b a hinfl hrel p;have h5:=kX z P b a hinfl hrel;set h₀:=⌊2*(cfg.s:O)*cfg.r⌋₊;have m2:(0:O)<=cfg.r:=by linarith [m.2.1]
   have hh₀le:(h₀:O)<=2*cfg.s*cfg.r:=Nat.floor_le (by positivity);have e1:(cfg.h:O)<=h₀:=vN.mpr (vD m.2.2.2.1);have F:∀ j,((c3 (P.par j)).card:O)<=h₀:=fun j=>vN.mpr (vD (h8 j).2.2);have T:((2^cfg.c:ℕ):O)=(2:O)^cfg.c:=by push_cast;ring
   have B:∀ j,(R1 (k+1):O)-2<=P.G j:=fun j=>by linarith [show (R1 (k+1):O)<=2+P.G j by exact_mod_cast (h8 j).1]
   have Q:∀ j,c3 (E (P.idx j) (X f)) \ P.zS⊆c3 (P.par j):=fun j y d=>by
    obtain ⟨b1,i⟩:=lJ.mp d;exact z6 (P.flat j) (fun x K=>by by_contra hne;exact K (by rw[P.eq_hull j];exact d0 _ (b4.mpr hne))) (lJ.mpr ⟨b1,fun h=>i (mY.mpr ⟨j,lK _,h⟩)⟩)
   have V:∀ j,(P.G j:O)<=(c3 (P.par j)).card:=fun j=>by exact_mod_cast lM (mG:c3 (P.par j) \ _⊆_)
   have n:=gg P;rw[<- hD] at n;have w:=fun j=>kh P u j (Q j);have h0:(R1 (k+1):O)-2<=h₀:=((B 0).trans (V 0)).trans (F 0);have h4:∑ y∈D,(x8 P y:O)<=2^cfg.c*h₀:=by
    have A:∀ y∈D,x8 P y<=(B2 P y).card:=fun y d=>lM fun l hl=>by
     obtain ⟨x,c0,K⟩:=(lE.mp hl).2;obtain ⟨j',-,hj'⟩:=mY.mp (lJ.mp d).1;obtain ⟨H,hyj'',hxj''⟩:=P.exists_of_deriv_ne_zero hconst K ⟨j',hj'⟩;have e3:l=H:=by by_contra hne;exact lL.mp (P.pD l H hne) c0 hxj''
     exact lE.mpr ⟨lK _,e3 ▸ hyj''⟩
    have W:∀ j,(c3 (E (P.idx j) (X f)) \ P.zS).card<=cfg.h:=fun j => (lM fun y d=>lJ.mpr ⟨(lJ.mp d).1,fun h => (lJ.mp d).2 (mY.mpr ⟨j,lK _,by rwa[P.eq_hull j,J9 (e j)]⟩)⟩).trans (p j)
    have h3:∑ y∈D,x8 P y<=2^cfg.c*cfg.h:=(lY A).trans <| by
      rw[gi];exact (lY fun j _=>W j).trans (by rw[mb,mv,nZ,nI])
    exact (show ∑ y∈D,(x8 P y:O)<=2^cfg.c*cfg.h by exact_mod_cast h3).trans (lG e1 (by positivity))
   have hl:(D.card:O)<=2^cfg.c*h₀ - (2^cfg.c-1)*(R1 (k+1)-2):=by
    rw[n,<- T];exact P7 u _ (fun j=>((c3 (P.par j)).card:O)) (fun j=>(P.G j:O)) _ _ w F B
   have hm:cfg.s<=4 ->(D.card:O)<=2^cfg.c*h₀ - (2^cfg.c-1)*(R1 (k+1)-1):=fun _=>by
    have e4:4<=k:=kD (v5:=R (k+1)) (r:=cfg.r) (by linarith [show (3:O)*2^k<=R (k+1)+1 by exact_mod_cast z.bad]) m.2.1 m.2.2.2.2
    have m3:(4:O)<=R1 (k+1):=by exact_mod_cast kE e4 (kO z (by omega))
    rw[n,<- T];refine lD u _ (fun j=>((c3 (P.par j)).card:O)) (fun j=>(P.G j:O)) _ _ w F fun j=>?_;by_cases hG:P.G j+2<=R1 (k+1)
    . right;refine ⟨B j,?_⟩
      have m1:=(h8 j).2.1 hG;have A:(c3 (P.par j)).card+1<=h₀:=vD (show (((c3 (P.par j)).card+1:ℕ):O)<=2*cfg.s*cfg.r by push_cast;nlinarith [m.2.1]);exact_mod_cast A
    . left;push Not at hG;linarith [show (R1 (k+1):O)<=P.G j+1 by exact_mod_cast (by omega:R1 (k+1)<=P.G j+1)]
   exact ⟨cfg.s,cfg.c,h₀,R1 (k+1),cfg.r,κ,WY,WY,C,D,aF f P.zS,x8 P,fun y=>e8 f y,cfg.cval_add_sval,m.1,h1,m.2.1,m.2.2.1,hh₀le,m.2.2.2.2,kO z,h0,h6,v,bE P.zS C h9,fun y d=>lG (cfg.min_infl f y b a (lJ.mp d).1) (by positivity),fun _ d=>iy (lJ.mp d).1 (lJ.mp d).2,fun _ d=>by exact_mod_cast jq P b (lJ.mp d).1 (lJ.mp d).2,h4,h7.trans (lG (by linarith) (by positivity)),h5,hl,hm⟩
end
section
lemma jP (k:ℕ):¬ l0 k:=by
 intro i;have A:1<=k:=i.one_le;have f:(R k:O)+2=3*2^(k-1):=by exact_mod_cast i.formula k A nE
 have B:(3:O)*2^k-1<=R (k+1):=by
  have h:(3:O)*2^k<=(R (k+1):O)+1:=by exact_mod_cast i.bad
  linarith
 rcases jr k i with
  ⟨h,r,l,m,a,v⟩ |
  ⟨s,c,h,g,r,α,_,_,C,D,dd,t,inf,u,F,hc,l,j,m,a,z,n,x,J,d,b,q,p,w,y,e,H,hD'⟩
 . exact gy k h (R (k+1)) (R k) r A f B l m a v
 . exact iX k s c h g (R (k+1)) (R k) r u F hc f B l j m a z n
    C D x dd t inf J d b q p w y e H hD'
end
section
lemma lq:R 1=1:=by
 apply mr
 . exact gm fun n f hf=>by simpa using V8 f hf
 . exact gn nE
lemma r2:∀ d:ℕ,1<=d->R d+2=3*2^(d-1):=by
 intro d;induction d using vi with
 | _ d ih =>
  intro h;obtain ⟨k,rfl⟩:∃ k,d=k+1:=⟨d-1,by omega⟩;rcases vl k with rfl|a
  . simp[lq]
  have f:R k+2=3*2^(k-1):=ih k (by omega) a;have e:=iB a;have c:2^k=2*2^(k-1):=by
   rw[<- pow_succ'];congr 1;omega
  by_contra hne;apply jP k;refine ⟨a,fun j b g=>ih j (by omega) b,?_⟩;simp only[vm] at hne ⊢;omega
end
end
namespace OMA_MRV_Bridge
open OMA.S_relevant_variables_bounded_degree_boolean_functions Finset MvPolynomial
abbrev xP:=@MvPolynomial.X
def q0 (b:Bool):Z:=if b then 1 else -1
def q1 (u:Z):Bool:=decide (u=1)
lemma q2 (b:Bool):q1 (q0 b)=b:=by cases b <;> decide
lemma q3 (u:Z):q0 (q1 u)=u:=by rcases Int.units_eq_one_or u with rfl|rfl <;> decide
lemma q4 (u:Z):q1 (-u)=!(q1 u):=by rcases Int.units_eq_one_or u with rfl|rfl <;> decide
lemma q5 {n:ℕ} (u:Fin n->Z) (i:Fin n):toPoint (fun j=>q1 (u j)) i=(1+sG (u i))/2:=by
 rcases Int.units_eq_one_or (u i) with h | h <;> simp[toPoint,q1,sG,h]
lemma q6 (b:Bool):sG (q0 b)=2*(if b then (1:O) else 0)-1:=by cases b <;> simp[q0,sG] <;> norm_num
def Q5 {n:ℕ} (f:(Fin n->Bool)->Bool):(Fin n->Z)->Z:=fun u=>q0 (f fun i=>q1 (u i))
def Q6 {n:ℕ} (g:(Fin n->Z)->Z):(Fin n->Bool)->Bool:=fun x=>q1 (g fun i=>q0 (x i))
lemma q7 {n:ℕ} (g:(Fin n->Z)->Z):Q5 (Q6 g)=g:=funext fun _=>by simp[Q5,Q6,q3]
lemma q8 {n:ℕ} (f:(Fin n->Bool)->Bool):relevantVars f=M (Q5 f):=by
 ext i;simp only[relevantVars,mem_filter,mem_univ,true_and,mR,iR,Q5];refine ⟨fun ⟨x,hx⟩=>⟨fun j=>q0 (x j),fun h=>hx ?_⟩,fun ⟨u,hu⟩=>⟨fun j=>q1 (u j),fun h=>hu ?_⟩⟩
 . have h1:=congrArg q1 h;simp only[q2] at h1
   rwa[show (fun j=>q1 (Function.update (fun k=>q0 (x k)) i (-q0 (x i)) j))=Function.update x i (!(x i))
    from funext fun j=>by by_cases hij:j=i <;> [subst hij;simp[Function.update_of_ne hij,q2]];simp[q4,q2]] at h1
 . rw[show (fun j=>q1 (Function.update u i (-u i) j))=Function.update (fun k=>q1 (u k)) i (!(q1 (u i)))
    from funext fun j=>by by_cases hij:j=i <;> [subst hij;simp[Function.update_of_ne hij]];simp[q4],h]
lemma q9 {n d:ℕ} {f:(Fin n->Bool)->Bool} (hf:DegreeAtMost f d):G (X (Q5 f)) d:=by
 obtain ⟨p,_,hpdeg,hpeval⟩:=hf;have hterm:∀ m∈p.support,G (fun u:Fin n->Z=>p.coeff m*∏ i∈m.support,toPoint (fun j=>q1 (u j)) i^m i) d:=fun m hm =>
  have hdep:G (fun u:Fin n->Z=>p.coeff m*∏ i∈m.support,toPoint (fun j=>q1 (u j)) i^m i) m.support.card:=by
   exact fun T hT=>d1 (fun x y hxy=>by congr 1;exact prod_congr rfl fun i hi=>by rw[q5,q5,hxy i hi]) fun hsub=>absurd (card_le_card hsub) (not_le.mpr hT)
  hdep.mono (by
   have h1:m.support.card<=m.sum fun _ e=>e:=by rw[Finsupp.sum,Finset.card_eq_sum_ones];exact sum_le_sum fun i hi=>by have:=Finsupp.mem_support_iff.mp hi;omega
   have h2:m.sum (fun _ e=>e)<=p.totalDegree:=Finset.le_sup (f:=fun s:Fin n →₀ ℕ=>s.sum fun _ e=>e) hm;omega)
 have hsum:G (fun u:Fin n->Z=>eval (toPoint (fun j=>q1 (u j))) p) d :=
  (G.sum hterm).congr fun u=>by rw[eval_eq]
 exact ((hsum.const_mul 2).add (dC (-1) d)).congr fun u=>by rw[hpeval];simp only[_root_.X,Q5,q6];ring
lemma Q4 {n:ℕ} (T:Finset (Fin n)):(∀ m∈(∏ i∈T,(C (2:O)*xP i-C 1)).support,(∀ j,m j<=1)/\∀ j,m j≠0->j∈T) /\
  (∏ i∈T,(C (2:O)*xP i-C 1)).totalDegree<=T.card:=by
 classical
 induction T using Finset.induction with
 | empty =>
  simp only[Finset.prod_empty,Finset.card_empty,totalDegree_one,le_refl,and_true];intro m hm;rw[show (1:MvPolynomial (Fin n) O)=C 1 from rfl,support_C] at hm;split_ifs at hm <;> [simp at hm; (rw[mem_singleton.mp hm];simp)]
 | @insert a s ha ih =>
  rw[prod_insert ha,card_insert_of_notMem ha];set r:=∏ i∈s,(C (2:O)*xP i-C 1);refine ⟨fun m hm=>?_,(totalDegree_mul _ _).trans (by
   have h1:(C (2:O)*xP a-C 1).totalDegree<=1:=(totalDegree_sub _ _).trans (max_le
    ((totalDegree_mul _ _).trans (by simp[totalDegree_C,totalDegree_X])) (by simp))
   omega)⟩
  rw[show (C (2:O)*xP a-C 1)*r=C (2:O)*(xP a*r)-r by simp[sub_mul,mul_assoc]] at hm;rcases mem_union.mp (support_sub _ _ _ hm) with hm1 | hm2
  . have hs:m∈(MvPolynomial.X a*r).support:=mem_support_iff.mpr (right_ne_zero_of_mul (by rwa[mem_support_iff,coeff_C_mul] at hm1))
    rw[MvPolynomial.X,mem_support_iff,coeff_monomial_mul'] at hs;split_ifs at hs with hle
    . obtain ⟨hle1,hmem⟩:=ih.1 _ (mem_support_iff.mpr (by simpa using hs))
      have hma0:m a-1=0:=by by_contra hne;exact ha (hmem a (by simpa[Finsupp.tsub_apply] using hne))
      exact ⟨fun j=>by
       by_cases hja:j=a
       . subst hja
         have:1<=m j:=by simpa using hle j
         omega
       . simpa[Finsupp.tsub_apply,Finsupp.single_eq_of_ne hja] using hle1 j,
       fun j hj=>by
       by_cases hja:j=a
       . subst hja;exact mem_insert_self j s
       . exact mem_insert_of_mem (hmem j (by simpa[Finsupp.tsub_apply,Finsupp.single_eq_of_ne hja] using hj))⟩
    . exact absurd rfl hs
  . obtain ⟨hle1,hmem⟩:=ih.1 m hm2;exact ⟨hle1,fun j hj=>mem_insert_of_mem (hmem j hj)⟩
lemma Q0 {n d:ℕ} {g:(Fin n->Z)->Z} (hg:G (X g) d):DegreeAtMost (Q6 g) d:=by
 classical
 let Sd:Finset (Finset (Fin n)):=univ.filter fun T=>T.card<=d;have hC:∀ c:O,C c∈restrictDegree (Fin n) O 1:=fun c=>by
  rw[mem_restrictDegree];intro m hm _;rw[support_C] at hm;split_ifs at hm <;> [simp at hm; (rw[mem_singleton.mp hm];simp)]
 have hmulC:∀ (c:O) (r:MvPolynomial (Fin n) O),r∈restrictDegree (Fin n) O 1->C c*r∈restrictDegree (Fin n) O 1:=fun c r hr=>by
  rw[mem_restrictDegree] at hr ⊢;intro m hm i;exact hr m (mem_support_iff.mpr (right_ne_zero_of_mul (by rwa[mem_support_iff,coeff_C_mul] at hm))) i
 refine ⟨C (1/2:O)+C (1/2:O)*∑ T∈Sd,C (N (X g) T)*∏ i∈T,(C (2:O)*xP i-C 1),
  Submodule.add_mem _ (hC _) (hmulC _ _ (Submodule.sum_mem _ fun T _=>hmulC _ _ (by rw[mem_restrictDegree];exact fun m hm i=>(Q4 T).1 m hm |>.1 i))),
  (totalDegree_add _ _).trans (max_le (by simp[totalDegree_C]) ((totalDegree_mul _ _).trans (by
   rw[totalDegree_C,zero_add];exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun T hT =>
    (totalDegree_mul _ _).trans (by rw[totalDegree_C,zero_add];exact (Q4 T).2.trans (mem_filter.mp hT).2))))),
  fun x=>by
   have hp:∀ T:Finset (Fin n),eval (toPoint x) (∏ i∈T,(C (2:O)*xP i-C 1))=U T (fun i=>q0 (x i)):=fun T=>by rw[map_prod];exact prod_congr rfl fun i _=>by simp[toPoint,q6]
   have hs:∑ T∈Sd,N (X g) T*U T (fun i=>q0 (x i))=X g (fun i=>q0 (x i)):=by
    rw[fE (X g) (fun i=>q0 (x i))];exact sum_subset (filter_subset _ _) fun T _ hT=>by rw[hg T (by simp only[Sd,mem_filter,mem_univ,true_and,not_le] at hT;exact hT),zero_mul]
   simp only[map_add,map_mul,map_sum,eval_C,hp,hs];have hb:(if Q6 g x then (1:O) else 0)=(1+X g (fun i=>q0 (x i)))/2:=by simp only[Q6,_root_.X];rcases Int.units_eq_one_or (g fun i=>q0 (x i)) with h | h <;> simp[q1,sG,h] <;> norm_num
   rw[hb];ring⟩
lemma Q1 {d:ℕ} (hd:1<=d):d<=3*2^(d-1)-2:=by
 induction d with | zero=>omega | succ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  . norm_num
  . have:=ih hk;have:2^k=2*2^(k-1):=by rw[<- pow_succ',Nat.sub_add_cancel hk]
    simp only[Nat.add_sub_cancel];omega
lemma Q2 (d:ℕ) (hd:1<=d):OMA.S_relevant_variables_bounded_degree_boolean_functions.maxRelevant d=((3*2^(d-1)-2:ℕ):ℕ∞):=by
 have hRd:R d=3*2^(d-1)-2:=by have:=r2 d hd;omega
 refine le_antisymm (iSup₂_le fun _ _=>iSup₂_le fun f hf=>by exact_mod_cast (by rw[q8,<- hRd];exact cR (Q5 f) (q9 hf):(relevantVars f).card<=3*2^(d-1)-2)) ?_
 obtain ⟨n₀,g,hdeg,hcard⟩:=eX d;have h1:(M g).card<=n₀:=by simpa using card_le_univ (M g)
 have hle1:(((relevantVars (Q6 g)).card:ℕ∞))<=maxRelevantOn d n₀:=le_iSup₂_of_le (Q6 g) (Q0 hdeg) le_rfl;rw[q8,q7,hcard,hRd] at hle1;exact hle1.trans (le_iSup₂_of_le n₀ (by have:=Q1 hd;omega) le_rfl)
lemma Q3:C44=3/2:=by
 refine le_antisymm (iSup₂_le fun d hd=>?_) (le_of_forall_lt fun a ha=>?_)
 . rw[Q2 d hd]
   have hpow:(2:ENNReal)^d=2*2^(d-1):=by rw[<- pow_succ',Nat.sub_add_cancel hd]
   have hne0:(2:ENNReal)^(d-1)≠0:=by positivity
   have hneT:(2:ENNReal)^(d-1)≠⊤:=ENNReal.pow_ne_top (by norm_num)
   calc (((3*2^(d-1)-2:ℕ):ℕ∞):ENNReal)/2^d
    =((3*2^(d-1)-2:ℕ):ENNReal)/(2*2^(d-1)):=by rw[hpow];rfl
    _<=(3*(2:ENNReal)^(d-1))/(2*2^(d-1)):=by gcongr;exact_mod_cast Nat.sub_le (3*2^(d-1)) 2
    _=3/2:=ENNReal.mul_div_mul_right 3 2 hne0 hneT
 . have haT:a≠⊤:=ne_top_of_lt (lt_trans ha (ENNReal.div_lt_top (by norm_num) (by norm_num)))
   have hsn0:(3/2:ENNReal)-a≠0:=(tsub_pos_of_lt ha).ne';have hsnT:(3/2:ENNReal)-a≠⊤:=ne_top_of_le_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) tsub_le_self;obtain ⟨k,hk⟩:=ENNReal.exists_nat_gt (ENNReal.div_ne_top (by norm_num:(2:ENNReal)≠⊤) hsn0);set d:=k+1;have hd:1<=d:=Nat.succ_le_succ (Nat.zero_le k);have h2n0:(2:ENNReal)^d≠0:=by positivity
   have h2nT:(2:ENNReal)^d≠⊤:=ENNReal.pow_ne_top (by norm_num);have hp:(2:ENNReal)/((3/2:ENNReal)-a)<(2:ENNReal)^d:=hk.trans_le (by exact_mod_cast (by have:=Nat.lt_two_pow_self (n:=d);omega:k<=2^d));have hlt2:(2:ENNReal)/2^d<(3/2:ENNReal)-a:=by
    rw[ENNReal.div_lt_iff (Or.inl h2n0) (Or.inl h2nT)];rw[ENNReal.div_lt_iff (Or.inl hsn0) (Or.inl hsnT)] at hp;rwa[mul_comm]
   have hge:2<=3*2^(d-1):=by have:=Nat.one_le_two_pow (n:=d-1);omega
   have hsc:((3*2^(d-1)-2:ℕ):ENNReal)=(3*(2:ENNReal)^(d-1))-2:=by rw[ENNReal.eq_sub_of_add_eq (by norm_num) (by exact_mod_cast Nat.sub_add_cancel hge:((3*2^(d-1)-2:ℕ):ENNReal)+2=(3*2^(d-1):ℕ))];push_cast;rfl
   have hterm:((3*2^(d-1)-2:ℕ):ENNReal)/2^d=(3/2:ENNReal)-2/2^d:=by
    rw[hsc,ENNReal.sub_div fun _ _=>h2n0];congr 1;rw[show (2:ENNReal)^d=2*2^(d-1) by rw[<- pow_succ',Nat.sub_add_cancel hd]];exact ENNReal.mul_div_mul_right 3 2 (by positivity) (ENNReal.pow_ne_top (by norm_num))
   refine (show a<((3*2^(d-1)-2:ℕ):ENNReal)/2^d by rw[hterm,lt_tsub_iff_right];have:=ENNReal.add_lt_add_left haT hlt2;rwa[add_tsub_cancel_of_le ha.le] at this).trans_le ?_;refine le_trans ?_ (le_iSup₂ (f:=fun d (_:1<=d)=>(OMA.S_relevant_variables_bounded_degree_boolean_functions.maxRelevant d:ENNReal)/2^d) d hd);rw[Q2 d hd];push_cast;rfl
end OMA_MRV_Bridge
end
theorem OMA.solution : type_of% @OMA.S_relevant_variables_bounded_degree_boolean_functions.main := ⟨OMA_MRV_Bridge.Q2, OMA_MRV_Bridge.Q3⟩
