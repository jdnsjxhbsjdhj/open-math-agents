import OMAStatements.S_mo_291250
/- The answer is no for n = 18. M e = {Re (c^7 conj(a)^e b) > 0 or 4|b|^2 < |a|^2 or 4|a|^2 < |b|^2} in C^3 = R^6 is open,
semialgebraic and homotopy equivalent to the lens space L(7;1,e). L(7;1,1) and L(7;1,2) are homotopy equivalent, so M 1 x R^12 and
M 2 x R^12 are diffeomorphic. A Nash diffeomorphism would give a common semialgebraic triangulation of both one-point
compactifications, hence equal Reidemeister torsions of the twisted chain complexes, but these differ.
Each long proof runs as one aesop rule, which keeps memory low; names are short to fit the size limit.
Section Z0.SA (triangulation of compact semialgebraic sets) is ported from AxiomMath/MMP, commit 53e5ba1a, Apache License 2.0. -/
noncomputable section
section
open MvPolynomial
namespace OMA.Z0.SA
variable {σ τ R:Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
inductive IsSemialgebraic:Set (σ->R)->Prop
 | pos (p:MvPolynomial σ R):IsSemialgebraic {x | 0<eval x p}
 | compl {s:Set (σ->R)}:IsSemialgebraic s->IsSemialgebraic sᶜ
 | inter {s t:Set (σ->R)}:IsSemialgebraic s->IsSemialgebraic t->IsSemialgebraic (s∩t)
namespace IsSemialgebraic
lemma univ:IsSemialgebraic (Set.univ:Set (σ->R)):=by
 aesop(add norm-200(by
  simpa using IsSemialgebraic.pos (σ:=σ) (C 1:MvPolynomial σ R)))
lemma empty:IsSemialgebraic (∅:Set (σ->R)):=by simpa using (univ (σ:=σ) (R:=R)).compl
lemma union {s t:Set (σ->R)}(hs:IsSemialgebraic s)(ht:IsSemialgebraic t):IsSemialgebraic (s∪t):=by
 aesop(add norm-200(by
  have:=(hs.compl.inter ht.compl).compl
  rwa [<-Set.compl_union,compl_compl]at this))
lemma diff {s t:Set (σ->R)}(hs:IsSemialgebraic s)(ht:IsSemialgebraic t):IsSemialgebraic (s \ t):=hs.inter ht.compl
lemma compl_iff {s:Set (σ->R)}:IsSemialgebraic sᶜ↔IsSemialgebraic s:=⟨fun h=>by simpa using h.compl,compl⟩
lemma iInter {ι:Type*}[Finite ι]{s:ι->Set (σ->R)}(hs:∀i,IsSemialgebraic (s i)):IsSemialgebraic (⋂ i,s i):=by
 aesop(add norm-200(by
  classical
  have key:∀t:Finset ι,IsSemialgebraic (⋂ i∈t,s i):=by
   intro t
   induction t using Finset.induction_on with
   | empty=>simpa using (univ (σ:=σ) (R:=R))
   | insert a t _ ih=>
    rw[Finset.set_biInter_insert]
    exact(hs a).inter ih
  haveI:=Fintype.ofFinite ι
  simpa using key Finset.univ))
lemma iUnion {ι:Type*}[Finite ι]{s:ι->Set (σ->R)}(hs:∀i,IsSemialgebraic (s i)):IsSemialgebraic (⋃ i,s i):=by
 aesop(add norm-200(by
  rw[<-compl_iff,Set.compl_iUnion]
  exact iInter fun i=>(hs i).compl))
lemma biUnion {ι:Type*}{t:Set ι}(ht:t.Finite){s:ι->Set (σ->R)}(hs:∀i∈t,IsSemialgebraic (s i)):IsSemialgebraic (⋃ i∈t,s i):=by
 aesop(add norm-200(by
  haveI:=ht.to_subtype
  rw[Set.biUnion_eq_iUnion]
  exact iUnion fun i=>hs i i.2))
lemma nonpos (p:MvPolynomial σ R):IsSemialgebraic {x:σ->R | eval x p<=0}:=by
 aesop(add norm-200(by
  simpa[Set.compl_setOf,not_lt]using (IsSemialgebraic.pos p).compl))
lemma lt (p q:MvPolynomial σ R):IsSemialgebraic {x:σ->R | eval x p<eval x q}:=by simpa[sub_pos]using IsSemialgebraic.pos (q-p)
lemma le (p q:MvPolynomial σ R):IsSemialgebraic {x:σ->R | eval x p<=eval x q}:=by simpa[sub_nonpos]using nonpos (p-q)
lemma zero (p:MvPolynomial σ R):IsSemialgebraic {x:σ->R | eval x p=0}:=by
 aesop(add norm-200(by
  have h:=(nonpos p).inter (nonpos (-p))
  convert h using 1
  ext x
  simp only[Set.mem_setOf_eq,Set.mem_inter_iff,map_neg,neg_nonpos]
  exact⟨fun h=>⟨h.le,h.ge⟩,fun h=>le_antisymm h.1 h.2⟩))
lemma ne_zero (p:MvPolynomial σ R):IsSemialgebraic {x:σ->R | eval x p≠0}:=by simpa[Set.compl_setOf]using (zero p).compl
lemma sign_eq (p:MvPolynomial σ R)(s:SignType):IsSemialgebraic {x:σ->R | SignType.sign (eval x p)=s}:=by
 aesop(add norm-200(by
  rcases s with _ | _ | _
  ·simpa[sign_eq_zero_iff]using zero p
  ·simpa[sign_eq_neg_one_iff,neg_pos]using IsSemialgebraic.pos (-p)
  ·simpa[sign_eq_one_iff]using IsSemialgebraic.pos p))
omit [LinearOrder R] [IsStrictOrderedRing R] in
abbrev Xt (φ:τ->MvPolynomial σ R)(x:σ->R):τ->R:=fun i=>eval x (φ i)
omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma jv (φ:τ->MvPolynomial σ R)(x:σ->R)(p:MvPolynomial τ R):eval (Xt φ x) p=eval x (bind₁ φ p):=by
 aesop(add norm-200(by
  induction p using MvPolynomial.induction_on with
  | C c=>simp
  | add f g hf hg=>simp[hf,hg]
  | mul_X f i hf=>
   simp only[map_mul,eval_X,hf]
   exact congrArg (_*·) (congrArg (eval x) (aeval_X φ i)).symm))
lemma V6 (φ:τ->MvPolynomial σ R){s:Set (τ->R)}(hs:IsSemialgebraic s):IsSemialgebraic (Xt φ ⁻¹' s):=by
 aesop(add norm-200(by
  induction hs with
  | pos p=>
   have:Xt φ ⁻¹' {y | 0<eval y p}={x | 0<eval x (bind₁ φ p)}:=by ext x; simp[jv]
   rw[this]; exact .pos _
  | compl _ ih=>exact ih.compl
  | inter _ _ ih₁ ih₂=>exact ih₁.inter ih₂))
lemma preimage_comp (e:τ->σ){s:Set (τ->R)}(hs:IsSemialgebraic s):IsSemialgebraic ((fun x:σ->R=>x∘e) ⁻¹' s):=by
 aesop(add norm-200(by
  have:=V6 (fun i=>(X (e i):MvPolynomial σ R)) hs
  convert this using 2
  ext x i
  simp))
end IsSemialgebraic
lemma jw {ι:Type*}[Finite ι](f:ι->MvPolynomial σ R):IsSemialgebraic {x:σ->R | ∀j,eval x (f j)=0}:=by
 aesop(add norm-200(by
  simp only[Set.setOf_forall]
  exact IsSemialgebraic.iInter fun j=>IsSemialgebraic.zero (f j)))
end OMA.Z0.SA
end
section
open Polynomial Set Filter
namespace OMA.Z0.SA
lemma jx {c u v:ℝ}(hu:c<u)(hv:c<v):∃θ:ℝ ≃o ℝ,(∀ x≤c,θ x=x)/\θ u=v:=by
 aesop(add norm-200(by
  set k:=(v-c)/(u-c)with hk
  have jy:0<k:=div_pos (sub_pos.2 hv) (sub_pos.2 hu)
  let F:ℝ->ℝ:=fun x=>if x<=c then x else c+k*(x-c)
  have hF:StrictMono F:=by
   intro x y Zc
   simp only[F]
   split_ifs with h1 h2 h2
   ·exact Zc
   ·nlinarith
   ·exact absurd (h2.trans' Zc.le) h1
   ·nlinarith
  have QC:Function.Surjective F:=by
   intro y
   by_cases hy:y<=c
   ·exact⟨y,by simp[F,hy]⟩
   ·refine⟨c+(y-c)/k,?_⟩
    have:¬c+(y-c)/k<=c:=by
     have:0<(y-c)/k:=div_pos (by linarith) jy
     linarith
    simp only[F,this,↓reduceIte]
    field_simp
    ring
  refine⟨hF.orderIsoOfSurjective F QC,fun x hx=>by simp[F,hx],?_⟩
  simp only[StrictMono.coe_orderIsoOfSurjective,F,not_le.2 hu,↓reduceIte,hk]
  field_simp [(sub_pos.2 hu).ne']
  ring))
lemma jz {A:Finset ℝ}{χ:ℝ->ℝ}(hχ:StrictMonoOn χ A):∃ψ:ℝ ≃o ℝ,∀x∈A,ψ x=χ x:=by
 aesop(add norm-200(by
  classical
  induction A using Finset.induction_on_max with
  | empty=>exact⟨OrderIso.refl ℝ,by simp⟩
  | insert a s Zf ih=>
   obtain⟨ψ',Tk⟩:=ih (hχ.mono (by simp))
   rcases s.eq_empty_or_nonempty with rfl | hs
   ·refine⟨ψ'.trans (OrderIso.addRight (χ a-ψ' a)),?_⟩
    simp
   ·set m:=s.max' hs
    have hm:m∈s:=s.max'_mem hs
    have Tl:m<a:=Zf m hm
    obtain⟨θ,jA,jB⟩:=jx (c:=χ m) (u:=ψ' a) (v:=χ a) (by rw[<-Tk m hm]; exact ψ'.strictMono Tl) (hχ (by simp[hm]) (by simp) Tl)
    refine⟨ψ'.trans θ,fun x hx=>?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    ·simpa using jB
    ·have jC:x<=m:=s.le_max' x hx
     simp only[OrderIso.trans_apply,Tk x hx]
     apply jA
     rcases jC.lt_or_eq with h | h
     ·exact(hχ (by simp[hx]) (by simp[hm]) h).le
     ·rw[h]))
lemma JC (p:ℝ[X]){a b:ℝ}(h:∀x∈uIcc a b,p.eval x≠0):SignType.sign (p.eval a)=SignType.sign (p.eval b):=by
 aesop(add norm-200(by
  have Zd:=intermediate_value_uIcc (a:=a) (b:=b) p.continuous.continuousOn
  have ha:=h a left_mem_uIcc
  have hb:=h b right_mem_uIcc
  by_contra Z7
  have h0:(0:ℝ)∈uIcc (p.eval a) (p.eval b):=by
   rcases ha.lt_or_gt with QD | QD <;> rcases hb.lt_or_gt with Xu | Xu
   ·exact absurd (by rw[sign_neg QD,sign_neg Xu]) Z7
   ·exact mem_uIcc.2 (Or.inl ⟨QD.le,Xu.le⟩)
   ·exact mem_uIcc.2 (Or.inr ⟨Xu.le,QD.le⟩)
   ·exact absurd (by rw[sign_pos QD,sign_pos Xu]) Z7
  obtain⟨x,hx,ZY⟩:=Zd h0
  exact h x hx ZY))
lemma Tm (p:ℝ[X]){a b:ℝ}(h:SignType.sign (p.eval a)≠SignType.sign (p.eval b)):∃x∈uIcc a b,p.eval x=0:=by
 aesop(add norm-200(by
  by_contra! h'
  exact h (JC p h')))
lemma Qd (p:ℝ[X]){a b:ℝ}(Zd:a<b):∃c∈Ioo a b,p.eval b-p.eval a=p.derivative.eval c*(b-a):=by
 aesop(add norm-200(by
  obtain⟨c,hc,h⟩:=exists_hasDerivAt_eq_slope (fun x=>p.eval x) (fun x=>p.derivative.eval x) Zd p.continuous.continuousOn (fun x _=>p.hasDerivAt x)
  refine⟨c,hc,?_⟩
  rw[h]
  field_simp [(sub_pos.2 Zd).ne']))
lemma Tn (p:ℝ[X]):∀ᶠ x in atTop,SignType.sign (p.eval x)=SignType.sign p.leadingCoeff:=by
 aesop(add norm-200(by
  rcases Nat.eq_zero_or_pos p.natDegree with h | h
  ·rw[p.eq_C_of_natDegree_eq_zero h]
   simp
  ·have Za:0<p.degree:=natDegree_pos_iff_degree_pos.1 h
   have X3:p.leadingCoeff≠0:=leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt h)
   rcases X3.lt_or_gt with X3 | X3
   ·filter_upwards [(p.tendsto_atBot_of_leadingCoeff_nonpos Za X3.le).eventually_lt_atBot 0]with x hx
    rw[sign_neg hx,sign_neg X3]
   ·filter_upwards [(p.tendsto_atTop_of_leadingCoeff_nonneg Za X3.le).eventually_gt_atTop 0]with x hx
    rw[sign_pos hx,sign_pos X3]))
lemma Yl {p:ℝ[X]}(hp:0<p.natDegree):∀ᶠ x in atTop,SignType.sign (p.eval x)=SignType.sign (p.derivative.eval x):=by
 aesop(add norm-200(by
  filter_upwards [Tn p,Tn p.derivative]with x h1 h2
  rw[h1,h2,leadingCoeff_derivative,sign_mul,sign_pos (by exact_mod_cast hp:(0:ℝ)<p.natDegree),mul_one]))
lemma jD {p:ℝ[X]}(hp:0<p.natDegree):∀ᶠ x in atBot,SignType.sign (p.eval x)=-SignType.sign (p.derivative.eval x):=by
 aesop(add norm-200(by
  have Za:0<(p.comp (-X)).natDegree:=by rwa [natDegree_comp,natDegree_neg,natDegree_X,mul_one]
  filter_upwards [tendsto_neg_atBot_atTop.eventually (Yl Za)]with x hx
  simp only[eval_comp,eval_neg,eval_X,neg_neg,derivative_comp,derivative_neg,derivative_X,neg_one_mul]at hx
  rw[hx,Left.sign_neg]))
lemma Ym {W:Finset ℝ}{a b:ℝ}(ha:a∉W)(hb:b∉W)(h:∀w∈W,w<a↔w<b):∀w∈W,w∉uIcc a b:=by
 aesop(add norm-200(by
  intro w hw jE
  have jF:w≠a:=fun e=>ha (e ▸ hw)
  have V7:w≠b:=fun e=>hb (e ▸ hw)
  rcases mem_uIcc.1 jE with⟨h1,h2⟩ | ⟨h1,h2⟩
  ·exact absurd ((h w hw).2 (lt_of_le_of_ne h2 V7)) (not_lt.2 h1)
  ·exact absurd ((h w hw).1 (lt_of_le_of_ne h2 jF)) (not_lt.2 h1)))
lemma XE (h:ℝ[X]){W:Finset ℝ}{a b:ℝ}(hW:∀x,h.eval x=0->x∈W)(Zd:∀w∈W,w∉uIcc a b):SignType.sign (h.eval a)=SignType.sign (h.eval b):=JC h fun x hx h0=>Zd x (hW x h0) hx
lemma V8 (p:ℝ[X]){W:Finset ℝ}(hW:∀x,p.derivative.eval x=0->x∈W){a b:ℝ}(Zd:a<b)(ha:p.eval a=0)(hb:p.eval b=0):∃w∈W,w∈Ioo a b:=by
 aesop(add norm-200(by
  obtain⟨c,hc,h⟩:=Qd p Zd
  rw[ha,hb,sub_zero,eq_comm,mul_eq_zero]at h
  exact⟨c,hW c (h.resolve_right (sub_pos.2 Zd).ne'),hc⟩))
lemma jG (q:ℝ[X]){W:Finset ℝ}(hW:∀y,q.derivative.eval y=0->y∈W){a b:ℝ}(ha:q.eval a=0)(hb:q.eval b=0)(h:∀w∈W,w<a↔w<b):a=b:=by
 aesop(add norm-200(by
  by_contra Zd
  rcases lt_or_gt_of_ne Zd with Zd | Zd
  ·obtain⟨w,hw,ZN,Qe⟩:=V8 q hW Zd ha hb
   exact absurd ((h w hw).2 Qe) (not_lt.2 ZN.le)
  ·obtain⟨w,hw,ZN,Qe⟩:=V8 q hW Zd hb ha
   exact absurd ((h w hw).1 Qe) (not_lt.2 ZN.le)))
lemma To {W:Finset ℝ}{x:ℝ}(h:∃z∈W,x<z):∃zR∈W,x<zR/\∀z∈W,x<z->zR<=z:=by
 aesop(add norm-200(by
  classical
  obtain⟨z,hz,X9⟩:=h
  have hS:(W.filter (x<·)).Nonempty:=⟨z,Finset.mem_filter.2 ⟨hz,X9⟩⟩
  obtain⟨h₁,h₂⟩:=Finset.mem_filter.1 ((W.filter (x<·)).min'_mem hS)
  exact⟨_,h₁,h₂,fun z hz X9=>
   (W.filter (x<·)).min'_le z (Finset.mem_filter.2 ⟨hz,X9⟩)⟩))
lemma jH {W:Finset ℝ}{x:ℝ}(h:∃z∈W,z<x):∃zL∈W,zL<x/\∀z∈W,z<x->z<=zL:=by
 aesop(add norm-200(by
  classical
  obtain⟨z,hz,Xa⟩:=h
  have hS:(W.filter (·<x)).Nonempty:=⟨z,Finset.mem_filter.2 ⟨hz,Xa⟩⟩
  obtain⟨h₁,h₂⟩:=Finset.mem_filter.1 ((W.filter (·<x)).max'_mem hS)
  exact⟨_,h₁,h₂,fun z hz Xa=>
   (W.filter (·<x)).le_max' z (Finset.mem_filter.2 ⟨hz,Xa⟩)⟩))
lemma Tp (r:ℝ[X]){W:Finset ℝ}{x b:ℝ}(Kh:x∉W)(J3:x<b)(hb:∀w∈W,x<w->b<=w)(jI:r.eval x≠0)(jJ:r.eval b≠0)(XF:∀w,r.eval w=0->w∉W->¬∀z∈W,(z<w↔z<x)):SignType.sign (r.eval x)=SignType.sign (r.eval b):=JC r fun w hw Zz=>by
 have Xy:x<=w/\w<=b:=by
  rcases mem_uIcc.1 hw with h | h
  ·exact h
  ·exact⟨by linarith[h.1,h.2],by linarith[h.1,h.2]⟩
 have jK:w≠x:=fun e=>jI (e ▸ Zz)
 have V7:w≠b:=fun e=>jJ (e ▸ Zz)
 by_cases Yn:w∈W
 ·exact V7 (le_antisymm Xy.2 (hb w Yn (lt_of_le_of_ne Xy.1 jK.symm)))
 ·refine XF w Zz Yn fun z hz=>⟨fun h=>?_,fun h=>h.trans_le Xy.1⟩
  have Xa:z≠x:=fun e=>Kh (e ▸ hz)
  rcases Xa.lt_or_gt with h' | h'
  ·exact h'
  ·exact absurd (h.trans_le (Xy.2.trans (hb z hz h'))) (lt_irrefl _)
structure ZH (Z:Finset ℝ) (φ:ℝ ≃o ℝ) (p q:ℝ[X]):Prop where
 Yo:0<p.natDegree
 Ki:0<q.natDegree
 Xb:∀x,p.derivative.eval x=0->x∈Z
 Tq:∀y,q.derivative.eval y=0->φ.symm y∈Z
 QE:∀z∈Z,SignType.sign (p.eval z)=SignType.sign (q.eval (φ z))
 Kj:∀x,SignType.sign (p.derivative.eval x)=SignType.sign (q.derivative.eval (φ x))
namespace ZH
variable {Z:Finset ℝ} {φ:ℝ ≃o ℝ} {p q:ℝ[X]}
lemma symm (D:ZH Z φ p q):ZH (Z.image φ) φ.symm q p where
 Yo:=D.Ki
 Ki:=D.Yo
 Xb y hy:=Finset.mem_image.2 ⟨φ.symm y,D.Tq y hy,by simp⟩
 Tq x hx:=by simpa using D.Xb x hx
 QE w hw:=by
  obtain⟨z,hz,rfl⟩:=Finset.mem_image.1 hw
  simp[D.QE z hz]
 Kj y:=by simpa using (D.Kj (φ.symm y)).symm
lemma mem_image_iff (y:ℝ):y∈Z.image φ↔φ.symm y∈Z:=by
 aesop(add norm-200(by
  constructor
  ·rintro h
   obtain⟨z,hz,rfl⟩:=Finset.mem_image.1 h
   simpa using hz
  ·intro h
   exact Finset.mem_image.2 ⟨_,h,by simp⟩))
lemma jL (D:ZH Z φ p q){x:ℝ}(Zb:x∉Z)(hx:p.eval x=0):∃yR,SignType.sign (q.eval yR)=SignType.sign (p.derivative.eval x)/\(∀ z∈Z,z<x->φ z<yR)/\∀z∈Z,x<z->yR<=φ z:=by
 aesop(add norm-200(by
  have Z7:∀z∈Z,z≠x:=fun z hz e=>Zb (e ▸ hz)
  by_cases hR:∃z∈Z,x<z
  ·obtain⟨zR,J4,QF,JD⟩:=To hR
   obtain⟨c,⟨Tr,JE⟩,Kk⟩:=Qd p QF
   have JF:SignType.sign (p.derivative.eval c)=SignType.sign (p.derivative.eval x):=XE _ D.Xb fun z hz XG=>by
    rcases mem_uIcc.1 XG with⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases (Z7 z hz).lt_or_gt with h | h <;> first | linarith | linarith[JD z hz h]
   refine⟨φ zR,?_,fun z hz Xa=>φ.strictMono (Xa.trans QF),fun z hz X9=>φ.monotone (JD z hz X9)⟩
   rw[hx,sub_zero]at Kk
   rw[<-D.QE zR J4,Kk,sign_mul,JF,sign_pos (sub_pos.2 QF),mul_one]
  ·push Not at hR
   obtain⟨M,hM⟩:=(Yl D.Ki).exists_forall_of_atTop
   set yR:=max M (φ x)+1
   have Yp:φ x<yR:=by simp only[yR]; linarith[le_max_right M (φ x)]
   refine⟨yR,?_,fun z hz Xa=>(φ.strictMono Xa).trans Yp,fun z hz X9=>absurd (hR z hz) (not_le.2 X9)⟩
   rw[hM yR (by simp only[yR]; linarith[le_max_left M (φ x)]),D.Kj x]
   symm
   refine XE _ (W:=Z.image φ) D.symm.Xb ?_
   rw[Finset.forall_mem_image]
   intro z hz Kl
   have:φ z<φ x:=φ.strictMono (lt_of_le_of_ne (hR z hz) (Z7 z hz))
   rcases mem_uIcc.1 Kl with⟨h1,-⟩ | ⟨h1,h2⟩ <;> linarith))
lemma jM (D:ZH Z φ p q){x:ℝ}(Zb:x∉Z)(hx:p.eval x=0):∃yL,SignType.sign (q.eval yL)=-SignType.sign (p.derivative.eval x)/\(∀ z∈Z,z<x->φ z<=yL)/\∀z∈Z,x<z->yL<φ z:=by
 aesop(add norm-200(by
  have Z7:∀z∈Z,z≠x:=fun z hz e=>Zb (e ▸ hz)
  by_cases hL:∃z∈Z,z<x
  ·obtain⟨zL,jN,V9,Ts⟩:=jH hL
   obtain⟨c,⟨Tr,JE⟩,Kk⟩:=Qd p V9
   have JF:SignType.sign (p.derivative.eval c)=SignType.sign (p.derivative.eval x):=by
    symm
    refine XE _ D.Xb fun z hz XG=>?_
    rcases mem_uIcc.1 XG with⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases (Z7 z hz).lt_or_gt with h | h <;> first | linarith | linarith[Ts z hz h]
   refine⟨φ zL,?_,fun z hz Xa=>φ.monotone (Ts z hz Xa),fun z hz X9=>φ.strictMono (V9.trans X9)⟩
   rw[hx,zero_sub,neg_eq_iff_eq_neg]at Kk
   rw[<-D.QE zL jN,Kk,Left.sign_neg,sign_mul,JF,sign_pos (sub_pos.2 V9),mul_one]
  ·push Not at hL
   obtain⟨M,hM⟩:=(jD D.Ki).exists_forall_of_atBot
   set yL:=min M (φ x)-1
   have Yq:yL<φ x:=by simp only[yL]; linarith[min_le_right M (φ x)]
   refine⟨yL,?_,fun z hz Xa=>absurd (hL z hz) (not_le.2 Xa),fun z hz X9=>Yq.trans (φ.strictMono X9)⟩
   rw[hM yL (by simp only[yL]; linarith[min_le_left M (φ x)]),D.Kj x]
   congr 1
   refine XE _ (W:=Z.image φ) D.symm.Xb ?_
   rw[Finset.forall_mem_image]
   intro z hz Kl
   have:φ x<φ z:=φ.strictMono (lt_of_le_of_ne (hL z hz) (Z7 z hz).symm)
   rcases mem_uIcc.1 Kl with⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith))
lemma exists_root (D:ZH Z φ p q){x:ℝ}(Zb:x∉Z)(hx:p.eval x=0):∃y,q.eval y=0/\φ.symm y∉Z/\∀z∈Z,(z<x↔φ z<y):=by
 aesop(add norm-200(by
  have Z7:∀z∈Z,z≠x:=fun z hz e=>Zb (e ▸ hz)
  obtain⟨yR,Va,jO,jP⟩:=D.jL Zb hx
  obtain⟨yL,Vb,Vc,jQ⟩:=D.jM Zb hx
  set ε:=SignType.sign (p.derivative.eval x)with hε
  have Yr:ε≠0:=sign_ne_zero.2 fun h=>Zb (D.Xb x h)
  have jR:SignType.sign (q.eval yL)≠SignType.sign (q.eval yR):=by
   rw[Vb,Va]
   intro h
   rcases SignType.trichotomy ε with h' | h' | h' <;> simp_all
  obtain⟨y,hy,Vd⟩:=Tm q jR
  have Yq:y≠yL:=by
   rintro rfl
   rw[Vd,sign_zero]at Vb
   exact Yr (by simpa using Vb.symm)
  have Yp:y≠yR:=by
   rintro rfl
   rw[Vd,sign_zero]at Va
   exact Yr Va.symm
  have Ys:min yL yR<y:=by
   rw[min_lt_iff]
   rcases mem_uIcc.1 hy with h | h
   ·exact Or.inl (h.1.lt_of_ne Yq.symm)
   ·exact Or.inr (h.1.lt_of_ne Yp.symm)
  have Yt:y< max yL yR:=by
   rw[lt_max_iff]
   rcases mem_uIcc.1 hy with h | h
   ·exact Or.inr (h.2.lt_of_ne Yp)
   ·exact Or.inl (h.2.lt_of_ne Yq)
  have Zf:∀z∈Z,z<x->φ z<y:=fun z hz Xa=>
   (le_min (Vc z hz Xa) (jO z hz Xa).le).trans_lt Ys
  have Tu:∀z∈Z,x<z->y<φ z:=fun z hz X9=>
   Yt.trans_le (max_le (jQ z hz X9).le (jP z hz X9))
  refine⟨y,Vd,fun Xj=>?_,fun z hz=>⟨Zf z hz,fun h=>?_⟩⟩
  ·rcases (Z7 _ Xj).lt_or_gt with h | h
   ·exact lt_irrefl y (by simpa using Zf _ Xj h)
   ·exact lt_irrefl y (by simpa using Tu _ Xj h)
  ·rcases (Z7 z hz).lt_or_gt with h' | h'
   ·exact h'
   ·exact absurd h (not_lt.2 (Tu z hz h').le)))
lemma Tv (D:ZH Z φ p q){y y':ℝ}(hy:q.eval y=0)(Z3:q.eval y'=0)(h:∀z∈Z,(φ z<y↔φ z<y')):y=y':=jG q D.symm.Xb hy Z3 (by
 rw[Finset.forall_mem_image]
 exact h)
lemma Ve (D:ZH Z φ p q){x y:ℝ}(Zb:x∉Z)(Xj:φ.symm y∉Z)(hG:∀z∈Z,(z<x↔φ z<y)):SignType.sign (q.derivative.eval y)=SignType.sign (p.derivative.eval x):=by
 aesop(add norm-200(by
  rw[D.Kj x]
  refine XE _ D.symm.Xb (Ym (by rwa [mem_image_iff]) (by rw[mem_image_iff,φ.symm_apply_apply]; exact Zb) ?_)
  rw[Finset.forall_mem_image]
  intro z hz
  rw[<-hG z hz,φ.lt_iff_lt]))
lemma Tw (D:ZH Z φ p q){x y:ℝ}(hG:∀z∈Z,(z<x↔φ z<y))(XF:∀w,p.eval w=0->w∉Z->¬∀z∈Z,(z<w↔z<x)):∀w,q.eval w=0->φ.symm w∉Z->¬∀z∈Z,(φ z<w↔φ z<y):=by
 aesop(add norm-200(by
  intro w hw P7 jS
  obtain⟨x₀,Xc,XO,QG⟩:=D.symm.exists_root (x:=w) (by rwa [mem_image_iff]) hw
  refine XF x₀ Xc (fun h=>XO (by simpa using h)) fun z hz=>?_
  have:=QG (φ z) (Finset.mem_image_of_mem φ hz)
  simp only[OrderIso.symm_apply_apply]at this
  rw[<-this,jS z hz,<-hG z hz]))
lemma jT (D:ZH Z φ p q){x y x₀:ℝ}(Zb:x∉Z)(Xj:φ.symm y∉Z)(JG:p.eval x≠0)(XY:q.eval y≠0)(hG:∀z∈Z,(z<x↔φ z<y))(Vf:∀x₁ y₁,p.eval x₁=0->x₁∉Z->q.eval y₁=0->φ.symm y₁∉Z->(∀ z∈Z,(z<x₁↔φ z<y₁))->(x₁<x↔y₁<y))(Xc:p.eval x₀=0)(XO:x₀∉Z)(JH:∀z∈Z,(z<x₀↔z<x)):SignType.sign (p.eval x)=SignType.sign (q.eval y):=by
 aesop(add norm-200(by
  have XP:y∉Z.image φ:=by rwa [mem_image_iff]
  have hd:=D.Ve Zb Xj hG
  obtain⟨y₀,XH,Tx,QG⟩:=D.exists_root XO Xc
  have hc:=Vf x₀ y₀ Xc XO XH Tx QG
  have jU:x₀≠x:=fun e=>JG (e ▸ Xc)
  have jV:y₀≠y:=fun e=>XY (e ▸ XH)
  have jW:y₀∉Z.image φ:=by rwa [mem_image_iff]
  have jX:∀z∈Z,z∉uIcc x₀ x:=Ym XO Zb JH
  have jY:∀w∈Z.image φ,w∉uIcc y₀ y:=Ym jW XP (by
   rw[Finset.forall_mem_image]
   intro z hz
   rw[<-QG z hz,<-hG z hz]
   exact JH z hz)
  have e1:∀c∈uIcc x₀ x,SignType.sign (p.derivative.eval c)=SignType.sign (p.derivative.eval x):=fun c hc=>
   XE _ D.Xb fun z hz XG=>
    jX z hz (uIcc_subset_uIcc hc right_mem_uIcc XG)
  have e2:∀c∈uIcc y₀ y,SignType.sign (q.derivative.eval c)=SignType.sign (q.derivative.eval y):=fun c hc=>
   XE _ D.symm.Xb fun w hw Km=>
    jY w hw (uIcc_subset_uIcc hc right_mem_uIcc Km)
  rcases jU.lt_or_gt with h | h
  ·have hy:y₀<y:=hc.1 h
   obtain⟨c,ZE,hm⟩:=Qd p h
   obtain⟨c₂,JE,QH⟩:=Qd q hy
   rw[Xc,sub_zero]at hm
   rw[XH,sub_zero]at QH
   rw[hm,QH,sign_mul,sign_mul,e1 c (Icc_subset_uIcc (Ioo_subset_Icc_self ZE)),e2 c₂ (Icc_subset_uIcc (Ioo_subset_Icc_self JE)),hd,sign_pos (sub_pos.2 h),sign_pos (sub_pos.2 hy)]
  ·have hy:y<y₀:=lt_of_le_of_ne (not_lt.1 fun h'=>(lt_asymm h) (hc.2 h')) jV.symm
   obtain⟨c,ZE,hm⟩:=Qd p h
   obtain⟨c₂,JE,QH⟩:=Qd q hy
   rw[Xc,zero_sub,neg_eq_iff_eq_neg]at hm
   rw[XH,zero_sub,neg_eq_iff_eq_neg]at QH
   rw[hm,QH,Left.sign_neg,Left.sign_neg,sign_mul,sign_mul,e1 c (Icc_subset_uIcc' (Ioo_subset_Icc_self ZE)),e2 c₂ (Icc_subset_uIcc' (Ioo_subset_Icc_self JE)),hd,sign_pos (sub_pos.2 h),sign_pos (sub_pos.2 hy)]))
lemma jZ (D:ZH Z φ p q){x y:ℝ}(Zb:x∉Z)(Xj:φ.symm y∉Z)(JG:p.eval x≠0)(XY:q.eval y≠0)(hG:∀z∈Z,(z<x↔φ z<y))(XF:∀w,p.eval w=0->w∉Z->¬∀z∈Z,(z<w↔z<x))(hR:∃z∈Z,x<z):SignType.sign (p.eval x)=SignType.sign (q.eval y):=by
 aesop(add norm-200(by
  have Z7:∀z∈Z,z≠x:=fun z hz e=>Zb (e ▸ hz)
  have Ty:∀z∈Z,φ z≠y:=fun z hz e=>Xj (by rw[<-e]; simpa using hz)
  have hd:=D.Ve Zb Xj hG
  obtain⟨zR,J4,QF,JD⟩:=To hR
  have Vg:y<φ zR:=lt_of_le_of_ne (not_lt.1 fun h=>(lt_asymm QF) ((hG zR J4).2 h)) (Ty zR J4).symm
  have Zd:∀z∈Z,y<φ z->φ zR<=φ z:=fun z hz h=>by
   refine φ.monotone (JD z hz ?_)
   rcases (Z7 z hz).lt_or_gt with h' | h'
   ·exact absurd ((hG z hz).1 h') (not_lt.2 h.le)
   ·exact h'
  by_cases hpz:p.eval zR=0
  ·have Vh:q.eval (φ zR)=0:=sign_eq_zero_iff.1 (by rw[<-D.QE zR J4,hpz,sign_zero])
   obtain⟨c,⟨Tr,JE⟩,hm⟩:=Qd p QF
   obtain⟨c₂,⟨P8,P9⟩,QH⟩:=Qd q Vg
   rw[hpz,zero_sub,neg_eq_iff_eq_neg]at hm
   rw[Vh,zero_sub,neg_eq_iff_eq_neg]at QH
   have e1:SignType.sign (p.derivative.eval c)=SignType.sign (p.derivative.eval x):=XE _ D.Xb fun z hz XG=>by
    rcases mem_uIcc.1 XG with⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases (Z7 z hz).lt_or_gt with h | h <;> first | linarith | linarith[JD z hz h]
   have e2:SignType.sign (q.derivative.eval c₂)=SignType.sign (q.derivative.eval y):=XE _ D.symm.Xb fun w hw Km=>by
    obtain⟨z,hz,rfl⟩:=Finset.mem_image.1 hw
    rcases mem_uIcc.1 Km with⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases (Ty z hz).lt_or_gt with h | h <;> first | linarith | linarith[Zd z hz h]
   rw[hm,QH,Left.sign_neg,Left.sign_neg,sign_mul,sign_mul,e1,e2,hd,sign_pos (sub_pos.2 QF),sign_pos (sub_pos.2 Vg)]
  ·have Vh:q.eval (φ zR)≠0:=fun h=>
    hpz (sign_eq_zero_iff.1 (by rw[D.QE zR J4,h,sign_zero]))
   have sp:=Tp p Zb QF JD JG hpz XF
   have sq:SignType.sign (q.eval y)=SignType.sign (q.eval (φ zR)):=Tp q (W:=Z.image φ) (by rwa [mem_image_iff]) Vg (by rw[Finset.forall_mem_image]; exact Zd) XY Vh fun w hw Yn hg=>
    D.Tw hG XF w hw (fun h=>Yn ((mem_image_iff w).2 h)) (by rw[Finset.forall_mem_image]at hg; exact hg)
   rw[sp,sq,D.QE zR J4]))
lemma k8 (D:ZH Z φ p q){x y:ℝ}(Zb:x∉Z)(Xj:φ.symm y∉Z)(hG:∀z∈Z,(z<x↔φ z<y))(XF:∀w,p.eval w=0->w∉Z->¬∀z∈Z,(z<w↔z<x))(hR:∀z∈Z,z<=x):SignType.sign (p.eval x)=SignType.sign (q.eval y):=by
 aesop(add norm-200(by
  have Zf:∀z∈Z,z<x:=fun z hz=>lt_of_le_of_ne (hR z hz) fun e=>Zb (e ▸ hz)
  have k9:=D.Tw hG XF
  obtain⟨M,hM⟩:=(Yl D.Yo).exists_forall_of_atTop
  obtain⟨M₂,ka⟩:=(Yl D.Ki).exists_forall_of_atTop
  set t:=max M x+1
  set t₂:=max M₂ y+1
  have ht:x<t:=by simp only[t]; linarith[le_max_right M x]
  have Vi:y<t₂:=by simp only[t₂]; linarith[le_max_right M₂ y]
  have Tz:∀z∈Z,z∉uIcc x t:=fun z hz ZG=>by rw[uIcc_of_le ht.le]at ZG; linarith[ZG.1,Zf z hz]
  have TA:∀w∈Z.image φ,w∉uIcc y t₂:=by
   rw[Finset.forall_mem_image]
   intro z hz ZG
   rw[uIcc_of_le Vi.le]at ZG
   linarith[ZG.1,(hG z hz).1 (Zf z hz)]
  have s1:SignType.sign (p.eval x)=SignType.sign (p.eval t):=JC p fun w hw Zz=>by
   rw[uIcc_of_le ht.le]at hw
   refine XF w Zz (fun h=>Tz w h (by rw[uIcc_of_le ht.le]; exact hw)) fun z hz=>
    ⟨fun _=>Zf z hz,fun h=>h.trans_le hw.1⟩
  have s2:SignType.sign (q.eval y)=SignType.sign (q.eval t₂):=JC q fun w hw Zz=>by
   rw[uIcc_of_le Vi.le]at hw
   refine k9 w Zz (fun h=>TA w ((mem_image_iff w).2 h) (by rw[uIcc_of_le Vi.le]; exact hw)) fun z hz=>
    ⟨fun _=>(hG z hz).1 (Zf z hz),fun h=>h.trans_le hw.1⟩
  rw[s1,s2,hM t (by simp only[t]; linarith[le_max_left M x]),ka t₂ (by simp only[t₂]; linarith[le_max_left M₂ y]),<-XE _ D.Xb Tz,<-XE _ D.symm.Xb TA,D.Ve Zb Xj hG]))
lemma Yu (D:ZH Z φ p q){x y:ℝ}(Zb:x∉Z)(Xj:φ.symm y∉Z)(JG:p.eval x≠0)(XY:q.eval y≠0)(hG:∀z∈Z,(z<x↔φ z<y))(Vf:∀x₀ y₀,p.eval x₀=0->x₀∉Z->q.eval y₀=0->φ.symm y₀∉Z->(∀ z∈Z,(z<x₀↔φ z<y₀))->(x₀<x↔y₀<y)):SignType.sign (p.eval x)=SignType.sign (q.eval y):=by
 aesop(add norm-200(by
  by_cases h1:∃x₀,p.eval x₀=0/\x₀∉Z/\∀z∈Z,(z<x₀↔z<x)
  ·obtain⟨x₀,Xc,XO,JH⟩:=h1
   exact D.jT Zb Xj JG XY hG Vf Xc XO JH
  have XF:∀w,p.eval w=0->w∉Z->¬∀z∈Z,(z<w↔z<x):=fun w a b c=>h1 ⟨w,a,b,c⟩
  by_cases hR:∃z∈Z,x<z
  ·exact D.jZ Zb Xj JG XY hG XF hR
  push Not at hR
  exact D.k8 Zb Xj hG XF hR))
lemma Vj {ψ:ℝ ≃o ℝ}(XQ:∀z∈Z,ψ z=φ z){x:ℝ}(hx:x∉Z):φ.symm (ψ x)∉Z:=fun h=>by
 have:=XQ _ h
 rw[OrderIso.apply_symm_apply]at this
 exact hx (ψ.injective this ▸ h)
lemma kb (D:ZH Z φ p q):∃ψ:ℝ ≃o ℝ,(∀ z∈Z,ψ z=φ z)/\∀x,x∉Z->p.eval x=0->q.eval (ψ x)=0:=by
 aesop(add norm-200(by
  classical
  have J5:p≠0:=ne_zero_of_natDegree_gt D.Yo
  set R:=p.roots.toFinset
  have TB:∀x,x∈R↔p.eval x=0:=fun x=>by simp[R,mem_roots J5]
  set A:=Z∪R
  let spec:ℝ->ℝ->Prop:=fun x y=>
   q.eval y=0/\φ.symm y∉Z/\∀z∈Z,(z<x↔φ z<y)
  let χ:ℝ->ℝ:=fun x=>if x∈Z then φ x else if h:∃y,spec x y then h.choose else 0
  have Kn:∀x∈Z,χ x=φ x:=fun x hx=>by simp[χ,hx]
  have Ko:∀x,x∉Z->p.eval x=0->spec x (χ x):=fun x hx h0=>by
   have h:∃y,spec x y:=D.exists_root hx h0
   simp only[χ,hx,h,↓reduceIte,↓reduceDIte]
   exact h.choose_spec
  have hA:∀x∈A,x∈Z\/(x∉Z/\p.eval x=0):=fun x hx=>
   (em (x∈Z)).imp_right fun hz=>⟨hz,(TB x).1 ((Finset.mem_union.1 hx).resolve_left hz)⟩
  have ZW:StrictMonoOn χ A:=by
   intro x hx x' Zj Yv
   rcases hA x hx with hx | ⟨Zb,ZY⟩ <;> rcases hA x' Zj with Zj | ⟨TD,hx0'⟩
   ·rw[Kn x hx,Kn x' Zj]
    exact φ.strictMono Yv
   ·rw[Kn x hx]
    exact((Ko x' TD hx0').2.2 x hx).1 Yv
   ·rw[Kn x' Zj]
    have h:=Ko x Zb ZY
    refine lt_of_le_of_ne (not_lt.1 fun h'=>(lt_asymm Yv) ((h.2.2 x' Zj).2 h')) ?_
    intro e
    exact h.2.1 (by rw[e]; simpa using Zj)
   ·obtain⟨z,hz,J6,TE⟩:=V8 p D.Xb Yv ZY hx0'
    have h:=Ko x Zb ZY
    have h':=Ko x' TD hx0'
    have e1:χ x<φ z:=lt_of_le_of_ne (not_lt.1 fun kc=>(lt_asymm J6) ((h.2.2 z hz).2 kc)) (fun e=>h.2.1 (by rw[e]; simpa using hz))
    exact e1.trans ((h'.2.2 z hz).1 TE)
  obtain⟨ψ,hψ⟩:=jz ZW
  refine⟨ψ,fun z hz=>(hψ z (Finset.mem_union_left _ hz)).trans (Kn z hz),fun x Zb ZY=>?_⟩
  rw[hψ x (Finset.mem_union_right _ ((TB x).2 ZY))]
  exact(Ko x Zb ZY).1))
lemma kd (D:ZH Z φ p q){ψ:ℝ ≃o ℝ}(XQ:∀z∈Z,ψ z=φ z)(hψ:∀x,x∉Z->p.eval x=0->q.eval (ψ x)=0)(x:ℝ):SignType.sign (p.eval x)=SignType.sign (q.eval (ψ x)):=by
 aesop(add norm-200(by
  have hG:∀x,∀z∈Z,(z<x↔φ z<ψ x):=fun x z hz=>by rw[<-XQ z hz,ψ.lt_iff_lt]
  by_cases Zb:x∈Z
  ·rw[XQ x Zb]
   exact D.QE x Zb
  by_cases ZY:p.eval x=0
  ·rw[hψ x Zb ZY,ZY]
  have XY:q.eval (ψ x)≠0:=by
   intro TF
   obtain⟨x₀,Xc,XO,QG⟩:=D.symm.exists_root (x:=ψ x) (by rw[mem_image_iff]; exact Vj XQ Zb) TF
   have ke:x₀∉Z:=fun h=>XO (by simpa using h)
   have e:=D.Tv (hψ x₀ ke Xc) TF fun z hz=>by
    have:=QG (φ z) (Finset.mem_image_of_mem φ hz)
    simp only[OrderIso.symm_apply_apply]at this
    rw[<-hG x₀ z hz,this]
   exact ZY (ψ.injective e ▸ Xc)
  refine D.Yu Zb (Vj XQ Zb) ZY XY (hG x) fun x₀ y₀ Xc XO XH Tx QG=>?_
  rw[<-D.Tv (hψ x₀ XO Xc) XH fun z hz=>(hG x₀ z hz).symm.trans (QG z hz),ψ.lt_iff_lt]))
end ZH
def Zi {ι:Type*}(f g:ι->ℝ[X]):Prop:=∃ψ:ℝ ≃o ℝ,∀i x,SignType.sign ((f i).eval x)=SignType.sign ((g i).eval (ψ x))
namespace Zi
variable {ι κ:Type*} {f g h:ι->ℝ[X]}
lemma refl (f:ι->ℝ[X]):Zi f f:=⟨OrderIso.refl ℝ,fun _ _=>rfl⟩
lemma symm (H:Zi f g):Zi g f:=by
 aesop(add norm-200(by
  obtain⟨ψ,hψ⟩:=H
  exact⟨ψ.symm,fun i x=>by simpa using (hψ i (ψ.symm x)).symm⟩))
lemma trans (H₁:Zi f g)(H₂:Zi g h):Zi f h:=by
 aesop(add norm-200(by
  obtain⟨ψ₁,h₁⟩:=H₁
  obtain⟨ψ₂,h₂⟩:=H₂
  exact⟨ψ₁.trans ψ₂,fun i x=>(h₁ i x).trans (h₂ i (ψ₁ x))⟩))
lemma comp (H:Zi f g)(e:κ->ι):Zi (f∘e) (g∘e):=by
 obtain⟨ψ,hψ⟩:=H
 exact⟨ψ,fun i x=>hψ (e i) x⟩
lemma kf (e:κ ≃ ι):Zi (f∘e) (g∘e)↔Zi f g:=⟨fun H=>by simpa[Function.comp_def]using H.comp e.symm,fun H=>H.comp e⟩
lemma exists_iff (H:Zi f g)(ε:ι->SignType):(∃ x,∀i,SignType.sign ((f i).eval x)=ε i)↔∃y,∀i,SignType.sign ((g i).eval y)=ε i:=by
 aesop(add norm-200(by
  obtain⟨ψ,hψ⟩:=H
  constructor
  ·rintro⟨x,hx⟩
   exact⟨ψ x,fun i=>(hψ i x).symm.trans (hx i)⟩
  ·rintro⟨y,hy⟩
   exact⟨ψ.symm y,fun i=>(hψ i (ψ.symm y)).trans (by simpa using hy i)⟩))
end Zi
lemma kg {ι:Type*}[Finite ι]{f g r s:ι->ℝ[X]}{p q r₀ s₀:ℝ[X]}(hp:0<p.natDegree)(hq:0<q.natDegree)(hr:∀i x,f i≠0->(f i).eval x=0->SignType.sign (p.eval x)=SignType.sign ((r i).eval x))(hs:∀i y,g i≠0->(g i).eval y=0->SignType.sign (q.eval y)=SignType.sign ((s i).eval y))(kh:∀x,p.derivative.eval x=0->SignType.sign (p.eval x)=SignType.sign (r₀.eval x))(ki:∀y,q.derivative.eval y=0->SignType.sign (q.eval y)=SignType.sign (s₀.eval y))(φ:ℝ ≃o ℝ)(Vk:∀i x,SignType.sign ((f i).eval x)=SignType.sign ((g i).eval (φ x)))(Vl:∀x,SignType.sign (p.derivative.eval x)=SignType.sign (q.derivative.eval (φ x)))(kj:∀i x,SignType.sign ((r i).eval x)=SignType.sign ((s i).eval (φ x)))(kk:∀x,SignType.sign (r₀.eval x)=SignType.sign (s₀.eval (φ x))):Zi (fun o:Option ι=>o.elim p f) (fun o:Option ι=>o.elim q g):=by
 aesop(add norm-200(by
  classical
  have:=Fintype.ofFinite ι
  have Yw:∀i x,(f i).eval x=0↔(g i).eval (φ x)=0:=fun i x=>by rw[<-sign_eq_zero_iff,Vk i x,sign_eq_zero_iff]
  have kl:∀i,f i≠0->g i≠0:=fun i hi Vm=>hi (Polynomial.funext fun x=>by simpa[Vm]using (Yw i x))
  have Vn:p.derivative≠0:=fun h=>hp.ne' (Polynomial.derivative_eq_zero.1 h)
  set N:=Finset.univ.filter fun i=>f i≠0
  set P:=(∏ i∈N,f i)*p.derivative
  have hP:P≠0:=mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i hi=>(Finset.mem_filter.1 hi).2) Vn
  set Z:=P.roots.toFinset
  have Yx:∀x,x∈Z↔(∃ i,f i≠0/\(f i).eval x=0)\/p.derivative.eval x=0:=by
   intro x
   simp only[Z,Multiset.mem_toFinset,mem_roots hP,IsRoot.def,P,eval_mul,eval_prod,mul_eq_zero,Finset.prod_eq_zero_iff,N,Finset.mem_filter,Finset.mem_univ,true_and]
  have D:ZH Z φ p q:=by
   refine⟨hp,hq,fun x hx=>(Yx x).2 (Or.inr hx),fun y hy=>(Yx _).2 (Or.inr ?_),?_,Vl⟩
   ·rwa [<-sign_eq_zero_iff,Vl,OrderIso.apply_symm_apply,sign_eq_zero_iff]
   ·intro z hz
    rcases (Yx z).1 hz with⟨i,hfi,hi⟩ | X5
    ·rw[hr i z hfi hi,kj i z,hs i (φ z) (kl i hfi) ((Yw i z).1 hi)]
    ·rw[kh z X5,kk z,ki (φ z) (by rwa [<-sign_eq_zero_iff,<-Vl,sign_eq_zero_iff])]
  obtain⟨ψ,XQ,hψ⟩:=D.kb
  refine⟨ψ,?_⟩
  rintro (_ | i) x
  ·exact D.kd XQ hψ x
  change SignType.sign ((f i).eval x)=SignType.sign ((g i).eval (ψ x))
  by_cases hfi:f i=0
  ·have Vm:g i=0:=Polynomial.funext fun y=>by simpa using (Yw i (φ.symm y)).1 (by simp[hfi])
   simp[hfi,Vm]
  by_cases Zb:x∈Z
  ·rw[XQ x Zb]
   exact Vk i x
  rw[Vk i x]
  refine XE _ (W:=Z.image φ) (fun w hw=>
   (ZH.mem_image_iff w).2 ((Yx _).2 (Or.inl ⟨i,hfi,by rw[Yw,OrderIso.apply_symm_apply]; exact hw⟩))) (Ym (by rw[ZH.mem_image_iff]; simpa using Zb) (by rw[ZH.mem_image_iff]; exact ZH.Vj XQ Zb) ?_)
  rw[Finset.forall_mem_image]
  intro z hz
  rw[φ.lt_iff_lt,<-XQ z hz,ψ.lt_iff_lt]))
end OMA.Z0.SA
end
section
open Polynomial
namespace OMA.Z0.SA
lemma ko {R:Type*}[CommRing R][IsDomain R](F G:R[X])(hF:F≠0):∃(k:ℕ) (q r:R[X]),C F.leadingCoeff^k*G=q*F+r/\r.degree<F.degree:=by
 aesop(add norm-200(by
  induction h:G.natDegree using Nat.strong_induction_on generalizing G with
  | _ n ih=>
   by_cases Zf:G.degree<F.degree
   ·exact⟨0,0,G,by simp,Zf⟩
   push Not at Zf
   have hG:G≠0:=ne_zero_of_degree_ge_degree Zf hF
   have Vo:F.natDegree<=G.natDegree:=natDegree_le_natDegree Zf
   have hc:F.leadingCoeff≠0:=leadingCoeff_ne_zero.2 hF
   have kr:G.leadingCoeff≠0:=leadingCoeff_ne_zero.2 hG
   set T:=C G.leadingCoeff*X^(G.natDegree-F.natDegree)*F
   have hT:T.degree=G.degree:=by
    simp only[T]
    rw[degree_mul,degree_C_mul_X_pow _ kr,degree_eq_natDegree hF,degree_eq_natDegree hG]
    norm_cast
    omega
   have h1:(C F.leadingCoeff*G).degree=G.degree:=degree_C_mul hc
   have X3:(C F.leadingCoeff*G).leadingCoeff=T.leadingCoeff:=by
    simp only[T,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]
    ring
   have ks:C F.leadingCoeff*G≠0:=mul_ne_zero (C_ne_zero.2 hc) hG
   set G':=C F.leadingCoeff*G-T
   have QI:G'.degree<G.degree:=by
    rw[<-h1]
    exact degree_sub_lt_left (h1.trans hT.symm) ks X3
   have key:∃(k:ℕ) (q r:R[X]),C F.leadingCoeff^k*G'=q*F+r/\r.degree<F.degree:=by
    by_cases Qf:G'.degree<F.degree
    ·exact⟨0,0,G',by simp,Qf⟩
    push Not at Qf
    exact ih _ (h ▸ natDegree_lt_natDegree (ne_zero_of_degree_ge_degree Qf hF) QI) G' rfl
   obtain⟨k,q,r,kt,hr⟩:=key
   refine⟨k+1,q+C F.leadingCoeff^k*C G.leadingCoeff*X^(G.natDegree-F.natDegree),r,?_,hr⟩
   have:C F.leadingCoeff^(k+1)*G=C F.leadingCoeff^k*G'+C F.leadingCoeff^k*T:=by
    simp only[G']
    ring
   rw[this,kt]
   simp only[T]
   ring))
lemma TG {R:Type*}[CommRing R][IsDomain R](F G:R[X])(hF:F≠0):∃(k:ℕ) (q r:R[X]),C F.leadingCoeff^(2*k)*G=q*F+r/\r.degree<F.degree:=by
 aesop(add norm-200(by
  obtain⟨k,q,r,h,hr⟩:=ko F G hF
  have hc:F.leadingCoeff^k≠0:=pow_ne_zero k (leadingCoeff_ne_zero.2 hF)
  refine⟨k,C F.leadingCoeff^k*q,C F.leadingCoeff^k*r,?_,?_⟩
  ·rw[two_mul,pow_add,mul_assoc,h]
   ring
  ·rwa [<-C_pow,degree_C_mul hc]))
namespace ZO
variable {σ:Type*}
abbrev Z1 (a:σ->ℝ):(MvPolynomial σ ℝ)[X] →+* ℝ[X]:=Polynomial.mapRingHom (MvPolynomial.eval a)
def Xd {ι:Type*}(F:ι->(MvPolynomial σ ℝ)[X])(A:Set (σ->ℝ)):Prop:=∃(κ:Type) (_:Fintype κ) (C:κ->Set (σ->ℝ)),(∀ k,IsSemialgebraic (C k))/\(⋃ k,C k)=A/\∀k,∀a∈C k,∀b∈C k,Zi (fun i=>Z1 a (F i)) (fun i=>Z1 b (F i))
namespace Xd
variable {ι ι':Type*} {F:ι->(MvPolynomial σ ℝ)[X]} {A A₁ A₂:Set (σ->ℝ)}
lemma of_imp {G:ι'->(MvPolynomial σ ℝ)[X]}(h:Xd G A)(ku:∀a∈A,∀b∈A,Zi (fun i=>Z1 a (G i)) (fun i=>Z1 b (G i))->Zi (fun i=>Z1 a (F i)) (fun i=>Z1 b (F i))):Xd F A:=by
 aesop(add norm-200(by
  obtain⟨κ,hκ,C,hC,hU,hP⟩:=h
  have XZ:∀k,∀a∈C k,a∈A:=fun k a ha=>hU ▸ Set.mem_iUnion.2 ⟨k,ha⟩
  exact⟨κ,hκ,C,hC,hU,fun k a ha b hb=>
   ku a (XZ k a ha) b (XZ k b hb) (hP k a ha b hb)⟩))
lemma union (h₁:Xd F A₁)(h₂:Xd F A₂):Xd F (A₁∪A₂):=by
 aesop(add norm-200(by
  obtain⟨κ₁,_,C₁,kv,kw,kx⟩:=h₁
  obtain⟨κ₂,_,C₂,ky,kz,kA⟩:=h₂
  refine⟨κ₁ ⊕ κ₂,inferInstance,Sum.elim C₁ C₂,?_,?_,?_⟩
  ·rintro (k | k)
   exacts [kv k,ky k]
  ·simp only[Set.iUnion_sum,Sum.elim_inl,Sum.elim_inr,kw,kz]
  ·rintro (k | k)
   exacts [kx k,kA k]))
lemma of_natDegree_eq_zero {ι:Type}{F:ι->(MvPolynomial σ ℝ)[X]}[Finite ι](hA:IsSemialgebraic A)(h0:∀i,(F i).natDegree=0):Xd F A:=by
 aesop(add norm-200(by
  classical
  have:=Fintype.ofFinite ι
  refine⟨ι->SignType,inferInstance,fun ε=>A∩{a | ∀i,SignType.sign (MvPolynomial.eval a ((F i).coeff 0))=ε i},?_,?_,?_⟩
  ·intro ε
   simp only[Set.ofPred_forall]
   exact hA.inter (IsSemialgebraic.iInter fun i=>IsSemialgebraic.sign_eq _ _)
  ·ext a
   simp only[Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
   exact⟨fun ⟨_,h,_⟩=>h,fun h=>⟨_,h,fun _=>rfl⟩⟩
  ·rintro ε a ⟨-,ha⟩ b ⟨-,hb⟩
   refine⟨OrderIso.refl ℝ,fun i x=>?_⟩
   change SignType.sign (eval x (Z1 a (F i)))=SignType.sign (eval x (Z1 b (F i)))
   rw[eq_C_of_natDegree_eq_zero (h0 i)]
   simp[ha i,hb i]))
end Xd
open Classical in
def Qg {ι:Type*}[Fintype ι](F:ι->(MvPolynomial σ ℝ)[X]):Multiset ℕ:=∑i,if F i=0 then 0 else {(F i).natDegree}
open Classical in
lemma Vp {ι:Type*}[Fintype ι](F:ι->(MvPolynomial σ ℝ)[X])(i₀:ι):Qg F=(if F i₀=0 then 0 else {(F i₀).natDegree})+∑i:{i // i≠i₀},if F i=0 then 0 else {(F i).natDegree}:=by
 aesop(add norm-200(by
  rw[Qg,<-(Equiv.optionSubtypeNe i₀).sum_comp,Fintype.sum_option]
  rfl))
lemma kB (a:σ->ℝ)(P:(MvPolynomial σ ℝ)[X])(h:MvPolynomial.eval a P.leadingCoeff=0):Z1 a P.eraseLead=Z1 a P:=by
 aesop(add norm-200(by
  conv_rhs=>rw[<-eraseLead_add_C_mul_X_pow P]
  rw[map_add,map_mul,map_pow]
  simp only[coe_mapRingHom,Polynomial.map_C,Polynomial.map_X,h,map_zero,zero_mul,add_zero]))
open Classical in
def ZX (G F:(MvPolynomial σ ℝ)[X]):(MvPolynomial σ ℝ)[X]:=
 if hF:F=0 then 0 else (TG F G hF).choose_spec.choose_spec.choose
lemma TH (G F:(MvPolynomial σ ℝ)[X])(hF:F≠0):(∃ (k:ℕ) (q:(MvPolynomial σ ℝ)[X]),C F.leadingCoeff^(2*k)*G=q*F+ZX G F)/\(ZX G F).degree<F.degree:=by
 aesop(add norm-200(by
  have h:=(TG F G hF).choose_spec.choose_spec.choose_spec
  simp only[ZX,hF,↓reduceDIte]
  exact⟨⟨_,_,h.1⟩,h.2⟩))
lemma TI (G F:(MvPolynomial σ ℝ)[X])(h:ZX G F≠0):(ZX G F).natDegree<F.natDegree:=by
 aesop(add norm-200(by
  have hF:F≠0:=fun hF=>h (by simp[ZX,hF])
  exact natDegree_lt_natDegree h (TH G F hF).2))
lemma TJ (G F:(MvPolynomial σ ℝ)[X]){a:σ->ℝ}(ha:MvPolynomial.eval a F.leadingCoeff≠0){x:ℝ}(hx:(Z1 a F).eval x=0):SignType.sign ((Z1 a G).eval x)=SignType.sign ((Z1 a (ZX G F)).eval x):=by
 aesop(add norm-200(by
  have hF:F≠0:=fun h=>ha (by simp[h])
  obtain⟨k,q,h⟩:=(TH G F hF).1
  have:=congrArg (fun P=>(Z1 a P).eval x) h
  simp only[map_mul,map_add,map_pow,eval_mul,eval_add,eval_pow]at this
  rw[hx,mul_zero,zero_add]at this
  rw[<-this,sign_mul]
  simp only[coe_mapRingHom,map_C,eval_C]
  rw[sign_pos (Even.pow_pos (even_two_mul k) ha),one_mul]))
variable {ι:Type}
def J7 (F:ι->(MvPolynomial σ ℝ)[X])(i₀:ι):{i // i≠i₀} ⊕ ({i // i≠i₀} ⊕ Bool)->(MvPolynomial σ ℝ)[X]
 | .inl i=>F i
 | .inr (.inl i)=>ZX (F i₀) (F i)
 | .inr (.inr false)=>derivative (F i₀)
 | .inr (.inr true)=>ZX (F i₀) (derivative (F i₀))
lemma Vq (a:σ->ℝ)(P:(MvPolynomial σ ℝ)[X]):Z1 a (derivative P)=derivative (Z1 a P):=by simp[derivative_map]
lemma kC [Finite ι]{F:ι->(MvPolynomial σ ℝ)[X]}{i₀:ι}(Qh:0<(F i₀).natDegree){a b:σ->ℝ}(ha:∀i,F i≠0->MvPolynomial.eval a (F i).leadingCoeff≠0)(hb:∀i,F i≠0->MvPolynomial.eval b (F i).leadingCoeff≠0)(h:Zi (fun j=>Z1 a (J7 F i₀ j)) (fun j=>Z1 b (J7 F i₀ j))):Zi (fun i=>Z1 a (F i)) (fun i=>Z1 b (F i)):=by
 aesop(add norm-200(by
  classical
  have JI:F i₀≠0:=ne_zero_of_natDegree_gt Qh
  have kD:∀c:σ->ℝ,MvPolynomial.eval c (F i₀).leadingCoeff≠0->MvPolynomial.eval c (derivative (F i₀)).leadingCoeff≠0:=fun c hc=>by
   rw[leadingCoeff_derivative,map_mul,map_natCast]
   exact mul_ne_zero hc (Nat.cast_ne_zero.2 Qh.ne')
  have TL:∀c:σ->ℝ,(∀ i,F i≠0->MvPolynomial.eval c (F i).leadingCoeff≠0)->∀i x,Z1 c (F i)≠0->(Z1 c (F i)).eval x=0->SignType.sign ((Z1 c (F i₀)).eval x)=SignType.sign ((Z1 c (ZX (F i₀) (F i))).eval x):=fun c hc i x hi hx=>
   TJ _ _ (hc i fun h=>hi (by simp[h])) hx
  have TM:∀c:σ->ℝ,MvPolynomial.eval c (F i₀).leadingCoeff≠0->∀x,(derivative (Z1 c (F i₀))).eval x=0->SignType.sign ((Z1 c (F i₀)).eval x)=SignType.sign ((Z1 c (ZX (F i₀) (derivative (F i₀)))).eval x):=fun c hc x hx=>TJ _ _ (kD c hc) (by rwa [Vq])
  obtain⟨φ,hφ⟩:=h
  have H:=kg (ι:={i // i≠i₀}) (f:=fun i=>Z1 a (F i)) (g:=fun i=>Z1 b (F i)) (r:=fun i=>Z1 a (ZX (F i₀) (F i))) (s:=fun i=>Z1 b (ZX (F i₀) (F i))) (p:=Z1 a (F i₀)) (q:=Z1 b (F i₀)) (r₀:=Z1 a (ZX (F i₀) (derivative (F i₀)))) (s₀:=Z1 b (ZX (F i₀) (derivative (F i₀)))) (by simpa[natDegree_map_of_leadingCoeff_ne_zero _ (ha i₀ JI)]using Qh) (by simpa[natDegree_map_of_leadingCoeff_ne_zero _ (hb i₀ JI)]using Qh) (fun i x=>TL a ha i x) (fun i x=>TL b hb i x) (TM a (ha i₀ JI)) (TM b (hb i₀ JI)) φ (fun i x=>hφ (.inl i) x) (fun x=>by simpa[J7,Vq]using hφ (.inr (.inr false)) x) (fun i x=>hφ (.inr (.inl i)) x) (fun x=>hφ (.inr (.inr true)) x)
  rw[<-Zi.kf (Equiv.optionSubtypeNe i₀)]
  convert H using 2 <;> rename_i o <;> cases o <;> rfl))
open Classical in
lemma Yy {P:(MvPolynomial σ ℝ)[X]}{y:ℕ}(h:y∈(if P=0 then 0 else {P.natDegree}:Multiset ℕ)):P≠0/\y=P.natDegree:=by
 aesop(add norm-200(by
  split_ifs at h with hP
  ·simp at h
  ·exact⟨hP,Multiset.mem_singleton.1 h⟩))
open Classical in
lemma kE [Fintype ι]{F:ι->(MvPolynomial σ ℝ)[X]}{i₀:ι}(Qh:0<(F i₀).natDegree)(J8:∀i,(F i).natDegree<=(F i₀).natDegree):Multiset.IsDershowitzMannaLT (Qg (J7 F i₀)) (Qg F):=by
 aesop(add norm-200(by
  have JI:F i₀≠0:=ne_zero_of_natDegree_gt Qh
  rw[Vp F i₀]
  simp only[JI,↓reduceIte]
  set X:=∑i:{i // i≠i₀},if F i=0 then (0:Multiset ℕ)else {(F i).natDegree}
  set Y:=(∑ i:{i // i≠i₀},if ZX (F i₀) (F i)=0 then (0:Multiset ℕ)else {(ZX (F i₀) (F i)).natDegree})+((if ZX (F i₀) (derivative (F i₀))=0 then (0:Multiset ℕ)else
                                                                                                        {(ZX (F i₀) (derivative (F i₀))).natDegree})+(if derivative (F i₀)=0 then (0:Multiset ℕ)else {(derivative (F i₀)).natDegree}))
  have hQ:Qg (J7 F i₀)=X+Y:=by
   simp only[Qg,Fintype.sum_sum_type,Fintype.sum_bool,J7,X,Y]
   congr
  refine⟨X,Y,{(F i₀).natDegree},by simp,hQ,by rw[add_comm],fun y hy=>
   ⟨_,Multiset.mem_singleton_self _,?_⟩⟩
  have hd:(derivative (F i₀)).natDegree<(F i₀).natDegree:=natDegree_derivative_lt Qh.ne'
  simp only[Y,Multiset.mem_add,Multiset.mem_sum,Finset.mem_univ,true_and]at hy
  rcases hy with⟨i,hi⟩ | hy | hy
  ·obtain⟨h0,rfl⟩:=Yy hi
   exact(TI _ _ h0).trans_le (J8 i)
  ·obtain⟨h0,rfl⟩:=Yy hy
   exact(TI _ _ h0).trans hd
  ·obtain⟨-,rfl⟩:=Yy hy
   exact hd))
open Classical in
lemma kF [Fintype ι]{F:ι->(MvPolynomial σ ℝ)[X]}{i:ι}(hi:F i≠0):Multiset.IsDershowitzMannaLT (Qg (Function.update F i (F i).eraseLead)) (Qg F):=by
 aesop(add norm-200(by
  rw[Vp F i,Vp _ i,Function.update_self]
  simp only[hi,↓reduceIte]
  have hX:(∑ j:{j // j≠i},if Function.update F i (F i).eraseLead j=0 then (0:Multiset ℕ)else {(Function.update F i (F i).eraseLead j).natDegree})=∑j:{j // j≠i},if F j=0 then (0:Multiset ℕ)else {(F j).natDegree}:=Fintype.sum_congr _ _ fun j=>by rw[Function.update_of_ne j.2]
  rw[hX]
  refine⟨_,_,{(F i).natDegree},by simp,add_comm _ _,add_comm _ _,fun y hy=>
   ⟨_,Multiset.mem_singleton_self _,?_⟩⟩
  obtain⟨h0,rfl⟩:=Yy hy
  exact(eraseLead_natDegree_lt_or_eraseLead_eq_zero (F i)).resolve_right h0))
open Classical in
lemma Xd.kG {F:ι->(MvPolynomial σ ℝ)[X]}{A:Set (σ->ℝ)}{i:ι}(h:Xd (Function.update F i (F i).eraseLead) A)(hA:∀a∈A,MvPolynomial.eval a (F i).leadingCoeff=0):Xd F A:=by
 aesop(add norm-200(by
  refine h.of_imp fun a ha b hb h=>?_
  have e:∀c∈A,(fun j=>Z1 c (Function.update F i (F i).eraseLead j))=fun j=>Z1 c (F j):=fun c hc=>by
   funext j
   by_cases hj:j=i
   ·subst hj
    rw[Function.update_self,kB c _ (hA c hc)]
   ·rw[Function.update_of_ne hj]
  rwa [e a ha,e b hb]at h))
open Classical in
lemma kH [Fintype ι]{F:ι->(MvPolynomial σ ℝ)[X]}{A:Set (σ->ℝ)}{i:ι}(hi:F i≠0){a₀:σ->ℝ}(J9:a₀∈A)(h₀:MvPolynomial.eval a₀ (F i).leadingCoeff=0):(Finset.univ.filter fun j=>F j≠0/\∃a∈A∩{a | MvPolynomial.eval a (F i).leadingCoeff≠0},MvPolynomial.eval a (F j).leadingCoeff=0).card<(Finset.univ.filter fun j=>F j≠0/\∃a∈A,MvPolynomial.eval a (F j).leadingCoeff=0).card:=by
 aesop(add norm-200(by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj=>?_).2 ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hi,a₀,J9,h₀⟩,fun h=>?_⟩)
  ·obtain⟨hj,a,ha,h0⟩:=(Finset.mem_filter.1 hj).2
   exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hj,a,ha.1,h0⟩
  ·obtain⟨-,a,ha,h0⟩:=(Finset.mem_filter.1 h).2
   exact ha.2 h0))
open Classical in
lemma TN [Finite ι](F:ι->(MvPolynomial σ ℝ)[X]){A:Set (σ->ℝ)}(hA:IsSemialgebraic A):Xd F A:=by
 aesop(add norm-200(by
  suffices H:∀m:Multiset ℕ,∀(ι:Type) [Fintype ι] (F:ι->(MvPolynomial σ ℝ)[X]),Qg F=m->∀A,IsSemialgebraic A->Xd F A from
   have:=Fintype.ofFinite ι
   H _ ι F rfl A hA
  intro m
  induction m using (Multiset.wellFounded_isDershowitzMannaLT (α:=ℕ)).induction with
  | _ m IH=>
  intro ι _ F hm
  suffices H:∀n,∀A,IsSemialgebraic A->(Finset.univ.filter fun i=>F i≠0/\∃a∈A,MvPolynomial.eval a (F i).leadingCoeff=0).card<=n->Xd F A from fun A hA=>H _ A hA le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IHn=>
  intro A hA Q0
  by_cases Yz:∃i,F i≠0/\∃a∈A,MvPolynomial.eval a (F i).leadingCoeff=0
  ·obtain⟨i,hi,a₀,J9,h₀⟩:=Yz
   set A₁:=A∩{a | MvPolynomial.eval a (F i).leadingCoeff≠0}
   set A₂:=A∩{a | MvPolynomial.eval a (F i).leadingCoeff=0}
   have kI:IsSemialgebraic A₁:=hA.inter (IsSemialgebraic.ne_zero _)
   have kJ:IsSemialgebraic A₂:=hA.inter (IsSemialgebraic.zero _)
   have kK:A=A₁∪A₂:=by
    ext a
    simp only[A₁,A₂,Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq]
    tauto
   rw[kK]
   refine Xd.union ?_ ?_
   ·exact IHn _ ((kH hi J9 h₀).trans_le Q0) A₁ kI le_rfl
   ·exact(IH _ (hm ▸ kF hi) ι (Function.update F i (F i).eraseLead) rfl A₂ kJ).kG fun _ h=>h.2
  ·push Not at Yz
   by_cases h0:∀i,(F i).natDegree=0
   ·exact Xd.of_natDegree_eq_zero hA h0
   push Not at h0
   obtain⟨j,hj⟩:=h0
   obtain⟨i₀,-,Qh⟩:=Finset.exists_max_image Finset.univ (fun i=>(F i).natDegree) ⟨j,Finset.mem_univ j⟩
   have J8:∀i,(F i).natDegree<=(F i₀).natDegree:=fun i=>Qh i (Finset.mem_univ i)
   have XI:0<(F i₀).natDegree:=(Nat.pos_of_ne_zero hj).trans_le (J8 j)
   exact(IH _ (hm ▸ kE XI J8) _ (J7 F i₀) rfl A hA).of_imp fun a ha b hb h=>
    kC XI (fun i hi=>Yz i hi a ha) (fun i hi=>Yz i hi b hb) h))
end ZO
lemma IsSemialgebraic.TO {τ:Type*}{S:Set (τ->ℝ)}(hS:IsSemialgebraic S):∃(κ:Type) (_:Fintype κ) (P:κ->MvPolynomial τ ℝ) (E:Set (κ->SignType)),S={x | (fun k=>SignType.sign (MvPolynomial.eval x (P k)))∈E}:=by
 aesop(add norm-200(by
  induction hS with
  | pos p=>
   refine⟨Unit,inferInstance,fun _=>p,{v | v ()=1},?_⟩
   ext x
   simp[sign_eq_one_iff]
  | compl _ ih=>
   obtain⟨κ,hκ,P,E,rfl⟩:=ih
   exact⟨κ,hκ,P,Eᶜ,Set.ext fun x=>by simp⟩
  | inter _ _ ih₁ ih₂=>
   obtain⟨κ₁,_,P₁,E₁,rfl⟩:=ih₁
   obtain⟨κ₂,_,P₂,E₂,rfl⟩:=ih₂
   refine⟨κ₁ ⊕ κ₂,inferInstance,Sum.elim P₁ P₂,{v | v∘Sum.inl∈E₁/\v∘Sum.inr∈E₂},?_⟩
   ext x
   simp only[Set.mem_inter_iff,Set.mem_ofPred_eq]
   rfl))
namespace ZO
lemma TP {σ:Type*}(P:MvPolynomial (Option σ) ℝ)(x:Option σ->ℝ):MvPolynomial.eval x P=(Z1 (x∘some) (MvPolynomial.optionEquivLeft ℝ σ P)).eval (x none):=by
 aesop(add norm-200(by
  induction P using MvPolynomial.induction_on with
  | C a=>simp
  | add f g hf hg=>simp[hf,hg]
  | mul_X f n hf=>
   cases n with
   | none=>simp[hf]
   | some i=>simp[hf]))
end ZO
open ZO in
lemma IsSemialgebraic.projection {σ:Type*}{S:Set (Option σ->ℝ)}(hS:IsSemialgebraic S):IsSemialgebraic {a:σ->ℝ | ∃t:ℝ,(fun o=>o.elim t a)∈S}:=by
 aesop(add norm-200(by
  obtain⟨κ,_,P,E,rfl⟩:=hS.TO
  set F:κ->(MvPolynomial σ ℝ)[X]:=fun k=>MvPolynomial.optionEquivLeft ℝ σ (P k)
  have Zs:∀(a:σ->ℝ) (t:ℝ) (k:κ),MvPolynomial.eval (fun o=>o.elim t a) (P k)=(Z1 a (F k)).eval t:=fun a t k=>
   TP (P k) _
  obtain⟨κ',_,C,hC,hU,hP⟩:=TN F (IsSemialgebraic.univ (σ:=σ))
  set T:={a:σ->ℝ | ∃t:ℝ,(fun o=>o.elim t a)∈{x:Option σ->ℝ | (fun k=>SignType.sign (MvPolynomial.eval x (P k)))∈E}}
  have hT:T=⋃j∈{j | ∃a∈C j,a∈T},C j:=by
   ext a
   simp only[Set.mem_iUnion,Set.mem_ofPred_eq,exists_prop]
   refine⟨fun ha=>?_,fun ⟨j,⟨b,hb,t,ht⟩,ha⟩=>?_⟩
   ·obtain⟨j,hj⟩:=Set.mem_iUnion.1 (hU ▸ Set.mem_univ a:a∈⋃j,C j)
    exact⟨j,⟨a,hj,ha⟩,hj⟩
   ·simp only[Set.mem_ofPred_eq,Zs]at ht
    obtain⟨t',Ze⟩:=((hP j b hb a ha).exists_iff (fun k=>SignType.sign ((Z1 b (F k)).eval t))).1 ⟨t,fun _=>rfl⟩
    refine⟨t',?_⟩
    simp only[Set.mem_ofPred_eq,Zs]
    convert ht using 1
    exact funext Ze
  change IsSemialgebraic T
  rw[hT]
  exact IsSemialgebraic.biUnion (Set.toFinite _) fun j _=>hC j))
end OMA.Z0.SA
end
section
open MvPolynomial Topology
namespace OMA.Z0.SA
namespace IsSemialgebraic
variable {σ τ:Type*}
lemma _root_.OMA.Z0.SA.kL {α β:Type*}{P:(Option α->β)->Prop}:(∃ b:Option α->β,P b)↔∃b:α->β,∃t:β,P (fun o=>o.elim t b):=by
 aesop(add norm-200(by
  constructor
  ·rintro⟨b,hb⟩
   refine⟨b∘some,b none,?_⟩
   convert hb using 1
   funext o
   cases o <;> rfl
  ·rintro⟨b,t,h⟩
   exact⟨_,h⟩))
lemma Vr [Finite τ]{S:Set (σ ⊕ τ->ℝ)}(hS:IsSemialgebraic S):IsSemialgebraic {a:σ->ℝ | ∃b:τ->ℝ,Sum.elim a b∈S}:=by
 aesop(add norm-200(by
  revert σ
  refine Finite.induction_empty_option (P:=fun τ=>∀{σ:Type _} {S:Set (σ ⊕ τ->ℝ)},IsSemialgebraic S->IsSemialgebraic {a:σ->ℝ | ∃b:τ->ℝ,Sum.elim a b∈S}) ?_ ?_ ?_ τ
  ·intro α β e h σ S hS
   have YA:IsSemialgebraic ((fun x:σ ⊕ α->ℝ=>x∘Sum.map id e.symm) ⁻¹' S):=preimage_comp _ hS
   convert h YA using 1
   ext a
   simp only[Set.mem_setOf_eq,Set.mem_preimage]
   constructor
   ·rintro⟨b,hb⟩
    refine⟨b∘e,?_⟩
    convert hb using 1
    funext i
    rcases i with i | i <;> simp
   ·rintro⟨b,hb⟩
    refine⟨b∘e.symm,?_⟩
    convert hb using 1
    funext i
    rcases i with i | i <;> simp
  ·intro σ S hS
   have h:=V6 (Sum.elim (fun i=>(X i:MvPolynomial σ ℝ)) (fun e:PEmpty=>e.elim)) hS
   convert h using 1
   ext a
   simp only[Set.mem_setOf_eq,Set.mem_preimage]
   constructor
   ·rintro⟨b,hb⟩
    convert hb using 1
    funext i
    rcases i with i | i
    ·simp[Xt]
    ·exact i.elim
   ·intro h
    refine⟨fun e=>e.elim,?_⟩
    convert h using 1
    funext i
    rcases i with i | i
    ·simp[Xt]
    ·exact i.elim
  ·intro α _ ih σ S hS
   let g:σ ⊕ Option α->Option (σ ⊕ α):=Sum.elim (fun i=>some (Sum.inl i)) (fun o=>o.elim none fun j=>some (Sum.inr j))
   have h₁:IsSemialgebraic ((fun x:Option (σ ⊕ α)->ℝ=>x∘g) ⁻¹' S):=preimage_comp g hS
   convert ih h₁.projection using 1
   ext a
   simp only[Set.mem_setOf_eq,Set.mem_preimage]
   rw[kL]
   refine exists_congr fun b=>exists_congr fun t=>?_
   apply Eq.to_iff
   congr 1
   funext i
   rcases i with i | (_ | j) <;> rfl))
lemma kM [Finite τ]{S:Set (σ ⊕ τ->ℝ)}(hS:IsSemialgebraic S):IsSemialgebraic {a:σ->ℝ | ∀b:τ->ℝ,Sum.elim a b∈S}:=by
 aesop(add norm-200(by
  convert (Vr hS.compl).compl using 1
  ext a
  simp))
lemma Vs [Finite σ][Finite τ](φ:τ->MvPolynomial σ ℝ){S:Set (σ->ℝ)}(hS:IsSemialgebraic S):IsSemialgebraic (Xt φ '' S):=by
 aesop(add norm-200(by
  set G:Set (τ ⊕ σ->ℝ):=(fun z=>z∘Sum.inr) ⁻¹' S∩{z | ∀i,eval z (X (Sum.inl i)-rename Sum.inr (φ i))=0}with hG
  have kN:IsSemialgebraic G:=(preimage_comp _ hS).inter (jw _)
  convert Vr kN using 1
  ext y
  simp only[Set.mem_image,Set.mem_setOf_eq,hG,Set.mem_inter_iff,Set.mem_preimage,map_sub,eval_X,eval_rename,sub_eq_zero]
  constructor
  ·rintro⟨x,hx,rfl⟩
   exact⟨x,by simpa using hx,fun i=>by simp[Function.comp_def]⟩
  ·rintro⟨x,hx,h⟩
   refine⟨x,by simpa using hx,?_⟩
   funext i
   simpa[Function.comp_def]using (h i).symm))
protected lemma closure [Fintype σ]{S:Set (σ->ℝ)}(hS:IsSemialgebraic S):IsSemialgebraic (closure S):=by
 aesop(add norm-200(by
  have key:∀x:σ->ℝ,x∈closure S↔∀ε:Unit->ℝ,0<ε ()->∃y:σ->ℝ,y∈S/\∀i,(x i-y i)^2<ε ():=by
   intro x
   rw[Metric.mem_closure_iff]
   constructor
   ·intro h ε hε
    obtain⟨y,hy,Zc⟩:=h (Real.sqrt (ε ())) (Real.sqrt_pos.2 hε)
    refine⟨y,hy,fun i=>?_⟩
    have:=(dist_pi_lt_iff (Real.sqrt_pos.2 hε)).1 Zc i
    rw[Real.dist_eq]at this
    calc (x i-y i)^2= |x i-y i| ^2:=(sq_abs _).symm
     _<Real.sqrt (ε ())^2:=by gcongr
     _=ε ():=Real.sq_sqrt hε.le
   ·intro h ε hε
    obtain⟨y,hy,Zc⟩:=h (fun _=>ε^2) (by positivity)
    refine⟨y,hy,(dist_pi_lt_iff hε).2 fun i=>?_⟩
    rw[Real.dist_eq]
    exact abs_lt_of_sq_lt_sq (Zc i) hε.le
  set T:Set ((σ ⊕ Unit) ⊕ σ->ℝ):=(fun z=>z∘Sum.inr) ⁻¹' S∩{z | ∀i,eval z ((X (Sum.inl (Sum.inl i))-X (Sum.inr i))^2)<eval z (X (Sum.inl (Sum.inr ())))}
  have hT:IsSemialgebraic T:=by
   refine(preimage_comp _ hS).inter ?_
   simp only[Set.setOf_forall]
   exact iInter fun i=>lt _ _
  set U:Set (σ ⊕ Unit->ℝ):={z | eval z (X (Sum.inr ()))<=0}∪{a | ∃b:σ->ℝ,Sum.elim a b∈T}
  have kO:IsSemialgebraic U:=(nonpos _).union (Vr hT)
  convert kM kO using 1
  ext x
  rw[key]
  simp only[U,T,Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_preimage,eval_X,map_pow,map_sub,Sum.elim_inl,Sum.elim_inr]
  refine forall_congr' fun ε=>?_
  rw[imp_iff_not_or,not_lt]
  rfl))
end IsSemialgebraic
end OMA.Z0.SA
end
section
namespace OMA.Z0.SA
lemma Qi {ι:Type}{S:Set (ι->ℝ)}:OMA.S_mo_291250.IsSemialgebraic S↔IsSemialgebraic S:=by
 aesop(add norm-200(by
  constructor
  ·intro h
   induction h with
   | zero p=>exact IsSemialgebraic.zero p
   | positive p=>exact IsSemialgebraic.pos p
   | compl _ ih=>exact ih.compl
   | inter _ _ h₁ h₂=>exact h₁.inter h₂
   | union _ _ h₁ h₂=>exact h₁.union h₂
  ·intro h
   induction h with
   | pos p=>exact .positive p
   | compl _ ih=>exact ih.compl
   | inter _ _ h₁ h₂=>exact h₁.inter h₂))
def kP {σ τ:Type*}(f:(σ->ℝ)->τ->ℝ)(M:Set (σ->ℝ)):Set (σ ⊕ τ->ℝ):=(fun x=>Sum.elim x (f x)) '' M
namespace IsSemialgebraic
lemma image_comp {σ τ:Type*}[Finite σ][Finite τ](e:τ->σ){S:Set (σ->ℝ)}(hS:IsSemialgebraic S):IsSemialgebraic ((fun x:σ->ℝ=>x∘e) '' S):=by
 aesop(add norm-200(by
  convert Vs (fun i=>(MvPolynomial.X (e i):MvPolynomial σ ℝ)) hS using 2
  ext x i
  simp[Xt]))
section graph
variable {σ τ ρ:Type*} {f:(σ->ℝ)->τ->ℝ} {M:Set (σ->ℝ)}
lemma kQ [Finite σ][Finite τ](hf:IsSemialgebraic (kP f M)){B:Set (τ->ℝ)}(hB:IsSemialgebraic B):IsSemialgebraic (M∩f ⁻¹' B):=by
 aesop(add norm-200(by
  convert image_comp Sum.inl (hf.inter (preimage_comp Sum.inr hB))using 1
  ext y
  constructor
  ·rintro⟨hx,hB⟩
   exact⟨Sum.elim y (f y),⟨⟨y,hx,rfl⟩,hB⟩,rfl⟩
  ·rintro⟨_,⟨⟨x,hx,rfl⟩,hB⟩,rfl⟩
   exact⟨hx,hB⟩))
end graph
end IsSemialgebraic
section statement
open OMA.S_mo_291250 (NashDiffeomorphic Space)
lemma TQ {n:ℕ}{f:Space n->Space n}{M B:Set (Space n)}(hf:OMA.S_mo_291250.IsSemialgebraic (OMA.S_mo_291250.restrictedGraph f M))(hB:OMA.S_mo_291250.IsSemialgebraic B):OMA.S_mo_291250.IsSemialgebraic (M∩f ⁻¹' B):=Qi.2 ((Qi.1 hf).kQ (Qi.1 hB))
end statement
end OMA.Z0.SA
end
section
open Polynomial Filter Topology
namespace OMA.Z0.SA
section kR
variable {ι:Type*} [Fintype ι]
def Z6 (f:ι->ℝ[X]):Finset ℝ:=Finset.univ.biUnion fun i=>(f i).roots.toFinset
lemma JJ {f:ι->ℝ[X]}{x:ℝ}:x∈Z6 f↔∃i,f i≠0/\(f i).eval x=0:=by
 classical
 simp[Z6,mem_roots']
def Zq (f:ι->ℝ[X])(j:ℕ):ℝ:=
 if h:j<(Z6 f).card then (Z6 f).orderEmbOfFin rfl ⟨j,h⟩else 0
lemma TR {f:ι->ℝ[X]}{j:ℕ}(h:(Z6 f).card<=j):Zq f j=0:=by
 aesop(add norm-200(by
  rw[Zq,dite_cond_eq_false (eq_false (not_lt.2 h))]))
lemma Qj {f:ι->ℝ[X]}{k:ℕ}(hk:(Z6 f).card=k)(j:Fin k):Zq f j=(Z6 f).orderEmbOfFin hk j:=by
 aesop(add norm-200(by
  subst hk
  rw[Zq,dite_cond_eq_true (eq_true j.2)]))
lemma Vt {f:ι->ℝ[X]}{j:ℕ}(h:j<(Z6 f).card):Zq f j∈Z6 f:=by
 aesop(add norm-200(by
  rw[Zq,dite_cond_eq_true (eq_true h)]
  exact Finset.orderEmbOfFin_mem _ _ _))
lemma TS {f:ι->ℝ[X]}:StrictMonoOn (Zq f) {j | j<(Z6 f).card}:=by
 aesop(add norm-200(by
  intro j hj j' Xe YB
  simp only[Set.mem_ofPred_eq]at hj Xe
  rw[Zq,dite_cond_eq_true (eq_true hj),Zq,dite_cond_eq_true (eq_true Xe)]
  exact((Z6 f).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 YB)))
lemma Vu {f g:ι->ℝ[X]}(ψ:ℝ ≃o ℝ)(hψ:∀i x,SignType.sign ((f i).eval x)=SignType.sign ((g i).eval (ψ x)))(x:ℝ):x∈Z6 f↔ψ x∈Z6 g:=by
 aesop(add norm-200(by
  have hz:∀i,f i=0↔g i=0:=fun i=>
   ⟨fun h=>Polynomial.funext fun y=>by
    have:=hψ i (ψ.symm y)
    rw[h,eval_zero,sign_zero,eq_comm,sign_eq_zero_iff,ψ.apply_symm_apply]at this
    simpa using this,
   fun h=>Polynomial.funext fun y=>by
    have:=hψ i y
    rw[h,eval_zero,sign_zero,sign_eq_zero_iff]at this
    simpa using this⟩
  have he:∀i,(f i).eval x=0↔(g i).eval (ψ x)=0:=fun i=>by rw[<-sign_eq_zero_iff,hψ i x,sign_eq_zero_iff]
  simp only[JJ,Ne,hz,he]))
lemma TT {f g:ι->ℝ[X]}(ψ:ℝ ≃o ℝ)(hψ:∀i x,SignType.sign ((f i).eval x)=SignType.sign ((g i).eval (ψ x))):Z6 g=(Z6 f).map ψ.toEquiv.toEmbedding:=by
 aesop(add norm-200(by
  ext y
  simp only[Finset.mem_map_equiv]
  rw[Vu ψ hψ]
  simp))
lemma Zi.Vv {f g:ι->ℝ[X]}(H:Zi f g):(Z6 f).card=(Z6 g).card:=by
 aesop(add norm-200(by
  obtain⟨ψ,hψ⟩:=H
  rw[TT ψ hψ,Finset.card_map]))
end kR
lemma kS {p:ℝ[X]}{z:ℝ}{n:ℕ}(hn:n<rootMultiplicity z p):rootMultiplicity z (derivative^[n] p)=rootMultiplicity z p-n:=by
 aesop(add norm-200(by
  induction n with
  | zero=>simp
  | succ n ih=>
   have ih:=ih (by omega)
   have Kp:(derivative^[n] p).IsRoot z:=((rootMultiplicity_pos' ).1 (by omega)).2
   rw[Function.iterate_succ_apply',derivative_rootMultiplicity_of_root Kp,ih]
   omega))
lemma kT {p:ℝ[X]}{z:ℝ}(hp:rootMultiplicity z p=1){ε:ℝ}(hε:0<ε):∃x₁ x₂,z-ε<x₁/\x₁<z/\z<x₂/\x₂<z+ε/\p.eval x₁*p.eval x₂<0:=by
 aesop(add norm-200(by
  have J5:p≠0:=fun h=>by simp[h]at hp
  have Kq:=pow_mul_divByMonic_rootMultiplicity_eq p z
  have hq:=eval_divByMonic_pow_rootMultiplicity_ne_zero z J5
  generalize p /ₘ (X-C z)^rootMultiplicity z p=q at Kq hq
  rw[hp,pow_one]at Kq
  have Zs:∀ᶠ x in 𝓝 z,0<q.eval x*q.eval z:=continuousAt_const.eventually_lt (q.continuous.mul continuous_const).continuousAt (mul_self_pos.2 hq)
  obtain⟨δ,hδ,TV⟩:=Metric.eventually_nhds_iff.1 Zs
  obtain⟨h,hh,Vw⟩:=exists_between (lt_min hε hδ)
  rw[lt_min_iff]at Vw
  have h₁:=TV (y:=z-h) (by simp[Real.dist_eq,abs_of_pos hh,Vw.2])
  have h₂:=TV (y:=z+h) (by simp[Real.dist_eq,abs_of_pos hh,Vw.2])
  refine⟨z-h,z+h,by linarith,by linarith,by linarith,by linarith,?_⟩
  rw[<-Kq,eval_mul,eval_mul]
  simp only[eval_sub,eval_X,eval_C,sub_sub_cancel_left,add_sub_cancel_left]
  have TE:0<q.eval z*q.eval z:=mul_self_pos.2 hq
  have:0<(q.eval (z-h)*q.eval z)*(q.eval (z+h)*q.eval z):=mul_pos h₁ h₂
  nlinarith[mul_pos hh hh]))
section Continuity
variable {T:Type*} [TopologicalSpace T] {ι:Type*} [Fintype ι] {F:ι->T->ℝ[X]}
omit [TopologicalSpace T] [Fintype ι] in
lemma kU (Xv:∀i,∃j,∀a,F j a=derivative (F i a))(i:ι)(n:ℕ):∃j,∀a,F j a=derivative^[n] (F i a):=by
 aesop(add norm-200(by
  induction n with
  | zero=>exact⟨i,fun _=>rfl⟩
  | succ n ih=>
   obtain⟨j,hj⟩:=ih
   obtain⟨j',Xe⟩:=Xv j
   exact⟨j',fun a=>by rw[Xe,hj,Function.iterate_succ_apply']⟩))
lemma kV {a₀:T}(Zv:∀i x,ContinuousAt (fun a=>(F i a).eval x) a₀)(Xv:∀i,∃j,∀a,F j a=derivative (F i a)){z:ℝ}(hz:z∈Z6 fun i=>F i a₀){ε:ℝ}(hε:0<ε):∀ᶠ a in 𝓝 a₀,∃w∈Z6 (fun i=>F i a), |w-z| <ε:=by
 aesop(add norm-200(by
  obtain⟨i,Kr,kW⟩:=JJ.1 hz
  set m:=rootMultiplicity z (F i a₀)
  have hm:0< m:=(rootMultiplicity_pos Kr).2 kW
  obtain⟨j,hj⟩:=kU Xv i (m-1)
  have JK:rootMultiplicity z (F j a₀)=1:=by
   rw[hj,kS (by omega)]
   omega
  obtain⟨x₁,x₂,h₁,Pa,Pb,h₂,kX⟩:=kT JK hε
  have Zs:∀ᶠ a in 𝓝 a₀,(F j a).eval x₁*(F j a).eval x₂<0:=((Zv j x₁).mul (Zv j x₂)).eventually_lt continuousAt_const kX
  filter_upwards [Zs]with a ha
  have kY:SignType.sign ((F j a).eval x₁)≠SignType.sign ((F j a).eval x₂):=by
   rcases mul_neg_iff.1 ha with⟨hp,hn⟩ | ⟨hn,hp⟩
   ·rw[sign_pos hp,sign_neg hn]
    decide
   ·rw[sign_neg hn,sign_pos hp]
    decide
  obtain⟨w,hw,Zz⟩:=Tm _ kY
  have Z7:F j a≠0:=fun h=>by simp[h]at ha
  refine⟨w,JJ.2 ⟨j,Z7,Zz⟩,?_⟩
  rw[Set.uIcc_of_le (by linarith)]at hw
  rw[abs_lt]
  constructor <;> linarith[hw.1,hw.2]))
lemma kZ {C:Set T}(hC:∀a∈C,∀b∈C,Zi (fun i=>F i a) (fun i=>F i b)){a₀:T}(J9:a₀∈C)(Zv:∀i x,ContinuousAt (fun a=>(F i a).eval x) a₀)(Xv:∀i,∃j,∀a,F j a=derivative (F i a))(j:ℕ):ContinuousWithinAt (fun a=>Zq (fun i=>F i a) j) C a₀:=by
 aesop(add norm-200(by
  classical
  set s₀:=Z6 fun i=>F i a₀
  set k:=s₀.card
  have Q0:∀a∈C,(Z6 fun i=>F i a).card=k:=fun a ha=>
   (hC a ha a₀ J9).Vv
  by_cases Ja:k<=j
  ·exact(continuousWithinAt_const (b:=(0:ℝ))).congr (fun a ha=>TR (Q0 a ha ▸ Ja)) (TR Ja)
  push Not at Ja
  refine Metric.tendsto_nhds.2 fun ε hε=>?_
  have hδ:∀ᶠ δ in 𝓝[>] (0:ℝ),δ<ε/\∀z∈s₀,∀z'∈s₀,z<z'->2*δ<z'-z:=by
   refine Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds hε)) ?_
   rw[eventually_all_finset]
   intro z _
   rw[eventually_all_finset]
   intro z' _
   by_cases TW:z<z'
   ·have:∀ᶠ δ in 𝓝 (0:ℝ),2*δ<z'-z:=(continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const (by simpa using TW)
    filter_upwards [nhdsWithin_le_nhds this]with δ hδ _ using hδ
   ·exact Eventually.of_forall fun _ h=>absurd h TW
  obtain⟨δ,⟨y0,JH⟩,Qk⟩:=(hδ.and self_mem_nhdsWithin).exists
  have Qk:(0:ℝ)<δ:=Qk
  have y2:∀ᶠ a in 𝓝 a₀,∀z∈s₀,∃w∈Z6 (fun i=>F i a), |w-z| <δ:=by
   rw[eventually_all_finset]
   exact fun z hz=>kV Zv Xv hz Qk
  filter_upwards [nhdsWithin_le_nhds y2,self_mem_nhdsWithin]with a ha JL
  choose w hw hwz using ha
  set e₀:=s₀.orderEmbOfFin rfl
  let g:Fin k->ℝ:=fun i=>w (e₀ i) (s₀.orderEmbOfFin_mem rfl i)
  have hg:StrictMono g:=fun i i' y3=>by
   have Pd:=JH _ (s₀.orderEmbOfFin_mem rfl i) _ (s₀.orderEmbOfFin_mem rfl i') (e₀.strictMono y3)
   have h₁:=hwz _ (s₀.orderEmbOfFin_mem rfl i)
   have h₂:=hwz _ (s₀.orderEmbOfFin_mem rfl i')
   rw[abs_lt]at h₁ h₂
   simp only[g]
   linarith[h₁.2,h₂.1]
  have Vx:=Finset.orderEmbOfFin_unique (Q0 a JL) (fun i=>hw _ _) hg
  have y4:Zq (fun i=>F i a) j=g ⟨j,Ja⟩:=(Qj (Q0 a JL) ⟨j,Ja⟩).trans (congrFun Vx _).symm
  have y5:Zq (fun i=>F i a₀) j=e₀ ⟨j,Ja⟩:=Qj rfl ⟨j,Ja⟩
  rw[y4,y5,Real.dist_eq]
  exact(hwz _ _).trans y0))
lemma y6 {C:Set T}(hC:∀a∈C,∀b∈C,Zi (fun i=>F i a) (fun i=>F i b))(Zv:∀i x,Continuous (fun a=>(F i a).eval x))(Xv:∀i,∃j,∀a,F j a=derivative (F i a))(j:ℕ):ContinuousOn (fun a=>Zq (fun i=>F i a) j) C:=fun _ ha=>
 kZ hC ha (fun i x=>(Zv i x).continuousAt) Xv j
end Continuity
section Transport
variable {ι:Type*} [Fintype ι]
lemma y7 {f g:ι->ℝ[X]}(ψ:ℝ ≃o ℝ)(hψ:∀i x,SignType.sign ((f i).eval x)=SignType.sign ((g i).eval (ψ x))){j:ℕ}(hj:j<(Z6 f).card):ψ (Zq f j)=Zq g j:=by
 aesop(add norm-200(by
  have Q0:(Z6 g).card=(Z6 f).card:=(Zi.Vv ⟨ψ,hψ⟩).symm
  have hu:=Finset.orderEmbOfFin_unique Q0 (f:=fun i=>ψ ((Z6 f).orderEmbOfFin rfl i)) (fun i=>(Vu ψ hψ _).1 (Finset.orderEmbOfFin_mem _ _ _)) (ψ.strictMono.comp ((Z6 f).orderEmbOfFin rfl).strictMono)
  rw[Qj rfl ⟨j,hj⟩,Qj Q0 ⟨j,hj⟩,<-hu]))
lemma Zi.TX {f g:ι->ℝ[X]}(H:Zi f g)(i:ι){j:ℕ}(hj:j<(Z6 f).card):SignType.sign ((f i).eval (Zq f j))=SignType.sign ((g i).eval (Zq g j)):=by
 aesop(add norm-200(by
  obtain⟨ψ,hψ⟩:=H
  rw[hψ i,y7 ψ hψ hj]))
def Zu (f:ι->ℝ[X])(j:ℕ)(t:ℝ):Prop:=t∉Z6 f/\((Z6 f).filter (·<t)).card=j
lemma Zu.lt_iff_lt {f:ι->ℝ[X]}{j:ℕ}{t t':ℝ}(ht:Zu f j t)(Ze:Zu f j t'){z:ℝ}(hz:z∈Z6 f):z<t↔z<t':=by
 aesop(add norm-200(by
  classical
  have key:∀{t t'},Zu f j t->Zu f j t'->z<t->z<t':=fun {t t'} ht Ze ZG=>by
   by_contra hzt'
   push Not at hzt'
   have ZI:(Z6 f).filter (·<t')⊂(Z6 f).filter (·<t):=by
    refine Finset.ssubset_iff_of_subset (fun x hx=>?_) |>.2 ⟨z,?_,?_⟩
    ·simp only[Finset.mem_filter]at hx ⊢
     exact⟨hx.1,hx.2.trans_le (hzt'.trans ZG.le)⟩
    ·simp[hz,ZG]
    ·simp[hzt']
   simpa[ht.2,Ze.2]using Finset.card_lt_card ZI
  exact⟨key ht Ze,key Ze ht⟩))
lemma Zu.Yu {f:ι->ℝ[X]}{j:ℕ}{t t':ℝ}(ht:Zu f j t)(Ze:Zu f j t')(i:ι):SignType.sign ((f i).eval t)=SignType.sign ((f i).eval t'):=by
 aesop(add norm-200(by
  by_cases hi:f i=0
  ·simp[hi]
  refine JC _ fun x hx ZY=>?_
  have Zb:x∈Z6 f:=JJ.2 ⟨i,hi,ZY⟩
  have YC:x≠t:=fun h=>ht.1 (h ▸ Zb)
  have y8:x≠t':=fun h=>Ze.1 (h ▸ Zb)
  have YD:=ht.lt_iff_lt Ze Zb
  rcases Set.mem_uIcc.1 hx with⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  ·exact absurd (YD.2 (lt_of_le_of_ne h₂ y8)) (not_lt.2 h₁)
  ·exact absurd (YD.1 (lt_of_le_of_ne h₂ YC)) (not_lt.2 h₁)))
lemma y9 {f g:ι->ℝ[X]}(ψ:ℝ ≃o ℝ)(hψ:∀i x,SignType.sign ((f i).eval x)=SignType.sign ((g i).eval (ψ x)))(j:ℕ)(t:ℝ):Zu f j t↔Zu g j (ψ t):=by
 aesop(add norm-200(by
  classical
  have ya:(Z6 g).filter (·<ψ t)=((Z6 f).filter (·<t)).map ψ.toEquiv.toEmbedding:=by
   rw[TT ψ hψ,Finset.filter_map]
   congr 1
   ext x
   simp
  rw[Zu,Zu,ya,Finset.card_map,Vu ψ hψ]))
lemma Zi.yb {f g:ι->ℝ[X]}(H:Zi f g){j:ℕ}{t t':ℝ}(ht:Zu f j t)(Ze:Zu g j t')(i:ι):SignType.sign ((f i).eval t)=SignType.sign ((g i).eval t'):=by
 aesop(add norm-200(by
  obtain⟨ψ,hψ⟩:=H
  rw[hψ i]
  exact((y9 ψ hψ j t).1 ht).Yu Ze i))
lemma yc {f:ι->ℝ[X]}{j:ℕ}(hj:j<=(Z6 f).card){t:ℝ}(h₁:∀_:0<j,Zq f (j-1)<t)(h₂:j<(Z6 f).card->t<=Zq f j):((Z6 f).filter (·<t)).card=j:=by
 aesop(add norm-200(by
  classical
  set s:=Z6 f
  set e:=s.orderEmbOfFin rfl
  have YD:∀i:Fin s.card,e i<t↔(i:ℕ)<j:=fun i=>by
   refine⟨fun hi=>?_,fun Z2=>?_⟩
   ·by_contra Z2
    push Not at Z2
    have:=h₂ (lt_of_le_of_lt Z2 i.2)
    rw[Qj rfl ⟨j,lt_of_le_of_lt Z2 i.2⟩]at this
    exact absurd (hi.trans_le this) (not_lt.2 (e.monotone (Fin.mk_le_mk.2 Z2)))
   ·have:=h₁ (by omega)
    rw[Qj rfl ⟨j-1,lt_of_lt_of_le (Nat.sub_lt (by omega) one_pos) hj⟩]at this
    refine lt_of_le_of_lt (e.monotone ?_) this
    rw[Fin.le_iff_val_le_val]
    dsimp only
    omega
  rw[<-s.map_orderEmbOfFin_univ rfl,Finset.filter_map,Finset.card_map]
  simp[Function.comp_def,show ∀i,s.orderEmbOfFin rfl i<t↔(i:ℕ)<j from YD,Fin.card_filter_val_lt,hj]))
lemma TY {f:ι->ℝ[X]}{j:ℕ}(hj:j<=(Z6 f).card){t:ℝ}(h₁:∀_:0<j,Zq f (j-1)<t)(h₂:j<(Z6 f).card->t<Zq f j):Zu f j t:=by
 aesop(add norm-200(by
  refine⟨fun ht=>?_,yc hj h₁ fun h=>(h₂ h).le⟩
  have:t∈Set.range ((Z6 f).orderEmbOfFin rfl):=by rw[Finset.range_orderEmbOfFin]; exact ht
  obtain⟨i,hi⟩:=this
  rcases lt_or_ge (i:ℕ) j with Z2 | Z2
  ·have:=h₁ (by omega)
   rw[Qj rfl ⟨j-1,by omega⟩,<-hi]at this
   exact absurd this (not_lt.2 (OrderEmbedding.monotone _ (Fin.mk_le_mk.2 (by omega))))
  ·have:=h₂ (lt_of_le_of_lt Z2 i.2)
   rw[Qj rfl ⟨j,lt_of_le_of_lt Z2 i.2⟩,<-hi]at this
   exact absurd this (not_lt.2 (OrderEmbedding.monotone _ (Fin.mk_le_mk.2 Z2)))))
end Transport
section Semialgebraic
open ZO
variable {σ ι:Type*} [Fintype ι] {P:ι->(MvPolynomial σ ℝ)[X]}
lemma yd (Q:(MvPolynomial σ ℝ)[X])(x:ℝ):Continuous fun a:σ->ℝ=>(Z1 a Q).eval x:=by
 aesop(add norm-200(by
  simp only[coe_mapRingHom,eval_map,eval₂_eq_sum,Polynomial.sum_def]
  exact continuous_finsetSum _ fun n _=>(MvPolynomial.continuous_eval _).mul continuous_const))
def Ks (P:ι->(MvPolynomial σ ℝ)[X]):ι×Fin (Finset.univ.sup (fun i=>(P i).natDegree)+2)->(MvPolynomial σ ℝ)[X]:=fun p=>derivative^[p.2] (P p.1)
lemma ye (P:ι->(MvPolynomial σ ℝ)[X]):∀p,∃q,Ks P q=derivative (Ks P p):=by
 aesop(add norm-200(by
  rintro⟨i,n⟩
  by_cases hn:(n:ℕ)+1<Finset.univ.sup (fun i=>(P i).natDegree)+2
  ·exact⟨(i,⟨n+1,hn⟩),by simp[Ks,Function.iterate_succ_apply']⟩
  ·refine⟨(i,n),?_⟩
   have Za:(P i).natDegree<n:=by
    have:=Finset.le_sup (f:=fun i=>(P i).natDegree) (Finset.mem_univ i)
    omega
   simp only[Ks,iterate_derivative_eq_zero Za,derivative_zero]))
end Semialgebraic
end OMA.Z0.SA
end
section
open Polynomial Set Topology
namespace OMA.Z0.SA
abbrev Zx {σ:Type*}(a:σ->ℝ)(t:ℝ):Option σ->ℝ:=fun o=>o.elim t a
lemma TZ {σ:Type*}(a:σ->ℝ)(t:ℝ):Zx a t none=t:=rfl
lemma z3 {σ:Type*}(x:Option σ->ℝ):Zx (x∘some) (x none)=x:=by
 funext o
 cases o <;> rfl
lemma YE {σ:Type*}:Continuous fun p:(σ->ℝ)×ℝ=>Zx p.1 p.2:=by
 aesop(add norm-200(by
  refine continuous_pi fun o=>?_
  cases o with
  | none=>exact continuous_snd
  | some i=>exact(continuous_apply i).comp continuous_fst))
lemma z4 {α:Type*}{X S:Set α}(h:∀x∈X,∀y∈X,x∈S->y∈S):X⊆S\/Disjoint X S:=by
 aesop(add norm-200(by
  by_cases hX:∃x∈X,x∈S
  ·obtain⟨x,hx,Kt⟩:=hX
   exact Or.inl fun y hy=>h x hx y hy Kt
  ·push Not at hX
   exact Or.inr (Set.disjoint_left.2 hX)))
end OMA.Z0.SA
end
section
open Polynomial
namespace OMA.Z0.SA
section yf
variable {S ι:Type*} [CommSemiring S] [DecidableEq ι]
lemma yg (s:Finset ι)(g:ι->S[X])(k:ι->ℕ)(hg:∀i∈s,(g i).natDegree<=1):(∏ i∈s,g i^k i).natDegree<=∑i∈s,k i/\(∏ i∈s,g i^k i).coeff (∑ i∈s,k i)=∏i∈s,(g i).coeff 1^k i:=by
 aesop(add norm-200(by
  induction s using Finset.induction_on with
  | empty=>simp
  | insert a s ha IH=>
   obtain⟨IH₁,IH₂⟩:=IH fun i hi=>hg i (Finset.mem_insert_of_mem hi)
   have z5:(g a^k a).natDegree<=k a:=natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (k a) (hg a (by simp)))
   rw[Finset.prod_insert ha,Finset.sum_insert ha,Finset.prod_insert ha]
   refine⟨natDegree_mul_le.trans (add_le_add z5 IH₁),?_⟩
   rw[coeff_mul_add_eq_of_natDegree_le z5 IH₁,IH₂]
   congr 1
   simpa using coeff_pow_of_natDegree_le (m:=k a) (hg a (by simp))))
end yf
variable {K σ:Type*} [Field K]
def XR (v:σ->K)(o:Option σ):(MvPolynomial σ K)[X]:=o.elim Polynomial.X fun i=>C (MvPolynomial.X i)+C (MvPolynomial.C (v i))*Polynomial.X
def Xk (v:σ->K):MvPolynomial (Option σ) K →ₐ[K] (MvPolynomial σ K)[X]:=MvPolynomial.aeval (XR v)
def Ql (v:σ->K)(o:Option σ):K:=o.elim 1 v
lemma yh (v:σ->K)(o:Option σ):(XR v o).natDegree<=1:=by
 aesop(add norm-200(by
  rcases o with _ | i
  ·simp[XR]
  ·simp only[XR,Option.elim_some]
   refine(natDegree_add_le _ _).trans (max_le (by simp) ?_)
   exact(natDegree_C_mul_le _ _).trans (by simp)))
lemma yi (v:σ->K)(o:Option σ):(XR v o).coeff 1=MvPolynomial.C (Ql v o):=by
 aesop(add norm-200(by
  rcases o with _ | i
  ·simp[XR,Ql]
  ·simp[XR,Ql,coeff_C]))
lemma z6 (v:σ->K)(m:Option σ →₀ ℕ)(c:K):(Xk v (MvPolynomial.monomial m c)).natDegree<=m.degree/\(Xk v (MvPolynomial.monomial m c)).coeff m.degree=MvPolynomial.C (c*m.prod fun o k=>Ql v o^k):=by
 aesop(add norm-200(by
  classical
  obtain⟨h₁,h₂⟩:=yg m.support (XR v) m fun o _=>yh v o
  have Za:m.degree=∑o∈m.support,m o:=rfl
  have yj:Xk v (MvPolynomial.monomial m c)=C (MvPolynomial.C c)*∏o∈m.support,XR v o^m o:=by
   rw[Xk,MvPolynomial.aeval_monomial]
   rfl
  rw[yj,Za]
  refine⟨(natDegree_C_mul_le _ _).trans h₁,?_⟩
  rw[coeff_C_mul,h₂]
  simp only[yi,Finsupp.prod,map_mul,map_prod,map_pow]))
lemma yk (v:σ->K)(f:MvPolynomial (Option σ) K):(Xk v f).natDegree<=f.totalDegree:=by
 aesop(add norm-200(by
  conv_lhs=>rw[f.as_sum,map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm=>?_
  exact(z6 v m _).1.trans (MvPolynomial.le_totalDegree hm)))
lemma yl (v:σ->K)(f:MvPolynomial (Option σ) K){n:ℕ}(hn:f.totalDegree<=n):(Xk v f).coeff n=MvPolynomial.C (MvPolynomial.eval (Ql v) (MvPolynomial.homogeneousComponent n f)):=by
 aesop(add norm-200(by
  classical
  conv_lhs=>rw[f.as_sum,map_sum]
  rw[finsetSum_coeff,MvPolynomial.homogeneousComponent_apply,map_sum,map_sum,Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm=>?_
  obtain⟨h₁,h₂⟩:=z6 v m (f.coeff m)
  have ZJ:m.degree<=n:=(MvPolynomial.le_totalDegree hm).trans hn
  split_ifs with h
  ·rw[<-h,h₂,MvPolynomial.eval_monomial]
  ·exact coeff_eq_zero_of_natDegree_lt (h₁.trans_lt (lt_of_le_of_ne ZJ h))))
lemma ym {τ:Type*}{f:MvPolynomial τ K}(hf:f≠0):MvPolynomial.homogeneousComponent f.totalDegree f≠0:=by
 aesop(add norm-200(by
  classical
  obtain⟨m,hm,yn⟩:=Finset.exists_mem_eq_sup f.support (MvPolynomial.support_eq_empty.not.2 hf |> Finset.nonempty_iff_ne_empty.2) fun s=>s.sum fun _ e=>e
  intro h
  have:MvPolynomial.coeff m (MvPolynomial.homogeneousComponent f.totalDegree f)=0:=by rw[h,MvPolynomial.coeff_zero]
  rw[MvPolynomial.coeff_homogeneousComponent,if_pos (by rw[MvPolynomial.totalDegree,yn]; rfl)]at this
  exact(MvPolynomial.mem_support_iff.1 hm) this))
lemma yo {τ:Type*}[Fintype τ]{h:MvPolynomial τ K}{n:ℕ}(hh:h.IsHomogeneous n)(t:K)(y:τ->K):MvPolynomial.eval (t•y) h=t^n*MvPolynomial.eval y h:=by
 aesop(add norm-200(by
  rw[MvPolynomial.eval_eq,MvPolynomial.eval_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm=>?_
  have Za:∑i∈m.support,m i=n:=by
   have:=hh (MvPolynomial.mem_support_iff.1 hm)
   simpa[Finsupp.weight_apply,Finsupp.sum]using this
  simp only[Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Za]
  ring))
lemma yp [Infinite K][Fintype σ]{f:MvPolynomial (Option σ) K}(hf:f≠0):∃v:σ->K,∃c:K,c≠0/\(Xk v f).natDegree=f.totalDegree/\(Xk v f).leadingCoeff=MvPolynomial.C c:=by
 aesop(add norm-200(by
  set h:=MvPolynomial.homogeneousComponent f.totalDegree f
  have hh:h.IsHomogeneous f.totalDegree:=MvPolynomial.homogeneousComponent_isHomogeneous _ _
  have Z7:h*MvPolynomial.X none≠0:=mul_ne_zero (ym hf) (MvPolynomial.X_ne_zero _)
  obtain⟨x,hx⟩:∃x,MvPolynomial.eval x (h*MvPolynomial.X none)≠0:=by
   by_contra! H
   exact Z7 (MvPolynomial.funext fun x=>by simp[H x])
  rw[map_mul,MvPolynomial.eval_X]at hx
  obtain⟨z7,yq⟩:=mul_ne_zero_iff.1 hx
  set v:σ->K:=fun i=>(x none)⁻¹*x (some i)
  have yr:x=x none•Ql v:=by
   funext o
   rcases o with _ | i
   ·simp[Ql]
   ·simp[Ql,v,yq]
  have hc:MvPolynomial.eval (Ql v) h≠0:=by
   intro h0
   rw[yr,yo hh,h0,mul_zero]at z7
   exact z7 rfl
  have Ku:=yl v f le_rfl
  have Za:(Xk v f).natDegree=f.totalDegree:=by
   refine le_antisymm (yk v f) (le_natDegree_of_ne_zero ?_)
   rw[Ku]
   exact(map_ne_zero_iff _ (MvPolynomial.C_injective σ K)).2 hc
  refine⟨v,_,hc,Za,?_⟩
  rw[leadingCoeff,Za,Ku]))
lemma ys {τ:Type*}{a b:MvPolynomial τ K}{c:K}(hc:c≠0)(h:a*b=MvPolynomial.C c):∃c':K,c'≠0/\a=MvPolynomial.C c':=by
 aesop(add norm-200(by
  have Zd:a*b≠0:=by rw[h]; exact(map_ne_zero_iff _ (MvPolynomial.C_injective τ K)).2 hc
  have ha:a≠0:=left_ne_zero_of_mul Zd
  have hb:b≠0:=right_ne_zero_of_mul Zd
  have Za:=MvPolynomial.totalDegree_mul_of_isDomain ha hb
  rw[h,MvPolynomial.totalDegree_C]at Za
  have z8:a=MvPolynomial.C (a.coeff 0):=MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (by omega)
  refine⟨_,fun h0=>ha ?_,z8⟩
  rw[z8,h0,map_zero]))
lemma yt [Infinite K][Fintype σ]{ι:Type*}(s:Finset ι){f:ι->MvPolynomial (Option σ) K}(hf:∀j∈s,f j≠0):∃v:σ->K,∀j∈s,∃c:K,c≠0/\(Xk v (f j)).leadingCoeff=MvPolynomial.C c:=by
 aesop(add norm-200(by
  classical
  obtain⟨v,c,hc,-,X3⟩:=yp (Finset.prod_ne_zero_iff.2 hf)
  refine⟨v,fun j hj=>?_⟩
  rw[map_prod,leadingCoeff_prod,<-Finset.mul_prod_erase s _ hj]at X3
  exact ys hc X3))
end OMA.Z0.SA
end
section
open Polynomial Set
namespace OMA.Z0.SA
open ZO
variable {σ:Type*}
lemma yu (v:σ->ℝ)(f:MvPolynomial (Option σ) ℝ)(a:σ->ℝ)(t:ℝ):(Z1 a (Xk v f)).eval t=MvPolynomial.eval (Zx (a+t•v) t) f:=by
 aesop(add norm-200(by
  induction f using MvPolynomial.induction_on with
  | C c=>simp[Xk]
  | add p q hp hq=>simp only[map_add,eval_add,hp,hq]
  | mul_X p o hp=>
   rw[map_mul,map_mul,eval_mul,hp,map_mul]
   congr 1
   rcases o with _ | i
   ·simp[Xk,XR,Zx]
   ·simp[Xk,XR,Zx]
    ring))
def QJ (F:(MvPolynomial σ ℝ)[X])(c:ℝ)(a:σ->ℝ):ℝ:=1+∑i∈Finset.range F.natDegree, |MvPolynomial.eval a (F.coeff i)| / |c|
lemma yv (F:(MvPolynomial σ ℝ)[X])(c:ℝ):Continuous (QJ F c):=by
 aesop(add norm-200(by
  unfold QJ
  exact continuous_const.add (continuous_finsetSum _ fun i _=>
   ((MvPolynomial.continuous_eval _).abs).div_const _)))
lemma Vy {F:(MvPolynomial σ ℝ)[X]}{c:ℝ}(hc:c≠0)(hF:F.leadingCoeff=MvPolynomial.C c)(a:σ->ℝ):(Z1 a F).natDegree=F.natDegree/\(Z1 a F).leadingCoeff=c:=by
 aesop(add norm-200(by
  have Z7:MvPolynomial.eval a F.leadingCoeff≠0:=by simpa[hF]using hc
  have Za:(Z1 a F).natDegree=F.natDegree:=natDegree_map_of_leadingCoeff_ne_zero _ Z7
  refine⟨Za,?_⟩
  rw[leadingCoeff,Za]
  simpa[hF]using congrArg (MvPolynomial.eval a) hF))
lemma yw {F:(MvPolynomial σ ℝ)[X]}{c:ℝ}(hc:c≠0)(hF:F.leadingCoeff=MvPolynomial.C c){a:σ->ℝ}{t:ℝ}(ht:(Z1 a F).eval t=0): |t| <QJ F c a:=by
 aesop(add norm-200(by
  obtain⟨Za,X3⟩:=Vy hc hF a
  have hp:Z1 a F≠0:=fun h=>hc (by rw[<-X3,h,leadingCoeff_zero])
  have h:=IsRoot.norm_lt_cauchyBound hp ht
  rw[<-NNReal.coe_lt_coe,coe_nnnorm,Real.norm_eq_abs]at h
  refine h.trans_le ?_
  rw[cauchyBound,Za,X3,QJ,NNReal.coe_add,NNReal.coe_one,add_comm,NNReal.coe_div,coe_nnnorm,Real.norm_eq_abs]
  have Pe:(((Finset.range F.natDegree).sup fun i=>‖(Z1 a F).coeff i‖₊:NNReal):ℝ)<=∑i∈Finset.range F.natDegree, |MvPolynomial.eval a (F.coeff i)| :=by
   have h0:0<=∑i∈Finset.range F.natDegree, |MvPolynomial.eval a (F.coeff i)| :=Finset.sum_nonneg fun _ _=>abs_nonneg _
   refine(NNReal.coe_le_coe.2 (Finset.sup_le (f:=fun i=>‖(Z1 a F).coeff i‖₊) (a:=Real.toNNReal _) fun i hi=>?_)).trans (Real.coe_toNNReal _ h0).le
   rw[Real.le_toNNReal_iff_coe_le h0,coe_nnnorm,Real.norm_eq_abs]
   have:(Z1 a F).coeff i=MvPolynomial.eval a (F.coeff i):=by simp
   rw[this]
   exact Finset.single_le_sum (f:=fun i=> |MvPolynomial.eval a (F.coeff i)|) (fun _ _=>abs_nonneg _) hi
  simp_rw[div_eq_mul_inv,<-Finset.sum_mul]
  gcongr))
end OMA.Z0.SA
end
section
open Set Filter Topology Metric Polynomial
namespace OMA.Z0.SA
lemma yx {X:Type*}[TopologicalSpace X]{f:X->ℝ}{C:Set X}{b:X}(hb:b∈closure C)(hf:ContinuousOn f C)(Vz:∀s∈𝓝[C] b,∃t∈𝓝[C] b,t⊆s/\t⊆C/\IsPreconnected t){M:ℝ}(hM:∀ᶠ a in 𝓝[C] b, |f a| <=M){Z:Set ℝ}(hZ:Z.Finite)(Xl:∀y,MapClusterPt y (𝓝[C] b) f->y∈Z):∃y∈Z,Tendsto f (𝓝[C] b) (𝓝 y):=by
 aesop(add norm-200(by
  haveI:(𝓝[C] b).NeBot:=mem_closure_iff_nhdsWithin_neBot.1 hb
  have hK:IsCompact (Icc (-M) M):=isCompact_Icc
  have z9:∀ᶠ a in 𝓝[C] b,f a∈Icc (-M) M:=hM.mono fun a ha=>abs_le.1 ha
  obtain⟨y,-,hy⟩:=hK.exists_mapClusterPt (tendsto_principal.2 z9)
  have za:∀y₁ y₂,MapClusterPt y₁ (𝓝[C] b) f->MapClusterPt y₂ (𝓝[C] b) f->y₁<y₂->False:=by
   intro y₁ y₂ h₁ h₂ VA
   obtain⟨c,hc,yy⟩:(Ioo y₁ y₂ \ Z).Nonempty:=((Ioo_infinite VA).diff hZ).nonempty
   have Qn:¬MapClusterPt c (𝓝[C] b) f:=fun h=>yy (Xl c h)
   rw[mapClusterPt_iff_frequently]at Qn
   push Not at Qn
   obtain⟨s,hs,Zs⟩:=Qn
   obtain⟨t,ht,ZA,yz,yA⟩:=Vz _ (Zs.and self_mem_nhdsWithin)
   have himg:IsPreconnected (f '' t):=yA.image f (hf.mono yz)
   obtain⟨a₁,yB,yC⟩:=(((mapClusterPt_iff_frequently.1 h₁) _ (Iio_mem_nhds hc.1)).and_eventually ht).exists
   obtain⟨a₂,yD,yE⟩:=(((mapClusterPt_iff_frequently.1 h₂) _ (Ioi_mem_nhds hc.2)).and_eventually ht).exists
   obtain⟨a,Jb,Jc⟩:=himg.Icc_subset (mem_image_of_mem f yC) (mem_image_of_mem f yE) ⟨le_of_lt yB,le_of_lt yD⟩
   exact(ZA Jb).1 (Jc ▸ mem_of_mem_nhds hs)
  refine⟨y,Xl y hy,hK.tendsto_nhds_of_unique_mapClusterPt z9 fun y' _ Z3=>?_⟩
  rcases lt_trichotomy y' y with h | h | h
  ·exact(za _ _ Z3 hy h).elim
  ·exact h
  ·exact(za _ _ hy Z3 h).elim))
lemma Convex.yF {E:Type*}[SeminormedAddCommGroup E][NormedSpace ℝ E]{C:Set E}(hC:Convex ℝ C)(b:E):∀s∈𝓝[C] b,∃t∈𝓝[C] b,t⊆s/\t⊆C/\IsPreconnected t:=by
 aesop(add norm-200(by
  intro s hs
  obtain⟨r,hr,YF⟩:=Metric.mem_nhdsWithin_iff.1 hs
  refine⟨ball b r∩C,?_,YF,inter_subset_right,((convex_ball b r).inter hC).isPreconnected⟩
  rw[inter_comm]
  exact inter_mem_nhdsWithin C (ball_mem_nhds b hr)))
lemma yG {X:Type*}[TopologicalSpace X]{G:X->ℝ->ℝ}{ξ:X->ℝ}{C:Set X}{b:X}{y:ℝ}(hG:ContinuousWithinAt (Function.uncurry G) (C ×ˢ univ) (b,y))(hξ:∀a∈C,G a (ξ a)=0)(hy:MapClusterPt y (𝓝[C] b) ξ):G b y=0:=by
 aesop(add norm-200(by
  by_contra Z7
  have hW:{w:X×ℝ | G w.1 w.2≠0}∈𝓝[C] b ×ˢ 𝓝 y:=by
   rw[<-nhdsWithin_univ (a:=y),<-nhdsWithin_prod_eq]
   exact hG.eventually_ne Z7
  obtain⟨U,hU,V,hV,yH⟩:=mem_prod_iff.1 hW
  obtain⟨a,⟨yI,yJ⟩,JL⟩:=(((mapClusterPt_iff_frequently.1 hy) V hV).and_eventually hU).and_eventually self_mem_nhdsWithin |>.exists
  exact yH (mk_mem_prod yJ yI) (hξ a JL)))
lemma yK {X:Type*}[TopologicalSpace X]{G:X->ℝ->ℝ}{ξ:X->ℝ}{C:Set X}(hG:ContinuousOn (Function.uncurry G) (closure C ×ˢ univ))(Kv:∀b∈closure C,{y | G b y=0}.Finite)(hξ:ContinuousOn ξ C)(yM:∀a∈C,G a (ξ a)=0)(yN:∀b∈closure C,∃M,∀ᶠ a in 𝓝[C] b, |ξ a| <=M)(Vz:∀b∈closure C,∀s∈𝓝[C] b,∃t∈𝓝[C] b,t⊆s/\t⊆C/\IsPreconnected t):∃g:X->ℝ,ContinuousOn g (closure C)/\EqOn g ξ C/\∀b∈closure C,G b (g b)=0:=by
 aesop(add norm-200(by
  have YG:∀b∈closure C,∃y,G b y=0/\Tendsto ξ (𝓝[C] b) (𝓝 y):=by
   intro b hb
   obtain⟨M,hM⟩:=yN b hb
   obtain⟨y,hy,hT⟩:=yx hb hξ (Vz b hb) hM (Kv b hb) fun y hy=>yG ((hG (b,y) ⟨hb,mem_univ y⟩).mono (prod_mono subset_closure subset_rfl)) yM hy
   exact⟨y,hy,hT⟩
  refine⟨extendFrom C ξ,continuousOn_extendFrom subset_rfl fun b hb=>
   (YG b hb).imp fun _ h=>h.2,fun a ha=>extendFrom_extends hξ a ha,fun b hb=>?_⟩
  obtain⟨y,hy,hT⟩:=YG b hb
  haveI:(𝓝[C] b).NeBot:=mem_closure_iff_nhdsWithin_neBot.1 hb
  rwa [tendsto_nhds_unique (tendsto_extendFrom ⟨y,hT⟩) hT]))
lemma yO {σ:Type*}(F:(MvPolynomial σ ℝ)[X]):Continuous fun w:(σ->ℝ)×ℝ=>(ZO.Z1 w.1 F).eval w.2:=by
 aesop(add norm-200(by
  have h:Continuous fun w:(σ->ℝ)×ℝ=>
   MvPolynomial.eval (Zx w.1 w.2) ((MvPolynomial.optionEquivLeft ℝ σ).symm F):=(MvPolynomial.continuous_eval _).comp YE
  refine h.congr fun w=>?_
  rw[ZO.TP]
  simp only[AlgEquiv.apply_symm_apply]
  rfl))
lemma yP {σ:Type*}{F:(MvPolynomial σ ℝ)[X]}{c:ℝ}(hc:c≠0)(hF:F.leadingCoeff=MvPolynomial.C c)(a:σ->ℝ):{y | (ZO.Z1 a F).eval y=0}.Finite:=by
 aesop(add norm-200(by
  have Z7:ZO.Z1 a F≠0:=by
   intro h
   have:=(Vy hc hF a).2
   rw[h,leadingCoeff_zero]at this
   exact hc this.symm
  exact(ZO.Z1 a F).roots.toFinset.finite_toSet.subset fun y hy=>
   Multiset.mem_toFinset.2 ((mem_roots Z7).2 hy)))
lemma Convex.yQ {E:Type*}[SeminormedAddCommGroup E][NormedSpace ℝ E]{σ:Type*}[Fintype σ]{F:(MvPolynomial σ ℝ)[X]}{c:ℝ}(hc:c≠0)(hF:F.leadingCoeff=MvPolynomial.C c){C:Set E}(hC:Convex ℝ C){Φ:E->σ->ℝ}(hΦ:ContinuousOn Φ (closure C)){ξ:E->ℝ}(hξ:ContinuousOn ξ C)(Jd:∀a∈C,(ZO.Z1 (Φ a) F).eval (ξ a)=0):∃g:E->ℝ,ContinuousOn g (closure C)/\EqOn g ξ C/\∀b∈closure C,(ZO.Z1 (Φ b) F).eval (g b)=0:=by
 aesop(add norm-200(by
  have hG:ContinuousOn (fun w:E×ℝ=>(ZO.Z1 (Φ w.1) F).eval w.2) (closure C ×ˢ univ):=(yO F).comp_continuousOn ((hΦ.comp continuousOn_fst mapsTo_fst_prod).prodMk continuousOn_snd)
  refine yK (G:=fun a t=>(ZO.Z1 (Φ a) F).eval t) hG (fun b _=>yP hc hF (Φ b)) hξ Jd (fun b hb=>?_) (fun b _=>Convex.yF hC b)
  have hB:ContinuousWithinAt (fun a=>QJ F c (Φ a)) (closure C) b:=(yv F c).comp_continuousOn hΦ b hb
  refine⟨QJ F c (Φ b)+1,?_⟩
  have h1:∀ᶠ a in 𝓝[closure C] b,QJ F c (Φ a)<QJ F c (Φ b)+1:=hB.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [nhdsWithin_mono b subset_closure h1,self_mem_nhdsWithin]with a ha JL
  exact((yw hc hF (Jd a JL)).trans ha).le))
end OMA.Z0.SA
end
section
open Set Filter Topology Metric
namespace OMA.Z0.SA
section yS
variable {E:Type*} [AddCommGroup E] [Module ℝ E]
def Z4 (t:Finset E):Set E:={z | ∃w:E->ℝ,(∀ i∈t,0<w i)/\∑i∈t,w i=1/\∑i∈t,w i•i=z}
lemma JM (t:Finset E):Z4 t⊆convexHull ℝ (t:Set E):=by
 aesop(add norm-200(by
  rintro z ⟨w,hw,h1,rfl⟩
  exact Finset.mem_convexHull'.2 ⟨w,fun i hi=>(hw i hi).le,h1,rfl⟩))
lemma VB {t:Finset E}{y z:E}(hy:y∈convexHull ℝ (t:Set E))(hz:z∈Z4 t):openSegment ℝ y z⊆Z4 t:=by
 aesop(add norm-200(by
  obtain⟨v,yT,Kw,rfl⟩:=Finset.mem_convexHull'.1 hy
  obtain⟨w,Zz,ZN,rfl⟩:=hz
  rintro _ ⟨a,b,ha,hb,Zd,rfl⟩
  refine⟨fun i=>a*v i+b*w i,fun i hi=>?_,?_,?_⟩
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (yT i hi)) (mul_pos hb (Zz i hi))
  ·rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,Kw,ZN,mul_one,mul_one,Zd]
  ·simp only[add_smul,mul_smul,Finset.sum_add_distrib,<-Finset.smul_sum]))
lemma JN {t:Finset E}(ht:t.Nonempty):(Z4 t).Nonempty:=by
 aesop(add norm-200(by
  have hc:(0:ℝ)<t.card:=by exact_mod_cast ht.card_pos
  refine⟨∑ i∈t,(t.card:ℝ)⁻¹•i,fun _=>(t.card:ℝ)⁻¹,fun _ _=>inv_pos.2 hc,?_,rfl⟩
  rw[Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hc.ne']))
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
lemma zb {t:Finset E}(ht:t.Nonempty):convexHull ℝ (t:Set E)⊆closure (Z4 t):=by
 aesop(add norm-200(by
  obtain⟨z,hz⟩:=JN ht
  intro y hy
  have h1:y∈closure (openSegment ℝ y z):=segment_subset_closure_openSegment (left_mem_segment ℝ y z)
  exact closure_mono (VB hy hz) h1))
lemma zc (t:Finset E):Convex ℝ (Z4 t):=convex_iff_openSegment_subset.2 fun _ hy _ hz=>
 VB (JM t hy) hz
lemma yU [T2Space E]{t:Finset E}(ht:t.Nonempty):closure (Z4 t)=convexHull ℝ (t:Set E):=((t.finite_toSet.isClosed_convexHull ℝ).closure_subset_iff.2 (JM t)).antisymm (zb ht)
end yS
lemma yV {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]{σ:Type*}[Fintype σ]{F:Polynomial (MvPolynomial σ ℝ)}{c:ℝ}(hc:c≠0)(hF:F.leadingCoeff=MvPolynomial.C c){t:Finset E}(ht:t.Nonempty){Φ:E->σ->ℝ}(hΦ:ContinuousOn Φ (convexHull ℝ (t:Set E))){ξ:E->ℝ}(hξ:ContinuousOn ξ (Z4 t))(Jd:∀a∈Z4 t,(ZO.Z1 (Φ a) F).eval (ξ a)=0):∃g:E->ℝ,ContinuousOn g (convexHull ℝ (t:Set E))/\EqOn g ξ (Z4 t)/\∀b∈convexHull ℝ (t:Set E),(ZO.Z1 (Φ b) F).eval (g b)=0:=by
 aesop(add norm-200(by
  rw[<-yU ht]at hΦ ⊢
  exact Convex.yQ hc hF (zc t) hΦ hξ Jd))
def YH:Prop:=∀(σ:Type) [Fintype σ] (S:Set (σ->ℝ)) (ι:Type) [Finite ι] (A:ι->Set (σ->ℝ)),IsCompact S->IsSemialgebraic S->(∀ j,IsSemialgebraic (A j))->(∀ j,A j⊆S)->∃(ν:Type) (_:Fintype ν) (K:Geometry.SimplicialComplex ℝ (ν->ℝ)) (h:(ν->ℝ)->σ->ℝ),K.faces.Finite/\ContinuousOn h K.space/\InjOn h K.space/\h '' K.space=S/\∀j,∀t∈K.faces,h '' Z4 t⊆A j\/Disjoint (h '' Z4 t) (A j)
end OMA.Z0.SA
end
section
open Set
namespace OMA.Z0.SA
variable {ν:Type*}
def Zk (ν:Type*)[DecidableEq ν]:ν ↪ (ν->ℝ) where
 toFun v:=Pi.single v 1
 inj' a b h:=by
  have:=congrFun h a
  by_contra Zd
  simp[Ne.symm Zd]at this
variable [DecidableEq ν]
lemma yW (v:ν):Zk ν v=Pi.single v 1:=rfl
lemma Kx (v u:ν):Zk ν v u=if u=v then 1 else 0:=by rw[yW,Pi.single_apply]
lemma VC (s:Finset ν)(w:ν->ℝ)(u:ν):(∑ v∈s,w v•Zk ν v) u=if u∈s then w u else 0:=by
 aesop(add norm-200(by
  simp only[Finset.sum_apply,Pi.smul_apply,Kx,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]))
variable [Fintype ν]
lemma zd (s:Finset ν){x:ν->ℝ}(h1:∑v,x v=1)(hs:∀v∉s,x v=0):∑y∈s.map (Zk ν),∑u,y u*x u=1:=by
 aesop(add norm-200(by
  have yX:∑v∈s,x v=1:=by rw[<-h1,<-Finset.sum_subset (Finset.subset_univ s) fun v _ hv=>hs v hv]
  simp only[Finset.sum_map,Kx,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,yX]))
lemma ze (s:Finset ν){x:ν->ℝ}(hs:∀v∉s,x v=0):∑y∈s.map (Zk ν),(∑ u,y u*x u)•y=x:=by
 aesop(add norm-200(by
  funext u
  simp only[Finset.sum_map,Kx,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw[VC]
  split_ifs with h
  ·rfl
  ·exact(hs u h).symm))
lemma Ky (s:Finset ν)(x:ν->ℝ):x∈convexHull ℝ (s.map (Zk ν):Set (ν->ℝ))↔(∀ v,0<=x v)/\∑v,x v=1/\∀v∉s,x v=0:=by
 aesop(add norm-200(by
  rw[Finset.mem_convexHull']
  constructor
  ·rintro⟨w,Zz,ZN,rfl⟩
   simp only[Finset.sum_map]at ZN ⊢
   have Zs:=VC s (fun v=>w (Zk ν v))
   refine⟨fun u=>?_,?_,fun u hu=>?_⟩
   ·rw[Zs]
    split_ifs with h
    exacts [Zz _ (Finset.mem_map_of_mem _ h),le_rfl]
   ·simp only[Zs,Finset.sum_ite_mem,Finset.univ_inter,ZN]
   ·simp[Zs,hu]
  ·rintro⟨h0,h1,hs⟩
   refine⟨fun y=>∑u,y u*x u,fun y hy=>?_,zd s h1 hs,ze s hs⟩
   obtain⟨v,-,rfl⟩:=Finset.mem_map.1 hy
   simpa[Kx]using h0 v))
lemma zf (s:Finset ν)(x:ν->ℝ):x∈Z4 (s.map (Zk ν))↔(∀ v∈s,0<x v)/\∑v,x v=1/\∀v∉s,x v=0:=by
 aesop(add norm-200(by
  constructor
  ·rintro⟨w,Zz,ZN,rfl⟩
   simp only[Finset.sum_map]at ZN ⊢
   have Zs:=VC s (fun v=>w (Zk ν v))
   refine⟨fun u hu=>?_,?_,fun u hu=>?_⟩
   ·simp only[Zs,hu,↓reduceIte]
    exact Zz _ (Finset.mem_map_of_mem _ hu)
   ·simp only[Zs,Finset.sum_ite_mem,Finset.univ_inter,ZN]
   ·simp[Zs,hu]
  ·rintro⟨h0,h1,hs⟩
   refine⟨fun y=>∑u,y u*x u,fun y hy=>?_,zd s h1 hs,ze s hs⟩
   obtain⟨v,hv,rfl⟩:=Finset.mem_map.1 hy
   simpa[Kx]using h0 v hv))
omit [Fintype ν] in
lemma yY (s:Finset ν):AffineIndependent ℝ ((↑):(s.map (Zk ν):Set (ν->ℝ))->ν->ℝ):=by
 aesop(add norm-200(by
  have yZ:LinearIndependent ℝ (Zk ν):=Pi.linearIndependent_single_one ν ℝ
  refine(yZ.affineIndependent ℝ).range.mono ?_
  intro y hy
  obtain⟨v,-,rfl⟩:=Finset.mem_map.1 hy
  exact mem_range_self v))
def YI (Δ:Set (Finset ν))(Z7:∀s∈Δ,s.Nonempty)(Je:∀s∈Δ,∀t⊆s,t.Nonempty->t∈Δ):Geometry.SimplicialComplex ℝ (ν->ℝ) where
 faces:=(fun s=>s.map (Zk ν)) '' Δ
 isRelLowerSet_faces:=by
  rintro _ ⟨s,hs,rfl⟩
  refine⟨(Z7 s hs).map,fun t ZA QK=>?_⟩
  refine⟨t.preimage (Zk ν) (Zk ν).injective.injOn,Je s hs _ ?_ ?_,?_⟩
  ·intro v hv
   rw[Finset.mem_preimage]at hv
   obtain⟨u,hu,w3⟩:=Finset.mem_map.1 (ZA hv)
   exact(Zk ν).injective w3 ▸ hu
  ·obtain⟨y,hy⟩:=QK
   obtain⟨v,-,rfl⟩:=Finset.mem_map.1 (ZA hy)
   exact⟨v,Finset.mem_preimage.2 hy⟩
  ·ext y
   simp only[Finset.mem_map,Finset.mem_preimage]
   refine⟨fun ⟨v,hv,w4⟩=>w4 ▸ hv,fun hy=>?_⟩
   obtain⟨v,-,rfl⟩:=Finset.mem_map.1 (ZA hy)
   exact⟨v,hy,rfl⟩
 indep:=by
  rintro _ ⟨s,-,rfl⟩
  exact yY s
 inter_subset_convexHull:=by
  rintro _ _ ⟨s,-,rfl⟩ ⟨t,-,rfl⟩ x ⟨YJ,YC⟩
  rw[Ky]at YJ YC
  have h:=(Ky (s∩t) x).2 ⟨YJ.1,YJ.2.1,fun v hv=>by
   rw[Finset.mem_inter,not_and_or]at hv
   rcases hv with hv | hv
   exacts [YJ.2.2 v hv,YC.2.2 v hv]⟩
  rwa [Finset.map_inter,Finset.coe_inter]at h
lemma w5 {Δ:Set (Finset ν)}{Z7:∀s∈Δ,s.Nonempty}{Je:∀s∈Δ,∀t⊆s,t.Nonempty->t∈Δ}{t:Finset (ν->ℝ)}:t∈(YI Δ Z7 Je).faces↔∃s∈Δ,s.map (Zk ν)=t:=Iff.rfl
lemma w6 {Δ:Set (Finset ν)}{Z7:∀s∈Δ,s.Nonempty}{Je:∀s∈Δ,∀t⊆s,t.Nonempty->t∈Δ}:(YI Δ Z7 Je).faces.Finite:=(Set.toFinite Δ).image _
end OMA.Z0.SA
end
section
open Set
namespace OMA.Z0.SA
variable {ν:Type*} [Fintype ν] [DecidableEq ν]
def Pf:(Finset ν->ℝ) →ₗ[ℝ] (ν->ℝ) where
 toFun y v:=∑τ,y τ*if v∈τ then ((τ.card:ℝ))⁻¹ else 0
 map_add' y z:=by
  funext v
  simp only[Pi.add_apply,add_mul,Finset.sum_add_distrib]
 map_smul' c y:=by
  funext v
  simp only[Pi.smul_apply,smul_eq_mul,mul_assoc,<-Finset.mul_sum,RingHom.id_apply]
end OMA.Z0.SA
end
section
open Set
namespace OMA.Z0.SA
section Space
variable {ν:Type*} [Fintype ν] [DecidableEq ν]
def ZZ (Δ:Set (Finset ν)):Set (ν->ℝ):=⋃s∈Δ,convexHull ℝ (s.map (Zk ν):Set (ν->ℝ))
@[simp]
lemma VD {Δ:Set (Finset ν)}{Z7:∀s∈Δ,s.Nonempty}{Je:∀s∈Δ,∀t⊆s,t.Nonempty->t∈Δ}:(YI Δ Z7 Je).space=ZZ Δ:=by
 aesop(add norm-200(by
  ext x
  simp only[Geometry.SimplicialComplex.mem_space_iff,w5,ZZ,mem_iUnion,exists_prop]
  constructor
  ·rintro⟨_,⟨s,hs,rfl⟩,hx⟩
   exact⟨s,hs,hx⟩
  ·rintro⟨s,hs,hx⟩
   exact⟨_,⟨s,hs,rfl⟩,hx⟩))
end Space
structure X1 {ν σ:Type*} [DecidableEq ν] (Δ:Set (Finset ν)) (h:(ν->ℝ)->σ->ℝ) (S:Set (σ->ℝ)):Prop where
 nonempty:∀s∈Δ,s.Nonempty
 down_closed:∀s∈Δ,∀t⊆s,t.Nonempty->t∈Δ
 continuousOn:ContinuousOn h (ZZ Δ)
 injOn:InjOn h (ZZ Δ)
 image_eq:h '' ZZ Δ=S
lemma X1.w7 {ν:Type}[Finite ν][DecidableEq ν]{σ:Type*}{Δ:Set (Finset ν)}{h:(ν->ℝ)->σ->ℝ}{S:Set (σ->ℝ)}(hT:X1 Δ h S){ι:Type*}{A:ι->Set (σ->ℝ)}(hA:∀j,∀s∈Δ,h '' Z4 (s.map (Zk ν))⊆A j\/Disjoint (h '' Z4 (s.map (Zk ν))) (A j)):∃(ν':Type) (_:Fintype ν') (K:Geometry.SimplicialComplex ℝ (ν'->ℝ)) (h':(ν'->ℝ)->σ->ℝ),K.faces.Finite/\ContinuousOn h' K.space/\InjOn h' K.space/\h' '' K.space=S/\∀j,∀t∈K.faces,h' '' Z4 t⊆A j\/Disjoint (h' '' Z4 t) (A j):=by
 aesop(add norm-200(by
  have:=Fintype.ofFinite ν
  refine⟨ν,inferInstance,YI Δ hT.nonempty hT.down_closed,h,w6,?_,?_,?_,?_⟩
  ·rw[VD]
   exact hT.continuousOn
  ·rw[VD]
   exact hT.injOn
  ·rw[VD]
   exact hT.image_eq
  ·rintro j _ ⟨s,hs,rfl⟩
   exact hA j s hs))
end OMA.Z0.SA
end
section
open Set Filter Topology
namespace OMA.Z0.SA
section w8
variable {X:Type*} [TopologicalSpace X]
structure Jf (A:Set X) (c:X) (ray:X->ℝ->X):Prop where
 JO:c∈A
 zg:IsCompact (closure A \ A)
 continuousOn:ContinuousOn (fun p:X×ℝ=>ray p.1 p.2) ((closure A \ A) ×ˢ Icc 0 1)
 w9:∀q∈closure A \ A,ray q 0=c
 wa:∀q∈closure A \ A,ray q 1=q
 wb:∀q∈closure A \ A,∀s∈Ico (0:ℝ) 1,ray q s∈A
 zh:∀q∈closure A \ A,∀s∈Ioo (0:ℝ) 1,ray q s≠c
 wc:∀q∈closure A \ A,∀q'∈closure A \ A,∀s∈Ioo (0:ℝ) 1,∀s'∈Ioo (0:ℝ) 1,ray q s=ray q' s'->q=q'/\s=s'
 wd:∀z∈A,z≠c->∃q∈closure A \ A,∃s∈Ioo (0:ℝ) 1,ray q s=z
lemma Jf.we {A:Set X}{c:X}{ray:X->ℝ->X}(h:Jf A c ray){W:Set X}(hW:W∈𝓝 c):∀ᶠ s in 𝓝 (0:ℝ),∀q∈closure A \ A,s∈Icc (0:ℝ) 1->ray q s∈W:=by
 aesop(add norm-200(by
  have key:=h.zg.eventually_forall_of_forall_eventually (P:=fun (s:ℝ) (q:X)=>q∈closure A \ A->s∈Icc (0:ℝ) 1->ray q s∈W) (x₀:=(0:ℝ)) fun q hq=>?_
  ·filter_upwards [key]with s hs q hq hsI using hs q hq hq hsI
  have hc:ContinuousWithinAt (fun p:X×ℝ=>ray p.1 p.2) ((closure A \ A) ×ˢ Icc 0 1) (q,0):=h.continuousOn _ ⟨hq,left_mem_Icc.2 zero_le_one⟩
  have h1:∀ᶠ p in 𝓝[(closure A \ A) ×ˢ Icc 0 1] (q,(0:ℝ)),ray p.1 p.2∈W:=by
   refine hc.eventually_mem ?_
   simpa[h.w9 q hq]using hW
  rw[eventually_nhdsWithin_iff]at h1
  have h2:Tendsto (fun z:ℝ×X=>(z.2,z.1)) (𝓝 ((0:ℝ),q)) (𝓝 (q,(0:ℝ))):=(continuous_snd.prodMk continuous_fst).tendsto' _ _ rfl
  filter_upwards [h2.eventually h1]with z hz hzq hzI
  exact hz ⟨hzq,hzI⟩))
end w8
section wf
variable {X:Type*} [TopologicalSpace X] {κ:Type*} [Fintype κ] [DecidableEq κ]
def X2 (e:κ->Set X)(a b:κ):Prop:=e a⊆closure (e b) \ e b
structure Jg (e:κ->Set X) (center:κ->X) (ray:κ->X->ℝ->X):Prop where
 pairwise_disjoint:Pairwise fun a b=>Disjoint (e a) (e b)
 Xm:∀a,Jf (e a) (center a) (ray a)
 closure_subset:∀a,closure (e a)⊆⋃b,e b
 subset_closure:∀a b,(e b∩closure (e a)).Nonempty->e b⊆closure (e a)
def Kz (e:κ->Set X):Set (Finset κ):={c | c.Nonempty/\IsChain (X2 e) (c:Set κ)}
def ZK (e:κ->Set X)(y:κ->ℝ):Prop:=(∀ a,0<=y a)/\∑a,y a=1/\IsChain (X2 e) {a | y a≠0}
def Xw (e:κ->Set X)(y:κ->ℝ)(a:κ):Prop:=y a≠0/\∀b,y b≠0->b=a\/X2 e b a
open scoped Classical in
def KA (e:κ->Set X)(a:κ):ℕ:=(Finset.univ.filter (X2 e · a)).card
def chainTop [Nonempty κ](e:κ->Set X)(y:κ->ℝ):κ:=Classical.epsilon (Xw e y)
def ZP (a:κ)(y:κ->ℝ):κ->ℝ:=(1-y a)⁻¹•(y-Pi.single a (y a))
def VE [Nonempty κ](e:κ->Set X)(center:κ->X)(ray:κ->X->ℝ->X):ℕ->(κ->ℝ)->X
 | 0,y=>center (chainTop e y)
 | n+1,y=>if y (chainTop e y)=1 then center (chainTop e y)else ray (chainTop e y) (VE e center ray n (ZP (chainTop e y) y)) (1-y (chainTop e y))
def Xf [Nonempty κ](e:κ->Set X)(center:κ->X)(ray:κ->X->ℝ->X)(y:κ->ℝ):X:=VE e center ray (Finset.univ.filter (y ·≠0)).card y
omit [Fintype κ] in
lemma Qp (a:κ)(y:κ->ℝ)(b:κ):ZP a y b=if b=a then 0 else (1-y a)⁻¹*y b:=by
 aesop(add norm-200(by
  by_cases hb:b=a
  ·subst hb
   simp[ZP]
  ·simp[ZP,hb]))
lemma YK {e:κ->Set X}{y:κ->ℝ}:ZK e y↔y∈ZZ (Kz e):=by
 aesop(add norm-200(by
  simp only[ZZ,mem_iUnion,exists_prop,Ky]
  constructor
  ·rintro⟨h0,h1,hc⟩
   refine⟨Finset.univ.filter (y ·≠0),⟨?_,?_⟩,h0,h1,fun v hv=>?_⟩
   ·obtain⟨a,ha⟩:∃a,y a≠0:=by
     by_contra! h
     simp[h]at h1
    exact⟨a,by simp[ha]⟩
   ·exact hc.mono fun a ha=>by simpa using ha
   ·simpa using hv
  ·rintro⟨c,⟨-,hc⟩,h0,h1,X6⟩
   exact⟨h0,h1,hc.mono fun a ha=>of_not_not fun h=>ha (X6 a h)⟩))
omit [DecidableEq κ] in
lemma ZK.exists_ne_zero {e:κ->Set X}{y:κ->ℝ}(hy:ZK e y):∃a,y a≠0:=by
 by_contra! h
 simpa[h]using hy.2.1
omit [DecidableEq κ] in
lemma ZK.le_one {e:κ->Set X}{y:κ->ℝ}(hy:ZK e y)(a:κ):y a<=1:=by
 aesop(add norm-200(by
  rw[<-hy.2.1]
  exact Finset.single_le_sum (fun b _=>hy.1 b) (Finset.mem_univ a)))
omit [Fintype κ] in
lemma zi (a:κ)(y:κ->ℝ)(VF:y a≠1):y=(1-y a)•ZP a y+y a•Pi.single a 1:=by
 aesop(add norm-200(by
  have XI:1-y a≠0:=sub_ne_zero.2 (Ne.symm VF)
  funext b
  simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul,Qp,Pi.single_apply]
  split_ifs with hb
  ·subst hb
   ring
  ·field_simp; ring))
lemma Jh {e:κ->Set X}{y:κ->ℝ}(hy:ZK e y){a:κ}(ha:Xw e y a)(VF:y a≠1):ZK e (ZP a y)/\(∀ b,ZP a y b≠0->X2 e b a)/\(Finset.univ.filter (ZP a y ·≠0)).card+1=(Finset.univ.filter (y ·≠0)).card:=by
 aesop(add norm-200(by
  have Zf:y a<1:=lt_of_le_of_ne (hy.le_one a) VF
  have XI:0<1-y a:=sub_pos.2 Zf
  have YL:∀b,ZP a y b≠0↔b≠a/\y b≠0:=fun b=>by
   rw[Qp]
   split_ifs with hb
   ·simp[hb]
   ·simp[hb,XI.ne']
  refine⟨⟨fun b=>?_,?_,?_⟩,fun b hb=>?_,?_⟩
  ·rw[Qp]; split_ifs
   ·exact le_rfl
   ·exact mul_nonneg (inv_nonneg.2 XI.le) (hy.1 b)
  ·simp only[Qp]
   rw[Finset.sum_ite,Finset.sum_const_zero,zero_add,<-Finset.mul_sum]
   have:∑b∈Finset.univ.filter (fun b=>¬b=a),y b=1-y a:=by
    have wg:Finset.univ.filter (fun b=>¬b=a)=Finset.univ.erase a:=by ext b; simp
    rw[wg]
    have:=Finset.add_sum_erase Finset.univ y (Finset.mem_univ a)
    linarith[hy.2.1]
   rw[this,inv_mul_cancel₀ XI.ne']
  ·exact hy.2.2.mono fun b hb=>((YL b).1 hb).2
  ·obtain⟨Zy,hb⟩:=(YL b).1 hb
   rcases ha.2 b hb with h | h
   ·exact absurd h Zy
   ·exact h
  ·classical
   have:Finset.univ.filter (y ·≠0)=insert a (Finset.univ.filter (ZP a y ·≠0)):=by
    ext b
    simp only[Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,YL]
    by_cases hb:b=a
    ·subst hb; simp[ha.1]
    ·simp[hb]
   rw[this,Finset.card_insert_of_notMem (by simp[YL])]))
namespace Jg
variable [T2Space X] {e:κ->Set X} {center:κ->X} {ray:κ->X->ℝ->X} (H:Jg e center ray)
include H
omit [Fintype κ] [DecidableEq κ] [T2Space X] in
lemma VG (a:κ):¬X2 e a a:=fun h=>
 (h (H.Xm a).JO).2 (H.Xm a).JO
omit [Fintype κ] [DecidableEq κ] in
lemma VH {a b c:κ}(Zd:X2 e a b)(JP:X2 e b c):X2 e a c:=Zd.trans <| sdiff_subset.trans <| closure_minimal JP (H.Xm c).zg.isClosed
omit [Fintype κ] [DecidableEq κ] [T2Space X] in
lemma wh {a b:κ}{q:X}(hq:q∈closure (e a) \ e a)(JQ:q∈e b):X2 e b a:=by
 aesop(add norm-200(by
  have Zy:b≠a:=by rintro rfl; exact hq.2 JQ
  exact fun z hz=>⟨H.subset_closure a b ⟨q,JQ,hq.1⟩ hz,fun JR=>Set.disjoint_left.1 (H.pairwise_disjoint Zy) hz JR⟩))
omit [Fintype κ] [DecidableEq κ] [T2Space X] in
lemma wi {a:κ}{q:X}(hq:q∈closure (e a) \ e a):∃b,X2 e b a/\q∈e b:=by
 aesop(add norm-200(by
  obtain⟨b,hb⟩:=mem_iUnion.1 (H.closure_subset a hq.1)
  exact⟨b,H.wh hq hb,hb⟩))
omit [Fintype κ] [DecidableEq κ] [T2Space X] in
lemma eq_of_mem {a b:κ}{z:X}(ha:z∈e a)(hb:z∈e b):a=b:=by
 aesop(add norm-200(by
  by_contra h
  exact Set.disjoint_left.1 (H.pairwise_disjoint h) ha hb))
omit [DecidableEq κ] in
lemma zj {a b:κ}(h:X2 e a b):KA e a<KA e b:=by
 aesop(add norm-200(by
  classical
  unfold KA
  apply Finset.card_lt_card
  refine⟨fun x hx=>?_,fun ZI=>?_⟩
  ·simp only[Finset.mem_filter,Finset.mem_univ,true_and]at hx ⊢
   exact H.VH hx h
  ·have:a∈Finset.univ.filter (X2 e · b):=by simp[h]
   have:=ZI this
   simp only[Finset.mem_filter,Finset.mem_univ,true_and]at this
   exact H.VG a this))
omit [Fintype κ] [DecidableEq κ] in
lemma wj {y:κ->ℝ}{a a':κ}(ha:Xw e y a)(QD:Xw e y a'):a=a':=by
 aesop(add norm-200(by
  rcases ha.2 a' QD.1 with h | h
  ·exact h.symm
  rcases QD.2 a ha.1 with h' | h'
  ·exact h'
  exact absurd (H.VH h h') (H.VG a')))
omit [DecidableEq κ] in
lemma VI {y:κ->ℝ}(hy:IsChain (X2 e) {a | y a≠0})(Z7:∃a,y a≠0):∃a,Xw e y a:=by
 aesop(add norm-200(by
  classical
  obtain⟨a₀,J9⟩:=Z7
  obtain⟨a,ha,J8⟩:=Finset.exists_max_image (Finset.univ.filter (y ·≠0)) (KA e) ⟨a₀,by simp[J9]⟩
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]at ha J8
  refine⟨a,ha,fun b hb=>?_⟩
  by_cases Zy:b=a
  ·exact Or.inl Zy
  rcases hy hb ha Zy with h | h
  ·exact Or.inr h
  ·exact absurd (H.zj h) (not_lt.2 (J8 b hb))))
variable [Nonempty κ]
omit [DecidableEq κ] in
lemma QL {y:κ->ℝ}(hy:ZK e y):Xw e y (chainTop e y):=Classical.epsilon_spec (H.VI hy.2.2 hy.exists_ne_zero)
omit [DecidableEq κ] in
lemma KB {y:κ->ℝ}(hy:ZK e y){a:κ}(ha:Xw e y a):chainTop e y=a:=H.wj (H.QL hy) ha
lemma JS {y:κ->ℝ}(hy:ZK e y):Xf e center ray y=if y (chainTop e y)=1 then center (chainTop e y)else ray (chainTop e y) (Xf e center ray (ZP (chainTop e y) y)) (1-y (chainTop e y)):=by
 aesop(add norm-200(by
  have ht:=H.QL hy
  obtain⟨n,hn⟩:∃n,(Finset.univ.filter (y ·≠0)).card=n+1:=Nat.exists_eq_add_one.2 (Finset.card_pos.2 ⟨chainTop e y,by simp[ht.1]⟩)
  unfold Xf
  rw[hn,VE]
  split_ifs with h1
  ·rfl
  ·have:=(Jh hy ht h1).2.2
   rw[hn]at this
   rw[show (Finset.univ.filter (ZP (chainTop e y) y ·≠0)).card=n by omega]))
lemma KD {y:κ->ℝ}(hy:ZK e y):Xf e center ray y∈e (chainTop e y):=by
 aesop(add norm-200(by
  induction hn:(Finset.univ.filter (y ·≠0)).card using Nat.strong_induction_on generalizing y with
  | _ n ih=>
  have ht:=H.QL hy
  set a:=chainTop e y
  rw[H.JS hy]
  split_ifs with h1
  ·exact(H.Xm a).JO
  ·obtain⟨Z3,Qf,Q0⟩:=Jh hy ht h1
   have hq:=ih _ (by omega) Z3 rfl
   have hb:=Qf _ (H.QL Z3).1
   refine(H.Xm a).wb _ (hb hq) _ ⟨sub_nonneg.2 (hy.le_one a),?_⟩
   have:=ht.1
   have h0:=hy.1 a
   exact sub_lt_self 1 (lt_of_le_of_ne h0 (Ne.symm this))))
lemma KE {y:κ->ℝ}(hy:ZK e y){a:κ}(ha:∀b,y b≠0->X2 e b a):Xf e center ray y∈closure (e a) \ e a:=ha _ (H.QL hy).1 (H.KD hy)
lemma wk {y y':κ->ℝ}(hy:ZK e y)(Z3:ZK e y')(h:Xf e center ray y=Xf e center ray y'):y=y':=by
 aesop(add norm-200(by
  induction hn:(Finset.univ.filter (y ·≠0)).card using Nat.strong_induction_on generalizing y y' with
  | _ n ih=>
  have ht:=H.QL hy
  have Ze:=H.QL Z3
  have zk:chainTop e y=chainTop e y':=H.eq_of_mem (H.KD hy) (h ▸ H.KD Z3)
  set a:=chainTop e y with ha_def
  have zl:∀z:κ->ℝ,ZK e z->z a=1->z=Pi.single a 1:=by
   intro z hz JR
   funext b
   by_cases hb:b=a
   ·subst hb; simp[JR]
   ·rw[Pi.single_apply,if_neg hb]
    have VJ:∑c∈Finset.univ.erase a,z c=0:=by
     have:=Finset.add_sum_erase Finset.univ z (Finset.mem_univ a)
     rw[hz.2.1,JR]at this; linarith
    exact(Finset.sum_eq_zero_iff_of_nonneg fun c _=>hz.1 c).1 VJ b (by simp[hb])
  have YM:∀z:κ->ℝ,ZK e z->Xw e z a->z a≠1->1-z a∈Ioo (0:ℝ) 1:=fun z hz JR h1=>
   ⟨sub_pos.2 (lt_of_le_of_ne (hz.le_one a) h1),sub_lt_self 1 (lt_of_le_of_ne (hz.1 a) (Ne.symm JR.1))⟩
  have YN:Xw e y' a:=zk ▸ Ze
  rw[H.JS hy,H.JS Z3,<-zk]at h
  by_cases h1:y a=1 <;> by_cases ZQ:y' a=1
  ·rw[zl y hy h1,zl y' Z3 ZQ]
  ·rw[if_pos h1,if_neg ZQ]at h
   obtain⟨X5,Qf,-⟩:=Jh Z3 YN ZQ
   exact absurd h.symm ((H.Xm a).zh _ (H.KE X5 Qf) _ (YM y' Z3 YN ZQ))
  ·rw[if_neg h1,if_pos ZQ]at h
   obtain⟨hz,Zf,-⟩:=Jh hy ht h1
   exact absurd h ((H.Xm a).zh _ (H.KE hz Zf) _ (YM y hy ht h1))
  ·rw[if_neg h1,if_neg ZQ]at h
   obtain⟨hz,Zf,Q0⟩:=Jh hy ht h1
   obtain⟨X5,Qf,-⟩:=Jh Z3 YN ZQ
   obtain⟨hq,hs⟩:=(H.Xm a).wc _ (H.KE hz Zf) _ (H.KE X5 Qf) _ (YM y hy ht h1) _ (YM y' Z3 YN ZQ) h
   have Q1:y a=y' a:=by linarith
   have JT:=ih _ (by omega) hz X5 hq rfl
   rw[zi a y h1,zi a y' ZQ,JT,Q1]))
lemma wl (a:κ){z:X}(hz:z∈e a):∃y,ZK e y/\chainTop e y=a/\Xf e center ray y=z:=by
 aesop(add norm-200(by
  induction hn:KA e a using Nat.strong_induction_on generalizing a z with
  | _ n ih=>
  have YO:ZK e (Pi.single a 1):=by
   refine⟨fun b=>?_,by simp,?_⟩
   ·rw[Pi.single_apply]; split_ifs <;> norm_num
   ·refine Set.Subsingleton.isChain fun b hb b' Xu=>?_
    have h1:b=a:=by by_contra h; simp[Pi.single_apply,h]at hb
    have h2:b'=a:=by by_contra h; simp[Pi.single_apply,h]at Xu
    rw[h1,h2]
  have QM:Xw e (Pi.single a 1) a:=⟨by simp,fun b hb=>by
   by_cases h:b=a
   ·exact Or.inl h
   ·simp[h]at hb⟩
  by_cases XG:z=center a
  ·refine⟨_,YO,H.KB YO QM,?_⟩
   rw[H.JS YO,H.KB YO QM,if_pos (by simp),XG]
  obtain⟨q,hq,s,hs,rfl⟩:=(H.Xm a).wd z hz XG
  obtain⟨b,Zy,JQ⟩:=H.wi hq
  obtain⟨QN,Qq,wm,wn⟩:=ih _ (hn ▸ H.zj Zy) b JQ rfl
  have wo:=wm ▸ H.QL Qq
  have YP:∀c,QN c≠0->X2 e c a:=fun c hc=>by
   rcases wo.2 c hc with h | h
   ·exact h ▸ Zy
   ·exact H.VH h Zy
  have Q1:QN a=0:=of_not_not fun h=>H.VG a (YP a h)
  set y:=s•QN+(1-s)•Pi.single a (1:ℝ)with hy_def
  have KF:∀c,y c=if c=a then 1-s else s*QN c:=fun c=>by
   simp only[hy_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
   split_ifs with h
   ·subst h; rw[Q1]; ring
   ·ring
  have JU:ZK e y:=by
   refine⟨fun c=>?_,?_,?_⟩
   ·rw[KF]; split_ifs
    ·linarith[hs.2]
    ·exact mul_nonneg hs.1.le (Qq.1 c)
   ·simp only[hy_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum,Qq.2.1,Finset.sum_pi_single',Finset.mem_univ,ite_true]
    ring
   ·intro c hc c' ZE zm
    simp only[mem_ofPred_eq,KF]at hc ZE
    by_cases h:c=a <;> by_cases h':c'=a
    ·exact absurd (h.trans h'.symm) zm
    ·rw[if_neg h',mul_ne_zero_iff]at ZE; subst h; exact Or.inr (YP c' ZE.2)
    ·rw[if_neg h,mul_ne_zero_iff]at hc; subst h'; exact Or.inl (YP c hc.2)
    ·rw[if_neg h,mul_ne_zero_iff]at hc
     rw[if_neg h',mul_ne_zero_iff]at ZE
     exact Qq.2.2 hc.2 ZE.2 zm
  have YQ:y a=1-s:=by rw[KF,if_pos rfl]
  have Xn:Xw e y a:=by
   refine⟨by rw[YQ]; linarith[hs.2],fun c hc=>?_⟩
   rw[KF]at hc
   split_ifs at hc with h
   ·exact Or.inl h
   ·exact Or.inr (YP c (right_ne_zero_of_mul hc))
  have zn:=H.KB JU Xn
  refine⟨y,JU,zn,?_⟩
  have h1:y a≠1:=by rw[YQ]; linarith[hs.1]
  have JT:ZP a y=QN:=by
   funext c
   rw[Qp,YQ,KF]
   split_ifs with h
   ·rw[h,Q1]
   ·rw[sub_sub_cancel,<-mul_assoc,inv_mul_cancel₀ hs.1.ne',one_mul]
  rw[H.JS JU,zn,if_neg h1,JT,wn,YQ,sub_sub_cancel]))
lemma wp:∀(c:Finset κ),c.Nonempty->IsChain (X2 e) (c:Set κ)->ContinuousOn (Xf e center ray) {y | (∀ a,0<=y a)/\∑a,y a=1/\∀a∉c,y a=0}:=by
 aesop(add norm-200(by
  intro c
  induction hn:c.card using Nat.strong_induction_on generalizing c with
  | _ n ih=>
  intro Z7 hc
  set T:={y:κ->ℝ | (∀ a,0<=y a)/\∑a,y a=1/\∀a∉c,y a=0}with hT
  have Qr:∀y∈T,ZK e y:=fun y hy=>
   ⟨hy.1,hy.2.1,hc.mono fun a ha=>of_not_not fun h=>ha (hy.2.2 a h)⟩
  obtain⟨a,Jb⟩:=H.VI (y:=fun b=>if b∈c then 1 else 0) (hc.mono fun b hb=>by simpa using hb) (Z7.imp fun b hb=>by simp[hb])
  have Jc:a∈c:=by simpa using Jb.1
  have VK:∀b∈c,b≠a->X2 e b a:=fun b hb Zy=>by
   rcases Jb.2 b (by simp[hb])with h | h
   ·exact absurd h Zy
   ·exact h
  by_cases hca:c={a}
  ·refine Set.Subsingleton.continuousOn (fun y hy y' Z3=>?_) _
   have YR:∀z∈T,z=Pi.single a 1:=fun z hz=>by
    funext b
    by_cases hb:b=a
    ·subst hb
     have:=hz.2.1
     rw[<-Finset.add_sum_erase Finset.univ z (Finset.mem_univ b),Finset.sum_eq_zero fun d hd=>hz.2.2 d (by rw[hca,Finset.mem_singleton]; exact(Finset.mem_erase.1 hd).1)]at this
     simpa using this
    ·rw[Pi.single_apply,if_neg hb]
     exact hz.2.2 b (by rw[hca,Finset.mem_singleton]; exact hb)
   rw[YR y hy,YR y' Z3]
  set c':=c.erase a
  have wq:c'.Nonempty:=by
   obtain⟨b,hb,Zy⟩:∃b∈c,b≠a:=by
    by_contra h
    push Not at h
    exact hca (Finset.eq_singleton_iff_unique_mem.2 ⟨Jc,h⟩)
   exact⟨b,Finset.mem_erase.2 ⟨Zy,hb⟩⟩
  have YS:=ih c'.card (by rw[<-hn]; exact Finset.card_erase_lt_of_mem Jc) c' rfl wq (hc.mono (by simp[c',Finset.coe_erase]))
  set T':={y:κ->ℝ | (∀ a,0<=y a)/\∑a,y a=1/\∀b∉c',y b=0}
  set F:(κ->ℝ)->X:=fun y=>if y a=1 then center a else ray a (Xf e center ray (ZP a y)) (1-y a)with hF
  have YT:∀y∈T,y a≠1->ZP a y∈T':=by
   intro y hy h1
   by_cases h0:y a=0
   ·have:ZP a y=y:=by
     funext b; rw[Qp,h0]; split_ifs with h
     ·rw[h,h0]
     ·simp
    rw[this]
    refine⟨hy.1,hy.2.1,fun b hb=>?_⟩
    by_cases Zy:b=a
    ·rw[Zy,h0]
    ·exact hy.2.2 b fun h=>hb (Finset.mem_erase.2 ⟨Zy,h⟩)
   ·have QM:Xw e y a:=⟨h0,fun b hb=>by
     by_cases Zy:b=a
     ·exact Or.inl Zy
     ·exact Or.inr (VK b (of_not_not fun h=>hb (hy.2.2 b h)) Zy)⟩
    obtain⟨hp,-,-⟩:=Jh (Qr y hy) QM h1
    refine⟨hp.1,hp.2.1,fun b hb=>?_⟩
    rw[Qp]
    split_ifs with Zy
    ·rfl
    ·rw[hy.2.2 b fun h=>hb (Finset.mem_erase.2 ⟨Zy,h⟩),mul_zero]
  have VL:∀y∈T',Xf e center ray y∈closure (e a) \ e a:=by
   intro y hy
   refine H.KE ⟨hy.1,hy.2.1,hc.mono (s:={b | y b≠0}) fun b hb=>?_⟩ fun b hb=>?_
   ·have Xu:b∈c':=of_not_not fun h=>hb (hy.2.2 b h)
    exact Finset.mem_of_mem_erase Xu
   ·have Xu:b∈c':=of_not_not fun h=>hb (hy.2.2 b h)
    exact VK b (Finset.mem_of_mem_erase Xu) (Finset.ne_of_mem_erase Xu)
  have Ji:EqOn (Xf e center ray) F T:=by
   intro y hy
   by_cases h0:y a=0
   ·have h1:y a≠1:=by rw[h0]; norm_num
    have JT:ZP a y=y:=by
     funext b; rw[Qp,h0]; split_ifs with h
     ·rw[h,h0]
     ·simp
    simp only[hF,if_neg h1,JT,h0,sub_zero]
    refine((H.Xm a).wa _ (VL y ?_)).symm
    rw[<-JT]; exact YT y hy h1
   ·have QM:Xw e y a:=⟨h0,fun b hb=>by
     by_cases Zy:b=a
     ·exact Or.inl Zy
     ·exact Or.inr (VK b (of_not_not fun h=>hb (hy.2.2 b h)) Zy)⟩
    rw[H.JS (Qr y hy),H.KB (Qr y hy) QM]
  refine ContinuousOn.congr ?_ Ji
  intro y hy
  by_cases h1:y a=1
  ·have wr:F y=center a:=by simp only[hF,if_pos h1]
   rw[ContinuousWithinAt,wr]
   intro W hW
   have Zs:=(H.Xm a).we hW
   have Zv:Tendsto (fun z:κ->ℝ=>1-z a) (𝓝 y) (𝓝 0):=by
    have:Continuous fun z:κ->ℝ=>1-z a:=continuous_const.sub (continuous_apply a)
    simpa[h1]using this.tendsto y
   have h2:=Zv.eventually Zs
   rw[Filter.mem_map]
   filter_upwards [nhdsWithin_le_nhds h2,self_mem_nhdsWithin]with z hz hzT
   change F z∈W
   by_cases J6:z a=1
   ·simp only[hF,if_pos J6]; exact mem_of_mem_nhds hW
   ·simp only[hF,if_neg J6]
    exact hz _ (VL _ (YT z hzT J6)) ⟨sub_nonneg.2 ((Qr z hzT).le_one a),by linarith[hzT.1 a]⟩
  ·have hU:{z:κ->ℝ | z a≠1}∈𝓝 y:=(isOpen_ne_fun (continuous_apply a) continuous_const).mem_nhds h1
   have hG:ContinuousOn (fun z=>ray a (Xf e center ray (ZP a z)) (1-z a)) (T∩{z | z a≠1}):=by
    have ws:ContinuousOn (ZP a) {z:κ->ℝ | z a≠1}:=by
     intro z hz
     refine(ContinuousAt.continuousWithinAt ?_)
     refine continuousAt_pi.2 fun b=>?_
     simp only[Qp]
     split_ifs
     ·exact continuousAt_const
     ·refine ContinuousAt.mul ?_ (continuous_apply b).continuousAt
      exact((continuous_const.sub (continuous_apply a)).continuousAt).inv₀ (sub_ne_zero.2 (Ne.symm hz))
    have h3:ContinuousOn (fun z=>Xf e center ray (ZP a z)) (T∩{z | z a≠1}):=YS.comp (ws.mono inter_subset_right) fun z hz=>YT z hz.1 hz.2
    refine(H.Xm a).continuousOn.comp (h3.prodMk ((continuous_const.sub (continuous_apply a)).continuousOn)) fun z hz=>?_
    exact⟨VL _ (YT z hz.1 hz.2),
     show (0:ℝ)<=1-z a from sub_nonneg.2 ((Qr z hz.1).le_one a),
     show 1-z a<=(1:ℝ)by linarith[hz.1.1 a]⟩
   have XZ:T∩{z | z a≠1}∈𝓝[T] y:=inter_mem_nhdsWithin T hU
   refine((hG y ⟨hy,h1⟩).mono_of_mem_nhdsWithin XZ).congr_of_eventuallyEq ?_ ?_
   ·filter_upwards [mem_nhdsWithin_of_mem_nhds hU]with z hz
    simp only[hF,if_neg hz]
   ·simp only[hF,if_neg h1]))
end Jg
namespace Jg
variable {σ:Type*} {e:κ->Set (σ->ℝ)} {center:κ->σ->ℝ} {ray:κ->(σ->ℝ)->ℝ->σ->ℝ} [Nonempty κ] (H:Jg e center ray)
include H
lemma wt:X1 (Kz e) (Xf e center ray) (⋃ a,e a)/\∀c∈Kz e,∃a∈c,Xf e center ray '' Z4 (c.map (Zk κ))⊆e a:=by
 aesop(add norm-200(by
  refine⟨⟨fun c hc=>hc.1,fun c hc d YU wu=>⟨wu,hc.2.mono (Finset.coe_subset.2 YU)⟩,?_,fun y hy y' Z3 h=>?_,?_⟩,fun c hc=>?_⟩
  ·have:ZZ (Kz e)=⋃c:Kz e,convexHull ℝ ((c:Finset κ).map (Zk κ):Set (κ->ℝ)):=by rw[ZZ,biUnion_eq_iUnion]
   rw[this]
   refine(locallyFinite_of_finite _).continuousOn_iUnion (fun c=>(Finset.finite_toSet _).isClosed_convexHull ℝ) fun c=>?_
   exact(H.wp c c.2.1 c.2.2).mono fun y hy=>
    (Ky _ _).1 hy
  ·exact H.wk (YK.2 hy) (YK.2 Z3) h
  ·ext z
   constructor
   ·rintro⟨y,hy,rfl⟩
    exact mem_iUnion.2 ⟨_,H.KD (YK.2 hy)⟩
   ·intro hz
    obtain⟨a,ha⟩:=mem_iUnion.1 hz
    obtain⟨y,hy,-,rfl⟩:=H.wl a ha
    exact⟨y,YK.1 hy,rfl⟩
  ·obtain⟨a,Jb⟩:=H.VI (y:=fun b=>if b∈c then 1 else 0) (hc.2.mono fun b hb=>by simpa using hb) (hc.1.imp fun b hb=>by simp[hb])
   have Jc:a∈c:=by simpa using Jb.1
   refine⟨a,Jc,?_⟩
   rintro _ ⟨y,hy,rfl⟩
   obtain⟨h0,h1,X6⟩:=(zf c y).1 hy
   have JU:ZK e y:=⟨fun b=>if hb:b∈c then (h0 b hb).le else (X6 b hb).ge,h1,hc.2.mono fun b hb=>of_not_not fun h=>hb (X6 b h)⟩
   have QM:Xw e y a:=⟨(h0 a Jc).ne',fun b hb=>by
    have JP:b∈c:=of_not_not fun h=>hb (X6 b h)
    simpa[JP]using Jb.2 b (by simp[JP])⟩
   simpa only[H.KB JU QM]using H.KD JU))
end Jg
end wf
section wv
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
structure XS (Q:Set E) (c:E) (μ:E->ℝ):Prop where
 JO:c∈Q
 zo:μ c=0
 nonneg:∀z∈Q,0<=μ z
 le_one:∀z∈Q,μ z<=1
 ww:∀z∈Q,μ z=0->z=c
 JV:∀p∈Q,μ p=1->∀s∈Icc (0:ℝ) 1,c+s•(p-c)∈Q/\μ (c+s•(p-c))=s
 wx:∀z∈Q,μ z≠0->c+(μ z)⁻¹•(z-c)∈Q/\μ (c+(μ z)⁻¹•(z-c))=1
lemma zp {L:Set E}{c:E}(hc:c∈L)(hL:∀z∈L,∀t:ℝ,0<=t->c+t•(z-c)∈L){G:E->ℝ}(hG:∀z,∀t:ℝ,0<=t->G (c+t•(z-c))=t*G z)(YV:∀z∈L,0<=G z)(wy:∀z∈L,G z=0->z=c):XS (L∩{z | G z<=1}) c G:=by
 aesop(add norm-200(by
  have zq:G c=0:=by simpa using hG c 0 le_rfl
  refine⟨⟨hc,by simp[zq]⟩,zq,fun z hz=>YV z hz.1,fun z hz=>hz.2,fun z hz=>wy z hz.1,fun p hp ZR s hs=>?_,fun z hz Jj=>?_⟩
  ·have:=hG p s hs.1
   rw[ZR,mul_one]at this
   exact⟨⟨hL p hp.1 s hs.1,this.trans_le hs.2⟩,this⟩
  ·have XI:0<G z:=lt_of_le_of_ne (YV z hz.1) (Ne.symm Jj)
   have:=hG z (G z)⁻¹ (inv_nonneg.2 XI.le)
   rw[inv_mul_cancel₀ Jj]at this
   exact⟨⟨hL z hz.1 _ (inv_nonneg.2 XI.le),this.le⟩,this⟩))
variable {X:Type*} [TopologicalSpace X] [T2Space X]
omit [NormedSpace ℝ E] in
lemma wz {Q:Set E}(hQ:IsCompact Q){θ:E->X}(hθ:ContinuousOn θ Q)(ZF:InjOn θ Q):ContinuousOn (Function.invFunOn θ Q) (θ '' Q):=by
 aesop(add norm-200(by
  rw[continuousOn_iff_isClosed]
  intro C hC
  refine⟨θ '' (Q∩C),((hQ.inter_right hC).image_of_continuousOn (hθ.mono inter_subset_left)).isClosed,?_⟩
  ext x
  simp only[mem_inter_iff,mem_preimage,mem_image]
  constructor
  ·rintro⟨wA,⟨q,hq,rfl⟩⟩
   exact⟨⟨_,⟨Function.invFunOn_mem (f:=θ) ⟨q,hq,rfl⟩,wA⟩,Function.invFunOn_eq (f:=θ) ⟨q,hq,rfl⟩⟩,q,hq,rfl⟩
  ·rintro⟨⟨p,⟨hp,wB⟩,rfl⟩,-⟩
   rw[ZF.leftInvOn_invFunOn hp]
   exact⟨wB,p,hp,rfl⟩))
lemma XS.zr {Q:Set E}{c:E}{μ:E->ℝ}(hm:XS Q c μ)(hQ:IsCompact Q){θ:E->X}(hθ:ContinuousOn θ Q):closure (θ '' (Q∩{z | μ z<1}))=θ '' Q:=by
 aesop(add norm-200(by
  refine le_antisymm (closure_minimal (image_mono inter_subset_left) (hQ.image_of_continuousOn hθ).isClosed) ?_
  rintro _ ⟨p,hp,rfl⟩
  by_cases ZR:μ p<1
  ·exact subset_closure ⟨p,⟨hp,ZR⟩,rfl⟩
  have VM:μ p=1:=le_antisymm (hm.le_one p hp) (not_lt.1 ZR)
  have Zs:∀ᶠ s in 𝓝[<] (1:ℝ),c+s•(p-c)∈Q∩{z | μ z<1}:=by
   filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)]with s hs
   obtain⟨h1,h2⟩:=hm.JV p hp VM s ⟨hs.1.le,hs.2.le⟩
   exact⟨h1,h2.trans_lt hs.2⟩
  have wC:Tendsto (fun s:ℝ=>c+s•(p-c)) (𝓝[<] 1) (𝓝 p):=by
   have:Continuous fun s:ℝ=>c+s•(p-c):=by fun_prop
   simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have YG:Tendsto (fun s:ℝ=>θ (c+s•(p-c))) (𝓝[<] 1) (𝓝 (θ p)):=(hθ p hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨wC,Zs.mono fun _ h=>h.1⟩)
  exact mem_closure_of_tendsto YG (Zs.mono fun s hs=>⟨_,hs,rfl⟩)))
lemma XS.wD {Q:Set E}{c:E}{μ:E->ℝ}(hm:XS Q c μ)(hQ:IsCompact Q){θ:E->X}(hθ:ContinuousOn θ Q)(ZF:InjOn θ Q):closure (θ '' (Q∩{z | μ z<1})) \ θ '' (Q∩{z | μ z<1})=θ '' (Q∩{z | μ z=1}):=by
 aesop(add norm-200(by
  rw[hm.zr hQ hθ]
  ext x
  constructor
  ·rintro⟨⟨p,hp,rfl⟩,wE⟩
   exact⟨p,⟨hp,le_antisymm (hm.le_one p hp) (not_lt.1 fun h=>wE ⟨p,⟨hp,h⟩,rfl⟩)⟩,rfl⟩
  ·rintro⟨p,⟨hp,ZR⟩,rfl⟩
   refine⟨⟨p,hp,rfl⟩,?_⟩
   rintro⟨q,⟨hq,zs⟩,wF⟩
   rw[ZF hq hp wF]at zs
   simp only[mem_ofPred_eq]at zs ZR
   linarith))
omit [TopologicalSpace X] [T2Space X] in
lemma XS.wG {Q:Set E}{c:E}{μ:E->ℝ}(hm:XS Q c μ){θ:E->X}(ZF:InjOn θ Q){p p':E}(hp:p∈Q)(ZR:μ p=1)(KG:p'∈Q)(VM:μ p'=1){s s':ℝ}(hs:s∈Ioo (0:ℝ) 1)(ZB:s'∈Ioo (0:ℝ) 1)(h:θ (c+s•(p-c))=θ (c+s'•(p'-c))):p=p'/\s=s':=by
 aesop(add norm-200(by
  obtain⟨h1,h2⟩:=hm.JV p hp ZR s ⟨hs.1.le,hs.2.le⟩
  obtain⟨ZQ,Q2⟩:=hm.JV p' KG VM s' ⟨ZB.1.le,ZB.2.le⟩
  have VN:=ZF h1 ZQ h
  obtain rfl:s=s':=by rw[<-h2,<-Q2,VN]
  exact⟨by simpa using smul_right_injective E hs.1.ne' (add_left_cancel VN),rfl⟩))
lemma XS.Xm {Q:Set E}{c:E}{μ:E->ℝ}(hm:XS Q c μ)(hQ:IsCompact Q)(hμ:ContinuousOn μ Q){θ:E->X}(hθ:ContinuousOn θ Q)(ZF:InjOn θ Q):closure (θ '' (Q∩{z | μ z<1}))=θ '' Q/\closure (θ '' (Q∩{z | μ z<1})) \ θ '' (Q∩{z | μ z<1})=θ '' (Q∩{z | μ z=1})/\Jf (θ '' (Q∩{z | μ z<1})) (θ c) (fun q s=>θ (c+s•(Function.invFunOn θ Q q-c))):=by
 aesop(add norm-200(by
  set A:=θ '' (Q∩{z | μ z<1})
  have Xl:closure A=θ '' Q:=hm.zr hQ hθ
  have JW:closure A \ A=θ '' (Q∩{z | μ z=1}):=hm.wD hQ hθ ZF
  set g:=Function.invFunOn θ Q
  have hg:∀q∈closure A \ A,g q∈Q∩{z | μ z=1}/\θ (g q)=q:=by
   intro q hq
   rw[JW]at hq
   obtain⟨p,hp,rfl⟩:=hq
   rw[show g (θ p)=p from ZF.leftInvOn_invFunOn hp.1]
   exact⟨hp,rfl⟩
  refine⟨Xl,JW,⟨⟨c,⟨hm.JO,by simp[hm.zo]⟩,rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  ·rw[JW]
   have wH:IsClosed (Q∩μ ⁻¹' {1}):=hμ.preimage_isClosed_of_isClosed hQ.isClosed isClosed_singleton
   exact(hQ.of_isClosed_subset wH inter_subset_left).image_of_continuousOn (hθ.mono inter_subset_left)
  ·have JX:ContinuousOn g (closure A \ A):=(wz hQ hθ ZF).mono (Xl ▸ sdiff_subset)
   refine hθ.comp (continuousOn_const.add ((continuousOn_snd).smul ((JX.comp continuousOn_fst fun p (hp:p∈(closure A \ A) ×ˢ Icc (0:ℝ) 1)=>hp.1).sub continuousOn_const))) ?_
   intro p hp
   exact(hm.JV _ (hg p.1 hp.1).1.1 (hg p.1 hp.1).1.2 p.2 hp.2).1
  ·exact fun q _=>by simp
  ·exact fun q hq=>by simp[(hg q hq).2]
  ·intro q hq s hs
   obtain⟨h1,h2⟩:=hm.JV _ (hg q hq).1.1 (hg q hq).1.2 s ⟨hs.1,hs.2.le⟩
   exact⟨_,⟨h1,h2.trans_lt hs.2⟩,rfl⟩
  ·intro q hq s hs h
   obtain⟨h1,h2⟩:=hm.JV _ (hg q hq).1.1 (hg q hq).1.2 s ⟨hs.1.le,hs.2.le⟩
   rw[ZF h1 hm.JO h,hm.zo]at h2
   exact hs.1.ne' h2.symm
  ·intro q hq q' KH s hs s' ZB h
   obtain⟨wI,wJ⟩:=hm.wG ZF (hg q hq).1.1 (hg q hq).1.2 (hg q' KH).1.1 (hg q' KH).1.2 hs ZB h
   exact⟨(hg q hq).2.symm.trans ((congrArg θ wI).trans (hg q' KH).2),wJ⟩
  ·rintro _ ⟨w,⟨hw,ZN⟩,rfl⟩ Km
   have Zz:μ w≠0:=fun h=>Km (by rw[hm.ww w hw h])
   obtain⟨hp,ZR⟩:=hm.wx w hw Zz
   set p:=c+(μ w)⁻¹•(w-c)
   have JQ:θ p∈closure A \ A:=JW ▸ ⟨p,⟨hp,ZR⟩,rfl⟩
   refine⟨θ p,JQ,μ w,⟨lt_of_le_of_ne (hm.nonneg w hw) (Ne.symm Zz),ZN⟩,?_⟩
   have Qs:g (θ p)=p:=ZF.leftInvOn_invFunOn hp
   simp only[Qs,p,add_sub_cancel_left,smul_smul,mul_inv_cancel₀ Zz,one_smul,add_sub_cancel]))
end wv
section wK
variable {ν:Type*} [Fintype ν] [DecidableEq ν]
def Z9 (s:Finset ν):Set (ν->ℝ):={y | (∀ u,0<=y u)/\∑u,y u=1/\∀u∉s,y u=0}
def Z8 (s:Finset ν):Set (ν->ℝ):={y | (∀ u∈s,0<y u)/\∑u,y u=1/\∀u∉s,y u=0}
def Xg (s:Finset ν):Set (ν->ℝ):={y | ∑u,y u=1/\∀u∉s,y u=0}
def Zl (s:Finset ν):ν->ℝ:=fun u=>if u∈s then ((s.card:ℝ))⁻¹ else 0
def Xo (s:Finset ν)(hs:s.Nonempty)(y:ν->ℝ):ℝ:=s.sup' hs fun u=>1-s.card*y u
lemma QO (s:Finset ν):Z9 s=convexHull ℝ (s.map (Zk ν):Set (ν->ℝ)):=by
 ext y
 rw[Ky]
 rfl
lemma KI (s:Finset ν):Z8 s=Z4 (s.map (Zk ν)):=by
 ext y
 rw[zf]
 rfl
omit [DecidableEq ν] in
lemma VO (s:Finset ν):IsCompact (Z9 s):=by
 aesop(add norm-200(by
  classical
  rw[QO]
  exact(Finset.finite_toSet _).isCompact_convexHull ℝ))
omit [DecidableEq ν] in
lemma Xx (s:Finset ν):Z8 s⊆Z9 s:=by
 aesop(add norm-200(by
  rintro y ⟨h0,h1,X6⟩
  refine⟨fun u=>?_,h1,X6⟩
  by_cases hu:u∈s
  ·exact(h0 u hu).le
  ·exact(X6 u hu).ge))
omit [DecidableEq ν] in
lemma VP {s:Finset ν}{y:ν->ℝ}(hy:y∈Xg s):∑u∈s,y u=1:=by
 aesop(add norm-200(by
  rw[<-hy.1,<-Finset.sum_subset (Finset.subset_univ s) fun u _ hu=>hy.2 u hu]))
lemma JY (s:Finset ν)(hs:s.Nonempty):Zl s∈Xg s:=by
 aesop(add norm-200(by
  have hc:(s.card:ℝ)≠0:=by exact_mod_cast hs.card_pos.ne'
  refine⟨?_,fun u hu=>by simp[Zl,hu]⟩
  rw[<-Finset.sum_subset (Finset.subset_univ s) fun u _ hu=>by simp[Zl,hu],Finset.sum_congr rfl (g:=fun _=>((s.card:ℝ))⁻¹) fun u hu=>by simp[Zl,hu],Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hc]))
lemma zt {s:Finset ν}(hs:s.Nonempty){z:ν->ℝ}(hz:z∈Xg s)(t:ℝ):Zl s+t•(z-Zl s)∈Xg s:=by
 aesop(add norm-200(by
  have hb:=JY s hs
  refine⟨?_,fun u hu=>?_⟩
  ·simp only[Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_sub_distrib,hb.1,hz.1,sub_self,mul_zero,add_zero]
  ·simp[hb.2 u hu,hz.2 u hu]))
omit [Fintype ν] in
lemma zu {s:Finset ν}(hs:s.Nonempty)(z:ν->ℝ){t:ℝ}(ht:0<=t):Xo s hs (Zl s+t•(z-Zl s))=t*Xo s hs z:=by
 aesop(add norm-200(by
  have hc:(s.card:ℝ)≠0:=by exact_mod_cast hs.card_pos.ne'
  unfold Xo
  rw[Finset.apply_sup'_eq_sup'_comp hs (fun x=>t*x) fun x y=>mul_max_of_nonneg x y ht]
  refine Finset.sup'_congr hs rfl fun u hu=>?_
  simp only[Function.comp,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Zl,if_pos hu]
  field_simp
  ring))
omit [DecidableEq ν] in
lemma VQ {s:Finset ν}(hs:s.Nonempty){y:ν->ℝ}(hy:y∈Xg s):0<=Xo s hs y:=by
 aesop(add norm-200(by
  have hc:(0:ℝ)<s.card:=by exact_mod_cast hs.card_pos
  obtain⟨u,hu,wL⟩:∃u∈s,y u<=(s.card:ℝ)⁻¹:=by
   by_contra! h
   have:=Finset.sum_lt_sum_of_nonempty hs h
   rw[Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hc.ne',VP hy]at this
   exact lt_irrefl _ this
  refine le_trans ?_ (Finset.le_sup' (fun u=>1-s.card*y u) hu)
  have:=mul_le_mul_of_nonneg_left wL hc.le
  rw[mul_inv_cancel₀ hc.ne']at this
  linarith))
lemma zv {s:Finset ν}(hs:s.Nonempty){y:ν->ℝ}(hy:y∈Xg s)(h:Xo s hs y=0):y=Zl s:=by
 aesop(add norm-200(by
  have hc:(0:ℝ)<s.card:=by exact_mod_cast hs.card_pos
  have wM:∀u∈s,(s.card:ℝ)⁻¹<=y u:=fun u hu=>by
   have:=(Finset.sup'_le_iff hs _).1 h.le u hu
   rw[inv_le_iff_one_le_mul₀' hc]
   linarith
  have VJ:∑u∈s,(y u-(s.card:ℝ)⁻¹)=0:=by
   rw[Finset.sum_sub_distrib,VP hy,Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hc.ne',sub_self]
  have h0:=(Finset.sum_eq_zero_iff_of_nonneg fun u hu=>sub_nonneg.2 (wM u hu)).1 VJ
  funext u
  by_cases hu:u∈s
  ·simp only[Zl,if_pos hu]
   linarith[h0 u hu]
  ·simp[Zl,hu,hy.2 u hu]))
omit [Fintype ν] [DecidableEq ν] in
lemma zw {s:Finset ν}(hs:s.Nonempty):Continuous (Xo s hs):=Continuous.finset_sup'_apply hs fun u _=>continuous_const.sub (continuous_const.mul (continuous_apply u))
omit [DecidableEq ν] in
lemma YW {s:Finset ν}(hs:s.Nonempty){y:ν->ℝ}:y∈Xg s∩{y | Xo s hs y<=1}↔y∈Z9 s:=by
 aesop(add norm-200(by
  have hc:(0:ℝ)<s.card:=by exact_mod_cast hs.card_pos
  simp only[mem_inter_iff,mem_ofPred_eq,Xo,Finset.sup'_le_iff,Xg,Z9]
  constructor
  ·rintro⟨⟨h1,X6⟩,ZJ⟩
   refine⟨fun u=>?_,h1,X6⟩
   by_cases hu:u∈s
   ·nlinarith[ZJ u hu]
   ·exact(X6 u hu).ge
  ·rintro⟨h0,h1,X6⟩
   exact⟨⟨h1,X6⟩,fun u _=>by nlinarith[h0 u]⟩))
omit [DecidableEq ν] in
lemma VR {s:Finset ν}(hs:s.Nonempty){y:ν->ℝ}:y∈Xg s/\Xo s hs y<1↔y∈Z8 s:=by
 aesop(add norm-200(by
  have hc:(0:ℝ)<s.card:=by exact_mod_cast hs.card_pos
  simp only[Xo,Finset.sup'_lt_iff,Xg,Z8,mem_ofPred_eq]
  constructor
  ·rintro⟨⟨h1,X6⟩,Zf⟩
   exact⟨fun u hu=>by nlinarith[Zf u hu],h1,X6⟩
  ·rintro⟨h0,h1,X6⟩
   exact⟨⟨h1,X6⟩,fun u hu=>by nlinarith[h0 u hu]⟩))
lemma wN {s:Finset ν}(hs:s.Nonempty):XS (Z9 s) (Zl s) (Xo s hs):=by
 aesop(add norm-200(by
  have h:=zp (L:=Xg s) (JY s hs) (fun z hz t _=>zt hs hz t) (fun z t ht=>zu hs z ht) (fun z hz=>VQ hs hz) (fun _ hz=>zv hs hz)
  have:Xg s∩{z | Xo s hs z<=1}=Z9 s:=Set.ext fun _=>YW hs
  rwa [this]at h))
omit [DecidableEq ν] in
lemma wO {s:Finset ν}(hs:s.Nonempty):Z9 s∩{z | Xo s hs z<1}=Z8 s:=by
 aesop(add norm-200(by
  ext y
  rw[<-VR hs]
  constructor
  ·rintro⟨hy,Zf⟩
   exact⟨⟨hy.2.1,hy.2.2⟩,Zf⟩
  ·rintro⟨hy,Zf⟩
   exact⟨(YW hs).1 ⟨hy,Zf.le⟩,Zf⟩))
def ZS (s F:Finset ν)(y:ν->ℝ):ℝ:=∑u∈s \ F,y u
def Zr (s:Finset ν)(𝓕:Finset (Finset ν))(h𝓕:𝓕.Nonempty)(y:ν->ℝ):ℝ:=𝓕.inf' h𝓕 fun F=>ZS s F y
def XT (s:Finset ν)(hs:s.Nonempty)(𝓕:Finset (Finset ν))(h𝓕:𝓕.Nonempty)(z:(ν->ℝ)×ℝ):ℝ:=max (Xo s hs z.1) (𝓕.sup' h𝓕 fun F=>1+(|z.2| -ZS s F z.1)/ZS s F (Zl s))
def Xh (s:Finset ν)(𝓕:Finset (Finset ν))(h𝓕:𝓕.Nonempty):Set ((ν->ℝ)×ℝ):={z | z.1∈Z9 s/\ |z.2| <=Zr s 𝓕 h𝓕 z.1}
omit [Fintype ν] in
lemma KJ {s F:Finset ν}(JZ:¬s⊆F):0<ZS s F (Zl s):=by
 aesop(add norm-200(by
  obtain⟨u,ZL,VS⟩:=Finset.not_subset.1 JZ
  have hs:s.Nonempty:=⟨u,ZL⟩
  have hc:(0:ℝ)<s.card:=by exact_mod_cast hs.card_pos
  unfold ZS
  refine Finset.sum_pos (fun v hv=>?_) ⟨u,Finset.mem_sdiff.2 ⟨ZL,VS⟩⟩
  simp only[Zl,if_pos (Finset.mem_sdiff.1 hv).1]
  positivity))
lemma wP {s F:Finset ν}{y:ν->ℝ}(hy:y∈Z9 s):0<=ZS s F y:=Finset.sum_nonneg fun u _=>hy.1 u
lemma VT {s:Finset ν}{y:ν->ℝ}(hy:y∈Xg s):ZS s ∅ y=1:=by rw[ZS,Finset.sdiff_empty,VP hy]
lemma wQ {s F:Finset ν}(JZ:¬s⊆F){y:ν->ℝ}(hy:y∈Z8 s):0<ZS s F y:=by
 aesop(add norm-200(by
  obtain⟨u,ZL,VS⟩:=Finset.not_subset.1 JZ
  exact Finset.sum_pos' (fun v hv=>(hy.1 v (Finset.mem_sdiff.1 hv).1).le) ⟨u,Finset.mem_sdiff.2 ⟨ZL,VS⟩,hy.1 u ZL⟩))
omit [Fintype ν] in
lemma wR (s F:Finset ν)(y:ν->ℝ)(t:ℝ):ZS s F (Zl s+t•(y-Zl s))=ZS s F (Zl s)+t*(ZS s F y-ZS s F (Zl s)):=by
 aesop(add norm-200(by
  simp only[ZS,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_sub_distrib]))
variable {s:Finset ν} (hs:s.Nonempty) {𝓕:Finset (Finset ν)} (h𝓕:𝓕.Nonempty) (Xp:∅∈𝓕) (Zw:∀F∈𝓕,¬s⊆F)
include Zw in
lemma wS {z:(ν->ℝ)×ℝ}:z∈{z:(ν->ℝ)×ℝ | z.1∈Xg s}∩{z | XT s hs 𝓕 h𝓕 z<=1}↔z∈Xh s 𝓕 h𝓕:=by
 aesop(add norm-200(by
  simp only[mem_inter_iff,mem_ofPred_eq,XT,max_le_iff,Finset.sup'_le_iff,Xh,Zr,Finset.le_inf'_iff]
  constructor
  ·rintro⟨hz,h1,h2⟩
   refine⟨(YW hs).1 ⟨hz,h1⟩,fun F hF=>?_⟩
   have hβ:=KJ (Zw F hF)
   have:=h2 F hF
   rw[add_le_iff_nonpos_right,div_nonpos_iff]at this
   rcases this with⟨-,h⟩ | ⟨h,-⟩
   ·exact absurd h (not_le.2 hβ)
   ·linarith
  ·rintro⟨hz,h⟩
   refine⟨⟨hz.2.1,hz.2.2⟩,((YW hs).2 hz).2,fun F hF=>?_⟩
   have hβ:=KJ (Zw F hF)
   rw[add_le_iff_nonpos_right]
   exact div_nonpos_of_nonpos_of_nonneg (by linarith[h F hF]) hβ.le))
include Zw in
lemma zx {z:(ν->ℝ)×ℝ}:z∈Xh s 𝓕 h𝓕∩{z | XT s hs 𝓕 h𝓕 z<1}↔z.1∈Z8 s/\ |z.2| <Zr s 𝓕 h𝓕 z.1:=by
 aesop(add norm-200(by
  simp only[mem_inter_iff,mem_ofPred_eq,XT,max_lt_iff,Finset.sup'_lt_iff,Xh,Zr,Finset.lt_inf'_iff]
  constructor
  ·rintro⟨⟨hz,-⟩,h1,h2⟩
   refine⟨(VR hs).1 ⟨⟨hz.2.1,hz.2.2⟩,h1⟩,fun F hF=>?_⟩
   have hβ:=KJ (Zw F hF)
   have:=h2 F hF
   rw[add_lt_iff_neg_left,div_neg_iff]at this
   rcases this with⟨-,h⟩ | ⟨h,-⟩
   ·exact absurd h (not_lt.2 hβ.le)
   ·linarith
  ·rintro⟨hz,h⟩
   refine⟨⟨Xx s hz,(Finset.le_inf'_iff h𝓕 _).2 fun F hF=>(h F hF).le⟩,((VR hs).2 hz).2,fun F hF=>?_⟩
   have hβ:=KJ (Zw F hF)
   rw[add_lt_iff_neg_left]
   exact div_neg_of_neg_of_pos (by linarith[h F hF]) hβ))
include Xp Zw in
lemma wT:XS (Xh s 𝓕 h𝓕) (Zl s,0) (XT s hs 𝓕 h𝓕):=by
 aesop(add norm-200(by
  have h:=zp (L:={z:(ν->ℝ)×ℝ | z.1∈Xg s}) (c:=(Zl s,0)) (JY s hs) (fun z hz t _=>by simpa using zt hs hz t) (G:=XT s hs 𝓕 h𝓕) (fun z t ht=>?_) (fun z hz=>le_trans (VQ hs hz) (le_max_left _ _)) (fun z hz h0=>?_)
  ·have:{z:(ν->ℝ)×ℝ | z.1∈Xg s}∩{z | XT s hs 𝓕 h𝓕 z<=1}=Xh s 𝓕 h𝓕:=Set.ext fun _=>wS hs h𝓕 Zw
   rwa [this]at h
  ·simp only[XT,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,sub_zero,zero_add]
   have h2:(𝓕.sup' h𝓕 fun F=>1+(|t•z.2| -ZS s F (Zl s+t•(z.1-Zl s)))/ZS s F (Zl s))=t*𝓕.sup' h𝓕 (fun F=>1+(|z.2| -ZS s F z.1)/ZS s F (Zl s)):=by
    rw[Finset.apply_sup'_eq_sup'_comp h𝓕 (fun x=>t*x) fun x y=>mul_max_of_nonneg x y ht]
    refine Finset.sup'_congr h𝓕 rfl fun F hF=>?_
    have hβ:=(KJ (Zw F hF)).ne'
    simp only[Function.comp,wR,smul_eq_mul,abs_mul,abs_of_nonneg ht]
    field_simp
    ring
   rw[zu hs _ ht,h2,mul_max_of_nonneg _ _ ht]
  ·unfold XT at h0
   have J6:Xo s hs z.1=0:=le_antisymm (max_le_iff.1 h0.le).1 (VQ hs hz)
   have zy:=zv hs hz J6
   have h2:=(Finset.sup'_le_iff h𝓕 _).1 (max_le_iff.1 h0.le).2 ∅ Xp
   rw[zy,VT (JY s hs)]at h2
   exact Prod.ext zy (abs_nonpos_iff.1 (by linarith))))
include Xp in
lemma wU:IsCompact (Xh s 𝓕 h𝓕):=by
 aesop(add norm-200(by
  refine((VO s).prod (isCompact_Icc (a:=(-1:ℝ)) (b:=1))).of_isClosed_subset ?_ fun z hz=>⟨hz.1,?_⟩
  ·have Zv:Continuous fun z:(ν->ℝ)×ℝ=>Zr s 𝓕 h𝓕 z.1:=(Continuous.finset_inf'_apply h𝓕 fun F _=>
    continuous_finsetSum (s \ F) fun u _=>continuous_apply u).comp continuous_fst
   exact((VO s).isClosed.preimage continuous_fst).inter (isClosed_le (continuous_abs.comp continuous_snd) Zv)
  ·have ZJ:Zr s 𝓕 h𝓕 z.1<=ZS s ∅ z.1:=Finset.inf'_le _ Xp
   rw[VT ⟨hz.1.2.1,hz.1.2.2⟩]at ZJ
   exact abs_le.1 (hz.2.trans ZJ)))
omit [Fintype ν] in
lemma wV:Continuous (XT s hs 𝓕 h𝓕):=by
 aesop(add norm-200(by
  refine((zw hs).comp continuous_fst).max (Continuous.finset_sup'_apply h𝓕 fun F _=>?_)
  refine continuous_const.add (Continuous.div_const ?_ _)
  exact(continuous_abs.comp continuous_snd).sub ((continuous_finsetSum _ fun u _=>continuous_apply u).comp continuous_fst)))
include Zw in
lemma zz {y:ν->ℝ}(hy:y∈Z8 s):0<Zr s 𝓕 h𝓕 y:=(Finset.lt_inf'_iff h𝓕).2 fun F hF=>wQ (Zw F hF) hy
lemma zA {y:ν->ℝ}(hy:y∈Z9 s):0<=Zr s 𝓕 h𝓕 y:=(Finset.le_inf'_iff h𝓕 _).2 fun _ _=>wP hy
end wK
end OMA.Z0.SA
end
section
open Set Filter Topology
namespace OMA.Z0.SA
lemma YX {σ:Type*}{a a':σ->ℝ}{t t':ℝ}(h:Zx a t=Zx a' t'):a=a'/\t=t':=⟨funext fun i=>congrFun h (some i),congrFun h none⟩
section Maps
variable {σ ν:Type*} [Fintype ν] [DecidableEq ν]
def XJ (h₀:(ν->ℝ)->σ->ℝ)(ζ:(ν->ℝ)->ℝ)(s:Finset ν):Set (Option σ->ℝ):=(fun y=>Zx (h₀ y) (ζ y)) '' Z8 s
def Xz (h₀:(ν->ℝ)->σ->ℝ)(lo hi:(ν->ℝ)->ℝ)(s:Finset ν):Set (Option σ->ℝ):={x | ∃y∈Z8 s,∃t,lo y<t/\t<hi y/\Zx (h₀ y) t=x}
def YY (h₀:(ν->ℝ)->σ->ℝ)(lo hi:(ν->ℝ)->ℝ)(s:Finset ν):Set (Option σ->ℝ):={x | ∃y∈Z9 s,∃t,lo y<=t/\t<=hi y/\Zx (h₀ y) t=x}
def Jk (h₀:(ν->ℝ)->σ->ℝ)(lo hi g:(ν->ℝ)->ℝ)(z:(ν->ℝ)×ℝ):Option σ->ℝ:=Zx (h₀ z.1) ((lo z.1+hi z.1)/2+z.2*((hi z.1-lo z.1)/2/g z.1))
lemma zB {v g w:ℝ}(hw:0<=w)(hv: |v| <=g): |v*(w/g)| <=w:=by
 aesop(add norm-200(by
  rcases eq_or_lt_of_le ((abs_nonneg v).trans hv)with hg | hg
  ·rw[<-hg,div_zero,mul_zero,abs_zero]
   exact hw
  ·rw[abs_mul,abs_div,abs_of_nonneg hw,abs_of_pos hg,mul_div_assoc',div_le_iff₀ hg]
   exact mul_comm w g ▸ mul_le_mul_of_nonneg_right hv hw))
lemma wW {v g w:ℝ}(hw:0<w)(hv: |v| <g): |v*(w/g)| <w:=by
 aesop(add norm-200(by
  have hg:0<g:=(abs_nonneg v).trans_lt hv
  rw[abs_mul,abs_div,abs_of_pos hw,abs_of_pos hg,mul_div_assoc',div_lt_iff₀ hg]
  exact mul_comm w g ▸ mul_lt_mul_of_pos_right hv hw))
omit [Fintype ν] [DecidableEq ν] in
lemma zC {h₀:(ν->ℝ)->σ->ℝ}{lo hi g:(ν->ℝ)->ℝ}{y:ν->ℝ}{t:ℝ}(hg:g y≠0)(hd:hi y-lo y≠0):Jk h₀ lo hi g (y,(t-(lo y+hi y)/2)*g y/((hi y-lo y)/2))=Zx (h₀ y) t:=by
 simp only[Jk]
 congr 1
 field_simp
 ring
variable {s:Finset ν} (hs:s.Nonempty) {𝓕:Finset (Finset ν)} (h𝓕:𝓕.Nonempty) (Xp:∅∈𝓕) (Zw:∀F∈𝓕,¬s⊆F) {h₀:(ν->ℝ)->σ->ℝ} {lo hi:(ν->ℝ)->ℝ} (Jl:ContinuousOn h₀ (Z9 s)) (ZF:InjOn h₀ (Z9 s)) (Ys:ContinuousOn lo (Z9 s)) (Yt:ContinuousOn hi (Z9 s)) (ZJ:∀y∈Z9 s,lo y<=hi y) (Za:∀y∈Z9 s,lo y=hi y↔Zr s 𝓕 h𝓕 y=0)
include hs Xp Zw ZJ Za
lemma wX {z:(ν->ℝ)×ℝ}(hz:z∈Xh s 𝓕 h𝓕):lo z.1<=(lo z.1+hi z.1)/2+z.2*((hi z.1-lo z.1)/2/Zr s 𝓕 h𝓕 z.1)/\(lo z.1+hi z.1)/2+z.2*((hi z.1-lo z.1)/2/Zr s 𝓕 h𝓕 z.1)<=hi z.1:=by
 aesop(add norm-200(by
  have h:=zB (div_nonneg (sub_nonneg.2 (ZJ z.1 hz.1)) zero_le_two) hz.2
  constructor <;> linarith[abs_le.1 h]))
include ZF in
lemma wY:InjOn (Jk h₀ lo hi (Zr s 𝓕 h𝓕)) (Xh s 𝓕 h𝓕):=by
 aesop(add norm-200(by
  rintro⟨y,v⟩ hz ⟨y',v'⟩ X5 h
  obtain⟨h1,h2⟩:=YX h
  obtain rfl:y=y':=ZF hz.1 X5.1 h1
  refine Prod.ext rfl ?_
  simp only at h2 ⊢
  by_cases hg:Zr s 𝓕 h𝓕 y=0
  ·have hv: |v| <=0:=hg ▸ hz.2
   have KK: |v'| <=0:=hg ▸ X5.2
   rw[abs_nonpos_iff.1 hv,abs_nonpos_iff.1 KK]
  ·have Zf:lo y<hi y:=lt_of_le_of_ne (ZJ y hz.1) fun h=>hg ((Za y hz.1).1 h)
   have hw:(hi y-lo y)/2/Zr s 𝓕 h𝓕 y≠0:=div_ne_zero (div_ne_zero (sub_ne_zero.2 Zf.ne') two_ne_zero) hg
   exact mul_right_cancel₀ hw (add_left_cancel h2)))
include Jl Ys Yt in
lemma wZ:ContinuousOn (Jk h₀ lo hi (Zr s 𝓕 h𝓕)) (Xh s 𝓕 h𝓕):=by
 aesop(add norm-200(by
  have VU:MapsTo Prod.fst (Xh s 𝓕 h𝓕) (Z9 s):=fun z hz=>hz.1
  have hg:Continuous (Zr s 𝓕 h𝓕):=Continuous.finset_inf'_apply h𝓕 fun F _=>continuous_finsetSum (s \ F) fun u _=>
   continuous_apply u
  have VV:=Ys.comp continuousOn_fst VU
  have VW:=Yt.comp continuousOn_fst VU
  have zD:ContinuousOn (fun z:(ν->ℝ)×ℝ=>(lo z.1+hi z.1)/2) (Xh s 𝓕 h𝓕):=(VV.add VW).div_const 2
  have v3:ContinuousOn (fun z:(ν->ℝ)×ℝ=>
   (lo z.1+hi z.1)/2+z.2*((hi z.1-lo z.1)/2/Zr s 𝓕 h𝓕 z.1)) (Xh s 𝓕 h𝓕):=by
   intro z₀ KL
   by_cases Jm:Zr s 𝓕 h𝓕 z₀.1=0
   ·have zE:(hi z₀.1-lo z₀.1)/2=0:=by rw[(Za z₀.1 KL.1).2 Jm,sub_self,zero_div]
    have hr:Tendsto (fun z:(ν->ℝ)×ℝ=>z.2*((hi z.1-lo z.1)/2/Zr s 𝓕 h𝓕 z.1)) (𝓝[Xh s 𝓕 h𝓕] z₀) (𝓝 0):=by
     refine squeeze_zero_norm' ?_ (a:=fun z=>(hi z.1-lo z.1)/2) ?_
     ·filter_upwards [self_mem_nhdsWithin]with z hz
      rw[Real.norm_eq_abs]
      exact zB (div_nonneg (sub_nonneg.2 (ZJ z.1 hz.1)) zero_le_two) hz.2
     ·have:=((VW.sub VV).div_const 2) z₀ KL
      simp only[ContinuousWithinAt,Pi.sub_apply,Function.comp]at this
      rwa [zE]at this
    have YR:(lo z₀.1+hi z₀.1)/2+z₀.2*((hi z₀.1-lo z₀.1)/2/Zr s 𝓕 h𝓕 z₀.1)=(lo z₀.1+hi z₀.1)/2+0:=by rw[zE,zero_div,mul_zero]
    rw[ContinuousWithinAt,YR]
    exact(zD z₀ KL).tendsto.add hr
   ·exact(zD z₀ KL).add (continuousWithinAt_snd.mul ((((VW.sub VV).div_const 2) z₀ KL).div (hg.comp continuous_fst).continuousWithinAt Jm))
  exact YE.comp_continuousOn ((Jl.comp continuousOn_fst VU).prodMk v3)))
lemma v4:Jk h₀ lo hi (Zr s 𝓕 h𝓕) '' Xh s 𝓕 h𝓕=YY h₀ lo hi s:=by
 aesop(add norm-200(by
  ext x
  constructor
  ·rintro⟨z,hz,rfl⟩
   obtain⟨h1,h2⟩:=wX hs h𝓕 Xp Zw ZJ Za hz
   exact⟨z.1,hz.1,_,h1,h2,rfl⟩
  ·rintro⟨y,hy,t,h1,h2,rfl⟩
   have Jm:=zA h𝓕 hy
   by_cases hg:Zr s 𝓕 h𝓕 y=0
   ·have VN:=(Za y hy).2 hg
    refine⟨(y,0),⟨hy,by simp[hg]⟩,?_⟩
    simp only[Jk,zero_mul,add_zero]
    congr 1
    linarith
   ·have Zf:lo y<hi y:=lt_of_le_of_ne (ZJ y hy) fun h=>hg ((Za y hy).1 h)
    have hw:0<(hi y-lo y)/2:=by linarith
    have Qs:0<Zr s 𝓕 h𝓕 y:=lt_of_le_of_ne Jm (Ne.symm hg)
    refine⟨(y,(t-(lo y+hi y)/2)*Zr s 𝓕 h𝓕 y/((hi y-lo y)/2)),⟨hy,?_⟩,?_⟩
    ·simp only
     rw[abs_div,abs_mul,abs_of_pos hw,abs_of_pos Qs,div_le_iff₀ hw]
     have: |t-(lo y+hi y)/2| <=(hi y-lo y)/2:=abs_le.2 ⟨by linarith,by linarith⟩
     nlinarith
    ·exact zC Qs.ne' (by linarith)))
lemma v5:Jk h₀ lo hi (Zr s 𝓕 h𝓕) '' (Xh s 𝓕 h𝓕∩{z | XT s hs 𝓕 h𝓕 z<1})=Xz h₀ lo hi s:=by
 aesop(add norm-200(by
  ext x
  constructor
  ·rintro⟨z,hz,rfl⟩
   obtain⟨hy,hv⟩:=(zx hs h𝓕 Zw).1 hz
   have Qs:=zz h𝓕 Zw hy
   have Z3:=Xx s hy
   have Zf:lo z.1<hi z.1:=lt_of_le_of_ne (ZJ z.1 Z3) fun h=>Qs.ne' ((Za z.1 Z3).1 h)
   have h:=wW (show 0<(hi z.1-lo z.1)/2 by linarith) hv
   exact⟨z.1,hy,_,by linarith[abs_lt.1 h],by linarith[abs_lt.1 h],rfl⟩
  ·rintro⟨y,hy,t,h1,h2,rfl⟩
   have Qs:=zz h𝓕 Zw hy
   have hw:0<(hi y-lo y)/2:=by linarith
   refine⟨(y,(t-(lo y+hi y)/2)*Zr s 𝓕 h𝓕 y/((hi y-lo y)/2)),(zx hs h𝓕 Zw).2 ⟨hy,?_⟩,?_⟩
   ·simp only
    rw[abs_div,abs_mul,abs_of_pos hw,abs_of_pos Qs,div_lt_iff₀ hw]
    have: |t-(lo y+hi y)/2| <(hi y-lo y)/2:=abs_lt.2 ⟨by linarith,by linarith⟩
    nlinarith
   ·exact zC Qs.ne' (by linarith)))
end Maps
section v6
variable {ν:Type*} [Fintype ν] [DecidableEq ν]
lemma v7 {s:Finset ν}(hs:s.Nonempty):Z9 s⊆closure (Z8 s):=by
 aesop(add norm-200(by
  rw[QO,KI]
  exact zb (hs.map (f:=Zk ν))))
lemma VX {s:Finset ν}(hs:s.Nonempty){f g:(ν->ℝ)->ℝ}(hf:ContinuousOn f (Z9 s))(hg:ContinuousOn g (Z9 s))(h:∀y∈Z8 s,f y<=g y):∀y∈Z9 s,f y<=g y:=fun y hy=>
 ContinuousWithinAt.closure_le (v7 hs hy) ((hf y hy).mono (Xx s)) ((hg y hy).mono (Xx s)) h
lemma YZ {s t:Finset ν}(h:t⊆s):Z9 t⊆Z9 s:=fun _ hy=>⟨hy.1,hy.2.1,fun u hu=>hy.2.2 u fun h'=>hu (h h')⟩
lemma zF {s:Finset ν}{y:ν->ℝ}(hy:y∈Z9 s):Finset.univ.filter (y ·≠0)⊆s/\(Finset.univ.filter (y ·≠0)).Nonempty/\y∈Z8 (Finset.univ.filter (y ·≠0)):=by
 aesop(add norm-200(by
  refine⟨fun u hu=>?_,?_,fun u hu=>?_,hy.2.1,fun u hu=>?_⟩
  ·by_contra h
   exact(Finset.mem_filter.1 hu).2 (hy.2.2 u h)
  ·by_contra h
   rw[Finset.not_nonempty_iff_eq_empty,Finset.filter_eq_empty_iff]at h
   simpa[Finset.sum_eq_zero fun u _=>not_not.1 (h (Finset.mem_univ u))]using hy.2.1
  ·exact lt_of_le_of_ne (hy.1 u) (Ne.symm (Finset.mem_filter.1 hu).2)
  ·by_contra h
   exact hu (by simp[h])))
lemma VZ {s t:Finset ν}{y:ν->ℝ}(ht:y∈Z8 t)(hs:y∈Z9 s):t⊆s:=fun u hu=>
 of_not_not fun h=>(ht.1 u hu).ne' (hs.2.2 u h)
lemma v8 {s t:Finset ν}{y:ν->ℝ}(hs:y∈Z8 s)(ht:y∈Z8 t):s=t:=(VZ hs (Xx t ht)).antisymm (VZ ht (Xx s hs))
lemma Q4 {Δ:Set (Finset ν)}{s:Finset ν}(hs:s∈Δ):Z9 s⊆ZZ Δ:=fun y hy=>by
 rw[QO]at hy
 exact mem_iUnion₂.2 ⟨s,hs,hy⟩
end v6
section Lift
variable {σ ν:Type} [Fintype ν] [DecidableEq ν]
lemma v9 {f:ℕ->ℝ}{N:ℕ}(hf:StrictMonoOn f (Iio N)){j j':ℕ}{b b':Bool}{t:ℝ}(hj:(if b then j+1 else j)<N)(Xe:(if b' then j'+1 else j')<N)(ht:if b then f j<t/\t<f (j+1)else t=f j)(Ze:if b' then f j'<t/\t<f (j'+1)else t=f j'):j=j'/\b=b':=by
 aesop(add norm-200(by
  cases b <;> cases b' <;> simp only[Bool.false_eq_true,ite_false,ite_true]at hj Xe ht Ze
  ·exact⟨hf.injOn hj Xe (ht.symm.trans Ze),rfl⟩
  ·have h₁:j'<j:=(hf.lt_iff_lt (show j'<N by omega) hj).1 (Ze.1.trans_eq ht)
   have h₂:j<j'+1:=(hf.lt_iff_lt hj Xe).1 (ht.symm.trans_lt Ze.2)
   exact absurd h₂ (by omega)
  ·have h₁:j<j':=(hf.lt_iff_lt (show j<N by omega) Xe).1 (ht.1.trans_eq Ze)
   have h₂:j'<j+1:=(hf.lt_iff_lt Xe hj).1 (Ze.symm.trans_lt ht.2)
   exact absurd h₂ (by omega)
  ·have h₁:j<j'+1:=(hf.lt_iff_lt (show j<N by omega) Xe).1 (ht.1.trans Ze.2)
   have h₂:j'<j+1:=(hf.lt_iff_lt (show j'<N by omega) hj).1 (Ze.1.trans ht.2)
   exact⟨by omega,rfl⟩))
lemma va {f g:ℕ->ℝ}{N:ℕ}(hf:StrictMonoOn f (Iio N))(hg:StrictMonoOn g (Iio N)){p q l:ℕ}{b:Bool}(hp:p<N)(hq:q<N)(hl:(if b then l+1 else l)<N){τ τ':ℝ}(h₁:f p<=τ)(h₂:τ<=f q)(hτ:if b then f l<τ/\τ<f (l+1)else τ=f l)(W0:if b then g l<τ'/\τ'<g (l+1)else τ'=g l):g p<=τ'/\τ'<=g q:=by
 aesop(add norm-200(by
  cases b <;> simp only[Bool.false_eq_true,ite_false,ite_true]at hl hτ W0
  ·subst hτ W0
   exact⟨(hg.le_iff_le hp hl).2 ((hf.le_iff_le hp hl).1 h₁),(hg.le_iff_le hl hq).2 ((hf.le_iff_le hl hq).1 h₂)⟩
  ·have Pg:p<l+1:=(hf.lt_iff_lt hp hl).1 (h₁.trans_lt hτ.2)
   have Ph:l<q:=(hf.lt_iff_lt (show l<N by omega) hq).1 (hτ.1.trans_le h₂)
   exact⟨((hg.le_iff_le hp (show l<N by omega)).2 (by omega)).trans W0.1.le,W0.2.le.trans ((hg.le_iff_le hl hq).2 (by omega))⟩))
omit [DecidableEq ν] in
lemma vb {s:Finset ν}(hs:s.Nonempty){h₀:(ν->ℝ)->σ->ℝ}{ζ:(ν->ℝ)->ℝ}(Jl:ContinuousOn h₀ (Z9 s))(ZF:InjOn h₀ (Z9 s))(hζ:ContinuousOn ζ (Z9 s)):∃(c:Option σ->ℝ) (r:(Option σ->ℝ)->ℝ->Option σ->ℝ),Jf (XJ h₀ ζ s) c r/\closure (XJ h₀ ζ s)=YY h₀ ζ ζ s:=by
 aesop(add norm-200(by
  classical
  set θ:(ν->ℝ)->Option σ->ℝ:=fun y=>Zx (h₀ y) (ζ y)
  have hθ:ContinuousOn θ (Z9 s):=YE.comp_continuousOn (Jl.prodMk hζ)
  have vc:InjOn θ (Z9 s):=fun y hy y' Z3 h=>ZF hy Z3 (YX h).1
  obtain⟨Xl,-,hr⟩:=(wN hs).Xm (VO s) (zw hs).continuousOn hθ vc
  rw[wO hs]at Xl hr
  refine⟨_,_,hr,?_⟩
  change closure (θ '' Z8 s)=_
  rw[Xl]
  ext x
  constructor
  ·rintro⟨y,hy,rfl⟩
   exact⟨y,hy,_,le_rfl,le_rfl,rfl⟩
  ·rintro⟨y,hy,t,h1,h2,rfl⟩
   exact⟨y,hy,by rw[le_antisymm h2 h1]⟩))
open scoped Classical in
lemma vd {Δ:Set (Finset ν)}{h₀:(ν->ℝ)->σ->ℝ}{B:Set (σ->ℝ)}(hT:X1 Δ h₀ B){n:Finset ν->ℕ}{ζ:Finset ν->ℕ->(ν->ℝ)->ℝ}(Zv:∀s∈Δ,∀j<n s,ContinuousOn (ζ s j) (Z9 s))(ZW:∀s∈Δ,∀y∈Z8 s,∀j j',j<j'->j'<n s->ζ s j y<ζ s j' y)(Q5:∀s∈Δ,∀t∈Δ,t⊆s->∀j<n s,∃l<n t,EqOn (ζ s j) (ζ t l) (Z8 t)){s:Finset ν}(hs:s∈Δ){j:ℕ}(hj:j+1<n s){𝓕:Finset (Finset ν)}(h𝓕:𝓕.Nonempty)(Pj:∅∈𝓕)(Zw:∀F∈𝓕,¬s⊆F)(W1:𝓕=insert ∅ (s.powerset.filter fun F=>
 F≠s/\F.Nonempty/\EqOn (ζ s j) (ζ s (j+1)) (Z8 F))){y:ν->ℝ}(hy:y∈Z9 s):ζ s j y=ζ s (j+1) y↔Zr s 𝓕 h𝓕 y=0:=by
 aesop(add norm-200(by
  have ZB:=hT.nonempty s hs
  constructor
  ·intro KM
   obtain⟨ZA,QK,Xn⟩:=zF hy
   set t:=Finset.univ.filter (y ·≠0)
   have ht:t∈Δ:=hT.down_closed s hs t ZA QK
   obtain⟨p,hp,KN⟩:=Q5 s hs t ht ZA j (by omega)
   obtain⟨q,hq,Ji⟩:=Q5 s hs t ht ZA (j+1) hj
   have QP:StrictMonoOn (ζ t · y) (Iio (n t)):=fun _ ha _ hb Zd=>
    ZW t ht y Xn _ _ Zd hb
   have Kq:p=q:=QP.injOn hp hq ((KN Xn).symm.trans (KM.trans (Ji Xn)))
   have ve:t≠s:=by
    rintro rfl
    exact(ZW t ht y Xn j (j+1) (by omega) hj).ne KM
   have vf:t∈𝓕:=by
    rw[W1]
    exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ZA,ve,QK,fun z hz=>by rw[KN hz,Ji hz,Kq]⟩)
   refine le_antisymm ?_ (zA h𝓕 hy)
   refine(Finset.inf'_le _ vf).trans (le_of_eq ?_)
   refine Finset.sum_eq_zero fun u hu=>?_
   exact of_not_not fun h=>(Finset.mem_sdiff.1 hu).2 (by simp[t,h])
  ·intro h0
   obtain⟨F,hF,W2⟩:=Finset.exists_mem_eq_inf' h𝓕 fun F=>ZS s F y
   rw[Zr]at h0
   rw[h0]at W2
   rw[W1]at hF
   rcases Finset.mem_insert.1 hF with rfl | KO
   ·rw[VT ⟨hy.2.1,hy.2.2⟩]at W2
    norm_num at W2
   obtain⟨QC,-,zG,zH⟩:=Finset.mem_filter.1 KO
   have QC:=Finset.mem_powerset.1 QC
   have zI:y∈Z9 F:=by
    refine⟨hy.1,hy.2.1,fun u hu=>?_⟩
    by_cases ZL:u∈s
    ·exact(Finset.sum_eq_zero_iff_of_nonneg fun v _=>hy.1 v).1 W2.symm u (Finset.mem_sdiff.2 ⟨ZL,hu⟩)
    ·exact hy.2.2 u ZL
   have zJ:=(Zv s hs j (by omega)).mono (YZ QC)
   have zK:=(Zv s hs (j+1) hj).mono (YZ QC)
   exact le_antisymm (VX zG zJ zK (fun z hz=>(zH hz).le) y zI) (VX zG zK zJ (fun z hz=>(zH hz).ge) y zI)))
open scoped Classical in
lemma vg {Δ:Set (Finset ν)}{h₀:(ν->ℝ)->σ->ℝ}{B:Set (σ->ℝ)}(hT:X1 Δ h₀ B){n:Finset ν->ℕ}{ζ:Finset ν->ℕ->(ν->ℝ)->ℝ}(Zv:∀s∈Δ,∀j<n s,ContinuousOn (ζ s j) (Z9 s))(ZW:∀s∈Δ,∀y∈Z8 s,∀j j',j<j'->j'<n s->ζ s j y<ζ s j' y)(Q5:∀s∈Δ,∀t∈Δ,t⊆s->∀j<n s,∃l<n t,EqOn (ζ s j) (ζ t l) (Z8 t)){s:Finset ν}(hs:s∈Δ){j:ℕ}(hj:j+1<n s):∃(c:Option σ->ℝ) (r:(Option σ->ℝ)->ℝ->Option σ->ℝ),Jf (Xz h₀ (ζ s j) (ζ s (j+1)) s) c r/\closure (Xz h₀ (ζ s j) (ζ s (j+1)) s)=YY h₀ (ζ s j) (ζ s (j+1)) s:=by
 aesop(add norm-200(by
  have ZB:=hT.nonempty s hs
  have Qt:=Zv s hs j (by omega)
  have zM:=Zv s hs (j+1) hj
  set 𝓕:Finset (Finset ν):=insert ∅ (s.powerset.filter fun F=>
   F≠s/\F.Nonempty/\EqOn (ζ s j) (ζ s (j+1)) (Z8 F))with W1
  have h𝓕:𝓕.Nonempty:=⟨∅,Finset.mem_insert_self _ _⟩
  have Xp:∅∈𝓕:=Finset.mem_insert_self _ _
  have Zw:∀F∈𝓕,¬s⊆F:=by
   intro F hF JZ
   rcases Finset.mem_insert.1 hF with rfl | hF
   ·exact ZB.ne_empty (Finset.subset_empty.1 JZ)
   ·obtain⟨QC,Z7,-⟩:=Finset.mem_filter.1 hF
    exact Z7 ((Finset.mem_powerset.1 QC).antisymm JZ)
  have ZJ:∀y∈Z9 s,ζ s j y<=ζ s (j+1) y:=VX ZB Qt zM fun y hy=>(ZW s hs y hy j (j+1) (by omega) hj).le
  have Za:∀y∈Z9 s,ζ s j y=ζ s (j+1) y↔Zr s 𝓕 h𝓕 y=0:=fun _ hy=>
   vd hT Zv ZW Q5 hs hj h𝓕 Xp Zw W1 hy
  obtain⟨Xl,-,hr⟩:=(wT ZB h𝓕 Xp Zw).Xm (wU h𝓕 Xp) (wV ZB h𝓕).continuousOn (wZ ZB h𝓕 Xp Zw (hT.continuousOn.mono (Q4 hs)) Qt zM ZJ Za) (wY ZB h𝓕 Xp Zw (hT.injOn.mono (Q4 hs)) ZJ Za)
  rw[v5 ZB h𝓕 Xp Zw ZJ Za]at Xl hr
  rw[v4 ZB h𝓕 Xp Zw ZJ Za]at Xl
  exact⟨_,_,hr,Xl⟩))
lemma vh {Δ:Set (Finset ν)}{h₀:(ν->ℝ)->σ->ℝ}{B:Set (σ->ℝ)}(hT:X1 Δ h₀ B)(n:Finset ν->ℕ)(ζ:Finset ν->ℕ->(ν->ℝ)->ℝ)(Zv:∀s∈Δ,∀j<n s,ContinuousOn (ζ s j) (Z9 s))(ZW:∀s∈Δ,∀y∈Z8 s,∀j j',j<j'->j'<n s->ζ s j y<ζ s j' y)(Q5:∀s∈Δ,∀t∈Δ,t⊆s->∀j<n s,∃l<n t,EqOn (ζ s j) (ζ t l) (Z8 t)){S:Set (Option σ->ℝ)}(Q6:IsClosed S)(hS:∀x∈S,∃s∈Δ,(∃ j<n s,x∈XJ h₀ (ζ s j) s)\/∃j,j+1<n s/\x∈Xz h₀ (ζ s j) (ζ s (j+1)) s)(vi:∀s∈Δ,∀j<n s,(XJ h₀ (ζ s j) s∩S).Nonempty->XJ h₀ (ζ s j) s⊆S)(vj:∀s∈Δ,∀j,j+1<n s->(Xz h₀ (ζ s j) (ζ s (j+1)) s∩S).Nonempty->Xz h₀ (ζ s j) (ζ s (j+1)) s⊆S){ι:Type*}(A:ι->Set (Option σ->ℝ))(vk:∀i,∀s∈Δ,∀j<n s,XJ h₀ (ζ s j) s⊆A i\/Disjoint (XJ h₀ (ζ s j) s) (A i))(vl:∀i,∀s∈Δ,∀j,j+1<n s->Xz h₀ (ζ s j) (ζ s (j+1)) s⊆A i\/Disjoint (Xz h₀ (ζ s j) (ζ s (j+1)) s) (A i)):∃(κ:Type) (_:Fintype κ) (_:DecidableEq κ) (Δ':Set (Finset κ)) (h':(κ->ℝ)->Option σ->ℝ),X1 Δ' h' S/\∀i,∀c∈Δ',h' '' Z4 (c.map (Zk κ))⊆A i\/Disjoint (h' '' Z4 (c.map (Zk κ))) (A i):=by
 aesop(add norm-200(by
  classical
  have QP:∀s∈Δ,∀y∈Z8 s,StrictMonoOn (ζ s · y) (Iio (n s)):=fun s hs y hy _ _ _ hb Zd=>ZW s hs y hy _ _ Zd hb
  let lo:Finset ν×ℕ×Bool->(ν->ℝ)->ℝ:=fun p=>ζ p.1 p.2.1
  let hi:Finset ν×ℕ×Bool->(ν->ℝ)->ℝ:=fun p=>
   ζ p.1 (if p.2.2 then p.2.1+1 else p.2.1)
  let cell:Finset ν×ℕ×Bool->Set (Option σ->ℝ):=fun p=>
   if p.2.2 then Xz h₀ (lo p) (hi p) p.1 else XJ h₀ (lo p) p.1
  let idx:Finset ν×ℕ×Bool->Prop:=fun p=>
   p.1∈Δ/\(if p.2.2 then p.2.1+1 else p.2.1)<n p.1
  let valid:Finset ν×ℕ×Bool->Prop:=fun p=>idx p/\cell p⊆S
  have W5:∀p,idx p->p.2.1<n p.1:=fun p hp=>by
   have h:=hp.2
   split_ifs at h <;> omega
  have W6:∀p x,x∈cell p↔∃y∈Z8 p.1,∃t,(if p.2.2 then ζ p.1 p.2.1 y<t/\t<ζ p.1 (p.2.1+1) y else t=ζ p.1 p.2.1 y)/\Zx (h₀ y) t=x:=by rintro⟨s,j,(_ | _)⟩ x <;> simp[cell,lo,hi,XJ,Xz,and_assoc]
  have vm:∀p,idx p->∃(c:Option σ->ℝ) (r:(Option σ->ℝ)->ℝ->Option σ->ℝ),Jf (cell p) c r/\closure (cell p)=YY h₀ (lo p) (hi p) p.1:=by
   rintro⟨s,j,b⟩ hp
   have hs:s∈Δ:=hp.1
   cases b
   ·exact vb (hT.nonempty s hs) (hT.continuousOn.mono (Q4 hs)) (hT.injOn.mono (Q4 hs)) (Zv s hs j (W5 _ hp))
   ·exact vg hT Zv ZW Q5 hs (by simpa using hp.2)
  choose! center ray vn hclosure using vm
  have Kv:{p | valid p}.Finite:=by
   refine(Finset.finite_toSet (Finset.univ ×ˢ Finset.range ((Finset.univ:Finset (Finset ν)).sup n+1) ×ˢ Finset.univ)).subset ?_
   rintro⟨s,j,b⟩ hp
   have hj:=W5 _ hp.1
   have:n s<=(Finset.univ:Finset (Finset ν)).sup n:=Finset.le_sup (Finset.mem_univ s)
   simp only[Finset.coe_product,Finset.coe_univ,Finset.coe_range,mem_prod,mem_univ,mem_Iio,true_and,and_true]
   simp only at hj
   omega
  let κ:={p // valid p}
  have:Fintype κ:=Kv.fintype
  have zN:∀x∈S,∃a:κ,x∈cell a.1:=by
   intro x hx
   obtain⟨s,hs,⟨j,hj,Jn⟩ | ⟨j,hj,Jn⟩⟩:=hS x hx
   ·have ZI:=vi s hs j hj ⟨x,Jn,hx⟩
    exact⟨⟨(s,j,false),⟨hs,by simpa using hj⟩,by simpa[cell]using ZI⟩,by simpa[cell]using Jn⟩
   ·have ZI:=vj s hs j hj ⟨x,Jn,hx⟩
    exact⟨⟨(s,j,true),⟨hs,by simpa using hj⟩,by simpa[cell,lo,hi]using ZI⟩,by simpa[cell,lo,hi]using Jn⟩
  have hU:(⋃ a:κ,cell a.1)=S:=Subset.antisymm (iUnion_subset fun a=>a.2.2) fun x hx=>mem_iUnion.2 (zN x hx)
  by_cases zO:S=∅
  ·refine⟨Empty,inferInstance,inferInstance,∅,fun _=>0,⟨fun _ h=>h.elim,fun _ h=>h.elim,?_,?_,?_⟩,fun _ _ h=>h.elim⟩ <;> simp[ZZ,zO]
  have Pk:Nonempty κ:=by
   obtain⟨x,hx⟩:=Set.nonempty_iff_ne_empty.2 zO
   exact⟨(zN x hx).choose⟩
  have vo:∀p q:Finset ν×ℕ×Bool,idx p->idx q->∀x,x∈cell p->x∈cell q->p=q:=by
   rintro⟨s,j,b⟩ ⟨s',j',b'⟩ hp hq x vp vq
   obtain⟨y,hy,t,ht,rfl⟩:=(W6 _ x).1 vp
   obtain⟨y',Z3,t',Ze,Zj⟩:=(W6 _ _).1 vq
   obtain⟨h1,h2⟩:=YX Zj
   have KP:y'=y:=hT.injOn (Q4 hq.1 (Xx _ Z3)) (Q4 hp.1 (Xx _ hy)) h1
   subst KP h2
   obtain rfl:=v8 hy Z3
   obtain⟨rfl,rfl⟩:=v9 (QP s hp.1 y' hy) hp.2 hq.2 ht Ze
   rfl
  have H:Jg (fun a:κ=>cell a.1) (fun a=>center a.1) (fun a=>ray a.1):=by
   refine⟨fun a b Zd=>Set.disjoint_left.2 fun x KQ J3=>Zd (Subtype.ext (vo _ _ a.2.1 b.2.1 x KQ J3)),fun a=>vn a.1 a.2.1,fun a=>?_,?_⟩
   ·exact(closure_minimal a.2.2 Q6).trans hU.ge
   ·rintro⟨⟨s,j,b⟩,W7⟩ ⟨⟨t,l,b'⟩,zP⟩ ⟨x,J3,KQ⟩
    simp only at J3 KQ ⊢
    rw[hclosure _ W7.1]at KQ ⊢
    have hs:s∈Δ:=W7.1.1
    have ht:t∈Δ:=zP.1.1
    obtain⟨y',Z3,τ,hτ,rfl⟩:=(W6 _ x).1 J3
    obtain⟨y,hy,τ',h1,h2,hx⟩:=KQ
    obtain⟨KP,W8⟩:=YX hx
    have vr:y=y':=hT.injOn (Q4 hs hy) (Q4 ht (Xx _ Z3)) KP
    subst vr W8
    have ZA:t⊆s:=VZ Z3 hy
    obtain⟨p,hp,KN⟩:=Q5 s hs t ht ZA j (W5 _ W7.1)
    obtain⟨q,hq,Ji⟩:=Q5 s hs t ht ZA _ W7.1.2
    intro vs vt
    obtain⟨QN,Qq,τ'',vu,rfl⟩:=(W6 _ vs).1 vt
    obtain⟨hl,hu⟩:=va (QP t ht y Z3) (QP t ht QN Qq) hp hq zP.1.2 ((KN Z3).symm.trans_le h1) (h2.trans_eq (Ji Z3)) hτ vu
    exact⟨QN,YZ ZA (Xx _ Qq),τ'',(KN Qq).trans_le hl,hu.trans_eq (Ji Qq).symm,rfl⟩
  obtain⟨zQ,vw⟩:=H.wt
  rw[hU]at zQ
  refine⟨κ,inferInstance,inferInstance,_,_,zQ,fun i c hc=>?_⟩
  obtain⟨a,-,ha⟩:=vw c hc
  obtain⟨⟨s,j,b⟩,hp⟩:=a
  have hs:=hp.1.1
  have hj:=W5 _ hp.1
  cases b
  ·rcases vk i s hs j hj with h | h
   ·exact Or.inl (ha.trans (by simpa[cell]using h))
   ·exact Or.inr (h.mono_left (by simpa[cell]using ha))
  ·have JK:j+1<n s:=by simpa[idx]using hp.1.2
   rcases vl i s hs j JK with h | h
   ·exact Or.inl (ha.trans (by simpa[cell,lo,hi]using h))
   ·exact Or.inr (h.mono_left (by simpa[cell,lo,hi]using ha))))
end Lift
end OMA.Z0.SA
end
section
open Set Filter Topology Polynomial
namespace OMA.Z0.SA
section vx
variable {τ:Type*}
def XK (G:(MvPolynomial τ ℝ)[X]):Prop:=G=0\/∃c:ℝ,c≠0/\G.leadingCoeff=MvPolynomial.C c
lemma XK.derivative {G:(MvPolynomial τ ℝ)[X]}(hG:XK G):XK (Polynomial.derivative G):=by
 aesop(add norm-200(by
  rcases hG with rfl | ⟨c,hc,hG⟩
  ·exact Or.inl (by simp)
  by_cases hd:G.natDegree=0
  ·left
   rw[Polynomial.eq_C_of_natDegree_eq_zero hd,Polynomial.derivative_C]
  right
  have Ku:(Polynomial.derivative G).coeff (G.natDegree-1)=MvPolynomial.C (c*G.natDegree):=by
   rw[Polynomial.coeff_derivative,Nat.sub_add_cancel (Nat.pos_of_ne_zero hd),<-Polynomial.leadingCoeff,hG,map_mul]
   congr 1
   rw[Nat.cast_sub (Nat.pos_of_ne_zero hd),Nat.cast_one,sub_add_cancel]
   simp
  have ZE:c*G.natDegree≠0:=mul_ne_zero hc (Nat.cast_ne_zero.2 hd)
  have Z7:MvPolynomial.C (σ:=τ) (c*G.natDegree)≠0:=by rwa [Ne,MvPolynomial.C_eq_zero]
  have Za:(Polynomial.derivative G).natDegree=G.natDegree-1:=le_antisymm (Polynomial.natDegree_derivative_le G) (Polynomial.le_natDegree_of_ne_zero (Ku ▸ Z7))
  exact⟨c*G.natDegree,ZE,by rw[Polynomial.leadingCoeff,Za,Ku]⟩))
lemma XK.vy {G:(MvPolynomial τ ℝ)[X]}(hG:XK G)(k:ℕ):XK ((⇑Polynomial.derivative)^[k] G):=by
 aesop(add norm-200(by
  induction k with
  | zero=>exact hG
  | succ k ih=>
   rw[Function.iterate_succ_apply']
   exact ih.derivative))
lemma XK.vz {G:(MvPolynomial τ ℝ)[X]}(hG:XK G)(YV:G≠0)(a:τ->ℝ):ZO.Z1 a G≠0:=by
 aesop(add norm-200(by
  rcases hG with h | ⟨c,hc,hG⟩
  ·exact absurd h YV
  intro h
  have:=(Vy hc hG a).2
  rw[h,Polynomial.leadingCoeff_zero]at this
  exact hc this.symm))
end vx
lemma vA {E:Type*}[TopologicalSpace E]{U:Set E}(hU:IsPreconnected U){g:E->ℝ}(hg:ContinuousOn g U){m:ℕ}{ξ:ℕ->E->ℝ}(hξ:∀l< m,ContinuousOn (ξ l) U)(vB:∀y∈U,∀l< m,∀l'< m,ξ l y=ξ l' y->l=l')(W9:∀y∈U,∃l< m,g y=ξ l y){y₀:E}(XH:y₀∈U){l₀:ℕ}(Wa:l₀< m)(h0:g y₀=ξ l₀ y₀):EqOn g (ξ l₀) U:=by
 aesop(add norm-200(by
  have Wb:∀y∈U,∃W:Set E,IsOpen W/\y∈W/\∀y'∈W∩U,∀l< m,g y'=ξ l y'->g y=ξ l y:=by
   intro y hy
   have Zs:∀ᶠ y' in 𝓝[U] y,∀l∈{l | l< m},g y≠ξ l y->g y'≠ξ l y':=by
    refine(Filter.eventually_all_finite (Set.finite_lt_nat m)).2 fun l hl=>?_
    by_cases Wc:g y=ξ l y
    ·exact Filter.Eventually.of_forall fun _ h=>absurd Wc h
    ·have hc:ContinuousWithinAt (fun y'=>g y'-ξ l y') U y:=(hg y hy).sub (hξ l hl y hy)
     filter_upwards [hc.eventually_ne (sub_ne_zero.2 Wc)]with y' Z3 _ h
     exact Z3 (sub_eq_zero.2 h)
   obtain⟨W,K0,XP,Wd⟩:=mem_nhdsWithin.1 Zs
   exact⟨W,K0,XP,fun y' Z3 l hl Wc=>not_imp_not.1 (Wd Z3 l hl) Wc⟩
  choose! W K0 XP Wd using Wb
  by_contra Z7
  obtain⟨y₁,U0,vC⟩:∃y₁∈U,g y₁≠ξ l₀ y₁:=by
   by_contra h
   push Not at h
   exact Z7 h
  set u:=⋃y∈{y∈U | g y=ξ l₀ y},W y
  set v:=⋃y∈{y∈U | g y≠ξ l₀ y},W y
  have vD:U⊆u∪v:=by
   intro y hy
   by_cases h:g y=ξ l₀ y
   ·exact Or.inl (mem_biUnion (x:=y) ⟨hy,h⟩ (XP y hy))
   ·exact Or.inr (mem_biUnion (x:=y) ⟨hy,h⟩ (XP y hy))
  obtain⟨z,U3,vE,vF⟩:=hU u v (isOpen_biUnion fun y hy=>K0 y hy.1) (isOpen_biUnion fun y hy=>K0 y hy.1) vD ⟨y₀,XH,mem_biUnion (x:=y₀) ⟨XH,h0⟩ (XP y₀ XH)⟩ ⟨y₁,U0,mem_biUnion (x:=y₁) ⟨U0,vC⟩ (XP y₁ U0)⟩
  obtain⟨y,⟨zS,vG⟩,Kl⟩:=mem_iUnion₂.1 vE
  obtain⟨y',⟨vH,vI⟩,vJ⟩:=mem_iUnion₂.1 vF
  obtain⟨l,hl,zT⟩:=W9 z U3
  have h1:=Wd y zS z ⟨Kl,U3⟩ l hl zT
  obtain rfl:l=l₀:=vB y zS l hl l₀ Wa (h1.symm.trans vG)
  exact vI (Wd y' vH z ⟨vJ,U3⟩ l hl zT)))
lemma X1.image {ν σ τ:Type*}[DecidableEq ν]{Δ:Set (Finset ν)}{h:(ν->ℝ)->σ->ℝ}{S:Set (σ->ℝ)}(hT:X1 Δ h S){φ:(σ->ℝ)->τ->ℝ}(hφ:ContinuousOn φ S)(U5:InjOn φ S):X1 Δ (φ∘h) (φ '' S):=by
 aesop(add norm-200(by
  have U6:MapsTo h (ZZ Δ) S:=fun y hy=>hT.image_eq ▸ mem_image_of_mem h hy
  refine⟨hT.nonempty,hT.down_closed,hφ.comp hT.continuousOn U6,fun y hy y' Z3 KP=>hT.injOn hy Z3 (U5 (U6 hy) (U6 Z3) KP),?_⟩
  rw[image_comp,hT.image_eq]))
lemma X1.vK {ν σ:Type*}[Fintype ν][DecidableEq ν]{Δ:Set (Finset ν)}{h:(ν->ℝ)->σ->ℝ}{S:Set (σ->ℝ)}(hT:X1 Δ h S){y:ν->ℝ}(hy:y∈ZZ Δ):∃t∈Δ,y∈Z8 t:=by
 aesop(add norm-200(by
  obtain⟨s,hs,zU⟩:=mem_iUnion₂.1 hy
  rw[<-QO]at zU
  obtain⟨ZA,QK,Xn⟩:=zF zU
  exact⟨_,hT.down_closed s hs _ ZA QK,Xn⟩))
section vL
variable {σ:Type*}
def ZT (v:σ->ℝ)(x:Option σ->ℝ):Option σ->ℝ:=Zx (x∘some+x none•v) (x none)
@[simp]
lemma U7 (v:σ->ℝ)(x:Option σ->ℝ):ZT (-v) (ZT v x)=x:=by
 aesop(add norm-200(by
  funext o
  rcases o with _ | i
  ·rfl
  ·simp[ZT,Zx]))
@[simp]
lemma zV (v:σ->ℝ)(x:Option σ->ℝ):ZT v (ZT (-v) x)=x:=by
 aesop(add norm-200(by
  have:=U7 (-v) x
  rwa [neg_neg]at this))
lemma zW (v:σ->ℝ):Continuous (ZT v):=by
 aesop(add norm-200(by
  refine YE.comp (Continuous.prodMk ?_ (continuous_apply none))
  exact(continuous_pi fun i=>continuous_apply (some i)).add ((continuous_apply none).smul continuous_const)))
lemma vM (v:σ->ℝ):Function.Injective (ZT v):=Function.LeftInverse.injective (U7 v)
lemma vN (v:σ->ℝ)(S:Set (Option σ->ℝ)):ZT v '' (ZT v ⁻¹' S)=S:=image_preimage_eq S (Function.RightInverse.surjective (zV v))
lemma vO [Finite σ](v:σ->ℝ):ZT v=IsSemialgebraic.Xt (fun o:Option σ=>
 o.elim (MvPolynomial.X none) fun i=>
  MvPolynomial.X (some i)+MvPolynomial.C (v i)*MvPolynomial.X none):=by
 aesop(add norm-200(by
  funext x o
  rcases o with _ | i
  ·simp[ZT,Zx,IsSemialgebraic.Xt]
  ·simp[ZT,Zx,IsSemialgebraic.Xt,mul_comm]))
lemma IsSemialgebraic.vP [Finite σ](v:σ->ℝ){S:Set (Option σ->ℝ)}(hS:IsSemialgebraic S):IsSemialgebraic (ZT v ⁻¹' S):=by
 aesop(add norm-200(by
  rw[vO]
  exact IsSemialgebraic.V6 _ hS))
end vL
section vQ
open ZO
lemma U8 {ν:Type*}[Fintype ν][DecidableEq ν]{s:Finset ν}(hs:s.Nonempty):Zl s∈Z8 s:=by
 aesop(add norm-200(by
  have hc:(0:ℝ)<s.card:=by exact_mod_cast hs.card_pos
  exact⟨fun u hu=>by simp[Zl,hu,hc],(JY s hs).1,(JY s hs).2⟩))
lemma zX {ι:Type*}[Fintype ι]{f:ι->ℝ[X]}{z:ℝ}(hz:z∈Z6 f):∃l<(Z6 f).card,Zq f l=z:=by
 aesop(add norm-200(by
  obtain⟨i,hi⟩:z∈Set.range ((Z6 f).orderEmbOfFin rfl):=by rwa [Finset.range_orderEmbOfFin]
  exact⟨i,i.2,by rw[Qj rfl i,hi]⟩))
lemma Zu.vR {ι:Type*}[Fintype ι]{f:ι->ℝ[X]}{t t':ℝ}(ht:Zu f 0 t)(KR:t'<t):Zu f 0 t':=by
 aesop(add norm-200(by
  have Zf:∀z∈Z6 f,¬z<t:=fun z hz=>
   Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 ht.2) hz
  refine⟨fun h=>Zf t' h KR,?_⟩
  rw[Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  exact fun z hz ZG=>Zf z hz (ZG.trans KR)))
lemma Zu.vS {ι:Type*}[Fintype ι]{f:ι->ℝ[X]}{t t':ℝ}(ht:Zu f (Z6 f).card t)(KR:t<t'):Zu f (Z6 f).card t':=by
 aesop(add norm-200(by
  have Zf:∀z∈Z6 f,z<t:=fun z hz=>by
   rw[<-Finset.eq_of_subset_of_card_le (Finset.filter_subset (·<t) _) ht.2.ge]at hz
   exact(Finset.mem_filter.1 hz).2
  refine⟨fun h=>lt_asymm (Zf t' h) KR,?_⟩
  rw[Finset.filter_true_of_mem fun z hz=>(Zf z hz).trans KR]))
lemma vT {σ ν ι₂:Type*}[Fintype σ][Fintype ν][DecidableEq ν][Fintype ι₂]{P:ι₂->(MvPolynomial σ ℝ)[X]}(Xv:∀i,∃j,P j=Polynomial.derivative (P i))(K1:∀i,XK (P i)){Δ:Set (Finset ν)}{h₀:(ν->ℝ)->σ->ℝ}{B:Set (σ->ℝ)}(hT:X1 Δ h₀ B)(Qu:∀s∈Δ,∀y∈Z8 s,∀y'∈Z8 s,Zi (fun i=>Z1 (h₀ y) (P i)) (fun i=>Z1 (h₀ y') (P i))):∃(n:Finset ν->ℕ) (ζ:Finset ν->ℕ->(ν->ℝ)->ℝ),(∀ s∈Δ,∀y∈Z8 s,(Z6 fun i=>Z1 (h₀ y) (P i)).card=n s)/\(∀ s∈Δ,∀j<n s,∀y∈Z8 s,ζ s j y=Zq (fun i=>Z1 (h₀ y) (P i)) j)/\(∀ s∈Δ,∀j<n s,ContinuousOn (ζ s j) (Z9 s))/\(∀ s∈Δ,∀y∈Z8 s,∀j j',j<j'->j'<n s->ζ s j y<ζ s j' y)/\(∀ s∈Δ,∀t∈Δ,t⊆s->∀j<n s,∃l<n t,EqOn (ζ s j) (ζ t l) (Z8 t)):=by
 aesop(add norm-200(by
  classical
  set F:(σ->ℝ)->ι₂->ℝ[X]:=fun a i=>Z1 a (P i)
  have Jl:∀s∈Δ,ContinuousOn h₀ (Z9 s):=fun s hs=>
   hT.continuousOn.mono (Q4 hs)
  have vU:∀i,∃j,∀a,Z1 a (P j)=Polynomial.derivative (Z1 a (P i)):=fun i=>by
   obtain⟨j,hj⟩:=Xv i
   exact⟨j,fun a=>by simp only[hj,Vq]⟩
  set n:Finset ν->ℕ:=fun s=>(Z6 (F (h₀ (Zl s)))).card
  have hn:∀s∈Δ,∀y∈Z8 s,(Z6 (F (h₀ y))).card=n s:=fun s hs y hy=>
   (Qu s hs y hy _ (U8 (hT.nonempty s hs))).Vv
  have XU:∀s∈Δ,∀j<n s,∃(g:(ν->ℝ)->ℝ) (i:ι₂),ContinuousOn g (Z9 s)/\EqOn g (fun y=>Zq (F (h₀ y)) j) (Z8 s)/\P i≠0/\∀y∈Z9 s,(Z1 (h₀ y) (P i)).eval (g y)=0:=by
   intro s hs j hj
   have ZB:=hT.nonempty s hs
   have hb:=U8 ZB
   obtain⟨i,Kr,vV⟩:=JJ.1 (Vt (f:=F (h₀ (Zl s))) hj)
   have zY:P i≠0:=fun h=>Kr (by simp[F,h])
   obtain⟨c,hc,X3⟩:=(K1 i).resolve_left zY
   have hξ:ContinuousOn (fun y=>Zq (F (h₀ y)) j) (Z8 s):=by
    have hC:∀a∈h₀ '' Z8 s,∀b∈h₀ '' Z8 s,Zi (fun i=>Z1 a (P i)) (fun i=>Z1 b (P i)):=by
     rintro _ ⟨y,hy,rfl⟩ _ ⟨y',Z3,rfl⟩
     exact Qu s hs y hy y' Z3
    exact(y6 (F:=fun i a=>Z1 a (P i)) hC (fun i x=>yd (P i) x) vU j).comp ((Jl s hs).mono (Xx s)) (mapsTo_image _ _)
   have Jd:∀y∈Z8 s,(Z1 (h₀ y) (P i)).eval (Zq (F (h₀ y)) j)=0:=by
    intro y hy
    have:=(Qu s hs _ hb y hy).TX i hj
    rw[show (F (h₀ (Zl s)) i).eval (Zq (F (h₀ (Zl s))) j)=0 from vV,sign_zero]at this
    exact sign_eq_zero_iff.1 this.symm
   have hh:=Jl s hs
   rw[QO]at hh
   rw[KI]at hξ Jd
   obtain⟨g,hg,Pl,Pm⟩:=yV hc X3 (ZB.map (f:=Zk ν)) hh hξ Jd
   refine⟨g,i,?_,?_,zY,?_⟩
   ·rwa [QO]
   ·rwa [KI]
   ·rwa [QO]
  choose! ζ ii U9 We hii hζr using XU
  have ZW:∀s∈Δ,∀y∈Z8 s,∀j j',j<j'->j'<n s->ζ s j y<ζ s j' y:=by
   intro s hs y hy j j' YB Xe
   rw[We s hs j (YB.trans Xe) hy,We s hs j' Xe hy]
   exact TS (by simp only[mem_setOf_eq,hn s hs y hy]; omega) (by simp only[mem_setOf_eq,hn s hs y hy]; omega) YB
  refine⟨n,ζ,hn,fun s hs j hj y hy=>We s hs j hj hy,U9,ZW,?_⟩
  intro s hs t ht ZA j hj
  have hU:IsPreconnected (Z8 t):=by
   rw[KI]
   exact(zc _).isPreconnected
  have ZI:Z8 t⊆Z9 s:=(Xx t).trans (YZ ZA)
  have W9:∀y∈Z8 t,∃l<n t,ζ s j y=ζ t l y:=by
   intro y hy
   have hr:ζ s j y∈Z6 (F (h₀ y)):=JJ.2 ⟨ii s hs j hj,(K1 _).vz (hii s hs j hj) _,hζr s hs j hj y (ZI hy)⟩
   obtain⟨l,hl,ZJ⟩:=zX hr
   rw[hn t ht y hy]at hl
   exact⟨l,hl,((We t ht l hl hy).trans ZJ).symm⟩
  have hb:=U8 (hT.nonempty t ht)
  obtain⟨l₀,Wa,h0⟩:=W9 _ hb
  refine⟨l₀,Wa,vA hU ((U9 s hs j hj).mono ZI) (fun l hl=>(U9 t ht l hl).mono (Xx t)) (fun y hy l hl l' vW h=>?_) W9 hb Wa h0⟩
  by_contra Z7
  rcases lt_or_gt_of_ne Z7 with h' | h'
  ·exact(ZW t ht y hy l l' h' vW).ne h
  ·exact(ZW t ht y hy l' l h' hl).ne' h))
lemma vX {σ ν ι:Type*}[Fintype ν][DecidableEq ν][Fintype ι]{Δ:Set (Finset ν)}{h₀:(ν->ℝ)->σ->ℝ}{B:Set (σ->ℝ)}(hT:X1 Δ h₀ B){F:(σ->ℝ)->ι->ℝ[X]}{n:Finset ν->ℕ}{ζ:Finset ν->ℕ->(ν->ℝ)->ℝ}(hn:∀s∈Δ,∀y∈Z8 s,(Z6 (F (h₀ y))).card=n s)(hζ:∀s∈Δ,∀j<n s,∀y∈Z8 s,ζ s j y=Zq (F (h₀ y)) j){S:Set (Option σ->ℝ)}{R:ℝ}(hR:∀z∈S, |z none| <=R)(Wf:∀x∈S,∀j t,Zu (F (x∘some)) j (x none)->Zu (F (x∘some)) j t->Zx (x∘some) t∈S){x:Option σ->ℝ}(hx:x∈S)(zZ:x∘some∈B):∃s∈Δ,(∃ j<n s,x∈XJ h₀ (ζ s j) s)\/∃j,j+1<n s/\x∈Xz h₀ (ζ s j) (ζ s (j+1)) s:=by
 aesop(add norm-200(by
  rw[<-hT.image_eq]at zZ
  obtain⟨y₀,XH,Q1⟩:=zZ
  obtain⟨s,hs,Xn⟩:=hT.vK XH
  refine⟨s,hs,?_⟩
  have hx_eq:x=Zx (h₀ y₀) (x none):=by
   rw[Q1]
   exact(z3 x).symm
  have KS:∀j t,Zu (F (h₀ y₀)) j (x none)->Zu (F (h₀ y₀)) j t->Zx (h₀ y₀) t∈S:=by
   rw[Q1]
   exact Wf x hx
  set τ:=x none
  have Qn:=hn s hs y₀ Xn
  by_cases Kp:τ∈Z6 (F (h₀ y₀))
  ·obtain⟨j,hj,vY⟩:=zX Kp
   rw[Qn]at hj
   refine Or.inl ⟨j,hj,y₀,Xn,?_⟩
   change Zx (h₀ y₀) (ζ s j y₀)=x
   rw[hx_eq,hζ s hs j hj y₀ Xn,vY]
  obtain⟨m,hm⟩:∃m,Zu (F (h₀ y₀)) m τ:=⟨_,Kp,rfl⟩
  have vZ:m<=n s:=by
   rw[<-Qn,<-hm.2]
   exact Finset.card_filter_le _ _
  cases m with
  | zero=>
   exfalso
   have:=hR _ (KS 0 _ hm (hm.vR (t':=min τ (-R)-1) (by linarith[min_le_left τ (-R)])))
   simp only[TZ]at this
   linarith[min_le_right τ (-R),(abs_le.1 this).1]
  | succ j=>
   by_cases Vo:j+1=n s
   ·exfalso
    rw[Vo,<-Qn]at hm
    have:=hR _ (KS _ _ hm (hm.vS (t':=max τ R+1) (by linarith[le_max_left τ R])))
    simp only[TZ]at this
    linarith[le_max_right τ R,(abs_le.1 this).2]
   have JK:j+1<n s:=lt_of_le_of_ne vZ Vo
   set ξ:=Zq (F (h₀ y₀))
   have Pn:ξ j<ξ (j+1):=TS (by simp only[mem_setOf_eq,Qn]; omega) (by simp only[mem_setOf_eq,Qn]; omega) (Nat.lt_succ_self j)
   have x1:Zu (F (h₀ y₀)) (j+1) ((ξ j+ξ (j+1))/2):=TY (by omega) (fun _=>by rw[Nat.add_sub_cancel]; linarith) (fun _=>by linarith)
   have u0:ξ j∈Z6 (F (h₀ y₀)):=Vt (by omega)
   have x2:ξ (j+1)∈Z6 (F (h₀ y₀)):=Vt (by omega)
   refine Or.inr ⟨j,JK,y₀,Xn,τ,?_,?_,hx_eq.symm⟩
   ·rw[hζ s hs j (by omega) y₀ Xn]
    exact(x1.lt_iff_lt hm u0).1 (by linarith)
   ·rw[hζ s hs (j+1) JK y₀ Xn]
    have:¬ξ (j+1)<τ:=fun h=>absurd ((x1.lt_iff_lt hm x2).2 h) (by linarith)
    exact lt_of_le_of_ne (not_lt.1 this) fun h=>Kp (h ▸ x2)))
end vQ
section Induction
open ZO
def QQ (σ:Type):Prop:=∀(S:Set (σ->ℝ)) (ι:Type) [Finite ι] (A:ι->Set (σ->ℝ)),IsCompact S->IsSemialgebraic S->(∀ j,IsSemialgebraic (A j))->(∀ j,A j⊆S)->∃(ν:Type) (_:Fintype ν) (_:DecidableEq ν) (Δ:Set (Finset ν)) (h:(ν->ℝ)->σ->ℝ),X1 Δ h S/\∀j,∀s∈Δ,h '' Z4 (s.map (Zk ν))⊆A j\/Disjoint (h '' Z4 (s.map (Zk ν))) (A j)
lemma u3 {α β:Type}(e:α ≃ β)(H:QQ α):QQ β:=by
 aesop(add norm-200(by
  intro S ι _ A Q6 Qv QR KT
  set φ:(α->ℝ)->β->ℝ:=fun x=>x∘e.symm
  have hφ:Continuous φ:=continuous_pi fun b=>continuous_apply _
  have U5:Function.Injective φ:=fun x x' h=>by
   funext a
   simpa[φ]using congrFun h (e a)
  have u4:∀T:Set (β->ℝ),φ '' (φ ⁻¹' T)=T:=fun T=>by
   refine image_preimage_eq T fun y=>⟨y∘e,?_⟩
   funext b
   simp[φ]
  have u5:IsCompact (φ ⁻¹' S):=by
   rw[<-image_eq_preimage_of_inverse (f:=fun y:β->ℝ=>y∘e) (g:=φ) (fun y=>by funext b; simp[φ]) (fun y=>by funext b; simp[φ])]
   exact Q6.image (continuous_pi fun a=>continuous_apply _)
  obtain⟨ν,_,_,Δ,h,hT,KU⟩:=H (φ ⁻¹' S) ι (fun j=>φ ⁻¹' A j) u5 (IsSemialgebraic.preimage_comp (R:=ℝ) e.symm Qv) (fun j=>IsSemialgebraic.preimage_comp (R:=ℝ) e.symm (QR j)) (fun j=>preimage_mono (KT j))
  refine⟨ν,inferInstance,inferInstance,Δ,φ∘h,?_,fun j s hs=>?_⟩
  ·simpa[u4]using hT.image hφ.continuousOn U5.injOn
  ·rw[image_comp]
   exact(KU j s hs).imp image_subset_iff.2 disjoint_image_left.2))
lemma u6:QQ PEmpty:=by
 aesop(add norm-200(by
  intro S ι _ A Q6 Qv QR KT
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀,Xc⟩
  ·exact⟨Empty,inferInstance,inferInstance,∅,fun _ p=>p.elim,⟨fun _ h=>h.elim,fun _ h=>h.elim,by simp[ZZ],by simp[ZZ],by simp[ZZ]⟩,fun _ _ h=>h.elim⟩
  ·have hS:S={x₀}:=Set.eq_singleton_iff_unique_mem.2 ⟨Xc,fun x _=>Subsingleton.elim x x₀⟩
   have Q7:ZZ ({{()}}:Set (Finset Unit))={Pi.single () 1}:=by
    ext y
    simp only[ZZ,mem_singleton_iff,iUnion_iUnion_eq_left,<-QO]
    constructor
    ·rintro⟨-,h1,-⟩
     funext u
     simpa using h1
    ·rintro rfl
     exact⟨fun u=>by simp,by simp,fun u hu=>absurd (Finset.mem_singleton_self u) hu⟩
   refine⟨Unit,inferInstance,inferInstance,{{()}},fun _=>x₀,⟨?_,?_,?_,?_,?_⟩,?_⟩
   ·intro s hs
    rw[mem_singleton_iff.1 hs]
    exact Finset.singleton_nonempty _
   ·intro s hs t ZA QK
    rw[mem_singleton_iff.1 hs]at ZA
    exact mem_singleton_iff.2 ((Finset.Nonempty.subset_singleton_iff QK).1 ZA)
   ·exact continuousOn_const
   ·rw[Q7]
    exact injOn_singleton _ _
   ·rw[Q7,image_singleton,hS]
   ·intro j s hs
    rw[mem_singleton_iff.1 hs]
    have ZI:(fun _=>x₀) '' Z4 (({()}:Finset Unit).map (Zk Unit))⊆{x₀}:=fun _ ⟨_,_,h⟩=>h.symm ▸ rfl
    by_cases hj:x₀∈A j
    ·exact Or.inl (ZI.trans (singleton_subset_iff.2 hj))
    ·refine Or.inr (Set.disjoint_left.2 fun z hz Po=>hj ?_)
     rwa [<-mem_singleton_iff.1 (ZI hz)]))
lemma u7 {σ ι₂:Type}[Fintype ι₂](IH:QQ σ)(P:ι₂->(MvPolynomial σ ℝ)[X]){S:Set (Option σ->ℝ)}(Q6:IsCompact S)(Qv:IsSemialgebraic S):∃(ν:Type) (_:Fintype ν) (_:DecidableEq ν) (Δ:Set (Finset ν)) (h₀:(ν->ℝ)->σ->ℝ) (B:Set (σ->ℝ)),X1 Δ h₀ B/\(∀ x∈S,x∘some∈B)/\∀s∈Δ,∀y∈Z8 s,∀y'∈Z8 s,Zi (fun i=>Z1 (h₀ y) (P i)) (fun i=>Z1 (h₀ y') (P i)):=by
 aesop(add norm-200(by
  obtain⟨κc,_,C,hC,Ua,u8⟩:=TN P (IsSemialgebraic.univ (σ:=σ))
  set B:Set (σ->ℝ):={a | ∃t:ℝ,(fun o=>o.elim t a)∈S}
  have x3:IsSemialgebraic B:=IsSemialgebraic.projection Qv
  have x4:B=(fun x:Option σ->ℝ=>x∘some) '' S:=by
   ext a
   constructor
   ·rintro⟨t,ht⟩
    exact⟨_,ht,rfl⟩
   ·rintro⟨x,hx,rfl⟩
    refine⟨x none,?_⟩
    convert hx using 1
    exact z3 x
  obtain⟨ν,_,_,Δ,h₀,hT,KU⟩:=IH B κc (fun k=>C k∩B) (x4 ▸ Q6.image (continuous_pi fun i=>continuous_apply _)) x3 (fun k=>(hC k).inter x3) (fun k=>inter_subset_right)
  refine⟨ν,inferInstance,inferInstance,Δ,h₀,B,hT,fun x hx=>x4 ▸ ⟨x,hx,rfl⟩,?_⟩
  intro s hs y hy y' Z3
  have u9:h₀ y∈B:=hT.image_eq ▸ mem_image_of_mem h₀ (Q4 hs (Xx s hy))
  obtain⟨k,hk⟩:=mem_iUnion.1 (Ua.symm ▸ mem_univ (h₀ y):h₀ y∈⋃k,C k)
  rw[KI]at hy Z3
  rcases KU k s hs with h | h
  ·exact u8 k _ (h ⟨y,hy,rfl⟩).1 _ (h ⟨y',Z3,rfl⟩).1
  ·exact absurd ⟨hk,u9⟩ (Set.disjoint_left.1 h ⟨y,hy,rfl⟩)))
lemma ub {σ ν ι₂:Type}[Fintype σ][Fintype ν][DecidableEq ν][Fintype ι₂]{P:ι₂->(MvPolynomial σ ℝ)[X]}(Xv:∀i,∃j,P j=Polynomial.derivative (P i))(K1:∀i,XK (P i)){Δ:Set (Finset ν)}{h₀:(ν->ℝ)->σ->ℝ}{B:Set (σ->ℝ)}(hT:X1 Δ h₀ B)(Qu:∀s∈Δ,∀y∈Z8 s,∀y'∈Z8 s,Zi (fun i=>Z1 (h₀ y) (P i)) (fun i=>Z1 (h₀ y') (P i))){ι:Type*}{T:Option ι->Set (Option σ->ℝ)}(XZ:∀l (x y:Option σ->ℝ),(∀ i,SignType.sign ((Z1 (x∘some) (P i)).eval (x none))=SignType.sign ((Z1 (y∘some) (P i)).eval (y none)))->x∈T l->y∈T l)(hc:IsCompact (T none))(hB:∀x∈T none,x∘some∈B):∃(κ:Type) (_:Fintype κ) (_:DecidableEq κ) (Δ':Set (Finset κ)) (h':(κ->ℝ)->Option σ->ℝ),X1 Δ' h' (T none)/\∀i,∀c∈Δ',h' '' Z4 (c.map (Zk κ))⊆T (some i)\/Disjoint (h' '' Z4 (c.map (Zk κ))) (T (some i)):=by
 aesop(add norm-200(by
  obtain⟨n,ζ,hn,hζ,Zv,ZW,Q5⟩:=vT Xv K1 hT Qu
  set F:(σ->ℝ)->ι₂->ℝ[X]:=fun a i=>Z1 a (P i)
  have uc:∀s∈Δ,∀j<n s,∀y∈Z8 s,∀y'∈Z8 s,∀i,SignType.sign ((F (h₀ y) i).eval (ζ s j y))=SignType.sign ((F (h₀ y') i).eval (ζ s j y')):=by
   intro s hs j hj y hy y' Z3 i
   rw[hζ s hs j hj y hy,hζ s hs j hj y' Z3]
   exact(Qu s hs y hy y' Z3).TX i (by rwa [hn s hs y hy])
  have Wf:∀s∈Δ,∀j,j+1<n s->∀y∈Z8 s,∀t,ζ s j y<t->t<ζ s (j+1) y->Zu (F (h₀ y)) (j+1) t:=by
   intro s hs j hj y hy t h1 h2
   refine TY (by rw[hn s hs y hy]; omega) (fun _=>?_) (fun _=>?_)
   ·rwa [Nat.add_sub_cancel,<-hζ s hs j (by omega) y hy]
   ·rwa [<-hζ s hs (j+1) hj y hy]
  have x5:∀l,∀s∈Δ,∀j<n s,∀x∈XJ h₀ (ζ s j) s,∀x'∈XJ h₀ (ζ s j) s,x∈T l->x'∈T l:=by
   rintro l s hs j hj _ ⟨y,hy,rfl⟩ _ ⟨y',Z3,rfl⟩ hx
   exact XZ l _ _ (uc s hs j hj y hy y' Z3) hx
  have x6:∀l,∀s∈Δ,∀j,j+1<n s->∀x∈Xz h₀ (ζ s j) (ζ s (j+1)) s,∀x'∈Xz h₀ (ζ s j) (ζ s (j+1)) s,x∈T l->x'∈T l:=by
   rintro l s hs j hj _ ⟨y,hy,t,h1,h2,rfl⟩ _ ⟨y',Z3,t',ZQ,Q2,rfl⟩ hx
   exact XZ l _ _ (fun i=>(Qu s hs y hy y' Z3).yb (Wf s hs j hj y hy t h1 h2) (Wf s hs j hj y' Z3 t' ZQ Q2) i) hx
  obtain⟨R,hR⟩:∃R,∀z∈T none, |z none| <=R:=by
   obtain⟨R,hR⟩:=isBounded_iff_forall_norm_le.1 ((hc.image (continuous_apply none)).isBounded)
   exact⟨R,fun z hz=>by simpa using hR _ ⟨z,hz,rfl⟩⟩
  exact vh hT n ζ Zv ZW Q5 hc.isClosed (fun x hx=>vX hT (F:=F) hn hζ hR (fun x hx _ t hb Xu=>XZ none x (Zx (x∘some) t) (fun i=>hb.Yu Xu i) hx) hx (hB x hx)) (fun s hs j hj ⟨x,ud,Kt⟩ x' Zj=>x5 none s hs j hj x ud x' Zj Kt) (fun s hs j hj ⟨x,J3,Kt⟩ x' Zj=>x6 none s hs j hj x J3 x' Zj Kt) (fun i=>T (some i)) (fun i s hs j hj=>z4 fun x hx x' Zj=>
   x5 (some i) s hs j hj x hx x' Zj) (fun i s hs j hj=>z4 fun x hx x' Zj=>
   x6 (some i) s hs j hj x hx x' Zj)))
lemma ue {σ:Type}[Finite σ](IH:QQ σ):QQ (Option σ):=by
 aesop(add norm-200(by
  classical
  intro S ι _ A Q6 Qv QR KT
  have:=Fintype.ofFinite σ
  have:=Fintype.ofFinite ι
  let T:Option ι->Set (Option σ->ℝ):=fun l=>l.elim S A
  have uf:∀l,IsSemialgebraic (T l):=Option.forall.2 ⟨Qv,QR⟩
  choose κ hκ Q E hQ using fun l=>(uf l).TO
  obtain⟨v,hv⟩:=yt (K:=ℝ) (σ:=σ) (Finset.univ.filter fun p:(Σ l,κ l)=>Q p.1 p.2≠0) (f:=fun p=>Q p.1 p.2) (fun p hp=>(Finset.mem_filter.1 hp).2)
  set P₀:(Σ l,κ l)->(MvPolynomial σ ℝ)[X]:=fun p=>Xk v (Q p.1 p.2)
  have ug:∀p,XK (P₀ p):=fun p=>by
   by_cases hp:Q p.1 p.2=0
   ·exact Or.inl (by simp[P₀,hp])
   ·exact Or.inr (hv p (by simp[hp]))
  set P:=Ks P₀
  have K1:∀i,XK (P i):=fun i=>(ug i.1).vy i.2
  have XZ:∀l (x y:Option σ->ℝ),(∀ i,SignType.sign ((Z1 (x∘some) (P i)).eval (x none))=SignType.sign ((Z1 (y∘some) (P i)).eval (y none)))->x∈ZT v ⁻¹' T l->y∈ZT v ⁻¹' T l:=by
   intro l x y Zc hx
   have Zs:∀(z:Option σ->ℝ) m,MvPolynomial.eval (ZT v z) (Q l m)=(Z1 (z∘some) (P (⟨l,m⟩,0))).eval (z none):=fun z m=>by
    rw[show P (⟨l,m⟩,0)=P₀ ⟨l,m⟩from rfl,yu]
    rfl
   simp only[mem_preimage]at hx ⊢
   rw[hQ l]at hx ⊢
   simp only[mem_setOf_eq]at hx ⊢
   convert hx using 2 with m
   rw[Zs,Zs]
   exact(Zc _).symm
  set S':=ZT v ⁻¹' S
  have uh:S'=ZT (-v) '' S:=(congrFun (image_eq_preimage_of_inverse (zV v) (U7 v)) S).symm
  have x7:IsCompact S':=uh ▸ Q6.image (zW _)
  obtain⟨ν,_,_,Δ,h₀,B,hT,hB,Qu⟩:=u7 IH P x7 (IsSemialgebraic.vP v Qv)
  obtain⟨κ',_,_,Δ',h',KV,ui⟩:=ub (ye P₀) K1 hT Qu (T:=fun l=>ZT v ⁻¹' T l) XZ x7 hB
  refine⟨κ',inferInstance,inferInstance,Δ',ZT v∘h',?_,fun j c hc=>?_⟩
  ·have:=KV.image (zW v).continuousOn (vM v).injOn
   rwa [vN]at this
  ·rw[image_comp]
   exact(ui j c hc).imp image_subset_iff.2 disjoint_image_left.2))
lemma uj (σ:Type)[Finite σ]:QQ σ:=Finite.induction_empty_option (P:=QQ) u3 u6 (fun h=>ue h) σ
lemma uk:YH:=by
 aesop(add norm-200(by
  intro σ _ S ι _ A Q6 Qv QR KT
  obtain⟨ν,_,_,Δ,h,hT,KU⟩:=uj σ S ι A Q6 Qv QR KT
  exact hT.w7 KU))
end Induction
end OMA.Z0.SA
end
namespace OMA.Z0.Smooth
open OMA.S_mo_291250
open scoped ContDiff Topology
structure Zo {n:ℕ} (M:Set (Space n)) (f g:Space n->Space n):Prop where
 mapsTo:Set.MapsTo f M M
 mapsTo':Set.MapsTo g M M
 left:Set.LeftInvOn g f M
 right:Set.LeftInvOn f g M
 smooth:ContDiffOn ℝ ∞ f M
 smooth':ContDiffOn ℝ ∞ g M
lemma Zo.refl {n:ℕ}(M:Set (Space n)):Zo M (fun x=>x) (fun x=>x):=⟨fun _ h=>h,fun _ h=>h,fun _ _=>rfl,fun _ _=>rfl,contDiffOn_id,contDiffOn_id⟩
lemma Zo.symm {n:ℕ}{M:Set (Space n)}{f g:Space n->Space n}(h:Zo M f g):Zo M g f:=⟨h.mapsTo',h.mapsTo,h.right,h.left,h.smooth',h.smooth⟩
lemma Zo.comp {n:ℕ}{M:Set (Space n)}{f g u v:Space n->Space n}(h:Zo M u v)(h':Zo M f g):Zo M (u∘f) (g∘v):=by
 aesop(add norm-200(by
  refine⟨h.mapsTo.comp h'.mapsTo,h'.mapsTo'.comp h.mapsTo',?_,?_,h.smooth.comp h'.smooth h'.mapsTo,h'.smooth'.comp h.smooth' h.mapsTo'⟩
  ·intro x hx
   change g (v (u (f x)))=x
   rw[h.left (h'.mapsTo hx),h'.left hx]
  ·intro x hx
   change u (f (g (v x)))=x
   rw[h'.right (h.mapsTo' hx),h.right hx]))
structure Xi {n:ℕ} (M N U:Set (Space n)) (f g:Space n->Space n):Prop where
 isOpen:IsOpen U
 subset:U⊆M
 mapsTo:Set.MapsTo f U N
 smooth:ContDiffOn ℝ ∞ f U
 left:Set.LeftInvOn g f U
 isOpen_image:IsOpen (f '' U)
 smooth':ContDiffOn ℝ ∞ g (f '' U)
lemma Xi.mono {n:ℕ}{M N U V:Set (Space n)}{f g:Space n->Space n}(h:Xi M N U f g)(hV:IsOpen V)(Jo:V⊆U):Xi M N V f g:=by
 aesop(add norm-200(by
  have himg:f '' V=f '' U∩g ⁻¹' V:=by
   ext y
   constructor
   ·rintro⟨x,hx,rfl⟩
    refine⟨⟨x,Jo hx,rfl⟩,?_⟩
    change g (f x)∈V
    rwa [h.left (Jo hx)]
   ·rintro⟨⟨x,hx,rfl⟩,hy⟩
    change g (f x)∈V at hy
    rw[h.left hx]at hy
    exact⟨x,hy,rfl⟩
  refine⟨hV,Jo.trans h.subset,h.mapsTo.mono_left Jo,h.smooth.mono Jo,h.left.mono Jo,?_,h.smooth'.mono (Set.image_mono Jo)⟩
  rw[himg]
  exact h.smooth'.continuousOn.isOpen_inter_preimage h.isOpen_image hV))
lemma Xi.postcomp {n:ℕ}{M N U:Set (Space n)}{f g u v:Space n->Space n}(h:Xi M N U f g)(hN:IsOpen N)(hu:Zo N u v):Xi M N U (u∘f) (g∘v):=by
 aesop(add norm-200(by
  have ZI:f '' U⊆N:=h.mapsTo.image_subset
  have himg:(u∘f) '' U=N∩v ⁻¹' (f '' U):=by
   ext y
   constructor
   ·rintro⟨x,hx,rfl⟩
    refine⟨hu.mapsTo (h.mapsTo hx),x,hx,?_⟩
    change f x=v (u (f x))
    rw[hu.left (h.mapsTo hx)]
   ·rintro⟨hy,x,hx,Zc⟩
    refine⟨x,hx,?_⟩
    change u (f x)=y
    rw[Zc,hu.right hy]
  refine⟨h.isOpen,h.subset,hu.mapsTo.comp h.mapsTo,hu.smooth.comp h.smooth h.mapsTo,?_,?_,?_⟩
  ·intro x hx
   change g (v (u (f x)))=x
   rw[hu.left (h.mapsTo hx),h.left hx]
  ·rw[himg]
   exact hu.smooth'.continuousOn.isOpen_inter_preimage hN h.isOpen_image
  ·rw[himg]
   exact h.smooth'.comp (hu.smooth'.mono Set.inter_subset_left) (fun y hy=>hy.2)))
lemma Xi.precomp {n:ℕ}{M N U:Set (Space n)}{f g u v:Space n->Space n}(h:Xi M N U f g)(hM:IsOpen M)(hu:Zo M u v):Xi M N (M∩u ⁻¹' U) (f∘u) (v∘g):=by
 aesop(add norm-200(by
  have himg:(f∘u) '' (M∩u ⁻¹' U)=f '' U:=by
   ext y
   constructor
   ·rintro⟨x,hx,rfl⟩
    exact⟨u x,hx.2,rfl⟩
   ·rintro⟨x,hx,rfl⟩
    have h1:u (v x)=x:=hu.right (h.subset hx)
    refine⟨v x,⟨hu.mapsTo' (h.subset hx),?_⟩,?_⟩
    ·change u (v x)∈U
     rwa [h1]
    ·change f (u (v x))=f x
     rw[h1]
  refine⟨hu.smooth.continuousOn.isOpen_inter_preimage hM h.isOpen,Set.inter_subset_left,fun x hx=>h.mapsTo hx.2,h.smooth.comp (hu.smooth.mono Set.inter_subset_left) (fun x hx=>hx.2),?_,?_,?_⟩
  ·intro x hx
   change v (g (f (u x)))=x
   rw[h.left hx.2,hu.left hx.1]
  ·rw[himg]
   exact h.isOpen_image
  ·rw[himg]
   refine hu.smooth'.comp h.smooth' ?_
   rintro _ ⟨x,hx,rfl⟩
   rw[h.left hx]
   exact h.subset hx))
lemma ul {n:ℕ}{M N:Set (Space n)}(A:ℕ->Set (Space n))(f g:ℕ->Space n->Space n)(x8:∀i,IsOpen (A i))(QR:∀i,A i⊆A (i+1))(x9:⋃i,A i=M)(hf:∀i,ContDiffOn ℝ ∞ (f i) (A i))(um:∀i,Set.EqOn (f (i+1)) (f i) (A i))(xa:∀i,IsOpen (f i '' A i))(xb:⋃i,f i '' A i=N)(XV:∀i,Set.LeftInvOn (g i) (f i) (A i))(hg:∀i,ContDiffOn ℝ ∞ (g i) (f i '' A i)):SmoothDiffeomorphic M N:=by
 aesop(add norm-200(by
  classical
  have ZW:Monotone A:=monotone_nat_of_le_succ QR
  have xc:∀i j,i<=j->Set.EqOn (f j) (f i) (A i):=by
   intro i j Z2
   induction j,Z2 using Nat.le_induction with
   | base=>exact fun x _=>rfl
   | succ j Z2 ih=>exact fun x hx=>(um j (ZW Z2 hx)).trans (ih hx)
  have Vx:∀i j,i<=j->Set.EqOn (g j) (g i) (f i '' A i):=by
   rintro i j Z2 _ ⟨x,hx,rfl⟩
   have h1:g j (f j x)=x:=XV j (ZW Z2 hx)
   rw[xc i j Z2 hx]at h1
   exact h1.trans (XV i hx).symm
  have Ub:∀x∈M,∃i,x∈A i:=by
   intro x hx
   rw[<-x9]at hx
   exact Set.mem_iUnion.mp hx
  have Uc:∀y∈N,∃i,y∈f i '' A i:=by
   intro y hy
   rw[<-xb]at hy
   exact Set.mem_iUnion.mp hy
  let F:Space n->Space n:=fun x=>if h:∃i,x∈A i then f (Nat.find h) x else x
  let G:Space n->Space n:=fun y=>if h:∃i,y∈f i '' A i then g (Nat.find h) y else y
  have hF:∀i,∀x∈A i,F x=f i x:=by
   intro i x hx
   have h:∃i,x∈A i:=⟨i,hx⟩
   have h1:F x=f (Nat.find h) x:=dif_pos h
   rw[h1]
   exact(xc _ i (Nat.find_min' h hx) (Nat.find_spec h)).symm
  have hG:∀i,∀y∈f i '' A i,G y=g i y:=by
   intro i y hy
   have h:∃i,y∈f i '' A i:=⟨i,hy⟩
   have h1:G y=g (Nat.find h) y:=dif_pos h
   rw[h1]
   exact(Vx _ i (Nat.find_min' h hy) (Nat.find_spec h)).symm
  refine⟨F,G,?_,?_,⟨?_,?_⟩,?_,?_⟩
  ·intro x hx
   obtain⟨i,hi⟩:=Ub x hx
   rw[hF i x hi,<-xb]
   exact Set.mem_iUnion.mpr ⟨i,x,hi,rfl⟩
  ·intro y hy
   obtain⟨i,x,hi,rfl⟩:=Uc y hy
   rw[hG i _ ⟨x,hi,rfl⟩,XV i hi,<-x9]
   exact Set.mem_iUnion.mpr ⟨i,hi⟩
  ·intro x hx
   obtain⟨i,hi⟩:=Ub x hx
   rw[hF i x hi,hG i _ ⟨x,hi,rfl⟩,XV i hi]
  ·intro y hy
   obtain⟨i,x,hi,rfl⟩:=Uc y hy
   rw[hG i _ ⟨x,hi,rfl⟩,XV i hi,hF i x hi]
  ·intro x hx
   obtain⟨i,hi⟩:=Ub x hx
   have h1:ContDiffAt ℝ ∞ (f i) x:=(hf i).contDiffAt ((x8 i).mem_nhds hi)
   exact(h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem ((x8 i).mem_nhds hi) (hF i))).contDiffWithinAt
  ·intro y hy
   obtain⟨i,hi⟩:=Uc y hy
   have h1:ContDiffAt ℝ ∞ (g i) y:=(hg i).contDiffAt ((xa i).mem_nhds hi)
   exact(h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem ((xa i).mem_nhds hi) (hG i))).contDiffWithinAt))
lemma un {n:ℕ}{M N:Set (Space n)}(hM:IsOpen M)(hN:IsOpen N)(J I:Set (Space n)->(Space n->Space n)->Prop)(hJ:∀K j,J K j->∃U g,K⊆U/\Xi M N U j g)(hI:∀L i,I L i->Set.MapsTo i L M/\ContinuousOn i L)(h0:∃j,J ∅ j)(uo:∀K j,J K j->∀L,L⊆N->IsCompact L->∃i,I L i/\∃a a',Zo M a a'/\Set.EqOn a (i∘j) K)(uq:∀L i,I L i->∀K,K⊆M->IsCompact K->∃j,J K j/\∃b b',Zo N b b'/\Set.EqOn b (j∘i) L):SmoothDiffeomorphic M N:=by
 aesop(add norm-200(by
  obtain⟨K,QS,X7⟩:IsSigmaCompact M:=by
   have:=hM.locallyCompactSpace
   exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain⟨L,Qt,Wg⟩:IsSigmaCompact N:=by
   have:=hN.locallyCompactSpace
   exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have ur:∀i,K i⊆M:=fun i=>X7 ▸ Set.subset_iUnion K i
  have us:∀i,L i⊆N:=fun i=>Wg ▸ Set.subset_iUnion L i
  let Q:Set (Space n)->(Space n->Space n)->Prop:=fun V f=>
   IsOpen V/\IsCompact (closure V)/\closure V⊆M/\∃p p' q q' j,Zo M p p'/\Zo N q q'/\J (p '' closure V) j/\f=q∘j∘p
  have ut:∀V f,Q V f->∃g,Xi M N V f g:=by
   rintro V f ⟨Wh,KW,Wi,p,p',q,q',j,hp,hq,hj,rfl⟩
   obtain⟨U,g,Wj,hE⟩:=hJ _ _ hj
   refine⟨_,((hE.precomp hM hp).postcomp hN hq).mono Wh ?_⟩
   intro x hx
   exact⟨Wi (subset_closure hx),Wj ⟨x,subset_closure hx,rfl⟩⟩
  have step:∀V f,Q V f->∀C,C⊆M->IsCompact C->∀D,D⊆N->IsCompact D->∃V' f',Q V' f'/\V⊆V'/\C⊆V'/\Set.EqOn f' f V/\D⊆f' '' V':=by
   rintro V f ⟨Wh,KW,Wi,p,p',q,q',j,hp,hq,hj,rfl⟩ C Wk hC D Ud hD
   obtain⟨U,g,Wj,hE⟩:=hJ _ _ hj
   have uu:IsCompact (p '' closure V):=KW.image_of_continuousOn (hp.smooth.continuousOn.mono Wi)
   have xd:IsCompact (q' '' D):=hD.image_of_continuousOn (hq.smooth'.continuousOn.mono Ud)
   have uv:IsCompact (q' '' D∪j '' (p '' closure V)):=xd.union (uu.image_of_continuousOn (hE.smooth.continuousOn.mono Wj))
   have xe:q' '' D∪j '' (p '' closure V)⊆N:=by
    refine Set.union_subset ?_ ?_
    ·exact(hq.mapsTo'.mono_left Ud).image_subset
    ·exact(hE.mapsTo.mono_left Wj).image_subset
   obtain⟨i,hi,a,a',ha,Jp⟩:=uo _ _ hj _ xe uv
   obtain⟨uw,Ue⟩:=hI _ _ hi
   have ZR:Zo M (a∘p) (p'∘a'):=ha.comp hp
   have Uf:i '' (q' '' D)⊆M:=(uw.mono_left Set.subset_union_left).image_subset
   have ux:IsCompact (i '' (q' '' D)):=xd.image_of_continuousOn (Ue.mono Set.subset_union_left)
   have uy:IsCompact (closure V∪C∪(p'∘a') '' (i '' (q' '' D))):=(KW.union hC).union (ux.image_of_continuousOn (ZR.smooth'.continuousOn.mono Uf))
   have uz:closure V∪C∪(p'∘a') '' (i '' (q' '' D))⊆M:=Set.union_subset (Set.union_subset Wi Wk) (ZR.mapsTo'.mono_left Uf).image_subset
   obtain⟨V',uD,Ug,Uh,xf⟩:=exists_open_between_and_isCompact_closure uy hM uz
   obtain⟨j',Xe,b,b',hb,KX⟩:=uq _ _ hi ((a∘p) '' closure V') (ZR.mapsTo.mono_left Uh).image_subset (xf.image_of_continuousOn (ZR.smooth.continuousOn.mono Uh))
   have key:∀y∈q' '' D∪j '' (p '' closure V),b' (j' (i y))=y:=by
    intro y hy
    have h1:b y=j' (i y):=KX hy
    rw[<-h1]
    exact hb.left (xe hy)
   refine⟨V',(q∘b')∘j'∘(a∘p),⟨uD,xf,Uh,a∘p,p'∘a',q∘b',b∘q',j',ZR,hq.comp hb.symm,Xe,rfl⟩,?_,?_,?_,?_⟩
   ·exact fun x hx=>Ug (Or.inl (Or.inl (subset_closure hx)))
   ·exact fun x hx=>Ug (Or.inl (Or.inr hx))
   ·intro x hx
    have h1:a (p x)=i (j (p x)):=Jp ⟨x,subset_closure hx,rfl⟩
    change q (b' (j' (a (p x))))=q (j (p x))
    rw[h1,key _ (Or.inr ⟨p x,⟨x,subset_closure hx,rfl⟩,rfl⟩)]
   ·intro y hy
    have hz:i (q' y)∈M:=Uf ⟨q' y,⟨y,hy,rfl⟩,rfl⟩
    refine⟨p' (a' (i (q' y))),Ug (Or.inr ⟨i (q' y),⟨q' y,⟨y,hy,rfl⟩,rfl⟩,rfl⟩),?_⟩
    change q (b' (j' (a (p (p' (a' (i (q' y))))))))=y
    have h2:a (p (p' (a' (i (q' y)))))=i (q' y):=ZR.right hz
    rw[h2,key _ (Or.inl ⟨y,hy,rfl⟩),hq.right (Ud hy)]
  let S:={s:Set (Space n)×(Space n->Space n) // Q s.1 s.2}
  have step':∀(i:ℕ) (s:S),∃t:S,s.1.1⊆t.1.1/\K i⊆t.1.1/\Set.EqOn t.1.2 s.1.2 s.1.1/\L i⊆t.1.2 '' t.1.1:=by
   intro i s
   obtain⟨V',f',h1,h2,h3,h4,h5⟩:=step s.1.1 s.1.2 s.2 (K i) (ur i) (QS i) (L i) (us i) (Qt i)
   exact⟨⟨(V',f'),h1⟩,h2,h3,h4,h5⟩
  choose nxt hn1 hn2 hn3 hn4 using step'
  obtain⟨j0,uF⟩:=h0
  have uG:Q ∅ ((fun x=>x)∘j0∘(fun x=>x)):=by
   refine⟨isOpen_empty,by simp,by simp,_,_,_,_,j0,Zo.refl M,Zo.refl N,?_,rfl⟩
   simpa using uF
  let sq:ℕ->S:=fun i=>Nat.rec ⟨(∅,_),uG⟩ (fun i s=>nxt i s) i
  choose g hg using fun i=>ut _ _ (sq i).2
  refine ul (fun i=>(sq i).1.1) (fun i=>(sq i).1.2) g (fun i=>(hg i).isOpen) (fun i=>hn1 i (sq i)) ?_ (fun i=>(hg i).smooth) (fun i=>hn3 i (sq i)) (fun i=>(hg i).isOpen_image) ?_ (fun i=>(hg i).left) (fun i=>(hg i).smooth')
  ·apply Set.Subset.antisymm
   ·exact Set.iUnion_subset fun i=>(hg i).subset
   ·rw[<-X7]
    exact Set.iUnion_subset fun i x hx=>Set.mem_iUnion.mpr ⟨i+1,hn2 i (sq i) hx⟩
  ·apply Set.Subset.antisymm
   ·exact Set.iUnion_subset fun i=>(hg i).mapsTo.image_subset
   ·rw[<-Wg]
    exact Set.iUnion_subset fun i x hx=>Set.mem_iUnion.mpr ⟨i+1,hn4 i (sq i) hx⟩))
lemma uH {n:ℕ}{M:Set (Space n)}(P:Space n->Space n)(hP:ContDiff ℝ ∞ P)(hL:LipschitzWith (1/2) P)(h0:∀x,x∉M->P x=0):∃g,Zo M (fun x=>x+P x) g:=by
 aesop(add norm-200(by
  have hA:ApproximatesLinearOn (fun x=>x+P x) ((ContinuousLinearEquiv.refl ℝ (Space n):Space n ≃L[ℝ] Space n):Space n →L[ℝ] Space n) Set.univ (1/2):=by
   intro x _ y _
   have h1:x+P x-(y+P y)-(x-y)=P x-P y:=by abel
   have h2:=hL.dist_le_mul x y
   rw[dist_eq_norm,dist_eq_norm]at h2
   change ‖x+P x-(y+P y)-(x-y)‖<=_
   rw[h1]
   exact h2
  have hc:Subsingleton (Space n)\/(1/2:NNReal)<‖((ContinuousLinearEquiv.refl ℝ (Space n)).symm:Space n →L[ℝ] Space n)‖₊⁻¹:=by
   rcases subsingleton_or_nontrivial (Space n)with h | h
   ·exact Or.inl h
   ·right
    have h1:‖((ContinuousLinearEquiv.refl ℝ (Space n)).symm:Space n →L[ℝ] Space n)‖₊=1:=NNReal.eq ContinuousLinearMap.norm_id
    rw[h1,inv_one,<-NNReal.coe_lt_coe]
    norm_num
  let e:Space n ≃ₜ Space n:=hA.toHomeomorph _ hc
  have he:∀x,e x=x+P x:=fun x=>rfl
  have ZF:∀x,Function.Injective ((ContinuousLinearMap.id ℝ (Space n)+fderiv ℝ P x:Space n →L[ℝ] Space n):Space n →ₗ[ℝ] Space n):=by
   intro x
   rw[<-LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
   intro v hv
   have h1:v+fderiv ℝ P x v=0:=hv
   have h2:‖fderiv ℝ P x v‖<=1/2*‖v‖:=by
    refine((fderiv ℝ P x).le_opNorm v).trans ?_
    have h3:‖fderiv ℝ P x‖<=((1/2:NNReal):ℝ):=norm_fderiv_le_of_lipschitz ℝ hL
    have h4:((1/2:NNReal):ℝ)=1/2:=by norm_num
    rw[h4]at h3
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg v)
   have h5:‖v‖=‖fderiv ℝ P x v‖:=by
    have h7:=congrArg norm (eq_neg_of_add_eq_zero_left h1)
    rwa [norm_neg]at h7
   have h6:‖v‖=0:=by linarith[norm_nonneg v]
   exact norm_eq_zero.mp h6
  have hn:(∞:WithTop ℕ∞)≠0:=by simp
  have hd:∀x,HasFDerivAt e ((LinearEquiv.ofInjectiveEndo _ (ZF x)).toContinuousLinearEquiv:Space n →L[ℝ] Space n) x:=by
   intro x
   have h1:((LinearEquiv.ofInjectiveEndo _ (ZF x)).toContinuousLinearEquiv:Space n →L[ℝ] Space n)=ContinuousLinearMap.id ℝ (Space n)+fderiv ℝ P x:=ContinuousLinearMap.ext fun v=>rfl
   rw[h1]
   change HasFDerivAt (fun x=>x+P x) _ x
   exact(hasFDerivAt_id x).add (hP.differentiable hn x).hasFDerivAt
  have QP:ContDiff ℝ ∞ e:=contDiff_id.add hP
  have uI:ContDiff ℝ ∞ e.symm:=e.contDiff_symm hd QP
  refine⟨e.symm,?_,?_,fun x _=>e.symm_apply_apply x,fun x _=>e.apply_symm_apply x,QP.contDiffOn,uI.contDiffOn⟩
  ·intro x hx
   by_contra h
   change x+P x∉M at h
   have h1:e (x+P x)=e x:=by rw[he,he,h0 _ h,add_zero]
   rw[e.injective h1]at h
   exact h hx
  ·intro y hy
   by_contra h
   have h1:e (e.symm y)=y:=e.apply_symm_apply y
   rw[he,h0 _ h,add_zero]at h1
   rw[h1]at h
   exact h hy))
lemma uJ {n:ℕ}{M O K:Set (Space n)}(F:ℝ×Space n->Space n)(t:ℝ)(g:Space n->Space n)(hK:IsCompact K)(QT:K⊆O)(hF:ContDiffOn ℝ ∞ F (Set.univ ×ˢ O))(hO:IsOpen O)(XA:∀x∈O,F (t,x)∈M)(Qw:∀x∈O,g (F (t,x))=x)(hW:IsOpen ((fun x=>F (t,x)) '' O))(hg:ContDiffOn ℝ ∞ g ((fun x=>F (t,x)) '' O)):∀ᶠ s in 𝓝 t,∃a a',Zo M a a'/\∀x∈K,a (F (t,x))=F (s,x):=by
 aesop(add norm-200(by
  set W:=(fun x=>F (t,x)) '' O with Pp
  have hn:(∞:WithTop ℕ∞)≠0:=by simp
  have uK:Set.MapsTo g W O:=by
   rintro _ ⟨x,hx,rfl⟩
   change g (F (t,x))∈O
   rwa [Qw x hx]
  have uL:∀z∈W,F (t,g z)=z:=by
   rintro _ ⟨x,hx,rfl⟩
   change F (t,g (F (t,x)))=F (t,x)
   rw[Qw x hx]
  have uM:W⊆M:=by
   rintro _ ⟨x,hx,rfl⟩
   exact XA x hx
  have Zv:ContinuousOn (fun x=>F (t,x)) O:=hF.continuousOn.comp (by fun_prop) (fun x hx=>⟨Set.mem_univ _,hx⟩)
  have hC:IsCompact ((fun x=>F (t,x)) '' K):=hK.image_of_continuousOn (Zv.mono QT)
  obtain⟨V,Wh,uN,Ui,KW⟩:=exists_open_between_and_isCompact_closure hC hW (Set.image_mono QT)
  obtain⟨c,uO,-,uP,uQ⟩:=exists_contMDiff_support_eq_eq_one_iff (modelWithCornersSelf ℝ (Space n)) (n:=(⊤:ℕ∞)) Wh hC.isClosed uN
  have uR:ContDiff ℝ ∞ c:=uO.contDiff
  have Uj:∀z,z∉closure V->c z=0:=by
   intro z hz
   by_contra h
   have h1:z∈Function.support c:=h
   rw[uP]at h1
   exact hz (subset_closure h1)
  let P:ℝ×Space n->Space n:=fun p=>c p.2•(F (p.1,g p.2)-p.2)
  have xg:∀p:ℝ×Space n,p.2∉closure V->P =ᶠ[𝓝 p] fun _=>0:=by
   intro p hp
   have h1:{q:ℝ×Space n | q.2∈(closure V)ᶜ}∈𝓝 p:=(isClosed_closure.isOpen_compl.preimage continuous_snd).mem_nhds hp
   filter_upwards [h1]with q hq
   change c q.2•(F (q.1,g q.2)-q.2)=0
   rw[Uj _ hq,zero_smul]
  have Uk:ContDiff ℝ ∞ P:=by
   rw[contDiff_iff_contDiffAt]
   intro p
   by_cases hp:p.2∈closure V
   ·have h1:ContDiffOn ℝ ∞ (fun q:ℝ×Space n=>g q.2) (Set.univ ×ˢ W):=hg.comp contDiff_snd.contDiffOn (fun q hq=>hq.2)
    have h2:ContDiffOn ℝ ∞ (fun q:ℝ×Space n=>F (q.1,g q.2)) (Set.univ ×ˢ W):=hF.comp (contDiff_fst.contDiffOn.prodMk h1) (fun q hq=>⟨Set.mem_univ _,uK hq.2⟩)
    have h3:ContDiffOn ℝ ∞ P (Set.univ ×ˢ W):=(uR.comp contDiff_snd).contDiffOn.smul (h2.sub contDiff_snd.contDiffOn)
    exact h3.contDiffAt ((isOpen_univ.prod hW).mem_nhds ⟨Set.mem_univ _,Ui hp⟩)
   ·exact contDiffAt_const.congr_of_eventuallyEq (xg p hp)
  have uU:∀z,P (t,z)=0:=by
   intro z
   by_cases hz:z∈closure V
   ·change c z•(F (t,g z)-z)=0
    rw[uL z (Ui hz),sub_self,smul_zero]
   ·change c z•(F (t,g z)-z)=0
    rw[Uj z hz,zero_smul]
  have Xv:∀s z,HasFDerivAt (fun z=>P (s,z)) ((fderiv ℝ P (s,z)).comp (ContinuousLinearMap.inr ℝ ℝ (Space n))) z:=by
   intro s z
   exact((Uk.differentiable hn) (s,z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)
  let D:ℝ×Space n->ℝ:=fun p=>
   ‖(fderiv ℝ P p).comp (ContinuousLinearMap.inr ℝ ℝ (Space n))‖
  have Wl:Continuous D:=((Uk.continuous_fderiv (by simp)).clm_comp continuous_const).norm
  have uV:∀z,D (t,z)=0:=by
   intro z
   have h1:HasFDerivAt (fun z=>P (t,z)) (0:Space n →L[ℝ] Space n) z:=by
    have h2:(fun z=>P (t,z))=fun _=>(0:Space n):=funext uU
    rw[h2]
    exact hasFDerivAt_const 0 z
   change ‖(fderiv ℝ P (t,z)).comp (ContinuousLinearMap.inr ℝ ℝ (Space n))‖=0
   rw[(Xv t z).unique h1,norm_zero]
  have Zs:∀ᶠ s in 𝓝 t,∀z∈closure V,D (s,z)<1/2:=by
   apply KW.eventually_forall_of_forall_eventually
   intro z _
   have h1:D (t,z)<1/2:=by rw[uV z]; norm_num
   exact Wl.continuousAt.eventually_lt continuousAt_const h1
  filter_upwards [Zs]with s hs
  have xh:ContDiff ℝ ∞ (fun z=>P (s,z)):=Uk.comp (contDiff_const.prodMk contDiff_id)
  have uW:LipschitzWith (1/2) (fun z=>P (s,z)):=by
   refine lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ) (xh.differentiable hn) ?_
   intro z
   rw[(Xv s z).fderiv,<-NNReal.coe_le_coe]
   have h4:((1/2:NNReal):ℝ)=1/2:=by norm_num
   rw[h4]
   by_cases hz:z∈closure V
   ·exact(hs z hz).le
   ·have h1:fderiv ℝ P (s,z)=0:=by
     rw[(xg (s,z) hz).fderiv_eq]
     simp
    rw[h1]
    simp
  obtain⟨a',ha⟩:=uH (M:=M) (fun z=>P (s,z)) xh uW (by
   intro z hz
   change c z•(F (s,g z)-z)=0
   rw[Uj z (fun h=>hz (uM (Ui h))),zero_smul])
  refine⟨_,a',ha,?_⟩
  intro x hx
  change F (t,x)+c (F (t,x))•(F (s,g (F (t,x)))-F (t,x))=F (s,x)
  rw[(uQ (F (t,x))).mp ⟨x,hx,rfl⟩,Qw x (QT hx),one_smul]
  abel))
lemma uX {n:ℕ}{M O K:Set (Space n)}(F:ℝ×Space n->Space n)(g:ℝ->Space n->Space n)(hK:IsCompact K)(QT:K⊆O)(hF:ContDiffOn ℝ ∞ F (Set.univ ×ˢ O))(hO:IsOpen O)(XA:∀t,∀x∈O,F (t,x)∈M)(Qw:∀t,∀x∈O,g t (F (t,x))=x)(hW:∀t,IsOpen ((fun x=>F (t,x)) '' O))(hg:∀t,ContDiffOn ℝ ∞ (g t) ((fun x=>F (t,x)) '' O))(s t:ℝ):∃a a',Zo M a a'/\∀x∈K,a (F (s,x))=F (t,x):=by
 aesop(add norm-200(by
  have Wb:=fun t=>uJ F t (g t) hK QT hF hO (XA t) (Qw t) (hW t) (hg t)
  let R:Set ℝ:={t | ∃a a',Zo M a a'/\∀x∈K,a (F (s,x))=F (t,x)}
  have uY:IsOpen R:=by
   rw[isOpen_iff_mem_nhds]
   rintro r ⟨a,a',ha,Jp⟩
   filter_upwards [Wb r]with u hu
   obtain⟨b,b',hb,KX⟩:=hu
   refine⟨b∘a,a'∘b',hb.comp ha,fun x hx=>?_⟩
   change b (a (F (s,x)))=F (u,x)
   rw[Jp x hx,KX x hx]
  have uZ:IsClosed R:=by
   rw[<-isOpen_compl_iff,isOpen_iff_mem_nhds]
   intro r hr
   filter_upwards [Wb r]with u hu
   rintro⟨a,a',ha,Jp⟩
   obtain⟨b,b',hb,KX⟩:=hu
   refine hr ⟨b'∘a,a'∘b,hb.symm.comp ha,fun x hx=>?_⟩
   change b' (a (F (s,x)))=F (r,x)
   rw[Jp x hx,<-KX x hx,hb.left (XA r x (QT hx))]
  have t6:R=Set.univ:=IsClopen.eq_univ ⟨uZ,uY⟩ ⟨s,_,_,Zo.refl M,fun x _=>rfl⟩
  have:t∈R:=t6 ▸ Set.mem_univ t
  exact this))
lemma xi {n:ℕ}{O W:Set (Space n)}{f g:Space n->Space n}(hO:IsOpen O)(hW:IsOpen W)(hf:ContDiffOn ℝ ∞ f O)(hg:ContDiffOn ℝ ∞ g W)(XA:Set.MapsTo f O W)(hl:Set.LeftInvOn g f O):IsOpen (f '' O):=by
 aesop(add norm-200(by
  have hn:(∞:WithTop ℕ∞)≠0:=by simp
  rw[isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  have h1:ContDiffAt ℝ ∞ f x:=hf.contDiffAt (hO.mem_nhds hx)
  have h2:ContDiffAt ℝ ∞ g (f x):=hg.contDiffAt (hW.mem_nhds (XA hx))
  have h3:HasFDerivAt f (fderiv ℝ f x) x:=(h1.differentiableAt hn).hasFDerivAt
  have h4:HasFDerivAt g (fderiv ℝ g (f x)) (f x):=(h2.differentiableAt hn).hasFDerivAt
  have h5:HasFDerivAt (g∘f) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x:=h4.comp x h3
  have h6:(g∘f) =ᶠ[𝓝 x] id:=by
   filter_upwards [hO.mem_nhds hx]with y hy
   exact hl hy
  have h7:HasFDerivAt (g∘f) (ContinuousLinearMap.id ℝ (Space n)) x:=(hasFDerivAt_id x).congr_of_eventuallyEq h6
  have h8:=h5.unique h7
  have h9:∀u,fderiv ℝ g (f x) (fderiv ℝ f x u)=u:=fun u=>
   congrArg (fun T:Space n →L[ℝ] Space n=>T u) h8
  have ZF:Function.Injective ((fderiv ℝ f x:Space n →L[ℝ] Space n):Space n →ₗ[ℝ] Space n):=by
   intro v w t7
   have KY:fderiv ℝ f x v=fderiv ℝ f x w:=t7
   exact(h9 v).symm.trans ((congrArg (fun u=>fderiv ℝ g (f x) u) KY).trans (h9 w))
  have t8:((LinearEquiv.ofInjectiveEndo _ ZF).toContinuousLinearEquiv:Space n →L[ℝ] Space n)=fderiv ℝ f x:=ContinuousLinearMap.ext fun v=>rfl
  have he:HasFDerivAt f ((LinearEquiv.ofInjectiveEndo _ ZF).toContinuousLinearEquiv:Space n →L[ℝ] Space n) x:=by
   rw[t8]
   exact h3
  rw[<-(h1.hasStrictFDerivAt' he hn).map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (hO.mem_nhds hx)))
lemma Xi.of_leftInverse {n:ℕ}{M N O W:Set (Space n)}{f g:Space n->Space n}(hO:IsOpen O)(t9:O⊆M)(hW:IsOpen W)(hf:ContDiffOn ℝ ∞ f O)(hg:ContDiffOn ℝ ∞ g W)(XA:Set.MapsTo f O W)(hN:Set.MapsTo f O N)(hl:Set.LeftInvOn g f O):Xi M N O f g:=⟨hO,t9,hN,hf,hl,xi hO hW hf hg XA hl,hg.mono XA.image_subset⟩
lemma ta {n:ℕ}{M K:Set (Space n)}{T T':Set (ℝ×Space n)}(F G:ℝ×Space n->Space n)(hT:IsOpen T)(KV:IsOpen T')(hK:IsCompact K)(te:∀t∈Set.Icc (0:ℝ) 1,∀x∈K,(t,x)∈T)(hF:ContDiffOn ℝ ∞ F T)(hG:ContDiffOn ℝ ∞ G T')(hM:∀p∈T,F p∈M)(XA:∀p∈T,(p.1,F p)∈T')(Qw:∀p∈T,G (p.1,F p)=p.2):∃a a',Zo M a a'/\∀x∈K,a (F (0,x))=F (1,x):=by
 aesop(add norm-200(by
  obtain⟨u,O,-,hO,hu,QT,tf⟩:=generalized_tube_lemma isCompact_Icc hK hT (s:=Set.Icc (0:ℝ) 1) (fun p hp=>te p.1 hp.1 p.2 hp.2)
  let c:ℝ->ℝ:=Real.smoothTransition
  have hc:ContDiff ℝ ∞ c:=Real.smoothTransition.contDiff
  have KZ:∀t,∀x∈O,(c t,x)∈T:=fun t x hx=>
   tf ⟨hu ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩,hx⟩
  have KO:ContDiffOn ℝ ∞ (fun p:ℝ×Space n=>F (c p.1,p.2)) (Set.univ ×ˢ O):=hF.comp ((hc.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun p hp=>KZ p.1 p.2 hp.2)
  have K0:∀t,IsOpen {z:Space n | (c t,z)∈T'}:=fun t=>
   KV.preimage (by fun_prop:Continuous fun z:Space n=>(c t,z))
  have QI:∀t,ContDiffOn ℝ ∞ (fun z=>G (c t,z)) {z:Space n | (c t,z)∈T'}:=fun t=>
   hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz=>hz)
  have xj:∀t,Set.MapsTo (fun x=>F (c t,x)) O {z:Space n | (c t,z)∈T'}:=fun t x hx=>XA _ (KZ t x hx)
  have tg:∀t,ContDiffOn ℝ ∞ (fun x=>F (c t,x)) O:=fun t=>
   hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx=>KZ t x hx)
  have hl:∀t,∀x∈O,G (c t,F (c t,x))=x:=fun t x hx=>Qw _ (KZ t x hx)
  obtain⟨a,a',ha,Jp⟩:=uX (M:=M) (fun p=>F (c p.1,p.2)) (fun t z=>G (c t,z)) hK QT KO hO (fun t x hx=>hM _ (KZ t x hx)) hl (fun t=>xi hO (K0 t) (tg t) (QI t) (xj t) (hl t)) (fun t=>(QI t).mono (xj t).image_subset) 0 1
  refine⟨a,a',ha,fun x hx=>?_⟩
  have h1:=Jp x hx
  have h0:c 0=0:=Real.smoothTransition.zero
  have h2:c 1=1:=Real.smoothTransition.one
  change a (F (c 0,x))=F (c 1,x)at h1
  rwa [h0,h2]at h1))
end OMA.Z0.Smooth
namespace OMA.Z0.xk
open OMA.S_mo_291250 OMA.Z0.Smooth
open scoped ContDiff Topology
abbrev P (m:ℕ):=Space m×Space m×Space m
def cyl {n m:ℕ}(e:Space n ≃L[ℝ] P m)(M:Set (Space m)):Set (Space n):={z | (e z).1∈M}
lemma Wm {n m:ℕ}(e:Space n ≃L[ℝ] P m){M:Set (Space m)}(hM:IsOpen M):IsOpen (cyl e M):=hM.preimage (continuous_fst.comp e.continuous)
def swp (m:ℕ):P m ≃L[ℝ] P m:=(LinearEquiv.toContinuousLinearEquiv { toFun:=fun p=>(p.2.1,p.1,p.2.2),invFun:=fun p=>(p.2.1,p.1,p.2.2),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl } )
lemma xl {n m:ℕ}(e:Space n ≃L[ℝ] P m):(e.trans (swp m)).trans (swp m)=e:=by
 ext z:1
 rfl
def blocks {n m:ℕ}(σ:Fin m ⊕ Fin m ⊕ Fin m ≃ Fin n):Space n ≃L[ℝ] P m:=(LinearEquiv.toContinuousLinearEquiv { toFun:=fun z=>(fun i=>z (σ (Sum.inl i)),fun i=>z (σ (Sum.inr (Sum.inl i))),fun i=>z (σ (Sum.inr (Sum.inr i)))),invFun:=fun p k=>Sum.elim p.1 (Sum.elim p.2.1 p.2.2) (σ.symm k),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,left_inv:=fun z=>by
                                                                                                                              funext k
                                                                                                                              obtain⟨j,rfl⟩:=σ.surjective k
                                                                                                                              rcases j with j | j | j <;> simp,right_inv:=fun p=>by simp } )
def idx (m:ℕ):Fin m ⊕ Fin m ⊕ Fin m ≃ Fin (3*m):=((Equiv.refl (Fin m)).sumCongr finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by ring)))
lemma cda {A B C:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][NormedAddCommGroup B][NormedSpace ℝ B][NormedAddCommGroup C][NormedSpace ℝ C]{f:B->C}{M:Set B}{r:A->B}{p:A}(hf:ContDiffOn ℝ ∞ f M)(hM:IsOpen M)(hr:ContDiffAt ℝ ∞ r p)(hp:r p∈M):ContDiffAt ℝ ∞ (fun q=>f (r q)) p:=(hf.contDiffAt (hM.mem_nhds hp)).comp p hr
lemma nh {A B:Type*}[TopologicalSpace A][TopologicalSpace B]{M:Set B}{r:A->B}{p:A}(hr:ContinuousAt r p)(hM:IsOpen M)(hp:r p∈M):∀ᶠ q in 𝓝 p,r q∈M:=hr.preimage_mem_nhds (hM.mem_nhds hp)
def shear {n m:ℕ}(e:Space n ≃L[ℝ] P m)(f:Space m->Space m)(ε:ℝ):Space n->Space n:=fun z=>e.symm ((e z).1,f (e z).1+ε•(e z).2.1,(e z).2.2)
def Good {n m:ℕ}(e:Space n ≃L[ℝ] P m)(f:Space m->Space m)(N:Set (Space m))(ε:ℝ)(K:Set (Space n)):Prop:=0<ε/\∀z∈K,∀s∈Set.Icc (0:ℝ) 1,f (e z).1+(s*ε)•(e z).2.1∈N
lemma xm {n m:ℕ}(e:Space n ≃L[ℝ] P m){f:Space m->Space m}{M N:Set (Space m)}(hM:IsOpen M)(hN:IsOpen N)(hf:ContDiffOn ℝ ∞ f M){ε:ℝ}{K:Set (Space n)}(hK:K⊆cyl e M)(hg:Good e f N ε K):∃U g,K⊆U/\Xi (cyl e M) (cyl (e.trans (swp m)) N) U (shear e f ε) g:=by
 aesop(add norm-200(by
  have he:ContDiff ℝ ∞ (fun z:Space n=>e z):=e.contDiff
  have h1:ContDiffOn ℝ ∞ (fun z=>f (e z).1) (cyl e M):=hf.comp (contDiff_fst.comp he).contDiffOn (fun z hz=>hz)
  have h2:ContDiffOn ℝ ∞ (fun z=>f (e z).1+ε•(e z).2.1) (cyl e M):=h1.add (contDiff_const.fun_smul (contDiff_fst.comp (contDiff_snd.comp he))).contDiffOn
  refine⟨cyl e M∩(fun z=>f (e z).1+ε•(e z).2.1) ⁻¹' N,fun z=>e.symm ((e z).1,ε⁻¹•((e z).2.1-f (e z).1),(e z).2.2),?_,?_⟩
  ·intro z hz
   refine⟨hK hz,?_⟩
   have:=hg.2 z hz 1 ⟨zero_le_one,le_rfl⟩
   rwa [one_mul]at this
  ·refine Xi.of_leftInverse (W:=cyl e M) (h2.continuousOn.isOpen_inter_preimage (Wm e hM) hN) Set.inter_subset_left (Wm e hM) ?_ ?_ ?_ ?_ ?_
   ·exact e.symm.contDiff.comp_contDiffOn (((contDiff_fst.comp he).contDiffOn.prodMk (h2.prodMk (contDiff_snd.comp (contDiff_snd.comp he)).contDiffOn)).mono Set.inter_subset_left)
   ·exact e.symm.contDiff.comp_contDiffOn ((contDiff_fst.comp he).contDiffOn.prodMk ((contDiffOn_const.fun_smul ((contDiff_fst.comp (contDiff_snd.comp he)).contDiffOn.sub h1)).prodMk (contDiff_snd.comp (contDiff_snd.comp he)).contDiffOn))
   ·intro z hz
    change (e (e.symm _)).1∈M
    rw[e.apply_symm_apply]
    exact hz.1
   ·intro z hz
    change (swp m (e (e.symm _))).1∈N
    rw[e.apply_symm_apply]
    exact hz.2
   ·intro z hz
    change e.symm ((e (e.symm _)).1,ε⁻¹•((e (e.symm _)).2.1-f (e (e.symm _)).1),(e (e.symm _)).2.2)=z
    rw[e.apply_symm_apply]
    change e.symm ((e z).1,ε⁻¹•(f (e z).1+ε•(e z).2.1-f (e z).1),(e z).2.2)=z
    rw[add_sub_cancel_left,inv_smul_smul₀ hg.1.ne']
    exact e.symm_apply_apply z))
lemma xn {n m:ℕ}(e:Space n ≃L[ℝ] P m){f:Space m->Space m}{M N:Set (Space m)}(hM:IsOpen M)(hN:IsOpen N)(hf:ContDiffOn ℝ ∞ f M)(QU:Set.MapsTo f M N){K:Set (Space n)}(hK:K⊆cyl e M)(QS:IsCompact K):∀ᶠ ε in 𝓝[>] (0:ℝ),Good e f N ε K:=by
 aesop(add norm-200(by
  have h1:∀ᶠ ε in 𝓝 (0:ℝ),∀q∈Set.Icc (0:ℝ) 1 ×ˢ K,f (e q.2).1+(q.1*ε)•(e q.2).2.1∈N:=by
   apply (isCompact_Icc.prod QS).eventually_forall_of_forall_eventually
   rintro⟨t,z⟩ ⟨-,hz⟩
   have h2:ContinuousAt (fun p:ℝ×ℝ×Space n=>f (e p.2.2).1) (0,t,z):=ContinuousAt.comp (f:=fun p:ℝ×ℝ×Space n=>(e p.2.2).1) (hf.continuousOn.continuousAt (hM.mem_nhds (hK hz))) (continuous_fst.comp (e.continuous.comp (continuous_snd.comp continuous_snd))).continuousAt
   have h3:ContinuousAt (fun p:ℝ×ℝ×Space n=>f (e p.2.2).1+(p.2.1*p.1)•(e p.2.2).2.1) (0,t,z):=h2.add (((continuous_fst.comp continuous_snd).mul continuous_fst).fun_smul (continuous_fst.comp (continuous_snd.comp (e.continuous.comp (continuous_snd.comp continuous_snd))))).continuousAt
   refine nh h3 hN ?_
   change f (e z).1+(t*0)•(e z).2.1∈N
   rw[mul_zero,zero_smul,add_zero]
   exact QU (hK hz)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]with ε h2 h3
  exact⟨h3,fun z hz s hs=>h2 (s,z) ⟨hs,hz⟩⟩))
lemma phase {n m:ℕ}(e:Space n ≃L[ℝ] P m){M:Set (Space m)}{K:Set (Space n)}(hK:IsCompact K)(d:ℝ×ℝ->ℝ)(hd:Continuous d)(Vn:∀δ,0<δ->∀t∈Set.Icc (0:ℝ) 1,0<d (δ,t))(S S':Set (ℝ×ℝ×P m))(F G:ℝ×ℝ×P m->P m)(hS:∀p∈S,S∈𝓝 p)(hF:∀p∈S,ContDiffAt ℝ ∞ F p)(YA:∀p∈S',0<p.1->0<d (p.1,p.2.1)->S'∈𝓝 p/\ContDiffAt ℝ ∞ G p)(th:∀t∈Set.Icc (0:ℝ) 1,∀z∈K,(0,t,e z)∈S)(hM:∀p∈S,(F p).1∈M)(XA:∀p∈S,0<p.1->0<d (p.1,p.2.1)->(p.1,p.2.1,F p)∈S')(Qw:∀p∈S,0<p.1->0<d (p.1,p.2.1)->G (p.1,p.2.1,F p)=p.2.2):∀ᶠ δ in 𝓝[>] (0:ℝ),∃a a',Zo (cyl e M) a a'/\∀z∈K,a (e.symm (F (δ,0,e z)))=e.symm (F (δ,1,e z)):=by
 aesop(add norm-200(by
  have h1:∀ᶠ δ in 𝓝 (0:ℝ),∀q∈Set.Icc (0:ℝ) 1 ×ˢ K,(δ,q.1,e q.2)∈S:=by
   apply (isCompact_Icc.prod hK).eventually_forall_of_forall_eventually
   rintro⟨t,z⟩ ⟨ht,hz⟩
   have hc:Continuous (fun p:ℝ×ℝ×Space n=>(p.1,p.2.1,e p.2.2)):=continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk (e.continuous.comp (continuous_snd.comp continuous_snd)))
   exact hc.continuousAt.preimage_mem_nhds (hS _ (th t ht z hz))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]with δ hδ XI
  have Qk:0<δ:=XI
  have hi:ContDiff ℝ ∞ (fun q:ℝ×Space n=>(δ,q.1,e q.2)):=contDiff_const.prodMk (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd))
  have YU:Continuous (fun q:ℝ×Space n=>d (δ,q.1)):=hd.comp (continuous_const.prodMk continuous_fst)
  have hT:IsOpen {q:ℝ×Space n | (δ,q.1,e q.2)∈S/\0<d (δ,q.1)}:=by
   rw[isOpen_iff_mem_nhds]
   rintro q ⟨h2,h3⟩
   exact Filter.inter_mem (hi.continuous.continuousAt.preimage_mem_nhds (hS _ h2)) (YU.continuousAt.tendsto.eventually_const_lt h3)
  have KV:IsOpen {q:ℝ×Space n | (δ,q.1,e q.2)∈S'/\0<d (δ,q.1)}:=by
   rw[isOpen_iff_mem_nhds]
   rintro q ⟨h2,h3⟩
   exact Filter.inter_mem (hi.continuous.continuousAt.preimage_mem_nhds (YA _ h2 Qk h3).1) (YU.continuousAt.tendsto.eventually_const_lt h3)
  refine ta (M:=cyl e M) (K:=K) (T:={q:ℝ×Space n | (δ,q.1,e q.2)∈S/\0<d (δ,q.1)}) (T':={q:ℝ×Space n | (δ,q.1,e q.2)∈S'/\0<d (δ,q.1)}) (fun q=>e.symm (F (δ,q.1,e q.2))) (fun q=>e.symm (G (δ,q.1,e q.2))) hT KV hK ?_ ?_ ?_ ?_ ?_ ?_
  ·exact fun t ht z hz=>⟨hδ (t,z) ⟨ht,hz⟩,Vn δ Qk t ht⟩
  ·intro q hq
   exact(e.symm.contDiff.contDiffAt.comp q (ContDiffAt.comp q (hF _ hq.1) hi.contDiffAt)).contDiffWithinAt
  ·intro q hq
   exact(e.symm.contDiff.contDiffAt.comp q (ContDiffAt.comp q (YA _ hq.1 Qk hq.2).2 hi.contDiffAt)).contDiffWithinAt
  ·intro q hq
   change (e (e.symm _)).1∈M
   rw[e.apply_symm_apply]
   exact hM _ hq.1
  ·intro q hq
   refine⟨?_,hq.2⟩
   change (δ,q.1,e (e.symm _))∈S'
   rw[e.apply_symm_apply]
   exact XA _ hq.1 Qk hq.2
  ·intro q hq
   change e.symm (G (δ,q.1,e (e.symm _)))=q.2
   rw[e.apply_symm_apply,Qw _ hq.1 Qk hq.2]
   exact e.symm_apply_apply q.2))
def R {m:ℕ}(p:ℝ×ℝ×P m):Space m:=p.2.2.1+p.1•p.2.2.2.2
def F1 {m:ℕ}(p:ℝ×ℝ×P m):P m:=(p.2.2.1,p.2.2.2.1,(1-p.2.1)•p.2.2.2.2+p.2.1•(p.2.2.1+p.1•p.2.2.2.2))
def G1 {m:ℕ}(p:ℝ×ℝ×P m):P m:=(p.2.2.1,p.2.2.2.1,(1-p.2.1+p.2.1*p.1)⁻¹•(p.2.2.2.2-p.2.1•p.2.2.1))
def F2 {m:ℕ}(H:ℝ×Space m->Space m)(p:ℝ×ℝ×P m):P m:=(H (p.2.1,R p)-p.1•p.2.2.2.2,p.2.2.2.1,R p)
def U2 {m:ℕ}(H:ℝ×Space m->Space m)(p:ℝ×ℝ×P m):Space m:=p.1⁻¹•(H (p.2.1,p.2.2.2.2)-p.2.2.1)
def G2 {m:ℕ}(H:ℝ×Space m->Space m)(p:ℝ×ℝ×P m):P m:=(p.2.2.2.2-p.1•U2 H p,p.2.2.2.1,U2 H p)
def W3 {m:ℕ}(f:Space m->Space m)(ε:ℝ)(p:ℝ×ℝ×P m):Space m:=f (R p)+(p.2.1*ε)•p.2.2.2.1
def F3 {m:ℕ}(f g:Space m->Space m)(ε:ℝ)(p:ℝ×ℝ×P m):P m:=(g (W3 f ε p)-p.1•p.2.2.2.2,(1-p.2.1)•p.2.2.2.1+p.2.1•(f (R p)+ε•p.2.2.2.1),R p)
def V3 {m:ℕ}(f:Space m->Space m)(ε:ℝ)(p:ℝ×ℝ×P m):Space m:=(1-p.2.1+p.2.1*ε)⁻¹•(p.2.2.2.1-p.2.1•f p.2.2.2.2)
def Q3 {m:ℕ}(f:Space m->Space m)(ε:ℝ)(p:ℝ×ℝ×P m):Space m:=f p.2.2.2.2+(p.2.1*ε)•V3 f ε p
def G3 {m:ℕ}(f g:Space m->Space m)(ε:ℝ)(p:ℝ×ℝ×P m):P m:=(p.2.2.2.2-p.1•(p.1⁻¹•(g (Q3 f ε p)-p.2.2.1)),V3 f ε p,p.1⁻¹•(g (Q3 f ε p)-p.2.2.1))
def L {m:ℕ}(p:ℝ×ℝ×P m):Space m:=p.2.2.1+((1-p.2.1)*p.1)•p.2.2.2.2
def W4 {m:ℕ}(f:Space m->Space m)(ε:ℝ)(p:ℝ×ℝ×P m):Space m:=f (L p)+ε•p.2.2.2.1
def F4 {m:ℕ}(f g:Space m->Space m)(ε:ℝ)(p:ℝ×ℝ×P m):P m:=(g (W4 f ε p)+p.1•(p.2.1•p.2.2.1-(1-p.2.1)•p.2.2.2.2),W4 f ε p,(1-p.2.1)•p.2.2.1+(p.2.1+(1-p.2.1)*p.1)•p.2.2.2.2)
def D4 (q:ℝ×ℝ):ℝ:=q.2*(q.2+(1-q.2)*q.1)+(1-q.2)*(1-q.2)
def X4 {m:ℕ}(g:Space m->Space m)(p:ℝ×ℝ×P m):Space m:=(p.1*D4 (p.1,p.2.1))⁻¹•((p.2.1+(1-p.2.1)*p.1)•(p.2.2.1-g p.2.2.2.1)+(p.1*(1-p.2.1))•p.2.2.2.2)
def U4 {m:ℕ}(g:Space m->Space m)(p:ℝ×ℝ×P m):Space m:=(p.1*D4 (p.1,p.2.1))⁻¹•((p.1*p.2.1)•p.2.2.2.2-(1-p.2.1)•(p.2.2.1-g p.2.2.2.1))
def L4 {m:ℕ}(g:Space m->Space m)(p:ℝ×ℝ×P m):Space m:=X4 g p+((1-p.2.1)*p.1)•U4 g p
def G4 {m:ℕ}(f g:Space m->Space m)(ε:ℝ)(p:ℝ×ℝ×P m):P m:=(X4 g p,ε⁻¹•(p.2.2.2.1-f (L4 g p)),U4 g p)
lemma K2 {m:ℕ}:ContDiff ℝ ∞ (R:ℝ×ℝ×P m->Space m):=by
 unfold R
 fun_prop
lemma xo {m:ℕ}:ContDiff ℝ ∞ (L:ℝ×ℝ×P m->Space m):=by
 unfold L
 fun_prop
lemma phase1 {n m:ℕ}(e:Space n ≃L[ℝ] P m){M:Set (Space m)}(Zg:IsOpen M){K:Set (Space n)}(hK:IsCompact K)(X7:K⊆cyl e M):∀ᶠ δ in 𝓝[>] (0:ℝ),∃a a',Zo (cyl e M) a a'/\∀z∈K,a (e.symm (F1 (δ,0,e z)))=e.symm (F1 (δ,1,e z)):=by
 aesop(add norm-200(by
  have hS:∀p∈{p:ℝ×ℝ×P m | p.2.2.1∈M},{p:ℝ×ℝ×P m | p.2.2.1∈M}∈𝓝 p:=fun p hp=>nh (by fun_prop:Continuous fun p:ℝ×ℝ×P m=>p.2.2.1).continuousAt Zg hp
  refine phase e hK (fun q=>1-q.2+q.2*q.1) (by fun_prop) ?_ {p | p.2.2.1∈M} {p | p.2.2.1∈M} F1 G1 hS ?_ ?_ ?_ ?_ ?_ ?_
  ·rintro δ hδ t ⟨h0,h1⟩
   change 0<1-t+t*δ
   rcases h1.lt_or_eq with h | h
   ·have:=mul_nonneg h0 hδ.le
    linarith
   ·subst h
    linarith
  ·intro p _
   have:ContDiff ℝ ∞ (F1:ℝ×ℝ×P m->P m):=by
    unfold F1
    fun_prop
   exact this.contDiffAt
  ·intro p hp _ hd
   refine⟨hS p hp,?_⟩
   have h1:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>(1-p.2.1+p.2.1*p.1)⁻¹) p:=ContDiffAt.fun_inv (by fun_prop) hd.ne'
   exact ContDiffAt.prodMk (by fun_prop) (ContDiffAt.prodMk (by fun_prop) (h1.fun_smul (by fun_prop)))
  ·exact fun t _ z hz=>X7 hz
  ·exact fun p hp=>hp
  ·exact fun p hp _ _=>hp
  ·rintro⟨δ,s,x,v,u⟩ _ _ hd
   change 0<1-s+s*δ at hd
   have h1:(1-s)•u+s•(x+δ•u)-s•x=(1-s+s*δ)•u:=by module
   change (x,v,(1-s+s*δ)⁻¹•((1-s)•u+s•(x+δ•u)-s•x))=(x,v,u)
   rw[h1,inv_smul_smul₀ hd.ne']))
lemma ti {n m:ℕ}(e:Space n ≃L[ℝ] P m){M:Set (Space m)}(Zg:IsOpen M){K:Set (Space n)}(hK:IsCompact K)(X7:K⊆cyl e M){H:ℝ×Space m->Space m}(hH:ContDiffOn ℝ ∞ H (Set.univ ×ˢ M))(Qx:∀t,∀x∈M,H (t,x)∈M):∀ᶠ δ in 𝓝[>] (0:ℝ),∃a a',Zo (cyl e M) a a'/\∀z∈K,a (e.symm (F2 H (δ,0,e z)))=e.symm (F2 H (δ,1,e z)):=by
 aesop(add norm-200(by
  have xp:IsOpen ((Set.univ:Set ℝ) ×ˢ M):=isOpen_univ.prod Zg
  have hF:∀p:ℝ×ℝ×P m,R p∈M->ContDiffAt ℝ ∞ (F2 H) p:=by
   intro p hp
   have h0:ContDiffAt ℝ ∞ (R:ℝ×ℝ×P m->Space m) p:=K2.contDiffAt
   have h1:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>H (p.2.1,R p)) p:=cda hH xp (ContDiffAt.prodMk (by fun_prop) h0) ⟨Set.mem_univ _,hp⟩
   exact ContDiffAt.prodMk (h1.sub (by fun_prop)) (ContDiffAt.prodMk (by fun_prop) h0)
  refine phase e hK (fun _=>1) (by fun_prop) (fun _ _ _ _=>one_pos) {p | R p∈M/\(F2 H p).1∈M} {p | p.2.2.2.2∈M} (F2 H) (G2 H) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·intro p hp
   exact(nh K2.continuous.continuousAt Zg hp.1).and (nh (continuous_fst.continuousAt.comp (hF p hp.1).continuousAt) Zg hp.2)
  ·exact fun p hp=>hF p hp.1
  ·intro p hp hδ _
   refine⟨nh (by fun_prop:Continuous fun p:ℝ×ℝ×P m=>p.2.2.2.2).continuousAt Zg hp,?_⟩
   have h1:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>H (p.2.1,p.2.2.2.2)) p:=cda hH xp (by fun_prop) ⟨Set.mem_univ _,hp⟩
   have h2:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>p.1⁻¹) p:=ContDiffAt.fun_inv (by fun_prop) hδ.ne'
   have h3:ContDiffAt ℝ ∞ (U2 H) p:=h2.fun_smul (h1.sub (by fun_prop))
   exact ContDiffAt.prodMk (ContDiffAt.sub (by fun_prop) (contDiffAt_fst.fun_smul h3)) (ContDiffAt.prodMk (by fun_prop) h3)
  ·intro t _ z hz
   have h1:R ((0:ℝ),t,e z)=(e z).1:=by simp[R]
   have h9:R ((0:ℝ),t,e z)∈M:=by
    rw[h1]
    exact X7 hz
   refine⟨h9,?_⟩
   change H (t,R ((0:ℝ),t,e z))-(0:ℝ)•(e z).2.2∈M
   rw[h1,zero_smul,sub_zero]
   exact Qx t _ (X7 hz)
  ·exact fun p hp=>hp.2
  ·exact fun p hp _ _=>hp.1
  ·rintro⟨δ,s,x,v,u⟩ _ hδ _
   change 0<δ at hδ
   have h1:U2 H (δ,s,F2 H (δ,s,x,v,u))=u:=by
    change δ⁻¹•(H (s,R (δ,s,x,v,u))-(H (s,R (δ,s,x,v,u))-δ•u))=u
    rw[sub_sub_cancel,inv_smul_smul₀ hδ.ne']
   change (x+δ•u-δ•U2 H (δ,s,F2 H (δ,s,x,v,u)),v,U2 H (δ,s,F2 H (δ,s,x,v,u)))=(x,v,u)
   rw[h1,add_sub_cancel_right]))
lemma tj {n m:ℕ}(e:Space n ≃L[ℝ] P m){M N:Set (Space m)}(Zg:IsOpen M)(ZC:IsOpen N){K:Set (Space n)}(hK:IsCompact K)(X7:K⊆cyl e M){f g:Space m->Space m}(hf:ContDiffOn ℝ ∞ f M)(hg:ContDiffOn ℝ ∞ g N)(Xq:Set.MapsTo g N M){ε:ℝ}(hG:Good e f N ε K):∀ᶠ δ in 𝓝[>] (0:ℝ),∃a a',Zo (cyl e M) a a'/\∀z∈K,a (e.symm (F3 f g ε (δ,0,e z)))=e.symm (F3 f g ε (δ,1,e z)):=by
 aesop(add norm-200(by
  have hε:0<ε:=hG.1
  have xq:∀p:ℝ×ℝ×P m,R p∈M->ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>f (R p)) p:=fun p hp=>cda hf Zg K2.contDiffAt hp
  have hW:∀p:ℝ×ℝ×P m,R p∈M->ContDiffAt ℝ ∞ (W3 f ε) p:=by
   intro p hp
   exact(xq p hp).add (by fun_prop)
  have hF:∀p:ℝ×ℝ×P m,R p∈M->W3 f ε p∈N->ContDiffAt ℝ ∞ (F3 f g ε) p:=by
   intro p hp hq
   have h0:ContDiffAt ℝ ∞ (R:ℝ×ℝ×P m->Space m) p:=K2.contDiffAt
   have h1:=xq p hp
   have h2:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>g (W3 f ε p)) p:=cda hg ZC (hW p hp) hq
   exact ContDiffAt.prodMk (h2.sub (by fun_prop)) (ContDiffAt.prodMk (ContDiffAt.add (by fun_prop) (ContDiffAt.fun_smul (by fun_prop) (h1.add (by fun_prop)))) h0)
  have key:∀(δ s:ℝ) (x v u:Space m),0<1-s+s*ε->V3 f ε (δ,s,F3 f g ε (δ,s,x,v,u))=v:=by
   intro δ s x v u hd
   change (1-s+s*ε)⁻¹•((1-s)•v+s•(f (R (δ,s,x,v,u))+ε•v)-s•f (R (δ,s,x,v,u)))=v
   have h1:(1-s)•v+s•(f (R (δ,s,x,v,u))+ε•v)-s•f (R (δ,s,x,v,u))=(1-s+s*ε)•v:=by module
   rw[h1,inv_smul_smul₀ hd.ne']
  have xr:∀(δ s:ℝ) (x v u:Space m),0<1-s+s*ε->Q3 f ε (δ,s,F3 f g ε (δ,s,x,v,u))=W3 f ε (δ,s,x,v,u):=by
   intro δ s x v u hd
   change f (R (δ,s,x,v,u))+(s*ε)•V3 f ε (δ,s,F3 f g ε (δ,s,x,v,u))=_
   rw[key δ s x v u hd]
   rfl
  refine phase e hK (fun q=>1-q.2+q.2*ε) (by fun_prop) ?_ {p | R p∈M/\W3 f ε p∈N/\(F3 f g ε p).1∈M} {p | 0<1-p.2.1+p.2.1*ε/\p.2.2.2.2∈M/\Q3 f ε p∈N} (F3 f g ε) (G3 f g ε) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·rintro δ _ t ⟨h0,h1⟩
   change 0<1-t+t*ε
   rcases h1.lt_or_eq with h | h
   ·have:=mul_nonneg h0 hε.le
    linarith
   ·subst h
    linarith
  ·intro p hp
   exact(nh K2.continuous.continuousAt Zg hp.1).and ((nh (hW p hp.1).continuousAt ZC hp.2.1).and (nh (continuous_fst.continuousAt.comp (hF p hp.1 hp.2.1).continuousAt) Zg hp.2.2))
  ·exact fun p hp=>hF p hp.1 hp.2.1
  ·rintro p ⟨hd,hp,hq⟩ hδ _
   have h1:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>f p.2.2.2.2) p:=cda hf Zg (by fun_prop) hp
   have h2:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>p.1⁻¹) p:=ContDiffAt.fun_inv (by fun_prop) hδ.ne'
   have h3:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>(1-p.2.1+p.2.1*ε)⁻¹) p:=ContDiffAt.fun_inv (by fun_prop) hd.ne'
   have h4:ContDiffAt ℝ ∞ (V3 f ε) p:=h3.fun_smul (ContDiffAt.sub (by fun_prop) (ContDiffAt.fun_smul (by fun_prop) h1))
   have h5:ContDiffAt ℝ ∞ (Q3 f ε) p:=h1.add (ContDiffAt.fun_smul (by fun_prop) h4)
   have h6:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>g (Q3 f ε p)) p:=cda hg ZC h5 hq
   have h7:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>p.1⁻¹•(g (Q3 f ε p)-p.2.2.1)) p:=h2.fun_smul (h6.sub (by fun_prop))
   refine⟨?_,?_⟩
   ·exact((by fun_prop:Continuous fun p:ℝ×ℝ×P m=>
     1-p.2.1+p.2.1*ε).continuousAt.tendsto.eventually_const_lt hd).and ((nh (by fun_prop:Continuous fun p:ℝ×ℝ×P m=>p.2.2.2.2).continuousAt Zg hp).and (nh h5.continuousAt ZC hq))
   ·exact ContDiffAt.prodMk (ContDiffAt.sub (by fun_prop) (contDiffAt_fst.fun_smul h7)) (ContDiffAt.prodMk h4 h7)
  ·intro t ht z hz
   have h1:R ((0:ℝ),t,e z)=(e z).1:=by simp[R]
   have h2:W3 f ε ((0:ℝ),t,e z)∈N:=by
    unfold W3
    rw[h1]
    exact hG.2 z hz t ht
   have h9:R ((0:ℝ),t,e z)∈M:=by
    rw[h1]
    exact X7 hz
   refine⟨h9,h2,?_⟩
   change g (W3 f ε ((0:ℝ),t,e z))-(0:ℝ)•(e z).2.2∈M
   rw[zero_smul,sub_zero]
   exact Xq h2
  ·exact fun p hp=>hp.2.2
  ·rintro⟨δ,s,x,v,u⟩ hp _ hd
   refine⟨hd,hp.1,?_⟩
   change Q3 f ε (δ,s,F3 f g ε (δ,s,x,v,u))∈N
   rw[xr δ s x v u hd]
   exact hp.2.1
  ·rintro⟨δ,s,x,v,u⟩ _ hδ hd
   change 0<δ at hδ
   have h1:δ⁻¹•(g (Q3 f ε (δ,s,F3 f g ε (δ,s,x,v,u)))-(g (W3 f ε (δ,s,x,v,u))-δ•u))=u:=by rw[xr δ s x v u hd,sub_sub_cancel,inv_smul_smul₀ hδ.ne']
   change (x+δ•u-δ•(δ⁻¹•(g (Q3 f ε (δ,s,F3 f g ε (δ,s,x,v,u)))-(g (W3 f ε (δ,s,x,v,u))-δ•u))),V3 f ε (δ,s,F3 f g ε (δ,s,x,v,u)),δ⁻¹•(g (Q3 f ε (δ,s,F3 f g ε (δ,s,x,v,u)))-(g (W3 f ε (δ,s,x,v,u))-δ•u)))=(x,v,u)
   rw[h1,key δ s x v u hd,add_sub_cancel_right]))
lemma tk {n m:ℕ}(e:Space n ≃L[ℝ] P m){M N:Set (Space m)}(Zg:IsOpen M)(ZC:IsOpen N){K:Set (Space n)}(hK:IsCompact K)(X7:K⊆cyl e M){f g:Space m->Space m}(hf:ContDiffOn ℝ ∞ f M)(hg:ContDiffOn ℝ ∞ g N)(Xq:Set.MapsTo g N M){ε:ℝ}(hG:Good e f N ε K):∀ᶠ δ in 𝓝[>] (0:ℝ),∃a a',Zo (cyl e M) a a'/\∀z∈K,a (e.symm (F4 f g ε (δ,0,e z)))=e.symm (F4 f g ε (δ,1,e z)):=by
 aesop(add norm-200(by
  have hε:0<ε:=hG.1
  have hW:∀p:ℝ×ℝ×P m,L p∈M->ContDiffAt ℝ ∞ (W4 f ε) p:=by
   intro p hp
   have h1:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>f (L p)) p:=cda hf Zg xo.contDiffAt hp
   exact h1.add (by fun_prop)
  have hF:∀p:ℝ×ℝ×P m,L p∈M->W4 f ε p∈N->ContDiffAt ℝ ∞ (F4 f g ε) p:=by
   intro p hp hq
   have h1:=hW p hp
   have h2:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>g (W4 f ε p)) p:=cda hg ZC h1 hq
   exact ContDiffAt.prodMk (h2.add (by fun_prop)) (ContDiffAt.prodMk h1 (by fun_prop))
  have hX:∀(δ s:ℝ) (x v u:Space m),0<δ->0<D4 (δ,s)->X4 g (δ,s,F4 f g ε (δ,s,x,v,u))=x:=by
   intro δ s x v u hδ hd
   change (δ*D4 (δ,s))⁻¹•((s+(1-s)*δ)•(g (W4 f ε (δ,s,x,v,u))+δ•(s•x-(1-s)•u)-g (W4 f ε (δ,s,x,v,u)))+(δ*(1-s))•((1-s)•x+(s+(1-s)*δ)•u))=x
   have h1:(s+(1-s)*δ)•(g (W4 f ε (δ,s,x,v,u))+δ•(s•x-(1-s)•u)-g (W4 f ε (δ,s,x,v,u)))+(δ*(1-s))•((1-s)•x+(s+(1-s)*δ)•u)=(δ*D4 (δ,s))•x:=by
    have hD:D4 (δ,s)=s*(s+(1-s)*δ)+(1-s)*(1-s):=rfl
    rw[hD]
    module
   rw[h1,inv_smul_smul₀ (mul_pos hδ hd).ne']
  have hU:∀(δ s:ℝ) (x v u:Space m),0<δ->0<D4 (δ,s)->U4 g (δ,s,F4 f g ε (δ,s,x,v,u))=u:=by
   intro δ s x v u hδ hd
   change (δ*D4 (δ,s))⁻¹•((δ*s)•((1-s)•x+(s+(1-s)*δ)•u)-(1-s)•(g (W4 f ε (δ,s,x,v,u))+δ•(s•x-(1-s)•u)-g (W4 f ε (δ,s,x,v,u))))=u
   have h1:(δ*s)•((1-s)•x+(s+(1-s)*δ)•u)-(1-s)•(g (W4 f ε (δ,s,x,v,u))+δ•(s•x-(1-s)•u)-g (W4 f ε (δ,s,x,v,u)))=(δ*D4 (δ,s))•u:=by
    have hD:D4 (δ,s)=s*(s+(1-s)*δ)+(1-s)*(1-s):=rfl
    rw[hD]
    module
   rw[h1,inv_smul_smul₀ (mul_pos hδ hd).ne']
  have hL:∀(δ s:ℝ) (x v u:Space m),0<δ->0<D4 (δ,s)->L4 g (δ,s,F4 f g ε (δ,s,x,v,u))=L (δ,s,x,v,u):=by
   intro δ s x v u hδ hd
   change X4 g (δ,s,F4 f g ε (δ,s,x,v,u))+((1-s)*δ)•U4 g (δ,s,F4 f g ε (δ,s,x,v,u))=_
   rw[hX δ s x v u hδ hd,hU δ s x v u hδ hd]
   rfl
  have Wl:ContDiff ℝ ∞ D4:=by
   unfold D4
   fun_prop
  refine phase e hK D4 Wl.continuous ?_ {p | L p∈M/\W4 f ε p∈N/\(F4 f g ε p).1∈M} {p | 0<p.1/\0<D4 (p.1,p.2.1)/\p.2.2.2.1∈N/\L4 g p∈M} (F4 f g ε) (G4 f g ε) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·rintro δ hδ t ⟨h0,h1⟩
   change 0<t*(t+(1-t)*δ)+(1-t)*(1-t)
   have h2:=mul_nonneg h0 (mul_nonneg (sub_nonneg.mpr h1) hδ.le)
   nlinarith[sq_nonneg (2*t-1)]
  ·intro p hp
   exact(nh xo.continuous.continuousAt Zg hp.1).and ((nh (hW p hp.1).continuousAt ZC hp.2.1).and (nh (continuous_fst.continuousAt.comp (hF p hp.1 hp.2.1).continuousAt) Zg hp.2.2))
  ·exact fun p hp=>hF p hp.1 hp.2.1
  ·rintro p ⟨hδ,hd,hq,hl⟩ _ _
   have hw:Continuous fun p:ℝ×ℝ×P m=>p.2.2.2.1:=by fun_prop
   have h1:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>g p.2.2.2.1) p:=cda hg ZC (by fun_prop) hq
   have h2:ContDiff ℝ ∞ (fun p:ℝ×ℝ×P m=>D4 (p.1,p.2.1)):=Wl.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
   have h3:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>(p.1*D4 (p.1,p.2.1))⁻¹) p:=ContDiffAt.fun_inv (contDiffAt_fst.mul h2.contDiffAt) (mul_pos hδ hd).ne'
   have h4:ContDiffAt ℝ ∞ (X4 g) p:=h3.fun_smul (ContDiffAt.add (ContDiffAt.fun_smul (by fun_prop) (ContDiffAt.sub (by fun_prop) h1)) (by fun_prop))
   have h5:ContDiffAt ℝ ∞ (U4 g) p:=h3.fun_smul (ContDiffAt.sub (by fun_prop) (ContDiffAt.fun_smul (by fun_prop) (ContDiffAt.sub (by fun_prop) h1)))
   have h6:ContDiffAt ℝ ∞ (L4 g) p:=h4.add (ContDiffAt.fun_smul (by fun_prop) h5)
   have h7:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ×P m=>f (L4 g p)) p:=cda hf Zg h6 hl
   refine⟨?_,?_⟩
   ·exact(continuous_fst.continuousAt.tendsto.eventually_const_lt hδ).and ((h2.continuous.continuousAt.tendsto.eventually_const_lt hd).and ((nh hw.continuousAt ZC hq).and (nh h6.continuousAt Zg hl)))
   ·exact ContDiffAt.prodMk h4 (ContDiffAt.prodMk (contDiffAt_const.fun_smul (ContDiffAt.sub (by fun_prop) h7)) h5)
  ·intro t ht z hz
   have h1:L ((0:ℝ),t,e z)=(e z).1:=by simp[L]
   have h2:W4 f ε ((0:ℝ),t,e z)∈N:=by
    unfold W4
    rw[h1]
    have:=hG.2 z hz 1 ⟨zero_le_one,le_rfl⟩
    rwa [one_mul]at this
   have h9:L ((0:ℝ),t,e z)∈M:=by
    rw[h1]
    exact X7 hz
   refine⟨h9,h2,?_⟩
   change g (W4 f ε ((0:ℝ),t,e z))+(0:ℝ)•_∈M
   rw[zero_smul,add_zero]
   exact Xq h2
  ·exact fun p hp=>hp.2.2
  ·rintro⟨δ,s,x,v,u⟩ hp hδ hd
   refine⟨hδ,hd,hp.2.1,?_⟩
   change L4 g (δ,s,F4 f g ε (δ,s,x,v,u))∈M
   rw[hL δ s x v u hδ hd]
   exact hp.1
  ·rintro⟨δ,s,x,v,u⟩ _ hδ hd
   change (X4 g (δ,s,F4 f g ε (δ,s,x,v,u)),ε⁻¹•(f (L (δ,s,x,v,u))+ε•v-f (L4 g (δ,s,F4 f g ε (δ,s,x,v,u)))),U4 g (δ,s,F4 f g ε (δ,s,x,v,u)))=(x,v,u)
   rw[hX δ s x v u hδ hd,hU δ s x v u hδ hd,hL δ s x v u hδ hd,add_sub_cancel_left,inv_smul_smul₀ hε.ne']))
lemma xs {n m:ℕ}(e:Space n ≃L[ℝ] P m){M N:Set (Space m)}(Zg:IsOpen M)(ZC:IsOpen N){K:Set (Space n)}(hK:IsCompact K)(X7:K⊆cyl e M){f g:Space m->Space m}(hf:ContDiffOn ℝ ∞ f M)(hg:ContDiffOn ℝ ∞ g N)(Xq:Set.MapsTo g N M){H:ℝ×Space m->Space m}(hH:ContDiffOn ℝ ∞ H (Set.univ ×ˢ M))(Qx:∀t,∀x∈M,H (t,x)∈M)(Jq:∀x∈M,H (0,x)=x)(Jr:∀x∈M,H (1,x)=g (f x)){ε:ℝ}(hG:Good e f N ε K):∀ᶠ δ in 𝓝[>] (0:ℝ),∃a a',Zo (cyl e M) a a'/\Set.EqOn a (shear (e.trans (swp m)) g δ∘shear e f ε) K:=by
 aesop(add norm-200(by
  have hR:∀ᶠ δ in 𝓝 (0:ℝ),∀z∈K,R (δ,(0:ℝ),e z)∈M:=by
   apply hK.eventually_forall_of_forall_eventually
   intro z hz
   have hc:Continuous (fun p:ℝ×Space n=>R (p.1,(0:ℝ),e p.2)):=K2.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk (e.continuous.comp continuous_snd)))
   refine nh hc.continuousAt Zg ?_
   have h1:R ((0:ℝ),(0:ℝ),e z)=(e z).1:=by simp[R]
   change R ((0:ℝ),(0:ℝ),e z)∈M
   rw[h1]
   exact X7 hz
  filter_upwards [phase1 e Zg hK X7,ti e Zg hK X7 hH Qx,tj e Zg ZC hK X7 hf hg Xq hG,tk e Zg ZC hK X7 hf hg Xq hG,hR.filter_mono nhdsWithin_le_nhds]with δ h1 h2 h3 h4 h5
  obtain⟨a1,b1,d1,h1⟩:=h1
  obtain⟨a2,b2,d2,h2⟩:=h2
  obtain⟨a3,b3,d3,h3⟩:=h3
  obtain⟨a4,b4,d4,h4⟩:=h4
  refine⟨_,_,d4.comp (d3.comp (d2.comp d1)),?_⟩
  intro z hz
  have hr:R (δ,(0:ℝ),e z)∈M:=h5 z hz
  have g1:=h1 z hz
  have g2:=h2 z hz
  have g3:=h3 z hz
  have g4:=h4 z hz
  have e0:F1 (δ,0,e z)=e z:=by simp[F1]
  have e1:F1 (δ,1,e z)=F2 H (δ,0,e z):=by
   have h6:F2 H (δ,0,e z)=(H (0,R (δ,(0:ℝ),e z))-δ•(e z).2.2,(e z).2.1,R (δ,(0:ℝ),e z)):=rfl
   rw[h6,Jq _ hr]
   simp[F1,R]
  have e2:F2 H (δ,1,e z)=F3 f g ε (δ,0,e z):=by
   have h6:F2 H (δ,1,e z)=(H (1,R (δ,(0:ℝ),e z))-δ•(e z).2.2,(e z).2.1,R (δ,(0:ℝ),e z)):=rfl
   rw[h6,Jr _ hr]
   simp[F3,W3,R]
  have e3:F3 f g ε (δ,1,e z)=F4 f g ε (δ,0,e z):=by simp[F3,F4,W3,W4,R,L,sub_eq_add_neg]
  have e4:F4 f g ε (δ,1,e z)=(g (f (e z).1+ε•(e z).2.1)+δ•(e z).1,f (e z).1+ε•(e z).2.1,(e z).2.2):=by simp[F4,W4,L]
  rw[e0,e.symm_apply_apply]at g1
  change a4 (a3 (a2 (a1 z)))=_
  rw[g1,e1,g2,e2,g3,e3,g4,e4]
  change _=e.symm ((swp m).symm ((swp m (e (e.symm _))).1,g (swp m (e (e.symm _))).1+δ•(swp m (e (e.symm _))).2.1,(swp m (e (e.symm _))).2.2))
  rw[e.apply_symm_apply]
  rfl))
lemma tl {n m:ℕ}(e:Space n ≃L[ℝ] P m){M N:Set (Space m)}(Zg:IsOpen M)(ZC:IsOpen N){f g:Space m->Space m}(hf:ContDiffOn ℝ ∞ f M)(hg:ContDiffOn ℝ ∞ g N)(QU:Set.MapsTo f M N)(Xq:Set.MapsTo g N M){H H':ℝ×Space m->Space m}(hH:ContDiffOn ℝ ∞ H (Set.univ ×ˢ M))(Qx:∀t,∀x∈M,H (t,x)∈M)(Jq:∀x∈M,H (0,x)=x)(Jr:∀x∈M,H (1,x)=g (f x))(Y0:ContDiffOn ℝ ∞ H' (Set.univ ×ˢ N))(Y1:∀t,∀y∈N,H' (t,y)∈N)(Y2:∀y∈N,H' (0,y)=y)(Y3:∀y∈N,H' (1,y)=f (g y)):SmoothDiffeomorphic (cyl e M) (cyl (e.trans (swp m)) N):=by
 aesop(add norm-200(by
  have tm:∀L i,(IsCompact L/\L⊆cyl (e.trans (swp m)) N/\∃δ,Good (e.trans (swp m)) g M δ L/\i=shear (e.trans (swp m)) g δ)->∃U h,L⊆U/\Xi (cyl (e.trans (swp m)) N) (cyl e M) U i h:=by
   rintro L i ⟨-,hL,δ,hδ,rfl⟩
   have h:=xm (e.trans (swp m)) ZC Zg hg hL hδ
   rwa [xl]at h
  refine un (Wm e Zg) (Wm _ ZC) (fun K j=>IsCompact K/\K⊆cyl e M/\∃ε,Good e f N ε K/\j=shear e f ε) (fun L i=>IsCompact L/\L⊆cyl (e.trans (swp m)) N/\∃δ,Good (e.trans (swp m)) g M δ L/\i=shear (e.trans (swp m)) g δ) ?_ ?_ ?_ ?_ ?_
  ·rintro K j ⟨-,hK,ε,hε,rfl⟩
   exact xm e Zg ZC hf hK hε
  ·intro L i hi
   obtain⟨U,h,KM,hE⟩:=tm L i hi
   exact⟨hE.mapsTo.mono_left KM,hE.smooth.continuousOn.mono KM⟩
  ·exact⟨_,isCompact_empty,Set.empty_subset _,1,⟨one_pos,fun z hz=>(Set.notMem_empty z hz).elim⟩,rfl⟩
  ·rintro K j ⟨QS,hK,ε,hε,rfl⟩ L hL Qt
   obtain⟨δ,h1,h2⟩:=((xn (e.trans (swp m)) ZC Zg hg Xq hL Qt).and (xs e Zg ZC QS hK hf hg Xq hH Qx Jq Jr hε)).exists
   exact⟨_,⟨Qt,hL,δ,h1,rfl⟩,h2⟩
  ·rintro L i ⟨Qt,hL,δ,hδ,rfl⟩ K hK QS
   obtain⟨ε,h1,h2⟩:=((xn e Zg ZC hf QU hK QS).and (xs (e.trans (swp m)) ZC Zg Qt hL hg hf QU Y0 Y1 Y2 Y3 hδ)).exists
   rw[xl]at h2
   exact⟨_,⟨QS,hK,ε,h1,rfl⟩,h2⟩))
lemma tn {n m:ℕ}(e:Space n ≃L[ℝ] P m){M N:Set (Space m)}(Zg:IsOpen M)(ZC:IsOpen N){f g:Space m->Space m}(hf:ContDiffOn ℝ ∞ f M)(hg:ContDiffOn ℝ ∞ g N)(QU:Set.MapsTo f M N)(Xq:Set.MapsTo g N M){H H':ℝ×Space m->Space m}(hH:ContDiffOn ℝ ∞ H (Set.univ ×ˢ M))(Qx:∀t,∀x∈M,H (t,x)∈M)(Jq:∀x∈M,H (0,x)=x)(Jr:∀x∈M,H (1,x)=g (f x))(Y0:ContDiffOn ℝ ∞ H' (Set.univ ×ˢ N))(Y1:∀t,∀y∈N,H' (t,y)∈N)(Y2:∀y∈N,H' (0,y)=y)(Y3:∀y∈N,H' (1,y)=f (g y)):SmoothDiffeomorphic (cyl e M) (cyl e N):=by
 aesop(add norm-200(by
  obtain⟨F,G,h1,h2,⟨h3,h4⟩,h5,h6⟩:=tl e Zg ZC hf hg QU Xq hH Qx Jq Jr Y0 Y1 Y2 Y3
  let τ:Space n->Space n:=fun z=>e.symm (swp m (e z))
  have hτ:ContDiff ℝ ∞ τ:=e.symm.contDiff.comp ((swp m).contDiff.comp e.contDiff)
  have W8:∀z,τ (τ z)=z:=by
   intro z
   change e.symm (swp m (e (e.symm (swp m (e z)))))=z
   rw[e.apply_symm_apply]
   exact e.symm_apply_apply z
  have tp:Set.MapsTo τ (cyl (e.trans (swp m)) N) (cyl e N):=by
   intro z hz
   change (e (e.symm (swp m (e z)))).1∈N
   rw[e.apply_symm_apply]
   exact hz
  have Ul:Set.MapsTo τ (cyl e N) (cyl (e.trans (swp m)) N):=by
   intro z hz
   change (swp m (e (e.symm (swp m (e z))))).1∈N
   rw[e.apply_symm_apply]
   exact hz
  refine⟨τ∘F,G∘τ,tp.comp h1,h2.comp Ul,⟨?_,?_⟩,hτ.comp_contDiffOn h5,h6.comp hτ.contDiffOn Ul⟩
  ·intro z hz
   change G (τ (τ (F z)))=z
   rw[W8,h3 hz]
  ·intro z hz
   change τ (F (G (τ z)))=z
   rw[h4 (Ul hz),W8]))
lemma tq {m:ℕ}{M N:Set (Space m)}(Zg:IsOpen M)(ZC:IsOpen N){f g:Space m->Space m}(hf:ContDiffOn ℝ ∞ f M)(hg:ContDiffOn ℝ ∞ g N)(QU:Set.MapsTo f M N)(Xq:Set.MapsTo g N M){H H':ℝ×Space m->Space m}(hH:ContDiffOn ℝ ∞ H (Set.univ ×ˢ M))(Qx:∀t,∀x∈M,H (t,x)∈M)(Jq:∀x∈M,H (0,x)=x)(Jr:∀x∈M,H (1,x)=g (f x))(Y0:ContDiffOn ℝ ∞ H' (Set.univ ×ˢ N))(Y1:∀t,∀y∈N,H' (t,y)∈N)(Y2:∀y∈N,H' (0,y)=y)(Y3:∀y∈N,H' (1,y)=f (g y)):SmoothDiffeomorphic {z:Space (3*m) | (fun i=>z (idx m (Sum.inl i)))∈M} {z:Space (3*m) | (fun i=>z (idx m (Sum.inl i)))∈N}:=tn (blocks (idx m)) Zg ZC hf hg QU Xq hH Qx Jq Jr Y0 Y1 Y2 Y3
end OMA.Z0.xk
namespace OMA.Z0.Cm
open OMA.S_mo_291250
def idx (m:ℕ):Fin m ⊕ Fin m ⊕ Fin m ≃ Fin (3*m):=((Equiv.refl _).sumCongr finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by omega)))
def pr (m:ℕ)(z:Space (3*m)):Space m:=fun i=>z (idx m (Sum.inl i))
def ca (x:Space 6):ℂ:=⟨x 0,x 1⟩
def cb (x:Space 6):ℂ:=⟨x 2,x 3⟩
def cc (x:Space 6):ℂ:=⟨x 4,x 5⟩
def lam (e:ℕ)(x:Space 6):ℝ:=(cc x^7*(starRingEnd ℂ (ca x))^e*cb x).re
def nga (x:Space 6):ℝ:=Complex.normSq (ca x)-4*Complex.normSq (cb x)
def ngb (x:Space 6):ℝ:=Complex.normSq (cb x)-4*Complex.normSq (ca x)
def Wn (e:ℕ):Set (Space 6):={x | 0<lam e x\/0<nga x}
def Wo (e:ℕ):Set (Space 6):={x | 0<lam e x\/0<ngb x}
def X8 (e:ℕ):Set (Space 6):={x | 0<lam e x\/0<nga x\/0<ngb x}
def Qy (e:ℕ):Set (Space (3*6)):={z | pr 6 z∈X8 e}
def sl:Fin 4->Set ℂ:=![{z | 0<z.re\/z.im≠0},{z | z.re<0\/z.im≠0},{z | 0<z.im},{z | z.im<0}]
def hp:Fin 4->Set ℂ:=![{z | 0<z.re},{z | 0<z.im},{z | z.re<0},{z | z.im<0}]
inductive Pc | u1 | u2 | a (y:Fin 4) | b (y:Fin 4) | c (x:Fin 4) | ca (x y:Fin 4)
 | arc (i:Fin 4)
 deriving Fintype,DecidableEq
def pc6 (e:ℕ):Pc->Set (Space 6)
 | .u1=>Wn e
 | .u2=>Wo e
 | .a y=>{x | x∈Wn e/\ca x∈sl y}
 | .b y=>{x | x∈Wo e/\cb x∈sl y}
 | .c x=>{m | 0<lam e m/\cc m∈sl x}
 | .ca x y=>{m | 0<lam e m/\cc m∈sl x/\ca m∈sl y}
 | .arc i=>{m | cc m=1/\cb m=ca m^e/\ca m∈hp i}
def pc (e:ℕ)(p:Pc):Set (Space (3*6)):={z | pr 6 z∈pc6 e p}
def inc {V:Type*}[LinearOrder V](s t:Finset V):ℤ:=∑v∈t,if s=t.erase v then (-1)^(t.filter (·<v)).card else 0
def XL {V:Type*}[LinearOrder V][Fintype V](F:Finset V->Prop):Prop:=∀z:Finset V->ℤ,(∀ s,¬F s->z s=0)->(∀ s,∑t,inc s t*z t=0)->∃y:Finset V->ℤ,(∀ s,¬F s->y s=0)/\∀s,∑t,inc s t*y t=z s
def Ch {V:Type*}(le:V->V->Prop)(S:Set V)(c:Finset V):Prop:=(∀ x∈c,x∈S)/\∀x∈c,∀y∈c,le x y\/le y x
structure K3 {n:ℕ} (M:Set (Space n)) {N:ℕ} (le:Fin N->Fin N->Prop) (cel:Fin N->Set (Space n)) {ι:Type} (A:ι->Set (Space n)) (I:ι->Set (Fin N)):Prop where
 refl:∀x,le x x
 trans:∀x y z,le x y->le y z->le x z
 mono:∀x y,le x y->x<=y
 nonempty:∀x,(cel x).Nonempty
 conn:∀x,IsPreconnected (cel x)
 cover:⋃x,cel x=M
 disj:∀x y,x≠y->Disjoint (cel x) (cel y)
 adj:∀x y,le x y->cel x⊆closure (cel y)
 adapted:∀j,A j=⋃x∈I j,cel x
 ts:∀j,IsOpen (A j)->ContractibleSpace (A j)->XL (Ch le (I j))
 path:∀j,IsPreconnected (A j)->∀{T:Type} (b:Fin N->T),(∀ x∈I j,∀y∈I j,le x y->b x=b y)->∀x∈I j,∀y∈I j,b x=b y
structure Loc {V:Type*} (le:V->V->Prop) (γ:V->V->ℂ):Prop where
 root:∀x y,(le x y\/le y x)->γ x y^7=1
 mul:∀x y z,le x y->le y z->γ x y*γ y z=γ x z
 inv:∀x y,le x y->γ y x*γ x y=1
def Zh {V:Type*}(le:V->V->Prop)(γ:V->V->ℂ)(S:Set V)(b:V->ℂ):Prop:=(∀ x∈S,b x^7=1)/\∀x∈S,∀y∈S,le x y->γ x y*b x=b y
structure Cx (Z:Type) [Fintype Z] [DecidableEq Z] where
 deg:Z->ℤ
 d:Matrix Z Z ℂ
 XB:∀i j,d i j≠0->deg j=deg i+1
 sq:d*d=0
def Tor {Z:Type}[Fintype Z][DecidableEq Z](C:Cx Z)(t:ℂ):Prop:=∃k:Matrix Z Z ℂ,(∀ i j,k i j≠0->C.deg i=C.deg j+1)/\C.d*k+k*C.d=1/\∃(e:{z // Even (C.deg z)} ≃ {z // ¬Even (C.deg z)}) (s r:ℂ),(s=1\/s=-1)/\r^7=1/\(Matrix.of fun i j:{z // Even (C.deg z)}=>(C.d+k) (e i) j).det=s*r*t
def mn {N:ℕ}(s:Finset (Fin N))(hs:s.Nonempty):Fin N:=s.min' hs
abbrev Cel {N:ℕ}(le:Fin N->Fin N->Prop)(S:Set (Fin N)):Type:={c:Finset (Fin N) // Ch le S c/\c.Nonempty}
def twd {N:ℕ}(le:Fin N->Fin N->Prop)(γ:Fin N->Fin N->ℂ)(S:Set (Fin N)):Matrix (Cel le S) (Cel le S) ℂ:=fun s t=>(inc s.1 t.1:ℂ)*γ (mn t.1 t.2.2) (mn s.1 s.2.2)
def Wp {N:ℕ}(le:Fin N->Fin N->Prop)(γ:Fin N->Fin N->ℂ)(S:Set (Fin N))(i:Fintype (Cel le S))(j:DecidableEq (Cel le S))(C:@Cx (Cel le S) i j):Prop:=(∀ c,C.deg c=c.1.card)/\C.d=twd le γ S
abbrev X0:Type:={z:ℂ× ℂ // z≠0}
def orb (e:ℕ):Setoid X0 where
 r z z':=∃w:ℂ,w^7=1/\z'.1=(w*z.1.1,w^e*z.1.2)
 iseqv:=by
  refine⟨fun z=>⟨1,by simp,by simp⟩,?_,?_⟩
  ·rintro z z' ⟨w,hw,h⟩
   have h0:w≠0:=by rintro rfl; norm_num at hw
   refine⟨w⁻¹,by rw[inv_pow,hw,inv_one],?_⟩
   rw[h]
   ext1
   ·simp[h0]
   ·simp[h0]
  ·rintro z z' Pq ⟨w,hw,h⟩ ⟨w',Xy,h'⟩
   refine⟨w'*w,by rw[mul_pow,hw,Xy,one_mul],?_⟩
   rw[h',h]
   ext1
   ·simp[mul_assoc]
   ·simp[mul_assoc,mul_pow]
abbrev Lq (e:ℕ):Type:=Quotient (orb e)
def Q8 (z:ℂ× ℂ):ℂ× ℂ:=(z.1*z.2,z.1^4+(starRingEnd ℂ z.2)^3)
def Q9 (w:ℂ× ℂ):ℂ× ℂ:=(starRingEnd ℂ (w.1*w.2),(starRingEnd ℂ w.1)^3+w.2^2)
def EqId (e:ℕ)(F:ℂ× ℂ->ℂ× ℂ):Prop:=∃H:C(unitInterval×X0,X0),(∀ z,H (0,z)=z)/\(∀ z,(H (1,z)).1=F z.1)/\∀t (z z':X0) (w:ℂ),w^7=1->z'.1=(w*z.1.1,w^e*z.1.2)->(H (t,z')).1=(w*(H (t,z)).1.1,w^e*(H (t,z)).1.2)
structure XW {n:ℕ} (h:Space n->ℝ):Prop where
 cont:Continuous h
 nonneg:∀x,0<=h x
 graph:IsSemialgebraic {p:Option (Fin n)->ℝ | p none=h (fun i=>p (some i))}
 small:Filter.Tendsto (fun x=>h x*(1+‖x‖)) (Filter.cocompact (Space n)) (nhds 0)
end OMA.Z0.Cm
namespace OMA.Z0.PA
open OMA.Z0.Cm OMA.S_mo_291250
open Set
open scoped ContDiff Topology Manifold
section
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma xt {U:Set E}{V:Set F}(hU:IsOpen U)(hV:IsOpen V){f:E->F}(hf:ContinuousOn f U)(tt:MapsTo f U V):∃g:E->F,ContDiffOn ℝ ∞ g U/\∀x∈U,∃r,g x∈Metric.ball (f x) r/\Metric.ball (f x) r⊆V:=by
 aesop(add norm-200(by
  classical
  obtain⟨ε,hε,Yr,tu⟩:∃ε:F->ℝ,Continuous ε/\(∀ y∈V,0<ε y)/\∀y,Metric.ball y (ε y)⊆V:=by
   rcases (Vᶜ).eq_empty_or_nonempty with h | h
   ·exact⟨fun _=>1,continuous_const,fun _ _=>one_pos,fun y z _=>by rw[compl_empty_iff.1 h]; trivial⟩
   ·exact⟨fun y=>Metric.infDist y Vᶜ,Metric.continuous_infDist_pt _,fun y hy=>
     (hV.isClosed_compl.notMem_iff_infDist_pos h).1 (fun h'=>h' hy),
     fun y=>Metric.ball_infDist_compl_subset⟩
  let W:TopologicalSpace.Opens E:=⟨U,hU⟩
  have:LocallyCompactSpace W:=hU.locallyCompactSpace
  have:SecondCountableTopology E:=secondCountable_of_proper
  have hc:Continuous (fun x:W=>f x):=continuousOn_iff_continuous_domRestrict.1 hf
  obtain⟨g,hg,-⟩:=Continuous.exists_contMDiff_approx 𝓘(ℝ,E) ⊤ hc (hε.comp hc) fun x=>Yr _ (tt x.2)
  refine⟨fun x=>if h:x∈U then g ⟨x,h⟩else 0,fun x hx=>?_,fun x hx=>
   ⟨ε (f x),?_,tu _⟩⟩
  ·have h1:=g.contMDiff ⟨x,hx⟩
   have h2:(g:W->F)=fun y:W=>(fun x=>if h:x∈U then g ⟨x,h⟩else 0) (y:E):=by
    funext y
    have hy:(y:E)∈U:=y.2
    simp only[hy,dif_pos]
   rw[h2]at h1
   exact((contMDiffAt_subtype_iff (U:=W) (x:=⟨x,hx⟩)).1 h1).contDiffAt.contDiffWithinAt
  ·have:=hg ⟨x,hx⟩
   rw[Metric.mem_ball]
   simpa[hx]using this))
lemma Y4 {V:Set F}{a b:F}{r t:ℝ}(hb:b∈Metric.ball a r)(hV:Metric.ball a r⊆V)(h0:0<=t)(h1:t<=1):a+t•(b-a)∈V:=by
 aesop(add norm-200(by
  refine hV ((convex_ball a r).add_smul_sub_mem ?_ hb ⟨h0,h1⟩)
  exact Metric.mem_ball_self (Metric.pos_of_mem_ball hb)))
lemma xu {M:Set E}{N:Set F}(hM:IsOpen M)(hN:IsOpen N){p q:E->F}(hp:ContDiffOn ℝ ∞ p M)(hq:ContDiffOn ℝ ∞ q M)(K:C(unitInterval×M,N))(h0:∀x:M,(K (0,x):F)=p x)(h1:∀x:M,(K (1,x):F)=q x):∃H:ℝ×E->F,ContDiffOn ℝ ∞ H (univ ×ˢ M)/\(∀ t,∀x∈M,H (t,x)∈N)/\(∀ x∈M,H (0,x)=p x)/\∀x∈M,H (1,x)=q x:=by
 aesop(add norm-200(by
  classical
  let L:ℝ×E->F:=fun z=>if h:z.2∈M then (K (projIcc (0:ℝ) 1 zero_le_one z.1,⟨z.2,h⟩):F)else 0
  have Wq:∀(t:ℝ) (x:E) (h:x∈M),L (t,x)=K (projIcc (0:ℝ) 1 zero_le_one t,⟨x,h⟩):=fun t x h=>dif_pos h
  have hL:ContinuousOn L (univ ×ˢ M):=by
   rw[continuousOn_iff_continuous_domRestrict]
   have h2:(univ ×ˢ M).domRestrict L=fun z:(univ ×ˢ M:Set (ℝ×E))=>
    (K (projIcc (0:ℝ) 1 zero_le_one z.1.1,⟨z.1.2,z.2.2⟩):F):=funext fun z=>Wq _ _ z.2.2
   rw[h2]
   refine continuous_subtype_val.comp (K.continuous.comp ?_)
   exact(continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  have Wg:MapsTo L (univ ×ˢ M) N:=fun z hz=>by
   rw[show z=(z.1,z.2)from rfl,Wq _ _ hz.2]
   exact Subtype.coe_prop _
  obtain⟨G,hG,Um⟩:=xt (isOpen_univ.prod hM) hN hL Wg
  have tv:∀x∈M,L (0,x)=p x:=fun x hx=>by rw[Wq _ _ hx,projIcc_left]; exact h0 ⟨x,hx⟩
  have Vc:∀x∈M,L (1,x)=q x:=fun x hx=>by rw[Wq _ _ hx,projIcc_right]; exact h1 ⟨x,hx⟩
  let s:=Real.smoothTransition
  have hs:ContDiff ℝ ∞ s:=Real.smoothTransition.contDiff
  have tw:∀t,∀x∈M,G (t,x)∈N:=fun t x hx=>by
   obtain⟨r,hr,Zp⟩:=Um (t,x) ⟨trivial,hx⟩
   exact Zp hr
  have QI:∀c:ℝ->ℝ,ContDiff ℝ ∞ c->ContDiffOn ℝ ∞ (fun z:ℝ×E=>G (c z.1,z.2)) (univ ×ˢ M):=fun c hc=>
   hG.comp ((hc.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun z hz=>⟨trivial,hz.2⟩
  have xv:∀{r:E->F},ContDiffOn ℝ ∞ r M->ContDiffOn ℝ ∞ (fun z:ℝ×E=>r z.2) (univ ×ˢ M):=fun hr=>
   hr.comp contDiff_snd.contDiffOn fun z hz=>hz.2
  have JF:∀{c:ℝ->ℝ},ContDiff ℝ ∞ c->ContDiffOn ℝ ∞ (fun z:ℝ×E=>c z.1) (univ ×ˢ M):=fun hc=>
   (hc.comp contDiff_fst).contDiffOn
  have e1:ContDiff ℝ ∞ (fun t:ℝ=>1-s (3*t)):=contDiff_const.sub (hs.comp (contDiff_const.mul contDiff_id))
  have e2:ContDiff ℝ ∞ (fun t:ℝ=>s (3*t-1)):=hs.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have e3:ContDiff ℝ ∞ (fun t:ℝ=>s (3*t-2)):=hs.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have s0:∀{t:ℝ},t<=0->s t=0:=fun h=>Real.smoothTransition.zero_of_nonpos h
  have s1:∀{t:ℝ},1<=t->s t=1:=fun h=>Real.smoothTransition.one_of_one_le h
  refine⟨fun z=>G (s (3*z.1-1),z.2)+(1-s (3*z.1))•(p z.2-G (0,z.2))+s (3*z.1-2)•(q z.2-G (1,z.2)),?_,fun t x hx=>?_,fun x hx=>?_,fun x hx=>?_⟩
  ·exact((QI _ e2).add ((JF e1).smul ((xv hp).sub (QI (fun _=>0) contDiff_const)))).add ((JF e3).smul ((xv hq).sub (QI (fun _=>1) contDiff_const)))
  ·dsimp only
   rcases le_or_gt t (1/3)with ht | ht
   ·rw[s0 (by linarith:3*t-1<=0),s0 (by linarith:3*t-2<=0)]
    obtain⟨r,hr,Zp⟩:=Um (0,x) ⟨trivial,hx⟩
    rw[tv x hx]at hr Zp
    have:=Y4 hr Zp (Real.smoothTransition.nonneg (3*t)) (Real.smoothTransition.le_one (3*t))
    convert this using 1
    change _=p x+s (3*t)•(G (0,x)-p x)
    module
   ·rw[s1 (by linarith:1<=3*t)]
    rcases le_or_gt t (2/3)with Ze | Ze
    ·rw[s0 (by linarith:3*t-2<=0)]
     simpa using tw _ x hx
    ·rw[s1 (by linarith:1<=3*t-1)]
     obtain⟨r,hr,Zp⟩:=Um (1,x) ⟨trivial,hx⟩
     rw[Vc x hx]at hr Zp
     have:=Y4 hr Zp (sub_nonneg.2 (Real.smoothTransition.le_one (3*t-2))) (sub_le_self 1 (Real.smoothTransition.nonneg (3*t-2)))
     convert this using 1
     change _=q x+(1-s (3*t-2))•(G (1,x)-q x)
     module
  ·dsimp only
   rw[s0 (by norm_num:(3:ℝ)*0-1<=0),s0 (by norm_num:(3:ℝ)*0-2<=0),s0 (by norm_num:(3:ℝ)*0<=0)]
   module
  ·dsimp only
   rw[s1 (by norm_num:(1:ℝ)<=3*1-1),s1 (by norm_num:(1:ℝ)<=3*1-2),s1 (by norm_num:(1:ℝ)<=3*1)]
   module))
lemma xw {M:Set E}{N:Set F}(hM:IsOpen M)(hN:IsOpen N)(f:C(M,N)):∃(g:E->F) (g':C(M,N)),ContDiffOn ℝ ∞ g M/\(∀ x:M,(g' x:F)=g x)/\f.Homotopic g':=by
 aesop(add norm-200(by
  classical
  let f1:E->F:=fun x=>if h:x∈M then (f ⟨x,h⟩:F)else 0
  have he:∀x:M,f1 x=f x:=fun x=>dif_pos x.2
  have Wr:ContinuousOn f1 M:=by
   rw[continuousOn_iff_continuous_domRestrict]
   exact(continuous_subtype_val.comp f.continuous).congr fun x=>(he x).symm
  obtain⟨g,hg,XV⟩:=xt hM hN Wr fun x hx=>by rw[he ⟨x,hx⟩]; exact Subtype.coe_prop _
  have hk:∀(t:unitInterval) (x:M),(f x:F)+(t:ℝ)•(g x-f x)∈N:=fun t x=>by
   obtain⟨r,hr,Zp⟩:=XV x x.2
   rw[he]at hr Zp
   exact Y4 hr Zp t.2.1 t.2.2
  have JX:Continuous (fun x:M=>g x):=continuousOn_iff_continuous_domRestrict.1 hg.continuousOn
  have Xq:∀x:M,g x∈N:=fun x=>by simpa using hk 1 x
  refine⟨g,⟨fun x=>⟨g x,Xq x⟩,JX.subtype_mk _⟩,hg,fun _=>rfl,⟨⟨⟨fun z=>⟨_,hk z.1 z.2⟩,?_⟩,fun x=>?_,fun x=>?_⟩⟩⟩
  ·refine Continuous.subtype_mk ?_ _
   have h1:Continuous fun z:unitInterval×M=>(f z.2:F):=continuous_subtype_val.comp (f.continuous.comp continuous_snd)
   exact h1.add ((continuous_subtype_val.comp continuous_fst).smul ((JX.comp continuous_snd).sub h1))
  ·exact Subtype.ext (by simp)
  ·exact Subtype.ext (by simp)))
end
lemma tx {m:ℕ}{M N:Set (Space m)}(hM:IsOpen M)(hN:IsOpen N)(h:Nonempty (ContinuousMap.HomotopyEquiv M N)):SmoothDiffeomorphic {z:Space (3*m) | pr m z∈M} {z | pr m z∈N}:=by
 aesop(add norm-200(by
  obtain⟨e⟩:=h
  obtain⟨f,f',hf,Un,Wr⟩:=xw hM hN e.toFun
  obtain⟨g,g',hg,Uo,xx⟩:=xw hN hM e.invFun
  have h1:(ContinuousMap.id M).Homotopic (g'.comp f'):=e.left_inv.symm.trans (xx.comp Wr)
  have h2:(ContinuousMap.id N).Homotopic (f'.comp g'):=e.right_inv.symm.trans (Wr.comp xx)
  have mf:MapsTo f M N:=fun x hx=>by rw[<-Un ⟨x,hx⟩]; exact Subtype.coe_prop _
  have mg:MapsTo g N M:=fun x hx=>by rw[<-Uo ⟨x,hx⟩]; exact Subtype.coe_prop _
  obtain⟨K⟩:=h1
  obtain⟨K'⟩:=h2
  obtain⟨H,a1,a2,a3,a4⟩:=xu hM hM contDiffOn_id (hg.comp hf mf) K.toContinuousMap (fun x=>congrArg Subtype.val (K.apply_zero x)) fun x=>by
   refine(congrArg Subtype.val (K.apply_one x)).trans ?_
   exact(Uo _).trans (congrArg g (Un x))
  obtain⟨H',b1,b2,b3,b4⟩:=xu hN hN contDiffOn_id (hf.comp hg mg) K'.toContinuousMap (fun x=>congrArg Subtype.val (K'.apply_zero x)) fun x=>by
   refine(congrArg Subtype.val (K'.apply_one x)).trans ?_
   exact(Un _).trans (congrArg f (Uo x))
  exact xk.tq hM hN hf hg mf mg a1 a2 a3 a4 b1 b2 b3 b4))
end OMA.Z0.PA
namespace OMA.Z0.PB
open OMA.Z0.Cm OMA.S_mo_291250 Set Topology ComplexConjugate unitInterval
def Mt (v:ℂ):Prop:=Real.cos (Real.pi/8)*‖v‖<=v.re
lemma xy (v:ℂ):v.re=‖v‖*Real.cos |v.arg| :=by rw[Real.cos_abs,Complex.norm_mul_cos_arg]
lemma Ws {n:ℝ}(hn:1<=n):Real.pi/n∈Icc 0 Real.pi:=⟨div_nonneg Real.pi_pos.le (zero_le_one.trans hn),div_le_self Real.pi_pos.le hn⟩
lemma xz {v:ℂ}(hv:v≠0)(h:Mt v): |v.arg| <=Real.pi/8:=by
 aesop(add norm-200(by
  rwa [Mt,xy,mul_comm,mul_le_mul_iff_right₀ (norm_pos_iff.2 hv),Real.strictAntiOn_cos.le_iff_ge (Ws (by norm_num)) ⟨abs_nonneg _,Complex.abs_arg_le_pi v⟩]at h))
lemma xA {v:ℂ}(hv:v≠0):Real.cos (Real.pi/14)*‖v‖<v.re↔ |v.arg| <Real.pi/14:=by
 aesop(add norm-200(by
  rw[xy,mul_comm,mul_lt_mul_iff_right₀ (norm_pos_iff.2 hv),Real.strictAntiOn_cos.lt_iff_gt (Ws (by norm_num)) ⟨abs_nonneg _,Complex.abs_arg_le_pi v⟩]))
lemma xB (v:ℂ):(v^7).re=‖v‖^7*Real.cos (7* |v.arg|):=by
 aesop(add norm-200(by
  have h:((7:ℕ):ℂ)*(v.arg*Complex.I)=((7*v.arg:ℝ):ℂ)*Complex.I:=by rw[<-mul_assoc,Complex.ofReal_mul]; rfl
  conv_lhs=>rw[<-Complex.norm_mul_exp_arg_mul_I v,mul_pow,<-Complex.ofReal_pow,<-Complex.exp_nat_mul,h,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,<-Real.cos_abs,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<7)]))
lemma ne0 {v:ℂ}(h:0<(v^7).re):v≠0:=by
 aesop(add norm-200(by
  rintro rfl
  rw[zero_pow (by decide)]at h
  exact lt_irrefl _ h))
lemma ty {v:ℂ}(h:Mt v)(h7:0<(v^7).re){s r:ℝ}(hs:0<=s)(hr:0<=r)(xC:0<s+r):0<(((s:ℂ)*v+r)^7).re:=by
 aesop(add norm-200(by
  have hp:=Real.pi_pos
  have hv:=ne0 h7
  have C0:0<Real.cos (Real.pi/14):=Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.2 (half_pos hp)).trans (div_pos hp (by norm_num)),div_lt_div_of_pos_left hp two_pos (by norm_num)⟩
  have Uq:(0:ℝ)<7:=by norm_num
  have e7:7*(Real.pi/14)=Real.pi/2:=by ring
  have C1:Real.cos (Real.pi/14)<1:=by
   rw[<-Real.cos_zero]
   exact Real.strictAntiOn_cos ⟨le_rfl,hp.le⟩ (Ws (by norm_num)) (div_pos hp (by norm_num))
  have k:Real.cos (Real.pi/14)*‖v‖<v.re:=by
   refine(xA hv).2 (not_le.1 fun h1=>h7.not_ge ?_)
   have h2:=xz hv h
   rw[xB]
   exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (norm_nonneg _) _) (Real.cos_nonpos_of_pi_div_two_le_of_le (e7 ▸ mul_le_mul_of_nonneg_left h1 Uq.le) (by linarith only[h2,hp]))
  have n:‖(s:ℂ)*v+r‖<=s*‖v‖+r:=(norm_add_le _ _).trans_eq (by rw[norm_mul,Complex.norm_of_nonneg hs,Complex.norm_of_nonneg hr])
  have m:Real.cos (Real.pi/14)*‖(s:ℂ)*v+r‖<((s:ℂ)*v+r).re:=by
   refine(mul_le_mul_of_nonneg_left n C0.le).trans_lt ?_
   rw[Complex.add_re,Complex.re_ofReal_mul,Complex.ofReal_re,mul_add,mul_left_comm]
   rcases hr.eq_or_lt with h | h
   ·rw[<-h,add_zero]at xC
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left k xC) (mul_le_of_le_one_left hr C1.le)
   ·exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left k.le hs) (mul_lt_of_lt_one_left h C1)
  have hu:(s:ℂ)*v+r≠0:=by
   intro h
   rw[h,norm_zero,mul_zero]at m
   exact lt_irrefl _ m
  have h1:=(xA hu).1 m
  have h2:=abs_nonneg ((s:ℂ)*v+r).arg
  rw[xB]
  exact mul_pos (pow_pos (norm_pos_iff.2 hu) _) (Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.2 (half_pos hp)).trans_le (mul_nonneg Uq.le h2),e7 ▸ mul_lt_mul_of_pos_left h1 Uq⟩)))
lemma exists_root {s:ℂ}(hs:0<s.re):∃v:ℂ,v^7=s/\Mt v:=by
 aesop(add norm-200(by
  have h1: |s.arg| <=Real.pi/2:=Complex.abs_arg_le_pi_div_two_iff.2 hs.le
  have h3:(‖s‖^((7:ℕ):ℝ)⁻¹)^7=‖s‖:=Real.rpow_inv_natCast_pow (norm_nonneg _) (by decide)
  have h4:0<=‖s‖^((7:ℕ):ℝ)⁻¹:=Real.rpow_nonneg (norm_nonneg _) _
  refine⟨((‖s‖^((7:ℕ):ℝ)⁻¹:ℝ):ℂ)*Complex.exp ((s.arg/7:ℝ)*Complex.I),?_,?_⟩
  ·have:((7:ℕ):ℂ)*((s.arg/7:ℝ)*Complex.I)=s.arg*Complex.I:=by
    rw[<-mul_assoc,Complex.ofReal_div]
    exact congrArg (·*Complex.I) (mul_div_cancel₀ _ (by norm_num))
   rw[mul_pow,<-Complex.ofReal_pow,h3,<-Complex.exp_nat_mul,this,Complex.norm_mul_exp_arg_mul_I]
  ·rw[Mt,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_of_nonneg h4,mul_comm,<-Real.cos_abs (s.arg/7)]
   refine mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (Ws (by norm_num)).2 ?_) h4
   rw[abs_div,abs_of_pos (by norm_num:(0:ℝ)<7)]
   linarith only[h1,Real.pi_pos]))
lemma xD {w:ℂ}(h:w^7=1):w*conj w=1:=by
 aesop(add norm-200(by
  rw[Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_pow_eq_one h (by decide),one_pow,Complex.ofReal_one]))
lemma cp7 {v:ℂ}(hv:v≠0)(h:Mt v):(v^7)^(((7:ℕ):ℂ)⁻¹)=v:=by
 aesop(add norm-200(by
  have h1:=abs_le.1 (xz hv h)
  have h2:Real.pi/8<Real.pi/(7:ℕ):=div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num)
  exact Complex.pow_cpow_nat_inv (by decide) ((neg_lt_neg h2).trans_le h1.1) (h1.2.trans h2.le)))
lemma eq_one {w v:ℂ}(hw:w^7=1)(hv:v≠0)(h1:Mt v)(h2:Mt (w*v)):w=1:=by
 aesop(add norm-200(by
  have Zz:w≠0:=by rintro rfl; exact zero_ne_one ((zero_pow (by decide)).symm.trans hw)
  have:=cp7 (mul_ne_zero Zz hv) h2
  rw[mul_pow,hw,one_mul,cp7 hv h1]at this
  exact mul_right_cancel₀ hv (this.symm.trans (one_mul v).symm)))
def mk6 (a b c:ℂ):Space 6:=![a.re,a.im,b.re,b.im,c.re,c.im]
@[simp] lemma Wt (a b c:ℂ):ca (mk6 a b c)=a:=rfl
@[simp] lemma Wu (a b c:ℂ):cb (mk6 a b c)=b:=rfl
@[simp] lemma tz (a b c:ℂ):cc (mk6 a b c)=c:=rfl
lemma xE (x:Space 6):mk6 (ca x) (cb x) (cc x)=x:=by
 funext i
 fin_cases i <;> rfl
lemma Wv:Continuous ca:=by
 aesop(add norm-200(by
  have:ca=fun x:Space 6=>((x 0:ℝ):ℂ)+(x 1:ℝ)*Complex.I:=funext fun x=>(Complex.mk_eq_add_mul_I _ _)
  rw[this]; fun_prop))
lemma Ww:Continuous cb:=by
 aesop(add norm-200(by
  have:cb=fun x:Space 6=>((x 2:ℝ):ℂ)+(x 3:ℝ)*Complex.I:=funext fun x=>(Complex.mk_eq_add_mul_I _ _)
  rw[this]; fun_prop))
lemma xF:Continuous cc:=by
 aesop(add norm-200(by
  have:cc=fun x:Space 6=>((x 4:ℝ):ℂ)+(x 5:ℝ)*Complex.I:=funext fun x=>(Complex.mk_eq_add_mul_I _ _)
  rw[this]; fun_prop))
lemma tA:Continuous fun t:ℂ× ℂ× ℂ=>mk6 t.1 t.2.1 t.2.2:=by
 aesop(add norm-200(by
  refine continuous_pi fun i=>?_
  fin_cases i
  ·exact Complex.continuous_re.comp continuous_fst
  ·exact Complex.continuous_im.comp continuous_fst
  ·exact Complex.continuous_re.comp continuous_snd.fst
  ·exact Complex.continuous_im.comp continuous_snd.fst
  ·exact Complex.continuous_re.comp continuous_snd.snd
  ·exact Complex.continuous_im.comp continuous_snd.snd))
lemma Ur (e:ℕ):Continuous (lam e):=Complex.continuous_re.comp (((xF.pow 7).mul ((Complex.continuous_conj.comp Wv).pow e)).mul Ww)
lemma tB:Continuous nga:=(Complex.continuous_normSq.comp Wv).sub (continuous_const.mul (Complex.continuous_normSq.comp Ww))
lemma tC:Continuous ngb:=(Complex.continuous_normSq.comp Ww).sub (continuous_const.mul (Complex.continuous_normSq.comp Wv))
def p1 (e:ℕ)(x:Space 6):ℝ:=max (lam e x) 0+max (nga x) 0
def p2 (e:ℕ)(x:Space 6):ℝ:=max (lam e x) 0+max (ngb x) 0
lemma xG (e:ℕ):Continuous (p1 e):=((Ur e).max continuous_const).add (tB.max continuous_const)
lemma xH (e:ℕ):Continuous (p2 e):=((Ur e).max continuous_const).add (tC.max continuous_const)
lemma p1_pos {e:ℕ}{x}(h:0<lam e x\/0<nga x):0<p1 e x:=by
 aesop(add norm-200(by
  rcases h with h | h
  ·exact add_pos_of_pos_of_nonneg (lt_max_of_lt_left h) (le_max_right _ _)
  ·exact add_pos_of_nonneg_of_pos (le_max_right _ _) (lt_max_of_lt_left h)))
lemma Wx {e:ℕ}{x}(h:0<lam e x\/0<ngb x):0<p2 e x:=by
 aesop(add norm-200(by
  rcases h with h | h
  ·exact add_pos_of_pos_of_nonneg (lt_max_of_lt_left h) (le_max_right _ _)
  ·exact add_pos_of_nonneg_of_pos (le_max_right _ _) (lt_max_of_lt_left h)))
lemma nn {A B:ℝ}(hA:0<=A)(hB:0<=B)(h:0<A-4*B):B-4*A<=0:=by
 aesop(add norm-200(by
  have h4:(1:ℝ)<=4:=by norm_num
  exact sub_nonpos.2 ((le_mul_of_one_le_left hB h4).trans ((sub_pos.1 h).le.trans (le_mul_of_one_le_left hA h4)))))
lemma tD {x}(h:0<nga x):ngb x<=0:=nn (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) h
lemma tE {x}(h:0<ngb x):nga x<=0:=nn (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) h
lemma xI {e:ℕ}{x}(h:lam e x<=0)(h':0<nga x):p2 e x=0:=by
 aesop(add norm-200(by
  rw[p2,max_eq_right h,max_eq_right (tD h'),add_zero]))
lemma xJ {e:ℕ}{x}(h:lam e x<=0)(h':0<ngb x):p1 e x=0:=by
 aesop(add norm-200(by
  rw[p1,max_eq_right h,max_eq_right (tE h'),add_zero]))
lemma Wy {x}(h:0<nga x):ca x≠0:=by
 aesop(add norm-200(by
  intro h1
  rw[nga,h1,map_zero]at h
  linarith[Complex.normSq_nonneg (cb x)]))
lemma Wz {x}(h:0<ngb x):cb x≠0:=by
 aesop(add norm-200(by
  intro h1
  rw[ngb,h1,map_zero]at h
  linarith[Complex.normSq_nonneg (ca x)]))
lemma xK {e:ℕ}{x}(h:0<lam e x):cb x≠0:=by
 intro h1
 rw[lam,h1,mul_zero]at h
 simp at h
lemma Us {e:ℕ}(he:e≠0){x}(h:0<lam e x):ca x≠0:=by
 aesop(add norm-200(by
  intro h1
  rw[lam,h1,map_zero,zero_pow he,mul_zero,zero_mul]at h
  simp at h))
def ptx (t:ℂ× ℂ× ℂ):Space 6:=mk6 (t.1^7) (t.2.1^7) t.2.2
def vv (e:ℕ)(t:ℂ× ℂ× ℂ):ℂ:=t.2.2*conj t.1^e*t.2.1
def Zt (e:ℕ):Set (ℂ× ℂ× ℂ):={t | lam e (ptx t)<=0\/Mt (vv e t)}
lemma WA (e:ℕ)(t:ℂ× ℂ× ℂ):lam e (ptx t)=(vv e t^7).re:=by
 aesop(add norm-200(by
  rw[lam,ptx,Wt,Wu,tz,vv,map_pow,mul_pow,mul_pow,pow_right_comm]))
lemma WB:Continuous ptx:=tA.comp (by fun_prop:Continuous fun t:ℂ× ℂ× ℂ=>(t.1^7,t.2.1^7,t.2.2))
lemma xL (e:ℕ):Continuous (vv e):=by
 aesop(add norm-200(by
  unfold vv
  exact(continuous_snd.snd.mul ((Complex.continuous_conj.comp continuous_fst).pow e)).mul continuous_snd.fst))
lemma tF (e:ℕ):IsClosed (Zt e):=by
 aesop(add norm-200(by
  refine(isClosed_le ((Ur e).comp WB) continuous_const).union ?_
  exact isClosed_le (continuous_const.mul (xL e).norm) (Complex.continuous_re.comp (xL e))))
lemma xM:IsProperMap fun z:ℂ=>z^7:=by
 aesop(add norm-200(by
  rw[isProperMap_iff_tendsto_cocompact]
  refine⟨by fun_prop,?_⟩
  rw[<-Metric.cobounded_eq_cocompact,<-tendsto_norm_atTop_iff_cobounded]
  simp only[norm_pow]
  exact(Filter.tendsto_pow_atTop (by norm_num)).comp tendsto_norm_cobounded_atTop))
lemma tG:IsClosedMap ptx:=by
 aesop(add norm-200(by
  have h1:IsClosedMap fun t:ℂ× ℂ× ℂ=>mk6 t.1 t.2.1 t.2.2:=by
   intro S hS
   have:(fun t:ℂ× ℂ× ℂ=>mk6 t.1 t.2.1 t.2.2) '' S=(fun x=>(ca x,cb x,cc x)) ⁻¹' S:=by
    ext x
    constructor
    ·rintro⟨t,ht,rfl⟩
     exact ht
    ·intro hx
     exact⟨_,hx,xE x⟩
   rw[this]
   exact hS.preimage (Wv.prodMk (Ww.prodMk xF))
  exact h1.comp (xM.prodMap (xM.prodMap isProperMap_id)).isClosedMap))
abbrev Tt (e:ℕ):Type:={t:ℂ× ℂ× ℂ // ptx t∈X8 e/\t∈Zt e}
def pj (e:ℕ):C(Tt e,X8 e):=⟨fun t=>⟨ptx t.1,t.2.1⟩,(WB.comp continuous_subtype_val).subtype_mk _⟩
lemma xN (a:ℂ):∃z:ℂ,z^7=a:=IsAlgClosed.exists_pow_nat_eq a (by norm_num)
lemma xO (e:ℕ):Function.Surjective (pj e):=by
 aesop(add norm-200(by
  rintro⟨x,hx⟩
  obtain⟨z1,h1⟩:=xN (ca x)
  obtain⟨z2,h2⟩:=xN (cb x)
  have hm:∀z,z^7=cb x->ptx (z1,z,cc x)=x:=fun z hz=>by rw[ptx,h1,hz]; exact xE x
  by_cases hl:lam e x<=0
  ·exact⟨⟨(z1,z2,cc x),(hm z2 h2).symm ▸ hx,Or.inl ((hm z2 h2).symm ▸ hl)⟩,Subtype.ext (hm z2 h2)⟩
  ·have h3:=WA e (z1,z2,cc x)
   rw[hm z2 h2]at h3
   obtain⟨v,v1,v2⟩:=exists_root (h3 ▸ not_le.1 hl)
   have h4:vv e (z1,z2,cc x)≠0:=ne0 (h3 ▸ not_le.1 hl)
   have h5:(v/vv e (z1,z2,cc x)*z2)^7=cb x:=by rw[mul_pow,div_pow,v1,div_self (pow_ne_zero 7 h4),one_mul,h2]
   refine⟨⟨(z1,v/vv e (z1,z2,cc x)*z2,cc x),(hm _ h5).symm ▸ hx,Or.inr ?_⟩,Subtype.ext (hm _ h5)⟩
   have:vv e (z1,v/vv e (z1,z2,cc x)*z2,cc x)=v:=by
    have:vv e (z1,v/vv e (z1,z2,cc x)*z2,cc x)=v/vv e (z1,z2,cc x)*vv e (z1,z2,cc x):=mul_left_comm _ _ _
    rw[this,div_mul_cancel₀ _ h4]
   rwa [this]))
lemma xP (e:ℕ):IsQuotientMap (pj e):=by
 aesop(add norm-200(by
  refine IsClosedMap.isQuotientMap ?_ (pj e).continuous (xO e)
  intro F hF
  obtain⟨F',KO,rfl⟩:=isClosed_induced_iff.1 hF
  have:pj e '' (Subtype.val ⁻¹' F')=Subtype.val ⁻¹' (ptx '' (F'∩Zt e)):=by
   ext x
   constructor
   ·rintro⟨t,ht,rfl⟩
    exact⟨t.1,⟨ht,t.2.2⟩,rfl⟩
   ·rintro⟨t,⟨ht,hz⟩,h⟩
    exact⟨⟨t,h ▸ x.2,hz⟩,ht,Subtype.ext h⟩
  rw[this]
  exact(tG _ (KO.inter (tF e))).preimage continuous_subtype_val))
lemma tH {e:ℕ}(he:e≠0){t:ℂ× ℂ× ℂ}(h:ptx t∈X8 e):(((p1 e (ptx t):ℂ)*t.1,(p2 e (ptx t):ℂ)*t.2.1):ℂ× ℂ)≠0:=by
 aesop(add norm-200(by
  intro h0
  obtain⟨h1,h2⟩:=Prod.ext_iff.1 h0
  simp only[Prod.fst_zero,Prod.snd_zero,mul_eq_zero,Complex.ofReal_eq_zero]at h1 h2
  have h3:t.1=0->ca (ptx t)=0:=fun h=>by rw[ptx,Wt,h]; norm_num
  have h4:t.2.1=0->cb (ptx t)=0:=fun h=>by rw[ptx,Wu,h]; norm_num
  rcases h with h | h | h
  ·exact h1.elim (p1_pos (Or.inl h)).ne' fun h'=>Us he h (h3 h')
  ·exact h1.elim (p1_pos (Or.inr h)).ne' fun h'=>Wy h (h3 h')
  ·exact h2.elim (Wx (Or.inr h)).ne' fun h'=>Wz h (h4 h')))
def rep {e:ℕ}(he:e≠0):C(Tt e,X0):=⟨fun t=>⟨((p1 e (ptx t.1):ℂ)*t.1.1,(p2 e (ptx t.1):ℂ)*t.1.2.1),tH he t.2.1⟩,by
 refine Continuous.subtype_mk ?_ _
 have h:=WB.comp (continuous_subtype_val (p:=fun t=>ptx t∈X8 e/\t∈Zt e))
 exact((Complex.continuous_ofReal.comp ((xG e).comp h)).mul continuous_subtype_val.fst).prodMk ((Complex.continuous_ofReal.comp ((xH e).comp h)).mul continuous_subtype_val.snd.fst)⟩
lemma ratio {z z':ℂ}(h:z^7=z'^7)(h0:z^7≠0):∃w,w^7=1/\z'=w*z:=by
 aesop(add norm-200(by
  have hz:z≠0:=by rintro rfl; norm_num at h0
  exact⟨z'/z,by rw[div_pow,<-h,div_self h0],(div_mul_cancel₀ _ hz).symm⟩))
lemma WC (c A b x y:ℂ):c*(x*A)*(y*b)=x*y*(c*A*b):=by rw[mul_left_comm c x A,mul_mul_mul_comm]
lemma rep_rel {e:ℕ}(he:e=1\/e=2)(Zm:e≠0)(t t':Tt e)(h:pj e t=pj e t'):(orb e).r (rep Zm t) (rep Zm t'):=by
 aesop(add norm-200(by
  have hx:ptx t.1=ptx t'.1:=congrArg Subtype.val h
  have ha:t.1.1^7=t'.1.1^7:=congrArg ca hx
  have hb:t.1.2.1^7=t'.1.2.1^7:=congrArg cb hx
  have hc:t.1.2.2=t'.1.2.2:=congrArg cc hx
  change ∃w:ℂ,w^7=1/\((p1 e (ptx t'.1):ℂ)*t'.1.1,(p2 e (ptx t'.1):ℂ)*t'.1.2.1)=(w*((p1 e (ptx t.1):ℂ)*t.1.1),w^e*((p2 e (ptx t.1):ℂ)*t.1.2.1))
  rw[<-hx]
  rcases lt_or_ge 0 (lam e (ptx t.1))with hl | hl
  ·have a0:t.1.1^7≠0:=Us Zm hl
   have b0:t.1.2.1^7≠0:=xK hl
   obtain⟨w,w1,w2⟩:=ratio ha a0
   obtain⟨u,u1,u2⟩:=ratio hb b0
   have m1:Mt (vv e t.1):=t.2.2.resolve_left (not_le.2 hl)
   have m2:Mt (vv e t'.1):=t'.2.2.resolve_left (not_le.2 (hx ▸ hl))
   have hv:vv e t.1≠0:=ne0 (WA e t.1 ▸ hl)
   have KK:vv e t'.1=(conj w^e*u)*vv e t.1:=by rw[vv,vv,<-hc,w2,u2,map_mul,mul_pow,WC]
   have hw:=xD w1
   have hu:conj w^e*u=1:=by
    refine eq_one ?_ hv m1 (KK ▸ m2)
    rw[mul_pow,u1,mul_one,pow_right_comm,<-map_pow,w1,map_one,one_pow]
   have Ut:w^e=u:=left_inv_eq_right_inv (by rw[<-mul_pow,hw,one_pow]) hu
   refine⟨w,w1,?_⟩
   rw[w2,u2,Ut]
   exact Prod.ext (mul_left_comm _ _ _) (mul_left_comm _ _ _)
  ·rcases t.2.1 with h1 | h1 | h1
   ·exact absurd h1 (not_lt.2 hl)
   ·obtain⟨w,w1,w2⟩:=ratio ha (Wy h1)
    refine⟨w,w1,?_⟩
    rw[xI hl h1,w2,Complex.ofReal_zero,zero_mul,zero_mul,mul_zero,mul_left_comm]
   ·obtain⟨u,u1,u2⟩:=ratio hb (Wz h1)
    rw[xJ hl h1,u2]
    have:∃w:ℂ,w^7=1/\w^e=u:=by
     rcases he with rfl | rfl
     ·exact⟨u,u1,pow_one u⟩
     ·exact⟨u^4,by rw[pow_right_comm,u1,one_pow],by rw[<-pow_mul,pow_succ,u1,one_mul]⟩
    obtain⟨w,w1,w2⟩:=this
    refine⟨w,w1,?_⟩
    rw[w2,Complex.ofReal_zero,zero_mul,zero_mul,mul_zero,mul_left_comm]))
def qm (e:ℕ):C(X0,Lq e):=⟨fun z=>Quotient.mk _ z,continuous_quotient_mk'⟩
def Rm {e:ℕ}(he:e=1\/e=2)(Zm:e≠0):C(X8 e,Lq e):=(xP e).lift ((qm e).comp (rep Zm)) fun t t' h=>Quotient.sound (rep_rel he Zm t t' h)
lemma xQ {e:ℕ}(he:e=1\/e=2)(Zm:e≠0)(t:Tt e):Rm he Zm (pj e t)=Quotient.mk _ (rep Zm t):=DFunLike.congr_fun ((xP e).lift_comp ((qm e).comp (rep Zm)) fun t t' h=>Quotient.sound (rep_rel he Zm t t' h)) t
def lz (e:ℕ)(z:ℂ× ℂ):ℂ× ℂ× ℂ:=(z.1,z.2,z.1^e*conj z.2)
lemma Uu (e:ℕ)(z:ℂ× ℂ):vv e (lz e z)=((Complex.normSq z.1^e*Complex.normSq z.2:ℝ):ℂ):=by
 aesop(add norm-200(by
  rw[vv,lz,Complex.ofReal_mul,Complex.ofReal_pow,<-Complex.mul_conj,<-Complex.mul_conj,mul_pow,mul_assoc,mul_mul_mul_comm,mul_comm (conj z.2)]))
lemma Uv {e:ℕ}{z:ℂ× ℂ}(h1:z.1≠0)(h2:z.2≠0):0<lam e (ptx (lz e z)):=by
 aesop(add norm-200(by
  rw[WA,Uu,<-Complex.ofReal_pow,Complex.ofReal_re]
  have:=Complex.normSq_pos.2 h1
  have:=Complex.normSq_pos.2 h2
  positivity))
lemma xR {e:ℕ}{z:ℂ× ℂ}(h1:z.1≠0)(h2:z.2=0):0<nga (ptx (lz e z)):=by
 aesop(add norm-200(by
  have:=Complex.normSq_pos.2 (pow_ne_zero 7 h1)
  simpa only[nga,ptx,lz,h2,Wt,Wu,zero_pow (by norm_num:(7:ℕ)≠0),map_zero,mul_zero,sub_zero]using this))
lemma xS {e:ℕ}{z:ℂ× ℂ}(h1:z.1=0)(h2:z.2≠0):0<ngb (ptx (lz e z)):=by
 aesop(add norm-200(by
  have:=Complex.normSq_pos.2 (pow_ne_zero 7 h2)
  simpa only[ngb,ptx,lz,h1,Wt,Wu,zero_pow (by norm_num:(7:ℕ)≠0),map_zero,mul_zero,sub_zero]using this))
lemma lz1 {e:ℕ}{z:ℂ× ℂ}(h1:z.1≠0):0<p1 e (ptx (lz e z)):=by
 aesop(add norm-200(by
  by_cases h2:z.2=0
  ·exact p1_pos (Or.inr (xR h1 h2))
  ·exact p1_pos (Or.inl (Uv h1 h2))))
lemma lz2 {e:ℕ}{z:ℂ× ℂ}(h2:z.2≠0):0<p2 e (ptx (lz e z)):=by
 aesop(add norm-200(by
  by_cases h1:z.1=0
  ·exact Wx (Or.inr (xS h1 h2))
  ·exact Wx (Or.inl (Uv h1 h2))))
lemma tI {e:ℕ}{z:ℂ× ℂ}(hz:z≠0):ptx (lz e z)∈X8 e:=by
 aesop(add norm-200(by
  by_cases h1:z.1=0
  ·exact Or.inr (Or.inr (xS h1 fun h2=>hz (Prod.ext h1 h2)))
  ·by_cases h2:z.2=0
   ·exact Or.inr (Or.inl (xR h1 h2))
   ·exact Or.inl (Uv h1 h2)))
lemma tJ (e:ℕ)(z:ℂ× ℂ):lz e z∈Zt e:=by
 aesop(add norm-200(by
  refine Or.inr ?_
  rw[Uu,Mt,Complex.ofReal_re,Complex.norm_of_nonneg (mul_nonneg (pow_nonneg (Complex.normSq_nonneg _) _) (Complex.normSq_nonneg _))]
  exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg (Complex.normSq_nonneg _) _) (Complex.normSq_nonneg _)) (Real.cos_le_one _)))
lemma xT (e:ℕ):Continuous (lz e):=by
 aesop(add norm-200(by
  unfold lz
  exact continuous_fst.prodMk (continuous_snd.prodMk ((continuous_fst.pow e).mul (Complex.continuous_conj.comp continuous_snd)))))
def lzT (e:ℕ):C(X0,Tt e):=⟨fun z=>⟨lz e z.1,tI z.2,tJ e z.1⟩,((xT e).comp continuous_subtype_val).subtype_mk _⟩
lemma xU {e:ℕ}{z z':X0}(h:(orb e).r z z'):ptx (lz e z.1)=ptx (lz e z'.1):=by
 aesop(add norm-200(by
  obtain⟨w,hw,h⟩:=h
  have hc:=xD hw
  rw[h,ptx,ptx,lz,lz]
  dsimp only
  rw[mul_pow w _ 7,hw,one_mul,mul_pow (w^e),pow_right_comm,hw,one_pow,one_mul,map_mul,map_pow,mul_pow,mul_mul_mul_comm,<-mul_pow,hc,one_pow,one_mul]))
def Qm (e:ℕ):C(Lq e,X8 e):=⟨Quotient.lift (fun z=>pj e (lzT e z)) fun _ _ h=>Subtype.ext (xU h),((pj e).comp (lzT e)).continuous.quotient_lift _⟩
lemma K4 {s p:ℝ}(h0:0<=s)(h1:s<=1)(hp:0<p):0<1-s+s*p:=by
 aesop(add norm-200(by
  rcases h0.eq_or_lt with h | h
  ·rw[<-h,zero_mul,add_zero,sub_zero]; exact one_pos
  ·exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h1) (mul_pos h hp)))
lemma xV {a b:ℂ}{s p q:ℝ}(h0:0<=s)(h1:s<=1)(hp:0<p)(hq:q=0)(h:0<Complex.normSq a-4*Complex.normSq b):0<Complex.normSq (((1-s+s*p^7:ℝ):ℂ)*a)-4*Complex.normSq (((1-s+s*q^7:ℝ):ℂ)*b):=by
 aesop(add norm-200(by
  have hk:=K4 h0 h1 (pow_pos hp 7)
  have hm:1-s<=1-s+s*p^7:=le_add_of_nonneg_right (mul_nonneg h0 (pow_pos hp 7).le)
  rw[hq,zero_pow (by decide),mul_zero,add_zero,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_ofReal,mul_left_comm]
  exact sub_pos.2 ((mul_le_mul_of_nonneg_right (mul_self_le_mul_self (sub_nonneg.2 h1) hm) (mul_nonneg zero_le_four (Complex.normSq_nonneg b))).trans_lt (mul_lt_mul_of_pos_left (sub_pos.1 h) (mul_pos hk hk)))))
lemma Uw (s u v u' v':ℝ):(⟨(1-s)*u+s*u',(1-s)*v+s*v'⟩:ℂ)=((1-s:ℝ):ℂ)*⟨u,v⟩+(s:ℂ)*⟨u',v'⟩:=Complex.ext (by rw[Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]) (by rw[Complex.add_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul])
lemma xW (m s P:ℝ)(z:ℂ):(m:ℂ)*z^7+s*((P:ℂ)*z)^7=((m+s*P^7:ℝ):ℂ)*z^7:=by
 aesop(add norm-200(by
  rw[mul_pow,<-mul_assoc,<-add_mul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]))
lemma Ux (m c A b s p q B d:ℂ):(m*c+s*(p*B*(q*d)))*A*b=m*(c*A*b)+s*(p*q*(B*d*A*b)):=by
 aesop(add norm-200(by
  rw[add_mul,add_mul,mul_assoc m,mul_assoc m,mul_assoc s,mul_assoc s,mul_mul_mul_comm p B q d,mul_assoc (p*q),mul_assoc (p*q)]))
lemma tK (e:ℕ)(t:ℂ× ℂ× ℂ)(m s P P':ℝ):((m:ℂ)*t.2.2+s*(((P:ℂ)*t.1)^e*conj ((P':ℂ)*t.2.1)))*conj t.1^e*t.2.1=m*vv e t+((s*(P^e*P'*(Complex.normSq t.1^e*Complex.normSq t.2.1)):ℝ):ℂ):=by
 aesop(add norm-200(by
  rw[mul_pow,map_mul,Complex.conj_ofReal,Complex.ofReal_mul s,Complex.ofReal_mul (P^e*P'),Complex.ofReal_mul (P^e),Complex.ofReal_pow P,<-Uu e (t.1,t.2.1)]
  exact Ux _ _ _ _ _ _ _ _ _))
lemma Y4 {e:ℕ}(he:e≠0){t:ℂ× ℂ× ℂ}(h:ptx t∈X8 e)(hz:t∈Zt e){s:ℝ}(h0:0<=s)(h1:s<=1):(1-s)•ptx t+s•ptx (lz e ((p1 e (ptx t):ℂ)*t.1,(p2 e (ptx t):ℂ)*t.2.1))∈X8 e:=by
 aesop(add norm-200(by
  have q1:0<lam e (ptx t)\/0<nga (ptx t)->0<p1 e (ptx t):=p1_pos
  have q2:0<lam e (ptx t)\/0<ngb (ptx t)->0<p2 e (ptx t):=Wx
  have z1:lam e (ptx t)<=0->0<ngb (ptx t)->p1 e (ptx t)=0:=xJ
  have z2:lam e (ptx t)<=0->0<nga (ptx t)->p2 e (ptx t)=0:=xI
  generalize p1 e (ptx t)=P at *
  generalize p2 e (ptx t)=P' at *
  have ea:ca ((1-s)•ptx t+s•ptx (lz e (P*t.1,P'*t.2.1)))=((1-s+s*P^7:ℝ):ℂ)*t.1^7:=(Uw s _ _ _ _).trans (xW _ _ _ _)
  have eb:cb ((1-s)•ptx t+s•ptx (lz e (P*t.1,P'*t.2.1)))=((1-s+s*P'^7:ℝ):ℂ)*t.2.1^7:=(Uw s _ _ _ _).trans (xW _ _ _ _)
  have ec:cc ((1-s)•ptx t+s•ptx (lz e (P*t.1,P'*t.2.1)))=((1-s:ℝ):ℂ)*t.2.2+s*(((P:ℂ)*t.1)^e*conj ((P':ℂ)*t.2.1)):=Uw s _ _ _ _
  generalize (1-s)•ptx t+s•ptx (lz e (P*t.1,P'*t.2.1))=y at *
  rcases lt_or_ge 0 (lam e (ptx t))with hl | hl
  ·left
   have r1:=q1 (Or.inl hl)
   have r2:=q2 (Or.inl hl)
   have a0:t.1≠0:=fun h=>Us he hl ((congrArg (·^7) h).trans (zero_pow (by decide)))
   have b0:t.2.1≠0:=fun h=>xK hl ((congrArg (·^7) h).trans (zero_pow (by decide)))
   have k:=mul_pos (mul_pos (pow_pos r1 e) r2) (mul_pos (pow_pos (Complex.normSq_pos.2 a0) e) (Complex.normSq_pos.2 b0))
   have m:Mt (vv e t):=hz.resolve_left (not_le.2 hl)
   rw[WA]at hl
   have key:=ty m hl (sub_nonneg.2 h1) (mul_nonneg h0 k.le) (K4 h0 h1 k)
   rw[<-tK,<-ec,mul_pow,mul_pow]at key
   rw[lam,ea,eb,map_mul,Complex.conj_ofReal,map_pow,mul_pow,<-Complex.ofReal_pow,pow_right_comm,WC,<-Complex.ofReal_mul,Complex.re_ofReal_mul]
   exact mul_pos (mul_pos (pow_pos (K4 h0 h1 (pow_pos r1 7)) e) (K4 h0 h1 (pow_pos r2 7))) key
  ·right
   rcases h with h | h | h
   ·exact absurd h (not_lt.2 hl)
   ·left
    rw[nga,ea,eb]
    exact xV h0 h1 (q1 (Or.inr h)) (z2 hl h) h
   ·right
    rw[ngb,ea,eb]
    exact xV h0 h1 (q2 (Or.inr h)) (z1 hl h) h))
lemma tL {e:ℕ}(he:e=1\/e=2)(Zm:e≠0)(s:I)(x:X8 e):(1-(s:ℝ))•x.1+(s:ℝ)•(Qm e (Rm he Zm x)).1∈X8 e:=by
 aesop(add norm-200(by
  obtain⟨t,rfl⟩:=xO e x
  rw[xQ]
  exact Y4 Zm t.2.1 t.2.2 s.2.1 s.2.2))
lemma tM {e:ℕ}(he:e=1\/e=2)(Zm:e≠0):(ContinuousMap.id (X8 e)).Homotopic ((Qm e).comp (Rm he Zm)):=by
 aesop(add norm-200(by
  refine⟨⟨⟨fun q=>⟨_,tL he Zm q.1 q.2⟩,?_⟩,fun x=>?_,fun x=>?_⟩⟩
  ·refine Continuous.subtype_mk ?_ _
   have h1:Continuous fun q:I×X8 e=>(q.1:ℝ):=continuous_subtype_val.comp continuous_fst
   have h2:Continuous fun q:I×X8 e=>(Qm e (Rm he Zm q.2)).1:=continuous_subtype_val.comp ((Qm e).continuous.comp ((Rm he Zm).continuous.comp continuous_snd))
   exact((continuous_const.sub h1).smul (continuous_subtype_val.comp continuous_snd)).add (h1.smul h2)
  ·exact Subtype.ext (by simp)
  ·exact Subtype.ext (by simp)))
lemma tN (e:ℕ):IsOpenQuotientMap (qm e):=by
 aesop(add norm-200(by
  refine⟨Quotient.mk_surjective,(qm e).continuous,fun U hU=>?_⟩
  have hs:∀w:ℂ,w^7=1->∀z:X0,((w*z.1.1,w^e*z.1.2):ℂ× ℂ)≠0:=by
   intro w hw z h
   have Zz:w≠0:=by rintro rfl; norm_num at hw
   obtain⟨h1,h2⟩:=Prod.ext_iff.1 h
   exact z.2 (Prod.ext ((mul_eq_zero.1 h1).resolve_left Zz) ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ Zz)))
  let f:{w:ℂ // w^7=1}->X0->X0:=fun w z=>⟨(w.1*z.1.1,w.1^e*z.1.2),hs w w.2 z⟩
  have hf:∀w,Continuous (f w):=fun w=>Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val.fst).prodMk (continuous_const.mul continuous_subtype_val.snd)) _
  have:qm e ⁻¹' (qm e '' U)=⋃w,f w ⁻¹' U:=by
   ext z
   simp only[mem_preimage,mem_image,mem_iUnion]
   constructor
   ·rintro⟨z',X5,h⟩
    obtain⟨w,hw,h⟩:=(orb e).symm (Quotient.exact h)
    exact⟨⟨w,hw⟩,by rwa [show f ⟨w,hw⟩ z=z' from Subtype.ext h.symm]⟩
   ·rintro⟨w,hw⟩
    exact⟨_,hw,Quotient.sound ((orb e).symm ⟨w.1,w.2,rfl⟩)⟩
  change IsOpen (qm e ⁻¹' (qm e '' U))
  rw[this]
  exact isOpen_iUnion fun w=>hU.preimage (hf w)))
lemma tO {e:ℕ}(s:I)(z:X0):(((1-(s:ℝ)+s*p1 e (ptx (lz e z.1)):ℝ):ℂ)*z.1.1,((1-(s:ℝ)+s*p2 e (ptx (lz e z.1)):ℝ):ℂ)*z.1.2)≠(0:ℂ× ℂ):=by
 aesop(add norm-200(by
  intro h
  obtain⟨h1,h2⟩:=Prod.ext_iff.1 h
  simp only[Prod.fst_zero,Prod.snd_zero,mul_eq_zero,Complex.ofReal_eq_zero]at h1 h2
  refine z.2 (Prod.ext ?_ ?_)
  ·by_contra h
   exact h1.elim (K4 s.2.1 s.2.2 (lz1 h)).ne' h
  ·by_contra h
   exact h2.elim (K4 s.2.1 s.2.2 (lz2 h)).ne' h))
def sc (e:ℕ):C(I×X0,X0):=⟨fun q=>⟨_,tO (e:=e) q.1 q.2⟩,by
 refine Continuous.subtype_mk ?_ _
 have h1:Continuous fun q:I×X0=>(q.1:ℝ):=continuous_subtype_val.comp continuous_fst
 have h2:Continuous fun q:I×X0=>q.2.1:=continuous_subtype_val.comp continuous_snd
 have h3:Continuous fun q:I×X0=>ptx (lz e q.2.1):=WB.comp ((xT e).comp h2)
 exact((Complex.continuous_ofReal.comp ((continuous_const.sub h1).add (h1.mul ((xG e).comp h3)))).mul h2.fst).prodMk ((Complex.continuous_ofReal.comp ((continuous_const.sub h1).add (h1.mul ((xH e).comp h3)))).mul h2.snd)⟩
lemma tP {e:ℕ}(he:e=1\/e=2)(Zm:e≠0):(ContinuousMap.id (Lq e)).Homotopic ((Rm he Zm).comp (Qm e)):=by
 aesop(add norm-200(by
  have hq:IsQuotientMap ((ContinuousMap.id I).prodMap (qm e)):=(IsOpenQuotientMap.id.prodMap (tN e)).isQuotientMap
  have xX:Function.FactorsThrough ((qm e).comp (sc e)) ((ContinuousMap.id I).prodMap (qm e)):=by
   rintro⟨s,z⟩ ⟨s',z'⟩ h
   obtain⟨h1,h2⟩:=Prod.ext_iff.1 h
   obtain rfl:s=s':=h1
   have h3:(orb e).r z z':=Quotient.exact h2
   refine Quotient.sound ?_
   have h4:=xU h3
   obtain⟨w,hw,h⟩:=h3
   refine⟨w,hw,?_⟩
   change (((1-(s:ℝ)+s*p1 e (ptx (lz e z'.1)):ℝ):ℂ)*z'.1.1,((1-(s:ℝ)+s*p2 e (ptx (lz e z'.1)):ℝ):ℂ)*z'.1.2)=(w*(((1-(s:ℝ)+s*p1 e (ptx (lz e z.1)):ℝ):ℂ)*z.1.1),w^e*(((1-(s:ℝ)+s*p2 e (ptx (lz e z.1)):ℝ):ℂ)*z.1.2))
   rw[<-h4,h]
   exact Prod.ext (mul_left_comm _ _ _) (mul_left_comm _ _ _)
  have hl:=fun q=>DFunLike.congr_fun (hq.lift_comp ((qm e).comp (sc e)) xX) q
  refine⟨⟨hq.lift ((qm e).comp (sc e)) xX,fun x=>?_,fun x=>?_⟩⟩
  ·obtain⟨z,rfl⟩:=Quotient.mk_surjective x
   refine(hl (0,z)).trans (congrArg (Quotient.mk _) (Subtype.ext ?_))
   simp[sc]
  ·obtain⟨z,rfl⟩:=Quotient.mk_surjective x
   refine(hl (1,z)).trans ?_
   refine(congrArg (Quotient.mk _) (Subtype.ext ?_)).trans (xQ he Zm (lzT e z)).symm
   simp[sc,rep,lzT,lz]))
lemma xY (e:ℕ)(he:e=1\/e=2):Nonempty (ContinuousMap.HomotopyEquiv (X8 e) (Lq e)):=by
 aesop(add norm-200(by
  have Zm:e≠0:=by rcases he with rfl | rfl <;> norm_num
  exact⟨⟨Rm he Zm,Qm e,(tM he Zm).symm,(tP he Zm).symm⟩⟩))
end OMA.Z0.PB
namespace OMA.Z0.TK
open OMA.Z0.Cm Set
open scoped ComplexConjugate
lemma K5 {w:ℂ}(hw:w^7=1):‖w‖=1:=Complex.norm_eq_one_of_pow_eq_one hw (by norm_num)
lemma K6 {w:ℂ}(hw:w^7=1):conj w=w^6:=by
 aesop(add norm-200(by
  have h:w*conj w=1:=by rw[Complex.mul_conj,Complex.normSq_eq_norm_sq,K5 hw,one_pow,Complex.ofReal_one]
  calc conj w=w^7*conj w:=by rw[hw,one_mul]
   _=w^6:=by rw[pow_succ,mul_assoc,h,mul_one]))
lemma WD {w:ℂ}(hw:w^7=1)(n:ℕ):w^n=w^(n%7):=by
 aesop(add norm-200(by
  conv_lhs=>rw[<-Nat.div_add_mod n 7,pow_add,pow_mul,hw,one_pow,one_mul]))
structure GF (e k:ℕ) (A:ℂ× ℂ->ℂ):Prop where
 cont:Continuous A
 eqv:∀(w:ℂ) (z:ℂ× ℂ),w^7=1->A (w*z.1,w^e*z.2)=w^k*A z
section
variable {e j k:ℕ} {A B:ℂ× ℂ->ℂ}
lemma GF.md (hA:GF e j A)(h:j%7=k%7):GF e k A:=⟨hA.cont,fun w z hw=>by rw[hA.eqv w z hw,WD hw,h,<-WD hw]⟩
lemma GF.add (hA:GF e k A)(hB:GF e k B):GF e k (fun z=>A z+B z):=⟨hA.cont.add hB.cont,fun w z hw=>by simp only[hA.eqv w z hw,hB.eqv w z hw,mul_add]⟩
lemma GF.sub (hA:GF e k A)(hB:GF e k B):GF e k (fun z=>A z-B z):=⟨hA.cont.sub hB.cont,fun w z hw=>by simp only[hA.eqv w z hw,hB.eqv w z hw,mul_sub]⟩
lemma GF.neg (hA:GF e k A):GF e k (fun z=>-A z):=⟨hA.cont.neg,fun w z hw=>by simp only[hA.eqv w z hw,mul_neg]⟩
lemma GF.tQ (c:ℂ)(hA:GF e k A):GF e k (fun z=>c*A z):=⟨hA.cont.const_mul c,fun w z hw=>by simp only[hA.eqv w z hw,mul_left_comm]⟩
lemma GF.mul (hA:GF e j A)(hB:GF e k B):GF e (j+k) (fun z=>A z*B z):=⟨hA.cont.mul hB.cont,fun w z hw=>by simp only[hA.eqv w z hw,hB.eqv w z hw,pow_add,mul_mul_mul_comm]⟩
lemma GF.pow (hA:GF e k A)(n:ℕ):GF e (k*n) (fun z=>A z^n):=⟨hA.cont.pow n,fun w z hw=>by simp only[hA.eqv w z hw,mul_pow,pow_mul]⟩
lemma GF.conj (hA:GF e k A):GF e (6*k) (fun z=>conj (A z)):=⟨Complex.continuous_conj.comp hA.cont,fun w z hw=>by simp only[hA.eqv w z hw,map_mul,map_pow,K6 hw,pow_mul]⟩
lemma GF.Qa {f:ℝ->ℝ->ℝ}(hf:Continuous fun p:ℝ×ℝ=>f p.1 p.2)(hA:GF e k A):GF e k (fun z=>(f ‖z.1‖ ‖z.2‖:ℂ)*A z):=⟨(Complex.continuous_ofReal.comp (hf.comp (continuous_fst.norm.prodMk
                                                                                                                      continuous_snd.norm))).mul hA.cont,fun w z hw=>by simp only[hA.eqv w z hw,norm_mul,norm_pow,K5 hw,one_pow,one_mul,mul_left_comm]⟩
end
abbrev Eqv (e:ℕ)(φ:C(X0,X0)):Prop:=∀(w:ℂ) (z z':X0),w^7=1->z'.1=(w*z.1.1,w^e*z.1.2)->(φ z').1=(w*(φ z).1.1,w^e*(φ z).1.2)
def Hq (e:ℕ)(F F':ℂ× ℂ->ℂ× ℂ):Prop:=∃φ φ':C(X0,X0),(∀ z,(φ z).1=F z.1)/\(∀ z,(φ' z).1=F' z.1)/\ContinuousMap.HomotopicWith φ φ' (Eqv e)
lemma Hq.trans {e F F' F''}:Hq e F F'->Hq e F' F''->Hq e F F''
 | ⟨φ,φ',h,h',H⟩,⟨ψ,ψ',k,k',K⟩=>by
  obtain rfl:φ'=ψ:=ContinuousMap.ext fun z=>Subtype.ext ((h' z).trans (k z).symm)
  exact⟨φ,ψ',h,k',H.trans K⟩
lemma Hq.tR {e F}:Hq e F (fun z=>z)->EqId e F
 | ⟨φ,φ',h,h',⟨H⟩⟩=>
  ⟨H.symm.toHomotopy.toContinuousMap,fun z=>Subtype.ext ((congrArg Subtype.val (H.symm.apply_zero z)).trans (h' z)),fun z=>(congrArg Subtype.val (H.symm.apply_one z)).trans (h z),fun t z z' w hw hz=>H.symm.prop t w z z' hw hz⟩
def Nr (u v:ℂ):Prop:=∃m,0<(u*m).re/\0<(v*m).re
def sg (t:ℝ)(u v:ℂ):ℂ:=((1-t:ℝ):ℂ)*u+(t:ℂ)*v
lemma xZ {u v:ℂ}(h:Nr u v)(t:unitInterval):sg t u v≠0:=fun h0=>by
 obtain⟨m,hu,hv⟩:=h
 have h1:=congrArg (fun a=>(a*m).re) h0
 simp only[sg,add_mul,mul_assoc,Complex.add_re,Complex.re_ofReal_mul,zero_mul,Complex.zero_re]at h1
 exact(convex_Ioi (0:ℝ) hu hv (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)).ne' h1
lemma q4 (t:ℝ)(c u v:ℂ):sg t (c*u) (c*v)=c*sg t u v:=by simp only[sg,mul_add,mul_left_comm c]
lemma sg0 (u v:ℂ):sg 0 u v=u:=by simp[sg]
lemma sg1 (u v:ℂ):sg 1 u v=v:=by simp[sg]
lemma Hq.seg {e A A' B B'}(hA:GF e 1 A)(WE:GF e 1 A')(hB:GF e e B)(WF:GF e e B')(h:∀z:ℂ× ℂ,z≠0->Nr (A z) (A' z)\/Nr (B z) (B' z)):Hq e (fun z=>(A z,B z)) (fun z=>(A' z,B' z)):=by
 aesop(add norm-200(by
  have cA:=hA.cont
  have Pr:=WE.cont
  have cB:=hB.cont
  have Ps:=WF.cont
  let G:C(unitInterval×X0,X0):=⟨fun p=>⟨(sg p.1 (A p.2.1) (A' p.2.1),sg p.1 (B p.2.1) (B' p.2.1)),fun h0=>
   (h p.2.1 p.2.2).elim (fun h=>xZ h p.1 (congrArg Prod.fst h0)) fun h=>xZ h p.1 (congrArg Prod.snd h0)⟩,by unfold sg; fun_prop⟩
  refine⟨G.comp ⟨fun z=>(0,z),by fun_prop⟩,G.comp ⟨fun z=>(1,z),by fun_prop⟩,fun z=>Prod.ext (sg0 _ _) (sg0 _ _),fun z=>Prod.ext (sg1 _ _) (sg1 _ _),⟨⟨⟨G,fun z=>rfl,fun z=>rfl⟩,fun t w z z' hw hz=>?_⟩⟩⟩
  change (sg t (A z'.1) (A' z'.1),sg t (B z'.1) (B' z'.1))=(w*sg t (A z.1) (A' z.1),w^e*sg t (B z.1) (B' z.1))
  rw[hz,hA.eqv w z.1 hw,hB.eqv w z.1 hw,WE.eqv w z.1 hw,WF.eqv w z.1 hw,pow_one,q4,q4]))
lemma Nr.rfl {u:ℂ}(h:u≠0):Nr u u:=
 have:0<(u*conj u).re:=by rw[Complex.mul_conj,Complex.ofReal_re]; exact Complex.normSq_pos.2 h
 ⟨conj u,this,this⟩
lemma Nr.symm {u v:ℂ}:Nr u v->Nr v u:=fun ⟨m,h,h'⟩=>⟨m,h',h⟩
lemma Hq.snd {e A B B'}(hA:GF e 1 A)(hB:GF e e B)(WF:GF e e B')(h:∀z:ℂ× ℂ,z≠0->A z=0->Nr (B z) (B' z)):Hq e (fun z=>(A z,B z)) (fun z=>(A z,B' z)):=Hq.seg hA hA hB WF fun z hz=>(em (A z=0)).symm.imp Nr.rfl (h z hz)
lemma Hq.fst {e A A' B}(hA:GF e 1 A)(WE:GF e 1 A')(hB:GF e e B)(h:∀z:ℂ× ℂ,z≠0->B z=0->Nr (A z) (A' z)):Hq e (fun z=>(A z,B z)) (fun z=>(A' z,B z)):=Hq.seg hA WE hB hB fun z hz=>(em (B z=0)).imp (h z hz) Nr.rfl
lemma np {c v V:ℂ}{a b:ℝ}(ha:0<a)(hb:0<b)(hV:‖V‖<‖c‖)(h:(a:ℂ)*v=b*c):Nr (c+V) v:=by
 aesop(add norm-200(by
  have hc:=(norm_nonneg V).trans_lt hV
  have e:c*conj c=((‖c‖^2:ℝ):ℂ):=by rw[Complex.mul_conj,Complex.normSq_eq_norm_sq]
  refine⟨conj c,?_,?_⟩
  ·have h2:=(abs_le.1 (Complex.abs_re_le_norm (V*conj c))).1
   rw[norm_mul,Complex.norm_conj]at h2
   have h3:=mul_lt_mul_of_pos_right hV hc
   rw[add_mul,e,Complex.add_re,Complex.ofReal_re,pow_two]
   linarith only[h2,h3]
  ·refine pos_of_mul_pos_right (a:=a) ?_ ha.le
   rw[<-Complex.re_ofReal_mul,<-mul_assoc,h,mul_assoc,e,Complex.re_ofReal_mul,Complex.ofReal_re]
   exact mul_pos hb (pow_pos hc 2)))
lemma pq {u v c:ℂ}(a b m:ℂ)(hc:c≠0)(ha:0<(a*m).re)(hb:0<(b*m).re)(hu:u=a*c)(hv:v=b*c):Nr u v:=by
 aesop(add norm-200(by
  have h (a:ℂ) (ha:0<(a*m).re):0<(a*c*(conj c*m)).re:=by
   rw[show a*c*(conj c*m)=(Complex.normSq c:ℂ)*(a*m)by rw[<-Complex.mul_conj]; ring,Complex.re_ofReal_mul]
   exact mul_pos (Complex.normSq_pos.2 hc) ha
  exact⟨_,hu ▸ h a ha,hv ▸ h b hb⟩))
lemma XX {u v c:ℂ}{a b:ℝ}(hc:c≠0)(ha:0<a)(hb:0<b)(hu:u=a*c)(hv:v=b*c):Nr u v:=pq a b 1 hc (by rwa [mul_one]) (by rwa [mul_one]) hu hv
end OMA.Z0.TK
namespace OMA.Z0.PC
open OMA.Z0.Cm OMA.Z0.TK OMA.S_mo_291250 Set
open scoped ComplexConjugate unitInterval
lemma tS {z:ℂ× ℂ}(hz:z≠0):Q8 z≠0:=by
 aesop(add norm-200(by
  intro h
  obtain⟨h1,h2⟩:=Prod.ext_iff.1 h
  simp only[Q8,Prod.fst_zero,Prod.snd_zero]at h1 h2
  apply hz
  rcases mul_eq_zero.1 h1 with h1 | h1 <;> rw[h1]at h2 <;> simp at h2 <;> exact Prod.ext (by simp[h1,h2]) (by simp[h1,h2])))
lemma tT {z:ℂ× ℂ}(hz:z≠0):Q9 z≠0:=by
 aesop(add norm-200(by
  intro h
  obtain⟨h1,h2⟩:=Prod.ext_iff.1 h
  simp only[Q9,Prod.fst_zero,Prod.snd_zero,map_eq_zero]at h1 h2
  apply hz
  rcases mul_eq_zero.1 h1 with h1 | h1 <;> rw[h1]at h2 <;> simp at h2 <;> exact Prod.ext (by simp[h1,h2]) (by simp[h1,h2])))
def cF:C(X0,X0):=⟨fun z=>⟨Q8 z.1,tS z.2⟩,by unfold Q8; fun_prop⟩
def cG:C(X0,X0):=⟨fun z=>⟨Q9 z.1,tT z.2⟩,by unfold Q9; fun_prop⟩
lemma tU (z z':X0)(h:orb 1 z z'):orb 2 (cF z) (cF z'):=by
 aesop(add norm-200(by
  obtain⟨w,hw,h⟩:=h
  have h3:conj w^3=(w^2)^2:=by rw[K6 hw,<-pow_mul,<-pow_mul,WD hw]
  refine⟨w^2,by rw[<-pow_mul,mul_comm,pow_mul,hw,one_pow],?_⟩
  change Q8 z'.1=(w^2*(z.1.1*z.1.2),(w^2)^2*(z.1.1^4+conj z.1.2^3))
  rw[h,pow_one]
  exact Prod.ext (by rw[pow_two,mul_mul_mul_comm]; rfl) (by rw[mul_add,<-h3,<-mul_pow,h3,<-map_mul,<-pow_mul,<-mul_pow]; rfl)))
lemma tV (z z':X0)(h:orb 2 z z'):orb 1 (cG z) (cG z'):=by
 aesop(add norm-200(by
  obtain⟨w,hw,h⟩:=h
  have h3:conj w^3=w^4:=by rw[K6 hw,<-pow_mul,WD hw]
  refine⟨w^4,by rw[<-pow_mul,mul_comm,pow_mul,hw,one_pow],?_⟩
  change Q9 z'.1=(w^4*conj (z.1.1*z.1.2),(w^4)^1*(conj z.1.1^3+z.1.2^2))
  rw[h,pow_one]
  exact Prod.ext (by rw[<-h3,<-map_pow,<-map_mul,pow_succ' w 2,mul_mul_mul_comm]; rfl) (by rw[mul_add,<-h3,<-mul_pow,h3,<-map_mul,pow_mul w 2 2,<-mul_pow]; rfl)))
lemma tW (e:ℕ):IsOpenQuotientMap (Quotient.mk (orb e)):=by
 aesop(add norm-200(by
  refine⟨Quotient.mk_surjective,continuous_quotient_mk',fun U hU=>?_⟩
  change IsOpen (Quotient.mk (orb e) ⁻¹' (Quotient.mk (orb e) '' U))
  have hn:∀w:{w:ℂ // w^7=1},w.1≠0:=fun w h=>by have:=w.2; rw[h]at this; norm_num at this
  have:Quotient.mk (orb e) ⁻¹' (Quotient.mk (orb e) '' U)=⋃w:{w:ℂ // w^7=1},(fun z:X0=>(⟨(w.1*z.1.1,w.1^e*z.1.2),fun h=>z.2 (by
   obtain⟨h1,h2⟩:=Prod.ext_iff.1 h
   exact Prod.ext ((mul_eq_zero.1 h1).resolve_left (hn w)) ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (hn w))))⟩:X0)) ⁻¹' U:=by
   ext z
   simp only[mem_preimage,mem_image,mem_iUnion]
   constructor
   ·rintro⟨u,hu,h⟩
    obtain⟨w,hw,h⟩:=(orb e).symm (Quotient.exact h)
    refine⟨⟨w,hw⟩,?_⟩
    convert hu using 1
    exact Subtype.ext h.symm
   ·rintro⟨w,h⟩
    exact⟨_,h,Quotient.sound ((orb e).symm ⟨w.1,w.2,rfl⟩)⟩
  rw[this]
  exact isOpen_iUnion fun w=>hU.preimage (by fun_prop)))
lemma descend {e:ℕ}{F:ℂ× ℂ->ℂ× ℂ}(h:EqId e F)(φ:C(Lq e,Lq e))(hφ:∀z u:X0,u.1=F z.1->φ (Quotient.mk _ z)=Quotient.mk _ u):φ.Homotopic (ContinuousMap.id _):=by
 aesop(add norm-200(by
  obtain⟨H,h0,h1,h2⟩:=h
  have hq:IsOpenQuotientMap (Prod.map id (Quotient.mk (orb e)):I×X0->I×Lq e):=IsOpenQuotientMap.id.prodMap (tW e)
  let K:I×Lq e->Lq e:=fun p=>Quotient.liftOn p.2 (fun z=>Quotient.mk (orb e) (H (p.1,z))) fun z z' ⟨w,hw,hz⟩=>Quotient.sound ⟨w,hw,h2 p.1 z z' w hw hz⟩
  have hK:Continuous K:=by
   rw[hq.isQuotientMap.continuous_iff]
   exact continuous_quotient_mk'.comp H.continuous
  refine ContinuousMap.Homotopic.symm ⟨⟨⟨K,hK⟩,fun q=>?_,fun q=>?_⟩⟩
  ·induction q using Quotient.inductionOn with
   | _ z=>exact congrArg (Quotient.mk _) (h0 z)
  ·induction q using Quotient.inductionOn with
   | _ z=>exact(hφ z _ (h1 z)).symm))
lemma tX (h1:EqId 1 (fun z=>Q9 (Q8 z)))(h2:EqId 2 (fun w=>Q8 (Q9 w))):Nonempty (ContinuousMap.HomotopyEquiv (Lq 1) (Lq 2)):=by
 aesop(add norm-200(by
  let φ:C(Lq 1,Lq 2):=⟨Quotient.map cF fun z z' h=>tU z z' h,continuous_quot_lift _ (continuous_quotient_mk'.comp cF.continuous)⟩
  let ψ:C(Lq 2,Lq 1):=⟨Quotient.map cG fun z z' h=>tV z z' h,continuous_quot_lift _ (continuous_quotient_mk'.comp cG.continuous)⟩
  refine⟨⟨φ,ψ,descend h1 _ fun z u hu=>?_,descend h2 _ fun z u hu=>?_⟩⟩
  ·exact congrArg (Quotient.mk (orb 1)) (Subtype.ext hu.symm:cG (cF z)=u)
  ·exact congrArg (Quotient.mk (orb 2)) (Subtype.ext hu.symm:cF (cG z)=u)))
def fp (r s:ℝ):ℝ:=max (s^3-r^4) 0
def fq (r s:ℝ):ℝ:=max (r^4-s^3) 0
def fk (r s:ℝ):ℝ:=max (fp r s*s^3-r^3) 0
def fn (r s:ℝ):ℝ:=max (fq r s*r^5-s^3) 0
def fb (r s:ℝ):ℝ:=max (s^3-fq r s*r^5) 0
def A0 (z:ℂ× ℂ):ℂ:=conj (z.1*z.2*(z.1^4+conj z.2^3))
def B0 (z:ℂ× ℂ):ℂ:=conj (z.1*z.2)^3+(z.1^4+conj z.2^3)^2
def B1 (z:ℂ× ℂ):ℂ:=conj z.1^3*conj z.2^3+((fp ‖z.1‖ ‖z.2‖:ℂ)*conj z.2^6+(fq ‖z.1‖ ‖z.2‖:ℂ)*z.1^8)
def A1 (z:ℂ× ℂ):ℂ:=(fp ‖z.1‖ ‖z.2‖:ℂ)*(conj z.1*(z.2^3*conj z.2))+(fq ‖z.1‖ ‖z.2‖:ℂ)*(conj z.1^5*conj z.2)-((fk ‖z.1‖ ‖z.2‖:ℂ)*z.2+(fn ‖z.1‖ ‖z.2‖:ℂ)*z.1)
def B2 (z:ℂ× ℂ):ℂ:=(fb ‖z.1‖ ‖z.2‖:ℂ)*(conj z.1^3*conj z.2^3)+(fn ‖z.1‖ ‖z.2‖:ℂ)*(z.1^2*conj z.2)
def A2 (z:ℂ× ℂ):ℂ:=conj z.1^5*conj z.2-((fb ‖z.1‖ ‖z.2‖:ℂ)*z.2+(fn ‖z.1‖ ‖z.2‖:ℂ)*z.1)
lemma gx:GF 1 1 (fun z=>z.1):=⟨continuous_fst,fun w z _=>by rw[pow_one]⟩
lemma gy:GF 1 1 (fun z=>z.2):=⟨continuous_snd,fun w z _=>rfl⟩
lemma gP:GF 1 4 (fun z=>z.1^4+conj z.2^3):=(gx.pow 4).add ((gy.conj.pow 3).md (k:=4) rfl)
lemma gA0:GF 1 1 A0:=((gx.mul gy).mul gP).conj.md rfl
lemma gB0:GF 1 1 B0:=(((gx.mul gy).conj.pow 3).md (k:=1) rfl).add ((gP.pow 2).md (k:=1) rfl)
lemma Uy:Continuous fun p:ℝ×ℝ=>fp p.1 p.2:=by unfold fp; fun_prop
lemma WG:Continuous fun p:ℝ×ℝ=>fq p.1 p.2:=by unfold fq; fun_prop
lemma tY:Continuous fun p:ℝ×ℝ=>fk p.1 p.2:=by have:=Uy; unfold fk; fun_prop
lemma Uz:Continuous fun p:ℝ×ℝ=>fn p.1 p.2:=by have:=WG; unfold fn; fun_prop
lemma q5:Continuous fun p:ℝ×ℝ=>fb p.1 p.2:=by have:=WG; unfold fb; fun_prop
lemma gx3:GF 1 1 (fun z=>conj z.1^3*conj z.2^3):=((gx.conj.pow 3).mul (gy.conj.pow 3)).md (k:=1) rfl
lemma gx5:GF 1 1 (fun z=>conj z.1^5*conj z.2):=((gx.conj.pow 5).mul gy.conj).md (k:=1) rfl
lemma gx2:GF 1 1 (fun z=>z.1^2*conj z.2):=((gx.pow 2).mul gy.conj).md (k:=1) rfl
lemma gB1:GF 1 1 B1:=gx3.add ((((gy.conj.pow 6).md (k:=1) rfl).Qa Uy).add (((gx.pow 8).md (k:=1) rfl).Qa WG))
lemma gA1:GF 1 1 A1:=((((gx.conj.mul ((gy.pow 3).mul gy.conj)).md (k:=1) rfl).Qa Uy).add (gx5.Qa WG)).sub ((gy.Qa tY).add (gx.Qa Uz))
lemma gB2:GF 1 1 B2:=(gx3.Qa q5).add (gx2.Qa Uz)
lemma gA2:GF 1 1 A2:=gx5.sub ((gy.Qa q5).add (gx.Qa Uz))
lemma gS:GF 1 1 (fun z=>-(z.1+z.2)):=(gx.add gy).neg
lemma ax0 {s:ℝ}(hs:0<s):fp 0 s=s^3/\fq 0 s=0/\fk 0 s=s^3*s^3/\fn 0 s=0/\fb 0 s=s^3:=by
 aesop(add norm-200(by
  have h:=pow_pos hs 3
  have e1:fp 0 s=s^3:=by rw[fp,zero_pow four_ne_zero,sub_zero,max_eq_left h.le]
  have e2:fq 0 s=0:=by rw[fq,zero_pow four_ne_zero,zero_sub,max_eq_right (neg_nonpos.2 h.le)]
  exact⟨e1,e2,by rw[fk,e1,zero_pow three_ne_zero,sub_zero,max_eq_left (mul_pos h h).le],by rw[fn,e2,zero_mul,zero_sub,max_eq_right (neg_nonpos.2 h.le)],by rw[fb,e2,zero_mul,sub_zero,max_eq_left h.le]⟩))
lemma ay0 {r:ℝ}(hr:0<r):fp r 0=0/\fq r 0=r^4/\fk r 0=0/\fn r 0=r^4*r^5/\fb r 0=0:=by
 aesop(add norm-200(by
  have h:=pow_pos hr 4
  have h':=mul_pos h (pow_pos hr 5)
  have e1:fp r 0=0:=by rw[fp,zero_pow three_ne_zero,zero_sub,max_eq_right (neg_nonpos.2 h.le)]
  have e2:fq r 0=r^4:=by rw[fq,zero_pow three_ne_zero,sub_zero,max_eq_left h.le]
  exact⟨e1,e2,by rw[fk,e1,zero_mul,zero_sub,max_eq_right (neg_nonpos.2 (pow_pos hr 3).le)],by rw[fn,e2,zero_pow three_ne_zero,sub_zero,max_eq_left h'.le],by rw[fb,e2,zero_pow three_ne_zero,zero_sub,max_eq_right (neg_nonpos.2 h'.le)]⟩))
lemma regions {r s:ℝ}(hr:0<r)(hs:0<s):(r^4<=s^3/\fp r s=s^3-r^4/\fq r s=0/\fn r s=0/\0<fb r s)\/(s^3<r^4/\fp r s=0/\0<fq r s/\fk r s=0/\(0<fn r s/\fn r s=fq r s*r^5-s^3/\fb r s=0\/fn r s=0/\fq r s*r^5<=s^3/\fb r s=s^3-fq r s*r^5)):=by
 aesop(add norm-200(by
  have h3:=pow_pos hs 3
  rcases le_or_gt (r^4) (s^3)with h | h
  ·have e2:fq r s=0:=max_eq_right (sub_nonpos.2 h)
   exact .inl ⟨h,max_eq_left (sub_nonneg.2 h),e2,by rw[fn,e2,zero_mul,zero_sub,max_eq_right (neg_nonpos.2 h3.le)],by rwa [fb,e2,zero_mul,sub_zero,max_eq_left h3.le]⟩
  ·have e1:fp r s=0:=max_eq_right (sub_nonpos.2 h.le)
   refine .inr ⟨h,e1,lt_max_of_lt_left (sub_pos.2 h),by rw[fk,e1,zero_mul,zero_sub,max_eq_right (neg_nonpos.2 (pow_pos hr 3).le)],?_⟩
   rcases lt_or_ge (s^3) (fq r s*r^5)with h1 | h1
   ·have e:=max_eq_left (sub_pos.2 h1).le
    exact .inl ⟨lt_max_of_lt_left (sub_pos.2 h1),e,max_eq_right (sub_nonpos.2 h1.le)⟩
   ·exact .inr ⟨max_eq_right (sub_nonpos.2 h1),h1,max_eq_left (sub_nonneg.2 h1)⟩))
structure Cj (x X:ℂ) (r:ℝ):Prop where
 pos:0<r
 m:(r:ℂ)^2=x*X
 n:‖x‖=r
 N:‖X‖=r
lemma ZM {x:ℂ}(hx:x≠0):Cj x (conj x) ‖x‖:=⟨norm_pos_iff.2 hx,by
 rw[Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow],rfl,
 Complex.norm_conj x⟩
section
variable {x X y Y:ℂ} {r s:ℝ}
lemma Cj.ne (h:Cj x X r):x≠0/\X≠0:=⟨norm_pos_iff.1 (h.n ▸ h.pos),norm_pos_iff.1 (h.N ▸ h.pos)⟩
lemma tZ {u U V y Y b:ℂ}(h:V*U*Y=b*y):u*U*(b*(V*(Y*(Y*Y))))=b*b*(y*Y)*(u*Y):=by
 aesop(add norm-200(by
  calc _=V*U*Y*(b*u*Y*Y):=by ac_rfl
   _=_:=by rw[h]; ac_rfl))
lemma S0 {u v x X y Y q n:ℂ}(h:q*(v*u*y)=n*X):x*X*(n*(u*Y))=y*Y*(q*(v*u*(x*u))):=by
 aesop(add norm-200(by
  calc _=n*X*(x*u*Y):=by ac_rfl
   _=_:=by rw[<-h]; ac_rfl))
lemma S3 (X y Y:ℂ):X*Y*(X^4+y^3)=X^5*Y+X*(y^3*Y):=by
 aesop(add norm-200(by
  rw[mul_add,pow_succ X 4]; exact congrArg₂ _ (by ac_rfl) (by ac_rfl)))
lemma S4 (hx:Cj x X r)(hy:Cj y Y s):‖X^5*Y‖=r*s*r^4/\‖X*(y^3*Y)‖=r*s*s^3:=by
 aesop(add norm-200(by
  simp only[norm_mul,norm_pow,hx.N,hy.n,hy.N]
  exact⟨by rw[pow_succ',mul_right_comm],by rw[mul_assoc,mul_comm s]⟩))
lemma n1 (hx:Cj x X r)(hy:Cj y Y s){q:ℝ}(hq:0<=q)(h:X^3*Y^3+q*x^8=0):q*r^5=s^3:=by
 aesop(add norm-200(by
  have h:=congrArg norm (eq_neg_of_add_eq_zero_left h)
  simp only[norm_neg,norm_mul,norm_pow,hx.n,hx.N,hy.N,Complex.norm_real,Real.norm_of_nonneg hq]at h
  exact mul_left_cancel₀ (pow_pos hx.pos 3).ne' (by rw[h,pow_add r 3 5,mul_left_comm])))
lemma n2 (hx:Cj x X r)(hy:Cj y Y s){p:ℝ}(hp:0<=p)(h:X^3*Y^3+p*Y^6=0):p*s^3=r^3:=by
 aesop(add norm-200(by
  have h:=congrArg norm (eq_neg_of_add_eq_zero_left h)
  simp only[norm_neg,norm_mul,norm_pow,hx.N,hy.N,Complex.norm_real,Real.norm_of_nonneg hp]at h
  exact mul_right_cancel₀ (pow_pos hy.pos 3).ne' (by rw[h,pow_add s 3 3,mul_assoc])))
lemma t3a (hx:Cj x X r)(hy:Cj y Y s){q n:ℝ}(hq:0<q)(hn:s^3<q*r^5)(h:(q:ℂ)*(x^5*y)=n*X):Nr (q*x^8+X^3*Y^3) (n*(x^2*Y)):=by
 aesop(add norm-200(by
  refine np (pow_pos hx.pos 2) (pow_pos hy.pos 2) ?_ ?_
  ·simp only[norm_mul,norm_pow,hx.n,hx.N,hy.N,Complex.norm_real,Real.norm_of_nonneg hq.le]
   rw[pow_add r 3 5,mul_left_comm]
   exact mul_lt_mul_of_pos_left hn (pow_pos hx.pos 3)
  ·rw[Complex.ofReal_pow,Complex.ofReal_pow,hx.m,hy.m]
   rw[pow_add x 3 2]at h
   rw[S0 h,<-pow_succ',<-pow_add,<-pow_add]))
lemma t3b (hx:Cj x X r)(hy:Cj y Y s){p k b:ℝ}(hp:0<=p)(hk:0<=k)(hb:0<b)(h:(p:ℂ)*(X*(y^3*Y))=k*y):Nr (X^3*Y^3+p*Y^6) (b*(X^3*Y^3)):=by
 aesop(add norm-200(by
  have hc:=pow_ne_zero 3 hy.ne.2
  rcases hp.eq_or_lt with rfl | hp
  ·exact XX (mul_ne_zero (pow_ne_zero 3 hx.ne.2) hc) one_pos hb (by rw[Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_one,one_mul]) rfl
  ·have h2:=pow_pos hy.pos 2
   have hd:=mul_pos hp (pow_pos h2 3)
   have e:X=((k*s^2/(p*(s^2)^3):ℝ):ℂ)*Y:=by
    rw[Complex.ofReal_div,div_mul_eq_mul_div,eq_div_iff (Complex.ofReal_ne_zero.2 hd.ne')]
    simp only[Complex.ofReal_mul,Complex.ofReal_pow,hy.m]
    calc _=p*(X*(y^3*Y))*(Y*Y):=by rw[mul_pow,pow_succ' Y 2,pow_two]; ac_rfl
     _=_:=by rw[h]; ac_rfl
   have hj:=div_nonneg (mul_nonneg hk h2.le) hd.le
   generalize k*s^2/(p*(s^2)^3)=j at *
   have hj:=pow_pos (hj.lt_of_ne fun h0=>hx.ne.2 (by rw[e,<-h0,Complex.ofReal_zero,zero_mul])) 3
   have e3:X^3=((j^3:ℝ):ℂ)*Y^3:=by rw[Complex.ofReal_pow,<-mul_pow,<-e]
   refine XX (mul_ne_zero hc hc) (add_pos hj hp) (mul_pos hb hj) ?_ ?_
   ·rw[e3,Complex.ofReal_add,add_mul,mul_assoc,<-pow_add]
   ·rw[e3,Complex.ofReal_mul,mul_assoc,mul_assoc]))
lemma t5 (hx:Cj x X r)(hy:Cj y Y s){b:ℝ}(hb:0<b)(h:X^5*Y=b*y):Nr (x^2*Y) (b*(X^3*Y^3)):=by
 aesop(add norm-200(by
  have hc:=norm_pos_iff.2 (mul_ne_zero (pow_ne_zero 2 hx.ne.1) hy.ne.2)
  have:=np (c:=x^2*Y) (V:=0) (v:=(b:ℂ)*(X^3*Y^3)) (pow_pos (pow_pos hx.pos 2) 2) (mul_pos (mul_pos hb hb) (pow_pos hy.pos 2)) (by rwa [norm_zero]) (by
   rw[pow_add X 3 2]at h
   simp only[Complex.ofReal_mul,Complex.ofReal_pow,hx.m,hy.m,mul_pow,pow_succ' Y 2,pow_two Y]
   exact tZ h)
  rwa [add_zero]at this))
end
lemma K7 {y:ℂ}(hz:((0:ℂ),y)≠0):y≠0:=fun h=>hz (by rw[h]; rfl)
lemma st1 (z:ℂ× ℂ)(hz:z≠0)(h:A0 z=0):Nr (B0 z) (B1 z):=by
 aesop(add norm-200(by
  obtain⟨x,y⟩:=z
  by_cases hx:x=0
  ·subst hx
   have hy:=ZM (K7 hz)
   obtain⟨e1,e2,-⟩:=ax0 hy.pos
   refine XX (c:=conj y^6) (pow_ne_zero _ hy.ne.2) one_pos (pow_pos hy.pos 3) ?_ ?_
   ·simp[B0,<-pow_mul]
   ·simp[B1,e1,e2]
  by_cases hy:y=0
  ·subst hy
   have hx:=ZM hx
   obtain⟨e1,e2,-⟩:=ay0 hx.pos
   refine XX (c:=x^8) (pow_ne_zero _ hx.ne.1) one_pos (pow_pos hx.pos 4) ?_ ?_
   ·simp[B0,<-pow_mul]
   ·simp[B1,e1,e2]
  have hP:x^4+conj y^3=0:=by simpa only[A0,map_eq_zero,mul_eq_zero,hx,hy,false_or]using h
  have hn:‖x‖^4=‖y‖^3:=by
   have:=congrArg norm (eq_neg_of_add_eq_zero_left hP)
   simpa only[norm_neg,norm_pow,Complex.norm_conj]using this
  have:B0 (x,y)=B1 (x,y):=by
   simp only[B0,B1,fp,fq,hP,hn,sub_self,max_self,map_mul,mul_pow,Complex.ofReal_zero,zero_mul,add_zero,zero_pow two_ne_zero]
  rw[<-this]
  refine Nr.rfl ?_
  simp[B0,hP,hx,hy]))
lemma st2 (z:ℂ× ℂ)(hz:z≠0)(h:B1 z=0):Nr (A0 z) (A1 z):=by
 aesop(add norm-200(by
  obtain⟨x,y⟩:=z
  by_cases hx:x=0
  ·subst hx
   have hy:=K7 hz
   obtain⟨e1,e2,-⟩:=ax0 (ZM hy).pos
   simp[B1,e1,e2,hy]at h
  by_cases hy:y=0
  ·subst hy
   obtain⟨e1,e2,-⟩:=ay0 (ZM hx).pos
   simp[B1,e1,e2,hx]at h
  have hx:=ZM hx
  have hy:=ZM hy
  have e:A0 (x,y)=conj x^5*conj y+conj x*(y^3*conj y):=by simp only[A0,map_mul,map_add,map_pow,Complex.conj_conj,S3]
  obtain⟨q6,q7⟩:=S4 hx hy
  have YF:=mul_pos hx.pos hy.pos
  rw[e]
  rcases regions hx.pos hy.pos with⟨l,e1,e2,e3,-⟩ | ⟨l,e1,e2,e3,e4⟩
  ·simp only[B1,e2,Complex.ofReal_zero,zero_mul,add_zero]at h
   have hp:0<=fp ‖x‖ ‖y‖:=le_max_right _ _
   have h:=n2 hx hy hp h
   have e4:fk ‖x‖ ‖y‖=0:=by rw[fk,h,sub_self,max_self]
   have hp:0<fp ‖x‖ ‖y‖:=hp.lt_of_ne fun h0=>by rw[<-h0,zero_mul]at h; exact(pow_pos hx.pos 3).ne h
   simp only[A1,e2,e3,e4,Complex.ofReal_zero,zero_mul,add_zero,sub_zero]
   rw[add_comm]
   refine np one_pos hp ?_ (by rw[Complex.ofReal_one,one_mul])
   rw[q6,q7]
   exact mul_lt_mul_of_pos_left (sub_pos.1 (e1 ▸ hp)) YF
  ·simp only[B1,e1,Complex.ofReal_zero,zero_mul,zero_add]at h
   have h:=n1 hx hy e2.le h
   have e4:fn ‖x‖ ‖y‖=0:=by rw[fn,h,sub_self,max_self]
   simp only[A1,e1,e3,e4,Complex.ofReal_zero,zero_mul,add_zero,zero_add,sub_zero]
   refine np one_pos e2 ?_ (by rw[Complex.ofReal_one,one_mul])
   rw[q6,q7]
   exact mul_lt_mul_of_pos_left l YF))
lemma st3 (z:ℂ× ℂ)(hz:z≠0)(h:A1 z=0):Nr (B1 z) (B2 z):=by
 aesop(add norm-200(by
  obtain⟨x,y⟩:=z
  by_cases hx:x=0
  ·subst hx
   have hy:=K7 hz
   obtain⟨e1,e2,e3,e4,e5⟩:=ax0 (ZM hy).pos
   simp[A1,e2,e3,e4,hy]at h
  by_cases hy:y=0
  ·subst hy
   obtain⟨e1,e2,e3,e4,e5⟩:=ay0 (ZM hx).pos
   simp[A1,e4,hx]at h
  have hx:=ZM hx
  have hy:=ZM hy
  have h:=sub_eq_zero.1 h
  rcases regions hx.pos hy.pos with⟨l,e1,e2,e3,e4⟩ | ⟨l,e1,e2,e3,⟨e4,e5,e6⟩ | ⟨e4,-⟩⟩
  ·simp only[B1,B2,e2,e3,Complex.ofReal_zero,zero_mul,add_zero]at h ⊢
   exact t3b hx hy (le_max_right _ _) (le_max_right _ _) e4 h
  ·simp only[B1,B2,e1,e3,e6,Complex.ofReal_zero,zero_mul,zero_add]at h ⊢
   rw[add_comm]
   refine t3a hx hy e2 (sub_pos.1 (e5 ▸ e4)) ?_
   have:=congrArg conj h
   simpa only[map_mul,map_pow,Complex.conj_conj,Complex.conj_ofReal]using this
  ·simp only[e1,e3,e4,Complex.ofReal_zero,zero_mul,zero_add]at h
   exact absurd h (mul_ne_zero (Complex.ofReal_ne_zero.2 e2.ne') (mul_ne_zero (pow_ne_zero 5 hx.ne.2) hy.ne.2))))
lemma st4 (z:ℂ× ℂ)(hz:z≠0)(h:B2 z=0):Nr (A1 z) (A2 z):=by
 aesop(add norm-200(by
  obtain⟨x,y⟩:=z
  by_cases hx:x=0
  ·subst hx
   have hy:=ZM (K7 hz)
   have hs:=pow_pos hy.pos 3
   obtain⟨e1,e2,e3,e4,e5⟩:=ax0 hy.pos
   refine XX (c:=-y) (neg_ne_zero.2 hy.ne.1) (mul_pos hs hs) hs ?_ ?_
   ·simp[A1,e2,e3,e4]
   ·simp[A2,e4,e5]
  by_cases hy:y=0
  ·subst hy
   have hx:=ZM hx
   have hr:=mul_pos (pow_pos hx.pos 4) (pow_pos hx.pos 5)
   obtain⟨e1,e2,e3,e4,e5⟩:=ay0 hx.pos
   refine XX (c:=-x) (neg_ne_zero.2 hx.ne.1) hr hr ?_ ?_
   ·simp[A1,e4]
   ·simp[A2,e4]
  have hx:=ZM hx
  have hy:=ZM hy
  have h1:=mul_ne_zero (pow_ne_zero 3 hx.ne.2) (pow_ne_zero 3 hy.ne.2)
  rcases regions hx.pos hy.pos with⟨l,e1,e2,e3,e4⟩ | ⟨l,e1,e2,e3,⟨e4,e5,e6⟩ | ⟨e4,-⟩⟩
  ·simp only[B2,e3,Complex.ofReal_zero,zero_mul,add_zero]at h
   exact absurd h (mul_ne_zero (Complex.ofReal_ne_zero.2 e4.ne') h1)
  ·simp only[B2,e6,Complex.ofReal_zero,zero_mul,zero_add]at h
   exact absurd h (mul_ne_zero (Complex.ofReal_ne_zero.2 e4.ne') (mul_ne_zero (pow_ne_zero 2 hx.ne.1) hy.ne.2))
  ·simp only[B2,e4,Complex.ofReal_zero,zero_mul,add_zero]at h
   have e5:=(mul_eq_zero.1 h).resolve_right h1
   refine XX (c:=conj x^5*conj y) (mul_ne_zero (pow_ne_zero 5 hx.ne.2) hy.ne.2) e2 one_pos ?_ ?_
   ·simp only[A1,e1,e3,e4,Complex.ofReal_zero,zero_mul,zero_add,sub_zero]
   ·simp only[A2,e4,e5,Complex.ofReal_zero,zero_mul,zero_add,sub_zero,Complex.ofReal_one,one_mul]))
lemma st5 (z:ℂ× ℂ)(hz:z≠0)(h:A2 z=0):Nr (B2 z) (z.1^2*conj z.2):=by
 aesop(add norm-200(by
  obtain⟨x,y⟩:=z
  by_cases hx:x=0
  ·subst hx
   have hy:=K7 hz
   obtain⟨-,-,-,e4,e5⟩:=ax0 (ZM hy).pos
   simp[A2,e4,e5,hy]at h
  by_cases hy:y=0
  ·subst hy
   obtain⟨-,-,-,e4,e5⟩:=ay0 (ZM hx).pos
   simp[A2,e4,hx]at h
  have hx:=ZM hx
  have hy:=ZM hy
  have h:=sub_eq_zero.1 h
  have h1 (hn:fn ‖x‖ ‖y‖=0):Nr (B2 (x,y)) (x^2*conj y):=by
   simp only[B2,hn,Complex.ofReal_zero,zero_mul,add_zero]at h ⊢
   refine Nr.symm (t5 hx hy ((le_max_right _ _).lt_of_ne fun h0=>?_) h)
   rw[show fb ‖x‖ ‖y‖=0 from h0.symm,Complex.ofReal_zero,zero_mul]at h
   exact mul_ne_zero (pow_ne_zero 5 hx.ne.2) hy.ne.2 h
  rcases regions hx.pos hy.pos with⟨-,-,-,e,-⟩ | ⟨-,-,-,-,⟨e,-,e'⟩ | ⟨e,-⟩⟩
  ·exact h1 e
  ·refine XX (mul_ne_zero (pow_ne_zero 2 hx.ne.1) hy.ne.2) e one_pos ?_ (by rw[Complex.ofReal_one,one_mul])
   simp only[B2,e',Complex.ofReal_zero,zero_mul,zero_add]
  ·exact h1 e))
lemma st6 (z:ℂ× ℂ)(hz:z≠0)(h:z.1^2*conj z.2=0):Nr (A2 z) (-(z.1+z.2)):=by
 aesop(add norm-200(by
  obtain⟨x,y⟩:=z
  by_cases hx:x=0
  ·subst hx
   have hy:=ZM (K7 hz)
   obtain⟨-,-,-,e4,e5⟩:=ax0 hy.pos
   exact XX (c:=-y) (neg_ne_zero.2 hy.ne.1) (pow_pos hy.pos 3) one_pos (by simp[A2,e4,e5]) (by simp)
  ·have hy:y=0:=by simpa[hx]using h
   subst hy
   have hx:=ZM hx
   obtain⟨-,-,-,e4,e5⟩:=ay0 hx.pos
   exact XX (c:=-x) (neg_ne_zero.2 hx.ne.1) (mul_pos (pow_pos hx.pos 4) (pow_pos hx.pos 5)) one_pos (by simp[A2,e4]) (by simp)))
lemma ne1 {z:ℂ× ℂ}(hz:z≠0)(h:-(z.1+z.2)=0):z.2=-z.1/\-z.1≠0:=by
 aesop(add norm-200(by
  have h1:=eq_neg_of_add_eq_zero_right (neg_eq_zero.1 h)
  exact⟨h1,fun h0=>hz (Prod.ext (neg_eq_zero.1 h0) (h1.trans h0))⟩))
lemma S5:EqId 1 (fun z=>Q9 (Q8 z)):=by
 aesop(add norm-200(by
  have g4:GF 1 1 (fun z=>Complex.I*z.1):=gx.tQ _
  have n2 {z:ℂ× ℂ} (hz:z≠0) (h:z.2=0):z.1≠0:=fun h0=>hz (Prod.ext h0 h)
  refine Hq.tR (F:=fun z=>(A0 z,B0 z)) <| (Hq.snd gA0 gB0 gB1 st1).trans <| (Hq.fst gA0 gA1 gB1 st2).trans <| (Hq.snd gA1 gB1 gB2 st3).trans <| (Hq.fst gA1 gA2 gB2 st4).trans <| (Hq.snd gA2 gB2 gx2 st5).trans <| (Hq.fst gA2 gS gx2 st6).trans <| (Hq.snd gS gx2 gx.neg fun z hz h=>?_).trans <| (Hq.snd gS gx.neg gy fun z hz h=>?_).trans <| (Hq.fst gS gx.neg gy fun z hz h=>?_).trans <| (Hq.fst gx.neg g4 gy fun z hz h=>?_).trans <| Hq.fst g4 gx gy fun z hz h=>?_
  ·obtain⟨h1,h2⟩:=ne1 hz h
   have hx:=ZM (neg_ne_zero.1 h2)
   refine XX h2 (pow_pos hx.pos 2) one_pos ?_ (by rw[Complex.ofReal_one,one_mul])
   rw[h1,map_neg,Complex.ofReal_pow,hx.m]; ring
  ·obtain⟨h1,h2⟩:=ne1 hz h
   rw[h1]; exact Nr.rfl h2
  ·rw[h,add_zero]; exact Nr.rfl (neg_ne_zero.2 (n2 hz h))
  ·exact pq (-1) Complex.I (-1-Complex.I) (n2 hz h) (by simp) (by simp) (neg_one_mul _).symm rfl
  ·exact pq Complex.I 1 (1-Complex.I) (n2 hz h) (by simp) (by simp) rfl (one_mul _).symm))
end OMA.Z0.PC
namespace OMA.Z0.PD
open OMA.Z0.Cm OMA.S_mo_291250 ContinuousMap ComplexConjugate
def Eqv (e:ℕ)(F:C(X0,X0)):Prop:=∀(z z':X0) (w:ℂ),w^7=1->z'.1=(w*z.1.1,w^e*z.1.2)->(F z').1=(w*(F z).1.1,w^e*(F z).1.2)
structure Good (e:ℕ) (A B:ℂ× ℂ->ℂ):Prop where
 cA:Continuous A
 cB:Continuous B
 nz:∀z,z≠0->A z=0->B z≠0
 eA:∀w z1 z2,w^7=1->A (w*z1,w^e*z2)=w*A (z1,z2)
 eB:∀w z1 z2,w^7=1->B (w*z1,w^e*z2)=w^e*B (z1,z2)
def Good.map {e:ℕ}{A B:ℂ× ℂ->ℂ}(h:Good e A B):C(X0,X0):=⟨fun z=>⟨(A z.1,B z.1),fun h0=>h.nz z.1 z.2 (Prod.ext_iff.1 h0).1 (Prod.ext_iff.1 h0).2⟩,((h.cA.comp continuous_subtype_val).prodMk (h.cB.comp continuous_subtype_val)).subtype_mk _⟩
lemma lw (a b w u v:ℂ):a*(w*u)+b*(w*v)=w*(a*u+b*v):=by rw[mul_add,mul_left_comm w,mul_left_comm w]
lemma seg {e:ℕ}{A B A' B':ℂ× ℂ->ℂ}(h:Good e A B)(h':Good e A' B')(hs:∀z,z≠0->∀s:ℝ,0<=s->s<=1->(1-s:ℂ)*A z+s*A' z=0->(1-s:ℂ)*B z+s*B' z≠0):HomotopicWith h.map h'.map (Eqv e):=by
 aesop(add norm-200(by
  have c1:Continuous fun p:unitInterval×X0=>((p.1:ℝ):ℂ):=Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have c2:Continuous fun p:unitInterval×X0=>p.2.1:=continuous_subtype_val.comp continuous_snd
  refine⟨⟨⟨⟨fun p=>⟨((1-((p.1:ℝ):ℂ))*A p.2.1+((p.1:ℝ):ℂ)*A' p.2.1,(1-((p.1:ℝ):ℂ))*B p.2.1+((p.1:ℝ):ℂ)*B' p.2.1),fun h0=>
   hs p.2.1 p.2.2 p.1 p.1.2.1 p.1.2.2 (Prod.ext_iff.1 h0).1 (Prod.ext_iff.1 h0).2⟩,?_⟩,?_,?_⟩,?_⟩⟩
  ·exact((((continuous_const.sub c1).mul (h.cA.comp c2)).add (c1.mul (h'.cA.comp c2))).prodMk (((continuous_const.sub c1).mul (h.cB.comp c2)).add (c1.mul (h'.cB.comp c2)))).subtype_mk _
  ·intro z
   apply Subtype.ext
   simp[Good.map]
  ·intro z
   apply Subtype.ext
   simp[Good.map]
  ·intro t z z' w hw hz
   simp only[ContinuousMap.coe_mk,hz,h.eA w _ _ hw,h'.eA w _ _ hw,h.eB w _ _ hw,h'.eB w _ _ hw]
   exact Prod.ext (lw _ _ _ _ _) (lw _ _ _ _ _)))
lemma q8 {u v:ℂ}{s:ℝ}(h0:0<=s)(h1:s<=1)(h:0<(u*conj v).re):(1-s:ℂ)*u+s*v≠0:=by
 aesop(add norm-200(by
  intro h2
  have hv:0<Complex.normSq v:=Complex.normSq_pos.2 (by rintro rfl; simp at h)
  have h3:=congrArg (fun z=>(z*conj v).re) h2
  rw[<-Complex.ofReal_one,<-Complex.ofReal_sub,add_mul,mul_assoc,mul_assoc,Complex.mul_conj,zero_mul,Complex.zero_re,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re]at h3
  rcases h0.eq_or_lt with rfl | h0
  ·rw[sub_zero,one_mul,zero_mul,add_zero]at h3
   exact h.ne' h3
  ·exact(add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) h.le) (mul_pos h0 hv)).ne' h3))
lemma UA {e:ℕ}{A B B':ℂ× ℂ->ℂ}(h:Good e A B)(c:Continuous B')(q:∀w z1 z2,w^7=1->B' (w*z1,w^e*z2)=w^e*B' (z1,z2))(hz:∀z,z≠0->A z=0->0<(B z*conj (B' z)).re):∃h':Good e A B',HomotopicWith h.map h'.map (Eqv e):=⟨⟨h.cA,c,fun z h1 h2 h3=>by simpa[h3]using hz z h1 h2,h.eA,q⟩,seg _ _ fun z h1 s h2 h3 h4=>q8 h2 h3 (hz z h1 (by linear_combination h4))⟩
lemma UB {e:ℕ}{A A' B:ℂ× ℂ->ℂ}(h:Good e A B)(c:Continuous A')(q:∀w z1 z2,w^7=1->A' (w*z1,w^e*z2)=w*A' (z1,z2))(hz:∀z,z≠0->B z=0->0<(A z*conj (A' z)).re):∃h':Good e A' B,HomotopicWith h.map h'.map (Eqv e):=⟨⟨c,h.cB,fun z h1 h2 h3=>by simpa[h2]using hz z h1 h3,q,h.eB⟩,seg _ _ fun z h1 s h2 h3 h4 h5=>q8 h2 h3 (hz z h1 (by linear_combination h5)) h4⟩
lemma K5 {w:ℂ}(hw:w^7=1):‖w‖=1:=Complex.norm_eq_one_of_pow_eq_one hw (by norm_num)
lemma K6 {w:ℂ}(hw:w^7=1):conj w=w^6:=by
 aesop(add norm-200(by
  have h1:w*conj w=1:=by rw[Complex.mul_conj,Complex.normSq_eq_norm_sq,K5 hw,one_pow,Complex.ofReal_one]
  rw[<-one_mul (conj w),<-hw,pow_succ,mul_assoc,h1,mul_one]))
def pp (z:ℂ× ℂ):ℝ:=‖z.1‖^3
def qq (z:ℂ× ℂ):ℝ:=‖z.2‖^2
def A0 (z:ℂ× ℂ):ℂ:=conj z.1*conj z.2*(conj z.1^3+z.2^2)
def B0 (z:ℂ× ℂ):ℂ:=(conj z.1*conj z.2)^4+(z.1^3+conj z.2^2)^3
def Af (p q:ℝ)(x y:ℂ):ℂ:=(max 0 (q-4*p):ℝ)*conj y^3+(max 0 (2*q-p):ℝ)*(conj x*y)+(max 0 (2*p-q):ℝ)*(conj x^4*conj y)+(max 0 (p-4*q):ℝ)*(Complex.I*x)
def Bf (p q:ℝ)(x y:ℂ):ℂ:=(max 0 (q-2*p):ℝ)*conj y^6+(max 0 (4*p-q):ℝ)*((max 0 (4*q-p):ℝ)*(conj x*conj y)^4)+(max 0 (p-2*q):ℝ)*x^9
def A1 (z:ℂ× ℂ):ℂ:=Af (pp z) (qq z) z.1 z.2
def B1 (z:ℂ× ℂ):ℂ:=Bf (pp z) (qq z) z.1 z.2
def B2 (z:ℂ× ℂ):ℂ:=-(conj z.1*conj z.2^2)
def A2 (z:ℂ× ℂ):ℂ:=conj z.2^3+Complex.I*z.1
lemma q9 (w:ℂ)(z1 z2:ℂ)(hw:w^7=1):pp (w*z1,w^2*z2)=pp (z1,z2):=by simp[pp,K5 hw]
lemma qa (w:ℂ)(z1 z2:ℂ)(hw:w^7=1):qq (w*z1,w^2*z2)=qq (z1,z2):=by simp[qq,K5 hw]
lemma qb:Continuous pp:=by unfold pp; fun_prop
lemma qc:Continuous qq:=by unfold qq; fun_prop
lemma red {w:ℂ}(hw:w^7=1)(k r:ℕ):w^(7*k+r)=w^r:=by rw[pow_add,pow_mul,hw,one_pow,one_mul]
lemma c1 {w:ℂ}(hw:w^7=1)(x:ℂ):conj (w*x)=w^6*conj x:=by rw[map_mul,K6 hw]
lemma c2 {w:ℂ}(hw:w^7=1)(y:ℂ):conj (w^2*y)=w^5*conj y:=by
 aesop(add norm-200(by
  rw[map_mul,map_pow,K6 hw,<-pow_mul,show w^(6*2)=w^5 from red hw 1 5]))
lemma pw {w:ℂ}(hw:w^7=1)(m n r k:ℕ)(h:m*n=7*k+r)(u:ℂ):(w^m*u)^n=w^r*u^n:=by rw[mul_pow,<-pow_mul,h,red hw]
lemma qm {w:ℂ}(hw:w^7=1)(m n r k:ℕ)(h:m+n=7*k+r)(u v:ℂ):w^m*u*(w^n*v)=w^r*(u*v):=by rw[mul_mul_mul_comm,<-pow_add,h,red hw]
lemma UC {u v:ℂ}{r:ℝ}(hr:0<r)(hv:v≠0)(h:u=r*v):0<(u*conj v).re:=by
 aesop(add norm-200(by
  rw[h,mul_assoc,Complex.mul_conj,<-Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_pos hr (Complex.normSq_pos.2 hv)))
lemma WH {u v:ℂ}{r:ℝ}(hr:0<r)(hu:u≠0)(h:v=r*u):0<(u*conj v).re:=by
 aesop(add norm-200(by
  rw[h,map_mul,Complex.conj_ofReal,mul_left_comm,Complex.mul_conj,<-Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_pos hr (Complex.normSq_pos.2 hu)))
lemma k0 {r:ℝ}(h:r<=0)(z:ℂ):((max 0 r:ℝ):ℂ)*z=0:=by rw[max_eq_left h,Complex.ofReal_zero,zero_mul]
lemma kp {r:ℝ}(h:0<r):0< max 0 r:=lt_max_of_lt_right h
lemma kn {r:ℝ}{z:ℂ}(h:0<r)(hz:z≠0):((max 0 r:ℝ):ℂ)*z≠0:=mul_ne_zero (Complex.ofReal_ne_zero.2 (kp h).ne') hz
lemma cj {u:ℂ}(h:u≠0):conj u≠0:=(map_ne_zero (starRingEnd ℂ)).2 h
lemma Y5 {x y:ℂ}(hz:(x,y)≠0):0<pp (x,y)\/0<qq (x,y):=by
 aesop(add norm-200(by
  by_cases hx:x=0
  ·exact Or.inr (pow_pos (norm_pos_iff.2 fun h=>hz (Prod.ext hx h)) _)
  ·exact Or.inl (pow_pos (norm_pos_iff.2 hx) _)))
lemma pp0 (z:ℂ× ℂ):0<=pp z:=pow_nonneg (norm_nonneg _) _
lemma qq0 (z:ℂ× ℂ):0<=qq z:=pow_nonneg (norm_nonneg _) _
lemma ne1 {x:ℂ}(h:0<‖x‖^3):x≠0:=fun h0=>by simp[h0]at h
lemma ne2 {x:ℂ}(h:0<‖x‖^2):x≠0:=fun h0=>by simp[h0]at h
lemma pos2 {u v:ℂ}{r s e:ℝ}(hr:0<r)(hs:0<s)(he:0<e)(hu:u≠0)(h:(s:ℂ)*v=r*u):0<(e*u*conj v).re:=by
 aesop(add norm-200(by
  have h1:=WH hr hu h
  rw[map_mul,Complex.conj_ofReal,mul_left_comm,Complex.re_ofReal_mul]at h1
  rw[mul_assoc,Complex.re_ofReal_mul]
  exact mul_pos he ((mul_pos_iff_of_pos_left hs).1 h1)))
lemma a1 (b y X Y:ℂ):b*(y*Y)*-(X*Y^2)=-(b*(X*y))*Y^3:=by ring
lemma a2 (c x X Y:ℂ):(x*X)^7*c^2*-(X*Y^2)=x^7*-(c*(X^4*Y))^2:=by ring
lemma j1 {x y t u:ℂ}{b c e:ℝ}(hb:0<b)(hc:0<c)(he:0<e)(hy:y≠0)(hu:u≠0)(e1:u=t*conj y^3)(h:b*(conj x*y)+c*t=0):0<(e*u*conj (-(conj x*conj y^2))).re:=by
 aesop(add norm-200(by
  refine pos2 hc (mul_pos hb (Complex.normSq_pos.2 hy)) he hu ?_
  rw[e1,<-mul_assoc,eq_neg_of_add_eq_zero_right h,Complex.ofReal_mul,<-Complex.mul_conj]
  exact a1 _ _ _ _))
lemma j2 {x y:ℂ}{c d g:ℝ}(hc:0<c)(hd:0<d)(hg:0<g)(hx:x≠0)(h:c*(conj x^4*conj y)+d*(Complex.I*x)=0):0<(g*x^9*conj (-(conj x*conj y^2))).re:=by
 aesop(add norm-200(by
  refine pos2 (pow_pos hd 2) (mul_pos (pow_pos (Complex.normSq_pos.2 hx) 7) (pow_pos hc 2)) hg (pow_ne_zero 9 hx) ?_
  rw[Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_pow,<-Complex.mul_conj,a2,eq_neg_of_add_eq_zero_left h,neg_sq,mul_pow,mul_pow,Complex.I_sq,neg_one_mul,mul_neg,mul_neg,mul_neg,neg_neg,mul_left_comm,<-pow_add]))
lemma dom {M u v V:ℂ}{b s:ℝ}(hb:0<b)(hs:0<s)(hM:M≠0)(h:‖u‖<‖v‖)(e:M*v=s*V):0<(M*(u+v)*conj (b*V)).re:=by
 aesop(add norm-200(by
  have h1:0<((u+v)*conj v).re:=by
   have h2:=(abs_le.1 (Complex.abs_re_le_norm (u*conj v))).1
   rw[norm_mul,Complex.norm_conj]at h2
   rw[add_mul,Complex.add_re,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,pow_two]
   linarith only[h2,mul_lt_mul_of_pos_right h ((norm_nonneg u).trans_lt h)]
  have h3:(s:ℂ)*(M*(u+v)*conj (b*V))=((b*Complex.normSq M:ℝ):ℂ)*((u+v)*conj v):=by
   have e':=congrArg conj e
   rw[map_mul,map_mul,Complex.conj_ofReal]at e'
   rw[map_mul,Complex.conj_ofReal,mul_left_comm,mul_left_comm _ (b:ℂ),<-e',mul_left_comm (M*(u+v)),mul_mul_mul_comm,Complex.ofReal_mul,<-Complex.mul_conj,mul_assoc (b:ℂ)]
  have h4:=congrArg Complex.re h3
  rw[Complex.re_ofReal_mul,Complex.re_ofReal_mul]at h4
  exact(mul_pos_iff_of_pos_left hs).1 (h4 ▸ mul_pos (mul_pos hb (Complex.normSq_pos.2 hM)) h1)))
lemma t1 {p q:ℝ}(h:2*p<=q)(hp:0<=p)(h0:0<p\/0<q):0<q/\p<2*q/\p<4*q:=by
 aesop(add norm-200(by
  have h1:p<=q:=(le_mul_of_one_le_left hp one_le_two).trans h
  have h2:0<q:=h0.elim (fun h3=>h3.trans_le h1) id
  exact⟨h2,h1.trans_lt (lt_mul_of_one_lt_left h2 one_lt_two),h1.trans_lt (lt_mul_of_one_lt_left h2 (by norm_num))⟩))
lemma t2 {p q:ℝ}(h:4*p<=q)(hp:0<=p):2*p<=q:=(mul_le_mul_of_nonneg_right (by norm_num) hp).trans h
lemma t3 {p q:ℝ}(h:4*p<=q)(hq:0<q):2*p<q:=by linarith only[h,hq]
lemma t4 {p q:ℝ}(h:q<=4*p)(h0:0<p\/0<q):0<p:=h0.elim id fun h1=>pos_of_mul_pos_right (h1.trans_le h) zero_le_four
lemma t5 {p q:ℝ}(h:q<=2*p)(h0:0<p):q<4*p:=h.trans_lt (mul_lt_mul_of_pos_right (by norm_num) h0)
lemma k1 {a b:ℝ}(h:a<=b)(z:ℂ):((max 0 (a-b):ℝ):ℂ)*z=0:=k0 (sub_nonpos.2 h) z
lemma kq {a b:ℝ}(h:a<b):0< max 0 (b-a):=kp (sub_pos.2 h)
lemma km {a b:ℝ}{z:ℂ}(h:a<b)(hz:z≠0):((max 0 (b-a):ℝ):ℂ)*z≠0:=kn (sub_pos.2 h) hz
lemma S6 {p q:ℝ}{x y:ℂ}(hP:‖x‖^3=p)(hQ:‖y‖^2=q)(h0:0<p\/0<q)(h:conj x*conj y*(conj x^3+y^2)=0):0<(((conj x*conj y)^4+(x^3+conj y^2)^3)*conj (Bf p q x y)).re:=by
 aesop(add norm-200(by
  rcases mul_eq_zero.1 h with h1 | h1
  ·rcases mul_eq_zero.1 h1 with h2 | h2
   ·have h3:=(map_eq_zero _).1 h2
    have hp:p=0:=by rw[<-hP,h3,norm_zero,zero_pow three_ne_zero]
    have hq:=h0.resolve_left hp.not_gt
    have l:4*p<=q:=by rw[hp,mul_zero]; exact hq.le
    rw[Bf,k1 l,k1 (t1 (t2 l hp.ge) hp.ge h0).2.1.le,add_zero,add_zero,h2,h3,zero_mul,zero_pow four_ne_zero,zero_pow three_ne_zero,zero_add,zero_add,<-pow_mul]
    exact WH (kq (t3 l hq)) (pow_ne_zero 6 (cj (ne2 (hQ ▸ hq)))) rfl
   ·have h3:=(map_eq_zero _).1 h2
    have hq:q=0:=by rw[<-hQ,h3,norm_zero,zero_pow two_ne_zero]
    have hp:=h0.resolve_right hq.not_gt
    have l:4*q<=p:=by rw[hq,mul_zero]; exact hp.le
    rw[Bf,k1 l,k1 (t1 (t2 l hq.ge) hq.ge h0.symm).2.1.le,mul_zero,zero_add,zero_add,h2,mul_zero,zero_pow four_ne_zero,zero_pow two_ne_zero,zero_add,add_zero,<-pow_mul]
    exact WH (kq (t3 l hp)) (pow_ne_zero 9 (ne1 (hP ▸ hp))) rfl
  ·have h2:=congrArg conj h1
   rw[map_add,map_pow,map_pow,Complex.conj_conj,map_zero]at h2
   have h3:=congrArg norm (eq_neg_of_add_eq_zero_left h1)
   rw[norm_neg,norm_pow,norm_pow,Complex.norm_conj,hP,hQ]at h3
   subst h3
   rw[or_self]at h0
   have l:p<=2*p:=le_mul_of_one_le_left h0.le one_le_two
   have l':=t5 l h0
   rw[Bf,k1 l,k1 l,zero_add,add_zero,h2,zero_pow three_ne_zero,add_zero]
   exact WH (mul_pos (kq l') (kq l')) (pow_ne_zero 4 (mul_ne_zero (cj (ne1 (hP ▸ h0))) (cj (ne2 (hQ ▸ h0))))) (by rw[Complex.ofReal_mul,mul_assoc])))
lemma S7 {p q:ℝ}{x y:ℂ}(hP:‖x‖^3=p)(hQ:‖y‖^2=q)(hp:0<=p)(hq:0<=q)(h0:0<p\/0<q)(h:Bf p q x y=0):0<(conj x*conj y*(conj x^3+y^2)*conj (Af p q x y)).re:=by
 aesop(add norm-200(by
  have hx:0<p->x≠0:=fun h=>ne1 (hP ▸ h)
  have hy:0<q->y≠0:=fun h=>ne2 (hQ ▸ h)
  rcases le_or_gt (4*p) q with c1 | c1
  ·obtain⟨q0,l,-⟩:=t1 (t2 c1 hp) hp h0
   rw[Bf,k1 c1,k1 l.le,add_zero,add_zero]at h
   exact absurd h (km (t3 c1 q0) (pow_ne_zero 6 (cj (hy q0))))
  rcases le_or_gt (4*q) p with c2 | c2
  ·obtain⟨p0,l,-⟩:=t1 (t2 c2 hq) hq h0.symm
   rw[Bf,k1 l.le,k1 c2,mul_zero,zero_add,zero_add]at h
   exact absurd h (km (t3 c2 p0) (pow_ne_zero 9 (hx p0)))
  have hx:=hx (t4 c1.le h0)
  have hy:=hy (t4 c2.le h0.symm)
  have hM:=mul_ne_zero (cj hx) (cj hy)
  have e1:‖conj x^3‖=p:=by rw[norm_pow,Complex.norm_conj,hP]
  have e2:‖y^2‖=q:=by rw[norm_pow,hQ]
  rcases lt_or_ge (2*p) q with c3 | c3
  ·rw[Af,k1 c1.le,k1 c3.le,k1 c2.le,zero_add,add_zero,add_zero]
   refine dom (kq (t1 c3.le hp h0).2.1) (Complex.normSq_pos.2 hy) hM (by rw[e1,e2]; exact(le_mul_of_one_le_left hp one_le_two).trans_lt c3) ?_
   rw[<-Complex.mul_conj,pow_two,mul_mul_mul_comm,mul_comm (conj x*y),mul_comm (conj y) y]
  rcases lt_or_ge (2*q) p with c4 | c4
  ·rw[Af,k1 c1.le,k1 c4.le,k1 c2.le,zero_add,zero_add,add_zero,add_comm (conj x^3)]
   refine dom (kq (t1 c4.le hq h0.symm).2.1) one_pos hM (by rw[e1,e2]; exact(le_mul_of_one_le_left hq one_le_two).trans_lt c4) ?_
   rw[Complex.ofReal_one,one_mul,mul_right_comm,<-pow_succ']
  rw[Bf,k1 c3,k1 c4,zero_add,add_zero]at h
  exact absurd h (km c1 (km c2 (pow_ne_zero 4 hM)))))
lemma S8 {p q:ℝ}{x y:ℂ}(hx:0<p->x≠0)(hy:0<q->y≠0)(hp:0<=p)(hq:0<=q)(h0:0<p\/0<q)(h:Af p q x y=0):0<(Bf p q x y*conj (-(conj x*conj y^2))).re:=by
 aesop(add norm-200(by
  rcases lt_or_ge (4*p) q with c1 | c1
  ·obtain⟨q0,l,l'⟩:=t1 (t2 c1.le hp) hp h0
   rw[Af,k1 (t2 c1.le hp),k1 l'.le,add_zero,add_zero,add_comm]at h
   rw[Bf,k1 c1.le,k1 l.le,add_zero,add_zero]
   exact j1 (kq l) (kq c1) (kq (t3 c1.le q0)) (hy q0) (pow_ne_zero 6 (cj (hy q0))) (pow_add _ 3 3) h
  rcases lt_or_ge (4*q) p with c2 | c2
  ·obtain⟨p0,l,l'⟩:=t1 (t2 c2.le hq) hq h0.symm
   rw[Af,k1 l'.le,k1 (t2 c2.le hq),zero_add,zero_add]at h
   rw[Bf,k1 l.le,k1 c2.le,mul_zero,zero_add,zero_add]
   exact j2 (kq l) (kq c2) (kq (t3 c2.le p0)) (hx p0) h
  have p0:=t4 c1 h0
  have q0:=t4 c2 h0.symm
  have hx:=hx p0
  have hy:=hy q0
  rw[Af,k1 c1,k1 c2,zero_add,add_zero]at h
  rcases le_or_gt (2*p) q with c3 | c3
  ·rw[k1 c3,add_zero]at h
   exact absurd h (km (t1 c3 hp h0).2.1 (mul_ne_zero (cj hx) hy))
  rcases le_or_gt (2*q) p with c4 | c4
  ·rw[k1 c4,zero_add]at h
   exact absurd h (km (t1 c4 hq h0.symm).2.1 (mul_ne_zero (pow_ne_zero 4 (cj hx)) (cj hy)))
  rw[Bf,k1 c3.le,k1 c4.le,zero_add,add_zero,<-mul_assoc,<-Complex.ofReal_mul]
  exact j1 (kq c4) (kq c3) (mul_pos (kq (t5 c3.le p0)) (kq (t5 c4.le q0))) hy (pow_ne_zero 4 (mul_ne_zero (cj hx) (cj hy))) (by rw[mul_pow,mul_assoc,<-pow_succ']) h))
lemma step1:∀z,z≠0->A0 z=0->0<(B0 z*conj (B1 z)).re:=fun _ hz h=>S6 rfl rfl (Y5 hz) h
lemma step2:∀z,z≠0->B1 z=0->0<(A0 z*conj (A1 z)).re:=fun z hz h=>S7 rfl rfl (pp0 z) (qq0 z) (Y5 hz) h
lemma step3:∀z,z≠0->A1 z=0->0<(B1 z*conj (B2 z)).re:=fun z hz h=>S8 ne1 ne2 (pp0 z) (qq0 z) (Y5 hz) h
lemma step4:∀z,z≠0->B2 z=0->0<(A1 z*conj (A2 z)).re:=by
 aesop(add norm-200(by
  rintro⟨x,y⟩ hz h
  have h0:x=0\/y=0:=by simpa[B2]using h
  rcases h0 with rfl | rfl
  ·have h5:pp (0,y)=0:=by simp[pp]
   have h6:=(Y5 hz).resolve_left h5.not_gt
   refine UC (kp h6) (by simpa[A2]using ne2 h6) ?_
   simp[A1,Af,A2,h5,h6.le]
  ·have h5:qq (x,0)=0:=by simp[qq]
   have h6:=(Y5 hz).resolve_right h5.not_gt
   refine UC (kp h6) (by simpa[A2]using ne1 h6) ?_
   simp[A1,Af,A2,h5,h6.le]))
lemma step5:∀z,z≠0->A2 z=0->0<(B2 z*conj (Complex.I*z.2)).re:=by
 aesop(add norm-200(by
  rintro⟨x,y⟩ hz h
  have hx:x≠0:=by
   rintro rfl
   exact hz (Prod.ext rfl (by simpa[A2]using h))
  have e:B2 (x,y)*conj (Complex.I*y)=(Complex.normSq x:ℝ):=by
   simp only[A2,B2]at h ⊢
   rw[map_mul,Complex.conj_I,neg_mul_comm,neg_mul,neg_neg,mul_left_comm,mul_assoc,<-pow_succ,eq_neg_of_add_eq_zero_left h,mul_neg,mul_neg,mul_left_comm (conj x),<-mul_assoc Complex.I,Complex.I_mul_I,neg_one_mul,neg_neg,mul_comm,Complex.mul_conj]
  rw[e]
  exact Complex.normSq_pos.2 hx))
lemma S9:Continuous A1:=by
 have:=qb; have:=qc
 unfold A1 Af; fun_prop
lemma Sa:Continuous B1:=by
 have:=qb; have:=qc
 unfold B1 Bf; fun_prop
lemma Sb:Good 2 A0 B0:=by
 aesop(add norm-200(by
  refine⟨by unfold A0; fun_prop,by unfold B0; fun_prop,fun z h1 h2 h3=>?_,fun w x y hw=>?_,fun w x y hw=>?_⟩
  ·have:=step1 z h1 h2
   rw[h3,zero_mul]at this
   exact lt_irrefl _ this
  ·simp only[A0]
   rw[c1 hw,c2 hw,pw hw 6 3 4 2 rfl,pw hw 2 2 4 0 rfl,<-mul_add,qm hw 6 5 4 1 rfl,qm hw 4 4 1 1 rfl,pow_one]
  ·simp only[B0]
   rw[c1 hw,c2 hw,qm hw 6 5 4 1 rfl,pw hw 4 4 2 2 rfl,mul_pow w,pw hw 5 2 3 1 rfl,<-mul_add,pw hw 3 3 2 1 rfl,<-mul_add]))
lemma Sc:∀w z1 z2,w^7=1->A1 (w*z1,w^2*z2)=w*A1 (z1,z2):=by
 aesop(add norm-200(by
  intro w x y hw
  simp only[A1,Af,q9 w x y hw,qa w x y hw]
  rw[c1 hw,c2 hw,pw hw 5 3 1 2 rfl,qm hw 6 2 1 1 rfl,pw hw 6 4 3 3 rfl,qm hw 3 5 1 1 rfl,pow_one]
  simp only[mul_add,mul_left_comm w]))
lemma Sd:∀w z1 z2,w^7=1->B1 (w*z1,w^2*z2)=w^2*B1 (z1,z2):=by
 aesop(add norm-200(by
  intro w x y hw
  simp only[B1,Bf,q9 w x y hw,qa w x y hw]
  rw[c1 hw,c2 hw,pw hw 5 6 2 4 rfl,qm hw 6 5 4 1 rfl,pw hw 4 4 2 2 rfl,mul_pow w,show w^9=w^2 from red hw 1 2]
  simp only[mul_add,mul_left_comm (w^2)]))
lemma Se:∀w z1 z2,w^7=1->A2 (w*z1,w^2*z2)=w*A2 (z1,z2):=by
 aesop(add norm-200(by
  intro w x y hw
  simp only[A2]
  rw[c2 hw,pw hw 5 3 1 2 rfl,pow_one,mul_left_comm,<-mul_add]))
lemma Sf:∀w z1 z2,w^7=1->B2 (w*z1,w^2*z2)=w^2*B2 (z1,z2):=by
 aesop(add norm-200(by
  intro w x y hw
  simp only[B2]
  rw[c1 hw,c2 hw,pw hw 5 2 3 1 rfl,qm hw 6 3 2 1 rfl,mul_neg]))
lemma iv {s:ℝ}{u:ℂ}(h:(1-s:ℂ)*(Complex.I*u)+s*u=0):u=0:=by
 aesop(add norm-200(by
  rw[<-mul_assoc,<-add_mul]at h
  refine(mul_eq_zero.1 h).resolve_left fun h=>?_
  have h1:=congrArg Complex.re h
  have h2:=congrArg Complex.im h
  simp at h1 h2
  linarith))
lemma Sg:EqId 2 (fun w=>Q8 (Q9 w)):=by
 aesop(add norm-200(by
  obtain⟨g1,r1⟩:=UA Sb (B':=B1) Sa Sd step1
  obtain⟨g2,r2⟩:=UB g1 (A':=A1) S9 Sc step2
  obtain⟨g3,r3⟩:=UA g2 (B':=B2) (by unfold B2; fun_prop) Sf step3
  obtain⟨g4,r4⟩:=UB g3 (A':=A2) (by unfold A2; fun_prop) Se step4
  obtain⟨g5,r5⟩:=UA g4 (B':=fun z=>Complex.I*z.2) (by fun_prop) (fun _ _ _ _=>mul_left_comm _ _ _) step5
  obtain⟨g6,r6⟩:=UB g5 (A':=fun z=>Complex.I*z.1) (by fun_prop) (fun _ _ _ _=>mul_left_comm _ _ _) (fun z hz h=>by
   have h1:z.2=0:=by simpa using h
   have h2:z.1≠0:=fun h=>hz (Prod.ext h h1)
   exact UC one_pos (by simp[h2]) (by simp[A2,h1]))
  have g7:Good 2 (fun z=>z.1) (fun z=>z.2):=⟨by fun_prop,by fun_prop,fun z h1 h2 h3=>h1 (Prod.ext h2 h3),fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
  have r7:HomotopicWith g6.map g7.map (Eqv 2):=seg _ _ fun z hz s _ _ h1 h2=>hz (Prod.ext (iv h1) (iv h2))
  obtain⟨H⟩:=(((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7 |>.symm
  refine⟨H.toHomotopy.toContinuousMap,fun z=>?_,fun z=>?_,fun t z z' w hw h=>?_⟩
  ·exact H.apply_zero z
  ·refine(congrArg Subtype.val (H.apply_one z)).trans ?_
   simp only[Good.map,ContinuousMap.coe_mk,Q8,Q9,A0,B0,map_mul,map_pow,map_add,Complex.conj_conj]
  ·exact H.prop' t z z' w hw h))
end OMA.Z0.PD
namespace OMA.Z0.PF
open OMA.Z0.Cm OMA.S_mo_291250 Finsupp Topology
section Lin
variable {ι B:Type*} [AddCommGroup B]
lemma ext1 (f g:(ι →₀ ℤ) →ₗ[ℤ] B)(h:∀i,f (single i 1)=g (single i 1))(z:ι →₀ ℤ):f z=g z:=LinearMap.congr_fun (Finsupp.lhom_ext' fun i=>LinearMap.ext_ring (h i)) z
lemma lc (f:ι->B)(i:ι):linearCombination ℤ f (single i 1)=f i:=by rw[linearCombination_single,one_smul]
lemma QV (f:(ι →₀ ℤ) →ₗ[ℤ] B)(M:Submodule ℤ B){S:Set ι}(h:∀c∈S,f (single c 1)∈M){z:ι →₀ ℤ}(hz:z∈supported ℤ ℤ S):f z∈M:=by
 aesop(add norm-200(by
  rw[supported_eq_span_single]at hz
  refine(Submodule.span_le (p:=M.comap f)).2 ?_ hz
  rintro _ ⟨c,hc,rfl⟩
  exact h c hc))
end Lin
section Koszul
variable {V:Type*} [LinearOrder V]
abbrev KC (V:Type*):=Finset V →₀ ℤ
def sg (v:V)(s:Finset V):ℤ:=(-1)^(s.filter (·<v)).card
def bd:KC V →ₗ[ℤ] KC V:=linearCombination ℤ fun t=>∑v∈t,sg v t•single (t.erase v) 1
def kp (v:V):KC V →ₗ[ℤ] KC V:=linearCombination ℤ fun s=>if v∈s then 0 else sg v s•single (insert v s) 1
lemma Js (t:Finset V):bd (single t 1)=∑v∈t,sg v t•single (t.erase v) 1:=lc _ t
lemma WI (v:V)(s:Finset V):kp v (single s 1)=if v∈s then 0 else sg v s•single (insert v s) 1:=lc _ s
lemma UD (v:V)(s:Finset V):sg v s*sg v s=1:=by rw[sg,<-mul_pow,neg_one_mul,neg_neg,one_pow]
lemma WJ {u:V}(v:V){s:Finset V}(hu:u∉s):sg v (insert u s)=if u<v then-sg v s else sg v s:=by
 aesop(add norm-200(by
  unfold sg
  rw[Finset.filter_insert]
  split_ifs
  ·rw[Finset.card_insert_of_notMem fun h=>hu (Finset.mem_of_mem_filter u h),pow_succ,mul_neg_one]
  ·rfl))
lemma WK (v:V)(z:KC V):bd (kp v z)+kp v (bd z)=z:=by
 aesop(add norm-200(by
  refine ext1 (bd ∘ₗ kp v+kp v ∘ₗ bd) LinearMap.id (fun s=>?_) z
  change bd (kp v (single s 1))+kp v (bd (single s 1))=single s 1
  rw[WI,Js,map_sum]
  simp only[map_smul,WI]
  by_cases hv:v∈s
  ·have h:=WJ v (Finset.notMem_erase v s)
   rw[if_neg (lt_irrefl v),Finset.insert_erase hv]at h
   rw[if_pos hv,map_zero,zero_add,Finset.sum_eq_single v]
   ·rw[if_neg (Finset.notMem_erase v s),Finset.insert_erase hv,<-h,smul_smul,UD,one_smul]
   ·intro u _ hu
    rw[if_pos (Finset.mem_erase.2 ⟨hu.symm,hv⟩),smul_zero]
   ·exact fun h=>absurd hv h
  ·rw[if_neg hv,map_smul,Js,Finset.sum_insert hv,Finset.erase_insert hv,WJ v hv,if_neg (lt_irrefl v),smul_add,smul_smul,UD,one_smul,add_assoc,Finset.smul_sum,<-Finset.sum_add_distrib,Finset.sum_eq_zero,add_zero]
   intro u hu
   have Z7:u≠v:=fun h=>hv (h ▸ hu)
   rw[if_neg (fun h=>hv (Finset.mem_of_mem_erase h)),Finset.erase_insert_of_ne Z7.symm,smul_smul,smul_smul,<-add_smul]
   have h1:=WJ v (Finset.notMem_erase u s)
   rw[Finset.insert_erase hu]at h1
   rw[h1,WJ u hv]
   rcases lt_or_gt_of_ne Z7 with h | h
   ·rw[if_pos h,if_neg h.not_gt,neg_mul,mul_comm,neg_add_cancel,zero_smul]
   ·rw[if_neg h.not_gt,if_pos h,mul_neg,mul_comm,neg_add_cancel,zero_smul]))
lemma Sh (z:KC V):bd (bd z)=0:=by
 aesop(add norm-200(by
  suffices h:bd ∘ₗ bd=(0:KC V →ₗ[ℤ] KC V)from LinearMap.congr_fun h z
  refine Finsupp.lhom_ext' fun s=>LinearMap.ext_ring ?_
  simp only[LinearMap.coe_comp,Function.comp_apply,lsingle_apply,LinearMap.zero_apply]
  induction s using Finset.induction_on with
  | empty=>rw[Js,Finset.sum_empty,map_zero]
  | insert a s ha ih=>
   have h:(single (insert a s) 1:KC V)=sg a s•kp a (single s 1):=by rw[WI,if_neg ha,smul_smul,UD,one_smul]
   have h3:=WK a (bd (single s 1))
   rw[ih,map_zero,add_zero]at h3
   rw[h,map_smul,map_smul,eq_sub_of_add_eq (WK a (single s 1)),map_sub,h3,sub_self,smul_zero]))
abbrev sup (T:Set V):Submodule ℤ (KC V):=supported ℤ ℤ {s:Finset V | ↑s⊆T}
lemma qd {T:Set V}{v:V}(hv:v∈T){z:KC V}(hz:z∈sup T):kp v z∈sup T:=by
 aesop(add norm-200(by
  refine QV (kp v) _ (fun s hs=>?_) hz
  rw[WI]
  split_ifs
  ·exact zero_mem _
  ·refine Submodule.smul_mem _ _ (single_mem_supported _ _ ?_)
   change ((insert v s:Finset V):Set V)⊆T
   rw[Finset.coe_insert]
   exact Set.insert_subset hv hs))
lemma carrier {B:Type*}[AddCommGroup B](D:B →ₗ[ℤ] B)(F:Finset V->Prop)(hF:∀s t,s⊆t->F t->F s)(Bc:Finset V->Submodule ℤ B)(mono:∀s t,s⊆t->Bc s<=Bc t)(e:KC V →ₗ[ℤ] B)(h0:∃y∈Bc ∅,D y=e (single ∅ 1))(ex:∀c,F c->c.Nonempty->∀z∈Bc c,D z=0->∃y∈Bc c,D y=z)(he:∀c,F c->e (single c 1)∈Bc c)(Si:∀z,D (e z)+e (bd z)=0):∃h:KC V →ₗ[ℤ] B,∀c,F c->h (single c 1)∈Bc c/\D (h (single c 1))=h (bd (single c 1))+e (single c 1):=by
 aesop(add norm-200(by
  classical
  let P (c:Finset V) (f:(t:Finset V)->t⊂c->B) (y:B):Prop:=y∈Bc c/\D y=∑v∈c.attach,sg v.1 c•f (c.erase v) (Finset.erase_ssubset v.2)+e (single c 1)
  let k:Finset V->B:=Finset.strongInduction fun c f=>Classical.epsilon (P c f)
  have hk:∀c,k c=Classical.epsilon (P c fun t _=>k t):=Finset.strongInduction_eq _
  let h:KC V →ₗ[ℤ] B:=linearCombination ℤ k
  have hh:∀c,h (single c 1)=k c:=lc k
  have hb:∀c,h (bd (single c 1))=∑v∈c,sg v c•k (c.erase v):=fun c=>by
   rw[Js,map_sum]
   simp only[map_smul,hh]
  refine⟨h,fun c=>?_⟩
  induction c using Finset.strongInduction with
  | H c ih=>
   intro hc
   have YS:=fun v (hv:v∈c)=>ih _ (Finset.erase_ssubset hv) (hF _ _ (Finset.erase_subset v c) hc)
   suffices H:∃y∈Bc c,D y=h (bd (single c 1))+e (single c 1)by
    have H':∃y,P c (fun t _=>k t) y:=by
     obtain⟨y,h1,h2⟩:=H
     exact⟨y,h1,by rw[h2,hb,<-Finset.sum_attach]⟩
    have h3:=Classical.epsilon_spec H'
    rw[<-hk]at h3
    rw[hh,hb,<-Finset.sum_attach]
    exact h3
   rcases c.eq_empty_or_nonempty with rfl | Z7
   ·rwa [Js,Finset.sum_empty,map_zero,zero_add]
   refine ex c hc Z7 _ (add_mem ?_ (he c hc)) ?_
   ·rw[hb]
    refine Submodule.sum_mem _ fun v hv=>Submodule.smul_mem _ _ ?_
    exact mono _ _ (Finset.erase_subset v c) (hh _ ▸ (YS v hv).1)
   ·have h3:D (h (bd (single c 1)))=h (bd (bd (single c 1)))+e (bd (single c 1)):=by
     rw[Js]
     simp only[map_sum,map_smul]
     rw[<-Finset.sum_add_distrib]
     exact Finset.sum_congr rfl fun v hv=>by rw[(YS v hv).2,smul_add]
    rw[map_add,h3,Sh,map_zero,zero_add,add_comm,Si]))
lemma qe [Fintype V](z:KC V)(s:Finset V):bd z s=∑t,inc s t*z t:=by
 aesop(add norm-200(by
  rw[bd,linearCombination_apply,Finsupp.sum_fintype _ _ (by simp),Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun t _=>?_
  rw[Finsupp.smul_apply,Finsupp.finsetSum_apply,smul_eq_mul,mul_comm,inc]
  congr 1
  refine Finset.sum_congr rfl fun v _=>?_
  rw[Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  exact if_congr eq_comm rfl rfl))
end Koszul
section Lists
variable {X Y:Type*}
abbrev LC (X:Type*):=List X →₀ ℤ
def co (x:X):LC X →ₗ[ℤ] LC X:=lmapDomain ℤ ℤ (List.cons x)
def dl:List X->LC X
 | []=>0
 | x :: l=>single l 1-co x (dl l)
def dL:LC X →ₗ[ℤ] LC X:=linearCombination ℤ dl
def lm (f:Y->X):LC Y →ₗ[ℤ] LC X:=lmapDomain ℤ ℤ (List.map f)
lemma XM (x:X)(l:List X):co x (single l 1)=single (x :: l) 1:=mapDomain_single
lemma XC (f:Y->X)(l:List Y):lm f (single l 1)=single (l.map f) 1:=mapDomain_single
lemma Qb (l:List X):dL (single l 1)=dl l:=lc _ l
lemma WL (x:X)(w:LC X):dL (co x w)=w-co x (dL w):=ext1 (dL ∘ₗ co x) (LinearMap.id-co x ∘ₗ dL) (fun s=>by
 change dL (co x (single s 1))=single s 1-co x (dL (single s 1))
 rw[XM,Qb,Qb,dl]) w
lemma Sj (f:Y->X)(x:Y)(w:LC Y):lm f (co x w)=co (f x) (lm f w):=ext1 (lm f ∘ₗ co x) (co (f x) ∘ₗ lm f) (fun s=>by
 change lm f (co x (single s 1))=co (f x) (lm f (single s 1))
 rw[XM,XC,XC,XM,List.map_cons]) w
lemma UE (f:Y->X)(w:LC Y):dL (lm f w)=lm f (dL w):=by
 aesop(add norm-200(by
  refine ext1 (dL ∘ₗ lm f) (lm f ∘ₗ dL) (fun s=>?_) w
  change dL (lm f (single s 1))=lm f (dL (single s 1))
  rw[XC,Qb,Qb]
  induction s with
  | nil=>exact(map_zero _).symm
  | cons x l ih=>rw[List.map_cons,dl,dl,map_sub,Sj,ih,XC]))
def pv (f g:Y->X):List Y->LC X
 | []=>0
 | x :: l=>single (f x :: g x :: l.map g) 1-co (f x) (pv f g l)
def pL (f g:Y->X):LC Y →ₗ[ℤ] LC X:=linearCombination ℤ (pv f g)
lemma Y6 (f g:Y->X)(l:List Y):pL f g (single l 1)=pv f g l:=lc _ l
lemma Sk (f g:Y->X)(x:Y)(w:LC Y):pL f g (co x w)=co (f x) (co (g x) (lm g w))-co (f x) (pL f g w):=ext1 (pL f g ∘ₗ co x) (co (f x) ∘ₗ co (g x) ∘ₗ lm g-co (f x) ∘ₗ pL f g) (fun s=>by
 change pL f g (co x (single s 1))=co (f x) (co (g x) (lm g (single s 1)))-co (f x) (pL f g (single s 1))
 rw[XM,Y6,Y6,XC,XM,XM,pv]) w
lemma alg {A:Type*}[AddCommGroup A](a b c d e f:A):a-(b-c)-(d-(b-f-e))+(d-(c-e))=a-f:=by abel
lemma step (a b:X){G F P R:LC X}(h:dL P+R=G-F):dL (co a (co b G)-co a P)+(P-(co a (co b (dL G))-co a R))=co b G-co a F:=by
 aesop(add norm-200(by
  rw[map_sub,WL,WL,WL,eq_sub_of_add_eq h,map_sub,map_sub,map_sub]
  exact alg _ _ _ _ _ _))
lemma Sl (f g:Y->X)(w:LC Y):dL (pL f g w)+pL f g (dL w)=lm g w-lm f w:=by
 aesop(add norm-200(by
  refine ext1 (dL ∘ₗ pL f g+pL f g ∘ₗ dL) (lm g-lm f) (fun s=>?_) w
  change dL (pL f g (single s 1))+pL f g (dL (single s 1))=lm g (single s 1)-lm f (single s 1)
  rw[Y6,Qb,XC,XC]
  induction s with
  | nil=>rw[pv,dl,map_zero,map_zero,add_zero]; exact(sub_self _).symm
  | cons x l ih=>
   have h1:=step (f x) (g x) ih
   rw[Qb,<-Qb (l.map g),<-XC g,UE,Qb,XC,XM,XM,XM]at h1
   rw[pv,dl,map_sub (pL f g),Sk,Y6]
   exact h1))
abbrev Sm [PseudoMetricSpace X](Q:Set X)(r:ℝ):Submodule ℤ (LC X):=supported ℤ ℤ {m | (∀ a∈m,a∈Q)/\∀a∈m,∀b∈m,dist a b<r}
lemma Sn (f g:Y->X)(l:List Y):pv f g l∈supported ℤ ℤ {m | ∀a∈m,∃x∈l,a=f x\/a=g x}:=by
 aesop(add norm-200(by
  induction l with
  | nil=>exact zero_mem _
  | cons x l ih=>
   refine sub_mem (single_mem_supported _ _ ?_) (QV (co (f x)) _ (fun m hm=>?_) ih)
   ·simp only[Set.mem_ofPred_eq,List.forall_mem_cons,List.forall_mem_map]
    exact⟨⟨x,.head _,.inl rfl⟩,⟨x,.head _,.inr rfl⟩,fun y hy=>⟨y,.tail _ hy,.inr rfl⟩⟩
   ·rw[XM]
    refine single_mem_supported _ _ (List.forall_mem_cons.2 ⟨⟨x,.head _,.inl rfl⟩,fun a ha=>?_⟩)
    obtain⟨y,hy,h⟩:=hm a ha
    exact⟨y,.tail _ hy,h⟩))
lemma fill [PseudoMetricSpace X]{Q:Set X}{r:ℝ}(hr:0<r){z:LC Y}(hz:dL z=0)(H:unitInterval->Y->X){p:X}(hp:p∈Q)(h1:∀y,H 1 y=p)(hc:∀y,∀l∈z.support,y∈l->Continuous fun t=>H t y)(hQ:∀l∈z.support,∀x∈l,∀t,H t x∈Q)(hd:∀l∈z.support,∀x∈l,∀y∈l,∀t,dist (H t x) (H t y)<r):∃y∈Sm Q r,dL y=lm (H 0) z:=by
 aesop(add norm-200(by
  obtain⟨y,hy,h⟩:=PreconnectedSpace.induction₂' (fun s t=>∃y∈Sm Q r,dL y=lm (H t) z-lm (H s) z) (fun s=>by
   have ev:∀ᶠ t in 𝓝 s,∀l∈z.support,∀x∈{x | x∈l},∀y∈{x | x∈l},dist (H s x) (H t y)<r:=(Filter.eventually_all_finset _).2 fun l hl=>
    (Filter.eventually_all_finite l.finite_toSet).2 fun x hx=>
    (Filter.eventually_all_finite l.finite_toSet).2 fun y hy=>
    ((continuous_const.dist (hc y l hl hy)).tendsto s).eventually_lt_const (hd l hl x hx y hy s)
   filter_upwards [ev]with t ht
   have hm:pL (H s) (H t) z∈Sm Q r:=by
    refine QV _ _ (S:=↑z.support) (fun l hl=>?_) fun _ h=>h
    rw[Y6]
    refine supported_mono ?_ (Sn _ _ l)
    refine fun m hm=>⟨fun a ha=>?_,fun a ha b hb=>?_⟩
    ·obtain⟨x,hx,rfl | rfl⟩:=hm a ha <;> exact hQ l hl x hx _
    ·obtain⟨x,hx,rfl | rfl⟩:=hm a ha <;> obtain⟨y,hy,rfl | rfl⟩:=hm b hb
     ·exact hd l hl x hx y hy s
     ·exact ht l hl x hx y hy
     ·rw[dist_comm]; exact ht l hl y hy x hx
     ·exact hd l hl x hx y hy t
   have he:=Sl (H s) (H t) z
   rw[hz,map_zero,add_zero]at he
   exact⟨⟨_,hm,he⟩,_,neg_mem hm,by rw[map_neg,he,neg_sub]⟩) ⟨fun s t u ⟨a,ha,h⟩ ⟨b,hb,h'⟩=>⟨b+a,add_mem hb ha,by rw[map_add,h,h',sub_add_sub_cancel]⟩⟩ 0 1
  refine⟨co p (lm (H 1) z)-y,sub_mem ?_ hy,?_⟩
  ·refine QV (co p ∘ₗ lm (H 1)) _ (S:=Set.univ) (fun l _=>?_) fun _ _=>trivial
   rw[LinearMap.comp_apply,XC,XM]
   have ha:∀a∈p :: l.map (H 1),a=p:=by
    rw[List.forall_mem_cons,List.forall_mem_map]
    exact⟨rfl,fun y _=>h1 y⟩
   refine single_mem_supported _ _ ?_
   refine⟨fun a h=>ha a h ▸ hp,fun a h b h'=>?_⟩
   rw[ha a h,ha b h',dist_self]
   exact hr
  ·rw[map_sub,WL,UE,hz,map_zero,map_zero,h,sub_zero,sub_sub_cancel]))
lemma So {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]{Q:Set E}(hQ:Convex ℝ Q){p:E}(hp:p∈Q){δ:ℝ}(hδ:0<δ){z:LC E}(hz:z∈Sm Q δ)(hd:dL z=0):∃y∈Sm Q δ,dL y=z:=by
 aesop(add norm-200(by
  have h:=fill (Q:=Q) hδ hd (fun t x=>AffineMap.lineMap x p (t:ℝ)) hp (fun x=>AffineMap.lineMap_apply_one x p) (fun x _ _ _=>AffineMap.lineMap_continuous.comp continuous_subtype_val) (fun l hl x hx t=>hQ.lineMap_mem ((hz hl).1 x hx) hp t.2) (fun l hl x hx y hy t=>?_)
  ·have h0:(fun x:E=>AffineMap.lineMap x p ((0:unitInterval):ℝ))=id:=funext fun x=>AffineMap.lineMap_apply_zero x p
   rw[h0]at h
   rwa [ext1 (lm id) LinearMap.id (fun l=>by rw[XC,List.map_id]; rfl) z]at h
  ·have e:AffineMap.lineMap x p (t:ℝ)-AffineMap.lineMap y p (t:ℝ)=(1-(t:ℝ))•(x-y):=by
    rw[AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,add_sub_add_right_eq_sub,smul_sub]
   rw[dist_eq_norm,e,norm_smul,Real.norm_of_nonneg (sub_nonneg.2 t.2.2),<-dist_eq_norm]
   exact(mul_le_of_le_one_left dist_nonneg (sub_le_self _ t.2.1)).trans_lt ((hz hl).2 x hx y hy)))
variable {V:Type*} [LinearOrder V]
def qv (τ:X->V):List X->KC V
 | []=>single ∅ 1
 | x :: l=>kp (τ x) (qv τ l)
def qL (τ:X->V):LC X →ₗ[ℤ] KC V:=linearCombination ℤ (qv τ)
lemma Jt (τ:X->V)(l:List X):qL τ (single l 1)=qv τ l:=lc _ l
lemma qf (τ:X->V)(w:LC X):bd (qL τ w)=qL τ (dL w):=by
 aesop(add norm-200(by
  have hq:∀x w,qL τ (co x w)=kp (τ x) (qL τ w):=fun x=>
   ext1 (qL τ ∘ₗ co x) (kp (τ x) ∘ₗ qL τ) fun s=>by
    change qL τ (co x (single s 1))=kp (τ x) (qL τ (single s 1))
    rw[XM,Jt,Jt,qv]
  refine ext1 (bd ∘ₗ qL τ) (qL τ ∘ₗ dL) (fun s=>?_) w
  change bd (qL τ (single s 1))=qL τ (dL (single s 1))
  rw[Jt,Qb]
  induction s with
  | nil=>rw[qv,dl,Js,Finset.sum_empty,map_zero]
  | cons x l ih=>rw[qv,dl,map_sub,hq,<-ih,Jt,eq_sub_of_add_eq (WK _ _)]))
lemma qg (τ:X->V){T:Set V}(l:List X)(h:∀x∈l,τ x∈T):qv τ l∈sup T:=by
 aesop(add norm-200(by
  induction l with
  | nil=>exact single_mem_supported _ _ (by simp)
  | cons x l ih=>
   rw[List.forall_mem_cons]at h
   exact qd h.1 (ih h.2)))
end Lists
section Geometry
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K:Geometry.SimplicialComplex ℝ E}
def ct (t:Finset E):E:=(t.card:ℝ)⁻¹•∑i∈t,i
lemma WM {C:Set (Finset E)}(hC:IsChain (·⊆·) C)(hn:C⊆K.faces):∀y∈convexHull ℝ (ct '' C),∃t∈C,y∈SA.Z4 t:=by
 aesop(add norm-200(by
  refine convexHull_min (t:={y | ∃t∈C,y∈SA.Z4 t}) ?_ (convex_iff_openSegment_subset.2 ?_)
  ·rintro _ ⟨t,ht,rfl⟩
   have hc:(0:ℝ)<t.card:=Nat.cast_pos.2 (K.nonempty_of_mem_faces (hn ht)).card_pos
   exact⟨t,ht,fun _=>(t.card:ℝ)⁻¹,fun _ _=>inv_pos.2 hc,by rw[Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hc.ne'],Finset.smul_sum.symm⟩
  ·have key:∀s t:Finset E,s⊆t->∀x∈SA.Z4 s,∀y∈SA.Z4 t,openSegment ℝ x y⊆SA.Z4 t:=fun s t h x hx y hy=>
    SA.VB (convexHull_mono (Finset.coe_subset.2 h) (SA.JM s hx)) hy
   rintro x ⟨s,hs,hx⟩ y ⟨t,ht,hy⟩ z hz
   rcases hC.total hs ht with h | h
   ·exact⟨t,ht,key s t h x hx y hy hz⟩
   ·exact⟨s,hs,key t s h y hy x hx (openSegment_symm ℝ x y ▸ hz)⟩))
lemma Sp [DecidableEq E](t:Finset E):∀w:E->ℝ,(∀ i∈t,0<=w i)->∃(C:Finset (Finset E)) (μ:Finset E->ℝ),(∀ s∈C,s⊆t/\s.Nonempty)/\IsChain (·⊆·) (C:Set (Finset E))/\(∀ s∈C,0<=μ s)/\∑s∈C,μ s=∑i∈t,w i/\∑s∈C,μ s•ct s=∑i∈t,w i•i:=by
 aesop(add norm-200(by
  induction t using Finset.strongInduction with
  | H t ih=>
   intro w hw
   rcases t.eq_empty_or_nonempty with rfl | ht
   ·exact⟨∅,0,by simp⟩
   obtain⟨j,hj,hm⟩:=t.exists_min_image w ht
   obtain⟨C,μ,h1,h2,h3,h4,h5⟩:=ih _ (Finset.erase_ssubset hj) (fun i=>w i-w j) fun i hi=>sub_nonneg.2 (hm i (Finset.mem_of_mem_erase hi))
   have hs:=fun s hs=>(h1 s hs).1.trans (Finset.erase_subset j t)
   have hn:t∉C:=fun h=>Finset.notMem_erase j t ((h1 t h).1 hj)
   have hc:(t.card:ℝ)≠0:=Nat.cast_ne_zero.2 ht.card_pos.ne'
   obtain⟨μ',e0,e⟩:∃μ':Finset E->ℝ,μ' t=w j*t.card/\∀s∈C,μ' s=μ s:=⟨fun s=>if s=t then w j*t.card else μ s,if_pos rfl,fun s hs=>if_neg fun h:s=t=>hn (h ▸ hs)⟩
   refine⟨insert t C,μ',(Finset.forall_mem_insert _ _ _).2 ⟨⟨subset_rfl,ht⟩,fun s h=>⟨hs s h,(h1 s h).2⟩⟩,?_,(Finset.forall_mem_insert _ _ _).2 ⟨?_,fun s h=>(h3 s h).trans_eq (e s h).symm⟩,?_,?_⟩
   ·rw[Finset.coe_insert]
    exact h2.insert fun s h _=>.inr (hs s h)
   ·rw[e0]
    exact mul_nonneg (hw j hj) (Nat.cast_nonneg _)
   ·rw[Finset.sum_insert hn,e0,Finset.sum_congr rfl e,h4,Finset.sum_erase _ (sub_self _),Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm,add_sub_cancel]
   ·rw[Finset.sum_insert hn,e0,Finset.sum_congr rfl fun s h=>by rw[e s h],h5,Finset.sum_erase _ (by rw[sub_self,zero_smul])]
    simp only[sub_smul,Finset.sum_sub_distrib]
    rw[ct,smul_smul,mul_assoc,mul_inv_cancel₀ hc,mul_one,Finset.smul_sum,add_sub_cancel]))
lemma cover {y:E}(hy:y∈K.space):∃C⊆K.faces,IsChain (·⊆·) C/\y∈convexHull ℝ (ct '' C):=by
 aesop(add norm-200(by
  classical
  obtain⟨t,ht,hy⟩:=K.mem_space_iff.1 hy
  obtain⟨w,h0,h1,rfl⟩:=Finset.mem_convexHull'.1 hy
  obtain⟨C,μ,a1,a2,a3,a4,a5⟩:=Sp t w h0
  refine⟨C,fun s hs=>K.down_closed ht (a1 s hs).1 (a1 s hs).2,a2,a5 ▸ ?_⟩
  exact(convex_convexHull ℝ _).sum_mem a3 (a4.trans h1) fun s hs=>
   subset_convexHull ℝ _ (Set.mem_image_of_mem ct hs)))
lemma qh {s t:Finset E}(hs:s∈K.faces)(ht:t∈K.faces){z:E}(h:z∈SA.Z4 s)(h':z∈SA.Z4 t):s⊆t:=by
 aesop(add norm-200(by
  classical
  have h0:=K.inter_subset_convexHull hs ht ⟨SA.JM s h,SA.JM t h'⟩
  rw[<-Finset.coe_inter,Finset.mem_convexHull']at h0
  obtain⟨u,-,u1,u2⟩:=h0
  obtain⟨w,hw,w1,w2⟩:=h
  have key:=affineIndependent_iff.1 (K.indep hs) Finset.univ (fun e=>w e-if e.1∈t then u e else 0) (by rw[Finset.sum_coe_sort s fun e=>w e-if e∈t then u e else 0,Finset.sum_sub_distrib,Finset.sum_ite_mem,w1,u1,sub_self]) (by
   rw[Finset.sum_coe_sort s fun e=>(w e-if e∈t then u e else 0)•e]
   simp only[sub_smul,ite_smul,zero_smul]
   rw[Finset.sum_sub_distrib,Finset.sum_ite_mem,w2,u2,sub_self])
  intro i hi
  by_contra hit
  have h3:=key ⟨i,hi⟩ (Finset.mem_univ _)
  rw[if_neg hit,sub_zero]at h3
  exact(hw i hi).ne' h3))
abbrev dd (C:Set (Finset E)):Set E:=convexHull ℝ (ct '' C)
lemma qi (hK:K.faces.Finite){C:Set (Finset E)}(hC:C⊆K.faces):IsCompact (dd C):=((hK.subset hC).image ct).isCompact_convexHull ℝ
lemma UF {C:Set (Finset E)}(hC:C⊆K.faces)(h:IsChain (·⊆·) C):dd C⊆K.space:=fun y hy=>by
 obtain⟨t,ht,h⟩:=WM h hC y hy
 exact K.convexHull_subset_space (hC ht) (SA.JM t h)
lemma stars {F:Type*}[MetricSpace F](hK:K.faces.Finite)(φ:E->F)(hφ:ContinuousOn φ K.space)(hi:Set.InjOn φ K.space){N:ℕ}(σ:Fin N->Finset E)(S:Set F)(I:Set (Fin N))(UG:∀t∈K.faces,(¬ ∃i∈I,σ i=t)->Disjoint (φ '' SA.Z4 t) S)(hS:S⊆φ '' K.space):∃O:Fin N->Set S,(∀ i,IsOpen (O i))/\(∀ i C,C⊆K.faces->IsChain (·⊆·) C->∀y∈dd C,∀x∈O i,x.1=φ y->σ i∈C)/\(∀ x:S,∃i∈I,x∈O i)/\∀x i j,x∈O i->x∈O j->σ i⊆σ j\/σ j⊆σ i:=by
 aesop(add norm-200(by
  let U (i:Fin N):=⋃C∈{C | C⊆K.faces/\IsChain (·⊆·) C/\σ i∉C},dd C
  let O (i:Fin N):Set S:=Subtype.val ⁻¹' (φ '' U i)ᶜ
  have hO:∀i,IsOpen (O i):=fun i=>by
   refine IsOpen.preimage continuous_subtype_val (IsCompact.isClosed ?_).isOpen_compl
   exact((hK.finite_subsets.subset fun C h=>h.1).isCompact_biUnion fun C h=>
    qi hK h.1).image_of_continuousOn (hφ.mono (Set.iUnion₂_subset fun C h=>UF h.1 h.2.1))
  have Y7:∀i C,C⊆K.faces->IsChain (·⊆·) C->∀y∈dd C,∀x∈O i,x.1=φ y->σ i∈C:=fun i C h1 h2 y hy x hx e=>by_contra fun h=>hx ⟨y,Set.mem_biUnion ⟨h1,h2,h⟩ hy,e.symm⟩
  have WN:∀x:S,∃i∈I,x∈O i:=by
   rintro⟨x,hx⟩
   obtain⟨y,hy,rfl⟩:=hS hx
   obtain⟨C,h1,h2,h3⟩:=cover hy
   obtain⟨t,ht,h4⟩:=WM h2 h1 y h3
   by_cases h:∃i∈I,σ i=t
   ·obtain⟨i,Sr,rfl⟩:=h
    refine⟨i,Sr,?_⟩
    rintro⟨y',Z3,e⟩
    obtain⟨C',⟨k1,k2,k3⟩,k4⟩:=Set.mem_iUnion₂.1 Z3
    obtain rfl:=hi (UF k1 k2 k4) hy e
    obtain⟨t',Ze,k5⟩:=WM k2 k1 y' k4
    have:=(qh (h1 ht) (k1 Ze) h4 k5).antisymm (qh (k1 Ze) (h1 ht) k5 h4)
    exact k3 (this ▸ Ze)
   ·exact absurd hx (Set.disjoint_left.1 (UG t (h1 ht) h) ⟨y,h4,rfl⟩)
  have UH:∀x i j,x∈O i->x∈O j->σ i⊆σ j\/σ j⊆σ i:=fun x i j Ss Jn=>by
   obtain⟨y,hy,e⟩:=hS x.2
   obtain⟨C,h1,h2,h3⟩:=cover hy
   exact h2.total (Y7 i C h1 h2 y h3 x Ss e.symm) (Y7 j C h1 h2 y h3 x Jn e.symm)
  exact⟨O,hO,Y7,WN,UH⟩))
set_option maxHeartbeats 1000000 in
lemma St {ν F:Type*}[Fintype ν][MetricSpace F](K:Geometry.SimplicialComplex ℝ (ν->ℝ))(hK:K.faces.Finite)(φ:(ν->ℝ)->F)(hφ:ContinuousOn φ K.space)(hi:Set.InjOn φ K.space){N:ℕ}(σ:Fin N->Finset (ν->ℝ))(hσ:Function.Injective σ)(Xr:∀i,σ i∈K.faces)(S:Set F)(I:Set (Fin N))(hI:∀i∈I,φ '' SA.Z4 (σ i)⊆S)(UG:∀t∈K.faces,(¬ ∃i∈I,σ i=t)->Disjoint (φ '' SA.Z4 t) S)(hS:S⊆φ '' K.space)(Pt:∃O,IsOpen O/\S=O∩φ '' K.space)(hc:ContractibleSpace S):XL (Ch (fun i j=>σ i⊆σ j) I):=by
 aesop(add norm-200(by
  classical
  obtain⟨p,⟨G⟩⟩:=id_nullhomotopic S
  obtain⟨O,hO,Y7,WN,UH⟩:=stars hK φ hφ hi σ S I UG hS
  set T:Finset (Fin N)->Prop:=Ch (fun i j=>σ i⊆σ j) I
  have hT:∀c d,c⊆d->T d->T c:=fun c d h ⟨h1,h2⟩=>
   ⟨fun x hx=>h1 x (h hx),fun x hx y hy=>h2 x (h hx) y (h hy)⟩
  have WO:∀c:Finset (Fin N),σ '' c⊆K.faces:=fun c=>
   Set.image_subset_iff.2 fun i _=>Xr i
  have Qr:∀c,T c->IsChain (·⊆·) (σ '' c):=by
   rintro c hc _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ _
   exact hc.2 i hi j hj
  let W:=⋃c∈{c | T c},dd (σ '' c)
  have hW:∀c,T c->dd (σ '' c)⊆W:=fun c hc=>Set.subset_biUnion_of_mem (u:=fun c:Finset (Fin N)=>dd (σ '' c)) hc
  have Su:W⊆K.space:=Set.iUnion₂_subset fun c hc=>UF (WO c) (Qr c hc)
  have Sv:∀y∈W,φ y∈S:=fun y hy=>by
   obtain⟨c,hc,hy⟩:=Set.mem_iUnion₂.1 hy
   obtain⟨_,⟨i,Ue,rfl⟩,h⟩:=WM (Qr c hc) (WO c) y hy
   exact hI i (hc.1 i Ue) ⟨y,h,rfl⟩
  let ψ:(ν->ℝ)->S:=fun y=>if h:φ y∈S then ⟨φ y,h⟩else p
  have hψ:∀y∈W,(ψ y).1=φ y:=fun y hy=>congrArg Subtype.val (dif_pos (Sv y hy))
  have Sw:ContinuousOn ψ W:=Topology.IsInducing.subtypeVal.continuousOn_iff.2 ((hφ.mono Su).congr hψ)
  let g:unitInterval×(ν->ℝ)->S:=fun q=>G (q.1,ψ q.2)
  have hg:ContinuousOn g (Set.univ ×ˢ W):=G.continuous.comp_continuousOn (continuousOn_fst.prodMk (Sw.comp continuousOn_snd fun q h=>h.2))
  have Jm:∀y,g (0,y)=ψ y:=fun y=>G.apply_zero _
  have qj:IsCompact (Set.univ ×ˢ W:Set (unitInterval×(ν->ℝ))):=isCompact_univ.prod ((Set.toFinite _).isCompact_biUnion fun c _=>qi hK (WO c))
  let B:=g '' (Set.univ ×ˢ W)
  have hB:∀t,∀y∈W,g (t,y)∈B:=fun t y hy=>⟨(t,y),⟨trivial,hy⟩,rfl⟩
  obtain⟨r,hr,Zp⟩:=lebesgue_number_lemma_of_metric (c:=fun i:I=>O i) (qj.image_of_continuousOn hg) (fun i=>hO i) fun x _=>by
   obtain⟨i,h,h'⟩:=WN x
   exact Set.mem_iUnion.2 ⟨⟨i,h⟩,h'⟩
  obtain⟨i0,Kr,-⟩:=WN p
  have:Nonempty (Fin N):=⟨i0⟩
  have Sx:∀x∈B,∃i,i∈I/\Metric.ball x r⊆O i:=fun x hx=>by
   obtain⟨i,h⟩:=Zp x hx
   exact⟨i.1,i.2,h⟩
  choose! τ hτI hτ using Sx
  obtain⟨δ,hδ,Sy⟩:=Metric.uniformContinuousOn_iff.1 (qj.uniformContinuousOn_of_continuous hg) r hr
  let q:LC (ν->ℝ) →ₗ[ℤ] KC (Fin N):=qL τ ∘ₗ lm ψ
  have Sz:∀w,bd (q w)=q (dL w):=fun w=>by rw[LinearMap.comp_apply,qf,UE]; rfl
  have hq:∀c,T c->∀z∈Sm (dd (σ '' c)) δ,q z∈sup (c:Set (Fin N)):=fun c hc z hz=>by
   refine QV q _ (fun l hl=>?_) hz
   rw[LinearMap.comp_apply,XC,Jt]
   refine qg τ _ (List.forall_mem_map.2 fun y hy=>?_)
   have XP:=hW c hc (hl.1 y hy)
   obtain⟨i,h,e⟩:=Y7 _ _ (WO c) (Qr c hc) y (hl.1 y hy) (ψ y) (hτ _ (Jm y ▸ hB 0 y XP) (Metric.mem_ball_self hr)) (hψ y XP)
   exact hσ e ▸ h
  let Δ:LC (ν->ℝ)×KC (Fin N) →ₗ[ℤ] LC (ν->ℝ)×KC (Fin N):=(dL ∘ₗ LinearMap.fst ℤ _ _).prod (q ∘ₗ LinearMap.fst ℤ _ _-bd ∘ₗ LinearMap.snd ℤ _ _)
  obtain⟨h,hh⟩:=carrier Δ T hT (fun c=>(Sm (dd (σ '' c)) δ).prod (sup (c:Set (Fin N)))) (fun c d h=>Submodule.prod_mono (supported_mono fun l hl=>⟨fun x hx=>
   convexHull_mono (Set.image_mono (Set.image_mono (Finset.coe_subset.2 h))) (hl.1 x hx),hl.2⟩) (supported_mono fun l hl=>Set.Subset.trans hl (Finset.coe_subset.2 h))) (LinearMap.inr ℤ _ _) ⟨(single [] 1,0),⟨single_mem_supported _ _ ⟨by simp,by simp⟩,zero_mem _⟩,Prod.ext (Qb []) (by
   change qL τ (lm ψ (single [] 1))-bd 0=single ∅ 1
   rw[map_zero,sub_zero,XC,Jt]; rfl)⟩ (by
   rintro c hc ⟨v,hv⟩ ⟨a,b⟩ ⟨ha,hb⟩ Zd
   obtain⟨y,hy,Q1⟩:=So (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_image_of_mem ct (Set.mem_image_of_mem σ hv))) hδ ha (congrArg Prod.fst Zd)
   have h3:=WK v (q y-b)
   rw[show bd (q y-b)=0 by rw[map_sub,Sz,Q1]; exact congrArg Prod.snd Zd,map_zero,add_zero]at h3
   exact⟨(y,kp v (q y-b)),⟨hy,qd hv (sub_mem (hq c hc y hy) hb)⟩,Prod.ext Q1 ((congrArg (q y-·) h3).trans (sub_sub_cancel _ _))⟩) (fun c _=>⟨zero_mem _,single_mem_supported _ _ (Set.Subset.refl _)⟩) (fun z=>Prod.ext ((add_zero _).trans (map_zero dL)) (by
   change q 0-bd z+bd z=0
   rw[map_zero,sub_add_cancel]))
  intro z0 Jj SB
  let z:KC (Fin N):=Finsupp.equivFunOnFinite.symm z0
  have hz:z∈supported ℤ ℤ {c | T c}:=fun c hc=>by
   by_contra h'
   exact(Finsupp.mem_support_iff.1 hc) (Jj c h')
  have JW:bd z=0:=Finsupp.ext fun c=>(qe z c).trans (SB c)
  have SC:∀c,T c->Sm (dd (σ '' c)) δ<=Sm W δ:=fun c hc=>by
   refine supported_mono ?_
   exact fun l hl=>⟨fun x hx=>hW c hc (hl.1 x hx),hl.2⟩
  have hx:h z∈(Sm W δ).prod (supported ℤ ℤ {c | T c}):=QV (S:={c | T c}) h _ (fun c hc=>Submodule.prod_mono (SC c hc) (supported_mono fun d hd=>hT _ _ (Finset.coe_subset.1 hd) hc) (hh c hc).1) hz
  have Zj:=sub_eq_zero.1 ((Submodule.mem_bot ℤ).1 (QV (S:={c | T c}) (Δ ∘ₗ h-(h ∘ₗ bd+LinearMap.inr ℤ _ _)) ⊥ (fun c hc=>(Submodule.mem_bot ℤ).2 (sub_eq_zero.2 (hh c hc).2)) hz))
  change Δ (h z)=h (bd z)+(0,z)at Zj
  rw[JW,map_zero,zero_add]at Zj
  have h1:dL (h z).1=0:=congrArg Prod.fst Zj
  have Kh:∀l∈(h z).1.support,∀y∈l,y∈W:=fun l hl=>(hx.1 hl).1
  obtain⟨y,hy,qk⟩:=fill (Q:=B) hr h1 (fun t y=>g (t,y)) (p:=p) (by
   have h0:T {i0}:=⟨by simpa using Kr,by simp⟩
   exact⟨(1,ct (σ i0)),⟨trivial,hW _ h0 (subset_convexHull ℝ _ ⟨_,⟨i0,by simp,rfl⟩,rfl⟩)⟩,G.apply_one _⟩) (fun y=>G.apply_one _) (fun y _ _ _=>G.continuous.comp (continuous_id.prodMk (continuous_const (y:=ψ y)))) (fun l hl y hy t=>hB t y (Kh l hl y hy)) fun l hl x Zj y hy t=>by
   refine Sy _ ⟨trivial,Kh l hl x Zj⟩ _ ⟨trivial,Kh l hl y hy⟩ ?_
   rw[Prod.dist_eq,dist_self]
   exact max_lt hδ ((hx.1 hl).2 x Zj y hy)
  rw[funext Jm]at qk
  have XY:qL τ y∈supported ℤ ℤ {c | T c}:=by
   refine QV (qL τ) _ (fun m hm=>?_) hy
   rw[Jt]
   refine supported_mono ?_ (qg τ (T:=τ '' {a | a∈m}) m fun x hx=>⟨x,hx,rfl⟩)
   refine fun c hc=>⟨fun i hi=>?_,fun i hi j hj=>?_⟩
   ·obtain⟨a,ha,rfl⟩:=hc hi
    exact hτI a (hm.1 a ha)
   ·obtain⟨a,ha,rfl⟩:=hc hi
    obtain⟨b,hb,rfl⟩:=hc hj
    exact UH b _ _ (hτ a (hm.1 a ha) (hm.2 b hb a ha)) (hτ b (hm.1 b hb) (Metric.mem_ball_self hr))
  refine⟨⇑(qL τ y-(h z).2),fun c hc=>?_,fun c=>?_⟩
  ·by_contra h'
   exact hc (sub_mem XY hx.2 (Finsupp.mem_support_iff.2 h'))
  ·rw[<-qe,map_sub,qf,qk]
   exact DFunLike.congr_fun (congrArg Prod.snd Zj) c))
end Geometry
end OMA.Z0.PF
namespace OMA.Z0.PE
open OMA.Z0.Cm OMA.S_mo_291250 Set Filter Topology
open OMA.Z0.SA (Z4 YH Qi TQ)
section Simplex
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K:Geometry.SimplicialComplex ℝ E} {s t:Finset E}
lemma Ju:Z4 t⊆convexHull ℝ (t:Set E):=by
 aesop(add norm-200(by
  rintro _ ⟨w,hw,h1,rfl⟩
  exact(convex_convexHull ℝ _).sum_mem (fun i hi=>(hw i hi).le) h1 fun i hi=>subset_convexHull ℝ _ (Finset.mem_coe.2 hi)))
lemma Y8 (ht:t∈K.faces):Z4 t⊆K.space:=Ju.trans (K.convexHull_subset_space ht)
lemma JN (ht:t.Nonempty):(Z4 t).Nonempty:=by
 aesop(add norm-200(by
  have h:(0:ℝ)<t.card:=by exact_mod_cast ht.card_pos
  exact⟨_,fun _=>(t.card:ℝ)⁻¹,fun _ _=>by positivity,by simp[h.ne'],rfl⟩))
lemma SD:Convex ℝ (Z4 t):=by
 aesop(add norm-200(by
  rintro _ ⟨w,hw,h1,rfl⟩ _ ⟨w',Xy,ZQ,rfl⟩ a b ha hb Zd
  refine⟨fun i=>a*w i+b*w' i,fun i hi=>?_,?_,?_⟩
  ·have h2:=hw i hi
   have h3:=Xy i hi
   rcases eq_or_lt_of_le ha with rfl | ha
   ·have:b=1:=by linarith
    subst this
    simpa using h3
   ·have:=mul_pos ha h2
    have:=mul_nonneg hb h3.le
    linarith
  ·rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,h1,ZQ]
   linarith
  ·simp only[add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]))
lemma SE {z:E}(hz:z∈K.space):∃t∈K.faces,z∈Z4 t:=by
 aesop(add norm-200(by
  classical
  obtain⟨s,hs,hz⟩:=K.mem_space_iff.1 hz
  rw[Finset.mem_convexHull']at hz
  obtain⟨w,hw,h1,h2⟩:=hz
  have h3:∑i∈s with w i≠0,w i=1:=by rw[Finset.sum_filter_ne_zero,h1]
  refine⟨s.filter (fun i=>w i≠0),K.down_closed hs (Finset.filter_subset _ _) ?_,w,?_,h3,?_⟩
  ·by_contra h
   rw[Finset.not_nonempty_iff_eq_empty]at h
   rw[h]at h3
   simp at h3
  ·intro i hi
   rw[Finset.mem_filter]at hi
   exact lt_of_le_of_ne (hw i hi.1) (Ne.symm hi.2)
  ·rw[<-h2]
   refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi UI=>?_
   have:w i=0:=by
    by_contra h
    exact UI (Finset.mem_filter.2 ⟨hi,h⟩)
   rw[this,zero_smul]))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma WP [DecidableEq E]{V:Type*}[AddCommGroup V][Module ℝ V](s t:Finset E)(w:E->ℝ)(f:E->V):∑i∈s,(if i∈t then w i else 0)•f i=∑i∈s∩t,w i•f i:=by simp only[ite_smul,zero_smul,Finset.sum_ite_mem]
lemma subset_of_mem (hs:s∈K.faces)(ht:t∈K.faces){z:E}(h:z∈Z4 s)(h':z∈convexHull ℝ (t:Set E)):s⊆t:=by
 aesop(add norm-200(by
  classical
  have h0:=K.inter_subset_convexHull hs ht ⟨Ju h,h'⟩
  rw[<-Finset.coe_inter,Finset.mem_convexHull']at h0
  obtain⟨w',Xy,ZQ,Q2⟩:=h0
  obtain⟨w,hw,h1,h2⟩:=h
  have key:=affineIndependent_iff.1 (K.indep hs) Finset.univ (fun i:s=>w i-if (i:E)∈t then w' i else 0) (by
   rw[Finset.univ_eq_attach,Finset.sum_attach s (fun i=>w i-if i∈t then w' i else 0),Finset.sum_sub_distrib,h1]
   have:=WP s t w' (fun _=>(1:ℝ))
   simp only[smul_eq_mul,mul_one]at this
   rw[this,ZQ,sub_self]) (by
   rw[Finset.univ_eq_attach,Finset.sum_attach s (fun i=>(w i-if i∈t then w' i else 0)•i)]
   simp only[sub_smul,Finset.sum_sub_distrib]
   rw[h2]
   rw[WP s t w' (fun i=>i),Q2,sub_self])
  intro i hi
  by_contra hit
  have h3:=key ⟨i,hi⟩ (Finset.mem_univ _)
  simp only[hit,if_false,sub_zero]at h3
  exact absurd h3 (hw i hi).ne'))
lemma SG (SH:s⊆t)(ht:t.Nonempty):Z4 s⊆closure (Z4 t):=by
 aesop(add norm-200(by
  classical
  rintro z ⟨w,hw,h1,h2⟩
  obtain⟨y,v,hv,k1,k2⟩:=JN ht
  have hc:Tendsto (fun r:ℝ=>(1-r)•z+r•y) (𝓝[>] 0) (𝓝 z):=by
   have:Continuous fun r:ℝ=>(1-r)•z+r•y:=by fun_prop
   have h:=this.tendsto 0
   simp only[sub_zero,one_smul,zero_smul,add_zero]at h
   exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)]with r hr
  have ZA:=Finset.inter_eq_right.2 SH
  refine⟨fun i=>(1-r)*(if i∈s then w i else 0)+r*v i,fun i hi=>?_,?_,?_⟩
  ·have h3:=mul_pos hr.1 (hv i hi)
   have h4:0<=(1-r)*(if i∈s then w i else 0):=by
    refine mul_nonneg (by linarith[hr.2]) ?_
    split_ifs with h
    ·exact(hw i h).le
    ·exact le_rfl
   linarith
  ·rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,k1]
   have:=WP t s w (fun _=>(1:ℝ))
   simp only[smul_eq_mul,mul_one]at this
   rw[this,ZA,h1]
   ring
  ·simp only[add_smul,mul_smul,Finset.sum_add_distrib,<-Finset.smul_sum]
   rw[k2,WP t s w (fun i=>i),ZA,h2]))
end Simplex
section SI
variable {n:ℕ} {h k:Space n->ℝ}
def collapse (h:Space n->ℝ)(x:Space n):Option (Fin n)->ℝ:=fun o=>o.elim (h x) (fun i=>h x*x i)
def ZU (h:Space n->ℝ):Set (Option (Fin n)->ℝ):=insert 0 (collapse h '' {x | 0<h x})
def expand (p:Option (Fin n)->ℝ):Space n:=fun i=>p (some i)/p none
lemma Qz {x:Space n}(hx:0<h x):expand (collapse h x)=x:=by
 aesop(add norm-200(by
  funext i
  simp only[expand,collapse,Option.elim]
  field_simp))
lemma UJ (h:Space n->ℝ):InjOn (collapse h) {x | 0<h x}:=by
 aesop(add norm-200(by
  intro x hx y hy Zc
  rw[<-Qz hx,Zc,Qz hy]))
lemma Jv {x:Space n}(hx:0<h x):collapse h x≠0:=fun h1=>
 hx.ne' (congrFun h1 none)
lemma Y9 {p:Option (Fin n)->ℝ}(hp:p∈ZU h)(h0:p≠0):0<p none/\0<h (expand p)/\collapse h (expand p)=p:=by
 aesop(add norm-200(by
  rcases hp with rfl | ⟨x,hx,rfl⟩
  ·exact absurd rfl h0
  ·rw[Qz hx]
   exact⟨hx,hx,rfl⟩))
lemma K8 (hh:Continuous h):Continuous (collapse h):=by
 aesop(add norm-200(by
  refine continuous_pi fun o=>?_
  cases o with
  | none=>exact hh
  | some i=>exact hh.mul (continuous_apply i)))
lemma WQ {p:Option (Fin n)->ℝ}(hp:p none≠0):ContinuousAt expand p:=continuousAt_pi.2 fun i=>
 (continuous_apply (some i)).continuousAt.div (continuous_apply none).continuousAt hp
lemma ql (hh:XW h):Tendsto (collapse h) (cocompact (Space n)) (𝓝 0):=by
 aesop(add norm-200(by
  refine tendsto_pi_nhds.2 fun o=>?_
  refine squeeze_zero_norm (fun x=>?_) hh.small
  have h0:=hh.nonneg x
  have h1:=norm_nonneg x
  cases o with
  | none=>
   show ‖h x‖<=_
   rw[Real.norm_of_nonneg h0]
   nlinarith
  | some i=>
   show ‖h x*x i‖<=_
   rw[norm_mul,Real.norm_of_nonneg h0]
   exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans (by linarith)) h0))
lemma SJ (hh:XW h):IsCompact (ZU h):=by
 aesop(add norm-200(by
  have h1:ZU h=insert 0 (range (collapse h)):=by
   refine Subset.antisymm (insert_subset_insert (image_subset_range _ _)) ?_
   rintro p (rfl | ⟨x,rfl⟩)
   ·exact mem_insert _ _
   ·rcases eq_or_lt_of_le (hh.nonneg x)with h0 | h0
    ·refine Or.inl ?_
     funext o
     cases o with
     | none=>exact h0.symm
     | some i=>
      show h x*x i=0
      rw[<-h0,zero_mul]
    ·exact mem_insert_of_mem _ ⟨x,h0,rfl⟩
  rw[h1]
  exact(ql hh).isCompact_insert_range_of_cocompact (K8 hh.cont)))
open Classical in
def extend (k:Space n->ℝ)(f:Space n->Space n)(p:Option (Fin n)->ℝ):Option (Fin n)->ℝ:=
 if p none=0 then 0 else collapse k (f (expand p))
lemma extend_zero (k:Space n->ℝ)(f:Space n->Space n):extend k f 0=0:=by simp[extend]
lemma K9 {f:Space n->Space n}{x:Space n}(hx:0<h x):extend k f (collapse h x)=collapse k (f x):=by
 aesop(add norm-200(by
  have h0:collapse h x none≠0:=ne_of_gt hx
  rw[extend,if_neg h0,Qz hx]))
lemma mapsTo_extend {f:Space n->Space n}(hf:MapsTo f {x | 0<h x} {y | 0<k y}):MapsTo (extend k f) (ZU h) (ZU k):=by
 aesop(add norm-200(by
  rintro p (rfl | ⟨x,hx,rfl⟩)
  ·rw[extend_zero]
   exact mem_insert _ _
  ·rw[K9 hx]
   exact mem_insert_of_mem _ ⟨f x,hf hx,rfl⟩))
lemma qn {f g:Space n->Space n}(hf:MapsTo f {x | 0<h x} {y | 0<k y})(XV:LeftInvOn g f {x | 0<h x}):LeftInvOn (extend h g) (extend k f) (ZU h):=by
 aesop(add norm-200(by
  rintro p (rfl | ⟨x,hx,rfl⟩)
  ·rw[extend_zero,extend_zero]
  ·rw[K9 hx,K9 (hf hx),XV hx]))
lemma continuousOn_extend {f g:Space n->Space n}(hh:Continuous h)(hk:XW k)(hf:MapsTo f {x | 0<h x} {y | 0<k y})(hg:MapsTo g {y | 0<k y} {x | 0<h x})(XV:LeftInvOn g f {x | 0<h x})(SK:ContinuousOn f {x | 0<h x})(JX:ContinuousOn g {y | 0<k y}):ContinuousOn (extend k f) (ZU h):=by
 aesop(add norm-200(by
  rintro p (rfl | ⟨x,hx,rfl⟩)
  ·rw[ContinuousWithinAt,extend_zero,tendsto_nhds]
   intro V hV h0
   have Wk:(collapse k ⁻¹' V)ᶜ⊆{y | 0<k y}:=by
    intro y hy
    refine lt_of_le_of_ne (hk.nonneg y) fun h1=>hy ?_
    have:collapse k y=0:=by
     funext o
     cases o with
     | none=>exact h1.symm
     | some i=>
      show k y*y i=0
      rw[<-h1,zero_mul]
    rw[mem_preimage,this]
    exact h0
   have hC:IsCompact (collapse k ⁻¹' V)ᶜ:=by
    obtain⟨t,ht,SL⟩:=mem_cocompact.1 (ql hk (hV.mem_nhds h0))
    exact ht.of_isClosed_subset (hV.preimage (K8 hk.cont)).isClosed_compl (compl_subset_comm.1 SL)
   have hD:IsCompact (collapse h '' (g '' (collapse k ⁻¹' V)ᶜ)):=(hC.image_of_continuousOn (JX.mono Wk)).image (K8 hh)
   have SM:(0:Option (Fin n)->ℝ)∉collapse h '' (g '' (collapse k ⁻¹' V)ᶜ):=by
    rintro⟨_,⟨y,hy,rfl⟩,h1⟩
    exact Jv (hg (Wk hy)) h1
   filter_upwards [mem_nhdsWithin_of_mem_nhds (hD.isClosed.isOpen_compl.mem_nhds SM),self_mem_nhdsWithin]with q hq hqS
   rcases hqS with rfl | ⟨x,hx,rfl⟩
   ·rw[mem_preimage,extend_zero]
    exact h0
   ·rw[mem_preimage,K9 hx]
    by_contra hV'
    exact hq ⟨x,⟨f x,hV',XV hx⟩,rfl⟩
  ·have h0:collapse h x none≠0:=ne_of_gt hx
   have h2:ContinuousAt f (expand (collapse h x)):=by
    rw[Qz hx]
    exact SK.continuousAt ((isOpen_lt continuous_const hh).mem_nhds hx)
   have h3:ContinuousAt (fun q=>collapse k (f (expand q))) (collapse h x):=(K8 hk.cont).continuousAt.comp (h2.comp (WQ h0))
   refine(h3.congr ?_).continuousWithinAt
   filter_upwards [(isOpen_ne_fun (continuous_apply none) continuous_const).mem_nhds h0]with q hq
   exact(if_neg hq).symm))
lemma SN {f:Space n->Space n}(hf:MapsTo f {x | 0<h x} {y | 0<k y}){z:Option (Fin n)->ℝ}(hz:z∈ZU h):extend k f z=0↔z=0:=by
 aesop(add norm-200(by
  rcases hz with rfl | ⟨x,hx,rfl⟩
  ·simp[extend_zero]
  ·rw[K9 hx]
   exact iff_of_false (Jv (hf hx)) (Jv hx)))
lemma qp {f:Space n->Space n}(hf:MapsTo f {x | 0<h x} {y | 0<k y}){B:Set (Space n)}(hB:B⊆{y | 0<k y}){z:Option (Fin n)->ℝ}(hz:z∈ZU h):extend k f z∈collapse k '' B↔z∈collapse h '' ({x | 0<h x}∩f ⁻¹' B):=by
 aesop(add norm-200(by
  rcases hz with rfl | ⟨x,hx,rfl⟩
  ·rw[extend_zero]
   refine iff_of_false ?_ ?_
   ·rintro⟨y,hy,h1⟩
    exact Jv (hB hy) h1
   ·rintro⟨x,⟨hx,-⟩,h1⟩
    exact Jv hx h1
  ·rw[K9 hx]
   constructor
   ·rintro⟨y,hy,h1⟩
    have h2:y=f x:=UJ k (hB hy) (hf hx) h1
    subst h2
    exact⟨x,⟨hx,hy⟩,rfl⟩
   ·rintro⟨x',⟨Zj,hy⟩,h1⟩
    have h2:x'=x:=UJ h Zj hx h1
    rw[<-h2]
    exact⟨f x',hy,rfl⟩))
lemma qr (hh:XW h){Q:Set (Option (Fin n)->ℝ)}(hQ:SA.IsSemialgebraic Q):SA.IsSemialgebraic (collapse h '' {x | (fun o:Option (Fin n)=>o.elim (h x) x)∈Q}):=by
 aesop(add norm-200(by
  have h1:=SA.IsSemialgebraic.Vs (fun o:Option (Fin n)=>o.elim (MvPolynomial.X none) (fun i=>MvPolynomial.X none*MvPolynomial.X (some i)):_->MvPolynomial (Option (Fin n)) ℝ) ((Qi.1 hh.graph).inter hQ)
  convert h1 using 1
  ext p
  constructor
  ·rintro⟨x,hx,rfl⟩
   refine⟨fun o=>o.elim (h x) x,⟨rfl,hx⟩,?_⟩
   funext o
   cases o <;> simp[collapse,SA.IsSemialgebraic.Xt]
  ·rintro⟨q,⟨hq,SP⟩,rfl⟩
   have h2:(fun o:Option (Fin n)=>o.elim (h fun i=>q (some i)) fun i=>q (some i))=q:=by
    funext o
    cases o with
    | none=>exact hq.symm
    | some i=>rfl
   refine⟨fun i=>q (some i),?_,?_⟩
   ·rw[mem_setOf_eq,h2]
    exact SP
   ·funext o
    have h3:q none=h fun i=>q (some i):=hq
    cases o <;> simp[collapse,SA.IsSemialgebraic.Xt,h3]))
lemma qs (hh:XW h){A:Set (Space n)}(hA:IsSemialgebraic A):SA.IsSemialgebraic (collapse h '' A):=qr hh (SA.IsSemialgebraic.preimage_comp some (Qi.1 hA))
lemma qt {σ:Type}[Finite σ]:SA.IsSemialgebraic ({0}:Set (σ->ℝ)):=by
 aesop(add norm-200(by
  have h1:=SA.IsSemialgebraic.Vs (σ:=σ) (fun _:σ=>(0:MvPolynomial σ ℝ)) (S:={x | 0<MvPolynomial.eval x 1}) (.pos 1)
  convert h1 using 1
  ext p
  constructor
  ·rintro rfl
   exact⟨0,by simp,by funext i; simp[SA.IsSemialgebraic.Xt]⟩
  ·rintro⟨q,-,rfl⟩
   funext i
   simp[SA.IsSemialgebraic.Xt]))
lemma SQ {σ:Type}{S T:Set (σ->ℝ)}(hS:SA.IsSemialgebraic S)(hT:SA.IsSemialgebraic T):SA.IsSemialgebraic (S∪T):=Qi.1 ((Qi.2 hS).union (Qi.2 hT))
lemma SR (hh:XW h):SA.IsSemialgebraic (ZU h):=by
 aesop(add norm-200(by
  have h1:=qr hh (.pos (MvPolynomial.X none))
  have h2:{x:Space n | (fun o:Option (Fin n)=>o.elim (h x) x)∈{x | 0<MvPolynomial.eval x (MvPolynomial.X none)}}={x | 0<h x}:=by
   ext x
   simp
  rw[h2]at h1
  rw[ZU,insert_eq]
  exact SQ qt h1))
end SI
section Model
variable {n:ℕ} {h:Space n->ℝ} {ν:Type} [Fintype ν] {K:Geometry.SimplicialComplex ℝ (ν->ℝ)} {u:(ν->ℝ)->Option (Fin n)->ℝ} {N:ℕ} {σ:Fin N->Finset (ν->ℝ)} {ι:Type} {A:ι->Set (Space n)}
def cell (h:Space n->ℝ)(u:(ν->ℝ)->Option (Fin n)->ℝ)(t:Finset (ν->ℝ)):Set (Space n):={x | 0<h x/\collapse h x∈u '' Z4 t}
lemma SS (ZL:u '' K.space=ZU h){t:Finset (ν->ℝ)}(ht:t∈K.faces)(h0:∀z∈Z4 t,u z≠0):cell h u t=(expand∘u) '' Z4 t:=by
 aesop(add norm-200(by
  ext x
  constructor
  ·rintro⟨hx,z,hz,h1⟩
   exact⟨z,hz,by rw[Function.comp,h1,Qz hx]⟩
  ·rintro⟨z,hz,rfl⟩
   obtain⟨-,h1,h2⟩:=Y9 (ZL ▸ mem_image_of_mem u (Y8 ht hz)) (h0 z hz)
   exact⟨h1,z,hz,h2.symm⟩))
lemma model (hh:XW h)(hK:K.faces.Finite)(Ka:ContinuousOn u K.space)(Kb:InjOn u K.space)(ZL:u '' K.space=ZU h)(hσ:Function.Injective σ)(Xr:∀i,σ i∈K.faces)(hm:∀i j,σ i⊆σ j->i<=j)(h0:∀i,∀z∈Z4 (σ i),u z≠0)(h1:∀t∈K.faces,(∃ i,σ i=t)\/∀z∈Z4 t,u z=0)(hA:∀j,A j⊆{x | 0<h x})(qw:∀j,∀t∈K.faces,u '' Z4 t⊆collapse h '' A j\/Disjoint (u '' Z4 t) (collapse h '' A j)):K3 {x | 0<h x} (fun i j=>σ i⊆σ j) (fun i=>cell h u (σ i)) A (fun j=>{i | u '' Z4 (σ i)⊆collapse h '' A j}):=by
 aesop(add norm-200(by
  have Jw:∀z∈K.space,u z∈ZU h:=fun z hz=>ZL ▸ mem_image_of_mem u hz
  have Q7:=fun i=>Y8 (Xr i)
  have Z7:=fun i=>K.nonempty_of_mem_faces (Xr i)
  have UK:=fun i=>SS ZL (Xr i) (h0 i)
  have Zv:∀i,∀z∈Z4 (σ i),ContinuousWithinAt (expand∘u) K.space z:=by
   intro i z hz
   have h2:=Y9 (Jw z (Q7 i hz)) (h0 i z hz)
   exact(WQ h2.1.ne').comp_continuousWithinAt (Ka z (Q7 i hz))
  have XU:∀p∈ZU h,p≠0->∃i,p∈u '' Z4 (σ i):=by
   intro p hp J5
   rw[<-ZL]at hp
   obtain⟨z,hz,rfl⟩:=hp
   obtain⟨t,ht,ZG⟩:=SE hz
   rcases h1 t ht with⟨i,rfl⟩ | h2
   ·exact⟨i,z,ZG,rfl⟩
   ·exact absurd (h2 z ZG) J5
  have QA:∀j,∀p∈collapse h '' A j,p∈ZU h/\p≠0:=by
   rintro j _ ⟨x,hx,rfl⟩
   exact⟨mem_insert_of_mem _ ⟨x,hA j hx,rfl⟩,Jv (hA j hx)⟩
  have UL:∀j,∀p∈collapse h '' A j,∃i,u '' Z4 (σ i)⊆collapse h '' A j/\p∈u '' Z4 (σ i):=by
   intro j p hp
   obtain⟨i,hi⟩:=XU p (QA j p hp).1 (QA j p hp).2
   exact⟨i,(qw j _ (Xr i)).resolve_right fun h2=>Set.disjoint_left.1 h2 hi hp,hi⟩
  have ST:∀j,A j=⋃i∈{i | u '' Z4 (σ i)⊆collapse h '' A j},cell h u (σ i):=by
   intro j
   ext x
   simp only[mem_iUnion]
   constructor
   ·intro hx
    obtain⟨i,hi,Zj⟩:=UL j _ (mem_image_of_mem _ hx)
    exact⟨i,hi,hA j hx,Zj⟩
   ·rintro⟨i,hi,hx,Zj⟩
    obtain⟨y,hy,Zc⟩:=hi Zj
    rwa [<-UJ h (hA j hy) hx Zc]
  refine⟨fun _=>Subset.rfl,fun _ _ _=>Subset.trans,hm,fun i=>?_,fun i=>?_,?_,?_,?_,ST,?_,?_⟩
  ·simp only[UK]
   exact(JN (Z7 i)).image _
  ·simp only[UK]
   exact SD.isPreconnected.image _ fun z hz=>(Zv i z hz).mono (Q7 i)
  ·ext x
   simp only[mem_iUnion]
   constructor
   ·rintro⟨i,hx,-⟩
    exact hx
   ·intro hx
    obtain⟨i,hi⟩:=XU _ (mem_insert_of_mem _ ⟨x,hx,rfl⟩) (Jv hx)
    exact⟨i,hx,hi⟩
  ·intro i j Z2
   rw[Set.disjoint_left]
   rintro x ⟨hx,z,hz,h2⟩ ⟨-,z',X5,h3⟩
   have h4:z=z':=Kb (Q7 i hz) (Q7 j X5) (h2.trans h3.symm)
   subst h4
   exact Z2 (hσ (Finset.Subset.antisymm (subset_of_mem (Xr i) (Xr j) hz (Ju X5)) (subset_of_mem (Xr j) (Xr i) X5 (Ju hz))))
  ·intro i j Z2
   simp only[UK]
   rintro _ ⟨z,hz,rfl⟩
   exact((Zv i z hz).mono (Q7 j)).mem_closure_image (SG Z2 (Z7 j) hz)
  ·intro j SU Pu
   refine PF.St K hK u Ka Kb σ hσ Xr (collapse h '' A j) _ (fun i hi=>hi) (fun t ht SV=>?_) (fun p hp=>ZL ▸ (QA j p hp).1) ?_ ?_
   ·refine(qw j t ht).resolve_left fun h2=>?_
    rcases h1 t ht with⟨i,rfl⟩ | h3
    ·exact SV ⟨i,h2,rfl⟩
    ·obtain⟨z,hz⟩:=JN (K.nonempty_of_mem_faces ht)
     exact(QA j _ (h2 ⟨z,hz,rfl⟩)).2 (h3 z hz)
   ·refine⟨{p | 0<p none}∩expand ⁻¹' A j,?_,?_⟩
    ·refine ContinuousOn.isOpen_inter_preimage (fun p hp=>?_) (isOpen_lt continuous_const (continuous_apply none)) SU
     exact(WQ (ne_of_gt hp)).continuousWithinAt
    ·ext p
     constructor
     ·rintro⟨x,hx,rfl⟩
      refine⟨⟨hA j hx,?_⟩,ZL ▸ (QA j _ ⟨x,hx,rfl⟩).1⟩
      rw[mem_preimage,Qz (hA j hx)]
      exact hx
     ·rintro⟨⟨hp,KG⟩,qx⟩
      rw[ZL]at qx
      exact⟨_,KG,(Y9 qx fun h2=>by
       subst h2
       exact lt_irrefl (0:ℝ) hp).2.2⟩
   ·have e:A j ≃ₜ collapse h '' A j:={ toFun:=fun x=>⟨collapse h x.1,mem_image_of_mem _ x.2⟩,invFun:=fun p=>⟨expand p.1,by
                                        obtain⟨x,hx,h2⟩:=p.2
                                        rw[<-h2,Qz (hA j hx)]
                                        exact hx⟩,left_inv:=fun x=>Subtype.ext (Qz (hA j x.2)),right_inv:=fun p=>Subtype.ext (Y9 (QA j _ p.2).1 (QA j _ p.2).2).2.2,continuous_toFun:=by exact((K8 hh.cont).comp continuous_subtype_val).subtype_mk _,continuous_invFun:=by
                                        refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p=>?_) _
                                        exact(WQ (Y9 (QA j _ p.2).1 (QA j _ p.2).2).1.ne').comp continuous_subtype_val.continuousAt }
    exact e.symm.contractibleSpace
  ·intro j hj T b hb i hi i' UI
   by_contra hne'
   have hS:=hj.image (collapse h) (K8 hh.cont).continuousOn
   have Xl:∀P:Fin N->Prop,IsClosed (⋃ i∈{i | P i},u '' convexHull ℝ (σ i:Set (ν->ℝ))):=by
    intro P
    refine(Set.toFinite _).isClosed_biUnion fun i _=>IsCompact.isClosed ?_
    exact((σ i).finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn (Ka.mono (K.convexHull_subset_space (Xr i)))
   set I:Set (Fin N):={i | u '' Z4 (σ i)⊆collapse h '' A j}with hI
   have KS:∀(P:Fin N->Prop) (i:Fin N),P i->i∈I->(collapse h '' A j∩⋃i∈{i | i∈I/\P i},u '' convexHull ℝ (σ i:Set (ν->ℝ))).Nonempty:=by
    intro P i hP hi
    obtain⟨z,hz⟩:=JN (Z7 i)
    exact⟨u z,hi ⟨z,hz,rfl⟩,mem_biUnion (show i∈{i | i∈I/\P i}from⟨hi,hP⟩) ⟨z,Ju hz,rfl⟩⟩
   obtain⟨p,hp,ZR,qy⟩:=isPreconnected_closed_iff.1 hS _ _ (Xl fun i=>i∈I/\b i=b i') (Xl fun i=>i∈I/\b i≠b i') (by
    intro p hp
    obtain⟨a,ha,z,hz,rfl⟩:=UL j p hp
    by_cases Zd:b a=b i'
    ·exact Or.inl (mem_biUnion (show a∈{i | i∈I/\b i=b i'}from⟨ha,Zd⟩) ⟨z,Ju hz,rfl⟩)
    ·exact Or.inr (mem_biUnion (show a∈{i | i∈I/\b i≠b i'}from⟨ha,Zd⟩) ⟨z,Ju hz,rfl⟩)) (KS (fun i=>b i=b i') i' rfl UI) (KS (fun i=>b i≠b i') i hne' hi)
   obtain⟨a,ha,z,hz,rfl⟩:=UL j p hp
   simp only[mem_iUnion]at ZR qy
   have ZI:∀c,u z∈u '' convexHull ℝ (σ c:Set (ν->ℝ))->σ a⊆σ c:=by
    rintro c ⟨z',X5,h2⟩
    have h3:z'=z:=Kb (K.convexHull_subset_space (Xr c) X5) (Q7 a hz) h2
    subst h3
    exact subset_of_mem (Xr a) (Xr c) hz X5
   obtain⟨c,⟨hc,JP⟩,XG⟩:=ZR
   obtain⟨c',⟨ZE,SW⟩,SX⟩:=qy
   exact SW ((hb a ha c' ZE (ZI c' SX)).symm.trans ((hb a ha c hc (ZI c XG)).trans JP))))
end Model
lemma SY {E:Type*}(F:Set (Finset E))(hF:F.Finite):∃(N:ℕ) (σ:Fin N->Finset E),Function.Injective σ/\range σ=F/\∀i j,σ i⊆σ j->i<=j:=by
 aesop(add norm-200(by
  classical
  have:Fintype F:=hF.fintype
  let _:Fintype (LinearExtension F):=‹Fintype F›
  let e:Fin (Fintype.card (LinearExtension F)) ≃o LinearExtension F:=Fintype.orderIsoFinOfCardEq _ rfl
  let g:LinearExtension F->F:=fun x=>x
  refine⟨_,fun i=>(g (e i)).1,fun i j Z2=>e.injective (Subtype.ext Z2),?_,fun i j Z2=>?_⟩
  ·ext t
   constructor
   ·rintro⟨i,rfl⟩
    exact(g (e i)).2
   ·intro ht
    exact⟨e.symm (toLinearExtension ⟨t,ht⟩),by
     show (g (e (e.symm _))).1=t
     rw[e.apply_symm_apply]
     rfl⟩
  ·have h1:(e i:LinearExtension F)<=e j:=(toLinearExtension (α:=F)).monotone' (show (g (e i)).1⊆(g (e j)).1 from Z2)
   exact e.le_iff_le.1 h1))
lemma SZ (H:YH){n:ℕ}{h k:Space n->ℝ}(hh:XW h)(hk:XW k)(hN:NashDiffeomorphic {x | 0<h x} {y | 0<k y}){ι κ:Type}[Finite ι][Finite κ](A:ι->Set (Space n))(B:κ->Set (Space n))(hA:∀i,IsSemialgebraic (A i))(qz:∀i,A i⊆{x | 0<h x})(hB:∀j,IsSemialgebraic (B j))(UM:∀j,B j⊆{y | 0<k y}):∃(N:ℕ) (le:Fin N->Fin N->Prop) (cel qA:Fin N->Set (Space n)) (I:ι->Set (Fin N)) (J:κ->Set (Fin N)),K3 {x | 0<h x} le cel A I/\K3 {y | 0<k y} le qA B J:=by
 aesop(add norm-200(by
  obtain⟨f,g,hf,hg,hi,af,ag,sf,sg⟩:=hN
  obtain⟨ν,hν,K,u,hK,Ka,Kb,ZL,UN⟩:=H (Option (Fin n)) (ZU h) (Option (ι ⊕ κ)) (fun o=>o.elim {0} (Sum.elim (fun i=>collapse h '' A i) (fun j=>collapse h '' ({x | 0<h x}∩f ⁻¹' B j)))) (SJ hh) (SR hh) (by
   rintro (_ | (i | j))
   ·exact qt
   ·exact qs hh (hA i)
   ·exact qs hh (TQ sf (hB j))) (by
   rintro (_ | (i | j))
   ·exact singleton_subset_iff.2 (mem_insert _ _)
   ·exact(image_mono (qz i)).trans (subset_insert _ _)
   ·exact(image_mono inter_subset_left).trans (subset_insert _ _))
  have Jw:MapsTo u K.space (ZU h):=fun x hx=>ZL ▸ mem_image_of_mem u hx
  have hl:=qn hf hi.1
  have hr:=qn hg hi.2
  have R0:extend k f '' ZU h=ZU k:=(mapsTo_extend hf).image_subset.antisymm fun z hz=>
   ⟨extend h g z,mapsTo_extend hg hz,hr hz⟩
  obtain⟨N,σ,hσ,qB,hm⟩:=SY {t∈K.faces | ∀z∈Z4 t,u z≠0} (hK.subset fun t ht=>ht.1)
  have Ya:∀i,σ i∈K.faces/\∀z∈Z4 (σ i),u z≠0:=fun i=>by
   have:σ i∈range σ:=mem_range_self i
   rwa [qB]at this
  have h1:∀t∈K.faces,(∃ i,σ i=t)\/∀z∈Z4 t,u z=0:=by
   intro t ht
   rcases UN none t ht with h2 | h2
   ·exact Or.inr fun z hz=>h2 ⟨z,hz,rfl⟩
   ·refine Or.inl ?_
    have:t∈range σ:=by
     rw[qB]
     exact⟨ht,fun z hz h3=>Set.disjoint_left.1 h2 ⟨z,hz,rfl⟩ h3⟩
    exact this
  have hz:∀t∈K.faces,∀z∈Z4 t,(extend k f (u z)=0↔u z=0):=fun t ht z hz=>
   SN hf (Jw (Y8 ht hz))
  refine⟨N,_,_,_,_,_,model hh hK Ka Kb ZL hσ (fun i=>(Ya i).1) hm (fun i=>(Ya i).2) h1 qz (fun j=>UN (some (Sum.inl j))),model (u:=extend k f∘u) hk hK ((continuousOn_extend hh.cont hk hf hg hi.1 af.continuousOn ag.continuousOn).comp Ka Jw) (hl.injOn.comp Kb Jw) (by rw[image_comp,ZL,R0]) hσ (fun i=>(Ya i).1) hm (fun i z qC=>fun h2=>(Ya i).2 z qC ((hz _ (Ya i).1 z qC).1 h2)) (fun t ht=>(h1 t ht).imp_right fun h2 z ZG=>(hz t ht z ZG).2 (h2 z ZG)) UM ?_⟩
  intro j t ht
  refine(UN (some (Sum.inr j)) t ht).imp ?_ ?_
  ·rintro h2 _ ⟨z,ZG,rfl⟩
   exact(qp hf (UM j) (Jw (Y8 ht ZG))).2 (h2 ⟨z,ZG,rfl⟩)
  ·intro h2
   rw[Set.disjoint_left]at h2 ⊢
   rintro _ ⟨z,ZG,rfl⟩ h3
   exact h2 ⟨z,ZG,rfl⟩ ((qp hf (UM j) (Jw (Y8 ht ZG))).1 h3)))
end OMA.Z0.PE
namespace OMA.Z0.PH1
open OMA.Z0.Cm OMA.S_mo_291250
open scoped Topology
def IsPoly {ι:Type}(f:(ι->ℝ)->ℝ):Prop:=∃p:MvPolynomial ι ℝ,∀x,p.eval x=f x
namespace IsPoly
variable {ι:Type} {f g:(ι->ℝ)->ℝ}
lemma congr (hf:IsPoly f)(h:∀x,f x=g x):IsPoly g:=hf.imp fun _ hp x=>(hp x).trans (h x)
lemma const (c:ℝ):IsPoly (fun _:ι->ℝ=>c):=⟨MvPolynomial.C c,fun x=>by simp⟩
lemma coord (i:ι):IsPoly (fun x:ι->ℝ=>x i):=⟨MvPolynomial.X i,fun x=>by simp⟩
lemma add (hf:IsPoly f)(hg:IsPoly g):IsPoly (fun x=>f x+g x):=by
 aesop(add norm-200(by
  obtain⟨p,hp⟩:=hf
  obtain⟨q,hq⟩:=hg
  exact⟨p+q,fun x=>by simp[hp,hq]⟩))
lemma mul (hf:IsPoly f)(hg:IsPoly g):IsPoly (fun x=>f x*g x):=by
 aesop(add norm-200(by
  obtain⟨p,hp⟩:=hf
  obtain⟨q,hq⟩:=hg
  exact⟨p*q,fun x=>by simp[hp,hq]⟩))
lemma sub (hf:IsPoly f)(hg:IsPoly g):IsPoly (fun x=>f x-g x):=(hf.add ((const (-1)).mul hg)).congr fun x=>by rw[neg_one_mul,sub_eq_add_neg]
lemma pow (hf:IsPoly f)(n:ℕ):IsPoly (fun x=>f x^n):=by
 aesop(add norm-200(by
  obtain⟨p,hp⟩:=hf
  exact⟨p^n,fun x=>by simp[hp]⟩))
lemma sum {κ:Type}(s:Finset κ){f:κ->(ι->ℝ)->ℝ}(h:∀k,IsPoly (f k)):IsPoly (fun x=>∑k∈s,f k x):=by
 aesop(add norm-200(by
  choose p hp using h
  exact⟨∑ k∈s,p k,fun x=>by simp[hp]⟩))
lemma continuous (hf:IsPoly f):Continuous f:=by
 aesop(add norm-200(by
  obtain⟨p,hp⟩:=hf
  rw[<-funext hp]
  exact MvPolynomial.continuous_eval p))
lemma Kc (hf:IsPoly f)(hg:IsPoly g):IsSemialgebraic {x | f x<g x}:=by
 aesop(add norm-200(by
  obtain⟨p,hp⟩:=hg.sub hf
  have h:{x | f x<g x}={x | 0<p.eval x}:=by
   ext x
   change f x<g x↔0<p.eval x
   rw[hp,sub_pos]
  rw[h]
  exact IsSemialgebraic.positive p))
lemma Kd (hf:IsPoly f)(hg:IsPoly g):IsSemialgebraic {x | f x=g x}:=by
 aesop(add norm-200(by
  obtain⟨p,hp⟩:=hf.sub hg
  have h:{x | f x=g x}={x | p.eval x=0}:=by
   ext x
   change f x=g x↔p.eval x=0
   rw[hp,sub_eq_zero]
  rw[h]
  exact IsSemialgebraic.zero p))
lemma R1 (hf:IsPoly f)(hg:IsPoly g):IsSemialgebraic {x | f x<=g x}:=by
 aesop(add norm-200(by
  have h:{x | f x<=g x}={x | g x<f x}ᶜ:=by
   ext x
   exact(not_lt (a:=g x) (b:=f x)).symm
  rw[h]
  exact(hg.Kc hf).compl))
lemma R2 (hf:IsPoly f)(hg:IsPoly g):IsOpen {x | f x<g x}:=isOpen_lt hf.continuous hg.continuous
lemma comp {κ:Type}(hf:IsPoly f)(e:ι->κ):IsPoly (fun x:κ->ℝ=>f fun i=>x (e i)):=by
 aesop(add norm-200(by
  obtain⟨p,hp⟩:=hf
  exact⟨MvPolynomial.rename e p,fun x=>by rw[MvPolynomial.eval_rename]; exact hp _⟩))
end IsPoly
def ZV {ι:Type}(f:(ι->ℝ)->ℂ):Prop:=IsPoly (fun x=>(f x).re)/\IsPoly (fun x=>(f x).im)
namespace ZV
variable {ι:Type} {f g:(ι->ℝ)->ℂ}
lemma const (c:ℂ):ZV (fun _:ι->ℝ=>c):=⟨IsPoly.const c.re,IsPoly.const c.im⟩
lemma mul (hf:ZV f)(hg:ZV g):ZV (fun x=>f x*g x):=⟨((hf.1.mul hg.1).sub (hf.2.mul hg.2)).congr fun _=>(Complex.mul_re _ _).symm,((hf.1.mul hg.2).add (hf.2.mul hg.1)).congr fun _=>(Complex.mul_im _ _).symm⟩
lemma pow (hf:ZV f)(n:ℕ):ZV (fun x=>f x^n):=by
 aesop(add norm-200(by
  induction n with
  | zero=>simpa only[pow_zero]using const (ι:=ι) 1
  | succ n ih=>simpa only[pow_succ]using ih.mul hf))
lemma conjugate (hf:ZV f):ZV (fun x=>(starRingEnd ℂ) (f x)):=⟨hf.1.congr fun _=>(Complex.conj_re _).symm,((IsPoly.const 0).sub hf.2).congr fun _=>by rw[Complex.conj_im,zero_sub]⟩
lemma normSq (hf:ZV f):IsPoly (fun x=>Complex.normSq (f x)):=((hf.1.mul hf.1).add (hf.2.mul hf.2)).congr fun _=>(Complex.normSq_apply _).symm
lemma Kd (hf:ZV f)(hg:ZV g):IsSemialgebraic {x | f x=g x}:=by
 aesop(add norm-200(by
  have h:{x | f x=g x}={x | (f x).re=(g x).re}∩{x | (f x).im=(g x).im}:=by
   ext x
   exact Complex.ext_iff
  rw[h]
  exact(hf.1.Kd hg.1).inter (hf.2.Kd hg.2)))
end ZV
section subst
variable {κ:Type} (s:Fin 6->κ)
lemma QW:ZV (fun z:κ->ℝ=>ca fun i=>z (s i)):=⟨IsPoly.coord _,IsPoly.coord _⟩
lemma Yb:ZV (fun z:κ->ℝ=>cb fun i=>z (s i)):=⟨IsPoly.coord _,IsPoly.coord _⟩
lemma Yc:ZV (fun z:κ->ℝ=>cc fun i=>z (s i)):=⟨IsPoly.coord _,IsPoly.coord _⟩
lemma p_lam (e:ℕ):IsPoly (fun z:κ->ℝ=>lam e fun i=>z (s i)):=((((Yc s).pow 7).mul ((QW s).conjugate.pow e)).mul (Yb s)).1
lemma WR:IsPoly (fun z:κ->ℝ=>nga fun i=>z (s i)):=(QW s).normSq.sub ((IsPoly.const 4).mul (Yb s).normSq)
lemma WS:IsPoly (fun z:κ->ℝ=>ngb fun i=>z (s i)):=(Yb s).normSq.sub ((IsPoly.const 4).mul (QW s).normSq)
end subst
lemma Jx {P:Fin 4->Prop}(h0:P 0)(h1:P 1)(h2:P 2)(h3:P 3):∀y,P y
 | 0=>h0 | 1=>h1 | 2=>h2 | 3=>h3
lemma qD {P:Fin 6->Prop}(h0:P 0)(h1:P 1)(h2:P 2)(h3:P 3)(h4:P 4)(h5:P 5):∀y,P y
 | 0=>h0 | 1=>h1 | 2=>h2 | 3=>h3 | 4=>h4 | 5=>h5
def SO {ι:Type}(A:Set (ι->ℝ)):Prop:=IsSemialgebraic A/\IsOpen A
lemma SO.or {ι:Type}{A B:Set (ι->ℝ)}(h:SO A)(h':SO B):SO (A∪B):=⟨h.1.union h'.1,h.2.union h'.2⟩
lemma SO.and {ι:Type}{A B:Set (ι->ℝ)}(h:SO A)(h':SO B):SO (A∩B):=⟨h.1.inter h'.1,h.2.inter h'.2⟩
lemma IsPoly.so {ι:Type}{f g:(ι->ℝ)->ℝ}(hf:IsPoly f)(hg:IsPoly g):SO {x | f x<g x}:=⟨hf.Kc hg,hf.R2 hg⟩
lemma P0 {ι:Type}:IsPoly (fun _:ι->ℝ=>(0:ℝ)):=IsPoly.const 0
lemma Yd {ι:Type}{f:(ι->ℝ)->ℂ}(hf:ZV f):∀y,SO {z | f z∈sl y}:=by
 aesop(add norm-200(by
  have h:{z | (f z).im<0}∪{z | 0<(f z).im}={z | (f z).im≠0}:=Set.ext fun z=>lt_or_lt_iff_ne (a:=(f z).im) (b:=0)
  have a3:=P0.so hf.2
  have a4:=hf.2.so P0
  have a5:=h ▸ a4.or a3
  exact Jx ((P0.so hf.1).or a5) ((hf.1.so P0).or a5) a3 a4))
lemma R3 {ι:Type}{f:(ι->ℝ)->ℂ}(hf:ZV f):∀y,IsSemialgebraic {z | f z∈hp y}:=Jx (P0.Kc hf.1) (P0.Kc hf.2) (hf.1.Kc P0) (hf.2.Kc P0)
abbrev s6 (i:Fin 6):Fin (3*6):=idx 6 (Sum.inl i)
lemma qE (e:ℕ):IsOpen (X8 e):=((P0.so (p_lam id e)).or ((P0.so (WR id)).or (P0.so (WS id)))).2
lemma Jy (e:ℕ):SO {z | 0<lam e (pr 6 z)}:=P0.so (p_lam s6 e)
lemma UO:SO {z | 0<nga (pr 6 z)}:=P0.so (WR s6)
lemma UP:SO {z | 0<ngb (pr 6 z)}:=P0.so (WS s6)
lemma qF (e:ℕ):SO (Qy e):=(Jy e).or (UO.or UP)
lemma qG (e:ℕ):IsOpen (Qy e):=(qF e).2
lemma qH (e:ℕ):IsSemialgebraic (Qy e):=(qF e).1
lemma qI (e:ℕ):∀p:Pc,(∀ i,p≠ .arc i)->SO (pc e p)
 | .u1,_=>(Jy e).or UO
 | .u2,_=>(Jy e).or UP
 | .a y,_=>((Jy e).or UO).and (Yd (QW s6) y)
 | .b y,_=>((Jy e).or UP).and (Yd (Yb s6) y)
 | .c x,_=>(Jy e).and (Yd (Yc s6) x)
 | .ca x y,_=>(Jy e).and ((Yd (Yc s6) x).and (Yd (QW s6) y))
 | .arc i,h=>absurd rfl (h i)
lemma qJ (e:ℕ)(p:Pc)(hp:∀i,p≠ .arc i):IsOpen (pc e p):=(qI e p hp).2
lemma qK (e:ℕ)(p:Pc):IsSemialgebraic (pc e p):=by
 aesop(add norm-200(by
  by_cases h:∀i,p≠ .arc i
  ·exact(qI e p h).1
  ·obtain⟨i,rfl⟩:=not_forall_not.1 h
   exact((Yc s6).Kd (ZV.const 1)).inter (((Yb s6).Kd ((QW s6).pow e)).inter (R3 (QW s6) i))))
lemma Ke {y:Fin 4}{z:ℂ}(h:z∈sl y):z≠0:=by
 aesop(add norm-200(by
  rintro rfl
  exact Jx (P:=fun y=>(0:ℂ)∉sl y) (fun h=>h.elim (lt_irrefl _) fun h=>h rfl) (fun h=>h.elim (lt_irrefl _) fun h=>h rfl) (lt_irrefl (0:ℝ)) (lt_irrefl (0:ℝ)) y h))
lemma R4 {y:Fin 4}{z:ℂ}(h:z∈hp y):z≠0:=by
 aesop(add norm-200(by
  rintro rfl
  have h0:=lt_irrefl (0:ℝ)
  exact Jx (P:=fun y=>(0:ℂ)∉hp y) h0 h0 h0 h0 y h))
lemma UQ {a c:ℂ}(e:ℕ)(ha:a≠0)(hc:c≠0):0<(c^7*(starRingEnd ℂ a)^e*(a^e*(starRingEnd ℂ c)^7)).re:=by
 aesop(add norm-200(by
  have h:a^e*(starRingEnd ℂ c)^7=starRingEnd ℂ (c^7*(starRingEnd ℂ a)^e):=by rw[map_mul,map_pow,map_pow,Complex.conj_conj,mul_comm]
  rw[h,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_pos.2 (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ ((map_ne_zero _).2 ha)))))
lemma R5 {e:ℕ}{i:Fin 4}{x:Space 6}(h:x∈pc6 e (.arc i)):0<lam e x:=by
 aesop(add norm-200(by
  obtain⟨h1,h2,h3⟩:=h
  have h4:=UQ e (R4 h3) one_ne_zero
  rw[map_one,one_pow,mul_one]at h4
  rw[lam,h1,h2,one_pow]
  exact h4))
lemma qM (e:ℕ)(_he:e=1\/e=2)(p:Pc):pc e p⊆Qy e:=by
 aesop(add norm-200(by
  intro z hz
  cases p with
  | u1=>exact hz.imp_right Or.inl
  | u2=>exact hz.imp_right Or.inr
  | a y=>exact hz.1.imp_right Or.inl
  | b y=>exact hz.1.imp_right Or.inr
  | c x=>exact Or.inl hz.1
  | ca x y=>exact Or.inl hz.1
  | arc i=>exact Or.inl (R5 hz)))
lemma contr {E E':Type}[AddCommGroup E][Module ℝ E][TopologicalSpace E][ContinuousAdd E][ContinuousSMul ℝ E][AddCommGroup E'][Module ℝ E'][TopologicalSpace E'][ContinuousAdd E'][ContinuousSMul ℝ E']{S:Set E}{Q:Set E'}{q:E'}(hq:q∈Q)(hQ:StarConvex ℝ q Q){i:E->E'}{r:E'->E}(hi:Continuous i)(hr:Continuous r)(mi:Set.MapsTo i S Q)(mr:Set.MapsTo r Q S)(seg:∀x∈S,∀t:ℝ,0<=t->t<=1->(1-t)•x+t•r (i x)∈S):ContractibleSpace S:=by
 aesop(add norm-200(by
  have:=hQ.contractibleSpace ⟨q,hq⟩
  let I:C(S,Q):=⟨mi.restrict,hi.continuousOn.mapsToRestrict mi⟩
  let R:C(Q,S):=⟨mr.restrict,hr.continuousOn.mapsToRestrict mr⟩
  obtain⟨y,hy⟩:=((id_nullhomotopic Q).comp_left I).comp_right R
  rw[contractible_iff_id_nullhomotopic]
  refine⟨y,ContinuousMap.Homotopic.trans ⟨?_⟩ hy⟩
  exact { toFun:=fun p=>⟨(1-(p.1:ℝ))•(p.2:E)+(p.1:ℝ)•r (i p.2),seg _ p.2.2 _ p.1.2.1 p.1.2.2⟩,continuous_toFun:=by
           refine Continuous.subtype_mk ?_ _
           have h1:Continuous fun p:unitInterval×S=>(p.1:ℝ):=by fun_prop
           have h2:Continuous fun p:unitInterval×S=>(p.2:E):=by fun_prop
           exact((continuous_const.sub h1).smul h2).add (h1.smul (hr.comp (hi.comp h2))),map_zero_left:=fun x=>Subtype.ext (by simp),map_one_left:=fun x=>Subtype.ext (by simp; rfl) }))
def st:Fin 4->ℂ:=![1,-1,Complex.I,-Complex.I]
lemma Ye:∀y,st y∈sl y:=Jx (Or.inl (one_pos (α:=ℝ))) (Or.inl (neg_one_lt_zero (R:=ℝ))) (one_pos (α:=ℝ)) (neg_one_lt_zero (R:=ℝ))
lemma UR:∀y,StarConvex ℝ (st y) (sl y):=by
 aesop(add norm-200(by
  have h:=Complex.starConvex_one_slitPlane
  refine Jx h (fun z hz a b ha hb Zd=>?_) ((convex_halfSpace_im_gt 0).starConvex (Ye 2)) ((convex_halfSpace_im_lt 0).starConvex (Ye 3))
  have:=h (y:=-z) (hz.imp neg_pos.2 neg_ne_zero.2) ha hb Zd
  rw[smul_neg,<-neg_neg (a•(1:ℂ)),<-neg_add,<-smul_neg]at this
  exact this.imp neg_pos.1 neg_ne_zero.1))
def em (x:Space 6):Space (3*6):=fun k=>Sum.elim x (fun _=>0) ((idx 6).symm k)
lemma US (x:Space 6):pr 6 (em x)=x:=by
 funext i
 simp[pr,em]
lemma qN:Continuous em:=by
 aesop(add norm-200(by
  refine continuous_pi fun k=>?_
  rcases h:(idx 6).symm k with j | j
  ·simp only[em,h,Sum.elim_inl]
   exact continuous_apply j
  ·simp only[em,h,Sum.elim_inr]
   exact continuous_const))
def mk6 (a b c:ℂ):Space 6:=![a.re,a.im,b.re,b.im,c.re,c.im]
lemma WT {X:Type}[TopologicalSpace X]{a b c:X->ℂ}(ha:Continuous a)(hb:Continuous b)(hc:Continuous c):Continuous fun x=>mk6 (a x) (b x) (c x):=by
 aesop(add norm-200(by
  have r:=Complex.continuous_re
  have i:=Complex.continuous_im
  exact continuous_pi (qD (r.comp ha) (i.comp ha) (r.comp hb) (i.comp hb) (r.comp hc) (i.comp hc))))
lemma qO:Continuous (pr 6):=continuous_pi fun _=>continuous_apply _
lemma Jz {f:Space 6->ℂ}(hf:ZV f):Continuous f:=by
 aesop(add norm-200(by
  have h:f=fun x=>((f x).re:ℂ)+((f x).im:ℂ)*Complex.I:=funext fun x=>(Complex.re_add_im _).symm
  rw[h]
  exact(Complex.continuous_ofReal.comp hf.1.continuous).add ((Complex.continuous_ofReal.comp hf.2.continuous).mul continuous_const)))
lemma Kf (t:ℝ)(x y:Space 6)(i j:Fin 6):(⟨((1-t)•x+t•y) i,((1-t)•x+t•y) j⟩:ℂ)=(1-t)•(⟨x i,x j⟩:ℂ)+t•(⟨y i,y j⟩:ℂ):=by
 aesop(add norm-200(by
  apply Complex.ext <;> simp only[Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im] <;> rfl))
lemma qP {E':Type}[AddCommGroup E'][Module ℝ E'][TopologicalSpace E'][ContinuousAdd E'][ContinuousSMul ℝ E']{S:Set (Space 6)}{Q:Set E'}{q:E'}(hq:q∈Q)(hQ:StarConvex ℝ q Q){i:Space 6->E'}{r:E'->Space 6}(hi:Continuous i)(hr:Continuous r)(mi:Set.MapsTo i S Q)(mr:Set.MapsTo r Q S)(seg:∀x∈S,∀t:ℝ,0<=t->t<=1->(1-t)•x+t•r (i x)∈S):ContractibleSpace {z:Space (3*6) | pr 6 z∈S}:=by
 aesop(add norm-200(by
  refine contr hq hQ (i:=fun z=>i (pr 6 z)) (r:=fun u=>em (r u)) (hi.comp qO) (qN.comp hr) (fun z hz=>mi hz) (fun u hu=>?_) (fun z hz t h0 h1=>?_)
  ·change pr 6 (em (r u))∈S
   rw[US]
   exact mr hu
  ·have h:pr 6 ((1-t)•z+t•em (r (i (pr 6 z))))=(1-t)•pr 6 z+t•pr 6 (em (r (i (pr 6 z)))):=rfl
   change pr 6 _∈S
   rw[h,US]
   exact seg _ hz t h0 h1))
lemma UT (t:ℝ)(z:ℂ):(1-t)•z+t•z=z:=by rw[<-add_smul,sub_add_cancel,one_smul]
lemma qQ (t:ℝ)(z:ℂ):(1-t)•z+t•(0:ℂ)=(1-t)•z:=by rw[smul_zero,add_zero]
lemma R6 {l A B s p:ℝ}(hB:0<=B)(hA:0<A)(hs:0<=s)(qR:s<=1)(hp:0<s->0<p)(h:0<l\/0<A-4*B):0<p*l\/0<A-4*(s*s*B):=by
 aesop(add norm-200(by
  rcases hs.eq_or_lt with rfl | h0
  ·right
   rwa [zero_mul,zero_mul,mul_zero,sub_zero]
  ·exact h.imp (mul_pos (hp h0)) fun h=>h.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hB (mul_le_one₀ qR hs qR)) zero_le_four) A)))
lemma qS (a b c:ℂ)(s u v:ℝ)(e:ℕ):((s•c)^7*(starRingEnd ℂ (u•a))^e*(v•b)).re=s^7*u^e*v*(c^7*(starRingEnd ℂ a)^e*b).re:=by
 aesop(add norm-200(by
  rw[RCLike.conj_smul,smul_pow,smul_pow,smul_mul_smul_comm,smul_mul_smul_comm,Complex.smul_re,smul_eq_mul]))
lemma qT {e:ℕ}{S:Set (Space 6)}{y:Fin 4}{r:ℂ->Space 6}(i j k l:Fin 6)(hS:∀x,x∈S↔(0<lam e x\/0<Complex.normSq ⟨x i,x j⟩-4*Complex.normSq ⟨x k,x l⟩)/\(⟨x i,x j⟩:ℂ)∈sl y)(hr:Continuous r)(h:∀a,(⟨r a i,r a j⟩:ℂ)=a/\(⟨r a k,r a l⟩:ℂ)=0/\cc (r a)=0)(hl:∀(s:ℝ) x z,cc z=s•cc x->(⟨z i,z j⟩:ℂ)=⟨x i,x j⟩->(⟨z k,z l⟩:ℂ)=s•⟨x k,x l⟩->∃p:ℝ,(0<s->0<p)/\lam e z=p*lam e x):ContractibleSpace {z:Space (3*6) | pr 6 z∈S}:=by
 aesop(add norm-200(by
  refine qP (Ye y) (UR y) (Jz ⟨IsPoly.coord i,IsPoly.coord j⟩) hr (fun x hx=>((hS x).1 hx).2) (fun a ha=>(hS _).2 ⟨Or.inr ?_,by rwa [(h a).1]⟩) (fun x hx t h0 h1=>(hS _).2 ?_)
  ·rw[(h a).1,(h a).2.1,map_zero,mul_zero,sub_zero]
   exact Complex.normSq_pos.2 (Ke ha)
  ·obtain⟨r1,r2,r3⟩:=h ⟨x i,x j⟩
   generalize r _=u at *
   have e1:=Kf t x u i j
   have e2:=Kf t x u k l
   have e3:cc _=_:=Kf t x u 4 5
   change cc u=0 at r3
   rw[r1,UT]at e1
   rw[r2,qQ]at e2
   rw[show (⟨u 4,u 5⟩:ℂ)=0 from r3,qQ]at e3
   obtain⟨p,hp,h⟩:=hl _ x _ e3 e1 e2
   have hx:=(hS x).1 hx
   rw[h,e1,e2,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal]
   exact⟨R6 (Complex.normSq_nonneg _) (Complex.normSq_pos.2 (Ke hx.2)) (sub_nonneg.2 h1) (sub_le_self 1 h0) hp hx.1,hx.2⟩))
lemma R7 (e:ℕ)(y:Fin 4):ContractibleSpace (pc e (.a y)):=qT (S:=pc6 e (.a y)) (r:=fun a=>mk6 a 0 0) 0 1 2 3 (fun _=>Iff.rfl) (WT continuous_id continuous_const continuous_const) (fun _=>⟨rfl,rfl,rfl⟩) fun s x z hc ha hb=>⟨s^7*1^e*s,fun h=>mul_pos (mul_pos (pow_pos h 7) (pow_pos one_pos e)) h,by rw[lam,lam,<-qS,one_smul,hc,ca,ha,cb,hb]; rfl⟩
lemma R8 (e:ℕ)(y:Fin 4):ContractibleSpace (pc e (.b y)):=qT (S:=pc6 e (.b y)) (r:=fun b=>mk6 0 b 0) 2 3 0 1 (fun _=>Iff.rfl) (WT continuous_const continuous_id continuous_const) (fun _=>⟨rfl,rfl,rfl⟩) fun s x z hc hb ha=>⟨s^7*s^e*1,fun h=>mul_pos (mul_pos (pow_pos h 7) (pow_pos h e)) one_pos,by rw[lam,lam,<-qS,one_smul,hc,ca,ha,cb,hb]; rfl⟩
lemma R9 (e:ℕ)(x y:Fin 4):ContractibleSpace (pc e (.ca x y)):=by
 aesop(add norm-200(by
  refine qP (S:=pc6 e (.ca x y)) (Q:=sl x ×ˢ sl y) (q:=(st x,st y)) ⟨Ye x,Ye y⟩ ((UR x).prod (UR y)) (i:=fun m=>(cc m,ca m)) (r:=fun p=>mk6 p.2 (p.2^e*(starRingEnd ℂ p.1)^7) p.1) ((Jz (Yc id)).prodMk (Jz (QW id))) (WT continuous_snd ((continuous_snd.pow e).mul ((Complex.continuous_conj.comp continuous_fst).pow 7)) continuous_fst) (fun m hm=>hm.2) (fun p hp=>⟨UQ e (Ke hp.2) (Ke hp.1),hp⟩) (fun m hm t h0 h1=>?_)
  have h:=convex_Ioi (0:ℝ) hm.1 (UQ e (Ke hm.2.2) (Ke hm.2.1)) (sub_nonneg.2 h1) h0 (sub_add_cancel 1 t)
  generalize hr:mk6 _ _ _=r
  have ea:ca ((1-t)•m+t•r)=ca m:=(Kf t m r 0 1).trans (hr ▸ UT t _)
  have ec:cc ((1-t)•m+t•r)=cc m:=(Kf t m r 4 5).trans (hr ▸ UT t _)
  have eb:cb ((1-t)•m+t•r)=_:=Kf t m r 2 3
  change 0<lam e _/\cc _∈sl x/\ca _∈sl y
  rw[lam,ea,ec,eb,mul_add,mul_smul_comm,mul_smul_comm,Complex.add_re,Complex.smul_re,Complex.smul_re,<-hr]
  exact⟨h,hm.2⟩))
lemma Ra (e:ℕ)(_he:e=1\/e=2)(p:Pc)(h1:p≠ .u1)(h2:p≠ .u2)(h3:∀x,p≠ .c x)(h4:∀i,p≠ .arc i):ContractibleSpace (pc e p):=by
 aesop(add norm-200(by
  cases p with
  | u1=>exact absurd rfl h1
  | u2=>exact absurd rfl h2
  | a y=>exact R7 e y
  | b y=>exact R8 e y
  | c x=>exact absurd rfl (h3 x)
  | ca x y=>exact R9 e x y
  | arc i=>exact absurd rfl (h4 i)))
lemma Rb:∀i,IsPreconnected (hp i):=Jx (convex_halfSpace_re_gt 0).isPreconnected (convex_halfSpace_im_gt 0).isPreconnected (convex_halfSpace_re_lt 0).isPreconnected (convex_halfSpace_im_lt 0).isPreconnected
lemma Rc:em 0=0:=by
 aesop(add norm-200(by
  funext k
  change Sum.elim (0:Space 6) (fun _=>0) ((idx 6).symm k)=0
  rcases (idx 6).symm k with j | j <;> rfl))
lemma Rd (x:Space 6):mk6 (ca x) (cb x) (cc x)=x:=funext (qD rfl rfl rfl rfl rfl rfl)
lemma Re (e:ℕ)(i:Fin 4):IsPreconnected (pc e (.arc i)):=by
 aesop(add norm-200(by
  have hc:Continuous fun p:ℂ×Space (3*6)=>p.2+em (mk6 p.1 (p.1^e) 1-pr 6 p.2):=continuous_snd.add (qN.comp ((WT continuous_fst (continuous_fst.pow e) continuous_const).sub (qO.comp continuous_snd)))
  have h:=((Rb i).prod (isPreconnected_univ (α:=Space (3*6)))).image _ hc.continuousOn
  refine(Set.Subset.antisymm ?_ ?_:_=pc e (.arc i)) ▸ h
  ·rintro _ ⟨⟨a,z⟩,⟨h1,-⟩,rfl⟩
   have h2:pr 6 (z+em (mk6 a (a^e) 1-pr 6 z))=mk6 a (a^e) 1:=(congrArg (pr 6 z+·) (US _)).trans (add_sub_cancel _ _)
   change pr 6 _∈pc6 e (.arc i)
   rw[h2]
   exact⟨rfl,rfl,h1⟩
  ·intro z h
   refine⟨(ca (pr 6 z),z),⟨h.2.2,trivial⟩,?_⟩
   change z+em (mk6 (ca (pr 6 z)) (ca (pr 6 z)^e) 1-pr 6 z)=z
   rw[<-h.2.1,<-h.1,Rd,sub_self,Rc,add_zero]))
def SF {ι:Type}(f:(ι->ℝ)->ℝ):Prop:=∀g,IsPoly g->IsSemialgebraic {x | g x=f x}/\IsSemialgebraic {x | f x<=g x}
lemma IsPoly.sf {ι:Type}{f:(ι->ℝ)->ℝ}(hf:IsPoly f):SF f:=fun _ hg=>⟨hg.Kd hf,hf.R1 hg⟩
lemma Rf {a b c:ℝ}:a=max b c↔a=b/\c<=a\/a=c/\b<=a:=by
 aesop(add norm-200(by
  constructor
  ·rintro rfl
   exact(max_choice b c).imp (fun h=>⟨h,le_max_right b c⟩) fun h=>⟨h,le_max_left b c⟩
  ·rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
   exacts [(max_eq_left h).symm,(max_eq_right h).symm]))
lemma SF.max {ι:Type}{f f':(ι->ℝ)->ℝ}(h:SF f)(h':SF f'):SF fun x=>max (f x) (f' x):=fun g hg=>by
 constructor
 ·convert ((h g hg).1.inter (h' g hg).2).union ((h' g hg).1.inter (h g hg).2)using 1
  ext x
  exact Rf
 ·convert (h g hg).2.inter (h' g hg).2 using 1
  ext x
  exact max_le_iff (a:=f x) (b:=f' x) (c:=g x)
lemma Rg {a b c:ℂ}{s:ℝ}(e:ℕ)(h1:1<=s)(ha:‖a‖<=s)(hb:‖b‖<=s)(hc:‖c‖<=s):max 0 (max (c^7*(starRingEnd ℂ a)^e*b).re (max (Complex.normSq a-4*Complex.normSq b) (Complex.normSq b-4*Complex.normSq a)))<=s^(7+e+1):=by
 aesop(add norm-200(by
  have h0:=zero_le_one.trans h1
  have h2:∀{u v:ℂ},‖u‖<=s->Complex.normSq u-4*Complex.normSq v<=s^(7+e+1):=fun {u v} hu=>(sub_le_self _ (mul_nonneg zero_le_four (Complex.normSq_nonneg v))).trans (by
   rw[Complex.normSq_eq_norm_sq]
   exact(pow_le_pow_left₀ (norm_nonneg u) hu 2).trans (pow_le_pow_right₀ h1 (by omega)))
  refine max_le (pow_nonneg h0 _) (max_le ((Complex.re_le_norm _).trans ?_) (max_le (h2 ha) (h2 hb)))
  rw[norm_mul,norm_mul,norm_pow,norm_pow,RCLike.norm_conj,pow_succ s (7+e),pow_add s 7 e]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg c) hc 7) (pow_le_pow_left₀ (norm_nonneg a) ha e) (pow_nonneg (norm_nonneg a) e) (pow_nonneg h0 7)) hb (norm_nonneg b) (mul_nonneg (pow_nonneg h0 7) (pow_nonneg h0 e))))
lemma Rh {m s N:ℝ}{k:ℕ}(hs:0<s)(hm:m<=s^k)(h0:0<=N)(hN:N<=s):m/s^(k+2)*N<=s⁻¹:=by
 aesop(add norm-200(by
  rw[div_mul_eq_mul_div,div_le_iff₀ (pow_pos hs _),pow_succ' s (k+1),inv_mul_cancel_left₀ hs.ne',pow_succ]
  exact mul_le_mul hm hN h0 (pow_nonneg hs.le k)))
lemma UU {n:ℕ}(z:Space n)(i:Fin n): |z i| <=(1+∑i,z i^2)/2:=by
 aesop(add norm-200(by
  have h:=two_mul_le_add_sq 1 |z i|
  rw[mul_one,one_pow,sq_abs]at h
  exact(le_div_iff₀' two_pos).2 (h.trans (add_le_add_right (Finset.single_le_sum (f:=fun i=>z i^2) (fun i _=>sq_nonneg _) (Finset.mem_univ i)) 1))))
lemma qU {S x y:ℝ}(hS:0<=S)(hx:x<=(1+S)/2)(hy:y<=(1+S)/2):x<=2+S/\1+x<=2+S/\x+y<=2+S:=by
 aesop(add norm-200(by
  have h1:0<=1+S:=add_nonneg zero_le_one hS
  have h2:1+S<=2+S:=add_le_add_left one_le_two S
  have h3:=hx.trans (half_le_self h1)
  exact⟨h3.trans h2,(add_le_add_right h3 1).trans_eq (by rw[<-add_assoc,one_add_one_eq_two]),((add_le_add hx hy).trans_eq (add_halves _)).trans h2⟩))
lemma Ri {n k:ℕ}{m s:Space n->ℝ}(hs:∀z,2+∑i,z i^2=s z)(hc:Continuous m)(h0:∀z,0<=m z)(hm:∀z,m z<=s z^k)(hg:SF fun p:Option (Fin n)->ℝ=>m fun i=>p (some i)):XW (fun z=>m z/s z^(k+2))/\∀z,0< m z/s z^(k+2)↔0< m z:=by
 aesop(add norm-200(by
  have hS:∀z:Space n,0<=∑i,z i^2:=fun z=>Finset.sum_nonneg fun i _=>sq_nonneg _
  have s0:∀z,0<s z:=fun z=>hs z ▸ add_pos_of_pos_of_nonneg two_pos (hS z)
  have sp:=fun z=>pow_pos (s0 z) (k+2)
  have ps:IsPoly s:=((IsPoly.const 2).add (IsPoly.sum _ fun i=>(IsPoly.coord i).pow 2)).congr hs
  have hN:∀z:Space n,‖z‖<=s z/\1+‖z‖<=s z:=fun z=>by
   have h:=(pi_norm_le_iff_of_nonneg (x:=z) (half_pos (add_pos_of_pos_of_nonneg one_pos (hS z))).le).2 (UU z)
   have h:=qU (hS z) h h
   rw[hs]at h
   exact⟨h.1,h.2.1⟩
  have h1:∀z:Space n,0<=1+‖z‖:=fun z=>add_nonneg zero_le_one (norm_nonneg z)
  refine⟨⟨hc.div (ps.continuous.pow _) fun z=>(sp z).ne',fun z=>div_nonneg (h0 z) (sp z).le,?_,squeeze_zero (fun z=>mul_nonneg (div_nonneg (h0 z) (sp z).le) (h1 z)) (fun z=>Rh (s0 z) (hm z) (h1 z) (hN z).2) (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_mono (fun z=>(hN z).1) (tendsto_norm_cocompact_atTop (E:=Space n))))⟩,fun z=>div_pos_iff_of_pos_right (sp z)⟩
  convert (hg _ ((IsPoly.coord none).mul ((ps.comp some).pow (k+2)))).1 using 1
  ext p
  exact eq_div_iff (sp _).ne'))
lemma qV (e:ℕ):∃h:Space (3*6)->ℝ,XW h/\{x | 0<h x}=Qy e:=by
 aesop(add norm-200(by
  have hc:∀(z:Space (3*6)) i j,‖(⟨z i,z j⟩:ℂ)‖<=2+∑i,z i^2:=fun z i j=>
   (Complex.norm_le_abs_re_add_abs_im _).trans (qU (Finset.sum_nonneg fun i _=>sq_nonneg _) (UU z i) (UU z j)).2.2
  obtain⟨h1,h2⟩:=Ri (k:=7+e+1) (fun _=>rfl) (continuous_const.max ((p_lam s6 e).continuous.max ((WR s6).continuous.max (WS s6).continuous))) (fun z=>le_max_left 0 _) (fun z=>Rg e (one_le_two.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>sq_nonneg _))) (hc z _ _) (hc z _ _) (hc z _ _)) (P0.sf.max ((p_lam (fun i=>some (s6 i)) e).sf.max ((WR fun i=>some (s6 i)).sf.max (WS fun i=>some (s6 i)).sf)))
  refine⟨_,h1,Set.ext fun z=>(h2 z).trans ?_⟩
  simp only[lt_max_iff,lt_irrefl,false_or]
  rfl))
end OMA.Z0.PH1
namespace OMA.Z0.PG1
open OMA.Z0.Cm Matrix
section Det
variable {R:Type*} [CommRing R]
lemma Rj {m:Type*}[Fintype m][DecidableEq m]{a:m->ℤ}{M:Matrix m m R}(hM:∀i j,M i j≠0->a j+1<=a i):(1+M).det=1:=by
 aesop(add norm-200(by
  have hz:∀i j,a i<=a j->M i j=0:=fun i j Z2=>by
   by_contra h
   have:=hM i j h
   omega
  have hT:(1+M)ᵀ.BlockTriangular a:=fun i j Z2=>by
   have Z7:j≠i:=fun h=>by simp[h]at Z2
   rw[Matrix.transpose_apply,Matrix.add_apply,Matrix.one_apply_ne Z7,hz j i Z2.le,add_zero]
  rw[<-Matrix.det_transpose,hT.det]
  refine Finset.prod_eq_one fun k _=>?_
  have h1:(1+M)ᵀ.toSquareBlock a k=1:=by
   ext ⟨i,hi⟩ ⟨j,hj⟩
   have h0:M j i=0:=hz j i (by omega)
   simp[Matrix.toSquareBlock_def,Matrix.one_apply,h0]
  rw[h1,Matrix.det_one]))
variable {Z:Type} [Fintype Z] [DecidableEq Z]
def Dg (a:Z->ℤ)(n:ℤ)(k:Matrix Z Z R):Prop:=∀i j,k i j≠0->a i=a j+n
omit [Fintype Z] [DecidableEq Z] in
lemma Dg.add {a:Z->ℤ}{n:ℤ}{k l:Matrix Z Z R}(h:Dg a n k)(h':Dg a n l):Dg a n (k+l):=fun i j Z2=>by
 by_cases h0:k i j=0
 ·exact h' i j fun h1=>Z2 (by rw[Matrix.add_apply,h0,h1,add_zero])
 ·exact h i j h0
omit [DecidableEq Z] in
lemma Dg.mul {a:Z->ℤ}{n m:ℤ}{k l:Matrix Z Z R}(h:Dg a n k)(h':Dg a m l):Dg a (n+m) (k*l):=fun i j Z2=>by
 rw[Matrix.mul_apply]at Z2
 obtain⟨x,-,hx⟩:=Finset.exists_ne_zero_of_sum_ne_zero Z2
 have h1:=h i x (left_ne_zero_of_mul hx)
 have h2:=h' x j (right_ne_zero_of_mul hx)
 omega
def Rs (a:Z->ℤ)(n:ℤ)(k:Matrix Z Z R):Prop:=∀i j,k i j≠0->a j+n<=a i
omit [Fintype Z] [DecidableEq Z] in
lemma Dg.rs {a:Z->ℤ}{n m:ℤ}{k:Matrix Z Z R}(h:Dg a n k)(hm:m<=n):Rs a m k:=fun i j Z2=>by have:=h i j Z2; omega
omit [Fintype Z] [DecidableEq Z] in
lemma Rs.add {a:Z->ℤ}{n:ℤ}{k l:Matrix Z Z R}(h:Rs a n k)(h':Rs a n l):Rs a n (k+l):=fun i j Z2=>by
 by_cases h0:k i j=0
 ·exact h' i j fun h1=>Z2 (by rw[Matrix.add_apply,h0,h1,add_zero])
 ·exact h i j h0
omit [Fintype Z] [DecidableEq Z] in
lemma Rs.neg {a:Z->ℤ}{n:ℤ}{k:Matrix Z Z R}(h:Rs a n k):Rs a n (-k):=fun i j Z2=>h i j fun h0=>Z2 (by rw[Matrix.neg_apply,h0,neg_zero])
omit [DecidableEq Z] in
lemma Rs.mul {a:Z->ℤ}{n m r:ℤ}{k l:Matrix Z Z R}(h:Rs a n k)(h':Rs a m l)(hr:r<=n+m):Rs a r (k*l):=fun i j Z2=>by
 rw[Matrix.mul_apply]at Z2
 obtain⟨x,-,hx⟩:=Finset.exists_ne_zero_of_sum_ne_zero Z2
 have h1:=h i x (left_ne_zero_of_mul hx)
 have h2:=h' x j (right_ne_zero_of_mul hx)
 omega
def bl (p q:Z->Prop)(A:Matrix Z Z R):Matrix {z // p z} {z // q z} R:=A.submatrix Subtype.val Subtype.val
def Yf (a:Z->ℤ)(A:Matrix Z Z R):Prop:=∀i j,A i j≠0->(Even (a i)↔¬Even (a j))
omit [Fintype Z] [DecidableEq Z] in
lemma Dg.odd {a:Z->ℤ}{n:ℤ}{k:Matrix Z Z R}(h:Dg a n k)(hn:Odd n):Yf a k:=fun i j Z2=>by
 rw[h i j Z2,Int.even_add']
 simp only[hn,iff_true,<-Int.not_even_iff_odd]
omit [DecidableEq Z] in
lemma Rk {a:Z->ℤ}{A:Matrix Z Z R}(hA:Yf a A)(B:Matrix Z Z R){q:Z->Prop}:bl (fun z=>Even (a z)) q (A*B)=bl (fun z=>Even (a z)) (fun z=>¬Even (a z)) A*bl (fun z=>¬Even (a z)) q B:=by
 aesop(add norm-200(by
  ext i j
  simp only[bl,Matrix.submatrix_apply,Matrix.mul_apply]
  rw[<-Fintype.sum_subtype_add_sum_subtype (fun z=>Even (a z)),Finset.sum_eq_zero,zero_add]
  intro z _
  by_cases h:A i z=0
  ·rw[h,zero_mul]
  ·exact absurd z.2 ((hA i z h).1 i.2)))
def td (a:Z->ℤ)(A:Matrix Z Z R)(e:{z // Even (a z)} ≃ {z // ¬Even (a z)}):R:=(Matrix.of fun i j:{z // Even (a z)}=>A (e i) j).det
lemma qW {a:Z->ℤ}{A B:Matrix Z Z R}(hA:Yf a A)(e:{z // Even (a z)} ≃ {z // ¬Even (a z)}):((bl (fun z=>Even (a z)) (fun z=>¬Even (a z)) A).submatrix id e).det*td a B e=(bl (fun z=>Even (a z)) (fun z=>Even (a z)) (A*B)).det:=by
 aesop(add norm-200(by
  rw[Rk hA,td,<-Matrix.det_mul]
  congr 1
  ext i j
  simp only[Matrix.mul_apply,Matrix.submatrix_apply,Matrix.of_apply,id]
  exact Equiv.sum_comp e fun x=>bl (fun z=>Even (a z)) (fun z=>¬Even (a z)) A i x*bl (fun z=>¬Even (a z)) (fun z=>Even (a z)) B x j))
lemma Rl {a:Z->ℤ}(A:Matrix Z Z R)(e e':{z // Even (a z)} ≃ {z // ¬Even (a z)}):td a A e'=td a A e\/td a A e'=-td a A e:=by
 aesop(add norm-200(by
  have h:(Matrix.of fun i j:{z // Even (a z)}=>A (e' i) j)=(Matrix.of fun i j:{z // Even (a z)}=>A (e i) j).submatrix (e'.trans e.symm) id:=by
   ext i j
   simp
  rw[td,h,Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e'.trans e.symm))with h | h <;> simp[h,td]))
lemma UV {a:Z->ℤ}{M:Matrix Z Z R}(hM:Rs a 1 M)(p:Z->Prop)[DecidablePred p]:(bl p p (1+M)).det=1:=by
 aesop(add norm-200(by
  have h:bl p p (1+M)=1+bl p p M:=by
   ext i j
   simp[bl,Matrix.one_apply,Subtype.ext_iff]
  rw[h]
  exact Rj (a:=fun i=>a i.1) fun i j Z2=>hM i j Z2))
def Con (a:Z->ℤ)(d k:Matrix Z Z R):Prop:=Dg a 1 k/\d*k+k*d=1
lemma qX {d k:Matrix Z Z R}(hd:d*d=0)(hk:d*k+k*d=1):(d+k)*(d+k)=1+k*k:=by
 aesop(add norm-200(by
  rw[Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hd,<-hk]
  abel))
omit [Fintype Z] [DecidableEq Z] in
lemma UW {a:Z->ℤ}{d k:Matrix Z Z R}(h1:Dg a (-1) d)(hk:Dg a 1 k):Yf a (d+k):=fun i j Z2=>by
 by_cases h:d i j=0
 ·exact hk.odd (by decide) i j fun h'=>Z2 (by rw[Matrix.add_apply,h,h',add_zero])
 ·exact h1.odd (by decide) i j h
lemma Rn {a:Z->ℤ}{M A:Matrix Z Z R}(hM:Dg a 2 M)(hA:Yf a A)(e:{z // Even (a z)} ≃ {z // ¬Even (a z)}):td a ((1+M)*A) e=td a A e:=by
 aesop(add norm-200(by
  have h:(Matrix.of fun i j:{z // Even (a z)}=>((1+M)*A) (e i) j)=((bl (fun z=>¬Even (a z)) (fun z=>¬Even (a z)) (1+M)).submatrix e e)*Matrix.of fun i j:{z // Even (a z)}=>A (e i) j:=by
   ext i j
   simp only[Matrix.mul_apply,Matrix.submatrix_apply,Matrix.of_apply,bl]
   rw[Equiv.sum_comp e fun x=>(1+M) (e i) x*A x j,<-Fintype.sum_subtype_add_sum_subtype (fun z=>Even (a z)),Finset.sum_eq_zero,zero_add]
   intro z _
   by_cases h:A z j=0
   ·rw[h,mul_zero]
   ·exact absurd j.2 ((hA z j h).1 z.2)
  rw[td,h,Matrix.det_mul,Matrix.det_submatrix_equiv_self,UV (hM.rs (by norm_num)),one_mul,td]))
lemma UX {a:Z->ℤ}{d k:Matrix Z Z R}(h1:Dg a (-1) d)(hd:d*d=0)(hk:Con a d k)(e:{z // Even (a z)} ≃ {z // ¬Even (a z)}):((bl (fun z=>Even (a z)) (fun z=>¬Even (a z)) (d+k)).submatrix id e).det*td a (d+k) e=1:=by
 aesop(add norm-200(by
  rw[qW (UW h1 hk.1),qX hd hk.2]
  ·exact UV ((hk.1.rs le_rfl).mul (hk.1.rs le_rfl) (by norm_num)) _))
lemma Ro {a:Z->ℤ}{d k l:Matrix Z Z R}(h1:Dg a (-1) d)(hd:d*d=0)(hk:Con a d k)(hl:Con a d l)(e:{z // Even (a z)} ≃ {z // ¬Even (a z)}):td a (d+k) e=td a (d+l) e:=by
 aesop(add norm-200(by
  have r1:Rs a 1 k:=hk.1.rs le_rfl
  have r2:Rs a 1 l:=hl.1.rs le_rfl
  have rd:Rs a 1 (l+-k):=r2.add r1.neg
  have hc:d*(l+-k)=-((l+-k)*d):=by
   have h:=hl.2.trans hk.2.symm
   rw[Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,<-sub_eq_zero]
   rw[<-sub_eq_zero]at h
   rw[<-h]
   abel
  have hX:(1+k*(l+-k))*(d+l)=(d+k)*(1+k*(l+-k))+(k*(l+-k)*l+-(k*(k*(l+-k)))):=by
   have h2:k*(l+-k)*d=-(l+-k)+d*(k*(l+-k)):=by
    have h3:k*d=1-d*k:=eq_sub_of_add_eq' hk.2
    rw[Matrix.mul_assoc,<-neg_neg ((l+-k)*d),<-hc,Matrix.mul_neg,<-Matrix.mul_assoc,h3,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
    abel
   rw[Matrix.add_mul,Matrix.one_mul,Matrix.mul_add (k*(l+-k)),h2,Matrix.mul_add (d+k),Matrix.mul_one,Matrix.add_mul d k]
   abel
  have hY:(d+k)*((1+k*(l+-k))*(d+l))=1+(k*k+k*(l+-k)+k*k*(k*(l+-k))+(d+k)*(k*(l+-k)*l+-(k*(k*(l+-k))))):=by
   rw[hX,Matrix.mul_add (d+k),<-Matrix.mul_assoc,qX hd hk.2,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add (k*k),Matrix.mul_one]
   abel
  have h3:((bl (fun z=>Even (a z)) (fun z=>¬Even (a z)) (d+k)).submatrix id e).det*td a (d+l) e=1:=by
   rw[<-Rn (M:=k*(l+-k)) (fun i j Z2=>?_) (UW h1 hl.1) e,qW (UW h1 hk.1),hY]
   ·refine UV (a:=a) ?_ _
    have q:Rs a 2 (k*(l+-k)):=r1.mul rd (by norm_num)
    refine((((r1.mul r1 (by norm_num)).add (r1.mul rd (by norm_num))).add ((r1.mul r1 le_rfl).mul q (by norm_num))).add (Rs.mul (n:=-1) (m:=3) ((h1.rs le_rfl).add (hk.1.rs (by norm_num))) ((q.mul r2 (by norm_num)).add (r1.mul q (by norm_num)).neg) (by norm_num)))
   ·have h4:Dg a 1 (l+-k):=hl.1.add fun i j Z2=>hk.1 i j fun h0=>
     Z2 (by rw[Matrix.neg_apply,h0,neg_zero])
    exact hk.1.mul h4 i j Z2
  have h4:=UX h1 hd hk e
  linear_combination td a (d+l) e*h4-td a (d+k) e*h3))
end Det
section
variable {Z Z' X Y W:Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
lemma dgd (C:Cx Z):Dg C.deg (-1) C.d:=fun i j h=>by have:=C.XB i j h; omega
lemma qY {a:Z->ℤ}{d k:Matrix Z Z ℂ}(hk:Con a d k):Nonempty ({z // Even (a z)} ≃ {z // ¬Even (a z)}):=by
 aesop(add norm-200(by
  let p:Z->ℂ:=fun z=>if Even (a z)then 1 else -1
  have h2:Matrix.trace (Matrix.diagonal p*(d*k+k*d))=0:=by
   have h3:Matrix.diagonal p*k=-(k*Matrix.diagonal p):=by
    ext i j
    rw[Matrix.diagonal_mul,Matrix.neg_apply,Matrix.mul_diagonal]
    by_cases h:k i j=0
    ·simp[h]
    ·have h4:=hk.1.odd (by decide) i j h
     by_cases h5:Even (a j)
     ·simp[p,h5,h4]
     ·simp[p,h5,h4]
   rw[Matrix.mul_add,Matrix.trace_add,<-Matrix.mul_assoc _ k,h3,Matrix.neg_mul,Matrix.trace_neg,Matrix.mul_assoc k,Matrix.trace_mul_comm k,Matrix.mul_assoc]
   exact add_neg_cancel _
  rw[hk.2,Matrix.mul_one,Matrix.trace_diagonal,<-Fintype.sum_subtype_add_sum_subtype (fun z=>Even (a z))]at h2
  have h3:∀x:{z // Even (a z)},p x.1=1:=fun x=>if_pos x.2
  have h4:∀x:{z // ¬Even (a z)},p x.1=-1:=fun x=>if_neg x.2
  simp only[h3,h4,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,mul_neg]at h2
  refine Fintype.card_eq.1 ?_
  exact_mod_cast sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h2)))
lemma Tor.congr {C:Cx Z}{t t':ℂ}(h:Tor C t){s r:ℂ}(hs:s=1\/s=-1)(hr:r^7=1)(ht:t=s*r*t'):Tor C t':=by
 aesop(add norm-200(by
  obtain⟨k,h1,h2,e,s',r',ZB,Zp,h3⟩:=h
  refine⟨k,h1,h2,e,s'*s,r'*r,?_,by rw[mul_pow,hr,Zp,one_mul],?_⟩
  ·rcases hs with rfl | rfl <;> rcases ZB with rfl | rfl <;> norm_num
  ·rw[h3,ht]
   ring))
lemma Tor.mk' (C:Cx Z)(k:Matrix Z Z ℂ)(hk:∀i j,k i j≠0->C.deg i=C.deg j+1)(hc:C.d*k+k*C.d=1)(e:{z // Even (C.deg z)} ≃ {z // ¬Even (C.deg z)}):Tor C (Matrix.of fun i j:{z // Even (C.deg z)}=>(C.d+k) (e i) j).det:=⟨k,hk,hc,e,1,1,Or.inl rfl,one_pow _,by rw[one_mul,one_mul]⟩
lemma Tor.UY (C:Cx Z){k:Matrix Z Z ℂ}(hk:Con C.deg C.d k):∃t,t≠0/\Tor C t:=by
 aesop(add norm-200(by
  obtain⟨e⟩:=qY hk
  exact⟨_,right_ne_zero_of_mul (UX (dgd C) C.sq hk e ▸ one_ne_zero),Tor.mk' C k hk.1 hk.2 e⟩))
lemma Tor.unique {C:Cx Z}{t t':ℂ}(h:Tor C t)(h':Tor C t'):∃s r:ℂ,(s=1\/s=-1)/\r^7=1/\t=s*r*t':=by
 aesop(add norm-200(by
  obtain⟨k,h1,h2,e,s,r,hs,hr,h3⟩:=h
  obtain⟨k',ZQ,Q2,e',s',r',ZB,Zp,WU⟩:=h'
  have h4:td C.deg (C.d+k) e=td C.deg (C.d+k') e:=Ro (dgd C) C.sq ⟨h1,h2⟩ ⟨ZQ,Q2⟩ e
  have h5:=Rl (a:=C.deg) (C.d+k') e e'
  have h6:r^6*r=1:=by rw[<-pow_succ,hr]
  have h7:s*s=1:=by rcases hs with rfl | rfl <;> norm_num
  change td C.deg (C.d+k) e=_ at h3
  change td C.deg (C.d+k') e'=_ at WU
  rw[WU]at h5
  rw[h3]at h4
  rw[<-h4]at h5
  have h8:∀x:ℂ,s*r*t=x->t=s*r^6*x:=fun x hx=>by linear_combination (-t*s*s)*h6-t*h7+s*r^6*hx
  rcases h5 with h5 | h5
  ·refine⟨s*s',r^6*r',?_,?_,?_⟩
   ·rcases hs with rfl | rfl <;> rcases ZB with rfl | rfl <;> norm_num
   ·rw[mul_pow,Zp,<-pow_mul,mul_comm 6 7,pow_mul,hr,one_pow,one_mul]
   ·rw[h8 _ h5.symm]
    ring
  ·refine⟨-(s*s'),r^6*r',?_,?_,?_⟩
   ·rcases hs with rfl | rfl <;> rcases ZB with rfl | rfl <;> norm_num
   ·rw[mul_pow,Zp,<-pow_mul,mul_comm 6 7,pow_mul,hr,one_pow,one_mul]
   ·rw[h8 (-(s'*r'*t')) (by rw[h5,neg_neg])]
    ring))
lemma Tor.ne_zero {C:Cx Z}{t:ℂ}(h:Tor C t):t≠0:=by
 aesop(add norm-200(by
  obtain⟨k,h1,h2,-⟩:=id h
  obtain⟨u,hu,h'⟩:=Tor.UY C ⟨h1,h2⟩
  obtain⟨s,r,-,-,h3⟩:=Tor.unique h' h
  rintro rfl
  exact hu (by rw[h3,mul_zero])))
lemma Tor.of_equiv {C:Cx Z}{C':Cx Z'}(f:Z ≃ Z')(h1:∀z,C'.deg (f z)=C.deg z)(h2:∀i j,C'.d (f i) (f j)=C.d i j){t:ℂ}(h:Tor C t):Tor C' t:=by
 aesop(add norm-200(by
  obtain⟨k,hk,hc,e,s,r,hs,hr,h3⟩:=h
  have g1:∀z,C'.deg z=C.deg (f.symm z):=fun z=>by rw[<-h1,f.apply_symm_apply]
  have hd:C'.d=C.d.submatrix f.symm f.symm:=by
   ext i j
   rw[Matrix.submatrix_apply,<-h2,f.apply_symm_apply,f.apply_symm_apply]
  have E:∀z,Even (C.deg z)↔Even (C'.deg (f z)):=fun z=>by rw[h1]
  let e1:{z // Even (C.deg z)} ≃ {z // Even (C'.deg z)}:=f.subtypeEquiv E
  let e2:{z // ¬Even (C.deg z)} ≃ {z // ¬Even (C'.deg z)}:=f.subtypeEquiv fun z=>not_congr (E z)
  refine⟨k.submatrix f.symm f.symm,fun i j Z2=>?_,?_,(e1.symm.trans e).trans e2,s,r,hs,hr,?_⟩
  ·rw[g1,g1]
   exact hk _ _ Z2
  ·rw[hd,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
   ext i j
   have:=congrFun (congrFun hc (f.symm i)) (f.symm j)
   simpa[Matrix.one_apply]using this
  ·rw[<-h3,<-Matrix.det_submatrix_equiv_self e1]
   congr 1
   ext i j
   simp[hd,e1,e2]))
structure Ext (CX:Cx X) (CY:Cx Y) (CW:Cx W) (f:X ⊕ Y ≃ W):Prop where
 UZ:∀x,CW.deg (f (Sum.inl x))=CX.deg x
 T3:∀y,CW.deg (f (Sum.inr y))=CY.deg y
 dX:∀i j,CW.d (f (Sum.inl i)) (f (Sum.inl j))=CX.d i j
 dY:∀i j,CW.d (f (Sum.inr i)) (f (Sum.inr j))=CY.d i j
 zero:∀i j,CW.d (f (Sum.inr i)) (f (Sum.inl j))=0
lemma Ext.sum {CX:Cx X}{CY:Cx Y}{CW:Cx W}{f:X ⊕ Y ≃ W}(E:Ext CX CY CW f):∃(x:Matrix X Y ℂ) (C:Cx (X ⊕ Y)),C.deg=Sum.elim CX.deg CY.deg/\C.d=fromBlocks CX.d x 0 CY.d/\CX.d*x+x*CY.d=0/\(∀ i j,x i j≠0->CY.deg j=CX.deg i+1)/\∀t,Tor C t↔Tor CW t:=by
 aesop(add norm-200(by
  let x:Matrix X Y ℂ:=fun i j=>CW.d (f (Sum.inl i)) (f (Sum.inr j))
  have h1:∀i j,CW.d (f i) (f j)=fromBlocks CX.d x 0 CY.d i j:=by
   rintro (i | i) (j | j)
   ·exact E.dX i j
   ·rfl
   ·exact E.zero i j
   ·exact E.dY i j
  have h2:∀z,CW.deg (f z)=Sum.elim CX.deg CY.deg z:=by
   rintro (i | i)
   ·exact E.UZ i
   ·exact E.T3 i
  have h3:fromBlocks CX.d x 0 CY.d=CW.d.submatrix f f:=by
   ext i j
   exact(h1 i j).symm
  have h4:fromBlocks CX.d x 0 CY.d*fromBlocks CX.d x 0 CY.d=0:=by
   rw[h3,Matrix.submatrix_mul_equiv,CW.sq]
   rfl
  let C:Cx (X ⊕ Y):=⟨Sum.elim CX.deg CY.deg,fromBlocks CX.d x 0 CY.d,fun i j h=>by
   rw[<-h2,<-h2]
   exact CW.XB _ _ (by rwa [h1]),h4⟩
  refine⟨x,C,rfl,rfl,?_,fun i j h=>?_,fun t=>⟨Tor.of_equiv f h2 h1,Tor.of_equiv f.symm (fun z=>?_) fun i j=>?_⟩⟩
  ·rw[fromBlocks_multiply,<-fromBlocks_zero,fromBlocks_inj]at h4
   exact h4.2.1
  ·have:=CW.XB _ _ h
   rwa [E.UZ,E.T3]at this
  ·rw[<-f.apply_symm_apply z,h2,f.symm_apply_apply]
  ·conv_rhs=>rw[<-f.apply_symm_apply i,<-f.apply_symm_apply j,h1]))
lemma Tor.total {CX:Cx X}{CY:Cx Y}{CW:Cx W}{f:X ⊕ Y ≃ W}(E:Ext CX CY CW f){t t':ℂ}(h:Tor CX t)(h':Tor CY t'):Tor CW (t*t'):=by
 aesop(add norm-200(by
  obtain⟨x,C,Za,hd,hx,Yg,hT⟩:=E.sum
  rw[<-hT]
  obtain⟨k,hk,hc,e,s,r,hs,hr,h3⟩:=h
  obtain⟨k',Kg,ZE,e',s',r',ZB,Zp,WU⟩:=h'
  obtain⟨a,d,h5,h6⟩:=C
  subst Za hd
  have y1:∀i j,(k*x*k') i j≠0->CX.deg i=CY.deg j+1:=fun i j Z2=>by
   rw[Matrix.mul_apply]at Z2
   obtain⟨z,-,hz⟩:=Finset.exists_ne_zero_of_sum_ne_zero Z2
   have q:=left_ne_zero_of_mul hz
   rw[Matrix.mul_apply]at q
   obtain⟨w,-,hw⟩:=Finset.exists_ne_zero_of_sum_ne_zero q
   have q1:=hk i w (left_ne_zero_of_mul hw)
   have q2:=Yg w z (right_ne_zero_of_mul hw)
   have q3:=Kg z j (right_ne_zero_of_mul hz)
   omega
  have a1:CX.d*(k*x*k')=x*k'+k*x*CY.d*k':=by
   have h:CX.d*k=1-k*CX.d:=eq_sub_of_add_eq hc
   have h2:CX.d*x=-(x*CY.d):=eq_neg_of_add_eq_zero_left hx
   rw[<-Matrix.mul_assoc,<-Matrix.mul_assoc,h,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc k,h2,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,sub_neg_eq_add]
   simp only[Matrix.mul_assoc]
  have a2:k*x*k'*CY.d=k*x-k*x*CY.d*k':=by
   have h:k'*CY.d=1-CY.d*k':=eq_sub_of_add_eq' ZE
   rw[Matrix.mul_assoc (k*x),h,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc (k*x)]
  refine⟨fromBlocks k (-(k*x*k')) 0 k',?_,?_,?_⟩
  ·rintro (i | i) (j | j) Z2
   ·exact hk i j Z2
   ·exact y1 i j fun h0=>Z2 (by simp[h0])
   ·exact absurd rfl Z2
   ·exact Kg i j Z2
  ·change fromBlocks CX.d x 0 CY.d*_+_*fromBlocks CX.d x 0 CY.d=1
   rw[fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add,<-fromBlocks_one,fromBlocks_inj]
   refine⟨by simpa using hc,?_,by simp,by simpa using ZE⟩
   rw[Matrix.mul_neg,Matrix.neg_mul,a1,a2]
   abel
  ·let c1:{z:X ⊕ Y // Even (Sum.elim CX.deg CY.deg z)} ≃ {z // Even (CX.deg z)} ⊕ {z // Even (CY.deg z)}:=Equiv.subtypeSum
   let c2:{z:X ⊕ Y // ¬Even (Sum.elim CX.deg CY.deg z)} ≃ {z // ¬Even (CX.deg z)} ⊕ {z // ¬Even (CY.deg z)}:=Equiv.subtypeSum
   refine⟨(c1.trans (Equiv.sumCongr e e')).trans c2.symm,s*s',r*r',?_,by rw[mul_pow,hr,Zp,one_mul],?_⟩
   ·rcases hs with rfl | rfl <;> rcases ZB with rfl | rfl <;> norm_num
   ·rw[show s*s'*(r*r')*(t*t')=(s*r*t)*(s'*r'*t')by ring,<-h3,<-WU,<-det_fromBlocks_zero₂₁ _ (Matrix.of fun i j=>(x+-(k*x*k')) (e i).1 j.1) _,<-Matrix.det_submatrix_equiv_self c1.symm]
    congr 1
    ext (i | i) (j | j) <;> simp[c1,c2,Equiv.subtypeSum]))
lemma Tor.sub {CX:Cx X}{CY:Cx Y}{CW:Cx W}{f:X ⊕ Y ≃ W}(E:Ext CX CY CW f){t t':ℂ}(h:Tor CW t)(h':Tor CY t'):Tor CX (t/t'):=by
 aesop(add norm-200(by
  obtain⟨x,C,Za,hd,hx,Yg,hT⟩:=E.sum
  obtain⟨K,hK,hc,-⟩:=(hT t).2 h
  obtain⟨k',Kg,ZE,-⟩:=id h'
  rw[hd,<-fromBlocks_toBlocks K,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add,<-fromBlocks_one,fromBlocks_inj]at hc
  obtain⟨u1,-,u2,-⟩:=hc
  simp only[Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]at u1 u2
  rw[Za]at hK
  have c:Con CX.deg CX.d (K.toBlocks₁₁-x*k'*K.toBlocks₂₁):=by
   refine⟨fun i j Z2=>?_,?_⟩
   ·by_cases h0:K.toBlocks₁₁ i j=0
    ·rw[Matrix.sub_apply,h0,zero_sub,neg_ne_zero,Matrix.mul_apply]at Z2
     obtain⟨z,-,hz⟩:=Finset.exists_ne_zero_of_sum_ne_zero Z2
     have q:=left_ne_zero_of_mul hz
     rw[Matrix.mul_apply]at q
     obtain⟨w,-,hw⟩:=Finset.exists_ne_zero_of_sum_ne_zero q
     have q1:=Yg i w (left_ne_zero_of_mul hw)
     have q2:=Kg w z (right_ne_zero_of_mul hw)
     have q3:=hK (Sum.inr z) (Sum.inl j) (right_ne_zero_of_mul hz)
     simp only[Sum.elim_inl,Sum.elim_inr]at q3
     omega
    ·exact hK (Sum.inl i) (Sum.inl j) h0
   ·have h1:CX.d*x=-(x*CY.d):=eq_neg_of_add_eq_zero_left hx
    have h2:K.toBlocks₂₁*CX.d=-(CY.d*K.toBlocks₂₁):=eq_neg_of_add_eq_zero_right u2
    have h3:k'*CY.d=1-CY.d*k':=eq_sub_of_add_eq' ZE
    have h4:CX.d*(x*k'*K.toBlocks₂₁)=-(x*CY.d*k'*K.toBlocks₂₁):=by rw[<-Matrix.mul_assoc,<-Matrix.mul_assoc,h1,Matrix.neg_mul,Matrix.neg_mul]
    have h5:x*k'*K.toBlocks₂₁*CX.d=-(x*K.toBlocks₂₁)+x*CY.d*k'*K.toBlocks₂₁:=by
     rw[Matrix.mul_assoc,h2,Matrix.mul_neg,<-Matrix.mul_assoc,Matrix.mul_assoc x,h3,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_assoc x CY.d]
     abel
    rw[Matrix.mul_sub,Matrix.sub_mul,h4,h5,<-u1]
    abel
  obtain⟨u,hu,hU⟩:=Tor.UY CX c
  obtain⟨s,r,hs,hr,h6⟩:=Tor.unique (Tor.total E hU h') h
  exact Tor.congr hU hs hr (by rw[mul_div_assoc',<-h6,mul_div_cancel_right₀ _ (Tor.ne_zero h')])))
lemma Tor.quot {CX:Cx X}{CY:Cx Y}{CW:Cx W}{f:X ⊕ Y ≃ W}(E:Ext CX CY CW f){t t':ℂ}(h:Tor CW t)(h':Tor CX t'):Tor CY (t/t'):=by
 aesop(add norm-200(by
  obtain⟨x,C,Za,hd,hx,Yg,hT⟩:=E.sum
  obtain⟨K,hK,hc,-⟩:=(hT t).2 h
  obtain⟨k',Kg,ZE,-⟩:=id h'
  rw[hd,<-fromBlocks_toBlocks K,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add,<-fromBlocks_one,fromBlocks_inj]at hc
  obtain⟨-,-,u2,u1⟩:=hc
  simp only[Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]at u1 u2
  rw[Za]at hK
  have c:Con CY.deg CY.d (K.toBlocks₂₂-K.toBlocks₂₁*k'*x):=by
   refine⟨fun i j Z2=>?_,?_⟩
   ·by_cases h0:K.toBlocks₂₂ i j=0
    ·rw[Matrix.sub_apply,h0,zero_sub,neg_ne_zero,Matrix.mul_apply]at Z2
     obtain⟨z,-,hz⟩:=Finset.exists_ne_zero_of_sum_ne_zero Z2
     have q:=left_ne_zero_of_mul hz
     rw[Matrix.mul_apply]at q
     obtain⟨w,-,hw⟩:=Finset.exists_ne_zero_of_sum_ne_zero q
     have q1:=hK (Sum.inr i) (Sum.inl w) (left_ne_zero_of_mul hw)
     have q2:=Kg w z (right_ne_zero_of_mul hw)
     have q3:=Yg z j (right_ne_zero_of_mul hz)
     simp only[Sum.elim_inl,Sum.elim_inr]at q1
     omega
    ·exact hK (Sum.inr i) (Sum.inr j) h0
   ·have h1:x*CY.d=-(CX.d*x):=eq_neg_of_add_eq_zero_right hx
    have h2:CY.d*K.toBlocks₂₁=-(K.toBlocks₂₁*CX.d):=eq_neg_of_add_eq_zero_left u2
    have h3:CX.d*k'=1-k'*CX.d:=eq_sub_of_add_eq ZE
    have h4:CY.d*(K.toBlocks₂₁*k'*x)=-(K.toBlocks₂₁*x)+K.toBlocks₂₁*k'*CX.d*x:=by
     rw[<-Matrix.mul_assoc,<-Matrix.mul_assoc,h2,Matrix.neg_mul,Matrix.mul_assoc _ CX.d,h3,Matrix.mul_sub,Matrix.mul_one,Matrix.neg_mul,Matrix.sub_mul,<-Matrix.mul_assoc _ k']
     abel
    have h5:K.toBlocks₂₁*k'*x*CY.d=-(K.toBlocks₂₁*k'*CX.d*x):=by rw[Matrix.mul_assoc,h1,Matrix.mul_neg,<-Matrix.mul_assoc]
    rw[Matrix.mul_sub,Matrix.sub_mul,h4,h5,<-u1]
    abel
  obtain⟨u,hu,hU⟩:=Tor.UY CY c
  obtain⟨s,r,hs,hr,h6⟩:=Tor.unique (Tor.total E h' hU) h
  exact Tor.congr hU hs hr (by rw[mul_div_assoc',<-h6,mul_div_cancel_left₀ _ (Tor.ne_zero h')])))
lemma Rp (a:Z->ℤ){D:Matrix Z Z ℤ}(hD:∀i j,D i j≠0->a j=a i+1)(WV:D*D=0)(XU:∀x:Z->ℤ,D *ᵥ x=0->∃y,D *ᵥ y=x):∃H,Con a D H:=by
 aesop(add norm-200(by
  let L:(Z->ℤ) →ₗ[ℤ] (Z->ℤ):=Matrix.toLin' D
  obtain⟨s,hs⟩:=Module.projective_lifting_property L.rangeRestrict LinearMap.id L.surjective_rangeRestrict
  have qZ:∀b:LinearMap.range L,D *ᵥ (s b)=(b:Z->ℤ):=fun b=>
   congrArg Subtype.val (LinearMap.congr_fun hs b)
  let r:(Z->ℤ) →ₗ[ℤ] (Z->ℤ):=LinearMap.id-s ∘ₗ L.rangeRestrict
  have hr:∀x,r x=x-s (L.rangeRestrict x):=fun x=>rfl
  have Rq:∀x,r x∈LinearMap.range L:=fun x=>by
   obtain⟨y,hy⟩:=XU (r x) (by
    rw[hr,Matrix.mulVec_sub,qZ]
    exact sub_self _)
   exact⟨y,hy⟩
  let h:(Z->ℤ) →ₗ[ℤ] (Z->ℤ):=s ∘ₗ LinearMap.codRestrict (LinearMap.range L) r Rq
  have h1:∀x,D *ᵥ h x=r x:=fun x=>qZ _
  have h2:∀x,h (D *ᵥ x)=s (L.rangeRestrict x):=fun x=>by
   have hz:L.rangeRestrict (D *ᵥ x)=0:=by
    apply Subtype.ext
    change D *ᵥ (D *ᵥ x)=0
    rw[Matrix.mulVec_mulVec,WV,Matrix.zero_mulVec]
   change s _=_
   congr 1
   apply Subtype.ext
   change r (D *ᵥ x)=D *ᵥ x
   rw[hr,hz,map_zero,sub_zero]
  have h3:D*LinearMap.toMatrix' h+LinearMap.toMatrix' h*D=1:=by
   apply Matrix.toLin'.injective
   refine LinearMap.ext fun x=>?_
   rw[Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.add_mulVec,<-Matrix.mulVec_mulVec,<-Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,h1,h2,hr,Matrix.one_mulVec,sub_add_cancel]
  refine⟨Matrix.of fun i j=>if a i=a j+1 then LinearMap.toMatrix' h i j else 0,fun i j Z2=>?_,?_⟩
  ·by_contra h'
   exact Z2 (if_neg h')
  ·ext i j
   by_cases Z2:a i=a j
   ·rw[<-h3]
    simp only[Matrix.add_apply,Matrix.mul_apply,Matrix.of_apply]
    congr 1
    ·refine Finset.sum_congr rfl fun k _=>?_
     by_cases hk:D i k=0
     ·rw[hk,zero_mul,zero_mul]
     ·have h4:=hD i k hk
      rw[if_pos (by omega)]
    ·refine Finset.sum_congr rfl fun k _=>?_
     by_cases hk:D k j=0
     ·rw[hk,mul_zero,mul_zero]
     ·have h4:=hD k j hk
      rw[if_pos (by omega)]
   ·have Z7:i≠j:=fun h'=>Z2 (by rw[h'])
    rw[Matrix.one_apply_ne Z7]
    simp only[Matrix.add_apply,Matrix.mul_apply,Matrix.of_apply]
    rw[Finset.sum_eq_zero,Finset.sum_eq_zero,add_zero]
    ·intro k _
     by_cases hk:D k j=0
     ·rw[hk,mul_zero]
     ·have h4:=hD k j hk
      rw[if_neg (by omega),zero_mul]
    ·intro k _
     by_cases hk:D i k=0
     ·rw[hk,zero_mul]
     ·have h4:=hD i k hk
      rw[if_neg (by omega),mul_zero]))
lemma Tor.integral (C:Cx Z)(u:Z->ℂ)(hu:∀z,u z^7=1)(D:Matrix Z Z ℤ)(hD:∀i j,u i*C.d i j=D i j*u j)(ex:∀z:Z->ℤ,D.mulVec z=0->∃y,D.mulVec y=z):Tor C 1:=by
 aesop(add norm-200(by
  have h0:∀z,u z≠0:=fun z h=>by
   have:=hu z
   rw[h]at this
   norm_num at this
  have Za:∀i j,D i j≠0->C.deg j=C.deg i+1:=fun i j Z2=>C.XB i j fun h=>by
   have h1:=hD i j
   rw[h,mul_zero]at h1
   exact mul_ne_zero (Int.cast_ne_zero.2 Z2) (h0 j) h1.symm
  have WV:D*D=0:=by
   ext i j
   have h1:((D*D) i j:ℂ)*u j=u i*(C.d*C.d) i j:=by
    rw[Matrix.mul_apply,Matrix.mul_apply,Int.cast_sum,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _=>?_
    rw[Int.cast_mul]
    linear_combination (-(D i z:ℂ))*hD z j-C.d z j*hD i z
   rw[C.sq,Matrix.zero_apply,mul_zero]at h1
   exact_mod_cast (mul_eq_zero.1 h1).resolve_right (h0 j)
  obtain⟨H,hH,hc⟩:=Rp C.deg Za WV ex
  have hd:∀i j,C.d i j=(u i)⁻¹*D i j*u j:=fun i j=>by rw[mul_assoc,<-hD,inv_mul_cancel_left₀ (h0 i)]
  let k:Matrix Z Z ℂ:=fun i j=>(u i)⁻¹*H i j*u j
  have hk:Con C.deg C.d k:=by
   refine⟨fun i j Z2=>hH i j fun h=>Z2 (by simp[k,h]),?_⟩
   ext i j
   have h1:(C.d*k+k*C.d) i j=(u i)⁻¹*((D*H+H*D) i j:ℤ)*u j:=by
    simp only[Matrix.add_apply,Matrix.mul_apply,Int.cast_add,Int.cast_sum,Int.cast_mul,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,k]
    congr 1 <;> refine Finset.sum_congr rfl fun z _=>?_
    ·linear_combination ((u z)⁻¹*H z j*u j)*hd i z+(u i)⁻¹*D i z*H z j*u j*mul_inv_cancel₀ (h0 z)
    ·linear_combination ((u i)⁻¹*H i z*u z)*hd z j+(u i)⁻¹*H i z*D z j*u j*mul_inv_cancel₀ (h0 z)
   rw[h1,hc,Matrix.one_apply,Matrix.one_apply]
   split_ifs with Z2
   ·rw[Z2,Int.cast_one,mul_one,inv_mul_cancel₀ (h0 j)]
   ·rw[Int.cast_zero,mul_zero,zero_mul]
  obtain⟨e⟩:=qY hk
  have hU:IsUnit (td C.deg (D+H) e):=IsUnit.of_mul_eq_one_right _ (UX (fun i j h=>by have:=Za i j h; omega) WV ⟨hH,hc⟩ e)
  have h1:(Matrix.of fun i j:{z // Even (C.deg z)}=>(C.d+k) (e i) j)=Matrix.diagonal (fun i=>(u (e i))⁻¹)*(Matrix.of fun i j:{z // Even (C.deg z)}=>(D+H) (e i) j).map (Int.castRingHom ℂ)*Matrix.diagonal (fun j=>u j.1):=by
   ext i j
   rw[Matrix.mul_diagonal,Matrix.diagonal_mul]
   change C.d _ _+(u (e i))⁻¹*H (e i) j*u j=(u (e i))⁻¹*((D (e i) j+H (e i) j:ℤ):ℂ)*u j
   rw[hd,Int.cast_add]
   ring
  have h2:=Tor.mk' C k hk.1 hk.2 e
  rw[h1,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,<-RingHom.mapMatrix_apply,<-RingHom.map_det]at h2
  refine Tor.congr h2 (s:=((td C.deg (D+H) e:ℤ):ℂ)) (r:=(∏ i,(u (e i))⁻¹)*∏j:{z // Even (C.deg z)},u j.1) ?_ ?_ ?_
  ·rcases Int.isUnit_iff.1 hU with h | h <;> rw[h] <;> simp
  ·rw[mul_pow,<-Finset.prod_pow,<-Finset.prod_pow]
   simp[hu]
  ·rw[td,eq_intCast]
   ring))
lemma Tor.filter (C:Cx Z)(l:Z->ℤ)(hl:∀i j,C.d i j≠0->l i<=l j)(D:∀v,Cx {z // l z=v})(hD:∀v i j,(D v).d i j=C.d i.1 j.1/\(D v).deg i=C.deg i.1)(h:∀v,Tor (D v) 1):Tor C 1:=by
 aesop(add norm-200(by
  let L:∀v,Cx {z // l z<v}:=fun v=>⟨fun z=>C.deg z.1,fun i j=>C.d i.1 j.1,fun i j Z2=>C.XB _ _ Z2,by
   ext i j
   have h1:=congrFun (congrFun C.sq i.1) j.1
   change ∑z:{z // l z<v},C.d i.1 z.1*C.d z.1 j.1=0
   change _=(0:ℂ)at h1
   rw[Matrix.mul_apply]at h1
   rw[<-Fintype.sum_subtype_add_sum_subtype (fun z=>l z<v)]at h1
   rw[<-h1,left_eq_add]
   refine Finset.sum_eq_zero fun z _=>?_
   by_cases h2:C.d z.1 j.1=0
   ·rw[h2,mul_zero]
   ·exact absurd ((hl _ _ h2).trans_lt j.2) z.2⟩
  obtain⟨M,hM⟩:=(Set.finite_range l).bddAbove
  obtain⟨m,hm⟩:=(Set.finite_range l).bddBelow
  have key:∀n:ℕ,Tor (L (m+n)) 1:=by
   intro n
   induction n with
   | zero=>
    have:IsEmpty {z // l z< m+(0:ℕ)}:=⟨fun z=>by
     have h1:=hm (Set.mem_range_self z.1)
     have h2:=z.2
     push_cast at h2
     omega⟩
    have:IsEmpty {z:{z // l z< m+(0:ℕ)} // Even ((L (m+(0:ℕ))).deg z)}:=⟨fun z=>this.false z.1⟩
    have:=Tor.mk' (L (m+(0:ℕ))) 0 (fun i=>(IsEmpty.false i).elim) (by ext i; exact(IsEmpty.false i).elim) ⟨fun z=>(IsEmpty.false z).elim,fun z=>(IsEmpty.false z.1).elim,fun z=>(IsEmpty.false z).elim,fun z=>(IsEmpty.false z.1).elim⟩
    rwa [Matrix.det_isEmpty]at this
   | succ n ih=>
    let f:{z // l z< m+n} ⊕ {z // l z=m+n} ≃ {z // l z< m+(n+1:ℕ)}:=((subtypeOrEquiv _ _ (by
                                                                      rw[Pi.disjoint_iff]
                                                                      intro z
                                                                      rw[Prop.disjoint_iff]
                                                                      rintro⟨h1,h2⟩
                                                                      omega)).symm).trans (Equiv.subtypeEquivRight fun z=>by push_cast; omega)
    have E:Ext (L (m+n)) (D (m+n)) (L (m+(n+1:ℕ))) f:={ UZ:=fun x=>rfl,T3:=fun y=>((hD _ y y).2).symm,dX:=fun i j=>rfl,dY:=fun i j=>((hD _ i j).1).symm,zero:=fun i j=>by
                                                         by_contra h0
                                                         have h1:l i.1<=l j.1:=hl _ _ h0
                                                         have h2:=i.2
                                                         have h3:=j.2
                                                         omega }
    simpa using Tor.total E ih (h _)
  have h1:∀z,l z< m+((M-m).toNat+1:ℕ):=fun z=>by
   have h1:=hM (Set.mem_range_self z)
   push_cast
   omega
  exact Tor.of_equiv (Equiv.subtypeUnivEquiv h1) (fun z=>rfl) (fun i j=>rfl) (key _)))
end
end OMA.Z0.PG1
namespace OMA.Z0.PG2
open OMA.Z0.Cm OMA.Z0.PG1
def Up {V:Type*}(le:V->V->Prop)(S:Set V):Prop:=∀x y,le x y->x∈S->y∈S
def Split {V:Type*}(U:Set V)(A:Fin 4->Set V):Prop:=A 0∪A 1=U/\A 0∩A 1=A 2∪A 3/\Disjoint (A 2) (A 3)
section raw
open Classical
structure Raw (B:Type) where
 deg:B->ℤ
 d:B->B->ℂ
 XB:∀i j,d i j≠0->deg j=deg i+1
variable {B B':Type} [Fintype B] [Fintype B'] (R:Raw B) {P Q S:B->Prop}
def Sq (R:Raw B)(P:B->Prop):Prop:=∀i k,P i->P k->∑j,(if P j then R.d i j*R.d j k else 0)=0
lemma sum_sub (P:B->Prop)(f:B->ℂ):∑j:{b // P b},f j.1=∑j,if P j then f j else 0:=by
 aesop(add norm-200(by
  rw[<-Finset.sum_filter]
  exact(Finset.sum_subtype _ (by simp) f).symm))
def Raw.cx (P:B->Prop)(h:Sq R P):Cx {b // P b} where
 deg b:=R.deg b.1
 d:=Matrix.of fun i j=>R.d i.1 j.1
 XB i j:=R.XB i.1 j.1
 sq:=by
  ext i k
  rw[Matrix.mul_apply]
  exact(sum_sub P fun j=>R.d i.1 j*R.d j k.1).trans (h i.1 k.1 i.2 k.2)
def Z5 (R:Raw B)(P:B->Prop)(t:ℂ):Prop:=∃h:Sq R P,Tor (R.cx P h) t
variable {R}
lemma T4 (hP:Sq R P)(h:∀b,P b↔Q b\/S b)(hz:∀r q,S r->Q q->R.d r q=0):Sq R Q:=fun i k hi hk=>by
 refine(Finset.sum_congr rfl fun j _=>?_).trans (hP i k ((h i).2 (Or.inl hi)) ((h k).2 (Or.inl hk)))
 by_cases hj:Q j
 ·rw[if_pos hj,if_pos ((h j).2 (Or.inl hj))]
 ·rw[if_neg hj]
  split_ifs with h1
  ·rw[hz j k (((h j).1 h1).resolve_left hj) hk,mul_zero]
  ·rfl
lemma WW (hP:Sq R P)(h:∀b,P b↔Q b\/S b)(hz:∀r q,S r->Q q->R.d r q=0):Sq R S:=fun i k hi hk=>by
 refine(Finset.sum_congr rfl fun j _=>?_).trans (hP i k ((h i).2 (Or.inr hi)) ((h k).2 (Or.inr hk)))
 by_cases hj:S j
 ·rw[if_pos hj,if_pos ((h j).2 (Or.inr hj))]
 ·rw[if_neg hj]
  split_ifs with h1
  ·rw[hz i j hi (((h j).1 h1).resolve_right hj),zero_mul]
  ·rfl
def Rr (h:∀b,P b↔Q b\/S b)(hd:∀b,Q b->¬S b):{b // Q b} ⊕ {b // S b} ≃ {b // P b} where
 toFun:=Sum.elim (fun q=>⟨q.1,(h _).2 (Or.inl q.2)⟩) (fun s=>⟨s.1,(h _).2 (Or.inr s.2)⟩)
 invFun b:=if hb:Q b.1 then Sum.inl ⟨b.1,hb⟩else Sum.inr ⟨b.1,((h _).1 b.2).resolve_left hb⟩
 left_inv:=by
  rintro (q | s)
  ·simp[q.2]
  ·have h1:¬Q s.1:=fun hq=>hd s.1 hq s.2
   simp[h1]
 right_inv b:=by by_cases hb:Q b.1 <;> simp[hb]
lemma T5 (hP:Sq R P)(hQ:Sq R Q)(hS:Sq R S)(h:∀b,P b↔Q b\/S b)(hd:∀b,Q b->¬S b)(hz:∀r q,S r->Q q->R.d r q=0):Ext (R.cx Q hQ) (R.cx S hS) (R.cx P hP) (Rr h hd):=⟨fun _=>rfl,fun _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun i j=>hz i.1 j.1 i.2 j.2⟩
lemma Z5.total (hP:Sq R P)(h:∀b,P b↔Q b\/S b)(hd:∀b,Q b->¬S b)(hz:∀r q,S r->Q q->R.d r q=0){t t':ℂ}:Z5 R Q t->Z5 R S t'->Z5 R P (t*t'):=fun ⟨hQ,h1⟩ ⟨hS,h2⟩=>⟨hP,Tor.total (T5 hP hQ hS h hd hz) h1 h2⟩
lemma Z5.sub (h:∀b,P b↔Q b\/S b)(hd:∀b,Q b->¬S b)(hz:∀r q,S r->Q q->R.d r q=0){t t':ℂ}:Z5 R P t->Z5 R S t'->Z5 R Q (t/t'):=fun ⟨hP,h1⟩ ⟨hS,h2⟩=>
 ⟨T4 hP h hz,Tor.sub (T5 hP (T4 hP h hz) hS h hd hz) h1 h2⟩
lemma Z5.quot (h:∀b,P b↔Q b\/S b)(hd:∀b,Q b->¬S b)(hz:∀r q,S r->Q q->R.d r q=0){t t':ℂ}:Z5 R P t->Z5 R Q t'->Z5 R S (t/t'):=fun ⟨hP,h1⟩ ⟨hQ,h2⟩=>
 ⟨WW hP h hz,Tor.quot (T5 hP hQ (WW hP h hz) h hd hz) h1 h2⟩
lemma Z5.of_equiv {R':Raw B'}{P':B'->Prop}(Rt:Sq R' P')(f:{b // P b} ≃ {b // P' b})(h1:∀z,R'.deg (f z).1=R.deg z.1)(h2:∀i j,R'.d (f i).1 (f j).1=R.d i.1 j.1){t:ℂ}:Z5 R P t->Z5 R' P' t:=fun ⟨_,h⟩=>⟨Rt,Tor.of_equiv f h1 h2 h⟩
lemma Z5.Ru {Z:Type}[Fintype Z][DecidableEq Z]{C:Cx Z}(hP:Sq R P)(f:Z ≃ {b // P b})(h1:∀z,R.deg (f z).1=C.deg z)(h2:∀i j,R.d (f i).1 (f j).1=C.d i j){t:ℂ}(h:Tor C t):Z5 R P t:=⟨hP,Tor.of_equiv f h1 h2 h⟩
lemma Z5.congr {t t' r:ℂ}(hr:r^7=1)(ht:t=r*t'):Z5 R P t->Z5 R P t':=fun ⟨h,h1⟩=>⟨h,Tor.congr h1 (Or.inl rfl) hr (by rw[one_mul,ht])⟩
lemma Z5.iff (h:∀b,P b↔Q b){t:ℂ}(hP:Z5 R P t):Z5 R Q t:=by
 aesop(add norm-200(by
  obtain rfl:P=Q:=funext fun b=>propext (h b)
  exact hP))
lemma Z5.integral (hP:Sq R P)(u:B->ℂ)(hu:∀b,P b->u b^7=1)(D:B->B->ℤ)(hD:∀i j,P i->P j->u i*R.d i j=D i j*u j)(ex:∀z:B->ℤ,(∀ b,¬P b->z b=0)->(∀ i,P i->∑j,D i j*z j=0)->∃y:B->ℤ,(∀ b,¬P b->y b=0)/\∀i,P i->∑j,D i j*y j=z i):Z5 R P 1:=by
 aesop(add norm-200(by
  have key:∀(i:B) (y:B->ℤ),(∀ b,¬P b->y b=0)->∑j:{b // P b},D i j.1*y j.1=∑j,D i j*y j:=fun i y hy=>by
   rw[<-Finset.sum_subtype (Finset.univ.filter P) (by simp) fun j=>D i j*y j,Finset.sum_filter]
   refine Finset.sum_congr rfl fun j _=>?_
   split_ifs with h
   ·rfl
   ·rw[hy j h,mul_zero]
  refine⟨hP,Tor.integral _ (fun b=>u b.1) (fun b=>hu b.1 b.2) (fun i j=>D i.1 j.1) (fun i j=>hD i.1 j.1 i.2 j.2) fun z hz=>?_⟩
  have Jj:∀b,¬P b->(fun b=>if h:P b then z ⟨b,h⟩else 0) b=0:=fun b hb=>dif_neg hb
  obtain⟨y,hy,Z3⟩:=ex _ Jj fun i hi=>by
   rw[<-key i _ Jj]
   refine Eq.trans (Finset.sum_congr rfl fun j _=>?_) (congrFun hz ⟨i,hi⟩)
   rw[dif_pos j.2]
  refine⟨fun b=>y b.1,funext fun i=>?_⟩
  have h:=Z3 i.1 i.2
  rw[<-key i.1 y hy]at h
  exact h.trans (dif_pos i.2)))
lemma Z5.empty (h:∀b,¬P b):Z5 R P 1:=Z5.integral (fun i _ hi=>absurd hi (h i)) (fun _=>1) (fun _ _=>one_pow _) (fun _ _=>0) (fun i _ hi=>absurd hi (h i)) fun _ _ _=>⟨fun _=>0,fun _ _=>rfl,fun i hi=>absurd hi (h i)⟩
lemma T6 {z:ℂ}(h:z^7=1):z≠0:=by
 rintro rfl
 norm_num at h
lemma Z5.pair (hP:Sq R P)(L:B->Prop)(up dn:B->B)(h1:∀i,P i->L i->P (up i)/\¬L (up i)/\dn (up i)=i/\R.d i (up i)^7=1)(h2:∀j,P j->¬L j->P (dn j)/\L (dn j)/\up (dn j)=j)(h3:∀i j,P i->P j->R.d i j≠0->L i/\j=up i):Z5 R P 1:=by
 aesop(add norm-200(by
  have key:∀i (z:B->ℤ),∑j,(if L i/\j=up i then 1 else 0)*z j=
   if L i then z (up i)else 0:=fun i z=>by by_cases h:L i <;> simp[h]
  refine Z5.integral hP (fun i=>if L i then (R.d i (up i))⁻¹ else 1) (fun i hi=>?_) (fun i j=>if L i/\j=up i then 1 else 0) (fun i j hi hj=>?_) fun z _ hz=>
   ⟨fun j=>if P j/\¬L j then z (dn j)else 0,fun b hb=>if_neg fun h=>hb h.1,fun i hi=>?_⟩
  ·split_ifs with h
   ·rw[inv_pow,(h1 i hi h).2.2.2,inv_one]
   ·exact one_pow _
  ·by_cases h:L i/\j=up i
   ·obtain⟨-,h4,-,h5⟩:=h1 i hi h.1
    rw[if_pos h,if_pos h.1,h.2,if_neg h4,inv_mul_cancel₀ (T6 h5),Int.cast_one,one_mul]
   ·rw[if_neg h,Int.cast_zero,zero_mul,by_contra fun h'=>h (h3 i j hi hj h'),mul_zero]
  ·rw[key]
   by_cases h:L i
   ·obtain⟨h4,h5,h6,_⟩:=h1 i hi h
    rw[if_pos h,if_pos ⟨h4,h5⟩,h6]
   ·rw[if_neg h]
    obtain⟨h4,h5,h6⟩:=h2 i hi h
    have:=hz _ h4
    rw[key,if_pos h5,h6]at this
    exact this.symm))
lemma Rv {l:B->ℤ}{v:ℤ}(hQ:∀b,Q b↔P b/\l b=v)(h:Z5 R Q 1):∃D:Cx {z:{b // P b} // l z.1=v},(∀ i j,D.d i j=R.d i.1.1 j.1.1/\D.deg i=R.deg i.1.1)/\Tor D 1:=by
 aesop(add norm-200(by
  obtain⟨hv,h1⟩:=h
  let f:{b // Q b} ≃ {z:{b // P b} // l z.1=v}:={ toFun:=fun b=>⟨⟨b.1,((hQ _).1 b.2).1⟩,((hQ _).1 b.2).2⟩,invFun:=fun z=>⟨z.1.1,(hQ _).2 ⟨z.1.2,z.2⟩⟩,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl }
  let D:Cx {z:{b // P b} // l z.1=v}:={ deg:=fun z=>R.deg z.1.1,d:=Matrix.of fun i j=>R.d i.1.1 j.1.1,XB:=fun i j=>R.XB _ _,sq:=by
                                         ext i k
                                         have h2:=congrFun (congrFun (R.cx _ hv).sq (f.symm i)) (f.symm k)
                                         rw[Matrix.mul_apply]at h2 ⊢
                                         rw[<-f.sum_comp]
                                         exact h2 }
  exact⟨D,fun _ _=>⟨rfl,rfl⟩,Tor.of_equiv f (fun _=>rfl) (fun _ _=>rfl) h1⟩))
lemma Z5.filter (hP:Sq R P)(l:B->ℤ)(hl:∀i j,R.d i j≠0->l i<=l j)(h:∀v,Sq R (fun b=>P b/\l b=v)->Z5 R (fun b=>P b/\l b=v) 1):Z5 R P 1:=by
 aesop(add norm-200(by
  choose D hD hT using fun v=>Rv (fun _=>Iff.rfl) (h v fun i k hi hk=>by
   refine(Finset.sum_congr rfl fun j _=>?_).trans (hP i k hi.1 hk.1)
   by_cases h:P j/\l j=v
   ·rw[if_pos h,if_pos h.1]
   ·rw[if_neg h]
    split_ifs with h1
    ·by_contra h0
     have h0:=Ne.symm h0
     exact h ⟨h1,le_antisymm ((hl _ _ (right_ne_zero_of_mul h0)).trans hk.2.le) (hi.2.ge.trans (hl _ _ (left_ne_zero_of_mul h0)))⟩
    ·rfl)
  exact⟨hP,Tor.filter _ (fun b=>l b.1) (fun i j=>hl i.1 j.1) D (fun v i j=>hD v i j) hT⟩))
end raw
section incidence
variable {V:Type*} [LinearOrder V]
lemma j3 {s t:Finset V}(h:inc s t≠0):∃v∈t,s=t.erase v:=by
 aesop(add norm-200(by
  obtain⟨v,hv,h1⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
  exact⟨v,hv,by by_contra h2; exact h1 (if_neg h2)⟩))
lemma QB {s t:Finset V}(h:inc s t≠0):s⊆t:=by
 aesop(add norm-200(by
  obtain⟨v,_,rfl⟩:=j3 h
  exact Finset.erase_subset _ _))
lemma WX {s t:Finset V}(h:inc s t≠0):t.card=s.card+1:=by
 aesop(add norm-200(by
  obtain⟨v,hv,rfl⟩:=j3 h
  exact(Finset.card_erase_add_one hv).symm))
lemma T7 (s:Finset V):inc s ∅=0:=by simp[inc]
def sg (t:Finset V)(v:V):ℤ:=(-1)^(t.filter (·<v)).card
lemma j4 {b:Finset V}{v w:V}(hw:w∈b)(h:w<v):sg b v*sg (b.erase v) w=-(sg b w*sg (b.erase w) v):=by
 aesop(add norm-200(by
  have h1:(b.erase v).filter (·<w)=b.filter (·<w):=by
   ext x
   simp only[Finset.mem_filter,Finset.mem_erase]
   exact⟨fun hx=>⟨hx.1.2,hx.2⟩,fun hx=>⟨⟨(hx.2.trans h).ne,hx.1⟩,hx.2⟩⟩
  have h2:(b.filter (·<v)).card=((b.erase w).filter (·<v)).card+1:=by
   rw[Finset.filter_erase,Finset.card_erase_add_one]
   exact Finset.mem_filter.2 ⟨hw,h⟩
  simp only[sg]
  rw[h1,h2,pow_succ]
  ring))
variable [Fintype V]
lemma Rw (b:Finset V)(f:Finset V->ℤ):∑c,f c*inc c b=∑v∈b,f (b.erase v)*sg b v:=by
 aesop(add norm-200(by
  simp only[inc,Finset.mul_sum]
  rw[Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _=>?_
  rw[Finset.sum_eq_single (b.erase v) (fun c _ hc=>by rw[if_neg hc,mul_zero]) (by simp),if_pos rfl]
  rfl))
lemma j5 (a b:Finset V):∑c,inc a c*inc c b=0:=by
 aesop(add norm-200(by
  rw[Rw b fun c=>inc a c]
  have h1:∀v∈b,inc a (b.erase v)*sg b v=∑w∈b,if w≠v/\a=(b.erase v).erase w then sg b v*sg (b.erase v) w else 0:=by
   intro v _
   rw[inc,Finset.sum_mul,<-Finset.sum_subset (Finset.erase_subset v b)]
   ·refine Finset.sum_congr rfl fun w hw=>?_
    have Xy:=Finset.ne_of_mem_erase hw
    by_cases h:a=(b.erase v).erase w
    ·rw[if_pos h,if_pos ⟨Xy,h⟩,mul_comm]
     rfl
    ·rw[if_neg h,if_neg fun h'=>h h'.2,zero_mul]
   ·intro w hw Xy
    have:w=v:=by
     by_contra h
     exact Xy (Finset.mem_erase.2 ⟨h,hw⟩)
    rw[if_neg fun h'=>h'.1 this]
  rw[Finset.sum_congr rfl h1]
  have h2:∀v∈b,∀w∈b,(if w≠v/\a=(b.erase v).erase w then sg b v*sg (b.erase v) w else 0)=-(if v≠w/\a=(b.erase w).erase v then sg b w*sg (b.erase w) v else 0):=by
   intro v hv w hw
   rw[Finset.erase_right_comm (a:=w) (b:=v)]
   by_cases h:v≠w/\a=(b.erase v).erase w
   ·rw[if_pos ⟨h.1.symm,h.2⟩,if_pos h]
    rcases lt_or_gt_of_ne h.1 with h3 | h3
    ·rw[j4 hv h3,neg_neg]
    ·exact j4 hw h3
   ·rw[if_neg fun h'=>h ⟨h'.1.symm,h'.2⟩,if_neg h,neg_zero]
  have h3:=Finset.sum_congr rfl fun v hv=>Finset.sum_congr rfl (h2 v hv)
  rw[Finset.sum_comm (s:=b) (t:=b) (f:=fun v w=>-(if v≠w/\a=(b.erase w).erase v then sg b w*sg (b.erase w) v else 0))]at h3
  simp only[Finset.sum_neg_distrib]at h3
  simp only[ne_comm]at h3 ⊢
  omega))
end incidence
section twisted
variable {N:ℕ} {le:Fin N->Fin N->Prop} {γ:Fin N->Fin N->ℂ}
def gh (γ:Fin N->Fin N->ℂ)(t s:Finset (Fin N)):ℂ:=open Classical in if h:t.Nonempty/\s.Nonempty then γ (mn t h.1) (mn s h.2)else 0
def bh (b:Fin N->ℂ)(t:Finset (Fin N)):ℂ:=open Classical in if h:t.Nonempty then b (mn t h)else 0
def PS (le:Fin N->Fin N->Prop)(S:Set (Fin N))(c:Finset (Fin N)):Prop:=Ch le S c/\c.Nonempty
def RT (γ:Fin N->Fin N->ℂ):Raw (Finset (Fin N)) where
 deg c:=c.card
 d s t:=(inc s t:ℂ)*gh γ t s
 XB s t h:=by
  have h1:inc s t≠0:=by
   rintro h1
   exact h (by rw[h1,Int.cast_zero,zero_mul])
  rw[WX h1]
  push_cast
  rfl
lemma QX {S S':Set (Fin N)}{s t:Finset (Fin N)}(h:Ch le S t)(hs:s⊆t)(hS:∀x∈s,x∈S->x∈S'):Ch le S' s:=⟨fun x hx=>hS x hx (h.1 x (hs hx)),fun x hx y hy=>h.2 x (hs hx) y (hs hy)⟩
variable (hr:∀x,le x x) (hm:∀x y,le x y->x<=y)
include hr hm
lemma Yh {S:Set (Fin N)}{c:Finset (Fin N)}(hc:Ch le S c)(h:c.Nonempty){y:Fin N}(hy:y∈c):le (mn c h) y:=by
 aesop(add norm-200(by
  rcases hc.2 _ (Finset.min'_mem c h) y hy with h1 | h1
  ·exact h1
  ·have h2:y=mn c h:=le_antisymm (hm _ _ h1) (Finset.min'_le c y hy)
   rw[<-h2]
   exact hr y))
lemma Rx (hγ:Loc le γ){S:Set (Fin N)}{s c t:Finset (Fin N)}(ht:Ch le S t)(hs:s.Nonempty)(h1:s⊆c)(h2:c⊆t):gh γ t c*gh γ c s=gh γ t s:=by
 aesop(add norm-200(by
  have hc:=hs.mono h1
  have Ze:=hc.mono h2
  rw[gh,gh,gh,dif_pos ⟨Ze,hc⟩,dif_pos ⟨hc,hs⟩,dif_pos ⟨Ze,hs⟩]
  exact hγ.mul _ _ _ (Yh hr hm ht Ze (h2 (Finset.min'_mem c hc))) (Yh hr hm (QX ht h2 fun _ _ h=>h) hc (h1 (Finset.min'_mem s hs)))))
lemma j6 (S:Set (Fin N)){b:Fin N->ℂ}(hb:Zh le γ S b){s t:Finset (Fin N)}(ht:Ch le S t)(hs:s.Nonempty)(h:s⊆t):gh γ t s*bh b t=bh b s:=by
 aesop(add norm-200(by
  have Ze:=hs.mono h
  rw[gh,bh,bh,dif_pos ⟨Ze,hs⟩,dif_pos Ze,dif_pos hs]
  exact hb.2 _ (ht.1 _ (Finset.min'_mem t Ze)) _ (ht.1 _ (h (Finset.min'_mem s hs))) (Yh hr hm ht Ze (h (Finset.min'_mem s hs)))))
lemma j7 (hγ:Loc le γ){S:Set (Fin N)}{s t:Finset (Fin N)}(hs:s.Nonempty)(ht:Ch le S t):∑c,(RT γ).d s c*(RT γ).d c t=0:=by
 aesop(add norm-200(by
  have h1:∀c,(RT γ).d s c*(RT γ).d c t=((inc s c*inc c t:ℤ):ℂ)*gh γ t s:=by
   intro c
   show (inc s c:ℂ)*gh γ c s*((inc c t:ℂ)*gh γ t c)=_
   by_cases h1:inc s c=0
   ·simp[h1]
   by_cases h2:inc c t=0
   ·simp[h2]
   rw[<-Rx hr hm hγ ht hs (QB h1) (QB h2)]
   push_cast
   ring
  rw[Finset.sum_congr rfl fun c _=>h1 c,<-Finset.sum_mul,<-Int.cast_sum,j5,Int.cast_zero,zero_mul]))
lemma sqT (hγ:Loc le γ)(S:Set (Fin N)):Sq (RT γ) (PS le S):=fun s t hs ht=>by
 classical
 refine(Finset.sum_congr rfl fun c _=>?_).trans (j7 hr hm hγ hs.2 ht.1)
 split_ifs with h
 ·rfl
 ·by_cases h1:inc s c=0
  ·simp[RT,h1]
  by_cases h2:inc c t=0
  ·simp[RT,h2]
  exact absurd ⟨QX ht.1 (QB h2) fun _ _ h=>h,hs.2.mono (QB h1)⟩ h
lemma mv (hγ:Loc le γ){S S1 S2 S12:Set (Fin N)}(h:S1∪S2=S)(h':S1∩S2=S12)(u1:Up le S1)(u2:Up le S2){t1 t2 T8:ℂ}(h1:Z5 (RT γ) (PS le S1) t1)(h2:Z5 (RT γ) (PS le S2) t2)(VA:Z5 (RT γ) (PS le S12) T8):Z5 (RT γ) (PS le S) (t2*(t1/T8)):=by
 aesop(add norm-200(by
  subst h h'
  have hd:∀r q,(RT γ).d r q≠0->r⊆q:=fun r q h0=>QB (by
   intro h1
   exact h0 (by simp[RT,h1]))
  have q:Z5 (RT γ) (fun c=>PS le S1 c/\¬PS le (S1∩S2) c) (t1/T8):=by
   refine Z5.quot (P:=PS le S1) (Q:=PS le (S1∩S2)) ?_ (fun c h h'=>h'.2 h) ?_ h1 VA
   ·intro c
    constructor
    ·intro hc
     by_cases h3:PS le (S1∩S2) c
     ·exact Or.inl h3
     ·exact Or.inr ⟨hc,h3⟩
    ·rintro (hc | hc)
     ·exact⟨QX hc.1 subset_rfl fun _ _ h=>h.1,hc.2⟩
     ·exact hc.1
   ·intro r q Zp hq
    by_contra h0
    exact Zp.2 ⟨QX hq.1 (hd _ _ h0) fun _ _ h=>h,Zp.1.2⟩
  refine Z5.total (Q:=PS le S2) (sqT hr hm hγ _) ?_ ?_ ?_ h2 q
  ·intro c
   constructor
   ·intro hc
    have key:∀T,Up le T->mn c hc.2∈T->PS le T c:=fun T hT h3=>
     ⟨⟨fun x hx=>hT _ _ (Yh hr hm hc.1 hc.2 hx) h3,hc.1.2⟩,hc.2⟩
    by_cases h3:mn c hc.2∈S2
    ·exact Or.inl (key _ u2 h3)
    ·refine Or.inr ⟨key _ u1 ((hc.1.1 _ (Finset.min'_mem c hc.2)).resolve_right h3),?_⟩
     exact fun h4=>h3 (h4.1.1 _ (Finset.min'_mem c hc.2)).2
   ·rintro (hc | hc)
    ·exact⟨QX hc.1 subset_rfl fun _ _ h=>Or.inr h,hc.2⟩
    ·exact⟨QX hc.1.1 subset_rfl fun _ _ h=>Or.inl h,hc.1.2⟩
  ·intro c hc ZE
   exact ZE.2 ⟨⟨fun x hx=>⟨ZE.1.1.1 x hx,hc.1.1 x hx⟩,hc.1.2⟩,hc.2⟩
  ·intro r q Zp hq
   by_contra h0
   refine Zp.2 ⟨⟨fun x hx=>⟨Zp.1.1.1 x hx,hq.1.1 x (hd _ _ h0 hx)⟩,Zp.1.1.2⟩,Zp.1.2⟩))
end twisted
inductive Lb | o | v0 | v1 | ep | em deriving DecidableEq
instance:Fintype Lb:=⟨{.o,.v0,.v1,.ep,.em},fun x=>by cases x <;> decide⟩
section circle
variable {N:ℕ}
lemma Ry {M:Type*}[AddCommMonoid M](f:Lb×Finset (Fin N)->M):∑j,f j=∑c,f (.o,c)+(∑ c,f (.v0,c)+(∑ c,f (.v1,c)+(∑ c,f (.ep,c)+∑c,f (.em,c)))):=by
 aesop(add norm-200(by
  rw[Fintype.sum_prod_type]
  have h:(Finset.univ:Finset Lb)={.o,.v0,.v1,.ep,.em}:=rfl
  rw[h,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]))
def dY (γ:Fin N->Fin N->ℂ)(b0 b1:Fin N->ℂ)(gp gm:ℂ):Lb×Finset (Fin N)->Lb×Finset (Fin N)->ℂ
 | (.o,s),(.o,t)=>(inc s t:ℂ)*gh γ t s
 | (.o,s),(.v0,t)=>if s=t then bh b0 t else 0
 | (.o,s),(.v1,t)=>if s=t then bh b1 t else 0
 | (.v0,s),(.v0,t)=>-(inc s t:ℂ)
 | (.v1,s),(.v1,t)=>-(inc s t:ℂ)
 | (.v0,s),(.ep,t)=>if s=t then -1 else 0
 | (.v0,s),(.em,t)=>if s=t then -1 else 0
 | (.v1,s),(.ep,t)=>if s=t then gp else 0
 | (.v1,s),(.em,t)=>if s=t then gm else 0
 | (.ep,s),(.ep,t)=>(inc s t:ℂ)
 | (.em,s),(.em,t)=>(inc s t:ℂ)
 | _,_=>0
def lv:Lb->ℤ | .o=>0 | .v0=>1 | .v1=>1 | .ep=>2 | .em=>2
def lw:Lb->ℤ | .o=>0 | .v0=>1 | .v1=>2 | .ep=>3 | .em=>4
lemma QY {γ:Fin N->Fin N->ℂ}{b0 b1:Fin N->ℂ}{gp gm:ℂ}{x y:Lb×Finset (Fin N)}(h:dY γ b0 b1 gp gm x y≠0):(x.1=y.1/\inc x.2 y.2≠0)\/(x.2=y.2/\lv y.1=lv x.1+1/\lw x.1<lw y.1):=by
 aesop(add norm-200(by
  obtain⟨a,s⟩:=x
  obtain⟨b,t⟩:=y
  cases a <;> cases b <;> simp only[dY]at h <;> first
   | exact absurd rfl h
   | (refine Or.inl ⟨rfl,fun h1=>h ?_⟩; simp only[]at h1; rw[h1]; simp)
   | (refine Or.inr ⟨by_contra fun h1=>h (if_neg h1),by simp[lv],by simp[lw]⟩)))
lemma T9 {γ:Fin N->Fin N->ℂ}{b0 b1:Fin N->ℂ}{gp gm:ℂ}{r q:Lb×Finset (Fin N)}(hr:r.2.Nonempty)(hq:q.2=∅):dY γ b0 b1 gp gm r q=0:=by
 aesop(add norm-200(by
  by_contra h
  rcases QY h with⟨_,h1⟩ | ⟨h1,_⟩
  ·rw[hq]at h1
   exact h1 (T7 _)
  ·exact hr.ne_empty (h1.trans hq)))
def RY (γ:Fin N->Fin N->ℂ)(b0 b1:Fin N->ℂ)(gp gm:ℂ):Raw (Lb×Finset (Fin N)) where
 deg y:=y.2.card+lv y.1
 d:=dY γ b0 b1 gp gm
 XB x y h:=by
  rcases QY h with⟨h1,h2⟩ | ⟨h1,h2,_⟩
  ·rw[h1,WX h2]
   push_cast
   ring
  ·rw[h1,h2]
   ring
variable {le:Fin N->Fin N->Prop} {γ:Fin N->Fin N->ℂ} {D:Set (Fin N)} {E:Fin 4->Set (Fin N)} {b0 b1:Fin N->ℂ} {gp gm:ℂ}
def VY (le:Fin N->Fin N->Prop)(D:Set (Fin N))(E:Fin 4->Set (Fin N)):Lb×Finset (Fin N)->Prop
 | (.o,c)=>PS le D c
 | (.v0,c)=>Ch le (E 0) c
 | (.v1,c)=>Ch le (E 1) c
 | (.ep,c)=>Ch le (E 2) c
 | (.em,c)=>Ch le (E 3) c
lemma Ta (y:Lb×Finset (Fin N)):VY le D E y↔(VY le D E y/\y.2=∅)\/(VY le D E y/\y.2.Nonempty):=by rw[<-and_or_left,and_iff_left y.2.eq_empty_or_nonempty]
lemma Pv (s t:Finset (Fin N))(x:ℂ):∑c,(inc s c:ℂ)*(if c=t then x else 0)=inc s t*x:=by simp
lemma j8 (hs:Split D E):(∀ c,Ch le (E 0) c->Ch le D c)/\(∀ c,Ch le (E 1) c->Ch le D c)/\(∀ c,Ch le (E 2) c->Ch le (E 0) c/\Ch le (E 1) c)/\(∀ c,Ch le (E 3) c->Ch le (E 0) c/\Ch le (E 1) c):=by
 aesop(add norm-200(by
  obtain⟨h1,h2,_⟩:=hs
  have h3:∀x,x∈E 2∪E 3->x∈E 0/\x∈E 1:=fun x hx=>by rwa [<-h2]at hx
  refine⟨fun c h=>⟨fun x hx=>h1 ▸ Or.inl (h.1 x hx),h.2⟩,fun c h=>⟨fun x hx=>h1 ▸ Or.inr (h.1 x hx),h.2⟩,fun c h=>?_,fun c h=>?_⟩
  ·exact⟨⟨fun x hx=>(h3 x (Or.inl (h.1 x hx))).1,h.2⟩,⟨fun x hx=>(h3 x (Or.inl (h.1 x hx))).2,h.2⟩⟩
  ·exact⟨⟨fun x hx=>(h3 x (Or.inr (h.1 x hx))).1,h.2⟩,⟨fun x hx=>(h3 x (Or.inr (h.1 x hx))).2,h.2⟩⟩))
lemma j9 {S:Set (Fin N)}{g:ℂ}(h:∀x∈S,g*b1 x=b0 x){c:Finset (Fin N)}(hc:Ch le S c):g*bh b1 c=bh b0 c:=by
 aesop(add norm-200(by
  rw[bh,bh]
  split_ifs with h1
  ·exact h _ (hc.1 _ (Finset.min'_mem c h1))
  ·rw[mul_zero]))
variable (hr:∀x,le x x) (hm:∀x y,le x y->x<=y)
include hr hm
lemma sqY (hγ:Loc le γ)(hs:Split D E)(t0:Zh le γ (E 0) b0)(t1:Zh le γ (E 1) b1)(h2:∀x∈E 2,gp*b1 x=b0 x)(h3:∀x∈E 3,gm*b1 x=b0 x):Sq (RY γ b0 b1 gp gm) (VY le D E):=fun x z hx hz=>by
 classical
 obtain⟨c0,c1,c2,c3⟩:=j8 (le:=le) hs
 have key:∑j,dY γ b0 b1 gp gm x j*dY γ b0 b1 gp gm j z=0:=by
  obtain⟨a,s⟩:=x
  obtain⟨b,t⟩:=z
  have ii:∑c,(inc s c:ℂ)*(inc c t:ℂ)=0:=by
   have:=j5 s t
   exact_mod_cast this
  rw[Ry]
  cases a <;> cases b <;> simp only[dY] <;> simp only[VY]at hx hz
  ·have:=j7 hr hm hγ hx.2 hz.1
   simpa[RT]using this
  ·have h4:(inc s t:ℂ)*gh γ t s*bh b0 t=bh b0 s*inc s t:=by
    by_cases h5:inc s t=0
    ·simp[h5]
    ·rw[mul_assoc,j6 hr hm (E 0) t0 hz hx.2 (QB h5),mul_comm]
   simp[h4]
  ·have h4:(inc s t:ℂ)*gh γ t s*bh b1 t=bh b1 s*inc s t:=by
    by_cases h5:inc s t=0
    ·simp[h5]
    ·rw[mul_assoc,j6 hr hm (E 1) t1 hz hx.2 (QB h5),mul_comm]
   simp[h4]
  ·have h4:=j9 h2 hz
   by_cases h5:s=t
   ·subst h5
    simp[mul_comm _ gp,h4]
   ·simp[h5]
  ·have h4:=j9 h3 hz
   by_cases h5:s=t
   ·subst h5
    simp[mul_comm _ gm,h4]
   ·simp[h5]
  all_goals first
   | (simp[ii]; done)
   | simp[mul_comm]
 refine(Finset.sum_congr rfl fun j _=>?_).trans key
 split_ifs with hj
 ·rfl
 ·by_contra h0
  have h1:dY γ b0 b1 gp gm x j≠0:=fun h=>h0 (by rw[h,zero_mul])
  have h4:dY γ b0 b1 gp gm j z≠0:=fun h=>h0 (by rw[h,mul_zero])
  apply hj
  have h5:=QY h1
  have h6:=QY h4
  obtain⟨a,s⟩:=x
  obtain⟨b,c⟩:=j
  obtain⟨e,t⟩:=z
  have h7:c=∅->b≠ .o:=by
   rintro rfl rfl
   cases a
   ·rcases h5 with⟨_,h5⟩ | ⟨h5,_⟩
    ·exact h5 (T7 s)
    ·exact hx.2.ne_empty h5
   all_goals exact h1 rfl
  have h8:c⊆t:=by
   rcases h6 with⟨_,h6⟩ | ⟨h6,_⟩
   ·exact QB h6
   ·exact h6.subset
  have h9:∀S:Set (Fin N),Ch le S t->Ch le S c:=fun S h=>QX h h8 fun _ _ h=>h
  have KY:b= .o->c.Nonempty:=fun hb=>Finset.nonempty_iff_ne_empty.2 fun hc=>h7 hc hb
  cases b <;> cases e <;> first
   | exact absurd rfl h4
   | exact h9 _ hz
   | exact⟨h9 _ hz.1,KY rfl⟩
   | exact⟨c0 _ (h9 _ hz),KY rfl⟩
   | exact⟨c1 _ (h9 _ hz),KY rfl⟩
   | exact h9 _ (c2 _ hz).1
   | exact h9 _ (c2 _ hz).2
   | exact h9 _ (c3 _ hz).1
   | exact h9 _ (c3 _ hz).2
end circle
section pieces
variable {N:ℕ} {le:Fin N->Fin N->Prop} {γ:Fin N->Fin N->ℂ} {D:Set (Fin N)} {E:Fin 4->Set (Fin N)} {b0 b1:Fin N->ℂ} {gp gm:ℂ}
lemma Rz (a:Lb)(S:Set (Fin N))(ε:ℤ)(hε:ε*ε=1)(hd:∀s t,dY γ b0 b1 gp gm (a,s) (a,t)=((ε*inc s t:ℤ):ℂ))(ex:XL (Ch le S))(hq:Sq (RY γ b0 b1 gp gm) (fun y=>y.1=a/\Ch le S y.2)):Z5 (RY γ b0 b1 gp gm) (fun y=>y.1=a/\Ch le S y.2) 1:=by
 aesop(add norm-200(by
  classical
  have key:∀(s:Finset (Fin N)) (z:Lb×Finset (Fin N)->ℤ),∑j:Lb×Finset (Fin N),(if j.1=a then ε*inc s j.2 else 0)*z j=∑t,inc s t*(ε*z (a,t)):=fun s z=>by
   rw[Fintype.sum_prod_type,Finset.sum_eq_single a]
   ·refine Finset.sum_congr rfl fun t _=>?_
    rw[if_pos rfl]
    ring
   ·intro b _ hb
    exact Finset.sum_eq_zero fun t _=>by rw[if_neg hb,zero_mul]
   ·simp
  refine Z5.integral hq (fun _=>1) (fun _ _=>one_pow _) (fun i j=>if j.1=a then ε*inc i.2 j.2 else 0) ?_ ?_
  ·rintro⟨_,s⟩ ⟨_,t⟩ ⟨rfl,_⟩ ⟨hb,_⟩
   simp only at hb
   subst hb
   rw[if_pos rfl,one_mul,mul_one]
   exact hd s t
  ·intro z h0 h1
   obtain⟨y,hy,Z3⟩:=ex (fun t=>ε*z (a,t)) (fun t ht=>by rw[h0 (a,t) fun h=>ht h.2,mul_zero]) fun s=>by
    by_cases hs:Ch le S s
    ·rw[<-key]
     exact h1 (a,s) ⟨rfl,hs⟩
    ·refine Finset.sum_eq_zero fun t _=>?_
     by_cases h2:inc s t=0
     ·rw[h2,zero_mul]
     ·rw[h0 (a,t) fun h=>hs (QX h.2 (QB h2) fun _ _ h=>h),mul_zero,mul_zero]
   refine⟨fun j=>if j.1=a then y j.2 else 0,?_,?_⟩
   ·rintro⟨b,t⟩ hb
    by_cases h2:b=a
    ·exact(if_pos h2).trans (hy t fun h=>hb ⟨h2,h⟩)
    ·exact if_neg h2
   ·rintro⟨_,s⟩ ⟨rfl,_⟩
    rw[key]
    simp only[if_true]
    have h3:∀t,inc s t*(ε*y t)=ε*(inc s t*y t):=fun t=>by ring
    rw[Finset.sum_congr rfl fun t _=>h3 t,<-Finset.mul_sum,Z3 s,<-mul_assoc,hε,one_mul]))
lemma cones (hS:Sq (RY γ b0 b1 gp gm) (VY le D E))(eE:∀y,XL (Ch le (E y))):Z5 (RY γ b0 b1 gp gm) (fun y=>VY le D E y/\y.1≠ .o) 1:=by
 aesop(add norm-200(by
  classical
  have hz:∀x y,(RY γ b0 b1 gp gm).d x y≠0->lw x.1<=lw y.1:=fun x y h=>by
   rcases QY h with⟨h1,_⟩ | ⟨_,_,h1⟩
   ·rw[h1]
   ·exact h1.le
  have h1:Sq (RY γ b0 b1 gp gm) (fun y=>VY le D E y/\y.1≠ .o):=by
   refine WW (Q:=fun y=>VY le D E y/\y.1= .o) hS (fun y=>?_) ?_
   ·by_cases h:y.1= .o <;> simp[h]
   ·intro r q hr hq
    by_contra h
    have h2:=hz _ _ h
    rw[hq.2]at h2
    have h3:=hr.2
    revert h2 h3
    cases r.1 <;> simp[lw]
  have lab:∀(a:Lb) (S:Set (Fin N)) (ε:ℤ),ε*ε=1->a≠ .o->(∀ s t,dY γ b0 b1 gp gm (a,s) (a,t)=((ε*inc s t:ℤ):ℂ))->XL (Ch le S)->(∀ c,VY le D E (a,c)↔Ch le S c)->Sq (RY γ b0 b1 gp gm) (fun y=>(VY le D E y/\y.1≠ .o)/\lw y.1=lw a)->Z5 (RY γ b0 b1 gp gm) (fun y=>(VY le D E y/\y.1≠ .o)/\lw y.1=lw a) 1:=by
   intro a S ε hε ha hd ex hV h1
   have hi:∀y:Lb×Finset (Fin N),((VY le D E y/\y.1≠ .o)/\lw y.1=lw a)↔(y.1=a/\Ch le S y.2):=by
    rintro⟨b,c⟩
    constructor
    ·rintro⟨⟨h2,_⟩,h3⟩
     have h4:b=a:=by
      revert h3
      cases a <;> cases b <;> simp[lw]
     subst h4
     exact⟨rfl,(hV c).1 h2⟩
    ·rintro⟨h2,h3⟩
     simp only at h2
     subst h2
     exact⟨⟨(hV c).2 h3,ha⟩,rfl⟩
   refine(Rz a S ε hε hd ex ?_).iff fun y=>(hi y).symm
   have h5:(fun y:Lb×Finset (Fin N)=>y.1=a/\Ch le S y.2)=fun y=>(VY le D E y/\y.1≠ .o)/\lw y.1=lw a:=funext fun y=>propext (hi y).symm
   rw[h5]
   exact h1
  refine Z5.filter h1 (fun y=>lw y.1) hz fun v hq=>?_
  by_cases hv:∃a,a≠Lb.o/\lw a=v
  ·obtain⟨a,ha,rfl⟩:=hv
   cases a
   ·exact absurd rfl ha
   ·exact lab _ (E 0) (-1) (by norm_num) ha (fun s t=>by simp[dY]) (eE 0) (fun _=>Iff.rfl) hq
   ·exact lab _ (E 1) (-1) (by norm_num) ha (fun s t=>by simp[dY]) (eE 1) (fun _=>Iff.rfl) hq
   ·exact lab _ (E 2) 1 (by norm_num) ha (fun s t=>by simp[dY]) (eE 2) (fun _=>Iff.rfl) hq
   ·exact lab _ (E 3) 1 (by norm_num) ha (fun s t=>by simp[dY]) (eE 3) (fun _=>Iff.rfl) hq
  ·exact Z5.empty fun y hy=>hv ⟨y.1,hy.1.2,hy.2⟩))
end pieces
section RA
variable {N:ℕ} {le:Fin N->Fin N->Prop} {γ:Fin N->Fin N->ℂ} {D:Set (Fin N)} {E:Fin 4->Set (Fin N)} {b0 b1:Fin N->ℂ} {gp gm:ℂ}
section labels
open Classical
variable (V:Lb->Prop)
def bt:Lb->ℤ | .o=>0 | .v0=>0 | .v1=>if V .v0 then 1 else 0 | .ep=>1 | .em=>1
def Lo:Lb->Prop | .o=>True | .v1=>V .v0 | _=>False
def ua:Lb->Lb
 | .o=>if V .v0 then .v0 else .v1 | .v1=>if V .ep then .ep else .em | x=>x
def da:Lb->Lb | .ep=>.v1 | .em=>.v1 | _=>.o
variable {V}
lemma JA (a:Lb):0<=bt V a/\bt V a<=1:=by
 aesop(add norm-200(by
  cases a <;> simp only[bt] <;> first | decide | (split_ifs <;> decide)))
lemma RB {a b:Lb}(h:lv b=lv a+1):bt V a<=bt V b:=by
 aesop(add norm-200(by
  cases a
  ·exact(JA b).1
  ·exact(JA b).1
  all_goals cases b <;> first | exact absurd h (by decide) | exact(JA _).2))
variable (k1:V .o->V .v0\/V .v1) (k2:V .v0\/V .v1->V .o) (k4:V .ep\/V .em->V .v0/\V .v1) (k6:V .v0->V .v1->V .ep\/V .em) (k7:V .ep->¬V .em)
include k1 k6 in
lemma RC {a:Lb}(h:V a)(h':Lo V a):V (ua V a)/\bt V (ua V a)=bt V a/\¬Lo V (ua V a)/\da (ua V a)=a:=by
 aesop(add norm-200(by
  cases a
  ·by_cases h0:V .v0
   ·rw[ua,if_pos h0]
    exact⟨h0,rfl,id,rfl⟩
   ·rw[ua,if_neg h0]
    exact⟨(k1 h).resolve_left h0,if_neg h0,h0,rfl⟩
  ·exact h'.elim
  ·by_cases h0:V .ep
   ·rw[ua,if_pos h0]
    exact⟨h0,(if_pos h').symm,id,rfl⟩
   ·rw[ua,if_neg h0]
    exact⟨(k6 h' h).resolve_left h0,(if_pos h').symm,id,rfl⟩
  ·exact h'.elim
  ·exact h'.elim))
include k2 k4 k7 in
lemma ja {b:Lb}(h:V b)(h':¬Lo V b):V (da b)/\bt V (da b)=bt V b/\Lo V (da b)/\ua V (da b)=b:=by
 aesop(add norm-200(by
  cases b
  ·exact absurd trivial h'
  ·exact⟨k2 (Or.inl h),rfl,trivial,if_pos h⟩
  ·exact⟨k2 (Or.inr h),(if_neg h').symm,trivial,if_neg h'⟩
  ·exact⟨(k4 (Or.inl h)).2,if_pos (k4 (Or.inl h)).1,(k4 (Or.inl h)).1,if_pos h⟩
  ·exact⟨(k4 (Or.inr h)).2,if_pos (k4 (Or.inr h)).1,(k4 (Or.inr h)).1,if_neg fun h1=>k7 h1 h⟩))
include k2 k4 k7 in
lemma RD {a b:Lb}(h:V b)(h1:lv b=lv a+1)(h2:bt V a=bt V b):Lo V a/\b=ua V a:=by
 aesop(add norm-200(by
  have h3:¬Lo V b:=by
   cases b <;> first | exact id | skip
   ·cases a <;> exact absurd h1 (by decide)
   ·intro h3
    rw[show bt V .v1=1 from if_pos h3]at h2
    cases a <;> first | exact absurd h2 zero_ne_one | exact absurd h1 (by decide)
  obtain⟨_,h4,h5,h6⟩:=ja k2 k4 k7 h h3
  have h7:a=da b:=by cases b <;> cases a <;> first | rfl | exact absurd h1 (by decide) | exact absurd h2 zero_ne_one
  rw[h7]
  exact⟨h5,h6.symm⟩))
end labels
lemma jb {S:Set (Fin N)}{b:Fin N->ℂ}(hb:Zh le γ S b){c:Finset (Fin N)}(hc:Ch le S c)(hn:c.Nonempty):bh b c^7=1:=by
 aesop(add norm-200(by
  rw[bh,dif_pos hn]
  exact hb.1 _ (hc.1 _ (Finset.min'_mem c hn))))
variable (hr:∀x,le x x) (hm:∀x y,le x y->x<=y)
include hr hm
lemma jc {S S1 S2:Set (Fin N)}(h:S⊆S1∪S2)(u1:Up le S1)(u2:Up le S2){c:Finset (Fin N)}(hc:Ch le S c)(hn:c.Nonempty):Ch le S1 c\/Ch le S2 c:=by
 aesop(add norm-200(by
  have key:∀T,Up le T->mn c hn∈T->Ch le T c:=fun T hT h3=>
   ⟨fun x hx=>hT _ _ (Yh hr hm hc hn hx) h3,hc.2⟩
  exact(h (hc.1 _ (Finset.min'_mem c hn))).imp (key _ u1) (key _ u2)))
lemma RE (hs:Split D E)(uE:∀y,Up le (E y))(t0:Zh le γ (E 0) b0)(t1:Zh le γ (E 1) b1)(hp:gp^7=1)(hg:gm^7=1)(hS:Sq (RY γ b0 b1 gp gm) (VY le D E)):Z5 (RY γ b0 b1 gp gm) (fun y=>VY le D E y/\y.2.Nonempty) 1:=by
 aesop(add norm-200(by
  classical
  obtain⟨c0,c1,c2,c3⟩:=j8 (le:=le) hs
  let V:Finset (Fin N)->Lb->Prop:=fun c a=>VY le D E (a,c)
  have k1:∀c,V c .o->V c .v0\/V c .v1:=fun c hc=>
   jc hr hm hs.1.ge (uE 0) (uE 1) hc.1 hc.2
  have k2:∀c:Finset (Fin N),c.Nonempty->V c .v0\/V c .v1->V c .o:=fun c hn h=>
   ⟨h.elim (c0 c) (c1 c),hn⟩
  have k4:∀c,V c .ep\/V c .em->V c .v0/\V c .v1:=fun c h=>h.elim (c2 c) (c3 c)
  have k6:∀c:Finset (Fin N),c.Nonempty->V c .v0->V c .v1->V c .ep\/V c .em:=fun c hc h4 h5=>jc hr hm hs.2.1.le (uE 2) (uE 3) (S:=E 0∩E 1) ⟨fun x hx=>⟨h4.1 x hx,h5.1 x hx⟩,h4.2⟩ hc
  have k7:∀c:Finset (Fin N),c.Nonempty->V c .ep->¬V c .em:=fun c ⟨x,hx⟩ h4 h5=>Set.disjoint_left.1 hs.2.2 (h4.1 x hx) (h5.1 x hx)
  refine Z5.filter (WW hS Ta fun _ _ h h'=>T9 h.2 h'.2) (fun y=>2*(y.2.card:ℤ)+bt (V y.2) y.1) (fun i j h=>?_) fun v hq=>?_
  ·rcases QY h with⟨_,h1⟩ | ⟨h1,h2,_⟩
   ·have h3:=WX h1
    have h4:=(JA (V:=V i.2) i.1).2
    have h5:=(JA (V:=V j.2) j.1).1
    omega
   ·simp only[h1]
    exact add_le_add_right (RB h2) _
  ·refine Z5.pair hq (fun y=>Lo (V y.2) y.1) (fun y=>(ua (V y.2) y.1,y.2)) (fun y=>(da y.1,y.2)) ?_ ?_ ?_
   ·rintro⟨a,c⟩ ⟨⟨h,hn⟩,hv⟩ hL
    obtain⟨h1,h2,h3,h4⟩:=RC (k1 c) (k6 c hn) h hL
    refine⟨⟨⟨h1,hn⟩,(congrArg _ h2).trans hv⟩,h3,Prod.ext h4 rfl,?_⟩
    show dY γ b0 b1 gp gm (a,c) (ua (V c) a,c)^7=1
    cases a <;> first | exact hL.elim | skip
    ·by_cases h0:V c .v0
     ·rw[ua,if_pos h0,dY,if_pos rfl]
      exact jb t0 h0 hn
     ·rw[ua,if_neg h0,dY,if_pos rfl]
      exact jb t1 ((k1 c h).resolve_left h0) hn
    ·by_cases h0:V c .ep
     ·rw[ua,if_pos h0,dY,if_pos rfl,hp]
     ·rw[ua,if_neg h0,dY,if_pos rfl,hg]
   ·rintro⟨b,c⟩ ⟨⟨h,hn⟩,hv⟩ hL
    obtain⟨h1,h2,h3,h4⟩:=ja (k2 c hn) (k4 c) (k7 c hn) h hL
    exact⟨⟨⟨h1,hn⟩,(congrArg _ h2).trans hv⟩,h3,Prod.ext h4 rfl⟩
   ·rintro⟨a,s⟩ ⟨b,t⟩ ⟨_,hv⟩ ⟨⟨h,hn⟩,KK⟩ hd
    have h9:=hv.trans KK.symm
    rcases QY hd with⟨_,h1⟩ | ⟨h1,h2,_⟩
    ·have h3:=WX h1
     have h4:=(JA (V:=V s) a).2
     have h5:=(JA (V:=V t) b).1
     simp only at h3 h9
     omega
    ·obtain rfl:s=t:=h1
     obtain⟨h3,h4⟩:=RD (k2 s hn) (k4 s) (k7 s hn) h h2 (add_left_cancel h9)
     exact⟨h3,Prod.ext h4 rfl⟩))
end RA
section assembly
variable {N:ℕ} {le:Fin N->Fin N->Prop} {γ:Fin N->Fin N->ℂ} {D:Set (Fin N)} {E:Fin 4->Set (Fin N)} {b0 b1:Fin N->ℂ} {gp gm:ℂ}
def circ (M:Matrix (Fin 2) (Fin 2) ℂ):Cx (Fin 2 ⊕ Fin 2) where
 deg:=Sum.elim (fun _=>1) (fun _=>2)
 d:=Matrix.fromBlocks 0 M 0 0
 XB:=by rintro (i | i) (j | j) h <;> first | rfl | exact absurd rfl h
 sq:=by
  rw[Matrix.fromBlocks_multiply]
  simp only[Matrix.zero_mul,Matrix.mul_zero,add_zero,Matrix.fromBlocks_zero]
lemma RF (M:Matrix (Fin 2) (Fin 2) ℂ)(h:M.det≠0):Tor (circ M) M.det:=by
 aesop(add norm-200(by
  have u:=isUnit_iff_ne_zero.2 h
  let f:Fin 2 ≃ {z:Fin 2 ⊕ Fin 2 // Even ((circ M).deg z)}:=⟨fun i=>⟨.inr i,even_two⟩,fun z=>z.1.elim id id,fun _=>rfl,by
   rintro⟨i | i,h⟩
   ·exact absurd h Int.not_even_one
   ·rfl⟩
  let g:Fin 2 ≃ {z:Fin 2 ⊕ Fin 2 // ¬Even ((circ M).deg z)}:=⟨fun i=>⟨.inl i,Int.not_even_one⟩,fun z=>z.1.elim id id,fun _=>rfl,by
   rintro⟨i | i,h⟩
   ·rfl
   ·exact absurd even_two h⟩
  have h1:=Tor.mk' (circ M) (Matrix.fromBlocks 0 0 M⁻¹ 0) (by rintro (i | i) (j | j) h <;> first | rfl | exact absurd rfl h) (by
   rw[circ,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add]
   simp only[Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.mul_nonsing_inv _ u,Matrix.nonsing_inv_mul _ u,Matrix.fromBlocks_one]) (f.symm.trans g)
  rw[<-Matrix.det_submatrix_equiv_self f]at h1
  exact(congrArg (fun A=>Tor (circ M) (Matrix.det A)) (Matrix.ext fun i j=>add_zero (M i j))).mp h1))
lemma RG (hS:Sq (RY γ b0 b1 gp gm) (VY le D E))(h:gp-gm≠0):Z5 (RY γ b0 b1 gp gm) (fun y=>VY le D E y/\y.2=∅) (gp-gm):=by
 aesop(add norm-200(by
  have hc:∀S:Set (Fin N),Ch le S ∅:=fun S=>⟨by simp,by simp⟩
  have hd:gp-gm=(!![-1,-1; gp,gm]:Matrix (Fin 2) (Fin 2) ℂ).det:=by
   rw[Matrix.det_fin_two_of]
   ring
  let f:Fin 2 ⊕ Fin 2 ≃ {y // VY le D E y/\y.2=∅}:={ toFun:=Sum.elim ![⟨(.v0,∅),hc _,rfl⟩,⟨(.v1,∅),hc _,rfl⟩] ![⟨(.ep,∅),hc _,rfl⟩,⟨(.em,∅),hc _,rfl⟩],invFun:=fun y=>match y.1.1 with
                                                      | .v1=>.inl 1
                                                      | .ep=>.inr 0
                                                      | .em=>.inr 1
                                                      | _=>.inl 0,left_inv:=by rintro (i | i) <;> revert i <;> exact Fin.forall_fin_two.2 ⟨rfl,rfl⟩,right_inv:=by
                                                      rintro⟨⟨a,c⟩,h1,h2⟩
                                                      obtain rfl:c=∅:=h2
                                                      cases a <;> first | rfl | exact absurd rfl h1.2.ne_empty }
  rw[hd]at h ⊢
  have e0:((inc (∅:Finset (Fin N)) ∅:ℤ):ℂ)=0:=by rw[T7,Int.cast_zero]
  have e1:-((inc (∅:Finset (Fin N)) ∅:ℤ):ℂ)=0:=by rw[e0,neg_zero]
  refine Z5.Ru (T4 hS Ta fun _ _ h h'=>T9 h.2 h'.2) f ?_ ?_ (RF _ h)
  ·rintro (i | i) <;> revert i <;> exact Fin.forall_fin_two.2 ⟨rfl,rfl⟩
  ·rintro (i | i) (j | j) <;> revert i j <;> refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_,?_⟩,Fin.forall_fin_two.2 ⟨?_,?_⟩⟩ <;> first | exact e0 | exact e1 | exact if_pos rfl | rfl))
variable (hr:∀x,le x x) (hm:∀x y,le x y->x<=y)
include hr hm
lemma circle (hγ:Loc le γ)(hs:Split D E)(uE:∀y,Up le (E y))(eE:∀y,XL (Ch le (E y)))(t0:Zh le γ (E 0) b0)(t1:Zh le γ (E 1) b1){p w:ℂ}(hp:p^7=1)(hw:w^7=1)(n:w≠1)(g2:∀x∈E 2,b1 x=b0 x*p)(g3:∀x∈E 3,b1 x=b0 x*(p*w)):Z5 (RT γ) (PS le D) (w-1):=by
 aesop(add norm-200(by
  classical
  have p0:=T6 hp
  have w0:=T6 hw
  have h2:∀x∈E 2,p⁻¹*b1 x=b0 x:=fun x hx=>by
   rw[g2 x hx]
   field_simp
  have h3:∀x∈E 3,(p*w)⁻¹*b1 x=b0 x:=fun x hx=>by
   rw[g3 x hx]
   field_simp
  have hS:=sqY hr hm hγ hs t0 t1 h2 h3
  have e1:p⁻¹-(p*w)⁻¹=1*(p*w)⁻¹*(w-1):=by field_simp
  have h0:p⁻¹-(p*w)⁻¹≠0:=by
   rw[e1,one_mul]
   exact mul_ne_zero (inv_ne_zero (mul_ne_zero p0 w0)) (sub_ne_zero.2 n)
  have hq:(p*w)⁻¹^7=1:=by rw[inv_pow,mul_pow,hp,hw,one_mul,inv_one]
  have T:=Z5.total hS Ta (fun y hy Z3=>Z3.2.ne_empty hy.2) (fun _ _ h h'=>T9 h.2 h'.2) (RG hS h0) (RE hr hm hs uE t0 t1 (by rw[inv_pow,hp,inv_one]) hq hS)
  have T2:=Z5.sub (Q:=fun y=>VY le D E y/\y.1= .o) (fun y=>by
   by_cases h:y.1= .o <;> simp[h]) (fun y hy Z3=>Z3.2 hy.2) (fun r q Zp hq=>by
   by_contra h
   rcases QY h with⟨h1,_⟩ | ⟨_,h1,_⟩
   ·exact Zp.2 (h1.trans hq.2)
   ·have h4:=Zp.2
    rw[hq.2]at h1
    revert h1 h4
    cases r.1 <;> simp[lv]) T (cones hS eE)
  let f:{y // VY le D E y/\y.1= .o} ≃ {c // PS le D c}:={ toFun:=fun y=>⟨y.1.2,by
                                                           obtain⟨⟨a,c⟩,h1,h2⟩:=y
                                                           simp only at h2
                                                           subst h2
                                                           exact h1⟩,invFun:=fun c=>⟨(.o,c.1),c.2,rfl⟩,left_inv:=by
                                                           rintro⟨⟨a,c⟩,h1,h2⟩
                                                           simp only at h2
                                                           subst h2
                                                           rfl,right_inv:=fun _=>rfl }
  have h6:=Z5.of_equiv (sqT hr hm hγ D) f (by
   rintro⟨⟨a,c⟩,h1,h2⟩
   simp only at h2
   subst h2
   simp[f,RT,RY,lv]) (by
   rintro⟨⟨a,c⟩,h1,h2⟩ ⟨⟨a',c'⟩,ZQ,Q2⟩
   simp only at h2 Q2
   subst h2 Q2
   rfl) T2
  exact h6.congr hq (by rw[mul_one,div_one,e1,one_mul])))
omit hr hm in
lemma Up.inter {S T:Set (Fin N)}(h:Up le S)(h':Up le T):Up le (S∩T):=fun x y Zc hx=>⟨h x y Zc hx.1,h' x y Zc hx.2⟩
omit hr hm in
lemma jd {S T:Set (Fin N)}{b:Fin N->ℂ}(h:Zh le γ S b)(hT:T⊆S):Zh le γ T b:=⟨fun x hx=>h.1 x (hT hx),fun x hx y hy=>h.2 x (hT hx) y (hT hy)⟩
lemma RH (hγ:Loc le γ){U1 U2:Set (Fin N)}{A B C:Fin 4->Set (Fin N)}{CA:Fin 4->Fin 4->Set (Fin N)}(hU:U1∪U2=Set.univ)(RI:Up le U1)(RJ:Up le U2)(uA:∀y,Up le (A y))(uB:∀y,Up le (B y))(uC:∀x,Up le (C x))(sA:Split U1 A)(sB:Split U2 B)(sC:Split (U1∩U2) C)(Xs:∀x y,CA x y=C x∩A y)(eA:∀y,XL (Ch le (A y)))(eB:∀y,XL (Ch le (B y)))(RK:∀x y,XL (Ch le (CA x y))){b0 b1 c0 c1:Fin N->ℂ}(XD:Zh le γ (A 0) b0)(QZ:Zh le γ (A 1) b1)(Qc:Zh le γ (B 0) c0)(J0:Zh le γ (B 1) c1){p w1 q w2:ℂ}(hp:p^7=1)(ZN:w1^7=1)(hq:q^7=1)(Qe:w2^7=1)(n1:w1≠1)(n2:w2≠1)(g2:∀x∈A 2,b1 x=b0 x*p)(g3:∀x∈A 3,b1 x=b0 x*(p*w1))(k2:∀x∈B 2,c1 x=c0 x*q)(k3:∀x∈B 3,c1 x=c0 x*(q*w2)):∃i j C,Wp le γ Set.univ i j C/\@Tor _ i j C ((w1-1)*(w2-1)):=by
 aesop(add norm-200(by
  classical
  have T1:=circle hr hm hγ sA uA eA XD QZ hp ZN n1 g2 g3
  have T2:=circle hr hm hγ sB uB eB Qc J0 hq Qe n2 k2 k3
  have Ua:∀x,C x⊆U1∩U2:=by
   have h1:∀x,x∈C 2∪C 3->x∈C 0:=fun x hx=>by
    rw[<-sC.2.1]at hx
    exact hx.1
   have h0:C 0⊆U1∩U2:=fun x hx=>sC.1 ▸ Or.inl hx
   intro x
   fin_cases x
   ·exact h0
   ·exact fun x hx=>sC.1 ▸ Or.inr hx
   ·exact fun x hx=>h0 (h1 x (Or.inl hx))
   ·exact fun x hx=>h0 (h1 x (Or.inr hx))
  have TC:∀x,Z5 (RT γ) (PS le (C x)) (w1-1):=fun x=>by
   have s:Split (C x) (CA x):=by
    refine⟨?_,?_,?_⟩
    ·rw[Xs,Xs,<-Set.inter_union_distrib_left,sA.1]
     exact Set.inter_eq_left.2 fun y hy=>(Ua x hy).1
    ·rw[Xs,Xs,Xs,Xs,<-Set.inter_inter_distrib_left,<-Set.inter_union_distrib_left,sA.2.1]
    ·rw[Xs,Xs]
     exact sA.2.2.mono Set.inter_subset_right Set.inter_subset_right
   refine circle hr hm hγ s (fun y=>?_) (RK x) (jd XD ?_) (jd QZ ?_) hp ZN n1 (fun y hy=>g2 y ?_) (fun y hy=>g3 y ?_)
   ·rw[Xs]
    exact Up.inter (uC x) (uA y)
   ·rw[Xs]
    exact Set.inter_subset_right
   ·rw[Xs]
    exact Set.inter_subset_right
   ·rw[Xs]at hy
    exact hy.2
   ·rw[Xs]at hy
    exact hy.2
  have Pw:w1-1≠0:=sub_ne_zero.2 n1
  have T0:Z5 (RT γ) (PS le (∅:Set (Fin N))) 1:=Z5.empty fun c hc=>by
   obtain⟨x,hx⟩:=hc.2
   exact hc.1.1 x hx
  have T23:=mv hr hm hγ rfl sC.2.2.inter_eq (uC 2) (uC 3) (TC 2) (TC 3) T0
  rw[<-sC.2.1]at T23
  have T12:=mv hr hm hγ sC.1 rfl (uC 0) (uC 1) (TC 0) (TC 1) T23
  have TU:=mv hr hm hγ hU rfl RI RJ T1 T2 T12
  obtain⟨h1,h2⟩:=TU
  refine⟨_,_,(RT γ).cx _ h1,⟨fun _=>rfl,?_⟩,?_⟩
  ·ext s t
   show (inc s.1 t.1:ℂ)*gh γ t.1 s.1=_
   rw[gh,dif_pos ⟨t.2.2,s.2.2⟩]
   rfl
  ·have e:(w2-1)*((w1-1)/((w1-1)*((w1-1)/((w1-1)*((w1-1)/1)))))=(w1-1)*(w2-1):=by field_simp
   rw[e]at h2
   exact h2))
end assembly
end OMA.Z0.PG2
namespace OMA.Z0.PH2
open OMA.Z0.Cm OMA.S_mo_291250 OMA.Z0.PG2 OMA.Z0.PH1
open scoped ComplexConjugate Matrix
section Prim
open Finset
variable {N:ℕ} {G:Type*} [AddCommGroup G]
def bd:Matrix (Finset (Fin N)) (Finset (Fin N)) ℤ:=fun s t=>inc s t
lemma je (y:Fin N):bd *ᵥ Pi.single {y} 1=Pi.single ∅ 1:=by
 aesop(add norm-200(by
  rw[Matrix.mulVec_single_one]
  funext s
  show inc s {y}=_
  rw[inc,sum_singleton,erase_singleton,filter_singleton,if_neg (lt_irrefl y),card_empty,pow_zero,Pi.single_apply]))
lemma RL {x y:Fin N}(h:x<y):bd *ᵥ Pi.single {x,y} 1=Pi.single {y} 1-Pi.single {x} 1:=by
 aesop(add norm-200(by
  rw[Matrix.mulVec_single_one]
  funext s
  show inc s {x,y}=_
  rw[inc,sum_pair h.ne,filter_insert,filter_singleton,if_neg (lt_irrefl x),if_neg h.not_gt,filter_insert,filter_singleton,if_pos h,if_neg (lt_irrefl y),erase_insert (by simpa using h.ne),pair_comm,erase_insert (by simpa using h.ne'),Pi.sub_apply,Pi.single_apply,Pi.single_apply]
  split_ifs <;> rfl))
def ed (n:Fin N->Fin N->G)(t:Finset (Fin N)):G:=
 if t.card=2 then ∑x∈t,∑y∈t,if x<y then n x y else 0 else 0
lemma jf (n:Fin N->Fin N->G){x y:Fin N}(h:x<y):ed n {x,y}=n x y:=by
 aesop(add norm-200(by
  rw[ed,if_pos (card_pair h.ne),sum_pair h.ne,sum_pair h.ne,sum_pair h.ne,if_neg (lt_irrefl x),if_pos h,if_neg h.not_gt,if_neg (lt_irrefl y),zero_add,add_zero,add_zero]))
lemma alt3 (a b:G):(-1:ℤ)^0•a+(-1:ℤ)^1•(b+a)+(-1:ℤ)^2•b=0:=by
 aesop(add norm-200(by
  rw[pow_zero,one_smul,pow_one,neg_one_smul,neg_one_sq,one_smul]
  abel))
lemma RM {le:Fin N->Fin N->Prop}(hm:∀x y,le x y->x<=y){n:Fin N->Fin N->G}(hn:∀x y z,le x y->le y z->n x y+n y z=n x z){S:Set (Fin N)}{u:Finset (Fin N)}(hu:Ch le S u):∑t,inc t u•ed n t=0:=by
 aesop(add norm-200(by
  have h0:∑t,inc t u•ed n t=∑v∈u,((-1:ℤ)^(u.filter (·<v)).card)•ed n (u.erase v):=by
   simp only[inc,sum_smul]
   rw[sum_comm]
   refine sum_congr rfl fun v _=>?_
   simp only[ite_smul,zero_smul,sum_ite_eq',mem_univ,if_true]
  rw[h0]
  by_cases h3:u.card=3
  ·obtain⟨φ,rfl⟩:∃φ:Fin 3 ↪o Fin N,u=univ.map φ.toEmbedding:=⟨_,(map_orderEmbOfFin_univ u h3).symm⟩
   have L:∀i j,i<j->le (φ i) (φ j):=fun i j h=>
    (hu.2 _ (mem_map_of_mem _ (mem_univ i)) _ (mem_map_of_mem _ (mem_univ j))).resolve_right fun k=>(φ.strictMono h).not_ge (hm _ _ k)
   have C:∀i,((univ.map φ.toEmbedding).filter (·<φ i)).card=(i:ℕ):=fun i=>by
    rw[filter_map,card_map]
    refine(congrArg card (filter_congr (q:=(·< i)) fun j _=>φ.lt_iff_lt)).trans ?_
    revert i
    decide
   have E:∀i j k:Fin 3,j<k->univ.erase i={j,k}->ed n ((univ.map φ.toEmbedding).erase (φ i))=n (φ j) (φ k):=fun i j k h h'=>by
    rw[<-jf n (φ.strictMono h)]
    congr 1
    refine(map_erase φ.toEmbedding _ i).symm.trans ?_
    rw[h',map_insert,map_singleton]
    rfl
   rw[sum_map,Fin.sum_univ_three]
   simp only[RelEmbedding.coe_toEmbedding,C]
   rw[E 0 1 2 (by decide) (by decide),E 1 0 2 (by decide) (by decide),E 2 0 1 (by decide) (by decide),<-hn _ _ _ (L 0 1 (by decide)) (L 1 2 (by decide))]
   exact alt3 _ _
  ·refine sum_eq_zero fun v hv=>?_
   have:=card_pos.2 ⟨v,hv⟩
   rw[ed,if_neg (by rw[card_erase_of_mem hv]; omega),smul_zero]))
lemma swap {α:Type*}[Fintype α](A:Matrix α α ℤ)(u:α->ℤ)(g:α->G)(h:∀v,u v=0\/∑t,A t v•g t=0):∑t,(A *ᵥ u) t•g t=0:=by
 aesop(add norm-200(by
  simp only[Matrix.mulVec,dotProduct,sum_smul,mul_smul]
  rw[sum_comm]
  refine sum_eq_zero fun v _=>?_
  simp only[smul_comm _ (u v),<-smul_sum]
  rcases h v with h | h
  ·rw[h,zero_smul]
  ·rw[h,smul_zero]))
lemma RN {le:Fin N->Fin N->Prop}(hr:∀x,le x x)(hm:∀x y,le x y->x<=y){n:Fin N->Fin N->G}(hn:∀x y z,le x y->le y z->n x y+n y z=n x z){S:Set (Fin N)}(hS:S.Nonempty)(XU:XL (Ch le S)):∃b:Fin N->G,∀x∈S,∀y∈S,le x y->n x y+b x=b y:=by
 aesop(add norm-200(by
  classical
  obtain⟨x0,h0⟩:=hS
  have cp:∀x∈S,∀y∈S,le x y->Ch le S {x,y}:=fun x hx y hy h=>by
   refine⟨fun z hz=>?_,fun z hz w hw=>?_⟩ <;> simp only[mem_insert,mem_singleton]at *
   ·rcases hz with rfl | rfl <;> assumption
   ·rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
    exacts [Or.inl (hr _),Or.inl h,Or.inr h,Or.inl (hr _)]
  have sg:∀{t:Finset (Fin N)},Ch le S t->∀s,¬Ch le S s->(Pi.single t 1:Finset (Fin N)->ℤ) s=0:=fun ht s hs=>
   Pi.single_eq_of_ne (fun h=>hs (by rwa [h])) _
  have c1:∀y∈S,Ch le S {y}:=fun y hy=>by
   have:=cp y hy y hy (hr y)
   rwa [Finset.pair_eq_singleton]at this
  have key:∀y∈S,∃f:Finset (Fin N)->ℤ,(∀ s,¬Ch le S s->f s=0)/\bd *ᵥ f=Pi.single {y} 1-Pi.single {x0} 1:=fun y hy=>by
   obtain⟨f,h,h'⟩:=XU (Pi.single {y} 1-Pi.single {x0} 1) (fun s hs=>by rw[Pi.sub_apply,sg (c1 y hy) s hs,sg (c1 x0 h0) s hs,sub_zero]) (congrFun (show bd *ᵥ _=0 by rw[Matrix.mulVec_sub,je,je,sub_self]))
   exact⟨f,h,funext h'⟩
  choose! f hf hf' using key
  let D:=Fintype.linearCombination ℤ (ed n)
  refine⟨fun y=>D (f y),fun x hx y hy Zc=>?_⟩
  rcases (hm x y Zc).eq_or_lt with rfl | Zf
  ·rw[add_eq_left.1 (hn x x x Zc Zc),zero_add]
  ·obtain⟨u,hu,Ut⟩:=XU (f x+Pi.single {x,y} 1-f y) (fun s hs=>by
    rw[Pi.sub_apply,Pi.add_apply,hf x hx s hs,hf y hy s hs,sg (cp x hx y hy Zc) s hs,add_zero,sub_zero]) (congrFun (show bd *ᵥ _=0 by rw[Matrix.mulVec_sub,Matrix.mulVec_add,hf' x hx,hf' y hy,RL Zf]; abel))
   have h1:D (f x+Pi.single {x,y} 1-f y)=0:=by
    rw[<-funext Ut,Fintype.linearCombination_apply]
    exact swap bd u _ fun v=>(em (Ch le S v)).symm.imp (hu v) (RM hm hn)
   rw[map_sub,map_add,Fintype.linearCombination_apply_single,one_smul,jf n Zf,sub_eq_zero,add_comm]at h1
   exact h1))
lemma prim {le:Fin N->Fin N->Prop}(hr:∀x,le x x)(hm:∀x y,le x y->x<=y){γ:Fin N->Fin N->ℂ}(hγ:Loc le γ){S:Set (Fin N)}(hS:S.Nonempty)(XU:XL (Ch le S)):∃b,Zh le γ S b:=by
 aesop(add norm-200(by
  classical
  have h7:∀x y,le x y->γ x y^7=1:=fun x y h=>hγ.root x y (Or.inl h)
  obtain⟨b,hb⟩:=RN (G:=Additive (rootsOfUnity 7 ℂ)) hr hm (n:=fun x y=>if h:γ x y^7=1 then Additive.ofMul (rootsOfUnity.mkOfPowEq (γ x y) h)else 0) (by
   intro x y z Zc WY
   have X9:γ x z^7=1:=by rw[<-hγ.mul x y z Zc WY,mul_pow,h7 _ _ Zc,h7 _ _ WY,one_mul]
   rw[dif_pos (h7 _ _ Zc),dif_pos (h7 _ _ WY),dif_pos X9,<-ofMul_mul]
   congr 1
   ext
   simp[hγ.mul x y z Zc WY]) hS XU
  let v:Additive (rootsOfUnity 7 ℂ)->ℂ:=fun g=>((g.toMul:ℂˣ):ℂ)
  refine⟨fun x=>v (b x),fun x _=>?_,fun x hx y hy Zc=>?_⟩
  ·show v (b x)^7=1
   rw[<-Units.val_pow_eq_pow_val,(mem_rootsOfUnity 7 _).1 (b x).toMul.2,Units.val_one]
  ·have h:=hb x hx y hy Zc
   rw[dif_pos (h7 _ _ Zc)]at h
   show _*v (b x)=v (b y)
   rw[<-h]
   rfl))
end Prim
open Complex
lemma ne0 {w:ℂ}(h:w^7=1):w≠0:=by
 rintro rfl
 norm_num at h
lemma tmono {V:Type*}{le:V->V->Prop}{γ:V->V->ℂ}{S T:Set V}{b:V->ℂ}(h:Zh le γ S b)(hT:T⊆S):Zh le γ T b:=⟨fun x hx=>h.1 x (hT hx),fun x hx y hy=>h.2 x (hT hx) y (hT hy)⟩
lemma glue {V:Type*}{le:V->V->Prop}{γ:V->V->ℂ}{S T:Set V}{b c:V->ℂ}{r:ℂ}(uS:Up le S)(uT:Up le T)(hb:Zh le γ S b)(hc:Zh le γ T c)(hr:r^7=1)(h:∀x∈S,x∈T->c x=b x*r):∃β,Zh le γ (S∪T) β:=by
 aesop(add norm-200(by
  classical
  let β:V->ℂ:=fun x=>if x∈S then b x else c x/r
  have A:∀x∈S,β x=b x:=fun x h=>if_pos h
  have B:∀x∈T,β x=c x/r:=fun x k=>by
   by_cases k':x∈S
   ·rw[A x k',h x k' k,mul_div_cancel_right₀ _ (ne0 hr)]
   ·exact if_neg k'
  refine⟨β,fun x hx=>?_,fun x hx y _ k=>?_⟩ <;> rcases hx with hx | hx
  ·rw[A x hx,hb.1 x hx]
  ·rw[B x hx,div_pow,hr,hc.1 x hx,div_one]
  ·rw[A x hx,A y (uS x y k hx),hb.2 x hx y (uS x y k hx) k]
  ·rw[B x hx,B y (uT x y k hx),<-mul_div_assoc,hc.2 x hx y (uT x y k hx) k]))
section Model
variable {n N:ℕ} {M:Set (Space n)} {le:Fin N->Fin N->Prop} {cel:Fin N->Set (Space n)} {ι:Type} {A:ι->Set (Space n)} {I:ι->Set (Fin N)} (F:K3 M le cel A I) {x:Fin N} {j:ι}
include F
lemma Zn {z:Space n}(hz:z∈cel x)(j:ι):x∈I j↔z∈A j:=by
 aesop(add norm-200(by
  rw[F.adapted j]
  simp only[Set.mem_iUnion]
  refine⟨fun h=>⟨x,h,hz⟩,?_⟩
  rintro⟨y,hy,h⟩
  by_cases Zc:x=y
  ·rwa [Zc]
  ·exact absurd h (Set.disjoint_left.1 (F.disj x y Zc) hz)))
lemma jg (hj:IsOpen (A j)):Up le (I j):=by
 aesop(add norm-200(by
  intro x y Zc hx
  obtain⟨z,hz⟩:=F.nonempty x
  obtain⟨z',h1,h2⟩:=mem_closure_iff.1 (F.adj x y Zc hz) _ hj ((Zn F hz j).1 hx)
  exact(Zn F h2 j).2 h1))
lemma Yi {z:Space n}(hz:z∈M):∃x,z∈cel x:=by
 rw[<-F.cover]at hz
 simpa using hz
lemma ratio {γ:Fin N->Fin N->ℂ}(hγ:Loc le γ)(hj:IsPreconnected (A j)){b c:Fin N->ℂ}(hb:Zh le γ (I j) b)(hc:Zh le γ (I j) c):∃r,r^7=1/\∀x∈I j,c x=b x*r:=by
 aesop(add norm-200(by
  rcases (I j).eq_empty_or_nonempty with h | ⟨x0,h0⟩
  ·exact⟨1,by simp,by simp[h]⟩
  ·refine⟨c x0/b x0,by rw[div_pow,hc.1 x0 h0,hb.1 x0 h0,div_one],fun x hx=>?_⟩
   have:=F.path j hj (fun x=>c x/b x) (fun x hx y hy Zc=>by
    show c x/b x=c y/b y
    have g0:=ne0 (hγ.root x y (Or.inl Zc))
    rw[<-hb.2 x hx y hy Zc,<-hc.2 x hx y hy Zc,mul_div_mul_left _ _ g0]) x hx x0 h0
   rw[<-this,mul_div_cancel₀ _ (ne0 (hb.1 x hx))]))
end Model
def pnt (a b c:ℂ):Space (3*6):=fun k=>
 match (idx 6).symm k with
 | Sum.inl i=>![a.re,a.im,b.re,b.im,c.re,c.im] i
 | _=>0
lemma Tb (a b c:ℂ):pr 6 (pnt a b c)=![a.re,a.im,b.re,b.im,c.re,c.im]:=by
 funext i
 simp[pr,pnt]
lemma XN (a b c:ℂ):ca (pr 6 (pnt a b c))=a:=by rw[Tb]; rfl
lemma JB (a b c:ℂ):cb (pr 6 (pnt a b c))=b:=by rw[Tb]; rfl
lemma WZ (a b c:ℂ):cc (pr 6 (pnt a b c))=c:=by rw[Tb]; rfl
variable {z:ℂ} {e:ℕ} {x:Space 6}
lemma J1 (he:e≠0)(h:0<lam e x):ca x≠0/\cb x≠0/\cc x≠0:=by
 aesop(add norm-200(by
  have h0:cc x^7*conj (ca x)^e*cb x≠0:=fun h'=>by rw[lam,h']at h; exact lt_irrefl _ h
  have h1:=left_ne_zero_of_mul h0
  refine⟨fun k=>right_ne_zero_of_mul h1 ?_,right_ne_zero_of_mul h0,fun k=>left_ne_zero_of_mul h1 ?_⟩
  ·rw[k,map_zero,zero_pow he]
  ·rw[k,zero_pow (by decide)]))
lemma rl {a b:ℝ}(hb:0<=b)(h:0<a-4*b):0<a:=(mul_nonneg zero_le_four hb).trans_lt (sub_pos.1 h)
lemma rl2 {a b:ℝ}(hb:0<=b)(h:0<a-4*b)(h':0<b-4*a):False:=
 have k:(1:ℝ)<=4:=by norm_num
 lt_asymm ((le_mul_of_one_le_left hb k).trans_lt (sub_pos.1 h)) ((le_mul_of_one_le_left (rl hb h).le k).trans_lt (sub_pos.1 h'))
lemma Wy (he:e≠0)(h:x∈Wn e):ca x≠0:=h.elim (fun h=>(J1 he h).1) fun h=>normSq_pos.1 (rl (normSq_nonneg _) h)
lemma Wz (he:e≠0)(h:x∈Wo e):cb x≠0:=h.elim (fun h=>(J1 he h).2.1) fun h=>normSq_pos.1 (rl (normSq_nonneg _) h)
lemma Yj (h1:x∈Wn e)(h2:x∈Wo e):0<lam e x:=h1.elim id fun g=>h2.elim id fun g'=>(rl2 (normSq_nonneg _) g g').elim
lemma jh {a:ℂ}(h:a≠0):0<nga (pr 6 (pnt a 0 0)):=by
 aesop(add norm-200(by
  rw[nga,XN,JB,map_zero,mul_zero,sub_zero]
  exact normSq_pos.2 h))
lemma RO {a:ℂ}(h:a≠0):0<ngb (pr 6 (pnt 0 a 0)):=by
 aesop(add norm-200(by
  rw[ngb,XN,JB,map_zero,mul_zero,sub_zero]
  exact normSq_pos.2 h))
lemma ji (h:z≠0):z∈sl 0\/z∈sl 1:=by
 aesop(add norm-200(by
  rcases eq_or_ne z.im 0 with h0 | h0
  ·exact(lt_or_gt_of_ne fun hr:z.re=0=>h (ext hr h0)).symm.imp Or.inl Or.inl
  ·exact Or.inl (Or.inr h0)))
lemma RP:z∈sl 0/\z∈sl 1↔z∈sl 2\/z∈sl 3:=by
 aesop(add norm-200(by
  show (0<z.re\/z.im≠0)/\(z.re<0\/z.im≠0)↔0<z.im\/z.im<0
  refine⟨fun ⟨h1,h2⟩=>(lt_or_gt_of_ne fun h0=>?_).symm,fun h=>?_⟩
  ·exact lt_asymm (h1.resolve_right fun k=>k h0) (h2.resolve_right fun k=>k h0)
  ·have:z.im≠0:=h.elim ne_of_gt ne_of_lt
   exact⟨Or.inr this,Or.inr this⟩))
lemma sl0:∀y:Fin 4,(0:ℂ)∉sl y
 | 0,h | 1,h=>h.elim (lt_irrefl (0:ℝ)) fun h=>h rfl
 | 2,h | 3,h=>lt_irrefl (0:ℝ) h
lemma J5:∀y:Fin 4,(0:ℂ)∉hp y
 | 0,h | 1,h | 2,h | 3,h=>lt_irrefl (0:ℝ) h
lemma Yk (y:Fin 4)(h:z∈sl y):z≠0:=fun k=>sl0 y (k ▸ h)
lemma hp_ne (y:Fin 4)(h:z∈hp y):z≠0:=fun k=>J5 y (k ▸ h)
lemma jj (e:ℕ){a c:ℂ}(ha:a≠0)(hc:c≠0):0<lam e (pr 6 (pnt a (a^e*conj c^7) c)):=by
 aesop(add norm-200(by
  have h:a^e*conj c^7=conj (c^7*conj a^e):=by rw[map_mul,map_pow,map_pow,conj_conj,mul_comm]
  rw[lam,XN,JB,WZ,h,mul_conj,ofReal_re,normSq_pos]
  exact mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ ((map_ne_zero _).2 ha))))
lemma jk (e:ℕ){a:ℂ}(ha:a≠0):0<lam e (pr 6 (pnt a (a^e) 1)):=by
 aesop(add norm-200(by
  have:=jj e ha one_ne_zero
  rwa [map_one,one_pow,mul_one]at this))
def Q:Pc->Prop
 | .a _ | .b _ | .ca _ _=>True
 | _=>False
lemma jl (he:e=1\/e=2):∀{p},Q p->ContractibleSpace (pc e p)
 | .a _,_ | .b _,_ | .ca _ _,_=>Ra e he _ nofun nofun nofun nofun
def Qo:Pc->Prop
 | .arc _=>False
 | _=>True
lemma jm (e:ℕ):∀{p},Qo p->IsOpen (pc e p)
 | .u1,_ | .u2,_ | .a _,_ | .b _,_ | .c _,_ | .ca _ _,_=>qJ e _ nofun
lemma qo:∀{p},Q p->Qo p
 | .a _,_ | .b _,_ | .ca _ _,_=>trivial
lemma prec (he:e=1\/e=2){p:Pc}(h:Q p):IsPreconnected (pc e p):=by
 aesop(add norm-200(by
  have:=jl he h
  exact isPreconnected_iff_preconnectedSpace.2 inferInstance))
lemma WC {p p' q q' r0 r1 r2 r3:ℂ}(h:r2≠0)(c1:1*r1*1=r0*1)(c2:p*r2*1=r1*q)(c3:p'*r2*1=r3*q')(c4:1*r3*1=r0*1):p'*q^1=p*q'^1:=by
 aesop(add norm-200(by
  rw[mul_one,one_mul,mul_one]at c1 c4
  rw[mul_one]at c2 c3
  refine mul_right_cancel₀ h ?_
  rw[pow_one,pow_one,mul_right_comm,c3,c4,mul_right_comm p,c2,c1,mul_right_comm]))
lemma Ux {p p' q q' r0 r1 r2 r3:ℂ}(h:r2≠0)(c1:1*r1*1=r0*q)(c2:p*r2*q'=r1*1)(c3:p'*r2*q=r3*1)(c4:1*r3*1=r0*q'):p'*q^2=p*q'^2:=by
 aesop(add norm-200(by
  rw[mul_one,one_mul]at c1 c4
  rw[mul_one]at c2 c3
  refine mul_right_cancel₀ h ?_
  rw[pow_two,pow_two,<-mul_assoc,<-mul_assoc,mul_right_comm _ q r2,mul_right_comm p' q r2,c3,c4,mul_right_comm _ q' r2,mul_right_comm p q' r2,c2,c1,mul_right_comm]))
lemma V0 (a:ℂ):(a^2).im=2*(a.re*a.im):=by rw[pow_two,mul_im,mul_comm a.im,<-two_mul]
lemma sq0 {a:ℂ}(h:a.re≠0):a^2∈sl 0:=by
 aesop(add norm-200(by
  by_cases h':a.im=0
  ·refine Or.inl ?_
   rw[pow_two,mul_re,h',mul_zero,sub_zero]
   exact mul_self_pos.2 h
  ·exact Or.inr (by rw[V0]; exact mul_ne_zero two_ne_zero (mul_ne_zero h h'))))
lemma sq1 {a:ℂ}(h:a.im≠0):a^2∈sl 1:=by
 aesop(add norm-200(by
  by_cases h':a.re=0
  ·refine Or.inl ?_
   rw[pow_two,mul_re,h',mul_zero,zero_sub]
   exact neg_neg_of_pos (mul_self_pos.2 h)
  ·exact Or.inr (by rw[V0]; exact mul_ne_zero two_ne_zero (mul_ne_zero h' h))))
lemma sq2 {a:ℂ}(h:0<a.re*a.im):a^2∈sl 2:=by
 show 0<(a^2).im
 rw[V0]; exact mul_pos two_pos h
lemma sq3 {a:ℂ}(h:a.re*a.im<0):a^2∈sl 3:=by
 aesop(add norm-200(by
  show (a^2).im<0
  rw[V0]; exact mul_neg_of_pos_of_neg two_pos h))
lemma RQ {w:ℂ}(h:w^7=1)(h':w^2=1):w=1:=by
 aesop(add norm-200(by
  rwa [show 7=2*3+1 from rfl,pow_succ,pow_mul,h',one_pow,one_mul]at h))
section Side
variable {e N:ℕ} {le:Fin N->Fin N->Prop} {cel:Fin N->Set (Space (3*6))} {I:Pc->Set (Fin N)} (he:e=1\/e=2) (F:K3 (Qy e) le cel (pc e) I) {γ:Fin N->Fin N->ℂ} (hγ:Loc le γ) {b b' c c':Fin N->ℂ}
include F
lemma m12 {x:Fin N}{z:Space (3*6)}(hz:z∈cel x):x∈I .u1∩I .u2↔0<lam e (pr 6 z):=⟨fun h=>Yj ((Zn F hz _).1 h.1) ((Zn F hz _).1 h.2),fun h=>⟨(Zn F hz _).2 (Or.inl h),(Zn F hz _).2 (Or.inl h)⟩⟩
lemma cov (x:Fin N):x∈I .u1\/x∈I .u2:=by
 aesop(add norm-200(by
  obtain⟨z,hz⟩:=F.nonempty x
  have hM:z∈⋃x,cel x:=Set.mem_iUnion.2 ⟨x,hz⟩
  rw[F.cover]at hM
  rw[Zn F hz,Zn F hz]
  rcases hM with h | h | h
  exacts [Or.inl (Or.inl h),Or.inl (Or.inr h),Or.inr (Or.inr h)]))
lemma Tc {U:Set (Space 6)}{S:Set (Fin N)}(f:Space 6->ℂ)(p:Fin 4->Pc)(hS:∀x z,z∈cel x->(x∈S↔pr 6 z∈U))(hp:∀y z,z∈pc6 e (p y)↔z∈U/\f z∈sl y)(h0:∀x∈U,f x≠0):Split S fun y=>I (p y):=by
 aesop(add norm-200(by
  choose z hz using F.nonempty
  have h:∀y x,x∈I (p y)↔x∈S/\f (pr 6 (z x))∈sl y:=fun y x=>by rw[Zn F (hz x),hS x _ (hz x)]; exact hp y _
  refine⟨Set.ext fun x=>⟨fun k=>k.elim (fun k=>((h _ _).1 k).1) fun k=>((h _ _).1 k).1,fun hx=>(ji (h0 _ ((hS x _ (hz x)).1 hx))).imp (fun k=>(h _ _).2 ⟨hx,k⟩) fun k=>(h _ _).2 ⟨hx,k⟩⟩,Set.ext fun x=>?_,Set.disjoint_left.2 fun x a b=>
   lt_asymm (a:=(0:ℝ)) ((h _ _).1 a).2 ((h _ _).1 b).2⟩
  rw[Set.mem_inter_iff,Set.mem_union,h,h,h,h,<-and_or_left,<-RP]
  exact⟨fun k=>⟨k.1.1,k.1.2,k.2.2⟩,fun k=>⟨⟨k.1,k.2.1⟩,k.1,k.2.2⟩⟩))
lemma jn (h0:e≠0):Split (I .u1) fun y=>I (.a y):=Tc F ca .a (fun _ _ h=>Zn F h .u1) (fun _ _=>Iff.rfl) fun _=>Wy h0
lemma jo (h0:e≠0):Split (I .u2) fun y=>I (.b y):=Tc F cb .b (fun _ _ h=>Zn F h .u2) (fun _ _=>Iff.rfl) fun _=>Wz h0
include hγ in
lemma J2 (i y y':Fin 4)(hb:Zh le γ (I (.a y)) b)(hc:Zh le γ (I (.b y')) c)(h1:∀a∈hp i,a∈sl y)(h2:∀a∈hp i,a^e∈sl y'):∃k:ℂ,k≠0/\∀a∈hp i,∀x,pnt a (a^e) 1∈cel x->c x=b x*k:=by
 aesop(add norm-200(by
  have S:∀x∈I (.arc i),x∈I (.a y)/\x∈I (.b y'):=fun x hx=>by
   obtain⟨z,hz⟩:=F.nonempty x
   obtain⟨g1,g2,g3⟩:=(Zn F hz _).1 hx
   have l:=jk e (hp_ne i g3)
   rw[lam,XN,JB,WZ,<-g1,<-g2]at l
   exact⟨(Zn F hz _).2 ⟨Or.inl l,h1 _ g3⟩,(Zn F hz _).2 ⟨Or.inl l,by rw[g2]; exact h2 _ g3⟩⟩
  obtain⟨k,hk,h⟩:=ratio F hγ (Re e i) (tmono hb fun x h=>(S x h).1) (tmono hc fun x h=>(S x h).2)
  refine⟨k,ne0 hk,fun a ha x hx=>h x ((Zn F hx _).2 ⟨WZ _ _ _,?_,?_⟩)⟩
  ·rw[XN,JB]
  ·rwa [XN]))
lemma corner {k l s t t':ℂ}{i j:Fin 4}(hi:∀a∈hp i,∀x,pnt a (a^e) 1∈cel x->c x=b x*k)(hj:∀a∈hp j,∀x,pnt a (a^e) 1∈cel x->c' x=b' x*l)(a:ℂ)(ai:a∈hp i)(aj:a∈hp j)(h:∀x,(∀ y,a∈sl y->x∈I (.a y))->(∀ y,a^e∈sl y->x∈I (.b y))->b x≠0/\b' x=b x*s/\c' x*t'=c x*t):s*l*t'=k*t:=by
 aesop(add norm-200(by
  have l1:=jk e (hp_ne i ai)
  obtain⟨x,hx⟩:=Yi F (z:=pnt a (a^e) 1) (Or.inl l1)
  obtain⟨h0,h1,h2⟩:=h x (fun y hy=>(Zn F hx _).2 ⟨Or.inl l1,by rwa [XN]⟩) fun y hy=>(Zn F hx _).2 ⟨Or.inl l1,by rwa [JB]⟩
  rw[hi a ai x hx,hj a aj x hx,h1]at h2
  exact mul_left_cancel₀ h0 (by rw[<-mul_assoc,<-mul_assoc,h2,mul_assoc])))
include he hγ in
lemma RR {b0 b1 c0 c1:Fin N->ℂ}(XD:Zh le γ (I (.a 0)) b0)(QZ:Zh le γ (I (.a 1)) b1)(Qc:Zh le γ (I (.b 0)) c0)(J0:Zh le γ (I (.b 1)) c1){p p' q q':ℂ}(h2:∀x∈I (.a 2),b1 x=b0 x*p)(h3:∀x∈I (.a 3),b1 x=b0 x*p')(k2:∀x∈I (.b 2),c1 x=c0 x*q)(k3:∀x∈I (.b 3),c1 x=c0 x*q'):p'*q^e=p*q'^e:=by
 aesop(add norm-200(by
  have o:(0:ℝ)<1:=one_pos
  have m:(-1:ℝ)<0:=neg_one_lt_zero
  have n0:∀x∈I (.a 0),b0 x≠0:=fun x hx=>ne0 (XD.1 x hx)
  have i0:∀a∈hp 0,a∈sl 0:=fun a h=>Or.inl h
  have i1:∀a∈hp 1,a∈sl 0:=fun a h=>Or.inr (ne_of_gt h)
  have i2:∀a∈hp 2,a∈sl 1:=fun a h=>Or.inl h
  have i3:∀a∈hp 3,a∈sl 0:=fun a h=>Or.inr (ne_of_lt h)
  have u:∀z:ℂ,z=z*1:=fun z=>(mul_one z).symm
  have v:∀{a b:ℂ},a=b->a*1=b:=(mul_one _).trans
  rcases he with rfl | rfl
  ·have P:∀{a:ℂ} {y},a∈sl y->a^1∈sl y:=fun h=>by rwa [pow_one]
   obtain⟨r0,-,e0⟩:=J2 F hγ 0 0 0 XD Qc i0 fun a h=>P (i0 a h)
   obtain⟨r1,-,e1⟩:=J2 F hγ 1 0 0 XD Qc i1 fun a h=>P (i1 a h)
   obtain⟨r2,z,e2⟩:=J2 F hγ 2 1 1 QZ J0 i2 fun a h=>P (i2 a h)
   obtain⟨r3,-,e3⟩:=J2 F hγ 3 0 0 XD Qc i3 fun a h=>P (i3 a h)
   exact WC z (corner F e0 e1 ⟨1,1⟩ o o fun x A B=>⟨n0 x (A 0 (Or.inl o)),u _,rfl⟩) (corner F e1 e2 ⟨-1,1⟩ o m fun x A B=>⟨n0 x (A 0 (i1 _ o)),h2 x (A 2 o),v (k2 x (B 2 (P (y:=2) o)))⟩) (corner F e3 e2 ⟨-1,-1⟩ m m fun x A B=>⟨n0 x (A 0 (i3 _ m)),h3 x (A 3 m),v (k3 x (B 3 (P (y:=3) m)))⟩) (corner F e0 e3 ⟨1,-1⟩ o m fun x A B=>⟨n0 x (A 0 (Or.inl o)),u _,rfl⟩)
  ·obtain⟨r0,-,e0⟩:=J2 F hγ 0 0 0 XD Qc i0 fun a h=>sq0 (ne_of_gt h)
   obtain⟨r1,-,e1⟩:=J2 F hγ 1 0 1 XD J0 i1 fun a h=>sq1 (ne_of_gt h)
   obtain⟨r2,z,e2⟩:=J2 F hγ 2 1 0 QZ Qc i2 fun a h=>sq0 (ne_of_lt h)
   obtain⟨r3,-,e3⟩:=J2 F hγ 3 0 1 XD J0 i3 fun a h=>sq1 (ne_of_lt h)
   exact Ux z (corner F e0 e1 ⟨1,1⟩ o o fun x A B=>⟨n0 x (A 0 (Or.inl o)),u _,v (k2 x (B 2 (sq2 (mul_pos o o))))⟩) (corner F e1 e2 ⟨-1,1⟩ o m fun x A B=>⟨n0 x (A 0 (i1 _ o)),h2 x (A 2 o),(v (k3 x (B 3 (sq3 (mul_neg_of_neg_of_pos m o))))).symm⟩) (corner F e3 e2 ⟨-1,-1⟩ m m fun x A B=>⟨n0 x (A 0 (i3 _ m)),h3 x (A 3 m),(v (k2 x (B 2 (sq2 (mul_pos_of_neg_of_neg m m))))).symm⟩) (corner F e0 e3 ⟨1,-1⟩ o m fun x A B=>⟨n0 x (A 0 (Or.inl o)),u _,v (k3 x (B 3 (sq3 (mul_neg_of_pos_of_neg o m))))⟩)))
include he hγ in
lemma rat {S T:Set (Fin N)}(j:Pc)(hj:Q j)(h:I j⊆S∩T)(hb:Zh le γ S b)(hc:Zh le γ T c):∃r:ℂ,r^7=1/\∀x∈I j,c x=b x*r:=ratio F hγ (prec he hj) (tmono hb fun _ k=>(h k).1) (tmono hc fun _ k=>(h k).2)
lemma ups (j:Pc)(h:Qo j):Up le (I j):=jg F (jm e h)
include he in
lemma exa {j:Pc}(h:Q j):XL (Ch le (I j)):=F.ts _ (jm e (qo h)) (jl he h)
include he hγ in
lemma half {U:Set (Fin N)}(j:Fin 4->Pc)(h:∀y,Q (j y))(s:Split U fun y=>I (j y))(n:∀y,Complex.I∈sl y->(I (j y)).Nonempty):∃b c p q,Zh le γ (I (j 0)) b/\Zh le γ (I (j 1)) c/\p^7=1/\q^7=1/\(∀ x∈I (j 2),c x=b x*p)/\(∀ x∈I (j 3),c x=b x*q)/\(q=p->∃β,Zh le γ U β):=by
 aesop(add norm-200(by
  have P:=fun y k=>prim F.refl F.mono hγ (n y k) (exa he F (h y))
  obtain⟨b,tb⟩:=P 0 (Or.inr one_ne_zero)
  obtain⟨c,tc⟩:=P 1 (Or.inr one_ne_zero)
  obtain⟨p,hp,h2⟩:=rat he F hγ _ (h 2) (fun _ h=>s.2.1.symm.subset (Or.inl h)) tb tc
  obtain⟨q,hq,h3⟩:=rat he F hγ _ (h 3) (fun _ h=>s.2.1.symm.subset (Or.inr h)) tb tc
  refine⟨b,c,p,q,tb,tc,hp,hq,h2,h3,fun k=>?_⟩
  rw[k]at h3
  rw[<-s.1]
  exact glue (ups F _ (qo (h 0))) (ups F _ (qo (h 1))) tb tc hp fun x h h'=>(s.2.1.subset ⟨h,h'⟩).elim (h2 x) (h3 x)))
include he hγ in
lemma side (hn:¬∃b,Zh le γ Set.univ b):∃w:ℂ,w^7=1/\w≠1/\∃(i:Fintype (Cel le Set.univ)) (j:DecidableEq (Cel le Set.univ)) (C:Cx (Cel le Set.univ)),Wp le γ Set.univ i j C/\Tor C ((w^e-1)*(w-1)):=by
 aesop(add norm-200(by
  have Zm:e≠0:=by rcases he with rfl | rfl; exacts [one_ne_zero,two_ne_zero]
  choose z hz using F.nonempty
  have mI:∀x j,x∈I j↔pr 6 (z x)∈pc6 e j:=fun x j=>Zn F (hz x) j
  have eU:I .u1∪I .u2=Set.univ:=Set.eq_univ_of_forall (cov F)
  have sA:=jn F Zm
  have sB:=jo F Zm
  have sC:Split (I .u1∩I .u2) (fun y=>I (.c y)):=Tc F (U:={x | 0<lam e x}) cc .c (fun _ _ h=>m12 F h) (fun _ _=>Iff.rfl) fun _ h=>(J1 Zm h).2.2
  have Xs:∀x y,I (.ca x y)=I (.c x)∩I (.a y):=fun x y=>Set.ext fun t=>by
   rw[Set.mem_inter_iff,mI,mI,mI]
   exact⟨fun h=>⟨⟨h.1,h.2.1⟩,⟨Or.inl h.1,h.2.2⟩⟩,fun h=>⟨h.1.1,h.1.2,h.2.2⟩⟩
  obtain⟨b0,b1,p,p',XD,QZ,hp,KG,h2,h3,gA⟩:=half he F hγ .a (fun _=>trivial) sA fun y ha=>by
   have h:=jh I_ne_zero
   obtain⟨x,hx⟩:=Yi F (Or.inr (Or.inl h))
   exact⟨x,(Zn F hx _).2 ⟨Or.inr h,by rwa [XN]⟩⟩
  obtain⟨c0,c1,q,q',Qc,J0,hq,KH,k2,k3,gB⟩:=half he F hγ .b (fun _=>trivial) sB fun y ha=>by
   have h:=RO I_ne_zero
   obtain⟨x,hx⟩:=Yi F (Or.inr (Or.inr h))
   exact⟨x,(Zn F hx _).2 ⟨Or.inr h,by rwa [JB]⟩⟩
  have p0:=ne0 hp
  have q0:=ne0 hq
  have hw:p'/p=(q'/q)^e:=by
   rw[div_pow,div_eq_div_iff p0 (pow_ne_zero _ q0),RR he F hγ XD QZ Qc J0 h2 h3 k2 k3,mul_comm]
  have Qe:(q'/q)^7=1:=by rw[div_pow,hq,KH,div_one]
  have n2:q'/q≠1:=by
   intro h1
   refine hn ?_
   rw[h1,one_pow,div_eq_one_iff_eq p0]at hw
   rw[div_eq_one_iff_eq q0]at h1
   obtain⟨β,hβ⟩:=gA hw
   obtain⟨δ,hδ⟩:=gB h1
   have l0:=jj e I_ne_zero I_ne_zero
   obtain⟨x0,ZY⟩:=Yi F (Or.inl l0)
   have m0:=(m12 F ZY).2 l0
   have w:∀{v:ℂ},v≠0->∃x:Fin 4,Complex.I∈sl x/\v∈sl x:=fun hv=>
    (ji hv).elim (fun g=>⟨0,Or.inr one_ne_zero,g⟩) fun g=>⟨1,Or.inr one_ne_zero,g⟩
   obtain⟨b,hb⟩:=glue (ups F .u1 trivial) (ups F .u2 trivial) hβ hδ (r:=δ x0/β x0) (by rw[div_pow,hδ.1 x0 m0.2,hβ.1 x0 m0.1,div_one]) fun t h h'=>by
    have g:=(m12 F (hz t)).1 ⟨h,h'⟩
    obtain⟨x,hx,Zj⟩:=w (J1 Zm g).2.2
    obtain⟨y,hy,Z3⟩:=w (J1 Zm g).1
    obtain⟨r,-,hr⟩:=rat he F hγ (.ca x y) trivial (fun t h=>(m12 F (hz t)).2 ((mI _ _).1 h).1) hβ hδ
    rw[hr t ((mI _ _).2 ⟨g,Zj,Z3⟩),hr x0 ((Zn F ZY _).2 ⟨l0,by rwa [WZ],by rwa [XN]⟩),mul_div_cancel_left₀ _ (ne0 (hβ.1 x0 m0.1))]
   rw[eU]at hb
   exact⟨b,hb⟩
  have n1:p'/p≠1:=by
   rw[hw]
   rcases he with rfl | rfl
   ·rwa [pow_one]
   ·exact fun h=>n2 (RQ Qe h)
  refine⟨q'/q,Qe,n2,?_⟩
  rw[<-hw]
  exact RH F.refl F.mono hγ eU (ups F _ trivial) (ups F _ trivial) (fun y=>ups F (.a y) trivial) (fun y=>ups F (.b y) trivial) (fun y=>ups F (.c y) trivial) sA sB sC Xs (fun _=>exa he F trivial) (fun _=>exa he F trivial) (fun _ _=>exa he F trivial) XD QZ Qc J0 hp (by rw[div_pow,hp,KG,div_one]) hq Qe n1 n2 h2 (fun x hx=>by rw[mul_div_cancel₀ _ p0]; exact h3 x hx) k2 (fun x hx=>by rw[mul_div_cancel₀ _ q0]; exact k3 x hx)))
end Side
def rt (z:ℂ):ℂ:=z^(((7:ℕ):ℂ)⁻¹)
lemma rt7 (z:ℂ):rt z^7=z:=cpow_nat_inv_pow z (by norm_num)
def rh (y:Fin 4)(z:ℂ):ℂ:=if y=0 then rt z else -rt (-z)
lemma rh7 (y:Fin 4)(z:ℂ):rh y z^7=z:=by
 aesop(add norm-200(by
  unfold rh
  split_ifs
  ·exact rt7 z
  ·rw[Odd.neg_pow (by decide),rt7,neg_neg]))
lemma V1 {w z:ℂ}(h:w^7=z)(h':z≠0):w≠0:=fun k=>
 h' (by rw[<-h,k,zero_pow (by decide)])
lemma V2 (y:Fin 4){z:ℂ}(h:z≠0):rh y z≠0:=V1 (rh7 y z) h
lemma Td {z:ℂ}(h:z∈slitPlane):ContinuousAt rt z:=continuousAt_cpow_const h
lemma RS {z:ℂ}:∀y:Fin 4,y≠0->z∈sl y->z∈sl 1
 | 0,k,_=>absurd rfl k
 | 1,_,h=>h
 | 2,_,h=>Or.inr (ne_of_gt h)
 | 3,_,h=>Or.inr (ne_of_lt h)
lemma jp {y:Fin 4}{z:ℂ}(h:z∈sl y):ContinuousAt (rh y) z:=by
 aesop(add norm-200(by
  by_cases k:y=0
  ·rw[show rh y=rt from funext fun _=>if_pos k]
   subst k
   exact Td (mem_slitPlane_iff.2 h)
  ·rw[show rh y=fun w=>-rt (-w)from funext fun _=>if_neg k]
   refine(ContinuousAt.comp (f:=fun w:ℂ=>-w) (Td (mem_slitPlane_iff.2 ?_)) continuous_neg.continuousAt).neg
   exact(RS y k h).imp (fun h=>neg_pos.2 h) fun h=>neg_ne_zero.2 h))
lemma Jz (i j:Fin 6):Continuous fun z:Space (3*6)=>(⟨pr 6 z i,pr 6 z j⟩:ℂ):=Continuous.comp (f:=fun z:Space (3*6)=>(pr 6 z i,pr 6 z j)) equivRealProdCLM.symm.continuous ((continuous_apply _).prodMk (continuous_apply _))
lemma Te:Continuous fun z=>ca (pr 6 z):=Jz 0 1
lemma Tf:Continuous fun z=>cb (pr 6 z):=Jz 2 3
lemma Tg:Continuous fun z=>cc (pr 6 z):=Jz 4 5
def qu (z:Space (3*6)):ℂ:=ca (pr 6 z)*conj (cb (pr 6 z))/cc (pr 6 z)^7
variable {i j:Pc} {y:Fin 4} {z:Space (3*6)}
lemma RU {w v:ℂ}(h:0<(w*v).re):0<(conj v/w).re:=by
 aesop(add norm-200(by
  have:(conj v*conj w).re=(w*v).re:=by rw[<-map_mul,conj_re,mul_comm]
  rw[div_eq_mul_inv,inv_def,<-mul_assoc,re_mul_ofReal,this]
  exact mul_pos h (inv_pos.2 (normSq_pos.2 fun k=>by rw[k,zero_mul]at h; exact lt_irrefl _ h))))
lemma jq (h:0<lam 1 (pr 6 z)):qu z∈slitPlane:=by
 aesop(add norm-200(by
  have h1:0<(cc (pr 6 z)^7*(conj (ca (pr 6 z))*cb (pr 6 z))).re:=by rwa [lam,pow_one,mul_assoc]at h
  have:=RU h1
  rw[map_mul,conj_conj]at this
  exact mem_slitPlane_iff.2 (Or.inl this)))
open Classical in
def gg (z:Space (3*6)):ℂ:=
 if 0<lam 1 (pr 6 z)then cc (pr 6 z)*rt (qu z)else 1
def ell:Pc->Space (3*6)->ℂ
 | .a y,z=>rh y (ca (pr 6 z))
 | .b y,z=>gg z/conj (rh y (cb (pr 6 z)))
 | _,_=>1
def Good (i:Pc):Prop:=∃y,i= .a y\/i= .b y
lemma jr (z:Space (3*6)):gg z≠0:=by
 aesop(add norm-200(by
  unfold gg
  split_ifs with h
  ·exact mul_ne_zero (J1 one_ne_zero h).2.2 (V1 (rt7 _) (slitPlane_ne_zero (jq h)))
  ·exact one_ne_zero))
lemma Th (hi:Good i)(hz:z∈pc 1 i):ell i z≠0:=by
 aesop(add norm-200(by
  obtain⟨y,rfl | rfl⟩:=hi
  ·exact V2 y (Yk y hz.2)
  ·exact div_ne_zero (jr z) ((map_ne_zero _).2 (V2 y (Yk y hz.2)))))
lemma V4 (y:Fin 4)(z:Space (3*6)):ell (.b y) z^7=gg z^7/conj (cb (pr 6 z)):=by
 aesop(add norm-200(by
  show (gg z/conj (rh y (cb (pr 6 z))))^7=_
  rw[div_pow,<-map_pow,rh7]))
lemma quo {a b c r:ℂ}(hb:b≠0)(hc:c≠0)(h:r^7=a*b/c^7):(c*r)^7/b=a:=by
 aesop(add norm-200(by
  rw[mul_pow,h,mul_div_cancel₀ _ (pow_ne_zero 7 hc),mul_div_cancel_right₀ _ hb]))
lemma gg7 (h:0<lam 1 (pr 6 z)):gg z^7/conj (cb (pr 6 z))=ca (pr 6 z):=by
 aesop(add norm-200(by
  have:=J1 one_ne_zero h
  rw[gg,if_pos h]
  exact quo ((map_ne_zero _).2 this.2.1) this.2.2 (rt7 _)))
lemma Ti (hi:Good i)(hj:Good j)(h1:z∈pc 1 i)(h2:z∈pc 1 j):(ell j z/ell i z)^7=1:=by
 aesop(add norm-200(by
  have h:ell i z^7=ell j z^7:=by
   obtain⟨y,rfl | rfl⟩:=hi <;> obtain⟨y',rfl | rfl⟩:=hj
   ·exact(rh7 _ _).trans (rh7 _ _).symm
   ·exact(rh7 _ _).trans (by rw[V4,gg7 (Yj h1.1 h2.1)])
   ·exact Eq.trans (by rw[V4,gg7 (Yj h2.1 h1.1)]) (rh7 _ _).symm
   ·rw[V4,V4]
  rw[div_pow,h,div_self (pow_ne_zero _ (Th hj h2))]))
lemma V5 (h:z∈pc 1 (.a y)):ContinuousAt (ell (.a y)) z:=ContinuousAt.comp (g:=rh y) (f:=fun z=>ca (pr 6 z)) (jp h.2) Te.continuousAt
lemma Tj (h:z∈pc 1 (.b y)):ContinuousAt (fun z=>conj (rh y (cb (pr 6 z)))) z:=continuous_conj.continuousAt.comp (ContinuousAt.comp (g:=rh y) (f:=fun z=>cb (pr 6 z)) (jp h.2) Tf.continuousAt)
lemma js (h:z∈pc 1 (.b y))(hl:0<lam 1 (pr 6 z)):ContinuousAt (ell (.b y)) z:=by
 aesop(add norm-200(by
  have h1:ContinuousAt qu z:=by
   unfold qu
   refine ContinuousAt.div ?_ (Tg.pow 7).continuousAt (pow_ne_zero _ (J1 one_ne_zero hl).2.2)
   exact(Te.mul (continuous_conj.comp Tf)).continuousAt
  have h2:ContinuousAt gg z:=by
   refine ContinuousAt.congr (f:=fun z=>cc (pr 6 z)*rt (qu z)) (Tg.continuousAt.mul (ContinuousAt.comp (Td (jq hl)) h1)) ?_
   have k:Continuous fun z:Space (3*6)=>lam 1 (pr 6 z):=continuous_re.comp (((Tg.pow 7).mul ((continuous_conj.comp Te).pow 1)).mul Tf)
   filter_upwards [k.continuousAt.eventually (lt_mem_nhds hl)]with w hw
   rw[gg,if_pos hw]
  exact h2.div (Tj h) ((map_ne_zero _).2 (V2 y (Yk y h.2)))))
lemma RV (hi:Good i)(hj:Good j):ContinuousOn (fun z=>ell j z/ell i z) (pc 1 i∩pc 1 j):=by
 aesop(add norm-200(by
  intro z hz
  obtain⟨h1,h2⟩:=hz
  have n1:=Th hi h1
  obtain⟨y,rfl | rfl⟩:=hi <;> obtain⟨y',rfl | rfl⟩:=hj
  ·exact((V5 h2).div (V5 h1) n1).continuousWithinAt
  ·exact((js h2 (Yj h1.1 h2.1)).div (V5 h1) n1).continuousWithinAt
  ·exact((V5 h2).div (js h1 (Yj h2.1 h1.1)) n1).continuousWithinAt
  ·have h:∀w,ell (.b y') w/ell (.b y) w=conj (rh y (cb (pr 6 w)))/conj (rh y' (cb (pr 6 w))):=fun w=>by
    show gg w/_/(gg w/_)=_
    rw[div_div_div_cancel_left' _ _ (jr w)]
   simp only[h]
   exact((Tj h1).div (Tj h2) ((map_ne_zero _).2 (V2 y' (Yk y' h2.2)))).continuousWithinAt))
lemma ang {a p:ℝ}(hp:0<p)(h: |a| <=p): |a*7⁻¹| <p/2:=by
 aesop(add norm-200(by
  have k:(7⁻¹:ℝ)<2⁻¹:=by norm_num
  have k':(0:ℝ)<7⁻¹:=inv_pos.2 (by norm_num)
  rw[abs_mul,abs_of_pos k',div_eq_mul_inv]
  exact(mul_le_mul_of_nonneg_right h k'.le).trans_lt (mul_lt_mul_of_pos_left k hp)))
lemma jt {z:ℂ}(h:z≠0):0<(rt z).re:=by
 aesop(add norm-200(by
  have e:(((7:ℕ):ℂ)⁻¹)=((7⁻¹:ℝ):ℂ):=by rw[ofReal_inv,ofReal_ofNat,Nat.cast_ofNat]
  rw[rt,e,cpow_ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 h) _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 (ang Real.pi_pos (abs_arg_le_pi z))))))
lemma RW:-rt (-Complex.I)/rt Complex.I≠-rt Complex.I/rt (-Complex.I):=fun h=>by
 have h0:=I_ne_zero
 have h1:=jt h0
 have h2:=neg_ne_zero.2 h0
 rw[div_eq_div_iff (V1 (rt7 _) h0) (V1 (rt7 _) h2),neg_mul,neg_mul,neg_inj]at h
 rcases mul_self_eq_mul_self_iff.1 h with h | h
 ·have h7:=congrArg (·^7) h
  simp only[rt7]at h7
  exact h0 (neg_eq_self.1 h7)
 ·have:=jt h2
  rw[h,neg_re]at this
  exact lt_asymm (neg_pos.1 this) h1
lemma tri {u v w r s:ℂ}(hu:u≠0)(hv:v≠0)(hw:w≠0)(h:w/u*r=w/v*s):v/u*r=s:=by
 aesop(add norm-200(by
  rw[div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_div_iff hu hv,mul_assoc,mul_assoc]at h
  rw[div_mul_eq_mul_div,div_eq_iff hu,mul_comm]
  exact mul_left_cancel₀ hw h))
lemma RX {N:ℕ}{le:Fin N->Fin N->Prop}{cel:Fin N->Set (Space (3*6))}{I:Pc->Set (Fin N)}(F:K3 (Qy 1) le cel (pc 1) I):∃γ,Loc le γ/\¬∃b,Zh le γ Set.univ b:=by
 aesop(add norm-200(by
  choose z hz using F.nonempty
  have go:∀{i},Good i->IsOpen (pc 1 i):=by rintro i ⟨y,rfl | rfl⟩ <;> exact qJ 1 _ nofun
  have upi:∀{j x y},Good j->le x y->x∈I j->y∈I j:=fun hj h hx=>
   jg F (go hj) _ _ h hx
  have lc:∀{i j},Good i->Good j->∀{x y},le x y->x∈I i->x∈I j->∀{u v},u∈cel x->v∈cel y->ell j u/ell i u=ell j v/ell i v:=by
   intro i j hi hj x y Zc h1 h2 u v hu hv
   have hT:IsPreconnected (insert u (cel y)):=(F.conn y).subset_closure (Set.subset_insert _ _) (Set.insert_subset (F.adj x y Zc hu) subset_closure)
   have Kv:{w:ℂ | w^7=1}.Finite:=(Polynomial.nthRootsFinset 7 (1:ℂ)).finite_toSet.subset fun w hw=>
    Finset.mem_coe.2 ((Polynomial.mem_nthRootsFinset (by norm_num) _).2 hw)
   have ZI:insert u (cel y)⊆pc 1 i∩pc 1 j:=Set.insert_subset ⟨(Zn F hu _).1 h1,(Zn F hu _).1 h2⟩ fun w hw=>
    ⟨(Zn F hw _).1 (upi hi Zc h1),(Zn F hw _).1 (upi hj Zc h2)⟩
   exact hT.constant_of_mapsTo Kv.isDiscrete ((RV hi hj).mono ZI) (fun w hw=>Ti hi hj (ZI hw).1 (ZI hw).2) (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hv)
  have hi:∀x,∃i,Good i/\x∈I i:=fun x=>by
   rcases cov F x with h | h
   ·rcases (jn F one_ne_zero).1.symm.subset h with h | h
    exacts [⟨.a 0,⟨0,Or.inl rfl⟩,h⟩,⟨.a 1,⟨1,Or.inl rfl⟩,h⟩]
   ·rcases (jo F one_ne_zero).1.symm.subset h with h | h
    exacts [⟨.b 0,⟨0,Or.inr rfl⟩,h⟩,⟨.b 1,⟨1,Or.inr rfl⟩,h⟩]
  choose i gi hi using hi
  have en:∀{j x},Good j->x∈I j->ell j (z x)≠0:=fun hj hx=>
   Th hj ((Zn F (hz _) _).1 hx)
  let γ:Fin N->Fin N->ℂ:=fun x y=>ell (i y) (z (max x y))/ell (i x) (z (max x y))
  have hγ:∀x y,le x y->γ x y=ell (i y) (z y)/ell (i x) (z y):=fun x y h=>by
   show _/_=_
   rw[max_eq_right (F.mono x y h)]
  have hs:∀x y,γ x y=(γ y x)⁻¹:=fun x y=>by
   show _/_=(_/_)⁻¹
   rw[inv_div,max_comm]
  have g7:∀x y,le x y->γ x y^7=1:=fun x y h=>by
   rw[hγ x y h]
   exact Ti (gi x) (gi y) ((Zn F (hz y) _).1 (upi (gi x) h (hi x))) ((Zn F (hz y) _).1 (hi y))
  have L:Loc le γ:=by
   refine⟨fun x y h=>h.elim (g7 x y) fun h=>by rw[hs,inv_pow,g7 _ _ h,inv_one],fun x y t h1 h2=>?_,fun x y h=>by rw[hs,inv_mul_cancel₀ (ne0 (g7 x y h))]⟩
   rw[hγ _ _ h1,hγ _ _ h2,hγ _ _ (F.trans _ _ _ h1 h2),lc (gi x) (gi y) h2 (upi (gi x) h1 (hi x)) (hi y) (hz y) (hz t),mul_comm,div_mul_div_cancel₀ (en (gi y) (upi (gi y) h2 (hi y)))]
  refine⟨γ,L,?_⟩
  rintro⟨b,hb⟩
  have ga:∀y,Good (.a y):=fun y=>⟨y,Or.inl rfl⟩
  have tr:∀y,∃r:ℂ,r≠0/\∀x∈I (.a y),b x=ell (i x) (z x)/ell (.a y) (z x)*r:=by
   intro y
   have T:Zh le γ (I (.a y)) (fun x=>ell (i x) (z x)/ell (.a y) (z x)):=by
    refine⟨fun x hx=>Ti (ga y) (gi x) ((Zn F (hz x) _).1 hx) ((Zn F (hz x) _).1 (hi x)),fun x hx t ht h=>?_⟩
    rw[hγ _ _ h]
    show ell (i t) (z t)/ell (i x) (z t)*(ell (i x) (z x)/ell (.a y) (z x))=_
    rw[lc (ga y) (gi x) h hx (hi x) (hz x) (hz t),div_mul_div_cancel₀ (en (gi x) (upi (gi x) h (hi x)))]
   obtain⟨r,hr,h⟩:=ratio F L (prec (p:=.a y) (Or.inl rfl) trivial) T (tmono hb (Set.subset_univ _))
   exact⟨r,ne0 hr,h⟩
  obtain⟨r0,RZ,h0⟩:=tr 0
  obtain⟨r1,-,h1⟩:=tr 1
  have key:∀a:ℂ,a∈sl 0->a∈sl 1->rh 1 a/rh 0 a*r0=r1:=by
   intro a a0 a1
   have h:=jh (Yk 0 a0)
   obtain⟨x,hx⟩:=Yi F (z:=pnt a 0 0) (Or.inr (Or.inl h))
   have m0:x∈I (.a 0):=(Zn F hx _).2 ⟨Or.inr h,by rwa [XN]⟩
   have m1:x∈I (.a 1):=(Zn F hx _).2 ⟨Or.inr h,by rwa [XN]⟩
   have e1:=lc (ga 0) (ga 1) (F.refl x) m0 m1 (hz x) hx
   have e2:ell (.a 1) (pnt a 0 0)/ell (.a 0) (pnt a 0 0)=rh 1 a/rh 0 a:=by simp only[ell,XN]
   rw[<-e2,<-e1]
   exact tri (en (ga 0) m0) (en (ga 1) m1) (en (gi x) (hi x)) ((h0 x m0).symm.trans (h1 x m1))
  have k1:=key Complex.I (Or.inr one_ne_zero) (Or.inr one_ne_zero)
  have k2:=key (-Complex.I) (Or.inr (neg_ne_zero.2 one_ne_zero)) (Or.inr (neg_ne_zero.2 one_ne_zero))
  have k3:=mul_right_cancel₀ RZ (k1.trans k2.symm)
  simp only[rh,neg_neg,if_true,if_neg (show ¬(1:Fin 4)=0 by decide)]at k3
  exact RW k3))
end OMA.Z0.PH2
namespace OMA.Z0.PJ
lemma P1:OMA.Z0.SA.YH:=OMA.Z0.SA.uk
end OMA.Z0.PJ
namespace OMA.Z0.Torsion
open Matrix
lemma ju {z:ℂ}(hz:IsPrimitiveRoot z 7):(starRingEnd ℂ) z=z^6:=by
 aesop(add norm-200(by
  have h7:z^7=1:=hz.pow_eq_one
  have hn:‖z‖=1:=hz.norm'_eq_one (by norm_num)
  have h0:z≠0:=hz.ne_zero (by norm_num)
  rw[<-Complex.inv_eq_conj hn]
  field_simp
  linear_combination -h7))
lemma P2 {z:ℂ}(hz:IsPrimitiveRoot z 7):1+z+z^2+z^3+z^4+z^5+z^6=0:=by
 aesop(add norm-200(by
  have h:=hz.geom_sum_eq_zero (by norm_num)
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]at h
  exact h))
lemma pow_eq_pow_mod {z:ℂ}(hz:IsPrimitiveRoot z 7)(n:ℕ):z^n=z^(n%7):=by
 aesop(add norm-200(by
  conv_lhs=>rw[<-Nat.div_add_mod n 7,pow_add,pow_mul,hz.pow_eq_one,one_pow,one_mul]))
lemma P3 {z s w:ℂ}(hz:IsPrimitiveRoot z 7)(hs:s=1\/s=-1)(k:ℕ)(h:w=s*z^k):w*(starRingEnd ℂ) w=1:=by
 aesop(add norm-200(by
  have hk:z^k*(z^6)^k=1:=by rw[<-mul_pow,<-pow_succ',hz.pow_eq_one,one_pow]
  subst h
  rcases hs with rfl | rfl <;> simp only[map_mul,map_pow,map_one,map_neg,ju hz] <;> linear_combination hk))
lemma P4 {z:ℂ}(hz:IsPrimitiveRoot z 7){a:ℕ}(ha:¬7∣a)(k:ℕ){s:ℂ}(hs:s=1\/s=-1):(z-1)^2≠s*z^k*(z^a-1)*(z^(4*a)-1):=by
 aesop(add norm-200(by
  intro hE
  have hΦ:=P2 hz
  have ZD:=pow_eq_pow_mod hz
  have hu:=P3 hz hs k rfl
  have hC:=congrArg (starRingEnd ℂ) hE
  rw[mul_assoc,map_mul]at hC
  simp only[map_sub,map_mul,map_pow,map_one,ju hz,<-pow_mul]at hC hu
  have hN:(z-1)^2*(z^6-1)^2=(z^a-1)*(z^(4*a)-1)*(z^(6*a)-1)*(z^(24*a)-1):=by
   rw[show 24*a=6*(4*a)by ring]
   rw[hE,hC]
   linear_combination ((z^a-1)*(z^(4*a)-1)*(z^(6*a)-1)*(z^(6*(4*a))-1))*hu
  have hr:a%7=1\/a%7=2\/a%7=3\/a%7=4\/a%7=5\/a%7=6:=by omega
  rcases hr with h | h | h | h | h | h
  ·rw[ZD a,ZD (4*a),ZD (6*a),ZD (24*a),h,
    show 4*a%7=4 by omega,show 6*a%7=6 by omega,
    show 24*a%7=3 by omega]at hN
   have:(0:ℂ)=1:=by
    linear_combination (-((1/7)*z^0+(1/7)*z^2+(2/7)*z^3+(2/7)*z^4+(1/7)*z^5))*hN-((1)*z^0+(-6/7)*z^1+(-2/7)*z^2+(1/7)*z^3+(1/7)*z^4+(-1/7)*z^5+(-2/7)*z^6+(5/7)*z^7+(1/7)*z^8+(-2/7)*z^9+(-2/7)*z^10+(1/7)*z^12)*hΦ
   exact zero_ne_one this
  ·rw[ZD a,ZD (4*a),ZD (6*a),ZD (24*a),h,
    show 4*a%7=1 by omega,show 6*a%7=5 by omega,
    show 24*a%7=6 by omega]at hN
   have:(0:ℂ)=1:=by
    linear_combination (-((-1/7)*z^0+(2/7)*z^2+(2/7)*z^3+(2/7)*z^4+(2/7)*z^5))*hN-((1)*z^0+(-8/7)*z^1+(3/7)*z^2+(-1/7)*z^3+(-3/7)*z^4+(3/7)*z^5+(-3/7)*z^6+(1)*z^7+(-4/7)*z^8+(2/7)*z^10+(-4/7)*z^11+(2/7)*z^12)*hΦ
   exact zero_ne_one this
  ·rw[ZD a,ZD (4*a),ZD (6*a),ZD (24*a),h,
    show 4*a%7=5 by omega,show 6*a%7=4 by omega,
    show 24*a%7=2 by omega]at hN
   have:(0:ℂ)=1:=by
    linear_combination (-((1/7)*z^0+(1/7)*z^3+(1/7)*z^4))*hN-((1)*z^0+(-5/7)*z^1+(-4/7)*z^2+(1/7)*z^3+(2/7)*z^4+(-1/7)*z^5+(3/7)*z^7+(1/7)*z^8+(-3/7)*z^9+(-2/7)*z^10+(2/7)*z^11)*hΦ
   exact zero_ne_one this
  ·rw[ZD a,ZD (4*a),ZD (6*a),ZD (24*a),h,
    show 4*a%7=2 by omega,show 6*a%7=3 by omega,
    show 24*a%7=5 by omega]at hN
   have:(0:ℂ)=1:=by
    linear_combination (-((1/7)*z^0+(1/7)*z^3+(1/7)*z^4))*hN-((1)*z^0+(-5/7)*z^1+(-4/7)*z^2+(1/7)*z^3+(2/7)*z^4+(-1/7)*z^5+(3/7)*z^7+(1/7)*z^8+(-3/7)*z^9+(-2/7)*z^10+(2/7)*z^11)*hΦ
   exact zero_ne_one this
  ·rw[ZD a,ZD (4*a),ZD (6*a),ZD (24*a),h,
    show 4*a%7=6 by omega,show 6*a%7=2 by omega,
    show 24*a%7=1 by omega]at hN
   have:(0:ℂ)=1:=by
    linear_combination (-((-1/7)*z^0+(2/7)*z^2+(2/7)*z^3+(2/7)*z^4+(2/7)*z^5))*hN-((1)*z^0+(-8/7)*z^1+(3/7)*z^2+(-1/7)*z^3+(-3/7)*z^4+(3/7)*z^5+(-3/7)*z^6+(1)*z^7+(-4/7)*z^8+(2/7)*z^10+(-4/7)*z^11+(2/7)*z^12)*hΦ
   exact zero_ne_one this
  ·rw[ZD a,ZD (4*a),ZD (6*a),ZD (24*a),h,
    show 4*a%7=3 by omega,show 6*a%7=1 by omega,
    show 24*a%7=4 by omega]at hN
   have:(0:ℂ)=1:=by
    linear_combination (-((1/7)*z^0+(1/7)*z^2+(2/7)*z^3+(2/7)*z^4+(1/7)*z^5))*hN-((1)*z^0+(-6/7)*z^1+(-2/7)*z^2+(1/7)*z^3+(1/7)*z^4+(-1/7)*z^5+(-2/7)*z^6+(5/7)*z^7+(1/7)*z^8+(-2/7)*z^9+(-2/7)*z^10+(1/7)*z^12)*hΦ
   exact zero_ne_one this))
end OMA.Z0.Torsion
namespace OMA.Z0.PZ
open OMA.Z0.Cm OMA.S_mo_291250
lemma prim {w:ℂ}(h:w^7=1)(h1:w≠1):IsPrimitiveRoot w 7:=IsPrimitiveRoot.of_map_of_injective (f:=MonoidHom.id ℂ) (by
 haveI:Fact (Nat.Prime 7):=⟨by norm_num⟩
 have:=orderOf_eq_prime h h1
 rw[<-this]
 exact IsPrimitiveRoot.orderOf w) Function.injective_id
lemma numeric {w v s r:ℂ}(hw:w^7=1)(ZN:w≠1)(hv:v^7=1)(Kw:v≠1)(hs:s=1\/s=-1)(hr:r^7=1)(h:(w^1-1)*(w-1)=s*r*((v^2-1)*(v-1))):False:=by
 aesop(add norm-200(by
  have hz:=prim hw ZN
  obtain⟨j,-,rfl⟩:=hz.eq_pow_of_pow_eq_one hv
  obtain⟨k,-,rfl⟩:=hz.eq_pow_of_pow_eq_one hr
  have ha:¬7∣2*j:=by
   intro hd
   have:7∣j:=by omega
   exact Kw ((hz.pow_eq_one_iff_dvd j).2 this)
  refine OMA.Z0.Torsion.P4 hz ha k hs ?_
  have h8:w^(4*(2*j))=w^j:=by rw[show 4*(2*j)=7*j+j by ring,pow_add,pow_mul,hw,one_pow,one_mul]
  rw[h8,show 2*j=j*2 by ring,pow_mul]
  linear_combination h))
lemma P5 {N:ℕ}{le:Fin N->Fin N->Prop}{γ:Fin N->Fin N->ℂ}{S:Set (Fin N)}{i j C C'}(h:Wp le γ S i j C)(h':Wp le γ S i j C'):C=C':=by
 aesop(add norm-200(by
  have h1:C.deg=C'.deg:=funext fun c=>(h.1 c).trans (h'.1 c).symm
  have h2:C.d=C'.d:=h.2.trans h'.2.symm
  cases C
  cases C'
  subst h1
  subst h2
  rfl))
end OMA.Z0.PZ
open OMA.Z0 OMA.Z0.Cm OMA.Z0.PA OMA.Z0.PB OMA.Z0.PC OMA.Z0.PD OMA.Z0.PE OMA.Z0.PH1 OMA.Z0.PH2 OMA.Z0.PZ OMA.S_mo_291250 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291250.main) := by
 aesop(add norm-200(by
  intro H
  obtain⟨h1,n1,s1⟩:=qV 1
  obtain⟨h2,n2,s2⟩:=qV 2
  have hS:SmoothDiffeomorphic (Qy 1) (Qy 2):=tx (qE 1) (qE 2) ⟨(xY 1 (Or.inl rfl)).some.trans ((tX S5 Sg).some.trans (xY 2 (Or.inr rfl)).some.symm)⟩
  have hN:=H (3*6) _ _ ⟨qG 1,qG 2,qH 1,qH 2⟩ hS
  rw[<-s1,<-s2]at hN
  obtain⟨N,le,cel,qA,I,J,F1,F2⟩:=SZ OMA.Z0.PJ.P1 n1 n2 hN (pc 1) (pc 2) (qK 1) (fun p=>s1 ▸ qM 1 (Or.inl rfl) p) (qK 2) (fun p=>s2 ▸ qM 2 (Or.inr rfl) p)
  rw[s1]at F1
  rw[s2]at F2
  obtain⟨γ,hγ,hn⟩:=RX F1
  obtain⟨w,hw,ZN,i,j,C,hC,ht⟩:=side (Or.inl rfl) F1 hγ hn
  obtain⟨v,hv,Kw,i',j',C',P6,Ze⟩:=side (Or.inr rfl) F2 hγ hn
  obtain rfl:i=i':=Subsingleton.elim _ _
  obtain rfl:j=j':=Subsingleton.elim _ _
  obtain rfl:=P5 hC P6
  obtain⟨s,r,hs,hr,he⟩:=OMA.Z0.PG1.Tor.unique ht Ze
  exact numeric hw ZN hv Kw hs hr he))
