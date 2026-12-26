import OMAReductions.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1_H1_R1
open Finset
open scoped Classical
open Arxiv.«2607.08366»
lemma z0 {N:ℕ} {A:Finset (ZMod N)} (u:(ZMod N)ˣ) (v:ZMod N)
 (hA:IsValidMod A):IsValidMod (A.image (fun x=>v+(u:ZMod N)*x)):=by
 let f:ZMod N→ ZMod N:=fun x=>v+(u:ZMod N)*x
 have c:Function.Injective f:=fun x y hxy=>by
  have h1:(u:ZMod N)*x=(u:ZMod N)*y:=add_left_cancel hxy;exact u.isUnit.mul_left_cancel h1
 intro m hm_card hm_sum b hb;have d:#(A.image f)=#A:=card_image_of_injective A c
 let m':ZMod N→ℕ:=fun x=>m (f x)
 have e: ∑ x∈A,m' x=#A:=by
  rw[← d,← hm_card,sum_image (fun x _ y _ h=>c h)]
 have g: ∑ x∈A,(m' x:ZMod N)*x= ∑ x∈A,x:=by
  have j: ∑ x∈A,(m' x:ZMod N)*f x= ∑ x∈A,f x:=by
   rw[← sum_image (f:=fun y=>(m y:ZMod N)*y) (fun x _ y _ h=>c h),
    ← sum_image (f:=fun y=>y) (fun x _ y _ h=>c h)]
   exact hm_sum
  have hL: ∑ x∈A,(m' x:ZMod N)*f x=
   (∑ x∈A,m' x:ℕ)*v+(u:ZMod N)* ∑ x∈A,(m' x:ZMod N)*x:=by
   calc ∑ x∈A,(m' x:ZMod N)*(v+(u:ZMod N)*x)
       = ∑ x∈A,((m' x:ZMod N)*v+(u:ZMod N)*((m' x:ZMod N)*x)):=by
           refine sum_congr rfl fun x _ => by ring
     _ = (∑ x∈A,(m' x:ZMod N)*v)+(∑ x∈A,(u:ZMod N)*((m' x:ZMod N)*x)):=
           sum_add_distrib
     _ = (∑ x∈A,m' x:ℕ)*v+(u:ZMod N)* ∑ x∈A,(m' x:ZMod N)*x:=by
           rw[← sum_mul,← mul_sum];push_cast;rfl
  have hR: ∑ x∈A,f x=(#A:ZMod N)*v+(u:ZMod N)* ∑ x∈A,x:=by
   calc ∑ x∈A,(v+(u:ZMod N)*x)
       =(∑ _x∈A,v)+ ∑ x∈A,(u:ZMod N)*x:=sum_add_distrib
     _ = (#A:ZMod N)*v+(u:ZMod N)* ∑ x∈A,x:=by
           rw[sum_const,nsmul_eq_mul,← mul_sum]
  rw[hL,hR,e] at j;exact u.isUnit.mul_left_cancel (add_left_cancel j)
 rcases mem_image.mp hb with ⟨a,ha,rfl⟩;exact hA m' e g a ha
lemma z1 {N:ℕ} {A S:Finset (ZMod N)} (hA:IsValidMod A)
 (hS:S⊆A) (m:ZMod N→ℕ)
 (hm_card: ∑ x∈A,m x=#S)
 (hm_sum: ∑ x∈A,(m x:ZMod N)*x= ∑ x∈S,x) :
 ∀ x∈A,m x=if x∈S then 1 else 0:=by
 classical
 let m':ZMod N→ℕ:=fun x=>m x+if x∈A\S then 1 else 0
 have h1: ∑ x∈A,(if x∈A\S then 1 else 0)=#(A\S):=by
  rw[Finset.sum_boole,Nat.cast_id];congr 1;ext x;simp only[mem_filter,and_iff_right_iff_imp];exact fun hx=>(mem_sdiff.mp hx).1
 have a: ∑ x∈A,m' x=#A:=by
  rw[show ∑ x∈A,m' x=(∑ x∈A,m x)+(∑ x∈A,if x∈A\S then 1 else 0) from
   sum_add_distrib,hm_card,h1,Finset.card_sdiff_of_subset hS]
  have:=card_le_card hS;omega
 have h2: ∑ x∈A,((if x∈A\S then 1 else 0:ℕ):ZMod N)*x= ∑ x∈A\S,x:=by
  calc ∑ x∈A,((if x∈A\S then 1 else 0:ℕ):ZMod N)*x
      = ∑ x∈A,if x∈A\S then x else 0:=sum_congr rfl fun x _ => by split_ifs <;> simp
    _ = ∑ x∈A.filter (·∈A\S),x:=(sum_filter _ _).symm
    _ = ∑ x∈A\S,x:=by
        congr 1;ext x;simp only[mem_filter,and_iff_right_iff_imp];exact fun hx=>(mem_sdiff.mp hx).1
 have b: ∑ x∈A,(m' x:ZMod N)*x= ∑ x∈A,x:=by
  calc ∑ x∈A,(m' x:ZMod N)*x
      =(∑ x∈A,(m x:ZMod N)*x)+
          ∑ x∈A,((if x∈A\S then 1 else 0:ℕ):ZMod N)*x:=by
          rw[← sum_add_distrib]
          refine sum_congr rfl fun x _ => by simp only[m'];push_cast;ring
    _ = ∑ x∈S,x+ ∑ x∈A\S,x:=by rw[hm_sum,h2]
    _ = ∑ x∈A\S,x+ ∑ x∈S,x:=add_comm _ _
    _ = ∑ x∈A,x:=Finset.sum_sdiff hS
 have c:=hA m' a b;intro x hx;have d:=c x hx;simp only[m'] at d;by_cases e:x∈S
 · have:x∉A\S:=fun h=>(mem_sdiff.mp h).2 e;simp only[this,ite_false,add_zero] at d;simpa[e] using d
 · have:x∈A\S:=mem_sdiff.mpr ⟨hx,e⟩;simp only[this,ite_true] at d;simp only[e,ite_false];omega
lemma z2 {N:ℕ} {A:Finset (ZMod N)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {a b c d:ZMod N} (ha:a∈A) (hb:b∈A) (hc:c∈A) (hd:d∈A)
 (hsum:a+b=c+d):(a=c∧b=d)∨(a=d∧b=c):=by
 classical
 by_cases s:a=b
 · subst s
   have e:c=d:=by
    by_contra hne
    let S:Finset (ZMod N):={c,d}
    have f:S⊆A:=by intro x hx;simp[S] at hx;rcases hx with rfl | rfl <;> assumption
    let m:ZMod N→ℕ:=fun x=>if x=a then 2 else 0
    have g: ∑ x∈A,m x=#S:=by
     simp[m,ha,S,Finset.card_pair hne]
    have h: ∑ x∈A,(m x:ZMod N)*x= ∑ x∈S,x:=by
     simp[m,ha,S,sum_pair hne,two_mul,hsum]
    have j:=z1 hA f m g h a ha;simp only[m,ite_true] at j;split_ifs at j <;> omega
   subst e
   have k:a=c:=hinj ha hc (by simpa[two_mul] using hsum)
   exact Or.inl ⟨k,k⟩
 · let S:Finset (ZMod N):={a,b}
   have f:S⊆A:=by intro x hx;simp[S] at hx;rcases hx with rfl | rfl <;> assumption
   let m:ZMod N→ℕ:=fun x=>(if x=c then 1 else 0)+(if x=d then 1 else 0)
   have g: ∑ x∈A,m x=#S:=by
    simp only[m,sum_add_distrib,Finset.sum_ite_eq',hc,hd,ite_true,S,
     Finset.card_pair s]
   have h: ∑ x∈A,(m x:ZMod N)*x= ∑ x∈S,x:=by
    simp only[m,Nat.cast_add,add_mul,sum_add_distrib]
    have l: ∑ x∈A,((if x=c then 1 else 0:ℕ):ZMod N)*x=c:=by simp[hc]
    have n: ∑ x∈A,((if x=d then 1 else 0:ℕ):ZMod N)*x=d:=by simp[hd]
    rw[l,n,sum_pair s,hsum]
   have j:=z1 hA f m g h;have o:=j c hc
   have p:c∈S:=by
    by_contra hnot
    simp only[m,hnot,ite_true,ite_false] at o;omega
   have q:=j d hd
   have r:d∈S:=by
    by_contra hnot
    simp only[m,hnot,ite_true,ite_false] at q;omega
   simp only[S,mem_insert,mem_singleton] at p r;rcases p with rfl | rfl <;> rcases r with rfl | rfl
   · simp only[m,ite_true,S,mem_insert,mem_singleton,true_or] at o;norm_num at o
   · exact Or.inl ⟨rfl,rfl⟩
   · exact Or.inr ⟨rfl,rfl⟩
   · simp only[m,ite_true,S,mem_insert,mem_singleton,or_true] at o;norm_num at o
abbrev SRow (α:Type*):=Finset α×Finset α
def z3 {α:Type*} [DecidableEq α] (R:Finset (SRow α)):Prop:=
 ∀ r∈R,∀ r' ∈R,r≠ r' →(r.1∩r'.2).Nonempty∧(r'.1∩r.2).Nonempty
def z4 {α:Type*} (r:SRow α):ℚ:=(1:ℚ) / (2:ℚ)^(#r.1+#r.2)
def z5 {α:Type*} (r:SRow α):ℚ:=(1:ℚ) / (Nat.choose (#r.1+#r.2) #r.1:ℚ)
def z6 (p q:ℕ):ℚ:=(Nat.choose (p+q) p:ℚ) / (2:ℚ)^(p+q)
lemma z7 {α:Type*} (r:SRow α) :
 z4 r=z6 #r.1 #r.2*z5 r:=by
 simp only[z4,z6,z5]
 have hc:(0:ℚ)<(Nat.choose (#r.1+#r.2) #r.1:ℚ):=by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
 field_simp[hc.ne']
lemma z8 {α:Type*} [DecidableEq α] {E S:Finset α} {R:Finset (SRow α)}
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z3 R) (hno:∀ r∈R,Disjoint r.2 S) :
 Set.InjOn (fun r:SRow α=>(r.1\S,r.2)) R∧
 (∀ s∈R.image (fun r=>(r.1\S,r.2)),s.1⊆E\S∧s.2⊆E\S∧Disjoint s.1 s.2)∧
 z3 (R.image (fun r=>(r.1\S,r.2))):=by
 refine ⟨?_,?_,?_⟩
 · intro r hr r' hr' heq
   by_contra hne
   have h1:r.1\S=r'.1\S:=(Prod.mk.inj heq).1;have h2:r.2=r'.2:=(Prod.mk.inj heq).2;have ⟨⟨x,hx⟩,_⟩:=hcr r hr r' hr' hne;rw[mem_inter] at hx;have a:x∉S:=disjoint_left.mp (hno r' hr') hx.2;have b:x∈r'.1:=(mem_sdiff.mp (h1 ▸ mem_sdiff.mpr ⟨hx.1,a⟩)).1;exact disjoint_left.mp (hsub r' hr').2.2 b (h2 ▸ hx.2)
 · intro s hs
   rcases mem_image.mp hs with ⟨r,hr,rfl⟩;refine ⟨Finset.sdiff_subset_sdiff (hsub r hr).1 Subset.rfl,?_,
    (hsub r hr).2.2.mono_left sdiff_subset⟩
   intro x hx;exact mem_sdiff.mpr ⟨(hsub r hr).2.1 hx,disjoint_left.mp (hno r hr) hx⟩
 · intro s hs s' hs' hne
   rcases mem_image.mp hs with ⟨r,hr,rfl⟩;rcases mem_image.mp hs' with ⟨r',hr',rfl⟩
   have c:r≠ r':=fun h=>hne (by subst h;rfl)
   have ⟨⟨x,hx⟩,⟨y,hy⟩⟩:=hcr r hr r' hr' c;rw[mem_inter] at hx hy;refine ⟨⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx.1,
    disjoint_left.mp (hno r' hr') hx.2⟩,hx.2⟩⟩,
    ⟨y,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hy.1,
     disjoint_left.mp (hno r hr) hy.2⟩,hy.2⟩⟩⟩
lemma z9 {α:Type*} [DecidableEq α] {E:Finset α} {R:Finset (SRow α)}
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z3 R) :
 (∀ s∈R.image Prod.swap,s.1⊆E∧s.2⊆E∧Disjoint s.1 s.2)∧
 z3 (R.image Prod.swap)∧
 ∑ s∈R.image Prod.swap,z4 s= ∑ r∈R,z4 r:=by
 refine ⟨?_,?_,?_⟩
 · intro s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact ⟨(hsub r hr).2.1,(hsub r hr).1,(hsub r hr).2.2.symm⟩
 · intro s hs s' hs' hne
   rcases mem_image.mp hs with ⟨r,hr,rfl⟩;rcases mem_image.mp hs' with ⟨r',hr',rfl⟩
   have ⟨h1,h2⟩:=hcr r hr r' hr' (fun h=>hne (by subst h;rfl))
   exact ⟨by simpa[inter_comm] using h2,by simpa[inter_comm] using h1⟩
 · rw[sum_image (fun x _ y _ h=>Prod.swap_injective h)];refine sum_congr rfl fun r _ => ?_;simp[z4,add_comm]
lemma za {α:Type*} [DecidableEq α] {E S:Finset α} {R:Finset (SRow α)}
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z3 R) (hno:∀ r∈R,Disjoint r.1 S) :
 Set.InjOn (fun r:SRow α=>(r.1,r.2\S)) R∧
 (∀ s∈R.image (fun r=>(r.1,r.2\S)),s.1⊆E\S∧s.2⊆E\S∧Disjoint s.1 s.2)∧
 z3 (R.image (fun r=>(r.1,r.2\S))):=by
 have ⟨hsub_f,hcr_f,_⟩:=z9 hsub hcr
 have a:∀ s∈R.image Prod.swap,Disjoint s.2 S:=fun s hs=>by
  rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact hno r hr
 have ⟨hinj_f,hsub_s,hcr_s⟩:=z8 hsub_f hcr_f a;refine ⟨?_,?_,?_⟩
 · intro r hr r' hr' heq;have h1:=hinj_f (Finset.mem_image_of_mem _ hr) (Finset.mem_image_of_mem _ hr')
    (by simpa[Prod.swap] using congrArg Prod.swap heq)
   exact Prod.swap_injective h1
 · intro s hs
   rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have hm:(r.2\S,r.1)∈(R.image Prod.swap).image (fun p=>(p.1\S,p.2)):=
    mem_image.mpr ⟨r.swap,Finset.mem_image_of_mem _ hr,rfl⟩
   have b:=hsub_s _ hm;exact ⟨b.2.1,b.1,b.2.2.symm⟩
 · intro s hs s' hs' hne
   rcases mem_image.mp hs with ⟨r,hr,rfl⟩;rcases mem_image.mp hs' with ⟨r',hr',rfl⟩;have hm:(r.2\S,r.1)∈(R.image Prod.swap).image (fun p=>(p.1\S,p.2)):=
    mem_image.mpr ⟨r.swap,Finset.mem_image_of_mem _ hr,rfl⟩
   have c:(r'.2\S,r'.1)∈(R.image Prod.swap).image (fun p=>(p.1\S,p.2)):=
    mem_image.mpr ⟨r'.swap,Finset.mem_image_of_mem _ hr',rfl⟩
   have d:(r.2\S,r.1)≠(r'.2\S,r'.1):=fun h=>
    hne (by simpa[Prod.swap] using congrArg Prod.swap h)
   have ⟨h1,h2⟩:=hcr_s _ hm _ c d
   exact ⟨by simpa[inter_comm] using h2,by simpa[inter_comm] using h1⟩
def dom {M:ℕ} (A:Finset (ZMod M)) (c:ZMod M):Finset (ZMod M):=
 A.filter fun x=>2*x - c∈A
def zb {M:ℕ} (A:Finset (ZMod M)) (c:ZMod M):Finset (ZMod M):=
 (dom A c).image fun x=>2*x - c
lemma zc {M:ℕ} {A:Finset (ZMod M)} (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (c:ZMod M):#(zb A c)=#(dom A c):=by
 refine card_image_of_injOn fun x hx y hy he=>?_;have a:x∈A:=(mem_filter.mp hx).1;have b:y∈A:=(mem_filter.mp hy).1
 exact hinj a b (by linear_combination he)
lemma zd {M:ℕ} (A:Finset (ZMod M)) (c v:ZMod M) :
 dom (A.image (·+v)) (c+v)=(dom A c).image (·+v):=by
 ext y;simp only[dom,mem_filter,mem_image];constructor
 · rintro ⟨⟨x,hxA,rfl⟩,⟨z,hzA,hze⟩⟩;refine ⟨x,⟨hxA,?_⟩,rfl⟩
   have:z=2*x - c:=by linear_combination hze
   rwa [← this]
 · rintro ⟨x,⟨hxA,hx2⟩,rfl⟩
   exact ⟨⟨x,hxA,rfl⟩,2*x - c,hx2,by ring⟩
lemma ze {M:ℕ} {A:Finset (ZMod M)} (v:ZMod M) (hA:IsValidMod A) :
 IsValidMod (A.image (·+v)):=by
 simpa[add_comm] using z0 1 v hA
lemma zf {M:ℕ} {A:Finset (ZMod M)} (v:ZMod M)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) :
 Set.InjOn (fun x:ZMod M=>2*x) (A.image (·+v)):=by
 intro x hx y hy hxy;rcases mem_image.mp hx with ⟨a,ha,rfl⟩;rcases mem_image.mp hy with ⟨b,hb,rfl⟩
 have c:a=b:=hinj ha hb (by linear_combination hxy)
 rw[c]
lemma z10 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c1 c2:ZMod M} (hne:c1≠ c2) :
 #(dom A c1∩dom A c2)≤1:=by
 refine card_le_one.mpr fun x hx y hy=>?_;have ⟨hx1,hx2⟩:=mem_inter.mp hx;have ⟨hy1,hy2⟩:=mem_inter.mp hy;have a:=mem_filter.mp hx1;have b:=mem_filter.mp hx2;have c:=mem_filter.mp hy1;have d:=mem_filter.mp hy2
 have e:(2*x - c1)+(2*y - c2)=(2*x - c2)+(2*y - c1):=by ring
 rcases z2 hA hinj a.2 d.2 b.2 c.2 e with ⟨h1,_⟩ | ⟨h1,_⟩
 · exact absurd (by linear_combination -h1:c1=c2) hne
 · exact hinj a.1 c.1 (by linear_combination h1)
lemma z11 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c:ZMod M} (h2:2≤#(dom A c)) :
 c∉A:=by
 intro b
 have hcD:c∈dom A c:=mem_filter.mpr ⟨b,by simpa[two_mul] using b⟩
 rcases exists_mem_ne (by omega:1<#(dom A c)) c with ⟨x,hxD,hxc⟩;have ⟨hxA,hx2⟩:=mem_filter.mp hxD
 have a:x+x=c+(2*x - c):=by ring
 rcases z2 hA hinj hxA hxA b hx2 a with ⟨h1,_⟩ | ⟨h1,_⟩
 · exact hxc h1
 · exact hxc (by linear_combination -h1:x=c)
def cases62:List (ℕ×ℕ):=
 [(10,6),(11,6),(12,6),(13,6),(14,6),
  (10,5),(11,5),(12,5),(10,4)]
lemma z12 {r j:ℕ} (hj:2≤ j) (hjr:j≤ r) :
 z6 r (r - j)≤1 / 4:=by
 have a:∀ s d:ℕ,2≤ d→ z6 (s+d) s≤1 / 4:=fun s d hd=>by
  suffices h:4*Nat.choose (2*s+d) s≤2^(2*s+d) by
   unfold z6
   have b:(0:ℚ)<(2:ℚ)^(2*s+d):=by positivity
   rw[show (s+d)+s=2*s+d by omega]
   have c:Nat.choose (2*s+d) (s+d)=Nat.choose (2*s+d) s:=by
    have:=Nat.choose_symm (by omega:s≤2*s+d)
    rwa [show 2*s+d - s=s+d by omega] at this
   rw[c,div_le_iff₀ b]
   have hq:(4:ℚ)*(Nat.choose (2*s+d) s:ℚ)≤(2:ℚ)^(2*s+d):=by exact_mod_cast h
   linarith
  have e:∀ s:ℕ,4*Nat.choose (2*s+2) s≤2^(2*s+2):=fun s=>by
   induction s with
   | zero=>norm_num
   | succ s ih=>
    have f:Nat.choose (2*s+4) (s+1)*(s+1)=(2*s+4)*Nat.choose (2*s+3) s:=by
     have:=Nat.add_one_mul_choose_eq (2*s+3) s
     linarith
    have g:Nat.choose (2*s+3) s*(s+3)=(2*s+3)*Nat.choose (2*s+2) s:=by
     have k:=Nat.choose_symm (by omega:s≤2*s+3)
     have l:=Nat.choose_symm (by omega:s≤2*s+2)
     rw[show 2*s+3 - s=s+3 by omega] at k
     rw[show 2*s+2 - s=s+2 by omega] at l;rw[← k,← l]
     have:=Nat.add_one_mul_choose_eq (2*s+2) (s+2)
     linarith
    have hstep_le:Nat.choose (2*s+4) (s+1)≤4*Nat.choose (2*s+2) s:=by
     have b:0<(s+1)*(s+3):=by positivity
     have hlhs:Nat.choose (2*s+4) (s+1)*((s+1)*(s+3))=(2*s+4)*(2*s+3)*Nat.choose (2*s+2) s:=by
      calc _ = (Nat.choose (2*s+4) (s+1)*(s+1))*(s+3):=by ring
        _ = (2*s+4)*(Nat.choose (2*s+3) s*(s+3)):=by rw[f];ring
        _ = _:=by rw[g];ring
     have hcoef:(2*s+4)*(2*s+3)≤4*((s+1)*(s+3)):=by nlinarith
     nlinarith
    rw[show 2*(s+1)+2=(2*s+2)+2 by omega,pow_add];nlinarith
  induction d,hd using Nat.le_induction with
  | base=>exact e s
  | succ d hd ih=>
   rw[show 2*s+(d+1)=(2*s+d)+1 by omega,pow_succ];cases s with
   | zero=>
    simp only[Nat.mul_zero,Nat.zero_add,Nat.choose_zero_right,Nat.mul_one]
    have:2^2≤2^d:=Nat.pow_le_pow_right (by norm_num) hd
    norm_num at this;omega
   | succ s' =>
    rw[Nat.choose_succ_succ,Nat.mul_add];have h1:4*Nat.choose (2*(s' +1)+d) (s' +1)≤2^(2*(s' +1)+d):=ih;have h2:4*Nat.choose (2*(s' +1)+d) s' ≤4*Nat.choose (2*(s' +1)+d) (s' +1):=
     Nat.mul_le_mul_left 4 (Nat.choose_le_succ_of_lt_half_left (by omega))
    linarith
 have:=a (r - j) j hj
 rwa [show r - j+j=r by omega] at this
def helpers {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):Finset (ZMod M):=
 A.filter fun u=>u≠ b∧u≠ a∧∃ c∈A,c≠ b∧c≠ a∧c≠ u∧2*b+u=2*c+a
section MC_SEC
variable [hss_e:Fact (∀{N}(hN:0< N){A E:Finset (ZMod N)},E⊆A→ IsValidMod A→ Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠ s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→ ∑ r∈F,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x- ∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧ ∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤9/32)]
lemma z13 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z3 F) :
 ∑ r∈F,z5 r≤1:=by
 by_cases a:∀ r∈F,r.1.Nonempty∨r.2.Nonempty
 · exact (hss_e.out hN hEA hA hinj hsub hcross).1 a
 · push_neg at a;rcases a with ⟨r0,hr0,h1,h2⟩
   have hF:F={r0}:=Finset.ext fun s=>⟨fun hs=>by
    rw[mem_singleton];by_contra hne';have hx:=(hcross r0 hr0 s hs (Ne.symm hne')).1;rw[h1,Finset.empty_inter] at hx;exact Finset.not_nonempty_empty hx,
    fun hs=>mem_singleton.mp hs ▸ hr0⟩
   rw[hF,sum_singleton];unfold z5;simp[h1,h2]
lemma z14 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z3 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hg1:∀ r∈F,#r.1=#r.2+1∧1≤#r.2) :
 #(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧ ∑ r∈F,z4 r≤9 / 32:=
 (hss_e.out hN hEA hA hinj hsub hcross).2 δ hdisp hg1
lemma z15 {M:ℕ} {A S:Finset (ZMod M)} (hSA:S⊆A) :
 ∑ z∈A,(if z∈S then 1 else 0:ℕ)=#S:=by
 rw[Finset.sum_boole,Nat.cast_id];congr 1;ext z;simp only[mem_filter];exact ⟨fun h=>h.2,fun h=>⟨hSA h,h⟩⟩
lemma z16 {M:ℕ} {A S:Finset (ZMod M)} (hSA:S⊆A) :
 ∑ z∈A,((if z∈S then 1 else 0:ℕ):ZMod M)*z= ∑ z∈S,z:=by
 calc ∑ z∈A,((if z∈S then 1 else 0:ℕ):ZMod M)*z
     = ∑ z∈A,if z∈S then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
   _ = ∑ z∈A.filter (·∈S),z:=(sum_filter _ _).symm
   _ = ∑ z∈S,z:=by
       refine sum_congr ?_ fun _ _ => rfl;ext z;simp only[mem_filter];exact ⟨fun h=>h.2,fun h=>⟨hSA h,h⟩⟩
def fullExch {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):Finset (SRow (ZMod M)):=
 (A.powerset.product A.powerset).filter fun r=>
  Disjoint r.1 r.2∧r.1.Nonempty∧#r.1=#r.2∧2*b+ ∑ x∈r.1,x=2*a+ ∑ x∈r.2,x
def exchType {M:ℕ} [DecidableEq (ZMod M)] (b a:ZMod M) (r:SRow (ZMod M)):ℕ:=
 (if b∈r.1 then 1 else 0)+(if a∈r.2 then 1 else 0)
def higherExch {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):Finset (SRow (ZMod M)):=
 (fullExch A b a).filter fun r=>2≤#r.1
def matchExch {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):Finset (SRow (ZMod M)):=
 (fullExch A b a).filter fun r=>#r.1=1
noncomputable def matchType {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):ℤ:=
 if h:(matchExch A b a).Nonempty then (exchType b a (Classical.choose h):ℤ) else -1
def pairJ {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):ℤ:=
 if (helpers A b a).Nonempty∧(helpers A a b).Nonempty then -2
 else (#(helpers A b a)+#(helpers A a b):ℤ)
lemma z17 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 {r:SRow (ZMod M)} (hr:r∈fullExch A b a):b∉r.2∧a∉r.1:=by
 have ⟨hpr,hdis,_,hlen,hsum⟩:=mem_filter.mp hr;have c:=mem_powerset.mp (mem_product.mp hpr).1;have d:=mem_powerset.mp (mem_product.mp hpr).2;have e:∀ b a:ZMod M,b∈A→ a∈A→ b≠ a→∀ P Q:Finset (ZMod M),
  P⊆A→ Q⊆A→ Disjoint P Q→#P=#Q→2*b+ ∑ x∈P,x=2*a+ ∑ x∈Q,x→ b∉Q:=by
  intro b a hbA haA hba P Q hPA hQA hdis hlen hsum hbQ;have f:b∉P:=fun h=>disjoint_left.mp hdis h hbQ;have g:insert b P⊆A:=Finset.insert_subset hbA hPA
  let m:ZMod M→ℕ:=fun z=>(if z∈Q.erase b then 1 else 0)+(if z=a then 2 else 0)
  have j: ∑ z∈A,m z=#(insert b P):=by
   rw[sum_add_distrib,z15 ((erase_subset _ _).trans hQA),
    show ∑ z∈A,(if z=a then 2 else 0)=2 by simp[haA],
    card_erase_of_mem hbQ,card_insert_of_notMem f]
   have:=card_pos.mpr ⟨b,hbQ⟩;omega
  have k: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈insert b P,z:=by
   have l: ∑ z∈A,(m z:ZMod M)*z=
    (∑ z∈A,((if z∈Q.erase b then 1 else 0:ℕ):ZMod M)*z)+
    ∑ z∈A,if z=a then (2:ZMod M)*z else 0:=by
    rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
   have n:=Finset.add_sum_erase Q id hbQ;dsimp[id] at n;rw[l,z16 ((erase_subset _ _).trans hQA),
    show ∑ z∈A,(if z=a then (2:ZMod M)*z else 0)=2*a by simp[haA],
    sum_insert f]
   linear_combination n - hsum
  have o:=z1 hA g m j k a haA;dsimp[m] at o;simp only[ite_true] at o;split_ifs at o <;> omega
 exact ⟨e b a hbA haA hba r.1 r.2 c d hdis hlen hsum,
  e a b haA hbA hba.symm r.2 r.1 d c hdis.symm hlen.symm hsum.symm⟩
lemma z18 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a) :
 (∀ r∈fullExch A b a,r.1⊆A∧r.2⊆A∧Disjoint r.1 r.2∧
  ∑ x∈r.1,x - ∑ x∈r.2,x=2*(a - b)∧#r.1=#r.2∧1≤#r.1∧
  exchType b a r≤2∧2*#r.1+2 - exchType b a r≤#A)∧
 z3 (fullExch A b a)∧
 #(matchExch A b a)≤1:=by
 have c:∀ r∈fullExch A b a,r.1⊆A∧r.2⊆A∧Disjoint r.1 r.2∧
  ∑ x∈r.1,x - ∑ x∈r.2,x=2*(a - b)∧#r.1=#r.2∧1≤#r.1∧
  exchType b a r≤2∧2*#r.1+2 - exchType b a r≤#A:=by
  intro r hr;have ⟨hpr,hdis,hne,hlen,hsum⟩:=mem_filter.mp hr;have d:=mem_powerset.mp (mem_product.mp hpr).1;have e:=mem_powerset.mp (mem_product.mp hpr).2;have ⟨hb_nQ,ha_nP⟩:=z17 hA hbA haA hba hr
  have f:exchType b a r≤2:=by unfold exchType;split_ifs <;> omega
  have g:2*#r.1+2 - exchType b a r≤#A:=by
   have j:r.1∪r.2∪{b,a}⊆A:=
    union_subset (union_subset d e) (fun x hx=>by simp at hx;rcases hx with rfl | rfl <;> assumption)
   have hc:=card_le_card j;have hiu:=Finset.card_union_add_card_inter (r.1∪r.2) {b,a};have hu1:=card_union_of_disjoint hdis;have k:#({b,a}:Finset (ZMod M))=2:=Finset.card_pair hba
   have hint:#((r.1∪r.2)∩{b,a})=exchType b a r:=by
    unfold exchType;by_cases hj:b∈r.1 <;> by_cases hk:a∈r.2
    · simp only[hj,hk,ite_true]
      rw[show (r.1∪r.2)∩{b,a}={b,a} by ext x;simp only[mem_inter,mem_union,mem_insert,mem_singleton];constructor;exact (·.2);rintro (rfl | rfl);exact ⟨Or.inl hj,Or.inl rfl⟩;exact ⟨Or.inr hk,Or.inr rfl⟩,k]
    · simp only[hj,hk,ite_true,ite_false]
      rw[show (r.1∪r.2)∩{b,a}={b} by ext x;simp only[mem_inter,mem_union,mem_insert,mem_singleton];constructor;rintro ⟨h1,rfl | rfl⟩;rfl;simp[ha_nP,hk] at h1;rintro rfl;exact ⟨Or.inl hj,Or.inl rfl⟩,card_singleton]
    · simp only[hj,hk,ite_true,ite_false]
      rw[show (r.1∪r.2)∩{b,a}={a} by ext x;simp only[mem_inter,mem_union,mem_insert,mem_singleton];constructor;rintro ⟨h1,rfl | rfl⟩;simp[hj,hb_nQ] at h1;rfl;rintro rfl;exact ⟨Or.inr hk,Or.inr rfl⟩,card_singleton]
    · simp only[hj,hk,ite_false]
      rw[show (r.1∪r.2)∩{b,a}=∅ by ext x;simp only[mem_inter,mem_union,mem_insert,mem_singleton,notMem_empty,iff_false];rintro ⟨h1,rfl | rfl⟩;simp[hj,hb_nQ] at h1;simp[ha_nP,hk] at h1,card_empty]
   omega
  exact ⟨d,e,hdis,by linear_combination hsum,hlen,card_pos.mpr hne,f,g⟩
 have l:z3 (fullExch A b a):=fun r1 h1 r2 h2 hne=>by
  have m:∀ x y:SRow (ZMod M),x∈fullExch A b a→ y∈fullExch A b a→ x≠ y→(x.1∩y.2).Nonempty:=by
   intro x y hx hy hi;by_contra he;rw[Finset.not_nonempty_iff_eq_empty] at he;have hd:Disjoint x.1 y.2:=disjoint_iff_inter_eq_empty.mpr he;have bx:=c x hx;have by_:=c y hy;have n:=z1 hA (union_subset bx.1 by_.2.1)
    (fun z=>(if z∈x.2 then 1 else 0)+(if z∈y.1 then 1 else 0))
    (by rw[sum_add_distrib,z15 bx.2.1,z15 by_.1,card_union_of_disjoint hd]
        have o:=bx.2.2.2.2.1;have p:=by_.2.2.2.2.1;omega)
    (by have: ∑ z∈A,(((if z∈x.2 then 1 else 0)+(if z∈y.1 then 1 else 0):ℕ):ZMod M)*z=
         (∑ z∈A,((if z∈x.2 then 1 else 0:ℕ):ZMod M)*z)+(∑ z∈A,((if z∈y.1 then 1 else 0:ℕ):ZMod M)*z):=by
         rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by push_cast;ring
        rw[this,z16 bx.2.1,z16 by_.1,sum_union hd]
        linear_combination -bx.2.2.2.1+by_.2.2.2.1)
   have q:x.1=y.1:=by
    ext z;constructor
    · intro hz;have h:=n z (bx.1 hz);simp[hz,disjoint_left.mp bx.2.2.1 hz] at h;exact h
    · intro hz;by_contra hn;have h:=n z (by_.1 hz)
      by_cases p:z∈y.2;exact disjoint_left.mp by_.2.2.1 hz p;simp[hn,p,hz] at h
   have s:x.2=y.2:=by
    ext z;constructor
    · intro hz;by_contra hn;have h:=n z (bx.2.1 hz)
      by_cases o:z∈x.1;exact disjoint_left.mp bx.2.2.1 o hz;simp[o,hn,hz] at h
    · intro hz;have h:=n z (by_.2.1 hz);simp[hz,disjoint_right.mp by_.2.2.1 hz] at h;exact h
   exact hi (Prod.ext q s)
  exact ⟨m r1 r2 h1 h2 hne,m r2 r1 h2 h1 hne.symm⟩
 have t:#(matchExch A b a)≤1:=card_le_one.mpr fun r1 h1 r2 h2=>by
  by_contra hne
  have b1:=c r1 (mem_filter.mp h1).1;have b2:=c r2 (mem_filter.mp h2).1;have c11:#r1.1=1:=(mem_filter.mp h1).2;have c12:#r1.2=1:=b1.2.2.2.2.1.symm.trans c11;have c21:#r2.1=1:=(mem_filter.mp h2).2;have c22:#r2.2=1:=b2.2.2.2.2.1.symm.trans c21;rcases card_eq_one.mp c11 with ⟨x1,hx1⟩;rcases card_eq_one.mp c12 with ⟨y1,hy1⟩;rcases card_eq_one.mp c21 with ⟨x2,hx2⟩;rcases card_eq_one.mp c22 with ⟨y2,hy2⟩;have ⟨hcr1,hcr2⟩:=l r1 (mem_filter.mp h1).1 r2 (mem_filter.mp h2).1 hne;rcases hcr1 with ⟨z1,hz1⟩;rcases hcr2 with ⟨z2,hz2⟩;have u:=mem_inter.mp hz1;rw[hx1,hy2,mem_singleton,mem_singleton] at u;have v:=mem_inter.mp hz2;rw[hx2,hy1,mem_singleton,mem_singleton] at v;have w:x1=y2:=u.1.symm.trans u.2;have ha:x2=y1:=v.1.symm.trans v.2
  have hs1:x1 - y1=2*(a - b):=by have:=b1.2.2.2.1;rw[hx1,hy1,sum_singleton,sum_singleton] at this;exact this
  have hf:x2 - y2=2*(a - b):=by have:=b2.2.2.2.1;rw[hx2,hy2,sum_singleton,sum_singleton] at this;exact this
  have hg:x1∈A:=b1.1 (by rw[hx1];simp)
  have hh:y1∈A:=b1.2.1 (by rw[hy1];simp)
  have hi:=hinj hg hh (by rw[← w,ha] at hf;linear_combination hs1 - hf)
  have o:x1∈r1.1:=by rw[hx1];simp
  have p:x1∈r1.2:=by rw[hy1,← hi];simp
  exact disjoint_left.mp b1.2.2.1 o p
 exact ⟨c,l,t⟩
lemma z19 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 {r:SRow (ZMod M)} (hr:r∈fullExch A b a) :
 (a∈r.2∨helpers A b a⊆r.2)∧(b∈r.1∨helpers A a b⊆r.1):=by
 have ⟨hpr,hdis,_,hlen,hsum⟩:=mem_filter.mp hr;have d:=mem_powerset.mp (mem_product.mp hpr).1;have e:=mem_powerset.mp (mem_product.mp hpr).2;have f:∀ b a:ZMod M,b∈A→ a∈A→ b≠ a→∀ P Q:Finset (ZMod M),
  P⊆A→ Q⊆A→ Disjoint P Q→#P=#Q→2*b+ ∑ x∈P,x=2*a+ ∑ x∈Q,x→
  a∈Q∨helpers A b a⊆Q:=by
  intro b a hbA haA hba P Q hPA hQA hdis hlen hsum;by_cases l:a∈Q;· exact Or.inl l
  · right;intro u hu;by_contra hnu;have ⟨huA,_,hua,c,hcA,_,_,_,h2bc⟩:=mem_filter.mp hu
    let m:ZMod M→ℕ:=fun z=>(if z∈P then 1 else 0)+(if z=c then 2 else 0)
    have g: ∑ z∈A,m z=#(insert a (insert u Q)):=by
     rw[sum_add_distrib,z15 hPA,show ∑ z∈A,(if z=c then 2 else 0)=2 by simp[hcA],
      card_insert_of_notMem (by simp[hua.symm,l]),card_insert_of_notMem hnu];omega
    have h: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈insert a (insert u Q),z:=by
     have j: ∑ z∈A,(m z:ZMod M)*z=
      (∑ z∈A,((if z∈P then 1 else 0:ℕ):ZMod M)*z)+ ∑ z∈A,if z=c then (2:ZMod M)*z else 0:=by
      rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
     rw[j,z16 hPA,show ∑ z∈A,(if z=c then (2:ZMod M)*z else 0)=2*c by simp[hcA],
      sum_insert (by simp[hua.symm,l]),sum_insert hnu]
     linear_combination hsum - h2bc
    have k:=z1 hA (Finset.insert_subset haA (Finset.insert_subset huA hQA)) m g h c hcA;dsimp[m] at k;simp only[ite_true] at k;split_ifs at k <;> omega
 exact ⟨f b a hbA haA hba r.1 r.2 d e hdis hlen hsum,
  f a b haA hbA hba.symm r.2 r.1 e d hdis.symm hlen.symm hsum.symm⟩
lemma z1a {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A)
 (hno4:∀ c:ZMod M,∀ x∈dom A c,¬(2*x - c∈dom A c∧4*x - 3*c∈dom A c∧8*x - 7*c∈A∧4*x - 3*c≠ x∧8*x - 7*c≠ x))
 (hcds:(∀ c:ZMod M,#(dom A c)≤6∧(#(dom A c)=6→#((dom A c).filter fun x=>2*x - c∈dom A c)≤2))∧
  (∀ x∈A,#((Finset.univ:Finset (ZMod M)).filter fun c=>3≤#(dom A c)∧x∈dom A c)≤3)∧
  (∀ c e:ZMod M,c≠ e→4≤#(dom A c)→3≤#(dom A e)→ Disjoint (dom A c) (dom A e))∧
  (∀ c e:ZMod M,c≠ e→#(dom A c)=6→(#A,#(dom A e))∈cases62→ False)) {b a:ZMod M} (hbA:b∈A) (haA:a∈A):#(helpers A b a)≤5:=by
 let c0:=2*b - a
 have hD6:#(dom A c0)≤6:=(hcds.1 c0).1
 have d:b∈dom A c0:=mem_filter.mpr ⟨hbA,by convert haA using 1;dsimp[c0];ring⟩
 have f:helpers A b a⊆(zb A c0).erase a:=fun u hu=>by
  have ⟨huA,_,hua,c,hcA,_,_,_,h2bc⟩:=mem_filter.mp hu;refine mem_erase.mpr ⟨hua,mem_image.mpr ⟨c,mem_filter.mpr ⟨hcA,?_⟩,?_⟩⟩
  · convert huA using 1;dsimp[c0];linear_combination -h2bc
  · dsimp[c0];linear_combination -h2bc
 have g:a∈zb A c0:=mem_image.mpr ⟨b,d,by dsimp[c0];ring⟩
 have hc:=card_le_card f;rw[card_erase_of_mem g,zc hinj c0] at hc;omega
lemma z1b {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 (h1:(helpers A b a).Nonempty) (h2:(helpers A a b).Nonempty) :
 #(helpers A b a)=1∧#(helpers A a b)=1∧helpers A b a=helpers A a b∧
 ∀ r∈fullExch A b a,a∈r.2∨b∈r.1:=by
 have d:∀ u∈helpers A b a,∀ v∈helpers A a b,u=v:=fun u hu v hv=>by
  have ⟨huA,hub,hua,c,hcA,_,_,_,h1' ⟩:=mem_filter.mp hu;have ⟨hvA,hva,hvb,c',hc'A,_,_,_,h2' ⟩:=mem_filter.mp hv
  by_contra huv
  have e:({a,b,u,v}:Finset (ZMod M))⊆A:=fun z hz=>by simp at hz;rcases hz with rfl | rfl | rfl | rfl <;> assumption
  let m:ZMod M→ℕ:=fun z=>(if z=c then 2 else 0)+(if z=c' then 2 else 0)
  have f: ∑ z∈A,m z=#({a,b,u,v}:Finset (ZMod M)):=by
   rw[sum_add_distrib,show ∑ z∈A,(if z=c then 2 else 0)=2 by simp[hcA],
    show ∑ z∈A,(if z=c' then 2 else 0)=2 by simp[hc'A],
    card_insert_of_notMem (by simp[hba.symm,hua.symm,hva.symm]),
    card_insert_of_notMem (by simp[hub.symm,hvb.symm]),Finset.card_pair huv]
  have g: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈({a,b,u,v}:Finset (ZMod M)),z:=by
   have h: ∑ z∈A,(m z:ZMod M)*z=(∑ z∈A,if z=c then (2:ZMod M)*z else 0)+ ∑ z∈A,if z=c' then (2:ZMod M)*z else 0:=by
    rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
   rw[h,show ∑ z∈A,(if z=c then (2:ZMod M)*z else 0)=2*c by simp[hcA],
    show ∑ z∈A,(if z=c' then (2:ZMod M)*z else 0)=2*c' by simp[hc'A],
    sum_insert (by simp[hba.symm,hua.symm,hva.symm]),
    sum_insert (by simp[hub.symm,hvb.symm]),sum_pair huv]
   linear_combination -h1' - h2'
  have j:=z1 hA e m f g c hcA;dsimp[m] at j;simp only[ite_true] at j;split_ifs at j <;> omega
 rcases h1 with ⟨u0,hu0⟩;rcases h2 with ⟨v0,hv0⟩;have k:=d u0 hu0 v0 hv0;subst k;have l:helpers A b a={u0}:=Finset.ext fun x=>⟨fun hx=>mem_singleton.mpr (d x hx u0 hv0),fun hx=>mem_singleton.mp hx ▸ hu0⟩;have n:helpers A a b={u0}:=Finset.ext fun x=>⟨fun hx=>mem_singleton.mpr (d u0 hu0 x hx).symm,fun hx=>mem_singleton.mp hx ▸ hv0⟩
 refine ⟨by rw[l,card_singleton],by rw[n,card_singleton],l.trans n.symm,fun r hr=>?_⟩;have ⟨hE1a,hE1b⟩:=z19 hA hbA haA hba hr;rcases hE1a with ha | hsub2;· exact Or.inl ha
 rcases hE1b with hb | hsub1;· exact Or.inr hb
 exact absurd (hsub2 hu0) (disjoint_left.mp (mem_filter.mp hr).2.1 (hsub1 hv0))
lemma z1c {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A)
 (hno4:∀ c:ZMod M,∀ x∈dom A c,¬(2*x - c∈dom A c∧4*x - 3*c∈dom A c∧8*x - 7*c∈A∧4*x - 3*c≠ x∧8*x - 7*c≠ x))
 (hcds:(∀ c:ZMod M,#(dom A c)≤6∧(#(dom A c)=6→#((dom A c).filter fun x=>2*x - c∈dom A c)≤2))∧
  (∀ x∈A,#((Finset.univ:Finset (ZMod M)).filter fun c=>3≤#(dom A c)∧x∈dom A c)≤3)∧
  (∀ c e:ZMod M,c≠ e→4≤#(dom A c)→3≤#(dom A e)→ Disjoint (dom A c) (dom A e))∧
  (∀ c e:ZMod M,c≠ e→#(dom A c)=6→(#A,#(dom A e))∈cases62→ False)) {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a) :
 (matchType A b a,pairJ A b a)∈
  ([(-1,-2),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),
   (0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,-2),(2,0)]:List (ℤ×ℤ)):=by
 have h5_1:=z1a hA hinj hM hno4 hcds hbA haA;have h5_2:=z1a hA hinj hM hno4 hcds haA hbA
 have d:∀ (j:ℤ),j=pairJ A b a→(j=-2∨(0≤ j∧j≤5)):=fun j hj=>by
  unfold pairJ at hj;by_cases hb:(helpers A b a).Nonempty∧(helpers A a b).Nonempty
  · left;simp[hb] at hj;exact hj
  · right;simp[hb] at hj
    by_cases h1:(helpers A b a).Nonempty
    · have h2:helpers A a b=∅:=Finset.not_nonempty_iff_eq_empty.mp fun h2=>hb ⟨h1,h2⟩;rw[h2,card_empty] at hj;omega
    · have f:helpers A b a=∅:=Finset.not_nonempty_iff_eq_empty.mp h1;rw[f,card_empty] at hj;omega
 unfold matchType;by_cases hm:(matchExch A b a).Nonempty
 · rw[dif_pos hm]
   set r0:=Classical.choose hm
   have g:r0∈matchExch A b a:=Classical.choose_spec hm;have k:r0∈fullExch A b a:=(mem_filter.mp g).1;have l:#r0.1=1:=(mem_filter.mp g).2;have m:=(z18 hA hinj hbA haA hba).1 r0 k;have n:#r0.2=1:=m.2.2.2.2.1.symm.trans l;rcases card_eq_one.mp l with ⟨u,hu⟩;rcases card_eq_one.mp n with ⟨v,hv⟩
   have o:u≠ v:=fun h=>by
    have h1:u∈r0.1:=by rw[hu];simp
    have h2:u∈r0.2:=by rw[hv,h];simp
    exact disjoint_left.mp m.2.2.1 h1 h2
   have p:u∈A:=m.1 (by rw[hu];simp)
   have q:v∈A:=m.2.1 (by rw[hv];simp)
   have ⟨hb_nQ,ha_nP⟩:=z17 hA hbA haA hba k
   have r:2*b+u=2*a+v:=by
    have:=m.2.2.2.1;rw[hu,hv,sum_singleton,sum_singleton] at this;linear_combination this
   have s:exchType b a r0=(if u=b then 1 else 0)+(if v=a then 1 else 0):=by
    unfold exchType;simp[hu,hv,eq_comm]
   by_cases hub:u=b <;> by_cases hva:v=a
   ·
    rw[s,if_pos hub,if_pos hva]
    have h3:3*b=3*a:=by rw[hub,hva] at r;linear_combination r
    have t:helpers A b a=helpers A a b:=by
     have z:∀ x y:ZMod M,3*x=3*y→ helpers A x y⊆helpers A y x:=fun x y h3xy w hw=>by
      have ⟨hwA,hwx,hwy,c,hcA,hcx,hcy,hcw,heq⟩:=mem_filter.mp hw
      exact mem_filter.mpr ⟨hwA,hwy,hwx,c,hcA,hcy,hcx,hcw,by linear_combination heq - h3xy⟩
     exact Finset.Subset.antisymm (z b a h3) (z a b h3.symm)
    unfold pairJ;by_cases hne:(helpers A b a).Nonempty
    · simp[hne,← t]
    · have he:helpers A b a=∅:=Finset.not_nonempty_iff_eq_empty.mp hne;simp[he,← t]
   ·
    rw[s,if_pos hub,if_neg hva];have ha:=z19 hA hbA haA hba k;have hd:v≠ b:=fun h=>o (hub.trans h.symm)
    have hf:3*b=2*a+v:=by rw[hub] at r;linear_combination r
    have hg:a∉r0.2:=by rw[hv,mem_singleton];exact Ne.symm hva
    have hh:helpers A b a⊆{v}:=by
     rcases ha.1 with ha_in | z
     · exact absurd ha_in hg
     · rw[hv] at z;exact z
    have hHab_le4:#(helpers A a b)≤4:=by
     let c0:=2*a - b
     have hD6:#(dom A c0)≤6:=(hcds.1 c0).1
     have hk:a∈dom A c0:=mem_filter.mpr ⟨haA,by convert hbA using 1;dsimp[c0];ring⟩
     have hl:b∈dom A c0:=mem_filter.mpr ⟨hbA,by convert q using 1;dsimp[c0];linear_combination hf⟩
     have hn:helpers A a b⊆((zb A c0).erase b).erase v:=fun w hw=>by
      have ⟨hwA,_,hwb,c,hcA,hca,hcb,hcw,heq⟩:=mem_filter.mp hw
      have ho:w≠ v:=fun h=>hcb (hinj hcA hbA (by rw[h] at heq;linear_combination -heq - hf))
      exact mem_erase.mpr ⟨ho,mem_erase.mpr ⟨hwb,mem_image.mpr ⟨c,mem_filter.mpr ⟨hcA,by convert hwA using 1;dsimp[c0];linear_combination -heq⟩,by dsimp[c0];linear_combination -heq⟩⟩⟩
     have hbO:b∈zb A c0:=mem_image.mpr ⟨a,hk,by dsimp[c0];ring⟩
     have hvO:v∈(zb A c0).erase b:=mem_erase.mpr ⟨hd,mem_image.mpr ⟨b,hl,by dsimp[c0];linear_combination hf⟩⟩
     have hc:=card_le_card hn;rw[card_erase_of_mem hvO,card_erase_of_mem hbO,zc hinj c0] at hc;omega
    have hr:¬ ((helpers A b a).Nonempty∧(helpers A a b).Nonempty):=by
     rintro ⟨hn1,hn2⟩
     have ⟨_,_,hheq,_⟩:=z1b hA hbA haA hba hn1 hn2;rcases hn1 with ⟨w,hw⟩;have ho:w=v:=mem_singleton.mp (hh hw)
     have ⟨_,_,_,c,hcA,_,hcb,_,heq⟩:=mem_filter.mp (show w∈helpers A a b by rw[← hheq];exact hw)
     exact hcb (hinj hcA hbA (by rw[ho] at heq;linear_combination -heq - hf))
    have hs:pairJ A b a≤4:=by
     unfold pairJ;rw[if_neg hr];by_cases hn1:(helpers A b a).Nonempty
     · have ht:helpers A a b=∅:=Finset.not_nonempty_iff_eq_empty.mp fun h=>hr ⟨hn1,h⟩;rw[ht,card_empty]
       have:=card_le_card hh;rw[card_singleton] at this;omega
     · have hx:helpers A b a=∅:=Finset.not_nonempty_iff_eq_empty.mp hn1;rw[hx,card_empty];omega
    have hy:0≤ pairJ A b a:=by unfold pairJ;rw[if_neg hr];omega
    change (1,pairJ A b a)∈_
    have hz:pairJ A b a=0∨pairJ A b a=1∨pairJ A b a=2∨pairJ A b a=3∨pairJ A b a=4:=by omega
    rcases hz with h | h | h | h | h <;> simp[h]
   ·
    rw[s,if_neg hub,if_pos hva];have ha:=z19 hA hbA haA hba k;have haa:u≠ a:=fun h=>o (h.trans hva.symm)
    have h3a:3*a=2*b+u:=by rw[hva] at r;linear_combination -r
    have hac:b∉r0.1:=by rw[hu,mem_singleton];exact Ne.symm hub
    have had:helpers A a b⊆{u}:=by
     rcases ha.2 with hb_in | z
     · exact absurd hb_in hac
     · rw[hu] at z;exact z
    have hHba_le4:#(helpers A b a)≤4:=by
     let c0:=2*b - a
     have hD6:#(dom A c0)≤6:=(hcds.1 c0).1
     have hl:b∈dom A c0:=mem_filter.mpr ⟨hbA,by convert haA using 1;dsimp[c0];ring⟩
     have hk:a∈dom A c0:=mem_filter.mpr ⟨haA,by convert p using 1;dsimp[c0];linear_combination h3a⟩
     have hn:helpers A b a⊆((zb A c0).erase a).erase u:=fun w hw=>by
      have ⟨hwA,_,hwa,c,hcA,hcb,hca,hcw,heq⟩:=mem_filter.mp hw
      have hwu:w≠ u:=fun h=>hca (hinj hcA haA (by rw[h] at heq;linear_combination -heq - h3a))
      exact mem_erase.mpr ⟨hwu,mem_erase.mpr ⟨hwa,mem_image.mpr ⟨c,mem_filter.mpr ⟨hcA,by convert hwA using 1;dsimp[c0];linear_combination -heq⟩,by dsimp[c0];linear_combination -heq⟩⟩⟩
     have haO:a∈zb A c0:=mem_image.mpr ⟨b,hl,by dsimp[c0];ring⟩
     have huO:u∈(zb A c0).erase a:=mem_erase.mpr ⟨haa,mem_image.mpr ⟨a,hk,by dsimp[c0];linear_combination h3a⟩⟩
     have hc:=card_le_card hn;rw[card_erase_of_mem huO,card_erase_of_mem haO,zc hinj c0] at hc;omega
    have hr:¬ ((helpers A b a).Nonempty∧(helpers A a b).Nonempty):=by
     rintro ⟨hn1,hn2⟩
     have ⟨_,_,hheq,_⟩:=z1b hA hbA haA hba hn1 hn2;rcases hn2 with ⟨w,hw⟩;have hwu:w=u:=mem_singleton.mp (had hw)
     have ⟨_,_,_,c,hcA,_,hca,_,heq⟩:=mem_filter.mp (show w∈helpers A b a by rw[hheq];exact hw)
     exact hca (hinj hcA haA (by rw[hwu] at heq;linear_combination -heq - h3a))
    have hs:pairJ A b a≤4:=by
     unfold pairJ;rw[if_neg hr];by_cases hn2:(helpers A a b).Nonempty
     · have hx:helpers A b a=∅:=Finset.not_nonempty_iff_eq_empty.mp fun h=>hr ⟨h,hn2⟩;rw[hx,card_empty]
       have:=card_le_card had;rw[card_singleton] at this;omega
     · have ht:helpers A a b=∅:=Finset.not_nonempty_iff_eq_empty.mp hn2;rw[ht,card_empty];omega
    have hy:0≤ pairJ A b a:=by unfold pairJ;rw[if_neg hr];omega
    change (1,pairJ A b a)∈_
    have hz:pairJ A b a=0∨pairJ A b a=1∨pairJ A b a=2∨pairJ A b a=3∨pairJ A b a=4:=by omega
    rcases hz with h | h | h | h | h <;> simp[h]
   ·
    rw[s,if_neg hub,if_neg hva];have ha:=z19 hA hbA haA hba k
    have hh:helpers A b a⊆{v}:=by
     rcases ha.1 with ha_in | z
     · exfalso;exact hva (by rw[hv,mem_singleton] at ha_in;exact ha_in.symm)
     · rw[hv] at z;exact z
    have had:helpers A a b⊆{u}:=by
     rcases ha.2 with hb_in | z
     · exfalso;exact hub (by rw[hu,mem_singleton] at hb_in;exact hb_in.symm)
     · rw[hu] at z;exact z
    have hr:¬ ((helpers A b a).Nonempty∧(helpers A a b).Nonempty):=by
     rintro ⟨hn1,hn2⟩
     have ⟨_,_,hheq,_⟩:=z1b hA hbA haA hba hn1 hn2;rcases hn1 with ⟨w,hw⟩;exact o ((mem_singleton.mp (had (hheq ▸ hw))).symm.trans (mem_singleton.mp (hh hw)))
    have hj_le1:pairJ A b a≤1:=by
     unfold pairJ;rw[if_neg hr];by_cases hn1:(helpers A b a).Nonempty
     · have ht:helpers A a b=∅:=Finset.not_nonempty_iff_eq_empty.mp fun h=>hr ⟨hn1,h⟩;rw[ht,card_empty]
       have:=card_le_card hh;rw[card_singleton] at this;omega
     · have hx:helpers A b a=∅:=Finset.not_nonempty_iff_eq_empty.mp hn1;rw[hx,card_empty]
       have:=card_le_card had;rw[card_singleton] at this;omega
    have hy:0≤ pairJ A b a:=by unfold pairJ;rw[if_neg hr];omega
    change (0,pairJ A b a)∈_
    have hz:pairJ A b a=0∨pairJ A b a=1:=by omega
    rcases hz with h | h <;> simp[h]
 · rw[dif_neg hm]
   have hj:=d (pairJ A b a) rfl;rcases hj with h | ⟨h0,h5⟩
   · simp[h]
   · have hz:pairJ A b a=0∨pairJ A b a=1∨pairJ A b a=2∨pairJ A b a=3∨pairJ A b a=4∨pairJ A b a=5:=by omega
     rcases hz with h | h | h | h | h | h <;> simp[h]
lemma z1d {M:ℕ} [NeZero M] :
 ∃ k:ZMod M,∀ d:ZMod M,3*d=0→ d=0∨d=k∨d=-k:=by
 have hMpos:0< M:=Nat.pos_of_ne_zero (NeZero.ne M);by_cases h3:3∣M
 · rcases h3 with ⟨q,hMq⟩;refine ⟨(q:ZMod M),fun d hd=>?_⟩
   have a:M∣3*d.val:=(ZMod.natCast_eq_zero_iff (3*d.val) M).mp (by
    push_cast;rw[ZMod.natCast_zmod_val];exact hd)
   have b:=ZMod.val_lt d;rcases a with ⟨t,ht⟩
   have ht_lt:t<3:=by nlinarith
   have c:t=0∨t=1∨t=2:=by omega
   rcases c with rfl | rfl | rfl
   · left;rw[← ZMod.natCast_zmod_val d,show d.val=0 by omega];simp
   · right;left;rw[← ZMod.natCast_zmod_val d,show d.val=q by nlinarith]
   · right;right;rw[← ZMod.natCast_zmod_val d,show d.val=2*q by nlinarith]
     have hz:((3*q:ℕ):ZMod M)=0:=by rw[← hMq];simp
     push_cast at hz ⊢;linear_combination hz
 · refine ⟨0,fun d hd=>Or.inl ?_⟩
   have a:M∣3*d.val:=(ZMod.natCast_eq_zero_iff (3*d.val) M).mp (by
    push_cast;rw[ZMod.natCast_zmod_val];exact hd)
   have e:Nat.Coprime M 3:=(Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm;have f:M∣d.val:=e.dvd_of_dvd_mul_left a;have b:=ZMod.val_lt d;rw[← ZMod.natCast_zmod_val d,Nat.eq_zero_of_dvd_of_lt f b];simp
lemma z1e {M:ℕ} (hM:0< M) {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 (_hm:matchType A b a=-1) {j:ℕ} (hj1:1≤ j) (hHc:#(helpers A b a)=j) :
 let Fhi:=higherExch A b a
 let Fprop:=Fhi.filter fun r=>exchType b a r=0
 let Fend:=Fhi.filter fun r=>a∈r.2
 let Lj:ℚ:=if j=1 then 9 / 64 else 1 / (2:ℚ)^(j+2)
 (∑ r∈Fprop,(1:ℚ) / (Nat.choose (2*#r.1 - j) #r.1:ℚ)≤1)∧
 (∑ r∈Fprop,(1:ℚ) / (4:ℚ)^#r.1≤ Lj)∧
 (∑ r∈Fend,(1:ℚ) / (4:ℚ)^#r.1≤9 / 64)∧
 (#(Fend.filter fun r=>#r.1=2)≤2):=by
 intro Fhi Fprop Fend Lj
 let H:=helpers A b a
 have c:Fhi⊆fullExch A b a:=filter_subset _ _;have d:=(z18 hA hinj hbA haA hba).2.1
 have e:∀ r∈Fprop,r.1⊆A∧r.2⊆A∧Disjoint r.1 r.2:=fun r hr=>by
  have b_:=(z18 hA hinj hbA haA hba).1 r (c (mem_filter.mp hr).1);exact ⟨b_.1,b_.2.1,b_.2.2.1⟩
 have h:z3 Fprop:=fun r1 h1 r2 h2 hne=>
  d r1 (c (mem_filter.mp h1).1) r2 (c (mem_filter.mp h2).1) hne
 have k:∀ r∈Fprop,H⊆r.2:=fun r hr=>by
  have ⟨hrH,ht0⟩:=mem_filter.mp hr
  have l:a∉r.2:=by unfold exchType at ht0;split_ifs at ht0 <;> first | omega | assumption | exact ⟨‹_›,‹_›⟩
  exact (z19 hA hbA haA hba (c hrH)).1.resolve_left l
 have m:=za e h fun r hr=>
  disjoint_left.mpr fun x hx1 hxH=>disjoint_left.mp (e r hr).2.2 hx1 (k r hr hxH)
 have n: ∑ r∈Fprop,(1:ℚ) / (Nat.choose (2*#r.1 - j) #r.1:ℚ)≤1:=by
  have o:=z13 hM sdiff_subset hA hinj m.2.1 m.2.2;rw[sum_image m.1] at o;refine le_trans (le_of_eq (sum_congr rfl fun r hr=>?_)) o;have hl:=(z18 hA hinj hbA haA hba).1 r (c (mem_filter.mp hr).1) |>.2.2.2.2.1;have hc:=card_sdiff_add_card_eq_card (k r hr);rw[hHc] at hc
  unfold z5;dsimp only;rw[show #r.1+#(r.2\H)=2*#r.1 - j by omega]
 have p: ∑ r∈Fprop,(1:ℚ) / (4:ℚ)^#r.1≤ Lj:=by
  have q: ∑ r∈Fprop,(1:ℚ) / (4:ℚ)^#r.1=
   (1 / (2:ℚ)^j)* ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z4 g:=by
   rw[sum_image m.1,mul_sum];refine sum_congr rfl fun r hr=>?_;have hl:=(z18 hA hinj hbA haA hba).1 r (c (mem_filter.mp hr).1) |>.2.2.2.2.1;have hc:=card_sdiff_add_card_eq_card (k r hr);rw[hHc] at hc;unfold z4;dsimp only
   have hp:(4:ℚ)^#r.1=(2:ℚ)^(2*#r.1):=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
   rw[hp,show 2*#r.1=j+(#r.1+#(r.2\H)) by omega,pow_add];field_simp
  rw[q];by_cases h1:j=1
  · dsimp[Lj];rw[if_pos h1,h1]
    have hg1: ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z4 g≤9 / 32:=
     (z14 hM sdiff_subset hA hinj m.2.1 m.2.2
      (δ:=2*(a - b)+ ∑ x∈H,x)
      (fun g hg=>by
       rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have hd:=(z18 hA hinj hbA haA hba).1 r (c (mem_filter.mp hr).1) |>.2.2.2.1;have hs:=Finset.sum_sdiff (k r hr) (f:=id);dsimp[id] at hs ⊢
       linear_combination hd - hs)
      (fun g hg=>by
       rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have br:=(z18 hA hinj hbA haA hba).1 r (c (mem_filter.mp hr).1);have hc:=card_sdiff_add_card_eq_card (k r hr);rw[hHc,h1] at hc;have s:=(mem_filter.mp (mem_filter.mp hr).1).2;dsimp only;omega)).2
    norm_num;linarith
  · dsimp[Lj];rw[if_neg h1]
    have t:2≤ j:=by omega
    have o:=z13 hM sdiff_subset hA hinj m.2.1 m.2.2
    have u: ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z4 g≤1 / 4:=by
     calc _≤ ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),(1 / 4:ℚ)*z5 g:=
           sum_le_sum fun g hg=>by
             rw[z7];rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have hl:=(z18 hA hinj hbA haA hba).1 r (c (mem_filter.mp hr).1) |>.2.2.2.2.1;have hc:=card_sdiff_add_card_eq_card (k r hr);rw[hHc] at hc
             have hbr:=z12 t (by omega:j≤#r.1)
             have hrc:0≤ z5 (r.1,r.2\H):=by unfold z5;positivity
             dsimp only;rw[show #(r.2\H)=#r.1 - j by omega];nlinarith
       _ = (1 / 4:ℚ)* ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z5 g:=(mul_sum _ _ _).symm
       _≤1 / 4:=by linarith
    calc (1 / (2:ℚ)^j)* ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z4 g
        ≤(1 / (2:ℚ)^j)*(1 / 4):=mul_le_mul_of_nonneg_left u (by positivity)
      _ = 1 / (2:ℚ)^(j+2):=by rw[pow_add];norm_num;ring
 have v:∀ r∈Fend,r.1⊆A∧r.2⊆A∧Disjoint r.1 r.2:=fun r hr=>by
  have b_:=(z18 hA hinj hbA haA hba).1 r (c (mem_filter.mp hr).1);exact ⟨b_.1,b_.2.1,b_.2.2.1⟩
 have w:z3 Fend:=fun r1 h1 r2 h2 hne=>
  d r1 (c (mem_filter.mp h1).1) r2 (c (mem_filter.mp h2).1) hne
 have y:=za v w (S:={a}) fun r hr=>
  Finset.disjoint_singleton_right.mpr (z17 hA hbA haA hba (c (mem_filter.mp hr).1)).2
 have z:=z14 hM sdiff_subset hA hinj y.2.1 y.2.2
  (δ:=2*(a - b)+a)
  (fun g hg=>by
   rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have hd:=(z18 hA hinj hbA haA hba).1 r (c (mem_filter.mp hr).1) |>.2.2.2.1;have hs:=Finset.sum_sdiff (singleton_subset_iff.mpr (mem_filter.mp hr).2) (f:=id);dsimp[id] at hs ⊢;rw[sum_singleton] at hs;linear_combination hd - hs)
  (fun g hg=>by
   rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have br:=(z18 hA hinj hbA haA hba).1 r (c (mem_filter.mp hr).1);have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (mem_filter.mp hr).2);rw[card_singleton] at hc;have s:=(mem_filter.mp (mem_filter.mp hr).1).2;dsimp only;omega)
 have ha: ∑ r∈Fend,(1:ℚ) / (4:ℚ)^#r.1≤9 / 64:=by
  have q: ∑ r∈Fend,(1:ℚ) / (4:ℚ)^#r.1=
   (1 / 2:ℚ)* ∑ g∈Fend.image (fun r=>(r.1,r.2\{a})),z4 g:=by
   rw[sum_image y.1,mul_sum];refine sum_congr rfl fun r hr=>?_;have hl:=(z18 hA hinj hbA haA hba).1 r (c (mem_filter.mp hr).1) |>.2.2.2.2.1;have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (mem_filter.mp hr).2);rw[card_singleton] at hc;unfold z4;dsimp only
   have hp:(4:ℚ)^#r.1=(2:ℚ)^(2*#r.1):=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
   rw[hp,show 2*#r.1=1+(#r.1+#(r.2\{a})) by omega,pow_add];field_simp
  rw[q];linarith [z.2]
 have hb:#(Fend.filter fun r=>#r.1=2)≤2:=by
  refine le_trans ?_ z.1;refine Finset.card_le_card_of_injOn (fun r=>(r.1,r.2\{a}))
   (fun r hr=>by
    rcases mem_filter.mp hr with ⟨hrE,hc2⟩;have hl:=(z18 hA hinj hbA haA hba).1 r (c (mem_filter.mp hrE).1) |>.2.2.2.2.1;have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (mem_filter.mp hrE).2);rw[card_singleton] at hc
    exact mem_filter.mpr ⟨Finset.mem_image_of_mem _ hrE,hc2,by dsimp only;omega⟩)
   (fun r1 h1 r2 h2 heq=>y.1 (mem_filter.mp h1).1 (mem_filter.mp h2).1 heq)
 exact ⟨n,p,ha,hb⟩
def IsWordOf {M:ℕ} (A:Finset (ZMod M)) (s:ℕ) (m:ZMod M→ℕ):Prop:=
 (∀ x,x∉A→ m x=0)∧ ∑ x∈A,m x=s
def wordSum {M:ℕ} (A:Finset (ZMod M)) (m:ZMod M→ℕ):ZMod M:=
 ∑ x∈A,(m x:ZMod M)*x
noncomputable def layerK {M:ℕ} [NeZero M] (A:Finset (ZMod M)) (s:ℕ):Finset (ZMod M):=
 (Finset.univ:Finset (ZMod M)).filter fun z=>∃ m,IsWordOf A s m∧(∃ b∈A,2≤ m b)∧wordSum A m=z
noncomputable def plainPivotsL {M:ℕ} (A:Finset (ZMod M)) (s:ℕ) (z:ZMod M):Finset (ZMod M):=
 A.filter fun b=>∃ V∈(A.erase b).powersetCard (s - 2),2*b+ ∑ x∈V,x=z
noncomputable def triplePivotsL {M:ℕ} (A:Finset (ZMod M)) (s:ℕ) (z:ZMod M):Finset (ZMod M):=
 A.filter fun b=>∃ V∈A.powersetCard (s - 2),b∈V∧2*b+ ∑ x∈V,x=z
def z1f {M:ℕ} (A:Finset (ZMod M)) (a:ZMod M) (s:ℕ) (z:ZMod M):Prop:=
 ∃ m,IsWordOf A s m∧1≤ m a∧wordSum A m=z
def z20 {M:ℕ} (W:Finset (ZMod M)):ZMod M→ℕ:=fun x=>if x∈W then 1 else 0
lemma z21 {M:ℕ} {A W:Finset (ZMod M)} (hWA:W⊆A) :
 IsWordOf A #W (z20 W):=
 ⟨fun x hx=>if_neg (fun h=>hx (hWA h)),by
  unfold z20;rw[Finset.sum_boole,Nat.cast_id];congr 1;ext x;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hWA h⟩
lemma z22 {M:ℕ} {A W:Finset (ZMod M)} (hWA:W⊆A) :
 wordSum A (z20 W)= ∑ x∈W,x:=by
 unfold wordSum z20
 calc ∑ x∈A,((if x∈W then 1 else 0:ℕ):ZMod M)*x
     = ∑ x∈A,if x∈W then x else 0:=sum_congr rfl fun x _ => by split_ifs <;> simp
   _ = ∑ x∈A.filter (·∈W),x:=(sum_filter _ _).symm
   _ = ∑ x∈W,x:=by congr 1;ext x;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hWA h
def z23 {M:ℕ} (b:ZMod M) (V:Finset (ZMod M)):ZMod M→ℕ:=
 fun x=>(if x=b then 2 else 0)+(if x∈V then 1 else 0)
lemma z24 {M:ℕ} {A V:Finset (ZMod M)} {b:ZMod M} (hb:b∈A) (hVA:V⊆A) :
 IsWordOf A (#V+2) (z23 b V)∧2≤ z23 b V b∧wordSum A (z23 b V)=2*b+ ∑ x∈V,x:=by
 refine ⟨⟨fun x hx=>by unfold z23;simp[show x≠ b from fun h=>hx (h ▸ hb),show x∉V from fun h=>hx (hVA h)],by
  unfold z23;rw[sum_add_distrib,show ∑ x∈A,(if x=b then 2 else 0)=2 by simp[hb],
   show (∑ x∈A,if x∈V then 1 else 0)=#V from (z21 hVA).2];omega⟩,by unfold z23;simp,by
  unfold wordSum z23
  have: ∑ x∈A,(((if x=b then 2 else 0)+(if x∈V then 1 else 0):ℕ):ZMod M)*x=
   (∑ x∈A,if x=b then (2:ZMod M)*x else 0)+wordSum A (z20 V):=by
   unfold wordSum z20;rw[← sum_add_distrib]
   exact sum_congr rfl fun x _ => by push_cast;split_ifs <;> ring
  rw[this,show (∑ x∈A,if x=b then (2:ZMod M)*x else 0)=2*b by simp[hb],z22 hVA]⟩
lemma z25 {M:ℕ} {A W:Finset (ZMod M)} (hA:IsValidMod A) (hWA:W⊆A)
 {m:ZMod M→ℕ} (hm:IsWordOf A #W m) {b:ZMod M} (hb:b∈A) (h2:2≤ m b)
 (hs:wordSum A m= ∑ x∈W,x):False:=by
 have:=z1 hA hWA m hm.2 hs b hb
 split_ifs at this <;> omega
lemma z26 {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {z b:ZMod M} :
 b∈plainPivotsL A s z↔b∈A∧∃ V∈(A.erase b).powersetCard (s - 2),2*b+ ∑ x∈V,x=z:=by
 classical
 simp only[plainPivotsL,mem_filter]
lemma z27 {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {z b:ZMod M} :
 b∈triplePivotsL A s z↔b∈A∧∃ V∈A.powersetCard (s - 2),b∈V∧2*b+ ∑ x∈V,x=z:=by
 classical
 simp only[triplePivotsL,mem_filter]
lemma z28 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (n:2≤ s) {z:ZMod M} :
 (∀ b∈plainPivotsL A s z,∀ V∈(A.erase b).powersetCard (s - 2),
  2*b+ ∑ x∈V,x=z→∀ b' ∈plainPivotsL A s z,b' ∉V)∧
 (2≤#(plainPivotsL A s z)→#(plainPivotsL A s z)≤#A - (s - 1)):=by
 have a:∀ b∈plainPivotsL A s z,∀ V∈(A.erase b).powersetCard (s - 2),
  2*b+ ∑ x∈V,x=z→∀ b' ∈plainPivotsL A s z,b' ∉V:=by
  intro b hb V hV hz b' hb' hb'V;have ⟨hbA,_⟩:=z26.mp hb;have ⟨hb'A,V',hV',hz' ⟩:=z26.mp hb';have ⟨hVE,hVc⟩:=mem_powersetCard.mp hV;have ⟨hV'E,hV'c⟩:=mem_powersetCard.mp hV';have c:b≠ b':=fun h=>(mem_erase.mp (hVE hb'V)).1 h.symm;have d:V⊆A:=hVE.trans (erase_subset _ _);have e:V' ⊆A:=hV'E.trans (erase_subset _ _);by_cases ha:b∈V'
  ·
   have f:insert b (V.erase b')⊆A:=Finset.insert_subset hbA ((erase_subset _ _).trans d);have g:insert b' (V'.erase b)⊆A:=Finset.insert_subset hb'A ((erase_subset _ _).trans e);have j:b∉V.erase b':=fun h=>(mem_erase.mp (hVE (Finset.mem_of_mem_erase h))).1 rfl;have k:b' ∉V'.erase b:=fun h=>(mem_erase.mp (hV'E (Finset.mem_of_mem_erase h))).1 rfl;have l:=card_erase_of_mem hb'V;have hc2:=card_erase_of_mem ha;have m:=Finset.add_sum_erase V id hb'V;dsimp[id] at m;have n:=Finset.add_sum_erase V' id ha;dsimp[id] at n;have o:=z1 hA g (z20 (insert b (V.erase b')))
    (by rw[(z21 f).2,card_insert_of_notMem j,card_insert_of_notMem k];omega)
    (by change wordSum A (z20 (insert b (V.erase b')))=_;rw[z22 f,sum_insert j,sum_insert k];linear_combination hz - hz' +m - n)
   have p:=o b hbA;unfold z20 at p;simp only[Finset.mem_insert_self,ite_true] at p;simp only[mem_insert,mem_erase,c,false_or,ne_eq,not_true_eq_false,false_and,ite_false] at p;omega
  ·
   have g:insert b' V' ⊆A:=Finset.insert_subset hb'A e;have q:b' ∉V':=fun h=>(mem_erase.mp (hV'E h)).1 rfl;have l:=card_erase_of_mem hb'V;have m:=Finset.add_sum_erase V id hb'V;dsimp[id] at m;have ⟨hw,h2b,hws⟩:=z24 hbA (show V.erase b' ⊆A from (erase_subset _ _).trans d)
   exact z25 hA g (by rw[card_insert_of_notMem q];rw[l] at hw;convert hw using 1;have:=card_pos.mpr ⟨b',hb'V⟩;omega)
    hbA h2b (by rw[hws,sum_insert q];linear_combination hz - hz' +m)
 refine ⟨a,fun hge2=>?_⟩
 rcases one_lt_card.mp (by omega:1<#(plainPivotsL A s z)) with ⟨b1,hb1,b2,hb2,hne⟩;have ⟨hb1A,V1,hV1,hz1⟩:=z26.mp hb1;have ⟨hb2A,V2,hV2,hz2⟩:=z26.mp hb2;have r:V1⊆A\plainPivotsL A s z:=fun x hx=>mem_sdiff.mpr
  ⟨Finset.mem_of_mem_erase ((mem_powersetCard.mp hV1).1 hx),fun hxp=>a b1 hb1 V1 hV1 hz1 x hxp hx⟩
 have t:V2⊆A\plainPivotsL A s z:=fun x hx=>mem_sdiff.mpr
  ⟨Finset.mem_of_mem_erase ((mem_powersetCard.mp hV2).1 hx),fun hxp=>a b2 hb2 V2 hV2 hz2 x hxp hx⟩
 have u:V1≠ V2:=fun h=>by
  rw[h] at hz1;exact hne (hinj hb1A hb2A (by linear_combination hz1 - hz2))
 have v:(V2\V1).Nonempty:=by
  by_contra he;rw[Finset.not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at he
  exact u (eq_of_subset_of_card_le he (by rw[(mem_powersetCard.mp hV1).2,(mem_powersetCard.mp hV2).2])).symm
 rcases v with ⟨w,hw⟩;have y:=card_le_card (Finset.insert_subset (t (mem_sdiff.mp hw).1) r);rw[card_insert_of_notMem (mem_sdiff.mp hw).2,(mem_powersetCard.mp hV1).2,
  Finset.card_sdiff_of_subset (fun x hx=>(z26.mp hx).1)] at y
 omega
lemma z29 {M:ℕ} {A V1 V2:Finset (ZMod M)} (hA:IsValidMod A)
 (h1:V1⊆A) (h2:V2⊆A) (hc:#V1=#V2) (hs: ∑ x∈V1,x= ∑ x∈V2,x):V1=V2:=by
 have a:=z1 hA h2 (z20 V1) (by rw[(z21 h1).2,hc])
  (by change wordSum A (z20 V1)=_;rw[z22 h1];exact hs)
 ext x;by_cases hx:x∈A
 · have h:=a x hx;unfold z20 at h;split_ifs at h <;> first | exact iff_of_true ‹_› ‹_› | exact iff_of_false ‹_› ‹_› | omega
 · exact ⟨fun h=>absurd (h1 h) hx,fun h=>absurd (h2 h) hx⟩
lemma z2a {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hq:2≤ s) {z:ZMod M}
 (hx1:1≤#(plainPivotsL A s z)) :
 (s - 2)+#(plainPivotsL A s z)+(if 2≤#(plainPivotsL A s z)+#(triplePivotsL A s z) then 1 else 0)≤
 #(A.filter fun a=>z1f A a s z):=by
 set P:=plainPivotsL A s z
 set T:=triplePivotsL A s z
 have c:Disjoint P T:=disjoint_left.mpr fun b hbP hbT=>by
  have ⟨hbA,V,hV,hz⟩:=z26.mp hbP;have ⟨_,W,hW,hbW,hzw⟩:=z27.mp hbT;have d:=z29 hA ((mem_powersetCard.mp hV).1.trans (erase_subset _ _))
   (mem_powersetCard.mp hW).1 (by rw[(mem_powersetCard.mp hV).2,(mem_powersetCard.mp hW).2])
   (by linear_combination hz - hzw)
  exact (mem_erase.mp ((mem_powersetCard.mp hV).1 (d ▸ hbW))).1 rfl
 rcases card_pos.mp hx1 with ⟨b0,hb0⟩;have ⟨hb0A,V0,hV0,hz0⟩:=z26.mp hb0;have e:V0⊆A:=(mem_powersetCard.mp hV0).1.trans (erase_subset _ _);have f:#V0=s - 2:=(mem_powersetCard.mp hV0).2;have g:=(z28 hA hinj hq (z:=z)).1;have j:Disjoint P V0:=disjoint_left.mpr fun b hb hV=>g b0 hb0 V0 hV0 hz0 b hb hV
 have k:P∪V0⊆A.filter fun a=>z1f A a s z:=fun a ha=>by
  rcases mem_union.mp ha with haP | haV
  · have ⟨haA,Va,hVa,hza⟩:=z26.mp haP;have l:=(mem_powersetCard.mp hVa).1.trans (erase_subset _ _);have ⟨hw,h2a,hws⟩:=z24 haA l
    exact mem_filter.mpr ⟨haA,z23 a Va,by rw[(mem_powersetCard.mp hVa).2,show s - 2+2=s by omega] at hw;exact hw,by omega,hws.trans hza⟩
  · have ⟨hw,_,hws⟩:=z24 hb0A e
    exact mem_filter.mpr ⟨e haV,z23 b0 V0,by rw[f,show s - 2+2=s by omega] at hw;exact hw,by unfold z23;simp[haV],hws.trans hz0⟩
 split_ifs with hge2
 · have m:∃ b1∈P∪T,b1≠ b0:=by
    have hc:#(P∪T)=#P+#T:=card_union_of_disjoint c
    rcases one_lt_card.mp (by omega:1<#(P∪T)) with ⟨x,hx,y,hy,hxy⟩;by_cases hx0:x=b0
    · exact ⟨y,hy,fun h=>hxy (hx0.trans h.symm)⟩
    · exact ⟨x,hx,hx0⟩
   rcases m with ⟨b1,hb1,hb10⟩
   have n:∃ w∈A,z1f A w s z∧w∉P∪V0:=by
    have o:∃ V1⊆A,#V1=s - 2∧2*b1+ ∑ x∈V1,x=z∧b1∈A∧(∀ p∈P,p∉V1∨b1∈T):=by
     rcases mem_union.mp hb1 with hP | hT
     · have ⟨hA1,V1,hV1,hz1⟩:=z26.mp hP
       exact ⟨V1,(mem_powersetCard.mp hV1).1.trans (erase_subset _ _),
        (mem_powersetCard.mp hV1).2,hz1,hA1,fun p hp=>Or.inl (g b1 hP V1 hV1 hz1 p hp)⟩
     · have ⟨hA1,V1,hV1,_,hz1⟩:=z27.mp hT;exact ⟨V1,(mem_powersetCard.mp hV1).1,(mem_powersetCard.mp hV1).2,hz1,hA1,fun _ _ => Or.inr hT⟩
    rcases o with ⟨V1,hV1A,hV1c,hz1,hb1A,_⟩
    have q:V1≠ V0:=fun h=>by rw[h] at hz1;exact hb10 (hinj hb1A hb0A (by linear_combination hz1 - hz0))
    have r:(V1\V0).Nonempty:=by
     by_contra he;rw[Finset.not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at he
     exact q (eq_of_subset_of_card_le he (by rw[f,hV1c]))
    rcases r with ⟨w,hw⟩;have t:=(mem_sdiff.mp hw).1;have u:=(mem_sdiff.mp hw).2
    have v:w∉P:=fun hwP=>by
     rcases mem_union.mp hb1 with h1P | h1T
     · have ⟨_,V1',hV1',hz1' ⟩:=z26.mp h1P;have heq:=z29 hA hV1A ((mem_powersetCard.mp hV1').1.trans (erase_subset _ _))
        (by rw[hV1c,(mem_powersetCard.mp hV1').2]) (by linear_combination hz1 - hz1')
       exact g b1 h1P V1' hV1' hz1' w hwP (heq ▸ t)
     · have ⟨hwA,Vw,hVw,hzw⟩:=z26.mp hwP
       have hf:=(mem_powersetCard.mp hVw).1.trans (erase_subset _ _);have hg:w∉Vw:=fun h=>(mem_erase.mp ((mem_powersetCard.mp hVw).1 h)).1 rfl;have hh:w≠ b1:=fun h=>disjoint_left.mp c hwP (h ▸ h1T);by_cases hac:b1∈Vw
       · have hS1A:insert b1 (V1.erase w)⊆A:=Finset.insert_subset hb1A ((erase_subset _ _).trans hV1A);have hi:insert w (Vw.erase b1)⊆A:=Finset.insert_subset hwA ((erase_subset _ _).trans hf);have ⟨_,V1t,hV1t,hb1V1t,hzt⟩:=z27.mp h1T;have hj:V1=V1t:=z29 hA hV1A (mem_powersetCard.mp hV1t).1
          (by rw[hV1c,(mem_powersetCard.mp hV1t).2]) (by linear_combination hz1 - hzt)
         have hk:b1∈V1:=hj ▸ hb1V1t;have hl:b1∈V1.erase w:=mem_erase.mpr ⟨hh.symm,hk⟩;have hm:=card_erase_of_mem t;have hc2:=card_erase_of_mem hac;have ho:=Finset.add_sum_erase V1 id t;dsimp[id] at ho;have hq:=Finset.add_sum_erase Vw id hac;dsimp[id] at hq;have hr:(V1.erase w).erase b1⊆A:=((erase_subset _ _).trans (erase_subset _ _)).trans hV1A
         exact z25 hA hi (by
          have:#(V1.erase w)=#(Vw.erase b1):=by rw[hm,hc2,hV1c,(mem_powersetCard.mp hVw).2]
          have hs:#(insert w (Vw.erase b1))=#(V1.erase w)+1:=by rw[card_insert_of_notMem (fun h=>hg (Finset.mem_of_mem_erase h)),this]
          have hm1:IsWordOf A (#(V1.erase w)+1) (z23 b1 ((V1.erase w).erase b1)):=by
           have hce:=card_erase_of_mem hl;have hp:=(z24 hb1A hr).1
           rw[hce] at hp;have:=card_pos.mpr ⟨b1,hl⟩;convert hp using 1;omega
          rw[hs];exact hm1)
          hb1A (by unfold z23;simp) (by
           rw[(z24 hb1A hr).2.2,sum_insert (fun h=>hg (Finset.mem_of_mem_erase h))];have hsb:=Finset.add_sum_erase (V1.erase w) id hl;dsimp[id] at hsb
           linear_combination hz1 - hzw+ho+hsb - hq)
       · have ⟨hw1,h2b1,hws⟩:=z24 hb1A (show V1.erase w⊆A from (erase_subset _ _).trans hV1A);have hm:=card_erase_of_mem t;have ho:=Finset.add_sum_erase V1 id t;dsimp[id] at ho;exact z25 hA (Finset.insert_subset hwA hf)
          (by rw[card_insert_of_notMem hg,(mem_powersetCard.mp hVw).2];convert hw1 using 1;rw[hm,hV1c];have:=card_pos.mpr ⟨w,t⟩;omega)
          hb1A h2b1 (by rw[hws,sum_insert hg];linear_combination hz1 - hzw+ho)
    have ⟨hw1,_,hws⟩:=z24 hb1A hV1A
    exact ⟨w,hV1A t,⟨z23 b1 V1,by rw[hV1c,show s - 2+2=s by omega] at hw1;exact hw1,by unfold z23;simp[t],hws.trans hz1⟩,
     fun hu=>(mem_union.mp hu).elim v u⟩
   rcases n with ⟨w,hwA,hwU,hw_out⟩;have hc:=card_le_card (Finset.insert_subset (mem_filter.mpr ⟨hwA,hwU⟩) k);rw[card_insert_of_notMem hw_out,card_union_of_disjoint j,f] at hc;omega
 · have hc:=card_le_card k;rw[card_union_of_disjoint j,f] at hc;omega
def z2b (n s:Nat):List (Nat×Nat):=
 let h:=s - 2
 let l:=n - (s - 1)
 if h== 0 then [(1,0)]
 else (List.range (l+1)).flatMap fun x=>
  let ylo:=if x== 0 then 1 else 0
  (List.range (n - x+1 - ylo)).map fun dy=>(x,ylo+dy)
lemma z2c {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {z b:ZMod M} :
 b∈plainPivotsL A s z↔b∈A∧∃ V∈(A.erase b).powersetCard (s - 2),2*b+ ∑ x∈V,x=z:=by
 classical simp only[plainPivotsL,mem_filter]
lemma z2d {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {z b:ZMod M} :
 b∈triplePivotsL A s z↔b∈A∧∃ V∈A.powersetCard (s - 2),b∈V∧2*b+ ∑ x∈V,x=z:=by
 classical simp only[triplePivotsL,mem_filter]
noncomputable def z2e {M:ℕ} [NeZero M] (A:Finset (ZMod M)) (s x y:ℕ):ℕ:=
 ((layerK A s).filter fun z=>#(plainPivotsL A s z)=x∧#(triplePivotsL A s z)=y).card
lemma z2f {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A)
 {z:ZMod M} (hpos:0<#(plainPivotsL A s z)+#(triplePivotsL A s z)) :
 (#(plainPivotsL A s z),#(triplePivotsL A s z))∈z2b #A s:=by
 set x:=#(plainPivotsL A s z);set y:=#(triplePivotsL A s z)
 have c:Disjoint (plainPivotsL A s z) (triplePivotsL A s z):=disjoint_left.mpr fun b hp ht=>by
  rcases z2c.mp hp with ⟨_,V,hV,hz⟩;rcases z2d.mp ht with ⟨_,W,hW,hbW,hzw⟩;have d:=z29 hA ((mem_powersetCard.mp hV).1.trans (erase_subset _ _))
   (mem_powersetCard.mp hW).1 (by rw[(mem_powersetCard.mp hV).2,(mem_powersetCard.mp hW).2])
   (by linear_combination hz - hzw)
  exact (mem_erase.mp ((mem_powersetCard.mp hV).1 (d ▸ hbW))).1 rfl
 have hxy_le:x+y≤#A:=by
  rw[← card_union_of_disjoint c];refine card_le_card fun b hb=>?_;rcases mem_union.mp hb with h | h
  · exact (z2c.mp h).1
  · exact (z2d.mp h).1
 unfold z2b;dsimp only;by_cases k:s - 2=0
 · rw[if_pos (by simp[k])]
   have e:y=0:=card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun b hb=>by
    have ⟨_,V,hV,hbV,_⟩:=z2d.mp hb
    have:=card_pos.mpr ⟨b,hbV⟩;rw[(mem_powersetCard.mp hV).2,k] at this;omega)
   have hx_le1:x≤1:=card_le_one.mpr fun b1 h1 b2 h2=>by
    have ⟨hb1A,V1,hV1,hz1⟩:=z2c.mp h1;have ⟨hb2A,V2,hV2,hz2⟩:=z2c.mp h2
    have f:V1=∅:=card_eq_zero.mp (by rw[(mem_powersetCard.mp hV1).2,k])
    have g:V2=∅:=card_eq_zero.mp (by rw[(mem_powersetCard.mp hV2).2,k])
    rw[f,sum_empty,add_zero] at hz1;rw[g,sum_empty,add_zero] at hz2;exact hinj hb1A hb2A (hz1.trans hz2.symm)
   have:x=1:=by omega
   simp[this,e]
 · rw[if_neg (by simp[k])]
   have hx_le_l:x≤#A - (s - 1):=by
    by_cases hx2:x<2
    · omega
    · have hu:=z2a hA hinj hs2 (by omega:1≤ x)
      have hleA:#(A.filter fun a=>z1f A a s z)≤#A:=card_le_card (filter_subset _ _)
      have j:2≤ x+y:=by omega
      rw[if_pos j] at hu;omega
   refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩;by_cases l:x=0
   · refine ⟨y - 1,List.mem_range.mpr (by simp[l];omega),by simp[l];omega⟩
   · refine ⟨y,List.mem_range.mpr (by simp[l];omega),by simp[l]⟩
def z30 {M:ℕ} (b a:ZMod M):ZMod M:=2*b - a
def stepMap {M:ℕ} (c x:ZMod M):ZMod M:=2*x - c
lemma z31 {M:ℕ} {A:Finset (ZMod M)}
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (c:ZMod M) :
 Set.InjOn (stepMap c) (A:Set (ZMod M)):=fun x hx y hy h=>by
 have:2*x=2*y:=by unfold stepMap at h;linear_combination h
 exact hinj hx hy this
lemma z32 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c:ZMod M} (h2:2≤#(dom A c)) :
 c∉A:=by
 let B:=A.image (·+(-c))
 have hB:IsValidMod B:=ze (-c) hA;have a:Set.InjOn (fun x:ZMod M=>2*x) B:=zf (-c) hinj
 have hd:#(dom B 0)=#(dom A c):=by
  have h:=zd A c (-c);rw[add_neg_cancel] at h;rw[h,card_image_of_injective _ (add_left_injective (-c))]
 have b:(0:ZMod M)∉B:=z11 hB a (by omega)
 intro d
 exact b (mem_image.mpr ⟨c,d,by ring⟩)
lemma z33 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c x:ZMod M} (h2:2≤#(dom A c))
 (hx:x∈dom A c):stepMap c x≠ x:=fun heq=>by
 have a:x=c:=by unfold stepMap at heq;linear_combination heq
 exact z32 hA hinj h2 (a ▸ (mem_filter.mp hx).1)
lemma z34 {M:ℕ} {A S:Finset (ZMod M)} (hA:IsValidMod A)
 (hSA:S⊆A) (m0:ZMod M→ℕ) (hsupp:∀ x,x∉S→ m0 x=0)
 (hcard: ∑ x∈S,m0 x=#S) (hsum: ∑ x∈S,(m0 x:ZMod M)*x= ∑ x∈S,x)
 {w:ZMod M} (hw:w∈S) (hne1:m0 w≠1):False:=by
 let m:ZMod M→ℕ:=fun x=>if x∈S then m0 x else if x∈A then 1 else 0
 have a: ∑ x∈A,m x=#A:=by
  have b:=Finset.sum_sdiff hSA (f:=m)
  have h1: ∑ x∈S,m x=#S:=by
   rw[sum_congr rfl (fun x hx=>if_pos hx)];exact hcard
  have h2: ∑ x∈A\S,m x=#(A\S):=by
   calc ∑ x∈A\S,m x= ∑ _x∈A\S,1:=sum_congr rfl fun x hx=>by
         have ⟨hxA,hxS⟩:=mem_sdiff.mp hx;simp[m,hxS,hxA]
     _ = #(A\S):=by simp
  have hcs:=card_sdiff_add_card_eq_card hSA;omega
 have c: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈A,x:=by
  have b:=Finset.sum_sdiff hSA (f:=fun x=>(m x:ZMod M)*x);have d:=Finset.sum_sdiff hSA (f:=id);dsimp[id] at d
  have h1: ∑ x∈S,(m x:ZMod M)*x= ∑ x∈S,x:=by
   rw[sum_congr rfl (fun x hx=>show (m x:ZMod M)*x=(m0 x:ZMod M)*x by dsimp only[m];rw[if_pos hx])];exact hsum
  have h2: ∑ x∈A\S,(m x:ZMod M)*x= ∑ x∈A\S,x:=
   sum_congr rfl fun x hx=>by
    have ⟨hxA,hxS⟩:=mem_sdiff.mp hx;simp[m,hxS,hxA]
  rw[← b,h1,h2,d]
 have e:=hA m a c w (hSA hw);simp[m,hw] at e;exact hne1 e
lemma dom_no_twocycle_ge4 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c:ZMod M} (h4:4≤#(dom A c))
 {b:ZMod M} (hb:b∈dom A c) (h2b:stepMap c b∈dom A c) :
 stepMap c (stepMap c b)≠ b:=fun hcyc=>by
 set a:=stepMap c b
 have d:b≠ a:=(z33 hA hinj (by omega) hb).symm
 have e:b∈A:=(mem_filter.mp hb).1;have f:a∈A:=(mem_filter.mp h2b).1
 have g:b+a=2*c:=by
  have h1:a=2*b - c:=rfl;have h2:2*a - c=b:=hcyc
  linear_combination h2 - h1
 have hrest_c:2≤#((dom A c).erase b |>.erase a):=by
  have j:a∈(dom A c).erase b:=mem_erase.mpr ⟨d.symm,h2b⟩;rw[card_erase_of_mem j,card_erase_of_mem hb];omega
 rcases one_lt_card.mp (by omega:1<#(((dom A c).erase b).erase a)) with ⟨x,hx,y,hy,hxy⟩;have l:x≠ a:=(mem_erase.mp hx).1;have m:x≠ b:=(mem_erase.mp (Finset.mem_of_mem_erase hx)).1;have n:x∈dom A c:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx);have o:y≠ a:=(mem_erase.mp hy).1;have p:y≠ b:=(mem_erase.mp (Finset.mem_of_mem_erase hy)).1;have q:y∈dom A c:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
 set x':=stepMap c x;set y':=stepMap c y
 have r:x∈A:=(mem_filter.mp n).1;have s:y∈A:=(mem_filter.mp q).1;have hx'A:x' ∈A:=(mem_filter.mp n).2;have hy'A:y' ∈A:=(mem_filter.mp q).2;have t:=z31 hinj c;have u:x' ≠ b∧x' ≠ a∧x' ≠ x∧x' ≠ y':=
  ⟨fun h=>l (t r f (h.trans hcyc.symm)),
   fun h=>m (t r e h),
   z33 hA hinj (by omega) n,
   fun h=>hxy (t r s h)⟩
 have v:y' ≠ b∧y' ≠ a∧y' ≠ y:=
  ⟨fun h=>o (t s f (h.trans hcyc.symm)),
   fun h=>p (t s e h),
   z33 hA hinj (by omega) q⟩
 have hc:¬ (x' =y∧y' =x):=fun ⟨h1,h2⟩=>by
  have hd:3*(x - c)=0:=by change 2*x - c=y at h1;change 2*y - c=x at h2;linear_combination 2*h1+h2
  have he:2*b - c=a:=rfl
  have h3b:3*(b - c)=0:=by linear_combination g+he
  have hg:x - c≠0:=fun h=>z32 (c:=c) hA hinj (by omega) (by convert r using 1;linear_combination -h)
  have hh:b - c≠0:=fun h=>z32 (c:=c) hA hinj (by omega) (by convert e using 1;linear_combination -h)
  have hi:x - c≠ b - c:=fun h=>m (by linear_combination h)
  have hj:x - c≠-(b - c):=fun h=>l (by linear_combination h - g)
  rcases z1d (M:=M) with ⟨k,hk⟩;rcases hk (b - c) h3b with h0 | h1' | h2'
  · exact hh h0
  · rcases hk (x - c) hd with h0x | hx1 | hx2
    · exact hg h0x
    · exact hi (hx1.trans h1'.symm)
    · exact hj (by rw[hx2,h1'])
  · rcases hk (x - c) hd with h0x | hx1 | hx2
    · exact hg h0x
    · exact hj (by rw[hx1,h2',neg_neg])
    · exact hi (hx2.trans h2'.symm)
 by_cases hr:x' =y
 · have hl:y' ≠ x:=fun h=>hc ⟨hr,h⟩
   let S:Finset (ZMod M):={b,a,x,y,y'}
   have hm:S⊆A:=fun z hz=>by simp[S] at hz;rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
   have hn:#S=5:=by
    rw[card_insert_of_notMem (by simp[d,m.symm,p.symm,v.1.symm]),
     card_insert_of_notMem (by simp[l.symm,o.symm,v.2.1.symm]),
     card_insert_of_notMem (by simp[hxy,hl.symm]),
     card_insert_of_notMem (by simp[v.2.2.symm]),card_singleton]
   let m0:ZMod M→ℕ:=fun z=>(if z=x then 3 else 0)+(if z=y then 2 else 0)
   refine z34 hA hm m0 (fun z hz=>by simp[m0,S] at hz ⊢;tauto) ?_ ?_ (w:=b) (by simp[S]) (by simp[m0,m.symm,p.symm])
   · rw[sum_add_distrib,show ∑ z∈S,(if z=x then 3 else 0)=3 by simp[S],
      show ∑ z∈S,(if z=y then 2 else 0)=2 by simp[S],hn]
   · have ho: ∑ z∈S,(m0 z:ZMod M)*z=(∑ z∈S,if z=x then 3*z else 0)+ ∑ z∈S,if z=y then 2*z else 0:=by
      rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m0];push_cast;split_ifs <;> ring
     rw[ho,show ∑ z∈S,(if z=x then (3:ZMod M)*z else 0)=3*x by simp[S],
      show ∑ z∈S,(if z=y then (2:ZMod M)*z else 0)=2*y by simp[S]]
     dsimp[S]
     rw[sum_insert (by simp[d,m.symm,p.symm,v.1.symm]),
      sum_insert (by simp[l.symm,o.symm,v.2.1.symm]),
      sum_insert (by simp[hxy,hl.symm]),
      sum_insert (by simp[v.2.2.symm]),sum_singleton]
     have hp:y=2*x - c:=hr.symm;have hq:y' =2*y - c:=rfl
     linear_combination -g - hp - hq
 · by_cases hs:y' =x
   · let S:Finset (ZMod M):={b,a,y,x,x'}
     have hm:S⊆A:=fun z hz=>by simp[S] at hz;rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
     have hn:#S=5:=by
      rw[card_insert_of_notMem (by simp[d,p.symm,m.symm,u.1.symm]),
       card_insert_of_notMem (by simp[o.symm,l.symm,u.2.1.symm]),
       card_insert_of_notMem (by simp[hxy.symm,Ne.symm hr]),
       card_insert_of_notMem (by simp[u.2.2.1.symm]),card_singleton]
     let m0:ZMod M→ℕ:=fun z=>(if z=y then 3 else 0)+(if z=x then 2 else 0)
     refine z34 hA hm m0 (fun z hz=>by simp[m0,S] at hz ⊢;tauto) ?_ ?_ (w:=b) (by simp[S]) (by simp[m0,p.symm,m.symm])
     · rw[sum_add_distrib,show ∑ z∈S,(if z=y then 3 else 0)=3 by simp[S],
        show ∑ z∈S,(if z=x then 2 else 0)=2 by simp[S],hn]
     · have ho: ∑ z∈S,(m0 z:ZMod M)*z=(∑ z∈S,if z=y then 3*z else 0)+ ∑ z∈S,if z=x then 2*z else 0:=by
        rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m0];push_cast;split_ifs <;> ring
       rw[ho,show ∑ z∈S,(if z=y then (3:ZMod M)*z else 0)=3*y by simp[S],
        show ∑ z∈S,(if z=x then (2:ZMod M)*z else 0)=2*x by simp[S]]
       dsimp[S]
       rw[sum_insert (by simp[d,p.symm,m.symm,u.1.symm]),
        sum_insert (by simp[o.symm,l.symm,u.2.1.symm]),
        sum_insert (by simp[hxy.symm,Ne.symm hr]),
        sum_insert (by simp[u.2.2.1.symm]),sum_singleton]
       have hq:x=2*y - c:=hs.symm;have hp:x' =2*x - c:=rfl
       linear_combination -g - hq - hp
   · let S:Finset (ZMod M):={b,a,x,x',y,y'}
     have hm:S⊆A:=fun z hz=>by simp[S] at hz;rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
     have hn:#S=6:=by
      rw[card_insert_of_notMem (by simp[d,m.symm,u.1.symm,p.symm,v.1.symm]),
       card_insert_of_notMem (by simp[l.symm,u.2.1.symm,o.symm,v.2.1.symm]),
       card_insert_of_notMem (by simp[u.2.2.1.symm,hxy,Ne.symm hs]),
       card_insert_of_notMem (by simp[hr,u.2.2.2]),
       card_insert_of_notMem (by simp[v.2.2.symm]),card_singleton]
     let m0:ZMod M→ℕ:=fun z=>(if z=x then 3 else 0)+(if z=y then 3 else 0)
     refine z34 hA hm m0 (fun z hz=>by simp[m0,S] at hz ⊢;tauto) ?_ ?_ (w:=b) (by simp[S]) (by simp[m0,m.symm,p.symm])
     · rw[sum_add_distrib,show ∑ z∈S,(if z=x then 3 else 0)=3 by simp[S],
        show ∑ z∈S,(if z=y then 3 else 0)=3 by simp[S],hn]
     · have ho: ∑ z∈S,(m0 z:ZMod M)*z=(∑ z∈S,if z=x then 3*z else 0)+ ∑ z∈S,if z=y then 3*z else 0:=by
        rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m0];push_cast;split_ifs <;> ring
       rw[ho,show ∑ z∈S,(if z=x then (3:ZMod M)*z else 0)=3*x by simp[S],
        show ∑ z∈S,(if z=y then (3:ZMod M)*z else 0)=3*y by simp[S]]
       dsimp[S]
       rw[sum_insert (by simp[d,m.symm,u.1.symm,p.symm,v.1.symm]),
        sum_insert (by simp[l.symm,u.2.1.symm,o.symm,v.2.1.symm]),
        sum_insert (by simp[u.2.2.1.symm,hxy,Ne.symm hs]),
        sum_insert (by simp[hr,u.2.2.2]),
        sum_insert (by simp[v.2.2.symm]),sum_singleton]
       have hp:x' =2*x - c:=rfl;have hq:y' =2*y - c:=rfl
       linear_combination -g - hp - hq
lemma z35 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c b:ZMod M}
 (hb:b∈dom A c) (hb1:stepMap c b∈dom A c) (hb2:stepMap c (stepMap c b)∈dom A c)
 (hcyc:stepMap c (stepMap c (stepMap c b))=b)
 {x:ZMod M} (hx:x∈dom A c) (hx_ne:x≠ b∧x≠ stepMap c b∧x≠ stepMap c (stepMap c b))
 (hx1:stepMap c x∈dom A c):False:=by
 set b1:=stepMap c b;set b2:=stepMap c b1
 set x1:=stepMap c x;set x2:=stepMap c x1
 have a:=(mem_filter.mp hb).1;have d:=(mem_filter.mp hb1).1;have e:=(mem_filter.mp hb2).1;have f:=(mem_filter.mp hx).1;have g:=(mem_filter.mp hx1).1;have hx2A:=(mem_filter.mp hx1).2
 have j:2≤#(dom A c):=by
  have:({b,x}:Finset (ZMod M))⊆dom A c:=fun z hz=>by simp at hz;rcases hz with rfl | rfl <;> assumption
  calc 2=#({b,x}:Finset (ZMod M)):=(Finset.card_pair hx_ne.1.symm).symm
    _≤ _:=card_le_card this
 have k:=z31 hinj c;have l:b≠ b1:=(z33 hA hinj j hb).symm;have n:b1≠ b2:=(z33 hA hinj j hb1).symm;have o:b2≠ b:=fun h=>z33 hA hinj j hb2 (hcyc.trans h.symm);have p:x≠ x1:=(z33 hA hinj j hx).symm;have hx12:x1≠ x2:=(z33 hA hinj j hx1).symm
 have hx20:x2≠ x:=fun h=>by
  exact absurd h (by
   have q:x1≠ b∧x1≠ b1∧x1≠ b2:=
    ⟨fun h' =>hx_ne.2.2 (k f e (h'.trans hcyc.symm)),
     fun h' =>hx_ne.1 (k f a h'),
     fun h' =>hx_ne.2.1 (k f d h')⟩
   have hsum_tri:b+b1+b2=3*c:=by
    have e1:b1=2*b - c:=rfl;have e2:b2=2*b1 - c:=rfl;have e3:2*b2 - c=b:=hcyc
    linear_combination e3 - e2 - e1
   intro he
   have r:x+x1=2*c:=by
    have e1:x1=2*x - c:=rfl;have e2:2*x1 - c=x:=he
    linear_combination e2 - e1
   let S:Finset (ZMod M):={x,x1,b,b1,b2}
   have s:S⊆A:=fun z hz=>by simp[S] at hz;rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
   have t:#S=5:=by
    rw[card_insert_of_notMem (by simp[p,hx_ne.1,hx_ne.2.1,hx_ne.2.2]),
     card_insert_of_notMem (by simp[q.1,q.2.1,q.2.2]),
     card_insert_of_notMem (by simp[l,o.symm]),
     card_insert_of_notMem (by simp[n]),card_singleton]
   let m0:ZMod M→ℕ:=fun z=>(if z=b then 3 else 0)+(if z=b1 then 2 else 0)
   refine z34 hA s m0 (fun z hz=>by simp[m0,S] at hz ⊢;tauto) ?_ ?_ (w:=x) (by simp[S]) (by simp[m0,hx_ne.1,hx_ne.2.1])
   · rw[sum_add_distrib,show ∑ z∈S,(if z=b then 3 else 0)=3 by simp[S],
      show ∑ z∈S,(if z=b1 then 2 else 0)=2 by simp[S],t]
   · have u: ∑ z∈S,(m0 z:ZMod M)*z=(∑ z∈S,if z=b then 3*z else 0)+ ∑ z∈S,if z=b1 then 2*z else 0:=by
      rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m0];push_cast;split_ifs <;> ring
     rw[u,show ∑ z∈S,(if z=b then (3:ZMod M)*z else 0)=3*b by simp[S],
      show ∑ z∈S,(if z=b1 then (2:ZMod M)*z else 0)=2*b1 by simp[S]]
     dsimp[S]
     rw[sum_insert (by simp[p,hx_ne.1,hx_ne.2.1,hx_ne.2.2]),
      sum_insert (by simp[q.1,q.2.1,q.2.2]),
      sum_insert (by simp[l,o.symm]),
      sum_insert (by simp[n]),sum_singleton]
     have e1:b1=2*b - c:=rfl;have e2:b2=2*b1 - c:=rfl
     linear_combination -e1 - e2 - r)
 have v:x1≠ b∧x1≠ b1∧x1≠ b2:=
  ⟨fun h=>hx_ne.2.2 (k f e (h.trans hcyc.symm)),
   fun h=>hx_ne.1 (k f a h),
   fun h=>hx_ne.2.1 (k f d h)⟩
 have y:x2≠ b∧x2≠ b1∧x2≠ b2:=
  ⟨fun h=>v.2.2 (k g e (h.trans hcyc.symm)),
   fun h=>v.1 (k g a h),
   fun h=>v.2.1 (k g d h)⟩
 let S:Finset (ZMod M):={b,b1,b2,x2}
 have s:S⊆A:=fun z hz=>by simp[S] at hz;rcases hz with rfl | rfl | rfl | rfl <;> assumption
 have t:#S=4:=by
  rw[card_insert_of_notMem (by simp[l,o.symm,y.1.symm]),
   card_insert_of_notMem (by simp[n,y.2.1.symm]),
   card_insert_of_notMem (by simp[y.2.2.symm]),card_singleton]
 let m:ZMod M→ℕ:=fun z=>if z=x then 4 else 0
 have hmc: ∑ z∈A,m z=#S:=by rw[show ∑ z∈A,m z=4 by simp[m,f],t]
 have hms: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈S,z:=by
  rw[show ∑ z∈A,(m z:ZMod M)*z=4*x by simp[m,f]];dsimp[S]
  rw[sum_insert (by simp[l,o.symm,y.1.symm]),
   sum_insert (by simp[n,y.2.1.symm]),
   sum_insert (by simp[y.2.2.symm]),sum_singleton]
  have e1:b1=2*b - c:=rfl;have e2:b2=2*b1 - c:=rfl;have e3:2*b2 - c=b:=hcyc;have f1:x1=2*x - c:=rfl;have f2:x2=2*x1 - c:=rfl
  linear_combination -e3+e2+e1 - f2 - 2*f1
 have hd:=z1 hA s m hmc hms x f;simp[m] at hd;split_ifs at hd <;> omega
lemma z36 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c b y:ZMod M}
 (hb:b∈dom A c) (hb1:stepMap c b∈dom A c) (hb2:stepMap c (stepMap c b)∈dom A c)
 (hbcyc:stepMap c (stepMap c (stepMap c b))=b)
 (hy:y∈dom A c) (hy1:stepMap c y∈dom A c) (hy2:stepMap c (stepMap c y)∈dom A c)
 (hycyc:stepMap c (stepMap c (stepMap c y))=y)
 (hy_ne:y≠ b∧y≠ stepMap c b∧y≠ stepMap c (stepMap c b)):False:=by
 have e:=(mem_filter.mp hb).1;have f:=(mem_filter.mp hy).1;have hb1A:=(mem_filter.mp hb1).1;have hb2A:=(mem_filter.mp hb2).1;have hy1A:=(mem_filter.mp hy1).1;have hy2A:=(mem_filter.mp hy2).1
 have g:2≤#(dom A c):=by
  have:({b,y}:Finset (ZMod M))⊆dom A c:=fun z hz=>by simp at hz;rcases hz with rfl | rfl <;> assumption
  calc 2=#({b,y}:Finset (ZMod M)):=(Finset.card_pair hy_ne.1.symm).symm
    _≤ _:=card_le_card this
 have j:7*(b - c)=0:=by
  have e1:stepMap c b=2*b - c:=rfl;have e2:stepMap c (stepMap c b)=2*stepMap c b - c:=rfl;have e3:2*stepMap c (stepMap c b) - c=b:=hbcyc
  linear_combination -4*e1 - 2*e2+e3
 have k:7*(y - c)=0:=by
  have e1:stepMap c y=2*y - c:=rfl;have e2:stepMap c (stepMap c y)=2*stepMap c y - c:=rfl;have e3:2*stepMap c (stepMap c y) - c=y:=hycyc
  linear_combination -4*e1 - 2*e2+e3
 have l:b - c≠0:=fun h=>z32 hA hinj g (by convert e using 1;linear_combination -h)
 have n:y - c≠0:=fun h=>z32 hA hinj g (by convert f using 1;linear_combination -h)
 have o:∃ u∈({b,stepMap c b,stepMap c (stepMap c b)}:Finset (ZMod M)),
  ∃ v∈({y,stepMap c y,stepMap c (stepMap c y)}:Finset (ZMod M)),u+v=2*c:=by
  have hMpos:0< M:=Nat.pos_of_ne_zero (NeZero.ne M)
  have h7:7∣M:=by
   by_contra hnd
   have p:M∣7*(b - c).val:=(ZMod.natCast_eq_zero_iff _ M).mp (by push_cast;rw[ZMod.natCast_zmod_val];exact j)
   have r:Nat.Coprime M 7:=((by decide:Nat.Prime 7).coprime_iff_not_dvd.mpr hnd).symm
   exact l (by rw[← ZMod.natCast_zmod_val (b - c),Nat.eq_zero_of_dvd_of_lt (r.dvd_of_dvd_mul_left p) (ZMod.val_lt _)];simp)
  rcases h7 with ⟨q,hMq⟩
  have s:∀ d:ZMod M,7*d=0→ d≠0→∃ t:ℕ,1≤ t∧t≤6∧d=(t:ZMod M)*(q:ZMod M):=fun d hd hd0=>by
   have p:M∣7*d.val:=(ZMod.natCast_eq_zero_iff _ M).mp (by push_cast;rw[ZMod.natCast_zmod_val];exact hd)
   rcases p with ⟨t,ht⟩;have hlt:=ZMod.val_lt d
   have ht_lt:t<7:=by nlinarith
   have ha:d.val=t*q:=by nlinarith
   have ht1:1≤ t:=by
    by_contra h
    have ht0:t=0:=by omega
    rw[ht0] at ha
    exact hd0 (by rw[← ZMod.natCast_zmod_val d,ha];simp)
   refine ⟨t,ht1,by omega,?_⟩;rw[← ZMod.natCast_zmod_val d,ha,Nat.cast_mul]
  rcases s (b - c) j l with ⟨tb,htb1,htb6,htb_eq⟩;rcases s (y - c) k n with ⟨ty,hty1,hty6,hty_eq⟩
  have hf:(7:ZMod M)*(q:ZMod M)=0:=by
   have:((7*q:ℕ):ZMod M)=0:=by rw[← hMq];simp
   push_cast at this;exact this
  have hg:stepMap c b - c=2*(b - c):=by unfold stepMap;ring
  have hh:stepMap c (stepMap c b) - c=4*(b - c):=by unfold stepMap;ring
  have hi:stepMap c y - c=2*(y - c):=by unfold stepMap;ring
  have hj:stepMap c (stepMap c y) - c=4*(y - c):=by unfold stepMap;ring
  have hk:∀ (s1 s2:ℕ),(s1*tb+s2*ty) % 7=0→
   ∀ u v:ZMod M,(u - c=(s1:ZMod M)*(b - c))→(v - c=(s2:ZMod M)*(y - c))→ u+v=2*c:=
   fun s1 s2 hmod u v hu hv=>by
    have hd:∃ m:ℕ,s1*tb+s2*ty=7*m:=⟨(s1*tb+s2*ty) / 7,by omega⟩
    rcases hd with ⟨m,hm⟩
    have hz:((s1*tb+s2*ty:ℕ):ZMod M)*(q:ZMod M)=0:=by
     rw[hm];push_cast;linear_combination (m:ZMod M)*hf
    push_cast at hz
    linear_combination hu+hv+(s1:ZMod M)*htb_eq+(s2:ZMod M)*hty_eq+hz
  have hl:(tb+ty) % 7=0∨(2*tb+ty) % 7=0∨(4*tb+ty) % 7=0∨
   (tb+2*ty) % 7=0∨(tb+4*ty) % 7=0∨
   ty=(1*tb) % 7∨ty=(2*tb) % 7∨ty=(4*tb) % 7:=by
   have hn:∀ a b:ℕ,1≤ a→ a≤6→1≤ b→ b≤6→
    (a+b) % 7=0∨(2*a+b) % 7=0∨(4*a+b) % 7=0∨
    (a+2*b) % 7=0∨(a+4*b) % 7=0∨
    b=(1*a) % 7∨b=(2*a) % 7∨b=(4*a) % 7:=by
    intro a b ha1 ha6 hb1 hb6
    interval_cases a <;> interval_cases b <;> omega
   exact hn tb ty htb1 htb6 hty1 hty6
  rcases hl with h | h | h | h | h | h | h | h
  · exact ⟨b,by simp,y,by simp,hk 1 1 (by simpa using h) b y (by simp) (by simp)⟩
  · exact ⟨stepMap c b,by simp,y,by simp,hk 2 1 (by simpa using h) _ y (by simpa using hg) (by simp)⟩
  · exact ⟨stepMap c (stepMap c b),by simp,y,by simp,hk 4 1 (by simpa using h) _ y (by simpa using hh) (by simp)⟩
  · exact ⟨b,by simp,stepMap c y,by simp,hk 1 2 (by simpa using h) b _ (by simp) (by simpa using hi)⟩
  · exact ⟨b,by simp,stepMap c (stepMap c y),by simp,hk 1 4 (by simpa using h) b _ (by simp) (by simpa using hj)⟩
  · exfalso;have hd:∃ m:ℕ,1*tb=7*m+ty:=⟨1*tb / 7,by omega⟩
    rcases hd with ⟨m,hm⟩
    have ho:((1*tb:ℕ):ZMod M)*(q:ZMod M)=(ty:ZMod M)*(q:ZMod M):=by rw[hm];push_cast;linear_combination (m:ZMod M)*hf
    push_cast at ho;exact hy_ne.1 (by linear_combination hty_eq - ho - htb_eq)
  · exfalso;have hd:∃ m:ℕ,2*tb=7*m+ty:=⟨2*tb / 7,by omega⟩
    rcases hd with ⟨m,hm⟩
    have ho:((2*tb:ℕ):ZMod M)*(q:ZMod M)=(ty:ZMod M)*(q:ZMod M):=by rw[hm];push_cast;linear_combination (m:ZMod M)*hf
    push_cast at ho;exact hy_ne.2.1 (by linear_combination hty_eq - ho - 2*htb_eq - hg)
  · exfalso;have hd:∃ m:ℕ,4*tb=7*m+ty:=⟨4*tb / 7,by omega⟩
    rcases hd with ⟨m,hm⟩
    have ho:((4*tb:ℕ):ZMod M)*(q:ZMod M)=(ty:ZMod M)*(q:ZMod M):=by rw[hm];push_cast;linear_combination (m:ZMod M)*hf
    push_cast at ho;exact hy_ne.2.2 (by linear_combination hty_eq - ho - 4*htb_eq - hh)
 rcases o with ⟨u,hu,v,hv,huv_sum⟩
 have hp:∀ z∈({b,stepMap c b,stepMap c (stepMap c b)}:Finset (ZMod M)),z∈A:=fun z hz=>by
  simp at hz;rcases hz with rfl | rfl | rfl <;> assumption
 have hq:∀ z∈({y,stepMap c y,stepMap c (stepMap c y)}:Finset (ZMod M)),z∈A:=fun z hz=>by
  simp at hz;rcases hz with rfl | rfl | rfl <;> assumption
 set u':=stepMap c u;set v':=stepMap c v
 have hr:∀ z∈({b,stepMap c b,stepMap c (stepMap c b)}:Finset (ZMod M)),stepMap c z∈({b,stepMap c b,stepMap c (stepMap c b)}:Finset (ZMod M)):=fun z hz=>by
  simp at hz;rcases hz with rfl | rfl | rfl
  · simp
  · simp
  · simp[hbcyc]
 have hs:∀ z∈({y,stepMap c y,stepMap c (stepMap c y)}:Finset (ZMod M)),stepMap c z∈({y,stepMap c y,stepMap c (stepMap c y)}:Finset (ZMod M)):=fun z hz=>by
  simp at hz;rcases hz with rfl | rfl | rfl
  · simp
  · simp
  · simp[hycyc]
 have hw:=hr u hu;have hx:=hs v hv
 have haa:u≠ u':=by
  have:u∈dom A c:=by simp at hu;rcases hu with rfl | rfl | rfl <;> assumption
  exact (z33 hA hinj g this).symm
 have hab:Disjoint ({b,stepMap c b,stepMap c (stepMap c b)}:Finset (ZMod M)) {y,stepMap c y,stepMap c (stepMap c y)}:=by
  refine disjoint_left.mpr fun z hz1 hz2=>?_;simp only[mem_insert,mem_singleton] at hz1 hz2;have hac:∀ t,t∈({b,stepMap c b,stepMap c (stepMap c b)}:Finset (ZMod M))→ stepMap c t∈({b,stepMap c b,stepMap c (stepMap c b)}:Finset (ZMod M)):=hr;rcases hz2 with rfl | rfl | rfl
  · rcases hz1 with h | h | h <;> [exact hy_ne.1 h;exact hy_ne.2.1 h;exact hy_ne.2.2 h]
  · have:=hac (stepMap c y) (by simp[hz1]);have:=hac (stepMap c (stepMap c y)) (by simp[this])
    rw[hycyc] at this;simp at this;rcases this with h | h | h <;> [exact hy_ne.1 h;exact hy_ne.2.1 h;exact hy_ne.2.2 h]
  · have:=hac (stepMap c (stepMap c y)) (by simp[hz1]);rw[hycyc] at this
    simp at this;rcases this with h | h | h <;> [exact hy_ne.1 h;exact hy_ne.2.1 h;exact hy_ne.2.2 h]
 have had:u≠ v:=fun h=>disjoint_left.mp hab hu (h ▸ hv)
 have hae:u' ≠ v:=fun h=>disjoint_left.mp hab hw (show u' ∈_ by rw[h];exact hv)
 have haf:u≠ v':=fun h=>disjoint_left.mp hab hu (h ▸ hx)
 have hag:u' ≠ v':=fun h=>disjoint_left.mp hab hw (show u' ∈_ by rw[h];exact hx)
 have hah:v≠ v':=by
  have:v∈dom A c:=by simp at hv;rcases hv with rfl | rfl | rfl <;> assumption
  exact (z33 hA hinj g this).symm
 have hai:u' +v' =2*c:=by unfold u' v' stepMap;linear_combination 2*huv_sum
 have haj:({u,v,u',v'}:Finset (ZMod M))⊆A:=fun z hz=>by
  simp at hz;rcases hz with rfl | rfl | rfl | rfl
  · exact hp _ hu
  · exact hq _ hv
  · exact hp _ hw
  · exact hq _ hx
 have hSc:#({u,v,u',v'}:Finset (ZMod M))=4:=by
  rw[card_insert_of_notMem (by simp[had,haa,haf]),
   card_insert_of_notMem (by simp[hae.symm,hah]),
   card_insert_of_notMem (by simp[hag]),card_singleton]
 let m0:ZMod M→ℕ:=fun z=>(if z=u then 2 else 0)+(if z=v then 2 else 0)
 refine z34 hA haj m0 (fun z hz=>by simp[m0] at hz ⊢;tauto) ?_ ?_ (w:=u') (by simp) (by simp[m0,haa.symm,hae])
 · rw[sum_add_distrib,show ∑ z∈({u,v,u',v'}:Finset (ZMod M)),(if z=u then 2 else 0)=2 by simp,
    show ∑ z∈({u,v,u',v'}:Finset (ZMod M)),(if z=v then 2 else 0)=2 by simp,hSc]
 · have hrw: ∑ z∈({u,v,u',v'}:Finset (ZMod M)),(m0 z:ZMod M)*z=
    (∑ z∈({u,v,u',v'}:Finset (ZMod M)),if z=u then 2*z else 0)+
    ∑ z∈({u,v,u',v'}:Finset (ZMod M)),if z=v then 2*z else 0:=by
    rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m0];push_cast;split_ifs <;> ring
   rw[hrw,show ∑ z∈({u,v,u',v'}:Finset (ZMod M)),(if z=u then (2:ZMod M)*z else 0)=2*u by simp,
    show ∑ z∈({u,v,u',v'}:Finset (ZMod M)),(if z=v then (2:ZMod M)*z else 0)=2*v by simp,
    sum_insert (by simp[had,haa,haf]),
    sum_insert (by simp[hae.symm,hah]),
    sum_insert (by simp[hag]),sum_singleton]
   linear_combination huv_sum - hai
def No4Dist {M:ℕ} (A:Finset (ZMod M)):Prop:=
 ∀ c:ZMod M,∀ x∈dom A c,
  ¬(2*x - c∈dom A c∧4*x - 3*c∈dom A c∧8*x - 7*c∈A∧
   4*x - 3*c≠ x∧8*x - 7*c≠ x)
lemma z37 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c b:ZMod M} (h6:#(dom A c)=6)
 (hb:b∈dom A c) (hb1:stepMap c b∈dom A c) (hb2:stepMap c (stepMap c b)∈dom A c)
 (hcyc:stepMap c (stepMap c (stepMap c b))=b):False:=by
 set b1:=stepMap c b;set b2:=stepMap c b1
 have hbA:=(mem_filter.mp hb).1;have hb1A:=(mem_filter.mp hb1).1;have hb2A:=(mem_filter.mp hb2).1;have a:=z31 hinj c
 have d:b≠ b1:=(z33 hA hinj (by omega) hb).symm
 have e:b1≠ b2:=(z33 hA hinj (by omega) hb1).symm
 have f:b2≠ b:=fun h=>z33 hA hinj (by omega) hb2 (hcyc.trans h.symm)
 let R:=dom A c\{b,b1,b2}
 have g:({b,b1,b2}:Finset (ZMod M))⊆dom A c:=fun z hz=>by
  simp at hz;rcases hz with rfl | rfl | rfl <;> assumption
 have j:#({b,b1,b2}:Finset (ZMod M))=3:=by
  rw[card_insert_of_notMem (by simp[d,f.symm]),Finset.card_pair e]
 have k:#R=3:=by
  have l:=card_sdiff_add_card_eq_card g;rw[h6,j] at l;dsimp only[R];omega
 rcases Finset.card_eq_three.mp k with ⟨x,y,z,hxy,hxz,hyz,hReq⟩
 have m:x∈R:=by rw[hReq];simp
 have n:y∈R:=by rw[hReq];simp
 have o:z∈R:=by rw[hReq];simp
 have p:=(mem_sdiff.mp m).1;have q:=(mem_sdiff.mp m).2;have r:=(mem_sdiff.mp n).1;have s:=(mem_sdiff.mp n).2;have t:=(mem_sdiff.mp o).1;have u:=(mem_sdiff.mp o).2;simp only[mem_insert,mem_singleton,not_or] at q s u;have v:=(mem_filter.mp p).1;have ha:=(mem_filter.mp r).1;have hc:=(mem_filter.mp t).1
 set x':=stepMap c x;set y':=stepMap c y;set z':=stepMap c z
 have hx'A:x' ∈A:=(mem_filter.mp p).2;have hy'A:y' ∈A:=(mem_filter.mp r).2;have hz'A:z' ∈A:=(mem_filter.mp t).2;have hx'nD:x' ∉dom A c:=fun h=>z35 hA hinj hb hb1 hb2 hcyc p q h;have hy'nD:y' ∉dom A c:=fun h=>z35 hA hinj hb hb1 hb2 hcyc r s h;have hz'nD:z' ∉dom A c:=fun h=>z35 hA hinj hb hb1 hb2 hcyc t u h;have hd:x' ≠ y':=fun h=>hxy (a v ha h);have he:x' ≠ z':=fun h=>hxz (a v hc h);have hf:y' ≠ z':=fun h=>hyz (a ha hc h);have hg:Disjoint (dom A c) ({x',y',z'}:Finset (ZMod M)):=
  disjoint_right.mpr fun w hw=>by
   simp only[mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl <;> assumption
 let S:Finset (ZMod M):=dom A c∪{x',y',z'}
 have hSA:S⊆A:=union_subset (filter_subset _ _) (fun w hw=>by
  simp only[mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl <;> assumption)
 have hSc:#S=9:=by
  rw[card_union_of_disjoint hg,h6,
   card_insert_of_notMem (by simp[hd,he]),Finset.card_pair hf]
 have hj:dom A c={b,b1,b2,x,y,z}:=by
  have:=Finset.sdiff_union_of_subset g
  rw[← this];change R∪{b,b1,b2}={b,b1,b2,x,y,z};rw[hReq];ext w
  constructor
  · intro hw
    simp only[mem_union,mem_insert,mem_singleton] at hw ⊢;rcases hw with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp
  · intro hw
    simp only[mem_union,mem_insert,mem_singleton] at hw ⊢;rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
 have hk: ∑ w∈S,w=b+b1+b2+x+y+z+x' +y' +z':=by
  rw[sum_union hg,hj,
   sum_insert (by simp[d,f.symm,Ne.symm q.1,Ne.symm s.1,Ne.symm u.1]),
   sum_insert (by simp[e,Ne.symm q.2.1,Ne.symm s.2.1,Ne.symm u.2.1]),
   sum_insert (by simp[Ne.symm q.2.2,Ne.symm s.2.2,Ne.symm u.2.2]),
   sum_insert (by simp[hxy,hxz]),sum_pair hyz,
   sum_insert (by simp[hd,he]),sum_pair hf];ring
 let m0:ZMod M→ℕ:=fun w=>(if w=x then 3 else 0)+(if w=y then 3 else 0)+(if w=z then 3 else 0)
 have hl:x∈S:=Finset.mem_union_left _ p;have hm:y∈S:=Finset.mem_union_left _ r;have hn:z∈S:=Finset.mem_union_left _ t
 refine z34 hA hSA m0 (fun w hw=>by
  have:w≠ x∧w≠ y∧w≠ z:=⟨fun h=>hw (h ▸ hl),fun h=>hw (h ▸ hm),fun h=>hw (h ▸ hn)⟩
  simp[m0,this]) ?_ ?_ (w:=b) (Finset.mem_union_left _ hb) (by simp[m0,Ne.symm q.1,Ne.symm s.1,Ne.symm u.1])
 · rw[sum_add_distrib,sum_add_distrib,
    show ∑ w∈S,(if w=x then 3 else 0)=3 by simp[hl],
    show ∑ w∈S,(if w=y then 3 else 0)=3 by simp[hm],
    show ∑ w∈S,(if w=z then 3 else 0)=3 by simp[hn],hSc]
 · have hrw: ∑ w∈S,(m0 w:ZMod M)*w=
    (∑ w∈S,if w=x then 3*w else 0)+(∑ w∈S,if w=y then 3*w else 0)+ ∑ w∈S,if w=z then 3*w else 0:=by
    rw[← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun w _ => by dsimp[m0];push_cast;split_ifs <;> ring
   rw[hrw,show ∑ w∈S,(if w=x then (3:ZMod M)*w else 0)=3*x by simp[hl],
    show ∑ w∈S,(if w=y then (3:ZMod M)*w else 0)=3*y by simp[hm],
    show ∑ w∈S,(if w=z then (3:ZMod M)*w else 0)=3*z by simp[hn],hk]
   have e1:b1=2*b - c:=rfl;have e2:b2=2*b1 - c:=rfl;have e3:2*b2 - c=b:=hcyc;have fx:x' =2*x - c:=rfl;have fy:y' =2*y - c:=rfl;have fz:z' =2*z - c:=rfl
   linear_combination -e3+e2+e1 - fx - fy - fz
lemma dom_step3_is_tri {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hno4:No4Dist A)
 {c b:ZMod M} (h4:4≤#(dom A c))
 (hb:b∈dom A c) (hb1:stepMap c b∈dom A c) (hb2:stepMap c (stepMap c b)∈dom A c) :
 stepMap c (stepMap c (stepMap c b))=b:=by
 by_contra hne
 have a:4*b - 3*c≠ b:=by
  have:=dom_no_twocycle_ge4 hA hinj h4 hb hb1
  intro h;apply this;unfold stepMap;linear_combination h
 have d:8*b - 7*c≠ b:=fun h=>hne (by unfold stepMap;linear_combination h)
 have e:2*b - c=stepMap c b:=rfl
 have f:4*b - 3*c=stepMap c (stepMap c b):=by unfold stepMap;ring
 have g:8*b - 7*c=stepMap c (stepMap c (stepMap c b)):=by unfold stepMap;ring
 exact hno4 c b hb ⟨e ▸ hb1,f ▸ hb2,g ▸ (mem_filter.mp hb2).2,a,d⟩
def isTriStep {M:ℕ} (A:Finset (ZMod M)) (c b:ZMod M):Prop:=
 b∈dom A c∧stepMap c b∈dom A c∧stepMap c (stepMap c b)∈dom A c∧
  stepMap c (stepMap c (stepMap c b))=b
def z38 {M:ℕ} (A:Finset (ZMod M)) (c b:ZMod M):Prop:=
 b∈dom A c∧stepMap c b∈dom A c∧¬isTriStep A c b∧¬∃ z∈dom A c,stepMap c z=b
def z39 {M:ℕ} (A:Finset (ZMod M)) (c b:ZMod M):Prop:=
 b∈dom A c∧stepMap c b∉dom A c∧∃ z∈dom A c,stepMap c z=b
def z3a {M:ℕ} (A:Finset (ZMod M)) (c b:ZMod M):Prop:=
 b∈dom A c∧stepMap c b∉dom A c∧¬∃ z∈dom A c,stepMap c z=b
lemma z3b {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hno4:No4Dist A)
 {c b:ZMod M} (h4:4≤#(dom A c)) (hb:b∈dom A c) :
 isTriStep A c b∨z38 A c b∨z39 A c b∨z3a A c b:=by
 by_cases h1:stepMap c b∈dom A c
 · by_cases h2:stepMap c (stepMap c b)∈dom A c
   · left;exact ⟨hb,h1,h2,dom_step3_is_tri hA hinj hno4 h4 hb h1 h2⟩
   · by_cases hp:∃ z∈dom A c,stepMap c z=b
     · exfalso
       rcases hp with ⟨z,hz,hzb⟩
       have a:=dom_step3_is_tri hA hinj hno4 h4 hz (hzb.symm ▸ hb) (by rw[hzb];exact h1)
       rw[hzb] at a;exact h2 (a.symm ▸ hz)
     · right;left;exact ⟨hb,h1,fun ht=>h2 ht.2.2.1,hp⟩
 · by_cases hp:∃ z∈dom A c,stepMap c z=b
   · right;right;left;exact ⟨hb,h1,hp⟩
   · right;right;right;exact ⟨hb,h1,hp⟩
lemma z3c {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 (h2:2≤#(dom A (z30 b a))) :
 let c:=z30 b a
 let D:=dom A c
 let excl:=({b,a}:Finset (ZMod M))∪D.filter (fun z=>stepMap c z=b);
 #(helpers A b a)=#(D\excl):=by
 intro c D excl;have d:c∉A:=z32 hA hinj h2;have e:Finset.card (D\excl)=#(helpers A b a):=
  Finset.card_bij (fun z _ => stepMap c z)
   (fun z hz=>by
    have ⟨p,hzne⟩:=mem_sdiff.mp hz;have f:=(mem_filter.mp p).1;have g:=(mem_filter.mp p).2
    have j:z≠ b:=fun h=>hzne (Finset.mem_union_left _ (by simp[h]))
    have k:z≠ a:=fun h=>hzne (Finset.mem_union_left _ (by simp[h]))
    have l:stepMap c z≠ b:=fun h=>hzne (Finset.mem_union_right _ (mem_filter.mpr ⟨p,h⟩))
    have m:stepMap c z≠ a:=fun h=>j (z31 hinj c f hbA (by dsimp only[c,stepMap,z30] at h ⊢;linear_combination h))
    have n:stepMap c z≠ z:=fun h=>d ((show z=c by unfold stepMap at h;linear_combination h) ▸ f)
    exact mem_filter.mpr ⟨g,l,m,z,f,j,k,n.symm,by dsimp only[c,stepMap,z30];ring⟩)
   (fun z1 h1 z2 h2' he=>z31 hinj c
    (mem_filter.mp (mem_sdiff.mp h1).1).1
    (mem_filter.mp (mem_sdiff.mp h2').1).1 he)
   (fun u hu=>by
    have ⟨_,l,m,z,f,j,k,hzu,heq⟩:=mem_filter.mp hu
    have o:stepMap c z=u:=by dsimp only[c,stepMap,z30];linear_combination -heq
    have p:z∈D:=mem_filter.mpr ⟨f,by change 2*z - c∈A;change 2*z - c=u at o;rw[o];exact (mem_filter.mp hu).1⟩
    refine ⟨z,mem_sdiff.mpr ⟨p,fun h=>?_⟩,o⟩;rcases mem_union.mp h with h1 | h2'
    · simp at h1;rcases h1 with rfl | rfl <;> [exact j rfl;exact k rfl]
    · exact l (o.symm.trans (mem_filter.mp h2').2))
 exact e.symm
lemma z3d {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hno4:No4Dist A)
 {c b:ZMod M} (h4:4≤#(dom A c)) (hb:b∈dom A c) :
 let a:=stepMap c b
 (isTriStep A c b→#(helpers A b a)=#(dom A c) - 3)∧
 (z38 A c b→#(helpers A b a)=#(dom A c) - 2)∧
 (z39 A c b→#(helpers A b a)=#(dom A c) - 2)∧
 (z3a A c b→#(helpers A b a)=#(dom A c) - 1):=by
 intro a;have d:=(mem_filter.mp hb).1;have e:=(mem_filter.mp hb).2
 have f:b≠ a:=(z33 hA hinj (by omega) hb).symm
 have hctr:z30 b a=c:=by unfold z30;dsimp[a,stepMap];ring
 have g:=z3c hA hinj d e f (by rw[show z30 b (2*b - c)=c by unfold z30;ring];omega)
 dsimp only at g
 rw[show z30 b (2*b - c)=c by unfold z30;ring] at g
 set D:=dom A c
 set P:=D.filter (fun z=>stepMap c z=b)
 have hP_le1:#P≤1:=card_le_one.mpr fun z1 h1 z2 h2=>
  z31 hinj c (mem_filter.mp (mem_filter.mp h1).1).1
   (mem_filter.mp (mem_filter.mp h2).1).1
   ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
 have hP_disj_b:b∉P:=fun h=>z33 hA hinj (show 2≤#(dom A c) by have h4':4≤#(dom A c):=h4;omega) hb (mem_filter.mp h).2
 have hP_disj_a:a∉P:=fun h=>by
  have h2:stepMap c (stepMap c b)=b:=(mem_filter.mp h).2;exact dom_no_twocycle_ge4 hA hinj h4 hb (mem_filter.mp h).1 h2
 have j:#(D∩({b,a}∪P))=1+(if a∈D then 1 else 0)+#P:=by
  have k:Disjoint (D∩{b,a}) P:=disjoint_right.mpr fun z hz h=>by
   have ⟨_,hba' ⟩:=mem_inter.mp h;simp at hba';rcases hba' with rfl | rfl <;> contradiction
  have l:P⊆D:=filter_subset _ _
  have m:D∩({b,a}∪P)=(D∩{b,a})∪P:=by
   ext z;simp only[mem_inter,mem_union];exact ⟨fun ⟨hD,h⟩=>h.elim (fun h1=>Or.inl ⟨hD,h1⟩) Or.inr,
    fun h=>h.elim (fun ⟨hD,h1⟩=>⟨hD,Or.inl h1⟩) (fun hP=>⟨l hP,Or.inr hP⟩)⟩
  rw[m,card_union_of_disjoint k]
  have hba_c:#(D∩{b,a})=1+if a∈D then 1 else 0:=by
   by_cases s:a∈D
   · rw[if_pos s,show D∩{b,a}={b,a} by ext z;simp only[mem_inter,mem_insert,mem_singleton];exact ⟨(·.2),fun h=>h.elim (fun h=>⟨h ▸ hb,Or.inl h⟩) (fun h=>⟨h ▸ s,Or.inr h⟩)⟩,Finset.card_pair f]
   · rw[if_neg s,show D∩{b,a}={b} by ext z;simp only[mem_inter,mem_insert,mem_singleton];exact ⟨fun ⟨hD,h⟩=>h.elim id (fun h=>absurd (h ▸ hD) s),fun h=>⟨h ▸ hb,Or.inl h⟩⟩,card_singleton]
  omega
 have n:#(D\({b,a}∪P))=#D - #(D∩({b,a}∪P)):=by
  have:=Finset.card_sdiff_add_card_inter D ({b,a}∪P);omega
 refine ⟨fun ht=>?_,fun hf=>?_,fun hl=>?_,fun hi=>?_⟩
 · have o:#P=1:=by
    have p:stepMap c a∈P:=mem_filter.mpr ⟨ht.2.2.1,ht.2.2.2⟩
    have:=card_pos.mpr ⟨_,p⟩;omega
   have q:#(helpers A b a)=#(D\({b,a}∪P)):=g;rw[q,n,j,if_pos ht.2.1,o]
 · have r:#P=0:=card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun z hz=>hf.2.2.2 ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩);have q:#(helpers A b a)=#(D\({b,a}∪P)):=g;rw[q,n,j,if_pos hf.2.1,r]
 · have o:#P=1:=by
    rcases hl.2.2 with ⟨z,hzD,hzb⟩;have p:z∈P:=mem_filter.mpr ⟨hzD,hzb⟩
    have:=card_pos.mpr ⟨z,p⟩;omega
   have q:#(helpers A b a)=#(D\({b,a}∪P)):=g;rw[q,n,j,if_neg hl.2.1,o]
 · have r:#P=0:=card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun z hz=>hi.2.2 ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩);have q:#(helpers A b a)=#(D\({b,a}∪P)):=g;rw[q,n,j,if_neg hi.2.1,r]
lemma z3e {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a z:ZMod M} (hbA:b∈A) (haA:a∈A) (hzA:z∈A) (hba:b≠ a) (hzb:z≠ b) (hza:z≠ a)
 (h3b:3*b=2*z+a)
 {r:SRow (ZMod M)} (hr:r∈higherExch A b a):exchType b a r≠0:=fun ht0=>by
 have c:=(mem_filter.mp hr).1;have ⟨hpr,hdis,_,hlen,hsum⟩:=mem_filter.mp c;have d:=mem_powerset.mp (mem_product.mp hpr).1;have e:=mem_powerset.mp (mem_product.mp hpr).2;have ⟨hb_nQ,ha_nP⟩:=z17 hA hbA haA hba c
 have ⟨hb_nP,ha_nQ⟩:b∉r.1∧a∉r.2:=by unfold exchType at ht0;split_ifs at ht0 <;> first | omega | exact ⟨‹_›,‹_›⟩
 let T:Finset (ZMod M):=insert a (insert b r.2)
 have f:T⊆A:=Finset.insert_subset haA (Finset.insert_subset hbA e)
 have g:#T=#r.1+2:=by
  rw[card_insert_of_notMem (by simp[hba.symm,ha_nQ]),card_insert_of_notMem hb_nQ,hlen]
 let m:ZMod M→ℕ:=fun w=>(if w∈r.1 then 1 else 0)+(if w=z then 2 else 0)
 have j: ∑ w∈A,m w=#T:=by
  have h1: ∑ w∈A,(if w∈r.1 then 1 else 0)=#r.1:=by
   rw[Finset.sum_boole,Nat.cast_id];congr 1;ext w;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>d h
  rw[show ∑ w∈A,m w=(∑ w∈A,if w∈r.1 then 1 else 0)+ ∑ w∈A,if w=z then 2 else 0 by simp only[m,sum_add_distrib],
   h1,show ∑ w∈A,(if w=z then 2 else 0)=2 by simp[hzA],g]
 have k: ∑ w∈A,(m w:ZMod M)*w= ∑ w∈T,w:=by
  have l: ∑ w∈A,(m w:ZMod M)*w=(∑ w∈A,if w∈r.1 then w else 0)+ ∑ w∈A,if w=z then 2*w else 0:=by
   rw[← sum_add_distrib];exact sum_congr rfl fun w _ => by dsimp[m];push_cast;split_ifs <;> ring
  have n: ∑ w∈A,(if w∈r.1 then w else 0)= ∑ w∈r.1,w:=by
   rw[← sum_filter];congr 1;ext w;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>d h
  rw[l,n,show ∑ w∈A,(if w=z then 2*w else 0)=2*z by simp[hzA],
   sum_insert (by simp[hba.symm,ha_nQ]),sum_insert hb_nQ]
  linear_combination hsum - h3b
 have o:=z1 hA f m j k a haA;dsimp[m] at o;simp only[ha_nP,ite_false,hza.symm,zero_add] at o
 have:a∈T:=Finset.mem_insert_self a _
 rw[if_pos this] at o;omega
noncomputable def oriPairs {M:ℕ} (A:Finset (ZMod M)) (m j:ℤ):Finset (ZMod M×ZMod M):=
 A.offDiag.filter fun p=>matchType A p.1 p.2=m∧pairJ A p.1 p.2=j∧(helpers A p.1 p.2).Nonempty
noncomputable def triSteps5 {M:ℕ} [NeZero M] (A:Finset (ZMod M)):ℕ:=
 ((Finset.univ:Finset (ZMod M)).filter fun c=>#(dom A c)=5).sum fun c=>
  #((dom A c).filter fun b=>isTriStep A c b)
lemma z3f {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A) (hno4:No4Dist A)
 (hcds:(∀ c:ZMod M,#(dom A c)≤6∧(#(dom A c)=6→#((dom A c).filter fun x=>2*x - c∈dom A c)≤2))∧
  (∀ x∈A,#((Finset.univ:Finset (ZMod M)).filter fun c=>3≤#(dom A c)∧x∈dom A c)≤3)∧
  (∀ c e:ZMod M,c≠ e→4≤#(dom A c)→3≤#(dom A e)→ Disjoint (dom A c) (dom A e))∧
  (∀ c e:ZMod M,c≠ e→#(dom A c)=6→(#A,#(dom A e))∈cases62→ False))
 {c b:ZMod M} (h3:3≤#(dom A c)) (hb:b∈dom A c)
 (hH2:2≤#(helpers A b (stepMap c b))) :
 let a:=stepMap c b
 (b,a)∈A.offDiag∧
 pairJ A b a=(#(helpers A b a):ℤ)∧
 (helpers A b a).Nonempty∧
 (a∈dom A c→ matchType A b a=1)∧
 (a∉dom A c→ matchType A b a=-1):=by
 intro a;have d:=(mem_filter.mp hb).1;have f:=(mem_filter.mp hb).2
 have g:b≠ a:=(z33 hA hinj (by omega) hb).symm
 have j:(helpers A b a).Nonempty:=card_pos.mp (Nat.lt_of_lt_of_le (by decide) hH2)
 have k:helpers A a b=∅:=by
  by_contra hj
  have h1:=(z1b hA d f g j (Finset.nonempty_iff_ne_empty.mpr hj)).1;have h2:2≤#(helpers A b (2*b - c)):=hH2;omega
 have l:pairJ A b a=(#(helpers A b a):ℤ):=by
  unfold pairJ;rw[if_neg (fun h=>Finset.not_nonempty_empty (k ▸ h.2)),k,card_empty];simp
 have m:=z1c hA hinj hM hno4 hcds d f g
 have n:matchType A b a=-1∨matchType A b a=1:=by
  change 2≤#(helpers A b a) at hH2;change (matchType A b a,pairJ A b a)∈_ at m;rw[l] at m
  have:(matchType A b a,(#(helpers A b a):ℤ))∈
   ([(-1,-2),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),
    (0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,-2),(2,0)]:List (ℤ×ℤ)):=m
  simp only[List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at this;rcases this with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ |
   ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;>
   first | exact Or.inl h | exact Or.inr h | omega
 refine ⟨mem_offDiag.mpr ⟨d,f,g⟩,l,j,fun haD=>?_,fun ha_nD=>?_⟩
 ·
  set u:=stepMap c a
  have o:u∈A:=(mem_filter.mp haD).2
  have p:u≠ a:=z33 hA hinj (by omega) haD
  have q:(({u},{a}):SRow (ZMod M))∈matchExch A b a:=
   mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr o),
     mem_powerset.mpr (singleton_subset_iff.mpr f)⟩,
     Finset.disjoint_singleton.mpr p,Finset.singleton_nonempty u,by simp,
     by simp only[sum_singleton];dsimp[u,a,stepMap];ring⟩,by simp⟩
  unfold matchType;rw[dif_pos ⟨_,q⟩];rw[card_le_one.mp (z18 hA hinj d f g).2.2 _ (Classical.choose_spec ⟨_,q⟩) _ q]
  have r:u≠ b:=fun h=>by
   have hctr:z30 b a=c:=by unfold z30;dsimp[a,stepMap];ring
   have s:=z3c hA hinj d f g (by rw[show z30 b (2*b - c)=c by unfold z30;ring];omega)
   dsimp only at s
   rw[show z30 b (2*b - c)=c by unfold z30;ring] at s;have t:({b,a}:Finset (ZMod M))⊆dom A c∩(({b,a}:Finset (ZMod M))∪(dom A c).filter fun z=>stepMap c z=b):=
    fun w hw=>by simp at hw;rcases hw with rfl | rfl;exact mem_inter.mpr ⟨hb,Finset.mem_union_left _ (by simp)⟩;exact mem_inter.mpr ⟨haD,Finset.mem_union_left _ (by simp)⟩
   have hsd:=Finset.card_sdiff_add_card_inter (dom A c) (({b,a}:Finset (ZMod M))∪(dom A c).filter fun z=>stepMap c z=b);have y:=card_le_card t;rw[Finset.card_pair g] at y;by_cases h4:4≤#(dom A c)
   · exact dom_no_twocycle_ge4 hA hinj h4 hb haD h
   · have h2:2≤#(helpers A b a):=hH2;have hce':#(helpers A b a)=#(dom A c\({b,a}∪(dom A c).filter fun z=>stepMap c z=b)):=s;omega
  unfold exchType;simp[r.symm]
 · rcases n with hm1 | hm1
   · exact hm1
   · exfalso
     unfold matchType at hm1;by_cases hj:(matchExch A b a).Nonempty
     · rw[dif_pos hj] at hm1
       set r0:=Classical.choose hj
       have ha:=Classical.choose_spec hj;have ⟨hr0F,hc1⟩:=mem_filter.mp ha;have br:=(z18 hA hinj d f g).1 r0 hr0F;have y:#r0.2=1:=br.2.2.2.2.1.symm.trans hc1;rcases card_eq_one.mp hc1 with ⟨u,hu⟩;rcases card_eq_one.mp y with ⟨v,hv⟩
       have hc:exchType b a r0=1:=by exact_mod_cast hm1
       have hd:=(mem_filter.mp hr0F).2.2.2.2;rw[hu,hv,sum_singleton,sum_singleton] at hd;have o:u∈A:=br.1 (hu ▸ Finset.mem_singleton_self u);have hvA:v∈A:=br.2.1 (hv ▸ Finset.mem_singleton_self v);by_cases r:u=b
       ·
        have he:v≠ a:=by unfold exchType at hc;rw[hu,hv] at hc;simp[r] at hc;exact fun h=>by rw[h] at hc;norm_num at hc
        have hE1:=(z19 hA d f g hr0F).1;rcases hE1 with ha_in | t
        · exact he (mem_singleton.mp (hv ▸ ha_in)).symm
        · have hle1:#(helpers A b a)≤1:=by
           have:=card_le_card (hv ▸ t);rwa [card_singleton] at this
          have h2:2≤#(helpers A b a):=hH2;omega
       ·
        have t:#r0.2=1:=y
        have he:v=a:=by
         unfold exchType at hc;rw[hu,hv] at hc
         have hnb:b∉({u}:Finset (ZMod M)):=by simp[Ne.symm r]
         simp only[hnb,ite_false,zero_add,mem_singleton] at hc;by_cases h':a=v
         · exact h'.symm
         · simp[h'] at hc
        rw[he] at hd;have hh:a=2*b - c:=rfl
        have hi:stepMap c a=u:=by unfold stepMap;linear_combination -hd - hh
        exact ha_nD (mem_filter.mpr ⟨f,by change stepMap c a∈A;rw[hi];exact o⟩)
     · rw[dif_neg hj] at hm1;norm_num at hm1
lemma z40 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {m j:ℤ} (hj:2≤ j)
 {b a:ZMod M} (hp:(b,a)∈oriPairs A m j) :
 let c:=z30 b a
 b∈dom A c∧stepMap c b=a∧3≤#(dom A c)∧#(helpers A b a)=j.toNat:=by
 intro c;have ⟨hodd,_,hpj,hHne⟩:=mem_filter.mp hp;have ⟨hbA,haA,hba⟩:=mem_offDiag.mp hodd
 have d:helpers A a b=∅:=by
  by_contra hne
  have h1:=(z1b hA hbA haA hba hHne (Finset.nonempty_iff_ne_empty.mpr hne)).1;unfold pairJ at hpj;rw[if_pos ⟨hHne,Finset.nonempty_iff_ne_empty.mpr hne⟩] at hpj;omega
 have e:#(helpers A b a)=j.toNat:=by
  unfold pairJ at hpj;rw[if_neg (fun h=>Finset.not_nonempty_empty (d ▸ h.2)),d,card_empty] at hpj
  have:(#(helpers A b a):ℤ)=j:=by simpa using hpj
  omega
 have f:b∈dom A c:=mem_filter.mpr ⟨hbA,by convert haA using 1;dsimp[c,z30];ring⟩
 have g:stepMap c b=a:=by unfold stepMap;dsimp[c,z30];ring
 have k:helpers A b a⊆(zb A c).erase a:=fun u hu=>by
  have ⟨huA,_,hua,z,hzA,_,_,_,heq⟩:=mem_filter.mp hu;exact mem_erase.mpr ⟨hua,mem_image.mpr ⟨z,
   mem_filter.mpr ⟨hzA,by convert huA using 1;dsimp[c,z30];linear_combination -heq⟩,
   by dsimp[c,z30];linear_combination -heq⟩⟩
 have l:a∈zb A c:=mem_image.mpr ⟨b,f,g⟩;have n:=card_le_card k;rw[card_erase_of_mem l,zc hinj c] at n
 exact ⟨f,g,by omega,e⟩
lemma z41 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A) (hno4:No4Dist A)
 (hcds:(∀ c:ZMod M,#(dom A c)≤6∧(#(dom A c)=6→#((dom A c).filter fun x=>2*x - c∈dom A c)≤2))∧
  (∀ x∈A,#((Finset.univ:Finset (ZMod M)).filter fun c=>3≤#(dom A c)∧x∈dom A c)≤3)∧
  (∀ c e:ZMod M,c≠ e→4≤#(dom A c)→3≤#(dom A e)→ Disjoint (dom A c) (dom A e))∧
  (∀ c e:ZMod M,c≠ e→#(dom A c)=6→(#A,#(dom A e))∈cases62→ False))
 {m:ℤ} {j:ℕ} (hm:m=-1∨m=1) (hj:2≤ j) :
 #(oriPairs A m j)=
  (Finset.univ:Finset (ZMod M)).sum fun c=>
   #((dom A c).filter fun b=>
    3≤#(dom A c)∧#(helpers A b (stepMap c b))=j∧
    (if m=1 then stepMap c b∈dom A c else stepMap c b∉dom A c)):=by
 let S:=(Finset.univ:Finset (ZMod M)).sigma fun c=>
  (dom A c).filter fun b=>
   3≤#(dom A c)∧#(helpers A b (stepMap c b))=j∧
   (if m=1 then stepMap c b∈dom A c else stepMap c b∉dom A c)
 have d:#S=(Finset.univ:Finset (ZMod M)).sum fun c=>
  #((dom A c).filter fun b=>
   3≤#(dom A c)∧#(helpers A b (stepMap c b))=j∧
   (if m=1 then stepMap c b∈dom A c else stepMap c b∉dom A c)):=card_sigma _ _
 rw[← d];refine Finset.card_bij (fun p _ => ⟨z30 p.1 p.2,p.1⟩)
  (fun ⟨b,a⟩ hp=>by
   have ⟨hbD,hst,h3,hHj⟩:=z40 hA hinj (by omega:(2:ℤ)≤ j) hp
   have f:=(mem_filter.mp hp).2.1
   have g:=z3f hA hinj hM hno4 hcds h3 hbD (by rw[hst,hHj];omega)
   refine mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨hbD,h3,by rw[hst,hHj];simp,?_⟩⟩;rcases hm with rfl | rfl
   · rw[if_neg (by norm_num)];intro n;rw[hst] at n
     have h1:matchType A b (stepMap (z30 b a) b)=1:=g.2.2.2.1 (by rwa [hst])
     rw[hst] at h1;rw[h1] at f;norm_num at f
   · rw[if_pos rfl];by_contra ha_nD;rw[hst] at ha_nD
     have h1:matchType A b (stepMap (z30 b a) b)=-1:=g.2.2.2.2 (by rwa [hst])
     rw[hst] at h1;rw[h1] at f;norm_num at f)
  (fun ⟨b1,a1⟩ h1 ⟨b2,a2⟩ h2 heq=>by
   have h:b1=b2:=eq_of_heq (Sigma.mk.inj heq).2;have k:z30 b1 a1=z30 b2 a2:=(Sigma.mk.inj heq).1
   subst h;exact Prod.ext rfl (by unfold z30 at k;linear_combination -k))
  (fun ⟨c,b⟩ hs=>by
   have ⟨hbD,h3,hHj,hdir⟩:=mem_filter.mp (mem_sigma.mp hs).2
   have g:=z3f hA hinj hM hno4 hcds h3 hbD (by omega)
   have l:z30 b (stepMap c b)=c:=by unfold z30 stepMap;ring
   refine ⟨(b,stepMap c b),mem_filter.mpr ⟨g.1,?_,by rw[g.2.1,hHj],g.2.2.1⟩,by simp[l]⟩;rcases hm with rfl | rfl
   · rw[if_neg (by norm_num)] at hdir;exact g.2.2.2.2 hdir
   · rw[if_pos rfl] at hdir;exact g.2.2.2.1 hdir)
lemma z42 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A) (hno4:No4Dist A)
 (hcds:(∀ c:ZMod M,#(dom A c)≤6∧(#(dom A c)=6→#((dom A c).filter fun x=>2*x - c∈dom A c)≤2))∧
  (∀ x∈A,#((Finset.univ:Finset (ZMod M)).filter fun c=>3≤#(dom A c)∧x∈dom A c)≤3)∧
  (∀ c e:ZMod M,c≠ e→4≤#(dom A c)→3≤#(dom A e)→ Disjoint (dom A c) (dom A e))∧
  (∀ c e:ZMod M,c≠ e→#(dom A c)=6→(#A,#(dom A e))∈cases62→ False))
 {c:ZMod M} (h4:4≤#(dom A c)) :
 let D:=dom A c
 let Tri:=D.filter (fun b=>isTriStep A c b)
 let F2:=D.filter (fun b=>z38 A c b)
 let L2:=D.filter (fun b=>z39 A c b)
 let Iso:=D.filter (fun b=>z3a A c b);
 #D≤6∧#Tri+#F2+#L2+#Iso=#D∧#F2=#L2∧
 (#Tri=0∨(#Tri=3∧#F2=0∧#D≤5))∧
 (#(D∪zb A c)=2*#D - #Tri - #F2)∧
 (#D=6→#F2≤2):=by
 intro D Tri F2 L2 Iso;have d:#D≤6:=(hcds.1 c).1;have f:=z31 hinj c;have g:Disjoint Tri F2:=disjoint_left.mpr fun b h1 h2=>(mem_filter.mp h2).2.2.2.1 (mem_filter.mp h1).2;have j:Disjoint Tri L2:=disjoint_left.mpr fun b h1 h2=>(mem_filter.mp h2).2.2.1 (mem_filter.mp h1).2.2.1;have k:Disjoint Tri Iso:=disjoint_left.mpr fun b h1 h2=>(mem_filter.mp h2).2.2.1 (mem_filter.mp h1).2.2.1;have l:Disjoint F2 L2:=disjoint_left.mpr fun b h1 h2=>(mem_filter.mp h2).2.2.1 (mem_filter.mp h1).2.2.1;have m:Disjoint F2 Iso:=disjoint_left.mpr fun b h1 h2=>(mem_filter.mp h2).2.2.1 (mem_filter.mp h1).2.2.1
 have n:Disjoint L2 Iso:=disjoint_left.mpr fun b h1 h2=>by
  rcases (mem_filter.mp h1).2.2.2 with ⟨z,hz⟩;exact (mem_filter.mp h2).2.2.2 ⟨z,hz⟩
 have o:Tri∪F2∪L2∪Iso=D:=by
  ext b;simp only[Tri,F2,L2,Iso,mem_union,mem_filter]
  constructor
  · rintro (((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩) <;> exact h
  · intro hb;rcases z3b hA hinj hno4 h4 hb with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨hb,h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hb,h⟩))
    · exact Or.inl (Or.inr ⟨hb,h⟩)
    · exact Or.inr ⟨hb,h⟩
 have p:#Tri+#F2+#L2+#Iso=#D:=by
  rw[← o,card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨k,m⟩,n⟩),
   card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨j,l⟩),
   card_union_of_disjoint g]
 have q:#F2=#L2:=Finset.card_bij (fun b _ => stepMap c b)
  (fun b hb=>by
   have ⟨hbD,hf⟩:=mem_filter.mp hb;refine mem_filter.mpr ⟨hf.2.1,?_⟩;refine ⟨hf.2.1,?_,⟨b,hf.1,rfl⟩⟩;intro h2;exact hf.2.2.1 ⟨hf.1,hf.2.1,h2,dom_step3_is_tri hA hinj hno4 h4 hf.1 hf.2.1 h2⟩)
  (fun b1 h1 b2 h2 he=>f (mem_filter.mp (mem_filter.mp h1).1).1 (mem_filter.mp (mem_filter.mp h2).1).1 he)
  (fun a ha=>by
   rcases (mem_filter.mp ha).2.2.2 with ⟨b,hbD,rfl⟩;have r:=(mem_filter.mp ha).2.2.1;refine ⟨b,mem_filter.mpr ⟨hbD,hbD,(mem_filter.mp ha).1,fun ht=>r ht.2.2.1,fun ⟨z,hzD,hzb⟩=>?_⟩,rfl⟩
   have s:=dom_step3_is_tri hA hinj hno4 h4 hzD (hzb.symm ▸ hbD) (by rw[hzb];exact (mem_filter.mp ha).1)
   rw[hzb] at s;exact r (s.symm ▸ hzD))
 have t:#Tri=0∨(#Tri=3∧#F2=0∧#D≤5):=by
  by_cases hq:Tri.Nonempty
  · right
    rcases hq with ⟨b,hbT⟩;have ht:=(mem_filter.mp hbT).2
    set b1:=stepMap c b;set b2:=stepMap c b1
    have u:b≠ b1:=(z33 hA hinj (by omega) ht.1).symm
    have v:b1≠ b2:=(z33 hA hinj (by omega) ht.2.1).symm
    have y:b2≠ b:=fun h=>z33 hA hinj (by omega) ht.2.2.1 (ht.2.2.2.trans h.symm)
    have hc:Tri={b,b1,b2}:=by
     ext w;simp only[Tri,mem_filter,mem_insert,mem_singleton]
     constructor
     · rintro ⟨hwD,hwT⟩
       by_contra hnot;push Not at hnot
       exact z36 hA hinj ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 hwD hwT.2.1 hwT.2.2.1 hwT.2.2.2 hnot
     · rintro (rfl | rfl | rfl)
       · exact ⟨ht.1,ht⟩
       · exact ⟨ht.2.1,ht.2.1,ht.2.2.1,ht.2.2.2.symm ▸ ht.1,by simp[b1,b2,ht.2.2.2]⟩
       · exact ⟨ht.2.2.1,ht.2.2.1,ht.2.2.2.symm ▸ ht.1,by simp[b2,b1,ht.2.2.2,ht.2.1],by simp[b1,b2,ht.2.2.2]⟩
    have hTc:#Tri=3:=by
     rw[hc,card_insert_of_notMem (by simp[u,y.symm]),Finset.card_pair v]
    have hF0:#F2=0:=card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hxF=>by
     have hf:=(mem_filter.mp hxF).2
     have hh:x≠ b∧x≠ b1∧x≠ b2:=by
      have:x∉Tri:=disjoint_right.mp g hxF
      rw[hc] at this;simpa only[mem_insert,mem_singleton,not_or] using this
     exact z35 hA hinj ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 hf.1 hh hf.2.1)
    have hD5:#D≤5:=by
     by_contra hgt
     have h6:#D=6:=by omega
     exact z37 hA hinj h6 ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
    exact ⟨hTc,hF0,hD5⟩
  · left;exact card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hq)
 have hk:D∩zb A c=Tri∪L2:=by
  ext a;simp only[mem_inter,zb,mem_image,mem_union,Tri,L2,mem_filter]
  constructor
  · rintro ⟨haD,b,hbD,hba⟩
    rcases z3b hA hinj hno4 h4 haD with ht | hf | hl | hi
    · exact Or.inl ⟨haD,ht⟩
    · exact absurd ⟨b,hbD,hba⟩ hf.2.2.2
    · exact Or.inr ⟨haD,hl⟩
    · exact absurd ⟨b,hbD,hba⟩ hi.2.2
  · rintro (⟨haD,ht⟩ | ⟨haD,hl⟩)
    · exact ⟨haD,stepMap c (stepMap c a),ht.2.2.1,ht.2.2.2⟩
    · rcases hl.2.2 with ⟨b,hbD,hba⟩;exact ⟨haD,b,hbD,hba⟩
 have hm:#(D∪zb A c)=2*#D - #Tri - #F2:=by
  have hn:=Finset.card_union_add_card_inter D (zb A c);rw[zc hinj c,hk,card_union_of_disjoint j,← q] at hn;have hsc':#Tri+#F2+#L2+#Iso=#D:=p;change #(D∪zb A c)+(#Tri+#F2)=#D+#D at hn;omega
 have hp6:#D=6→#F2≤2:=fun h6=>by
  have hp:=(hcds.1 c).2 h6;refine le_trans (card_le_card fun b hb=>?_) hp;exact mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.2.1⟩
 exact ⟨d,p,q,t,hm,hp6⟩
theorem centers_E9_to_E12 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A) (hno4:No4Dist A)
 (heg:(∀ c:ZMod M,#(dom A c)≤6∧(#(dom A c)=6→#((dom A c).filter fun x=>2*x - c∈dom A c)≤2))∧
  (∀ x∈A,#((Finset.univ:Finset (ZMod M)).filter fun c=>3≤#(dom A c)∧x∈dom A c)≤3)∧
  (∀ c e:ZMod M,c≠ e→4≤#(dom A c)→3≤#(dom A e)→ Disjoint (dom A c) (dom A e))∧
  (∀ c e:ZMod M,c≠ e→#(dom A c)=6→(#A,#(dom A e))∈cases62→ False)) :
 let c4:=(Finset.univ:Finset (ZMod M)).filter fun c=>#(dom A c)=4
 let c5:=(Finset.univ:Finset (ZMod M)).filter fun c=>#(dom A c)=5
 let c6:=(Finset.univ:Finset (ZMod M)).filter fun c=>#(dom A c)=6
 let V (j:ℕ):=#(oriPairs A (-1) j)
 let B (j:ℕ):=#(oriPairs A 1 j)
 let T:=triSteps5 A
 let n:=#A
 T≤ B 2∧
 B 4≤ V 4∧B 3≤ V 3∧B 2 - T≤ V 2∧
 2*T≤3*(V 4 - B 4)∧
 (∀ j:ℕ,2≤ j→ j≤4→
  ∑ p∈oriPairs A (-1) j,∑ r∈(higherExch A p.1 p.2).filter (fun r=>exchType p.1 p.2 r=0),
   (1:ℚ) / (4:ℚ)^#r.1≤
  (1 / (2:ℚ)^(j+2))*((V j:ℚ) - (B j:ℚ)+if j=2 then (T:ℚ) else 0))∧
 5*#c5=V 4 - B 4+2*B 3+T∧
 6*#c6=V 5+2*B 4∧
 V 3 - B 3+2*(B 2 - T)≤4*#c4∧
 3*(V 3+B 3+V 4+B 4+V 5)+(V 2+B 2)≤3*n∧
 5*#c5+6*#c6≤ n∧
 (n≤7→3*(V 4 - B 4)+B 3=2*T)∧
 (n≤9→#c6=0)∧
 (n≤14→#c6≤1)∧
 (n≤12→(n / 5)*#c6+#c5≤ n / 5)∧
 (10≤ n→ n≤12→(12 - n)*#c6≤ B 4)∧
 (n=10→8*#c6+4*#c4≤8)∧
 (n=10→ V 2+27*#c6≤30):=by
 intro c4 c5 c6 V B T n
 classical
 have hMpos:0< M:=Nat.pos_of_ne_zero (NeZero.ne M)
 have hM':M<2^#A:=by omega
 have g:=And.intro heg.2.1 heg.2.2.1
 let cntF (c:ZMod M) (P:ZMod M→ Prop):=#((dom A c).filter P)
 have k:∀ j:ℕ,2≤ j→ V j=(Finset.univ:Finset (ZMod M)).sum fun c=>
  cntF c (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=j∧stepMap c b∉dom A c):=fun j hj=>by
  have h:=z41 hA hinj hM hno4 heg (m:=-1) (j:=j) (Or.inl rfl) hj
  dsimp only[V,cntF];convert h using 2 with c _
  congr 1;ext b;simp only[mem_filter,show ((-1:ℤ)=1)=False by decide,ite_false]
 have l:∀ j:ℕ,2≤ j→ B j=(Finset.univ:Finset (ZMod M)).sum fun c=>
  cntF c (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=j∧stepMap c b∈dom A c):=fun j hj=>by
  have h:=z41 hA hinj hM hno4 heg (m:=1) (j:=j) (Or.inr rfl) hj
  dsimp only[B,cntF];convert h using 2 with c _
  congr 1;ext b;simp only[mem_filter,ite_true]
 have o:∀ c:ZMod M,
  let Tri:=cntF c (fun b=>isTriStep A c b)
  let F2:=cntF c (fun b=>z38 A c b)
  let L2:=cntF c (fun b=>z39 A c b)
  let Iso:=cntF c (fun b=>z3a A c b)
  let vC (j:ℕ):=cntF c (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=j∧stepMap c b∉dom A c)
  let bC (j:ℕ):=cntF c (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=j∧stepMap c b∈dom A c)
  let tC:=if #(dom A c)=5 then Tri else 0
  (bC 2=if #(dom A c)=4 then F2 else if #(dom A c)=5 then Tri else 0)∧
  (bC 3=if #(dom A c)=5 then F2 else 0)∧
  (bC 4=if #(dom A c)=6 then F2 else 0)∧
  (vC 3=if #(dom A c)=4 then Iso else if #(dom A c)=5 then L2 else 0)∧
  (vC 4=if #(dom A c)=5 then Iso else if #(dom A c)=6 then L2 else 0)∧
  (vC 5=if #(dom A c)=6 then Iso else 0)∧
  (tC≤ bC 2)∧(if #(dom A c)=4 then L2 else 0)≤ vC 2∧
  (vC 2=(if #(dom A c)=4 then L2 else 0)+(if #(dom A c)=3 then vC 2 else 0))∧
  (vC 3=(if #(dom A c)=5 then L2 else 0)+(if #(dom A c)=4 then Iso else 0))∧
  (vC 4=(if #(dom A c)=6 then L2 else 0)+(if #(dom A c)=5 then Iso else 0)):=by
  intro c Tri F2 L2 Iso vC bC tC;have q:#(dom A c)≤6:=(heg.1 c).1
  have t:∀ j:ℕ,2≤ j→#(dom A c)≤2→ vC j=0∧bC j=0:=fun j _ h2=>by
   dsimp only[vC,bC,cntF]
   exact ⟨by simp only[card_eq_zero,Finset.filter_eq_empty_iff];intro _ _ hb;omega,
    by simp only[card_eq_zero,Finset.filter_eq_empty_iff];intro _ _ hb;omega⟩
  have v:∀ j:ℕ,3≤ j→#(dom A c)=3→ vC j=0∧bC j=0:=fun j hj h3=>by
   have y:∀ b∈dom A c,#(helpers A b (stepMap c b))≤2:=fun b hb=>by
    have ha:z30 b (2*b - c)=c:=by unfold z30;ring
    have hg:=z3c hA hinj (mem_filter.mp hb).1 (mem_filter.mp hb).2
     (z33 hA hinj (by omega) hb).symm (by rw[ha];omega)
    have hh:#(helpers A b (stepMap c b))=#(dom A c\({b,stepMap c b}∪(dom A c).filter fun z=>stepMap c z=b)):=by
     rw[show stepMap c b=2*b - c from rfl,hg,ha]
    have hm:=Finset.card_sdiff_add_card_inter (dom A c) ({b,stepMap c b}∪(dom A c).filter fun z=>stepMap c z=b)
    have ho:b∈dom A c∩({b,stepMap c b}∪(dom A c).filter fun z=>stepMap c z=b):=mem_inter.mpr ⟨hb,Finset.mem_union_left _ (by simp)⟩
    have hv:=card_pos.mpr ⟨b,ho⟩;omega
   dsimp only[vC,bC,cntF]
   exact ⟨by simp only[card_eq_zero,Finset.filter_eq_empty_iff];intro b hbD hb;have:=y b hbD;omega,
    by simp only[card_eq_zero,Finset.filter_eq_empty_iff];intro b hbD hb;have:=y b hbD;omega⟩
  have hy:#(dom A c)=3→ bC 2=0:=fun h3=>by
   dsimp only[bC,cntF];simp only[card_eq_zero,Finset.filter_eq_empty_iff];intro b hbD hb;have ⟨_,hH2,haD⟩:=hb
   have hz:b≠ stepMap c b:=(z33 hA hinj (by omega) hbD).symm
   have ha:z30 b (2*b - c)=c:=by unfold z30;ring
   have hg:=z3c hA hinj (mem_filter.mp hbD).1 (mem_filter.mp hbD).2 hz
    (by rw[ha];omega)
   have hh:#(helpers A b (stepMap c b))=#(dom A c\({b,stepMap c b}∪(dom A c).filter fun z=>stepMap c z=b)):=by
    rw[show stepMap c b=2*b - c from rfl,hg,ha]
   have haa:({b,stepMap c b}:Finset (ZMod M))⊆dom A c∩({b,stepMap c b}∪(dom A c).filter fun z=>stepMap c z=b):=
    fun w hw=>by simp at hw;rcases hw with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption,Finset.mem_union_left _ (by simp)⟩
   have hm:=Finset.card_sdiff_add_card_inter (dom A c) ({b,stepMap c b}∪(dom A c).filter fun z=>stepMap c z=b);have hc2:=card_le_card haa;rw[Finset.card_pair hz] at hc2;omega
  have hac:4≤#(dom A c)→∀ j:ℕ,2≤ j→
   (bC j=(if #(dom A c)=j+2 then F2 else 0)+(if #(dom A c)=j+3 then Tri else 0))∧
   (vC j=(if #(dom A c)=j+2 then L2 else 0)+(if #(dom A c)=j+1 then Iso else 0)):=fun h4 j hj=>by
   have had:(dom A c).filter (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=j∧stepMap c b∈dom A c)=
    (if #(dom A c)=j+2 then (dom A c).filter (fun b=>z38 A c b) else ∅)∪
    (if #(dom A c)=j+3 then (dom A c).filter (fun b=>isTriStep A c b) else ∅):=by
    ext b;constructor
    · intro hb;have ⟨hbD,_,hHj,haD⟩:=mem_filter.mp hb
      have hk:=z3d hA hinj hno4 h4 hbD;rcases z3b hA hinj hno4 h4 hbD with ht | hf | hl | hi
      · exact Finset.mem_union_right _ (by rw[if_pos (by have:=hk.1 ht;omega)];exact mem_filter.mpr ⟨hbD,ht⟩)
      · exact Finset.mem_union_left _ (by rw[if_pos (by have:=hk.2.1 hf;omega)];exact mem_filter.mpr ⟨hbD,hf⟩)
      · exact absurd haD hl.2.1
      · exact absurd haD hi.2.1
    · intro hb;rcases mem_union.mp hb with h | h
      · by_cases he:#(dom A c)=j+2
        · rw[if_pos he] at h;have ⟨hbD,hf⟩:=mem_filter.mp h;have hk:=(z3d hA hinj hno4 h4 hbD).2.1 hf
          exact mem_filter.mpr ⟨hbD,by omega,by omega,hf.2.1⟩
        · rw[if_neg he] at h;exact absurd h (notMem_empty _)
      · by_cases he:#(dom A c)=j+3
        · rw[if_pos he] at h;have ⟨hbD,ht⟩:=mem_filter.mp h;have hk:=(z3d hA hinj hno4 h4 hbD).1 ht
          exact mem_filter.mpr ⟨hbD,by omega,by omega,ht.2.1⟩
        · rw[if_neg he] at h;exact absurd h (notMem_empty _)
   have hae:Disjoint (if #(dom A c)=j+2 then (dom A c).filter (fun b=>z38 A c b) else ∅)
    (if #(dom A c)=j+3 then (dom A c).filter (fun b=>isTriStep A c b) else ∅):=by
    split_ifs <;> first | exact Finset.disjoint_empty_left _ | exact Finset.disjoint_empty_right _ | omega
   have hb_c:bC j=(if #(dom A c)=j+2 then F2 else 0)+(if #(dom A c)=j+3 then Tri else 0):=by
    calc bC j
        =#((dom A c).filter fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=j∧stepMap c b∈dom A c):=by
          dsimp only[bC,cntF];exact congrArg Finset.card (by ext x;simp only[mem_filter])
      _ = #((if #(dom A c)=j+2 then (dom A c).filter (fun b=>z38 A c b) else ∅)∪
            (if #(dom A c)=j+3 then (dom A c).filter (fun b=>isTriStep A c b) else ∅)):=
          congrArg Finset.card had
      _ = #(if #(dom A c)=j+2 then (dom A c).filter (fun b=>z38 A c b) else ∅)+
          #(if #(dom A c)=j+3 then (dom A c).filter (fun b=>isTriStep A c b) else ∅):=
          card_union_of_disjoint hae
      _ = (if #(dom A c)=j+2 then F2 else 0)+(if #(dom A c)=j+3 then Tri else 0):=by
          congr 1
          · by_cases h1:#(dom A c)=j+2
            · rw[if_pos h1,if_pos h1]
            · rw[if_neg h1,if_neg h1,card_empty]
          · by_cases h2:#(dom A c)=j+3
            · rw[if_pos h2,if_pos h2]
            · rw[if_neg h2,if_neg h2,card_empty]
   have hag:(dom A c).filter (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=j∧stepMap c b∉dom A c)=
    (if #(dom A c)=j+2 then (dom A c).filter (fun b=>z39 A c b) else ∅)∪
    (if #(dom A c)=j+1 then (dom A c).filter (fun b=>z3a A c b) else ∅):=by
    ext b;constructor
    · intro hb;have ⟨hbD,_,hHj,hbz⟩:=mem_filter.mp hb
      have hk:=z3d hA hinj hno4 h4 hbD;rcases z3b hA hinj hno4 h4 hbD with ht | hf | hl | hi
      · exact absurd ht.2.1 hbz
      · exact absurd hf.2.1 hbz
      · exact Finset.mem_union_left _ (by rw[if_pos (by have:=hk.2.2.1 hl;omega)];exact mem_filter.mpr ⟨hbD,hl⟩)
      · exact Finset.mem_union_right _ (by rw[if_pos (by have:=hk.2.2.2 hi;omega)];exact mem_filter.mpr ⟨hbD,hi⟩)
    · intro hb;rcases mem_union.mp hb with h | h
      · by_cases he:#(dom A c)=j+2
        · rw[if_pos he] at h;have ⟨hbD,hl⟩:=mem_filter.mp h;have hk:=(z3d hA hinj hno4 h4 hbD).2.2.1 hl
          exact mem_filter.mpr ⟨hbD,by omega,by omega,hl.2.1⟩
        · rw[if_neg he] at h;exact absurd h (notMem_empty _)
      · by_cases he:#(dom A c)=j+1
        · rw[if_pos he] at h;have ⟨hbD,hi⟩:=mem_filter.mp h;have hk:=(z3d hA hinj hno4 h4 hbD).2.2.2 hi
          exact mem_filter.mpr ⟨hbD,by omega,by omega,hi.2.1⟩
        · rw[if_neg he] at h;exact absurd h (notMem_empty _)
   have hah:Disjoint (if #(dom A c)=j+2 then (dom A c).filter (fun b=>z39 A c b) else ∅)
    (if #(dom A c)=j+1 then (dom A c).filter (fun b=>z3a A c b) else ∅):=by
    split_ifs <;> first | exact Finset.disjoint_empty_left _ | exact Finset.disjoint_empty_right _ | omega
   have hv_c:vC j=(if #(dom A c)=j+2 then L2 else 0)+(if #(dom A c)=j+1 then Iso else 0):=by
    calc vC j
        =#((dom A c).filter fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=j∧stepMap c b∉dom A c):=by
          dsimp only[vC,cntF];exact congrArg Finset.card (by ext x;simp only[mem_filter])
      _ = #((if #(dom A c)=j+2 then (dom A c).filter (fun b=>z39 A c b) else ∅)∪
            (if #(dom A c)=j+1 then (dom A c).filter (fun b=>z3a A c b) else ∅)):=
          congrArg Finset.card hag
      _ = #(if #(dom A c)=j+2 then (dom A c).filter (fun b=>z39 A c b) else ∅)+
          #(if #(dom A c)=j+1 then (dom A c).filter (fun b=>z3a A c b) else ∅):=
          card_union_of_disjoint hah
      _ = (if #(dom A c)=j+2 then L2 else 0)+(if #(dom A c)=j+1 then Iso else 0):=by
          congr 1
          · by_cases h1:#(dom A c)=j+2
            · rw[if_pos h1,if_pos h1]
            · rw[if_neg h1,if_neg h1,card_empty]
          · by_cases h2:#(dom A c)=j+1
            · rw[if_pos h2,if_pos h2]
            · rw[if_neg h2,if_neg h2,card_empty]
   exact ⟨hb_c,hv_c⟩
  have haj:#(dom A c)≤2∨#(dom A c)=3∨#(dom A c)=4∨#(dom A c)=5∨#(dom A c)=6:=by omega
  rcases haj with h2 | h3 | h4 | h5 | h6
  · simp[(t 2 (by omega) h2).1,(t 2 (by omega) h2).2,
     (t 3 (by omega) h2).1,(t 3 (by omega) h2).2,
     (t 4 (by omega) h2).1,(t 4 (by omega) h2).2,
     (t 5 (by omega) h2).1,show ¬#(dom A c)=4 by omega,show ¬#(dom A c)=5 by omega,
     show ¬#(dom A c)=6 by omega,show ¬#(dom A c)=3 by omega,tC]
  · simp[hy h3,(v 3 (by omega) h3).1,(v 3 (by omega) h3).2,
     (v 4 (by omega) h3).1,(v 4 (by omega) h3).2,
     (v 5 (by omega) h3).1,h3,tC]
  · have g2:=hac (by omega) 2 (by omega);have g3:=hac (by omega) 3 (by omega)
    have g4:=hac (by omega) 4 (by omega);have g5:=hac (by omega) 5 (by omega)
    simp only[h4,Nat.reduceEqDiff,Nat.reduceAdd,ite_true,ite_false,add_zero,zero_add] at g2 g3 g4 g5 ⊢
    exact ⟨g2.1,g3.1,g4.1,g3.2,g4.2,g5.2,by dsimp[tC];simp[h4],by omega,by omega,g3.2,g4.2⟩
  · have g2:=hac (by omega) 2 (by omega);have g3:=hac (by omega) 3 (by omega)
    have g4:=hac (by omega) 4 (by omega);have g5:=hac (by omega) 5 (by omega)
    simp only[h5,Nat.reduceEqDiff,Nat.reduceAdd,ite_true,ite_false,add_zero,zero_add] at g2 g3 g4 g5 ⊢
    exact ⟨g2.1,g3.1,g4.1,g3.2,g4.2,g5.2,by dsimp[tC];simp[h5,g2.1],by omega,by omega,g3.2,g4.2⟩
  · have g2:=hac (by omega) 2 (by omega);have g3:=hac (by omega) 3 (by omega)
    have g4:=hac (by omega) 4 (by omega);have g5:=hac (by omega) 5 (by omega)
    have hT0:=(z42 hA hinj hM hno4 heg (c:=c) (by omega)).2.2.2.1
    have hal:Tri=0:=by rcases hT0 with h | ⟨_,_,hd5⟩;exact h;omega
    simp only[h6,Nat.reduceEqDiff,Nat.reduceAdd,ite_true,ite_false,add_zero,zero_add,hal] at g2 g3 g4 g5 ⊢
    exact ⟨g2.1,g3.1,g4.1,g3.2,g4.2,g5.2,by dsimp[tC];simp[h6],by omega,by omega,g3.2,g4.2⟩
 have hsum_c4:∀ f:ℕ,(Finset.univ:Finset (ZMod M)).sum (fun c=>if #(dom A c)=4 then f else 0)=f*#c4:=fun f=>by
  rw[← sum_filter,sum_const,smul_eq_mul,mul_comm]
 have hsum_c5:∀ f:ℕ,(Finset.univ:Finset (ZMod M)).sum (fun c=>if #(dom A c)=5 then f else 0)=f*#c5:=fun f=>by
  rw[← sum_filter,sum_const,smul_eq_mul,mul_comm]
 have hsum_c6:∀ f:ℕ,(Finset.univ:Finset (ZMod M)).sum (fun c=>if #(dom A c)=6 then f else 0)=f*#c6:=fun f=>by
  rw[← sum_filter,sum_const,smul_eq_mul,mul_comm]
 have ham:T=(Finset.univ:Finset (ZMod M)).sum fun c=>if #(dom A c)=5 then cntF c (fun b=>isTriStep A c b) else 0:=by
  dsimp[T,triSteps5,cntF];rw[sum_filter]
 have han:T≤ B 2:=by
  rw[ham,l 2 (by omega)];exact sum_le_sum fun c _ => (o c).2.2.2.2.2.2.1
 have hsum_F4:=(Finset.univ:Finset (ZMod M)).sum_congr rfl fun c _ => (o c).1;have hsum_F5:=(Finset.univ:Finset (ZMod M)).sum_congr rfl fun c _ => (o c).2.1;have hsum_F6:=(Finset.univ:Finset (ZMod M)).sum_congr rfl fun c _ => (o c).2.2.1
 have hao:B 2=c4.sum (fun c=>cntF c (fun b=>z38 A c b))+T:=by
  rw[l 2 (by omega),ham];have hpt:∀ c:ZMod M,cntF c (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=2∧stepMap c b∈dom A c)=
   (if #(dom A c)=4 then cntF c (fun b=>z38 A c b) else 0)+
   (if #(dom A c)=5 then cntF c (fun b=>isTriStep A c b) else 0):=fun c=>by
   have h:=(o c).1;dsimp only at h;rw[h];split_ifs <;> omega
  rw[sum_congr rfl (fun c _ => hpt c),sum_add_distrib,← sum_filter]
 have haq:B 3=c5.sum (fun c=>cntF c (fun b=>z38 A c b)):=by
  rw[l 3 (by omega),sum_congr rfl (fun c _ => (o c).2.1),← sum_filter]
 have har:B 4=c6.sum (fun c=>cntF c (fun b=>z38 A c b)):=by
  rw[l 4 (by omega),sum_congr rfl (fun c _ => (o c).2.2.1),← sum_filter]
 have has:V 3=c4.sum (fun c=>cntF c (fun b=>z3a A c b))+c5.sum (fun c=>cntF c (fun b=>z39 A c b)):=by
  rw[k 3 (by omega)];have hpt:∀ c:ZMod M,cntF c (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=3∧stepMap c b∉dom A c)=
   (if #(dom A c)=4 then cntF c (fun b=>z3a A c b) else 0)+
   (if #(dom A c)=5 then cntF c (fun b=>z39 A c b) else 0):=fun c=>by
   have h:=(o c).2.2.2.1;dsimp only at h;rw[h];split_ifs <;> omega
  rw[sum_congr rfl (fun c _ => hpt c),sum_add_distrib,← sum_filter,← sum_filter]
 have hat:V 4=c5.sum (fun c=>cntF c (fun b=>z3a A c b))+c6.sum (fun c=>cntF c (fun b=>z39 A c b)):=by
  rw[k 4 (by omega)];have hpt:∀ c:ZMod M,cntF c (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=4∧stepMap c b∉dom A c)=
   (if #(dom A c)=5 then cntF c (fun b=>z3a A c b) else 0)+
   (if #(dom A c)=6 then cntF c (fun b=>z39 A c b) else 0):=fun c=>by
   have h:=(o c).2.2.2.2.1;dsimp only at h;rw[h];split_ifs <;> omega
  rw[sum_congr rfl (fun c _ => hpt c),sum_add_distrib,← sum_filter,← sum_filter]
 have hau:V 5=c6.sum (fun c=>cntF c (fun b=>z3a A c b)):=by
  rw[k 5 (by omega),sum_congr rfl (fun c _ => (o c).2.2.2.2.2.1),← sum_filter]
 have hav:c4.sum (fun c=>cntF c (fun b=>z38 A c b))=c4.sum (fun c=>cntF c (fun b=>z39 A c b)):=
  sum_congr rfl fun c hc=>(z42 hA hinj hM hno4 heg (by rw[(mem_filter.mp hc).2])).2.2.1
 have haw:c5.sum (fun c=>cntF c (fun b=>z38 A c b))=c5.sum (fun c=>cntF c (fun b=>z39 A c b)):=
  sum_congr rfl fun c hc=>(z42 hA hinj hM hno4 heg (by rw[(mem_filter.mp hc).2];omega)).2.2.1
 have hax:c6.sum (fun c=>cntF c (fun b=>z38 A c b))=c6.sum (fun c=>cntF c (fun b=>z39 A c b)):=
  sum_congr rfl fun c hc=>(z42 hA hinj hM hno4 heg (by rw[(mem_filter.mp hc).2];omega)).2.2.1
 have hay:B 4≤ V 4:=by rw[har,hax,hat];omega
 have haz:B 3≤ V 3:=by rw[haq,haw,has];omega
 have hbb:B 2 - T≤ V 2:=by
  rw[hao,show c4.sum (fun c=>cntF c (fun b=>z38 A c b))+T - T=c4.sum (fun c=>cntF c (fun b=>z38 A c b)) by omega,
   hav,k 2 (by omega)]
  calc c4.sum (fun c=>cntF c (fun b=>z39 A c b))
      =(Finset.univ:Finset (ZMod M)).sum (fun c=>if #(dom A c)=4 then cntF c (fun b=>z39 A c b) else 0):=by rw[sum_filter]
    _≤ _:=sum_le_sum fun c _ => (o c).2.2.2.2.2.2.2.1
 have hE9b:2*T≤3*(V 4 - B 4):=by
  have hbd:V 4 - B 4=c5.sum (fun c=>cntF c (fun b=>z3a A c b)):=by rw[hat,har,hax];omega
  rw[hbd,show T=c5.sum (fun c=>cntF c (fun b=>isTriStep A c b)) from rfl,mul_sum,mul_sum];refine sum_le_sum fun c hc=>?_;have h5:=(mem_filter.mp hc).2
  have hd:=z42 hA hinj hM hno4 heg (c:=c) (by omega)
  rcases hd.2.2.2.1 with h0 | ⟨h3,hf0,_⟩
  · simp only[cntF] at h0 ⊢;rw[h0];omega
  · simp only[cntF] at h3 hf0 ⊢;have:=hd.2.1;have:=hd.2.2.1;omega
 have hI5:5*#c5=V 4 - B 4+2*B 3+T:=by
  have hbd:V 4 - B 4=c5.sum (fun c=>cntF c (fun b=>z3a A c b)):=by rw[hat,har,hax];omega
  rw[hbd,haq,show T=c5.sum (fun c=>cntF c (fun b=>isTriStep A c b)) from rfl,
   show 5*#c5=c5.sum (fun _ => 5) by rw[sum_const,smul_eq_mul,mul_comm],
   mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun c hc=>?_;have h5:=(mem_filter.mp hc).2
  have hd:=z42 hA hinj hM hno4 heg (c:=c) (by omega)
  have:=hd.2.1;have:=hd.2.2.1;simp only[cntF] at*;omega
 have hI6:6*#c6=V 5+2*B 4:=by
  rw[hau,har,show 6*#c6=c6.sum (fun _ => 6) by rw[sum_const,smul_eq_mul,mul_comm],
   mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun c hc=>?_;have h6:=(mem_filter.mp hc).2
  have hd:=z42 hA hinj hM hno4 heg (c:=c) (by omega)
  have hT0:cntF c (fun b=>isTriStep A c b)=0:=by rcases hd.2.2.2.1 with h | ⟨_,_,hd5⟩;exact h;omega
  have:=hd.2.1;have:=hd.2.2.1;simp only[cntF] at*;omega
 have hI4p:V 3 - B 3+2*(B 2 - T)≤4*#c4:=by
  have hbh:V 3 - B 3=c4.sum (fun c=>cntF c (fun b=>z3a A c b)):=by rw[has,haq,haw];omega
  have hbi:B 2 - T=c4.sum (fun c=>cntF c (fun b=>z38 A c b)):=by rw[hao];omega
  rw[hbh,hbi,show 4*#c4=c4.sum (fun _ => 4) by rw[sum_const,smul_eq_mul,mul_comm],
   mul_sum,← sum_add_distrib]
  refine sum_le_sum fun c hc=>?_;have h4:=(mem_filter.mp hc).2
  have hd:=z42 hA hinj hM hno4 heg (c:=c) (by omega)
  have:=hd.2.1;have:=hd.2.2.1;simp only[cntF] at*;omega
 have hE9c:∀ j:ℕ,2≤ j→ j≤4→
  ∑ p∈oriPairs A (-1) j,∑ r∈(higherExch A p.1 p.2).filter (fun r=>exchType p.1 p.2 r=0),
   (1:ℚ) / (4:ℚ)^#r.1≤
  (1 / (2:ℚ)^(j+2))*((V j:ℚ) - (B j:ℚ)+if j=2 then (T:ℚ) else 0):=fun j hj2 hj4=>by
  let lastP:=(oriPairs A (-1) j).filter fun p=>∃ z∈dom A (z30 p.1 p.2),stepMap (z30 p.1 p.2) z=p.1
  have hbk:∀ p∈lastP,∑ r∈(higherExch A p.1 p.2).filter (fun r=>exchType p.1 p.2 r=0),(1:ℚ) / (4:ℚ)^#r.1=0:=by
   intro ⟨b,a⟩ hp
   have ⟨hpO,z,hzD,hzb⟩:(b,a)∈oriPairs A (-1) j∧∃ z∈dom A (z30 b a),stepMap (z30 b a) z=b:=by
    simpa[lastP] using hp
   have ⟨hbA,haA,hz⟩:=mem_offDiag.mp (mem_filter.mp hpO).1;have hzA:=(mem_filter.mp hzD).1
   have h3b:3*b=2*z+a:=by change 2*z - (2*b - a)=b at hzb;linear_combination -hzb
   have hbo:2≤#(dom A (z30 b a)):=by
    have:=(z40 hA hinj (by omega:(2:ℤ)≤ j) hpO).2.2.1;omega
   have hbp:z≠ b:=fun h=>z33 hA hinj hbo hzD (by rw[hzb,h])
   have hbq:z≠ a:=fun h=>by
    rw[h] at h3b
    have hba_eq:3*(b - a)=0:=by linear_combination h3b
    have hst:=(z40 hA hinj (by omega:(2:ℤ)≤ j) hpO).2.1
    have h4:=(z40 hA hinj (by omega:(2:ℤ)≤ j) hpO).2.2.1
    have h2a:stepMap (z30 b a) a=b:=by unfold stepMap z30;linear_combination -h3b
    have haD:a∈dom A (z30 b a):=h ▸ hzD
    have hbD:=(z40 hA hinj (by omega:(2:ℤ)≤ j) hpO).1
    by_cases hge4:4≤#(dom A (z30 b a))
    · exact dom_no_twocycle_ge4 hA hinj hge4 hbD (hst.symm ▸ haD) (by rw[hst];exact h2a)
    · have hg:=z3c hA hinj hbA haA hz hbo
      have hHj:=(z40 hA hinj (by omega:(2:ℤ)≤ j) hpO).2.2.2
      have haa:({b,a}:Finset (ZMod M))⊆dom A (z30 b a)∩({b,a}∪(dom A (z30 b a)).filter fun w=>stepMap (z30 b a) w=b):=
       fun w hw=>by simp at hw;rcases hw with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption,Finset.mem_union_left _ (by simp)⟩
      have hm:=Finset.card_sdiff_add_card_inter (dom A (z30 b a)) ({b,a}∪(dom A (z30 b a)).filter fun w=>stepMap (z30 b a) w=b);have hc2:=card_le_card haa;rw[Finset.card_pair hz] at hc2;have hh:#(helpers A b a)=#(dom A (z30 b a)\({b,a}∪(dom A (z30 b a)).filter fun w=>stepMap (z30 b a) w=b)):=hg
      have hj_eq:j=#(helpers A b a):=by omega
      omega
   refine sum_eq_zero fun r hr=>?_;exact absurd (mem_filter.mp hr).2 (z3e hA hbA haA hzA hz hbp hbq h3b (mem_filter.mp hr).1)
  have hbw:#lastP=B j - if j=2 then T else 0:=by
   have hbij:#lastP=(Finset.univ:Finset (ZMod M)).sum fun c=>if #(dom A c)=j+2 then cntF c (fun b=>z39 A c b) else 0:=by
    let S:=(Finset.univ:Finset (ZMod M)).sigma fun c=>if #(dom A c)=j+2 then (dom A c).filter (fun b=>z39 A c b) else ∅
    rw[show ((Finset.univ:Finset (ZMod M)).sum fun c=>if #(dom A c)=j+2 then cntF c (fun b=>z39 A c b) else 0)=#S by
     rw[card_sigma];refine sum_congr rfl fun c _ => by split_ifs <;> simp[cntF]]
    refine Finset.card_bij (fun p _ => ⟨z30 p.1 p.2,p.1⟩)
     (fun ⟨b,a⟩ hp=>by
      have ⟨hpO,z,hzD,hzb⟩:(b,a)∈oriPairs A (-1) j∧∃ z∈dom A (z30 b a),stepMap (z30 b a) z=b:=by
       simpa[lastP] using hp
      have ⟨hbD,hst,h3,hHj⟩:=z40 hA hinj (by omega:(2:ℤ)≤ j) hpO
      have hsc:=z3f hA hinj hM hno4 heg h3 hbD (by rw[hst,hHj];omega)
      have hbz:stepMap (z30 b a) b∉dom A (z30 b a):=fun haD=>by
       have h1:matchType A b (stepMap (z30 b a) b)=1:=hsc.2.2.2.1 haD;have h2:=(mem_filter.mp hpO).2.1;rw[hst] at h1;rw[h1] at h2;norm_num at h2
      have h4:4≤#(dom A (z30 b a)):=by
       have hca:2*b - z30 b a=a:=by unfold z30;ring
       have hg:=z3c hA hinj (mem_filter.mp hbD).1 (mem_filter.mp hbD).2
        (z33 hA hinj (by omega) hbD).symm (by rw[hca];omega)
       have hh:#(helpers A b a)=#(dom A (z30 b a)\({b,a}∪(dom A (z30 b a)).filter fun w=>stepMap (z30 b a) w=b)):=by
        rw[hca] at hg;exact hg
       by_contra hlt3
       have h3eq:#(dom A (z30 b a))=3:=by omega
       have hm:=Finset.card_sdiff_add_card_inter (dom A (z30 b a)) ({b,a}∪(dom A (z30 b a)).filter fun w=>stepMap (z30 b a) w=b)
       have ho:b∈dom A (z30 b a)∩({b,a}∪(dom A (z30 b a)).filter fun w=>stepMap (z30 b a) w=b):=mem_inter.mpr ⟨hbD,Finset.mem_union_left _ (by simp)⟩
       have hzm:z∈dom A (z30 b a)∩({b,a}∪(dom A (z30 b a)).filter fun w=>stepMap (z30 b a) w=b):=mem_inter.mpr ⟨hzD,Finset.mem_union_right _ (mem_filter.mpr ⟨hzD,hzb⟩)⟩
       have hcb:z≠ b:=fun h=>z33 hA hinj (by omega) hzD (by rw[hzb,h])
       have hc2:=card_le_card (show ({b,z}:Finset (ZMod M))⊆_ from fun w hw=>by simp at hw;rcases hw with rfl | rfl <;> assumption)
       rw[Finset.card_pair hcb.symm] at hc2
       have hHj':#(helpers A b a)=j:=by omega
       omega
      have hl2:z39 A (z30 b a) b:=⟨hbD,hbz,z,hzD,hzb⟩;have hk:=(z3d hA hinj hno4 h4 hbD).2.2.1 hl2;rw[hst] at hk
      refine mem_sigma.mpr ⟨mem_univ _,?_⟩;dsimp only;rw[if_pos (by omega)];exact mem_filter.mpr ⟨hbD,hl2⟩)
     (fun ⟨b1,a1⟩ _ ⟨b2,a2⟩ _ heq=>by
      have hcd:b1=b2:=eq_of_heq (Sigma.mk.inj heq).2;have hcf:z30 b1 a1=z30 b2 a2:=(Sigma.mk.inj heq).1
      subst hcd;exact Prod.ext rfl (by unfold z30 at hcf;linear_combination -hcf))
     (fun ⟨c,b⟩ hs=>by
      have hcg:=(mem_sigma.mp hs).2;split_ifs at hcg with heq
      · have ⟨hbD,hl2⟩:=mem_filter.mp hcg
        have hk:=(z3d hA hinj hno4 (by omega) hbD).2.2.1 hl2
        have hsc:=z3f hA hinj hM hno4 heg (by omega) hbD (by omega)
        have hch:z30 b (stepMap c b)=c:=by unfold z30 stepMap;ring
        refine ⟨(b,stepMap c b),?_,by simp[hch]⟩
        have h1:(b,stepMap c b)∈oriPairs A (-1) j:=mem_filter.mpr ⟨hsc.1,hsc.2.2.2.2 hl2.2.1,by rw[hsc.2.1];omega,hsc.2.2.1⟩
        have h2:∃ z∈dom A (z30 b (stepMap c b)),stepMap (z30 b (stepMap c b)) z=b:=by rw[hch];exact hl2.2.2
        exact by simp only[lastP,mem_filter];exact ⟨h1,h2⟩
      · exact absurd hcg (notMem_empty _))
   rw[hbij]
   have hje:j=2∨j=3∨j=4:=by omega
   rcases hje with rfl | rfl | rfl
   · simp only[ite_true,← sum_filter];rw[← hav,hao];omega
   · simp only[show ¬(3=2) by decide,ite_false,Nat.sub_zero,← sum_filter];rw[← haw,haq]
   · simp only[show ¬(4=2) by decide,ite_false,Nat.sub_zero,← sum_filter];rw[← hax,har]
  have hcj: ∑ p∈oriPairs A (-1) j,∑ r∈(higherExch A p.1 p.2).filter (fun r=>exchType p.1 p.2 r=0),(1:ℚ) / (4:ℚ)^#r.1=
   ∑ p∈oriPairs A (-1) j\lastP,∑ r∈(higherExch A p.1 p.2).filter (fun r=>exchType p.1 p.2 r=0),(1:ℚ) / (4:ℚ)^#r.1:=by
   have hss: ∑ p∈oriPairs A (-1) j\lastP,∑ r∈(higherExch A p.1 p.2).filter (fun r=>exchType p.1 p.2 r=0),(1:ℚ) / (4:ℚ)^#r.1+
    ∑ p∈lastP,∑ r∈(higherExch A p.1 p.2).filter (fun r=>exchType p.1 p.2 r=0),(1:ℚ) / (4:ℚ)^#r.1=
    ∑ p∈oriPairs A (-1) j,∑ r∈(higherExch A p.1 p.2).filter (fun r=>exchType p.1 p.2 r=0),(1:ℚ) / (4:ℚ)^#r.1:=
    Finset.sum_sdiff (s₁:=lastP) (s₂:=oriPairs A (-1) j) (fun _ hx=>by simp only[lastP,mem_filter] at hx;exact hx.1)
   rw[sum_eq_zero hbk,add_zero] at hss;exact hss.symm
  rw[hcj]
  calc ∑ p∈oriPairs A (-1) j\lastP,_
      ≤ ∑ _p∈oriPairs A (-1) j\lastP,(1 / (2:ℚ)^(j+2)):=sum_le_sum fun ⟨b,a⟩ hp=>by
        have hpO:=(mem_sdiff.mp hp).1;have ⟨hbA,haA,hz⟩:=mem_offDiag.mp (mem_filter.mp hpO).1;have hm1:=(mem_filter.mp hpO).2.1
        have hHj:=(z40 hA hinj (by omega:(2:ℤ)≤ j) hpO).2.2.2
        have hE6:=(z1e (Nat.pos_of_ne_zero (NeZero.ne M)) hA hinj hbA haA hz hm1 (by omega:1≤ j) (by simpa using hHj)).2.1
        rw[if_neg (by omega:j≠1)] at hE6;exact hE6
    _ = (#(oriPairs A (-1) j\lastP):ℚ)*(1 / (2:ℚ)^(j+2)):=by rw[sum_const,nsmul_eq_mul]
    _ = (1 / (2:ℚ)^(j+2))*((V j:ℚ) - (B j:ℚ)+if j=2 then (T:ℚ) else 0):=by
        have hm:=card_sdiff_add_card_eq_card (filter_subset (fun p=>∃ z∈dom A (z30 p.1 p.2),stepMap (z30 p.1 p.2) z=p.1) (oriPairs A (-1) j));have hsd':#(oriPairs A (-1) j\lastP)=V j - #lastP:=
          Nat.eq_sub_of_add_eq (by convert hm)
        rw[hsd',hbw];split_ifs with hj2'
        · subst hj2'
          have h1:(V 2 - (B 2 - T):ℕ)=(V 2:ℤ) - (B 2:ℤ)+(T:ℤ):=by omega
          have hq:((V 2 - (B 2 - T):ℕ):ℚ)=(V 2:ℚ) - (B 2:ℚ)+(T:ℚ):=by exact_mod_cast h1
          rw[hq];ring
        · have hle:B j≤ V j:=by
            have:j=3∨j=4:=by omega
            rcases this with rfl | rfl;exact haz;exact hay
          rw[Nat.cast_sub (by simpa using hle)];simp only[Nat.sub_zero];ring
 have hcq:5*#c5+6*#c6≤ n:=by
  have hcr:((c5∪c6:Finset (ZMod M)):Set (ZMod M)).PairwiseDisjoint (fun c=>dom A c):=fun c1 h1 c2 h2 hne=>
   g.2 c1 c2 hne
    (by simp at h1;rcases h1 with h | h <;> (have:=(mem_filter.mp h).2;omega))
    (by simp at h2;rcases h2 with h | h <;> (have:=(mem_filter.mp h).2;omega))
  have haa:(c5∪c6).biUnion (fun c=>dom A c)⊆A:=biUnion_subset.mpr fun _ _ => filter_subset _ _;have hc:=card_le_card haa
  rw[card_biUnion hcr,sum_union (disjoint_left.mpr fun c h1 h2=>by
   have:=(mem_filter.mp h1).2;have:=(mem_filter.mp h2).2;omega)] at hc
  rw[sum_congr rfl (fun c h=>(mem_filter.mp h).2),
   sum_congr rfl (fun c h=>(mem_filter.mp h).2),
   sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hc
  change 5*#c5+6*#c6≤#A
  have hc':#c5*5+#c6*6≤#A:=by convert hc
  omega
 have hct:3*(V 3+B 3+V 4+B 4+V 5)+(V 2+B 2)≤3*n:=by
  let wt (c:ZMod M):ℕ:=if 4≤#(dom A c) then 3 else if #(dom A c)=3 then 1 else 0
  have hcu:∀ x∈A,((Finset.univ:Finset (ZMod M)).filter fun c=>x∈dom A c).sum wt≤3:=fun x hx=>by
   by_cases hee:∃ c0:ZMod M,4≤#(dom A c0)∧x∈dom A c0
   · rcases hee with ⟨c0,hc4,hxc0⟩
     have haa:((Finset.univ:Finset (ZMod M)).filter fun c=>x∈dom A c).filter (fun c=>3≤#(dom A c))⊆{c0}:=fun c hc=>by
      rw[mem_singleton];by_contra hne;have ⟨hcx,hc3⟩:=mem_filter.mp hc;exact disjoint_left.mp (g.2 c0 c (Ne.symm hne) hc4 hc3) hxc0 (mem_filter.mp hcx).2
     have hcv:∀ c∈((Finset.univ:Finset (ZMod M)).filter fun c=>x∈dom A c),¬(3≤#(dom A c))→ wt c=0:=fun c _ h=>by
      dsimp[wt];split_ifs <;> omega
     calc _ = (((Finset.univ:Finset (ZMod M)).filter fun c=>x∈dom A c).filter (fun c=>3≤#(dom A c))).sum wt:=by
           rw[← Finset.sum_filter_add_sum_filter_not _ (fun c=>3≤#(dom A c)),
               sum_eq_zero (fun c hc=>hcv c (mem_filter.mp hc).1 (mem_filter.mp hc).2),add_zero]
       _≤({c0}:Finset (ZMod M)).sum wt:=Finset.sum_le_sum_of_subset haa
       _ = wt c0:=sum_singleton _ _
       _≤3:=by dsimp[wt];split_ifs <;> omega
   · have hle3:=g.1 x hx
     calc _≤(((Finset.univ:Finset (ZMod M)).filter fun c=>x∈dom A c).filter (fun c=>3≤#(dom A c))).sum (fun _ => 1):=by
           rw[← Finset.sum_filter_add_sum_filter_not _ (fun c=>3≤#(dom A c)),
               sum_eq_zero (s:=((Finset.univ:Finset (ZMod M)).filter fun c=>x∈dom A c).filter fun c=>¬3≤#(dom A c)) (fun c hc=>by have:=(mem_filter.mp hc).2;change (if 4≤#(dom A c) then 3 else if #(dom A c)=3 then 1 else 0)=0;split_ifs <;> omega),add_zero]
           refine sum_le_sum fun c hc=>?_;have h4n:¬(4≤#(dom A c)):=fun h=>hee ⟨c,h,(mem_filter.mp (mem_filter.mp hc).1).2⟩;change (if 4≤#(dom A c) then 3 else if #(dom A c)=3 then 1 else 0)≤1;split_ifs <;> omega
       _ = #((Finset.univ:Finset (ZMod M)).filter fun c=>3≤#(dom A c)∧x∈dom A c):=by
           rw[sum_const,smul_eq_mul,mul_one];congr 1;ext c;simp[and_comm]
       _≤3:=hle3
  have hcy:(Finset.univ:Finset (ZMod M)).sum (fun c=>wt c*#(dom A c))≤3*n:=by
   have hcz:(Finset.univ:Finset (ZMod M)).sum (fun c=>wt c*#(dom A c))=
    A.sum (fun x=>((Finset.univ:Finset (ZMod M)).filter fun c=>x∈dom A c).sum wt):=by
    calc _ = (Finset.univ:Finset (ZMod M)).sum (fun c=>(dom A c).sum fun _ => wt c):=
          sum_congr rfl fun c _ => by rw[sum_const,smul_eq_mul,mul_comm]
      _ = (Finset.univ:Finset (ZMod M)).sum (fun c=>A.sum fun x=>if x∈dom A c then wt c else 0):=
          sum_congr rfl fun c _ => by rw[← sum_filter];congr 1;ext x;exact ⟨fun h=>mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩,fun h=>(mem_filter.mp h).2⟩
      _ = A.sum (fun x=>(Finset.univ:Finset (ZMod M)).sum fun c=>if x∈dom A c then wt c else 0):=sum_comm
      _ = _:=sum_congr rfl fun x _ => (sum_filter _ _).symm
   rw[hcz]
   exact (sum_le_sum hcu).trans_eq (by rw[sum_const,smul_eq_mul,mul_comm])
  refine le_trans ?_ hcy
  rw[k 3 (by omega),l 3 (by omega),k 4 (by omega),l 4 (by omega),
   k 5 (by omega),k 2 (by omega),l 2 (by omega)]
  simp only[mul_sum,← sum_add_distrib];refine sum_le_sum fun c _ => ?_;have q:#(dom A c)≤6:=(heg.1 c).1;have ht:=o c
  have hhc:#(dom A c)≤2∨#(dom A c)=3∨#(dom A c)=4∨#(dom A c)=5∨#(dom A c)=6:=by omega
  rcases hhc with h2 | h3 | h4 | h5 | h6
  · have z:∀ j:ℕ,cntF c (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=j∧stepMap c b∉dom A c)=0∧
     cntF c (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=j∧stepMap c b∈dom A c)=0:=fun j=>
     ⟨by simp only[cntF,card_eq_zero,Finset.filter_eq_empty_iff];intro _ _ h;omega,
      by simp only[cntF,card_eq_zero,Finset.filter_eq_empty_iff];intro _ _ h;omega⟩
    simp[(z 2).1,(z 2).2,(z 3).1,(z 3).2,(z 4).1,(z 4).2,(z 5).1]
  · have hdb:cntF c (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=2∧stepMap c b∉dom A c)≤3:=by
     dsimp only[cntF];convert (card_le_card (filter_subset _ (dom A c))).trans (le_of_eq h3)
    have h1:=ht.1;have h2:=ht.2.1;have h3':=ht.2.2.1;have h4':=ht.2.2.2.1;have h5':=ht.2.2.2.2.1;have h6':=ht.2.2.2.2.2.1;dsimp only at h1 h2 h3' h4' h5' h6';simp only[h3,Nat.reduceEqDiff,ite_false] at h1 h2 h3' h4' h5' h6'
    simp only[wt,h3,Nat.reduceEqDiff,ite_true,ite_false,show ¬(4≤3) by decide];rw[h1,h2,h3',h4',h5',h6'];simp only[Nat.mul_zero,zero_add,add_zero,one_mul];simpa only[h3] using hdb
  · have hd:=z42 hA hinj hM hno4 heg (c:=c) (by omega)
    have h9:=ht.2.2.2.2.2.2.2.2.1;dsimp only at h9;simp only[h4,Nat.reduceEqDiff,ite_true,ite_false,add_zero] at h9;have h1:=ht.1;have h2:=ht.2.1;have h3':=ht.2.2.1;have h4':=ht.2.2.2.1;have h5':=ht.2.2.2.2.1;have h6':=ht.2.2.2.2.2.1;dsimp only at h1 h2 h3' h4' h5' h6';simp only[h4,Nat.reduceEqDiff,ite_true,ite_false] at h1 h2 h3' h4' h5' h6'
    simp only[wt,h4,Nat.reduceEqDiff,ite_true,ite_false,show 4≤4 by decide];have hsc:#((dom A c).filter fun b=>isTriStep A c b)+#((dom A c).filter fun b=>z38 A c b)+#((dom A c).filter fun b=>z39 A c b)+#((dom A c).filter fun b=>z3a A c b)=#(dom A c):=hd.2.1;have hfl:=hd.2.2.1;dsimp only[cntF] at h1 h2 h3' h4' h5' h6' h9 ⊢;omega
  · have hd:=z42 hA hinj hM hno4 heg (c:=c) (by omega)
    have h9:=ht.2.2.2.2.2.2.2.2.1;dsimp only at h9;simp only[h5,Nat.reduceEqDiff,ite_false,add_zero] at h9;have h1:=ht.1;have h2:=ht.2.1;have h3':=ht.2.2.1;have h4':=ht.2.2.2.1;have h5':=ht.2.2.2.2.1;have h6':=ht.2.2.2.2.2.1;dsimp only at h1 h2 h3' h4' h5' h6';simp only[h5,Nat.reduceEqDiff,ite_true,ite_false] at h1 h2 h3' h4' h5' h6'
    simp only[wt,h5,Nat.reduceEqDiff,ite_true,ite_false,show 4≤5 by decide];have hsc:#((dom A c).filter fun b=>isTriStep A c b)+#((dom A c).filter fun b=>z38 A c b)+#((dom A c).filter fun b=>z39 A c b)+#((dom A c).filter fun b=>z3a A c b)=#(dom A c):=hd.2.1;have hfl:=hd.2.2.1;dsimp only[cntF] at h1 h2 h3' h4' h5' h6' h9 ⊢;omega
  · have hd:=z42 hA hinj hM hno4 heg (c:=c) (by omega)
    have h9:=ht.2.2.2.2.2.2.2.2.1;dsimp only at h9;simp only[h6,Nat.reduceEqDiff,ite_false,add_zero] at h9;have h1:=ht.1;have h2:=ht.2.1;have h3':=ht.2.2.1;have h4':=ht.2.2.2.1;have h5':=ht.2.2.2.2.1;have h6':=ht.2.2.2.2.2.1;dsimp only at h1 h2 h3' h4' h5' h6';simp only[h6,Nat.reduceEqDiff,ite_true,ite_false] at h1 h2 h3' h4' h5' h6'
    have hT0:#((dom A c).filter fun b=>isTriStep A c b)=0:=by rcases hd.2.2.2.1 with h | ⟨_,_,hd5⟩;exact h;omega
    simp only[wt,h6,Nat.reduceEqDiff,ite_true,ite_false,show 4≤6 by decide];have hsc:#((dom A c).filter fun b=>isTriStep A c b)+#((dom A c).filter fun b=>z38 A c b)+#((dom A c).filter fun b=>z39 A c b)+#((dom A c).filter fun b=>z3a A c b)=#(dom A c):=hd.2.1;have hfl:=hd.2.2.1;dsimp only[cntF] at h1 h2 h3' h4' h5' h6' h9 ⊢;omega
 have hdh:n≤7→3*(V 4 - B 4)+B 3=2*T:=fun hn7=>by
  have hbd:V 4 - B 4=c5.sum (fun c=>cntF c (fun b=>z3a A c b)):=by rw[hat,har,hax];omega
  rw[hbd,haq,show T=c5.sum (fun c=>cntF c (fun b=>isTriStep A c b)) from rfl,
   mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun c hc=>?_;have h5:=(mem_filter.mp hc).2
  have hd:=z42 hA hinj hM hno4 heg (c:=c) (by omega)
  rcases hd.2.2.2.1 with h0 | ⟨h3,hf0,_⟩
  · have hdi:#(dom A c∪zb A c)≤ n:=card_le_card (union_subset (filter_subset _ _) (fun u hu=>by rcases mem_image.mp hu with ⟨x,hx,rfl⟩;exact (mem_filter.mp hx).2))
    have hf2:=hd.2.2.1;have hsc:=hd.2.1;have hdj:=hd.2.2.2.2.1;omega
  · simp only[cntF] at h3 hf0 ⊢;have:=hd.2.1;have:=hd.2.2.1;omega
 have hdk:n≤9→#c6=0:=fun hn9=>by
  by_contra hne;rcases card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨c,hc⟩
  have h6:=(mem_filter.mp hc).2
  have hd:=z42 hA hinj hM hno4 heg (c:=c) (by omega)
  have hdi:#(dom A c∪zb A c)≤ n:=card_le_card (union_subset (filter_subset _ _) (fun u hu=>by rcases mem_image.mp hu with ⟨x,hx,rfl⟩;exact (mem_filter.mp hx).2))
  have hT0:cntF c (fun b=>isTriStep A c b)=0:=by rcases hd.2.2.2.1 with h | ⟨_,_,hd5⟩;exact h;omega
  have hdj:=hd.2.2.2.2.1;have hp:=hd.2.2.2.2.2 h6;omega
 have hdl:n≤14→#c6≤1:=fun hn14=>card_le_one.mpr fun c1 h1 c2 h2=>by
  by_contra hne
  exact heg.2.2.2 _ _ hne (mem_filter.mp h1).2 (by
   rw[(mem_filter.mp h2).2];simp only[cases62,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
   have hdm:10≤ n:=by by_contra hlt;have:=hdk (by omega);exact absurd (card_pos.mpr ⟨c1,h1⟩) (by omega)
   have h14:n=10∨n=11∨n=12∨n=13∨n=14:=by omega
   rcases h14 with h | h | h | h | h <;> (rw[show #A=n from rfl,h];simp))
 have hdo:n≤12→(n / 5)*#c6+#c5≤ n / 5:=fun hn12=>by
  by_cases h60:#c6=0
  · simp only[h60,mul_zero,zero_add];omega
  · have h61:#c6=1:=by have:=hdl (by omega);omega
    have hdq:#c5=0:=card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun d hd=>by
     rcases card_pos.mp (by omega:0<#c6) with ⟨c,hc⟩
     have hne:c≠ d:=fun h=>by have hc6:=(mem_filter.mp hc).2;have hd5:=(mem_filter.mp hd).2;rw[h] at hc6;omega
     have hdm:10≤ n:=by by_contra hlt;have:=hdk (by omega);omega
     exact heg.2.2.2 _ _ hne (mem_filter.mp hc).2 (by
      rw[(mem_filter.mp hd).2];simp only[cases62,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      have h12:n=10∨n=11∨n=12:=by omega
      rcases h12 with h | h | h <;> (rw[show #A=n from rfl,h];simp)))
    rw[h61,hdq];omega
 have hdv:10≤ n→ n≤12→(12 - n)*#c6≤ B 4:=fun _ hn12=>by
  rw[har,show (12 - n)*#c6=c6.sum (fun _ => 12 - n) by rw[sum_const,smul_eq_mul,mul_comm]];refine sum_le_sum fun c hc=>?_;have h6:=(mem_filter.mp hc).2
  have hd:=z42 hA hinj hM hno4 heg (c:=c) (by omega)
  have hdi:#(dom A c∪zb A c)≤ n:=card_le_card (union_subset (filter_subset _ _) (fun u hu=>by rcases mem_image.mp hu with ⟨x,hx,rfl⟩;exact (mem_filter.mp hx).2))
  have hT0:#((dom A c).filter fun b=>isTriStep A c b)=0:=by rcases hd.2.2.2.1 with h | ⟨_,_,hd5⟩;exact h;omega
  have hdj:=hd.2.2.2.2.1;dsimp only[cntF];rw[h6] at hdj;rw[hT0] at hdj;omega
 have hdw:n=10→8*#c6+4*#c4≤8:=fun hn10=>by
  by_cases h60:#c6=0
  · have hcr:(c4:Set (ZMod M)).PairwiseDisjoint (fun c=>dom A c):=fun c1 h1 c2 h2 hne=>
     g.2 c1 c2 hne (by have:=(mem_filter.mp h1).2;omega) (by have:=(mem_filter.mp h2).2;omega)
    have hc:=card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _:c4.biUnion (dom A)⊆A);rw[card_biUnion hcr,sum_congr rfl (fun c h=>(mem_filter.mp h).2),sum_const,smul_eq_mul] at hc
    have hc':#c4*4≤#A:=by convert hc
    have hn':#A=10:=hn10;omega
  · have h61:#c6=1:=by have:=hdl (by omega);omega
    have hdy:#c4=0:=card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun d hd=>by
     rcases card_pos.mp (by omega:0<#c6) with ⟨c,hc⟩
     have hne:c≠ d:=fun h=>by have hc6:=(mem_filter.mp hc).2;have hd4:=(mem_filter.mp hd).2;rw[h] at hc6;omega
     exact heg.2.2.2 _ _ hne (mem_filter.mp hc).2 (by rw[(mem_filter.mp hd).2,show #A=n from rfl,hn10];simp[cases62]))
    rw[h61,hdy]
 have hdz:n=10→ V 2+27*#c6≤30:=fun hn10=>by
  by_cases h60:#c6=0
  · rw[h60];omega
  · have h61:#c6=1:=by have:=hdl (by omega);omega
    rcases card_pos.mp (by omega:0<#c6) with ⟨c0,hc0⟩
    have hV2_le3:V 2≤3:=by
     let c3:=(Finset.univ:Finset (ZMod M)).filter fun c=>#(dom A c)=3
     have hc3_le1:#c3≤1:=card_le_one.mpr fun d1 h1 d2 h2=>by
      by_contra hne
      have hd1:=(mem_filter.mp h1).2;have hd2:=(mem_filter.mp h2).2;have hc06:=(mem_filter.mp hc0).2
      have hea:dom A d1⊆A\dom A c0:=Finset.subset_sdiff.mpr ⟨filter_subset _ _,(g.2 c0 d1 (fun h=>by subst h;omega) (by omega) (by omega)).symm⟩
      have heb:dom A d2⊆A\dom A c0:=Finset.subset_sdiff.mpr ⟨filter_subset _ _,(g.2 c0 d2 (fun h=>by subst h;omega) (by omega) (by omega)).symm⟩
      have hiu:=Finset.card_union_add_card_inter (dom A d1) (dom A d2)
      have hle4:#(dom A d1∪dom A d2)≤4:=by
       have hle:=card_le_card (union_subset hea heb);have hm:#(A\dom A c0)+#(dom A c0)=#A:=card_sdiff_add_card_eq_card (filter_subset _ A);have hn':#A=10:=hn10;omega
      have hint1:=z10 hA hinj hne;omega
     have hdy:#c4=0:=by have:=hdw hn10;omega
     have hdq:#c5=0:=by have:=hdo (by omega);omega
     rw[k 2 (by omega)]
     calc (Finset.univ:Finset (ZMod M)).sum (fun c=>cntF c (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=2∧stepMap c b∉dom A c))
         ≤ c3.sum (fun _ => 3):=by
           rw[← Finset.sum_filter_add_sum_filter_not _ (fun c=>#(dom A c)=3)];have hcv:((Finset.univ:Finset (ZMod M)).filter fun c=>¬#(dom A c)=3).sum (fun c=>
               cntF c (fun b=>3≤#(dom A c)∧#(helpers A b (stepMap c b))=2∧stepMap c b∉dom A c))=0:=
             sum_eq_zero fun c hc=>by
               have hne3:=(mem_filter.mp hc).2;have q:#(dom A c)≤6:=(heg.1 c).1;have ht:=(o c).2.2.2.2.2.2.2.2.1;dsimp only at ht
               have hc4_n:¬#(dom A c)=4:=fun h=>by
                 have hv:0<#c4:=card_pos.mpr ⟨c,by simp[c4,h]⟩;omega
               have hec:#(dom A c)≤2∨#(dom A c)=5∨#(dom A c)=6:=by omega
               rcases hec with h2 | h5 | h6
               · simp only[cntF,card_eq_zero,Finset.filter_eq_empty_iff];intro _ _ hb;omega
               · simp only[h5,Nat.reduceEqDiff,ite_false,add_zero] at ht;convert ht
               · simp only[h6,Nat.reduceEqDiff,ite_false,add_zero] at ht;convert ht
           rw[hcv,add_zero]
           refine sum_le_sum fun c hc=>by dsimp only[cntF];convert (card_le_card (filter_subset _ (dom A c))).trans (le_of_eq (mem_filter.mp hc).2)
       _ = 3*#c3:=by rw[sum_const,smul_eq_mul,mul_comm]
       _≤3:=by omega
    rw[h61];omega
 exact ⟨han,hay,haz,hbb,hE9b,hE9c,
  hI5,hI6,hI4p,hct,hcq,
  hdh,hdk,hdl,hdo,hdv,hdw,hdz⟩
lemma z43 (L:List (ℕ×ℕ)) (f:ℕ×ℕ→ℚ) :
 L.foldl (fun acc p=>acc+f p) 0=(L.map f).sum:=by
 have aux:∀ (l:List (ℕ×ℕ)) (a:ℚ),l.foldl (fun acc p=>acc+f p) a=a+(l.map f).sum:=by
  intro l;induction l with
  | nil=>intro a;simp
  | cons hd tl ih=>intro a;simp only[List.foldl_cons,List.map_cons,List.sum_cons,ih];ring
 simpa using aux L 0
lemma z44 (n s:ℕ):(z2b n s).Nodup:=by
 unfold z2b;dsimp only;split_ifs
 · simp
 · rw[List.nodup_flatMap]
   refine ⟨fun x _ => List.Nodup.map (fun _ _ he=>by have:=congrArg Prod.snd he;omega) List.nodup_range,
    List.nodup_range.pairwise_of_forall_ne (fun x1 _ x2 _ hne p h1 h2=>by
     rcases List.mem_map.mp h1 with ⟨_,_,rfl⟩;rcases List.mem_map.mp h2 with ⟨_,_,he⟩;exact hne (congrArg Prod.fst he).symm)⟩
lemma pivot_sum_ge_card {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hn:#A=7)
 (P:ℕ×ℕ→ Bool) (S:Finset (ZMod M))
 (hS_sub:S⊆layerK A 4)
 (hS_P:∀ z∈S,P (#(plainPivotsL A 4 z),#(triplePivotsL A 4 z))=true)
 (hS_pos:∀ z∈S,0<#(plainPivotsL A 4 z)+#(triplePivotsL A 4 z)) :
 (#S:ℚ) / 128≤
  ((z2b 7 4).filter (fun p=>P p)).foldl (fun acc p=>acc+(z2e A 4 p.1 p.2:ℚ) / 128) 0:=by
 rw[z43];have a:(((z2b 7 4).filter (fun p=>P p)).map fun p=>(z2e A 4 p.1 p.2:ℚ) / 128).sum=
  ((((z2b 7 4).filter (fun p=>P p)).map fun p=>z2e A 4 p.1 p.2).sum:ℚ) / 128:=by
  induction ((z2b 7 4).filter (fun p=>P p)) with
  | nil=>simp
  | cons hd tl ih=>simp only[List.map_cons,List.sum_cons,ih,Nat.cast_add];ring
 rw[a]
 refine div_le_div_of_nonneg_right ?_ (by positivity);have b:((z2b 7 4).filter (fun p=>P p)).Nodup:=(z44 7 4).filter _;rw[← List.sum_toFinset _ b];have c:(((z2b 7 4).filter (fun p=>P p)).toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
  (fun p=>(layerK A 4).filter fun z=>#(plainPivotsL A 4 z)=p.1∧#(triplePivotsL A 4 z)=p.2):=
  fun p1 _ p2 _ hne=>disjoint_left.mpr fun z h1 h2=>
   hne (Prod.ext ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
    ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2))
 have d:S⊆((z2b 7 4).filter (fun p=>P p)).toFinset.biUnion
  (fun p=>(layerK A 4).filter fun z=>#(plainPivotsL A 4 z)=p.1∧#(triplePivotsL A 4 z)=p.2):=by
  intro z hz;refine mem_biUnion.mpr ⟨(#(plainPivotsL A 4 z),#(triplePivotsL A 4 z)),?_,?_⟩
  · rw[List.mem_toFinset,List.mem_filter]
    exact ⟨hn ▸ z2f hA hinj (by decide) (by omega) (hS_pos z hz),hS_P z hz⟩
  · exact mem_filter.mpr ⟨hS_sub hz,rfl,rfl⟩
 have e:#S≤((z2b 7 4).filter (fun p=>P p)).toFinset.sum fun p=>z2e A 4 p.1 p.2:=by
  calc #S≤ _:=card_le_card d
    _ = _:=card_biUnion c
 exact_mod_cast e
lemma z45 {M:ℕ} [NeZero M] {A W:Finset (ZMod M)} {c i:ZMod M}
 (hWA:W⊆A) (hWc:#W=3) (hiD:i∈dom A c) (huW:stepMap c i∈W) :
 let z:=c+ ∑ w∈W,w
 (i∉W→ i∈plainPivotsL A 4 z∧z∈layerK A 4)∧
 (i∈W→ stepMap c i≠ i→ i∈triplePivotsL A 4 z∧z∈layerK A 4):=by
 intro z;have a:i∈A:=(mem_filter.mp hiD).1
 have b:2*i+ ∑ w∈W.erase (stepMap c i),w=z:=by
  have d:=Finset.add_sum_erase W (fun w=>w) huW;change 2*i+ ∑ w∈W.erase (stepMap c i),w=c+ ∑ w∈W,w;rw[← d];unfold stepMap;ring
 have e:#(W.erase (stepMap c i))=2:=by
  rw[card_erase_of_mem huW,hWc]
 have f:z∈layerK A 4:=by
  let V:=W.erase (stepMap c i)
  let m:ZMod M→ℕ:=fun x=>(if x=i then 2 else 0)+(if x∈V then 1 else 0)
  refine mem_filter.mpr ⟨mem_univ _,m,?_,⟨i,a,by simp[m]⟩,?_⟩
  · refine ⟨?_,?_⟩
    · intro x hxA;have g:x≠ i:=fun h=>hxA (h ▸ a);have j:x∉V:=fun h=>hxA (hWA (Finset.mem_of_mem_erase h));simp[m,g,j]
    · simp only[m,sum_add_distrib,Finset.sum_ite_eq',a,ite_true];have k:V⊆A:=(erase_subset _ _).trans hWA
      have l: ∑ x∈A,(if x∈V then 1 else 0)=#V:=by
       rw[Finset.sum_boole,Nat.cast_id];congr 1;ext x;simp only[mem_filter,and_iff_right_iff_imp];exact (k ·)
      rw[l,e]
  · unfold wordSum
    have n: ∑ x∈A,((if x=i then 2 else 0:ℕ):ZMod M)*x=2*i:=by
     have:(fun x:ZMod M=>((if x=i then 2 else 0:ℕ):ZMod M)*x)=fun x=>if x=i then 2*x else 0:=by
      ext x;split_ifs <;> simp
     rw[this,Finset.sum_ite_eq'];simp[a]
    have o: ∑ x∈A,((if x∈V then 1 else 0:ℕ):ZMod M)*x= ∑ w∈V,w:=by
     have k:V⊆A:=(erase_subset _ _).trans hWA
     calc ∑ x∈A,((if x∈V then 1 else 0:ℕ):ZMod M)*x
         = ∑ x∈A,if x∈V then x else 0:=sum_congr rfl fun x _ => by split_ifs <;> simp
       _ = ∑ x∈A.filter (·∈V),x:=(sum_filter _ _).symm
       _ = ∑ w∈V,w:=by congr 1;ext x;simp only[mem_filter,and_iff_right_iff_imp];exact (k ·)
    calc ∑ x∈A,(m x:ZMod M)*x
        =(∑ x∈A,((if x=i then 2 else 0:ℕ):ZMod M)*x)+ ∑ x∈A,((if x∈V then 1 else 0:ℕ):ZMod M)*x:=by
            rw[← sum_add_distrib];refine sum_congr rfl fun x _ => by simp only[m];push_cast;ring
      _ = 2*i+ ∑ w∈V,w:=by rw[n,o]
      _ = z:=b
 constructor
 · intro p
   refine ⟨?_,f⟩;simp only[plainPivotsL,mem_filter];exact ⟨a,W.erase (stepMap c i),mem_powersetCard.mpr ⟨fun w hw=>
    mem_erase.mpr ⟨fun h=>p (h ▸ Finset.mem_of_mem_erase hw),hWA (Finset.mem_of_mem_erase hw)⟩,e⟩,b⟩
 · intro q hne;refine ⟨?_,f⟩;simp only[triplePivotsL,mem_filter];exact ⟨a,W.erase (stepMap c i),mem_powersetCard.mpr ⟨(erase_subset _ _).trans hWA,e⟩,mem_erase.mpr ⟨hne.symm,q⟩,b⟩
theorem n7_c7_bounds {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (hn:#A=7) (hM:M<2^#A) (hno4:No4Dist A)
 (hcds:(∀ c:ZMod M,#(dom A c)≤6∧(#(dom A c)=6→#((dom A c).filter fun x=>2*x - c∈dom A c)≤2))∧
  (∀ x∈A,#((Finset.univ:Finset (ZMod M)).filter fun c=>3≤#(dom A c)∧x∈dom A c)≤3)∧
  (∀ c e:ZMod M,c≠ e→4≤#(dom A c)→3≤#(dom A e)→ Disjoint (dom A c) (dom A e))∧
  (∀ c e:ZMod M,c≠ e→#(dom A c)=6→(#A,#(dom A e))∈cases62→ False)) :
 triSteps5 A=0∨
 (triSteps5 A=3∧
  3≤#((layerK A 4).filter fun z=>3≤#(plainPivotsL A 4 z)∧#(plainPivotsL A 4 z)≤4∧#(plainPivotsL A 4 z)+#(triplePivotsL A 4 z)≤7)∧
  1≤#((layerK A 4).filter fun z=>3≤#(triplePivotsL A 4 z)∧0<#(plainPivotsL A 4 z)+#(triplePivotsL A 4 z)∧#(plainPivotsL A 4 z)+#(triplePivotsL A 4 z)≤7∧(#(plainPivotsL A 4 z)<2∨#(plainPivotsL A 4 z)≤4))):=by
 let c5:=(Finset.univ:Finset (ZMod M)).filter fun c=>#(dom A c)=5
 let c6:=(Finset.univ:Finset (ZMod M)).filter fun c=>#(dom A c)=6
 have h56:5*#c5+6*#c6≤#A:=(centers_E9_to_E12 hA hinj hM hno4 hcds).2.2.2.2.2.2.2.2.2.2.1
 have a:#c5≤1:=by omega
 by_cases hT0:triSteps5 A=0
 · exact Or.inl hT0
 · right
   have d:c5.Nonempty:=by
    by_contra he
    rw[Finset.not_nonempty_iff_eq_empty] at he
    exact hT0 (by unfold triSteps5;change c5.sum _ = 0;rw[he,sum_empty])
   rcases d with ⟨c,hc5m⟩;have f:c5={c}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨hc5m,fun c' hc' =>
    card_le_one.mp a c' hc' c hc5m⟩
   have g:#(dom A c)=5:=(mem_filter.mp hc5m).2
   let D:=dom A c
   let Tri:=D.filter fun b=>isTriStep A c b
   let F2:=D.filter fun b=>z38 A c b
   let L2:=D.filter fun b=>z39 A c b
   let Iso:=D.filter fun b=>z3a A c b
   have j:triSteps5 A=#Tri:=by
    unfold triSteps5;change c5.sum (fun c' =>#((dom A c').filter fun b=>isTriStep A c' b))=#Tri;rw[f,sum_singleton]
   have k:=z42 hA hinj hM hno4 hcds (c:=c) (by omega)
   rcases k with ⟨_,hsumD,hF2L2,hTri_c,_,_⟩
   have l:#Tri=3:=by
    rcases hTri_c with h0 | ⟨h3,_,_⟩
    · exact absurd (j.trans h0) hT0
    · exact h3
   have hF0:#F2=0:=by
    rcases hTri_c with h0 | ⟨_,hf,_⟩
    · exact absurd (j.trans h0) hT0
    · exact hf
   have hsumD':#Tri+#F2+#L2+#Iso=#D:=hsumD;have hF2L2':#F2=#L2:=hF2L2;have hD5':#D=5:=g
   have m:#Iso=2:=by omega
   have n:Tri.Nonempty:=card_pos.mp (by omega)
   rcases n with ⟨b,hbT⟩;have ht:=(mem_filter.mp hbT).2
   set b1:=stepMap c b;set b2:=stepMap c b1
   have o:b≠ b1:=(z33 hA hinj (by omega) ht.1).symm
   have q:b1≠ b2:=(z33 hA hinj (by omega) ht.2.1).symm
   have r:b2≠ b:=fun h=>z33 hA hinj (by omega) ht.2.2.1 (ht.2.2.2.trans h.symm)
   have s:#({b,b1,b2}:Finset (ZMod M))=3:=by
    rw[card_insert_of_notMem (by simp[o,r.symm]),Finset.card_pair q]
   have t:Tri={b,b1,b2}:=(eq_of_subset_of_card_le
    (fun w hw=>by
     simp only[mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl
     · exact hbT
     · exact mem_filter.mpr ⟨ht.2.1,ht.2.1,ht.2.2.1,ht.2.2.2.symm ▸ ht.1,by dsimp only[b1,b2];rw[ht.2.2.2]⟩
     · exact mem_filter.mpr ⟨ht.2.2.1,ht.2.2.1,ht.2.2.2.symm ▸ ht.1,by dsimp only[b1,b2];rw[ht.2.2.2];exact ht.2.1,by dsimp only[b1,b2];rw[ht.2.2.2]⟩)
    (by rw[s];omega)).symm
   rcases card_eq_two.mp m with ⟨d1,d2,hd12,hIso_eq⟩;have u:d1∈Iso:=hIso_eq ▸ Finset.mem_insert_self d1 {d2};have v:d2∈Iso:=hIso_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d2);have y:d1∈D:=(mem_filter.mp u).1;have ha:d2∈D:=(mem_filter.mp v).1;have hb:=(mem_filter.mp u).2;have hd:=(mem_filter.mp v).2
   set u1:=stepMap c d1;set u2:=stepMap c d2
   have hu1A:u1∈A:=by simpa[u1,stepMap,sub_eq_add_neg] using (mem_filter.mp y).2
   have hu2A:u2∈A:=by simpa[u2,stepMap,sub_eq_add_neg] using (mem_filter.mp ha).2
   have hg:u1≠ u2:=fun h=>hd12 (z31 hinj c (mem_filter.mp y).1 (mem_filter.mp ha).1 h);have hh:u1∉D:=hb.2.1;have hi:u2∉D:=hd.2.1;have hbA:b∈A:=(mem_filter.mp ht.1).1;have hb1A:b1∈A:=(mem_filter.mp ht.2.1).1;have hb2A:b2∈A:=(mem_filter.mp ht.2.2.1).1;have hj:d1∉({b,b1,b2}:Finset (ZMod M)):=fun h=>
    hb.2.1 (mem_filter.mp (t.symm ▸ h)).2.2.1
   have hk:d2∉({b,b1,b2}:Finset (ZMod M)):=fun h=>
    hd.2.1 (mem_filter.mp (t.symm ▸ h)).2.2.1
   have mkW:∀ x∈({b,b1,b2}:Finset (ZMod M)),∀ prev∈({b,b1,b2}:Finset (ZMod M)),
    stepMap c prev=x→ prev≠ x→
    let W:Finset (ZMod M):={u1,u2,x}
    let z:=c+ ∑ w∈W,w
    z∈layerK A 4∧3≤#(plainPivotsL A 4 z):=by
    intro x hx prev hp hsp hpx W z
    have hl:x∈D:=by simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl | rfl;exact ht.1;exact ht.2.1;exact ht.2.2.1
    have hm:prev∈D:=by simp only[mem_insert,mem_singleton] at hp;rcases hp with rfl | rfl | rfl;exact ht.1;exact ht.2.1;exact ht.2.2.1
    have hxA:x∈A:=(mem_filter.mp hl).1
    have ho:W⊆A:=fun w hw=>by simp only[W,mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl <;> assumption
    have hq:#W=3:=by
     simp only[W]
     rw[card_insert_of_notMem (by simp only[mem_insert,mem_singleton,not_or];exact ⟨hg,fun h=>hh (h ▸ hl)⟩),
      Finset.card_pair (show u2≠ x from fun h=>hi (h ▸ hl))]
    have hr:=(z45 ho hq y (by simp[W,u1])).1 (by
     simp only[W,mem_insert,mem_singleton,not_or];exact ⟨fun h=>hh (h ▸ y),fun h=>hi (h ▸ y),fun h=>hj (h ▸ hx)⟩)
    have hs:=(z45 ho hq ha (by simp[W,u2])).1 (by
     simp only[W,mem_insert,mem_singleton,not_or];exact ⟨fun h=>hh (h ▸ ha),fun h=>hi (h ▸ ha),fun h=>hk (h ▸ hx)⟩)
    have hhp:=(z45 ho hq hm (by rw[hsp];simp[W])).1 (by
     simp only[W,mem_insert,mem_singleton,not_or];exact ⟨fun h=>hh (h ▸ hm),fun h=>hi (h ▸ hm),hpx⟩)
    refine ⟨hr.2,?_⟩
    have hv:({d1,d2,prev}:Finset (ZMod M))⊆plainPivotsL A 4 z:=fun w hw=>by
     simp only[mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl;exact hr.1;exact hs.1;exact hhp.1
    have hy:#({d1,d2,prev}:Finset (ZMod M))=3:=by
     rw[card_insert_of_notMem (by simp only[mem_insert,mem_singleton,not_or];exact ⟨hd12,fun h=>hj (h ▸ hp)⟩),
      Finset.card_pair (show d2≠ prev from fun h=>hk (h ▸ hp))]
    exact hy ▸ card_le_card hv
   have hW0:=mkW b (by simp) b2 (by simp) ht.2.2.2 r
   have hW1:=mkW b1 (by simp) b (by simp) rfl o
   have hW2:=mkW b2 (by simp) b1 (by simp) rfl q
   have had:∀ x∈({b,b1,b2}:Finset (ZMod M)),c+ ∑ w∈({u1,u2,x}:Finset (ZMod M)),w=c+u1+u2+x:=by
    intro x hx
    have hl:x∈D:=by simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl | rfl;exact ht.1;exact ht.2.1;exact ht.2.2.1
    rw[sum_insert (by simp only[mem_insert,mem_singleton,not_or];exact ⟨hg,fun h=>hh (h ▸ hl)⟩),
     sum_pair (show u2≠ x from fun h=>hi (h ▸ hl))]
    ring
   set z0:=c+ ∑ w∈({u1,u2,b}:Finset (ZMod M)),w
   set z1:=c+ ∑ w∈({u1,u2,b1}:Finset (ZMod M)),w
   set z2:=c+ ∑ w∈({u1,u2,b2}:Finset (ZMod M)),w
   have hz01:z0≠ z1:=fun h=>o (by dsimp[z0,z1] at h;rw[had b (by simp),had b1 (by simp)] at h;linear_combination h)
   have hz02:z0≠ z2:=fun h=>r.symm (by dsimp[z0,z2] at h;rw[had b (by simp),had b2 (by simp)] at h;linear_combination h)
   have hz12:z1≠ z2:=fun h=>q (by dsimp[z1,z2] at h;rw[had b1 (by simp),had b2 (by simp)] at h;linear_combination h)
   have hC30:3≤#((layerK A 4).filter fun z=>3≤#(plainPivotsL A 4 z)∧#(plainPivotsL A 4 z)≤4∧#(plainPivotsL A 4 z)+#(triplePivotsL A 4 z)≤7):=by
    have hy:#({z0,z1,z2}:Finset (ZMod M))=3:=by
     rw[card_insert_of_notMem (by simp[hz01,hz02]),Finset.card_pair hz12]
    calc 3=#({z0,z1,z2}:Finset (ZMod M)):=hy.symm
      _≤ _:=card_le_card fun z hz=>?_
    have hzk:z∈layerK A 4∧3≤#(plainPivotsL A 4 z):=by
     simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl;exact hW0;exact hW1;exact hW2
    have haj:=hn ▸ z2f hA hinj (by decide) (by omega) (by have:=hzk.2;omega:0<#(plainPivotsL A 4 z)+#(triplePivotsL A 4 z))
    have hak:=(by decide:∀ p∈z2b 7 4,p.1≤4∧p.1+p.2≤7) _ haj
    exact mem_filter.mpr ⟨hzk.1,hzk.2,hak.1,hak.2⟩
   let W3:Finset (ZMod M):={b,b1,b2}
   have hal:W3⊆A:=fun w hw=>by simp only[W3,mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl <;> assumption
   have ham:#W3=3:=by simp only[W3];rw[card_insert_of_notMem (by simp[o,r.symm]),Finset.card_pair q]
   have ht0:=(z45 hal ham ht.1 (show stepMap c b∈W3 from Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).2 (Finset.mem_insert_self _ _) o.symm;have ht1:=(z45 hal ham ht.2.1 (show stepMap c b1∈W3 from Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) q.symm
   have ht2:=(z45 hal ham ht.2.2.1 (show stepMap c b2∈W3 by rw[ht.2.2.2];exact Finset.mem_insert_self _ _)).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) (by rw[ht.2.2.2];exact r.symm)
   have hC03:1≤#((layerK A 4).filter fun z=>3≤#(triplePivotsL A 4 z)∧0<#(plainPivotsL A 4 z)+#(triplePivotsL A 4 z)∧#(plainPivotsL A 4 z)+#(triplePivotsL A 4 z)≤7∧(#(plainPivotsL A 4 z)<2∨#(plainPivotsL A 4 z)≤4)):=by
    have har:W3⊆triplePivotsL A 4 (c+ ∑ w∈W3,w):=fun w hw=>by
     simp only[W3,mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl;exact ht0.1;exact ht1.1;exact ht2.1
    have h3le:3≤#(triplePivotsL A 4 (c+ ∑ w∈W3,w)):=ham ▸ card_le_card har
    have haj:=hn ▸ z2f hA hinj (by decide) (by omega) (by omega:0<#(plainPivotsL A 4 (c+ ∑ w∈W3,w))+#(triplePivotsL A 4 (c+ ∑ w∈W3,w)))
    have hak:=(by decide:∀ p∈z2b 7 4,p.1≤4∧p.1+p.2≤7) _ haj
    exact card_pos.mpr ⟨c+ ∑ w∈W3,w,mem_filter.mpr ⟨ht0.2,h3le,by omega,hak.2,Or.inr hak.1⟩⟩
   exact ⟨j.trans l,hC30,hC03⟩
end MC_SEC

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1_H1_R1.H2 :=
by
  intro hss M _ A hA hinj hn hM hno4 d hcds c5 T
  have : Fact (∀{N}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→∑ r∈F,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤9/32) := ⟨hss⟩
  have hno4' : No4Dist A := fun c x hx ⟨h2, h4, h8, hne4, hne8⟩ => by
    have h2A : 2 * x - c ∈ A := (Finset.mem_filter.mp h2).1
    have h4A : 4 * x - 3 * c ∈ A := (Finset.mem_filter.mp h4).1
    rcases hno4 c x (Finset.mem_filter.mp hx).1 h2A h4A h8 with h | h
    · exact hne4 h
    · exact hne8 h
  have hd_eq : ∀ c, dom A c = A.filter fun x => 2 * x - c ∈ A := fun _ => by ext; simp only [dom, Finset.mem_filter]
  have hT_eq : triSteps5 A = T := by
    unfold triSteps5
    refine Finset.sum_congr (by ext c; simp only [c5, Finset.mem_filter, Finset.mem_univ, true_and]; rw [show dom A c = d c from Finset.ext fun x => by simp only [dom, d, Finset.mem_filter]]) fun c hc => ?_
    have hdeq : dom A c = d c := Finset.ext fun x => by simp only [dom, d, Finset.mem_filter]
    have h4 : 4 ≤ #(dom A c) := by rw [hdeq]; have := (Finset.mem_filter.mp hc).2; omega
    refine congrArg Finset.card (by
      rw [← hdeq]
      refine Finset.filter_congr fun b hb => ?_
      constructor
      · intro ht
        refine ⟨hdeq ▸ ht.2.1, hdeq ▸ ((show stepMap c (stepMap c b) = 4 * b - 3 * c by unfold stepMap; ring) ▸ ht.2.2.1), ?_⟩
        have hnt := dom_no_twocycle_ge4 hA hinj h4 hb ht.2.1
        intro h; apply hnt; unfold stepMap; linear_combination h
      · rintro ⟨h1, h2, _⟩
        have h1' : stepMap c b ∈ dom A c := hdeq.symm ▸ h1
        have h2' : stepMap c (stepMap c b) ∈ dom A c := by rwa [show stepMap c (stepMap c b) = 4 * b - 3 * c by unfold stepMap; ring, hdeq]
        exact ⟨hb, h1', h2', dom_step3_is_tri hA hinj hno4' h4 hb h1' h2'⟩)
  have hP_eq : ∀ s z, plainPivotsL A s z = A.filter fun u => ∃ W ∈ (A.erase u).powersetCard (s - 2), 2 * u + ∑ x ∈ W, x = z :=
    fun _ _ => by ext; simp only [plainPivotsL, Finset.mem_filter]
  have hY_eq : ∀ s z, triplePivotsL A s z = A.filter fun u => ∃ W ∈ A.powersetCard (s - 2), u ∈ W ∧ 2 * u + ∑ x ∈ W, x = z :=
    fun _ _ => by ext; simp only [triplePivotsL, Finset.mem_filter]
  have hZ_eq : layerK A 4 = Finset.univ.filter fun z => ∃ mw : ZMod M → ℕ, (∀ w, w ∉ A → mw w = 0) ∧ (∑ w ∈ A, mw w) = 4 ∧ (∃ b ∈ A, 2 ≤ mw b) ∧ (∑ w ∈ A, (mw w : ZMod M) * w) = z := by
    ext z; simp only [layerK, IsWordOf, wordSum, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hn7 := n7_c7_bounds hA hinj hn hM hno4' hcds
  have hP2 : ∀ z, #(plainPivotsL A 4 z) = #(A.filter fun u => ∃ W ∈ (A.erase u).powersetCard 2, 2 * u + ∑ x ∈ W, x = z) :=
    fun z => congrArg Finset.card (by rw [hP_eq]; norm_num only [Nat.reduceSub])
  have hY2 : ∀ z, #(triplePivotsL A 4 z) = #(A.filter fun u => ∃ W ∈ A.powersetCard 2, u ∈ W ∧ 2 * u + ∑ x ∈ W, x = z) :=
    fun z => congrArg Finset.card (by rw [hY_eq]; norm_num only [Nat.reduceSub])
  simpa only [hT_eq, hZ_eq, hP2, hY2] using hn7
