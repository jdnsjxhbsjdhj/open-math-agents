import OMAReductions.R_Arxiv_2607_08366_min_modulus_R3_H3_R1
open Finset
open scoped Classical
open Arxiv.«2607.08366»
lemma card_pos_of_mem {N:ℕ} {A:Finset (ZMod N)} {a:ZMod N} (ha:a∈A):0<#A:=
 card_pos.mpr ⟨a,ha⟩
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
lemma isValidMod_affine_iff {N:ℕ} {A:Finset (ZMod N)} (u:(ZMod N)ˣ) (v:ZMod N) :
 IsValidMod (A.image (fun x=>v+(u:ZMod N)*x))↔IsValidMod A:=by
 constructor
 · intro h;have h2:=z0 u⁻¹ (-(u⁻¹:ZMod N)*v) h;convert h2 using 1;ext a;simp only[mem_image]
   constructor
   · intro ha;refine ⟨v+(u:ZMod N)*a,⟨a,ha,rfl⟩,?_⟩;simp[mul_add,← mul_assoc]
   · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩;convert hb using 1;simp[mul_add,← mul_assoc]
 · exact z0 u v
lemma z1 {N:ℕ} {A:Finset (ZMod N)} (hA:IsValidMod A)
 (h0:(0:ZMod N)∈A) {S T:Finset (ZMod N)}
 (hS:S⊆A.erase 0) (hT:T⊆A.erase 0)
 (hsum: ∑ x∈S,x= ∑ x∈T,x):S=T:=by
 classical
 have a:#S≤#T∨#T≤#S:=le_total _ _;have aux:∀ S T:Finset (ZMod N),S⊆A.erase 0→ T⊆A.erase 0→
  ∑ x∈S,x= ∑ x∈T,x→#S≤#T→ S=T:=by
  intro S T hS hT hsum hle
  let d:=#T - #S
  let R:=A\T
  let m:ZMod N→ℕ:=fun x=>
   (if x∈S then 1 else 0)+(if x∈A\T then 1 else 0)+(if x=0 then d else 0)
  have b: ∑ x∈A,m x=#A:=by
   have h1: ∑ x∈A,(if x∈S then 1 else 0)=#S:=by
    rw[Finset.sum_boole,Nat.cast_id];congr 1;ext x;simp only[mem_filter,and_iff_right_iff_imp];intro hx;exact Finset.mem_of_mem_erase (hS hx)
   have h2: ∑ x∈A,(if x∈A\T then 1 else 0)=#(A\T):=by
    rw[Finset.sum_boole,Nat.cast_id];congr 1;ext x;simp only[mem_filter,and_iff_right_iff_imp];intro hx;exact (mem_sdiff.mp hx).1
   have h3: ∑ x∈A,(if x=0 then d else 0)=d:=by
    simp[h0]
   have c:T⊆A:=hT.trans (erase_subset 0 A)
   calc ∑ x∈A,m x
       =(∑ x∈A,(if x∈S then 1 else 0))+(∑ x∈A,(if x∈A\T then 1 else 0))+
           (∑ x∈A,(if x=0 then d else 0)):=by
           simp only[m,sum_add_distrib]
     _ = #S+#(A\T)+(#T - #S):=by rw[h1,h2,h3]
     _ = #T+#(A\T):=by omega
     _ = #A:=by rw[Finset.card_sdiff_of_subset c];have:=card_le_card c;omega
  have e: ∑ x∈A,(m x:ZMod N)*x= ∑ x∈A,x:=by
   have h1: ∑ x∈A,((if x∈S then 1 else 0:ℕ):ZMod N)*x= ∑ x∈S,x:=by
    calc ∑ x∈A,((if x∈S then 1 else 0:ℕ):ZMod N)*x
        = ∑ x∈A,if x∈S then x else 0:=sum_congr rfl fun x _ => by split_ifs <;> simp
      _ = ∑ x∈A.filter (·∈S),x:=(sum_filter _ _).symm
      _ = ∑ x∈S,x:=by
          congr 1;ext x;simp only[mem_filter,and_iff_right_iff_imp];exact fun hx=>Finset.mem_of_mem_erase (hS hx)
   have h2: ∑ x∈A,((if x∈A\T then 1 else 0:ℕ):ZMod N)*x= ∑ x∈A\T,x:=by
    calc ∑ x∈A,((if x∈A\T then 1 else 0:ℕ):ZMod N)*x
        = ∑ x∈A,if x∈A\T then x else 0:=sum_congr rfl fun x _ => by split_ifs <;> simp
      _ = ∑ x∈A.filter (·∈A\T),x:=(sum_filter _ _).symm
      _ = ∑ x∈A\T,x:=by
          congr 1;ext x;simp only[mem_filter,and_iff_right_iff_imp];exact fun hx=>(mem_sdiff.mp hx).1
   have h3: ∑ x∈A,((if x=0 then d else 0:ℕ):ZMod N)*x=0:=by
    refine sum_eq_zero fun x _ => ?_;split_ifs with hx <;> simp[hx]
   have c:T⊆A:=hT.trans (erase_subset 0 A);have f: ∑ x∈A\T,x+ ∑ x∈T,x= ∑ x∈A,x:=Finset.sum_sdiff c
   calc ∑ x∈A,(m x:ZMod N)*x
       = ∑ x∈A,(((if x∈S then 1 else 0:ℕ):ZMod N)*x+
           ((if x∈A\T then 1 else 0:ℕ):ZMod N)*x+
           ((if x=0 then d else 0:ℕ):ZMod N)*x):=by
           refine sum_congr rfl fun x _ => by simp only[m];push_cast;ring
     _ = (∑ x∈S,x)+(∑ x∈A\T,x)+0:=by
           simp only[sum_add_distrib,h1,h2,h3]
     _ = ∑ x∈A\T,x+ ∑ x∈T,x:=by rw[hsum];ring
     _ = ∑ x∈A,x:=f
  have g:=hA m b e;ext x;by_cases n:x=0
  · subst n
    constructor
    · intro hx;exact absurd rfl (Finset.ne_of_mem_erase (hS hx))
    · intro hx;exact absurd rfl (Finset.ne_of_mem_erase (hT hx))
  · constructor
    · intro o;have j:x∈A:=Finset.mem_of_mem_erase (hS o);have k:=g x j;simp only[m,o,n,ite_true,ite_false,add_zero] at k
      by_contra p
      have l:x∈A\T:=mem_sdiff.mpr ⟨j,p⟩;simp[l] at k
    · intro p;have j:x∈A:=Finset.mem_of_mem_erase (hT p);have k:=g x j;have l:x∉A\T:=fun h=>(mem_sdiff.mp h).2 p;simp only[m,l,n,ite_false,add_zero] at k
      by_contra o
      simp[o] at k
 rcases a with h | h
 · exact aux S T hS hT hsum h
 · exact (aux T S hT hS hsum.symm h).symm
lemma z2 {N:ℕ} [NeZero N] {A:Finset (ZMod N)}
 (hA:IsValidMod A):2^(#A - 1)≤ N:=by
 by_cases f:A.Nonempty
 · rcases f with ⟨a0,ha0⟩
   let B:=A.image (fun x=>-a0+(1:(ZMod N)ˣ)*x)
   have hB:IsValidMod B:=z0 1 (-a0) hA
   have a:(0:ZMod N)∈B:=by
    refine mem_image.mpr ⟨a0,ha0,by simp⟩
   have b:#B=#A:=by
    refine card_image_of_injective A fun x y h=>by simpa using h
   have c:#(B.erase 0)=#A - 1:=by
    rw[card_erase_of_mem a,b]
   have d:Set.InjOn (fun S:Finset (ZMod N)=> ∑ x∈S,x) (B.erase 0).powerset:=by
    intro S hS T hT hsum;exact z1 hB a
     (mem_powerset.mp hS) (mem_powerset.mp hT) hsum
   have e:=Finset.card_le_card_of_injOn (fun S:Finset (ZMod N)=> ∑ x∈S,x)
    (fun _ _ => mem_univ _) d
   simpa[Finset.card_powerset,c,ZMod.card] using e
 · simp only[Finset.not_nonempty_iff_eq_empty.mp f,card_empty,Nat.zero_sub,pow_zero];exact Nat.pos_of_ne_zero (NeZero.ne N)
lemma z3 {N:ℕ} {A S:Finset (ZMod N)} (hA:IsValidMod A)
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
lemma pair_sum_eq_of_inj_double {N:ℕ} {A:Finset (ZMod N)} (hA:IsValidMod A)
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
    have j:=z3 hA f m g h a ha;simp only[m,ite_true] at j;split_ifs at j <;> omega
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
   have j:=z3 hA f m g h;have o:=j c hc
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
lemma antipodal_projection {N:ℕ} (hN:0< N) {A:Finset (ZMod N)} (hA:IsValidMod A)
 (hnot:¬ Set.InjOn (fun x:ZMod N=>2*x) A) :
 ∃ (M:ℕ) (j:N=2*M),0< M∧
  ∃ a∈A,a+(M:ZMod N)∈A∧
   #(A.image (ZMod.castHom (⟨2,by rw[j,mul_comm]⟩:M∣N) (ZMod M)))=#A - 1∧
   IsValidMod (A.image (ZMod.castHom (⟨2,by rw[j,mul_comm]⟩:M∣N) (ZMod M))):=by
 classical
 have:NeZero N:=⟨by omega⟩
 simp only[Set.InjOn,not_forall] at hnot;rcases hnot with ⟨a,ha,b,hb,h2eq,hne⟩;rw[Finset.mem_coe] at ha hb;have c:b - a≠0:=sub_ne_zero.mpr (Ne.symm hne)
 have d:(2:ZMod N)*(b - a)=0:=by rw[mul_sub,h2eq,sub_self]
 have e:N∣2*(b - a).val:=by
  have hz:((2*(b - a).val:ℕ):ZMod N)=0:=by
   push_cast;rw[ZMod.natCast_zmod_val];exact d
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz
 have f:0<(b - a).val:=Nat.pos_of_ne_zero fun h=>
  c ((ZMod.val_eq_zero (b - a)).mp h)
 have hvlt:(b - a).val< N:=ZMod.val_lt _
 have g:2*(b - a).val=N:=by
  rcases e with ⟨k,hk⟩;rcases k with _ | _ | k
  · simp at hk;exact absurd hk (by omega)
  · simpa using hk
  · nlinarith
 let M:ℕ:=(b - a).val
 have j:N=2*M:=g.symm;have l:0< M:=f
 have n:b=a+(M:ZMod N):=by
  have:b - a=(M:ZMod N):=by
   have:=ZMod.natCast_zmod_val (b - a)
   exact this.symm
  exact eq_add_of_sub_eq' this
 rw[n] at hb
 have:NeZero M:=⟨by omega⟩
 have o:(M:ZMod N)≠0:=by
  intro h
  have:=(ZMod.natCast_eq_zero_iff M N).mp h
  have:=Nat.le_of_dvd l this
  omega
 have p:(2:ZMod N)*(M:ZMod N)=0:=by
  have:((2*M:ℕ):ZMod N)=0:=by rw[← j];simp
  simpa using this
 let π:ZMod N→+*ZMod M:=ZMod.castHom (⟨2,by rw[j,mul_comm]⟩:M∣N) (ZMod M)
 have q:∀ x y:ZMod N,π x=π y↔x=y∨x=y+(M:ZMod N):=by
  intro x y
  constructor
  · intro hxy
    have h0:π (x - y)=0:=by rw[map_sub,hxy,sub_self]
    have r:M∣(x - y).val:=by
     have hz:(((x - y).val:ℕ):ZMod M)=0:=by
      have:π (((x - y).val:ℕ):ZMod N)=0:=by
       simpa[ZMod.natCast_zmod_val] using h0
      simpa[π] using this
     exact (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hlt:(x - y).val<2*M:=j ▸ ZMod.val_lt (x - y);rcases r with ⟨k,hk⟩
    have s:k=0∨k=1:=by
     rcases k with _ | _ | k
     · exact Or.inl rfl
     · exact Or.inr rfl
     · nlinarith
    rcases s with rfl | rfl
    · left
      have:x - y=0:=(ZMod.val_eq_zero _).mp (by omega)
      exact eq_of_sub_eq_zero this
    · right
      have:x - y=(M:ZMod N):=by
       have:=ZMod.natCast_zmod_val (x - y)
       rw[show (x - y).val=M by omega] at this;exact this.symm
      exact eq_add_of_sub_eq' this
  · rintro (rfl | rfl)
    · rfl
    · simp[map_add,π]
 have t:∀ x∈A,x+(M:ZMod N)∈A→ x=a∨x=a+(M:ZMod N):=by
  intro x hx hxM
  by_contra hnotx
  push Not at hnotx
  have u:x≠ a:=hnotx.1;have v:x≠ a+(M:ZMod N):=hnotx.2
  have hxaM:x+(M:ZMod N)≠ a:=by
   intro h;apply v
   calc x=x+(M:ZMod N)+(M:ZMod N):=by
           rw[add_assoc,← two_mul,p,add_zero]
     _ = a+(M:ZMod N):=by rw[h]
  have hxbM:x+(M:ZMod N)≠ a+(M:ZMod N):=fun h=>u (add_right_cancel h)
  let S:Finset (ZMod N):={x,a+(M:ZMod N)}
  have w:S⊆A:=by
   intro z hz;simp only[S,mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl;exact hx;exact hb
  have hc:x≠ a+(M:ZMod N):=v
  let m:ZMod N→ℕ:=fun z=>(if z=a then 1 else 0)+(if z=x+(M:ZMod N) then 1 else 0)
  have hd: ∑ z∈A,m z=#S:=by
   simp only[m,sum_add_distrib,Finset.sum_ite_eq',ha,hxM,ite_true,S,
    Finset.card_pair hc]
  have he: ∑ z∈A,(m z:ZMod N)*z= ∑ z∈S,z:=by
   simp only[m,Nat.cast_add,add_mul,sum_add_distrib]
   have hs1: ∑ z∈A,((if z=a then 1 else 0:ℕ):ZMod N)*z=a:=by
    calc ∑ z∈A,((if z=a then 1 else 0:ℕ):ZMod N)*z
        = ∑ z∈A,if z=a then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
      _ = a:=by simp[ha]
   have hs2: ∑ z∈A,((if z=x+(M:ZMod N) then 1 else 0:ℕ):ZMod N)*z=
    x+(M:ZMod N):=by
    calc ∑ z∈A,((if z=x+(M:ZMod N) then 1 else 0:ℕ):ZMod N)*z
        = ∑ z∈A,if z=x+(M:ZMod N) then z else 0:=
            sum_congr rfl fun z _ => by split_ifs <;> simp
      _ = x+(M:ZMod N):=by simp[hxM]
   rw[hs1,hs2,sum_pair hc];ring
  have hh:=z3 hA w m hd he a ha
  have hi:a∉S:=by simp[S,Ne.symm u,o]
  simp only[m,ite_true,hi,ite_false] at hh;omega
 have hj:#(A.image π)=#A - 1:=by
  have hl:(A.erase (a+(M:ZMod N))).image π=A.image π:=by
   ext y;simp only[mem_image,mem_erase]
   constructor
   · rintro ⟨x,⟨_,hx⟩,rfl⟩;exact ⟨x,hx,rfl⟩
   · rintro ⟨x,hx,rfl⟩
     by_cases h:x=a+(M:ZMod N)
     · subst h;refine ⟨a,⟨?_,ha⟩,((q (a+(M:ZMod N)) a).mpr (Or.inr rfl)).symm⟩;intro h1;apply o;linear_combination -h1
     · exact ⟨x,⟨h,hx⟩,rfl⟩
  rw[← hl,card_image_of_injOn]
  · exact card_erase_of_mem hb
  · intro x hx y hy hxy
    rw[Finset.mem_coe,mem_erase] at hx hy;rcases (q x y).mp hxy with rfl | hxm
    · rfl
    · exfalso
      have h1:=t y hy.2 (hxm ▸ hx.2);rcases h1 with rfl | rfl
      · exact hx.1 hxm
      · exact hy.1 rfl
 have hm:IsValidMod (A.image π):=by
  intro m' hm'_card hm'_sum y hy;have hn:∀ z∈A.image π,∃ x∈A,π x=z:=fun z hz=>mem_image.mp hz
  let lift:ZMod M→ ZMod N:=fun z=>
   if h:z∈A.image π then (hn z h).choose else 0
  have ho:∀ z∈A.image π,lift z∈A:=fun z hz=>by
   simp only[lift,hz,dif_pos];exact (hn z hz).choose_spec.1
  have hlift_π:∀ z∈A.image π,π (lift z)=z:=fun z hz=>by
   simp only[lift,hz,dif_pos];exact (hn z hz).choose_spec.2
  let lift':ZMod M→ ZMod N:=fun z=>if z=π a then a else lift z
  have hp:∀ z∈A.image π,lift' z∈A:=fun z hz=>by
   simp only[lift'];split_ifs with h
   · exact ha
   · exact ho z hz
  have hlift'_π:∀ z∈A.image π,π (lift' z)=z:=fun z hz=>by
   simp only[lift'];split_ifs with h
   · exact h.symm
   · exact hlift_π z hz
  have hq:Set.InjOn lift' (A.image π):=by
   intro z1 hz1 z2 hz2 heq;rw[← hlift'_π z1 hz1,← hlift'_π z2 hz2,heq]
  have hr:(A.image π).image lift' =A.erase (a+(M:ZMod N)):=by
   apply eq_of_subset_of_card_le
   · intro x hx
     rcases mem_image.mp hx with ⟨z,hz,rfl⟩;refine mem_erase.mpr ⟨?_,hp z hz⟩;intro hah
     have hs:z=π a:=by
      rw[← hlift'_π z hz,hah];exact (q (a+(M:ZMod N)) a).mpr (Or.inr rfl)
     simp only[lift',hs,ite_true] at hah;apply o;linear_combination -hah
   · rw[card_image_of_injOn hq,hj,card_erase_of_mem hb]
  let Δ:ZMod N:= ∑ x∈A,x - ∑ z∈A.image π,(m' z:ZMod N)*lift' z
  have hπΔ:π Δ=π a:=by
   simp only[Δ,map_sub,map_sum,map_mul,map_natCast]
   have ht: ∑ x∈A,π x=(∑ z∈A.image π,z)+π a:=by
    have hu:=sum_erase_add A π hb;rw[← hu,← hr,sum_image (fun z1 hz1 z2 hz2 heq=>hq hz1 hz2 heq)]
    have: ∑ z∈A.image π,π (lift' z)= ∑ z∈A.image π,z:=
     sum_congr rfl fun z hz=>hlift'_π z hz
    rw[this,(q (a+(M:ZMod N)) a).mpr (Or.inr rfl)]
   have hv: ∑ x∈A.image π,(m' x:ZMod M)*π (lift' x)=
    ∑ x∈A.image π,(m' x:ZMod M)*x:=
    sum_congr rfl fun z hz=>by rw[hlift'_π z hz]
   rw[ht,hv,hm'_sum];ring
  have hΔ_cases:Δ=a∨Δ=a+(M:ZMod N):=(q Δ a).mp hπΔ
  let m:ZMod N→ℕ:=fun x=>
   (if x∈A.erase (a+(M:ZMod N)) then m' (π x) else 0)+(if x=Δ then 1 else 0)
  have hΔ_mem:Δ∈A:=by
   rcases hΔ_cases with h | h <;> rw[h] <;> assumption
  have hd: ∑ x∈A,m x=#A:=by
   have h1: ∑ x∈A,(if x∈A.erase (a+(M:ZMod N)) then m' (π x) else 0)=
    ∑ z∈A.image π,m' z:=by
    rw[← sum_filter,show A.filter (·∈A.erase (a+(M:ZMod N)))=
     A.erase (a+(M:ZMod N)) by ext x;simp]
    rw[← hr,sum_image (fun z1 hz1 z2 hz2 heq=>hq hz1 hz2 heq)]
    exact sum_congr rfl fun z hz=>by rw[hlift'_π z hz]
   have h2: ∑ x∈A,(if x=Δ then 1 else 0)=1:=by simp[hΔ_mem]
   rw[show ∑ x∈A,m x=_+_ from sum_add_distrib,h1,h2,hm'_card,hj]
   have:=card_pos.mpr ⟨a,ha⟩;omega
  have he: ∑ x∈A,(m x:ZMod N)*x= ∑ x∈A,x:=by
   have h1: ∑ x∈A,((if x∈A.erase (a+(M:ZMod N)) then m' (π x) else 0:ℕ):ZMod N)*x=
    ∑ z∈A.image π,(m' z:ZMod N)*lift' z:=by
    calc _ = ∑ x∈A,if x∈A.erase (a+(M:ZMod N)) then (m' (π x):ZMod N)*x else 0:=
            sum_congr rfl fun x _ => by split_ifs <;> simp
      _ = ∑ x∈A.erase (a+(M:ZMod N)),(m' (π x):ZMod N)*x:=by
            rw[← sum_filter];congr 1;ext x;simp
      _ = ∑ z∈A.image π,(m' (π (lift' z)):ZMod N)*lift' z:=by
            rw[← hr,sum_image (fun z1 hz1 z2 hz2 heq=>hq hz1 hz2 heq)]
      _ = ∑ z∈A.image π,(m' z:ZMod N)*lift' z:=
            sum_congr rfl fun z hz=>by rw[hlift'_π z hz]
   have h2: ∑ x∈A,((if x=Δ then 1 else 0:ℕ):ZMod N)*x=Δ:=by
    simp[hΔ_mem]
   calc ∑ x∈A,(m x:ZMod N)*x
       =(∑ x∈A,((if x∈A.erase (a+(M:ZMod N)) then m' (π x) else 0:ℕ):ZMod N)*x)+
           ∑ x∈A,((if x=Δ then 1 else 0:ℕ):ZMod N)*x:=by
           rw[← sum_add_distrib]
           refine sum_congr rfl fun x _ => by simp only[m];push_cast;ring
     _ = (∑ z∈A.image π,(m' z:ZMod N)*lift' z)+Δ:=by rw[h1,h2]
     _ = ∑ x∈A,x:=by simp only[Δ];ring
  have hw:=hA m hd he
  have hΔ_eq:Δ=a+(M:ZMod N):=by
   rcases hΔ_cases with h | h
   · exfalso;have hma:=hw a ha;have hmb:=hw (a+(M:ZMod N)) hb;have hab:a+(M:ZMod N)∉A.erase (a+(M:ZMod N)):=Finset.notMem_erase _ _
     have hac:a+(M:ZMod N)≠Δ:=by
      rw[h];intro heq;apply o;linear_combination heq
     simp only[m,hab,hac,ite_false,add_zero] at hmb;omega
   · exact h
  have had:lift' y∈A:=hp y hy;have hmy:=hw (lift' y) had
  have haf:lift' y∈A.erase (a+(M:ZMod N)):=by
   rw[← hr];exact Finset.mem_image_of_mem lift' hy
  have hy_ne_Δ:lift' y≠Δ:=by
   rw[hΔ_eq];exact (mem_erase.mp haf).1
  simp only[m,haf,hy_ne_Δ,ite_true,ite_false,add_zero,hlift'_π y hy] at hmy;exact hmy
 exact ⟨M,j,l,a,ha,hb,hj,hm⟩
abbrev PN:=Nat×Nat
def z4 (a b:PN):PN:=(Nat.add a.1 b.1,Nat.add a.2 b.2)
def z5 (a:PN):Bool:=Nat.blt a.2 a.1
def z6 (a:PN):Nat:=if Nat.blt a.1 a.2 then a.1 else a.2
def z7 (a:PN) (m:Nat):PN:=(Nat.sub a.1 m,Nat.sub a.2 m)
def z8 (a:PN):PN:=(Nat.div a.1 2,Nat.div a.2 2)
structure V4 (α:Type) where mk :: (a0:α) (a1:α) (a2:α) (a3:α)
structure V5 (α:Type) where mk :: (a0:α) (a1:α) (a2:α) (a3:α) (a4:α)
structure V6 (α:Type) where mk :: (a0:α) (a1:α) (a2:α) (a3:α) (a4:α) (a5:α)
def z9 {α β} (f:α→β) (x:V4 α):V4 β:=⟨f x.a0,f x.a1,f x.a2,f x.a3⟩
def za {α β} (f:α→β) (x:V5 α):V5 β:=⟨f x.a0,f x.a1,f x.a2,f x.a3,f x.a4⟩
def zb {α β} (f:α→β) (x:V6 α):V6 β:=⟨f x.a0,f x.a1,f x.a2,f x.a3,f x.a4,f x.a5⟩
def zc {α} (add:α→α→α) (x y:V4 α):V4 α:=⟨add x.a0 y.a0,add x.a1 y.a1,add x.a2 y.a2,add x.a3 y.a3⟩
def zd {α} (add:α→α→α) (x y:V5 α):V5 α:=⟨add x.a0 y.a0,add x.a1 y.a1,add x.a2 y.a2,add x.a3 y.a3,add x.a4 y.a4⟩
def ze {α} (add:α→α→α) (x y:V6 α):V6 α:=⟨add x.a0 y.a0,add x.a1 y.a1,add x.a2 y.a2,add x.a3 y.a3,add x.a4 y.a4,add x.a5 y.a5⟩
def zf {α} (p:α→ Bool) (x:V4 α):Bool:=p x.a0 && p x.a1 && p x.a2 && p x.a3
def z10 {α} (p:α→ Bool) (x:V5 α):Bool:=p x.a0 && p x.a1 && p x.a2 && p x.a3 && p x.a4
def z11 {α} (p:α→ Bool) (x:V6 α):Bool:=p x.a0 && p x.a1 && p x.a2 && p x.a3 && p x.a4 && p x.a5
def dcL4 {α} (add:α→α→α) (x:V4 α):V4 α:=
 let b0:=add x.a0 x.a1;let b1:=add x.a1 x.a2;let b2:=add x.a2 x.a3
 let c0:=add b0 b1;let c1:=add b1 b2;let d0:=add c0 c1
 let s1:=fun v=>add v v;let s2:=fun v=>s1 (s1 v);let s3:=fun v=>s2 (s1 v)
 ⟨s3 x.a0,s2 b0,s1 c0,d0⟩
def dcR4 {α} (add:α→α→α) (x:V4 α):V4 α:=
 let b0:=add x.a0 x.a1;let b1:=add x.a1 x.a2;let b2:=add x.a2 x.a3
 let c0:=add b0 b1;let c1:=add b1 b2;let d0:=add c0 c1
 let s1:=fun v=>add v v;let s2:=fun v=>s1 (s1 v);let s3:=fun v=>s2 (s1 v)
 ⟨d0,s1 c1,s2 b2,s3 x.a3⟩
def dcL5 {α} (add:α→α→α) (x:V5 α):V5 α:=
 let b0:=add x.a0 x.a1;let b1:=add x.a1 x.a2;let b2:=add x.a2 x.a3;let b3:=add x.a3 x.a4
 let c0:=add b0 b1;let c1:=add b1 b2;let c2:=add b2 b3
 let d0:=add c0 c1;let d1:=add c1 c2;let e0:=add d0 d1
 let s1:=fun v=>add v v;let s2:=fun v=>s1 (s1 v);let s3:=fun v=>s2 (s1 v);let s4:=fun v=>s2 (s2 v)
 ⟨s4 x.a0,s3 b0,s2 c0,s1 d0,e0⟩
def dcR5 {α} (add:α→α→α) (x:V5 α):V5 α:=
 let b0:=add x.a0 x.a1;let b1:=add x.a1 x.a2;let b2:=add x.a2 x.a3;let b3:=add x.a3 x.a4
 let c0:=add b0 b1;let c1:=add b1 b2;let c2:=add b2 b3
 let d0:=add c0 c1;let d1:=add c1 c2;let e0:=add d0 d1
 let s1:=fun v=>add v v;let s2:=fun v=>s1 (s1 v);let s3:=fun v=>s2 (s1 v);let s4:=fun v=>s2 (s2 v)
 ⟨e0,s1 d1,s2 c2,s3 b3,s4 x.a4⟩
def dcL6 {α} (add:α→α→α) (x:V6 α):V6 α:=
 let b0:=add x.a0 x.a1;let b1:=add x.a1 x.a2;let b2:=add x.a2 x.a3;let b3:=add x.a3 x.a4;let b4:=add x.a4 x.a5
 let c0:=add b0 b1;let c1:=add b1 b2;let c2:=add b2 b3;let c3:=add b3 b4
 let d0:=add c0 c1;let d1:=add c1 c2;let d2:=add c2 c3
 let e0:=add d0 d1;let e1:=add d1 d2;let f0:=add e0 e1
 let s1:=fun v=>add v v;let s2:=fun v=>s1 (s1 v);let s3:=fun v=>s2 (s1 v);let s4:=fun v=>s2 (s2 v);let s5:=fun v=>s4 (s1 v)
 ⟨s5 x.a0,s4 b0,s3 c0,s2 d0,s1 e0,f0⟩
def dcR6 {α} (add:α→α→α) (x:V6 α):V6 α:=
 let b0:=add x.a0 x.a1;let b1:=add x.a1 x.a2;let b2:=add x.a2 x.a3;let b3:=add x.a3 x.a4;let b4:=add x.a4 x.a5
 let c0:=add b0 b1;let c1:=add b1 b2;let c2:=add b2 b3;let c3:=add b3 b4
 let d0:=add c0 c1;let d1:=add c1 c2;let d2:=add c2 c3
 let e0:=add d0 d1;let e1:=add d1 d2;let f0:=add e0 e1
 let s1:=fun v=>add v v;let s2:=fun v=>s1 (s1 v);let s3:=fun v=>s2 (s1 v);let s4:=fun v=>s2 (s2 v);let s5:=fun v=>s4 (s1 v)
 ⟨f0,s1 e1,s2 d2,s3 c3,s4 b4,s5 x.a5⟩
abbrev B5:=V6 (V5 (V4 (V4 PN)))
def z12 (x:B5):Bool:=z11 (z10 (zf (zf z5))) x
def b5Add (x y:B5):B5:=ze (zd (zc (zc z4))) x y
def z13 (f:PN→ PN) (x:B5):B5:=zb (za (z9 (z9 f))) x
def z14 (x:B5):B5:=z13 (fun p=>let m:=z6 p;z7 p m) x
def b5Half (x:B5):B5:=z13 z8 x
def z15 (x:B5):B5:=dcL6 (zd (zc (zc z4))) x
def z16 (x:B5):B5:=dcR6 (zd (zc (zc z4))) x
def z17 (x:B5):B5:=zb (dcL5 (zc (zc z4))) x
def z18 (x:B5):B5:=zb (dcR5 (zc (zc z4))) x
def z19 (x:B5):B5:=zb (za (dcL4 (zc z4))) x
def z1a (x:B5):B5:=zb (za (dcR4 (zc z4))) x
def z1b (x:B5):B5:=zb (za (z9 (dcL4 z4))) x
def z1c (x:B5):B5:=zb (za (z9 (dcR4 z4))) x
def z1d (ax side:Nat) (x:B5):B5:=
 match ax,side with
 | 0,0=>z15 x | 0,_ => z16 x
 | 1,0=>z17 x | 1,_ => z18 x
 | 2,0=>z19 x | 2,_ => z1a x
 | _,0=>z1b x | _,_ => z1c x
inductive T where | L | S (ax:Nat) (l r:T)
def z1e (x:B5):T→ Bool
 | .L=>z12 x
 | .S ax l r=>let xt:=z14 x;z1e (z1d ax 0 xt) l && z1e (z1d ax 1 xt) r
def g5P:B5:=(.mk (.mk (.mk (.mk (835110,0) (1007640,0) (1541610,0) (2758860,0)) (.mk (629910,0) (974040,0) (1439610,0) (2348460,0)) (.mk (629910,0) (974040,0) (1439610,0) (2348460,0)) (.mk (835110,0) (1007640,0) (1541610,0) (2758860,0))) (.mk (.mk (835110,0) (1113660,0) (1846170,0) (3313980,0)) (.mk (629910,0) (1051260,0) (1642770,0) (2640780,0)) (.mk (629910,0) (1022460,0) (1541370,0) (2377980,0)) (.mk (835110,0) (1027260,0) (1541970,0) (2525580,0))) (.mk (.mk (835110,0) (1161510,0) (2008470,0) (3713580,0)) (.mk (629910,0) (1104510,0) (1801270,0) (2952780,0)) (.mk (629910,0) (1081110,0) (1696070,0) (2602380,0)) (.mk (835110,0) (1091310,0) (1692870,0) (2662380,0))) (.mk (.mk (835110,0) (1124190,0) (1947510,0) (3795660,0)) (.mk (629910,0) (1076790,0) (1744110,0) (2942460,0)) (.mk (629910,0) (1062990,0) (1642710,0) (2499660,0)) (.mk (835110,0) (1082790,0) (1643310,0) (2467260,0))) (.mk (.mk (835110,0) (1361700,0) (2743290,0) (5720220,0)) (.mk (629910,0) (1238100,0) (2281290,0) (4229820,0)) (.mk (629910,0) (1148100,0) (1921290,0) (3149820,0)) (.mk (835110,0) (1091700,0) (1663290,0) (2480220,0)))) (.mk (.mk (.mk (835110,0) (1023336,0) (1541898,0) (2572236,0)) (.mk (1697310,0) (230376,0) (0,201582) (2764476,0)) (.mk (0,1339290) (0,1200984) (0,3883062) (0,4840884)) (.mk (4037310,0) (0,1254744) (0,3382542) (4380156,0))) (.mk (.mk (835110,0) (1089828,0) (1727874,0) (2890188,0)) (.mk (1697310,0) (974868,0) (1913394,0) (6520428,0)) (.mk (0,1339290) (0,354492) (0,1867086) (0,2902932)) (.mk (4037310,0) (0,882252) (0,3493566) (0,755892))) (.mk (.mk (835110,0) (1114650,0) (1821090,0) (3151620,0)) (.mk (1697310,0) (1326090,0) (3090810,0) (9370260,0)) (.mk (0,1339290) (431130,0) (318530,0) (783300,0)) (.mk (4037310,0) (445770,0) (0,375750) (2014740,0))) (.mk (.mk (835110,0) (1051452,0) (1682496,0) (3078432,0)) (.mk (1697310,0) (1030692,0) (2570616,0) (9793872,0)) (.mk (0,1339290) (95532,0) (0,507264) (0,144288)) (.mk (4037310,0) (261972,0) (0,1431144) (0,2112048))) (.mk (.mk (835110,0) (1240884,0) (2334042,0) (4714524,0)) (.mk (1697310,0) (2742324,0) (8313762,0) (23713164,0)) (.mk (0,1339290) (1805364,0) (5155482,0) (13314204,0)) (.mk (4037310,0) (446004,0) (0,1020798) (0,1858356)))) (.mk (.mk (.mk (835110,0) (1065690,0) (1632510,0) (2607660,0)) (.mk (2764710,0) (0,245550) (0,1806210) (187020,0)) (.mk (0,3308490) (0,1715190) (0,5166930) (0,7727220)) (.mk (7239510,0) (688770,0) (3790350,0) (28112940,0))) (.mk (.mk (835110,0) (1109529,0) (1750527,0) (2789694,0)) (.mk (2764710,0) (522789,0) (290307,0) (3546054,0)) (.mk (0,3308490) (0,1374351) (0,5147913) (0,11703186)) (.mk (7239510,0) (0,549891) (0,2324133) (6289974,0))) (.mk (.mk (835110,0) (1128198,0) (1825284,0) (3014208,0)) (.mk (2764710,0) (803558,0) (1381364,0) (6723168,0)) (.mk (0,3308490) (0,515482) (0,2892556) (0,8477472)) (.mk (7239510,0) (1203078,0) (1243524,0) (6660288,0))) (.mk (.mk (835110,0) (1055997,0) (1659681,0) (2887002,0)) (.mk (2764710,0) (0,175443) (0,849639) (5085162,0)) (.mk (0,3308490) (0,1667283) (0,5986959) (0,13222278)) (.mk (7239510,0) (612477,0) (0,1512279) (0,2787318))) (.mk (.mk (835110,0) (1214226,0) (2217618,0) (4335876,0)) (.mk (2764710,0) (2300586,0) (7741698,0) (26920836,0)) (.mk (0,3308490) (828546,0) (2543778,0) (8012196,0)) (.mk (7239510,0) (830106,0) (0,1136142) (0,3142044)))) (.mk (.mk (.mk (835110,0) (1087902,0) (1673046,0) (2584332,0)) (.mk (3832110,0) (400062,0) (0,467874) (1808892,0)) (.mk (0,5277690) (0,866178) (0,2314794) (0,2156148)) (.mk (10441710,0) (3337182,0) (14492286,0) (64561212,0))) (.mk (.mk (835110,0) (1120788,0) (1758204,0) (2700648,0)) (.mk (3832110,0) (1104648,0) (1347384,0) (4245408,0)) (.mk (0,5277690) (0,1367892) (0,5303436) (0,14067432)) (.mk (10441710,0) (0,248832) (165744,0) (21634128,0))) (.mk (.mk (835110,0) (1145004,0) (1849602,0) (2958444,0)) (.mk (3832110,0) (1502364,0) (2914282,0) (8874204,0)) (.mk (0,5277690) (0,122676) (0,2039038) (0,9423636)) (.mk (10441710,0) (2317884,0) (5349642,0) (21936924,0))) (.mk (.mk (835110,0) (1075500,0) (1692090,0) (2847420,0)) (.mk (3832110,0) (0,20340) (0,607830) (6013980,0)) (.mk (0,5277690) (0,1622580) (0,5997750) (0,15177060)) (.mk (10441710,0) (2316780,0) (3882330,0) (13146300,0))) (.mk (.mk (835110,0) (1214226,0) (2191518,0) (4179276,0)) (.mk (3832110,0) (2989986,0) (10141398,0) (34385436,0)) (.mk (0,5277690) (1787346,0) (5785278,0) (14601996,0)) (.mk (10441710,0) (3654306,0) (7483158,0) (18700956,0)))) (.mk (.mk (.mk (835110,0) (1084572,0) (1647306,0) (2469852,0)) (.mk (4899510,0) (0,45588) (0,2479974) (0,3576708)) (.mk (0,7246890) (0,2726148) (0,6553254) (0,6620868)) (.mk (13643910,0) (1106892,0) (13907466,0) (91833372,0))) (.mk (.mk (835110,0) (1113030,0) (1719180,0) (2559600,0)) (.mk (4899510,0) (718470,0) (0,576300) (0,1323360)) (.mk (0,7246890) (0,4430490) (0,13629780) (0,28627920)) (.mk (13643910,0) (0,6269850) (0,12961260) (19141920,0))) (.mk (.mk (835110,0) (1149318,0) (1846794,0) (2889828,0)) (.mk (4899510,0) (1631358,0) (2661114,0) (7146468,0)) (.mk (0,7246890) (0,2509002) (0,8486566) (0,20826492)) (.mk (13643910,0) (0,3207762) (0,7116246) (17466948,0))) (.mk (.mk (835110,0) (1089036,0) (1716948,0) (2834136,0)) (.mk (4899510,0) (0,84324) (0,1099932) (5168376,0)) (.mk (0,7246890) (0,3912084) (0,11974812) (0,24918984)) (.mk (13643910,0) (0,2330244) (0,6427692) (11068056,0))) (.mk (.mk (835110,0) (1214784,0) (2177442,0) (4088124,0)) (.mk (4899510,0) (3441024,0) (11749362,0) (39959964,0)) (.mk (0,7246890) (516864,0) (3375282,0) (14034204,0)) (.mk (13643910,0) (506304,0) (1535202,0) (24806844,0)))) (.mk (.mk (.mk (835110,0) (1091700,0) (1663290,0) (2480220,0)) (.mk (5966910,0) (38100,0) (0,2635710) (0,4176180)) (.mk (0,9216090) (4658100,0) (18967290,0) (56537820,0)) (.mk (16846110,0) (25031700,0) (97072290,0) (307742220,0))) (.mk (.mk (835110,0) (1117080,0) (1725930,0) (2551500,0)) (.mk (5966910,0) (850680,0) (0,676470) (0,2171700)) (.mk (0,9216090) (377880,0) (3683130,0) (16195500,0)) (.mk (16846110,0) (9778680,0) (45404730,0) (180773100,0))) (.mk (.mk (835110,0) (1166790,0) (1893810,0) (2962260,0)) (.mk (5966910,0) (2542790,0) (5023610,0) (11723460,0)) (.mk (0,9216090) (2252390,0) (8535410,0) (22815060,0)) (.mk (16846110,0) (10375590,0) (43029210,0) (159357060,0))) (.mk (.mk (835110,0) (1117080,0) (1795680,0) (2970000,0)) (.mk (5966910,0) (850680,0) (1673280,0) (11926800,0)) (.mk (0,9216090) (377880,0) (3812880,0) (16974000,0)) (.mk (16846110,0) (9778680,0) (38814480,0) (141231600,0))) (.mk (.mk (835110,0) (1231200,0) (2221290,0) (4154220,0)) (.mk (5966910,0) (4737600,0) (16162290,0) (52217820,0)) (.mk (0,9216090) (4917600,0) (20005290,0) (59651820,0)) (.mk (16846110,0) (11851200,0) (44350290,0) (149576220,0)))))
def g5T:T:=(T.S 2 (T.S 0 (T.S 1 (T.S 3 (T.S 2 T.L (T.S 1 (T.S 0 (T.S 3 T.L (T.S 3 T.L T.L)) (T.S 3 T.L (T.S 3 T.L (T.S 2 T.L (T.S 1 (T.S 0 (T.S 3 (T.S 0 T.L T.L) (T.S 2 T.L (T.S 0 (T.S 1 (T.S 3 (T.S 0 T.L T.L) (T.S 0 T.L T.L)) T.L) (T.S 1 T.L T.L)))) T.L) (T.S 0 T.L T.L)))))) (T.S 0 T.L T.L))) (T.S 2 T.L (T.S 1 (T.S 0 T.L (T.S 2 T.L (T.S 3 (T.S 1 (T.S 0 (T.S 2 T.L (T.S 0 (T.S 1 T.L T.L) T.L)) T.L) (T.S 0 T.L T.L)) T.L))) (T.S 0 T.L (T.S 3 T.L T.L))))) (T.S 3 T.L T.L)) (T.S 1 (T.S 2 (T.S 3 T.L T.L) (T.S 3 (T.S 3 T.L (T.S 1 T.L T.L)) (T.S 1 T.L T.L))) (T.S 3 T.L T.L))) (T.S 0 (T.S 1 (T.S 3 (T.S 2 (T.S 0 (T.S 1 (T.S 3 T.L (T.S 2 (T.S 3 T.L (T.S 1 (T.S 2 (T.S 3 T.L T.L) T.L) T.L)) (T.S 3 T.L T.L))) T.L) (T.S 3 T.L (T.S 1 (T.S 2 (T.S 3 (T.S 1 (T.S 0 T.L T.L) T.L) (T.S 0 (T.S 1 (T.S 2 (T.S 3 (T.S 0 (T.S 1 (T.S 2 (T.S 0 T.L T.L) T.L) T.L) (T.S 2 T.L T.L)) (T.S 0 (T.S 1 (T.S 2 (T.S 3 (T.S 0 (T.S 1 (T.S 2 (T.S 3 T.L (T.S 0 T.L T.L)) (T.S 3 T.L T.L)) T.L) (T.S 1 (T.S 2 T.L T.L) (T.S 2 T.L T.L))) (T.S 0 (T.S 1 (T.S 2 T.L T.L) T.L) (T.S 1 (T.S 2 T.L T.L) T.L))) (T.S 3 (T.S 0 T.L T.L) (T.S 0 T.L T.L))) (T.S 2 (T.S 3 T.L T.L) (T.S 3 T.L T.L))) (T.S 1 (T.S 2 T.L T.L) (T.S 2 T.L (T.S 3 T.L T.L))))) (T.S 3 (T.S 0 T.L T.L) (T.S 0 (T.S 1 T.L T.L) T.L))) (T.S 2 (T.S 3 T.L (T.S 2 (T.S 0 T.L (T.S 1 T.L T.L)) (T.S 0 T.L (T.S 1 (T.S 3 T.L (T.S 2 T.L T.L)) (T.S 3 T.L T.L))))) (T.S 3 T.L (T.S 0 T.L (T.S 2 (T.S 1 (T.S 3 T.L T.L) (T.S 3 T.L T.L)) T.L))))) (T.S 2 (T.S 1 T.L (T.S 3 T.L (T.S 2 (T.S 0 (T.S 1 T.L T.L) T.L) (T.S 0 (T.S 1 T.L (T.S 3 T.L (T.S 2 T.L (T.S 0 T.L T.L)))) T.L)))) (T.S 1 T.L (T.S 3 T.L (T.S 2 (T.S 0 (T.S 1 T.L (T.S 3 T.L (T.S 2 (T.S 0 T.L T.L) T.L))) T.L) T.L)))))) (T.S 3 T.L (T.S 0 (T.S 1 T.L T.L) T.L))) (T.S 2 (T.S 0 (T.S 3 T.L (T.S 2 T.L (T.S 1 (T.S 3 T.L T.L) T.L))) (T.S 2 (T.S 1 (T.S 3 T.L (T.S 3 T.L (T.S 0 (T.S 1 (T.S 3 T.L (T.S 0 T.L T.L)) T.L) (T.S 2 T.L (T.S 1 T.L T.L))))) T.L) (T.S 1 (T.S 3 T.L (T.S 3 T.L (T.S 2 (T.S 1 (T.S 0 (T.S 3 T.L (T.S 2 (T.S 0 T.L T.L) (T.S 0 T.L T.L))) T.L) (T.S 0 T.L T.L)) (T.S 0 (T.S 1 T.L T.L) T.L)))) T.L))) (T.S 1 (T.S 3 T.L (T.S 0 T.L T.L)) T.L))))) (T.S 0 T.L T.L)) (T.S 2 (T.S 0 (T.S 1 (T.S 2 (T.S 1 (T.S 2 T.L T.L) T.L) T.L) T.L) (T.S 2 (T.S 1 (T.S 0 (T.S 1 (T.S 2 (T.S 0 (T.S 1 (T.S 2 T.L T.L) T.L) (T.S 1 T.L T.L)) (T.S 0 T.L T.L)) (T.S 2 (T.S 0 T.L (T.S 2 T.L (T.S 1 T.L T.L))) (T.S 0 T.L (T.S 2 (T.S 1 T.L T.L) T.L)))) (T.S 2 (T.S 1 T.L (T.S 2 T.L (T.S 0 (T.S 1 T.L (T.S 2 T.L T.L)) T.L))) (T.S 1 T.L (T.S 2 (T.S 0 (T.S 1 T.L T.L) T.L) T.L)))) (T.S 3 (T.S 3 (T.S 2 (T.S 0 T.L (T.S 1 (T.S 0 (T.S 3 (T.S 1 (T.S 0 T.L T.L) T.L) T.L) T.L) T.L)) (T.S 1 (T.S 0 T.L (T.S 3 (T.S 2 (T.S 1 (T.S 0 (T.S 2 (T.S 0 T.L T.L) T.L) T.L) (T.S 0 T.L T.L)) (T.S 0 T.L T.L)) T.L)) (T.S 0 T.L T.L))) (T.S 2 T.L T.L)) T.L)) (T.S 3 (T.S 1 (T.S 0 T.L T.L) (T.S 3 (T.S 1 (T.S 0 T.L T.L) (T.S 0 T.L T.L)) T.L)) T.L))) (T.S 0 T.L T.L))) (T.S 3 (T.S 2 (T.S 0 T.L T.L) T.L) (T.S 0 (T.S 2 T.L T.L) (T.S 2 (T.S 2 T.L T.L) T.L)))) (T.S 1 (T.S 3 (T.S 3 T.L (T.S 2 (T.S 1 (T.S 2 T.L T.L) (T.S 2 (T.S 3 T.L (T.S 1 T.L T.L)) T.L)) T.L)) (T.S 2 (T.S 1 T.L (T.S 2 (T.S 1 T.L T.L) T.L)) T.L)) (T.S 3 (T.S 2 T.L T.L) (T.S 2 T.L T.L)))))
set_option maxHeartbeats 2000000 in
theorem z1f:z1e g5P g5T=true:=by decide
def z20 (p:PN):ℝ:=(p.1:ℝ) - (p.2:ℝ)
@[simp] lemma valPN_add (a b:PN):z20 (z4 a b)=z20 a+z20 b:=by
 simp[z20,z4];ring
lemma z21 {a:PN} (h:z5 a=true):0< z20 a:=by
 simp only[z5,Nat.blt_eq] at h
 have:(a.2:ℝ)<(a.1:ℝ):=by exact_mod_cast h
 simp only[z20];linarith
@[simp] lemma valPN_trim (p:PN):z20 (z7 p (z6 p))=z20 p:=by
 simp only[z20,z7,z6];by_cases h:Nat.blt p.1 p.2=true
 · have a:p.1< p.2:=Nat.blt_eq.mp h;simp only[h,ite_true];change ((p.1 - p.1:ℕ):ℝ) - ((p.2 - p.1:ℕ):ℝ)=(p.1:ℝ) - (p.2:ℝ);rw[Nat.sub_self,Nat.cast_zero,zero_sub,Nat.cast_sub a.le];ring
 · have b:p.2≤ p.1:=by
    have:¬ (p.1< p.2):=fun hc=>h (Nat.blt_eq.mpr hc);omega
   simp only[h,Bool.false_eq_true,ite_false];change ((p.1 - p.2:ℕ):ℝ) - ((p.2 - p.2:ℕ):ℝ)=(p.1:ℝ) - (p.2:ℝ);rw[Nat.sub_self,Nat.cast_zero,sub_zero,Nat.cast_sub b]
def z22 {α} (ev:α→ℝ) (x:V4 α) (z:ℝ):ℝ:=
 (1 - z)^3*ev x.a0+3*z*(1 - z)^2*ev x.a1+
 3*z^2*(1 - z)*ev x.a2+z^3*ev x.a3
def z23 {α} (ev:α→ℝ) (x:V5 α) (z:ℝ):ℝ:=
 (1 - z)^4*ev x.a0+4*z*(1 - z)^3*ev x.a1+
 6*z^2*(1 - z)^2*ev x.a2+4*z^3*(1 - z)*ev x.a3+z^4*ev x.a4
def z24 {α} (ev:α→ℝ) (x:V6 α) (z:ℝ):ℝ:=
 (1 - z)^5*ev x.a0+5*z*(1 - z)^4*ev x.a1+
 10*z^2*(1 - z)^3*ev x.a2+10*z^3*(1 - z)^2*ev x.a3+
 5*z^4*(1 - z)*ev x.a4+z^5*ev x.a5
lemma z25 {α} (ev:α→ℝ) (add:α→α→α)
 (hadd:∀ a b,ev (add a b)=ev a+ev b) (x:V4 α) (z:ℝ) :
 z22 ev (dcL4 add x) z=8*z22 ev x (z / 2):=by
 simp only[z22,dcL4,hadd];ring
lemma z26 {α} (ev:α→ℝ) (add:α→α→α)
 (hadd:∀ a b,ev (add a b)=ev a+ev b) (x:V4 α) (z:ℝ) :
 z22 ev (dcR4 add x) z=8*z22 ev x ((z+1) / 2):=by
 simp only[z22,dcR4,hadd];ring
lemma z27 {α} (ev:α→ℝ) (add:α→α→α)
 (hadd:∀ a b,ev (add a b)=ev a+ev b) (x:V5 α) (z:ℝ) :
 z23 ev (dcL5 add x) z=16*z23 ev x (z / 2):=by
 simp only[z23,dcL5,hadd];ring
lemma z28 {α} (ev:α→ℝ) (add:α→α→α)
 (hadd:∀ a b,ev (add a b)=ev a+ev b) (x:V5 α) (z:ℝ) :
 z23 ev (dcR5 add x) z=16*z23 ev x ((z+1) / 2):=by
 simp only[z23,dcR5,hadd];ring
lemma z29 {α} (ev:α→ℝ) (add:α→α→α)
 (hadd:∀ a b,ev (add a b)=ev a+ev b) (x:V6 α) (z:ℝ) :
 z24 ev (dcL6 add x) z=32*z24 ev x (z / 2):=by
 simp only[z24,dcL6,hadd];ring
lemma z2a {α} (ev:α→ℝ) (add:α→α→α)
 (hadd:∀ a b,ev (add a b)=ev a+ev b) (x:V6 α) (z:ℝ) :
 z24 ev (dcR6 add x) z=32*z24 ev x ((z+1) / 2):=by
 simp only[z24,dcR6,hadd];ring
lemma z2b {α} (ev:α→ℝ) (p:α→ Bool) (hp:∀ a,p a=true→0< ev a)
 {x:V4 α} (hx:zf p x=true) {z:ℝ} (h0:0≤ z) (h1:z≤1) :
 0< z22 ev x z:=by
 simp only[zf,Bool.and_eq_true] at hx;have p0:=hp _ hx.1.1.1;have p1:=hp _ hx.1.1.2;have p2:=hp _ hx.1.2;have p3:=hp _ hx.2
 have b:0≤1 - z:=by linarith
 have hsum:(1 - z)^3+3*z*(1 - z)^2+3*z^2*(1 - z)+z^3=1:=by ring
 unfold z22
 have c:0<(1 - z)^3∨0< z^3:=by
  by_cases hz:z=0
  · left;subst hz;norm_num
  · right;exact pow_pos (lt_of_le_of_ne h0 (Ne.symm hz)) 3
 rcases c with hl | hr <;> nlinarith [mul_nonneg h0 (sq_nonneg (1 - z)),
  mul_nonneg (sq_nonneg z) b,pow_nonneg b 3,pow_nonneg h0 3]
lemma z2c {α} (ev:α→ℝ) (p:α→ Bool) (hp:∀ a,p a=true→0< ev a)
 {x:V5 α} (hx:z10 p x=true) {z:ℝ} (h0:0≤ z) (h1:z≤1) :
 0< z23 ev x z:=by
 simp only[z10,Bool.and_eq_true] at hx;have p0:=hp _ hx.1.1.1.1;have p1:=hp _ hx.1.1.1.2;have p2:=hp _ hx.1.1.2;have p3:=hp _ hx.1.2;have p4:=hp _ hx.2
 have b:0≤1 - z:=by linarith
 unfold z23;by_cases hz:z=0
 · subst hz;norm_num;exact p0
 · have c:0< z:=lt_of_le_of_ne h0 (Ne.symm hz)
   nlinarith [pow_pos c 4,pow_nonneg b 4,mul_nonneg h0 (pow_nonneg b 3),
    mul_nonneg (sq_nonneg z) (sq_nonneg (1 - z)),mul_nonneg (pow_nonneg h0 3) b]
lemma z2d {α} (ev:α→ℝ) (p:α→ Bool) (hp:∀ a,p a=true→0< ev a)
 {x:V6 α} (hx:z11 p x=true) {z:ℝ} (h0:0≤ z) (h1:z≤1) :
 0< z24 ev x z:=by
 simp only[z11,Bool.and_eq_true] at hx;have p0:=hp _ hx.1.1.1.1.1;have p1:=hp _ hx.1.1.1.1.2;have p2:=hp _ hx.1.1.1.2;have p3:=hp _ hx.1.1.2;have p4:=hp _ hx.1.2;have p5:=hp _ hx.2
 have b:0≤1 - z:=by linarith
 unfold z24;by_cases hz:z=0
 · subst hz;norm_num;exact p0
 · have c:0< z:=lt_of_le_of_ne h0 (Ne.symm hz)
   nlinarith [pow_pos c 5,pow_nonneg b 5,mul_nonneg h0 (pow_nonneg b 4),
    mul_nonneg (sq_nonneg z) (pow_nonneg b 3),mul_nonneg (pow_nonneg h0 3) (sq_nonneg (1 - z)),
    mul_nonneg (pow_nonneg h0 4) b]
def z2e (b:B5) (x y a v:ℝ):ℝ:=
 z24 (fun p=>z23 (fun q=>z22 (fun r=>z22 z20 r v) q a) p y) b x
lemma z2f {α β} (ev:β→ℝ) (f:α→β) (x:V4 α) (z:ℝ) :
 z22 ev (z9 f x) z=z22 (ev ∘ f) x z:=rfl
lemma z30 {α β} (ev:β→ℝ) (f:α→β) (x:V5 α) (z:ℝ) :
 z23 ev (za f x) z=z23 (ev ∘ f) x z:=rfl
lemma z31 {α β} (ev:β→ℝ) (f:α→β) (x:V6 α) (z:ℝ) :
 z24 ev (zb f x) z=z24 (ev ∘ f) x z:=rfl
lemma z32 {α} (ev:α→ℝ) (add:α→α→α)
 (hadd:∀ a b,ev (add a b)=ev a+ev b) (x y:V4 α) (z:ℝ) :
 z22 ev (zc add x y) z=z22 ev x z+z22 ev y z:=by
 simp only[z22,zc,hadd];ring
lemma z33 {α} (ev:α→ℝ) (add:α→α→α)
 (hadd:∀ a b,ev (add a b)=ev a+ev b) (x y:V5 α) (z:ℝ) :
 z23 ev (zd add x y) z=z23 ev x z+z23 ev y z:=by
 simp only[z23,zd,hadd];ring
lemma z34 (b:B5) (x y a v:ℝ):z2e (z14 b) x y a v=z2e b x y a v:=by
 simp only[z2e,z14,z13,zb,za,z9,z24,z23,z22,valPN_trim]
lemma z35 {b:B5} (hb:z12 b=true)
 {x y a v:ℝ} (hx0:0≤ x) (hx1:x≤1) (hy0:0≤ y) (hy1:y≤1)
 (ha0:0≤ a) (ha1:a≤1) (hv0:0≤ v) (hv1:v≤1) :
 0< z2e b x y a v:=by
 have h4:∀ r:V4 PN,zf z5 r=true→0< z22 z20 r v:=fun r hr=>
  z2b z20 z5 (fun _ h=>z21 h) hr hv0 hv1
 have h3:∀ q:V4 (V4 PN),zf (zf z5) q=true→
  0< z22 (fun r=>z22 z20 r v) q a:=fun q hq=>
  z2b _ _ h4 hq ha0 ha1
 have h2:∀ p:V5 (V4 (V4 PN)),z10 (zf (zf z5)) p=true→
  0< z23 (fun q=>z22 (fun r=>z22 z20 r v) q a) p y:=fun p hp=>
  z2c _ _ h3 hp hy0 hy1
 exact z2d _ _ h2 hb hx0 hx1
lemma z36:∀ (t:T) (b:B5),z1e b t=true→
 ∀ x y a v:ℝ,0≤ x→ x≤1→0≤ y→ y≤1→0≤ a→ a≤1→0≤ v→ v≤1→
  0< z2e b x y a v:=by
 intro t;induction t with
 | L=>
  intro b hb x y a v hx0 hx1 hy0 hy1 ha0 ha1 hv0 hv1;exact z35 hb hx0 hx1 hy0 hy1 ha0 ha1 hv0 hv1
 | S ax l r ihl ihr=>
  intro b hb x y a v hx0 hx1 hy0 hy1 ha0 ha1 hv0 hv1;simp only[z1e,Bool.and_eq_true] at hb
  set bt:=z14 b
  have c:z2e bt x y a v=z2e b x y a v:=z34 b x y a v;rw[← c]
  have halfL:∀ z:ℝ,0≤ z→ z≤1 / 2→0≤2*z∧2*z≤1:=fun z h0 h1=>by constructor <;> linarith
  have halfR:∀ z:ℝ,1 / 2≤ z→ z≤1→0≤2*z - 1∧2*z - 1≤1:=fun z h0 h1=>by constructor <;> linarith
  match ax with
  | 0=>
   have hL:=ihl (z1d 0 0 bt) hb.1;have hR:=ihr (z1d 0 1 bt) hb.2;by_cases hx:x≤1 / 2
   · have h:=hL (2*x) y a v (by linarith) (by linarith) hy0 hy1 ha0 ha1 hv0 hv1
     have d:z2e (z1d 0 0 bt) (2*x) y a v=32*z2e bt x y a v:=by
      simp only[z2e,z1d,z15];rw[z29 _ _ (fun p q=>z33 _ _ (fun r s=>z32 _ _ (fun u w=>z32 _ _ valPN_add u w v) r s a) p q y)];congr 2;ring
     linarith
   · have h:=hR (2*x - 1) y a v (by linarith) (by linarith) hy0 hy1 ha0 ha1 hv0 hv1
     have d:z2e (z1d 0 1 bt) (2*x - 1) y a v=32*z2e bt x y a v:=by
      simp only[z2e,z1d,z16];rw[z2a _ _ (fun p q=>z33 _ _ (fun r s=>z32 _ _ (fun u w=>z32 _ _ valPN_add u w v) r s a) p q y)];congr 2;ring
     linarith
  | 1=>
   have hL:=ihl (z1d 1 0 bt) hb.1;have hR:=ihr (z1d 1 1 bt) hb.2;by_cases hy:y≤1 / 2
   · have h:=hL x (2*y) a v hx0 hx1 (by linarith) (by linarith) ha0 ha1 hv0 hv1
     have d:z2e (z1d 1 0 bt) x (2*y) a v=16*z2e bt x y a v:=by
      simp only[z2e,z1d,z17,z31];have e:∀ p,z23 (fun q=>z22 (fun r=>z22 z20 r v) q a) (dcL5 (zc (zc z4)) p) (2*y)=
       16*z23 (fun q=>z22 (fun r=>z22 z20 r v) q a) p y:=fun p=>by
       rw[z27 _ _ (fun r s=>z32 _ _ (fun u w=>z32 _ _ valPN_add u w v) r s a)];congr 2;ring
      simp only[Function.comp_def,e,z24];ring
     linarith
   · have h:=hR x (2*y - 1) a v hx0 hx1 (by linarith) (by linarith) ha0 ha1 hv0 hv1
     have d:z2e (z1d 1 1 bt) x (2*y - 1) a v=16*z2e bt x y a v:=by
      simp only[z2e,z1d,z18,z31];have e:∀ p,z23 (fun q=>z22 (fun r=>z22 z20 r v) q a) (dcR5 (zc (zc z4)) p) (2*y - 1)=
       16*z23 (fun q=>z22 (fun r=>z22 z20 r v) q a) p y:=fun p=>by
       rw[z28 _ _ (fun r s=>z32 _ _ (fun u w=>z32 _ _ valPN_add u w v) r s a)];congr 2;ring
      simp only[Function.comp_def,e,z24];ring
     linarith
  | 2=>
   have hL:=ihl (z1d 2 0 bt) hb.1;have hR:=ihr (z1d 2 1 bt) hb.2;by_cases ha:a≤1 / 2
   · have h:=hL x y (2*a) v hx0 hx1 hy0 hy1 (by linarith) (by linarith) hv0 hv1
     have d:z2e (z1d 2 0 bt) x y (2*a) v=8*z2e bt x y a v:=by
      have e:∀ q,z22 (fun r=>z22 z20 r v) (dcL4 (zc z4) q) (2*a)=
       8*z22 (fun r=>z22 z20 r v) q a:=fun q=>by
       rw[z25 _ _ (fun u w=>z32 _ _ valPN_add u w v)];congr 2;ring
      have f:∀ p,z23 (fun q=>z22 (fun r=>z22 z20 r v) q (2*a))
       (za (dcL4 (zc z4)) p) v=z23 (fun q=>z22 (fun r=>z22 z20 r v) q (2*a))
       (za (dcL4 (zc z4)) p) v:=fun _ => rfl
      unfold z2e z1d z19;simp only[z31,z30,Function.comp_def,e];simp only[z23,z24];ring
     linarith
   · have h:=hR x y (2*a - 1) v hx0 hx1 hy0 hy1 (by linarith) (by linarith) hv0 hv1
     have d:z2e (z1d 2 1 bt) x y (2*a - 1) v=8*z2e bt x y a v:=by
      have e:∀ q,z22 (fun r=>z22 z20 r v) (dcR4 (zc z4) q) (2*a - 1)=
       8*z22 (fun r=>z22 z20 r v) q a:=fun q=>by
       rw[z26 _ _ (fun u w=>z32 _ _ valPN_add u w v)];congr 2;ring
      unfold z2e z1d z1a;simp only[z31,z30,Function.comp_def,e];simp only[z23,z24];ring
     linarith
  | _+3=>
   have hL:=ihl (z1d 3 0 bt) hb.1;have hR:=ihr (z1d 3 1 bt) hb.2;by_cases hv:v≤1 / 2
   · have h:=hL x y a (2*v) hx0 hx1 hy0 hy1 ha0 ha1 (by linarith) (by linarith)
     have d:z2e (z1d 3 0 bt) x y a (2*v)=8*z2e bt x y a v:=by
      have e:∀ r,z22 z20 (dcL4 z4 r) (2*v)=8*z22 z20 r v:=fun r=>by
       rw[z25 _ _ valPN_add];congr 2;ring
      have f:∀ q,z22 (fun r=>z22 z20 r (2*v)) (z9 (dcL4 z4) q) a=
       8*z22 (fun r=>z22 z20 r v) q a:=fun q=>by
       simp only[z2f,Function.comp_def,e];simp only[z22];ring
      unfold z2e z1d z1b;simp only[z31,z30,Function.comp_def,f];simp only[z23,z24];ring
     linarith
   · have h:=hR x y a (2*v - 1) hx0 hx1 hy0 hy1 ha0 ha1 (by linarith) (by linarith)
     have d:z2e (z1d 3 1 bt) x y a (2*v - 1)=8*z2e bt x y a v:=by
      have e:∀ r,z22 z20 (dcR4 z4 r) (2*v - 1)=8*z22 z20 r v:=fun r=>by
       rw[z26 _ _ valPN_add];congr 2;ring
      have f:∀ q,z22 (fun r=>z22 z20 r (2*v - 1)) (z9 (dcR4 z4) q) a=
       8*z22 (fun r=>z22 z20 r v) q a:=fun q=>by
       simp only[z2f,Function.comp_def,e];simp only[z22];ring
      unfold z2e z1d z1c;simp only[z31,z30,Function.comp_def,f];simp only[z23,z24];ring
     linarith
structure V7 (α:Type) where mk :: (a0:α) (a1:α) (a2:α) (a3:α) (a4:α) (a5:α) (a6:α)
def z37 {α β} (f:α→β) (x:V7 α):V7 β:=⟨f x.a0,f x.a1,f x.a2,f x.a3,f x.a4,f x.a5,f x.a6⟩
def z38 {α} (add:α→α→α) (x y:V7 α):V7 α:=
 ⟨add x.a0 y.a0,add x.a1 y.a1,add x.a2 y.a2,add x.a3 y.a3,add x.a4 y.a4,add x.a5 y.a5,add x.a6 y.a6⟩
def z39 {α} (p:α→ Bool) (x:V7 α):Bool:=
 p x.a0 && p x.a1 && p x.a2 && p x.a3 && p x.a4 && p x.a5 && p x.a6
def dcL7 {α} (add:α→α→α) (x:V7 α):V7 α:=
 let b0:=add x.a0 x.a1;let b1:=add x.a1 x.a2;let b2:=add x.a2 x.a3
 let b3:=add x.a3 x.a4;let b4:=add x.a4 x.a5;let b5:=add x.a5 x.a6
 let c0:=add b0 b1;let c1:=add b1 b2;let c2:=add b2 b3;let c3:=add b3 b4;let c4:=add b4 b5
 let d0:=add c0 c1;let d1:=add c1 c2;let d2:=add c2 c3;let d3:=add c3 c4
 let e0:=add d0 d1;let e1:=add d1 d2;let e2:=add d2 d3
 let f0:=add e0 e1;let f1:=add e1 e2;let g0:=add f0 f1
 let s1:=fun v=>add v v;let s2:=fun v=>s1 (s1 v);let s3:=fun v=>s2 (s1 v)
 let s4:=fun v=>s2 (s2 v);let s5:=fun v=>s4 (s1 v);let s6:=fun v=>s4 (s2 v)
 ⟨s6 x.a0,s5 b0,s4 c0,s3 d0,s2 e0,s1 f0,g0⟩
def dcR7 {α} (add:α→α→α) (x:V7 α):V7 α:=
 let b0:=add x.a0 x.a1;let b1:=add x.a1 x.a2;let b2:=add x.a2 x.a3
 let b3:=add x.a3 x.a4;let b4:=add x.a4 x.a5;let b5:=add x.a5 x.a6
 let c0:=add b0 b1;let c1:=add b1 b2;let c2:=add b2 b3;let c3:=add b3 b4;let c4:=add b4 b5
 let d0:=add c0 c1;let d1:=add c1 c2;let d2:=add c2 c3;let d3:=add c3 c4
 let e0:=add d0 d1;let e1:=add d1 d2;let e2:=add d2 d3
 let f0:=add e0 e1;let f1:=add e1 e2;let g0:=add f0 f1
 let s1:=fun v=>add v v;let s2:=fun v=>s1 (s1 v);let s3:=fun v=>s2 (s1 v)
 let s4:=fun v=>s2 (s2 v);let s5:=fun v=>s4 (s1 v);let s6:=fun v=>s4 (s2 v)
 ⟨g0,s1 f1,s2 e2,s3 d3,s4 c4,s5 b5,s6 x.a6⟩
def z3a {α} (ev:α→ℝ) (x:V7 α) (z:ℝ):ℝ:=
 (1 - z)^6*ev x.a0+6*z*(1 - z)^5*ev x.a1+
 15*z^2*(1 - z)^4*ev x.a2+20*z^3*(1 - z)^3*ev x.a3+
 15*z^4*(1 - z)^2*ev x.a4+6*z^5*(1 - z)*ev x.a5+z^6*ev x.a6
lemma z3b {α} (ev:α→ℝ) (add:α→α→α)
 (hadd:∀ a b,ev (add a b)=ev a+ev b) (x:V7 α) (z:ℝ) :
 z3a ev (dcL7 add x) z=64*z3a ev x (z / 2):=by
 simp only[z3a,dcL7,hadd];ring
lemma z3c {α} (ev:α→ℝ) (add:α→α→α)
 (hadd:∀ a b,ev (add a b)=ev a+ev b) (x:V7 α) (z:ℝ) :
 z3a ev (dcR7 add x) z=64*z3a ev x ((z+1) / 2):=by
 simp only[z3a,dcR7,hadd];ring
lemma z3d {α} (ev:α→ℝ) (p:α→ Bool) (hp:∀ a,p a=true→0< ev a)
 {x:V7 α} (hx:z39 p x=true) {z:ℝ} (h0:0≤ z) (h1:z≤1) :
 0< z3a ev x z:=by
 simp only[z39,Bool.and_eq_true] at hx;have p0:=hp _ hx.1.1.1.1.1.1;have p1:=hp _ hx.1.1.1.1.1.2;have p2:=hp _ hx.1.1.1.1.2;have p3:=hp _ hx.1.1.1.2;have p4:=hp _ hx.1.1.2;have p5:=hp _ hx.1.2;have p6:=hp _ hx.2
 have b:0≤1 - z:=by linarith
 unfold z3a;by_cases hz:z=0
 · subst hz;norm_num;exact p0
 · have c:0< z:=lt_of_le_of_ne h0 (Ne.symm hz)
   nlinarith [pow_pos c 6,pow_nonneg b 6,mul_nonneg h0 (pow_nonneg b 5),
    mul_nonneg (sq_nonneg z) (pow_nonneg b 4),mul_nonneg (pow_nonneg h0 3) (pow_nonneg b 3),
    mul_nonneg (pow_nonneg h0 4) (sq_nonneg (1 - z)),mul_nonneg (pow_nonneg h0 5) b]
abbrev B4:=V7 (V7 PN)
def z3e (b:B4) (x y:ℝ):ℝ:=z3a (fun q=>z3a z20 q y) b x
def z3f (b:B4):T→ Bool
 | .L=>z39 (z39 z5) b
 | .S 0 l r=>
  let bt:=z37 (z37 (fun p=>z7 p (z6 p))) b
  z3f (dcL7 (z38 z4) bt) l && z3f (dcR7 (z38 z4) bt) r
 | .S _ l r=>
  let bt:=z37 (z37 (fun p=>z7 p (z6 p))) b
  z3f (z37 (dcL7 z4) bt) l && z3f (z37 (dcR7 z4) bt) r
lemma z40 {α} (k:ℝ) (f:α→ℝ) (x:V7 α) (z:ℝ) :
 z3a (fun q=>k*f q) x z=k*z3a f x z:=by
 simp only[z3a];ring
lemma z41:∀ (t:T) (b:B4),z3f b t=true→
 ∀ x y:ℝ,0≤ x→ x≤1→0≤ y→ y≤1→0< z3e b x y:=by
 intro t;induction t with
 | L=>
  intro b hb x y hx0 hx1 hy0 hy1;exact z3d _ _ (fun _ h=>z3d _ _ (fun _ h=>z21 h) h hy0 hy1) hb hx0 hx1
 | S ax l r ihl ihr=>
  intro b hb x y hx0 hx1 hy0 hy1
  match ax with
  | 0=>
   simp only[z3f,Bool.and_eq_true] at hb
   set bt:=z37 (z37 (fun p=>z7 p (z6 p))) b
   have a:z3e bt x y=z3e b x y:=by
    simp only[z3e,bt,z37,z3a,valPN_trim]
   rw[← a];by_cases hx:x≤1 / 2
   · have h:=ihl _ hb.1 (2*x) y (by linarith) (by linarith) hy0 hy1
     have c:z3e (dcL7 (z38 z4) bt) (2*x) y=64*z3e bt x y:=by
      simp only[z3e]
      rw[z3b _ _ (fun p q=>by simp only[z3a,z38,valPN_add];ring)];congr 2;ring
     linarith
   · have h:=ihr _ hb.2 (2*x - 1) y (by linarith) (by linarith) hy0 hy1
     have c:z3e (dcR7 (z38 z4) bt) (2*x - 1) y=64*z3e bt x y:=by
      simp only[z3e]
      rw[z3c _ _ (fun p q=>by simp only[z3a,z38,valPN_add];ring)];congr 2;ring
     linarith
  | _+1=>
   simp only[z3f,Bool.and_eq_true] at hb
   set bt:=z37 (z37 (fun p=>z7 p (z6 p))) b
   have a:z3e bt x y=z3e b x y:=by
    simp only[z3e,bt,z37,z3a,valPN_trim]
   rw[← a];by_cases hy:y≤1 / 2
   · have h:=ihl _ hb.1 x (2*y) hx0 hx1 (by linarith) (by linarith)
     have c:z3e (z37 (dcL7 z4) bt) x (2*y)=64*z3e bt x y:=by
      have d:(fun q=>z3a z20 (dcL7 z4 q) (2*y))=
       (fun q=>64*z3a z20 q y):=funext fun q=>by
       rw[z3b _ _ valPN_add];congr 2;ring
      change z3a (fun q=>z3a z20 (dcL7 z4 q) (2*y)) bt x=_;rw[d,z40];rfl
     linarith
   · have h:=ihr _ hb.2 x (2*y - 1) hx0 hx1 (by linarith) (by linarith)
     have c:z3e (z37 (dcR7 z4) bt) x (2*y - 1)=64*z3e bt x y:=by
      have d:(fun q=>z3a z20 (dcR7 z4 q) (2*y - 1))=
       (fun q=>64*z3a z20 q y):=funext fun q=>by
       rw[z3c _ _ valPN_add];congr 2;ring
      change z3a (fun q=>z3a z20 (dcR7 z4 q) (2*y - 1)) bt x=_;rw[d,z40];rfl
     linarith
noncomputable def z42 (z u:ℝ):ℝ:=
 596/100 - 16*z+165/10*z^2+u*(-146/10+10*z+5*z^2)
noncomputable def z43 (x y:ℝ):ℝ:=
 2196/100 - 325/10*(x+y)+165/10*(x^2+x*y+y^2)
noncomputable def z44 (z:ℝ):ℝ:=
 (1 - z)*(-146/10+10*z+5*z^2)
noncomputable def z45 (x y:ℝ):ℝ:=
 40*z43 x y - (z44 x+z44 y)^2
noncomputable def z46 (x y a v:ℝ):ℝ:=
 let u:=2*a - 1
 let t:=(1 - v)/2
 let Q:=(x^2 - x*y+y - t)*z42 x u+(y^2 - x*y+x - t)*z42 y (-u)
 let D:=1/50+(1+u)*x
 (1 - t)^2+D*((1 - t)*(968/100*t+57/10*u^2 - 461/100+2*v*Q) - 20*v*t*u^2)
def g4P:B4:=.mk
 (.mk (231840,0) (436800,0) (499464,0) (399132,0) (247704,0) (214680,0) (227160,0))
 (.mk (436800,0) (504180,0) (453864,0) (283602,0) (123744,0) (162240,0) (344640,0))
 (.mk (499464,0) (453864,0) (313168,0) (92076,0) (0,62112) (55504,0) (407424,0))
 (.mk (399132,0) (283602,0) (92076,0) (0,146421) (0,270264) (0,60228) (460512,0))
 (.mk (247704,0) (123744,0) (0,62112) (0,270264) (0,328512) (0,7056) (681504,0))
 (.mk (214680,0) (162240,0) (55504,0) (0,60228) (0,7056) (450520,0) (1305600,0))
 (.mk (227160,0) (344640,0) (407424,0) (460512,0) (681504,0) (1305600,0) (2325600,0))
def g4T:T:=
 .S 0 (.S 1 .L (.S 1 .L .L))
  (.S 1 (.S 0 .L .L) (.S 0 (.S 1 (.S 0 (.S 1 .L .L) .L) .L) .L))
theorem z47:z3f g4P g4T=true:=by decide
lemma z48 (x y:ℝ):z3e g4P x y=9000*z45 x y:=by
 simp only[z3e,g4P,z3a,z20,z45,z43,z44];push_cast;ring
def g5P0 (y a v:ℝ):ℝ:=835110+517590*v+1084320*v^2+321840*v^3 - 615600*a+1544400*a*v - 2160000*a*v^2+615600*a^2 - 1544400*a^2*v+2160000*a^2*v^2+1272240*y*v+1110240*y*v^2 - 162000*y*v^3 - 1036800*y*a*v - 1576800*y*a*v^2 - 540000*y*a*v^3 - 1047060*y^2*v - 466560*y^2*v^2+580500*y^2*v^3+1846800*y^2*a*v+1576800*y^2*a*v^2 - 270000*y^2*a*v^3 - 324000*y^3*v - 324000*y^3*v^2 - 1080000*y^3*a*v - 1080000*y^3*a*v^2+1161000*y^4*v+1161000*y^4*v^2 - 540000*y^4*a*v - 540000*y^4*a*v^2
def g5P1 (y a v:ℝ):ℝ:=835110+564678*v+991008*v^2+181440*v^3+2586600*a - 14896440*a*v+6341760*a*v^2+6544800*a*v^3 - 11696400*a^2+29343600*a^2*v - 41040000*a^2*v^2+12312000*a^3 - 30888000*a^3*v+43200000*a^3*v^2+797904*y*v+635904*y*v^2 - 162000*y*v^3+24408000*y*a*v+20628000*y*a*v^2 - 3780000*y*a*v^3 - 20736000*y*a^2*v - 31536000*y*a^2*v^2 - 10800000*y*a^2*v^3 - 750060*y^2*v - 169560*y^2*v^2+580500*y^2*v^3 - 18986400*y^2*a*v - 7646400*y^2*a*v^2+11340000*y^2*a*v^3+36936000*y^2*a^2*v+31536000*y^2*a^2*v^2 - 5400000*y^2*a^2*v^3 - 556200*y^3*v - 556200*y^3*v^2 - 7452000*y^3*a*v - 7452000*y^3*a*v^2 - 21600000*y^3*a^2*v - 21600000*y^3*a^2*v^2+1161000*y^4*v+1161000*y^4*v^2+22680000*y^4*a*v+22680000*y^4*a*v^2 - 10800000*y^4*a^2*v - 10800000*y^4*a^2*v^2
def g5P2 (y a v:ℝ):ℝ:=835110+691740*v+1008720*v^2+72090*v^3+5788800*a - 29167560*a*v+10020240*a*v^2+6096600*a*v^3 - 24008400*a^2+70599600*a^2*v - 68472000*a^2*v^2+5400000*a^2*v^3+24624000*a^3 - 61776000*a^3*v+86400000*a^3*v^2+526068*y*v+364068*y*v^2 - 162000*y*v^3+26082000*y*a*v+19062000*y*a*v^2 - 7020000*y*a*v^3 - 41472000*y*a^2*v - 63072000*y*a^2*v^2 - 21600000*y*a^2*v^3 - 453060*y^2*v+127440*y^2*v^2+580500*y^2*v^3 - 24969600*y^2*a*v - 2019600*y^2*a*v^2+22950000*y^2*a*v^3+79272000*y^2*a^2*v+68472000*y^2*a^2*v^2 - 10800000*y^2*a^2*v^3 - 788400*y^3*v - 788400*y^3*v^2 - 25434000*y^3*a*v - 25434000*y^3*a*v^2 - 37800000*y^3*a^2*v - 37800000*y^3*a^2*v^2+1161000*y^4*v+1161000*y^4*v^2+45900000*y^4*a*v+45900000*y^4*a*v^2 - 21600000*y^4*a^2*v - 21600000*y^4*a^2*v^2
def g5P3 (y a v:ℝ):ℝ:=835110+758376*v+997056*v^2 - 6210*v^3+8991000*a - 33163560*a*v+20085840*a*v^2+1760400*a*v^3 - 36320400*a^2+103755600*a^2*v - 95904000*a^2*v^2+18900000*a^2*v^3+36936000*a^3 - 92664000*a^3*v+129600000*a^3*v^2+394632*y*v+232632*y*v^2 - 162000*y*v^3+24181200*y*a*v+13921200*y*a*v^2 - 10260000*y*a*v^3 - 67608000*y*a^2*v - 100008000*y*a^2*v^2 - 32400000*y*a^2*v^3 - 156060*y^2*v+424440*y^2*v^2+580500*y^2*v^3 - 16102800*y^2*a*v+18457200*y^2*a*v^2+34560000*y^2*a*v^3+127008000*y^2*a^2*v+110808000*y^2*a^2*v^2 - 16200000*y^2*a^2*v^3 - 1020600*y^3*v - 1020600*y^3*v^2 - 55026000*y^3*a*v - 55026000*y^3*a*v^2 - 48600000*y^3*a^2*v - 48600000*y^3*a^2*v^2+1161000*y^4*v+1161000*y^4*v^2+69120000*y^4*a*v+69120000*y^4*a*v^2 - 32400000*y^4*a^2*v - 32400000*y^4*a^2*v^2
def g5P4 (y a v:ℝ):ℝ:=835110+748386*v+939816*v^2 - 53460*v^3+12193200*a - 46751040*a*v+19776960*a*v^2 - 3358800*a*v^3 - 48632400*a^2+131943600*a^2*v - 117504000*a^2*v^2+43200000*a^2*v^3+49248000*a^3 - 123552000*a^3*v+172800000*a^3*v^2+341496*y*v+179496*y*v^2 - 162000*y*v^3+26481600*y*a*v+12981600*y*a*v^2 - 13500000*y*a*v^3 - 115344000*y*a^2*v - 158544000*y*a^2*v^2 - 43200000*y*a^2*v^3+140940*y^2*v+721440*y^2*v^2+580500*y^2*v^3+7614000*y^2*a*v+53784000*y^2*a*v^2+46170000*y^2*a*v^3+180144000*y^2*a^2*v+158544000*y^2*a^2*v^2 - 21600000*y^2*a^2*v^3 - 1252800*y^3*v - 1252800*y^3*v^2 - 96228000*y^3*a*v - 96228000*y^3*a*v^2 - 54000000*y^3*a^2*v - 54000000*y^3*a^2*v^2+1161000*y^4*v+1161000*y^4*v^2+92340000*y^4*a*v+92340000*y^4*a*v^2 - 43200000*y^4*a^2*v - 43200000*y^4*a^2*v^2
def g5P5 (y a v:ℝ):ℝ:=835110+769770*v+945000*v^2 - 69660*v^3+15395400*a - 55668600*a*v+26460000*a*v^2 - 6156000*a*v^3 - 60944400*a^2+233895600*a^2*v - 51840000*a^2*v^2+81000000*a^2*v^3+61560000*a^3 - 154440000*a^3*v+216000000*a^3*v^2+304560*y*v+142560*y*v^2 - 162000*y*v^3+28339200*y*a*v+11599200*y*a*v^2 - 16740000*y*a*v^3 - 211680000*y*a^2*v - 265680000*y*a^2*v^2 - 54000000*y*a^2*v^3+437940*y^2*v+1018440*y^2*v^2+580500*y^2*v^3+46180800*y^2*a*v+103960800*y^2*a*v^2+57780000*y^2*a*v^3+238680000*y^2*a^2*v+211680000*y^2*a^2*v^2 - 27000000*y^2*a^2*v^3 - 1485000*y^3*v - 1485000*y^3*v^2 - 149040000*y^3*a*v - 149040000*y^3*a*v^2 - 54000000*y^3*a^2*v - 54000000*y^3*a^2*v^2+1161000*y^4*v+1161000*y^4*v^2+115560000*y^4*a*v+115560000*y^4*a*v^2 - 54000000*y^4*a^2*v - 54000000*y^4*a^2*v^2
lemma z49 (y a v:ℝ) :
 z23 (fun q=>z22 (fun r=>z22 z20 r v) q a) g5P.a0 y=g5P0 y a v:=by
 simp only[g5P,z23,z22,z20,g5P0];push_cast;ring
lemma z4a (y a v:ℝ) :
 z23 (fun q=>z22 (fun r=>z22 z20 r v) q a) g5P.a1 y=g5P1 y a v:=by
 simp only[g5P,z23,z22,z20,g5P1];push_cast;ring
lemma z4b (y a v:ℝ) :
 z23 (fun q=>z22 (fun r=>z22 z20 r v) q a) g5P.a2 y=g5P2 y a v:=by
 simp only[g5P,z23,z22,z20,g5P2];push_cast;ring
lemma z4c (y a v:ℝ) :
 z23 (fun q=>z22 (fun r=>z22 z20 r v) q a) g5P.a3 y=g5P3 y a v:=by
 simp only[g5P,z23,z22,z20,g5P3];push_cast;ring
lemma z4d (y a v:ℝ) :
 z23 (fun q=>z22 (fun r=>z22 z20 r v) q a) g5P.a4 y=g5P4 y a v:=by
 simp only[g5P,z23,z22,z20,g5P4];push_cast;ring
lemma z4e (y a v:ℝ) :
 z23 (fun q=>z22 (fun r=>z22 z20 r v) q a) g5P.a5 y=g5P5 y a v:=by
 simp only[g5P,z23,z22,z20,g5P5];push_cast;ring
lemma z4f (x y a v:ℝ):z2e g5P x y a v=2700000*z46 x y a v:=by
 simp only[z2e,z24,z49,z4a,z4b,z4c,z4d,z4e];simp only[g5P0,g5P1,g5P2,g5P3,g5P4,g5P5,z46,z42];ring
theorem z50 {x y:ℝ} (hx0:0≤ x) (hx1:x≤1) (hy0:0≤ y) (hy1:y≤1) :
 0< z45 x y:=by
 have h:=z41 g4T g4P z47 x y hx0 hx1 hy0 hy1;rw[z48] at h;linarith
theorem z51 {x y a v:ℝ} (hx0:0≤ x) (hx1:x≤1) (hy0:0≤ y) (hy1:y≤1)
 (ha0:0≤ a) (ha1:a≤1) (hv0:0≤ v) (hv1:v≤1) :
 0< z46 x y a v:=by
 have h:=z36 g5T g5P z1f x y a v hx0 hx1 hy0 hy1 ha0 ha1 hv0 hv1;rw[z4f] at h;linarith
set_option maxHeartbeats 800000 in
theorem z52 {α β:Type*} [Fintype α] [Fintype β]
 (hα:0< Fintype.card α) (hβ:0< Fintype.card β)
 (hn:100≤ Fintype.card α+Fintype.card β)
 (adj:α→β→ Bool) :
 let n:ℝ:=(Fintype.card α+Fintype.card β:ℝ)
 let r:ℝ:=(Fintype.card α:ℝ)
 let c:ℝ:=(Fintype.card β:ℝ)
 let u:ℝ:=(c - r) / n
 let dx:α→ℝ:=fun i=>((Finset.univ.filter fun j:β=>adj i j).card:ℝ) / c
 let dy:β→ℝ:=fun j=>((Finset.univ.filter fun i:α=>adj i j).card:ℝ) / r
 let L:α→β→ℝ:=fun i j=>1 / (2 / n+max ((1+u)*dx i) ((1 - u)*dy j))
 let t:ℝ:=(∑ i:α,∑ j:β,if adj i j then (1:ℝ) else 0) / (r*c)
 let eL:ℝ:=(∑ i:α,∑ j:β,if adj i j then (0:ℝ) else L i j) / (r*c)
 461/100 - 57/10*u^2≤ eL+968/100*t:=by
 intro n r c u dx dy L t eL;have b:0< r:=Nat.cast_pos.mpr hα;have d:0< c:=Nat.cast_pos.mpr hβ
 have e:0< n:=by linarith
 have hrc:r+c=n:=rfl
 have hmu:(968/100:ℝ) / 2 >461/100:=by norm_num
 have hu_bd:-1≤ u∧u≤1:=by
  refine ⟨?_,?_⟩
  · dsimp only[u];rw[le_div_iff₀ e];linarith
  · dsimp only[u];rw[div_le_one e];linarith
 by_cases hx:1/2≤ t
 · have heL_nn:0≤ eL:=by
    refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_) (by positivity);split_ifs
    · linarith
    · refine div_nonneg (by norm_num) ?_;have g:0≤ dx i:=div_nonneg (Nat.cast_nonneg _) d.le
      have h:0≤1+u:=by linarith
      have:0≤(1+u)*dx i:=mul_nonneg h g
      have:0≤ max ((1+u)*dx i) ((1 - u)*dy j):=le_trans this (le_max_left _ _)
      positivity
   nlinarith [sq_nonneg u]
 · push Not at hx
   have ht_nn:0≤ t:=by
    refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_) (by positivity);split_ifs <;> norm_num
   set v:ℝ:=1 - 2*t
   set a:ℝ:=(u+1) / 2
   have k:0≤ a:=by dsimp only[a];linarith
   have l:a≤1:=by dsimp only[a];linarith
   have m:0≤ v:=by dsimp only[v];linarith
   have o:v≤1:=by dsimp only[v];linarith
   have p:2*a - 1=u:=by simp[a];ring
   have q:(1 - v) / 2=t:=by dsimp only[v];ring
   have h2n:2 / n≤1 / 50:=by
    have h100:(100:ℝ)≤ n:=by
     dsimp only[n];rw[← Nat.cast_add];exact_mod_cast hn
    rw[div_le_div_iff₀ e (by norm_num:(0:ℝ)<50)];linarith
   have s:∀ i,0≤ dx i∧dx i≤1:=fun i=>by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) d.le
    · rw[div_le_one d];dsimp only[c];exact_mod_cast (Finset.card_le_univ (Finset.univ.filter fun j:β=>adj i j))
   have w:∀ j,0≤ dy j∧dy j≤1:=fun j=>by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) b.le
    · rw[div_le_one b];dsimp only[r];exact_mod_cast (Finset.card_le_univ (Finset.univ.filter fun i:α=>adj i j))
   have z:∀ i j,(1 - t)*(968/100*t+57/10*u^2 - 461/100+
    2*v*((dx i^2 - dx i*dy j+dy j - t)*z42 (dx i) u+
     (dy j^2 - dx i*dy j+dx i - t)*z42 (dy j) (-u))) -
    20*v*t*u^2+(1 - t)^2*L i j≥0:=by
    intro i j
    set x:=dx i;set y:=dy j
    set Q:=(x^2 - x*y+y - t)*z42 x u+(y^2 - x*y+x - t)*z42 y (-u)
    set K:=(1 - t)*(968/100*t+57/10*u^2 - 461/100+2*v*Q) - 20*v*t*u^2
    set D1:=1/50+(1+u)*x
    set D2:=1/50+(1 - u)*y
    set Dm:=2/n+max ((1+u)*x) ((1 - u)*y)
    have h1:=z51 (s i).1 (s i).2 (w j).1 (w j).2 k l m o;have h2:=z51 (w j).1 (w j).2 (s i).1 (s i).2
     (by linarith:0≤1 - a) (by linarith:1 - a≤1) m o
    have hD1_p:0< D1:=by
     dsimp only[D1,x];have:=mul_nonneg (show 0≤1+u by linarith) (s i).1;linarith
    have hD2_p:0< D2:=by
     dsimp only[D2,y];have:=mul_nonneg (show 0≤1 - u by linarith) (w j).1;linarith
    have ha:0< Dm:=by
     have:0≤ max ((1+u)*x) ((1 - u)*y):=
      le_trans (mul_nonneg (show 0≤1+u by linarith) (s i).1) (le_max_left _ _)
     positivity
    have h1':0<(1 - t)^2+D1*K:=by
     dsimp only[z46] at h1;rw[p,q] at h1;exact h1
    have h2':0<(1 - t)^2+D2*K:=by
     dsimp only[z46] at h2
     have hu':2*(1 - a) - 1=-u:=by linarith
     rw[hu',q] at h2
     convert h2 using 1
     simp only[D2,K,Q,x,y];ring
    have hc:Dm≤ max D1 D2:=by
     dsimp only[Dm];by_cases hm:(1+u)*x≤(1 - u)*y
     · rw[max_eq_right hm]
       exact le_trans (by dsimp only[D2];linarith) (le_max_right D1 D2)
     · push Not at hm;rw[max_eq_left hm.le]
       exact le_trans (by dsimp only[D1];linarith) (le_max_left D1 D2)
    have hd:0≤(1 - t)^2+Dm*K:=by
     by_cases hK:0≤ K
     · have h1:=mul_nonneg ha.le hK;have h2:=sq_nonneg (1 - t);exact add_nonneg h2 h1
     · push Not at hK
       have hmax_ok:0<(1 - t)^2+max D1 D2*K:=by
        rcases max_choice D1 D2 with he | he <;> rw[he] <;> assumption
       have:max D1 D2*K≤ Dm*K:=mul_le_mul_of_nonpos_right hc hK.le
       linarith
    have hdiv:=div_nonneg hd ha.le;have hL:L i j=1 / Dm:=rfl;rw[hL]
    have:((1 - t)^2+Dm*K) / Dm=K+(1 - t)^2*(1 / Dm):=by field_simp;ring
    linarith
   have hf:∀ i j,
    (dx i - dy j)*((1 - dx i)*z42 (dx i) u - (1 - dy j)*z42 (dy j) (-u))≤10*u^2:=by
    intro i j
    set x:=dx i;set y:=dy j
    have h4:=z50 (s i).1 (s i).2 (w j).1 (w j).2;simp only[z45] at h4;have hg:(x - y)*((1 - x)*z42 x u - (1 - y)*z42 y (-u))=
     -z43 x y*(x - y)^2+u*(x - y)*(z44 x+z44 y):=by
     simp only[z42,z43,z44];ring
    rw[hg]
    have hA_pos:0< z43 x y:=by nlinarith [sq_nonneg (z44 x+z44 y)]
    have hsq:0≤40*z43 x y*(x - y - u*(z44 x+z44 y) / (2*z43 x y))^2:=by
     positivity
    have hid:40*z43 x y*(10*u^2 - (-z43 x y*(x - y)^2+u*(x - y)*(z44 x+z44 y)))=
     (40*z43 x y*(x - y) - 20*u*(z44 x+z44 y))^2 / 40+
     10*u^2*(40*z43 x y - (z44 x+z44 y)^2):=by
     ring
    have hrhs:0≤(40*z43 x y*(x - y) - 20*u*(z44 x+z44 y))^2 / 40+
     10*u^2*(40*z43 x y - (z44 x+z44 y)^2):=by
     have:=sq_nonneg (40*z43 x y*(x - y) - 20*u*(z44 x+z44 y))
     have:=mul_nonneg (show 0≤10*u^2 by positivity) h4.le
     linarith
    nlinarith
   have hh: ∑ i:α,∑ j:β,(if adj i j then (1:ℝ) else 0)=r*c*t:=by
    simp only[t];field_simp
   have hk: ∑ i:α,∑ j:β,(if adj i j then (0:ℝ) else 1)=r*c*(1 - t):=by
    have:∀ i j,(if adj i j then (0:ℝ) else 1)=1 - (if adj i j then 1 else 0):=fun i j=>by
     cases adj i j <;> norm_num
    simp only[this,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
    have:(Fintype.card α:ℝ)*(Fintype.card β:ℝ)=r*c:=rfl
    linarith
   have hl:∀ i:α,∑ j:β,(if adj i j then (1:ℝ) else 0)=c*dx i:=fun i=>by
    simp only[dx];field_simp;rw[← sum_filter,sum_const,nsmul_eq_mul,mul_one]
   have ho:∀ j:β,∑ i:α,(if adj i j then (1:ℝ) else 0)=r*dy j:=fun j=>by
    simp only[dy];field_simp;rw[← sum_filter,sum_const,nsmul_eq_mul,mul_one]
   have hp: ∑ i:α,dx i=r*t:=by
    have: ∑ i:α,c*dx i=r*c*t:=by
     simpa[hl] using hh
    rw[← mul_sum] at this;nlinarith
   have hq: ∑ j:β,dy j=c*t:=by
    have: ∑ j:β,r*dy j=r*c*t:=by
     rw[← hh,sum_comm];exact sum_congr rfl fun j _ => (ho j).symm
    rw[← mul_sum] at this;nlinarith
   have hr:∀ (f:ℝ→ℝ),
    ∑ i:α,∑ j:β,
     (if adj i j then (0:ℝ) else 1)*f (dx i)*((dx i)^2 - dx i*dy j+dy j - t)=
    ∑ i:α,∑ j:β,
     (if adj i j then (1:ℝ) else 0)*f (dx i)*(dx i - dy j)*(1 - dx i):=by
    intro f;refine sum_congr rfl fun i _ => ?_;have hs: ∑ j:β,(if adj i j then (0:ℝ) else 1)*f (dx i)*
     ((dx i)^2 - dx i*dy j+dy j - t) -
     ∑ j:β,(if adj i j then (1:ℝ) else 0)*f (dx i)*(dx i - dy j)*(1 - dx i)=
     -f (dx i)*(∑ j:β,((dx i - t)*((if adj i j then (1:ℝ) else 0) - dx i) -
      (1 - dx i)*(dy j - t))):=by
     rw[← sum_sub_distrib,mul_sum];refine sum_congr rfl fun j _ => ?_;by_cases hj:adj i j=true <;> simp[hj] <;> ring
    have ht: ∑ j:β,((dx i - t)*((if adj i j then (1:ℝ) else 0) - dx i) -
     (1 - dx i)*(dy j - t))=0:=by
     simp only[sum_sub_distrib,← mul_sum,sum_const,card_univ,
      nsmul_eq_mul,hl i,hq]
     change (dx i - t)*(c*dx i - c*dx i) - (1 - dx i)*(c*t - c*t)=0;ring
    rw[ht,mul_zero] at hs;linarith
   have hv:∀ (f:ℝ→ℝ),
    ∑ i:α,∑ j:β,
     (if adj i j then (0:ℝ) else 1)*f (dy j)*((dy j)^2 - dx i*dy j+dx i - t)=
    ∑ i:α,∑ j:β,
     (if adj i j then (1:ℝ) else 0)*f (dy j)*(dy j - dx i)*(1 - dy j):=by
    intro f;rw[sum_comm]
    conv_rhs=>rw[sum_comm]
    refine sum_congr rfl fun j _ => ?_;have hs: ∑ i:α,(if adj i j then (0:ℝ) else 1)*f (dy j)*
     ((dy j)^2 - dx i*dy j+dx i - t) -
     ∑ i:α,(if adj i j then (1:ℝ) else 0)*f (dy j)*(dy j - dx i)*(1 - dy j)=
     -f (dy j)*(∑ i:α,((dy j - t)*((if adj i j then (1:ℝ) else 0) - dy j) -
      (1 - dy j)*(dx i - t))):=by
     rw[← sum_sub_distrib,mul_sum];refine sum_congr rfl fun i _ => ?_;by_cases hi:adj i j=true <;> simp[hi] <;> ring
    have ht: ∑ i:α,((dy j - t)*((if adj i j then (1:ℝ) else 0) - dy j) -
     (1 - dy j)*(dx i - t))=0:=by
     simp only[sum_sub_distrib,← mul_sum,sum_const,card_univ,
      nsmul_eq_mul,ho j,hp]
     change (dy j - t)*(r*dy j - r*dy j) - (1 - dy j)*(r*t - r*t)=0;ring
    rw[ht,mul_zero] at hs;linarith
   have hEQ_le: ∑ i:α,∑ j:β,(if adj i j then (0:ℝ) else 1)*
    ((dx i^2 - dx i*dy j+dy j - t)*z42 (dx i) u+
     (dy j^2 - dx i*dy j+dx i - t)*z42 (dy j) (-u))≤
    r*c*(10*t*u^2):=by
    have h1:=hr (fun x=>z42 x u);have h2:=hv (fun y=>z42 y (-u))
    calc ∑ i:α,∑ j:β,(if adj i j then (0:ℝ) else 1)*
          ((dx i^2 - dx i*dy j+dy j - t)*z42 (dx i) u+
           (dy j^2 - dx i*dy j+dx i - t)*z42 (dy j) (-u))
        =(∑ i:α,∑ j:β,(if adj i j then (0:ℝ) else 1)*z42 (dx i) u*(dx i^2 - dx i*dy j+dy j - t))+
          (∑ i:α,∑ j:β,(if adj i j then (0:ℝ) else 1)*z42 (dy j) (-u)*(dy j^2 - dx i*dy j+dx i - t)):=by
            simp only[← sum_add_distrib]
            exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = (∑ i:α,∑ j:β,(if adj i j then (1:ℝ) else 0)*z42 (dx i) u*(dx i - dy j)*(1 - dx i))+
          (∑ i:α,∑ j:β,(if adj i j then (1:ℝ) else 0)*z42 (dy j) (-u)*(dy j - dx i)*(1 - dy j)):=by
            rw[h1,h2]
      _ = ∑ i:α,∑ j:β,(if adj i j then (1:ℝ) else 0)*
          ((dx i - dy j)*((1 - dx i)*z42 (dx i) u - (1 - dy j)*z42 (dy j) (-u))):=by
            simp only[← sum_add_distrib]
            exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _≤ ∑ i:α,∑ j:β,(if adj i j then (1:ℝ) else 0)*(10*u^2):=by
            refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_;refine mul_le_mul_of_nonneg_left (hf i j) ?_;split_ifs <;> norm_num
      _ = r*c*(10*t*u^2):=by
            simp only[← sum_mul,hh];ring
   have hsum_pt:0≤ ∑ i:α,∑ j:β,(if adj i j then (0:ℝ) else 1)*
    ((1 - t)*(968/100*t+57/10*u^2 - 461/100+
     2*v*((dx i^2 - dx i*dy j+dy j - t)*z42 (dx i) u+
      (dy j^2 - dx i*dy j+dx i - t)*z42 (dy j) (-u))) -
     20*v*t*u^2+(1 - t)^2*L i j):=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
     mul_nonneg (by split_ifs <;> norm_num) (z i j)
   have hw: ∑ i:α,∑ j:β,(if adj i j then (0:ℝ) else 1)*L i j=r*c*eL:=by
    have:∀ i j,(if adj i j then (0:ℝ) else 1)*L i j=if adj i j then 0 else L i j:=fun i j=>by
     by_cases hij:adj i j=true <;> simp[hij]
    simp only[this,eL];field_simp
   have hbound:0≤(1 - t)*(968/100*t+57/10*u^2 - 461/100)*(r*c*(1 - t))+
    2*v*(1 - t)*(r*c*(10*t*u^2)) -
    20*v*t*u^2*(r*c*(1 - t))+(1 - t)^2*(r*c*eL):=by
    have h2v:0≤2*v*(1 - t):=by nlinarith
    have hexp: ∑ i:α,∑ j:β,(if adj i j then (0:ℝ) else 1)*
     ((1 - t)*(968/100*t+57/10*u^2 - 461/100+
      2*v*((dx i^2 - dx i*dy j+dy j - t)*z42 (dx i) u+
       (dy j^2 - dx i*dy j+dx i - t)*z42 (dy j) (-u))) -
      20*v*t*u^2+(1 - t)^2*L i j)=
     (1 - t)*(968/100*t+57/10*u^2 - 461/100)*(r*c*(1 - t))+
     2*v*(1 - t)*(∑ i:α,∑ j:β,(if adj i j then (0:ℝ) else 1)*
      ((dx i^2 - dx i*dy j+dy j - t)*z42 (dx i) u+
       (dy j^2 - dx i*dy j+dx i - t)*z42 (dy j) (-u))) -
     20*v*t*u^2*(r*c*(1 - t))+(1 - t)^2*(r*c*eL):=by
     rw[← hk,← hw];simp only[mul_sum,← sum_add_distrib,← sum_sub_distrib]
     exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    nlinarith
   have hfac:0≤ r*c*(1 - t)^2*(eL+968/100*t+57/10*u^2 - 461/100):=by linarith
   have hpos_f:0< r*c*(1 - t)^2:=by
    have:0<1 - t:=by linarith
    positivity
   nlinarith
lemma subset_unique_len {M:ℕ} {A S:Finset (ZMod M)} (hA:IsValidMod A) (hSA:S⊆A)
 (m:ZMod M→ℕ) (hcnt: ∑ x∈A,m x=#S)
 (hsum: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈S,x) :
 ∀ x∈A,m x=if x∈S then 1 else 0:=
 z3 hA hSA m hcnt hsum
def z53 {M:ℕ} (A:Finset (ZMod M)) (a g:ZMod M) (l:ℕ):Prop:=
 ∃ m:ZMod M→ℕ,∑ x∈A,m x=l∧ ∑ x∈A,(m x:ZMod M)*x=g∧1≤ m a
noncomputable def z54 {M:ℕ} (A:Finset (ZMod M)) (g:ZMod M) (l:ℕ):Finset (ZMod M):=
 A.filter fun b=>∃ V⊆A.erase b,#V+2=l∧2*b+ ∑ x∈V,x=g
lemma z55 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {g:ZMod M} {l:ℕ} {b:ZMod M} {V₁ V₂:Finset (ZMod M)}
 (_hb:b∈A) (hV₁:V₁⊆A.erase b) (hV₂:V₂⊆A.erase b)
 (hc₁:#V₁+2=l) (hc₂:#V₂+2=l)
 (hs₁:2*b+ ∑ x∈V₁,x=g) (hs₂:2*b+ ∑ x∈V₂,x=g):V₁=V₂:=by
 classical
 have a:#V₁=#V₂:=by omega
 have c: ∑ x∈V₁,x= ∑ x∈V₂,x:=by linear_combination hs₁ - hs₂
 let m:ZMod M→ℕ:=fun x=>if x∈V₁ then 1 else 0
 have d: ∑ x∈A,m x=#V₂:=by
  simp only[m,Finset.sum_ite_mem,
   Finset.inter_eq_right.mpr (hV₁.trans (erase_subset b A)),
   sum_const,smul_eq_mul,mul_one];exact a
 have e: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈V₂,x:=by
  have:(fun x:ZMod M=>(m x:ZMod M)*x)=fun x=>if x∈V₁ then x else 0:=by
   ext x;simp[m]
  rw[this,← sum_filter,Finset.filter_mem_eq_inter,
   Finset.inter_eq_right.mpr (hV₁.trans (erase_subset b A)),c]
 have f:=z3 hA (hV₂.trans (erase_subset b A)) m d e;ext x;constructor
 · intro j;have h:x∈A:=(hV₁.trans (erase_subset b A)) j;have hr:=f x h;simp only[m,j,ite_true] at hr
   by_contra h2;simp[h2] at hr
 · intro k;have h:x∈A:=(hV₂.trans (erase_subset b A)) k;have hr:=f x h;simp only[m,k,ite_true] at hr
   by_contra h1;simp[h1] at hr
lemma z56 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 {a:ZMod M} (ha:a∈A) (P:Finset (ZMod M×ℕ))
 (hP:∀ p∈P,(z54 A p.1 p.2).Nonempty∧¬ z53 A a p.1 p.2) :
 #P≤ M - 2^(#A - 1):=by
 let φ:ZMod M×ℕ→ ZMod M:=fun p=>p.1 - (p.2:ZMod M)*a
 let B:Finset (ZMod M):=(A.erase a).powerset.image (fun U=> ∑ x∈U,(x - a))
 have c:#B=2^(#A - 1):=by
  rw[card_image_of_injOn]
  · rw[Finset.card_powerset,card_erase_of_mem ha]
  · intro U hU V hV heq;rw[Finset.mem_coe,mem_powerset] at hU hV
    let A':=A.image (fun x=>x - a)
    have d:IsValidMod A':=by
     simpa[A',sub_eq_add_neg,add_comm] using z0 (1:(ZMod M)ˣ) (-a) hA
    have e:(0:ZMod M)∈A':=mem_image.mpr ⟨a,ha,sub_self a⟩;have f:U.image (fun x=>x - a)⊆A'.erase 0:=Finset.subset_erase.mpr
     ⟨Finset.image_subset_image (hU.trans (erase_subset a A)),fun h0=>by
      rcases mem_image.mp h0 with ⟨x,hx,hxa⟩;exact (mem_erase.mp (hU hx)).1 (sub_eq_zero.mp hxa)⟩
    have j:V.image (fun x=>x - a)⊆A'.erase 0:=Finset.subset_erase.mpr
     ⟨Finset.image_subset_image (hV.trans (erase_subset a A)),fun h0=>by
      rcases mem_image.mp h0 with ⟨x,hx,hxa⟩;exact (mem_erase.mp (hV hx)).1 (sub_eq_zero.mp hxa)⟩
    have k: ∑ y∈U.image (fun x=>x - a),y= ∑ y∈V.image (fun x=>x - a),y:=by
     rw[sum_image (fun x _ y _ h=>sub_left_inj.mp h),
      sum_image (fun x _ y _ h=>sub_left_inj.mp h)]
     exact heq
    have n:=z1 d e f j k;ext x;constructor
    · intro hx;have:=n ▸ Finset.mem_image_of_mem (fun y=>y - a) hx
      rcases mem_image.mp this with ⟨y,hy,he⟩;exact (sub_left_inj.mp he) ▸ hy
    · intro hx;have:=n.symm ▸ Finset.mem_image_of_mem (fun y=>y - a) hx
      rcases mem_image.mp this with ⟨y,hy,he⟩;exact (sub_left_inj.mp he) ▸ hy
 have o:Disjoint (P.image φ) B:=by
  refine disjoint_left.mpr fun z hz1 hz2=>?_;rcases mem_image.mp hz1 with ⟨⟨g,l⟩,hp,rfl⟩;rcases mem_image.mp hz2 with ⟨U,hU,hUz⟩;rw[mem_powerset] at hU;rcases (hP (g,l) hp).1 with ⟨b,hb⟩;rw[z54,mem_filter] at hb;rcases hb.2 with ⟨V,hV,hVl,hVs⟩;have q:¬ z53 A a g l:=(hP (g,l) hp).2;by_cases hk:#U≤ l
  ·
   by_cases hlt:#U< l
   · apply q
     refine ⟨fun x=>(if x∈U then 1 else 0)+(if x=a then l - #U else 0),?_,?_,?_⟩
     · simp only[sum_add_distrib,Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (hU.trans (erase_subset a A)),
        sum_const,smul_eq_mul,mul_one,Finset.sum_ite_eq',ha,ite_true]
       omega
     · simp only[Nat.cast_add,add_mul,sum_add_distrib]
       have r: ∑ x∈A,((if x∈U then 1 else 0:ℕ):ZMod M)*x= ∑ x∈U,x:=by
        have:(fun x:ZMod M=>((if x∈U then 1 else 0:ℕ):ZMod M)*x)=
         fun x=>if x∈U then x else 0:=by ext x;simp
        rw[this,← sum_filter,Finset.filter_mem_eq_inter,
         Finset.inter_eq_right.mpr (hU.trans (erase_subset a A))]
       have s: ∑ x∈A,((if x=a then l - #U else 0:ℕ):ZMod M)*x=
        ((l - #U:ℕ):ZMod M)*a:=by
        rw[Finset.sum_eq_single a (fun x _ hxa=>by simp[hxa]) (fun h=>absurd ha h)];simp
       rw[r,s]
       have t: ∑ x∈U,(x - a)= ∑ x∈U,x - (#U:ZMod M)*a:=by
        simp[sum_sub_distrib,sum_const,nsmul_eq_mul]
       rw[t] at hUz;have u:((l - #U:ℕ):ZMod M)=(l:ZMod M) - (#U:ZMod M):=Nat.cast_sub hlt.le;rw[u];dsimp only[φ] at hUz;linear_combination hUz
     · simp only[ite_true];omega
   ·
    have v:#U=l:=by omega
    have t: ∑ x∈U,(x - a)= ∑ x∈U,x - (#U:ZMod M)*a:=by
     simp[sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw[t,v] at hUz;dsimp only[φ] at hUz
    have w: ∑ x∈U,x=g:=by linear_combination hUz
    let m:ZMod M→ℕ:=fun x=>(if x=b then 2 else 0)+(if x∈V then 1 else 0)
    have hc: ∑ x∈A,m x=#U:=by
     simp only[m,sum_add_distrib,Finset.sum_ite_eq',hb.1,ite_true,
      Finset.sum_ite_mem,Finset.inter_eq_right.mpr (hV.trans (erase_subset b A)),
      sum_const,smul_eq_mul,mul_one];omega
    have hd: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈U,x:=by
     simp only[m,Nat.cast_add,add_mul,sum_add_distrib]
     have r: ∑ x∈A,((if x=b then 2 else 0:ℕ):ZMod M)*x=2*b:=by
      rw[Finset.sum_eq_single b (fun x _ hxb=>by simp[hxb]) (fun h=>absurd hb.1 h)];simp
     have s: ∑ x∈A,((if x∈V then 1 else 0:ℕ):ZMod M)*x= ∑ x∈V,x:=by
      have:(fun x:ZMod M=>((if x∈V then 1 else 0:ℕ):ZMod M)*x)=
       fun x=>if x∈V then x else 0:=by ext x;simp
      rw[this,← sum_filter,Finset.filter_mem_eq_inter,
       Finset.inter_eq_right.mpr (hV.trans (erase_subset b A))]
     rw[r,s,hVs,w]
    have hf:=z3 hA (hU.trans (erase_subset a A)) m hc hd b hb.1;simp only[m,ite_true] at hf;split_ifs at hf <;> omega
  ·
   push Not at hk
   let m:ZMod M→ℕ:=fun x=>
    (if x=b then 2 else 0)+(if x∈V then 1 else 0)+(if x=a then #U - l else 0)
   have hc: ∑ x∈A,m x=#U:=by
    simp only[m,sum_add_distrib,Finset.sum_ite_eq',hb.1,ha,ite_true,
     Finset.sum_ite_mem,Finset.inter_eq_right.mpr (hV.trans (erase_subset b A)),
     sum_const,smul_eq_mul,mul_one];omega
   have hd: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈U,x:=by
    simp only[m,Nat.cast_add,add_mul,sum_add_distrib]
    have r: ∑ x∈A,((if x=b then 2 else 0:ℕ):ZMod M)*x=2*b:=by
     rw[Finset.sum_eq_single b (fun x _ hxb=>by simp[hxb]) (fun h=>absurd hb.1 h)];simp
    have s: ∑ x∈A,((if x∈V then 1 else 0:ℕ):ZMod M)*x= ∑ x∈V,x:=by
     have:(fun x:ZMod M=>((if x∈V then 1 else 0:ℕ):ZMod M)*x)=
      fun x=>if x∈V then x else 0:=by ext x;simp
     rw[this,← sum_filter,Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (hV.trans (erase_subset b A))]
    have hg: ∑ x∈A,((if x=a then #U - l else 0:ℕ):ZMod M)*x=
     ((#U - l:ℕ):ZMod M)*a:=by
     rw[Finset.sum_eq_single a (fun x _ hxa=>by simp[hxa]) (fun h=>absurd ha h)];simp
    rw[r,s,hg,hVs]
    have t: ∑ x∈U,(x - a)= ∑ x∈U,x - (#U:ZMod M)*a:=by
     simp[sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw[t] at hUz;dsimp only[φ] at hUz;rw[Nat.cast_sub hk.le];linear_combination -hUz
   have hf:=z3 hA (hU.trans (erase_subset a A)) m hc hd b hb.1;simp only[m,ite_true] at hf;split_ifs at hf <;> omega
 have hh:Set.InjOn φ P:=by
  intro ⟨g₁,l₁⟩ hp₁ ⟨g₂,l₂⟩ hp₂ heq;dsimp only[φ] at heq
  by_contra hne
  have hi:l₁< l₂∨l₂< l₁:=by
   by_cases hl:l₁=l₂
   · exfalso;apply hne;ext <;> [linear_combination heq+(by rw[hl]:(l₁:ZMod M)*a=(l₂:ZMod M)*a);exact hl]
   · omega
  have contra:∀ (g1 g2:ZMod M) (l1 l2:ℕ),(g1,l1)∈P→(g2,l2)∈P→
   g1 - (l1:ZMod M)*a=g2 - (l2:ZMod M)*a→ l1< l2→ False:=by
   intro g1 g2 l1 l2 h1 h2 hge hl;rcases (hP (g1,l1) h1).1 with ⟨b,hb⟩;rw[z54,mem_filter] at hb;rcases hb.2 with ⟨V,hV,hVl,hVs⟩;apply (hP (g2,l2) h2).2;refine ⟨fun x=>(if x=b then 2 else 0)+(if x∈V then 1 else 0)+(if x=a then l2 - l1 else 0),
    ?_,?_,?_⟩
   · simp only[sum_add_distrib,Finset.sum_ite_eq',hb.1,ha,ite_true,
      Finset.sum_ite_mem,Finset.inter_eq_right.mpr (hV.trans (erase_subset b A)),
      sum_const,smul_eq_mul,mul_one];omega
   · simp only[Nat.cast_add,add_mul,sum_add_distrib]
     have r: ∑ x∈A,((if x=b then 2 else 0:ℕ):ZMod M)*x=2*b:=by
      rw[Finset.sum_eq_single b (fun x _ hxb=>by simp[hxb]) (fun h=>absurd hb.1 h)];simp
     have s: ∑ x∈A,((if x∈V then 1 else 0:ℕ):ZMod M)*x= ∑ x∈V,x:=by
      have:(fun x:ZMod M=>((if x∈V then 1 else 0:ℕ):ZMod M)*x)=
       fun x=>if x∈V then x else 0:=by ext x;simp
      rw[this,← sum_filter,Finset.filter_mem_eq_inter,
       Finset.inter_eq_right.mpr (hV.trans (erase_subset b A))]
     have hg: ∑ x∈A,((if x=a then l2 - l1 else 0:ℕ):ZMod M)*x=
      ((l2 - l1:ℕ):ZMod M)*a:=by
      rw[Finset.sum_eq_single a (fun x _ hxa=>by simp[hxa]) (fun h=>absurd ha h)];simp
     rw[r,s,hg,hVs,Nat.cast_sub hl.le];linear_combination hge
   · dsimp only;simp only[ite_true];omega
  rcases hi with h | h
  · exact contra g₁ g₂ l₁ l₂ hp₁ hp₂ heq h
  · exact contra g₂ g₁ l₂ l₁ hp₂ hp₁ heq.symm h
 have hj:#(P.image φ∪B)≤ Fintype.card (ZMod M):=Finset.card_le_univ _;rw[card_union_of_disjoint o,card_image_of_injOn hh,c,ZMod.card] at hj;omega
lemma z57 {n M:ℕ} (hn:100≤ n) (hM:M<2^n)
 {R:ℝ} (hR:R≤67 / 256)
 (hineq:461 / 100 - 57 / 10*((n - 2:ℝ) / (n:ℝ)^2)≤
  (2*n:ℝ) / (n - 1:ℝ)*(2*(M:ℝ) / (2:ℝ)^n - 1)+968 / 100*R) :
 False:=by
 have hnp:(0:ℝ)<(n:ℝ):=by exact_mod_cast (by omega:0< n)
 have a:(0:ℝ)<(n:ℝ) - 1:=by
  have:(100:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  linarith
 have b:(0:ℝ)<(2:ℝ)^n:=by positivity
 have hMlt:2*(M:ℝ) / (2:ℝ)^n - 1<1:=by
  have:(M:ℝ)<(2:ℝ)^n:=by exact_mod_cast hM
  rw[sub_lt_iff_lt_add,div_lt_iff₀ b];linarith
 have hn_frac:(2*n:ℝ) / (n - 1:ℝ)≤200 / 99:=by
  have c:(100:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  rw[div_le_div_iff₀ a (by norm_num:(0:ℝ)<99)];linarith
 have hu_frac:((n:ℝ) - 2) / (n:ℝ)^2≤98 / 10000:=by
  have c:(100:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  rw[div_le_div_iff₀ (by positivity) (by norm_num:(0:ℝ)<10000)];nlinarith
 have hprod:(2*n:ℝ) / (n - 1:ℝ)*(2*(M:ℝ) / (2:ℝ)^n - 1)<200 / 99:=by
  have hpos:0<(2*n:ℝ) / (n - 1:ℝ):=div_pos (by linarith) a
  nlinarith
 linarith
def z58 {M:ℕ} (A S:Finset (ZMod M)) (b a:ZMod M):Bool:=
 decide (∃ W⊆A.erase a,#W=#(S.erase b)∧
  2*b+ ∑ x∈S.erase b,x=2*a+ ∑ x∈W,x)
lemma z59 {M:ℕ} {A S:Finset (ZMod M)} (hA:IsValidMod A) (hSA:S⊆A)
 {b a:ZMod M} (hb:b∈S) (ha:a∈A\S) :
 let z:ZMod M:= ∑ x∈S,x+b
 let l:ℕ:=#S+1
 let z':ZMod M:= ∑ x∈A\S,x+a
 let l':ℕ:=#(A\S)+1
 (z54 A z l=insert b ((A\S).filter (fun y=>z58 A S b y=true)))∧
 (z58 A S b a=false→¬ z53 A a z l∨¬ z53 A b z' l')∧
 (z58 A S b a=true↔z58 A (A\S) a b=true):=by
 intro z l z' l';have d:b∈A:=hSA hb;have e:a∈A:=(mem_sdiff.mp ha).1;have haS:a∉S:=(mem_sdiff.mp ha).2
 have g:2*b+ ∑ x∈S.erase b,x=z:=by
  have:=Finset.add_sum_erase S id hb
  change b+ ∑ x∈S.erase b,x= ∑ x∈S,x at this;dsimp only[z];linear_combination this
 have j:#(S.erase b)+2=l:=by
  have:=card_erase_of_mem hb
  have hpos:0<#S:=card_pos.mpr ⟨b,hb⟩;dsimp only[l];omega
 have k:∀ c∈S,c∈z54 A z l→ c=b:=by
  intro c hcS hcP;rw[z54,mem_filter] at hcP;rcases hcP.2 with ⟨V,hV,hVl,hVs⟩
  by_contra hcb
  let T:Finset (ZMod M):=insert c V
  have n:T⊆A:=Finset.insert_subset (hSA hcS) (hV.trans (erase_subset c A));have o:c∉V:=fun h=>(mem_erase.mp (hV h)).1 rfl
  have hTc:#T=#S:=by rw[card_insert_of_notMem o];omega
  let m:ZMod M→ℕ:=fun x=>(if x∈S.erase c then 1 else 0)+(if x=b then 1 else 0)
  have p: ∑ x∈A,m x=#T:=by
   simp only[m,sum_add_distrib,Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr ((erase_subset c S).trans hSA),
    sum_const,smul_eq_mul,mul_one,Finset.sum_ite_eq',d,ite_true]
   have:=card_erase_of_mem hcS;omega
  have q: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈T,x:=by
   simp only[m,Nat.cast_add,add_mul,sum_add_distrib]
   have r: ∑ x∈A,((if x∈S.erase c then 1 else 0:ℕ):ZMod M)*x= ∑ x∈S.erase c,x:=by
    have:(fun x:ZMod M=>((if x∈S.erase c then 1 else 0:ℕ):ZMod M)*x)=
     fun x=>if x∈S.erase c then x else 0:=by ext x;simp
    rw[this,← sum_filter,Finset.filter_mem_eq_inter,
     Finset.inter_eq_right.mpr ((erase_subset c S).trans hSA)]
   have s: ∑ x∈A,((if x=b then 1 else 0:ℕ):ZMod M)*x=b:=by
    rw[Finset.sum_eq_single b (fun x _ hxb=>by simp[hxb]) (fun h=>absurd d h)];simp
   have t:=Finset.add_sum_erase S id hcS;change c+ ∑ x∈S.erase c,x= ∑ x∈S,x at t;rw[r,s,sum_insert o];dsimp only[z] at hVs;linear_combination t - hVs
  have u:=z3 hA n m p q b d;have v:b∈S.erase c:=mem_erase.mpr ⟨Ne.symm hcb,hb⟩;simp only[m,v,ite_true] at u;split_ifs at u <;> omega
 refine ⟨?_,?_,?_⟩
 · ext c;constructor
   · intro hc
     by_cases hcS:c∈S
     · exact mem_insert.mpr (Or.inl (k c hcS hc))
     · apply Finset.mem_insert_of_mem;rw[mem_filter]
       have w:c∈A:=(mem_filter.mp hc).1;refine ⟨mem_sdiff.mpr ⟨w,hcS⟩,?_⟩;rcases (mem_filter.mp hc).2 with ⟨W,hW,hWl,hWs⟩;unfold z58;rw[decide_eq_true_eq]
       exact ⟨W,hW,by omega,by linear_combination g - hWs⟩
   · intro hc
     rcases mem_insert.mp hc with he | hcF
     · rw[he,z54,mem_filter];exact ⟨d,S.erase b,Finset.erase_subset_erase b hSA,j,g⟩
     · rw[mem_filter] at hcF
       have w:c∈A:=(mem_sdiff.mp hcF.1).1;have h:=hcF.2;unfold z58 at h;rw[decide_eq_true_eq] at h;rcases h with ⟨W,hW,hWl,hWs⟩;rw[z54,mem_filter]
       exact ⟨w,W,hW,by omega,by linear_combination g - hWs⟩
 · intro hno
   by_contra hboth;push Not at hboth
   rcases hboth with ⟨⟨m1,hm1c,hm1s,hm1a⟩,⟨m2,hm2c,hm2s,hm2b⟩⟩
   let m:ZMod M→ℕ:=fun x=>
    (if x=a then m1 x - 1 else m1 x)+(if x=b then m2 x - 1 else m2 x)
   have p: ∑ x∈A,m x=#A:=by
    have h1: ∑ x∈A,(if x=a then m1 x - 1 else m1 x)=l - 1:=by
     have hd:=Finset.add_sum_erase A (fun x=>if x=a then m1 x - 1 else m1 x) e;have ha2:=Finset.add_sum_erase A m1 e;have he: ∑ x∈A.erase a,(if x=a then m1 x - 1 else m1 x)= ∑ x∈A.erase a,m1 x:=
      sum_congr rfl fun x hx=>by simp[Finset.ne_of_mem_erase hx]
     simp only[ite_true] at hd;rw[he] at hd;omega
    have h2: ∑ x∈A,(if x=b then m2 x - 1 else m2 x)=l' - 1:=by
     have hf:=Finset.add_sum_erase A (fun x=>if x=b then m2 x - 1 else m2 x) d;have hb2:=Finset.add_sum_erase A m2 d;have he: ∑ x∈A.erase b,(if x=b then m2 x - 1 else m2 x)= ∑ x∈A.erase b,m2 x:=
      sum_congr rfl fun x hx=>by simp[Finset.ne_of_mem_erase hx]
     simp only[ite_true] at hf;rw[he] at hf;omega
    have hsum_card:#S+#(A\S)=#A:=card_sdiff_add_card_eq_card hSA |>.symm |> fun h=>by omega
    rw[show ∑ x∈A,m x=(∑ x∈A,if x=a then m1 x - 1 else m1 x)+
     ∑ x∈A,(if x=b then m2 x - 1 else m2 x) from sum_add_distrib,h1,h2]
    dsimp only[l,l'];omega
   have q: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈A,x:=by
    have hp1: ∑ x∈A,((if x=a then m1 x - 1 else m1 x:ℕ):ZMod M)*x= ∑ x∈S,x+b - a:=by
     have hh:∀ x∈A,((if x=a then m1 x - 1 else m1 x:ℕ):ZMod M)*x=
      (m1 x:ZMod M)*x - (if x=a then a else 0):=fun x _ => by
      by_cases hxa:x=a
      · subst hxa;simp only[ite_true];rw[Nat.cast_sub hm1a,Nat.cast_one];ring
      · simp[hxa]
     rw[sum_congr rfl hh,sum_sub_distrib,hm1s,
      Finset.sum_eq_single a (fun x _ hxa=>if_neg hxa) (fun h=>absurd e h),if_pos rfl]
    have hp2: ∑ x∈A,((if x=b then m2 x - 1 else m2 x:ℕ):ZMod M)*x= ∑ x∈A\S,x+a - b:=by
     have hh:∀ x∈A,((if x=b then m2 x - 1 else m2 x:ℕ):ZMod M)*x=
      (m2 x:ZMod M)*x - (if x=b then b else 0):=fun x _ => by
      by_cases hxb:x=b
      · subst hxb;simp only[ite_true];rw[Nat.cast_sub hm2b,Nat.cast_one];ring
      · simp[hxb]
     rw[sum_congr rfl hh,sum_sub_distrib,hm2s,
      Finset.sum_eq_single b (fun x _ hxb=>if_neg hxb) (fun h=>absurd d h),if_pos rfl]
    have hsp:∀ x∈A,(m x:ZMod M)*x=
     ((if x=a then m1 x - 1 else m1 x:ℕ):ZMod M)*x+
     ((if x=b then m2 x - 1 else m2 x:ℕ):ZMod M)*x:=fun x _ => by
     dsimp only[m];rw[Nat.cast_add,add_mul]
    rw[sum_congr rfl hsp,sum_add_distrib,hp1,hp2]
    have hAs: ∑ x∈S,x+ ∑ x∈A\S,x= ∑ x∈A,x:=by
     have:=Finset.sum_sdiff hSA (f:=id);dsimp only[id] at this;linear_combination this
    linear_combination hAs
   have hl:=hA m p q
   have hm:∀ x∈A,(if x=a then m1 x - 1 else m1 x)≤1:=fun x hx=>by
    have:=hl x hx;dsimp only[m] at this;omega
   have hm1a_ge2:2≤ m1 a:=by
    by_contra hlt;have hn:m1 a=1:=by omega
    have hT_card:#((A.filter (fun x=>m1 x=1)))=#S+1:=by
     have ho: ∑ x∈A,m1 x= ∑ x∈A.filter (fun x=>m1 x=1),1:=by
      rw[sum_filter];refine sum_congr rfl fun x hx=>?_;have hp:=hm x hx;by_cases hxa:x=a
      · subst hxa;simp[hn]
      · simp only[hxa,ite_false] at hp
        by_cases h1:m1 x=1
        · simp[h1]
        · simp[show m1 x=0 by omega]
     rw[sum_const,smul_eq_mul,mul_one] at ho;omega
    let T:=A.filter (fun x=>m1 x=1)
    have n:T⊆A:=filter_subset _ _
    let mb:ZMod M→ℕ:=fun x=>(if x∈S then 1 else 0)+(if x=b then 1 else 0)
    have hq: ∑ x∈A,mb x=#T:=by
     simp only[mb,sum_add_distrib,Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hSA,sum_const,smul_eq_mul,mul_one,
      Finset.sum_ite_eq',d,ite_true]
     change #S+1=#((A.filter (fun x=>m1 x=1)));omega
    have hr: ∑ x∈A,(mb x:ZMod M)*x= ∑ x∈T,x:=by
     have ht: ∑ x∈T,x= ∑ x∈A,(m1 x:ZMod M)*x:=by
      rw[sum_filter];refine sum_congr rfl fun x hx=>?_;have hp:=hm x hx;by_cases hxa:x=a
      · subst hxa;simp[hn]
      · simp only[hxa,ite_false] at hp
        by_cases h1:m1 x=1
        · simp[h1]
        · simp[show m1 x=0 by omega]
     rw[ht,hm1s];simp only[mb,Nat.cast_add,add_mul,sum_add_distrib]
     have r: ∑ x∈A,((if x∈S then 1 else 0:ℕ):ZMod M)*x= ∑ x∈S,x:=by
      have:(fun x:ZMod M=>((if x∈S then 1 else 0:ℕ):ZMod M)*x)=
       fun x=>if x∈S then x else 0:=by ext x;simp
      rw[this,← sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hSA]
     have s: ∑ x∈A,((if x=b then 1 else 0:ℕ):ZMod M)*x=b:=by
      rw[Finset.sum_eq_single b (fun x _ hxb=>by simp[hxb]) (fun h=>absurd d h)];simp
     rw[r,s]
    have u:=z3 hA n mb hq hr b d;simp only[mb,hb,ite_true] at u;split_ifs at u <;> omega
   have hu:m1 a=2:=by have:=hm a e;simp only[ite_true] at this;omega
   let W:Finset (ZMod M):=(A.erase a).filter (fun x=>m1 x=1)
   have hv:W⊆A.erase a:=filter_subset _ _
   have hy:#W=#(S.erase b):=by
    have hd:=Finset.add_sum_erase A m1 e;rw[hu,hm1c] at hd
    have hz: ∑ x∈A.erase a,m1 x=#W:=by
     rw[show #W= ∑ x∈W,1 by simp,sum_filter];refine sum_congr rfl fun x hx=>?_;have hxa:x≠ a:=Finset.ne_of_mem_erase hx;have hp:=hm x (Finset.mem_of_mem_erase hx);simp only[hxa,ite_false] at hp;by_cases h1:m1 x=1
     · simp[h1]
     · simp[show m1 x=0 by omega]
    have:=card_erase_of_mem hb;dsimp only[l] at hd;omega
   have hab:2*a+ ∑ x∈W,x=2*b+ ∑ x∈S.erase b,x:=by
    have hd:=Finset.add_sum_erase A (fun x=>(m1 x:ZMod M)*x) e;rw[hu,hm1s] at hd
    have hz: ∑ x∈A.erase a,(m1 x:ZMod M)*x= ∑ x∈W,x:=by
     rw[sum_filter];refine sum_congr rfl fun x hx=>?_;have hxa:x≠ a:=Finset.ne_of_mem_erase hx;have hp:=hm x (Finset.mem_of_mem_erase hx);simp only[hxa,ite_false] at hp;by_cases h1:m1 x=1
     · simp[h1]
     · simp[show m1 x=0 by omega]
    rw[hz] at hd;push_cast at hd;linear_combination hd - g
   have hac:z58 A S b a=true:=by
    unfold z58;rw[decide_eq_true_eq];exact ⟨W,hv,hy,hab.symm⟩
   rw[hac] at hno;exact Bool.noConfusion hno
 ·
  have had:∀ (S₁:Finset (ZMod M)) (b₁ a₁:ZMod M),S₁⊆A→ b₁∈S₁→ a₁∈A\S₁→
   z58 A S₁ b₁ a₁=true→ z58 A (A\S₁) a₁ b₁=true:=by
   intro S₁ b₁ a₁ hS₁ hb₁ ha₁ h1;unfold z58 at h1 ⊢;rw[decide_eq_true_eq] at h1 ⊢;rcases h1 with ⟨W,hW,hWl,hWs⟩;have ha₁A:a₁∈A:=(mem_sdiff.mp ha₁).1;have ha₁S:a₁∉S₁:=(mem_sdiff.mp ha₁).2;have hb₁A:b₁∈A:=hS₁ hb₁
   have hb₁W:b₁∉W:=by
    intro hbW
    let m:ZMod M→ℕ:=fun x=>(if x=a₁ then 2 else 0)+(if x∈W.erase b₁ then 1 else 0)
    have p: ∑ x∈A,m x=#S₁:=by
     simp only[m,sum_add_distrib,Finset.sum_ite_eq',ha₁A,ite_true,
      Finset.sum_ite_mem,Finset.inter_eq_right.mpr ((erase_subset b₁ W).trans (hW.trans (erase_subset a₁ A))),
      sum_const,smul_eq_mul,mul_one]
     have:=card_erase_of_mem hbW;have:=card_erase_of_mem hb₁
     have h1pos:0<#S₁:=card_pos.mpr ⟨b₁,hb₁⟩;have hwpos:0<#W:=card_pos.mpr ⟨b₁,hbW⟩;omega
    have q: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈S₁,x:=by
     simp only[m,Nat.cast_add,add_mul,sum_add_distrib]
     have r: ∑ x∈A,((if x=a₁ then 2 else 0:ℕ):ZMod M)*x=2*a₁:=by
      rw[Finset.sum_eq_single a₁ (fun x _ hx=>by simp[hx]) (fun h=>absurd ha₁A h)];simp
     have s: ∑ x∈A,((if x∈W.erase b₁ then 1 else 0:ℕ):ZMod M)*x= ∑ x∈W.erase b₁,x:=by
      have:(fun x:ZMod M=>((if x∈W.erase b₁ then 1 else 0:ℕ):ZMod M)*x)=
       fun x=>if x∈W.erase b₁ then x else 0:=by ext x;simp
      rw[this,← sum_filter,Finset.filter_mem_eq_inter,
       Finset.inter_eq_right.mpr ((erase_subset b₁ W).trans (hW.trans (erase_subset a₁ A)))]
     have hw:=Finset.add_sum_erase W id hbW;have hs:=Finset.add_sum_erase S₁ id hb₁;change b₁+ ∑ x∈W.erase b₁,x= ∑ x∈W,x at hw;change b₁+ ∑ x∈S₁.erase b₁,x= ∑ x∈S₁,x at hs;rw[r,s];linear_combination hw - hWs+hs
    have u:=z3 hA hS₁ m p q a₁ ha₁A;simp only[m,ite_true] at u;split_ifs at u <;> omega
   let E:=(A.erase b₁).erase a₁
   have hae:S₁.erase b₁⊆E:=Finset.subset_erase.mpr
    ⟨Finset.erase_subset_erase b₁ hS₁,fun h=>ha₁S (Finset.mem_of_mem_erase h)⟩
   have haf:W⊆E:=fun x hx=>
    mem_erase.mpr ⟨(mem_erase.mp (hW hx)).1,
     mem_erase.mpr ⟨fun h=>hb₁W (h ▸ hx),Finset.mem_of_mem_erase (hW hx)⟩⟩
   let W':=E\W
   have hag:W' ⊆A.erase b₁:=fun x hx=>
    Finset.mem_of_mem_erase (mem_sdiff.mp hx).1
   have hah:(A\S₁).erase a₁=E\(S₁.erase b₁):=by
    ext x;simp only[E,mem_erase,mem_sdiff]
    constructor
    · rintro ⟨hxa,hxA,hxS⟩;exact ⟨⟨hxa,fun h=>hxS (h ▸ hb₁),hxA⟩,fun h=>hxS h.2⟩
    · rintro ⟨⟨hxa,hxb,hxA⟩,hxne⟩;exact ⟨hxa,hxA,fun hxS=>hxne ⟨hxb,hxS⟩⟩
   refine ⟨W',hag,?_,?_⟩
   · rw[hah,Finset.card_sdiff_of_subset hae,Finset.card_sdiff_of_subset haf,hWl]
   · rw[hah];have h1s:=Finset.sum_sdiff hae (f:=id);have h2s:=Finset.sum_sdiff haf (f:=id);dsimp only[id] at h1s h2s;change ∑ x∈E\S₁.erase b₁,x+ ∑ x∈S₁.erase b₁,x= ∑ x∈E,x at h1s;change ∑ x∈W',x+ ∑ x∈W,x= ∑ x∈E,x at h2s
     linear_combination h1s - h2s - hWs
  constructor
  · exact had S b a hSA hb ha
  · have hSA':A\S⊆A:=sdiff_subset
    have hb':b∈A\(A\S):=by rwa [Finset.sdiff_sdiff_eq_self hSA]
    intro h2
    have:=had (A\S) a b hSA' ha hb' h2
    rwa [Finset.sdiff_sdiff_eq_self hSA] at this
lemma z5a {α:Type*} [DecidableEq α] (E:Finset α) :
 ∑ U∈E.powerset,((#E:ℝ) - 2*(#U:ℝ))^2=(#E:ℝ)*(2:ℝ)^#E:=by
 induction E using Finset.induction_on with
 | empty=>simp
 | @insert e E he ih=>
  rw[Finset.powerset_insert,sum_union]
  · have a:#(insert e E)=#E+1:=card_insert_of_notMem he
    rw[a,sum_image (fun U hU V hV h=>by
     rw[Finset.mem_coe,mem_powerset] at hU hV;ext x;constructor
     · intro hx;have:=h ▸ Finset.mem_insert_of_mem hx
       rcases mem_insert.mp this with rfl | h'
       · exact absurd (hU hx) he
       · exact h'
     · intro hx;have:=h.symm ▸ Finset.mem_insert_of_mem hx
       rcases mem_insert.mp this with rfl | h'
       · exact absurd (hV hx) he
       · exact h')]
    have b: ∑ U∈E.powerset,(((#E+1:ℕ):ℝ) - 2*(#U:ℝ))^2+
     ∑ U∈E.powerset,(((#E+1:ℕ):ℝ) - 2*(#(insert e U):ℝ))^2=
     2* ∑ U∈E.powerset,((#E:ℝ) - 2*(#U:ℝ))^2+2* ∑ _U∈E.powerset,(1:ℝ):=by
     rw[mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib];refine sum_congr rfl fun U hU=>?_;have c:e∉U:=fun h=>he (mem_powerset.mp hU h);rw[card_insert_of_notMem c];push_cast;ring
    rw[b,ih,sum_const,Finset.card_powerset,nsmul_eq_mul,mul_one];push_cast;rw[pow_succ];ring
  · refine disjoint_left.mpr fun U hU1 hU2=>?_
    rcases mem_image.mp hU2 with ⟨V,_,rfl⟩;exact he (mem_powerset.mp hU1 (Finset.mem_insert_self e V))
private noncomputable def z5b {M:ℕ} (A:Finset (ZMod M)) (a g:ZMod M) (l:ℕ):Bool:=
 @decide (z53 A a g l) (Classical.propDecidable _)
lemma usesAtB_eq_false {M:ℕ} {A:Finset (ZMod M)} {a g:ZMod M} {l:ℕ} :
 z5b A a g l=false↔¬ z53 A a g l:=by
 unfold z5b;exact @decide_eq_false_iff_not _ (Classical.propDecidable _)
private noncomputable local instance (priority:=10) {p:Prop}:Decidable p:=Classical.propDecidable p
lemma z5c {α:Type*} (S T:Finset α) (f:α→α→ℝ) :
 ∑ b:{x // x∈S},∑ a:{y // y∈T},f b.1 a.1= ∑ b∈S,∑ a∈T,f b a:=by
 rw[Finset.sum_coe_sort S (fun b=> ∑ a:{y // y∈T},f b a)];exact sum_congr rfl fun b _ => Finset.sum_coe_sort T (fun a=>f b a)
set_option maxHeartbeats 400000 in
theorem large_n_contradiction {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hn:100≤#A) (hM:M<2^#A) (hA:IsValidMod A)
 (hR:(∑ p∈A.offDiag,∑ U∈((A.erase p.1).erase p.2).powerset,
  if z58 A (insert p.1 U) p.1 p.2 then (1:ℝ) else 0) /
  ((#A:ℝ)*(#A - 1:ℝ)*(2:ℝ)^(#A - 2))≤67 / 256) :
 False:=by
 set n:ℕ:=#A
 set T:Finset (Finset (ZMod M)×ZMod M×ZMod M):=
  A.offDiag.biUnion fun p=>
   ((A.erase p.1).erase p.2).powerset.image fun U=>(insert p.1 U,p.1,p.2)
 set cuts:Finset (Finset (ZMod M)):=A.powerset.filter fun S=>S.Nonempty∧S≠ A
 set T2:Finset (Finset (ZMod M)×ZMod M×ZMod M):=
  cuts.biUnion fun S=>S.biUnion fun b=>(A\S).image fun a=>(S,b,a)
 have c:T=T2:=by
  ext ⟨S,b,a⟩;simp only[T,T2,cuts,mem_biUnion,mem_image,mem_powerset,
   mem_offDiag,mem_filter,mem_sdiff,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨b',a' ⟩,⟨hbA,haA,g⟩,U,hU,hSeq,rfl,rfl⟩
    subst hSeq;have d:insert b' U⊆A:=Finset.insert_subset hbA (fun x hx=>
     Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hU hx)))
    have e:a' ∉insert b' U:=fun h=>by
     rcases mem_insert.mp h with rfl | h'
     · exact g rfl
     · exact (mem_erase.mp (hU h')).1 rfl
    refine ⟨insert b' U,⟨d,⟨b',Finset.mem_insert_self _ _⟩,fun he=>e (he ▸ haA)⟩,
     b',Finset.mem_insert_self _ _,a',⟨haA,e⟩,rfl,rfl,rfl⟩
  · rintro ⟨S',⟨d,_,_⟩,b',hbS,a',⟨haA,e⟩,rfl,rfl,rfl⟩;have g:b' ≠ a':=fun h=>e (h ▸ hbS);refine ⟨(b',a'),⟨d hbS,haA,g⟩,S'.erase b',?_,insert_erase hbS,rfl,rfl⟩;intro x hx;refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨Finset.ne_of_mem_erase hx,d (Finset.mem_of_mem_erase hx)⟩⟩;intro hxa;subst hxa;exact e (Finset.mem_of_mem_erase hx)
 have j:∀ f:Finset (ZMod M)→ ZMod M→ ZMod M→ℝ,
  ∑ x∈T,f x.1 x.2.1 x.2.2=
  ∑ p∈A.offDiag,∑ U∈((A.erase p.1).erase p.2).powerset,f (insert p.1 U) p.1 p.2:=by
  intro f;rw[sum_biUnion]
  · refine sum_congr rfl fun p _ => sum_image ?_;intro U hU V hV heq;have hS:=(Prod.mk.inj heq).1;rw[Finset.mem_coe,mem_powerset] at hU hV;ext y;constructor
    · intro hy;rcases mem_insert.mp (hS ▸ Finset.mem_insert_of_mem hy) with rfl | h'
      · exact absurd (Finset.mem_of_mem_erase (hU hy)) (Finset.notMem_erase _ _)
      · exact h'
    · intro hy;rcases mem_insert.mp (hS.symm ▸ Finset.mem_insert_of_mem hy) with rfl | h'
      · exact absurd (Finset.mem_of_mem_erase (hV hy)) (Finset.notMem_erase _ _)
      · exact h'
  · intro p _ q _ hpq
    refine disjoint_left.mpr fun x hx1 hx2=>hpq ?_;rcases mem_image.mp hx1 with ⟨U,_,rfl⟩;rcases mem_image.mp hx2 with ⟨V,_,heq⟩;exact Prod.ext (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
     (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
 have k:∀ f:Finset (ZMod M)→ ZMod M→ ZMod M→ℝ,
  ∑ x∈T2,f x.1 x.2.1 x.2.2=
  ∑ S∈cuts,∑ b∈S,∑ a∈A\S,f S b a:=by
  intro f;rw[sum_biUnion]
  · refine sum_congr rfl fun S _ => ?_;rw[sum_biUnion]
    · refine sum_congr rfl fun b _ => sum_image ?_;intro a1 _ a2 _ h;exact (Prod.mk.inj (Prod.mk.inj h).2).2
    · intro b1 _ b2 _ hne
      refine disjoint_left.mpr fun x hx1 hx2=>hne ?_;rcases mem_image.mp hx1 with ⟨a1,_,rfl⟩;rcases mem_image.mp hx2 with ⟨a2,_,h⟩;exact (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  · intro S1 _ S2 _ hne
    refine disjoint_left.mpr fun x hx1 hx2=>hne ?_;rcases mem_biUnion.mp hx1 with ⟨b1,_,h1⟩;rcases mem_image.mp h1 with ⟨a1,_,rfl⟩;rcases mem_biUnion.mp hx2 with ⟨b2,_,h2⟩;rcases mem_image.mp h2 with ⟨a2,_,h⟩;exact (Prod.mk.inj h).1.symm
 have l:∀ f:Finset (ZMod M)→ ZMod M→ ZMod M→ℝ,
  ∑ S∈cuts,∑ b∈S,∑ a∈A\S,f S b a=
  ∑ p∈A.offDiag,∑ U∈((A.erase p.1).erase p.2).powerset,f (insert p.1 U) p.1 p.2:=
  fun f=>by rw[← k,← c,j]
 let db:Finset (ZMod M)→ ZMod M→ℕ:=fun S b=>((A\S).filter fun a=>z58 A S b a).card
 let da:Finset (ZMod M)→ ZMod M→ℕ:=fun S a=>(S.filter fun b=>z58 A S b a).card
 let Lcut:Finset (ZMod M)→ ZMod M→ ZMod M→ℝ:=
  fun S b a=>(n:ℝ) / (2*(1+(max (db S b) (da S a):ℕ):ℝ))
 let Wtot:ℝ:=(n:ℝ)*((n:ℝ) - 1)*(2:ℝ)^(n - 2)
 have m:0< Wtot:=by
  have h100:(100:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  have h1:(0:ℝ)<(n:ℝ) - 1:=by linarith
  positivity
 have o:(0:ℝ)<(n:ℝ):=by exact_mod_cast (by omega:0< n)
 have r:∀ S∈cuts,
  (461 / 100:ℝ)*((#S:ℝ)*(#(A\S):ℝ)) -
   57 / 10*(((#(A\S):ℝ) - (#S:ℝ)) / (n:ℝ))^2*((#S:ℝ)*(#(A\S):ℝ))≤
  ∑ b∈S,∑ a∈A\S,
   ((if z58 A S b a then (0:ℝ) else Lcut S b a)+
    968 / 100*(if z58 A S b a then (1:ℝ) else 0)):=by
  intro S hSc;have d:S⊆A:=mem_powerset.mp (mem_filter.mp hSc).1;have s:S.Nonempty:=(mem_filter.mp hSc).2.1;have t:S≠ A:=(mem_filter.mp hSc).2.2
  have u:(A\S).Nonempty:=by
   by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at hemp
   exact t (Finset.Subset.antisymm d hemp)
  have v:#S+#(A\S)=n:=by
   have:=card_sdiff_add_card_eq_card d;omega
  have w:=z52 (α:={x // x∈S}) (β:={y // y∈A\S})
   (by rw[Fintype.card_coe];exact card_pos.mpr s)
   (by rw[show Fintype.card {y // y∈A\S}=#(A\S) from Fintype.card_coe (A\S)]
       exact card_pos.mpr u)
   (by rw[show Fintype.card {x // x∈S}=#S from Fintype.card_coe S,
        show Fintype.card {y // y∈A\S}=#(A\S) from Fintype.card_coe (A\S)];omega)
   (fun b a=>z58 A S b.1 a.1)
  dsimp only at w
  have z:(Fintype.card {x // x∈S}:ℝ)=(#S:ℝ):=by rw[Fintype.card_coe]
  have hcb:(Fintype.card {y // y∈A\S}:ℝ)=(#(A\S):ℝ):=by
   rw[show Fintype.card {y // y∈A\S}=#(A\S) from Fintype.card_coe (A\S)]
  have hrp:(0:ℝ)<(#S:ℝ):=by exact_mod_cast card_pos.mpr s
  have hcp:(0:ℝ)<(#(A\S):ℝ):=by exact_mod_cast card_pos.mpr u
  have hh:(#S:ℝ)+(#(A\S):ℝ)=(n:ℝ):=by exact_mod_cast v
  have hi:∀ b:{x // x∈S},
   (Finset.univ.filter fun a:{y // y∈A\S}=>z58 A S b.1 a.1=true).card=db S b.1:=by
   intro b;dsimp only[db]
   refine Finset.card_bij (fun a _ => a.1) (fun a ha=>by
    rw[mem_filter];exact ⟨a.2,(mem_filter.mp ha).2⟩)
    (fun a1 _ a2 _ h=>Subtype.ext h) (fun a ha=>by
     rw[mem_filter] at ha;exact ⟨⟨a,ha.1⟩,mem_filter.mpr ⟨mem_univ _,ha.2⟩,rfl⟩)
  have hj:∀ a:{y // y∈A\S},
   (Finset.univ.filter fun b:{x // x∈S}=>z58 A S b.1 a.1=true).card=da S a.1:=by
   intro a;dsimp only[da]
   refine Finset.card_bij (fun b _ => b.1) (fun b hb=>by
    rw[mem_filter];exact ⟨b.2,(mem_filter.mp hb).2⟩)
    (fun b1 _ b2 _ h=>Subtype.ext h) (fun b hb=>by
     rw[mem_filter] at hb;exact ⟨⟨b,hb.1⟩,mem_filter.mpr ⟨mem_univ _,hb.2⟩,rfl⟩)
  have hl:∀ (b:{x // x∈S}) (a:{y // y∈A\S}),
   1 / (2 / (n:ℝ)+max ((1+((#(A\S):ℝ) - (#S:ℝ)) / (n:ℝ))*((db S b.1:ℝ) / (#(A\S):ℝ)))
    ((1 - ((#(A\S):ℝ) - (#S:ℝ)) / (n:ℝ))*((da S a.1:ℝ) / (#S:ℝ))))=Lcut S b.1 a.1:=by
   intro b a;have h1u:(1+((#(A\S):ℝ) - (#S:ℝ)) / (n:ℝ))*((db S b.1:ℝ) / (#(A\S):ℝ))=
    2*(db S b.1:ℝ) / (n:ℝ):=by field_simp;nlinarith
   have h1v:(1 - ((#(A\S):ℝ) - (#S:ℝ)) / (n:ℝ))*((da S a.1:ℝ) / (#S:ℝ))=
    2*(da S a.1:ℝ) / (n:ℝ):=by field_simp;nlinarith
   rw[h1u,h1v];have hr:max (2*(db S b.1:ℝ) / (n:ℝ)) (2*(da S a.1:ℝ) / (n:ℝ))=
    2*((max (db S b.1) (da S a.1):ℕ):ℝ) / (n:ℝ):=by
    rcases max_choice (db S b.1) (da S a.1) with h | h
    · rw[h,max_eq_left];have:(da S a.1:ℝ)≤(db S b.1:ℝ):=by
       exact_mod_cast (h ▸ le_max_right (db S b.1) (da S a.1))
      exact div_le_div_of_nonneg_right (by linarith) o.le
    · rw[h,max_eq_right];have:(db S b.1:ℝ)≤(da S a.1:ℝ):=by
       exact_mod_cast (h ▸ le_max_left (db S b.1) (da S a.1))
      exact div_le_div_of_nonneg_right (by linarith) o.le
   rw[hr];dsimp only[Lcut];have hs:2 / (n:ℝ)+2*((max (db S b.1) (da S a.1):ℕ):ℝ) / (n:ℝ)=
    2*(1+((max (db S b.1) (da S a.1):ℕ):ℝ)) / (n:ℝ):=by ring
   rw[hs,one_div_div]
  simp only[z,hcb,hh,hi,hj,hl] at w;have ht:=mul_le_mul_of_nonneg_right w (mul_pos hrp hcp).le;have hv: ∑ b:{x // x∈S},∑ a:{y // y∈A\S},
   (if z58 A S b.1 a.1=true then (0:ℝ) else Lcut S b.1 a.1)=
   ∑ b∈S,∑ a∈A\S,(if z58 A S b a=true then (0:ℝ) else Lcut S b a):=
   z5c S (A\S) (fun b a=>if z58 A S b a=true then (0:ℝ) else Lcut S b a)
  have hw: ∑ b:{x // x∈S},∑ a:{y // y∈A\S},
   (if z58 A S b.1 a.1=true then (1:ℝ) else 0)=
   ∑ b∈S,∑ a∈A\S,(if z58 A S b a=true then (1:ℝ) else 0):=
   z5c S (A\S) (fun b a=>if z58 A S b a=true then (1:ℝ) else 0)
  rw[hv,hw] at ht;have hrhs:((∑ b∈S,∑ a∈A\S,if z58 A S b a=true then (0:ℝ) else Lcut S b a) / ((#S:ℝ)*(#(A\S):ℝ))+
   968 / 100*((∑ b∈S,∑ a∈A\S,if z58 A S b a=true then (1:ℝ) else 0) / ((#S:ℝ)*(#(A\S):ℝ))))*
   ((#S:ℝ)*(#(A\S):ℝ))=
   ∑ b∈S,∑ a∈A\S,((if z58 A S b a=true then (0:ℝ) else Lcut S b a)+
    968 / 100*(if z58 A S b a=true then (1:ℝ) else 0)):=by
   simp only[sum_add_distrib,← mul_sum];field_simp
  linarith
 have hz:=sum_le_sum r
 have haa: ∑ S∈cuts,(#S:ℝ)*(#(A\S):ℝ)=Wtot:=by
  have h1: ∑ S∈cuts,(#S:ℝ)*(#(A\S):ℝ)= ∑ S∈cuts,∑ _b∈S,∑ _a∈A\S,(1:ℝ):=by
   refine sum_congr rfl fun S _ => by simp
  rw[h1,l]
  have hab:(#A.offDiag:ℝ)=(n:ℝ)*((n:ℝ) - 1):=by
   rw[offDiag_card];have h1n:n≤ n*n:=Nat.le_mul_self n;rw[Nat.cast_sub h1n];push_cast;ring
  have had:∀ p∈A.offDiag,(#(((A.erase p.1).erase p.2).powerset):ℝ)=(2:ℝ)^(n - 2):=by
   intro p hp;rw[mem_offDiag] at hp;have hne:p.2∈A.erase p.1:=mem_erase.mpr ⟨hp.2.2.symm,hp.2.1⟩;rw[Finset.card_powerset,card_erase_of_mem hne,card_erase_of_mem hp.1]
   have:n - 1 - 1=n - 2:=by omega
   rw[this];push_cast;rfl
  calc ∑ p∈A.offDiag,∑ _U∈((A.erase p.1).erase p.2).powerset,(1:ℝ)
      = ∑ p∈A.offDiag,(2:ℝ)^(n - 2):=sum_congr rfl fun p hp=>by
          rw[sum_const,nsmul_eq_mul,mul_one];exact had p hp
    _ = (#A.offDiag:ℝ)*(2:ℝ)^(n - 2):=by rw[sum_const,nsmul_eq_mul]
    _ = Wtot:=by rw[hab]
 have haf: ∑ S∈cuts,(((#(A\S):ℝ) - (#S:ℝ)) / (n:ℝ))^2*((#S:ℝ)*(#(A\S):ℝ))=
  ((n:ℝ) - 2) / (n:ℝ)^2*Wtot:=by
  have h1: ∑ S∈cuts,(((#(A\S):ℝ) - (#S:ℝ)) / (n:ℝ))^2*((#S:ℝ)*(#(A\S):ℝ))=
   ∑ S∈cuts,∑ _b∈S,∑ _a∈A\S,(((#(A\S):ℝ) - (#S:ℝ)) / (n:ℝ))^2:=by
   refine sum_congr rfl fun S _ => by
    simp only[sum_const,nsmul_eq_mul];ring
  rw[h1,l];have hag:∀ p∈A.offDiag,
   ∑ U∈((A.erase p.1).erase p.2).powerset,
    (((#(A\insert p.1 U):ℝ) - (#(insert p.1 U):ℝ)) / (n:ℝ))^2=
   ((n:ℝ) - 2) / (n:ℝ)^2*(2:ℝ)^(n - 2):=by
   intro p hp;rw[mem_offDiag] at hp
   set E:=(A.erase p.1).erase p.2
   have hEc:#E=n - 2:=by
    have hne:p.2∈A.erase p.1:=mem_erase.mpr ⟨hp.2.2.symm,hp.2.1⟩;rw[show E=(A.erase p.1).erase p.2 from rfl,card_erase_of_mem hne,
     card_erase_of_mem hp.1];omega
   have hrew:∀ U∈E.powerset,
    (((#(A\insert p.1 U):ℝ) - (#(insert p.1 U):ℝ)) / (n:ℝ))^2=
    (((#E:ℝ) - 2*(#U:ℝ))^2) / (n:ℝ)^2:=by
    intro U hU;rw[mem_powerset] at hU;have hp1U:p.1∉U:=fun h=>(mem_erase.mp (Finset.mem_of_mem_erase (hU h))).1 rfl;have d:insert p.1 U⊆A:=Finset.insert_subset hp.1 (fun x hx=>
     Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hU hx)))
    have hsd:=card_sdiff_add_card_eq_card d;have hins:=card_insert_of_notMem hp1U
    have hal:(#(A\insert p.1 U):ℝ) - (#(insert p.1 U):ℝ)=(#E:ℝ) - 2*(#U:ℝ):=by
     have:#(A\insert p.1 U)+#(insert p.1 U)=n:=by omega
     have h1r:(#(A\insert p.1 U):ℝ)+(#(insert p.1 U):ℝ)=(n:ℝ):=by exact_mod_cast this
     have h2r:(#(insert p.1 U):ℝ)=(#U:ℝ)+1:=by exact_mod_cast hins
     have h3r:(#E:ℝ)=(n:ℝ) - 2:=by
      have:#E+2=n:=by omega
      have:(#E:ℝ)+2=(n:ℝ):=by exact_mod_cast this
      linarith
     linarith
    rw[hal,div_pow]
   rw[sum_congr rfl hrew,← Finset.sum_div,z5a E,hEc]
   have hEr:((n - 2:ℕ):ℝ)=(n:ℝ) - 2:=Nat.cast_sub (by omega)
   rw[hEr];ring
  rw[sum_congr rfl hag,sum_const,nsmul_eq_mul]
  have hab:(#A.offDiag:ℝ)=(n:ℝ)*((n:ℝ) - 1):=by
   rw[offDiag_card,Nat.cast_sub (Nat.le_mul_self n)];push_cast;ring
  rw[hab];dsimp only[Wtot];ring
 have han: ∑ S∈cuts,∑ b∈S,∑ a∈A\S,
  (if z58 A S b a=false∧¬ z53 A a (∑ x∈S,x+b) (#S+1) then
   (1:ℝ) / (#(z54 A (∑ x∈S,x+b) (#S+1)):ℝ) else 0)≤
  (n:ℝ)*((M - 2^(n - 1):ℕ):ℝ):=by
  have hao: ∑ S∈cuts,∑ b∈S,∑ a∈A\S,
   (if z58 A S b a=false∧¬ z53 A a (∑ x∈S,x+b) (#S+1) then
    (1:ℝ) / (#(z54 A (∑ x∈S,x+b) (#S+1)):ℝ) else 0)≤
   ∑ a∈A,∑ x∈(A.erase a).powerset.biUnion (fun U=>
    (A.erase a\U).image fun b=>(insert b U,b)),
    (if ¬ z53 A a (∑ y∈x.1,y+x.2) (#x.1+1) then
     (1:ℝ) / (#(z54 A (∑ y∈x.1,y+x.2) (#x.1+1)):ℝ) else 0):=by
   have h1:∀ S∈cuts,∀ b∈S,∀ a∈A\S,
    (if z58 A S b a=false∧¬ z53 A a (∑ x∈S,x+b) (#S+1) then
     (1:ℝ) / (#(z54 A (∑ x∈S,x+b) (#S+1)):ℝ) else 0)≤
    (if ¬ z53 A a (∑ x∈S,x+b) (#S+1) then
     (1:ℝ) / (#(z54 A (∑ x∈S,x+b) (#S+1)):ℝ) else 0):=by
    intro S _ b _ a _;by_cases hc:z58 A S b a=false <;> by_cases hu:z53 A a (∑ x∈S,x+b) (#S+1)
    · simp[hc,hu]
    · simp[hc,hu]
    · simp[hc,hu]
    · simp only[hc,hu,↓reduceIte,not_false_eq_true];positivity
   have hap:=sum_le_sum fun S hS=>sum_le_sum fun b hb=>
    sum_le_sum fun a ha=>h1 S hS b hb a ha
   refine hap.trans (le_of_eq ?_);rw[l]
   let F:Finset (ZMod M)×ZMod M×ZMod M→ℝ:=fun x=>
    if ¬ z53 A x.2.2 (∑ y∈x.1,y+x.2.1) (#x.1+1) then
     (1:ℝ) / (#(z54 A (∑ y∈x.1,y+x.2.1) (#x.1+1)):ℝ) else 0
   change ∑ p∈A.offDiag,∑ U∈((A.erase p.1).erase p.2).powerset,F (insert p.1 U,p.1,p.2)=_;rw[← j (fun S b a=>F (S,b,a))]
   let T3:=A.biUnion fun a=>(A.erase a).powerset.biUnion fun U=>
    (A.erase a\U).image fun b=>(insert b U,b,a)
   have hTT3:T=T3:=by
    ext ⟨S,b,a⟩;simp only[T,T3,mem_biUnion,mem_image,mem_powerset,
     mem_offDiag,mem_sdiff,mem_erase,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨b',a' ⟩,⟨hbA,haA,g⟩,U,hU,hSeq,rfl,rfl⟩;refine ⟨a',haA,U,fun x hx=>mem_erase.mpr
       ⟨(mem_erase.mp (hU hx)).1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hU hx))⟩,
       b',⟨⟨g,hbA⟩,fun h=>(mem_erase.mp (Finset.mem_of_mem_erase (hU h))).1 rfl⟩,
       hSeq,rfl,rfl⟩
    · rintro ⟨a',haA,U,hU,b',⟨⟨g,hbA⟩,hbU⟩,hSeq,rfl,rfl⟩
      refine ⟨(b',a'),⟨hbA,haA,g⟩,U,fun x hx=>
       mem_erase.mpr ⟨(mem_erase.mp (hU hx)).1,
        mem_erase.mpr ⟨fun h=>hbU (by dsimp at h;exact h ▸ hx),(mem_erase.mp (hU hx)).2⟩⟩,
       hSeq,rfl,rfl⟩
   rw[hTT3,sum_biUnion]
   · refine sum_congr rfl fun a _ => ?_;have har:Set.PairwiseDisjoint (↑(A.erase a).powerset:Set (Finset (ZMod M)))
      (fun U=>(A.erase a\U).image fun b=>(insert b U,b)):=by
      intro U1 _ U2 _ hne;refine disjoint_left.mpr fun x hx1 hx2=>hne ?_;rcases mem_image.mp hx1 with ⟨b1,hb1,rfl⟩;rcases mem_image.mp hx2 with ⟨b2,hb2,h⟩;have has:b1=b2:=(Prod.mk.inj h).2.symm;subst has;have hat:insert b1 U1=insert b1 U2:=(Prod.mk.inj h).1.symm;have h1n:b1∉U1:=(mem_sdiff.mp hb1).2;have h2n:b1∉U2:=(mem_sdiff.mp hb2).2;ext y;constructor
      · intro hy;rcases mem_insert.mp (hat ▸ Finset.mem_insert_of_mem hy) with rfl | h'
        · exact absurd hy h1n
        · exact h'
      · intro hy;rcases mem_insert.mp (hat.symm ▸ Finset.mem_insert_of_mem hy) with rfl | h'
        · exact absurd hy h2n
        · exact h'
     rw[sum_biUnion,sum_biUnion har]
     · refine sum_congr rfl fun U _ => ?_
       rw[sum_image (fun b1 _ b2 _ h=>(Prod.mk.inj (Prod.mk.inj h).2).1),
        sum_image (fun b1 _ b2 _ h=>(Prod.mk.inj h).2)]
     · intro U1 _ U2 _ hne
       refine disjoint_left.mpr fun x hx1 hx2=>hne ?_;rcases mem_image.mp hx1 with ⟨b1,hb1,rfl⟩;rcases mem_image.mp hx2 with ⟨b2,hb2,h⟩;have has:b1=b2:=(Prod.mk.inj (Prod.mk.inj h).2).1.symm;subst has;have hat:insert b1 U1=insert b1 U2:=(Prod.mk.inj h).1.symm;have h1n:b1∉U1:=(mem_sdiff.mp hb1).2;have h2n:b1∉U2:=(mem_sdiff.mp hb2).2;ext y;constructor
       · intro hy;rcases mem_insert.mp (hat ▸ Finset.mem_insert_of_mem hy) with rfl | h'
         · exact absurd hy h1n
         · exact h'
       · intro hy;rcases mem_insert.mp (hat.symm ▸ Finset.mem_insert_of_mem hy) with rfl | h'
         · exact absurd hy h2n
         · exact h'
   · intro a1 _ a2 _ hne
     refine disjoint_left.mpr fun x hx1 hx2=>hne ?_;rcases mem_biUnion.mp hx1 with ⟨U1,_,h1⟩;rcases mem_image.mp h1 with ⟨b1,_,rfl⟩;rcases mem_biUnion.mp hx2 with ⟨U2,_,h2⟩;rcases mem_image.mp h2 with ⟨b2,_,h⟩;exact (Prod.mk.inj (Prod.mk.inj h).2).2.symm
  refine hao.trans ((Finset.sum_le_card_nsmul A _ ((M - 2^(n - 1):ℕ):ℝ) fun a ha=>?_).trans_eq (by
   rw[nsmul_eq_mul]))
  set pairs:=(A.erase a).powerset.biUnion fun U=>(A.erase a\U).image fun b=>(insert b U,b)
  let key:Finset (ZMod M)×ZMod M→ ZMod M×ℕ:=fun x=>(∑ y∈x.1,y+x.2,#x.1+1)
  let P_a:Finset (ZMod M×ℕ):=(pairs.filter fun x=>¬ z53 A a (key x).1 (key x).2).image key
  have hav:∀ p∈P_a,(z54 A p.1 p.2).Nonempty∧¬ z53 A a p.1 p.2:=by
   intro p hp;rcases mem_image.mp hp with ⟨⟨S,b⟩,hmem,rfl⟩;rw[mem_filter] at hmem;refine ⟨⟨b,?_⟩,hmem.2⟩;rcases mem_biUnion.mp hmem.1 with ⟨U,hU,hb⟩;rcases mem_image.mp hb with ⟨b',hb',heq⟩;have has:b' =b:=(Prod.mk.inj heq).2;have hat:insert b' U=S:=(Prod.mk.inj heq).1;subst has;subst hat;have hbA:b' ∈A:=Finset.mem_of_mem_erase (mem_sdiff.mp hb').1;have hUA:U⊆A:=fun x hx=>Finset.mem_of_mem_erase (mem_powerset.mp hU hx);have hbU:b' ∉U:=(mem_sdiff.mp hb').2;rw[z54,mem_filter];refine ⟨hbA,U,Finset.subset_erase.mpr ⟨hUA,hbU⟩,?_,?_⟩
   · simp[key,card_insert_of_notMem hbU]
   · simp[key,sum_insert hbU];ring
  have hcap:=z56 hA ha P_a hav;have hbb:∀ p∈P_a,
   ((pairs.filter fun x=>key x=p).card:ℝ)≤(#(z54 A p.1 p.2):ℝ):=by
   intro p hp
   have hinj:Set.InjOn Prod.snd ((pairs.filter fun x=>key x=p):Set (Finset (ZMod M)×ZMod M)):=by
    intro ⟨S1,b1⟩ h1 ⟨S2,b2⟩ h2 hbeq;dsimp only at hbeq;subst hbeq;rw[Finset.mem_coe,mem_filter] at h1 h2
    have hbd:b1∈A∧S1.erase b1⊆A.erase b1:=by
     rcases mem_biUnion.mp h1.1 with ⟨U,hU,hb⟩;rcases mem_image.mp hb with ⟨b',hb',heq⟩
     have:=(Prod.mk.inj heq).2;subst this
     have:=(Prod.mk.inj heq).1;subst this
     exact ⟨Finset.mem_of_mem_erase (mem_sdiff.mp hb').1,
      fun x hx=>mem_erase.mpr ⟨Finset.ne_of_mem_erase hx,
       Finset.insert_subset (Finset.mem_of_mem_erase (mem_sdiff.mp hb').1)
        (fun y hy=>Finset.mem_of_mem_erase (mem_powerset.mp hU hy))
        (Finset.mem_of_mem_erase hx)⟩⟩
    have hbe:S2.erase b1⊆A.erase b1:=by
     rcases mem_biUnion.mp h2.1 with ⟨U,hU,hb⟩;rcases mem_image.mp hb with ⟨b',hb',heq⟩
     have:=(Prod.mk.inj heq).2;subst this
     have:=(Prod.mk.inj heq).1;subst this
     exact fun x hx=>mem_erase.mpr ⟨Finset.ne_of_mem_erase hx,
      Finset.insert_subset (Finset.mem_of_mem_erase (mem_sdiff.mp hb').1)
       (fun y hy=>Finset.mem_of_mem_erase (mem_powerset.mp hU hy))
       (Finset.mem_of_mem_erase hx)⟩
    have hbf:b1∈S1:=by
     rcases mem_biUnion.mp h1.1 with ⟨U,_,hb⟩;rcases mem_image.mp hb with ⟨b',_,heq⟩;rw[← (Prod.mk.inj heq).1,← (Prod.mk.inj heq).2];exact Finset.mem_insert_self _ _
    have hbg:b1∈S2:=by
     rcases mem_biUnion.mp h2.1 with ⟨U,_,hb⟩;rcases mem_image.mp hb with ⟨b',_,heq⟩;rw[← (Prod.mk.inj heq).1,← (Prod.mk.inj heq).2];exact Finset.mem_insert_self _ _
    have hk:=h1.2.trans h2.2.symm
    have hc1:#(S1.erase b1)+2=(key (S1,b1)).2:=by
     have:=card_erase_of_mem hbf
     have:=card_pos.mpr ⟨b1,hbf⟩;dsimp only[key];omega
    have hc2:#(S2.erase b1)+2=(key (S1,b1)).2:=by
     have:=card_erase_of_mem hbg
     have:=card_pos.mpr ⟨b1,hbg⟩
     have:=(Prod.mk.inj hk).2;dsimp only[key] at*;omega
    have hs1:2*b1+ ∑ x∈S1.erase b1,x=(key (S1,b1)).1:=by
     have:=Finset.add_sum_erase S1 id hbf
     change b1+ ∑ x∈S1.erase b1,x= ∑ x∈S1,x at this;dsimp only[key];linear_combination this
    have hs2:2*b1+ ∑ x∈S2.erase b1,x=(key (S1,b1)).1:=by
     have hbl:=Finset.add_sum_erase S2 id hbg;change b1+ ∑ x∈S2.erase b1,x= ∑ x∈S2,x at hbl;have hbm: ∑ y∈S1,y+b1= ∑ y∈S2,y+b1:=(Prod.mk.inj hk).1;dsimp only[key]
     linear_combination hbl - hbm
    have hbn:=z55 hA hbd.1 hbd.2 hbe hc1 hc2 hs1 hs2
    have hat:S1=S2:=by rw[← insert_erase hbf,hbn,insert_erase hbg]
    exact Prod.ext hat rfl
   have hbo:(pairs.filter fun x=>key x=p).image Prod.snd⊆z54 A p.1 p.2:=by
    intro b hb;rcases mem_image.mp hb with ⟨⟨S,b' ⟩,hx,rfl⟩;rw[mem_filter] at hx;rcases hx with ⟨hx1,hxp⟩;have hx2:=hxp.symm;rcases mem_biUnion.mp hx1 with ⟨U,hU,hmem⟩;rcases mem_image.mp hmem with ⟨b'',hb'',heq⟩
    have:=(Prod.mk.inj heq).2;subst this
    have:=(Prod.mk.inj heq).1;subst this
    have hbA:b'' ∈A:=Finset.mem_of_mem_erase (mem_sdiff.mp hb'').1;have hUA:U⊆A:=fun y hy=>Finset.mem_of_mem_erase (mem_powerset.mp hU hy);have hbU:b'' ∉U:=(mem_sdiff.mp hb'').2;rw[hx2,z54,mem_filter];exact ⟨hbA,U,Finset.subset_erase.mpr ⟨hUA,hbU⟩,
     by simp[key,card_insert_of_notMem hbU],
     by simp[key,sum_insert hbU];ring⟩
   have hle:=card_le_card hbo;rw[card_image_of_injOn hinj] at hle;exact_mod_cast hle
  calc ∑ x∈pairs,(if ¬ z53 A a (key x).1 (key x).2 then
          (1:ℝ) / (#(z54 A (key x).1 (key x).2):ℝ) else 0)
      = ∑ x∈pairs.filter (fun x=>¬ z53 A a (key x).1 (key x).2),
          (1:ℝ) / (#(z54 A (key x).1 (key x).2):ℝ):=(sum_filter _ _).symm
    _ = ∑ p∈P_a,∑ x∈(pairs.filter fun x=>¬ z53 A a (key x).1 (key x).2).filter (fun x=>key x=p),
          (1:ℝ) / (#(z54 A p.1 p.2):ℝ):=by
        rw[← Finset.sum_fiberwise_of_maps_to (fun x hx=>Finset.mem_image_of_mem key hx)]
        refine sum_congr rfl fun p _ => sum_congr rfl fun x hx=>by
          rw[(mem_filter.mp hx).2]
    _≤ ∑ p∈P_a,(1:ℝ):=by
        refine sum_le_sum fun p hp=>?_;rw[sum_const,nsmul_eq_mul]
        have hpos:(0:ℝ)<(#(z54 A p.1 p.2):ℝ):=by
          exact_mod_cast card_pos.mpr (hav p hp).1
        have hbo:(pairs.filter fun x=>¬ z53 A a (key x).1 (key x).2).filter (fun x=>key x=p)⊆
            pairs.filter (fun x=>key x=p):=
          Finset.filter_subset_filter _ (filter_subset _ _)
        have hcl:(((pairs.filter fun x=>¬ z53 A a (key x).1 (key x).2).filter (fun x=>key x=p)).card:ℝ)≤
            (#(z54 A p.1 p.2):ℝ):=
          le_trans (by exact_mod_cast card_le_card hbo) (hbb p hp)
        rw[mul_one_div,div_le_one hpos];exact hcl
    _ = (#P_a:ℝ):=by simp
    _≤((M - 2^(n - 1):ℕ):ℝ):=by exact_mod_cast hcap
 have hbt: ∑ S∈cuts,∑ b∈S,∑ a∈A\S,
  (if z58 A S b a=false∧¬ z53 A b (∑ x∈A\S,x+a) (#(A\S)+1) then
   (1:ℝ) / (#(z54 A (∑ x∈A\S,x+a) (#(A\S)+1)):ℝ) else 0)=
  ∑ S∈cuts,∑ b∈S,∑ a∈A\S,
  (if z58 A S b a=false∧¬ z53 A a (∑ x∈S,x+b) (#S+1) then
   (1:ℝ) / (#(z54 A (∑ x∈S,x+b) (#S+1)):ℝ) else 0):=by
  refine sum_bij (fun S _ => A\S)
   (fun S hS=>by
    have d:=mem_powerset.mp (mem_filter.mp hS).1;have s:=(mem_filter.mp hS).2.1;have t:=(mem_filter.mp hS).2.2;refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_,?_⟩
    · by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at hemp;exact t (Finset.Subset.antisymm d hemp)
    · intro he;rcases s with ⟨x,hx⟩;exact (mem_sdiff.mp (he ▸ d hx)).2 hx)
   (fun S1 hS1 S2 hS2 h=>by
    have h1:=Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hS1).1);have h2:=Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hS2).1);rw[← h1,h,h2])
   (fun S hS=>by
    have d:=mem_powerset.mp (mem_filter.mp hS).1;refine ⟨A\S,?_,Finset.sdiff_sdiff_eq_self d⟩;have s:=(mem_filter.mp hS).2.1;have t:=(mem_filter.mp hS).2.2;refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_,?_⟩
    · by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at hemp;exact t (Finset.Subset.antisymm d hemp)
    · intro he;rcases s with ⟨x,hx⟩;exact (mem_sdiff.mp (he ▸ d hx)).2 hx)
   (fun S hS=>by
    have d:=mem_powerset.mp (mem_filter.mp hS).1;rw[Finset.sdiff_sdiff_eq_self d,sum_comm];refine sum_congr rfl fun a ha=>sum_congr rfl fun b hb=>?_;have ⟨_,_,hsym⟩:=z59 hA d hb ha
    have hbu:(z58 A S b a=false)↔(z58 A (A\S) a b=false):=by
     simpa only[Bool.eq_false_iff,ne_eq] using hsym.not
    simp only[hbu])
 have hG2_tot: ∑ S∈cuts,∑ b∈S,∑ a∈A\S,
  (if z58 A S b a=true then (0:ℝ) else Lcut S b a)≤
  (n:ℝ)^2*((M - 2^(n - 1):ℕ):ℝ):=by
  have hpt:∀ S∈cuts,∀ b∈S,∀ a∈A\S,
   (if z58 A S b a=true then (0:ℝ) else Lcut S b a)≤
   ((n:ℝ) / 2)*
    ((if z58 A S b a=false∧¬ z53 A a (∑ x∈S,x+b) (#S+1) then
     (1:ℝ) / (#(z54 A (∑ x∈S,x+b) (#S+1)):ℝ) else 0)+
     (if z58 A S b a=false∧¬ z53 A b (∑ x∈A\S,x+a) (#(A\S)+1) then
      (1:ℝ) / (#(z54 A (∑ x∈A\S,x+a) (#(A\S)+1)):ℝ) else 0)):=by
   intro S hS b hb a ha;have d:=mem_powerset.mp (mem_filter.mp hS).1;cases hadj:z58 A S b a
   · simp only[Bool.false_eq_true,ite_false,true_and];have ⟨hg1,hcomp,_⟩:=z59 hA d hb ha
     have hbw:#(z54 A (∑ x∈S,x+b) (#S+1))=1+db S b:=by
      rw[hg1,card_insert_of_notMem (fun hm=>
       (mem_sdiff.mp (mem_filter.mp hm).1).2 hb)];dsimp only[db];omega
     have ⟨hg1',_,_⟩:=z59 hA sdiff_subset ha
      (a:=b) (by rwa [Finset.sdiff_sdiff_eq_self d])
     have hbx:#(z54 A (∑ x∈A\S,x+a) (#(A\S)+1))=1+da S a:=by
      rw[hg1',card_insert_of_notMem (fun hm=>
       (mem_sdiff.mp (mem_filter.mp hm).1).2 ha)]
      have hby:((A\(A\S)).filter fun x=>z58 A (A\S) a x=true).card=da S a:=by
       rw[Finset.sdiff_sdiff_eq_self d];dsimp only[da];congr 1;ext x;simp only[mem_filter];refine and_congr_right fun hx=>?_;have ⟨_,_,hsy⟩:=z59 hA d hx ha;exact hsy.symm
      rw[hby];omega
     have hL1:Lcut S b a≤((n:ℝ) / 2)*((1:ℝ) / (#(z54 A (∑ x∈S,x+b) (#S+1)):ℝ)):=by
      rw[hbw];dsimp only[Lcut]
      have hle:(1+(db S b:ℝ))≤1+((max (db S b) (da S a):ℕ):ℝ):=by
       have:(db S b:ℝ)≤((max (db S b) (da S a):ℕ):ℝ):=by exact_mod_cast le_max_left _ _
       linarith
      have hp1:0<1+(db S b:ℝ):=add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _);rw[div_mul_div_comm,mul_one,Nat.cast_add,Nat.cast_one]
      exact div_le_div_of_nonneg_left o.le (mul_pos (by norm_num) hp1)
       (mul_le_mul_of_nonneg_left hle (by norm_num))
     have hL2:Lcut S b a≤((n:ℝ) / 2)*((1:ℝ) / (#(z54 A (∑ x∈A\S,x+a) (#(A\S)+1)):ℝ)):=by
      rw[hbx];dsimp only[Lcut]
      have hle:(1+(da S a:ℝ))≤1+((max (db S b) (da S a):ℕ):ℝ):=by
       have:(da S a:ℝ)≤((max (db S b) (da S a):ℕ):ℝ):=by exact_mod_cast le_max_right _ _
       linarith
      have hp1:0<1+(da S a:ℝ):=add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _);rw[div_mul_div_comm,mul_one,Nat.cast_add,Nat.cast_one]
      exact div_le_div_of_nonneg_left o.le (mul_pos (by norm_num) hp1)
       (mul_le_mul_of_nonneg_left hle (by norm_num))
     rcases hcomp hadj with hna | hnb
     · simp only[hna,not_false_eq_true,ite_true]
       have hnn:0≤(if ¬ z53 A b (∑ x∈A\S,x+a) (#(A\S)+1) then
        (1:ℝ) / (#(z54 A (∑ x∈A\S,x+a) (#(A\S)+1)):ℝ) else 0):=by
        split_ifs
        · exact le_rfl
        · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
       have hmn:=mul_nonneg (div_nonneg o.le (by norm_num:(0:ℝ)≤2)) hnn
       linarith
     · simp only[hnb,not_false_eq_true,ite_true]
       have hnn:0≤(if ¬ z53 A a (∑ x∈S,x+b) (#S+1) then
        (1:ℝ) / (#(z54 A (∑ x∈S,x+b) (#S+1)):ℝ) else 0):=by
        split_ifs
        · exact le_rfl
        · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
       have hmn:=mul_nonneg (div_nonneg o.le (by norm_num:(0:ℝ)≤2)) hnn
       linarith
   · simp
  calc ∑ S∈cuts,∑ b∈S,∑ a∈A\S,(if z58 A S b a=true then (0:ℝ) else Lcut S b a)
      ≤ ∑ S∈cuts,∑ b∈S,∑ a∈A\S,((n:ℝ) / 2)*
          ((if z58 A S b a=false∧¬ z53 A a (∑ x∈S,x+b) (#S+1) then
              (1:ℝ) / (#(z54 A (∑ x∈S,x+b) (#S+1)):ℝ) else 0)+
           (if z58 A S b a=false∧¬ z53 A b (∑ x∈A\S,x+a) (#(A\S)+1) then
              (1:ℝ) / (#(z54 A (∑ x∈A\S,x+a) (#(A\S)+1)):ℝ) else 0)):=
        sum_le_sum fun S hS=>sum_le_sum fun b hb=>
          sum_le_sum fun a ha=>hpt S hS b hb a ha
    _ = ((n:ℝ) / 2)*((∑ S∈cuts,∑ b∈S,∑ a∈A\S,
            if z58 A S b a=false∧¬ z53 A a (∑ x∈S,x+b) (#S+1) then
              (1:ℝ) / (#(z54 A (∑ x∈S,x+b) (#S+1)):ℝ) else 0)+
          (∑ S∈cuts,∑ b∈S,∑ a∈A\S,
            if z58 A S b a=false∧¬ z53 A b (∑ x∈A\S,x+a) (#(A\S)+1) then
              (1:ℝ) / (#(z54 A (∑ x∈A\S,x+a) (#(A\S)+1)):ℝ) else 0)):=by
        simp only[← mul_sum,sum_add_distrib]
    _ = (n:ℝ)*(∑ S∈cuts,∑ b∈S,∑ a∈A\S,
            if z58 A S b a=false∧¬ z53 A a (∑ x∈S,x+b) (#S+1) then
              (1:ℝ) / (#(z54 A (∑ x∈S,x+b) (#S+1)):ℝ) else 0):=by
        rw[hbt,← two_mul,← mul_assoc,div_mul_cancel₀ _ (by norm_num:(2:ℝ)≠0)]
    _≤(n:ℝ)*((n:ℝ)*((M - 2^(n - 1):ℕ):ℝ)):=
        mul_le_mul_of_nonneg_left han o.le
    _ = (n:ℝ)^2*((M - 2^(n - 1):ℕ):ℝ):=by rw[← mul_assoc,sq]
 have hR_sum: ∑ S∈cuts,∑ b∈S,∑ a∈A\S,(if z58 A S b a=true then (1:ℝ) else 0)≤
  (67 / 256:ℝ)*Wtot:=by
  rw[l];exact (div_le_iff₀ m).mp hR
 have hce:2^(n - 1)≤ M:=z2 hA;have hcf:(n:ℝ)^2*((M - 2^(n - 1):ℕ):ℝ) / Wtot=
  (2*(n:ℝ)) / ((n:ℝ) - 1)*(2*(M:ℝ) / (2:ℝ)^n - 1):=by
  have hcg:((M - 2^(n - 1):ℕ):ℝ)=(M:ℝ) - (2:ℝ)^(n - 1):=by
   rw[Nat.cast_sub hce];push_cast;rfl
  have hpow:(2:ℝ)^n=2*(2:ℝ)^(n - 1):=by
   conv_lhs=>rw[show n=(n - 1)+1 by omega,pow_succ,mul_comm]
  have hci:(2:ℝ)^(n - 1)=2*(2:ℝ)^(n - 2):=by
   conv_lhs=>rw[show n - 1=(n - 2)+1 by omega,pow_succ,mul_comm]
  have hn1:(n:ℝ) - 1≠0:=by
   have:(100:ℝ)≤(n:ℝ):=by exact_mod_cast hn
   linarith
  rw[hcg];dsimp only[Wtot];rw[hpow,hci];field_simp
 have hcj:461 / 100 - 57 / 10*(((n:ℝ) - 2) / (n:ℝ)^2)≤
  (2*(n:ℝ)) / ((n:ℝ) - 1)*(2*(M:ℝ) / (2:ℝ)^n - 1)+968 / 100*(67 / 256):=by
  rw[← hcf];have hLHS: ∑ i∈cuts,(461 / 100*((#i:ℝ)*(#(A\i):ℝ)) -
   57 / 10*(((#(A\i):ℝ) - (#i:ℝ)) / (n:ℝ))^2*((#i:ℝ)*(#(A\i):ℝ)))=
   (461 / 100 - 57 / 10*(((n:ℝ) - 2) / (n:ℝ)^2))*Wtot:=by
   rw[sum_sub_distrib,← mul_sum,haa];have h2: ∑ i∈cuts,57 / 10*(((#(A\i):ℝ) - (#i:ℝ)) / (n:ℝ))^2*((#i:ℝ)*(#(A\i):ℝ))=
    57 / 10* ∑ i∈cuts,(((#(A\i):ℝ) - (#i:ℝ)) / (n:ℝ))^2*((#i:ℝ)*(#(A\i):ℝ)):=by
    rw[mul_sum];exact sum_congr rfl fun _ _ => by ring
   rw[h2,haf,← mul_assoc (57 / 10:ℝ),← sub_mul]
  have hRHS: ∑ i∈cuts,∑ b∈i,∑ a∈A\i,
   ((if z58 A i b a=true then (0:ℝ) else Lcut i b a)+
    968 / 100*(if z58 A i b a=true then (1:ℝ) else 0))≤
   (n:ℝ)^2*((M - 2^(n - 1):ℕ):ℝ)+968 / 100*((67 / 256)*Wtot):=by
   have heq: ∑ i∈cuts,∑ b∈i,∑ a∈A\i,
    ((if z58 A i b a=true then (0:ℝ) else Lcut i b a)+
     968 / 100*(if z58 A i b a=true then (1:ℝ) else 0))=
    (∑ i∈cuts,∑ b∈i,∑ a∈A\i,if z58 A i b a=true then (0:ℝ) else Lcut i b a)+
    968 / 100*(∑ i∈cuts,∑ b∈i,∑ a∈A\i,if z58 A i b a=true then (1:ℝ) else 0):=by
    simp_rw[sum_add_distrib,← mul_sum]
   rw[heq];linarith
  have hco:(461 / 100 - 57 / 10*(((n:ℝ) - 2) / (n:ℝ)^2))*Wtot≤
   (n:ℝ)^2*((M - 2^(n - 1):ℕ):ℝ)+968 / 100*((67 / 256)*Wtot):=
   hLHS.symm.trans_le (hz.trans hRHS)
  have hcq:=div_le_div_of_nonneg_right hco m.le;rw[mul_div_cancel_right₀ _ m.ne',add_div,
   show (968 / 100*((67 / 256)*Wtot)) / Wtot=968 / 100*(67 / 256) by field_simp] at hcq
  exact hcq
 exact z57 hn hM le_rfl hcj

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1.H3 :=
by intro M _ A hn hM hA hR; exact large_n_contradiction hn hM hA hR
