import OMAReductions.R_Arxiv_2607_08366_min_modulus_R3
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
lemma z4 {N:ℕ} {A:Finset (ZMod N)} (hA:IsValidMod A)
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
lemma z5 {N:ℕ} (hN:0< N) {A:Finset (ZMod N)} (hA:IsValidMod A)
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
lemma z6 {m:ℕ} (hm:0< m) (u:(ZMod m)ˣ) :
 ∃ U:(ZMod (2*m))ˣ,
  ZMod.castHom (⟨2,by ring⟩:m∣2*m) (ZMod m) (U:ZMod (2*m))=(u:ZMod m):=by
 have:NeZero m:=⟨by omega⟩
 have a:Nat.Coprime (u:ZMod m).val m:=by
  have:=ZMod.val_coe_unit_coprime u
  simpa using this
 by_cases f:Nat.Coprime (u:ZMod m).val 2
 · have b:Nat.Coprime (u:ZMod m).val (2*m):=f.mul_right a;refine ⟨ZMod.unitOfCoprime (u:ZMod m).val b,?_⟩;simp[ZMod.unitOfCoprime]
 · have c:2∣(u:ZMod m).val:=
    Classical.not_not.mp ((Nat.prime_two.coprime_iff_not_dvd.not).mp (by rwa [Nat.coprime_comm] at f))
   have d:¬ 2∣m:=fun h2m=>
    Nat.not_coprime_of_dvd_of_dvd (by omega) c h2m a
   have e:Nat.Coprime ((u:ZMod m).val+m) 2:=by
    rw[Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd];intro hd;exact d ((Nat.dvd_add_right c).mp hd)
   have b:Nat.Coprime ((u:ZMod m).val+m) (2*m):=
    e.mul_right (by simpa[Nat.coprime_add_self_left] using a)
   refine ⟨ZMod.unitOfCoprime ((u:ZMod m).val+m) b,?_⟩
   change ZMod.castHom (⟨2,by ring⟩:m∣2*m) (ZMod m) ((((u:ZMod m).val+m:ℕ):ZMod (2*m)))=_;rw[map_natCast,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero]
lemma z7 {m:ℕ} (hm:0< m) (u v:ZMod (2*m)) :
 ZMod.castHom (⟨2,by ring⟩:m∣2*m) (ZMod m) u=
 ZMod.castHom (⟨2,by ring⟩:m∣2*m) (ZMod m) v↔
  u=v∨u=v+(m:ZMod (2*m)):=by
 have:NeZero m:=⟨by omega⟩
 have:NeZero (2*m):=⟨by omega⟩
 let π:ZMod (2*m)→+*ZMod m:=ZMod.castHom (⟨2,by ring⟩:m∣2*m) (ZMod m)
 constructor
 · intro c
   have h0:π (u - v)=0:=by rw[map_sub,c,sub_self]
   have a:m∣(u - v).val:=by
    have hz:(((u - v).val:ℕ):ZMod m)=0:=by
     have:π (((u - v).val:ℕ):ZMod (2*m))=0:=by simpa[ZMod.natCast_zmod_val] using h0
     simpa[π] using this
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
   have hlt:(u - v).val<2*m:=ZMod.val_lt (u - v);rcases a with ⟨k,hk⟩;rcases k with _ | _ | k
   · left;exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega))
   · right
     have b:u - v=(m:ZMod (2*m)):=by
      have hv:=ZMod.natCast_zmod_val (u - v)
      rw[hk,show m*(0+1)=m by ring] at hv;exact hv.symm
     exact eq_add_of_sub_eq' b
   · nlinarith
 · rintro (rfl | rfl)
   · rfl
   · simp[map_add]
lemma z8 (m:ℕ):(2:ZMod (2*m))*(m:ZMod (2*m))=0:=by
 have h:((2*m:ℕ):ZMod (2*m))=0:=ZMod.natCast_self (2*m);rw[Nat.cast_mul,Nat.cast_ofNat] at h;exact h
lemma z9 (t:ℕ): ∑ k∈Finset.range t,2^k=2^t - 1:=by
 induction t with
 | zero=>simp
 | succ t iht=>
  rw[sum_range_succ,iht]
  have:1≤2^t:=Nat.one_le_two_pow
  rw[pow_succ];omega
lemma za {m:ℕ} (hm:0< m) {A:Finset (ZMod (2*m))} (hA:IsValidMod A)
 {a y:ZMod (2*m)} (ha:a∈A) (haM:a+(m:ZMod (2*m))∈A) (hy:y∈A)
 (hc0:ZMod.castHom (⟨2,by ring⟩:m∣2*m) (ZMod m) (2*a - y)=0)
 {x:ZMod (2*m)} (hx:x∈A)
 (hocc:ZMod.castHom (⟨2,by ring⟩:m∣2*m) (ZMod m) (2*x - (2*a - y))∈
  A.image (ZMod.castHom (⟨2,by ring⟩:m∣2*m) (ZMod m))) :
 2*x - (2*a - y)∈A:=by
 classical
 have:NeZero m:=⟨by omega⟩
 have:NeZero (2*m):=⟨by omega⟩
 let π:ZMod (2*m)→+*ZMod m:=ZMod.castHom (⟨2,by ring⟩:m∣2*m) (ZMod m)
 have b:(2:ZMod (2*m))*(m:ZMod (2*m))=0:=z8 m
 have c:(m:ZMod (2*m))+(m:ZMod (2*m))=0:=by simpa[two_mul] using b
 have d:(m:ZMod (2*m))≠0:=by
  intro h
  have:=Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m (2*m)).mp h)
  omega
 by_contra hmiss
 rcases mem_image.mp hocc with ⟨z,hzA,hπz⟩
 have e:z=2*x - (2*a - y)+(m:ZMod (2*m)):=by
  rcases (z7 hm z (2*x - (2*a - y))).mp hπz with h1 | h2
  · exact absurd (h1 ▸ hzA) hmiss
  · exact h2
 have f:z≠ a:=fun h=>by
  have g:2*x - (2*a - y)=a+(m:ZMod (2*m)):=by
   have h1:a=2*x - (2*a - y)+(m:ZMod (2*m)):=h ▸ e
   linear_combination -h1 - c
  exact hmiss (g.symm ▸ haM)
 have j:z≠ a+(m:ZMod (2*m)):=fun h=>by
  have g:2*x - (2*a - y)=a:=by
   have h1:a+(m:ZMod (2*m))=2*x - (2*a - y)+(m:ZMod (2*m)):=h ▸ e
   linear_combination -h1
  exact hmiss (g.symm ▸ ha)
 have k:a≠ a+(m:ZMod (2*m)):=fun h=>d (by linear_combination -h)
 let S:Finset (ZMod (2*m)):={a,a+(m:ZMod (2*m)),z}
 have l:S⊆A:=by
  intro w hw;simp only[S,mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl <;> assumption
 have n:a∉({a+(m:ZMod (2*m)),z}:Finset (ZMod (2*m))):=by
  simp[k,f.symm]
 have o:a+(m:ZMod (2*m))∉({z}:Finset (ZMod (2*m))):=by
  simp[j.symm]
 have p:#S=3:=by
  simp only[S,card_insert_of_notMem n,card_insert_of_notMem o,card_singleton]
 let mult:ZMod (2*m)→ℕ:=fun w=>(if w=x then 2 else 0)+(if w=y then 1 else 0)
 have q: ∑ w∈A,mult w=#S:=by
  rw[p];simp only[mult,sum_add_distrib,sum_ite_eq'];simp[hx,hy]
 have r: ∑ w∈A,(mult w:ZMod (2*m))*w= ∑ w∈S,w:=by
  simp only[mult,Nat.cast_add,add_mul,sum_add_distrib]
  have s: ∑ w∈A,((if w=x then 2 else 0:ℕ):ZMod (2*m))*w=2*x:=by
   have:(fun w:ZMod (2*m)=>((if w=x then 2 else 0:ℕ):ZMod (2*m))*w)=
    fun w=>if w=x then 2*w else 0:=by ext w;split_ifs <;> simp
   rw[this,sum_ite_eq'];simp[hx]
  have t: ∑ w∈A,((if w=y then 1 else 0:ℕ):ZMod (2*m))*w=y:=by
   have:(fun w:ZMod (2*m)=>((if w=y then 1 else 0:ℕ):ZMod (2*m))*w)=
    fun w=>if w=y then w else 0:=by ext w;split_ifs <;> simp
   rw[this,sum_ite_eq'];simp[hy]
  rw[s,t];change 2*x+y= ∑ w∈insert a (insert (a+(m:ZMod (2*m))) {z}),w;rw[sum_insert n,sum_insert o,sum_singleton,e]
  linear_combination -c
 have u:=z3 hA l mult q r x hx;simp only[mult,ite_true] at u;split_ifs at u <;> omega
def zb (r m:ℕ):Finset (ZMod m):=
 (Finset.range r).image (fun k=>((2^k:ℕ):ZMod m))
def zc (r:ℕ):Finset (ZMod (2*(2^(r - 1) - 1))):=
 let h:=2^(r - 1) - 1
 insert ((h:ℕ):ZMod (2*h))
  ((Finset.range (r - 1)).image (fun k=>((2^(k+1):ℕ):ZMod (2*h))))
lemma zd (i n:ℕ) (hi:1≤ i) (hle:i≤ n) (hhi:n≤2^i - 1) :
 ∃ f:ℕ→ℕ,(∀ k,i≤ k→ f k=0)∧
  (∑ k∈Finset.range i,f k=n)∧
  (∑ k∈Finset.range i,f k*2^k=2^i - 1):=by
 have a:∀ (s:ℕ),s≤2^i - 1 - i→
  ∃ f:ℕ→ℕ,(∀ k,i≤ k→ f k=0)∧
   (∑ k∈Finset.range i,f k=i+s)∧
   (∑ k∈Finset.range i,f k*2^k=2^i - 1):=by
  intro s;induction s with
  | zero=>
   intro _
   refine ⟨fun k=>if k< i then 1 else 0,fun k hk=>by simp;omega,?_,?_⟩
   · calc ∑ k∈Finset.range i,(if k< i then 1 else 0)
         = ∑ _k∈Finset.range i,1:=sum_congr rfl fun k hk=>by simp[mem_range.mp hk]
       _ = i:=by simp
   · calc ∑ k∈Finset.range i,(if k< i then 1 else 0)*2^k
         = ∑ k∈Finset.range i,2^k:=sum_congr rfl fun k hk=>by simp[mem_range.mp hk]
       _ = 2^i - 1:=z9 i
  | succ s ihs=>
   intro hs
   rcases ihs (by omega) with ⟨f,hsupp,hcnt,hsum⟩
   have b:∃ k∈Finset.range i,1≤ k∧1≤ f k:=by
    by_contra hall
    push Not at hall
    have hle_sum: ∑ k∈Finset.range i,f k*2^k≤ ∑ k∈Finset.range i,f k:=by
     refine sum_le_sum fun k hk=>?_;by_cases v:k=0
     · simp[v]
     · have c:f k=0:=by have:=hall k hk (by omega);omega
       simp[c]
    omega
   rcases b with ⟨k,hk,hk1,hfk⟩;have hklt:k< i:=mem_range.mp hk
   let g:ℕ→ℕ:=fun t=>
    if t=k then f t - 1 else if t=k - 1 then f t+2 else f t
   refine ⟨g,?_,?_,?_⟩
   · intro t ht;simp only[g]
     have h1:t≠ k:=by omega
     have h2:t≠ k - 1:=by omega
     simp[h1,h2,hsupp t ht]
   · have d:k - 1∈Finset.range i:=mem_range.mpr (by omega)
     have e:k - 1≠ k:=by omega
     have h:k - 1∈(Finset.range i).erase k:=mem_erase.mpr ⟨e,d⟩;have j :
      ∑ t∈((Finset.range i).erase k).erase (k - 1),g t=
      ∑ t∈((Finset.range i).erase k).erase (k - 1),f t:=by
      refine sum_congr rfl fun t ht=>?_;simp only[mem_erase] at ht;simp[g,ht.1,ht.2.1]
     have l:=(Finset.add_sum_erase (Finset.range i) g hk).symm;have m:=(Finset.add_sum_erase ((Finset.range i).erase k) g h).symm;have o:=(Finset.add_sum_erase (Finset.range i) f hk).symm;have p:=(Finset.add_sum_erase ((Finset.range i).erase k) f h).symm;rw[l,m,j]
     have:g k=f k - 1:=by simp[g]
     have:g (k - 1)=f (k - 1)+2:=by simp[g,e]
     omega
   · have d:k - 1∈Finset.range i:=mem_range.mpr (by omega)
     have e:k - 1≠ k:=by omega
     have h:k - 1∈(Finset.range i).erase k:=mem_erase.mpr ⟨e,d⟩;have j :
      ∑ t∈((Finset.range i).erase k).erase (k - 1),g t*2^t=
      ∑ t∈((Finset.range i).erase k).erase (k - 1),f t*2^t:=by
      refine sum_congr rfl fun t ht=>?_;simp only[mem_erase] at ht;simp[g,ht.1,ht.2.1]
     have l:=(Finset.add_sum_erase (Finset.range i) (fun t=>g t*2^t) hk).symm;have m:=(Finset.add_sum_erase ((Finset.range i).erase k) (fun t=>g t*2^t) h).symm;have o:=(Finset.add_sum_erase (Finset.range i) (fun t=>f t*2^t) hk).symm;have p:=(Finset.add_sum_erase ((Finset.range i).erase k) (fun t=>f t*2^t) h).symm
     have hp:2^k=2*2^(k - 1):=by
      conv_lhs=>rw[show k=(k - 1)+1 by omega,pow_succ]
      ring
     have q:g k=f k - 1:=by simp[g]
     have r:g (k - 1)=f (k - 1)+2:=by simp[g,e]
     have hsub1:(f k - 1)*2^k+2^k=f k*2^k:=by
      rw[← Nat.add_one_mul];congr 1;omega
     have u:(f (k - 1)+2)*2^(k - 1)=f (k - 1)*2^(k - 1)+2^k:=by
      rw[Nat.add_mul,hp]
     rw[l,m,q,r,j,u];omega
 rcases a (n - i) (by omega) with ⟨f,hsupp,hcnt,hsum⟩
 exact ⟨f,hsupp,by omega,hsum⟩
theorem binary_lift {r j:ℕ} (hr:2≤ r) (hj:2^j≤ r)
 {A:Finset (ZMod (2*(2^r - 2^j)))} (hA:IsValidMod A) (hcard:#A=r+1)
 (hnot:¬ Set.InjOn (fun x:ZMod (2*(2^r - 2^j))=>2*x) A)
 (hproj:∃ (u:(ZMod (2^r - 2^j))ˣ) (v:ZMod (2^r - 2^j)),
  (A.image (ZMod.castHom (⟨2,by ring⟩:(2^r - 2^j)∣2*(2^r - 2^j))
   (ZMod (2^r - 2^j)))).image (fun x=>(u:ZMod _)*x+v)=
  zb r (2^r - 2^j)) :
 2^(j+1)≤ r+1∧
  ∃ (U:(ZMod (2*(2^r - 2^j)))ˣ) (V:ZMod (2*(2^r - 2^j))),
   A.image (fun x=>(U:ZMod _)*x+V)=zb (r+1) (2*(2^r - 2^j)):=by
 classical
 have d:j< r:=by
  by_contra hge
  have:2^r≤2^j:=Nat.pow_le_pow_right (by omega) (by omega)
  have:r<2^r:=Nat.lt_two_pow_self
  omega
 let m:=2^r - 2^j
 have g:0< m:=by
  have:2^j<2^r:=Nat.pow_lt_pow_right (by omega) d
  omega
 have:NeZero m:=⟨by omega⟩
 have:NeZero (2*m):=⟨by omega⟩
 let π:ZMod (2*m)→+*ZMod m:=ZMod.castHom (⟨2,by ring⟩:m∣2*m) (ZMod m)
 rcases hproj with ⟨u,v,huv⟩;rcases z6 g u with ⟨U0,hU0⟩
 let V0:ZMod (2*m):=((v.val:ℕ):ZMod (2*m))
 have l:π V0=v:=by simp[π,V0]
 let A1:Finset (ZMod (2*m)):=A.image (fun x=>V0+(U0:ZMod (2*m))*x)
 have o:IsValidMod A1:=z0 U0 V0 hA
 have p:#A1=r+1:=by
  have hb:Function.Injective (fun x:ZMod (2*m)=>V0+(U0:ZMod (2*m))*x):=fun x y h=>by
   have:=add_left_cancel h
   have:=congrArg (fun t=>((U0⁻¹:(ZMod (2*m))ˣ):ZMod (2*m))*t) this
   simpa[← mul_assoc] using this
  rw[card_image_of_injective _ hb,hcard]
 have hπA1:A1.image π=zb r m:=by
  calc A1.image π=A.image (fun x=>π (V0+(U0:ZMod (2*m))*x)):=image_image
    _ = A.image (fun x=>(u:ZMod m)*π x+v):=by
        refine Finset.image_congr fun x _ => by
          rw[map_add,map_mul,l];have hU:π (U0:ZMod (2*m))=(u:ZMod m):=hU0;rw[hU,add_comm]
    _ = (A.image π).image (fun x=>(u:ZMod m)*x+v):=by
        rw[image_image];rfl
    _ = zb r m:=huv
 have hc:¬ Set.InjOn (fun x:ZMod (2*m)=>2*x) A1:=by
  intro hb;apply hnot;intro x hx y hy hxy;have hd:x∈A:=Finset.mem_coe.mp hx;have hy':y∈A:=Finset.mem_coe.mp hy;have hx1:V0+(U0:ZMod (2*m))*x∈A1:=Finset.mem_image_of_mem _ hd;have hy1:V0+(U0:ZMod (2*m))*y∈A1:=Finset.mem_image_of_mem _ hy'
  have hh:2*(V0+(U0:ZMod (2*m))*x)=2*(V0+(U0:ZMod (2*m))*y):=by
   linear_combination (U0:ZMod (2*m))*hxy
  have:=hb hx1 hy1 hh
  have:=add_left_cancel this
  have:=congrArg (fun t=>((U0⁻¹:(ZMod (2*m))ˣ):ZMod (2*m))*t) this
  simpa[← mul_assoc] using this
 rcases z5 (by omega:0<2*m) o hc with
  ⟨M',hNM',_,a,ha,haM,_,_⟩
 have hi:M' =m:=by omega
 subst hi
 have hl:∀ w∈zb r m,(2:ZMod m)*w∈zb r m:=by
  intro w hw;rcases mem_image.mp hw with ⟨k,hk,rfl⟩;rw[mem_range] at hk;by_cases hcf:k+1< r
  · exact mem_image.mpr ⟨k+1,mem_range.mpr hcf,by push_cast;ring⟩
  · have hm:k=r - 1:=by omega
    subst hm;refine mem_image.mpr ⟨j,mem_range.mpr d,?_⟩
    have hn:2*2^(r - 1)=2^r:=by rw[← pow_succ'];congr 1;omega
    have ho:2^r=m+2^j:=by
     have:2^j≤2^r:=Nat.pow_le_pow_right (by omega) d.le
     omega
    have:((2*2^(r - 1):ℕ):ZMod m)=((2^j:ℕ):ZMod m):=by
     rw[hn,ho,Nat.cast_add];simp
    simpa[Nat.cast_mul,Nat.cast_pow] using this.symm
 have hp:(2:ZMod m)*π a∈A1.image π:=by
  rw[hπA1];exact hl (π a) (hπA1 ▸ Finset.mem_image_of_mem π ha)
 rcases mem_image.mp hp with ⟨y,hy,hπy⟩
 let c:ZMod (2*m):=2*a - y
 have hπc:π c=0:=by
  change π (2*a - y)=0;rw[map_sub,map_mul,map_ofNat,hπy,sub_self]
 let A2:Finset (ZMod (2*m)):=A1.image (fun x=>-c+(1:(ZMod (2*m))ˣ)*x)
 have hq:IsValidMod A2:=z0 1 (-c) o
 have hz:#A2=r+1:=by
  have hb:Function.Injective (fun x:ZMod (2*m)=>-c+(1:(ZMod (2*m))ˣ)*x):=
   fun x y h=>by simpa using h
  rw[card_image_of_injective _ hb,p]
 have hπA2:A2.image π=zb r m:=by
  calc A2.image π=A1.image (fun x=>π (-c+(1:(ZMod (2*m))ˣ)*x)):=image_image
    _ = A1.image π:=Finset.image_congr fun x _ => by simp[hπc]
    _ = zb r m:=hπA1
 have haa:∀ x∈A2,2*x∈A2:=by
  intro x hx
  have hd:x+c∈A1:=by
   rcases mem_image.mp hx with ⟨x0,hx0,rfl⟩
   have heq:(-c+(1:(ZMod (2*m))ˣ)*x0)+c=x0:=by
    simp only[Units.val_one,one_mul];ring
   exact heq.symm ▸ hx0
  have hocc:π (2*(x+c) - (2*a - y))∈A1.image π:=by
   rw[hπA1]
   have:π (2*(x+c) - (2*a - y))=2*π x:=by
    change π (2*(x+c) - c)=2*π x;rw[map_sub,map_mul,map_ofNat,map_add,hπc,add_zero,sub_zero]
   rw[this];exact hl (π x) (hπA2 ▸ Finset.mem_image_of_mem π hx)
  have had:=za g o ha haM hy hπc hd hocc;refine mem_image.mpr ⟨2*(x+c) - (2*a - y),had,?_⟩;change -c+1*(2*(x+c) - c)=2*x;ring
 let E:Finset (ZMod (2*m)):=(Finset.range r).image (fun k=>((2^(k+1):ℕ):ZMod (2*m)))
 have hae:E⊆A2:=by
  intro w hw;rcases mem_image.mp hw with ⟨k,hk,rfl⟩
  have haf:((2^k:ℕ):ZMod m)∈A2.image π:=by
   rw[hπA2];exact Finset.mem_image_of_mem _ hk
  rcases mem_image.mp haf with ⟨x,hxA2,hπx⟩
  have hag:(2:ZMod (2*m))*x=((2^(k+1):ℕ):ZMod (2*m)):=by
   have hπeq:π x=π ((2^k:ℕ):ZMod (2*m)):=by rw[hπx,map_natCast]
   have h2m:=z8 m;rcases (z7 g x ((2^k:ℕ):ZMod (2*m))).mp hπeq with rfl | hxM
   · rw[pow_succ',Nat.cast_mul,Nat.cast_ofNat]
   · rw[hxM,mul_add,h2m,add_zero,pow_succ',Nat.cast_mul,Nat.cast_ofNat]
  exact hag ▸ haa x hxA2
 have hai:#E=r:=by
  have hb:Set.InjOn (fun k:ℕ=>((2^(k+1):ℕ):ZMod (2*m))) (Finset.range r):=by
   intro k1 hk1 k2 hk2 heq;rw[Finset.mem_coe,mem_range] at hk1 hk2;by_cases h22:r=2∧j=1
   · have hm2:m=2:=by simp[m,h22.1,h22.2]
     rw[h22.1] at hk1 hk2;rw[hm2] at heq
     interval_cases k1 <;> interval_cases k2 <;> first | rfl | exact absurd heq (by decide)
   · have hak:∀ k< r,2^(k+1)<2*m:=by
      intro k hk
      have h1:2^(k+1)≤2^r:=Nat.pow_le_pow_right (by omega) (by omega)
      have h3:2*r<2^r∨(r=2∧j=0):=by
       by_cases hr2:r=2
       · right;refine ⟨hr2,?_⟩;by_contra hj0
         have hjge:1≤ j:=by omega
         have hjle:2^j≤2:=hr2 ▸ hj
         have hj1:j=1:=by
          by_contra hjne
          have:2^2≤2^j:=Nat.pow_le_pow_right (by omega) (by omega)
          omega
         exact h22 ⟨hr2,hj1⟩
       · left
         have haux:∀ t:ℕ,3≤ t→2*t<2^t:=by
          intro t ht;induction t with
          | zero=>omega
          | succ t iht=>
           by_cases ht3:t=2
           · subst ht3;decide
           · have:=iht (by omega);rw[pow_succ];omega
         exact haux r (by omega)
      rcases h3 with h3 | ⟨hr2,hj0⟩
      · omega
      · subst hr2;subst hj0;simp[m] at*;omega
     have hv1:=ZMod.val_natCast_of_lt (hak k1 hk1);have hv2:=ZMod.val_natCast_of_lt (hak k2 hk2)
     have hpeq:2^(k1+1)=2^(k2+1):=by
      have:=congrArg ZMod.val heq;rw[hv1,hv2] at this;exact this
     have:=Nat.pow_right_injective (by omega:1<2) hpeq
     omega
  rw[card_image_of_injOn hb,card_range]
 have haq:#(A2\E)=1:=by
  rw[Finset.card_sdiff_of_subset hae,hz,hai];omega
 rcases card_eq_one.mp haq with ⟨u₀,hu₀_eq⟩
 have har:A2=insert u₀ E:=by
  ext x
  constructor
  · intro hx
    by_cases hxE:x∈E
    · exact Finset.mem_insert_of_mem hxE
    · have:x∈A2\E:=mem_sdiff.mpr ⟨hx,hxE⟩;rw[hu₀_eq,mem_singleton] at this;exact mem_insert.mpr (Or.inl this)
  · rintro hx
    rcases mem_insert.mp hx with hx0 | hxE
    · rw[hx0]
      have:u₀∈A2\E:=hu₀_eq ▸ Finset.mem_singleton_self u₀
      exact (mem_sdiff.mp this).1
    · exact hae hxE
 have hu₀_not_E:u₀∉E:=by
  have:u₀∈A2\E:=hu₀_eq ▸ Finset.mem_singleton_self u₀
  exact (mem_sdiff.mp this).2
 have has:∃ U1:(ZMod (2*m))ˣ,A2.image (fun x=>(U1:ZMod (2*m))*x)=zb (r+1) (2*m):=by
  by_cases hj0:j=0
  ·
   subst hj0
   have hπE:E.image π=zb r m:=by
    ext w;simp only[E,zb,image_image,mem_image,mem_range]
    constructor
    · rintro ⟨k,hk,rfl⟩
      by_cases hm:k+1< r
      · refine ⟨k+1,hm,?_⟩;simp only[Function.comp_apply];change ((2^(k+1):ℕ):ZMod m)=ZMod.castHom _ (ZMod m) ((2^(k+1):ℕ):ZMod (2*m));exact (map_natCast _ _).symm
      · refine ⟨0,by omega,?_⟩
        have h1:k+1=r:=by omega
        have h2:2^r=m+1:=by
         have:1≤2^r:=Nat.one_le_two_pow
         simp only[m,pow_zero] at*;omega
        simp only[pow_zero,Nat.cast_one,Function.comp_apply,h1];change (1:ZMod m)=ZMod.castHom _ (ZMod m) ((2^r:ℕ):ZMod (2*m));rw[map_natCast,h2,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]
    · rintro ⟨k,hk,rfl⟩
      by_cases hk0:k=0
      · refine ⟨r - 1,by omega,?_⟩
        have h1:r - 1+1=r:=by omega
        have h2:2^r=m+1:=by
         have:1≤2^r:=Nat.one_le_two_pow
         simp only[m,pow_zero] at*;omega
        simp only[Function.comp_apply,h1,hk0,pow_zero,Nat.cast_one];change ZMod.castHom _ (ZMod m) ((2^r:ℕ):ZMod (2*m))=1;rw[map_natCast,h2,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]
      · refine ⟨k - 1,by omega,?_⟩
        have h1:k - 1+1=k:=by omega
        simp only[Function.comp_apply,h1];change ZMod.castHom _ (ZMod m) ((2^k:ℕ):ZMod (2*m))=((2^k:ℕ):ZMod m);exact map_natCast _ _
   have hu₀_pi:π u₀∈E.image π:=by
    rw[hπE,← hπA2];exact Finset.mem_image_of_mem π (har ▸ Finset.mem_insert_self u₀ E)
   rcases mem_image.mp hu₀_pi with ⟨e,heE,hπe⟩
   have hu₀_eq_eM:u₀=e+(m:ZMod (2*m)):=by
    rcases (z7 g u₀ e).mp hπe.symm with h1 | h2
    · exact absurd (h1 ▸ heE) hu₀_not_E
    · exact h2
   rcases mem_image.mp heE with ⟨k,hk,rfl⟩;rw[mem_range] at hk
   have hval_u₀:Nat.Coprime (2^(k+1)+m) (2*m):=by
    have hm_odd:m % 2=1:=by
     have h2r:2∣2^r:=dvd_pow_self 2 (by omega)
     simp only[m,pow_zero]
     have:1≤2^r:=Nat.one_le_two_pow
     omega
    have hau:Nat.Coprime (2^(k+1)+m) 2:=by
     rw[Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd]
     have h2k:2∣2^(k+1):=dvd_pow_self 2 (by omega)
     omega
    have haw:Nat.Coprime (2^(k+1)+m) m:=by
     have h2m:Nat.Coprime 2 m:=by
      rw[Nat.prime_two.coprime_iff_not_dvd];omega
     simpa[Nat.coprime_add_self_left] using h2m.pow_left (k+1)
    exact hau.mul_right haw
   let Uw:(ZMod (2*m))ˣ:=ZMod.unitOfCoprime (2^(k+1)+m) hval_u₀
   have hax:(Uw:ZMod (2*m))=u₀:=by
    rw[hu₀_eq_eM];simp[Uw,ZMod.unitOfCoprime,Nat.cast_add]
   refine ⟨Uw⁻¹,?_⟩
   have hay:(zb (r+1) (2*m)).image (fun t=>(Uw:ZMod (2*m))*t)=A2:=by
    rw[har];ext w;simp only[zb,image_image,mem_image,mem_range,
     mem_insert,E]
    have h2m:=z8 m;have haz:∀ q b:ℕ,1≤ q→
     ((2^(q+b*r):ℕ):ZMod (2*m))=((2^q:ℕ):ZMod (2*m)):=by
     intro q b hq1;induction b with
     | zero=>simp
     | succ b ihb=>
      have h1:2^(q+(b+1)*r)=2^(q+b*r)*2^r:=by
       rw[← pow_add];congr 1;ring
      have h2r:2^r=m+1:=by
       have:1≤2^r:=Nat.one_le_two_pow
       simp only[m,pow_zero] at*;omega
      rw[h1,h2r,mul_add,mul_one,Nat.cast_add]
      have hba:2*m∣2^(q+b*r)*m:=by
       have h2q:2∣2^(q+b*r):=dvd_pow_self 2 (by omega)
       rcases h2q with ⟨u,hu⟩
       exact ⟨u,by rw[hu];ring⟩
      rw[(ZMod.natCast_eq_zero_iff _ _).mpr hba,zero_add,ihb]
    constructor
    · rintro ⟨s,hs,rfl⟩
      simp only[Function.comp_apply];by_cases hs0:s=0
      · left;simp[hs0,hax]
      · right;have hmul:(Uw:ZMod (2*m))*((2^s:ℕ):ZMod (2*m))=
         ((2^(k+1+s):ℕ):ZMod (2*m)):=by
         rw[hax,hu₀_eq_eM,add_mul]
         have hms:(m:ZMod (2*m))*((2^s:ℕ):ZMod (2*m))=0:=by
          have:2∣2^s:=dvd_pow_self 2 hs0
          rcases this with ⟨t,ht⟩;rw[ht,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,
           mul_comm (m:ZMod (2*m)) 2,h2m,zero_mul]
         rw[hms,add_zero];push_cast;ring
        rw[hmul]
        let t:=(k+s) % r
        have ht:t< r:=Nat.mod_lt _ (by omega)
        have hbe:k+1+s=(t+1)+((k+s) / r)*r:=by
         have hmd:(k+s) % r+r*((k+s) / r)=k+s:=Nat.mod_add_div (k+s) r;rw[mul_comm] at hmd;simp only[t];omega
        exact ⟨t,ht,by rw[hbe,haz (t+1) _ (by omega)]⟩
    · rintro (rfl | ⟨t,ht,rfl⟩)
      · exact ⟨0,by omega,by simp[hax]⟩
      · let s:=(t+r - k) % r
        let s':=if s=0 then r else s
        have hbg:s' < r+1:=by
         dsimp only[s'];split_ifs
         · omega
         · have:=Nat.mod_lt (t+r - k) (show 0< r by omega);omega
        have hs'_pos:1≤ s':=by
         dsimp only[s'];split_ifs with h0
         · omega
         · omega
        refine ⟨s',hbg,?_⟩;simp only[Function.comp_apply];rw[hax,hu₀_eq_eM,add_mul]
        have hms:(m:ZMod (2*m))*((2^s':ℕ):ZMod (2*m))=0:=by
         have:2∣2^s':=dvd_pow_self 2 (by omega)
         rcases this with ⟨u,hu⟩;rw[hu,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,
          mul_comm (m:ZMod (2*m)) 2,h2m,zero_mul]
        rw[hms,add_zero];have hbh:((2^(k+1):ℕ):ZMod (2*m))*((2^s':ℕ):ZMod (2*m))=
         ((2^(k+1+s'):ℕ):ZMod (2*m)):=by push_cast;rw[← pow_add]
        rw[hbh]
        have hbe:k+1+s' =(t+1)+((k+s') / r)*r:=by
         have hmod:(k+s') % r=t:=by
          have hbj:(k+(t+r - k))=t+r:=by omega
          dsimp only[s'];split_ifs with hs0
          · rw[Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod];have hs0':(t+r - k) % r=0:=hs0
            have hkt:(k+(t+r - k)) % r=k % r:=by
             rw[Nat.add_mod,hs0',add_zero,Nat.mod_mod]
            rw[hbj,Nat.add_mod_right,Nat.mod_eq_of_lt ht] at hkt;exact hkt.symm
          · have hkt:(k+s) % r=(k+(t+r - k)) % r:=by
             simp only[s,Nat.add_mod,Nat.mod_mod]
            rw[hbj,Nat.add_mod_right,Nat.mod_eq_of_lt ht] at hkt;exact hkt
         have hmd:(k+s') % r+r*((k+s') / r)=k+s':=Nat.mod_add_div (k+s') r;rw[hmod,mul_comm] at hmd;omega
        rw[hbe,haz (t+1) _ (by omega)]
   rw[← hay,image_image];simp
  ·
   have hj1:1≤ j:=by omega
   have hbm:2∣m:=by
    have h1:2∣2^r:=dvd_pow_self 2 (by omega)
    have h2:2∣2^j:=dvd_pow_self 2 (by omega)
    exact Nat.dvd_sub h1 h2
   have hbn:((1:ℕ):ZMod m)∉E.image π:=by
    intro had;rcases mem_image.mp had with ⟨e,heE,hπe⟩;rcases mem_image.mp heE with ⟨k,_,rfl⟩
    have hbo:(((2^(k+1):ℕ):ZMod m) - (1:ZMod m))=0:=by
     have:((2^(k+1):ℕ):ZMod m)=1:=by
      have h':π ((2^(k+1):ℕ):ZMod (2*m))=1:=by simpa using hπe
      rw[show π ((2^(k+1):ℕ):ZMod (2*m))=((2^(k+1):ℕ):ZMod m)
       from map_natCast _ _] at h'
      exact h'
     exact sub_eq_zero.mpr this
    have hdvd:m∣(2^(k+1) - 1):=by
     have:((2^(k+1) - 1:ℕ):ZMod m)=0:=by
      rw[Nat.cast_sub (Nat.one_le_two_pow)];simpa using hbo
     exact (ZMod.natCast_eq_zero_iff _ _).mp this
    have h2d:2∣(2^(k+1) - 1):=dvd_trans hbm hdvd
    have h2k:2∣2^(k+1):=dvd_pow_self 2 (by omega)
    have hpos2:1≤2^(k+1):=Nat.one_le_two_pow;omega
   have hbq:((1:ℕ):ZMod m)∈A2.image π:=by
    rw[hπA2];exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
   rcases mem_image.mp hbq with ⟨w,hwA2,hπw⟩
   have hw_eq_u₀:w=u₀:=by
    rw[har] at hwA2;rcases mem_insert.mp hwA2 with hw0 | hwE
    · exact hw0
    · exact absurd (hπw ▸ Finset.mem_image_of_mem π hwE) hbn
   rw[hw_eq_u₀] at hπw
   have hu₀_cases:u₀=1∨u₀=1+(m:ZMod (2*m)):=by
    have hπeq:π u₀=π (1:ZMod (2*m)):=by simpa[map_one] using hπw
    exact (z7 g u₀ 1).mp hπeq
   have hbr:∃ Uw:(ZMod (2*m))ˣ,(Uw:ZMod (2*m))=u₀:=by
    rcases hu₀_cases with h1 | h2
    · exact ⟨1,by rw[Units.val_one,h1]⟩
    · have hcop:Nat.Coprime (1+m) (2*m):=by
       have hau:Nat.Coprime (1+m) 2:=by
        rw[Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd];omega
       have haw:Nat.Coprime (1+m) m:=by
        simp[Nat.coprime_add_self_left]
       exact hau.mul_right haw
      refine ⟨ZMod.unitOfCoprime (1+m) hcop,?_⟩;simp[ZMod.unitOfCoprime,h2,Nat.cast_add]
   rcases hbr with ⟨Uw,hUw⟩;have h2m:=z8 m;refine ⟨Uw⁻¹,?_⟩
   have hay:(zb (r+1) (2*m)).image (fun t=>(Uw:ZMod (2*m))*t)=A2:=by
    rw[har];ext z;simp only[zb,image_image,mem_image,mem_range,
     mem_insert,E]
    constructor
    · rintro ⟨s,hs,rfl⟩
      simp only[Function.comp_apply];by_cases hs0:s=0
      · left;rw[hs0,pow_zero,Nat.cast_one,mul_one,hUw]
      · right
        refine ⟨s - 1,by omega,?_⟩;rw[hUw]
        have hn:2^(s - 1+1)=2^s:=by congr 1;omega
        rw[hn];rcases hu₀_cases with h1 | h2
        · rw[h1,one_mul]
        · rw[h2,add_mul,one_mul]
          have:2∣2^s:=dvd_pow_self 2 hs0
          rcases this with ⟨t,ht⟩;rw[ht,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,
           mul_comm (m:ZMod (2*m)) 2,h2m,zero_mul,add_zero]
    · rintro (rfl | ⟨t,ht,rfl⟩)
      · exact ⟨0,by omega,by simp only[Function.comp_apply,pow_zero,Nat.cast_one,mul_one,hUw]⟩
      · refine ⟨t+1,by omega,?_⟩
        simp only[Function.comp_apply];rw[hUw];rcases hu₀_cases with h1 | h2
        · rw[h1,one_mul]
        · rw[h2,add_mul,one_mul]
          have:2∣2^(t+1):=dvd_pow_self 2 (by omega)
          rcases this with ⟨u,hu⟩;rw[hu,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,
           mul_comm (m:ZMod (2*m)) 2,h2m,zero_mul,add_zero]
   rw[← hay,image_image];simp
 rcases has with ⟨U1,hU1⟩
 have hbt:IsValidMod (zb (r+1) (2*m)):=by
  have hv:=z0 U1 0 hq;simpa[hU1] using hv
 have hbu:2^(j+1)≤ r+1:=by
  by_contra hgt
  push Not at hgt
  let n:=r+1
  let i:=j+1
  have hbv:i< n:=by omega
  have hbw:1≤ i:=by omega
  have hbx:n≤2^i - 1:=by
   have:n<2^i:=hgt;omega
  rcases zd i n hbw hbv.le hbx with ⟨f,hsupp,hcnt,hsum⟩
  have hby:#(zb n (2*m))=n:=by
   have hb:Function.Injective (fun x:ZMod (2*m)=>(U1:ZMod (2*m))*x):=fun x y h=>by
    have:=congrArg (fun t=>((U1⁻¹:(ZMod (2*m))ˣ):ZMod (2*m))*t) h
    simpa[← mul_assoc] using this
   rw[← hU1,card_image_of_injective _ hb,hz]
  have hbz:Set.InjOn (fun k:ℕ=>((2^k:ℕ):ZMod (2*m))) (Finset.range n):=by
   apply Finset.injOn_of_card_image_eq;rw[card_range];exact hby
  let mult:ZMod (2*m)→ℕ:=fun w=>
   ∑ k∈Finset.range i,if w=((2^k:ℕ):ZMod (2*m)) then f k else 0
  have hmc: ∑ w∈zb n (2*m),mult w=#(zb n (2*m)):=by
   rw[hby]
   calc ∑ w∈zb n (2*m),∑ k∈Finset.range i,
         (if w=((2^k:ℕ):ZMod (2*m)) then f k else 0)
       = ∑ k∈Finset.range i,∑ w∈zb n (2*m),
         (if w=((2^k:ℕ):ZMod (2*m)) then f k else 0):=sum_comm
     _ = ∑ k∈Finset.range i,f k:=by
         refine sum_congr rfl fun k hk=>?_;have had:((2^k:ℕ):ZMod (2*m))∈zb n (2*m):=
           mem_image.mpr ⟨k,mem_range.mpr
             (lt_trans (mem_range.mp hk) hbv),rfl⟩
         rw[Finset.sum_ite_eq',if_pos had]
     _ = n:=hcnt
  have hms: ∑ w∈zb n (2*m),(mult w:ZMod (2*m))*w= ∑ w∈zb n (2*m),w:=by
   have hlhs: ∑ w∈zb n (2*m),(mult w:ZMod (2*m))*w=((2^i - 1:ℕ):ZMod (2*m)):=by
    calc ∑ w∈zb n (2*m),(mult w:ZMod (2*m))*w
        = ∑ w∈zb n (2*m),∑ k∈Finset.range i,
            ((if w=((2^k:ℕ):ZMod (2*m)) then f k else 0:ℕ):ZMod (2*m))*w:=by
          refine sum_congr rfl fun w _ => by
            simp[mult,Nat.cast_sum,sum_mul]
      _ = ∑ k∈Finset.range i,∑ w∈zb n (2*m),
            ((if w=((2^k:ℕ):ZMod (2*m)) then f k else 0:ℕ):ZMod (2*m))*w:=
          sum_comm
      _ = ∑ k∈Finset.range i,((f k*2^k:ℕ):ZMod (2*m)):=by
          refine sum_congr rfl fun k hk=>?_;have had:((2^k:ℕ):ZMod (2*m))∈zb n (2*m):=
            mem_image.mpr ⟨k,mem_range.mpr
              (lt_trans (mem_range.mp hk) hbv),rfl⟩
          have:(fun w:ZMod (2*m)=>
              ((if w=((2^k:ℕ):ZMod (2*m)) then f k else 0:ℕ):ZMod (2*m))*w)=
              fun w=>if w=((2^k:ℕ):ZMod (2*m)) then (f k:ZMod (2*m))*w else 0:=by
            ext w;split_ifs <;> simp
          rw[this,Finset.sum_ite_eq',if_pos had,Nat.cast_mul]
      _ = ((∑ k∈Finset.range i,f k*2^k:ℕ):ZMod (2*m)):=by simp[Nat.cast_sum]
      _ = ((2^i - 1:ℕ):ZMod (2*m)):=by rw[hsum]
   have hrhs: ∑ w∈zb n (2*m),w=((2^n - 1:ℕ):ZMod (2*m)):=by
    rw[zb,sum_image hbz,← Nat.cast_sum,z9 n]
   rw[hlhs,hrhs]
   have hbo:2^n - 1=2*m+(2^i - 1):=by
    have h1:1≤2^i:=Nat.one_le_two_pow
    have h2:2^i≤2^n:=Nat.pow_le_pow_right (by omega) hbv.le
    have h3:2*m=2^n - 2^i:=by simp only[m,n,i,pow_succ];omega
    omega
   rw[hbo,Nat.cast_add];simp
  have hcd:((2^(n - 1):ℕ):ZMod (2*m))∈zb n (2*m):=
   mem_image.mpr ⟨n - 1,mem_range.mpr (by omega),rfl⟩
  have hmult_last:=hbt mult hmc hms ((2^(n - 1):ℕ):ZMod (2*m)) hcd
  have hzero:mult ((2^(n - 1):ℕ):ZMod (2*m))=0:=by
   simp only[mult];refine sum_eq_zero fun k hk=>?_;have hklt:k< i:=mem_range.mp hk
   have hne:((2^(n - 1):ℕ):ZMod (2*m))≠((2^k:ℕ):ZMod (2*m)):=fun heq=>by
    have:=hbz (mem_range.mpr (by omega))
     (mem_range.mpr (by omega)) heq
    omega
   simp only[hne,ite_false]
  omega
 refine ⟨hbu,U1*U0,(U1:ZMod (2*m))*(V0 - c),?_⟩;rw[← hU1];simp only[A2,A1,image_image];refine Finset.image_congr fun x _ => ?_;simp only[Function.comp_apply,Units.val_mul,Units.val_one,one_mul];ring
lemma ze {R:Type*} [CommRing R] [DecidableEq R]
 (s:Finset R) (mult:R→ℕ) (z p:R) (hz:z∈s) (hp:p∈s) (hmz:1≤ mult z) :
 ∑ x∈s,((((if x=z then mult x - 1 else mult x)+(if x=p then 2 else 0):ℕ):R)*x)=
 ∑ x∈s,((mult x:R)*x) - z+2*p:=by
 have h1:∀ x∈s,((if x=z then mult x - 1 else mult x:ℕ):R)*x=
  (mult x:R)*x - (if x=z then z else 0):=fun x _ => by
  by_cases d:x=z
  · subst d;simp only[ite_true];rw[Nat.cast_sub hmz,Nat.cast_one];ring
  · simp[d]
 have h2: ∑ x∈s,((if x=p then 2 else 0:ℕ):R)*x=2*p:=by
  rw[Finset.sum_eq_single p (fun b _ hbp=>by simp[hbp]) (fun h=>absurd hp h)];simp
 have a: ∑ x∈s,(if x=z then z else (0:R))=z:=by
  rw[Finset.sum_eq_single z (fun b _ hbz=>if_neg hbz) (fun h=>absurd hz h)];simp
 have c:∀ x∈s,
  (((if x=z then mult x - 1 else mult x)+(if x=p then 2 else 0):ℕ):R)*x=
  ((if x=z then mult x - 1 else mult x:ℕ):R)*x+
  ((if x=p then 2 else 0:ℕ):R)*x:=fun x _ => by rw[Nat.cast_add,add_mul]
 rw[sum_congr rfl c,sum_add_distrib,sum_congr rfl h1,
  sum_sub_distrib,a,h2]
lemma zf {R:Type*} [CommRing R] [DecidableEq R]
 (s:Finset R) (t:R) (c:ℕ) (ht:t∈s) :
 ∑ x∈s,((if x=t then c else 0:ℕ):R)*x=(c:R)*t:=by
 rw[Finset.sum_eq_single t (fun b _ hbt=>by simp[hbt]) (fun h=>absurd ht h)];simp
lemma z10 {α:Type*} [DecidableEq α]
 (A C:Finset α) (t:α) (c:ℕ) (mC:α→ℕ)
 (ht:t∈A) (hCA:C⊆A) (hsupp:∀ x,mC x >0→ x∈C) :
 ∑ x∈A,((if x=t then c else 0)+mC x)=c+ ∑ x∈C,mC x:=by
 rw[sum_add_distrib]
 have h1: ∑ x∈A,(if x=t then c else 0)=c:=by
  rw[Finset.sum_eq_single t (fun b _ hbt=>if_neg hbt) (fun h=>absurd ht h)];simp
 have h2: ∑ x∈C,mC x= ∑ x∈A,mC x:=
  sum_subset hCA fun x _ hnot=>by
   by_contra hne;exact hnot (hsupp x (Nat.pos_of_ne_zero hne))
 rw[h1,h2]
lemma z11 {R:Type*} [CommRing R] [DecidableEq R]
 (A C:Finset R) (t:R) (c:ℕ) (mC:R→ℕ)
 (ht:t∈A) (hCA:C⊆A) (hsupp:∀ x,mC x >0→ x∈C) :
 ∑ x∈A,((((if x=t then c else 0)+mC x:ℕ):R)*x)=
 (c:R)*t+ ∑ x∈C,(mC x:R)*x:=by
 have a:∀ x∈A,((((if x=t then c else 0)+mC x:ℕ):R)*x)=
  ((if x=t then c else 0:ℕ):R)*x+(mC x:R)*x:=fun x _ => by
  rw[Nat.cast_add,add_mul]
 rw[sum_congr rfl a,sum_add_distrib,zf A t c ht];have h2: ∑ x∈C,(mC x:R)*x= ∑ x∈A,(mC x:R)*x:=
  sum_subset hCA fun x _ hnot=>by
   have h0:mC x=0:=by by_contra hne;exact hnot (hsupp x (Nat.pos_of_ne_zero hne))
   simp[h0]
 rw[h2]
set_option maxHeartbeats 400000 in
theorem even_exception_terminal {r:ℕ} (hr:4≤ r) (heven:r % 2=0)
 {A:Finset (ZMod (2*(2*(2^(r - 1) - 1))))} (hA:IsValidMod A) (hcard:#A=r+1)
 (hnot:¬ Set.InjOn (fun x:ZMod (2*(2*(2^(r - 1) - 1)))=>2*x) A)
 (hproj:∃ (u:(ZMod (2*(2^(r - 1) - 1)))ˣ) (v:ZMod (2*(2^(r - 1) - 1))),
  (A.image (ZMod.castHom (⟨2,by ring⟩:(2*(2^(r - 1) - 1))∣2*(2*(2^(r - 1) - 1)))
   (ZMod (2*(2^(r - 1) - 1))))).image (fun x=>(u:ZMod _)*x+v)=
  zc r):False:=by
 classical
 let h:=2^(r - 1) - 1
 have hh_pos:0< h:=by
  have:2^3≤2^(r - 1):=Nat.pow_le_pow_right (by omega) (by omega)
  omega
 let m:=2*h
 let N:=2*m
 have:NeZero m:=⟨by omega⟩
 have:NeZero N:=⟨by omega⟩
 let π:ZMod N→+*ZMod m:=ZMod.castHom (⟨2,by ring⟩:m∣N) (ZMod m)
 rcases hproj with ⟨u,v,huv⟩
 rcases z6 (by omega:0< m) u with ⟨U0,hU0⟩
 let V0:ZMod N:=((v.val:ℕ):ZMod N)
 have b:π V0=v:=by simp[π,V0]
 let A1:Finset (ZMod N):=A.image (fun x=>V0+(U0:ZMod N)*x)
 have e:IsValidMod A1:=z0 U0 V0 hA
 have l:#A1=r+1:=by
  have n:Function.Injective (fun x:ZMod N=>V0+(U0:ZMod N)*x):=fun x y h=>by
   have:=add_left_cancel h
   have:=congrArg (fun t=>((U0⁻¹:(ZMod N)ˣ):ZMod N)*t) this
   simpa[← mul_assoc] using this
  rw[card_image_of_injective _ n,hcard]
 have hπA1:A1.image π=zc r:=by
  calc A1.image π=A.image (fun x=>π (V0+(U0:ZMod N)*x)):=image_image
    _ = A.image (fun x=>(u:ZMod m)*π x+v):=by
        refine Finset.image_congr fun x _ => by
          rw[map_add,map_mul,b];have hU:π (U0:ZMod N)=(u:ZMod m):=hU0;rw[hU,add_comm]
    _ = (A.image π).image (fun x=>(u:ZMod m)*x+v):=by
        rw[image_image];rfl
    _ = zc r:=huv
 have o:¬ Set.InjOn (fun x:ZMod N=>2*x) A1:=by
  intro n;apply hnot;intro x hx y hy hxy
  have h2:2*(V0+(U0:ZMod N)*x)=2*(V0+(U0:ZMod N)*y):=by
   linear_combination (U0:ZMod N)*hxy
  have:=add_left_cancel (n (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx))
   (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)) h2)
  have:=congrArg (fun t=>((U0⁻¹:(ZMod N)ˣ):ZMod N)*t) this
  simpa[← mul_assoc] using this
 rcases z5 (by omega:0< N) e o with
  ⟨M',hNM',_,a,ha,haM,_,_⟩
 have q:M' =m:=by omega
 subst q;have s:(2:ZMod N)*(m:ZMod N)=0:=z8 m;have hb:∀ x y:ZMod N,π x=π y↔x=y∨x=y+(m:ZMod N):=
  z7 (by omega:0< m)
 have hc:(m:ZMod N)≠0:=by
  intro hz
  have:=Nat.le_of_dvd (by omega:0< m) ((ZMod.natCast_eq_zero_iff m N).mp hz)
  omega
 have hd:∀ k:ℕ,k< r - 1→
  (2:ZMod m)*((2^(k+1):ℕ):ZMod m)=((2^((k+1) % (r - 1)+1):ℕ):ZMod m):=by
  intro k hk;by_cases hcz:k+1< r - 1
  · rw[Nat.mod_eq_of_lt hcz];push_cast;ring
  · have hf:k+1=r - 1:=by omega
    rw[hf,Nat.mod_self,zero_add]
    have hg:2*2^(r - 1)=m+2:=by
     have:1≤2^(r - 1):=Nat.one_le_two_pow
     simp only[m,h];omega
    have:((2*2^(r - 1):ℕ):ZMod m)=((2:ℕ):ZMod m):=by
     rw[hg,Nat.cast_add];simp
    simpa[Nat.cast_mul,Nat.cast_pow,pow_one] using this
 have hπa_mem:π a∈zc r:=hπA1 ▸ Finset.mem_image_of_mem π ha;simp only[zc,mem_insert,mem_image,mem_range] at hπa_mem;rcases hπa_mem with hsplit_h | ⟨k0,hk0,hsplit_k0⟩
 ·
  have hh:a+(a+(m:ZMod N))=0:=by
   have:π a=(h:ZMod m):=hsplit_h
   have hi:a=(h:ZMod N)∨a=(h:ZMod N)+(m:ZMod N):=
    (hb a (h:ZMod N)).mp (by simpa[π] using this)
   have hl:(2:ZMod N)*(h:ZMod N)=(m:ZMod N):=by
    change ((2:ℕ):ZMod N)*(h:ZMod N)=((2*h:ℕ):ZMod N);push_cast;rfl
   rcases hi with rfl | rfl
   · linear_combination hl+s
   · linear_combination hl+2*s
  have ho:∀ k< r - 1,∃ y∈A1,π y=((2^(k+1):ℕ):ZMod m):=fun k hk=>by
   have:((2^(k+1):ℕ):ZMod m)∈A1.image π:=by
    rw[hπA1,zc];exact Finset.mem_insert_of_mem (mem_image.mpr
     ⟨k,mem_range.mpr hk,rfl⟩)
   exact mem_image.mp this
  choose y hyA1 hπy using ho
  have hp:∀ k (hk:k< r - 1),
   (2:ZMod N)*y k hk - y ((k+1) % (r - 1)) (Nat.mod_lt _ (by omega))=0∨
   (2:ZMod N)*y k hk - y ((k+1) % (r - 1)) (Nat.mod_lt _ (by omega))=(m:ZMod N):=by
   intro k hk
   have hpi:π (2*y k hk)=π (y ((k+1) % (r - 1)) (Nat.mod_lt _ (by omega))):=by
    rw[map_mul,map_ofNat,hπy k hk,hπy _ _,hd k hk]
   rcases (hb _ _).mp hpi with he | hm'
   · left;exact sub_eq_zero.mpr he
   · right;exact sub_eq_of_eq_add' (by simpa[add_comm] using hm')
  have h3:r - 1≥3:=by omega
  let d:Fin 3→ ZMod N:=fun i=>
   2*y i.1 (by omega) - y ((i.1+1) % (r - 1)) (Nat.mod_lt _ (by omega))
  have hs:∀ i:Fin 3,d i=0∨d i=(m:ZMod N):=fun i=>hp i.1 (by omega)
  have ht:∃ i j:Fin 3,i≠ j∧d i=d j:=by
   rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2
   · exact ⟨0,1,by decide,h0.trans h1.symm⟩
   · exact ⟨0,1,by decide,h0.trans h1.symm⟩
   · exact ⟨0,2,by decide,h0.trans h2.symm⟩
   · exact ⟨1,2,by decide,h1.trans h2.symm⟩
   · exact ⟨1,2,by decide,h1.trans h2.symm⟩
   · exact ⟨0,2,by decide,h0.trans h2.symm⟩
   · exact ⟨0,1,by decide,h0.trans h1.symm⟩
   · exact ⟨0,1,by decide,h0.trans h1.symm⟩
  rcases ht with ⟨i,j,hij,hdij⟩
  set k1:=i.1;set k2:=j.1
  set s1:=(k1+1) % (r - 1);set s2:=(k2+1) % (r - 1)
  have hu:s1≠ s2:=by
   intro heq
   have:k1=k2:=by
    have hk1_le:k1≤2:=Nat.le_of_lt_succ i.2;have hk2_le:k2≤2:=Nat.le_of_lt_succ j.2
    have h1:k1+1< r - 1:=by
     have:3≤ r - 1:=h3;by_contra hge
     have haa:k1=2:=by omega
     have hr4:r - 1=3:=by omega
     simp only[s1,s2,haa,hr4] at heq
     have:k2=0∨k2=1∨k2=2:=by omega
     rcases this with hk2' | hk2' | hk2' <;> simp[hk2'] at heq <;> omega
    have h2:k2+1< r - 1:=by
     have:3≤ r - 1:=h3;by_contra hge
     have hac:k2=2:=by omega
     have hr4:r - 1=3:=by omega
     simp only[s1,s2,hac,hr4,Nat.mod_eq_of_lt h1] at heq;omega
    simp only[s1,s2,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at heq;omega
   exact hij (Fin.ext this)
  have hπ_distinct:∀ x1 x2:ℕ,x1< r - 1→ x2< r - 1→ x1≠ x2→
   ((2^(x1+1):ℕ):ZMod m)≠((2^(x2+1):ℕ):ZMod m):=by
   intro x1 x2 hx1 hx2 hne heq
   have hlt:∀ x< r - 1,2^(x+1)< m:=fun x hx=>by
    have h1:2^(x+1)≤2^(r - 1):=Nat.pow_le_pow_right (by omega) (by omega)
    have:8≤2^(r - 1):=by
     have:=Nat.pow_le_pow_right (by omega:1≤2) (show 3≤ r - 1 by omega)
     simpa using this
    simp only[m,h];omega
   have hv1:=ZMod.val_natCast_of_lt (hlt x1 hx1);have hv2:=ZMod.val_natCast_of_lt (hlt x2 hx2)
   have hag:2^(x1+1)=2^(x2+1):=by
    have:=congrArg ZMod.val heq;rw[hv1,hv2] at this;exact this
   have:=Nat.pow_right_injective (by omega:1<2) hag
   omega
  have hah:∀ x< r - 1,((2^(x+1):ℕ):ZMod m)≠(h:ZMod m):=by
   intro x _ heq
   have hai:h % 2=1:=by
    have:2∣2^(r - 1):=dvd_pow_self 2 (by omega)
    have:1≤2^(r - 1):=Nat.one_le_two_pow
    simp only[h];omega
   have haj:2∣m:=⟨h,rfl⟩;have hak:(((2^(x+1):ℕ):ZMod m) - (h:ZMod m))=0:=sub_eq_zero.mpr heq;have h2d:2∣((2^(x+1):ℕ):ZMod m).val - (h:ZMod m).val∨True:=Or.inr trivial
   have ham:(2^(x+1)) % m=h % m:=by
    have hv:=congrArg ZMod.val heq;rw[ZMod.val_natCast,ZMod.val_natCast] at hv;exact hv
   have han:(2^(x+1)) % 2=h % 2:=by
    have:=congrArg (· % 2) ham
    simpa[Nat.mod_mod_of_dvd _ haj] using this
   have h2p:(2^(x+1)) % 2=0:=by rw[pow_succ];omega
   omega
  let S:Finset (ZMod N):={a,a+(m:ZMod N),y s1 (Nat.mod_lt _ (by omega)),
   y s2 (Nat.mod_lt _ (by omega))}
  have hSA:S⊆A1:=by
   intro w hw;simp only[S,mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl | rfl
   · exact ha
   · exact haM
   · exact hyA1 _ _
   · exact hyA1 _ _
  have haq:y s1 (Nat.mod_lt _ (by omega))≠ y s2 (Nat.mod_lt _ (by omega)):=fun he=>
   hπ_distinct s1 s2 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hu
    (by rw[← hπy s1 (Nat.mod_lt _ (by omega)),← hπy s2 (Nat.mod_lt _ (by omega)),he])
  have har:∀ x (hx:x< r - 1),a≠ y x hx∧a+(m:ZMod N)≠ y x hx:=fun x hx=>
   ⟨fun he=>hah x hx (by rw[← hπy x hx,← he,hsplit_h]),
    fun he=>hah x hx (by
     rw[← hπy x hx,← he,map_add,show π (m:ZMod N)=0 from by
      change ZMod.castHom _ (ZMod m) ((m:ℕ):ZMod (2*m))=0;rw[map_natCast,ZMod.natCast_self],add_zero,hsplit_h])⟩
  have has:a≠ a+(m:ZMod N):=fun he=>hc (by linear_combination -he)
  have hat:a∉({a+(m:ZMod N),y s1 (Nat.mod_lt _ (by omega)),y s2 (Nat.mod_lt _ (by omega))}:Finset (ZMod N)):=by
   simp[has,(har s1 _).1,(har s2 _).1]
  have hau:a+(m:ZMod N)∉({y s1 (Nat.mod_lt _ (by omega)),y s2 (Nat.mod_lt _ (by omega))}:Finset (ZMod N)):=by
   simp[(har s1 _).2,(har s2 _).2]
  have hav:y s1 (Nat.mod_lt _ (by omega))∉({y s2 (Nat.mod_lt _ (by omega))}:Finset (ZMod N)):=by
   simp[haq]
  have haw:#S=4:=by
   change #(insert a (insert (a+(m:ZMod N)) (insert (y s1 (Nat.mod_lt _ (by omega))) {y s2 (Nat.mod_lt _ (by omega))})))=4;rw[card_insert_of_notMem hat,card_insert_of_notMem hau,card_insert_of_notMem hav,card_singleton]
  let p1:=y k1 (by omega);let p2:=y k2 (by omega)
  let mult:ZMod N→ℕ:=fun w=>(if w=p1 then 2 else 0)+(if w=p2 then 2 else 0)
  have hax:2*p1+2*p2=y s1 (Nat.mod_lt _ (by omega))+y s2 (Nat.mod_lt _ (by omega)):=by
   have h2d:d i+d j=0:=by
    rw[hdij];rcases hs j with hj | hj
    · rw[hj,add_zero]
    · rw[hj,← two_mul,s]
   have:(2*p1 - y s1 (Nat.mod_lt _ (by omega)))+(2*p2 - y s2 (Nat.mod_lt _ (by omega)))=0:=h2d
   linear_combination this
  have hay:p1∈A1:=hyA1 k1 _;have haz:p2∈A1:=hyA1 k2 _
  have hmc: ∑ w∈A1,mult w=#S:=by
   rw[haw];simp only[mult,sum_add_distrib,sum_ite_eq',if_pos hay,if_pos haz]
  have hms: ∑ w∈A1,(mult w:ZMod N)*w= ∑ w∈S,w:=by
   simp only[mult,Nat.cast_add,add_mul,sum_add_distrib]
   have hs1: ∑ w∈A1,((if w=p1 then 2 else 0:ℕ):ZMod N)*w=2*p1:=by
    have:(fun w:ZMod N=>((if w=p1 then 2 else 0:ℕ):ZMod N)*w)=
     fun w=>if w=p1 then 2*w else 0:=by ext w;split_ifs <;> simp
    rw[this,sum_ite_eq',if_pos hay]
   have hs2: ∑ w∈A1,((if w=p2 then 2 else 0:ℕ):ZMod N)*w=2*p2:=by
    have:(fun w:ZMod N=>((if w=p2 then 2 else 0:ℕ):ZMod N)*w)=
     fun w=>if w=p2 then 2*w else 0:=by ext w;split_ifs <;> simp
    rw[this,sum_ite_eq',if_pos haz]
   rw[hs1,hs2,hax]
   change y s1 (Nat.mod_lt _ (by omega))+y s2 (Nat.mod_lt _ (by omega))=
    ∑ w∈insert a (insert (a+(m:ZMod N)) (insert (y s1 (Nat.mod_lt _ (by omega))) {y s2 (Nat.mod_lt _ (by omega))})),w
   rw[sum_insert hat,sum_insert hau,sum_insert hav,sum_singleton]
   linear_combination -hh
  have hbe:=z3 e hSA mult hmc hms p1 hay;simp only[mult,ite_true] at hbe;split_ifs at hbe <;> omega
 ·
  have haj:2∣m:=⟨h,rfl⟩
  have hai:h % 2=1:=by
   have:2∣2^(r - 1):=dvd_pow_self 2 (by omega)
   have:1≤2^(r - 1):=Nat.one_le_two_pow
   simp only[h];omega
  have h_h_mem:(h:ZMod m)∈A1.image π:=by
   rw[hπA1];exact Finset.mem_insert_self _ _
  have hah:∀ k< r - 1,((2^(k+1):ℕ):ZMod m)≠(h:ZMod m):=by
   intro k _ heq
   have ham:(2^(k+1)) % m=h % m:=by
    have hv:=congrArg ZMod.val heq;rw[ZMod.val_natCast,ZMod.val_natCast] at hv;exact hv
   have han:(2^(k+1)) % 2=h % 2:=by
    have:=congrArg (· % 2) ham
    simpa[Nat.mod_mod_of_dvd _ haj] using this
   have h2p:(2^(k+1)) % 2=0:=by rw[pow_succ];omega
   omega
  have hbf:(2:ZMod m)*π a∈A1.image π:=by
   rw[hπA1,zc,← hsplit_k0,hd k0 hk0];exact Finset.mem_insert_of_mem (mem_image.mpr ⟨(k0+1) % (r - 1),
    mem_range.mpr (Nat.mod_lt _ (by omega)),rfl⟩)
  rcases mem_image.mp hbf with ⟨y,hyA1,hπy⟩
  let c:ZMod N:=2*a - y
  have hπc:π c=0:=by
   change π (2*a - y)=0;rw[map_sub,map_mul,map_ofNat,hπy,sub_self]
  let A2:Finset (ZMod N):=A1.image (fun x=>-c+(1:(ZMod N)ˣ)*x)
  have hbg:IsValidMod A2:=z0 1 (-c) e
  have hbh:#A2=r+1:=by
   have n:Function.Injective (fun x:ZMod N=>-c+(1:(ZMod N)ˣ)*x):=
    fun x y h=>by simpa using h
   rw[card_image_of_injective _ n,l]
  have hπA2:A2.image π=zc r:=by
   have:A2.image π=A1.image (fun x=>π (-c+(1:(ZMod N)ˣ)*x)):=image_image
   rw[this];have hbi:A1.image (fun x=>π (-c+(1:(ZMod N)ˣ)*x))=A1.image π:=
    Finset.image_congr fun x _ => by simp[hπc]
   rw[hbi,hπA1]
  have hbj:(h:ZMod m)∈A2.image π:=by
   rw[hπA2];exact Finset.mem_insert_self _ _
  rcases mem_image.mp hbj with ⟨t,htA2,hπt⟩
  have h2t:(2:ZMod N)*t=(m:ZMod N):=by
   have hi:t=(h:ZMod N)∨t=(h:ZMod N)+(m:ZMod N):=
    (hb t (h:ZMod N)).mp (by simpa[π] using hπt)
   have hl:(2:ZMod N)*(h:ZMod N)=(m:ZMod N):=by
    change ((2:ℕ):ZMod N)*(h:ZMod N)=((2*h:ℕ):ZMod N);push_cast;rfl
   rcases hi with rfl | rfl
   · exact hl
   · rw[mul_add,hl,s,add_zero]
  let E2:Finset (ZMod N):=A2.erase t
  have hbl:#E2=r:=by rw[card_erase_of_mem htA2,hbh];omega
  have hbm:∀ x∈E2,∃ k< r - 1,π x=((2^(k+1):ℕ):ZMod m):=by
   intro x hx;have hbn:x∈A2:=Finset.mem_of_mem_erase hx;have hbo:x≠ t:=Finset.ne_of_mem_erase hx;have hpx:π x∈zc r:=hπA2 ▸ Finset.mem_image_of_mem π hbn;simp only[zc,mem_insert,mem_image,mem_range] at hpx;rcases hpx with hxh | ⟨k,hk,hxk⟩
   ·
    exfalso
    have hxa:x=t+(m:ZMod N):=by
     rcases (hb x t).mp (hxh.trans hπt.symm) with h1 | h2
     · exact absurd h1 hbo
     · exact h2
    have ht1:t+c∈A1:=by
     rcases mem_image.mp htA2 with ⟨w,hw,rfl⟩;simpa[add_assoc] using hw
    have hx1:t+c+(m:ZMod N)∈A1:=by
     rcases mem_image.mp hbn with ⟨w,hw,rfl⟩
     have:w=t+c+(m:ZMod N):=by
      have:=congrArg (·+c) hxa;simpa[add_assoc,add_comm,add_left_comm] using this
     exact this ▸ hw
    have hbt:a≠ t+c∧a≠ t+c+(m:ZMod N):=
     ⟨fun he=>hah k0 hk0 (by rw[hsplit_k0,he,map_add,hπc,add_zero,hπt]),
      fun he=>hah k0 hk0 (by
       rw[hsplit_k0,he,map_add,map_add,hπc,add_zero,
        show π (m:ZMod N)=0 from by
         change ZMod.castHom _ (ZMod m) ((m:ℕ):ZMod (2*m))=0;rw[map_natCast,ZMod.natCast_self],add_zero,hπt])⟩
    let S:Finset (ZMod N):={a,t+c+(m:ZMod N)}
    have hSA:S⊆A1:=by
     intro z hz;simp[S] at hz;rcases hz with rfl | rfl <;> assumption
    have hbu:a≠ t+c+(m:ZMod N):=hbt.2
    let mult:ZMod N→ℕ:=fun z=>
     (if z=a+(m:ZMod N) then 1 else 0)+(if z=t+c then 1 else 0)
    have hmc: ∑ z∈A1,mult z=#S:=by
     simp[mult,sum_add_distrib,haM,ht1,S,card_pair hbu]
    have hms: ∑ z∈A1,(mult z:ZMod N)*z= ∑ z∈S,z:=by
     simp only[mult,Nat.cast_add,add_mul,sum_add_distrib];simp[haM,ht1,S,sum_pair hbu];ring
    have hbe:=z3 e hSA mult hmc hms (t+c) ht1
    have hbv:t+c∈S:=by
     by_contra hn
     simp only[mult,ite_true,hn,ite_false] at hbe;omega
    simp only[S,mem_insert,mem_singleton] at hbv;rcases hbv with h1 | h2
    · exact hbt.1 h1.symm
    · exact hc (by simpa using h2.symm)
   · exact ⟨k,hk,hxk.symm⟩
  have hbw:∀ x∈E2,2*x∈E2:=by
   intro x hx;have hbn:x∈A2:=Finset.mem_of_mem_erase hx;rcases hbm x hx with ⟨k,hk,hpx⟩
   have hx1:x+c∈A1:=by
    rcases mem_image.mp hbn with ⟨w,hw,rfl⟩;simpa[add_assoc] using hw
   have hocc:π (2*(x+c) - c)∈A1.image π:=by
    rw[hπA1,zc]
    have:π (2*(x+c) - c)=((2^((k+1) % (r - 1)+1):ℕ):ZMod m):=by
     rw[map_sub,map_mul,map_ofNat,map_add,hπc,add_zero,sub_zero,hpx,hd k hk]
    rw[this];exact Finset.mem_insert_of_mem (mem_image.mpr
     ⟨(k+1) % (r - 1),mem_range.mpr (Nat.mod_lt _ (by omega)),rfl⟩)
   have hby:2*x∈A2:=by
    refine mem_image.mpr ⟨2*(x+c) - c,
     za (by omega:0< m) e ha haM hyA1 hπc hx1 hocc,?_⟩
    simp;ring
   have hbz:2*x≠ t:=fun he=>by
    have:=congrArg π he
    rw[map_mul,map_ofNat,hpx,hd k hk,hπt] at this
    exact hah _ (Nat.mod_lt _ (by omega)) this
   exact mem_erase.mpr ⟨hbz,hby⟩
  let C:Finset (ZMod N):=E2.image (fun x=>2*x)
  have hca:C⊆E2:=fun w hw=>by
   rcases mem_image.mp hw with ⟨x,hx,rfl⟩;exact hbw x hx
  have hcb:∀ k< r - 1,∃ w∈C,π w=((2^(k+1):ℕ):ZMod m):=fun k hk=>by
   let prev:=(k+r - 2) % (r - 1)
   have hcc:prev< r - 1:=Nat.mod_lt _ (by omega)
   have hcd:((2^(prev+1):ℕ):ZMod m)∈A2.image π:=by
    rw[hπA2,zc];exact Finset.mem_insert_of_mem (mem_image.mpr ⟨prev,mem_range.mpr hcc,rfl⟩)
   rcases mem_image.mp hcd with ⟨x,hbn,hpx⟩;have hxE2:x∈E2:=mem_erase.mpr ⟨fun he=>
    hah prev hcc (by rw[← hpx,he,hπt]),hbn⟩
   refine ⟨2*x,Finset.mem_image_of_mem _ hxE2,?_⟩;rw[map_mul,map_ofNat,hpx,hd prev hcc]
   have:(prev+1) % (r - 1)=k:=by
    simp only[prev];rw[Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
    have:k+r - 2+1=k+(r - 1):=by omega
    rw[this,Nat.add_mod_right,Nat.mod_eq_of_lt hk]
   rw[this]
  have hcf:#C=r - 1:=by
   have hge:r - 1≤#C:=by
    have hak:((Finset.range (r - 1)).image (fun k=>((2^(k+1):ℕ):ZMod m)))⊆C.image π:=by
     intro z hz;rcases mem_image.mp hz with ⟨k,hk,rfl⟩;rcases hcb k (mem_range.mp hk) with ⟨w,hw,hpw⟩;exact hpw ▸ Finset.mem_image_of_mem π hw
    have hcard_rhs:=card_le_card hak;have hcard_img:#(C.image π)≤#C:=Finset.card_image_le
    have hch:#((Finset.range (r - 1)).image (fun k=>((2^(k+1):ℕ):ZMod m)))=r - 1:=by
     have n:Set.InjOn (fun k:ℕ=>((2^(k+1):ℕ):ZMod m)) (Finset.range (r - 1)):=by
      intro k1 hk1 k2 hk2 heq;rw[Finset.mem_coe,mem_range] at hk1 hk2
      have hlt:∀ x< r - 1,2^(x+1)< m:=fun x hx=>by
       have h1:2^(x+1)≤2^(r - 1):=Nat.pow_le_pow_right (by omega) (by omega)
       have:8≤2^(r - 1):=by
        have:=Nat.pow_le_pow_right (by omega:1≤2) (show 3≤ r - 1 by omega)
        simpa using this
       simp only[m,h];omega
      have hv1:=ZMod.val_natCast_of_lt (hlt k1 hk1);have hv2:=ZMod.val_natCast_of_lt (hlt k2 hk2)
      have:=congrArg ZMod.val heq;rw[hv1,hv2] at this
      have:=Nat.pow_right_injective (by omega:1<2) this;omega
     rw[card_image_of_injOn n,card_range]
    omega
   have hle:#C≤ r - 1:=by
    have hak:E2.image π⊆(Finset.range (r - 1)).image (fun k=>((2^(k+1):ℕ):ZMod m)):=by
     intro z hz;rcases mem_image.mp hz with ⟨x,hx,rfl⟩;rcases hbm x hx with ⟨k,hk,hpx⟩;exact hpx ▸ mem_image.mpr ⟨k,mem_range.mpr hk,rfl⟩
    have hle_img:#C≤#(E2.image π):=by
     let f:ZMod m→ ZMod N:=fun z=>
      if hz:∃ x∈E2,π x=z then 2*hz.choose else 0
     have hci:C⊆(E2.image π).image f:=by
      intro w hw;rcases mem_image.mp hw with ⟨x,hx,rfl⟩;refine mem_image.mpr ⟨π x,Finset.mem_image_of_mem π hx,?_⟩;have hex:∃ y∈E2,π y=π x:=⟨x,hx,rfl⟩;simp only[f,hex,dif_pos];rcases (hb hex.choose x).mp hex.choose_spec.2 with h1 | h2
      · rw[h1]
      · rw[h2,mul_add,s,add_zero]
     exact (card_le_card hci).trans Finset.card_image_le
    have hle_rng:#(E2.image π)≤ r - 1:=
     (card_le_card hak).trans (Finset.card_image_le.trans (by rw[card_range]))
    omega
   omega
  have hπ_inj_C:Set.InjOn π C:=by
   have hck:#(C.image π)=#C:=by
    have hak:((Finset.range (r - 1)).image (fun k=>((2^(k+1):ℕ):ZMod m)))⊆C.image π:=by
     intro z hz;rcases mem_image.mp hz with ⟨k,hk,rfl⟩;rcases hcb k (mem_range.mp hk) with ⟨w,hw,hpw⟩;exact hpw ▸ Finset.mem_image_of_mem π hw
    have hch:#((Finset.range (r - 1)).image (fun k=>((2^(k+1):ℕ):ZMod m)))=r - 1:=by
     have n:Set.InjOn (fun k:ℕ=>((2^(k+1):ℕ):ZMod m)) (Finset.range (r - 1)):=by
      intro k1 hk1 k2 hk2 heq;rw[Finset.mem_coe,mem_range] at hk1 hk2
      have hlt:∀ x< r - 1,2^(x+1)< m:=fun x hx=>by
       have h1:2^(x+1)≤2^(r - 1):=Nat.pow_le_pow_right (by omega) (by omega)
       have:8≤2^(r - 1):=by
        have:=Nat.pow_le_pow_right (by omega:1≤2) (show 3≤ r - 1 by omega)
        simpa using this
       simp only[m,h];omega
      have hv1:=ZMod.val_natCast_of_lt (hlt k1 hk1);have hv2:=ZMod.val_natCast_of_lt (hlt k2 hk2)
      have:=congrArg ZMod.val heq;rw[hv1,hv2] at this
      have:=Nat.pow_right_injective (by omega:1<2) this;omega
     rw[card_image_of_injOn n,card_range]
    have:=card_le_card hak
    have:#(C.image π)≤#C:=Finset.card_image_le
    omega
   exact Finset.injOn_of_card_image_eq hck
  have hcl:C.image (fun x=>2*x)⊆C:=fun w hw=>by
   rcases mem_image.mp hw with ⟨x,hx,rfl⟩;exact Finset.mem_image_of_mem _ (hca hx)
  have hcm:Set.InjOn (fun x:ZMod N=>2*x) C:=by
   intro x1 hx1 x2 hx2 heq;have h1:=hbm x1 (hca hx1);have h2:=hbm x2 (hca hx2);rcases h1 with ⟨k1,hk1,hpk1⟩;rcases h2 with ⟨k2,hk2,hpk2⟩;have hag:((2^((k1+1) % (r - 1)+1):ℕ):ZMod m)=
    ((2^((k2+1) % (r - 1)+1):ℕ):ZMod m):=by
    rw[← hd k1 hk1,← hd k2 hk2,← hpk1,← hpk2]
    have:=congrArg π heq
    rw[map_mul,map_mul,map_ofNat] at this;exact this
   have hlt:∀ x< r - 1,2^(x+1)< m:=fun x hx=>by
    have h1':2^(x+1)≤2^(r - 1):=Nat.pow_le_pow_right (by omega) (by omega)
    have:8≤2^(r - 1):=by
     have:=Nat.pow_le_pow_right (by omega:1≤2) (show 3≤ r - 1 by omega)
     simpa using this
    simp only[m,h];omega
   have hveq:2^((k1+1) % (r - 1)+1)=2^((k2+1) % (r - 1)+1):=by
    have:=congrArg ZMod.val hag
    rw[ZMod.val_natCast_of_lt (hlt _ (Nat.mod_lt _ (by omega))),
     ZMod.val_natCast_of_lt (hlt _ (Nat.mod_lt _ (by omega)))] at this
    exact this
   have hco:(k1+1) % (r - 1)=(k2+1) % (r - 1):=by
    have:=Nat.pow_right_injective (by omega:1<2) hveq;omega
   have hk12:k1=k2:=by
    by_cases ha1:k1+1< r - 1 <;> by_cases ha2:k2+1< r - 1
    · simp[Nat.mod_eq_of_lt ha1,Nat.mod_eq_of_lt ha2] at hco;omega
    · simp[Nat.mod_eq_of_lt ha1,show k2+1=r - 1 by omega] at hco
    · simp[Nat.mod_eq_of_lt ha2,show k1+1=r - 1 by omega] at hco
    · omega
   exact hπ_inj_C hx1 hx2 (by rw[hpk1,hpk2,hk12])
  have hcq:C.image (fun x=>2*x)=C:=
   eq_of_subset_of_card_le hcl (by rw[card_image_of_injOn hcm])
  have hcr: ∑ w∈C,w=0:=by
   have hcs:(2:ZMod N)* ∑ w∈C,w= ∑ w∈C,w:=by
    have h1:(2:ZMod N)* ∑ w∈C,w= ∑ w∈C,2*w:=mul_sum _ _ _
    have h2: ∑ w∈C.image (fun x=>2*x),w= ∑ w∈C,2*w:=by
     exact sum_image (f:=id) (g:=fun x=>2*x)
      (fun x hx y hy hxy=>hcm hx hy hxy)
    rw[h1,← h2,hcq]
   linear_combination hcs
  have hct:#(E2\C)=1:=by
   rw[Finset.card_sdiff_of_subset hca,hbl,hcf];omega
  rcases card_eq_one.mp hct with ⟨u₀,hu₀_eq⟩;have hu₀_E2:u₀∈E2:=(mem_sdiff.mp (hu₀_eq ▸ Finset.mem_singleton_self u₀)).1;have hu₀_not_C:u₀∉C:=(mem_sdiff.mp (hu₀_eq ▸ Finset.mem_singleton_self u₀)).2;rcases hbm u₀ hu₀_E2 with ⟨ku,hku,hπu⟩;rcases hcb ku hku with ⟨y₀,hy₀C,hπy₀⟩
  have hu₀_val:u₀=y₀+(m:ZMod N):=by
   rcases (hb u₀ y₀).mp (hπu.trans hπy₀.symm) with h1 | h2
   · exact absurd (h1 ▸ hy₀C) hu₀_not_C
   · exact h2
  have hcu: ∑ w∈A2,w=3*t+y₀:=by
   have h1:=Finset.add_sum_erase A2 id htA2
   have hcv:E2=insert u₀ C:=by
    ext w;constructor
    · intro hw
      by_cases hwC:w∈C
      · exact Finset.mem_insert_of_mem hwC
      · have:w∈E2\C:=mem_sdiff.mpr ⟨hw,hwC⟩;rw[hu₀_eq,mem_singleton] at this;exact mem_insert.mpr (Or.inl this)
    · rintro hw;rcases mem_insert.mp hw with rfl | hwC
      · exact hu₀_E2
      · exact hca hwC
   change t+ ∑ w∈E2,w= ∑ w∈A2,w at h1;rw[← h1,hcv,sum_insert hu₀_not_C,hcr,add_zero,hu₀_val]
   linear_combination -h2t
  have hcw:∀ (steps:ℕ) (w0:ZMod N),w0∈C→
   ∃ mult:ZMod N→ℕ,(∀ x,mult x >0→ x∈C)∧
    (∑ x∈C,mult x=steps+1)∧
    (∑ x∈C,(mult x:ZMod N)*x=w0):=by
   intro steps w0 hw0;induction steps with
   | zero=>
    refine ⟨fun x=>if x=w0 then 1 else 0,fun x hx=>?_,by simp[hw0],by simp[hw0]⟩;by_cases hxw:x=w0
    · exact hxw ▸ hw0
    · simp[hxw] at hx
   | succ steps ih=>
    rcases ih with ⟨mult,hsupp,hcnt,hsum⟩
    have hex:∃ z∈C,1≤ mult z:=by
     by_contra hall;push Not at hall
     have: ∑ x∈C,mult x=0:=sum_eq_zero fun x hx=>by have:=hall x hx;omega
     omega
    rcases hex with ⟨z,hzC,hmz⟩
    have hcx:∃ p∈C,2*p=z:=by
     have:z∈C.image (fun x=>2*x):=hcq.symm ▸ hzC
     exact mem_image.mp this
    rcases hcx with ⟨p,hpC,h2p⟩
    let mult':ZMod N→ℕ:=fun x=>
     (if x=z then mult x - 1 else mult x)+(if x=p then 2 else 0)
    refine ⟨mult',fun x hx=>?_,?_,?_⟩
    · simp only[mult'] at hx
      by_cases hxz:x=z
      · exact hxz ▸ hzC
      · by_cases hxp:x=p
        · exact hxp ▸ hpC
        · simp only[hxz,hxp,ite_false,add_zero] at hx;exact hsupp x hx
    · calc ∑ x∈C,mult' x
          =(∑ x∈C,if x=z then mult x - 1 else mult x)+ ∑ x∈C,(if x=p then 2 else 0):=
            sum_add_distrib
        _ = (∑ x∈C,mult x - 1)+2:=by
            congr 1
            · have h1:=Finset.add_sum_erase C (fun x=>if x=z then mult x - 1 else mult x) hzC
              have h2:=Finset.add_sum_erase C mult hzC;have heq: ∑ x∈C.erase z,(if x=z then mult x - 1 else mult x)=
                  ∑ x∈C.erase z,mult x:=
                sum_congr rfl fun x hx=>by simp[Finset.ne_of_mem_erase hx]
              simp only[ite_true] at h1;rw[heq] at h1;omega
            · simp[hpC]
        _ = (steps+1)+1:=by omega
    · have h:=ze C mult z p hzC hpC hmz;dsimp only[mult'];rw[h,hsum,h2p];ring
  rcases hcw (r - 3) y₀ hy₀C with ⟨mC,hmC_supp,hmC_cnt,hmC_sum⟩;have ht_not_C:t∉C:=fun htC=>Finset.notMem_erase t A2 (hca htC)
  let mult:ZMod N→ℕ:=fun x=>(if x=t then 3 else 0)+mC x
  have hmc: ∑ x∈A2,mult x=#A2:=by
   have h:=z10 A2 C t 3 mC htA2 (hca.trans (erase_subset t A2)) hmC_supp;rw[h,hmC_cnt,hbh];omega
  have hms: ∑ x∈A2,(mult x:ZMod N)*x= ∑ x∈A2,x:=by
   have h:=z11 A2 C t 3 mC htA2 (hca.trans (erase_subset t A2)) hmC_supp;rw[h,hmC_sum,hcu,Nat.cast_ofNat]
  have hbe:=hbg mult hmc hms t htA2;have hmt:mult t=3+mC t:=congrArg (·+mC t) (if_pos rfl);omega
def mAdd (m a b:Nat):Nat:=let s:=a+b;if s< m then s else s - m
def z12 (m full mask x:Nat):Option Nat:=
 let sh:=((mask <<< x) ||| (mask >>> (m - x))) &&& full
 if (mask &&& sh)== 0 then some (mask ||| sh) else none
def z13 (m mask x y:Nat):Option Nat:=
 let b:=1 <<< mAdd m x y
 if (mask &&& b)== 0 then some (mask ||| b) else none
def z14 (m a:Nat):Bool:=
 match z13 m (1 ||| 2 ||| 4) 0 a with
 | none=>false
 | some m1=>match z13 m m1 1 a with
  | none=>false
  | some m2=>(m2 &&& (1 <<< mAdd m a a))== 0
def z15 (m a b:Nat):Bool:=
 if !z14 m a then false else
 let m0:=(1:Nat) ||| 2 ||| 4 ||| (1 <<< a) ||| (1 <<< mAdd m 1 a) ||| (1 <<< mAdd m a a)
 match z13 m m0 0 b with
 | none=>false
 | some m1=>match z13 m m1 1 b with
  | none=>false
  | some m2=>match z13 m m2 a b with
   | none=>false
   | some m3=>(m3 &&& (1 <<< mAdd m b b))== 0
def z16 (m a b c:Nat):Bool:=
 if !z15 m a b then false else
 let m0:=(1:Nat) ||| 2 ||| 4 ||| (1 <<< a) ||| (1 <<< mAdd m 1 a) |||
  (1 <<< mAdd m a a) ||| (1 <<< b) ||| (1 <<< mAdd m 1 b) |||
  (1 <<< mAdd m a b) ||| (1 <<< mAdd m b b)
 let s0:=1 <<< c;let s1:=1 <<< mAdd m 1 c;let s2:=1 <<< mAdd m a c
 let s3:=1 <<< mAdd m b c;let s4:=1 <<< mAdd m c c
 (m0 &&& s0)== 0 && (m0 &&& s1)== 0 && (m0 &&& s2)== 0 && (m0 &&& s3)== 0 && (m0 &&& s4)== 0 &&
 s0 != s1 && s0 != s2 && s0 != s3 && s0 != s4 &&
 s1 != s2 && s1 != s3 && s1 != s4 && s2 != s3 && s2 != s4 && s3 != s4
def z17 (m a:Nat):Bool:=
 let full:=(1 <<< m) - 1
 match z12 m full 3 a with | some _ => true | none=>false
def z18 (m a b:Nat):Bool:=
 let full:=(1 <<< m) - 1
 match z12 m full 3 a with
 | none=>false
 | some m1=>match z12 m full m1 b with | some _ => true | none=>false
def z19 (m a b c:Nat):Bool:=
 let full:=(1 <<< m) - 1
 match z12 m full 3 a with
 | none=>false
 | some m1=>match z12 m full m1 b with
  | none=>false
  | some m2=>match z12 m full m2 c with | some _ => true | none=>false
def z1a (m:Nat) (A:List Nat) (pk:Nat):Bool:=
 let r:=A.length
 let rec go:Nat→ Nat→ Nat→ Nat→ Bool
  | 0,_,sW,seen=>sW % m== (A.foldl (·+·) 0) % m && seen != (1 <<< r) - 1
  | k+1,p,sW,seen=>
   let idx:=p % r
   go k (p / r) (sW+A.getD idx 0) (seen ||| (1 <<< idx))
 go r pk 0 0
def z1b (m:Nat) (al:List (Nat×Nat×Nat)) (a b:Nat):Nat→ Nat→ List Nat→ Option (List Nat)
 | 0,_,ws=>some ws
 | fuel+1,c,ws=>
  if c >= m then some ws
  else if !z16 m a b c || !z19 m a b c || al.contains (a,b,c) then
   z1b m al a b fuel (c+1) ws
  else match ws with
   | pk :: rest=>if z1a m [0,1,a,b,c] pk then z1b m al a b fuel (c+1) rest else none
   | []=>none
def z1c (m:Nat) (al:List (Nat×Nat×Nat)) (a:Nat):Nat→ Nat→ List Nat→ Option (List Nat)
 | 0,_,ws=>some ws
 | fuel+1,b,ws=>
  if b >= m then some ws
  else if mAdd m b b== 0 || mAdd m b b== 2 || mAdd m b b== mAdd m a a then
   z1c m al a fuel (b+1) ws
  else match z1b m al a b (m - b) (b+1) ws with
   | none=>none
   | some ws' =>z1c m al a fuel (b+1) ws'
def z1d (m:Nat) (al:List (Nat×Nat×Nat)):Nat→ Nat→ List Nat→ Option (List Nat)
 | 0,_,ws=>some ws
 | fuel+1,a,ws=>
  if a >= m then some ws
  else if mAdd m a a== 0 || mAdd m a a== 2 then
   z1d m al fuel (a+1) ws
  else match z1c m al a (m - a) (a+1) ws with
   | none=>none
   | some ws' =>z1d m al fuel (a+1) ws'
def z1e (m:Nat) (al:List (Nat×Nat×Nat)) (ws:List Nat):Bool:=
 match z1d m al m 2 ws with | some []=>true | _ => false
def z1f (m:Nat) (al:List (Nat×Nat)) (ws:List Nat):Bool:=
 let rec goB (a:Nat):Nat→ Nat→ List Nat→ Option (List Nat)
  | 0,_,ws=>some ws
  | f+1,b,ws=>if b >= m then some ws else
   if !z15 m a b || !z18 m a b || al.contains (a,b) then goB a f (b+1) ws
   else match ws with | pk :: r=>if z1a m [0,1,a,b] pk then goB a f (b+1) r else none | []=>none
 let rec goA:Nat→ Nat→ List Nat→ Option (List Nat)
  | 0,_,ws=>some ws
  | f+1,a,ws=>if a >= m then some ws else
   if mAdd m a a== 0 || mAdd m a a== 2 then goA f (a+1) ws
   else match goB a (m - a) (a+1) ws with | none=>none | some ws' =>goA f (a+1) ws'
 match goA m 2 ws with | some []=>true | _ => false
def z20 (m:Nat) (al:List Nat) (ws:List Nat):Bool:=
 let rec go:Nat→ Nat→ List Nat→ Option (List Nat)
  | 0,_,ws=>some ws
  | f+1,a,ws=>if a >= m then some ws else
   if !z14 m a || !z17 m a || al.contains a then go f (a+1) ws
   else match ws with | pk :: r=>if z1a m [0,1,a] pk then go f (a+1) r else none | []=>none
 match go m 2 ws with | some []=>true | _ => false
theorem z21:z20 4 [] []=true:=by decide
theorem z22:z20 5 [] []=true:=by decide
theorem z23:z20 6 [] []=true:=by decide
theorem z24:z20 7 [3,5] []=true:=by decide
theorem z25:z1f 8 [] []=true:=by decide
theorem z26:z1f 9 [] []=true:=by decide
theorem z27:z1f 10 [] []=true:=by decide
theorem z28:z1f 11 [] []=true:=by decide
theorem z29:z1f 12 [] []=true:=by decide
theorem z2a:z1f 13 [] [255,85,170]=true:=by decide
theorem z2b:z1f 14 [(4,6),(9,11)] []=true:=by decide
theorem z2c:z1f 15 [(3,7),(3,10),(4,6),(4,9),(6,13),(7,12),(9,13),(10,12)] [255,85,170]=true:=by decide
theorem z2d:z1e 16 [] []=true:=by cbv
theorem z2e:z1e 17 [] []=true:=by cbv
theorem z2f:z1e 18 [] []=true:=by cbv
theorem z30:z1e 19 [] []=true:=by cbv
theorem z31:z1e 20 [] []=true:=by cbv
theorem z32:z1e 21 [] []=true:=by cbv
theorem z33:z1e 22 [] []=true:=by cbv
theorem z34:z1e 23 [] [3123,2968,3062,3118]=true:=by cbv
theorem z35:z1e 24 [] [2812]=true:=by cbv
theorem z36:z1e 25 [] [2312,3123,2342,1556,3118,3124,3124,3124,3118,3062,3122,2968,1562,2337,2337,3062,3122,3118]=true:=by cbv
theorem z37:z1e 26 [] [2312,2968,3118,1561,2312,2341,3122,3118,2341,3122,3118]=true:=by cbv
theorem z38:(match z1d 27 [] 5 2 [3118,2337,2331,3112,2343,1560,3118,3118,3112,2343,2187,3106,2325,3124,3031,3093,2337,3124,2968,2968,2341,1561,3123,1562,2337,3118,3121,3112,3106,3100] with | some []=>true | _ => false)=true:=by cbv
theorem z39:(match z1d 27 [] 6 7 [3062,2325,3093,3124,3118,3106,2343,3118,3062,2187,3122,2968,1406,3118,3106,3062,2340,1550,3122,2325,3093] with | some []=>true | _ => false)=true:=by cbv
theorem z3a:(match z1d 27 [] 7 13 [2337,2325,3062,3093,2812,2337,3118,3120,3122,3118] with | some []=>true | _ => false)=true:=by cbv
theorem z3b:(match z1d 27 [] 7 20 [] with | some []=>true | _ => false)=true:=by cbv
theorem z3c:z1e 28 [] [3122,3121,3123,2312,3123,3031,3118,3031,2337,2031,3112,3093,1531,2337,3062,2968,3122,3118,2187,3118,2337,3118,775,3124,1531,3118,2187,2187,3122,3118]=true:=by cbv
theorem z3d:(match z1d 29 [] 5 2 [2312,3112,2812,2312,1531,2968,3122,1531,3118,3112,3106,2312,2312,3118,3112,3123,2187,3118,3123,1556,1556,3123,3031,2968,775,2342,3124,2031,3122,2331,1556,2341,2312,1556,3112,2342,3118,2187,1531,1550,3121,2312,2812,2342,2812,3124] with | some []=>true | _ => false)=true:=by cbv
theorem z3e:(match z1d 29 [] 6 7 [3062,1562,3062,1531,3118,2331,3118,3062,2312,1561,3093,3124,3118,2343,3106,3100,3118,3112,3062,1562,3100,3122,2968,3106,2331,2337,2968,1556,3031,2337,2343,2968,3093] with | some []=>true | _ => false)=true:=by cbv
theorem z3f:(match z1d 29 [] 7 13 [3122,3062,2337,2656,2331,3062,3118,3118,3062,2812,2337,2312,1531,3118,3123,3122,2312,2337,3124,2812,3118,2331,781,3122,3118] with | some []=>true | _ => false)=true:=by cbv
theorem z40:(match z1d 29 [] 9 20 [] with | some []=>true | _ => false)=true:=by cbv
theorem z41:(match z1d 30 [] 5 2 [2312,2812,2312,3122,3121,2331,3112,3106,1560,2312,2312,2341,775,3124,3031,775,3093,3106,3100,2325,1561,3093,3031,2341,1561,3123,3093,1560,781,2331,3124,1531,3118,2812,3112,3106,1560] with | some []=>true | _ => false)=true:=by cbv
theorem z42:(match z1d 30 [] 6 7 [1561,2342,2337,3118,3122,3121,3112,3106,3100,1561,3121,3123,3093,2341,781,2341,2968,3106,3100,3122,3118,3062,2342,775,2968,3122,775] with | some []=>true | _ => false)=true:=by cbv
theorem z43:(match z1d 30 [] 7 13 [2337,2337,1561,3123,3118,781,2312,3123,2337,3118,3123,3122,2340,781,2187,3124,1531,3118,1562,3120,3122,3118] with | some []=>true | _ => false)=true:=by cbv
theorem z44:(match z1d 30 [] 10 20 [] with | some []=>true | _ => false)=true:=by cbv
theorem z45:(match z1d 31 [(3,7,15),(5,21,23),(9,11,27),(17,25,29)] 2 2 [2312,3112,2812,2337,2312,3093,1531,1531,2337,3123,3118,1531,3106,2343,3122,2312,3118,3112,3106,2312] with | some []=>true | _ => false)=true:=by cbv
theorem z46:(match z1d 31 [(3,7,15),(5,21,23),(9,11,27),(17,25,29)] 2 4 [2312,2341,3118,2342,3122,2187,2331,3123,2812,2968,2312,1556,3118,1556,3031,3118,1562,2343,3118,3112,3106,2343,3093,3118,3106,2031,2343,1556,2812,2812,2312,2341,2031,3124,3031,2312,3112,1562,3093] with | some []=>true | _ => false)=true:=by cbv
theorem z47:(match z1d 31 [(3,7,15),(5,21,23),(9,11,27),(17,25,29)] 2 6 [2337,2331,1562,3093,2342,3122,2331,3118,1550,2812,1531,2342,2031,2312,2340,2342,3093,3123,3124,3062,2325,3062,3093,1531,3118,3112,2031,2312,2343,3124,2812] with | some []=>true | _ => false)=true:=by cbv
theorem z48:(match z1d 31 [(3,7,15),(5,21,23),(9,11,27),(17,25,29)] 3 8 [3062,2337,3031,2312,3118,3121,1531,2312,3118,3124,2342,3118,3121,1556,2331,3118,3062,2187,781,3122,3093,3124,3118,2343,3106,3100,2187,3118,3112,3122,2341,1562,3122,2968,2337,2187,775] with | some []=>true | _ => false)=true:=by cbv
theorem z49:(match z1d 31 [(3,7,15),(5,21,23),(9,11,27),(17,25,29)] 4 11 [3106,3031,2331,3122,2337,2656,2337,1556,3123,2968,2968,781,2968,2968,1562,3062,1562,3122,2337,2331,780,2340,3093,3062] with | some []=>true | _ => false)=true:=by cbv
theorem z4a:(match z1d 31 [(3,7,15),(5,21,23),(9,11,27),(17,25,29)] 5 15 [2337,2656,2331,3062,1560,3122,3118,3123,3118,3062,2968,2812,2337,2312,1531,2331,3118,1561,2312,3093,3123,2812,2812,3118,3123,3122,1561,2331,2312,3121,3124,2312,3118] with | some []=>true | _ => false)=true:=by cbv
theorem z4b:(match z1d 31 [(3,7,15),(5,21,23),(9,11,27),(17,25,29)] 11 20 [2331,1562,3122,3118] with | some []=>true | _ => false)=true:=by cbv
def z4c (B:List Nat) (h sp mask:Nat):List Nat:=
 let rec go:Nat→ Nat→ List Nat→ List Nat
  | 0,_,_ => []
  | _+1,_,[]=>[]
  | i+1,bit,x :: xs=>
   if i== sp then x :: (x+h) :: go i bit xs
   else (if (mask &&& (1 <<< bit)) != 0 then x+h else x) :: go i (bit+1) xs
 go B.length 0 B
def z4d (m h:Nat) (B:List Nat) (ws:List Nat):Bool:=
 let r:=B.length
 let rec goM (sp:Nat):Nat→ Nat→ List Nat→ Option (List Nat)
  | 0,_,ws=>some ws
  | f+1,mask,ws=>match ws with
   | pk :: rest=>if z1a m (z4c B h sp mask) pk then goM sp f (mask+1) rest else none
   | []=>none
 let rec goS:Nat→ Nat→ List Nat→ Option (List Nat)
  | 0,_,ws=>some ws
  | f+1,sp,ws=>match goM sp (1 <<< (r - 1)) 0 ws with | none=>none | some ws' =>goS f (sp+1) ws'
 match goS r 0 ws with | some []=>true | _ => false
def z4e (x:Nat):List Nat→ List Nat
 | []=>[x]
 | y :: ys=>if x <= y then x :: y :: ys else y :: z4e x ys
def z4f:List Nat→ List Nat | []=>[] | x :: xs=>z4e x (z4f xs)
def z50 (ws:List Nat):Bool:=
 let B:=[0,1,3,10]
 let allowed:=[[0,1,3,15,25],[0,1,10,16,18],[0,3,10,16,18],[0,10,15,16,18],[0,10,16,18,25],[1,3,10,15,25],[1,3,15,16,25],[1,3,15,18,25]]
 let rec goM (sp:Nat):Nat→ Nat→ List Nat→ Option (List Nat)
  | 0,_,ws=>some ws
  | f+1,mask,ws=>match ws with
   | pk :: rest=>let L:=z4f (z4c B 15 sp mask);if pk== 0 then (if allowed.contains L then goM sp f (mask+1) rest else none) else if z1a 30 (z4c B 15 sp mask) pk then goM sp f (mask+1) rest else none
   | []=>none
 let rec goS:Nat→ Nat→ List Nat→ Option (List Nat)
  | 0,_,ws=>some ws
  | f+1,sp,ws=>match goM sp 8 0 ws with | none=>none | some ws' =>goS f (sp+1) ws'
 match goS 4 0 ws with | some []=>true | _ => false
theorem z51:z50 [1531,0,1531,1550,1550,1531,0,1531,3106,750,0,3106,3106,0,750,3106,3100,2343,0,2343,2343,0,2343,3100,3093,2812,3093,0,0,3093,2812,3093]=true:=by decide
theorem z52:z4d 60 30 [0,1,3,15,25] [27732,27732,18576,18576,27732,27732,18402,18402,18402,18402,27732,27732,18576,18576,27732,27732,40434,40434,45876,45876,41688,41688,45876,45876,45876,45876,41688,41688,45876,45876,40434,40434,46482,46482,37194,37194,32616,32616,46482,46482,46482,46482,32616,32616,37194,37194,46482,46482,37320,37320,46608,46608,46608,46608,46440,46440,46440,46440,46608,46608,46608,46608,37320,37320,46353,45092,46353,45092,46353,46640,46353,46640,46640,46353,46640,46353,45092,46353,45092,46353]=true:=by decide
theorem z53:z4d 60 30 [0,1,10,16,18] [18619,27733,18619,27733,18619,27733,18619,27733,27733,18619,27733,18619,27733,18619,27733,18619,46651,41730,46651,41730,41730,46651,41730,46651,46651,41730,46651,41730,41730,46651,41730,46651,46393,46267,46393,46267,46393,46267,46393,46267,46267,46393,46267,46393,46267,46393,46267,46393,46137,46654,46654,46137,45090,46654,46654,45090,45090,46654,46654,45090,46137,46654,46654,46137,37316,37316,37316,37316,37022,37022,46568,46568,46568,46568,37022,37022,37316,37316,37316,37316]=true:=by decide
theorem z54:z4d 60 30 [0,3,10,16,18] [26178,27733,26178,27733,26178,27733,26178,27733,27733,26178,27733,26178,27733,26178,27733,26178,46651,46483,46651,46483,46483,46651,46483,46651,46651,46483,46651,46483,46483,46651,46483,46651,46393,37195,46393,37195,46393,37195,46393,37195,37195,46393,37195,46393,37195,46393,37195,46393,45057,37320,45057,46602,37320,45057,46602,45057,45057,46602,45057,37320,46602,45057,37320,45057,37316,37316,37316,37316,43502,43502,46568,46568,46568,46568,43502,43502,37316,37316,37316,37316]=true:=by decide
theorem z55:z4d 60 30 [0,10,15,16,18] [27648,27691,27732,27691,27648,27691,27732,27691,27691,27732,27691,27648,27691,27732,27691,27648,46652,18619,18660,46652,46652,18619,18660,46652,46652,18660,18619,46652,46652,18660,18619,46652,46648,44323,44323,46648,37302,46648,46648,37302,37302,46648,46648,37302,46648,44323,44323,46648,46395,46548,46395,46548,46395,46569,46395,46569,46569,46395,46569,46395,46548,46395,46548,46395,37316,37316,37316,37316,44840,44840,44840,44840,44840,44840,44840,44840,37316,37316,37316,37316]=true:=by decide
theorem z56:z4d 60 30 [0,10,16,18,25] [26178,27733,26178,27733,26178,27733,26178,27733,27733,26178,27733,26178,27733,26178,27733,26178,46525,41947,46525,41947,41947,46525,41947,46525,46525,41947,46525,41947,41947,46525,41947,46525,45100,46476,40428,45100,45100,40428,46476,45100,45100,46476,40428,45100,45100,40428,46476,45100,45057,46602,45057,46602,46602,45057,46602,45057,45057,46602,45057,46602,46602,45057,46602,45057,43544,46612,46612,45086,45086,46612,46612,43544,43544,46612,46612,45086,45086,46612,46612,43544]=true:=by decide
theorem z57:z4d 60 30 [1,3,10,15,25] [27691,26430,27691,26430,27691,26430,27691,26430,26430,27691,26430,27691,26430,27691,26430,27691,18619,45835,18619,45835,18619,45835,18619,45835,45835,18619,45835,18619,45835,18619,45835,18619,46590,44971,46590,44971,44971,46590,44971,46590,46590,44971,46590,44971,44971,46590,44971,46590,46548,37260,46548,37260,43524,46548,43524,46548,46548,43524,46548,43524,37260,46548,37260,46548,37323,46611,37323,46611,46611,45057,46611,45057,45057,46611,45057,46611,46611,37323,46611,37323]=true:=by decide
theorem z58:z4d 60 30 [1,3,15,16,25] [26395,27906,26395,24840,24840,26395,27906,26395,26395,27906,26395,24840,24840,26395,27906,26395,46627,41983,41983,46627,9330,46627,46627,46524,46524,46627,46627,9330,46627,41983,41983,46627,45100,46267,45072,45100,45100,46267,45072,45100,45100,45072,46267,45100,45100,45072,46267,45100,37281,46612,46612,46584,37281,46612,46612,46584,46584,46612,46612,37281,46584,46612,46612,37281,35769,46605,46605,45092,35769,46605,46605,45092,45092,46605,46605,35769,45092,46605,46605,35769]=true:=by decide
theorem z59:z4d 60 30 [1,3,15,18,25] [26395,27949,26395,27949,27949,26395,27949,26395,26395,27949,26395,27949,27949,26395,27949,26395,45878,46652,46652,45878,41730,46652,46652,41730,41730,46652,46652,41730,45878,46652,46652,45878,46393,46267,46393,46267,46393,46267,46393,46267,46267,46393,46267,46393,46267,46393,46267,46393,45090,45090,45090,45090,45090,45090,45090,45090,45090,45090,45090,45090,45090,45090,45090,45090,35769,46605,46605,37238,35769,46605,46605,37238,37238,46605,46605,35769,37238,46605,46605,35769]=true:=by decide
lemma z5a {m a b:ℕ} (ha:a< m) (hb:b< m):mAdd m a b=(a+b) % m:=by
 unfold mAdd;dsimp only;split_ifs with h
 · exact (Nat.mod_eq_of_lt h).symm
 · have c:a+b - m< m:=by omega
   have d:a+b=(a+b - m)+m:=by omega
   conv_rhs=>rw[d,Nat.add_mod_right,Nat.mod_eq_of_lt c]
lemma z5b (s k:ℕ):(1 <<< s).testBit k=decide (k=s):=by
 rw[Nat.testBit_shiftLeft];by_cases b:s≤ k
 · simp only[b,decide_true,Bool.true_and]
   by_cases c:k=s
   · subst c;simp
   · simp only[c,decide_false,Nat.testBit_lt_two_pow (show 1<2^(k - s) by
      calc 1<2^1:=by norm_num
        _≤2^(k - s):=Nat.pow_le_pow_right (by norm_num) (by omega))]
 · have a:k≠ s:=by omega
   simp[b,a]
lemma z5c (mask s:ℕ) :
 (mask &&& (1 <<< s))=0↔mask.testBit s=false:=by
 constructor
 · intro h
   have:=congrArg (fun n:ℕ=>n.testBit s) h
   simpa[Nat.testBit_and,z5b] using this
 · intro hf
   apply Nat.eq_of_testBit_eq;intro k;rw[Nat.testBit_and,z5b,Nat.zero_testBit];by_cases hk:k=s
   · subst hk;simp[hf]
   · simp[hk]
lemma z5d {m mask mask' x y:ℕ} (hx:x< m) (hy:y< m) :
 z13 m mask x y=some mask' ↔
 mask.testBit ((x+y) % m)=false∧mask' =(mask ||| (1 <<< ((x+y) % m))):=by
 unfold z13;rw[z5a hx hy];by_cases h:(mask &&& (1 <<< ((x+y) % m)))=0
 · simp[h,(z5c _ _).mp h,eq_comm]
 · have ht:mask.testBit ((x+y) % m)=true:=by
    cases hb:mask.testBit ((x+y) % m)
    · exact absurd ((z5c _ _).mpr hb) h
    · rfl
   simp[h,ht]
lemma z5e {m mask mask' x:ℕ} (hx:x< m)
 (hmask_lt:∀ k,m≤ k→ mask.testBit k=false)
 (h:z12 m ((1 <<< m) - 1) mask x=some mask') :
 (∀ k,m≤ k→ mask'.testBit k=false)∧
 (∀ k< m,mask'.testBit k=true↔
  mask.testBit k=true∨mask.testBit ((k+m - x) % m)=true):=by
 unfold z12 at h
 set sh:=((mask <<< x) ||| (mask >>> (m - x))) &&& ((1 <<< m) - 1)
 have a:mask' =(mask ||| sh):=by
  by_cases hz:(mask &&& sh)=0
  · simp only[hz,beq_self_eq_true,ite_true,Option.some.injEq] at h;exact h.symm
  · simp[hz] at h
 have b:∀ k,m≤ k→ sh.testBit k=false:=fun k hk=>by
  have c:((1 <<< m) - 1).testBit k=false:=by
   rw[show (1 <<< m) - 1=2^m - 1 by simp[Nat.shiftLeft_eq],Nat.testBit_two_pow_sub_one]
   exact decide_eq_false (by omega)
  simp[sh,Nat.testBit_and,c]
 have d:∀ k< m,sh.testBit k=true↔mask.testBit ((k+m - x) % m)=true:=by
  intro k hk
  have c:((1 <<< m) - 1).testBit k=true:=by
   rw[show (1 <<< m) - 1=2^m - 1 by simp[Nat.shiftLeft_eq],Nat.testBit_two_pow_sub_one];exact decide_eq_true hk
  simp only[sh,Nat.testBit_and,c,Bool.and_true,Nat.testBit_or,Bool.or_eq_true,
   Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases g:x≤ k
  · have e:(k+m - x) % m=k - x:=by
     have:k+m - x=(k - x)+m:=by omega
     rw[this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have f:m≤(m - x)+k:=by omega
    rw[e];simp[g,hmask_lt ((m - x)+k) f]
  · have e:(k+m - x) % m=(m - x)+k:=by
     have:k+m - x=(m - x)+k:=by omega
     rw[this,Nat.mod_eq_of_lt (by omega)]
    rw[e];simp[g]
 rw[a]
 exact ⟨fun k hk=>by simp[Nat.testBit_or,hmask_lt k hk,b k hk],
  fun k hk=>by simp[Nat.testBit_or,d k hk]⟩
lemma z5f {m mask x:ℕ} (hx:x< m)
 (hm_lt:∀ k,m≤ k→ mask.testBit k=false)
 (hnone:z12 m ((1 <<< m) - 1) mask x=none) :
 ∃ s< m,mask.testBit s=true∧mask.testBit ((s+x) % m)=true:=by
 unfold z12 at hnone
 set sh:=((mask <<< x) ||| (mask >>> (m - x))) &&& ((1 <<< m) - 1)
 have a:(mask &&& sh)≠0:=by by_contra h0;simp[h0] at hnone
 have b:∃ k:ℕ,(mask &&& sh).testBit k=true:=by
  by_contra hall;push Not at hall;apply a;apply Nat.eq_of_testBit_eq;intro k
  have hk:=hall k;simp only[Nat.zero_testBit,Nat.testBit_and] at hk ⊢;cases hb:mask.testBit k <;> cases hc:sh.testBit k <;> simp_all
 rcases b with ⟨k,hk⟩;rw[Nat.testBit_and,Bool.and_eq_true] at hk;have c:=hk.2;rw[Nat.testBit_and,Bool.and_eq_true] at c
 have d:k< m:=by
  have:=c.2
  rw[show (1 <<< m) - 1=2^m - 1 by simp[Nat.shiftLeft_eq],Nat.testBit_two_pow_sub_one] at this;exact decide_eq_true_eq.mp this
 rw[Nat.testBit_or,Bool.or_eq_true] at c;rcases c.1 with hL | hR
 · rw[Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hL
   refine ⟨k - x,by omega,hL.2,?_⟩
   rw[show (k - x+x) % m=k by rw[Nat.sub_add_cancel hL.1,Nat.mod_eq_of_lt d]];exact hk.1
 · rw[Nat.testBit_shiftRight] at hR
   have e:k+(m - x)< m:=by
    by_contra hge;push Not at hge
    have:=hm_lt (k+(m - x)) hge
    rw[show (m - x)+k=k+(m - x) by omega] at hR;simp[this] at hR
   refine ⟨k+(m - x),e,by simpa[Nat.add_comm] using hR,?_⟩
   have f:(k+(m - x)+x) % m=k:=by
    have:k+(m - x)+x=k+m:=by omega
    rw[this,Nat.add_mod_right,Nat.mod_eq_of_lt d]
   rw[f];exact hk.1
lemma z60 {m:ℕ} {A S:Finset (ZMod m)} (hsub_inj:∀ U V:Finset (ZMod m),
 U⊆A→ V⊆A→ ∑ z∈U,z= ∑ z∈V,z→ U=V)
 (hS:S⊆A) {x:ℕ} (hxA:(x:ZMod m)∈A) (hxS:(x:ZMod m)∉S) (hx:x< m)
 {mask:ℕ} (hm_lt:∀ k,m≤ k→ mask.testBit k=false)
 (hm_iff:∀ k< m,mask.testBit k=true↔∃ U⊆S,∑ z∈U,z=(k:ZMod m)) :
 ∃ mask',z12 m ((1 <<< m) - 1) mask x=some mask' ∧
  (∀ k,m≤ k→ mask'.testBit k=false)∧
  (∀ k< m,mask'.testBit k=true↔∃ U⊆insert (x:ZMod m) S,∑ z∈U,z=(k:ZMod m)):=by
 have a:∃ mask',z12 m ((1 <<< m) - 1) mask x=some mask':=by
  cases hb:z12 m ((1 <<< m) - 1) mask x with
  | some m' =>exact ⟨m',rfl⟩
  | none=>
   exfalso;rcases z5f hx hm_lt hb with ⟨s,hsm,hs1,hs2⟩
   rcases (hm_iff s hsm).mp hs1 with ⟨U,hUS,hUs⟩
   rcases (hm_iff ((s+x) % m) (Nat.mod_lt _ (by omega))).mp hs2 with ⟨V,hVS,hVs⟩
   have b: ∑ z∈insert (x:ZMod m) U,z= ∑ z∈V,z:=by
    rw[sum_insert (fun h=>hxS (hUS h)),hUs,hVs]
    have:(((s+x) % m:ℕ):ZMod m)=((s+x:ℕ):ZMod m):=by
     rw[ZMod.natCast_eq_natCast_iff];exact Nat.mod_modEq _ _
    rw[this,Nat.cast_add,add_comm]
   have c:=hsub_inj (insert (x:ZMod m) U) V
    (Finset.insert_subset hxA (hUS.trans hS)) (hVS.trans hS) b
   exact hxS (hVS (c ▸ Finset.mem_insert_self _ U))
 rcases a with ⟨mask',hm' ⟩;have ⟨hlt',hiff' ⟩:=z5e hx hm_lt hm';refine ⟨mask',hm',hlt',fun k hk=>?_⟩;rw[hiff' k hk]
 constructor
 · rintro (h1 | h2)
   · rcases (hm_iff k hk).mp h1 with ⟨U,hUS,hUs⟩;exact ⟨U,hUS.trans (subset_insert _ _),hUs⟩
   · rcases (hm_iff ((k+m - x) % m) (Nat.mod_lt _ (by omega))).mp h2 with ⟨U,hUS,hUs⟩;refine ⟨insert (x:ZMod m) U,Finset.insert_subset_insert _ hUS,?_⟩;rw[sum_insert (fun h=>hxS (hUS h)),hUs]
     have d:(((k+m - x) % m:ℕ):ZMod m)+(x:ZMod m)=(k:ZMod m):=by
      have h1:(((k+m - x) % m:ℕ):ZMod m)=((k+m - x:ℕ):ZMod m):=by
       rw[ZMod.natCast_eq_natCast_iff];exact Nat.mod_modEq _ _
      rw[h1,← Nat.cast_add,ZMod.natCast_eq_natCast_iff];change (k+m - x+x) % m=k % m
      rw[show k+m - x+x=k+m by omega,Nat.add_mod_right]
     rw[add_comm,d]
 · rintro ⟨U,hUsub,hUs⟩
   by_cases j:(x:ZMod m)∈U
   · right
     have e:U.erase (x:ZMod m)⊆S:=fun z hz=>by
      rcases mem_insert.mp (hUsub (Finset.mem_of_mem_erase hz)) with rfl | hzS
      · exact absurd rfl (Finset.ne_of_mem_erase hz)
      · exact hzS
     refine (hm_iff ((k+m - x) % m) (Nat.mod_lt _ (by omega))).mpr ⟨U.erase (x:ZMod m),e,?_⟩;have f:=Finset.add_sum_erase U id j
     have h1:(((k+m - x) % m:ℕ):ZMod m)+(x:ZMod m)=(k:ZMod m):=by
      have g:(((k+m - x) % m:ℕ):ZMod m)=((k+m - x:ℕ):ZMod m):=by
       rw[ZMod.natCast_eq_natCast_iff];exact Nat.mod_modEq _ _
      rw[g,← Nat.cast_add,ZMod.natCast_eq_natCast_iff];change (k+m - x+x) % m=k % m
      rw[show k+m - x+x=k+m by omega,Nat.add_mod_right]
     change (x:ZMod m)+ ∑ z∈U.erase (x:ZMod m),z= ∑ z∈U,z at f
     linear_combination f+hUs - h1
   · left
     have e:U⊆S:=fun z hz=>by
      rcases mem_insert.mp (hUsub hz) with rfl | hzS
      · exact absurd hz j
      · exact hzS
     exact (hm_iff k hk).mpr ⟨U,e,hUs⟩
lemma z61 {m:ℕ} (hm:2≤ m) :
 (∀ k,m≤ k→(3:ℕ).testBit k=false)∧
 (∀ k< m,(3:ℕ).testBit k=true↔
  ∃ U⊆({(0:ZMod m),1}:Finset (ZMod m)),∑ z∈U,z=(k:ZMod m)):=by
 have h3:∀ k,(3:ℕ).testBit k=decide (k=0∨k=1):=by
  intro k
  match k with
  | 0=>rfl
  | 1=>rfl
  | n+2=>
   simp only[show ¬ (n+2=0∨n+2=1) by omega,decide_false]
   exact Nat.testBit_lt_two_pow (by
    have:4≤2^(n+2):=by
     calc 4=2^2:=by norm_num
       _≤2^(n+2):=Nat.pow_le_pow_right (by norm_num) (by omega)
    omega)
 refine ⟨fun k hk=>by rw[h3];exact decide_eq_false (by omega),fun k hk=>?_⟩;rw[h3,decide_eq_true_eq]
 constructor
 · rintro (rfl | rfl)
   · exact ⟨∅,empty_subset _,by simp⟩
   · exact ⟨{1},by simp,by simp⟩
 · rintro ⟨U,hU,hUs⟩
   have a:U=∅∨U={0}∨U={1}∨U={0,1}:=by
    by_cases h0:(0:ZMod m)∈U <;> by_cases h1:(1:ZMod m)∈U
    · right;right;right;ext z;simp only[mem_insert,mem_singleton];constructor
      · intro hz;simpa using hU hz
      · rintro (rfl | rfl) <;> assumption
    · right;left;ext z;simp only[mem_singleton];constructor
      · intro hz;rcases mem_insert.mp (hU hz) with rfl | h
        · rfl
        · exact absurd (mem_singleton.mp h ▸ hz) h1
      · rintro rfl;exact h0
    · right;right;left;ext z;simp only[mem_singleton];constructor
      · intro hz;rcases mem_insert.mp (hU hz) with h | h
        · exact absurd (h ▸ hz) h0
        · simpa using h
      · rintro rfl;exact h1
    · left;ext z;simp only[notMem_empty,iff_false];intro hz
      rcases mem_insert.mp (hU hz) with h | h
      · exact h0 (h ▸ hz)
      · exact h1 (mem_singleton.mp h ▸ hz)
   rcases a with rfl | rfl | rfl | rfl
   · simp only[sum_empty] at hUs
     have:=(ZMod.natCast_eq_natCast_iff k 0 m).mp (by simpa using hUs.symm)
     rw[Nat.ModEq,Nat.mod_eq_of_lt hk,Nat.zero_mod] at this;exact Or.inl this
   · simp only[sum_singleton] at hUs
     have:=(ZMod.natCast_eq_natCast_iff k 0 m).mp (by simpa using hUs.symm)
     rw[Nat.ModEq,Nat.mod_eq_of_lt hk,Nat.zero_mod] at this;exact Or.inl this
   · simp only[sum_singleton] at hUs
     have:=(ZMod.natCast_eq_natCast_iff k 1 m).mp (by simpa using hUs.symm)
     rw[Nat.ModEq,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt (by omega)] at this;exact Or.inr this
   · have b:(0:ZMod m)≠1:=by
      intro h;have:=(ZMod.natCast_eq_natCast_iff 0 1 m).mp (by simpa using h)
      rw[Nat.ModEq,Nat.zero_mod,Nat.mod_eq_of_lt (by omega)] at this;omega
     rw[sum_pair b,zero_add] at hUs
     have:=(ZMod.natCast_eq_natCast_iff k 1 m).mp (by simpa using hUs.symm)
     rw[Nat.ModEq,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt (by omega)] at this;exact Or.inr this
lemma z62 {m:ℕ} [NeZero m] (L:List ℕ) (pk:ℕ) (hL:L≠[])
 (hnd:L.Nodup) (hlt:∀ x∈L,x< m) (hchk:z1a m L pk=true) :
 ¬ IsValidMod ((L.map (fun x:ℕ=>(x:ZMod m))).toFinset):=by
 intro hf
 set r:=L.length
 have a:0< r:=List.length_pos_iff.mpr hL
 set A:Finset (ZMod m):=(L.map (fun x:ℕ=>(x:ZMod m))).toFinset
 have b:∀ (k p sW seen:ℕ),
  z1a.go m L r k p sW seen=true→
  ∃ (ws:List ℕ),
   ws.length=k∧
   (∀ idx∈ws,idx< r)∧
   ((sW+(ws.map (fun idx=>L.getD idx 0)).sum) % m=(L.foldl (·+·) 0) % m)∧
   ((ws.foldl (fun acc idx=>acc ||| (1 <<< idx)) seen)≠(1 <<< r) - 1):=by
  intro k;induction k with
  | zero=>
   intro p sW seen h;simp only[z1a.go,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
   exact ⟨[],rfl,by simp,by simpa using h.1,h.2⟩
  | succ k ih=>
   intro p sW seen h;unfold z1a.go at h;rcases ih (p / r) (sW+L.getD (p % r) 0) (seen ||| (1 <<< (p % r))) h with
    ⟨ws,hlen,hltw,hsum,hseen⟩
   refine ⟨(p % r) :: ws,by simp[hlen],?_,?_,?_⟩
   · intro idx hidx;rcases List.mem_cons.mp hidx with rfl | h
     · exact Nat.mod_lt _ a
     · exact hltw idx h
   · simp only[List.map_cons,List.sum_cons]
     rwa [← Nat.add_assoc]
   · simp only[List.foldl_cons];exact hseen
 rcases b r pk 0 0 hchk with ⟨ws,hlen,hltw,hsum,hseen⟩;simp only[Nat.zero_add] at hsum
 have c:∀ idx< r,L.getD idx 0∈L:=fun idx hidx=>by
  simp[List.getD,List.getElem?_eq_getElem hidx]
 have d:(L.map (fun x:ℕ=>(x:ZMod m))).Nodup:=hnd.map_on fun x hx y hy heq=>by
  have:=(ZMod.natCast_eq_natCast_iff x y m).mp heq
  rwa [Nat.ModEq,Nat.mod_eq_of_lt (hlt x hx),Nat.mod_eq_of_lt (hlt y hy)] at this
 have e:#A=r:=by rw[List.toFinset_card_of_nodup d,List.length_map]
 let W:List (ZMod m):=ws.map (fun idx=>(L.getD idx 0:ZMod m))
 let mult:ZMod m→ℕ:=fun x=>W.count x
 have f:∀ x∈W,x∈A:=fun x hx=>by
  rcases List.mem_map.mp hx with ⟨idx,hidx,rfl⟩;exact List.mem_toFinset.mpr (List.mem_map_of_mem (c idx (hltw idx hidx)))
 have g: ∑ x∈A,mult x=#A:=by
  have h1:∀ (xs:List (ZMod m)),(∀ x∈xs,x∈A)→ ∑ x∈A,xs.count x=xs.length:=by
   intro xs;induction xs with
   | nil=>intro _;simp
   | cons y ys ih=>
    intro hg;have hy:y∈A:=hg y (List.mem_cons_self ..);have l: ∑ x∈A,(y :: ys).count x=
     (∑ x∈A,ys.count x)+ ∑ x∈A,(if y=x then 1 else 0):=by
     rw[← sum_add_distrib];refine sum_congr rfl fun x _ => ?_;rw[List.count_cons];by_cases h:y=x <;> simp[h]
    rw[l,ih (fun x hx=>hg x (List.mem_cons_of_mem _ hx)),List.length_cons];simp[hy]
  rw[h1 W f,e];simp[W,hlen]
 have n:∀ (xs:List ℕ) (acc:ℕ),xs.foldl (·+·) acc=acc+xs.sum:=by
  intro xs;induction xs with
  | nil=>intro acc;simp
  | cons y ys ih=>intro acc;simp only[List.foldl_cons,List.sum_cons,ih];omega
 have o: ∑ x∈A,(mult x:ZMod m)*x= ∑ x∈A,x:=by
  have h1:∀ (xs:List (ZMod m)),(∀ x∈xs,x∈A)→
   ∑ x∈A,(xs.count x:ZMod m)*x=xs.sum:=by
   intro xs;induction xs with
   | nil=>intro _;simp
   | cons y ys ih=>
    intro hg;have hy:y∈A:=hg y (List.mem_cons_self ..);have l: ∑ x∈A,((y :: ys).count x:ZMod m)*x=
     (∑ x∈A,(ys.count x:ZMod m)*x)+ ∑ x∈A,(if y=x then x else 0):=by
     rw[← sum_add_distrib];refine sum_congr rfl fun x _ => ?_;simp only[List.count_cons,beq_iff_eq];split_ifs <;> push_cast <;> ring
    rw[l,ih (fun x hx=>hg x (List.mem_cons_of_mem _ hx)),List.sum_cons];simp[hy,add_comm]
  rw[h1 W f]
  have q:W.sum=(((ws.map (fun idx=>L.getD idx 0)).sum:ℕ):ZMod m):=by
   simp[W,List.map_map,Nat.cast_list_sum];rfl
  have s: ∑ x∈A,x=((L.sum:ℕ):ZMod m):=by
   rw[show A=(L.map (fun x:ℕ=>(x:ZMod m))).toFinset from rfl,
    List.sum_toFinset _ d,Nat.cast_list_sum];simp[Function.comp_def]
  rw[q,s,ZMod.natCast_eq_natCast_iff];rw[n,Nat.zero_add] at hsum;exact hsum
 have t:∀ x∈A,mult x=1:=hf mult g o
 have u:∀ idx< r,idx∈ws:=by
  intro idx hidx
  let x:ZMod m:=(L.getD idx 0:ZMod m)
  have v:x∈A:=List.mem_toFinset.mpr (List.mem_map_of_mem (c idx hidx))
  have w:0< W.count x:=by rw[show W.count x=mult x from rfl,t x v];omega
  have z:x∈W:=List.count_pos_iff.mp w;rcases List.mem_map.mp z with ⟨j,hj,hxj⟩
  have ha:j=idx:=by
   have hlj:L.getD j 0=L.getD idx 0:=by
    have:=(ZMod.natCast_eq_natCast_iff _ _ m).mp hxj
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (hlt _ (c j (hltw j hj))),
     Nat.mod_eq_of_lt (hlt _ (c idx hidx))] at this
   have h1:L[j]' (hltw j hj)=L[idx]'hidx:=by
    simpa[List.getD,List.getElem?_eq_getElem (hltw j hj),List.getElem?_eq_getElem hidx] using hlj
   exact (List.Nodup.getElem_inj_iff hnd).mp h1
  exact ha ▸ hj
 have hd:∀ (xs:List ℕ) (init k:ℕ),
  (xs.foldl (fun acc idx=>acc ||| (1 <<< idx)) init).testBit k=true↔
  init.testBit k=true∨k∈xs:=by
  intro xs;induction xs with
  | nil=>intro init k;simp
  | cons y ys ih=>
   intro init k;simp only[List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true,z5b,
    decide_eq_true_eq,List.mem_cons]
   tauto
 apply hseen;apply Nat.eq_of_testBit_eq;intro k
 rw[show (1 <<< r) - 1=2^r - 1 by simp[Nat.shiftLeft_eq],Nat.testBit_two_pow_sub_one];by_cases he:k< r
 · simp[he,(hd ws 0 k).mpr (Or.inr (u k he))]
 · simp only[he,decide_false]
   cases hb:(ws.foldl (fun acc idx=>acc ||| (1 <<< idx)) 0).testBit k
   · rfl
   · rcases (hd ws 0 k).mp hb with h0 | hm
     · simp at h0
     · exact absurd (hltw k hm) he
def z63 {m:ℕ} (A B:Finset (ZMod m)):Prop:=
 ∃ (u:(ZMod m)ˣ) (v:ZMod m),B=A.image (fun x=>(u:ZMod m)*x+v)
lemma affineEquiv_refl {m:ℕ} (A:Finset (ZMod m)):z63 A A:=
 ⟨1,0,by simp⟩
lemma z64 {m:ℕ} {A B:Finset (ZMod m)} (h:z63 A B):z63 B A:=by
 rcases h with ⟨u,v,rfl⟩;refine ⟨u⁻¹,-((u⁻¹:(ZMod m)ˣ):ZMod m)*v,?_⟩;ext x;simp only[mem_image]
 constructor
 · intro hx;refine ⟨(u:ZMod m)*x+v,⟨x,hx,rfl⟩,?_⟩;simp[mul_add,← mul_assoc]
 · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩;simpa[mul_add,← mul_assoc] using hy
lemma z65 {m:ℕ} {A B C:Finset (ZMod m)}
 (h1:z63 A B) (h2:z63 B C):z63 A C:=by
 rcases h1 with ⟨u1,v1,rfl⟩;rcases h2 with ⟨u2,v2,rfl⟩;refine ⟨u2*u1,(u2:ZMod m)*v1+v2,?_⟩;ext x;simp only[mem_image,Units.val_mul]
 constructor
 · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩;exact ⟨z,hz,by ring⟩
 · rintro ⟨z,hz,rfl⟩;exact ⟨(u1:ZMod m)*z+v1,⟨z,hz,rfl⟩,by ring⟩
lemma z66 {m:ℕ} (a b:ℕ) :
 (((a+b) % m:ℕ):ZMod m)=(a:ZMod m)+(b:ZMod m):=by
 have:(((a+b) % m:ℕ):ZMod m)=((a+b:ℕ):ZMod m):=by
  rw[ZMod.natCast_eq_natCast_iff];exact Nat.mod_modEq _ _
 rw[this,Nat.cast_add]
lemma z67 {m:ℕ} [NeZero m] {L:List ℕ} {A:Finset (ZMod m)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod m=>2*x) A)
 (hlt:∀ x∈L,x< m) (hsub:∀ x∈L,(x:ZMod m)∈A) :
 ∀ x∈L,∀ y∈L,∀ u∈L,∀ v∈L,
  (x+y) % m=(u+v) % m→(x=u∧y=v)∨(x=v∧y=u):=by
 intro x hx y hy u hu v hv heq
 have a:(x:ZMod m)+(y:ZMod m)=(u:ZMod m)+(v:ZMod m):=by
  rw[← z66,← z66,heq]
 have b:∀ p∈L,∀ q∈L,(p:ZMod m)=(q:ZMod m)→ p=q:=fun p hp q hq h=>by
  have:=(ZMod.natCast_eq_natCast_iff p q m).mp h
  rwa [Nat.ModEq,Nat.mod_eq_of_lt (hlt p hp),Nat.mod_eq_of_lt (hlt q hq)] at this
 rcases z4 hA hinj (hsub x hx) (hsub y hy) (hsub u hu) (hsub v hv) a with
  ⟨h1,h2⟩ | ⟨h1,h2⟩
 · exact Or.inl ⟨b x hx u hu h1,b y hy v hv h2⟩
 · exact Or.inr ⟨b x hx v hv h1,b y hy u hu h2⟩
lemma z68 {s:ℕ} (hs:s≠0∧s≠1∧s≠2) :
 ((1:ℕ).testBit s=false∧(2:ℕ).testBit s=false)∧(4:ℕ).testBit s=false:=by
 have hb:(7:ℕ).testBit s=false:=by
  exact Nat.testBit_lt_two_pow (show 7<2^s by
   calc 7<2^3:=by norm_num
     _≤2^s:=Nat.pow_le_pow_right (by norm_num) (by omega))
 have h7:(7:ℕ)=(1:ℕ) ||| 2 ||| 4:=by decide
 rw[h7] at hb;simpa only[Nat.testBit_or,Bool.or_eq_false_iff] using hb
lemma z69 {s:ℕ} (hs:s≠0∧s≠1∧s≠2) :
 (1 ||| 2 ||| 4:ℕ).testBit s=false:=by
 simpa only[Nat.testBit_or,Bool.or_eq_false_iff] using z68 hs
lemma z6a {m:ℕ} [NeZero m] (hm:3≤ m) {A:Finset (ZMod m)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod m=>2*x) A)
 {a:ℕ} (ha2:2≤ a) (ha:a< m)
 (h0:(0:ZMod m)∈A) (h1:(1:ZMod m)∈A) (haA:(a:ZMod m)∈A) :
 z14 m a=true:=by
 have b:=z67 hA hinj (L:=[0,1,a])
  (by simp;omega) (by intro x hx;simp at hx;rcases hx with rfl | rfl | rfl <;> simpa)
 have c:∀ x y u v,x∈[0,1,a]→ y∈[0,1,a]→ u∈[0,1,a]→ v∈[0,1,a]→
  ¬ ((x=u∧y=v)∨(x=v∧y=u))→(x+y) % m≠(u+v) % m:=
  fun x y u v hx hy hu hv hno heq=>hno (b x hx y hy u hu v hv heq)
 have d:∀ mask x y,x< m→ y< m→ mask.testBit ((x+y) % m)=false→
  z13 m mask x y=some (mask ||| (1 <<< ((x+y) % m))):=
  fun mask x y hx hy hb=>(z5d hx hy).mpr ⟨hb,rfl⟩
 unfold z14;have e:(1 ||| 2 ||| 4:ℕ).testBit ((0+a) % m)=false:=z69 ⟨
  by simpa[Nat.mod_eq_of_lt (by omega:0< m)] using c 0 a 0 0 (by simp) (by simp) (by simp) (by simp) (by omega),
  by simpa[Nat.mod_eq_of_lt (by omega:1< m)] using c 0 a 0 1 (by simp) (by simp) (by simp) (by simp) (by omega),
  by simpa[Nat.mod_eq_of_lt (by omega:2< m)] using c 0 a 1 1 (by simp) (by simp) (by simp) (by simp) (by omega)⟩
 rw[d _ 0 a (by omega) ha e];dsimp only
 have f:((1 ||| 2 ||| 4:ℕ) ||| (1 <<< ((0+a) % m))).testBit ((1+a) % m)=false:=by
  simp only[Nat.testBit_or,z5b,Bool.or_eq_false_iff,decide_eq_false_iff_not];exact ⟨z68 ⟨
   by simpa[Nat.mod_eq_of_lt (by omega:0< m)] using c 1 a 0 0 (by simp) (by simp) (by simp) (by simp) (by omega),
   by simpa[Nat.mod_eq_of_lt (by omega:1< m)] using c 1 a 0 1 (by simp) (by simp) (by simp) (by simp) (by omega),
   by simpa[Nat.mod_eq_of_lt (by omega:2< m)] using c 1 a 1 1 (by simp) (by simp) (by simp) (by simp) (by omega)⟩,
   c 1 a 0 a (by simp) (by simp) (by simp) (by simp) (by omega)⟩
 rw[d _ 1 a (by omega) ha f];dsimp only;rw[beq_iff_eq,z5a ha ha,z5c];simp only[Nat.testBit_or,z5b,Bool.or_eq_false_iff,decide_eq_false_iff_not];exact ⟨⟨z68 ⟨
  by simpa[Nat.mod_eq_of_lt (by omega:0< m)] using c a a 0 0 (by simp) (by simp) (by simp) (by simp) (by omega),
  by simpa[Nat.mod_eq_of_lt (by omega:1< m)] using c a a 0 1 (by simp) (by simp) (by simp) (by simp) (by omega),
  by simpa[Nat.mod_eq_of_lt (by omega:2< m)] using c a a 1 1 (by simp) (by simp) (by simp) (by simp) (by omega)⟩,
  c a a 0 a (by simp) (by simp) (by simp) (by simp) (by omega)⟩,
  c a a 1 a (by simp) (by simp) (by simp) (by simp) (by omega)⟩
lemma z6b {m:ℕ} [NeZero m] (hm:4≤ m) {A:Finset (ZMod m)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod m=>2*x) A)
 {a b:ℕ} (ha2:2≤ a) (hab:a< b) (hb:b< m)
 (h0:(0:ZMod m)∈A) (h1:(1:ZMod m)∈A) (haA:(a:ZMod m)∈A) (hbA:(b:ZMod m)∈A) :
 z15 m a b=true:=by
 have c:=z6a (by omega) hA hinj ha2 (by omega) h0 h1 haA
 have d:=z67 hA hinj (L:=[0,1,a,b])
  (by simp;omega) (by intro x hx;simp at hx;rcases hx with rfl | rfl | rfl | rfl <;> simpa)
 have e:∀ x y u v,x∈[0,1,a,b]→ y∈[0,1,a,b]→ u∈[0,1,a,b]→ v∈[0,1,a,b]→
  ¬ ((x=u∧y=v)∨(x=v∧y=u))→(x+y) % m≠(u+v) % m:=
  fun x y u v hx hy hu hv hno heq=>hno (d x hx y hy u hu v hv heq)
 have f:∀ x y,x∈[0,1,a,b]→ y∈[0,1,a,b]→
  ¬ ((x=0∧y=0)∨(x=0∧y=1)∨(x=1∧y=0)∨(x=1∧y=1)∨
   (x=0∧y=a)∨(x=a∧y=0)∨(x=1∧y=a)∨(x=a∧y=1)∨(x=a∧y=a))→
  ((1 ||| 2 ||| 4 ||| (1 <<< a) ||| (1 <<< mAdd m 1 a) ||| (1 <<< mAdd m a a):ℕ)).testBit ((x+y) % m)=false:=by
  intro x y hx hy hno
  rw[z5a (by omega) (by omega),z5a (by omega) (by omega)];simp only[Nat.testBit_or,z5b,Bool.or_eq_false_iff,decide_eq_false_iff_not];exact ⟨⟨⟨z68 ⟨
   by simpa[Nat.mod_eq_of_lt (by omega:0< m)] using e x y 0 0 hx hy (by simp) (by simp) (by omega),
   by simpa[Nat.mod_eq_of_lt (by omega:1< m)] using e x y 0 1 hx hy (by simp) (by simp) (by omega),
   by simpa[Nat.mod_eq_of_lt (by omega:2< m)] using e x y 1 1 hx hy (by simp) (by simp) (by omega)⟩,
   by simpa[Nat.mod_eq_of_lt (by omega:a< m)] using e x y 0 a hx hy (by simp) (by simp) (by omega)⟩,
   e x y 1 a hx hy (by simp) (by simp) (by omega)⟩,
   e x y a a hx hy (by simp) (by simp) (by omega)⟩
 have g:∀ mask x y,x< m→ y< m→ mask.testBit ((x+y) % m)=false→
  z13 m mask x y=some (mask ||| (1 <<< ((x+y) % m))):=
  fun mask x y hx hy hb' =>(z5d hx hy).mpr ⟨hb',rfl⟩
 unfold z15;rw[c];simp only[Bool.not_true,Bool.false_eq_true,ite_false]
 rw[g _ 0 b (by omega) hb (f 0 b (by simp) (by simp) (by omega))];dsimp only;have h:((1 ||| 2 ||| 4 ||| (1 <<< a) ||| (1 <<< mAdd m 1 a) ||| (1 <<< mAdd m a a):ℕ) |||
  (1 <<< ((0+b) % m))).testBit ((1+b) % m)=false:=by
  rw[Nat.testBit_or,f 1 b (by simp) (by simp) (by omega),z5b,
   decide_eq_false (e 1 b 0 b (by simp) (by simp) (by simp) (by simp) (by omega))];rfl
 rw[g _ 1 b (by omega) hb h];dsimp only;have j:(((1 ||| 2 ||| 4 ||| (1 <<< a) ||| (1 <<< mAdd m 1 a) ||| (1 <<< mAdd m a a):ℕ) |||
  (1 <<< ((0+b) % m))) ||| (1 <<< ((1+b) % m))).testBit ((a+b) % m)=false:=by
  rw[Nat.testBit_or,Nat.testBit_or,f a b (by simp) (by simp) (by omega),
   z5b,z5b,
   decide_eq_false (e a b 0 b (by simp) (by simp) (by simp) (by simp) (by omega)),
   decide_eq_false (e a b 1 b (by simp) (by simp) (by simp) (by simp) (by omega))];rfl
 rw[g _ a b (by omega) hb j];dsimp only;rw[beq_iff_eq,z5a hb hb,z5c]
 rw[Nat.testBit_or,Nat.testBit_or,Nat.testBit_or,f b b (by simp) (by simp) (by omega),
  z5b,z5b,z5b,
  decide_eq_false (e b b 0 b (by simp) (by simp) (by simp) (by simp) (by omega)),
  decide_eq_false (e b b 1 b (by simp) (by simp) (by simp) (by simp) (by omega)),
  decide_eq_false (e b b a b (by simp) (by simp) (by simp) (by simp) (by omega))];rfl
lemma z6c {m:ℕ} [NeZero m] (hm:5≤ m) {A:Finset (ZMod m)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod m=>2*x) A)
 {a b c:ℕ} (ha2:2≤ a) (hab:a< b) (hbc:b< c) (hc:c< m)
 (h0:(0:ZMod m)∈A) (h1:(1:ZMod m)∈A)
 (haA:(a:ZMod m)∈A) (hbA:(b:ZMod m)∈A) (hcA:(c:ZMod m)∈A) :
 z16 m a b c=true:=by
 have d:=z6b (by omega) hA hinj ha2 hab (by omega) h0 h1 haA hbA
 have e:=z67 hA hinj (L:=[0,1,a,b,c])
  (by simp;omega) (by intro x hx;simp at hx;rcases hx with rfl | rfl | rfl | rfl | rfl <;> simpa)
 have f:∀ x y u v,x∈[0,1,a,b,c]→ y∈[0,1,a,b,c]→ u∈[0,1,a,b,c]→ v∈[0,1,a,b,c]→
  ¬ ((x=u∧y=v)∨(x=v∧y=u))→(x+y) % m≠(u+v) % m:=
  fun x y u v hx hy hu hv hno l=>hno (e x hx y hy u hu v hv l)
 have g:∀ x,x∈[0,1,a,b,c]→
  ((1 ||| 2 ||| 4 ||| (1 <<< a) ||| (1 <<< mAdd m 1 a) ||| (1 <<< mAdd m a a) |||
   (1 <<< b) ||| (1 <<< mAdd m 1 b) ||| (1 <<< mAdd m a b) ||| (1 <<< mAdd m b b):ℕ) &&&
   (1 <<< ((x+c) % m)))=0:=by
  intro x hx;rw[z5c,
   z5a (by omega) (by omega),z5a (by omega) (by omega),
   z5a (by omega) (by omega),z5a (by omega) (by omega),
   z5a (by omega) (by omega)]
  have hxc:x=0∨x=1∨x=a∨x=b∨x=c:=by simpa using hx
  simp only[Nat.testBit_or,z5b,Bool.or_eq_false_iff,decide_eq_false_iff_not];exact ⟨⟨⟨⟨⟨⟨⟨z68 ⟨
   by simpa[Nat.mod_eq_of_lt (by omega:0< m)] using f x c 0 0 hx (by simp) (by simp) (by simp) (by omega),
   by simpa[Nat.mod_eq_of_lt (by omega:1< m)] using f x c 0 1 hx (by simp) (by simp) (by simp) (by omega),
   by simpa[Nat.mod_eq_of_lt (by omega:2< m)] using f x c 1 1 hx (by simp) (by simp) (by simp) (by omega)⟩,
   by simpa[Nat.mod_eq_of_lt (by omega:a< m)] using f x c 0 a hx (by simp) (by simp) (by simp) (by omega)⟩,
   f x c 1 a hx (by simp) (by simp) (by simp) (by omega)⟩,
   f x c a a hx (by simp) (by simp) (by simp) (by omega)⟩,
   by simpa[Nat.mod_eq_of_lt (by omega:b< m)] using f x c 0 b hx (by simp) (by simp) (by simp) (by omega)⟩,
   f x c 1 b hx (by simp) (by simp) (by simp) (by omega)⟩,
   f x c a b hx (by simp) (by simp) (by simp) (by omega)⟩,
   f x c b b hx (by simp) (by simp) (by simp) (by omega)⟩
 have h:∀ x y,x∈[0,1,a,b,c]→ y∈[0,1,a,b,c]→ x≠ y→
  (1 <<< ((x+c) % m)) != (1 <<< ((y+c) % m)):=by
  intro x y hx hy hxy;rw[bne_iff_ne];intro l;have j:=congrArg (fun n:ℕ=>n.testBit ((x+c) % m)) l;simp only[z5b,decide_true,true_eq_decide_iff] at j
  exact f x c y c hx (by simp) hy (by simp) (by omega) j
 unfold z16;rw[d];simp only[Bool.not_true,Bool.false_eq_true,ite_false];simp only[Bool.and_eq_true,beq_iff_eq]
 rw[z5a (by omega) hc,z5a (by omega) hc,
  z5a (by omega) hc,z5a hc hc]
 have k:((0+c) % m)=c:=by rw[Nat.zero_add,Nat.mod_eq_of_lt hc]
 refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by simpa only[k] using g 0 (by simp),
  by simpa only[k] using g 1 (by simp)⟩,
  g a (by simp)⟩,g b (by simp)⟩,g c (by simp)⟩,
  by simpa only[k] using h 0 1 (by simp) (by simp) (by omega)⟩,
  by simpa only[k] using h 0 a (by simp) (by simp) (by omega)⟩,
  by simpa only[k] using h 0 b (by simp) (by simp) (by omega)⟩,
  by simpa only[k] using h 0 c (by simp) (by simp) (by omega)⟩,
  by simpa only[k] using h 1 a (by simp) (by simp) (by omega)⟩,
  by simpa only[k] using h 1 b (by simp) (by simp) (by omega)⟩,
  by simpa only[k] using h 1 c (by simp) (by simp) (by omega)⟩,
  h a b (by simp) (by simp) (by omega)⟩,
  h a c (by simp) (by simp) (by omega)⟩,
  h b c (by simp) (by simp) (by omega)⟩
lemma z6d {m x y:ℕ} (hx:x< m) (hy:y< m) (hxy:x≠ y) :
 (x:ZMod m)≠(y:ZMod m):=fun h=>by
 have:=(ZMod.natCast_eq_natCast_iff x y m).mp h
 rw[Nat.ModEq,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at this;exact hxy this
lemma z6e {m:ℕ} (hm:2≤ m) :
 (∀ k,m≤ k→(3:ℕ).testBit k=false)∧
 (∀ k< m,(3:ℕ).testBit k=true↔
  ∃ U⊆({(1:ZMod m)}:Finset (ZMod m)),∑ z∈U,z=(k:ZMod m)):=by
 have ⟨hlt,hiff⟩:=z61 hm;refine ⟨hlt,fun k hk=>(hiff k hk).trans ⟨fun ⟨U,hU,hUs⟩=>?_,fun ⟨U,hU,hUs⟩=>
  ⟨U,hU.trans (by intro z hz;simp at hz ⊢;exact Or.inr hz),hUs⟩⟩⟩
 refine ⟨U.erase 0,fun z hz=>by
  have h0:=Finset.ne_of_mem_erase hz;rcases mem_insert.mp (hU (Finset.mem_of_mem_erase hz)) with rfl | h1
  · exact absurd rfl h0
  · exact h1,by
  by_cases h0:(0:ZMod m)∈U
  · simpa[Finset.sum_erase_eq_sub h0] using hUs
  · rwa [erase_eq_of_notMem h0]⟩
lemma z6f {m:ℕ} [NeZero m] (hm:3≤ m) {A:Finset (ZMod m)}
 (hA:IsValidMod A) {a:ℕ} (ha2:2≤ a) (ha:a< m)
 (h0:(0:ZMod m)∈A) (h1:(1:ZMod m)∈A) (haA:(a:ZMod m)∈A) :
 z17 m a=true:=by
 have b:∀ U V:Finset (ZMod m),U⊆A.erase 0→ V⊆A.erase 0→ ∑ z∈U,z= ∑ z∈V,z→ U=V:=
  fun _ _ hU hV hs=>z1 hA h0 hU hV hs
 have ⟨hm0_lt,hm0_iff⟩:=z6e (by omega:2≤ m)
 have c:({(1:ZMod m)}:Finset (ZMod m))⊆A.erase 0:=by
  intro z hz;simp only[mem_singleton] at hz;subst hz
  exact mem_erase.mpr ⟨by simpa using z6d (m:=m) (by omega:1< m) (by omega:0< m) (by omega),h1⟩
 have d:(a:ZMod m)∈A.erase 0:=mem_erase.mpr ⟨by simpa using z6d (m:=m) ha (by omega:0< m) (by omega),haA⟩
 have e:(a:ZMod m)∉({(1:ZMod m)}:Finset (ZMod m)):=by
  simp only[mem_singleton];simpa using z6d (m:=m) ha (by omega:1< m) (by omega)
 rcases z60 b c d e ha hm0_lt hm0_iff with ⟨m1,hm1,_,_⟩;unfold z17;simp[hm1]
lemma z70 {m:ℕ} [NeZero m] (hm:4≤ m) {A:Finset (ZMod m)}
 (hA:IsValidMod A) {a b:ℕ} (ha2:2≤ a) (hab:a< b) (hb:b< m)
 (h0:(0:ZMod m)∈A) (h1:(1:ZMod m)∈A) (haA:(a:ZMod m)∈A) (hbA:(b:ZMod m)∈A) :
 z18 m a b=true:=by
 have c:∀ U V:Finset (ZMod m),U⊆A.erase 0→ V⊆A.erase 0→ ∑ z∈U,z= ∑ z∈V,z→ U=V:=
  fun _ _ hU hV hs=>z1 hA h0 hU hV hs
 have ⟨hm0_lt,hm0_iff⟩:=z6e (by omega:2≤ m)
 have d:({(1:ZMod m)}:Finset (ZMod m))⊆A.erase 0:=by
  intro z hz;simp only[mem_singleton] at hz;subst hz
  exact mem_erase.mpr ⟨by simpa using z6d (m:=m) (by omega:1< m) (by omega:0< m) (by omega),h1⟩
 have e:(a:ZMod m)∈A.erase 0:=mem_erase.mpr ⟨by simpa using z6d (m:=m) (by omega:a< m) (by omega:0< m) (by omega),haA⟩
 have f:(b:ZMod m)∈A.erase 0:=mem_erase.mpr ⟨by simpa using z6d (m:=m) hb (by omega:0< m) (by omega),hbA⟩
 have g:(a:ZMod m)∉({(1:ZMod m)}:Finset (ZMod m)):=by
  simp only[mem_singleton];simpa using z6d (m:=m) (by omega:a< m) (by omega:1< m) (by omega)
 rcases z60 c d e g (by omega) hm0_lt hm0_iff with ⟨m1,hm1,h1lt,h1iff⟩
 have h:(b:ZMod m)∉insert (a:ZMod m) ({(1:ZMod m)}:Finset (ZMod m)):=by
  simp only[mem_insert,mem_singleton,not_or]
  exact ⟨z6d hb (by omega:a< m) (by omega),by simpa using z6d (m:=m) hb (by omega:1< m) (by omega)⟩
 rcases z60 c (Finset.insert_subset e d) f h hb h1lt h1iff with ⟨m2,hm2,_,_⟩;unfold z18;simp[hm1,hm2]
lemma z71 {m:ℕ} [NeZero m] (hm:5≤ m) {A:Finset (ZMod m)}
 (hA:IsValidMod A) {a b c:ℕ} (ha2:2≤ a) (hab:a< b) (hbc:b< c) (hc:c< m)
 (h0:(0:ZMod m)∈A) (h1:(1:ZMod m)∈A)
 (haA:(a:ZMod m)∈A) (hbA:(b:ZMod m)∈A) (hcA:(c:ZMod m)∈A) :
 z19 m a b c=true:=by
 have d:∀ U V:Finset (ZMod m),U⊆A.erase 0→ V⊆A.erase 0→ ∑ z∈U,z= ∑ z∈V,z→ U=V:=
  fun _ _ hU hV hs=>z1 hA h0 hU hV hs
 have ⟨hm0_lt,hm0_iff⟩:=z6e (by omega:2≤ m)
 have e:({(1:ZMod m)}:Finset (ZMod m))⊆A.erase 0:=by
  intro z hz;simp only[mem_singleton] at hz;subst hz
  exact mem_erase.mpr ⟨by simpa using z6d (m:=m) (by omega:1< m) (by omega:0< m) (by omega),h1⟩
 have f:(a:ZMod m)∈A.erase 0:=mem_erase.mpr ⟨by simpa using z6d (m:=m) (by omega:a< m) (by omega:0< m) (by omega),haA⟩
 have g:(b:ZMod m)∈A.erase 0:=mem_erase.mpr ⟨by simpa using z6d (m:=m) (by omega:b< m) (by omega:0< m) (by omega),hbA⟩
 have h:(c:ZMod m)∈A.erase 0:=mem_erase.mpr ⟨by simpa using z6d (m:=m) hc (by omega:0< m) (by omega),hcA⟩
 have j:(a:ZMod m)∉({(1:ZMod m)}:Finset (ZMod m)):=by
  simp only[mem_singleton];simpa using z6d (m:=m) (by omega:a< m) (by omega:1< m) (by omega)
 rcases z60 d e f j (by omega) hm0_lt hm0_iff with ⟨m1,hm1,h1lt,h1iff⟩;have k:=Finset.insert_subset f e
 have l:(b:ZMod m)∉insert (a:ZMod m) ({(1:ZMod m)}:Finset (ZMod m)):=by
  simp only[mem_insert,mem_singleton,not_or]
  exact ⟨z6d (by omega:b< m) (by omega:a< m) (by omega),
   by simpa using z6d (m:=m) (by omega:b< m) (by omega:1< m) (by omega)⟩
 rcases z60 d k g l (by omega) h1lt h1iff with ⟨m2,hm2,h2lt,h2iff⟩
 have n:(c:ZMod m)∉insert (b:ZMod m) (insert (a:ZMod m) ({(1:ZMod m)}:Finset (ZMod m))):=by
  simp only[mem_insert,mem_singleton,not_or]
  exact ⟨z6d hc (by omega:b< m) (by omega),z6d hc (by omega:a< m) (by omega),
   by simpa using z6d (m:=m) hc (by omega:1< m) (by omega)⟩
 rcases z60 d (Finset.insert_subset g k) h n hc h2lt h2iff with ⟨m3,hm3,_,_⟩;unfold z19;simp[hm1,hm2,hm3]
def z72 (m x:Nat) (pm:Nat):List Nat→ Option Nat
 | []=>z13 m pm x x
 | y :: ys=>match z13 m pm x y with
  | none=>none
  | some pm' =>z72 m x pm' ys
def z73 (m rem:Nat) (chosen:List Nat) (pm sm:Nat):List Nat→ Bool
 | []=>rem != 0
 | x :: xs=>
  if rem== 0 then false
  else
   let keep:=
    if chosen.any (fun y=>Nat.gcd ((x+m - y) % m) m== 1) then true
    else match z72 m x pm chosen with
     | none=>true
     | some pm' =>match z12 m ((1 <<< m) - 1) sm x with
      | none=>true
      | some sm' =>z73 m (rem - 1) (x :: chosen) pm' sm' xs
   keep && z73 m rem chosen pm sm xs
def z74 (m:Nat):List Nat:=
 (List.range m).filter (fun x=>x != 0 && Nat.gcd x m != 1 && (2*x) % m != 0)
def z75 (m r:Nat):Bool:=z73 m (r - 1) [0] 1 1 (z74 m)
lemma z76:z75 6 3=true:=by cbv
lemma z77:z75 10 4=true:=by cbv
lemma z78:z75 12 4=true:=by cbv
lemma z79:z75 14 4=true:=by cbv
lemma z7a:z75 15 4=true:=by cbv
lemma z7b:z75 18 5=true:=by cbv
lemma z7c:z75 20 5=true:=by cbv
lemma z7d:z75 21 5=true:=by cbv
lemma z7e:z75 22 5=true:=by cbv
lemma z7f:z75 24 5=true:=by cbv
lemma z80:z75 26 5=true:=by cbv
lemma z81:z75 28 5=true:=by cbv
lemma z82:z75 30 5=true:=by cbv
lemma z83 {m:ℕ} [NeZero m] {A:Finset (ZMod m)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod m=>2*x) A)
 {x:ℕ} (hx:x< m) (hxA:(x:ZMod m)∈A)
 {chosen:List ℕ} (hch_lt:∀ y∈chosen,y< m) (hch_A:∀ y∈chosen,(y:ZMod m)∈A)
 (hch_nd:chosen.Nodup) (hx_not:x∉chosen)
 {pm:ℕ} (hpm:∀ k< m,pm.testBit k=true→
  ∃ u∈chosen,∃ v∈chosen,(u+v) % m=k) :
 ∃ pm',z72 m x pm chosen=some pm' ∧
  (∀ k< m,pm'.testBit k=true→
   ∃ u∈x :: chosen,∃ v∈x :: chosen,(u+v) % m=k):=by
 have a:=z67 hA hinj (L:=x :: chosen)
  (fun z hz=>by rcases List.mem_cons.mp hz with rfl | h;exact hx;exact hch_lt z h)
  (fun z hz=>by rcases List.mem_cons.mp hz with rfl | h;exact hxA;exact hch_A z h)
 have go:∀ (ys:List ℕ) (cur:ℕ),
  (∀ y∈ys,y∈chosen)→ ys.Nodup→
  (∀ k< m,cur.testBit k=true→
   (∃ u∈chosen,∃ v∈chosen,(u+v) % m=k)∨
   (∃ y∈chosen,y∉ys∧(x+y) % m=k))→
  ∃ pm',z72 m x cur ys=some pm' ∧
   (∀ k< m,pm'.testBit k=true→
    ∃ u∈x :: chosen,∃ v∈x :: chosen,(u+v) % m=k):=by
  intro ys;induction ys with
  | nil=>
   intro cur _ _ hcur
   have b:cur.testBit ((x+x) % m)=false:=by
    cases hb:cur.testBit ((x+x) % m)
    · rfl
    · exfalso
      rcases hcur _ (Nat.mod_lt _ (NeZero.pos m)) hb with ⟨u,hu,v,hv,heq⟩ | ⟨y,hy,_,heq⟩
      · rcases a x (by simp) x (by simp) u (List.mem_cons_of_mem _ hu)
         v (List.mem_cons_of_mem _ hv) heq.symm with ⟨h1,_⟩ | ⟨h1,_⟩
        · exact hx_not (h1 ▸ hu)
        · exact hx_not (h1 ▸ hv)
      · rcases a x (by simp) x (by simp) x (by simp)
         y (List.mem_cons_of_mem _ hy) heq.symm with ⟨_,h2⟩ | ⟨h1,_⟩
        · exact hx_not (h2 ▸ hy)
        · exact hx_not (h1 ▸ hy)
   refine ⟨cur ||| (1 <<< ((x+x) % m)),(z5d hx hx).mpr ⟨b,rfl⟩,
    fun k hk h=>?_⟩
   simp only[Nat.testBit_or,Bool.or_eq_true,z5b,decide_eq_true_eq] at h;rcases h with hc | rfl
   · rcases hcur k hk hc with ⟨u,hu,v,hv,heq⟩ | ⟨y,hy,_,heq⟩
     · exact ⟨u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,heq⟩
     · exact ⟨x,by simp,y,List.mem_cons_of_mem _ hy,heq⟩
   · exact ⟨x,by simp,x,by simp,rfl⟩
  | cons y ys ih=>
   intro cur hys hnd hcur;have c:y∈chosen:=hys y (List.mem_cons_self ..);have d:=List.nodup_cons.mp hnd
   have b:cur.testBit ((x+y) % m)=false:=by
    cases hb:cur.testBit ((x+y) % m)
    · rfl
    · exfalso
      rcases hcur _ (Nat.mod_lt _ (NeZero.pos m)) hb with ⟨u,hu,v,hv,heq⟩ | ⟨z,hz,hznot,heq⟩
      · rcases a x (by simp) y (List.mem_cons_of_mem _ c)
         u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) heq.symm with
         ⟨h1,_⟩ | ⟨h1,_⟩ <;> exact hx_not (h1 ▸ by first | exact hu | exact hv)
      · rcases a x (by simp) y (List.mem_cons_of_mem _ c)
         x (by simp) z (List.mem_cons_of_mem _ hz) heq.symm with ⟨_,h2⟩ | ⟨h1,_⟩
        · exact hznot (h2 ▸ List.mem_cons_self ..)
        · exact hx_not (h1 ▸ hz)
   have e:z13 m cur x y=some (cur ||| (1 <<< ((x+y) % m))):=
    (z5d hx (hch_lt y c)).mpr ⟨b,rfl⟩
   rcases ih (cur ||| (1 <<< ((x+y) % m)))
    (fun z hz=>hys z (List.mem_cons_of_mem _ hz)) d.2
    (fun k hk h=>by
     simp only[Nat.testBit_or,Bool.or_eq_true,z5b,decide_eq_true_eq] at h;rcases h with hc | rfl
     · rcases hcur k hk hc with h1 | ⟨z,hz,hzn,heq⟩
       · exact Or.inl h1
       · exact Or.inr ⟨z,hz,fun hmem=>hzn (List.mem_cons_of_mem _ hmem),heq⟩
     · exact Or.inr ⟨y,c,d.1,rfl⟩) with ⟨pm',hpm',hspec⟩
   exact ⟨pm',by simp[z72,e,hpm'],hspec⟩
 exact go chosen pm (fun _ h=>h) hch_nd (fun k hk h=>Or.inl (hpm k hk h))
lemma z84 {m:ℕ} [NeZero m] {A:Finset (ZMod m)}
 (hA:IsValidMod A) (h0A:(0:ZMod m)∈A) (hinj:Set.InjOn (fun x:ZMod m=>2*x) A)
 (hno_u:∀ x∈A,∀ y∈A,¬ IsUnit (x - y))
 (cand:List ℕ) (chosen:List ℕ) (rem pm sm:ℕ)
 (hch_lt:∀ y∈chosen,y< m) (hch_A:∀ y∈chosen,(y:ZMod m)∈A)
 (hch_nd:chosen.Nodup) (hdisj:∀ x∈cand,x∉chosen) (hc_nd:cand.Nodup)
 (hc_lt:∀ x∈cand,x< m) (hc_nz:∀ x∈cand,x≠0)
 (hpm:∀ k< m,pm.testBit k=true→∃ u∈chosen,∃ v∈chosen,(u+v) % m=k)
 (hsm_lt:∀ k,m≤ k→ sm.testBit k=false)
 (hsm_iff:∀ k< m,sm.testBit k=true↔
  ∃ U⊆((chosen.map (fun y:ℕ=>(y:ZMod m))).toFinset.erase 0),∑ z∈U,z=(k:ZMod m))
 (hpick:∃ S:List ℕ,S.Sublist cand∧S.length=rem∧∀ x∈S,(x:ZMod m)∈A)
 (hok:z73 m rem chosen pm sm cand=true):False:=by
 have a:∀ U V:Finset (ZMod m),U⊆A.erase 0→ V⊆A.erase 0→ ∑ z∈U,z= ∑ z∈V,z→ U=V:=
  fun _ _ hU hV hs=>z1 hA h0A hU hV hs
 induction cand generalizing chosen rem pm sm with
 | nil=>
  rcases hpick with ⟨S,hS,hlen,_⟩;rw[List.sublist_nil.mp hS] at hlen;subst hlen;simp[z73] at hok
 | cons x xs ih=>
  rcases hpick with ⟨S,hS,hlen,hSA⟩;unfold z73 at hok;by_cases ha:rem=0
  · simp[ha] at hok
  · have b:(rem== 0)=false:=beq_eq_false_iff_ne.mpr ha
    simp only[b,Bool.false_eq_true,ite_false,Bool.and_eq_true] at hok;have c:x< m:=hc_lt x (List.mem_cons_self ..);have d:x≠0:=hc_nz x (List.mem_cons_self ..);have e:x∉chosen:=hdisj x (List.mem_cons_self ..);have f:=List.nodup_cons.mp hc_nd;rcases List.sublist_cons_iff.mp hS with hSxs | ⟨S',hSeq,hS' ⟩
    · exact ih chosen rem pm sm hch_lt hch_A hch_nd
       (fun z hz=>hdisj z (List.mem_cons_of_mem _ hz)) f.2
       (fun z hz=>hc_lt z (List.mem_cons_of_mem _ hz))
       (fun z hz=>hc_nz z (List.mem_cons_of_mem _ hz))
       hpm hsm_lt hsm_iff ⟨S,hSxs,hlen,hSA⟩ hok.2
    · rw[hSeq] at hlen hSA;have g:(x:ZMod m)∈A:=hSA x (List.mem_cons_self ..);have j:=hok.1
      have l:chosen.any (fun y=>Nat.gcd ((x+m - y) % m) m== 1)=false:=by
       cases hb:chosen.any (fun y=>Nat.gcd ((x+m - y) % m) m== 1)
       · rfl
       · exfalso
         rcases List.any_eq_true.mp hb with ⟨y,hy,hg⟩;rw[beq_iff_eq] at hg;have n:=hch_A y hy
         have o:(((x+m - y) % m:ℕ):ZMod m)=(x:ZMod m) - (y:ZMod m):=by
          have hy_lt:=hch_lt y hy
          have h1:(((x+m - y) % m:ℕ):ZMod m)=((x+m - y:ℕ):ZMod m):=by
           rw[ZMod.natCast_eq_natCast_iff];exact Nat.mod_modEq _ _
          rw[h1,Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero]
         have p:IsUnit ((x:ZMod m) - (y:ZMod m)):=by
          rw[← o];exact (ZMod.isUnit_iff_coprime _ _).mpr hg
         exact hno_u (x:ZMod m) g (y:ZMod m) n p
      simp only[l,Bool.false_eq_true,ite_false] at j;rcases z83 hA hinj c g hch_lt hch_A hch_nd e hpm with ⟨pm',hpm',hpm'_sp⟩;rw[hpm'] at j;dsimp only at j
      have q:(x:ZMod m)∈A.erase 0:=mem_erase.mpr ⟨by simpa using z6d c (NeZero.pos m) d,g⟩
      have r:(chosen.map (fun y:ℕ=>(y:ZMod m))).toFinset.erase 0⊆A.erase 0:=by
       intro z hz;refine mem_erase.mpr ⟨Finset.ne_of_mem_erase hz,?_⟩;rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_of_mem_erase hz)) with ⟨y,hy,rfl⟩;exact hch_A y hy
      have s:(x:ZMod m)∉(chosen.map (fun y:ℕ=>(y:ZMod m))).toFinset.erase 0:=by
       intro h;rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_of_mem_erase h)) with ⟨y,hy,heq⟩
       have:=(ZMod.natCast_eq_natCast_iff y x m).mp heq
       rw[Nat.ModEq,Nat.mod_eq_of_lt (hch_lt y hy),Nat.mod_eq_of_lt c] at this;exact e (this ▸ hy)
      rcases z60 a r q s c hsm_lt hsm_iff with
       ⟨sm',hsm',hsm'_lt,hsm'_iff⟩
      rw[hsm'] at j;dsimp only at j;have t:((x :: chosen).map (fun y:ℕ=>(y:ZMod m))).toFinset.erase 0=
       insert (x:ZMod m) ((chosen.map (fun y:ℕ=>(y:ZMod m))).toFinset.erase 0):=by
       have w:(x:ZMod m)≠0:=by simpa using z6d c (NeZero.pos m) d
       ext z;simp only[List.map_cons,List.toFinset_cons,mem_erase,mem_insert]
       constructor
       · rintro ⟨hz0,rfl | h⟩;exact Or.inl rfl;exact Or.inr ⟨hz0,h⟩
       · rintro (rfl | ⟨hz0,h⟩);exact ⟨w,Or.inl rfl⟩;exact ⟨hz0,Or.inr h⟩
      exact ih (x :: chosen) (rem - 1) pm' sm'
       (fun z hz=>by rcases List.mem_cons.mp hz with rfl | h;exact c;exact hch_lt z h)
       (fun z hz=>by rcases List.mem_cons.mp hz with rfl | h;exact g;exact hch_A z h)
       (List.nodup_cons.mpr ⟨e,hch_nd⟩)
       (fun z hz hmem=>by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact f.1 hz
        · exact hdisj z (List.mem_cons_of_mem _ hz) h)
       f.2
       (fun z hz=>hc_lt z (List.mem_cons_of_mem _ hz))
       (fun z hz=>hc_nz z (List.mem_cons_of_mem _ hz))
       hpm'_sp hsm'_lt (fun k hk=>by rw[t];exact hsm'_iff k hk)
       ⟨S',hS',by simp[List.length_cons] at hlen;omega,
        fun z hz=>hSA z (List.mem_cons_of_mem _ hz)⟩ j
lemma z85 {m:ℕ} [NeZero m] {A:Finset (ZMod m)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod m=>2*x) A)
 (hr_lo:2≤#A) (hr_hi:#A≤5) (hM_lo:2^(#A - 1)≤ m) (hM_hi:m<2^#A) :
 ∃ a∈A,∃ b∈A,IsUnit (b - a):=by
 by_contra hno;push Not at hno
 obtain ⟨a0,ha0⟩:A.Nonempty:=card_pos.mp (by omega)
 let B:Finset (ZMod m):=A.image (fun x=>x - a0)
 have c:IsValidMod B:=by
  have:=z0 (1:(ZMod m)ˣ) (-a0) hA
  simpa[B,sub_eq_add_neg,add_comm] using this
 have d:Set.InjOn (fun x:ZMod m=>2*x) B:=by
  intro x hx y hy h2;rcases mem_image.mp hx with ⟨x',hx',rfl⟩;rcases mem_image.mp hy with ⟨y',hy',rfl⟩
  have:2*x' =2*y':=by linear_combination h2
  rw[hinj hx' hy' this]
 have e:#B=#A:=card_image_of_injective _ (fun _ _ h=>sub_left_inj.mp h);have f:(0:ZMod m)∈B:=mem_image.mpr ⟨a0,ha0,sub_self a0⟩
 have g:∀ x∈B,∀ y∈B,¬ IsUnit (x - y):=by
  intro x hx y hy;rcases mem_image.mp hx with ⟨x',hx',rfl⟩;rcases mem_image.mp hy with ⟨y',hy',rfl⟩
  have:(x' - a0) - (y' - a0)=x' - y':=by ring
  rw[this];exact hno y' hy' x' hx'
 have j:∀ p:ℕ,p.Prime→ p∣m→(∀ k,0< k→ k< m→¬ Nat.Coprime k m→ p∣k)→ False:=by
  intro p hp hpm hdvd;have l:(B.erase 0).powerset.image (fun U=> ∑ z∈U,z)⊆
   (Finset.range (m / p)).image (fun t:ℕ=>((p*t:ℕ):ZMod m)):=by
   intro z hz;rcases mem_image.mp hz with ⟨U,hU,rfl⟩
   have n:∀ V:Finset (ZMod m),V⊆B.erase 0→ p∣(∑ w∈V,w).val:=by
    intro V hV;induction V using Finset.induction with
    | empty=>simp
    | insert w V hw ih=>
     rw[sum_insert hw];have o:w∈B:=Finset.mem_of_mem_erase (hV (Finset.mem_insert_self _ _));have q:w≠0:=Finset.ne_of_mem_erase (hV (Finset.mem_insert_self _ _));have r:p∣w.val:=hdvd w.val (Nat.pos_of_ne_zero fun h=>q ((ZMod.val_eq_zero w).mp h))
      (ZMod.val_lt w) (fun hc=>g w o 0 f (by
       rw[sub_zero,← ZMod.natCast_zmod_val w];exact (ZMod.isUnit_iff_coprime _ _).mpr hc))
     have s:p∣(∑ v∈V,v).val:=ih (fun v hv=>hV (Finset.mem_insert_of_mem hv));rw[ZMod.val_add];exact Nat.dvd_mod_iff hpm |>.mpr (Nat.dvd_add r s)
   have u:=n U (mem_powerset.mp hU);rcases u with ⟨t,ht⟩;refine mem_image.mpr ⟨t,mem_range.mpr ?_,?_⟩
   · have ha:=ZMod.val_lt (∑ w∈U,w);rw[ht] at ha
     exact (Nat.lt_div_iff_mul_lt' hpm t).mpr (by rw[← ht];exact ZMod.val_lt _)
   · rw[← ht,ZMod.natCast_zmod_val]
  have hb:#((B.erase 0).powerset.image (fun U=> ∑ z∈U,z))=2^(#B - 1):=by
   rw[card_image_of_injOn,Finset.card_powerset,card_erase_of_mem f];intro U hU V hV heq;exact z1 c f (mem_powerset.mp hU) (mem_powerset.mp hV) heq
  have hd:#((Finset.range (m / p)).image (fun t:ℕ=>((p*t:ℕ):ZMod m)))≤ m / p:=
   (Finset.card_image_le).trans (by simp)
  have he:=card_le_card l;rw[hb] at he;have hf:2≤ p:=hp.two_le
  have hh:m / p≤ m / 2:=Nat.div_le_div_left hf (by norm_num)
  have:2^(#B - 1)≤ m / 2:=he.trans (hd.trans hh)
  rw[e] at this
  have hpow2:2^#A=2*2^(#A - 1):=by
   conv_lhs=>rw[show #A=(#A - 1)+1 by omega,pow_succ,mul_comm]
  omega
 have hi:z75 m #B=true→ False:=by
  intro hag
  let S:List ℕ:=((B.erase 0).image ZMod.val).toList
  have hj:S.Nodup:=Finset.nodup_toList _
  have hl:S.length=#B - 1:=by
   rw[Finset.length_toList,
    card_image_of_injOn (fun x _ y _ h=>by
     rw[← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,h]),
    card_erase_of_mem f]
  have hn:∀ x∈S,x∈z74 m:=fun x hx=>by
   rcases mem_image.mp (Finset.mem_toList.mp hx) with ⟨z,hz,rfl⟩;have ho:z∈B:=Finset.mem_of_mem_erase hz;have hq:z≠0:=Finset.ne_of_mem_erase hz;have hpos:0< z.val:=Nat.pos_of_ne_zero fun h=>hq ((ZMod.val_eq_zero z).mp h);have ha:z.val< m:=ZMod.val_lt z
   have hng:Nat.gcd z.val m≠1:=fun hg=>g z ho 0 f (by
    rw[sub_zero,← ZMod.natCast_zmod_val z];exact (ZMod.isUnit_iff_coprime _ _).mpr hg)
   have hu:(2*z.val) % m≠0:=fun h0=>hq (d ho f (by
    have:((2*z.val:ℕ):ZMod m)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
    simpa[Nat.cast_mul,ZMod.natCast_zmod_val] using this))
   simp only[z74,List.mem_filter,List.mem_range,Bool.and_eq_true,bne_iff_ne]
   exact ⟨ha,⟨⟨by omega,hng⟩,hu⟩⟩
  have haa:∃ S':List ℕ,S'.Sublist (z74 m)∧S'.length=#B - 1∧
   ∀ x∈S',(x:ZMod m)∈B:=by
   let S':=(z74 m).filter (fun x=>x∈S)
   refine ⟨S',List.filter_sublist,?_,fun x hx=>?_⟩
   · have hab:S'.Perm S:=(List.perm_ext_iff_of_nodup
      ((List.nodup_range.filter _).filter _) hj).mpr fun x=>by
      simp only[List.mem_filter,decide_eq_true_eq]
      exact ⟨fun h=>h.2,fun h=>⟨by simpa[z74] using hn x h,h⟩⟩
     rw[hab.length_eq,hl]
   · have hxS:=of_decide_eq_true (List.mem_filter.mp hx).2
     rcases mem_image.mp (Finset.mem_toList.mp hxS) with ⟨z,hz,rfl⟩;rw[ZMod.natCast_zmod_val];exact Finset.mem_of_mem_erase hz
  exact z84 c f d g (z74 m) [0] (#B - 1) 1 1
   (by simp;exact NeZero.pos m) (by simpa using f) (by simp)
   (fun x hx=>by
    simp only[z74,List.mem_filter,List.mem_range,Bool.and_eq_true,bne_iff_ne,
     List.mem_singleton] at hx ⊢;exact hx.2.1.1)
   (List.nodup_range.filter _)
   (fun x hx=>by simp only[z74,List.mem_filter,List.mem_range] at hx;exact hx.1)
   (fun x hx=>by simp only[z74,List.mem_filter,List.mem_range,Bool.and_eq_true,bne_iff_ne] at hx;exact hx.2.1.1)
   (fun k hk h=>by
    have hk0:k=0:=by
     by_contra hne
     exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (show 1<2^k by
      calc 1<2^1:=by norm_num
        _≤2^k:=Nat.pow_le_pow_right (by norm_num) (by omega))).symm.trans h)
    exact ⟨0,by simp,0,by simp,by simp[hk0]⟩)
   (fun k hk=>Nat.testBit_lt_two_pow (show 1<2^k by
    have hm2:2≤ m:=le_trans (by norm_num:2≤2^(2 - 1)) (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hM_lo)
    calc 1<2^1:=by norm_num
      _≤2^k:=Nat.pow_le_pow_right (by norm_num) (by omega)))
   (fun k hk=>by
    simp only[List.map_singleton,Nat.cast_zero,List.toFinset_cons,List.toFinset_nil,
     insert_empty_eq,Finset.erase_singleton]
    constructor
    · intro h
      have hk0:k=0:=by
       by_contra hne
       exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (show 1<2^k by
        calc 1<2^1:=by norm_num
          _≤2^k:=Nat.pow_le_pow_right (by norm_num) (by omega))).symm.trans h)
      exact ⟨∅,empty_subset _,by simp[hk0]⟩
    · rintro ⟨U,hU,hUs⟩;have hUe:U=∅:=Finset.subset_empty.mp hU;subst hUe;simp only[sum_empty] at hUs
      have:=(ZMod.natCast_eq_natCast_iff k 0 m).mp (by simpa using hUs.symm)
      rw[Nat.ModEq,Nat.mod_eq_of_lt hk,Nat.zero_mod] at this;subst this;rfl)
   haa hag
 rw[e] at hi
 have hrc:#A=2∨#A=3∨#A=4∨#A=5:=by omega
 rcases hrc with hr | hr | hr | hr
 · have hm:m=2∨m=3:=by rw[hr] at hM_lo hM_hi;omega
   rcases hm with rfl | rfl
   · exact j 2 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;by_contra hnd;exact hc ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm)
   · exact j 3 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;by_contra hnd;exact hc ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm)
 · have hm:m=4∨m=5∨m=6∨m=7:=by rw[hr] at hM_lo hM_hi;omega
   rcases hm with rfl | rfl | rfl | rfl
   · exact j 2 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;by_contra hnd;exact hc (Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm))
   · exact j 5 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;by_contra hnd;exact hc ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm)
   · exact hi (by rw[hr];exact z76)
   · exact j 7 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;by_contra hnd;exact hc ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm)
 · have hm:m=8∨m=9∨m=10∨m=11∨m=12∨m=13∨m=14∨m=15:=by
    rw[hr] at hM_lo hM_hi;omega
   rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact j 2 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;by_contra hnd;exact hc (Nat.Coprime.pow_right 3 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm))
   · exact j 3 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;by_contra hnd;exact hc (Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm))
   · exact hi (by rw[hr];exact z77)
   · exact j 11 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;by_contra hnd;exact hc ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm)
   · exact hi (by rw[hr];exact z78)
   · exact j 13 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;by_contra hnd;exact hc ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm)
   · exact hi (by rw[hr];exact z79)
   · exact hi (by rw[hr];exact z7a)
 · have hm:m∈({16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31}:Finset ℕ):=by
    simp only[mem_insert,mem_singleton];rw[hr] at hM_lo hM_hi;omega
   simp only[mem_insert,mem_singleton] at hm;rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact j 2 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;by_contra hnd;exact hc (Nat.Coprime.pow_right 4 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm))
   · exact j 17 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;exact absurd ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)).symm hc)
   · exact hi (by rw[hr];exact z7b)
   · exact j 19 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;exact absurd ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)).symm hc)
   · exact hi (by rw[hr];exact z7c)
   · exact hi (by rw[hr];exact z7d)
   · exact hi (by rw[hr];exact z7e)
   · exact j 23 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;exact absurd ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)).symm hc)
   · exact hi (by rw[hr];exact z7f)
   · exact j 5 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;by_contra hnd;exact hc (Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm))
   · exact hi (by rw[hr];exact z80)
   · exact j 3 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;by_contra hnd;exact hc (Nat.Coprime.pow_right 3 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm))
   · exact hi (by rw[hr];exact z81)
   · exact j 29 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;exact absurd ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)).symm hc)
   · exact hi (by rw[hr];exact z82)
   · exact j 31 (by norm_num) (by norm_num) (by intro k hk1 hk2 hc;exact absurd ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)).symm hc)
lemma z86 {m:ℕ} [NeZero m] {A:Finset (ZMod m)}
 {L:List ℕ} (hnd:L.Nodup) (hlt:∀ x∈L,x< m)
 (hcard:#A=L.length) (hsub:∀ x∈L,(x:ZMod m)∈A) :
 A=(L.map (fun x:ℕ=>(x:ZMod m))).toFinset:=by
 have a:(L.map (fun x:ℕ=>(x:ZMod m))).Nodup:=hnd.map_on fun x hx y hy heq=>by
  have:=(ZMod.natCast_eq_natCast_iff x y m).mp heq
  rwa [Nat.ModEq,Nat.mod_eq_of_lt (hlt x hx),Nat.mod_eq_of_lt (hlt y hy)] at this
 symm
 refine eq_of_subset_of_card_le ?_ ?_
 · intro z hz;rcases List.mem_map.mp (List.mem_toFinset.mp hz) with ⟨x,hx,rfl⟩;exact hsub x hx
 · rw[List.toFinset_card_of_nodup a,List.length_map,hcard]
lemma z87 {m:ℕ} [NeZero m] {al ws:List ℕ}
 (hok:z20 m al ws=true) {a:ℕ} (ha2:2≤ a) (ha:a< m)
 (hpi:z14 m a=true) (hsi:z17 m a=true)
 (hval:IsValidMod (([0,1,a]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset) :
 a∈al:=by
 unfold z20 at hok;cases hgo:z20.go m al m 2 ws with
 | none=>simp[hgo] at hok
 | some ws' =>
  cases ws' with
  | cons _ _ => simp[hgo] at hok
  | nil=>
   have go:∀ (fuel s:ℕ) (w w':List ℕ),2≤ s→
    z20.go m al fuel s w=some w' →
    ∀ x,s≤ x→ x< min m (s+fuel)→
     z14 m x=true→ z17 m x=true→
     IsValidMod (([0,1,x]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset→ x∈al:=by
    intro fuel;induction fuel with
    | zero=>intro s w w' _ _ x h1 h2;omega
    | succ f ih=>
     intro s w w' hs2 h x h1 h2 hp hs hv;unfold z20.go at h;by_cases b:s≥ m
     · omega
     · simp only[b,ite_false] at h
       by_cases c:(!z14 m s || !z17 m s || al.contains s)=true
       · simp only[c,ite_true] at h
         by_cases d:x=s
         · subst d
           simp only[Bool.or_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_true_eq] at c;rcases c with (h' | h') | h'
           · simp[h'] at hp
           · simp[h'] at hs
           · exact h'
         · exact ih (s+1) w w' (by omega) h x (by omega) (by omega) hp hs hv
       · have hf:=Bool.eq_false_iff.mpr c
         simp only[hf,Bool.false_eq_true,ite_false] at h;cases w with
         | nil=>simp at h
         | cons pk rest=>
          by_cases e:z1a m [0,1,s] pk=true
          · simp only[e,ite_true] at h
            by_cases d:x=s
            · subst d
              exact absurd hv (z62 [0,1,x] pk (by simp)
               (by simp;omega) (by simp;omega) e)
            · exact ih (s+1) rest w' (by omega) h x (by omega) (by omega) hp hs hv
          · simp[e] at h
   exact go m 2 ws [] (by omega) hgo a ha2 (by omega) hpi hsi hval
lemma z88 {m:ℕ} [NeZero m] {al:List (ℕ×ℕ)} {ws:List ℕ}
 (hok:z1f m al ws=true) {a b:ℕ} (ha2:2≤ a) (hab:a< b) (hb:b< m)
 (hpi:z15 m a b=true) (hsi:z18 m a b=true)
 (h2a0:mAdd m a a≠0) (h2a2:mAdd m a a≠2)
 (hval:IsValidMod (([0,1,a,b]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset) :
 (a,b)∈al:=by
 have goB:∀ (sa fuel sb:ℕ) (w w':List ℕ),2≤ sa→ sa< sb→
  z1f.goB m al sa fuel sb w=some w' →
  ∀ y,sb≤ y→ y< min m (sb+fuel)→
   z15 m sa y=true→ z18 m sa y=true→
   IsValidMod (([0,1,sa,y]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset→(sa,y)∈al:=by
  intro sa fuel;induction fuel with
  | zero=>intro sb w w' _ _ _ y h1 h2;omega
  | succ f ih=>
   intro sb w w' hsa hsb h y h1 h2 hp hs hv;unfold z1f.goB at h;by_cases c:sb≥ m
   · omega
   · simp only[c,ite_false] at h
     by_cases d:(!z15 m sa sb || !z18 m sa sb || al.contains (sa,sb))=true
     · simp only[d,ite_true] at h
       by_cases e:y=sb
       · subst e
         simp only[Bool.or_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_true_eq] at d;rcases d with (h' | h') | h'
         · simp[h'] at hp
         · simp[h'] at hs
         · exact h'
       · exact ih (sb+1) w w' hsa (by omega) h y (by omega) (by omega) hp hs hv
     · have hf:=Bool.eq_false_iff.mpr d
       simp only[hf,Bool.false_eq_true,ite_false] at h;cases w with
       | nil=>simp at h
       | cons pk rest=>
        by_cases g:z1a m [0,1,sa,sb] pk=true
        · simp only[g,ite_true] at h
          by_cases e:y=sb
          · subst e
            exact absurd hv (z62 [0,1,sa,y] pk (by simp)
             (by simp;omega) (by simp;omega) g)
          · exact ih (sb+1) rest w' hsa (by omega) h y (by omega) (by omega) hp hs hv
        · simp[g] at h
 have goA:∀ (fuel sa:ℕ) (w w':List ℕ),2≤ sa→
  z1f.goA m al fuel sa w=some w' →
  ∀ x y,sa≤ x→ x< min m (sa+fuel)→ x< y→ y< m→
   mAdd m x x≠0→ mAdd m x x≠2→
   z15 m x y=true→ z18 m x y=true→
   IsValidMod (([0,1,x,y]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset→(x,y)∈al:=by
  intro fuel;induction fuel with
  | zero=>intro sa w w' _ _ x y h1 h2;omega
  | succ f ih=>
   intro sa w w' hsa h x y h1 h2 hxy hym hx0 hx2 hp hs hv;unfold z1f.goA at h;by_cases j:sa≥ m
   · omega
   · simp only[j,ite_false] at h
     by_cases d:(mAdd m sa sa== 0 || mAdd m sa sa== 2)=true
     · simp only[d,ite_true] at h
       by_cases l:x=sa
       · subst l;simp only[Bool.or_eq_true,beq_iff_eq] at d
         rcases d with h0 | h2 <;> contradiction
       · exact ih (sa+1) w w' (by omega) h x y (by omega) (by omega) hxy hym hx0 hx2 hp hs hv
     · have hf:=Bool.eq_false_iff.mpr d
       simp only[hf,Bool.false_eq_true,ite_false] at h;cases hb':z1f.goB m al sa (m - sa) (sa+1) w with
       | none=>simp[hb'] at h
       | some w1=>
        simp only[hb'] at h;by_cases l:x=sa
        · subst l;exact goB x (m - x) (x+1) w w1 hsa (by omega) hb' y (by omega) (by omega) hp hs hv
        · exact ih (sa+1) w1 w' (by omega) h x y (by omega) (by omega) hxy hym hx0 hx2 hp hs hv
 unfold z1f at hok;cases hgo:z1f.goA m al m 2 ws with
 | none=>simp[hgo] at hok
 | some ws' =>
  cases ws' with
  | cons _ _ => simp[hgo] at hok
  | nil=>exact goA m 2 ws [] (by omega) hgo a b ha2 (by omega) hab hb h2a0 h2a2 hpi hsi hval
lemma z89 {m:ℕ} [NeZero m] {al:List (ℕ×ℕ×ℕ)}
 {fuel sa:ℕ} {ws ws':List ℕ} (hsa:2≤ sa)
 (hok:z1d m al fuel sa ws=some ws')
 {a b c:ℕ} (ha1:sa≤ a) (ha2:a< min m (sa+fuel)) (hab:a< b) (hbc:b< c) (hc:c< m)
 (h2a0:mAdd m a a≠0) (h2a2:mAdd m a a≠2)
 (h2b0:mAdd m b b≠0) (h2b2:mAdd m b b≠2) (h2ba:mAdd m b b≠ mAdd m a a)
 (hpi:z16 m a b c=true) (hsi:z19 m a b c=true)
 (hval:IsValidMod (([0,1,a,b,c]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset) :
 (a,b,c)∈al:=by
 have goC:∀ (xa xb fuel sc:ℕ) (w w':List ℕ),2≤ xa→ xa< xb→ xb< sc→
  z1b m al xa xb fuel sc w=some w' →
  ∀ z,sc≤ z→ z< min m (sc+fuel)→
   z16 m xa xb z=true→ z19 m xa xb z=true→
   IsValidMod (([0,1,xa,xb,z]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset→
   (xa,xb,z)∈al:=by
  intro xa xb fuel;induction fuel with
  | zero=>intro sc w w' _ _ _ _ z h1 h2;omega
  | succ f ih=>
   intro sc w w' hxa hxb hsc h z h1 h2 hp hs hv;unfold z1b at h;by_cases d:sc≥ m
   · omega
   · simp only[d,ite_false] at h
     by_cases e:(!z16 m xa xb sc || !z19 m xa xb sc || al.contains (xa,xb,sc))=true
     · simp only[e,ite_true] at h
       by_cases g:z=sc
       · subst g
         simp only[Bool.or_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_true_eq] at e;rcases e with (h' | h') | h'
         · simp[h'] at hp
         · simp[h'] at hs
         · exact h'
       · exact ih (sc+1) w w' hxa hxb (by omega) h z (by omega) (by omega) hp hs hv
     · have hf:=Bool.eq_false_iff.mpr e
       simp only[hf,Bool.false_eq_true,ite_false] at h;cases w with
       | nil=>simp at h
       | cons pk rest=>
        by_cases j:z1a m [0,1,xa,xb,sc] pk=true
        · simp only[j,ite_true] at h
          by_cases g:z=sc
          · subst g
            exact absurd hv (z62 [0,1,xa,xb,z] pk (by simp)
             (by simp;omega) (by simp;omega) j)
          · exact ih (sc+1) rest w' hxa hxb (by omega) h z (by omega) (by omega) hp hs hv
        · simp[j] at h
 have goB:∀ (xa fuel sb:ℕ) (w w':List ℕ),2≤ xa→ xa< sb→
  z1c m al xa fuel sb w=some w' →
  ∀ y z,sb≤ y→ y< min m (sb+fuel)→ y< z→ z< m→
   mAdd m y y≠0→ mAdd m y y≠2→ mAdd m y y≠ mAdd m xa xa→
   z16 m xa y z=true→ z19 m xa y z=true→
   IsValidMod (([0,1,xa,y,z]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset→
   (xa,y,z)∈al:=by
  intro xa fuel;induction fuel with
  | zero=>intro sb w w' _ _ _ y z h1 h2;omega
  | succ f ih=>
   intro sb w w' hxa hsb h y z h1 h2 hyz hzm hy0 hy2 hya hp hs hv;unfold z1c at h;by_cases l:sb≥ m
   · omega
   · simp only[l,ite_false] at h
     by_cases e:(mAdd m sb sb== 0 || mAdd m sb sb== 2 || mAdd m sb sb== mAdd m xa xa)=true
     · simp only[e,ite_true] at h
       by_cases n:y=sb
       · subst n;simp only[Bool.or_eq_true,beq_iff_eq] at e
         rcases e with (h0 | h2) | ha' <;> contradiction
       · exact ih (sb+1) w w' hxa (by omega) h y z (by omega) (by omega) hyz hzm hy0 hy2 hya hp hs hv
     · have hf:=Bool.eq_false_iff.mpr e
       simp only[hf,Bool.false_eq_true,ite_false] at h;cases hc':z1b m al xa sb (m - sb) (sb+1) w with
       | none=>simp[hc'] at h
       | some w1=>
        simp only[hc'] at h;by_cases n:y=sb
        · subst n
          exact goC xa y (m - y) (y+1) w w1 hxa hsb (by omega) hc' z (by omega) (by omega) hp hs hv
        · exact ih (sb+1) w1 w' hxa (by omega) h y z (by omega) (by omega) hyz hzm hy0 hy2 hya hp hs hv
 have goA:∀ (fuel s:ℕ) (w w':List ℕ),2≤ s→
  z1d m al fuel s w=some w' →
  ∀ x y z,s≤ x→ x< min m (s+fuel)→ x< y→ y< z→ z< m→
   mAdd m x x≠0→ mAdd m x x≠2→
   mAdd m y y≠0→ mAdd m y y≠2→ mAdd m y y≠ mAdd m x x→
   z16 m x y z=true→ z19 m x y z=true→
   IsValidMod (([0,1,x,y,z]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset→
   (x,y,z)∈al:=by
  intro fuel;induction fuel with
  | zero=>intro s w w' _ _ x y z h1 h2;omega
  | succ f ih=>
   intro s w w' hs2 h x y z h1 h2 hxy hyz hzm hx0 hx2 hy0 hy2 hya hp hs hv;unfold z1d at h;by_cases o:s≥ m
   · omega
   · simp only[o,ite_false] at h
     by_cases e:(mAdd m s s== 0 || mAdd m s s== 2)=true
     · simp only[e,ite_true] at h
       by_cases p:x=s
       · subst p;simp only[Bool.or_eq_true,beq_iff_eq] at e
         rcases e with h0 | h2 <;> contradiction
       · exact ih (s+1) w w' (by omega) h x y z (by omega) (by omega) hxy hyz hzm hx0 hx2 hy0 hy2 hya hp hs hv
     · have hf:=Bool.eq_false_iff.mpr e
       simp only[hf,Bool.false_eq_true,ite_false] at h;cases hb':z1c m al s (m - s) (s+1) w with
       | none=>simp[hb'] at h
       | some w1=>
        simp only[hb'] at h;by_cases p:x=s
        · subst p
          exact goB x (m - x) (x+1) w w1 hs2 (by omega) hb' y z (by omega) (by omega) hyz hzm hy0 hy2 hya hp hs hv
        · exact ih (s+1) w1 w' (by omega) h x y z (by omega) (by omega) hxy hyz hzm hx0 hx2 hy0 hy2 hya hp hs hv
 exact goA fuel sa ws ws' hsa hok a b c ha1 ha2 hab hbc hc h2a0 h2a2 h2b0 h2b2 h2ba hpi hsi hval
lemma z8a {m:ℕ} [NeZero m] {al:List (ℕ×ℕ×ℕ)} {ws:List ℕ}
 (hok:z1e m al ws=true) {a b c:ℕ} (ha2:2≤ a) (hab:a< b) (hbc:b< c) (hc:c< m)
 (h2a0:mAdd m a a≠0) (h2a2:mAdd m a a≠2)
 (h2b0:mAdd m b b≠0) (h2b2:mAdd m b b≠2) (h2ba:mAdd m b b≠ mAdd m a a)
 (hpi:z16 m a b c=true) (hsi:z19 m a b c=true)
 (hval:IsValidMod (([0,1,a,b,c]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset) :
 (a,b,c)∈al:=by
 unfold z1e at hok;cases hgo:z1d m al m 2 ws with
 | none=>simp[hgo] at hok
 | some ws' =>
  cases ws' with
  | cons _ _ => simp[hgo] at hok
  | nil=>exact z89 (by omega) hgo ha2 (by omega) hab hbc hc h2a0 h2a2 h2b0 h2b2 h2ba hpi hsi hval
lemma r5_chunk_eq {m:ℕ} {al:List (ℕ×ℕ×ℕ)} {f s:ℕ} {ws:List ℕ}
 (h:(match z1d m al f s ws with | some []=>true | _ => false)=true) :
 z1d m al f s ws=some []:=by
 cases hg:z1d m al f s ws with
 | none=>simp[hg] at h
 | some r=>cases r with | nil=>rfl | cons _ _ => simp[hg] at h
lemma z8b {m:ℕ} [NeZero m] {A:Finset (ZMod m)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod m=>2*x) A)
 (hr_lo:2≤#A) (hr_hi:#A≤5) (hM_lo:2^(#A - 1)≤ m) (hM_hi:m<2^#A) :
 ∃ (B:Finset (ZMod m)),z63 A B∧#B=#A∧IsValidMod B∧
  Set.InjOn (fun x:ZMod m=>2*x) B∧(0:ZMod m)∈B∧(1:ZMod m)∈B:=by
 rcases z85 hA hinj hr_lo hr_hi hM_lo hM_hi with ⟨a,ha,b,hb,hu⟩;rcases hu with ⟨u,hu_eq⟩
 let f:ZMod m→ ZMod m:=fun x=>((u⁻¹:(ZMod m)ˣ):ZMod m)*x+(-((u⁻¹:(ZMod m)ˣ):ZMod m)*a)
 let B:Finset (ZMod m):=A.image f
 have c:z63 A B:=⟨u⁻¹,-((u⁻¹:(ZMod m)ˣ):ZMod m)*a,rfl⟩
 have d:Function.Injective f:=fun x y h=>by
  have:((u⁻¹:(ZMod m)ˣ):ZMod m)*x=((u⁻¹:(ZMod m)ˣ):ZMod m)*y:=by
   linear_combination h
  exact (u⁻¹).isUnit.mul_left_cancel this
 have e:IsValidMod B:=by
  convert z0 u⁻¹ (-((u⁻¹:(ZMod m)ˣ):ZMod m)*a) hA using 2
  ext x;dsimp[f];ring
 have g:Set.InjOn (fun x:ZMod m=>2*x) B:=by
  intro x hx y hy h2;rcases mem_image.mp hx with ⟨x',hx',rfl⟩;rcases mem_image.mp hy with ⟨y',hy',rfl⟩
  have:((u⁻¹:(ZMod m)ˣ):ZMod m)*(2*x')=((u⁻¹:(ZMod m)ˣ):ZMod m)*(2*y'):=by
   linear_combination h2
  have j:=(u⁻¹).isUnit.mul_left_cancel this;rw[hinj hx' hy' j]
 have k:(0:ZMod m)∈B:=mem_image.mpr ⟨a,ha,by dsimp[f];ring⟩
 have l:(1:ZMod m)∈B:=mem_image.mpr ⟨b,hb,by
  dsimp[f];have n:b - a=(u:ZMod m):=hu_eq.symm
  calc ((u⁻¹:(ZMod m)ˣ):ZMod m)*b+-((u⁻¹:(ZMod m)ˣ):ZMod m)*a
      =((u⁻¹:(ZMod m)ˣ):ZMod m)*(b - a):=by ring
    _ = ((u⁻¹:(ZMod m)ˣ):ZMod m)*(u:ZMod m):=by rw[n]
    _ = 1:=by simp⟩
 exact ⟨B,c,card_image_of_injective _ d,e,g,k,l⟩
lemma z8c {m:ℕ} [NeZero m] (L R:List ℕ) (u v:ℕ)
 (hcop:Nat.Coprime u m)
 (heq:(R.map (fun x:ℕ=>(((u*x+v) % m:ℕ):ZMod m))).toFinset=
  (L.map (fun x:ℕ=>(x:ZMod m))).toFinset) :
 z63 ((R.map (fun x:ℕ=>(x:ZMod m))).toFinset)
  ((L.map (fun x:ℕ=>(x:ZMod m))).toFinset):=by
 refine ⟨ZMod.unitOfCoprime u hcop,(v:ZMod m),?_⟩;rw[← heq];ext z;simp only[mem_image,List.mem_toFinset,List.mem_map,ZMod.coe_unitOfCoprime]
 constructor
 · rintro ⟨x,hx,rfl⟩;refine ⟨(x:ZMod m),⟨x,hx,rfl⟩,?_⟩
   have:(((u*x+v) % m:ℕ):ZMod m)=((u*x+v:ℕ):ZMod m):=by
    rw[ZMod.natCast_eq_natCast_iff];exact Nat.mod_modEq _ _
   rw[this];push_cast;rfl
 · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩;refine ⟨x,hx,?_⟩
   have:(((u*x+v) % m:ℕ):ZMod m)=((u*x+v:ℕ):ZMod m):=by
    rw[ZMod.natCast_eq_natCast_iff];exact Nat.mod_modEq _ _
   rw[this];push_cast;rfl
lemma z8d {m:ℕ} [NeZero m] (hm:2≤ m) {B:Finset (ZMod m)}
 (h0:(0:ZMod m)∈B) (h1:(1:ZMod m)∈B) :
 #(((B.erase 0).erase 1).image ZMod.val)=#B - 2∧
  ∀ x∈((B.erase 0).erase 1).image ZMod.val,2≤ x∧x< m:=by
 have:Fact (1< m):=⟨by omega⟩
 have a:(1:ZMod m)≠0:=by
  intro h;have:=congrArg ZMod.val h;rw[ZMod.val_one m,ZMod.val_zero] at this;omega
 have hc:#(((B.erase 0).erase 1).image ZMod.val)=#B - 2:=by
  rw[card_image_of_injOn (fun x _ y _ h=>by
   rw[← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,h]),
   card_erase_of_mem (mem_erase.mpr ⟨a,h1⟩),
   card_erase_of_mem h0]
  omega
 refine ⟨hc,fun x hx=>?_⟩;rcases mem_image.mp hx with ⟨z,hz,rfl⟩;have b:z≠1:=Finset.ne_of_mem_erase hz;have c:z≠0:=Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz);have hne0:z.val≠0:=fun h=>c ((ZMod.val_eq_zero z).mp h)
 have hne1:z.val≠1:=fun h=>b (by rw[← ZMod.natCast_zmod_val z,h];simp)
 exact ⟨by omega,ZMod.val_lt z⟩
theorem small_base_class {m:ℕ} [NeZero m] {A:Finset (ZMod m)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod m=>2*x) A)
 (hr_lo:1≤#A) (hr_hi:#A≤5) (hM_hi:m<2^#A) :
 (#A=1∧m=1)∨
 (#A=2∧m=3∧z63 (({0,1}:Finset (ZMod m))) A)∨
 (#A=3∧m=7∧z63 (zb 3 m) A)∨
 (#A=4∧((m=14∧z63 (([0,1,4,6]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset A)∨
  (m=15∧(z63 (([0,1,3,7]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset A∨
   z63 (([0,1,3,10]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset A))))∨
 (#A=5∧m=31∧z63 (([0,1,3,7,15]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset A):=by
 have d:2^(#A - 1)≤ m:=z2 hA
 have e:#A=1∨#A=2∨#A=3∨#A=4∨#A=5:=by omega
 rcases e with hr | hr | hr | hr | hr
 · left;exact ⟨hr,by rw[hr] at d hM_hi;omega⟩
 · right;left
   have f:m=2∨m=3:=by rw[hr] at d hM_hi;omega
   rcases f with rfl | rfl
   · exfalso
     rcases card_eq_two.mp hr with ⟨x,y,hxy,_⟩
     have g:x∈A:=by simp_all
     have j:y∈A:=by simp_all
     have l:(2:ZMod 2)*x=(2:ZMod 2)*y:=by
      have:(2:ZMod 2)=0:=by decide
      simp[this]
     exact hxy (hinj g j l)
   · rcases z8b hA hinj (by omega) (by omega) d hM_hi with ⟨B,hAB,hBc,_,_,h0B,h1B⟩
     have n:B={0,1}:=by
      symm;refine eq_of_subset_of_card_le ?_ ?_
      · intro z hz;simp at hz;rcases hz with rfl | rfl <;> assumption
      · rw[Finset.card_pair (by decide),hBc,hr]
     exact ⟨hr,rfl,z64 (n ▸ hAB)⟩
 · right;right;left
   rcases z8b hA hinj (by omega) (by omega) d hM_hi with ⟨B,hAB,hBc,hBv,hBi,h0B,h1B⟩
   have ⟨hcL,hbL⟩:=z8d (by rw[hr] at d;omega) h0B h1B
   rw[hBc,hr] at hcL;rcases card_eq_one.mp hcL with ⟨a,ha_eq⟩
   have o:a∈((B.erase 0).erase 1).image ZMod.val:=by rw[ha_eq];simp
   have ⟨ha2,ham⟩:=hbL a o
   have p:(a:ZMod m)∈B:=by
    rcases mem_image.mp o with ⟨z,hz,rfl⟩;rw[ZMod.natCast_zmod_val];exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
   have n:B=(([0,1,a]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset:=
    z86 (by simp;omega) (by simp;omega) (by simp[hBc,hr])
     (by intro x hx;simp at hx;rcases hx with rfl | rfl | rfl <;> simpa)
   have q:=z6a (by omega) hBv hBi ha2 ham h0B h1B p
   have r:=z6f (by omega) hBv ha2 ham h0B h1B p
   have s:=n ▸ hBv
   have t:m=4∨m=5∨m=6∨m=7:=by rw[hr] at d hM_hi;omega
   rcases t with rfl | rfl | rfl | rfl
   · exact absurd (z87 z21 ha2 ham q r s) (by simp)
   · exact absurd (z87 z22 ha2 ham q r s) (by simp)
   · exact absurd (z87 z23 ha2 ham q r s) (by simp)
   · have u:=z87 z24 ha2 ham q r s;simp only[List.mem_cons,List.not_mem_nil,or_false] at u
     have v:zb 3 7=(([1,2,4]:List ℕ).map (fun k:ℕ=>(k:ZMod 7))).toFinset:=by
      decide
     refine ⟨hr,rfl,?_⟩;rw[v];have w:z63 (([1,2,4]:List ℕ).map (fun k:ℕ=>(k:ZMod 7))).toFinset
      (([0,1,3]:List ℕ).map (fun k:ℕ=>(k:ZMod 7))).toFinset:=
      z8c [0,1,3] [1,2,4] 1 6 (by decide) (by decide)
     rcases u with rfl | rfl
     · exact z65 w (z64 (n ▸ hAB))
     · exact z65 w (z65 (z8c [0,1,5] [0,1,3] 3 5 (by decide) (by decide))
        (z64 (n ▸ hAB)))
 · right;right;right;left
   rcases z8b hA hinj (by omega) (by omega) d hM_hi with ⟨B,hAB,hBc,hBv,hBi,h0B,h1B⟩
   have ⟨hcL,hbL⟩:=z8d (by rw[hr] at d;omega) h0B h1B
   rw[hBc,hr] at hcL;rcases card_eq_two.mp hcL with ⟨x,y,hxy,hxy_eq⟩
   generalize ha_def:min x y=a
   generalize hb_def:max x y=b
   have hc:a< b:=by rw[← ha_def,← hb_def];exact min_lt_max.mpr hxy
   have hd:a∈((B.erase 0).erase 1).image ZMod.val:=by
    rw[hxy_eq,← ha_def];rcases min_choice x y with h | h <;> simp[h]
   have hf:b∈((B.erase 0).erase 1).image ZMod.val:=by
    rw[hxy_eq,← hb_def];rcases max_choice x y with h | h <;> simp[h]
   have ⟨ha2,ham⟩:=hbL a hd;have ⟨_,hbm⟩:=hbL b hf
   have p:(a:ZMod m)∈B:=by
    rcases mem_image.mp hd with ⟨z,hz,hzv⟩;rw[← hzv,ZMod.natCast_zmod_val];exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
   have hg:(b:ZMod m)∈B:=by
    rcases mem_image.mp hf with ⟨z,hz,hzv⟩;rw[← hzv,ZMod.natCast_zmod_val];exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
   have n:B=(([0,1,a,b]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset:=
    z86 (by simp;omega) (by simp;omega) (by simp[hBc,hr])
     (by intro k hk;simp at hk;rcases hk with rfl | rfl | rfl | rfl <;> simpa)
   have q:=z6b (by omega) hBv hBi ha2 hc hbm h0B h1B p hg
   have r:=z70 (by omega) hBv ha2 hc hbm h0B h1B p hg
   have hh:mAdd m a a≠0:=by
    rw[z5a ham ham];intro h0
    have hi:=hBi p h0B (show (2:ZMod m)*(a:ZMod m)=(2:ZMod m)*0 by
     rw[mul_zero,← Nat.cast_two,← Nat.cast_mul,ZMod.natCast_eq_zero_iff];simpa[two_mul] using Nat.dvd_of_mod_eq_zero h0)
    have hv:=congrArg ZMod.val hi;rw[ZMod.val_natCast_of_lt ham,ZMod.val_zero] at hv;omega
   have hj:mAdd m a a≠2:=by
    rw[z5a ham ham];intro h2
    have hl:(2:ZMod m)*(a:ZMod m)=(2:ZMod m)*(1:ZMod m):=by
     have:=z66 (m:=m) a a;rw[h2] at this
     have:(a:ZMod m)+(a:ZMod m)=(2:ZMod m):=by simpa using this.symm
     linear_combination this
    have hm:=hBi p h1B hl
    have:Fact (1< m):=⟨by omega⟩
    have hv:=congrArg ZMod.val hm;rw[ZMod.val_natCast_of_lt ham,ZMod.val_one m] at hv;omega
   have s:=n ▸ hBv
   have t:m=8∨m=9∨m=10∨m=11∨m=12∨m=13∨m=14∨m=15:=by
    rw[hr] at d hM_hi;omega
   rcases t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact absurd (z88 z25 ha2 hc hbm q r hh hj s) (by simp)
   · exact absurd (z88 z26 ha2 hc hbm q r hh hj s) (by simp)
   · exact absurd (z88 z27 ha2 hc hbm q r hh hj s) (by simp)
   · exact absurd (z88 z28 ha2 hc hbm q r hh hj s) (by simp)
   · exact absurd (z88 z29 ha2 hc hbm q r hh hj s) (by simp)
   · exact absurd (z88 z2a ha2 hc hbm q r hh hj s) (by simp)
   · have hn:=z88 z2b ha2 hc hbm q r hh hj s
     simp only[List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hn;refine ⟨hr,Or.inl ⟨rfl,?_⟩⟩;rcases hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · exact z64 (n ▸ hAB)
     · exact z65 (z8c [0,1,9,11] [0,1,4,6] 3 11 (by decide) (by decide))
        (z64 (n ▸ hAB))
   · have hn:=z88 z2c ha2 hc hbm q r hh hj s
     simp only[List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hn;refine ⟨hr,Or.inr ⟨rfl,?_⟩⟩;rcases hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · exact Or.inl (z64 (n ▸ hAB))
     · exact Or.inr (z64 (n ▸ hAB))
     · exact Or.inr (z65 (z8c [0,1,4,6] [0,1,3,10] 13 6 (by decide) (by decide)) (z64 (n ▸ hAB)))
     · exact Or.inr (z65 (z8c [0,1,4,9] [0,1,3,10] 7 9 (by decide) (by decide)) (z64 (n ▸ hAB)))
     · exact Or.inr (z65 (z8c [0,1,6,13] [0,1,3,10] 14 1 (by decide) (by decide)) (z64 (n ▸ hAB)))
     · exact Or.inr (z65 (z8c [0,1,7,12] [0,1,3,10] 8 7 (by decide) (by decide)) (z64 (n ▸ hAB)))
     · exact Or.inl (z65 (z8c [0,1,9,13] [0,1,3,7] 7 9 (by decide) (by decide)) (z64 (n ▸ hAB)))
     · exact Or.inr (z65 (z8c [0,1,10,12] [0,1,3,10] 2 10 (by decide) (by decide)) (z64 (n ▸ hAB)))
 · right;right;right;right
   rcases z8b hA hinj (by omega) (by omega) d hM_hi with ⟨B,hAB,hBc,hBv,hBi,h0B,h1B⟩
   have ⟨hcL,hbL⟩:=z8d (by rw[hr] at d;omega) h0B h1B
   rw[hBc,hr] at hcL
   let S:=(((B.erase 0).erase 1).image ZMod.val).toList.mergeSort (·≤·)
   have ho:S.length=3:=by simp[S,hcL]
   have hq:S.Nodup:=((List.mergeSort_perm _ _).nodup_iff).mpr (Finset.nodup_toList _)
   have hs:S.Pairwise (·≤·):=by
    have hp:=List.pairwise_mergeSort (le:=fun a b:ℕ=>decide (a≤ b))
     (by intro x y z h1 h2;simp only[decide_eq_true_eq] at h1 h2 ⊢;exact le_trans h1 h2)
     (by intro x y;simp only[Bool.or_eq_true,decide_eq_true_eq];exact le_total x y)
     (((B.erase 0).erase 1).image ZMod.val).toList
    exact hp.imp (fun h=>of_decide_eq_true h)
   rcases List.length_eq_three.mp ho with ⟨a,b,c,hSeq⟩;rw[hSeq] at hq hs
   have hc:a< b:=by
    have h1:=(List.pairwise_cons.mp hs).1 b (by simp only[List.mem_cons,true_or])
    have h2:=(List.nodup_cons.mp hq).1
    have:a≠ b:=fun he=>h2 (by simp[he])
    omega
   have ht:b< c:=by
    have h1:=(List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp)
    have h2:=(List.nodup_cons.mp (List.nodup_cons.mp hq).2).1
    have:b≠ c:=fun he=>h2 (by simp[he])
    omega
   have hu:∀ k∈[a,b,c],k∈((B.erase 0).erase 1).image ZMod.val:=fun k hk=>by
    have hkS:k∈S:=by rw[hSeq];exact hk
    exact Finset.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp hkS)
   have ⟨ha2,ham⟩:=hbL a (hu a (by simp))
   have ⟨_,hbm⟩:=hbL b (hu b (by simp))
   have ⟨_,hcm⟩:=hbL c (hu c (by simp))
   have hy:∀ k∈[a,b,c],(k:ZMod m)∈B:=fun k hk=>by
    rcases mem_image.mp (hu k hk) with ⟨z,hz,rfl⟩;rw[ZMod.natCast_zmod_val];exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
   have p:=hy a (by simp);have hg:=hy b (by simp);have hcB:=hy c (by simp)
   have n:B=(([0,1,a,b,c]:List ℕ).map (fun k:ℕ=>(k:ZMod m))).toFinset:=
    z86 (by simp;omega) (by simp;omega) (by simp[hBc,hr])
     (by intro k hk;simp at hk;rcases hk with rfl | rfl | rfl | rfl | rfl <;> simpa)
   have q:=z6c (by omega) hBv hBi ha2 hc ht hcm h0B h1B p hg hcB
   have r:=z71 (by omega) hBv ha2 hc ht hcm h0B h1B p hg hcB
   have hac:∀ k,2≤ k→ k< m→(k:ZMod m)∈B→ mAdd m k k≠0:=fun k hk2 hkm hkB=>by
    rw[z5a hkm hkm];intro h0
    have hi:=hBi hkB h0B (show (2:ZMod m)*(k:ZMod m)=(2:ZMod m)*0 by
     rw[mul_zero,← Nat.cast_two,← Nat.cast_mul,ZMod.natCast_eq_zero_iff];simpa[two_mul] using Nat.dvd_of_mod_eq_zero h0)
    have hv:=congrArg ZMod.val hi;rw[ZMod.val_natCast_of_lt hkm,ZMod.val_zero] at hv;omega
   have had:∀ k,2≤ k→ k< m→(k:ZMod m)∈B→ mAdd m k k≠2:=fun k hk2 hkm hkB=>by
    rw[z5a hkm hkm];intro h2
    have hl:(2:ZMod m)*(k:ZMod m)=(2:ZMod m)*(1:ZMod m):=by
     have:=z66 (m:=m) k k;rw[h2] at this
     have:(k:ZMod m)+(k:ZMod m)=(2:ZMod m):=by simpa using this.symm
     linear_combination this
    have hm:=hBi hkB h1B hl
    have:Fact (1< m):=⟨by omega⟩
    have hv:=congrArg ZMod.val hm;rw[ZMod.val_natCast_of_lt hkm,ZMod.val_one m] at hv;omega
   have hh:=hac a ha2 ham p;have hj:=had a ha2 ham p
   have hae:=hac b (by omega) hbm hg
   have haf:=had b (by omega) hbm hg
   have hag:mAdd m b b≠ mAdd m a a:=by
    rw[z5a hbm hbm,z5a ham ham];intro heq
    have hl:(2:ZMod m)*(b:ZMod m)=(2:ZMod m)*(a:ZMod m):=by
     have hb':=z66 (m:=m) b b;have ha':=z66 (m:=m) a a;rw[heq] at hb';linear_combination -hb' +ha'
    have:=hBi hg p hl
    have:=congrArg ZMod.val this
    rw[ZMod.val_natCast_of_lt hbm,ZMod.val_natCast_of_lt ham] at this;omega
   have s:=n ▸ hBv
   have t:m∈({16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31}:Finset ℕ):=by
    simp only[mem_insert,mem_singleton];rw[hr] at d hM_hi;omega
   simp only[mem_insert,mem_singleton] at t;rcases t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact absurd (z8a z2d ha2 hc ht hcm hh hj hae haf hag q r s) (by simp)
   · exact absurd (z8a z2e ha2 hc ht hcm hh hj hae haf hag q r s) (by simp)
   · exact absurd (z8a z2f ha2 hc ht hcm hh hj hae haf hag q r s) (by simp)
   · exact absurd (z8a z30 ha2 hc ht hcm hh hj hae haf hag q r s) (by simp)
   · exact absurd (z8a z31 ha2 hc ht hcm hh hj hae haf hag q r s) (by simp)
   · exact absurd (z8a z32 ha2 hc ht hcm hh hj hae haf hag q r s) (by simp)
   · exact absurd (z8a z33 ha2 hc ht hcm hh hj hae haf hag q r s) (by simp)
   · exact absurd (z8a z34 ha2 hc ht hcm hh hj hae haf hag q r s) (by simp)
   · exact absurd (z8a z35 ha2 hc ht hcm hh hj hae haf hag q r s) (by simp)
   · exact absurd (z8a z36 ha2 hc ht hcm hh hj hae haf hag q r s) (by simp)
   · exact absurd (z8a z37 ha2 hc ht hcm hh hj hae haf hag q r s) (by simp)
   · exfalso
     by_cases h1:a<7
     · exact List.not_mem_nil (z89 (fuel:=5) (sa:=2) (by omega) (by have h:=z38;split at h;assumption;cases h) ha2 (by omega) hc ht hcm hh hj hae haf hag q r s)
     · by_cases h2:a<13
       · exact List.not_mem_nil (z89 (fuel:=6) (sa:=7) (by omega) (by have h:=z39;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s)
       · by_cases h3:a<20
         · exact List.not_mem_nil (z89 (fuel:=7) (sa:=13) (by omega) (by have h:=z3a;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s)
         · exact List.not_mem_nil (z89 (fuel:=7) (sa:=20) (by omega) (by have h:=z3b;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s)
   · exact absurd (z8a z3c ha2 hc ht hcm hh hj hae haf hag q r s) (by simp)
   · exfalso
     by_cases h1:a<7
     · exact List.not_mem_nil (z89 (fuel:=5) (sa:=2) (by omega) (by have h:=z3d;split at h;assumption;cases h) ha2 (by omega) hc ht hcm hh hj hae haf hag q r s)
     · by_cases h2:a<13
       · exact List.not_mem_nil (z89 (fuel:=6) (sa:=7) (by omega) (by have h:=z3e;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s)
       · by_cases h3:a<20
         · exact List.not_mem_nil (z89 (fuel:=7) (sa:=13) (by omega) (by have h:=z3f;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s)
         · exact List.not_mem_nil (z89 (fuel:=9) (sa:=20) (by omega) (by have h:=z40;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s)
   · exfalso
     by_cases h1:a<7
     · exact List.not_mem_nil (z89 (fuel:=5) (sa:=2) (by omega) (by have h:=z41;split at h;assumption;cases h) ha2 (by omega) hc ht hcm hh hj hae haf hag q r s)
     · by_cases h2:a<13
       · exact List.not_mem_nil (z89 (fuel:=6) (sa:=7) (by omega) (by have h:=z42;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s)
       · by_cases h3:a<20
         · exact List.not_mem_nil (z89 (fuel:=7) (sa:=13) (by omega) (by have h:=z43;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s)
         · exact List.not_mem_nil (z89 (fuel:=10) (sa:=20) (by omega) (by have h:=z44;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s)
   · have hn:(a,b,c)∈([(3,7,15),(5,21,23),(9,11,27),(17,25,29)]:List (ℕ×ℕ×ℕ)):=by
      by_cases h1:a<4
      · exact z89 (fuel:=2) (sa:=2) (by omega) (by have h:=z45;split at h;assumption;cases h) ha2 (by omega) hc ht hcm hh hj hae haf hag q r s
      · by_cases h2:a<6
        · exact z89 (fuel:=2) (sa:=4) (by omega) (by have h:=z46;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s
        · by_cases h3:a<8
          · exact z89 (fuel:=2) (sa:=6) (by omega) (by have h:=z47;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s
          · by_cases h4:a<11
            · exact z89 (fuel:=3) (sa:=8) (by omega) (by have h:=z48;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s
            · by_cases h5:a<15
              · exact z89 (fuel:=4) (sa:=11) (by omega) (by have h:=z49;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s
              · by_cases h6:a<20
                · exact z89 (fuel:=5) (sa:=15) (by omega) (by have h:=z4a;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s
                · exact z89 (fuel:=11) (sa:=20) (by omega) (by have h:=z4b;split at h;assumption;cases h) (by omega) (by omega) hc ht hcm hh hj hae haf hag q r s
     simp only[List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hn;refine ⟨hr,rfl,?_⟩;rcases hn with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
     · exact z64 (n ▸ hAB)
     · exact z65 (z8c [0,1,5,21,23] [0,1,3,7,15] 11 21 (by decide) (by decide)) (z64 (n ▸ hAB))
     · exact z65 (z8c [0,1,9,11,27] [0,1,3,7,15] 5 27 (by decide) (by decide)) (z64 (n ▸ hAB))
     · exact z65 (z8c [0,1,17,25,29] [0,1,3,7,15] 15 17 (by decide) (by decide)) (z64 (n ▸ hAB))
lemma z8e {h sp mask:ℕ} :
 ∀ (n bit:ℕ) (xs:List ℕ),xs.Nodup→(∀ x∈xs,x< h)→
  (∀ y∈z4c.go h sp mask n bit xs,y<2*h∧y % h∈xs)∧
  (z4c.go h sp mask n bit xs).Nodup∧
  (sp< n→ n≤ xs.length→(z4c.go h sp mask n bit xs).length=n+1):=by
 intro n;induction n with
 | zero=>intro bit xs _ _;simp[z4c.go]
 | succ i ih=>
  intro bit xs hnd hlt;cases xs with
  | nil=>simp[z4c.go]
  | cons x xs' =>
   have a:=List.nodup_cons.mp hnd;have hx:x< h:=hlt x (List.mem_cons_self ..);have c:∀ z∈xs',z< h:=fun z hz=>hlt z (List.mem_cons_of_mem _ hz);unfold z4c.go;by_cases hi:i=sp
   · subst hi
     simp only[beq_self_eq_true,ite_true];rcases ih bit xs' a.2 c with ⟨hmem_r,hnd_r,_⟩;have d:∀ (k b:ℕ) (ys:List ℕ),k≤ ys.length→ i≥ k→
      (z4c.go h i mask k b ys).length=k:=by
      intro k;induction k with
      | zero=>intro _ _ _ _;rfl
      | succ k' ihk=>
       intro b ys hle hge;cases ys with
       | nil=>simp at hle
       | cons z zs=>
        unfold z4c.go
        have e:(k' == i)=false:=beq_eq_false_iff_ne.mpr (by omega)
        simp only[e,Bool.false_eq_true,ite_false,List.length_cons]
        exact congrArg (·+1) (ihk (b+1) zs (by simp at hle;omega) (by omega))
     have f:x∉z4c.go h i mask i bit xs':=fun hm=>
      a.1 (by simpa[Nat.mod_eq_of_lt hx] using (hmem_r x hm).2)
     have g:x+h∉z4c.go h i mask i bit xs':=fun hm=>
      a.1 (by simpa[Nat.add_mod_right,Nat.mod_eq_of_lt hx] using (hmem_r (x+h) hm).2)
     refine ⟨fun y hy=>?_,List.nodup_cons.mpr ⟨by
      simp only[List.mem_cons,not_or];have hpos_h:0< h:=Nat.lt_of_le_of_lt (Nat.zero_le x) hx
      exact ⟨by omega,f⟩,
      List.nodup_cons.mpr ⟨g,hnd_r⟩⟩,fun _ hlen=>by
       simp only[List.length_cons]
       have:=d i bit xs' (by simp at hlen;omega) (by omega)
       rw[this]⟩
     rcases List.mem_cons.mp hy with rfl | hy1
     · exact ⟨by omega,by simp[Nat.mod_eq_of_lt hx]⟩
     · rcases List.mem_cons.mp hy1 with rfl | hy2
       · exact ⟨by omega,by simp[Nat.add_mod_right,Nat.mod_eq_of_lt hx]⟩
       · exact ⟨(hmem_r y hy2).1,List.mem_cons_of_mem _ (hmem_r y hy2).2⟩
   · have j:(i== sp)=false:=beq_eq_false_iff_ne.mpr hi
     simp only[j,Bool.false_eq_true,ite_false];rcases ih (bit+1) xs' a.2 c with ⟨hmem_r,hnd_r,d⟩
     set v:=if (mask &&& (1 <<< bit)) != 0 then x+h else x
     have l:v<2*h:=by dsimp[v];split_ifs <;> omega
     have m:v % h=x:=by
      dsimp[v];split_ifs <;> simp[Nat.add_mod_right,Nat.mod_eq_of_lt hx]
     refine ⟨fun y hy=>?_,
      List.nodup_cons.mpr ⟨fun hm=>a.1 (m ▸ (hmem_r v hm).2),hnd_r⟩,
      fun hsp hlen=>by
       simp only[List.length_cons]
       have:=d (by omega) (by simp at hlen;omega)
       rw[this]⟩
     rcases List.mem_cons.mp hy with rfl | hy'
     · exact ⟨l,m ▸ List.mem_cons_self ..⟩
     · exact ⟨(hmem_r y hy').1,List.mem_cons_of_mem _ (hmem_r y hy').2⟩
lemma z8f {h sp m1 m2:ℕ} :
 ∀ (n bit:ℕ) (xs:List ℕ),
  (∀ k,bit≤ k→ m1.testBit k=m2.testBit k)→
  z4c.go h sp m1 n bit xs=z4c.go h sp m2 n bit xs:=by
 intro n;induction n with
 | zero=>intro _ _ _;rfl
 | succ i ih=>
  intro bit xs hagree;cases xs with
  | nil=>rfl
  | cons x xs' =>
   unfold z4c.go;by_cases hi:i=sp
   · subst hi;simp only[beq_self_eq_true,ite_true];exact congrArg (fun t=>x :: (x+h) :: t) (ih bit xs' hagree)
   · have a:(i== sp)=false:=beq_eq_false_iff_ne.mpr hi;simp only[a,Bool.false_eq_true,ite_false]
     have b:(m1 &&& (1 <<< bit)) != 0↔(m2 &&& (1 <<< bit)) != 0:=by
      simp only[bne_iff_ne,ne_eq,z5c,hagree bit le_rfl]
     rw[ih (bit+1) xs' (fun k hk=>hagree k (by omega))];by_cases h1:((m1 &&& (1 <<< bit)) != 0)=true
     · simp[h1,b.mp h1]
     · have c:=Bool.eq_false_iff.mpr h1;have d:=Bool.eq_false_iff.mpr (mt b.mpr h1);simp[c,d]
lemma z90 {h:ℕ} (C:Finset (ZMod (2*h))) :
 ∀ (n bit:ℕ) (xs:List ℕ) (sp:ℕ),
  (hlen:xs.length=n)→
  (∀ (idx:ℕ) (hidx:idx< n),
   let x:=xs[idx]' (by omega)
   if n - 1 - idx=sp then (x:ZMod (2*h))∈C∧((x+h:ℕ):ZMod (2*h))∈C
   else (x:ZMod (2*h))∈C∨((x+h:ℕ):ZMod (2*h))∈C)→
  ∃ mask:ℕ,(∀ k,k< bit→ mask.testBit k=false)∧
   (∀ k,bit+n≤ k→ mask.testBit k=false)∧
   (sp< n→∀ k,bit+n - 1≤ k→ mask.testBit k=false)∧
   (∀ y∈z4c.go h sp mask n bit xs,(y:ZMod (2*h))∈C):=by
 intro n;induction n with
 | zero=>
  intro bit xs sp _ _
  exact ⟨0,fun k _ => by simp,fun k _ => by simp,fun h=>by omega,fun y hy=>by simp[z4c.go] at hy⟩
 | succ i ih=>
  intro bit xs sp hlen hmem;cases xs with
  | nil=>simp at hlen
  | cons x xs' =>
   have a:xs'.length=i:=by simp at hlen;omega
   have b:=hmem 0 (by omega)
   simp only[List.getElem_cons_zero,Nat.add_sub_cancel,Nat.sub_zero] at b;have c:∀ (idx:ℕ) (hidx:idx< i),
    let z:=xs'[idx]' (by omega)
    if i - 1 - idx=sp then (z:ZMod (2*h))∈C∧((z+h:ℕ):ZMod (2*h))∈C
    else (z:ZMod (2*h))∈C∨((z+h:ℕ):ZMod (2*h))∈C:=by
    intro idx hidx
    have:=hmem (idx+1) (by omega)
    simpa[show i - (idx+1)=i - 1 - idx by omega] using this
   by_cases hi:i=sp
   · subst hi;simp only[ite_true] at b
     rcases ih bit xs' i a c with ⟨mask,hlo,hhi,_,hsub⟩
     refine ⟨mask,hlo,fun k hk=>hhi k (by omega),fun _ k hk=>hhi k (by omega),fun y hy=>?_⟩;unfold z4c.go at hy;simp only[beq_self_eq_true,ite_true,List.mem_cons] at hy;rcases hy with rfl | rfl | hy'
     · exact b.1
     · exact b.2
     · exact hsub y hy'
   · simp only[hi,ite_false] at b
     rcases ih (bit+1) xs' sp a c with ⟨m0,hlo,hhi,hhi_sp,hsub⟩
     let useHi:Bool:=!(decide ((x:ZMod (2*h))∈C))
     let mask:ℕ:=if useHi then (1 <<< bit) ||| m0 else m0
     have d:∀ k,bit+1≤ k→ mask.testBit k=m0.testBit k:=fun k hk=>by
      dsimp[mask];split_ifs
      · rw[Nat.testBit_or,z5b,decide_eq_false (by omega),Bool.false_or]
      · rfl
     have e:((mask &&& (1 <<< bit)) != 0)=useHi:=by
      cases hu:useHi
      · have:mask=m0:=by simp[mask,hu]
        rw[this,bne_eq_false_iff_eq,z5c]
        exact hlo bit (by omega)
      · have:mask=(1 <<< bit) ||| m0:=by simp[mask,hu]
        rw[this,bne_iff_ne,ne_eq,z5c];simp[Nat.testBit_or]
     refine ⟨mask,
      fun k hk=>by
       dsimp[mask];split_ifs
       · rw[Nat.testBit_or,z5b,decide_eq_false (by omega),Bool.false_or]
         exact hlo k (by omega)
       · exact hlo k (by omega),
      fun k hk=>by
       rw[d k (by omega)];exact hhi k (by omega),
      fun hsp k hk=>by
       rw[d k (by omega)];exact hhi_sp (by omega) k (by omega),
      fun y hy=>?_⟩
     unfold z4c.go at hy;have f:(i== sp)=false:=beq_eq_false_iff_ne.mpr hi;simp only[f,Bool.false_eq_true,ite_false,List.mem_cons] at hy;rcases hy with rfl | hy'
     · rw[e];dsimp[useHi]
       by_cases g:(x:ZMod (2*h))∈C
       · simp[g]
       · simp only[g,decide_false,Bool.not_false,ite_true];exact b.resolve_left g
     · rw[z8f i (bit+1) xs' d] at hy';exact hsub y hy'
lemma z91 {h:ℕ} [NeZero (2*h)] (_hh:0< h)
 {B:List ℕ} (hB_nd:B.Nodup) (hB_lt:∀ x∈B,x< h)
 {C:Finset (ZMod (2*h))} (hC_card:#C=B.length+1)
 {sp:ℕ} (hsp:sp< B.length)
 (hmem:∀ (idx:ℕ) (hidx:idx< B.length),
  let x:=B[idx]'hidx
  if B.length - 1 - idx=sp then (x:ZMod (2*h))∈C∧((x+h:ℕ):ZMod (2*h))∈C
  else (x:ZMod (2*h))∈C∨((x+h:ℕ):ZMod (2*h))∈C) :
 ∃ mask<2^(B.length - 1),
  C=((z4c B h sp mask).map (fun y:ℕ=>(y:ZMod (2*h)))).toFinset:=by
 rcases z90 C B.length 0 B sp rfl hmem with ⟨mask,_,_,hhi_sp,hsub⟩
 have a:mask<2^(B.length - 1):=by
  by_contra hge;push Not at hge
  let q:=mask / 2^(B.length - 1)
  have hq:0< q:=Nat.div_pos hge (by positivity)
  have ht:mask.testBit (B.length - 1+Nat.log 2 q)=true:=by
   rw[Nat.testBit_eq_decide_div_mod_eq,Nat.pow_add,← Nat.div_div_eq_div_mul];change decide ((q / 2^Nat.log 2 q) % 2=1)=true;have h1:2^Nat.log 2 q≤ q:=Nat.pow_log_le_self 2 hq.ne'
   have h2:q<2^(Nat.log 2 q+1):=Nat.lt_pow_succ_log_self (by norm_num) q
   have b:q / 2^Nat.log 2 q=1:=by
    rw[Nat.div_eq_iff (by positivity)]
    refine ⟨by omega,?_⟩
    have h2':q<2^Nat.log 2 q+2^Nat.log 2 q:=by simpa[pow_succ,mul_two] using h2
    omega
   simp[b]
  have hf:=hhi_sp hsp (B.length - 1+Nat.log 2 q) (by omega)
  rw[hf] at ht;cases ht
 rcases z8e (h:=h) (sp:=sp) (mask:=mask) B.length 0 B hB_nd hB_lt with
  ⟨hm_spec,hnd,hlen⟩
 refine ⟨mask,a,z86 hnd (fun y hy=>(hm_spec y hy).1) ?_ hsub⟩;rw[hC_card];unfold z4c;rw[hlen hsp le_rfl]
lemma z92 {m h:ℕ} [NeZero m] (hm:m=2*h)
 {B:List ℕ} (hB_nd:B.Nodup) (hB_lt:∀ x∈B,x< h) {ws:List ℕ}
 (hok:z4d m h B ws=true) {sp mask:ℕ}
 (hsp:sp< B.length) (hmask:mask<2^(B.length - 1)) :
 ¬ IsValidMod (((z4c B h sp mask).map (fun y:ℕ=>(y:ZMod m))).toFinset):=by
 have goM:∀ (s fuel mk:ℕ) (w w':List ℕ),s< B.length→
  z4d.goM m h B s fuel mk w=some w' →
  ∀ t,mk≤ t→ t< mk+fuel→
   ¬ IsValidMod (((z4c B h s t).map (fun y:ℕ=>(y:ZMod m))).toFinset):=by
  intro s fuel;induction fuel with
  | zero=>intro mk _ _ _ _ t h1 h2;omega
  | succ f ih=>
   intro mk w w' hs hgm t h1 h2;unfold z4d.goM at hgm;cases w with
   | nil=>simp at hgm
   | cons pk rest=>
    by_cases b:z1a m (z4c B h s mk) pk=true
    · simp only[b,ite_true] at hgm
      by_cases c:t=mk
      · subst c
        rcases z8e (h:=h) (sp:=s) (mask:=t) B.length 0 B hB_nd hB_lt with
         ⟨hspec,hnd,hlen⟩
        have a:z4c B h s t≠[]:=by
         intro he;have:=hlen hs le_rfl;change (z4c B h s t).length=_ at this;rw[he] at this;simp at this
        exact z62 _ pk a hnd (fun y hy=>by rw[hm];exact (hspec y hy).1) b
      · exact ih (mk+1) rest w' hs hgm t (by omega) (by omega)
    · simp[b] at hgm
 have goS:∀ (fuel s:ℕ) (w w':List ℕ),
  z4d.goS m h B B.length fuel s w=some w' →
  ∀ s' t,s≤ s' → s' < min B.length (s+fuel)→ t<2^(B.length - 1)→
   ¬ IsValidMod (((z4c B h s' t).map (fun y:ℕ=>(y:ZMod m))).toFinset):=by
  intro fuel;induction fuel with
  | zero=>intro s _ _ _ s' t h1 h2;omega
  | succ f ih=>
   intro s w w' hgs s' t h1 h2 ht;unfold z4d.goS at hgs;cases hm':z4d.goM m h B s (1 <<< (B.length - 1)) 0 w with
   | none=>simp[hm'] at hgs
   | some w1=>
    simp only[hm'] at hgs;by_cases d:s' =s
    · subst d
      exact goM s' (1 <<< (B.length - 1)) 0 w w1 (by omega) hm' t (Nat.zero_le _)
       (by simpa[Nat.shiftLeft_eq] using ht)
    · exact ih (s+1) w1 w' hgs s' t (by omega) (by omega) ht
 unfold z4d at hok;cases hgo:z4d.goS m h B B.length B.length 0 ws with
 | none=>simp[hgo] at hok
 | some w' =>
  cases w' with
  | cons _ _ => simp[hgo] at hok
  | nil=>exact goS B.length 0 ws [] hgo sp mask (Nat.zero_le _) (by omega) hmask
lemma z93 (L:List ℕ):(z4f L).Perm L:=by
 induction L with
 | nil=>exact List.Perm.nil
 | cons x xs ih=>
  have b:∀ a (ys:List ℕ),(z4e a ys).Perm (a :: ys):=fun a ys=>by
   induction ys with
   | nil=>exact List.Perm.refl _
   | cons y ys ih' =>
    unfold z4e;split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih').trans (List.Perm.swap a y ys)
  exact (b x (z4f xs)).trans (List.Perm.cons x ih)
lemma z94 {ws:List ℕ} (hok:z50 ws=true)
 {sp mask:ℕ} (hsp:sp<4) (hmask:mask<8)
 (hval:IsValidMod (((z4c [0,1,3,10] 15 sp mask).map (fun y:ℕ=>(y:ZMod 30))).toFinset)) :
 z4f (z4c [0,1,3,10] 15 sp mask)∈
  ([[0,1,3,15,25],[0,1,10,16,18],[0,3,10,16,18],[0,10,15,16,18],
   [0,10,16,18,25],[1,3,10,15,25],[1,3,15,16,25],[1,3,15,18,25]]:List (List ℕ)):=by
 set B:List ℕ:=[0,1,3,10]
 set al:List (List ℕ):=
  [[0,1,3,15,25],[0,1,10,16,18],[0,3,10,16,18],[0,10,15,16,18],
   [0,10,16,18,25],[1,3,10,15,25],[1,3,15,16,25],[1,3,15,18,25]]
 have a:B.Nodup:=by decide
 have b:∀ x∈B,x<15:=by simp[B]
 have goM:∀ (s fuel mk:ℕ) (w w':List ℕ),s<4→
  z50.goM B al s fuel mk w=some w' →
  ∀ t,mk≤ t→ t< mk+fuel→
   IsValidMod (((z4c B 15 s t).map (fun y:ℕ=>(y:ZMod 30))).toFinset)→
   z4f (z4c B 15 s t)∈al:=by
  intro s fuel;induction fuel with
  | zero=>intro mk _ _ _ _ t h1 h2;omega
  | succ f ih=>
   intro mk w w' hs h t h1 h2 hv;unfold z50.goM at h;cases w with
   | nil=>simp at h
   | cons pk rest=>
    by_cases e:pk=0
    · simp only[e,beq_self_eq_true,ite_true] at h
      by_cases g:al.contains (z4f (z4c B 15 s mk))=true
      · simp only[g,ite_true] at h
        by_cases j:t=mk
        · subst j;simpa[List.contains_eq_mem] using g
        · exact ih (mk+1) rest w' hs h t (by omega) (by omega) hv
      · simp only[g,Bool.false_eq_true,ite_false] at h;cases h
    · have c:(pk== 0)=false:=beq_eq_false_iff_ne.mpr e
      simp only[c,Bool.false_eq_true,ite_false] at h;by_cases k:z1a 30 (z4c B 15 s mk) pk=true
      · simp only[k,ite_true] at h
        by_cases j:t=mk
        · subst j
          rcases z8e (h:=15) (sp:=s) (mask:=t) B.length 0 B a b with
           ⟨hspec,hnd,hlen⟩
          have d:z4c B 15 s t≠[]:=by
           intro he;have:=hlen hs le_rfl;change (z4c B 15 s t).length=_ at this;rw[he] at this;simp[B] at this
          exact absurd hv (z62 _ pk d hnd (fun y hy=>(hspec y hy).1) k)
        · exact ih (mk+1) rest w' hs h t (by omega) (by omega) hv
      · simp[k] at h
 have goS:∀ (fuel s:ℕ) (w w':List ℕ),
  z50.goS B al fuel s w=some w' →
  ∀ s' t,s≤ s' → s' < min 4 (s+fuel)→ t<8→
   IsValidMod (((z4c B 15 s' t).map (fun y:ℕ=>(y:ZMod 30))).toFinset)→
   z4f (z4c B 15 s' t)∈al:=by
  intro fuel;induction fuel with
  | zero=>intro s _ _ _ s' t h1 h2;omega
  | succ f ih=>
   intro s w w' h s' t h1 h2 ht hv;unfold z50.goS at h;cases hm':z50.goM B al s 8 0 w with
   | none=>simp[hm'] at h
   | some w1=>
    simp only[hm'] at h;by_cases l:s' =s
    · subst l;exact goM s' 8 0 w w1 (by omega) hm' t (Nat.zero_le _) (by omega) hv
    · exact ih (s+1) w1 w' h s' t (by omega) (by omega) ht hv
 unfold z50 at hok;dsimp only at hok;cases hgo:z50.goS B al 4 0 ws with
 | none=>simp[B,al,hgo] at hok
 | some w' =>
  cases w' with
  | cons _ _ => simp[B,al,hgo] at hok
  | nil=>exact goS 4 0 ws [] hgo sp mask (Nat.zero_le _) (by omega) hmask hval
lemma z95 {h:ℕ} (hh:0< h)
 {C:Finset (ZMod (2*h))} {L:List ℕ} (hL_nd:L.Nodup) (hL_lt:∀ x∈L,x< h)
 (hC_card:#C=L.length+1) (hC_val:IsValidMod C)
 (hproj:z63 ((L.map (fun x:ℕ=>(x:ZMod h))).toFinset)
  (C.image (ZMod.castHom (⟨2,by ring⟩:h∣2*h) (ZMod h)))) :
 ∃ (C':Finset (ZMod (2*h))) (sp:ℕ) (mask:ℕ),
  z63 C C' ∧IsValidMod C' ∧sp< L.length∧mask<2^(L.length - 1)∧
  C' =((z4c L h sp mask).map (fun y:ℕ=>(y:ZMod (2*h)))).toFinset:=by
 have:NeZero h:=⟨by omega⟩
 have:NeZero (2*h):=⟨by omega⟩
 let π:ZMod (2*h)→+*ZMod h:=ZMod.castHom (⟨2,by ring⟩:h∣2*h) (ZMod h)
 rcases z64 hproj with ⟨u,v,huv⟩;rcases z6 hh u with ⟨U,hU⟩
 let V:ZMod (2*h):=(v.val:ZMod (2*h))
 have hV:π V=v:=by simp[V,π]
 let C':Finset (ZMod (2*h)):=C.image (fun x=>(U:ZMod (2*h))*x+V)
 have c:z63 C C':=⟨U,V,rfl⟩
 have d:IsValidMod C':=by simpa[C',add_comm] using z0 U V hC_val
 have e:Function.Injective (fun x:ZMod (2*h)=>(U:ZMod (2*h))*x+V):=
  fun x y heq=>U.isUnit.mul_left_cancel (by linear_combination heq)
 have f:#C' =L.length+1:=by rw[card_image_of_injective _ e,hC_card]
 have hπ_img:C'.image π=(L.map (fun x:ℕ=>(x:ZMod h))).toFinset:=by
  ext z;simp only[C',mem_image]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩;rw[map_add,map_mul,hU,hV,huv];exact mem_image.mpr ⟨π x,mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩
  · intro hz
    have g:z∈(C.image π).image (fun w=>(u:ZMod h)*w+v):=huv ▸ hz;rcases mem_image.mp g with ⟨w,hw,rfl⟩;rcases mem_image.mp hw with ⟨x,hx,rfl⟩
    exact ⟨(U:ZMod (2*h))*x+V,⟨x,hx,rfl⟩,by rw[map_add,map_mul,hU,hV]⟩
 have j:∀ x∈L,(x:ZMod (2*h))∈C' ∨((x+h:ℕ):ZMod (2*h))∈C':=fun x hx=>by
  have:(x:ZMod h)∈C'.image π:=by rw[hπ_img];exact List.mem_toFinset.mpr (List.mem_map_of_mem hx)
  rcases mem_image.mp this with ⟨y,hy,hπy⟩
  rcases (z7 hh y (x:ZMod (2*h))).mp (by simpa[π] using hπy) with rfl | rfl
  · exact Or.inl hy
  · exact Or.inr (by push_cast;exact hy)
 have k:∃ idx:ℕ,∃ hidx:idx< L.length,
  ((L[idx]'hidx:ℕ):ZMod (2*h))∈C' ∧((L[idx]'hidx+h:ℕ):ZMod (2*h))∈C':=by
  by_contra hall;push Not at hall
  have hle:#C' ≤ L.length:=by
   have hπ_inj:Set.InjOn π C':=by
    intro a ha b hb hab;rcases (z7 hh a b).mp hab with rfl | heq
    · rfl
    · exfalso
      have l:π b∈(L.map (fun x:ℕ=>(x:ZMod h))).toFinset:=by
       rw[← hπ_img];exact mem_image.mpr ⟨b,hb,rfl⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp l) with ⟨x,hx,hπx⟩;rcases List.getElem_of_mem hx with ⟨idx,hidx,rfl⟩;have m:(2:ZMod (2*h))*(h:ZMod (2*h))=0:=z8 h
      rcases (z7 hh b ((L[idx]'hidx:ℕ):ZMod (2*h))).mp (by simpa[π] using hπx.symm) with rfl | rfl
      · exact hall idx hidx hb (by push_cast;exact heq ▸ ha)
      · have:a=((L[idx]'hidx:ℕ):ZMod (2*h)):=by linear_combination heq+m
        exact hall idx hidx (this ▸ ha) (by push_cast;exact hb)
   have:=card_image_of_injOn hπ_inj
   rw[hπ_img] at this
   have n:(L.map (fun x:ℕ=>(x:ZMod h))).Nodup:=hL_nd.map_on fun x hx y hy heq=>by
    have:=(ZMod.natCast_eq_natCast_iff x y h).mp heq
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (hL_lt x hx),Nat.mod_eq_of_lt (hL_lt y hy)] at this
   rw[List.toFinset_card_of_nodup n,List.length_map] at this;omega
  omega
 rcases k with ⟨idx0,hidx0,hboth0⟩
 let sp:=L.length - 1 - idx0
 have o:sp< L.length:=by omega
 have p:∀ (idx:ℕ) (hidx:idx< L.length),
  let x:=L[idx]'hidx
  if L.length - 1 - idx=sp then (x:ZMod (2*h))∈C' ∧((x+h:ℕ):ZMod (2*h))∈C'
  else (x:ZMod (2*h))∈C' ∨((x+h:ℕ):ZMod (2*h))∈C':=by
  intro idx hidx;by_cases he:L.length - 1 - idx=sp
  · have:idx=idx0:=by omega
    subst this;simpa[sp] using hboth0
  · simp only[he,ite_false];exact j _ (List.getElem_mem hidx)
 rcases z91 hh hL_nd hL_lt f o p with ⟨mask,hmask,hC'_eq⟩;exact ⟨C',sp,mask,c,d,o,hmask,hC'_eq⟩
theorem extra_10_no_lift6 {C:Finset (ZMod 60)} (hC_card:#C=6) (hC_val:IsValidMod C)
 (hproj1:IsValidMod (C.image (ZMod.castHom (⟨2,by ring⟩:30∣60) (ZMod 30))))
 (hcard1:#(C.image (ZMod.castHom (⟨2,by ring⟩:30∣60) (ZMod 30)))=5)
 (hproj2:z63 (([0,1,3,10]:List ℕ).map (fun x:ℕ=>(x:ZMod 15))).toFinset
  ((C.image (ZMod.castHom (⟨2,by ring⟩:30∣60) (ZMod 30))).image
   (ZMod.castHom (⟨2,by ring⟩:15∣30) (ZMod 15)))):False:=by
 let B:=C.image (ZMod.castHom (⟨2,by ring⟩:30∣60) (ZMod 30))
 rcases z95 (by omega:0<15) (L:=[0,1,3,10]) (by decide) (by simp)
  (by simpa using hcard1) hproj1 hproj2 with ⟨B',sp1,mk1,hBB',hB'_val,hsp1,hmk1,hB'_eq⟩
 have a:=z94 z51 hsp1 hmk1 (hB'_eq ▸ hB'_val)
 have b:B' =((z4f (z4c [0,1,3,10] 15 sp1 mk1)).map (fun y:ℕ=>(y:ZMod 30))).toFinset:=by
  rw[hB'_eq];ext z;simp only[List.mem_toFinset,List.mem_map];exact ⟨fun ⟨y,hy,hz⟩=>⟨y,(z93 _).mem_iff.mpr hy,hz⟩,
   fun ⟨y,hy,hz⟩=>⟨y,(z93 _).mem_iff.mp hy,hz⟩⟩
 set L:=z4f (z4c [0,1,3,10] 15 sp1 mk1)
 have c:z63 ((L.map (fun y:ℕ=>(y:ZMod 30))).toFinset)
  (C.image (ZMod.castHom (⟨2,by ring⟩:30∣60) (ZMod 30))):=
  z64 (b ▸ hBB')
 simp only[List.mem_cons,List.not_mem_nil,or_false] at a;rcases a with hL | hL | hL | hL | hL | hL | hL | hL <;> rw[hL] at c
 · rcases z95 (by omega:0<30) (by decide) (by simp) (by simpa using hC_card) hC_val c with
    ⟨_,sp2,mk2,_,hv,hsp2,hmk2,heq⟩
   exact z92 rfl (by decide) (by simp) z52 hsp2 hmk2 (heq ▸ hv)
 · rcases z95 (by omega:0<30) (by decide) (by simp) (by simpa using hC_card) hC_val c with
    ⟨_,sp2,mk2,_,hv,hsp2,hmk2,heq⟩
   exact z92 rfl (by decide) (by simp) z53 hsp2 hmk2 (heq ▸ hv)
 · rcases z95 (by omega:0<30) (by decide) (by simp) (by simpa using hC_card) hC_val c with
    ⟨_,sp2,mk2,_,hv,hsp2,hmk2,heq⟩
   exact z92 rfl (by decide) (by simp) z54 hsp2 hmk2 (heq ▸ hv)
 · rcases z95 (by omega:0<30) (by decide) (by simp) (by simpa using hC_card) hC_val c with
    ⟨_,sp2,mk2,_,hv,hsp2,hmk2,heq⟩
   exact z92 rfl (by decide) (by simp) z55 hsp2 hmk2 (heq ▸ hv)
 · rcases z95 (by omega:0<30) (by decide) (by simp) (by simpa using hC_card) hC_val c with
    ⟨_,sp2,mk2,_,hv,hsp2,hmk2,heq⟩
   exact z92 rfl (by decide) (by simp) z56 hsp2 hmk2 (heq ▸ hv)
 · rcases z95 (by omega:0<30) (by decide) (by simp) (by simpa using hC_card) hC_val c with
    ⟨_,sp2,mk2,_,hv,hsp2,hmk2,heq⟩
   exact z92 rfl (by decide) (by simp) z57 hsp2 hmk2 (heq ▸ hv)
 · rcases z95 (by omega:0<30) (by decide) (by simp) (by simpa using hC_card) hC_val c with
    ⟨_,sp2,mk2,_,hv,hsp2,hmk2,heq⟩
   exact z92 rfl (by decide) (by simp) z58 hsp2 hmk2 (heq ▸ hv)
 · rcases z95 (by omega:0<30) (by decide) (by simp) (by simpa using hC_card) hC_val c with
    ⟨_,sp2,mk2,_,hv,hsp2,hmk2,heq⟩
   exact z92 rfl (by decide) (by simp) z59 hsp2 hmk2 (heq ▸ hv)

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R3.H4 :=
by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m _ A hA hinj hlo hhi hM
    exact small_base_class hA hinj hlo hhi hM
  · intro C hC hCv hp1 hc1 hp2
    exact extra_10_no_lift6 hC hCv hp1 hc1 hp2
  · intro r j hr hj _ A hA hcard hnot hproj
    exact binary_lift hr hj hA hcard hnot hproj
  · intro r hr hev _ A hA hcard hnot hproj
    exact even_exception_terminal hr hev hA hcard hnot hproj
