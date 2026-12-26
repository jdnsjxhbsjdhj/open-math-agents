import OMAReductions.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H1_R1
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
lemma two_pow_pred_le_of_isValidMod {N:ℕ} [NeZero N] {A:Finset (ZMod N)}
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
lemma z2 {N:ℕ} {A S:Finset (ZMod N)} (hA:IsValidMod A)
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
lemma z3 {N:ℕ} {A:Finset (ZMod N)} (hA:IsValidMod A)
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
    have j:=z2 hA f m g h a ha;simp only[m,ite_true] at j;split_ifs at j <;> omega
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
   have j:=z2 hA f m g h;have o:=j c hc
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
  have hh:=z2 hA w m hd he a ha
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
abbrev SRow (α:Type*):=Finset α×Finset α
def z4 {α:Type*} [DecidableEq α] (R:Finset (SRow α)):Prop:=
 ∀ r∈R,∀ r' ∈R,r≠ r' →(r.1∩r'.2).Nonempty∧(r'.1∩r.2).Nonempty
def z5 {α:Type*} (r:SRow α):ℚ:=(1:ℚ) / (2:ℚ)^(#r.1+#r.2)
def z6 {α:Type*} (r:SRow α):ℚ:=(1:ℚ) / (Nat.choose (#r.1+#r.2) #r.1:ℚ)
theorem z7 {α:Type*} [DecidableEq α] :
 ∀ (n:ℕ) (E:Finset α),#E≤ n→
  ∀ R:Finset (SRow α),
   (∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→
   z4 R→
   ∑ r∈R,z6 r≤1:=by
 classical
 intro n;induction n with
 | zero=>
  intro E hE R hsub hcr;have a:E=∅:=card_eq_zero.mp (Nat.eq_zero_of_le_zero hE);subst a;by_cases hf:R.Nonempty
  · rcases hf with ⟨r,hr⟩
    have b:R={r}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨hr,fun r' hr' =>by
     by_contra hne'
     have ⟨⟨x,hx⟩,_⟩:=hcr r hr r' hr' (Ne.symm hne');exact notMem_empty x ((hsub r hr).1 (mem_inter.mp hx).1)⟩
    rw[b,sum_singleton,z6,Finset.subset_empty.mp (hsub r hr).1,
     Finset.subset_empty.mp (hsub r hr).2.1]
    simp
  · rw[Finset.not_nonempty_iff_eq_empty.mp hf];simp
 | succ n ih=>
  intro E hE R hsub hcr;by_cases a:E=∅
  · exact ih E (by simp[a]) R hsub hcr
  by_cases hg:∃ r∈R,r.1=∅
  · rcases hg with ⟨r,hr,hr1⟩
    have b:R={r}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨hr,fun r' hr' =>by
     by_contra hne'
     have ⟨hinter,_⟩:=hcr r hr r' hr' (Ne.symm hne');simp[hr1] at hinter⟩
    rw[b,sum_singleton,z6,hr1];simp
  push Not at hg
  have hEpos:(0:ℚ)<(#E:ℚ):=by
   exact_mod_cast card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr a)
  have c:∀ e∈E,∑ r∈R.filter (fun r=>e∉r.2),z6 (r.1.erase e,r.2)≤1:=by
   intro e he
   let Re:=(R.filter (fun r=>e∉r.2)).image (fun r=>(r.1.erase e,r.2))
   have d:Set.InjOn (fun r:SRow α=>(r.1.erase e,r.2))
    (R.filter (fun r=>e∉r.2)):=by
    intro r hr r' hr' heq;simp only[Finset.mem_coe,mem_filter] at hr hr';have h1:r.1.erase e=r'.1.erase e:=(Prod.mk.inj heq).1;have h2:r.2=r'.2:=(Prod.mk.inj heq).2;by_cases hf:r=r'
    · exact hf
    ·
     exfalso
     have f:r.1⊆insert e r'.1:=fun x hx=>by
      by_cases hh:x=e
      · exact mem_insert.mpr (Or.inl hh)
      · have:x∈r'.1.erase e:=h1 ▸ mem_erase.mpr ⟨hh,hx⟩;exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase this)
     have ⟨⟨x,hx⟩,_⟩:=hcr r hr.1 r' hr'.1 hf;rw[mem_inter] at hx;rcases mem_insert.mp (f hx.1) with rfl | hxr'
     · exact hr'.2 hx.2
     · exact disjoint_left.mp (hsub r' hr'.1).2.2 hxr' (h2 ▸ hx.2)
   rw[← sum_image (fun r hr r' hr' h=>d hr hr' h)];apply ih (E.erase e)
   · have:=card_erase_of_mem he;omega
   · intro s hs
     rcases mem_image.mp hs with ⟨r,hr,rfl⟩;rw[mem_filter] at hr;refine ⟨Finset.erase_subset_erase e (hsub r hr.1).1,?_,?_⟩
     · exact Finset.subset_erase.mpr ⟨(hsub r hr.1).2.1,hr.2⟩
     · exact (hsub r hr.1).2.2.mono_left (erase_subset e r.1)
   · intro s hs s' hs' hf
     rcases mem_image.mp hs with ⟨r,hr,rfl⟩;rcases mem_image.mp hs' with ⟨r',hr',rfl⟩;rw[mem_filter] at hr hr'
     have g:r≠ r':=fun h=>hf (by subst h;rfl)
     have ⟨⟨x,hx⟩,⟨y,hy⟩⟩:=hcr r hr.1 r' hr'.1 g;rw[mem_inter] at hx hy;refine ⟨⟨x,mem_inter.mpr ⟨mem_erase.mpr ⟨?_,hx.1⟩,hx.2⟩⟩,
      ⟨y,mem_inter.mpr ⟨mem_erase.mpr ⟨?_,hy.1⟩,hy.2⟩⟩⟩
     · rintro rfl;exact hr'.2 hx.2
     · rintro rfl;exact hr.2 hy.2
  have j :
   ∑ e∈E,∑ r∈R.filter (fun r=>e∉r.2),z6 (r.1.erase e,r.2)=
   (#E:ℚ)* ∑ r∈R,z6 r:=by
   have k :
    ∑ e∈E,∑ r∈R.filter (fun r=>e∉r.2),z6 (r.1.erase e,r.2)=
    ∑ r∈R,∑ e∈E\r.2,z6 (r.1.erase e,r.2):=by
    calc _ = ∑ e∈E,∑ r∈R,if e∉r.2 then z6 (r.1.erase e,r.2) else 0:=
            sum_congr rfl fun e _ => sum_filter _ _
      _ = ∑ r∈R,∑ e∈E,if e∉r.2 then z6 (r.1.erase e,r.2) else 0:=
            sum_comm
      _ = ∑ r∈R,∑ e∈E\r.2,z6 (r.1.erase e,r.2):=by
            refine sum_congr rfl fun r _ => ?_;rw[← sum_filter];congr 1;ext e;simp[mem_sdiff]
   rw[k,mul_sum];refine sum_congr rfl fun r hr=>?_;have ⟨hr1E,hr2E,hdisj⟩:=hsub r hr;have l:r.1.Nonempty:=hg r hr;have hp_pos:0<#r.1:=card_pos.mpr l
   have m:E\r.2=r.1∪(E\(r.1∪r.2)):=by
    ext e;simp only[mem_sdiff,mem_union]
    constructor
    · intro ⟨heE,he2⟩
      by_cases ha:e∈r.1
      · exact Or.inl ha
      · exact Or.inr ⟨heE,by tauto⟩
    · rintro (ha | ⟨heE,hnot⟩)
      · exact ⟨hr1E ha,disjoint_left.mp hdisj ha⟩
      · exact ⟨heE,fun h=>hnot (Or.inr h)⟩
   have o:Disjoint r.1 (E\(r.1∪r.2)):=
    disjoint_left.mpr fun e ha h=>(mem_sdiff.mp h).2 (Finset.mem_union_left _ ha)
   rw[m,sum_union o];have p: ∑ e∈r.1,z6 (r.1.erase e,r.2)=
    (#r.1+#r.2:ℚ)*z6 r:=by
    have q:∀ e∈r.1,z6 (r.1.erase e,r.2)=
     (1:ℚ) / (Nat.choose (#r.1 - 1+#r.2) (#r.1 - 1):ℚ):=fun e he=>by
     simp[z6,card_erase_of_mem he]
    rw[sum_congr rfl q,sum_const,nsmul_eq_mul,z6];have hchoose_id:(#r.1:ℚ)*(Nat.choose (#r.1+#r.2) #r.1:ℚ)=
     (#r.1+#r.2:ℚ)*(Nat.choose (#r.1 - 1+#r.2) (#r.1 - 1):ℚ):=by
     have h1:=Nat.add_one_mul_choose_eq (#r.1 - 1+#r.2) (#r.1 - 1)
     have t:#r.1 - 1+#r.2+1=#r.1+#r.2:=by omega
     have u:#r.1 - 1+1=#r.1:=by omega
     rw[t,u] at h1;have h2:#r.1*Nat.choose (#r.1+#r.2) #r.1=
      (#r.1+#r.2)*Nat.choose (#r.1 - 1+#r.2) (#r.1 - 1):=by linarith
     exact_mod_cast h2
    have v:(0:ℚ)<(Nat.choose (#r.1 - 1+#r.2) (#r.1 - 1):ℚ):=by
     exact_mod_cast Nat.choose_pos (by omega)
    have w:(0:ℚ)<(Nat.choose (#r.1+#r.2) #r.1:ℚ):=by
     exact_mod_cast Nat.choose_pos (by omega)
    field_simp[v.ne',w.ne'];linarith
   have z: ∑ e∈E\(r.1∪r.2),z6 (r.1.erase e,r.2)=
    (#E - (#r.1+#r.2):ℚ)*z6 r:=by
    have q:∀ e∈E\(r.1∪r.2),z6 (r.1.erase e,r.2)=z6 r:=fun e he=>by
     have ha:e∉r.1:=fun h=>(mem_sdiff.mp he).2 (Finset.mem_union_left _ h);simp[erase_eq_of_notMem ha]
    rw[sum_congr rfl q,sum_const,nsmul_eq_mul];have hb:r.1∪r.2⊆E:=union_subset hr1E hr2E
    have hc:(#(E\(r.1∪r.2)):ℚ)=(#E:ℚ) - (#r.1+#r.2:ℚ):=by
     rw[Finset.card_sdiff_of_subset hb,card_union_of_disjoint hdisj];have hd:=card_le_card hb;rw[card_union_of_disjoint hdisj] at hd;rw[Nat.cast_sub hd,Nat.cast_add]
    rw[hc]
   rw[p,z];ring
  have hd:(#E:ℚ)* ∑ r∈R,z6 r≤(#E:ℚ):=by
   calc (#E:ℚ)* ∑ r∈R,z6 r
       = ∑ e∈E,∑ r∈R.filter (fun r=>e∉r.2),z6 (r.1.erase e,r.2):=j.symm
     _≤ ∑ _e∈E,(1:ℚ):=sum_le_sum c
     _ = (#E:ℚ):=by simp
  nlinarith
def z8 (p q:ℕ):ℚ:=(Nat.choose (p+q) p:ℚ) / (2:ℚ)^(p+q)
lemma z9 {α:Type*} (r:SRow α) :
 z5 r=z8 #r.1 #r.2*z6 r:=by
 simp only[z5,z8,z6]
 have hc:(0:ℚ)<(Nat.choose (#r.1+#r.2) #r.1:ℚ):=by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
 field_simp[hc.ne']
lemma binomRatio_pos (p q:ℕ):0< z8 p q:=by
 simp only[z8]
 exact div_pos (by exact_mod_cast Nat.choose_pos (Nat.le_add_right p q)) (by positivity)
lemma za (p q:ℕ):z8 p q=z8 q p:=by
 simp only[z8,add_comm p q,Nat.choose_symm_add]
lemma zb (p q:ℕ) :
 z8 (p+1) (q+1)=(z8 p (q+1)+z8 (p+1) q) / 2:=by
 simp only[z8]
 have h1:p+1+(q+1)=(p+q+1)+1:=by ring
 have h2:p+(q+1)=p+q+1:=by ring
 have h3:p+1+q=p+q+1:=by ring
 rw[h1,h2,h3,Nat.choose_succ_succ,pow_succ];push_cast;ring
lemma zc (p q:ℕ):z8 p q≤1:=by
 simp only[z8]
 rw[div_le_one (by positivity)]
 have h:Nat.choose (p+q) p≤2^(p+q):=by
  have:=Nat.sum_range_choose (p+q)
  calc Nat.choose (p+q) p
      ≤ ∑ k∈Finset.range (p+q+1),Nat.choose (p+q) k:=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    _ = 2^(p+q):=this
 exact_mod_cast h
lemma zd {p q:ℕ} (hp:1≤ p) (hq:1≤ q) :
 z8 p q≤1 / 2:=by
 have a:∀ s p q:ℕ,p+q=s→1≤ p→1≤ q→ z8 p q≤1 / 2:=by
  intro s;induction s with
  | zero=>intro p q h;omega
  | succ s ih=>
   intro p q hs hp hq;by_cases c:p=1∨q=1
   · have b:∀ n:ℕ,2≤ n→ z8 1 (n - 1)≤1 / 2:=by
      intro n hn;simp only[z8]
      have h1:1+(n - 1)=n:=by omega
      rw[h1,Nat.choose_one_right,div_le_div_iff₀ (by positivity) (by norm_num)]
      have:2*n≤2^n:=by
       induction n with
       | zero=>omega
       | succ n ihn=>
        by_cases d:n=1
        · subst d;decide
        · have:=ihn (by omega);rw[pow_succ];omega
      exact_mod_cast (by linarith:(n:ℕ)*2≤1*2^n)
     rcases c with rfl | rfl
     · have:=b (1+q) (by omega);simpa using this
     · rw[za];have:=b (1+p) (by omega);simpa using this
   · have hp2:2≤ p:=by omega
     have hq2:2≤ q:=by omega
     have hr:=zb (p - 1) (q - 1)
     have h1:p - 1+1=p:=by omega
     have h2:q - 1+1=q:=by omega
     rw[h1,h2] at hr
     have ha:=ih (p - 1) q (by omega) (by omega) hq
     have hb:=ih p (q - 1) (by omega) hp (by omega)
     linarith
 exact a (p+q) p q rfl hp hq
lemma binomRatio_le_three_eighths {p q:ℕ} (hp:1≤ p) (hq:1≤ q) (hsum:3≤ p+q) :
 z8 p q≤3 / 8:=by
 have a:∀ k:ℕ,2≤ k→ z8 1 k≤3 / 8:=by
  intro k hk;induction k with
  | zero=>omega
  | succ k ih=>
   by_cases e:k=1
   · subst e;norm_num [z8]
   · simp only[z8]
     have b:(k+1:ℚ) / 2^(k+1)≤3 / 8:=by
      simpa[z8,show 1+k=k+1 by omega] using ih (by omega)
     have c:1+(k+1)=k+2:=by omega
     rw[c,Nat.choose_one_right,pow_succ]
     have:(k+2:ℚ)≤2*(k+1:ℚ):=by linarith
     calc ((k+2:ℕ):ℚ) / (2^(k+1)*2)
         ≤(2*(k+1:ℚ)) / (2^(k+1)*2):=by
           push_cast;exact div_le_div_of_nonneg_right this (by positivity)
       _ = (k+1:ℚ) / 2^(k+1):=by field_simp
       _≤3 / 8:=b
 have d:∀ s p q:ℕ,p+q=s→1≤ p→1≤ q→3≤ p+q→ z8 p q≤3 / 8:=by
  intro s;induction s with
  | zero=>intro p q h;omega
  | succ s ih=>
   intro p q hs hp hq hsum;by_cases f:p=1
   · subst f;exact a q (by omega)
   · by_cases g:q=1
     · subst g;rw[za];exact a p (by omega)
     · have hr:=zb (p - 1) (q - 1)
       rw[show p - 1+1=p by omega,show q - 1+1=q by omega] at hr
       have ha:=ih (p - 1) q (by omega) (by omega) hq (by omega)
       have hb:=ih p (q - 1) (by omega) hp (by omega) (by omega)
       linarith
 exact d (p+q) p q rfl hp hq hsum
lemma ze {p q:ℕ} (hp:2≤ p) (hq:2≤ q) (hsum:5≤ p+q) :
 z8 p q≤5 / 16:=by
 have a:∀ k:ℕ,3≤ k→ z8 2 k≤5 / 16:=by
  intro k hk;induction k with
  | zero=>omega
  | succ k ih=>
   by_cases e:k=2
   · subst e;norm_num [z8,show Nat.choose 5 2=10 by decide]
   · simp only[z8]
     have b:(Nat.choose (2+k) 2:ℚ) / 2^(2+k)≤5 / 16:=ih (by omega)
     have h1:2+(k+1)=(2+k)+1:=by omega
     rw[h1,pow_succ]
     have c:(Nat.choose ((2+k)+1) 2:ℚ)≤2*(Nat.choose (2+k) 2:ℚ):=by
      have:=Nat.choose_succ_succ (2+k) 1
      change Nat.choose ((2+k)+1) 2=Nat.choose (2+k) 1+Nat.choose (2+k) 2 at this
      have hmono:Nat.choose (2+k) 1≤ Nat.choose (2+k) 2:=by
       rw[Nat.choose_one_right,Nat.choose_two_right]
       have hge:4≤2+k:=by omega
       have hd:2*(2+k)≤(2+k)*(2+k - 1):=by
        rw[mul_comm 2];exact Nat.mul_le_mul_left _ (by omega)
       exact (Nat.le_div_iff_mul_le (by norm_num:0<2)).mpr (by linarith)
      exact_mod_cast (by omega:Nat.choose ((2+k)+1) 2≤2*Nat.choose (2+k) 2)
     calc (Nat.choose ((2+k)+1) 2:ℚ) / (2^(2+k)*2)
         ≤(2*(Nat.choose (2+k) 2:ℚ)) / (2^(2+k)*2):=
           div_le_div_of_nonneg_right c (by positivity)
       _ = (Nat.choose (2+k) 2:ℚ) / 2^(2+k):=by field_simp
       _≤5 / 16:=b
 have d:∀ s p q:ℕ,p+q=s→2≤ p→2≤ q→5≤ p+q→ z8 p q≤5 / 16:=by
  intro s;induction s with
  | zero=>intro p q h;omega
  | succ s ih=>
   intro p q hs hp hq hsum;by_cases f:p=2
   · subst f;exact a q (by omega)
   · by_cases g:q=2
     · subst g;rw[za];exact a p (by omega)
     · have hr:=zb (p - 1) (q - 1)
       rw[show p - 1+1=p by omega,show q - 1+1=q by omega] at hr
       have ha:=ih (p - 1) q (by omega) (by omega) hq (by omega)
       have hb:=ih p (q - 1) (by omega) hp (by omega) (by omega)
       linarith
 exact d (p+q) p q rfl hp hq hsum
lemma binomRatio_le_63_256_bal {p:ℕ} (hp:5≤ p):z8 p p≤63 / 256:=by
 induction p with
 | zero=>omega
 | succ p ih=>
  by_cases e:p=4
  · subst e;norm_num [z8,show Nat.choose 10 5=252 by decide]
  · have hprev:=ih (by omega)
    have hr:z8 (p+1) (p+1)≤ z8 p p:=by
     simp only[z8]
     have h1:(p+1)+(p+1)=(p+p)+2:=by ring
     rw[h1,pow_add];have hc:(p+1)*Nat.choose (p+p+2) (p+1)=
      2*(2*p+1)*Nat.choose (p+p) p:=by
      have ha:=Nat.add_one_mul_choose_eq (p+p+1) p;have hb:=Nat.add_one_mul_choose_eq (p+p) p
      have a:Nat.choose (p+p+1) (p+1)=Nat.choose (p+p+1) p:=by
       rw[← Nat.choose_symm_of_eq_add (show p+p+1=(p+1)+p by ring)]
      have b:Nat.choose (p+p+2) (p+1)=
       Nat.choose (p+p+1) p+Nat.choose (p+p+1) (p+1):=
       Nat.choose_succ_succ (p+p+1) p
      have ha':(p+p+2)*Nat.choose (p+p+1) p=
       (p+1)*Nat.choose (p+p+2) (p+1):=by
       rw[mul_comm (p+1)];exact_mod_cast (by simpa[show p+p+1+1=p+p+2 by ring] using ha)
      have hb':(p+p+1)*Nat.choose (p+p) p=
       (p+1)*Nat.choose (p+p+1) (p+1):=by
       rw[mul_comm (p+1)];exact hb
      rw[b,a];nlinarith
     have c:Nat.choose (p+p+2) (p+1)≤4*Nat.choose (p+p) p:=by nlinarith
     have d:(Nat.choose (p+p+2) (p+1):ℚ)≤4*(Nat.choose (p+p) p:ℚ):=by
      exact_mod_cast c
     calc (Nat.choose (p+p+2) (p+1):ℚ) / (2^(p+p)*2^2)
         ≤(4*(Nat.choose (p+p) p:ℚ)) / (2^(p+p)*4):=by
           rw[show (2:ℚ)^2=4 by norm_num]
           exact div_le_div_of_nonneg_right d (by positivity)
       _ = (Nat.choose (p+p) p:ℚ) / 2^(p+p):=by field_simp
    linarith
lemma binomRatio_le_35_128_gain1 {q:ℕ} (hq:3≤ q):z8 (q+1) q≤35 / 128:=by
 induction q with
 | zero=>omega
 | succ q ih=>
  by_cases f:q=2
  · subst f;norm_num [z8,show Nat.choose 7 4=35 by decide]
  · have a:=ih (by omega)
    have hr:z8 (q+2) (q+1)≤ z8 (q+1) q:=by
     simp only[z8]
     have h1:(q+2)+(q+1)=((q+1)+q)+2:=by ring
     rw[h1,pow_add];have ha:(2*q+2)*Nat.choose (2*q+1) (q+1)=
      (q+2)*Nat.choose (2*q+2) (q+2):=by
      have:=Nat.add_one_mul_choose_eq (2*q+1) (q+1)
      rw[mul_comm (q+2)]
      simpa[show 2*q+1+1=2*q+2 by ring,show q+1+1=q+2 by ring] using this
     have hb:(2*q+3)*Nat.choose (2*q+2) (q+1)=
      (q+2)*Nat.choose (2*q+3) (q+2):=by
      have:=Nat.add_one_mul_choose_eq (2*q+2) (q+1)
      rw[mul_comm (q+2)]
      simpa[show 2*q+2+1=2*q+3 by ring,show q+1+1=q+2 by ring] using this
     have b:Nat.choose (2*q+2) (q+1)=Nat.choose (2*q+1) q+Nat.choose (2*q+1) (q+1):=
      Nat.choose_succ_succ (2*q+1) q
     have c:Nat.choose (2*q+1) q=Nat.choose (2*q+1) (q+1):=by
      rw[Nat.choose_symm_of_eq_add (show 2*q+1=(q+1)+q by ring)]
     have hc:(q+2)*Nat.choose (2*q+3) (q+2)=
      2*(2*q+3)*Nat.choose (2*q+1) (q+1):=by
      rw[b,c] at hb;linarith
     have d:Nat.choose (2*q+3) (q+2)≤4*Nat.choose (2*q+1) (q+1):=by nlinarith
     have e:(Nat.choose (q+2+(q+1)) (q+2):ℚ)≤
      4*(Nat.choose (q+1+q) (q+1):ℚ):=by
      have hA:q+2+(q+1)=2*q+3:=by ring
      have hB:q+1+q=2*q+1:=by ring
      rw[hA,hB];exact_mod_cast d
     calc (Nat.choose (q+1+q+2) (q+2):ℚ) / (2^(q+1+q)*2^2)
         ≤(4*(Nat.choose (q+1+q) (q+1):ℚ)) / (2^(q+1+q)*4):=by
           have:q+1+q+2=q+2+(q+1):=by ring
           rw[this,show (2:ℚ)^2=4 by norm_num]
           exact div_le_div_of_nonneg_right e (by positivity)
       _ = (Nat.choose (q+1+q) (q+1):ℚ) / 2^(q+1+q):=by field_simp
    simpa[show q+1+1=q+2 by ring] using hr.trans a
lemma binomRatio_le_quarter_gain2 {q:ℕ} (hq:1≤ q):z8 (q+2) q≤1 / 4:=by
 induction q with
 | zero=>omega
 | succ q ih=>
  by_cases d:q=0
  · subst d;norm_num [z8]
  · have a:=ih (by omega)
    have hr:z8 (q+3) (q+1)≤ z8 (q+2) q:=by
     simp only[z8];have ha:(2*q+3)*Nat.choose (2*q+2) (q+2)=
      (q+3)*Nat.choose (2*q+3) (q+3):=by
      have:=Nat.add_one_mul_choose_eq (2*q+2) (q+2)
      rw[mul_comm (q+3)]
      simpa[show 2*q+2+1=2*q+3 by ring,show q+2+1=q+3 by ring] using this
     have hb:(2*q+4)*Nat.choose (2*q+3) (q+2)=
      (q+3)*Nat.choose (2*q+4) (q+3):=by
      have:=Nat.add_one_mul_choose_eq (2*q+3) (q+2)
      rw[mul_comm (q+3)]
      simpa[show 2*q+3+1=2*q+4 by ring,show q+2+1=q+3 by ring] using this
     have hc:(q+1)*Nat.choose (2*q+2) (q+1)=
      (q+2)*Nat.choose (2*q+2) (q+2):=by
      have h1:=Nat.add_one_mul_choose_eq (2*q+1) (q+1);have h2:=Nat.add_one_mul_choose_eq (2*q+1) q
      have hs:=Nat.choose_symm_of_eq_add (show 2*q+1=(q+1)+q by ring)
      nlinarith
     have hsum:Nat.choose (2*q+3) (q+2)=
      Nat.choose (2*q+2) (q+1)+Nat.choose (2*q+2) (q+2):=
      Nat.choose_succ_succ (2*q+2) (q+1)
     have hle:(q+1)*(q+3)*Nat.choose (2*q+4) (q+3)≤
      4*(q+1)*(q+3)*Nat.choose (2*q+2) (q+2):=by
      have h1:(q+1)*Nat.choose (2*q+3) (q+2)=
       (2*q+3)*Nat.choose (2*q+2) (q+2):=by nlinarith
      have h2:(q+1)*(q+3)*Nat.choose (2*q+4) (q+3)=
       (2*q+4)*(2*q+3)*Nat.choose (2*q+2) (q+2):=by nlinarith
      rw[h2];nlinarith
     have b:Nat.choose (2*q+4) (q+3)≤4*Nat.choose (2*q+2) (q+2):=
      Nat.le_of_mul_le_mul_left (by linarith:(q+1)*(q+3)*Nat.choose (2*q+4) (q+3)≤
       (q+1)*(q+3)*(4*Nat.choose (2*q+2) (q+2))) (by positivity)
     have hA:(q+3)+(q+1)=2*q+4:=by ring
     have hB:(q+2)+q=2*q+2:=by ring
     rw[hA,hB,show 2*q+4=(2*q+2)+2 by ring,pow_add,show (2:ℚ)^2=4 by norm_num]
     have c:(Nat.choose (2*q+4) (q+3):ℚ)≤4*(Nat.choose (2*q+2) (q+2):ℚ):=by
      exact_mod_cast b
     calc (Nat.choose (2*q+2+2) (q+3):ℚ) / (2^(2*q+2)*4)
         ≤(4*(Nat.choose (2*q+2) (q+2):ℚ)) / (2^(2*q+2)*4):=by
           rw[show 2*q+2+2=2*q+4 by ring]
           exact div_le_div_of_nonneg_right c (by positivity)
       _ = (Nat.choose (2*q+2) (q+2):ℚ) / 2^(2*q+2):=by field_simp
    simpa[show q+1+2=q+3 by ring] using hr.trans a
lemma zf {α:Type*} [DecidableEq α] {E:Finset α} {R:Finset (SRow α)}
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z4 R) {c:ℚ} (hc:0≤ c)
 (hrat:∀ r∈R,z8 #r.1 #r.2≤ c) :
 ∑ r∈R,z5 r≤ c:=by
 calc ∑ r∈R,z5 r
     = ∑ r∈R,z8 #r.1 #r.2*z6 r:=sum_congr rfl fun r _ => z9 r
   _≤ ∑ r∈R,c*z6 r:=sum_le_sum fun r hr=>
       mul_le_mul_of_nonneg_right (hrat r hr) (by simp only[z6];positivity)
   _ = c* ∑ r∈R,z6 r:=(mul_sum _ _ _).symm
   _≤ c*1:=mul_le_mul_of_nonneg_left (z7 #E E le_rfl R hsub hcr) hc
   _ = c:=mul_one c
lemma z10 {α:Type*} [DecidableEq α] {E S:Finset α} {R:Finset (SRow α)}
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z4 R) (hno:∀ r∈R,Disjoint r.2 S) :
 Set.InjOn (fun r:SRow α=>(r.1\S,r.2)) R∧
 (∀ s∈R.image (fun r=>(r.1\S,r.2)),s.1⊆E\S∧s.2⊆E\S∧Disjoint s.1 s.2)∧
 z4 (R.image (fun r=>(r.1\S,r.2))):=by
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
lemma z11 {α:Type*} [DecidableEq α] {E:Finset α} {R:Finset (SRow α)}
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z4 R) :
 (∀ s∈R.image Prod.swap,s.1⊆E∧s.2⊆E∧Disjoint s.1 s.2)∧
 z4 (R.image Prod.swap)∧
 ∑ s∈R.image Prod.swap,z5 s= ∑ r∈R,z5 r:=by
 refine ⟨?_,?_,?_⟩
 · intro s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact ⟨(hsub r hr).2.1,(hsub r hr).1,(hsub r hr).2.2.symm⟩
 · intro s hs s' hs' hne
   rcases mem_image.mp hs with ⟨r,hr,rfl⟩;rcases mem_image.mp hs' with ⟨r',hr',rfl⟩
   have ⟨h1,h2⟩:=hcr r hr r' hr' (fun h=>hne (by subst h;rfl))
   exact ⟨by simpa[inter_comm] using h2,by simpa[inter_comm] using h1⟩
 · rw[sum_image (fun x _ y _ h=>Prod.swap_injective h)];refine sum_congr rfl fun r _ => ?_;simp[z5,add_comm]
lemma z12 {α:Type*} [DecidableEq α] {E S:Finset α} {R:Finset (SRow α)}
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z4 R) (hno:∀ r∈R,Disjoint r.1 S) :
 Set.InjOn (fun r:SRow α=>(r.1,r.2\S)) R∧
 (∀ s∈R.image (fun r=>(r.1,r.2\S)),s.1⊆E\S∧s.2⊆E\S∧Disjoint s.1 s.2)∧
 z4 (R.image (fun r=>(r.1,r.2\S))):=by
 have ⟨hsub_f,hcr_f,_⟩:=z11 hsub hcr
 have a:∀ s∈R.image Prod.swap,Disjoint s.2 S:=fun s hs=>by
  rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact hno r hr
 have ⟨hinj_f,hsub_s,hcr_s⟩:=z10 hsub_f hcr_f a;refine ⟨?_,?_,?_⟩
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
def z13 {N:ℕ} (_A E:Finset (ZMod N)) (g:ℤ) (δ:ZMod N)
 (R:Finset (SRow (ZMod N))):Prop:=
 ∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2∧
  (r.1.Nonempty∨r.2.Nonempty)∧
  (#r.1:ℤ) - (#r.2:ℤ)=g∧
  ∑ x∈r.1,x - ∑ x∈r.2,x=δ
lemma z14 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 {g:ℤ} {δ:ZMod N} {R:Finset (SRow (ZMod N))} (hR:z13 A E g δ R) :
 z4 R:=by
 classical
 intro r hr r' hr' hne;have ⟨h1E,h2E,hdisj,_,hg1,hd1⟩:=hR r hr;have ⟨h1'E,h2'E,hdisj',_,hg2,hd2⟩:=hR r' hr'
 have a: ∑ x∈r.1,x+ ∑ x∈r'.2,x= ∑ x∈r'.1,x+ ∑ x∈r.2,x:=by
  linear_combination hd1 - hd2
 have b:#r.1+#r'.2=#r'.1+#r.2:=by omega
 have aux:∀ (P Q P' Q':Finset (ZMod N)),
  P⊆A→ Q⊆A→ P' ⊆A→ Q' ⊆A→ Disjoint P Q→ Disjoint P' Q' →
  #P+#Q' =#P' +#Q→
  ∑ x∈P,x+ ∑ x∈Q',x= ∑ x∈P',x+ ∑ x∈Q,x→
  (P,Q)≠(P',Q')→
  (P∩Q').Nonempty:=by
  intro P Q P' Q' hPA hQA hP'A hQ'A hdPQ hdP'Q' hce hse hne'
  by_contra hemp
  rw[Finset.not_nonempty_iff_eq_empty] at hemp;have c:Disjoint P Q':=disjoint_iff_inter_eq_empty.mpr hemp
  let S:Finset (ZMod N):=P∪Q'
  have d:S⊆A:=union_subset hPA hQ'A
  let mult:ZMod N→ℕ:=fun x=>(if x∈P' then 1 else 0)+(if x∈Q then 1 else 0)
  have e: ∑ x∈A,mult x=#S:=by
   simp only[mult,sum_add_distrib,Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hP'A,Finset.inter_eq_right.mpr hQA,
    sum_const,smul_eq_mul,mul_one,S,card_union_of_disjoint c]
   omega
  have f: ∑ x∈A,(mult x:ZMod N)*x= ∑ x∈S,x:=by
   simp only[mult,Nat.cast_add,add_mul,sum_add_distrib]
   have j: ∑ x∈A,((if x∈P' then 1 else 0:ℕ):ZMod N)*x= ∑ x∈P',x:=by
    have:(fun x:ZMod N=>((if x∈P' then 1 else 0:ℕ):ZMod N)*x)=
     fun x=>if x∈P' then x else 0:=by ext x;split_ifs <;> simp
    rw[this,← sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hP'A]
   have k: ∑ x∈A,((if x∈Q then 1 else 0:ℕ):ZMod N)*x= ∑ x∈Q,x:=by
    have:(fun x:ZMod N=>((if x∈Q then 1 else 0:ℕ):ZMod N)*x)=
     fun x=>if x∈Q then x else 0:=by ext x;split_ifs <;> simp
    rw[this,← sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hQA]
   rw[j,k,sum_union c,hse]
  have l:=z2 hA d mult e f
  have m:P' ⊆S:=fun x hx=>by
   have n:=l x (hP'A hx)
   by_contra hnot
   simp only[mult,hx,hnot,ite_true,ite_false] at n;omega
  have o:Q⊆S:=fun x hx=>by
   have n:=l x (hQA hx)
   by_contra hnot
   simp only[mult,hx,hnot,ite_true,ite_false] at n;omega
  have p:Disjoint P' Q:=disjoint_left.mpr fun x hx1 hx2=>by
   have n:=l x (hP'A hx1);simp only[mult,hx1,hx2,ite_true] at n;split_ifs at n <;> omega
  exact hne' (by
   have q:P' ∪Q=S:=by
    apply eq_of_subset_of_card_le (union_subset m o);rw[card_union_of_disjoint p,card_union_of_disjoint c];omega
   have s:P=P':=by
    ext x;constructor
    · intro hx
      have:x∈P' ∪Q:=q.symm ▸ Finset.mem_union_left _ hx
      rcases mem_union.mp this with h | h
      · exact h
      · exact absurd h (disjoint_left.mp hdPQ hx)
    · intro hx
      rcases mem_union.mp (m hx) with h | h
      · exact h
      · exact absurd h (disjoint_left.mp hdP'Q' hx)
   have t:Q=Q':=by
    ext x;constructor
    · intro hx
      rcases mem_union.mp (o hx) with h | h
      · exact absurd hx (disjoint_left.mp hdPQ h)
      · exact h
    · intro hx
      have:x∈P' ∪Q:=q.symm ▸ Finset.mem_union_right _ hx
      rcases mem_union.mp this with h | h
      · exact absurd hx (disjoint_left.mp hdP'Q' h)
      · exact h
   exact Prod.ext s t)
 exact ⟨aux r.1 r.2 r'.1 r'.2 (h1E.trans hEA) (h2E.trans hEA) (h1'E.trans hEA) (h2'E.trans hEA)
  hdisj hdisj' b a hne,
  aux r'.1 r'.2 r.1 r.2 (h1'E.trans hEA) (h2'E.trans hEA) (h1E.trans hEA) (h2E.trans hEA)
   hdisj' hdisj b.symm a.symm (Ne.symm hne)⟩
lemma isRowFamily_nonempty_sides {N:ℕ} {A E:Finset (ZMod N)} {δ:ZMod N}
 (_hδ:δ≠0) {R:Finset (SRow (ZMod N))} (hR:z13 A E 0 δ R) :
 ∀ r∈R,1≤#r.1∧1≤#r.2:=by
 intro r hr;have ⟨_,_,_,hne,hg,hd⟩:=hR r hr
 have heq:#r.1=#r.2:=by omega
 rcases hne with h1 | h2
 · have:=card_pos.mpr h1;omega
 · have:=card_pos.mpr h2;omega
lemma z15 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 {g:ℤ} {δ:ZMod N} {R:Finset (SRow (ZMod N))} (hR:z13 A E g δ R) :
 Set.InjOn Prod.fst (R:Set (SRow (ZMod N)))∧Set.InjOn Prod.snd (R:Set (SRow (ZMod N))):=by
 have a:=z14 hEA hA hR;refine ⟨?_,?_⟩
 · intro r hr r' hr' heq
   by_contra hne
   have ⟨⟨x,hx⟩,_⟩:=a r hr r' hr' hne;rw[mem_inter] at hx;exact disjoint_left.mp (hR r' hr').2.2.1 (heq ▸ hx.1) hx.2
 · intro r hr r' hr' heq
   by_contra hne
   have ⟨⟨x,hx⟩,_⟩:=a r hr r' hr' hne;rw[mem_inter] at hx;exact disjoint_left.mp (hR r hr).2.2.1 hx.1 (heq ▸ hx.2)
lemma rank1_card_le_one {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {δ:ZMod N}
 {R:Finset (SRow (ZMod N))} (hR:z13 A E 0 δ R)
 (h1:∀ r∈R,#r.1=1∧#r.2=1):#R≤1:=by
 rw[card_le_one];intro r hr r' hr';rcases card_eq_one.mp (h1 r hr).1 with ⟨a,ha⟩;rcases card_eq_one.mp (h1 r hr).2 with ⟨b,hb⟩;rcases card_eq_one.mp (h1 r' hr').1 with ⟨c,hc⟩;rcases card_eq_one.mp (h1 r' hr').2 with ⟨d,hd⟩
 have e:a+d=c+b:=by
  have f:=(hR r hr).2.2.2.2.2;rw[ha,hb,sum_singleton,sum_singleton] at f;have g:=(hR r' hr').2.2.2.2.2;rw[hc,hd,sum_singleton,sum_singleton] at g
  linear_combination f - g
 have h:a∈A:=hEA ((hR r hr).1 (ha ▸ Finset.mem_singleton_self a));have j:b∈A:=hEA ((hR r hr).2.1 (hb ▸ Finset.mem_singleton_self b));have k:c∈A:=hEA ((hR r' hr').1 (hc ▸ Finset.mem_singleton_self c));have l:d∈A:=hEA ((hR r' hr').2.1 (hd ▸ Finset.mem_singleton_self d));rcases z3 hA hinj h l k j e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · exact Prod.ext (ha.trans hc.symm) (hb.trans hd.symm)
 · exfalso;exact disjoint_left.mp (hR r hr).2.2.1 (ha ▸ Finset.mem_singleton_self a) (hb ▸ Finset.mem_singleton_self a)
lemma z16 {N:ℕ} {A:Finset (ZMod N)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {a b c d:ZMod N} (ha:a∈A) (hb:b∈A) (hc:c∈A) (hd:d∈A)
 (hne:a≠ b) (heq:a - b=c - d):a=c∧b=d:=by
 have e:a+d=c+b:=by linear_combination heq
 rcases z3 hA hinj ha hd hc hb e with h | ⟨rfl,_⟩
 · exact ⟨h.1,h.2.symm⟩
 · exact absurd rfl hne
lemma rank2_card_le_three {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {δ:ZMod N}
 {R:Finset (SRow (ZMod N))} (hR:z13 A E 0 δ R)
 (h2:∀ r∈R,#r.1=2∧#r.2=2):#R≤3:=by
 classical
 have f:=z14 hEA hA hR;have g:=(z15 hEA hA hR).1;have h2eq:∀ {a b c d:ZMod N},a∈A→ b∈A→ c∈A→ d∈A→
  2*a=2*b→ a=b:=fun ha hb _ _ h=>hinj ha hb h
 have j:∀ x∈E,#(R.filter (fun r=>x∈r.1))≤2:=by
  intro x hx
  by_contra hgt
  push Not at hgt
  rcases Finset.exists_subset_card_eq (Nat.le_of_lt_succ (by omega:3<#(R.filter (fun r=>x∈r.1))+1)) with ⟨T,hTsub,hTcard⟩;rcases Finset.card_eq_three.mp hTcard with ⟨r1,r2,r3,h12,h13,h23,hTeq⟩
  have k:r1∈R∧x∈r1.1:=mem_filter.mp (hTsub (hTeq ▸ by simp))
  have l:r2∈R∧x∈r2.1:=mem_filter.mp (hTsub (hTeq ▸ by simp))
  have m:r3∈R∧x∈r3.1:=mem_filter.mp (hTsub (hTeq ▸ by simp))
  have get_other:∀ r∈R,x∈r.1→∃ a,a≠ x∧r.1={x,a}:=fun r hr hx' =>by
   have hc:#(r.1.erase x)=1:=by rw[card_erase_of_mem hx',(h2 r hr).1]
   rcases card_eq_one.mp hc with ⟨a,ha⟩
   refine ⟨a,fun h=>by
    have:a∈r.1.erase x:=ha ▸ Finset.mem_singleton_self a
    exact (mem_erase.mp this).1 h,?_⟩
   ext z;constructor
   · intro hz;by_cases hzx:z=x
     · exact mem_insert.mpr (Or.inl hzx)
     · have:z∈r.1.erase x:=mem_erase.mpr ⟨hzx,hz⟩
       rw[ha,mem_singleton] at this;exact mem_insert.mpr (Or.inr (by simp[this]))
   · intro hz;simp only[mem_insert,mem_singleton] at hz
     rcases hz with hz | hz
     · rw[hz];exact hx'
     · rw[hz];exact Finset.mem_of_mem_erase (ha ▸ Finset.mem_singleton_self a)
  rcases get_other r1 k.1 k.2 with ⟨a,hax,hr1_eq⟩;rcases get_other r2 l.1 l.2 with ⟨b,hbx,hr2_eq⟩;rcases get_other r3 m.1 m.2 with ⟨c,hcx,hr3_eq⟩
  have n:a≠ b:=fun h=>h12 (g k.1 l.1 (by rw[hr1_eq,hr2_eq,h]))
  have o:a≠ c:=fun h=>h13 (g k.1 m.1 (by rw[hr1_eq,hr3_eq,h]))
  have t:b≠ c:=fun h=>h23 (g l.1 m.1 (by rw[hr2_eq,hr3_eq,h]))
  have he:∀ {r r' r'':SRow (ZMod N)} {u v w:ZMod N},
   r∈R→ r' ∈R→ r'' ∈R→ r≠ r' → r≠ r'' →
   r.1={x,u}→ r'.1={x,v}→ r''.1={x,w}→ v≠ w→ r.2={v,w}:=by
   intro r r' r'' u v w hrr hrr' hrr'' hne1 hne2 heq1 heq2 heq3 hvw
   have hxv:v∈r.2:=by
    have ⟨⟨z,hz⟩,_⟩:=f r' hrr' r hrr (Ne.symm hne1);rw[mem_inter,heq2] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
    · exact absurd hz.2 (disjoint_left.mp (hR r hrr).2.2.1 (heq1 ▸ by simp))
    · exact hz.2
   have hf:w∈r.2:=by
    have ⟨⟨z,hz⟩,_⟩:=f r'' hrr'' r hrr (Ne.symm hne2);rw[mem_inter,heq3] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
    · exact absurd hz.2 (disjoint_left.mp (hR r hrr).2.2.1 (heq1 ▸ by simp))
    · exact hz.2
   have hg:({v,w}:Finset (ZMod N))⊆r.2:=by
    intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption
   exact (eq_of_subset_of_card_le hg (by rw[Finset.card_pair hvw,(h2 r hrr).2])).symm
  have hh:r1.2={b,c}:=he k.1 l.1 m.1 h12 h13 hr1_eq hr2_eq hr3_eq t;have hi:r2.2={a,c}:=he l.1 k.1 m.1 h12.symm h23 hr2_eq hr1_eq hr3_eq o;have hj:=(hR r1 k.1).2.2.2.2.2;have hk:=(hR r2 l.1).2.2.2.2.2;rw[hr1_eq,hh,sum_pair hax.symm,sum_pair t] at hj;rw[hr2_eq,hi,sum_pair hbx.symm,sum_pair o] at hk
  have hm:2*a=2*b:=by linear_combination hj - hk
  exact n (hinj (hEA ((hR r1 k.1).1 (hr1_eq ▸ by simp)))
   (hEA ((hR r2 l.1).1 (hr2_eq ▸ by simp))) hm)
 by_contra hgt
 push Not at hgt
 rcases Finset.exists_subset_card_eq (show 4≤#R by omega) with ⟨F,hFsub,hFcard⟩;have hn:∀ r∈F,r∈R:=fun r hr=>hFsub hr;have ho:∀ r1 r2 r3 r4:SRow (ZMod N),
  r1∈F→ r2∈F→ r3∈F→ r4∈F→
  r1≠ r2→ r1≠ r3→ r1≠ r4→ r2≠ r3→ r2≠ r4→ r3≠ r4→
  ¬ (Disjoint r2.1 r3.1∧Disjoint r2.1 r4.1∧Disjoint r3.1 r4.1):=by
  intro r1 r2 r3 r4 hf1 hf2 hf3 hf4 h12 h13 h14 h23 h24 h34 ⟨d23,d24,d34⟩;have ⟨⟨x,hx⟩,_⟩:=f r2 (hn _ hf2) r1 (hn _ hf1) h12.symm;have ⟨⟨y,hy⟩,_⟩:=f r3 (hn _ hf3) r1 (hn _ hf1) h13.symm;have ⟨⟨z,hz⟩,_⟩:=f r4 (hn _ hf4) r1 (hn _ hf1) h14.symm;rw[mem_inter] at hx hy hz;have hp:x≠ y:=fun h=>disjoint_left.mp d23 hx.1 (h ▸ hy.1);have hxz:x≠ z:=fun h=>disjoint_left.mp d24 hx.1 (h ▸ hz.1);have hyz:y≠ z:=fun h=>disjoint_left.mp d34 hy.1 (h ▸ hz.1)
  have hv:({x,y,z}:Finset (ZMod N))⊆r1.2:=by
   intro w hw;simp only[mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl
   · exact hx.2
   · exact hy.2
   · exact hz.2
  have haa:#({x,y,z}:Finset (ZMod N))=3:=by
   rw[card_insert_of_notMem (by simp[hp,hxz]),Finset.card_pair hyz]
  have:=card_le_card hv
  rw[haa,(h2 r1 (hn _ hf1)).2] at this;omega
 have had:∀ x∈E,#(F.filter (fun r=>x∈r.1))≤2:=fun x hx=>
  (card_le_card (Finset.filter_subset_filter _ hFsub)).trans (j x hx)
 have hae:∀ r1 r2:SRow (ZMod N),r1∈R→ r2∈R→
  ∀ z x y w:ZMod N,x≠ y→ z≠ x→ z≠ y→ y≠ w→ x≠ w→
  r1.1={z,x}→ r1.2={y,w}→ r2.1={z,y}→ r2.2={x,w}→ False:=by
  intro r1 r2 k l z x y w hp hzx hzy hyw hf h11 h12 h21 h22;have hj:=(hR r1 k).2.2.2.2.2;have hk:=(hR r2 l).2.2.2.2.2;rw[h11,h12,sum_pair hzx,sum_pair hyw] at hj;rw[h21,h22,sum_pair hzy,sum_pair hf] at hk
  have h2xy:2*x=2*y:=by linear_combination hj - hk
  exact hp (hinj (hEA ((hR r1 k).1 (h11 ▸ by simp)))
   (hEA ((hR r2 l).1 (h21 ▸ by simp))) h2xy)
 have hag:∃ r1 r2 r3 r4:SRow (ZMod N),
  r1∈F∧r2∈F∧r3∈F∧r4∈F∧
  r1≠ r2∧r1≠ r3∧r1≠ r4∧r2≠ r3∧r2≠ r4∧r3≠ r4∧
  F={r1,r2,r3,r4}:=by
  rcases card_pos.mp (show 0<#F by omega) with ⟨r1,h1⟩
  have hc2:#(F.erase r1)=3:=by rw[card_erase_of_mem h1,hFcard]
  rcases Finset.card_eq_three.mp hc2 with ⟨r2,r3,r4,h23,h24,h34,heq⟩
  have h2':r2∈F.erase r1:=heq ▸ by simp
  have h3':r3∈F.erase r1:=heq ▸ by simp
  have h4':r4∈F.erase r1:=heq ▸ by simp
  refine ⟨r1,r2,r3,r4,h1,Finset.mem_of_mem_erase h2',Finset.mem_of_mem_erase h3',
   Finset.mem_of_mem_erase h4',(Finset.ne_of_mem_erase h2').symm,
   (Finset.ne_of_mem_erase h3').symm,(Finset.ne_of_mem_erase h4').symm,h23,h24,h34,?_⟩
  ext x;constructor
  · intro hx;by_cases hx1:x=r1
    · simp[hx1]
    · have:x∈F.erase r1:=mem_erase.mpr ⟨hx1,hx⟩;rw[heq] at this;simp only[mem_insert,mem_singleton] at this ⊢;exact Or.inr this
  · intro hx;simp only[mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h1
    · exact Finset.mem_of_mem_erase h2'
    · exact Finset.mem_of_mem_erase h3'
    · exact Finset.mem_of_mem_erase h4'
 rcases hag with ⟨r1,r2,r3,r4,hf1,hf2,hf3,hf4,h12,h13,h14,h23,h24,h34,hFeq⟩;have hal:∀ {ra rb rc:SRow (ZMod N)},
  ra∈F→ rb∈F→ rc∈F→ ra≠ rb→ ra≠ rc→ rb≠ rc→
  ∀ x,x∈ra.1→ x∈rb.1→ x∈rc.1→ False:=by
  intro ra rb rc ha hb hc n o t x hxa hxb hxc;have hxE:x∈E:=(hR ra (hn _ ha)).1 hxa
  have hv:({ra,rb,rc}:Finset (SRow (ZMod N)))⊆F.filter (fun r=>x∈r.1):=by
   intro w hw;simp only[mem_insert,mem_singleton] at hw;rw[mem_filter];rcases hw with rfl | rfl | rfl <;> exact ⟨‹_›,‹_›⟩
  have hc3:#({ra,rb,rc}:Finset (SRow (ZMod N)))=3:=by
   rw[card_insert_of_notMem (by simp[n,o]),Finset.card_pair t]
  have:=(card_le_card hv).trans (had x hxE)
  omega
 have pair_of:∀ {s:Finset (ZMod N)},#s=2→∃ a b,a≠ b∧s={a,b}:=
  fun hs=>card_eq_two.mp hs
 have hao:∀ (e1 e2 e3 e4:SRow (ZMod N)),
  e1∈F→ e2∈F→ e3∈F→ e4∈F→
  e1≠ e2→ e1≠ e3→ e1≠ e4→ e2≠ e3→ e2≠ e4→ e3≠ e4→
  (e1.1∩e2.1).Nonempty→
  False:=by
  intro e1 e2 e3 e4 g1 g2 g3 g4 n12 n13 n14 n23 n24 n34 ⟨b,hb⟩;rw[mem_inter] at hb
  have other_of:∀ (e:SRow (ZMod N)),e∈F→ b∈e.1→∃ u,u≠ b∧e.1={b,u}:=fun e ge hbe=>by
   have hc:#(e.1.erase b)=1:=by rw[card_erase_of_mem hbe,(h2 e (hn _ ge)).1]
   rcases card_eq_one.mp hc with ⟨u,hu⟩;have hub:u≠ b:=fun h=>(mem_erase.mp (hu ▸ Finset.mem_singleton_self u)).1 h;refine ⟨u,hub,?_⟩;ext z;constructor
   · intro hz;by_cases hzb:z=b
     · simp[hzb]
     · have:z∈e.1.erase b:=mem_erase.mpr ⟨hzb,hz⟩;rw[hu,mem_singleton] at this;simp[this]
   · intro hz;simp only[mem_insert,mem_singleton] at hz
     rcases hz with hz | hz
     · rw[hz];exact hbe
     · rw[hz];exact Finset.mem_of_mem_erase (hu ▸ Finset.mem_singleton_self u)
  rcases other_of e1 g1 hb.1 with ⟨a,n,he1⟩;rcases other_of e2 g2 hb.2 with ⟨c,hcb,he2⟩
  have o:a≠ c:=fun h=>n12 (g (hn _ g1) (hn _ g2) (by rw[he1,he2,h]))
  have hb_not_e3:b∉e3.1:=fun h=>hal g1 g2 g3 n12 n13 n23 b hb.1 hb.2 h;have hb_not_e4:b∉e4.1:=fun h=>hal g1 g2 g4 n12 n14 n24 b hb.1 hb.2 h
  have haq:c∈e1.2:=by
   have ⟨⟨z,hz⟩,_⟩:=f e2 (hn _ g2) e1 (hn _ g1) n12.symm;rw[mem_inter,he2] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
   · exact absurd hz.2 (disjoint_left.mp (hR e1 (hn _ g1)).2.2.1 hb.1)
   · exact hz.2
  have har:a∈e2.2:=by
   have ⟨⟨z,hz⟩,_⟩:=f e1 (hn _ g1) e2 (hn _ g2) n12;rw[mem_inter,he1] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
   · exact absurd hz.2 (disjoint_left.mp (hR e2 (hn _ g2)).2.2.1 hb.2)
   · exact hz.2
  have get_neg:∀ (e:SRow (ZMod N)) (u:ZMod N),e∈F→ u∈e.2→∃ w,w≠ u∧e.2={u,w}:=fun e u ge hu=>by
   have hc:#(e.2.erase u)=1:=by rw[card_erase_of_mem hu,(h2 e (hn _ ge)).2]
   rcases card_eq_one.mp hc with ⟨w,hw⟩;refine ⟨w,fun h=>(mem_erase.mp (hw ▸ Finset.mem_singleton_self w)).1 h,?_⟩;ext z;constructor
   · intro hz;by_cases hzu:z=u
     · simp[hzu]
     · have:z∈e.2.erase u:=mem_erase.mpr ⟨hzu,hz⟩;rw[hw,mem_singleton] at this;simp[this]
   · intro hz;simp only[mem_insert,mem_singleton] at hz
     rcases hz with hz | hz
     · rw[hz];exact hu
     · rw[hz];exact Finset.mem_of_mem_erase (hw ▸ Finset.mem_singleton_self w)
  rcases get_neg e1 c g1 haq with ⟨x,hxc,hh⟩;rcases get_neg e2 a g2 har with ⟨y,hya,hi⟩
  have hxa:x≠ a:=fun h=>by
   have hd:=disjoint_left.mp (hR e1 (hn _ g1)).2.2.1
   exact hd (show a∈e1.1 by rw[he1];simp) (show a∈e1.2 by rw[hh,h];simp)
  have hxb:x≠ b:=fun h=>by
   have hd:=disjoint_left.mp (hR e1 (hn _ g1)).2.2.1
   exact hd hb.1 (show b∈e1.2 by rw[hh,h];simp)
  have hyc:y≠ c:=fun h=>by
   have hd:=disjoint_left.mp (hR e2 (hn _ g2)).2.2.1
   exact hd (show c∈e2.1 by rw[he2];simp) (show c∈e2.2 by rw[hi,h];simp)
  have hyb:y≠ b:=fun h=>by
   have hd:=disjoint_left.mp (hR e2 (hn _ g2)).2.2.1
   exact hd hb.2 (show b∈e2.2 by rw[hi,h];simp)
  have haw:x≠ y:=fun hp=>
   hae e1 e2 (hn _ g1) (hn _ g2) b a c x o n.symm hcb.symm hxc.symm hxa.symm
    he1 hh he2 (by rw[hi,hp])
  have hm13:c∈e3.1∨x∈e3.1:=by
   have ⟨⟨z,hz⟩,_⟩:=f e3 (hn _ g3) e1 (hn _ g1) n13.symm;rw[mem_inter,hh] at hz;simp only[mem_insert,mem_singleton] at hz;exact hz.2.elim (fun h=>Or.inl (h ▸ hz.1)) (fun h=>Or.inr (h ▸ hz.1))
  have hm14:c∈e4.1∨x∈e4.1:=by
   have ⟨⟨z,hz⟩,_⟩:=f e4 (hn _ g4) e1 (hn _ g1) n14.symm;rw[mem_inter,hh] at hz;simp only[mem_insert,mem_singleton] at hz;exact hz.2.elim (fun h=>Or.inl (h ▸ hz.1)) (fun h=>Or.inr (h ▸ hz.1))
  have hm23:a∈e3.1∨y∈e3.1:=by
   have ⟨⟨z,hz⟩,_⟩:=f e3 (hn _ g3) e2 (hn _ g2) n23.symm;rw[mem_inter,hi] at hz;simp only[mem_insert,mem_singleton] at hz;exact hz.2.elim (fun h=>Or.inl (h ▸ hz.1)) (fun h=>Or.inr (h ▸ hz.1))
  have hm24:a∈e4.1∨y∈e4.1:=by
   have ⟨⟨z,hz⟩,_⟩:=f e4 (hn _ g4) e2 (hn _ g2) n24.symm;rw[mem_inter,hi] at hz;simp only[mem_insert,mem_singleton] at hz;exact hz.2.elim (fun h=>Or.inl (h ▸ hz.1)) (fun h=>Or.inr (h ▸ hz.1))
  have ha_not_both:¬ (a∈e3.1∧a∈e4.1):=fun ⟨h3,h4⟩=>
   hal g1 g3 g4 n13 n14 n34 a (he1 ▸ by simp) h3 h4
  have hc_not_both:¬ (c∈e3.1∧c∈e4.1):=fun ⟨h3,h4⟩=>
   hal g2 g3 g4 n23 n24 n34 c (he2 ▸ by simp) h3 h4
  by_cases hco:a∈e3.1∨a∈e4.1∨c∈e3.1∨c∈e4.1
  ·
   have hbd:∀ (f1 f2 f3 f4:SRow (ZMod N)) (u v p q:ZMod N),
    f1∈F→ f2∈F→ f3∈F→ f4∈F→
    f1≠ f2→ f1≠ f3→ f1≠ f4→ f2≠ f3→ f2≠ f4→ f3≠ f4→
    f1.1={b,u}→ f2.1={b,v}→ f1.2={v,p}→ f2.2={u,q}→
    u≠ b→ v≠ b→ u≠ v→ p≠ v→ p≠ u→ p≠ b→ q≠ u→ q≠ v→ q≠ b→ p≠ q→
    v∈f3.1→ False:=by
    intro f1 f2 f3 f4 u v p q k1 k2 k3 k4 d12 d13 d14 d23 d24 d34
     hf11 hf21 hf12 hf22 hub hvb huv hpv hpu hpb hqu hqv hqb hpq hvf3
    have hbf:v∉f4.1:=fun h=>hal k2 k3 k4 d23 d24 d34 v (hf21 ▸ by simp) hvf3 h
    have hpf4:p∈f4.1:=by
     have ⟨⟨z,hz⟩,_⟩:=f f4 (hn _ k4) f1 (hn _ k1) d14.symm;rw[mem_inter,hf12] at hz;simp only[mem_insert,mem_singleton] at hz;exact hz.2.elim (fun h=>absurd (h ▸ hz.1) hbf) (fun h=>h ▸ hz.1)
    have hbg:u∈f3.1∨q∈f3.1:=by
     have ⟨⟨z,hz⟩,_⟩:=f f3 (hn _ k3) f2 (hn _ k2) d23.symm;rw[mem_inter,hf22] at hz;simp only[mem_insert,mem_singleton] at hz;exact hz.2.elim (fun h=>Or.inl (h ▸ hz.1)) (fun h=>Or.inr (h ▸ hz.1))
    have hbh:u∈f4.1∨q∈f4.1:=by
     have ⟨⟨z,hz⟩,_⟩:=f f4 (hn _ k4) f2 (hn _ k2) d24.symm;rw[mem_inter,hf22] at hz;simp only[mem_insert,mem_singleton] at hz;exact hz.2.elim (fun h=>Or.inl (h ▸ hz.1)) (fun h=>Or.inr (h ▸ hz.1))
    have hbi:¬ (u∈f3.1∧u∈f4.1):=fun ⟨h3,h4⟩=>
     hal k1 k3 k4 d13 d14 d34 u (hf11 ▸ by simp) h3 h4
    rcases hbg with huf3 | hqf3
    ·
     have hbj:f3.1={u,v}:=(eq_of_subset_of_card_le (by
      intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
      (by rw[Finset.card_pair huv,(h2 f3 (hn _ k3)).1])).symm
     have hbk:q∈f4.1:=hbh.elim (fun h=>absurd ⟨huf3,h⟩ hbi) id
     have hbl:f4.1={p,q}:=(eq_of_subset_of_card_le (by
      intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
      (by rw[Finset.card_pair hpq,(h2 f4 (hn _ k4)).1])).symm
     have hbm:b∈f3.2:=by
      have ⟨⟨z,hz⟩,_⟩:=f f1 (hn _ k1) f3 (hn _ k3) d13;rw[mem_inter,hf11] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
      · exact hz.2
      · exact absurd hz.2 (disjoint_left.mp (hR f3 (hn _ k3)).2.2.1 huf3)
     have hbn:p∈f3.2∨q∈f3.2:=by
      have ⟨⟨z,hz⟩,_⟩:=f f4 (hn _ k4) f3 (hn _ k3) d34.symm;rw[mem_inter,hbl] at hz;simp only[mem_insert,mem_singleton] at hz;exact hz.1.elim (fun h=>Or.inl (h ▸ hz.2)) (fun h=>Or.inr (h ▸ hz.2))
     rcases hbn with hpf32 | hqf32
     · have hbo:f3.2={b,p}:=(eq_of_subset_of_card_le (by
        intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
        (by rw[Finset.card_pair hpb.symm,(h2 f3 (hn _ k3)).2])).symm
       have hj:=(hR f1 (hn _ k1)).2.2.2.2.2;have hd3:=(hR f3 (hn _ k3)).2.2.2.2.2;rw[hf11,hf12,sum_pair hub.symm,sum_pair hpv.symm] at hj;rw[hbj,hbo,sum_pair huv,sum_pair hpb.symm] at hd3
       exact hvb.symm (hinj (hEA ((hR f1 (hn _ k1)).1 (hf11 ▸ by simp)))
        (hEA ((hR f3 (hn _ k3)).1 (hbj ▸ by simp))) (by linear_combination hj - hd3))
     · have hbo:f3.2={b,q}:=(eq_of_subset_of_card_le (by
        intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
        (by rw[Finset.card_pair hqb.symm,(h2 f3 (hn _ k3)).2])).symm
       have hk:=(hR f2 (hn _ k2)).2.2.2.2.2;have hd3:=(hR f3 (hn _ k3)).2.2.2.2.2;rw[hf21,hf22,sum_pair hvb.symm,sum_pair hqu.symm] at hk;rw[hbj,hbo,sum_pair huv,sum_pair hqb.symm] at hd3
       exact hub.symm (hinj (hEA ((hR f2 (hn _ k2)).1 (hf21 ▸ by simp)))
        (hEA ((hR f3 (hn _ k3)).1 (hbj ▸ by simp))) (by linear_combination hk - hd3))
    ·
     have hbj:f3.1={v,q}:=(eq_of_subset_of_card_le (by
      intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
      (by rw[Finset.card_pair hqv.symm,(h2 f3 (hn _ k3)).1])).symm
     have hbm:b∈f3.2:=by
      have ⟨⟨z,hz⟩,_⟩:=f f2 (hn _ k2) f3 (hn _ k3) d23;rw[mem_inter,hf21] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
      · exact hz.2
      · exact absurd hz.2 (disjoint_left.mp (hR f3 (hn _ k3)).2.2.1 hvf3)
     rcases hbh with huf4 | hbk
     ·
      have hbl:f4.1={u,p}:=(eq_of_subset_of_card_le (by
       intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
       (by rw[Finset.card_pair hpu.symm,(h2 f4 (hn _ k4)).1])).symm
      have hb_f42:b∈f4.2:=by
       have ⟨⟨z,hz⟩,_⟩:=f f1 (hn _ k1) f4 (hn _ k4) d14;rw[mem_inter,hf11] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
       · exact hz.2
       · exact absurd hz.2 (disjoint_left.mp (hR f4 (hn _ k4)).2.2.1 huf4)
      have hw1:u∈f3.2∨p∈f3.2:=by
       have ⟨⟨z,hz⟩,_⟩:=f f4 (hn _ k4) f3 (hn _ k3) d34.symm;rw[mem_inter,hbl] at hz;simp only[mem_insert,mem_singleton] at hz;exact hz.1.elim (fun h=>Or.inl (h ▸ hz.2)) (fun h=>Or.inr (h ▸ hz.2))
      have hw2:v∈f4.2∨q∈f4.2:=by
       have ⟨⟨z,hz⟩,_⟩:=f f3 (hn _ k3) f4 (hn _ k4) d34;rw[mem_inter,hbj] at hz;simp only[mem_insert,mem_singleton] at hz;exact hz.1.elim (fun h=>Or.inl (h ▸ hz.2)) (fun h=>Or.inr (h ▸ hz.2))
      have hf32_p:p∈f3.2:=by
       rcases hw1 with hu32 | hp32
       · exfalso
         have hbo:f3.2={b,u}:=(eq_of_subset_of_card_le (by
          intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
          (by rw[Finset.card_pair hub.symm,(h2 f3 (hn _ k3)).2])).symm
         have hk:=(hR f2 (hn _ k2)).2.2.2.2.2;have hd3:=(hR f3 (hn _ k3)).2.2.2.2.2;rw[hf21,hf22,sum_pair hvb.symm,sum_pair hqu.symm] at hk;rw[hbj,hbo,sum_pair hqv.symm,sum_pair hub.symm] at hd3
         exact hqb (hinj (hEA ((hR f3 (hn _ k3)).1 (hbj ▸ by simp)))
          (hEA ((hR f2 (hn _ k2)).1 (hf21 ▸ by simp))) (by linear_combination hd3 - hk))
       · exact hp32
      have hf42_q:q∈f4.2:=by
       rcases hw2 with hv42 | hq42
       · exfalso
         have hbs:f4.2={b,v}:=(eq_of_subset_of_card_le (by
          intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
          (by rw[Finset.card_pair hvb.symm,(h2 f4 (hn _ k4)).2])).symm
         have hj:=(hR f1 (hn _ k1)).2.2.2.2.2;have hd4:=(hR f4 (hn _ k4)).2.2.2.2.2;rw[hf11,hf12,sum_pair hub.symm,sum_pair hpv.symm] at hj;rw[hbl,hbs,sum_pair hpu.symm,sum_pair hvb.symm] at hd4
         exact hpb (hinj (hEA ((hR f4 (hn _ k4)).1 (hbl ▸ by simp)))
          (hEA ((hR f1 (hn _ k1)).1 (hf11 ▸ by simp))) (by linear_combination hd4 - hj))
       · exact hq42
      have hbo:f3.2={b,p}:=(eq_of_subset_of_card_le (by
       intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
       (by rw[Finset.card_pair hpb.symm,(h2 f3 (hn _ k3)).2])).symm
      have hbs:f4.2={b,q}:=(eq_of_subset_of_card_le (by
       intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
       (by rw[Finset.card_pair hqb.symm,(h2 f4 (hn _ k4)).2])).symm
      have hj:=(hR f1 (hn _ k1)).2.2.2.2.2;have hk:=(hR f2 (hn _ k2)).2.2.2.2.2;have hd3:=(hR f3 (hn _ k3)).2.2.2.2.2;have hd4:=(hR f4 (hn _ k4)).2.2.2.2.2;rw[hf11,hf12,sum_pair hub.symm,sum_pair hpv.symm] at hj;rw[hf21,hf22,sum_pair hvb.symm,sum_pair hqu.symm] at hk;rw[hbj,hbo,sum_pair hqv.symm,sum_pair hpb.symm] at hd3;rw[hbl,hbs,sum_pair hpu.symm,sum_pair hqb.symm] at hd4
      have h4b:4*b=u+v+p+q:=by linear_combination hj+hk - hd3 - hd4
      have hbv:({u,v,p,q}:Finset (ZMod N))⊆A:=by
       intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl | rfl
       · exact hEA ((hR f1 (hn _ k1)).1 (hf11 ▸ by simp))
       · exact hEA ((hR f2 (hn _ k2)).1 (hf21 ▸ by simp))
       · exact hEA ((hR f1 (hn _ k1)).2.1 (hf12 ▸ by simp))
       · exact hEA ((hR f2 (hn _ k2)).2.1 (hf22 ▸ by simp))
      have hSc:#({u,v,p,q}:Finset (ZMod N))=4:=by
       rw[card_insert_of_notMem (by simp[huv,hpu.symm,hqu.symm]),
        card_insert_of_notMem (by simp[hpv.symm,hqv.symm]),
        Finset.card_pair hpq]
      have hbA:b∈A:=hEA ((hR f1 (hn _ k1)).1 (hf11 ▸ by simp))
      let mult:ZMod N→ℕ:=fun z=>if z=b then 4 else 0
      have hmc: ∑ z∈A,mult z=#({u,v,p,q}:Finset (ZMod N)):=by
       rw[hSc];simp[mult,hbA]
      have hms: ∑ z∈A,(mult z:ZMod N)*z= ∑ z∈({u,v,p,q}:Finset (ZMod N)),z:=by
       have hl: ∑ z∈A,(mult z:ZMod N)*z=4*b:=by
        have:(fun z:ZMod N=>(mult z:ZMod N)*z)=
         fun z=>if z=b then 4*z else 0:=by ext z;simp[mult]
        rw[this,Finset.sum_ite_eq',if_pos hbA]
       rw[hl,sum_insert (by simp[huv,hpu.symm,hqu.symm]),
        sum_insert (by simp[hpv.symm,hqv.symm]),
        sum_pair hpq]
       linear_combination h4b
      have hcc:=z2 hA hbv mult hmc hms b hbA;simp only[mult,ite_true] at hcc;split_ifs at hcc <;> omega
     ·
      have hbl:f4.1={p,q}:=(eq_of_subset_of_card_le (by
       intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
       (by rw[Finset.card_pair hpq,(h2 f4 (hn _ k4)).1])).symm
      have hcd:¬ (v∈f4.2∧b∈f4.2):=fun ⟨hv42,hb42⟩=>by
       have hbs:f4.2={b,v}:=(eq_of_subset_of_card_le (by
        intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
        (by rw[Finset.card_pair hvb.symm,(h2 f4 (hn _ k4)).2])).symm
       have hce:p∈f3.2:=by
        have ⟨⟨z,hz⟩,_⟩:=f f4 (hn _ k4) f3 (hn _ k3) d34.symm;rw[mem_inter,hbl] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
        · exact hz.2
        · exact absurd hz.2 (disjoint_left.mp (hR f3 (hn _ k3)).2.2.1 hqf3)
       have hbo:f3.2={b,p}:=(eq_of_subset_of_card_le (by
        intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
        (by rw[Finset.card_pair hpb.symm,(h2 f3 (hn _ k3)).2])).symm
       have hd3:=(hR f3 (hn _ k3)).2.2.2.2.2;have hd4:=(hR f4 (hn _ k4)).2.2.2.2.2;rw[hbj,hbo,sum_pair hqv.symm,sum_pair hpb.symm] at hd3;rw[hbl,hbs,sum_pair hpq,sum_pair hvb.symm] at hd4
       exact hpv (hinj (hEA ((hR f4 (hn _ k4)).1 (hbl ▸ by simp)))
        (hEA ((hR f3 (hn _ k3)).1 (hbj ▸ by simp))) (by linear_combination hd4 - hd3))
      have hcf:v∈f4.2:=by
       have ⟨⟨z,hz⟩,_⟩:=f f3 (hn _ k3) f4 (hn _ k4) d34;rw[mem_inter,hbj] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
       · exact hz.2
       · exact absurd hz.2 (disjoint_left.mp (hR f4 (hn _ k4)).2.2.1 hbk)
      have hu_f42:u∈f4.2:=by
       have ⟨⟨z,hz⟩,_⟩:=f f1 (hn _ k1) f4 (hn _ k4) d14;rw[mem_inter,hf11] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
       · exact absurd ⟨hcf,hz.2⟩ hcd
       · exact hz.2
      have hbs:f4.2={u,v}:=(eq_of_subset_of_card_le (by
       intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
       (by rw[Finset.card_pair huv,(h2 f4 (hn _ k4)).2])).symm
      have hce:p∈f3.2:=by
       have ⟨⟨z,hz⟩,_⟩:=f f4 (hn _ k4) f3 (hn _ k3) d34.symm;rw[mem_inter,hbl] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
       · exact hz.2
       · exact absurd hz.2 (disjoint_left.mp (hR f3 (hn _ k3)).2.2.1 hqf3)
      have hbo:f3.2={b,p}:=(eq_of_subset_of_card_le (by
       intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
       (by rw[Finset.card_pair hpb.symm,(h2 f3 (hn _ k3)).2])).symm
      have hj:=(hR f1 (hn _ k1)).2.2.2.2.2;have hk:=(hR f2 (hn _ k2)).2.2.2.2.2;have hd3:=(hR f3 (hn _ k3)).2.2.2.2.2;have hd4:=(hR f4 (hn _ k4)).2.2.2.2.2;rw[hf11,hf12,sum_pair hub.symm,sum_pair hpv.symm] at hj;rw[hf21,hf22,sum_pair hvb.symm,sum_pair hqu.symm] at hk;rw[hbj,hbo,sum_pair hqv.symm,sum_pair hpb.symm] at hd3;rw[hbl,hbs,sum_pair hpq,sum_pair huv] at hd4
      have h4v:4*v=u+b+p+q:=by linear_combination hk+hd3 - hj - hd4
      have hbv:({u,b,p,q}:Finset (ZMod N))⊆A:=by
       intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl | rfl
       · exact hEA ((hR f1 (hn _ k1)).1 (hf11 ▸ by simp))
       · exact hEA ((hR f1 (hn _ k1)).1 (hf11 ▸ by simp))
       · exact hEA ((hR f1 (hn _ k1)).2.1 (hf12 ▸ by simp))
       · exact hEA ((hR f2 (hn _ k2)).2.1 (hf22 ▸ by simp))
      have hSc:#({u,b,p,q}:Finset (ZMod N))=4:=by
       rw[card_insert_of_notMem (by simp[hub,hpu.symm,hqu.symm]),
        card_insert_of_notMem (by simp[hpb.symm,hqb.symm]),
        Finset.card_pair hpq]
      have hvA:v∈A:=hEA ((hR f2 (hn _ k2)).1 (hf21 ▸ by simp))
      let mult:ZMod N→ℕ:=fun z=>if z=v then 4 else 0
      have hmc: ∑ z∈A,mult z=#({u,b,p,q}:Finset (ZMod N)):=by
       rw[hSc];simp[mult,hvA]
      have hms: ∑ z∈A,(mult z:ZMod N)*z= ∑ z∈({u,b,p,q}:Finset (ZMod N)),z:=by
       have hl: ∑ z∈A,(mult z:ZMod N)*z=4*v:=by
        have:(fun z:ZMod N=>(mult z:ZMod N)*z)=
         fun z=>if z=v then 4*z else 0:=by ext z;simp[mult]
        rw[this,Finset.sum_ite_eq',if_pos hvA]
       rw[hl,sum_insert (by simp[hub,hpu.symm,hqu.symm]),
        sum_insert (by simp[hpb.symm,hqb.symm]),
        sum_pair hpq]
       linear_combination h4v
      have hcc:=z2 hA hbv mult hmc hms v hvA;simp only[mult,ite_true] at hcc;split_ifs at hcc <;> omega
   rcases hco with ha3 | ha4 | hc3 | hc4
   · exact hbd e2 e1 e3 e4 c a y x g2 g1 g3 g4 n12.symm n23 n24 n13 n14 n34
      he2 he1 hi hh hcb n o.symm hya hyc hyb hxc hxa hxb haw.symm ha3
   · exact hbd e2 e1 e4 e3 c a y x g2 g1 g4 g3 n12.symm n24 n23 n14 n13 n34.symm
      he2 he1 hi hh hcb n o.symm hya hyc hyb hxc hxa hxb haw.symm ha4
   · exact hbd e1 e2 e3 e4 a c x y g1 g2 g3 g4 n12 n13 n14 n23 n24 n34
      he1 he2 hh hi n hcb o hxc hxa hxb hya hyc hyb haw hc3
   · exact hbd e1 e2 e4 e3 a c x y g1 g2 g4 g3 n12 n14 n13 n24 n23 n34.symm
      he1 he2 hh hi n hcb o hxc hxa hxb hya hyc hyb haw hc4
  ·
   push Not at hco
   have ⟨ha3,ha4,hc3,hc4⟩:=hco;have hx3:x∈e3.1:=hm13.elim (fun h=>absurd h hc3) id;have hx4:x∈e4.1:=hm14.elim (fun h=>absurd h hc4) id;have hy3:y∈e3.1:=hm23.elim (fun h=>absurd h ha3) id;have hy4:y∈e4.1:=hm24.elim (fun h=>absurd h ha4) id
   have h3eq:e3.1={x,y}:=(eq_of_subset_of_card_le (by
    intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
    (by rw[Finset.card_pair haw,(h2 e3 (hn _ g3)).1])).symm
   have h4eq:e4.1={x,y}:=(eq_of_subset_of_card_le (by
    intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
    (by rw[Finset.card_pair haw,(h2 e4 (hn _ g4)).1])).symm
   exact n34 (g (hn _ g3) (hn _ g4) (h3eq.trans h4eq.symm))
 by_cases d23:(r2.1∩r3.1).Nonempty
 · exact hao r2 r3 r1 r4 hf2 hf3 hf1 hf4 h23 h12.symm h24 h13.symm h34 h14 d23
 by_cases d24:(r2.1∩r4.1).Nonempty
 · exact hao r2 r4 r1 r3 hf2 hf4 hf1 hf3 h24 h12.symm h23 h14.symm h34.symm h13 d24
 by_cases d34:(r3.1∩r4.1).Nonempty
 · exact hao r3 r4 r1 r2 hf3 hf4 hf1 hf2 h34 h13.symm h23.symm h14.symm h24.symm h12 d34
 exact ho r1 r2 r3 r4 hf1 hf2 hf3 hf4 h12 h13 h14 h23 h24 h34
  ⟨Finset.not_nonempty_iff_eq_empty.mp d23 |> disjoint_iff_inter_eq_empty.mpr,
   Finset.not_nonempty_iff_eq_empty.mp d24 |> disjoint_iff_inter_eq_empty.mpr,
   Finset.not_nonempty_iff_eq_empty.mp d34 |> disjoint_iff_inter_eq_empty.mpr⟩
lemma z17 {n:ℕ} (f:Fin n→ Fin n) (hf:StrictMono f) (k:Fin n) :
 f k=k:=by
 have a:∀ i:ℕ,(hi:i< n)→ i≤(f ⟨i,hi⟩).val:=fun i=>by
  induction i with
  | zero=>intro _;exact Nat.zero_le _
  | succ i ih=>
   intro hi
   have h1:=ih (by omega)
   have h2:(f ⟨i,by omega⟩).val<(f ⟨i+1,hi⟩).val:=hf (by simp)
   omega
 have b:∀ d i:ℕ,(hi:i< n)→ n - 1 - i=d→(f ⟨i,hi⟩).val≤ i:=fun d=>by
  induction d with
  | zero=>intro i hi hd;have:=(f ⟨i,hi⟩).isLt;omega
  | succ d ih=>
   intro i hi hd
   have h1:=ih (i+1) (by omega) (by omega)
   have h2:(f ⟨i,hi⟩).val<(f ⟨i+1,by omega⟩).val:=hf (by simp)
   omega
 exact Fin.ext (le_antisymm (b (n - 1 - k.val) k.val k.isLt rfl) (a k.val k.isLt))
def z18 {α:Type*} [DecidableEq α] {E:Finset α} (π:E ≃ Fin #E) (r:SRow α):Prop:=
 ∀ x∈r.1,∀ y∈r.2,∀ (hx:x∈E) (hy:y∈E),(π ⟨x,hx⟩).val<(π ⟨y,hy⟩).val
lemma z19 {α:Type*} [DecidableEq α] (E U:Finset α) (hUE:U⊆E)
 (S:Finset (Fin #E)) (hS:#S=#U) (σ:U ≃ Fin #U) :
 (Finset.univ.filter fun π:E ≃ Fin #E=>
  (∀ u:U,π ⟨u.1,hUE u.2⟩=(S.orderIsoOfFin hS (σ u)).1)).card=
 (#E - #U).factorial:=by
 classical
 let e_img:Fin #U ↪ Fin #E:=(S.orderIsoOfFin hS).toEmbedding.trans (Function.Embedding.subtype _)
 let target:U→ Fin #E:=fun u=>e_img (σ u)
 have ht_inj:Function.Injective target:=e_img.injective.comp σ.injective
 let compE:Finset E:=Finset.univ.filter fun x=>x.1∉U
 let compF:Finset (Fin #E):=Finset.univ\S
 have a:#compE=#E - #U:=by
  have b:compE.image Subtype.val=E\U:=by
   ext x;simp only[compE,mem_image,mem_filter,mem_univ,true_and,mem_sdiff];exact ⟨fun ⟨⟨y,hy⟩,hny,hyx⟩=>hyx ▸ ⟨hy,hny⟩,fun ⟨hxE,p⟩=>⟨⟨x,hxE⟩,p,rfl⟩⟩
  rw[← card_image_of_injective compE Subtype.val_injective,b,Finset.card_sdiff_of_subset hUE]
 have c:#compF=#E - #U:=by
  rw[Finset.card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin,hS]
 have d:(Finset.univ.filter fun π:E ≃ Fin #E=>
  ∀ u:U,π ⟨u.1,hUE u.2⟩=target u).card=
  Fintype.card (compE ≃ compF):=by
  refine Finset.card_bij
   (fun π hπ=>
    {toFun:=fun x=>⟨π x.1,by
     have h:=(mem_filter.mp hπ).2;refine mem_sdiff.mpr ⟨mem_univ _,fun l=>?_⟩;rcases (S.orderIsoOfFin hS).surjective ⟨π x.1,l⟩ with ⟨k,hk⟩
     have f:π x.1=target (σ.symm k):=by
      dsimp[target,e_img];simp only[Equiv.apply_symm_apply];exact (congrArg Subtype.val hk).symm
     have g:=π.injective (f.trans (h (σ.symm k)).symm)
     exact (mem_filter.mp x.2).2 (by rw[show x.1.1=(σ.symm k).1 from congrArg Subtype.val g];exact (σ.symm k).2)⟩
     invFun:=fun y=>⟨π.symm y.1,by
      refine mem_filter.mpr ⟨mem_univ _,fun l=>?_⟩;have h:=(mem_filter.mp hπ).2 ⟨(π.symm y.1).1,l⟩
      have j:y.1=target ⟨(π.symm y.1).1,l⟩:=by
       simpa[Subtype.coe_eta] using h
      exact (mem_sdiff.mp y.2).2 (j ▸ (S.orderIsoOfFin hS _).2)⟩
     left_inv:=fun x=>Subtype.ext (π.symm_apply_apply x.1)
     right_inv:=fun y=>Subtype.ext (π.apply_symm_apply y.1)})
   (fun _ _ => mem_univ _)
   (fun π1 h1 π2 h2 b=>by
    ext x;by_cases p:x.1∈U
    · exact congrArg Fin.val (((mem_filter.mp h1).2 ⟨x.1,p⟩).trans ((mem_filter.mp h2).2 ⟨x.1,p⟩).symm)
    · have hx:x∈compE:=mem_filter.mpr ⟨mem_univ _,p⟩
      have:=congrArg (fun (e:compE ≃ compF)=>(e ⟨x,hx⟩).1.val) b
      exact this)
   (fun e _ => by
    let π:E ≃ Fin #E:=
     {toFun:=fun x=>if p:x.1∈U then target ⟨x.1,p⟩
      else (e ⟨x,mem_filter.mpr ⟨mem_univ _,p⟩⟩).1
      invFun:=fun y=>if q:y∈S then
       let u:=σ.symm ((S.orderIsoOfFin hS).symm ⟨y,q⟩)
       ⟨u.1,hUE u.2⟩
       else (e.symm ⟨y,mem_sdiff.mpr ⟨mem_univ _,q⟩⟩).1
      left_inv:=fun x=>by
       by_cases p:x.1∈U
       · simp only[dif_pos p];have l:target ⟨x.1,p⟩∈S:=(S.orderIsoOfFin hS _).2;simp only[dif_pos l]
         have:(S.orderIsoOfFin hS).symm ⟨target ⟨x.1,p⟩,l⟩=σ ⟨x.1,p⟩:=by
          apply (S.orderIsoOfFin hS).injective
          simp only[OrderIso.apply_symm_apply];exact Subtype.ext (by simp[target,e_img])
         simp[this]
       · simp only[dif_neg p]
         have m:(e ⟨x,mem_filter.mpr ⟨mem_univ _,p⟩⟩).1∉S:=
          (mem_sdiff.mp (e _).2).2
         simp only[dif_neg m];exact congrArg Subtype.val (e.symm_apply_apply _)
      right_inv:=fun y=>by
       by_cases q:y∈S
       · simp only[dif_pos q];have hu:(σ.symm ((S.orderIsoOfFin hS).symm ⟨y,q⟩)).1∈U:=(σ.symm _).2;simp only[dif_pos hu];dsimp[target,e_img];simp
       · simp only[dif_neg q]
         have n:(e.symm ⟨y,mem_sdiff.mpr ⟨mem_univ _,q⟩⟩).1.1∉U:=
          (mem_filter.mp (e.symm _).2).2
         simp only[dif_neg n];exact congrArg Subtype.val (e.apply_symm_apply _)}
    refine ⟨π,mem_filter.mpr ⟨mem_univ _,fun u=>by simp[π,u.2]⟩,?_⟩;ext ⟨x,hx⟩;simp[π,(mem_filter.mp hx).2])
 change (Finset.univ.filter fun π:E ≃ Fin #E=>∀ u:U,π ⟨u.1,hUE u.2⟩=target u).card=(#E - #U).factorial
 have o:compE ≃ compF:=Fintype.equivOfCardEq (by simp only[Fintype.card_coe,a,c])
 rw[d,Fintype.card_congr (Equiv.equivCongr (Equiv.refl compE) o.symm),
  Fintype.card_perm,Fintype.card_coe,a]
lemma z1a {α:Type*} [DecidableEq α] (E U:Finset α) (hUE:U⊆E) (σ:U ≃ Fin #U) :
 (Finset.univ.filter fun π:E ≃ Fin #E=>
  ∀ u v:U,(π ⟨u.1,hUE u.2⟩).val<(π ⟨v.1,hUE v.2⟩).val↔(σ u).val<(σ v).val).card=
 Nat.choose #E #U*(#E - #U).factorial:=by
 classical
 let slots:Finset (Finset (Fin #E)):=Finset.univ.powersetCard #U
 let fiber:Finset (Fin #E)→ Finset (E ≃ Fin #E):=fun S=>
  if hS:#S=#U then
   Finset.univ.filter fun π:E ≃ Fin #E=>
    ∀ u:U,π ⟨u.1,hUE u.2⟩=(S.orderIsoOfFin hS (σ u)).1
  else ∅
 have a:(Finset.univ.filter fun π:E ≃ Fin #E=>
  ∀ u v:U,(π ⟨u.1,hUE u.2⟩).val<(π ⟨v.1,hUE v.2⟩).val↔(σ u).val<(σ v).val)=
  slots.biUnion fiber:=by
  ext π;simp only[mem_filter,mem_univ,true_and,mem_biUnion,slots,
   mem_powersetCard,subset_univ,true_and,fiber]
  constructor
  · intro q
    let S:Finset (Fin #E):=U.attach.image fun u=>π ⟨u.1,hUE u.2⟩
    have hS:#S=#U:=by
     dsimp[S];have b:Function.Injective (fun u:U=>π ⟨u.1,hUE u.2⟩):=
      fun u v h=>Subtype.ext (congrArg (fun z:E=>z.1) (π.injective h))
     rw[card_image_of_injective _ b,card_attach]
    refine ⟨S,hS,?_⟩;rw[dif_pos hS];simp only[mem_filter,mem_univ,true_and]
    let f1:Fin #U→ S:=fun k=>⟨π ⟨(σ.symm k).1,hUE (σ.symm k).2⟩,
     mem_image.mpr ⟨σ.symm k,mem_attach _ _,rfl⟩⟩
    have c:StrictMono f1:=fun k1 k2 hlt=>by
     show (π ⟨(σ.symm k1).1,hUE (σ.symm k1).2⟩).val<(π ⟨(σ.symm k2).1,hUE (σ.symm k2).2⟩).val
     rw[q];simpa using hlt
    have d:Function.Surjective f1:=fun ⟨y,hy⟩=>by
     rcases mem_image.mp hy with ⟨u,_,rfl⟩
     exact ⟨σ u,Subtype.ext (by simp[f1])⟩
    have e:∀ k:Fin #U,(f1 k).1=(S.orderIsoOfFin hS k).1:=by
     let e1:Fin #U ≃o S:=OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f1 c) d
     have f:StrictMono (fun k=>(S.orderIsoOfFin hS).symm (e1 k)):=
      (S.orderIsoOfFin hS).symm.strictMono.comp e1.strictMono
     intro k;have hk:=z17 _ f k
     have:=congrArg (fun x=>(S.orderIsoOfFin hS x).1) hk
     simp only[Function.comp_apply,OrderIso.apply_symm_apply] at this;exact this
    intro u
    have:=e (σ u)
    simpa[f1] using this
  · rintro ⟨S,hS,hπ⟩;rw[dif_pos hS,mem_filter] at hπ;intro u v;rw[hπ.2 u,hπ.2 v];exact (S.orderIsoOfFin hS).lt_iff_lt
 have g:(slots:Set (Finset (Fin #E))).PairwiseDisjoint fiber:=by
  intro S1 h1 S2 h2 hne;have j:=(mem_powersetCard.mp h1).2;have l:=(mem_powersetCard.mp h2).2;refine disjoint_left.mpr fun π hπ1 hπ2=>hne ?_;dsimp[fiber] at hπ1 hπ2;rw[dif_pos j] at hπ1;rw[dif_pos l] at hπ2;have m:∀ u:U,π ⟨u.1,hUE u.2⟩=(S1.orderIsoOfFin j (σ u)).1:=(mem_filter.mp hπ1).2;have n:∀ u:U,π ⟨u.1,hUE u.2⟩=(S2.orderIsoOfFin l (σ u)).1:=(mem_filter.mp hπ2).2;ext y;constructor
  · intro hy;rcases (S1.orderIsoOfFin j).surjective ⟨y,hy⟩ with ⟨k,hk⟩
    have:=(m (σ.symm k)).symm.trans (n (σ.symm k))
    simp only[Equiv.apply_symm_apply] at this;have p:y=(S2.orderIsoOfFin l k).1:=(congrArg Subtype.val hk).symm.trans this;exact p ▸ (S2.orderIsoOfFin l k).2
  · intro hy;rcases (S2.orderIsoOfFin l).surjective ⟨y,hy⟩ with ⟨k,hk⟩
    have:=(n (σ.symm k)).symm.trans (m (σ.symm k))
    simp only[Equiv.apply_symm_apply] at this;have p:y=(S1.orderIsoOfFin j k).1:=(congrArg Subtype.val hk).symm.trans this;exact p ▸ (S1.orderIsoOfFin j k).2
 rw[a,card_biUnion g]
 calc ∑ S∈slots,(fiber S).card
     = ∑ _S∈slots,(#E - #U).factorial:=sum_congr rfl fun S hS=>by
         have hc:=(mem_powersetCard.mp hS).2;dsimp[fiber];rw[dif_pos hc];exact z19 E U hUE S hc σ
   _ = slots.card*(#E - #U).factorial:=by simp
   _ = Nat.choose #E #U*(#E - #U).factorial:=by
         simp[slots,card_powersetCard,Fintype.card_fin]
lemma z1b {α:Type*} [DecidableEq α] (P Q:Finset α) (hd:Disjoint P Q) :
 (Finset.univ.filter fun σ:(P∪Q:Finset α) ≃ Fin #(P∪Q)=>
  ∀ x∈P,∀ y∈Q,∀ (hx:x∈P∪Q) (hy:y∈P∪Q),
   (σ ⟨x,hx⟩).val<(σ ⟨y,hy⟩).val).card=
 (#P).factorial*(#Q).factorial:=by
 classical
 let U:=P∪Q
 have hUc:#U=#P+#Q:=card_union_of_disjoint hd;have c:∀ (σ:U ≃ Fin #U),
  (∀ x∈P,∀ y∈Q,∀ (hx:x∈U) (hy:y∈U),(σ ⟨x,hx⟩).val<(σ ⟨y,hy⟩).val)→
  ∀ x:P,(σ ⟨x.1,Finset.mem_union_left _ x.2⟩).val<#P:=by
  intro σ hσ x;have d:Disjoint
   (Finset.univ.filter fun k:Fin #U=>k.val≤(σ ⟨x.1,Finset.mem_union_left _ x.2⟩).val)
   (Q.attach.image fun y=>σ ⟨y.1,Finset.mem_union_right _ y.2⟩):=by
   refine disjoint_left.mpr fun k hk1 hk2=>?_;rcases mem_image.mp hk2 with ⟨y,_,rfl⟩;have h1:=(mem_filter.mp hk1).2;have h2:=hσ x.1 x.2 y.1 y.2 (Finset.mem_union_left _ x.2) (Finset.mem_union_right _ y.2);omega
  have f:=Finset.card_le_univ (
   (Finset.univ.filter fun k:Fin #U=>k.val≤(σ ⟨x.1,Finset.mem_union_left _ x.2⟩).val)∪
   (Q.attach.image fun y=>σ ⟨y.1,Finset.mem_union_right _ y.2⟩))
  have g:Function.Injective (fun y:Q=>σ ⟨y.1,Finset.mem_union_right _ y.2⟩):=
   fun a b h=>Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective h))
  rw[card_union_of_disjoint d,
   card_image_of_injective _ g,
   card_attach,Fintype.card_fin] at f
  have j:(Finset.univ.filter fun k:Fin #U=>k.val≤(σ ⟨x.1,Finset.mem_union_left _ x.2⟩).val).card=
   (σ ⟨x.1,Finset.mem_union_left _ x.2⟩).val+1:=by
   have hb:=Finset.card_bij (fun (k:Fin #U) _ => k.val)
    (s:=Finset.univ.filter fun k:Fin #U=>k.val≤(σ ⟨x.1,Finset.mem_union_left _ x.2⟩).val)
    (t:=Finset.range ((σ ⟨x.1,Finset.mem_union_left _ x.2⟩).val+1))
    (fun k hk=>mem_range.mpr (by have:=(mem_filter.mp hk).2;omega))
    (fun _ _ _ _ h=>Fin.ext h)
    (fun m hm=>⟨⟨m,Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hm)) (σ ⟨x.1,Finset.mem_union_left _ x.2⟩).isLt⟩,
     mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ (mem_range.mp hm)⟩,rfl⟩)
   rw[hb,card_range]
  omega
 have l:∀ (σ:U ≃ Fin #U),
  (∀ x∈P,∀ y∈Q,∀ (hx:x∈U) (hy:y∈U),(σ ⟨x,hx⟩).val<(σ ⟨y,hy⟩).val)→
  ∀ y:Q,#P≤(σ ⟨y.1,Finset.mem_union_right _ y.2⟩).val:=by
  intro σ hσ y;have n:(P.attach.image fun x=>σ ⟨x.1,Finset.mem_union_left _ x.2⟩)⊆
   Finset.univ.filter fun k:Fin #U=>k.val<(σ ⟨y.1,Finset.mem_union_right _ y.2⟩).val:=fun k hk=>by
   rcases mem_image.mp hk with ⟨x,_,rfl⟩;exact mem_filter.mpr ⟨mem_univ _,hσ x.1 x.2 y.1 y.2 _ _⟩
  have hc:=card_le_card n;have o:Function.Injective (fun x:P=>σ ⟨x.1,Finset.mem_union_left _ x.2⟩):=
   fun a b h=>Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective h))
  rw[card_image_of_injective _ o,card_attach] at hc;have j:(Finset.univ.filter fun k:Fin #U=>k.val<(σ ⟨y.1,Finset.mem_union_right _ y.2⟩).val).card=
   (σ ⟨y.1,Finset.mem_union_right _ y.2⟩).val:=by
   have hb:=Finset.card_bij (fun (k:Fin #U) _ => k.val)
    (s:=Finset.univ.filter fun k:Fin #U=>k.val<(σ ⟨y.1,Finset.mem_union_right _ y.2⟩).val)
    (t:=Finset.range (σ ⟨y.1,Finset.mem_union_right _ y.2⟩).val)
    (fun k hk=>mem_range.mpr (mem_filter.mp hk).2)
    (fun _ _ _ _ h=>Fin.ext h)
    (fun m hm=>⟨⟨m,lt_trans (mem_range.mp hm) (σ ⟨y.1,Finset.mem_union_right _ y.2⟩).isLt⟩,
     mem_filter.mpr ⟨mem_univ _,mem_range.mp hm⟩,rfl⟩)
   rw[hb,card_range]
  omega
 have p:(Finset.univ.filter fun σ:U ≃ Fin #U=>
  ∀ x∈P,∀ y∈Q,∀ (hx:x∈U) (hy:y∈U),(σ ⟨x,hx⟩).val<(σ ⟨y,hy⟩).val).card=
  Fintype.card ((P ≃ Fin #P)×(Q ≃ Fin #Q)):=by
  refine Finset.card_bij (t:=Finset.univ)
   (fun σ hσ=>
    have h:=(mem_filter.mp hσ).2
    let fP:P→ Fin #P:=fun x=>⟨(σ ⟨x.1,Finset.mem_union_left _ x.2⟩).val,c σ h x⟩
    have q:Function.Injective fP:=fun a b hab=>by
     have hv:(σ ⟨a.1,Finset.mem_union_left _ a.2⟩).val=(σ ⟨b.1,Finset.mem_union_left _ b.2⟩).val:=by
      have:=congrArg Fin.val hab;exact this
     exact Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective (Fin.ext hv)))
    let fQ:Q→ Fin #Q:=fun y=>
     ⟨(σ ⟨y.1,Finset.mem_union_right _ y.2⟩).val - #P,by
      have h1:=l σ h y;have h2:=(σ ⟨y.1,Finset.mem_union_right _ y.2⟩).isLt;omega⟩
    have r:Function.Injective fQ:=fun a b hab=>by
     have ha:=l σ h a;have hb:=l σ h b;have hv:(σ ⟨a.1,Finset.mem_union_right _ a.2⟩).val - #P=(σ ⟨b.1,Finset.mem_union_right _ b.2⟩).val - #P:=
      congrArg Fin.val hab
     have v:(σ ⟨a.1,Finset.mem_union_right _ a.2⟩).val=(σ ⟨b.1,Finset.mem_union_right _ b.2⟩).val:=by
      have:=congrArg (·+#P) hv
      rwa [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at this
     exact Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective (Fin.ext v)))
    (Equiv.ofBijective fP ((Fintype.bijective_iff_injective_and_card fP).mpr ⟨q,by simp⟩),
     Equiv.ofBijective fQ ((Fintype.bijective_iff_injective_and_card fQ).mpr ⟨r,by simp⟩)))
   (fun _ _ => mem_univ _)
   (fun σ1 h1 σ2 h2 heq=>by
    have w:=congrArg Prod.fst heq;have he:=congrArg Prod.snd heq;ext u;rcases mem_union.mp u.2 with hn | hh
    · have:=congrArg (fun (e:P ≃ Fin #P)=>(e ⟨u.1,hn⟩).val) w;exact this
    · have h1g:=l σ1 (mem_filter.mp h1).2 ⟨u.1,hh⟩
      have h2g:=l σ2 (mem_filter.mp h2).2 ⟨u.1,hh⟩;have hv:(σ1 ⟨u.1,Finset.mem_union_right _ hh⟩).val - #P=(σ2 ⟨u.1,Finset.mem_union_right _ hh⟩).val - #P:=
       congrArg (fun (e:Q ≃ Fin #Q)=>(e ⟨u.1,hh⟩).val) he
      have v:(σ1 u).val=(σ2 u).val:=by
       have e1:(⟨u.1,Finset.mem_union_right _ hh⟩:U)=u:=Subtype.ext rfl;rw[e1] at h1g h2g hv;omega
      exact v)
   (fun ⟨eP,eQ⟩ _ => by
    let σ:U ≃ Fin #U:=
     {toFun:=fun u=>if hn:u.1∈P then ⟨(eP ⟨u.1,hn⟩).val,by have:=(eP ⟨u.1,hn⟩).isLt;omega⟩
      else ⟨#P+(eQ ⟨u.1,(mem_union.mp u.2).resolve_left hn⟩).val,
       by have:=(eQ ⟨u.1,(mem_union.mp u.2).resolve_left hn⟩).isLt;omega⟩
      invFun:=fun k=>if hk:k.val<#P then
       ⟨(eP.symm ⟨k.val,hk⟩).1,Finset.mem_union_left _ (eP.symm ⟨k.val,hk⟩).2⟩
       else ⟨(eQ.symm ⟨k.val - #P,by have:=k.isLt;omega⟩).1,
        Finset.mem_union_right _ (eQ.symm ⟨k.val - #P,by have:=k.isLt;omega⟩).2⟩
      left_inv:=fun u=>by
       by_cases hn:u.1∈P
       · simp only[dif_pos hn,(eP ⟨u.1,hn⟩).isLt,↓reduceDIte];ext;simp
       · have hh:=(mem_union.mp u.2).resolve_left hn
         simp only[dif_neg hn,show ¬ (#P+(eQ ⟨u.1,hh⟩).val<#P) by omega,↓reduceDIte]
         ext;simp[show #P+(eQ ⟨u.1,hh⟩).val - #P=(eQ ⟨u.1,hh⟩).val by omega]
      right_inv:=fun k=>by
       by_cases hk:k.val<#P
       · simp only[dif_pos hk,(eP.symm ⟨k.val,hk⟩).2,↓reduceDIte];ext;simp
       · have hQ:=(eQ.symm ⟨k.val - #P,by have:=k.isLt;omega⟩).2
         have hnP:(eQ.symm ⟨k.val - #P,by have:=k.isLt;omega⟩).1∉P:=disjoint_right.mp hd hQ;simp only[dif_neg hk,dif_neg hnP];ext;simp;omega}
    refine ⟨σ,mem_filter.mpr ⟨mem_univ _,fun x hx y hy hxU hyU=>?_⟩,?_⟩
    · have hyP:y∉P:=disjoint_right.mp hd hy;dsimp only[σ,Equiv.coe_fn_mk];rw[dif_pos hx,dif_neg hyP];exact Nat.lt_of_lt_of_le (eP ⟨x,hx⟩).isLt (Nat.le_add_right _ _)
    · ext x
      · simp[σ,x.2]
      · have hxP:x.1∉P:=disjoint_right.mp hd x.2;simp[σ,hxP])
 rw[p,Fintype.card_prod,
  Fintype.card_congr (Equiv.equivCongr (Equiv.refl P) (Fintype.equivOfCardEq (by simp only[Fintype.card_coe,Fintype.card_fin]:Fintype.card (Fin #P)=Fintype.card P))),
  Fintype.card_congr (Equiv.equivCongr (Equiv.refl Q) (Fintype.equivOfCardEq (by simp only[Fintype.card_coe,Fintype.card_fin]:Fintype.card (Fin #Q)=Fintype.card Q))),
  Fintype.card_perm,Fintype.card_perm,Fintype.card_coe,Fintype.card_coe]
lemma z1c {α:Type*} [DecidableEq α] (E:Finset α) (r:SRow α)
 (h1:r.1⊆E) (h2:r.2⊆E) (hd:Disjoint r.1 r.2) :
 ((Finset.univ.filter fun π:E ≃ Fin #E=>z18 π r).card:ℚ)=
 (#E).factorial*z6 r:=by
 classical
 let U:=r.1∪r.2
 have c:U⊆E:=union_subset h1 h2;have d:#U=#r.1+#r.2:=card_union_of_disjoint hd
 let goodOrders:Finset (U ≃ Fin #U):=Finset.univ.filter fun σ=>
  ∀ x∈r.1,∀ y∈r.2,∀ (hx:x∈U) (hy:y∈U),(σ ⟨x,hx⟩).val<(σ ⟨y,hy⟩).val
 have e:(Finset.univ.filter fun π:E ≃ Fin #E=>z18 π r)=
  goodOrders.biUnion fun σ=>Finset.univ.filter fun π:E ≃ Fin #E=>
   ∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ u).val<(σ v).val:=by
  ext π;simp only[mem_filter,mem_univ,true_and,mem_biUnion,goodOrders]
  constructor
  · intro t
    let S:Finset (Fin #E):=U.attach.image fun u=>π ⟨u.1,c u.2⟩
    have hS:#S=#U:=by
     dsimp[S];have f:Function.Injective (fun a:U=>π ⟨a.1,c a.2⟩):=
      fun a b h=>Subtype.ext (congrArg (fun z:E=>z.1) (π.injective h))
     rw[card_image_of_injective _ f,card_attach]
    let σ:U ≃ Fin #U:=
     {toFun:=fun u=>(S.orderIsoOfFin hS).symm ⟨π ⟨u.1,c u.2⟩,mem_image.mpr ⟨u,mem_attach _ _,rfl⟩⟩
      invFun:=fun k=>⟨(π.symm (S.orderIsoOfFin hS k).1).1,by
       have hm:=(S.orderIsoOfFin hS k).2;rcases mem_image.mp hm with ⟨u,_,hu⟩
       have:π.symm (S.orderIsoOfFin hS k).1=⟨u.1,c u.2⟩:=by
        apply π.injective;simpa using hu.symm
       rw[congrArg Subtype.val this];exact u.2⟩
      left_inv:=fun u=>by ext;simp
      right_inv:=fun k=>by apply (S.orderIsoOfFin hS).injective;ext;simp}
    have g:∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ u).val<(σ v).val:=fun u v=>by
     have:=(S.orderIsoOfFin hS).lt_iff_lt (x:=σ u) (y:=σ v)
     simpa[σ] using this
    exact ⟨σ,fun x hx y hy hxU hyU=>(g ⟨x,hxU⟩ ⟨y,hyU⟩).mp (t x hx y hy (c hxU) (c hyU)),g⟩
  · rintro ⟨σ,hσ,g⟩ x hx y hy hxE hyE;exact (g ⟨x,Finset.mem_union_left _ hx⟩ ⟨y,Finset.mem_union_right _ hy⟩).mpr (hσ x hx y hy _ _)
 have j:(goodOrders:Set (U ≃ Fin #U)).PairwiseDisjoint fun σ=>
  Finset.univ.filter fun π:E ≃ Fin #E=>
   ∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ u).val<(σ v).val:=by
  intro σ1 _ σ2 _ hne;refine disjoint_left.mpr fun π h1 h2=>hne ?_;have l:=(mem_filter.mp h1).2;have m:=(mem_filter.mp h2).2
  have n:StrictMono (fun k=>σ1 (σ2.symm k)):=fun k1 k2 hlt=>by
   have:=(l (σ2.symm k1) (σ2.symm k2)).symm.trans (m (σ2.symm k1) (σ2.symm k2))
   exact this.mpr (by simpa using hlt)
  have o:∀ k,σ1 (σ2.symm k)=k:=z17 _ n;ext u
  have:=o (σ2 u);simp only[Equiv.symm_apply_apply] at this
  exact (congrArg Fin.val this)
 rw[e,card_biUnion j];have p:(∑ σ∈goodOrders,(Finset.univ.filter fun π:E ≃ Fin #E=>
  ∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ u).val<(σ v).val).card)*
  Nat.choose (#r.1+#r.2) #r.1=(#E).factorial:=by
  calc _ = goodOrders.card*(Nat.choose #E #U*(#E - #U).factorial)*Nat.choose (#r.1+#r.2) #r.1:=by
            congr 1;exact (sum_congr rfl fun σ _ => z1a E U c σ).trans (by simp)
    _ = ((#r.1).factorial*(#r.2).factorial*Nat.choose (#r.1+#r.2) #r.1)*
          (Nat.choose #E #U*(#E - #U).factorial):=by
            rw[z1b r.1 r.2 hd];ring
    _ = (#U).factorial*(Nat.choose #E #U*(#E - #U).factorial):=by
            rw[d];congr 1
            have:=Nat.choose_mul_factorial_mul_factorial (show #r.1≤#r.1+#r.2 by omega)
            rw[show #r.1+#r.2 - #r.1=#r.2 by omega] at this;linarith
    _ = (#E).factorial:=by
            have q:#U≤#E:=card_le_card c
            have:=Nat.choose_mul_factorial_mul_factorial q
            linarith
 have s:(0:ℚ)< Nat.choose (#r.1+#r.2) #r.1:=by exact_mod_cast Nat.choose_pos (by omega)
 have hq:((∑ σ∈goodOrders,(Finset.univ.filter fun π:E ≃ Fin #E=>
  ∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ u).val<(σ v).val).card:ℕ):ℚ)*
  Nat.choose (#r.1+#r.2) #r.1=(#E).factorial:=by exact_mod_cast p
 dsimp[z6];field_simp[s.ne'];linarith
lemma z1d {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hne:∀ r∈F,r.1.Nonempty∧r.2.Nonempty)
 (hcross:z4 F) :
 ∑ r∈F,z5 r≤1 / 2:=
 zf hsub hcross (by norm_num) fun r hr=>
  zd (card_pos.mpr (hne r hr).1) (card_pos.mpr (hne r hr).2)
lemma z1e {N:ℕ} (hN:0< N) (x:ZMod N) (hx:2*x=0) :
 x=0∨(N % 2=0∧x=((N / 2:ℕ):ZMod N)):=by
 have:NeZero N:=⟨hN.ne' ⟩
 have hlt:=x.val_lt
 have a:N∣2*x.val:=by
  have:((2*x.val:ℕ):ZMod N)=0:=by push_cast;rw[ZMod.natCast_zmod_val];exact hx
  exact (ZMod.natCast_eq_zero_iff (2*x.val) N).mp this
 rcases a with ⟨k,hk⟩
 have hk_le:k≤1:=by nlinarith
 interval_cases k
 · left;have:x.val=0:=by omega
   rw[← ZMod.natCast_zmod_val x,this];norm_cast
 · right
   have h2:2*x.val=N:=by omega
   refine ⟨by omega,?_⟩
   rw[← ZMod.natCast_zmod_val x,show x.val=N / 2 by omega]
lemma z1f {N:ℕ} (hN:0< N) {A:Finset (ZMod N)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) (d:ZMod N)
 (S:Finset (ZMod N×ZMod N))
 (hS:∀ p∈S,p.1∈A∧p.2∈A∧p.1≠ p.2∧2*(p.1 - p.2)=d) :
 #S≤2:=by
 by_contra hgt
 have h3:3≤#S:=by omega
 rcases Finset.exists_subset_card_eq h3 with ⟨T,hTS,hTcard⟩;rcases Finset.card_eq_three.mp hTcard with ⟨p1,p2,p3,h12,h13,h23,hTeq⟩
 have a:=hS p1 (hTS (hTeq ▸ by simp))
 have b:=hS p2 (hTS (hTeq ▸ by simp))
 have c:=hS p3 (hTS (hTeq ▸ by simp))
 have e:(p1.1 - p1.2) - (p2.1 - p2.2)=0∨
  (N % 2=0∧(p1.1 - p1.2) - (p2.1 - p2.2)=((N / 2:ℕ):ZMod N)):=
  z1e hN _ (by linear_combination a.2.2.2 - b.2.2.2)
 have f:(p1.1 - p1.2) - (p3.1 - p3.2)=0∨
  (N % 2=0∧(p1.1 - p1.2) - (p3.1 - p3.2)=((N / 2:ℕ):ZMod N)):=
  z1e hN _ (by linear_combination a.2.2.2 - c.2.2.2)
 rcases e with h | ⟨_,h2⟩
 · have ⟨ha,hb⟩:=z16 hA hinj a.1 a.2.1 b.1 b.2.1 a.2.2.1 (sub_eq_zero.mp h);exact h12 (Prod.ext ha hb)
 · rcases f with h | ⟨_,h3' ⟩
   · have ⟨ha,hb⟩:=z16 hA hinj a.1 a.2.1 c.1 c.2.1 a.2.2.1 (sub_eq_zero.mp h);exact h13 (Prod.ext ha hb)
   · have g:p2.1 - p2.2=p3.1 - p3.2:=by linear_combination h3' - h2
     have ⟨ha,hb⟩:=z16 hA hinj b.1 b.2.1 c.1 c.2.1 b.2.2.1 g;exact h23 (Prod.ext ha hb)
lemma z20 {p q:ℕ} (hp:1≤ p) (hq:1≤ q) (h3:3≤ p∨3≤ q) :
 z8 p q≤5 / 16:=by
 suffices aux:∀ a b:ℕ,1≤ a→3≤ b→ z8 a b≤5 / 16 by
  rcases h3 with hp3 | hq3
  · rw[za];exact aux q p hq hp3
  · exact aux p q hp hq3
 intro a b ha hb;by_cases d:a=1
 · subst d
   have:2*(b+1)≤2^b:=by
    induction b,hb using Nat.le_induction with
    | base=>norm_num
    | succ k hk ih=>rw[pow_succ];omega
   unfold z8
   rw[show 1+b=b+1 by omega,Nat.choose_one_right]
   rw[div_le_div_iff₀ (by positivity) (by norm_num)]
   have hq:((b+1:ℕ):ℚ)*2≤(2:ℚ)^b:=by exact_mod_cast (by linarith:(b+1)*2≤2^b)
   rw[pow_succ];linarith
 · have c:2≤ a:=by omega
   exact ze c (by omega) (by omega)
lemma z21 {α:Type*} {r:SRow α} (h1:#r.1=2) (h2:#r.2=1) :
 z5 r=1 / 8:=by
 unfold z5;rw[h1,h2];norm_num
lemma z22 {α:Type*} [DecidableEq α] {F:Finset (SRow α)}
 (hcross:z4 F) {r0:SRow α} (hr0:r0∈F) (he:r0.1=∅∨r0.2=∅) :
 F={r0}:=by
 ext r;constructor
 · intro hr;by_contra hne
   rw[mem_singleton] at hne;have ⟨hc1,hc2⟩:=hcross r0 hr0 r hr (Ne.symm hne);rcases he with h | h
   · rw[h,Finset.empty_inter] at hc1;exact Finset.not_nonempty_empty hc1
   · rw[h,Finset.inter_empty] at hc2;exact Finset.not_nonempty_empty hc2
 · intro hr;rw[mem_singleton.mp hr];exact hr0
lemma z23 {α:Type*} {r:SRow α} {k:ℕ} (hk:k≤#r.1+#r.2) :
 z5 r≤1 / (2:ℚ)^k:=by
 unfold z5
 have a:(2:ℚ)^k≤(2:ℚ)^(#r.1+#r.2):=by
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
 exact one_div_le_one_div_of_le (by positivity:(0:ℚ)<(2:ℚ)^k) a
lemma z24 {α:Type*} [DecidableEq α] {S:Finset α} {x:α} (h:#S=2) (hx:x∈S) :
 ∃ y,y≠ x∧S={x,y}:=by
 have hc:#(S.erase x)=1:=by rw[card_erase_of_mem hx,h]
 rcases card_eq_one.mp hc with ⟨y,hy⟩;have a:=mem_erase.mp (hy ▸ Finset.mem_singleton_self y);refine ⟨y,a.1,?_⟩;ext z;simp only[mem_insert,mem_singleton]
 exact ⟨fun hz=>by by_cases b:z=x;exact Or.inl b;exact Or.inr (mem_singleton.mp (hy ▸ mem_erase.mpr ⟨b,hz⟩)),
  fun hz=>hz.elim (· ▸ hx) (· ▸ a.2)⟩
lemma z25 {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F) :
 ∑ r∈F,z6 r≤1:=by
 have a:(0:ℚ)<(#E).factorial:=by exact_mod_cast Nat.factorial_pos #E
 have b:(F:Set (SRow α)).PairwiseDisjoint
  (fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z18 π r):=by
  intro r1 hr1 r2 hr2 hne;refine disjoint_left.mpr fun π h1 h2=>?_;have c:=(mem_filter.mp h1).2;have d:=(mem_filter.mp h2).2;have ⟨hc1,hc2⟩:=hcross r1 hr1 r2 hr2 hne;rcases hc1 with ⟨x,hx⟩;rcases hc2 with ⟨y,hy⟩;have e:=mem_inter.mp hx;have f:=mem_inter.mp hy;exact lt_asymm (c x e.1 y f.2 ((hsub r1 hr1).1 e.1) ((hsub r1 hr1).2.1 f.2))
   (d y f.1 x e.2 ((hsub r2 hr2).1 f.1) ((hsub r2 hr2).2.1 e.2))
 have g:=Finset.card_le_univ (F.biUnion fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z18 π r)
 have h:Fintype.card (E ≃ Fin #E)=(#E).factorial:=by
  rw[Fintype.card_congr (Equiv.equivCongr (Equiv.refl E) (Fintype.equivOfCardEq (by simp:Fintype.card (Fin #E)=Fintype.card E))),
   Fintype.card_perm,Fintype.card_coe]
 rw[card_biUnion b,h] at g;have j: ∑ r∈F,((Finset.univ.filter fun π:E ≃ Fin #E=>z18 π r).card:ℚ)=
  (#E).factorial* ∑ r∈F,z6 r:=by
  rw[mul_sum];exact sum_congr rfl fun r hr=>z1c E r (hsub r hr).1 (hsub r hr).2.1 (hsub r hr).2.2
 have k:(#E).factorial* ∑ r∈F,z6 r≤(#E).factorial*1:=by
  rw[mul_one,← j];exact_mod_cast g
 exact le_of_mul_le_mul_left k a
lemma z26 {q:ℕ} (hq:3≤ q):z8 (q+1) q≤35 / 128:=by
 induction q,hq using Nat.le_induction with
 | base=>unfold z8;norm_num [Nat.choose]
 | succ k hk ih=>
  have a:z8 (k+2) (k+1)≤ z8 (k+1) k:=by
   unfold z8;have hc:(k+2)*(k+1)*Nat.choose (2*k+3) (k+1)=
    (2*k+3)*(2*k+2)*Nat.choose (2*k+1) k:=by
    have h4:(2*k+2+1)*Nat.choose (2*k+2) (k+1)=
     (k+2)*Nat.choose (2*k+3) (k+1):=by
     have:=Nat.choose_mul_succ_eq (2*k+2) (k+1)
     rw[show 2*k+2+1 - (k+1)=k+2 by omega] at this;linarith
    have h5:Nat.choose (2*k+2) (k+1)*(k+1)=
     (2*k+2)*Nat.choose (2*k+1) k:=by
     have:=Nat.add_one_mul_choose_eq (2*k+1) k
     linarith
    nlinarith
   have hcq:((k+2:ℕ):ℚ)*((k+1:ℕ):ℚ)*(Nat.choose (2*k+3) (k+1):ℚ)=
    ((2*k+3:ℕ):ℚ)*((2*k+2:ℕ):ℚ)*(Nat.choose (2*k+1) k:ℚ):=by
    exact_mod_cast hc
   rw[show k+2+(k+1)=2*k+3 by omega,show k+1+k=2*k+1 by omega]
   rw[div_le_div_iff₀ (by positivity) (by positivity)]
   rw[show (2:ℚ)^(2*k+3)=4*(2:ℚ)^(2*k+1) by rw[show 2*k+3=(2*k+1)+2 by omega,pow_add];ring]
   have hpos:(0:ℚ)<((k+2:ℕ):ℚ)*((k+1:ℕ):ℚ):=by positivity
   have hmul:(Nat.choose (2*k+3) (k+1):ℚ)≤4*(Nat.choose (2*k+1) k:ℚ):=by
    nlinarith [show ((2*k+3:ℕ):ℚ)*((2*k+2:ℕ):ℚ)≤4*((k+2:ℕ):ℚ)*((k+1:ℕ):ℚ) by push_cast;nlinarith]
   have b:Nat.choose (2*k+3) (k+2)=Nat.choose (2*k+3) (k+1):=by
    have:=Nat.choose_symm (by omega:k+1≤2*k+3);rwa [show 2*k+3 - (k+1)=k+2 by omega] at this
   have c:Nat.choose (2*k+1) (k+1)=Nat.choose (2*k+1) k:=by
    have:=Nat.choose_symm (by omega:k≤2*k+1);rwa [show 2*k+1 - k=k+1 by omega] at this
   rw[b,c];nlinarith [show (0:ℚ)≤(2:ℚ)^(2*k+1) by positivity]
  exact a.trans ih
lemma z27 {q:ℕ} (hq:1≤ q):z8 (q+2) q≤1 / 4:=by
 induction q,hq using Nat.le_induction with
 | base=>unfold z8;norm_num [Nat.choose]
 | succ k hk ih=>
  have a:z8 (k+3) (k+1)≤ z8 (k+2) k:=by
   unfold z8;have hc:(k+3)*(k+1)*Nat.choose (2*k+4) (k+1)=
    (2*k+4)*(2*k+3)*Nat.choose (2*k+2) k:=by
    have h4:(2*k+3+1)*Nat.choose (2*k+3) (k+1)=
     (k+3)*Nat.choose (2*k+4) (k+1):=by
     have:=Nat.choose_mul_succ_eq (2*k+3) (k+1)
     rw[show 2*k+3+1 - (k+1)=k+3 by omega] at this;linarith
    have h5:Nat.choose (2*k+3) (k+1)*(k+1)=
     (2*k+3)*Nat.choose (2*k+2) k:=by
     have:=Nat.add_one_mul_choose_eq (2*k+2) k
     linarith
    nlinarith
   have hcq:((k+3:ℕ):ℚ)*((k+1:ℕ):ℚ)*(Nat.choose (2*k+4) (k+1):ℚ)=
    ((2*k+4:ℕ):ℚ)*((2*k+3:ℕ):ℚ)*(Nat.choose (2*k+2) k:ℚ):=by
    exact_mod_cast hc
   rw[show k+3+(k+1)=2*k+4 by omega,show k+2+k=2*k+2 by omega]
   rw[div_le_div_iff₀ (by positivity) (by positivity)]
   rw[show (2:ℚ)^(2*k+4)=4*(2:ℚ)^(2*k+2) by rw[show 2*k+4=(2*k+2)+2 by omega,pow_add];ring]
   have hpos:(0:ℚ)<((k+3:ℕ):ℚ)*((k+1:ℕ):ℚ):=by positivity
   have hmul:(Nat.choose (2*k+4) (k+1):ℚ)≤4*(Nat.choose (2*k+2) k:ℚ):=by
    nlinarith [show ((2*k+4:ℕ):ℚ)*((2*k+3:ℕ):ℚ)≤4*((k+3:ℕ):ℚ)*((k+1:ℕ):ℚ) by push_cast;nlinarith]
   have b:Nat.choose (2*k+4) (k+3)=Nat.choose (2*k+4) (k+1):=by
    have:=Nat.choose_symm (by omega:k+1≤2*k+4);rwa [show 2*k+4 - (k+1)=k+3 by omega] at this
   have c:Nat.choose (2*k+2) (k+2)=Nat.choose (2*k+2) k:=by
    have:=Nat.choose_symm (by omega:k≤2*k+2);rwa [show 2*k+2 - k=k+2 by omega] at this
   rw[b,c];nlinarith [show (0:ℚ)≤(2:ℚ)^(2*k+2) by positivity]
  exact a.trans ih
section CD_SEC
variable [hss_cd:Fact (∀{N:ℕ}(hN:0< N){A E:Finset (ZMod N)},E⊆A→ IsValidMod A→ Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠ s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→ let rm (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(2:ℚ)^(#r.1+#r.2);let rc (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(Nat.choose (#r.1+#r.2) #r.1:ℚ);((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→ ∑ r∈F,rc r≤1)∧(∀ M⊆F,(∀ r∈F,2≤#r.1∧3≤#r.2)→∀ d:ZMod N,(∀ r∈M,#r.1=2∧#r.2=3∧ ∑ x∈r.1,x- ∑ x∈r.2,x=d)→((∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3))∨∃ e:ZMod N,∀ r∈F,r∉M→#r.1=2→#r.2=3→ ∑ x∈r.1,x- ∑ x∈r.2,x=e)→(1+(if ∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3) then (1/9:ℚ) else 2/27))* ∑ r∈M,rc r+ ∑ r∈F\M,rc r≤1)∧∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x- ∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→ ∑ r∈F,rm r<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→ ∑ r∈F,rm r≤67/256))]
lemma z28 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F M:Finset (SRow (ZMod N))} (hMF:M⊆F)
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z4 F)
 (hsz:∀ r∈F,2≤#r.1∧3≤#r.2) {d:ZMod N}
 (hM:∀ r∈M,#r.1=2∧#r.2=3∧ ∑ x∈r.1,x - ∑ x∈r.2,x=d)
 (hoth:(∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3))∨
  ∃ e:ZMod N,∀ r∈F,r∉M→#r.1=2→#r.2=3→ ∑ x∈r.1,x - ∑ x∈r.2,x=e) :
 (1+(if ∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3) then (1 / 9:ℚ) else 2 / 27))*
  ∑ r∈M,z6 r+ ∑ r∈F\M,z6 r≤1:=
 (hss_cd.out hN hEA hA hinj hsub hcross).2.1 M hMF hsz d hM hoth
lemma z29 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z4 F)
 {d:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=d)
 (hbal:∀ r∈F,#r.1=#r.2∧1≤#r.1): ∑ r∈F,z5 r<1 / 3:=
 ((hss_cd.out hN hEA hA hinj hsub hcross).2.2 d hdisp).1 hbal
lemma z2a {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z4 F)
 {d:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=d)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1): ∑ r∈F,z5 r≤67 / 256:=
 ((hss_cd.out hN hEA hA hinj hsub hcross).2.2 d hdisp).2 hbal
lemma z2b {α:Type*} [DecidableEq α] {F:Finset (SRow α)}
 (hcr:z4 F) {r1 r2:SRow α} (h1:r1∈F) {i:α} (hi:r1.2={i})
 (h2:r2∈F) (hne:r2≠ r1):i∈r2.1:=by
 rcases (hcr r2 h2 r1 h1 hne).1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;rw[hi,mem_singleton] at z2;exact z2 ▸ z1
lemma z2c {r:ℕ} (hr:1≤ r):z8 r r≤1 / 2:=by
 induction r,hr using Nat.le_induction with
 | base=>unfold z8;norm_num [Nat.choose]
 | succ k hk ih=>
  have a:z8 (k+1) (k+1)≤ z8 k k:=by
   unfold z8
   have b:(k+1)*Nat.choose (2*k+2) (k+1)=2*(2*k+1)*Nat.choose (2*k) k:=by
    have h1:=Nat.add_one_mul_choose_eq (2*k+1) k;have h2:=Nat.choose_mul_succ_eq (2*k) k
    rw[show 2*k+1 - k=k+1 by omega] at h2;nlinarith
   rw[show k+1+(k+1)=2*k+2 by omega,show k+k=2*k by omega,
    div_le_div_iff₀ (by positivity) (by positivity),
    show (2:ℚ)^(2*k+2)=4*(2:ℚ)^(2*k) by rw[show 2*k+2=2*k+2 from rfl,pow_add];ring]
   have hcq:((k+1:ℕ):ℚ)*(Nat.choose (2*k+2) (k+1):ℚ)=
    2*((2*k+1:ℕ):ℚ)*(Nat.choose (2*k) k:ℚ):=by exact_mod_cast b
   have hmul:(Nat.choose (2*k+2) (k+1):ℚ)≤4*(Nat.choose (2*k) k:ℚ):=by
    have hpos:(0:ℚ)<((k+1:ℕ):ℚ):=by positivity
    nlinarith [show 2*((2*k+1:ℕ):ℚ)≤4*((k+1:ℕ):ℚ) by push_cast;linarith]
   nlinarith [show (0:ℚ)≤(2:ℚ)^(2*k) by positivity]
  exact a.trans ih
lemma z2d {r:ℕ} (hr:2≤ r):z8 r r≤3 / 8:=by
 induction r,hr using Nat.le_induction with
 | base=>unfold z8;norm_num [Nat.choose]
 | succ k hk ih=>
  have a:z8 (k+1) (k+1)≤ z8 k k:=by
   unfold z8
   have b:(k+1)*Nat.choose (2*k+2) (k+1)=2*(2*k+1)*Nat.choose (2*k) k:=by
    have h1:=Nat.add_one_mul_choose_eq (2*k+1) k;have h2:=Nat.choose_mul_succ_eq (2*k) k
    rw[show 2*k+1 - k=k+1 by omega] at h2;nlinarith
   rw[show k+1+(k+1)=2*k+2 by omega,show k+k=2*k by omega,
    div_le_div_iff₀ (by positivity) (by positivity),
    show (2:ℚ)^(2*k+2)=4*(2:ℚ)^(2*k) by rw[pow_add];ring]
   have hcq:((k+1:ℕ):ℚ)*(Nat.choose (2*k+2) (k+1):ℚ)=
    2*((2*k+1:ℕ):ℚ)*(Nat.choose (2*k) k:ℚ):=by exact_mod_cast b
   have hmul:(Nat.choose (2*k+2) (k+1):ℚ)≤4*(Nat.choose (2*k) k:ℚ):=by
    have hpos:(0:ℚ)<((k+1:ℕ):ℚ):=by positivity
    nlinarith [show 2*((2*k+1:ℕ):ℚ)≤4*((k+1:ℕ):ℚ) by push_cast;linarith]
   nlinarith [show (0:ℚ)≤(2:ℚ)^(2*k) by positivity]
  exact a.trans ih
lemma z2e {p q:ℕ} (hpq:1≤ p+q):z8 p q≤1 / 2:=by
 unfold z8
 have a:2*Nat.choose (p+q) p≤2^(p+q):=by
  by_cases h1:p+q=1
  · rcases (show p=0∧q=1∨p=1∧q=0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  · have h2:2≤ p+q:=by omega
    have b:∀ n k:ℕ,1≤ n→2*Nat.choose n k≤2^n:=fun n k hn=>by
     cases n with
     | zero=>omega
     | succ m=>
      by_cases g:k=0
      · subst g;simp;rw[pow_succ];have:=Nat.one_le_two_pow (n:=m);omega
      · by_cases h:k=m+1
        · subst h;simp;rw[pow_succ];have:=Nat.one_le_two_pow (n:=m);omega
        · by_cases j:m+1< k
          · rw[Nat.choose_eq_zero_of_lt j];simp
          · have c:Nat.choose (m+1) k+Nat.choose (m+1) (m+1 - k)≤2^(m+1):=by
             have:=Finset.sum_le_sum_of_subset (s:=({k,m+1 - k}:Finset ℕ))
              (t:=Finset.range (m+2)) (f:=fun i=>Nat.choose (m+1) i)
              (fun i hi=>mem_range.mpr (by simp at hi;rcases hi with rfl | rfl <;> omega))
             rw[Nat.sum_range_choose] at this;by_cases l:k=m+1 - k
             · rw[← l] at this ⊢
               have d:=z2c (r:=k) (by omega)
               unfold z8 at d
               rw[show k+k=2*k by omega,div_le_div_iff₀ (by positivity) (by positivity)] at d
               have hn':(Nat.choose (2*k) k:ℕ)*2≤2^(2*k):=by exact_mod_cast (by linarith:(Nat.choose (2*k) k:ℚ)*2≤(2:ℚ)^(2*k))
               rw[show m+1=2*k by omega];linarith
             · rw[sum_pair l] at this;exact this
            have e:Nat.choose (m+1) (m+1 - k)=Nat.choose (m+1) k:=Nat.choose_symm (by omega:k≤ m+1)
            rw[e] at c;linarith
    exact b (p+q) p hpq
 rw[div_le_div_iff₀ (by positivity) (by positivity)]
 have hq:(2:ℚ)*(Nat.choose (p+q) p:ℚ)≤(2:ℚ)^(p+q):=by exact_mod_cast a
 linarith
def dom {M:ℕ} (A:Finset (ZMod M)) (c:ZMod M):Finset (ZMod M):=
 A.filter fun x=>2*x - c∈A
def z2f {M:ℕ} (A:Finset (ZMod M)) (c:ZMod M):Finset (ZMod M):=
 (dom A c).image fun x=>2*x - c
lemma z30 {M:ℕ} {A:Finset (ZMod M)} (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (c:ZMod M):#(z2f A c)=#(dom A c):=by
 refine card_image_of_injOn fun x hx y hy he=>?_;have a:x∈A:=(mem_filter.mp hx).1;have b:y∈A:=(mem_filter.mp hy).1
 exact hinj a b (by linear_combination he)
lemma z31 {M:ℕ} (A:Finset (ZMod M)) (c v:ZMod M) :
 dom (A.image (·+v)) (c+v)=(dom A c).image (·+v):=by
 ext y;simp only[dom,mem_filter,mem_image];constructor
 · rintro ⟨⟨x,hxA,rfl⟩,⟨z,hzA,hze⟩⟩;refine ⟨x,⟨hxA,?_⟩,rfl⟩
   have:z=2*x - c:=by linear_combination hze
   rwa [← this]
 · rintro ⟨x,⟨hxA,hx2⟩,rfl⟩
   exact ⟨⟨x,hxA,rfl⟩,2*x - c,hx2,by ring⟩
lemma card_dom_translate {M:ℕ} (A:Finset (ZMod M)) (c v:ZMod M) :
 #(dom (A.image (·+v)) (c+v))=#(dom A c):=by
 rw[z31,card_image_of_injective _ (add_left_injective v)]
lemma z32 {M:ℕ} {A:Finset (ZMod M)} (v:ZMod M) (hA:IsValidMod A) :
 IsValidMod (A.image (·+v)):=by
 simpa[add_comm] using z0 1 v hA
lemma z33 {M:ℕ} {A:Finset (ZMod M)} (v:ZMod M)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) :
 Set.InjOn (fun x:ZMod M=>2*x) (A.image (·+v)):=by
 intro x hx y hy hxy;rcases mem_image.mp hx with ⟨a,ha,rfl⟩;rcases mem_image.mp hy with ⟨b,hb,rfl⟩
 have c:a=b:=hinj ha hb (by linear_combination hxy)
 rw[c]
lemma dom_inter_card_le_one {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c1 c2:ZMod M} (hne:c1≠ c2) :
 #(dom A c1∩dom A c2)≤1:=by
 refine card_le_one.mpr fun x hx y hy=>?_;have ⟨hx1,hx2⟩:=mem_inter.mp hx;have ⟨hy1,hy2⟩:=mem_inter.mp hy;have a:=mem_filter.mp hx1;have b:=mem_filter.mp hx2;have c:=mem_filter.mp hy1;have d:=mem_filter.mp hy2
 have e:(2*x - c1)+(2*y - c2)=(2*x - c2)+(2*y - c1):=by ring
 rcases z3 hA hinj a.2 d.2 b.2 c.2 e with ⟨h1,_⟩ | ⟨h1,_⟩
 · exact absurd (by linear_combination -h1:c1=c2) hne
 · exact hinj a.1 c.1 (by linear_combination h1)
lemma z34 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c:ZMod M} (h2:2≤#(dom A c)) :
 c∉A:=by
 intro b
 have hcD:c∈dom A c:=mem_filter.mpr ⟨b,by simpa[two_mul] using b⟩
 rcases exists_mem_ne (by omega:1<#(dom A c)) c with ⟨x,hxD,hxc⟩;have ⟨hxA,hx2⟩:=mem_filter.mp hxD
 have a:x+x=c+(2*x - c):=by ring
 rcases z3 hA hinj hxA hxA b hx2 a with ⟨h1,_⟩ | ⟨h1,_⟩
 · exact hxc h1
 · exact hxc (by linear_combination -h1:x=c)
lemma outSet_inter_card_le_two {M:ℕ} (hM:0< M) {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c d:ZMod M} (hne:c≠ d) :
 #(z2f A c∩z2f A d)≤2:=by
 let xc:ZMod M→ ZMod M:=fun y=>
  if h:∃ x∈dom A c,2*x - c=y then Classical.choose h else 0
 let xd:ZMod M→ ZMod M:=fun y=>
  if h:∃ x∈dom A d,2*x - d=y then Classical.choose h else 0
 have a:∀ y∈z2f A c∩z2f A d,xc y∈A∧2*xc y - c=y:=fun y hy=>by
  have h:∃ x∈dom A c,2*x - c=y:=mem_image.mp (mem_inter.mp hy).1;dsimp[xc];rw[dif_pos h];exact ⟨(mem_filter.mp (Classical.choose_spec h).1).1,(Classical.choose_spec h).2⟩
 have b:∀ y∈z2f A c∩z2f A d,xd y∈A∧2*xd y - d=y:=fun y hy=>by
  have h:∃ x∈dom A d,2*x - d=y:=mem_image.mp (mem_inter.mp hy).2;dsimp[xd];rw[dif_pos h];exact ⟨(mem_filter.mp (Classical.choose_spec h).1).1,(Classical.choose_spec h).2⟩
 let P:=(z2f A c∩z2f A d).image fun y=>(xc y,xd y)
 have e:Set.InjOn (fun y=>(xc y,xd y)) ((z2f A c∩z2f A d:Finset (ZMod M)):Set (ZMod M)):=fun y1 hy1 y2 hy2 he=>by
  have h1:=(a y1 (Finset.mem_coe.mp hy1)).2;have h2:=(a y2 (Finset.mem_coe.mp hy2)).2;have f:xc y1=xc y2:=congrArg Prod.fst he;rw[← h1,← h2,f]
 rw[← card_image_of_injOn e]
 refine z1f hM hA hinj (c - d) P fun p hp=>by
  rcases mem_image.mp hp with ⟨y,hy,rfl⟩;have hc:=a y hy;have hd:=b y hy
  exact ⟨hc.1,hd.1,fun he=>hne (by linear_combination -hc.2+hd.2+2*he),
   by linear_combination hc.2 - hd.2⟩
lemma z35 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (h0:(0:ZMod M)∉A)
 (h6:6≤#(dom A 0)) :
 ∀ g∈dom A 0,
  2*g≠ g∧
  (2*g∈dom A 0→4*g≠ g)∧
  (2*g∈dom A 0→4*g∈dom A 0→8*g≠ g):=by
 have a:∀ (C Y:Finset (ZMod M)),C⊆A→ Y⊆z2f A 0→ Disjoint C Y→
  #C=#Y→ ∑ x∈C,x=0→ Y.Nonempty→ False:=fun C Y hCA hYO hCY hcard hsum hYne=>by
  let inv:ZMod M→ ZMod M:=fun y=>
   if h:∃ x∈dom A 0,2*x - 0=y then Classical.choose h else 0
  have b:∀ y∈Y,inv y∈A∧2*inv y=y:=fun y hy=>by
   have h:∃ x∈dom A 0,2*x - 0=y:=mem_image.mp (hYO hy);dsimp[inv];rw[dif_pos h]
   exact ⟨(mem_filter.mp (Classical.choose_spec h).1).1,by simpa using (Classical.choose_spec h).2⟩
  let m:ZMod M→ℕ:=fun z=>
   (if z∈A\(C∪Y) then 1 else 0)+ ∑ y∈Y,if z=inv y then 2 else 0
  have c:C∪Y⊆A:=union_subset hCA fun y hy=>by
   rcases mem_image.mp (hYO hy) with ⟨x,hx,rfl⟩;simpa using (mem_filter.mp hx).2
  have d: ∑ z∈A,m z=#A:=by
   have h1: ∑ z∈A,(if z∈A\(C∪Y) then 1 else 0)=#(A\(C∪Y)):=by
    rw[Finset.sum_boole,Nat.cast_id];congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>(mem_sdiff.mp h).1
   have h2: ∑ z∈A,∑ y∈Y,(if z=inv y then 2 else 0)=2*#Y:=by
    rw[sum_comm]
    have:∀ y∈Y,∑ z∈A,(if z=inv y then 2 else 0)=2:=fun y hy=>by simp[(b y hy).1]
    rw[sum_congr rfl this,sum_const,smul_eq_mul,mul_comm]
   have hs:=card_sdiff_add_card_eq_card c;rw[card_union_of_disjoint hCY] at hs;rw[show ∑ z∈A,m z=_+_ from sum_add_distrib,h1,h2];omega
  have e: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈A,z:=by
   have h1: ∑ z∈A,((if z∈A\(C∪Y) then 1 else 0:ℕ):ZMod M)*z= ∑ z∈A\(C∪Y),z:=by
    calc _ = ∑ z∈A,if z∈A\(C∪Y) then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
      _ = ∑ z∈A.filter (·∈A\(C∪Y)),z:=(sum_filter _ _).symm
      _ = _:=by congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>(mem_sdiff.mp h).1
   have h2: ∑ z∈A,((∑ y∈Y,if z=inv y then 2 else 0:ℕ):ZMod M)*z= ∑ y∈Y,y:=by
    simp_rw[Nat.cast_sum,sum_mul];rw[sum_comm];refine sum_congr rfl fun y hy=>?_
    calc _ = ∑ z∈A,if z=inv y then (2:ZMod M)*z else 0:=
            sum_congr rfl fun z _ => by split_ifs <;> simp
      _ = (2:ZMod M)*inv y:=by simp[(b y hy).1]
      _ = y:=(b y hy).2
   calc _ = (∑ z∈A,((if z∈A\(C∪Y) then 1 else 0:ℕ):ZMod M)*z)+
           ∑ z∈A,((∑ y∈Y,if z=inv y then 2 else 0:ℕ):ZMod M)*z:=by
             rw[← sum_add_distrib];refine sum_congr rfl fun z _ => by simp only[m];push_cast;ring
     _ = ∑ z∈A\(C∪Y),z+ ∑ y∈Y,y:=by rw[h1,h2]
     _ = ∑ z∈A\(C∪Y),z+(∑ x∈C,x+ ∑ y∈Y,y):=by rw[hsum,zero_add]
     _ = ∑ z∈A\(C∪Y),z+ ∑ z∈C∪Y,z:=by rw[sum_union hCY]
     _ = ∑ z∈A,z:=Finset.sum_sdiff c
  have j:=hA m d e;rcases hYne with ⟨y0,hy0⟩;have k:=j (inv y0) (b y0 hy0).1
  have hge2:2≤ ∑ y∈Y,if inv y0=inv y then 2 else 0:=by
   calc 2=(if inv y0=inv y0 then 2 else 0):=by simp
     _≤ ∑ y∈Y,if inv y0=inv y then 2 else 0:=Finset.single_le_sum (f:=fun y=>if inv y0=inv y then 2 else 0) (fun _ _ => Nat.zero_le _) hy0
  dsimp[m] at k;omega
 have hO6:6≤#(z2f A 0):=by rwa [z30 hinj 0]
 intro g hg;have l:=(mem_filter.mp hg).1
 have n:2*g∈A:=by simpa using (mem_filter.mp hg).2
 refine ⟨fun h=>h0 (by simpa[show g=0 by linear_combination h] using l),?_,?_⟩
 · intro v h4
   have o:g≠2*g:=fun h=>h0 (by simpa[show g=0 by linear_combination -h] using l)
   let C:Finset (ZMod M):={g,2*g}
   have p:#C=2:=Finset.card_pair o
   have q:2≤#(z2f A 0\C):=by
    have:=Finset.card_sdiff_add_card_inter (z2f A 0) C
    have:=(card_le_card (inter_subset_right (s₁:=z2f A 0) (s₂:=C))).trans p.le;omega
   rcases Finset.exists_subset_card_eq q with ⟨Y,hYsub,hYc⟩
   exact a C Y (fun z hz=>by simp[C] at hz;exact hz.elim (· ▸ l) (· ▸ n))
    (hYsub.trans sdiff_subset)
    (disjoint_right.mpr fun z hz=>(mem_sdiff.mp (hYsub hz)).2)
    (p.trans hYc.symm)
    (by rw[sum_pair o];linear_combination h4)
    (card_pos.mp (by omega))
 · intro v hg4D h8
   have hg4A:4*g∈A:=by
    have:=(mem_filter.mp v).2
    simpa[show (2:ZMod M)*(2*g) - 0=4*g by ring] using this
   have o:g≠2*g:=fun h=>h0 (by simpa[show g=0 by linear_combination -h] using l)
   have r:2*g≠4*g:=fun h=>h0 (by simpa[show 2*g=0 by linear_combination -h] using n)
   have s:g≠4*g:=fun h=>h0 (by simpa[show g=0 by linear_combination h8+2*h] using l)
   let C:Finset (ZMod M):={g,2*g,4*g}
   have t:#C=3:=by rw[card_insert_of_notMem (by simp[o,s]),Finset.card_pair r]
   have u:3≤#(z2f A 0\C):=by
    have:=Finset.card_sdiff_add_card_inter (z2f A 0) C
    have:=(card_le_card (inter_subset_right (s₁:=z2f A 0) (s₂:=C))).trans t.le;omega
   rcases Finset.exists_subset_card_eq u with ⟨Y,hYsub,hYc⟩
   exact a C Y (fun z hz=>by simp[C] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
    (hYsub.trans sdiff_subset)
    (disjoint_right.mpr fun z hz=>(mem_sdiff.mp (hYsub hz)).2)
    (t.trans hYc.symm)
    (by rw[sum_insert (by simp[o,s]),sum_pair r];linear_combination h8)
    (card_pos.mp (by omega))
lemma z36 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (h0:(0:ZMod M)∉A) (hM:M<2^#A)
 (h2:2≤#(dom A 0)) :
 ∀ w∈dom A 0,2*(2*w)≠0:=by
 intro w hw h4w
 set η:ZMod M:=2*w
 have hηA:η∈A:=by simpa[η] using (mem_filter.mp hw).2
 have a:w∈A:=(mem_filter.mp hw).1;have hη_ne0:η≠0:=fun h=>h0 (h ▸ hηA);have hη_half:M % 2=0∧η=((M / 2:ℕ):ZMod M):=
  (z1e (Nat.pos_of_ne_zero (NeZero.ne M)) η h4w).resolve_left hη_ne0
 have b:0< M / 2:=by
  have hMpos:0< M:=Nat.pos_of_ne_zero (NeZero.ne M)
  have hMne1:M≠1:=fun h1=>by subst h1;exact hη_ne0 (Subsingleton.elim η 0)
  omega
 have:NeZero (M / 2):=⟨b.ne' ⟩
 let B:Finset (ZMod M):=A.image (·+(-η))
 have hB:IsValidMod B:=z32 (-η) hA
 have c:(0:ZMod M)∈B:=mem_image.mpr ⟨η,hηA,by simp⟩
 have d:#B=#A:=card_image_of_injective A (add_left_injective (-η))
 have e:#(B.erase 0)=#A - 1:=by rw[card_erase_of_mem c,d]
 have g:w - η∈B:=mem_image.mpr ⟨w,a,by ring⟩
 have j:2*(w - η)=η:=by linear_combination -h4w
 let π:ZMod M→+*ZMod (M / 2):=ZMod.castHom (⟨2,by omega⟩:M / 2∣M) (ZMod (M / 2))
 have l:Fintype.card (ZMod (M / 2))<#(B.erase 0).powerset:=by
  rw[ZMod.card,Finset.card_powerset,e]
  have hpow:2^#A=2*2^(#A - 1):=by
   have:1≤#A:=by have:=card_pos.mpr ⟨w,a⟩;omega
   conv_lhs=>rw[show #A=(#A - 1)+1 by omega,pow_succ,mul_comm]
  omega
 rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to l
  (f:=fun S:Finset (ZMod M)=>π (∑ x∈S,x)) (fun _ _ => mem_univ _)
  with ⟨S,hS,T,hT,hST,hπeq⟩
 have n:=mem_powerset.mp hS;have o:=mem_powerset.mp hT;have p: ∑ x∈S,x - ∑ x∈T,x≠0:=fun hz=>
  hST (z1 hB c n o (sub_eq_zero.mp hz))
 have hdiff_η: ∑ x∈S,x - ∑ x∈T,x=η:=by
  have q:M / 2∣(∑ x∈S,x - ∑ x∈T,x).val:=by
   have:(((∑ x∈S,x - ∑ x∈T,x).val:ℕ):ZMod (M / 2))=0:=by
    have r:π (∑ x∈S,x - ∑ x∈T,x)=0:=by rw[map_sub,hπeq,sub_self]
    have:π (((∑ x∈S,x - ∑ x∈T,x).val:ℕ):ZMod M)=0:=by simpa[ZMod.natCast_zmod_val] using r
    simpa[π] using this
   exact (ZMod.natCast_eq_zero_iff _ _).mp this
  rcases q with ⟨k,hk⟩;have s:=(∑ x∈S,x - ∑ x∈T,x).val_lt
  have t:k=1:=by
   rcases k with _ | _ | k
   · exfalso;exact p ((ZMod.val_eq_zero _).mp (by omega))
   · rfl
   · exfalso;have u:2≤ k+1+1:=by omega
     have:M / 2*2≤ M / 2*(k+1+1):=Nat.mul_le_mul_left _ u
     omega
  rw[hη_half.2,← ZMod.natCast_zmod_val (∑ x∈S,x - ∑ x∈T,x),show (∑ x∈S,x - ∑ x∈T,x).val=M / 2 by rw[hk,t,mul_one]]
 have ha:∀ (P Q:Finset (ZMod M)),P⊆B.erase 0→ Q⊆B.erase 0→
  #Q<#P→ ∑ x∈P,x= ∑ x∈Q,x+η→ False:=fun P Q hP hQ s hsum=>by
  let m:ZMod M→ℕ:=fun z=>
   (if z∈Q then 1 else 0)+(if z=w - η then 2 else 0)+(if z=0 then #P - #Q - 1 else 0)
  have hb:(0:ZMod M)∉P:=fun h=>(mem_erase.mp (hP h)).1 rfl;have hc:(0:ZMod M)∉Q:=fun h=>(mem_erase.mp (hQ h)).1 rfl
  have hd: ∑ z∈B,m z=#(insert 0 P):=by
   have h1: ∑ z∈B,(if z∈Q then 1 else 0)=#Q:=by
    rw[Finset.sum_boole,Nat.cast_id];congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>Finset.mem_of_mem_erase (hQ h)
   have h2: ∑ z∈B,(if z=w - η then 2 else 0)=2:=by simp[g]
   have h3: ∑ z∈B,(if z=0 then #P - #Q - 1 else 0)=#P - #Q - 1:=by simp[c]
   rw[show ∑ z∈B,m z=(∑ z∈B,if z∈Q then 1 else 0)+(∑ z∈B,if z=w - η then 2 else 0)+
    ∑ z∈B,if z=0 then #P - #Q - 1 else 0 by simp only[m,sum_add_distrib],h1,h2,h3,
    card_insert_of_notMem hb];omega
  have he: ∑ z∈B,(m z:ZMod M)*z= ∑ z∈insert 0 P,z:=by
   have h1: ∑ z∈B,((if z∈Q then 1 else 0:ℕ):ZMod M)*z= ∑ z∈Q,z:=by
    calc _ = ∑ z∈B,if z∈Q then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
      _ = ∑ z∈B.filter (·∈Q),z:=(sum_filter _ _).symm
      _ = _:=by congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>Finset.mem_of_mem_erase (hQ h)
   have h2: ∑ z∈B,((if z=w - η then 2 else 0:ℕ):ZMod M)*z=η:=by
    calc _ = ∑ z∈B,if z=w - η then (2:ZMod M)*z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
      _ = 2*(w - η):=by simp[g]
      _ = η:=j
   have h3: ∑ z∈B,((if z=0 then #P - #Q - 1 else 0:ℕ):ZMod M)*z=0:=
    sum_eq_zero fun z _ => by split_ifs with h <;> simp[h]
   calc _ = (∑ z∈B,((if z∈Q then 1 else 0:ℕ):ZMod M)*z)+
           (∑ z∈B,((if z=w - η then 2 else 0:ℕ):ZMod M)*z)+
           ∑ z∈B,((if z=0 then #P - #Q - 1 else 0:ℕ):ZMod M)*z:=by
             simp_rw[← sum_add_distrib];refine sum_congr rfl fun z _ => by simp only[m];push_cast;ring
     _ = ∑ z∈Q,z+η:=by rw[h1,h2,h3,add_zero]
     _ = ∑ z∈insert 0 P,z:=by rw[sum_insert hb,zero_add,hsum]
  have hf:=z2 hB (Finset.insert_subset c (hP.trans (erase_subset _ _))) m hd he (w - η) g
  have hg:2≤ m (w - η):=by
   dsimp[m]
   have:(if w - η=w - η then 2 else 0)=2:=if_pos rfl
   omega
  have hh:m (w - η)≤1:=by rw[hf];split_ifs <;> omega
  omega
 rcases lt_trichotomy #S #T with s | heq | hgt
 · exact ha T S o n s (by linear_combination -hdiff_η - h4w)
 ·
  have hO2:2≤#(z2f A 0):=by rwa [z30 hinj 0]
  rcases exists_mem_ne (by omega:1<#(z2f A 0)) η with ⟨y,hyO,hyη⟩;rcases mem_image.mp hyO with ⟨v,hvD,hvy⟩;have hvA:=(mem_filter.mp hvD).1
  have hj:2*v=y:=by simpa using hvy
  have hyA:y∈A:=by rw[← hj];simpa using (mem_filter.mp hvD).2
  let y':ZMod M:=y - η;let v':ZMod M:=v - η
  have hm:y' ∈B.erase 0:=mem_erase.mpr ⟨sub_ne_zero.mpr hyη,mem_image.mpr ⟨y,hyA,by ring⟩⟩
  have hn:v' ∈B:=mem_image.mpr ⟨v,hvA,by ring⟩
  have ho:2*v' =y' +η:=by dsimp[v',y'];linear_combination hj - h4w
  have hp:∀ (P Q:Finset (ZMod M)),P⊆B.erase 0→ Q⊆B.erase 0→#P=#Q→
   y' ∈P→ ∑ x∈P,x= ∑ x∈Q,x+η→ False:=fun P Q hP hQ hPQ hyP hsum=>by
   let m:ZMod M→ℕ:=fun z=>(if z∈P.erase y' then 1 else 0)+(if z=v' then 2 else 0)
   have hc:(0:ZMod M)∉Q:=fun h=>(mem_erase.mp (hQ h)).1 rfl
   have hd: ∑ z∈B,m z=#(insert 0 Q):=by
    have h1: ∑ z∈B,(if z∈P.erase y' then 1 else 0)=#(P.erase y'):=by
     rw[Finset.sum_boole,Nat.cast_id];congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>Finset.mem_of_mem_erase (hP (Finset.mem_of_mem_erase h))
    have h2: ∑ z∈B,(if z=v' then 2 else 0)=2:=by simp[hn]
    rw[show ∑ z∈B,m z=_ from sum_add_distrib,h1,h2,
     card_erase_of_mem hyP,card_insert_of_notMem hc]
    have:=card_pos.mpr ⟨y',hyP⟩;omega
   have he: ∑ z∈B,(m z:ZMod M)*z= ∑ z∈insert 0 Q,z:=by
    have h1: ∑ z∈B,((if z∈P.erase y' then 1 else 0:ℕ):ZMod M)*z= ∑ z∈P.erase y',z:=by
     calc _ = ∑ z∈B,if z∈P.erase y' then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
       _ = ∑ z∈B.filter (·∈P.erase y'),z:=(sum_filter _ _).symm
       _ = _:=by congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>Finset.mem_of_mem_erase (hP (Finset.mem_of_mem_erase h))
    have h2: ∑ z∈B,((if z=v' then 2 else 0:ℕ):ZMod M)*z=y' +η:=by
     calc _ = ∑ z∈B,if z=v' then (2:ZMod M)*z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
       _ = 2*v':=by simp[hn]
       _ = y' +η:=ho
    have hq:=Finset.add_sum_erase P id hyP
    calc _ = (∑ z∈B,((if z∈P.erase y' then 1 else 0:ℕ):ZMod M)*z)+
            ∑ z∈B,((if z=v' then 2 else 0:ℕ):ZMod M)*z:=by
              rw[← sum_add_distrib];refine sum_congr rfl fun z _ => by simp only[m];push_cast;ring
      _ = ∑ z∈P.erase y',z+(y' +η):=by rw[h1,h2]
      _ = ∑ z∈P,z+η:=by dsimp[id] at hq;linear_combination hq
      _ = ∑ z∈insert 0 Q,z:=by rw[sum_insert hc,zero_add,hsum];linear_combination h4w
   have hf:=z2 hB (Finset.insert_subset c (hQ.trans (erase_subset _ _))) m hd he v' hn
   have hg:2≤ m v':=by dsimp[m];simp
   have hh:m v' ≤1:=by rw[hf];split_ifs <;> omega
   omega
  by_cases ht:y' ∈S
  · exact hp S T n o heq ht (by linear_combination hdiff_η)
  · have hS':=card_sdiff_add_card_eq_card n;have hT':=card_sdiff_add_card_eq_card o;have hr:=Finset.sum_sdiff n (f:=id);have hs:=Finset.sum_sdiff o (f:=id)
    exact hp (B.erase 0\S) (B.erase 0\T) sdiff_subset sdiff_subset (by omega)
     (mem_sdiff.mpr ⟨hm,ht⟩)
     (by dsimp[id] at hr hs;dsimp[η] at hr hs hdiff_η h4w ⊢;linear_combination hr - hs - hdiff_η - h4w)
 · exact ha S T n o hgt (by linear_combination hdiff_η)
lemma z37 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (h0:(0:ZMod M)∉A)
 (h6:6≤#(dom A 0))
 (hno4:∀ g∈dom A 0,¬(2*g∈dom A 0∧4*g∈dom A 0∧8*g∈A∧4*g≠ g∧8*g≠ g))
 (hbig:7≤#(dom A 0)∨(#(dom A 0)=6∧#(dom A 0 |>.filter fun x=>2*x∈dom A 0)=3)) :
 ∃ g∈dom A 0,4*g∉A∧
  ((7≤#(dom A 0)∧6≤#((z2f A 0).erase g |>.erase (2*g)))∨
   (#(dom A 0)=6∧#(dom A 0 |>.filter fun x=>2*x∈dom A 0)=3∧
    ∃ y z:ZMod M,y∈dom A 0∧2*y∈dom A 0∧z∈dom A 0∧2*z∈dom A 0∧
     ∃ x:ZMod M,x∈dom A 0∧2*x=g∧
     ({x,2*x,4*x,y,2*y,4*y,z,2*z,4*z}:Finset (ZMod M))⊆A∧
     #({x,2*x,4*x,y,2*y,4*y,z,2*z,4*z}:Finset (ZMod M))=9)):=by
 have c:=z35 hA hinj h0 h6
 · have d:=z30 hinj 0
   have e:∀ g∈dom A 0,2*g∈A:=fun g hg=>by simpa using (mem_filter.mp hg).2
   have f:∀ g∈dom A 0,2*g∈dom A 0→4*g∈A:=fun g _ h2=>by
    have:=(mem_filter.mp h2).2;simpa[show (2:ZMod M)*(2*g) - 0=4*g by ring] using this
   rcases hbig with h7 | ⟨h6e,hp3⟩
   · by_cases hao:∃ g∈dom A 0,g∉z2f A 0∧2*g∉dom A 0
     · rcases hao with ⟨g,hgD,hg_no,h2g_nd⟩
       refine ⟨g,hgD,fun h4=>h2g_nd (mem_filter.mpr ⟨e g hgD,by simpa[show (2:ZMod M)*(2*g) - 0=4*g by ring] using h4⟩),Or.inl ⟨h7,?_⟩⟩
       have j:2*g∈z2f A 0:=mem_image.mpr ⟨g,hgD,by simp⟩
       rw[erase_eq_of_notMem hg_no,card_erase_of_mem j,d];omega
     ·
      push Not at hao
      have k:∃ g∈dom A 0,2*g∉dom A 0:=by
       by_contra hall;push Not at hall
       rcases card_pos.mp (by omega:0<#(dom A 0)) with ⟨g,hg⟩;have l:=hall (2*g) (hall g hg)
       exact hno4 g hg ⟨hall g hg,by simpa[show 2*(2*g)=4*g by ring] using l,
        by have:=f (2*g) (hall g hg) l;rwa [show 4*(2*g)=8*g by ring] at this,
        (c g hg).2.1 (hall g hg),
        (c g hg).2.2 (hall g hg) (by simpa[show 2*(2*g)=4*g by ring] using l)⟩
      rcases k with ⟨g,hgD,h2g_nd⟩
      have m:g∈z2f A 0:=by by_contra hno;exact h2g_nd (hao g hgD hno)
      have j:2*g∈z2f A 0:=mem_image.mpr ⟨g,hgD,by simp⟩
      let Fst:=(dom A 0).filter fun u=>2*u∈dom A 0
      let Lst:=(dom A 0).filter fun u=>u∈z2f A 0
      have n:Disjoint Fst Lst:=disjoint_left.mpr fun u h1 h2=>by
       have o:=(mem_filter.mp h1).2;have p:=(mem_filter.mp h2).2;rcases mem_image.mp p with ⟨x,hl,hxu⟩
       have q:2*x=u:=by simpa using hxu
       have r:2*x∈dom A 0:=by rw[q];exact (mem_filter.mp h1).1
       have s:4*x∈dom A 0:=by rw[show 4*x=2*u by linear_combination 2*q];exact o
       have t:2*(2*x)∈dom A 0:=by rwa [show 2*(2*x)=4*x by ring]
       exact hno4 x hl ⟨r,s,by have:=f (2*x) r t;rwa [show 4*(2*x)=8*x by ring] at this,
        (c x hl).2.1 r,(c x hl).2.2 r s⟩
      have hc:Fst∪Lst=dom A 0:=by
       ext u;simp only[Fst,Lst,mem_union,mem_filter];constructor
       · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
       · intro hu;by_cases h2u:2*u∈dom A 0
         · exact Or.inl ⟨hu,h2u⟩
         · exact Or.inr ⟨hu,by by_contra hno;exact h2u (hao u hu hno)⟩
      have hd:#Fst=#Lst:=by
       refine Finset.card_bij (fun u _ => 2*u)
        (fun u hu=>mem_filter.mpr ⟨(mem_filter.mp hu).2,mem_image.mpr ⟨u,(mem_filter.mp hu).1,by simp⟩⟩)
        (fun a ha b hb he=>hinj (mem_filter.mp (mem_filter.mp ha).1).1 (mem_filter.mp (mem_filter.mp hb).1).1 he)
        (fun v hv=>by
         rcases mem_image.mp (mem_filter.mp hv).2 with ⟨u,huD,huv⟩
         have hf:2*u=v:=by simpa using huv
         exact ⟨u,mem_filter.mpr ⟨huD,by rw[hf];exact (mem_filter.mp hv).1⟩,hf ⟩)
      have h8:8≤#(dom A 0):=by
       have:=card_union_of_disjoint n;rw[hc,hd] at this;omega
      have hh:2*g≠ g:=(c g hgD).1
      refine ⟨g,hgD,fun h4=>h2g_nd (mem_filter.mpr ⟨e g hgD,by simpa[show (2:ZMod M)*(2*g) - 0=4*g by ring] using h4⟩),Or.inl ⟨h7,?_⟩⟩;rw[card_erase_of_mem (mem_erase.mpr ⟨hh,j⟩),card_erase_of_mem m,d];omega
   ·
    let Fst:=(dom A 0).filter fun u=>2*u∈dom A 0
    rcases Finset.card_eq_three.mp hp3 with ⟨x,y,z,hxy,hxz,hyz,hFeq⟩
    have hi:x∈Fst:=by dsimp only[Fst];rw[hFeq];simp
    have hj:y∈Fst:=by dsimp only[Fst];rw[hFeq];simp
    have hk:z∈Fst:=by dsimp only[Fst];rw[hFeq];simp
    have hl:=(mem_filter.mp hi).1;have hm:=(mem_filter.mp hi).2;have hn:=(mem_filter.mp hj).1;have hp:=(mem_filter.mp hj).2;have hq:=(mem_filter.mp hk).1;have hr:=(mem_filter.mp hk).2
    have hs:dom A 0={x,2*x,y,2*y,z,2*z}:=by
     let Lst:=Fst.image (fun u=>2*u)
     have n:Disjoint Fst Lst:=disjoint_left.mpr fun u h1 h2=>by
      rcases mem_image.mp h2 with ⟨w,hwF,rfl⟩;have ht:=(mem_filter.mp hwF).1;have hx:=(mem_filter.mp hwF).2;have hy:=(mem_filter.mp h1).2
      have hz:4*w∈dom A 0:=by
       rw[show 4*w=2*(2*w) by ring];exact hy
      exact hno4 w ht ⟨hx,hz,by have:=f (2*w) hx hy;rwa [show 4*(2*w)=8*w by ring] at this,
       (c w ht).2.1 hx,(c w ht).2.2 hx hz ⟩
     have hLc:#Lst=3:=by
      dsimp only[Lst];have hab:Set.InjOn (fun u:ZMod M=>2*u) (Fst:Set (ZMod M)):=
       fun a ha b hb he=>hinj (mem_filter.mp (mem_filter.mp ha).1).1
        (mem_filter.mp (mem_filter.mp hb).1).1 he
      rw[card_image_of_injOn hab];exact hp3
     have hun:Fst∪Lst=dom A 0:=eq_of_subset_of_card_le
      (union_subset (filter_subset _ _) (fun u hu=>by rcases mem_image.mp hu with ⟨w,hw,rfl⟩;exact (mem_filter.mp hw).2))
      (by rw[card_union_of_disjoint n,show #Fst=3 from hp3,hLc,h6e])
     rw[← hun];dsimp only[Lst,Fst];rw[hFeq];ext u;simp only[mem_union,mem_image,mem_insert,mem_singleton]
     constructor
     · rintro ((rfl | rfl | rfl) | ⟨w,rfl | rfl | rfl,rfl⟩) <;> tauto
     · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
       · exact Or.inl (Or.inl rfl)
       · exact Or.inr ⟨x,Or.inl rfl,rfl⟩
       · exact Or.inl (Or.inr (Or.inl rfl))
       · exact Or.inr ⟨y,Or.inr (Or.inl rfl),rfl⟩
       · exact Or.inl (Or.inr (Or.inr rfl))
       · exact Or.inr ⟨z,Or.inr (Or.inr rfl),rfl⟩
    have hcard6:#({x,2*x,y,2*y,z,2*z}:Finset (ZMod M))=6:=hs ▸ h6e
    have had:∀ w∈({x,y,z}:Finset (ZMod M)),w∉z2f A 0:=fun w hw ho=>by
     rcases mem_image.mp ho with ⟨u,huD,huw⟩
     have hae:2*u=w:=by simpa using huw
     have hwF:w∈Fst:=by dsimp only[Fst];rw[hFeq];exact hw
     have hag:2*u∈dom A 0:=by rw[hae];exact (mem_filter.mp hwF).1
     have hah:4*u∈dom A 0:=by rw[show 4*u=2*w by linear_combination 2*hae];exact (mem_filter.mp hwF).2
     have hai:2*(2*u)∈dom A 0:=by rwa [show 2*(2*u)=4*u by ring]
     exact hno4 u huD ⟨hag,hah,by have:=f (2*u) hag hai;rwa [show 4*(2*u)=8*u by ring] at this,
      (c u huD).2.1 hag,(c u huD).2.2 hag hah⟩
    let S9:Finset (ZMod M):={x,2*x,4*x,y,2*y,4*y,z,2*z,4*z}
    have haj:S9={x,y,z}∪z2f A 0:=by
     ext u;simp only[S9,z2f,hs,mem_union,mem_image,mem_insert,mem_singleton]
     constructor
     · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
       · exact Or.inl (Or.inl rfl)
       · exact Or.inr ⟨x,Or.inl rfl,by ring⟩
       · exact Or.inr ⟨2*x,Or.inr (Or.inl rfl),by ring⟩
       · exact Or.inl (Or.inr (Or.inl rfl))
       · exact Or.inr ⟨y,Or.inr (Or.inr (Or.inl rfl)),by ring⟩
       · exact Or.inr ⟨2*y,Or.inr (Or.inr (Or.inr (Or.inl rfl))),by ring⟩
       · exact Or.inl (Or.inr (Or.inr rfl))
       · exact Or.inr ⟨z,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),by ring⟩
       · exact Or.inr ⟨2*z,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),by ring⟩
     · rintro ((rfl | rfl | rfl) | ⟨w,rfl | rfl | rfl | rfl | rfl | rfl,rfl⟩)
       · simp
       · simp
       · simp
       · simp
       · simp[show (2:ZMod M)*(2*x) - 0=4*x by ring]
       · simp
       · simp[show (2:ZMod M)*(2*y) - 0=4*y by ring]
       · simp
       · simp[show (2:ZMod M)*(2*z) - 0=4*z by ring]
    have hak:S9⊆A:=by
     rw[haj];refine union_subset (fun w hw=>?_) (fun u hu=>by rcases mem_image.mp hu with ⟨w,hw,rfl⟩;simpa using (mem_filter.mp hw).2);simp only[mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl
     · exact (mem_filter.mp hl).1
     · exact (mem_filter.mp hn).1
     · exact (mem_filter.mp hq).1
    have hal:#S9=9:=by
     rw[haj,card_union_of_disjoint (disjoint_left.mpr had),
      card_insert_of_notMem (by simp[hxy,hxz]),Finset.card_pair hyz,d,h6e]
    refine ⟨2*x,hm,fun h4=>hno4 x hl ⟨hm,?_,?_,(c x hl).2.1 hm,(c x hl).2.2 hm ?_⟩,Or.inr ⟨h6e,hp3,y,z,hn,hp,hq,hr,x,hl,rfl,hak,hal⟩⟩
    · have h4A:4*x∈A:=f x hl hm
      have h8A:8*x∈A:=by rwa [show 8*x=4*(2*x) by ring]
      exact mem_filter.mpr ⟨h4A,by simpa[show (2:ZMod M)*(4*x) - 0=8*x by ring] using h8A⟩
    · rwa [show 8*x=4*(2*x) by ring]
    · have h4A:4*x∈A:=f x hl hm
      have h8A:8*x∈A:=by rwa [show 8*x=4*(2*x) by ring]
      exact mem_filter.mpr ⟨h4A,by simpa[show (2:ZMod M)*(4*x) - 0=8*x by ring] using h8A⟩
set_option maxHeartbeats 800000 in
lemma z38 {M:ℕ} [NeZero M] {A E:Finset (ZMod M)} (hA:IsValidMod A)
 {g:ZMod M} (hgA:g∈A) (hE:E⊆A.erase g) (hord:0< addOrderOf g) :
 ∃ (f:Finset (ZMod M)→ Finset (ZMod M)) (mg:Finset (ZMod M)→ℕ),
  (∀ S∈E.powerset,f S∈E.powerset)∧
  (∀ S1∈E.powerset,∀ S2∈E.powerset,f S1=f S2→ S1=S2)∧
  (∀ S∈E.powerset,1≤ mg S∧mg S≤ addOrderOf g)∧
  (∀ S∈E.powerset,∑ x∈f S,x - (#(f S):ZMod M)*g=
   ∑ x∈S,x - (#S:ZMod M)*g+(mg S:ZMod M)*g)∧
  (∑ S∈E.powerset,mg S≤ M):=by
 let mark (S:Finset (ZMod M)):ZMod M:= ∑ x∈S,x - (#S:ZMod M)*g
 have a:Set.InjOn mark (E.powerset:Set (Finset (ZMod M))):=by
  intro S hS T hT heq;have b:=mem_powerset.mp hS;have c:=mem_powerset.mp hT
  have aux:∀ U V:Finset (ZMod M),U⊆E→ V⊆E→#V≤#U→ mark U=mark V→ U=V:=by
   intro U V hU hV hd hm;have d:g∉U:=fun h=>(mem_erase.mp (hE (hU h))).1 rfl
   have e: ∑ x∈V,x+((#U - #V:ℕ):ZMod M)*g= ∑ x∈U,x:=by
    have j:(#U:ZMod M) - (#V:ZMod M)=((#U - #V:ℕ):ZMod M):=(Nat.cast_sub hd).symm;dsimp[mark] at hm;linear_combination -hm - j*g
   let m:ZMod M→ℕ:=fun z=>(if z∈V then 1 else 0)+(if z=g then #U - #V else 0)
   have l: ∑ z∈A,m z=#U:=by
    have h1: ∑ z∈A,(if z∈V then 1 else 0)=#V:=by
     rw[Finset.sum_boole,Nat.cast_id];congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>Finset.mem_of_mem_erase (hE (hV h))
    rw[show ∑ z∈A,m z=(∑ z∈A,if z∈V then 1 else 0)+ ∑ z∈A,if z=g then #U - #V else 0 from sum_add_distrib,h1,show ∑ z∈A,(if z=g then #U - #V else 0)=#U - #V by simp[hgA]];omega
   have n: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈U,z:=by
    have h1: ∑ z∈A,((if z∈V then 1 else 0:ℕ):ZMod M)*z= ∑ z∈V,z:=by
     calc _ = ∑ z∈A,if z∈V then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
       _ = ∑ z∈A.filter (·∈V),z:=(sum_filter _ _).symm
       _ = _:=by congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>Finset.mem_of_mem_erase (hE (hV h))
    have h2: ∑ z∈A,((if z=g then #U - #V else 0:ℕ):ZMod M)*z=((#U - #V:ℕ):ZMod M)*g:=by
     calc _ = ∑ z∈A,if z=g then ((#U - #V:ℕ):ZMod M)*z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
       _ = _:=by simp[hgA]
    calc _ = (∑ z∈A,((if z∈V then 1 else 0:ℕ):ZMod M)*z)+
            ∑ z∈A,((if z=g then #U - #V else 0:ℕ):ZMod M)*z:=by
              rw[← sum_add_distrib];refine sum_congr rfl fun z _ => by simp only[m];push_cast;ring
      _ = ∑ z∈U,z:=by rw[h1,h2,e]
   have o:=z2 hA (fun z hz=>Finset.mem_of_mem_erase (hE (hU hz))) m l n;ext z;by_cases hh:z∈A
   · have hz:=o z hh;dsimp[m] at hz
     by_cases hj:z=g
     · subst hj;exact ⟨fun h=>absurd h d,fun h=>absurd rfl (mem_erase.mp (hE (hV h))).1⟩
     · simp[hj] at hz;split_ifs at hz <;> simp_all
   · exact ⟨fun h=>absurd (Finset.mem_of_mem_erase (hE (hU h))) hh,fun h=>absurd (Finset.mem_of_mem_erase (hE (hV h))) hh⟩
  rcases le_total #T #S with h | h
  · exact aux S T b c h heq
  · exact (aux T S c b h heq.symm).symm
 let hits (S:Finset (ZMod M)):Finset ℕ:=
  (Finset.Icc 1 (addOrderOf g)).filter fun k=>∃ T∈E.powerset,mark T=mark S+(k:ZMod M)*g
 have p:∀ S∈E.powerset,(hits S).Nonempty:=fun S hS=>
  ⟨addOrderOf g,mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hord,le_rfl⟩,S,hS,by
   have:(addOrderOf g:ZMod M)*g=0:=by simpa[nsmul_eq_mul] using addOrderOf_nsmul_eq_zero g
   rw[this,add_zero]⟩⟩
 let mg (S:Finset (ZMod M)):ℕ:=if h:(hits S).Nonempty then (hits S).min' h else 1
 have q:∀ S∈E.powerset,1≤ mg S∧mg S≤ addOrderOf g∧
  (∃ T∈E.powerset,mark T=mark S+(mg S:ZMod M)*g)∧
  (∀ k:ℕ,1≤ k→ k< mg S→¬∃ T∈E.powerset,mark T=mark S+(k:ZMod M)*g):=fun S hS=>by
  have hm:mg S∈hits S:=by dsimp[mg];rw[dif_pos (p S hS)];exact Finset.min'_mem _ _
  have hf:=mem_filter.mp hm;have hi:=Finset.mem_Icc.mp hf.1;refine ⟨hi.1,hi.2,hf.2,fun k hk1 hklt hex=>?_⟩;have r:k∈hits S:=mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1,hklt.le.trans hi.2⟩,hex⟩
  have:=Finset.min'_le (hits S) k r
  dsimp[mg] at hklt;rw[dif_pos (p S hS)] at hklt;omega
 let f (S:Finset (ZMod M)):Finset (ZMod M):=
  if h:S∈E.powerset then Classical.choose (q S h).2.2.1 else ∅
 have s:∀ S∈E.powerset,f S∈E.powerset:=fun S hS=>by
  dsimp[f];rw[dif_pos hS];exact (Classical.choose_spec (q S hS).2.2.1).1
 have t:∀ S∈E.powerset,mark (f S)=mark S+(mg S:ZMod M)*g:=fun S hS=>by
  dsimp[f];rw[dif_pos hS];exact (Classical.choose_spec (q S hS).2.2.1).2
 have u:∀ S1∈E.powerset,∀ S2∈E.powerset,f S1=f S2→ S1=S2:=fun S1 h1 S2 h2 he=>by
  have v:=t S1 h1;have w:=t S2 h2;rw[he] at v;have y:mark S1+(mg S1:ZMod M)*g=mark S2+(mg S2:ZMod M)*g:=v.symm.trans w;rcases lt_trichotomy (mg S1) (mg S2) with hlt | heq | hgt
  · exfalso;refine (q S2 h2).2.2.2 (mg S2 - mg S1) (by omega) (by have:=(q S1 h1).1;omega) ⟨S1,h1,?_⟩;rw[Nat.cast_sub hlt.le];linear_combination y
  · exact a h1 h2 (by rw[heq] at y;exact add_right_cancel y)
  · exfalso;refine (q S1 h1).2.2.2 (mg S1 - mg S2) (by omega) (by have:=(q S2 h2).1;omega) ⟨S2,h2,?_⟩;rw[Nat.cast_sub hgt.le];linear_combination -y
 have ha: ∑ S∈E.powerset,mg S≤ M:=by
  let P:=E.powerset.sigma fun S=>Finset.range (mg S)
  have hb:Set.InjOn (fun x:Σ _:Finset (ZMod M),ℕ=>mark x.1+(x.2:ZMod M)*g) (P:Set _):=by
   intro ⟨S1,k1⟩ h1 ⟨S2,k2⟩ h2 heq;have ⟨hS1,hk1⟩:=mem_sigma.mp h1;have ⟨hS2,hk2⟩:=mem_sigma.mp h2;rw[mem_range] at hk1 hk2;dsimp only at hk1 hk2;rcases lt_trichotomy k1 k2 with hlt | hke | hgt
   · exfalso;refine (q S2 hS2).2.2.2 (k2 - k1) (by omega) (by omega) ⟨S1,hS1,?_⟩;rw[Nat.cast_sub hlt.le];linear_combination heq
   · subst hke;have hc:=a hS1 hS2 (add_right_cancel heq);subst hc;rfl
   · exfalso;refine (q S1 hS1).2.2.2 (k1 - k2) (by omega) (by omega) ⟨S2,hS2,?_⟩;rw[Nat.cast_sub hgt.le];linear_combination -heq
  have hd:=Finset.card_le_card_of_injOn (fun x:Σ _:Finset (ZMod M),ℕ=>mark x.1+(x.2:ZMod M)*g)
   (fun _ _ => mem_univ _) hb
  have hg:#P= ∑ S∈E.powerset,mg S:=by
   rw[card_sigma];exact sum_congr rfl fun S _ => card_range _
  simpa[hg,ZMod.card] using hd
 exact ⟨f,mg,s,u,fun S hS=>⟨(q S hS).1,(q S hS).2.1⟩,t,ha⟩
lemma z39 {M:ℕ} [NeZero M] {A E S T:Finset (ZMod M)} (hA:IsValidMod A)
 {g:ZMod M} (hgA:g∈A) (h2gA:2*g∈A) (hg_ne:g≠2*g) (hE:E⊆A\{g,2*g})
 (hSE:S⊆E) (hTE:T⊆E) {m:ℕ} (hm1:1≤ m) (hm4:m≤4)
 (hmark: ∑ x∈T,x - (#T:ZMod M)*g= ∑ x∈S,x - (#S:ZMod M)*g+(m:ZMod M)*g) :
 2≤ m∧(#T:ℤ) - (#S:ℤ)≤(m:ℤ) - 2∧
 (∑ x∈S\T,x - ∑ x∈T\S,x=((m:ℤ) - ((#T:ℤ) - #S) - 2*m:ℤ) • g):=by
 have c:∀ U⊆E,g∉U∧2*g∉U:=fun U hU=>
  ⟨fun h=>(mem_sdiff.mp (hE (hU h))).2 (by simp),
   fun h=>(mem_sdiff.mp (hE (hU h))).2 (by simp)⟩
 have d:S⊆A:=fun x hx=>(mem_sdiff.mp (hE (hSE hx))).1;have e:T⊆A:=fun x hx=>(mem_sdiff.mp (hE (hTE hx))).1;have j:=c S hSE;have l:=c T hTE
 have n: ∑ x∈S\T,x - ∑ x∈T\S,x=((m:ℤ) - ((#T:ℤ) - #S) - 2*m:ℤ) • g:=by
  have o:=Finset.sum_sdiff (inter_subset_left (s₁:=S) (s₂:=T)) (f:=id);have p:=Finset.sum_sdiff (inter_subset_right (s₁:=S) (s₂:=T)) (f:=id);rw[Finset.sdiff_inter_self_left] at o;rw[Finset.sdiff_inter_self_right] at p;rw[zsmul_eq_mul];push_cast;dsimp[id] at o p
  linear_combination -hmark+o - p
 have q:∀ (a b:ℕ),2≤ a→(a:ℤ)+b=2+((#T:ℤ) - #S)→
  (2*a+b:ℤ)=3+m+((#T:ℤ) - #S)→ False:=fun a b ha hab hsum=>by
  let mult:ZMod M→ℕ:=fun z=>
   (if z∈S then 1 else 0)+(if z=2*g then a else 0)+(if z=g then b else 0)
  have r: ∑ z∈A,mult z=#(insert g (insert (2*g) T)):=by
   have h1: ∑ z∈A,(if z∈S then 1 else 0)=#S:=by
    rw[Finset.sum_boole,Nat.cast_id];congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>d h
   rw[show ∑ z∈A,mult z=(∑ z∈A,if z∈S then 1 else 0)+(∑ z∈A,if z=2*g then a else 0)+
    ∑ z∈A,if z=g then b else 0 by simp only[mult,sum_add_distrib],h1,
    show ∑ z∈A,(if z=2*g then a else 0)=a by simp[h2gA],
    show ∑ z∈A,(if z=g then b else 0)=b by simp[hgA],
    card_insert_of_notMem (by simp[hg_ne,l.1]),card_insert_of_notMem l.2]
   omega
  have s: ∑ z∈A,(mult z:ZMod M)*z= ∑ z∈insert g (insert (2*g) T),z:=by
   have h1: ∑ z∈A,((if z∈S then 1 else 0:ℕ):ZMod M)*z= ∑ z∈S,z:=by
    calc _ = ∑ z∈A,if z∈S then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
      _ = ∑ z∈A.filter (·∈S),z:=(sum_filter _ _).symm
      _ = _:=by congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>d h
   have h2: ∑ z∈A,((if z=2*g then a else 0:ℕ):ZMod M)*z=(a:ZMod M)*(2*g):=by
    calc _ = ∑ z∈A,if z=2*g then (a:ZMod M)*z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
      _ = _:=by simp[h2gA]
   have h3: ∑ z∈A,((if z=g then b else 0:ℕ):ZMod M)*z=(b:ZMod M)*g:=by
    calc _ = ∑ z∈A,if z=g then (b:ZMod M)*z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
      _ = _:=by simp[hgA]
   have t:(2*(a:ZMod M)+(b:ZMod M))=3+(m:ZMod M)+((#T:ZMod M) - (#S:ZMod M)):=by
    have:=congrArg (fun k:ℤ=>(k:ZMod M)) hsum;push_cast at this;exact this
   calc _ = (∑ z∈A,((if z∈S then 1 else 0:ℕ):ZMod M)*z)+
           (∑ z∈A,((if z=2*g then a else 0:ℕ):ZMod M)*z)+
           ∑ z∈A,((if z=g then b else 0:ℕ):ZMod M)*z:=by
             simp_rw[← sum_add_distrib];refine sum_congr rfl fun z _ => by simp only[mult];push_cast;ring
     _ = ∑ z∈S,z+(2*(a:ZMod M)+(b:ZMod M))*g:=by rw[h1,h2,h3];ring
     _ = ∑ z∈T,z+3*g:=by rw[t];linear_combination -hmark
     _ = ∑ z∈insert g (insert (2*g) T),z:=by
           rw[sum_insert (by simp[hg_ne,l.1]),sum_insert l.2];ring
  have u:=z2 hA (Finset.insert_subset hgA (Finset.insert_subset h2gA e)) mult r s (2*g) h2gA
  have v:2≤ mult (2*g):=by dsimp[mult];simp[j.2,hg_ne.symm];omega
  have w:mult (2*g)≤1:=by rw[u];split_ifs <;> omega
  omega
 have v:2≤ m:=by
  by_contra hlt;have y:m=1:=by omega
  subst y;by_cases hd:(0:ℤ)≤(#T:ℤ) - #S
  · exact q 2 (((#T:ℤ) - #S).toNat) (by omega) (by omega) (by omega)
  ·
   let b:ℕ:=(1 - ((#T:ℤ) - #S)).toNat
   have hb2:2≤ b:=by omega
   let mult:ZMod M→ℕ:=fun z=>(if z∈T then 1 else 0)+(if z=g then b else 0)
   have r: ∑ z∈A,mult z=#(insert (2*g) S):=by
    have h1: ∑ z∈A,(if z∈T then 1 else 0)=#T:=by
     rw[Finset.sum_boole,Nat.cast_id];congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>e h
    rw[show ∑ z∈A,mult z=_ from sum_add_distrib,h1,show ∑ z∈A,(if z=g then b else 0)=b by simp[hgA],
     card_insert_of_notMem j.2];omega
   have s: ∑ z∈A,(mult z:ZMod M)*z= ∑ z∈insert (2*g) S,z:=by
    have h1: ∑ z∈A,((if z∈T then 1 else 0:ℕ):ZMod M)*z= ∑ z∈T,z:=by
     calc _ = ∑ z∈A,if z∈T then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
       _ = ∑ z∈A.filter (·∈T),z:=(sum_filter _ _).symm
       _ = _:=by congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>e h
    have h2: ∑ z∈A,((if z=g then b else 0:ℕ):ZMod M)*z=(b:ZMod M)*g:=by
     calc _ = ∑ z∈A,if z=g then (b:ZMod M)*z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
       _ = _:=by simp[hgA]
    have hbq:(b:ZMod M)=1 - ((#T:ZMod M) - (#S:ZMod M)):=by
     have:(b:ℤ)=1 - ((#T:ℤ) - #S):=by omega
     have:=congrArg (fun k:ℤ=>(k:ZMod M)) this;push_cast at this;exact this
    calc _ = (∑ z∈A,((if z∈T then 1 else 0:ℕ):ZMod M)*z)+
            ∑ z∈A,((if z=g then b else 0:ℕ):ZMod M)*z:=by
              rw[← sum_add_distrib];refine sum_congr rfl fun z _ => by simp only[mult];push_cast;ring
      _ = ∑ z∈T,z+(1 - ((#T:ZMod M) - (#S:ZMod M)))*g:=by rw[h1,h2,hbq]
      _ = ∑ z∈S,z+2*g:=by push_cast at hmark;linear_combination hmark
      _ = ∑ z∈insert (2*g) S,z:=by rw[sum_insert j.2];ring
   have u:=z2 hA (Finset.insert_subset h2gA d) mult r s g hgA
   have v:2≤ mult g:=by dsimp[mult];simp[l.1];omega
   have w:mult g≤1:=by rw[u];split_ifs <;> omega
   omega
 have hc:(#T:ℤ) - (#S:ℤ)≤(m:ℤ) - 2:=by
  by_contra hgt
  exact q (m+1) ((1+((#T:ℤ) - #S) - m).toNat) (by omega) (by omega) (by omega)
 exact ⟨v,hc,n⟩
lemma z3a {M:ℕ} [NeZero M] {A E P1 Q1 P2 Q2:Finset (ZMod M)} (hA:IsValidMod A)
 {g:ZMod M} (hgA:g∈A) (h2gA:2*g∈A) (hg_ne:g≠2*g) (hE:E⊆A\{g,2*g})
 (h1P:P1⊆E) (h1Q:Q1⊆E) (hd1:Disjoint P1 Q1)
 (h2P:P2⊆E) (h2Q:Q2⊆E) (hd2:Disjoint P2 Q2)
 {m1 m2:ℕ} {d1 d2:ℤ}
 (hL1:(#P1:ℤ) - #Q1=-d1) (hS1: ∑ x∈P1,x - ∑ x∈Q1,x=((m1:ℤ) - d1 - 2*m1) • g)
 (hL2:(#P2:ℤ) - #Q2=-d2) (hS2: ∑ x∈P2,x - ∑ x∈Q2,x=((m2:ℤ) - d2 - 2*m2) • g)
 (hm:(m2:ℤ) - m1≤1) (hk:(m1:ℤ) - d1 - (m2 - d2)≤1)
 (hne:P1≠ P2∨Q1≠ Q2∨m1≠ m2∨d1≠ d2) :
 (Q1∩P2).Nonempty:=by
 by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty] at hemp
 have a:Disjoint Q1 P2:=disjoint_iff_inter_eq_empty.mpr hemp;have b:∀ U⊆E,g∉U∧2*g∉U:=fun U hU=>
  ⟨fun h=>(mem_sdiff.mp (hE (hU h))).2 (by simp),
   fun h=>(mem_sdiff.mp (hE (hU h))).2 (by simp)⟩
 have c:∀ U⊆E,U⊆A:=fun U hU x hx=>(mem_sdiff.mp (hE (hU hx))).1
 let c2:ℤ:=(m1:ℤ) - m2
 let c1:ℤ:=((m2:ℤ) - d2) - ((m1:ℤ) - d1)
 let mult:ZMod M→ℕ:=fun z=>
  ((if z∈A then (1:ℤ) else 0)+(if z∈P1 then 1 else 0)+(if z∈Q2 then 1 else 0)
   - (if z∈Q1 then 1 else 0) - (if z∈P2 then 1 else 0)
   +(if z=2*g then c2 else 0)+(if z=g then c1 else 0)).toNat
 have d:∀ z:ZMod M,(0:ℤ)≤
  (if z∈A then (1:ℤ) else 0)+(if z∈P1 then 1 else 0)+(if z∈Q2 then 1 else 0)
  - (if z∈Q1 then 1 else 0) - (if z∈P2 then 1 else 0)
  +(if z=2*g then c2 else 0)+(if z=g then c1 else 0):=fun z=>by
  by_cases hb:z=g
  · subst hb;simp[(b P1 h1P).1,(b Q1 h1Q).1,(b P2 h2P).1,(b Q2 h2Q).1,hgA,hg_ne];omega
  · by_cases hc:z=2*g
    · subst hc;simp[(b P1 h1P).2,(b Q1 h1Q).2,(b P2 h2P).2,(b Q2 h2Q).2,h2gA,hg_ne.symm];omega
    · simp only[hb,hc,ite_false,add_zero]
      by_cases hg:z∈Q1
      · have e:=c Q1 h1Q hg;have f:z∉P2:=disjoint_left.mp a hg;have j:z∉P1:=disjoint_right.mp hd1 hg;simp only[e,hg,f,j,ite_true,ite_false];split_ifs <;> omega
      · by_cases f:z∈P2
        · have e:=c P2 h2P f;have k:z∉Q2:=disjoint_left.mp hd2 f;simp only[e,hg,f,k,ite_true,ite_false];split_ifs <;> omega
        · simp only[hg,f,ite_false];split_ifs <;> omega
 have l:∀ z∈A,(mult z:ℤ)=
  1+(if z∈P1 then 1 else 0)+(if z∈Q2 then 1 else 0)
  - (if z∈Q1 then 1 else 0) - (if z∈P2 then 1 else 0)
  +(if z=2*g then c2 else 0)+(if z=g then c1 else 0):=fun z hz=>by
  dsimp[mult];rw[Int.toNat_of_nonneg (d z)];simp only[hz,ite_true]
 have m:∀ U⊆A,∑ z∈A,(if z∈U then (1:ℤ) else 0)=#U:=fun U hU=>by
  rw[Finset.sum_boole];congr 2;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hU h
 have n: ∑ z∈A,mult z=#A:=by
  have:(∑ z∈A,mult z:ℤ)=#A:=by
   rw[sum_congr rfl fun z hz=>l z hz];simp only[sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    m P1 (c P1 h1P),m Q2 (c Q2 h2Q),m Q1 (c Q1 h1Q),m P2 (c P2 h2P)]
   rw[show ∑ z∈A,(if z=2*g then c2 else 0)=c2 by simp[h2gA],
    show ∑ z∈A,(if z=g then c1 else 0)=c1 by simp[hgA]]
   dsimp[c1,c2];omega
  exact_mod_cast this
 have o:∀ U⊆A,∑ z∈A,(if z∈U then (1:ZMod M) else 0)*z= ∑ z∈U,z:=fun U hU=>by
  calc _ = ∑ z∈A,if z∈U then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
    _ = ∑ z∈A.filter (·∈U),z:=(sum_filter _ _).symm
    _ = _:=by congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hU h
 have p: ∑ z∈A,(mult z:ZMod M)*z= ∑ z∈A,z:=by
  have q:∀ z∈A,(mult z:ZMod M)=
   1+(if z∈P1 then (1:ZMod M) else 0)+(if z∈Q2 then 1 else 0)
   - (if z∈Q1 then 1 else 0) - (if z∈P2 then 1 else 0)
   +(if z=2*g then (c2:ZMod M) else 0)+(if z=g then (c1:ZMod M) else 0):=fun z hz=>by
   have:=congrArg (fun t:ℤ=>(t:ZMod M)) (l z hz);push_cast at this;convert this using 2 <;> split_ifs <;> simp
  have r: ∑ z∈A,(mult z:ZMod M)*z=
   ∑ z∈A,z+(∑ x∈P1,x - ∑ x∈Q1,x) - (∑ x∈P2,x - ∑ x∈Q2,x)+
   (c2:ZMod M)*(2*g)+(c1:ZMod M)*g:=by
   have s: ∑ z∈A,(mult z:ZMod M)*z=
    (∑ z∈A,z)+(∑ z∈A,(if z∈P1 then (1:ZMod M) else 0)*z)+
    (∑ z∈A,(if z∈Q2 then (1:ZMod M) else 0)*z) -
    (∑ z∈A,(if z∈Q1 then (1:ZMod M) else 0)*z) -
    (∑ z∈A,(if z∈P2 then (1:ZMod M) else 0)*z)+
    (∑ z∈A,(if z=2*g then (c2:ZMod M) else 0)*z)+
    (∑ z∈A,(if z=g then (c1:ZMod M) else 0)*z):=by
    calc ∑ z∈A,(mult z:ZMod M)*z
        = ∑ z∈A,(z+(if z∈P1 then (1:ZMod M) else 0)*z+(if z∈Q2 then (1:ZMod M) else 0)*z
            - (if z∈Q1 then (1:ZMod M) else 0)*z - (if z∈P2 then (1:ZMod M) else 0)*z
            +(if z=2*g then (c2:ZMod M) else 0)*z+(if z=g then (c1:ZMod M) else 0)*z):=
          sum_congr rfl fun z hz=>by rw[q z hz];ring
      _ = _:=by
          repeat (first | rw[sum_add_distrib] | rw[sum_sub_distrib])
   rw[s,o P1 (c P1 h1P),o Q2 (c Q2 h2Q),o Q1 (c Q1 h1Q),o P2 (c P2 h2P),
    show ∑ z∈A,(if z=2*g then (c2:ZMod M) else 0)*z=(c2:ZMod M)*(2*g) by
     calc _ = ∑ z∈A,if z=2*g then (c2:ZMod M)*z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
       _ = _:=by simp[h2gA],
    show ∑ z∈A,(if z=g then (c1:ZMod M) else 0)*z=(c1:ZMod M)*g by
     calc _ = ∑ z∈A,if z=g then (c1:ZMod M)*z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
       _ = _:=by simp[hgA]]
   ring
  rw[r,hS1,hS2,zsmul_eq_mul,zsmul_eq_mul];dsimp[c1,c2];push_cast;ring
 have u:=hA mult n p
 have v:c2=0:=by
  have:=u (2*g) h2gA;have h1:=l (2*g) h2gA
  simp[(b P1 h1P).2,(b Q1 h1Q).2,(b P2 h2P).2,(b Q2 h2Q).2,hg_ne.symm] at h1;omega
 have w:c1=0:=by
  have:=u g hgA;have h1:=l g hgA
  simp[(b P1 h1P).1,(b Q1 h1Q).1,(b P2 h2P).1,(b Q2 h2Q).1,hg_ne] at h1;omega
 have hm_eq:m1=m2:=by dsimp[c2] at v;omega
 have hd_eq:d1=d2:=by dsimp[c1] at w;omega
 have hPeq:P1=P2:=by
  ext z;constructor
  · intro hz;by_contra h2;have y:=c P1 h1P hz;have h1:=l z y;have:=u z y;have ha:z∉Q1:=disjoint_left.mp hd1 hz;have hb:=(b P1 h1P).1;have hc:=(b P1 h1P).2;have hd:z≠ g:=fun h=>hb (h ▸ hz);have he:z≠2*g:=fun h=>hc (h ▸ hz);simp[hz,ha,h2,hd,he] at h1;split_ifs at h1 <;> omega
  · intro hz;by_contra h1';have y:=c P2 h2P hz;have h1:=l z y;have:=u z y;have hc:z∉Q2:=disjoint_left.mp hd2 hz;have hb:=(b P2 h2P).1;have hf:=(b P2 h2P).2;have hd:z≠ g:=fun h=>hb (h ▸ hz);have he:z≠2*g:=fun h=>hf (h ▸ hz);simp[hz,hc,h1',hd,he] at h1;split_ifs at h1 <;> omega
 have hQeq:Q1=Q2:=by
  ext z;constructor
  · intro hz;by_contra h2;have y:=c Q1 h1Q hz;have h1:=l z y;have:=u z y;have ha:z∉P1:=disjoint_right.mp hd1 hz;have hd:z≠ g:=fun h=>(b Q1 h1Q).1 (h ▸ hz);have he:z≠2*g:=fun h=>(b Q1 h1Q).2 (h ▸ hz);simp[hz,ha,h2,hd,he] at h1;split_ifs at h1 <;> omega
  · intro hz;by_contra h1';have y:=c Q2 h2Q hz;have h1:=l z y;have:=u z y;have hc:z∉P2:=disjoint_right.mp hd2 hz;have hd:z≠ g:=fun h=>(b Q2 h2Q).1 (h ▸ hz);have he:z≠2*g:=fun h=>(b Q2 h2Q).2 (h ▸ hz);simp[hz,hc,h1',hd,he] at h1;split_ifs at h1 <;> omega
 rcases hne with h | h | h | h <;> contradiction
lemma z3b {α:Type*} [DecidableEq α] {E:Finset α}
 (f:Finset α→ Finset α) (U:Finset (Finset α)) (w:ℚ) (hw:0≤ w)
 (R:Finset (SRow α))
 (hmap:∀ S∈U,(f S\S,S\f S)∈R)
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hUE:U⊆E.powerset) :
 (∑ _S∈U,w) / (2:ℚ)^#E≤ w* ∑ r∈R,z5 r:=by
 have a:(0:ℚ)<(2:ℚ)^#E:=by positivity
 rw[div_le_iff₀ a,sum_const,nsmul_eq_mul]
 have b:#U≤ ∑ r∈R,2^(#E - (#r.1+#r.2)):=by
  have c:U⊆R.biUnion fun r=>U.filter fun S=>(f S\S,S\f S)=r:=
   fun S hS=>mem_biUnion.mpr ⟨_,hmap S hS,mem_filter.mpr ⟨hS,rfl⟩⟩
  refine (card_le_card c).trans ((Finset.card_biUnion_le).trans (sum_le_sum fun r hr=>?_))
  have d:(U.filter fun S=>(f S\S,S\f S)=r).image (fun S=>S\r.2)⊆(E\(r.1∪r.2)).powerset:=by
   intro V hV;rcases mem_image.mp hV with ⟨S,hS,rfl⟩;have e:=mem_powerset.mp (hUE (mem_filter.mp hS).1);have g:=(mem_filter.mp hS).2;have h:f S\S=r.1:=congrArg Prod.fst g;have hPeq:S\f S=r.2:=congrArg Prod.snd g;refine mem_powerset.mpr fun x hx=>?_;have ⟨hxS,hxr2⟩:=mem_sdiff.mp hx;refine mem_sdiff.mpr ⟨e hxS,fun hu=>?_⟩;rcases mem_union.mp hu with h1 | h2
   · rw[← h] at h1;exact (mem_sdiff.mp h1).2 hxS
   · exact hxr2 h2
  have j:Set.InjOn (fun S=>S\r.2) (U.filter fun S=>(f S\S,S\f S)=r):=by
   intro S1 h1 S2 h2 g;have k:S1\r.2=S2\r.2:=g
   have l:r.2⊆S1:=by rw[← congrArg Prod.snd (mem_filter.mp h1).2];exact sdiff_subset
   have m:r.2⊆S2:=by rw[← congrArg Prod.snd (mem_filter.mp h2).2];exact sdiff_subset
   rw[← Finset.sdiff_union_of_subset l,← Finset.sdiff_union_of_subset m,k]
  have n:=(card_image_of_injOn j).symm.trans_le (card_le_card d);rw[Finset.card_powerset,Finset.card_sdiff_of_subset (union_subset (hsub r hr).1 (hsub r hr).2.1),
   card_union_of_disjoint (hsub r hr).2.2] at n
  exact n
 have hq:(#U:ℚ)≤(∑ r∈R,z5 r)*(2:ℚ)^#E:=by
  calc (#U:ℚ)≤ ∑ r∈R,(2:ℚ)^(#E - (#r.1+#r.2)):=by exact_mod_cast b
    _ = ∑ r∈R,z5 r*(2:ℚ)^#E:=sum_congr rfl fun r hr=>by
          unfold z5
          have hle:#r.1+#r.2≤#E:=by
            rw[← card_union_of_disjoint (hsub r hr).2.2];exact card_le_card (union_subset (hsub r hr).1 (hsub r hr).2.1)
          have o:(2:ℚ)^#E=(2:ℚ)^(#E - (#r.1+#r.2))*(2:ℚ)^(#r.1+#r.2):=by
            rw[← pow_add];congr 1;omega
          rw[o];field_simp
    _ = (∑ r∈R,z5 r)*(2:ℚ)^#E:=(sum_mul _ _ _).symm
 calc (#U:ℚ)*w=w*#U:=mul_comm _ _
   _≤ w*((∑ r∈R,z5 r)*(2:ℚ)^#E):=mul_le_mul_of_nonneg_left hq hw
   _ = w*(∑ r∈R,z5 r)*(2:ℚ)^#E:=by ring
set_option maxHeartbeats 800000 in
lemma z3c {M:ℕ} [NeZero M] {A E:Finset (ZMod M)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {g:ZMod M} (hg0:g≠0) (h4g_out:4*g∉A)
 {C D F:Finset (SRow (ZMod M))}
 (hCD:Disjoint C D) (hCF:Disjoint C F) (hDF:Disjoint D F)
 (hsub:∀ r∈C∪D∪F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 (C∪D∪F))
 (hC_g:∀ r∈C,#r.1=#r.2+1∧ ∑ x∈r.1,x - ∑ x∈r.2,x=4*g)
 (hD_g:∀ r∈D,#r.1=#r.2+1∧ ∑ x∈r.1,x - ∑ x∈r.2,x=5*g)
 (hF_g:∀ r∈F,#r.1=#r.2+2∧ ∑ x∈r.1,x - ∑ x∈r.2,x=6*g) :
 2* ∑ r∈C,z5 r+ ∑ r∈D,z5 r+ ∑ r∈F,z5 r≤135 / 232:=by
 let R:=C∪D∪F
 let wt:SRow (ZMod M)→ℚ:=fun r=>if r∈C then 2 else 1
 have d:∀ G⊆R,∑ r∈G,wt r*z5 r=
  2* ∑ r∈G∩C,z5 r+ ∑ r∈G∩D,z5 r+ ∑ r∈G∩F,z5 r:=fun G hG=>by
  have e:G=(G∩C)∪(G∩D)∪(G∩F):=by
   ext r;simp only[mem_union,mem_inter];constructor
   · intro hr;have:=hG hr;simp only[R,mem_union] at this;rcases this with (h | h) | h <;> tauto
   · rintro ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) <;> exact h
  conv_lhs=>rw[e]
  rw[sum_union (disjoint_left.mpr fun r h1 h2=>by
   rcases mem_union.mp h1 with h | h
   · exact disjoint_left.mp hCF (mem_inter.mp h).2 (mem_inter.mp h2).2
   · exact disjoint_left.mp hDF (mem_inter.mp h).2 (mem_inter.mp h2).2),
   sum_union (disjoint_left.mpr fun r h1 h2=>
    disjoint_left.mp hCD (mem_inter.mp h1).2 (mem_inter.mp h2).2),
   mul_sum]
  congr 1;congr 1
  · exact sum_congr rfl fun r hr=>by dsimp[wt];rw[if_pos (mem_inter.mp hr).2]
  · exact sum_congr rfl fun r hr=>by
     dsimp[wt];rw[if_neg (disjoint_right.mp hCD (mem_inter.mp hr).2),one_mul]
  · exact sum_congr rfl fun r hr=>by
     dsimp[wt];rw[if_neg (disjoint_right.mp hCF (mem_inter.mp hr).2),one_mul]
 have l:2* ∑ r∈C,z5 r+ ∑ r∈D,z5 r+ ∑ r∈F,z5 r= ∑ r∈R,wt r*z5 r:=by
  have:=d R Subset.rfl
  have h1:R∩C=C:=Finset.inter_eq_right.mpr (subset_union_left.trans subset_union_left);have h2:R∩D=D:=Finset.inter_eq_right.mpr (subset_union_right.trans subset_union_left);have h3:R∩F=F:=Finset.inter_eq_right.mpr subset_union_right;rw[h1,h2,h3] at this;exact this.symm
 rw[l]
 have m:∀ r∈C,1≤#r.2:=fun r hr=>by
  by_contra h0;have n:#r.2=0:=by omega
  have o:#r.1=1:=by have:=(hC_g r hr).1;omega
  rcases card_eq_one.mp o with ⟨q,hq⟩;have p:=(hC_g r hr).2;rw[hq,card_eq_zero.mp n,sum_singleton,sum_empty,sub_zero] at p
  exact h4g_out (p ▸ hEA ((hsub r (by simp[R,hr])).1 (hq ▸ by simp)))
 have t:∀ {E':Finset (ZMod M)} {G:Finset (SRow (ZMod M))} (cG:SRow (ZMod M)→ℚ),
  (∀ r∈G,r.1⊆E' ∧r.2⊆E' ∧Disjoint r.1 r.2)→
  z4 G→
  (∀ r∈G,(cG r=2∧#r.1=#r.2+1∧1≤#r.2)∨(cG r=1∧(#r.1=#r.2+1∨#r.1=#r.2+2)))→
  #(G.filter fun r=>cG r=2∧#r.2=1)≤2→
  (∀ r1∈G,∀ r2∈G,r1≠ r2→ cG r1=2→ cG r2=2→
   ∑ x∈r1.1,x - ∑ x∈r1.2,x= ∑ x∈r2.1,x - ∑ x∈r2.2,x)→
  E' ⊆A→
  ∑ r∈G,cG r*z5 r≤5 / 8:=fun {E' G} cG hGsub hGcr hGty hG21 hGdisp hE'A=>by
  let S:=G.filter fun r=>cG r=2∧#r.2=1
  have hSC:#S≤2:=hG21
  have hf:#S=0∨#S=1∨#S=2:=by omega
  rcases hf with h0 | h1 | h2
  · by_cases hek:∃ r0∈G,r0.1=∅∨r0.2=∅
    · rcases hek with ⟨r0,hr0,he⟩
      rw[z22 hGcr hr0 he,sum_singleton];rcases hGty r0 hr0 with ⟨_,hq,hp⟩ | ⟨hc1,hq⟩
      · exfalso;rcases he with h | h <;> (have:=card_eq_zero.mpr h;omega)
      · rw[hc1,one_mul]
        have:1≤#r0.1+#r0.2:=by rcases hq with h | h <;> omega
        exact (z23 this).trans (by norm_num)
    · have hp1: ∑ r∈G,z6 r≤1:=z25 hGsub hGcr
      calc ∑ r∈G,cG r*z5 r≤ ∑ r∈G,(5 / 8:ℚ)*z6 r:=sum_le_sum fun r hr=>by
            rw[z9]
            have hl:0≤ z6 r:=by dsimp[z6];positivity
            rcases hGty r hr with ⟨hc2,hq,hp⟩ | ⟨hc1,hq | hq⟩
            · have ho:#r.2≠1:=fun h1' =>
                absurd (card_eq_zero.mp h0) (Finset.nonempty_iff_ne_empty.mp ⟨r,mem_filter.mpr ⟨hr,hc2,h1' ⟩⟩)
              have ht:#r.1=#r.2+1:=hq
              have hu:z8 #r.1 #r.2≤5 / 16:=by
                rw[ht];by_cases hp2:#r.2=2
                · rw[hp2];unfold z8;norm_num [Nat.choose]
                · exact (z26 (by omega)).trans (by norm_num)
              rw[hc2];nlinarith
            · rw[hc1,one_mul]
              have hu:z8 #r.1 #r.2≤1 / 2:=by
                rw[hq,za];exact z2e (by omega)
              nlinarith
            · rw[hc1,one_mul]
              have hu:z8 #r.1 #r.2≤1 / 2:=by
                rw[hq,za];exact z2e (by omega)
              nlinarith
        _ = (5 / 8:ℚ)* ∑ r∈G,z6 r:=(mul_sum _ _ _).symm
        _≤5 / 8:=by linarith
  · rcases card_eq_one.mp h1 with ⟨r1,hSeq⟩
    have hv:r1∈S:=by rw[hSeq];simp
    have hx:=(mem_filter.mp hv).1;have ⟨hc1,hcw ⟩:=(mem_filter.mp hv).2
    have hy:#r1.1=2:=by rcases hGty r1 hx with ⟨_,hq,_⟩ | ⟨hc,_⟩;omega;linarith
    rcases card_eq_one.mp hcw with ⟨j,hj⟩
    let G':=G.erase r1
    have haa:∀ r∈G',j∈r.1:=fun r hr=>
     z2b hGcr hx hj (Finset.mem_of_mem_erase hr) (mem_erase.mp hr).1
    have hst:=z10 (E:=E') (S:={j}) (R:=G')
     (fun r hr=>hGsub r (Finset.mem_of_mem_erase hr))
     (fun a ha b hb hne=>hGcr a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne)
     (fun r hr=>Finset.disjoint_singleton_right.mpr (disjoint_left.mp (hGsub r (Finset.mem_of_mem_erase hr)).2.2 (haa r hr)))
    let H:=G'.image fun r=>(r.1\{j},r.2)
    have hsum_G': ∑ r∈G',cG r*z5 r≤(1 / 2:ℚ)*(3 / 4:ℚ):=by
     have hae:=z25 hst.2.1 hst.2.2
     have: ∑ r∈G',cG r*z5 r≤ ∑ r∈G',(1 / 2:ℚ)*((3 / 4:ℚ)*z6 (r.1\{j},r.2)):=
      sum_le_sum fun r hr=>by
       have hrG:=Finset.mem_of_mem_erase hr;have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (haa r hr));rw[card_singleton] at hc
       have hm:z5 r=(1 / 2:ℚ)*z5 (r.1\{j},r.2):=by
        unfold z5;dsimp only
        rw[show #r.1+#r.2=(#(r.1\{j})+#r.2)+1 by omega,pow_succ];ring
       rw[hm,z9]
       have hl:0≤ z6 (r.1\{j},r.2):=by dsimp[z6];positivity
       have hag:1≤#r.2:=by
        rcases (hGcr r1 hx r hrG (mem_erase.mp hr).1.symm).1 with ⟨z,hz⟩;exact card_pos.mpr ⟨z,(mem_inter.mp hz).2⟩
       rcases hGty r hrG with ⟨hc2,hq,_⟩ | ⟨hav,hq | hq⟩
       · have ho:#r.2≠1:=fun h1' =>by
          have:r∈S:=mem_filter.mpr ⟨hrG,hc2,h1' ⟩
          rw[hSeq,mem_singleton] at this;exact (mem_erase.mp hr).1 this
         have hu:z8 #(r.1\{j}) #r.2≤3 / 8:=by
          rw[show #(r.1\{j})=#r.2 by omega]
          exact z2d (by omega)
         rw[hc2];nlinarith
       · rw[hav,one_mul]
         have hu:z8 #(r.1\{j}) #r.2≤1 / 2:=by
          rw[show #(r.1\{j})=#r.2 by omega];exact z2c hag
         nlinarith
       · rw[hav,one_mul]
         have hu:z8 #(r.1\{j}) #r.2≤1 / 2:=by
          rw[show #(r.1\{j})=#r.2+1 by omega,za];exact z2e (by omega)
         nlinarith
     calc _≤(1 / 2:ℚ)*(3 / 4:ℚ)* ∑ r∈G',z6 (r.1\{j},r.2):=by
           refine this.trans_eq ?_;rw[mul_sum];exact sum_congr rfl fun r _ => by ring
       _ = (1 / 2:ℚ)*(3 / 4:ℚ)* ∑ h∈H,z6 h:=by rw[sum_image hst.1]
       _≤(1 / 2:ℚ)*(3 / 4:ℚ):=by nlinarith
    rw[← Finset.add_sum_erase G (fun r=>cG r*z5 r) hx,hc1,z21 hy hcw];linarith
  · rcases card_eq_two.mp h2 with ⟨r1,r2,hne12,hSeq⟩
    have hv:r1∈S:=by rw[hSeq];simp
    have hah:r2∈S:=by rw[hSeq];simp
    have hx:=(mem_filter.mp hv).1;have hai:=(mem_filter.mp hah).1;have ⟨hc1,hcw ⟩:=(mem_filter.mp hv).2;have ⟨hc2,heh ⟩:=(mem_filter.mp hah).2
    have hy:#r1.1=2:=by rcases hGty r1 hx with ⟨_,hq,_⟩ | ⟨hc,_⟩;omega;linarith
    have haj:#r2.1=2:=by rcases hGty r2 hai with ⟨_,hq,_⟩ | ⟨hc,_⟩;omega;linarith
    rcases card_eq_one.mp hcw with ⟨i,hi⟩;rcases card_eq_one.mp heh with ⟨j,hj⟩;have hak:j∈r1.1:=z2b hGcr hai hj hx hne12;have hal:i∈r2.1:=z2b hGcr hx hi hai hne12.symm;have hij:i≠ j:=fun h=>disjoint_left.mp (hGsub r1 hx).2.2 (h ▸ hak) (hi ▸ Finset.mem_singleton_self i);rcases z24 hy hak with ⟨u,hju,hp1r⟩;rcases z24 haj hal with ⟨v,hiv,hp2r⟩
    have huv:u≠ v:=fun h=>by
     have hao:=hGdisp r1 hx r2 hai hne12 hc1 hc2;rw[hp1r,hi,sum_pair hju.symm,sum_singleton,hp2r,hj,sum_pair hiv.symm,sum_singleton,← h] at hao
     exact hij (hinj (hE'A ((hGsub r1 hx).2.1 (hi ▸ by simp))) (hE'A ((hGsub r2 hai).2.1 (hj ▸ by simp))) (by linear_combination -hao))
    let G':=G\{r1,r2}
    have hap:∀ r∈G',({i,j}:Finset (ZMod M))⊆r.1:=fun r hr z hz=>by
     have hrG:=(mem_sdiff.mp hr).1
     have hnr:r≠ r1∧r≠ r2:=by simpa using (mem_sdiff.mp hr).2
     simp only[mem_insert,mem_singleton] at hz;exact hz.elim (· ▸ z2b hGcr hx hi hrG hnr.1) (· ▸ z2b hGcr hai hj hrG hnr.2)
    have har:∀ r∈G',({u,v}:Finset (ZMod M))⊆r.2:=fun r hr z hz=>by
     have hrG:=(mem_sdiff.mp hr).1
     have hnr:r≠ r1∧r≠ r2:=by simpa using (mem_sdiff.mp hr).2
     simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
     · rcases (hGcr r1 hx r hrG hnr.1.symm).1 with ⟨w,hw⟩;have ⟨w1,w2⟩:=mem_inter.mp hw;rw[hp1r] at w1;simp at w1
       exact w1.elim (fun h=>absurd (disjoint_left.mp (hGsub r hrG).2.2 (hap r hr (by simp)) (h ▸ w2)) id) (· ▸ w2)
     · rcases (hGcr r2 hai r hrG hnr.2.symm).1 with ⟨w,hw⟩;have ⟨w1,w2⟩:=mem_inter.mp hw;rw[hp2r] at w1;simp at w1
       exact w1.elim (fun h=>absurd (disjoint_left.mp (hGsub r hrG).2.2 (hap r hr (by simp)) (h ▸ w2)) id) (· ▸ w2)
    have has:=z10 (E:=E') (S:=({i,j}:Finset (ZMod M))) (R:=G')
     (fun r hr=>hGsub r (mem_sdiff.mp hr).1)
     (fun a ha b hb hne=>hGcr a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hne)
     (fun r hr=>disjoint_right.mpr fun z hz=>disjoint_left.mp (hGsub r (mem_sdiff.mp hr).1).2.2 (hap r hr hz))
    let H1:=G'.image fun r=>(r.1\{i,j},r.2)
    have hat:=z12 (E:=E' \{i,j}) (S:=({u,v}:Finset (ZMod M))) (R:=H1) has.2.1 has.2.2
     (fun h hh=>by
      rcases mem_image.mp hh with ⟨r,hr,rfl⟩;exact disjoint_right.mpr fun z hz hzr=>
       disjoint_left.mp (hGsub r (mem_sdiff.mp hr).1).2.2 (mem_sdiff.mp hzr).1 (har r hr hz))
    let H2:=H1.image fun h=>(h.1,h.2\{u,v})
    have hG'_le: ∑ r∈G',cG r*z5 r≤1 / 16:=by
     have hae:=z25 hat.2.1 hat.2.2
     have hpt:∀ r∈G',cG r*z5 r≤(1 / 16:ℚ)*z6 (r.1\{i,j},r.2\{u,v}):=fun r hr=>by
      have hrG:=(mem_sdiff.mp hr).1;have hav:=card_sdiff_add_card_eq_card (hap r hr);have haw:=card_sdiff_add_card_eq_card (har r hr);rw[Finset.card_pair hij] at hav;rw[Finset.card_pair huv] at haw
      have hm:z5 r=(1 / 16:ℚ)*z5 (r.1\{i,j},r.2\{u,v}):=by
       unfold z5;dsimp only
       rw[show #r.1+#r.2=(#(r.1\{i,j})+#(r.2\{u,v}))+4 by omega,pow_add];norm_num
      rw[hm,z9]
      have hl:0≤ z6 (r.1\{i,j},r.2\{u,v}):=by dsimp[z6];positivity
      rcases hGty r hrG with ⟨haw,hq,_⟩ | ⟨hc1'',hq | hq⟩
      · have hu:z8 #(r.1\{i,j}) #(r.2\{u,v})≤1 / 2:=by
         rw[show #(r.1\{i,j})=#(r.2\{u,v})+1 by omega,za]
         exact z2e (by omega)
        rw[haw];nlinarith
      · rw[hc1'',one_mul];have hu:z8 #(r.1\{i,j}) #(r.2\{u,v})≤1:=zc _ _;nlinarith
      · rw[hc1'',one_mul];have hu:z8 #(r.1\{i,j}) #(r.2\{u,v})≤1:=zc _ _;nlinarith
     calc _≤ ∑ r∈G',(1 / 16:ℚ)*z6 (r.1\{i,j},r.2\{u,v}):=sum_le_sum hpt
       _ = (1 / 16:ℚ)* ∑ r∈G',z6 (r.1\{i,j},r.2\{u,v}):=(mul_sum _ _ _).symm
       _ = (1 / 16:ℚ)* ∑ h∈H2,z6 h:=by rw[sum_image hat.1,sum_image has.1]
       _≤1 / 16:=by linarith
    have hax:({r1,r2}:Finset (SRow (ZMod M)))⊆G:=fun r hr=>by simp at hr;rcases hr with rfl | rfl <;> assumption
    have hay:=(Finset.sum_sdiff hax (f:=fun r=>cG r*z5 r)).symm;rw[sum_pair hne12] at hay;rw[hay,hc1,hc2,z21 hy hcw,z21 haj heh,show G\{r1,r2}=G' from rfl];linarith
 let S21:=C.filter fun r=>#r.2=1
 have hS21_le:#S21≤2:=by
  have haz:∀ r∈C,r.1⊆r.1∪r.2∧r.2⊆r.1∪r.2∧Disjoint r.1 r.2:=
   fun r hr=>⟨subset_union_left,subset_union_right,(hsub r (by simp[R,hr])).2.2⟩
  have hba:z4 C:=fun a ha b hb hne=>hcross a (by simp[R,ha]) b (by simp[R,hb]) hne
  have hbb:∀ r∈S21,#r.1=2∧#r.2=1:=fun r hr=>
   ⟨by have:=(hC_g r (mem_filter.mp hr).1).1;have:=(mem_filter.mp hr).2;omega,
    (mem_filter.mp hr).2⟩
  by_contra hgt
  rcases Finset.exists_subset_card_eq (by omega:3≤#S21) with ⟨T,hTS,hT3⟩;rcases Finset.card_eq_three.mp hT3 with ⟨a,b,c,hab,hac,hbc,hTeq⟩
  have haT:a∈T:=by rw[hTeq];simp
  have hbT:b∈T:=by rw[hTeq];simp
  have hcT:c∈T:=by rw[hTeq];simp
  have haS:=hTS haT;have hbS:=hTS hbT;have hcS:=hTS hcT;have haC:=(mem_filter.mp haS).1;have hbC:=(mem_filter.mp hbS).1;have hcC:=(mem_filter.mp hcS).1;rcases card_eq_one.mp (hbb a haS).2 with ⟨ia,hia⟩;rcases card_eq_one.mp (hbb b hbS).2 with ⟨ib,hib⟩;rcases card_eq_one.mp (hbb c hcS).2 with ⟨ic,hic⟩;have hbm:ib∈a.1:=z2b hba hbC hib haC hab;have hbn:ic∈a.1:=z2b hba hcC hic haC hac;have hbo:ia∈b.1:=z2b hba haC hia hbC hab.symm;have hbp:ic∈b.1:=z2b hba hcC hic hbC hbc
  have hbq:ia≠ ib:=fun h=>disjoint_left.mp (haz a haC).2.2 (h ▸ hbm) (hia ▸ by simp)
  have hbs:ia≠ ic:=fun h=>disjoint_left.mp (haz a haC).2.2 (h ▸ hbn) (hia ▸ by simp)
  have hbt:ib≠ ic:=fun h=>disjoint_left.mp (haz b hbC).2.2 (h ▸ hbp) (hib ▸ by simp)
  have ha1:a.1={ib,ic}:=(eq_of_subset_of_card_le
   (fun z hz=>by simp at hz;exact hz.elim (· ▸ hbm) (· ▸ hbn))
   (by rw[(hbb a haS).1,Finset.card_pair hbt])).symm
  have hb1:b.1={ia,ic}:=(eq_of_subset_of_card_le
   (fun z hz=>by simp at hz;exact hz.elim (· ▸ hbo) (· ▸ hbp))
   (by rw[(hbb b hbS).1,Finset.card_pair hbs])).symm
  have hd1:=(hC_g a haC).2;have hd2:=(hC_g b hbC).2;rw[ha1,hia,sum_pair hbt,sum_singleton] at hd1;rw[hb1,hib,sum_pair hbs,sum_singleton] at hd2
  exact hbq (hinj (hEA ((hsub a (by simp[R,haC])).2.1 (hia ▸ by simp)))
   (hEA ((hsub b (by simp[R,hbC])).2.1 (hib ▸ by simp))) (by linear_combination hd2 - hd1))
 have hf:#S21=0∨#S21=1∨#S21=2:=by omega
 rcases hf with h0 | h1 | h2
 ·
  by_cases hek:∃ r0∈R,r0.2=∅
  · rcases hek with ⟨r0,hr0,he⟩
    have hby:=z22 hcross hr0 (Or.inr he);change R={r0} at hby
    rw[hby,sum_singleton];simp only[R,mem_union] at hr0;rcases hr0 with (hC | hD) | hF
    · exfalso;have:=m r0 hC;simp[he] at this
    · have o:#r0.1=1:=by have:=(hD_g r0 hD).1;simp[he] at this;exact this
      dsimp[wt];rw[if_neg (disjoint_right.mp hCD hD),one_mul]
      exact (z23 (k:=1) (by omega)).trans (by norm_num)
    · have hq2:#r0.1=2:=by have:=(hF_g r0 hF).1;simp[he] at this;exact this
      dsimp[wt];rw[if_neg (disjoint_right.mp hCF hF),one_mul]
      exact (z23 (k:=2) (by omega)).trans (by norm_num)
  · push Not at hek
    by_cases hel:∃ r1∈D∪F,#r1.2=1
    · rcases hel with ⟨r1,hr1DF,hcw ⟩
      have hbz:r1∈R:=by
       dsimp[R];simp only[mem_union];rcases mem_union.mp hr1DF with h | h
       · exact Or.inl (Or.inr h)
       · exact Or.inr h
      have hcd:r1∉C:=by
       rcases mem_union.mp hr1DF with h | h
       · exact disjoint_right.mp hCD h
       · exact disjoint_right.mp hCF h
      have hr1_m:z5 r1≤1 / 8:=by
       rcases mem_union.mp hr1DF with h | h
       · have:=(hD_g r1 h).1;exact (z23 (k:=3) (by omega)).trans (by norm_num)
       · have:=(hF_g r1 h).1;exact (z23 (k:=4) (by omega)).trans (by norm_num)
      rcases card_eq_one.mp hcw with ⟨j,hj⟩
      let R':=R.erase r1
      have haa:∀ r∈R',j∈r.1:=fun r hr=>
       z2b hcross hbz hj (Finset.mem_of_mem_erase hr) (mem_erase.mp hr).1
      have hst:=z10 (E:=E) (S:={j}) (R:=R')
       (fun r hr=>hsub r (Finset.mem_of_mem_erase hr))
       (fun a ha b hb hne=>hcross a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne)
       (fun r hr=>Finset.disjoint_singleton_right.mpr (disjoint_left.mp (hsub r (Finset.mem_of_mem_erase hr)).2.2 (haa r hr)))
      have hsum_R': ∑ r∈R',wt r*z5 r≤3 / 8:=by
       have hae:=z25 hst.2.1 hst.2.2
       have hpt:∀ r∈R',wt r*z5 r≤(3 / 8:ℚ)*z6 (r.1\{j},r.2):=fun r hr=>by
        have hrR:=Finset.mem_of_mem_erase hr;have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (haa r hr));rw[card_singleton] at hc
        have hm:z5 r=(1 / 2:ℚ)*z5 (r.1\{j},r.2):=by
         unfold z5;dsimp only
         rw[show #r.1+#r.2=(#(r.1\{j})+#r.2)+1 by omega,pow_succ];ring
        rw[hm,z9]
        have hl:0≤ z6 (r.1\{j},r.2):=by dsimp[z6];positivity
        have hag:1≤#r.2:=card_pos.mpr (hek r hrR);rcases mem_union.mp hrR with hCD' | hF'
        · rcases mem_union.mp hCD' with hC' | hD'
          · have ho:#r.2≠1:=fun h1' =>
             absurd (card_eq_zero.mp h0) (Finset.nonempty_iff_ne_empty.mp ⟨r,mem_filter.mpr ⟨hC',h1' ⟩⟩)
            have hu:z8 #(r.1\{j}) #r.2≤3 / 8:=by
             rw[show #(r.1\{j})=#r.2 by have:=(hC_g r hC').1;omega]
             exact z2d (by omega)
            dsimp[wt];rw[if_pos hC'];nlinarith
          · have hu:z8 #(r.1\{j}) #r.2≤1 / 2:=by
             rw[show #(r.1\{j})=#r.2 by have:=(hD_g r hD').1;omega];exact z2c hag
            dsimp[wt];rw[if_neg (disjoint_right.mp hCD hD')];nlinarith
        · have hu:z8 #(r.1\{j}) #r.2≤1 / 2:=by
           rw[show #(r.1\{j})=#r.2+1 by have:=(hF_g r hF').1;omega,za]
           exact z2e (by omega)
          dsimp[wt];rw[if_neg (disjoint_right.mp hCF hF')];nlinarith
       calc _≤ ∑ r∈R',(3 / 8:ℚ)*z6 (r.1\{j},r.2):=sum_le_sum hpt
         _ = (3 / 8:ℚ)* ∑ r∈R',z6 (r.1\{j},r.2):=(mul_sum _ _ _).symm
         _ = (3 / 8:ℚ)* ∑ h∈R'.image (fun r=>(r.1\{j},r.2)),z6 h:=by rw[sum_image hst.1]
         _≤3 / 8:=by linarith
      rw[← Finset.add_sum_erase R (fun r=>wt r*z5 r) hbz]
      have hw1:wt r1=1:=by dsimp[wt];rw[if_neg hcd]
      rw[hw1,one_mul];linarith
    ·
     push Not at hel
     have hcg:∀ r∈R,2≤#r.2:=fun r hr=>by
      have hp1:=card_pos.mpr (hek r hr);rcases mem_union.mp hr with hCD' | hF'
      · rcases mem_union.mp hCD' with hC' | hD'
        · have ho:#r.2≠1:=fun h1' =>
           absurd (card_eq_zero.mp h0) (Finset.nonempty_iff_ne_empty.mp ⟨r,mem_filter.mpr ⟨hC',h1' ⟩⟩)
          omega
        · have:=hel r (Finset.mem_union_left _ hD');omega
      · have:=hel r (Finset.mem_union_right _ hF');omega
     let Rf:=R.image Prod.swap
     let Mset:=(C.filter fun r=>#r.2=2).image Prod.swap
     have hch:∀ s∈Rf,s.1⊆E∧s.2⊆E∧Disjoint s.1 s.2:=fun s hs=>by
      rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have ⟨h1',h2',hd' ⟩:=hsub r hr;exact ⟨h2',h1',hd'.symm⟩
     have hcj:z4 Rf:=fun s1 h1' s2 h2' hne=>by
      rcases mem_image.mp h1' with ⟨r1,hr1,rfl⟩;rcases mem_image.mp h2' with ⟨r2,hr2,rfl⟩
      have ⟨c1,c2⟩:=hcross r1 hr1 r2 hr2 (fun h=>hne (by subst h;rfl))
      exact ⟨by rwa [inter_comm] at c2,by rwa [inter_comm] at c1⟩
     have hfl3: ∑ s∈Rf,z6 s≤1:=z25 hch hcj
     have hsz:∀ s∈Rf,2≤#s.1∧3≤#s.2:=fun s hs=>by
      rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have hp2:=hcg r hr;dsimp[Prod.swap];rcases mem_union.mp hr with hCD' | hF'
      · rcases mem_union.mp hCD' with hC' | hD'
        · have:=(hC_g r hC').1;omega
        · have:=(hD_g r hD').1;omega
      · have:=(hF_g r hF').1;omega
     have hcn:Mset⊆Rf:=Finset.image_subset_image ((filter_subset _ _).trans (subset_union_left.trans subset_union_left))
     have hco:∀ s∈Mset,#s.1=2∧#s.2=3∧ ∑ x∈s.1,x - ∑ x∈s.2,x=-(4*g):=fun s hs=>by
      rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have ⟨hrC,hr2⟩:=mem_filter.mp hr;have ⟨hq,hd⟩:=hC_g r hrC
      dsimp[Prod.swap];exact ⟨hr2,by omega,by linear_combination -hd⟩
     have hcp:∀ s∈Rf,s∉Mset→#s.1=2→#s.2=3→ ∑ x∈s.1,x - ∑ x∈s.2,x=-(5*g):=fun s hs hnM h2 h3=>by
      rcases mem_image.mp hs with ⟨r,hr,rfl⟩;dsimp[Prod.swap] at h2 h3 ⊢;rcases mem_union.mp hr with hCD' | hF'
      · rcases mem_union.mp hCD' with hC' | hD'
        · exfalso;exact hnM (mem_image.mpr ⟨r,mem_filter.mpr ⟨hC',h2⟩,rfl⟩)
        · linear_combination -(hD_g r hD').2
      · exfalso;have:=(hF_g r hF').1;omega
     have hmb:=z28 (Nat.pos_of_ne_zero (NeZero.ne M)) hEA hA hinj hcn hch hcj hsz hco (Or.inr ⟨-(5*g),hcp⟩)
     have hbound_cost:(1+2 / 27:ℚ)* ∑ s∈Mset,z6 s+ ∑ s∈Rf\Mset,z6 s≤1:=by
      by_cases hno:∀ s∈Rf,s∉Mset→¬(#s.1=2∧#s.2=3)
      · rw[if_pos hno] at hmb
        have: ∑ s∈Mset,z6 s≤1:=by
         have:=hfl3;rw[← Finset.sum_sdiff hcn] at this
         have:0≤ ∑ s∈Rf\Mset,z6 s:=sum_nonneg fun s _ => by dsimp[z6];positivity
         linarith
        have hm0:0≤ ∑ s∈Mset,z6 s:=sum_nonneg fun s _ => by dsimp[z6];positivity
        linarith
      · rw[if_neg hno] at hmb;exact hmb
     have hpt:∀ r∈R,wt r*z5 r≤(135 / 232:ℚ)*((if r.swap∈Mset then (1+2 / 27:ℚ) else 1)*z6 r.swap):=fun r hr=>by
      have hcr:z5 r=z5 r.swap:=by unfold z5;dsimp[Prod.swap];rw[add_comm]
      rw[hcr,z9]
      have hl:0≤ z6 r.swap:=by dsimp[z6];positivity
      have hp2:=hcg r hr;by_cases hM:r.swap∈Mset
      · rw[if_pos hM];have ⟨h2,h3,_⟩:=hco r.swap hM
        have hu:z8 #r.2 #r.1=5 / 16:=by
         change #r.2=2 at h2;change #r.1=3 at h3;rw[h2,h3];unfold z8;norm_num [Nat.choose]
        have hrC:r∈C:=by
         rcases mem_image.mp hM with ⟨r',hr',heq⟩
         have:r' =r:=by simpa using congrArg Prod.swap heq
         exact this ▸ (mem_filter.mp hr').1
        dsimp[wt];rw[if_pos hrC,hu];nlinarith
      · rw[if_neg hM,one_mul]
        rcases mem_union.mp hr with hCD' | hF'
        · rcases mem_union.mp hCD' with hC' | hD'
          · have hne2:#r.2≠2:=fun h2' =>hM (mem_image.mpr ⟨r,mem_filter.mpr ⟨hC',h2' ⟩,rfl⟩)
            have hu:z8 #r.2 #r.1≤35 / 128:=by
             rw[(hC_g r hC').1,za];exact z26 (by omega)
            dsimp[wt];rw[if_pos hC'];nlinarith
          · have hu:z8 #r.2 #r.1≤5 / 16:=by
             rw[(hD_g r hD').1];exact z20 (by omega) (by omega) (Or.inr (by omega))
            dsimp[wt];rw[if_neg (disjoint_right.mp hCD hD')];nlinarith
        · have hu:z8 #r.2 #r.1≤3 / 8:=by
           rw[(hF_g r hF').1,za]
           exact (z27 (by omega)).trans (by norm_num)
          dsimp[wt];rw[if_neg (disjoint_right.mp hCF hF')];nlinarith
     calc ∑ r∈R,wt r*z5 r
         ≤(135 / 232:ℚ)* ∑ r∈R,(if r.swap∈Mset then (1+2 / 27:ℚ) else 1)*z6 r.swap:=by
             rw[mul_sum];exact sum_le_sum hpt
       _ = (135 / 232:ℚ)* ∑ s∈Rf,(if s∈Mset then (1+2 / 27:ℚ) else 1)*z6 s:=by
             congr 1;rw[sum_image (fun a _ b _ h=>by simpa using congrArg Prod.swap h)]
       _ = (135 / 232:ℚ)*((1+2 / 27:ℚ)* ∑ s∈Mset,z6 s+ ∑ s∈Rf\Mset,z6 s):=by
             congr 1;rw[← Finset.sum_sdiff hcn]
             have h1': ∑ s∈Mset,(if s∈Mset then (1+2 / 27:ℚ) else 1)*z6 s=(1+2 / 27:ℚ)* ∑ s∈Mset,z6 s:=by
               rw[mul_sum];exact sum_congr rfl fun s hs=>by rw[if_pos hs]
             have h2': ∑ s∈Rf\Mset,(if s∈Mset then (1+2 / 27:ℚ) else 1)*z6 s= ∑ s∈Rf\Mset,z6 s:=
               sum_congr rfl fun s hs=>by rw[if_neg (mem_sdiff.mp hs).2,one_mul]
             rw[h1',h2'];ring
       _≤135 / 232:=by linarith
 ·
  rcases card_eq_one.mp h1 with ⟨r1,hSeq⟩
  have hv:r1∈S21:=by rw[hSeq];simp
  have hcv:=(mem_filter.mp hv).1;have hcw:=(mem_filter.mp hv).2
  have hy:#r1.1=2:=by have:=(hC_g r1 hcv).1;omega
  have hbz:r1∈R:=by simp[R,hcv]
  rcases card_eq_one.mp hcw with ⟨i,hi⟩;rcases card_eq_two.mp hy with ⟨b,c,hbc,hbc_eq⟩
  let R':=R.erase r1
  let Rb:=R'.filter fun r=>b∈r.2
  let Rc:=R'.filter fun r=>b∉r.2
  have hay:R' =Rb∪Rc:=by ext r;simp only[Rb,Rc,mem_union,mem_filter];tauto
  have hcx:Disjoint Rb Rc:=disjoint_left.mpr fun r h1 h2=>(mem_filter.mp h2).2 (mem_filter.mp h1).2;have hcz:∀ r∈R',i∈r.1:=fun r hr=>
   z2b hcross hbz hi (Finset.mem_of_mem_erase hr) (mem_erase.mp hr).1
  have hda:∀ r∈Rc,c∈r.2:=fun r hr=>by
   have hr':=(mem_filter.mp hr).1;have hnb:=(mem_filter.mp hr).2;rcases (hcross r1 hbz r (Finset.mem_of_mem_erase hr') (mem_erase.mp hr').1.symm).1 with ⟨w,hw⟩;have ⟨w1,w2⟩:=mem_inter.mp hw;rw[hbc_eq] at w1;simp at w1;exact w1.elim (fun h=>absurd (h ▸ w2) hnb) (· ▸ w2)
  have hdd:∀ (G:Finset (SRow (ZMod M))) (y:ZMod M),G⊆R' →(∀ r∈G,y∈r.2)→
   ∑ r∈G,wt r*z5 r≤(1 / 4:ℚ)*(5 / 8:ℚ):=fun G y hGR hy_in=>by
   have has:=z10 (E:=E) (S:={i}) (R:=G)
    (fun r hr=>hsub r (Finset.mem_of_mem_erase (hGR hr)))
    (fun a ha b hb hne=>hcross a (Finset.mem_of_mem_erase (hGR ha)) b (Finset.mem_of_mem_erase (hGR hb)) hne)
    (fun r hr=>Finset.disjoint_singleton_right.mpr (disjoint_left.mp (hsub r (Finset.mem_of_mem_erase (hGR hr))).2.2 (hcz r (hGR hr))))
   let G1:=G.image fun r=>(r.1\{i},r.2)
   have hat:=z12 (E:=E\{i}) (S:={y}) (R:=G1) has.2.1 has.2.2
    (fun g hg=>by
     rcases mem_image.mp hg with ⟨r,hr,rfl⟩;exact Finset.disjoint_singleton_right.mpr fun h=>
      disjoint_left.mp (hsub r (Finset.mem_of_mem_erase (hGR hr))).2.2 (mem_sdiff.mp h).1 (hy_in r hr))
   let G2:=G1.image fun g=>(g.1,g.2\{y})
   let cG:SRow (ZMod M)→ℚ:=fun h=>
    if ∃ r∈G∩C,(r.1\{i},r.2\{y})=h then 2 else 1
   have hde:∀ r1∈G,∀ r2∈G,(r1.1\{i},r1.2\{y})=(r2.1\{i},r2.2\{y})→ r1=r2:=by
    intro r1 h1 r2 h2 heq;have hf1:r1.1\{i}=r2.1\{i}:=congrArg Prod.fst heq;have hf2:r1.2\{y}=r2.2\{y}:=congrArg Prod.snd heq;refine has.1 h1 h2 (Prod.ext hf1 ?_);rw[← Finset.sdiff_union_of_subset (singleton_subset_iff.mpr (hy_in r1 h1)),
     ← Finset.sdiff_union_of_subset (singleton_subset_iff.mpr (hy_in r2 h2)),hf2]
   have hdh:∀ r∈G,cG (r.1\{i},r.2\{y})=wt r:=fun r hr=>by
    dsimp[cG,wt];by_cases hC':r∈C
    · rw[if_pos ⟨r,mem_inter.mpr ⟨hr,hC' ⟩,rfl⟩,if_pos hC']
    · rw[if_neg (by rintro ⟨r',hr',heq⟩;exact hC' (hde r' (mem_inter.mp hr').1 r hr heq ▸ (mem_inter.mp hr').2)),if_neg hC']
   have hdi:∀ h∈G2,(cG h=2∧#h.1=#h.2+1∧1≤#h.2)∨(cG h=1∧(#h.1=#h.2+1∨#h.1=#h.2+2)):=fun h hh=>by
    rcases mem_image.mp hh with ⟨g1,hg1,rfl⟩;rcases mem_image.mp hg1 with ⟨r,hr,rfl⟩;have hrR:=Finset.mem_of_mem_erase (hGR hr);have hci:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hcz r (hGR hr)));have hcy:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hy_in r hr));rw[card_singleton] at hci hcy;dsimp only;rw[hdh r hr];by_cases hC':r∈C
    · left;have ho:#r.2≠1:=fun h1' =>by
       have:r∈S21:=mem_filter.mpr ⟨hC',h1' ⟩
       rw[hSeq,mem_singleton] at this;exact (mem_erase.mp (hGR hr)).1 this
      have hp_pos:1≤#r.2:=m r hC'
      exact ⟨by dsimp[wt];rw[if_pos hC'],by have:=(hC_g r hC').1;omega,by omega⟩
    · right;refine ⟨by dsimp[wt];rw[if_neg hC'],?_⟩
      rcases mem_union.mp hrR with hCD' | hF'
      · rcases mem_union.mp hCD' with hC'' | hD'
        · exact absurd hC'' hC'
        · left;have:=(hD_g r hD').1;omega
      · right;have:=(hF_g r hF').1;omega
   have hdl:∀ h1∈G2,∀ h2∈G2,h1≠ h2→ cG h1=2→ cG h2=2→
    ∑ x∈h1.1,x - ∑ x∈h1.2,x= ∑ x∈h2.1,x - ∑ x∈h2.2,x:=by
    intro h1 hh1 h2 hh2 _ hc1 hc2
    have getC:∀ h∈G2,cG h=2→ ∑ x∈h.1,x - ∑ x∈h.2,x=4*g - i+y:=fun h hh hc=>by
     rcases mem_image.mp hh with ⟨g1,hg1,rfl⟩;rcases mem_image.mp hg1 with ⟨r,hr,rfl⟩;rw[hdh r hr] at hc
     have hrC:r∈C:=by by_contra hn;dsimp[wt] at hc;rw[if_neg hn] at hc;norm_num at hc
     have hsi:=Finset.sum_sdiff (singleton_subset_iff.mpr (hcz r (hGR hr))) (f:=id);have hsy:=Finset.sum_sdiff (singleton_subset_iff.mpr (hy_in r hr)) (f:=id);rw[sum_singleton] at hsi hsy;dsimp only[id] at hsi hsy ⊢
     linear_combination (hC_g r hrC).2+hsi - hsy
    rw[getC h1 hh1 hc1,getC h2 hh2 hc2]
   have hdo:#(G2.filter fun h=>cG h=2∧#h.2=1)≤2:=by
    let T2:=G2.filter fun h=>cG h=2∧#h.2=1
    by_contra hgt
    have h3le:3≤#T2:=by dsimp only[T2];omega
    rcases Finset.exists_subset_card_eq h3le with ⟨U,hUT,hU3⟩;rcases Finset.card_eq_three.mp hU3 with ⟨a,b,c,hab,hac,hbc,hUeq⟩
    have haU:a∈U:=by rw[hUeq];simp
    have hbU:b∈U:=by rw[hUeq];simp
    have hcU:c∈U:=by rw[hUeq];simp
    have haT:=hUT haU;have hbT:=hUT hbU;have hcT:=hUT hcU;have haG:=(mem_filter.mp haT).1;have hbG:=(mem_filter.mp hbT).1;have hcG:=(mem_filter.mp hcT).1;have hca:=(mem_filter.mp haT).2.1;have hcb:=(mem_filter.mp hbT).2.1;have hcc:=(mem_filter.mp hcT).2.1;have hpa:=(mem_filter.mp haT).2.2;have hpb:=(mem_filter.mp hbT).2.2;have hpc:=(mem_filter.mp hcT).2.2
    have hqa:#a.1=2:=by rcases hdi a haG with ⟨_,hq,_⟩ | ⟨hc',_⟩;omega;linarith
    have hqb:#b.1=2:=by rcases hdi b hbG with ⟨_,hq,_⟩ | ⟨hc',_⟩;omega;linarith
    rcases card_eq_one.mp hpa with ⟨ia,hia⟩;rcases card_eq_one.mp hpb with ⟨ib,hib⟩;rcases card_eq_one.mp hpc with ⟨ic,hic⟩;have hbm:ib∈a.1:=z2b hat.2.2 hbG hib haG hab;have hbn:ic∈a.1:=z2b hat.2.2 hcG hic haG hac;have hbo:ia∈b.1:=z2b hat.2.2 haG hia hbG hab.symm;have hbp:ic∈b.1:=z2b hat.2.2 hcG hic hbG hbc
    have hbq:ia≠ ib:=fun h=>disjoint_left.mp (hat.2.1 a haG).2.2 (h ▸ hbm) (hia ▸ by simp)
    have hbs:ia≠ ic:=fun h=>disjoint_left.mp (hat.2.1 a haG).2.2 (h ▸ hbn) (hia ▸ by simp)
    have hbt:ib≠ ic:=fun h=>disjoint_left.mp (hat.2.1 b hbG).2.2 (h ▸ hbp) (hib ▸ by simp)
    have ha1:a.1={ib,ic}:=(eq_of_subset_of_card_le
     (fun z hz=>by simp at hz;exact hz.elim (· ▸ hbm) (· ▸ hbn))
     (by rw[hqa,Finset.card_pair hbt])).symm
    have hb1:b.1={ia,ic}:=(eq_of_subset_of_card_le
     (fun z hz=>by simp at hz;exact hz.elim (· ▸ hbo) (· ▸ hbp))
     (by rw[hqb,Finset.card_pair hbs])).symm
    have hed:=hdl a haG b hbG hab hca hcb;rw[ha1,hia,hb1,hib,sum_pair hbt,sum_pair hbs,sum_singleton,sum_singleton] at hed;have hee:(E\{i})\{y}⊆A:=sdiff_subset.trans (sdiff_subset.trans hEA)
    exact hbq (hinj (hee ((hat.2.1 a haG).2.1 (hia ▸ by simp))) (hee ((hat.2.1 b hbG).2.1 (hib ▸ by simp))) (by linear_combination -hed))
   have hG2_le:=t cG hat.2.1 hat.2.2 hdi hdo hdl (sdiff_subset.trans (sdiff_subset.trans hEA))
   have hef: ∑ r∈G,wt r*z5 r=(1 / 4:ℚ)* ∑ h∈G2,cG h*z5 h:=by
    rw[mul_sum,sum_image hat.1,sum_image has.1];refine sum_congr rfl fun r hr=>?_;have hci:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hcz r (hGR hr)));have hcy:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hy_in r hr));rw[card_singleton] at hci hcy;dsimp only;rw[hdh r hr];unfold z5;dsimp only
    rw[show #r.1+#r.2=(#(r.1\{i})+#(r.2\{y}))+2 by omega,pow_add];ring
   rw[hef];linarith
  have hw1:wt r1=2:=by dsimp[wt];rw[if_pos hcv]
  rw[← Finset.add_sum_erase R (fun r=>wt r*z5 r) hbz,hw1,z21 hy hcw,
   show R.erase r1=R' from rfl,hay,sum_union hcx]
  have hb_le:=hdd Rb b (filter_subset _ _) fun r hr=>(mem_filter.mp hr).2;have hc_le:=hdd Rc c (filter_subset _ _) hda;linarith
 ·
  rcases card_eq_two.mp h2 with ⟨r1,r2,hne12,hSeq⟩
  have hv:r1∈S21:=by rw[hSeq];simp
  have hah:r2∈S21:=by rw[hSeq];simp
  have hcv:=(mem_filter.mp hv).1;have heg:=(mem_filter.mp hah).1;have hcw:=(mem_filter.mp hv).2;have heh:=(mem_filter.mp hah).2
  have hy:#r1.1=2:=by have:=(hC_g r1 hcv).1;omega
  have haj:#r2.1=2:=by have:=(hC_g r2 heg).1;omega
  have hbz:r1∈R:=by simp[R,hcv]
  have hei:r2∈R:=by simp[R,heg]
  rcases card_eq_one.mp hcw with ⟨i,hi⟩;rcases card_eq_one.mp heh with ⟨j,hj⟩;have hak:j∈r1.1:=z2b hcross hei hj hbz hne12;have hal:i∈r2.1:=z2b hcross hbz hi hei hne12.symm
  have hij:i≠ j:=fun h=>disjoint_left.mp (hsub r1 hbz).2.2 (h ▸ hak) (hi ▸ by simp)
  rcases z24 hy hak with ⟨u,hju,hp1r⟩;rcases z24 haj hal with ⟨v,hiv,hp2r⟩
  have huv:u≠ v:=fun h=>by
   have hd1:=(hC_g r1 hcv).2;have hd2:=(hC_g r2 heg).2;rw[hp1r,hi,sum_pair hju.symm,sum_singleton] at hd1;rw[hp2r,hj,sum_pair hiv.symm,sum_singleton,← h] at hd2
   exact hij (hinj (hEA ((hsub r1 hbz).2.1 (hi ▸ by simp))) (hEA ((hsub r2 hei).2.1 (hj ▸ by simp))) (by linear_combination hd2 - hd1))
  let R':=R\{r1,r2}
  have hap:∀ r∈R',({i,j}:Finset (ZMod M))⊆r.1:=fun r hr z hz=>by
   have hrR:=(mem_sdiff.mp hr).1
   have hnr:r≠ r1∧r≠ r2:=by simpa using (mem_sdiff.mp hr).2
   simp only[mem_insert,mem_singleton] at hz;exact hz.elim (· ▸ z2b hcross hbz hi hrR hnr.1) (· ▸ z2b hcross hei hj hrR hnr.2)
  have har:∀ r∈R',({u,v}:Finset (ZMod M))⊆r.2:=fun r hr z hz=>by
   have hrR:=(mem_sdiff.mp hr).1
   have hnr:r≠ r1∧r≠ r2:=by simpa using (mem_sdiff.mp hr).2
   simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
   · rcases (hcross r1 hbz r hrR hnr.1.symm).1 with ⟨w,hw⟩;have ⟨w1,w2⟩:=mem_inter.mp hw;rw[hp1r] at w1;simp at w1
     exact w1.elim (fun h=>absurd (disjoint_left.mp (hsub r hrR).2.2 (hap r hr (by simp)) (h ▸ w2)) id) (· ▸ w2)
   · rcases (hcross r2 hei r hrR hnr.2.symm).1 with ⟨w,hw⟩;have ⟨w1,w2⟩:=mem_inter.mp hw;rw[hp2r] at w1;simp at w1
     exact w1.elim (fun h=>absurd (disjoint_left.mp (hsub r hrR).2.2 (hap r hr (by simp)) (h ▸ w2)) id) (· ▸ w2)
  have has:=z10 (E:=E) (S:=({i,j}:Finset (ZMod M))) (R:=R')
   (fun r hr=>hsub r (mem_sdiff.mp hr).1)
   (fun a ha b hb hne=>hcross a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hne)
   (fun r hr=>disjoint_right.mpr fun z hz=>disjoint_left.mp (hsub r (mem_sdiff.mp hr).1).2.2 (hap r hr hz))
  let H1:=R'.image fun r=>(r.1\{i,j},r.2)
  have hat:=z12 (E:=E\{i,j}) (S:=({u,v}:Finset (ZMod M))) (R:=H1) has.2.1 has.2.2
   (fun h hh=>by
    rcases mem_image.mp hh with ⟨r,hr,rfl⟩;exact disjoint_right.mpr fun z hz hzr=>
     disjoint_left.mp (hsub r (mem_sdiff.mp hr).1).2.2 (mem_sdiff.mp hzr).1 (har r hr hz))
  let H2:=H1.image fun h=>(h.1,h.2\{u,v})
  have hR'_le: ∑ r∈R',wt r*z5 r≤1 / 16:=by
   have hae:=z25 hat.2.1 hat.2.2
   have hpt:∀ r∈R',wt r*z5 r≤(1 / 16:ℚ)*z6 (r.1\{i,j},r.2\{u,v}):=fun r hr=>by
    have hrR:=(mem_sdiff.mp hr).1;have hav:=card_sdiff_add_card_eq_card (hap r hr);have haw:=card_sdiff_add_card_eq_card (har r hr);rw[Finset.card_pair hij] at hav;rw[Finset.card_pair huv] at haw
    have hm:z5 r=(1 / 16:ℚ)*z5 (r.1\{i,j},r.2\{u,v}):=by
     unfold z5;dsimp only
     rw[show #r.1+#r.2=(#(r.1\{i,j})+#(r.2\{u,v}))+4 by omega,pow_add];norm_num
    rw[hm,z9]
    have hl:0≤ z6 (r.1\{i,j},r.2\{u,v}):=by dsimp[z6];positivity
    rcases mem_union.mp hrR with hCD' | hF'
    · rcases mem_union.mp hCD' with hC' | hD'
      · have hu:z8 #(r.1\{i,j}) #(r.2\{u,v})≤1 / 2:=by
         rw[show #(r.1\{i,j})=#(r.2\{u,v})+1 by have:=(hC_g r hC').1;omega,za]
         exact z2e (by omega)
        dsimp[wt];rw[if_pos hC'];nlinarith
      · have hu:z8 #(r.1\{i,j}) #(r.2\{u,v})≤1:=zc _ _;dsimp[wt];rw[if_neg (disjoint_right.mp hCD hD')];nlinarith
    · have hu:z8 #(r.1\{i,j}) #(r.2\{u,v})≤1:=zc _ _;dsimp[wt];rw[if_neg (disjoint_right.mp hCF hF')];nlinarith
   calc _≤ ∑ r∈R',(1 / 16:ℚ)*z6 (r.1\{i,j},r.2\{u,v}):=sum_le_sum hpt
     _ = (1 / 16:ℚ)* ∑ r∈R',z6 (r.1\{i,j},r.2\{u,v}):=(mul_sum _ _ _).symm
     _ = (1 / 16:ℚ)* ∑ h∈H2,z6 h:=by rw[sum_image hat.1,sum_image has.1]
     _≤1 / 16:=by linarith
  have hax:({r1,r2}:Finset (SRow (ZMod M)))⊆R:=fun r hr=>by simp at hr;rcases hr with rfl | rfl <;> assumption
  have hay:=(Finset.sum_sdiff hax (f:=fun r=>wt r*z5 r)).symm;rw[sum_pair hne12] at hay
  have hw1:wt r1=2:=by dsimp[wt];rw[if_pos hcv]
  have hw2:wt r2=2:=by dsimp[wt];rw[if_pos heg]
  rw[hay,hw1,hw2,z21 hy hcw,z21 haj heh,show R\{r1,r2}=R' from rfl];linarith
lemma z3d (c2 c4 k:ℕ) (hk:k≤ c2+3*c4) :
 ∃ p0 p1 p2:ℕ,p0+p1+p2=c2+c4+k∧p0+2*p1+4*p2=2*c2+4*c4∧
  p2≤ c4∧(1≤ k→2≤ p0∨2≤ p1):=by
 induction k with
 | zero=>exact ⟨0,c2,c4,by omega,by omega,le_rfl,by omega⟩
 | succ k ih=>
  rcases ih (by omega) with ⟨p0,p1,p2,hlen,hsum,hp2_le,_⟩;by_cases hp2:1≤ p2
  · exact ⟨p0,p1+2,p2 - 1,by omega,by omega,by omega,fun _ => Or.inr (by omega)⟩
  · exact ⟨p0+2,p1 - 1,0,by omega,by omega,by omega,fun _ => Or.inl (by omega)⟩
lemma z3e {M:ℕ} [NeZero M] {A E K:Finset (ZMod M)} (hA:IsValidMod A)
 {g:ZMod M} (hgA:g∈A) (h2gA:2*g∈A) (hg_ne:g≠2*g)
 (hEeq:E=A\{g,2*g}) (hKE:K⊆E) (hKO:K⊆z2f A 0) (hK6:6≤#K)
 (f:Finset (ZMod M)→ Finset (ZMod M)) (mg:Finset (ZMod M)→ℕ)
 (hf_mem:∀ S∈E.powerset,f S∈E.powerset)
 (hf_inj:∀ S1∈E.powerset,∀ S2∈E.powerset,f S1=f S2→ S1=S2)
 (hmg_ge2:∀ S∈E.powerset,mg S≤4→2≤ mg S∧(#(f S):ℤ) - #S≤(mg S:ℤ) - 2)
 (hmg_sum:∀ S∈E.powerset,∑ x∈f S,x= ∑ x∈S,x+((mg S:ℤ)+((#(f S):ℤ) - #S)) • g) :
 let U:=E.powerset.filter fun S=>
  mg S=2∨(mg S=3∧(#(f S):ℤ) - #S≤0)∨(mg S=4∧(#(f S):ℤ) - #S≤-1)
 ;(∑ S∈U,((5 - mg S:ℕ):ℚ)) / (2:ℚ)^#E≤5 / 32:=by
 intro U
 have hdisj_g:∀ W⊆E,g∉W∧2*g∉W:=fun W hW=>by
  have:∀ z∈W,z∈A\{g,2*g}:=fun z hz=>hEeq ▸ hW hz
  exact ⟨fun h=>(mem_sdiff.mp (this g h)).2 (by simp),
   fun h=>(mem_sdiff.mp (this (2*g) h)).2 (by simp)⟩
 have c:∀ W⊆E,W⊆A:=fun W hW z hz=>(mem_sdiff.mp (hEeq ▸ hW hz)).1
 have e:∀ y∈K,∃ x∈A,2*x=y:=fun y hy=>by
  rcases mem_image.mp (hKO hy) with ⟨x,hxD,hxy⟩
  exact ⟨x,(mem_filter.mp hxD).1,by simpa using hxy⟩
 let inv:ZMod M→ ZMod M:=fun y=>if h:∃ x∈A,2*x=y then Classical.choose h else 0
 have j:∀ y∈K,inv y∈A∧2*inv y=y:=fun y hy=>by
  dsimp[inv];rw[dif_pos (e y hy)];exact Classical.choose_spec (e y hy)
 have l:∀ S∈U,#(K\S)+#(K∩f S)≤ mg S - 2:=fun S hSU=>by
  have n:=mem_powerset.mp (mem_filter.mp hSU).1;have o:=mem_powerset.mp (hf_mem S (mem_filter.mp hSU).1);have q:=(mem_filter.mp hSU).2
  set m:=mg S;set T:=f S;set d:ℤ:=(#T:ℤ) - #S
  have r:m≤4:=by rcases q with h | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  have h2d:=hmg_ge2 S (mem_filter.mp hSU).1 r
  have hm_b:2≤ m∧m≤4∧m+d≤3:=by
   rcases q with h | ⟨h,hd⟩ | ⟨h,hd⟩
   · exact ⟨by omega,by omega,by change (mg S:ℤ)+((#(f S):ℤ) - #S)≤3;omega⟩
   · exact ⟨by omega,by omega,by omega⟩
   · exact ⟨by omega,by omega,by omega⟩
  by_contra hgt
  have hm1_le:m - 1≤#(K\S)+#(K∩T):=by omega
  let u':=min #(K\S) (m - 1)
  let v':=m - 1 - u'
  rcases Finset.exists_subset_card_eq (Nat.min_le_left _ _:u' ≤#(K\S)) with ⟨A1,hA1s,hA1c⟩
  rcases Finset.exists_subset_card_eq (by omega:v' ≤#(K∩T)) with ⟨A2,hA2s,hA2c⟩;have s:A1⊆E\S:=hA1s.trans (Finset.sdiff_subset_sdiff hKE Subset.rfl);have w:A2⊆T:=hA2s.trans inter_subset_right;have ha:A1⊆K:=hA1s.trans sdiff_subset;have hb:A2⊆K:=hA2s.trans inter_subset_left
  let cG:ℕ:=(3 - (m:ℤ) - d).toNat
  let mult:ZMod M→ℕ:=fun z=>
   (if z∈T\A2 then 1 else 0)+(if z∈(E\S)\A1 then 1 else 0)+(if z=g then cG else 0)+
   (∑ y∈A1,if z=inv y then 2 else 0)+ ∑ y∈A2,if z=inv y then 2 else 0
  have he:∀ W⊆A,∑ z∈A,(if z∈W then 1 else 0)=#W:=fun W hW=>by
   rw[Finset.sum_boole,Nat.cast_id];congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hW h
  have hf:∀ W⊆A,∑ z∈A,((if z∈W then 1 else 0:ℕ):ZMod M)*z= ∑ z∈W,z:=fun W hW=>by
   calc _ = ∑ z∈A,if z∈W then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
     _ = ∑ z∈A.filter (·∈W),z:=(sum_filter _ _).symm
     _ = _:=by congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hW h
  have hg:∀ W⊆K,∑ z∈A,∑ y∈W,(if z=inv y then 2 else 0)=2*#W:=fun W hW=>by
   rw[sum_comm]
   have:∀ y∈W,∑ z∈A,(if z=inv y then 2 else 0)=2:=fun y hy=>by simp[(j y (hW hy)).1]
   rw[sum_congr rfl this,sum_const,smul_eq_mul,mul_comm]
  have hh:∀ W⊆K,∑ z∈A,((∑ y∈W,if z=inv y then 2 else 0:ℕ):ZMod M)*z= ∑ y∈W,y:=fun W hW=>by
   simp_rw[Nat.cast_sum,sum_mul];rw[sum_comm];refine sum_congr rfl fun y hy=>?_
   calc _ = ∑ z∈A,if z=inv y then (2:ZMod M)*z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
     _ = 2*inv y:=by simp[(j y (hW hy)).1]
     _ = y:=(j y (hW hy)).2
  have hmc: ∑ z∈A,mult z=#A:=by
   have h1:#(T\A2)+#A2=#T:=card_sdiff_add_card_eq_card w;have h2:#((E\S)\A1)+#A1=#(E\S):=card_sdiff_add_card_eq_card s;have h3:#(E\S)+#S=#E:=card_sdiff_add_card_eq_card n
   have h4:#E+2=#A:=by
    rw[hEeq]
    have hj:({g,2*g}:Finset (ZMod M))⊆A:=fun z hz=>by simp at hz;exact hz.elim (· ▸ hgA) (· ▸ h2gA)
    have:=card_sdiff_add_card_eq_card hj
    rw[Finset.card_pair hg_ne] at this;exact this
   simp only[mult,sum_add_distrib];rw[he _ (sdiff_subset.trans (c T o)),
    he _ (sdiff_subset.trans (sdiff_subset.trans (c E Subset.rfl))),
    show ∑ z∈A,(if z=g then cG else 0)=cG by simp[hgA],
    hg A1 ha,hg A2 hb]
   omega
  have hms: ∑ z∈A,(mult z:ZMod M)*z= ∑ z∈A,z:=by
   have h1:=Finset.sum_sdiff w (f:=id);have h2:=Finset.sum_sdiff s (f:=id);have h3:=Finset.sum_sdiff n (f:=id)
   have h4:=Finset.sum_sdiff (show ({g,2*g}:Finset (ZMod M))⊆A from fun z hz=>by simp at hz;exact hz.elim (· ▸ hgA) (· ▸ h2gA)) (f:=id)
   have hm:=hmg_sum S (mem_filter.mp hSU).1;rw[zsmul_eq_mul] at hm
   have ho:(cG:ZMod M)=3 - (m:ZMod M) - ((#T:ZMod M) - (#S:ZMod M)):=by
    have:(cG:ℤ)=3 - (m:ℤ) - d:=Int.toNat_of_nonneg (by omega)
    have hq:=congrArg (fun t:ℤ=>(t:ZMod M)) this;simp only[d,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] at hq;exact hq
   have hrw: ∑ z∈A,(mult z:ZMod M)*z=
    (∑ z∈A,((if z∈T\A2 then 1 else 0:ℕ):ZMod M)*z)+
    (∑ z∈A,((if z∈(E\S)\A1 then 1 else 0:ℕ):ZMod M)*z)+
    (∑ z∈A,((if z=g then cG else 0:ℕ):ZMod M)*z)+
    (∑ z∈A,((∑ y∈A1,if z=inv y then 2 else 0:ℕ):ZMod M)*z)+
    (∑ z∈A,((∑ y∈A2,if z=inv y then 2 else 0:ℕ):ZMod M)*z):=by
    simp_rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by simp only[mult];push_cast;ring
   rw[hrw,hf _ (sdiff_subset.trans (c T o)),
    hf _ (sdiff_subset.trans (sdiff_subset.trans (c E Subset.rfl))),
    show ∑ z∈A,((if z=g then cG else 0:ℕ):ZMod M)*z=(cG:ZMod M)*g by
     calc _ = ∑ z∈A,if z=g then (cG:ZMod M)*z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
       _ = _:=by simp[hgA],
    hh A1 ha,hh A2 hb,ho]
   dsimp[id] at h1 h2 h3 h4;rw[← hEeq] at h4;rw[sum_pair hg_ne] at h4;simp only[Int.cast_add,Int.cast_sub,Int.cast_natCast] at hm
   linear_combination h1+h2+h3+h4+hm
  have hs:=hA mult hmc hms
  have ht:A1.Nonempty∨A2.Nonempty:=by
   by_cases h:A1.Nonempty;exact Or.inl h
   rw[Finset.not_nonempty_iff_eq_empty] at h
   exact Or.inr (card_pos.mp (by rw[h] at hA1c;simp at hA1c;omega))
  rcases ht with ⟨y0,hy0⟩ | ⟨y0,hy0⟩
  · have hu:=hs (inv y0) (j y0 (ha hy0)).1
    have hv:2≤ ∑ y∈A1,if inv y0=inv y then 2 else 0:=
     (by simp:2=if inv y0=inv y0 then 2 else 0).trans_le
      (Finset.single_le_sum (f:=fun y=>if inv y0=inv y then 2 else 0) (fun _ _ => Nat.zero_le _) hy0)
    dsimp[mult] at hu;omega
  · have hu:=hs (inv y0) (j y0 (hb hy0)).1
    have hv:2≤ ∑ y∈A2,if inv y0=inv y then 2 else 0:=
     (by simp:2=if inv y0=inv y0 then 2 else 0).trans_le
      (Finset.single_le_sum (f:=fun y=>if inv y0=inv y then 2 else 0) (fun _ _ => Nat.zero_le _) hy0)
    dsimp[mult] at hu;omega
 let φ:ℕ→ℚ:=fun t=>max 0 ((3 / 2:ℚ) - t)
 have hpt:∀ S∈U,((5 - mg S:ℕ):ℚ)≤φ #(K\S)+φ #(K∩f S):=fun S hSU=>by
  have huv:=l S hSU;have q:=(mem_filter.mp hSU).2
  have hv:2≤ mg S:=(hmg_ge2 S (mem_filter.mp hSU).1 (by rcases q with h | ⟨h,_⟩ | ⟨h,_⟩ <;> omega)).1
  have hle4:mg S≤4:=by rcases q with h | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  dsimp[φ];by_cases h1:mg S=2
  · have:#(K\S)=0∧#(K∩f S)=0:=by omega
    rw[h1,this.1,this.2];norm_num
  · by_cases h2:mg S=3
    · have:(#(K\S)=0∧#(K∩f S)≤1)∨(#(K\S)=1∧#(K∩f S)=0):=by omega
      rcases this with ⟨a0,b1⟩ | ⟨a1,b0⟩
      · have bq:(#(K∩f S):ℚ)≤1:=by exact_mod_cast b1
        rw[h2,a0];push_cast
        have:=le_max_right (0:ℚ) (3 / 2 - (#(K∩f S):ℚ))
        have:=le_max_right (0:ℚ) (3 / 2 - (0:ℚ));linarith
      · rw[h2,a1,b0];norm_num
    · have h4:mg S=4:=by omega
      rw[h4]
      have:#(K\S)=0∨#(K∩f S)=0∨(#(K\S)=1∧#(K∩f S)=1):=by omega
      rcases this with a0 | b0 | ⟨a1,b1⟩
      · rw[a0];have:=le_max_left (0:ℚ) (3 / 2 - (#(K∩f S):ℚ));have:=le_max_right (0:ℚ) (3 / 2 - (0:ℚ));push_cast;linarith
      · rw[b0];have:=le_max_left (0:ℚ) (3 / 2 - (#(K\S):ℚ));have:=le_max_right (0:ℚ) (3 / 2 - (0:ℚ));push_cast;linarith
      · rw[a1,b1];norm_num
 have haa: ∑ S∈U,((5 - mg S:ℕ):ℚ)≤ ∑ S∈E.powerset,φ #(K\S)+ ∑ S∈E.powerset,φ #(K∩f S):=by
  calc _≤ ∑ S∈U,(φ #(K\S)+φ #(K∩f S)):=sum_le_sum hpt
    _≤ ∑ S∈E.powerset,(φ #(K\S)+φ #(K∩f S)):=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by dsimp[φ];positivity
    _ = _:=sum_add_distrib
 have hab: ∑ S∈E.powerset,φ #(K∩f S)= ∑ S∈E.powerset,φ #(K∩S):=by
  have himg:E.powerset.image f=E.powerset:=eq_of_subset_of_card_le
   (fun T hT=>by rcases mem_image.mp hT with ⟨S,hS,rfl⟩;exact hf_mem S hS)
   (by rw[card_image_of_injOn hf_inj])
  conv_rhs=>rw[← himg]
  exact (sum_image (f:=fun S=>φ #(K∩S)) hf_inj).symm
 have had: ∑ S∈E.powerset,φ #(K\S)= ∑ S∈E.powerset,φ #(K∩S):=by
  refine sum_bij (fun S _ => E\S)
   (fun S _ => mem_powerset.mpr sdiff_subset)
   (fun S1 h1 S2 h2 heq=>by
    have h1':=mem_powerset.mp h1;have h2':=mem_powerset.mp h2;rw[← Finset.sdiff_sdiff_eq_self h1',← Finset.sdiff_sdiff_eq_self h2',heq])
   (fun T hT=>⟨E\T,mem_powerset.mpr sdiff_subset,Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT)⟩)
   (fun S _ => by congr 2;ext x;simp only[mem_sdiff,mem_inter];exact ⟨fun ⟨hxK,hn⟩=>⟨hxK,hKE hxK,hn⟩,fun ⟨hxK,_,hn⟩=>⟨hxK,hn⟩⟩)
 have hag: ∑ S∈E.powerset,φ #(K∩S)=(2:ℚ)^(#E - #K)*((3+#K:ℚ) / 2):=by
  have hah: ∑ S∈E.powerset,φ #(K∩S)=
   ∑ A∈K.powerset,∑ B∈(E\K).powerset,φ #A:=by
   rw[← sum_product'];refine (sum_bij (fun p _ => p.1∪p.2)
    (fun p hp=>by
     have ⟨h1,h2⟩:=mem_product.mp hp;exact mem_powerset.mpr (union_subset ((mem_powerset.mp h1).trans hKE)
      ((mem_powerset.mp h2).trans sdiff_subset)))
    (fun p1 hp1 p2 hp2 heq=>by
     have h11:=mem_powerset.mp (mem_product.mp hp1).1;have h12:=mem_powerset.mp (mem_product.mp hp1).2;have h21:=mem_powerset.mp (mem_product.mp hp2).1;have h22:=mem_powerset.mp (mem_product.mp hp2).2;refine Prod.ext (Finset.ext fun x=>?_) (Finset.ext fun x=>?_)
     · constructor <;> intro hx
       · have:x∈p2.1∪p2.2:=heq ▸ Finset.mem_union_left _ hx;exact (mem_union.mp this).resolve_right fun h=>(mem_sdiff.mp (h22 h)).2 (h11 hx)
       · have:x∈p1.1∪p1.2:=heq.symm ▸ Finset.mem_union_left _ hx;exact (mem_union.mp this).resolve_right fun h=>(mem_sdiff.mp (h12 h)).2 (h21 hx)
     · constructor <;> intro hx
       · have:x∈p2.1∪p2.2:=heq ▸ Finset.mem_union_right _ hx;exact (mem_union.mp this).resolve_left fun h=>(mem_sdiff.mp (h12 hx)).2 (h21 h)
       · have:x∈p1.1∪p1.2:=heq.symm ▸ Finset.mem_union_right _ hx;exact (mem_union.mp this).resolve_left fun h=>(mem_sdiff.mp (h22 hx)).2 (h11 h))
    (fun S hS=>⟨(K∩S,S\K),mem_product.mpr ⟨mem_powerset.mpr inter_subset_left,
     mem_powerset.mpr (Finset.sdiff_subset_sdiff (mem_powerset.mp hS) Subset.rfl)⟩,
     by ext x;simp only[mem_union,mem_inter,mem_sdiff];tauto⟩)
    (fun p hp=>by
     have h1:=mem_powerset.mp (mem_product.mp hp).1;have h2:=mem_powerset.mp (mem_product.mp hp).2;congr 2;ext x;simp only[mem_inter,mem_union];constructor
     · intro h;exact ⟨h1 h,Or.inl h⟩
     · rintro ⟨hxK,h | h⟩;exact h;exact absurd hxK (mem_sdiff.mp (h2 h)).2)).symm
  rw[hah]
  have ham:∀ A∈K.powerset,∑ _B∈(E\K).powerset,φ #A=(2:ℚ)^(#E - #K)*φ #A:=fun A _ => by
   rw[sum_const,Finset.card_powerset,Finset.card_sdiff_of_subset hKE,nsmul_eq_mul];push_cast;rfl
  rw[sum_congr rfl ham,← mul_sum];congr 1
  have han:K.powerset.filter (fun A=>#A≤1)={∅}∪K.image (fun x=>{x}):=by
   ext A;simp only[mem_filter,mem_powerset,mem_union,mem_singleton,mem_image];constructor
   · rintro ⟨hAK,hc⟩;rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
     · exact Or.inl (card_eq_zero.mp h0)
     · rcases card_eq_one.mp h1 with ⟨x,rfl⟩;exact Or.inr ⟨x,hAK (by simp),rfl⟩
   · rintro (rfl | ⟨x,hxK,rfl⟩)
     · exact ⟨empty_subset _,by simp⟩
     · exact ⟨singleton_subset_iff.mpr hxK,by simp⟩
  have hao:∀ A∈K.powerset,A∉K.powerset.filter (fun A=>#A≤1)→φ #A=0:=fun A hA hn=>by
   have:2≤#A:=by by_contra hlt;exact hn (mem_filter.mpr ⟨hA,by omega⟩)
   dsimp[φ];have h2q:(2:ℚ)≤(#A:ℚ):=Nat.ofNat_le_cast.mpr this
   exact max_eq_left (by linarith)
  rw[← sum_subset (filter_subset _ _) hao,han,
   sum_union (Finset.disjoint_singleton_left.mpr (by simp)),
   sum_singleton,sum_image (fun a _ b _ h=>Finset.singleton_injective h)]
  have h1s: ∑ x∈K,φ #({x}:Finset (ZMod M))=#K*(1 / 2:ℚ):=by
   rw[sum_congr rfl fun x _ => show φ #({x}:Finset (ZMod M))=1 / 2 by dsimp[φ];norm_num,
    sum_const,nsmul_eq_mul]
  rw[h1s];dsimp[φ];norm_num;ring
 have haq:∀ k:ℕ,6≤ k→((3+k:ℚ)) / (2:ℚ)^k≤9 / 64:=fun k hk=>by
  induction k,hk using Nat.le_induction with
  | base=>norm_num
  | succ k hk ih=>
   rw[pow_succ]
   have hpos:(0:ℚ)<(2:ℚ)^k:=by positivity
   have:((3+(k+1:ℕ):ℚ)) / ((2:ℚ)^k*2)≤((3+k:ℚ)) / (2:ℚ)^k:=by
    rw[div_le_div_iff₀ (by positivity) hpos]
    have:(6:ℚ)≤ k:=by exact_mod_cast hk
    push_cast;nlinarith
   exact this.trans ih
 have hpow:(2:ℚ)^#E=(2:ℚ)^(#E - #K)*(2:ℚ)^#K:=by
  rw[← pow_add];congr 1;have:=card_le_card hKE;omega
 calc (∑ S∈U,((5 - mg S:ℕ):ℚ)) / (2:ℚ)^#E
     ≤(∑ S∈E.powerset,φ #(K\S)+ ∑ S∈E.powerset,φ #(K∩f S)) / (2:ℚ)^#E:=
         div_le_div_of_nonneg_right haa (by positivity)
   _ = (2*((2:ℚ)^(#E - #K)*((3+#K:ℚ) / 2))) / ((2:ℚ)^(#E - #K)*(2:ℚ)^#K):=by
         rw[had,hab,hag,hpow];ring
   _ = (3+#K:ℚ) / (2:ℚ)^#K:=by field_simp
   _≤9 / 64:=haq #K hK6
   _≤5 / 32:=by norm_num
set_option maxHeartbeats 1600000 in
lemma z3f {M:ℕ} [NeZero M] {A E:Finset (ZMod M)} (hA:IsValidMod A)
 {x y z:ZMod M}
 (hS9_sub:({x,2*x,4*x,y,2*y,4*y,z,2*z,4*z}:Finset (ZMod M))⊆A)
 (hS9_c:#({x,2*x,4*x,y,2*y,4*y,z,2*z,4*z}:Finset (ZMod M))=9)
 (hEeq:E=A\{2*x,4*x})
 (f:Finset (ZMod M)→ Finset (ZMod M)) (mg:Finset (ZMod M)→ℕ)
 (hf_mem:∀ S∈E.powerset,f S∈E.powerset)
 (hmg_ge2:∀ S∈E.powerset,mg S≤4→2≤ mg S∧(#(f S):ℤ) - #S≤(mg S:ℤ) - 2)
 (hmg_sum:∀ S∈E.powerset,∑ w∈f S,w= ∑ w∈S,w+((mg S:ℤ)+((#(f S):ℤ) - #S)) • (2*x)) :
 let U:=E.powerset.filter fun S=>
  mg S=2∨(mg S=3∧(#(f S):ℤ) - #S≤0)∨(mg S=4∧(#(f S):ℤ) - #S≤-1)
 ;(∑ S∈U,((5 - mg S:ℕ):ℚ)) / (2:ℚ)^#E≤5 / 32:=by
 intro U
 have b:∀ l:List (ZMod M),l.toFinset.card=l.length→ l.Nodup:=fun l=>by
  induction l with
  | nil=>intro _;exact List.nodup_nil
  | cons a t ih=>
   intro h;simp only[List.toFinset_cons,List.length_cons] at h;by_cases ha:a∈t
   · rw[insert_eq_of_mem (List.mem_toFinset.mpr ha)] at h
     have:=List.toFinset_card_le t;omega
   · rw[card_insert_of_notMem (by rwa [List.mem_toFinset])] at h
     exact List.nodup_cons.mpr ⟨ha,ih (by omega)⟩
 have c:([x,2*x,4*x,y,2*y,4*y,z,2*z,4*z]:List (ZMod M)).Nodup:=by
  have e:([x,2*x,4*x,y,2*y,4*y,z,2*z,4*z]:List (ZMod M)).toFinset.card=
   ([x,2*x,4*x,y,2*y,4*y,z,2*z,4*z]:List (ZMod M)).length:=by
   simpa using hS9_c
  exact b _ e
 have n:x∈A:=hS9_sub (by simp)
 have o:2*x∈A:=hS9_sub (by simp)
 have p:4*x∈A:=hS9_sub (by simp)
 have q:y∈A:=hS9_sub (by simp)
 have v:2*y∈A:=hS9_sub (by simp)
 have hf:4*y∈A:=hS9_sub (by simp)
 have hh:z∈A:=hS9_sub (by simp)
 have hj:2*z∈A:=hS9_sub (by simp)
 have hk:4*z∈A:=hS9_sub (by simp)
 have hm:2*x≠4*x:=by
  simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at c;exact c.2.1.1
 have ho:E⊆A:=hEeq ▸ sdiff_subset
 let g:ZMod M:=2*x
 let H:Finset (ZMod M):={4*y,4*z}
 let K:Finset (ZMod M):={2*y,4*y,2*z,4*z}
 have hp:∀ (i j:Fin 9),i≠ j→
  ([x,2*x,4*x,y,2*y,4*y,z,2*z,4*z]:List (ZMod M)).get (i.cast (by rfl))≠
  ([x,2*x,4*x,y,2*y,4*y,z,2*z,4*z]:List (ZMod M)).get (j.cast (by rfl)):=
  fun i j hij h=>hij (by have:=(List.nodup_iff_injective_get.mp c) h;simpa using this)
 have hv:4*y≠4*z:=hp 5 8 (by decide)
 have hx:2*y≠2*z:=hp 4 7 (by decide)
 have hy:2*y≠4*y:=hp 4 5 (by decide)
 have hz:2*y≠4*z:=hp 4 8 (by decide)
 have haa:4*y≠2*z:=hp 5 7 (by decide)
 have hab:2*z≠4*z:=hp 7 8 (by decide)
 have hac:K⊆E:=fun w hw=>by
  have hwA:w∈A:=hS9_sub (by
   simp only[K,mem_insert,mem_singleton] at hw;simp only[mem_insert,mem_singleton];rcases hw with rfl | rfl | rfl | rfl
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  rw[hEeq];refine mem_sdiff.mpr ⟨hwA,fun hg=>?_⟩;simp only[K,mem_insert,mem_singleton] at hw hg;rcases hw with rfl | rfl | rfl | rfl <;> rcases hg with h | h
  · exact hp 4 1 (by decide) h
  · exact hp 4 2 (by decide) h
  · exact hp 5 1 (by decide) h
  · exact hp 5 2 (by decide) h
  · exact hp 7 1 (by decide) h
  · exact hp 7 2 (by decide) h
  · exact hp 8 1 (by decide) h
  · exact hp 8 2 (by decide) h
 have hae:#K=4:=by
  simp only[K]
  rw[card_insert_of_notMem (by simp[hy,hx,hz]),
   card_insert_of_notMem (by simp[haa,hv]),Finset.card_pair hab]
 have hH_c:#H=2:=Finset.card_pair hv
 have hag:H⊆K:=fun w hw=>by
  simp only[H,mem_insert,mem_singleton] at hw;simp only[K,mem_insert,mem_singleton];rcases hw with rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr rfl))
 have hah:∀ W⊆E,2*x∉W∧4*x∉W:=fun W hW=>
  ⟨fun h=>(mem_sdiff.mp (hEeq ▸ hW h)).2 (by simp),
   fun h=>(mem_sdiff.mp (hEeq ▸ hW h)).2 (by simp)⟩
 let cap:ZMod M→ℕ:=fun w=>if w∈H then 3 else if w∈({2*y,2*z}:Finset (ZMod M)) then 1 else 0
 let aW:Finset (ZMod M)→ℕ:=fun W=> ∑ w∈W∩K,cap w
 have hai:∀ S∈U,((aW (f S)+aW (E\S):ℕ):ℤ)≤2*(mg S:ℤ)+((#(f S):ℤ) - #S) - 5:=fun S hSU=>by
  have hSE:=mem_powerset.mp (mem_filter.mp hSU).1;have hTE:=mem_powerset.mp (hf_mem S (mem_filter.mp hSU).1);have hal:=(mem_filter.mp hSU).2
  set m:=mg S;set T:=f S;set d:ℤ:=(#T:ℤ) - #S
  have ham:m≤4:=by rcases hal with h | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  have h2d:=hmg_ge2 S (mem_filter.mp hSU).1 ham
  have hm_b:2≤ m∧m≤4∧m+d≤3:=by
   rcases hal with h | ⟨h,hd⟩ | ⟨h,hd⟩
   · exact ⟨by omega,by omega,by change (mg S:ℤ)+((#(f S):ℤ) - #S)≤3;omega⟩
   · exact ⟨by omega,by omega,by omega⟩
   · exact ⟨by omega,by omega,by omega⟩
  by_contra hgt
  let cG:ℕ:=(3 - (m:ℤ) - d).toNat
  let c2y:=(if 2*y∈T then 1 else 0)+(if 2*y∈E\S then 1 else 0)
  let c4y:=(if 4*y∈T then 1 else 0)+(if 4*y∈E\S then 1 else 0)
  let c2z:=(if 2*z∈T then 1 else 0)+(if 2*z∈E\S then 1 else 0)
  let c4z:=(if 4*z∈T then 1 else 0)+(if 4*z∈E\S then 1 else 0)
  have han:∀ W:Finset (ZMod M),aW W=
   (if 2*y∈W then 1 else 0)+3*(if 4*y∈W then 1 else 0)+
   (if 2*z∈W then 1 else 0)+3*(if 4*z∈W then 1 else 0):=fun W=>by
   dsimp[aW]
   have hao: ∑ w∈W∩K,cap w= ∑ w∈K,if w∈W then cap w else 0:=by
    rw[← sum_filter];congr 1;ext w;simp[and_comm]
   rw[hao];simp only[K]
   rw[sum_insert (by simp[hy,hx,hz]),
    sum_insert (by simp[haa,hv]),sum_pair hab]
   have c1:cap (2*y)=1:=by simp[cap,H,hy,hz]
   have c2:cap (4*y)=3:=by simp[cap,H]
   have c3:cap (2*z)=1:=by simp[cap,H,haa.symm,hab]
   have c4:cap (4*z)=3:=by simp[cap,H]
   rw[c1,c2,c3,c4];split_ifs <;> omega
  have hcap_ge:m - 1≤(c2y+3*c4y)+(c2z+3*c4z)+cG:=by
   have h1:=han T;have h2:=han (E\S);omega
  let ky:=min (m - 1) (c2y+3*c4y)
  let kz:=min (m - 1 - ky) (c2z+3*c4z)
  let kx:=m - 1 - ky - kz
  rcases z3d c2y c4y ky (Nat.min_le_right _ _) with ⟨py0,py1,py2,hly,hsy,_,hry⟩;rcases z3d c2z c4z kz (Nat.min_le_right _ _) with ⟨pz0,pz1,pz2,hlz,hsz,_,hrz⟩
  rcases z3d cG 0 kx (by omega) with ⟨px0,px1,px2,hlx,hsx,hpx2_le,hrx⟩
  have hpx2:px2=0:=by omega
  let base:ZMod M→ℕ:=fun w=>
   (if w∈T\K then 1 else 0)+(if w∈(E\S)\K then 1 else 0)
  let mult:ZMod M→ℕ:=fun w=>base w+
   (if w=x then px0 else 0)+(if w=2*x then px1 else 0)+
   (if w=y then py0 else 0)+(if w=2*y then py1 else 0)+(if w=4*y then py2 else 0)+
   (if w=z then pz0 else 0)+(if w=2*z then pz1 else 0)+(if w=4*z then pz2 else 0)
  have hap:∀ W⊆A,∑ w∈A,(if w∈W then 1 else 0)=#W:=fun W hW=>by
   rw[Finset.sum_boole,Nat.cast_id];congr 1;ext w;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hW h
  have haq:∀ W⊆A,∑ w∈A,((if w∈W then 1 else 0:ℕ):ZMod M)*w= ∑ w∈W,w:=fun W hW=>by
   calc _ = ∑ w∈A,if w∈W then w else 0:=sum_congr rfl fun w _ => by split_ifs <;> simp
     _ = ∑ w∈A.filter (·∈W),w:=(sum_filter _ _).symm
     _ = _:=by congr 1;ext w;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hW h
  have har:∀ W:Finset (ZMod M),#(W\K)+
   ((if 2*y∈W then 1 else 0)+(if 4*y∈W then 1 else 0)+(if 2*z∈W then 1 else 0)+(if 4*z∈W then 1 else 0))=#W:=fun W=>by
   have hs:=Finset.card_sdiff_add_card_inter W K
   have hi:#(W∩K)=(if 2*y∈W then 1 else 0)+(if 4*y∈W then 1 else 0)+(if 2*z∈W then 1 else 0)+(if 4*z∈W then 1 else 0):=by
    have:#(W∩K)= ∑ w∈K,if w∈W then 1 else 0:=by
     rw[Finset.sum_boole,Nat.cast_id];congr 1;ext w;simp[and_comm]
    rw[this];simp only[K]
    rw[sum_insert (by simp[hy,hx,hz]),
     sum_insert (by simp[haa,hv]),sum_pair hab];ring
   omega
  have has:∀ W:Finset (ZMod M),∑ w∈W\K,w+
   ((if 2*y∈W then 2*y else 0)+(if 4*y∈W then 4*y else 0)+
    (if 2*z∈W then 2*z else 0)+(if 4*z∈W then 4*z else 0))= ∑ w∈W,w:=fun W=>by
   have hs:=Finset.sum_sdiff (inter_subset_left (s₁:=W) (s₂:=K)) (f:=id);rw[Finset.sdiff_inter_self_left] at hs;have hi: ∑ w∈W∩K,w=(if 2*y∈W then 2*y else 0)+(if 4*y∈W then 4*y else 0)+
    (if 2*z∈W then 2*z else 0)+(if 4*z∈W then 4*z else 0):=by
    have: ∑ w∈W∩K,w= ∑ w∈K,if w∈W then w else 0:=by
     rw[← sum_filter];refine sum_congr (by ext w;simp only[mem_inter,mem_filter,and_comm]) fun _ _ => rfl
    rw[this];simp only[K]
    rw[sum_insert (by simp[hy,hx,hz]),
     sum_insert (by simp[haa,hv]),sum_pair hab];ring
   dsimp[id] at hs;rw[← hi,hs]
  have hmc: ∑ w∈A,mult w=#A:=by
   have hs1:=har T;have hs2:=har (E\S);have hs3:=card_sdiff_add_card_eq_card hSE
   have hs4:#E+2=#A:=by
    rw[hEeq]
    have:=card_sdiff_add_card_eq_card (show ({2*x,4*x}:Finset (ZMod M))⊆A from fun w hw=>by simp at hw;exact hw.elim (· ▸ o) (· ▸ p))
    rw[Finset.card_pair hm] at this;exact this
   have haw: ∑ w∈A,mult w=#(T\K)+#((E\S)\K)+(px0+px1)+(py0+py1+py2)+(pz0+pz1+pz2):=by
    simp only[mult,base,sum_add_distrib];rw[hap _ (sdiff_subset.trans (hTE.trans ho)),
     hap _ (sdiff_subset.trans (sdiff_subset.trans ho))]
    simp[n,o,q,v,hf,hh,hj,hk];ring
   rw[haw];omega
  have hms: ∑ w∈A,(mult w:ZMod M)*w= ∑ w∈A,w:=by
   have haw: ∑ w∈A,(mult w:ZMod M)*w= ∑ w∈T\K,w+ ∑ w∈(E\S)\K,w+
    ((px0:ZMod M)*x+(px1:ZMod M)*(2*x))+
    ((py0:ZMod M)*y+(py1:ZMod M)*(2*y)+(py2:ZMod M)*(4*y))+
    ((pz0:ZMod M)*z+(pz1:ZMod M)*(2*z)+(pz2:ZMod M)*(4*z)):=by
    have hrw:∀ w∈A,(mult w:ZMod M)*w=
     ((if w∈T\K then 1 else 0:ℕ):ZMod M)*w+
     ((if w∈(E\S)\K then 1 else 0:ℕ):ZMod M)*w+
     (if w=x then (px0:ZMod M)*w else 0)+(if w=2*x then (px1:ZMod M)*w else 0)+
     (if w=y then (py0:ZMod M)*w else 0)+(if w=2*y then (py1:ZMod M)*w else 0)+
     (if w=4*y then (py2:ZMod M)*w else 0)+(if w=z then (pz0:ZMod M)*w else 0)+
     (if w=2*z then (pz1:ZMod M)*w else 0)+(if w=4*z then (pz2:ZMod M)*w else 0):=by
     intro w _;dsimp[mult,base];push_cast;simp only[add_mul,ite_mul,zero_mul]
    rw[sum_congr rfl hrw];simp only[sum_add_distrib];rw[haq _ (sdiff_subset.trans (hTE.trans ho)),
     haq _ (sdiff_subset.trans (sdiff_subset.trans ho))]
    simp[n,o,q,v,hf,hh,hj,hk];ring
   have hsx':(px0:ZMod M)*x+(px1:ZMod M)*(2*x)=(cG:ZMod M)*(2*x):=by
    have hba:((px0+2*px1:ℕ):ZMod M)=((2*cG:ℕ):ZMod M):=by rw[(by omega:px0+2*px1=2*cG)]
    have:(px0:ZMod M)+2*(px1:ZMod M)=2*(cG:ZMod M):=by push_cast at hba;exact hba
    linear_combination this*x
   have hsy':(py0:ZMod M)*y+(py1:ZMod M)*(2*y)+(py2:ZMod M)*(4*y)=
    (c2y:ZMod M)*(2*y)+(c4y:ZMod M)*(4*y):=by
    have hba:((py0+2*py1+4*py2:ℕ):ZMod M)=((2*c2y+4*c4y:ℕ):ZMod M):=by rw[hsy]
    have:(py0:ZMod M)+2*(py1:ZMod M)+4*(py2:ZMod M)=2*(c2y:ZMod M)+4*(c4y:ZMod M):=by push_cast at hba;exact hba
    linear_combination this*y
   have hsz':(pz0:ZMod M)*z+(pz1:ZMod M)*(2*z)+(pz2:ZMod M)*(4*z)=
    (c2z:ZMod M)*(2*z)+(c4z:ZMod M)*(4*z):=by
    have hba:((pz0+2*pz1+4*pz2:ℕ):ZMod M)=((2*c2z+4*c4z:ℕ):ZMod M):=by rw[hsz]
    have:(pz0:ZMod M)+2*(pz1:ZMod M)+4*(pz2:ZMod M)=2*(c2z:ZMod M)+4*(c4z:ZMod M):=by push_cast at hba;exact hba
    linear_combination this*z
   have h1:=has T;have h2:=has (E\S);have h3:=Finset.sum_sdiff hSE (f:=id)
   have h4:=Finset.sum_sdiff (show ({2*x,4*x}:Finset (ZMod M))⊆A from fun w hw=>by simp at hw;exact hw.elim (· ▸ o) (· ▸ p)) (f:=id)
   rw[← hEeq,sum_pair hm] at h4;have hsd:=hmg_sum S (mem_filter.mp hSU).1;rw[zsmul_eq_mul] at hsd
   have hbe:(cG:ZMod M)=3 - (m:ZMod M) - ((#T:ZMod M) - (#S:ZMod M)):=by
    have:(cG:ℤ)=3 - (m:ℤ) - d:=Int.toNat_of_nonneg (by omega)
    have hbf:=congrArg (fun t:ℤ=>(t:ZMod M)) this;simp only[d,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] at hbf;exact hbf
   rw[haw,hsx',hsy',hsz',hbe];dsimp[c2y,c4y,c2z,c4z,id] at h1 h2 h3 h4 ⊢;simp only[Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,add_mul,ite_mul,one_mul,zero_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast] at hsd ⊢
   linear_combination h1+h2+h3+h4+hsd
  have hbg:=hA mult hmc hms
  have hbh:1≤ ky∨1≤ kz∨1≤ kx:=by omega
  rcases hbh with h | h | h
  · rcases hry h with h2 | h2
    · have:=hbg y q;rw[show mult y=(((((((base y+if y=x then px0 else 0)+if y=2*x then px1 else 0)+py0)+if y=2*y then py1 else 0)+if y=4*y then py2 else 0)+if y=z then pz0 else 0)+if y=2*z then pz1 else 0)+if y=4*z then pz2 else 0 by simp[mult]] at this;omega
    · have:=hbg (2*y) v;rw[show mult (2*y)=(((((((base (2*y)+if 2*y=x then px0 else 0)+if 2*y=2*x then px1 else 0)+if 2*y=y then py0 else 0)+py1)+if 2*y=4*y then py2 else 0)+if 2*y=z then pz0 else 0)+if 2*y=2*z then pz1 else 0)+if 2*y=4*z then pz2 else 0 by simp[mult]] at this;omega
  · rcases hrz h with h2 | h2
    · have:=hbg z hh;rw[show mult z=(((((((base z+if z=x then px0 else 0)+if z=2*x then px1 else 0)+if z=y then py0 else 0)+if z=2*y then py1 else 0)+if z=4*y then py2 else 0)+pz0)+if z=2*z then pz1 else 0)+if z=4*z then pz2 else 0 by simp[mult]] at this;omega
    · have:=hbg (2*z) hj;rw[show mult (2*z)=(((((((base (2*z)+if 2*z=x then px0 else 0)+if 2*z=2*x then px1 else 0)+if 2*z=y then py0 else 0)+if 2*z=2*y then py1 else 0)+if 2*z=4*y then py2 else 0)+if 2*z=z then pz0 else 0)+pz1)+if 2*z=4*z then pz2 else 0 by simp[mult]] at this;omega
  · rcases hrx h with h2 | h2
    · have:=hbg x n;rw[show mult x=(((((((base x+px0)+if x=2*x then px1 else 0)+if x=y then py0 else 0)+if x=2*y then py1 else 0)+if x=4*y then py2 else 0)+if x=z then pz0 else 0)+if x=2*z then pz1 else 0)+if x=4*z then pz2 else 0 by simp[mult]] at this;omega
    · have:=hbg (2*x) o;rw[show mult (2*x)=(((((((base (2*x)+if 2*x=x then px0 else 0)+px1)+if 2*x=y then py0 else 0)+if 2*x=2*y then py1 else 0)+if 2*x=4*y then py2 else 0)+if 2*x=z then pz0 else 0)+if 2*x=2*z then pz1 else 0)+if 2*x=4*z then pz2 else 0 by simp[mult]] at this;omega
 have hbi:∀ S∈E.powerset,∀ w∈K,
  (if w∈f S then 1 else 0)+(if w∈E\S then 1 else 0)=
  if w∈S\f S then 0 else if w∈f S\S then 2 else 1:=fun S hSE w hwK=>by
  have hwE:=hac hwK;by_cases hS:w∈S <;> by_cases hT:w∈f S <;> simp[hS,hT,hwE]
 have hbk:∀ S∈U,mg S=4∧(#(f S):ℤ) - #S≤-1:=fun S hSU=>by
  have hSE:=mem_powerset.mp (mem_filter.mp hSU).1;have hTE:=mem_powerset.mp (hf_mem S (mem_filter.mp hSU).1);have hal:=(mem_filter.mp hSU).2;have hle:=hai S hSU
  set T:=f S;set P:=S\T;set Q:=T\S
  have hbm:(aW T+aW (E\S):ℤ)=8 - (∑ w∈P∩K,(cap w:ℤ))+(∑ w∈Q∩K,(cap w:ℤ)):=by
   have aux:∀ W:Finset (ZMod M),aW W= ∑ w∈K,(if w∈W then 1 else 0)*cap w:=fun W=>by
    dsimp[aW];rw[show W∩K=K.filter (·∈W) by ext w;simp[and_comm],sum_filter]
    exact sum_congr rfl fun w _ => by split_ifs <;> simp
   have haw: ∑ w∈K,cap w=8:=by
    simp only[K];rw[sum_insert (by simp[hy,hx,hz]),
     sum_insert (by simp[haa,hv]),sum_pair hab]
    simp[cap,H,hy,hz,haa.symm,hab]
   rw[aux T,aux (E\S)];push_cast;rw[← sum_add_distrib];have hpt:∀ w∈K,(if w∈T then (1:ℤ) else 0)*(cap w:ℤ)+(if w∈E\S then (1:ℤ) else 0)*(cap w:ℤ)=
    (cap w:ℤ) - (if w∈P then (cap w:ℤ) else 0)+(if w∈Q then (cap w:ℤ) else 0):=fun w hw=>by
    have hba:=hbi S (mem_filter.mp hSU).1 w hw;have hq:(if w∈T then (1:ℤ) else 0)+(if w∈E\S then (1:ℤ) else 0)=
     ((if w∈P then 0 else if w∈Q then 2 else 1:ℕ):ℤ):=by exact_mod_cast hba
    have hl:(if w∈T then (1:ℤ) else 0)*(cap w:ℤ)+(if w∈E\S then (1:ℤ) else 0)*(cap w:ℤ)=
     ((if w∈P then 0 else if w∈Q then 2 else 1:ℕ):ℤ)*(cap w:ℤ):=by rw[← add_mul,hq]
    rw[hl];by_cases hS':w∈S <;> by_cases hT':w∈f S <;> simp[P,Q,T,hS',hT'] <;> ring
   rw[sum_congr rfl hpt]
   have hbo: ∑ w∈K,(if w∈P then (cap w:ℤ) else 0)= ∑ w∈P∩K,(cap w:ℤ):=by
    rw[← sum_filter];congr 1;ext w;simp[and_comm]
   have hbp: ∑ w∈K,(if w∈Q then (cap w:ℤ) else 0)= ∑ w∈Q∩K,(cap w:ℤ):=by
    rw[← sum_filter];congr 1;ext w;simp[and_comm]
   simp_rw[sum_add_distrib,sum_sub_distrib]
   rw[show (∑ w∈K,(cap w:ℤ))=8 by exact_mod_cast haw,hbo,hbp]
  rcases hal with h2 | ⟨h3,hd0⟩ | ⟨h4,hcr⟩
  · exfalso
    have hPz:(∑ w∈P∩K,(cap w:ℤ))≤8:=by
     have haw: ∑ w∈K,cap w=8:=by
      simp only[K];rw[sum_insert (by simp[hy,hx,hz]),
       sum_insert (by simp[haa,hv]),sum_pair hab]
      simp[cap,H,hy,hz,haa.symm,hab]
     exact_mod_cast (haw ▸ Finset.sum_le_sum_of_subset (inter_subset_right (s₁:=P) (s₂:=K)))
    have hQz:(0:ℤ)≤ ∑ w∈Q∩K,(cap w:ℤ):=sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hd_le0:(#T:ℤ) - #S≤0:=by
     have h':=(hmg_ge2 S (mem_filter.mp hSU).1 (by omega)).2
     rw[h2] at h';change (#T:ℤ) - #S≤(2:ℤ) - 2 at h';omega
    omega
  · exfalso
    have hsum_P: ∑ w∈P∩K,cap w≤8:=by
     have: ∑ w∈K,cap w=8:=by
      simp only[K];rw[sum_insert (by simp[hy,hx,hz]),
       sum_insert (by simp[haa,hv]),sum_pair hab]
      simp[cap,H,hy,hz,haa.symm,hab]
     exact this ▸ Finset.sum_le_sum_of_subset inter_subset_right
    have hbq:Q∩K=∅:=by
     by_contra hne;rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨w,hw⟩
     have hc:1≤ cap w:=by
      have hwK:=(mem_inter.mp hw).2;simp only[K,mem_insert,mem_singleton] at hwK;rcases hwK with rfl | rfl | rfl | rfl <;> simp[cap,H,hy,hz,haa.symm,hab]
     have hqge:(1:ℤ)≤ ∑ w∈Q∩K,(cap w:ℤ):=by
      have:=hc.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw)
      exact_mod_cast this
     have hPQ_disj_cap:(∑ w∈P∩K,(cap w:ℤ))+ ∑ w∈Q∩K,(cap w:ℤ)≤8:=by
      have hd:Disjoint (P∩K) (Q∩K):=disjoint_left.mpr fun z h1 h2=>
       disjoint_left.mp (disjoint_sdiff_sdiff (x:=S) (y:=T)) (mem_inter.mp h1).1 (mem_inter.mp h2).1
      have hbs:(P∩K)∪(Q∩K)⊆K:=union_subset inter_subset_right inter_subset_right
      have haw: ∑ w∈K,cap w=8:=by
       simp only[K];rw[sum_insert (by simp[hy,hx,hz]),
        sum_insert (by simp[haa,hv]),sum_pair hab]
       simp[cap,H,hy,hx,hz,haa.symm,hab]
      have hba: ∑ w∈P∩K,cap w+ ∑ w∈Q∩K,cap w≤8:=by
       rw[← sum_union hd];exact haw ▸ Finset.sum_le_sum_of_subset hbs
      exact_mod_cast hba
     omega
    have hP_ge7:7≤ ∑ w∈P∩K,cap w:=by
     have hq0: ∑ w∈Q∩K,(cap w:ℤ)=0:=by rw[hbq];simp
     have hbu:(∑ w∈P∩K,(cap w:ℤ))=((∑ w∈P∩K,cap w:ℕ):ℤ):=by push_cast;rfl
     omega
    have hH_sub_P:H⊆P:=fun w hw=>by
     by_contra hn
     have hc:cap w=3:=by simp[cap,hw]
     have: ∑ u∈P∩K,cap u≤8 - 3:=by
      have ht: ∑ u∈K,cap u=8:=by
       simp only[K];rw[sum_insert (by simp[hy,hx,hz]),
        sum_insert (by simp[haa,hv]),sum_pair hab]
       simp[cap,H,hy,hz,haa.symm,hab]
      have hbv:P∩K⊆K.erase w:=fun u hu=>mem_erase.mpr ⟨fun he=>hn (he ▸ (mem_inter.mp hu).1),(mem_inter.mp hu).2⟩;have hs:=Finset.add_sum_erase K cap (hag hw)
      exact (Finset.sum_le_sum_of_subset hbv).trans (by omega)
     omega
    have hPQ_len:(#P:ℤ) - #Q=-((#T:ℤ) - #S):=by
     have h1:=Finset.card_sdiff_add_card_inter S T;have h2:=Finset.card_sdiff_add_card_inter T S;rw[inter_comm T S] at h2;change (#(S\T):ℤ) - #(T\S)=-((#T:ℤ) - #S);omega
    have hbw: ∑ w∈P,w - ∑ w∈Q,w=(-(3:ℤ) - ((#T:ℤ) - #S)) • (2*x):=by
     have h1:=Finset.sum_sdiff (inter_subset_left (s₁:=S) (s₂:=T)) (f:=id);have h2:=Finset.sum_sdiff (inter_subset_right (s₁:=S) (s₂:=T)) (f:=id);rw[Finset.sdiff_inter_self_left] at h1;rw[Finset.sdiff_inter_self_right] at h2;have hsd:=hmg_sum S (mem_filter.mp hSU).1;rw[h3,zsmul_eq_mul] at hsd;rw[zsmul_eq_mul];simp only[Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast] at hsd ⊢;dsimp[id] at h1 h2;linear_combination -hsd+h1 - h2
    have hPA:P⊆A:=sdiff_subset.trans (hSE.trans ho);have hQA:Q⊆A:=sdiff_subset.trans (hTE.trans ho);have hbz:Disjoint Q K:=disjoint_iff_inter_eq_empty.mpr hbq;have hca:=hah Q (sdiff_subset.trans hTE);have hP_no_x:=hah P (sdiff_subset.trans hSE);by_cases hds:(#T:ℤ) - #S=0
    ·
     have h2yz:2*y∈P∨2*z∈P:=by
      by_contra hn;push Not at hn
      have hcc:P∩K⊆H:=fun w hw=>by
       have ⟨hwP,hwK⟩:=mem_inter.mp hw;simp only[K,mem_insert,mem_singleton] at hwK;rcases hwK with rfl | rfl | rfl | rfl
       · exact absurd hwP hn.1
       · simp[H]
       · exact absurd hwP hn.2
       · simp[H]
      have: ∑ w∈P∩K,cap w≤ ∑ w∈H,cap w:=Finset.sum_le_sum_of_subset hcc
      have hHsum: ∑ w∈H,cap w=6:=by simp[H,sum_pair hv,cap]
      omega
     have hcd:∀ (u:ZMod M),u∈({y,z}:Finset (ZMod M))→2*u∈P→4*u∈A→2*u≠4*u→ False:=fun u hu h2u h4u _ => by
      have hce:2*u∈K:=by
       simp only[mem_insert,mem_singleton] at hu;rcases hu with rfl | rfl <;> simp[K]
      have hcf:insert (2*x) (Q∪K)⊆A:=Finset.insert_subset o (union_subset hQA (hac.trans ho))
      let mult:ZMod M→ℕ:=fun w=>
       (if w∈P.erase (2*u) then 1 else 0)+(if w∈K.erase (2*u) then 1 else 0)+
       (if w=4*x then 2 else 0)+(if w=4*u then 1 else 0)
      have hap:∀ W⊆A,∑ w∈A,(if w∈W then 1 else 0)=#W:=fun W hW=>by
       rw[Finset.sum_boole,Nat.cast_id];congr 1;ext w;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hW h
      have haq:∀ W⊆A,∑ w∈A,((if w∈W then 1 else 0:ℕ):ZMod M)*w= ∑ w∈W,w:=fun W hW=>by
       calc _ = ∑ w∈A,if w∈W then w else 0:=sum_congr rfl fun w _ => by split_ifs <;> simp
         _ = ∑ w∈A.filter (·∈W),w:=(sum_filter _ _).symm
         _ = _:=by congr 1;ext w;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hW h
      have hmc: ∑ w∈A,mult w=#(insert (2*x) (Q∪K)):=by
       simp only[mult,sum_add_distrib];rw[hap _ ((erase_subset _ _).trans hPA),hap _ ((erase_subset _ _).trans (hac.trans ho)),
        show ∑ w∈A,(if w=4*x then 2 else 0)=2 by simp[p],
        show ∑ w∈A,(if w=4*u then 1 else 0)=1 by simp[h4u],
        card_insert_of_notMem (s:=Q∪K) (by simp[hca.1,(hah K hac).1]),
        card_union_of_disjoint hbz]
       have h1e:=card_erase_add_one h2u;have h2e:=card_erase_add_one hce;omega
      have hms: ∑ w∈A,(mult w:ZMod M)*w= ∑ w∈insert (2*x) (Q∪K),w:=by
       have hrw: ∑ w∈A,(mult w:ZMod M)*w=
        ∑ w∈P.erase (2*u),w+ ∑ w∈K.erase (2*u),w+2*(4*x)+4*u:=by
        have:∀ w∈A,(mult w:ZMod M)*w=
         ((if w∈P.erase (2*u) then 1 else 0:ℕ):ZMod M)*w+
         ((if w∈K.erase (2*u) then 1 else 0:ℕ):ZMod M)*w+
         (if w=4*x then (2:ZMod M)*w else 0)+(if w=4*u then w else 0):=
         fun w _ => by dsimp[mult];push_cast;split_ifs <;> ring
        rw[sum_congr rfl this];simp only[sum_add_distrib];rw[haq _ ((erase_subset _ _).trans hPA),haq _ ((erase_subset _ _).trans (hac.trans ho))];simp[p,h4u]
       have hse:=Finset.add_sum_erase P id h2u;have hch:=Finset.add_sum_erase K id hce
       rw[hrw,sum_insert (s:=Q∪K) (by simp[hca.1,(hah K hac).1]),sum_union hbz]
       rw[hds,zsmul_eq_mul] at hbw;push_cast at hbw;dsimp[id] at hse hch
       linear_combination hbw+hse+hch
      have hbg:=z2 hA hcf mult hmc hms (4*x) p
      have hge2:2≤ mult (4*x):=by dsimp[mult];rw[if_pos rfl];omega
      have hle1:mult (4*x)≤1:=by rw[hbg];split_ifs <;> omega
      omega
     rcases h2yz with h | h
     · exact hcd y (by simp) h hf hy
     · exact hcd z (by simp) h hk hab
    ·
     have hck:(#T:ℤ) - #S=-1:=by omega
     have hcl:K⊆P:=fun w hw=>by
      by_contra hn
      have hc:1≤ cap w:=by
       simp only[K,mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl | rfl <;> simp[cap,H,hy,hz,haa.symm,hab]
      have ht: ∑ u∈K,cap u=8:=by
       simp only[K];rw[sum_insert (by simp[hy,hx,hz]),
        sum_insert (by simp[haa,hv]),sum_pair hab]
       simp[cap,H,hy,hz,haa.symm,hab]
      have hbv:P∩K⊆K.erase w:=fun u hu=>mem_erase.mpr ⟨fun he=>hn (he ▸ (mem_inter.mp hu).1),(mem_inter.mp hu).2⟩;have hs:=Finset.add_sum_erase K cap hw
      have hPz_le: ∑ u∈P∩K,cap u≤7:=(Finset.sum_le_sum_of_subset hbv).trans (by omega)
      have hbu:(∑ u∈P∩K,(cap u:ℤ))=((∑ u∈P∩K,cap u:ℕ):ℤ):=by push_cast;rfl
      have hq0: ∑ u∈Q∩K,(cap u:ℤ)=0:=by rw[hbq];simp
      omega
     have hcf:Q∪K⊆A:=union_subset hQA (hac.trans ho)
     let P0:=(P.erase (2*y)).erase (2*z)
     let mult:ZMod M→ℕ:=fun w=>
      (if w∈P0 then 1 else 0)+(if w=4*y then 2 else 0)+(if w=4*z then 2 else 0)+(if w=4*x then 1 else 0)
     have hap:∀ W⊆A,∑ w∈A,(if w∈W then 1 else 0)=#W:=fun W hW=>by
      rw[Finset.sum_boole,Nat.cast_id];congr 1;ext w;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hW h
     have haq:∀ W⊆A,∑ w∈A,((if w∈W then 1 else 0:ℕ):ZMod M)*w= ∑ w∈W,w:=fun W hW=>by
      calc _ = ∑ w∈A,if w∈W then w else 0:=sum_congr rfl fun w _ => by split_ifs <;> simp
        _ = ∑ w∈A.filter (·∈W),w:=(sum_filter _ _).symm
        _ = _:=by congr 1;ext w;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hW h
     have hcm:2*y∈P:=hcl (by simp[K])
     have hcn:2*z∈P.erase (2*y):=mem_erase.mpr ⟨hx.symm,hcl (by simp[K])⟩
     have hP0_c:#P0+2=#P:=by
      have h1:=card_erase_add_one hcn;have h2:=card_erase_add_one hcm;have h3:#P0=#((P.erase (2*y)).erase (2*z)):=rfl;omega
     have hmc: ∑ w∈A,mult w=#(Q∪K):=by
      simp only[mult,sum_add_distrib];rw[hap P0 ((erase_subset _ _).trans ((erase_subset _ _).trans hPA)),
       show ∑ w∈A,(if w=4*y then 2 else 0)=2 by simp[hf],
       show ∑ w∈A,(if w=4*z then 2 else 0)=2 by simp[hk],
       show ∑ w∈A,(if w=4*x then 1 else 0)=1 by simp[p],
       card_union_of_disjoint hbz];omega
     have hms: ∑ w∈A,(mult w:ZMod M)*w= ∑ w∈Q∪K,w:=by
      have hrw: ∑ w∈A,(mult w:ZMod M)*w=
       ∑ w∈P0,w+2*(4*y)+2*(4*z)+4*x:=by
       have:∀ w∈A,(mult w:ZMod M)*w=
        ((if w∈P0 then 1 else 0:ℕ):ZMod M)*w+
        (if w=4*y then (2:ZMod M)*w else 0)+(if w=4*z then (2:ZMod M)*w else 0)+
        (if w=4*x then w else 0):=
        fun w _ => by dsimp[mult];push_cast;split_ifs <;> ring
       rw[sum_congr rfl this];simp only[sum_add_distrib];rw[haq P0 ((erase_subset _ _).trans ((erase_subset _ _).trans hPA))];simp[hf,hk,p]
      have hs1:=Finset.add_sum_erase P id hcm;have hs2:=Finset.add_sum_erase (P.erase (2*y)) id hcn
      have hco: ∑ w∈K,w=2*y+4*y+2*z+4*z:=by
       simp only[K];rw[sum_insert (by simp[hy,hx,hz]),
        sum_insert (by simp[haa,hv]),sum_pair hab];ring
      rw[hrw,sum_union hbz,hco];rw[hck,zsmul_eq_mul] at hbw;push_cast at hbw;dsimp[id,P0] at hs1 hs2 ⊢
      linear_combination hbw+hs1+hs2
     have hbg:=z2 hA hcf mult hmc hms (4*y) hf
     have hge2:2≤ mult (4*y):=by dsimp[mult];rw[if_pos rfl];omega
     have hle1:mult (4*y)≤1:=by rw[hbg];split_ifs <;> omega
     omega
  · exact ⟨h4,hcr⟩
 let N12:=U.filter fun S=>(#(f S):ℤ) - #S=-1∨(#(f S):ℤ) - #S=-2
 let N3:=U.filter fun S=>(#(f S):ℤ) - #S=-3
 have hcp: ∑ w∈K,cap w=8:=by
  simp only[K];rw[sum_insert (by simp[hy,hx,hz]),
   sum_insert (by simp[haa,hv]),sum_pair hab]
  simp[cap,H,hy,hz,haa.symm,hab]
 have hcq:∀ S∈U,(-3:ℤ)≤(#(f S):ℤ) - #S∧H⊆S\f S∧
  ((#(f S):ℤ) - #S=-3→ K⊆S\f S):=fun S hSU=>by
  have h4:=(hbk S hSU).1;have hle:=hai S hSU
  set T:=f S;set P:=S\T;set Q:=T\S
  have hbm:(aW T+aW (E\S):ℤ)=8 - (∑ w∈P∩K,(cap w:ℤ))+(∑ w∈Q∩K,(cap w:ℤ)):=by
   have aux:∀ W:Finset (ZMod M),aW W= ∑ w∈K,(if w∈W then 1 else 0)*cap w:=fun W=>by
    dsimp[aW];rw[show W∩K=K.filter (·∈W) by ext w;simp[and_comm],sum_filter]
    exact sum_congr rfl fun w _ => by split_ifs <;> simp
   rw[aux T,aux (E\S)];push_cast;rw[← sum_add_distrib];have hpt:∀ w∈K,(if w∈T then (1:ℤ) else 0)*(cap w:ℤ)+(if w∈E\S then (1:ℤ) else 0)*(cap w:ℤ)=
    (cap w:ℤ) - (if w∈P then (cap w:ℤ) else 0)+(if w∈Q then (cap w:ℤ) else 0):=fun w hw=>by
    have hba:=hbi S (mem_filter.mp hSU).1 w hw;have hq:(if w∈T then (1:ℤ) else 0)+(if w∈E\S then (1:ℤ) else 0)=
     ((if w∈P then 0 else if w∈Q then 2 else 1:ℕ):ℤ):=by exact_mod_cast hba
    have hl:(if w∈T then (1:ℤ) else 0)*(cap w:ℤ)+(if w∈E\S then (1:ℤ) else 0)*(cap w:ℤ)=
     ((if w∈P then 0 else if w∈Q then 2 else 1:ℕ):ℤ)*(cap w:ℤ):=by rw[← add_mul,hq]
    rw[hl];by_cases hS':w∈S <;> by_cases hT':w∈f S <;> simp[P,Q,T,hS',hT'] <;> ring
   have hbo: ∑ w∈K,(if w∈P then (cap w:ℤ) else 0)= ∑ w∈P∩K,(cap w:ℤ):=by
    rw[← sum_filter];congr 1;ext w;simp[and_comm]
   have hbp: ∑ w∈K,(if w∈Q then (cap w:ℤ) else 0)= ∑ w∈Q∩K,(cap w:ℤ):=by
    rw[← sum_filter];congr 1;ext w;simp[and_comm]
   rw[sum_congr rfl hpt];simp_rw[sum_add_distrib,sum_sub_distrib]
   rw[show (∑ w∈K,(cap w:ℤ))=8 by exact_mod_cast hcp,hbo,hbp]
  have hP_le8: ∑ w∈P∩K,cap w≤8:=hcp ▸ Finset.sum_le_sum_of_subset inter_subset_right
  have hbu:(∑ w∈P∩K,(cap w:ℤ))=((∑ w∈P∩K,cap w:ℕ):ℤ):=by push_cast;rfl
  have hQz_nn:(0:ℤ)≤ ∑ w∈Q∩K,(cap w:ℤ):=sum_nonneg fun _ _ => Int.natCast_nonneg _;have hcr:(#T:ℤ) - #S≤-1:=(hbk S hSU).2
  have hcs:(-3:ℤ)≤(#T:ℤ) - #S:=by omega
  have hHP:H⊆P:=fun w hw=>by
   by_contra hn
   have hc:cap w=3:=by simp[cap,hw]
   have hbv:P∩K⊆K.erase w:=fun u hu=>mem_erase.mpr ⟨fun he=>hn (he ▸ (mem_inter.mp hu).1),(mem_inter.mp hu).2⟩;have hs:=Finset.add_sum_erase K cap (hag hw)
   have:=(Finset.sum_le_sum_of_subset hbv).trans (by omega: ∑ u∈K.erase w,cap u≤5)
   omega
  have hKP:(#T:ℤ) - #S=-3→ K⊆P:=fun hd3 w hw=>by
   by_contra hn
   have hc:1≤ cap w:=by
    simp only[K,mem_insert,mem_singleton] at hw;rcases hw with rfl | rfl | rfl | rfl <;> simp[cap,H,hy,hz,haa.symm,hab]
   have hbv:P∩K⊆K.erase w:=fun u hu=>mem_erase.mpr ⟨fun he=>hn (he ▸ (mem_inter.mp hu).1),(mem_inter.mp hu).2⟩;have hs:=Finset.add_sum_erase K cap hw
   have:=(Finset.sum_le_sum_of_subset hbv).trans (by omega: ∑ u∈K.erase w,cap u≤7)
   omega
  exact ⟨hcs,hHP,hKP⟩
 have hcv:U=N12∪N3:=by
  ext S;simp only[N12,N3,mem_union,mem_filter];constructor
  · intro hS;have ⟨_,_⟩:=(hbk S hS);have ⟨hcs,_,_⟩:=hcq S hS;exact (by omega:_∨_).elim (fun h=>Or.inl ⟨hS,h⟩) (fun h=>Or.inr ⟨hS,h⟩)
  · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
 have hcw:Disjoint N12 N3:=disjoint_left.mpr fun S h1 h2=>by
  have:=(mem_filter.mp h1).2;have:=(mem_filter.mp h2).2;omega
 let R12:=N12.image fun S=>(f S\S,S\f S)
 let R3:=N3.image fun S=>(f S\S,S\f S)
 have hcx:∀ S1∈U,∀ S2∈U,
  ((#(f S1):ℤ) - #S1) - ((#(f S2):ℤ) - #S2)≤1→
  ((#(f S2):ℤ) - #S2) - ((#(f S1):ℤ) - #S1)≤1→
  (f S1\S1,S1\f S1)≠(f S2\S2,S2\f S2)→
  ((f S1\S1)∩(S2\f S2)).Nonempty∧((f S2\S2)∩(S1\f S1)).Nonempty:=by
  intro S1 h1 S2 h2 hd12 hd21 hne;have h4_1:=(hbk S1 h1).1;have h4_2:=(hbk S2 h2).1;have hcy:=mem_powerset.mp (mem_filter.mp h1).1;have hcz:=mem_powerset.mp (hf_mem S1 (mem_filter.mp h1).1);have hda:=mem_powerset.mp (mem_filter.mp h2).1;have hdb:=mem_powerset.mp (hf_mem S2 (mem_filter.mp h2).1)
  have hdc:∀ S∈E.powerset,(#(S\f S):ℤ) - #(f S\S)=-((#(f S):ℤ) - #S):=fun S _ => by
   have ha:=Finset.card_sdiff_add_card_inter S (f S);have hb:=Finset.card_sdiff_add_card_inter (f S) S;rw[inter_comm (f S) S] at hb;omega
  have hdd:∀ S∈E.powerset,∑ w∈S\f S,w - ∑ w∈f S\S,w=((mg S:ℤ) - ((#(f S):ℤ) - #S) - 2*mg S) • (2*x):=fun S hS=>by
   have ha:=Finset.sum_sdiff (inter_subset_left (s₁:=S) (s₂:=f S)) (f:=id);have hb:=Finset.sum_sdiff (inter_subset_right (s₁:=S) (s₂:=f S)) (f:=id);rw[Finset.sdiff_inter_self_left] at ha;rw[Finset.sdiff_inter_self_right] at hb;have hsd:=hmg_sum S hS;rw[zsmul_eq_mul] at hsd ⊢;simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at hsd ⊢;dsimp[id] at ha hb;linear_combination -hsd+ha - hb
  have hde:S1\f S1≠ S2\f S2∨f S1\S1≠ f S2\S2:=by
   by_contra h;push Not at h;exact hne (Prod.ext h.2 h.1)
  have hdf:E⊆A\{2*x,4*x}:=by rw[hEeq]
  have hdg:(2:ZMod M)*(2*x)=4*x:=by ring
  exact ⟨z3a hA o (hdg.symm ▸ p) (hdg.symm ▸ hm) (hdg.symm ▸ hdf)
   (sdiff_subset.trans hcy) (sdiff_subset.trans hcz) disjoint_sdiff_sdiff
   (sdiff_subset.trans hda) (sdiff_subset.trans hdb) disjoint_sdiff_sdiff
   (hdc S1 (mem_filter.mp h1).1) (hdd S1 (mem_filter.mp h1).1)
   (hdc S2 (mem_filter.mp h2).1) (hdd S2 (mem_filter.mp h2).1)
   (by omega) (by omega) (hde.elim Or.inl (fun h=>Or.inr (Or.inl h))),
   z3a hA o (hdg.symm ▸ p) (hdg.symm ▸ hm) (hdg.symm ▸ hdf)
    (sdiff_subset.trans hda) (sdiff_subset.trans hdb) disjoint_sdiff_sdiff
    (sdiff_subset.trans hcy) (sdiff_subset.trans hcz) disjoint_sdiff_sdiff
    (hdc S2 (mem_filter.mp h2).1) (hdd S2 (mem_filter.mp h2).1)
    (hdc S1 (mem_filter.mp h1).1) (hdd S1 (mem_filter.mp h1).1)
    (by omega) (by omega) (hde.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr (Or.inl h.symm)))⟩
 have hdh: ∑ S∈N12,((5 - mg S:ℕ):ℚ) / (2:ℚ)^#E≤1 / 8:=by
  rw[← Finset.sum_div,sum_congr rfl fun S hS=>show ((5 - mg S:ℕ):ℚ)=1 by rw[(hbk S (mem_filter.mp hS).1).1];norm_num]
  have hdi:=z3b f N12 1 (by norm_num) R12 (fun S hS=>Finset.mem_image_of_mem _ hS)
   (fun r hr=>by rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have hSE:=mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1;have hTE:=mem_powerset.mp (hf_mem S (mem_filter.mp (mem_filter.mp hS).1).1);exact ⟨sdiff_subset.trans hTE,sdiff_subset.trans hSE,disjoint_sdiff_sdiff⟩)
   ((filter_subset _ _).trans (filter_subset _ _))
  rw[one_mul] at hdi;refine hdi.trans ?_;have hst:=z12 (E:=E) (S:=H) (R:=R12)
   (fun r hr=>by rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have hSE:=mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1;have hTE:=mem_powerset.mp (hf_mem S (mem_filter.mp (mem_filter.mp hS).1).1);exact ⟨sdiff_subset.trans hTE,sdiff_subset.trans hSE,disjoint_sdiff_sdiff⟩)
   (fun r1 h1 r2 h2 hne=>by
    rcases mem_image.mp h1 with ⟨S1,hS1,rfl⟩;rcases mem_image.mp h2 with ⟨S2,hS2,rfl⟩;have ⟨hU1,hd1⟩:=mem_filter.mp hS1;have ⟨hU2,hd2⟩:=mem_filter.mp hS2
    exact hcx S1 hU1 S2 hU2 (by omega) (by omega) hne)
   (fun r hr=>by rcases mem_image.mp hr with ⟨S,hS,rfl⟩;exact disjoint_right.mpr fun w hw=>disjoint_right.mp (disjoint_sdiff_sdiff (x:=f S) (y:=S)) ((hcq S (mem_filter.mp hS).1).2.1 hw))
  have hdk: ∑ g∈R12.image (fun r=>(r.1,r.2\H)),z5 g≤1 / 2:=by
   by_cases hdt:∃ g0∈R12.image (fun r=>(r.1,r.2\H)),g0.1=∅∨g0.2=∅
   · rcases hdt with ⟨g0,hg0,he⟩
     rw[z22 hst.2.2 hg0 he,sum_singleton];rcases mem_image.mp hg0 with ⟨r,hr,rfl⟩;rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have ⟨hU,hd⟩:=mem_filter.mp hS;have hSE:=mem_powerset.mp (mem_filter.mp hU).1;have hTE:=mem_powerset.mp (hf_mem S (mem_filter.mp hU).1)
     have hdc:(#(S\f S):ℤ) - #(f S\S)=-((#(f S):ℤ) - #S):=by
      have ha:=Finset.card_sdiff_add_card_inter S (f S);have hb:=Finset.card_sdiff_add_card_inter (f S) S;rw[inter_comm (f S) S] at hb;omega
     have hHP:=(hcq S hU).2.1;have hc:=card_sdiff_add_card_eq_card hHP
     have hge1:1≤#(f S\S)+#((S\f S)\H):=by
      rcases hd with h1 | h2
      · omega
      ·
       have hle:=hai S hU;rw[(hbk S hU).1,h2] at hle
       have:1≤#((S\f S)\H):=by
        by_contra h0;have:S\f S=H:=(eq_of_subset_of_card_le hHP (by omega)).symm
        have ha2:aW (f S)+aW (E\S)≥2:=by
         have hdm:2*y∉S\f S:=by rw[this];simp[H,hy,hz]
         have hdn:2*z∉S\f S:=by rw[this];simp[H,haa.symm,hab]
         have h1':(if 2*y∈f S then 1 else 0)+(if 2*y∈E\S then 1 else 0)≥1:=by
          have h':=hbi S (mem_filter.mp hU).1 (2*y) (by simp[K]);rw[if_neg hdm] at h';rw[h'];split_ifs <;> omega
         have h2':(if 2*z∈f S then 1 else 0)+(if 2*z∈E\S then 1 else 0)≥1:=by
          have h':=hbi S (mem_filter.mp hU).1 (2*z) (by simp[K]);rw[if_neg hdn] at h';rw[h'];split_ifs <;> omega
         have han:∀ W:Finset (ZMod M),aW W=(if 2*y∈W then 1 else 0)+3*(if 4*y∈W then 1 else 0)+(if 2*z∈W then 1 else 0)+3*(if 4*z∈W then 1 else 0):=fun W=>by
          dsimp[aW];rw[show W∩K=K.filter (·∈W) by ext w;simp[and_comm],sum_filter]
          simp only[K];rw[sum_insert (by simp[hy,hx,hz]),sum_insert (by simp[haa,hv]),sum_pair hab];simp[cap,H,hy,hz,haa.symm,hab];split_ifs <;> omega
         have:=han (f S);have:=han (E\S);omega
        omega
       omega
     exact (z23 hge1).trans (by norm_num)
   · push Not at hdt;exact z1d hst.2.1 (fun g hg=>⟨(hdt g hg).1,(hdt g hg).2⟩) hst.2.2
  have hdo: ∑ r∈R12,z5 r=(1 / 4:ℚ)* ∑ g∈R12.image (fun r=>(r.1,r.2\H)),z5 g:=by
   rw[mul_sum,sum_image hst.1];refine sum_congr rfl fun r hr=>?_;rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have hc:=card_sdiff_add_card_eq_card (hcq S (mem_filter.mp hS).1).2.1;rw[hH_c] at hc;unfold z5;dsimp only
   rw[show #(f S\S)+#(S\f S)=(#(f S\S)+#((S\f S)\H))+2 by omega,pow_add];norm_num
  rw[hdo];linarith
 have hdp: ∑ S∈N3,((5 - mg S:ℕ):ℚ) / (2:ℚ)^#E≤1 / 32:=by
  rw[← Finset.sum_div,sum_congr rfl fun S hS=>show ((5 - mg S:ℕ):ℚ)=1 by rw[(hbk S (mem_filter.mp hS).1).1];norm_num]
  have hdi:=z3b f N3 1 (by norm_num) R3 (fun S hS=>Finset.mem_image_of_mem _ hS)
   (fun r hr=>by rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have hSE:=mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1;have hTE:=mem_powerset.mp (hf_mem S (mem_filter.mp (mem_filter.mp hS).1).1);exact ⟨sdiff_subset.trans hTE,sdiff_subset.trans hSE,disjoint_sdiff_sdiff⟩)
   ((filter_subset _ _).trans (filter_subset _ _))
  rw[one_mul] at hdi;refine hdi.trans ?_;have hst:=z12 (E:=E) (S:=K) (R:=R3)
   (fun r hr=>by rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have hSE:=mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1;have hTE:=mem_powerset.mp (hf_mem S (mem_filter.mp (mem_filter.mp hS).1).1);exact ⟨sdiff_subset.trans hTE,sdiff_subset.trans hSE,disjoint_sdiff_sdiff⟩)
   (fun r1 h1 r2 h2 hne=>by
    rcases mem_image.mp h1 with ⟨S1,hS1,rfl⟩;rcases mem_image.mp h2 with ⟨S2,hS2,rfl⟩;have ⟨hU1,hd1⟩:=mem_filter.mp hS1;have ⟨hU2,hd2⟩:=mem_filter.mp hS2
    exact hcx S1 hU1 S2 hU2 (by omega) (by omega) hne)
   (fun r hr=>by rcases mem_image.mp hr with ⟨S,hS,rfl⟩;exact disjoint_right.mpr fun w hw=>disjoint_right.mp (disjoint_sdiff_sdiff (x:=f S) (y:=S)) ((hcq S (mem_filter.mp hS).1).2.2 (mem_filter.mp hS).2 hw))
  have hdk: ∑ g∈R3.image (fun r=>(r.1,r.2\K)),z5 g≤1 / 2:=by
   by_cases hdt:∃ g0∈R3.image (fun r=>(r.1,r.2\K)),g0.1=∅∨g0.2=∅
   · rcases hdt with ⟨g0,hg0,he⟩
     rw[z22 hst.2.2 hg0 he,sum_singleton];rcases mem_image.mp hg0 with ⟨r,hr,rfl⟩;rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have ⟨hU,hd⟩:=mem_filter.mp hS
     have hdc:(#(S\f S):ℤ) - #(f S\S)=-((#(f S):ℤ) - #S):=by
      have ha:=Finset.card_sdiff_add_card_inter S (f S);have hb:=Finset.card_sdiff_add_card_inter (f S) S;rw[inter_comm (f S) S] at hb;omega
     have hc:=card_sdiff_add_card_eq_card ((hcq S hU).2.2 hd);rw[hae] at hc
     exact (z23 (k:=1) (by dsimp only;omega)).trans (by norm_num)
   · push Not at hdt;exact z1d hst.2.1 (fun g hg=>⟨(hdt g hg).1,(hdt g hg).2⟩) hst.2.2
  have hdo: ∑ r∈R3,z5 r=(1 / 16:ℚ)* ∑ g∈R3.image (fun r=>(r.1,r.2\K)),z5 g:=by
   rw[mul_sum,sum_image hst.1];refine sum_congr rfl fun r hr=>?_;rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have hc:=card_sdiff_add_card_eq_card ((hcq S (mem_filter.mp hS).1).2.2 (mem_filter.mp hS).2);rw[hae] at hc;unfold z5;dsimp only
   rw[show #(f S\S)+#(S\f S)=(#(f S\S)+#((S\f S)\K))+4 by omega,pow_add];norm_num
  rw[hdo];linarith
 rw[hcv,sum_union hcw,add_div];simp_rw[div_eq_mul_inv,sum_mul] at hdh hdp ⊢;linarith
set_option maxHeartbeats 800000 in
lemma z40 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (h0:(0:ZMod M)∉A) (hM:M<2^#A)
 (h6:6≤#(dom A 0))
 (hno4:∀ g∈dom A 0,¬(2*g∈dom A 0∧4*g∈dom A 0∧8*g∈A∧4*g≠ g∧8*g≠ g))
 (hbig:7≤#(dom A 0)∨(#(dom A 0)=6∧#(dom A 0 |>.filter fun x=>2*x∈dom A 0)=3)) :
 False:=by
 have a:=z35 hA hinj h0 h6;have b:6≤#A:=le_trans h6 (Finset.card_filter_le _ _)
 have h2pow_ge:64≤2^#A:=by
  calc 64=2^6:=by decide
    _≤2^#A:=Nat.pow_le_pow_right (by decide) b
 have c:=z36 hA hinj h0 (by omega) (by omega)
 rcases z37 hA hinj h0 h6 hno4 hbig with ⟨g,hgD,h4g_out,hcase⟩;have e:g∈A:=(mem_filter.mp hgD).1
 have j:2*g∈A:=by simpa using (mem_filter.mp hgD).2
 have k:g≠0:=fun h=>h0 (h ▸ e);have l:g≠2*g:=(a g hgD).1.symm
 have n:4*g≠0:=by have:=c g hgD;rwa [show (2:ZMod M)*(2*g)=4*g by ring] at this
 have o:0< addOrderOf g:=by
  refine addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨M,Nat.pos_of_ne_zero (NeZero.ne M),?_⟩);simp[nsmul_eq_mul]
 let E:Finset (ZMod M):=A\{g,2*g}
 have p:E⊆A:=sdiff_subset
 have s:#E+2=#A:=by
  have:=card_sdiff_add_card_eq_card (show ({g,2*g}:Finset (ZMod M))⊆A from fun z hz=>by simp at hz;exact hz.elim (· ▸ e) (· ▸ j))
  rw[Finset.card_pair l] at this;exact this
 rcases z38 (E:=E) hA e (fun z hz=>by
  have ⟨hA',hn⟩:=mem_sdiff.mp hz;exact mem_erase.mpr ⟨fun h=>hn (by simp[h]),hA' ⟩) o
  with ⟨f,mg,hf_mem,hf_inj,hmg_b,hmg_mark,hmg_sum_le⟩
 have t:∀ S∈E.powerset,∑ w∈f S,w= ∑ w∈S,w+((mg S:ℤ)+((#(f S):ℤ) - #S)) • g:=fun S hS=>by
  have hm:=hmg_mark S hS;rw[zsmul_eq_mul];push_cast;linear_combination hm
 have v:∀ S∈E.powerset,mg S≤4→
  2≤ mg S∧(#(f S):ℤ) - #S≤(mg S:ℤ) - 2∧
  (∑ w∈S\f S,w - ∑ w∈f S\S,w=((mg S:ℤ) - ((#(f S):ℤ) - #S) - 2*mg S) • g):=
  fun S hS hx=>z39 hA e j l Subset.rfl (mem_powerset.mp hS)
   (mem_powerset.mp (hf_mem S hS)) (hmg_b S hS).1 hx (hmg_mark S hS)
 have hC1:1<(∑ S∈E.powerset,((5 - mg S:ℕ):ℚ)) / (2:ℚ)^#E:=by
  rw[one_lt_div (by positivity)]
  have hb:4*2^#E=2^#A:=by rw[← s,pow_add];ring
  have hsum_z:(5:ℤ)*(2^#E:ℤ) - (∑ S∈E.powerset,(mg S:ℤ))≤ ∑ S∈E.powerset,((5 - mg S:ℕ):ℤ):=by
   have h1:∀ S∈E.powerset,(5:ℤ) - (mg S:ℤ)≤((5 - mg S:ℕ):ℤ):=fun S _ => by omega
   have h2:=sum_le_sum h1;rw[sum_sub_distrib,sum_const,Finset.card_powerset,nsmul_eq_mul] at h2;push_cast at h2;linarith
  have he: ∑ S∈E.powerset,mg S<4*2^#E:=by
   rw[hb];omega
  have hm_lt:(∑ S∈E.powerset,(mg S:ℤ))<4*(2^#E:ℤ):=by exact_mod_cast he
  exact_mod_cast (by omega:(2^#E:ℤ)< ∑ S∈E.powerset,((5 - mg S:ℕ):ℤ))
 let U:=E.powerset.filter fun S=>
  mg S=2∨(mg S=3∧(#(f S):ℤ) - #S≤0)∨(mg S=4∧(#(f S):ℤ) - #S≤-1)
 have hf:(∑ S∈U,((5 - mg S:ℕ):ℚ)) / (2:ℚ)^#E≤5 / 32:=by
  rcases hcase with ⟨_,hK6⟩ | ⟨_,_,y,z,_,_,_,_,x,_,hgx,hS9_sub,hS9_c⟩
  · let K:=(z2f A 0).erase g |>.erase (2*g)
    have hKE:K⊆E:=fun w hw=>by
     have h1:=(mem_erase.mp hw).1;have h2:=(mem_erase.mp (mem_erase.mp hw).2).1;have hO:=(mem_erase.mp (mem_erase.mp hw).2).2
     have hwA:w∈A:=by rcases mem_image.mp hO with ⟨u,huD,rfl⟩;simpa using (mem_filter.mp huD).2
     exact mem_sdiff.mpr ⟨hwA,by simp[h1,h2]⟩
    have hKO:K⊆z2f A 0:=(erase_subset _ _).trans (erase_subset _ _);exact z3e hA e j l rfl hKE hKO hK6 f mg hf_mem hf_inj
     (fun S hS hm=>⟨(v S hS hm).1,(v S hS hm).2.1⟩) t
  · subst hgx
    have ho:E=A\{2*x,4*x}:=by dsimp[E];congr 2;ring
    exact z3f hA hS9_sub hS9_c ho f mg hf_mem
     (fun S hS hm=>⟨(v S hS hm).1,(v S hS hm).2.1⟩)
     (fun S hS=>by simpa[show (2:ZMod M)*x=2*x from rfl] using t S hS)
 let SB:=E.powerset.filter fun S=>mg S=4∧(#(f S):ℤ) - #S=0
 let SC:=E.powerset.filter fun S=>mg S=3∧(#(f S):ℤ) - #S=1
 let SD:=E.powerset.filter fun S=>mg S=4∧(#(f S):ℤ) - #S=1
 let SF:=E.powerset.filter fun S=>mg S=4∧(#(f S):ℤ) - #S=2
 have ht:(∑ S∈E.powerset,((5 - mg S:ℕ):ℚ)) / (2:ℚ)^#E≤
  (∑ S∈U,((5 - mg S:ℕ):ℚ)) / (2:ℚ)^#E+
  (∑ _S∈SB,(1:ℚ)) / (2:ℚ)^#E+(∑ _S∈SC,(2:ℚ)) / (2:ℚ)^#E+
  (∑ _S∈SD,(1:ℚ)) / (2:ℚ)^#E+(∑ _S∈SF,(1:ℚ)) / (2:ℚ)^#E:=by
  have hu:(0:ℚ)<(2:ℚ)^#E:=by positivity
  simp_rw[← add_div];refine div_le_div_of_nonneg_right ?_ hu.le;have hv:∀ S∈E.powerset,((5 - mg S:ℕ):ℚ)≤
   (if S∈U then ((5 - mg S:ℕ):ℚ) else 0)+
   (if S∈SB then 1 else 0)+(if S∈SC then 2 else 0)+
   (if S∈SD then 1 else 0)+(if S∈SF then 1 else 0):=fun S hS=>by
   by_cases hm5:5≤ mg S
   · have:5 - mg S=0:=by omega
     rw[this];push_cast;positivity
   · have hr:=v S hS (by omega)
     have hge2:=hr.1;have hd_le:=hr.2.1
     have:S∈U∨S∈SB∨S∈SC∨S∈SD∨S∈SF:=by
      by_cases hm2:mg S=2
      · exact Or.inl (mem_filter.mpr ⟨hS,Or.inl hm2⟩)
      · by_cases hm3:mg S=3
        · by_cases hd0:(#(f S):ℤ) - #S≤0
          · exact Or.inl (mem_filter.mpr ⟨hS,Or.inr (Or.inl ⟨hm3,hd0⟩)⟩)
          · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hS,hm3,by omega⟩)))
        · have hx:mg S=4:=by omega
          by_cases hd1:(#(f S):ℤ) - #S≤-1
          · exact Or.inl (mem_filter.mpr ⟨hS,Or.inr (Or.inr ⟨hx,hd1⟩)⟩)
          · have:(#(f S):ℤ) - #S=0∨(#(f S):ℤ) - #S=1∨(#(f S):ℤ) - #S=2:=by omega
            rcases this with h | h | h
            · exact Or.inr (Or.inl (mem_filter.mpr ⟨hS,hx,h⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hS,hx,h⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨hS,hx,h⟩))))
     rcases this with h | h | h | h | h
     · rw[if_pos h];split_ifs <;> linarith
     · rw[if_pos h,(mem_filter.mp h).2.1];norm_num;split_ifs <;> norm_num
     · rw[if_pos h,(mem_filter.mp h).2.1];norm_num;split_ifs <;> norm_num
     · rw[if_pos h,(mem_filter.mp h).2.1];norm_num;split_ifs <;> norm_num
     · rw[if_pos h,(mem_filter.mp h).2.1];norm_num;split_ifs <;> norm_num
  have hy:=sum_le_sum hv;simp only[sum_add_distrib,← sum_filter,Finset.filter_mem_eq_inter] at hy;rw[Finset.inter_eq_right.mpr (filter_subset _ _),
   Finset.inter_eq_right.mpr (filter_subset _ _),
   Finset.inter_eq_right.mpr (filter_subset _ _),
   Finset.inter_eq_right.mpr (filter_subset _ _),
   Finset.inter_eq_right.mpr (filter_subset _ _)] at hy
  exact hy
 let B:=SB.image fun S=>(f S\S,S\f S)
 let C:=SC.image fun S=>(f S\S,S\f S)
 let D:=SD.image fun S=>(f S\S,S\f S)
 let F:=SF.image fun S=>(f S\S,S\f S)
 have haa:∀ (S:Finset (ZMod M)) (m:ℕ) (d:ℤ),S∈E.powerset→ mg S=m→(#(f S):ℤ) - #S=d→ m≤4→
  ((f S\S)⊆E∧(S\f S)⊆E∧Disjoint (f S\S) (S\f S))∧
  ((#(f S\S):ℤ) - #(S\f S)=d)∧
  (∑ w∈f S\S,w - ∑ w∈S\f S,w=((m:ℤ)+d) • g):=fun S m d hS hm hd hx=>by
  have hSE:=mem_powerset.mp hS;have hTE:=mem_powerset.mp (hf_mem S hS);have h1:=Finset.card_sdiff_add_card_inter S (f S);have h2:=Finset.card_sdiff_add_card_inter (f S) S;rw[inter_comm (f S) S] at h2;have h3:=Finset.sum_sdiff (inter_subset_left (s₁:=S) (s₂:=f S)) (f:=id);have h4:=Finset.sum_sdiff (inter_subset_right (s₁:=S) (s₂:=f S)) (f:=id);rw[Finset.sdiff_inter_self_left] at h3;rw[Finset.sdiff_inter_self_right] at h4;have hsd:=t S hS;rw[hm,hd,zsmul_eq_mul] at hsd;rw[zsmul_eq_mul]
  exact ⟨⟨sdiff_subset.trans hTE,sdiff_subset.trans hSE,disjoint_sdiff_sdiff⟩,by omega,
   by push_cast at hsd ⊢;dsimp[id] at h3 h4;linear_combination hsd - h3+h4⟩
 have hae:∀ r∈B,(r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)∧#r.1=#r.2∧ ∑ w∈r.1,w - ∑ w∈r.2,w=4*g:=fun r hr=>by
  rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have ⟨hE',hm,hd⟩:=mem_filter.mp hS
  have hi:=haa S 4 0 hE' hm hd (by omega)
  exact ⟨hi.1,by have:=hi.2.1;dsimp only;omega,by simpa[zsmul_eq_mul] using hi.2.2⟩
 have haf:∀ r∈C,(r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)∧#r.1=#r.2+1∧ ∑ w∈r.1,w - ∑ w∈r.2,w=4*g:=fun r hr=>by
  rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have ⟨hE',hm,hd⟩:=mem_filter.mp hS
  have hi:=haa S 3 1 hE' hm hd (by omega)
  exact ⟨hi.1,by have:=hi.2.1;dsimp only;omega,by simpa[zsmul_eq_mul] using hi.2.2⟩
 have hag:∀ r∈D,(r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)∧#r.1=#r.2+1∧ ∑ w∈r.1,w - ∑ w∈r.2,w=5*g:=fun r hr=>by
  rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have ⟨hE',hm,hd⟩:=mem_filter.mp hS
  have hi:=haa S 4 1 hE' hm hd (by omega)
  exact ⟨hi.1,by have:=hi.2.1;dsimp only;omega,by simpa[zsmul_eq_mul] using hi.2.2⟩
 have hah:∀ r∈F,(r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)∧#r.1=#r.2+2∧ ∑ w∈r.1,w - ∑ w∈r.2,w=6*g:=fun r hr=>by
  rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have ⟨hE',hm,hd⟩:=mem_filter.mp hS
  have hi:=haa S 4 2 hE' hm hd (by omega)
  exact ⟨hi.1,by have:=hi.2.1;dsimp only;omega,by simpa[zsmul_eq_mul] using hi.2.2⟩
 have hCD:Disjoint C D:=disjoint_left.mpr fun r h1 h2=>
  k (by linear_combination (haf r h1).2.2 - (hag r h2).2.2)
 have hCF:Disjoint C F:=disjoint_left.mpr fun r h1 h2=>by
  have:=(haf r h1).2.1;have:=(hah r h2).2.1;omega
 have hDF:Disjoint D F:=disjoint_left.mpr fun r h1 h2=>by
  have:=(hag r h1).2.1;have:=(hah r h2).2.1;omega
 have hal:∀ (r1:SRow (ZMod M)) (m1:ℕ) (d1:ℤ) (r2:SRow (ZMod M)) (m2:ℕ) (d2:ℤ),
  (r1.1⊆E∧r1.2⊆E∧Disjoint r1.1 r1.2)→(r2.1⊆E∧r2.2⊆E∧Disjoint r2.1 r2.2)→
  (#r1.1:ℤ) - #r1.2=d1→ ∑ w∈r1.1,w - ∑ w∈r1.2,w=((m1:ℤ)+d1) • g→
  (#r2.1:ℤ) - #r2.2=d2→ ∑ w∈r2.1,w - ∑ w∈r2.2,w=((m2:ℤ)+d2) • g→
  (m2:ℤ) - m1≤1→(m1:ℤ) - d1 - (m2 - d2)≤1→
  (r1≠ r2∨m1≠ m2∨d1≠ d2)→(r1.1∩r2.2).Nonempty:=fun r1 m1 d1 r2 m2 d2 h1 h2 hl1 hs1 hl2 hs2 hm hk hne=>
  z3a hA e j l Subset.rfl h1.2.1 h1.1 h1.2.2.symm h2.2.1 h2.1 h2.2.2.symm
   (by omega) (by rw[zsmul_eq_mul] at hs1 ⊢;simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at hs1 ⊢;linear_combination -hs1)
   (by omega) (by rw[zsmul_eq_mul] at hs2 ⊢;simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at hs2 ⊢;linear_combination -hs2)
   hm hk (hne.elim (fun h=>by by_contra hc;push Not at hc;exact h (Prod.ext hc.2.1 hc.1)) (fun h=>Or.inr (Or.inr h)))
 have ham:∀ r∈C∪D∪F,∃ m:ℕ,∃ d:ℤ,
  (m=3∧d=1∨m=4∧d=1∨m=4∧d=2)∧
  (r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)∧
  (#r.1:ℤ) - #r.2=d∧ ∑ w∈r.1,w - ∑ w∈r.2,w=((m:ℤ)+d) • g:=fun r hr=>by
  rcases mem_union.mp hr with hCD' | hF'
  · rcases mem_union.mp hCD' with hC' | hD'
    · exact ⟨3,1,Or.inl ⟨rfl,rfl⟩,(haf r hC').1,by have:=(haf r hC').2.1;omega,by simpa[zsmul_eq_mul] using (haf r hC').2.2⟩
    · exact ⟨4,1,Or.inr (Or.inl ⟨rfl,rfl⟩),(hag r hD').1,by have:=(hag r hD').2.1;omega,by simpa[zsmul_eq_mul] using (hag r hD').2.2⟩
  · exact ⟨4,2,Or.inr (Or.inr ⟨rfl,rfl⟩),(hah r hF').1,by have:=(hah r hF').2.1;omega,by simpa[zsmul_eq_mul] using (hah r hF').2.2⟩
 have han:z4 B:=fun r1 h1 r2 h2 hne=>
  ⟨hal r1 4 0 r2 4 0 (hae r1 h1).1 (hae r2 h2).1 (by have:=(hae r1 h1).2.1;omega)
   (by simpa[zsmul_eq_mul] using (hae r1 h1).2.2) (by have:=(hae r2 h2).2.1;omega)
   (by simpa[zsmul_eq_mul] using (hae r2 h2).2.2) (by omega) (by omega) (Or.inl hne),
   hal r2 4 0 r1 4 0 (hae r2 h2).1 (hae r1 h1).1 (by have:=(hae r2 h2).2.1;omega)
    (by simpa[zsmul_eq_mul] using (hae r2 h2).2.2) (by have:=(hae r1 h1).2.1;omega)
    (by simpa[zsmul_eq_mul] using (hae r1 h1).2.2) (by omega) (by omega) (Or.inl hne.symm)⟩
 have hao:z4 (C∪D∪F):=fun r1 h1 r2 h2 hne=>by
  rcases ham r1 h1 with ⟨m1,d1,hp1,hi1,hl1,hs1⟩;rcases ham r2 h2 with ⟨m2,d2,hp2,hi2,hl2,hs2⟩
  exact ⟨hal r1 m1 d1 r2 m2 d2 hi1 hi2 hl1 hs1 hl2 hs2 (by rcases hp1 with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rcases hp2 with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega)
   (by rcases hp1 with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rcases hp2 with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega) (Or.inl hne),
   hal r2 m2 d2 r1 m1 d1 hi2 hi1 hl2 hs2 hl1 hs1 (by rcases hp1 with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rcases hp2 with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega)
    (by rcases hp1 with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rcases hp2 with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega) (Or.inl hne.symm)⟩
 have hfB:=z3b f SB 1 (by norm_num) B (fun S hS=>Finset.mem_image_of_mem _ hS) (fun r hr=>(hae r hr).1) (filter_subset _ _)
 have hfC:=z3b f SC 2 (by norm_num) C (fun S hS=>Finset.mem_image_of_mem _ hS) (fun r hr=>(haf r hr).1) (filter_subset _ _)
 have hfD:=z3b f SD 1 (by norm_num) D (fun S hS=>Finset.mem_image_of_mem _ hS) (fun r hr=>(hag r hr).1) (filter_subset _ _)
 have hfF:=z3b f SF 1 (by norm_num) F (fun S hS=>Finset.mem_image_of_mem _ hS) (fun r hr=>(hah r hr).1) (filter_subset _ _)
 have hat:∀ r∈B,1≤#r.1:=fun r hr=>by
  by_contra h0';have h10:#r.1=0:=by omega
  have h20:#r.2=0:=by have:=(hae r hr).2.1;omega
  have hd:=(hae r hr).2.2;rw[card_eq_zero.mp h10,card_eq_zero.mp h20,sum_empty,sub_self] at hd;exact n hd.symm
 by_cases hB1:∃ r0∈B,#r0.1=1
 ·
  have hB_lt:=z29 (Nat.pos_of_ne_zero (NeZero.ne M)) p hA hinj (fun r hr=>(hae r hr).1) han
   (fun r hr=>(hae r hr).2.2) (fun r hr=>⟨(hae r hr).2.1,hat r hr⟩)
  rcases hB1 with ⟨r0,hr0B,hq1⟩
  have hp1:#r0.2=1:=by have:=(hae r0 hr0B).2.1;omega
  rcases card_eq_one.mp hp1 with ⟨i,hi⟩
  let R:=C∪D∪F
  have hax:∀ r∈R,i∈r.1:=fun r hr=>by
   rcases ham r hr with ⟨m,d,hp,hi',hl,hs⟩
   have hay:m≠4∨d≠0:=by rcases hp with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
   rcases hal r m d r0 4 0 hi' (hae r0 hr0B).1 hl hs (by have:=(hae r0 hr0B).2.1;omega)
    (by simpa[zsmul_eq_mul] using (hae r0 hr0B).2.2)
    (by rcases hp with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega)
    (by rcases hp with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega)
    (Or.inr hay) with ⟨w,hw⟩
   have ⟨w1,w2⟩:=mem_inter.mp hw;rw[hi,mem_singleton] at w2;exact w2 ▸ w1
  have hst:=z10 (E:=E) (S:={i}) (R:=R)
   (fun r hr=>(ham r hr).choose_spec.choose_spec.2.1) hao
   (fun r hr=>Finset.disjoint_singleton_right.mpr (disjoint_left.mp (ham r hr).choose_spec.choose_spec.2.1.2.2 (hax r hr)))
  let wt:SRow (ZMod M)→ℚ:=fun r=>if r∈C then 2 else 1
  have hba:2* ∑ r∈C,z5 r+ ∑ r∈D,z5 r+ ∑ r∈F,z5 r≤1 / 2:=by
   have hperm:=z25 hst.2.1 hst.2.2
   have hbb:2* ∑ r∈C,z5 r+ ∑ r∈D,z5 r+ ∑ r∈F,z5 r= ∑ r∈R,wt r*z5 r:=by
    dsimp only[R];rw[sum_union (Finset.disjoint_union_left.mpr ⟨hCF,hDF⟩),sum_union hCD,mul_sum];congr 1;congr 1
    · exact sum_congr rfl fun r hr=>by dsimp[wt];rw[if_pos hr]
    · exact sum_congr rfl fun r hr=>by dsimp[wt];rw[if_neg (disjoint_right.mp hCD hr),one_mul]
    · exact sum_congr rfl fun r hr=>by dsimp[wt];rw[if_neg (disjoint_right.mp hCF hr),one_mul]
   rw[hbb]
   have hpt:∀ r∈R,wt r*z5 r≤(1 / 2:ℚ)*z6 (r.1\{i},r.2):=fun r hr=>by
    have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hax r hr));rw[card_singleton] at hc
    have hm:z5 r=(1 / 2:ℚ)*z5 (r.1\{i},r.2):=by
     unfold z5;dsimp only;rw[show #r.1+#r.2=(#(r.1\{i})+#r.2)+1 by omega,pow_succ];ring
    rw[hm,z9]
    have hrc:0≤ z6 (r.1\{i},r.2):=by dsimp[z6];positivity
    rcases mem_union.mp hr with hCD' | hF'
    · rcases mem_union.mp hCD' with hC' | hD'
      · have hbd:1≤#r.2:=by
         by_contra h0';have hp0:#r.2=0:=by omega
         have hq1':#r.1=1:=by have:=(haf r hC').2.1;omega
         rcases card_eq_one.mp hq1' with ⟨q,hq⟩;have hd:=(haf r hC').2.2;rw[hq,card_eq_zero.mp hp0,sum_singleton,sum_empty,sub_zero] at hd
         exact h4g_out (hd ▸ p ((haf r hC').1.1 (hq ▸ by simp)))
        have hbr:z8 #(r.1\{i}) #r.2≤1 / 2:=by
         rw[show #(r.1\{i})=#r.2 by have:=(haf r hC').2.1;omega];exact z2c hbd
        dsimp[wt];rw[if_pos hC'];nlinarith
      · have hbr:z8 #(r.1\{i}) #r.2≤1:=zc _ _;dsimp[wt];rw[if_neg (disjoint_right.mp hCD hD')];nlinarith
    · have hbr:z8 #(r.1\{i}) #r.2≤1:=zc _ _;dsimp[wt];rw[if_neg (disjoint_right.mp hCF hF')];nlinarith
   calc _≤ ∑ r∈R,(1 / 2:ℚ)*z6 (r.1\{i},r.2):=sum_le_sum hpt
     _ = (1 / 2:ℚ)* ∑ r∈R,z6 (r.1\{i},r.2):=(mul_sum _ _ _).symm
     _ = (1 / 2:ℚ)* ∑ h∈R.image (fun r=>(r.1\{i},r.2)),z6 h:=by rw[sum_image hst.1]
     _≤1 / 2:=by linarith
  linarith
 ·
  push Not at hB1
  have hbh:=z2a (Nat.pos_of_ne_zero (NeZero.ne M)) p hA hinj (fun r hr=>(hae r hr).1) han
   (fun r hr=>(hae r hr).2.2) (fun r hr=>⟨(hae r hr).2.1,by have:=hat r hr;have:=hB1 r hr;omega⟩)
  have hba:=z3c p hA hinj k h4g_out hCD hCF hDF
   (fun r hr=>(ham r hr).choose_spec.choose_spec.2.1) hao
   (fun r hr=>(haf r hr).2) (fun r hr=>(hag r hr).2) (fun r hr=>(hah r hr).2)
  have htot:(∑ _S∈SB,(1:ℚ)) / (2:ℚ)^#E+(∑ _S∈SC,(2:ℚ)) / (2:ℚ)^#E+
   (∑ _S∈SD,(1:ℚ)) / (2:ℚ)^#E+(∑ _S∈SF,(1:ℚ)) / (2:ℚ)^#E≤
   ∑ r∈B,z5 r+(2* ∑ r∈C,z5 r+ ∑ r∈D,z5 r+ ∑ r∈F,z5 r):=by
   have hfB':(∑ _S∈SB,(1:ℚ)) / (2:ℚ)^#E≤ ∑ r∈B,z5 r:=by
    simpa[← Finset.sum_div,sum_const,nsmul_eq_mul,one_mul] using hfB
   have hfC':(∑ _S∈SC,(2:ℚ)) / (2:ℚ)^#E≤2* ∑ r∈C,z5 r:=by
    simpa[← Finset.sum_div,sum_const,nsmul_eq_mul,mul_comm] using hfC
   have hfD':(∑ _S∈SD,(1:ℚ)) / (2:ℚ)^#E≤ ∑ r∈D,z5 r:=by
    simpa[← Finset.sum_div,sum_const,nsmul_eq_mul,one_mul] using hfD
   have hfF':(∑ _S∈SF,(1:ℚ)) / (2:ℚ)^#E≤ ∑ r∈F,z5 r:=by
    simpa[← Finset.sum_div,sum_const,nsmul_eq_mul,one_mul] using hfF
   linarith [hfB',hfC',hfD',hfF']
  linarith [hC1,ht,hf,htot,hbh,hba]
theorem center_lemma {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A)
 (hno4:∀ c:ZMod M,∀ x∈dom A c,¬(2*x - c∈dom A c∧4*x - 3*c∈dom A c∧8*x - 7*c∈A∧4*x - 3*c≠ x∧8*x - 7*c≠ x))
 (c:ZMod M) :
 #(dom A c)≤6∧(#(dom A c)=6→#((dom A c).filter fun x=>2*x - c∈dom A c)≤2):=by
 by_cases h6:6≤#(dom A c)
 · let B:=A.image (·+(-c))
   have hB:IsValidMod B:=z32 (-c) hA;have d:Set.InjOn (fun x:ZMod M=>2*x) B:=z33 (-c) hinj;have e:#B=#A:=card_image_of_injective A (add_left_injective (-c))
   have f:dom B 0=(dom A c).image (·+(-c)):=by
    have h:=z31 A c (-c);rwa [add_neg_cancel] at h
   have j:#(dom B 0)=#(dom A c):=by rw[f,card_image_of_injective _ (add_left_injective (-c))]
   have k:(0:ZMod M)∉B:=z34 hB d (by omega)
   have l:∀ g∈dom B 0,¬(2*g∈dom B 0∧4*g∈dom B 0∧8*g∈B∧4*g≠ g∧8*g≠ g):=fun g hg ⟨h2,h4,h8,hne4,hne8⟩=>by
    rw[f] at hg h2 h4;rcases mem_image.mp hg with ⟨x,hxD,rfl⟩
    have m:2*x - c∈dom A c:=by
     rcases mem_image.mp h2 with ⟨y,hyD,he⟩
     have:y=2*x - c:=by linear_combination he
     rwa [← this]
    have n:4*x - 3*c∈dom A c:=by
     rcases mem_image.mp h4 with ⟨y,hyD,he⟩
     have:y=4*x - 3*c:=by linear_combination he
     rwa [← this]
    have o:8*x - 7*c∈A:=by
     rcases mem_image.mp h8 with ⟨y,hyA,he⟩
     have:y=8*x - 7*c:=by linear_combination he
     rwa [← this]
    exact hno4 c x hxD ⟨m,n,o,fun he=>hne4 (by linear_combination he),fun he=>hne8 (by linear_combination he)⟩
   have p:#(dom A c)≤6:=by
    by_contra hgt
    exact z40 hB d k (e.symm ▸ hM) (by omega) l (Or.inl (by omega))
   refine ⟨p,fun he6=>?_⟩
   have hp_eq:#((dom B 0).filter fun x=>2*x∈dom B 0)=#((dom A c).filter fun x=>2*x - c∈dom A c):=by
    refine Finset.card_bij (fun y _ => y+c)
     (fun y hy=>by
      have ⟨hyD,h2yD⟩:=mem_filter.mp hy;rw[f] at hyD h2yD;rcases mem_image.mp hyD with ⟨x,hxD,rfl⟩
      refine mem_filter.mpr ⟨by simpa using hxD,?_⟩;rcases mem_image.mp h2yD with ⟨z,hzD,he⟩
      have:z=2*x - c:=by linear_combination he
      simpa[← this] using hzD)
     (fun a _ b _ h=>by linear_combination h)
     (fun x hx=>by
      have ⟨hxD,h2xD⟩:=mem_filter.mp hx
      refine ⟨x+(-c),mem_filter.mpr ⟨by rw[f];exact Finset.mem_image_of_mem _ hxD,
       by rw[f];exact mem_image.mpr ⟨2*x - c,h2xD,by ring⟩⟩,by ring⟩)
   have hp_le3:#((dom B 0).filter fun x=>2*x∈dom B 0)≤3:=by
    let Fst:=(dom B 0).filter fun x=>2*x∈dom B 0
    let Lst:=Fst.image (fun x=>2*x)
    have q:Disjoint Fst Lst:=disjoint_left.mpr fun u h1 h2=>by
     rcases mem_image.mp h2 with ⟨w,hwF,rfl⟩;have r:=(mem_filter.mp hwF).1;have s:=(mem_filter.mp hwF).2
     have t:4*w∈dom B 0:=by have:=(mem_filter.mp h1).2;rwa [show 4*w=2*(2*w) by ring]
     have v:8*w∈B:=by have:=(mem_filter.mp t).2;simpa[show (2:ZMod M)*(4*w) - 0=8*w by ring] using this
     have hc:=z35 hB d k (by omega)
     exact l w r ⟨s,t,v,(hc w r).2.1 s,(hc w r).2.2 s t⟩
    have hLc:#Lst=#Fst:=card_image_of_injOn fun a ha b hb he=>
     d (mem_filter.mp (mem_filter.mp ha).1).1 (mem_filter.mp (mem_filter.mp hb).1).1 he
    have hun:#(Fst∪Lst)≤#(dom B 0):=card_le_card (union_subset (filter_subset _ _)
     fun u hu=>by rcases mem_image.mp hu with ⟨w,hw,rfl⟩;exact (mem_filter.mp hw).2)
    rw[card_union_of_disjoint q,hLc,j,he6] at hun;have hFst_eq:#Fst=#((dom B 0).filter fun x=>2*x∈dom B 0):=rfl;omega
   by_contra hgt2
   have hp3:#((dom B 0).filter fun x=>2*x∈dom B 0)=3:=by omega
   exact z40 hB d k (e.symm ▸ hM) (by omega) l (Or.inr ⟨by omega,hp3⟩)
 · exact ⟨by omega,fun h=>by omega⟩
end CD_SEC

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H1_R1.H1 :=
by
  intro hss M _ A hA hinj hM hno4 _ c
  haveI : Fact (∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→let rm (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(2:ℚ)^(#r.1+#r.2);let rc (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(Nat.choose (#r.1+#r.2) #r.1:ℚ);((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→∑ r∈F,rc r≤1)∧(∀ M⊆F,(∀ r∈F,2≤#r.1∧3≤#r.2)→∀ d:ZMod N,(∀ r∈M,#r.1=2∧#r.2=3∧∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3))∨∃ e:ZMod N,∀ r∈F,r∉M→#r.1=2→#r.2=3→∑ x∈r.1,x-∑ x∈r.2,x=e)→(1+(if ∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3) then (1/9:ℚ) else 2/27))*∑ r∈M,rc r+∑ r∈F\M,rc r≤1)∧∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→∑ r∈F,rm r<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→∑ r∈F,rm r≤67/256)) := ⟨hss⟩
  have hno4' : ∀ c : ZMod M, ∀ x ∈ dom A c, ¬(2 * x - c ∈ dom A c ∧ 4 * x - 3 * c ∈ dom A c ∧ 8 * x - 7 * c ∈ A ∧ 4 * x - 3 * c ≠ x ∧ 8 * x - 7 * c ≠ x) :=
    fun c x hx ⟨h2, h4, h8, hne4, hne8⟩ => by
    have h2A : 2 * x - c ∈ A := (Finset.mem_filter.mp h2).1
    have h4A : 4 * x - 3 * c ∈ A := (Finset.mem_filter.mp h4).1
    rcases hno4 c x (Finset.mem_filter.mp hx).1 h2A h4A h8 with h | h
    · exact hne4 h
    · exact hne8 h
  exact center_lemma hA hinj hM hno4' c
