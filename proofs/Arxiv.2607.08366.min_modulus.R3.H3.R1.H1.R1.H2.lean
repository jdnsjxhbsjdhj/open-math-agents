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
lemma binomRatio_le_one (p q:ℕ):z8 p q≤1:=by
 simp only[z8]
 rw[div_le_one (by positivity)]
 have h:Nat.choose (p+q) p≤2^(p+q):=by
  have:=Nat.sum_range_choose (p+q)
  calc Nat.choose (p+q) p
      ≤ ∑ k∈Finset.range (p+q+1),Nat.choose (p+q) k:=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    _ = 2^(p+q):=this
 exact_mod_cast h
lemma zc {p q:ℕ} (hp:1≤ p) (hq:1≤ q) :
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
lemma binomRatio_le_five_sixteenths {p q:ℕ} (hp:2≤ p) (hq:2≤ q) (hsum:5≤ p+q) :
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
lemma zd {α:Type*} [DecidableEq α] {E:Finset α} {R:Finset (SRow α)}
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
lemma ze {α:Type*} [DecidableEq α] {E S:Finset α} {R:Finset (SRow α)}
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
lemma zf {α:Type*} [DecidableEq α] {E:Finset α} {R:Finset (SRow α)}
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
lemma z10 {α:Type*} [DecidableEq α] {E S:Finset α} {R:Finset (SRow α)}
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z4 R) (hno:∀ r∈R,Disjoint r.1 S) :
 Set.InjOn (fun r:SRow α=>(r.1,r.2\S)) R∧
 (∀ s∈R.image (fun r=>(r.1,r.2\S)),s.1⊆E\S∧s.2⊆E\S∧Disjoint s.1 s.2)∧
 z4 (R.image (fun r=>(r.1,r.2\S))):=by
 have ⟨hsub_f,hcr_f,_⟩:=zf hsub hcr
 have a:∀ s∈R.image Prod.swap,Disjoint s.2 S:=fun s hs=>by
  rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact hno r hr
 have ⟨hinj_f,hsub_s,hcr_s⟩:=ze hsub_f hcr_f a;refine ⟨?_,?_,?_⟩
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
def z11 {N:ℕ} (_A E:Finset (ZMod N)) (g:ℤ) (δ:ZMod N)
 (R:Finset (SRow (ZMod N))):Prop:=
 ∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2∧
  (r.1.Nonempty∨r.2.Nonempty)∧
  (#r.1:ℤ) - (#r.2:ℤ)=g∧
  ∑ x∈r.1,x - ∑ x∈r.2,x=δ
lemma z12 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 {g:ℤ} {δ:ZMod N} {R:Finset (SRow (ZMod N))} (hR:z11 A E g δ R) :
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
 (_hδ:δ≠0) {R:Finset (SRow (ZMod N))} (hR:z11 A E 0 δ R) :
 ∀ r∈R,1≤#r.1∧1≤#r.2:=by
 intro r hr;have ⟨_,_,_,hne,hg,hd⟩:=hR r hr
 have heq:#r.1=#r.2:=by omega
 rcases hne with h1 | h2
 · have:=card_pos.mpr h1;omega
 · have:=card_pos.mpr h2;omega
lemma z13 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 {g:ℤ} {δ:ZMod N} {R:Finset (SRow (ZMod N))} (hR:z11 A E g δ R) :
 Set.InjOn Prod.fst (R:Set (SRow (ZMod N)))∧Set.InjOn Prod.snd (R:Set (SRow (ZMod N))):=by
 have a:=z12 hEA hA hR;refine ⟨?_,?_⟩
 · intro r hr r' hr' heq
   by_contra hne
   have ⟨⟨x,hx⟩,_⟩:=a r hr r' hr' hne;rw[mem_inter] at hx;exact disjoint_left.mp (hR r' hr').2.2.1 (heq ▸ hx.1) hx.2
 · intro r hr r' hr' heq
   by_contra hne
   have ⟨⟨x,hx⟩,_⟩:=a r hr r' hr' hne;rw[mem_inter] at hx;exact disjoint_left.mp (hR r hr).2.2.1 hx.1 (heq ▸ hx.2)
lemma rank1_card_le_one {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {δ:ZMod N}
 {R:Finset (SRow (ZMod N))} (hR:z11 A E 0 δ R)
 (h1:∀ r∈R,#r.1=1∧#r.2=1):#R≤1:=by
 rw[card_le_one];intro r hr r' hr';rcases card_eq_one.mp (h1 r hr).1 with ⟨a,ha⟩;rcases card_eq_one.mp (h1 r hr).2 with ⟨b,hb⟩;rcases card_eq_one.mp (h1 r' hr').1 with ⟨c,hc⟩;rcases card_eq_one.mp (h1 r' hr').2 with ⟨d,hd⟩
 have e:a+d=c+b:=by
  have f:=(hR r hr).2.2.2.2.2;rw[ha,hb,sum_singleton,sum_singleton] at f;have g:=(hR r' hr').2.2.2.2.2;rw[hc,hd,sum_singleton,sum_singleton] at g
  linear_combination f - g
 have h:a∈A:=hEA ((hR r hr).1 (ha ▸ Finset.mem_singleton_self a));have j:b∈A:=hEA ((hR r hr).2.1 (hb ▸ Finset.mem_singleton_self b));have k:c∈A:=hEA ((hR r' hr').1 (hc ▸ Finset.mem_singleton_self c));have l:d∈A:=hEA ((hR r' hr').2.1 (hd ▸ Finset.mem_singleton_self d));rcases z3 hA hinj h l k j e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · exact Prod.ext (ha.trans hc.symm) (hb.trans hd.symm)
 · exfalso;exact disjoint_left.mp (hR r hr).2.2.1 (ha ▸ Finset.mem_singleton_self a) (hb ▸ Finset.mem_singleton_self a)
lemma z14 {N:ℕ} {A:Finset (ZMod N)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {a b c d:ZMod N} (ha:a∈A) (hb:b∈A) (hc:c∈A) (hd:d∈A)
 (hne:a≠ b) (heq:a - b=c - d):a=c∧b=d:=by
 have e:a+d=c+b:=by linear_combination heq
 rcases z3 hA hinj ha hd hc hb e with h | ⟨rfl,_⟩
 · exact ⟨h.1,h.2.symm⟩
 · exact absurd rfl hne
lemma rank2_card_le_three {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {δ:ZMod N}
 {R:Finset (SRow (ZMod N))} (hR:z11 A E 0 δ R)
 (h2:∀ r∈R,#r.1=2∧#r.2=2):#R≤3:=by
 classical
 have f:=z12 hEA hA hR;have g:=(z13 hEA hA hR).1;have h2eq:∀ {a b c d:ZMod N},a∈A→ b∈A→ c∈A→ d∈A→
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
lemma z15 {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hne:∀ r∈F,r.1.Nonempty∧r.2.Nonempty)
 (hcross:z4 F) :
 ∑ r∈F,z5 r≤1 / 2:=
 zd hsub hcross (by norm_num) fun r hr=>
  zc (card_pos.mpr (hne r hr).1) (card_pos.mpr (hne r hr).2)
lemma z16 {N:ℕ} (hN:0< N) (x:ZMod N) (hx:2*x=0) :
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
lemma z17 {N:ℕ} (hN:0< N) {A:Finset (ZMod N)} (hA:IsValidMod A)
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
  z16 hN _ (by linear_combination a.2.2.2 - b.2.2.2)
 have f:(p1.1 - p1.2) - (p3.1 - p3.2)=0∨
  (N % 2=0∧(p1.1 - p1.2) - (p3.1 - p3.2)=((N / 2:ℕ):ZMod N)):=
  z16 hN _ (by linear_combination a.2.2.2 - c.2.2.2)
 rcases e with h | ⟨_,h2⟩
 · have ⟨ha,hb⟩:=z14 hA hinj a.1 a.2.1 b.1 b.2.1 a.2.2.1 (sub_eq_zero.mp h);exact h12 (Prod.ext ha hb)
 · rcases f with h | ⟨_,h3' ⟩
   · have ⟨ha,hb⟩:=z14 hA hinj a.1 a.2.1 c.1 c.2.1 a.2.2.1 (sub_eq_zero.mp h);exact h13 (Prod.ext ha hb)
   · have g:p2.1 - p2.2=p3.1 - p3.2:=by linear_combination h3' - h2
     have ⟨ha,hb⟩:=z14 hA hinj b.1 b.2.1 c.1 c.2.1 b.2.2.1 g;exact h23 (Prod.ext ha hb)
lemma z18 {α:Type*} [DecidableEq α] {F:Finset (SRow α)}
 (hcross:z4 F) {r0:SRow α} (hr0:r0∈F) (he:r0.1=∅∨r0.2=∅) :
 F={r0}:=by
 ext r;constructor
 · intro hr;by_contra hne
   rw[mem_singleton] at hne;have ⟨hc1,hc2⟩:=hcross r0 hr0 r hr (Ne.symm hne);rcases he with h | h
   · rw[h,Finset.empty_inter] at hc1;exact Finset.not_nonempty_empty hc1
   · rw[h,Finset.inter_empty] at hc2;exact Finset.not_nonempty_empty hc2
 · intro hr;rw[mem_singleton.mp hr];exact hr0
lemma z19 {α:Type*} {r:SRow α} {k:ℕ} (hk:k≤#r.1+#r.2) :
 z5 r≤1 / (2:ℚ)^k:=by
 unfold z5
 have a:(2:ℚ)^k≤(2:ℚ)^(#r.1+#r.2):=by
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
 exact one_div_le_one_div_of_le (by positivity:(0:ℚ)<(2:ℚ)^k) a
def dom {M:ℕ} (A:Finset (ZMod M)) (c:ZMod M):Finset (ZMod M):=
 A.filter fun x=>2*x - c∈A
def z1a {M:ℕ} (A:Finset (ZMod M)) (c:ZMod M):Finset (ZMod M):=
 (dom A c).image fun x=>2*x - c
lemma z1b {M:ℕ} {A:Finset (ZMod M)} (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (c:ZMod M):#(z1a A c)=#(dom A c):=by
 refine card_image_of_injOn fun x hx y hy he=>?_;have a:x∈A:=(mem_filter.mp hx).1;have b:y∈A:=(mem_filter.mp hy).1
 exact hinj a b (by linear_combination he)
lemma z1c {M:ℕ} (A:Finset (ZMod M)) (c v:ZMod M) :
 dom (A.image (·+v)) (c+v)=(dom A c).image (·+v):=by
 ext y;simp only[dom,mem_filter,mem_image];constructor
 · rintro ⟨⟨x,hxA,rfl⟩,⟨z,hzA,hze⟩⟩;refine ⟨x,⟨hxA,?_⟩,rfl⟩
   have:z=2*x - c:=by linear_combination hze
   rwa [← this]
 · rintro ⟨x,⟨hxA,hx2⟩,rfl⟩
   exact ⟨⟨x,hxA,rfl⟩,2*x - c,hx2,by ring⟩
lemma z1d {M:ℕ} {A:Finset (ZMod M)} (v:ZMod M) (hA:IsValidMod A) :
 IsValidMod (A.image (·+v)):=by
 simpa[add_comm] using z0 1 v hA
lemma z1e {M:ℕ} {A:Finset (ZMod M)} (v:ZMod M)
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
lemma z1f {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c:ZMod M} (h2:2≤#(dom A c)) :
 c∉A:=by
 intro b
 have hcD:c∈dom A c:=mem_filter.mpr ⟨b,by simpa[two_mul] using b⟩
 rcases exists_mem_ne (by omega:1<#(dom A c)) c with ⟨x,hxD,hxc⟩;have ⟨hxA,hx2⟩:=mem_filter.mp hxD
 have a:x+x=c+(2*x - c):=by ring
 rcases z3 hA hinj hxA hxA b hx2 a with ⟨h1,_⟩ | ⟨h1,_⟩
 · exact hxc h1
 · exact hxc (by linear_combination -h1:x=c)
lemma z20 {M:ℕ} (hM:0< M) {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c d:ZMod M} (hne:c≠ d) :
 #(z1a A c∩z1a A d)≤2:=by
 let xc:ZMod M→ ZMod M:=fun y=>
  if h:∃ x∈dom A c,2*x - c=y then Classical.choose h else 0
 let xd:ZMod M→ ZMod M:=fun y=>
  if h:∃ x∈dom A d,2*x - d=y then Classical.choose h else 0
 have a:∀ y∈z1a A c∩z1a A d,xc y∈A∧2*xc y - c=y:=fun y hy=>by
  have h:∃ x∈dom A c,2*x - c=y:=mem_image.mp (mem_inter.mp hy).1;dsimp[xc];rw[dif_pos h];exact ⟨(mem_filter.mp (Classical.choose_spec h).1).1,(Classical.choose_spec h).2⟩
 have b:∀ y∈z1a A c∩z1a A d,xd y∈A∧2*xd y - d=y:=fun y hy=>by
  have h:∃ x∈dom A d,2*x - d=y:=mem_image.mp (mem_inter.mp hy).2;dsimp[xd];rw[dif_pos h];exact ⟨(mem_filter.mp (Classical.choose_spec h).1).1,(Classical.choose_spec h).2⟩
 let P:=(z1a A c∩z1a A d).image fun y=>(xc y,xd y)
 have e:Set.InjOn (fun y=>(xc y,xd y)) ((z1a A c∩z1a A d:Finset (ZMod M)):Set (ZMod M)):=fun y1 hy1 y2 hy2 he=>by
  have h1:=(a y1 (Finset.mem_coe.mp hy1)).2;have h2:=(a y2 (Finset.mem_coe.mp hy2)).2;have f:xc y1=xc y2:=congrArg Prod.fst he;rw[← h1,← h2,f]
 rw[← card_image_of_injOn e]
 refine z17 hM hA hinj (c - d) P fun p hp=>by
  rcases mem_image.mp hp with ⟨y,hy,rfl⟩;have hc:=a y hy;have hd:=b y hy
  exact ⟨hc.1,hd.1,fun he=>hne (by linear_combination -hc.2+hd.2+2*he),
   by linear_combination hc.2 - hd.2⟩
def z21 (n t i j k r:ℕ):ℕ:=
 let a:=if n== 10 && t== 4 then j+k else min (min (i+k) (j+k)) ((i+j+k) / 2)
 (i+j+k+r)+2*a
def z22 (n t s:ℕ):Bool:=
 let L:=n / 2
 let uOnly:=6 - s
 let vOnly:=t - s
 let rest:=n - (6+t - s)
 let N:=1 <<< n
 let (b,p):=(List.range (uOnly+1)).foldl (fun acc i=>
  (List.range (vOnly+1)).foldl (fun acc j=>
   (List.range (s+1)).foldl (fun acc k=>
    (List.range (rest+1)).foldl (fun (bb,pp) r=>
     let w:=Nat.choose uOnly i*Nat.choose vOnly j*Nat.choose s k*Nat.choose rest r
     let w1:=z21 n t i j k r
     let i2:=uOnly - i;let j2:=vOnly - j;let k2:=s - k;let r2:=rest - r
     let w2:=z21 n t i2 j2 k2 r2
     let bb':=if w1 >= L && w2 >= L then bb+w else bb
     let ok1:=(i >0 && 2+z21 n t (i - 1) j k r >= L) ||
      (k >0 && 2+z21 n t i j (k - 1) r >= L)
     let ok2:=(j2 >0 && 2+z21 n t i2 (j2 - 1) k2 r2 >= L) ||
      (k2 >0 && 2+z21 n t i2 j2 (k2 - 1) r2 >= L)
     let pp':=if ok1 && ok2 then pp+w else pp
     (bb',pp')) acc) acc) acc) (0,0)
 decide (7*N<3*(b+2*p))
def z23:List (ℕ×ℕ):=
 [(10,6),(11,6),(12,6),(13,6),(14,6),
  (10,5),(11,5),(12,5),(10,4)]
def z24 (n t:ℕ):Bool:=
 let sMin:=6+t - n
 (List.range (3 - sMin)).all fun ds=>z22 n t (sMin+ds)
theorem z25:z24 10 6=true:=by cbv
theorem z26:z24 11 6=true:=by cbv
theorem z27:z24 12 6=true:=by cbv
theorem z28:z24 13 6=true:=by cbv
theorem z29:z24 14 6=true:=by cbv
theorem z2a:z24 10 5=true:=by cbv
theorem z2b:z24 11 5=true:=by cbv
theorem z2c:z24 12 5=true:=by cbv
theorem z2d:z24 10 4=true:=by cbv
def z2e (n s p a b:ℕ):ℕ:=
 let iso:=6 - 2*p
 let used:=3*p+2*iso
 let rest:=n - used
 let rec goI:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ
  | 0,k,ext,int,w=>
   if ext >= a && int >= b && k <= s - 1 && s - 1 - k <= rest then
    w*Nat.choose rest (s - 1 - k)
   else 0
  | m+1,k,ext,int,w=>
   let opts:List (ℕ×ℕ×ℕ):=[(0,0,0),(1,0,0),(1,1,0),(2,0,1)]
   opts.foldl (fun acc (dk,de,di)=>acc+goI m (k+dk) (ext+de) (int+di) w) 0
 let rec goP:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ
  | 0,k,ext,int,w=>goI iso k ext int w
  | m+1,k,ext,int,w=>
   let opts:List (ℕ×ℕ×ℕ):=
    [(0,0,0),(1,0,0),(1,1,0),(1,1,0),(2,0,1),(2,1,0),(2,1,1),(3,0,2)]
   opts.foldl (fun acc (dk,de,di)=>acc+goP m (k+dk) (ext+de) (int+di) w) 0
 goP p 0 0 0 1
def z2f:Bool:=
 decide (4≤ z2e 10 5 2 4 0) &&
 decide (10≤ z2e 10 5 2 3 1) &&
 decide (8≤ z2e 10 6 2 4 0) &&
 decide (36≤ z2e 12 6 0 4 0) &&
 decide (28≤ z2e 12 6 1 4 0) &&
 decide (16≤ z2e 12 6 2 4 0)
theorem sec95_table_ok:z2f=true:=by cbv
section DS_SEC
variable [hss_ds:Fact (∀{N:ℕ}(hN:0< N){A E:Finset (ZMod N)},E⊆A→ IsValidMod A→ Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠ s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→((∀ r∈F,(#r.1=#r.2+1∧1≤#r.2)∨#r.1=#r.2+2)→(∃ a b:ZMod N,∀ r∈F,#r.1=2→#r.2=1→ ∑ x∈r.1,x- ∑ x∈r.2,x=a∨ ∑ x∈r.1,x- ∑ x∈r.2,x=b)→ ∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤5/16)∧∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x- ∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→ ∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→ ∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤67/256)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧ ∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤9/32))] [hctr_ds:Fact (∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→ Set.InjOn (fun x:ZMod M=>2*x) A→ M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→ let d c:=A.filter fun x=>2*x-c∈A;∀ c,#(d c)≤6∧(#(d c)=6→#((d c).filter fun x=>2*x-c∈d c)≤2))]
lemma z30 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z4 F)
 (hg:∀ r∈F,(#r.1=#r.2+1∧1≤#r.2)∨#r.1=#r.2+2)
 (hdisp2:∃ a b:ZMod N,∀ r∈F,#r.1=2→#r.2=1→ ∑ x∈r.1,x - ∑ x∈r.2,x=a∨ ∑ x∈r.1,x - ∑ x∈r.2,x=b) :
 ∑ r∈F,z5 r≤5 / 16:=
 (hss_ds.out hN hEA hA hinj hsub hcross).1 hg hdisp2
lemma z31 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z4 F)
 {d:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=d)
 (hbal:∀ r∈F,#r.1=#r.2∧1≤#r.1): ∑ r∈F,z5 r<1 / 3:=
 ((hss_ds.out hN hEA hA hinj hsub hcross).2 d hdisp).1 hbal
lemma z32 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z4 F)
 {d:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=d)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1): ∑ r∈F,z5 r≤67 / 256:=
 ((hss_ds.out hN hEA hA hinj hsub hcross).2 d hdisp).2.1 hbal
lemma z33 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z4 F)
 {d:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=d)
 (hg1:∀ r∈F,#r.1=#r.2+1∧1≤#r.2) :
 #(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧ ∑ r∈F,z5 r≤9 / 32:=
 ((hss_ds.out hN hEA hA hinj hsub hcross).2 d hdisp).2.2 hg1
lemma z34 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A)
 (hno4:∀ c:ZMod M,∀ x∈dom A c,¬(2*x - c∈dom A c∧4*x - 3*c∈dom A c∧8*x - 7*c∈A∧4*x - 3*c≠ x∧8*x - 7*c≠ x))
 (c:ZMod M):#(dom A c)≤6∧(#(dom A c)=6→#((dom A c).filter fun x=>2*x - c∈dom A c)≤2):=
 hctr_ds.out hA hinj hM (fun c' x hx h2 h4 h8=>by
  by_contra hc;push_neg at hc
  exact hno4 c' x (mem_filter.mpr ⟨hx,h2⟩) ⟨mem_filter.mpr ⟨h2,by convert h4 using 1;ring⟩,mem_filter.mpr ⟨h4,by convert h8 using 1;ring⟩,h8,hc.1,hc.2⟩) c
lemma z35 {M:ℕ} {B S:Finset (ZMod M)} (hB:IsValidMod B)
 (h0B:(0:ZMod M)∈B) (hSB:S⊆B) (m:ZMod M→ℕ) (x0:ZMod M) (hx0:x0∈B)
 (hm2:2≤ m x0) (hle: ∑ z∈B,m z≤#S) (hsum: ∑ z∈B,(m z:ZMod M)*z= ∑ z∈S,z) :
 False:=by
 let k:=#S - ∑ z∈B,m z
 let m':ZMod M→ℕ:=fun z=>m z+if z=0 then k else 0
 have a: ∑ z∈B,m' z=#S:=by
  rw[show ∑ z∈B,m' z=_ from sum_add_distrib,show ∑ z∈B,(if z=0 then k else 0)=k by simp[h0B]];omega
 have b: ∑ z∈B,(m' z:ZMod M)*z= ∑ z∈S,z:=by
  have: ∑ z∈B,(m' z:ZMod M)*z= ∑ z∈B,(m z:ZMod M)*z+ ∑ z∈B,if z=0 then (k:ZMod M)*z else 0:=by
   rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m'];push_cast;split_ifs <;> ring
  rw[this,hsum,show ∑ z∈B,(if z=0 then (k:ZMod M)*z else 0)=0 from
   sum_eq_zero fun z _ => by by_cases h:z=0 <;> simp[h],add_zero]
 have c:=z2 hB hSB m' a b x0 hx0;dsimp[m'] at c;split_ifs at c <;> omega
lemma z36 {α:Type*} [DecidableEq α] {B T:Finset α} (hTB:T⊆B) :
 ∑ z∈B,(if z∈T then 1 else 0)=#T:=by
 rw[Finset.sum_boole,Nat.cast_id];congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hTB h
lemma z37 {M:ℕ} {B T:Finset (ZMod M)} (hTB:T⊆B) :
 ∑ z∈B,((if z∈T then 1 else 0:ℕ):ZMod M)*z= ∑ z∈T,z:=by
 calc _ = ∑ z∈B,if z∈T then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
   _ = ∑ z∈B.filter (·∈T),z:=(sum_filter _ _).symm
   _ = _:=by congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hTB h
lemma z38 {α:Type*} [DecidableEq α] {E:Finset α}
 (P:Finset (Finset α×Finset α)) (R:Finset (SRow α))
 (hPE:∀ p∈P,p.1⊆E∧p.2⊆E)
 (hmap:∀ p∈P,(p.1\p.2,p.2\p.1)∈R)
 (hRsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) :
 (#P:ℚ)≤(2:ℚ)^#E* ∑ r∈R,z5 r:=by
 have a:P⊆R.biUnion fun r=>P.filter fun p=>(p.1\p.2,p.2\p.1)=r:=
  fun p hp=>mem_biUnion.mpr ⟨_,hmap p hp,mem_filter.mpr ⟨hp,rfl⟩⟩
 have b:#P≤ ∑ r∈R,2^(#E - (#r.1+#r.2)):=
  (card_le_card a).trans (Finset.card_biUnion_le.trans (sum_le_sum fun r hr=>by
   let fib:=P.filter fun p=>(p.1\p.2,p.2\p.1)=r
   have c:fib.image (fun p=>p.1∩p.2)⊆(E\(r.1∪r.2)).powerset:=fun I hI=>by
    rcases mem_image.mp hI with ⟨p,hp,rfl⟩;have ⟨h1E,_⟩:=hPE p (mem_filter.mp hp).1;have d:=(mem_filter.mp hp).2;have e:p.1\p.2=r.1:=congrArg Prod.fst d;have f:p.2\p.1=r.2:=congrArg Prod.snd d;refine mem_powerset.mpr fun x hx=>?_;have ⟨h1,h2⟩:=mem_inter.mp hx;refine mem_sdiff.mpr ⟨h1E h1,fun hu=>?_⟩;rcases mem_union.mp hu with ha | hb
    · rw[← e] at ha;exact (mem_sdiff.mp ha).2 h2
    · rw[← f] at hb;exact (mem_sdiff.mp hb).2 h1
   have g:Set.InjOn (fun p:Finset α×Finset α=>p.1∩p.2) fib:=fun p1 h1 p2 h2 d=>by
    have e1:=(mem_filter.mp h1).2;have e2:=(mem_filter.mp h2).2;have a1:p1.1\p1.2=p2.1\p2.2:=(congrArg Prod.fst e1).trans (congrArg Prod.fst e2).symm;have b1:p1.2\p1.1=p2.2\p2.1:=(congrArg Prod.snd e1).trans (congrArg Prod.snd e2).symm;have h:p1.1∩p1.2=p2.1∩p2.2:=d
    refine Prod.ext (by
     rw[← Finset.sdiff_union_inter p1.1 p1.2,← Finset.sdiff_union_inter p2.1 p2.2,a1,h]) (by
     rw[← Finset.sdiff_union_inter p1.2 p1.1,← Finset.sdiff_union_inter p2.2 p2.1,b1,inter_comm p1.2 p1.1,inter_comm p2.2 p2.1,h])
   have hc:=(card_image_of_injOn g).symm.trans_le (card_le_card c);rw[Finset.card_powerset,Finset.card_sdiff_of_subset (union_subset (hRsub r hr).1 (hRsub r hr).2.1),
    card_union_of_disjoint (hRsub r hr).2.2] at hc
   exact hc))
 calc (#P:ℚ)≤ ∑ r∈R,(2:ℚ)^(#E - (#r.1+#r.2)):=by exact_mod_cast b
   _ = ∑ r∈R,(2:ℚ)^#E*z5 r:=sum_congr rfl fun r hr=>by
         unfold z5
         have hle_c:#r.1+#r.2≤#E:=by
           rw[← card_union_of_disjoint (hRsub r hr).2.2];exact card_le_card (union_subset (hRsub r hr).1 (hRsub r hr).2.1)
         have j:(2:ℚ)^#E=(2:ℚ)^(#E - (#r.1+#r.2))*(2:ℚ)^(#r.1+#r.2):=by
           rw[← pow_add];congr 1;omega
         rw[j];field_simp
   _ = _:=(mul_sum _ _ _).symm
lemma z39 {M:ℕ} {A E:Finset (ZMod M)} (hEA:E⊆A) (hA:IsValidMod A)
 {P:Finset (Finset (ZMod M)×Finset (ZMod M))}
 (hPE:∀ p∈P,p.1⊆E∧p.2⊆E)
 {δ:ZMod M} (hdisp:∀ p∈P,∑ x∈p.1,x - ∑ x∈p.2,x=δ)
 {g:ℤ} (hgain:∀ p∈P,(#p.1:ℤ) - #p.2=g) :
 let R:=P.image fun p=>(p.1\p.2,p.2\p.1)
 (∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)∧
 (∀ r∈R,∑ x∈r.1,x - ∑ x∈r.2,x=δ)∧
 (∀ r∈R,(#r.1:ℤ) - #r.2=g)∧
 z4 R:=by
 intro R
 have c:∀ p∈P,(#(p.1\p.2):ℤ) - #(p.2\p.1)=g:=fun p hp=>by
  have h1:=Finset.card_sdiff_add_card_inter p.1 p.2;have h2:=Finset.card_sdiff_add_card_inter p.2 p.1;rw[inter_comm p.2 p.1] at h2;have:=hgain p hp;omega
 have d:∀ p∈P,∑ x∈p.1\p.2,x - ∑ x∈p.2\p.1,x=δ:=fun p hp=>by
  have h1:=Finset.sum_sdiff (inter_subset_left (s₁:=p.1) (s₂:=p.2)) (f:=id);have h2:=Finset.sum_sdiff (inter_subset_right (s₁:=p.1) (s₂:=p.2)) (f:=id);rw[Finset.sdiff_inter_self_left] at h1;rw[Finset.sdiff_inter_self_right] at h2;dsimp[id] at h1 h2;linear_combination hdisp p hp+h1 - h2
 refine ⟨fun r hr=>by rcases mem_image.mp hr with ⟨p,hp,rfl⟩;exact ⟨sdiff_subset.trans (hPE p hp).1,sdiff_subset.trans (hPE p hp).2,disjoint_sdiff_sdiff⟩,
  fun r hr=>by rcases mem_image.mp hr with ⟨p,hp,rfl⟩;exact d p hp,
  fun r hr=>by rcases mem_image.mp hr with ⟨p,hp,rfl⟩;exact c p hp,
  fun r1 h1 r2 h2 hne=>?_⟩
 rcases mem_image.mp h1 with ⟨p1,hp1,rfl⟩;rcases mem_image.mp h2 with ⟨p2,hp2,rfl⟩;have e:∀ (a b:SRow (ZMod M)),a.1⊆E→ a.2⊆E→ Disjoint a.1 a.2→
  b.1⊆E→ b.2⊆E→ Disjoint b.1 b.2→
  ∑ x∈a.1,x - ∑ x∈a.2,x=δ→ ∑ x∈b.1,x - ∑ x∈b.2,x=δ→
  (#a.1:ℤ) - #a.2=g→(#b.1:ℤ) - #b.2=g→ a≠ b→(a.1∩b.2).Nonempty:=by
  intro a b ha1 ha2 hda hb1 hb2 hdb hsa hsb hla hlb hab
  by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty] at hemp
  have j:Disjoint a.1 b.2:=disjoint_iff_inter_eq_empty.mpr hemp;have hdisj_ab:Disjoint a.1 b.2:=j
  have k: ∑ z∈A,((if z∈a.2 then 1 else 0)+(if z∈b.1 then 1 else 0))=#(a.1∪b.2):=by
   rw[sum_add_distrib,z36 (ha2.trans hEA),z36 (hb1.trans hEA),
    card_union_of_disjoint j];omega
  have l: ∑ z∈A,(((if z∈a.2 then 1 else 0)+(if z∈b.1 then 1 else 0):ℕ):ZMod M)*z= ∑ z∈a.1∪b.2,z:=by
   have m: ∑ z∈A,(((if z∈a.2 then 1 else 0)+(if z∈b.1 then 1 else 0):ℕ):ZMod M)*z=
    (∑ z∈A,((if z∈a.2 then 1 else 0:ℕ):ZMod M)*z)+
    (∑ z∈A,((if z∈b.1 then 1 else 0:ℕ):ZMod M)*z):=by
    rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by push_cast;ring
   rw[m,z37 (ha2.trans hEA),z37 (hb1.trans hEA),sum_union j]
   linear_combination -hsa+hsb
  have n:=z2 hA (union_subset (ha1.trans hEA) (hb2.trans hEA))
   (fun z=>(if z∈a.2 then 1 else 0)+(if z∈b.1 then 1 else 0)) k l
  have o:a.1=b.1:=by
   ext z;constructor
   · intro hz;have h:=n z (hEA (ha1 hz));simp[hz,disjoint_left.mp hda hz] at h;exact h
   · intro hz;by_contra hna
     have h:=n z (hEA (hb1 hz));by_cases s:z∈b.2
     · exact disjoint_left.mp hdb hz s
     · simp[hna,s,hz] at h
  have q:a.2=b.2:=by
   ext z;constructor
   · intro hz;by_contra hnb
     have h:=n z (hEA (ha2 hz));by_cases t:z∈a.1
     · exact disjoint_left.mp hda t hz
     · simp[t,hnb,hz] at h
   · intro hz;have h:=n z (hEA (hb2 hz));simp[hz,disjoint_right.mp hdb hz] at h;exact h
  exact hab (Prod.ext o q)
 exact ⟨e _ _ (sdiff_subset.trans (hPE p1 hp1).1) (sdiff_subset.trans (hPE p1 hp1).2) disjoint_sdiff_sdiff
  (sdiff_subset.trans (hPE p2 hp2).1) (sdiff_subset.trans (hPE p2 hp2).2) disjoint_sdiff_sdiff
  (d p1 hp1) (d p2 hp2) (c p1 hp1) (c p2 hp2) hne,
  e _ _ (sdiff_subset.trans (hPE p2 hp2).1) (sdiff_subset.trans (hPE p2 hp2).2) disjoint_sdiff_sdiff
   (sdiff_subset.trans (hPE p1 hp1).1) (sdiff_subset.trans (hPE p1 hp1).2) disjoint_sdiff_sdiff
   (d p2 hp2) (d p1 hp1) (c p2 hp2) (c p1 hp1) hne.symm⟩
set_option maxHeartbeats 3200000 in
theorem domain_inter_lemma {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hir:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A)
 (hno4:∀ c:ZMod M,∀ x∈dom A c,¬(2*x - c∈dom A c∧4*x - 3*c∈dom A c∧8*x - 7*c∈A∧4*x - 3*c≠ x∧8*x - 7*c≠ x)) :
 (∀ x0∈A,#((Finset.univ:Finset (ZMod M)).filter fun c=>3≤#(dom A c)∧x0∈dom A c)≤3)∧
 (∀ c1 c2:ZMod M,c1≠ c2→4≤#(dom A c1)→3≤#(dom A c2)→ Disjoint (dom A c1) (dom A c2)):=by
 have e:∀ (x0:ZMod M),x0∈A→
  let B:=A.image (·+(-x0))
  let mkH:ZMod M→ Finset (ZMod M×ZMod 2):=fun w=>
   let Uw:=(z1a B (-w)).erase w
   ((B.erase w).powerset.filter fun C=>(C∩Uw).Nonempty).image fun C=>(∑ x∈C,x - w,((#C+1:ℕ):ZMod 2))
  let star:Finset (ZMod M×ZMod 2)→ Finset (ZMod M×ZMod 2):=fun X=>
   X.image fun p=>((∑ x∈B,x) - p.1,(#B:ZMod 2) - p.2)
  let Bset:Finset (ZMod M×ZMod 2):=B.powerset.image fun C=>(∑ x∈C,x,(#C:ZMod 2))
  let n:=#B
  let N:ℚ:=(2:ℚ)^n
  IsValidMod B∧(0:ZMod M)∈B∧#Bset=2^n∧
  (∀ w:ZMod M,3≤#(dom B (-w))→0∈dom B (-w)→
   let Uw:=(z1a B (-w)).erase w
   w∈B∧w≠0∧#Uw=#(dom B (-w)) - 1∧
   (3*w∈B↔3*w∈Uw)∧
   Disjoint (mkH w) Bset∧Disjoint (star (mkH w)) Bset∧
   ((#(mkH w):ℚ) / N=(1 / 2:ℚ)*(1 - (1 / 2:ℚ)^#Uw))∧
   (∀ C D:Finset (ZMod M),C⊆B.erase w→ D⊆B.erase w→(C∩Uw).Nonempty→(D∩Uw).Nonempty→
    (∑ x∈C,x - w,((#C+1:ℕ):ZMod 2))=(∑ x∈D,x - w,((#D+1:ℕ):ZMod 2))→ C=D)∧
   ((#(mkH w∩star (mkH w)):ℚ) / N≤1 / 4)∧
   (3*w∉B→(#(mkH w∩star (mkH w)):ℚ) / N≤9 / 64)∧
   (3*w∈B→∀ C⊆B.erase w,(C∩Uw).Nonempty→3*w∈C→
    (∑ x∈C,x - w,((#C+1:ℕ):ZMod 2))∈star (mkH w)))∧
  (∀ v z:ZMod M,v≠ z→3≤#(dom B (-v))→0∈dom B (-v)→3≤#(dom B (-z))→0∈dom B (-z)→
   v+z≠0∧
   (∀ C D:Finset (ZMod M),C⊆B.erase v→ D⊆B.erase z→
    (C∩(z1a B (-v)).erase v).Nonempty→(D∩(z1a B (-z)).erase z).Nonempty→
    (∑ x∈C,x - v,((#C+1:ℕ):ZMod 2))=(∑ x∈D,x - z,((#D+1:ℕ):ZMod 2))→
    #C=#D∧z∈C∧v∈D∧C\{z}⊆B\{v,z}∧D\{v}⊆B\{v,z}∧
     ∑ x∈C\{z},x - ∑ x∈D\{v},x=2*(v - z))∧
   ((#(mkH v∩mkH z):ℚ) / N<1 / 12)∧
   ((¬∃ x∈B\{v,z},∃ w∈B\{v,z},x - w=2*(v - z))→
    (#(mkH v∩mkH z):ℚ) / N≤67 / 1024)):=by
  intro x0 hx0
  let B:=A.image (·+(-x0))
  have hB:IsValidMod B:=z1d (-x0) hA;have j:Set.InjOn (fun x:ZMod M=>2*x) B:=z1e (-x0) hir
  have l:(0:ZMod M)∈B:=mem_image.mpr ⟨x0,hx0,by simp⟩
  have o:#B=#A:=card_image_of_injective A (add_left_injective (-x0))
  let mkH:ZMod M→ Finset (ZMod M×ZMod 2):=fun w=>
   let Uw:=(z1a B (-w)).erase w
   ((B.erase w).powerset.filter fun C=>(C∩Uw).Nonempty).image fun C=>(∑ x∈C,x - w,((#C+1:ℕ):ZMod 2))
  let star:Finset (ZMod M×ZMod 2)→ Finset (ZMod M×ZMod 2):=fun X=>
   X.image fun p=>((∑ x∈B,x) - p.1,(#B:ZMod 2) - p.2)
  have t:∀ C D:Finset (ZMod M),C⊆B→ D⊆B→
   ∑ x∈C,x= ∑ x∈D,x→(#C:ZMod 2)=(#D:ZMod 2)→ C=D:=by
   intro C D hCB hDB hs hp
   have hj:∀ S:Finset (ZMod M),∑ x∈S.erase 0,x= ∑ x∈S,x:=fun S=>by
    by_cases h:(0:ZMod M)∈S
    · have:=Finset.add_sum_erase S id h;dsimp[id] at this;simp only[zero_add] at this;exact this
    · rw[erase_eq_of_notMem h]
   have ht:C.erase 0=D.erase 0:=z1 hB l
    (Finset.erase_subset_erase 0 hCB) (Finset.erase_subset_erase 0 hDB) (by rw[hj,hj,hs])
   have hiff:(0:ZMod M)∈C↔(0:ZMod M)∈D:=by
    have hc:=congrArg Finset.card ht;by_cases hC0:(0:ZMod M)∈C <;> by_cases hD0:(0:ZMod M)∈D
    · exact ⟨fun _ => hD0,fun _ => hC0⟩
    · exfalso;have h1:=card_erase_add_one hC0;rw[erase_eq_of_notMem hD0] at hc
      have hab:((#C:ℕ):ZMod 2)=((#D+1:ℕ):ZMod 2):=by rw[(by omega:#C=#D+1)]
      push_cast at hab;exact absurd (by linear_combination hp - hab:(1:ZMod 2)=0) (by decide)
    · exfalso;have h1:=card_erase_add_one hD0;rw[erase_eq_of_notMem hC0] at hc
      have hab:((#D:ℕ):ZMod 2)=((#C+1:ℕ):ZMod 2):=by rw[(by omega:#D=#C+1)]
      push_cast at hab;exact absurd (by linear_combination -hp - hab:(1:ZMod 2)=0) (by decide)
    · exact ⟨fun h=>absurd h hC0,fun h=>absurd h hD0⟩
   ext x;by_cases hx:x=0
   · subst hx;exact hiff
   · have:=Finset.ext_iff.mp ht x;simpa[hx] using this
  let Bset:Finset (ZMod M×ZMod 2):=B.powerset.image fun C=>(∑ x∈C,x,(#C:ZMod 2))
  have hac:#Bset=2^#B:=by
   have had:Set.InjOn (fun C:Finset (ZMod M)=>(∑ x∈C,x,(#C:ZMod 2))) B.powerset:=fun C hC D hD he=>
    t C D (mem_powerset.mp hC) (mem_powerset.mp hD) (congrArg Prod.fst he) (congrArg Prod.snd he)
   rw[card_image_of_injOn had,Finset.card_powerset]
  have hae:∀ w:ZMod M,∀ C:Finset (ZMod M),C⊆B.erase w→(C∩(z1a B (-w)).erase w).Nonempty→
   ∃ m:ZMod M→ℕ,(∃ x∈B,2≤ m x)∧ ∑ z∈B,m z=#C+1∧ ∑ z∈B,(m z:ZMod M)*z= ∑ z∈C,z - w:=by
   intro w C hCB ⟨u,hu⟩;have ⟨huC,huU⟩:=mem_inter.mp hu;rcases mem_image.mp (mem_erase.mp huU).2 with ⟨x,hxD,hxu⟩;have hxB:x∈B:=(mem_filter.mp hxD).1
   have h2x:2*x+w=u:=by linear_combination hxu
   refine ⟨fun z=>(if z∈C.erase u then 1 else 0)+(if z=x then 2 else 0),
    ⟨x,hxB,by simp⟩,?_,?_⟩
   · rw[sum_add_distrib,z36 ((erase_subset _ _).trans (hCB.trans (erase_subset _ _))),
      show ∑ z∈B,(if z=x then 2 else 0)=2 by simp[hxB],card_erase_of_mem huC]
     have:=card_pos.mpr ⟨u,huC⟩;omega
   · have hrw: ∑ z∈B,(((if z∈C.erase u then 1 else 0)+(if z=x then 2 else 0):ℕ):ZMod M)*z=
      (∑ z∈B,((if z∈C.erase u then 1 else 0:ℕ):ZMod M)*z)+
      ∑ z∈B,if z=x then (2:ZMod M)*z else 0:=by
      rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by push_cast;split_ifs <;> ring
     rw[hrw,z37 ((erase_subset _ _).trans (hCB.trans (erase_subset _ _))),
      show ∑ z∈B,(if z=x then (2:ZMod M)*z else 0)=2*x by simp[hxB]]
     have hs:=Finset.add_sum_erase C id huC;dsimp[id] at hs;linear_combination hs+h2x
  have hai:∀ X:Finset (ZMod M×ZMod 2),star (star X)=X:=fun X=>by
   ext p;simp only[star,mem_image];constructor
   · rintro ⟨q,⟨r,hr,rfl⟩,h⟩
     have:r=p:=Prod.ext (by linear_combination congrArg Prod.fst h) (by linear_combination congrArg Prod.snd h)
     rwa [← this]
   · intro hp;exact ⟨((∑ x∈B,x) - p.1,(#B:ZMod 2) - p.2),⟨p,hp,rfl⟩,Prod.ext (by ring) (by ring)⟩
  have haj:star Bset=Bset:=by
   ext p;simp only[star,Bset,mem_image,mem_powerset];constructor
   · rintro ⟨q,⟨C,hCB,rfl⟩,rfl⟩;refine ⟨B\C,sdiff_subset,Prod.ext ?_ ?_⟩
     · have:=Finset.sum_sdiff hCB (f:=id);dsimp[id] at this;linear_combination this
     · have:=card_sdiff_add_card_eq_card hCB
       have hab:((#(B\C)+#C:ℕ):ZMod 2)=(#B:ZMod 2):=by rw[this]
       push_cast at hab;linear_combination hab
   · rintro ⟨C,hCB,rfl⟩;refine ⟨(∑ x∈B\C,x,(#(B\C):ZMod 2)),⟨B\C,sdiff_subset,rfl⟩,Prod.ext ?_ ?_⟩
     · have:=Finset.sum_sdiff hCB (f:=id);dsimp[id] at this;linear_combination -this
     · have:=card_sdiff_add_card_eq_card hCB
       have hab:((#(B\C)+#C:ℕ):ZMod 2)=(#B:ZMod 2):=by rw[this]
       push_cast at hab;linear_combination -hab
  have hak:∀ X:Finset (ZMod M×ZMod 2),#(star X)=#X:=fun X=>
   card_image_of_injective X fun a b h=>
    Prod.ext (by linear_combination -(congrArg Prod.fst h)) (by linear_combination -(congrArg Prod.snd h))
  have hal:∀ w:ZMod M,3≤#(dom B (-w))→0∈dom B (-w)→
   let Uw:=(z1a B (-w)).erase w
   w∈B∧w≠0∧#Uw=#(dom B (-w)) - 1∧
   (3*w∈B↔3*w∈Uw)∧
   Disjoint (mkH w) Bset∧Disjoint (star (mkH w)) Bset∧
   ((#(mkH w):ℚ) / (2:ℚ)^#B=(1 / 2:ℚ)*(1 - (1 / 2:ℚ)^#Uw))∧
   (∀ C D:Finset (ZMod M),C⊆B.erase w→ D⊆B.erase w→(C∩Uw).Nonempty→(D∩Uw).Nonempty→
    (∑ x∈C,x - w,((#C+1:ℕ):ZMod 2))=(∑ x∈D,x - w,((#D+1:ℕ):ZMod 2))→ C=D)∧
   ((#(mkH w∩star (mkH w)):ℚ) / (2:ℚ)^#B≤1 / 4)∧
   (3*w∉B→(#(mkH w∩star (mkH w)):ℚ) / (2:ℚ)^#B≤9 / 64)∧
   (3*w∈B→∀ C⊆B.erase w,(C∩Uw).Nonempty→3*w∈C→
    (∑ x∈C,x - w,((#C+1:ℕ):ZMod 2))∈star (mkH w)):=by
   intro w h3 h0D
   set Uw:=(z1a B (-w)).erase w
   have hwB:w∈B:=by simpa using (mem_filter.mp h0D).2
   have hnwB:-w∉B:=z1f hB j (by omega)
   have hw0:w≠0:=fun h=>hnwB (by simpa[h] using l)
   have hap:w∈z1a B (-w):=mem_image.mpr ⟨0,h0D,by ring⟩
   have hUwc:#Uw=#(dom B (-w)) - 1:=by rw[card_erase_of_mem hap,z1b j (-w)]
   have har:Uw⊆B.erase w:=fun u hu=>by
    have ⟨hne,ho⟩:=mem_erase.mp hu;rcases mem_image.mp ho with ⟨x,hxD,rfl⟩;exact mem_erase.mpr ⟨hne,(mem_filter.mp hxD).2⟩
   have has:3*w∈B↔3*w∈Uw:=by
    constructor
    · intro h3B
      refine mem_erase.mpr ⟨fun h=>hw0 (j hwB l (by linear_combination h)),
       mem_image.mpr ⟨w,mem_filter.mpr ⟨hwB,by convert h3B using 1;ring⟩,by ring⟩⟩
    · intro h;exact Finset.mem_of_mem_erase (har h)
   have hat:Disjoint (mkH w) Bset:=disjoint_left.mpr fun p hp hb=>by
    rcases mem_image.mp hp with ⟨C,hCf,rfl⟩;rcases mem_image.mp hb with ⟨D,hDB,heq⟩;have ⟨hCB,hCU⟩:=mem_filter.mp hCf;have hau:=mem_powerset.mp hCB;have hav:=mem_powerset.mp hDB;have haw: ∑ x∈D,x= ∑ x∈C,x - w:=congrArg Prod.fst heq;rcases le_or_gt (#C+1) #D with hle | hgt
    · rcases hae w C hau hCU with ⟨m,⟨x,hxB,hm2⟩,hmc,hms⟩
      exact z35 hB l hav m x hxB hm2 (by omega) (by rw[hms,haw])
    · have hax:((#C+1:ℕ):ZMod 2)=(#D:ZMod 2):=(congrArg Prod.snd heq).symm
      have hay:#D+#(B\C)+1≤#B:=by
       have hsc:=card_sdiff_add_card_eq_card (hau.trans (erase_subset _ _))
       have hba:(#C+1) % 2=#D % 2:=by
        rw[← ZMod.val_natCast (n:=2) (#C+1),← ZMod.val_natCast (n:=2) #D,hax]
       omega
      let m:ZMod M→ℕ:=fun z=>(if z∈D then 1 else 0)+(if z∈B\C then 1 else 0)+(if z=w then 1 else 0)
      have hwBC:w∈B\C:=mem_sdiff.mpr ⟨hwB,fun h=>(mem_erase.mp (hau h)).1 rfl⟩
      have hmc: ∑ z∈B,m z≤#B:=by
       simp only[m,sum_add_distrib]
       rw[z36 hav,z36 sdiff_subset,show ∑ z∈B,(if z=w then 1 else 0)=1 by simp[hwB]];exact hay
      have hms: ∑ z∈B,(m z:ZMod M)*z= ∑ z∈B,z:=by
       have hrw: ∑ z∈B,(m z:ZMod M)*z=
        (∑ z∈B,((if z∈D then 1 else 0:ℕ):ZMod M)*z)+
        (∑ z∈B,((if z∈B\C then 1 else 0:ℕ):ZMod M)*z)+
        ∑ z∈B,if z=w then z else 0:=by
        simp_rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
       have hsC:=Finset.sum_sdiff (hau.trans (erase_subset _ _)) (f:=id);dsimp[id] at hsC
       rw[hrw,z37 hav,z37 sdiff_subset,show ∑ z∈B,(if z=w then z else 0)=w by simp[hwB]]
       linear_combination hsC+haw
      exact z35 hB l Subset.rfl m w hwB (by dsimp[m];simp[hwBC]) hmc hms
   have hbf:Disjoint (star (mkH w)) Bset:=by
    rw[← haj];refine disjoint_left.mpr fun p h1 h2=>?_;have h1':p∈star (mkH w):=h1;rw[show p∈star (mkH w)↔_ from Iff.rfl] at h1';rcases mem_image.mp h1' with ⟨q,hq,rfl⟩;rcases mem_image.mp h2 with ⟨r,hr,heq⟩
    have:q=r:=Prod.ext (by have:=congrArg Prod.fst heq;dsimp only at this;linear_combination this)
     (by have:=congrArg Prod.snd heq;dsimp only at this;linear_combination this)
    exact disjoint_left.mp hat hq (this ▸ hr)
   have hbh:Set.InjOn (fun C:Finset (ZMod M)=>(∑ x∈C,x - w,((#C+1:ℕ):ZMod 2)))
    ((B.erase w).powerset.filter fun C=>(C∩Uw).Nonempty):=by
    intro C hC D hD heq;have hau:=mem_powerset.mp (mem_filter.mp hC).1;have hav:=mem_powerset.mp (mem_filter.mp hD).1
    have hs': ∑ x∈C,x= ∑ x∈D,x:=by linear_combination congrArg Prod.fst heq
    have hp':(#C:ZMod 2)=(#D:ZMod 2):=by
     have:=congrArg Prod.snd heq;push_cast at this;linear_combination this
    exact t C D (hau.trans (erase_subset _ _)) (hav.trans (erase_subset _ _)) hs' hp'
   have hbk:(#(mkH w):ℚ) / (2:ℚ)^#B=(1 / 2:ℚ)*(1 - (1 / 2:ℚ)^#Uw):=by
    have htot:#((B.erase w).powerset.filter fun C=>(C∩Uw).Nonempty)=2^(#B - 1) - 2^(#B - 1 - #Uw):=by
     have hc1:#((B.erase w).powerset.filter fun C=>(C∩Uw).Nonempty)+
      #((B.erase w).powerset.filter fun C=>¬(C∩Uw).Nonempty)=2^(#B - 1):=by
      rw[Finset.card_filter_add_card_filter_not,Finset.card_powerset,card_erase_of_mem hwB]
     have hc2:(B.erase w).powerset.filter (fun C=>¬(C∩Uw).Nonempty)=((B.erase w)\Uw).powerset:=by
      ext C;simp only[mem_filter,mem_powerset,Finset.not_nonempty_iff_eq_empty,← disjoint_iff_inter_eq_empty];exact ⟨fun ⟨h1,h2⟩=>Finset.subset_sdiff.mpr ⟨h1,h2⟩,fun h=>⟨h.trans sdiff_subset,(Finset.subset_sdiff.mp h).2⟩⟩
     rw[hc2,Finset.card_powerset,Finset.card_sdiff_of_subset har,card_erase_of_mem hwB] at hc1;omega
    rw[show #(mkH w)=#((B.erase w).powerset.filter fun C=>(C∩Uw).Nonempty) from card_image_of_injOn hbh,htot];have h1B:1≤#B:=card_pos.mpr ⟨w,hwB⟩
    have hUw_le:#Uw≤#B - 1:=by rw[← card_erase_of_mem hwB];exact card_le_card har
    rw[Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))];push_cast
    have hbp:(2:ℚ)^#B=2*(2:ℚ)^(#B - 1):=by conv_lhs=>rw[show #B=(#B - 1)+1 by omega,pow_succ,mul_comm]
    have hbq:(2:ℚ)^(#B - 1)=(2:ℚ)^(#B - 1 - #Uw)*(2:ℚ)^#Uw:=by rw[← pow_add];congr 1;omega
    rw[hbp,hbq,one_div,inv_pow]
    have hbr:(2:ℚ)^(#B - 1 - #Uw)≠0:=by positivity
    have hne2:(2:ℚ)^#Uw≠0:=by positivity
    field_simp[hbr,hne2]
   have hbt:∀ (bound:ℚ),(3*w∈B→ bound=1 / 4)→(3*w∉B→ bound=9 / 64)→
    (#(mkH w∩star (mkH w)):ℚ) / (2:ℚ)^#B≤ bound:=by
    intro bound hb_in hb_out
    let P:=((B.erase w).powerset.filter fun C=>(C∩Uw).Nonempty).biUnion fun C=>
     ((B.erase w).powerset.filter fun D=>(D∩Uw).Nonempty∧
      (∑ x∈C,x - w,((#C+1:ℕ):ZMod 2))=
      ((∑ x∈B,x) - (∑ x∈D,x - w),(#B:ZMod 2) - ((#D+1:ℕ):ZMod 2))).image fun D=>(C,B\D)
    have hbu:(mkH w∩star (mkH w)).card≤#P:=by
     have hbw:mkH w∩star (mkH w)⊆P.image (fun p=>(∑ x∈p.1,x - w,((#p.1+1:ℕ):ZMod 2))):=by
      intro q hq;have ⟨h1,h2⟩:=mem_inter.mp hq;rcases mem_image.mp h1 with ⟨C,hCf,rfl⟩;rcases mem_image.mp h2 with ⟨q',hq',heq2⟩;rcases mem_image.mp hq' with ⟨D,hDf,rfl⟩;refine mem_image.mpr ⟨(C,B\D),mem_biUnion.mpr ⟨C,hCf,
       mem_image.mpr ⟨D,mem_filter.mpr ⟨(mem_filter.mp hDf).1,(mem_filter.mp hDf).2,heq2.symm⟩,rfl⟩⟩,rfl⟩
     exact (card_le_card hbw).trans Finset.card_image_le
    let P':=P.image fun p=>(p.1,p.2.erase w)
    have hbx:#P' =#P:=card_image_of_injOn fun p1 h1 p2 h2 heq=>by
     have hw1:w∈p1.2:=by
      rcases mem_biUnion.mp h1 with ⟨_,_,h⟩;rcases mem_image.mp h with ⟨D,hD,rfl⟩;exact mem_sdiff.mpr ⟨hwB,fun hm=>(mem_erase.mp (mem_powerset.mp (mem_filter.mp hD).1 hm)).1 rfl⟩
     have hw2:w∈p2.2:=by
      rcases mem_biUnion.mp h2 with ⟨_,_,h⟩;rcases mem_image.mp h with ⟨D,hD,rfl⟩;exact mem_sdiff.mpr ⟨hwB,fun hm=>(mem_erase.mp (mem_powerset.mp (mem_filter.mp hD).1 hm)).1 rfl⟩
     have h1e:p1.1=p2.1:=(Prod.mk.inj heq).1;have h2e:p1.2.erase w=p2.2.erase w:=(Prod.mk.inj heq).2
     exact Prod.ext h1e (by rw[← insert_erase hw1,← insert_erase hw2,h2e])
    have hcd:∀ p∈P',p.1⊆B.erase w∧p.2⊆B.erase w∧
     ∑ x∈p.1,x - ∑ x∈p.2,x=3*w∧(#p.1:ℤ) - #p.2=1:=fun p hp=>by
     rcases mem_image.mp hp with ⟨⟨C,D' ⟩,hCD,rfl⟩;rcases mem_biUnion.mp hCD with ⟨C',hC'f,hD' ⟩;rcases mem_image.mp hD' with ⟨D,hDf,hEq⟩;rcases Prod.mk.inj hEq with ⟨rfl,rfl⟩;have ⟨hCB,hCU⟩:=mem_filter.mp hC'f;have ⟨hDB,hDU,heq⟩:=mem_filter.mp hDf;have hau:=mem_powerset.mp hCB;have hav:=mem_powerset.mp hDB
     have hcf: ∑ x∈C',x+ ∑ x∈D,x= ∑ x∈B,x+2*w:=by
      have:=congrArg Prod.fst heq;dsimp only at this;linear_combination this
     have hcg:((#C' +#D:ℕ):ZMod 2)=(#B:ZMod 2):=by
      have:=congrArg Prod.snd heq;dsimp only at this;push_cast at this ⊢
      have h20:(2:ZMod 2)=0:=by decide
      linear_combination this - h20
     have hlen_eq:#C' +#D=#B:=by
      have hba:(#C' +#D) % 2=#B % 2:=by
       rw[← ZMod.val_natCast (n:=2) (#C' +#D),← ZMod.val_natCast (n:=2) #B,hcg]
      rcases lt_trichotomy (#C' +#D) #B with hlt | he | hgt
      · exfalso
        rcases hae w C' hau hCU with ⟨m1,⟨x1,hx1B,hm12⟩,hmc1,hms1⟩;rcases hae w D hav hDU with ⟨m2,_,hmc2,hms2⟩
        have hci: ∑ z∈B,((m1 z+m2 z:ℕ):ZMod M)*z= ∑ z∈B,(m1 z:ZMod M)*z+ ∑ z∈B,(m2 z:ZMod M)*z:=by
         rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by push_cast;ring
        exact z35 hB l Subset.rfl (fun z=>m1 z+m2 z) x1 hx1B (by omega)
         (by rw[sum_add_distrib];omega)
         (by rw[hci,hms1,hms2];linear_combination hcf)
      · exact he
      · exfalso
        have hay:#(B\D)+2≤#C':=by
         have:=card_sdiff_add_card_eq_card (hav.trans (erase_subset _ _));omega
        have hcj:w∈B\D:=mem_sdiff.mpr ⟨hwB,fun hm=>(mem_erase.mp (hav hm)).1 rfl⟩
        let m:ZMod M→ℕ:=fun z=>(if z∈B\D then 1 else 0)+(if z=w then 2 else 0)
        have hsD:=Finset.sum_sdiff (hav.trans (erase_subset _ _)) (f:=id);dsimp[id] at hsD
        exact z35 hB l (hau.trans (erase_subset _ _)) m w hwB (by dsimp[m];simp[hcj])
         (by rw[show ∑ z∈B,m z=_ from sum_add_distrib,z36 sdiff_subset,show ∑ z∈B,(if z=w then 2 else 0)=2 by simp[hwB]];exact hay)
         (by have hrw: ∑ z∈B,(m z:ZMod M)*z=(∑ z∈B,((if z∈B\D then 1 else 0:ℕ):ZMod M)*z)+ ∑ z∈B,if z=w then (2:ZMod M)*z else 0:=by
              rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
             rw[hrw,z37 sdiff_subset,show ∑ z∈B,(if z=w then (2:ZMod M)*z else 0)=2*w by simp[hwB]];linear_combination hsD - hcf)
     have hcj:w∈B\D:=mem_sdiff.mpr ⟨hwB,fun hm=>(mem_erase.mp (hav hm)).1 rfl⟩;have hcBD:=card_sdiff_add_card_eq_card (hav.trans (erase_subset _ _));have hce:=card_erase_of_mem hcj;have hsD:=Finset.sum_sdiff (hav.trans (erase_subset _ _)) (f:=id);dsimp[id] at hsD;have hse:=Finset.add_sum_erase (B\D) id hcj;dsimp[id] at hse;exact ⟨hau,fun x hx=>mem_erase.mpr ⟨(mem_erase.mp hx).1,(mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1⟩,
      by dsimp only;linear_combination hcf - hsD - hse,
      by have:=card_pos.mpr ⟨w,hcj⟩;dsimp only;omega⟩
    have hcr:=z39 (erase_subset _ _) hB (fun p hp=>⟨(hcd p hp).1,(hcd p hp).2.1⟩)
     (fun p hp=>(hcd p hp).2.2.1) (fun p hp=>(hcd p hp).2.2.2)
    dsimp only at hcr
    let R:=P'.image fun p=>(p.1\p.2,p.2\p.1)
    have hpm:=z38 P' R (fun p hp=>⟨(hcd p hp).1,(hcd p hp).2.1⟩)
     (fun p hp=>Finset.mem_image_of_mem _ hp) hcr.1
    have hcp:(2:ℚ)^#(B.erase w)=(1 / 2:ℚ)*(2:ℚ)^#B:=by
     rw[card_erase_of_mem hwB];have h1B:1≤#B:=card_pos.mpr ⟨w,hwB⟩
     conv_rhs=>rw[show #B=(#B - 1)+1 by omega,pow_succ];ring
    have hRle: ∑ r∈R,z5 r≤2*bound:=by
     by_cases hoe:∃ r0∈R,r0.2=∅
     · rcases hoe with ⟨r0,hr0,he⟩
       have hq1:#r0.1=1:=by have:=hcr.2.2.1 r0 hr0;simp[he] at this;exact this
       rcases card_eq_one.mp hq1 with ⟨u,hu⟩;have hd:=hcr.2.1 r0 hr0;rw[hu,he,sum_singleton,sum_empty,sub_zero] at hd
       have h3B:3*w∈B:=hd ▸ Finset.mem_of_mem_erase ((hcr.1 r0 hr0).1 (hu ▸ by simp))
       have hcu:R={r0}:=z18 hcr.2.2.2 hr0 (Or.inr he);rw[hb_in h3B,hcu,sum_singleton]
       exact (z19 (k:=1) (by omega)).trans (by norm_num)
     · push Not at hoe;have h932:=(z33 (Nat.pos_of_ne_zero (NeZero.ne M)) (erase_subset _ _) hB j hcr.1 hcr.2.2.2 hcr.2.1
        (fun r hr=>⟨by have:=hcr.2.2.1 r hr;omega,card_pos.mpr (hoe r hr)⟩)).2
       by_cases h3B:3*w∈B
       · rw[hb_in h3B];linarith
       · rw[hb_out h3B];linarith
    rw[div_le_iff₀ (by positivity:(0:ℚ)<(2:ℚ)^#B)]
    have:(#(mkH w∩star (mkH w)):ℚ)≤(#P':ℚ):=by exact_mod_cast (hbu.trans hbx.symm.le)
    rw[hcp] at hpm
    have h2nn:(0:ℚ)≤(2:ℚ)^#B:=by positivity
    nlinarith [hpm,hRle,this,h2nn]
   have hcw:(#(mkH w∩star (mkH w)):ℚ) / (2:ℚ)^#B≤1 / 4:=by
    by_cases h3B:3*w∈B
    · exact hbt (1 / 4) (fun _ => rfl) (fun h=>absurd h3B h)
    · exact (hbt (9 / 64) (fun h=>absurd h h3B) (fun _ => rfl)).trans (by norm_num)
   have hcx:3*w∉B→(#(mkH w∩star (mkH w)):ℚ) / (2:ℚ)^#B≤9 / 64:=fun h=>
    hbt (9 / 64) (fun h' =>absurd h' h) (fun _ => rfl)
   have hcy:3*w∈B→∀ C⊆B.erase w,(C∩Uw).Nonempty→3*w∈C→
    (∑ x∈C,x - w,((#C+1:ℕ):ZMod 2))∈star (mkH w):=fun h3B C hCB _ h3C=>by
    have hda:3*w∈Uw:=has.mp h3B
    let D':=B\(insert w (C.erase (3*w)))
    refine mem_image.mpr ⟨(∑ x∈D',x - w,((#D' +1:ℕ):ZMod 2)),?_,?_⟩
    · refine mem_image.mpr ⟨D',mem_filter.mpr ⟨mem_powerset.mpr fun x hx=>
       mem_erase.mpr ⟨fun he=>(mem_sdiff.mp hx).2 (by simp[he]),(mem_sdiff.mp hx).1⟩,
       ⟨3*w,mem_inter.mpr ⟨mem_sdiff.mpr ⟨h3B,fun hm=>by
        simp only[mem_insert,mem_erase] at hm;rcases hm with h | ⟨h,_⟩
        · exact hw0 (j hwB l (by linear_combination h))
        · exact h rfl⟩,hda⟩⟩⟩,rfl⟩
    · have hdb:w∉C.erase (3*w):=fun h=>(mem_erase.mp (hCB (Finset.mem_of_mem_erase h))).1 rfl
      have hdc:insert w (C.erase (3*w))⊆B:=
       Finset.insert_subset hwB ((erase_subset _ _).trans (hCB.trans (erase_subset _ _)))
      have hc1:=card_sdiff_add_card_eq_card hdc;have hc2:=card_insert_of_notMem hdb;have hc3:=card_erase_of_mem h3C;have hs1:=Finset.sum_sdiff hdc (f:=id);dsimp[id] at hs1;have hs2:=sum_insert hdb (f:=id);dsimp[id] at hs2;have hs3:=Finset.add_sum_erase C id h3C;dsimp[id] at hs3
      refine Prod.ext (by dsimp only;linear_combination -hs1+hs2+hs3) ?_
      have hdh:#D' +#C=#B:=by
       have h3pos:=card_pos.mpr ⟨3*w,h3C⟩;have hD'_eq:#D' =#(B\insert w (C.erase (3*w))):=rfl;omega
      have hcz:((#D' +#C:ℕ):ZMod 2)=(#B:ZMod 2):=by rw[hdh]
      have h20:(2:ZMod 2)=0:=by decide
      push_cast at hcz ⊢;linear_combination -hcz - h20
   exact ⟨hwB,hw0,hUwc,has,hat,hbf,hbk,
    fun C D hC hD _ _ heq=>t C D (hC.trans (erase_subset _ _)) (hD.trans (erase_subset _ _))
     (by linear_combination congrArg Prod.fst heq) (by have:=congrArg Prod.snd heq;push_cast at this;linear_combination this),
    hcw,hcx,hcy⟩
  have hdj:∀ v z:ZMod M,v≠ z→3≤#(dom B (-v))→0∈dom B (-v)→3≤#(dom B (-z))→0∈dom B (-z)→
   v+z≠0∧
   (∀ C D:Finset (ZMod M),C⊆B.erase v→ D⊆B.erase z→
    (C∩(z1a B (-v)).erase v).Nonempty→(D∩(z1a B (-z)).erase z).Nonempty→
    (∑ x∈C,x - v,((#C+1:ℕ):ZMod 2))=(∑ x∈D,x - z,((#D+1:ℕ):ZMod 2))→
    #C=#D∧z∈C∧v∈D∧C\{z}⊆B\{v,z}∧D\{v}⊆B\{v,z}∧
     ∑ x∈C\{z},x - ∑ x∈D\{v},x=2*(v - z))∧
   ((#(mkH v∩mkH z):ℚ) / (2:ℚ)^#B<1 / 12)∧
   ((¬∃ x∈B\{v,z},∃ w∈B\{v,z},x - w=2*(v - z))→
    (#(mkH v∩mkH z):ℚ) / (2:ℚ)^#B≤67 / 1024):=by
   intro v z hne h3v h0v h3z h0z;have hdk:=hal v h3v h0v;have hdl:=hal z h3z h0z;have hvB:v∈B:=hdk.1;have hzB:z∈B:=hdl.1
   have hdo:v+z≠0:=fun h=>by
    rcases z3 hB j l l hvB hzB (by linear_combination -h) with ⟨h1,_⟩ | ⟨h1,_⟩
    · exact hdk.2.1 h1.symm
    · exact hdl.2.1 h1.symm
   have hdp:∀ C D:Finset (ZMod M),C⊆B.erase v→ D⊆B.erase z→
    (C∩(z1a B (-v)).erase v).Nonempty→(D∩(z1a B (-z)).erase z).Nonempty→
    (∑ x∈C,x - v,((#C+1:ℕ):ZMod 2))=(∑ x∈D,x - z,((#D+1:ℕ):ZMod 2))→
    #C=#D∧z∈C∧v∈D∧C\{z}⊆B\{v,z}∧D\{v}⊆B\{v,z}∧
     ∑ x∈C\{z},x - ∑ x∈D\{v},x=2*(v - z):=by
    intro C D hCB hDB hCU hDU heq
    have haw: ∑ x∈C,x+z= ∑ x∈D,x+v:=by linear_combination congrArg Prod.fst heq
    have hba:(#C+1) % 2=(#D+1) % 2:=by
     have:=congrArg Prod.snd heq;dsimp only at this
     rw[← ZMod.val_natCast (n:=2) (#C+1),← ZMod.val_natCast (n:=2) (#D+1),this]
    have hdq:#C=#D:=by
     rcases lt_trichotomy #C #D with hlt | he | hgt
     · exfalso
       rcases hae v C hCB hCU with ⟨m,⟨x,hxB,hm2⟩,hmc,hms⟩
       let m':ZMod M→ℕ:=fun u=>m u+if u=z then 1 else 0
       exact z35 hB l (hDB.trans (erase_subset _ _)) m' x hxB (by dsimp[m'];omega)
        (by rw[show ∑ u∈B,m' u=_ from sum_add_distrib,show ∑ u∈B,(if u=z then 1 else 0)=1 by simp[hzB]];omega)
        (by have: ∑ u∈B,(m' u:ZMod M)*u= ∑ u∈B,(m u:ZMod M)*u+ ∑ u∈B,if u=z then u else 0:=by
             rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m'];push_cast;split_ifs <;> ring
            rw[this,hms,show ∑ u∈B,(if u=z then u else 0)=z by simp[hzB]];linear_combination haw)
     · exact he
     · exfalso
       rcases hae z D hDB hDU with ⟨m,⟨x,hxB,hm2⟩,hmc,hms⟩
       let m':ZMod M→ℕ:=fun u=>m u+if u=v then 1 else 0
       exact z35 hB l (hCB.trans (erase_subset _ _)) m' x hxB (by dsimp[m'];omega)
        (by rw[show ∑ u∈B,m' u=_ from sum_add_distrib,show ∑ u∈B,(if u=v then 1 else 0)=1 by simp[hvB]];omega)
        (by have: ∑ u∈B,(m' u:ZMod M)*u= ∑ u∈B,(m u:ZMod M)*u+ ∑ u∈B,if u=v then u else 0:=by
             rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m'];push_cast;split_ifs <;> ring
            rw[this,hms,show ∑ u∈B,(if u=v then u else 0)=v by simp[hvB]];linear_combination -haw)
    have hzC:z∈C:=by
     by_contra hnz
     let m:ZMod M→ℕ:=fun u=>(if u∈D then 1 else 0)+(if u=v then 1 else 0)
     have hmc: ∑ u∈B,m u=#(insert z C):=by
      rw[show ∑ u∈B,m u=_ from sum_add_distrib,z36 (hDB.trans (erase_subset _ _)),
       show ∑ u∈B,(if u=v then 1 else 0)=1 by simp[hvB],card_insert_of_notMem hnz];omega
     have hms: ∑ u∈B,(m u:ZMod M)*u= ∑ u∈insert z C,u:=by
      have: ∑ u∈B,(m u:ZMod M)*u=(∑ u∈B,((if u∈D then 1 else 0:ℕ):ZMod M)*u)+ ∑ u∈B,if u=v then u else 0:=by
       rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m];push_cast;split_ifs <;> ring
      rw[this,z37 (hDB.trans (erase_subset _ _)),show ∑ u∈B,(if u=v then u else 0)=v by simp[hvB],sum_insert hnz];linear_combination -haw
     have hdu:=z2 hB (Finset.insert_subset hzB (hCB.trans (erase_subset _ _))) m hmc hms z hzB;have hzD:z∉D:=fun h=>(mem_erase.mp (hDB h)).1 rfl;dsimp[m] at hdu;simp[hzD,hne.symm] at hdu
    have hvD:v∈D:=by
     by_contra hnv
     let m:ZMod M→ℕ:=fun u=>(if u∈C then 1 else 0)+(if u=z then 1 else 0)
     have hmc: ∑ u∈B,m u=#(insert v D):=by
      rw[show ∑ u∈B,m u=_ from sum_add_distrib,z36 (hCB.trans (erase_subset _ _)),
       show ∑ u∈B,(if u=z then 1 else 0)=1 by simp[hzB],card_insert_of_notMem hnv];omega
     have hms: ∑ u∈B,(m u:ZMod M)*u= ∑ u∈insert v D,u:=by
      have: ∑ u∈B,(m u:ZMod M)*u=(∑ u∈B,((if u∈C then 1 else 0:ℕ):ZMod M)*u)+ ∑ u∈B,if u=z then u else 0:=by
       rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m];push_cast;split_ifs <;> ring
      rw[this,z37 (hCB.trans (erase_subset _ _)),show ∑ u∈B,(if u=z then u else 0)=z by simp[hzB],sum_insert hnv];linear_combination haw
     have hdu:=z2 hB (Finset.insert_subset hvB (hDB.trans (erase_subset _ _))) m hmc hms v hvB;have hvC:v∉C:=fun h=>(mem_erase.mp (hCB h)).1 rfl;dsimp[m] at hdu;simp[hvC,hne] at hdu
    have hC':C\{z}⊆B\{v,z}:=fun u hu=>by
     have ⟨h1,h2⟩:=mem_sdiff.mp hu
     exact mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (hCB h1),by simp[(mem_erase.mp (hCB h1)).1,by simpa using h2]⟩
    have hD':D\{v}⊆B\{v,z}:=fun u hu=>by
     have ⟨h1,h2⟩:=mem_sdiff.mp hu
     exact mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (hDB h1),by simp[by simpa using h2,(mem_erase.mp (hDB h1)).1]⟩
    have hs1:=Finset.sum_sdiff (singleton_subset_iff.mpr hzC) (f:=id);have hs2:=Finset.sum_sdiff (singleton_subset_iff.mpr hvD) (f:=id);rw[sum_singleton] at hs1 hs2;dsimp[id] at hs1 hs2
    exact ⟨hdq,hzC,hvD,hC',hD',by linear_combination haw+hs1 - hs2⟩
   let E:=B\{v,z}
   let P:=((B.erase v).powerset.filter fun C=>(C∩(z1a B (-v)).erase v).Nonempty).biUnion fun C=>
    ((B.erase z).powerset.filter fun D=>(D∩(z1a B (-z)).erase z).Nonempty∧
     (∑ x∈C,x - v,((#C+1:ℕ):ZMod 2))=(∑ x∈D,x - z,((#D+1:ℕ):ZMod 2))).image fun D=>(C\{z},D\{v})
   have heb:#(mkH v∩mkH z)≤#P:=by
    have hbw:mkH v∩mkH z⊆P.image (fun p=>(∑ x∈p.1,x+z - v,((#p.1+2:ℕ):ZMod 2))):=fun q hq=>by
     have ⟨h1,h2⟩:=mem_inter.mp hq;rcases mem_image.mp h1 with ⟨C,hCf,rfl⟩;rcases mem_image.mp h2 with ⟨D,hDf,heq⟩;have hd:=hdp C D (mem_powerset.mp (mem_filter.mp hCf).1)
      (mem_powerset.mp (mem_filter.mp hDf).1) (mem_filter.mp hCf).2 (mem_filter.mp hDf).2 heq.symm
     have hs:=Finset.sum_sdiff (singleton_subset_iff.mpr hd.2.1) (f:=id);rw[sum_singleton] at hs;dsimp[id] at hs;have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hd.2.1);rw[card_singleton] at hc;refine mem_image.mpr ⟨(C\{z},D\{v}),mem_biUnion.mpr ⟨C,hCf,
      mem_image.mpr ⟨D,mem_filter.mpr ⟨(mem_filter.mp hDf).1,(mem_filter.mp hDf).2,heq.symm⟩,rfl⟩⟩,
      Prod.ext (by dsimp only;linear_combination hs) (by dsimp only;congr 1;omega)⟩
    exact (card_le_card hbw).trans Finset.card_image_le
   have hec:∀ p∈P,p.1⊆E∧p.2⊆E∧ ∑ x∈p.1,x - ∑ x∈p.2,x=2*(v - z)∧(#p.1:ℤ) - #p.2=0:=fun p hp=>by
    rcases mem_biUnion.mp hp with ⟨C,hCf,hD' ⟩;rcases mem_image.mp hD' with ⟨D,hDf,rfl⟩;have hd:=hdp C D (mem_powerset.mp (mem_filter.mp hCf).1)
     (mem_powerset.mp (mem_filter.mp hDf).1) (mem_filter.mp hCf).2 (mem_filter.mp hDf).2.1 (mem_filter.mp hDf).2.2
    have hc1:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hd.2.1);have hc2:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hd.2.2.1);rw[card_singleton] at hc1 hc2
    exact ⟨hd.2.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2,by dsimp only;omega⟩
   have hcr:=z39 sdiff_subset hB (fun p hp=>⟨(hec p hp).1,(hec p hp).2.1⟩)
    (fun p hp=>(hec p hp).2.2.1) (fun p hp=>(hec p hp).2.2.2)
   dsimp only at hcr
   let R:=P.image fun p=>(p.1\p.2,p.2\p.1)
   have hed:2*(v - z)≠0:=fun h=>hne (j hvB hzB (by linear_combination h))
   have hee:∀ r∈R,#r.1=#r.2∧1≤#r.1:=fun r hr=>by
    have hg:=hcr.2.2.1 r hr
    have hef:1≤#r.1:=by
     by_contra h0';have h10:#r.1=0:=by omega
     have h20:#r.2=0:=by omega
     have hd:=hcr.2.1 r hr;rw[card_eq_zero.mp h10,card_eq_zero.mp h20,sum_empty,sub_self] at hd;exact hed hd.symm
    exact ⟨by omega,hef⟩
   have hpm:=z38 P R (fun p hp=>⟨(hec p hp).1,(hec p hp).2.1⟩)
    (fun p hp=>Finset.mem_image_of_mem _ hp) hcr.1
   have heh:(2:ℚ)^#E=(1 / 4:ℚ)*(2:ℚ)^#B:=by
    have hei:({v,z}:Finset (ZMod M))⊆B:=fun u hu=>by
     simp only[mem_insert,mem_singleton] at hu;rcases hu with rfl | rfl
     · exact hvB
     · exact hzB
    have hc:=card_sdiff_add_card_eq_card hei;rw[Finset.card_pair hne] at hc;change #E+2=#B at hc
    rw[show #B=#E+2 by omega,pow_add];ring
   have hJ_le_R:(#(mkH v∩mkH z):ℚ) / (2:ℚ)^#B≤(1 / 4:ℚ)* ∑ r∈R,z5 r:=by
    rw[div_le_iff₀ (by positivity:(0:ℚ)<(2:ℚ)^#B)]
    have:(#(mkH v∩mkH z):ℚ)≤(#P:ℚ):=by exact_mod_cast heb
    rw[heh] at hpm;nlinarith
   refine ⟨hdo,hdp,?_,fun hno1=>?_⟩
   · have hlt:=z31 (Nat.pos_of_ne_zero (NeZero.ne M)) sdiff_subset hB j hcr.1 hcr.2.2.2 hcr.2.1 hee;linarith
   · have hek:∀ r∈R,#r.1=#r.2∧2≤#r.1:=fun r hr=>by
      refine ⟨(hee r hr).1,?_⟩
      by_contra hlt;have h1:#r.1=1:=by have:=(hee r hr).2;omega
      have h2:#r.2=1:=by have:=(hee r hr).1;omega
      rcases card_eq_one.mp h1 with ⟨x,hx⟩;rcases card_eq_one.mp h2 with ⟨w,hw⟩;have hd:=hcr.2.1 r hr;rw[hx,hw,sum_singleton,sum_singleton] at hd
      exact hno1 ⟨x,(hcr.1 r hr).1 (hx ▸ by simp),w,(hcr.1 r hr).2.1 (hw ▸ by simp),hd⟩
     have hB0:=z32 (Nat.pos_of_ne_zero (NeZero.ne M)) sdiff_subset hB j hcr.1 hcr.2.2.2 hcr.2.1 hek;linarith
  exact ⟨hB,l,hac,hal,hdj⟩
 have hel:0< M:=Nat.pos_of_ne_zero (NeZero.ne M);have hem:∀ (B:Finset (ZMod M)) (X:Finset (ZMod M×ZMod 2)),#B=#A→
  Disjoint X (B.powerset.image fun C=>(∑ x∈C,x,(#C:ZMod 2)))→
  #(B.powerset.image fun C=>(∑ x∈C,x,(#C:ZMod 2)))=2^#B→
  (#X:ℚ) / (2:ℚ)^#B<1:=by
  intro B X hBc hdis hBsc
  have haw:#X+2^#B≤2*M:=by
   rw[← hBsc,← card_union_of_disjoint hdis]
   calc #(X∪_)≤#(Finset.univ:Finset (ZMod M×ZMod 2)):=Finset.card_le_univ _
     _ = 2*M:=by simp[Fintype.card_prod,ZMod.card,mul_comm]
  have hen:#X<2^#B:=by rw[hBc] at haw ⊢;omega
  rw[div_lt_one (by positivity:(0:ℚ)<(2:ℚ)^#B)];exact_mod_cast hen
 have heo:∀ (x0 c:ZMod M),dom (A.image (·+(-x0))) (c - x0)=(dom A c).image (·+(-x0)):=by
  intro x0 c;have h:=z1c A c (-x0);rwa [← sub_eq_add_neg] at h
 have hep:∀ (x0 c:ZMod M),x0∈dom A c→(0:ZMod M)∈dom (A.image (·+(-x0))) (-(x0 - c)):=by
  intro x0 c hx
  have h1:-(x0 - c)=c - x0:=by ring
  rw[h1,heo];exact mem_image.mpr ⟨x0,hx,by simp⟩
 have her:∀ (x0 c:ZMod M),#(dom (A.image (·+(-x0))) (-(x0 - c)))=#(dom A c):=by
  intro x0 c;rw[show -(x0 - c)=c - x0 by ring,heo];exact card_image_of_injective _ (add_left_injective (-x0))
 have hes:∀ (x0:ZMod M),∀ c:ZMod M,∀ x∈dom (A.image (·+(-x0))) c,
  ¬(2*x - c∈dom (A.image (·+(-x0))) c∧4*x - 3*c∈dom (A.image (·+(-x0))) c∧
   8*x - 7*c∈A.image (·+(-x0))∧4*x - 3*c≠ x∧8*x - 7*c≠ x):=by
  intro x0 c x hx ⟨h1,h2,h3,hne4,hne8⟩
  have het:∀ y:ZMod M,y∈A.image (·+(-x0))→ y+x0∈A:=fun y hy=>by
   rcases mem_image.mp hy with ⟨a,ha,rfl⟩;simpa using ha
  have heu:∀ y:ZMod M,y∈dom (A.image (·+(-x0))) c→ y+x0∈dom A (c+x0):=fun y hy=>by
   have ⟨hyA,hy2⟩:=mem_filter.mp hy
   exact mem_filter.mpr ⟨het y hyA,by convert het (2*y - c) hy2 using 1;ring⟩
  exact hno4 (c+x0) (x+x0) (heu x hx)
   ⟨by convert heu (2*x - c) h1 using 1;ring,
    by convert heu (4*x - 3*c) h2 using 1;ring,
    by convert het (8*x - 7*c) h3 using 1;ring,
    fun he=>hne4 (by linear_combination he),
    fun he=>hne8 (by linear_combination he)⟩
 constructor
 ·
  intro x0 hx0
  by_contra hgt;have h4:4≤#((Finset.univ:Finset (ZMod M)).filter fun c=>3≤#(dom A c)∧x0∈dom A c):=by omega
  rcases Finset.exists_subset_card_eq h4 with ⟨T,hTS,hTc⟩
  rcases Finset.card_eq_four.mp (by omega:#T=4) with ⟨c1,c2,c3,c4,h12,h13,h14,h23,h24,h34,hTeq⟩;have hm:=fun c (hc:c∈T)=>(mem_filter.mp (hTS hc)).2
  have hm1:=hm c1 (hTeq ▸ by simp);have hm2:=hm c2 (hTeq ▸ by simp)
  have hm3:=hm c3 (hTeq ▸ by simp);have hm4:=hm c4 (hTeq ▸ by simp)
  have hs:=e x0 hx0;dsimp only at hs;obtain ⟨hB,l,hBsc,hal,hdj⟩:=hs
  set B:=A.image (·+(-x0))
  set mkH:ZMod M→ Finset (ZMod M×ZMod 2):=fun w=>
   let Uw:=(z1a B (-w)).erase w
   ((B.erase w).powerset.filter fun C=>(C∩Uw).Nonempty).image fun C=>(∑ x∈C,x - w,((#C+1:ℕ):ZMod 2))
  set Bset:Finset (ZMod M×ZMod 2):=B.powerset.image fun C=>(∑ x∈C,x,(#C:ZMod 2))
  have o:#B=#A:=card_image_of_injective A (add_left_injective (-x0))
  let w1:=x0 - c1;let w2:=x0 - c2;let w3:=x0 - c3;let w4:=x0 - c4
  have hez:3≤#(dom B (-w1)):=by rw[her];exact hm1.1
  have hfa:3≤#(dom B (-w2)):=by rw[her];exact hm2.1
  have hfb:3≤#(dom B (-w3)):=by rw[her];exact hm3.1
  have hfc:3≤#(dom B (-w4)):=by rw[her];exact hm4.1
  have hfd:(0:ZMod M)∈dom B (-w1):=hep x0 c1 hm1.2;have hfe:(0:ZMod M)∈dom B (-w2):=hep x0 c2 hm2.2;have hff:(0:ZMod M)∈dom B (-w3):=hep x0 c3 hm3.2;have hfg:(0:ZMod M)∈dom B (-w4):=hep x0 c4 hm4.2
  have hfh:∀ a b:ZMod M,a≠ b→ x0 - a≠ x0 - b:=fun a b h he=>h (by linear_combination -he)
  have hfi:∀ w:ZMod M,3≤#(dom B (-w))→0∈dom B (-w)→(3 / 8:ℚ)≤(#(mkH w):ℚ) / (2:ℚ)^#B:=by
   intro w h3 h0;have hi:=hal w h3 h0
   have hu2:2≤#((z1a B (-w)).erase w):=by omega
   have hfk:(1 / 2:ℚ)^#((z1a B (-w)).erase w)≤(1 / 2:ℚ)^2:=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hu2
   rw[hi.2.2.2.2.2.2.1];norm_num at hfk ⊢;linarith
  have hH1:=hfi w1 hez hfd;have hH2:=hfi w2 hfa hfe;have hH3:=hfi w3 hfb hff;have hH4:=hfi w4 hfc hfg;have hJ12:=(hdj w1 w2 (hfh _ _ h12) hez hfd hfa hfe).2.2.1;have hJ13:=(hdj w1 w3 (hfh _ _ h13) hez hfd hfb hff).2.2.1;have hJ14:=(hdj w1 w4 (hfh _ _ h14) hez hfd hfc hfg).2.2.1;have hJ23:=(hdj w2 w3 (hfh _ _ h23) hfa hfe hfb hff).2.2.1;have hJ24:=(hdj w2 w4 (hfh _ _ h24) hfa hfe hfc hfg).2.2.1;have hJ34:=(hdj w3 w4 (hfh _ _ h34) hfb hff hfc hfg).2.2.1;have hfl:Disjoint (mkH w1∪mkH w2∪mkH w3∪mkH w4) Bset:=
   Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
    ⟨(hal w1 hez hfd).2.2.2.2.1,(hal w2 hfa hfe).2.2.2.2.1⟩,
    (hal w3 hfb hff).2.2.2.2.1⟩,(hal w4 hfc hfg).2.2.2.2.1⟩
  have hfm:=hem B (mkH w1∪mkH w2∪mkH w3∪mkH w4) o hfl hBsc;have hfn:∀ (X1 X2 X3 X4:Finset (ZMod M×ZMod 2)),
   #X1+#X2+#X3+#X4≤#(X1∪X2∪X3∪X4)+#(X1∩X2)+#(X1∩X3)+#(X1∩X4)+
    #(X2∩X3)+#(X2∩X4)+#(X3∩X4):=fun X1 X2 X3 X4=>by
   have u1:=Finset.card_union_add_card_inter X1 X2;have u2:=Finset.card_union_add_card_inter (X1∪X2) X3;have u3:=Finset.card_union_add_card_inter (X1∪X2∪X3) X4
   have i2:#((X1∪X2)∩X3)≤#(X1∩X3)+#(X2∩X3):=by
    rw[Finset.union_inter_distrib_right];exact card_union_le _ _
   have i3:#((X1∪X2∪X3)∩X4)≤#(X1∩X4)+#(X2∩X4)+#(X3∩X4):=by
    rw[Finset.union_inter_distrib_right,Finset.union_inter_distrib_right];exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
   omega
  have hie:((#(mkH w1)+#(mkH w2)+#(mkH w3)+#(mkH w4):ℕ):ℚ)≤
   ((#(mkH w1∪mkH w2∪mkH w3∪mkH w4)+#(mkH w1∩mkH w2)+#(mkH w1∩mkH w3)+#(mkH w1∩mkH w4)+
    #(mkH w2∩mkH w3)+#(mkH w2∩mkH w4)+#(mkH w3∩mkH w4):ℕ):ℚ):=by
   exact_mod_cast hfn (mkH w1) (mkH w2) (mkH w3) (mkH w4)
  push_cast at hie
  have hef:(0:ℚ)<(2:ℚ)^#B:=by positivity
  have hfp:=div_le_div_of_nonneg_right hie hef.le;simp only[add_div] at hfp;linarith
 ·
  intro c1 c2 hc12 h4c1 h3c2;refine disjoint_left.mpr fun x0 hx1 hx2=>?_;have hx0A:x0∈A:=(mem_filter.mp hx1).1;have hs:=e x0 hx0A;dsimp only at hs;obtain ⟨hB,l,hBsc,hal,hdj⟩:=hs
  set B:=A.image (·+(-x0))
  have o:#B=#A:=card_image_of_injective A (add_left_injective (-x0));have j:Set.InjOn (fun x:ZMod M=>2*x) B:=z1e (-x0) hir
  set mkH:ZMod M→ Finset (ZMod M×ZMod 2):=fun w=>
   let Uw:=(z1a B (-w)).erase w
   ((B.erase w).powerset.filter fun C=>(C∩Uw).Nonempty).image fun C=>(∑ x∈C,x - w,((#C+1:ℕ):ZMod 2))
  set star:Finset (ZMod M×ZMod 2)→ Finset (ZMod M×ZMod 2):=fun X=>
   X.image fun p=>((∑ x∈B,x) - p.1,(#B:ZMod 2) - p.2)
  set Bset:Finset (ZMod M×ZMod 2):=B.powerset.image fun C=>(∑ x∈C,x,(#C:ZMod 2))
  have hfr:Function.Injective (fun p:ZMod M×ZMod 2=>((∑ x∈B,x) - p.1,(#B:ZMod 2) - p.2)):=
   fun a b h=>Prod.ext (by linear_combination -(congrArg Prod.fst h)) (by linear_combination -(congrArg Prod.snd h))
  have hak:∀ X,#(star X)=#X:=fun X=>card_image_of_injective X hfr;have hfs:∀ X Y,star (X∩Y)=star X∩star Y:=fun X Y=>Finset.image_inter _ _ hfr
  have hai:∀ X,star (star X)=X:=fun X=>by
   ext p;simp only[star,mem_image];constructor
   · rintro ⟨q,⟨r,hr,rfl⟩,h⟩
     have:r=p:=Prod.ext (by linear_combination congrArg Prod.fst h) (by linear_combination congrArg Prod.snd h)
     rwa [← this]
   · intro hp;exact ⟨((∑ x∈B,x) - p.1,(#B:ZMod 2) - p.2),⟨p,hp,rfl⟩,Prod.ext (by ring) (by ring)⟩
  have hft:∀ v z:ZMod M,v≠ z→
   ((4≤#(dom B (-v))∧3≤#(dom B (-z)))∨(3≤#(dom B (-v))∧4≤#(dom B (-z))))→
   0∈dom B (-v)→0∈dom B (-z)→
   (13 / 8:ℚ)<1+(2:ℚ)*(#(mkH v∩mkH z):ℚ) / (2:ℚ)^#B+
    (#(mkH v∩star (mkH v)):ℚ) / (2:ℚ)^#B+
    (#(mkH z∩star (mkH z)):ℚ) / (2:ℚ)^#B+
    (2:ℚ)*(#((mkH v∩star (mkH z))\star (mkH v)):ℚ) / (2:ℚ)^#B:=by
   intro v z hne hsz h0v h0z
   have hvi:=hal v (by omega) h0v;have hzi:=hal z (by omega) h0z
   have hfw:(13 / 8:ℚ)≤2*((#(mkH v):ℚ) / (2:ℚ)^#B)+2*((#(mkH z):ℚ) / (2:ℚ)^#B):=by
    rcases hsz with ⟨h4v,h3z⟩ | ⟨h3v,h4z⟩
    · have hbv:(7 / 16:ℚ)≤(#(mkH v):ℚ) / (2:ℚ)^#B:=by
       have hfk:(1 / 2:ℚ)^#((z1a B (-v)).erase v)≤(1 / 2:ℚ)^3:=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
       rw[hvi.2.2.2.2.2.2.1];norm_num at hfk ⊢;linarith
      have hbz:(3 / 8:ℚ)≤(#(mkH z):ℚ) / (2:ℚ)^#B:=by
       have hfk:(1 / 2:ℚ)^#((z1a B (-z)).erase z)≤(1 / 2:ℚ)^2:=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
       rw[hzi.2.2.2.2.2.2.1];norm_num at hfk ⊢;linarith
      linarith
    · have hbv:(3 / 8:ℚ)≤(#(mkH v):ℚ) / (2:ℚ)^#B:=by
       have hfk:(1 / 2:ℚ)^#((z1a B (-v)).erase v)≤(1 / 2:ℚ)^2:=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
       rw[hvi.2.2.2.2.2.2.1];norm_num at hfk ⊢;linarith
      have hbz:(7 / 16:ℚ)≤(#(mkH z):ℚ) / (2:ℚ)^#B:=by
       have hfk:(1 / 2:ℚ)^#((z1a B (-z)).erase z)≤(1 / 2:ℚ)^3:=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
       rw[hzi.2.2.2.2.2.2.1];norm_num at hfk ⊢;linarith
      linarith
   let U1:=mkH v∪star (mkH v);let U2:=mkH z∪star (mkH z)
   have hfl:Disjoint (U1∪U2) Bset:=Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hvi.2.2.2.2.1,hvi.2.2.2.2.2.1⟩,
     Finset.disjoint_union_left.mpr ⟨hzi.2.2.2.2.1,hzi.2.2.2.2.2.1⟩⟩
   have hfm:=hem B (U1∪U2) o hfl hBsc;have hu1:=Finset.card_union_add_card_inter (mkH v) (star (mkH v));have hu2:=Finset.card_union_add_card_inter (mkH z) (star (mkH z));have hu:=Finset.card_union_add_card_inter U1 U2;rw[hak] at hu1 hu2;have hga:U1∩U2⊆(mkH v∩mkH z)∪(star (mkH v)∩star (mkH z))∪
    ((mkH v∩star (mkH z))\star (mkH v))∪((star (mkH v)∩mkH z)\mkH v):=by
    intro p hp;have ⟨h1,h2⟩:=mem_inter.mp hp;rcases mem_union.mp h1 with hv | hsv <;> rcases mem_union.mp h2 with hz | hsz
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_inter.mpr ⟨hv,hz⟩)))
    · by_cases hs':p∈star (mkH v)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_inter.mpr ⟨hs',hsz⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv,hsz⟩,hs' ⟩))
    · by_cases hv':p∈mkH v
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_inter.mpr ⟨hv',hz⟩)))
      · exact Finset.mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hsv,hz⟩,hv' ⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_inter.mpr ⟨hsv,hsz⟩)))
   have hc_s1:#(star (mkH v)∩star (mkH z))=#(mkH v∩mkH z):=by rw[← hfs,hak]
   have hc_s2:#((star (mkH v)∩mkH z)\mkH v)=#((mkH v∩star (mkH z))\star (mkH v)):=by
    have heq:star ((mkH v∩star (mkH z))\star (mkH v))=(star (mkH v)∩mkH z)\mkH v:=by
     rw[Finset.sdiff_eq_inter_compl,Finset.sdiff_eq_inter_compl];ext p;simp only[star,mem_image,mem_inter,Finset.mem_compl];constructor
     · rintro ⟨q,⟨⟨hqv,hqsz⟩,hqnsv⟩,rfl⟩;refine ⟨⟨⟨q,hqv,rfl⟩,?_⟩,fun hmv=>?_⟩
       · rcases hqsz with ⟨r,hrz,hreq⟩
         have:r=((∑ x∈B,x) - q.1,(#B:ZMod 2) - q.2):=Prod.ext (by have:=congrArg Prod.fst hreq;dsimp only at this;linear_combination -this)
          (by have:=congrArg Prod.snd hreq;dsimp only at this;linear_combination -this)
         rwa [← this]
       · exact hqnsv ⟨((∑ x∈B,x) - q.1,(#B:ZMod 2) - q.2),hmv,Prod.ext (by dsimp only;ring) (by dsimp only;ring)⟩
     · rintro ⟨⟨⟨q,hqv,rfl⟩,hz' ⟩,hnsv⟩
       refine ⟨q,⟨⟨hqv,⟨_,hz',Prod.ext (by dsimp only;ring) (by dsimp only;ring)⟩⟩,fun hs' =>?_⟩,rfl⟩;rcases hs' with ⟨r,hrv,hreq⟩
       exact hnsv (by
        have:r=((∑ x∈B,x) - q.1,(#B:ZMod 2) - q.2):=Prod.ext (by have:=congrArg Prod.fst hreq;dsimp only at this;linear_combination -this)
         (by have:=congrArg Prod.snd hreq;dsimp only at this;linear_combination -this)
        rwa [← this])
    rw[← heq,hak]
   have hU_inter:#(U1∩U2)≤2*#(mkH v∩mkH z)+2*#((mkH v∩star (mkH z))\star (mkH v)):=by
    have h1:=(card_le_card hga).trans (card_union_le _ _);have h2:=card_union_le ((mkH v∩mkH z)∪(star (mkH v)∩star (mkH z))) ((mkH v∩star (mkH z))\star (mkH v));have h3:=card_union_le (mkH v∩mkH z) (star (mkH v)∩star (mkH z));omega
   have hgc:2*#(mkH v)+2*#(mkH z)≤#(U1∪U2)+2*#(mkH v∩mkH z)+
    #(mkH v∩star (mkH v))+#(mkH z∩star (mkH z))+2*#((mkH v∩star (mkH z))\star (mkH v)):=by
    have hu1':#U1+#(mkH v∩star (mkH v))=#(mkH v)+#(mkH v):=hu1;have hu2':#U2+#(mkH z∩star (mkH z))=#(mkH z)+#(mkH z):=hu2;omega
   have hgd:((2*#(mkH v)+2*#(mkH z):ℕ):ℚ)≤
    ((#(U1∪U2)+2*#(mkH v∩mkH z)+#(mkH v∩star (mkH v))+#(mkH z∩star (mkH z))+
     2*#((mkH v∩star (mkH z))\star (mkH v)):ℕ):ℚ):=by exact_mod_cast hgc
   push_cast at hgd
   have hfp:=div_le_div_of_nonneg_right hgd (by positivity:(0:ℚ)≤(2:ℚ)^#B)
   simp only[add_div,mul_div_assoc] at hfp;have hge:2*((#(mkH v):ℚ) / (2:ℚ)^#B)+2*((#(mkH z):ℚ) / (2:ℚ)^#B)≤
    (#(U1∪U2):ℚ) / (2:ℚ)^#B+2*((#(mkH v∩mkH z):ℚ) / (2:ℚ)^#B)+
    (#(mkH v∩star (mkH v)):ℚ) / (2:ℚ)^#B+(#(mkH z∩star (mkH z)):ℚ) / (2:ℚ)^#B+
    2*((#((mkH v∩star (mkH z))\star (mkH v)):ℚ) / (2:ℚ)^#B):=hfp
   have hgf:(2:ℚ)*(#(mkH v∩mkH z):ℚ) / (2:ℚ)^#B=2*((#(mkH v∩mkH z):ℚ) / (2:ℚ)^#B):=mul_div_assoc _ _ _;have hgg:(2:ℚ)*(#((mkH v∩star (mkH z))\star (mkH v)):ℚ) / (2:ℚ)^#B=2*((#((mkH v∩star (mkH z))\star (mkH v)):ℚ) / (2:ℚ)^#B):=mul_div_assoc _ _ _;linarith [hfw,hge,hfm,hgf,hgg]
  have hgh:∀ (v z:ZMod M),v≠ z→3≤#(dom B (-v))→0∈dom B (-v)→
   3≤#(dom B (-z))→0∈dom B (-z)→
   ∀ (skip3v:Bool),(skip3v=true→3*v∈B)→
   let E:=B\{v,z}
   let X:=if skip3v then (mkH v∩star (mkH z))\star (mkH v) else mkH v∩star (mkH z)
   ∃ (P:Finset (Finset (ZMod M)×Finset (ZMod M))),
    #X≤#P∧
    (∀ p∈P,p.1⊆E∧p.2⊆E∧
     ((#p.1=#p.2+1∧ ∑ x∈p.1,x - ∑ x∈p.2,x=2*v+z∧3*v∉B)∨
      (#p.1=#p.2+1∧ ∑ x∈p.1,x - ∑ x∈p.2,x=v+2*z∧3*z∉B)∨
      (#p.1=#p.2+2∧ ∑ x∈p.1,x - ∑ x∈p.2,x=2*v+2*z∧3*v∉B∧3*z∉B))∧
     (skip3v=true→3*v∉p.1))∧
    (∀ p1∈P,∀ p2∈P,(p1.1\p1.2,p1.2\p1.1)≠(p2.1\p2.2,p2.2\p2.1)→
     ((p1.1\p1.2)∩(p2.2\p2.1)).Nonempty∧((p2.1\p2.2)∩(p1.2\p1.1)).Nonempty)∧
    (∀ p1∈P,∀ p2∈P,(p1.1\p1.2,p1.2\p1.1)=(p2.1\p2.2,p2.2\p2.1)→ p1.1∩p1.2=p2.1∩p2.2→ p1=p2):=by
   intro v z hne h3v h0v h3z h0z skip3v hskip;have hvi:=hal v h3v h0v;have hzi:=hal z h3z h0z;have hvB:=hvi.1;have hzB:=hzi.1
   set E:=B\{v,z}
   set X:=if skip3v then (mkH v∩star (mkH z))\star (mkH v) else mkH v∩star (mkH z)
   have hgi:∀ w:ZMod M,∀ C:Finset (ZMod M),C⊆B.erase w→(C∩(z1a B (-w)).erase w).Nonempty→
    ∃ m:ZMod M→ℕ,(∃ x∈B,2≤ m x)∧ ∑ z∈B,m z=#C+1∧ ∑ z∈B,(m z:ZMod M)*z= ∑ z∈C,z - w:=by
    intro w C hCB ⟨u,hu⟩;have ⟨huC,huU⟩:=mem_inter.mp hu;rcases mem_image.mp (mem_erase.mp huU).2 with ⟨x,hxD,hxu⟩;have hxB:x∈B:=(mem_filter.mp hxD).1
    have h2x:2*x+w=u:=by linear_combination hxu
    refine ⟨fun z=>(if z∈C.erase u then 1 else 0)+(if z=x then 2 else 0),⟨x,hxB,by simp⟩,?_,?_⟩
    · rw[sum_add_distrib,z36 ((erase_subset _ _).trans (hCB.trans (erase_subset _ _))),
       show ∑ z∈B,(if z=x then 2 else 0)=2 by simp[hxB],card_erase_of_mem huC]
      have:=card_pos.mpr ⟨u,huC⟩;omega
    · have hrw: ∑ z∈B,(((if z∈C.erase u then 1 else 0)+(if z=x then 2 else 0):ℕ):ZMod M)*z=
       (∑ z∈B,((if z∈C.erase u then 1 else 0:ℕ):ZMod M)*z)+
       ∑ z∈B,if z=x then (2:ZMod M)*z else 0:=by
       rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by push_cast;split_ifs <;> ring
      rw[hrw,z37 ((erase_subset _ _).trans (hCB.trans (erase_subset _ _))),
       show ∑ z∈B,(if z=x then (2:ZMod M)*z else 0)=2*x by simp[hxB]]
      have hs:=Finset.add_sum_erase C id huC;dsimp[id] at hs;linear_combination hs+h2x
   have hgj:∀ (C D:Finset (ZMod M)),C⊆B.erase v→ D⊆B.erase z→
    (C∩(z1a B (-v)).erase v).Nonempty→(D∩(z1a B (-z)).erase z).Nonempty→
    (∑ x∈C,x - v,((#C+1:ℕ):ZMod 2))=
     ((∑ x∈B,x) - (∑ x∈D,x - z),(#B:ZMod 2) - ((#D+1:ℕ):ZMod 2))→
    let D':=B\D;
    #C=#D' ∧z∈D' ∧v∉C∧ ∑ x∈C,x - ∑ x∈D',x=v+z∧
    ((v∈D' ∧z∈C)∨(v∉D' ∧z∉C)∨(v∈D' ∧z∉C)):=by
    intro C D hCB hDB hCU hDU heq
    have haw: ∑ x∈C,x+ ∑ x∈D,x= ∑ x∈B,x+v+z:=by linear_combination congrArg Prod.fst heq
    have hax:((#C+#D:ℕ):ZMod 2)=(#B:ZMod 2):=by
     have:=congrArg Prod.snd heq;dsimp only at this;push_cast at this ⊢
     have h20:(2:ZMod 2)=0:=by decide
     linear_combination this - h20
    have hgk:#C+#D=#B:=by
     have hba:(#C+#D) % 2=#B % 2:=by
      rw[← ZMod.val_natCast (n:=2) (#C+#D),← ZMod.val_natCast (n:=2) #B,hax]
     rcases lt_trichotomy (#C+#D) #B with hlt | he | hgt
     · exfalso
       rcases hgi v C hCB hCU with ⟨m1,⟨x1,hx1B,hm12⟩,hmc1,hms1⟩;rcases hgi z D hDB hDU with ⟨m2,_,hmc2,hms2⟩
       have hci: ∑ u∈B,((m1 u+m2 u:ℕ):ZMod M)*u= ∑ u∈B,(m1 u:ZMod M)*u+ ∑ u∈B,(m2 u:ZMod M)*u:=by
        rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by push_cast;ring
       exact z35 hB l Subset.rfl (fun u=>m1 u+m2 u) x1 hx1B (by omega)
        (by rw[sum_add_distrib];omega)
        (by rw[hci,hms1,hms2];linear_combination haw)
     · exact he
     · exfalso;have hsc:=card_sdiff_add_card_eq_card (hDB.trans (erase_subset _ _));have hsD:=Finset.sum_sdiff (hDB.trans (erase_subset _ _)) (f:=id);dsimp[id] at hsD
       let m:ZMod M→ℕ:=fun u=>(if u∈B\D then 1 else 0)+(if u=v then 1 else 0)+(if u=z then 1 else 0)
       have hgl:z∈B\D:=mem_sdiff.mpr ⟨hzB,fun h=>(mem_erase.mp (hDB h)).1 rfl⟩
       exact z35 hB l (hCB.trans (erase_subset _ _)) m z hzB (by dsimp[m];simp[hgl,hne.symm])
        (by simp only[m,sum_add_distrib,z36 sdiff_subset];rw[show ∑ u∈B,(if u=v then 1 else 0)=1 by simp[hvB],show ∑ u∈B,(if u=z then 1 else 0)=1 by simp[hzB]];omega)
        (by have hrw: ∑ u∈B,(m u:ZMod M)*u=(∑ u∈B,((if u∈B\D then 1 else 0:ℕ):ZMod M)*u)+(∑ u∈B,if u=v then u else 0)+ ∑ u∈B,if u=z then u else 0:=by
             simp_rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m];push_cast;split_ifs <;> ring
            rw[hrw,z37 sdiff_subset,show ∑ u∈B,(if u=v then u else 0)=v by simp[hvB],
             show ∑ u∈B,(if u=z then u else 0)=z by simp[hzB]];linear_combination hsD - haw)
    have hsc:=card_sdiff_add_card_eq_card (hDB.trans (erase_subset _ _));have hsD:=Finset.sum_sdiff (hDB.trans (erase_subset _ _)) (f:=id);dsimp[id] at hsD;have hzD':z∈B\D:=mem_sdiff.mpr ⟨hzB,fun h=>(mem_erase.mp (hDB h)).1 rfl⟩;have hvC:v∉C:=fun h=>(mem_erase.mp (hCB h)).1 rfl
    have hgn:¬(v∉B\D∧z∈C):=fun ⟨hvD',hzC⟩=>by
     let P0:=C\(B\D);let Q0:=(B\D)\C
     have hP0Q0:#P0=#Q0:=by
      have h1:=Finset.card_sdiff_add_card_inter C (B\D);have h2:=Finset.card_sdiff_add_card_inter (B\D) C;rw[inter_comm] at h2;dsimp only[P0,Q0];omega
     have hgo: ∑ u∈P0,u= ∑ u∈insert v (insert z Q0),u:=by
      have h1:=Finset.sum_sdiff (inter_subset_left (s₁:=C) (s₂:=B\D)) (f:=id);have h2:=Finset.sum_sdiff (inter_subset_right (s₁:=C) (s₂:=B\D)) (f:=id);rw[Finset.sdiff_inter_self_left] at h1;rw[Finset.sdiff_inter_self_right] at h2;dsimp[id] at h1 h2
      have hvQ:v∉insert z Q0:=by simp[hne,Q0,hvD']
      have hzQ:z∉Q0:=fun h=>(mem_sdiff.mp h).2 hzC;rw[sum_insert hvQ,sum_insert hzQ];linear_combination haw - hsD+h1 - h2
     have hvQ:v∉insert z Q0:=by simp[hne,Q0,hvD']
     have hzQ:z∉Q0:=fun h=>(mem_sdiff.mp h).2 hzC;have hgr:insert v (insert z Q0)⊆B:=Finset.insert_subset hvB (Finset.insert_subset hzB (sdiff_subset.trans sdiff_subset))
     let m0:ZMod M→ℕ:=fun u=>(if u∈P0 then 1 else 0)+(if u=0 then 2 else 0)
     exact z35 hB l hgr m0 0 l (by dsimp[m0];simp)
      (by rw[sum_add_distrib,z36 (show P0⊆B from sdiff_subset.trans (hCB.trans (erase_subset _ _))),
           show ∑ u∈B,(if u=0 then 2 else 0)=2 by simp[l],
           card_insert_of_notMem hvQ,card_insert_of_notMem hzQ];omega)
      (by have hrw: ∑ u∈B,(m0 u:ZMod M)*u=(∑ u∈B,((if u∈P0 then 1 else 0:ℕ):ZMod M)*u)+ ∑ u∈B,if u=0 then (2:ZMod M)*u else 0:=by
           rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m0];push_cast;split_ifs <;> ring
          rw[hrw,z37 (sdiff_subset.trans (hCB.trans (erase_subset _ _))),
           show ∑ u∈B,(if u=0 then (2:ZMod M)*u else 0)=0 from sum_eq_zero fun u _ => by by_cases h:u=0 <;> simp[h],
           add_zero,hgo])
    refine ⟨by omega,hzD',hvC,by linear_combination haw - hsD,?_⟩;by_cases hv:v∈B\D <;> by_cases hz:z∈C
    · exact Or.inl ⟨hv,hz⟩
    · exact Or.inr (Or.inr ⟨hv,hz⟩)
    · exact absurd ⟨hv,hz⟩ hgn
    · exact Or.inr (Or.inl ⟨hv,hz⟩)
   let P0:=((B.erase v).powerset.filter fun C=>(C∩(z1a B (-v)).erase v).Nonempty∧
    (skip3v=false∨3*v∉C)).biUnion fun C=>
    ((B.erase z).powerset.filter fun D=>(D∩(z1a B (-z)).erase z).Nonempty∧
     (∑ x∈C,x - v,((#C+1:ℕ):ZMod 2))=
      ((∑ x∈B,x) - (∑ x∈D,x - z),(#B:ZMod 2) - ((#D+1:ℕ):ZMod 2))).image fun D=>
     (C\{v,z},(B\D)\{v,z})
   have hgs:∀ C D:Finset (ZMod M),C⊆B.erase v→ D⊆B.erase z→
    (C∩(z1a B (-v)).erase v).Nonempty→(D∩(z1a B (-z)).erase z).Nonempty→
    (∑ x∈C,x - v,((#C+1:ℕ):ZMod 2))=
     ((∑ x∈B,x) - (∑ x∈D,x - z),(#B:ZMod 2) - ((#D+1:ℕ):ZMod 2))→
    let p:=(C\{v,z},(B\D)\{v,z})
    p.1⊆E∧p.2⊆E∧
    ((v∈B\D∧z∈C∧#p.1=#p.2+1∧ ∑ x∈p.1,x - ∑ x∈p.2,x=2*v+z∧3*v∉B)∨
     (v∉B\D∧z∉C∧#p.1=#p.2+1∧ ∑ x∈p.1,x - ∑ x∈p.2,x=v+2*z∧3*z∉B)∨
     (v∈B\D∧z∉C∧#p.1=#p.2+2∧ ∑ x∈p.1,x - ∑ x∈p.2,x=2*v+2*z∧3*v∉B∧3*z∉B))∧
    (p.1\p.2,p.2\p.1)=((C\(B\D))\{v,z},((B\D)\C)\{v,z})∧
    (∑ x∈p.1,x+(if z∈C then z else 0) - v,((#p.1+(if z∈C then 1 else 0)+1:ℕ):ZMod 2))=
     (∑ x∈C,x - v,((#C+1:ℕ):ZMod 2)):=by
    intro C D hCB hDB hCU hDU heq;have hd:=hgj C D hCB hDB hCU hDU heq
    set D':=B\D
    have h1E:C\{v,z}⊆E:=Finset.sdiff_subset_sdiff (hCB.trans (erase_subset _ _)) Subset.rfl;have h2E:D' \{v,z}⊆E:=Finset.sdiff_subset_sdiff sdiff_subset Subset.rfl;have hs1:=Finset.sum_sdiff (inter_subset_left (s₁:=C) (s₂:={v,z})) (f:=id);have hs2:=Finset.sum_sdiff (inter_subset_left (s₁:=D') (s₂:={v,z})) (f:=id);have hc1:=Finset.card_sdiff_add_card_inter C {v,z};have hc2:=Finset.card_sdiff_add_card_inter D' {v,z};rw[Finset.sdiff_inter_self_left] at hs1 hs2;dsimp[id] at hs1 hs2;have hgx:∀ (w1 w2:ZMod M),w1∈B→ w2∈B→ w1≠ w2→
     ∀ P Q:Finset (ZMod M),P⊆B\{w1,w2}→ Q⊆B\{w1,w2}→
     ∀ k:ℕ,(k=1∨k=2)→#P=#Q+k→
     ∑ x∈P,x - ∑ x∈Q,x=2*w1+(k:ZMod M)*w2→3*w1∉B:=by
     intro w1 w2 hw1B hw2B h12 P Q hPE hQE k hk hgk haw h3B
     have hgy:w1∉P:=fun h=>(mem_sdiff.mp (hPE h)).2 (by simp)
     have hw2P:w2∉P:=fun h=>(mem_sdiff.mp (hPE h)).2 (by simp)
     let m:ZMod M→ℕ:=fun u=>(if u∈Q then 1 else 0)+(if u=3*w1 then 1 else 0)+(if u=w2 then k else 0)
     have hmc: ∑ u∈B,m u=#(insert w1 P):=by
      simp only[m,sum_add_distrib,z36 (hQE.trans sdiff_subset)]
      rw[show ∑ u∈B,(if u=3*w1 then 1 else 0)=1 by simp[h3B],
       show ∑ u∈B,(if u=w2 then k else 0)=k by simp[hw2B],
       card_insert_of_notMem hgy];omega
     have hms: ∑ u∈B,(m u:ZMod M)*u= ∑ u∈insert w1 P,u:=by
      have hrw: ∑ u∈B,(m u:ZMod M)*u=
       (∑ u∈B,((if u∈Q then 1 else 0:ℕ):ZMod M)*u)+
       (∑ u∈B,if u=3*w1 then u else 0)+
       (∑ u∈B,if u=w2 then (k:ZMod M)*u else 0):=by
       simp_rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m];push_cast;split_ifs <;> ring
      rw[hrw,z37 (hQE.trans sdiff_subset),
       show ∑ u∈B,(if u=3*w1 then u else 0)=3*w1 by simp[h3B],
       show ∑ u∈B,(if u=w2 then (k:ZMod M)*u else 0)=(k:ZMod M)*w2 by simp[hw2B],
       sum_insert hgy]
      linear_combination -haw
     have hdu:=z2 hB (Finset.insert_subset hw1B (hPE.trans sdiff_subset)) m hmc hms w2 hw2B
     have:w2∉insert w1 P:=by simp[h12.symm,hw2P]
     dsimp[m] at hdu;simp only[ite_true,this,ite_false] at hdu;rcases hk with rfl | rfl <;> omega
    have hha:((C\{v,z})\(D' \{v,z}),(D' \{v,z})\(C\{v,z}))=((C\D')\{v,z},(D' \C)\{v,z}):=
     Prod.ext (by ext x;simp only[mem_sdiff,mem_insert,mem_singleton];exact ⟨fun ⟨⟨hc,hn⟩,hnd⟩=>⟨⟨hc,fun hd=>hnd ⟨hd,hn⟩⟩,hn⟩,fun ⟨⟨hc,hnd⟩,hn⟩=>⟨⟨hc,hn⟩,fun ⟨hd,_⟩=>hnd hd⟩⟩)
      (by ext x;simp only[mem_sdiff,mem_insert,mem_singleton];exact ⟨fun ⟨⟨hd,hn⟩,hnc⟩=>⟨⟨hd,fun hc=>hnc ⟨hc,hn⟩⟩,hn⟩,fun ⟨⟨hd,hnc⟩,hn⟩=>⟨⟨hd,hn⟩,fun ⟨hc,_⟩=>hnc hc⟩⟩)
    have hhb:C∩{v,z}=if z∈C then {z} else ∅:=by
     by_cases hz:z∈C
     · rw[if_pos hz];ext x;simp only[mem_inter,mem_insert,mem_singleton];exact ⟨fun ⟨h1,h2⟩=>h2.elim (fun h=>absurd (h ▸ h1) hd.2.2.1) id,fun h=>⟨h ▸ hz,Or.inr h⟩⟩
     · rw[if_neg hz];ext x;simp only[mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
       rintro ⟨h1,rfl | rfl⟩;exact hd.2.2.1 h1;exact hz h1
    have hhc:(∑ x∈C\{v,z},x+(if z∈C then z else 0) - v,((#(C\{v,z})+(if z∈C then 1 else 0)+1:ℕ):ZMod 2))=
     (∑ x∈C,x - v,((#C+1:ℕ):ZMod 2)):=by
     by_cases hz:z∈C
     · rw[hhb,if_pos hz,sum_singleton] at hs1;rw[hhb,if_pos hz,card_singleton] at hc1;simp only[if_pos hz]
       exact Prod.ext (by dsimp only;linear_combination hs1) (by dsimp only;rw[hc1])
     · rw[hhb,if_neg hz,sum_empty,add_zero] at hs1;rw[hhb,if_neg hz,card_empty,add_zero] at hc1;simp only[if_neg hz,add_zero]
       exact Prod.ext (by dsimp only;linear_combination hs1) (by dsimp only;rw[hc1])
    refine ⟨h1E,h2E,?_,hha,hhc⟩;rcases hd.2.2.2.2 with ⟨hvD',hzC⟩ | ⟨hvD',hzC⟩ | ⟨hvD',hzC⟩
    · have hhd:D' ∩{v,z}={v,z}:=by
       ext x;simp only[mem_inter,mem_insert,mem_singleton];exact ⟨fun h=>h.2,fun h=>⟨h.elim (· ▸ hvD') (· ▸ hd.2.1),h⟩⟩
      rw[hhb,if_pos hzC,card_singleton] at hc1;rw[hhb,if_pos hzC,sum_singleton] at hs1;rw[hhd,Finset.card_pair hne] at hc2;rw[hhd,sum_pair hne] at hs2
      have hhe:#(C\{v,z})=#(D' \{v,z})+1:=by omega
      have hhf: ∑ x∈C\{v,z},x - ∑ x∈D' \{v,z},x=2*v+z:=by linear_combination hd.2.2.2.1+hs1 - hs2
      left;refine ⟨hvD',hzC,hhe,hhf,hgx v z hvB hzB hne _ _ h1E h2E 1 (Or.inl rfl) hhe (by simpa using hhf)⟩
    · have hhd:D' ∩{v,z}={z}:=by
       ext x;simp only[mem_inter,mem_insert,mem_singleton];exact ⟨fun ⟨h1,h2⟩=>h2.elim (fun h=>absurd (h ▸ h1) hvD') id,fun h=>⟨h ▸ hd.2.1,Or.inr h⟩⟩
      rw[hhb,if_neg hzC,card_empty] at hc1;rw[hhb,if_neg hzC,sum_empty] at hs1;rw[hhd,card_singleton] at hc2;rw[hhd,sum_singleton] at hs2
      have hhe:#(C\{v,z})=#(D' \{v,z})+1:=by omega
      have hhf: ∑ x∈C\{v,z},x - ∑ x∈D' \{v,z},x=v+2*z:=by linear_combination hd.2.2.2.1+hs1 - hs2
      right;left;refine ⟨hvD',hzC,hhe,hhf,hgx z v hzB hvB hne.symm _ _ (show C\{v,z}⊆B\{z,v} by rw[Finset.pair_comm z v];exact h1E) (show D' \{v,z}⊆B\{z,v} by rw[Finset.pair_comm z v];exact h2E) 1 (Or.inl rfl) hhe (by linear_combination hhf)⟩
    · have hhd:D' ∩{v,z}={v,z}:=by
       ext x;simp only[mem_inter,mem_insert,mem_singleton];exact ⟨fun h=>h.2,fun h=>⟨h.elim (· ▸ hvD') (· ▸ hd.2.1),h⟩⟩
      rw[hhb,if_neg hzC,card_empty] at hc1;rw[hhb,if_neg hzC,sum_empty] at hs1;rw[hhd,Finset.card_pair hne] at hc2;rw[hhd,sum_pair hne] at hs2
      have hhg:#(C\{v,z})=#(D' \{v,z})+2:=by omega
      have hhh: ∑ x∈C\{v,z},x - ∑ x∈D' \{v,z},x=2*v+2*z:=by linear_combination hd.2.2.2.1+hs1 - hs2
      right;right;refine ⟨hvD',hzC,hhg,hhh,
       hgx v z hvB hzB hne _ _ h1E h2E 2 (Or.inr rfl) hhg (by push_cast;linear_combination hhh),
       hgx z v hzB hvB hne.symm _ _ (show C\{v,z}⊆B\{z,v} by rw[Finset.pair_comm z v];exact h1E) (show D' \{v,z}⊆B\{z,v} by rw[Finset.pair_comm z v];exact h2E) 2 (Or.inr rfl) hhg (by push_cast;linear_combination hhh)⟩
   have hhi:X⊆P0.image fun p=>
    let hz:=decide (#p.1=#p.2+1∧ ∑ x∈p.1,x - ∑ x∈p.2,x=2*v+z)
    (∑ x∈p.1,x+(if hz then z else 0) - v,((#p.1+(if hz then 1 else 0)+1:ℕ):ZMod 2)):=by
    intro q hq
    have ⟨hq_in,hq_sk⟩:q∈mkH v∩star (mkH z)∧(skip3v=false∨q∉star (mkH v)):=by
     dsimp[X] at hq;split_ifs at hq with hs
     · have ⟨h1,h2⟩:=mem_sdiff.mp hq;exact ⟨h1,Or.inr h2⟩
     · exact ⟨hq,Or.inl (Bool.eq_false_iff.mpr hs)⟩
    have ⟨h1,h2⟩:=mem_inter.mp hq_in
    rcases mem_image.mp h1 with ⟨C,hCf,rfl⟩;rcases mem_image.mp h2 with ⟨q',hq',heq2⟩;rcases mem_image.mp hq' with ⟨D,hDf,rfl⟩
    have hCok:skip3v=false∨3*v∉C:=by
     cases hsk:skip3v
     · exact Or.inl rfl
     · have hns:(∑ x∈C,x - v,((#C+1:ℕ):ZMod 2))∉star (mkH v):=
        hq_sk.resolve_left (by simp[hsk])
       exact Or.inr fun h3C=>hns (hvi.2.2.2.2.2.2.2.2.2.2 (hskip hsk) C
        (mem_powerset.mp (mem_filter.mp hCf).1) (mem_filter.mp hCf).2 h3C)
    have hdd:=hgs C D (mem_powerset.mp (mem_filter.mp hCf).1)
     (mem_powerset.mp (mem_filter.mp hDf).1) (mem_filter.mp hCf).2 (mem_filter.mp hDf).2 heq2.symm
    have hpP0:(C\{v,z},(B\D)\{v,z})∈P0:=mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨(mem_filter.mp hCf).1,(mem_filter.mp hCf).2,hCok⟩,
     mem_image.mpr ⟨D,mem_filter.mpr ⟨(mem_filter.mp hDf).1,(mem_filter.mp hDf).2,heq2.symm⟩,rfl⟩⟩
    have hhn:decide (#(C\{v,z})=#((B\D)\{v,z})+1∧ ∑ x∈C\{v,z},x - ∑ x∈(B\D)\{v,z},x=2*v+z)=decide (z∈C):=by
     rcases hdd.2.2.1 with ⟨_,hzC,hgk,haw,_⟩ | ⟨_,hzC,hgk,haw,_⟩ | ⟨_,hzC,hgk,_,_,_⟩
     · simp[hzC,hgk,haw]
     · simp[hzC];intro _;intro heq';exact hne (by linear_combination haw - heq')
     · simp[hzC];intro h;dsimp only at hgk;omega
    refine mem_image.mpr ⟨(C\{v,z},(B\D)\{v,z}),hpP0,?_⟩;dsimp only;rw[hhn];simpa using hdd.2.2.2.2
   refine ⟨P0,(card_le_card hhi).trans Finset.card_image_le,?_,?_,?_⟩
   · intro p hp
     rcases mem_biUnion.mp hp with ⟨C,hCf,hD' ⟩;rcases mem_image.mp hD' with ⟨D,hDf,rfl⟩;have hdd:=hgs C D (mem_powerset.mp (mem_filter.mp hCf).1)
      (mem_powerset.mp (mem_filter.mp hDf).1) (mem_filter.mp hCf).2.1 (mem_filter.mp hDf).2.1 (mem_filter.mp hDf).2.2
     refine ⟨hdd.1,hdd.2.1,?_,fun hs h3m=>(mem_filter.mp hCf).2.2.elim (fun h=>by simp[hs] at h) (fun h=>h (mem_sdiff.mp h3m).1)⟩;rcases hdd.2.2.1 with ⟨_,_,a,b,c⟩ | ⟨_,_,a,b,c⟩ | ⟨_,_,a,b,c,d⟩
     · exact Or.inl ⟨a,b,c⟩
     · exact Or.inr (Or.inl ⟨a,b,c⟩)
     · exact Or.inr (Or.inr ⟨a,b,c,d⟩)
   · intro p1 hp1 p2 hp2 hne_sd
     rcases mem_biUnion.mp hp1 with ⟨C1,hC1f,hD1' ⟩;rcases mem_image.mp hD1' with ⟨D1,hD1f,rfl⟩;rcases mem_biUnion.mp hp2 with ⟨C2,hC2f,hD2' ⟩;rcases mem_image.mp hD2' with ⟨D2,hD2f,rfl⟩;have d1:=hgj C1 D1 (mem_powerset.mp (mem_filter.mp hC1f).1)
      (mem_powerset.mp (mem_filter.mp hD1f).1) (mem_filter.mp hC1f).2.1 (mem_filter.mp hD1f).2.1 (mem_filter.mp hD1f).2.2
     have d2:=hgj C2 D2 (mem_powerset.mp (mem_filter.mp hC2f).1)
      (mem_powerset.mp (mem_filter.mp hD2f).1) (mem_filter.mp hC2f).2.1 (mem_filter.mp hD2f).2.1 (mem_filter.mp hD2f).2.2
     have hcr:=z39 Subset.rfl hB
      (P:={(C1,B\D1),(C2,B\D2)})
      (fun p hp=>by
       simp only[mem_insert,mem_singleton] at hp;rcases hp with rfl | rfl
       · exact ⟨(mem_powerset.mp (mem_filter.mp hC1f).1).trans (erase_subset _ _),sdiff_subset⟩
       · exact ⟨(mem_powerset.mp (mem_filter.mp hC2f).1).trans (erase_subset _ _),sdiff_subset⟩)
      (δ:=v+z)
      (fun p hp=>by simp only[mem_insert,mem_singleton] at hp;rcases hp with rfl | rfl;exact d1.2.2.2.1;exact d2.2.2.2.1)
      (g:=0)
      (fun p hp=>by simp only[mem_insert,mem_singleton] at hp;rcases hp with rfl | rfl <;> (dsimp only;omega))
     have hho:(C1\(B\D1),(B\D1)\C1)≠(C2\(B\D2),(B\D2)\C2):=fun heq=>by
      apply hne_sd
      have hhp:∀ S1 S2:Finset (ZMod M),(S1\{v,z})\(S2\{v,z})=(S1\S2)\{v,z}:=fun S1 S2=>by
       ext x;simp only[mem_sdiff,mem_insert,mem_singleton];exact ⟨fun ⟨⟨a,hn⟩,hb⟩=>⟨⟨a,fun h=>hb ⟨h,hn⟩⟩,hn⟩,fun ⟨⟨a,hb⟩,hn⟩=>⟨⟨a,hn⟩,fun ⟨h,_⟩=>hb h⟩⟩
      have hf:C1\(B\D1)=C2\(B\D2):=congrArg Prod.fst heq;have hs:(B\D1)\C1=(B\D2)\C2:=congrArg Prod.snd heq;dsimp only;rw[hhp C1 (B\D1),hhp (B\D1) C1,hhp C2 (B\D2),hhp (B\D2) C2,hf,hs]
     have ⟨hc1,hc2⟩:=hcr.2.2.2 (C1\(B\D1),(B\D1)\C1) (mem_image.mpr ⟨(C1,B\D1),by simp,rfl⟩)
      (C2\(B\D2),(B\D2)\C2) (mem_image.mpr ⟨(C2,B\D2),by simp,rfl⟩) hho
     constructor
     · rcases hc1 with ⟨x,hx⟩;have ⟨h1,h2⟩:=mem_inter.mp hx;have hxv:x≠ v:=fun h=>d1.2.2.1 (h ▸ (mem_sdiff.mp h1).1);have hxz:x≠ z:=fun h=>(mem_sdiff.mp h1).2 (h ▸ d1.2.1)
       exact ⟨x,mem_inter.mpr ⟨by simp[h1,h2,hxv,hxz,mem_sdiff.mp h1,mem_sdiff.mp h2],by simp[h1,h2,hxv,hxz,mem_sdiff.mp h1,mem_sdiff.mp h2]⟩⟩
     · rcases hc2 with ⟨x,hx⟩;have ⟨h1,h2⟩:=mem_inter.mp hx;have hxv:x≠ v:=fun h=>d2.2.2.1 (h ▸ (mem_sdiff.mp h1).1);have hxz:x≠ z:=fun h=>(mem_sdiff.mp h1).2 (h ▸ d2.2.1)
       exact ⟨x,mem_inter.mpr ⟨by simp[h1,h2,hxv,hxz,mem_sdiff.mp h1,mem_sdiff.mp h2],by simp[h1,h2,hxv,hxz,mem_sdiff.mp h1,mem_sdiff.mp h2]⟩⟩
   · intro p1 _ p2 _ heq hi;have a1:p1.1\p1.2=p2.1\p2.2:=congrArg Prod.fst heq;have b1:p1.2\p1.1=p2.2\p2.1:=congrArg Prod.snd heq;exact Prod.ext
      (by rw[← Finset.sdiff_union_inter p1.1 p1.2,← Finset.sdiff_union_inter p2.1 p2.2,a1,hi])
      (by rw[← Finset.sdiff_union_inter p1.2 p1.1,← Finset.sdiff_union_inter p2.2 p2.1,b1,inter_comm p1.2 p1.1,inter_comm p2.2 p2.1,hi])
  have hgi:∀ w:ZMod M,∀ C:Finset (ZMod M),C⊆B.erase w→(C∩(z1a B (-w)).erase w).Nonempty→
   ∃ m:ZMod M→ℕ,(∃ x∈B,2≤ m x)∧ ∑ z∈B,m z=#C+1∧ ∑ z∈B,(m z:ZMod M)*z= ∑ z∈C,z - w:=by
   intro w C hCB ⟨u,hu⟩;have ⟨huC,huU⟩:=mem_inter.mp hu;rcases mem_image.mp (mem_erase.mp huU).2 with ⟨x,hxD,hxu⟩;have hxB:x∈B:=(mem_filter.mp hxD).1
   have h2x:2*x+w=u:=by linear_combination hxu
   refine ⟨fun z=>(if z∈C.erase u then 1 else 0)+(if z=x then 2 else 0),⟨x,hxB,by simp⟩,?_,?_⟩
   · rw[sum_add_distrib,z36 ((erase_subset _ _).trans (hCB.trans (erase_subset _ _))),
      show ∑ z∈B,(if z=x then 2 else 0)=2 by simp[hxB],card_erase_of_mem huC]
     have:=card_pos.mpr ⟨u,huC⟩;omega
   · have hrw: ∑ z∈B,(((if z∈C.erase u then 1 else 0)+(if z=x then 2 else 0):ℕ):ZMod M)*z=
      (∑ z∈B,((if z∈C.erase u then 1 else 0:ℕ):ZMod M)*z)+
      ∑ z∈B,if z=x then (2:ZMod M)*z else 0:=by
      rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by push_cast;split_ifs <;> ring
     rw[hrw,z37 ((erase_subset _ _).trans (hCB.trans (erase_subset _ _))),
      show ∑ z∈B,(if z=x then (2:ZMod M)*z else 0)=2*x by simp[hxB]]
     have hs:=Finset.add_sum_erase C id huC;dsimp[id] at hs;linear_combination hs+h2x
  have hD3:∀ v z:ZMod M,v≠ z→3≤#(dom B (-v))→0∈dom B (-v)→
   3≤#(dom B (-z))→0∈dom B (-z)→ v+2*z∈B→
   (#(mkH z∩star (mkH z)):ℚ) / (2:ℚ)^#B≤1 / 16:=by
   intro v z hne h3v h0v h3z h0z hyB;have hvi:=hal v h3v h0v;have hzi:=hal z h3z h0z;have hvB:=hvi.1;have hzB:=hzi.1;have hdo:=(hdj v z hne h3v h0v h3z h0z).1
   set y:=v+2*z
   have hht:y≠ v:=fun h=>hzi.2.1 (j hzB l (by dsimp[y] at h;linear_combination h))
   have hhu:y≠ z:=fun h=>hdo (by dsimp[y] at h;linear_combination h)
   have hz_ne0:z≠0:=hzi.2.1
   let P_s:=((B.erase z).powerset.filter fun C=>(C∩(z1a B (-z)).erase z).Nonempty).biUnion fun C=>
    ((B.erase z).powerset.filter fun D=>(D∩(z1a B (-z)).erase z).Nonempty∧
     (∑ x∈C,x - z,((#C+1:ℕ):ZMod 2))=
      ((∑ x∈B,x) - (∑ x∈D,x - z),(#B:ZMod 2) - ((#D+1:ℕ):ZMod 2))).image fun D=>
     (C,(B\D).erase z)
   have hhv:#(mkH z∩star (mkH z))≤#P_s:=by
    have hbw:mkH z∩star (mkH z)⊆P_s.image (fun p=>(∑ x∈p.1,x - z,((#p.1+1:ℕ):ZMod 2))):=fun q hq=>by
     have ⟨h1,h2⟩:=mem_inter.mp hq;rcases mem_image.mp h1 with ⟨C,hCf,rfl⟩;rcases mem_image.mp h2 with ⟨q',hq',heq2⟩;rcases mem_image.mp hq' with ⟨D,hDf,rfl⟩;exact mem_image.mpr ⟨(C,(B\D).erase z),mem_biUnion.mpr ⟨C,hCf,
      mem_image.mpr ⟨D,mem_filter.mpr ⟨(mem_filter.mp hDf).1,(mem_filter.mp hDf).2,heq2.symm⟩,rfl⟩⟩,rfl⟩
    exact (card_le_card hbw).trans Finset.card_image_le
   have hhw:∀ p∈P_s,p.1⊆B.erase z∧p.2⊆B.erase z∧ ∑ x∈p.1,x - ∑ x∈p.2,x=3*z∧#p.1=#p.2+1:=fun p hp=>by
    rcases mem_biUnion.mp hp with ⟨C,hCf,hD' ⟩;rcases mem_image.mp hD' with ⟨D,hDf,rfl⟩;have hau:=mem_powerset.mp (mem_filter.mp hCf).1;have hav:=mem_powerset.mp (mem_filter.mp hDf).1;have hCU:=(mem_filter.mp hCf).2;have hDU:=(mem_filter.mp hDf).2.1;have heq:=(mem_filter.mp hDf).2.2
    have hcf: ∑ x∈C,x+ ∑ x∈D,x= ∑ x∈B,x+2*z:=by linear_combination congrArg Prod.fst heq
    have hax:((#C+#D:ℕ):ZMod 2)=(#B:ZMod 2):=by
     have h20:(2:ZMod 2)=0:=by decide
     have:=congrArg Prod.snd heq;dsimp only at this;push_cast at this ⊢;linear_combination this - h20
    have hgk:#C+#D=#B:=by
     have hba:(#C+#D) % 2=#B % 2:=by
      rw[← ZMod.val_natCast (n:=2) (#C+#D),← ZMod.val_natCast (n:=2) #B,hax]
     rcases lt_trichotomy (#C+#D) #B with hlt | he | hgt
     · exfalso;rcases hgi z C hau hCU with ⟨m1,⟨x1,hx1B,hm12⟩,hmc1,hms1⟩
       rcases hgi z D hav hDU with ⟨m2,_,hmc2,hms2⟩
       exact z35 hB l Subset.rfl (fun u=>m1 u+m2 u) x1 hx1B (by omega)
        (by rw[sum_add_distrib];omega)
        (by have hrw: ∑ u∈B,((m1 u+m2 u:ℕ):ZMod M)*u=
             (∑ u∈B,(m1 u:ZMod M)*u)+ ∑ u∈B,(m2 u:ZMod M)*u:=by
             rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by push_cast;ring
            rw[hrw,hms1,hms2];linear_combination hcf)
     · exact he
     · exfalso;have hsc:=card_sdiff_add_card_eq_card (hav.trans (erase_subset _ _));have hsD:=Finset.sum_sdiff (hav.trans (erase_subset _ _)) (f:=id);dsimp[id] at hsD;have hgl:z∈B\D:=mem_sdiff.mpr ⟨hzB,fun h=>(mem_erase.mp (hav h)).1 rfl⟩
       let m:ZMod M→ℕ:=fun u=>(if u∈B\D then 1 else 0)+(if u=z then 2 else 0)
       exact z35 hB l (hau.trans (erase_subset _ _)) m z hzB (by dsimp[m];simp[hgl])
        (by rw[show ∑ u∈B,m u=_ from sum_add_distrib,z36 sdiff_subset,show ∑ u∈B,(if u=z then 2 else 0)=2 by simp[hzB]];omega)
        (by have hrw: ∑ u∈B,(m u:ZMod M)*u=(∑ u∈B,((if u∈B\D then 1 else 0:ℕ):ZMod M)*u)+ ∑ u∈B,if u=z then (2:ZMod M)*u else 0:=by
             rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m];push_cast;split_ifs <;> ring
            rw[hrw,z37 sdiff_subset,show ∑ u∈B,(if u=z then (2:ZMod M)*u else 0)=2*z by simp[hzB]];linear_combination hsD - hcf)
    have hgl:z∈B\D:=mem_sdiff.mpr ⟨hzB,fun h=>(mem_erase.mp (hav h)).1 rfl⟩;have hsc:=card_sdiff_add_card_eq_card (hav.trans (erase_subset _ _));have hce:=card_erase_of_mem hgl;have hhz:=card_pos.mpr ⟨z,hgl⟩;have hsD:=Finset.sum_sdiff (hav.trans (erase_subset _ _)) (f:=id);dsimp[id] at hsD;have hse:=Finset.add_sum_erase (B\D) id hgl;dsimp[id] at hse;exact ⟨hau,fun x hx=>mem_erase.mpr ⟨(mem_erase.mp hx).1,(mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1⟩,
     by linear_combination hcf - hsD - hse,by dsimp only;omega⟩
   have hcr:=z39 (erase_subset _ _) hB (fun p hp=>⟨(hhw p hp).1,(hhw p hp).2.1⟩)
    (fun p hp=>(hhw p hp).2.2.1) (g:=1) (fun p hp=>by have:=(hhw p hp).2.2.2;omega)
   dsimp only at hcr
   let R_s:=P_s.image fun p=>(p.1\p.2,p.2\p.1)
   have hia:∀ r∈R_s,v∈r.1∧y∈r.2:=fun r hr=>by
    have ⟨hr1,hr2,hdr⟩:=hcr.1 r hr;have hib:=hcr.2.1 r hr;have hg_r:=hcr.2.2.1 r hr;have hz1:z∉r.1:=fun h=>(mem_erase.mp (hr1 h)).1 rfl;have hz2:z∉r.2:=fun h=>(mem_erase.mp (hr2 h)).1 rfl
    have hig:v∈r.1:=by
     by_contra hnv
     let m:ZMod M→ℕ:=fun u=>(if u∈r.2 then 1 else 0)+(if u=y then 1 else 0)+(if u=z then 1 else 0)
     have hmc: ∑ u∈B,m u=#(insert v r.1):=by
      simp only[m,sum_add_distrib,z36 (hr2.trans (erase_subset _ _))]
      rw[show ∑ u∈B,(if u=y then 1 else 0)=1 by simp[hyB],show ∑ u∈B,(if u=z then 1 else 0)=1 by simp[hzB],
       card_insert_of_notMem hnv];omega
     have hms: ∑ u∈B,(m u:ZMod M)*u= ∑ u∈insert v r.1,u:=by
      have hrw: ∑ u∈B,(m u:ZMod M)*u=(∑ u∈B,((if u∈r.2 then 1 else 0:ℕ):ZMod M)*u)+(∑ u∈B,if u=y then u else 0)+ ∑ u∈B,if u=z then u else 0:=by
       simp_rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m];push_cast;split_ifs <;> ring
      rw[hrw,z37 (hr2.trans (erase_subset _ _)),show ∑ u∈B,(if u=y then u else 0)=y by simp[hyB],show ∑ u∈B,(if u=z then u else 0)=z by simp[hzB],sum_insert hnv];dsimp[y];linear_combination -hib
     have hdu:=z2 hB (Finset.insert_subset hvB (hr1.trans (erase_subset _ _))) m hmc hms z hzB
     have:z∉insert v r.1:=by simp[hne.symm,hz1]
     dsimp[m] at hdu;simp only[ite_true,this,ite_false] at hdu;omega
    have hih:y∈r.2:=by
     by_contra hny
     let m:ZMod M→ℕ:=fun u=>(if u∈r.1 then 1 else 0)+(if u=v then 1 else 0)
     have hmc: ∑ u∈B,m u=#(insert z (insert y r.2)):=by
      rw[sum_add_distrib,z36 (hr1.trans (erase_subset _ _)),
       show ∑ u∈B,(if u=v then 1 else 0)=1 by simp[hvB],
       card_insert_of_notMem (by simp[hhu.symm,hz2]),card_insert_of_notMem hny];omega
     have hms: ∑ u∈B,(m u:ZMod M)*u= ∑ u∈insert z (insert y r.2),u:=by
      have hrw: ∑ u∈B,(m u:ZMod M)*u=(∑ u∈B,((if u∈r.1 then 1 else 0:ℕ):ZMod M)*u)+ ∑ u∈B,if u=v then u else 0:=by
       rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m];push_cast;split_ifs <;> ring
      rw[hrw,z37 (hr1.trans (erase_subset _ _)),show ∑ u∈B,(if u=v then u else 0)=v by simp[hvB],
       sum_insert (by simp[hhu.symm,hz2]),sum_insert hny]
      dsimp[y];linear_combination hib
     have hdu:=z2 hB (Finset.insert_subset hzB (Finset.insert_subset hyB (hr2.trans (erase_subset _ _)))) m hmc hms v hvB
     have:v∉insert z (insert y r.2):=by simp[hne,hht.symm,disjoint_left.mp hdr hig]
     dsimp[m] at hdu;simp only[ite_true,this,ite_false] at hdu;omega
    exact ⟨hig,hih⟩
   have hii:=ze (E:=B.erase z) (S:={v}) (R:=R_s) hcr.1 hcr.2.2.2
    (fun r hr=>Finset.disjoint_singleton_right.mpr (disjoint_left.mp (hcr.1 r hr).2.2 (hia r hr).1))
   have hij:=z10 (E:=(B.erase z)\{v}) (S:={y}) (R:=R_s.image fun r=>(r.1\{v},r.2)) hii.2.1 hii.2.2
    (fun g hg=>by rcases mem_image.mp hg with ⟨r,hr,rfl⟩;exact Finset.disjoint_singleton_right.mpr (disjoint_right.mp (hcr.1 r hr).2.2 (hia r hr).2 |> fun h h' =>h (mem_sdiff.mp h').1))
   let R_s':=(R_s.image fun r=>(r.1\{v},r.2)).image fun g=>(g.1,g.2\{y})
   have hRs'_le: ∑ g∈R_s',z5 g≤1 / 2:=by
    by_cases hoe:∃ g0∈R_s',g0.1=∅∨g0.2=∅
    · rcases hoe with ⟨g0,hg0,he⟩
      dsimp only[R_s'] at hg0 ⊢;rw[z18 hij.2.2 hg0 he,sum_singleton];rcases mem_image.mp hg0 with ⟨g1,hg1,rfl⟩;rcases mem_image.mp hg1 with ⟨r,hr,rfl⟩;have hc1:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hia r hr).1);have hc2:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hia r hr).2);rw[card_singleton] at hc1 hc2;have hg_r:=hcr.2.2.1 r hr
      exact (z19 (k:=1) (by dsimp only;omega)).trans (by norm_num)
    · push Not at hoe;exact z15 hij.2.1 (fun g hg=>⟨(hoe g hg).1,(hoe g hg).2⟩) hij.2.2
   have hRs_le: ∑ r∈R_s,z5 r≤1 / 8:=by
    have heq: ∑ r∈R_s,z5 r=(1 / 4:ℚ)* ∑ g∈R_s',z5 g:=by
     rw[mul_sum,sum_image hij.1,sum_image hii.1];refine sum_congr rfl fun r hr=>?_;have hc1:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hia r hr).1);have hc2:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hia r hr).2);rw[card_singleton] at hc1 hc2
     unfold z5;dsimp only;rw[show #r.1+#r.2=(#(r.1\{v})+#(r.2\{y}))+2 by omega,pow_add];norm_num
    rw[heq];linarith
   have hpm:=z38 P_s R_s (fun p hp=>⟨(hhw p hp).1,(hhw p hp).2.1⟩)
    (fun p hp=>Finset.mem_image_of_mem _ hp) hcr.1
   have hfk:(2:ℚ)^#(B.erase z)=(1 / 2:ℚ)*(2:ℚ)^#B:=by
    rw[card_erase_of_mem hzB]
    have:=card_pos.mpr ⟨z,hzB⟩
    conv_rhs=>rw[show #B=(#B - 1)+1 by omega,pow_succ];ring
   have hik:(0:ℚ)<(2:ℚ)^#B:=by positivity
   rw[div_le_iff₀ hik]
   have:(#(mkH z∩star (mkH z)):ℚ)≤(#P_s:ℚ):=by exact_mod_cast hhv
   rw[hfk] at hpm;nlinarith
  have hil:∀ (E:Finset (ZMod M)) (w0:ZMod M) (P:Finset (Finset (ZMod M)×Finset (ZMod M)))
   (R':Finset (SRow (ZMod M))) (g:ℤ),
   w0∈E→(∀ p∈P,p.1⊆E∧p.2⊆E∧w0∉p.1∧(#p.1:ℤ) - #p.2=g)→
   (∀ p∈P,((p.1\p.2),(p.2\p.1)\{w0})∈R')→
   (∀ r∈R',r.1⊆E\{w0}∧r.2⊆E\{w0}∧Disjoint r.1 r.2)→
   (∀ p1∈P,∀ p2∈P,(p1.1\p1.2,p1.2\p1.1)=(p2.1\p2.2,p2.2\p2.1)→ p1.1∩p1.2=p2.1∩p2.2→ p1=p2)→
   (#P:ℚ)≤(1 / 2:ℚ)*(2:ℚ)^#E* ∑ r∈R',z5 r:=by
   intro E w0 P R' g hw0E hPE hmap hRsub huniq;have hga:P⊆R'.biUnion fun r=>P.filter fun p=>(p.1\p.2,(p.2\p.1)\{w0})=r:=
    fun p hp=>mem_biUnion.mpr ⟨_,hmap p hp,mem_filter.mpr ⟨hp,rfl⟩⟩
   have hle:#P≤ ∑ r∈R',2^(#(E\{w0}) - (#r.1+#r.2)):=
    (card_le_card hga).trans (Finset.card_biUnion_le.trans (sum_le_sum fun r hr=>by
     let fib:=P.filter fun p=>(p.1\p.2,(p.2\p.1)\{w0})=r
     have hin:fib.image (fun p=>p.1∩p.2)⊆((E\{w0})\(r.1∪r.2)).powerset:=fun I hI=>by
      rcases mem_image.mp hI with ⟨p,hp,rfl⟩;have ⟨h1E,_,hnw0,_⟩:=hPE p (mem_filter.mp hp).1;have heq:=(mem_filter.mp hp).2;have hr1:p.1\p.2=r.1:=congrArg Prod.fst heq;have hr2:(p.2\p.1)\{w0}=r.2:=congrArg Prod.snd heq;refine mem_powerset.mpr fun x hx=>?_;have ⟨h1,h2⟩:=mem_inter.mp hx;have hxw:x≠ w0:=fun h=>hnw0 (h ▸ h1)
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h1E h1,by simp[hxw]⟩,fun hu=>?_⟩;rcases mem_union.mp hu with ha | hb
      · rw[← hr1] at ha;exact (mem_sdiff.mp ha).2 h2
      · rw[← hr2] at hb;exact (mem_sdiff.mp (mem_sdiff.mp hb).1).2 h1
     have hir:Set.InjOn (fun p:Finset (ZMod M)×Finset (ZMod M)=>p.1∩p.2) fib:=fun p1 h1 p2 h2 heq=>by
      have e1:=(mem_filter.mp h1).2;have e2:=(mem_filter.mp h2).2;have hp1:=hPE p1 (mem_filter.mp h1).1;have hp2:=hPE p2 (mem_filter.mp h2).1;have a1:p1.1\p1.2=p2.1\p2.2:=(congrArg Prod.fst e1).trans (congrArg Prod.fst e2).symm;have b2:(p1.2\p1.1)\{w0}=(p2.2\p2.1)\{w0}:=(congrArg Prod.snd e1).trans (congrArg Prod.snd e2).symm
      have hiu:p1.1=p2.1:=by
       have hi:p1.1∩p1.2=p2.1∩p2.2:=heq;rw[← Finset.sdiff_union_inter p1.1 p1.2,← Finset.sdiff_union_inter p2.1 p2.2,a1,hi]
      have hcard_eq:#p1.2=#p2.2:=by
       have h1:=hp1.2.2.2;have h2:=hp2.2.2.2;rw[hiu] at h1;omega
      have hiv:p1.2\{w0}=p2.2\{w0}:=by
       ext x;simp only[mem_sdiff,mem_singleton];have hiw:∀ (p:Finset (ZMod M)×Finset (ZMod M)),w0∉p.1→
        (x∈p.2∧x≠ w0↔x∈(p.2\p.1)\{w0}∨x∈p.1∩p.2):=fun p hnp=>by
        constructor
        · rintro ⟨h2,hne⟩;by_cases h1:x∈p.1
          · exact Or.inr (mem_inter.mpr ⟨h1,h2⟩)
          · exact Or.inl (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h2,h1⟩,by simp[hne]⟩)
        · rintro (h | h)
          · exact ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,by simpa using (mem_sdiff.mp h).2⟩
          · exact ⟨(mem_inter.mp h).2,fun he=>hnp (he ▸ (mem_inter.mp h).1)⟩
       have hi:p1.1∩p1.2=p2.1∩p2.2:=heq;rw[hiw p1 hp1.2.2.1,hiw p2 hp2.2.2.1,b2,hi]
      have hix:w0∈p1.2↔w0∈p2.2:=by
       by_contra hne_iff
       have hc1:#(p1.2\{w0})=#(p2.2\{w0}):=congrArg Finset.card hiv;by_cases h1w:w0∈p1.2
       · have h2w:w0∉p2.2:=fun h=>hne_iff (iff_of_true h1w h)
         rw[Finset.card_sdiff_of_subset (singleton_subset_iff.mpr h1w),card_singleton,
          Finset.sdiff_singleton_eq_erase,erase_eq_of_notMem h2w] at hc1
         have:=card_pos.mpr ⟨w0,h1w⟩;omega
       · have h2w:w0∈p2.2:=by by_contra h;exact hne_iff (iff_of_false h1w h)
         rw[Finset.sdiff_singleton_eq_erase,erase_eq_of_notMem h1w,
          Finset.card_sdiff_of_subset (singleton_subset_iff.mpr h2w),card_singleton] at hc1
         have:=card_pos.mpr ⟨w0,h2w⟩;omega
      have hiz:p1.2=p2.2:=by
       ext x;by_cases hxw:x=w0
       · subst hxw;exact hix
       · have:=Finset.ext_iff.mp hiv x;simpa[hxw] using this
      exact Prod.ext hiu hiz
     have hc:=(card_image_of_injOn hir).symm.trans_le (card_le_card hin);rw[Finset.card_powerset,Finset.card_sdiff_of_subset (union_subset (hRsub r hr).1 (hRsub r hr).2.1),
      card_union_of_disjoint (hRsub r hr).2.2] at hc
     exact hc))
   have heh:(2:ℚ)^#(E\{w0})=(1 / 2:ℚ)*(2:ℚ)^#E:=by
    rw[Finset.card_sdiff_of_subset (singleton_subset_iff.mpr hw0E),card_singleton]
    have:=card_pos.mpr ⟨w0,hw0E⟩
    conv_rhs=>rw[show #E=(#E - 1)+1 by omega,pow_succ];ring
   calc (#P:ℚ)≤ ∑ r∈R',(2:ℚ)^(#(E\{w0}) - (#r.1+#r.2)):=by exact_mod_cast hle
     _ = (2:ℚ)^#(E\{w0})* ∑ r∈R',z5 r:=by
           rw[mul_sum];refine sum_congr rfl fun r hr=>?_;unfold z5
           have hle_c:#r.1+#r.2≤#(E\{w0}):=by
             rw[← card_union_of_disjoint (hRsub r hr).2.2];exact card_le_card (union_subset (hRsub r hr).1 (hRsub r hr).2.1)
           have hfk:(2:ℚ)^#(E\{w0})=(2:ℚ)^(#(E\{w0}) - (#r.1+#r.2))*(2:ℚ)^(#r.1+#r.2):=by
             rw[← pow_add];congr 1;omega
           rw[hfk];field_simp
     _ = _:=by rw[heh]
  let v0:=x0 - c1;let z0:=x0 - c2
  have hja:v0≠ z0:=fun h=>hc12 (by dsimp[v0,z0] at h;linear_combination -h)
  have hjb:4≤#(dom B (-v0)):=by rw[her];exact h4c1
  have hjc:3≤#(dom B (-z0)):=by rw[her];exact h3c2
  have hjd:(0:ZMod M)∈dom B (-v0):=hep x0 c1 hx1;have hje:(0:ZMod M)∈dom B (-z0):=hep x0 c2 hx2;have hjf:∀ (v z:ZMod M),v≠ z→3≤#(dom B (-v))→0∈dom B (-v)→
   3≤#(dom B (-z))→0∈dom B (-z)→3*v∈B→3*z∉B→
   (13 / 8:ℚ)<1+(2:ℚ)*(#(mkH v∩mkH z):ℚ) / (2:ℚ)^#B+
    (#(mkH v∩star (mkH v)):ℚ) / (2:ℚ)^#B+
    (#(mkH z∩star (mkH z)):ℚ) / (2:ℚ)^#B+
    (2:ℚ)*(#((mkH v∩star (mkH z))\star (mkH v)):ℚ) / (2:ℚ)^#B→ False:=by
   intro v z hne h3v h0v h3z h0z h3vB h3znB hD1;have hvi:=hal v h3v h0v;have hzi:=hal z h3z h0z;have hvB:=hvi.1;have hzB:=hzi.1;have hLv:=hvi.2.2.2.2.2.2.2.2.1;have hdo:=(hdj v z hne h3v h0v h3z h0z).1
   set E:=B\{v,z}
   have hjh:(2:ℚ)^#E=(1 / 4:ℚ)*(2:ℚ)^#B:=by
    have hc:=card_sdiff_add_card_eq_card (show ({v,z}:Finset (ZMod M))⊆B by intro u hu;simp at hu;exact hu.elim (· ▸ hvB) (· ▸ hzB))
    rw[Finset.card_pair hne] at hc;change #E+2=#B at hc
    rw[show #B=#E+2 by omega,pow_add];ring
   have hji:3*v≠ v:=fun h=>hvi.2.1 (j hvB l (by linear_combination h))
   rcases hgh v z hne h3v h0v h3z h0z true (fun _ => h3vB) with ⟨Pt,hXPt,hPtp,hPtcr,hPtuniq⟩
   have hjj:∀ p∈Pt,p.1⊆E∧p.2⊆E∧#p.1=#p.2+1∧ ∑ x∈p.1,x - ∑ x∈p.2,x=v+2*z∧3*v∉p.1:=fun p hp=>by
    have hp':=hPtp p hp;rcases hp'.2.2.1 with ⟨_,_,hn⟩ | ⟨hl,hs,_⟩ | ⟨_,_,hn,_⟩
    · exact absurd h3vB hn
    · exact ⟨hp'.1,hp'.2.1,hl,hs,hp'.2.2.2 rfl⟩
    · exact absurd h3vB hn
   have hjk:z4 (Pt.image fun p=>(p.1\p.2,p.2\p.1)):=fun r1 h1 r2 h2 hne' =>by
    rcases mem_image.mp h1 with ⟨p1,hp1,rfl⟩;rcases mem_image.mp h2 with ⟨p2,hp2,rfl⟩;exact hPtcr p1 hp1 p2 hp2 hne'
   have hjl:∀ (E':Finset (ZMod M)) (G:Finset (SRow (ZMod M))),
    (∀ r∈G,r.1⊆E' ∧r.2⊆E' ∧Disjoint r.1 r.2)→ z4 G→
    (∀ r∈G,1≤#r.1+#r.2)→ ∑ r∈G,z5 r≤1 / 2:=fun E' G hGs hGcr hGsz=>by
    by_cases hoe:∃ r0∈G,r0.1=∅∨r0.2=∅
    · rcases hoe with ⟨r0,hr0,he⟩;rw[z18 hGcr hr0 he,sum_singleton]
      exact (z19 (hGsz r0 hr0)).trans (by norm_num)
    · push Not at hoe;exact z15 hGs (fun r hr=>⟨(hoe r hr).1,(hoe r hr).2⟩) hGcr
   by_cases hyB:v+2*z∈B
   · have hLz:=hD3 v z hne h3v h0v h3z h0z hyB
     by_cases hoi:3*v=z
     ·
      by_cases h7v:7*v=0
      ·
       have hJ0:#(mkH v∩mkH z)=0:=by
        by_contra hef
        rcases card_pos.mp (Nat.pos_of_ne_zero hef) with ⟨q,hq⟩;have ⟨h1,h2⟩:=mem_inter.mp hq;rcases mem_image.mp h1 with ⟨C,hCf,rfl⟩;rcases mem_image.mp h2 with ⟨D,hDf,heq2⟩;have hd:=(hdj v z hne h3v h0v h3z h0z).2.1 C D
         (mem_powerset.mp (mem_filter.mp hCf).1) (mem_powerset.mp (mem_filter.mp hDf).1)
         (mem_filter.mp hCf).2 (mem_filter.mp hDf).2 heq2.symm
        have hzQ:z∉D\{v}:=fun h=>(mem_sdiff.mp (hd.2.2.2.2.1 h)).2 (by simp)
        have hjo: ∑ x∈C\{z},x= ∑ x∈insert z (D\{v}),x:=by
         rw[sum_insert hzQ];have h2vz:2*(v - z)=z:=by linear_combination -h7v+3*hoi
         linear_combination hd.2.2.2.2.2+h2vz
        have hc1:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hd.2.1);have hc2:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hd.2.2.1);rw[card_singleton] at hc1 hc2
        let m:ZMod M→ℕ:=fun u=>(if u∈C\{z} then 1 else 0)+(if u=0 then 1 else 0)
        have hmc: ∑ u∈B,m u=#(insert z (D\{v})):=by
         rw[show ∑ u∈B,m u=_ from sum_add_distrib,z36 (hd.2.2.2.1.trans sdiff_subset),
          show ∑ u∈B,(if u=0 then 1 else 0)=1 by simp[l],card_insert_of_notMem hzQ];omega
        have hms: ∑ u∈B,(m u:ZMod M)*u= ∑ u∈insert z (D\{v}),u:=by
         have hrw: ∑ u∈B,(m u:ZMod M)*u=(∑ u∈B,((if u∈C\{z} then 1 else 0:ℕ):ZMod M)*u)+ ∑ u∈B,if u=0 then u else 0:=by
          rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m];push_cast;split_ifs <;> ring
         have hz0: ∑ u∈B,(if u=0 then u else 0)=0:=by simp
         rw[hrw,z37 (hd.2.2.2.1.trans sdiff_subset),hz0,add_zero,hjo]
        have hdu:=z2 hB (Finset.insert_subset hzB (hd.2.2.2.2.1.trans sdiff_subset)) m hmc hms z hzB;have hjr:z∈insert z (D\{v}):=Finset.mem_insert_self _ _
        have hjs:z∉C\{z}:=by simp
        dsimp[m] at hdu;simp only[hjr,ite_true,hjs,ite_false,hzi.2.1,zero_add] at hdu;omega
       have hK':(#((mkH v∩star (mkH z))\star (mkH v)):ℚ) / (2:ℚ)^#B≤1 / 8:=by
        let Rt:=Pt.image fun p=>(p.1\p.2,p.2\p.1)
        have hju:∀ r∈Rt,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2:=fun r hr=>by
         rcases mem_image.mp hr with ⟨p,hp,rfl⟩;exact ⟨sdiff_subset.trans (hjj p hp).1,sdiff_subset.trans (hjj p hp).2.1,disjoint_sdiff_sdiff⟩
        have hRt_le:=hjl E Rt hju hjk (fun r hr=>by
         rcases mem_image.mp hr with ⟨p,hp,rfl⟩;have h1:=Finset.card_sdiff_add_card_inter p.1 p.2;have h2:=Finset.card_sdiff_add_card_inter p.2 p.1;rw[inter_comm] at h2
         have:=(hjj p hp).2.2.1;dsimp only;omega)
        have hpm:=z38 Pt Rt (fun p hp=>⟨(hjj p hp).1,(hjj p hp).2.1⟩) (fun p hp=>Finset.mem_image_of_mem _ hp) hju
        have hik:(0:ℚ)<(2:ℚ)^#B:=by positivity
        rw[div_le_iff₀ hik]
        have hc:(#((mkH v∩star (mkH z))\star (mkH v)):ℚ)≤(#Pt:ℚ):=by exact_mod_cast hXPt
        rw[hjh] at hpm;nlinarith
       simp only[hJ0,Nat.cast_zero,mul_zero,zero_div] at hD1;rw[mul_div_assoc] at hD1;linarith
      ·
       exfalso;apply hes x0 (-v) 0
        (mem_filter.mpr ⟨l,by convert hvB using 1;ring⟩)
       refine ⟨mem_filter.mpr ⟨by convert hvB using 1;ring,by convert h3vB using 1;ring⟩,
        mem_filter.mpr ⟨by convert h3vB using 1;ring,by convert hyB using 1;linear_combination 2*hoi⟩,
        by convert hyB using 1;linear_combination 2*hoi,
        fun he=>hzi.2.1 (by linear_combination he - hoi),
        fun he=>h7v (by linear_combination he)⟩
     ·
      have hJ:=(hdj v z hne h3v h0v h3z h0z).2.2.1
      have hjv:3*v∈E:=mem_sdiff.mpr ⟨h3vB,by simp[hji,hoi]⟩
      let R':=Pt.image fun p=>(p.1\p.2,(p.2\p.1)\{3*v})
      have hjw:∀ r∈R',r.1⊆E\{3*v}∧r.2⊆E\{3*v}∧Disjoint r.1 r.2:=fun r hr=>by
       rcases mem_image.mp hr with ⟨p,hp,rfl⟩
       exact ⟨fun x hx=>mem_sdiff.mpr ⟨(hjj p hp).1 (mem_sdiff.mp hx).1,by rw[mem_singleton];intro he;exact (hjj p hp).2.2.2.2 (he ▸ (mem_sdiff.mp hx).1)⟩,
        Finset.sdiff_subset_sdiff (sdiff_subset.trans (hjj p hp).2.1) Subset.rfl,
        Disjoint.mono Subset.rfl sdiff_subset disjoint_sdiff_sdiff⟩
      have hjx:z4 R':=fun r1 h1 r2 h2 hne' =>by
       rcases mem_image.mp h1 with ⟨p1,hp1,rfl⟩;rcases mem_image.mp h2 with ⟨p2,hp2,rfl⟩
       have ⟨c1,c2⟩:=hPtcr p1 hp1 p2 hp2 (fun heq=>by
        apply hne';have hf:p1.1\p1.2=p2.1\p2.2:=congrArg Prod.fst heq;have hs:p1.2\p1.1=p2.2\p2.1:=congrArg Prod.snd heq
        exact Prod.ext hf (by dsimp only;rw[hs]))
       exact ⟨let ⟨x,hx⟩:=c1;⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_sdiff.mpr ⟨(mem_inter.mp hx).2,by rw[mem_singleton];intro he;exact (hjj p1 hp1).2.2.2.2 (he ▸ (mem_sdiff.mp (mem_inter.mp hx).1).1)⟩⟩⟩,
        let ⟨x,hx⟩:=c2;⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_sdiff.mpr ⟨(mem_inter.mp hx).2,by rw[mem_singleton];intro he;exact (hjj p2 hp2).2.2.2.2 (he ▸ (mem_sdiff.mp (mem_inter.mp hx).1).1)⟩⟩⟩⟩
      have hjy:=hjl (E\{3*v}) R' hjw hjx (fun r hr=>by
       rcases mem_image.mp hr with ⟨p,hp,rfl⟩;have h1:=Finset.card_sdiff_add_card_inter p.1 p.2;have h2:=Finset.card_sdiff_add_card_inter p.2 p.1;rw[inter_comm] at h2
       have:=(hjj p hp).2.2.1;dsimp only;omega)
      have hpm:=hil E (3*v) Pt R' 1 hjv
       (fun p hp=>⟨(hjj p hp).1,(hjj p hp).2.1,(hjj p hp).2.2.2.2,by have:=(hjj p hp).2.2.1;omega⟩)
       (fun p hp=>Finset.mem_image_of_mem _ hp) hjw hPtuniq
      have hK':(#((mkH v∩star (mkH z))\star (mkH v)):ℚ) / (2:ℚ)^#B≤1 / 16:=by
       have hik:(0:ℚ)<(2:ℚ)^#B:=by positivity
       rw[div_le_iff₀ hik]
       have hc:(#((mkH v∩star (mkH z))\star (mkH v)):ℚ)≤(#Pt:ℚ):=by exact_mod_cast hXPt
       rw[hjh] at hpm;nlinarith
      rw[mul_div_assoc,mul_div_assoc] at hD1;linarith
   ·
    have hLz:=hzi.2.2.2.2.2.2.2.2.2.1 h3znB;by_cases hD4:∃ x∈E,∃ w∈E,x - w=2*(v - z)
    ·
     rcases hD4 with ⟨x,hxE,w,hwE,hxw⟩;have hxB:=sdiff_subset hxE;have hwB:=sdiff_subset hwE
     have hjz:x≠3*v:=fun h=>by
      have hw':w=v+2*z:=by linear_combination h - hxw
      exact hyB (hw' ▸ hwB)
     have hJ:=(hdj v z hne h3v h0v h3z h0z).2.2.1
     let Rt:=Pt.image fun p=>(p.1\p.2,p.2\p.1)
     have hju:∀ r∈Rt,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2:=fun r hr=>by
      rcases mem_image.mp hr with ⟨p,hp,rfl⟩;exact ⟨sdiff_subset.trans (hjj p hp).1,sdiff_subset.trans (hjj p hp).2.1,disjoint_sdiff_sdiff⟩
     have hkb:∀ r∈Rt,#r.1=#r.2+1∧ ∑ u∈r.1,u - ∑ u∈r.2,u=v+2*z∧3*v∉r.1:=fun r hr=>by
      rcases mem_image.mp hr with ⟨p,hp,rfl⟩;have hc1:=Finset.card_sdiff_add_card_inter p.1 p.2;have hc2:=Finset.card_sdiff_add_card_inter p.2 p.1;rw[inter_comm] at hc2;have hs1:=Finset.sum_sdiff (inter_subset_left (s₁:=p.1) (s₂:=p.2)) (f:=id);have hs2:=Finset.sum_sdiff (inter_subset_right (s₁:=p.1) (s₂:=p.2)) (f:=id);rw[Finset.sdiff_inter_self_left] at hs1;rw[Finset.sdiff_inter_self_right] at hs2;dsimp[id] at hs1 hs2;have pi:=hjj p hp
      exact ⟨by dsimp only;omega,by linear_combination pi.2.2.2.1+hs1 - hs2,fun h=>pi.2.2.2.2 (mem_sdiff.mp h).1⟩
     have hkc:∀ r∈Rt,x∈r.1:=fun r hr=>by
      have ⟨hl,hs,hn3⟩:=hkb r hr;have ⟨hr1,hr2,_⟩:=hju r hr
      by_contra hnx
      let m:ZMod M→ℕ:=fun u=>(if u∈r.2 then 1 else 0)+(if u=3*v then 1 else 0)+(if u=w then 1 else 0)
      have hmc: ∑ u∈B,m u=#(insert x r.1):=by
       simp only[m,sum_add_distrib,z36 (hr2.trans sdiff_subset)]
       rw[show ∑ u∈B,(if u=3*v then 1 else 0)=1 by simp[h3vB],
        show ∑ u∈B,(if u=w then 1 else 0)=1 by simp[hwB],card_insert_of_notMem hnx];omega
      have hms: ∑ u∈B,(m u:ZMod M)*u= ∑ u∈insert x r.1,u:=by
       have hrw: ∑ u∈B,(m u:ZMod M)*u=(∑ u∈B,((if u∈r.2 then 1 else 0:ℕ):ZMod M)*u)+
        (∑ u∈B,if u=3*v then u else 0)+ ∑ u∈B,if u=w then u else 0:=by
        simp_rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m];push_cast;split_ifs <;> ring
       rw[hrw,z37 (hr2.trans sdiff_subset),show ∑ u∈B,(if u=3*v then u else 0)=3*v by simp[h3vB],show ∑ u∈B,(if u=w then u else 0)=w by simp[hwB],sum_insert hnx]
       linear_combination -hs - hxw
      have hdu:=z2 hB (Finset.insert_subset hxB (hr1.trans sdiff_subset)) m hmc hms (3*v) h3vB
      have:3*v∉insert x r.1:=by simp[hjz.symm,hn3]
      dsimp[m] at hdu;simp only[ite_true,this,ite_false] at hdu;omega
     have hpm:=z38 Pt Rt (fun p hp=>⟨(hjj p hp).1,(hjj p hp).2.1⟩) (fun p hp=>Finset.mem_image_of_mem _ hp) hju
     have hK'32:(#((mkH v∩star (mkH z))\star (mkH v)):ℚ) / (2:ℚ)^#B≤1 / 32:=by
      by_cases hoi:3*v=z
      · have hii:=ze (E:=E) (S:={x}) (R:=Rt) hju hjk
         (fun r hr=>Finset.disjoint_singleton_right.mpr (disjoint_left.mp (hju r hr).2.2 (hkc r hr)))
        let R1:=Rt.image fun r=>(r.1\{x},r.2)
        have hhf: ∑ r∈Rt,z5 r=(1 / 2:ℚ)* ∑ g∈R1,z5 g:=by
         rw[mul_sum,sum_image hii.1];refine sum_congr rfl fun r hr=>?_;have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hkc r hr));rw[card_singleton] at hc
         unfold z5;dsimp only;rw[show #r.1+#r.2=(#(r.1\{x})+#r.2)+1 by omega,pow_succ];ring
        have hkd:∀ r∈Rt,w∈r.2:=fun r hr=>by
         have ⟨hl,hs,_⟩:=hkb r hr;have ⟨hr1,hr2,hdr⟩:=hju r hr
         by_contra hnw
         have hke:z∉r.2:=fun h=>(mem_sdiff.mp (hr2 h)).2 (by simp)
         have hkf:w≠ z:=fun h=>(mem_sdiff.mp hwE).2 (by simp[h])
         let m:ZMod M→ℕ:=fun u=>(if u∈r.1 then 1 else 0)+(if u=x then 1 else 0)
         have hmc: ∑ u∈B,m u=#(insert z (insert w r.2)):=by
          rw[sum_add_distrib,z36 (hr1.trans sdiff_subset),
           show ∑ u∈B,(if u=x then 1 else 0)=1 by simp[hxB],
           card_insert_of_notMem (by simp[hkf.symm,hke]),card_insert_of_notMem hnw];omega
         have hms: ∑ u∈B,(m u:ZMod M)*u= ∑ u∈insert z (insert w r.2),u:=by
          have hrw: ∑ u∈B,(m u:ZMod M)*u=(∑ u∈B,((if u∈r.1 then 1 else 0:ℕ):ZMod M)*u)+ ∑ u∈B,if u=x then u else 0:=by
           rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m];push_cast;split_ifs <;> ring
          rw[hrw,z37 (hr1.trans sdiff_subset),show ∑ u∈B,(if u=x then u else 0)=x by simp[hxB],
           sum_insert (by simp[hkf.symm,hke]),sum_insert hnw]
          linear_combination hs+hxw+hoi
         have hdu:=z2 hB (Finset.insert_subset hzB (Finset.insert_subset hwB (hr2.trans sdiff_subset))) m hmc hms x hxB
         have hkg:x≠ w:=fun h=>hne (j hvB hzB (by linear_combination -hxw+h))
         have hkh:x≠ z:=fun h=>(mem_sdiff.mp hxE).2 (by simp[h])
         have:x∉insert z (insert w r.2):=by simp[hkh,hkg,disjoint_left.mp hdr (hkc r hr)]
         dsimp[m] at hdu;simp only[ite_true,this,ite_false] at hdu;omega
        have hij:=z10 (E:=E\{x}) (S:={w}) (R:=R1) hii.2.1 hii.2.2
         (fun g hg=>by rcases mem_image.mp hg with ⟨r,hr,rfl⟩;exact Finset.disjoint_singleton_right.mpr (fun h=>disjoint_right.mp (hju r hr).2.2 (hkd r hr) (mem_sdiff.mp h).1))
        let R2:=R1.image fun g=>(g.1,g.2\{w})
        have hhh: ∑ g∈R1,z5 g=(1 / 2:ℚ)* ∑ h∈R2,z5 h:=by
         rw[mul_sum,sum_image hij.1];refine sum_congr rfl fun g hg=>?_;rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hkd r hr));rw[card_singleton] at hc
         unfold z5;dsimp only;rw[show #(r.1\{x})+#r.2=(#(r.1\{x})+#(r.2\{w}))+1 by omega,pow_succ];ring
        have hki:=hjl ((E\{x})\{w}) R2 hij.2.1 hij.2.2 (fun h hh=>by
         rcases mem_image.mp hh with ⟨g,hg,rfl⟩;rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have ⟨hl,_,_⟩:=hkb r hr;have hc1:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hkc r hr));rw[card_singleton] at hc1;have hc2:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hkd r hr));rw[card_singleton] at hc2;dsimp only;omega)
        have hik:(0:ℚ)<(2:ℚ)^#B:=by positivity
        rw[div_le_iff₀ hik]
        have hc:(#((mkH v∩star (mkH z))\star (mkH v)):ℚ)≤(#Pt:ℚ):=by exact_mod_cast hXPt
        rw[hjh] at hpm;nlinarith
      ·
       have hkj:3*v∈E\{x}:=mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h3vB,by simp[hji,hoi]⟩,by simp[hjz.symm]⟩
       have hkk:∀ p∈Pt,x∈p.1∧x∉p.2:=fun p hp=>
        mem_sdiff.mp (hkc (p.1\p.2,p.2\p.1) (Finset.mem_image_of_mem _ hp))
       let P1:=Pt.image fun p=>(p.1\{x},p.2)
       have hkl:#P1=#Pt:=card_image_of_injOn fun p1 h1 p2 h2 heq=>
        Prod.ext (by
         have e1:p1.1\{x}=p2.1\{x}:=congrArg Prod.fst heq;rw[Finset.sdiff_singleton_eq_erase,Finset.sdiff_singleton_eq_erase] at e1;rw[← insert_erase (hkk p1 h1).1,← insert_erase (hkk p2 h2).1,e1]) (Prod.mk.inj heq).2
       let R2:=P1.image fun p=>(p.1\p.2,(p.2\p.1)\{3*v})
       have hkm:∀ p∈P1,p.1⊆E\{x}∧p.2⊆E\{x}∧3*v∉p.1∧(#p.1:ℤ) - #p.2=0:=fun p hp=>by
        rcases mem_image.mp hp with ⟨q,hq,rfl⟩;have qi:=hjj q hq;have hxq:=hkk q hq;have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hxq.1);rw[card_singleton] at hc
        exact ⟨Finset.sdiff_subset_sdiff qi.1 Subset.rfl,fun u hu=>mem_sdiff.mpr ⟨qi.2.1 hu,by rw[mem_singleton];intro he;exact hxq.2 (he ▸ hu)⟩,
         fun h=>qi.2.2.2.2 (mem_sdiff.mp h).1,by dsimp only;omega⟩
       have hko:∀ r∈R2,r.1⊆(E\{x})\{3*v}∧r.2⊆(E\{x})\{3*v}∧Disjoint r.1 r.2:=fun r hr=>by
        rcases mem_image.mp hr with ⟨p,hp,rfl⟩;have pi:=hkm p hp
        exact ⟨fun u hu=>mem_sdiff.mpr ⟨pi.1 (mem_sdiff.mp hu).1,by rw[mem_singleton];intro he;exact pi.2.2.1 (he ▸ (mem_sdiff.mp hu).1)⟩,
         Finset.sdiff_subset_sdiff (sdiff_subset.trans pi.2.1) Subset.rfl,
         Disjoint.mono Subset.rfl sdiff_subset disjoint_sdiff_sdiff⟩
       have hkp:z4 R2:=fun r1 h1 r2 h2 hne' =>by
        rcases mem_image.mp h1 with ⟨p1,hp1,rfl⟩;rcases mem_image.mp h2 with ⟨p2,hp2,rfl⟩;rcases mem_image.mp hp1 with ⟨q1,hq1,rfl⟩;rcases mem_image.mp hp2 with ⟨q2,hq2,rfl⟩
        have hkq:∀ (q:Finset (ZMod M)×Finset (ZMod M)),(q.1\{x})\q.2=(q.1\q.2)\{x}:=fun q=>by
         ext u;simp only[mem_sdiff,mem_singleton];exact ⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨⟨h1,h3⟩,h2⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨⟨h1,h2⟩,h3⟩⟩
        have hkr:∀ (q:Finset (ZMod M)×Finset (ZMod M)),q∈Pt→ q.2\(q.1\{x})=q.2\q.1:=fun q hq=>by
         ext u;simp only[mem_sdiff,mem_singleton];exact ⟨fun ⟨h2,hn⟩=>⟨h2,fun h1=>hn ⟨h1,fun he=>(hkk q hq).2 (he ▸ h2)⟩⟩,fun ⟨h2,h1⟩=>⟨h2,fun ⟨hu,_⟩=>h1 hu⟩⟩
        have hks:(q1.1\q1.2,q1.2\q1.1)≠(q2.1\q2.2,q2.2\q2.1):=fun heq=>by
         apply hne';dsimp only;have hf:q1.1\q1.2=q2.1\q2.2:=congrArg Prod.fst heq;have hs:q1.2\q1.1=q2.2\q2.1:=congrArg Prod.snd heq;rw[hkq q1,hkr q1 hq1,hkq q2,hkr q2 hq2,hf,hs]
        have ⟨c1,c2⟩:=hPtcr q1 hq1 q2 hq2 hks;have hkt:∀ (a b:Finset (ZMod M)×Finset (ZMod M)),a∈Pt→ b∈Pt→
         ((a.1\a.2)∩(b.2\b.1)).Nonempty→
         (((a.1\{x})\a.2)∩((b.2\(b.1\{x}))\{3*v})).Nonempty:=fun a b ha hb ⟨u,hu⟩=>by
         have ⟨u1,u2⟩:=mem_inter.mp hu;have hux:u≠ x:=fun he=>(hkk b hb).2 (he ▸ (mem_sdiff.mp u2).1);have hu3:u≠3*v:=fun he=>(hjj a ha).2.2.2.2 (he ▸ (mem_sdiff.mp u1).1)
         exact ⟨u,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp u1).1,by simp[hux]⟩,(mem_sdiff.mp u1).2⟩,
          mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp u2).1,fun h=>(mem_sdiff.mp u2).2 (mem_sdiff.mp h).1⟩,by simp[hu3]⟩⟩⟩
        exact ⟨hkt q1 q2 hq1 hq2 c1,hkt q2 q1 hq2 hq1 c2⟩
       have hki:=hjl ((E\{x})\{3*v}) R2 hko hkp (fun r hr=>by
        rcases mem_image.mp hr with ⟨p,hp,rfl⟩;rcases mem_image.mp hp with ⟨q,hq,rfl⟩;have ri:=hkb (q.1\q.2,q.2\q.1) (Finset.mem_image_of_mem _ hq);have hxq:=hkk q hq
        have hsd1:(q.1\{x})\q.2=(q.1\q.2)\{x}:=by
         ext u;simp only[mem_sdiff,mem_singleton];exact ⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨⟨h1,h3⟩,h2⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨⟨h1,h2⟩,h3⟩⟩
        have hc1:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (show x∈q.1\q.2 from mem_sdiff.mpr hxq));rw[card_singleton] at hc1
        by_contra h0';dsimp only at h0';rw[hsd1] at h0'
        have h10:#((q.1\q.2)\{x})=0:=by omega
        have h20:#((q.2\(q.1\{x}))\{3*v})=0:=by omega
        have hkx:q.1\q.2={x}:=(eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr hxq)) (by simp;omega)).symm
        have hky:q.2\q.1=∅:=card_eq_zero.mp (by dsimp only at ri;rw[hkx,card_singleton] at ri;omega)
        have hs:=ri.2.1;dsimp only at hs;rw[hkx,hky,sum_singleton,sum_empty,sub_zero] at hs;exact hyB (hs ▸ hxB))
       have hkz:∀ p1∈P1,∀ p2∈P1,(p1.1\p1.2,p1.2\p1.1)=(p2.1\p2.2,p2.2\p2.1)→ p1.1∩p1.2=p2.1∩p2.2→ p1=p2:=fun p1 _ p2 _ heq hi=>
        Prod.ext (by rw[← Finset.sdiff_union_inter p1.1 p1.2,← Finset.sdiff_union_inter p2.1 p2.2,show p1.1\p1.2=p2.1\p2.2 from congrArg Prod.fst heq,hi])
         (by rw[← Finset.sdiff_union_inter p1.2 p1.1,← Finset.sdiff_union_inter p2.2 p2.1,show p1.2\p1.1=p2.2\p2.1 from congrArg Prod.snd heq,inter_comm p1.2 p1.1,inter_comm p2.2 p2.1,hi])
       have hpm1:=hil (E\{x}) (3*v) P1 R2 0 hkj hkm (fun p hp=>Finset.mem_image_of_mem _ hp) hko hkz
       have hlb:(2:ℚ)^#(E\{x})=(1 / 2:ℚ)*(2:ℚ)^#E:=by
        rw[Finset.card_sdiff_of_subset (singleton_subset_iff.mpr hxE),card_singleton]
        have:=card_pos.mpr ⟨x,hxE⟩
        conv_rhs=>rw[show #E=(#E - 1)+1 by omega,pow_succ];ring
       have hik:(0:ℚ)<(2:ℚ)^#B:=by positivity
       rw[div_le_iff₀ hik]
       have hc:(#((mkH v∩star (mkH z))\star (mkH v)):ℚ)≤(#P1:ℚ):=by rw[hkl];exact_mod_cast hXPt
       rw[hlb,hjh] at hpm1;nlinarith
     rw[mul_div_assoc,mul_div_assoc] at hD1;linarith
    ·
     have hJ:=(hdj v z hne h3v h0v h3z h0z).2.2.2 hD4
     rcases hgh v z hne h3v h0v h3z h0z false (by simp) with ⟨Pz,hXPz,hPzp,hPzcr,_⟩
     let R_z:=Pz.image fun p=>(p.1\p.2,p.2\p.1)
     have hlc:∀ r∈R_z,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2∧
      #r.1=#r.2+1∧1≤#r.2∧ ∑ u∈r.1,u - ∑ u∈r.2,u=v+2*z:=fun r hr=>by
      rcases mem_image.mp hr with ⟨p,hp,rfl⟩;have hp':=hPzp p hp
      have ⟨hl,hs⟩:#p.1=#p.2+1∧ ∑ u∈p.1,u - ∑ u∈p.2,u=v+2*z:=by
       rcases hp'.2.2.1 with ⟨_,_,hn⟩ | ⟨a,b,_⟩ | ⟨_,_,hn,_⟩
       · exact absurd h3vB hn
       · exact ⟨a,b⟩
       · exact absurd h3vB hn
      have hc1:=Finset.card_sdiff_add_card_inter p.1 p.2;have hc2:=Finset.card_sdiff_add_card_inter p.2 p.1;rw[inter_comm] at hc2;have hs1:=Finset.sum_sdiff (inter_subset_left (s₁:=p.1) (s₂:=p.2)) (f:=id);have hs2:=Finset.sum_sdiff (inter_subset_right (s₁:=p.1) (s₂:=p.2)) (f:=id);rw[Finset.sdiff_inter_self_left] at hs1;rw[Finset.sdiff_inter_self_right] at hs2;dsimp[id] at hs1 hs2
      have hib: ∑ u∈p.1\p.2,u - ∑ u∈p.2\p.1,u=v+2*z:=by linear_combination hs+hs1 - hs2
      have hld:1≤#(p.2\p.1):=by
       by_contra h0';have h20:#(p.2\p.1)=0:=by omega
       have h11:#(p.1\p.2)=1:=by omega
       rcases card_eq_one.mp h11 with ⟨u,hu⟩;rw[hu,card_eq_zero.mp h20,sum_singleton,sum_empty,sub_zero] at hib;exact hyB (hib ▸ sdiff_subset (hp'.1 (mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).1))
      exact ⟨sdiff_subset.trans hp'.1,sdiff_subset.trans hp'.2.1,disjoint_sdiff_sdiff,by dsimp only;omega,hld,hib⟩
     let P_s:=((B.erase z).powerset.filter fun C=>(C∩(z1a B (-z)).erase z).Nonempty).biUnion fun C=>
      ((B.erase z).powerset.filter fun D=>(D∩(z1a B (-z)).erase z).Nonempty∧
       (∑ u∈C,u - z,((#C+1:ℕ):ZMod 2))=
        ((∑ u∈B,u) - (∑ u∈D,u - z),(#B:ZMod 2) - ((#D+1:ℕ):ZMod 2))).image fun D=>
       (C,(B\D).erase z)
     have hhv:#(mkH z∩star (mkH z))≤#P_s:=by
      have hbw:mkH z∩star (mkH z)⊆P_s.image (fun p=>(∑ u∈p.1,u - z,((#p.1+1:ℕ):ZMod 2))):=fun q hq=>by
       have ⟨h1,h2⟩:=mem_inter.mp hq;rcases mem_image.mp h1 with ⟨C,hCf,rfl⟩;rcases mem_image.mp h2 with ⟨q',hq',heq2⟩;rcases mem_image.mp hq' with ⟨D,hDf,rfl⟩;exact mem_image.mpr ⟨(C,(B\D).erase z),mem_biUnion.mpr ⟨C,hCf,
        mem_image.mpr ⟨D,mem_filter.mpr ⟨(mem_filter.mp hDf).1,(mem_filter.mp hDf).2,heq2.symm⟩,rfl⟩⟩,rfl⟩
      exact (card_le_card hbw).trans Finset.card_image_le
     have hhw:∀ p∈P_s,p.1⊆B.erase z∧p.2⊆B.erase z∧ ∑ u∈p.1,u - ∑ u∈p.2,u=3*z∧#p.1=#p.2+1:=fun p hp=>by
      rcases mem_biUnion.mp hp with ⟨C,hCf,hD' ⟩;rcases mem_image.mp hD' with ⟨D,hDf,rfl⟩;have hau:=mem_powerset.mp (mem_filter.mp hCf).1;have hav:=mem_powerset.mp (mem_filter.mp hDf).1;have hCU:=(mem_filter.mp hCf).2;have hDU:=(mem_filter.mp hDf).2.1;have heq:=(mem_filter.mp hDf).2.2
      have hcf: ∑ u∈C,u+ ∑ u∈D,u= ∑ u∈B,u+2*z:=by linear_combination congrArg Prod.fst heq
      have hax:((#C+#D:ℕ):ZMod 2)=(#B:ZMod 2):=by
       have h20:(2:ZMod 2)=0:=by decide
       have:=congrArg Prod.snd heq;dsimp only at this;push_cast at this ⊢;linear_combination this - h20
      have hgk:#C+#D=#B:=by
       have hba:(#C+#D) % 2=#B % 2:=by
        rw[← ZMod.val_natCast (n:=2) (#C+#D),← ZMod.val_natCast (n:=2) #B,hax]
       rcases lt_trichotomy (#C+#D) #B with hlt | he | hgt
       · exfalso;rcases hgi z C hau hCU with ⟨m1,⟨x1,hx1B,hm12⟩,hmc1,hms1⟩
         rcases hgi z D hav hDU with ⟨m2,_,hmc2,hms2⟩
         exact z35 hB l Subset.rfl (fun u=>m1 u+m2 u) x1 hx1B (by omega)
          (by rw[sum_add_distrib];omega)
          (by have hrw: ∑ u∈B,((m1 u+m2 u:ℕ):ZMod M)*u=
               (∑ u∈B,(m1 u:ZMod M)*u)+ ∑ u∈B,(m2 u:ZMod M)*u:=by
               rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by push_cast;ring
              rw[hrw,hms1,hms2];linear_combination hcf)
       · exact he
       · exfalso;have hsc:=card_sdiff_add_card_eq_card (hav.trans (erase_subset _ _));have hsD:=Finset.sum_sdiff (hav.trans (erase_subset _ _)) (f:=id);dsimp[id] at hsD;have hgl:z∈B\D:=mem_sdiff.mpr ⟨hzB,fun h=>(mem_erase.mp (hav h)).1 rfl⟩
         let m:ZMod M→ℕ:=fun u=>(if u∈B\D then 1 else 0)+(if u=z then 2 else 0)
         exact z35 hB l (hau.trans (erase_subset _ _)) m z hzB (by dsimp[m];simp[hgl])
          (by rw[show ∑ u∈B,m u=_ from sum_add_distrib,z36 sdiff_subset,show ∑ u∈B,(if u=z then 2 else 0)=2 by simp[hzB]];omega)
          (by have hrw: ∑ u∈B,(m u:ZMod M)*u=(∑ u∈B,((if u∈B\D then 1 else 0:ℕ):ZMod M)*u)+ ∑ u∈B,if u=z then (2:ZMod M)*u else 0:=by
               rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m];push_cast;split_ifs <;> ring
              rw[hrw,z37 sdiff_subset,show ∑ u∈B,(if u=z then (2:ZMod M)*u else 0)=2*z by simp[hzB]];linear_combination hsD - hcf)
      have hgl:z∈B\D:=mem_sdiff.mpr ⟨hzB,fun h=>(mem_erase.mp (hav h)).1 rfl⟩;have hsc:=card_sdiff_add_card_eq_card (hav.trans (erase_subset _ _));have hce:=card_erase_of_mem hgl;have hhz:=card_pos.mpr ⟨z,hgl⟩;have hsD:=Finset.sum_sdiff (hav.trans (erase_subset _ _)) (f:=id);dsimp[id] at hsD;have hse:=Finset.add_sum_erase (B\D) id hgl;dsimp[id] at hse;exact ⟨hau,fun u hu=>mem_erase.mpr ⟨(mem_erase.mp hu).1,(mem_sdiff.mp (Finset.mem_of_mem_erase hu)).1⟩,
       by linear_combination hcf - hsD - hse,by dsimp only;omega⟩
     have hlg:=z39 (erase_subset _ _) hB (fun p hp=>⟨(hhw p hp).1,(hhw p hp).2.1⟩)
      (fun p hp=>(hhw p hp).2.2.1) (g:=1) (fun p hp=>by have:=(hhw p hp).2.2.2;omega)
     dsimp only at hlg
     let R_s:=P_s.image fun p=>(p.1\p.2,p.2\p.1)
     let R_s0:=R_s.filter fun r=>v∉r.1
     let R_s1:=R_s.filter fun r=>v∈r.1
     let R_s0':=R_s0.image fun r=>(r.1,r.2.erase v)
     let R_s1':=R_s1.image fun r=>(r.1.erase v,r.2)
     have hlh:∀ g∈R_s1',g.1⊆E∧g.2⊆E∧Disjoint g.1 g.2:=fun g hg=>by
      rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have ⟨hrS,hv1⟩:=mem_filter.mp hr;have ⟨h1,h2,hd⟩:=hlg.1 r hrS
      exact ⟨fun u hu=>mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (h1 (Finset.mem_of_mem_erase hu)),by simp[(mem_erase.mp hu).1,(mem_erase.mp (h1 (Finset.mem_of_mem_erase hu))).1]⟩,
       fun u hu=>mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (h2 hu),by rw[mem_insert,mem_singleton];exact fun h=>h.elim (fun he=>disjoint_left.mp hd hv1 (he ▸ hu)) (fun he=>(mem_erase.mp (h2 hu)).1 he)⟩,
       Disjoint.mono (erase_subset _ _) Subset.rfl hd⟩
     have hli:Set.InjOn (fun r:SRow (ZMod M)=>(r.1.erase v,r.2)) R_s1:=fun r1 h1 r2 h2 heq=>
      Prod.ext (by rw[← insert_erase (mem_filter.mp h1).2,← insert_erase (mem_filter.mp h2).2,show r1.1.erase v=r2.1.erase v from (Prod.mk.inj heq).1]) (Prod.mk.inj heq).2
     have hlj:z4 R_s1':=fun g1 h1 g2 h2 hne' =>by
      rcases mem_image.mp h1 with ⟨r1,hr1,rfl⟩;rcases mem_image.mp h2 with ⟨r2,hr2,rfl⟩
      have ⟨c1,c2⟩:=hlg.2.2.2 r1 (mem_filter.mp hr1).1 r2 (mem_filter.mp hr2).1 (fun h=>hne' (by subst h;rfl))
      have hkt:∀ a b:SRow (ZMod M),a∈R_s1→ b∈R_s1→(a.1∩b.2).Nonempty→((a.1.erase v)∩b.2).Nonempty:=fun a b ha hb ⟨u,hu⟩=>
       ⟨u,mem_inter.mpr ⟨mem_erase.mpr ⟨fun he=>disjoint_left.mp (hlg.1 b (mem_filter.mp hb).1).2.2 (mem_filter.mp hb).2 (he ▸ (mem_inter.mp hu).2),(mem_inter.mp hu).1⟩,(mem_inter.mp hu).2⟩⟩
      exact ⟨hkt r1 r2 hr1 hr2 c1,hkt r2 r1 hr2 hr1 c2⟩
     have hlk:∀ g∈R_s1',∑ u∈g.1,u - ∑ u∈g.2,u=3*z - v:=fun g hg=>by
      rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have hs:=Finset.add_sum_erase r.1 id (mem_filter.mp hr).2;dsimp[id] at hs
      linear_combination hlg.2.1 r (mem_filter.mp hr).1+hs
     have hll:∀ g∈R_s1',#g.1=#g.2∧1≤#g.1:=fun g hg=>by
      rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have hgv:=hlg.2.2.1 r (mem_filter.mp hr).1;have hc:=card_erase_of_mem (mem_filter.mp hr).2;have hp:=card_pos.mpr ⟨v,(mem_filter.mp hr).2⟩
      have hlm:1≤#(r.1.erase v):=by
       by_contra h0';have h10:#(r.1.erase v)=0:=by omega
       have h20:#r.2=0:=by omega
       have hd:=hlk _ hg;dsimp only at hd;rw[card_eq_zero.mp h10,card_eq_zero.mp h20,sum_empty,sub_self] at hd;have h3zv:3*z=v:=eq_of_sub_eq_zero hd.symm;exact h3znB (h3zv ▸ hvB)
      exact ⟨by dsimp only;omega,hlm⟩
     have hRs1'_lt:=z31 hel sdiff_subset hB j hlh hlj hlk hll
     have hRs1_le: ∑ r∈R_s1,z5 r=(1 / 2:ℚ)* ∑ g∈R_s1',z5 g:=by
      rw[mul_sum,sum_image hli];refine sum_congr rfl fun r hr=>?_;have hc:=card_erase_of_mem (mem_filter.mp hr).2;have hp:=card_pos.mpr ⟨v,(mem_filter.mp hr).2⟩
      unfold z5;dsimp only;rw[hc,show #r.1+#r.2=(#r.1 - 1+#r.2)+1 by omega,pow_succ];ring
     have hlo:∀ g∈R_s0',g.1⊆E∧g.2⊆E∧Disjoint g.1 g.2:=fun g hg=>by
      rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have ⟨hrS,hnv⟩:=mem_filter.mp hr;have ⟨h1,h2,hd⟩:=hlg.1 r hrS
      exact ⟨fun u hu=>mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (h1 hu),by rw[mem_insert,mem_singleton];exact fun h=>h.elim (fun he=>hnv (he ▸ hu)) (fun he=>(mem_erase.mp (h1 hu)).1 he)⟩,
       fun u hu=>mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (h2 (Finset.mem_of_mem_erase hu)),by simp[(mem_erase.mp hu).1,(mem_erase.mp (h2 (Finset.mem_of_mem_erase hu))).1]⟩,
       Disjoint.mono Subset.rfl (erase_subset _ _) hd⟩
     have hlp:Set.InjOn (fun r:SRow (ZMod M)=>(r.1,r.2.erase v)) R_s0:=fun r1 h1 r2 h2 heq=>by
      have hd1:=hlg.2.1 r1 (mem_filter.mp h1).1;have hd2:=hlg.2.1 r2 (mem_filter.mp h2).1;have hg1:=hlg.2.2.1 r1 (mem_filter.mp h1).1;have hg2:=hlg.2.2.1 r2 (mem_filter.mp h2).1;have hp1:r1.1=r2.1:=(Prod.mk.inj heq).1;have hce:r1.2.erase v=r2.2.erase v:=(Prod.mk.inj heq).2
      have hdh:#r1.2=#r2.2:=by rw[hp1] at hg1;omega
      have hlr:v∈r1.2↔v∈r2.2:=by
       by_contra hne_i;have hls:=congrArg Finset.card hce
       by_cases h1v:v∈r1.2
       · have h2v:v∉r2.2:=fun h=>hne_i (iff_of_true h1v h);rw[card_erase_of_mem h1v,erase_eq_of_notMem h2v] at hls;have:=card_pos.mpr ⟨v,h1v⟩;omega
       · have h2v:v∈r2.2:=by by_contra h;exact hne_i (iff_of_false h1v h)
         rw[erase_eq_of_notMem h1v,card_erase_of_mem h2v] at hls;have:=card_pos.mpr ⟨v,h2v⟩;omega
      exact Prod.ext hp1 (by
       ext u;by_cases huv:u=v
       · subst huv;exact hlr
       · have:=Finset.ext_iff.mp hce u;simpa[huv] using this)
     have hlv:Disjoint R_z R_s0':=disjoint_left.mpr fun r h1 h2=>by
      have ri:=hlc r h1;rcases mem_image.mp h2 with ⟨s,hs,hseq⟩;have ⟨hsS,_⟩:=mem_filter.mp hs;have hsg:=hlg.2.2.1 s hsS;have hsd:=hlg.2.1 s hsS;by_cases hv2:v∈s.2
      · have hc:=card_erase_of_mem hv2;have hp:=card_pos.mpr ⟨v,hv2⟩;have h1eq:s.1=r.1:=(Prod.mk.inj hseq).1;have h2eq:s.2.erase v=r.2:=(Prod.mk.inj hseq).2
        have:=congrArg Finset.card h1eq;have:=congrArg Finset.card h2eq;omega
      · rw[erase_eq_of_notMem hv2] at hseq;rw[(Prod.mk.inj hseq).1,(Prod.mk.inj hseq).2] at hsd
        exact hne (by linear_combination hsd - ri.2.2.2.2.2)
     have hma:z4 (R_z∪R_s0'):=by
      have hmb:∀ r∈R_z,∀ g∈R_s0',(r.1∩g.2).Nonempty∧(g.1∩r.2).Nonempty:=fun r hr g hg=>by
       have ri:=hlc r hr;rcases mem_image.mp hg with ⟨s,hs,rfl⟩;have ⟨hsS,hnv_s⟩:=mem_filter.mp hs;have ⟨hs1,hs2,hds⟩:=hlg.1 s hsS;have hsg:=hlg.2.2.1 s hsS;have hsd:=hlg.2.1 s hsS
       have hmd:z∉r.1:=fun h=>(mem_sdiff.mp (ri.1 h)).2 (by simp)
       have hke:z∉r.2:=fun h=>(mem_sdiff.mp (ri.2.1 h)).2 (by simp)
       have hme:v∉r.2:=fun h=>(mem_sdiff.mp (ri.2.1 h)).2 (by simp)
       have hmf:z∉s.1:=fun h=>(mem_erase.mp (hs1 h)).1 rfl;have hmg:z∉s.2:=fun h=>(mem_erase.mp (hs2 h)).1 rfl
       have hmh:(r.1∩s.2).Nonempty:=by
        by_contra he;rw[Finset.not_nonempty_iff_eq_empty] at he
        have hmi:Disjoint r.1 s.2:=disjoint_iff_inter_eq_empty.mpr he
        let m:ZMod M→ℕ:=fun u=>(if u∈s.1 then 1 else 0)+(if u∈r.2 then 1 else 0)+(if u=v then 1 else 0)
        have hmc: ∑ u∈B,m u=#(insert z (r.1∪s.2)):=by
         simp only[m,sum_add_distrib,z36 (hs1.trans (erase_subset _ _)),z36 (ri.2.1.trans sdiff_subset)]
         rw[show ∑ u∈B,(if u=v then 1 else 0)=1 by simp[hvB],
          card_insert_of_notMem (by simp[hmd,hmg]),card_union_of_disjoint hmi];omega
        have hms: ∑ u∈B,(m u:ZMod M)*u= ∑ u∈insert z (r.1∪s.2),u:=by
         have hrw: ∑ u∈B,(m u:ZMod M)*u=(∑ u∈B,((if u∈s.1 then 1 else 0:ℕ):ZMod M)*u)+
          (∑ u∈B,((if u∈r.2 then 1 else 0:ℕ):ZMod M)*u)+ ∑ u∈B,if u=v then u else 0:=by
          simp_rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m];push_cast;split_ifs <;> ring
         rw[hrw,z37 (hs1.trans (erase_subset _ _)),z37 (ri.2.1.trans sdiff_subset),
          show ∑ u∈B,(if u=v then u else 0)=v by simp[hvB],sum_insert (by simp[hmd,hmg]),sum_union hmi]
         linear_combination hsd - ri.2.2.2.2.2
        have hdu:=z2 hB (Finset.insert_subset hzB (union_subset (ri.1.trans sdiff_subset) (hs2.trans (erase_subset _ _)))) m hmc hms v hvB
        have hmj:v∉r.1:=fun h=>(mem_sdiff.mp (ri.1 h)).2 (by simp)
        by_cases hvs2:v∈s.2
        ·
         have hmk:=z2 hB (Finset.insert_subset hzB (union_subset (ri.1.trans sdiff_subset) (hs2.trans (erase_subset _ _)))) m hmc hms z hzB;dsimp[m] at hmk;simp[hmf,hke,hne.symm] at hmk
        · dsimp[m] at hdu;simp[hnv_s,hme,hne,hmj,hvs2] at hdu
       have hml:(s.1∩r.2).Nonempty:=by
        by_contra he;rw[Finset.not_nonempty_iff_eq_empty] at he
        have hmm:Disjoint s.1 r.2:=disjoint_iff_inter_eq_empty.mpr he
        let m:ZMod M→ℕ:=fun u=>(if u∈r.1 then 1 else 0)+(if u∈s.2 then 1 else 0)+(if u=z then 1 else 0)
        have hmc: ∑ u∈B,m u=#(insert v (s.1∪r.2)):=by
         simp only[m,sum_add_distrib,z36 (ri.1.trans sdiff_subset),z36 (hs2.trans (erase_subset _ _))]
         rw[show ∑ u∈B,(if u=z then 1 else 0)=1 by simp[hzB],
          card_insert_of_notMem (by simp[hnv_s,hme]),card_union_of_disjoint hmm];omega
        have hms: ∑ u∈B,(m u:ZMod M)*u= ∑ u∈insert v (s.1∪r.2),u:=by
         have hrw: ∑ u∈B,(m u:ZMod M)*u=(∑ u∈B,((if u∈r.1 then 1 else 0:ℕ):ZMod M)*u)+
          (∑ u∈B,((if u∈s.2 then 1 else 0:ℕ):ZMod M)*u)+ ∑ u∈B,if u=z then u else 0:=by
          simp_rw[← sum_add_distrib];exact sum_congr rfl fun u _ => by dsimp[m];push_cast;split_ifs <;> ring
         rw[hrw,z37 (ri.1.trans sdiff_subset),z37 (hs2.trans (erase_subset _ _)),
          show ∑ u∈B,(if u=z then u else 0)=z by simp[hzB],sum_insert (by simp[hnv_s,hme]),sum_union hmm]
         linear_combination ri.2.2.2.2.2 - hsd
        have hdu:=z2 hB (Finset.insert_subset hvB (union_subset (hs1.trans (erase_subset _ _)) (ri.2.1.trans sdiff_subset))) m hmc hms z hzB;dsimp[m] at hdu;simp[hmd,hmg,hne.symm,hmf,hke] at hdu
       rcases hmh with ⟨u,hu⟩;have ⟨u1,u2⟩:=mem_inter.mp hu
       exact ⟨⟨u,mem_inter.mpr ⟨u1,mem_erase.mpr ⟨fun he=>(mem_sdiff.mp (ri.1 u1)).2 (by simp[he]),u2⟩⟩⟩,hml⟩
      intro a ha b hb hne';rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · rcases mem_image.mp ha with ⟨p1,hp1,rfl⟩;rcases mem_image.mp hb with ⟨p2,hp2,rfl⟩;exact hPzcr p1 hp1 p2 hp2 hne'
      · exact hmb a ha b hb
      · exact (hmb b hb a ha).symm
      · rcases mem_image.mp ha with ⟨r1,hr1,rfl⟩;rcases mem_image.mp hb with ⟨r2,hr2,rfl⟩
        have ⟨c1,c2⟩:=hlg.2.2.2 r1 (mem_filter.mp hr1).1 r2 (mem_filter.mp hr2).1 (fun h=>hne' (by subst h;rfl))
        have hkt:∀ x y:SRow (ZMod M),x∈R_s0→ y∈R_s0→(x.1∩y.2).Nonempty→(x.1∩y.2.erase v).Nonempty:=fun x y hx _ ⟨u,hu⟩=>
         ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mem_erase.mpr ⟨fun he=>(mem_filter.mp hx).2 (he ▸ (mem_inter.mp hu).1),(mem_inter.mp hu).2⟩⟩⟩
        exact ⟨hkt r1 r2 hr1 hr2 c1,hkt r2 r1 hr2 hr1 c2⟩
     have hmn: ∑ r∈R_z∪R_s0',z5 r≤5 / 16:=
      z30 (NeZero.pos M) sdiff_subset hB j
       (fun r hr=>(mem_union.mp hr).elim (fun h=>let i:=hlc r h;⟨i.1,i.2.1,i.2.2.1⟩) (hlo r))
       hma
       (fun r hr=>by
        rcases mem_union.mp hr with h | h
        · exact Or.inl ⟨(hlc r h).2.2.2.1,(hlc r h).2.2.2.2.1⟩
        · rcases mem_image.mp h with ⟨s,hs,rfl⟩
          have hsg:=hlg.2.2.1 s (mem_filter.mp hs).1;have hsd:=hlg.2.1 s (mem_filter.mp hs).1;by_cases hv2:v∈s.2
          · have hc:=card_erase_of_mem hv2;have hp:=card_pos.mpr ⟨v,hv2⟩
            exact Or.inr (by dsimp only;omega)
          · rw[erase_eq_of_notMem hv2]
            have hq1:1≤#s.2:=by
             by_contra h0';have h20:#s.2=0:=by omega
             have h11:#s.1=1:=by omega
             rcases card_eq_one.mp h11 with ⟨u,hu⟩;rw[hu,card_eq_zero.mp h20,sum_singleton,sum_empty,sub_zero] at hsd
             exact h3znB (hsd ▸ Finset.mem_of_mem_erase ((hlg.1 s (mem_filter.mp hs).1).1 (hu ▸ by simp)))
            exact Or.inl ⟨by dsimp only;omega,hq1⟩)
       ⟨v+2*z,3*z,fun r hr h1 h2=>by
        rcases mem_union.mp hr with h | h
        · exact Or.inl (hlc r h).2.2.2.2.2
        · rcases mem_image.mp h with ⟨s,hs,rfl⟩
          have hsg:=hlg.2.2.1 s (mem_filter.mp hs).1;have hsd:=hlg.2.1 s (mem_filter.mp hs).1;by_cases hv2:v∈s.2
          · have hc:=card_erase_of_mem hv2;have hp:=card_pos.mpr ⟨v,hv2⟩;dsimp only at h1 h2;omega
          · rw[erase_eq_of_notMem hv2] at h2 ⊢;exact Or.inr hsd⟩
     have hRs0_le: ∑ r∈R_s0,z5 r≤ ∑ g∈R_s0',z5 g:=by
      rw[sum_image hlp]
      refine sum_le_sum fun r _ => by
       unfold z5;dsimp only
       refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ?_)
       have:=Finset.card_erase_le (s:=r.2) (a:=v);omega
     have hmo:=z38 Pz R_z (fun p hp=>⟨(hPzp p hp).1,(hPzp p hp).2.1⟩)
      (fun p hp=>Finset.mem_image_of_mem _ hp) (fun r hr=>let i:=hlc r hr;⟨i.1,i.2.1,i.2.2.1⟩)
     have hmp:=z38 P_s R_s (fun p hp=>⟨(hhw p hp).1,(hhw p hp).2.1⟩)
      (fun p hp=>Finset.mem_image_of_mem _ hp) hlg.1
     have hmq:(2:ℚ)^#(B.erase z)=(1 / 2:ℚ)*(2:ℚ)^#B:=by
      rw[card_erase_of_mem hzB];have:=card_pos.mpr ⟨z,hzB⟩
      conv_rhs=>rw[show #B=(#B - 1)+1 by omega,pow_succ];ring
     have hK_le:(#((mkH v∩star (mkH z))\star (mkH v)):ℚ) / (2:ℚ)^#B≤(1 / 4:ℚ)* ∑ r∈R_z,z5 r:=by
      rw[div_le_iff₀ (by positivity:(0:ℚ)<(2:ℚ)^#B)]
      have hc:(#((mkH v∩star (mkH z))\star (mkH v)):ℚ)≤(#Pz:ℚ):=by
       exact_mod_cast (card_le_card sdiff_subset).trans hXPz
      rw[hjh] at hmo;nlinarith
     have hLz_le:(#(mkH z∩star (mkH z)):ℚ) / (2:ℚ)^#B≤(1 / 2:ℚ)*(∑ r∈R_s0,z5 r+ ∑ r∈R_s1,z5 r):=by
      rw[div_le_iff₀ (by positivity:(0:ℚ)<(2:ℚ)^#B)]
      have hmr: ∑ r∈R_s,z5 r= ∑ r∈R_s0,z5 r+ ∑ r∈R_s1,z5 r:=by
       rw[add_comm];exact (Finset.sum_filter_add_sum_filter_not R_s (fun r=>v∈r.1) z5).symm
      have hc:(#(mkH z∩star (mkH z)):ℚ)≤(#P_s:ℚ):=by exact_mod_cast hhv
      rw[hmq,hmr] at hmp;nlinarith
     rw[sum_union hlv] at hmn;rw[mul_div_assoc,mul_div_assoc] at hD1;linarith
  by_cases h3v:3*v0∈B <;> by_cases h3z:3*z0∈B
  ·
   have hD1:=hft v0 z0 hja (Or.inl ⟨hjb,hjc⟩) hjd hje
   have hLv:=(hal v0 (by omega) hjd).2.2.2.2.2.2.2.2.1
   have hLz:=(hal z0 hjc hje).2.2.2.2.2.2.2.2.1
   rcases hgh v0 z0 hja (by omega) hjd hjc hje false (by simp) with ⟨P,hXP,hPp,_,_⟩
   have hP0:P=∅:=Finset.eq_empty_of_forall_notMem fun p hp=>by
    rcases (hPp p hp).2.2.1 with ⟨_,_,hn⟩ | ⟨_,_,hn⟩ | ⟨_,_,hn,_⟩ <;> contradiction
   have hK0:(#((mkH v0∩star (mkH z0))\star (mkH v0)):ℚ) / (2:ℚ)^#B=0:=by
    have:#(mkH v0∩star (mkH z0))=0:=Nat.eq_zero_of_le_zero (by simpa[hP0] using hXP)
    have:#((mkH v0∩star (mkH z0))\star (mkH v0))=0:=Nat.eq_zero_of_le_zero ((card_le_card sdiff_subset).trans_eq this)
    simp[this]
   have hmw:=hal v0 (by omega) hjd;have hmx:=hal z0 hjc hje
   have hji:3*v0≠ v0:=fun h=>hmw.2.1 (j hmw.1 l (by linear_combination h))
   have hmy:3*v0≠ z0:=fun heq=>by
    by_contra h
    have hmz:0<#(mkH v0∩mkH z0):=by
     by_contra h0';have h0'':#(mkH v0∩mkH z0)=0:=by omega
     simp only[h0'',Nat.cast_zero,mul_zero,zero_div] at hD1;rw[mul_div_assoc] at hD1;linarith
    rcases card_pos.mp hmz with ⟨q,hq⟩;have ⟨h1,h2⟩:=mem_inter.mp hq;rcases mem_image.mp h1 with ⟨C,hCf,rfl⟩;rcases mem_image.mp h2 with ⟨D,hDf,heq2⟩
    have hdz:=(hdj v0 z0 hja (by omega) hjd hjc hje).2.1 C D
     (mem_powerset.mp (mem_filter.mp hCf).1) (mem_powerset.mp (mem_filter.mp hDf).1)
     (mem_filter.mp hCf).2 (mem_filter.mp hDf).2 heq2.symm
    have hnf:(∑ x∈C,x - v0,((#C+1:ℕ):ZMod 2))∈star (mkH v0):=
     hmw.2.2.2.2.2.2.2.2.2.2 h3v C (mem_powerset.mp (mem_filter.mp hCf).1) (mem_filter.mp hCf).2 (heq ▸ hdz.2.1)
    rcases mem_image.mp hnf with ⟨q',hq',hqeq⟩
    have het:((∑ x∈B,x) - (∑ x∈C,x - v0),(#B:ZMod 2) - ((#C+1:ℕ):ZMod 2))∈mkH v0∩star (mkH z0):=by
     have hqe:q' =((∑ x∈B,x) - (∑ x∈C,x - v0),(#B:ZMod 2) - ((#C+1:ℕ):ZMod 2)):=
      Prod.ext (by have:=congrArg Prod.fst hqeq;dsimp only at this;linear_combination -this)
       (by have:=congrArg Prod.snd hqeq;dsimp only at this;linear_combination -this)
     exact mem_inter.mpr ⟨hqe ▸ hq',
      mem_image.mpr ⟨(∑ x∈C,x - v0,((#C+1:ℕ):ZMod 2)),heq2 ▸ h2,rfl⟩⟩
    have:#(mkH v0∩star (mkH z0))=0:=Nat.eq_zero_of_le_zero (by simpa[hP0] using hXP)
    exact absurd (card_pos.mpr ⟨_,het⟩) (by omega)
   have hJ16:(#(mkH v0∩mkH z0):ℚ) / (2:ℚ)^#B≤1 / 16:=by
    let E:=B\{v0,z0}
    let PJ:=((B.erase v0).powerset.filter fun C=>(C∩(z1a B (-v0)).erase v0).Nonempty).biUnion fun C=>
     ((B.erase z0).powerset.filter fun D=>(D∩(z1a B (-z0)).erase z0).Nonempty∧
      (∑ x∈C,x - v0,((#C+1:ℕ):ZMod 2))=(∑ x∈D,x - z0,((#D+1:ℕ):ZMod 2))).image fun D=>(C\{z0},D\{v0})
    have hnh:#(mkH v0∩mkH z0)≤#PJ:=by
     have hbw:mkH v0∩mkH z0⊆PJ.image (fun p=>(∑ x∈p.1,x+z0 - v0,((#p.1+2:ℕ):ZMod 2))):=fun q hq=>by
      have ⟨h1,h2⟩:=mem_inter.mp hq;rcases mem_image.mp h1 with ⟨C,hCf,rfl⟩;rcases mem_image.mp h2 with ⟨D,hDf,heq⟩
      have hd:=(hdj v0 z0 hja (by omega) hjd hjc hje).2.1 C D
       (mem_powerset.mp (mem_filter.mp hCf).1) (mem_powerset.mp (mem_filter.mp hDf).1)
       (mem_filter.mp hCf).2 (mem_filter.mp hDf).2 heq.symm
      have hs:=Finset.sum_sdiff (singleton_subset_iff.mpr hd.2.1) (f:=id);rw[sum_singleton] at hs;dsimp[id] at hs;have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hd.2.1);rw[card_singleton] at hc;exact mem_image.mpr ⟨(C\{z0},D\{v0}),mem_biUnion.mpr ⟨C,hCf,
       mem_image.mpr ⟨D,mem_filter.mpr ⟨(mem_filter.mp hDf).1,(mem_filter.mp hDf).2,heq.symm⟩,rfl⟩⟩,
       Prod.ext (by dsimp only;linear_combination hs) (by dsimp only;congr 1;omega)⟩
     exact (card_le_card hbw).trans Finset.card_image_le
    have hni:∀ p∈PJ,p.1⊆E∧p.2⊆E∧3*v0∉p.1∧ ∑ x∈p.1,x - ∑ x∈p.2,x=2*(v0 - z0)∧(#p.1:ℤ) - #p.2=0:=fun p hp=>by
     rcases mem_biUnion.mp hp with ⟨C,hCf,hD' ⟩;rcases mem_image.mp hD' with ⟨D,hDf,rfl⟩
     have hd:=(hdj v0 z0 hja (by omega) hjd hjc hje).2.1 C D
      (mem_powerset.mp (mem_filter.mp hCf).1) (mem_powerset.mp (mem_filter.mp hDf).1)
      (mem_filter.mp hCf).2 (mem_filter.mp hDf).2.1 (mem_filter.mp hDf).2.2
     have hn3C:3*v0∉C:=fun h3C=>by
      have hnf:=hmw.2.2.2.2.2.2.2.2.2.2 h3v C (mem_powerset.mp (mem_filter.mp hCf).1) (mem_filter.mp hCf).2 h3C;rcases mem_image.mp hnf with ⟨q',hq',hqeq⟩;have hq1:=congrArg Prod.fst hqeq;have hq2:=congrArg Prod.snd hqeq;dsimp only at hq1 hq2;have hqe:q' =((∑ x∈B,x) - (∑ x∈C,x - v0),(#B:ZMod 2) - ((#C+1:ℕ):ZMod 2)):=
       Prod.ext (by linear_combination -hq1) (by linear_combination -hq2)
      have het:((∑ x∈B,x) - (∑ x∈C,x - v0),(#B:ZMod 2) - ((#C+1:ℕ):ZMod 2))∈mkH v0∩star (mkH z0):=
       mem_inter.mpr ⟨hqe ▸ hq',
        mem_image.mpr ⟨(∑ x∈D,x - z0,((#D+1:ℕ):ZMod 2)),Finset.mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp hDf).1,(mem_filter.mp hDf).2.1⟩),Prod.ext (by dsimp only;rw[(Prod.mk.inj (mem_filter.mp hDf).2.2).1]) (by dsimp only;rw[(Prod.mk.inj (mem_filter.mp hDf).2.2).2])⟩⟩
      have:#(mkH v0∩star (mkH z0))=0:=Nat.eq_zero_of_le_zero (by simpa[hP0] using hXP)
      exact absurd (card_pos.mpr ⟨_,het⟩) (by omega)
     have hc1:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hd.2.1);have hc2:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hd.2.2.1);rw[card_singleton] at hc1 hc2
     exact ⟨hd.2.2.2.1,hd.2.2.2.2.1,fun h=>hn3C (mem_sdiff.mp h).1,hd.2.2.2.2.2,by dsimp only;omega⟩
    have hcr:=z39 sdiff_subset hB (fun p hp=>⟨(hni p hp).1,(hni p hp).2.1⟩)
     (fun p hp=>(hni p hp).2.2.2.1) (fun p hp=>(hni p hp).2.2.2.2)
    dsimp only at hcr
    let R':=PJ.image fun p=>(p.1\p.2,(p.2\p.1)\{3*v0})
    have hjw:∀ r∈R',r.1⊆E\{3*v0}∧r.2⊆E\{3*v0}∧Disjoint r.1 r.2:=fun r hr=>by
     rcases mem_image.mp hr with ⟨p,hp,rfl⟩
     exact ⟨fun x hx=>mem_sdiff.mpr ⟨(hni p hp).1 (mem_sdiff.mp hx).1,by rw[mem_singleton];intro he;exact (hni p hp).2.2.1 (he ▸ (mem_sdiff.mp hx).1)⟩,
      Finset.sdiff_subset_sdiff (sdiff_subset.trans (hni p hp).2.1) Subset.rfl,
      Disjoint.mono Subset.rfl sdiff_subset disjoint_sdiff_sdiff⟩
    have hjx:z4 R':=fun r1 h1 r2 h2 hne=>by
     rcases mem_image.mp h1 with ⟨p1,hp1,rfl⟩;rcases mem_image.mp h2 with ⟨p2,hp2,rfl⟩
     have ⟨c1,c2⟩:=hcr.2.2.2 _ (Finset.mem_image_of_mem _ hp1) _ (Finset.mem_image_of_mem _ hp2) (fun heq=>by
      apply hne;have hf:p1.1\p1.2=p2.1\p2.2:=congrArg Prod.fst heq;have hs:p1.2\p1.1=p2.2\p2.1:=congrArg Prod.snd heq
      exact Prod.ext hf (by dsimp only;rw[hs]))
     exact ⟨let ⟨x,hx⟩:=c1;⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_sdiff.mpr ⟨(mem_inter.mp hx).2,by rw[mem_singleton];intro he;exact (hni p1 hp1).2.2.1 (he ▸ (mem_sdiff.mp (mem_inter.mp hx).1).1)⟩⟩⟩,
      let ⟨x,hx⟩:=c2;⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_sdiff.mpr ⟨(mem_inter.mp hx).2,by rw[mem_singleton];intro he;exact (hni p2 hp2).2.2.1 (he ▸ (mem_sdiff.mp (mem_inter.mp hx).1).1)⟩⟩⟩⟩
    have hed:2*(v0 - z0)≠0:=fun h=>hja (j hmw.1 hmx.1 (by linear_combination h))
    have hjy: ∑ r∈R',z5 r≤1 / 2:=by
     by_cases hoe:∃ r0∈R',r0.1=∅∨r0.2=∅
     · rcases hoe with ⟨r0,hr0,he⟩
       rw[z18 hjx hr0 he,sum_singleton];rcases mem_image.mp hr0 with ⟨p,hp,rfl⟩
       have hnl:#(p.1\p.2)=#(p.2\p.1):=by have:=hcr.2.2.1 _ (Finset.mem_image_of_mem _ hp);dsimp only at this;omega
       have hbr:(p.1\p.2).Nonempty:=by
        by_contra he';rw[Finset.not_nonempty_iff_eq_empty] at he'
        have h02:p.2\p.1=∅:=card_eq_zero.mp (by rw[← hnl,he',card_empty])
        have hd:=hcr.2.1 _ (Finset.mem_image_of_mem _ hp);rw[he',h02,sum_empty,sub_self] at hd;exact hed hd.symm
       exact (z19 (k:=1) (by dsimp only;have:=card_pos.mpr hbr;omega)).trans (by norm_num)
     · push Not at hoe;exact z15 hjw (fun r hr=>⟨(hoe r hr).1,(hoe r hr).2⟩) hjx
    have hjv:3*v0∈E:=mem_sdiff.mpr ⟨h3v,by simp[hji,hmy]⟩
    have hpm:=hil E (3*v0) PJ R' 0 hjv (fun p hp=>⟨(hni p hp).1,(hni p hp).2.1,(hni p hp).2.2.1,(hni p hp).2.2.2.2⟩)
     (fun p hp=>Finset.mem_image_of_mem _ hp) hjw
     (fun p1 h1 p2 h2 heq hi=>Prod.ext
      (by rw[← Finset.sdiff_union_inter p1.1 p1.2,← Finset.sdiff_union_inter p2.1 p2.2,show p1.1\p1.2=p2.1\p2.2 from congrArg Prod.fst heq,hi])
      (by rw[← Finset.sdiff_union_inter p1.2 p1.1,← Finset.sdiff_union_inter p2.2 p2.1,show p1.2\p1.1=p2.2\p2.1 from congrArg Prod.snd heq,inter_comm p1.2 p1.1,inter_comm p2.2 p2.1,hi]))
    have hjh:(2:ℚ)^#E=(1 / 4:ℚ)*(2:ℚ)^#B:=by
     have hc:=card_sdiff_add_card_eq_card (show ({v0,z0}:Finset (ZMod M))⊆B by intro u hu;simp at hu;exact hu.elim (· ▸ hmw.1) (· ▸ hmx.1))
     rw[Finset.card_pair hja] at hc;change #E+2=#B at hc
     rw[show #B=#E+2 by omega,pow_add];ring
    have hik:(0:ℚ)<(2:ℚ)^#B:=by positivity
    rw[div_le_iff₀ hik]
    have:(#(mkH v0∩mkH z0):ℚ)≤(#PJ:ℚ):=by exact_mod_cast hnh
    rw[hjh] at hpm;nlinarith
   rw[mul_div_assoc,mul_div_assoc] at hD1;linarith
  ·
   exact hjf v0 z0 hja (by omega) hjd hjc hje h3v h3z (hft v0 z0 hja (Or.inl ⟨hjb,hjc⟩) hjd hje)
  ·
   have hD1:=hft z0 v0 hja.symm (Or.inr ⟨hjc,hjb⟩) hje hjd
   exact hjf z0 v0 hja.symm hjc hje (by omega) hjd h3z h3v hD1
  ·
   have hD1:=hft v0 z0 hja (Or.inl ⟨hjb,hjc⟩) hjd hje
   have hLv:=(hal v0 (by omega) hjd).2.2.2.2.2.2.2.2.2.1 h3v
   have hLz_raw:=(hal z0 hjc hje).2.2.2.2.2.2.2.2.2.1 h3z
   have hJ:=(hdj v0 z0 hja (by omega) hjd hjc hje).2.2.1
   rcases hgh v0 z0 hja (by omega) hjd hjc hje false (by simp) with ⟨P,hXP,hPp,hPcr,hPuniq⟩
   let E:=B\{v0,z0}
   let R:=P.image fun p=>(p.1\p.2,p.2\p.1)
   have hnn:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2:=fun r hr=>by
    rcases mem_image.mp hr with ⟨p,hp,rfl⟩;exact ⟨sdiff_subset.trans (hPp p hp).1,sdiff_subset.trans (hPp p hp).2.1,disjoint_sdiff_sdiff⟩
   have hno:z4 R:=fun r1 h1 r2 h2 hne=>by
    rcases mem_image.mp h1 with ⟨p1,hp1,rfl⟩;rcases mem_image.mp h2 with ⟨p2,hp2,rfl⟩;exact hPcr p1 hp1 p2 hp2 hne
   have hnq:∀ r∈R,(#r.1=#r.2+1∧ ∑ x∈r.1,x - ∑ x∈r.2,x=2*v0+z0)∨
    (#r.1=#r.2+1∧ ∑ x∈r.1,x - ∑ x∈r.2,x=v0+2*z0)∨
    (#r.1=#r.2+2∧ ∑ x∈r.1,x - ∑ x∈r.2,x=2*v0+2*z0):=fun r hr=>by
    rcases mem_image.mp hr with ⟨p,hp,rfl⟩;have hc1:=Finset.card_sdiff_add_card_inter p.1 p.2;have hc2:=Finset.card_sdiff_add_card_inter p.2 p.1;rw[inter_comm] at hc2;have hs1:=Finset.sum_sdiff (inter_subset_left (s₁:=p.1) (s₂:=p.2)) (f:=id);have hs2:=Finset.sum_sdiff (inter_subset_right (s₁:=p.1) (s₂:=p.2)) (f:=id);rw[Finset.sdiff_inter_self_left] at hs1;rw[Finset.sdiff_inter_self_right] at hs2;dsimp[id] at hs1 hs2;rcases (hPp p hp).2.2.1 with ⟨hl,hs,_⟩ | ⟨hl,hs,_⟩ | ⟨hl,hs,_,_⟩
    · exact Or.inl ⟨by dsimp only;omega,by linear_combination hs+hs1 - hs2⟩
    · exact Or.inr (Or.inl ⟨by dsimp only;omega,by linear_combination hs+hs1 - hs2⟩)
    · exact Or.inr (Or.inr ⟨by dsimp only;omega,by linear_combination hs+hs1 - hs2⟩)
   have hpm:=z38 P R (fun p hp=>⟨(hPp p hp).1,(hPp p hp).2.1⟩) (fun p hp=>Finset.mem_image_of_mem _ hp) hnn
   have hjh:(2:ℚ)^#E=(1 / 4:ℚ)*(2:ℚ)^#B:=by
    have hc:=card_sdiff_add_card_eq_card (show ({v0,z0}:Finset (ZMod M))⊆B by intro u hu;simp at hu;exact hu.elim (· ▸ (hal v0 (by omega) hjd).1) (· ▸ (hal z0 hjc hje).1))
    rw[Finset.card_pair hja] at hc;change #E+2=#B at hc
    rw[show #B=#E+2 by omega,pow_add];ring
   have hK_le_R:(#((mkH v0∩star (mkH z0))\star (mkH v0)):ℚ) / (2:ℚ)^#B≤(1 / 4:ℚ)* ∑ r∈R,z5 r:=by
    rw[div_le_iff₀ (by positivity:(0:ℚ)<(2:ℚ)^#B)]
    have hc1:(#((mkH v0∩star (mkH z0))\star (mkH v0)):ℚ)≤(#P:ℚ):=by
     exact_mod_cast (card_le_card sdiff_subset).trans hXP
    rw[hjh] at hpm;nlinarith
   by_cases h10:2*v0+z0∈B∨v0+2*z0∈B
   · have hnr: ∑ r∈R,z5 r≤1 / 2:=by
      by_cases hoe:∃ r0∈R,r0.1=∅∨r0.2=∅
      · rcases hoe with ⟨r0,hr0,he⟩;rw[z18 hno hr0 he,sum_singleton]
        exact (z19 (k:=1) (by rcases hnq r0 hr0 with h | h | h <;> omega)).trans (by norm_num)
      · push Not at hoe;exact z15 hnn (fun r hr=>⟨(hoe r hr).1,(hoe r hr).2⟩) hno
     rcases h10 with h2v | h2z
     · have hz2v:z0+2*v0∈B:=by rwa [add_comm]
       have hLv':=hD3 z0 v0 hja.symm hjc hje (by omega) hjd hz2v
       rw[mul_div_assoc,mul_div_assoc] at hD1;linarith
     · have hLz':=hD3 v0 z0 hja (by omega) hjd hjc hje h2z
       rw[mul_div_assoc,mul_div_assoc] at hD1;linarith
   · push Not at h10
     have hnr: ∑ r∈R,z5 r≤5 / 16:=
      z30 (NeZero.pos M) sdiff_subset hB j hnn hno
       (fun r hr=>by
        rcases hnq r hr with ⟨hl,hs⟩ | ⟨hl,hs⟩ | ⟨hl,_⟩
        · refine Or.inl ⟨hl,?_⟩;by_contra h0';have hnu:#r.2=0:=by omega
          have hoa:#r.1=1:=by omega
          rcases card_eq_one.mp hoa with ⟨u,hu⟩;rw[hu,card_eq_zero.mp hnu,sum_singleton,sum_empty,sub_zero] at hs
          have hob:u∈r.1:=by rw[hu];exact Finset.mem_singleton_self u
          exact h10.1 (hs ▸ sdiff_subset ((hnn r hr).1 hob))
        · refine Or.inl ⟨hl,?_⟩;by_contra h0';have hnu:#r.2=0:=by omega
          have hoa:#r.1=1:=by omega
          rcases card_eq_one.mp hoa with ⟨u,hu⟩;rw[hu,card_eq_zero.mp hnu,sum_singleton,sum_empty,sub_zero] at hs
          have hob:u∈r.1:=by rw[hu];exact Finset.mem_singleton_self u
          exact h10.2 (hs ▸ sdiff_subset ((hnn r hr).1 hob))
        · exact Or.inr hl)
       ⟨2*v0+z0,v0+2*z0,fun r hr _ _ => by rcases hnq r hr with h | h | h;exact Or.inl h.2;exact Or.inr h.2;omega⟩
     rw[mul_div_assoc,mul_div_assoc] at hD1;linarith
lemma z3a {α:Type*} [DecidableEq α] {B T:Finset α} (hTB:T⊆B) :
 ∑ z∈B,(if z∈T then 1 else 0)=#T:=by
 rw[Finset.sum_boole,Nat.cast_id];congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hTB h
lemma z3b {M:ℕ} {B T:Finset (ZMod M)} (hTB:T⊆B) :
 ∑ z∈B,((if z∈T then 1 else 0:ℕ):ZMod M)*z= ∑ z∈T,z:=by
 calc _ = ∑ z∈B,if z∈T then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
   _ = ∑ z∈B.filter (·∈T),z:=(sum_filter _ _).symm
   _ = _:=by congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hTB h
lemma z3c {α:Type*} [DecidableEq α] {E:Finset α}
 (P:Finset (Finset α×Finset α)) (R:Finset (SRow α))
 (hPE:∀ p∈P,p.1⊆E∧p.2⊆E)
 (hmap:∀ p∈P,(p.1\p.2,p.2\p.1)∈R)
 (hRsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) :
 (#P:ℚ)≤(2:ℚ)^#E* ∑ r∈R,z5 r:=by
 have a:P⊆R.biUnion fun r=>P.filter fun p=>(p.1\p.2,p.2\p.1)=r:=
  fun p hp=>mem_biUnion.mpr ⟨_,hmap p hp,mem_filter.mpr ⟨hp,rfl⟩⟩
 have b:#P≤ ∑ r∈R,2^(#E - (#r.1+#r.2)):=
  (card_le_card a).trans (Finset.card_biUnion_le.trans (sum_le_sum fun r hr=>by
   let fib:=P.filter fun p=>(p.1\p.2,p.2\p.1)=r
   have c:fib.image (fun p=>p.1∩p.2)⊆(E\(r.1∪r.2)).powerset:=fun I hI=>by
    rcases mem_image.mp hI with ⟨p,hp,rfl⟩;have ⟨h1E,_⟩:=hPE p (mem_filter.mp hp).1;have d:=(mem_filter.mp hp).2;have e:p.1\p.2=r.1:=congrArg Prod.fst d;have f:p.2\p.1=r.2:=congrArg Prod.snd d;refine mem_powerset.mpr fun x hx=>?_;have ⟨h1,h2⟩:=mem_inter.mp hx;refine mem_sdiff.mpr ⟨h1E h1,fun hu=>?_⟩;rcases mem_union.mp hu with ha | hb
    · rw[← e] at ha;exact (mem_sdiff.mp ha).2 h2
    · rw[← f] at hb;exact (mem_sdiff.mp hb).2 h1
   have g:Set.InjOn (fun p:Finset α×Finset α=>p.1∩p.2) fib:=fun p1 h1 p2 h2 d=>by
    have e1:=(mem_filter.mp h1).2;have e2:=(mem_filter.mp h2).2;have a1:p1.1\p1.2=p2.1\p2.2:=(congrArg Prod.fst e1).trans (congrArg Prod.fst e2).symm;have b1:p1.2\p1.1=p2.2\p2.1:=(congrArg Prod.snd e1).trans (congrArg Prod.snd e2).symm;have h:p1.1∩p1.2=p2.1∩p2.2:=d
    refine Prod.ext (by
     rw[← Finset.sdiff_union_inter p1.1 p1.2,← Finset.sdiff_union_inter p2.1 p2.2,a1,h]) (by
     rw[← Finset.sdiff_union_inter p1.2 p1.1,← Finset.sdiff_union_inter p2.2 p2.1,b1,inter_comm p1.2 p1.1,inter_comm p2.2 p2.1,h])
   have hc:=(card_image_of_injOn g).symm.trans_le (card_le_card c);rw[Finset.card_powerset,Finset.card_sdiff_of_subset (union_subset (hRsub r hr).1 (hRsub r hr).2.1),
    card_union_of_disjoint (hRsub r hr).2.2] at hc
   exact hc))
 calc (#P:ℚ)≤ ∑ r∈R,(2:ℚ)^(#E - (#r.1+#r.2)):=by exact_mod_cast b
   _ = ∑ r∈R,(2:ℚ)^#E*z5 r:=sum_congr rfl fun r hr=>by
         unfold z5
         have hle_c:#r.1+#r.2≤#E:=by
           rw[← card_union_of_disjoint (hRsub r hr).2.2];exact card_le_card (union_subset (hRsub r hr).1 (hRsub r hr).2.1)
         have j:(2:ℚ)^#E=(2:ℚ)^(#E - (#r.1+#r.2))*(2:ℚ)^(#r.1+#r.2):=by
           rw[← pow_add];congr 1;omega
         rw[j];field_simp
   _ = _:=(mul_sum _ _ _).symm
lemma z3d {M:ℕ} {A E:Finset (ZMod M)} (hEA:E⊆A) (hA:IsValidMod A)
 {P:Finset (Finset (ZMod M)×Finset (ZMod M))}
 (hPE:∀ p∈P,p.1⊆E∧p.2⊆E)
 {δ:ZMod M} (hdisp:∀ p∈P,∑ x∈p.1,x - ∑ x∈p.2,x=δ)
 {g:ℤ} (hgain:∀ p∈P,(#p.1:ℤ) - #p.2=g) :
 let R:=P.image fun p=>(p.1\p.2,p.2\p.1)
 (∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)∧
 (∀ r∈R,∑ x∈r.1,x - ∑ x∈r.2,x=δ)∧
 (∀ r∈R,(#r.1:ℤ) - #r.2=g)∧
 z4 R:=by
 intro R
 have c:∀ p∈P,(#(p.1\p.2):ℤ) - #(p.2\p.1)=g:=fun p hp=>by
  have h1:=Finset.card_sdiff_add_card_inter p.1 p.2;have h2:=Finset.card_sdiff_add_card_inter p.2 p.1;rw[inter_comm p.2 p.1] at h2;have:=hgain p hp;omega
 have d:∀ p∈P,∑ x∈p.1\p.2,x - ∑ x∈p.2\p.1,x=δ:=fun p hp=>by
  have h1:=Finset.sum_sdiff (inter_subset_left (s₁:=p.1) (s₂:=p.2)) (f:=id);have h2:=Finset.sum_sdiff (inter_subset_right (s₁:=p.1) (s₂:=p.2)) (f:=id);rw[Finset.sdiff_inter_self_left] at h1;rw[Finset.sdiff_inter_self_right] at h2;dsimp[id] at h1 h2;linear_combination hdisp p hp+h1 - h2
 refine ⟨fun r hr=>by rcases mem_image.mp hr with ⟨p,hp,rfl⟩;exact ⟨sdiff_subset.trans (hPE p hp).1,sdiff_subset.trans (hPE p hp).2,disjoint_sdiff_sdiff⟩,
  fun r hr=>by rcases mem_image.mp hr with ⟨p,hp,rfl⟩;exact d p hp,
  fun r hr=>by rcases mem_image.mp hr with ⟨p,hp,rfl⟩;exact c p hp,
  fun r1 h1 r2 h2 hne=>?_⟩
 rcases mem_image.mp h1 with ⟨p1,hp1,rfl⟩;rcases mem_image.mp h2 with ⟨p2,hp2,rfl⟩;have e:∀ (a b:SRow (ZMod M)),a.1⊆E→ a.2⊆E→ Disjoint a.1 a.2→
  b.1⊆E→ b.2⊆E→ Disjoint b.1 b.2→
  ∑ x∈a.1,x - ∑ x∈a.2,x=δ→ ∑ x∈b.1,x - ∑ x∈b.2,x=δ→
  (#a.1:ℤ) - #a.2=g→(#b.1:ℤ) - #b.2=g→ a≠ b→(a.1∩b.2).Nonempty:=by
  intro a b ha1 ha2 hda hb1 hb2 hdb hsa hsb hla hlb hab
  by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty] at hemp
  have j:Disjoint a.1 b.2:=disjoint_iff_inter_eq_empty.mpr hemp
  have k: ∑ z∈A,((if z∈a.2 then 1 else 0)+(if z∈b.1 then 1 else 0))=#(a.1∪b.2):=by
   rw[sum_add_distrib,z3a (ha2.trans hEA),z3a (hb1.trans hEA),
    card_union_of_disjoint j];omega
  have l: ∑ z∈A,(((if z∈a.2 then 1 else 0)+(if z∈b.1 then 1 else 0):ℕ):ZMod M)*z= ∑ z∈a.1∪b.2,z:=by
   have m: ∑ z∈A,(((if z∈a.2 then 1 else 0)+(if z∈b.1 then 1 else 0):ℕ):ZMod M)*z=
    (∑ z∈A,((if z∈a.2 then 1 else 0:ℕ):ZMod M)*z)+
    (∑ z∈A,((if z∈b.1 then 1 else 0:ℕ):ZMod M)*z):=by
    rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by push_cast;ring
   rw[m,z3b (ha2.trans hEA),z3b (hb1.trans hEA),sum_union j]
   linear_combination -hsa+hsb
  have n:=z2 hA (union_subset (ha1.trans hEA) (hb2.trans hEA))
   (fun z=>(if z∈a.2 then 1 else 0)+(if z∈b.1 then 1 else 0)) k l
  have o:a.1=b.1:=by
   ext z;constructor
   · intro hz;have h:=n z (hEA (ha1 hz));simp[hz,disjoint_left.mp hda hz] at h;exact h
   · intro hz;by_contra hna
     have h:=n z (hEA (hb1 hz));by_cases s:z∈b.2
     · exact disjoint_left.mp hdb hz s
     · simp[hna,s,hz] at h
  have q:a.2=b.2:=by
   ext z;constructor
   · intro hz;by_contra hnb
     have h:=n z (hEA (ha2 hz));by_cases t:z∈a.1
     · exact disjoint_left.mp hda t hz
     · simp[t,hnb,hz] at h
   · intro hz;have h:=n z (hEA (hb2 hz));simp[hz,disjoint_right.mp hdb hz] at h;exact h
  exact hab (Prod.ext o q)
 exact ⟨e _ _ (sdiff_subset.trans (hPE p1 hp1).1) (sdiff_subset.trans (hPE p1 hp1).2) disjoint_sdiff_sdiff
  (sdiff_subset.trans (hPE p2 hp2).1) (sdiff_subset.trans (hPE p2 hp2).2) disjoint_sdiff_sdiff
  (d p1 hp1) (d p2 hp2) (c p1 hp1) (c p2 hp2) hne,
  e _ _ (sdiff_subset.trans (hPE p2 hp2).1) (sdiff_subset.trans (hPE p2 hp2).2) disjoint_sdiff_sdiff
   (sdiff_subset.trans (hPE p1 hp1).1) (sdiff_subset.trans (hPE p1 hp1).2) disjoint_sdiff_sdiff
   (d p2 hp2) (d p1 hp1) (c p2 hp2) (c p1 hp1) hne.symm⟩
lemma foldl_range_add (m:ℕ) (f:ℕ→ℕ) (init:ℕ) :
 (List.range m).foldl (fun acc i=>acc+f i) init=init+ ∑ i∈Finset.range m,f i:=by
 induction m generalizing init with
 | zero=>simp
 | succ m ih=>
  rw[List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,sum_range_succ];omega
lemma z3e (m:ℕ) (f:ℕ→ℕ×ℕ) (init:ℕ×ℕ) :
 (List.range m).foldl (fun (a,b) i=>(a+(f i).1,b+(f i).2)) init=
 (init.1+ ∑ i∈Finset.range m,(f i).1,init.2+ ∑ i∈Finset.range m,(f i).2):=by
 induction m generalizing init with
 | zero=>simp
 | succ m ih=>
  rw[List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
   sum_range_succ,sum_range_succ]
  exact Prod.ext (by dsimp only;omega) (by dsimp only;omega)
lemma z3f {α:Type*} [DecidableEq α]
 (A U1 V1 W1 R1:Finset α)
 (hpart:A=U1∪V1∪W1∪R1)
 (hUV:Disjoint U1 V1) (hUW:Disjoint U1 W1) (hUR:Disjoint U1 R1)
 (hVW:Disjoint V1 W1) (hVR:Disjoint V1 R1) (hWR:Disjoint W1 R1)
 (f:ℕ→ℕ→ℕ→ℕ→ℕ) :
 ∑ D∈A.powerset,f #(D∩U1) #(D∩V1) #(D∩W1) #(D∩R1)=
 ∑ i∈Finset.range (#U1+1),∑ j∈Finset.range (#V1+1),
  ∑ k∈Finset.range (#W1+1),∑ r∈Finset.range (#R1+1),
   (Nat.choose #U1 i*Nat.choose #V1 j*Nat.choose #W1 k*Nat.choose #R1 r)*f i j k r:=by
 let P4:=((U1.powerset×ˢ V1.powerset)×ˢ W1.powerset)×ˢ R1.powerset
 have a: ∑ D∈A.powerset,f #(D∩U1) #(D∩V1) #(D∩W1) #(D∩R1)=
  ∑ p∈P4,f #p.1.1.1 #p.1.1.2 #p.1.2 #p.2:=by
  refine sum_bij (fun D _ => (((D∩U1,D∩V1),D∩W1),D∩R1))
   (fun D _ => mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩,
    mem_powerset.mpr inter_subset_right⟩,mem_powerset.mpr inter_subset_right⟩)
   (fun D1 h1 D2 h2 heq=>by
    have e1:D1∩U1=D2∩U1:=congrArg (fun p=>p.1.1.1) heq;have e2:D1∩V1=D2∩V1:=congrArg (fun p=>p.1.1.2) heq;have e3:D1∩W1=D2∩W1:=congrArg (fun p=>p.1.2) heq;have e4:D1∩R1=D2∩R1:=congrArg Prod.snd heq
    have b:∀ D∈A.powerset,D=(D∩U1)∪(D∩V1)∪(D∩W1)∪(D∩R1):=fun D hD=>by
     have c:=mem_powerset.mp hD;rw[hpart] at c;ext x;simp only[mem_union,mem_inter];constructor
     · intro hx;have:=c hx;simp only[mem_union] at this;tauto
     · rintro (((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩) <;> exact h
    rw[b D1 h1,b D2 h2,e1,e2,e3,e4])
   (fun ⟨⟨⟨d1,d2⟩,d3⟩,d4⟩ hp=>by
    have h1:=mem_powerset.mp (mem_product.mp (mem_product.mp (mem_product.mp hp).1).1).1;have h2:=mem_powerset.mp (mem_product.mp (mem_product.mp (mem_product.mp hp).1).1).2;have h3:=mem_powerset.mp (mem_product.mp (mem_product.mp hp).1).2;have h4:=mem_powerset.mp (mem_product.mp hp).2
    let D:=d1∪d2∪d3∪d4
    have c:D∈A.powerset:=mem_powerset.mpr fun x hx=>by
     rw[hpart];simp only[D,mem_union] at hx ⊢;rcases hx with ((h | h) | h) | h
     · exact Or.inl (Or.inl (Or.inl (h1 h)))
     · exact Or.inl (Or.inl (Or.inr (h2 h)))
     · exact Or.inl (Or.inr (h3 h))
     · exact Or.inr (h4 h)
    refine ⟨D,c,?_⟩
    have i1:D∩U1=d1:=by ext x;simp only[D,mem_inter,mem_union];constructor;rintro ⟨((h|h)|h)|h,hu⟩;exact h;exact absurd hu (disjoint_left.mp hUV.symm (h2 h));exact absurd hu (disjoint_left.mp hUW.symm (h3 h));exact absurd hu (disjoint_left.mp hUR.symm (h4 h));intro h;exact ⟨Or.inl (Or.inl (Or.inl h)),h1 h⟩
    have i2:D∩V1=d2:=by ext x;simp only[D,mem_inter,mem_union];constructor;rintro ⟨((h|h)|h)|h,hv⟩;exact absurd hv (disjoint_left.mp hUV (h1 h));exact h;exact absurd hv (disjoint_left.mp hVW.symm (h3 h));exact absurd hv (disjoint_left.mp hVR.symm (h4 h));intro h;exact ⟨Or.inl (Or.inl (Or.inr h)),h2 h⟩
    have i3:D∩W1=d3:=by ext x;simp only[D,mem_inter,mem_union];constructor;rintro ⟨((h|h)|h)|h,hw⟩;exact absurd hw (disjoint_left.mp hUW (h1 h));exact absurd hw (disjoint_left.mp hVW (h2 h));exact h;exact absurd hw (disjoint_left.mp hWR.symm (h4 h));intro h;exact ⟨Or.inl (Or.inr h),h3 h⟩
    have i4:D∩R1=d4:=by ext x;simp only[D,mem_inter,mem_union];constructor;rintro ⟨((h|h)|h)|h,hr⟩;exact absurd hr (disjoint_left.mp hUR (h1 h));exact absurd hr (disjoint_left.mp hVR (h2 h));exact absurd hr (disjoint_left.mp hWR (h3 h));exact h;intro h;exact ⟨Or.inr h,h4 h⟩
    rw[i1,i2,i3,i4])
   (fun _ _ => rfl)
 rw[a];have e:∀ (S:Finset α) (g:ℕ→ℕ),
  ∑ d∈S.powerset,g #d= ∑ i∈Finset.range (#S+1),Nat.choose #S i*g i:=fun S g=>by
  rw[← Finset.sum_fiberwise_of_maps_to (g:=Finset.card) (t:=Finset.range (#S+1))
   (fun d hd=>mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hd))))]
  refine sum_congr rfl fun i _ => ?_
  calc ∑ d∈S.powerset with #d=i,g #d= ∑ _d∈S.powersetCard i,g i:=by
        rw[show (S.powerset.filter fun d=>#d=i)=S.powersetCard i by ext d;simp[mem_powersetCard]]
        exact sum_congr rfl fun d hd=>by rw[(mem_powersetCard.mp hd).2]
    _ = Nat.choose #S i*g i:=by rw[sum_const,card_powersetCard,smul_eq_mul]
 rw[sum_product,sum_product,sum_product]
 conv_lhs=>
  arg 2;ext d1;arg 2;ext d2;arg 2;ext d3
  rw[e R1 (fun r=>f #d1 #d2 #d3 r)]
 conv_lhs=>
  arg 2;ext d1;arg 2;ext d2
  rw[sum_comm]
 have hswap:∀ (X:Finset α) (m:ℕ) (h:Finset α→ℕ→ℕ),
  ∑ d∈X.powerset,∑ i∈Finset.range m,h d i=
  ∑ i∈Finset.range m,∑ d∈X.powerset,h d i:=fun _ _ _ => sum_comm
 rw[e U1 (fun i=> ∑ d2∈V1.powerset,∑ r∈Finset.range (#R1+1),∑ d3∈W1.powerset,Nat.choose #R1 r*f i #d2 #d3 r)];refine sum_congr rfl fun i _ => ?_
 calc (#U1).choose i* ∑ d2∈V1.powerset,∑ r∈Finset.range (#R1+1),∑ d3∈W1.powerset,Nat.choose #R1 r*f i #d2 #d3 r
     =(#U1).choose i* ∑ j∈Finset.range (#V1+1),Nat.choose #V1 j*
         ∑ r∈Finset.range (#R1+1),∑ k∈Finset.range (#W1+1),Nat.choose #W1 k*(Nat.choose #R1 r*f i j k r):=by
         congr 1;rw[e V1 (fun j=> ∑ r∈Finset.range (#R1+1),∑ d3∈W1.powerset,(#R1).choose r*f i j #d3 r)];refine sum_congr rfl fun j _ => ?_;congr 1;refine sum_congr rfl fun r _ => ?_;rw[e W1 (fun k=>(#R1).choose r*f i j k r)]
   _ = _:=by
         rw[mul_sum];refine sum_congr rfl fun j _ => ?_;rw[mul_sum,sum_comm,mul_sum];refine sum_congr rfl fun k _ => ?_
         rw[mul_sum,mul_sum];refine sum_congr rfl fun r _ => by ring
lemma z40 (n t s:ℕ) (hs:s≤6) (hst:s≤ t) (hn:6+t - s≤ n) :
 let uOnly:=6 - s;let vOnly:=t - s;let rest:=n - (6+t - s)
 let L:=n / 2
 let b:= ∑ i∈Finset.range (uOnly+1),∑ j∈Finset.range (vOnly+1),
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),
   (Nat.choose uOnly i*Nat.choose vOnly j*Nat.choose s k*Nat.choose rest r)*
    if z21 n t i j k r >= L && z21 n t (uOnly - i) (vOnly - j) (s - k) (rest - r) >= L then 1 else 0
 let p:= ∑ i∈Finset.range (uOnly+1),∑ j∈Finset.range (vOnly+1),
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),
   (Nat.choose uOnly i*Nat.choose vOnly j*Nat.choose s k*Nat.choose rest r)*
    if ((i >0 && 2+z21 n t (i - 1) j k r >= L) || (k >0 && 2+z21 n t i j (k - 1) r >= L)) &&
     ((vOnly - j >0 && 2+z21 n t (uOnly - i) (vOnly - j - 1) (s - k) (rest - r) >= L) ||
      (s - k >0 && 2+z21 n t (uOnly - i) (vOnly - j) (s - k - 1) (rest - r) >= L))
    then 1 else 0
 z22 n t s=true→7*2^n<3*(b+2*p):=by
 intro uOnly vOnly rest L b p hck;unfold z22 at hck;have c:∀ (g1 g2:ℕ→ℕ→ℕ→ℕ→ℕ),
  (List.range (uOnly+1)).foldl (fun acc i=>
   (List.range (vOnly+1)).foldl (fun acc j=>
    (List.range (s+1)).foldl (fun acc k=>
     (List.range (rest+1)).foldl (fun (bb,pp) r=>
      (bb+g1 i j k r,pp+g2 i j k r)) acc) acc) acc) (0,0)=
  (∑ i∈Finset.range (uOnly+1),∑ j∈Finset.range (vOnly+1),
   ∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g1 i j k r,
   ∑ i∈Finset.range (uOnly+1),∑ j∈Finset.range (vOnly+1),
    ∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g2 i j k r):=by
  intro g1 g2;have d:∀ (m:ℕ) (h:ℕ→ℕ×ℕ) (init:ℕ×ℕ),
   (List.range m).foldl (fun (a,b) i=>(a+(h i).1,b+(h i).2)) init=
   (init.1+ ∑ i∈Finset.range m,(h i).1,init.2+ ∑ i∈Finset.range m,(h i).2):=fun m h init=>z3e m h init
  have e:∀ i j k acc,
   (List.range (rest+1)).foldl (fun (bb,pp) r=>(bb+g1 i j k r,pp+g2 i j k r)) acc=
   (acc.1+ ∑ r∈Finset.range (rest+1),g1 i j k r,
    acc.2+ ∑ r∈Finset.range (rest+1),g2 i j k r):=fun i j k acc=>d _ (fun r=>(g1 i j k r,g2 i j k r)) acc
  simp_rw[e];have h3:∀ i j acc,
   (List.range (s+1)).foldl (fun acc k=>(acc.1+ ∑ r∈Finset.range (rest+1),g1 i j k r,acc.2+ ∑ r∈Finset.range (rest+1),g2 i j k r)) acc=
   (acc.1+ ∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g1 i j k r,
    acc.2+ ∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g2 i j k r):=
   fun i j acc=>d _ (fun k=>(∑ r∈Finset.range (rest+1),g1 i j k r,∑ r∈Finset.range (rest+1),g2 i j k r)) acc
  simp_rw[h3];have h2:∀ i acc,
   (List.range (vOnly+1)).foldl (fun acc j=>(acc.1+ ∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g1 i j k r,acc.2+ ∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g2 i j k r)) acc=
   (acc.1+ ∑ j∈Finset.range (vOnly+1),∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g1 i j k r,
    acc.2+ ∑ j∈Finset.range (vOnly+1),∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g2 i j k r):=
   fun i acc=>d _ (fun j=>(∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g1 i j k r,∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g2 i j k r)) acc
  simp_rw[h2];have h1:=d (uOnly+1) (fun i=>
   (∑ j∈Finset.range (vOnly+1),∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g1 i j k r,
    ∑ j∈Finset.range (vOnly+1),∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g2 i j k r)) (0,0)
  simpa using h1
 have f:=of_decide_eq_true hck
 have g:1 <<< n=2^n:=by rw[Nat.shiftLeft_eq,one_mul]
 let g1:ℕ→ℕ→ℕ→ℕ→ℕ:=fun i j k r=>
  if z21 n t i j k r >= L && z21 n t (uOnly - i) (vOnly - j) (s - k) (rest - r) >= L
  then Nat.choose uOnly i*Nat.choose vOnly j*Nat.choose s k*Nat.choose rest r else 0
 let g2:ℕ→ℕ→ℕ→ℕ→ℕ:=fun i j k r=>
  if ((i >0 && 2+z21 n t (i - 1) j k r >= L) || (k >0 && 2+z21 n t i j (k - 1) r >= L)) &&
   ((vOnly - j >0 && 2+z21 n t (uOnly - i) (vOnly - j - 1) (s - k) (rest - r) >= L) ||
    (s - k >0 && 2+z21 n t (uOnly - i) (vOnly - j) (s - k - 1) (rest - r) >= L))
  then Nat.choose uOnly i*Nat.choose vOnly j*Nat.choose s k*Nat.choose rest r else 0
 have l:=c g1 g2;have o:(∑ i∈Finset.range (uOnly+1),∑ j∈Finset.range (vOnly+1),
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g1 i j k r,
  ∑ i∈Finset.range (uOnly+1),∑ j∈Finset.range (vOnly+1),
   ∑ k∈Finset.range (s+1),∑ r∈Finset.range (rest+1),g2 i j k r)=(b,p):=by
  have hmul_ite:∀ (w:ℕ) (cond:Bool),(if cond=true then w else 0)=w*if cond=true then 1 else 0:=
   fun w cond=>by cases cond <;> simp
  dsimp only[g1,g2,b,p];exact Prod.ext
   (by simp only[mul_ite,mul_one,mul_zero])
   (by simp only[mul_ite,mul_one,mul_zero])
 have q:(List.range (uOnly+1)).foldl (fun acc i=>
  (List.range (vOnly+1)).foldl (fun acc j=>
   (List.range (s+1)).foldl (fun acc k=>
    (List.range (rest+1)).foldl (fun (bb,pp) r=>
     let w:=Nat.choose uOnly i*Nat.choose vOnly j*Nat.choose s k*Nat.choose rest r
     let w1:=z21 n t i j k r
     let i2:=uOnly - i;let j2:=vOnly - j;let k2:=s - k;let r2:=rest - r
     let w2:=z21 n t i2 j2 k2 r2
     let bb':=if w1 >= L && w2 >= L then bb+w else bb
     let ok1:=(i >0 && 2+z21 n t (i - 1) j k r >= L) || (k >0 && 2+z21 n t i j (k - 1) r >= L)
     let ok2:=(j2 >0 && 2+z21 n t i2 (j2 - 1) k2 r2 >= L) || (k2 >0 && 2+z21 n t i2 j2 (k2 - 1) r2 >= L)
     (bb',if ok1 && ok2 then pp+w else pp)) acc) acc) acc) (0,0)=(b,p):=by
  rw[← o,← l];refine congrArg (fun fn=>(List.range (uOnly+1)).foldl fn (0,0)) (funext fun acc=>funext fun i=>
   congrArg (fun fn=>(List.range (vOnly+1)).foldl fn acc) (funext fun acc=>funext fun j=>
    congrArg (fun fn=>(List.range (s+1)).foldl fn acc) (funext fun acc=>funext fun k=>
     congrArg (fun fn=>(List.range (rest+1)).foldl fn acc) (funext fun ⟨bb,pp⟩=>funext fun r=>by
      dsimp only[g1,g2];split_ifs <;> simp))))
 dsimp only at f;rw[g] at f
 exact by rwa [show (List.range (uOnly+1)).foldl _ (0,0)=(b,p) from q] at f
set_option maxHeartbeats 800000 in
theorem simultaneous_centers_lemma {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A)
 (hno4:∀ c:ZMod M,∀ x∈dom A c,¬(2*x - c∈dom A c∧4*x - 3*c∈dom A c∧8*x - 7*c∈A∧4*x - 3*c≠ x∧8*x - 7*c≠ x))
 {c d:ZMod M} (hcd:c≠ d) (hc6:#(dom A c)=6) {t:ℕ} (hdt:#(dom A d)=t)
 (hcase:(#A,t)∈z23):False:=by
 have a:M<2^#A:=by omega
 have b:0< M:=Nat.pos_of_ne_zero (NeZero.ne M);have l:#(z1a A c)=6:=(z1b hinj c).trans hc6;have o:#(z1a A d)=t:=(z1b hinj d).trans hdt
 set U:=z1a A c;set V:=z1a A d;set n:=#A;set L:=n / 2
 have hs_le2:#(U∩V)≤2:=z20 b hA hinj hcd
 set s:=#(U∩V)
 have w:U⊆A:=fun u hu=>by rcases mem_image.mp hu with ⟨x,hx,rfl⟩;exact (mem_filter.mp hx).2
 have hf:V⊆A:=fun u hu=>by rcases mem_image.mp hu with ⟨x,hx,rfl⟩;exact (mem_filter.mp hx).2
 have hg:#(U∪V)=6+t - s:=by have:=Finset.card_union_add_card_inter U V;omega
 have hh:6+t - s≤ n:=by rw[← hg];exact card_le_card (union_subset w hf)
 have hs_ge:6+t - n≤ s:=by omega
 have ht_le6:t≤6:=by simp only[z23,List.mem_cons,List.not_mem_nil,or_false] at hcase;rcases hcase with h | h | h | h | h | h | h | h | h <;> (have:=congrArg Prod.snd h;dsimp only at this;omega)
 have hn:z24 n t=true:=by
  simp only[z23,List.mem_cons,List.not_mem_nil,or_false] at hcase;rcases hcase with h | h | h | h | h | h | h | h | h
  · rw[show n=10 from congrArg Prod.fst h,show t=6 from congrArg Prod.snd h];exact z25
  · rw[show n=11 from congrArg Prod.fst h,show t=6 from congrArg Prod.snd h];exact z26
  · rw[show n=12 from congrArg Prod.fst h,show t=6 from congrArg Prod.snd h];exact z27
  · rw[show n=13 from congrArg Prod.fst h,show t=6 from congrArg Prod.snd h];exact z28
  · rw[show n=14 from congrArg Prod.fst h,show t=6 from congrArg Prod.snd h];exact z29
  · rw[show n=10 from congrArg Prod.fst h,show t=5 from congrArg Prod.snd h];exact z2a
  · rw[show n=11 from congrArg Prod.fst h,show t=5 from congrArg Prod.snd h];exact z2b
  · rw[show n=12 from congrArg Prod.fst h,show t=5 from congrArg Prod.snd h];exact z2c
  · rw[show n=10 from congrArg Prod.fst h,show t=4 from congrArg Prod.snd h];exact z2d
 have ho:z22 n t s=true:=by
  unfold z24 at hn
  have ht:s - (6+t - n)∈List.range (3 - (6+t - n)):=List.mem_range.mpr (by omega)
  have:=List.all_eq_true.mp hn _ ht
  rwa [show 6+t - n+(s - (6+t - n))=s by omega] at this
 have hw:=z40 n t s (by have:=card_le_card (inter_subset_left (s₁:=U) (s₂:=V));omega)
  (by have:=card_le_card (inter_subset_right (s₁:=U) (s₂:=V));omega) hh ho
 have haa:n=10→ t=4→ dom A d⊆U:=by
  intro hn10 ht4
  have hdis:=(domain_inter_lemma hA hinj a hno4).2 c d hcd (by omega) (by omega)
  have hac:dom A c∪U⊆A:=union_subset (filter_subset _ _) w;have had:=(z34 hA hinj hM hno4 c).2 hc6
  have hinter_eq:dom A c∩U=(dom A c).filter fun x=>∃ y∈dom A c,2*y - c=x:=by
   ext x;simp only[mem_inter,U,z1a,mem_image,mem_filter]
  have hcard_int:#(dom A c∩U)≤2:=by
   calc #(dom A c∩U)=#(((dom A c).filter fun y=>2*y - c∈dom A c).image fun y=>2*y - c):=by
           congr 1;ext x;simp only[mem_inter,U,z1a,mem_image,mem_filter];constructor
           · rintro ⟨hxD,y,hyD,rfl⟩;exact ⟨y,⟨hyD,hxD⟩,rfl⟩
           · rintro ⟨y,⟨hyD,hxD⟩,rfl⟩;exact ⟨hxD,y,hyD,rfl⟩
     _≤#((dom A c).filter fun y=>2*y - c∈dom A c):=Finset.card_image_le
     _≤2:=had
  have hDU_card:#(dom A c∪U)=10:=by have:=Finset.card_union_add_card_inter (dom A c) U;have:=card_le_card hac;omega
  have hae:dom A c∪U=A:=eq_of_subset_of_card_le hac (by omega)
  intro x hx;have hxA:x∈A:=(mem_filter.mp hx).1;rw[← hae] at hxA;exact (mem_union.mp hxA).resolve_left (disjoint_right.mp hdis hx)
 let preC:ZMod M→ ZMod M:=fun u=>if h:∃ x∈dom A c,2*x - c=u then Classical.choose h else 0
 let preD:ZMod M→ ZMod M:=fun v=>if h:∃ x∈dom A d,2*x - d=v then Classical.choose h else 0
 have hag:∀ u∈U,preC u∈dom A c∧2*preC u=u+c:=fun u hu=>by
  rcases mem_image.mp hu with ⟨x,hx,rfl⟩;have hex:∃ y∈dom A c,2*y - c=2*x - c:=⟨x,hx,rfl⟩;have hs:=Classical.choose_spec hex;have hpe:preC (2*x - c)=Classical.choose hex:=dif_pos hex
  rw[hpe];exact ⟨hs.1,by linear_combination hs.2⟩
 have haj:∀ v∈V,preD v∈dom A d∧2*preD v=v+d:=fun v hv=>by
  rcases mem_image.mp hv with ⟨x,hx,rfl⟩;have hex:∃ y∈dom A d,2*y - d=2*x - d:=⟨x,hx,rfl⟩;have hs:=Classical.choose_spec hex;have hpe:preD (2*x - d)=Classical.choose hex:=dif_pos hex
  rw[hpe];exact ⟨hs.1,by linear_combination hs.2⟩
 let U1:=U\V;let V1:=V\U;let W1:=U∩V;let R1:=A\(U∪V)
 let ω (D:Finset (ZMod M)):ℕ:=z21 n t #(D∩U1) #(D∩V1) #(D∩W1) #(D∩R1)
 let aScore (D:Finset (ZMod M)):ℕ:=
  if n== 10 && t== 4 then #(D∩V1)+#(D∩W1)
  else min (min (#(D∩U1)+#(D∩W1)) (#(D∩V1)+#(D∩W1))) ((#(D∩U1)+#(D∩V1)+#(D∩W1)) / 2)
 have hω_eq:∀ D⊆A,ω D=#D+2*aScore D:=fun D hDA=>by
  have hak:#(D∩U1)+#(D∩V1)+#(D∩W1)+#(D∩R1)=#D:=by
   have hd1:Disjoint (D∩U1) (D∩V1):=Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff_sdiff;have hd2:Disjoint ((D∩U1)∪(D∩V1)) (D∩W1):=Finset.disjoint_union_left.mpr
    ⟨disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp (mem_inter.mp h2).2).2,
     disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp (mem_inter.mp h2).2).1⟩
   have hd3:Disjoint ((D∩U1)∪(D∩V1)∪(D∩W1)) (D∩R1):=Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr
     ⟨disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp (mem_inter.mp h2).2).2 (Finset.mem_union_left _ (mem_sdiff.mp (mem_inter.mp h1).2).1),
      disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp (mem_inter.mp h2).2).2 (Finset.mem_union_right _ (mem_sdiff.mp (mem_inter.mp h1).2).1)⟩,
     disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp (mem_inter.mp h2).2).2 (Finset.mem_union_left _ (mem_inter.mp (mem_inter.mp h1).2).1)⟩
   have hun:(D∩U1)∪(D∩V1)∪(D∩W1)∪(D∩R1)=D:=by
    ext x;simp only[mem_union,mem_inter,U1,V1,W1,R1,mem_sdiff];constructor
    · rintro (((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩) <;> exact h
    · intro hx;by_cases hu:x∈U <;> by_cases hv:x∈V
      · exact Or.inl (Or.inr ⟨hx,hu,hv⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨hx,hu,hv⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hx,hv,hu⟩))
      · exact Or.inr ⟨hx,hDA hx,fun h=>h.elim hu hv⟩
   have hc:=card_union_of_disjoint hd3;rw[card_union_of_disjoint hd2,card_union_of_disjoint hd1,hun] at hc;exact hc.symm
  dsimp[ω,z21,aScore];rw[hak]
 have hap:∀ (D:Finset (ZMod M)) (q:ℕ),D⊆A→ q≤ aScore D→
  ∃ m:ZMod M→ℕ,(q >0→∃ x∈A,2≤ m x)∧
   ∑ z∈A,m z=#D+2*q∧ ∑ z∈A,(m z:ZMod M)*z= ∑ z∈D,z+(q:ZMod M)*(c+d):=by
  intro D q hDA hq;have haq:∀ (m:ZMod M→ℕ) (u:ZMod M),u∈U→1≤ m u→
   let m':=fun z=>m z - (if z=u then 1 else 0)+(if z=preC u then 2 else 0)
   2≤ m' (preC u)∧ ∑ z∈A,m' z= ∑ z∈A,m z+1∧
   ∑ z∈A,(m' z:ZMod M)*z= ∑ z∈A,(m z:ZMod M)*z+c:=fun m u hu hmu=>by
   have hp:=hag u hu;have hpA:preC u∈A:=(mem_filter.mp hp.1).1;have huA:=w hu
   have hge2:2≤(if preC u=preC u then 2 else 0):=by simp
   refine ⟨by dsimp only;omega,?_,?_⟩
   · have h1: ∑ z∈A,(m z - (if z=u then 1 else 0)+(if z=preC u then 2 else 0))=
      (∑ z∈A,(m z - if z=u then 1 else 0))+ ∑ z∈A,if z=preC u then 2 else 0:=sum_add_distrib
     have h2: ∑ z∈A,(m z - if z=u then 1 else 0)+ ∑ z∈A,(if z=u then 1 else 0)= ∑ z∈A,m z:=by
      rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by split_ifs with h <;> (subst_vars;omega)
     rw[h1,show ∑ z∈A,(if z=preC u then 2 else 0)=2 by simp[hpA]]
     rw[show ∑ z∈A,(if z=u then 1 else 0)=1 by simp[huA]] at h2;omega
   · have h1: ∑ z∈A,((m z - (if z=u then 1 else 0)+(if z=preC u then 2 else 0):ℕ):ZMod M)*z=
      (∑ z∈A,((m z - if z=u then 1 else 0:ℕ):ZMod M)*z)+ ∑ z∈A,if z=preC u then (2:ZMod M)*z else 0:=by
      rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by push_cast;split_ifs <;> ring
     have h2:(∑ z∈A,((m z - if z=u then 1 else 0:ℕ):ZMod M)*z)+ ∑ z∈A,(if z=u then z else 0)=
      ∑ z∈A,(m z:ZMod M)*z:=by
      rw[← sum_add_distrib];refine sum_congr rfl fun z _ => ?_;split_ifs with h
      · subst h;rw[show (m z - 1:ℕ)=m z - 1 from rfl,Nat.cast_sub hmu];push_cast;ring
      · simp
     rw[h1,show ∑ z∈A,(if z=preC u then (2:ZMod M)*z else 0)=2*preC u by simp[hpA]]
     rw[show ∑ z∈A,(if z=u then z else 0)=u by simp[huA]] at h2;linear_combination h2+hp.2
  have hau:∀ (m:ZMod M→ℕ) (v:ZMod M),v∈V→1≤ m v→
   let m':=fun z=>m z - (if z=v then 1 else 0)+(if z=preD v then 2 else 0)
   2≤ m' (preD v)∧ ∑ z∈A,m' z= ∑ z∈A,m z+1∧
   ∑ z∈A,(m' z:ZMod M)*z= ∑ z∈A,(m z:ZMod M)*z+d:=fun m v hv hmv=>by
   have hp:=haj v hv;have hpA:preD v∈A:=(mem_filter.mp hp.1).1;have hvA:=hf hv
   have hge2:2≤(if preD v=preD v then 2 else 0):=by simp
   refine ⟨by dsimp only;omega,?_,?_⟩
   · have h1: ∑ z∈A,(m z - (if z=v then 1 else 0)+(if z=preD v then 2 else 0))=
      (∑ z∈A,(m z - if z=v then 1 else 0))+ ∑ z∈A,if z=preD v then 2 else 0:=sum_add_distrib
     have h2: ∑ z∈A,(m z - if z=v then 1 else 0)+ ∑ z∈A,(if z=v then 1 else 0)= ∑ z∈A,m z:=by
      rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by split_ifs with h <;> (subst_vars;omega)
     rw[h1,show ∑ z∈A,(if z=preD v then 2 else 0)=2 by simp[hpA]]
     rw[show ∑ z∈A,(if z=v then 1 else 0)=1 by simp[hvA]] at h2;omega
   · have h1: ∑ z∈A,((m z - (if z=v then 1 else 0)+(if z=preD v then 2 else 0):ℕ):ZMod M)*z=
      (∑ z∈A,((m z - if z=v then 1 else 0:ℕ):ZMod M)*z)+ ∑ z∈A,if z=preD v then (2:ZMod M)*z else 0:=by
      rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by push_cast;split_ifs <;> ring
     have h2:(∑ z∈A,((m z - if z=v then 1 else 0:ℕ):ZMod M)*z)+ ∑ z∈A,(if z=v then z else 0)=
      ∑ z∈A,(m z:ZMod M)*z:=by
      rw[← sum_add_distrib];refine sum_congr rfl fun z _ => ?_;split_ifs with h
      · subst h;rw[Nat.cast_sub hmv];push_cast;ring
      · simp
     rw[h1,show ∑ z∈A,(if z=preD v then (2:ZMod M)*z else 0)=2*preD v by simp[hpA]]
     rw[show ∑ z∈A,(if z=v then z else 0)=v by simp[hvA]] at h2;linear_combination h2+hp.2
  have haw:∀ (S:Finset (ZMod M)) (m:ZMod M→ℕ) (isC:Bool),
   (if isC then S⊆U else S⊆V)→(∀ u∈S,1≤ m u)→
   ∃ m':ZMod M→ℕ,(∀ u∉S,m u≤ m' u)∧(S.Nonempty→∃ x∈A,2≤ m' x)∧
    ∑ z∈A,m' z= ∑ z∈A,m z+#S∧
    ∑ z∈A,(m' z:ZMod M)*z= ∑ z∈A,(m z:ZMod M)*z+(#S:ZMod M)*(if isC then c else d):=by
   intro S;induction S using Finset.induction_on with
   | empty=>intro m _ _ _;exact ⟨m,fun _ _ => le_rfl,fun h=>absurd h Finset.not_nonempty_empty,by simp,by simp⟩
   | @insert u S hu ih=>
    intro m isC hS hm
    have hS':if isC then S⊆U else S⊆V:=by
     cases isC <;> (simp only[↓reduceIte,Bool.false_eq_true] at hS ⊢;exact Finset.Subset.trans (subset_insert u S) hS)
    rcases ih m isC hS' (fun x hx=>hm x (Finset.mem_insert_of_mem hx)) with ⟨m1,hmono,_,hsum1,hval1⟩;have hay:1≤ m1 u:=(hm u (Finset.mem_insert_self u S)).trans (hmono u hu);cases isC
    · simp only[Bool.false_eq_true,↓reduceIte] at hS
      have st:=hau m1 u (hS (Finset.mem_insert_self u S)) hay;refine ⟨fun z=>m1 z - (if z=u then 1 else 0)+(if z=preD u then 2 else 0),fun x hx=>?_,fun _ => ⟨preD u,(mem_filter.mp (haj u (hS (Finset.mem_insert_self u S))).1).1,st.1⟩,?_,?_⟩
      · simp only[mem_insert,not_or] at hx
        dsimp only;rw[if_neg hx.1];exact (hmono x hx.2).trans (by omega)
      · rw[card_insert_of_notMem hu,st.2.1,hsum1];omega
      · rw[card_insert_of_notMem hu,st.2.2,hval1];simp only[Bool.false_eq_true,↓reduceIte];push_cast;ring
    · simp only[↓reduceIte] at hS
      have st:=haq m1 u (hS (Finset.mem_insert_self u S)) hay;refine ⟨fun z=>m1 z - (if z=u then 1 else 0)+(if z=preC u then 2 else 0),fun x hx=>?_,fun _ => ⟨preC u,(mem_filter.mp (hag u (hS (Finset.mem_insert_self u S))).1).1,st.1⟩,?_,?_⟩
      · simp only[mem_insert,not_or] at hx
        dsimp only;rw[if_neg hx.1];exact (hmono x hx.2).trans (by omega)
      · rw[card_insert_of_notMem hu,st.2.1,hsum1];omega
      · rw[card_insert_of_notMem hu,st.2.2,hval1];simp only[↓reduceIte];push_cast;ring
  by_cases her:n=10∧t=4
  · have haz:aScore D=#(D∩V):=by
     dsimp[aScore];rw[show (n== 10 && t== 4)=true by simp[her]];simp only[↓reduceIte];have hba:Disjoint (D∩V1) (D∩W1):=Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp h1).2 (mem_inter.mp h2).1)
     have hbb:D∩V=(D∩V1)∪(D∩W1):=by
      ext x;simp only[mem_union,mem_inter,V1,W1,mem_sdiff];tauto
     rw[hbb,card_union_of_disjoint hba]
    rw[haz] at hq;rcases Finset.exists_subset_card_eq hq with ⟨Tv,hTv,hTvc⟩;have hDU:=haa her.1 her.2;have hgo:∀ (T:Finset (ZMod M)) (m:ZMod M→ℕ),T⊆V→(∀ v∈T,1≤ m v)→
     ∃ m':ZMod M→ℕ,(∀ z,z∉T→ m z≤ m' z)∧(T.Nonempty→∃ x∈A,2≤ m' x)∧
      ∑ z∈A,m' z= ∑ z∈A,m z+2*#T∧
      ∑ z∈A,(m' z:ZMod M)*z= ∑ z∈A,(m z:ZMod M)*z+(#T:ZMod M)*(c+d):=by
     intro T;induction T using Finset.induction_on with
     | empty=>intro m _ _;exact ⟨m,fun _ _ => le_rfl,fun h=>absurd h Finset.not_nonempty_empty,by simp,by simp⟩
     | @insert v T hv ih=>
      intro m hTV hm;rcases ih m ((subset_insert v T).trans hTV) (fun x hx=>hm x (Finset.mem_insert_of_mem hx)) with ⟨m2,hmono,_,h2c,h2s⟩;have hvV:=hTV (Finset.mem_insert_self v T);have hm2v:1≤ m2 v:=(hm v (Finset.mem_insert_self v T)).trans (hmono v hv);have sd:=hau m2 v hvV hm2v
      let m3:=fun z=>m2 z - (if z=v then 1 else 0)+(if z=preD v then 2 else 0)
      have hsc:=haq m3 (preD v) (hDU (haj v hvV).1) (le_trans (by omega:1≤2) sd.1)
      refine ⟨fun z=>m3 z - (if z=preD v then 1 else 0)+(if z=preC (preD v) then 2 else 0),
       fun z hz=>?_,fun _ => ⟨preC (preD v),(mem_filter.mp (hag _ (hDU (haj v hvV).1)).1).1,hsc.1⟩,
       by rw[card_insert_of_notMem hv,hsc.2.1,sd.2.1,h2c];omega,
       by rw[card_insert_of_notMem hv,hsc.2.2,sd.2.2,h2s];push_cast;ring⟩
      simp only[mem_insert,not_or] at hz;have hlt:m z≤ m2 z:=hmono z hz.2;dsimp only[m3];rw[if_neg hz.1];split_ifs <;> omega
    rcases hgo Tv (fun z=>if z∈D then 1 else 0) (hTv.trans inter_subset_right) (fun v hv=>by simp[(mem_inter.mp (hTv hv)).1]) with ⟨m',_,hrep,hmc,hms⟩;rw[hTvc,z3a hDA] at hmc;rw[hTvc,z3b hDA] at hms
    exact ⟨m',fun hq0=>hrep (card_pos.mp (by omega)),hmc,hms⟩
  · have haz:aScore D=min (min (#(D∩U1)+#(D∩W1)) (#(D∩V1)+#(D∩W1))) ((#(D∩U1)+#(D∩V1)+#(D∩W1)) / 2):=by
     dsimp[aScore];rw[show (n== 10 && t== 4)=false by
      by_contra h;simp only[Bool.not_eq_false,Bool.and_eq_true,beq_iff_eq] at h;exact her h]
     simp only[Bool.false_eq_true,↓reduceIte]
    rw[haz] at hq
    let i:=#(D∩U1);let j:=#(D∩V1);let k:=#(D∩W1)
    let q1:=min q i;let q2:=min q j;let r1:=q - q1;let r2:=q - q2
    have hr12:r1+r2≤ k:=by omega
    rcases Finset.exists_subset_card_eq (Nat.min_le_right q i) with ⟨Su,hSu,hSuc⟩;rcases Finset.exists_subset_card_eq (Nat.min_le_right q j) with ⟨Sv,hSv,hSvc⟩
    rcases Finset.exists_subset_card_eq (by omega:r1≤ k) with ⟨Sw1,hSw1,hSw1c⟩
    rcases Finset.exists_subset_card_eq (by have:=card_sdiff_add_card_eq_card hSw1;omega:r2≤#((D∩W1)\Sw1)) with ⟨Sw2,hSw2,hSw2c⟩
    let Sc:=Su∪Sw1;let Sd:=Sv∪Sw2
    have hbi:Disjoint Sc Sd:=Finset.disjoint_union_left.mpr
     ⟨Finset.disjoint_union_right.mpr
      ⟨Disjoint.mono (hSu.trans inter_subset_right) (hSv.trans inter_subset_right) disjoint_sdiff_sdiff,
       disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp (mem_inter.mp (hSu h1)).2).2 (mem_inter.mp (mem_inter.mp (sdiff_subset (hSw2 h2))).2).2⟩,
      Finset.disjoint_union_right.mpr
       ⟨disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp (mem_inter.mp (hSv h2)).2).2 (mem_inter.mp (mem_inter.mp (hSw1 h1)).2).1,
        disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp (hSw2 h2)).2 h1⟩⟩
    have hbj:Disjoint Su Sw1:=disjoint_left.mpr fun x h1 h2=>
     (mem_sdiff.mp (mem_inter.mp (hSu h1)).2).2 (mem_inter.mp (mem_inter.mp (hSw1 h2)).2).2
    have hbk:Disjoint Sv Sw2:=disjoint_left.mpr fun x h1 h2=>
     (mem_sdiff.mp (mem_inter.mp (hSv h1)).2).2 (mem_inter.mp (mem_inter.mp (sdiff_subset (hSw2 h2))).2).1
    have hbl:#Sc=q:=by rw[card_union_of_disjoint hbj,hSuc,hSw1c];omega
    have hbm:#Sd=q:=by rw[card_union_of_disjoint hbk,hSvc,hSw2c];omega
    have hSc_U:Sc⊆U:=union_subset (fun x hx=>(mem_sdiff.mp (mem_inter.mp (hSu hx)).2).1)
     (fun x hx=>(mem_inter.mp (mem_inter.mp (hSw1 hx)).2).1)
    have hSd_V:Sd⊆V:=union_subset (fun x hx=>(mem_sdiff.mp (mem_inter.mp (hSv hx)).2).1)
     (fun x hx=>(mem_inter.mp (mem_inter.mp (sdiff_subset (hSw2 hx))).2).2)
    have hbn:Sc⊆D:=union_subset (hSu.trans inter_subset_left) (hSw1.trans inter_subset_left);have hbo:Sd⊆D:=union_subset (hSv.trans inter_subset_left) ((hSw2.trans sdiff_subset).trans inter_subset_left)
    rcases haw Sc (fun z=>if z∈D then 1 else 0) true (by simpa) (fun u hu=>by simp[hbn hu]) with ⟨m1,hmono1,hrep1,h1c,h1s⟩
    rcases haw Sd m1 false (by simpa) (fun v hv=>by have hnv:v∉Sc:=disjoint_right.mp hbi hv;have:=hmono1 v hnv;simp[hbo hv] at this;exact this) with ⟨m2,_,hrep2,h2c,h2s⟩
    rw[hbl,z3a hDA] at h1c;rw[hbl,z3b hDA] at h1s;simp only[↓reduceIte] at h1s;rw[hbm,h1c] at h2c;rw[hbm,h1s] at h2s;simp only[Bool.false_eq_true,↓reduceIte] at h2s
    exact ⟨m2,fun hq0=>hrep2 (card_pos.mp (by omega)),by omega,by linear_combination h2s⟩
 let rep:ZMod M×ℤ→ ZMod M×ZMod 2:=fun p=>
  (p.1 - ((p.2 / 2:ℤ):ZMod M)*(c+d),((p.2 % 2).toNat:ZMod 2))
 have hbq:∀ p q:ZMod M×ℤ,rep p=rep q→
  ∃ k:ℤ,p.1=q.1+(k:ZMod M)*(c+d)∧p.2=q.2+2*k:=fun p q h=>by
  have h1:p.1 - ((p.2 / 2:ℤ):ZMod M)*(c+d)=q.1 - ((q.2 / 2:ℤ):ZMod M)*(c+d):=congrArg Prod.fst h;have h2:((p.2 % 2).toNat:ZMod 2)=((q.2 % 2).toNat:ZMod 2):=congrArg Prod.snd h
  have hmod:p.2 % 2=q.2 % 2:=by
   have ha:0≤ p.2 % 2∧p.2 % 2<2:=⟨Int.emod_nonneg _ (by norm_num),Int.emod_lt_of_pos _ (by norm_num)⟩
   have hb:0≤ q.2 % 2∧q.2 % 2<2:=⟨Int.emod_nonneg _ (by norm_num),Int.emod_lt_of_pos _ (by norm_num)⟩
   have hv:=congrArg ZMod.val h2;simp only[ZMod.val_natCast] at hv;omega
  refine ⟨p.2 / 2 - q.2 / 2,by push_cast;linear_combination h1,by omega⟩
 have hbr:∀ (B1 B2:Finset (ZMod M)) (e:ℕ) (k:ℤ) (add1 add2:ZMod M) (hasRep1 hasRep2:Bool),
  B1⊆A→ B2⊆A→
  (hasRep1=true→∃ x1∈A,2*x1=add1)→
  (hasRep2=true→∃ x2∈A,2*x2=add2)→
  L≤#B1+(if hasRep1 then 2 else 0)+2*aScore B1→
  L≤#B2+(if hasRep2 then 2 else 0)+2*aScore B2→
  1≤ k→(e=0∨e=1)→(e=0∨hasRep1=true∨hasRep2=true)→
  (#B1+(if hasRep1 then 2 else 0)+#B2+(if hasRep2 then 2 else 0):ℤ)+2*(k - e)=n→
  ∑ z∈B1,z+(if hasRep1 then add1 else 0)+ ∑ z∈B2,z+(if hasRep2 then add2 else 0)+((k - e:ℤ):ZMod M)*(c+d)= ∑ z∈A,z→
  False:=by
  intro B1 B2 e k add1 add2 hasRep1 hasRep2 hB1A hB2A hr1 hr2 hs1 hs2 hk he hke_ok hlen hsum
  have hbs:0≤ k - e:=by rcases he with rfl | rfl <;> omega
  set ke:=(k - e).toNat
  have hbt:(ke:ℤ)=k - e:=Int.toNat_of_nonneg hbs
  have hsum_le:ke≤ aScore B1+aScore B2:=by
   have h1:2*L≤#B1+(if hasRep1 then 2 else 0)+#B2+(if hasRep2 then 2 else 0)+2*(aScore B1+aScore B2):=by omega
   have h2L:n≤2*L+1:=by omega
   have h2:((#B1+(if hasRep1 then 2 else 0)+#B2+(if hasRep2 then 2 else 0):ℕ):ℤ)+2*(ke:ℤ)=n:=by
    rw[hbt];push_cast;exact hlen
   omega
  let k1:=min ke (aScore B1);let k2:=ke - k1
  rcases hap B1 k1 hB1A (Nat.min_le_right _ _) with ⟨m1,hm1r,hm1c,hm1s⟩
  rcases hap B2 k2 hB2A (by omega) with ⟨m2,hm2r,hm2c,hm2s⟩
  let ex1:ZMod M→ℕ:=if h:hasRep1=true then fun z=>if z=Classical.choose (hr1 h) then 2 else 0 else fun _ => 0
  let ex2:ZMod M→ℕ:=if h:hasRep2=true then fun z=>if z=Classical.choose (hr2 h) then 2 else 0 else fun _ => 0
  have hbu: ∑ z∈A,ex1 z=if hasRep1 then 2 else 0:=by
   dsimp[ex1];split_ifs with h
   · simp[(Classical.choose_spec (hr1 h)).1]
   · simp
  have hbv: ∑ z∈A,ex2 z=if hasRep2 then 2 else 0:=by
   dsimp[ex2];split_ifs with h
   · simp[(Classical.choose_spec (hr2 h)).1]
   · simp
  have hbw: ∑ z∈A,(ex1 z:ZMod M)*z=if hasRep1 then add1 else 0:=by
   dsimp[ex1];split_ifs with h
   · have hs:=Classical.choose_spec (hr1 h)
     calc _ = ∑ z∈A,if z=Classical.choose (hr1 h) then (2:ZMod M)*z else 0:=sum_congr rfl fun z _ => by by_cases hz:z=Classical.choose (hr1 h) <;> simp[hz]
       _ = 2*Classical.choose (hr1 h):=by simp[hs.1]
       _ = add1:=hs.2
   · simp
  have hbx: ∑ z∈A,(ex2 z:ZMod M)*z=if hasRep2 then add2 else 0:=by
   dsimp[ex2];split_ifs with h
   · have hs:=Classical.choose_spec (hr2 h)
     calc _ = ∑ z∈A,if z=Classical.choose (hr2 h) then (2:ZMod M)*z else 0:=sum_congr rfl fun z _ => by by_cases hz:z=Classical.choose (hr2 h) <;> simp[hz]
       _ = 2*Classical.choose (hr2 h):=by simp[hs.1]
       _ = add2:=hs.2
   · simp
  let m:ZMod M→ℕ:=fun z=>m1 z+ex1 z+m2 z+ex2 z
  have hmc: ∑ z∈A,m z=#A:=by
   have htot:#B1+(if hasRep1 then 2 else 0)+#B2+(if hasRep2 then 2 else 0)+2*ke=#A:=by
    have hbz:((#B1+(if hasRep1 then 2 else 0)+#B2+(if hasRep2 then 2 else 0)+2*ke:ℕ):ℤ)=(#A:ℤ):=by
     push_cast;rw[hbt];exact hlen
    exact_mod_cast hbz
   simp only[m,sum_add_distrib,hm1c,hm2c,hbu,hbv];omega
  have hms: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈A,z:=by
   have hrw: ∑ z∈A,(m z:ZMod M)*z=(∑ z∈A,(m1 z:ZMod M)*z)+(∑ z∈A,(ex1 z:ZMod M)*z)+
    (∑ z∈A,(m2 z:ZMod M)*z)+ ∑ z∈A,(ex2 z:ZMod M)*z:=by
    simp_rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;ring
   rw[hrw,hm1s,hm2s,hbw,hbx]
   have hkz:(k1:ZMod M)+(k2:ZMod M)=((k - e:ℤ):ZMod M):=by
    rw[← hbt];have:k1+k2=ke:=by omega
    exact_mod_cast congrArg (fun x:ℕ=>(x:ZMod M)) this
   linear_combination hsum+hkz*(c+d)
  have hce:∃ x∈A,2≤ m x:=by
   by_cases h1:hasRep1=true
   · exact ⟨Classical.choose (hr1 h1),(Classical.choose_spec (hr1 h1)).1,by dsimp[m,ex1];rw[dif_pos h1];simp;omega⟩
   · by_cases h2:hasRep2=true
     · exact ⟨Classical.choose (hr2 h2),(Classical.choose_spec (hr2 h2)).1,by dsimp[m,ex2];rw[dif_pos h2];simp⟩
     · have hke_pos:0< ke:=by
        rcases hke_ok with rfl | h1' | h2'
        · omega
        · exact absurd h1' h1
        · exact absurd h2' h2
       by_cases hk1:0< k1
       · rcases hm1r hk1 with ⟨x,hxA,hx2⟩;exact ⟨x,hxA,by dsimp[m];omega⟩
       · rcases hm2r (by omega) with ⟨x,hxA,hx2⟩;exact ⟨x,hxA,by dsimp[m];omega⟩
  rcases hce with ⟨x0,hx0A,hx02⟩;have hcf:=z2 hA Subset.rfl m hmc hms x0 hx0A;simp[hx0A] at hcf;omega
 let filtB:=A.powerset.filter fun D=>L≤ω D && L≤ω (A\D)
 let filtP:=A.powerset.filter fun D=>
  (∃ u∈D∩U,L≤2+ω (D.erase u))∧(∃ v∈(A\D)∩V,L≤2+ω ((A\D).erase v))
 let filtQ:=A.powerset.filter fun D=>
  (∃ v∈D∩V,L≤2+ω (D.erase v))∧(∃ u∈(A\D)∩U,L≤2+ω ((A\D).erase u))
 have hcg:#filtQ=#filtP:=Finset.card_bij (fun D _ => A\D)
  (fun D hD=>by
   have ⟨hDA,h1,h2⟩:=mem_filter.mp hD;have hch:=mem_powerset.mp hDA;exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
    h2,by rwa [Finset.sdiff_sdiff_eq_self hch]⟩)
  (fun D1 h1 D2 h2 heq=>by
   have h1A:=mem_powerset.mp (mem_filter.mp h1).1;have h2A:=mem_powerset.mp (mem_filter.mp h2).1;rw[← Finset.sdiff_sdiff_eq_self h1A,← Finset.sdiff_sdiff_eq_self h2A,heq])
  (fun D hD=>by
   have ⟨hDA,h1,h2⟩:=mem_filter.mp hD;have hch:=mem_powerset.mp hDA;refine ⟨A\D,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
    h2,by rwa [Finset.sdiff_sdiff_eq_self hch]⟩,Finset.sdiff_sdiff_eq_self hch ⟩)
 let B':=filtB.image fun D=>rep (∑ z∈D,z,#D)
 let Hc:=filtP.image fun D=>rep (∑ z∈D,z+c,(#D:ℤ)+1)
 let Hd:=filtQ.image fun D=>rep (∑ z∈D,z+d,(#D:ℤ)+1)
 have hck:#B' =#filtB:=card_image_of_injOn fun D1 h1 D2 h2 heq=>by
  have ⟨h1A,h1w⟩:=mem_filter.mp h1;have ⟨h2A,h2w⟩:=mem_filter.mp h2;have hcl:=mem_powerset.mp h1A;have hcm:=mem_powerset.mp h2A;simp only[Bool.and_eq_true,decide_eq_true_eq] at h1w h2w;rcases hbq (∑ z∈D1,z,#D1) (∑ z∈D2,z,#D2) heq with ⟨k,hsum_k,hlen_k⟩
  have hcn:#D1=#D2:=by
   rcases lt_trichotomy k 0 with hlt | rfl | hgt
   · exfalso;have hco:=Finset.sum_sdiff hcm (f:=id);dsimp[id] at hco;have hcp:=card_sdiff_add_card_eq_card hcm
     exact hbr D1 (A\D2) 0 (-k) 0 0 false false hcl sdiff_subset (by simp) (by simp)
      (by have:=hω_eq D1 hcl;simp;omega) (by have:=hω_eq (A\D2) sdiff_subset;simp;omega)
      (by omega) (Or.inl rfl) (Or.inl rfl) (by simp;omega) (by simp;push_cast;linear_combination hco+hsum_k)
   · omega
   · exfalso;have hco:=Finset.sum_sdiff hcl (f:=id);dsimp[id] at hco;have hcp:=card_sdiff_add_card_eq_card hcl
     exact hbr D2 (A\D1) 0 k 0 0 false false hcm sdiff_subset (by simp) (by simp)
      (by have:=hω_eq D2 hcm;simp;omega) (by have:=hω_eq (A\D1) sdiff_subset;simp;omega)
      (by omega) (Or.inl rfl) (Or.inl rfl) (by simp;omega) (by simp;linear_combination hco - hsum_k)
  have hcq: ∑ z∈D1,z= ∑ z∈D2,z:=by
   have hk0:k=0:=by omega
   rw[hk0] at hsum_k;simpa using hsum_k
  have hcf:=z2 hA hcm (fun z=>if z∈D1 then 1 else 0)
   (by rw[z3a hcl];omega) (by rw[z3b hcl];exact hcq)
  ext z;by_cases hz:z∈A
  · have h:=hcf z hz
    by_cases h1:z∈D1 <;> by_cases h2:z∈D2 <;> simp only[h1,h2,ite_true,ite_false] at h ⊢ <;> omega
  · exact ⟨fun h=>absurd (hcl h) hz,fun h=>absurd (hcm h) hz⟩
 have hct:∀ (c1 c2:ZMod M) (U1' U2':Finset (ZMod M))
  (pre1 pre2:ZMod M→ ZMod M),
  (∀ x∈U1',pre1 x∈A∧2*pre1 x=x+c1)→
  (∀ y∈U2',pre2 y∈A∧2*pre2 y=y+c2)→
  c1+c2=c+d→
  let F:=A.powerset.filter fun D=>
   (∃ u∈D∩U1',L≤2+ω (D.erase u))∧(∃ v∈(A\D)∩U2',L≤2+ω ((A\D).erase v));
  #(F.image fun D=>rep (∑ z∈D,z+c1,(#D:ℤ)+1))=#F:=by
  intro c1 c2 U1' U2' pre1 pre2 hp1 hp2 hcd_sum F;refine card_image_of_injOn fun D1 h1 D2 h2 heq=>?_;have ⟨h1A,⟨u1,hu1,hw1⟩,⟨v1,hv1,hwv1⟩⟩:=mem_filter.mp h1;have ⟨h2A,⟨u2,hu2,hw2⟩,⟨v2,hv2,hwv2⟩⟩:=mem_filter.mp h2;have hcl:=mem_powerset.mp h1A;have hcm:=mem_powerset.mp h2A;rcases hbq (∑ z∈D1,z+c1,(#D1:ℤ)+1) (∑ z∈D2,z+c1,(#D2:ℤ)+1) heq with ⟨k,hsum_k,hlen_k⟩;have hcu:∀ (Da Db:Finset (ZMod M)) (ub va:ZMod M) (kk:ℤ),
   Da⊆A→ Db⊆A→ ub∈Db∩U1' → va∈(A\Da)∩U2' →
   L≤2+ω (Db.erase ub)→ L≤2+ω ((A\Da).erase va)→1≤ kk→
   ∑ z∈Da,z+c1= ∑ z∈Db,z+c1+(kk:ZMod M)*(c+d)→
   (#Da:ℤ)+1=(#Db:ℤ)+1+2*kk→ False:=fun Da Db ub va kk hDa hDb hub hva hwb hwa hk hs hl=>by
   have h1e:=card_erase_of_mem (mem_inter.mp hub).1;have h2e:=card_erase_of_mem (mem_inter.mp hva).1;have hsc:=card_sdiff_add_card_eq_card hDa;have hs1:=Finset.add_sum_erase Db id (mem_inter.mp hub).1;dsimp[id] at hs1;have hs2:=Finset.add_sum_erase (A\Da) id (mem_inter.mp hva).1;dsimp[id] at hs2;have hss:=Finset.sum_sdiff hDa (f:=id);dsimp[id] at hss;exact hbr (Db.erase ub) ((A\Da).erase va) 1 kk (ub+c1) (va+c2) true true
    ((erase_subset _ _).trans hDb) ((erase_subset _ _).trans sdiff_subset)
    (fun _ => ⟨pre1 ub,hp1 ub (mem_inter.mp hub).2⟩)
    (fun _ => ⟨pre2 va,hp2 va (mem_inter.mp hva).2⟩)
    (by have:=hω_eq (Db.erase ub) ((erase_subset _ _).trans hDb);simp;omega)
    (by have:=hω_eq ((A\Da).erase va) ((erase_subset _ _).trans sdiff_subset);simp;omega)
    hk (Or.inr rfl) (Or.inr (Or.inl rfl))
    (by simp;have:=card_pos.mpr ⟨ub,(mem_inter.mp hub).1⟩;have:=card_pos.mpr ⟨va,(mem_inter.mp hva).1⟩;omega)
    (by simp;linear_combination hss+hs1+hs2 - hs+hcd_sum)
  have hcn:#D1=#D2:=by
   rcases lt_trichotomy k 0 with hlt | rfl | hgt
   · exfalso;exact hcu D2 D1 u1 v2 (-k) hcm hcl hu1 hv2 hw1 hwv2 (by omega)
      (by push_cast;linear_combination -hsum_k) (by omega)
   · omega
   · exfalso;exact hcu D1 D2 u2 v1 k hcl hcm hu2 hv1 hw2 hwv1 hgt hsum_k hlen_k
  have hk0:k=0:=by omega
  rw[hk0] at hsum_k;simp only[Int.cast_zero,zero_mul,add_zero] at hsum_k;have hcf:=z2 hA hcm (fun z=>if z∈D1 then 1 else 0)
   (by rw[z3a hcl];omega) (by rw[z3b hcl];linear_combination hsum_k)
  ext z;by_cases hz:z∈A
  · have h:=hcf z hz
    by_cases h1:z∈D1 <;> by_cases h2:z∈D2 <;> simp only[h1,h2,ite_true,ite_false] at h ⊢ <;> omega
  · exact ⟨fun h=>absurd (hcl h) hz,fun h=>absurd (hcm h) hz⟩
 have hda:∀ (c1 c2:ZMod M) (U1' U2':Finset (ZMod M))
  (pre1 pre2:ZMod M→ ZMod M),
  (∀ x∈U1',pre1 x∈A∧2*pre1 x=x+c1)→
  (∀ y∈U2',pre2 y∈A∧2*pre2 y=y+c2)→
  c1+c2=c+d→
  let F:=A.powerset.filter fun D=>
   (∃ u∈D∩U1',L≤2+ω (D.erase u))∧(∃ v∈(A\D)∩U2',L≤2+ω ((A\D).erase v))
  Disjoint B' (F.image fun D=>rep (∑ z∈D,z+c1,(#D:ℤ)+1)):=by
  intro c1 c2 U1' U2' pre1 pre2 hp1 hp2 hcd_sum F;refine disjoint_left.mpr fun q h1 h2=>?_;rcases mem_image.mp h1 with ⟨D1,hD1,rfl⟩;rcases mem_image.mp h2 with ⟨D2,hD2,heq⟩;have ⟨h1A,h1w⟩:=mem_filter.mp hD1;simp only[Bool.and_eq_true,decide_eq_true_eq] at h1w;have ⟨h2A,⟨u2,hu2,hwu2⟩,⟨v2,hv2,hwv2⟩⟩:=mem_filter.mp hD2;have hcl:=mem_powerset.mp h1A;have hcm:=mem_powerset.mp h2A;rcases hbq (∑ z∈D2,z+c1,(#D2:ℤ)+1) (∑ z∈D1,z,#D1) heq with ⟨k,hsum_k,hlen_k⟩;have h1e:=card_erase_of_mem (mem_inter.mp hu2).1;have hs1:=Finset.add_sum_erase D2 id (mem_inter.mp hu2).1;dsimp[id] at hs1;rcases lt_trichotomy k 0 with hlt | hk0 | hgt
  · have hss:=Finset.sum_sdiff hcl (f:=id);dsimp[id] at hss;have hsc:=card_sdiff_add_card_eq_card hcl;exact hbr (D2.erase u2) (A\D1) 0 (-k) (u2+c1) 0 true false
     ((erase_subset _ _).trans hcm) sdiff_subset
     (fun _ => ⟨pre1 u2,hp1 u2 (mem_inter.mp hu2).2⟩) (by simp)
     (by have:=hω_eq (D2.erase u2) ((erase_subset _ _).trans hcm);simp;omega)
     (by have:=hω_eq (A\D1) sdiff_subset;simp;omega)
     (by omega) (Or.inl rfl) (Or.inl rfl)
     (by simp;have:=card_pos.mpr ⟨u2,(mem_inter.mp hu2).1⟩;omega)
     (by simp;push_cast;linear_combination hss+hs1+hsum_k)
  · rw[hk0] at hsum_k hlen_k;simp only[Int.cast_zero,zero_mul,add_zero,mul_zero] at hsum_k hlen_k
    let m:ZMod M→ℕ:=fun z=>(if z∈D2.erase u2 then 1 else 0)+(if z=pre1 u2 then 2 else 0)
    have hp:=hp1 u2 (mem_inter.mp hu2).2
    have hmc: ∑ z∈A,m z=#D1:=by
     rw[sum_add_distrib,z3a ((erase_subset _ _).trans hcm),
      show ∑ z∈A,(if z=pre1 u2 then 2 else 0)=2 by simp[hp.1]]
     have:=card_pos.mpr ⟨u2,(mem_inter.mp hu2).1⟩;omega
    have hms: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈D1,z:=by
     have hrw: ∑ z∈A,(m z:ZMod M)*z=(∑ z∈A,((if z∈D2.erase u2 then 1 else 0:ℕ):ZMod M)*z)+ ∑ z∈A,if z=pre1 u2 then (2:ZMod M)*z else 0:=by
      rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
     rw[hrw,z3b ((erase_subset _ _).trans hcm),show ∑ z∈A,(if z=pre1 u2 then (2:ZMod M)*z else 0)=2*pre1 u2 by simp[hp.1]];linear_combination hs1+hp.2+hsum_k
    have hcf:=z2 hA hcl m hmc hms (pre1 u2) hp.1;dsimp[m] at hcf;simp only[ite_true] at hcf;split_ifs at hcf <;> omega
  · have hss:=Finset.sum_sdiff hcm (f:=id);dsimp[id] at hss;have hsc:=card_sdiff_add_card_eq_card hcm;have h2e:=card_erase_of_mem (mem_inter.mp hv2).1;have hs2:=Finset.add_sum_erase (A\D2) id (mem_inter.mp hv2).1;dsimp[id] at hs2;exact hbr D1 ((A\D2).erase v2) 1 k 0 (v2+c2) false true hcl ((erase_subset _ _).trans sdiff_subset)
     (by simp) (fun _ => ⟨pre2 v2,hp2 v2 (mem_inter.mp hv2).2⟩)
     (by have:=hω_eq D1 hcl;simp;omega)
     (by have:=hω_eq ((A\D2).erase v2) ((erase_subset _ _).trans sdiff_subset);simp;omega)
     hgt (Or.inr rfl) (Or.inr (Or.inr rfl))
     (by simp;have:=card_pos.mpr ⟨v2,(mem_inter.mp hv2).1⟩;omega)
     (by simp;linear_combination hss+hs2 - hsum_k+hcd_sum)
 have hdb:∀ x∈U,preC x∈A∧2*preC x=x+c:=fun x hx=>
  ⟨(mem_filter.mp (hag x hx).1).1,(hag x hx).2⟩
 have hdc:∀ y∈V,preD y∈A∧2*preD y=y+d:=fun y hy=>
  ⟨(mem_filter.mp (haj y hy).1).1,(haj y hy).2⟩
 have hdd:#Hc=#filtP:=hct c d U V preC preD hdb hdc rfl;have hde:#Hd=#filtP:=(hct d c V U preD preC hdc hdb (add_comm d c)).trans hcg;have hdf:Disjoint B' Hc:=hda c d U V preC preD hdb hdc rfl;have hdg:Disjoint B' Hd:=hda d c V U preD preC hdc hdb (add_comm d c)
 have hHcHd_lt:(#(Hc∩Hd):ℚ)<(2:ℚ)^n / 3:=by
  let P:=filtP.biUnion fun D1=>(filtQ.filter fun D2=>
   rep (∑ z∈D1,z+c,(#D1:ℤ)+1)=rep (∑ z∈D2,z+d,(#D2:ℤ)+1)).image fun D2=>(D1,D2)
  have hdh:#(Hc∩Hd)≤#P:=by
   have hsub:Hc∩Hd⊆P.image fun p=>rep (∑ z∈p.1,z+c,(#p.1:ℤ)+1):=fun q hq=>by
    have ⟨h1,h2⟩:=mem_inter.mp hq;rcases mem_image.mp h1 with ⟨D1,hD1,rfl⟩;rcases mem_image.mp h2 with ⟨D2,hD2,heq⟩;exact mem_image.mpr ⟨(D1,D2),mem_biUnion.mpr ⟨D1,hD1,
     mem_image.mpr ⟨D2,mem_filter.mpr ⟨hD2,heq.symm⟩,rfl⟩⟩,rfl⟩
   exact (card_le_card hsub).trans Finset.card_image_le
  have hdj:∀ p∈P,p.1⊆A∧p.2⊆A∧#p.1=#p.2∧ ∑ z∈p.1,z - ∑ z∈p.2,z=d - c:=fun p hp=>by
   rcases mem_biUnion.mp hp with ⟨D1,hD1,hD2' ⟩;rcases mem_image.mp hD2' with ⟨D2,hD2f,rfl⟩;have ⟨hD2,heq⟩:=mem_filter.mp hD2f;have ⟨h1A,⟨u1,hu1,hw1⟩,⟨v1,hv1,hwv1⟩⟩:=mem_filter.mp hD1;have ⟨h2A,⟨v2,hv2,hw2⟩,⟨u2,hu2,hwu2⟩⟩:=mem_filter.mp hD2;have hcl:=mem_powerset.mp h1A;have hcm:=mem_powerset.mp h2A;rcases hbq (∑ z∈D1,z+c,(#D1:ℤ)+1) (∑ z∈D2,z+d,(#D2:ℤ)+1) heq with ⟨k,hsum_k,hlen_k⟩
   have hcn:#D1=#D2:=by
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · exfalso;have h1e:=card_erase_of_mem (mem_inter.mp hu1).1;have h2e:=card_erase_of_mem (mem_inter.mp hu2).1;have hsc:=card_sdiff_add_card_eq_card hcm;have hs1:=Finset.add_sum_erase D1 id (mem_inter.mp hu1).1;dsimp[id] at hs1;have hs2:=Finset.add_sum_erase (A\D2) id (mem_inter.mp hu2).1;dsimp[id] at hs2;have hss:=Finset.sum_sdiff hcm (f:=id);dsimp[id] at hss;exact hbr (D1.erase u1) ((A\D2).erase u2) 1 (-k) (u1+c) (u2+c) true true
       ((erase_subset _ _).trans hcl) ((erase_subset _ _).trans sdiff_subset)
       (fun _ => ⟨preC u1,hdb u1 (mem_inter.mp hu1).2⟩)
       (fun _ => ⟨preC u2,hdb u2 (mem_inter.mp hu2).2⟩)
       (by have:=hω_eq (D1.erase u1) ((erase_subset _ _).trans hcl);simp;omega)
       (by have:=hω_eq ((A\D2).erase u2) ((erase_subset _ _).trans sdiff_subset);simp;omega)
       (by omega) (Or.inr rfl) (Or.inr (Or.inl rfl))
       (by simp;have:=card_pos.mpr ⟨u1,(mem_inter.mp hu1).1⟩;have:=card_pos.mpr ⟨u2,(mem_inter.mp hu2).1⟩;omega)
       (by simp;push_cast;linear_combination hss+hs1+hs2+hsum_k)
    · omega
    · exfalso;have h1e:=card_erase_of_mem (mem_inter.mp hv2).1;have h2e:=card_erase_of_mem (mem_inter.mp hv1).1;have hsc:=card_sdiff_add_card_eq_card hcl;have hs1:=Finset.add_sum_erase D2 id (mem_inter.mp hv2).1;dsimp[id] at hs1;have hs2:=Finset.add_sum_erase (A\D1) id (mem_inter.mp hv1).1;dsimp[id] at hs2;have hss:=Finset.sum_sdiff hcl (f:=id);dsimp[id] at hss;exact hbr (D2.erase v2) ((A\D1).erase v1) 1 k (v2+d) (v1+d) true true
       ((erase_subset _ _).trans hcm) ((erase_subset _ _).trans sdiff_subset)
       (fun _ => ⟨preD v2,hdc v2 (mem_inter.mp hv2).2⟩)
       (fun _ => ⟨preD v1,hdc v1 (mem_inter.mp hv1).2⟩)
       (by have:=hω_eq (D2.erase v2) ((erase_subset _ _).trans hcm);simp;omega)
       (by have:=hω_eq ((A\D1).erase v1) ((erase_subset _ _).trans sdiff_subset);simp;omega)
       hgt (Or.inr rfl) (Or.inr (Or.inl rfl))
       (by simp;have:=card_pos.mpr ⟨v2,(mem_inter.mp hv2).1⟩;have:=card_pos.mpr ⟨v1,(mem_inter.mp hv1).1⟩;omega)
       (by simp;linear_combination hss+hs1+hs2 - hsum_k)
   have hk0:k=0:=by omega
   rw[hk0] at hsum_k;simp only[Int.cast_zero,zero_mul,add_zero] at hsum_k
   exact ⟨hcl,hcm,hcn,by linear_combination hsum_k⟩
  have hcr:=z3d Subset.rfl hA (fun p hp=>⟨(hdj p hp).1,(hdj p hp).2.1⟩)
   (fun p hp=>(hdj p hp).2.2.2) (g:=0) (fun p hp=>by have:=(hdj p hp).2.2.1;omega)
  dsimp only at hcr
  let R:=P.image fun p=>(p.1\p.2,p.2\p.1)
  have hbal:∀ r∈R,#r.1=#r.2∧1≤#r.1:=fun r hr=>by
   have hgv:=hcr.2.2.1 r hr
   have hpos:1≤#r.1:=by
    by_contra h0';have h10:#r.1=0:=by omega
    have h20:#r.2=0:=by omega
    have hd:=hcr.2.1 r hr;rw[card_eq_zero.mp h10,card_eq_zero.mp h20,sum_empty,sub_self] at hd
    exact hcd (by linear_combination hd)
   exact ⟨by omega,hpos⟩
  have hlt3:=z31 b Subset.rfl hA hinj hcr.1 hcr.2.2.2 hcr.2.1 hbal;have hpm:=z3c P R (fun p hp=>⟨(hdj p hp).1,(hdj p hp).2.1⟩) (fun p hp=>Finset.mem_image_of_mem _ hp) hcr.1
  have hdr:(0:ℚ)<(2:ℚ)^n:=by positivity
  calc (#(Hc∩Hd):ℚ)≤(#P:ℚ):=by exact_mod_cast hdh
    _≤(2:ℚ)^n* ∑ r∈R,z5 r:=hpm
    _<(2:ℚ)^n*(1 / 3):=mul_lt_mul_of_pos_left hlt3 hdr
    _ = (2:ℚ)^n / 3:=by ring
 have hds:#(B' ∪Hc∪Hd)≤2*M:=by
  calc #(B' ∪Hc∪Hd)≤#(Finset.univ:Finset (ZMod M×ZMod 2)):=Finset.card_le_univ _
    _ = 2*M:=by simp[Fintype.card_prod,ZMod.card,mul_comm]
 have hdu:#B' +#Hc+#Hd=#(B' ∪Hc∪Hd)+#(Hc∩Hd):=by
  have h1:=Finset.card_union_add_card_inter B' (Hc∪Hd);have h2:=Finset.card_union_add_card_inter Hc Hd;have hdv:Disjoint B' (Hc∪Hd):=Finset.disjoint_union_right.mpr ⟨hdf,hdg⟩;rw[disjoint_iff_inter_eq_empty.mp hdv,card_empty,add_zero] at h1;rw[union_assoc];omega
 have hdw:A=U1∪V1∪W1∪R1:=by
  ext x;simp only[mem_union,U1,V1,W1,R1,mem_sdiff,mem_inter];constructor
  · intro hx;by_cases hu:x∈U <;> by_cases hv:x∈V
    · exact Or.inl (Or.inr ⟨hu,hv⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨hu,hv⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hv,hu⟩))
    · exact Or.inr ⟨hx,fun h=>h.elim hu hv⟩
  · rintro (((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩);exact w h;exact hf h;exact w h;exact h
 have hdx:Disjoint U1 V1:=disjoint_sdiff_sdiff;have hdy:Disjoint U1 W1:=disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp h1).2 (mem_inter.mp h2).2;have hdz:Disjoint U1 R1:=disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp h2).2 (Finset.mem_union_left _ (mem_sdiff.mp h1).1);have hea:Disjoint V1 W1:=disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp h1).2 (mem_inter.mp h2).1;have heb:Disjoint V1 R1:=disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp h2).2 (Finset.mem_union_right _ (mem_sdiff.mp h1).1);have hec:Disjoint W1 R1:=disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp h2).2 (Finset.mem_union_left _ (mem_inter.mp h1).1)
 have hed:#U1=6 - s:=by have h1:=Finset.card_sdiff_add_card_inter U V;rw[l] at h1;change #U1+s=6 at h1;omega
 have hee:#V1=t - s:=by have h1:=Finset.card_sdiff_add_card_inter V U;rw[inter_comm,o] at h1;change #V1+s=t at h1;omega
 have hef:#R1=n - (6+t - s):=by have h1:=card_sdiff_add_card_eq_card (union_subset w hf);change #R1+#(U∪V)=n at h1;omega
 have hcp:∀ (D:Finset (ZMod M)) (X:Finset (ZMod M)),D⊆A→ X⊆A→#((A\D)∩X)=#X - #(D∩X):=fun D X _ hXA=>by
  have heq:(A\D)∩X=X\(D∩X):=by ext x;simp only[mem_inter,mem_sdiff];exact ⟨fun ⟨⟨_,h2⟩,h3⟩=>⟨h3,fun h=>h2 h.1⟩,fun ⟨h1,h2⟩=>⟨⟨hXA h1,fun h=>h2 ⟨h,h1⟩⟩,h1⟩⟩
  rw[heq,Finset.card_sdiff_of_subset inter_subset_right]
 have heh:#filtB= ∑ i∈Finset.range (6 - s+1),∑ j∈Finset.range (t - s+1),
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range (n - (6+t - s)+1),
   (Nat.choose (6 - s) i*Nat.choose (t - s) j*Nat.choose s k*Nat.choose (n - (6+t - s)) r)*
    if z21 n t i j k r >= L && z21 n t (6 - s - i) (t - s - j) (s - k) (n - (6+t - s) - r) >= L then 1 else 0:=by
  rw[card_filter]
  let fb:ℕ→ℕ→ℕ→ℕ→ℕ:=fun i j k r=>
   if z21 n t i j k r >= L && z21 n t (6 - s - i) (t - s - j) (s - k) (n - (6+t - s) - r) >= L then 1 else 0
  have hc: ∑ D∈A.powerset,(if L≤ω D && L≤ω (A\D) then 1 else 0)=
   ∑ D∈A.powerset,fb #(D∩U1) #(D∩V1) #(D∩W1) #(D∩R1):=
   sum_congr rfl fun D hD=>by
    have hDA:=mem_powerset.mp hD;dsimp[ω,fb];simp only[hcp D U1 hDA (sdiff_subset.trans w),hcp D V1 hDA (sdiff_subset.trans hf),
     hcp D W1 hDA (inter_subset_left.trans w),hcp D R1 hDA sdiff_subset,hed,hee,hef,show #W1=s from rfl,ge_iff_le]
  rw[hc,z3f A U1 V1 W1 R1 hdw hdx hdy hdz hea heb hec fb,hed,hee,hef]
 have hej: ∑ i∈Finset.range (6 - s+1),∑ j∈Finset.range (t - s+1),
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range (n - (6+t - s)+1),
   (Nat.choose (6 - s) i*Nat.choose (t - s) j*Nat.choose s k*Nat.choose (n - (6+t - s)) r)*
    (if ((i >0 && 2+z21 n t (i - 1) j k r >= L) || (k >0 && 2+z21 n t i j (k - 1) r >= L)) &&
     ((t - s - j >0 && 2+z21 n t (6 - s - i) (t - s - j - 1) (s - k) (n - (6+t - s) - r) >= L) ||
      (s - k >0 && 2+z21 n t (6 - s - i) (t - s - j) (s - k - 1) (n - (6+t - s) - r) >= L))
    then 1 else 0)≤#filtP:=by
  rw[← hed,← hee,← hef,← z3f A U1 V1 W1 R1 hdw hdx hdy hdz hea heb hec,card_filter];refine sum_le_sum fun D hD=>?_;have hDA:=mem_powerset.mp hD;have he1:=hcp D U1 hDA (sdiff_subset.trans w);have he2:=hcp D V1 hDA (sdiff_subset.trans hf);have he3:=hcp D W1 hDA (inter_subset_left.trans w);have he4:=hcp D R1 hDA sdiff_subset;split_ifs with hcond hfilt
  · exact le_rfl
  · exfalso;apply hfilt;simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hcond
    have heo:∀ (X Y:Finset (ZMod M)) (u:ZMod M),u∈X→ u∉Y→#(X.erase u∩Y)=#(X∩Y):=fun X Y u _ huY=>by
     congr 1;ext x;simp only[mem_inter,mem_erase];exact ⟨fun ⟨⟨_,h1⟩,h2⟩=>⟨h1,h2⟩,fun ⟨h1,h2⟩=>⟨⟨fun he=>huY (he ▸ h2),h1⟩,h2⟩⟩
    have hep:∀ (X Y:Finset (ZMod M)) (u:ZMod M),u∈X∩Y→#(X.erase u∩Y)=#(X∩Y) - 1:=fun X Y u hu=>by
     have heq:X.erase u∩Y=(X∩Y).erase u:=by
      ext x;simp only[mem_inter,mem_erase];exact ⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨h1,h2,h3⟩,fun ⟨h1,h2,h3⟩=>⟨⟨h1,h2⟩,h3⟩⟩
     rw[heq,card_erase_of_mem hu]
    constructor
    · rcases hcond.1 with ⟨hi,hωi⟩ | ⟨hk,hωk⟩
      · rcases card_pos.mp hi with ⟨u,hu⟩;refine ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,(mem_sdiff.mp (mem_inter.mp hu).2).1⟩,?_⟩;dsimp[ω];have c1:=hep D U1 u hu;have c2:=heo D V1 u (mem_inter.mp hu).1 (fun h=>disjoint_left.mp hdx (mem_inter.mp hu).2 h);have c3:=heo D W1 u (mem_inter.mp hu).1 (fun h=>disjoint_left.mp hdy (mem_inter.mp hu).2 h);have c4:=heo D R1 u (mem_inter.mp hu).1 (fun h=>disjoint_left.mp hdz (mem_inter.mp hu).2 h);rw[c1,c2,c3,c4];exact hωi
      · rcases card_pos.mp hk with ⟨u,hu⟩;refine ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,(mem_inter.mp (mem_inter.mp hu).2).1⟩,?_⟩;dsimp[ω];have c1:=heo D U1 u (mem_inter.mp hu).1 (fun h=>disjoint_right.mp hdy (mem_inter.mp hu).2 h);have c2:=heo D V1 u (mem_inter.mp hu).1 (fun h=>disjoint_right.mp hea (mem_inter.mp hu).2 h);have c3:=hep D W1 u hu;have c4:=heo D R1 u (mem_inter.mp hu).1 (fun h=>disjoint_left.mp hec (mem_inter.mp hu).2 h);rw[c1,c2,c3,c4];exact hωk
    · rcases hcond.2 with ⟨hj,hωj⟩ | ⟨hk,hωk⟩
      · rw[← he2] at hj;rcases card_pos.mp hj with ⟨v,hv⟩;refine ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,(mem_sdiff.mp (mem_inter.mp hv).2).1⟩,?_⟩;dsimp[ω];have c1:=heo (A\D) U1 v (mem_inter.mp hv).1 (fun h=>disjoint_right.mp hdx (mem_inter.mp hv).2 h);have c2:=hep (A\D) V1 v hv;have c3:=heo (A\D) W1 v (mem_inter.mp hv).1 (fun h=>disjoint_left.mp hea (mem_inter.mp hv).2 h);have c4:=heo (A\D) R1 v (mem_inter.mp hv).1 (fun h=>disjoint_left.mp heb (mem_inter.mp hv).2 h);rw[c1,c2,c3,c4,he1,he2,he3,he4];exact hωj
      · rw[← he3] at hk;rcases card_pos.mp hk with ⟨v,hv⟩;refine ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,(mem_inter.mp (mem_inter.mp hv).2).2⟩,?_⟩;dsimp[ω];have c1:=heo (A\D) U1 v (mem_inter.mp hv).1 (fun h=>disjoint_right.mp hdy (mem_inter.mp hv).2 h);have c2:=heo (A\D) V1 v (mem_inter.mp hv).1 (fun h=>disjoint_right.mp hea (mem_inter.mp hv).2 h);have c3:=hep (A\D) W1 v hv;have c4:=heo (A\D) R1 v (mem_inter.mp hv).1 (fun h=>disjoint_left.mp hec (mem_inter.mp hv).2 h);rw[c1,c2,c3,c4,he1,he2,he3,he4];exact hωk
  · exact Nat.zero_le _
  · exact le_rfl
 have htot_q:(7:ℚ)*(2:ℚ)^n<3*((#B':ℚ)+#Hc+#Hd):=by
  have hq:(7*2^n:ℚ)<3*((#filtB:ℚ)+2*(#filtP:ℚ)):=by
   have:7*2^n<3*(#filtB+2*#filtP):=by
    rw[← heh] at hw;exact lt_of_lt_of_le hw (Nat.mul_le_mul_left 3 (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hej) _))
   exact_mod_cast this
  rw[hck,hdd,hde];linarith
 have htot_ub:((#B':ℚ)+#Hc+#Hd)<2*(M:ℚ)+(2:ℚ)^n / 3:=by
  have hc:((#B':ℚ)+#Hc+#Hd)=(#(B' ∪Hc∪Hd):ℚ)+(#(Hc∩Hd):ℚ):=by exact_mod_cast hdu
  have hu:(#(B' ∪Hc∪Hd):ℚ)≤2*(M:ℚ):=by exact_mod_cast hds
  linarith
 have hMq:(M:ℚ)<(2:ℚ)^n:=by exact_mod_cast a
 linarith
end DS_SEC

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H1_R1.H2 :=
by
  intro hss hctr M _ A hA hinj hM hno4
  haveI : Fact (∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→((∀ r∈F,(#r.1=#r.2+1∧1≤#r.2)∨#r.1=#r.2+2)→(∃ a b:ZMod N,∀ r∈F,#r.1=2→#r.2=1→∑ x∈r.1,x-∑ x∈r.2,x=a∨∑ x∈r.1,x-∑ x∈r.2,x=b)→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤5/16)∧∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤67/256)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤9/32)) := ⟨hss⟩
  haveI : Fact (∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→let d c:=A.filter fun x=>2*x-c∈A;∀ c,#(d c)≤6∧(#(d c)=6→#((d c).filter fun x=>2*x-c∈d c)≤2)) := ⟨hctr⟩
  have hno4' : ∀ c : ZMod M, ∀ x ∈ dom A c, ¬(2 * x - c ∈ dom A c ∧ 4 * x - 3 * c ∈ dom A c ∧ 8 * x - 7 * c ∈ A ∧ 4 * x - 3 * c ≠ x ∧ 8 * x - 7 * c ≠ x) :=
    fun c x hx ⟨h2, h4, h8, hne4, hne8⟩ => by
    have h2A : 2 * x - c ∈ A := (Finset.mem_filter.mp h2).1
    have h4A : 4 * x - 3 * c ∈ A := (Finset.mem_filter.mp h4).1
    rcases hno4 c x (Finset.mem_filter.mp hx).1 h2A h4A h8 with h | h
    · exact hne4 h
    · exact hne8 h
  exact ⟨(domain_inter_lemma hA hinj hM hno4').1, (domain_inter_lemma hA hinj hM hno4').2,
         fun c e hce hc6 hcase => simultaneous_centers_lemma hA hinj hM hno4' hce hc6 rfl hcase⟩
