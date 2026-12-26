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
lemma binomRatio_le_of_step {p q:ℕ} (hp:1≤ p) (hq:1≤ q) :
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
lemma sum_rowMass_le_of_ratio {α:Type*} [DecidableEq α] {E:Finset α} {R:Finset (SRow α)}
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
lemma zc {α:Type*} [DecidableEq α] {E S:Finset α} {R:Finset (SRow α)}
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
lemma zd {α:Type*} [DecidableEq α] {E:Finset α} {R:Finset (SRow α)}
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
lemma ze {α:Type*} [DecidableEq α] {E S:Finset α} {R:Finset (SRow α)}
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z4 R) (hno:∀ r∈R,Disjoint r.1 S) :
 Set.InjOn (fun r:SRow α=>(r.1,r.2\S)) R∧
 (∀ s∈R.image (fun r=>(r.1,r.2\S)),s.1⊆E\S∧s.2⊆E\S∧Disjoint s.1 s.2)∧
 z4 (R.image (fun r=>(r.1,r.2\S))):=by
 have ⟨hsub_f,hcr_f,_⟩:=zd hsub hcr
 have a:∀ s∈R.image Prod.swap,Disjoint s.2 S:=fun s hs=>by
  rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact hno r hr
 have ⟨hinj_f,hsub_s,hcr_s⟩:=zc hsub_f hcr_f a;refine ⟨?_,?_,?_⟩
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
def zf {N:ℕ} (_A E:Finset (ZMod N)) (g:ℤ) (δ:ZMod N)
 (R:Finset (SRow (ZMod N))):Prop:=
 ∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2∧
  (r.1.Nonempty∨r.2.Nonempty)∧
  (#r.1:ℤ) - (#r.2:ℤ)=g∧
  ∑ x∈r.1,x - ∑ x∈r.2,x=δ
lemma z10 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 {g:ℤ} {δ:ZMod N} {R:Finset (SRow (ZMod N))} (hR:zf A E g δ R) :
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
 (_hδ:δ≠0) {R:Finset (SRow (ZMod N))} (hR:zf A E 0 δ R) :
 ∀ r∈R,1≤#r.1∧1≤#r.2:=by
 intro r hr;have ⟨_,_,_,hne,hg,hd⟩:=hR r hr
 have heq:#r.1=#r.2:=by omega
 rcases hne with h1 | h2
 · have:=card_pos.mpr h1;omega
 · have:=card_pos.mpr h2;omega
lemma z11 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 {g:ℤ} {δ:ZMod N} {R:Finset (SRow (ZMod N))} (hR:zf A E g δ R) :
 Set.InjOn Prod.fst (R:Set (SRow (ZMod N)))∧Set.InjOn Prod.snd (R:Set (SRow (ZMod N))):=by
 have a:=z10 hEA hA hR;refine ⟨?_,?_⟩
 · intro r hr r' hr' heq
   by_contra hne
   have ⟨⟨x,hx⟩,_⟩:=a r hr r' hr' hne;rw[mem_inter] at hx;exact disjoint_left.mp (hR r' hr').2.2.1 (heq ▸ hx.1) hx.2
 · intro r hr r' hr' heq
   by_contra hne
   have ⟨⟨x,hx⟩,_⟩:=a r hr r' hr' hne;rw[mem_inter] at hx;exact disjoint_left.mp (hR r hr).2.2.1 hx.1 (heq ▸ hx.2)
lemma rank1_card_le_one {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {δ:ZMod N}
 {R:Finset (SRow (ZMod N))} (hR:zf A E 0 δ R)
 (h1:∀ r∈R,#r.1=1∧#r.2=1):#R≤1:=by
 rw[card_le_one];intro r hr r' hr';rcases card_eq_one.mp (h1 r hr).1 with ⟨a,ha⟩;rcases card_eq_one.mp (h1 r hr).2 with ⟨b,hb⟩;rcases card_eq_one.mp (h1 r' hr').1 with ⟨c,hc⟩;rcases card_eq_one.mp (h1 r' hr').2 with ⟨d,hd⟩
 have e:a+d=c+b:=by
  have f:=(hR r hr).2.2.2.2.2;rw[ha,hb,sum_singleton,sum_singleton] at f;have g:=(hR r' hr').2.2.2.2.2;rw[hc,hd,sum_singleton,sum_singleton] at g
  linear_combination f - g
 have h:a∈A:=hEA ((hR r hr).1 (ha ▸ Finset.mem_singleton_self a));have j:b∈A:=hEA ((hR r hr).2.1 (hb ▸ Finset.mem_singleton_self b));have k:c∈A:=hEA ((hR r' hr').1 (hc ▸ Finset.mem_singleton_self c));have l:d∈A:=hEA ((hR r' hr').2.1 (hd ▸ Finset.mem_singleton_self d));rcases z3 hA hinj h l k j e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · exact Prod.ext (ha.trans hc.symm) (hb.trans hd.symm)
 · exfalso;exact disjoint_left.mp (hR r hr).2.2.1 (ha ▸ Finset.mem_singleton_self a) (hb ▸ Finset.mem_singleton_self a)
lemma z12 {N:ℕ} {A:Finset (ZMod N)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {a b c d:ZMod N} (ha:a∈A) (hb:b∈A) (hc:c∈A) (hd:d∈A)
 (hne:a≠ b) (heq:a - b=c - d):a=c∧b=d:=by
 have e:a+d=c+b:=by linear_combination heq
 rcases z3 hA hinj ha hd hc hb e with h | ⟨rfl,_⟩
 · exact ⟨h.1,h.2.symm⟩
 · exact absurd rfl hne
lemma rank2_card_le_three {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {δ:ZMod N}
 {R:Finset (SRow (ZMod N))} (hR:zf A E 0 δ R)
 (h2:∀ r∈R,#r.1=2∧#r.2=2):#R≤3:=by
 classical
 have f:=z10 hEA hA hR;have g:=(z11 hEA hA hR).1;have h2eq:∀ {a b c d:ZMod N},a∈A→ b∈A→ c∈A→ d∈A→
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
lemma z13 {n:ℕ} (f:Fin n→ Fin n) (hf:StrictMono f) (k:Fin n) :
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
def z14 {α:Type*} [DecidableEq α] {E:Finset α} (π:E ≃ Fin #E) (r:SRow α):Prop:=
 ∀ x∈r.1,∀ y∈r.2,∀ (hx:x∈E) (hy:y∈E),(π ⟨x,hx⟩).val<(π ⟨y,hy⟩).val
lemma z15 {α:Type*} [DecidableEq α] (E U:Finset α) (hUE:U⊆E)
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
lemma z16 {α:Type*} [DecidableEq α] (E U:Finset α) (hUE:U⊆E) (σ:U ≃ Fin #U) :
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
     intro k;have hk:=z13 _ f k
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
         have hc:=(mem_powersetCard.mp hS).2;dsimp[fiber];rw[dif_pos hc];exact z15 E U hUE S hc σ
   _ = slots.card*(#E - #U).factorial:=by simp
   _ = Nat.choose #E #U*(#E - #U).factorial:=by
         simp[slots,card_powersetCard,Fintype.card_fin]
lemma z17 {α:Type*} [DecidableEq α] (P Q:Finset α) (hd:Disjoint P Q) :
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
lemma z18 {α:Type*} [DecidableEq α] (E:Finset α) (r:SRow α)
 (h1:r.1⊆E) (h2:r.2⊆E) (hd:Disjoint r.1 r.2) :
 ((Finset.univ.filter fun π:E ≃ Fin #E=>z14 π r).card:ℚ)=
 (#E).factorial*z6 r:=by
 classical
 let U:=r.1∪r.2
 have c:U⊆E:=union_subset h1 h2;have d:#U=#r.1+#r.2:=card_union_of_disjoint hd
 let goodOrders:Finset (U ≃ Fin #U):=Finset.univ.filter fun σ=>
  ∀ x∈r.1,∀ y∈r.2,∀ (hx:x∈U) (hy:y∈U),(σ ⟨x,hx⟩).val<(σ ⟨y,hy⟩).val
 have e:(Finset.univ.filter fun π:E ≃ Fin #E=>z14 π r)=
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
  have o:∀ k,σ1 (σ2.symm k)=k:=z13 _ n;ext u
  have:=o (σ2 u);simp only[Equiv.symm_apply_apply] at this
  exact (congrArg Fin.val this)
 rw[e,card_biUnion j];have p:(∑ σ∈goodOrders,(Finset.univ.filter fun π:E ≃ Fin #E=>
  ∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ u).val<(σ v).val).card)*
  Nat.choose (#r.1+#r.2) #r.1=(#E).factorial:=by
  calc _ = goodOrders.card*(Nat.choose #E #U*(#E - #U).factorial)*Nat.choose (#r.1+#r.2) #r.1:=by
            congr 1;exact (sum_congr rfl fun σ _ => z16 E U c σ).trans (by simp)
    _ = ((#r.1).factorial*(#r.2).factorial*Nat.choose (#r.1+#r.2) #r.1)*
          (Nat.choose #E #U*(#E - #U).factorial):=by
            rw[z17 r.1 r.2 hd];ring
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
lemma z19 {N:ℕ} (hN:0< N) (x:ZMod N) (hx:2*x=0) :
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
lemma z1a {N:ℕ} (hN:0< N) {A:Finset (ZMod N)} (hA:IsValidMod A)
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
  z19 hN _ (by linear_combination a.2.2.2 - b.2.2.2)
 have f:(p1.1 - p1.2) - (p3.1 - p3.2)=0∨
  (N % 2=0∧(p1.1 - p1.2) - (p3.1 - p3.2)=((N / 2:ℕ):ZMod N)):=
  z19 hN _ (by linear_combination a.2.2.2 - c.2.2.2)
 rcases e with h | ⟨_,h2⟩
 · have ⟨ha,hb⟩:=z12 hA hinj a.1 a.2.1 b.1 b.2.1 a.2.2.1 (sub_eq_zero.mp h);exact h12 (Prod.ext ha hb)
 · rcases f with h | ⟨_,h3' ⟩
   · have ⟨ha,hb⟩:=z12 hA hinj a.1 a.2.1 c.1 c.2.1 a.2.2.1 (sub_eq_zero.mp h);exact h13 (Prod.ext ha hb)
   · have g:p2.1 - p2.2=p3.1 - p3.2:=by linear_combination h3' - h2
     have ⟨ha,hb⟩:=z12 hA hinj b.1 b.2.1 c.1 c.2.1 b.2.2.1 g;exact h23 (Prod.ext ha hb)
lemma z1b {α:Type*} {r:SRow α} (h1:#r.1=1) (h2:#r.2=1) :
 z5 r=1 / 4:=by
 unfold z5;rw[h1,h2];norm_num
lemma z1c {N:ℕ} {E:Finset (ZMod N)} {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1) :
 let F':=F.image Prod.swap
 (∀ r∈F',r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)∧
 z4 F' ∧
 (∀ r∈F',∑ x∈r.1,x - ∑ x∈r.2,x=-δ)∧
 (∀ r∈F',#r.1=#r.2∧2≤#r.1)∧
 ∑ r∈F',z5 r= ∑ r∈F,z5 r:=by
 have a:=zd hsub hcross;refine ⟨a.1,a.2.1,?_,?_,a.2.2⟩
 · intro s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;dsimp[Prod.swap];linear_combination -hdisp r hr
 · intro s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;dsimp[Prod.swap];have:=hbal r hr;omega
lemma z1d {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F) :
 ∑ r∈F,z6 r≤1:=by
 have a:(0:ℚ)<(#E).factorial:=by exact_mod_cast Nat.factorial_pos #E
 have b:(F:Set (SRow α)).PairwiseDisjoint
  (fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z14 π r):=by
  intro r1 hr1 r2 hr2 hne;refine disjoint_left.mpr fun π h1 h2=>?_;have c:=(mem_filter.mp h1).2;have d:=(mem_filter.mp h2).2;have ⟨hc1,hc2⟩:=hcross r1 hr1 r2 hr2 hne;rcases hc1 with ⟨x,hx⟩;rcases hc2 with ⟨y,hy⟩;have e:=mem_inter.mp hx;have f:=mem_inter.mp hy;exact lt_asymm (c x e.1 y f.2 ((hsub r1 hr1).1 e.1) ((hsub r1 hr1).2.1 f.2))
   (d y f.1 x e.2 ((hsub r2 hr2).1 f.1) ((hsub r2 hr2).2.1 e.2))
 have g:=Finset.card_le_univ (F.biUnion fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z14 π r)
 have h:Fintype.card (E ≃ Fin #E)=(#E).factorial:=by
  rw[Fintype.card_congr (Equiv.equivCongr (Equiv.refl E) (Fintype.equivOfCardEq (by simp:Fintype.card (Fin #E)=Fintype.card E))),
   Fintype.card_perm,Fintype.card_coe]
 rw[card_biUnion b,h] at g;have j: ∑ r∈F,((Finset.univ.filter fun π:E ≃ Fin #E=>z14 π r).card:ℚ)=
  (#E).factorial* ∑ r∈F,z6 r:=by
  rw[mul_sum];exact sum_congr rfl fun r hr=>z18 E r (hsub r hr).1 (hsub r hr).2.1 (hsub r hr).2.2
 have k:(#E).factorial* ∑ r∈F,z6 r≤(#E).factorial*1:=by
  rw[mul_one,← j];exact_mod_cast g
 exact le_of_mul_le_mul_left k a
def dom {M:ℕ} (A:Finset (ZMod M)) (c:ZMod M):Finset (ZMod M):=
 A.filter fun x=>2*x - c∈A
def z1e {M:ℕ} (A:Finset (ZMod M)) (c:ZMod M):Finset (ZMod M):=
 (dom A c).image fun x=>2*x - c
lemma z1f {M:ℕ} {A:Finset (ZMod M)} (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (c:ZMod M):#(z1e A c)=#(dom A c):=by
 refine card_image_of_injOn fun x hx y hy he=>?_;have a:x∈A:=(mem_filter.mp hx).1;have b:y∈A:=(mem_filter.mp hy).1
 exact hinj a b (by linear_combination he)
lemma dom_translate {M:ℕ} (A:Finset (ZMod M)) (c v:ZMod M) :
 dom (A.image (·+v)) (c+v)=(dom A c).image (·+v):=by
 ext y;simp only[dom,mem_filter,mem_image];constructor
 · rintro ⟨⟨x,hxA,rfl⟩,⟨z,hzA,hze⟩⟩;refine ⟨x,⟨hxA,?_⟩,rfl⟩
   have:z=2*x - c:=by linear_combination hze
   rwa [← this]
 · rintro ⟨x,⟨hxA,hx2⟩,rfl⟩
   exact ⟨⟨x,hxA,rfl⟩,2*x - c,hx2,by ring⟩
lemma isValidMod_translate {M:ℕ} {A:Finset (ZMod M)} (v:ZMod M) (hA:IsValidMod A) :
 IsValidMod (A.image (·+v)):=by
 simpa[add_comm] using z0 1 v hA
lemma inj_double_translate {M:ℕ} {A:Finset (ZMod M)} (v:ZMod M)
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
lemma not_mem_of_two_arrows {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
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
 #(z1e A c∩z1e A d)≤2:=by
 let xc:ZMod M→ ZMod M:=fun y=>
  if h:∃ x∈dom A c,2*x - c=y then Classical.choose h else 0
 let xd:ZMod M→ ZMod M:=fun y=>
  if h:∃ x∈dom A d,2*x - d=y then Classical.choose h else 0
 have a:∀ y∈z1e A c∩z1e A d,xc y∈A∧2*xc y - c=y:=fun y hy=>by
  have h:∃ x∈dom A c,2*x - c=y:=mem_image.mp (mem_inter.mp hy).1;dsimp[xc];rw[dif_pos h];exact ⟨(mem_filter.mp (Classical.choose_spec h).1).1,(Classical.choose_spec h).2⟩
 have b:∀ y∈z1e A c∩z1e A d,xd y∈A∧2*xd y - d=y:=fun y hy=>by
  have h:∃ x∈dom A d,2*x - d=y:=mem_image.mp (mem_inter.mp hy).2;dsimp[xd];rw[dif_pos h];exact ⟨(mem_filter.mp (Classical.choose_spec h).1).1,(Classical.choose_spec h).2⟩
 let P:=(z1e A c∩z1e A d).image fun y=>(xc y,xd y)
 have e:Set.InjOn (fun y=>(xc y,xd y)) ((z1e A c∩z1e A d:Finset (ZMod M)):Set (ZMod M)):=fun y1 hy1 y2 hy2 he=>by
  have h1:=(a y1 (Finset.mem_coe.mp hy1)).2;have h2:=(a y2 (Finset.mem_coe.mp hy2)).2;have f:xc y1=xc y2:=congrArg Prod.fst he;rw[← h1,← h2,f]
 rw[← card_image_of_injOn e]
 refine z1a hM hA hinj (c - d) P fun p hp=>by
  rcases mem_image.mp hp with ⟨y,hy,rfl⟩;have hc:=a y hy;have hd:=b y hy
  exact ⟨hc.1,hd.1,fun he=>hne (by linear_combination -hc.2+hd.2+2*he),
   by linear_combination hc.2 - hd.2⟩
def z20 {M:ℕ} (A S:Finset (ZMod M)) (b a:ZMod M):Bool:=
 decide (∃ W⊆A.erase a,#W=#(S.erase b)∧
  2*b+ ∑ x∈S.erase b,x=2*a+ ∑ x∈W,x)
section EX_SEC
variable [hss_ex:Fact (∀{N:ℕ}(hN:0< N){A E:Finset (ZMod N)},E⊆A→ IsValidMod A→ Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠ s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→ ∑ r∈F,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)∧∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x- ∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→ ∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→ ∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤67/256)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧ ∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤9/32))] [hctr_ex:Fact (∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→ Set.InjOn (fun x:ZMod M=>2*x) A→ M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→ let d c:=A.filter fun x=>2*x-c∈A;∀ c,#(d c)≤6∧(#(d c)=6→#((d c).filter fun x=>2*x-c∈d c)≤2))]
lemma z21 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z4 F)
 {d:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=d)
 (hbal:∀ r∈F,#r.1=#r.2∧1≤#r.1): ∑ r∈F,z5 r<1 / 3:=
 ((hss_ex.out hN hEA hA hinj hsub hcross).2 d hdisp).1 hbal
lemma z22 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z4 F)
 {d:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=d)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1): ∑ r∈F,z5 r≤67 / 256:=
 ((hss_ex.out hN hEA hA hinj hsub hcross).2 d hdisp).2.1 hbal
lemma z23 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hg1:∀ r∈F,#r.1=#r.2+1∧1≤#r.2) :
 #(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧ ∑ r∈F,z5 r≤9 / 32:=
 ((hss_ex.out hN hEA hA hinj hsub hcross).2 δ hdisp).2.2 hg1
lemma z24 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A)
 (hno4:∀ c:ZMod M,∀ x∈dom A c,¬(2*x - c∈dom A c∧4*x - 3*c∈dom A c∧8*x - 7*c∈A∧4*x - 3*c≠ x∧8*x - 7*c≠ x))
 (c:ZMod M):#(dom A c)≤6∧(#(dom A c)=6→#((dom A c).filter fun x=>2*x - c∈dom A c)≤2):=
 hctr_ex.out hA hinj hM (fun c' x hx h2 h4 h8=>by
  by_contra hc;push_neg at hc
  exact hno4 c' x (mem_filter.mpr ⟨hx,h2⟩) ⟨mem_filter.mpr ⟨h2,by convert h4 using 1;ring⟩,mem_filter.mpr ⟨h4,by convert h8 using 1;ring⟩,h8,hc.1,hc.2⟩) c
lemma z25 {α:Type*} [DecidableEq α] {B T:Finset α} (hTB:T⊆B) :
 ∑ z∈B,(if z∈T then 1 else 0)=#T:=by
 rw[Finset.sum_boole,Nat.cast_id];congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hTB h
lemma z26 {M:ℕ} {B T:Finset (ZMod M)} (hTB:T⊆B) :
 ∑ z∈B,((if z∈T then 1 else 0:ℕ):ZMod M)*z= ∑ z∈T,z:=by
 calc _ = ∑ z∈B,if z∈T then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
   _ = ∑ z∈B.filter (·∈T),z:=(sum_filter _ _).symm
   _ = _:=by congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>hTB h
lemma z27 {r j:ℕ} (hj:2≤ j) (hjr:j≤ r) :
 z8 r (r - j)≤1 / 4:=by
 have a:∀ s d:ℕ,2≤ d→ z8 (s+d) s≤1 / 4:=fun s d hd=>by
  suffices h:4*Nat.choose (2*s+d) s≤2^(2*s+d) by
   unfold z8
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
def z28 {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):Finset (SRow (ZMod M)):=
 let E:=(A.erase b).erase a
 (E.powerset.product E.powerset).filter fun r=>
  Disjoint r.1 r.2∧r.1.Nonempty∧#r.1=#r.2∧2*b+ ∑ x∈r.1,x=2*a+ ∑ x∈r.2,x
def z29 {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):Finset (ZMod M):=
 A.filter fun u=>u≠ b∧u≠ a∧∃ c∈A,c≠ b∧c≠ a∧c≠ u∧2*b+u=2*c+a
def z2a {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):Prop:=
 ∃ u∈(A.erase b).erase a,∃ v∈(A.erase b).erase a,u≠ v∧2*b+u=2*a+v
theorem prop_7_1 {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (hM:M<2^#A)
 (hno4:∀ c:ZMod M,∀ x∈dom A c,¬(2*x - c∈dom A c∧4*x - 3*c∈dom A c∧8*x - 7*c∈A∧4*x - 3*c≠ x∧8*x - 7*c≠ x)) :
 (∑ p∈A.offDiag,∑ U∈((A.erase p.1).erase p.2).powerset,
  if z20 A (insert p.1 U) p.1 p.2 then (1:ℝ) else 0) /
  ((#A:ℝ)*(#A - 1:ℝ)*(2:ℝ)^(#A - 2))≤67 / 256:=by
 have d:∀ b a:ZMod M,b∈A→ a∈A→ b≠ a→
  ∀ U⊆(A.erase b).erase a,∀ W⊆A.erase a,#W=#U→
  2*b+ ∑ x∈U,x=2*a+ ∑ x∈W,x→ b∉W:=by
  intro b a hbA haA hba U hj W hWA hlen hsum hl;have e:b∉U:=fun h=>(mem_erase.mp (Finset.mem_of_mem_erase (hj h))).1 rfl
  let m:ZMod M→ℕ:=fun z=>(if z∈W.erase b then 1 else 0)+(if z=a then 2 else 0)
  have l: ∑ z∈A,m z=#(insert b U):=by
   rw[show ∑ z∈A,m z=_ from sum_add_distrib,
    show ∑ z∈A,(if z∈W.erase b then 1 else 0)=#(W.erase b) by
     rw[Finset.sum_boole,Nat.cast_id];congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>Finset.mem_of_mem_erase (hWA (Finset.mem_of_mem_erase h)),
    show ∑ z∈A,(if z=a then 2 else 0)=2 by simp[haA],
    card_erase_of_mem hl,card_insert_of_notMem e]
   have:=card_pos.mpr ⟨b,hl⟩;omega
  have n: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈insert b U,z:=by
   have o: ∑ z∈A,(m z:ZMod M)*z=
    (∑ z∈A,((if z∈W.erase b then 1 else 0:ℕ):ZMod M)*z)+
    ∑ z∈A,if z=a then (2:ZMod M)*z else 0:=by
    rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
   have h1: ∑ z∈A,((if z∈W.erase b then 1 else 0:ℕ):ZMod M)*z= ∑ z∈W.erase b,z:=by
    calc _ = ∑ z∈A,if z∈W.erase b then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
      _ = ∑ z∈A.filter (·∈W.erase b),z:=(sum_filter _ _).symm
      _ = _:=by congr 1;ext z;simp only[mem_filter,and_iff_right_iff_imp];exact fun h=>Finset.mem_of_mem_erase (hWA (Finset.mem_of_mem_erase h))
   have q:=Finset.add_sum_erase W id hl;dsimp[id] at q
   rw[o,h1,show ∑ z∈A,(if z=a then (2:ZMod M)*z else 0)=2*a by simp[haA],sum_insert e];linear_combination q - hsum
  have s:=z2 hA (Finset.insert_subset hbA (fun x hx=>Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hj hx)))) m l n a haA;dsimp[m] at s;simp only[ite_true] at s;split_ifs at s <;> omega
 have t:∀ p∈A.offDiag,
  (∑ U∈((A.erase p.1).erase p.2).powerset,if z20 A (insert p.1 U) p.1 p.2 then (1:ℚ) else 0)=
  (2:ℚ)^(#A - 2)* ∑ r∈z28 A p.1 p.2,z5 r:=by
  intro ⟨b,a⟩ hp;have ⟨hbA,haA,hba⟩:=mem_offDiag.mp hp
  let E:=(A.erase b).erase a
  have hEc:#E=#A - 2:=by
   dsimp[E];rw[card_erase_of_mem (mem_erase.mpr ⟨hba.symm,haA⟩),card_erase_of_mem hbA];omega
  let good:=E.powerset.filter fun U=>z20 A (insert b U) b a=true
  have hh: ∑ U∈E.powerset,(if z20 A (insert b U) b a then (1:ℚ) else 0)=#good:=by
   rw[← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw[hh,← hEc]
  have hi:∀ U∈good,∃ W⊆E,#W=#U∧2*b+ ∑ x∈U,x=2*a+ ∑ x∈W,x:=fun U hU=>by
   have hj:=mem_powerset.mp (mem_filter.mp hU).1;have hk:=of_decide_eq_true (mem_filter.mp hU).2;rcases hk with ⟨W,hWA,hlen,hsum⟩;have e:b∉U:=fun h=>(mem_erase.mp (Finset.mem_of_mem_erase (hj h))).1 rfl;rw[erase_insert e] at hlen hsum;have hl:=d b a hbA haA hba U hj W hWA hlen hsum;exact ⟨W,fun x hx=>mem_erase.mpr ⟨(mem_erase.mp (hWA hx)).1,mem_erase.mpr ⟨fun he=>hl (he ▸ hx),Finset.mem_of_mem_erase (hWA hx)⟩⟩,hlen,hsum⟩
  have ho:∀ U W1 W2:Finset (ZMod M),W1⊆E→ W2⊆E→#W1=#U→#W2=#U→
   2*b+ ∑ x∈U,x=2*a+ ∑ x∈W1,x→2*b+ ∑ x∈U,x=2*a+ ∑ x∈W2,x→ W1=W2:=by
   intro U W1 W2 h1 h2 hc1 hc2 hs1 hs2;have ht:E⊆A:=(erase_subset _ _).trans (erase_subset _ _);have s:=z2 hA (h2.trans ht) (fun z=>if z∈W1 then 1 else 0)
    (by rw[z25 (h1.trans ht)];omega) (by rw[z26 (h1.trans ht)];linear_combination hs2 - hs1)
   ext z;by_cases hz:z∈A
   · have h:=s z hz;by_cases h1':z∈W1 <;> by_cases h2':z∈W2 <;> simp only[h1',h2',ite_true,ite_false] at h ⊢ <;> omega
   · exact ⟨fun h=>absurd (ht (h1 h)) hz,fun h=>absurd (ht (h2 h)) hz⟩
  let pickW:Finset (ZMod M)→ Finset (ZMod M):=fun U=>
   if h:∃ W⊆E,#W=#U∧2*b+ ∑ x∈U,x=2*a+ ∑ x∈W,x then Classical.choose h else ∅
  have hw:∀ U∈good,pickW U⊆E∧#(pickW U)=#U∧2*b+ ∑ x∈U,x=2*a+ ∑ x∈pickW U,x:=fun U hU=>by
   dsimp[pickW];rw[dif_pos (hi U hU)];exact Classical.choose_spec (hi U hU)
  have haa:#good= ∑ r∈z28 A b a,2^(#E - (#r.1+#r.2)):=by
   let fib (r:SRow (ZMod M)):=good.filter fun U=>(U\pickW U,pickW U\U)=r
   have had:good=(z28 A b a).biUnion fib:=by
    ext U;simp only[fib,mem_biUnion,mem_filter];constructor
    · intro hU;have ⟨hWE,hlen,hsum⟩:=hw U hU;have hj:=mem_powerset.mp (mem_filter.mp hU).1
      have hae:#(U\pickW U)=#(pickW U\U):=by
       have h1:=Finset.card_sdiff_add_card_inter U (pickW U);have h2:=Finset.card_sdiff_add_card_inter (pickW U) U;rw[inter_comm] at h2;omega
      have haf:2*b+ ∑ x∈U\pickW U,x=2*a+ ∑ x∈pickW U\U,x:=by
       have h1:=Finset.sum_sdiff (inter_subset_left (s₁:=U) (s₂:=pickW U)) (f:=id);have h2:=Finset.sum_sdiff (inter_subset_right (s₁:=U) (s₂:=pickW U)) (f:=id);rw[Finset.sdiff_inter_self_left] at h1;rw[Finset.sdiff_inter_self_right] at h2;dsimp[id] at h1 h2;linear_combination hsum+h1 - h2
      have hag:(U\pickW U).Nonempty:=by
       by_contra he;rw[Finset.not_nonempty_iff_eq_empty] at he
       have hQ0:pickW U\U=∅:=card_eq_zero.mp (by rw[← hae,he,card_empty])
       rw[he,hQ0,sum_empty,add_zero,add_zero] at haf;exact hba (hinj hbA haA haf)
      exact ⟨(U\pickW U,pickW U\U),mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hj),mem_powerset.mpr (sdiff_subset.trans hWE)⟩,disjoint_sdiff_sdiff,hag,hae,haf⟩,hU,rfl⟩
    · rintro ⟨_,_,hU,_⟩;exact hU
   have hai:(z28 A b a:Set (SRow (ZMod M))).PairwiseDisjoint fib:=fun r1 _ r2 _ hne=>
    disjoint_left.mpr fun U h1 h2=>hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
   rw[had,card_biUnion hai];refine sum_congr rfl fun r hr=>?_;have ⟨hpr,hdis,_,hlen_r,hsum_r⟩:=mem_filter.mp hr;have ⟨h1E,h2E⟩:=mem_product.mp hpr;have haj:=mem_powerset.mp h1E;have hak:=mem_powerset.mp h2E;have hal:r.1∪r.2⊆E:=union_subset haj hak
   rw[← show #(E\(r.1∪r.2)).powerset=2^(#E - (#r.1+#r.2)) by
    rw[Finset.card_powerset,Finset.card_sdiff_of_subset hal,card_union_of_disjoint hdis]]
   refine Finset.card_bij (fun U _ => U\r.1)
    (fun U hU=>by
     have ⟨hUg,heq⟩:=mem_filter.mp hU;have hj:=mem_powerset.mp (mem_filter.mp hUg).1;have hQeq:pickW U\U=r.2:=congrArg Prod.snd heq;refine mem_powerset.mpr fun x hx=>mem_sdiff.mpr ⟨hj (mem_sdiff.mp hx).1,fun hu=>?_⟩;rcases mem_union.mp hu with h1 | h2
     · exact (mem_sdiff.mp hx).2 h1
     · rw[← hQeq] at h2;exact (mem_sdiff.mp h2).2 (mem_sdiff.mp hx).1)
    (fun U1 h1 U2 h2 heq=>by
     have hr1:r.1⊆U1:=by rw[← congrArg Prod.fst (mem_filter.mp h1).2];exact sdiff_subset
     have hr2:r.1⊆U2:=by rw[← congrArg Prod.fst (mem_filter.mp h2).2];exact sdiff_subset
     rw[← Finset.sdiff_union_of_subset hr1,← Finset.sdiff_union_of_subset hr2,heq])
    (fun I hI=>by
     have hIE:=mem_powerset.mp hI;have hI1:Disjoint I r.1:=disjoint_left.mpr fun x hx h1=>(mem_sdiff.mp (hIE hx)).2 (Finset.mem_union_left _ h1);have hI2:Disjoint I r.2:=disjoint_left.mpr fun x hx h2=>(mem_sdiff.mp (hIE hx)).2 (Finset.mem_union_right _ h2)
     let U:=I∪r.1;let W:=I∪r.2
     have hj:U⊆E:=union_subset (fun x hx=>(mem_sdiff.mp (hIE hx)).1) haj;have hWE:W⊆E:=union_subset (fun x hx=>(mem_sdiff.mp (hIE hx)).1) hak
     have hat:#W=#U:=by rw[card_union_of_disjoint hI2,card_union_of_disjoint hI1,hlen_r]
     have hau:2*b+ ∑ x∈U,x=2*a+ ∑ x∈W,x:=by
      rw[sum_union hI1,sum_union hI2];linear_combination hsum_r
     have hUg:U∈good:=mem_filter.mpr ⟨mem_powerset.mpr hj,decide_eq_true ⟨W,
      fun x hx=>Finset.mem_of_mem_erase (by
       have hx':=hWE hx;dsimp[E] at hx';exact mem_erase.mpr ⟨(mem_erase.mp (Finset.mem_of_mem_erase hx')).1,
        mem_erase.mpr ⟨(mem_erase.mp hx').1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx')⟩⟩),
      by rw[erase_insert (fun h=>(mem_erase.mp (Finset.mem_of_mem_erase (hj h))).1 rfl)];exact hat,
      by rw[erase_insert (fun h=>(mem_erase.mp (Finset.mem_of_mem_erase (hj h))).1 rfl)];exact hau⟩⟩
     have hWp:pickW U=W:=ho U (pickW U) W (hw U hUg).1 hWE (hw U hUg).2.1 hat (hw U hUg).2.2 hau
     have hay:U\W=r.1:=by
      ext x;simp only[U,W,mem_sdiff,mem_union]
      constructor
      · rintro ⟨h | h,hn⟩;exact absurd (Or.inl h) hn;exact h
      · intro h;exact ⟨Or.inr h,fun hor=>hor.elim (disjoint_right.mp hI1 h) (disjoint_left.mp hdis h)⟩
     have haz:W\U=r.2:=by
      ext x;simp only[U,W,mem_sdiff,mem_union]
      constructor
      · rintro ⟨h | h,hn⟩;exact absurd (Or.inl h) hn;exact h
      · intro h;exact ⟨Or.inr h,fun hor=>hor.elim (disjoint_right.mp hI2 h) (disjoint_right.mp hdis h)⟩
     have hUf:U∈fib r:=mem_filter.mpr ⟨hUg,by rw[hWp,hay,haz]⟩
     exact ⟨U,hUf,by ext x;simp only[U,mem_sdiff,mem_union];constructor;rintro ⟨h | h,hn⟩;exact h;exact absurd h hn;intro h;exact ⟨Or.inl h,disjoint_left.mp hI1 h⟩⟩)
  have hbd:#good= ∑ r∈z28 A b a,2^(#E - (#r.1+#r.2)):=haa;rw[hbd,mul_sum];push_cast;refine sum_congr rfl fun r hr=>?_;have ⟨hpr,hdis,_,_,_⟩:=mem_filter.mp hr;have ⟨h1E,h2E⟩:=mem_product.mp hpr
  have hle:#r.1+#r.2≤#E:=by
   rw[← card_union_of_disjoint hdis];exact card_le_card (union_subset (mem_powerset.mp h1E) (mem_powerset.mp h2E))
  unfold z5
  have hpow:(2:ℚ)^#E=(2:ℚ)^(#E - (#r.1+#r.2))*(2:ℚ)^(#r.1+#r.2):=by
   rw[← pow_add];congr 1;omega
  rw[hpow];field_simp
 have hE1:∀ b∈A,∀ a∈A,b≠ a→∀ r∈z28 A b a,z29 A b a⊆r.2∧z29 A a b⊆r.1:=by
  intro b hbA a haA hba r hr;have ⟨hpr,hdis,_,hlen,hsum⟩:=mem_filter.mp hr;have ⟨h1E,h2E⟩:=mem_product.mp hpr;have haj:=mem_powerset.mp h1E;have hak:=mem_powerset.mp h2E;have ht:(A.erase b).erase a⊆A:=(erase_subset _ _).trans (erase_subset _ _);have hbg:∀ b a,b∈A→ a∈A→ b≠ a→∀ P Q:Finset (ZMod M),P⊆(A.erase b).erase a→ Q⊆(A.erase b).erase a→
   #P=#Q→2*b+ ∑ x∈P,x=2*a+ ∑ x∈Q,x→ z29 A b a⊆Q:=by
   intro b a hbA haA hba P Q hP hQ hlen hsum u hu;have ⟨huA,hub,hua,c,hcA,_,_,_,h2bc⟩:=mem_filter.mp hu
   by_contra hnu
   have haQ:a∉Q:=fun h=>(mem_erase.mp (hQ h)).1 rfl;have hbi:(A.erase b).erase a⊆A:=(erase_subset _ _).trans (erase_subset _ _)
   let m:ZMod M→ℕ:=fun z=>(if z∈P then 1 else 0)+(if z=c then 2 else 0)
   have l: ∑ z∈A,m z=#(insert a (insert u Q)):=by
    rw[show ∑ z∈A,m z=_ from sum_add_distrib,z25 (hP.trans hbi),
     show ∑ z∈A,(if z=c then 2 else 0)=2 by simp[hcA],
     card_insert_of_notMem (by simp[hua.symm,haQ]),card_insert_of_notMem hnu];omega
   have n: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈insert a (insert u Q),z:=by
    have o: ∑ z∈A,(m z:ZMod M)*z=
     (∑ z∈A,((if z∈P then 1 else 0:ℕ):ZMod M)*z)+ ∑ z∈A,if z=c then (2:ZMod M)*z else 0:=by
     rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
    rw[o,z26 (hP.trans hbi),show ∑ z∈A,(if z=c then (2:ZMod M)*z else 0)=2*c by simp[hcA],sum_insert (by simp[hua.symm,haQ]),sum_insert hnu]
    linear_combination hsum - h2bc
   have s:=z2 hA (Finset.insert_subset haA (Finset.insert_subset huA (hQ.trans hbi))) m l n c hcA;dsimp[m] at s;simp only[ite_true] at s;split_ifs at s <;> omega
  refine ⟨hbg b a hbA haA hba r.1 r.2 haj hak hlen hsum,
   hbg a b haA hbA hba.symm r.2 r.1
    (fun x hx=>mem_erase.mpr ⟨(mem_erase.mp (Finset.mem_of_mem_erase (hak hx))).1,mem_erase.mpr ⟨(mem_erase.mp (hak hx)).1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hak hx))⟩⟩)
    (fun x hx=>mem_erase.mpr ⟨(mem_erase.mp (Finset.mem_of_mem_erase (haj hx))).1,mem_erase.mpr ⟨(mem_erase.mp (haj hx)).1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (haj hx))⟩⟩)
    hlen.symm hsum.symm⟩
 have hbj:∀ b∈A,∀ a∈A,b≠ a→#(z29 A b a)≤5:=by
  intro b hbA a haA hba
  let c0:=2*b - a
  have hD6:#(dom A c0)≤6:=(z24 hA hinj hM hno4 c0).1
  have hbD:b∈dom A c0:=mem_filter.mpr ⟨hbA,by convert haA using 1;dsimp[c0];ring⟩
  let img:=(z29 A b a).image fun u=>u
  have hbl:z29 A b a⊆(z1e A c0).erase a:=fun u hu=>by
   have ⟨huA,_,hua,c,hcA,_,_,_,h2bc⟩:=mem_filter.mp hu;refine mem_erase.mpr ⟨hua,mem_image.mpr ⟨c,mem_filter.mpr ⟨hcA,?_⟩,?_⟩⟩
   · convert huA using 1;dsimp[c0];linear_combination -h2bc
   · dsimp[c0];linear_combination -h2bc
  have haO:a∈z1e A c0:=mem_image.mpr ⟨b,hbD,by dsimp[c0];ring⟩
  have hc:=card_le_card hbl;rw[card_erase_of_mem haO,z1f hinj c0] at hc;omega
 have hbn:∀ b∈A,∀ a∈A,b≠ a→(z29 A b a).Nonempty→(z29 A a b).Nonempty→
  #(z29 A b a)=1∧#(z29 A a b)=1∧z28 A b a=∅:=by
  intro b hbA a haA hba hne1 hne2
  have hbo:∀ u∈z29 A b a,∀ v∈z29 A a b,u=v:=fun u hu v hv=>by
   have ⟨huA,hub,hua,c,hcA,_,_,_,h1⟩:=mem_filter.mp hu;have ⟨hvA,hva,hvb,c',hc'A,_,_,_,h2⟩:=mem_filter.mp hv
   by_contra huv
   have hbp:({a,b,u,v}:Finset (ZMod M))⊆A:=fun z hz=>by simp at hz;rcases hz with rfl | rfl | rfl | rfl <;> assumption
   let m:ZMod M→ℕ:=fun z=>(if z=c then 2 else 0)+(if z=c' then 2 else 0)
   have l: ∑ z∈A,m z=#({a,b,u,v}:Finset (ZMod M)):=by
    rw[sum_add_distrib,show ∑ z∈A,(if z=c then 2 else 0)=2 by simp[hcA],
     show ∑ z∈A,(if z=c' then 2 else 0)=2 by simp[hc'A],
     card_insert_of_notMem (by simp[hba.symm,hua.symm,hva.symm]),
     card_insert_of_notMem (by simp[hub.symm,hvb.symm]),Finset.card_pair huv]
   have n: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈({a,b,u,v}:Finset (ZMod M)),z:=by
    have o: ∑ z∈A,(m z:ZMod M)*z=(∑ z∈A,if z=c then (2:ZMod M)*z else 0)+ ∑ z∈A,if z=c' then (2:ZMod M)*z else 0:=by
     rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
    rw[o,show ∑ z∈A,(if z=c then (2:ZMod M)*z else 0)=2*c by simp[hcA],
     show ∑ z∈A,(if z=c' then (2:ZMod M)*z else 0)=2*c' by simp[hc'A],
     sum_insert (by simp[hba.symm,hua.symm,hva.symm]),
     sum_insert (by simp[hub.symm,hvb.symm]),sum_pair huv]
    linear_combination -h1 - h2
   have s:=z2 hA hbp m l n c hcA;dsimp[m] at s;simp only[ite_true] at s;split_ifs at s <;> omega
  rcases hne1 with ⟨u0,hu0⟩;rcases hne2 with ⟨v0,hv0⟩;have huv0:=hbo u0 hu0 v0 hv0;subst huv0;have h1:z29 A b a={u0}:=Finset.ext fun x=>⟨fun hx=>mem_singleton.mpr (hbo x hx u0 hv0),fun hx=>mem_singleton.mp hx ▸ hu0⟩;have h2:z29 A a b={u0}:=Finset.ext fun x=>⟨fun hx=>mem_singleton.mpr (hbo u0 hu0 x hx).symm,fun hx=>mem_singleton.mp hx ▸ hv0⟩
  have hbs:z28 A b a=∅:=by
   by_contra hne;rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨r,hr⟩
   have ⟨hsub2,hsub1⟩:=hE1 b hbA a haA hba r hr;exact disjoint_left.mp (mem_filter.mp hr).2.1 (hsub1 hv0) (hsub2 hu0)
  exact ⟨by rw[h1,card_singleton],by rw[h2,card_singleton],hbs⟩
 have hE2: ∑ p∈A.offDiag,((#(z29 A p.1 p.2)+#(z29 A p.2 p.1):ℕ):ℚ)=
  2* ∑ p∈A.offDiag,(if z2a A p.1 p.2 then (1:ℚ) else 0):=by
  have hsym: ∑ p∈A.offDiag,#(z29 A p.2 p.1)= ∑ p∈A.offDiag,#(z29 A p.1 p.2):=
   sum_bij (fun p _ => p.swap)
    (fun p hp=>by have ⟨h1,h2,h3⟩:=mem_offDiag.mp hp;exact mem_offDiag.mpr ⟨h2,h1,h3.symm⟩)
    (fun _ _ _ _ h=>Prod.swap_injective h)
    (fun p hp=>⟨p.swap,by have ⟨h1,h2,h3⟩:=mem_offDiag.mp hp;exact mem_offDiag.mpr ⟨h2,h1,h3.symm⟩,Prod.swap_swap p⟩)
    (fun _ _ => rfl)
  have hbv: ∑ p∈A.offDiag,#(z29 A p.1 p.2)=
   ∑ p∈A.offDiag,if z2a A p.1 p.2 then 1 else 0:=by
   let LHS:=A.offDiag.sigma fun p=>z29 A p.1 p.2
   let RHS:=A.offDiag.filter fun p=>z2a A p.1 p.2
   have hcL:#LHS= ∑ p∈A.offDiag,#(z29 A p.1 p.2):=card_sigma _ _
   have hcR:#RHS= ∑ p∈A.offDiag,if z2a A p.1 p.2 then 1 else 0:=by
    rw[← sum_filter,sum_const,smul_eq_mul,mul_one]
   rw[← hcL,← hcR]
   let getC:ZMod M→ ZMod M→ ZMod M→ ZMod M:=fun b a u=>
    if h:∃ c∈A,c≠ b∧c≠ a∧c≠ u∧2*b+u=2*c+a then Classical.choose h else 0
   have hcc:∀ p∈LHS,getC p.1.1 p.1.2 p.2∈A∧getC p.1.1 p.1.2 p.2≠ p.1.1∧
    getC p.1.1 p.1.2 p.2≠ p.1.2∧getC p.1.1 p.1.2 p.2≠ p.2∧
    2*p.1.1+p.2=2*getC p.1.1 p.1.2 p.2+p.1.2:=fun ⟨⟨b,a⟩,u⟩ hp=>by
    have h:=(mem_filter.mp (mem_sigma.mp hp).2).2.2.2;dsimp[getC];rw[dif_pos h];exact Classical.choose_spec h
   refine Finset.card_bij (fun p _ => (p.1.1,getC p.1.1 p.1.2 p.2))
    (fun ⟨⟨b,a⟩,u⟩ hp=>by
     have ⟨hbA,haA,hba⟩:=mem_offDiag.mp (mem_sigma.mp hp).1;have ⟨huA,hub,hua,_⟩:=mem_filter.mp (mem_sigma.mp hp).2;have ⟨hcA,hcb,hca,hcu,heq⟩:=hcc ⟨⟨b,a⟩,u⟩ hp;exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbA,hcA,hcb.symm⟩,
      u,mem_erase.mpr ⟨hcu.symm,mem_erase.mpr ⟨hub,huA⟩⟩,
      a,mem_erase.mpr ⟨hca.symm,mem_erase.mpr ⟨hba.symm,haA⟩⟩,hua,heq⟩)
    (fun ⟨⟨b1,a1⟩,u1⟩ h1 ⟨⟨b2,a2⟩,u2⟩ h2 heq=>by
     have hb:b1=b2:=congrArg Prod.fst heq;subst hb;have hce:getC b1 a1 u1=getC b1 a2 u2:=congrArg Prod.snd heq;have ⟨hu1A,hub1,hua1,_⟩:=mem_filter.mp (mem_sigma.mp h1).2;have ⟨hu2A,hub2,hua2,_⟩:=mem_filter.mp (mem_sigma.mp h2).2;have ⟨_,ha1A,hb1a1⟩:=mem_offDiag.mp (mem_sigma.mp h1).1;have ⟨_,ha2A,hb2a2⟩:=mem_offDiag.mp (mem_sigma.mp h2).1;have g1:=hcc ⟨⟨b1,a1⟩,u1⟩ h1;have g2:=hcc ⟨⟨b1,a2⟩,u2⟩ h2
     have hcf:u1+a2=u2+a1:=by linear_combination g1.2.2.2.2 - g2.2.2.2.2+2*hce
     rcases z3 hA hinj hu1A ha2A hu2A ha1A hcf with ⟨hu,ha⟩ | ⟨h1',_⟩
     · exact congrArg₂ (fun a u=>(⟨(b1,a),u⟩:Σ _:ZMod M×ZMod M,ZMod M)) ha.symm hu
     · exact absurd h1' hua1)
    (fun ⟨b,c⟩ hp=>by
     have ⟨hmem,u,huE,a,haE,hua,heq⟩:=mem_filter.mp hp;have ⟨hbA,hcA,hbc⟩:=mem_offDiag.mp hmem
     have ⟨huc,hub,huA⟩:u≠ c∧u≠ b∧u∈A:=by simpa[mem_erase] using huE
     have ⟨hac,hab,haA⟩:a≠ c∧a≠ b∧a∈A:=by simpa[mem_erase] using haE
     have hpL:(⟨(b,a),u⟩:Σ _:ZMod M×ZMod M,ZMod M)∈LHS:=mem_sigma.mpr
      ⟨mem_offDiag.mpr ⟨hbA,haA,hab.symm⟩,mem_filter.mpr ⟨huA,hub,hua,c,hcA,hbc.symm,hac.symm,huc.symm,heq⟩⟩
     have gc:=hcc ⟨(b,a),u⟩ hpL
     exact ⟨⟨(b,a),u⟩,hpL,Prod.ext rfl (hinj gc.1 hcA (by linear_combination -gc.2.2.2.2+heq))⟩)
  have hnat: ∑ p∈A.offDiag,(#(z29 A p.1 p.2)+#(z29 A p.2 p.1))=
   2* ∑ p∈A.offDiag,if z2a A p.1 p.2 then 1 else 0:=by
   rw[sum_add_distrib,hsym,← two_mul,hbv]
  have hq:((∑ p∈A.offDiag,(#(z29 A p.1 p.2)+#(z29 A p.2 p.1)):ℕ):ℚ)=
   ((2* ∑ p∈A.offDiag,if z2a A p.1 p.2 then 1 else 0:ℕ):ℚ):=by exact_mod_cast hnat
  simpa only[Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hq
 have hci:∀ p∈A.offDiag,
  ∑ r∈z28 A p.1 p.2,z5 r≤
  (67 / 256:ℚ)+(55 / 768:ℚ)*
   ((if z2a A p.1 p.2 then (1:ℚ) else 0) - ((#(z29 A p.1 p.2)+#(z29 A p.2 p.1):ℕ):ℚ) / 2):=by
  intro ⟨b,a⟩ hp;have ⟨hbA,haA,hba⟩:=mem_offDiag.mp hp
  let E:=(A.erase b).erase a
  have ht:E⊆A:=(erase_subset _ _).trans (erase_subset _ _);have hcj:∀ r∈z28 A b a,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2:=fun r hr=>
   ⟨mem_powerset.mp (mem_product.mp (mem_filter.mp hr).1).1,
    mem_powerset.mp (mem_product.mp (mem_filter.mp hr).1).2,
    (mem_filter.mp hr).2.1⟩
  have hck:∀ r∈z28 A b a,∑ x∈r.1,x - ∑ x∈r.2,x=2*(a - b):=fun r hr=>by
   linear_combination (mem_filter.mp hr).2.2.2.2
  have hcl:∀ r∈z28 A b a,#r.1=#r.2∧1≤#r.1:=fun r hr=>
   ⟨(mem_filter.mp hr).2.2.2.1,card_pos.mpr (mem_filter.mp hr).2.2.1⟩
  have hcm:z4 (z28 A b a):=fun r1 h1 r2 h2 hne=>by
   have hbg:∀ x y:SRow (ZMod M),x∈z28 A b a→ y∈z28 A b a→ x≠ y→(x.1∩y.2).Nonempty:=by
    intro x y hx hy hxy;by_contra he;rw[Finset.not_nonempty_iff_eq_empty] at he;have hd:Disjoint x.1 y.2:=disjoint_iff_inter_eq_empty.mpr he;have ⟨hx1,hx2,hdx⟩:=hcj x hx;have ⟨hy1,hy2,hdy⟩:=hcj y hy;have hbx:=hcl x hx;have hby:=hcl y hy;have s:=z2 hA (union_subset (hx1.trans ht) (hy2.trans ht))
     (fun z=>(if z∈x.2 then 1 else 0)+(if z∈y.1 then 1 else 0))
     (by rw[sum_add_distrib,z25 (hx2.trans ht),z25 (hy1.trans ht),card_union_of_disjoint hd];omega)
     (by have: ∑ z∈A,(((if z∈x.2 then 1 else 0)+(if z∈y.1 then 1 else 0):ℕ):ZMod M)*z=
          (∑ z∈A,((if z∈x.2 then 1 else 0:ℕ):ZMod M)*z)+(∑ z∈A,((if z∈y.1 then 1 else 0:ℕ):ZMod M)*z):=by
          rw[← sum_add_distrib];exact sum_congr rfl fun z _ => by push_cast;ring
         rw[this,z26 (hx2.trans ht),z26 (hy1.trans ht),sum_union hd]
         linear_combination -(hck x hx)+hck y hy)
    have h1eq:x.1=y.1:=by
     ext z;constructor
     · intro hz;have h:=s z (ht (hx1 hz));simp[hz,disjoint_left.mp hdx hz] at h;exact h
     · intro hz;by_contra hn;have h:=s z (ht (hy1 hz))
       by_cases h2':z∈y.2;exact disjoint_left.mp hdy hz h2';simp[hn,h2',hz] at h
    have h2eq:x.2=y.2:=by
     ext z;constructor
     · intro hz;by_contra hn;have h:=s z (ht (hx2 hz))
       by_cases h1':z∈x.1;exact disjoint_left.mp hdx h1' hz;simp[h1',hn,hz] at h
     · intro hz;have h:=s z (ht (hy2 hz));simp[hz,disjoint_right.mp hdy hz] at h;exact h
    exact hxy (Prod.ext h1eq h2eq)
   exact ⟨hbg r1 r2 h1 h2 hne,hbg r2 r1 h2 h1 hne.symm⟩
  have hcp:=hbj b hbA a haA hba;have hcq:=hbj a haA b hbA hba.symm
  have h2ab_ne0:2*(a - b)≠0:=fun h=>hba (hinj haA hbA (by linear_combination h)).symm
  by_cases hdv:(z29 A b a).Nonempty∧(z29 A a b).Nonempty
  · rcases hbn b hbA a haA hba hdv.1 hdv.2 with ⟨k1,k2,hbs⟩
    have hnom:¬ z2a A b a:=by
     rintro ⟨u,huE,v,hvE,huv,hsum⟩
     have hr:({u},{v})∈z28 A b a:=mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr huE),mem_powerset.mpr (singleton_subset_iff.mpr hvE)⟩,
       Finset.disjoint_singleton.mpr huv,Finset.singleton_nonempty u,rfl,by simpa using hsum⟩
     rw[hbs] at hr;exact notMem_empty _ hr
    rw[hbs,sum_empty,if_neg hnom,k1,k2];norm_num
  ·
   have hcs:∃ (k:ℕ),k=#(z29 A b a)+#(z29 A a b)∧k≤5∧
    ((∃ H:Finset (ZMod M),#H=k∧∀ r∈z28 A b a,H⊆r.2)∨
     (∃ H:Finset (ZMod M),#H=k∧∀ r∈z28 A b a,H⊆r.1)):=by
    by_cases h1:(z29 A b a).Nonempty
    · have h2:z29 A a b=∅:=Finset.not_nonempty_iff_eq_empty.mp fun h2=>hdv ⟨h1,h2⟩
      exact ⟨#(z29 A b a),by simp[h2],hcp,Or.inl ⟨z29 A b a,rfl,fun r hr=>(hE1 b hbA a haA hba r hr).1⟩⟩
    · have h1e:z29 A b a=∅:=Finset.not_nonempty_iff_eq_empty.mp h1
      exact ⟨#(z29 A a b),by simp[h1e],hcq,Or.inr ⟨z29 A a b,rfl,fun r hr=>(hE1 b hbA a haA hba r hr).2⟩⟩
   rcases hcs with ⟨j,hjeq,hj5,hHside⟩;rw[← hjeq];by_cases hm:z2a A b a
   ·
    rcases hm with ⟨u,huE,v,hvE,huv,hsum_m⟩;have hr0:({u},{v})∈z28 A b a:=mem_filter.mpr
     ⟨mem_product.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr huE),mem_powerset.mpr (singleton_subset_iff.mpr hvE)⟩,
      Finset.disjoint_singleton.mpr huv,Finset.singleton_nonempty u,rfl,by simpa using hsum_m⟩
    have hj_le1:j≤1:=by
     rcases hHside with ⟨H,hHc,hHsub⟩ | ⟨H,hHc,hHsub⟩
     · have:=card_le_card (hHsub ({u},{v}) hr0);simpa[hHc] using this
     · have:=card_le_card (hHsub ({u},{v}) hr0);simpa[hHc] using this
    rw[if_pos ⟨u,huE,v,hvE,huv,hsum_m⟩];by_cases hj0:j=0
    · rw[hj0];have hlt:=z21 (Nat.pos_of_ne_zero (NeZero.ne M)) ht hA hinj hcj hcm hck hcl;norm_num;linarith
    · have hj1:j=1:=by omega
      rw[hj1]
      have hcy:z28 A b a={({u},{v})}:=by
       ext r;simp only[mem_singleton];constructor
       · intro hr;by_contra hne
         have ⟨hc1,hc2⟩:=hcm r hr ({u},{v}) hr0 hne;rcases hc1 with ⟨x1,hx1⟩;rcases hc2 with ⟨x2,hx2⟩
         have hcz:v∈r.1:=by have ⟨h1,h2⟩:=mem_inter.mp hx1;simp at h2;exact h2 ▸ h1
         have hda:u∈r.2:=by have ⟨h1,h2⟩:=mem_inter.mp hx2;simp at h1;exact h1 ▸ h2
         rcases hHside with ⟨H,hHc,hHsub⟩ | ⟨H,hHc,hHsub⟩
         · have hHv:H={v}:=eq_of_subset_of_card_le (hHsub _ hr0) (by simp[hHc,hj1])
           exact disjoint_left.mp (hcj r hr).2.2 hcz (hHsub r hr (by simp[hHv]))
         · have hHu:H={u}:=eq_of_subset_of_card_le (hHsub _ hr0) (by simp[hHc,hj1])
           exact disjoint_left.mp (hcj r hr).2.2 (hHsub r hr (by simp[hHu])) hda
       · rintro rfl;exact hr0
      rw[hcy,sum_singleton,z1b (card_singleton u) (card_singleton v)];norm_num
   ·
    rw[if_neg hm]
    have hdd:∀ r∈z28 A b a,2≤#r.1:=fun r hr=>by
     by_contra hlt;have h1:#r.1=1:=by have:=(hcl r hr).2;omega
     have h2:#r.2=1:=by have:=(hcl r hr).1;omega
     rcases card_eq_one.mp h1 with ⟨u,hu⟩;rcases card_eq_one.mp h2 with ⟨v,hv⟩;have hd:=(mem_filter.mp hr).2.2.2.2;rw[hu,hv,sum_singleton,sum_singleton] at hd
     have hda:u∈r.1:=by rw[hu];exact Finset.mem_singleton_self u
     have hcz:v∈r.2:=by rw[hv];exact Finset.mem_singleton_self v
     have huv:u≠ v:=fun h=>disjoint_left.mp (hcj r hr).2.2 hda (h ▸ hcz);exact hm ⟨u,(hcj r hr).1 hda,v,(hcj r hr).2.1 hcz,huv,hd⟩
    by_cases hj0:j=0
    · rw[hj0];simp only[Nat.cast_zero,zero_div,sub_zero,mul_zero,add_zero];exact z22 (Nat.pos_of_ne_zero (NeZero.ne M)) ht hA hinj hcj hcm hck (fun r hr=>⟨(hcl r hr).1,hdd r hr⟩)
    ·
     have hdf:∀ (G:Finset (SRow (ZMod M))) (H:Finset (ZMod M)) (δ:ZMod M),
      (∀ r∈G,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→ z4 G→
      (∀ r∈G,∑ x∈r.1,x - ∑ x∈r.2,x=δ)→
      (∀ r∈G,#r.1=#r.2∧2≤#r.1)→#H=j→(∀ r∈G,H⊆r.2)→
      ∑ r∈G,z5 r≤(67 / 256:ℚ) - (55 / 768:ℚ)*(j:ℚ) / 2:=by
      intro G H δ hGsub hGcr hGdisp hGbal hHc hHsub;have hst:=ze hGsub hGcr fun r hr=>
       disjoint_left.mpr fun w hw1 hwH=>disjoint_left.mp (hGsub r hr).2.2 hw1 (hHsub r hr hwH)
      have hdh: ∑ r∈G,z5 r=(1 / (2:ℚ)^j)* ∑ g∈G.image (fun r=>(r.1,r.2\H)),z5 g:=by
       rw[mul_sum,sum_image hst.1];refine sum_congr rfl fun r hr=>?_;have hc:=card_sdiff_add_card_eq_card (hHsub r hr);rw[hHc] at hc
       unfold z5;dsimp only;rw[show #r.1+#r.2=(#r.1+#(r.2\H))+j by omega,pow_add];ring
      rw[hdh];by_cases hj1:j=1
      · rw[hj1]
        have hdi: ∑ g∈G.image (fun r=>(r.1,r.2\H)),z5 g≤9 / 32:=
         (z23 (Nat.pos_of_ne_zero (NeZero.ne M)) (sdiff_subset.trans ht) hA hinj hst.2.1 hst.2.2
          (δ:=δ+ ∑ x∈H,x)
          (fun g hg=>by
           rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have hs:=Finset.sum_sdiff (hHsub r hr) (f:=id);dsimp[id] at hs ⊢
           linear_combination hGdisp r hr - hs)
          (fun g hg=>by
           rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have hc:=card_sdiff_add_card_eq_card (hHsub r hr);rw[hHc,hj1] at hc
           have:=hGbal r hr;dsimp only;omega)).2
        norm_num;linarith
      · have hj2:2≤ j:=by omega
        have hperm:=z1d hst.2.1 hst.2.2
        have hdi: ∑ g∈G.image (fun r=>(r.1,r.2\H)),z5 g≤1 / 4:=by
         calc _≤ ∑ g∈G.image (fun r=>(r.1,r.2\H)),(1 / 4:ℚ)*z6 g:=
               sum_le_sum fun g hg=>by
                 rw[z9]
                 have hrc:0≤ z6 g:=by dsimp[z6];positivity
                 rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have hc:=card_sdiff_add_card_eq_card (hHsub r hr);rw[hHc] at hc
                 have hbr:z8 #r.1 #(r.2\H)≤1 / 4:=by
                   rw[show #(r.2\H)=#r.1 - j by have:=(hGbal r hr).1;omega]
                   exact z27 hj2 (by have:=(hGbal r hr).1;omega)
                 dsimp only;nlinarith
           _ = (1 / 4:ℚ)* ∑ g∈G.image (fun r=>(r.1,r.2\H)),z6 g:=(mul_sum _ _ _).symm
           _≤1 / 4:=by linarith
        have hdk:j=2∨j=3∨j=4∨j=5:=by omega
        rcases hdk with rfl | rfl | rfl | rfl <;> (norm_num at hdi ⊢;linarith)
     rcases hHside with ⟨H,hHc,hHsub⟩ | ⟨H,hHc,hHsub⟩
     · have:=hdf (z28 A b a) H (2*(a - b)) hcj hcm hck (fun r hr=>⟨(hcl r hr).1,hdd r hr⟩) hHc hHsub;linarith
     · have hfl:=z1c hcj hcm hck (fun r hr=>⟨(hcl r hr).1,hdd r hr⟩)
       have:=hdf ((z28 A b a).image Prod.swap) H (-(2*(a - b))) hfl.1 hfl.2.1 hfl.2.2.1 hfl.2.2.2.1 hHc
        (fun g hg=>by rcases mem_image.mp hg with ⟨r,hr,rfl⟩;exact hHsub r hr)
       linarith [hfl.2.2.2.2]
 have hdm: ∑ p∈A.offDiag,∑ r∈z28 A p.1 p.2,z5 r≤(67 / 256:ℚ)*#A.offDiag:=by
  have hs:=sum_le_sum hci;simp only[sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,← Finset.sum_div] at hs;rw[hE2] at hs;linarith
 have hdn:(∑ p∈A.offDiag,∑ U∈((A.erase p.1).erase p.2).powerset,
  if z20 A (insert p.1 U) p.1 p.2 then (1:ℚ) else 0) /
  ((#A:ℚ)*((#A:ℚ) - 1)*(2:ℚ)^(#A - 2))≤67 / 256:=by
  have hdo:(#A.offDiag:ℚ)=(#A:ℚ)*((#A:ℚ) - 1):=by
   rw[offDiag_card];by_cases h0:#A=0
   · simp[h0]
   · have h1:1≤#A:=Nat.pos_of_ne_zero h0
     rw[show #A*#A - #A=#A*(#A - 1) by rw[Nat.mul_sub_left_distrib,mul_one],Nat.cast_mul,Nat.cast_sub h1];simp
  have hlhs: ∑ p∈A.offDiag,∑ U∈((A.erase p.1).erase p.2).powerset,
   (if z20 A (insert p.1 U) p.1 p.2 then (1:ℚ) else 0)=
   (2:ℚ)^(#A - 2)* ∑ p∈A.offDiag,∑ r∈z28 A p.1 p.2,z5 r:=by
   rw[mul_sum];exact sum_congr rfl t
  rw[hlhs];by_cases h2:#A≤1
  · have:(#A:ℚ)*((#A:ℚ) - 1)=0:=by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h | h <;> simp[h]
    rw[this,zero_mul,div_zero];norm_num
  · have hpos:(0:ℚ)<(#A:ℚ)*((#A:ℚ) - 1)*(2:ℚ)^(#A - 2):=by
     have hgt:(1:ℚ)<#A:=by exact_mod_cast (by omega:1<#A)
     positivity
    rw[div_le_iff₀ hpos];rw[hdo] at hdm
    have hpow_nn:(0:ℚ)≤(2:ℚ)^(#A - 2):=by positivity
    nlinarith
 have hdr:((∑ p∈A.offDiag,∑ U∈((A.erase p.1).erase p.2).powerset,
  if z20 A (insert p.1 U) p.1 p.2 then (1:ℝ) else 0) /
  ((#A:ℝ)*(#A - 1:ℝ)*(2:ℝ)^(#A - 2)))=
  (((∑ p∈A.offDiag,∑ U∈((A.erase p.1).erase p.2).powerset,
   if z20 A (insert p.1 U) p.1 p.2 then (1:ℚ) else 0) /
   ((#A:ℚ)*((#A:ℚ) - 1)*(2:ℚ)^(#A - 2)):ℚ):ℝ):=by
  push_cast;exact congrArg₂ (· / ·)
   (sum_congr rfl fun p _ => sum_congr rfl fun U _ => by by_cases h:z20 A (insert p.1 U) p.1 p.2=true <;> simp[h])
   rfl
 rw[hdr];have hds:=(Rat.cast_le (K:=ℝ)).mpr hdn;simpa only[Rat.cast_div,Rat.cast_ofNat] using hds
end EX_SEC

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1.H2 :=
by
  intro hss hctr M _ A hA hinj hM hno4
  haveI : Fact (∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→∑ r∈F,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)∧∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤67/256)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤9/32)) := ⟨hss⟩
  haveI : Fact (∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→let d c:=A.filter fun x=>2*x-c∈A;∀ c,#(d c)≤6∧(#(d c)=6→#((d c).filter fun x=>2*x-c∈d c)≤2)) := ⟨hctr⟩
  exact prop_7_1 hA hinj hM (fun c x hx ⟨h2, h4, h8, hne4, hne8⟩ => by
    have h2A : 2 * x - c ∈ A := (Finset.mem_filter.mp h2).1
    have h4A : 4 * x - 3 * c ∈ A := (Finset.mem_filter.mp h4).1
    rcases hno4 c x (Finset.mem_filter.mp hx).1 h2A h4A h8 with h | h
    · exact hne4 h
    · exact hne8 h)
