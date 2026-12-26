import OMAReductions.R_Arxiv_2607_08366_min_modulus_R3_H2_R1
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
lemma zd {p q:ℕ} (hp:1≤ p) (hq:1≤ q) (hsum:3≤ p+q) :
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
lemma zf {p:ℕ} (hp:5≤ p):z8 p p≤63 / 256:=by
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
lemma z10 {α:Type*} [DecidableEq α] {E:Finset α} {R:Finset (SRow α)}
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
lemma z11 {α:Type*} [DecidableEq α] {E S:Finset α} {R:Finset (SRow α)}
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
lemma z12 {α:Type*} [DecidableEq α] {E:Finset α} {R:Finset (SRow α)}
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
lemma strip_neg_cross {α:Type*} [DecidableEq α] {E S:Finset α} {R:Finset (SRow α)}
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z4 R) (hno:∀ r∈R,Disjoint r.1 S) :
 Set.InjOn (fun r:SRow α=>(r.1,r.2\S)) R∧
 (∀ s∈R.image (fun r=>(r.1,r.2\S)),s.1⊆E\S∧s.2⊆E\S∧Disjoint s.1 s.2)∧
 z4 (R.image (fun r=>(r.1,r.2\S))):=by
 have ⟨hsub_f,hcr_f,_⟩:=z12 hsub hcr
 have a:∀ s∈R.image Prod.swap,Disjoint s.2 S:=fun s hs=>by
  rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact hno r hr
 have ⟨hinj_f,hsub_s,hcr_s⟩:=z11 hsub_f hcr_f a;refine ⟨?_,?_,?_⟩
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
def z18 (p q i j:ℕ):ℚ:=
 (Nat.choose (p+q) p:ℚ)*(Nat.choose (i+j) i:ℚ) /
  (Nat.choose (p+q+i+j) (p+i):ℚ)
lemma z19 (p q:ℕ):∀ s i j:ℕ,i+j=s→1≤ s→
 z18 p q i j≤(1+(max p q:ℚ)) / (1+(p+q:ℚ)):=by
 intro s;induction s with
 | zero=>intro _ _ _ h;omega
 | succ s ih=>
  intro i j hij _;by_cases hs0:s=0
  · subst hs0
    rcases (by omega:(i=1∧j=0)∨(i=0∧j=1)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have a:(0:ℚ)< Nat.choose (p+q+1) (p+1):=by exact_mod_cast Nat.choose_pos (by omega)
      have b:(0:ℚ)<1+(p+q:ℚ):=by positivity
      dsimp[z18];simp only[Nat.choose_self,Nat.cast_one,mul_one];rw[div_le_div_iff₀ a b];have c:(Nat.choose (p+q) p:ℚ)*(1+(p+q:ℚ))=
       (Nat.choose (p+q+1) (p+1):ℚ)*(p+1:ℚ):=by
       have:=Nat.add_one_mul_choose_eq (p+q) p
       have hq:((p+q+1:ℕ):ℚ)*(Nat.choose (p+q) p:ℚ)=
        (Nat.choose (p+q+1) (p+1):ℚ)*((p+1:ℕ):ℚ):=by exact_mod_cast this
       push_cast at hq;linarith
      have d:(p:ℚ)≤ max (p:ℚ) q:=le_max_left _ _
      rw[show p+q+1+0=p+q+1 by omega];nlinarith [c,d,a]
    · have a:(0:ℚ)< Nat.choose (p+q+1) p:=by exact_mod_cast Nat.choose_pos (by omega)
      have b:(0:ℚ)<1+(p+q:ℚ):=by positivity
      dsimp[z18];simp only[Nat.choose_zero_right,Nat.cast_one,mul_one];rw[div_le_div_iff₀ a b];have e:Nat.choose (p+q+1) p=Nat.choose (p+q+1) (q+1):=
       Nat.choose_symm_of_eq_add (by omega)
      have f:Nat.choose (p+q) p=Nat.choose (p+q) q:=
       Nat.choose_symm_of_eq_add (by omega)
      have c:(Nat.choose (p+q) p:ℚ)*(1+(p+q:ℚ))=
       (Nat.choose (p+q+1) p:ℚ)*(q+1:ℚ):=by
       rw[e,f]
       have:=Nat.add_one_mul_choose_eq (p+q) q
       have hq:((p+q+1:ℕ):ℚ)*(Nat.choose (p+q) q:ℚ)=
        (Nat.choose (p+q+1) (q+1):ℚ)*((q+1:ℕ):ℚ):=by exact_mod_cast this
       push_cast at hq;linarith
      have g:(q:ℚ)≤ max (p:ℚ) q:=le_max_right _ _
      rw[show p+q+0+1=p+q+1 by omega];nlinarith [c,g,a]
  · have k:1≤ s:=by omega
    have l:(0:ℚ)< p+q+i+j:=by exact_mod_cast (by omega:0< p+q+i+j)
    have m:1≤ i→
     ((i:ℚ) / (i+j:ℚ))*z18 p q i j=
     ((p+i:ℚ) / (p+q+i+j:ℚ))*z18 p q (i - 1) j:=fun hi=>by
     have h1:(i:ℚ)*Nat.choose (i+j) i=(i+j:ℚ)*Nat.choose (i+j - 1) (i - 1):=by
      have:=Nat.add_one_mul_choose_eq (i+j - 1) (i - 1)
      rw[show i+j - 1+1=i+j by omega,show i - 1+1=i by omega] at this;have hq:((i+j:ℕ):ℚ)*(Nat.choose (i+j - 1) (i - 1):ℚ)=
       (Nat.choose (i+j) i:ℚ)*(i:ℚ):=by exact_mod_cast this
      push_cast at hq;linarith
     have h2:(p+i:ℚ)*Nat.choose (p+q+i+j) (p+i)=
      (p+q+i+j:ℚ)*Nat.choose (p+q+i+j - 1) (p+i - 1):=by
      have:=Nat.add_one_mul_choose_eq (p+q+i+j - 1) (p+i - 1)
      rw[show p+q+i+j - 1+1=p+q+i+j by omega,show p+i - 1+1=p+i by omega] at this;have hq:((p+q+i+j:ℕ):ℚ)*(Nat.choose (p+q+i+j - 1) (p+i - 1):ℚ)=
       (Nat.choose (p+q+i+j) (p+i):ℚ)*((p+i:ℕ):ℚ):=by exact_mod_cast this
      push_cast at hq;linarith
     have n:(i - 1)+j=i+j - 1:=by omega
     have o:p+q+(i - 1)+j=p+q+i+j - 1:=by omega
     have r:p+(i - 1)=p+i - 1:=by omega
     have t:(0:ℚ)< Nat.choose (p+q+i+j) (p+i):=by exact_mod_cast Nat.choose_pos (by omega)
     have u:(0:ℚ)< Nat.choose (p+q+i+j - 1) (p+i - 1):=by exact_mod_cast Nat.choose_pos (by omega)
     have v:(0:ℚ)< i+j:=by exact_mod_cast (by omega:0< i+j)
     dsimp[z18];rw[n,o,r];field_simp[t.ne',u.ne',v.ne',l.ne']
     calc (i:ℚ)*(Nat.choose (p+q) p:ℚ)*(Nat.choose (i+j) i:ℚ)*(p+q+i+j:ℚ)*
           (Nat.choose (p+q+i+j - 1) (p+i - 1):ℚ)
         =(Nat.choose (p+q) p:ℚ)*((i:ℚ)*(Nat.choose (i+j) i:ℚ))*
           ((p+q+i+j:ℚ)*(Nat.choose (p+q+i+j - 1) (p+i - 1):ℚ)):=by ring
       _ = (Nat.choose (p+q) p:ℚ)*((i+j:ℚ)*(Nat.choose (i+j - 1) (i - 1):ℚ))*
           ((p+i:ℚ)*(Nat.choose (p+q+i+j) (p+i):ℚ)):=by rw[h1,h2]
       _ = (p+i:ℚ)*(Nat.choose (p+q) p:ℚ)*(Nat.choose (i+j - 1) (i - 1):ℚ)*
           (i+j:ℚ)*(Nat.choose (p+q+i+j) (p+i):ℚ):=by ring
       _ = (i+j:ℚ)*(Nat.choose (p+q) p:ℚ)*(Nat.choose (p+q+i+j) (p+i):ℚ)*
           (p+i:ℚ)*(Nat.choose (i+j - 1) (i - 1):ℚ):=by ring
    have w:1≤ j→
     ((j:ℚ) / (i+j:ℚ))*z18 p q i j=
     ((q+j:ℚ) / (p+q+i+j:ℚ))*z18 p q i (j - 1):=fun hj=>by
     have h1:(j:ℚ)*Nat.choose (i+j) i=(i+j:ℚ)*Nat.choose (i+j - 1) i:=by
      have x:Nat.choose (i+j) i=Nat.choose (i+j) j:=Nat.choose_symm_of_eq_add rfl;have y:Nat.choose (i+j - 1) i=Nat.choose (i+j - 1) (j - 1):=
       Nat.choose_symm_of_eq_add (by omega)
      rw[x,y]
      have:=Nat.add_one_mul_choose_eq (i+j - 1) (j - 1)
      rw[show i+j - 1+1=i+j by omega,show j - 1+1=j by omega] at this;have hq:((i+j:ℕ):ℚ)*(Nat.choose (i+j - 1) (j - 1):ℚ)=
       (Nat.choose (i+j) j:ℚ)*(j:ℚ):=by exact_mod_cast this
      push_cast at hq;linarith
     have h2:(q+j:ℚ)*Nat.choose (p+q+i+j) (p+i)=
      (p+q+i+j:ℚ)*Nat.choose (p+q+i+j - 1) (p+i):=by
      have z:Nat.choose (p+q+i+j) (p+i)=Nat.choose (p+q+i+j) (q+j):=
       Nat.choose_symm_of_eq_add (by omega)
      have ha:Nat.choose (p+q+i+j - 1) (p+i)=Nat.choose (p+q+i+j - 1) (q+j - 1):=
       Nat.choose_symm_of_eq_add (by omega)
      rw[z,ha]
      have:=Nat.add_one_mul_choose_eq (p+q+i+j - 1) (q+j - 1)
      rw[show p+q+i+j - 1+1=p+q+i+j by omega,show q+j - 1+1=q+j by omega] at this;have hq:((p+q+i+j:ℕ):ℚ)*(Nat.choose (p+q+i+j - 1) (q+j - 1):ℚ)=
       (Nat.choose (p+q+i+j) (q+j):ℚ)*((q+j:ℕ):ℚ):=by exact_mod_cast this
      push_cast at hq;linarith
     have n:i+(j - 1)=i+j - 1:=by omega
     have o:p+q+i+(j - 1)=p+q+i+j - 1:=by omega
     have t:(0:ℚ)< Nat.choose (p+q+i+j) (p+i):=by exact_mod_cast Nat.choose_pos (by omega)
     have u:(0:ℚ)< Nat.choose (p+q+i+j - 1) (p+i):=by exact_mod_cast Nat.choose_pos (by omega)
     have v:(0:ℚ)< i+j:=by exact_mod_cast (by omega:0< i+j)
     dsimp[z18];rw[n,o];field_simp[t.ne',u.ne',v.ne',l.ne']
     calc (j:ℚ)*(Nat.choose (p+q) p:ℚ)*(Nat.choose (i+j) i:ℚ)*(p+q+i+j:ℚ)*
           (Nat.choose (p+q+i+j - 1) (p+i):ℚ)
         =(Nat.choose (p+q) p:ℚ)*((j:ℚ)*(Nat.choose (i+j) i:ℚ))*
           ((p+q+i+j:ℚ)*(Nat.choose (p+q+i+j - 1) (p+i):ℚ)):=by ring
       _ = (Nat.choose (p+q) p:ℚ)*((i+j:ℚ)*(Nat.choose (i+j - 1) i:ℚ))*
           ((q+j:ℚ)*(Nat.choose (p+q+i+j) (p+i):ℚ)):=by rw[h1,h2]
       _ = (q+j:ℚ)*(Nat.choose (p+q) p:ℚ)*(Nat.choose (i+j - 1) i:ℚ)*
           (i+j:ℚ)*(Nat.choose (p+q+i+j) (p+i):ℚ):=by ring
       _ = (i+j:ℚ)*(Nat.choose (p+q) p:ℚ)*(Nat.choose (p+q+i+j) (p+i):ℚ)*
           (q+j:ℚ)*(Nat.choose (i+j - 1) i:ℚ):=by ring
    have v:(0:ℚ)< i+j:=by exact_mod_cast (by omega:0< i+j)
    have hb:((i:ℚ) / (i+j:ℚ))+((j:ℚ) / (i+j:ℚ))=1:=by field_simp[v.ne']
    have hti:((i:ℚ) / (i+j:ℚ))*z18 p q i j≤
     ((p+i:ℚ) / (p+q+i+j:ℚ))*((1+(max p q:ℚ)) / (1+(p+q:ℚ))):=by
     by_cases hi:1≤ i
     · rw[m hi];exact mul_le_mul_of_nonneg_left (ih (i - 1) j (by omega) k) (by positivity)
     · have hi0:i=0:=by omega
       subst hi0;simp only[Nat.cast_zero,zero_div,zero_mul];positivity
    have htj:((j:ℚ) / (i+j:ℚ))*z18 p q i j≤
     ((q+j:ℚ) / (p+q+i+j:ℚ))*((1+(max p q:ℚ)) / (1+(p+q:ℚ))):=by
     by_cases hj:1≤ j
     · rw[w hj];exact mul_le_mul_of_nonneg_left (ih i (j - 1) (by omega) k) (by positivity)
     · have hj0:j=0:=by omega
       subst hj0;simp only[Nat.cast_zero,zero_div,zero_mul];positivity
    have he:((p+i:ℚ) / (p+q+i+j:ℚ))+((q+j:ℚ) / (p+q+i+j:ℚ))=1:=by
     field_simp[l.ne'];ring
    calc z18 p q i j=(((i:ℚ) / (i+j:ℚ))+((j:ℚ) / (i+j:ℚ)))*z18 p q i j:=by rw[hb,one_mul]
      _≤(((p+i:ℚ) / (p+q+i+j:ℚ))+((q+j:ℚ) / (p+q+i+j:ℚ)))*
          ((1+(max p q:ℚ)) / (1+(p+q:ℚ))):=by linarith
      _ = (1+(max p q:ℚ)) / (1+(p+q:ℚ)):=by rw[he,one_mul]
lemma z1a {p q:ℕ} (hp:p≤3) (hq:q≤3) (hpos:0< p+q) :
 z18 3 3 p q*(1+(p*q:ℚ) / (2*(3+p:ℚ)*(3+q:ℚ)))≤33 / 56:=by
 interval_cases p <;> interval_cases q <;> first | omega | (norm_num [z18,Nat.choose])
lemma z1b {p q:ℕ} (hp:p≤3) (hq:q≤3) (hpos:0< p+q) :
 z18 4 4 p q*(1+(p*q:ℚ) / (2*(4+p:ℚ)*(4+q:ℚ)))≤17 / 30:=by
 interval_cases p <;> interval_cases q <;> first | omega | (norm_num [z18,Nat.choose])
lemma z1c (k:ℕ) {p q:ℕ} (hpos:0< p+q) :
 z18 k k p q≤(k+1:ℚ) / (2*k+1:ℚ):=by
 have:=z19 k k (p+q) p q rfl hpos
 have a:(max k k:ℚ)=k:=by simp
 rw[a] at this
 exact this.trans_eq (by ring)
def z1d {α:Type*} [DecidableEq α] {E:Finset α} (π:E ≃ Fin #E) (r:SRow α):Prop:=
 ∀ x∈r.1,∀ y∈r.2,∀ (hx:x∈E) (hy:y∈E),(π ⟨x,hx⟩).val<(π ⟨y,hy⟩).val
def z1e {α:Type*} [DecidableEq α] {E:Finset α} (π:E ≃ Fin #E) (r:SRow α)
 (s t:α):Prop:=
 ∃ (_hs:s∈r.1) (_ht:t∈r.2) (hsE:s∈E) (htE:t∈E),
  (π ⟨t,htE⟩).val<(π ⟨s,hsE⟩).val∧
  (∀ x∈r.1.erase s,∀ (hxE:x∈E),(π ⟨x,hxE⟩).val<(π ⟨t,htE⟩).val)∧
  (∀ y∈r.2.erase t,∀ (hyE:y∈E),(π ⟨s,hsE⟩).val<(π ⟨y,hyE⟩).val)
lemma z1f {α:Type*} [DecidableEq α] (E U:Finset α) (hUE:U⊆E)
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
lemma z20 {α:Type*} [DecidableEq α] (E U:Finset α) (hUE:U⊆E) (σ:U ≃ Fin #U) :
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
         have hc:=(mem_powersetCard.mp hS).2;dsimp[fiber];rw[dif_pos hc];exact z1f E U hUE S hc σ
   _ = slots.card*(#E - #U).factorial:=by simp
   _ = Nat.choose #E #U*(#E - #U).factorial:=by
         simp[slots,card_powersetCard,Fintype.card_fin]
lemma z21 {α:Type*} [DecidableEq α] (P Q:Finset α) (hd:Disjoint P Q) :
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
lemma z22 {α:Type*} [DecidableEq α] (E:Finset α) (r:SRow α)
 (h1:r.1⊆E) (h2:r.2⊆E) (hd:Disjoint r.1 r.2) :
 ((Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r).card:ℚ)=
 (#E).factorial*z6 r:=by
 classical
 let U:=r.1∪r.2
 have c:U⊆E:=union_subset h1 h2;have d:#U=#r.1+#r.2:=card_union_of_disjoint hd
 let goodOrders:Finset (U ≃ Fin #U):=Finset.univ.filter fun σ=>
  ∀ x∈r.1,∀ y∈r.2,∀ (hx:x∈U) (hy:y∈U),(σ ⟨x,hx⟩).val<(σ ⟨y,hy⟩).val
 have e:(Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r)=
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
            congr 1;exact (sum_congr rfl fun σ _ => z20 E U c σ).trans (by simp)
    _ = ((#r.1).factorial*(#r.2).factorial*Nat.choose (#r.1+#r.2) #r.1)*
          (Nat.choose #E #U*(#E - #U).factorial):=by
            rw[z21 r.1 r.2 hd];ring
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
lemma card_img {α:Type*} [DecidableEq α] (E:Finset α) (r:SRow α)
 (h1:r.1⊆E) (h2:r.2⊆E) (hd:Disjoint r.1 r.2)
 (hp:r.1.Nonempty) (hq:r.2.Nonempty) :
 ((Finset.univ.filter fun π:E ≃ Fin #E=>∃ s t,z1e π r s t).card:ℚ)=
 (#E).factorial*z6 r:=by
 classical
 rw[← z22 E r h1 h2 hd];refine congrArg (Nat.cast:ℕ→ℚ) ?_
 have a:∀ π:E ≃ Fin #E,∃ s∈r.1,∀ x (hx:x∈r.1),∀ (hs:s∈r.1),(π ⟨x,h1 hx⟩).val≤(π ⟨s,h1 hs⟩).val:=fun π=>by
  let S:Finset (Fin #E):=r.1.attach.image fun x=>π ⟨x.1,h1 x.2⟩
  have b:S.Nonempty:=hp.attach.image _;have hm:=Finset.max'_mem S b;rcases mem_image.mp hm with ⟨s,_,hs⟩
  exact ⟨s.1,s.2,fun x hx _ => by
   have:=Finset.le_max' S (π ⟨x,h1 hx⟩) (mem_image.mpr ⟨⟨x,hx⟩,mem_attach _ _,rfl⟩)
   exact hs ▸ this⟩
 have c:∀ π:E ≃ Fin #E,∃ t∈r.2,∀ y (hy:y∈r.2),∀ (ht:t∈r.2),(π ⟨t,h2 ht⟩).val≤(π ⟨y,h2 hy⟩).val:=fun π=>by
  let S:Finset (Fin #E):=r.2.attach.image fun y=>π ⟨y.1,h2 y.2⟩
  have b:S.Nonempty:=hq.attach.image _;have hm:=Finset.min'_mem S b;rcases mem_image.mp hm with ⟨t,_,ht⟩
  exact ⟨t.1,t.2,fun y hy _ => by
   have:=Finset.min'_le S (π ⟨y,h2 hy⟩) (mem_image.mpr ⟨⟨y,hy⟩,mem_attach _ _,rfl⟩)
   exact ht ▸ this⟩
 let swapOf:(E ≃ Fin #E)→(E ≃ Fin #E):=fun π=>
  let s:=(a π).choose
  let t:=(c π).choose
  π.trans (Equiv.swap (π ⟨s,h1 (a π).choose_spec.1⟩) (π ⟨t,h2 (c π).choose_spec.1⟩))
 have d:∀ σ s t,z1e σ r s t→
  s=(a σ).choose∧t=(c σ).choose:=by
  rintro σ s t ⟨hs,ht,hsE,htE,hts,hP,hQ⟩
  have e:s=(a σ).choose:=by
   have ⟨hc,hle⟩:=(a σ).choose_spec
   by_contra hne
   have f:=hle s hs hc;have g:=hP (a σ).choose (mem_erase.mpr ⟨Ne.symm hne,hc⟩) (h1 hc);omega
  have j:t=(c σ).choose:=by
   have ⟨hc,hle⟩:=(c σ).choose_spec
   by_contra hne
   have f:=hle t ht hc;have g:=hQ (c σ).choose (mem_erase.mpr ⟨Ne.symm hne,hc⟩) (h2 hc);omega
  exact ⟨e,j⟩
 symm
 refine Finset.card_nbij' swapOf swapOf ?_ ?_ ?_ ?_
 · intro π hπ;have k:=(mem_filter.mp hπ).2
   set s:=(a π).choose;have ⟨hs,e⟩:=(a π).choose_spec
   set t:=(c π).choose;have ⟨ht,j⟩:=(c π).choose_spec
   have l:s≠ t:=fun h=>by
    have m:t∈r.1:=h ▸ hs;exact disjoint_left.mp hd m ht
   have hne_p:π ⟨s,h1 hs⟩≠π ⟨t,h2 ht⟩:=fun h=>l (congrArg (fun z:E=>z.1) (π.injective h));refine mem_filter.mpr ⟨mem_univ _,s,t,hs,ht,h1 hs,h2 ht,?_,?_,?_⟩
   · dsimp[swapOf];change (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨t,h2 ht⟩)).val <
      (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨s,h1 hs⟩)).val
     rw[Equiv.swap_apply_right,Equiv.swap_apply_left];exact k s hs t ht (h1 hs) (h2 ht)
   · intro x hx hxE;have n:=(mem_erase.mp hx).1;have o:=(mem_erase.mp hx).2;have p:x≠ t:=fun h=>disjoint_left.mp hd o (h ▸ ht);have q:π ⟨x,hxE⟩≠π ⟨s,h1 hs⟩:=fun h=>n (congrArg Subtype.val (π.injective h));have u:π ⟨x,hxE⟩≠π ⟨t,h2 ht⟩:=fun h=>p (congrArg Subtype.val (π.injective h));dsimp[swapOf];change (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨x,hxE⟩)).val <
      (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨t,h2 ht⟩)).val
     rw[Equiv.swap_apply_of_ne_of_ne q u,Equiv.swap_apply_right];exact lt_of_le_of_ne (e x o hs) (fun h=>q (Fin.ext h))
   · intro y hy hyE;have v:=(mem_erase.mp hy).1;have w:=(mem_erase.mp hy).2;have ha:y≠ s:=fun h=>disjoint_right.mp hd w (h ▸ hs);have q:π ⟨y,hyE⟩≠π ⟨s,h1 hs⟩:=fun h=>ha (congrArg Subtype.val (π.injective h));have u:π ⟨y,hyE⟩≠π ⟨t,h2 ht⟩:=fun h=>v (congrArg Subtype.val (π.injective h));dsimp[swapOf];change (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨s,h1 hs⟩)).val <
      (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨y,hyE⟩)).val
     rw[Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne q u];exact lt_of_le_of_ne (j y w ht) (fun h=>u (Fin.ext h.symm))
 · intro σ hσ
   rcases (mem_filter.mp hσ).2 with ⟨s,t,hj⟩;have ⟨e,j⟩:=d σ s t hj;rcases hj with ⟨hs,ht,hsE,htE,hts,hP,hQ⟩;refine mem_filter.mpr ⟨mem_univ _,fun x hx y hy hxE hyE=>?_⟩;have es:(⟨(a σ).choose,h1 (a σ).choose_spec.1⟩:E)=⟨s,hsE⟩:=Subtype.ext e.symm;have et:(⟨(c σ).choose,h2 (c σ).choose_spec.1⟩:E)=⟨t,htE⟩:=Subtype.ext j.symm;change (Equiv.swap (σ ⟨(a σ).choose,h1 (a σ).choose_spec.1⟩) (σ ⟨(c σ).choose,h2 (c σ).choose_spec.1⟩) (σ ⟨x,hxE⟩)).val <
    (Equiv.swap (σ ⟨(a σ).choose,h1 (a σ).choose_spec.1⟩) (σ ⟨(c σ).choose,h2 (c σ).choose_spec.1⟩) (σ ⟨y,hyE⟩)).val
   rw[es,et];by_cases n:x=s
   · by_cases v:y=t
     · have hb:(⟨x,hxE⟩:E)=⟨s,hsE⟩:=Subtype.ext n;have he:(⟨y,hyE⟩:E)=⟨t,htE⟩:=Subtype.ext v;rw[hb,he,Equiv.swap_apply_left,Equiv.swap_apply_right];exact hts
     · have ha:y≠ s:=fun h=>disjoint_right.mp hd hy (h ▸ hs);have hb:(⟨x,hxE⟩:E)=⟨s,hsE⟩:=Subtype.ext n;have q:σ ⟨y,hyE⟩≠σ ⟨s,hsE⟩:=fun h=>ha (congrArg (fun z:E=>z.1) (σ.injective h));have u:σ ⟨y,hyE⟩≠σ ⟨t,htE⟩:=fun h=>v (congrArg (fun z:E=>z.1) (σ.injective h));rw[hb,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne q u];exact lt_trans hts (hQ y (mem_erase.mpr ⟨v,hy⟩) hyE)
   · have p:x≠ t:=fun h=>disjoint_left.mp hd hx (h ▸ ht)
     have hf:σ ⟨x,hxE⟩≠σ ⟨s,hsE⟩:=fun h=>n (congrArg (fun z:E=>z.1) (σ.injective h));have hg:σ ⟨x,hxE⟩≠σ ⟨t,htE⟩:=fun h=>p (congrArg (fun z:E=>z.1) (σ.injective h));by_cases v:y=t
     · have he:(⟨y,hyE⟩:E)=⟨t,htE⟩:=Subtype.ext v;rw[he,Equiv.swap_apply_of_ne_of_ne hf hg,Equiv.swap_apply_right];exact lt_trans (hP x (mem_erase.mpr ⟨n,hx⟩) hxE) hts
     · have ha:y≠ s:=fun h=>disjoint_right.mp hd hy (h ▸ hs);have hh:σ ⟨y,hyE⟩≠σ ⟨s,hsE⟩:=fun h=>ha (congrArg (fun z:E=>z.1) (σ.injective h));have hi:σ ⟨y,hyE⟩≠σ ⟨t,htE⟩:=fun h=>v (congrArg (fun z:E=>z.1) (σ.injective h));rw[Equiv.swap_apply_of_ne_of_ne hf hg,Equiv.swap_apply_of_ne_of_ne hh hi];exact lt_trans (lt_trans (hP x (mem_erase.mpr ⟨n,hx⟩) hxE) hts)
        (hQ y (mem_erase.mpr ⟨v,hy⟩) hyE)
 · intro π hπ;have k:=(mem_filter.mp hπ).2
   set s:=(a π).choose;have ⟨hs,e⟩:=(a π).choose_spec
   set t:=(c π).choose;have ⟨ht,j⟩:=(c π).choose_spec
   let σ:=swapOf π
   have hj:z1e σ r s t:=by
    refine ⟨hs,ht,h1 hs,h2 ht,?_,?_,?_⟩
    · change (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨t,h2 ht⟩)).val <
       (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨s,h1 hs⟩)).val
      rw[Equiv.swap_apply_right,Equiv.swap_apply_left];exact k s hs t ht (h1 hs) (h2 ht)
    · intro x hx hxE;have n:=(mem_erase.mp hx).1;have o:=(mem_erase.mp hx).2;have p:x≠ t:=fun h=>disjoint_left.mp hd o (h ▸ ht);have q:π ⟨x,hxE⟩≠π ⟨s,h1 hs⟩:=fun h=>n (congrArg Subtype.val (π.injective h));have u:π ⟨x,hxE⟩≠π ⟨t,h2 ht⟩:=fun h=>p (congrArg Subtype.val (π.injective h));change (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨x,hxE⟩)).val <
       (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨t,h2 ht⟩)).val
      rw[Equiv.swap_apply_of_ne_of_ne q u,Equiv.swap_apply_right];exact lt_of_le_of_ne (e x o hs) (fun h=>q (Fin.ext h))
    · intro y hy hyE;have v:=(mem_erase.mp hy).1;have w:=(mem_erase.mp hy).2;have ha:y≠ s:=fun h=>disjoint_right.mp hd w (h ▸ hs);have q:π ⟨y,hyE⟩≠π ⟨s,h1 hs⟩:=fun h=>ha (congrArg Subtype.val (π.injective h));have u:π ⟨y,hyE⟩≠π ⟨t,h2 ht⟩:=fun h=>v (congrArg Subtype.val (π.injective h));change (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨s,h1 hs⟩)).val <
       (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨y,hyE⟩)).val
      rw[Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne q u];exact lt_of_le_of_ne (j y w ht) (fun h=>u (Fin.ext h.symm))
   have ⟨hsm',htm' ⟩:=d σ s t hj;ext x
   have hσs:σ ⟨s,h1 hs⟩=π ⟨t,h2 ht⟩:=by
    change Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨s,h1 hs⟩)=π ⟨t,h2 ht⟩;exact Equiv.swap_apply_left _ _
   have hσt:σ ⟨t,h2 ht⟩=π ⟨s,h1 hs⟩:=by
    change Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π ⟨t,h2 ht⟩)=π ⟨s,h1 hs⟩;exact Equiv.swap_apply_right _ _
   have hσ_eq:σ ⟨(a σ).choose,h1 (a σ).choose_spec.1⟩=π ⟨t,h2 ht⟩:=by
    have:(⟨(a σ).choose,h1 (a σ).choose_spec.1⟩:E)=⟨s,h1 hs⟩:=Subtype.ext hsm'.symm
    rw[this,hσs]
   have hσ_eq':σ ⟨(c σ).choose,h2 (c σ).choose_spec.1⟩=π ⟨s,h1 hs⟩:=by
    have:(⟨(c σ).choose,h2 (c σ).choose_spec.1⟩:E)=⟨t,h2 ht⟩:=Subtype.ext htm'.symm
    rw[this,hσt]
   change (Equiv.swap (σ ⟨(a σ).choose,h1 (a σ).choose_spec.1⟩) (σ ⟨(c σ).choose,h2 (c σ).choose_spec.1⟩) (σ x)).val=(π x).val;rw[hσ_eq,hσ_eq',Equiv.swap_comm];change (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩)
    (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π x))).val=(π x).val
   simp
 · intro σ hσ
   rcases (mem_filter.mp hσ).2 with ⟨s,t,hj⟩;have ⟨e,j⟩:=d σ s t hj;rcases hj with ⟨hs,ht,hsE,htE,hts,hP,hQ⟩
   let π:=swapOf σ
   have es:(⟨(a σ).choose,h1 (a σ).choose_spec.1⟩:E)=⟨s,hsE⟩:=Subtype.ext e.symm;have et:(⟨(c σ).choose,h2 (c σ).choose_spec.1⟩:E)=⟨t,htE⟩:=Subtype.ext j.symm
   have hπs:π ⟨s,hsE⟩=σ ⟨t,htE⟩:=by
    change Equiv.swap (σ ⟨(a σ).choose,h1 (a σ).choose_spec.1⟩) (σ ⟨(c σ).choose,h2 (c σ).choose_spec.1⟩) (σ ⟨s,hsE⟩)=σ ⟨t,htE⟩;rw[es,et];exact Equiv.swap_apply_left _ _
   have hπt:π ⟨t,htE⟩=σ ⟨s,hsE⟩:=by
    change Equiv.swap (σ ⟨(a σ).choose,h1 (a σ).choose_spec.1⟩) (σ ⟨(c σ).choose,h2 (c σ).choose_spec.1⟩) (σ ⟨t,htE⟩)=σ ⟨s,hsE⟩;rw[es,et];exact Equiv.swap_apply_right _ _
   have hms:(a π).choose=s:=by
    have ⟨hc,hle⟩:=(a π).choose_spec;by_contra hne;have hl:(a π).choose≠ t:=fun h=>disjoint_left.mp hd hc (h ▸ ht);have f:=hle s hs hc;rw[hπs] at f
    have g:π ⟨(a π).choose,h1 hc⟩=σ ⟨(a π).choose,h1 hc⟩:=by
     change Equiv.swap (σ ⟨(a σ).choose,h1 (a σ).choose_spec.1⟩) (σ ⟨(c σ).choose,h2 (c σ).choose_spec.1⟩) (σ ⟨(a π).choose,h1 hc⟩)=σ ⟨(a π).choose,h1 hc⟩;rw[es,et];exact Equiv.swap_apply_of_ne_of_ne (fun h=>hne (congrArg (fun z:E=>z.1) (σ.injective h)))
      (fun h=>hl (congrArg (fun z:E=>z.1) (σ.injective h)))
    rw[g] at f
    have:=hP _ (mem_erase.mpr ⟨hne,hc⟩) (h1 hc);omega
   have hmt:(c π).choose=t:=by
    have ⟨hc,hle⟩:=(c π).choose_spec;by_contra hne;have ho:(c π).choose≠ s:=fun h=>disjoint_right.mp hd hc (h ▸ hs);have f:=hle t ht hc;rw[hπt] at f
    have g:π ⟨(c π).choose,h2 hc⟩=σ ⟨(c π).choose,h2 hc⟩:=by
     change Equiv.swap (σ ⟨(a σ).choose,h1 (a σ).choose_spec.1⟩) (σ ⟨(c σ).choose,h2 (c σ).choose_spec.1⟩) (σ ⟨(c π).choose,h2 hc⟩)=σ ⟨(c π).choose,h2 hc⟩;rw[es,et];exact Equiv.swap_apply_of_ne_of_ne (fun h=>ho (congrArg (fun z:E=>z.1) (σ.injective h)))
      (fun h=>hne (congrArg (fun z:E=>z.1) (σ.injective h)))
    rw[g] at f
    have:=hQ _ (mem_erase.mpr ⟨hne,hc⟩) (h2 hc);omega
   ext x;have e1':(⟨(a π).choose,h1 (a π).choose_spec.1⟩:E)=⟨s,hsE⟩:=Subtype.ext hms;have e2':(⟨(c π).choose,h2 (c π).choose_spec.1⟩:E)=⟨t,htE⟩:=Subtype.ext hmt;change (Equiv.swap (π ⟨(a π).choose,h1 (a π).choose_spec.1⟩) (π ⟨(c π).choose,h2 (c π).choose_spec.1⟩) (π x)).val=(σ x).val;rw[e1',e2',hπs,hπt,Equiv.swap_comm];change (Equiv.swap (σ ⟨s,hsE⟩) (σ ⟨t,htE⟩)
    (Equiv.swap (σ ⟨(a σ).choose,h1 (a σ).choose_spec.1⟩) (σ ⟨(c σ).choose,h2 (c σ).choose_spec.1⟩) (σ x))).val=(σ x).val
   rw[es,et];simp
lemma z23 {α:Type*} [DecidableEq α] {E:Finset α}
 {π:E ≃ Fin #E} {r r':SRow α} {s t:α}
 (h1:r.1⊆E) (h2:r.2⊆E) (h1':r'.1⊆E) (h2':r'.2⊆E)
 (himg:z1e π r s t) (hsep:z1d π r')
 (hc1:(r'.1∩r.2).Nonempty) (hc2:(r.1∩r'.2).Nonempty) :
 r'.1∩r.2={t}∧r'.2∩r.1={s}:=by
 rcases himg with ⟨hs,ht,hsE,htE,hts,hP,hQ⟩
 have a:∀ y∈r'.1∩r.2,∀ x∈r.1∩r'.2,y=t∧x=s:=fun y hy x hx=>by
  have ⟨hy1',hy2⟩:=mem_inter.mp hy;have ⟨hx1,hx2' ⟩:=mem_inter.mp hx;have hlt:=hsep y hy1' x hx2' (h1' hy1') (h2' hx2');by_cases b:y=t
  · refine ⟨b,?_⟩
    by_contra c
    have:=hP x (mem_erase.mpr ⟨c,hx1⟩) (h1 hx1)
    subst b;omega
  · have hqy:=hQ y (mem_erase.mpr ⟨b,hy2⟩) (h2 hy2)
    by_cases c:x=s
    · subst c;omega
    · have:=hP x (mem_erase.mpr ⟨c,hx1⟩) (h1 hx1);omega
 rcases hc1 with ⟨y0,hy0⟩;rcases hc2 with ⟨x0,hx0⟩;have ⟨hy0t,hx0s⟩:=a y0 hy0 x0 hx0;subst hy0t;subst hx0s;refine ⟨Finset.eq_singleton_iff_unique_mem.mpr ⟨hy0,fun y hy=>(a y hy x0 hx0).1⟩,
  Finset.eq_singleton_iff_unique_mem.mpr ⟨by simpa[inter_comm] using hx0,
   fun x hx=>(a y0 hy0 x (by simpa[inter_comm] using hx)).2⟩⟩
lemma z24 {α:Type*} [DecidableEq α] (W U:Finset α) (hUW:U⊆W) (σ:U ≃ Fin #U) :
 ((Finset.univ.filter fun τ:W ≃ Fin #W=>
  ∀ u v:U,(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ u).val<(σ v).val).card:ℚ)*
 (#U).factorial=(#W).factorial:=by
 have h1:=z20 W U hUW σ;have h2:=Nat.choose_mul_factorial_mul_factorial (card_le_card hUW)
 exact_mod_cast (by rw[h1];linarith :
  (Finset.univ.filter fun τ:W ≃ Fin #W=>
   ∀ u v:U,(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ u).val<(σ v).val).card*
  (#U).factorial=(#W).factorial)
lemma z25 {α:Type*} [DecidableEq α] (W U:Finset α) (hUW:U⊆W)
 (σ:U ≃ Fin #U) (hWpos:0<#W) :
 ((Finset.univ.filter fun τ:W ≃ Fin #W=>
  (∀ u v:U,(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ u).val<(σ v).val)∧
  ∃ x,∃ (p:x∈W),x∉U∧(τ ⟨x,p⟩).val=#W - 1).card:ℚ)*(#U).factorial=
 (#W - #U:ℕ)*(#W - 1).factorial:=by
 classical
 let S:Finset (W ≃ Fin #W):=Finset.univ.filter fun τ=>
  (∀ u v:U,(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ u).val<(σ v).val)∧
  ∃ x:W,x.1∉U∧(τ x).val=#W - 1
 have c:(Finset.univ.filter fun τ:W ≃ Fin #W=>
  (∀ u v:U,(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ u).val<(σ v).val)∧
  ∃ x,∃ (p:x∈W),x∉U∧(τ ⟨x,p⟩).val=#W - 1)=S:=by
  ext τ;simp only[S,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨ho,x,p,q,hv⟩;exact ⟨ho,⟨x,p⟩,q,hv⟩
  · rintro ⟨ho,⟨x,p⟩,q,hv⟩;exact ⟨ho,x,p,q,hv⟩
 rw[c]
 let fiber:α→ Finset (W ≃ Fin #W):=fun x=>
  if hx:x∈W\U then
   Finset.univ.filter fun τ:W ≃ Fin #W=>
    (∀ u v:U,(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ u).val<(σ v).val)∧
    (τ ⟨x,(mem_sdiff.mp hx).1⟩).val=#W - 1
  else ∅
 have d:S=(W\U).biUnion fiber:=by
  ext τ;simp only[S,mem_filter,mem_univ,true_and,mem_biUnion,fiber]
  constructor
  · rintro ⟨ho,⟨x,p⟩,q,hv⟩;have hx:x∈W\U:=mem_sdiff.mpr ⟨p,q⟩
    exact ⟨x,hx,by rw[dif_pos hx];exact mem_filter.mpr ⟨mem_univ _,ho,hv⟩⟩
  · rintro ⟨x,hx,hτ⟩;rw[dif_pos hx,mem_filter] at hτ;exact ⟨hτ.2.1,⟨x,(mem_sdiff.mp hx).1⟩,(mem_sdiff.mp hx).2,hτ.2.2⟩
 have g:((W\U:Finset α):Set α).PairwiseDisjoint fiber:=by
  intro x1 hx1 x2 hx2 w;refine disjoint_left.mpr fun τ h1 h2=>w ?_;have j:x1∈W\U:=hx1;have l:x2∈W\U:=hx2;dsimp[fiber] at h1 h2;rw[dif_pos j] at h1;rw[dif_pos l] at h2;have m:(τ ⟨x1,(mem_sdiff.mp j).1⟩).val=#W - 1:=(mem_filter.mp h1).2.2;have n:(τ ⟨x2,(mem_sdiff.mp l).1⟩).val=#W - 1:=(mem_filter.mp h2).2.2;exact congrArg (fun z:W=>z.1) (τ.injective (Fin.ext (m.trans n.symm)))
 have o:∀ x∈W\U,((fiber x).card:ℚ)*(#U).factorial=(#W - 1).factorial:=by
  intro x hx;have p:=(mem_sdiff.mp hx).1;have q:=(mem_sdiff.mp hx).2
  let W':=W.erase x
  have r:U⊆W':=fun u hu=>mem_erase.mpr ⟨fun h=>q (h ▸ hu),hUW hu⟩;have s:#W' =#W - 1:=card_erase_of_mem p;have t:(fiber x).card=(Finset.univ.filter fun τ':W' ≃ Fin #W' =>
   ∀ u v:U,(τ' ⟨u.1,r u.2⟩).val<(τ' ⟨v.1,r v.2⟩).val↔(σ u).val<(σ v).val).card:=by
   dsimp[fiber];rw[dif_pos hx];refine Finset.card_bij
    (fun τ hτ=>
     have hv:=(mem_filter.mp hτ).2.2
     let f:W' → Fin #W':=fun y=>⟨(τ ⟨y.1,Finset.mem_of_mem_erase y.2⟩).val,by
      have w:τ ⟨y.1,Finset.mem_of_mem_erase y.2⟩≠τ ⟨x,p⟩:=
       fun h=>(mem_erase.mp y.2).1 (congrArg Subtype.val (τ.injective h))
      have hlt:=(τ ⟨y.1,Finset.mem_of_mem_erase y.2⟩).isLt;have hne':(τ ⟨y.1,Finset.mem_of_mem_erase y.2⟩).val≠#W - 1:=
       fun h=>w (Fin.ext (h.trans hv.symm))
      omega⟩
     have hf:Function.Injective f:=fun a b hab=>by
      have hv:(τ ⟨a.1,Finset.mem_of_mem_erase a.2⟩).val=(τ ⟨b.1,Finset.mem_of_mem_erase b.2⟩).val:=by
       have:=congrArg Fin.val hab;exact this
      exact Subtype.ext (congrArg (fun z:W=>z.1) (τ.injective (Fin.ext hv)))
     Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simp⟩))
    (fun τ hτ=>by
     have ho:=(mem_filter.mp hτ).2.1;refine mem_filter.mpr ⟨mem_univ _,fun u v=>ho u v⟩)
    (fun τ1 h1 τ2 h2 heq=>by
     ext y;by_cases hc:y.1=x
     · have hye:y=⟨x,p⟩:=Subtype.ext hc;rw[hye,(mem_filter.mp h1).2.2,(mem_filter.mp h2).2.2]
     · have hy':y.1∈W':=mem_erase.mpr ⟨hc,y.2⟩;exact congrArg (fun (e:W' ≃ Fin #W')=>(e ⟨y.1,hy' ⟩).val) heq)
    (fun τ' hτ' =>by
     let τ:W ≃ Fin #W:=
      {toFun:=fun y=>if hc:y.1=x then ⟨#W - 1,by omega⟩
       else ⟨(τ' ⟨y.1,mem_erase.mpr ⟨hc,y.2⟩⟩).val,by
        have:=(τ' ⟨y.1,mem_erase.mpr ⟨hc,y.2⟩⟩).isLt;omega⟩
       invFun:=fun k=>if hk:k.val=#W - 1 then ⟨x,p⟩
        else ⟨(τ'.symm ⟨k.val,by have:=k.isLt;omega⟩).1,
         Finset.mem_of_mem_erase (τ'.symm ⟨k.val,by have:=k.isLt;omega⟩).2⟩
       left_inv:=fun y=>by
        by_cases hc:y.1=x
        · simp only[dif_pos hc,↓reduceDIte];exact Subtype.ext hc.symm
        · have w:(τ' ⟨y.1,mem_erase.mpr ⟨hc,y.2⟩⟩).val≠#W - 1:=by
           have:=(τ' ⟨y.1,mem_erase.mpr ⟨hc,y.2⟩⟩).isLt;omega
          simp only[dif_neg hc,dif_neg w];ext;simp
       right_inv:=fun k=>by
        by_cases hk:k.val=#W - 1
        · simp only[dif_pos hk,↓reduceDIte];ext;exact hk.symm
        · have w:(τ'.symm ⟨k.val,by have:=k.isLt;omega⟩).1≠ x:=
           (mem_erase.mp (τ'.symm ⟨k.val,by have:=k.isLt;omega⟩).2).1
          simp only[dif_neg hk,dif_neg w];ext;simp}
     refine ⟨τ,mem_filter.mpr ⟨mem_univ _,fun u v=>?_,by simp[τ]⟩,?_⟩
     · have hu:u.1≠ x:=fun h=>q (h ▸ u.2)
       have hv:v.1≠ x:=fun h=>q (h ▸ v.2);change (if hc:u.1=x then ⟨#W - 1,_⟩ else ⟨(τ' ⟨u.1,_⟩).val,_⟩:Fin #W).val <
        (if hc:v.1=x then ⟨#W - 1,_⟩ else ⟨(τ' ⟨v.1,_⟩).val,_⟩:Fin #W).val↔_
       simp only[dif_neg hu,dif_neg hv];exact (mem_filter.mp hτ').2 u v
     · ext y;have hc:=(mem_erase.mp y.2).1;simp[τ,hc])
  rw[t,← s];exact z24 W' U r σ
 rw[d,card_biUnion g,Nat.cast_sum,sum_mul]
 calc ∑ x∈W\U,((fiber x).card:ℚ)*(#U).factorial
     = ∑ _x∈W\U,((#W - 1).factorial:ℚ):=sum_congr rfl o
   _ = (#(W\U):ℚ)*(#W - 1).factorial:=by simp
   _ = (#W - #U:ℕ)*(#W - 1).factorial:=by rw[Finset.card_sdiff_of_subset hUW]
lemma z26 {α:Type*} [DecidableEq α] (W U:Finset α) (hUW:U⊆W)
 (σ:U ≃ Fin #U) (hWpos:0<#W) :
 ((Finset.univ.filter fun τ:W ≃ Fin #W=>
  (∀ u v:U,(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ u).val<(σ v).val)∧
  ∃ x,∃ (hxW:x∈W),x∉U∧(τ ⟨x,hxW⟩).val=0).card:ℚ)*(#U).factorial=
 (#W - #U:ℕ)*(#W - 1).factorial:=by
 classical
 let revU:Fin #U ≃ Fin #U:=
  {toFun:=fun k=>⟨#U - 1 - k.val,by have:=k.isLt;omega⟩
   invFun:=fun k=>⟨#U - 1 - k.val,by have:=k.isLt;omega⟩
   left_inv:=fun k=>Fin.ext (by dsimp;have:=k.isLt;omega)
   right_inv:=fun k=>Fin.ext (by dsimp;have:=k.isLt;omega)}
 let revW:Fin #W ≃ Fin #W:=
  {toFun:=fun k=>⟨#W - 1 - k.val,by have:=k.isLt;omega⟩
   invFun:=fun k=>⟨#W - 1 - k.val,by have:=k.isLt;omega⟩
   left_inv:=fun k=>Fin.ext (by dsimp;have:=k.isLt;omega)
   right_inv:=fun k=>Fin.ext (by dsimp;have:=k.isLt;omega)}
 rw[← z25 W U hUW (σ.trans revU) hWpos];congr 2;refine Finset.card_nbij' (fun τ=>τ.trans revW) (fun τ=>τ.trans revW) ?_ ?_ ?_ ?_
 · intro τ hτ;rcases (mem_filter.mp hτ).2 with ⟨ho,x,hxW,hxU,h0⟩;refine mem_filter.mpr ⟨mem_univ _,fun u v=>?_,x,hxW,hxU,?_⟩
   · simp only[Equiv.trans_apply,revW,revU,Equiv.coe_fn_mk];have hu:=(τ ⟨u.1,hUW u.2⟩).isLt;have hv:=(τ ⟨v.1,hUW v.2⟩).isLt;have a:=(σ u).isLt;have b:=(σ v).isLt
     have:=ho v u;omega
   · simp only[Equiv.trans_apply,revW,Equiv.coe_fn_mk,h0];omega
 · intro τ hτ;rcases (mem_filter.mp hτ).2 with ⟨ho,x,hxW,hxU,hmax⟩;refine mem_filter.mpr ⟨mem_univ _,fun u v=>?_,x,hxW,hxU,?_⟩
   · simp only[Equiv.trans_apply,revW,Equiv.coe_fn_mk];have hu:=(τ ⟨u.1,hUW u.2⟩).isLt;have hv:=(τ ⟨v.1,hUW v.2⟩).isLt;have a:=(σ u).isLt;have b:=(σ v).isLt
     have:=ho v u
     simp only[Equiv.trans_apply,revW,revU,Equiv.coe_fn_mk] at this;omega
   · simp only[Equiv.trans_apply,revW,Equiv.coe_fn_mk,hmax];omega
 · intro τ _;ext x;simp[revW];have:=(τ x).isLt;omega
 · intro τ _;ext x;simp[revW];have:=(τ x).isLt;omega
lemma z27 {α:Type*} [DecidableEq α] (E W U:Finset α)
 (hUW:U⊆W) (hWE:W⊆E) (σ:U ≃ Fin #U)
 (P:(W ≃ Fin #W)→ Prop) [DecidablePred P] :
 ((Finset.univ.filter fun π:E ≃ Fin #E=>
  (∀ u v:U,(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ u).val<(σ v).val)∧
  ∃ τ:W ≃ Fin #W,P τ∧
   ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val).card:ℚ)*
 (#W).factorial=
 (#E).factorial*
 ((Finset.univ.filter fun τ:W ≃ Fin #W=>
  (∀ u v:U,(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ u).val<(σ v).val)∧
  P τ).card:ℚ):=by
 classical
 let goodT:Finset (W ≃ Fin #W):=Finset.univ.filter fun τ=>
  (∀ u v:U,(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ u).val<(σ v).val)∧P τ
 let fiber:(W ≃ Fin #W)→ Finset (E ≃ Fin #E):=fun τ=>
  Finset.univ.filter fun π=>
   ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val
 have a:(Finset.univ.filter fun π:E ≃ Fin #E=>
  (∀ u v:U,(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ u).val<(σ v).val)∧
  ∃ τ:W ≃ Fin #W,P τ∧
   ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val)=
  goodT.biUnion fiber:=by
  ext π;simp only[mem_filter,mem_univ,true_and,mem_biUnion,goodT,fiber]
  constructor
  · rintro ⟨hU,τ,hPτ,hW⟩;exact ⟨τ,⟨fun u v=>(hW ⟨u.1,hUW u.2⟩ ⟨v.1,hUW v.2⟩).symm.trans (hU u v),hPτ⟩,hW⟩
  · rintro ⟨τ,⟨hU,hPτ⟩,hW⟩;exact ⟨fun u v=>(hW ⟨u.1,hUW u.2⟩ ⟨v.1,hUW v.2⟩).trans (hU u v),τ,hPτ,hW⟩
 have b:(goodT:Set (W ≃ Fin #W)).PairwiseDisjoint fiber:=by
  intro τ1 _ τ2 _ hne;refine disjoint_left.mpr fun π h1 h2=>hne ?_;have c:=(mem_filter.mp h1).2;have d:=(mem_filter.mp h2).2
  have e:StrictMono (fun k=>τ1 (τ2.symm k)):=fun k1 k2 hlt=>by
   have:=(c (τ2.symm k1) (τ2.symm k2)).symm.trans (d (τ2.symm k1) (τ2.symm k2))
   exact this.mpr (by simpa using hlt)
  have f:∀ k,τ1 (τ2.symm k)=k:=z17 _ e;ext w
  have:=f (τ2 w);simp only[Equiv.symm_apply_apply] at this
  exact (congrArg Fin.val this)
 rw[a,card_biUnion b,Nat.cast_sum,sum_mul]
 calc ∑ τ∈goodT,((fiber τ).card:ℚ)*(#W).factorial
     = ∑ _τ∈goodT,((#E).factorial:ℚ):=sum_congr rfl fun τ _ => z24 E W hWE τ
   _ = (#E).factorial*(goodT.card:ℚ):=by simp[mul_comm]
lemma z28 {α:Type*} [DecidableEq α]
 (UL UR SP SQ:Finset α)
 (hdU:Disjoint UL UR) (hdS:Disjoint SP SQ)
 (hdLS:Disjoint UL SP) (hdRS:Disjoint UR SQ)
 (hdLS':Disjoint UL SQ) (hdRS':Disjoint UR SP)
 (σ:(UL∪UR:Finset α) ≃ Fin #(UL∪UR))
 (hσ_sep:∀ x∈UL,∀ y∈UR,∀ (hx:x∈UL∪UR) (hy:y∈UL∪UR),
  (σ ⟨x,hx⟩).val<(σ ⟨y,hy⟩).val)
 (nested:Bool)
 (hSP_pos:nested=true→0<#SP)
 (hSQ_pos:nested=true→0<#SQ) :
 let U:=UL∪UR
 let WL:=UL∪SP
 let WR:=UR∪SQ
 let W:=WL∪WR
 ((Finset.univ.filter fun τ:W ≃ Fin #W=>
  (∀ u v:U,(τ ⟨u.1,by
   rcases mem_union.mp u.2 with h | h
   · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
   · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)⟩).val <
   (τ ⟨v.1,by
    rcases mem_union.mp v.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)⟩).val↔
   (σ u).val<(σ v).val)∧
  (∀ x∈WL,∀ y∈WR,∀ (hx:x∈W) (hy:y∈W),(τ ⟨x,hx⟩).val<(τ ⟨y,hy⟩).val)∧
  (nested=true→
   (∃ x∈SP,∀ (hx:x∈W),(τ ⟨x,hx⟩).val=#WL - 1)∧
   (∃ y∈SQ,∀ (hy:y∈W),(τ ⟨y,hy⟩).val=#WL))).card:ℚ)*
 ((#UL).factorial*(#UR).factorial)=
 if nested=true then
  (#SP:ℚ)*(#SQ:ℚ)*(#WL - 1).factorial*(#WR - 1).factorial
 else
  (#WL).factorial*(#WR).factorial:=by
 classical
 intro U WL WR W
 have c:Disjoint WL WR:=by
  rw[Finset.disjoint_union_left];exact ⟨Finset.disjoint_union_right.mpr ⟨hdU,hdLS' ⟩,
   Finset.disjoint_union_right.mpr ⟨hdRS'.symm,hdS⟩⟩
 have hWc:#W=#WL+#WR:=card_union_of_disjoint c;have d:#U=#UL+#UR:=card_union_of_disjoint hdU
 have f:U⊆W:=fun u hu=>by
  rcases mem_union.mp hu with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
 have g:∀ x:UL,(σ ⟨x.1,Finset.mem_union_left _ x.2⟩).val<#UL:=fun x=>by
  have j:Disjoint
   (Finset.univ.filter fun k:Fin #U=>k.val≤(σ ⟨x.1,Finset.mem_union_left _ x.2⟩).val)
   (UR.attach.image fun y=>σ ⟨y.1,Finset.mem_union_right _ y.2⟩):=
   disjoint_left.mpr fun k hk1 hk2=>by
    rcases mem_image.mp hk2 with ⟨y,_,rfl⟩
    have:=(mem_filter.mp hk1).2
    have:=hσ_sep x.1 x.2 y.1 y.2 (Finset.mem_union_left _ x.2) (Finset.mem_union_right _ y.2)
    have:=(mem_filter.mp hk1).2
    omega
  have hc:=Finset.card_le_univ (
   (Finset.univ.filter fun k:Fin #U=>k.val≤(σ ⟨x.1,Finset.mem_union_left _ x.2⟩).val)∪
   (UR.attach.image fun y=>σ ⟨y.1,Finset.mem_union_right _ y.2⟩))
  have l:Function.Injective (fun y:UR=>σ ⟨y.1,Finset.mem_union_right _ y.2⟩):=
   fun a b h=>Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective h))
  rw[card_union_of_disjoint j,
   card_image_of_injective _ l,
   card_attach,Fintype.card_fin] at hc
  have n:(Finset.univ.filter fun k:Fin #U=>k.val≤(σ ⟨x.1,Finset.mem_union_left _ x.2⟩).val).card=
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
 have o:∀ y:UR,#UL≤(σ ⟨y.1,Finset.mem_union_right _ y.2⟩).val:=fun y=>by
  have p:(UL.attach.image fun x=>σ ⟨x.1,Finset.mem_union_left _ x.2⟩)⊆
   Finset.univ.filter fun k:Fin #U=>k.val<(σ ⟨y.1,Finset.mem_union_right _ y.2⟩).val:=fun k hk=>by
   rcases mem_image.mp hk with ⟨x,_,rfl⟩;exact mem_filter.mpr ⟨mem_univ _,hσ_sep x.1 x.2 y.1 y.2 (Finset.mem_union_left _ x.2) (Finset.mem_union_right _ y.2)⟩
  have hc:=card_le_card p;have q:Function.Injective (fun x:UL=>σ ⟨x.1,Finset.mem_union_left _ x.2⟩):=
   fun a b h=>Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective h))
  rw[card_image_of_injective _ q,card_attach] at hc;have n:(Finset.univ.filter fun k:Fin #U=>k.val<(σ ⟨y.1,Finset.mem_union_right _ y.2⟩).val).card=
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
 let fσL:UL→ Fin #UL:=fun x=>⟨(σ ⟨x.1,Finset.mem_union_left _ x.2⟩).val,g x⟩
 let σL:UL ≃ Fin #UL:=Equiv.ofBijective fσL
  ((Fintype.bijective_iff_injective_and_card fσL).mpr
   ⟨fun a b h=>by
    have hv:(σ ⟨a.1,Finset.mem_union_left _ a.2⟩).val=(σ ⟨b.1,Finset.mem_union_left _ b.2⟩).val:=
     congrArg (fun k:Fin #UL=>k.val) h
    exact Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective (Fin.ext hv))),by simp⟩)
 let fσR:UR→ Fin #UR:=fun y=>⟨(σ ⟨y.1,Finset.mem_union_right _ y.2⟩).val - #UL,
  Nat.sub_lt_left_of_lt_add (o y) (lt_of_lt_of_eq (σ ⟨y.1,Finset.mem_union_right _ y.2⟩).isLt d)⟩
 let σR:UR ≃ Fin #UR:=Equiv.ofBijective fσR
  ((Fintype.bijective_iff_injective_and_card fσR).mpr
   ⟨fun a b h=>by
    have ha:=o a;have hb:=o b;have hv:(σ ⟨a.1,Finset.mem_union_right _ a.2⟩).val - #UL=(σ ⟨b.1,Finset.mem_union_right _ b.2⟩).val - #UL:=
     congrArg (fun k:Fin #UR=>k.val) h
    have r:(σ ⟨a.1,Finset.mem_union_right _ a.2⟩).val=(σ ⟨b.1,Finset.mem_union_right _ b.2⟩).val:=by
     have:=congrArg (·+#UL) hv
     rwa [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at this
    exact Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective (Fin.ext r))),by simp⟩)
 let goodL:Finset (WL ≃ Fin #WL):=Finset.univ.filter fun τL=>
  (∀ u v:UL,(τL ⟨u.1,Finset.mem_union_left _ u.2⟩).val<(τL ⟨v.1,Finset.mem_union_left _ v.2⟩).val↔
   (σL u).val<(σL v).val)∧
  (nested=true→∃ x∈SP,∀ (hx:x∈WL),(τL ⟨x,hx⟩).val=#WL - 1)
 let goodR:Finset (WR ≃ Fin #WR):=Finset.univ.filter fun τR=>
  (∀ u v:UR,(τR ⟨u.1,Finset.mem_union_left _ u.2⟩).val<(τR ⟨v.1,Finset.mem_union_left _ v.2⟩).val↔
   (σR u).val<(σR v).val)∧
  (nested=true→∃ y∈SQ,∀ (hy:y∈WR),(τR ⟨y,hy⟩).val=0)
 have w:∀ (τ:W ≃ Fin #W),
  (∀ x∈WL,∀ y∈WR,∀ (hx:x∈W) (hy:y∈W),(τ ⟨x,hx⟩).val<(τ ⟨y,hy⟩).val)→
  ∀ x:WL,(τ ⟨x.1,Finset.mem_union_left _ x.2⟩).val<#WL:=fun τ hτ x=>by
  have j:Disjoint
   (Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨x.1,Finset.mem_union_left _ x.2⟩).val)
   (WR.attach.image fun y=>τ ⟨y.1,Finset.mem_union_right _ y.2⟩):=
   disjoint_left.mpr fun k hk1 hk2=>by
    rcases mem_image.mp hk2 with ⟨y,_,rfl⟩
    have:=(mem_filter.mp hk1).2
    have:=hτ x.1 x.2 y.1 y.2 (Finset.mem_union_left _ x.2) (Finset.mem_union_right _ y.2)
    have:=(mem_filter.mp hk1).2
    omega
  have hc:=Finset.card_le_univ (
   (Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨x.1,Finset.mem_union_left _ x.2⟩).val)∪
   (WR.attach.image fun y=>τ ⟨y.1,Finset.mem_union_right _ y.2⟩))
  have hd:Function.Injective (fun y:WR=>τ ⟨y.1,Finset.mem_union_right _ y.2⟩):=
   fun a b h=>Subtype.ext (congrArg (fun z:W=>z.1) (τ.injective h))
  rw[card_union_of_disjoint j,
   card_image_of_injective _ hd,
   card_attach,Fintype.card_fin] at hc
  have n:(Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨x.1,Finset.mem_union_left _ x.2⟩).val).card=
   (τ ⟨x.1,Finset.mem_union_left _ x.2⟩).val+1:=by
   have hb:=Finset.card_bij (fun (k:Fin #W) _ => k.val)
    (s:=Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨x.1,Finset.mem_union_left _ x.2⟩).val)
    (t:=Finset.range ((τ ⟨x.1,Finset.mem_union_left _ x.2⟩).val+1))
    (fun k hk=>mem_range.mpr (by have:=(mem_filter.mp hk).2;omega))
    (fun _ _ _ _ h=>Fin.ext h)
    (fun m hm=>⟨⟨m,by have h1:=mem_range.mp hm;have h2:=(τ ⟨x.1,Finset.mem_union_left _ x.2⟩).isLt;omega⟩,
     mem_filter.mpr ⟨mem_univ _,show m≤ _ by exact Nat.le_of_lt_succ (mem_range.mp hm)⟩,rfl⟩)
   rw[hb,card_range]
  omega
 have he:∀ (τ:W ≃ Fin #W),
  (∀ x∈WL,∀ y∈WR,∀ (hx:x∈W) (hy:y∈W),(τ ⟨x,hx⟩).val<(τ ⟨y,hy⟩).val)→
  ∀ y:WR,#WL≤(τ ⟨y.1,Finset.mem_union_right _ y.2⟩).val:=fun τ hτ y=>by
  have p:(WL.attach.image fun x=>τ ⟨x.1,Finset.mem_union_left _ x.2⟩)⊆
   Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨y.1,Finset.mem_union_right _ y.2⟩).val:=fun k hk=>by
   rcases mem_image.mp hk with ⟨x,_,rfl⟩;exact mem_filter.mpr ⟨mem_univ _,hτ x.1 x.2 y.1 y.2 (Finset.mem_union_left _ x.2) (Finset.mem_union_right _ y.2)⟩
  have hc:=card_le_card p;have q:Function.Injective (fun x:WL=>τ ⟨x.1,Finset.mem_union_left _ x.2⟩):=
   fun a b h=>Subtype.ext (congrArg (fun z:W=>z.1) (τ.injective h))
  rw[card_image_of_injective _ q,card_attach] at hc;have n:(Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨y.1,Finset.mem_union_right _ y.2⟩).val).card=
   (τ ⟨y.1,Finset.mem_union_right _ y.2⟩).val:=by
   have hb:=Finset.card_bij (fun (k:Fin #W) _ => k.val)
    (s:=Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨y.1,Finset.mem_union_right _ y.2⟩).val)
    (t:=Finset.range (τ ⟨y.1,Finset.mem_union_right _ y.2⟩).val)
    (fun k hk=>mem_range.mpr (mem_filter.mp hk).2)
    (fun _ _ _ _ h=>Fin.ext h)
    (fun m hm=>⟨⟨m,lt_trans (mem_range.mp hm) (τ ⟨y.1,Finset.mem_union_right _ y.2⟩).isLt⟩,
     mem_filter.mpr ⟨mem_univ _,mem_range.mp hm⟩,rfl⟩)
   rw[hb,card_range]
  omega
 have hf:(Finset.univ.filter fun τ:W ≃ Fin #W=>
  (∀ u v:U,(τ ⟨u.1,f u.2⟩).val<(τ ⟨v.1,f v.2⟩).val↔(σ u).val<(σ v).val)∧
  (∀ x∈WL,∀ y∈WR,∀ (hx:x∈W) (hy:y∈W),(τ ⟨x,hx⟩).val<(τ ⟨y,hy⟩).val)∧
  (nested=true→
   (∃ x∈SP,∀ (hx:x∈W),(τ ⟨x,hx⟩).val=#WL - 1)∧
   (∃ y∈SQ,∀ (hy:y∈W),(τ ⟨y,hy⟩).val=#WL))).card=
  (goodL×ˢ goodR).card:=by
  refine Finset.card_bij
   (fun τ hτ=>
    have hg:=(mem_filter.mp hτ).2.2.1
    let fL:WL→ Fin #WL:=fun x=>⟨(τ ⟨x.1,Finset.mem_union_left _ x.2⟩).val,w τ hg x⟩
    let fR:WR→ Fin #WR:=fun y=>⟨(τ ⟨y.1,Finset.mem_union_right _ y.2⟩).val - #WL,
     by have:=he τ hg y;have:=(τ ⟨y.1,Finset.mem_union_right _ y.2⟩).isLt;omega⟩
    (Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr
     ⟨fun a b h=>by
      have hv:(τ ⟨a.1,Finset.mem_union_left _ a.2⟩).val=(τ ⟨b.1,Finset.mem_union_left _ b.2⟩).val:=
       congrArg (fun k:Fin #WL=>k.val) h
      exact Subtype.ext (congrArg (fun z:W=>z.1) (τ.injective (Fin.ext hv))),by simp⟩),
     Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).mpr
      ⟨fun a b h=>by
       have ha:=he τ hg a;have hb:=he τ hg b;have hv:(τ ⟨a.1,Finset.mem_union_right _ a.2⟩).val - #WL=(τ ⟨b.1,Finset.mem_union_right _ b.2⟩).val - #WL:=
        congrArg (fun k:Fin #WR=>k.val) h
       have r:(τ ⟨a.1,Finset.mem_union_right _ a.2⟩).val=(τ ⟨b.1,Finset.mem_union_right _ b.2⟩).val:=by omega
       exact Subtype.ext (congrArg (fun z:W=>z.1) (τ.injective (Fin.ext r))),by simp⟩)))
   (fun τ hτ=>by
    rcases (mem_filter.mp hτ).2 with ⟨hU,hg,hnest⟩;refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,
     mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
    · intro u v;exact hU ⟨u.1,Finset.mem_union_left _ u.2⟩ ⟨v.1,Finset.mem_union_left _ v.2⟩
    · intro hn;rcases (hnest hn).1 with ⟨x,hxSP,hxv⟩;exact ⟨x,hxSP,fun hx=>hxv (Finset.mem_union_left _ hx)⟩
    · intro u v
      have hu:=he τ hg ⟨u.1,Finset.mem_union_left _ u.2⟩;have hv:=he τ hg ⟨v.1,Finset.mem_union_left _ v.2⟩;have hh:=o u;have hi:=o v;have h:=hU ⟨u.1,Finset.mem_union_right _ u.2⟩ ⟨v.1,Finset.mem_union_right _ v.2⟩;have eu:(τ ⟨u.1,Finset.mem_union_right _ (Finset.mem_union_left _ u.2)⟩).val=(τ ⟨u.1,f (Finset.mem_union_right _ u.2)⟩).val:=
       congrArg (fun z:W=>(τ z).val) (Subtype.ext rfl)
      have ev:(τ ⟨v.1,Finset.mem_union_right _ (Finset.mem_union_left _ v.2)⟩).val=(τ ⟨v.1,f (Finset.mem_union_right _ v.2)⟩).val:=
       congrArg (fun z:W=>(τ z).val) (Subtype.ext rfl)
      change (τ ⟨u.1,Finset.mem_union_right _ (Finset.mem_union_left _ u.2)⟩).val - #WL <
       (τ ⟨v.1,Finset.mem_union_right _ (Finset.mem_union_left _ v.2)⟩).val - #WL↔
       (σ ⟨u.1,Finset.mem_union_right _ u.2⟩).val - #UL<(σ ⟨v.1,Finset.mem_union_right _ v.2⟩).val - #UL
      rw[eu,ev];rw[eu] at hu;rw[ev] at hv;have h':(τ ⟨u.1,f (Finset.mem_union_right _ u.2)⟩).val<(τ ⟨v.1,f (Finset.mem_union_right _ v.2)⟩).val↔
       (σ ⟨u.1,Finset.mem_union_right _ u.2⟩).val<(σ ⟨v.1,Finset.mem_union_right _ v.2⟩).val:=h
      omega
    · intro hn;rcases (hnest hn).2 with ⟨y,hySQ,hyv⟩;refine ⟨y,hySQ,fun hy=>?_⟩;change (τ ⟨y,_⟩).val - #WL=0;rw[hyv (Finset.mem_union_right _ hy)];omega)
   (fun τ1 h1 τ2 h2 heq=>by
    have hj:=(mem_filter.mp h1).2.2.1;have hl:=(mem_filter.mp h2).2.2.1;have hL:=congrArg Prod.fst heq;have hR:=congrArg Prod.snd heq;ext x;rcases mem_union.mp x.2 with hxL | hs
    · exact congrArg (fun (e:WL ≃ Fin #WL)=>(e ⟨x.1,hxL⟩).val) hL
    · have hg1:=he τ1 hj ⟨x.1,hs⟩;have hg2:=he τ2 hl ⟨x.1,hs⟩
      have hv:(τ1 ⟨x.1,Finset.mem_union_right _ hs⟩).val - #WL=(τ2 ⟨x.1,Finset.mem_union_right _ hs⟩).val - #WL:=
       congrArg (fun (e:WR ≃ Fin #WR)=>(e ⟨x.1,hs⟩).val) hR
      have e1:(⟨x.1,Finset.mem_union_right _ hs⟩:W)=x:=Subtype.ext rfl;rw[e1] at hg1 hg2 hv;omega)
   (fun ⟨τL,τR⟩ hp=>by
    have hL:=(mem_filter.mp (mem_product.mp hp).1).2;have hR:=(mem_filter.mp (mem_product.mp hp).2).2
    let τ:W ≃ Fin #W:=
     {toFun:=fun x=>if hxL:x.1∈WL then ⟨(τL ⟨x.1,hxL⟩).val,by have:=(τL ⟨x.1,hxL⟩).isLt;omega⟩
      else ⟨#WL+(τR ⟨x.1,(mem_union.mp x.2).resolve_left hxL⟩).val,
       by have:=(τR ⟨x.1,(mem_union.mp x.2).resolve_left hxL⟩).isLt;omega⟩
      invFun:=fun k=>if hk:k.val<#WL then
       ⟨(τL.symm ⟨k.val,hk⟩).1,Finset.mem_union_left _ (τL.symm ⟨k.val,hk⟩).2⟩
       else ⟨(τR.symm ⟨k.val - #WL,by have:=k.isLt;omega⟩).1,
        Finset.mem_union_right _ (τR.symm ⟨k.val - #WL,by have:=k.isLt;omega⟩).2⟩
      left_inv:=fun x=>by
       by_cases hxL:x.1∈WL
       · simp only[dif_pos hxL,(τL ⟨x.1,hxL⟩).isLt,↓reduceDIte];ext;simp
       · have hs:=(mem_union.mp x.2).resolve_left hxL
         simp only[dif_neg hxL,show ¬ (#WL+(τR ⟨x.1,hs⟩).val<#WL) by omega,↓reduceDIte]
         ext;simp[show #WL+(τR ⟨x.1,hs⟩).val - #WL=(τR ⟨x.1,hs⟩).val by omega]
      right_inv:=fun k=>by
       by_cases hk:k.val<#WL
       · simp only[dif_pos hk,(τL.symm ⟨k.val,hk⟩).2,↓reduceDIte];ext;simp
       · have ht:(τR.symm ⟨k.val - #WL,by have:=k.isLt;omega⟩).1∉WL:=
          disjoint_right.mp c (τR.symm _).2
         simp only[dif_neg hk,dif_neg ht];ext;simp;omega}
    refine ⟨τ,mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩,?_⟩
    · intro u v
      rcases mem_union.mp u.2 with huL | huR <;> rcases mem_union.mp v.2 with hvL | hvR
      · have hw:u.1∈WL:=Finset.mem_union_left _ huL;have hz:v.1∈WL:=Finset.mem_union_left _ hvL;dsimp only[τ,Equiv.coe_fn_mk];rw[dif_pos hw,dif_pos hz];exact hL.1 ⟨u.1,huL⟩ ⟨v.1,hvL⟩
      · have hw:u.1∈WL:=Finset.mem_union_left _ huL;have hz:v.1∉WL:=disjoint_right.mp c (Finset.mem_union_left _ hvR);dsimp only[τ,Equiv.coe_fn_mk];rw[dif_pos hw,dif_neg hz];exact ⟨fun _ => hσ_sep u.1 huL v.1 hvR u.2 v.2,fun _ => Nat.lt_of_lt_of_le (τL ⟨u.1,hw⟩).isLt (Nat.le_add_right _ _)⟩
      · have hw:u.1∉WL:=disjoint_right.mp c (Finset.mem_union_left _ huR);have hz:v.1∈WL:=Finset.mem_union_left _ hvL;dsimp only[τ,Equiv.coe_fn_mk];rw[dif_neg hw,dif_pos hz];have h1:=hσ_sep v.1 hvL u.1 huR v.2 u.2;have h2:=(τL ⟨v.1,hz⟩).isLt;exact ⟨fun h=>absurd h (not_lt.mpr (le_trans (le_of_lt h2) (Nat.le_add_right _ _))),fun h=>absurd h (not_lt.mpr (le_of_lt h1))⟩
      · have hw:u.1∉WL:=disjoint_right.mp c (Finset.mem_union_left _ huR);have hz:v.1∉WL:=disjoint_right.mp c (Finset.mem_union_left _ hvR);dsimp only[τ,Equiv.coe_fn_mk];rw[dif_neg hw,dif_neg hz];have hh:=o ⟨u.1,huR⟩;have hi:=o ⟨v.1,hvR⟩;have h:=hR.1 ⟨u.1,huR⟩ ⟨v.1,hvR⟩;have h':(τR ⟨u.1,Finset.mem_union_left _ huR⟩).val<(τR ⟨v.1,Finset.mem_union_left _ hvR⟩).val↔
         (σ ⟨u.1,Finset.mem_union_right _ huR⟩).val - #UL<(σ ⟨v.1,Finset.mem_union_right _ hvR⟩).val - #UL:=h
        have haa:(σ ⟨u.1,Finset.mem_union_right _ huR⟩).val=(σ u).val:=congrArg (fun z:U=>(σ z).val) (Subtype.ext rfl);have r:(σ ⟨v.1,Finset.mem_union_right _ hvR⟩).val=(σ v).val:=congrArg (fun z:U=>(σ z).val) (Subtype.ext rfl);rw[haa,r] at h';rw[haa] at hh;rw[r] at hi;dsimp only;omega
    · intro x hx y hy hxW hyW;have hyWL:y∉WL:=disjoint_right.mp c hy;dsimp only[τ,Equiv.coe_fn_mk];rw[dif_pos hx,dif_neg hyWL];exact Nat.lt_of_lt_of_le (τL ⟨x,hx⟩).isLt (Nat.le_add_right _ _)
    · intro hn;constructor
      · rcases hL.2 hn with ⟨x,hxSP,hxv⟩;refine ⟨x,hxSP,fun hxW=>?_⟩;dsimp only[τ,Equiv.coe_fn_mk];rw[dif_pos (Finset.mem_union_right _ hxSP)];exact hxv (Finset.mem_union_right _ hxSP)
      · rcases hR.2 hn with ⟨y,hySQ,hyv⟩;refine ⟨y,hySQ,fun hyW=>?_⟩;have hnyL:y∉WL:=disjoint_right.mp c (Finset.mem_union_right _ hySQ);dsimp only[τ,Equiv.coe_fn_mk];rw[dif_neg hnyL];dsimp only;rw[hyv (Finset.mem_union_right _ hySQ),add_zero]
    · ext x
      · simp[τ,x.2]
      · have ht:x.1∉WL:=disjoint_right.mp c x.2;simp[τ,ht])
 rw[hf,card_product,Nat.cast_mul];cases nested
 · have had:goodL.card=(Finset.univ.filter fun τL:WL ≃ Fin #WL=>
    ∀ u v:UL,(τL ⟨u.1,subset_union_left u.2⟩).val<(τL ⟨v.1,subset_union_left v.2⟩).val↔(σL u).val<(σL v).val).card:=by
    congr 1;ext τL;simp[goodL]
   have hae:goodR.card=(Finset.univ.filter fun τR:WR ≃ Fin #WR=>
    ∀ u v:UR,(τR ⟨u.1,subset_union_left u.2⟩).val<(τR ⟨v.1,subset_union_left v.2⟩).val↔(σR u).val<(σR v).val).card:=by
    congr 1;ext τR;simp[goodR]
   simp only[Bool.false_eq_true,↓reduceIte];rw[had,hae];have hLc:=z24 WL UL subset_union_left σL;have hRc:=z24 WR UR subset_union_left σR
   calc ((Finset.univ.filter fun τL:WL ≃ Fin #WL=>
           ∀ u v:UL,(τL ⟨u.1,subset_union_left u.2⟩).val<(τL ⟨v.1,subset_union_left v.2⟩).val↔(σL u).val<(σL v).val).card:ℚ)*
         ((Finset.univ.filter fun τR:WR ≃ Fin #WR=>
           ∀ u v:UR,(τR ⟨u.1,subset_union_left u.2⟩).val<(τR ⟨v.1,subset_union_left v.2⟩).val↔(σR u).val<(σR v).val).card:ℚ)*
         ((#UL).factorial*(#UR).factorial)
       =(((Finset.univ.filter fun τL:WL ≃ Fin #WL=>
           ∀ u v:UL,(τL ⟨u.1,subset_union_left u.2⟩).val<(τL ⟨v.1,subset_union_left v.2⟩).val↔(σL u).val<(σL v).val).card:ℚ)*(#UL).factorial)*
         (((Finset.univ.filter fun τR:WR ≃ Fin #WR=>
           ∀ u v:UR,(τR ⟨u.1,subset_union_left u.2⟩).val<(τR ⟨v.1,subset_union_left v.2⟩).val↔(σR u).val<(σR v).val).card:ℚ)*(#UR).factorial):=by ring
     _ = (#WL).factorial*(#WR).factorial:=by rw[hLc,hRc]
 · simp only[↓reduceIte]
   have hah:0<#WL:=by have:=hSP_pos rfl;rw[show #WL=#UL+#SP from card_union_of_disjoint hdLS];omega
   have hai:0<#WR:=by have:=hSQ_pos rfl;rw[show #WR=#UR+#SQ from card_union_of_disjoint hdRS];omega
   have hLc:=z25 WL UL subset_union_left σL hah;have hRc:=z26 WR UR subset_union_left σR hai;have had:goodL.card=(Finset.univ.filter fun τL:WL ≃ Fin #WL=>
    (∀ u v:UL,(τL ⟨u.1,subset_union_left u.2⟩).val<(τL ⟨v.1,subset_union_left v.2⟩).val↔(σL u).val<(σL v).val)∧
    ∃ x,∃ (hxWL:x∈WL),x∉UL∧(τL ⟨x,hxWL⟩).val=#WL - 1).card:=by
    congr 1;ext τL;simp only[goodL,mem_filter,mem_univ,true_and,true_implies]
    constructor
    · rintro ⟨ho,x,hxSP,hv⟩;exact ⟨ho,x,Finset.mem_union_right _ hxSP,disjoint_right.mp hdLS hxSP,hv _⟩
    · rintro ⟨ho,x,hxWL,hxUL,hv⟩;exact ⟨ho,x,(mem_union.mp hxWL).resolve_left hxUL,fun _ => hv⟩
   have hae:goodR.card=(Finset.univ.filter fun τR:WR ≃ Fin #WR=>
    (∀ u v:UR,(τR ⟨u.1,subset_union_left u.2⟩).val<(τR ⟨v.1,subset_union_left v.2⟩).val↔(σR u).val<(σR v).val)∧
    ∃ y,∃ (hyWR:y∈WR),y∉UR∧(τR ⟨y,hyWR⟩).val=0).card:=by
    congr 1;ext τR;simp only[goodR,mem_filter,mem_univ,true_and,true_implies]
    constructor
    · rintro ⟨ho,y,hySQ,hv⟩;exact ⟨ho,y,Finset.mem_union_right _ hySQ,disjoint_right.mp hdRS hySQ,hv _⟩
    · rintro ⟨ho,y,hyWR,hyUR,hv⟩;exact ⟨ho,y,(mem_union.mp hyWR).resolve_left hyUR,fun _ => hv⟩
   have hcL:#WL - #UL=#SP:=by rw[show #WL=#UL+#SP from card_union_of_disjoint hdLS];omega
   have hcR:#WR - #UR=#SQ:=by rw[show #WR=#UR+#SQ from card_union_of_disjoint hdRS];omega
   have hal:=hLc;have ham:=hRc;rw[had,hae]
   calc _ = (((Finset.univ.filter fun τL:WL ≃ Fin #WL=>
       (∀ u v:UL,(τL ⟨u.1,subset_union_left u.2⟩).val<(τL ⟨v.1,subset_union_left v.2⟩).val↔(σL u).val<(σL v).val)∧
       ∃ x,∃ (hxWL:x∈WL),x∉UL∧(τL ⟨x,hxWL⟩).val=#WL - 1).card:ℚ)*(#UL).factorial)*
       (((Finset.univ.filter fun τR:WR ≃ Fin #WR=>
       (∀ u v:UR,(τR ⟨u.1,subset_union_left u.2⟩).val<(τR ⟨v.1,subset_union_left v.2⟩).val↔(σR u).val<(σR v).val)∧
       ∃ y,∃ (hyWR:y∈WR),y∉UR∧(τR ⟨y,hyWR⟩).val=0).card:ℚ)*(#UR).factorial):=by ring
     _ = (((#WL - #UL:ℕ):ℚ)*((#WL - 1).factorial:ℚ))*(((#WR - #UR:ℕ):ℚ)*((#WR - 1).factorial:ℚ)):=by rw[hal,ham]
     _ = (#SP:ℚ)*(#SQ:ℚ)*(#WL - 1).factorial*(#WR - 1).factorial:=by rw[hcL,hcR];ring
lemma z29 {α:Type*} [DecidableEq α] {E:Finset α}
 {π:E ≃ Fin #E} {r1 r2:SRow α} {s1 t1 s2 t2:α}
 (h1P:r1.1⊆E) (h1Q:r1.2⊆E) (h2P:r2.1⊆E) (h2Q:r2.2⊆E)
 (hd1:Disjoint r1.1 r1.2) (hd2:Disjoint r2.1 r2.2)
 (himg1:z1e π r1 s1 t1) (himg2:z1e π r2 s2 t2)
 (hc:(r1.1∩r2.2).Nonempty∧(r2.1∩r1.2).Nonempty) :
 t1≠ t2∧s1≠ s2∧
 ((π ⟨t1,h1Q himg1.2.1⟩).val<(π ⟨t2,h2Q himg2.2.1⟩).val→
  (s1=t2)∨
  ((π ⟨s2,h2P himg2.1⟩).val<(π ⟨s1,h1P himg1.1⟩).val∧
   t1∈r2.1.erase s2∧s1∈r2.2.erase t2)):=by
 rcases himg1 with ⟨hs1,ht1,hs1E,ht1E,hts1,hP1,hQ1⟩;rcases himg2 with ⟨hs2,ht2,hs2E,ht2E,hts2,hP2,hQ2⟩
 have a:∀ x (hx:x∈r1.1),(π ⟨x,h1P hx⟩).val<(π ⟨t1,ht1E⟩).val∨x=s1:=fun x hx=>by
  by_cases h:x=s1;exact Or.inr h;exact Or.inl (hP1 x (mem_erase.mpr ⟨h,hx⟩) (h1P hx))
 have b:∀ y (hy:y∈r1.2),(π ⟨s1,hs1E⟩).val<(π ⟨y,h1Q hy⟩).val∨y=t1:=fun y hy=>by
  by_cases h:y=t1;exact Or.inr h;exact Or.inl (hQ1 y (mem_erase.mpr ⟨h,hy⟩) (h1Q hy))
 have c:∀ x (hx:x∈r2.1),(π ⟨x,h2P hx⟩).val<(π ⟨t2,ht2E⟩).val∨x=s2:=fun x hx=>by
  by_cases h:x=s2;exact Or.inr h;exact Or.inl (hP2 x (mem_erase.mpr ⟨h,hx⟩) (h2P hx))
 have d:∀ y (hy:y∈r2.2),(π ⟨s2,hs2E⟩).val<(π ⟨y,h2Q hy⟩).val∨y=t2:=fun y hy=>by
  by_cases h:y=t2;exact Or.inr h;exact Or.inl (hQ2 y (mem_erase.mpr ⟨h,hy⟩) (h2Q hy))
 have e:t1≠ t2:=by
  intro r;have f:(π ⟨t1,ht1E⟩).val=(π ⟨t2,ht2E⟩).val:=congrArg (fun z:E=>(π z).val) (Subtype.ext r);have ⟨x,hx⟩:=hc.1;have ⟨hx1,hx2⟩:=mem_inter.mp hx;have ⟨y,hy⟩:=hc.2;have ⟨hy2,hy1⟩:=mem_inter.mp hy
  have g:x=s1:=(a x hx1).resolve_left fun q=>by
   rcases d x hx2 with l | hxt
   · omega
   · subst hxt;exact disjoint_left.mp hd1 hx1 (r ▸ ht1)
  have j:y=s2:=(c y hy2).resolve_left fun q=>by
   rcases b y hy1 with l | hyt
   · omega
   · subst hyt;exact disjoint_left.mp hd2 hy2 (r ▸ ht2)
  have hgt1:(π ⟨s2,hs2E⟩).val<(π ⟨s1,hs1E⟩).val:=
   (d s1 (g ▸ hx2)).resolve_right (fun h=>disjoint_left.mp hd1 hs1 (h ▸ r ▸ ht1))
  have hgt2:(π ⟨s1,hs1E⟩).val<(π ⟨s2,hs2E⟩).val:=
   (b s2 (j ▸ hy1)).resolve_right (fun h=>disjoint_left.mp hd2 hs2 (h ▸ r ▸ ht2))
  omega
 have k:s1≠ s2:=by
  intro r;have f:(π ⟨s1,hs1E⟩).val=(π ⟨s2,hs2E⟩).val:=congrArg (fun z:E=>(π z).val) (Subtype.ext r);have ⟨x,hx⟩:=hc.1;have ⟨hx1,hx2⟩:=mem_inter.mp hx;have ⟨y,hy⟩:=hc.2;have ⟨hy2,hy1⟩:=mem_inter.mp hy;by_cases q:(π ⟨t1,ht1E⟩).val<(π ⟨t2,ht2E⟩).val
  · rcases b y hy1 with l | hy_eq
    · rcases c y hy2 with hlt' | hy_s
      · omega
      · exact disjoint_right.mp hd1 hy1 (hy_s.trans r.symm ▸ hs1)
    · rcases c t1 (hy_eq ▸ hy2) with hlt' | ht1_s
      · rcases d x hx2 with hgt' | hx_eq
        · rcases a x hx1 with hlt'' | hx_s
          · omega
          · exact disjoint_right.mp hd2 hx2 (hx_s.trans r ▸ hs2)
        · rcases a t2 (hx_eq ▸ hx1) with hlt'' | ht2_s
          · omega
          · exact disjoint_left.mp hd2 (ht2_s.trans r ▸ hs2) ht2
      · exact disjoint_left.mp hd1 (ht1_s.trans r.symm ▸ hs1) ht1
  · have l:(π ⟨t2,ht2E⟩).val<(π ⟨t1,ht1E⟩).val:=
     lt_of_le_of_ne (not_lt.mp q) (fun h=>e (congrArg Subtype.val (π.injective (Fin.ext h))).symm)
    rcases d x hx2 with hgt' | hx_eq
    · rcases a x hx1 with hlt' | hx_s
      · omega
      · exact disjoint_right.mp hd2 hx2 (hx_s.trans r ▸ hs2)
    · rcases a t2 (hx_eq ▸ hx1) with hlt' | ht2_s
      · rcases b y hy1 with hgt'' | hy_eq
        · rcases c y hy2 with hlt'' | hy_s
          · omega
          · exact disjoint_right.mp hd1 hy1 (hy_s.trans r.symm ▸ hs1)
        · rcases c t1 (hy_eq ▸ hy2) with hlt'' | ht1_s
          · omega
          · exact disjoint_left.mp hd1 (ht1_s.trans r.symm ▸ hs1) ht1
      · exact disjoint_left.mp hd2 (ht2_s.trans r ▸ hs2) ht2
 refine ⟨e,k,fun q=>?_⟩;have ⟨x,hx⟩:=hc.1;have ⟨hx1,hx2⟩:=mem_inter.mp hx
 have m:x=s1:=(a x hx1).resolve_left fun hxlt=>by
  rcases d x hx2 with l | hxt
  · omega
  · subst hxt;exact False.elim (disjoint_left.mp hd1 hx1 (by
     have:=a x hx1;exfalso;exact absurd (hP1 x (mem_erase.mpr ⟨fun h=>by subst h;omega,hx1⟩) (h1P hx1)) (by omega)))
 rcases d s1 (m ▸ hx2) with l | r
 · right;have ⟨y,hy⟩:=hc.2;have ⟨hy2,hy1⟩:=mem_inter.mp hy
   have n:y=t1:=(b y hy1).resolve_left fun hygt=>by
    rcases c y hy2 with hylt | hys
    · omega
    have:(π ⟨y,h2P hy2⟩).val=(π ⟨s2,hs2E⟩).val:=congrArg (fun z:E=>(π z).val) (Subtype.ext hys)
    omega
   have o:t1≠ s2:=fun h=>by
    have:(π ⟨t1,ht1E⟩).val=(π ⟨s2,hs2E⟩).val:=congrArg (fun z:E=>(π z).val) (Subtype.ext h)
    omega
   have p:s1≠ t2:=fun h=>by
    have:(π ⟨s1,hs1E⟩).val=(π ⟨t2,ht2E⟩).val:=congrArg (fun z:E=>(π z).val) (Subtype.ext h)
    omega
   exact ⟨l,mem_erase.mpr ⟨o,n ▸ hy2⟩,mem_erase.mpr ⟨p,m ▸ hx2⟩⟩
 · exact Or.inl r
lemma z2a {α:Type*} [DecidableEq α] {E:Finset α}
 {π:E ≃ Fin #E} {r1 r2 r3:SRow α} {s1 t1 s2 t2 s3 t3:α}
 (h1P:r1.1⊆E) (h1Q:r1.2⊆E) (h2P:r2.1⊆E) (h2Q:r2.2⊆E)
 (h3P:r3.1⊆E) (h3Q:r3.2⊆E)
 (hd1:Disjoint r1.1 r1.2) (hd2:Disjoint r2.1 r2.2) (hd3:Disjoint r3.1 r3.2)
 (himg1:z1e π r1 s1 t1) (himg2:z1e π r2 s2 t2) (himg3:z1e π r3 s3 t3)
 (hc12:(r1.1∩r2.2).Nonempty∧(r2.1∩r1.2).Nonempty)
 (hc13:(r1.1∩r3.2).Nonempty∧(r3.1∩r1.2).Nonempty)
 (hc23:(r2.1∩r3.2).Nonempty∧(r3.1∩r2.2).Nonempty)
 (h12:(π ⟨t1,h1Q himg1.2.1⟩).val<(π ⟨t2,h2Q himg2.2.1⟩).val)
 (h23:(π ⟨t2,h2Q himg2.2.1⟩).val<(π ⟨t3,h3Q himg3.2.1⟩).val) :
 (π ⟨s2,h2P himg2.1⟩).val<(π ⟨s1,h1P himg1.1⟩).val∧
 t1∈r2.1.erase s2∧s1∈r2.2.erase t2∧
 (π ⟨s3,h3P himg3.1⟩).val<(π ⟨s1,h1P himg1.1⟩).val∧
 t1∈r3.1.erase s3∧s1∈r3.2.erase t3∧
 (s2=t3∨((π ⟨s3,h3P himg3.1⟩).val<(π ⟨s2,h2P himg2.1⟩).val∧
  t2∈r3.1.erase s3∧s2∈r3.2.erase t3)):=by
 have a:=z29 h1P h1Q h2P h2Q hd1 hd2 himg1 himg2 hc12;have b:=z29 h1P h1Q h3P h3Q hd1 hd3 himg1 himg3 hc13;have c:=z29 h2P h2Q h3P h3Q hd2 hd3 himg2 himg3 hc23;have d:(π ⟨t1,h1Q himg1.2.1⟩).val<(π ⟨t3,h3Q himg3.2.1⟩).val:=lt_trans h12 h23;have e:(π ⟨s2,h2P himg2.1⟩).val<(π ⟨s1,h1P himg1.1⟩).val∧
  t1∈r2.1.erase s2∧s1∈r2.2.erase t2:=by
  rcases a.2.2 h12 with heq | hok
  · exfalso;have f:(π ⟨s1,h1P himg1.1⟩).val=(π ⟨t2,h2Q himg2.2.1⟩).val:=congrArg (fun z:E=>(π z).val) (Subtype.ext heq);have ⟨z,hz⟩:=hc13.1;have ⟨hz1,hz3⟩:=mem_inter.mp hz
    have g:(π ⟨z,h1P hz1⟩).val≤(π ⟨t2,h2Q himg2.2.1⟩).val:=by
     by_cases k:z=s1
     · have:(π ⟨z,h1P hz1⟩).val=(π ⟨s1,h1P himg1.1⟩).val:=congrArg (fun w:E=>(π w).val) (Subtype.ext k);omega
     · have:=himg1.2.2.2.2.2.1 z (mem_erase.mpr ⟨k,hz1⟩) (h1P hz1);omega
    have h:(π ⟨t3,h3Q himg3.2.1⟩).val≤(π ⟨z,h3Q hz3⟩).val:=by
     by_cases l:z=t3
     · have:(π ⟨z,h3Q hz3⟩).val=(π ⟨t3,h3Q himg3.2.1⟩).val:=congrArg (fun w:E=>(π w).val) (Subtype.ext l);omega
     · have:=himg3.2.2.2.2.2.2 z (mem_erase.mpr ⟨l,hz3⟩) (h3Q hz3)
       have:=himg3.2.2.2.2.1;omega
    omega
  · exact hok
 have j:(π ⟨s3,h3P himg3.1⟩).val<(π ⟨s1,h1P himg1.1⟩).val∧
  t1∈r3.1.erase s3∧s1∈r3.2.erase t3:=by
  rcases b.2.2 d with heq | hok
  · exfalso;have f:(π ⟨s1,h1P himg1.1⟩).val=(π ⟨t3,h3Q himg3.2.1⟩).val:=congrArg (fun z:E=>(π z).val) (Subtype.ext heq);have ⟨z,hz⟩:=hc23.1;have ⟨hz2,hz3⟩:=mem_inter.mp hz
    have g:(π ⟨z,h2P hz2⟩).val<(π ⟨t3,h3Q himg3.2.1⟩).val:=by
     by_cases m:z=s2
     · have:(π ⟨z,h2P hz2⟩).val=(π ⟨s2,h2P himg2.1⟩).val:=congrArg (fun w:E=>(π w).val) (Subtype.ext m);rw[this];exact lt_of_lt_of_eq e.1 f
     · have:=himg2.2.2.2.2.2.1 z (mem_erase.mpr ⟨m,hz2⟩) (h2P hz2);omega
    have h:(π ⟨t3,h3Q himg3.2.1⟩).val≤(π ⟨z,h3Q hz3⟩).val:=by
     by_cases l:z=t3
     · have:(π ⟨z,h3Q hz3⟩).val=(π ⟨t3,h3Q himg3.2.1⟩).val:=congrArg (fun w:E=>(π w).val) (Subtype.ext l);omega
     · have:=himg3.2.2.2.2.2.2 z (mem_erase.mpr ⟨l,hz3⟩) (h3Q hz3)
       have:=himg3.2.2.2.2.1;omega
    omega
  · exact hok
 exact ⟨e.1,e.2.1,e.2.2,j.1,j.2.1,j.2.2,c.2.2 h23⟩
lemma z2b {α:Type*} [DecidableEq α] {E:Finset α}
 {π:E ≃ Fin #E} {M:Finset (SRow α)}
 (hsub:∀ r∈M,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2∧#r.1=2∧#r.2=2)
 (hcross:z4 M) :
 (M.filter fun r=>∃ s t,z1e π r s t).card≤2:=by
 classical
 let hit:=M.filter fun r=>∃ s t,z1e π r s t
 by_contra hgt
 have h3:3≤ hit.card:=Nat.lt_of_not_ge (by simpa[hit] using hgt)
 rcases Finset.exists_subset_card_eq h3 with ⟨T,hTh,hTc⟩
 let tVal:SRow α→ℕ:=fun r=>
  if hr:r∈hit then (π ⟨(mem_filter.mp hr).2.choose_spec.choose,
   (hsub r (mem_filter.mp hr).1).2.1 (mem_filter.mp hr).2.choose_spec.choose_spec.2.1⟩).val
  else 0
 have d:Set.InjOn tVal (T:Set (SRow α)):=by
  intro r1 h1 r2 h2 heq
  by_contra hne
  have e:=hTh h1;have f:=hTh h2;have g:=mem_filter.mp e;have k:=mem_filter.mp f;have hp:=z29 (hsub r1 g.1).1 (hsub r1 g.1).2.1
   (hsub r2 k.1).1 (hsub r2 k.1).2.1 (hsub r1 g.1).2.2.1 (hsub r2 k.1).2.2.1
   g.2.choose_spec.choose_spec k.2.choose_spec.choose_spec (hcross r1 g.1 r2 k.1 hne)
  dsimp[tVal] at heq;rw[dif_pos e,dif_pos f] at heq;exact hp.1 (congrArg Subtype.val (π.injective (Fin.ext heq)))
 let L:=T.toList.mergeSort (fun a b=>decide (tVal a≤ tVal b))
 have hLlen:L.length=3:=by simp[L,hTc]
 have l:L.Nodup:=(Finset.nodup_toList T).perm (List.mergeSort_perm _ _).symm;have m:∀ x∈L,x∈T:=fun x hx=>Finset.mem_toList.mp ((List.mergeSort_perm _ _).subset hx);have n:L.Pairwise (fun a b=>decide (tVal a≤ tVal b)=true):=
  List.pairwise_mergeSort (fun a b c h1 h2=>by simp at h1 h2 ⊢;omega) (fun a b=>by simp;omega) _
 let r1:=L[0]' (by omega);let r2:=L[1]' (by omega);let r3:=L[2]' (by omega)
 have o:r1∈T:=m _ (List.getElem_mem (by omega));have p:r2∈T:=m _ (List.getElem_mem (by omega));have q:r3∈T:=m _ (List.getElem_mem (by omega))
 have u:r1≠ r2:=fun h=>by have:=(l.getElem_inj_iff (i:=0) (j:=1) (hi:=by omega) (hj:=by omega)).mp h;omega
 have v:r1≠ r3:=fun h=>by have:=(l.getElem_inj_iff (i:=0) (j:=2) (hi:=by omega) (hj:=by omega)).mp h;omega
 have w:r2≠ r3:=fun h=>by have:=(l.getElem_inj_iff (i:=1) (j:=2) (hi:=by omega) (hj:=by omega)).mp h;omega
 have y:tVal r1≤ tVal r2:=by have:=(List.pairwise_iff_getElem.mp n) 0 1 (by omega) (by omega) (by omega);simpa using this
 have ha:tVal r2≤ tVal r3:=by have:=(List.pairwise_iff_getElem.mp n) 1 2 (by omega) (by omega) (by omega);simpa using this
 have hb:tVal r1< tVal r2:=lt_of_le_of_ne y (fun h=>u (d o p h));have hc:tVal r2< tVal r3:=lt_of_le_of_ne ha (fun h=>w (d p q h));have e:=hTh o;have f:=hTh p;have hd:=hTh q;have g:=mem_filter.mp e;have k:=mem_filter.mp f;have he:=mem_filter.mp hd
 set s1:=g.2.choose;set t1:=g.2.choose_spec.choose;have hf:=g.2.choose_spec.choose_spec
 set s2:=k.2.choose;set t2:=k.2.choose_spec.choose;have hg:=k.2.choose_spec.choose_spec
 set s3:=he.2.choose;set t3:=he.2.choose_spec.choose;have hh:=he.2.choose_spec.choose_spec
 dsimp[tVal] at hb hc;rw[dif_pos e,dif_pos f] at hb;rw[dif_pos f,dif_pos hd] at hc;have ht:=z2a
  (hsub r1 g.1).1 (hsub r1 g.1).2.1 (hsub r2 k.1).1 (hsub r2 k.1).2.1 (hsub r3 he.1).1 (hsub r3 he.1).2.1
  (hsub r1 g.1).2.2.1 (hsub r2 k.1).2.2.1 (hsub r3 he.1).2.2.1
  hf hg hh (hcross r1 g.1 r2 k.1 u) (hcross r1 g.1 r3 he.1 v) (hcross r2 k.1 r3 he.1 w)
  hb hc
 have hk:s2=t3:=by
  rcases ht.2.2.2.2.2.2 with heq | ⟨_,ht2_in,_⟩
  · exact heq
  · exfalso
    have hl:t1≠ t2:=fun h=>by
     have:=congrArg (fun z:E=>(π z).val) (Subtype.ext h:(⟨t1,(hsub r1 g.1).2.1 hf.2.1⟩:E)=⟨t2,(hsub r2 k.1).2.1 hg.2.1⟩)
     exact absurd this (ne_of_lt hb)
    have hm:({t1,t2}:Finset α)⊆r3.1.erase s3:=by
     intro x hx;rcases mem_insert.mp hx with rfl | hx
     · exact ht.2.2.2.2.1
     · rw[mem_singleton.mp hx];exact ht2_in
    have hc1:=card_le_card hm;rw[Finset.card_pair hl,card_erase_of_mem hh.1,(hsub r3 he.1).2.2.2.1] at hc1;omega
 have ⟨x,hx⟩:=(hcross r3 he.1 r2 k.1 w.symm).1;have ⟨hx3,hx2⟩:=mem_inter.mp hx;have ho:r3.1={t1,s3}:=(eq_of_subset_of_card_le
  (fun z hz=>by
   rcases mem_insert.mp hz with rfl | hz
   · exact Finset.mem_of_mem_erase ht.2.2.2.2.1
   · rw[mem_singleton.mp hz];exact hh.1)
  (by rw[Finset.card_pair (mem_erase.mp ht.2.2.2.2.1).1,(hsub r3 he.1).2.2.2.1])).symm
 have hq:r2.2={t2,s1}:=(eq_of_subset_of_card_le
  (fun z hz=>by
   rcases mem_insert.mp hz with rfl | hz
   · exact hg.2.1
   · rw[mem_singleton.mp hz];exact Finset.mem_of_mem_erase ht.2.2.1)
  (by rw[Finset.card_pair (mem_erase.mp ht.2.2.1).1.symm,(hsub r2 k.1).2.2.2.2])).symm
 have hs2_eq_t3:(π ⟨s2,(hsub r2 k.1).1 hg.1⟩).val=(π ⟨t3,(hsub r3 he.1).2.1 hh.2.1⟩).val:=
  congrArg (fun z:E=>(π z).val) (Subtype.ext hk)
 have hs:x=t1∨x=s3:=by rw[ho] at hx3;simpa using hx3
 have hu:x=t2∨x=s1:=by rw[hq] at hx2;simpa using hx2
 rcases hs with rfl | rfl <;> rcases hu with heq | heq
 · have:(π ⟨t1,(hsub r1 g.1).2.1 hf.2.1⟩).val=(π ⟨t2,(hsub r2 k.1).2.1 hg.2.1⟩).val:=
    congrArg (fun z:E=>(π z).val) (Subtype.ext heq)
   exact absurd this (ne_of_lt hb)
 · have:(π ⟨t1,(hsub r1 g.1).2.1 hf.2.1⟩).val=(π ⟨s1,(hsub r1 g.1).1 hf.1⟩).val:=
    congrArg (fun z:E=>(π z).val) (Subtype.ext heq)
   linarith [hf.2.2.2.2.1]
 · have:(π ⟨s3,(hsub r3 he.1).1 hh.1⟩).val=(π ⟨t2,(hsub r2 k.1).2.1 hg.2.1⟩).val:=
    congrArg (fun z:E=>(π z).val) (Subtype.ext heq)
   linarith [hh.2.2.2.2.1,hc]
 · have:(π ⟨s3,(hsub r3 he.1).1 hh.1⟩).val=(π ⟨s1,(hsub r1 g.1).1 hf.1⟩).val:=
    congrArg (fun z:E=>(π z).val) (Subtype.ext heq)
   linarith [ht.2.2.2.1]
lemma z2c {α:Type*} [DecidableEq α] {E:Finset α}
 {π:E ≃ Fin #E} {M:Finset (SRow α)}
 (hsub:∀ r∈M,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2∧(#r.1=2∨#r.2=2))
 (hcross:z4 M) :
 (M.filter fun r=>∃ s t,z1e π r s t).card≤3:=by
 classical
 let hit:=M.filter fun r=>∃ s t,z1e π r s t
 by_contra hgt
 have h4:4≤ hit.card:=Nat.lt_of_not_ge (by simpa[hit] using hgt)
 rcases Finset.exists_subset_card_eq h4 with ⟨T,hTh,hTc⟩
 let tVal:SRow α→ℕ:=fun r=>
  if hr:r∈hit then (π ⟨(mem_filter.mp hr).2.choose_spec.choose,
   (hsub r (mem_filter.mp hr).1).2.1 (mem_filter.mp hr).2.choose_spec.choose_spec.2.1⟩).val
  else 0
 have d:Set.InjOn tVal (T:Set (SRow α)):=by
  intro r1 h1 r2 h2 heq
  by_contra y
  have e:=hTh h1;have f:=hTh h2;have g:=mem_filter.mp e;have k:=mem_filter.mp f;have hp:=z29 (hsub r1 g.1).1 (hsub r1 g.1).2.1
   (hsub r2 k.1).1 (hsub r2 k.1).2.1 (hsub r1 g.1).2.2.1 (hsub r2 k.1).2.2.1
   g.2.choose_spec.choose_spec k.2.choose_spec.choose_spec (hcross r1 g.1 r2 k.1 y)
  dsimp[tVal] at heq;rw[dif_pos e,dif_pos f] at heq;exact hp.1 (congrArg Subtype.val (π.injective (Fin.ext heq)))
 let L:=T.toList.mergeSort (fun a b=>decide (tVal a≤ tVal b))
 have hLlen:L.length=4:=by simp[L,hTc]
 have m:L.Nodup:=(Finset.nodup_toList T).perm (List.mergeSort_perm _ _).symm;have o:∀ x∈L,x∈T:=fun x hx=>Finset.mem_toList.mp ((List.mergeSort_perm _ _).subset hx);have p:L.Pairwise (fun a b=>decide (tVal a≤ tVal b)=true):=
  List.pairwise_mergeSort (fun a b c h1 h2=>by simp at h1 h2 ⊢;omega) (fun a b=>by simp;omega) _
 let r1:=L[0]' (by omega);let r2:=L[1]' (by omega);let r3:=L[2]' (by omega);let r4:=L[3]' (by omega)
 have q:=o _ (List.getElem_mem (l:=L) (n:=0) (by omega))
 have u:=o _ (List.getElem_mem (l:=L) (n:=1) (by omega))
 have v:=o _ (List.getElem_mem (l:=L) (n:=2) (by omega))
 have w:=o _ (List.getElem_mem (l:=L) (n:=3) (by omega))
 have y:∀ i j (hi:i<4) (hj:j<4),i≠ j→ L[i]' (by omega)≠ L[j]' (by omega):=
  fun i j hi hj hij h=>hij ((m.getElem_inj_iff (i:=i) (j:=j) (hi:=by omega) (hj:=by omega)).mp h)
 have ha:∀ i j (hi:i<4) (hj:j<4),i< j→ tVal (L[i]' (by omega))< tVal (L[j]' (by omega)):=
  fun i j hi hj hij=>lt_of_le_of_ne
   (by have:=(List.pairwise_iff_getElem.mp p) i j (by omega) (by omega) hij;simpa using this)
   (fun h=>y i j hi hj (by omega) (d (o _ (List.getElem_mem (by omega))) (o _ (List.getElem_mem (by omega))) h))
 have e:=hTh q;have f:=hTh u;have hb:=hTh v;have hd:=hTh w;have g:=mem_filter.mp e;have k:=mem_filter.mp f;have he:=mem_filter.mp hb;have hf:=mem_filter.mp hd
 set s1:=g.2.choose;set t1:=g.2.choose_spec.choose;have hg:=g.2.choose_spec.choose_spec
 set s2:=k.2.choose;set t2:=k.2.choose_spec.choose;have hh:=k.2.choose_spec.choose_spec
 set s3:=he.2.choose;set t3:=he.2.choose_spec.choose;have hk:=he.2.choose_spec.choose_spec
 set s4:=hf.2.choose;set t4:=hf.2.choose_spec.choose;have hl:=hf.2.choose_spec.choose_spec
 have h12:(π ⟨t1,(hsub r1 g.1).2.1 hg.2.1⟩).val<(π ⟨t2,(hsub r2 k.1).2.1 hh.2.1⟩).val:=by
  have:=ha 0 1 (by omega) (by omega) (by omega);dsimp[tVal] at this;rwa [dif_pos e,dif_pos f] at this
 have hn:(π ⟨t2,(hsub r2 k.1).2.1 hh.2.1⟩).val<(π ⟨t3,(hsub r3 he.1).2.1 hk.2.1⟩).val:=by
  have:=ha 1 2 (by omega) (by omega) (by omega);dsimp[tVal] at this;rwa [dif_pos f,dif_pos hb] at this
 have ho:(π ⟨t3,(hsub r3 he.1).2.1 hk.2.1⟩).val<(π ⟨t4,(hsub r4 hf.1).2.1 hl.2.1⟩).val:=by
  have:=ha 2 3 (by omega) (by omega) (by omega);dsimp[tVal] at this;rwa [dif_pos hb,dif_pos hd] at this
 have hq:=z2a
  (hsub r1 g.1).1 (hsub r1 g.1).2.1 (hsub r3 he.1).1 (hsub r3 he.1).2.1 (hsub r4 hf.1).1 (hsub r4 hf.1).2.1
  (hsub r1 g.1).2.2.1 (hsub r3 he.1).2.2.1 (hsub r4 hf.1).2.2.1
  hg hk hl (hcross r1 g.1 r3 he.1 (y 0 2 (by omega) (by omega) (by omega)))
  (hcross r1 g.1 r4 hf.1 (y 0 3 (by omega) (by omega) (by omega)))
  (hcross r3 he.1 r4 hf.1 (y 2 3 (by omega) (by omega) (by omega)))
  (lt_trans h12 hn) ho
 have hs:=z2a
  (hsub r2 k.1).1 (hsub r2 k.1).2.1 (hsub r3 he.1).1 (hsub r3 he.1).2.1 (hsub r4 hf.1).1 (hsub r4 hf.1).2.1
  (hsub r2 k.1).2.2.1 (hsub r3 he.1).2.2.1 (hsub r4 hf.1).2.2.1
  hh hk hl (hcross r2 k.1 r3 he.1 (y 1 2 (by omega) (by omega) (by omega)))
  (hcross r2 k.1 r4 hf.1 (y 1 3 (by omega) (by omega) (by omega)))
  (hcross r3 he.1 r4 hf.1 (y 2 3 (by omega) (by omega) (by omega)))
  hn ho
 have ht:t1≠ t2:=fun h=>by
  have:=congrArg (fun z:E=>(π z).val) (Subtype.ext h:(⟨t1,(hsub r1 g.1).2.1 hg.2.1⟩:E)=⟨t2,(hsub r2 k.1).2.1 hh.2.1⟩)
  omega
 have hu:s1≠ s2:=(z29 (hsub r1 g.1).1 (hsub r1 g.1).2.1
  (hsub r2 k.1).1 (hsub r2 k.1).2.1 (hsub r1 g.1).2.2.1 (hsub r2 k.1).2.2.1
  hg hh (hcross r1 g.1 r2 k.1 (y 0 1 (by omega) (by omega) (by omega)))).2.1
 rcases (hsub r4 hf.1).2.2.2 with hP2 | hQ2
 · have hv:({t1,t2}:Finset α)⊆r4.1.erase s4:=fun x hx=>by
    rcases mem_insert.mp hx with rfl | hx
    · exact hq.2.2.2.2.1
    · rw[mem_singleton.mp hx];exact hs.2.2.2.2.1
   have hc:=card_le_card hv;rw[Finset.card_pair ht,card_erase_of_mem hl.1,hP2] at hc;omega
 · have hw:({s1,s2}:Finset α)⊆r4.2.erase t4:=fun x hx=>by
    rcases mem_insert.mp hx with rfl | hx
    · exact hq.2.2.2.2.2.1
    · rw[mem_singleton.mp hx];exact hs.2.2.2.2.2.1
   have hc:=card_le_card hw;rw[Finset.card_pair hu,card_erase_of_mem hl.2.1,hQ2] at hc;omega
def z2d {α:Type*} [DecidableEq α] {E:Finset α}
 (π:E ≃ Fin #E) (r r':SRow α):Prop:=
 ∃ s,∃ t,∃ s',∃ t',∃ (hsE:s∈E) (htE:t∈E) (hs'E:s' ∈E) (ht'E:t' ∈E),
  z1e π r s t∧z1e π r' s' t' ∧
  (π ⟨t,htE⟩).val<(π ⟨t',ht'E⟩).val∧(π ⟨s',hs'E⟩).val<(π ⟨s,hsE⟩).val
lemma z2e {α:Type*} [DecidableEq α] {E:Finset α}
 {π:E ≃ Fin #E} {M:Finset (SRow α)} (w:SRow α→ℚ)
 (hw0:∀ r∈M,0≤ w r) (hw1:∀ r∈M,w r≤1)
 (hsub:∀ r∈M,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 M) :
 let hv:=M.filter fun r=>∃ s t,z1e π r s t
 ∑ r∈hv,w r≤2+(1 / 2:ℚ)*
  ∑ r∈hv,∑ r' ∈hv,if z2d π r r' then w r else 0:=by
 classical
 intro hv
 let tVal:SRow α→ℕ:=fun r=>
  if hr:r∈hv then (π ⟨(mem_filter.mp hr).2.choose_spec.choose,
   (hsub r (mem_filter.mp hr).1).2.1 (mem_filter.mp hr).2.choose_spec.choose_spec.2.1⟩).val
  else 0
 have d:Set.InjOn tVal (hv:Set (SRow α)):=by
  intro r1 h1 r2 h2 heq;by_contra hne;have e:r1∈hv:=h1;have f:r2∈hv:=h2;have g:=mem_filter.mp e;have l:=mem_filter.mp f;have hp:=z29 (hsub r1 g.1).1 (hsub r1 g.1).2.1 (hsub r2 l.1).1 (hsub r2 l.1).2.1
   (hsub r1 g.1).2.2 (hsub r2 l.1).2.2
   g.2.choose_spec.choose_spec l.2.choose_spec.choose_spec (hcross r1 g.1 r2 l.1 hne)
  dsimp[tVal] at heq;rw[dif_pos e,dif_pos f] at heq;exact hp.1 (congrArg Subtype.val (π.injective (Fin.ext heq)))
 let L:=hv.toList.mergeSort (fun a b=>decide (tVal a≤ tVal b))
 have hLlen:L.length=hv.card:=by simp[L]
 have n:L.Nodup:=(Finset.nodup_toList hv).perm (List.mergeSort_perm _ _).symm;have o:∀ x∈L,x∈hv:=fun x hx=>Finset.mem_toList.mp ((List.mergeSort_perm _ _).subset hx);have p:L.Pairwise (fun a b=>decide (tVal a≤ tVal b)=true):=
  List.pairwise_mergeSort (fun a b c h1 h2=>by simp at h1 h2 ⊢;omega) (fun a b=>by simp;omega) _
 have q:∀ (i:ℕ) (hi:i< L.length),i+2< L.length→
  let r:=L[i]'hi
  2*w r≤ ∑ r' ∈hv,if z2d π r r' then w r else 0:=by
  intro i hi hu r
  let r2:=L[i+1]' (by omega);let r3:=L[i+2]'hu
  have u:r∈hv:=o r (List.getElem_mem hi)
  have v:r2∈hv:=o r2 (List.getElem_mem (by omega))
  have y:r3∈hv:=o r3 (List.getElem_mem hu)
  have z:r≠ r2:=fun h=>by have:=(n.getElem_inj_iff (i:=i) (j:=i+1) (hi:=hi) (hj:=by omega)).mp h;omega
  have ha:r≠ r3:=fun h=>by have:=(n.getElem_inj_iff (i:=i) (j:=i+2) (hi:=hi) (hj:=hu)).mp h;omega
  have hc:r2≠ r3:=fun h=>by have:=(n.getElem_inj_iff (i:=i+1) (j:=i+2) (hi:=by omega) (hj:=hu)).mp h;omega
  have hd:tVal r< tVal r2:=lt_of_le_of_ne
   (by have:=(List.pairwise_iff_getElem.mp p) i (i+1) hi (by omega) (by omega);simpa using this)
   (fun h=>z (d u v h))
  have he:tVal r2< tVal r3:=lt_of_le_of_ne
   (by have:=(List.pairwise_iff_getElem.mp p) (i+1) (i+2) (by omega) hu (by omega);simpa using this)
   (fun h=>hc (d v y h))
  have g:=mem_filter.mp u;have l:=mem_filter.mp v;have hf:=mem_filter.mp y;dsimp[tVal] at hd he;rw[dif_pos u,dif_pos v] at hd;rw[dif_pos v,dif_pos y] at he;have ht:=z2a
   (hsub r g.1).1 (hsub r g.1).2.1 (hsub r2 l.1).1 (hsub r2 l.1).2.1 (hsub r3 hf.1).1 (hsub r3 hf.1).2.1
   (hsub r g.1).2.2 (hsub r2 l.1).2.2 (hsub r3 hf.1).2.2
   g.2.choose_spec.choose_spec l.2.choose_spec.choose_spec hf.2.choose_spec.choose_spec
   (hcross r g.1 r2 l.1 z) (hcross r g.1 r3 hf.1 ha) (hcross r2 l.1 r3 hf.1 hc)
   hd he
  have hwr0:0≤ w r:=hw0 r g.1
  have hg:({r2,r3}:Finset (SRow α))⊆hv:=fun x hx=>by
   rcases mem_insert.mp hx with rfl | hx
   · exact v
   · rw[mem_singleton.mp hx];exact y
  calc 2*w r= ∑ _r' ∈({r2,r3}:Finset (SRow α)),w r:=by rw[sum_pair hc];ring
    _≤ ∑ r' ∈({r2,r3}:Finset (SRow α)),if z2d π r r' then w r else 0:=sum_le_sum fun r' hr' =>by
        rcases mem_insert.mp hr' with rfl | hr'
        · rw[if_pos ⟨_,_,_,_,_,_,_,_,g.2.choose_spec.choose_spec,l.2.choose_spec.choose_spec,hd,ht.1⟩]
        · rw[mem_singleton.mp hr'];rw[if_pos ⟨_,_,_,_,_,_,_,_,g.2.choose_spec.choose_spec,hf.2.choose_spec.choose_spec,lt_trans hd he,ht.2.2.2.1⟩]
    _≤ _:=Finset.sum_le_sum_of_subset_of_nonneg hg fun _ _ _ => by split_ifs <;> linarith
 have hsum_L: ∑ r∈hv,w r=(L.map w).sum:=by
  have hto:hv=L.toFinset:=by ext x;simp[L]
  rw[hto,List.sum_toFinset _ n]
 let tail:Finset (SRow α):=
  (Finset.univ.filter fun k:Fin L.length=>L.length≤ k.val+2).image fun k=>L[k.val]'k.isLt
 have hl:tail⊆hv:=fun x hx=>by
  rcases mem_image.mp hx with ⟨k,_,rfl⟩;exact o _ (List.getElem_mem k.isLt)
 have hn:tail.card≤2:=by
  refine le_trans Finset.card_image_le ?_
  have hb:(Finset.univ.filter fun k:Fin L.length=>L.length≤ k.val+2).card≤2:=by
   have:(Finset.univ.filter fun k:Fin L.length=>L.length≤ k.val+2).image (fun k=>L.length - 1 - k.val)⊆Finset.range 2:=by
    intro m hm;rcases mem_image.mp hm with ⟨k,hk,rfl⟩
    have:=(mem_filter.mp hk).2;have:=k.isLt;exact mem_range.mpr (by omega)
   have ho:Set.InjOn (fun k:Fin L.length=>L.length - 1 - k.val)
    (Finset.univ.filter fun k:Fin L.length=>L.length≤ k.val+2:Set (Fin L.length)):=
    fun a _ b _ h=>by dsimp at h;exact Fin.ext (by have:=a.isLt;have:=b.isLt;omega)
   calc _ = ((Finset.univ.filter fun k:Fin L.length=>L.length≤ k.val+2).image _).card:=
           (card_image_of_injOn ho).symm
     _≤(Finset.range 2).card:=card_le_card this
     _ = 2:=by simp
  exact hb
 have hsplit: ∑ r∈hv,w r= ∑ r∈tail,w r+ ∑ r∈hv\tail,w r:=
  (Finset.sum_sdiff hl).symm.trans (add_comm _ _)
 have htail_le: ∑ r∈tail,w r≤2:=by
  calc ∑ r∈tail,w r≤ ∑ _r∈tail,(1:ℚ):=sum_le_sum fun r hr=>hw1 r (mem_filter.mp (hl hr)).1
    _ = tail.card:=by simp
    _≤2:=by exact_mod_cast hn
 have hhead_le: ∑ r∈hv\tail,w r≤(1 / 2:ℚ)*
  ∑ r∈hv,∑ r' ∈hv,if z2d π r r' then w r else 0:=by
  calc ∑ r∈hv\tail,w r
      ≤ ∑ r∈hv\tail,(1 / 2:ℚ)* ∑ r' ∈hv,if z2d π r r' then w r else 0:=sum_le_sum fun r hr=>by
        have u:=(mem_sdiff.mp hr).1;have hq:=(mem_sdiff.mp hr).2;have hs:r∈L:=(List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr u);rcases List.getElem_of_mem hs with ⟨i,hi,rfl⟩
        have hu:i+2< L.length:=by
          by_contra hge
          exact hq (mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,show L.length≤ i+2 by omega⟩,rfl⟩)
        linarith [q i hi hu]
    _ = (1 / 2:ℚ)* ∑ r∈hv\tail,_:=(mul_sum _ _ _).symm
    _≤(1 / 2:ℚ)* ∑ r∈hv,_:=mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset fun r hr _ =>
          sum_nonneg fun _ _ => by split_ifs;exact hw0 r (mem_filter.mp hr).1;rfl)
        (by norm_num)
 linarith
lemma z2f {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hne:∀ r∈F,r.1.Nonempty∧r.2.Nonempty)
 (hcross:z4 F) :
 ∑ r∈F,z5 r≤1 / 2:=
 z10 hsub hcross (by norm_num) fun r hr=>
  zc (card_pos.mpr (hne r hr).1) (card_pos.mpr (hne r hr).2)
lemma z30 {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hsz:∀ r∈F,r.1.Nonempty∧r.2.Nonempty∧3≤#r.1+#r.2)
 (hcross:z4 F) :
 ∑ r∈F,z5 r≤3 / 8:=
 z10 hsub hcross (by norm_num) fun r hr=>
  zd (card_pos.mpr (hsz r hr).1)
   (card_pos.mpr (hsz r hr).2.1) (hsz r hr).2.2
lemma supp2_no_opp11_mass_le_3_8 {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hne:∀ r∈F,r.1.Nonempty∧r.2.Nonempty)
 (hcross:z4 F)
 (hno_opp:∀ r1∈F,∀ r2∈F,#r1.1=1→#r1.2=1→#r2.1=1→#r2.2=1→
  r1.1=r2.2→ r1.2=r2.1→ False) :
 ∑ r∈F,z5 r≤3 / 8:=by
 by_cases v:∃ r0∈F,#r0.1=1∧#r0.2=1
 · rcases v with ⟨r0,hr0F,h1,h2⟩
   rcases card_eq_one.mp h1 with ⟨x,hx⟩;rcases card_eq_one.mp h2 with ⟨y,hy⟩;have hxE:x∈E:=(hsub r0 hr0F).1 (hx ▸ Finset.mem_singleton_self x);have hyE:y∈E:=(hsub r0 hr0F).2.1 (hy ▸ Finset.mem_singleton_self y);have hxy:x≠ y:=fun h=>
    disjoint_left.mp (hsub r0 hr0F).2.2 (hx ▸ Finset.mem_singleton_self x) (hy ▸ h ▸ Finset.mem_singleton_self y)
   let F':=F.erase r0
   have a:∀ r∈F',y∈r.1:=fun r hr=>by
    have ⟨z,hz⟩:=(hcross r (Finset.mem_of_mem_erase hr) r0 hr0F (mem_erase.mp hr).1).1;have ⟨hz1,hz2⟩:=mem_inter.mp hz;rw[hy,mem_singleton] at hz2;exact hz2 ▸ hz1
   have b:∀ r∈F',x∈r.2:=fun r hr=>by
    have ⟨z,hz⟩:=(hcross r (Finset.mem_of_mem_erase hr) r0 hr0F (mem_erase.mp hr).1).2;have ⟨hz1,hz2⟩:=mem_inter.mp hz;rw[hx,mem_singleton] at hz1;exact hz1 ▸ hz2
   let E':=E\{x,y}
   have c:∀ r∈F',(r.1.erase y)⊆E' ∧(r.2.erase x)⊆E' ∧Disjoint (r.1.erase y) (r.2.erase x):=fun r hr=>by
    have d:=Finset.mem_of_mem_erase hr
    refine ⟨fun z hz=>mem_sdiff.mpr ⟨(hsub r d).1 (Finset.mem_of_mem_erase hz),by
     simp only[mem_insert,mem_singleton,not_or];exact ⟨fun h=>disjoint_left.mp (hsub r d).2.2 (Finset.mem_of_mem_erase hz) (h ▸ b r hr),
      (mem_erase.mp hz).1⟩⟩,
     fun z hz=>mem_sdiff.mpr ⟨(hsub r d).2.1 (Finset.mem_of_mem_erase hz),by
     simp only[mem_insert,mem_singleton,not_or];exact ⟨(mem_erase.mp hz).1,
      fun h=>disjoint_right.mp (hsub r d).2.2 (Finset.mem_of_mem_erase hz) (h ▸ a r hr)⟩⟩,
     Disjoint.mono (erase_subset _ _) (erase_subset _ _) (hsub r d).2.2⟩
   let G:=F'.image fun r=>(r.1.erase y,r.2.erase x)
   have e:Set.InjOn (fun r:SRow α=>(r.1.erase y,r.2.erase x)) (F':Set (SRow α)):=by
    intro r1 h1 r2 h2 heq;have f:r1.1.erase y=r2.1.erase y:=congrArg Prod.fst heq;have j:r1.2.erase x=r2.2.erase x:=congrArg Prod.snd heq;exact Prod.ext
     (by rw[← insert_erase (a r1 h1),← insert_erase (a r2 h2),f])
     (by rw[← insert_erase (b r1 h1),← insert_erase (b r2 h2),j])
   have k:z4 G:=by
    intro g1 hg1 g2 hg2 hne_g;rcases mem_image.mp hg1 with ⟨r1,hr1,rfl⟩;rcases mem_image.mp hg2 with ⟨r2,hr2,rfl⟩
    have l:r1≠ r2:=fun h=>hne_g (by subst h;rfl)
    have ⟨hc1,hc2⟩:=hcross r1 (Finset.mem_of_mem_erase hr1) r2 (Finset.mem_of_mem_erase hr2) l
    constructor
    · rcases hc1 with ⟨z,hz⟩;have ⟨hz1,hz2⟩:=mem_inter.mp hz
      refine ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨fun h=>disjoint_right.mp (hsub r2 (Finset.mem_of_mem_erase hr2)).2.2 hz2 (h ▸ a r2 hr2),hz1⟩,
       mem_erase.mpr ⟨fun h=>disjoint_left.mp (hsub r1 (Finset.mem_of_mem_erase hr1)).2.2 hz1 (h ▸ b r1 hr1),hz2⟩⟩⟩
    · rcases hc2 with ⟨z,hz⟩;have ⟨hz2,hz1⟩:=mem_inter.mp hz
      refine ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨fun h=>disjoint_right.mp (hsub r1 (Finset.mem_of_mem_erase hr1)).2.2 hz1 (h ▸ a r1 hr1),hz2⟩,
       mem_erase.mpr ⟨fun h=>disjoint_left.mp (hsub r2 (Finset.mem_of_mem_erase hr2)).2.2 hz2 (h ▸ b r2 hr2),hz1⟩⟩⟩
   by_cases ha:∀ g∈G,g.1.Nonempty∧g.2.Nonempty
   · have hsum_F': ∑ r∈F',z5 r=(1 / 4:ℚ)* ∑ g∈G,z5 g:=by
      rw[sum_image e,mul_sum];refine sum_congr rfl fun r hr=>?_;dsimp[z5];rw[card_erase_of_mem (a r hr),card_erase_of_mem (b r hr)];have hpc:1≤#r.1:=card_pos.mpr ⟨y,a r hr⟩;have hqc:1≤#r.2:=card_pos.mpr ⟨x,b r hr⟩
      rw[show #r.1+#r.2=(#r.1 - 1+(#r.2 - 1))+2 by omega,pow_add];norm_num
     have hG_le: ∑ g∈G,z5 g≤1 / 2:=
      z2f (fun g hg=>by rcases mem_image.mp hg with ⟨r,hr,rfl⟩;exact c r hr) ha k
     have m:z5 r0=1 / 4:=by dsimp[z5];rw[h1,h2];norm_num
     rw[← Finset.add_sum_erase F z5 hr0F,m];linarith
   · push Not at ha
     rcases ha with ⟨g0,hg0,hg0e⟩;rcases mem_image.mp hg0 with ⟨r1,hr1,rfl⟩
     have n:F' ={r1}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨hr1,fun r2 hr2=>by
      by_contra hne2
      have o:(r1.1.erase y,r1.2.erase x)≠(r2.1.erase y,r2.2.erase x):=
       fun h=>hne2 (e hr2 hr1 h.symm)
      have ⟨hc1,hc2⟩:=k _ hg0 _ (Finset.mem_image_of_mem _ hr2) o;by_cases hb:(r1.1.erase y).Nonempty
      · have p:r1.2.erase x=∅:=hg0e hb
        rcases hc2 with ⟨z,hz⟩;rw[p] at hz;simp at hz
      · have q:r1.1.erase y=∅:=Finset.not_nonempty_iff_eq_empty.mp hb
        rcases hc1 with ⟨z,hz⟩;rw[q] at hz;simp at hz⟩
     have s:=Finset.mem_of_mem_erase hr1
     have t:3≤#r1.1+#r1.2:=by
      have hp:=card_pos.mpr (hne r1 s).1;have hq:=card_pos.mpr (hne r1 s).2
      by_contra hlt;have ⟨hc1,hc2⟩:#r1.1=1∧#r1.2=1:=by omega
      have hP:r1.1={y}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨a r1 hr1,fun z hz=>by
       rcases card_eq_one.mp hc1 with ⟨w,hw⟩;rw[hw,mem_singleton] at hz;have u:=a r1 hr1;rw[hw,mem_singleton] at u;exact hz.trans u.symm⟩
      have hQ:r1.2={x}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨b r1 hr1,fun z hz=>by
       rcases card_eq_one.mp hc2 with ⟨w,hw⟩;rw[hw,mem_singleton] at hz;have u:=b r1 hr1;rw[hw,mem_singleton] at u;exact hz.trans u.symm⟩
      exact hno_opp r0 hr0F r1 s h1 h2 hc1 hc2 (hx.trans hQ.symm) (hy.trans hP.symm)
     have hr1_m:z5 r1≤1 / 8:=by
      dsimp[z5]
      have:(8:ℚ)≤(2:ℚ)^(#r1.1+#r1.2):=by
       calc (8:ℚ)=(2:ℚ)^3:=by norm_num
         _≤(2:ℚ)^(#r1.1+#r1.2):=pow_le_pow_right₀ (by norm_num) t
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
     have m:z5 r0=1 / 4:=by dsimp[z5];rw[h1,h2];norm_num
     rw[← Finset.add_sum_erase F z5 hr0F,show F.erase r0=F' from rfl,n,sum_singleton,m];linarith
 · push Not at v
   exact z30 hsub (fun r hr=>by
    have hp:=card_pos.mpr (hne r hr).1;have hq:=card_pos.mpr (hne r hr).2;refine ⟨(hne r hr).1,(hne r hr).2,?_⟩
    by_contra hlt;have:#r.1=1∧#r.2=1:=by omega
    exact v r hr this.1 this.2) hcross
lemma z31 {α:Type*} [DecidableEq α] (P Q:Finset α) (hd:Disjoint P Q)
 {s t:α} (hs:s∈P) (ht:t∈Q) :
 (Finset.univ.filter fun σ:(P∪Q:Finset α) ≃ Fin #(P∪Q)=>
  (σ ⟨t,Finset.mem_union_right _ ht⟩).val<(σ ⟨s,Finset.mem_union_left _ hs⟩).val∧
  (∀ x∈P.erase s,∀ (hx:x∈P∪Q),(σ ⟨x,hx⟩).val<(σ ⟨t,Finset.mem_union_right _ ht⟩).val)∧
  (∀ y∈Q.erase t,∀ (hy:y∈P∪Q),(σ ⟨s,Finset.mem_union_left _ hs⟩).val<(σ ⟨y,hy⟩).val)).card=
 (#P - 1).factorial*(#Q - 1).factorial:=by
 let P':=P.erase s;let Q':=Q.erase t
 let U:=P∪Q
 have hUc:#U=#P+#Q:=card_union_of_disjoint hd;have c:#P' =#P - 1:=card_erase_of_mem hs;have d:#Q' =#Q - 1:=card_erase_of_mem ht;have hp1:1≤#P:=card_pos.mpr ⟨s,hs⟩;have hq1:1≤#Q:=card_pos.mpr ⟨t,ht⟩;have f:(Finset.univ.filter fun σ:U ≃ Fin #U=>
  (σ ⟨t,Finset.mem_union_right _ ht⟩).val<(σ ⟨s,Finset.mem_union_left _ hs⟩).val∧
  (∀ x∈P',∀ (hx:x∈U),(σ ⟨x,hx⟩).val<(σ ⟨t,Finset.mem_union_right _ ht⟩).val)∧
  (∀ y∈Q',∀ (hy:y∈U),(σ ⟨s,Finset.mem_union_left _ hs⟩).val<(σ ⟨y,hy⟩).val)).card=
  Fintype.card ((P' ≃ Fin #P')×(Q' ≃ Fin #Q')):=by
  have g:∀ (σ:U ≃ Fin #U),
   (σ ⟨t,Finset.mem_union_right _ ht⟩).val<(σ ⟨s,Finset.mem_union_left _ hs⟩).val→
   (∀ x∈P',∀ (hx:x∈U),(σ ⟨x,hx⟩).val<(σ ⟨t,Finset.mem_union_right _ ht⟩).val)→
   (∀ y∈Q',∀ (hy:y∈U),(σ ⟨s,Finset.mem_union_left _ hs⟩).val<(σ ⟨y,hy⟩).val)→
   (σ ⟨t,Finset.mem_union_right _ ht⟩).val=#P - 1∧
   (σ ⟨s,Finset.mem_union_left _ hs⟩).val=#P∧
   (∀ x:P',(σ ⟨x.1,Finset.mem_union_left _ (Finset.mem_of_mem_erase x.2)⟩).val<#P - 1)∧
   (∀ y:Q',#P+1≤(σ ⟨y.1,Finset.mem_union_right _ (Finset.mem_of_mem_erase y.2)⟩).val):=by
   intro σ hts hP hQ
   let S1:=P'.attach.image fun x=>σ ⟨x.1,Finset.mem_union_left _ (Finset.mem_of_mem_erase x.2)⟩
   let S2:=Q'.attach.image fun y=>σ ⟨y.1,Finset.mem_union_right _ (Finset.mem_of_mem_erase y.2)⟩
   have l:#S1=#P - 1:=by
    have n:Function.Injective (fun x:P' =>σ ⟨x.1,Finset.mem_union_left _ (Finset.mem_of_mem_erase x.2)⟩):=
     fun a b h=>Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective h))
    rw[card_image_of_injective _ n,card_attach,c]
   have o:#S2=#Q - 1:=by
    have n:Function.Injective (fun y:Q' =>σ ⟨y.1,Finset.mem_union_right _ (Finset.mem_of_mem_erase y.2)⟩):=
     fun a b h=>Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective h))
    rw[card_image_of_injective _ n,card_attach,d]
   have p:S1⊆Finset.univ.filter fun k:Fin #U=>k.val<(σ ⟨t,Finset.mem_union_right _ ht⟩).val:=fun k hk=>by
    rcases mem_image.mp hk with ⟨x,_,rfl⟩;exact mem_filter.mpr ⟨mem_univ _,hP x.1 x.2 _⟩
   have q:S2⊆Finset.univ.filter fun k:Fin #U=>(σ ⟨s,Finset.mem_union_left _ hs⟩).val< k.val:=fun k hk=>by
    rcases mem_image.mp hk with ⟨y,_,rfl⟩;exact mem_filter.mpr ⟨mem_univ _,hQ y.1 y.2 _⟩
   have r:∀ m:ℕ,m≤#U→(Finset.univ.filter fun k:Fin #U=>k.val< m).card=m:=fun m hm=>by
    have hb:=Finset.card_bij (fun (k:Fin #U) _ => k.val)
     (s:=Finset.univ.filter fun k:Fin #U=>k.val< m) (t:=Finset.range m)
     (fun k hk=>mem_range.mpr (mem_filter.mp hk).2)
     (fun _ _ _ _ h=>Fin.ext h)
     (fun j hj=>⟨⟨j,lt_of_lt_of_le (mem_range.mp hj) hm⟩,mem_filter.mpr ⟨mem_univ _,mem_range.mp hj⟩,rfl⟩)
    rw[hb,card_range]
   have v:∀ m:ℕ,m<#U→(Finset.univ.filter fun k:Fin #U=>m< k.val).card=#U - 1 - m:=fun m hm=>by
    have w:Disjoint (Finset.univ.filter fun k:Fin #U=>k.val< m+1) (Finset.univ.filter fun k:Fin #U=>m< k.val):=
     disjoint_left.mpr fun k h1 h2=>by have:=(mem_filter.mp h1).2;have:=(mem_filter.mp h2).2;omega
    have hun:(Finset.univ.filter fun k:Fin #U=>k.val< m+1)∪(Finset.univ.filter fun k:Fin #U=>m< k.val)=Finset.univ:=by
     ext k;simp only[mem_union,mem_filter,mem_univ,true_and,iff_true];omega
    have:=card_union_of_disjoint w
    rw[hun,card_univ,Fintype.card_fin,r (m+1) (by omega)] at this;omega
   have h1:=card_le_card p;rw[l,r _ (le_of_lt (σ _).isLt)] at h1;have h2:=card_le_card q;rw[o,v _ (σ _).isLt] at h2
   have he:(σ ⟨t,Finset.mem_union_right _ ht⟩).val=#P - 1:=by omega
   have hf:(σ ⟨s,Finset.mem_union_left _ hs⟩).val=#P:=by omega
   refine ⟨he,hf,fun x=>by have:=hP x.1 x.2 (Finset.mem_union_left _ (Finset.mem_of_mem_erase x.2));omega,
    fun y=>by have:=hQ y.1 y.2 (Finset.mem_union_right _ (Finset.mem_of_mem_erase y.2));omega⟩
  refine Finset.card_bij (t:=Finset.univ)
   (fun σ hσ=>
    (Equiv.ofBijective
     (fun x:P' =>⟨(σ ⟨x.1,Finset.mem_union_left _ (Finset.mem_of_mem_erase x.2)⟩).val,by
      rw[c];exact (g σ (mem_filter.mp hσ).2.1 (mem_filter.mp hσ).2.2.1 (mem_filter.mp hσ).2.2.2).2.2.1 x⟩)
     ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h=>Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective (Fin.ext (congrArg (fun k:Fin #P' =>k.val) h)))),by simp⟩),
     Equiv.ofBijective
      (fun y:Q' =>⟨(σ ⟨y.1,Finset.mem_union_right _ (Finset.mem_of_mem_erase y.2)⟩).val - (#P+1),by
       have:=(g σ (mem_filter.mp hσ).2.1 (mem_filter.mp hσ).2.2.1 (mem_filter.mp hσ).2.2.2).2.2.2 y
       have:=(σ ⟨y.1,Finset.mem_union_right _ (Finset.mem_of_mem_erase y.2)⟩).isLt;omega⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
       ⟨fun a b h=>by
        have hg:=(g σ (mem_filter.mp hσ).2.1 (mem_filter.mp hσ).2.2.1 (mem_filter.mp hσ).2.2.2).2.2.2;have ha:=hg a;have hb:=hg b;have hv:(σ ⟨a.1,_⟩).val - (#P+1)=(σ ⟨b.1,_⟩).val - (#P+1):=congrArg (fun k:Fin #Q' =>k.val) h;have hh:(σ ⟨a.1,Finset.mem_union_right _ (Finset.mem_of_mem_erase a.2)⟩).val=
         (σ ⟨b.1,Finset.mem_union_right _ (Finset.mem_of_mem_erase b.2)⟩).val:=by
         have:=congrArg (·+(#P+1)) hv;rwa [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at this
        exact Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective (Fin.ext hh))),by simp⟩)))
   (fun _ _ => mem_univ _)
   (fun σ1 h1 σ2 h2 heq=>by
    have ⟨t1,s1,_,hQ1⟩:=g σ1 (mem_filter.mp h1).2.1 (mem_filter.mp h1).2.2.1 (mem_filter.mp h1).2.2.2;have ⟨t2,s2,_,hQ2⟩:=g σ2 (mem_filter.mp h2).2.1 (mem_filter.mp h2).2.2.1 (mem_filter.mp h2).2.2.2;have hi:=congrArg Prod.fst heq;have hl:=congrArg Prod.snd heq;ext u;rcases mem_union.mp u.2 with huP | huQ
    · by_cases hus:u.1=s
      · have:u=⟨s,Finset.mem_union_left _ hs⟩:=Subtype.ext hus;rw[this,s1,s2]
      · have hn:u.1∈P':=mem_erase.mpr ⟨hus,huP⟩;exact congrArg (fun (e:P' ≃ Fin #P')=>(e ⟨u.1,hn ⟩).val) hi
    · by_cases hut:u.1=t
      · have:u=⟨t,Finset.mem_union_right _ ht⟩:=Subtype.ext hut;rw[this,t1,t2]
      · have ho:u.1∈Q':=mem_erase.mpr ⟨hut,huQ⟩
        have ha:=hQ1 ⟨u.1,ho ⟩;have hb:=hQ2 ⟨u.1,ho ⟩;have hv:(σ1 ⟨u.1,Finset.mem_union_right _ huQ⟩).val - (#P+1)=(σ2 ⟨u.1,Finset.mem_union_right _ huQ⟩).val - (#P+1):=
         congrArg (fun (e:Q' ≃ Fin #Q')=>(e ⟨u.1,ho ⟩).val) hl
        have hh:(σ1 ⟨u.1,Finset.mem_union_right _ huQ⟩).val=(σ2 ⟨u.1,Finset.mem_union_right _ huQ⟩).val:=by
         have:=congrArg (·+(#P+1)) hv;rwa [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at this
        exact hh)
   (fun ⟨eP,eQ⟩ _ => by
    let σ:U ≃ Fin #U:=
     {toFun:=fun u=>
      if hus:u.1=s then ⟨#P,by omega⟩
      else if hut:u.1=t then ⟨#P - 1,by omega⟩
      else if huP:u.1∈P then
       ⟨(eP ⟨u.1,mem_erase.mpr ⟨hus,huP⟩⟩).val,by have:=(eP ⟨u.1,mem_erase.mpr ⟨hus,huP⟩⟩).isLt;omega⟩
      else
       ⟨#P+1+(eQ ⟨u.1,mem_erase.mpr ⟨hut,(mem_union.mp u.2).resolve_left huP⟩⟩).val,
        by have:=(eQ ⟨u.1,mem_erase.mpr ⟨hut,(mem_union.mp u.2).resolve_left huP⟩⟩).isLt;omega⟩
      invFun:=fun k=>
       if hk1:k.val=#P then ⟨s,Finset.mem_union_left _ hs⟩
       else if hk2:k.val=#P - 1 then ⟨t,Finset.mem_union_right _ ht⟩
       else if hk3:k.val<#P - 1 then
        ⟨(eP.symm ⟨k.val,by omega⟩).1,Finset.mem_union_left _ (Finset.mem_of_mem_erase (eP.symm ⟨k.val,by omega⟩).2)⟩
       else
        ⟨(eQ.symm ⟨k.val - (#P+1),by have:=k.isLt;omega⟩).1,
         Finset.mem_union_right _ (Finset.mem_of_mem_erase (eQ.symm ⟨k.val - (#P+1),by have:=k.isLt;omega⟩).2)⟩
      left_inv:=fun u=>by
       by_cases hus:u.1=s
       · simp only[dif_pos hus];exact Subtype.ext hus.symm
       · by_cases hut:u.1=t
         · have hne:#P - 1≠#P:=by omega
           simp only[dif_neg hus,dif_pos hut,dif_neg hne];exact Subtype.ext hut.symm
         · by_cases huP:u.1∈P
           · have hev:=(eP ⟨u.1,mem_erase.mpr ⟨hus,huP⟩⟩).isLt
             have hq:(eP ⟨u.1,mem_erase.mpr ⟨hus,huP⟩⟩).val≠#P:=by omega
             have hr:(eP ⟨u.1,mem_erase.mpr ⟨hus,huP⟩⟩).val≠#P - 1:=by omega
             have hlt:(eP ⟨u.1,mem_erase.mpr ⟨hus,huP⟩⟩).val<#P - 1:=by omega
             simp only[dif_neg hus,dif_neg hut,dif_pos huP,dif_neg hq,dif_neg hr,dif_pos hlt];exact Subtype.ext (congrArg (fun z:P' =>z.1) (eP.symm_apply_apply ⟨u.1,mem_erase.mpr ⟨hus,huP⟩⟩))
           · have ho:u.1∈Q':=mem_erase.mpr ⟨hut,(mem_union.mp u.2).resolve_left huP⟩
             have hq:#P+1+(eQ ⟨u.1,ho ⟩).val≠#P:=by omega
             have hr:#P+1+(eQ ⟨u.1,ho ⟩).val≠#P - 1:=by omega
             have hnl:¬ #P+1+(eQ ⟨u.1,ho ⟩).val<#P - 1:=by omega
             simp only[dif_neg hus,dif_neg hut,dif_neg huP,dif_neg hq,dif_neg hr,dif_neg hnl]
             let k0:Fin #Q':=⟨#P+1+(eQ ⟨u.1,ho ⟩).val - (#P+1),by have:=(eQ ⟨u.1,ho ⟩).isLt;omega⟩
             have hk0:k0=eQ ⟨u.1,ho ⟩:=Fin.ext (Nat.add_sub_cancel_left (#P+1) _)
             exact Subtype.ext (show (eQ.symm k0).1=u.1 by rw[hk0];exact congrArg (fun z:Q' =>z.1) (eQ.symm_apply_apply ⟨u.1,ho ⟩))
      right_inv:=fun k=>by
       by_cases hk1:k.val=#P
       · simp only[dif_pos hk1];exact Fin.ext hk1.symm
       · by_cases hk2:k.val=#P - 1
         · have hts:t≠ s:=fun h=>disjoint_right.mp hd ht (h ▸ hs);simp only[dif_neg hk1,dif_pos hk2,dif_neg hts];exact Fin.ext hk2.symm
         · by_cases hk3:k.val<#P - 1
           · have hm:=(eP.symm ⟨k.val,by omega⟩).2
             have hab:=(mem_erase.mp hm).1;have hac:=(mem_erase.mp hm).2
             have had:(eP.symm ⟨k.val,by omega⟩).1≠ t:=fun h=>disjoint_left.mp hd hac (h ▸ ht);simp only[dif_neg hk1,dif_neg hk2,dif_pos hk3,dif_neg hab,dif_neg had,dif_pos hac]
             have hae:(⟨(eP.symm ⟨k.val,by rw[c];exact hk3⟩).1,mem_erase.mpr ⟨hab,hac⟩⟩:P')=
              eP.symm ⟨k.val,by rw[c];exact hk3⟩:=Subtype.ext rfl
             exact Fin.ext (show (eP ⟨(eP.symm ⟨k.val,by rw[c];exact hk3⟩).1,mem_erase.mpr ⟨hab,hac⟩⟩).val=k.val by
              rw[hae];exact congrArg Fin.val (eP.apply_symm_apply ⟨k.val,by rw[c];exact hk3⟩))
           · have hm:=(eQ.symm ⟨k.val - (#P+1),by have:=k.isLt;omega⟩).2
             have had:=(mem_erase.mp hm).1;have haf:=(mem_erase.mp hm).2
             have hab:(eQ.symm ⟨k.val - (#P+1),by have:=k.isLt;omega⟩).1≠ s:=fun h=>disjoint_right.mp hd haf (h ▸ hs)
             have hnP:(eQ.symm ⟨k.val - (#P+1),by have:=k.isLt;omega⟩).1∉P:=disjoint_right.mp hd haf;simp only[dif_neg hk1,dif_neg hk2,dif_neg hk3,dif_neg hab,dif_neg had,dif_neg hnP]
             have happ:=congrArg Fin.val (eQ.apply_symm_apply ⟨k.val - (#P+1),by have:=k.isLt;omega⟩)
             exact Fin.ext (by dsimp at happ ⊢;omega)}
    have hai:t≠ s:=fun h=>disjoint_right.mp hd ht (h ▸ hs);refine ⟨σ,mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩,?_⟩
    · change (if h:t=s then _ else if h:t=t then (⟨#P - 1,_⟩:Fin #U) else _).val <
       (if h:s=s then (⟨#P,_⟩:Fin #U) else _).val
      rw[dif_neg hai,dif_pos rfl,dif_pos rfl];dsimp;omega
    · intro x hx hxU
      have hxs:=(mem_erase.mp hx).1;have hxP:=(mem_erase.mp hx).2;have hxt:x≠ t:=fun h=>disjoint_left.mp hd hxP (h ▸ ht);change (if h:x=s then _ else if h:x=t then _ else if h:x∈P then (⟨(eP _).val,_⟩:Fin #U) else _).val <
       (if h:t=s then _ else if h:t=t then (⟨#P - 1,_⟩:Fin #U) else _).val
      rw[dif_neg hxs,dif_neg hxt,dif_pos hxP,dif_neg hai,dif_pos rfl]
      have:=(eP ⟨x,hx⟩).isLt;dsimp;omega
    · intro y hy hyU
      have hyt:=(mem_erase.mp hy).1;have hyQ:=(mem_erase.mp hy).2;have hys:y≠ s:=fun h=>disjoint_right.mp hd hyQ (h ▸ hs);have hnP:y∉P:=disjoint_right.mp hd hyQ;change (if h:s=s then (⟨#P,_⟩:Fin #U) else _).val <
       (if h:y=s then _ else if h:y=t then _ else if h:y∈P then _ else (⟨#P+1+(eQ _).val,_⟩:Fin #U)).val
      rw[dif_pos rfl,dif_neg hys,dif_neg hyt,dif_neg hnP];dsimp;omega
    · apply Prod.ext
      · apply Equiv.ext;intro x;have hxs:=(mem_erase.mp x.2).1;have hxP:=(mem_erase.mp x.2).2;have hxt:x.1≠ t:=fun h=>disjoint_left.mp hd hxP (h ▸ ht);apply Fin.ext;simp only[Equiv.ofBijective_apply,σ,Equiv.coe_fn_mk,dif_neg hxs,dif_neg hxt,dif_pos hxP]
      · apply Equiv.ext;intro x;have hyt:=(mem_erase.mp x.2).1;have hyQ:=(mem_erase.mp x.2).2;have hys:x.1≠ s:=fun h=>disjoint_right.mp hd hyQ (h ▸ hs);have hnP:x.1∉P:=disjoint_right.mp hd hyQ;apply Fin.ext;simp only[Equiv.ofBijective_apply,σ,Equiv.coe_fn_mk,dif_neg hys,dif_neg hyt,dif_neg hnP];exact Nat.add_sub_cancel_left (#P+1) _)
 rw[f,Fintype.card_prod,
  Fintype.card_congr (Equiv.equivCongr (Equiv.refl P') (Fintype.equivOfCardEq (by simp only[Fintype.card_coe,Fintype.card_fin]:Fintype.card (Fin #P')=Fintype.card P'))),
  Fintype.card_congr (Equiv.equivCongr (Equiv.refl Q') (Fintype.equivOfCardEq (by simp only[Fintype.card_coe,Fintype.card_fin]:Fintype.card (Fin #Q')=Fintype.card Q'))),
  Fintype.card_perm,Fintype.card_perm,Fintype.card_coe,Fintype.card_coe,c,d]
lemma z32 {α:Type*} [DecidableEq α] (E:Finset α) (r:SRow α)
 (h1:r.1⊆E) (h2:r.2⊆E) (hd:Disjoint r.1 r.2)
 {s t:α} (hs:s∈r.1) (ht:t∈r.2) :
 ((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r s t).card:ℚ)*
 ((#r.1:ℚ)*(#r.2:ℚ))=(#E).factorial*z6 r:=by
 let U:=r.1∪r.2
 have c:U⊆E:=union_subset h1 h2;have e:#U=#r.1+#r.2:=card_union_of_disjoint hd;have hp1:1≤#r.1:=card_pos.mpr ⟨s,hs⟩;have hq1:1≤#r.2:=card_pos.mpr ⟨t,ht⟩
 let goodS:Finset (U ≃ Fin #U):=Finset.univ.filter fun σ=>
  (σ ⟨t,Finset.mem_union_right _ ht⟩).val<(σ ⟨s,Finset.mem_union_left _ hs⟩).val∧
  (∀ x∈r.1.erase s,∀ (hx:x∈U),(σ ⟨x,hx⟩).val<(σ ⟨t,Finset.mem_union_right _ ht⟩).val)∧
  (∀ y∈r.2.erase t,∀ (hy:y∈U),(σ ⟨s,Finset.mem_union_left _ hs⟩).val<(σ ⟨y,hy⟩).val)
 let fiber:(U ≃ Fin #U)→ Finset (E ≃ Fin #E):=fun σ=>
  Finset.univ.filter fun π=>
   ∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ u).val<(σ v).val
 have f:(Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r s t)=goodS.biUnion fiber:=by
  ext π;simp only[mem_filter,mem_univ,true_and,mem_biUnion,goodS,fiber]
  constructor
  · rintro ⟨_,_,hsE,htE,hts,hP,hQ⟩
    let S:Finset (Fin #E):=U.attach.image fun u=>π ⟨u.1,c u.2⟩
    have hS:#S=#U:=by
     have g:Function.Injective (fun u:U=>π ⟨u.1,c u.2⟩):=
      fun a b h=>Subtype.ext (congrArg (fun z:E=>z.1) (π.injective h))
     rw[card_image_of_injective _ g,card_attach]
    let σ:U ≃ Fin #U:=
     {toFun:=fun u=>(S.orderIsoOfFin hS).symm ⟨π ⟨u.1,c u.2⟩,mem_image.mpr ⟨u,mem_attach _ _,rfl⟩⟩
      invFun:=fun k=>⟨(π.symm (S.orderIsoOfFin hS k).1).1,by
       rcases mem_image.mp (S.orderIsoOfFin hS k).2 with ⟨u,_,hu⟩
       have he:π.symm (S.orderIsoOfFin hS k).1=⟨u.1,c u.2⟩:=by apply π.injective;simpa using hu.symm
       rw[congrArg (fun z:E=>z.1) he];exact u.2⟩
      left_inv:=fun u=>by ext;simp
      right_inv:=fun k=>by apply (S.orderIsoOfFin hS).injective;ext;simp}
    have j:∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ u).val<(σ v).val:=fun u v=>by
     have:=(S.orderIsoOfFin hS).lt_iff_lt (x:=σ u) (y:=σ v)
     simp only[σ,Equiv.coe_fn_mk,OrderIso.apply_symm_apply] at this;exact this
    exact ⟨σ,⟨(j _ _).mp hts,fun x hx hxU=>(j _ _).mp (hP x hx (c hxU)),fun y hy hyU=>(j _ _).mp (hQ y hy (c hyU))⟩,j⟩
  · rintro ⟨σ,⟨hts,hP,hQ⟩,j⟩
    exact ⟨hs,ht,h1 hs,h2 ht,(j _ _).mpr hts,fun x hx hxE=>(j _ _).mpr (hP x hx (Finset.mem_union_left _ (Finset.mem_of_mem_erase hx))),
     fun y hy hyE=>(j _ _).mpr (hQ y hy (Finset.mem_union_right _ (Finset.mem_of_mem_erase hy)))⟩
 have l:(goodS:Set (U ≃ Fin #U)).PairwiseDisjoint fiber:=by
  intro σ1 _ σ2 _ hne;refine disjoint_left.mpr fun π h1 h2=>hne ?_;have n:=(mem_filter.mp h1).2;have o:=(mem_filter.mp h2).2
  have p:StrictMono (fun k=>σ1 (σ2.symm k)):=fun k1 k2 ha=>by
   have:=(n (σ2.symm k1) (σ2.symm k2)).symm.trans (o (σ2.symm k1) (σ2.symm k2))
   exact this.mpr (by simp[ha])
  have q:∀ k:Fin #U,σ1 (σ2.symm k)=k:=by
   have w:∀ k:Fin #U,k.val≤(σ1 (σ2.symm k)).val:=fun k=>by
    rcases k with ⟨m,hm⟩;induction m with
    | zero=>exact Nat.zero_le _
    | succ m ih=>
     have ha:=p (show (⟨m,by omega⟩:Fin #U)<⟨m+1,hm⟩ from by simp)
     have:=ih (by omega);exact Nat.lt_of_le_of_lt this ha
   have hle:∀ k:Fin #U,(σ1 (σ2.symm k)).val≤ k.val:=fun k=>by
    have hc:∀ d:ℕ,d<#U→(σ1 (σ2.symm ⟨#U - 1 - d,by omega⟩)).val≤#U - 1 - d:=fun d=>by
     induction d with
     | zero=>intro hd;have:=(σ1 (σ2.symm ⟨#U - 1 - 0,by omega⟩)).isLt;omega
     | succ d ih=>
      intro hd
      have ha:(σ1 (σ2.symm ⟨#U - 1 - (d+1),by omega⟩)).val<(σ1 (σ2.symm ⟨#U - 1 - d,by omega⟩)).val:=
       p (show (⟨#U - 1 - (d+1),by omega⟩:Fin #U)<⟨#U - 1 - d,by omega⟩ from by simp;omega)
      have:=ih (by omega);omega
    have hk:=hc (#U - 1 - k.val) (by omega)
    have hf:#U - 1 - (#U - 1 - k.val)=k.val:=by omega
    have hfe:(⟨#U - 1 - (#U - 1 - k.val),by omega⟩:Fin #U)=k:=Fin.ext hf;rw[hfe,hf] at hk;exact hk
   intro k;exact Fin.ext (le_antisymm (hle k) (w k))
  ext u;have:=q (σ2 u);simp only[Equiv.symm_apply_apply] at this;exact congrArg Fin.val this
 rw[f,card_biUnion l,Nat.cast_sum]
 have hh:(0:ℚ)< Nat.choose (#r.1+#r.2) #r.1:=by exact_mod_cast Nat.choose_pos (by omega)
 have hi:(0:ℚ)<(#U).factorial:=by exact_mod_cast Nat.factorial_pos #U
 have hj:(∑ σ∈goodS,((fiber σ).card:ℚ))*(#U).factorial=
  (#E).factorial*((#r.1 - 1).factorial*(#r.2 - 1).factorial:ℕ):=by
  rw[sum_mul,sum_congr rfl fun σ _ => z24 E U c σ];simp only[sum_const,nsmul_eq_mul,goodS];rw[z31 r.1 r.2 hd hs ht];ring
 have hl:(#r.1:ℚ)*((#r.1 - 1).factorial:ℚ)=(#r.1).factorial:=by
  exact_mod_cast Nat.mul_factorial_pred (by omega:#r.1≠0)
 have hn:(#r.2:ℚ)*((#r.2 - 1).factorial:ℚ)=(#r.2).factorial:=by
  exact_mod_cast Nat.mul_factorial_pred (by omega:#r.2≠0)
 have ho:(Nat.choose (#r.1+#r.2) #r.1:ℚ)*(#r.1).factorial*(#r.2).factorial=(#U).factorial:=by
  have:=Nat.choose_mul_factorial_mul_factorial (show #r.1≤#r.1+#r.2 by omega)
  rw[show #r.1+#r.2 - #r.1=#r.2 by omega] at this;rw[e];exact_mod_cast this
 dsimp[z6];field_simp[hh.ne'];have hp:((∑ σ∈goodS,((fiber σ).card:ℚ))*((#r.1:ℚ)*(#r.2:ℚ))*Nat.choose (#r.1+#r.2) #r.1)*(#U).factorial=
  ((#E).factorial)*(#U).factorial:=by
  calc _ = ((∑ σ∈goodS,((fiber σ).card:ℚ))*(#U).factorial)*((#r.1:ℚ)*(#r.2:ℚ))*Nat.choose (#r.1+#r.2) #r.1:=by ring
    _ = (#E).factorial*((#r.1:ℚ)*((#r.1 - 1).factorial:ℚ))*((#r.2:ℚ)*((#r.2 - 1).factorial:ℚ))*Nat.choose (#r.1+#r.2) #r.1:=by
          rw[hj];push_cast;ring
    _ = (#E).factorial*((Nat.choose (#r.1+#r.2) #r.1:ℚ)*(#r.1).factorial*(#r.2).factorial):=by
          rw[hl,hn];ring
    _ = (#E).factorial*(#U).factorial:=by rw[ho]
 exact mul_right_cancel₀ hi.ne' (by calc
   (∑ x∈goodS,((fiber x).card:ℚ))*(#r.1:ℚ)*(#r.2:ℚ)*Nat.choose (#r.1+#r.2) #r.1*(#U).factorial
     =(∑ σ∈goodS,((fiber σ).card:ℚ))*((#r.1:ℚ)*(#r.2:ℚ))*Nat.choose (#r.1+#r.2) #r.1*(#U).factorial:=by ring
   _ = (#E).factorial*(#U).factorial:=hp)
set_option maxHeartbeats 400000 in
lemma z33 {α:Type*} [DecidableEq α] (E:Finset α) (F:Finset (SRow α))
 (hsub:∀ r' ∈F,r'.1⊆E∧r'.2⊆E∧Disjoint r'.1 r'.2)
 (hcross:z4 F)
 (r:SRow α) (hrF:r∈F) (s t:α) (hs:s∈r.1) (ht:t∈r.2)
 (σ:(r.1∪r.2:Finset α) ≃ Fin #(r.1∪r.2))
 (hts:(σ ⟨t,Finset.mem_union_right _ ht⟩).val<(σ ⟨s,Finset.mem_union_left _ hs⟩).val)
 (hPσ:∀ x∈r.1.erase s,∀ (hx:x∈r.1∪r.2),(σ ⟨x,hx⟩).val<(σ ⟨t,Finset.mem_union_right _ ht⟩).val)
 (hQσ:∀ y∈r.2.erase t,∀ (hy:y∈r.1∪r.2),(σ ⟨s,Finset.mem_union_left _ hs⟩).val<(σ ⟨y,hy⟩).val)
 (nestFlag:SRow α→ Bool) (B:ℚ) (hB0:0≤ B)
 (hB:∀ r' ∈F,r' ≠ r→ r'.1∩r.2={t}→ r'.2∩r.1={s}→
  let SP:=r'.1\(r.1∪r.2);let SQ:=r'.2\(r.1∪r.2)
  (SP∪SQ).Nonempty→
  z18 #r.1 #r.2 #SP #SQ+
   (if nestFlag r' =true then
    (1 / 2:ℚ)*z18 #r.1 #r.2 #SP #SQ*
     ((#SP:ℚ)*(#SQ:ℚ) / (((#r.1+#SP:ℕ):ℚ)*((#r.2+#SQ:ℕ):ℚ)))
   else 0)≤ B) :
 let U:=r.1∪r.2
 have c:U⊆E:=union_subset (hsub r hrF).1 (hsub r hrF).2.1
 let agrees:(E ≃ Fin #E)→ Prop:=fun π=>
  ∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ u).val<(σ v).val
 let nonint:=F.filter fun r' =>r' ≠ r∧(r'.1\U∪r'.2\U).Nonempty
 let Ω:=Finset.univ.filter agrees
 ((Ω.filter fun π=>∃ r' ∈nonint,z1d π r').card:ℚ)+
  (1 / 2:ℚ)* ∑ r' ∈nonint.filter (fun r' =>nestFlag r' =true),
   ((Ω.filter fun π=>z2d π r r').card:ℚ)≤
 B*(Ω.card:ℚ):=by
 intro U c agrees nonint Ω;have hd:Disjoint r.1 r.2:=(hsub r hrF).2.2;have d:#U=#r.1+#r.2:=card_union_of_disjoint hd
 let UL:=(r.1.erase s)∪{t}
 let UR:={s}∪(r.2.erase t)
 have f:Disjoint UL UR:=by
  rw[Finset.disjoint_union_left];constructor
  · rw[Finset.disjoint_union_right];exact ⟨disjoint_left.mpr fun x hx hy=>(mem_erase.mp hx).1 (mem_singleton.mp hy),
     Disjoint.mono (erase_subset _ _) (erase_subset _ _) hd⟩
  · rw[Finset.disjoint_union_right];exact ⟨Finset.disjoint_singleton.mpr (fun h=>disjoint_right.mp hd ht (h ▸ hs)),
     Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)⟩
 have j:UL∪UR=U:=by
  ext x;simp only[UL,UR,U,mem_union,mem_erase,mem_singleton]
  constructor
  · rintro ((⟨_,hx⟩ | rfl) | (rfl | ⟨_,hx⟩))
    · exact Or.inl hx
    · exact Or.inr ht
    · exact Or.inl hs
    · exact Or.inr hx
  · rintro (hx | hx)
    · by_cases h:x=s;exact Or.inr (Or.inl h);exact Or.inl (Or.inl ⟨h,hx⟩)
    · by_cases h:x=t;exact Or.inl (Or.inr h);exact Or.inr (Or.inr ⟨h,hx⟩)
 have l:#UL=#r.1:=by
  have n:t∉r.1.erase s:=fun h=>disjoint_left.mp hd (Finset.mem_of_mem_erase h) ht
  rw[show UL=insert t (r.1.erase s) by ext x;simp[UL],card_insert_of_notMem n,card_erase_of_mem hs]
  have:=card_pos.mpr ⟨s,hs⟩;omega
 have o:#UR=#r.2:=by
  have p:s∉r.2.erase t:=fun h=>disjoint_right.mp hd (Finset.mem_of_mem_erase h) hs
  rw[show UR=insert s (r.2.erase t) by ext x;simp[UR],card_insert_of_notMem p,card_erase_of_mem ht]
  have:=card_pos.mpr ⟨t,ht⟩;omega
 let σ':(UL∪UR:Finset α) ≃ Fin #(UL∪UR):=
  (Equiv.setCongr (congrArg (fun S:Finset α=>(S:Set α)) j)).trans (σ.trans (Fin.castOrderIso (congrArg Finset.card j.symm)).toEquiv)
 have hσ'_sep:∀ x∈UL,∀ y∈UR,∀ (hx:x∈UL∪UR) (hy:y∈UL∪UR),(σ' ⟨x,hx⟩).val<(σ' ⟨y,hy⟩).val:=by
  intro x hx y hy hx' hy';have q:x∈U:=j ▸ hx';have hh:y∈U:=j ▸ hy';change (σ ⟨x,q⟩).val<(σ ⟨y,hh⟩).val;rcases mem_union.mp hx with hxP | hxt <;> rcases mem_union.mp hy with hys | hyQ
  · have h1:=hPσ x hxP q
    have:(⟨y,hh⟩:U)=⟨s,Finset.mem_union_left _ hs⟩:=Subtype.ext (mem_singleton.mp hys)
    rw[this];exact lt_trans h1 hts
  · exact lt_trans (hPσ x hxP q) (lt_trans hts (hQσ y hyQ hh))
  · have hj:(⟨x,q⟩:U)=⟨t,Finset.mem_union_right _ ht⟩:=Subtype.ext (mem_singleton.mp hxt);have hl:(⟨y,hh⟩:U)=⟨s,Finset.mem_union_left _ hs⟩:=Subtype.ext (mem_singleton.mp hys);rw[hj,hl];exact hts
  · have hj:(⟨x,q⟩:U)=⟨t,Finset.mem_union_right _ ht⟩:=Subtype.ext (mem_singleton.mp hxt);rw[hj];exact lt_trans hts (hQσ y hyQ hh)
 let compat:=nonint.filter fun r' =>r'.1∩r.2={t}∧r'.2∩r.1={s}
 have ho:∀ π∈Ω,∀ r' ∈nonint,z1d π r' → r' ∈compat:=fun π hπ r' hr' hsep=>by
  have hp:=(mem_filter.mp hr');have hq:=(mem_filter.mp hπ).2;have himg_π:z1e π r s t:=⟨hs,ht,c (Finset.mem_union_left _ hs),c (Finset.mem_union_right _ ht),
   (hq _ _).mpr hts,fun x hx hxE=>(hq ⟨x,Finset.mem_union_left _ (Finset.mem_of_mem_erase hx)⟩ _).mpr (hPσ x hx _),
   fun y hy hyE=>(hq _ ⟨y,Finset.mem_union_right _ (Finset.mem_of_mem_erase hy)⟩).mpr (hQσ y hy _)⟩
  have hc:=hcross r' hp.1 r hrF hp.2.1
  have hz:=z23 (hsub r hrF).1 (hsub r hrF).2.1 (hsub r' hp.1).1 (hsub r' hp.1).2.1 himg_π hsep hc.1 (by simpa[inter_comm] using hc.2)
  exact mem_filter.mpr ⟨hr',hz⟩
 have haa:∀ π∈Ω,∀ r' ∈nonint,z2d π r r' → r' ∈compat:=fun π hπ r' hr' hnest=>by
  have hp:=mem_filter.mp hr';have hq:=(mem_filter.mp hπ).2;rcases hnest with ⟨s0,t0,s',t',hs0E,ht0E,hs'E,ht'E,himg0,himg',htlt,hslt⟩
  have hs0:s0=s:=by
   by_contra hne
   have h1:=(hq ⟨t0,Finset.mem_union_right _ himg0.2.1⟩ ⟨s0,Finset.mem_union_left _ himg0.1⟩).mp himg0.2.2.2.2.1;have h2:=hPσ s0 (mem_erase.mpr ⟨hne,himg0.1⟩) (Finset.mem_union_left _ himg0.1);by_cases ht0:t0=t
   · have he:(⟨t0,Finset.mem_union_right _ himg0.2.1⟩:U)=⟨t,Finset.mem_union_right _ ht⟩:=Subtype.ext ht0;rw[he] at h1;exact (lt_asymm h1 h2)
   · have h3:=hQσ t0 (mem_erase.mpr ⟨ht0,himg0.2.1⟩) (Finset.mem_union_right _ himg0.2.1);exact lt_asymm (lt_trans h1 h2) (lt_trans hts h3)
  have ht0:t0=t:=by
   by_contra hne
   have h1:=(hq ⟨t0,Finset.mem_union_right _ himg0.2.1⟩ ⟨s0,Finset.mem_union_left _ himg0.1⟩).mp himg0.2.2.2.2.1;have he:(⟨s0,Finset.mem_union_left _ himg0.1⟩:U)=⟨s,Finset.mem_union_left _ hs⟩:=Subtype.ext hs0;rw[he] at h1;have h2:=hQσ t0 (mem_erase.mpr ⟨hne,himg0.2.1⟩) (Finset.mem_union_right _ himg0.2.1);exact lt_asymm h1 h2
  have hs0':(⟨s0,hs0E⟩:E)=⟨s,c (Finset.mem_union_left _ hs)⟩:=Subtype.ext hs0;have ht0':(⟨t0,ht0E⟩:E)=⟨t,c (Finset.mem_union_right _ ht)⟩:=Subtype.ext ht0;rw[hs0'] at hslt;rw[ht0'] at htlt;have ⟨hc1,hc2⟩:=hcross r' hp.1 r hrF hp.2.1
  have haf:s' ∉U:=fun hU=>by
   rcases mem_union.mp hU with hP | hQ
   · by_cases h:s' =s
     · have he:(⟨s',hs'E⟩:E)=⟨s,c (Finset.mem_union_left _ hs)⟩:=Subtype.ext h;exact lt_irrefl _ (he ▸ hslt)
     · have h1:=(hq ⟨s',hU⟩ ⟨t,Finset.mem_union_right _ ht⟩).mpr (hPσ s' (mem_erase.mpr ⟨h,hP⟩) hU);exact lt_asymm himg'.2.2.2.2.1 (lt_trans h1 htlt)
   · by_cases h:s' =t
     · have he:(⟨s',hs'E⟩:E)=⟨t,c (Finset.mem_union_right _ ht)⟩:=Subtype.ext h;exact lt_asymm himg'.2.2.2.2.1 (he ▸ htlt)
     · have h1:=(hq ⟨s,Finset.mem_union_left _ hs⟩ ⟨s',hU⟩).mpr (hQσ s' (mem_erase.mpr ⟨h,hQ⟩) hU);exact lt_asymm h1 hslt
  have hag:t' ∉U:=fun hU=>by
   rcases mem_union.mp hU with hP | hQ
   · by_cases h:t' =s
     · have he:(⟨t',ht'E⟩:E)=⟨s,c (Finset.mem_union_left _ hs)⟩:=Subtype.ext h;exact lt_asymm himg'.2.2.2.2.1 (he ▸ hslt)
     · have h1:=(hq ⟨t',hU⟩ ⟨t,Finset.mem_union_right _ ht⟩).mpr (hPσ t' (mem_erase.mpr ⟨h,hP⟩) hU);exact lt_asymm h1 htlt
   · by_cases h:t' =t
     · have he:(⟨t',ht'E⟩:E)=⟨t,c (Finset.mem_union_right _ ht)⟩:=Subtype.ext h;exact lt_irrefl _ (he ▸ htlt)
     · have h1:=(hq ⟨s,Finset.mem_union_left _ hs⟩ ⟨t',hU⟩).mpr (hQσ t' (mem_erase.mpr ⟨h,hQ⟩) hU);exact lt_asymm himg'.2.2.2.2.1 (lt_trans hslt h1)
  have hπ_s':∀ y∈r'.1∩r.2,y=t:=fun y hy=>by
   have ⟨hy1',hy2⟩:=mem_inter.mp hy
   by_contra hyt
   have hys':y≠ s':=fun h=>haf (h ▸ Finset.mem_union_right _ hy2);have h1':=himg'.2.2.2.2.2.1 y (mem_erase.mpr ⟨hys',hy1' ⟩) ((hsub r' hp.1).1 hy1');have h2':=(hq ⟨s,Finset.mem_union_left _ hs⟩ ⟨y,Finset.mem_union_right _ hy2⟩).mpr (hQσ y (mem_erase.mpr ⟨hyt,hy2⟩) _);exact lt_asymm himg'.2.2.2.2.1 (lt_trans (lt_trans hslt h2') h1')
  have hπ_t':∀ x∈r.1∩r'.2,x=s:=fun x hx=>by
   have ⟨hx1,hx2' ⟩:=mem_inter.mp hx
   by_contra hxs
   have hxt':x≠ t':=fun h=>hag (h ▸ Finset.mem_union_left _ hx1);have h1':=himg'.2.2.2.2.2.2 x (mem_erase.mpr ⟨hxt',hx2' ⟩) ((hsub r' hp.1).2.1 hx2');have h2':=(hq ⟨x,Finset.mem_union_left _ hx1⟩ ⟨t,Finset.mem_union_right _ ht⟩).mpr (hPσ x (mem_erase.mpr ⟨hxs,hx1⟩) _);exact lt_asymm himg'.2.2.2.2.1 (lt_trans h1' (lt_trans h2' htlt))
  rcases hc1 with ⟨y0,hy0⟩;rcases hc2 with ⟨x0,hx0⟩;refine mem_filter.mpr ⟨hr',
   Finset.eq_singleton_iff_unique_mem.mpr ⟨hπ_s' y0 hy0 ▸ hy0,hπ_s' ⟩,
   Finset.eq_singleton_iff_unique_mem.mpr ⟨by rw[inter_comm];exact hπ_t' x0 hx0 ▸ hx0,
    fun x hx=>hπ_t' x (by rwa [inter_comm])⟩⟩
 have hal:∀ r' ∈compat,
  ((Ω.filter fun π=>z1d π r').card:ℚ)≤
  (Ω.card:ℚ)*(z18 #r.1 #r.2 #(r'.1\U) #(r'.2\U)*z6 (r'.1\U,r'.2\U)):=by
  intro r' hr';have ⟨hep,hP_int,hQ_int⟩:=mem_filter.mp hr';have ham:=(mem_filter.mp hep).1
  let SP:=r'.1\U;let SQ:=r'.2\U
  let WL:=UL∪SP;let WR:=UR∪SQ;let W:=WL∪WR
  have hdS:Disjoint SP SQ:=Disjoint.mono sdiff_subset sdiff_subset (hsub r' ham).2.2;have hao:Disjoint UL SP:=disjoint_left.mpr fun x hx hS=>(mem_sdiff.mp hS).2 (j ▸ Finset.mem_union_left _ hx);have hap:Disjoint UR SQ:=disjoint_left.mpr fun x hx hS=>(mem_sdiff.mp hS).2 (j ▸ Finset.mem_union_right _ hx);have haq:Disjoint UL SQ:=disjoint_left.mpr fun x hx hS=>(mem_sdiff.mp hS).2 (j ▸ Finset.mem_union_left _ hx);have har:Disjoint UR SP:=disjoint_left.mpr fun x hx hS=>(mem_sdiff.mp hS).2 (j ▸ Finset.mem_union_right _ hx)
  have hUW:UL∪UR⊆W:=fun x hx=>by
   rcases mem_union.mp hx with h | h
   · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
   · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
  have hWE:W⊆E:=by
   intro x hx;rcases mem_union.mp hx with h | h <;> rcases mem_union.mp h with h | h
   · exact c (j ▸ Finset.mem_union_left _ h)
   · exact (hsub r' ham).1 (mem_sdiff.mp h).1
   · exact c (j ▸ Finset.mem_union_right _ h)
   · exact (hsub r' ham).2.1 (mem_sdiff.mp h).1
  have hau:Ω.filter (fun π=>z1d π r')⊆
   Finset.univ.filter fun π:E ≃ Fin #E=>
    (∀ u v:(UL∪UR:Finset α),(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ' u).val<(σ' v).val)∧
    ∃ τ:W ≃ Fin #W,(∀ x∈WL,∀ y∈WR,∀ (hx:x∈W) (hy:y∈W),(τ ⟨x,hx⟩).val<(τ ⟨y,hy⟩).val)∧
     ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val:=by
   intro π hπ;have ⟨hπΩ,hsep⟩:=mem_filter.mp hπ;have hq:=(mem_filter.mp hπΩ).2;have hav:t∈r'.1:=(mem_inter.mp (hP_int ▸ Finset.mem_singleton_self t)).1;have haw:s∈r'.2:=(mem_inter.mp (hQ_int ▸ Finset.mem_singleton_self s)).1
   have hax:∀ x∈WL,∀ y∈WR,∀ (hx:x∈E) (hy:y∈E),(π ⟨x,hx⟩).val<(π ⟨y,hy⟩).val:=by
    intro x hx y hy hxE hyE;rcases mem_union.mp hx with q | hxS <;> rcases mem_union.mp hy with hh | hyS
    · exact (hq ⟨x,j ▸ Finset.mem_union_left _ q⟩ ⟨y,j ▸ Finset.mem_union_right _ hh⟩).mpr (hσ'_sep x q y hh (Finset.mem_union_left _ q) (Finset.mem_union_right _ hh))
    · have hay:(π ⟨x,hxE⟩).val≤(π ⟨t,c (Finset.mem_union_right _ ht)⟩).val:=by
       rcases mem_union.mp q with hxP | hxt
       · exact le_of_lt ((hq ⟨x,Finset.mem_union_left _ (Finset.mem_of_mem_erase hxP)⟩ _).mpr (hPσ x hxP _))
       · exact le_of_eq (congrArg (fun z:E=>(π z).val) (Subtype.ext (mem_singleton.mp hxt)))
      exact lt_of_le_of_lt hay (hsep t hav y (mem_sdiff.mp hyS).1 (c (Finset.mem_union_right _ ht)) hyE)
    · have haz:(π ⟨s,c (Finset.mem_union_left _ hs)⟩).val≤(π ⟨y,hyE⟩).val:=by
       rcases mem_union.mp hh with hys | hyQ
       · exact le_of_eq (congrArg (fun z:E=>(π z).val) (Subtype.ext (mem_singleton.mp hys).symm))
       · exact le_of_lt ((hq _ ⟨y,Finset.mem_union_right _ (Finset.mem_of_mem_erase hyQ)⟩).mpr (hQσ y hyQ _))
      exact lt_of_lt_of_le (hsep x (mem_sdiff.mp hxS).1 s haw hxE (c (Finset.mem_union_left _ hs))) haz
    · exact hsep x (mem_sdiff.mp hxS).1 y (mem_sdiff.mp hyS).1 hxE hyE
   let S:Finset (Fin #E):=W.attach.image fun w=>π ⟨w.1,hWE w.2⟩
   have hS:#S=#W:=by
    have hba:Function.Injective (fun w:W=>π ⟨w.1,hWE w.2⟩):=fun a b h=>Subtype.ext (congrArg (fun z:E=>z.1) (π.injective h));rw[card_image_of_injective _ hba,card_attach]
   let τ:W ≃ Fin #W:=
    {toFun:=fun w=>(S.orderIsoOfFin hS).symm ⟨π ⟨w.1,hWE w.2⟩,mem_image.mpr ⟨w,mem_attach _ _,rfl⟩⟩
     invFun:=fun k=>⟨(π.symm (S.orderIsoOfFin hS k).1).1,by
      rcases mem_image.mp (S.orderIsoOfFin hS k).2 with ⟨w,_,hw⟩
      have he:π.symm (S.orderIsoOfFin hS k).1=⟨w.1,hWE w.2⟩:=by apply π.injective;simpa using hw.symm
      rw[congrArg (fun z:E=>z.1) he];exact w.2⟩
     left_inv:=fun w=>by ext;simp
     right_inv:=fun k=>by apply (S.orderIsoOfFin hS).injective;ext;simp}
   have hτ_ord:∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val:=fun x y=>by
    have:=(S.orderIsoOfFin hS).lt_iff_lt (x:=τ x) (y:=τ y)
    simp only[τ,Equiv.coe_fn_mk,OrderIso.apply_symm_apply] at this;exact this
   refine mem_filter.mpr ⟨mem_univ _,fun u v=>hq ⟨u.1,j ▸ u.2⟩ ⟨v.1,j ▸ v.2⟩,
    τ,fun x hx y hy hxW hyW=>(hτ_ord ⟨x,hxW⟩ ⟨y,hyW⟩).mp (hax x hx y hy (hWE hxW) (hWE hyW)),hτ_ord⟩
  have hbb:=z27 E W (UL∪UR) hUW hWE σ'
   (fun τ=>∀ x∈WL,∀ y∈WR,∀ (hx:x∈W) (hy:y∈W),(τ ⟨x,hx⟩).val<(τ ⟨y,hy⟩).val)
  have hbc:=z28 UL UR SP SQ f hdS hao hap haq har σ' hσ'_sep false (by simp) (by simp)
  simp only[Bool.false_eq_true,↓reduceIte,IsEmpty.forall_iff,and_true] at hbc;have hΩc:(Ω.card:ℚ)*(#U).factorial=(#E).factorial:=z24 E U c σ
  have hbd:#WL=#r.1+#SP:=by rw[card_union_of_disjoint hao,l]
  have hbe:#WR=#r.2+#SQ:=by rw[card_union_of_disjoint hap,o]
  have hcW:#W=#r.1+#r.2+#SP+#SQ:=by
   have hdW:Disjoint WL WR:=by
    rw[Finset.disjoint_union_left];exact ⟨Finset.disjoint_union_right.mpr ⟨f,haq ⟩,Finset.disjoint_union_right.mpr ⟨har.symm,hdS⟩⟩
   rw[card_union_of_disjoint hdW,hbd,hbe];omega
  have hWfac_pos:(0:ℚ)<(#W).factorial:=by exact_mod_cast Nat.factorial_pos #W
  have hUfac_pos:(0:ℚ)<(#U).factorial:=by exact_mod_cast Nat.factorial_pos #U
  have hfacP_pos:(0:ℚ)<(#r.1).factorial:=by exact_mod_cast Nat.factorial_pos #r.1
  have hfacQ_pos:(0:ℚ)<(#r.2).factorial:=by exact_mod_cast Nat.factorial_pos #r.2
  have hbh:(Nat.choose (#r.1+#r.2) #r.1:ℚ)*(#r.1).factorial*(#r.2).factorial=(#U).factorial:=by
   have:=Nat.choose_mul_factorial_mul_factorial (show #r.1≤#r.1+#r.2 by omega)
   rw[show #r.1+#r.2 - #r.1=#r.2 by omega] at this;rw[d];exact_mod_cast this
  have hch2:(Nat.choose (#SP+#SQ) #SP:ℚ)*(#SP).factorial*(#SQ).factorial=(#SP+#SQ).factorial:=by
   have:=Nat.choose_mul_factorial_mul_factorial (show #SP≤#SP+#SQ by omega)
   rw[show #SP+#SQ - #SP=#SQ by omega] at this;exact_mod_cast this
  have hbi:(Nat.choose (#r.1+#r.2+#SP+#SQ) (#r.1+#SP):ℚ)*(#r.1+#SP).factorial*(#r.2+#SQ).factorial=(#W).factorial:=by
   have:=Nat.choose_mul_factorial_mul_factorial (show #r.1+#SP≤#r.1+#r.2+#SP+#SQ by omega)
   rw[show #r.1+#r.2+#SP+#SQ - (#r.1+#SP)=#r.2+#SQ by omega] at this;rw[hcW];exact_mod_cast this
  have hsub_card:((Ω.filter fun π=>z1d π r').card:ℚ)≤
   ((Finset.univ.filter fun π:E ≃ Fin #E=>
    (∀ u v:(UL∪UR:Finset α),(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ' u).val<(σ' v).val)∧
    ∃ τ:W ≃ Fin #W,(∀ x∈WL,∀ y∈WR,∀ (hx:x∈W) (hy:y∈W),(τ ⟨x,hx⟩).val<(τ ⟨y,hy⟩).val)∧
     ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val).card:ℚ):=by
   exact_mod_cast card_le_card hau
  have hbj:(0:ℚ)< Nat.choose (#r.1+#r.2+#SP+#SQ) (#r.1+#SP):=by exact_mod_cast Nat.choose_pos (by omega)
  have hbk:(0:ℚ)< Nat.choose (#SP+#SQ) #SP:=by exact_mod_cast Nat.choose_pos (by omega)
  have hbl:((#WL).factorial:ℚ)*(#WR).factorial*(#U).factorial=
   (#W).factorial*((#r.1).factorial*(#r.2).factorial)*
   (z18 #r.1 #r.2 #SP #SQ*z6 (SP,SQ)):=by
   rw[hbd,hbe];dsimp[z18,z6];field_simp[hbj.ne',hbk.ne']
   calc ((#r.1+#SP).factorial:ℚ)*(#r.2+#SQ).factorial*(#U).factorial*
         Nat.choose (#r.1+#r.2+#SP+#SQ) (#r.1+#SP)
       =((Nat.choose (#r.1+#r.2+#SP+#SQ) (#r.1+#SP):ℚ)*(#r.1+#SP).factorial*(#r.2+#SQ).factorial)*
         (#U).factorial:=by ring
     _ = (#W).factorial*((Nat.choose (#r.1+#r.2) #r.1:ℚ)*(#r.1).factorial*(#r.2).factorial):=by
         rw[hbi,hbh]
     _ = (#W).factorial*(#r.1).factorial*(#r.2).factorial*Nat.choose (#r.1+#r.2) #r.1:=by ring
  have hbm:((Finset.univ.filter fun π:E ≃ Fin #E=>
   (∀ u v:(UL∪UR:Finset α),(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ' u).val<(σ' v).val)∧
   ∃ τ:W ≃ Fin #W,(∀ x∈WL,∀ y∈WR,∀ (hx:x∈W) (hy:y∈W),(τ ⟨x,hx⟩).val<(τ ⟨y,hy⟩).val)∧
    ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val).card:ℚ)=
   (Ω.card:ℚ)*(z18 #r.1 #r.2 #SP #SQ*z6 (SP,SQ)):=by
   have hbn:(0:ℚ)<(#W).factorial*(#U).factorial*((#r.1).factorial*(#r.2).factorial):=by positivity
   apply mul_right_cancel₀ hbn.ne'
   calc _ = (((Finset.univ.filter _).card:ℚ)*(#W).factorial)*((#r.1).factorial*(#r.2).factorial)*(#U).factorial:=by ring
     _ = (#E).factorial*(((Finset.univ.filter _).card:ℚ)*((#UL).factorial*(#UR).factorial))*(#U).factorial:=by
           rw[hbb,l,o];ring
     _ = (#E).factorial*((#WL).factorial*(#WR).factorial*(#U).factorial):=by rw[hbc];ring
     _ = ((#E).factorial)*((#W).factorial*((#r.1).factorial*(#r.2).factorial)*(z18 #r.1 #r.2 #SP #SQ*z6 (SP,SQ))):=by
           rw[hbl]
     _ = (Ω.card:ℚ)*(z18 #r.1 #r.2 #SP #SQ*z6 (SP,SQ))*((#W).factorial*(#U).factorial*((#r.1).factorial*(#r.2).factorial)):=by
           rw[← hΩc];ring
  linarith
 have hbo:∀ r' ∈compat,nestFlag r' =true→
  ((Ω.filter fun π=>z2d π r r').card:ℚ)≤
  (Ω.card:ℚ)*(z18 #r.1 #r.2 #(r'.1\U) #(r'.2\U)*
   ((#(r'.1\U):ℚ)*(#(r'.2\U):ℚ) / (((#r.1+#(r'.1\U):ℕ):ℚ)*((#r.2+#(r'.2\U):ℕ):ℚ)))*
   z6 (r'.1\U,r'.2\U)):=by
  intro r' hr' _;by_cases hes:(r'.1\U).Nonempty∧(r'.2\U).Nonempty
  · have ⟨hep,hP_int,hQ_int⟩:=mem_filter.mp hr';have ham:=(mem_filter.mp hep).1
    let SP:=r'.1\U;let SQ:=r'.2\U
    let WL:=UL∪SP;let WR:=UR∪SQ;let W:=WL∪WR
    have hdS:Disjoint SP SQ:=Disjoint.mono sdiff_subset sdiff_subset (hsub r' ham).2.2;have hao:Disjoint UL SP:=disjoint_left.mpr fun x hx hS=>(mem_sdiff.mp hS).2 (j ▸ Finset.mem_union_left _ hx);have hap:Disjoint UR SQ:=disjoint_left.mpr fun x hx hS=>(mem_sdiff.mp hS).2 (j ▸ Finset.mem_union_right _ hx);have haq:Disjoint UL SQ:=disjoint_left.mpr fun x hx hS=>(mem_sdiff.mp hS).2 (j ▸ Finset.mem_union_left _ hx);have har:Disjoint UR SP:=disjoint_left.mpr fun x hx hS=>(mem_sdiff.mp hS).2 (j ▸ Finset.mem_union_right _ hx)
    have hUW:UL∪UR⊆W:=fun x hx=>by
     rcases mem_union.mp hx with h | h
     · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
     · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    have hWE:W⊆E:=by
     intro x hx;rcases mem_union.mp hx with h | h <;> rcases mem_union.mp h with h | h
     · exact c (j ▸ Finset.mem_union_left _ h)
     · exact (hsub r' ham).1 (mem_sdiff.mp h).1
     · exact c (j ▸ Finset.mem_union_right _ h)
     · exact (hsub r' ham).2.1 (mem_sdiff.mp h).1
    let Pnest:(W ≃ Fin #W)→ Prop:=fun τ=>
     (∀ x∈WL,∀ y∈WR,∀ (hx:x∈W) (hy:y∈W),(τ ⟨x,hx⟩).val<(τ ⟨y,hy⟩).val)∧
     (∃ x∈SP,∀ (hx:x∈W),(τ ⟨x,hx⟩).val=#WL - 1)∧
     (∃ y∈SQ,∀ (hy:y∈W),(τ ⟨y,hy⟩).val=#WL)
    have hbp:(Ω.filter fun π=>z2d π r r').card≤
     (Finset.univ.filter fun π:E ≃ Fin #E=>
      (∀ u v:(UL∪UR:Finset α),(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ' u).val<(σ' v).val)∧
      ∃ τ:W ≃ Fin #W,Pnest τ∧
       ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val).card:=by
     let swapNest:(E ≃ Fin #E)→(E ≃ Fin #E):=fun π=>
      if h:∃ s',∃ t',∃ (hs'E:s' ∈E) (ht'E:t' ∈E),z1e π r' s' t' ∧
       (π ⟨t,c (Finset.mem_union_right _ ht)⟩).val<(π ⟨t',ht'E⟩).val∧
       (π ⟨s',hs'E⟩).val<(π ⟨s,c (Finset.mem_union_left _ hs)⟩).val then
       π.trans (Equiv.swap (π ⟨h.choose,h.choose_spec.choose_spec.choose⟩) (π ⟨h.choose_spec.choose,h.choose_spec.choose_spec.choose_spec.choose⟩))
      else π
     have hbq:∀ (π:E ≃ Fin #E) s' t' (hs'E:s' ∈E) (ht'E:t' ∈E),z1e π r' s' t' →
      ∀ s2 t2 (hs2E:s2∈E) (ht2E:t2∈E),z1e π r' s2 t2→ s' =s2∧t' =t2:=by
      intro π s' t' _ _ h1 s2 t2 _ _ h2
      constructor
      · by_contra hne;have ha:=h1.2.2.2.2.2.1 s2 (mem_erase.mpr ⟨Ne.symm hne,h2.1⟩) ((hsub r' ham).1 h2.1);have hb:=h2.2.2.2.2.2.1 s' (mem_erase.mpr ⟨hne,h1.1⟩) ((hsub r' ham).1 h1.1);exact lt_asymm (lt_trans ha h1.2.2.2.2.1) (lt_trans hb h2.2.2.2.2.1)
      · by_contra hne;have ha:=h1.2.2.2.2.2.2 t2 (mem_erase.mpr ⟨Ne.symm hne,h2.2.1⟩) ((hsub r' ham).2.1 h2.2.1);have hb:=h2.2.2.2.2.2.2 t' (mem_erase.mpr ⟨hne,h1.2.1⟩) ((hsub r' ham).2.1 h1.2.1);exact lt_asymm (lt_trans h1.2.2.2.2.1 ha) (lt_trans h2.2.2.2.2.1 hb)
     have hbr:∀ π∈Ω,z2d π r r' →
      ∃ s',∃ t',∃ (hs'E:s' ∈E) (ht'E:t' ∈E),z1e π r' s' t' ∧
       (π ⟨t,c (Finset.mem_union_right _ ht)⟩).val<(π ⟨t',ht'E⟩).val∧
       (π ⟨s',hs'E⟩).val<(π ⟨s,c (Finset.mem_union_left _ hs)⟩).val:=by
      intro π hπ hnest;have hq:=(mem_filter.mp hπ).2;rcases hnest with ⟨s0,t0,s',t',hs0E,ht0E,hs'E,ht'E,himg0,himg',htlt,hslt⟩
      have hs0:s0=s:=by
       by_contra hne
       have h1:=(hq ⟨t0,Finset.mem_union_right _ himg0.2.1⟩ ⟨s0,Finset.mem_union_left _ himg0.1⟩).mp himg0.2.2.2.2.1;have h2:=hPσ s0 (mem_erase.mpr ⟨hne,himg0.1⟩) (Finset.mem_union_left _ himg0.1);by_cases ht0:t0=t
       · have he:(⟨t0,Finset.mem_union_right _ himg0.2.1⟩:U)=⟨t,Finset.mem_union_right _ ht⟩:=Subtype.ext ht0;rw[he] at h1;omega
       · have:=hQσ t0 (mem_erase.mpr ⟨ht0,himg0.2.1⟩) (Finset.mem_union_right _ himg0.2.1);omega
      have ht0:t0=t:=by
       by_contra hne
       have h1:=(hq ⟨t0,Finset.mem_union_right _ himg0.2.1⟩ ⟨s0,Finset.mem_union_left _ himg0.1⟩).mp himg0.2.2.2.2.1;have he:(⟨s0,Finset.mem_union_left _ himg0.1⟩:U)=⟨s,Finset.mem_union_left _ hs⟩:=Subtype.ext hs0;rw[he] at h1
       have:=hQσ t0 (mem_erase.mpr ⟨hne,himg0.2.1⟩) (Finset.mem_union_right _ himg0.2.1);omega
      exact ⟨s',t',hs'E,ht'E,himg',by rwa [show (⟨t,_⟩:E)=⟨t0,ht0E⟩ from Subtype.ext ht0.symm],
       by rwa [show (⟨s,_⟩:E)=⟨s0,hs0E⟩ from Subtype.ext hs0.symm]⟩
     have hbs:∀ (π:E ≃ Fin #E),π∈Ω→∀ s' t' (hs'E:s' ∈E) (ht'E:t' ∈E),z1e π r' s' t' →
      (π ⟨t,c (Finset.mem_union_right _ ht)⟩).val<(π ⟨t',ht'E⟩).val→
      (π ⟨s',hs'E⟩).val<(π ⟨s,c (Finset.mem_union_left _ hs)⟩).val→
      s' ∈SP∧t' ∈SQ:=fun π hπΩ s' t' hs'E ht'E himg' htlt hslt=>by
      have hq:=(mem_filter.mp hπΩ).2
      constructor
      · exact mem_sdiff.mpr ⟨himg'.1,fun hU=>by
         rcases mem_union.mp hU with hP | hQ
         · by_cases h:s' =s
           · have he:(⟨s',hs'E⟩:E)=⟨s,c (Finset.mem_union_left _ hs)⟩:=Subtype.ext h;exact lt_irrefl _ (he ▸ hslt)
           · have h1:=(hq ⟨s',hU⟩ ⟨t,Finset.mem_union_right _ ht⟩).mpr (hPσ s' (mem_erase.mpr ⟨h,hP⟩) hU);exact lt_asymm himg'.2.2.2.2.1 (lt_trans h1 htlt)
         · by_cases h:s' =t
           · have he:(⟨s',hs'E⟩:E)=⟨t,c (Finset.mem_union_right _ ht)⟩:=Subtype.ext h;exact lt_asymm himg'.2.2.2.2.1 (he ▸ htlt)
           · have h1:=(hq ⟨s,Finset.mem_union_left _ hs⟩ ⟨s',hU⟩).mpr (hQσ s' (mem_erase.mpr ⟨h,hQ⟩) hU);exact lt_asymm h1 hslt⟩
      · exact mem_sdiff.mpr ⟨himg'.2.1,fun hU=>by
         rcases mem_union.mp hU with hP | hQ
         · by_cases h:t' =s
           · have he:(⟨t',ht'E⟩:E)=⟨s,c (Finset.mem_union_left _ hs)⟩:=Subtype.ext h;exact lt_asymm himg'.2.2.2.2.1 (he ▸ hslt)
           · have h1:=(hq ⟨t',hU⟩ ⟨t,Finset.mem_union_right _ ht⟩).mpr (hPσ t' (mem_erase.mpr ⟨h,hP⟩) hU);exact lt_asymm h1 htlt
         · by_cases h:t' =t
           · have he:(⟨t',ht'E⟩:E)=⟨t,c (Finset.mem_union_right _ ht)⟩:=Subtype.ext h;exact lt_irrefl _ (he ▸ htlt)
           · have h1:=(hq ⟨s,Finset.mem_union_left _ hs⟩ ⟨t',hU⟩).mpr (hQσ t' (mem_erase.mpr ⟨h,hQ⟩) hU);exact lt_asymm himg'.2.2.2.2.1 (lt_trans hslt h1)⟩
     refine Finset.card_le_card_of_injOn swapNest ?_ ?_
     · intro π hπ
       have ⟨hπΩ,hnest⟩:=mem_filter.mp hπ;have hq:=(mem_filter.mp hπΩ).2;have hex:=hbr π hπΩ hnest;rcases hex with ⟨s',t',hs'E,ht'E,himg',htlt,hslt⟩;have ⟨hdu,hdv⟩:=hbs π hπΩ s' t' hs'E ht'E himg' htlt hslt
       let π':=π.trans (Equiv.swap (π ⟨s',hs'E⟩) (π ⟨t',ht'E⟩))
       have hbu:swapNest π=π':=by
        dsimp[swapNest];rw[dif_pos ⟨s',t',hs'E,ht'E,himg',htlt,hslt⟩];have hbv:∃ s',∃ t',∃ (hs'E:s' ∈E) (ht'E:t' ∈E),z1e π r' s' t' ∧
         (π ⟨t,c (Finset.mem_union_right _ ht)⟩).val<(π ⟨t',ht'E⟩).val∧
         (π ⟨s',hs'E⟩).val<(π ⟨s,c (Finset.mem_union_left _ hs)⟩).val:=
         ⟨s',t',hs'E,ht'E,himg',htlt,hslt⟩
        have hs0:=hbv.choose_spec.choose_spec.choose;have ht0:=hbv.choose_spec.choose_spec.choose_spec.choose;have hi0:=hbv.choose_spec.choose_spec.choose_spec.choose_spec.1;have ⟨he1,he2⟩:=hbq π hbv.choose hbv.choose_spec.choose hs0 ht0 hi0 s' t' hs'E ht'E himg';ext x;dsimp[π'];have e1:(⟨hbv.choose,hs0⟩:E)=⟨s',hs'E⟩:=Subtype.ext he1;have e2:(⟨hbv.choose_spec.choose,ht0⟩:E)=⟨t',ht'E⟩:=Subtype.ext he2
        exact congrArg Fin.val (by
         change Equiv.swap (π ⟨hbv.choose,hs0⟩) (π ⟨hbv.choose_spec.choose,ht0⟩) (π x)=_;rw[e1,e2])
       rw[hbu];have hbx:∀ u∈U,u≠ s':=fun u hu h=>(mem_sdiff.mp hdu).2 (h ▸ hu);have hby:∀ u∈U,u≠ t':=fun u hu h=>(mem_sdiff.mp hdv).2 (h ▸ hu)
       have hπ'_U:∀ u (hu:u∈U),π' ⟨u,c hu⟩=π ⟨u,c hu⟩:=fun u hu=>by
        dsimp[π'];exact Equiv.swap_apply_of_ne_of_ne (fun h=>hbx u hu (congrArg (fun z:E=>z.1) (π.injective h)))
         (fun h=>hby u hu (congrArg (fun z:E=>z.1) (π.injective h)))
       have hπ'_s':π' ⟨s',hs'E⟩=π ⟨t',ht'E⟩:=by dsimp[π'];exact Equiv.swap_apply_left _ _
       have hπ'_t':π' ⟨t',ht'E⟩=π ⟨s',hs'E⟩:=by dsimp[π'];exact Equiv.swap_apply_right _ _
       have hax:∀ x∈WL,∀ y∈WR,∀ (hx:x∈E) (hy:y∈E),(π' ⟨x,hx⟩).val<(π' ⟨y,hy⟩).val:=by
        intro x hx y hy hxE hyE;rcases mem_union.mp hx with q | hxS <;> rcases mem_union.mp hy with hh | hyS
        · rw[hπ'_U x (j ▸ Finset.mem_union_left _ q),hπ'_U y (j ▸ Finset.mem_union_right _ hh)];exact (hq ⟨x,j ▸ Finset.mem_union_left _ q⟩ ⟨y,j ▸ Finset.mem_union_right _ hh⟩).mpr
           (hσ'_sep x q y hh (Finset.mem_union_left _ q) (Finset.mem_union_right _ hh))
        · have hay:(π' ⟨x,hxE⟩).val≤(π ⟨t,c (Finset.mem_union_right _ ht)⟩).val:=by
           rw[hπ'_U x (j ▸ Finset.mem_union_left _ q)];rcases mem_union.mp q with hxP | hxt
           · exact le_of_lt ((hq ⟨x,j ▸ Finset.mem_union_left _ q⟩ ⟨t,Finset.mem_union_right _ ht⟩).mpr (hPσ x hxP (Finset.mem_union_left _ (Finset.mem_of_mem_erase hxP))))
           · exact le_of_eq (congrArg (fun z:E=>(π z).val) (Subtype.ext (mem_singleton.mp hxt)))
          by_cases hyt:y=t'
          · rw[show (⟨y,hyE⟩:E)=⟨t',ht'E⟩ from Subtype.ext hyt,hπ'_t'];exact lt_of_le_of_lt hay (lt_trans htlt himg'.2.2.2.2.1)
          · have hbz:π ⟨y,hyE⟩≠π ⟨s',hs'E⟩:=fun h=>by
             have he:y=s':=congrArg (fun z:E=>z.1) (π.injective h);exact disjoint_right.mp (hsub r' ham).2.2 (mem_sdiff.mp hyS).1 (he ▸ himg'.1)
            have hca:π ⟨y,hyE⟩≠π ⟨t',ht'E⟩:=fun h=>hyt (congrArg (fun z:E=>z.1) (π.injective h))
            have:π' ⟨y,hyE⟩=π ⟨y,hyE⟩:=Equiv.swap_apply_of_ne_of_ne hbz hca
            rw[this];exact lt_of_le_of_lt hay (lt_trans htlt (lt_trans himg'.2.2.2.2.1 (himg'.2.2.2.2.2.2 y (mem_erase.mpr ⟨hyt,(mem_sdiff.mp hyS).1⟩) hyE)))
        · have haz:(π ⟨s,c (Finset.mem_union_left _ hs)⟩).val≤(π' ⟨y,hyE⟩).val:=by
           rw[hπ'_U y (j ▸ Finset.mem_union_right _ hh)];rcases mem_union.mp hh with hys | hyQ
           · exact le_of_eq (congrArg (fun z:E=>(π z).val) (Subtype.ext (mem_singleton.mp hys).symm))
           · exact le_of_lt ((hq ⟨s,Finset.mem_union_left _ hs⟩ ⟨y,Finset.mem_union_right _ (Finset.mem_of_mem_erase hyQ)⟩).mpr (hQσ y hyQ (Finset.mem_union_right _ (Finset.mem_of_mem_erase hyQ))))
          by_cases hxs:x=s'
          · rw[show (⟨x,hxE⟩:E)=⟨s',hs'E⟩ from Subtype.ext hxs,hπ'_s'];exact lt_of_lt_of_le (lt_trans himg'.2.2.2.2.1 hslt) haz
          · have hbz:π ⟨x,hxE⟩≠π ⟨s',hs'E⟩:=fun h=>hxs (congrArg (fun z:E=>z.1) (π.injective h))
            have hca:π ⟨x,hxE⟩≠π ⟨t',ht'E⟩:=fun h=>by
             have he:x=t':=congrArg (fun z:E=>z.1) (π.injective h);exact disjoint_left.mp (hsub r' ham).2.2 (mem_sdiff.mp hxS).1 (he ▸ himg'.2.1)
            have:π' ⟨x,hxE⟩=π ⟨x,hxE⟩:=Equiv.swap_apply_of_ne_of_ne hbz hca
            rw[this];exact lt_of_lt_of_le (lt_trans (himg'.2.2.2.2.2.1 x (mem_erase.mpr ⟨hxs,(mem_sdiff.mp hxS).1⟩) hxE) (lt_trans himg'.2.2.2.2.1 hslt)) haz
        · by_cases hxs:x=s' <;> by_cases hyt:y=t'
          · rw[show (⟨x,hxE⟩:E)=⟨s',hs'E⟩ from Subtype.ext hxs,show (⟨y,hyE⟩:E)=⟨t',ht'E⟩ from Subtype.ext hyt,hπ'_s',hπ'_t'];exact himg'.2.2.2.2.1
          · have hbz:π ⟨y,hyE⟩≠π ⟨s',hs'E⟩:=fun h=>by
             have he:y=s':=congrArg (fun z:E=>z.1) (π.injective h);exact disjoint_right.mp (hsub r' ham).2.2 (mem_sdiff.mp hyS).1 (he ▸ himg'.1)
            have hca:π ⟨y,hyE⟩≠π ⟨t',ht'E⟩:=fun h=>hyt (congrArg (fun z:E=>z.1) (π.injective h));rw[show (⟨x,hxE⟩:E)=⟨s',hs'E⟩ from Subtype.ext hxs,hπ'_s',show π' ⟨y,hyE⟩=π ⟨y,hyE⟩ from Equiv.swap_apply_of_ne_of_ne hbz hca];exact lt_trans himg'.2.2.2.2.1 (himg'.2.2.2.2.2.2 y (mem_erase.mpr ⟨hyt,(mem_sdiff.mp hyS).1⟩) hyE)
          · have hbz:π ⟨x,hxE⟩≠π ⟨s',hs'E⟩:=fun h=>hxs (congrArg (fun z:E=>z.1) (π.injective h))
            have hca:π ⟨x,hxE⟩≠π ⟨t',ht'E⟩:=fun h=>by
             have he:x=t':=congrArg (fun z:E=>z.1) (π.injective h);exact disjoint_left.mp (hsub r' ham).2.2 (mem_sdiff.mp hxS).1 (he ▸ himg'.2.1)
            rw[show π' ⟨x,hxE⟩=π ⟨x,hxE⟩ from Equiv.swap_apply_of_ne_of_ne hbz hca,show (⟨y,hyE⟩:E)=⟨t',ht'E⟩ from Subtype.ext hyt,hπ'_t'];exact lt_trans (himg'.2.2.2.2.2.1 x (mem_erase.mpr ⟨hxs,(mem_sdiff.mp hxS).1⟩) hxE) himg'.2.2.2.2.1
          · have hcb:π ⟨x,hxE⟩≠π ⟨s',hs'E⟩:=fun h=>hxs (congrArg (fun z:E=>z.1) (π.injective h))
            have hcc:π ⟨x,hxE⟩≠π ⟨t',ht'E⟩:=fun h=>by
             have he:x=t':=congrArg (fun z:E=>z.1) (π.injective h);exact disjoint_left.mp (hsub r' ham).2.2 (mem_sdiff.mp hxS).1 (he ▸ himg'.2.1)
            have hcd:π ⟨y,hyE⟩≠π ⟨s',hs'E⟩:=fun h=>by
             have he:y=s':=congrArg (fun z:E=>z.1) (π.injective h);exact disjoint_right.mp (hsub r' ham).2.2 (mem_sdiff.mp hyS).1 (he ▸ himg'.1)
            have hce:π ⟨y,hyE⟩≠π ⟨t',ht'E⟩:=fun h=>hyt (congrArg (fun z:E=>z.1) (π.injective h));rw[show π' ⟨x,hxE⟩=π ⟨x,hxE⟩ from Equiv.swap_apply_of_ne_of_ne hcb hcc,show π' ⟨y,hyE⟩=π ⟨y,hyE⟩ from Equiv.swap_apply_of_ne_of_ne hcd hce];exact lt_trans (lt_trans (himg'.2.2.2.2.2.1 x (mem_erase.mpr ⟨hxs,(mem_sdiff.mp hxS).1⟩) hxE) himg'.2.2.2.2.1)
             (himg'.2.2.2.2.2.2 y (mem_erase.mpr ⟨hyt,(mem_sdiff.mp hyS).1⟩) hyE)
       let S:Finset (Fin #E):=W.attach.image fun w=>π' ⟨w.1,hWE w.2⟩
       have hS:#S=#W:=by
        have hba:Function.Injective (fun w:W=>π' ⟨w.1,hWE w.2⟩):=fun a b h=>Subtype.ext (congrArg (fun z:E=>z.1) (π'.injective h));rw[card_image_of_injective _ hba,card_attach]
       let τ:W ≃ Fin #W:=
        {toFun:=fun w=>(S.orderIsoOfFin hS).symm ⟨π' ⟨w.1,hWE w.2⟩,mem_image.mpr ⟨w,mem_attach _ _,rfl⟩⟩
         invFun:=fun k=>⟨(π'.symm (S.orderIsoOfFin hS k).1).1,by
          rcases mem_image.mp (S.orderIsoOfFin hS k).2 with ⟨w,_,hw⟩
          have he:π'.symm (S.orderIsoOfFin hS k).1=⟨w.1,hWE w.2⟩:=by apply π'.injective;simpa using hw.symm
          rw[congrArg (fun z:E=>z.1) he];exact w.2⟩
         left_inv:=fun w=>by ext;simp
         right_inv:=fun k=>by apply (S.orderIsoOfFin hS).injective;ext;simp}
       have hτ_ord:∀ x y:W,(π' ⟨x.1,hWE x.2⟩).val<(π' ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val:=fun x y=>by
        have:=(S.orderIsoOfFin hS).lt_iff_lt (x:=τ x) (y:=τ y)
        simp only[τ,Equiv.coe_fn_mk,OrderIso.apply_symm_apply] at this;exact this
       have hcf:∀ (hx:s' ∈W),(τ ⟨s',hx⟩).val=#WL - 1:=fun hx=>by
        have hle:∀ x∈WL,∀ (hxW:x∈W),x≠ s' →(τ ⟨x,hxW⟩).val<(τ ⟨s',hx⟩).val:=fun x hxWL hxW hne=>by
         refine (hτ_ord ⟨x,hxW⟩ ⟨s',hx⟩).mp ?_;rw[show (⟨s',hWE hx⟩:E)=⟨s',hs'E⟩ from Subtype.ext rfl,hπ'_s'];rcases mem_union.mp hxWL with q | hxSP
         · rw[hπ'_U x (j ▸ Finset.mem_union_left _ q)]
           rcases mem_union.mp q with hxP | hxt
           · exact lt_trans ((hq ⟨x,Finset.mem_union_left _ (Finset.mem_of_mem_erase hxP)⟩ ⟨t,Finset.mem_union_right _ ht⟩).mpr (hPσ x hxP (Finset.mem_union_left _ (Finset.mem_of_mem_erase hxP)))) htlt
           · rw[show (⟨x,c (j ▸ Finset.mem_union_left _ q)⟩:E)=⟨t,c (Finset.mem_union_right _ ht)⟩ from Subtype.ext (mem_singleton.mp hxt)];exact htlt
         · have hbz:π ⟨x,hWE hxW⟩≠π ⟨s',hs'E⟩:=fun h=>hne (congrArg (fun z:E=>z.1) (π.injective h))
           have hca:π ⟨x,hWE hxW⟩≠π ⟨t',ht'E⟩:=fun h=>by
            have he:x=t':=congrArg (fun z:E=>z.1) (π.injective h);exact disjoint_left.mp (hsub r' ham).2.2 (mem_sdiff.mp hxSP).1 (he ▸ himg'.2.1)
           rw[show π' ⟨x,hWE hxW⟩=π ⟨x,hWE hxW⟩ from Equiv.swap_apply_of_ne_of_ne hbz hca];exact himg'.2.2.2.2.2.1 x (mem_erase.mpr ⟨hne,(mem_sdiff.mp hxSP).1⟩) (hWE hxW)
        have hch:(WL.erase s').attach.image (fun x=>τ ⟨x.1,Finset.mem_union_left _ (Finset.mem_of_mem_erase x.2)⟩)⊆
         Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨s',hx⟩).val:=fun k hk=>by
         rcases mem_image.mp hk with ⟨x,_,rfl⟩;exact mem_filter.mpr ⟨mem_univ _,hle x.1 (Finset.mem_of_mem_erase x.2) _ (mem_erase.mp x.2).1⟩
        have hc1:=card_le_card hch;have hba:Function.Injective (fun x:(WL.erase s')=>τ ⟨x.1,Finset.mem_union_left _ (Finset.mem_of_mem_erase x.2)⟩):=
         fun a b h=>Subtype.ext (congrArg (fun z:W=>z.1) (τ.injective h))
        rw[card_image_of_injective _ hba,card_attach,card_erase_of_mem (Finset.mem_union_right _ hdu)] at hc1
        have hcj:(Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨s',hx⟩).val).card=(τ ⟨s',hx⟩).val:=by
         have hb:=Finset.card_bij (fun (k:Fin #W) _ => k.val)
          (s:=Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨s',hx⟩).val) (t:=Finset.range (τ ⟨s',hx⟩).val)
          (fun k hk=>mem_range.mpr (mem_filter.mp hk).2) (fun _ _ _ _ h=>Fin.ext h)
          (fun m hm=>⟨⟨m,lt_trans (mem_range.mp hm) (τ ⟨s',hx⟩).isLt⟩,mem_filter.mpr ⟨mem_univ _,mem_range.mp hm⟩,rfl⟩)
         rw[hb,card_range]
        have hlt_WL:(τ ⟨s',hx⟩).val<#WL:=by
         have hdW:Disjoint WL WR:=by
          rw[Finset.disjoint_union_left];exact ⟨Finset.disjoint_union_right.mpr ⟨f,haq ⟩,Finset.disjoint_union_right.mpr ⟨har.symm,hdS⟩⟩
         have hck:Disjoint (Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨s',hx⟩).val)
          (WR.attach.image fun y=>τ ⟨y.1,Finset.mem_union_right _ y.2⟩):=
          disjoint_left.mpr fun k hk1 hk2=>by
           rcases mem_image.mp hk2 with ⟨y,_,rfl⟩
           have:=(mem_filter.mp hk1).2
           have:=(hτ_ord ⟨s',hx⟩ ⟨y.1,Finset.mem_union_right _ y.2⟩).mp (hax s' (Finset.mem_union_right _ hdu) y.1 y.2 _ _);omega
         have hcu:=Finset.card_le_univ ((Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨s',hx⟩).val)∪(WR.attach.image fun y=>τ ⟨y.1,Finset.mem_union_right _ y.2⟩));have hcm:Function.Injective (fun y:WR=>τ ⟨y.1,Finset.mem_union_right _ y.2⟩):=fun a b h=>Subtype.ext (congrArg (fun z:W=>z.1) (τ.injective h));rw[card_union_of_disjoint hck,card_image_of_injective _ hcm,card_attach,Fintype.card_fin] at hcu
         have hcp:(Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨s',hx⟩).val).card=(τ ⟨s',hx⟩).val+1:=by
          have hb:=Finset.card_bij (fun (k:Fin #W) _ => k.val)
           (s:=Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨s',hx⟩).val) (t:=Finset.range ((τ ⟨s',hx⟩).val+1))
           (fun k hk=>mem_range.mpr (by have:=(mem_filter.mp hk).2;omega)) (fun _ _ _ _ h=>Fin.ext h)
           (fun m hm=>⟨⟨m,Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hm)) (τ ⟨s',hx⟩).isLt⟩,
            mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ (mem_range.mp hm)⟩,rfl⟩)
          rw[hb,card_range]
         have hWc:#W=#WL+#WR:=card_union_of_disjoint hdW;rw[hcp] at hcu;omega
        have hWLp1:1≤#WL:=card_pos.mpr ⟨s',Finset.mem_union_right _ hdu⟩
        have hc1':#WL - 1≤(τ ⟨s',hx⟩).val:=by rwa [hcj] at hc1
        omega
       have hcq:∀ (hy:t' ∈W),(τ ⟨t',hy⟩).val=#WL:=fun hy=>by
        have hge:∀ y∈WR,∀ (hyW:y∈W),y≠ t' →(τ ⟨t',hy⟩).val<(τ ⟨y,hyW⟩).val:=fun y hyWR hyW hne=>by
         refine (hτ_ord ⟨t',hy⟩ ⟨y,hyW⟩).mp ?_;rw[show (⟨t',hWE hy⟩:E)=⟨t',ht'E⟩ from Subtype.ext rfl,hπ'_t'];rcases mem_union.mp hyWR with hh | hySQ
         · rw[hπ'_U y (j ▸ Finset.mem_union_right _ hh)]
           rcases mem_union.mp hh with hys | hyQ
           · rw[show (⟨y,c (j ▸ Finset.mem_union_right _ hh)⟩:E)=⟨s,c (Finset.mem_union_left _ hs)⟩ from Subtype.ext (mem_singleton.mp hys)];exact hslt
           · exact lt_trans hslt ((hq ⟨s,Finset.mem_union_left _ hs⟩ ⟨y,Finset.mem_union_right _ (Finset.mem_of_mem_erase hyQ)⟩).mpr (hQσ y hyQ (Finset.mem_union_right _ (Finset.mem_of_mem_erase hyQ))))
         · have hbz:π ⟨y,hWE hyW⟩≠π ⟨s',hs'E⟩:=fun h=>by
            have he:y=s':=congrArg (fun z:E=>z.1) (π.injective h);exact disjoint_right.mp (hsub r' ham).2.2 (mem_sdiff.mp hySQ).1 (he ▸ himg'.1)
           have hca:π ⟨y,hWE hyW⟩≠π ⟨t',ht'E⟩:=fun h=>hne (congrArg (fun z:E=>z.1) (π.injective h));rw[show π' ⟨y,hWE hyW⟩=π ⟨y,hWE hyW⟩ from Equiv.swap_apply_of_ne_of_ne hbz hca];exact himg'.2.2.2.2.2.2 y (mem_erase.mpr ⟨hne,(mem_sdiff.mp hySQ).1⟩) (hWE hyW)
        have hcs:WL.attach.image (fun x=>τ ⟨x.1,Finset.mem_union_left _ x.2⟩)⊆
         Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨t',hy⟩).val:=fun k hk=>by
         rcases mem_image.mp hk with ⟨x,_,rfl⟩;exact mem_filter.mpr ⟨mem_univ _,(hτ_ord ⟨x.1,_⟩ ⟨t',hy⟩).mp (hax x.1 x.2 t' (Finset.mem_union_right _ hdv) _ _)⟩
        have hct:=card_le_card hcs;have hWLi:Function.Injective (fun x:WL=>τ ⟨x.1,Finset.mem_union_left _ x.2⟩):=fun a b h=>Subtype.ext (congrArg (fun z:W=>z.1) (τ.injective h));rw[card_image_of_injective _ hWLi,card_attach] at hct;have hcw:Disjoint (Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨t',hy⟩).val)
         ((WR.erase t').attach.image fun y=>τ ⟨y.1,Finset.mem_union_right _ (Finset.mem_of_mem_erase y.2)⟩):=
         disjoint_left.mpr fun k hk1 hk2=>by
          rcases mem_image.mp hk2 with ⟨y,_,rfl⟩;have hcx:=hge y.1 (Finset.mem_of_mem_erase y.2)
           (Finset.mem_union_right _ (Finset.mem_of_mem_erase y.2)) (mem_erase.mp y.2).1
          have hcy:(τ ⟨y.1,Finset.mem_union_right _ (Finset.mem_of_mem_erase y.2)⟩).val≤(τ ⟨t',hy⟩).val:=
           (mem_filter.mp hk1).2
          exact not_le_of_gt hcx hcy
        have hcu:=Finset.card_le_univ ((Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨t',hy⟩).val)∪
         ((WR.erase t').attach.image fun y=>τ ⟨y.1,Finset.mem_union_right _ (Finset.mem_of_mem_erase y.2)⟩))
        have hcm:Function.Injective (fun y:WR.erase t' =>τ ⟨y.1,Finset.mem_union_right _ (Finset.mem_of_mem_erase y.2)⟩):=
         fun a b h=>Subtype.ext (congrArg (fun z:W=>z.1) (τ.injective h))
        rw[card_union_of_disjoint hcw,card_image_of_injective _ hcm,card_attach,
         card_erase_of_mem (Finset.mem_union_right _ hdv),Fintype.card_fin] at hcu
        have hcj:(Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨t',hy⟩).val).card=(τ ⟨t',hy⟩).val:=by
         have hb:=Finset.card_bij (fun (k:Fin #W) _ => k.val)
          (s:=Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨t',hy⟩).val) (t:=Finset.range (τ ⟨t',hy⟩).val)
          (fun k hk=>mem_range.mpr (mem_filter.mp hk).2) (fun _ _ _ _ h=>Fin.ext h)
          (fun m hm=>⟨⟨m,lt_trans (mem_range.mp hm) (τ ⟨t',hy⟩).isLt⟩,mem_filter.mpr ⟨mem_univ _,mem_range.mp hm⟩,rfl⟩)
         rw[hb,card_range]
        have hcz:(Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨t',hy⟩).val).card=(τ ⟨t',hy⟩).val+1:=by
         have hb:=Finset.card_bij (fun (k:Fin #W) _ => k.val)
          (s:=Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨t',hy⟩).val) (t:=Finset.range ((τ ⟨t',hy⟩).val+1))
          (fun k hk=>mem_range.mpr (by have:=(mem_filter.mp hk).2;omega)) (fun _ _ _ _ h=>Fin.ext h)
          (fun m hm=>⟨⟨m,Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hm)) (τ ⟨t',hy⟩).isLt⟩,
           mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ (mem_range.mp hm)⟩,rfl⟩)
         rw[hb,card_range]
        have hdW:Disjoint WL WR:=by
         rw[Finset.disjoint_union_left];exact ⟨Finset.disjoint_union_right.mpr ⟨f,haq ⟩,Finset.disjoint_union_right.mpr ⟨har.symm,hdS⟩⟩
        have hWc:#W=#WL+#WR:=card_union_of_disjoint hdW;have hda:1≤#WR:=card_pos.mpr ⟨t',Finset.mem_union_right _ hdv⟩
        have hc_wl':#WL≤(τ ⟨t',hy⟩).val:=by rwa [hcj] at hct
        have hcu':(τ ⟨t',hy⟩).val+1+(#WR - 1)≤#W:=by rwa [hcz] at hcu
        omega
       refine mem_filter.mpr ⟨mem_univ _,fun u v=>?_,τ,
        ⟨fun x hx y hy hxW hyW=>(hτ_ord ⟨x,hxW⟩ ⟨y,hyW⟩).mp (hax x hx y hy (hWE hxW) (hWE hyW)),
         ⟨s',hdu,hcf⟩,⟨t',hdv,hcq⟩⟩,hτ_ord⟩
       rw[show (⟨u.1,hWE (hUW u.2)⟩:E)=⟨u.1,c (j ▸ u.2)⟩ from Subtype.ext rfl,
        show (⟨v.1,hWE (hUW v.2)⟩:E)=⟨v.1,c (j ▸ v.2)⟩ from Subtype.ext rfl,
        hπ'_U u.1 (j ▸ u.2),hπ'_U v.1 (j ▸ v.2)]
       exact hq ⟨u.1,j ▸ u.2⟩ ⟨v.1,j ▸ v.2⟩
     ·
      intro π1 h1 π2 h2 heq;have ⟨hΩ1,hn1⟩:=mem_filter.mp h1;have ⟨hΩ2,hn2⟩:=mem_filter.mp h2;rcases hbr π1 hΩ1 hn1 with ⟨s1,t1,hs1E,ht1E,hi1,htl1,hsl1⟩;rcases hbr π2 hΩ2 hn2 with ⟨s2,t2,hs2E,ht2E,hi2,htl2,hsl2⟩;have hdb:∀ (π:E ≃ Fin #E) (hΩ:π∈Ω) (s' t':α) (hs'E:s' ∈E) (ht'E:t' ∈E),
       z1e π r' s' t' →
       (π ⟨t,c (Finset.mem_union_right _ ht)⟩).val<(π ⟨t',ht'E⟩).val→
       (π ⟨s',hs'E⟩).val<(π ⟨s,c (Finset.mem_union_left _ hs)⟩).val→
       (∀ x∈SP,∀ (hx:x∈E),(swapNest π ⟨x,hx⟩).val≤(swapNest π ⟨s',hs'E⟩).val)∧
       (∀ y∈SQ,∀ (hy:y∈E),(swapNest π ⟨t',ht'E⟩).val≤(swapNest π ⟨y,hy⟩).val)∧
       (∀ x (hx:x∈E),swapNest π ⟨x,hx⟩=Equiv.swap (π ⟨s',hs'E⟩) (π ⟨t',ht'E⟩) (π ⟨x,hx⟩)):=by
       intro π _ s' t' hs'E ht'E hi' htl' hsl'
       have hsw:∀ x (hx:x∈E),swapNest π ⟨x,hx⟩=Equiv.swap (π ⟨s',hs'E⟩) (π ⟨t',ht'E⟩) (π ⟨x,hx⟩):=fun x hx=>by
        have hbv:∃ s',∃ t',∃ (hs'E:s' ∈E) (ht'E:t' ∈E),z1e π r' s' t' ∧
         (π ⟨t,c (Finset.mem_union_right _ ht)⟩).val<(π ⟨t',ht'E⟩).val∧
         (π ⟨s',hs'E⟩).val<(π ⟨s,c (Finset.mem_union_left _ hs)⟩).val:=
         ⟨s',t',hs'E,ht'E,hi',htl',hsl' ⟩
        dsimp[swapNest];rw[dif_pos hbv];have hs0:=hbv.choose_spec.choose_spec.choose;have ht0:=hbv.choose_spec.choose_spec.choose_spec.choose;have hi0:=hbv.choose_spec.choose_spec.choose_spec.choose_spec.1;have ⟨he1,he2⟩:=hbq π hbv.choose hbv.choose_spec.choose hs0 ht0 hi0 s' t' hs'E ht'E hi';have e1:(⟨hbv.choose,hs0⟩:E)=⟨s',hs'E⟩:=Subtype.ext he1;have e2:(⟨hbv.choose_spec.choose,ht0⟩:E)=⟨t',ht'E⟩:=Subtype.ext he2;change Equiv.swap (π ⟨hbv.choose,hs0⟩) (π ⟨hbv.choose_spec.choose,ht0⟩) (π ⟨x,hx⟩)=_;have p1:π ⟨hbv.choose,hs0⟩=π ⟨s',hs'E⟩:=congrArg π e1;have p2:π ⟨hbv.choose_spec.choose,ht0⟩=π ⟨t',ht'E⟩:=congrArg π e2;rw[p1,p2]
       refine ⟨fun x hx hxE=>?_,fun y hy hyE=>?_,hsw⟩
       · rw[hsw x hxE,hsw s' hs'E,Equiv.swap_apply_left]
         by_cases hxs:x=s'
         · rw[show (⟨x,hxE⟩:E)=⟨s',hs'E⟩ from Subtype.ext hxs,Equiv.swap_apply_left]
         · have hbz:π ⟨x,hxE⟩≠π ⟨s',hs'E⟩:=fun h=>hxs (congrArg (fun z:E=>z.1) (π.injective h))
           have hca:π ⟨x,hxE⟩≠π ⟨t',ht'E⟩:=fun h=>by
            have he:x=t':=congrArg (fun z:E=>z.1) (π.injective h);exact disjoint_left.mp (hsub r' ham).2.2 (mem_sdiff.mp hx).1 (he ▸ hi'.2.1)
           rw[Equiv.swap_apply_of_ne_of_ne hbz hca];exact le_of_lt (hi'.2.2.2.2.2.1 x (mem_erase.mpr ⟨hxs,(mem_sdiff.mp hx).1⟩) hxE)
       · rw[hsw y hyE,hsw t' ht'E,Equiv.swap_apply_right]
         by_cases hyt:y=t'
         · rw[show (⟨y,hyE⟩:E)=⟨t',ht'E⟩ from Subtype.ext hyt,Equiv.swap_apply_right]
         · have hbz:π ⟨y,hyE⟩≠π ⟨s',hs'E⟩:=fun h=>by
            have he:y=s':=congrArg (fun z:E=>z.1) (π.injective h);exact disjoint_right.mp (hsub r' ham).2.2 (mem_sdiff.mp hy).1 (he ▸ hi'.1)
           have hca:π ⟨y,hyE⟩≠π ⟨t',ht'E⟩:=fun h=>hyt (congrArg (fun z:E=>z.1) (π.injective h));rw[Equiv.swap_apply_of_ne_of_ne hbz hca];exact le_of_lt (hi'.2.2.2.2.2.2 y (mem_erase.mpr ⟨hyt,(mem_sdiff.mp hy).1⟩) hyE)
      have hg1:=hdb π1 hΩ1 s1 t1 hs1E ht1E hi1 htl1 hsl1;have hg2:=hdb π2 hΩ2 s2 t2 hs2E ht2E hi2 htl2 hsl2;have ⟨hs1_SP,ht1_SQ⟩:=hbs π1 hΩ1 s1 t1 hs1E ht1E hi1 htl1 hsl1;have ⟨hs2_SP,ht2_SQ⟩:=hbs π2 hΩ2 s2 t2 hs2E ht2E hi2 htl2 hsl2
      have hdf:s1=s2:=by
       have hdg:=hg1.1 s2 hs2_SP hs2E;have hdh:=hg2.1 s1 hs1_SP hs1E;rw[← heq] at hdh;exact congrArg (fun z:E=>z.1) ((swapNest π1).injective (Fin.ext (le_antisymm hdh hdg)))
      have hdi:t1=t2:=by
       have hdg:=hg1.2.1 t2 ht2_SQ ht2E;have hdh:=hg2.2.1 t1 ht1_SQ ht1E;rw[← heq] at hdh;exact congrArg (fun z:E=>z.1) ((swapNest π1).injective (Fin.ext (le_antisymm hdg hdh)))
      ext x;have hv:=congrArg (fun (e:E ≃ Fin #E)=>e x) heq;rw[hg1.2.2 x.1 x.2,hg2.2.2 x.1 x.2] at hv
      have ha:π1 ⟨s1,hs1E⟩=π2 ⟨s2,hs2E⟩:=by
       have:=congrArg (fun (e:E ≃ Fin #E)=>e ⟨t1,ht1E⟩) heq
       rw[hg1.2.2 t1 ht1E,hg2.2.2 t1 ht1E,
        show (⟨t1,ht1E⟩:E)=⟨t2,ht2E⟩ from Subtype.ext hdi,
        Equiv.swap_apply_right,Equiv.swap_apply_right] at this
       exact this
      have hb:π1 ⟨t1,ht1E⟩=π2 ⟨t2,ht2E⟩:=by
       have:=congrArg (fun (e:E ≃ Fin #E)=>e ⟨s1,hs1E⟩) heq
       rw[hg1.2.2 s1 hs1E,hg2.2.2 s1 hs1E,
        show (⟨s1,hs1E⟩:E)=⟨s2,hs2E⟩ from Subtype.ext hdf,
        Equiv.swap_apply_left,Equiv.swap_apply_left] at this
       exact this
      rw[ha,hb] at hv;exact congrArg Fin.val ((Equiv.swap (π2 ⟨s2,hs2E⟩) (π2 ⟨t2,ht2E⟩)).injective hv)
    have hbb:=z27 E W (UL∪UR) hUW hWE σ' Pnest;have hbc:=z28 UL UR SP SQ f hdS hao hap haq har σ' hσ'_sep true
     (fun _ => card_pos.mpr hes.1) (fun _ => card_pos.mpr hes.2)
    simp only[↓reduceIte] at hbc;have hΩc:(Ω.card:ℚ)*(#U).factorial=(#E).factorial:=z24 E U c σ
    have hbd:#WL=#r.1+#SP:=by rw[card_union_of_disjoint hao,l]
    have hbe:#WR=#r.2+#SQ:=by rw[card_union_of_disjoint hap,o]
    have hcW:#W=#r.1+#r.2+#SP+#SQ:=by
     have hdW:Disjoint WL WR:=by
      rw[Finset.disjoint_union_left];exact ⟨Finset.disjoint_union_right.mpr ⟨f,haq ⟩,Finset.disjoint_union_right.mpr ⟨har.symm,hdS⟩⟩
     rw[card_union_of_disjoint hdW,hbd,hbe];omega
    have hdj:0<#WL:=by rw[hbd];exact Nat.add_pos_right _ (card_pos.mpr hes.1)
    have hda:0<#WR:=by rw[hbe];exact Nat.add_pos_right _ (card_pos.mpr hes.2)
    have hfL:(#WL:ℚ)*((#WL - 1).factorial:ℚ)=(#WL).factorial:=by exact_mod_cast Nat.mul_factorial_pred hdj.ne'
    have hfR:(#WR:ℚ)*((#WR - 1).factorial:ℚ)=(#WR).factorial:=by exact_mod_cast Nat.mul_factorial_pred hda.ne'
    have hbh:(Nat.choose (#r.1+#r.2) #r.1:ℚ)*(#r.1).factorial*(#r.2).factorial=(#U).factorial:=by
     have:=Nat.choose_mul_factorial_mul_factorial (show #r.1≤#r.1+#r.2 by omega)
     rw[show #r.1+#r.2 - #r.1=#r.2 by omega] at this;rw[d];exact_mod_cast this
    have hbi:(Nat.choose (#r.1+#r.2+#SP+#SQ) (#r.1+#SP):ℚ)*(#r.1+#SP).factorial*(#r.2+#SQ).factorial=(#W).factorial:=by
     have:=Nat.choose_mul_factorial_mul_factorial (show #r.1+#SP≤#r.1+#r.2+#SP+#SQ by omega)
     rw[show #r.1+#r.2+#SP+#SQ - (#r.1+#SP)=#r.2+#SQ by omega] at this;rw[hcW];exact_mod_cast this
    have hbj:(0:ℚ)< Nat.choose (#r.1+#r.2+#SP+#SQ) (#r.1+#SP):=by exact_mod_cast Nat.choose_pos (by omega)
    have hbk:(0:ℚ)< Nat.choose (#SP+#SQ) #SP:=by exact_mod_cast Nat.choose_pos (by omega)
    have hWLq:(0:ℚ)<(#r.1+#SP:ℕ):=by exact_mod_cast (hbd ▸ hdj)
    have hWRq:(0:ℚ)<(#r.2+#SQ:ℕ):=by exact_mod_cast (hbe ▸ hda)
    have hbl:((#SP:ℚ)*(#SQ:ℚ)*(#WL - 1).factorial*(#WR - 1).factorial)*(#U).factorial=
     (#W).factorial*((#r.1).factorial*(#r.2).factorial)*
     (z18 #r.1 #r.2 #SP #SQ*((#SP:ℚ)*(#SQ:ℚ) / (((#r.1+#SP:ℕ):ℚ)*((#r.2+#SQ:ℕ):ℚ)))*z6 (SP,SQ)):=by
     dsimp[z18,z6];field_simp[hbj.ne',hbk.ne',hWLq.ne',hWRq.ne']
     have hfL':((#r.1+#SP:ℕ):ℚ)*((#WL - 1).factorial:ℚ)=(#r.1+#SP).factorial:=by rw[← hbd];exact hfL
     have hfR':((#r.2+#SQ:ℕ):ℚ)*((#WR - 1).factorial:ℚ)=(#r.2+#SQ).factorial:=by rw[← hbe];exact hfR
     calc ((#WL - 1).factorial:ℚ)*(#WR - 1).factorial*(#U).factorial*
             Nat.choose (#r.1+#r.2+#SP+#SQ) (#r.1+#SP)*(#r.1+#SP:ℕ)*(#r.2+#SQ:ℕ)
         =(((#r.1+#SP:ℕ):ℚ)*(#WL - 1).factorial)*
             (((#r.2+#SQ:ℕ):ℚ)*(#WR - 1).factorial)*(#U).factorial*
             Nat.choose (#r.1+#r.2+#SP+#SQ) (#r.1+#SP):=by ring
       _ = ((Nat.choose (#r.1+#r.2+#SP+#SQ) (#r.1+#SP):ℚ)*(#r.1+#SP).factorial*(#r.2+#SQ).factorial)*
             (#U).factorial:=by rw[hfL',hfR'];ring
       _ = (#W).factorial*((Nat.choose (#r.1+#r.2) #r.1:ℚ)*(#r.1).factorial*(#r.2).factorial):=by
             rw[hbi,hbh]
       _ = (#W).factorial*(#r.1).factorial*(#r.2).factorial*Nat.choose (#r.1+#r.2) #r.1:=by ring
    have hsub_q:((Ω.filter fun π=>z2d π r r').card:ℚ)≤
     ((Finset.univ.filter fun π:E ≃ Fin #E=>
      (∀ u v:(UL∪UR:Finset α),(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ' u).val<(σ' v).val)∧
      ∃ τ:W ≃ Fin #W,Pnest τ∧
       ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val).card:ℚ):=by exact_mod_cast hbp
    have hbm:((Finset.univ.filter fun π:E ≃ Fin #E=>
     (∀ u v:(UL∪UR:Finset α),(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ' u).val<(σ' v).val)∧
     ∃ τ:W ≃ Fin #W,Pnest τ∧
      ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val).card:ℚ)=
     (Ω.card:ℚ)*(z18 #r.1 #r.2 #SP #SQ*
      ((#SP:ℚ)*(#SQ:ℚ) / (((#r.1+#SP:ℕ):ℚ)*((#r.2+#SQ:ℕ):ℚ)))*z6 (SP,SQ)):=by
     have hdq:((Finset.univ.filter fun τ:W ≃ Fin #W=>
      (∀ u v:(UL∪UR:Finset α),(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ' u).val<(σ' v).val)∧
      Pnest τ).card:ℚ)*((#UL).factorial*(#UR).factorial)=
      (#SP:ℚ)*(#SQ:ℚ)*(#WL - 1).factorial*(#WR - 1).factorial:=by
      have hdr:(Finset.univ.filter fun τ:W ≃ Fin #W=>
       (∀ u v:(UL∪UR:Finset α),(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ' u).val<(σ' v).val)∧
       Pnest τ).card=
       (Finset.univ.filter fun τ:W ≃ Fin #W=>
        (∀ u v:(UL∪UR:Finset α),(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ' u).val<(σ' v).val)∧
        (∀ x∈WL,∀ y∈WR,∀ (hx:x∈W) (hy:y∈W),(τ ⟨x,hx⟩).val<(τ ⟨y,hy⟩).val)∧
        (True→(∃ x∈SP,∀ (hx:x∈W),(τ ⟨x,hx⟩).val=#WL - 1)∧
         ∃ y∈SQ,∀ (hy:y∈W),(τ ⟨y,hy⟩).val=#WL)).card:=by
       congr 1;ext τ;simp only[Pnest,true_implies]
      rw[hdr];have hds:((Finset.univ.filter fun τ:W ≃ Fin #W=>
       (∀ u v:(UL∪UR:Finset α),(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ' u).val<(σ' v).val)∧
       (∀ x∈WL,∀ y∈WR,∀ (hx:x∈W) (hy:y∈W),(τ ⟨x,hx⟩).val<(τ ⟨y,hy⟩).val)∧
       (True→(∃ x∈SP,∀ (hx:x∈W),(τ ⟨x,hx⟩).val=#WL - 1)∧
        ∃ y∈SQ,∀ (hy:y∈W),(τ ⟨y,hy⟩).val=#WL)).card:ℚ)*((#UL).factorial*(#UR).factorial)=
       ((#SP*(#SQ*((#WL - 1).factorial*(#WR - 1).factorial)):ℕ):ℚ):=by
       have:=hbc;dsimp only[WL,WR,W] at this ⊢;push_cast;convert this using 1;ring
      rw[hds];push_cast;ring
     have hbn:(0:ℚ)<(#W).factorial*(#U).factorial*((#r.1).factorial*(#r.2).factorial):=by positivity
     apply mul_right_cancel₀ hbn.ne'
     calc _ = (((Finset.univ.filter _).card:ℚ)*(#W).factorial)*((#r.1).factorial*(#r.2).factorial)*(#U).factorial:=by ring
       _ = (#E).factorial*(((Finset.univ.filter _).card:ℚ)*((#UL).factorial*(#UR).factorial))*(#U).factorial:=by
             rw[hbb,l,o];ring
       _ = (#E).factorial*(((#SP:ℚ)*(#SQ:ℚ)*(#WL - 1).factorial*(#WR - 1).factorial)*(#U).factorial):=by
             rw[hdq];ring
       _ = (#E).factorial*((#W).factorial*((#r.1).factorial*(#r.2).factorial)*_):=by rw[hbl]
       _ = _:=by rw[← hΩc];ring
    linarith
  ·
   have hemp:Ω.filter (fun π=>z2d π r r')=∅:=by
    rw[Finset.filter_eq_empty_iff];intro π hπ hnest;have hq:=(mem_filter.mp hπ).2;rcases hnest with ⟨s0,t0,s',t',hs0E,ht0E,hs'E,ht'E,himg0,himg',htlt,hslt⟩
    have hs0:s0=s:=by
     by_contra hne
     have h1:=(hq ⟨t0,Finset.mem_union_right _ himg0.2.1⟩ ⟨s0,Finset.mem_union_left _ himg0.1⟩).mp himg0.2.2.2.2.1;have h2:=hPσ s0 (mem_erase.mpr ⟨hne,himg0.1⟩) (Finset.mem_union_left _ himg0.1);by_cases ht0:t0=t
     · rw[show (⟨t0,Finset.mem_union_right _ himg0.2.1⟩:U)=⟨t,Finset.mem_union_right _ ht⟩ from Subtype.ext ht0] at h1;exact lt_asymm h1 h2
     · have h3:=hQσ t0 (mem_erase.mpr ⟨ht0,himg0.2.1⟩) (Finset.mem_union_right _ himg0.2.1);exact lt_asymm (lt_trans h1 h2) (lt_trans hts h3)
    have ht0:t0=t:=by
     by_contra hne
     have h1:=(hq ⟨t0,Finset.mem_union_right _ himg0.2.1⟩ ⟨s0,Finset.mem_union_left _ himg0.1⟩).mp himg0.2.2.2.2.1;rw[show (⟨s0,Finset.mem_union_left _ himg0.1⟩:U)=⟨s,Finset.mem_union_left _ hs⟩ from Subtype.ext hs0] at h1;have h2:=hQσ t0 (mem_erase.mpr ⟨hne,himg0.2.1⟩) (Finset.mem_union_right _ himg0.2.1);exact lt_asymm h1 h2
    rw[show (⟨s0,hs0E⟩:E)=⟨s,c (Finset.mem_union_left _ hs)⟩ from Subtype.ext hs0] at hslt;rw[show (⟨t0,ht0E⟩:E)=⟨t,c (Finset.mem_union_right _ ht)⟩ from Subtype.ext ht0] at htlt
    have hdu:s' ∈r'.1\U:=mem_sdiff.mpr ⟨himg'.1,fun hU=>by
     rcases mem_union.mp hU with hP | hQ
     · by_cases h:s' =s
       · have he:(⟨s',hs'E⟩:E)=⟨s,c (Finset.mem_union_left _ hs)⟩:=Subtype.ext h;exact lt_irrefl _ (he ▸ hslt)
       · have h1:=(hq ⟨s',hU⟩ ⟨t,Finset.mem_union_right _ ht⟩).mpr (hPσ s' (mem_erase.mpr ⟨h,hP⟩) hU);exact lt_asymm himg'.2.2.2.2.1 (lt_trans h1 htlt)
     · by_cases h:s' =t
       · have he:(⟨s',hs'E⟩:E)=⟨t,c (Finset.mem_union_right _ ht)⟩:=Subtype.ext h;exact lt_asymm himg'.2.2.2.2.1 (he ▸ htlt)
       · have h1:=(hq ⟨s,Finset.mem_union_left _ hs⟩ ⟨s',hU⟩).mpr (hQσ s' (mem_erase.mpr ⟨h,hQ⟩) hU);exact lt_asymm h1 hslt⟩
    have hdv:t' ∈r'.2\U:=mem_sdiff.mpr ⟨himg'.2.1,fun hU=>by
     rcases mem_union.mp hU with hP | hQ
     · by_cases h:t' =s
       · have he:(⟨t',ht'E⟩:E)=⟨s,c (Finset.mem_union_left _ hs)⟩:=Subtype.ext h;exact lt_asymm himg'.2.2.2.2.1 (he ▸ hslt)
       · have h1:=(hq ⟨t',hU⟩ ⟨t,Finset.mem_union_right _ ht⟩).mpr (hPσ t' (mem_erase.mpr ⟨h,hP⟩) hU);exact lt_asymm h1 htlt
     · by_cases h:t' =t
       · have he:(⟨t',ht'E⟩:E)=⟨t,c (Finset.mem_union_right _ ht)⟩:=Subtype.ext h;exact lt_irrefl _ (he ▸ htlt)
       · have h1:=(hq ⟨s,Finset.mem_union_left _ hs⟩ ⟨t',hU⟩).mpr (hQσ t' (mem_erase.mpr ⟨h,hQ⟩) hU);exact lt_asymm himg'.2.2.2.2.1 (lt_trans hslt h1)⟩
    exact hes ⟨⟨s',hdu⟩,⟨t',hdv⟩⟩
   rw[hemp,card_empty,Nat.cast_zero]
   have hs3:0≤ z18 #r.1 #r.2 #(r'.1\U) #(r'.2\U):=by dsimp[z18];positivity
   have hrc:0≤ z6 (r'.1\U,r'.2\U):=by dsimp[z6];positivity
   exact mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg hs3 (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
     (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) hrc)
 let extOf:SRow α→ SRow α:=fun r' =>(r'.1\U,r'.2\U)
 have hdy:∀ r1∈compat,∀ r2∈compat,r1≠ r2→
  ((extOf r1).1∩(extOf r2).2).Nonempty∧((extOf r2).1∩(extOf r1).2).Nonempty:=by
  intro r1 h1 r2 h2 hne;have h1m:=mem_filter.mp h1;have h2m:=mem_filter.mp h2;have ⟨hc1,hc2⟩:=hcross r1 (mem_filter.mp h1m.1).1 r2 (mem_filter.mp h2m.1).1 hne
  have heb:∀ a∈compat,∀ b∈compat,a.1∩b.2∩U=∅:=fun a ha b hb=>by
   have ha':=mem_filter.mp ha;have hb':=mem_filter.mp hb;ext x;simp only[mem_inter,notMem_empty,iff_false,not_and];intro ⟨hxa,hxb⟩ q;rcases mem_union.mp q with hxP | hxQ
   · have hxs:x=s:=by
      have:x∈b.2∩r.1:=mem_inter.mpr ⟨hxb,hxP⟩
      rw[hb'.2.2,mem_singleton] at this;exact this
     have hef:s∈a.2:=(mem_inter.mp (ha'.2.2 ▸ Finset.mem_singleton_self s)).1;exact disjoint_right.mp (hsub a (mem_filter.mp ha'.1).1).2.2 (hxs ▸ hef) hxa
   · have hxt:x=t:=by
      have:x∈a.1∩r.2:=mem_inter.mpr ⟨hxa,hxQ⟩
      rw[ha'.2.1,mem_singleton] at this;exact this
     have heh:t∈b.1:=(mem_inter.mp (hb'.2.1 ▸ Finset.mem_singleton_self t)).1;exact disjoint_left.mp (hsub b (mem_filter.mp hb'.1).1).2.2 (hxt ▸ heh) hxb
  constructor
  · rcases hc1 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx
    have hei:x∉U:=fun h=>by
     have:x∈r1.1∩r2.2∩U:=mem_inter.mpr ⟨hx,h⟩
     rw[heb r1 h1 r2 h2] at this;exact notMem_empty x this
    exact ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx1,hei⟩,mem_sdiff.mpr ⟨hx2,hei⟩⟩⟩
  · rcases hc2 with ⟨x,hx⟩;have ⟨hx2,hx1⟩:=mem_inter.mp hx
    have hei:x∉U:=fun h=>by
     have:x∈r2.1∩r1.2∩U:=mem_inter.mpr ⟨hx,h⟩
     rw[heb r2 h2 r1 h1] at this;exact notMem_empty x this
    exact ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx2,hei⟩,mem_sdiff.mpr ⟨hx1,hei⟩⟩⟩
 have hej:Set.InjOn extOf (compat:Set (SRow α)):=fun r1 h1 r2 h2 heq=>by
  by_contra hne
  rcases (hdy r1 h1 r2 h2 hne).1 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;rw[show (extOf r2).2=(extOf r1).2 from (congrArg Prod.snd heq).symm] at hx2;exact disjoint_left.mp (Disjoint.mono sdiff_subset sdiff_subset (hsub r1 (mem_filter.mp (mem_filter.mp h1).1).1).2.2) hx1 hx2
 let G:=compat.image extOf
 have hek:z4 G:=fun g1 hg1 g2 hg2 hne=>by
  rcases mem_image.mp hg1 with ⟨r1,hr1,rfl⟩;rcases mem_image.mp hg2 with ⟨r2,hr2,rfl⟩
  exact hdy r1 hr1 r2 hr2 (fun h=>hne (by subst h;rfl))
 have hel: ∑ g∈G,z6 g≤1:=by
  have hem:∀ g∈G,g.1⊆E\U∧g.2⊆E\U∧Disjoint g.1 g.2:=fun g hg=>by
   rcases mem_image.mp hg with ⟨r',hr',rfl⟩;have ham:=(mem_filter.mp (mem_filter.mp hr').1).1;exact ⟨Finset.sdiff_subset_sdiff (hsub r' ham).1 le_rfl,Finset.sdiff_subset_sdiff (hsub r' ham).2.1 le_rfl,
    Disjoint.mono sdiff_subset sdiff_subset (hsub r' ham).2.2⟩
  exact z7 (E\U).card (E\U) le_rfl G hem hek
 have hunion_le:((Ω.filter fun π=>∃ r' ∈nonint,z1d π r').card:ℚ)≤
  ∑ r' ∈compat,((Ω.filter fun π=>z1d π r').card:ℚ):=by
  have hen:Ω.filter (fun π=>∃ r' ∈nonint,z1d π r')⊆compat.biUnion fun r' =>Ω.filter fun π=>z1d π r':=by
   intro π hπ;rcases (mem_filter.mp hπ) with ⟨hπΩ,r',hr',hsep⟩;exact mem_biUnion.mpr ⟨r',ho π hπΩ r' hr' hsep,mem_filter.mpr ⟨hπΩ,hsep⟩⟩
  exact_mod_cast le_trans (card_le_card hen) Finset.card_biUnion_le
 have heo: ∑ r' ∈nonint.filter (fun r' =>nestFlag r' =true),((Ω.filter fun π=>z2d π r r').card:ℚ)=
  ∑ r' ∈compat.filter (fun r' =>nestFlag r' =true),((Ω.filter fun π=>z2d π r r').card:ℚ):=by
  symm;refine sum_subset (Finset.filter_subset_filter _ (filter_subset _ _)) fun r' hr' hnc=>?_
  have hep:=(mem_filter.mp hr').1
  have:Ω.filter (fun π=>z2d π r r')=∅:=Finset.filter_eq_empty_iff.mpr fun π hπ hn=>
   hnc (mem_filter.mpr ⟨haa π hπ r' hep hn,(mem_filter.mp hr').2⟩)
  rw[this,card_empty,Nat.cast_zero]
 rw[heo]
 calc _≤ ∑ r' ∈compat,((Ω.filter fun π=>z1d π r').card:ℚ)+
          (1 / 2:ℚ)* ∑ r' ∈compat,(if nestFlag r' =true then ((Ω.filter fun π=>z2d π r r').card:ℚ) else 0):=by
            rw[← sum_filter];linarith
   _ = ∑ r' ∈compat,(((Ω.filter fun π=>z1d π r').card:ℚ)+
          if nestFlag r' =true then (1 / 2:ℚ)*((Ω.filter fun π=>z2d π r r').card:ℚ) else 0):=by
            rw[mul_sum,← sum_add_distrib]
            refine sum_congr rfl fun r' _ => by split_ifs <;> ring
   _≤ ∑ r' ∈compat,(Ω.card:ℚ)*(B*z6 (extOf r')):=sum_le_sum fun r' hr' =>by
         have her:=mem_filter.mp hr';have hep:=mem_filter.mp her.1;have hb:=hB r' hep.1 hep.2.1 her.2.1 her.2.2 hep.2.2;have hs:=hal r' hr'
         have hrc_nn:0≤(Ω.card:ℚ)*z6 (extOf r'):=by
           have:0≤ z6 (extOf r'):=by dsimp[z6];positivity
           positivity
         by_cases hf:nestFlag r' =true
         · rw[if_pos hf] at hb ⊢;have hn:=hbo r' hr' hf;nlinarith
         · rw[if_neg hf] at hb ⊢;nlinarith
   _ = (B*(Ω.card:ℚ))* ∑ r' ∈compat,z6 (extOf r'):=by
         rw[mul_sum];refine sum_congr rfl fun _ _ => by ring
   _ = (B*(Ω.card:ℚ))* ∑ g∈G,z6 g:=by rw[sum_image hej]
   _≤(B*(Ω.card:ℚ))*1:=mul_le_mul_of_nonneg_left hel (by positivity)
   _ = B*(Ω.card:ℚ):=mul_one _
lemma z34 {N:ℕ} (hN:0< N) (x:ZMod N) (hx:2*x=0) :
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
lemma z35 {N:ℕ} (hN:0< N) {A:Finset (ZMod N)} (hA:IsValidMod A)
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
  z34 hN _ (by linear_combination a.2.2.2 - b.2.2.2)
 have f:(p1.1 - p1.2) - (p3.1 - p3.2)=0∨
  (N % 2=0∧(p1.1 - p1.2) - (p3.1 - p3.2)=((N / 2:ℕ):ZMod N)):=
  z34 hN _ (by linear_combination a.2.2.2 - c.2.2.2)
 rcases e with h | ⟨_,h2⟩
 · have ⟨ha,hb⟩:=z16 hA hinj a.1 a.2.1 b.1 b.2.1 a.2.2.1 (sub_eq_zero.mp h);exact h12 (Prod.ext ha hb)
 · rcases f with h | ⟨_,h3' ⟩
   · have ⟨ha,hb⟩:=z16 hA hinj a.1 a.2.1 c.1 c.2.1 a.2.2.1 (sub_eq_zero.mp h);exact h13 (Prod.ext ha hb)
   · have g:p2.1 - p2.2=p3.1 - p3.2:=by linear_combination h3' - h2
     have ⟨ha,hb⟩:=z16 hA hinj b.1 b.2.1 c.1 c.2.1 b.2.2.1 g;exact h23 (Prod.ext ha hb)
lemma z36 {p q:ℕ} (hp:1≤ p) (hq:1≤ q) (h3:3≤ p∨3≤ q) :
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
lemma z37 {α:Type*} [DecidableEq α] (E:Finset α) (F:Finset (SRow α))
 (hsub:∀ r' ∈F,r'.1⊆E∧r'.2⊆E∧Disjoint r'.1 r'.2)
 (hcross:z4 F)
 (r:SRow α) (hrF:r∈F) (s t:α) (hs:s∈r.1) (ht:t∈r.2)
 (nestFlag:SRow α→ Bool) (B:ℚ) (hB0:0≤ B)
 (hB:∀ r' ∈F,r' ≠ r→ r'.1∩r.2={t}→ r'.2∩r.1={s}→
  let SP:=r'.1\(r.1∪r.2);let SQ:=r'.2\(r.1∪r.2)
  (SP∪SQ).Nonempty→
  z18 #r.1 #r.2 #SP #SQ+
   (if nestFlag r' =true then
    (1 / 2:ℚ)*z18 #r.1 #r.2 #SP #SQ*
     ((#SP:ℚ)*(#SQ:ℚ) / (((#r.1+#SP:ℕ):ℚ)*((#r.2+#SQ:ℕ):ℚ)))
   else 0)≤ B) :
 let U:=r.1∪r.2
 let nonint:=F.filter fun r' =>r' ≠ r∧(r'.1\U∪r'.2\U).Nonempty
 let imgSet:=Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r s t
 ((imgSet.filter fun π=>∃ r' ∈nonint,z1d π r').card:ℚ)+
  (1 / 2:ℚ)* ∑ r' ∈nonint.filter (fun r' =>nestFlag r' =true),
   ((imgSet.filter fun π=>z2d π r r').card:ℚ)≤
 B*(imgSet.card:ℚ):=by
 intro U nonint imgSet;have c:U⊆E:=union_subset (hsub r hrF).1 (hsub r hrF).2.1
 let goodS:Finset ((U:Finset α) ≃ Fin #U):=Finset.univ.filter fun σ=>
  (σ ⟨t,Finset.mem_union_right _ ht⟩).val<(σ ⟨s,Finset.mem_union_left _ hs⟩).val∧
  (∀ x∈r.1.erase s,∀ (hx:x∈U),(σ ⟨x,hx⟩).val<(σ ⟨t,Finset.mem_union_right _ ht⟩).val)∧
  (∀ y∈r.2.erase t,∀ (hy:y∈U),(σ ⟨s,Finset.mem_union_left _ hs⟩).val<(σ ⟨y,hy⟩).val)
 let fiber:((U:Finset α) ≃ Fin #U)→ Finset (E ≃ Fin #E):=fun σ=>
  Finset.univ.filter fun π=>
   ∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ u).val<(σ v).val
 have e:imgSet=goodS.biUnion fiber:=by
  ext π;simp only[imgSet,mem_filter,mem_univ,true_and,mem_biUnion,goodS,fiber]
  constructor
  · rintro ⟨_,_,hsE,htE,hts,hP,hQ⟩
    let S:Finset (Fin #E):=U.attach.image fun u=>π ⟨u.1,c u.2⟩
    have hS:#S=#U:=by
     have f:Function.Injective (fun u:U=>π ⟨u.1,c u.2⟩):=
      fun a b h=>Subtype.ext (congrArg (fun z:E=>z.1) (π.injective h))
     rw[card_image_of_injective _ f,card_attach]
    let σ:(U:Finset α) ≃ Fin #U:=
     {toFun:=fun u=>(S.orderIsoOfFin hS).symm ⟨π ⟨u.1,c u.2⟩,mem_image.mpr ⟨u,mem_attach _ _,rfl⟩⟩
      invFun:=fun k=>⟨(π.symm (S.orderIsoOfFin hS k).1).1,by
       rcases mem_image.mp (S.orderIsoOfFin hS k).2 with ⟨u,_,hu⟩
       have he:π.symm (S.orderIsoOfFin hS k).1=⟨u.1,c u.2⟩:=by apply π.injective;simpa using hu.symm
       rw[congrArg (fun z:E=>z.1) he];exact u.2⟩
      left_inv:=fun u=>by ext;simp
      right_inv:=fun k=>by apply (S.orderIsoOfFin hS).injective;ext;simp}
    have g:∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ u).val<(σ v).val:=fun u v=>by
     have:=(S.orderIsoOfFin hS).lt_iff_lt (x:=σ u) (y:=σ v)
     simp only[σ,Equiv.coe_fn_mk,OrderIso.apply_symm_apply] at this;exact this
    exact ⟨σ,⟨(g _ _).mp hts,fun x hx hxU=>(g _ _).mp (hP x hx (c hxU)),fun y hy hyU=>(g _ _).mp (hQ y hy (c hyU))⟩,g⟩
  · rintro ⟨σ,⟨hts,hP,hQ⟩,g⟩
    exact ⟨hs,ht,c (Finset.mem_union_left _ hs),c (Finset.mem_union_right _ ht),
     (g _ _).mpr hts,fun x hx hxE=>(g _ _).mpr (hP x hx (Finset.mem_union_left _ (Finset.mem_of_mem_erase hx))),
     fun y hy hyE=>(g _ _).mpr (hQ y hy (Finset.mem_union_right _ (Finset.mem_of_mem_erase hy)))⟩
 have j:(goodS:Set ((U:Finset α) ≃ Fin #U)).PairwiseDisjoint fiber:=by
  intro σ1 _ σ2 _ hne;refine disjoint_left.mpr fun π h1 h2=>hne ?_;have l:=(mem_filter.mp h1).2;have n:=(mem_filter.mp h2).2
  have o:StrictMono (fun k=>σ1 (σ2.symm k)):=fun k1 k2 w=>by
   have:=(l (σ2.symm k1) (σ2.symm k2)).symm.trans (n (σ2.symm k1) (σ2.symm k2))
   exact this.mpr (by simp[w])
  have p:∀ k:Fin #U,σ1 (σ2.symm k)=k:=by
   have q:∀ k:Fin #U,k.val≤(σ1 (σ2.symm k)).val:=fun k=>by
    rcases k with ⟨m,hm⟩;induction m with
    | zero=>exact Nat.zero_le _
    | succ m ih=>
     have w:(σ1 (σ2.symm ⟨m,by omega⟩)).val<(σ1 (σ2.symm ⟨m+1,hm⟩)).val:=
      o (show (⟨m,by omega⟩:Fin #U)<⟨m+1,hm⟩ from by simp)
     exact Nat.lt_of_le_of_lt (ih (by omega)) w
   have hle:∀ k:Fin #U,(σ1 (σ2.symm k)).val≤ k.val:=fun k=>by
    have hb:∀ d:ℕ,∀ (hd:d<#U),(σ1 (σ2.symm ⟨#U - 1 - d,by omega⟩)).val≤#U - 1 - d:=fun d=>by
     induction d with
     | zero=>intro hd;exact Nat.le_sub_one_of_lt (σ1 (σ2.symm ⟨#U - 1 - 0,by omega⟩)).isLt
     | succ d ih=>
      intro hd
      have w:(σ1 (σ2.symm ⟨#U - 1 - (d+1),by omega⟩)).val<(σ1 (σ2.symm ⟨#U - 1 - d,by omega⟩)).val:=
       o (show (⟨#U - 1 - (d+1),by omega⟩:Fin #U)<⟨#U - 1 - d,by omega⟩ from by simp only[Fin.mk_lt_mk];omega)
      have hih:=ih (by omega);omega
    have hk:=hb (#U - 1 - k.val) (by omega)
    have hc:#U - 1 - (#U - 1 - k.val)=k.val:=by omega
    have hfe:(⟨#U - 1 - (#U - 1 - k.val),by omega⟩:Fin #U)=k:=Fin.ext hc;rw[hfe,hc] at hk;exact hk
   intro k;exact Fin.ext (le_antisymm (hle k) (q k))
  ext u;have:=p (σ2 u);simp only[Equiv.symm_apply_apply] at this;exact congrArg Fin.val this
 have hh:∀ (P:(E ≃ Fin #E)→ Prop) [DecidablePred P],
  ((imgSet.filter P).card:ℚ)= ∑ σ∈goodS,(((fiber σ).filter P).card:ℚ):=fun P _ => by
  have hf:imgSet.filter P=goodS.biUnion fun σ=>(fiber σ).filter P:=by
   rw[e,Finset.filter_biUnion]
  have hd:(goodS:Set ((U:Finset α) ≃ Fin #U)).PairwiseDisjoint fun σ=>(fiber σ).filter P:=
   fun σ1 h1 σ2 h2 hne=>Disjoint.mono (filter_subset _ _) (filter_subset _ _) (j h1 h2 hne)
  rw[hf,card_biUnion hd,Nat.cast_sum]
 rw[show ((imgSet.filter fun π=>∃ r' ∈nonint,z1d π r').card:ℚ)=
  ∑ σ∈goodS,(((fiber σ).filter fun π=>∃ r' ∈nonint,z1d π r').card:ℚ) by
  convert hh (fun π=>∃ r' ∈nonint,z1d π r'),
  show (imgSet.card:ℚ)= ∑ σ∈goodS,((fiber σ).card:ℚ) by
   rw[e,card_biUnion j,Nat.cast_sum]]
 have hi: ∑ r' ∈nonint.filter (fun r' =>nestFlag r' =true),((imgSet.filter fun π=>z2d π r r').card:ℚ)=
  ∑ σ∈goodS,∑ r' ∈nonint.filter (fun r' =>nestFlag r' =true),(((fiber σ).filter fun π=>z2d π r r').card:ℚ):=by
  calc _ = ∑ r' ∈nonint.filter (fun r' =>nestFlag r' =true),∑ σ∈goodS,(((fiber σ).filter fun π=>z2d π r r').card:ℚ):=
            sum_congr rfl fun r' _ => by convert hh (fun π=>z2d π r r')
    _ = _:=sum_comm
 rw[hi,mul_sum,← sum_add_distrib,mul_sum]
 exact sum_le_sum fun σ hσ=>by
  have ⟨hts,hP,hQ⟩:=(mem_filter.mp hσ).2;exact z33 E F hsub hcross r hrF s t hs ht σ hts hP hQ nestFlag B hB0 hB
lemma z38 {α:Type*} [DecidableEq α] {E:Finset α} {π:E ≃ Fin #E} {r:SRow α}
 {s1 t1 s2 t2:α} (h1:z1e π r s1 t1) (h2:z1e π r s2 t2):s1=s2∧t1=t2:=by
 constructor
 · by_contra hne;have ha:=h1.2.2.2.2.2.1 s2 (mem_erase.mpr ⟨Ne.symm hne,h2.1⟩) h2.2.2.1;have hb:=h2.2.2.2.2.2.1 s1 (mem_erase.mpr ⟨hne,h1.1⟩) h1.2.2.1;exact lt_asymm (lt_trans ha h1.2.2.2.2.1) (lt_trans hb h2.2.2.2.2.1)
 · by_contra hne;have ha:=h1.2.2.2.2.2.2 t2 (mem_erase.mpr ⟨Ne.symm hne,h2.2.1⟩) h2.2.2.2.1;have hb:=h2.2.2.2.2.2.2 t1 (mem_erase.mpr ⟨hne,h1.2.1⟩) h1.2.2.2.1;exact lt_asymm (lt_trans h1.2.2.2.2.1 ha) (lt_trans h2.2.2.2.2.1 hb)
lemma card_img_total_q {α:Type*} [DecidableEq α] (E:Finset α) (r:SRow α)
 (h1:r.1⊆E) (h2:r.2⊆E) (hd:Disjoint r.1 r.2) (hp:r.1.Nonempty) (hq:r.2.Nonempty) :
 ((Finset.univ.filter fun π:E ≃ Fin #E=>∃ s t,z1e π r s t).card:ℚ)=
 (#E).factorial*z6 r:=by
 have a:(Finset.univ.filter fun π:E ≃ Fin #E=>∃ s t,z1e π r s t)=
  (r.1×ˢ r.2).biUnion fun p=>Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2:=by
  ext π;simp only[mem_filter,mem_univ,true_and,mem_biUnion,mem_product]
  constructor
  · rintro ⟨s,t,h⟩;exact ⟨(s,t),⟨h.1,h.2.1⟩,h⟩
  · rintro ⟨⟨s,t⟩,_,h⟩;exact ⟨s,t,h⟩
 have b:((r.1×ˢ r.2:Finset (α×α)):Set (α×α)).PairwiseDisjoint
  (fun p=>Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2):=by
  intro p1 _ p2 _ hne;refine disjoint_left.mpr fun π ha hb=>hne ?_;have ⟨hs,ht⟩:=z38 (mem_filter.mp ha).2 (mem_filter.mp hb).2;exact Prod.ext hs ht
 rw[a,card_biUnion b,Nat.cast_sum]
 have c:(0:ℚ)<(#r.1:ℚ)*(#r.2:ℚ):=by
  have:=card_pos.mpr hp;have:=card_pos.mpr hq;positivity
 apply mul_right_cancel₀ c.ne';rw[sum_mul,sum_congr rfl fun p hp' =>
  z32 E r h1 h2 hd (mem_product.mp hp').1 (mem_product.mp hp').2]
 simp only[sum_const,card_product,nsmul_eq_mul,Nat.cast_mul];ring
lemma z39 {α:Type*} [DecidableEq α] {E:Finset α} {π:E ≃ Fin #E}
 {r r':SRow α} {s t:α}
 (hr1:r.1⊆E) (hr2:r.2⊆E) (hrd:Disjoint r.1 r.2)
 (hr'1:r'.1⊆E) (hr'2:r'.2⊆E)
 (himg:z1e π r s t) (hsep:z1d π r')
 (hc1:(r'.1∩r.2).Nonempty) (hc2:(r'.2∩r.1).Nonempty)
 (hint:r'.1\(r.1∪r.2)=∅∧r'.2\(r.1∪r.2)=∅)
 (hp:#r.1≤#r'.1) (hq:#r.2≤#r'.2) :
 r'.1=insert t (r.1.erase s)∧r'.2=insert s (r.2.erase t):=by
 have ⟨hP_int,hQ_int⟩:=z23 hr1 hr2 hr'1 hr'2 himg hsep hc1 (by rwa [inter_comm]:(r.1∩r'.2).Nonempty)
 have a:r'.1⊆insert t (r.1.erase s):=fun x hx=>by
  have b:x∈r.1∪r.2:=by
   by_contra h;have:x∈r'.1\(r.1∪r.2):=mem_sdiff.mpr ⟨hx,h⟩
   rw[hint.1] at this;exact notMem_empty x this
  rcases mem_union.mp b with h1 | h2
  · by_cases l:x=s
    · exfalso;have c:s∈r'.2:=(mem_inter.mp (hQ_int ▸ Finset.mem_singleton_self s)).1;have d:=hsep x hx s c (hr'1 hx) (hr'2 c);have he:(⟨x,hr'1 hx⟩:E)=⟨s,hr'2 c⟩:=Subtype.ext l;exact lt_irrefl _ (he ▸ d)
    · exact Finset.mem_insert_of_mem (mem_erase.mpr ⟨l,h1⟩)
  · have:x∈r'.1∩r.2:=mem_inter.mpr ⟨hx,h2⟩;rw[hP_int,mem_singleton] at this;exact this.symm ▸ Finset.mem_insert_self t _
 have e:r'.2⊆insert s (r.2.erase t):=fun y hy=>by
  have f:y∈r.1∪r.2:=by
   by_contra h;have:y∈r'.2\(r.1∪r.2):=mem_sdiff.mpr ⟨hy,h⟩
   rw[hint.2] at this;exact notMem_empty y this
  rcases mem_union.mp f with h1 | h2
  · have:y∈r'.2∩r.1:=mem_inter.mpr ⟨hy,h1⟩;rw[hQ_int,mem_singleton] at this;exact this.symm ▸ Finset.mem_insert_self s _
  · by_cases m:y=t
    · exfalso;have g:t∈r'.1:=(mem_inter.mp (hP_int ▸ Finset.mem_singleton_self t)).1;have d:=hsep t g y hy (hr'1 g) (hr'2 hy);have he:(⟨t,hr'1 g⟩:E)=⟨y,hr'2 hy⟩:=Subtype.ext m.symm;exact lt_irrefl _ (he ▸ d)
    · exact Finset.mem_insert_of_mem (mem_erase.mpr ⟨m,h2⟩)
 have hcard1:#(insert t (r.1.erase s))=#r.1:=by
  have j:t∉r.1.erase s:=fun h=>disjoint_left.mp hrd (Finset.mem_of_mem_erase h) himg.2.1;rw[card_insert_of_notMem j,card_erase_of_mem himg.1]
  have:=card_pos.mpr ⟨s,himg.1⟩;omega
 have hcard2:#(insert s (r.2.erase t))=#r.2:=by
  have k:s∉r.2.erase t:=fun h=>disjoint_right.mp hrd (Finset.mem_of_mem_erase h) himg.1;rw[card_insert_of_notMem k,card_erase_of_mem himg.2.1]
  have:=card_pos.mpr ⟨t,himg.2.1⟩;omega
 exact ⟨eq_of_subset_of_card_le a (by omega),eq_of_subset_of_card_le e (by omega)⟩
lemma mixed_23_bound {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F M:Finset (SRow (ZMod N))} (hMF:M⊆F)
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 (hsz:∀ r∈F,2≤#r.1∧3≤#r.2)
 {δ:ZMod N} (hM:∀ r∈M,#r.1=2∧#r.2=3∧ ∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hother:(∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3))∨
  ∃ δ':ZMod N,∀ r∈F,r∉M→#r.1=2→#r.2=3→ ∑ x∈r.1,x - ∑ x∈r.2,x=δ') :
 ((1+(if (∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3)) then (1 / 9:ℚ) else 2 / 27))*
  ∑ r∈M,z6 r)+ ∑ r∈F\M,z6 r≤1:=by
 have a:(0:ℚ)<(#E).factorial:=by exact_mod_cast Nat.factorial_pos #E
 let uncov:Finset (E ≃ Fin #E):=Finset.univ.filter fun π=>¬∃ r∈F,z1d π r
 have b:(∑ r∈F,((Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r).card:ℚ))+
  (uncov.card:ℚ)≤(#E).factorial:=by
  have c:(F:Set (SRow (ZMod N))).PairwiseDisjoint
   (fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r):=by
   intro r1 hr1 r2 hr2 hi;refine disjoint_left.mpr fun π h1 h2=>?_;have d:=(mem_filter.mp h1).2;have e:=(mem_filter.mp h2).2;have ⟨hc1,hc2⟩:=hcross r1 hr1 r2 hr2 hi;rcases hc1 with ⟨x,hx⟩;rcases hc2 with ⟨y,hy⟩;have f:=mem_inter.mp hx;have g:=mem_inter.mp hy;exact lt_asymm (d x f.1 y g.2 ((hsub r1 hr1).1 f.1) ((hsub r1 hr1).2.1 g.2))
    (e y g.1 x f.2 ((hsub r2 hr2).1 g.1) ((hsub r2 hr2).2.1 f.2))
  have j:Disjoint (F.biUnion fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r) uncov:=
   disjoint_left.mpr fun π h1 h2=>by
    rcases mem_biUnion.mp h1 with ⟨r,hr,hs⟩;exact (mem_filter.mp h2).2 ⟨r,hr,(mem_filter.mp hs).2⟩
  have k:=Finset.card_le_univ ((F.biUnion fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r)∪uncov)
  have l:Fintype.card (E ≃ Fin #E)=(#E).factorial:=by
   rw[Fintype.card_congr (Equiv.equivCongr (Equiv.refl E) (Fintype.equivOfCardEq (by simp:Fintype.card (Fin #E)=Fintype.card E))),
    Fintype.card_perm,Fintype.card_coe]
  rw[card_union_of_disjoint j,card_biUnion c,l] at k;exact_mod_cast k
 have m: ∑ r∈F,((Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r).card:ℚ)=
  (#E).factorial* ∑ r∈F,z6 r:=by
  rw[mul_sum];exact sum_congr rfl fun r hr=>z22 E r (hsub r hr).1 (hsub r hr).2.1 (hsub r hr).2.2
 let goodPair (r:SRow (ZMod N)):Finset (ZMod N×ZMod N):=
  (r.1×ˢ r.2).filter fun p=>¬∃ r' ∈F,r' ≠ r∧r'.1=insert p.2 (r.1.erase p.1)∧r'.2=insert p.1 (r.2.erase p.2)
 have hmult: ∑ r∈M,∑ p∈goodPair r,
  ((uncov.filter fun π=>z1e π r p.1 p.2).card:ℚ)≤3*(uncov.card:ℚ):=by
  have n: ∑ r∈M,∑ p∈goodPair r,((uncov.filter fun π=>z1e π r p.1 p.2).card:ℚ)=
   ∑ π∈uncov,((M.filter fun r=>∃ p∈goodPair r,z1e π r p.1 p.2).card:ℚ):=by
   have o:∀ r∈M,∑ p∈goodPair r,((uncov.filter fun π=>z1e π r p.1 p.2).card:ℚ)=
    ((uncov.filter fun π=>∃ p∈goodPair r,z1e π r p.1 p.2).card:ℚ):=fun r _ => by
    have hd:((goodPair r:Finset (ZMod N×ZMod N)):Set (ZMod N×ZMod N)).PairwiseDisjoint
     (fun p=>uncov.filter fun π=>z1e π r p.1 p.2):=by
     intro p1 _ p2 _ hi;refine disjoint_left.mpr fun π ha hb=>hi ?_;have ⟨hs,ht⟩:=z38 (mem_filter.mp ha).2 (mem_filter.mp hb).2;exact Prod.ext hs ht
    have he:uncov.filter (fun π=>∃ p∈goodPair r,z1e π r p.1 p.2)=
     (goodPair r).biUnion fun p=>uncov.filter fun π=>z1e π r p.1 p.2:=by
     ext π;simp only[mem_biUnion,mem_filter,Prod.exists];tauto
    rw[he,card_biUnion hd,Nat.cast_sum]
   rw[sum_congr rfl o];simp_rw[card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero];exact sum_comm
  rw[n]
  have k:∀ π∈uncov,(M.filter fun r=>∃ p∈goodPair r,z1e π r p.1 p.2).card≤3:=fun π _ => by
   let Sπ:=M.filter fun r=>∃ p∈goodPair r,z1e π r p.1 p.2
   have hc:z4 Sπ:=fun r1 h1 r2 h2 hi=>
    hcross r1 (hMF (mem_filter.mp h1).1) r2 (hMF (mem_filter.mp h2).1) hi
   have hsubπ:∀ r∈Sπ,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2∧(#r.1=2∨#r.2=2):=fun r hr=>
    ⟨(hsub r (hMF (mem_filter.mp hr).1)).1,(hsub r (hMF (mem_filter.mp hr).1)).2.1,
     (hsub r (hMF (mem_filter.mp hr).1)).2.2,Or.inl (hM r (mem_filter.mp hr).1).1⟩
   have q:Sπ.filter (fun r=>∃ s t,z1e π r s t)=Sπ:=Finset.filter_eq_self.mpr fun r hr=>by
    rcases (mem_filter.mp hr).2 with ⟨⟨s,t⟩,_,h⟩;exact ⟨s,t,h⟩
   change #Sπ≤3;rw[← q];exact z2c hsubπ hc
  calc _≤ ∑ π∈uncov,(3:ℚ):=sum_le_sum fun π hπ=>by exact_mod_cast k π hπ
    _ = 3*(uncov.card:ℚ):=by simp[mul_comm]
 have u:∀ r∈M,∀ p∈goodPair r,
  (1 / 18:ℚ)*(#E).factorial*z6 r≤((uncov.filter fun π=>z1e π r p.1 p.2).card:ℚ):=by
  intro r hrM p hpG;have v:=hMF hrM;have ⟨hp1,hp2⟩:=mem_product.mp (mem_filter.mp hpG).1;have w:=(mem_filter.mp hpG).2;have hB:∀ r' ∈F,r' ≠ r→ r'.1∩r.2={p.2}→ r'.2∩r.1={p.1}→
   let SP:=r'.1\(r.1∪r.2);let SQ:=r'.2\(r.1∪r.2)
   (SP∪SQ).Nonempty→
   z18 #r.1 #r.2 #SP #SQ+
    (if (fun _ => false) r' =true then
     (1 / 2:ℚ)*z18 #r.1 #r.2 #SP #SQ*
      ((#SP:ℚ)*(#SQ:ℚ) / (((#r.1+#SP:ℕ):ℚ)*((#r.2+#SQ:ℕ):ℚ)))
    else 0)≤2 / 3:=by
   intro r' _ _ _ _ SP SQ hi;simp only[Bool.false_eq_true,↓reduceIte,add_zero]
   have z:1≤#SP+#SQ:=by
    rcases hi with ⟨x,hx⟩;rcases mem_union.mp hx with h | h
    · have:=card_pos.mpr ⟨x,h⟩;omega
    · have:=card_pos.mpr ⟨x,h⟩;omega
   have hb:=z19 #r.1 #r.2 (#SP+#SQ) #SP #SQ rfl z;rw[(hM r hrM).1,(hM r hrM).2.1] at hb ⊢;norm_num at hb;exact hb
  have hf:=z37 E F hsub hcross r v p.1 p.2 hp1 hp2 (fun _ => false) (2 / 3) (by norm_num) hB
  simp only[Bool.false_eq_true,Finset.filter_false,sum_empty,mul_zero,add_zero] at hf;have hg:∀ π∈Finset.univ.filter (fun π:E ≃ Fin #E=>z1e π r p.1 p.2),
   (∃ r' ∈F,z1d π r')→
   ∃ r' ∈F.filter (fun r' =>r' ≠ r∧(r'.1\(r.1∪r.2)∪r'.2\(r.1∪r.2)).Nonempty),z1d π r':=by
   intro π hπ ⟨r',hr'F,hsep' ⟩;have hh:=(mem_filter.mp hπ).2
   have hi:r' ≠ r:=fun heq=>by
    subst heq;exact lt_asymm hh.2.2.2.2.1 (hsep' p.1 hh.1 p.2 hh.2.1 hh.2.2.1 hh.2.2.2.1)
   refine ⟨r',mem_filter.mpr ⟨hr'F,hi,?_⟩,hsep' ⟩
   by_contra hemp
   rw[Finset.not_nonempty_iff_eq_empty,Finset.union_eq_empty] at hemp;have ⟨hc1,hc2⟩:=hcross r' hr'F r v hi;have hj:=z39 (hsub r v).1 (hsub r v).2.1 (hsub r v).2.2
    (hsub r' hr'F).1 (hsub r' hr'F).2.1 hh hsep' hc1 (by rwa [inter_comm]) hemp
    (by rw[(hM r hrM).1];exact (hsz r' hr'F).1) (by rw[(hM r hrM).2.1];exact (hsz r' hr'F).2)
   exact w ⟨r',hr'F,hi,hj.1,hj.2⟩
  let imgSet:=Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2
  have hk:imgSet.filter (fun π=>∃ r' ∈F,z1d π r')⊆
   imgSet.filter (fun π=>∃ r' ∈F.filter (fun r' =>r' ≠ r∧(r'.1\(r.1∪r.2)∪r'.2\(r.1∪r.2)).Nonempty),z1d π r'):=
   fun π hπ=>mem_filter.mpr ⟨(mem_filter.mp hπ).1,hg π (mem_filter.mp hπ).1 (mem_filter.mp hπ).2⟩
  have hsep_le:((imgSet.filter fun π=>∃ r' ∈F,z1d π r').card:ℚ)≤(2 / 3:ℚ)*(imgSet.card:ℚ):=
   le_trans (by exact_mod_cast card_le_card hk) hf
  have hl:imgSet.filter (fun π=>∃ r' ∈F,z1d π r')∪uncov.filter (fun π=>z1e π r p.1 p.2)=imgSet:=by
   ext π;simp only[imgSet,uncov,mem_union,mem_filter,mem_univ,true_and]
   exact ⟨fun h=>h.elim And.left And.right,fun h=>by by_cases hx:∃ r' ∈F,z1d π r';exact Or.inl ⟨h,hx⟩;exact Or.inr ⟨hx,h⟩⟩
  have hn:Disjoint (imgSet.filter fun π=>∃ r' ∈F,z1d π r') (uncov.filter fun π=>z1e π r p.1 p.2):=
   disjoint_left.mpr fun π h1 h2=>(mem_filter.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).2
  have htot:((imgSet.filter fun π=>∃ r' ∈F,z1d π r').card:ℚ)+
   ((uncov.filter fun π=>z1e π r p.1 p.2).card:ℚ)=(imgSet.card:ℚ):=by
   have h:=card_union_of_disjoint hn;rw[hl] at h;exact_mod_cast h.symm
  have himg_c:(imgSet.card:ℚ)*6=(#E).factorial*z6 r:=by
   have:=z32 E r (hsub r v).1 (hsub r v).2.1 (hsub r v).2.2 hp1 hp2
   rw[(hM r hrM).1,(hM r hrM).2.1] at this;norm_num at this;exact this
  linarith
 have ho:∀ r∈M,(if (∀ r' ∈F,r' ∉M→¬(#r'.1=2∧#r'.2=3)) then (6:ℕ) else 4)≤#(goodPair r):=by
  intro r hrM;have v:=hMF hrM
  have hq:#(r.1×ˢ r.2)=6:=by rw[card_product,(hM r hrM).1,(hM r hrM).2.1]
  have hu:∀ p∈r.1×ˢ r.2,∀ r' ∈M,r' ≠ r→
   r'.1=insert p.2 (r.1.erase p.1)→ r'.2=insert p.1 (r.2.erase p.2)→ False:=by
   intro p hp r' ham _ h1 h2;have ⟨hp1,hp2⟩:=mem_product.mp hp;have hv:p.2∉r.1.erase p.1:=fun h=>disjoint_left.mp (hsub r v).2.2 (Finset.mem_of_mem_erase h) hp2;have hw:p.1∉r.2.erase p.2:=fun h=>disjoint_right.mp (hsub r v).2.2 (Finset.mem_of_mem_erase h) hp1
   have d: ∑ x∈r'.1,x= ∑ x∈r.1,x - p.1+p.2:=by
    rw[h1,sum_insert hv,Finset.sum_erase_eq_sub hp1];ring
   have e: ∑ x∈r'.2,x= ∑ x∈r.2,x - p.2+p.1:=by
    rw[h2,sum_insert hw,Finset.sum_erase_eq_sub hp2];ring
   have hz:2*p.1=2*p.2:=by
    linear_combination (hM r hrM).2.2 - (hM r' ham).2.2+d - e
   have haa:=hinj (hEA ((hsub r v).1 hp1)) (hEA ((hsub r v).2.1 hp2)) hz;exact disjoint_left.mp (hsub r v).2.2 hp1 (haa ▸ hp2)
  by_cases hal:∀ r' ∈F,r' ∉M→¬(#r'.1=2∧#r'.2=3)
  · rw[if_pos hal]
    have heq:goodPair r=r.1×ˢ r.2:=Finset.filter_eq_self.mpr fun p hp ⟨r',hr'F,hi,h1,h2⟩=>by
     by_cases ham:r' ∈M
     · exact hu p hp r' ham hi h1 h2
     · have ⟨hp1,hp2⟩:=mem_product.mp hp;have hv:p.2∉r.1.erase p.1:=fun h=>disjoint_left.mp (hsub r v).2.2 (Finset.mem_of_mem_erase h) hp2;have hw:p.1∉r.2.erase p.2:=fun h=>disjoint_right.mp (hsub r v).2.2 (Finset.mem_of_mem_erase h) hp1;refine hal r' hr'F ham ⟨?_,?_⟩
       · rw[h1,card_insert_of_notMem hv,card_erase_of_mem hp1,(hM r hrM).1]
       · rw[h2,card_insert_of_notMem hw,card_erase_of_mem hp2,(hM r hrM).2.1]
    rw[heq,hq]
  · rw[if_neg hal]
    rcases hother with hno | ⟨δ',hδ' ⟩
    · exact absurd hno hal
    · let bad:=(r.1×ˢ r.2)\goodPair r
      have hbad_le:#bad≤2:=z35 hN hA hinj (δ - δ') bad fun p hp=>by
       have hac:=mem_sdiff.mp hp;have ⟨hp1,hp2⟩:=mem_product.mp hac.1;have had:p.1≠ p.2:=fun h=>disjoint_left.mp (hsub r v).2.2 hp1 (h ▸ hp2)
       have hex:∃ r' ∈F,r' ≠ r∧r'.1=insert p.2 (r.1.erase p.1)∧r'.2=insert p.1 (r.2.erase p.2):=by
        by_contra h;exact hac.2 (mem_filter.mpr ⟨hac.1,h⟩)
       rcases hex with ⟨r',hr'F,hi,h1,h2⟩;have haf:r' ∉M:=fun hm=>hu p hac.1 r' hm hi h1 h2;have hv:p.2∉r.1.erase p.1:=fun h=>disjoint_left.mp (hsub r v).2.2 (Finset.mem_of_mem_erase h) hp2;have hw:p.1∉r.2.erase p.2:=fun h=>disjoint_right.mp (hsub r v).2.2 (Finset.mem_of_mem_erase h) hp1
       have hc1':#r'.1=2:=by rw[h1,card_insert_of_notMem hv,card_erase_of_mem hp1,(hM r hrM).1]
       have hc2':#r'.2=3:=by rw[h2,card_insert_of_notMem hw,card_erase_of_mem hp2,(hM r hrM).2.1]
       have d: ∑ x∈r'.1,x= ∑ x∈r.1,x - p.1+p.2:=by rw[h1,sum_insert hv,Finset.sum_erase_eq_sub hp1];ring
       have e: ∑ x∈r'.2,x= ∑ x∈r.2,x - p.2+p.1:=by rw[h2,sum_insert hw,Finset.sum_erase_eq_sub hp2];ring
       exact ⟨hEA ((hsub r v).1 hp1),hEA ((hsub r v).2.1 hp2),had,
        by linear_combination (hM r hrM).2.2 - hδ' r' hr'F haf hc1' hc2' +d - e⟩
      have hai:=card_sdiff_add_card_eq_card (show goodPair r⊆r.1×ˢ r.2 from filter_subset _ _);rw[hq] at hai;change #bad+#(goodPair r)=6 at hai;omega
 have huncov_ge:(if (∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3)) then (1 / 9:ℚ) else 2 / 27)*
  ((#E).factorial* ∑ r∈M,z6 r)≤(uncov.card:ℚ):=by
  have hsum_lb: ∑ r∈M,(if (∀ r' ∈F,r' ∉M→¬(#r'.1=2∧#r'.2=3)) then (6:ℚ) else 4)*
   ((1 / 18:ℚ)*(#E).factorial*z6 r)≤
   ∑ r∈M,∑ p∈goodPair r,((uncov.filter fun π=>z1e π r p.1 p.2).card:ℚ):=
   sum_le_sum fun r hrM=>calc
    _≤(#(goodPair r):ℚ)*((1 / 18:ℚ)*(#E).factorial*z6 r):=
     mul_le_mul_of_nonneg_right (by have:=ho r hrM;split_ifs at this ⊢ <;> exact_mod_cast this)
      (by dsimp[z6];positivity)
    _ = ∑ _p∈goodPair r,((1 / 18:ℚ)*(#E).factorial*z6 r):=by simp
    _≤ _:=sum_le_sum fun p hpG=>u r hrM p hpG
  have hsum_simp: ∑ r∈M,(if (∀ r' ∈F,r' ∉M→¬(#r'.1=2∧#r'.2=3)) then (6:ℚ) else 4)*
   ((1 / 18:ℚ)*(#E).factorial*z6 r)=
   3*((if (∀ r' ∈F,r' ∉M→¬(#r'.1=2∧#r'.2=3)) then (1 / 9:ℚ) else 2 / 27)*
    ((#E).factorial* ∑ r∈M,z6 r)):=by
   rw[mul_sum,mul_sum,mul_sum]
   refine sum_congr rfl fun r _ => by split_ifs <;> ring
  linarith
 have haj: ∑ r∈F,z6 r= ∑ r∈M,z6 r+ ∑ r∈F\M,z6 r:=by
  rw[← sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hMF]
 rw[m] at b;have hmul:(#E).factorial*(((1+(if (∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3)) then (1 / 9:ℚ) else 2 / 27))*
  ∑ r∈M,z6 r)+ ∑ r∈F\M,z6 r)≤(#E).factorial*1:=by
  rw[haj] at b;linarith
 exact le_of_mul_le_mul_left hmul a
lemma mixed_22_bound {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F M V:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 (hne:∀ r∈F,r.1.Nonempty∧r.2.Nonempty)
 (hshape:∀ r∈F,(#r.1=2∧#r.2=2)∨3≤#r.1∨3≤#r.2)
 (hMV_disj:Disjoint M V) (hMV_sub:M∪V⊆F)
 (hMV_eq:∀ r∈F,(#r.1=2∧#r.2=2)↔r∈M∪V)
 {δ δ':ZMod N}
 (hM:∀ r∈M,#r.1=2∧#r.2=2∧ ∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hV:∀ r∈V,#r.1=2∧#r.2=2∧ ∑ x∈r.1,x - ∑ x∈r.2,x=δ') :
 ∑ r∈F,z5 r≤5 / 16+(#V:ℚ) / 64:=by
 have c:(0:ℚ)<(#E).factorial:=by exact_mod_cast Nat.factorial_pos #E
 have hmass_vs_cost: ∑ r∈F,z5 r≤(5 / 16:ℚ)* ∑ r∈F,z6 r+((#M:ℚ)+(#V:ℚ)) / 96:=by
  have d:∀ r∈F,z5 r≤(5 / 16:ℚ)*z6 r+(if r∈M∪V then (1 / 96:ℚ) else 0):=by
   intro r hr;rw[z9];by_cases h22:#r.1=2∧#r.2=2
   · rw[if_pos ((hMV_eq r hr).mp h22)]
     have:z8 #r.1 #r.2=3 / 8:=by rw[h22.1,h22.2];unfold z8;norm_num [Nat.choose]
     have e:z6 r=1 / 6:=by dsimp[z6];rw[h22.1,h22.2];norm_num [Nat.choose]
     rw[this,e];norm_num
   · rw[if_neg (mt (hMV_eq r hr).mpr h22)];have h3:3≤#r.1∨3≤#r.2:=(hshape r hr).resolve_left h22;have f:=z36 (card_pos.mpr (hne r hr).1) (card_pos.mpr (hne r hr).2) h3
     have g:0≤ z6 r:=by dsimp[z6];positivity
     linarith [mul_le_mul_of_nonneg_right f g]
  calc _≤ ∑ r∈F,((5 / 16:ℚ)*z6 r+if r∈M∪V then (1 / 96:ℚ) else 0):=sum_le_sum d
    _ = (5 / 16:ℚ)* ∑ r∈F,z6 r+((#(M∪V):ℚ) / 96):=by
          rw[sum_add_distrib,← mul_sum,← sum_filter,
              Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hMV_sub]
          simp[div_eq_mul_inv]
    _ = _:=by rw[card_union_of_disjoint hMV_disj,Nat.cast_add]
 let uncov:Finset (E ≃ Fin #E):=Finset.univ.filter fun π=>¬∃ r∈F,z1d π r
 have hcost_ub: ∑ r∈F,z6 r+(uncov.card:ℚ) / (#E).factorial≤1:=by
  have j:(F:Set (SRow (ZMod N))).PairwiseDisjoint
   (fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r):=by
   intro r1 hr1 r2 hr2 hne;refine disjoint_left.mpr fun π h1 h2=>?_;have k:=(mem_filter.mp h1).2;have l:=(mem_filter.mp h2).2;have ⟨hc1,hc2⟩:=hcross r1 hr1 r2 hr2 hne;rcases hc1 with ⟨x,hx⟩;rcases hc2 with ⟨y,hy⟩;have m:=mem_inter.mp hx;have n:=mem_inter.mp hy;exact lt_asymm (k x m.1 y n.2 ((hsub r1 hr1).1 m.1) ((hsub r1 hr1).2.1 n.2))
    (l y n.1 x m.2 ((hsub r2 hr2).1 n.1) ((hsub r2 hr2).2.1 m.2))
  have o:Disjoint (F.biUnion fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r) uncov:=
   disjoint_left.mpr fun π h1 h2=>by
    rcases mem_biUnion.mp h1 with ⟨r,hr,hs⟩;exact (mem_filter.mp h2).2 ⟨r,hr,(mem_filter.mp hs).2⟩
  have q:=Finset.card_le_univ ((F.biUnion fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r)∪uncov)
  have u:Fintype.card (E ≃ Fin #E)=(#E).factorial:=by
   rw[Fintype.card_congr (Equiv.equivCongr (Equiv.refl E) (Fintype.equivOfCardEq (by simp:Fintype.card (Fin #E)=Fintype.card E))),
    Fintype.card_perm,Fintype.card_coe]
  rw[card_union_of_disjoint o,card_biUnion j,u] at q;have v: ∑ r∈F,((Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r).card:ℚ)=
   (#E).factorial* ∑ r∈F,z6 r:=by
   rw[mul_sum];exact sum_congr rfl fun r hr=>z22 E r (hsub r hr).1 (hsub r hr).2.1 (hsub r hr).2.2
  have hle_q:(#E).factorial* ∑ r∈F,z6 r+(uncov.card:ℚ)≤(#E).factorial:=by
   rw[← v];exact_mod_cast q
  field_simp[c.ne'];linarith
 let allT:Finset (SRow (ZMod N)×ZMod N×ZMod N):=
  M.biUnion fun r=>(r.1×ˢ r.2).image fun p=>(r,p.1,p.2)
 let badT:=allT.filter fun tr=>
  ∃ r' ∈F,r' ≠ tr.1∧r'.1=insert tr.2.2 (tr.1.1.erase tr.2.1)∧r'.2=insert tr.2.1 (tr.1.2.erase tr.2.2)
 let goodT:=allT\badT
 have w:#allT=4*#M:=by
  have hd:(M:Set (SRow (ZMod N))).PairwiseDisjoint (fun r=>(r.1×ˢ r.2).image fun p=>(r,p.1,p.2)):=
   fun r1 _ r2 _ hne=>disjoint_left.mpr fun tr h1 h2=>by
    rcases mem_image.mp h1 with ⟨_,_,rfl⟩;rcases mem_image.mp h2 with ⟨_,_,he⟩;exact hne (congrArg Prod.fst he).symm
  rw[card_biUnion hd]
  calc _ = ∑ r∈M,4:=sum_congr rfl fun r hr=>by
            rw[card_image_of_injective _ (fun a b h=>Prod.ext (congrArg (fun z=>z.2.1) h) (congrArg (fun z=>z.2.2) h)),
                card_product,(hM r hr).1,(hM r hr).2.1]
    _ = 4*#M:=by simp[mul_comm]
 have ha:#badT≤2*#V:=by
  have hf:∀ tr∈badT,∃ r' ∈V,r'.1=insert tr.2.2 (tr.1.1.erase tr.2.1)∧r'.2=insert tr.2.1 (tr.1.2.erase tr.2.2):=by
   intro tr htr;have ⟨hall,r',hr'F,hne,h1,h2⟩:=mem_filter.mp htr;rcases mem_biUnion.mp hall with ⟨r,hrM,htr' ⟩;rcases mem_image.mp htr' with ⟨⟨s,t⟩,hp,hteq⟩;have hg:tr.1=r:=(congrArg Prod.fst hteq).symm;have hh:tr.2.1=s:=(congrArg (fun z=>z.2.1) hteq).symm;have hi:tr.2.2=t:=(congrArg (fun z=>z.2.2) hteq).symm;rw[hg,hh,hi] at h1 h2;have ⟨hs,ht⟩:=mem_product.mp hp;have hj:=hMV_sub (Finset.mem_union_left _ hrM);have hk:t∉r.1.erase s:=fun h=>disjoint_left.mp (hsub r hj).2.2 (Finset.mem_of_mem_erase h) ht;have hl:s∉r.2.erase t:=fun h=>disjoint_right.mp (hsub r hj).2.2 (Finset.mem_of_mem_erase h) hs
   have hn:#r'.1=2:=by rw[h1,card_insert_of_notMem hk,card_erase_of_mem hs,(hM r hrM).1]
   have ho:#r'.2=2:=by rw[h2,card_insert_of_notMem hl,card_erase_of_mem ht,(hM r hrM).2.1]
   have hq:=(hMV_eq r' hr'F).mp ⟨hn,ho ⟩;rcases mem_union.mp hq with hr'M | hr'V
   · exfalso
     have k: ∑ x∈r'.1,x= ∑ x∈r.1,x - s+t:=by rw[h1,sum_insert hk,Finset.sum_erase_eq_sub hs];ring
     have l: ∑ x∈r'.2,x= ∑ x∈r.2,x - t+s:=by rw[h2,sum_insert hl,Finset.sum_erase_eq_sub (show t∈r.2 from ht)];ring
     have hu:2*s=2*t:=by linear_combination (hM r hrM).2.2 - (hM r' hr'M).2.2+k - l
     exact disjoint_left.mp (hsub r hj).2.2 hs ((hinj (hEA ((hsub r hj).1 hs)) (hEA ((hsub r hj).2.1 ht)) hu) ▸ ht)
   · exact ⟨r',hr'V,by rwa [hg,hh,hi],by rwa [hg,hh,hi]⟩
  let fib (r':SRow (ZMod N)):=badT.filter fun tr=>
   r'.1=insert tr.2.2 (tr.1.1.erase tr.2.1)∧r'.2=insert tr.2.1 (tr.1.2.erase tr.2.2)
  have hv:badT⊆V.biUnion fib:=fun tr htr=>by
   rcases hf tr htr with ⟨r',hr'V,h1,h2⟩;exact mem_biUnion.mpr ⟨r',hr'V,mem_filter.mpr ⟨htr,h1,h2⟩⟩
  have hw:∀ r' ∈V,#(fib r')≤2:=fun r' hr'V=>by
   let P:=(fib r').image fun tr=>(tr.2.2,tr.2.1)
   have hz:Set.InjOn (fun tr:SRow (ZMod N)×ZMod N×ZMod N=>(tr.2.2,tr.2.1)) (fib r':Set _):=by
    intro tr1 h1 tr2 h2 heq;have haa:tr1.2.2=tr2.2.2:=congrArg Prod.fst heq;have hab:tr1.2.1=tr2.2.1:=congrArg Prod.snd heq;have hm1:=mem_filter.mp h1;have hm2:=mem_filter.mp h2;rcases mem_biUnion.mp (mem_filter.mp hm1.1).1 with ⟨r1,hr1M,htr1⟩;rcases mem_image.mp htr1 with ⟨⟨s1,t1⟩,hp1,hteq1⟩;rcases mem_biUnion.mp (mem_filter.mp hm2.1).1 with ⟨r2,hr2M,htr2⟩;rcases mem_image.mp htr2 with ⟨⟨s2,t2⟩,hp2,hteq2⟩;have hae:=hMV_sub (Finset.mem_union_left _ hr1M);have haf:=hMV_sub (Finset.mem_union_left _ hr2M);have hag:tr1.1=r1:=(congrArg Prod.fst hteq1).symm;have hah:tr1.2.1=s1:=(congrArg (fun z=>z.2.1) hteq1).symm;have hai:tr1.2.2=t1:=(congrArg (fun z=>z.2.2) hteq1).symm;have haj:tr2.1=r2:=(congrArg Prod.fst hteq2).symm;have hak:tr2.2.1=s2:=(congrArg (fun z=>z.2.1) hteq2).symm;have hal:tr2.2.2=t2:=(congrArg (fun z=>z.2.2) hteq2).symm;have ham:s1=s2:=hah.symm.trans (hab.trans hak);have han:t1=t2:=hai.symm.trans (haa.trans hal);have hns1:s1∉r1.1.erase s1:=Finset.notMem_erase _ _;have hnt1:t1∉r1.1.erase s1:=fun h=>disjoint_left.mp (hsub r1 hae).2.2 (Finset.mem_of_mem_erase h) (mem_product.mp hp1).2;have hnt2:t1∉r2.1.erase s1:=fun h=>disjoint_left.mp (hsub r2 haf).2.2 (Finset.mem_of_mem_erase h) (han ▸ (mem_product.mp hp2).2);have haq:s1∉r1.2.erase t1:=fun h=>disjoint_right.mp (hsub r1 hae).2.2 (Finset.mem_of_mem_erase h) (mem_product.mp hp1).1;have har:s1∉r2.2.erase t1:=fun h=>disjoint_right.mp (hsub r2 haf).2.2 (Finset.mem_of_mem_erase h) (ham ▸ (mem_product.mp hp2).1)
    have has:r1.1=insert s1 (r'.1.erase t1):=by
     have he:r'.1=insert t1 (r1.1.erase s1):=by rw[← hag,← hah,← hai];exact hm1.2.1
     rw[he,erase_insert hnt1,insert_erase (mem_product.mp hp1).1]
    have hat:r2.1=insert s1 (r'.1.erase t1):=by
     have he:r'.1=insert t1 (r2.1.erase s1):=by
      have:=hm2.2.1;rw[haj,hak,hal,← ham,← han] at this;exact this
     rw[he,erase_insert hnt2,insert_erase (ham ▸ (mem_product.mp hp2).1)]
    have hau:r1.2=insert t1 (r'.2.erase s1):=by
     have he:r'.2=insert s1 (r1.2.erase t1):=by rw[← hag,← hah,← hai];exact hm1.2.2
     rw[he,erase_insert haq,insert_erase (mem_product.mp hp1).2]
    have hav:r2.2=insert t1 (r'.2.erase s1):=by
     have he:r'.2=insert s1 (r2.2.erase t1):=by
      have:=hm2.2.2;rw[haj,hak,hal,← ham,← han] at this;exact this
     rw[he,erase_insert har,insert_erase (han ▸ (mem_product.mp hp2).2)]
    exact Prod.ext (hag.trans ((Prod.ext (has.trans hat.symm) (hau.trans hav.symm)).trans haj.symm))
     (Prod.ext hab haa)
   rw[← card_image_of_injOn hz];refine z35 hN hA hinj (δ' - δ) P fun p hp=>?_;rcases mem_image.mp hp with ⟨tr,htr,rfl⟩;have hm:=mem_filter.mp htr;rcases mem_biUnion.mp (mem_filter.mp hm.1).1 with ⟨r,hrM,htr' ⟩;rcases mem_image.mp htr' with ⟨⟨s,t⟩,hp',hteq⟩;have hag:tr.1=r:=(congrArg Prod.fst hteq).symm;have hah:tr.2.1=s:=(congrArg (fun z=>z.2.1) hteq).symm;have hai:tr.2.2=t:=(congrArg (fun z=>z.2.2) hteq).symm;have hj:=hMV_sub (Finset.mem_union_left _ hrM);have ⟨hs,ht⟩:=mem_product.mp hp';have hk:t∉r.1.erase s:=fun h=>disjoint_left.mp (hsub r hj).2.2 (Finset.mem_of_mem_erase h) ht;have hl:s∉r.2.erase t:=fun h=>disjoint_right.mp (hsub r hj).2.2 (Finset.mem_of_mem_erase h) hs
   have h1:r'.1=insert t (r.1.erase s):=by rw[← hag,← hah,← hai];exact hm.2.1
   have h2:r'.2=insert s (r.2.erase t):=by rw[← hag,← hah,← hai];exact hm.2.2
   have k: ∑ x∈r'.1,x= ∑ x∈r.1,x - s+t:=by rw[h1,sum_insert hk,Finset.sum_erase_eq_sub hs];ring
   have l: ∑ x∈r'.2,x= ∑ x∈r.2,x - t+s:=by rw[h2,sum_insert hl,Finset.sum_erase_eq_sub (show t∈r.2 from ht)];ring
   rw[hah,hai];exact ⟨hEA ((hsub r hj).2.1 ht),hEA ((hsub r hj).1 hs),
    fun h=>disjoint_right.mp (hsub r hj).2.2 ht (by convert hs using 1),
    by linear_combination (hV r' hr'V).2.2 - (hM r hrM).2.2 - k+l⟩
  calc #badT≤#(V.biUnion fib):=card_le_card hv
    _≤ ∑ r' ∈V,#(fib r'):=Finset.card_biUnion_le
    _≤ ∑ _r' ∈V,2:=sum_le_sum hw
    _ = 2*#V:=by simp[mul_comm]
 have haw:∀ tr∈goodT,(1 / 60:ℚ)*(#E).factorial≤
  ((uncov.filter fun π=>z1e π tr.1 tr.2.1 tr.2.2).card:ℚ):=by
  intro tr htr;have ⟨hall,hnbad⟩:=mem_sdiff.mp htr;rcases mem_biUnion.mp hall with ⟨r,hrM,htr' ⟩;rcases mem_image.mp htr' with ⟨⟨s,t⟩,hp,hteq⟩;have hg:tr.1=r:=(congrArg Prod.fst hteq).symm;have hh:tr.2.1=s:=(congrArg (fun z=>z.2.1) hteq).symm;have hi:tr.2.2=t:=(congrArg (fun z=>z.2.2) hteq).symm;rw[hg,hh,hi];have hj:=hMV_sub (Finset.mem_union_left _ hrM);have ⟨hs,ht⟩:=mem_product.mp hp;have hB:∀ r' ∈F,r' ≠ r→ r'.1∩r.2={t}→ r'.2∩r.1={s}→
   let SP:=r'.1\(r.1∪r.2);let SQ:=r'.2\(r.1∪r.2)
   (SP∪SQ).Nonempty→
   z18 #r.1 #r.2 #SP #SQ+
    (if (fun _ => false) r' =true then
     (1 / 2:ℚ)*z18 #r.1 #r.2 #SP #SQ*
      ((#SP:ℚ)*(#SQ:ℚ) / (((#r.1+#SP:ℕ):ℚ)*((#r.2+#SQ:ℕ):ℚ)))
    else 0)≤3 / 5:=by
   intro r' _ _ _ _ SP SQ hne;simp only[Bool.false_eq_true,↓reduceIte,add_zero]
   have hpos:1≤#SP+#SQ:=by
    rcases hne with ⟨x,hx⟩;rcases mem_union.mp hx with h | h
    · have:=card_pos.mpr ⟨x,h⟩;omega
    · have:=card_pos.mpr ⟨x,h⟩;omega
   have hb:=z19 #r.1 #r.2 (#SP+#SQ) #SP #SQ rfl hpos;rw[(hM r hrM).1,(hM r hrM).2.1] at hb ⊢;norm_num at hb;exact hb
  have hay:=z37 E F hsub hcross r hj s t hs ht (fun _ => false) (3 / 5) (by norm_num) hB
  simp only[Bool.false_eq_true,Finset.filter_false,sum_empty,mul_zero,add_zero] at hay
  let imgSet:=Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r s t
  have haz:imgSet.filter (fun π=>∃ r' ∈F,z1d π r')⊆
   imgSet.filter (fun π=>∃ r' ∈F.filter (fun r' =>r' ≠ r∧(r'.1\(r.1∪r.2)∪r'.2\(r.1∪r.2)).Nonempty),z1d π r'):=by
   intro π hπ;have ⟨hπi,r',hr'F,hsep' ⟩:=mem_filter.mp hπ;have hba:=(mem_filter.mp hπi).2
   have hne:r' ≠ r:=fun heq=>by
    subst heq;exact lt_asymm hba.2.2.2.2.1 (hsep' s hba.1 t hba.2.1 hba.2.2.1 hba.2.2.2.1)
   refine mem_filter.mpr ⟨hπi,r',mem_filter.mpr ⟨hr'F,hne,?_⟩,hsep' ⟩
   by_contra hemp
   rw[Finset.not_nonempty_iff_eq_empty,Finset.union_eq_empty] at hemp
   have hbc:#r'.1=2∧#r'.2=2:=by
    rcases hshape r' hr'F with h | h3 | h3
    · exact h
    · exfalso;have hbd:r'.1⊆r.1∪r.2:=sdiff_eq_empty_iff_subset.mp hemp.1;have ⟨hP_int,hQ_int⟩:=z23 (hsub r hj).1 (hsub r hj).2.1 (hsub r' hr'F).1 (hsub r' hr'F).2.1 hba hsep'
       (hcross r' hr'F r hj hne).1 (hcross r hj r' hr'F hne.symm).1
      have hbe:r'.1⊆insert t (r.1.erase s):=fun x hx=>by
       rcases mem_union.mp (hbd hx) with hx1 | hx2
       · by_cases hxs:x=s
         · exfalso;have hbf:s∈r'.2:=(mem_inter.mp (hQ_int ▸ Finset.mem_singleton_self s)).1;have hlt:=hsep' x hx s hbf ((hsub r' hr'F).1 hx) ((hsub r' hr'F).2.1 hbf);have he:(⟨x,(hsub r' hr'F).1 hx⟩:E)=⟨s,(hsub r' hr'F).2.1 hbf⟩:=Subtype.ext hxs;exact lt_irrefl _ (he ▸ hlt)
         · exact Finset.mem_insert_of_mem (mem_erase.mpr ⟨hxs,hx1⟩)
       · have:x∈r'.1∩r.2:=mem_inter.mpr ⟨hx,hx2⟩;rw[hP_int,mem_singleton] at this;exact this.symm ▸ Finset.mem_insert_self t _
      have hc:=card_le_card hbe;have hk:t∉r.1.erase s:=fun h=>disjoint_left.mp (hsub r hj).2.2 (Finset.mem_of_mem_erase h) ht;rw[card_insert_of_notMem hk,card_erase_of_mem hs,(hM r hrM).1] at hc;omega
    · exfalso;have hbd:r'.2⊆r.1∪r.2:=sdiff_eq_empty_iff_subset.mp hemp.2;have ⟨hP_int,hQ_int⟩:=z23 (hsub r hj).1 (hsub r hj).2.1 (hsub r' hr'F).1 (hsub r' hr'F).2.1 hba hsep'
       (hcross r' hr'F r hj hne).1 (hcross r hj r' hr'F hne.symm).1
      have hbe:r'.2⊆insert s (r.2.erase t):=fun y hy=>by
       rcases mem_union.mp (hbd hy) with hy1 | hy2
       · have:y∈r'.2∩r.1:=mem_inter.mpr ⟨hy,hy1⟩;rw[hQ_int,mem_singleton] at this;exact this.symm ▸ Finset.mem_insert_self s _
       · by_cases hyt:y=t
         · exfalso;have hbh:t∈r'.1:=(mem_inter.mp (hP_int ▸ Finset.mem_singleton_self t)).1;have hlt:=hsep' t hbh y hy ((hsub r' hr'F).1 hbh) ((hsub r' hr'F).2.1 hy);have he:(⟨t,(hsub r' hr'F).1 hbh⟩:E)=⟨y,(hsub r' hr'F).2.1 hy⟩:=Subtype.ext hyt.symm;exact lt_irrefl _ (he ▸ hlt)
         · exact Finset.mem_insert_of_mem (mem_erase.mpr ⟨hyt,hy2⟩)
      have hc:=card_le_card hbe;have hl:s∉r.2.erase t:=fun h=>disjoint_right.mp (hsub r hj).2.2 (Finset.mem_of_mem_erase h) hs;rw[card_insert_of_notMem hl,card_erase_of_mem ht,(hM r hrM).2.1] at hc;omega
   have hsw:=z39 (hsub r hj).1 (hsub r hj).2.1 (hsub r hj).2.2
    (hsub r' hr'F).1 (hsub r' hr'F).2.1 hba hsep' (hcross r' hr'F r hj hne).1
    (by have:=(hcross r' hr'F r hj hne).2;rwa [inter_comm] at this) hemp
    (by rw[(hM r hrM).1,hbc.1]) (by rw[(hM r hrM).2.1,hbc.2])
   exact hnbad (mem_filter.mpr ⟨hall,r',hr'F,hg ▸ hne,
    by rw[hg,hh,hi];exact hsw.1,by rw[hg,hh,hi];exact hsw.2⟩)
  have hsep_le:((imgSet.filter fun π=>∃ r' ∈F,z1d π r').card:ℚ)≤(3 / 5:ℚ)*(imgSet.card:ℚ):=
   le_trans (by exact_mod_cast card_le_card haz) hay
  have hbj:imgSet.filter (fun π=>∃ r' ∈F,z1d π r')∪uncov.filter (fun π=>z1e π r s t)=imgSet:=by
   ext π;simp only[imgSet,uncov,mem_union,mem_filter,mem_univ,true_and]
   exact ⟨fun h=>h.elim And.left And.right,fun h=>by by_cases hx:∃ r' ∈F,z1d π r';exact Or.inl ⟨h,hx⟩;exact Or.inr ⟨hx,h⟩⟩
  have hd_s:Disjoint (imgSet.filter fun π=>∃ r' ∈F,z1d π r') (uncov.filter fun π=>z1e π r s t):=
   disjoint_left.mpr fun π h1 h2=>(mem_filter.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).2
  have htot:((imgSet.filter fun π=>∃ r' ∈F,z1d π r').card:ℚ)+
   ((uncov.filter fun π=>z1e π r s t).card:ℚ)=(imgSet.card:ℚ):=by
   have h:=card_union_of_disjoint hd_s;rw[hbj] at h;exact_mod_cast h.symm
  have himg_c:(imgSet.card:ℚ)*24=(#E).factorial:=by
   have:=z32 E r (hsub r hj).1 (hsub r hj).2.1 (hsub r hj).2.2 hs ht
   have e:z6 r=1 / 6:=by dsimp[z6];rw[(hM r hrM).1,(hM r hrM).2.1];norm_num [Nat.choose]
   rw[(hM r hrM).1,(hM r hrM).2.1,e] at this;norm_num at this;linarith
  linarith
 have hbl: ∑ tr∈goodT,((uncov.filter fun π=>z1e π tr.1 tr.2.1 tr.2.2).card:ℚ)≤2*(uncov.card:ℚ):=by
  have hbm: ∑ tr∈goodT,((uncov.filter fun π=>z1e π tr.1 tr.2.1 tr.2.2).card:ℚ)=
   ∑ π∈uncov,((goodT.filter fun tr=>z1e π tr.1 tr.2.1 tr.2.2).card:ℚ):=by
   simp_rw[card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero];exact sum_comm
  rw[hbm]
  have q:∀ π∈uncov,(goodT.filter fun tr=>z1e π tr.1 tr.2.1 tr.2.2).card≤2:=fun π _ => by
   let Sπ:=(goodT.filter fun tr=>z1e π tr.1 tr.2.1 tr.2.2).image Prod.fst
   have hbn:Set.InjOn Prod.fst ((goodT.filter fun tr=>z1e π tr.1 tr.2.1 tr.2.2):Set (SRow (ZMod N)×ZMod N×ZMod N)):=by
    intro tr1 h1 tr2 h2 heq;have hi1:=(mem_filter.mp h1).2;have hi2:=(mem_filter.mp h2).2;rw[heq] at hi1;have ⟨hs,ht⟩:=z38 hi1 hi2;exact Prod.ext heq (Prod.ext hs ht)
   rw[← card_image_of_injOn hbn]
   have hSπ_M:∀ r∈Sπ,r∈M:=fun r hr=>by
    rcases mem_image.mp hr with ⟨tr,htr,rfl⟩;rcases mem_biUnion.mp (mem_sdiff.mp (mem_filter.mp htr).1).1 with ⟨r0,hr0M,htr0⟩;rcases mem_image.mp htr0 with ⟨_,_,hte⟩;exact (congrArg Prod.fst hte).symm ▸ hr0M
   have hsubπ:∀ r∈Sπ,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2∧#r.1=2∧#r.2=2:=fun r hr=>
    ⟨(hsub r (hMV_sub (Finset.mem_union_left _ (hSπ_M r hr)))).1,
     (hsub r (hMV_sub (Finset.mem_union_left _ (hSπ_M r hr)))).2.1,
     (hsub r (hMV_sub (Finset.mem_union_left _ (hSπ_M r hr)))).2.2,
     (hM r (hSπ_M r hr)).1,(hM r (hSπ_M r hr)).2.1⟩
   have hcrπ:z4 Sπ:=fun r1 h1 r2 h2 hne=>
    hcross r1 (hMV_sub (Finset.mem_union_left _ (hSπ_M r1 h1))) r2 (hMV_sub (Finset.mem_union_left _ (hSπ_M r2 h2))) hne
   have heqS:Sπ.filter (fun r=>∃ s t,z1e π r s t)=Sπ:=Finset.filter_eq_self.mpr fun r hr=>by
    rcases mem_image.mp hr with ⟨tr,htr,rfl⟩;exact ⟨tr.2.1,tr.2.2,(mem_filter.mp htr).2⟩
   change #Sπ≤2;rw[← heqS];exact z2b hsubπ hcrπ
  calc _≤ ∑ π∈uncov,(2:ℚ):=sum_le_sum fun π hπ=>by exact_mod_cast q π hπ
    _ = 2*(uncov.card:ℚ):=by simp[mul_comm]
 have hbs:(4*(#M:ℚ) - 2*(#V:ℚ))≤(#goodT:ℚ):=by
  have hs:=card_sdiff_add_card_eq_card (show badT⊆allT from filter_subset _ _)
  have hs_q:(#goodT:ℚ)+(#badT:ℚ)=(#allT:ℚ):=by exact_mod_cast hs
  have ha_q:(#allT:ℚ)=4*(#M:ℚ):=by exact_mod_cast w
  have hb_q:(#badT:ℚ)≤2*(#V:ℚ):=by exact_mod_cast ha
  linarith
 have huncov_lb:((#M:ℚ) - (#V:ℚ) / 2) / 30≤(uncov.card:ℚ) / (#E).factorial:=by
  have hbt:(#goodT:ℚ)*((1 / 60:ℚ)*(#E).factorial)≤2*(uncov.card:ℚ):=by
   calc _ = ∑ _tr∈goodT,((1 / 60:ℚ)*(#E).factorial):=by simp
     _≤ ∑ tr∈goodT,((uncov.filter fun π=>z1e π tr.1 tr.2.1 tr.2.2).card:ℚ):=sum_le_sum haw
     _≤ _:=hbl
  have h4:(4*(#M:ℚ) - 2*(#V:ℚ))*((1 / 60:ℚ)*(#E).factorial)≤2*(uncov.card:ℚ):=
   le_trans (mul_le_mul_of_nonneg_right hbs (by positivity)) hbt
  field_simp[c.ne'];linarith
 linarith
lemma z3a {α:Type*} [DecidableEq α] (U:Finset α) (hU:#U=6)
 (a b:α) (ha:a∉U) (hb:b∉U) (hab:a≠ b) (σ0:(U:Finset α) ≃ Fin #U) :
 (Finset.univ.filter fun τ:(insert a (insert b U):Finset α) ≃ Fin #(insert a (insert b U))=>
  (∀ u v:U,(τ ⟨u.1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)⟩).val <
   (τ ⟨v.1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem v.2)⟩).val↔
   (σ0 u).val<(σ0 v).val)∧
  (τ ⟨a,Finset.mem_insert_self a _⟩).val<3∧
  5≤(τ ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val).card≤9:=by
 let W:Finset α:=insert a (insert b U)
 have hW:#W=8:=by
  have c:a∉insert b U:=by simp[hab,ha]
  rw[card_insert_of_notMem c,card_insert_of_notMem hb,hU]
 let S:=Finset.univ.filter fun τ:W ≃ Fin #W=>
  (∀ u v:U,(τ ⟨u.1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)⟩).val <
   (τ ⟨v.1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem v.2)⟩).val↔
   (σ0 u).val<(σ0 v).val)∧
  (τ ⟨a,Finset.mem_insert_self a _⟩).val<3∧
  5≤(τ ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val
 let T:=Finset.range 3×ˢ Finset.Ico 5 8
 have hT:#T=9:=by decide
 rw[← hT];refine Finset.card_le_card_of_injOn
  (fun τ=>((τ ⟨a,Finset.mem_insert_self a _⟩).val,
   (τ ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val)) ?_ ?_
 · intro τ hτ;have ⟨_,hp,hl⟩:=(mem_filter.mp hτ).2;have hblt:(τ ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val<#W:=(τ _).isLt
   exact mem_product.mpr ⟨mem_range.mpr hp,Finset.mem_Ico.mpr ⟨hl,show (τ ⟨b,_⟩).val<8 by omega⟩⟩
 · intro τ1 h1 τ2 h2 heq
   have e:=(mem_filter.mp h1).2.1;have f:=(mem_filter.mp h2).2.1;have g:(τ1 ⟨a,Finset.mem_insert_self a _⟩).val=(τ2 ⟨a,Finset.mem_insert_self a _⟩).val:=
    congrArg Prod.fst heq
   have j:(τ1 ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val=
    (τ2 ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val:=congrArg Prod.snd heq
   have l:U.attach.image (fun u=>τ1 ⟨u.1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)⟩)=
    U.attach.image (fun u=>τ2 ⟨u.1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)⟩):=by
    have n:∀ (τ:W ≃ Fin #W) (k:Fin #W),
     k∈U.attach.image (fun u=>τ ⟨u.1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)⟩)↔
     k≠τ ⟨a,Finset.mem_insert_self a _⟩∧k≠τ ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩:=by
     intro τ k;constructor
     · intro hk;rcases mem_image.mp hk with ⟨u,_,rfl⟩
       exact ⟨fun h=>ha (by have he:u.1=a:=congrArg (fun z:W=>z.1) (τ.injective h);exact he ▸ u.2),
        fun h=>hb (by have he:u.1=b:=congrArg (fun z:W=>z.1) (τ.injective h);exact he ▸ u.2)⟩
     · intro ⟨hna,hnb⟩
       have hw:=(τ.symm k).2;rcases mem_insert.mp hw with h | h
       · exact absurd (by have:=τ.apply_symm_apply k;rw[← this];exact congrArg τ (Subtype.ext h)) hna
       · rcases mem_insert.mp h with h | h
         · exact absurd (by have:=τ.apply_symm_apply k;rw[← this];exact congrArg τ (Subtype.ext h)) hnb
         · exact mem_image.mpr ⟨⟨(τ.symm k).1,h⟩,mem_attach _ _,τ.apply_symm_apply k⟩
    ext k;rw[n τ1,n τ2,show τ1 ⟨a,_⟩=τ2 ⟨a,_⟩ from Fin.ext g,
     show τ1 ⟨b,_⟩=τ2 ⟨b,_⟩ from Fin.ext j]
   have p:∀ u:U,
    τ1 ⟨u.1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)⟩=
    τ2 ⟨u.1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)⟩:=by
    let S1:=U.attach.image fun u=>τ1 ⟨u.1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)⟩
    have q:#S1=#U:=by
     have r:Function.Injective (fun u:U=>τ1 ⟨u.1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)⟩):=
      fun x y h=>Subtype.ext (congrArg (fun z:W=>z.1) (τ1.injective h))
     exact (card_image_of_injective _ r).trans card_attach
    have s:StrictMono (fun k:Fin #U=>τ1 ⟨(σ0.symm k).1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (σ0.symm k).2)⟩):=
     fun k1 k2 hp=>(e (σ0.symm k1) (σ0.symm k2)).mpr (by simpa using hp)
    have t:StrictMono (fun k:Fin #U=>τ2 ⟨(σ0.symm k).1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (σ0.symm k).2)⟩):=
     fun k1 k2 hp=>(f (σ0.symm k1) (σ0.symm k2)).mpr (by simpa using hp)
    have hc:∀ k:Fin #U,
     τ1 ⟨(σ0.symm k).1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (σ0.symm k).2)⟩=
     τ2 ⟨(σ0.symm k).1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (σ0.symm k).2)⟩:=by
     let f1:Fin #U→ S1:=fun k=>⟨τ1 ⟨(σ0.symm k).1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (σ0.symm k).2)⟩,
      mem_image.mpr ⟨σ0.symm k,mem_attach _ _,rfl⟩⟩
     let f2:Fin #U→ S1:=fun k=>⟨τ2 ⟨(σ0.symm k).1,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (σ0.symm k).2)⟩,
      by dsimp only[S1];rw[l];exact mem_image.mpr ⟨σ0.symm k,mem_attach _ _,rfl⟩⟩
     have hb1:Function.Bijective f1:=(Fintype.bijective_iff_injective_and_card f1).mpr
      ⟨fun x y h=>σ0.symm.injective (Subtype.ext (congrArg (fun z:W=>z.1) (τ1.injective (congrArg Subtype.val h)))),
       by rw[Fintype.card_fin,Fintype.card_coe,q]⟩
     have hb2:Function.Bijective f2:=(Fintype.bijective_iff_injective_and_card f2).mpr
      ⟨fun x y h=>σ0.symm.injective (Subtype.ext (congrArg (fun z:W=>z.1) (τ2.injective (congrArg Subtype.val h)))),
       by rw[Fintype.card_fin,Fintype.card_coe,q]⟩
     let o1:Fin #U ≃o S1:={Equiv.ofBijective f1 hb1 with map_rel_iff':=fun {x y}=>(show StrictMono f1 from fun _ _ h=>s h).le_iff_le}
     let o2:Fin #U ≃o S1:={Equiv.ofBijective f2 hb2 with map_rel_iff':=fun {x y}=>(show StrictMono f2 from fun _ _ h=>t h).le_iff_le}
     have hh:o1=o2:=by
      have hid:∀ k:Fin #U,o1.symm (o2 k)=k:=by
       have hj:StrictMono (fun k=>o1.symm (o2 k)):=fun x y h=>o1.symm.strictMono (o2.strictMono h)
       have hl:∀ k:Fin #U,k.val≤(o1.symm (o2 k)).val:=fun k=>by
        rcases k with ⟨m,hm⟩;induction m with
        | zero=>exact Nat.zero_le _
        | succ m ih=>exact Nat.lt_of_le_of_lt (ih (by omega)) (hj (show (⟨m,by omega⟩:Fin #U)<⟨m+1,hm⟩ from by simp))
       have hle:∀ k:Fin #U,(o1.symm (o2 k)).val≤ k.val:=fun k=>by
        have ho:∀ d:ℕ,∀ (hd:d<#U),(o1.symm (o2 ⟨#U - 1 - d,by omega⟩)).val≤#U - 1 - d:=fun d=>by
         induction d with
         | zero=>intro hd;exact Nat.le_sub_one_of_lt (o1.symm (o2 ⟨#U - 1 - 0,by omega⟩)).isLt
         | succ d ih=>
          intro hd
          have hp:(o1.symm (o2 ⟨#U - 1 - (d+1),by omega⟩)).val<(o1.symm (o2 ⟨#U - 1 - d,by omega⟩)).val:=
           hj (show (⟨#U - 1 - (d+1),by omega⟩:Fin #U)<⟨#U - 1 - d,by omega⟩ from by simp only[Fin.mk_lt_mk];omega)
          have hih:=ih (by omega);omega
        have hk:=ho (#U - 1 - k.val) (by omega)
        have hq:#U - 1 - (#U - 1 - k.val)=k.val:=by omega
        rw[show (⟨#U - 1 - (#U - 1 - k.val),by omega⟩:Fin #U)=k from Fin.ext hq,hq] at hk;exact hk
       intro k;exact Fin.ext (le_antisymm (hle k) (hl k))
      ext k;exact congrArg (fun z:S1=>z.1.val) (show o1 k=o2 k by have h:=congrArg o1 (hid k);rw[o1.apply_symm_apply] at h;exact h.symm)
     intro k;exact congrArg (fun z:S1=>z.1) (congrArg (fun o:Fin #U ≃o S1=>o k) hh)
    intro u;simpa using hc (σ0 u)
   ext w;rcases mem_insert.mp w.2 with hw | hw
   · rw[show w=⟨a,Finset.mem_insert_self a _⟩ from Subtype.ext hw];exact g
   · rcases mem_insert.mp hw with hw | hw
     · rw[show w=⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩ from Subtype.ext hw];exact j
     · exact congrArg Fin.val (p ⟨w.1,hw⟩)
lemma z3b {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (j:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (r':SRow (ZMod N)) (hr'F:r' ∈F) (h3p:#r'.1=3) (h3q:#r'.2=3) :
 let R4:=F.filter fun r=>#r.1=4∧#r.2=4
 ((Finset.univ.filter fun π:E ≃ Fin #E=>
  z1d π r' ∧∃ r∈R4,r'.1∪r'.2⊆r.1∪r.2∧∃ s t,z1e π r s t).card:ℚ)≤
 (9 / 56:ℚ)*(#E).factorial*z6 r':=by
 intro R4
 let U:=r'.1∪r'.2
 have c:U⊆E:=union_subset (hsub r' hr'F).1 (hsub r' hr'F).2.1;have e:Disjoint r'.1 r'.2:=(hsub r' hr'F).2.2
 have f:#U=6:=by rw[card_union_of_disjoint e,h3p,h3q]
 let goodS:Finset ((U:Finset (ZMod N)) ≃ Fin #U):=Finset.univ.filter fun σ0=>
  ∀ x∈r'.1,∀ y∈r'.2,∀ (hx:x∈U) (hy:y∈U),(σ0 ⟨x,hx⟩).val<(σ0 ⟨y,hy⟩).val
 let fiber (σ0:(U:Finset (ZMod N)) ≃ Fin #U):Finset (E ≃ Fin #E):=
  Finset.univ.filter fun π=>
   ∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ0 u).val<(σ0 v).val
 let bad:=Finset.univ.filter fun π:E ≃ Fin #E=>
  z1d π r' ∧∃ r∈R4,U⊆r.1∪r.2∧∃ s t,z1e π r s t
 have g:bad⊆goodS.biUnion fun σ0=>(fiber σ0).filter fun π=>
  ∃ r∈R4,U⊆r.1∪r.2∧∃ s t,z1e π r s t:=by
  intro π hπ;have ⟨hbc,hr4⟩:=(mem_filter.mp hπ).2
  let S:Finset (Fin #E):=U.attach.image fun u=>π ⟨u.1,c u.2⟩
  have hS:#S=#U:=by
   have j:Function.Injective (fun u:U=>π ⟨u.1,c u.2⟩):=
    fun a b h=>Subtype.ext (congrArg (fun z:E=>z.1) (π.injective h))
   exact (card_image_of_injective _ j).trans card_attach
  let σ0:(U:Finset (ZMod N)) ≃ Fin #U:=
   {toFun:=fun u=>(S.orderIsoOfFin hS).symm ⟨π ⟨u.1,c u.2⟩,mem_image.mpr ⟨u,mem_attach _ _,rfl⟩⟩
    invFun:=fun k=>⟨(π.symm (S.orderIsoOfFin hS k).1).1,by
     rcases mem_image.mp (S.orderIsoOfFin hS k).2 with ⟨u,_,hu⟩
     have he:π.symm (S.orderIsoOfFin hS k).1=⟨u.1,c u.2⟩:=by apply π.injective;simpa using hu.symm
     rw[congrArg (fun z:E=>z.1) he];exact u.2⟩
    left_inv:=fun u=>by ext;simp
    right_inv:=fun k=>by apply (S.orderIsoOfFin hS).injective;ext;simp}
  have l:∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ0 u).val<(σ0 v).val:=fun u v=>by
   have:=(S.orderIsoOfFin hS).lt_iff_lt (x:=σ0 u) (y:=σ0 v)
   simp only[σ0,Equiv.coe_fn_mk,OrderIso.apply_symm_apply] at this;exact this
  exact mem_biUnion.mpr ⟨σ0,mem_filter.mpr ⟨mem_univ _,fun x hx y hy ho hs=>
   (l ⟨x,ho⟩ ⟨y,hs⟩).mp (hbc x hx y hy (c ho) (c hs))⟩,
   mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,l⟩,hr4⟩⟩
 have n:∀ σ0∈goodS,
  (((fiber σ0).filter fun π=>∃ r∈R4,U⊆r.1∪r.2∧∃ s t,z1e π r s t).card:ℚ)≤
  (9 / 56:ℚ)*((fiber σ0).card:ℚ):=by
  intro σ0 hσ0;have hσsep:=(mem_filter.mp hσ0).2;by_cases hex:∃ π∈fiber σ0,∃ r∈R4,U⊆r.1∪r.2∧∃ s t,z1e π r s t
  · rcases hex with ⟨π0,hπ0,r0,hr0,hUr0,s0,t0,himg0⟩;have o:=(mem_filter.mp hπ0).2;have p:=(mem_filter.mp hr0).1;have q:=(mem_filter.mp hr0).2.1;have h4q:=(mem_filter.mp hr0).2.2
    have hc:r' ≠ r0:=fun heq=>by rw[heq] at h3p;omega
    have hf:z1d π0 r':=fun x hx y hy hxE hyE=>
     (o ⟨x,Finset.mem_union_left _ hx⟩ ⟨y,Finset.mem_union_right _ hy⟩).mpr (hσsep x hx y hy _ _)
    have ⟨hc1,hc2⟩:=hcross r' hr'F r0 p hc;have ⟨hP_int,hQ_int⟩:=z23 (hsub r0 p).1 (hsub r0 p).2.1
     (hsub r' hr'F).1 (hsub r' hr'F).2.1 himg0 hf hc1 (hcross r0 p r' hr'F hc.symm).1
    have hg:t0∈r'.1:=(mem_inter.mp (hP_int ▸ Finset.mem_singleton_self t0)).1;have hj:s0∈r'.2:=(mem_inter.mp (hQ_int ▸ Finset.mem_singleton_self s0)).1
    have hl:r'.1.erase t0⊆r0.1.erase s0:=fun x hx=>by
     have hn:=mem_erase.mp hx;have ho:=hUr0 (Finset.mem_union_left _ hn.2);rcases mem_union.mp ho with h1 | h2
     · exact mem_erase.mpr ⟨fun h=>disjoint_left.mp e hn.2 (h ▸ hj),h1⟩
     · have:x∈r'.1∩r0.2:=mem_inter.mpr ⟨hn.2,h2⟩;rw[hP_int,mem_singleton] at this;exact absurd this hn.1
    have hp:r'.2.erase s0⊆r0.2.erase t0:=fun y hy=>by
     have hq:=mem_erase.mp hy;have hs:=hUr0 (Finset.mem_union_right _ hq.2);rcases mem_union.mp hs with h1 | h2
     · have:y∈r'.2∩r0.1:=mem_inter.mpr ⟨hq.2,h1⟩;rw[hQ_int,mem_singleton] at this;exact absurd this hq.1
     · exact mem_erase.mpr ⟨fun h=>disjoint_right.mp e hq.2 (h ▸ hg),h2⟩
    have hca:#((r0.1.erase s0)\(r'.1.erase t0))=1:=by
     rw[Finset.card_sdiff_of_subset hl,card_erase_of_mem himg0.1,card_erase_of_mem hg,q,h3p]
    have hcb:#((r0.2.erase t0)\(r'.2.erase s0))=1:=by
     rw[Finset.card_sdiff_of_subset hp,card_erase_of_mem himg0.2.1,card_erase_of_mem hj,h4q,h3q]
    rcases card_eq_one.mp hca with ⟨a,ha_eq⟩;rcases card_eq_one.mp hcb with ⟨b,hb_eq⟩;have hac:=mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a);have had:=mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b);have hae:a∈r0.1:=Finset.mem_of_mem_erase hac.1;have haf:b∈r0.2:=Finset.mem_of_mem_erase had.1
    have hag:a∉U:=fun hU=>by
     rcases mem_union.mp hU with h1 | h2
     · exact hac.2 (mem_erase.mpr ⟨fun h=>disjoint_left.mp (hsub r0 p).2.2 hae (h ▸ himg0.2.1),h1⟩)
     · have:a∈r0.1∩r'.2:=mem_inter.mpr ⟨hae,h2⟩;rw[inter_comm,hQ_int,mem_singleton] at this;exact (mem_erase.mp hac.1).1 this
    have hah:b∉U:=fun hU=>by
     rcases mem_union.mp hU with h1 | h2
     · have:b∈r'.1∩r0.2:=mem_inter.mpr ⟨h1,haf⟩;rw[hP_int,mem_singleton] at this;exact (mem_erase.mp had.1).1 this
     · exact had.2 (mem_erase.mpr ⟨fun h=>disjoint_right.mp (hsub r0 p).2.2 haf (h ▸ himg0.1),h2⟩)
    have hab:a≠ b:=fun h=>disjoint_left.mp (hsub r0 p).2.2 hae (h ▸ haf)
    have haj:r0.1=insert a (insert s0 (r'.1.erase t0)):=by
     ext x;constructor
     · intro hx
       by_cases hxs:x=s0
       · rw[hxs];exact Finset.mem_insert_of_mem (Finset.mem_insert_self s0 _)
       · by_cases hxm:x∈r'.1.erase t0
         · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxm)
         · have:x∈(r0.1.erase s0)\(r'.1.erase t0):=mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxs,hx⟩,hxm⟩;rw[ha_eq,mem_singleton] at this;rw[this];exact Finset.mem_insert_self a _
     · intro hx;rcases mem_insert.mp hx with rfl | hx
       · exact hae
       · rcases mem_insert.mp hx with rfl | hx
         · exact himg0.1
         · exact Finset.mem_of_mem_erase (hl hx)
    have hak:r0.2=insert b (insert t0 (r'.2.erase s0)):=by
     ext y;constructor
     · intro hy
       by_cases hyt:y=t0
       · rw[hyt];exact Finset.mem_insert_of_mem (Finset.mem_insert_self t0 _)
       · by_cases hym:y∈r'.2.erase s0
         · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hym)
         · have:y∈(r0.2.erase t0)\(r'.2.erase s0):=mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyt,hy⟩,hym⟩;rw[hb_eq,mem_singleton] at this;rw[this];exact Finset.mem_insert_self b _
     · intro hy;rcases mem_insert.mp hy with rfl | hy
       · exact haf
       · rcases mem_insert.mp hy with rfl | hy
         · exact himg0.2.1
         · exact Finset.mem_of_mem_erase (hp hy)
    have hal:a - b=2*(t0 - s0):=by
     have hns:s0∉r'.1.erase t0:=fun h=>disjoint_left.mp e (Finset.mem_of_mem_erase h) hj;have hnt:t0∉r'.2.erase s0:=fun h=>disjoint_right.mp e (Finset.mem_of_mem_erase h) hg
     have hna:a∉insert s0 (r'.1.erase t0):=by
      simp only[mem_insert,not_or];exact ⟨fun h=>hag (h ▸ Finset.mem_union_right _ hj),fun h=>hag (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))⟩
     have hnb:b∉insert t0 (r'.2.erase s0):=by
      simp only[mem_insert,not_or];exact ⟨fun h=>hah (h ▸ Finset.mem_union_left _ hg),fun h=>hah (Finset.mem_union_right _ (Finset.mem_of_mem_erase h))⟩
     have hs1: ∑ x∈r0.1,x=a+s0+(∑ x∈r'.1,x - t0):=by
      rw[haj,sum_insert hna,sum_insert hns,Finset.sum_erase_eq_sub hg];ring
     have hs2: ∑ y∈r0.2,y=b+t0+(∑ y∈r'.2,y - s0):=by
      rw[hak,sum_insert hnb,sum_insert hnt,Finset.sum_erase_eq_sub hj];ring
     linear_combination hdisp r0 p - hdisp r' hr'F - hs1+hs2
    let W:Finset (ZMod N):=insert a (insert b U)
    have hUW:U⊆W:=fun x hx=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx);have hWE:W⊆E:=Finset.insert_subset ((hsub r0 p).1 hae) (Finset.insert_subset ((hsub r0 p).2.1 haf) c)
    have hWc:#W=8:=by
     rw[card_insert_of_notMem (by simp[hab,hag]),card_insert_of_notMem hah,f]
    let P_end:(W ≃ Fin #W)→ Prop:=fun τ=>
     (τ ⟨a,Finset.mem_insert_self a _⟩).val<3∧
     5≤(τ ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val
    have haw:(fiber σ0).filter (fun π=>∃ r∈R4,U⊆r.1∪r.2∧∃ s t,z1e π r s t)⊆
     Finset.univ.filter fun π:E ≃ Fin #E=>
      (∀ u v:U,(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ0 u).val<(σ0 v).val)∧
      ∃ τ:W ≃ Fin #W,P_end τ∧
       ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val:=by
     intro π hπ;have ⟨hπf,r,hr4,hUr,s,t,himg⟩:=mem_filter.mp hπ;have l:=(mem_filter.mp hπf).2;have hrF:=(mem_filter.mp hr4).1;have h4p':=(mem_filter.mp hr4).2.1;have h4q':=(mem_filter.mp hr4).2.2
     have hne:r' ≠ r:=fun heq=>by rw[heq] at h3p;omega
     have hbc:z1d π r':=fun x hx y hy hxE hyE=>
      (l ⟨x,Finset.mem_union_left _ hx⟩ ⟨y,Finset.mem_union_right _ hy⟩).mpr (hσsep x hx y hy _ _)
     have ⟨hc1',hc2' ⟩:=hcross r' hr'F r hrF hne;have ⟨hPi,hQi⟩:=z23 (hsub r hrF).1 (hsub r hrF).2.1 (hsub r' hr'F).1 (hsub r' hr'F).2.1
      himg hbc hc1' (hcross r hrF r' hr'F hne.symm).1
     have hbd:t∈r'.1:=(mem_inter.mp (hPi ▸ Finset.mem_singleton_self t)).1;have hbe:s∈r'.2:=(mem_inter.mp (hQi ▸ Finset.mem_singleton_self s)).1
     have hbf:t=t0:=by
      by_contra hnet
      have h1:(σ0 ⟨t0,Finset.mem_union_left _ hg⟩).val<(σ0 ⟨t,Finset.mem_union_left _ hbd⟩).val:=by
       have hbg:t0∈r.1.erase s:=by
        rcases mem_union.mp (hUr (Finset.mem_union_left _ hg)) with hh | hh
        · exact mem_erase.mpr ⟨fun h=>disjoint_left.mp e hg (h ▸ hbe),hh⟩
        · have:t0∈r'.1∩r.2:=mem_inter.mpr ⟨hg,hh⟩;rw[hPi,mem_singleton] at this;exact absurd this (Ne.symm hnet)
       exact (l ⟨t0,Finset.mem_union_left _ hg⟩ ⟨t,Finset.mem_union_left _ hbd⟩).mp
        (himg.2.2.2.2.2.1 t0 hbg ((hsub r' hr'F).1 hg))
      have h2:(σ0 ⟨t,Finset.mem_union_left _ hbd⟩).val<(σ0 ⟨t0,Finset.mem_union_left _ hg⟩).val:=by
       have hbh:t∈r0.1.erase s0:=by
        rcases mem_union.mp (hUr0 (Finset.mem_union_left _ hbd)) with hh | hh
        · exact mem_erase.mpr ⟨fun h=>disjoint_left.mp e hbd (h ▸ hj),hh⟩
        · have:t∈r'.1∩r0.2:=mem_inter.mpr ⟨hbd,hh⟩;rw[hP_int,mem_singleton] at this;exact absurd this hnet
       exact (o ⟨t,Finset.mem_union_left _ hbd⟩ ⟨t0,Finset.mem_union_left _ hg⟩).mp
        (himg0.2.2.2.2.2.1 t hbh ((hsub r' hr'F).1 hbd))
      exact lt_asymm h1 h2
     have hbi:s=s0:=by
      by_contra hnes
      have h1:(σ0 ⟨s0,Finset.mem_union_right _ hj⟩).val<(σ0 ⟨s,Finset.mem_union_right _ hbe⟩).val:=by
       have hbj:s∈r0.2.erase t0:=by
        rcases mem_union.mp (hUr0 (Finset.mem_union_right _ hbe)) with hh | hh
        · have:s∈r'.2∩r0.1:=mem_inter.mpr ⟨hbe,hh⟩;rw[hQ_int,mem_singleton] at this;exact absurd this hnes
        · exact mem_erase.mpr ⟨fun h=>disjoint_right.mp e hbe (h ▸ hg),hh⟩
       exact (o ⟨s0,Finset.mem_union_right _ hj⟩ ⟨s,Finset.mem_union_right _ hbe⟩).mp
        (himg0.2.2.2.2.2.2 s hbj ((hsub r' hr'F).2.1 hbe))
      have h2:(σ0 ⟨s,Finset.mem_union_right _ hbe⟩).val<(σ0 ⟨s0,Finset.mem_union_right _ hj⟩).val:=by
       have hbk:s0∈r.2.erase t:=by
        rcases mem_union.mp (hUr (Finset.mem_union_right _ hj)) with hh | hh
        · have:s0∈r'.2∩r.1:=mem_inter.mpr ⟨hj,hh⟩;rw[hQi,mem_singleton] at this;exact absurd this (Ne.symm hnes)
        · exact mem_erase.mpr ⟨fun h=>disjoint_right.mp e hj (h ▸ hbd),hh⟩
       exact (l ⟨s,Finset.mem_union_right _ hbe⟩ ⟨s0,Finset.mem_union_right _ hj⟩).mp
        (himg.2.2.2.2.2.2 s0 hbk ((hsub r' hr'F).2.1 hj))
      exact lt_asymm h1 h2
     have hbl:r'.1.erase t0⊆r.1.erase s0:=fun x hx=>by
      have hn:=mem_erase.mp hx;rcases mem_union.mp (hUr (Finset.mem_union_left _ hn.2)) with h1 | h2
      · exact mem_erase.mpr ⟨fun h=>disjoint_left.mp e hn.2 (h ▸ hj),h1⟩
      · have:x∈r'.1∩r.2:=mem_inter.mpr ⟨hn.2,h2⟩;rw[hPi,mem_singleton,hbf] at this;exact absurd this hn.1
     have hbm:r'.2.erase s0⊆r.2.erase t0:=fun y hy=>by
      have hq:=mem_erase.mp hy;rcases mem_union.mp (hUr (Finset.mem_union_right _ hq.2)) with h1 | h2
      · have:y∈r'.2∩r.1:=mem_inter.mpr ⟨hq.2,h1⟩;rw[hQi,mem_singleton,hbi] at this;exact absurd this hq.1
      · exact mem_erase.mpr ⟨fun h=>disjoint_right.mp e hq.2 (h ▸ hg),h2⟩
     have hca':#((r.1.erase s0)\(r'.1.erase t0))=1:=by
      rw[Finset.card_sdiff_of_subset hbl,card_erase_of_mem (hbi ▸ himg.1),card_erase_of_mem hg,h4p',h3p]
     have hcb':#((r.2.erase t0)\(r'.2.erase s0))=1:=by
      rw[Finset.card_sdiff_of_subset hbm,card_erase_of_mem (hbf ▸ himg.2.1),card_erase_of_mem hj,h4q',h3q]
     rcases card_eq_one.mp hca' with ⟨a',ha'_eq⟩;rcases card_eq_one.mp hcb' with ⟨b',hb'_eq⟩;have hbp:=mem_sdiff.mp (ha'_eq ▸ Finset.mem_singleton_self a');have hbq:=mem_sdiff.mp (hb'_eq ▸ Finset.mem_singleton_self b');have hbr:a' ∈r.1:=Finset.mem_of_mem_erase hbp.1;have hbs:b' ∈r.2:=Finset.mem_of_mem_erase hbq.1
     have hbt:a' ∉U:=fun hU=>by
      rcases mem_union.mp hU with h1 | h2
      · exact hbp.2 (mem_erase.mpr ⟨fun h=>disjoint_left.mp (hsub r hrF).2.2 hbr (h ▸ hbf ▸ himg.2.1),h1⟩)
      · have:a' ∈r.1∩r'.2:=mem_inter.mpr ⟨hbr,h2⟩;rw[inter_comm,hQi,mem_singleton,hbi] at this;exact (mem_erase.mp hbp.1).1 this
     have hbu:b' ∉U:=fun hU=>by
      rcases mem_union.mp hU with h1 | h2
      · have:b' ∈r'.1∩r.2:=mem_inter.mpr ⟨h1,hbs⟩;rw[hPi,mem_singleton,hbf] at this;exact (mem_erase.mp hbq.1).1 this
      · exact hbq.2 (mem_erase.mpr ⟨fun h=>disjoint_right.mp (hsub r hrF).2.2 hbs (h ▸ hbi ▸ himg.1),h2⟩)
     have hbv:a' - b' =2*(t0 - s0):=by
      have hr1:r.1=insert a' (insert s0 (r'.1.erase t0)):=by
       ext x;constructor
       · intro hx
         by_cases hxs:x=s0
         · rw[hxs];exact Finset.mem_insert_of_mem (Finset.mem_insert_self s0 _)
         · by_cases hxm:x∈r'.1.erase t0
           · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxm)
           · have:x∈(r.1.erase s0)\(r'.1.erase t0):=mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxs,hx⟩,hxm⟩;rw[ha'_eq,mem_singleton] at this;rw[this];exact Finset.mem_insert_self a' _
       · intro hx;rcases mem_insert.mp hx with rfl | hx
         · exact hbr
         · rcases mem_insert.mp hx with rfl | hx
           · exact hbi ▸ himg.1
           · exact Finset.mem_of_mem_erase (hbl hx)
      have hr2:r.2=insert b' (insert t0 (r'.2.erase s0)):=by
       ext y;constructor
       · intro hy
         by_cases hyt:y=t0
         · rw[hyt];exact Finset.mem_insert_of_mem (Finset.mem_insert_self t0 _)
         · by_cases hym:y∈r'.2.erase s0
           · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hym)
           · have:y∈(r.2.erase t0)\(r'.2.erase s0):=mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyt,hy⟩,hym⟩;rw[hb'_eq,mem_singleton] at this;rw[this];exact Finset.mem_insert_self b' _
       · intro hy;rcases mem_insert.mp hy with rfl | hy
         · exact hbs
         · rcases mem_insert.mp hy with rfl | hy
           · exact hbf ▸ himg.2.1
           · exact Finset.mem_of_mem_erase (hbm hy)
      have hns:s0∉r'.1.erase t0:=fun h=>disjoint_left.mp e (Finset.mem_of_mem_erase h) hj;have hnt:t0∉r'.2.erase s0:=fun h=>disjoint_right.mp e (Finset.mem_of_mem_erase h) hg
      have hna:a' ∉insert s0 (r'.1.erase t0):=by
       simp only[mem_insert,not_or];exact ⟨fun h=>hbt (h ▸ Finset.mem_union_right _ hj),fun h=>hbt (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))⟩
      have hnb:b' ∉insert t0 (r'.2.erase s0):=by
       simp only[mem_insert,not_or];exact ⟨fun h=>hbu (h ▸ Finset.mem_union_left _ hg),fun h=>hbu (Finset.mem_union_right _ (Finset.mem_of_mem_erase h))⟩
      have hs1: ∑ x∈r.1,x=a' +s0+(∑ x∈r'.1,x - t0):=by
       rw[hr1,sum_insert hna,sum_insert hns,Finset.sum_erase_eq_sub hg];ring
      have hs2: ∑ y∈r.2,y=b' +t0+(∑ y∈r'.2,y - s0):=by
       rw[hr2,sum_insert hnb,sum_insert hnt,Finset.sum_erase_eq_sub hj];ring
      linear_combination hdisp r hrF - hdisp r' hr'F - hs1+hs2
     have ⟨haa,hbb⟩:=z16 hA j
      (hEA ((hsub r hrF).1 hbr)) (hEA ((hsub r hrF).2.1 hbs))
      (hEA ((hsub r0 p).1 hae)) (hEA ((hsub r0 p).2.1 haf))
      (fun h=>disjoint_left.mp (hsub r hrF).2.2 hbr (h ▸ hbs)) (hbv.trans hal.symm)
     subst a';subst b'
     let S:Finset (Fin #E):=W.attach.image fun w=>π ⟨w.1,hWE w.2⟩
     have hS:#S=#W:=by
      have j:Function.Injective (fun w:W=>π ⟨w.1,hWE w.2⟩):=
       fun x y h=>Subtype.ext (congrArg (fun z:E=>z.1) (π.injective h))
      exact (card_image_of_injective _ j).trans card_attach
     let τ:W ≃ Fin #W:=
      {toFun:=fun w=>(S.orderIsoOfFin hS).symm ⟨π ⟨w.1,hWE w.2⟩,mem_image.mpr ⟨w,mem_attach _ _,rfl⟩⟩
       invFun:=fun k=>⟨(π.symm (S.orderIsoOfFin hS k).1).1,by
        rcases mem_image.mp (S.orderIsoOfFin hS k).2 with ⟨w,_,hw⟩
        have he:π.symm (S.orderIsoOfFin hS k).1=⟨w.1,hWE w.2⟩:=by apply π.injective;simpa using hw.symm
        rw[congrArg (fun z:E=>z.1) he];exact w.2⟩
       left_inv:=fun w=>by ext;simp
       right_inv:=fun k=>by apply (S.orderIsoOfFin hS).injective;ext;simp}
     have hτ_ord:∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val:=fun x y=>by
      have:=(S.orderIsoOfFin hS).lt_iff_lt (x:=τ x) (y:=τ y)
      simp only[τ,Equiv.coe_fn_mk,OrderIso.apply_symm_apply] at this;exact this
     have hby:(τ ⟨a,Finset.mem_insert_self a _⟩).val<3:=by
      let R5:Finset (ZMod N):=insert t0 (insert s0 (insert b (r'.2.erase s0)))
      have hbz:R5⊆W:=fun z hz=>by
       simp only[R5,mem_insert] at hz;rcases hz with hz | hz | hz | hz
       · rw[hz];exact hUW (Finset.mem_union_left _ hg)
       · rw[hz];exact hUW (Finset.mem_union_right _ hj)
       · rw[hz];exact Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
       · exact hUW (Finset.mem_union_right _ (Finset.mem_of_mem_erase hz))
      have hcc:#R5=5:=by
       have h1:b∉r'.2.erase s0:=fun h=>hah (Finset.mem_union_right _ (Finset.mem_of_mem_erase h))
       have h2:s0∉insert b (r'.2.erase s0):=by
        simp only[mem_insert,not_or];exact ⟨fun h=>hah (h ▸ Finset.mem_union_right _ hj),Finset.notMem_erase _ _⟩
       have h3:t0∉insert s0 (insert b (r'.2.erase s0)):=by
        simp only[mem_insert,not_or];exact ⟨fun h=>disjoint_left.mp e hg (h ▸ hj),
         fun h=>hah (h ▸ Finset.mem_union_left _ hg),
         fun h=>disjoint_left.mp e hg (Finset.mem_of_mem_erase h)⟩
       rw[card_insert_of_notMem h3,card_insert_of_notMem h2,card_insert_of_notMem h1,
        card_erase_of_mem hj,h3q]
      have hcd:∀ z (hz:z∈R5),(τ ⟨a,Finset.mem_insert_self a _⟩).val<(τ ⟨z,hbz hz⟩).val:=by
       intro z hz;refine (hτ_ord ⟨a,_⟩ ⟨z,hbz hz⟩).mp ?_;have hce:a≠ s:=fun h=>hag (h ▸ Finset.mem_union_right _ hbe);have hat:=himg.2.2.2.2.2.1 a (mem_erase.mpr ⟨hce,hbr⟩) (hWE (Finset.mem_insert_self a _));have hts:=himg.2.2.2.2.1;rcases mem_insert.mp hz with hz' | hz'
       · rw[show (⟨z,hWE (hbz hz)⟩:E)=⟨t,himg.2.2.2.1⟩ from Subtype.ext (hz'.trans hbf.symm)];exact hat
       · rcases mem_insert.mp hz' with hz' | hz'
         · exact lt_trans hat (by rw[show (⟨z,hWE (hbz hz)⟩:E)=⟨s,himg.2.2.1⟩ from Subtype.ext (hz'.trans hbi.symm)];exact hts)
         · rcases mem_insert.mp hz' with hz' | hz'
           · have hch:b≠ t:=fun h=>hah (h ▸ Finset.mem_union_left _ hbd);rw[show (⟨z,hWE (hbz hz)⟩:E)=⟨b,(hsub r hrF).2.1 hbs⟩ from Subtype.ext hz'];exact lt_trans (lt_trans hat hts) (himg.2.2.2.2.2.2 b (mem_erase.mpr ⟨hch,hbs⟩) ((hsub r hrF).2.1 hbs))
           · have hzs:z≠ s:=fun h=>(mem_erase.mp hz').1 (h.trans hbi);have hzt:z≠ t:=fun h=>disjoint_right.mp e (Finset.mem_of_mem_erase hz') (h ▸ hbd);have hzr:z∈r.2.erase t:=mem_erase.mpr ⟨hzt,Finset.mem_of_mem_erase (hbf ▸ hbm hz')⟩;exact lt_trans (lt_trans hat hts) (himg.2.2.2.2.2.2 z hzr (hWE (hbz hz)))
      have hcl:Disjoint (Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨a,Finset.mem_insert_self a _⟩).val)
       (R5.attach.image fun z=>τ ⟨z.1,hbz z.2⟩):=
       disjoint_left.mpr fun k hk1 hk2=>by
        rcases mem_image.mp hk2 with ⟨z,_,rfl⟩;exact not_le_of_gt (hcd z.1 z.2) (mem_filter.mp hk1).2
      have hcu:=Finset.card_le_univ ((Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨a,Finset.mem_insert_self a _⟩).val)∪
       (R5.attach.image fun z=>τ ⟨z.1,hbz z.2⟩))
      have hR5i:Function.Injective (fun z:R5=>τ ⟨z.1,hbz z.2⟩):=
       fun x y h=>Subtype.ext (congrArg (fun z:W=>z.1) (τ.injective h))
      rw[card_union_of_disjoint hcl,card_image_of_injective _ hR5i,
       card_attach,hcc,Fintype.card_fin] at hcu
      have hcp:(Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨a,Finset.mem_insert_self a _⟩).val).card=
       (τ ⟨a,Finset.mem_insert_self a _⟩).val+1:=by
       have hb:=Finset.card_bij (fun (k:Fin #W) _ => k.val)
        (s:=Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨a,Finset.mem_insert_self a _⟩).val)
        (t:=Finset.range ((τ ⟨a,Finset.mem_insert_self a _⟩).val+1))
        (fun k hk=>mem_range.mpr (by have:=(mem_filter.mp hk).2;omega))
        (fun _ _ _ _ h=>Fin.ext h)
        (fun m hm=>⟨⟨m,Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hm)) (τ _).isLt⟩,
         mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ (mem_range.mp hm)⟩,rfl⟩)
       rw[hb,card_range]
      rw[hcp] at hcu;omega
     have hcq:5≤(τ ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val:=by
      let L5:Finset (ZMod N):=insert s0 (insert t0 (insert a (r'.1.erase t0)))
      have hcr:L5⊆W:=fun z hz=>by
       simp only[L5,mem_insert] at hz;rcases hz with hz | hz | hz | hz
       · rw[hz];exact hUW (Finset.mem_union_right _ hj)
       · rw[hz];exact hUW (Finset.mem_union_left _ hg)
       · rw[hz];exact Finset.mem_insert_self a _
       · exact hUW (Finset.mem_union_left _ (Finset.mem_of_mem_erase hz))
      have hcs:#L5=5:=by
       have h1:a∉r'.1.erase t0:=fun h=>hag (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
       have h2:t0∉insert a (r'.1.erase t0):=by
        simp only[mem_insert,not_or];exact ⟨fun h=>hag (h ▸ Finset.mem_union_left _ hg),Finset.notMem_erase _ _⟩
       have h3:s0∉insert t0 (insert a (r'.1.erase t0)):=by
        simp only[mem_insert,not_or];exact ⟨fun h=>disjoint_right.mp e hj (h ▸ hg),
         fun h=>hag (h ▸ Finset.mem_union_right _ hj),
         fun h=>disjoint_right.mp e hj (Finset.mem_of_mem_erase h)⟩
       rw[card_insert_of_notMem h3,card_insert_of_notMem h2,card_insert_of_notMem h1,
        card_erase_of_mem hg,h3p]
      have hct:∀ z (hz:z∈L5),(τ ⟨z,hcr hz⟩).val<(τ ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val:=by
       intro z hz;refine (hτ_ord ⟨z,hcr hz⟩ ⟨b,_⟩).mp ?_;have hch:b≠ t:=fun h=>hah (h ▸ Finset.mem_union_left _ hbd);have hsb:=himg.2.2.2.2.2.2 b (mem_erase.mpr ⟨hch,hbs⟩) (hWE (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)));have hts:=himg.2.2.2.2.1;rcases mem_insert.mp hz with hz' | hz'
       · rw[show (⟨z,hWE (hcr hz)⟩:E)=⟨s,himg.2.2.1⟩ from Subtype.ext (hz'.trans hbi.symm)];exact hsb
       · rcases mem_insert.mp hz' with hz' | hz'
         · exact lt_trans (by rw[show (⟨z,hWE (hcr hz)⟩:E)=⟨t,himg.2.2.2.1⟩ from Subtype.ext (hz'.trans hbf.symm)];exact hts) hsb
         · rcases mem_insert.mp hz' with hz' | hz'
           · have hce:a≠ s:=fun h=>hag (h ▸ Finset.mem_union_right _ hbe);rw[show (⟨z,hWE (hcr hz)⟩:E)=⟨a,(hsub r hrF).1 hbr⟩ from Subtype.ext hz'];exact lt_trans (himg.2.2.2.2.2.1 a (mem_erase.mpr ⟨hce,hbr⟩) ((hsub r hrF).1 hbr)) (lt_trans hts hsb)
           · have hzt:z≠ t:=fun h=>(mem_erase.mp hz').1 (h.trans hbf);have hzs:z≠ s:=fun h=>disjoint_left.mp e (Finset.mem_of_mem_erase hz') (h ▸ hbe);have hzr:z∈r.1.erase s:=mem_erase.mpr ⟨hzs,Finset.mem_of_mem_erase (hbi ▸ hbl hz')⟩;exact lt_trans (himg.2.2.2.2.2.1 z hzr (hWE (hcr hz))) (lt_trans hts hsb)
      have hcw:L5.attach.image (fun z=>τ ⟨z.1,hcr z.2⟩)⊆
       Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val:=
       fun k hk=>by rcases mem_image.mp hk with ⟨z,_,rfl⟩;exact mem_filter.mpr ⟨mem_univ _,hct z.1 z.2⟩
      have hcx:=card_le_card hcw;have hL5i:Function.Injective (fun z:L5=>τ ⟨z.1,hcr z.2⟩):=
       fun x y h=>Subtype.ext (congrArg (fun z:W=>z.1) (τ.injective h))
      rw[card_image_of_injective _ hL5i,card_attach,hcs] at hcx;have hcp:(Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val).card=
       (τ ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val:=by
       have hb:=Finset.card_bij (fun (k:Fin #W) _ => k.val)
        (s:=Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val)
        (t:=Finset.range (τ ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩).val)
        (fun k hk=>mem_range.mpr (mem_filter.mp hk).2)
        (fun _ _ _ _ h=>Fin.ext h)
        (fun m hm=>⟨⟨m,lt_trans (mem_range.mp hm) (τ _).isLt⟩,
         mem_filter.mpr ⟨mem_univ _,mem_range.mp hm⟩,rfl⟩)
       rw[hb,card_range]
      rw[hcp] at hcx;exact hcx
     exact mem_filter.mpr ⟨mem_univ _,l,τ,⟨hby,hcq⟩,hτ_ord⟩
    have hcz:=z27 E W U hUW hWE σ0 P_end;have hda:=z3a U f a b hag hah hab σ0;have hdb:=z24 E U c σ0
    have hdc:(#W).factorial=56*(#U).factorial:=by rw[hWc,f];decide
    let EV:=Finset.univ.filter fun π:E ≃ Fin #E=>
     (∀ u v:U,(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ0 u).val<(σ0 v).val)∧
     ∃ τ:W ≃ Fin #W,P_end τ∧
      ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val
    let EV_W:=Finset.univ.filter fun τ:W ≃ Fin #W=>
     (∀ u v:U,(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ0 u).val<(σ0 v).val)∧P_end τ
    have hsub_q:(((fiber σ0).filter fun π=>∃ r∈R4,U⊆r.1∪r.2∧∃ s t,z1e π r s t).card:ℚ)≤
     (EV.card:ℚ):=by exact_mod_cast card_le_card haw
    have hWfac_pos:(0:ℚ)<(#W).factorial:=by exact_mod_cast Nat.factorial_pos #W
    have hdd:(0:ℚ)<(#U).factorial:=by exact_mod_cast Nat.factorial_pos #U
    have hde:(EV_W.card:ℚ)≤9:=by exact_mod_cast hda
    have hmul:(EV.card:ℚ)*(56*(#U).factorial)≤(9*((fiber σ0).card:ℚ))*(#U).factorial:=by
     calc (EV.card:ℚ)*(56*(#U).factorial)
         =(EV.card:ℚ)*(#W).factorial:=by rw[show ((#W).factorial:ℚ)=56*(#U).factorial by exact_mod_cast hdc]
       _ = (#E).factorial*(EV_W.card:ℚ):=hcz
       _≤(#E).factorial*9:=mul_le_mul_of_nonneg_left hde (by positivity)
       _ = 9*((fiber σ0).card:ℚ)*(#U).factorial:=by rw[← hdb];ring
    have:=le_of_mul_le_mul_right (show ((EV.card:ℚ)*56)*(#U).factorial≤(9*((fiber σ0).card:ℚ))*(#U).factorial by linarith) hdd
    linarith
  · push Not at hex
    have hemp:(fiber σ0).filter (fun π=>∃ r∈R4,U⊆r.1∪r.2∧∃ s t,z1e π r s t)=∅:=
     Finset.filter_eq_empty_iff.mpr fun π hπ ⟨r,hr,hU,s,t,hi⟩=>hex π hπ r hr hU s t hi
    rw[hemp,card_empty,Nat.cast_zero];positivity
 have hdg:(bad.card:ℚ)≤(9 / 56:ℚ)* ∑ σ0∈goodS,((fiber σ0).card:ℚ):=by
  calc (bad.card:ℚ)≤ ∑ σ0∈goodS,(((fiber σ0).filter fun π=>∃ r∈R4,U⊆r.1∪r.2∧∃ s t,z1e π r s t).card:ℚ):=by
          exact_mod_cast le_trans (card_le_card g) Finset.card_biUnion_le
    _≤ ∑ σ0∈goodS,(9 / 56:ℚ)*((fiber σ0).card:ℚ):=sum_le_sum n
    _ = (9 / 56:ℚ)* ∑ σ0∈goodS,((fiber σ0).card:ℚ):=by rw[mul_sum]
 have hdh:(goodS:Set ((U:Finset (ZMod N)) ≃ Fin #U)).PairwiseDisjoint fiber:=by
  intro σ1 _ σ2 _ hne;refine disjoint_left.mpr fun π h1 h2=>hne ?_;have ho1:=(mem_filter.mp h1).2;have ho2:=(mem_filter.mp h2).2
  have hsm:StrictMono (fun k=>σ1 (σ2.symm k)):=fun k1 k2 hlt=>by
   have:=(ho1 (σ2.symm k1) (σ2.symm k2)).symm.trans (ho2 (σ2.symm k1) (σ2.symm k2))
   exact this.mpr (by simp[hlt])
  have hid:∀ k:Fin #U,σ1 (σ2.symm k)=k:=by
   have hge:∀ k:Fin #U,k.val≤(σ1 (σ2.symm k)).val:=fun k=>by
    rcases k with ⟨m,hm⟩;induction m with
    | zero=>exact Nat.zero_le _
    | succ m ih=>
     have hlt:(σ1 (σ2.symm ⟨m,by omega⟩)).val<(σ1 (σ2.symm ⟨m+1,hm⟩)).val:=
      hsm (show (⟨m,by omega⟩:Fin #U)<⟨m+1,hm⟩ from by simp)
     exact Nat.lt_of_le_of_lt (ih (by omega)) hlt
   have hle:∀ k:Fin #U,(σ1 (σ2.symm k)).val≤ k.val:=fun k=>by
    have hdp:∀ d:ℕ,d<#U→(σ1 (σ2.symm ⟨#U - 1 - d,by omega⟩)).val≤#U - 1 - d:=fun d=>by
     induction d with
     | zero=>intro hd;have:=(σ1 (σ2.symm ⟨#U - 1 - 0,by omega⟩)).isLt;omega
     | succ d ih=>
      intro hd
      have hlt:(σ1 (σ2.symm ⟨#U - 1 - (d+1),by omega⟩)).val<(σ1 (σ2.symm ⟨#U - 1 - d,by omega⟩)).val:=
       hsm (show (⟨#U - 1 - (d+1),by omega⟩:Fin #U)<⟨#U - 1 - d,by omega⟩ from by simp;omega)
      have:=ih (by omega);omega
    have hk:=hdp (#U - 1 - k.val) (by omega)
    have heq:#U - 1 - (#U - 1 - k.val)=k.val:=by omega
    rw[show (⟨#U - 1 - (#U - 1 - k.val),by omega⟩:Fin #U)=k from Fin.ext heq,heq] at hk;exact hk
   intro k;exact Fin.ext (le_antisymm (hle k) (hge k))
  ext u;have:=hid (σ2 u);simp only[Equiv.symm_apply_apply] at this;exact congrArg Fin.val this
 have hdr: ∑ σ0∈goodS,((fiber σ0).card:ℚ)=(#E).factorial*z6 r':=by
  have heq:goodS.biUnion fiber=Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r':=by
   ext π;simp only[mem_biUnion,goodS,fiber,mem_filter,mem_univ,true_and]
   constructor
   · rintro ⟨σ0,hσ0,l⟩ x hx y hy hxE hyE;exact (l ⟨x,Finset.mem_union_left _ hx⟩ ⟨y,Finset.mem_union_right _ hy⟩).mpr (hσ0 x hx y hy _ _)
   · intro hbc
     let S:Finset (Fin #E):=U.attach.image fun u=>π ⟨u.1,c u.2⟩
     have hS:#S=#U:=by
      have j:Function.Injective (fun u:U=>π ⟨u.1,c u.2⟩):=
       fun a b h=>Subtype.ext (congrArg (fun z:E=>z.1) (π.injective h))
      exact (card_image_of_injective _ j).trans card_attach
     let σ0:(U:Finset (ZMod N)) ≃ Fin #U:=
      {toFun:=fun u=>(S.orderIsoOfFin hS).symm ⟨π ⟨u.1,c u.2⟩,mem_image.mpr ⟨u,mem_attach _ _,rfl⟩⟩
       invFun:=fun k=>⟨(π.symm (S.orderIsoOfFin hS k).1).1,by
        rcases mem_image.mp (S.orderIsoOfFin hS k).2 with ⟨u,_,hu⟩
        have he:π.symm (S.orderIsoOfFin hS k).1=⟨u.1,c u.2⟩:=by apply π.injective;simpa using hu.symm
        rw[congrArg (fun z:E=>z.1) he];exact u.2⟩
       left_inv:=fun u=>by ext;simp
       right_inv:=fun k=>by apply (S.orderIsoOfFin hS).injective;ext;simp}
     have l:∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ0 u).val<(σ0 v).val:=fun u v=>by
      have:=(S.orderIsoOfFin hS).lt_iff_lt (x:=σ0 u) (y:=σ0 v)
      simp only[σ0,Equiv.coe_fn_mk,OrderIso.apply_symm_apply] at this;exact this
     exact ⟨σ0,fun x hx y hy ho hs=>(l ⟨x,ho⟩ ⟨y,hs⟩).mp (hbc x hx y hy (c ho) (c hs)),l⟩
  have hc_u:((Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r').card:ℚ)=(#E).factorial*z6 r':=
   z22 E r' (hsub r' hr'F).1 (hsub r' hr'F).2.1 e
  rw[← hc_u,← heq,card_biUnion hdh,Nat.cast_sum]
 rw[hdr] at hdg;linarith
lemma z3c {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 {π:E ≃ Fin #E} {r' r1 r2:SRow (ZMod N)}
 (hr'F:r' ∈F) (h3p:#r'.1=3) (h3q:#r'.2=3) (hsep:z1d π r')
 (hr1F:r1∈F) (h4p1:#r1.1=4) (h4q1:#r1.2=4) (hU1:r'.1∪r'.2⊆r1.1∪r1.2)
 {s1 t1:ZMod N} (hi1:z1e π r1 s1 t1)
 (hr2F:r2∈F) (h4p2:#r2.1=4) (h4q2:#r2.2=4) (hU2:r'.1∪r'.2⊆r2.1∪r2.2)
 {s2 t2:ZMod N} (hi2:z1e π r2 s2 t2):r1=r2:=by
 have c:=(hsub r' hr'F).2.2
 have d:r' ≠ r1:=fun h=>by rw[h] at h3p;omega
 have e:r' ≠ r2:=fun h=>by rw[h] at h3p;omega
 have ⟨hP1,hQ1⟩:=z23 (hsub r1 hr1F).1 (hsub r1 hr1F).2.1 (hsub r' hr'F).1 (hsub r' hr'F).2.1
  hi1 hsep (hcross r' hr'F r1 hr1F d).1 (hcross r1 hr1F r' hr'F d.symm).1
 have ⟨hP2,hQ2⟩:=z23 (hsub r2 hr2F).1 (hsub r2 hr2F).2.1 (hsub r' hr'F).1 (hsub r' hr'F).2.1
  hi2 hsep (hcross r' hr'F r2 hr2F e).1 (hcross r2 hr2F r' hr'F e.symm).1
 have f:t1∈r'.1:=(mem_inter.mp (hP1 ▸ Finset.mem_singleton_self t1)).1;have g:s1∈r'.2:=(mem_inter.mp (hQ1 ▸ Finset.mem_singleton_self s1)).1;have j:t2∈r'.1:=(mem_inter.mp (hP2 ▸ Finset.mem_singleton_self t2)).1;have k:s2∈r'.2:=(mem_inter.mp (hQ2 ▸ Finset.mem_singleton_self s2)).1
 have l:t1=t2:=by
  by_contra hnet
  have h1:t2∈r1.1.erase s1:=by
   rcases mem_union.mp (hU1 (Finset.mem_union_left _ j)) with hh | hh
   · exact mem_erase.mpr ⟨fun h=>disjoint_left.mp c j (h ▸ g),hh⟩
   · have:t2∈r'.1∩r1.2:=mem_inter.mpr ⟨j,hh⟩;rw[hP1,mem_singleton] at this;exact absurd this (Ne.symm hnet)
  have h2:t1∈r2.1.erase s2:=by
   rcases mem_union.mp (hU2 (Finset.mem_union_left _ f)) with hh | hh
   · exact mem_erase.mpr ⟨fun h=>disjoint_left.mp c f (h ▸ k),hh⟩
   · have:t1∈r'.1∩r2.2:=mem_inter.mpr ⟨f,hh⟩;rw[hP2,mem_singleton] at this;exact absurd this hnet
  exact lt_asymm (hi1.2.2.2.2.2.1 t2 h1 ((hsub r' hr'F).1 j)) (hi2.2.2.2.2.2.1 t1 h2 ((hsub r' hr'F).1 f))
 have m:s1=s2:=by
  by_contra hnes
  have h1:s2∈r1.2.erase t1:=by
   rcases mem_union.mp (hU1 (Finset.mem_union_right _ k)) with hh | hh
   · have:s2∈r'.2∩r1.1:=mem_inter.mpr ⟨k,hh⟩;rw[hQ1,mem_singleton] at this;exact absurd this (Ne.symm hnes)
   · exact mem_erase.mpr ⟨fun h=>disjoint_right.mp c k (h ▸ f),hh⟩
  have h2:s1∈r2.2.erase t2:=by
   rcases mem_union.mp (hU2 (Finset.mem_union_right _ g)) with hh | hh
   · have:s1∈r'.2∩r2.1:=mem_inter.mpr ⟨g,hh⟩;rw[hQ2,mem_singleton] at this;exact absurd this hnes
   · exact mem_erase.mpr ⟨fun h=>disjoint_right.mp c g (h ▸ j),hh⟩
  exact lt_asymm (hi1.2.2.2.2.2.2 s2 h1 ((hsub r' hr'F).2.1 k)) (hi2.2.2.2.2.2.2 s1 h2 ((hsub r' hr'F).2.1 g))
 subst l;subst m;have extract:∀ r∈F,#r.1=4→#r.2=4→ r'.1∪r'.2⊆r.1∪r.2→
  r'.1∩r.2={t1}→ r'.2∩r.1={s1}→ s1∈r.1→ t1∈r.2→
  ∃ a b:ZMod N,a∈r.1∧b∈r.2∧a∉r'.1∪r'.2∧b∉r'.1∪r'.2∧
   r.1=insert a (insert s1 (r'.1.erase t1))∧r.2=insert b (insert t1 (r'.2.erase s1))∧
   a - b=2*(t1 - s1):=by
  intro r hrF h4p h4q hU hPi hQi hsr htr
  have n:r'.1.erase t1⊆r.1.erase s1:=fun x hx=>by
   have o:=mem_erase.mp hx;rcases mem_union.mp (hU (Finset.mem_union_left _ o.2)) with h1 | h2
   · exact mem_erase.mpr ⟨fun h=>disjoint_left.mp c o.2 (h ▸ g),h1⟩
   · have:x∈r'.1∩r.2:=mem_inter.mpr ⟨o.2,h2⟩;rw[hPi,mem_singleton] at this;exact absurd this o.1
  have p:r'.2.erase s1⊆r.2.erase t1:=fun y hy=>by
   have q:=mem_erase.mp hy;rcases mem_union.mp (hU (Finset.mem_union_right _ q.2)) with h1 | h2
   · have:y∈r'.2∩r.1:=mem_inter.mpr ⟨q.2,h1⟩;rw[hQi,mem_singleton] at this;exact absurd this q.1
   · exact mem_erase.mpr ⟨fun h=>disjoint_right.mp c q.2 (h ▸ f),h2⟩
  have s:#((r.1.erase s1)\(r'.1.erase t1))=1:=by
   rw[Finset.card_sdiff_of_subset n,card_erase_of_mem hsr,card_erase_of_mem f,h4p,h3p]
  have t:#((r.2.erase t1)\(r'.2.erase s1))=1:=by
   rw[Finset.card_sdiff_of_subset p,card_erase_of_mem htr,card_erase_of_mem g,h4q,h3q]
  rcases card_eq_one.mp s with ⟨a,ha_eq⟩;rcases card_eq_one.mp t with ⟨b,hb_eq⟩;have u:=mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a);have v:=mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b);have w:=Finset.mem_of_mem_erase u.1;have z:=Finset.mem_of_mem_erase v.1
  have ha:a∉r'.1∪r'.2:=fun hU' =>by
   rcases mem_union.mp hU' with h1 | h2
   · exact u.2 (mem_erase.mpr ⟨fun h=>disjoint_left.mp (hsub r hrF).2.2 w (h ▸ htr),h1⟩)
   · have:a∈r'.2∩r.1:=mem_inter.mpr ⟨h2,w⟩;rw[hQi,mem_singleton] at this;exact (mem_erase.mp u.1).1 this
  have hb:b∉r'.1∪r'.2:=fun hU' =>by
   rcases mem_union.mp hU' with h1 | h2
   · have:b∈r'.1∩r.2:=mem_inter.mpr ⟨h1,z⟩;rw[hPi,mem_singleton] at this;exact (mem_erase.mp v.1).1 this
   · exact v.2 (mem_erase.mpr ⟨fun h=>disjoint_right.mp (hsub r hrF).2.2 z (h ▸ hsr),h2⟩)
  have hc:r.1=insert a (insert s1 (r'.1.erase t1)):=by
   ext x;constructor
   · intro hx
     by_cases hm:x=s1
     · rw[hm];exact Finset.mem_insert_of_mem (Finset.mem_insert_self s1 _)
     · by_cases hn:x∈r'.1.erase t1
       · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hn)
       · have:x∈(r.1.erase s1)\(r'.1.erase t1):=mem_sdiff.mpr ⟨mem_erase.mpr ⟨hm,hx⟩,hn⟩;rw[ha_eq,mem_singleton] at this;rw[this];exact Finset.mem_insert_self a _
   · intro hx;rcases mem_insert.mp hx with rfl | hx
     · exact w
     · rcases mem_insert.mp hx with rfl | hx
       · exact hsr
       · exact Finset.mem_of_mem_erase (n hx)
  have he:r.2=insert b (insert t1 (r'.2.erase s1)):=by
   ext y;constructor
   · intro hy
     by_cases ho:y=t1
     · rw[ho];exact Finset.mem_insert_of_mem (Finset.mem_insert_self t1 _)
     · by_cases hp:y∈r'.2.erase s1
       · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
       · have:y∈(r.2.erase t1)\(r'.2.erase s1):=mem_sdiff.mpr ⟨mem_erase.mpr ⟨ho,hy⟩,hp⟩;rw[hb_eq,mem_singleton] at this;rw[this];exact Finset.mem_insert_self b _
   · intro hy;rcases mem_insert.mp hy with rfl | hy
     · exact z
     · rcases mem_insert.mp hy with rfl | hy
       · exact htr
       · exact Finset.mem_of_mem_erase (p hy)
  have hns:s1∉r'.1.erase t1:=fun h=>disjoint_left.mp c (Finset.mem_of_mem_erase h) g;have hnt:t1∉r'.2.erase s1:=fun h=>disjoint_right.mp c (Finset.mem_of_mem_erase h) f
  have hna:a∉insert s1 (r'.1.erase t1):=by
   simp only[mem_insert,not_or];exact ⟨fun h=>ha (h ▸ Finset.mem_union_right _ g),fun h=>ha (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))⟩
  have hnb:b∉insert t1 (r'.2.erase s1):=by
   simp only[mem_insert,not_or];exact ⟨fun h=>hb (h ▸ Finset.mem_union_left _ f),fun h=>hb (Finset.mem_union_right _ (Finset.mem_of_mem_erase h))⟩
  have hk: ∑ x∈r.1,x=a+s1+(∑ x∈r'.1,x - t1):=by
   rw[hc,sum_insert hna,sum_insert hns,Finset.sum_erase_eq_sub f];ring
  have hl: ∑ y∈r.2,y=b+t1+(∑ y∈r'.2,y - s1):=by
   rw[he,sum_insert hnb,sum_insert hnt,Finset.sum_erase_eq_sub g];ring
  exact ⟨a,b,w,z,ha,hb,hc,he,
   by linear_combination hdisp r hrF - hdisp r' hr'F - hk+hl⟩
 rcases extract r1 hr1F h4p1 h4q1 hU1 hP1 hQ1 hi1.1 hi1.2.1 with ⟨a1,b1,ha1,hb1,_,_,e11,e12,hd1⟩;rcases extract r2 hr2F h4p2 h4q2 hU2 hP2 hQ2 hi2.1 hi2.2.1 with ⟨a2,b2,ha2,hb2,_,_,e21,e22,hd2⟩;have ⟨haa,hbb⟩:=z16 hA hinj (hEA ((hsub r1 hr1F).1 ha1)) (hEA ((hsub r1 hr1F).2.1 hb1))
  (hEA ((hsub r2 hr2F).1 ha2)) (hEA ((hsub r2 hr2F).2.1 hb2))
  (fun h=>disjoint_left.mp (hsub r1 hr1F).2.2 ha1 (h ▸ hb1)) (hd1.trans hd2.symm)
 exact Prod.ext (by rw[e11,e21,haa]) (by rw[e12,e22,hbb])
set_option maxHeartbeats 800000 in
theorem balanced_rank3_le {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧3≤#r.1) :
 ∑ r∈F,z5 r≤2555 / 9792:=by
 have a:(0:ℚ)<(#E).factorial:=by exact_mod_cast Nat.factorial_pos #E
 let R3:=F.filter fun r=>#r.1=3
 let R4:=F.filter fun r=>#r.1=4
 let R5:=F.filter fun r=>5≤#r.1
 let M:=R3∪R4
 have b:Disjoint R3 R4:=disjoint_left.mpr fun r h1 h2=>by
  have:=(mem_filter.mp h1).2;have:=(mem_filter.mp h2).2;omega
 have c:Disjoint M R5:=disjoint_left.mpr fun r h1 h2=>by
  have e:=(mem_filter.mp h2).2;rcases mem_union.mp h1 with h | h <;> have:=(mem_filter.mp h).2 <;> omega
 have f:M∪R5=F:=by
  ext r;simp only[M,R3,R4,R5,mem_union,mem_filter]
  exact ⟨by rintro ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) <;> exact h,
   fun h=>by have:=(hbal r h).2;by_cases h3:#r.1=3;exact Or.inl (Or.inl ⟨h,h3⟩);by_cases h4:#r.1=4;exact Or.inl (Or.inr ⟨h,h4⟩);exact Or.inr ⟨h,by omega⟩⟩
 let a3:ℚ:= ∑ r∈R3,z6 r
 let a4:ℚ:= ∑ r∈R4,z6 r
 let a5:ℚ:= ∑ r∈R5,z6 r
 let w:ℚ:=210 / 949
 let wt:SRow (ZMod N)→ℚ:=fun r=>if #r.1=3 then 1 else w
 have hw0:0≤ w:=by norm_num [w]
 have hw1:w≤1:=by norm_num [w]
 have g:∀ r∈M,0≤ wt r:=fun r _ => by dsimp[wt];split_ifs <;> linarith
 have j:∀ r∈M,wt r≤1:=fun r _ => by dsimp[wt];split_ifs <;> linarith
 have l: ∑ r∈F,z6 r=a3+a4+a5:=by
  rw[← f,sum_union c,sum_union b]
 let uncov:Finset (E ≃ Fin #E):=Finset.univ.filter fun π=>¬∃ r∈F,z1d π r
 have huncov_eq:(uncov.card:ℚ)≤(1 - (a3+a4+a5))*(#E).factorial:=by
  have n:(F:Set (SRow (ZMod N))).PairwiseDisjoint
   (fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r):=by
   intro r1 hr1 r2 hr2 hne;refine disjoint_left.mpr fun π h1 h2=>?_;have o:=(mem_filter.mp h1).2;have q:=(mem_filter.mp h2).2;have ⟨hc1,hc2⟩:=hcross r1 hr1 r2 hr2 hne;rcases hc1 with ⟨x,hx⟩;rcases hc2 with ⟨y,hy⟩;have ha:=mem_inter.mp hx;have hf:=mem_inter.mp hy;exact lt_asymm (o x ha.1 y hf.2 ((hsub r1 hr1).1 ha.1) ((hsub r1 hr1).2.1 hf.2))
    (q y hf.1 x ha.2 ((hsub r2 hr2).1 hf.1) ((hsub r2 hr2).2.1 ha.2))
  have hg:Disjoint (F.biUnion fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r) uncov:=
   disjoint_left.mpr fun π h1 h2=>by
    rcases mem_biUnion.mp h1 with ⟨r,hr,hs⟩;exact (mem_filter.mp h2).2 ⟨r,hr,(mem_filter.mp hs).2⟩
  have hj:=Finset.card_le_univ ((F.biUnion fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r)∪uncov)
  have hl:Fintype.card (E ≃ Fin #E)=(#E).factorial:=by
   rw[Fintype.card_congr (Equiv.equivCongr (Equiv.refl E) (Fintype.equivOfCardEq (by simp:Fintype.card (Fin #E)=Fintype.card E))),
    Fintype.card_perm,Fintype.card_coe]
  rw[card_union_of_disjoint hg,card_biUnion n,hl] at hj;have ho: ∑ r∈F,((Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r).card:ℚ)=
   (#E).factorial*(a3+a4+a5):=by
   rw[← l,mul_sum];exact sum_congr rfl fun r hr=>z22 E r (hsub r hr).1 (hsub r hr).2.1 (hsub r hr).2.2
  have hq: ∑ r∈F,((Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r).card:ℚ)+(uncov.card:ℚ)≤(#E).factorial:=by
   exact_mod_cast hj
  rw[ho] at hq;linarith
 have hglobal: ∑ r∈M,wt r*(((uncov.filter fun π=>∃ s t,z1e π r s t).card:ℚ) -
  (1 / 2:ℚ)* ∑ r' ∈M,((Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r').card:ℚ))≤
  2*(uncov.card:ℚ):=by
  have hpt:∀ π∈uncov,∑ r∈M.filter (fun r=>∃ s t,z1e π r s t),wt r -
   (1 / 2:ℚ)* ∑ r∈M.filter (fun r=>∃ s t,z1e π r s t),
    ∑ r' ∈M.filter (fun r=>∃ s t,z1e π r s t),(if z2d π r r' then wt r else 0)≤2:=fun π _ => by
   have h:=z2e (π:=π) (M:=M) wt g j
    (fun r hr=>hsub r (f ▸ Finset.mem_union_left _ hr))
    (fun r1 h1 r2 h2 hne=>hcross r1 (f ▸ Finset.mem_union_left _ h1) r2 (f ▸ Finset.mem_union_left _ h2) hne)
   linarith
  have hw:=sum_le_sum hpt
  have hz: ∑ _π∈uncov,(2:ℚ)=2*(uncov.card:ℚ):=by simp[mul_comm]
  have hL1: ∑ π∈uncov,∑ r∈M.filter (fun r=>∃ s t,z1e π r s t),wt r=
   ∑ r∈M,wt r*((uncov.filter fun π=>∃ s t,z1e π r s t).card:ℚ):=by
   simp_rw[sum_filter,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    mul_sum,mul_ite,mul_one,mul_zero]
   exact sum_comm
  have hL2: ∑ π∈uncov,∑ r∈M.filter (fun r=>∃ s t,z1e π r s t),
   ∑ r' ∈M.filter (fun r=>∃ s t,z1e π r s t),(if z2d π r r' then wt r else 0)≤
   ∑ r∈M,wt r* ∑ r' ∈M,((Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r').card:ℚ):=by
   have hab:∀ π∈uncov,
    ∑ r∈M.filter (fun r=>∃ s t,z1e π r s t),
     ∑ r' ∈M.filter (fun r=>∃ s t,z1e π r s t),(if z2d π r r' then wt r else 0)=
    ∑ r∈M,∑ r' ∈M,(if z2d π r r' then wt r else 0):=fun π _ => by
    rw[sum_filter];refine sum_congr rfl fun r _ => ?_;by_cases h1:∃ s t,z1e π r s t
    · rw[if_pos h1,sum_filter]
      refine sum_congr rfl fun r' _ => ?_;by_cases h2:∃ s t,z1e π r' s t
      · rw[if_pos h2]
      · rw[if_neg h2,if_neg fun hn=>by rcases hn with ⟨_,_,s',t',_,_,hs'E,ht'E,_,hi',_,_⟩;exact h2 ⟨s',t',hi' ⟩]
    · rw[if_neg h1];symm
      exact sum_eq_zero fun r' _ => if_neg fun hn=>by rcases hn with ⟨s,t,_,_,hsE,htE,_,_,hi,_,_,_⟩;exact h1 ⟨s,t,hi⟩
   rw[sum_congr rfl hab,sum_comm];refine sum_le_sum fun r hr=>?_;rw[sum_comm,mul_sum];refine sum_le_sum fun r' _ => ?_;rw[card_filter];simp_rw[Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    mul_sum,mul_ite,mul_one,mul_zero]
   exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun π _ _ => by split_ifs;exact g r hr;rfl
  rw[sum_sub_distrib,← mul_sum,hL1,hz] at hw;have hsplit: ∑ r∈M,wt r*(((uncov.filter fun π=>∃ s t,z1e π r s t).card:ℚ) -
   (1 / 2:ℚ)* ∑ r' ∈M,((Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r').card:ℚ))=
   ∑ r∈M,wt r*((uncov.filter fun π=>∃ s t,z1e π r s t).card:ℚ) -
   (1 / 2:ℚ)* ∑ r∈M,wt r* ∑ r' ∈M,((Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r').card:ℚ):=by
   rw[mul_sum,← sum_sub_distrib]
   exact sum_congr rfl fun r _ => by ring
  linarith
 have hac:∀ r∈M,∀ r' ∈M,r' ≠ r→∀ (π:E ≃ Fin #E),z2d π r r' →
  (r'.1\(r.1∪r.2)∪r'.2\(r.1∪r.2)).Nonempty:=by
  intro r hr r' hr' _ π hn;rcases hn with ⟨s0,t0,s',t',hs0E,ht0E,hs'E,ht'E,himg0,himg',htlt,hslt⟩
  have had:s' ∉r.1∪r.2:=fun hU=>by
   rcases mem_union.mp hU with hP | hQ
   · by_cases h:s' =s0
     · have he:(⟨s',hs'E⟩:E)=⟨s0,hs0E⟩:=Subtype.ext h;rw[he] at hslt;exact lt_irrefl _ hslt
     · exact lt_asymm himg'.2.2.2.2.1 (lt_trans (himg0.2.2.2.2.2.1 s' (mem_erase.mpr ⟨h,hP⟩) hs'E) htlt)
   · by_cases h:s' =t0
     · have he:(⟨s',hs'E⟩:E)=⟨t0,ht0E⟩:=Subtype.ext h;rw[← he] at htlt;exact lt_asymm himg'.2.2.2.2.1 htlt
     · exact lt_asymm (himg0.2.2.2.2.2.2 s' (mem_erase.mpr ⟨h,hQ⟩) hs'E) hslt
  exact ⟨s',Finset.mem_union_left _ (mem_sdiff.mpr ⟨himg'.1,had⟩)⟩
 have hae:∀ r∈R3,(23 / 56:ℚ)*(#E).factorial*z6 r≤
  ((uncov.filter fun π=>∃ s t,z1e π r s t).card:ℚ) -
  (1 / 2:ℚ)* ∑ r' ∈M,((Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r').card:ℚ):=by
  intro r hr3;have hrF:=(mem_filter.mp hr3).1;have h3p:=(mem_filter.mp hr3).2;have h3q:#r.2=3:=(hbal r hrF).1.symm.trans h3p
  let U:=r.1∪r.2
  let nf:SRow (ZMod N)→ Bool:=fun r' =>decide (#r'.1=3∨#r'.1=4)
  have hB3:∀ s∈r.1,∀ t∈r.2,∀ r' ∈F,r' ≠ r→ r'.1∩r.2={t}→ r'.2∩r.1={s}→
   let SP:=r'.1\U;let SQ:=r'.2\U
   (SP∪SQ).Nonempty→
   z18 #r.1 #r.2 #SP #SQ+
    (if nf r' =true then
     (1 / 2:ℚ)*z18 #r.1 #r.2 #SP #SQ*
      ((#SP:ℚ)*(#SQ:ℚ) / (((#r.1+#SP:ℕ):ℚ)*((#r.2+#SQ:ℕ):ℚ)))
    else 0)≤33 / 56:=by
   intro s hs t ht r' hba _ hPi hQi SP SQ hne
   have haj:0<#SP+#SQ:=by
    rcases hne with ⟨x,hx⟩;rcases mem_union.mp hx with h | h <;> have:=card_pos.mpr ⟨x,h⟩ <;> omega
   by_cases hnf:nf r' =true
   · rw[if_pos hnf]
     have hak:#r'.1≤4:=by
      simp only[nf,decide_eq_true_eq] at hnf;omega
     have hal:t∈r'.1∩U:=mem_inter.mpr ⟨(mem_inter.mp (hPi ▸ Finset.mem_singleton_self t)).1,Finset.mem_union_right _ ht⟩
     have ham:#SP≤3:=by
      have hc:#SP+#(r'.1∩U)=#r'.1:=Finset.card_sdiff_add_card_inter r'.1 U
      have:=card_pos.mpr ⟨t,hal⟩;omega
     have han:#SQ≤3:=by
      have hsr:#r'.2≤4:=by rw[← (hbal r' hba).1];exact hak
      have h_s:(r'.2∩U).Nonempty:=
       ⟨s,mem_inter.mpr ⟨(mem_inter.mp (hQi ▸ Finset.mem_singleton_self s)).1,Finset.mem_union_left _ hs⟩⟩
      have hc:#SQ+#(r'.2∩U)=#r'.2:=Finset.card_sdiff_add_card_inter r'.2 U
      have:=card_pos.mpr h_s;omega
     have hb:=z1a ham han haj;rw[h3p,h3q];refine le_trans (le_of_eq ?_) hb;push_cast;field_simp
   · rw[if_neg hnf,add_zero,h3p,h3q];have hb:=z1c 3 haj;linarith
  have hsum_st: ∑ p∈r.1×ˢ r.2,
   (((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>∃ r' ∈F,z1d π r').card:ℚ)+
   (1 / 2:ℚ)* ∑ r' ∈M,((Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r').card:ℚ)≤
   (33 / 56:ℚ)*(#E).factorial*z6 r:=by
   have hper:∀ p∈r.1×ˢ r.2,
    (((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>∃ r' ∈F,z1d π r').card:ℚ)+
    (1 / 2:ℚ)* ∑ r' ∈M,(((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>z2d π r r').card:ℚ)≤
    (33 / 56:ℚ)*((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).card:ℚ):=by
    intro p hp;have ⟨hs,ht⟩:=mem_product.mp hp
    have hb:=z37 E F hsub hcross r hrF p.1 p.2 hs ht nf (33 / 56) (by norm_num)
     (fun r' hba hne hPi hQi hSPQ=>hB3 p.1 hs p.2 ht r' hba hne hPi hQi hSPQ)
    let imgSet:=Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2
    let nonint:=F.filter fun r' =>r' ≠ r∧(r'.1\U∪r'.2\U).Nonempty
    have har:imgSet.filter (fun π=>∃ r' ∈F,z1d π r')⊆imgSet.filter (fun π=>∃ r' ∈nonint,z1d π r'):=by
     intro π hπ;have ⟨hπi,r',hba,hsep' ⟩:=mem_filter.mp hπ;have has:=(mem_filter.mp hπi).2
     have hne:r' ≠ r:=fun heq=>by subst heq;exact lt_asymm has.2.2.2.2.1 (hsep' p.1 has.1 p.2 has.2.1 has.2.2.1 has.2.2.2.1)
     refine mem_filter.mpr ⟨hπi,r',mem_filter.mpr ⟨hba,hne,?_⟩,hsep' ⟩
     by_contra hbb
     rw[Finset.not_nonempty_iff_eq_empty,Finset.union_eq_empty] at hbb;have hsw:=z39 (hsub r hrF).1 (hsub r hrF).2.1 (hsub r hrF).2.2
      (hsub r' hba).1 (hsub r' hba).2.1 has hsep' (hcross r' hba r hrF hne).1
      (inter_comm r.1 r'.2 ▸ (hcross r hrF r' hba hne.symm).1) hbb
      (by rw[h3p];exact (hbal r' hba).2) (by rw[h3q,← (hbal r' hba).1];exact (hbal r' hba).2)
     have hnt:p.2∉r.1.erase p.1:=fun h=>disjoint_left.mp (hsub r hrF).2.2 (Finset.mem_of_mem_erase h) ht;have hns:p.1∉r.2.erase p.2:=fun h=>disjoint_right.mp (hsub r hrF).2.2 (Finset.mem_of_mem_erase h) hs
     have o: ∑ x∈r'.1,x= ∑ x∈r.1,x - p.1+p.2:=by rw[hsw.1,sum_insert hnt,Finset.sum_erase_eq_sub hs];ring
     have q: ∑ x∈r'.2,x= ∑ x∈r.2,x - p.2+p.1:=by rw[hsw.2,sum_insert hns,Finset.sum_erase_eq_sub ht];ring
     have hax:2*p.1=2*p.2:=by linear_combination hdisp r hrF - hdisp r' hba+o - q
     exact disjoint_left.mp (hsub r hrF).2.2 hs (hinj (hEA ((hsub r hrF).1 hs)) (hEA ((hsub r hrF).2.1 ht)) hax ▸ ht)
    have hay: ∑ r' ∈M,((imgSet.filter fun π=>z2d π r r').card:ℚ)=
     ∑ r' ∈nonint.filter (fun r' =>nf r' =true),((imgSet.filter fun π=>z2d π r r').card:ℚ):=by
     have haz:nonint.filter (fun r' =>nf r' =true)⊆M:=fun r' hr' =>by
      have ⟨hr'n,hnf⟩:=mem_filter.mp hr';have hba:=(mem_filter.mp hr'n).1;simp only[nf,decide_eq_true_eq] at hnf;exact hnf.elim (fun h=>Finset.mem_union_left _ (mem_filter.mpr ⟨hba,h⟩))
       (fun h=>Finset.mem_union_right _ (mem_filter.mpr ⟨hba,h⟩))
     symm;refine sum_subset haz fun r' hr'M hnot=>?_
     have hbb:imgSet.filter (fun π=>z2d π r r')=∅:=Finset.filter_eq_empty_iff.mpr fun π hπ hn=>by
      have hne:r' ≠ r:=fun heq=>by
       subst heq;rcases hn with ⟨s0,t0,s',t',_,ht0E,_,ht'E,hi0,hi',htlt,_⟩;have ⟨_,ht' ⟩:=z38 hi0 hi';have he:(⟨t0,ht0E⟩:E)=⟨t',ht'E⟩:=Subtype.ext ht';rw[he] at htlt;exact lt_irrefl _ htlt
      have hba:r' ∈F:=f ▸ Finset.mem_union_left _ hr'M
      have hbc:nf r' =true:=by
       simp only[nf,decide_eq_true_eq];rcases mem_union.mp hr'M with h | h
       · exact Or.inl (mem_filter.mp h).2
       · exact Or.inr (mem_filter.mp h).2
      exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨hba,hne,hac r (Finset.mem_union_left _ hr3) r' hr'M hne π hn⟩,hbc ⟩)
     rw[hbb,card_empty,Nat.cast_zero]
    have hbd:((imgSet.filter fun π=>∃ r' ∈F,z1d π r').card:ℚ)≤
     ((imgSet.filter fun π=>∃ r' ∈nonint,z1d π r').card:ℚ):=by
     exact_mod_cast card_le_card har
    rw[hay];have hb':((imgSet.filter fun π=>∃ r' ∈nonint,z1d π r').card:ℚ)+
     (1 / 2:ℚ)* ∑ r' ∈nonint.filter (fun r' =>nf r' =true),((imgSet.filter fun π=>z2d π r r').card:ℚ)≤
     (33 / 56:ℚ)*(imgSet.card:ℚ):=by
     convert hb using 2
    linarith
   have hbe:=sum_le_sum hper;have hbf: ∑ p∈r.1×ˢ r.2,(33 / 56:ℚ)*((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).card:ℚ)=
    (33 / 56:ℚ)*(#E).factorial*z6 r:=by
    rw[← mul_sum];have hbg: ∑ p∈r.1×ˢ r.2,((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).card:ℚ)=
     (#E).factorial*z6 r:=by
     have hpq:(0:ℚ)<(#r.1:ℚ)*(#r.2:ℚ):=by rw[h3p,h3q];norm_num
     apply mul_right_cancel₀ hpq.ne';rw[sum_mul,sum_congr rfl fun p hp=>
      z32 E r (hsub r hrF).1 (hsub r hrF).2.1 (hsub r hrF).2.2 (mem_product.mp hp).1 (mem_product.mp hp).2]
     simp only[sum_const,card_product,nsmul_eq_mul,Nat.cast_mul];ring
    rw[hbg];ring
   have hbi: ∑ p∈r.1×ˢ r.2,∑ r' ∈M,(((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>z2d π r r').card:ℚ)=
    ∑ r' ∈M,((Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r').card:ℚ):=by
    rw[sum_comm];refine sum_congr rfl fun r' _ => ?_;have hd:((r.1×ˢ r.2:Finset (ZMod N×ZMod N)):Set (ZMod N×ZMod N)).PairwiseDisjoint
     (fun p=>(Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>z2d π r r'):=
     fun p1 _ p2 _ hne=>disjoint_left.mpr fun π h1 h2=>hne (by
      have ⟨hs,ht⟩:=z38 (mem_filter.mp (mem_filter.mp h1).1).2
       (mem_filter.mp (mem_filter.mp h2).1).2
      exact Prod.ext hs ht)
    have heq:(r.1×ˢ r.2).biUnion (fun p=>(Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>z2d π r r')=
     Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r':=by
     ext π;simp only[mem_biUnion,mem_filter,mem_univ,true_and,mem_product]
     constructor
     · rintro ⟨_,_,_,hn⟩;exact hn
     · intro hn;rcases hn with ⟨s0,t0,_,_,_,_,_,_,hi0,hi',htlt,hslt⟩;exact ⟨(s0,t0),⟨hi0.1,hi0.2.1⟩,hi0,s0,t0,_,_,_,_,_,_,hi0,hi',htlt,hslt⟩
    rw[← heq,card_biUnion hd,Nat.cast_sum]
   rw[sum_add_distrib,← mul_sum,hbi,hbf] at hbe;exact hbe
  have himg_split: ∑ p∈r.1×ˢ r.2,
   (((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>∃ r' ∈F,z1d π r').card:ℚ)+
   ((uncov.filter fun π=>∃ s t,z1e π r s t).card:ℚ)=(#E).factorial*z6 r:=by
   have hd:((r.1×ˢ r.2:Finset (ZMod N×ZMod N)):Set (ZMod N×ZMod N)).PairwiseDisjoint
    (fun p=>Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2):=
    fun p1 _ p2 _ hne=>disjoint_left.mpr fun π h1 h2=>hne (by
     have ⟨hs,ht⟩:=z38 (mem_filter.mp h1).2 (mem_filter.mp h2).2;exact Prod.ext hs ht)
   have hbk:∀ p∈r.1×ˢ r.2,
    (((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>∃ r' ∈F,z1d π r').card:ℚ)+
    ((uncov.filter fun π=>z1e π r p.1 p.2).card:ℚ)=
    ((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).card:ℚ):=fun p _ => by
    let im:=Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2
    have hbl:Disjoint (im.filter fun π=>∃ r' ∈F,z1d π r') (uncov.filter fun π=>z1e π r p.1 p.2):=
     disjoint_left.mpr fun π h1 h2=>(mem_filter.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).2
    have hun:im.filter (fun π=>∃ r' ∈F,z1d π r')∪uncov.filter (fun π=>z1e π r p.1 p.2)=im:=by
     ext π;simp only[im,uncov,mem_union,mem_filter,mem_univ,true_and]
     exact ⟨fun h=>h.elim And.left And.right,fun h=>by by_cases hx:∃ r' ∈F,z1d π r';exact Or.inl ⟨h,hx⟩;exact Or.inr ⟨hx,h⟩⟩
    have h:=card_union_of_disjoint hbl;rw[hun] at h;exact_mod_cast h.symm
   have hbn: ∑ p∈r.1×ˢ r.2,((uncov.filter fun π=>z1e π r p.1 p.2).card:ℚ)=
    ((uncov.filter fun π=>∃ s t,z1e π r s t).card:ℚ):=by
    have hd':((r.1×ˢ r.2:Finset (ZMod N×ZMod N)):Set (ZMod N×ZMod N)).PairwiseDisjoint
     (fun p=>uncov.filter fun π=>z1e π r p.1 p.2):=
     fun p1 _ p2 _ hne=>disjoint_left.mpr fun π h1 h2=>hne (by
      have ⟨hs,ht⟩:=z38 (mem_filter.mp h1).2 (mem_filter.mp h2).2;exact Prod.ext hs ht)
    have heq:(r.1×ˢ r.2).biUnion (fun p=>uncov.filter fun π=>z1e π r p.1 p.2)=
     uncov.filter fun π=>∃ s t,z1e π r s t:=by
     ext π;simp only[mem_biUnion,mem_filter,mem_product,Prod.exists]
     exact ⟨by rintro ⟨s,t,_,hu,hi⟩;exact ⟨hu,s,t,hi⟩,by rintro ⟨hu,s,t,hi⟩;exact ⟨s,t,⟨hi.1,hi.2.1⟩,hu,hi⟩⟩
    rw[← heq,card_biUnion hd',Nat.cast_sum]
   calc _ = ∑ p∈r.1×ˢ r.2,(((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>∃ r' ∈F,z1d π r').card:ℚ)+
            ∑ p∈r.1×ˢ r.2,((uncov.filter fun π=>z1e π r p.1 p.2).card:ℚ):=by rw[hbn]
     _ = ∑ p∈r.1×ˢ r.2,((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).card:ℚ):=by
           rw[← sum_add_distrib];exact sum_congr rfl hbk
     _ = (#E).factorial*z6 r:=by
           have hpq:(0:ℚ)<(#r.1:ℚ)*(#r.2:ℚ):=by rw[h3p,h3q];norm_num
           apply mul_right_cancel₀ hpq.ne';rw[sum_mul,sum_congr rfl fun p hp=>
             z32 E r (hsub r hrF).1 (hsub r hrF).2.1 (hsub r hrF).2.2 (mem_product.mp hp).1 (mem_product.mp hp).2]
           simp only[sum_const,card_product,nsmul_eq_mul,Nat.cast_mul];ring
  linarith
 have hbp:∀ r∈R4,
  (13 / 30:ℚ)*(#E).factorial*z6 r -
  (13 / 30:ℚ)* ∑ r' ∈R3,((Finset.univ.filter fun π:E ≃ Fin #E=>
   z1d π r' ∧r'.1∪r'.2⊆r.1∪r.2∧∃ s t,z1e π r s t).card:ℚ)≤
  ((uncov.filter fun π=>∃ s t,z1e π r s t).card:ℚ) -
  (1 / 2:ℚ)* ∑ r' ∈M,((Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r').card:ℚ):=by
  intro r hr4;have hrF:=(mem_filter.mp hr4).1;have h4p:=(mem_filter.mp hr4).2;have h4q:#r.2=4:=(hbal r hrF).1.symm.trans h4p
  let U:=r.1∪r.2
  have hUE:U⊆E:=union_subset (hsub r hrF).1 (hsub r hrF).2.1
  let nf:SRow (ZMod N)→ Bool:=fun r' =>decide (#r'.1=3∨#r'.1=4)
  let nonint:=F.filter fun r' =>r' ≠ r∧(r'.1\U∪r'.2\U).Nonempty
  have hB4:∀ s∈r.1,∀ t∈r.2,∀ r' ∈F,r' ≠ r→ r'.1∩r.2={t}→ r'.2∩r.1={s}→
   let SP:=r'.1\U;let SQ:=r'.2\U
   (SP∪SQ).Nonempty→
   z18 #r.1 #r.2 #SP #SQ+
    (if nf r' =true then
     (1 / 2:ℚ)*z18 #r.1 #r.2 #SP #SQ*
      ((#SP:ℚ)*(#SQ:ℚ) / (((#r.1+#SP:ℕ):ℚ)*((#r.2+#SQ:ℕ):ℚ)))
    else 0)≤17 / 30:=by
   intro s hs t ht r' hba _ hPi hQi SP SQ hne
   have haj:0<#SP+#SQ:=by
    rcases hne with ⟨x,hx⟩;rcases mem_union.mp hx with h | h <;> have:=card_pos.mpr ⟨x,h⟩ <;> omega
   by_cases hnf:nf r' =true
   · rw[if_pos hnf]
     have hak:#r'.1≤4:=by simp only[nf,decide_eq_true_eq] at hnf;omega
     have hal:t∈r'.1∩U:=mem_inter.mpr ⟨(mem_inter.mp (hPi ▸ Finset.mem_singleton_self t)).1,Finset.mem_union_right _ ht⟩;have hbu:s∈r'.2∩U:=mem_inter.mpr ⟨(mem_inter.mp (hQi ▸ Finset.mem_singleton_self s)).1,Finset.mem_union_left _ hs⟩
     have ham:#SP≤3:=by
      have hc:#SP+#(r'.1∩U)=#r'.1:=Finset.card_sdiff_add_card_inter r'.1 U
      have:=card_pos.mpr ⟨t,hal⟩;omega
     have han:#SQ≤3:=by
      have hsr:#r'.2≤4:=by rw[← (hbal r' hba).1];exact hak
      have hc:#SQ+#(r'.2∩U)=#r'.2:=Finset.card_sdiff_add_card_inter r'.2 U
      have:=card_pos.mpr ⟨s,hbu⟩;omega
     have hb:=z1b ham han haj;rw[h4p,h4q];refine le_trans (le_of_eq ?_) hb;push_cast;field_simp
   · rw[if_neg hnf,add_zero,h4p,h4q];have hb:=z1c 4 haj;linarith
  have hbv:∀ p∈r.1×ˢ r.2,
   (13 / 30:ℚ)*((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).card:ℚ) -
   (13 / 30:ℚ)*(((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>
    ∃ r' ∈R3,r'.1∪r'.2⊆U∧z1d π r').card:ℚ)≤
   ((uncov.filter fun π=>z1e π r p.1 p.2).card:ℚ) -
   (1 / 2:ℚ)* ∑ r' ∈M,(((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>z2d π r r').card:ℚ):=by
   intro p hp;have ⟨hs,ht⟩:=mem_product.mp hp
   let imgSet:=Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2
   let goodS:Finset ((U:Finset (ZMod N)) ≃ Fin #U):=Finset.univ.filter fun σ=>
    (σ ⟨p.2,Finset.mem_union_right _ ht⟩).val<(σ ⟨p.1,Finset.mem_union_left _ hs⟩).val∧
    (∀ x∈r.1.erase p.1,∀ (hx:x∈U),(σ ⟨x,hx⟩).val<(σ ⟨p.2,Finset.mem_union_right _ ht⟩).val)∧
    (∀ y∈r.2.erase p.2,∀ (hy:y∈U),(σ ⟨p.1,Finset.mem_union_left _ hs⟩).val<(σ ⟨y,hy⟩).val)
   let fiber (σ:(U:Finset (ZMod N)) ≃ Fin #U):Finset (E ≃ Fin #E):=
    Finset.univ.filter fun π=>
     ∀ u v:U,(π ⟨u.1,hUE u.2⟩).val<(π ⟨v.1,hUE v.2⟩).val↔(σ u).val<(σ v).val
   have hbw:imgSet=goodS.biUnion fiber:=by
    ext π;simp only[imgSet,mem_filter,mem_univ,true_and,mem_biUnion,goodS,fiber]
    constructor
    · rintro ⟨_,_,_,_,hts,hP,hQ⟩
      let S:Finset (Fin #E):=U.attach.image fun u=>π ⟨u.1,hUE u.2⟩
      have hS:#S=#U:=(card_image_of_injective U.attach (fun x y h=>Subtype.ext (congrArg (fun z:E=>z.1) (π.injective h)))).trans card_attach
      let σ:(U:Finset (ZMod N)) ≃ Fin #U:=
       {toFun:=fun u=>(S.orderIsoOfFin hS).symm ⟨π ⟨u.1,hUE u.2⟩,mem_image.mpr ⟨u,mem_attach _ _,rfl⟩⟩
        invFun:=fun k=>⟨(π.symm (S.orderIsoOfFin hS k).1).1,by
         rcases mem_image.mp (S.orderIsoOfFin hS k).2 with ⟨u,_,hu⟩
         have he:π.symm (S.orderIsoOfFin hS k).1=⟨u.1,hUE u.2⟩:=by apply π.injective;simpa using hu.symm
         rw[congrArg (fun z:E=>z.1) he];exact u.2⟩
        left_inv:=fun u=>by ext;simp
        right_inv:=fun k=>by apply (S.orderIsoOfFin hS).injective;ext;simp}
      have hbx:∀ u v:U,(π ⟨u.1,hUE u.2⟩).val<(π ⟨v.1,hUE v.2⟩).val↔(σ u).val<(σ v).val:=fun u v=>by
       have:=(S.orderIsoOfFin hS).lt_iff_lt (x:=σ u) (y:=σ v)
       simp only[σ,Equiv.coe_fn_mk,OrderIso.apply_symm_apply] at this;exact this
      exact ⟨σ,⟨(hbx _ _).mp hts,fun x hx hxU=>(hbx _ _).mp (hP x hx (hUE hxU)),fun y hy hyU=>(hbx _ _).mp (hQ y hy (hUE hyU))⟩,hbx⟩
    · rintro ⟨σ,⟨hts,hP,hQ⟩,hbx⟩
      exact ⟨hs,ht,hUE (Finset.mem_union_left _ hs),hUE (Finset.mem_union_right _ ht),
       (hbx _ _).mpr hts,fun x hx hxE=>(hbx _ _).mpr (hP x hx (Finset.mem_union_left _ (Finset.mem_of_mem_erase hx))),
       fun y hy hyE=>(hbx _ _).mpr (hQ y hy (Finset.mem_union_right _ (Finset.mem_of_mem_erase hy)))⟩
   have hbl:(goodS:Set ((U:Finset (ZMod N)) ≃ Fin #U)).PairwiseDisjoint fiber:=by
    intro σ1 _ σ2 _ hne;refine disjoint_left.mpr fun π h1 h2=>hne ?_;have ho1:=(mem_filter.mp h1).2;have ho2:=(mem_filter.mp h2).2
    have hsm:StrictMono (fun k=>σ1 (σ2.symm k)):=fun k1 k2 hlt=>by
     have:=(ho1 (σ2.symm k1) (σ2.symm k2)).symm.trans (ho2 (σ2.symm k1) (σ2.symm k2))
     exact this.mpr (by simp[hlt])
    have hid:∀ k:Fin #U,σ1 (σ2.symm k)=k:=by
     have e:∀ k:Fin #U,k.val≤(σ1 (σ2.symm k)).val:=fun k=>by
      rcases k with ⟨m,hm⟩;induction m with
      | zero=>exact Nat.zero_le _
      | succ m ih=>exact Nat.lt_of_le_of_lt (ih (by omega)) (hsm (show (⟨m,by omega⟩:Fin #U)<⟨m+1,hm⟩ from by simp))
     have hj:∀ k:Fin #U,(σ1 (σ2.symm k)).val≤ k.val:=fun k=>by
      have hcc:∀ d:ℕ,∀ (hd:d<#U),(σ1 (σ2.symm ⟨#U - 1 - d,by omega⟩)).val≤#U - 1 - d:=fun d=>by
       induction d with
       | zero=>intro hd;exact Nat.le_sub_one_of_lt (σ1 (σ2.symm ⟨#U - 1 - 0,by omega⟩)).isLt
       | succ d ih=>
        intro hd
        have hlt:(σ1 (σ2.symm ⟨#U - 1 - (d+1),by omega⟩)).val<(σ1 (σ2.symm ⟨#U - 1 - d,by omega⟩)).val:=
         hsm (show (⟨#U - 1 - (d+1),by omega⟩:Fin #U)<⟨#U - 1 - d,by omega⟩ from by simp only[Fin.mk_lt_mk];omega)
        have hih:=ih (by omega);omega
      have hk:=hcc (#U - 1 - k.val) (by omega)
      have heq:#U - 1 - (#U - 1 - k.val)=k.val:=by omega
      rw[show (⟨#U - 1 - (#U - 1 - k.val),by omega⟩:Fin #U)=k from Fin.ext heq,heq] at hk;exact hk
     intro k;exact Fin.ext (le_antisymm (hj k) (e k))
    ext u;have:=hid (σ2 u);simp only[Equiv.symm_apply_apply] at this;exact congrArg Fin.val this
   have hper_σ:∀ σ∈goodS,
    (13 / 30:ℚ)*((fiber σ).card:ℚ) -
    (13 / 30:ℚ)*(((fiber σ).filter fun π=>∃ r' ∈R3,r'.1∪r'.2⊆U∧z1d π r').card:ℚ)≤
    (((fiber σ).filter fun π=>¬∃ r' ∈F,z1d π r').card:ℚ) -
    (1 / 2:ℚ)* ∑ r' ∈M,(((fiber σ).filter fun π=>z2d π r r').card:ℚ):=by
    intro σ hσ;have ⟨hts,hPσ,hQσ⟩:=(mem_filter.mp hσ).2;by_cases hbadσ:∃ r' ∈R3,r'.1∪r'.2⊆U∧
     ∀ x∈r'.1,∀ y∈r'.2,∀ (hx:x∈U) (hy:y∈U),(σ ⟨x,hx⟩).val<(σ ⟨y,hy⟩).val
    · rcases hbadσ with ⟨r',hr'3,hct,hsepσ⟩;have hba:=(mem_filter.mp hr'3).1
      have hce:r' ≠ r:=fun heq=>by have h3':=(mem_filter.mp hr'3).2;rw[heq,h4p] at h3';omega
      have hcg:(fiber σ).filter (fun π=>∃ r0∈R3,r0.1∪r0.2⊆U∧z1d π r0)=fiber σ:=
       Finset.filter_eq_self.mpr fun π hπ=>⟨r',hr'3,hct,fun x hx y hy hxE hyE=>
        ((mem_filter.mp hπ).2 ⟨x,hct (Finset.mem_union_left _ hx)⟩ ⟨y,hct (Finset.mem_union_right _ hy)⟩).mpr
         (hsepσ x hx y hy _ _)⟩
      have hch:∀ r'' ∈M,(fiber σ).filter (fun π=>z2d π r r'')=∅:=fun r'' hr''M=>
       Finset.filter_eq_empty_iff.mpr fun π hπ hn=>by
        have hbx:=(mem_filter.mp hπ).2;have hsep_π:z1d π r':=fun x hx y hy hxE hyE=>
         (hbx ⟨x,hct (Finset.mem_union_left _ hx)⟩ ⟨y,hct (Finset.mem_union_right _ hy)⟩).mpr (hsepσ x hx y hy _ _)
        have himg_π:z1e π r p.1 p.2:=⟨hs,ht,hUE (Finset.mem_union_left _ hs),hUE (Finset.mem_union_right _ ht),
         (hbx _ _).mpr hts,fun x hx hxE=>(hbx ⟨x,Finset.mem_union_left _ (Finset.mem_of_mem_erase hx)⟩ _).mpr (hPσ x hx _),
         fun y hy hyE=>(hbx _ ⟨y,Finset.mem_union_right _ (Finset.mem_of_mem_erase hy)⟩).mpr (hQσ y hy _)⟩
        have hci:r'' ∈F:=f ▸ Finset.mem_union_left _ hr''M
        have hcj:r'' ≠ r:=fun heq=>by
         subst heq;rcases hn with ⟨s0,t0,s',t',_,ht0E,_,ht'E,hi0,hi',htlt,_⟩;have ⟨_,ht' ⟩:=z38 hi0 hi';have he:(⟨t0,ht0E⟩:E)=⟨t',ht'E⟩:=Subtype.ext ht';rw[he] at htlt;exact lt_irrefl _ htlt
        have hne3:r' ≠ r'':=fun heq=>by
         subst heq;rcases hn with ⟨s0,t0,s',t',hs0E,ht0E,hs'E,ht'E,hi0,hi',htlt,hslt⟩;have ⟨hs0,ht0⟩:=z38 hi0 himg_π;have hcl:=hct (Finset.mem_union_left _ hi'.1);rcases mem_union.mp hcl with hP | hQ
         · by_cases h:s' =p.1
           · have he:(⟨s',hs'E⟩:E)=⟨s0,hs0E⟩:=Subtype.ext (h.trans hs0.symm);rw[he] at hslt;exact lt_irrefl _ hslt
           · have he:(⟨t0,ht0E⟩:E)=⟨p.2,hUE (Finset.mem_union_right _ ht)⟩:=Subtype.ext ht0;rw[he] at htlt;exact lt_asymm hi'.2.2.2.2.1 (lt_trans (himg_π.2.2.2.2.2.1 s' (mem_erase.mpr ⟨h,hP⟩) hs'E) htlt)
         · by_cases h:s' =p.2
           · have he:(⟨s',hs'E⟩:E)=⟨t0,ht0E⟩:=Subtype.ext (h.trans ht0.symm);rw[← he] at htlt;exact lt_asymm hi'.2.2.2.2.1 htlt
           · have he:(⟨s0,hs0E⟩:E)=⟨p.1,hUE (Finset.mem_union_left _ hs)⟩:=Subtype.ext hs0;rw[he] at hslt;exact lt_asymm (himg_π.2.2.2.2.2.2 s' (mem_erase.mpr ⟨h,hQ⟩) hs'E) hslt
        have ⟨hc1,hc2⟩:=hcross r' hba r'' hci hne3;rcases hn with ⟨s0,t0,s',t',hs0E,ht0E,hs'E,ht'E,hi0,hi',htlt,hslt⟩;have ⟨hs0,ht0⟩:=z38 hi0 himg_π;have hcm:p.1∈E:=hUE (Finset.mem_union_left _ hs);have hcn:p.2∈E:=hUE (Finset.mem_union_right _ ht)
        have hco:(π ⟨s',hs'E⟩).val<(π ⟨p.1,hcm ⟩).val:=by
         have he:(⟨s0,hs0E⟩:E)=⟨p.1,hcm ⟩:=Subtype.ext hs0
         rwa [he] at hslt
        have hcp:(π ⟨p.2,hcn ⟩).val<(π ⟨t',ht'E⟩).val:=by
         have he:(⟨t0,ht0E⟩:E)=⟨p.2,hcn ⟩:=Subtype.ext ht0
         rwa [he] at htlt
        have had:s' ∉U:=fun hU=>by
         rcases mem_union.mp hU with hP | hQ
         · by_cases h:s' =p.1
           · have he:(⟨s',hs'E⟩:E)=⟨p.1,hcm ⟩:=Subtype.ext h;rw[he] at hco;exact lt_irrefl _ hco
           · exact lt_asymm hi'.2.2.2.2.1 (lt_trans (himg_π.2.2.2.2.2.1 s' (mem_erase.mpr ⟨h,hP⟩) hs'E) hcp)
         · by_cases h:s' =p.2
           · have he:(⟨s',hs'E⟩:E)=⟨p.2,hcn ⟩:=Subtype.ext h;rw[← he] at hcp;exact lt_asymm hi'.2.2.2.2.1 hcp
           · exact lt_asymm (himg_π.2.2.2.2.2.2 s' (mem_erase.mpr ⟨h,hQ⟩) hs'E) hco
        have hcq:t' ∉U:=fun hU=>by
         rcases mem_union.mp hU with hP | hQ
         · by_cases h:t' =p.1
           · have he:(⟨t',ht'E⟩:E)=⟨p.1,hcm ⟩:=Subtype.ext h;rw[← he] at hco;exact lt_asymm hi'.2.2.2.2.1 hco
           · exact lt_asymm (himg_π.2.2.2.2.2.1 t' (mem_erase.mpr ⟨h,hP⟩) ht'E) hcp
         · by_cases h:t' =p.2
           · have he:(⟨t',ht'E⟩:E)=⟨p.2,hcn ⟩:=Subtype.ext h;rw[he] at hcp;exact lt_irrefl _ hcp
           · exact lt_asymm hi'.2.2.2.2.1 (lt_trans hco (himg_π.2.2.2.2.2.2 t' (mem_erase.mpr ⟨h,hQ⟩) ht'E))
        rcases hc1 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;have hxU:x∈U:=hct (Finset.mem_union_left _ hx1);have ⟨hP'i,hQ'i⟩:=z23 (hsub r hrF).1 (hsub r hrF).2.1 (hsub r' hba).1 (hsub r' hba).2.1
         himg_π hsep_π (hcross r' hba r hrF hce).1 (hcross r hrF r' hba hce.symm).1
        rcases mem_union.mp hxU with hxP | hxQ
        · by_cases h:x=p.1
          · have hbu:p.1∈r'.2:=(mem_inter.mp (hQ'i ▸ Finset.mem_singleton_self p.1)).1;exact disjoint_left.mp (hsub r' hba).2.2 hx1 (h ▸ hbu)
          · exact lt_asymm hi'.2.2.2.2.1 (lt_trans (hi'.2.2.2.2.2.2 x (mem_erase.mpr ⟨fun hh=>hcq (hh ▸ hxU),hx2⟩) ((hsub r' hba).1 hx1))
             (lt_trans (himg_π.2.2.2.2.2.1 x (mem_erase.mpr ⟨h,hxP⟩) ((hsub r' hba).1 hx1)) hcp))
        · have hxt:x=p.2:=by
           have:x∈r'.1∩r.2:=mem_inter.mpr ⟨hx1,hxQ⟩
           rw[hP'i,mem_singleton] at this;exact this
          have hal:p.2∈r''.1:=by
           rcases (hcross r'' hci r hrF hcj).1 with ⟨y,hy⟩;have ⟨hy1,hy2⟩:=mem_inter.mp hy;by_cases hyt:y=p.2;exact hyt ▸ hy1
           · exfalso;exact lt_asymm hi'.2.2.2.2.1 (lt_trans (lt_trans hco (himg_π.2.2.2.2.2.2 y (mem_erase.mpr ⟨hyt,hy2⟩) ((hsub r'' hci).1 hy1)))
              (hi'.2.2.2.2.2.1 y (mem_erase.mpr ⟨fun hh=>had (hh ▸ Finset.mem_union_right _ hy2),hy1⟩) ((hsub r'' hci).1 hy1)))
          exact disjoint_left.mp (hsub r'' hci).2.2 hal (hxt ▸ hx2)
      rw[hcg,sub_self];have hns: ∑ r'' ∈M,(((fiber σ).filter fun π=>z2d π r r'').card:ℚ)=0:=
       sum_eq_zero fun r'' hr'' =>by rw[hch r'' hr'',card_empty,Nat.cast_zero]
      rw[hns];simp
    · push Not at hbadσ
      have hb:=z33 E F hsub hcross r hrF p.1 p.2 hs ht σ hts hPσ hQσ nf (17 / 30) (by norm_num)
       (fun r' hba hne hPi hQi hSPQ=>hB4 p.1 hs p.2 ht r' hba hne hPi hQi hSPQ)
      have har:(fiber σ).filter (fun π=>∃ r' ∈F,z1d π r')⊆
       (fiber σ).filter (fun π=>∃ r' ∈nonint,z1d π r'):=by
       intro π hπ;have ⟨hπf,r',hba,hsep' ⟩:=mem_filter.mp hπ;have hbx:=(mem_filter.mp hπf).2;have has:z1e π r p.1 p.2:=⟨hs,ht,hUE (Finset.mem_union_left _ hs),hUE (Finset.mem_union_right _ ht),
        (hbx _ _).mpr hts,fun x hx hxE=>(hbx ⟨x,Finset.mem_union_left _ (Finset.mem_of_mem_erase hx)⟩ _).mpr (hPσ x hx _),
        fun y hy hyE=>(hbx _ ⟨y,Finset.mem_union_right _ (Finset.mem_of_mem_erase hy)⟩).mpr (hQσ y hy _)⟩
       have hne:r' ≠ r:=fun heq=>by subst heq;exact lt_asymm has.2.2.2.2.1 (hsep' p.1 has.1 p.2 has.2.1 has.2.2.1 has.2.2.2.1)
       refine mem_filter.mpr ⟨hπf,r',mem_filter.mpr ⟨hba,hne,?_⟩,hsep' ⟩
       by_contra hbb
       rw[Finset.not_nonempty_iff_eq_empty,Finset.union_eq_empty] at hbb;by_cases h3':#r'.1=3
       · have hct:r'.1∪r'.2⊆U:=union_subset (sdiff_eq_empty_iff_subset.mp hbb.1) (sdiff_eq_empty_iff_subset.mp hbb.2)
         rcases hbadσ r' (mem_filter.mpr ⟨hba,h3' ⟩) hct with ⟨x,hx,y,hy,hxU,hyU,e⟩;exact not_lt_of_ge e ((hbx ⟨x,hxU⟩ ⟨y,hyU⟩).mp (hsep' x hx y hy (hUE hxU) (hUE hyU)))
       · have h4':4≤#r'.1:=by have:=(hbal r' hba).2;omega
         have hsw:=z39 (hsub r hrF).1 (hsub r hrF).2.1 (hsub r hrF).2.2
          (hsub r' hba).1 (hsub r' hba).2.1 has hsep' (hcross r' hba r hrF hne).1
          (inter_comm r.1 r'.2 ▸ (hcross r hrF r' hba hne.symm).1) hbb (by omega) (by rw[h4q,← (hbal r' hba).1];exact h4')
         have hnt:p.2∉r.1.erase p.1:=fun h=>disjoint_left.mp (hsub r hrF).2.2 (Finset.mem_of_mem_erase h) ht;have hns:p.1∉r.2.erase p.2:=fun h=>disjoint_right.mp (hsub r hrF).2.2 (Finset.mem_of_mem_erase h) hs
         have o: ∑ x∈r'.1,x= ∑ x∈r.1,x - p.1+p.2:=by rw[hsw.1,sum_insert hnt,Finset.sum_erase_eq_sub hs];ring
         have q: ∑ x∈r'.2,x= ∑ x∈r.2,x - p.2+p.1:=by rw[hsw.2,sum_insert hns,Finset.sum_erase_eq_sub ht];ring
         have hax:2*p.1=2*p.2:=by linear_combination hdisp r hrF - hdisp r' hba+o - q
         exact disjoint_left.mp (hsub r hrF).2.2 hs (hinj (hEA ((hsub r hrF).1 hs)) (hEA ((hsub r hrF).2.1 ht)) hax ▸ ht)
      have hay: ∑ r' ∈M,(((fiber σ).filter fun π=>z2d π r r').card:ℚ)=
       ∑ r' ∈nonint.filter (fun r' =>nf r' =true),(((fiber σ).filter fun π=>z2d π r r').card:ℚ):=by
       have haz:nonint.filter (fun r' =>nf r' =true)⊆M:=fun r' hr' =>by
        have ⟨hr'n,hnf⟩:=mem_filter.mp hr';have hba:=(mem_filter.mp hr'n).1;simp only[nf,decide_eq_true_eq] at hnf;exact hnf.elim (fun h=>Finset.mem_union_left _ (mem_filter.mpr ⟨hba,h⟩))
         (fun h=>Finset.mem_union_right _ (mem_filter.mpr ⟨hba,h⟩))
       symm;refine sum_subset haz fun r' hr'M hnot=>?_
       have hbb:(fiber σ).filter (fun π=>z2d π r r')=∅:=Finset.filter_eq_empty_iff.mpr fun π _ hn=>by
        have hne:r' ≠ r:=fun heq=>by
         subst heq;rcases hn with ⟨s0,t0,s',t',_,ht0E,_,ht'E,hi0,hi',htlt,_⟩;have ⟨_,ht' ⟩:=z38 hi0 hi';have he:(⟨t0,ht0E⟩:E)=⟨t',ht'E⟩:=Subtype.ext ht';rw[he] at htlt;exact lt_irrefl _ htlt
        have hba:r' ∈F:=f ▸ Finset.mem_union_left _ hr'M
        have hbc:nf r' =true:=by
         simp only[nf,decide_eq_true_eq];rcases mem_union.mp hr'M with h | h
         · exact Or.inl (mem_filter.mp h).2
         · exact Or.inr (mem_filter.mp h).2
        exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨hba,hne,hac r (Finset.mem_union_right _ hr4) r' hr'M hne π hn⟩,hbc ⟩)
       rw[hbb,card_empty,Nat.cast_zero]
      have hcv:Disjoint ((fiber σ).filter fun π=>∃ r' ∈F,z1d π r') ((fiber σ).filter fun π=>¬∃ r' ∈F,z1d π r'):=
       disjoint_left.mpr fun π h1 h2=>(mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hcw:(fiber σ).filter (fun π=>∃ r' ∈F,z1d π r')∪(fiber σ).filter (fun π=>¬∃ r' ∈F,z1d π r')=fiber σ:=by
       ext π;simp only[mem_union,mem_filter]
       exact ⟨fun h=>h.elim And.left And.left,fun h=>by by_cases hx:∃ r' ∈F,z1d π r';exact Or.inl ⟨h,hx⟩;exact Or.inr ⟨h,hx⟩⟩
      have htot_s:(((fiber σ).filter fun π=>∃ r' ∈F,z1d π r').card:ℚ)+
       (((fiber σ).filter fun π=>¬∃ r' ∈F,z1d π r').card:ℚ)=((fiber σ).card:ℚ):=by
       have h:=card_union_of_disjoint hcv;rw[hcw] at h;exact_mod_cast h.symm
      have hbd:(((fiber σ).filter fun π=>∃ r' ∈F,z1d π r').card:ℚ)≤
       (((fiber σ).filter fun π=>∃ r' ∈nonint,z1d π r').card:ℚ):=by exact_mod_cast card_le_card har
      have hbad_nn:(0:ℚ)≤(((fiber σ).filter fun π=>∃ r' ∈R3,r'.1∪r'.2⊆U∧z1d π r').card:ℚ):=Nat.cast_nonneg _;rw[hay];linarith
   have hl:∀ (P:(E ≃ Fin #E)→ Prop) [DecidablePred P],
    ((imgSet.filter P).card:ℚ)= ∑ σ∈goodS,(((fiber σ).filter P).card:ℚ):=fun P _ => by
    rw[show imgSet.filter P=goodS.biUnion fun σ=>(fiber σ).filter P by rw[hbw,Finset.filter_biUnion],
     card_biUnion (fun σ1 h1 σ2 h2 hne=>Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hbl h1 h2 hne)),
     Nat.cast_sum]
   have hs:=sum_le_sum hper_σ
   have hcx: ∑ σ∈goodS,((fiber σ).card:ℚ)=(imgSet.card:ℚ):=by
    rw[hbw,card_biUnion hbl,Nat.cast_sum]
   have hcy: ∑ σ∈goodS,(((fiber σ).filter fun π=>∃ r' ∈R3,r'.1∪r'.2⊆U∧z1d π r').card:ℚ)=
    ((imgSet.filter fun π=>∃ r' ∈R3,r'.1∪r'.2⊆U∧z1d π r').card:ℚ):=by
    symm;convert hl (fun π=>∃ r' ∈R3,r'.1∪r'.2⊆U∧z1d π r')
   have hcz: ∑ σ∈goodS,(((fiber σ).filter fun π=>¬∃ r' ∈F,z1d π r').card:ℚ)=
    ((uncov.filter fun π=>z1e π r p.1 p.2).card:ℚ):=by
    rw[show uncov.filter (fun π=>z1e π r p.1 p.2)=imgSet.filter (fun π=>¬∃ r' ∈F,z1d π r') by
     ext π;simp[uncov,imgSet,and_comm]]
    symm;convert hl (fun π=>¬∃ r' ∈F,z1d π r')
   have hda: ∑ σ∈goodS,∑ r' ∈M,(((fiber σ).filter fun π=>z2d π r r').card:ℚ)=
    ∑ r' ∈M,((imgSet.filter fun π=>z2d π r r').card:ℚ):=by
    rw[sum_comm];exact sum_congr rfl fun r' _ => by symm;convert hl (fun π=>z2d π r r')
   rw[sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    hcx,hcy,hcz,hda] at hs;exact hs
  have hbe:=sum_le_sum hbv;have hbg: ∑ p∈r.1×ˢ r.2,((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).card:ℚ)=
   (#E).factorial*z6 r:=by
   have hpq:(0:ℚ)<(#r.1:ℚ)*(#r.2:ℚ):=by rw[h4p,h4q];norm_num
   apply mul_right_cancel₀ hpq.ne';rw[sum_mul,sum_congr rfl fun p hp=>
    z32 E r (hsub r hrF).1 (hsub r hrF).2.1 (hsub r hrF).2.2 (mem_product.mp hp).1 (mem_product.mp hp).2]
   simp only[sum_const,card_product,nsmul_eq_mul,Nat.cast_mul];ring
  have hbn: ∑ p∈r.1×ˢ r.2,((uncov.filter fun π=>z1e π r p.1 p.2).card:ℚ)=
   ((uncov.filter fun π=>∃ s t,z1e π r s t).card:ℚ):=by
   have hd:((r.1×ˢ r.2:Finset (ZMod N×ZMod N)):Set (ZMod N×ZMod N)).PairwiseDisjoint
    (fun p=>uncov.filter fun π=>z1e π r p.1 p.2):=
    fun p1 _ p2 _ hne=>disjoint_left.mpr fun π h1 h2=>hne (by
     have ⟨hs,ht⟩:=z38 (mem_filter.mp h1).2 (mem_filter.mp h2).2;exact Prod.ext hs ht)
   have heq:(r.1×ˢ r.2).biUnion (fun p=>uncov.filter fun π=>z1e π r p.1 p.2)=
    uncov.filter fun π=>∃ s t,z1e π r s t:=by
    ext π;simp only[mem_biUnion,mem_filter,mem_product,Prod.exists]
    exact ⟨by rintro ⟨s,t,_,hu,hi⟩;exact ⟨hu,s,t,hi⟩,by rintro ⟨hu,s,t,hi⟩;exact ⟨s,t,⟨hi.1,hi.2.1⟩,hu,hi⟩⟩
   rw[← heq,card_biUnion hd,Nat.cast_sum]
  have hdb: ∑ p∈r.1×ˢ r.2,∑ r' ∈M,(((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>z2d π r r').card:ℚ)=
   ∑ r' ∈M,((Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r').card:ℚ):=by
   rw[sum_comm];refine sum_congr rfl fun r' _ => ?_;have hd:((r.1×ˢ r.2:Finset (ZMod N×ZMod N)):Set (ZMod N×ZMod N)).PairwiseDisjoint
    (fun p=>(Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>z2d π r r'):=
    fun p1 _ p2 _ hne=>disjoint_left.mpr fun π h1 h2=>hne (by
     have ⟨hs,ht⟩:=z38 (mem_filter.mp (mem_filter.mp h1).1).2
      (mem_filter.mp (mem_filter.mp h2).1).2;exact Prod.ext hs ht)
   have heq:(r.1×ˢ r.2).biUnion (fun p=>(Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>z2d π r r')=
    Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r':=by
    ext π;simp only[mem_biUnion,mem_filter,mem_univ,true_and,mem_product]
    exact ⟨by rintro ⟨_,_,_,hn⟩;exact hn,by rintro ⟨s0,t0,hs0E,ht0E,s',t',hs'E,ht'E,hi0,hi',htlt,hslt⟩;exact ⟨(s0,t0),⟨hi0.1,hi0.2.1⟩,hi0,s0,t0,hs0E,ht0E,s',t',hs'E,ht'E,hi0,hi',htlt,hslt⟩⟩
   rw[← heq,card_biUnion hd,Nat.cast_sum]
  have hbad_le: ∑ p∈r.1×ˢ r.2,(((Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>
   ∃ r' ∈R3,r'.1∪r'.2⊆U∧z1d π r').card:ℚ)≤
   ∑ r' ∈R3,((Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r' ∧r'.1∪r'.2⊆U∧∃ s t,z1e π r s t).card:ℚ):=by
   have hd:((r.1×ˢ r.2:Finset (ZMod N×ZMod N)):Set (ZMod N×ZMod N)).PairwiseDisjoint
    (fun p=>(Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>
     ∃ r' ∈R3,r'.1∪r'.2⊆U∧z1d π r'):=
    fun p1 _ p2 _ hne=>disjoint_left.mpr fun π h1 h2=>hne (by
     have ⟨hs,ht⟩:=z38 (mem_filter.mp (mem_filter.mp h1).1).2
      (mem_filter.mp (mem_filter.mp h2).1).2;exact Prod.ext hs ht)
   have hdc:(r.1×ˢ r.2).biUnion (fun p=>(Finset.univ.filter fun π:E ≃ Fin #E=>z1e π r p.1 p.2).filter fun π=>
    ∃ r' ∈R3,r'.1∪r'.2⊆U∧z1d π r')⊆
    R3.biUnion fun r' =>Finset.univ.filter fun π:E ≃ Fin #E=>z1d π r' ∧r'.1∪r'.2⊆U∧∃ s t,z1e π r s t:=by
    intro π hπ;rcases mem_biUnion.mp hπ with ⟨⟨s,t⟩,_,hπf⟩;rcases (mem_filter.mp hπf).2 with ⟨r',hr'3,hct,hsep' ⟩;exact mem_biUnion.mpr ⟨r',hr'3,mem_filter.mpr ⟨mem_univ _,hsep',hct,s,t,(mem_filter.mp (mem_filter.mp hπf).1).2⟩⟩
   exact_mod_cast le_trans (by rw[← card_biUnion hd];exact card_le_card hdc) Finset.card_biUnion_le
  rw[sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
   hbg,hbn,hdb] at hbe
  linarith
 have hbad_tot: ∑ r∈R4,∑ r' ∈R3,((Finset.univ.filter fun π:E ≃ Fin #E=>
  z1d π r' ∧r'.1∪r'.2⊆r.1∪r.2∧∃ s t,z1e π r s t).card:ℚ)≤
  (9 / 56:ℚ)*(#E).factorial*a3:=by
  rw[sum_comm]
  calc _≤ ∑ r' ∈R3,(9 / 56:ℚ)*(#E).factorial*z6 r':=sum_le_sum fun r' hr'3=>by
            have hba:=(mem_filter.mp hr'3).1;have h3p:=(mem_filter.mp hr'3).2;have h3q:#r'.2=3:=(hbal r' hba).1.symm.trans h3p;have hd:(R4:Set (SRow (ZMod N))).PairwiseDisjoint (fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>
                z1d π r' ∧r'.1∪r'.2⊆r.1∪r.2∧∃ s t,z1e π r s t):=by
              intro r1 hr1 r2 hr2 hne;refine disjoint_left.mpr fun π h1 h2=>hne ?_;have hm1:=(mem_filter.mp h1).2;have hm2:=(mem_filter.mp h2).2;rcases hm1.2.2 with ⟨s1,t1,hi1⟩;rcases hm2.2.2 with ⟨s2,t2,hi2⟩;have hdf:=(mem_filter.mp hr1).1;have hdg:=(mem_filter.mp hr2).1;have hp1:=(mem_filter.mp hr1).2;have hp2:=(mem_filter.mp hr2).2;exact z3c hEA hA hinj hsub hcross hdisp hba h3p h3q hm1.1
                hdf hp1 ((hbal r1 hdf).1.symm.trans hp1) hm1.2.1 hi1
                hdg hp2 ((hbal r2 hdg).1.symm.trans hp2) hm2.2.1 hi2
            have hdj:R4.biUnion (fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>
                z1d π r' ∧r'.1∪r'.2⊆r.1∪r.2∧∃ s t,z1e π r s t)⊆
                Finset.univ.filter fun π:E ≃ Fin #E=>
                  z1d π r' ∧∃ r∈F.filter (fun r=>#r.1=4∧#r.2=4),r'.1∪r'.2⊆r.1∪r.2∧∃ s t,z1e π r s t:=by
              intro π hπ;rcases mem_biUnion.mp hπ with ⟨r,hr4,hπf⟩;have hm:=(mem_filter.mp hπf).2;have hrF:=(mem_filter.mp hr4).1;have hp:=(mem_filter.mp hr4).2;simp only[mem_filter,mem_univ,true_and];exact ⟨hm.1,r,⟨hrF,hp,(hbal r hrF).1.symm.trans hp⟩,hm.2.1,hm.2.2⟩
            have hdk: ∑ r∈R4,((Finset.univ.filter fun π:E ≃ Fin #E=>
                z1d π r' ∧r'.1∪r'.2⊆r.1∪r.2∧∃ s t,z1e π r s t).card:ℚ)≤
                ((Finset.univ.filter fun π:E ≃ Fin #E=>
                  z1d π r' ∧∃ r∈F.filter (fun r=>#r.1=4∧#r.2=4),r'.1∪r'.2⊆r.1∪r.2∧∃ s t,z1e π r s t).card:ℚ):=by
              have hc:(R4.biUnion (fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>
                  z1d π r' ∧r'.1∪r'.2⊆r.1∪r.2∧∃ s t,z1e π r s t)).card≤ _:=
                card_le_card hdj
              rw[card_biUnion hd] at hc;exact_mod_cast hc
            have hrk:=z3b hEA hA hinj hsub hcross hdisp r' hba h3p h3q;refine le_trans hdk (le_trans (le_of_eq ?_) hrk);congr 1;congr 1;ext π;simp[mem_filter]
    _ = (9 / 56:ℚ)*(#E).factorial*a3:=by rw[← mul_sum]
 have hM_lb:((23 / 56:ℚ) - w*(13 / 30:ℚ)*(9 / 56:ℚ))*(#E).factorial*a3+
  w*(13 / 30:ℚ)*(#E).factorial*a4≤2*(uncov.card:ℚ):=by
  have hdm:=sum_le_sum hae;have hdn:=sum_le_sum hbp;have hsplit_g: ∑ r∈M,wt r*(((uncov.filter fun π=>∃ s t,z1e π r s t).card:ℚ) -
   (1 / 2:ℚ)* ∑ r' ∈M,((Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r').card:ℚ))=
   ∑ r∈R3,(((uncov.filter fun π=>∃ s t,z1e π r s t).card:ℚ) -
    (1 / 2:ℚ)* ∑ r' ∈M,((Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r').card:ℚ))+
   w* ∑ r∈R4,(((uncov.filter fun π=>∃ s t,z1e π r s t).card:ℚ) -
    (1 / 2:ℚ)* ∑ r' ∈M,((Finset.univ.filter fun π:E ≃ Fin #E=>z2d π r r').card:ℚ)):=by
   rw[sum_union b,mul_sum];congr 1
   · exact sum_congr rfl fun r hr=>by simp[wt,(mem_filter.mp hr).2]
   · exact sum_congr rfl fun r hr=>by simp[wt,(mem_filter.mp hr).2]
  have hdo: ∑ r∈R3,(23 / 56:ℚ)*(#E).factorial*z6 r=(23 / 56:ℚ)*(#E).factorial*a3:=by
   rw[← mul_sum]
  have hs4_l: ∑ r∈R4,(13 / 30:ℚ)*(#E).factorial*z6 r=(13 / 30:ℚ)*(#E).factorial*a4:=by
   rw[← mul_sum]
  rw[sum_sub_distrib,← mul_sum,← mul_sum] at hdn;rw[hdo] at hdm;have hdp: ∑ i∈R4,z6 i=a4:=rfl;rw[hdp] at hdn;nlinarith
 have h1_m:(23 / 112 - (9 / 56)*(13 / 60)*w)*a3+(13 / 60)*w*a4≤1 - (a3+a4+a5):=by
  have:(#E).factorial*((23 / 112 - (9 / 56)*(13 / 60)*w)*a3+(13 / 60)*w*a4)≤
   (#E).factorial*(1 - (a3+a4+a5)):=by linarith
  exact le_of_mul_le_mul_left this a
 have ha3_nn:0≤ a3:=sum_nonneg fun r _ => by dsimp[z6];positivity
 have ha4_nn:0≤ a4:=sum_nonneg fun r _ => by dsimp[z6];positivity
 have ha5_nn:0≤ a5:=sum_nonneg fun r _ => by dsimp[z6];positivity
 have hF_ub: ∑ r∈F,z5 r≤(5 / 16:ℚ)*a3+(35 / 128:ℚ)*a4+(63 / 256:ℚ)*a5:=by
  rw[← f,sum_union c,sum_union b]
  have h3: ∑ r∈R3,z5 r≤(5 / 16:ℚ)*a3:=by
   rw[mul_sum];exact sum_le_sum fun r hr=>by
    rw[z9,(hbal r (mem_filter.mp hr).1).1.symm,(mem_filter.mp hr).2]
    have:z8 3 3=5 / 16:=by unfold z8;norm_num [Nat.choose]
    rw[this]
  have h4: ∑ r∈R4,z5 r≤(35 / 128:ℚ)*a4:=by
   rw[mul_sum];exact sum_le_sum fun r hr=>by
    rw[z9,(hbal r (mem_filter.mp hr).1).1.symm,(mem_filter.mp hr).2]
    have:z8 4 4=35 / 128:=by unfold z8;norm_num [Nat.choose]
    rw[this]
  have h5: ∑ r∈R5,z5 r≤(63 / 256:ℚ)*a5:=by
   rw[mul_sum];exact sum_le_sum fun r hr=>by
    rw[z9,(hbal r (mem_filter.mp hr).1).1.symm]
    exact mul_le_mul_of_nonneg_right (zf (mem_filter.mp hr).2) (by dsimp[z6];positivity)
  linarith
 have hc3:(5 / 16:ℚ)≤(2555 / 9792:ℚ)*(1+(23 / 112 - (9 / 56)*(13 / 60)*w)):=by norm_num [w]
 have hc4:(35 / 128:ℚ)≤(2555 / 9792:ℚ)*(1+(13 / 60)*w):=by norm_num [w]
 have hc5:(63 / 256:ℚ)≤(2555 / 9792:ℚ):=by norm_num
 nlinarith

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R3_H2_R1.H1 :=
by
  intro N hN A E hEA hA hinj F hsub hcross
  refine ⟨fun d hdisp hbal => balanced_rank3_le hEA hA hinj hsub hcross hdisp hbal,
          fun M hMF hsz d hM hoth => mixed_23_bound hN hEA hA hinj hMF hsub hcross hsz hM hoth⟩
