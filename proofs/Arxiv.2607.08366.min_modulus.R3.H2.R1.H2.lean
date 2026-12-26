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
lemma ze {α:Type*} [DecidableEq α] {E:Finset α} {R:Finset (SRow α)}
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
lemma zf {α:Type*} [DecidableEq α] {E S:Finset α} {R:Finset (SRow α)}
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
lemma z10 {α:Type*} [DecidableEq α] {E:Finset α} {R:Finset (SRow α)}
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
 have ⟨hsub_f,hcr_f,_⟩:=z10 hsub hcr
 have a:∀ s∈R.image Prod.swap,Disjoint s.2 S:=fun s hs=>by
  rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact hno r hr
 have ⟨hinj_f,hsub_s,hcr_s⟩:=zf hsub_f hcr_f a;refine ⟨?_,?_,?_⟩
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
lemma diff_eq_of_inj_double {N:ℕ} {A:Finset (ZMod N)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {a b c d:ZMod N} (ha:a∈A) (hb:b∈A) (hc:c∈A) (hd:d∈A)
 (hne:a≠ b) (heq:a - b=c - d):a=c∧b=d:=by
 have e:a+d=c+b:=by linear_combination heq
 rcases z3 hA hinj ha hd hc hb e with h | ⟨rfl,_⟩
 · exact ⟨h.1,h.2.symm⟩
 · exact absurd rfl hne
lemma z14 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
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
 ze hsub hcross (by norm_num) fun r hr=>
  zc (card_pos.mpr (hne r hr).1) (card_pos.mpr (hne r hr).2)
lemma z16 {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hsz:∀ r∈F,r.1.Nonempty∧r.2.Nonempty∧3≤#r.1+#r.2)
 (hcross:z4 F) :
 ∑ r∈F,z5 r≤3 / 8:=
 ze hsub hcross (by norm_num) fun r hr=>
  zd (card_pos.mpr (hsz r hr).1)
   (card_pos.mpr (hsz r hr).2.1) (hsz r hr).2.2
lemma z17 {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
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
      z15 (fun g hg=>by rcases mem_image.mp hg with ⟨r,hr,rfl⟩;exact c r hr) ha k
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
   exact z16 hsub (fun r hr=>by
    have hp:=card_pos.mpr (hne r hr).1;have hq:=card_pos.mpr (hne r hr).2;refine ⟨(hne r hr).1,(hne r hr).2,?_⟩
    by_contra hlt;have:#r.1=1∧#r.2=1:=by omega
    exact v r hr this.1 this.2) hcross
lemma z18 {α:Type*} [DecidableEq α] {E C:Finset α}
 (hCE:C⊆E) {F R2:Finset (SRow α)} (hR2:R2⊆F)
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 (hR2_sub:∀ r∈R2,r.1⊆C∧r.2⊆C)
 (hR2_ne:∀ r∈R2,r.1.Nonempty∧r.2.Nonempty) :
 let V:=C.powerset.filter fun T=>∀ r∈R2,¬(r.1⊆T)∧(r.2∩T).Nonempty
 let res (T:Finset α):=((F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image
  (fun r=>(r.1\C,r.2\C))
 (∀ T∈V,
  (∀ s∈res T,s.1⊆E\C∧s.2⊆E\C∧Disjoint s.1 s.2)∧
  z4 (res T))∧
 ∑ r∈F,z5 r= ∑ r∈R2,z5 r+(2:ℚ)^(-(#C:ℤ))* ∑ T∈V,∑ s∈res T,z5 s:=by
 intro V res
 have c:∀ r∈F\R2,∀ T∈C.powerset,r.1∩C⊆T→ Disjoint (r.2∩C) T→ T∈V:=by
  intro r hr T j h1 h2;refine mem_filter.mpr ⟨j,fun r2 hr2=>?_⟩;have d:r≠ r2:=fun h=>(mem_sdiff.mp hr).2 (h ▸ hr2);have ⟨hc1,hc2⟩:=hcross r (mem_sdiff.mp hr).1 r2 (hR2 hr2) d;have ⟨hc1',hc2' ⟩:=hcross r2 (hR2 hr2) r (mem_sdiff.mp hr).1 d.symm
  constructor
  · intro hd
    rcases hc2 with ⟨x,hx⟩;have e:=mem_inter.mp hx;have f:x∈C:=(hR2_sub r2 hr2).1 e.1
    have:x∈r.2∩C:=mem_inter.mpr ⟨e.2,f⟩
    exact disjoint_left.mp h2 this (hd e.1)
  · rcases hc1 with ⟨x,hx⟩;have e:=mem_inter.mp hx;have f:x∈C:=(hR2_sub r2 hr2).2 e.2;exact ⟨x,mem_inter.mpr ⟨e.2,h1 (mem_inter.mpr ⟨e.1,f⟩)⟩⟩
 have g:∀ T∈V,
  (∀ s∈res T,s.1⊆E\C∧s.2⊆E\C∧Disjoint s.1 s.2)∧
  z4 (res T):=by
  intro T hTV;have j:=mem_powerset.mp (mem_filter.mp hTV).1
  constructor
  · intro s hs
    rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have k:=(mem_sdiff.mp (mem_filter.mp hr).1).1;exact ⟨Finset.sdiff_subset_sdiff (hsub r k).1 (Finset.Subset.refl _),
     Finset.sdiff_subset_sdiff (hsub r k).2.1 (Finset.Subset.refl _),
     Disjoint.mono sdiff_subset sdiff_subset (hsub r k).2.2⟩
  · intro s1 hs1 s2 hs2 d
    rcases mem_image.mp hs1 with ⟨r1,hr1,rfl⟩;rcases mem_image.mp hs2 with ⟨r2,hr2,rfl⟩
    have l:r1≠ r2:=fun h=>d (by rw[h])
    have m:=mem_filter.mp hr1;have n:=mem_filter.mp hr2;have ⟨hc1,hc2⟩:=hcross r1 (mem_sdiff.mp m.1).1 r2 (mem_sdiff.mp n.1).1 l;have o:∀ (a b:SRow α),a.1∩C⊆T→ Disjoint b.2 T→(a.1∩b.2).Nonempty→
     ((a.1\C)∩(b.2\C)).Nonempty:=by
     intro a b ha hb ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;refine ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx1,?_⟩,mem_sdiff.mpr ⟨hx2,?_⟩⟩⟩
     · intro f;exact disjoint_left.mp hb hx2 (ha (mem_inter.mpr ⟨hx1,f⟩))
     · intro f;exact disjoint_left.mp hb hx2 (ha (mem_inter.mpr ⟨hx1,f⟩))
    exact ⟨o r1 r2 m.2.1 n.2.2 hc1,o r2 r1 n.2.1 m.2.2 hc2⟩
 refine ⟨g,?_⟩;have p:∀ T∈V,
  Set.InjOn (fun r:SRow α=>(r.1\C,r.2\C))
   (((F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T):Set (SRow α)):=by
  intro T _ r1 hr1 r2 hr2 heq;have m:=mem_filter.mp hr1;have n:=mem_filter.mp hr2;have q:r1.1\C=r2.1\C:=congrArg Prod.fst heq;have h2e:r1.2\C=r2.2\C:=congrArg Prod.snd heq
  by_contra d
  have ⟨hc1,_⟩:=hcross r1 (mem_sdiff.mp m.1).1 r2 (mem_sdiff.mp n.1).1 d;rcases hc1 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;by_cases f:x∈C
  · exact disjoint_left.mp n.2.2 hx2 (m.2.1 (mem_inter.mpr ⟨hx1,f⟩))
  · have:x∈r2.1\C:=q ▸ mem_sdiff.mpr ⟨hx1,f⟩;exact disjoint_left.mp (hsub r2 (mem_sdiff.mp n.1).1).2.2 (mem_sdiff.mp this).1 hx2
 have t: ∑ T∈V,∑ s∈res T,z5 s=
  ∑ r∈F\R2,((2:ℚ)^#C*z5 r):=by
  have u:∀ T∈V,∑ s∈res T,z5 s=
   ∑ r∈(F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T,z5 (r.1\C,r.2\C):=
   fun T hTV=>sum_image (p T hTV)
  rw[sum_congr rfl u];simp_rw[sum_filter];rw[sum_comm];refine sum_congr rfl fun r hr=>?_;have k:=(mem_sdiff.mp hr).1;have v:=(hsub r k).2.2;have w:Disjoint (r.1∩C) (r.2∩C):=Disjoint.mono inter_subset_left inter_subset_left v;have y:(r.1∩C)∪(r.2∩C)⊆C:=union_subset inter_subset_right inter_subset_right
  have z:(V.filter fun T=>r.1∩C⊆T∧Disjoint r.2 T).card=2^(#C - (#(r.1∩C)+#(r.2∩C))):=by
   have hc:V.filter (fun T=>r.1∩C⊆T∧Disjoint r.2 T)=
    (C\((r.1∩C)∪(r.2∩C))).powerset.image (fun W=>(r.1∩C)∪W):=by
    ext T;simp only[mem_filter,mem_image,mem_powerset]
    constructor
    · rintro ⟨hTV,h1,h2⟩;have j:=mem_powerset.mp (mem_filter.mp hTV).1;refine ⟨T\(r.1∩C),?_,?_⟩
      · intro x hx
        have ⟨hxT,hx1⟩:=mem_sdiff.mp hx;refine mem_sdiff.mpr ⟨j hxT,fun hu=>?_⟩;rcases mem_union.mp hu with h | h
        · exact hx1 h
        · exact disjoint_left.mp h2 (mem_inter.mp h).1 hxT
      · exact Finset.union_sdiff_of_subset h1
    · rintro ⟨W,hW,rfl⟩;have hd:(r.1∩C)∪W⊆C:=union_subset inter_subset_right (hW.trans sdiff_subset);have h1:r.1∩C⊆(r.1∩C)∪W:=subset_union_left
      have h2:Disjoint r.2 ((r.1∩C)∪W):=disjoint_left.mpr fun x hx2 hxU=>by
       rcases mem_union.mp hxU with h | h
       · exact disjoint_left.mp v (mem_inter.mp h).1 hx2
       · have e:=mem_sdiff.mp (hW h);exact e.2 (Finset.mem_union_right _ (mem_inter.mpr ⟨hx2,e.1⟩))
      have h2C:Disjoint (r.2∩C) ((r.1∩C)∪W):=Disjoint.mono_left inter_subset_left h2;exact ⟨c r hr _ (mem_powerset.mpr hd) h1 h2C,h1,h2⟩
   rw[hc,card_image_of_injOn (fun W1 hW1 W2 hW2 heq=>by
    have hd1:Disjoint (r.1∩C) W1:=disjoint_left.mpr fun x hx1 hxW=>
     (mem_sdiff.mp (mem_powerset.mp hW1 hxW)).2 (Finset.mem_union_left _ hx1)
    have hd2:Disjoint (r.1∩C) W2:=disjoint_left.mpr fun x hx1 hxW=>
     (mem_sdiff.mp (mem_powerset.mp hW2 hxW)).2 (Finset.mem_union_left _ hx1)
    ext x;constructor
    · intro hx
      have:x∈(r.1∩C)∪W2:=heq ▸ Finset.mem_union_right _ hx
      exact (mem_union.mp this).resolve_left (disjoint_right.mp hd1 hx)
    · intro hx
      have:x∈(r.1∩C)∪W1:=heq.symm ▸ Finset.mem_union_right _ hx
      exact (mem_union.mp this).resolve_left (disjoint_right.mp hd2 hx)),
    Finset.card_powerset,Finset.card_sdiff_of_subset y,card_union_of_disjoint w]
  rw[← sum_filter,sum_const,nsmul_eq_mul,z,Nat.cast_pow,Nat.cast_ofNat]
  have hmr:z5 (r.1\C,r.2\C)=(2:ℚ)^(#(r.1∩C)+#(r.2∩C))*z5 r:=by
   unfold z5;dsimp only;have h1:#(r.1\C)+#(r.1∩C)=#r.1:=Finset.card_sdiff_add_card_inter r.1 C;have h2:#(r.2\C)+#(r.2∩C)=#r.2:=Finset.card_sdiff_add_card_inter r.2 C
   have hs:#r.1+#r.2=(#(r.1\C)+#(r.2\C))+(#(r.1∩C)+#(r.2∩C)):=by omega
   rw[hs,pow_add,pow_add,pow_add]
   have hp:(2:ℚ)^(#(r.1∩C)+#(r.2∩C))≠0:=by positivity
   have h1':(2:ℚ)^(#(r.1∩C)+#(r.2∩C))=(2:ℚ)^#(r.1∩C)*(2:ℚ)^#(r.2∩C):=pow_add _ _ _;rw[h1'];field_simp;exact pow_add _ _ _
  rw[hmr,← mul_assoc,← pow_add]
  have hle:#(r.1∩C)+#(r.2∩C)≤#C:=by
   rw[← card_union_of_disjoint w];exact card_le_card y
  rw[Nat.sub_add_cancel hle]
 rw[t,mul_sum];have hk: ∑ r∈F\R2,(2:ℚ)^(-(#C:ℤ))*
  ((2:ℚ)^#C*z5 r)= ∑ r∈F\R2,z5 r:=by
  refine sum_congr rfl fun r _ => ?_;rw[← mul_assoc,zpow_neg,zpow_natCast]
  have hp:(2:ℚ)^#C≠0:=by positivity
  field_simp
 rw[hk,← Finset.sum_sdiff hR2];ring
lemma z19 {α:Type*} {r:SRow α} (h1:#r.1=2) (h2:#r.2=2) :
 z5 r=1 / 16:=by
 unfold z5;rw[h1,h2];norm_num
lemma z1a {α:Type*} {r:SRow α} (h1:#r.1=1) (h2:#r.2=1) :
 z5 r=1 / 4:=by
 unfold z5;rw[h1,h2];norm_num
lemma rowMass_21 {α:Type*} {r:SRow α} (h1:#r.1=2) (h2:#r.2=1) :
 z5 r=1 / 8:=by
 unfold z5;rw[h1,h2];norm_num
lemma rowMass_12 {α:Type*} {r:SRow α} (h1:#r.1=1) (h2:#r.2=2) :
 z5 r=1 / 8:=by
 unfold z5;rw[h1,h2];norm_num
lemma z1b {α:Type*} [DecidableEq α] {F:Finset (SRow α)}
 (hcross:z4 F) {r0:SRow α} (hr0:r0∈F) (he:r0.1=∅∨r0.2=∅) :
 F={r0}:=by
 ext r;constructor
 · intro hr;by_contra hne
   rw[mem_singleton] at hne;have ⟨hc1,hc2⟩:=hcross r0 hr0 r hr (Ne.symm hne);rcases he with h | h
   · rw[h,Finset.empty_inter] at hc1;exact Finset.not_nonempty_empty hc1
   · rw[h,Finset.inter_empty] at hc2;exact Finset.not_nonempty_empty hc2
 · intro hr;rw[mem_singleton.mp hr];exact hr0
lemma z1c {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 (hne:∀ r∈F,r.1.Nonempty∨r.2.Nonempty)
 (hgt:3 / 8< ∑ r∈F,z5 r) :
 (∃ r∈F,(r.1=∅∧#r.2=1)∨(#r.1=1∧r.2=∅))∨
 (∃ r1∈F,∃ r2∈F,#r1.1=1∧#r1.2=1∧#r2.1=1∧#r2.2=1∧r1.1=r2.2∧r1.2=r2.1):=by
 by_contra hnone;push Not at hnone
 rcases hnone with ⟨hnsing,hno_opp⟩;by_cases j:∃ r0∈F,r0.1=∅∨r0.2=∅
 · rcases j with ⟨r0,hr0,he⟩;have a:=z1b hcross hr0 he;rw[a,sum_singleton] at hgt
   have b:2≤#r0.1+#r0.2:=by
    rcases he with h1 | h2
    · have c:r0.2.Nonempty:=(hne r0 hr0).resolve_left (by simp[h1])
      have hc:#r0.2≠1:=fun h=>(hnsing r0 hr0).1 h1 h;have hp:1≤#r0.2:=card_pos.mpr c;rw[h1,card_empty];omega
    · have d:r0.1.Nonempty:=(hne r0 hr0).resolve_right (by simp[h2])
      by_cases h1:#r0.1=1
      · have:=(hnsing r0 hr0).2 h1;rw[h2] at this;exact absurd this (Finset.not_nonempty_empty)
      · have hp:1≤#r0.1:=card_pos.mpr d;rw[h2,card_empty];omega
   have e:z5 r0≤1 / 4:=by
    unfold z5
    have f:(2:ℚ)^2≤(2:ℚ)^(#r0.1+#r0.2):=by
     exact_mod_cast Nat.pow_le_pow_right (by norm_num) b
    have:=one_div_le_one_div_of_le (by positivity:(0:ℚ)<(2:ℚ)^2) f
    norm_num [pow_succ] at this ⊢;exact this
   linarith
 · push Not at j
   have g:∀ r∈F,r.1.Nonempty∧r.2.Nonempty:=fun r hr=>
    ⟨Finset.nonempty_iff_ne_empty.mpr (by intro h;have:=(j r hr).1;rw[h] at this;exact Finset.not_nonempty_empty this),
     Finset.nonempty_iff_ne_empty.mpr (by intro h;have:=(j r hr).2;rw[h] at this;exact Finset.not_nonempty_empty this)⟩
   have e:=z17 hsub g hcross (fun r1 h1 r2 h2 p1 q1 p2 q2 e1 e2=>
    hno_opp r1 h1 r2 h2 p1 q1 p2 q2 e1 e2)
   linarith
lemma z1d {N:ℕ} (S C:Finset (ZMod N)) :
 ∑ x∈S\C,x+ ∑ x∈S∩C,x= ∑ x∈S,x:=by
 have hd:Disjoint (S\C) (S∩C):=disjoint_left.mpr fun _ h1 h2=>
  (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
 rw[← sum_union hd,Finset.sdiff_union_inter]
lemma z1e {α:Type*} {r:SRow α} {k:ℕ} (hk:k≤#r.1+#r.2) :
 z5 r≤1 / (2:ℚ)^k:=by
 unfold z5
 have a:(2:ℚ)^k≤(2:ℚ)^(#r.1+#r.2):=by
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
 exact one_div_le_one_div_of_le (by positivity:(0:ℚ)<(2:ℚ)^k) a
lemma z1f {α:Type*} [DecidableEq α] {E':Finset α} {G:Finset (SRow α)}
 {y:α}
 (hsub:∀ s∈G,s.1⊆E' ∧s.2⊆E' ∧Disjoint s.1 s.2)
 (hcross:z4 G)
 (hAll:∀ s∈G,y∈s.1)
 (hno_sing:∀ s∈G,¬(s.1={y}∧s.2=∅)) :
 ∑ s∈G,z5 s≤1 / 4:=by
 have a:∀ s∈G,Disjoint s.2 {y}:=fun s hs=>
  Finset.disjoint_singleton_right.mpr (disjoint_left.mp (hsub s hs).2.2 (hAll s hs))
 have b:∀ s∈G,¬(s.1={y}∧s.2=∅)→2≤#s.1+#s.2:=fun s hs hns=>by
  have hp:1≤#s.1:=card_pos.mpr ⟨y,hAll s hs⟩
  by_contra hlt2
  have h1:#s.1=1:=by omega
  have h2:#s.2=0:=by omega
  rcases card_eq_one.mp h1 with ⟨z,hz⟩
  have c:z=y:=(mem_singleton.mp (by rw[← hz];exact hAll s hs)).symm
  exact hns ⟨hz.trans (by rw[c]),card_eq_zero.mp h2⟩
 by_cases j:∃ s0∈G,s0.1={y}∨s0.2=∅
 · rcases j with ⟨s0,hs0,hcase⟩
   have d:G={s0}:=by
    rcases hcase with hs01 | hs02
    · have e:=zf (E:=E') (S:={y}) (R:=G) hsub hcross a;have f:=Finset.mem_image_of_mem (fun s:SRow α=>(s.1\{y},s.2)) hs0
      have g:=z1b e.2.2 f (Or.inl (by rw[hs01,Finset.sdiff_self]))
      ext s;constructor
      · intro hs
        have hm:=Finset.mem_image_of_mem (fun s:SRow α=>(s.1\{y},s.2)) hs;rw[g,mem_singleton] at hm;have e1:s.1\{y}=s0.1\{y}:=(Prod.mk.inj hm).1;have e2:s.2=s0.2:=(Prod.mk.inj hm).2;rw[mem_singleton];refine Prod.ext ?_ e2;ext x;by_cases hx:x=y
        · rw[hx];exact ⟨fun _ => hAll s0 hs0,fun _ => hAll s hs⟩
        · have:=congrArg (x∈·) e1;simp[hx] at this;exact this
      · intro hs;rw[mem_singleton.mp hs];exact hs0
    · exact z1b hcross hs0 (Or.inr hs02)
   rw[d,sum_singleton]
   exact (z1e (b s0 hs0 (hno_sing s0 hs0))).trans (by norm_num)
 · push Not at j;have e:=zf (E:=E') (S:={y}) (R:=G) hsub hcross a
   have h:∀ t∈G.image (fun s=>(s.1\{y},s.2)),t.1.Nonempty∧t.2.Nonempty:=by
    intro t ht;rcases mem_image.mp ht with ⟨s,hs,rfl⟩;refine ⟨?_,(j s hs).2⟩
    by_contra he';rw[Finset.not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at he'
    exact (j s hs).1 (Finset.Subset.antisymm he' (singleton_subset_iff.mpr (hAll s hs)))
   have hle:=z15 e.2.1 h e.2.2
   have hm: ∑ s∈G,z5 s=(1 / 2:ℚ)* ∑ t∈G.image (fun s=>(s.1\{y},s.2)),z5 t:=by
    rw[mul_sum,sum_image e.1];refine sum_congr rfl fun s hs=>?_;unfold z5;dsimp only
    have hc:#(s.1\{y})+1=#s.1:=by
     have:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hAll s hs))
     rw[card_singleton] at this;omega
    rw[show #s.1+#s.2=(#(s.1\{y})+#s.2)+1 by omega,pow_succ];ring
   linarith
lemma z20 {α:Type*} [DecidableEq α] {E':Finset α} {G:Finset (SRow α)}
 {y:α}
 (hsub:∀ s∈G,s.1⊆E' ∧s.2⊆E' ∧Disjoint s.1 s.2)
 (hcross:z4 G)
 (hAll:∀ s∈G,y∈s.2)
 (hno_sing:∀ s∈G,¬(s.1=∅∧s.2={y})) :
 ∑ s∈G,z5 s≤1 / 4:=by
 have a:=z10 hsub hcross;have hle:=z1f (y:=y) a.1 a.2.1
  (fun s hs=>by rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact hAll r hr)
  (fun s hs ⟨h1,h2⟩=>by rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact hno_sing r hr ⟨h2,h1⟩)
 linarith [a.2.2]
lemma z21 {N:ℕ} {A E C:Finset (ZMod N)} (hEA:E⊆A) (_hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) (hCE:C⊆E) (hC5:#C=5)
 {F R2:Finset (SRow (ZMod N))} (_hR2:R2⊆F)
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧3≤#r.1)
 {T T':Finset (ZMod N)} (hTC:T⊆C) (hT'C:T' ⊆C)
 (hadj:∃ v∈C,(v∉T∧T' =insert v T)∨(v∈T∧T' =T.erase v)) :
 let comp (U:Finset (ZMod N)):=(F\R2).filter fun r=>r.1∩C⊆U∧Disjoint r.2 U
 let res (U:Finset (ZMod N)):=(comp U).image fun r=>(r.1\C,r.2\C)
 (∀ s∈res T,s.1⊆E\C∧s.2⊆E\C∧Disjoint s.1 s.2)→
 z4 (res T)→
 (∀ s∈res T',s.1⊆E\C∧s.2⊆E\C∧Disjoint s.1 s.2)→
 z4 (res T')→
 ∑ s∈res T,z5 s+ ∑ s∈res T',z5 s≤3 / 4:=by
 intro comp res hsubT hcrT hsubT' hcrT'
 have c:∀ U,∀ s∈res U,s.1.Nonempty∨s.2.Nonempty:=fun U s hs=>by
  rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have d:=(mem_sdiff.mp (mem_filter.mp hr).1).1;have ⟨heq,h3⟩:=hbal r d
  have e:#(r.1\C)+#(r.2\C)+#(r.1∩C)+#(r.2∩C)=#r.1+#r.2:=by
   have:=Finset.card_sdiff_add_card_inter r.1 C;have:=Finset.card_sdiff_add_card_inter r.2 C;omega
  have hC_le:#(r.1∩C)+#(r.2∩C)≤5:=by
   have hd:Disjoint (r.1∩C) (r.2∩C):=Disjoint.mono inter_subset_left inter_subset_left (hsub r d).2.2;rw[← card_union_of_disjoint hd];exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hC5.le
  by_contra hcq;push Not at hcq;dsimp only at hcq
  have:#(r.1\C)=0∧#(r.2\C)=0:=⟨by rw[hcq.1,card_empty],by rw[hcq.2,card_empty]⟩
  omega
 have g:∀ U,(∀ s∈res U,s.1⊆E\C∧s.2⊆E\C∧Disjoint s.1 s.2)→
  z4 (res U)→ ∑ s∈res U,z5 s≤1 / 2:=by
  intro U hsu hcru;by_cases hcq:∃ s0∈res U,s0.1=∅∨s0.2=∅
  · rcases hcq with ⟨s0,hs0,he⟩;rw[z1b hcru hs0 he,sum_singleton]
    have h1:1≤#s0.1+#s0.2:=by
     rcases c U s0 hs0 with h | h <;> have:=card_pos.mpr h <;> omega
    exact (z1e h1).trans (by norm_num)
  · push Not at hcq;exact z15 hsu hcq hcru
 have j:∀ (U W:Finset (ZMod N)),U⊆C→ W⊆C→
  (∃ v∈C,(v∉U∧W=insert v U)∨(v∈U∧W=U.erase v))→
  (∀ s∈res U,s.1⊆E\C∧s.2⊆E\C∧Disjoint s.1 s.2)→ z4 (res U)→
  (∀ s∈res W,s.1⊆E\C∧s.2⊆E\C∧Disjoint s.1 s.2)→ z4 (res W)→
  3 / 8< ∑ s∈res U,z5 s→ ∑ s∈res W,z5 s≤1 / 4:=by
  intro U W hUC hWC ⟨v,hvC,hvcase⟩ hsu hcru hsw hcrw hgt;have k:=z1c hsu hcru (c U) hgt;have l:∀ r∈comp U,∀ r' ∈comp W,r≠ r' →
   (∀ x∈r.1∩r'.2,x∈C→ x=v)∧(∀ x∈r'.1∩r.2,x∈C→ x=v):=by
   intro r hr r' hr' _;have hf:=mem_filter.mp hr;have m:=mem_filter.mp hr';rcases hvcase with ⟨_,hv⟩ | ⟨_,hv⟩
   · constructor
     · intro x hx hxC;exact absurd (hv ▸ Finset.mem_insert_of_mem (hf.2.1 (mem_inter.mpr ⟨(mem_inter.mp hx).1,hxC⟩)))
        (disjoint_left.mp m.2.2 (mem_inter.mp hx).2)
     · intro x hx hxC
       rcases mem_insert.mp (hv ▸ m.2.1 (mem_inter.mpr ⟨(mem_inter.mp hx).1,hxC⟩)) with rfl | hxU
       · rfl
       · exact absurd hxU (disjoint_left.mp hf.2.2 (mem_inter.mp hx).2)
   · constructor
     · intro x hx hxC
       by_contra hxv
       exact absurd (hv ▸ mem_erase.mpr ⟨hxv,hf.2.1 (mem_inter.mpr ⟨(mem_inter.mp hx).1,hxC⟩)⟩)
        (disjoint_left.mp m.2.2 (mem_inter.mp hx).2)
     · intro x hx hxC;exact absurd (Finset.mem_of_mem_erase (hv ▸ m.2.1 (mem_inter.mpr ⟨(mem_inter.mp hx).1,hxC⟩)))
        (disjoint_left.mp hf.2.2 (mem_inter.mp hx).2)
  have n:∀ r∈comp U,∀ r' ∈comp W,r≠ r' →
   ((r.1\C)∩(r'.2\C)).Nonempty∨(v∈r.1∩r'.2):=by
   intro r hr r' hr' hne;rcases (hcross r (mem_sdiff.mp (mem_filter.mp hr).1).1
    r' (mem_sdiff.mp (mem_filter.mp hr').1).1 hne).1 with ⟨x,hx⟩
   by_cases hxC:x∈C
   · exact Or.inr ((l r hr r' hr' hne).1 x hx hxC ▸ hx)
   · exact Or.inl ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).1,hxC⟩,mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hxC⟩⟩⟩
  have o:∀ r∈comp U,∀ r' ∈comp W,r≠ r' →
   ((r'.1\C)∩(r.2\C)).Nonempty∨(v∈r'.1∩r.2):=by
   intro r hr r' hr' hne;rcases (hcross r (mem_sdiff.mp (mem_filter.mp hr).1).1
    r' (mem_sdiff.mp (mem_filter.mp hr').1).1 hne).2 with ⟨x,hx⟩
   by_cases hxC:x∈C
   · exact Or.inr ((l r hr r' hr' hne).2 x hx hxC ▸ hx)
   · exact Or.inl ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).1,hxC⟩,mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hxC⟩⟩⟩
  have p:∀ r∈F,#(r.1\C)+#(r.2\C)≤2→
   #r.1=3∧#r.2=3∧#(r.1∩C)+#(r.2∩C)=6 - (#(r.1\C)+#(r.2\C)):=by
   intro r d hle
   have e:#(r.1\C)+#(r.2\C)+#(r.1∩C)+#(r.2∩C)=#r.1+#r.2:=by
    have:=Finset.card_sdiff_add_card_inter r.1 C;have:=Finset.card_sdiff_add_card_inter r.2 C;omega
   have h5:#(r.1∩C)+#(r.2∩C)≤5:=by
    have hd:Disjoint (r.1∩C) (r.2∩C):=Disjoint.mono inter_subset_left inter_subset_left (hsub r d).2.2;rw[← card_union_of_disjoint hd];exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hC5.le
   have:=(hbal r d).1;have:=(hbal r d).2;omega
  have q:∀ r∈F,#(r.1\C)+#(r.2\C)=1→ C⊆r.1∪r.2:=by
   intro r d h1
   have hfc:=p r d (by omega)
   have hd:Disjoint (r.1∩C) (r.2∩C):=Disjoint.mono inter_subset_left inter_subset_left (hsub r d).2.2;have hu:(r.1∪r.2)∩C=(r.1∩C)∪(r.2∩C):=Finset.union_inter_distrib_right _ _ _;exact Subset.trans (eq_of_subset_of_card_le inter_subset_right
    (by rw[hC5,hu,card_union_of_disjoint hd];omega)).symm.le inter_subset_left
  have t:∀ r1∈F,∀ r2∈F,r1.1∩C=r2.1∩C→ r1.2∩C=r2.2∩C→
   ∀ a b:ZMod N,r1.1\C={a}→ r1.2\C={b}→ r2.1\C={b}→ r2.2\C={a}→ False:=by
   intro r1 hr1 r2 hr2 h1C h2C a b h1p h1q h2p h2q
   have u: ∑ x∈r1.1,x= ∑ x∈r1.1∩C,x+a:=by
    rw[← z1d r1.1 C,h1p,sum_singleton,add_comm]
   have ha: ∑ x∈r1.2,x= ∑ x∈r1.2∩C,x+b:=by
    rw[← z1d r1.2 C,h1q,sum_singleton,add_comm]
   have hb: ∑ x∈r2.1,x= ∑ x∈r2.1∩C,x+b:=by
    rw[← z1d r2.1 C,h2p,sum_singleton,add_comm]
   have hg: ∑ x∈r2.2,x= ∑ x∈r2.2∩C,x+a:=by
    rw[← z1d r2.2 C,h2q,sum_singleton,add_comm]
   rw[h1C] at u;rw[h2C] at ha
   have hh:2*a=2*b:=by linear_combination hdisp r1 hr1 - hdisp r2 hr2 - u+ha+hb - hg
   have hi:a∈r1.1:=(mem_sdiff.mp (h1p ▸ Finset.mem_singleton_self a)).1;have hj:b∈r1.2:=(mem_sdiff.mp (h1q ▸ Finset.mem_singleton_self b)).1;have hk:a=b:=hinj (hEA ((hsub r1 hr1).1 hi)) (hEA ((hsub r1 hr1).2.1 hj)) hh;exact disjoint_left.mp (hsub r1 hr1).2.2 hi (hk ▸ hj)
  have hl:∀ r0∈comp U,∀ r' ∈comp W,r0.1\C=∅→∀ y:ZMod N,r0.2\C={y}→
   v∈r0.1→ r'.1\C={y}→ r'.2\C=∅→ False:=by
   intro r0 hr0 r' hr' he1 y hy hv1 hp' hq';have hm:=(mem_sdiff.mp (mem_filter.mp hr0).1).1;have ho:=(mem_sdiff.mp (mem_filter.mp hr').1).1;have ht:v∈U:=(mem_filter.mp hr0).2.1 (mem_inter.mpr ⟨hv1,hvC⟩)
   have hv:W=U.erase v:=by
    rcases hvcase with ⟨hn,_⟩ | ⟨_,hw⟩
    · exact absurd ht hn
    · exact hw
   have hC0:=q r0 hm (by rw[he1,hy];simp)
   have hC':=q r' ho (by rw[hp',hq'];simp)
   have hye:y∈r0.2\C:=hy ▸ Finset.mem_singleton_self y
   have hae: ∑ x∈r0.1,x= ∑ x∈U,x:=by
    congr 1;ext x;constructor
    · intro hx;exact (mem_filter.mp hr0).2.1 (mem_inter.mpr ⟨hx,by
       by_contra hn;have:=mem_sdiff.mpr ⟨hx,hn⟩;rw[he1] at this;exact notMem_empty _ this⟩)
    · intro hx;rcases mem_union.mp (hC0 (hUC hx)) with h1 | h2
      · exact h1
      · exact absurd hx (disjoint_left.mp (mem_filter.mp hr0).2.2 h2)
   have haf: ∑ x∈r0.2,x= ∑ x∈C\U,x+y:=by
    rw[← z1d r0.2 C,hy,sum_singleton,add_comm];congr 2;ext x;simp only[mem_inter,mem_sdiff];constructor
    · rintro ⟨hx2,hxC⟩;exact ⟨hxC,disjoint_left.mp (mem_filter.mp hr0).2.2 hx2⟩
    · rintro ⟨hxC,hnU⟩;rcases mem_union.mp (hC0 hxC) with h1 | h2
      · exact absurd ((mem_filter.mp hr0).2.1 (mem_inter.mpr ⟨h1,hxC⟩)) hnU
      · exact ⟨h2,hxC⟩
   have hag: ∑ x∈r'.1,x= ∑ x∈U.erase v,x+y:=by
    rw[← z1d r'.1 C,hp',sum_singleton,add_comm];congr 2;ext x;simp only[mem_inter];constructor
    · rintro ⟨hx1,hxC⟩;exact hv ▸ (mem_filter.mp hr').2.1 (mem_inter.mpr ⟨hx1,hxC⟩)
    · intro hxW;rcases mem_union.mp (hC' (hWC (hv.symm ▸ hxW))) with h1 | h2
      · exact ⟨h1,hWC (hv.symm ▸ hxW)⟩
      · exact absurd (hv.symm ▸ hxW) (disjoint_left.mp (mem_filter.mp hr').2.2 h2)
   have hah: ∑ x∈r'.2,x= ∑ x∈C\U,x+v:=by
    have hai:C\W=insert v (C\U):=by
     ext x;simp only[hv,mem_sdiff,mem_insert,mem_erase]
     exact ⟨fun ⟨hC,h⟩=>by by_cases hxv:x=v;exact Or.inl hxv;exact Or.inr ⟨hC,fun hU=>h ⟨hxv,hU⟩⟩,
      fun h=>h.elim (fun hxv=>⟨hxv ▸ hvC,fun hc=>hc.1 hxv⟩) (fun ⟨hC,hnU⟩=>⟨hC,fun hc=>hnU hc.2⟩)⟩
    have hvn:v∉C\U:=fun h=>(mem_sdiff.mp h).2 ht;have hak:=sum_insert hvn (f:=id);change ∑ x∈insert v (C\U),x=v+ ∑ x∈C\U,x at hak;rw[add_comm,← hak,← hai];congr 1;ext x;constructor
    · intro hx;exact mem_sdiff.mpr ⟨by by_contra hn;have:=mem_sdiff.mpr ⟨hx,hn⟩;rw[hq'] at this;exact notMem_empty _ this,
       disjoint_left.mp (mem_filter.mp hr').2.2 hx⟩
    · intro hx;rcases mem_union.mp (hC' (mem_sdiff.mp hx).1) with h1 | h2
      · exact absurd ((mem_filter.mp hr').2.1 (mem_inter.mpr ⟨h1,(mem_sdiff.mp hx).1⟩)) (mem_sdiff.mp hx).2
      · exact h2
   have hh:2*y=2*v:=by
    have heU:=Finset.sum_erase_eq_sub ht (f:=id);change ∑ x∈U.erase v,x= ∑ x∈U,x - v at heU
    linear_combination hdisp r' ho - hdisp r0 hm - hag +hah +hae - haf - heU
   have hyv:y=v:=hinj (hEA ((hsub r0 hm).2.1 (mem_sdiff.mp hye).1)) (hEA (hCE hvC)) hh;exact (mem_sdiff.mp hye).2 (hyv ▸ hvC)
  have han:∀ r0∈comp U,v∈r0.1∪r0.2→ r0∉comp W:=fun r0 hr0 hvr0 hr0W=>by
   rcases hvcase with ⟨ht,hv⟩ | ⟨ht,hv⟩
   · rcases mem_union.mp hvr0 with h1 | h2
     · exact ht ((mem_filter.mp hr0).2.1 (mem_inter.mpr ⟨h1,hvC⟩))
     · exact disjoint_left.mp (mem_filter.mp hr0W).2.2 h2 (hv ▸ Finset.mem_insert_self v U)
   · rcases mem_union.mp hvr0 with h1 | h2
     · exact (mem_erase.mp (hv ▸ (mem_filter.mp hr0W).2.1 (mem_inter.mpr ⟨h1,hvC⟩))).1 rfl
     · exact disjoint_left.mp (mem_filter.mp hr0).2.2 h2 ht
  rcases k with ⟨s0,hs0,hsing⟩ | ⟨s1,hs1,s2,hs2,h11,h12,h21,h22,hop1,hop2⟩
  · rcases mem_image.mp hs0 with ⟨r0,hr0,hs0eq⟩;have hm:=(mem_sdiff.mp (mem_filter.mp hr0).1).1
    have hC0:=q r0 hm (by
     have e1:s0.1=r0.1\C:=congrArg Prod.fst hs0eq.symm;have e2:s0.2=r0.2\C:=congrArg Prod.snd hs0eq.symm;rcases hsing with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw[← e1,← e2,h1,h2] <;> simp)
    have hao:=han r0 hr0 (hC0 hvC);rcases hsing with ⟨he1,hq1⟩ | ⟨hp1,he2⟩
    · have har:r0.1\C=∅:=(congrArg Prod.fst hs0eq).trans he1
      have hq1':#(r0.2\C)=1:=by
       have:r0.2\C=s0.2:=congrArg Prod.snd hs0eq
       rw[this,hq1]
      rcases card_eq_one.mp hq1' with ⟨y,hy⟩;rcases mem_union.mp (hC0 hvC) with hv1 | hv2
      · refine z1f (y:=y) hsw hcrw ?_ ?_
        · intro s hs;rcases mem_image.mp hs with ⟨r',hr',rfl⟩
          rcases o r0 hr0 r' hr' (fun h=>hao (h ▸ hr')) with ⟨w,hw⟩ | hv_in
          · have:w∈r0.2\C:=(mem_inter.mp hw).2;rw[hy,mem_singleton] at this;exact this ▸ (mem_inter.mp hw).1
          · exact absurd (mem_inter.mp hv_in).2 (disjoint_left.mp (hsub r0 hm).2.2 hv1)
        · intro s hs ⟨hs1e,hs2e⟩;rcases mem_image.mp hs with ⟨r',hr',hs_eq⟩;exact hl r0 hr0 r' hr' har y hy hv1 ((congrArg Prod.fst hs_eq).trans hs1e) ((congrArg Prod.snd hs_eq).trans hs2e)
      ·
       have ht:v∉U:=disjoint_left.mp (mem_filter.mp hr0).2.2 hv2
       have hv:W=insert v U:=by rcases hvcase with ⟨_,hw⟩ | ⟨hu,_⟩;exact hw;exact absurd hu ht
       have hat:res W=∅:=Finset.eq_empty_of_forall_notMem fun s hs=>by
        rcases mem_image.mp hs with ⟨r',hr',_⟩;rcases n r0 hr0 r' hr' (fun h=>hao (h ▸ hr')) with ⟨w,hw⟩ | hv_in
        · rw[har,Finset.empty_inter] at hw;exact notMem_empty _ hw
        · exact disjoint_left.mp (mem_filter.mp hr').2.2 (mem_inter.mp hv_in).2 (hv ▸ Finset.mem_insert_self v U)
       rw[hat,sum_empty];norm_num
    ·
     have hau:r0.2\C=∅:=(congrArg Prod.snd hs0eq).trans he2
     have hp1':#(r0.1\C)=1:=by
      have:r0.1\C=s0.1:=congrArg Prod.fst hs0eq
      rw[this,hp1]
     rcases card_eq_one.mp hp1' with ⟨y,hy⟩;rcases mem_union.mp (hC0 hvC) with hv1 | hv2
     · have ht:v∈U:=(mem_filter.mp hr0).2.1 (mem_inter.mpr ⟨hv1,hvC⟩)
       have hv:W=U.erase v:=by rcases hvcase with ⟨hn,_⟩ | ⟨_,hw⟩;exact absurd ht hn;exact hw
       have hat:res W=∅:=Finset.eq_empty_of_forall_notMem fun s hs=>by
        rcases mem_image.mp hs with ⟨r',hr',_⟩;rcases o r0 hr0 r' hr' (fun h=>hao (h ▸ hr')) with ⟨w,hw⟩ | hv_in
        · rw[hau,Finset.inter_empty] at hw;exact notMem_empty _ hw
        · exact (mem_erase.mp (hv ▸ (mem_filter.mp hr').2.1 (mem_inter.mpr ⟨(mem_inter.mp hv_in).1,hvC⟩))).1 rfl
       rw[hat,sum_empty];norm_num
     · refine z20 (y:=y) hsw hcrw ?_ ?_
       · intro s hs;rcases mem_image.mp hs with ⟨r',hr',rfl⟩
         rcases n r0 hr0 r' hr' (fun h=>hao (h ▸ hr')) with ⟨w,hw⟩ | hv_in
         · have:w∈r0.1\C:=(mem_inter.mp hw).1;rw[hy,mem_singleton] at this;exact this ▸ (mem_inter.mp hw).2
         · exact absurd (mem_inter.mp hv_in).1 (disjoint_right.mp (hsub r0 hm).2.2 hv2)
       · intro s hs ⟨hs1e,hs2e⟩;rcases mem_image.mp hs with ⟨r',hr',hs_eq⟩;have ho:=(mem_sdiff.mp (mem_filter.mp hr').1).1;have hp':r'.1\C=∅:=(congrArg Prod.fst hs_eq).trans hs1e;have hq':r'.2\C={y}:=(congrArg Prod.snd hs_eq).trans hs2e
         have hC':=q r' ho (by rw[hp',hq'];simp)
         have ht:v∉U:=disjoint_left.mp (mem_filter.mp hr0).2.2 hv2
         have hv:W=insert v U:=by
          rcases hvcase with ⟨_,hw⟩ | ⟨hu,_⟩
          · exact hw
          · exact absurd hu ht
         have hye:y∈r0.1\C:=hy ▸ Finset.mem_singleton_self y
         have haf: ∑ x∈r0.2,x= ∑ x∈C\U,x:=by
          congr 1;ext x;constructor
          · intro hx;exact mem_sdiff.mpr ⟨by by_contra hn;have:=mem_sdiff.mpr ⟨hx,hn⟩;rw[hau] at this;exact notMem_empty _ this,
             disjoint_left.mp (mem_filter.mp hr0).2.2 hx⟩
          · intro hx;rcases mem_union.mp (hC0 (mem_sdiff.mp hx).1) with h1 | h2
            · exact absurd ((mem_filter.mp hr0).2.1 (mem_inter.mpr ⟨h1,(mem_sdiff.mp hx).1⟩)) (mem_sdiff.mp hx).2
            · exact h2
         have hae: ∑ x∈r0.1,x= ∑ x∈U,x+y:=by
          rw[← z1d r0.1 C,hy,sum_singleton,add_comm];congr 2;ext x;simp only[mem_inter];constructor
          · rintro ⟨hx1,hxC⟩;exact (mem_filter.mp hr0).2.1 (mem_inter.mpr ⟨hx1,hxC⟩)
          · intro hxU;rcases mem_union.mp (hC0 (hUC hxU)) with h1 | h2
            · exact ⟨h1,hUC hxU⟩
            · exact absurd hxU (disjoint_left.mp (mem_filter.mp hr0).2.2 h2)
         have hag: ∑ x∈r'.1,x= ∑ x∈U,x+v:=by
          have hak:=sum_insert ht (f:=id);change ∑ x∈insert v U,x=v+ ∑ x∈U,x at hak;rw[add_comm,← hak,← hv];congr 1;ext x;constructor
          · intro hx;exact (mem_filter.mp hr').2.1 (mem_inter.mpr ⟨hx,by
             by_contra hn;have:=mem_sdiff.mpr ⟨hx,hn⟩;rw[hp'] at this;exact notMem_empty _ this⟩)
          · intro hxW;rcases mem_union.mp (hC' (hWC hxW)) with h1 | h2
            · exact h1
            · exact absurd hxW (disjoint_left.mp (mem_filter.mp hr').2.2 h2)
         have hah: ∑ x∈r'.2,x= ∑ x∈(C\U).erase v,x+y:=by
          have hq'':r'.2\C={y}:=hq';rw[← z1d r'.2 C,hq'',sum_singleton,add_comm];congr 2;ext x;simp only[mem_inter,mem_erase,mem_sdiff];constructor
          · rintro ⟨hx2,hxC⟩;have hnW:=disjoint_left.mp (mem_filter.mp hr').2.2 hx2;rw[hv,mem_insert,not_or] at hnW;exact ⟨hnW.1,hxC,hnW.2⟩
          · rintro ⟨hxv,hxC,hnU⟩
            rcases mem_union.mp (hC' hxC) with h1 | h2
            · have hxW:=(mem_filter.mp hr').2.1 (mem_inter.mpr ⟨h1,hxC⟩);rw[hv,mem_insert] at hxW;exact absurd (hxW.resolve_left hxv) hnU
            · exact ⟨h2,hxC⟩
         have hvCU:v∈C\U:=mem_sdiff.mpr ⟨hvC,ht⟩;have hbc:=Finset.sum_erase_eq_sub hvCU (f:=id);change ∑ x∈(C\U).erase v,x= ∑ x∈C\U,x - v at hbc
         have hh:2*y=2*v:=by
          linear_combination hdisp r0 hm - hdisp r' ho - hae+haf+hag - hah - hbc
         have hyv:y=v:=hinj (hEA ((hsub r0 hm).1 (mem_sdiff.mp hye).1)) (hEA (hCE hvC)) hh;exact (mem_sdiff.mp hye).2 (hyv ▸ hvC)
  ·
   rcases card_eq_one.mp h11 with ⟨x,hx⟩;rcases card_eq_one.mp h12 with ⟨y,hy⟩;have h2p:s2.1={y}:=hop2.symm.trans hy;have h2q:s2.2={x}:=hop1.symm.trans hx;rcases mem_image.mp hs1 with ⟨r1,hr1,hs1eq⟩;rcases mem_image.mp hs2 with ⟨r2,hr2,hs2eq⟩;have hbf:=(mem_sdiff.mp (mem_filter.mp hr1).1).1;have hbg:=(mem_sdiff.mp (mem_filter.mp hr2).1).1;have hbh:r1.1\C={x}:=(congrArg Prod.fst hs1eq).trans hx;have hbi:r1.2\C={y}:=(congrArg Prod.snd hs1eq).trans hy;have hbj:r2.1\C={y}:=(congrArg Prod.fst hs2eq).trans h2p;have hbk:r2.2\C={x}:=(congrArg Prod.snd hs2eq).trans h2q
   have hxy:x≠ y:=fun h=>by
    have h1m:x∈r1.1\C:=hbh ▸ Finset.mem_singleton_self x;have h2m:y∈r1.2\C:=hbi ▸ Finset.mem_singleton_self y;exact disjoint_left.mp (hsub r1 hbf).2.2 (mem_sdiff.mp h1m).1 (h ▸ (mem_sdiff.mp h2m).1)
   have hbo:=p r1 hbf (by rw[hbh,hbi];simp)
   have hbr:=p r2 hbg (by rw[hbj,hbk];simp)
   have hbs:(r1.1∪r1.2)∩C≠(r2.1∪r2.2)∩C:=fun heq=>by
    have h1C:r1.1∩C=r2.1∩C:=by
     ext z;constructor
     · intro hz;have hzm:z∈(r2.1∪r2.2)∩C:=heq ▸ mem_inter.mpr ⟨Finset.mem_union_left _ (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
       rcases mem_union.mp (mem_inter.mp hzm).1 with h1 | h2
       · exact mem_inter.mpr ⟨h1,(mem_inter.mp hz).2⟩
       · exact absurd ((mem_filter.mp hr1).2.1 hz) (disjoint_left.mp (mem_filter.mp hr2).2.2 h2)
     · intro hz;have hzm:z∈(r1.1∪r1.2)∩C:=heq.symm ▸ mem_inter.mpr ⟨Finset.mem_union_left _ (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
       rcases mem_union.mp (mem_inter.mp hzm).1 with h1 | h2
       · exact mem_inter.mpr ⟨h1,(mem_inter.mp hz).2⟩
       · exact absurd ((mem_filter.mp hr2).2.1 hz) (disjoint_left.mp (mem_filter.mp hr1).2.2 h2)
    have h2C:r1.2∩C=r2.2∩C:=by
     ext z;constructor
     · intro hz;have hzm:z∈(r2.1∪r2.2)∩C:=heq ▸ mem_inter.mpr ⟨Finset.mem_union_right _ (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
       rcases mem_union.mp (mem_inter.mp hzm).1 with h1 | h2
       · exact absurd ((mem_filter.mp hr2).2.1 (mem_inter.mpr ⟨h1,(mem_inter.mp hz).2⟩)) (disjoint_left.mp (mem_filter.mp hr1).2.2 (mem_inter.mp hz).1)
       · exact mem_inter.mpr ⟨h2,(mem_inter.mp hz).2⟩
     · intro hz;have hzm:z∈(r1.1∪r1.2)∩C:=heq.symm ▸ mem_inter.mpr ⟨Finset.mem_union_right _ (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
       rcases mem_union.mp (mem_inter.mp hzm).1 with h1 | h2
       · exact absurd ((mem_filter.mp hr1).2.1 (mem_inter.mpr ⟨h1,(mem_inter.mp hz).2⟩)) (disjoint_left.mp (mem_filter.mp hr2).2.2 (mem_inter.mp hz).1)
       · exact mem_inter.mpr ⟨h2,(mem_inter.mp hz).2⟩
    exact t r1 hbf r2 hbg h1C h2C x y hbh hbi hbj hbk
   have hbw:#((r1.1∪r1.2)∩C)=4:=by
    have hd:Disjoint (r1.1∩C) (r1.2∩C):=Disjoint.mono inter_subset_left inter_subset_left (hsub r1 hbf).2.2;rw[Finset.union_inter_distrib_right,card_union_of_disjoint hd];rw[hbh,hbi] at hbo;simp at hbo;omega
   have hbx:#((r2.1∪r2.2)∩C)=4:=by
    have hd:Disjoint (r2.1∩C) (r2.2∩C):=Disjoint.mono inter_subset_left inter_subset_left (hsub r2 hbg).2.2;rw[Finset.union_inter_distrib_right,card_union_of_disjoint hd];rw[hbj,hbk] at hbr;simp at hbr;omega
   have hby:v∈r1.1∪r1.2∨v∈r2.1∪r2.2:=by
    by_contra hno;push Not at hno
    have h1e:(r1.1∪r1.2)∩C=C.erase v:=eq_of_subset_of_card_le
     (Finset.subset_erase.mpr ⟨inter_subset_right,fun h=>hno.1 (mem_inter.mp h).1⟩)
     (by rw[card_erase_of_mem hvC,hC5,hbw])
    have h2e:(r2.1∪r2.2)∩C=C.erase v:=eq_of_subset_of_card_le
     (Finset.subset_erase.mpr ⟨inter_subset_right,fun h=>hno.2 (mem_inter.mp h).1⟩)
     (by rw[card_erase_of_mem hvC,hC5,hbx])
    exact hbs (h1e.trans h2e.symm)
   have hcb:∀ (ra rb:SRow (ZMod N)) (a b:ZMod N),a≠ b→
    ra∈comp U→ rb∈comp U→ ra.1\C={a}→ ra.2\C={b}→ rb.1\C={b}→ rb.2\C={a}→
    v∈ra.1∪ra.2→ ∑ s∈res W,z5 s≤1 / 4:=by
    intro ra rb a b hk hra hrb hap haq hbp hbq hva;have hcc:=han ra hra hva;rcases mem_union.mp hva with hv1 | hv2
    ·
     have ht:v∈U:=(mem_filter.mp hra).2.1 (mem_inter.mpr ⟨hv1,hvC⟩);by_cases hvb:v∈rb.1∪rb.2
     · have hcd:=han rb hrb hvb;have hvb1:v∈rb.1:=(mem_union.mp hvb).resolve_right fun h2=>disjoint_left.mp (mem_filter.mp hrb).2.2 h2 ht;refine z1f (y:=b) hsw hcrw ?_ ?_
       · intro s hs;rcases mem_image.mp hs with ⟨r',hr',rfl⟩
         rcases o ra hra r' hr' (fun h=>hcc (h ▸ hr')) with ⟨w,hw⟩ | hv_in
         · have:w∈ra.2\C:=(mem_inter.mp hw).2;rw[haq,mem_singleton] at this;exact this ▸ (mem_inter.mp hw).1
         · exact absurd (mem_inter.mp hv_in).2 (disjoint_left.mp (hsub ra (mem_sdiff.mp (mem_filter.mp hra).1).1).2.2 hv1)
       · intro s hs ⟨hs1e,_⟩;rcases mem_image.mp hs with ⟨r',hr',hs_eq⟩
         have hcf:a∈r'.1\C:=by
          rcases o rb hrb r' hr' (fun h=>hcd (h ▸ hr')) with ⟨w,hw⟩ | hv_in
          · have:w∈rb.2\C:=(mem_inter.mp hw).2;rw[hbq,mem_singleton] at this;exact this ▸ (mem_inter.mp hw).1
          · exact absurd (mem_inter.mp hv_in).2 (disjoint_left.mp (hsub rb (mem_sdiff.mp (mem_filter.mp hrb).1).1).2.2 hvb1)
         rw[show r'.1\C=s.1 from congrArg Prod.fst hs_eq,hs1e,mem_singleton] at hcf;exact hk hcf
     ·
      have hcg:rb∈comp W:=by
       have hv:W=U.erase v:=by
        rcases hvcase with ⟨hn,_⟩ | ⟨_,hw⟩
        · exact absurd ht hn
        · exact hw
       refine mem_filter.mpr ⟨(mem_filter.mp hrb).1,?_,?_⟩
       · intro z hz;have hzU:=(mem_filter.mp hrb).2.1 hz;exact hv ▸ mem_erase.mpr ⟨fun h=>hvb (Finset.mem_union_left _ (h ▸ (mem_inter.mp hz).1)),hzU⟩
       · exact Disjoint.mono_right (hv ▸ erase_subset v U) (mem_filter.mp hrb).2.2
      have hci:res W={(rb.1\C,rb.2\C)}:=by
       ext s;constructor
       · intro hs;rcases mem_image.mp hs with ⟨r',hr',rfl⟩;rw[mem_singleton];by_contra hne_s
         have hcj:rb≠ r':=fun h=>hne_s (by rw[h])
         have hb1:b∈r'.1\C:=by
          rcases o ra hra r' hr' (fun h=>hcc (h ▸ hr')) with ⟨w,hw⟩ | hv_in
          · have:w∈ra.2\C:=(mem_inter.mp hw).2;rw[haq,mem_singleton] at this;exact this ▸ (mem_inter.mp hw).1
          · exact absurd (mem_inter.mp hv_in).2 (disjoint_left.mp (hsub ra (mem_sdiff.mp (mem_filter.mp hra).1).1).2.2 hv1)
         have hcl:=hcross rb (mem_sdiff.mp (mem_filter.mp hcg).1).1
          r' (mem_sdiff.mp (mem_filter.mp hr').1).1 hcj
         rcases hcl.1 with ⟨z,hz⟩;have ⟨hz1,hz2⟩:=mem_inter.mp hz;by_cases hzC:z∈C
         · exact disjoint_left.mp (mem_filter.mp hr').2.2 hz2 ((mem_filter.mp hcg).2.1 (mem_inter.mpr ⟨hz1,hzC⟩))
         · have:z∈rb.1\C:=mem_sdiff.mpr ⟨hz1,hzC⟩;rw[hbp,mem_singleton] at this;exact disjoint_left.mp (hsub r' (mem_sdiff.mp (mem_filter.mp hr').1).1).2.2 (mem_sdiff.mp (this ▸ hb1)).1 hz2
       · intro hs;rw[mem_singleton.mp hs];exact Finset.mem_image_of_mem _ hcg
      rw[hci,sum_singleton,z1a (by rw[hbp,card_singleton]) (by rw[hbq,card_singleton])]
    ·
     have ht:v∉U:=disjoint_left.mp (mem_filter.mp hra).2.2 hv2;by_cases hvb:v∈rb.1∪rb.2
     · have hcd:=han rb hrb hvb;have hvb2:v∈rb.2:=(mem_union.mp hvb).resolve_left fun h1=>ht ((mem_filter.mp hrb).2.1 (mem_inter.mpr ⟨h1,hvC⟩));refine z20 (y:=a) hsw hcrw ?_ ?_
       · intro s hs;rcases mem_image.mp hs with ⟨r',hr',rfl⟩
         rcases n ra hra r' hr' (fun h=>hcc (h ▸ hr')) with ⟨w,hw⟩ | hv_in
         · have:w∈ra.1\C:=(mem_inter.mp hw).1;rw[hap,mem_singleton] at this;exact this ▸ (mem_inter.mp hw).2
         · exact absurd (mem_inter.mp hv_in).1 (disjoint_right.mp (hsub ra (mem_sdiff.mp (mem_filter.mp hra).1).1).2.2 hv2)
       · intro s hs ⟨_,hs2e⟩;rcases mem_image.mp hs with ⟨r',hr',hs_eq⟩
         have hcn:b∈r'.2\C:=by
          rcases n rb hrb r' hr' (fun h=>hcd (h ▸ hr')) with ⟨w,hw⟩ | hv_in
          · have:w∈rb.1\C:=(mem_inter.mp hw).1;rw[hbp,mem_singleton] at this;exact this ▸ (mem_inter.mp hw).2
          · exact absurd (mem_inter.mp hv_in).1 (disjoint_right.mp (hsub rb (mem_sdiff.mp (mem_filter.mp hrb).1).1).2.2 hvb2)
         rw[show r'.2\C=s.2 from congrArg Prod.snd hs_eq,hs2e,mem_singleton] at hcn;exact hk.symm hcn
     · have hcg:rb∈comp W:=by
        have hv:W=insert v U:=by
         rcases hvcase with ⟨_,hw⟩ | ⟨hu,_⟩
         · exact hw
         · exact absurd hu ht
        refine mem_filter.mpr ⟨(mem_filter.mp hrb).1,?_,?_⟩
        · exact (mem_filter.mp hrb).2.1.trans (hv ▸ subset_insert v U)
        · exact hv ▸ Finset.disjoint_insert_right.mpr ⟨fun h=>hvb (Finset.mem_union_right _ h),(mem_filter.mp hrb).2.2⟩
       have hci:res W={(rb.1\C,rb.2\C)}:=by
        ext s;constructor
        · intro hs;rcases mem_image.mp hs with ⟨r',hr',rfl⟩;rw[mem_singleton];by_contra hne_s
          have hcj:rb≠ r':=fun h=>hne_s (by rw[h])
          have ha2:a∈r'.2\C:=by
           rcases n ra hra r' hr' (fun h=>hcc (h ▸ hr')) with ⟨w,hw⟩ | hv_in
           · have:w∈ra.1\C:=(mem_inter.mp hw).1;rw[hap,mem_singleton] at this;exact this ▸ (mem_inter.mp hw).2
           · exact absurd (mem_inter.mp hv_in).1 (disjoint_right.mp (hsub ra (mem_sdiff.mp (mem_filter.mp hra).1).1).2.2 hv2)
          have hcl:=hcross rb (mem_sdiff.mp (mem_filter.mp hcg).1).1
           r' (mem_sdiff.mp (mem_filter.mp hr').1).1 hcj
          rcases hcl.2 with ⟨z,hz⟩;have ⟨hz1,hz2⟩:=mem_inter.mp hz;by_cases hzC:z∈C
          · exact disjoint_left.mp (mem_filter.mp hcg).2.2 hz2 ((mem_filter.mp hr').2.1 (mem_inter.mpr ⟨hz1,hzC⟩))
          · have:z∈rb.2\C:=mem_sdiff.mpr ⟨hz2,hzC⟩;rw[hbq,mem_singleton] at this;exact disjoint_left.mp (hsub r' (mem_sdiff.mp (mem_filter.mp hr').1).1).2.2 hz1 (mem_sdiff.mp (this ▸ ha2)).1
        · intro hs;rw[mem_singleton.mp hs];exact Finset.mem_image_of_mem _ hcg
       rw[hci,sum_singleton,z1a (by rw[hbp,card_singleton]) (by rw[hbq,card_singleton])]
   rcases hby with h1 | h2
   · exact hcb r1 r2 x y hxy hr1 hr2 hbh hbi hbj hbk h1
   · exact hcb r2 r1 y x hxy.symm hr2 hr1 hbj hbk hbh hbi h2
 by_cases h1:3 / 8< ∑ s∈res T,z5 s
 · linarith [j T T' hTC hT'C hadj hsubT hcrT hsubT' hcrT' h1,g T hsubT hcrT]
 · by_cases h2:3 / 8< ∑ s∈res T',z5 s
   · have hcp:∃ v∈C,(v∉T' ∧T=insert v T')∨(v∈T' ∧T=T'.erase v):=by
      rcases hadj with ⟨v,hvC,⟨hvT,hTe⟩ | ⟨hvT,hTe⟩⟩
      · exact ⟨v,hvC,Or.inr ⟨hTe ▸ Finset.mem_insert_self v T,by rw[hTe,erase_insert hvT]⟩⟩
      · exact ⟨v,hvC,Or.inl ⟨by rw[hTe];exact Finset.notMem_erase v T,by rw[hTe,insert_erase hvT]⟩⟩
     linarith [j T' T hT'C hTC hcp hsubT' hcrT' hsubT hcrT h2,g T' hsubT' hcrT']
   · linarith
lemma z22 {N:ℕ} {A:Finset (ZMod N)} (_hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {r1 r2:SRow (ZMod N)}
 (h1A:r1.1⊆A) (h2A:r1.2⊆A) (hd1:Disjoint r1.1 r1.2)
 (hd2:Disjoint r2.1 r2.2)
 (hp1:#r1.1=2) (hq1:#r1.2=2) (hp2:#r2.1=2) (hq2:#r2.2=2)
 (hsupp:r1.1∪r1.2=r2.1∪r2.2)
 (hdisp: ∑ x∈r1.1,x - ∑ x∈r1.2,x= ∑ x∈r2.1,x - ∑ x∈r2.2,x)
 (hne:r1≠ r2):r2.1=r1.2∧r2.2=r1.1:=by
 by_contra hnr
 have e:#(r1.1∩r2.2)=1:=by
  have hle:#(r1.1∩r2.2)≤2:=(card_le_card inter_subset_left).trans hp1.le;by_cases h0:#(r1.1∩r2.2)=0
  · exfalso;have f:Disjoint r1.1 r2.2:=disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
    have g:r1.1⊆r2.1:=fun x hx=>
     (mem_union.mp (hsupp ▸ Finset.mem_union_left _ hx)).resolve_right (disjoint_left.mp f hx)
    have j:r1.1=r2.1:=eq_of_subset_of_card_le g (by rw[hp1,hp2])
    have k:r1.2=r2.2:=by
     ext x;constructor
     · intro hx;exact (mem_union.mp (hsupp ▸ Finset.mem_union_right _ hx)).resolve_left fun h=>
        disjoint_left.mp hd1 (j ▸ h) hx
     · intro hx;exact (mem_union.mp (hsupp.symm ▸ Finset.mem_union_right _ hx)).resolve_left fun h=>
        disjoint_left.mp hd2 (j.symm ▸ h) hx
    exact hne (Prod.ext j k)
  · by_cases h2:#(r1.1∩r2.2)=2
    · exfalso
      have k:r2.2=r1.1:=
       (eq_of_subset_of_card_le inter_subset_right (by rw[h2,hq2])).symm.trans
        (eq_of_subset_of_card_le inter_subset_left (by rw[h2,hp1]))
      have j:r2.1=r1.2:=by
       ext x;constructor
       · intro hx;exact (mem_union.mp (hsupp.symm ▸ Finset.mem_union_left _ hx)).resolve_left fun h=>
          disjoint_left.mp hd2 hx (k ▸ h)
       · intro hx;exact (mem_union.mp (hsupp ▸ Finset.mem_union_right _ hx)).resolve_right fun h=>
          disjoint_left.mp hd1 (k ▸ h) hx
      exact hnr ⟨j,k⟩
    · omega
 rcases card_eq_one.mp e with ⟨b,hb⟩;have l:=mem_inter.mp (hb ▸ Finset.mem_singleton_self b)
 have m:#(r1.1.erase b)=1:=by rw[card_erase_of_mem l.1,hp1]
 rcases card_eq_one.mp m with ⟨a,ha⟩;have n:=mem_erase.mp (ha ▸ Finset.mem_singleton_self a);have o:a∈r2.1:=(mem_union.mp (hsupp ▸ Finset.mem_union_left _ n.2)).resolve_right fun h=>
  n.1 (mem_singleton.mp (hb ▸ mem_inter.mpr ⟨n.2,h⟩))
 have p:#(r1.2∩r2.1)=1:=by
  have q:a∉r1.2:=disjoint_left.mp hd1 n.2;have r:r2.1.erase a⊆r1.2:=fun x hx=>
   (mem_union.mp (hsupp.symm ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase hx))).resolve_left fun h=>by
    by_cases hl:x=b
    · exact disjoint_left.mp hd2 (Finset.mem_of_mem_erase hx) (hl ▸ l.2)
    · have:x∈r1.1.erase b:=mem_erase.mpr ⟨hl,h⟩;exact (mem_erase.mp hx).1 (mem_singleton.mp (ha ▸ this))
  have hc:#(r2.1.erase a)=1:=by rw[card_erase_of_mem o,hp2]
  rcases card_eq_one.mp hc with ⟨c,hceq⟩;have s:=mem_erase.mp (hceq ▸ Finset.mem_singleton_self c);have t:c∈r1.2:=r (hceq ▸ Finset.mem_singleton_self c)
  have u:r1.2∩r2.1={c}:=by
   ext x;constructor
   · intro hx;have ⟨hx1,hx2⟩:=mem_inter.mp hx;have v:x≠ a:=fun h=>q (h ▸ hx1);exact hceq ▸ mem_erase.mpr ⟨v,hx2⟩
   · intro hx;rw[mem_singleton.mp hx];exact mem_inter.mpr ⟨t,s.2⟩
  rw[u,card_singleton]
 rcases card_eq_one.mp p with ⟨c,hc⟩;have w:=mem_inter.mp (hc ▸ Finset.mem_singleton_self c)
 have y:#(r1.2.erase c)=1:=by rw[card_erase_of_mem w.1,hq1]
 rcases card_eq_one.mp y with ⟨d,hd_eq⟩;have z:=mem_erase.mp (hd_eq ▸ Finset.mem_singleton_self d);have hd:d∈r2.2:=(mem_union.mp (hsupp ▸ Finset.mem_union_right _ z.2)).resolve_left fun h=>
  z.1 (mem_singleton.mp (hc ▸ mem_inter.mpr ⟨z.2,h⟩))
 have he:r1.1={a,b}:=by
  ext x;simp only[mem_insert,mem_singleton]
  exact ⟨fun h=>by by_cases hl:x=b;exact Or.inr hl;exact Or.inl (mem_singleton.mp (ha ▸ mem_erase.mpr ⟨hl,h⟩)),
   fun h=>h.elim (fun hx=>hx ▸ n.2) (fun hx=>hx ▸ l.1)⟩
 have hf:r1.2={c,d}:=by
  ext x;simp only[mem_insert,mem_singleton]
  exact ⟨fun h=>by by_cases hm:x=c;exact Or.inl hm;exact Or.inr (mem_singleton.mp (hd_eq ▸ mem_erase.mpr ⟨hm,h⟩)),
   fun h=>h.elim (fun hx=>hx ▸ w.1) (fun hx=>hx ▸ z.2)⟩
 have hg:a≠ c:=fun h=>disjoint_left.mp hd1 n.2 (h ▸ w.1);have hh:b≠ d:=fun h=>disjoint_left.mp hd1 l.1 (h ▸ z.2);have hi:r2.1={a,c}:=(eq_of_subset_of_card_le
  (fun x hx=>by simp only[mem_insert,mem_singleton] at hx;exact hx.elim (· ▸ o) (· ▸ w.2))
  (by rw[hp2,Finset.card_pair hg])).symm
 have hj:r2.2={b,d}:=(eq_of_subset_of_card_le
  (fun x hx=>by simp only[mem_insert,mem_singleton] at hx;exact hx.elim (· ▸ l.2) (· ▸ hd))
  (by rw[hq2,Finset.card_pair hh])).symm
 rw[he,hf,hi,hj,sum_pair n.1,sum_pair (Ne.symm z.1),
  sum_pair hg,sum_pair hh] at hdisp
 have hk:2*b=2*c:=by linear_combination hdisp
 exact disjoint_left.mp hd1 l.1 (hinj (h1A l.1) (h2A w.1) hk ▸ w.1)
lemma z23 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {R2:Finset (SRow (ZMod N))}
 (hsub:∀ r∈R2,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 R2)
 {δ:ZMod N} (hdisp:∀ r∈R2,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (h22:∀ r∈R2,#r.1=2∧#r.2=2)
 (hge2:2≤#R2) (hle3:#R2≤3) :
 let C:=R2.biUnion fun r=>r.1∪r.2
 4≤#C∧#C≤6∧(#C=4→#R2=2):=by
 intro C
 have c:4≤#C:=by
  rcases card_pos.mp (by omega:0<#R2) with ⟨r0,hr0⟩
  have h4:#(r0.1∪r0.2)=4:=by
   rw[card_union_of_disjoint (hsub r0 hr0).2.2,(h22 r0 hr0).1,(h22 r0 hr0).2]
  exact h4.symm.le.trans (card_le_card fun x hx=>mem_biUnion.mpr ⟨r0,hr0,hx⟩)
 refine ⟨c,?_,?_⟩
 ·
  have hdir:∀ r1∈R2,∀ r2∈R2,r1≠ r2→2≤#(r1.1∩r2.2)+#(r1.2∩r2.1):=fun r1 h1 r2 h2 hne=>by
   have ⟨c1,c2⟩:=hcross r1 h1 r2 h2 hne
   have:=card_pos.mpr c1
   have:=card_pos.mpr (by simpa[inter_comm] using c2:(r1.2∩r2.1).Nonempty)
   omega
  have d:#R2*(#R2 - 1)≤ ∑ x∈C,((R2.filter fun r=>x∈r.1).card*(R2.filter fun r=>x∈r.2).card):=by
   have e: ∑ x∈C,((R2.filter fun r=>x∈r.1).card*(R2.filter fun r=>x∈r.2).card)=
    ∑ p∈R2.offDiag,#(p.1.1∩p.2.2):=by
    have h1:∀ x∈C,(R2.filter fun r=>x∈r.1).card*(R2.filter fun r=>x∈r.2).card=
     (R2.offDiag.filter fun p=>x∈p.1.1∩p.2.2).card:=fun x _ => by
     have g:R2.offDiag.filter (fun p=>x∈p.1.1∩p.2.2)=
      (R2.filter fun r=>x∈r.1)×ˢ (R2.filter fun r=>x∈r.2):=by
      ext ⟨r1,r2⟩;simp only[mem_filter,mem_offDiag,mem_product,mem_inter];exact ⟨fun ⟨⟨h1,h2,_⟩,hx1,hx2⟩=>⟨⟨h1,hx1⟩,⟨h2,hx2⟩⟩,
       fun ⟨⟨h1,hx1⟩,⟨h2,hx2⟩⟩=>⟨⟨h1,h2,fun he=>disjoint_left.mp (hsub r1 h1).2.2 hx1 (he ▸ hx2)⟩,hx1,hx2⟩⟩
     rw[g,card_product]
    rw[sum_congr rfl h1];simp_rw[card_filter];rw[sum_comm];refine sum_congr rfl fun p hp=>?_;have h:=(mem_offDiag.mp hp).1;have j:p.1.1∩p.2.2⊆C:=fun x hx=>
     mem_biUnion.mpr ⟨p.1,h,Finset.mem_union_left _ (mem_inter.mp hx).1⟩
    rw[← card_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr j]
   rw[e,show #R2*(#R2 - 1)=#R2*#R2 - #R2 by rw[Nat.mul_sub_left_distrib,mul_one],← offDiag_card];have k:∀ p∈R2.offDiag,1≤#(p.1.1∩p.2.2):=fun p hp=>
    card_pos.mpr (hcross p.1 (mem_offDiag.mp hp).1 p.2 (mem_offDiag.mp hp).2.1 (mem_offDiag.mp hp).2.2).1
   calc R2.offDiag.card= ∑ _p∈R2.offDiag,1:=by simp
     _≤ ∑ p∈R2.offDiag,#(p.1.1∩p.2.2):=sum_le_sum k
  have l:∀ x∈C,(R2.filter fun r=>x∈r.1).card*(R2.filter fun r=>x∈r.2).card≤
   (R2.filter fun r=>x∈r.1).card+(R2.filter fun r=>x∈r.2).card - 1:=by
   intro x hx;have hd:Disjoint (R2.filter fun r=>x∈r.1) (R2.filter fun r=>x∈r.2):=
    disjoint_left.mpr fun r h1 h2=>disjoint_left.mp (hsub r (mem_filter.mp h1).1).2.2
     (mem_filter.mp h1).2 (mem_filter.mp h2).2
   have m:(R2.filter fun r=>x∈r.1).card+(R2.filter fun r=>x∈r.2).card≤3:=by
    rw[← card_union_of_disjoint hd];exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hle3
   have n:1≤(R2.filter fun r=>x∈r.1).card+(R2.filter fun r=>x∈r.2).card:=by
    rcases mem_biUnion.mp hx with ⟨r,hr,hxr⟩;rcases mem_union.mp hxr with h1 | h2
    · have:0<(R2.filter fun r=>x∈r.1).card:=card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,h1⟩⟩;omega
    · have:0<(R2.filter fun r=>x∈r.2).card:=card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,h2⟩⟩;omega
   set a:=(R2.filter fun r=>x∈r.1).card
   set b:=(R2.filter fun r=>x∈r.2).card
   have o:∀ u v:ℕ,1≤ u+v→ u+v≤3→ u*v≤ u+v - 1:=by
    intro u v h1 h2
    have h1':u≤3:=by omega
    have h2':v≤3:=by omega
    interval_cases u <;> interval_cases v <;> omega
   exact o a b n m
  have q: ∑ x∈C,((R2.filter fun r=>x∈r.1).card+(R2.filter fun r=>x∈r.2).card)=4*#R2:=by
   rw[sum_add_distrib];have s:∀ (f:SRow (ZMod N)→ Finset (ZMod N)),
    (∀ r∈R2,f r⊆C∧#(f r)=2)→ ∑ x∈C,(R2.filter fun r=>x∈f r).card=2*#R2:=by
    intro f hf;simp_rw[card_filter];rw[sum_comm]
    calc ∑ r∈R2,∑ x∈C,(if x∈f r then 1 else 0)
        = ∑ r∈R2,#(f r):=sum_congr rfl fun r hr=>by
            rw[← card_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (hf r hr).1]
      _ = ∑ _r∈R2,2:=sum_congr rfl fun r hr=>(hf r hr).2
      _ = 2*#R2:=by simp[mul_comm]
   rw[s Prod.fst (fun r hr=>⟨fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_left _ hx⟩,(h22 r hr).1⟩),
    s Prod.snd (fun r hr=>⟨fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_right _ hx⟩,(h22 r hr).2⟩)]
   ring
  have t:∀ x∈C,1≤(R2.filter fun r=>x∈r.1).card+(R2.filter fun r=>x∈r.2).card:=fun x hx=>by
   rcases mem_biUnion.mp hx with ⟨r,hr,hxr⟩;rcases mem_union.mp hxr with h1 | h2
   · have:0<(R2.filter fun r=>x∈r.1).card:=card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,h1⟩⟩;omega
   · have:0<(R2.filter fun r=>x∈r.2).card:=card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,h2⟩⟩;omega
  have w:=d.trans (sum_le_sum l)
  have y: ∑ x∈C,((R2.filter fun r=>x∈r.1).card+(R2.filter fun r=>x∈r.2).card - 1)+#C=4*#R2:=by
   rw[← q]
   calc _ = ∑ x∈C,(((R2.filter fun r=>x∈r.1).card+(R2.filter fun r=>x∈r.2).card - 1)+1):=by
             rw[sum_add_distrib,sum_const,smul_eq_mul,mul_one]
     _ = _:=sum_congr rfl fun x hx=>Nat.sub_add_cancel (t x hx)
  have z:#R2=2∨#R2=3:=by omega
  rcases z with hj | hj <;> rw[hj] at w y <;> omega
 · intro hC4;by_contra hne2
   have hj3:#R2=3:=by omega
   rcases Finset.card_eq_three.mp hj3 with ⟨r1,r2,r3,h12,h13,h23,hReq⟩
   have hb:r1∈R2:=hReq ▸ by simp
   have hc:r2∈R2:=hReq ▸ by simp
   have hg:r3∈R2:=hReq ▸ by simp
   have hh:∀ r∈R2,r.1∪r.2=C:=fun r hr=>
    eq_of_subset_of_card_le (fun x hx=>mem_biUnion.mpr ⟨r,hr,hx⟩)
     (by rw[hC4,card_union_of_disjoint (hsub r hr).2.2,(h22 r hr).1,(h22 r hr).2])
   have hi:=z22 hA hinj ((hsub r1 hb).1.trans hEA) ((hsub r1 hb).2.1.trans hEA)
    (hsub r1 hb).2.2 (hsub r2 hc).2.2 (h22 r1 hb).1 (h22 r1 hb).2 (h22 r2 hc).1 (h22 r2 hc).2
    ((hh r1 hb).trans (hh r2 hc).symm) ((hdisp r1 hb).trans (hdisp r2 hc).symm) h12
   have hk:=z22 hA hinj ((hsub r1 hb).1.trans hEA) ((hsub r1 hb).2.1.trans hEA)
    (hsub r1 hb).2.2 (hsub r3 hg).2.2 (h22 r1 hb).1 (h22 r1 hb).2 (h22 r3 hg).1 (h22 r3 hg).2
    ((hh r1 hb).trans (hh r3 hg).symm) ((hdisp r1 hb).trans (hdisp r3 hg).symm) h13
   exact h23 (Prod.ext (hi.1.trans hk.1.symm) (hi.2.trans hk.2.symm))
lemma res_mass_le_half_of_C_le_5 {α:Type*} [DecidableEq α] {E C:Finset α} (hC5:#C≤5)
 {F R2:Finset (SRow α)}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hbal:∀ r∈F,#r.1=#r.2∧3≤#r.1)
 {T:Finset α}
 (hsubT:∀ s∈(((F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C)),
  s.1⊆E\C∧s.2⊆E\C∧Disjoint s.1 s.2)
 (hcrT:z4 (((F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C))) :
 ∑ s∈(((F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C)),z5 s≤1 / 2:=by
 let resT:=((F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C)
 change ∑ s∈resT,z5 s≤1 / 2
 have a:∀ s∈resT,1≤#s.1+#s.2:=fun s hs=>by
  rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have b:=(mem_sdiff.mp (mem_filter.mp hr).1).1
  have hsc:#(r.1\C)+#(r.2\C)+#(r.1∩C)+#(r.2∩C)=#r.1+#r.2:=by
   have:=Finset.card_sdiff_add_card_inter r.1 C;have:=Finset.card_sdiff_add_card_inter r.2 C;omega
  have hC_le:#(r.1∩C)+#(r.2∩C)≤5:=by
   have hd:Disjoint (r.1∩C) (r.2∩C):=Disjoint.mono inter_subset_left inter_subset_left (hsub r b).2.2;rw[← card_union_of_disjoint hd];exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hC5
  have:=(hbal r b).1;have:=(hbal r b).2;dsimp only;omega
 by_cases d:∃ s0∈resT,s0.1=∅∨s0.2=∅
 · rcases d with ⟨s0,hs0,he⟩;have c:resT={s0}:=z1b hcrT hs0 he;change ∑ s∈resT,z5 s≤1 / 2;rw[c,sum_singleton]
   exact (z1e (a s0 hs0)).trans (by norm_num)
 · push Not at d;exact z15 hsubT d hcrT
lemma z24 {N:ℕ} {E:Finset (ZMod N)} {F:Finset (SRow (ZMod N))}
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
 have a:=z10 hsub hcross;refine ⟨a.1,a.2.1,?_,?_,a.2.2⟩
 · intro s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;dsimp[Prod.swap];linear_combination -hdisp r hr
 · intro s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;dsimp[Prod.swap];have:=hbal r hr;omega
lemma mem_pair_of_card_two {α:Type*} [DecidableEq α] {S:Finset α} (h:#S=2) :
 ∃ a b,a≠ b∧S={a,b}:=by
 rcases card_eq_two.mp h with ⟨a,b,hab,heq⟩;exact ⟨a,b,hab,heq⟩
lemma z25 {α:Type*} [DecidableEq α] {S:Finset α} {x:α} (h:#S=2) (hx:x∈S) :
 ∃ y,y≠ x∧S={x,y}:=by
 have hc:#(S.erase x)=1:=by rw[card_erase_of_mem hx,h]
 rcases card_eq_one.mp hc with ⟨y,hy⟩;have a:=mem_erase.mp (hy ▸ Finset.mem_singleton_self y);refine ⟨y,a.1,?_⟩;ext z;simp only[mem_insert,mem_singleton]
 exact ⟨fun hz=>by by_cases b:z=x;exact Or.inl b;exact Or.inr (mem_singleton.mp (hy ▸ mem_erase.mpr ⟨b,hz⟩)),
  fun hz=>hz.elim (· ▸ hx) (· ▸ a.2)⟩
lemma z26 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1)
 (hR2_card:#(F.filter fun r=>#r.1=2)=2)
 (hC4:#((F.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)=4) :
 ∑ r∈F,z5 r≤1 / 4:=by
 let R2:=F.filter fun r=>#r.1=2
 let C:=R2.biUnion fun r=>r.1∪r.2
 have a:R2⊆F:=filter_subset _ _;have b:C⊆E:=biUnion_subset.mpr fun r hr=>
  union_subset (hsub r (a hr)).1 (hsub r (a hr)).2.1
 have c:∀ r∈R2,#r.1=2∧#r.2=2:=fun r hr=>
  ⟨(mem_filter.mp hr).2,(hbal r (a hr)).1.symm.trans (mem_filter.mp hr).2⟩
 have d:∀ r∈F\R2,#r.1=#r.2∧3≤#r.1:=fun r hr=>by
  have ⟨hF,hn⟩:=mem_sdiff.mp hr;have h2:#r.1≠2:=fun h=>hn (mem_filter.mpr ⟨hF,h⟩)
  exact ⟨(hbal r hF).1,by have:=(hbal r hF).2;omega⟩
 have e:=z18 b a hsub hcross
  (fun r hr=>⟨fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_left _ hx⟩,
   fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_right _ hx⟩⟩)
  (fun r hr=>⟨card_pos.mp (by rw[(c r hr).1];norm_num),
   card_pos.mp (by rw[(c r hr).2];norm_num)⟩)
 dsimp only at e;rcases card_eq_two.mp hR2_card with ⟨r1,r2,h12,hReq⟩
 have f:r1∈R2:=by change r1∈F.filter fun r=>#r.1=2;rw[hReq];simp
 have g:r2∈R2:=by change r2∈F.filter fun r=>#r.1=2;rw[hReq];simp
 have j:∀ r∈R2,r.1∪r.2=C:=fun r hr=>
  eq_of_subset_of_card_le (fun x hx=>mem_biUnion.mpr ⟨r,hr,hx⟩)
   (by rw[hC4,card_union_of_disjoint (hsub r (a hr)).2.2,(c r hr).1,(c r hr).2])
 have k:=z22 hA hinj ((hsub r1 (a f)).1.trans hEA) ((hsub r1 (a f)).2.1.trans hEA)
  (hsub r1 (a f)).2.2 (hsub r2 (a g)).2.2 (c r1 f).1 (c r1 f).2 (c r2 g).1 (c r2 g).2
  ((j r1 f).trans (j r2 g).symm) ((hdisp r1 (a f)).trans (hdisp r2 (a g)).symm) h12
 let V:=C.powerset.filter fun T=>∀ r∈R2,¬(r.1⊆T)∧(r.2∩T).Nonempty
 have l:#V≤4:=by
  have m:V⊆(r1.1×ˢ r1.2).image fun p=>({p.1,p.2}:Finset (ZMod N)):=by
   intro T hTV;have n:=mem_powerset.mp (mem_filter.mp hTV).1;have o:=(mem_filter.mp hTV).2;have h1:=o r1 f;have h2:=o r2 g;rw[k.1,k.2] at h2;have q:(r1.1∩T).Nonempty:=h2.2;have t:(r1.2∩T).Nonempty:=h1.2
   have u:#(r1.1∩T)=1:=by
    have v:#(r1.1∩T)<2:=by
     by_contra hge;push Not at hge
     have w:=eq_of_subset_of_card_le inter_subset_left (by rw[(c r1 f).1];exact hge)
     exact h1.1 (w ▸ inter_subset_right)
    have:=card_pos.mpr q;omega
   have ha:#(r1.2∩T)=1:=by
    have v:#(r1.2∩T)<2:=by
     by_contra hge;push Not at hge
     have w:=eq_of_subset_of_card_le inter_subset_left (by rw[(c r1 f).2];exact hge)
     exact h2.1 (w ▸ inter_subset_right)
    have:=card_pos.mpr t;omega
   rcases card_eq_one.mp u with ⟨x,hx⟩;rcases card_eq_one.mp ha with ⟨y,hy⟩;refine mem_image.mpr ⟨(x,y),mem_product.mpr
    ⟨(mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).1,
     (mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).1⟩,?_⟩
   ext z;simp only[mem_insert,mem_singleton];constructor
   · rintro (hz | hz)
     · rw[hz];exact (mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
     · rw[hz];exact (mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
   · intro hz;rcases mem_union.mp (j r1 f ▸ n hz) with h | h
     · exact Or.inl (mem_singleton.mp (hx ▸ mem_inter.mpr ⟨h,hz⟩))
     · exact Or.inr (mem_singleton.mp (hy ▸ mem_inter.mpr ⟨h,hz⟩))
  exact (card_le_card m).trans (Finset.card_image_le.trans (by rw[card_product,(c r1 f).1,(c r1 f).2]))
 have hb: ∑ r∈R2,z5 r=2 / 16:=by
  rw[sum_congr rfl fun r hr=>z19 (c r hr).1 (c r hr).2,sum_const,nsmul_eq_mul,hR2_card];norm_num
 have hV_mass: ∑ T∈V,∑ s∈(((F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C)),z5 s≤2:=by
  have hpt:∀ T∈V,∑ s∈(((F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C)),z5 s≤1 / 2:=by
   intro T hTV
   let resT:=((F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C)
   have hne:∀ s∈resT,1≤#s.1+#s.2:=fun s hs=>by
    rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have ⟨hbal_e,h3⟩:=d r (mem_filter.mp hr).1
    have hsc:#(r.1\C)+#(r.2\C)+#(r.1∩C)+#(r.2∩C)=#r.1+#r.2:=by
     have:=Finset.card_sdiff_add_card_inter r.1 C;have:=Finset.card_sdiff_add_card_inter r.2 C;omega
    have hC_le:#(r.1∩C)+#(r.2∩C)≤4:=by
     have hrF:=(mem_sdiff.mp (mem_filter.mp hr).1).1;have hd:Disjoint (r.1∩C) (r.2∩C):=Disjoint.mono inter_subset_left inter_subset_left (hsub r hrF).2.2;rw[← card_union_of_disjoint hd];exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hC4.le
    dsimp only;omega
   by_cases hi:∃ s0∈resT,s0.1=∅∨s0.2=∅
   · rcases hi with ⟨s0,hs0,he⟩;rw[z1b (e.1 T hTV).2 hs0 he,sum_singleton]
     exact (z1e (hne s0 hs0)).trans (by norm_num)
   · push Not at hi;exact z15 (e.1 T hTV).1 hi (e.1 T hTV).2
  calc _≤ ∑ _T∈V,(1 / 2:ℚ):=sum_le_sum hpt
    _ = (#V:ℚ)*(1 / 2):=by simp
    _≤4*(1 / 2):=mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by norm_num)
    _ = 2:=by norm_num
 have hh:(2:ℚ)^(-(#C:ℤ))=1 / 16:=by rw[hC4];norm_num
 have w:=e.2;rw[hb,hh] at w;linarith
lemma z27 {α:Type*} [DecidableEq α] {C:Finset α}
 {a b c d e:α} (h5:({a,b,c,d,e}:Finset α)=C)
 (hab:a≠ b) (hac:a≠ c) (had:a≠ d) (hae:a≠ e)
 (hbc:b≠ c) (hbd:b≠ d) (hbe:b≠ e)
 (hcd:c≠ d) (hce:c≠ e) (hde:d≠ e)
 (μ:Finset α→ℚ) (hμ_nn:∀ T,0≤μ T)
 (hadj_le:∀ T T',T⊆C→ T' ⊆C→(∃ v∈C,(v∉T∧T' =insert v T)∨(v∈T∧T' =T.erase v))→μ T+μ T' ≤3 / 4) :
 ∑ T∈C.powerset.filter (fun T=>
  ¬(({a,b}:Finset α)⊆T)∧(({c,d}:Finset α)∩T).Nonempty∧
  ¬(({c,e}:Finset α)⊆T)∧(({a,d}:Finset α)∩T).Nonempty),μ T≤15 / 4:=by
 let V:=C.powerset.filter fun T=>
  ¬(({a,b}:Finset α)⊆T)∧(({c,d}:Finset α)∩T).Nonempty∧
  ¬(({c,e}:Finset α)⊆T)∧(({a,d}:Finset α)∩T).Nonempty
 let P:Finset (Finset α):={
  {d},{d,e},
  {a,c},{a,c,d},
  {a,d},{a,d,e},
  {c,d},{b,c,d},
  {b,d},{b,d,e}
 }
 have f:V⊆P:=by
  intro T hTV;have g:=mem_powerset.mp (mem_filter.mp hTV).1;have ⟨hn1,hm1,hn2,hm2⟩:=(mem_filter.mp hTV).2
  have j:∀ x∈T,x=a∨x=b∨x=c∨x=d∨x=e:=fun x hx=>by
   have:=h5.symm ▸ g hx;simpa[or_assoc] using this
  have k:¬(a∈T∧b∈T):=fun ⟨ha,hb⟩=>hn1 (by intro x hx;simp only[mem_insert,mem_singleton] at hx;exact hx.elim (· ▸ ha) (· ▸ hb))
  have l:¬(c∈T∧e∈T):=fun ⟨hc,he⟩=>hn2 (by intro x hx;simp only[mem_insert,mem_singleton] at hx;exact hx.elim (· ▸ hc) (· ▸ he))
  have m:c∈T∨d∈T:=by rcases hm1 with ⟨x,hx⟩;have ⟨h1,h2⟩:=mem_inter.mp hx;simp only[mem_insert,mem_singleton] at h1;exact h1.elim (fun h=>Or.inl (h ▸ h2)) (fun h=>Or.inr (h ▸ h2))
  have n:a∈T∨d∈T:=by rcases hm2 with ⟨x,hx⟩;have ⟨h1,h2⟩:=mem_inter.mp hx;simp only[mem_insert,mem_singleton] at h1;exact h1.elim (fun h=>Or.inl (h ▸ h2)) (fun h=>Or.inr (h ▸ h2))
  let mk:Bool→ Bool→ Bool→ Bool→ Bool→ Finset α:=fun b1 b2 b3 b4 b5=>
   (if b1=true then insert a else id) ((if b2=true then insert b else id)
   ((if b3=true then insert c else id) ((if b4=true then insert d else id)
   ((if b5=true then insert e else id) ∅))))
  have o:∀ (p:Bool) (u:α) (S:Finset α) (x:α),
   x∈(if p=true then insert u else id) S↔(p=true∧x=u)∨x∈S:=
   fun p u S x=>by cases p <;> simp
  have q:T=mk (decide (a∈T)) (decide (b∈T)) (decide (c∈T)) (decide (d∈T)) (decide (e∈T)):=by
   ext x;simp only[mk,o,notMem_empty,or_false];simp only[decide_eq_true_eq]
   constructor
   · intro hx;rcases j x hx with rfl | rfl | rfl | rfl | rfl
     · exact Or.inl ⟨hx,rfl⟩
     · exact Or.inr (Or.inl ⟨hx,rfl⟩)
     · exact Or.inr (Or.inr (Or.inl ⟨hx,rfl⟩))
     · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,rfl⟩)))
     · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx,rfl⟩)))
   · rintro (⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩) <;> exact h
  have r:∀ (b1 b2 b3 b4 b5:Bool),
   ¬(b1=true∧b2=true)→(b3=true∨b4=true)→
   ¬(b3=true∧b5=true)→(b1=true∨b4=true)→
   mk b1 b2 b3 b4 b5∈P:=by
   intro b1 b2 b3 b4 b5 h1 h2 h3 h4;cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp[mk,P] at h1 h2 h3 h4 ⊢
  rw[q]
  exact r _ _ _ _ _ (by simpa using k) (by simpa using m) (by simpa using l) (by simpa using n)
 have s:∀ x∈({a,b,c,d,e}:Finset α),x∈C:=fun x hx=>h5 ▸ hx;have t:∀ S:Finset α,S⊆{a,b,c,d,e}→ S⊆C:=fun S hS=>h5 ▸ hS
 have h1:=hadj_le {d} {d,e} (t _ (by intro x hx;simp at hx ⊢;tauto)) (t _ (by intro x hx;simp at hx ⊢;tauto))
  ⟨e,s e (by simp),Or.inl ⟨by simp[hde.symm],by ext x;simp[or_comm]⟩⟩
 have h2:=hadj_le {a,c} {a,c,d} (t _ (by intro x hx;simp at hx ⊢;tauto)) (t _ (by intro x hx;simp at hx ⊢;tauto))
  ⟨d,s d (by simp),Or.inl ⟨by simp[had.symm,hcd.symm],by ext x;simp[or_comm,or_left_comm]⟩⟩
 have h3:=hadj_le {a,d} {a,d,e} (t _ (by intro x hx;simp at hx ⊢;tauto)) (t _ (by intro x hx;simp at hx ⊢;tauto))
  ⟨e,s e (by simp),Or.inl ⟨by simp[hae.symm,hde.symm],by ext x;simp[or_comm,or_left_comm]⟩⟩
 have h4:=hadj_le {c,d} {b,c,d} (t _ (by intro x hx;simp at hx ⊢;tauto)) (t _ (by intro x hx;simp at hx ⊢;tauto))
  ⟨b,s b (by simp),Or.inl ⟨by simp[hbc,hbd],rfl⟩⟩
 have h5':=hadj_le {b,d} {b,d,e} (t _ (by intro x hx;simp at hx ⊢;tauto)) (t _ (by intro x hx;simp at hx ⊢;tauto))
  ⟨e,s e (by simp),Or.inl ⟨by simp[hbe.symm,hde.symm],by ext x;simp[or_comm,or_left_comm]⟩⟩
 have hsum_P_le: ∑ T∈P,μ T≤μ {d}+μ {d,e}+μ {a,c}+μ {a,c,d}+μ {a,d}+
  μ {a,d,e}+μ {c,d}+μ {b,c,d}+μ {b,d}+μ {b,d,e}:=by
  have w:∀ (x:Finset α) (S:Finset (Finset α)),∑ T∈insert x S,μ T≤μ x+ ∑ T∈S,μ T:=fun x S=>by
   by_cases hx:x∈S
   · rw[insert_eq_of_mem hx];linarith [hμ_nn x]
   · rw[sum_insert hx]
  have s1:=w {d} {{d,e},{a,c},{a,c,d},{a,d},{a,d,e},{c,d},{b,c,d},{b,d},{b,d,e}};have s2:=w {d,e} {{a,c},{a,c,d},{a,d},{a,d,e},{c,d},{b,c,d},{b,d},{b,d,e}};have s3:=w {a,c} {{a,c,d},{a,d},{a,d,e},{c,d},{b,c,d},{b,d},{b,d,e}};have s4:=w {a,c,d} {{a,d},{a,d,e},{c,d},{b,c,d},{b,d},{b,d,e}};have s5:=w {a,d} {{a,d,e},{c,d},{b,c,d},{b,d},{b,d,e}};have s6:=w {a,d,e} {{c,d},{b,c,d},{b,d},{b,d,e}};have s7:=w {c,d} {{b,c,d},{b,d},{b,d,e}};have s8:=w {b,c,d} {{b,d},{b,d,e}};have s9:=w {b,d} {{b,d,e}};have s10: ∑ T∈({{b,d,e}}:Finset (Finset α)),μ T=μ {b,d,e}:=sum_singleton _ _;dsimp only[P];linarith
 have hle_P: ∑ T∈V,μ T≤ ∑ T∈P,μ T:=Finset.sum_le_sum_of_subset_of_nonneg f fun T _ _ => hμ_nn T;linarith
def mk5 {α:Type*} [DecidableEq α] (a b c d e:α) (b1 b2 b3 b4 b5:Bool):Finset α:=
 (if b1=true then insert a else id) ((if b2=true then insert b else id)
 ((if b3=true then insert c else id) ((if b4=true then insert d else id)
 ((if b5=true then insert e else id) ∅))))
lemma z28 {α:Type*} [DecidableEq α] {a b c d e:α} {T:Finset α}
 (hT:T⊆{a,b,c,d,e}) :
 T=mk5 a b c d e (decide (a∈T)) (decide (b∈T)) (decide (c∈T)) (decide (d∈T)) (decide (e∈T)):=by
 have f:∀ (p:Bool) (u:α) (S:Finset α) (x:α),
  x∈(if p=true then insert u else id) S↔(p=true∧x=u)∨x∈S:=
  fun p u S x=>by cases p <;> simp
 ext x;simp only[mk5,f,notMem_empty,or_false];simp only[decide_eq_true_eq]
 constructor
 · intro hx
   have hm:x=a∨x=b∨x=c∨x=d∨x=e:=by simpa[or_assoc] using hT hx
   rcases hm with rfl | rfl | rfl | rfl | rfl
   · exact Or.inl ⟨hx,rfl⟩
   · exact Or.inr (Or.inl ⟨hx,rfl⟩)
   · exact Or.inr (Or.inr (Or.inl ⟨hx,rfl⟩))
   · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,rfl⟩)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx,rfl⟩)))
 · rintro (⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩) <;> exact h
lemma z29 {α:Type*} [DecidableEq α] {u v:α} {T:Finset α}
 (h:¬(({u,v}:Finset α)⊆T)):¬(u∈T∧v∈T):=fun ⟨hu,hv⟩=>
 h (by intro x hx;simp only[mem_insert,mem_singleton] at hx;exact hx.elim (· ▸ hu) (· ▸ hv))
lemma z2a {α:Type*} [DecidableEq α] {u v:α} {T:Finset α}
 (h:(({u,v}:Finset α)∩T).Nonempty):u∈T∨v∈T:=by
 rcases h with ⟨x,hx⟩;have ⟨h1,h2⟩:=mem_inter.mp hx;simp only[mem_insert,mem_singleton] at h1;exact h1.elim (· ▸ Or.inl h2) (· ▸ Or.inr h2)
lemma z2b {α:Type*} [DecidableEq α] {C:Finset α} {a b c d e:α}
 (h5:({a,b,c,d,e}:Finset α)=C) (μ:Finset α→ℚ) (hμ:∀ T,0≤μ T∧μ T≤1 / 2) :
 ∑ T∈C.powerset.filter (fun T=>
  ¬(({a,b}:Finset α)⊆T)∧(({c,d}:Finset α)∩T).Nonempty∧
  ¬(({c,e}:Finset α)⊆T)∧(({a,b}:Finset α)∩T).Nonempty),μ T≤4:=by
 let V:=C.powerset.filter fun T=>
  ¬(({a,b}:Finset α)⊆T)∧(({c,d}:Finset α)∩T).Nonempty∧
  ¬(({c,e}:Finset α)⊆T)∧(({a,b}:Finset α)∩T).Nonempty
 let P:Finset (Finset α):={
  {a,d},{a,d,e},{a,c},{a,c,d},
  {b,d},{b,d,e},{b,c},{b,c,d}
 }
 have f:V⊆P:=fun T hTV=>by
  have g:T⊆{a,b,c,d,e}:=h5.symm ▸ mem_powerset.mp (mem_filter.mp hTV).1;have ⟨hn1,hm1,hn2,hm2⟩:=(mem_filter.mp hTV).2;rw[z28 g];have h:∀ b1 b2 b3 b4 b5:Bool,
   ¬(b1=true∧b2=true)→(b3=true∨b4=true)→
   ¬(b3=true∧b5=true)→(b1=true∨b2=true)→
   mk5 a b c d e b1 b2 b3 b4 b5∈P:=by
   intro b1 b2 b3 b4 b5 k1 k2 k3 k4;cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp[mk5,P] at k1 k2 k3 k4 ⊢
  exact h _ _ _ _ _ (by simpa using z29 hn1) (by simpa using z2a hm1)
   (by simpa using z29 hn2) (by simpa using z2a hm2)
 have j:#P≤8:=by
  have k:∀ (x:Finset α) (S:Finset (Finset α)),#(insert x S)≤1+#S:=fun x S=>by
   have:=card_insert_le x S;omega
  have c1:=k {a,d} {{a,d,e},{a,c},{a,c,d},{b,d},{b,d,e},{b,c},{b,c,d}};have c2:=k {a,d,e} {{a,c},{a,c,d},{b,d},{b,d,e},{b,c},{b,c,d}};have c3:=k {a,c} {{a,c,d},{b,d},{b,d,e},{b,c},{b,c,d}};have c4:=k {a,c,d} {{b,d},{b,d,e},{b,c},{b,c,d}};have c5:=k {b,d} {{b,d,e},{b,c},{b,c,d}};have c6:=k {b,d,e} {{b,c},{b,c,d}};have c7:=k {b,c} {{b,c,d}};have c8:#({{b,c,d}}:Finset (Finset α))=1:=card_singleton _;dsimp only[P];omega
 calc ∑ T∈V,μ T≤ ∑ _T∈V,(1 / 2:ℚ):=sum_le_sum fun T _ => (hμ T).2
   _ = (#V:ℚ)*(1 / 2):=by simp
   _≤8*(1 / 2):=mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card f).trans j) (by norm_num)
   _ = 4:=by norm_num
lemma z2c {α:Type*} [DecidableEq α] {C:Finset α} {a b c d e:α}
 (h5:({a,b,c,d,e}:Finset α)=C)
 (had:a≠ d) (hae:a≠ e) (hbc:b≠ c) (hbe:b≠ e)
 (μ:Finset α→ℚ) (hμ_nn:∀ T,0≤μ T) (hμ_half:∀ T,μ T≤1 / 2)
 (hadj_le:∀ T T',T⊆C→ T' ⊆C→(∃ v∈C,(v∉T∧T' =insert v T)∨(v∈T∧T' =T.erase v))→μ T+μ T' ≤3 / 4) :
 ∑ T∈C.powerset.filter (fun T=>
  ¬(({a,b}:Finset α)⊆T)∧(({c,d}:Finset α)∩T).Nonempty∧
  ¬(({a,c}:Finset α)⊆T)∧(({b,e}:Finset α)∩T).Nonempty∧
  ¬(({b,d}:Finset α)⊆T)∧(({a,e}:Finset α)∩T).Nonempty),μ T≤2:=by
 let V:=C.powerset.filter fun T=>
  ¬(({a,b}:Finset α)⊆T)∧(({c,d}:Finset α)∩T).Nonempty∧
  ¬(({a,c}:Finset α)⊆T)∧(({b,e}:Finset α)∩T).Nonempty∧
  ¬(({b,d}:Finset α)⊆T)∧(({a,e}:Finset α)∩T).Nonempty
 let P:Finset (Finset α):={{d,e},{a,d,e},{c,e},{b,c,e},{c,d,e}}
 have f:V⊆P:=fun T hTV=>by
  have g:T⊆{a,b,c,d,e}:=h5.symm ▸ mem_powerset.mp (mem_filter.mp hTV).1;have ⟨hn1,hm1,hn2,hm2,hn3,hm3⟩:=(mem_filter.mp hTV).2;rw[z28 g];have h:∀ b1 b2 b3 b4 b5:Bool,
   ¬(b1=true∧b2=true)→(b3=true∨b4=true)→
   ¬(b1=true∧b3=true)→(b2=true∨b5=true)→
   ¬(b2=true∧b4=true)→(b1=true∨b5=true)→
   mk5 a b c d e b1 b2 b3 b4 b5∈P:=by
   intro b1 b2 b3 b4 b5 k1 k2 k3 k4 k5 k6;cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp[mk5,P] at k1 k2 k3 k4 k5 k6 ⊢
  exact h _ _ _ _ _ (by simpa using z29 hn1) (by simpa using z2a hm1)
   (by simpa using z29 hn2) (by simpa using z2a hm2)
   (by simpa using z29 hn3) (by simpa using z2a hm3)
 have j:∀ x∈({a,b,c,d,e}:Finset α),x∈C:=fun x hx=>h5 ▸ hx;have k:∀ S:Finset α,S⊆{a,b,c,d,e}→ S⊆C:=fun S hS=>h5 ▸ hS
 have h1:=hadj_le {d,e} {a,d,e} (k _ (by intro x hx;simp at hx ⊢;tauto)) (k _ (by intro x hx;simp at hx ⊢;tauto))
  ⟨a,j a (by simp),Or.inl ⟨by simp[had,hae],rfl⟩⟩
 have h2:=hadj_le {c,e} {b,c,e} (k _ (by intro x hx;simp at hx ⊢;tauto)) (k _ (by intro x hx;simp at hx ⊢;tauto))
  ⟨b,j b (by simp),Or.inl ⟨by simp[hbc,hbe],rfl⟩⟩
 have h3:=hμ_half {c,d,e}
 have l:∀ (x:Finset α) (S:Finset (Finset α)),∑ T∈insert x S,μ T≤μ x+ ∑ T∈S,μ T:=fun x S=>by
  by_cases hx:x∈S
  · rw[insert_eq_of_mem hx];linarith [hμ_nn x]
  · rw[sum_insert hx]
 have s1:=l {d,e} {{a,d,e},{c,e},{b,c,e},{c,d,e}};have s2:=l {a,d,e} {{c,e},{b,c,e},{c,d,e}};have s3:=l {c,e} {{b,c,e},{c,d,e}};have s4:=l {b,c,e} {{c,d,e}};have s5: ∑ T∈({{c,d,e}}:Finset (Finset α)),μ T=μ {c,d,e}:=sum_singleton _ _;have m: ∑ T∈V,μ T≤ ∑ T∈P,μ T:=Finset.sum_le_sum_of_subset_of_nonneg f fun T _ _ => hμ_nn T;dsimp only[P] at m;linarith
lemma z2d {α:Type*} [DecidableEq α] {C:Finset α} {a b c d e:α}
 (h5:({a,b,c,d,e}:Finset α)=C) (μ:Finset α→ℚ) (hμ:∀ T,0≤μ T∧μ T≤1 / 2) :
 ∑ T∈C.powerset.filter (fun T=>
  ¬(({a,b}:Finset α)⊆T)∧(({c,d}:Finset α)∩T).Nonempty∧
  ¬(({a,c}:Finset α)⊆T)∧(({b,e}:Finset α)∩T).Nonempty∧
  ¬(({d,e}:Finset α)⊆T)∧(({a,b}:Finset α)∩T).Nonempty),μ T≤2:=by
 let V:=C.powerset.filter fun T=>
  ¬(({a,b}:Finset α)⊆T)∧(({c,d}:Finset α)∩T).Nonempty∧
  ¬(({a,c}:Finset α)⊆T)∧(({b,e}:Finset α)∩T).Nonempty∧
  ¬(({d,e}:Finset α)⊆T)∧(({a,b}:Finset α)∩T).Nonempty
 let P:Finset (Finset α):={{b,d},{b,c},{b,c,d},{b,c,e}}
 have f:V⊆P:=fun T hTV=>by
  have g:T⊆{a,b,c,d,e}:=h5.symm ▸ mem_powerset.mp (mem_filter.mp hTV).1;have ⟨hn1,hm1,hn2,hm2,hn3,hm3⟩:=(mem_filter.mp hTV).2;rw[z28 g];have h:∀ b1 b2 b3 b4 b5:Bool,
   ¬(b1=true∧b2=true)→(b3=true∨b4=true)→
   ¬(b1=true∧b3=true)→(b2=true∨b5=true)→
   ¬(b4=true∧b5=true)→(b1=true∨b2=true)→
   mk5 a b c d e b1 b2 b3 b4 b5∈P:=by
   intro b1 b2 b3 b4 b5 k1 k2 k3 k4 k5 k6;cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp[mk5,P] at k1 k2 k3 k4 k5 k6 ⊢
  exact h _ _ _ _ _ (by simpa using z29 hn1) (by simpa using z2a hm1)
   (by simpa using z29 hn2) (by simpa using z2a hm2)
   (by simpa using z29 hn3) (by simpa using z2a hm3)
 have j:#P≤4:=by
  have k:∀ (x:Finset α) (S:Finset (Finset α)),#(insert x S)≤1+#S:=fun x S=>by
   have:=card_insert_le x S;omega
  have c1:=k {b,d} {{b,c},{b,c,d},{b,c,e}};have c2:=k {b,c} {{b,c,d},{b,c,e}};have c3:=k {b,c,d} {{b,c,e}};have c4:#({{b,c,e}}:Finset (Finset α))=1:=card_singleton _;dsimp only[P];omega
 calc ∑ T∈V,μ T≤ ∑ _T∈V,(1 / 2:ℚ):=sum_le_sum fun T _ => (hμ T).2
   _ = (#V:ℚ)*(1 / 2):=by simp
   _≤4*(1 / 2):=mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card f).trans j) (by norm_num)
   _ = 2:=by norm_num
set_option maxHeartbeats 800000 in
lemma z2e {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hfh:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1)
 (hR2_ge2:2≤#(F.filter fun r=>#r.1=2))
 (hR2_le3:#(F.filter fun r=>#r.1=2)≤3)
 (hC5:#((F.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)=5) :
 ∑ r∈F,z5 r≤1 / 4:=by
 have f:∀ (F':Finset (SRow (ZMod N))) (δ':ZMod N),
  (∀ r∈F',r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→ z4 F' →
  (∀ r∈F',∑ x∈r.1,x - ∑ x∈r.2,x=δ')→
  (∀ r∈F',#r.1=#r.2∧2≤#r.1)→
  ∀ (r1 r2:SRow (ZMod N)) (a b c d e:ZMod N),
   F'.filter (fun r=>#r.1=2)={r1,r2}→ r1≠ r2→
   r1=({a,b},{c,d})→(r2=({c,e},{a,d})∨r2=({c,e},{a,b}))→
   ({a,b,c,d,e}:Finset (ZMod N))=(F'.filter fun r=>#r.1=2).biUnion (fun r=>r.1∪r.2)→
   #((F'.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)=5→
   ∑ r∈F',z5 r≤1 / 4:=by
  intro F' δ' hsub' hcr' hdisp' hbal' r1 r2 a b c d e hReq hne12 hr1 hr2 h5 hC5'
  let R2:=F'.filter fun r=>#r.1=2
  let C:=R2.biUnion fun r=>r.1∪r.2
  have g:R2⊆F':=filter_subset _ _;have j:C⊆E:=biUnion_subset.mpr fun r hr=>
   union_subset (hsub' r (g hr)).1 (hsub' r (g hr)).2.1
  have k:∀ r∈R2,#r.1=2∧#r.2=2:=fun r hr=>
   ⟨(mem_filter.mp hr).2,(hbal' r (g hr)).1.symm.trans (mem_filter.mp hr).2⟩
  have l:∀ r∈F',#r.1=#r.2∧(r∈F' \R2→3≤#r.1):=fun r hr=>
   ⟨(hbal' r hr).1,fun hs=>by
    have h2:#r.1≠2:=fun h=>(mem_sdiff.mp hs).2 (mem_filter.mpr ⟨hr,h⟩)
    have:=(hbal' r hr).2;omega⟩
  have m:=z18 j g hsub' hcr'
   (fun r hr=>⟨fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_left _ hx⟩,
    fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_right _ hx⟩⟩)
   (fun r hr=>⟨card_pos.mp (by rw[(k r hr).1];norm_num),
    card_pos.mp (by rw[(k r hr).2];norm_num)⟩)
  dsimp only at m
  let V:=C.powerset.filter fun T=>∀ r∈R2,¬(r.1⊆T)∧(r.2∩T).Nonempty
  let μ:Finset (ZMod N)→ℚ:=fun T=>
   ∑ s∈(((F' \R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C)),z5 s
  have hμ_nn:∀ T,0≤μ T:=fun T=>sum_nonneg fun s _ => by unfold z5;positivity
  have hμ_half:∀ T∈V,μ T≤1 / 2:=fun T hTV=>by
   let resT:=((F' \R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C)
   have n:∀ s∈resT,1≤#s.1+#s.2:=fun s hs=>by
    rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have w:=(mem_sdiff.mp (mem_filter.mp hr).1).1
    have hsc:#(r.1\C)+#(r.2\C)+#(r.1∩C)+#(r.2∩C)=#r.1+#r.2:=by
     have:=Finset.card_sdiff_add_card_inter r.1 C;have:=Finset.card_sdiff_add_card_inter r.2 C;omega
    have hg:#(r.1∩C)+#(r.2∩C)≤5:=by
     have hd:Disjoint (r.1∩C) (r.2∩C):=Disjoint.mono inter_subset_left inter_subset_left (hsub' r w).2.2;rw[← card_union_of_disjoint hd];exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hC5'.le
    have:=(l r w).1;have:=(l r w).2 (mem_filter.mp hr).1;dsimp only;omega
   by_cases hfv:∃ s0∈resT,s0.1=∅∨s0.2=∅
   · rcases hfv with ⟨s0,hs0,he⟩;have hh:resT={s0}:=z1b (m.1 T hTV).2 hs0 he;change ∑ s∈resT,z5 s≤1 / 2;rw[hh,sum_singleton]
     exact (z1e (n s0 hs0)).trans (by norm_num)
   · push Not at hfv;exact z15 (m.1 T hTV).1 hfv (m.1 T hTV).2
  have hi:#R2=2:=by change #(F'.filter fun r=>#r.1=2)=2;rw[hReq,Finset.card_pair hne12]
  have hj: ∑ r∈R2,z5 r=2 / 16:=by
   rw[sum_congr rfl fun r hr=>z19 (k r hr).1 (k r hr).2,sum_const,nsmul_eq_mul,hi];norm_num
  have hk:(2:ℚ)^(-(#C:ℤ))=1 / 32:=by rw[hC5'];norm_num
  have hl:r1∈R2:=by change r1∈F'.filter fun r=>#r.1=2;rw[hReq];simp
  have ht:r2∈R2:=by change r2∈F'.filter fun r=>#r.1=2;rw[hReq];simp
  have hw:a≠ b∧a≠ c∧a≠ d∧a≠ e∧b≠ c∧b≠ d∧b≠ e∧c≠ d∧c≠ e∧d≠ e:=by
   have haa:#({a,b,c,d,e}:Finset (ZMod N))=5:=h5.symm ▸ hC5'
   have hnd:∀ x:ZMod N,∀ S:Finset (ZMod N),#(insert x S)=#S+1→ x∉S:=fun x S h hx=>by
    rw[insert_eq_of_mem hx] at h;omega
   have c1:#({a,b,c,d,e}:Finset (ZMod N))≤#({b,c,d,e}:Finset (ZMod N))+1:=card_insert_le _ _;have c2:#({b,c,d,e}:Finset (ZMod N))≤#({c,d,e}:Finset (ZMod N))+1:=card_insert_le _ _;have c3:#({c,d,e}:Finset (ZMod N))≤#({d,e}:Finset (ZMod N))+1:=card_insert_le _ _;have c4:#({d,e}:Finset (ZMod N))≤#({e}:Finset (ZMod N))+1:=card_insert_le _ _;have c5:#({e}:Finset (ZMod N))=1:=card_singleton e
   have hna:a∉({b,c,d,e}:Finset (ZMod N)):=hnd a _ (by omega)
   have hnb:b∉({c,d,e}:Finset (ZMod N)):=hnd b _ (by omega)
   have hnc:c∉({d,e}:Finset (ZMod N)):=hnd c _ (by omega)
   have hde:d≠ e:=fun h=>by
    have h2:#({d,e}:Finset (ZMod N))=2:=by omega
    rw[h,Finset.pair_eq_singleton,card_singleton] at h2;omega
   simp only[mem_insert,mem_singleton,not_or] at hna hnb hnc;exact ⟨hna.1,hna.2.1,hna.2.2.1,hna.2.2.2,hnb.1,hnb.2.1,hnb.2.2,hnc.1,hnc.2,hde⟩
  have hai: ∑ r∈F',z5 r=2 / 16+(1 / 32)* ∑ T∈V,μ T:=by
   have:=m.2;rw[hj,hk] at this;exact this
  rcases hr2 with hr2_1 | hr2_2
  · have haj:V=C.powerset.filter (fun T=>
     ¬(({a,b}:Finset (ZMod N))⊆T)∧(({c,d}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({c,e}:Finset (ZMod N))⊆T)∧(({a,d}:Finset (ZMod N))∩T).Nonempty):=by
     ext T;simp only[V,mem_filter];constructor
     · rintro ⟨hT,hc⟩;have hc1:=hc r1 hl;have hc2:=hc r2 ht;rw[hr1] at hc1;rw[hr2_1] at hc2;exact ⟨hT,hc1.1,hc1.2,hc2.1,hc2.2⟩
     · rintro ⟨hT,p1,p2,p3,p4⟩;refine ⟨hT,fun r hr=>?_⟩
       have hrc:r=r1∨r=r2:=by change r∈F'.filter fun r=>#r.1=2 at hr;rw[hReq] at hr;simpa using hr
       rcases hrc with rfl | rfl
       · rw[hr1];exact ⟨p1,p2⟩
       · rw[hr2_1];exact ⟨p3,p4⟩
    let μ':Finset (ZMod N)→ℚ:=fun T=>if T∈V then μ T else 0
    have hμ'_nn:∀ T,0≤μ' T:=fun T=>by dsimp[μ'];split_ifs;exact hμ_nn T;rfl
    have hμ'_adj:∀ T T',T⊆C→ T' ⊆C→(∃ v∈C,(v∉T∧T' =insert v T)∨(v∈T∧T' =T.erase v))→μ' T+μ' T' ≤3 / 4:=by
     intro T T' hTC hT'C hadj;dsimp[μ'];by_cases h1:T∈V <;> by_cases h2:T' ∈V
     · rw[if_pos h1,if_pos h2];have han:∀ r∈F' \R2,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2:=fun r hr=>hsub' r (mem_sdiff.mp hr).1;have hao:z4 (F' \R2):=fun x hx y hy n=>hcr' x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 n;have hap:∀ r∈F' \R2,∑ x∈r.1,x - ∑ x∈r.2,x=δ':=fun r hr=>hdisp' r (mem_sdiff.mp hr).1;have haq:∀ r∈F' \R2,#r.1=#r.2∧3≤#r.1:=fun r hr=>⟨(l r (mem_sdiff.mp hr).1).1,(l r (mem_sdiff.mp hr).1).2 hr⟩;have hb:=z21 hEA hA hinj j hC5' (F:=F' \R2) (R2:=∅) (empty_subset _)
        han hao hap haq hTC hT'C hadj
       simp only[sdiff_empty] at hb;exact hb (m.1 T h1).1 (m.1 T h1).2 (m.1 T' h2).1 (m.1 T' h2).2
     · rw[if_pos h1,if_neg h2];linarith [hμ_half T h1]
     · rw[if_neg h1,if_pos h2];linarith [hμ_half T' h2]
     · rw[if_neg h1,if_neg h2];norm_num
    have har: ∑ T∈V,μ T= ∑ T∈V,μ' T:=sum_congr rfl fun T hT=>by simp[μ',hT]
    have hle:=z27 h5 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1
     hw.2.2.2.2.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1
     hw.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2 μ' hμ'_nn hμ'_adj
    rw[← haj,← har] at hle;linarith
  · have haj:V=C.powerset.filter (fun T=>
     ¬(({a,b}:Finset (ZMod N))⊆T)∧(({c,d}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({c,e}:Finset (ZMod N))⊆T)∧(({a,b}:Finset (ZMod N))∩T).Nonempty):=by
     ext T;simp only[V,mem_filter];constructor
     · rintro ⟨hT,hc⟩;have hc1:=hc r1 hl;have hc2:=hc r2 ht;rw[hr1] at hc1;rw[hr2_2] at hc2;exact ⟨hT,hc1.1,hc1.2,hc2.1,hc2.2⟩
     · rintro ⟨hT,p1,p2,p3,p4⟩;refine ⟨hT,fun r hr=>?_⟩
       have hrc:r=r1∨r=r2:=by change r∈F'.filter fun r=>#r.1=2 at hr;rw[hReq] at hr;simpa using hr
       rcases hrc with rfl | rfl
       · rw[hr1];exact ⟨p1,p2⟩
       · rw[hr2_2];exact ⟨p3,p4⟩
    let μ':Finset (ZMod N)→ℚ:=fun T=>if T∈V then μ T else 0
    have hμ':∀ T,0≤μ' T∧μ' T≤1 / 2:=fun T=>by
     dsimp[μ'];split_ifs with h;exact ⟨hμ_nn T,hμ_half T h⟩;norm_num
    have har: ∑ T∈V,μ T= ∑ T∈V,μ' T:=sum_congr rfl fun T hT=>by simp[μ',hT]
    have hle:=z2b h5 μ' hμ';rw[← haj,← har] at hle;linarith
 have hat:∀ (F':Finset (SRow (ZMod N))) (δ':ZMod N),
  (∀ r∈F',r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→ z4 F' →
  (∀ r∈F',∑ x∈r.1,x - ∑ x∈r.2,x=δ')→
  (∀ r∈F',#r.1=#r.2∧2≤#r.1)→
  ∀ (r1 r2 r3:SRow (ZMod N)) (a b c d e:ZMod N),
   F'.filter (fun r=>#r.1=2)={r1,r2,r3}→ r1≠ r2→ r1≠ r3→ r2≠ r3→
   r1=({a,b},{c,d})→ r2=({a,c},{b,e})→(r3=({b,d},{a,e})∨r3=({d,e},{a,b}))→
   ({a,b,c,d,e}:Finset (ZMod N))=(F'.filter fun r=>#r.1=2).biUnion (fun r=>r.1∪r.2)→
   #((F'.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)=5→
   ∑ r∈F',z5 r≤1 / 4:=by
  intro F' δ' hsub' hcr' hdisp' hbal' r1 r2 r3 a b c d e hReq h12 h13 h23 hr1 hr2 hr3 h5 hC5'
  let R2:=F'.filter fun r=>#r.1=2
  let C:=R2.biUnion fun r=>r.1∪r.2
  have g:R2⊆F':=filter_subset _ _;have j:C⊆E:=biUnion_subset.mpr fun r hr=>
   union_subset (hsub' r (g hr)).1 (hsub' r (g hr)).2.1
  have k:∀ r∈R2,#r.1=2∧#r.2=2:=fun r hr=>
   ⟨(mem_filter.mp hr).2,(hbal' r (g hr)).1.symm.trans (mem_filter.mp hr).2⟩
  have l:∀ r∈F',#r.1=#r.2∧(r∈F' \R2→3≤#r.1):=fun r hr=>
   ⟨(hbal' r hr).1,fun hs=>by
    have h2:#r.1≠2:=fun h=>(mem_sdiff.mp hs).2 (mem_filter.mpr ⟨hr,h⟩)
    have:=(hbal' r hr).2;omega⟩
  have m:=z18 j g hsub' hcr'
   (fun r hr=>⟨fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_left _ hx⟩,
    fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_right _ hx⟩⟩)
   (fun r hr=>⟨card_pos.mp (by rw[(k r hr).1];norm_num),
    card_pos.mp (by rw[(k r hr).2];norm_num)⟩)
  dsimp only at m
  let V:=C.powerset.filter fun T=>∀ r∈R2,¬(r.1⊆T)∧(r.2∩T).Nonempty
  let μ:Finset (ZMod N)→ℚ:=fun T=>
   ∑ s∈(((F' \R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C)),z5 s
  have hμ_nn:∀ T,0≤μ T:=fun T=>sum_nonneg fun s _ => by unfold z5;positivity
  have hμ_half:∀ T∈V,μ T≤1 / 2:=fun T hTV=>by
   let resT:=((F' \R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C)
   have n:∀ s∈resT,1≤#s.1+#s.2:=fun s hs=>by
    rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have w:=(mem_sdiff.mp (mem_filter.mp hr).1).1
    have hsc:#(r.1\C)+#(r.2\C)+#(r.1∩C)+#(r.2∩C)=#r.1+#r.2:=by
     have:=Finset.card_sdiff_add_card_inter r.1 C;have:=Finset.card_sdiff_add_card_inter r.2 C;omega
    have hg:#(r.1∩C)+#(r.2∩C)≤5:=by
     have hd:Disjoint (r.1∩C) (r.2∩C):=Disjoint.mono inter_subset_left inter_subset_left (hsub' r w).2.2;rw[← card_union_of_disjoint hd];exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hC5'.le
    have:=(l r w).1;have:=(l r w).2 (mem_filter.mp hr).1;dsimp only;omega
   by_cases hfv:∃ s0∈resT,s0.1=∅∨s0.2=∅
   · rcases hfv with ⟨s0,hs0,he⟩;have hh:resT={s0}:=z1b (m.1 T hTV).2 hs0 he;change ∑ s∈resT,z5 s≤1 / 2;rw[hh,sum_singleton]
     exact (z1e (n s0 hs0)).trans (by norm_num)
   · push Not at hfv;exact z15 (m.1 T hTV).1 hfv (m.1 T hTV).2
  have hi:#R2=3:=by
   change #(F'.filter fun r=>#r.1=2)=3;rw[hReq]
   rw[card_insert_of_notMem (by simp[h12,h13]),Finset.card_pair h23]
  have hj: ∑ r∈R2,z5 r=3 / 16:=by
   rw[sum_congr rfl fun r hr=>z19 (k r hr).1 (k r hr).2,sum_const,nsmul_eq_mul,hi];norm_num
  have hk:(2:ℚ)^(-(#C:ℤ))=1 / 32:=by rw[hC5'];norm_num
  have hl:r1∈R2:=by change r1∈F'.filter fun r=>#r.1=2;rw[hReq];simp
  have ht:r2∈R2:=by change r2∈F'.filter fun r=>#r.1=2;rw[hReq];simp
  have hau:r3∈R2:=by change r3∈F'.filter fun r=>#r.1=2;rw[hReq];simp
  have hai: ∑ r∈F',z5 r=3 / 16+(1 / 32)* ∑ T∈V,μ T:=by
   have:=m.2;rw[hj,hk] at this;exact this
  have hw:a≠ d∧a≠ e∧b≠ c∧b≠ e:=by
   have haa:#({a,b,c,d,e}:Finset (ZMod N))=5:=h5.symm ▸ hC5'
   have hnd:∀ x:ZMod N,∀ S:Finset (ZMod N),#(insert x S)=#S+1→ x∉S:=fun x S h hx=>by
    rw[insert_eq_of_mem hx] at h;omega
   have c1:=card_insert_le a ({b,c,d,e}:Finset (ZMod N));have c2:=card_insert_le b ({c,d,e}:Finset (ZMod N));have c3:=card_insert_le c ({d,e}:Finset (ZMod N));have c4:=card_insert_le d ({e}:Finset (ZMod N));have c5:=card_singleton e
   have hna:a∉({b,c,d,e}:Finset (ZMod N)):=hnd a _ (by omega)
   have hnb:b∉({c,d,e}:Finset (ZMod N)):=hnd b _ (by omega)
   simp only[mem_insert,mem_singleton,not_or] at hna hnb;exact ⟨hna.2.2.1,hna.2.2.2,hnb.1,hnb.2.2⟩
  rcases hr3 with hr3_1 | hr3_2
  · have haj:V=C.powerset.filter (fun T=>
     ¬(({a,b}:Finset (ZMod N))⊆T)∧(({c,d}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({a,c}:Finset (ZMod N))⊆T)∧(({b,e}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({b,d}:Finset (ZMod N))⊆T)∧(({a,e}:Finset (ZMod N))∩T).Nonempty):=by
     ext T;simp only[V,mem_filter];constructor
     · rintro ⟨hT,hc⟩;have hc1:=hc r1 hl;have hc2:=hc r2 ht;have hc3:=hc r3 hau;rw[hr1] at hc1;rw[hr2] at hc2;rw[hr3_1] at hc3;exact ⟨hT,hc1.1,hc1.2,hc2.1,hc2.2,hc3.1,hc3.2⟩
     · rintro ⟨hT,p1,p2,p3,p4,p5,p6⟩;refine ⟨hT,fun r hr=>?_⟩
       have hrc:r=r1∨r=r2∨r=r3:=by change r∈F'.filter fun r=>#r.1=2 at hr;rw[hReq] at hr;simpa using hr
       rcases hrc with rfl | rfl | rfl
       · rw[hr1];exact ⟨p1,p2⟩
       · rw[hr2];exact ⟨p3,p4⟩
       · rw[hr3_1];exact ⟨p5,p6⟩
    let μ':Finset (ZMod N)→ℚ:=fun T=>if T∈V then μ T else 0
    have hμ'_nn:∀ T,0≤μ' T:=fun T=>by dsimp[μ'];split_ifs;exact hμ_nn T;rfl
    have hμ'_half:∀ T,μ' T≤1 / 2:=fun T=>by dsimp[μ'];split_ifs with h;exact hμ_half T h;norm_num
    have hμ'_adj:∀ T T',T⊆C→ T' ⊆C→(∃ v∈C,(v∉T∧T' =insert v T)∨(v∈T∧T' =T.erase v))→μ' T+μ' T' ≤3 / 4:=by
     intro T T' hTC hT'C hadj;dsimp[μ'];by_cases h1:T∈V <;> by_cases h2:T' ∈V
     · rw[if_pos h1,if_pos h2];have han:∀ r∈F' \R2,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2:=fun r hr=>hsub' r (mem_sdiff.mp hr).1;have hao:z4 (F' \R2):=fun x hx y hy n=>hcr' x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 n;have hap:∀ r∈F' \R2,∑ x∈r.1,x - ∑ x∈r.2,x=δ':=fun r hr=>hdisp' r (mem_sdiff.mp hr).1;have haq:∀ r∈F' \R2,#r.1=#r.2∧3≤#r.1:=fun r hr=>⟨(l r (mem_sdiff.mp hr).1).1,(l r (mem_sdiff.mp hr).1).2 hr⟩;have hb:=z21 hEA hA hinj j hC5' (F:=F' \R2) (R2:=∅) (empty_subset _)
        han hao hap haq hTC hT'C hadj
       simp only[sdiff_empty] at hb;exact hb (m.1 T h1).1 (m.1 T h1).2 (m.1 T' h2).1 (m.1 T' h2).2
     · rw[if_pos h1,if_neg h2];linarith [hμ_half T h1]
     · rw[if_neg h1,if_pos h2];linarith [hμ_half T' h2]
     · rw[if_neg h1,if_neg h2];norm_num
    have har: ∑ T∈V,μ T= ∑ T∈V,μ' T:=sum_congr rfl fun T hT=>by simp[μ',hT]
    have hle:=z2c h5 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 μ' hμ'_nn hμ'_half hμ'_adj;rw[← haj,← har] at hle;linarith
  · have haj:V=C.powerset.filter (fun T=>
     ¬(({a,b}:Finset (ZMod N))⊆T)∧(({c,d}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({a,c}:Finset (ZMod N))⊆T)∧(({b,e}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({d,e}:Finset (ZMod N))⊆T)∧(({a,b}:Finset (ZMod N))∩T).Nonempty):=by
     ext T;simp only[V,mem_filter];constructor
     · rintro ⟨hT,hc⟩;have hc1:=hc r1 hl;have hc2:=hc r2 ht;have hc3:=hc r3 hau;rw[hr1] at hc1;rw[hr2] at hc2;rw[hr3_2] at hc3;exact ⟨hT,hc1.1,hc1.2,hc2.1,hc2.2,hc3.1,hc3.2⟩
     · rintro ⟨hT,p1,p2,p3,p4,p5,p6⟩;refine ⟨hT,fun r hr=>?_⟩
       have hrc:r=r1∨r=r2∨r=r3:=by change r∈F'.filter fun r=>#r.1=2 at hr;rw[hReq] at hr;simpa using hr
       rcases hrc with rfl | rfl | rfl
       · rw[hr1];exact ⟨p1,p2⟩
       · rw[hr2];exact ⟨p3,p4⟩
       · rw[hr3_2];exact ⟨p5,p6⟩
    let μ':Finset (ZMod N)→ℚ:=fun T=>if T∈V then μ T else 0
    have hμ':∀ T,0≤μ' T∧μ' T≤1 / 2:=fun T=>by
     dsimp[μ'];split_ifs with h;exact ⟨hμ_nn T,hμ_half T h⟩;norm_num
    have har: ∑ T∈V,μ T= ∑ T∈V,μ' T:=sum_congr rfl fun T hT=>by simp[μ',hT]
    have hle:=z2d h5 μ' hμ';rw[← haj,← har] at hle;linarith
 let R2:=F.filter fun r=>#r.1=2
 let C:=R2.biUnion fun r=>r.1∪r.2
 have g:R2⊆F:=filter_subset _ _;have k:∀ r∈R2,#r.1=2∧#r.2=2:=fun r hr=>
  ⟨(mem_filter.mp hr).2,(hbal r (g hr)).1.symm.trans (mem_filter.mp hr).2⟩
 have haw:#R2=2∨#R2=3:=by
  have hge:2≤#R2:=hR2_ge2;have hle:#R2≤3:=hR2_le3;omega
 rcases haw with hj2 | hj3
 · rcases card_eq_two.mp hj2 with ⟨r1,r2,h12,hReq⟩
   have hl:r1∈R2:=by rw[hReq];simp
   have ht:r2∈R2:=by rw[hReq];simp
   have hax:C=(r1.1∪r1.2)∪(r2.1∪r2.2):=by
    ext x;simp only[C,mem_biUnion,mem_union]
    constructor
    · rintro ⟨r,hr,hx⟩
      have hrc:r=r1∨r=r2:=by have hr':r∈R2:=hr;rw[hReq] at hr';simpa using hr'
      exact hrc.elim (fun h=>Or.inl (h ▸ hx)) (fun h=>Or.inr (h ▸ hx))
    · rintro (h | h);exact ⟨r1,hl,h⟩;exact ⟨r2,ht,h⟩
   have h1u:#(r1.1∪r1.2)=4:=by
    rw[card_union_of_disjoint (hfh r1 (g hl)).2.2,(k r1 hl).1,(k r1 hl).2]
   have hbb:#((r2.1∪r2.2)\(r1.1∪r1.2))=1:=by
    have hd:Disjoint (r1.1∪r1.2) ((r2.1∪r2.2)\(r1.1∪r1.2)):=
     disjoint_left.mpr fun _ h1 h2=>(mem_sdiff.mp h2).2 h1
    have hu:=card_union_of_disjoint hd;rw[Finset.union_sdiff_self_eq_union,← hax,hC5,h1u] at hu;omega
   rcases card_eq_one.mp hbb with ⟨e,he_eq⟩;have hbd:=mem_sdiff.mp (he_eq ▸ Finset.mem_singleton_self e);have hbe:∀ (F':Finset (SRow (ZMod N))) (δ':ZMod N) (r1' r2':SRow (ZMod N)),
    (∀ r∈F',r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→ z4 F' →
    (∀ r∈F',∑ x∈r.1,x - ∑ x∈r.2,x=δ')→(∀ r∈F',#r.1=#r.2∧2≤#r.1)→
    F'.filter (fun r=>#r.1=2)={r1',r2'}→ r1' ≠ r2' →
    e∈r2'.1→ e∉r1'.1∪r1'.2→
    #((F'.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)=5→
    ∑ r∈F',z5 r≤1 / 4:=by
    intro F' δ' r1' r2' hsub' hcr' hdisp' hbal' hReq' h12' he2 he1 hC5'
    have h1R:r1' ∈F'.filter fun r=>#r.1=2:=by rw[hReq'];simp
    have h2R:r2' ∈F'.filter fun r=>#r.1=2:=by rw[hReq'];simp
    have h1F:=(mem_filter.mp h1R).1;have h2F:=(mem_filter.mp h2R).1;have h1p:=(mem_filter.mp h1R).2;have h1q:=(hbal' r1' h1F).1.symm.trans h1p;have h2p:=(mem_filter.mp h2R).2;have h2q:=(hbal' r2' h2F).1.symm.trans h2p
    have hC':(F'.filter fun r=>#r.1=2).biUnion (fun r=>r.1∪r.2)=(r1'.1∪r1'.2)∪(r2'.1∪r2'.2):=by
     ext x;simp only[mem_biUnion,mem_union]
     constructor
     · rintro ⟨r,hr,hx⟩;rcases (by rw[hReq'] at hr;simpa using hr:r=r1' ∨r=r2') with rfl | rfl;exact Or.inl hx;exact Or.inr hx
     · rintro (h | h);exact ⟨r1',h1R,h⟩;exact ⟨r2',h2R,h⟩
    have h1u':#(r1'.1∪r1'.2)=4:=by rw[card_union_of_disjoint (hsub' r1' h1F).2.2,h1p,h1q]
    have hbp:(r2'.1∪r2'.2)\(r1'.1∪r1'.2)={e}:=by
     have hcd:#((r2'.1∪r2'.2)\(r1'.1∪r1'.2))=1:=by
      have hd:Disjoint (r1'.1∪r1'.2) ((r2'.1∪r2'.2)\(r1'.1∪r1'.2)):=
       disjoint_left.mpr fun _ h1 h2=>(mem_sdiff.mp h2).2 h1
      have hu:=card_union_of_disjoint hd;rw[Finset.union_sdiff_self_eq_union,← hC',hC5',h1u'] at hu;omega
     exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨Finset.mem_union_left _ he2,he1⟩))
      (by rw[hcd,card_singleton])).symm
    rcases (hcr' r2' h2F r1' h1F h12'.symm).1 with ⟨c,hc⟩;have ⟨hc2,hc1⟩:=mem_inter.mp hc;rcases z25 h1q hc1 with ⟨d,hdc,h12_eq⟩;rcases (hcr' r1' h1F r2' h2F h12').1 with ⟨a,ha⟩;have ⟨ha1,ha2⟩:=mem_inter.mp ha;rcases z25 h1p ha1 with ⟨b,hba,h11_eq⟩;have hce:c≠ e:=fun h=>he1 (Finset.mem_union_right _ (h ▸ hc1));have hbs:r2'.1={c,e}:=(eq_of_subset_of_card_le
     (fun x hx=>by simp only[mem_insert,mem_singleton] at hx;exact hx.elim (· ▸ hc2) (· ▸ he2))
     (by rw[h2p,Finset.card_pair hce])).symm
    rcases z25 h2q ha2 with ⟨x,hxa,h22_eq⟩
    have hx2:x∈r2'.2:=by rw[h22_eq];simp
    have hx1:x∈r1'.1∪r1'.2:=by
     by_contra hn;have:x∈(r2'.1∪r2'.2)\(r1'.1∪r1'.2):=mem_sdiff.mpr ⟨Finset.mem_union_right _ hx2,hn⟩
     rw[hbp,mem_singleton] at this;exact disjoint_left.mp (hsub' r2' h2F).2.2 he2 (this ▸ hx2)
    have hbv:x=d∨x=b:=by
     rw[h11_eq,h12_eq] at hx1;simp only[mem_union,mem_insert,mem_singleton] at hx1;rcases hx1 with (rfl | rfl) | (rfl | rfl)
     · exact absurd rfl hxa
     · exact Or.inr rfl
     · exact absurd (by rw[hbs];simp:x∈r2'.1) (disjoint_right.mp (hsub' r2' h2F).2.2 hx2)
     · exact Or.inl rfl
    have h5':({a,b,c,d,e}:Finset (ZMod N))=(F'.filter fun r=>#r.1=2).biUnion (fun r=>r.1∪r.2):=by
     rw[hC',h11_eq,h12_eq,hbs,h22_eq];ext z;simp only[mem_union,mem_insert,mem_singleton];rcases hbv with rfl | rfl <;> tauto
    have hbx:r2' =({c,e},{a,d})∨r2' =({c,e},{a,b}):=
     hbv.elim (fun h=>Or.inl (Prod.ext hbs (h ▸ h22_eq))) (fun h=>Or.inr (Prod.ext hbs (h ▸ h22_eq)))
    exact f F' δ' hsub' hcr' hdisp' hbal' r1' r2' a b c d e hReq' h12' (Prod.ext h11_eq h12_eq) hbx h5' hC5'
   rcases mem_union.mp hbd.1 with he21 | he22
   · exact hbe F δ r1 r2 hfh hcross hdisp hbal hReq h12 he21 hbd.2 hC5
   · have hfl:=z24 hfh hcross hdisp hbal
     have hbz:(F.image Prod.swap).filter (fun r=>#r.1=2)={r1.swap,r2.swap}:=by
      ext s;simp only[mem_filter,mem_image,mem_insert,mem_singleton]
      constructor
      · rintro ⟨⟨r,hr,rfl⟩,h2⟩;have hrR:r∈R2:=mem_filter.mpr ⟨hr,(hbal r hr).1.trans h2⟩
        have hrc:r=r1∨r=r2:=by have hr':r∈R2:=hrR;rw[hReq] at hr';simpa using hr'
        exact hrc.elim (fun h=>Or.inl (by rw[h])) (fun h=>Or.inr (by rw[h]))
      · rintro (rfl | rfl)
        · exact ⟨⟨r1,(g hl),rfl⟩,(k r1 hl).2⟩
        · exact ⟨⟨r2,(g ht),rfl⟩,(k r2 ht).2⟩
     have hcb:((F.image Prod.swap).filter fun r=>#r.1=2).biUnion (fun r=>r.1∪r.2)=C:=by
      ext x;simp only[C,mem_biUnion,mem_filter,mem_image,mem_union]
      constructor
      · rintro ⟨_,⟨⟨r,hr,rfl⟩,h2⟩,hx⟩;exact ⟨r,mem_filter.mpr ⟨hr,(hbal r hr).1.trans h2⟩,hx.symm⟩
      · rintro ⟨r,hr,hx⟩;exact ⟨r.swap,⟨⟨r,(g hr),rfl⟩,(k r hr).2⟩,hx.symm⟩
     have hle:=hbe (F.image Prod.swap) (-δ) r1.swap r2.swap hfl.1 hfl.2.1 hfl.2.2.1 hfl.2.2.2.1
      hbz (fun h=>h12 (Prod.swap_injective h)) he22 (by dsimp[Prod.swap];rw[union_comm];exact hbd.2) (by rw[hcb,hC5])
     linarith [hfl.2.2.2.2]
 ·
  rcases Finset.card_eq_three.mp hj3 with ⟨r1,r2,r3,h12,h13,h23,hReq⟩
  have hl:r1∈R2:=by rw[hReq];simp
  have ht:r2∈R2:=by rw[hReq];simp
  have hau:r3∈R2:=by rw[hReq];simp
  have hcc:∀ r∈R2,∃ o∈C,C\(r.1∪r.2)={o}:=fun r hr=>by
   have hcf:r.1∪r.2⊆C:=fun x hx=>mem_biUnion.mpr ⟨r,hr,hx⟩
   have h4:#(r.1∪r.2)=4:=by
    rw[card_union_of_disjoint (hfh r (g hr)).2.2,(k r hr).1,(k r hr).2]
   have h1:#(C\(r.1∪r.2))=1:=by rw[Finset.card_sdiff_of_subset hcf,hC5,h4]
   rcases card_eq_one.mp h1 with ⟨o,ho⟩;exact ⟨o,(mem_sdiff.mp (ho ▸ Finset.mem_singleton_self o)).1,ho⟩
  rcases hcc r1 hl with ⟨o1,ho1C,ho1⟩;rcases hcc r2 ht with ⟨o2,ho2C,ho2⟩;rcases hcc r3 hau with ⟨o3,ho3C,ho3⟩;have hcg:∀ (ra rb rc:SRow (ZMod N)) (o:ZMod N),
   ra∈R2→ rb∈R2→ rc∈R2→ ra≠ rb→ ra≠ rc→ rb≠ rc→
   C\(ra.1∪ra.2)={o}→ C\(rb.1∪rb.2)={o}→ False:=by
   intro ra rb rc o hra hrb hrc hab hac hbc hoa hob
   have hsa:ra.1∪ra.2=C.erase o:=by
    ext x;constructor
    · intro hx;exact mem_erase.mpr ⟨fun h=>by
       have:=hoa ▸ Finset.mem_singleton_self o;exact (mem_sdiff.mp this).2 (h ▸ hx),
       mem_biUnion.mpr ⟨ra,hra,hx⟩⟩
    · intro hx;by_contra hn
      have:x∈C\(ra.1∪ra.2):=mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx,hn⟩
      rw[hoa,mem_singleton] at this;exact (mem_erase.mp hx).1 this
   have hsb:rb.1∪rb.2=C.erase o:=by
    ext x;constructor
    · intro hx;exact mem_erase.mpr ⟨fun h=>by
       have:=hob ▸ Finset.mem_singleton_self o;exact (mem_sdiff.mp this).2 (h ▸ hx),
       mem_biUnion.mpr ⟨rb,hrb,hx⟩⟩
    · intro hx;by_contra hn
      have:x∈C\(rb.1∪rb.2):=mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx,hn⟩
      rw[hob,mem_singleton] at this;exact (mem_erase.mp hx).1 this
   have hcj:=z22 hA hinj ((hfh ra (g hra)).1.trans hEA) ((hfh ra (g hra)).2.1.trans hEA)
    (hfh ra (g hra)).2.2 (hfh rb (g hrb)).2.2 (k ra hra).1 (k ra hra).2 (k rb hrb).1 (k rb hrb).2
    (hsa.trans hsb.symm) ((hdisp ra (g hra)).trans (hdisp rb (g hrb)).symm) hab
   have hc1:=(hcross rc (g hrc) ra (g hra) hac.symm).1;have hc2:=(hcross rc (g hrc) rb (g hrb) hbc.symm).1;have hc3:=(hcross ra (g hra) rc (g hrc) hac).1;have hc4:=(hcross rb (g hrb) rc (g hrc) hbc).1;rw[hcj.2] at hc2;rw[hcj.1] at hc4
   have hcl:rc.1⊆ra.1∪ra.2:=by
    rcases hc1 with ⟨x,hx⟩;rcases hc2 with ⟨y,hy⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;have ⟨hy1,hy2⟩:=mem_inter.mp hy;have hxy:x≠ y:=fun h=>disjoint_left.mp (hfh ra (g hra)).2.2 (h ▸ hy2) hx2;have hh:=eq_of_subset_of_card_le
     (s:=({x,y}:Finset (ZMod N))) (t:=rc.1)
     (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
     (by rw[(k rc hrc).1,Finset.card_pair hxy])
    intro z hz;rw[← hh] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
    · exact Finset.mem_union_right _ hx2
    · exact Finset.mem_union_left _ hy2
   have hcn:rc.2⊆ra.1∪ra.2:=by
    rcases hc3 with ⟨x,hx⟩;rcases hc4 with ⟨y,hy⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;have ⟨hy1,hy2⟩:=mem_inter.mp hy;have hxy:x≠ y:=fun h=>disjoint_left.mp (hfh ra (g hra)).2.2 hx1 (h ▸ hy1);have hh:=eq_of_subset_of_card_le
     (s:=({x,y}:Finset (ZMod N))) (t:=rc.2)
     (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
     (by rw[(k rc hrc).2,Finset.card_pair hxy])
    intro z hz;rw[← hh] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
    · exact Finset.mem_union_left _ hx1
    · exact Finset.mem_union_right _ hy1
   have hoC:o∈C:=(mem_sdiff.mp (hoa ▸ Finset.mem_singleton_self o)).1;rcases mem_biUnion.mp hoC with ⟨r,hr,hor⟩
   have hrc':r=ra∨r=rb∨r=rc:=by
    have hr':r∈R2:=hr
    rw[show R2={ra,rb,rc} from by
     rw[hReq];ext z;simp only[mem_insert,mem_singleton];have h1':ra∈R2:=hra;have h2':rb∈R2:=hrb;have h3':rc∈R2:=hrc;rw[hReq] at h1' h2' h3';simp only[mem_insert,mem_singleton] at h1' h2' h3';rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl <;> rcases h3' with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | tauto] at hr'
    simpa using hr'
   rcases hrc' with rfl | rfl | rfl
   · exact (mem_sdiff.mp (hoa ▸ Finset.mem_singleton_self o)).2 hor
   · exact (mem_sdiff.mp (hob ▸ Finset.mem_singleton_self o)).2 hor
   · have:o∈ra.1∪ra.2:=(union_subset hcl hcn) hor;exact (mem_sdiff.mp (hoa ▸ Finset.mem_singleton_self o)).2 this
  have hcu:o1≠ o2:=fun h=>hcg r1 r2 r3 o1 hl ht hau h12 h13 h23 ho1 (h ▸ ho2);have hcv:o1≠ o3:=fun h=>hcg r1 r3 r2 o1 hl hau ht h13 h12 h23.symm ho1 (h ▸ ho3);have hcw:o2≠ o3:=fun h=>hcg r2 r3 r1 o2 ht hau hl h23 h12.symm h13.symm ho2 (h ▸ ho3)
  have hcx:#(C\{o1,o2,o3})=2:=by
   have hcy:({o1,o2,o3}:Finset (ZMod N))⊆C:=fun x hx=>by
    simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl | rfl <;> assumption
   have hcO:#({o1,o2,o3}:Finset (ZMod N))=3:=by
    rw[card_insert_of_notMem (by simp[hcu,hcv]),Finset.card_pair hcw]
   rw[Finset.card_sdiff_of_subset hcy,hC5,hcO]
  rcases card_eq_two.mp hcx with ⟨x,y,hxy,hS_eq⟩
  have hda:∀ u∈({x,y}:Finset (ZMod N)),u∈r1.1∪r1.2∧u∈r2.1∪r2.2∧u∈r3.1∪r3.2:=fun u hu=>by
   have hm:=mem_sdiff.mp (hS_eq ▸ hu)
   have hn:u≠ o1∧u≠ o2∧u≠ o3:=by simpa[not_or] using hm.2
   refine ⟨?_,?_,?_⟩
   · by_contra h;have:=ho1 ▸ mem_sdiff.mpr ⟨hm.1,h⟩;exact hn.1 (mem_singleton.mp this)
   · by_contra h;have:=ho2 ▸ mem_sdiff.mpr ⟨hm.1,h⟩;exact hn.2.1 (mem_singleton.mp this)
   · by_contra h;have:=ho3 ▸ mem_sdiff.mpr ⟨hm.1,h⟩;exact hn.2.2 (mem_singleton.mp this)
  have hdb:({x,y,o1,o2,o3}:Finset (ZMod N))=C:=by
   ext z;constructor
   · intro hz;simp only[mem_insert,mem_singleton] at hz
     rcases hz with rfl | rfl | rfl | rfl | rfl
     · have hdd:z∈({z,y}:Finset (ZMod N)):=by simp
       rw[← hS_eq] at hdd;exact (mem_sdiff.mp hdd).1
     · have hdf:z∈({x,z}:Finset (ZMod N)):=by simp
       rw[← hS_eq] at hdf;exact (mem_sdiff.mp hdf).1
     · exact ho1C
     · exact ho2C
     · exact ho3C
   · intro hz;by_cases ho:z∈({o1,o2,o3}:Finset (ZMod N))
     · simp only[mem_insert,mem_singleton] at ho ⊢;tauto
     · have:z∈C\{o1,o2,o3}:=mem_sdiff.mpr ⟨hz,ho⟩;rw[hS_eq] at this;simp only[mem_insert,mem_singleton] at this ⊢;tauto
  let pat (r:SRow (ZMod N)):Bool×Bool:=(decide (x∈r.1),decide (y∈r.1))
  have ho_in:∀ (ra rb:SRow (ZMod N)) (oa ob:ZMod N),
   ra∈R2→ rb∈R2→ C\(ra.1∪ra.2)={oa}→ C\(rb.1∪rb.2)={ob}→ oa≠ ob→
   ob∈ra.1∪ra.2∧oa∈rb.1∪rb.2:=by
   intro ra rb oa ob _ _ hoa hob n;have hobC:=(mem_sdiff.mp (hob ▸ Finset.mem_singleton_self ob)).1;have hoaC:=(mem_sdiff.mp (hoa ▸ Finset.mem_singleton_self oa)).1;refine ⟨?_,?_⟩
   · by_contra h;exact n.symm (mem_singleton.mp (hoa ▸ mem_sdiff.mpr ⟨hobC,h⟩))
   · by_contra h;exact n (mem_singleton.mp (hob ▸ mem_sdiff.mpr ⟨hoaC,h⟩))
  have hdi:∀ ra∈R2,∀ rb∈R2,ra≠ rb→ pat ra≠ pat rb:=by
   intro ra hra rb hrb n hh
   have hdj:x∈ra.1↔x∈rb.1:=by simpa[pat] using congrArg Prod.fst hh
   have hdk:y∈ra.1↔y∈rb.1:=by simpa[pat] using congrArg Prod.snd hh
   have hma:=hda x (by simp);have hmy:=hda y (by simp)
   have hdn:x∈ra.1∪ra.2:=by
    have hrc:ra=r1∨ra=r2∨ra=r3:=by rw[hReq] at hra;simpa using hra
    rcases hrc with rfl | rfl | rfl;exact hma.1;exact hma.2.1;exact hma.2.2
   have hdo:x∈rb.1∪rb.2:=by
    have hrc:rb=r1∨rb=r2∨rb=r3:=by rw[hReq] at hrb;simpa using hrb
    rcases hrc with rfl | rfl | rfl;exact hma.1;exact hma.2.1;exact hma.2.2
   have hdp:y∈ra.1∪ra.2:=by
    have hrc:ra=r1∨ra=r2∨ra=r3:=by rw[hReq] at hra;simpa using hra
    rcases hrc with rfl | rfl | rfl;exact hmy.1;exact hmy.2.1;exact hmy.2.2
   have hdq:y∈rb.1∪rb.2:=by
    have hrc:rb=r1∨rb=r2∨rb=r3:=by rw[hReq] at hrb;simpa using hrb
    rcases hrc with rfl | rfl | rfl;exact hmy.1;exact hmy.2.1;exact hmy.2.2
   have hdr:¬(x∈ra.1∧x∈rb.2):=fun ⟨h1,h2⟩=>disjoint_left.mp (hfh rb (g hrb)).2.2 (hdj.mp h1) h2;have hds:¬(x∈rb.1∧x∈ra.2):=fun ⟨h1,h2⟩=>disjoint_left.mp (hfh ra (g hra)).2.2 (hdj.mpr h1) h2;have hdt:¬(y∈ra.1∧y∈rb.2):=fun ⟨h1,h2⟩=>disjoint_left.mp (hfh rb (g hrb)).2.2 (hdk.mp h1) h2;have hdu:¬(y∈rb.1∧y∈ra.2):=fun ⟨h1,h2⟩=>disjoint_left.mp (hfh ra (g hra)).2.2 (hdk.mpr h1) h2;rcases (hcross ra (g hra) rb (g hrb) n).1 with ⟨u,hu⟩;rcases (hcross rb (g hrb) ra (g hra) n.symm).1 with ⟨v,hv⟩;have hu':=mem_inter.mp hu;have hv':=mem_inter.mp hv
   have hdx:u≠ x∧u≠ y:=⟨fun h=>by subst h;rcases mem_union.mp hdn with h1 | h1;exact hdr ⟨h1,hu'.2⟩;exact disjoint_left.mp (hfh ra (g hra)).2.2 hu'.1 h1,
    fun h=>by subst h;rcases mem_union.mp hdp with h1 | h1;exact hdt ⟨h1,hu'.2⟩;exact disjoint_left.mp (hfh ra (g hra)).2.2 hu'.1 h1⟩
   have hdy:v≠ x∧v≠ y:=⟨fun h=>by subst h;rcases mem_union.mp hdo with h1 | h1;exact hds ⟨h1,hv'.2⟩;exact disjoint_left.mp (hfh rb (g hrb)).2.2 hv'.1 h1,
    fun h=>by subst h;rcases mem_union.mp hdq with h1 | h1;exact hdu ⟨h1,hv'.2⟩;exact disjoint_left.mp (hfh rb (g hrb)).2.2 hv'.1 h1⟩
   have huv:u≠ v:=fun h=>disjoint_left.mp (hfh ra (g hra)).2.2 hu'.1 (h ▸ hv'.2)
   have hea:({x,y,u,v}:Finset (ZMod N))⊆ra.1∪ra.2:=fun z hz=>by
    simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl | rfl
    · exact hdn
    · exact hdp
    · exact Finset.mem_union_left _ hu'.1
    · exact Finset.mem_union_right _ hv'.2
   have heb:({x,y,u,v}:Finset (ZMod N))⊆rb.1∪rb.2:=fun z hz=>by
    simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl | rfl
    · exact hdo
    · exact hdq
    · exact Finset.mem_union_right _ hu'.2
    · exact Finset.mem_union_left _ hv'.1
   have hc4:#({x,y,u,v}:Finset (ZMod N))=4:=by
    rw[card_insert_of_notMem (by simp[hxy,hdx.1.symm,hdy.1.symm]),
     card_insert_of_notMem (by simp[hdx.2.symm,hdy.2.symm]),Finset.card_pair huv]
   have ha4:#(ra.1∪ra.2)=4:=by rw[card_union_of_disjoint (hfh ra (g hra)).2.2,(k ra hra).1,(k ra hra).2]
   have hb4:#(rb.1∪rb.2)=4:=by rw[card_union_of_disjoint (hfh rb (g hrb)).2.2,(k rb hrb).1,(k rb hrb).2]
   have hee:ra.1∪ra.2=rb.1∪rb.2:=
    (eq_of_subset_of_card_le hea (by rw[hc4,ha4])).symm.trans
     (eq_of_subset_of_card_le heb (by rw[hc4,hb4]))
   have hcj:=z22 hA hinj ((hfh ra (g hra)).1.trans hEA) ((hfh ra (g hra)).2.1.trans hEA)
    (hfh ra (g hra)).2.2 (hfh rb (g hrb)).2.2 (k ra hra).1 (k ra hra).2 (k rb hrb).1 (k rb hrb).2
    hee ((hdisp ra (g hra)).trans (hdisp rb (g hrb)).symm) n
   rcases mem_union.mp hdn with h1 | h1
   · exact hdr ⟨h1,hcj.2.symm ▸ h1⟩
   · exact hds ⟨hcj.1.symm ▸ h1,h1⟩
  have hef:∀ (F':Finset (SRow (ZMod N))) (δ':ZMod N) (p1 p2 p3:SRow (ZMod N)) (a b o1 o2 o3:ZMod N),
   (∀ r∈F',r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→ z4 F' →
   (∀ r∈F',∑ x∈r.1,x - ∑ x∈r.2,x=δ')→(∀ r∈F',#r.1=#r.2∧2≤#r.1)→
   F'.filter (fun r=>#r.1=2)={p1,p2,p3}→ p1≠ p2→ p1≠ p3→ p2≠ p3→
   a≠ b→ o1≠ o2→ o1≠ o3→ o2≠ o3→
   ({a,b,o1,o2,o3}:Finset (ZMod N))=(F'.filter fun r=>#r.1=2).biUnion (fun r=>r.1∪r.2)→
   #((F'.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)=5→
   ((F'.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)\(p1.1∪p1.2)={o1}→
   ((F'.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)\(p2.1∪p2.2)={o2}→
   ((F'.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)\(p3.1∪p3.2)={o3}→
   a∈p1.1→ b∈p1.1→ a∈p2.1→ b∈p2.2→
   ((b∈p3.1∧a∈p3.2)∨(a∈p3.2∧b∈p3.2))→
   ∑ r∈F',z5 r≤1 / 4:=by
   intro F' δ' p1 p2 p3 a b o1 o2 o3 hsub' hcr' hdisp' hbal' hReq' h12' h13' h23' hab' ho12' ho13' ho23' h5' hC5' ho1' ho2' ho3'
    ha1 hb1 ha2 hb2 hp3
   have h1R:p1∈F'.filter fun r=>#r.1=2:=by rw[hReq'];simp
   have h2R:p2∈F'.filter fun r=>#r.1=2:=by rw[hReq'];simp
   have h3R:p3∈F'.filter fun r=>#r.1=2:=by rw[hReq'];simp
   have h1F:=(mem_filter.mp h1R).1;have h2F:=(mem_filter.mp h2R).1;have h3F:=(mem_filter.mp h3R).1;have h1p:=(mem_filter.mp h1R).2;have h1q:=(hbal' p1 h1F).1.symm.trans h1p;have h2p:=(mem_filter.mp h2R).2;have h2q:=(hbal' p2 h2F).1.symm.trans h2p;have h3p:=(mem_filter.mp h3R).2;have h3q:=(hbal' p3 h3F).1.symm.trans h3p;have hek:∀ (r:SRow (ZMod N)) (o:ZMod N),((F'.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)\(r.1∪r.2)={o}→ o∉r.1∪r.2:=
    fun r o ho=>(mem_sdiff.mp (ho ▸ Finset.mem_singleton_self o)).2
   have hel:∀ (r:SRow (ZMod N)) (o:ZMod N),((F'.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)\(r.1∪r.2)={o}→
    ∀ z∈({a,b,o1,o2,o3}:Finset (ZMod N)),z≠ o→ z∈r.1∪r.2:=fun r o ho z hz n=>by
    by_contra hn;exact n (mem_singleton.mp (ho ▸ mem_sdiff.mpr ⟨h5' ▸ hz,hn⟩))
   have hem:p1.1={a,b}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;exact hz.elim (· ▸ ha1) (· ▸ hb1))
    (by rw[h1p,Finset.card_pair hab'])).symm
   have hen:a∉({b,o1,o2,o3}:Finset (ZMod N))∧b∉({o1,o2,o3}:Finset (ZMod N)):=by
    have hc:#({a,b,o1,o2,o3}:Finset (ZMod N))=5:=by rw[h5',hC5']
    have hnd:∀ u:ZMod N,∀ S:Finset (ZMod N),#(insert u S)=#S+1→ u∉S:=fun u S h hu=>by rw[insert_eq_of_mem hu] at h;omega
    have c1:=card_insert_le a ({b,o1,o2,o3}:Finset (ZMod N));have c2:=card_insert_le b ({o1,o2,o3}:Finset (ZMod N));have c3:=card_insert_le o1 ({o2,o3}:Finset (ZMod N));have c4:=card_insert_le o2 ({o3}:Finset (ZMod N));have c5:=card_singleton o3
    exact ⟨hnd a ({b,o1,o2,o3}:Finset (ZMod N)) (by omega),hnd b ({o1,o2,o3}:Finset (ZMod N)) (by omega)⟩
   have heo:a≠ o1∧a≠ o2∧a≠ o3∧b≠ o1∧b≠ o2∧b≠ o3:=by
    have ⟨h1,h2⟩:=hen;simp only[mem_insert,mem_singleton,not_or] at h1 h2;exact ⟨h1.2.1,h1.2.2.1,h1.2.2.2,h2.1,h2.2.1,h2.2.2⟩
   have hep:p1.2={o2,o3}:=(eq_of_subset_of_card_le
    (fun z hz=>by
     simp only[mem_insert,mem_singleton] at hz;have hmem:z∈p1.1∪p1.2:=hel p1 o1 ho1' z
      (by rcases hz with rfl | rfl <;> simp)
      (hz.elim (fun h=>h ▸ ho12'.symm) (fun h=>h ▸ ho13'.symm))
     refine (mem_union.mp hmem).resolve_left fun h1=>?_;rw[hem] at h1;simp only[mem_insert,mem_singleton] at h1;rcases h1 with rfl | rfl <;> rcases hz with h | h
     · exact heo.2.1 h
     · exact heo.2.2.1 h
     · exact heo.2.2.2.2.1 h
     · exact heo.2.2.2.2.2 h)
    (by rw[h1q,Finset.card_pair ho23'])).symm
   have hes:o3∈p2.1:=by
    rcases (hcr' p2 h2F p1 h1F h12'.symm).1 with ⟨z,hz⟩;have ⟨hz2,hz1⟩:=mem_inter.mp hz;rw[hep] at hz1;simp only[mem_insert,mem_singleton] at hz1;exact hz1.elim (fun h=>absurd (Finset.mem_union_left _ (h ▸ hz2)) (hek p2 o2 ho2')) (· ▸ hz2)
   have het:o1∈p2.2:=by
    have hm:=hel p2 o2 ho2' o1 (by simp) ho12'
    exact (mem_union.mp hm).resolve_left fun h=>by
     have:=card_le_card (s:=({a,o3,o1}:Finset (ZMod N))) (t:=p2.1)
      (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
     rw[h2p,card_insert_of_notMem (by simp[heo.1,heo.2.2.1]),Finset.card_pair ho13'.symm] at this;omega
   have heu:p2.1={a,o3}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;exact hz.elim (· ▸ ha2) (· ▸ hes))
    (by rw[h2p,Finset.card_pair heo.2.2.1])).symm
   have hev:p2.2={b,o1}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;exact hz.elim (· ▸ hb2) (· ▸ het))
    (by rw[h2q,Finset.card_pair heo.2.2.2.1])).symm
   have hew:({a,b,o3,o2,o1}:Finset (ZMod N))=(F'.filter fun r=>#r.1=2).biUnion (fun r=>r.1∪r.2):=by
    have hex:({o3,o2,o1}:Finset (ZMod N))={o1,o2,o3}:=by
     rw[Finset.insert_comm o3 o2,show ({o3,o1}:Finset (ZMod N))={o1,o3} from Finset.pair_comm o3 o1,
      Finset.insert_comm o2 o1]
    have:({a,b,o3,o2,o1}:Finset (ZMod N))={a,b,o1,o2,o3}:=by
     change insert a (insert b {o3,o2,o1})=insert a (insert b {o1,o2,o3});rw[hex]
    exact this.trans h5'
   rcases hp3 with ⟨hb3,ha3⟩ | ⟨ha3,hb3⟩
   · have hey:o2∈p3.1:=by
      rcases (hcr' p3 h3F p1 h1F h13'.symm).1 with ⟨z,hz⟩;have ⟨hz3,hz1⟩:=mem_inter.mp hz;rw[hep] at hz1;simp only[mem_insert,mem_singleton] at hz1;exact hz1.elim (· ▸ hz3) (fun h=>absurd (Finset.mem_union_left _ (h ▸ hz3)) (hek p3 o3 ho3'))
     have hez:o1∈p3.2:=by
      have hm:=hel p3 o3 ho3' o1 (by simp) ho13'
      exact (mem_union.mp hm).resolve_left fun h=>by
       have:=card_le_card (s:=({b,o2,o1}:Finset (ZMod N))) (t:=p3.1)
        (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
       rw[h3p,card_insert_of_notMem (by simp[heo.2.2.2.2.1,heo.2.2.2.1]),Finset.card_pair ho12'.symm] at this;omega
     have hfa:p3.1={b,o2}:=(eq_of_subset_of_card_le
      (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;exact hz.elim (· ▸ hb3) (· ▸ hey))
      (by rw[h3p,Finset.card_pair heo.2.2.2.2.1])).symm
     have hfb:p3.2={a,o1}:=(eq_of_subset_of_card_le
      (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;exact hz.elim (· ▸ ha3) (· ▸ hez))
      (by rw[h3q,Finset.card_pair heo.1])).symm
     exact hat F' δ' hsub' hcr' hdisp' hbal' p1 p2 p3 a b o3 o2 o1 hReq' h12' h13' h23'
      (Prod.ext hem (hep.trans (Finset.pair_comm o2 o3))) (Prod.ext heu hev) (Or.inl (Prod.ext hfa hfb)) hew hC5'
   · have hez:o1∈p3.1:=by
      have hm:=hel p3 o3 ho3' o1 (by simp) ho13'
      exact (mem_union.mp hm).resolve_right fun h=>by
       have:=card_le_card (s:=({a,b,o1}:Finset (ZMod N))) (t:=p3.2)
        (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
       rw[h3q,card_insert_of_notMem (by simp[hab',heo.1]),Finset.card_pair heo.2.2.2.1] at this;omega
     have hey:o2∈p3.1:=by
      have hm:=hel p3 o3 ho3' o2 (by simp) ho23'
      exact (mem_union.mp hm).resolve_right fun h=>by
       have:=card_le_card (s:=({a,b,o2}:Finset (ZMod N))) (t:=p3.2)
        (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
       rw[h3q,card_insert_of_notMem (by simp[hab',heo.2.1]),Finset.card_pair heo.2.2.2.2.1] at this;omega
     have hfa:p3.1={o2,o1}:=(eq_of_subset_of_card_le
      (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;exact hz.elim (· ▸ hey) (· ▸ hez))
      (by rw[h3p,Finset.card_pair ho12'.symm])).symm
     have hfb:p3.2={a,b}:=(eq_of_subset_of_card_le
      (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;exact hz.elim (· ▸ ha3) (· ▸ hb3))
      (by rw[h3q,Finset.card_pair hab'])).symm
     exact hat F' δ' hsub' hcr' hdisp' hbal' p1 p2 p3 a b o3 o2 o1 hReq' h12' h13' h23'
      (Prod.ext hem (hep.trans (Finset.pair_comm o2 o3))) (Prod.ext heu hev) (Or.inr (Prod.ext hfa hfb)) hew hC5'
  have hfc:∀ r∈R2,(x∈r.1∨x∈r.2)∧(y∈r.1∨y∈r.2):=fun r hr=>by
   have hx:=hda x (by simp);have hy:=hda y (by simp)
   have hrc:r=r1∨r=r2∨r=r3:=by rw[hReq] at hr;simpa using hr
   rcases hrc with rfl | rfl | rfl
   · exact ⟨mem_union.mp hx.1,mem_union.mp hy.1⟩
   · exact ⟨mem_union.mp hx.2.1,mem_union.mp hy.2.1⟩
   · exact ⟨mem_union.mp hx.2.2,mem_union.mp hy.2.2⟩
  have hdisj_pat:∀ r∈R2,∀ u∈({x,y}:Finset (ZMod N)),u∈r.1→ u∉r.2:=
   fun r hr _ _ h1 h2=>disjoint_left.mp (hfh r (g hr)).2.2 h1 h2
  have hfd:∀ (p1 p2 p3:SRow (ZMod N)) (o1' o2' o3' a b:ZMod N),
   R2={p1,p2,p3}→ p1≠ p2→ p1≠ p3→ p2≠ p3→ a≠ b→
   o1' ≠ o2' → o1' ≠ o3' → o2' ≠ o3' →({a,b,o1',o2',o3'}:Finset (ZMod N))=C→
   C\(p1.1∪p1.2)={o1'}→ C\(p2.1∪p2.2)={o2'}→ C\(p3.1∪p3.2)={o3'}→
   (a∈p1.2∧b∈p1.2)→(a∈p2.2∧b∈p2.1)→((b∈p3.2∧a∈p3.1)∨(a∈p3.1∧b∈p3.1))→
   ∑ r∈F,z5 r≤1 / 4:=by
   intro p1 p2 p3 o1' o2' o3' a b hR' hn12 hn13 hn23 hab' hno12 hno13 hno23 h5' hco1 hco2 hco3 h1m h2m h3m;have hfl:=z24 hfh hcross hdisp hbal
   have hbz:(F.image Prod.swap).filter (fun r=>#r.1=2)={p1.swap,p2.swap,p3.swap}:=by
    ext s;simp only[mem_filter,mem_image,mem_insert,mem_singleton];constructor
    · rintro ⟨⟨r,hr,rfl⟩,h2⟩
      have hrR:r∈R2:=mem_filter.mpr ⟨hr,(hbal r hr).1.trans h2⟩;rw[hR'] at hrR;simp only[mem_insert,mem_singleton] at hrR;rcases hrR with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · have h:p1∈R2:=by rw[hR'];simp
        exact ⟨⟨p1,g h,rfl⟩,(k p1 h).2⟩
      · have h:p2∈R2:=by rw[hR'];simp
        exact ⟨⟨p2,g h,rfl⟩,(k p2 h).2⟩
      · have h:p3∈R2:=by rw[hR'];simp
        exact ⟨⟨p3,g h,rfl⟩,(k p3 h).2⟩
   have hcb:((F.image Prod.swap).filter fun r=>#r.1=2).biUnion (fun r=>r.1∪r.2)=C:=by
    ext z;simp only[C,mem_biUnion,mem_filter,mem_image,mem_union];constructor
    · rintro ⟨_,⟨⟨r,hr,rfl⟩,h2⟩,hz⟩;exact ⟨r,mem_filter.mpr ⟨hr,(hbal r hr).1.trans h2⟩,hz.symm⟩
    · rintro ⟨r,hr,hz⟩;exact ⟨r.swap,⟨⟨r,g hr,rfl⟩,(k r hr).2⟩,hz.symm⟩
   have hle:=hef (F.image Prod.swap) (-δ) p1.swap p2.swap p3.swap a b o1' o2' o3' hfl.1 hfl.2.1 hfl.2.2.1 hfl.2.2.2.1
    hbz (fun h=>hn12 (Prod.swap_injective h)) (fun h=>hn13 (Prod.swap_injective h)) (fun h=>hn23 (Prod.swap_injective h))
    hab' hno12 hno13 hno23 (hcb.symm ▸ h5') (hcb.symm ▸ hC5)
    (by rw[hcb];simpa[Prod.swap,union_comm] using hco1)
    (by rw[hcb];simpa[Prod.swap,union_comm] using hco2)
    (by rw[hcb];simpa[Prod.swap,union_comm] using hco3)
    h1m.1 h1m.2 h2m.1 h2m.2 h3m
   linarith [hfl.2.2.2.2]
  let S3:Finset (Bool×Bool):={pat r1,pat r2,pat r3}
  have hfe:#S3=3:=by
   rw[card_insert_of_notMem (by simp[hdi r1 hl r2 ht h12,hdi r1 hl r3 hau h13]),
    Finset.card_pair (hdi r2 ht r3 hau h23)]
  have hff:∃ q:Bool×Bool,q∉S3:=by
   by_contra hall;push Not at hall
   have h4:(Finset.univ:Finset (Bool×Bool))⊆S3:=fun q _ => hall q
   have:=card_le_card h4;simp[hfe] at this
  rcases hff with ⟨q,hq⟩
  have hfg:∀ b:Bool×Bool,b≠ q→∃ r∈({r1,r2,r3}:Finset (SRow (ZMod N))),pat r=b:=fun b hb=>by
   have hfh:S3⊆Finset.univ.erase q:=fun z hz=>mem_erase.mpr ⟨fun h=>hq (h ▸ hz),mem_univ _⟩
   have hh:S3=Finset.univ.erase q:=eq_of_subset_of_card_le hfh (by rw[hfe,card_erase_of_mem (mem_univ q)];decide)
   have hbS:b∈S3:=hh.symm ▸ mem_erase.mpr ⟨hb,mem_univ _⟩;simp only[S3,mem_insert,mem_singleton] at hbS;rcases hbS with h | h | h
   · exact ⟨r1,by simp,h.symm⟩
   · exact ⟨r2,by simp,h.symm⟩
   · exact ⟨r3,by simp,h.symm⟩
  have hfj:∀ r∈R2,∀ b1 b2:Bool,pat r=(b1,b2)→
   (if b1=true then x∈r.1 else x∈r.2)∧(if b2=true then y∈r.1 else y∈r.2):=by
   intro r hr b1 b2 h;have h1:decide (x∈r.1)=b1:=congrArg Prod.fst h;have h2:decide (y∈r.1)=b2:=congrArg Prod.snd h;have ⟨hx,hy⟩:=hfc r hr
   constructor
   · cases b1
     · simp at h1 ⊢;exact hx.resolve_left h1
     · simpa using h1
   · cases b2
     · simp at h2 ⊢;exact hy.resolve_left h2
     · simpa using h2
  have hfk:∀ b1 b2:Bool,(b1,b2)≠ q→
   ∃ r o,r∈R2∧pat r=(b1,b2)∧C\(r.1∪r.2)={o}∧
    ((r=r1∧o=o1)∨(r=r2∧o=o2)∨(r=r3∧o=o3)):=by
   intro b1 b2 hb;rcases hfg (b1,b2) hb with ⟨r,hr,hp⟩;simp only[mem_insert,mem_singleton] at hr;rcases hr with hr | hr | hr
   · exact ⟨r1,o1,hl,hr ▸ hp,ho1,Or.inl ⟨rfl,rfl⟩⟩
   · exact ⟨r2,o2,ht,hr ▸ hp,ho2,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
   · exact ⟨r3,o3,hau,hr ▸ hp,ho3,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  have hfm:∀ ra rb oa ob,
   ((ra=r1∧oa=o1)∨(ra=r2∧oa=o2)∨(ra=r3∧oa=o3))→
   ((rb=r1∧ob=o1)∨(rb=r2∧ob=o2)∨(rb=r3∧ob=o3))→
   ra≠ rb→ oa≠ ob:=by
   rintro ra rb oa ob (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) n
   all_goals first | exact absurd rfl n | exact hcu | exact hcu.symm | exact hcv | exact hcv.symm | exact hcw | exact hcw.symm
  have hfn:∀ p1 p2 p3 o1' o2' o3',
   ((p1=r1∧o1' =o1)∨(p1=r2∧o1' =o2)∨(p1=r3∧o1' =o3))→
   ((p2=r1∧o2' =o1)∨(p2=r2∧o2' =o2)∨(p2=r3∧o2' =o3))→
   ((p3=r1∧o3' =o1)∨(p3=r2∧o3' =o2)∨(p3=r3∧o3' =o3))→
   p1≠ p2→ p1≠ p3→ p2≠ p3→
   (R2={p1,p2,p3})∧({x,y,o1',o2',o3'}=C)∧({y,x,o1',o2',o3'}=C):=by
   intro p1 p2 p3 o1' o2' o3' h1 h2 h3 n12 n13 n23
   have hfo:∀ p o',((p=r1∧o' =o1)∨(p=r2∧o' =o2)∨(p=r3∧o' =o3))→ p∈R2∧o' ∈C:=by
    rintro p o' (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨hl,ho1C⟩
    · exact ⟨ht,ho2C⟩
    · exact ⟨hau,ho3C⟩
   have hfp:∀ pa pb oa ob,
    ((pa=r1∧oa=o1)∨(pa=r2∧oa=o2)∨(pa=r3∧oa=o3))→
    ((pb=r1∧ob=o1)∨(pb=r2∧ob=o2)∨(pb=r3∧ob=o3))→
    pa≠ pb→ oa≠ ob:=hfm
   have hfq:R2={p1,p2,p3}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl;exact (hfo _ _ h1).1;exact (hfo _ _ h2).1;exact (hfo _ _ h3).1)
    (by rw[card_insert_of_notMem (by simp[n12,n13]),Finset.card_pair n23,hj3])).symm
   have hfr:({o1',o2',o3'}:Finset (ZMod N))⊆{o1,o2,o3}:=fun z hz=>by
    simp only[mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl | rfl
    · rcases h1 with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> simp[h]
    · rcases h2 with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> simp[h]
    · rcases h3 with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> simp[h]
   have hfs:({o1',o2',o3'}:Finset (ZMod N))={o1,o2,o3}:=eq_of_subset_of_card_le hfr (by
    have h3':#({o1',o2',o3'}:Finset (ZMod N))=3:=by
     rw[card_insert_of_notMem (by simp only[mem_insert,mem_singleton,not_or];exact ⟨hfp _ _ _ _ h1 h2 n12,hfp _ _ _ _ h1 h3 n13⟩),
      Finset.card_pair (hfp _ _ _ _ h2 h3 n23)]
    have h3:#({o1,o2,o3}:Finset (ZMod N))≤3:=
     (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
    omega)
   have hC1:({x,y,o1',o2',o3'}:Finset (ZMod N))=C:=by
    change insert x (insert y {o1',o2',o3'})=C;rw[hfs];exact hdb
   have hC2:({y,x,o1',o2',o3'}:Finset (ZMod N))=C:=by
    change insert y (insert x {o1',o2',o3'})=C;rw[Finset.insert_comm y x];exact hC1
   exact ⟨hfq,hC1,hC2⟩
  rcases q with ⟨_ | _,_ | _⟩
  ·
   rcases hfk true true (by decide) with ⟨p1,o1',h1R,h1p,h1o,h1k⟩
   rcases hfk true false (by decide) with ⟨p2,o2',h2R,h2p,h2o,h2k⟩
   rcases hfk false true (by decide) with ⟨p3,o3',h3R,h3p,h3o,h3k⟩
   have n12:p1≠ p2:=fun h=>by rw[h,h2p] at h1p;cases h1p
   have n13:p1≠ p3:=fun h=>by rw[h,h3p] at h1p;cases h1p
   have n23:p2≠ p3:=fun h=>by rw[h,h3p] at h2p;cases h2p
   have hs:=hfn p1 p2 p3 o1' o2' o3' h1k h2k h3k n12 n13 n23;have d1:=hfj p1 h1R true true h1p;have d2:=hfj p2 h2R true false h2p;have d3:=hfj p3 h3R false true h3p;simp only[↓reduceIte,Bool.false_eq_true] at d1 d2 d3;exact hef F δ p1 p2 p3 x y o1' o2' o3' hfh hcross hdisp hbal
    hs.1 n12 n13 n23 hxy (hfm _ _ _ _ h1k h2k n12) (hfm _ _ _ _ h1k h3k n13) (hfm _ _ _ _ h2k h3k n23)
    hs.2.1 hC5 h1o h2o h3o d1.1 d1.2 d2.1 d2.2 (Or.inl ⟨d3.2,d3.1⟩)
  ·
   rcases hfk true true (by decide) with ⟨p1,o1',h1R,h1p,h1o,h1k⟩
   rcases hfk true false (by decide) with ⟨p2,o2',h2R,h2p,h2o,h2k⟩
   rcases hfk false false (by decide) with ⟨p3,o3',h3R,h3p,h3o,h3k⟩
   have n12:p1≠ p2:=fun h=>by rw[h,h2p] at h1p;cases h1p
   have n13:p1≠ p3:=fun h=>by rw[h,h3p] at h1p;cases h1p
   have n23:p2≠ p3:=fun h=>by rw[h,h3p] at h2p;cases h2p
   have hs:=hfn p1 p2 p3 o1' o2' o3' h1k h2k h3k n12 n13 n23;have d1:=hfj p1 h1R true true h1p;have d2:=hfj p2 h2R true false h2p;have d3:=hfj p3 h3R false false h3p;simp only[↓reduceIte,Bool.false_eq_true] at d1 d2 d3;exact hef F δ p1 p2 p3 x y o1' o2' o3' hfh hcross hdisp hbal
    hs.1 n12 n13 n23 hxy (hfm _ _ _ _ h1k h2k n12) (hfm _ _ _ _ h1k h3k n13) (hfm _ _ _ _ h2k h3k n23)
    hs.2.1 hC5 h1o h2o h3o d1.1 d1.2 d2.1 d2.2 (Or.inr ⟨d3.1,d3.2⟩)
  ·
   rcases hfk true true (by decide) with ⟨p1,o1',h1R,h1p,h1o,h1k⟩
   rcases hfk false true (by decide) with ⟨p2,o2',h2R,h2p,h2o,h2k⟩
   rcases hfk false false (by decide) with ⟨p3,o3',h3R,h3p,h3o,h3k⟩
   have n12:p1≠ p2:=fun h=>by rw[h,h2p] at h1p;cases h1p
   have n13:p1≠ p3:=fun h=>by rw[h,h3p] at h1p;cases h1p
   have n23:p2≠ p3:=fun h=>by rw[h,h3p] at h2p;cases h2p
   have hs:=hfn p1 p2 p3 o1' o2' o3' h1k h2k h3k n12 n13 n23;have d1:=hfj p1 h1R true true h1p;have d2:=hfj p2 h2R false true h2p;have d3:=hfj p3 h3R false false h3p;simp only[↓reduceIte,Bool.false_eq_true] at d1 d2 d3;exact hef F δ p1 p2 p3 y x o1' o2' o3' hfh hcross hdisp hbal
    hs.1 n12 n13 n23 hxy.symm (hfm _ _ _ _ h1k h2k n12) (hfm _ _ _ _ h1k h3k n13) (hfm _ _ _ _ h2k h3k n23)
    hs.2.2 hC5 h1o h2o h3o d1.2 d1.1 d2.2 d2.1 (Or.inr ⟨d3.2,d3.1⟩)
  ·
   rcases hfk false false (by decide) with ⟨p1,o1',h1R,h1p,h1o,h1k⟩
   rcases hfk false true (by decide) with ⟨p2,o2',h2R,h2p,h2o,h2k⟩
   rcases hfk true false (by decide) with ⟨p3,o3',h3R,h3p,h3o,h3k⟩
   have n12:p1≠ p2:=fun h=>by rw[h,h2p] at h1p;cases h1p
   have n13:p1≠ p3:=fun h=>by rw[h,h3p] at h1p;cases h1p
   have n23:p2≠ p3:=fun h=>by rw[h,h3p] at h2p;cases h2p
   have hs:=hfn p1 p2 p3 o1' o2' o3' h1k h2k h3k n12 n13 n23;have d1:=hfj p1 h1R false false h1p;have d2:=hfj p2 h2R false true h2p;have d3:=hfj p3 h3R true false h3p;simp only[↓reduceIte,Bool.false_eq_true] at d1 d2 d3;exact hfd p1 p2 p3 o1' o2' o3' x y hs.1 n12 n13 n23 hxy
    (hfm _ _ _ _ h1k h2k n12) (hfm _ _ _ _ h1k h3k n13) (hfm _ _ _ _ h2k h3k n23)
    hs.2.1 h1o h2o h3o ⟨d1.1,d1.2⟩ ⟨d2.1,d2.2⟩ (Or.inl ⟨d3.2,d3.1⟩)
def mk6 {α:Type*} [DecidableEq α] (a b c d e f:α) (b1 b2 b3 b4 b5 b6:Bool):Finset α:=
 (if b1=true then insert a else id) ((if b2=true then insert b else id)
 ((if b3=true then insert c else id) ((if b4=true then insert d else id)
 ((if b5=true then insert e else id) ((if b6=true then insert f else id) ∅)))))
lemma z2f {α:Type*} [DecidableEq α] {a b c d e f:α} {T:Finset α}
 (hT:T⊆{a,b,c,d,e,f}) :
 T=mk6 a b c d e f (decide (a∈T)) (decide (b∈T)) (decide (c∈T))
  (decide (d∈T)) (decide (e∈T)) (decide (f∈T)):=by
 have g:∀ (p:Bool) (u:α) (S:Finset α) (x:α),
  x∈(if p=true then insert u else id) S↔(p=true∧x=u)∨x∈S:=
  fun p u S x=>by cases p <;> simp
 ext x;simp only[mk6,g,notMem_empty,or_false];simp only[decide_eq_true_eq]
 constructor
 · intro hx
   have hm:x=a∨x=b∨x=c∨x=d∨x=e∨x=f:=by simpa[or_assoc] using hT hx
   rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
   · exact Or.inl ⟨hx,rfl⟩
   · exact Or.inr (Or.inl ⟨hx,rfl⟩)
   · exact Or.inr (Or.inr (Or.inl ⟨hx,rfl⟩))
   · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,rfl⟩)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,rfl⟩))))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx,rfl⟩))))
 · rintro (⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩) <;> exact h
lemma z30 {N:ℕ} {A E C:Finset (ZMod N)} (hEA:E⊆A) (_hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) (_hCE:C⊆E) (hC6:#C=6)
 {F R2:Finset (SRow (ZMod N))} (_hR2:R2⊆F)
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F\R2,#r.1=#r.2∧3≤#r.1)
 {V:Finset (Finset (ZMod N))}
 (hVC:∀ T∈V,T⊆C)
 (hpair:∀ T∈V,#T=3→∃ S∈V,#S=2∧S⊆T)
 (hV_prop:∀ T∈V,
  (∀ s∈(((F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C)),
   s.1⊆E\C∧s.2⊆E\C∧Disjoint s.1 s.2)∧
  z4 (((F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C))) :
 ∑ T∈V,∑ s∈(((F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image fun r=>(r.1\C,r.2\C)),z5 s≤
  (#V:ℚ) / 2:=by
 let comp (T:Finset (ZMod N)):=(F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T
 let res (T:Finset (ZMod N)):=(comp T).image fun r=>(r.1\C,r.2\C)
 let μ (T:Finset (ZMod N)):ℚ:= ∑ s∈res T,z5 s
 let I:Finset (Finset (ZMod N)):=V.filter fun T=>∃ r∈comp T,r.1⊆C∧r.2⊆C
 have a:∀ T∈I,∃ r∈comp T,r.1=T∧r.2=C\T∧#T=3∧μ T=1:=by
  intro T hTI;have b:=(mem_filter.mp hTI).1;rcases (mem_filter.mp hTI).2 with ⟨r,hr,h1C,h2C⟩;have c:=(mem_filter.mp hr).1;have hrF:=(mem_sdiff.mp c).1;have ⟨heq,h3⟩:=hbal r c
  have d:r.1⊆T:=by simpa[Finset.inter_eq_left.mpr h1C] using (mem_filter.mp hr).2.1
  have e:r.2⊆C\T:=Finset.subset_sdiff.mpr ⟨h2C,(mem_filter.mp hr).2.2⟩
  have hcT:#T+#(C\T)=6:=by rw[← hC6,Finset.card_sdiff_of_subset (hVC T b)];have:=card_le_card (hVC T b);omega
  have h1_le:=card_le_card d;have h2_le:=card_le_card e
  have g:r.1=T:=eq_of_subset_of_card_le d (by omega)
  have j:r.2=C\T:=eq_of_subset_of_card_le e (by omega)
  have k:#T=3:=by omega
  have l:res T={(∅,∅)}:=z1b (hV_prop T b).2
   (mem_image.mpr ⟨r,hr,by rw[sdiff_eq_empty_iff_subset.mpr h1C,sdiff_eq_empty_iff_subset.mpr h2C]⟩)
   (Or.inl rfl)
  refine ⟨r,hr,g,j,k,?_⟩;dsimp[μ];rw[l,sum_singleton];unfold z5;norm_num
 have m:∀ T∈V\I,μ T≤1 / 2:=by
  intro T hT;have ⟨b,hnI⟩:=mem_sdiff.mp hT
  have n:∀ s∈res T,1≤#s.1+#s.2:=fun s hs=>by
   rcases mem_image.mp hs with ⟨r,hr,rfl⟩
   by_contra ha;have h0:#(r.1\C)=0∧#(r.2\C)=0:=by dsimp only at ha;omega
   exact hnI (mem_filter.mpr ⟨b,r,hr,sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0.1),
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0.2)⟩)
  by_cases haf:∃ s0∈res T,s0.1=∅∨s0.2=∅
  · rcases haf with ⟨s0,hs0,he⟩;have l:res T={s0}:=z1b (hV_prop T b).2 hs0 he;dsimp[μ];change ∑ s∈res T,z5 s≤1 / 2;rw[l,sum_singleton]
    exact (z1e (n s0 hs0)).trans (by norm_num)
  · push Not at haf;exact z15 (hV_prop T b).1 haf (hV_prop T b).2
 let f:Finset (ZMod N)→ Finset (ZMod N):=fun T=>
  if h:T∈I then Classical.choose (hpair T (mem_filter.mp h).1 (a T h).choose_spec.2.2.2.1) else ∅
 have o:∀ T∈I,f T∈V∧#(f T)=2∧f T⊆T:=fun T hT=>by
  dsimp[f];rw[dif_pos hT];exact Classical.choose_spec (hpair T (mem_filter.mp hT).1 (a T hT).choose_spec.2.2.2.1)
 have p:∀ T∈I,comp (f T)=∅:=fun T hT=>Finset.eq_empty_of_forall_notMem fun r' hr' =>by
  rcases a T hT with ⟨r,hr,g,j,k,_⟩;have hf:=o T hT
  have n:r' ≠ r:=fun he=>by
   subst he
   have q:T⊆f T:=by
    have:=(mem_filter.mp hr').2.1
    rwa [g,Finset.inter_eq_left.mpr (hVC T (mem_filter.mp hT).1)] at this
   have:=card_le_card q;omega
  rcases (hcross r' (mem_sdiff.mp (mem_filter.mp hr').1).1
   r (mem_sdiff.mp (mem_filter.mp hr).1).1 n).1 with ⟨x,hx⟩
  have ⟨hx1,hx2⟩:=mem_inter.mp hx;have t:x∈C\T:=j ▸ hx2;have u:x∈f T:=(mem_filter.mp hr').2.1 (mem_inter.mpr ⟨hx1,(mem_sdiff.mp t).1⟩);exact (mem_sdiff.mp t).2 (hf.2.2 u)
 have v:∀ T∈I,f T∉I:=fun T hT hIn=>by
  rcases (mem_filter.mp hIn).2 with ⟨r,hr,_⟩;rw[p T hT] at hr;exact notMem_empty _ hr
 have w:Set.InjOn f I:=fun T1 hT1 T2 hT2 heq=>by
  by_contra n
  rcases a T1 hT1 with ⟨r1,hr1,h11,h12,hT1c,_⟩;rcases a T2 hT2 with ⟨r2,hr2,h21,h22,hT2c,_⟩;have y:f T1⊆T1∩T2:=Finset.subset_inter (o T1 hT1).2.2 (heq ▸ (o T2 hT2).2.2)
  have z:#(T1∩T2)=2:=by
   have hge:=(o T1 hT1).2.1.symm.le.trans (card_le_card y)
   have ha:#(T1∩T2)<3:=by
    by_contra hge3;push Not at hge3
    have e1:=eq_of_subset_of_card_le inter_subset_left (by rw[hT1c];exact hge3)
    have e2:=eq_of_subset_of_card_le inter_subset_right (by rw[hT2c];exact hge3)
    exact n (e1.symm.trans e2)
   omega
  have hc1:#(T1\(T1∩T2))=1:=by rw[Finset.card_sdiff_of_subset inter_subset_left,hT1c,z]
  have hc2:#(T2\(T1∩T2))=1:=by rw[Finset.card_sdiff_of_subset inter_subset_right,hT2c,z]
  rcases card_eq_one.mp hc1 with ⟨z1,hz1⟩;rcases card_eq_one.mp hc2 with ⟨z2,hz2⟩;have hg:=mem_sdiff.mp (hz1 ▸ Finset.mem_singleton_self z1);have hh:=mem_sdiff.mp (hz2 ▸ Finset.mem_singleton_self z2);have hi:z1∉T2:=fun h=>hg.2 (mem_inter.mpr ⟨hg.1,h⟩);have hj:z2∉T1:=fun h=>hh.2 (mem_inter.mpr ⟨h,hh.1⟩)
  have hk:r1.1=insert z1 (T1∩T2):=by
   rw[h11];ext x;constructor
   · intro hx;by_cases h:x∈T1∩T2;exact Finset.mem_insert_of_mem h;exact mem_insert.mpr (Or.inl (mem_singleton.mp (hz1 ▸ mem_sdiff.mpr ⟨hx,h⟩)))
   · intro hx;exact (mem_insert.mp hx).elim (· ▸ hg.1) (fun h=>(mem_inter.mp h).1)
  have hl:r2.1=insert z2 (T1∩T2):=by
   rw[h21];ext x;constructor
   · intro hx;by_cases h:x∈T1∩T2;exact Finset.mem_insert_of_mem h;exact mem_insert.mpr (Or.inl (mem_singleton.mp (hz2 ▸ mem_sdiff.mpr ⟨hx,h⟩)))
   · intro hx;exact (mem_insert.mp hx).elim (· ▸ hh.1) (fun h=>(mem_inter.mp h).2)
  have hn:r1.2=insert z2 (C\(T1∪T2)):=by
   rw[h12];ext x;constructor
   · intro hx;have ⟨hxC,hn1⟩:=mem_sdiff.mp hx
     by_cases h2:x∈T2
     · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hz2 ▸ mem_sdiff.mpr ⟨h2,fun hm=>hn1 (mem_inter.mp hm).1⟩)))
     · exact Finset.mem_insert_of_mem (mem_sdiff.mpr ⟨hxC,fun hu=>(mem_union.mp hu).elim hn1 h2⟩)
   · intro hx;rcases mem_insert.mp hx with rfl | hx
     · exact mem_sdiff.mpr ⟨hVC T2 (mem_filter.mp hT2).1 hh.1,hj⟩
     · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h1=>(mem_sdiff.mp hx).2 (Finset.mem_union_left _ h1)⟩
  have ho:r2.2=insert z1 (C\(T1∪T2)):=by
   rw[h22];ext x;constructor
   · intro hx;have ⟨hxC,hn2⟩:=mem_sdiff.mp hx
     by_cases h1:x∈T1
     · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hz1 ▸ mem_sdiff.mpr ⟨h1,fun hm=>hn2 (mem_inter.mp hm).2⟩)))
     · exact Finset.mem_insert_of_mem (mem_sdiff.mpr ⟨hxC,fun hu=>(mem_union.mp hu).elim h1 hn2⟩)
   · intro hx;rcases mem_insert.mp hx with rfl | hx
     · exact mem_sdiff.mpr ⟨hVC T1 (mem_filter.mp hT1).1 hg.1,hi⟩
     · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h2=>(mem_sdiff.mp hx).2 (Finset.mem_union_right _ h2)⟩
  have s11:=sum_insert hg.2 (f:=id);change ∑ x∈insert z1 (T1∩T2),x=z1+ ∑ x∈T1∩T2,x at s11;have s21:=sum_insert hh.2 (f:=id);change ∑ x∈insert z2 (T1∩T2),x=z2+ ∑ x∈T1∩T2,x at s21;have hp:z2∉C\(T1∪T2):=fun h=>(mem_sdiff.mp h).2 (Finset.mem_union_right _ hh.1);have hq:z1∉C\(T1∪T2):=fun h=>(mem_sdiff.mp h).2 (Finset.mem_union_left _ hg.1);have s12:=sum_insert hp (f:=id);change ∑ x∈insert z2 (C\(T1∪T2)),x=z2+ ∑ x∈C\(T1∪T2),x at s12;have s22:=sum_insert hq (f:=id);change ∑ x∈insert z1 (C\(T1∪T2)),x=z1+ ∑ x∈C\(T1∪T2),x at s22;have hd:=(hdisp r1 (mem_sdiff.mp (mem_filter.mp hr1).1).1).trans
   (hdisp r2 (mem_sdiff.mp (mem_filter.mp hr2).1).1).symm
  rw[hk,hn,hl,ho,s11,s12,s21,s22] at hd
  have ht:2*z1=2*z2:=by linear_combination hd
  have hv:z1∈A:=hEA ((hsub r1 (mem_sdiff.mp (mem_filter.mp hr1).1).1).1 (h11.symm ▸ hg.1));have hw:z2∈A:=hEA ((hsub r2 (mem_sdiff.mp (mem_filter.mp hr2).1).1).1 (h21.symm ▸ hh.1));exact hi (hinj hv hw ht ▸ hh.1)
 have hy:I.image f⊆V\I:=fun S hS=>by
  rcases mem_image.mp hS with ⟨T,hT,rfl⟩;exact mem_sdiff.mpr ⟨(o T hT).1,v T hT⟩
 have hz:Disjoint I (I.image f):=Disjoint.mono_right hy Finset.disjoint_sdiff;have haa:I∪I.image f⊆V:=union_subset (filter_subset _ _) (hy.trans sdiff_subset);have hab:#(I.image f)=#I:=card_image_of_injOn w
 have hac: ∑ T∈I,μ T=(#I:ℚ):=by
  rw[sum_congr rfl fun T hT=>(a T hT).choose_spec.2.2.2.2];simp
 have had: ∑ T∈I.image f,μ T=0:=sum_eq_zero fun S hS=>by
  rcases mem_image.mp hS with ⟨T,hT,rfl⟩;dsimp[μ,res];rw[p T hT];simp
 have hsum_rest: ∑ T∈V\(I∪I.image f),μ T≤(#(V\(I∪I.image f)):ℚ)*(1 / 2):=by
  calc _≤ ∑ _T∈V\(I∪I.image f),(1 / 2:ℚ):=sum_le_sum fun T hT=>
            m T (mem_sdiff.mpr ⟨(mem_sdiff.mp hT).1,fun hI=>(mem_sdiff.mp hT).2 (Finset.mem_union_left _ hI)⟩)
    _ = _:=by simp
 have hae:#(V\(I∪I.image f))+2*#I=#V:=by
  have:=card_sdiff_add_card_eq_card haa
  rw[card_union_of_disjoint hz,hab] at this;omega
 have hc_q:(#(V\(I∪I.image f)):ℚ)+2*(#I:ℚ)=(#V:ℚ):=by exact_mod_cast hae
 change ∑ T∈V,μ T≤(#V:ℚ) / 2;rw[← Finset.sum_sdiff haa,sum_union hz,hac,had];linarith
lemma z31 {α:Type*} [DecidableEq α] {C:Finset α} {a b c d e f:α}
 (h6:({a,b,c,d,e,f}:Finset α)=C)
 (hdist:#({a,b,c,d,e,f}:Finset α)=6) :
 let V:=C.powerset.filter fun T=>
  ¬(({a,c}:Finset α)⊆T)∧(({b,d}:Finset α)∩T).Nonempty∧
  ¬(({b,e}:Finset α)⊆T)∧(({a,f}:Finset α)∩T).Nonempty
 ;#V≤16∧∀ T∈V,#T=3→∃ S∈V,#S=2∧S⊆T:=by
 intro V;have g:a≠ b∧a≠ c∧a≠ d∧a≠ e∧a≠ f∧
  b≠ c∧b≠ d∧b≠ e∧b≠ f∧
  c≠ d∧c≠ e∧c≠ f∧
  d≠ e∧d≠ f∧e≠ f:=by
  have j:∀ u:α,∀ S:Finset α,#(insert u S)=#S+1→ u∉S:=fun u S h hu=>by
   rw[insert_eq_of_mem hu] at h;omega
  have c1:=card_insert_le a ({b,c,d,e,f}:Finset α);have c2:=card_insert_le b ({c,d,e,f}:Finset α);have c3:=card_insert_le c ({d,e,f}:Finset α);have c4:=card_insert_le d ({e,f}:Finset α);have c5:=card_insert_le e ({f}:Finset α);have c6:=card_singleton f
  have ha:=j a ({b,c,d,e,f}:Finset α) (by omega)
  have hb:=j b ({c,d,e,f}:Finset α) (by omega)
  have hc:=j c ({d,e,f}:Finset α) (by omega)
  have hd:=j d ({e,f}:Finset α) (by omega)
  have he:e≠ f:=fun h' =>by
   have h2:#({e,f}:Finset α)=2:=by omega
   rw[h',Finset.pair_eq_singleton,card_singleton] at h2;omega
  simp only[mem_insert,mem_singleton,not_or] at ha hb hc hd;exact ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2,
   hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,hc.1,hc.2.1,hc.2.2,hd.1,hd.2,he⟩
 have k:#V≤16:=by
  let P:Finset (Finset α):={
   mk6 a b c d e f true true false false false false,
   mk6 a b c d e f true true false true false false,
   mk6 a b c d e f true true false false false true,
   mk6 a b c d e f true true false true false true,
   mk6 a b c d e f true false false true false false,
   mk6 a b c d e f true false false true true false,
   mk6 a b c d e f true false false true false true,
   mk6 a b c d e f true false false true true true,
   mk6 a b c d e f false true false false false true,
   mk6 a b c d e f false true true false false true,
   mk6 a b c d e f false true false true false true,
   mk6 a b c d e f false true true true false true,
   mk6 a b c d e f false false false true false true,
   mk6 a b c d e f false false true true false true,
   mk6 a b c d e f false false false true true true,
   mk6 a b c d e f false false true true true true
  }
  have l:V⊆P:=fun T hTV=>by
   have m:T⊆{a,b,c,d,e,f}:=h6.symm ▸ mem_powerset.mp (mem_filter.mp hTV).1;have ⟨hn1,hm1,hn2,hm2⟩:=(mem_filter.mp hTV).2;rw[z2f m];have n:∀ b1 b2 b3 b4 b5 b6:Bool,
    ¬(b1=true∧b3=true)→(b2=true∨b4=true)→
    ¬(b2=true∧b5=true)→(b1=true∨b6=true)→
    mk6 a b c d e f b1 b2 b3 b4 b5 b6∈P:=by
    intro b1 b2 b3 b4 b5 b6 k1 k2 k3 k4;cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
     simp[mk6,P] at k1 k2 k3 k4 ⊢
   exact n _ _ _ _ _ _ (by simpa using z29 hn1) (by simpa using z2a hm1)
    (by simpa using z29 hn2) (by simpa using z2a hm2)
  have o:#P≤16:=by
   dsimp only[P]
   repeat (first | (rw[card_singleton]) | (refine (card_insert_le _ _).trans ?_;apply Nat.succ_le_succ))
  exact (card_le_card l).trans o
 refine ⟨k,fun T hTV _ => ?_⟩;have ⟨_,hm1,_,hm2⟩:=(mem_filter.mp hTV).2;have h1:=z2a hm1;have h2:=z2a hm2;have p:∀ (x y:α),x∈({a,b,c,d,e,f}:Finset α)→ y∈({a,b,c,d,e,f}:Finset α)→
  x≠ y→ x∈T→ y∈T→¬(({a,c}:Finset α)⊆{x,y})→(({b,d}:Finset α)∩{x,y}).Nonempty→
  ¬(({b,e}:Finset α)⊆{x,y})→(({a,f}:Finset α)∩{x,y}).Nonempty→
  ∃ S∈V,#S=2∧S⊆T:=fun x y hx hy hxy hxT hyT n1 m1 n2 m2=>
  ⟨{x,y},mem_filter.mpr ⟨mem_powerset.mpr (by rw[← h6];intro z hz;simp only[mem_insert,mem_singleton] at hz;exact hz.elim (· ▸ hx) (· ▸ hy)),n1,m1,n2,m2⟩,
   Finset.card_pair hxy,fun z hz=>by simp only[mem_insert,mem_singleton] at hz;exact hz.elim (· ▸ hxT) (· ▸ hyT)⟩
 rcases h1 with hbT | hdT <;> rcases h2 with haT | hfT
 · exact p a b (by simp) (by simp) g.1 haT hbT
    (fun h=>by have:=h (by simp:c∈_);simp[g.2.1.symm,g.2.2.2.2.2.1.symm] at this)
    ⟨b,by simp⟩
    (fun h=>by have:=h (by simp:e∈_);simp[g.2.2.2.1.symm,g.2.2.2.2.2.2.2.1.symm] at this)
    ⟨a,by simp⟩
 · exact p b f (by simp) (by simp) g.2.2.2.2.2.2.2.2.1 hbT hfT
    (fun h=>by have:=h (by simp:a∈_);simp[g.1,g.2.2.2.2.1] at this)
    ⟨b,by simp⟩
    (fun h=>by have:=h (by simp:e∈_);simp[g.2.2.2.2.2.2.2.1.symm,g.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at this)
    ⟨f,by simp⟩
 · exact p a d (by simp) (by simp) g.2.2.1 haT hdT
    (fun h=>by have:=h (by simp:c∈_);simp[g.2.1.symm,g.2.2.2.2.2.2.2.2.2.1] at this)
    ⟨d,by simp⟩
    (fun h=>by have:=h (by simp:b∈_);simp[g.1.symm,g.2.2.2.2.2.2.1] at this)
    ⟨a,by simp⟩
 · exact p d f (by simp) (by simp) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hdT hfT
    (fun h=>by have:=h (by simp:a∈_);simp[g.2.2.1,g.2.2.2.2.1] at this)
    ⟨d,by simp⟩
    (fun h=>by have:=h (by simp:b∈_);simp[g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2.1] at this)
    ⟨f,by simp⟩
lemma z32 {α:Type*} [DecidableEq α] {a b c d e f:α}
 (h:#({a,b,c,d,e,f}:Finset α)=6) :
 a≠ b∧a≠ c∧a≠ d∧a≠ e∧a≠ f∧
 b≠ c∧b≠ d∧b≠ e∧b≠ f∧
 c≠ d∧c≠ e∧c≠ f∧
 d≠ e∧d≠ f∧e≠ f:=by
 have g:∀ u:α,∀ S:Finset α,#(insert u S)=#S+1→ u∉S:=fun u S hS hu=>by
  rw[insert_eq_of_mem hu] at hS;omega
 have c1:=card_insert_le a ({b,c,d,e,f}:Finset α);have c2:=card_insert_le b ({c,d,e,f}:Finset α);have c3:=card_insert_le c ({d,e,f}:Finset α);have c4:=card_insert_le d ({e,f}:Finset α);have c5:=card_insert_le e ({f}:Finset α);have c6:=card_singleton f
 have ha:=g a ({b,c,d,e,f}:Finset α) (by omega)
 have hb:=g b ({c,d,e,f}:Finset α) (by omega)
 have hc:=g c ({d,e,f}:Finset α) (by omega)
 have hd:=g d ({e,f}:Finset α) (by omega)
 have he:e≠ f:=fun h' =>by
  have h2:#({e,f}:Finset α)=2:=by omega
  rw[h',Finset.pair_eq_singleton,card_singleton] at h2;omega
 simp only[mem_insert,mem_singleton,not_or] at ha hb hc hd;exact ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2,
  hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,hc.1,hc.2.1,hc.2.2,hd.1,hd.2,he⟩
lemma z33 {α:Type*} [DecidableEq α] {C:Finset α} {a b c d e f:α}
 (h6:({a,b,c,d,e,f}:Finset α)=C) :
 #(C.powerset.filter fun T=>
  ¬(({a,c}:Finset α)⊆T)∧(({b,d}:Finset α)∩T).Nonempty∧
  ¬(({b,e}:Finset α)⊆T)∧(({a,f}:Finset α)∩T).Nonempty∧
  ¬(({d,f}:Finset α)⊆T)∧(({c,e}:Finset α)∩T).Nonempty)≤2:=by
 let V:=C.powerset.filter fun T=>
  ¬(({a,c}:Finset α)⊆T)∧(({b,d}:Finset α)∩T).Nonempty∧
  ¬(({b,e}:Finset α)⊆T)∧(({a,f}:Finset α)∩T).Nonempty∧
  ¬(({d,f}:Finset α)⊆T)∧(({c,e}:Finset α)∩T).Nonempty
 let P:Finset (Finset α):={
  mk6 a b c d e f false true true false false true,
  mk6 a b c d e f true false false true true false
 }
 have g:V⊆P:=fun T hTV=>by
  have h:T⊆{a,b,c,d,e,f}:=h6.symm ▸ mem_powerset.mp (mem_filter.mp hTV).1;have ⟨hn1,hm1,hn2,hm2,hn3,hm3⟩:=(mem_filter.mp hTV).2;rw[z2f h];have j:∀ b1 b2 b3 b4 b5 b6:Bool,
   ¬(b1=true∧b3=true)→(b2=true∨b4=true)→
   ¬(b2=true∧b5=true)→(b1=true∨b6=true)→
   ¬(b4=true∧b6=true)→(b3=true∨b5=true)→
   mk6 a b c d e f b1 b2 b3 b4 b5 b6∈P:=by
   intro b1 b2 b3 b4 b5 b6 k1 k2 k3 k4 k5 k6;cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    (try simp only[Bool.false_eq_true,and_true,and_false,or_true,or_false,
     not_true_eq_false,not_false_eq_true] at k1 k2 k3 k4 k5 k6) <;>
    (first | exact False.elim (by assumption) | (simp only[P,mem_insert,mem_singleton,true_or,or_true]))
  exact j _ _ _ _ _ _ (by simpa using z29 hn1) (by simpa using z2a hm1)
   (by simpa using z29 hn2) (by simpa using z2a hm2)
   (by simpa using z29 hn3) (by simpa using z2a hm3)
 exact (card_le_card g).trans ((card_insert_le _ _).trans (by simp))
set_option maxHeartbeats 800000 in
lemma z34 {α:Type*} [DecidableEq α] {C:Finset α} {a b c d e f:α}
 (h6:({a,b,c,d,e,f}:Finset α)=C) (hdist:#({a,b,c,d,e,f}:Finset α)=6) :
 let V:=C.powerset.filter fun T=>
  ¬(({a,d}:Finset α)⊆T)∧(({b,c}:Finset α)∩T).Nonempty∧
  ¬(({b,e}:Finset α)⊆T)∧(({a,f}:Finset α)∩T).Nonempty∧
  ¬(({c,f}:Finset α)⊆T)∧(({a,e}:Finset α)∩T).Nonempty
 ;#V≤5∧∀ T∈V,#T=3→∃ S∈V,#S=2∧S⊆T:=by
 intro V;have hd:=z32 hdist
 let P:Finset (Finset α):={
  mk6 a b c d e f true true false false false false,
  mk6 a b c d e f true false true false false false,
  mk6 a b c d e f true true true false false false,
  mk6 a b c d e f true true false false false true,
  mk6 a b c d e f true false true false true false
 }
 have g:V⊆P:=fun T hTV=>by
  have j:T⊆{a,b,c,d,e,f}:=h6.symm ▸ mem_powerset.mp (mem_filter.mp hTV).1;have ⟨hn1,hm1,hn2,hm2,hn3,hm3⟩:=(mem_filter.mp hTV).2;rw[z2f j];have k:∀ b1 b2 b3 b4 b5 b6:Bool,
   ¬(b1=true∧b4=true)→(b2=true∨b3=true)→
   ¬(b2=true∧b5=true)→(b1=true∨b6=true)→
   ¬(b3=true∧b6=true)→(b1=true∨b5=true)→
   mk6 a b c d e f b1 b2 b3 b4 b5 b6∈P:=by
   intro b1 b2 b3 b4 b5 b6 k1 k2 k3 k4 k5 k6;cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    (try simp only[Bool.false_eq_true,and_true,and_false,or_true,or_false,
     not_true_eq_false,not_false_eq_true] at k1 k2 k3 k4 k5 k6) <;>
    (first | exact False.elim (by assumption) | (simp only[P,mem_insert,mem_singleton,true_or,or_true]))
  exact k _ _ _ _ _ _ (by simpa using z29 hn1) (by simpa using z2a hm1)
   (by simpa using z29 hn2) (by simpa using z2a hm2)
   (by simpa using z29 hn3) (by simpa using z2a hm3)
 have l:#P≤5:=by
  dsimp only[P];repeat (first | (rw[card_singleton]) | (refine (card_insert_le _ _).trans ?_;apply Nat.succ_le_succ))
 refine ⟨(card_le_card g).trans l,fun T hTV _ => ?_⟩;have m:=g hTV
 have n:∀ S∈P,#S=3→∃ U∈V,#U=2∧U⊆S:=by
  intro S hS _;have o:({a,b}:Finset α)∈V∧#({a,b}:Finset α)=2:=
   ⟨mem_filter.mpr ⟨mem_powerset.mpr (by rw[← h6];intro z hz;simp at hz ⊢;tauto),
    fun h=>by have:=h (by simp:d∈_);simp[hd.2.2.1.symm,hd.2.2.2.2.2.2.1.symm] at this,
    ⟨b,by simp⟩,
    fun h=>by have:=h (by simp:e∈_);simp[hd.2.2.2.1.symm,hd.2.2.2.2.2.2.2.1.symm] at this,
    ⟨a,by simp⟩,
    fun h=>by have:=h (by simp:c∈_);simp[hd.2.1.symm,hd.2.2.2.2.2.1.symm] at this,
    ⟨a,by simp⟩⟩,Finset.card_pair hd.1⟩
  have p:({a,c}:Finset α)∈V∧#({a,c}:Finset α)=2:=
   ⟨mem_filter.mpr ⟨mem_powerset.mpr (by rw[← h6];intro z hz;simp at hz ⊢;tauto),
    fun h=>by have:=h (by simp:d∈_);simp[hd.2.2.1.symm,hd.2.2.2.2.2.2.2.2.2.1.symm] at this,
    ⟨c,by simp⟩,
    fun h=>by have:=h (by simp:b∈_);simp[hd.1.symm,hd.2.2.2.2.2.1] at this,
    ⟨a,by simp⟩,
    fun h=>by have:=h (by simp:f∈_);simp[hd.2.2.2.2.1.symm,hd.2.2.2.2.2.2.2.2.2.2.2.1.symm] at this,
    ⟨a,by simp⟩⟩,Finset.card_pair hd.2.1⟩
  have q:∀ {x y:α} {S:Finset α},x∈S→ y∈S→({x,y}:Finset α)⊆S:=
   fun hx hy z hz=>(mem_insert.mp hz).elim (· ▸ hx) (fun h=>mem_singleton.mp h ▸ hy)
  simp only[P,mem_insert,mem_singleton] at hS;rcases hS with rfl | rfl | rfl | rfl | rfl
  · exact ⟨{a,b},o.1,o.2,q (by simp[mk6]) (by simp[mk6])⟩
  · exact ⟨{a,c},p.1,p.2,q (by simp[mk6]) (by simp[mk6])⟩
  · exact ⟨{a,b},o.1,o.2,q (by simp[mk6]) (by simp[mk6])⟩
  · exact ⟨{a,b},o.1,o.2,q (by simp[mk6]) (by simp[mk6])⟩
  · exact ⟨{a,c},p.1,p.2,q (by simp[mk6]) (by simp[mk6])⟩
 exact n T m ‹_›
lemma z35 {α:Type*} [DecidableEq α] {C:Finset α} {a b c d e f:α}
 (h6:({a,b,c,d,e,f}:Finset α)=C) (hdist:#({a,b,c,d,e,f}:Finset α)=6) :
 let V:=C.powerset.filter fun T=>
  ¬(({a,e}:Finset α)⊆T)∧(({b,c}:Finset α)∩T).Nonempty∧
  ¬(({b,f}:Finset α)⊆T)∧(({a,d}:Finset α)∩T).Nonempty∧
  ¬(({c,d}:Finset α)⊆T)∧(({a,b}:Finset α)∩T).Nonempty
 ;#V≤7∧∀ T∈V,#T=3→∃ S∈V,#S=2∧S⊆T:=by
 intro V;have hd:=z32 hdist;have g:∀ {x y:α} {S:Finset α},x∈S→ y∈S→({x,y}:Finset α)⊆S:=
  fun hx hy z hz=>(mem_insert.mp hz).elim (· ▸ hx) (fun h=>mem_singleton.mp h ▸ hy)
 let P:Finset (Finset α):={
  {a,b},{a,b,c},{a,b,d},{a,c},{a,c,f},{b,d},{b,d,e}
 }
 have j:∀ T∈V,({a,b}:Finset α)⊆T∨({a,c}:Finset α)⊆T∨({b,d}:Finset α)⊆T:=fun T hTV=>by
  have ⟨_,hm1,_,hm2,_,hm3⟩:=(mem_filter.mp hTV).2;by_cases ha:a∈T
  · by_cases hb:b∈T
    · exact Or.inl (g ha hb)
    · exact Or.inr (Or.inl (g ha ((z2a hm1).resolve_left hb)))
  · exact Or.inr (Or.inr (g ((z2a hm3).resolve_left ha) ((z2a hm2).resolve_left ha)))
 have k:V⊆P:=fun T hTV=>by
  have l:T⊆{a,b,c,d,e,f}:=h6.symm ▸ mem_powerset.mp (mem_filter.mp hTV).1;have ⟨hn1,hm1,hn2,hm2,hn3,hm3⟩:=(mem_filter.mp hTV).2;have m:∀ S:Finset α,(∀ z∈T,z∈S)→(∀ z∈S,z∈T)→ T=S:=
   fun S h1 h2=>Finset.ext fun z=>⟨h1 z,h2 z⟩
  by_cases ha:a∈T
  · have he:e∉T:=fun h=>z29 hn1 ⟨ha,h⟩
    by_cases hb:b∈T
    · have hf:f∉T:=fun h=>z29 hn2 ⟨hb,h⟩
      by_cases hc:c∈T
      · have n:d∉T:=fun h=>z29 hn3 ⟨hc,h⟩
        have:T={a,b,c}:=m _
         (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz n | exact absurd hz he | exact absurd hz hf | simp)
         (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
        rw[this];simp[P]
      · by_cases n:d∈T
        · have:T={a,b,d}:=m _
           (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz hc | exact absurd hz he | exact absurd hz hf | simp)
           (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
          rw[this];simp[P]
        · have:T={a,b}:=m _
           (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz hc | exact absurd hz n | exact absurd hz he | exact absurd hz hf | simp)
           (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
          rw[this];simp[P]
    · have hc:c∈T:=(z2a hm1).resolve_left hb
      have n:d∉T:=fun h=>z29 hn3 ⟨hc,h⟩;by_cases hf:f∈T
      · have:T={a,c,f}:=m _
         (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz hb | exact absurd hz n | exact absurd hz he | simp)
         (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
        rw[this];simp[P]
      · have:T={a,c}:=m _
         (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz hb | exact absurd hz n | exact absurd hz he | exact absurd hz hf | simp)
         (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
        rw[this];simp[P]
  · have hb:b∈T:=(z2a hm3).resolve_left ha
    have n:d∈T:=(z2a hm2).resolve_left ha;have hc:c∉T:=fun h=>z29 hn3 ⟨h,n ⟩;have hf:f∉T:=fun h=>z29 hn2 ⟨hb,h⟩;by_cases he:e∈T
    · have:T={b,d,e}:=m _
       (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz ha | exact absurd hz hc | exact absurd hz hf | simp)
       (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
      rw[this];simp[P]
    · have:T={b,d}:=m _
       (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz ha | exact absurd hz hc | exact absurd hz he | exact absurd hz hf | simp)
       (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
      rw[this];simp[P]
 have o:#P≤7:=by
  dsimp only[P];repeat (first | (rw[card_singleton]) | (refine (card_insert_le _ _).trans ?_;apply Nat.succ_le_succ))
 refine ⟨(card_le_card k).trans o,fun T hTV _ => ?_⟩;rcases j T hTV with h | h | h
 · refine ⟨{a,b},mem_filter.mpr ⟨mem_powerset.mpr (fun z hz=>by rw[← h6];simp only[mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl <;> simp),
    fun hs=>by have:=hs (by simp:e∈_);simp[hd.2.2.2.1.symm,hd.2.2.2.2.2.2.2.1.symm] at this,
    ⟨b,by simp⟩,
    fun hs=>by have:=hs (by simp:f∈_);simp[hd.2.2.2.2.1.symm,hd.2.2.2.2.2.2.2.2.1.symm] at this,
    ⟨a,by simp⟩,
    fun hs=>by have:=hs (by simp:c∈_);simp[hd.2.1.symm,hd.2.2.2.2.2.1.symm] at this,
    ⟨a,by simp⟩⟩,Finset.card_pair hd.1,h⟩
 · refine ⟨{a,c},mem_filter.mpr ⟨mem_powerset.mpr (fun z hz=>by rw[← h6];simp only[mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl <;> simp),
    fun hs=>by have:=hs (by simp:e∈_);simp[hd.2.2.2.1.symm,hd.2.2.2.2.2.2.2.2.2.2.1.symm] at this,
    ⟨c,by simp⟩,
    fun hs=>by have:=hs (by simp:b∈_);simp[hd.1.symm,hd.2.2.2.2.2.1] at this,
    ⟨a,by simp⟩,
    fun hs=>by have:=hs (by simp:d∈_);simp[hd.2.2.1.symm,hd.2.2.2.2.2.2.2.2.2.1.symm] at this,
    ⟨a,by simp⟩⟩,Finset.card_pair hd.2.1,h⟩
 · refine ⟨{b,d},mem_filter.mpr ⟨mem_powerset.mpr (fun z hz=>by rw[← h6];simp only[mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl <;> simp),
    fun hs=>by have:=hs (by simp:a∈_);simp[hd.1,hd.2.2.1] at this,
    ⟨b,by simp⟩,
    fun hs=>by have:=hs (by simp:f∈_);simp[hd.2.2.2.2.2.2.2.2.1.symm,hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm] at this,
    ⟨d,by simp⟩,
    fun hs=>by have:=hs (by simp:c∈_);simp[hd.2.2.2.2.2.1.symm,hd.2.2.2.2.2.2.2.2.2.1] at this,
    ⟨b,by simp⟩⟩,Finset.card_pair hd.2.2.2.2.2.2.1,h⟩
lemma z36 {α:Type*} [DecidableEq α] {C:Finset α} {a b c d e f:α}
 (h6:({a,b,c,d,e,f}:Finset α)=C) (hdist:#({a,b,c,d,e,f}:Finset α)=6) :
 let V:=C.powerset.filter fun T=>
  ¬(({a,d}:Finset α)⊆T)∧(({b,c}:Finset α)∩T).Nonempty∧
  ¬(({b,e}:Finset α)⊆T)∧(({a,c}:Finset α)∩T).Nonempty∧
  ¬(({c,f}:Finset α)⊆T)∧(({a,b}:Finset α)∩T).Nonempty
 ;#V≤7∧∀ T∈V,#T=3→∃ S∈V,#S=2∧S⊆T:=by
 intro V;have hd:=z32 hdist;have g:∀ {x y:α} {S:Finset α},x∈S→ y∈S→({x,y}:Finset α)⊆S:=
  fun hx hy z hz=>(mem_insert.mp hz).elim (· ▸ hx) (fun h=>mem_singleton.mp h ▸ hy)
 let P:Finset (Finset α):={
  {a,b},{a,b,c},{a,b,f},{a,c},{a,c,e},{b,c},{b,c,d}
 }
 have j:∀ T∈V,({a,b}:Finset α)⊆T∨({a,c}:Finset α)⊆T∨({b,c}:Finset α)⊆T:=fun T hTV=>by
  have ⟨_,hm1,_,hm2,_,hm3⟩:=(mem_filter.mp hTV).2;by_cases ha:a∈T
  · by_cases hb:b∈T
    · exact Or.inl (g ha hb)
    · exact Or.inr (Or.inl (g ha ((z2a hm1).resolve_left hb)))
  · exact Or.inr (Or.inr (g ((z2a hm3).resolve_left ha) ((z2a hm2).resolve_left ha)))
 have k:V⊆P:=fun T hTV=>by
  have l:T⊆{a,b,c,d,e,f}:=h6.symm ▸ mem_powerset.mp (mem_filter.mp hTV).1;have ⟨hn1,hm1,hn2,hm2,hn3,hm3⟩:=(mem_filter.mp hTV).2;have m:∀ S:Finset α,(∀ z∈T,z∈S)→(∀ z∈S,z∈T)→ T=S:=
   fun S h1 h2=>Finset.ext fun z=>⟨h1 z,h2 z⟩
  by_cases ha:a∈T
  · have n:d∉T:=fun h=>z29 hn1 ⟨ha,h⟩
    by_cases hb:b∈T
    · have he:e∉T:=fun h=>z29 hn2 ⟨hb,h⟩
      by_cases hc:c∈T
      · have hf:f∉T:=fun h=>z29 hn3 ⟨hc,h⟩
        have:T={a,b,c}:=m _
         (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz n | exact absurd hz he | exact absurd hz hf | simp)
         (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
        rw[this];simp[P]
      · by_cases hf:f∈T
        · have:T={a,b,f}:=m _
           (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz hc | exact absurd hz n | exact absurd hz he | simp)
           (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
          rw[this];simp[P]
        · have:T={a,b}:=m _
           (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz hc | exact absurd hz n | exact absurd hz he | exact absurd hz hf | simp)
           (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
          rw[this];simp[P]
    · have hc:c∈T:=(z2a hm1).resolve_left hb
      have hf:f∉T:=fun h=>z29 hn3 ⟨hc,h⟩;by_cases he:e∈T
      · have:T={a,c,e}:=m _
         (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz hb | exact absurd hz n | exact absurd hz hf | simp)
         (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
        rw[this];simp[P]
      · have:T={a,c}:=m _
         (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz hb | exact absurd hz n | exact absurd hz he | exact absurd hz hf | simp)
         (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
        rw[this];simp[P]
  · have hb:b∈T:=(z2a hm3).resolve_left ha
    have hc:c∈T:=(z2a hm2).resolve_left ha;have he:e∉T:=fun h=>z29 hn2 ⟨hb,h⟩;have hf:f∉T:=fun h=>z29 hn3 ⟨hc,h⟩;by_cases n:d∈T
    · have:T={b,c,d}:=m _
       (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz ha | exact absurd hz he | exact absurd hz hf | simp)
       (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
      rw[this];simp[P]
    · have:T={b,c}:=m _
       (fun z hz=>by have:=l hz;simp only[mem_insert,mem_singleton] at this ⊢;rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hz ha | exact absurd hz n | exact absurd hz he | exact absurd hz hf | simp)
       (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
      rw[this];simp[P]
 have o:#P≤7:=by
  dsimp only[P];repeat (first | (rw[card_singleton]) | (refine (card_insert_le _ _).trans ?_;apply Nat.succ_le_succ))
 refine ⟨(card_le_card k).trans o,fun T hTV _ => ?_⟩;rcases j T hTV with h | h | h
 · refine ⟨{a,b},mem_filter.mpr ⟨mem_powerset.mpr (fun z hz=>by rw[← h6];simp only[mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl <;> simp),
    fun hs=>by have:=hs (by simp:d∈_);simp[hd.2.2.1.symm,hd.2.2.2.2.2.2.1.symm] at this,
    ⟨b,by simp⟩,
    fun hs=>by have:=hs (by simp:e∈_);simp[hd.2.2.2.1.symm,hd.2.2.2.2.2.2.2.1.symm] at this,
    ⟨a,by simp⟩,
    fun hs=>by have:=hs (by simp:c∈_);simp[hd.2.1.symm,hd.2.2.2.2.2.1.symm] at this,
    ⟨a,by simp⟩⟩,Finset.card_pair hd.1,h⟩
 · refine ⟨{a,c},mem_filter.mpr ⟨mem_powerset.mpr (fun z hz=>by rw[← h6];simp only[mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl <;> simp),
    fun hs=>by have:=hs (by simp:d∈_);simp[hd.2.2.1.symm,hd.2.2.2.2.2.2.2.2.2.1.symm] at this,
    ⟨c,by simp⟩,
    fun hs=>by have:=hs (by simp:b∈_);simp[hd.1.symm,hd.2.2.2.2.2.1] at this,
    ⟨a,by simp⟩,
    fun hs=>by have:=hs (by simp:f∈_);simp[hd.2.2.2.2.1.symm,hd.2.2.2.2.2.2.2.2.2.2.2.1.symm] at this,
    ⟨a,by simp⟩⟩,Finset.card_pair hd.2.1,h⟩
 · refine ⟨{b,c},mem_filter.mpr ⟨mem_powerset.mpr (fun z hz=>by rw[← h6];simp only[mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl <;> simp),
    fun hs=>by have:=hs (by simp:a∈_);simp[hd.1,hd.2.1] at this,
    ⟨b,by simp⟩,
    fun hs=>by have:=hs (by simp:e∈_);simp[hd.2.2.2.2.2.2.2.1.symm,hd.2.2.2.2.2.2.2.2.2.2.1.symm] at this,
    ⟨c,by simp⟩,
    fun hs=>by have:=hs (by simp:f∈_);simp[hd.2.2.2.2.2.2.2.2.1.symm,hd.2.2.2.2.2.2.2.2.2.2.2.1.symm] at this,
    ⟨b,by simp⟩⟩,Finset.card_pair hd.2.2.2.2.2.1,h⟩
lemma z37 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1)
 (hR2_card:#(F.filter fun r=>#r.1=2)=2)
 (hC6:#((F.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)=6) :
 ∑ r∈F,z5 r≤1 / 4:=by
 let R2:=F.filter fun r=>#r.1=2
 let C:=R2.biUnion fun r=>r.1∪r.2
 have g:R2⊆F:=filter_subset _ _;have j:C⊆E:=biUnion_subset.mpr fun r hr=>
  union_subset (hsub r (g hr)).1 (hsub r (g hr)).2.1
 have k:∀ r∈R2,#r.1=2∧#r.2=2:=fun r hr=>
  ⟨(mem_filter.mp hr).2,(hbal r (g hr)).1.symm.trans (mem_filter.mp hr).2⟩
 have l:∀ r∈F\R2,#r.1=#r.2∧3≤#r.1:=fun r hr=>by
  have ⟨hF,hn⟩:=mem_sdiff.mp hr;have h2:#r.1≠2:=fun h=>hn (mem_filter.mpr ⟨hF,h⟩)
  exact ⟨(hbal r hF).1,by have:=(hbal r hF).2;omega⟩
 have m:=z18 j g hsub hcross
  (fun r hr=>⟨fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_left _ hx⟩,
   fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_right _ hx⟩⟩)
  (fun r hr=>⟨card_pos.mp (by rw[(k r hr).1];norm_num),
   card_pos.mp (by rw[(k r hr).2];norm_num)⟩)
 dsimp only at m;rcases card_eq_two.mp hR2_card with ⟨r1,r2,h12,hReq⟩
 have n:r1∈R2:=by change r1∈F.filter _;rw[hReq];simp
 have o:r2∈R2:=by change r2∈F.filter _;rw[hReq];simp
 have p:C=(r1.1∪r1.2)∪(r2.1∪r2.2):=by
  ext x;simp only[C,mem_biUnion,mem_union];constructor
  · rintro ⟨r,hr,hx⟩;rcases (by change r∈F.filter _ at hr;rw[hReq] at hr;simpa using hr:r=r1∨r=r2) with rfl | rfl;exact Or.inl hx;exact Or.inr hx
  · rintro (h | h);exact ⟨r1,n,h⟩;exact ⟨r2,o,h⟩
 rcases (hcross r1 (g n) r2 (g o) h12).1 with ⟨a,ha⟩;rcases (hcross r2 (g o) r1 (g n) h12.symm).1 with ⟨b,hb⟩;have ⟨ha1,ha2⟩:=mem_inter.mp ha;have ⟨hb2,hb1⟩:=mem_inter.mp hb;rcases z25 (k r1 n).1 ha1 with ⟨c,_,hr11⟩;rcases z25 (k r1 n).2 hb1 with ⟨d,_,hr12⟩;rcases z25 (k r2 o).1 hb2 with ⟨e,_,hr21⟩;rcases z25 (k r2 o).2 ha2 with ⟨f,_,hr22⟩
 have h6:({a,b,c,d,e,f}:Finset (ZMod N))=C:=by
  rw[p,hr11,hr12,hr21,hr22];ext z;simp only[mem_union,mem_insert,mem_singleton];tauto
 have q:=z31 h6 (h6.symm ▸ hC6);dsimp only at q
 let V:=C.powerset.filter fun T=>∀ r∈R2,¬(r.1⊆T)∧(r.2∩T).Nonempty
 have s:V=C.powerset.filter (fun T=>
  ¬(({a,c}:Finset (ZMod N))⊆T)∧(({b,d}:Finset (ZMod N))∩T).Nonempty∧
  ¬(({b,e}:Finset (ZMod N))⊆T)∧(({a,f}:Finset (ZMod N))∩T).Nonempty):=by
  ext T;simp only[V,mem_filter];constructor
  · rintro ⟨hT,hc⟩;have h1:=hc r1 n;have h2:=hc r2 o;rw[hr11,hr12] at h1;rw[hr21,hr22] at h2;exact ⟨hT,h1.1,h1.2,h2.1,h2.2⟩
  · rintro ⟨hT,p1,p2,p3,p4⟩;refine ⟨hT,fun r hr=>?_⟩
    rcases (by change r∈F.filter _ at hr;rw[hReq] at hr;simpa using hr:r=r1∨r=r2) with rfl | rfl
    · rw[hr11,hr12];exact ⟨p1,p2⟩
    · rw[hr21,hr22];exact ⟨p3,p4⟩
 have hhalf:=z30 hEA hA hinj j hC6 g hsub hcross hdisp l (V:=V)
  (fun T hTV=>mem_powerset.mp (mem_filter.mp hTV).1)
  (s.symm ▸ q.2) m.1
 have hVc:(#V:ℚ)≤16:=by exact_mod_cast (s.symm ▸ q.1)
 have t: ∑ r∈R2,z5 r=2 / 16:=by
  rw[sum_congr rfl fun r hr=>z19 (k r hr).1 (k r hr).2,sum_const,nsmul_eq_mul,hR2_card];norm_num
 have u:(2:ℚ)^(-(#C:ℤ))=1 / 64:=by rw[hC6];norm_num
 have v:=m.2;rw[t,u] at v;linarith
lemma z38 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1)
 (hR2_card:#(F.filter fun r=>#r.1=2)=3)
 (hC6:#((F.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)=6) :
 ∑ r∈F,z5 r≤1 / 4:=by
 let R2:=F.filter fun r=>#r.1=2
 let C:=R2.biUnion fun r=>r.1∪r.2
 have g:R2⊆F:=filter_subset _ _;have hCE:C⊆E:=biUnion_subset.mpr fun r hr=>
  union_subset (hsub r (g hr)).1 (hsub r (g hr)).2.1
 have j:∀ r∈R2,#r.1=2∧#r.2=2:=fun r hr=>
  ⟨(mem_filter.mp hr).2,(hbal r (g hr)).1.symm.trans (mem_filter.mp hr).2⟩
 have l:∀ (F':Finset (SRow (ZMod N))) (δ':ZMod N),
  (∀ r∈F',r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→ z4 F' →
  (∀ r∈F',∑ x∈r.1,x - ∑ x∈r.2,x=δ')→(∀ r∈F',#r.1=#r.2∧2≤#r.1)→
  ∀ (p1 p2 p3:SRow (ZMod N)) (a b c d e f:ZMod N),
   F'.filter (fun r=>#r.1=2)={p1,p2,p3}→ p1≠ p2→ p1≠ p3→ p2≠ p3→
   ({a,b,c,d,e,f}:Finset (ZMod N))=(F'.filter fun r=>#r.1=2).biUnion (fun r=>r.1∪r.2)→
   #((F'.filter fun r=>#r.1=2).biUnion fun r=>r.1∪r.2)=6→
   ((p1=({a,c},{b,d})∧p2=({b,e},{a,f})∧p3=({d,f},{c,e}))∨
    (p1=({a,d},{b,c})∧p2=({b,e},{a,f})∧p3=({c,f},{a,e}))∨
    (p1=({a,e},{b,c})∧p2=({b,f},{a,d})∧p3=({c,d},{a,b}))∨
    (p1=({a,d},{b,c})∧p2=({b,e},{a,c})∧p3=({c,f},{a,b})))→
   ∑ r∈F',z5 r≤1 / 4:=by
  intro F' δ' hsub' hcr' hdisp' hbal' p1 p2 p3 a b c d e f hReq' h12' h13' h23' h6' hC6' hcy
  let R2':=F'.filter fun r=>#r.1=2
  let C':=R2'.biUnion fun r=>r.1∪r.2
  have m:R2' ⊆F':=filter_subset _ _;have n:C' ⊆E:=biUnion_subset.mpr fun r hr=>
   union_subset (hsub' r (m hr)).1 (hsub' r (m hr)).2.1
  have o:∀ r∈R2',#r.1=2∧#r.2=2:=fun r hr=>
   ⟨(mem_filter.mp hr).2,(hbal' r (m hr)).1.symm.trans (mem_filter.mp hr).2⟩
  have q:∀ r∈F' \R2',#r.1=#r.2∧3≤#r.1:=fun r hr=>by
   have ⟨hF,hn⟩:=mem_sdiff.mp hr;have h2:#r.1≠2:=fun h=>hn (mem_filter.mpr ⟨hF,h⟩)
   exact ⟨(hbal' r hF).1,by have:=(hbal' r hF).2;omega⟩
  have hg:=z18 n m hsub' hcr'
   (fun r hr=>⟨fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_left _ hx⟩,
    fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_right _ hx⟩⟩)
   (fun r hr=>⟨card_pos.mp (by rw[(o r hr).1];norm_num),
    card_pos.mp (by rw[(o r hr).2];norm_num)⟩)
  dsimp only at hg
  have hh:#R2' =3:=by
   show #(F'.filter fun r=>#r.1=2)=3;rw[hReq',card_insert_of_notMem (by simp[h12',h13']),Finset.card_pair h23']
  have hi: ∑ r∈R2',z5 r=3 / 16:=by
   rw[sum_congr rfl fun r hr=>z19 (o r hr).1 (o r hr).2,sum_const,nsmul_eq_mul,hh];norm_num
  have hj:(2:ℚ)^(-(#C':ℤ))=1 / 64:=by rw[hC6'];norm_num
  let V':=C'.powerset.filter fun T=>∀ r∈R2',¬(r.1⊆T)∧(r.2∩T).Nonempty
  have hk:p1∈R2':=by change p1∈F'.filter _;rw[hReq'];simp
  have hl:p2∈R2':=by change p2∈F'.filter _;rw[hReq'];simp
  have ho:p3∈R2':=by change p3∈F'.filter _;rw[hReq'];simp
  have hF_eq: ∑ r∈F',z5 r=3 / 16+(1 / 64)* ∑ T∈V',
   ∑ s∈(((F' \R2').filter fun r=>r.1∩C' ⊆T∧Disjoint r.2 T).image fun r=>(r.1\C',r.2\C')),z5 s:=by
   have:=hg.2;rw[hi,hj] at this;exact this
  rcases hcy with ⟨e1,e2,e3⟩ | ⟨e1,e2,e3⟩ | ⟨e1,e2,e3⟩ | ⟨e1,e2,e3⟩
  · have ht:V' =C'.powerset.filter (fun T=>
     ¬(({a,c}:Finset (ZMod N))⊆T)∧(({b,d}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({b,e}:Finset (ZMod N))⊆T)∧(({a,f}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({d,f}:Finset (ZMod N))⊆T)∧(({c,e}:Finset (ZMod N))∩T).Nonempty):=by
     ext T;simp only[V',mem_filter];constructor
     · rintro ⟨hT,hc⟩;have k1:=hc p1 hk;have k2:=hc p2 hl;have k3:=hc p3 ho;rw[e1] at k1;rw[e2] at k2;rw[e3] at k3;exact ⟨hT,k1.1,k1.2,k2.1,k2.2,k3.1,k3.2⟩
     · rintro ⟨hT,k1,k2,k3,k4,k5,k6⟩;refine ⟨hT,fun r hr=>?_⟩
       rcases (by change r∈F'.filter _ at hr;rw[hReq'] at hr;simpa using hr:r=p1∨r=p2∨r=p3) with rfl | rfl | rfl
       · rw[e1];exact ⟨k1,k2⟩
       · rw[e2];exact ⟨k3,k4⟩
       · rw[e3];exact ⟨k5,k6⟩
    have haa:#V' ≤2:=ht.symm ▸ z33 h6'
    have hle1:∀ T∈V',∑ s∈(((F' \R2').filter fun r=>r.1∩C' ⊆T∧Disjoint r.2 T).image fun r=>(r.1\C',r.2\C')),z5 s≤1:=by
     intro T hTV;by_cases hfs:∃ s0∈(((F' \R2').filter fun r=>r.1∩C' ⊆T∧Disjoint r.2 T).image fun r=>(r.1\C',r.2\C')),s0.1=∅∨s0.2=∅
     · rcases hfs with ⟨s0,hs0,he⟩;have h:=z1b (hg.1 T hTV).2 hs0 he;rw[h,sum_singleton];unfold z5
       have h1le:(1:ℚ)≤(2:ℚ)^(#s0.1+#s0.2):=by exact_mod_cast Nat.one_le_pow _ _ (by norm_num:0<2)
       exact (one_div_le_one_div_of_le (by norm_num:(0:ℚ)<1) h1le).trans (by norm_num)
     · push Not at hfs;exact (z15 (hg.1 T hTV).1 hfs (hg.1 T hTV).2).trans (by norm_num)
    have hsum: ∑ T∈V',∑ s∈(((F' \R2').filter fun r=>r.1∩C' ⊆T∧Disjoint r.2 T).image fun r=>(r.1\C',r.2\C')),z5 s≤2:=
     (sum_le_sum hle1).trans (by simp;exact_mod_cast haa)
    linarith
  · have ht:V' =C'.powerset.filter (fun T=>
     ¬(({a,d}:Finset (ZMod N))⊆T)∧(({b,c}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({b,e}:Finset (ZMod N))⊆T)∧(({a,f}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({c,f}:Finset (ZMod N))⊆T)∧(({a,e}:Finset (ZMod N))∩T).Nonempty):=by
     ext T;simp only[V',mem_filter];constructor
     · rintro ⟨hT,hc⟩;have k1:=hc p1 hk;have k2:=hc p2 hl;have k3:=hc p3 ho;rw[e1] at k1;rw[e2] at k2;rw[e3] at k3;exact ⟨hT,k1.1,k1.2,k2.1,k2.2,k3.1,k3.2⟩
     · rintro ⟨hT,k1,k2,k3,k4,k5,k6⟩;refine ⟨hT,fun r hr=>?_⟩
       rcases (by change r∈F'.filter _ at hr;rw[hReq'] at hr;simpa using hr:r=p1∨r=p2∨r=p3) with rfl | rfl | rfl
       · rw[e1];exact ⟨k1,k2⟩
       · rw[e2];exact ⟨k3,k4⟩
       · rw[e3];exact ⟨k5,k6⟩
    have hVp:=z34 h6' (h6'.symm ▸ hC6');dsimp only at hVp;have hag:=z30 hEA hA hinj n hC6' m hsub' hcr' hdisp' q (V:=V')
     (fun T hTV=>mem_powerset.mp (mem_filter.mp hTV).1) (ht.symm ▸ hVp.2) hg.1
    have hVc:(#V':ℚ)≤5:=by exact_mod_cast (ht.symm ▸ hVp.1)
    linarith
  · have ht:V' =C'.powerset.filter (fun T=>
     ¬(({a,e}:Finset (ZMod N))⊆T)∧(({b,c}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({b,f}:Finset (ZMod N))⊆T)∧(({a,d}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({c,d}:Finset (ZMod N))⊆T)∧(({a,b}:Finset (ZMod N))∩T).Nonempty):=by
     ext T;simp only[V',mem_filter];constructor
     · rintro ⟨hT,hc⟩;have k1:=hc p1 hk;have k2:=hc p2 hl;have k3:=hc p3 ho;rw[e1] at k1;rw[e2] at k2;rw[e3] at k3;exact ⟨hT,k1.1,k1.2,k2.1,k2.2,k3.1,k3.2⟩
     · rintro ⟨hT,k1,k2,k3,k4,k5,k6⟩;refine ⟨hT,fun r hr=>?_⟩
       rcases (by change r∈F'.filter _ at hr;rw[hReq'] at hr;simpa using hr:r=p1∨r=p2∨r=p3) with rfl | rfl | rfl
       · rw[e1];exact ⟨k1,k2⟩
       · rw[e2];exact ⟨k3,k4⟩
       · rw[e3];exact ⟨k5,k6⟩
    have hVp:=z35 h6' (h6'.symm ▸ hC6');dsimp only at hVp;have hag:=z30 hEA hA hinj n hC6' m hsub' hcr' hdisp' q (V:=V')
     (fun T hTV=>mem_powerset.mp (mem_filter.mp hTV).1) (ht.symm ▸ hVp.2) hg.1
    have hVc:(#V':ℚ)≤7:=by exact_mod_cast (ht.symm ▸ hVp.1)
    linarith
  · have ht:V' =C'.powerset.filter (fun T=>
     ¬(({a,d}:Finset (ZMod N))⊆T)∧(({b,c}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({b,e}:Finset (ZMod N))⊆T)∧(({a,c}:Finset (ZMod N))∩T).Nonempty∧
     ¬(({c,f}:Finset (ZMod N))⊆T)∧(({a,b}:Finset (ZMod N))∩T).Nonempty):=by
     ext T;simp only[V',mem_filter];constructor
     · rintro ⟨hT,hc⟩;have k1:=hc p1 hk;have k2:=hc p2 hl;have k3:=hc p3 ho;rw[e1] at k1;rw[e2] at k2;rw[e3] at k3;exact ⟨hT,k1.1,k1.2,k2.1,k2.2,k3.1,k3.2⟩
     · rintro ⟨hT,k1,k2,k3,k4,k5,k6⟩;refine ⟨hT,fun r hr=>?_⟩
       rcases (by change r∈F'.filter _ at hr;rw[hReq'] at hr;simpa using hr:r=p1∨r=p2∨r=p3) with rfl | rfl | rfl
       · rw[e1];exact ⟨k1,k2⟩
       · rw[e2];exact ⟨k3,k4⟩
       · rw[e3];exact ⟨k5,k6⟩
    have hVp:=z36 h6' (h6'.symm ▸ hC6');dsimp only at hVp;have hag:=z30 hEA hA hinj n hC6' m hsub' hcr' hdisp' q (V:=V')
     (fun T hTV=>mem_powerset.mp (mem_filter.mp hTV).1) (ht.symm ▸ hVp.2) hg.1
    have hVc:(#V':ℚ)≤7:=by exact_mod_cast (ht.symm ▸ hVp.1)
    linarith
 let pc (x:ZMod N):=(R2.filter fun r=>x∈r.1).card
 let qc (x:ZMod N):=(R2.filter fun r=>x∈r.2).card
 have hai: ∑ x∈C,pc x*qc x= ∑ p∈R2.offDiag,#(p.1.1∩p.2.2):=by
  have h1:∀ x∈C,pc x*qc x=(R2.offDiag.filter fun p=>x∈p.1.1∩p.2.2).card:=fun x _ => by
   have heq:R2.offDiag.filter (fun p=>x∈p.1.1∩p.2.2)=
    (R2.filter fun r=>x∈r.1)×ˢ (R2.filter fun r=>x∈r.2):=by
    ext ⟨r1,r2⟩;simp only[mem_filter,mem_offDiag,mem_product,mem_inter];exact ⟨fun ⟨⟨h1,h2,_⟩,hx1,hx2⟩=>⟨⟨h1,hx1⟩,⟨h2,hx2⟩⟩,
     fun ⟨⟨h1,hx1⟩,⟨h2,hx2⟩⟩=>⟨⟨h1,h2,fun he=>disjoint_left.mp (hsub r1 (g h1)).2.2 hx1 (he ▸ hx2)⟩,hx1,hx2⟩⟩
   rw[heq,card_product]
  rw[sum_congr rfl h1];simp_rw[card_filter];rw[sum_comm];refine sum_congr rfl fun p hp=>?_;have hak:p.1.1∩p.2.2⊆C:=fun x hx=>
   mem_biUnion.mpr ⟨p.1,(mem_offDiag.mp hp).1,Finset.mem_union_left _ (mem_inter.mp hx).1⟩
  rw[← card_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hak]
 have hal:∀ x∈C,1≤ pc x+qc x∧pc x+qc x≤3∧pc x*qc x≤ pc x+qc x - 1:=fun x hx=>by
  have hd:Disjoint (R2.filter fun r=>x∈r.1) (R2.filter fun r=>x∈r.2):=
   disjoint_left.mpr fun r h1 h2=>disjoint_left.mp (hsub r (g (mem_filter.mp h1).1)).2.2
    (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hle:pc x+qc x≤3:=by
   dsimp[pc,qc];rw[← card_union_of_disjoint hd];exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hR2_card.le
  have hge:1≤ pc x+qc x:=by
   rcases mem_biUnion.mp hx with ⟨r,hr,hxr⟩;rcases mem_union.mp hxr with h1 | h2
   · have:0< pc x:=card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,h1⟩⟩;omega
   · have:0< qc x:=card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,h2⟩⟩;omega
  have hmul:∀ u v:ℕ,1≤ u+v→ u+v≤3→ u*v≤ u+v - 1:=fun u v h1 h2=>by
   have:u≤3:=by omega
   have:v≤3:=by omega
   interval_cases u <;> interval_cases v <;> omega
  exact ⟨hge,hle,hmul _ _ hge hle⟩
 have hsum_inc: ∑ x∈C,(pc x+qc x)=12:=by
  rw[sum_add_distrib];have hap:∀ (f:SRow (ZMod N)→ Finset (ZMod N)),
   (∀ r∈R2,f r⊆C∧#(f r)=2)→ ∑ x∈C,(R2.filter fun r=>x∈f r).card=6:=by
   intro f hf;simp_rw[card_filter];rw[sum_comm]
   calc ∑ r∈R2,∑ x∈C,(if x∈f r then 1 else 0)
       = ∑ r∈R2,#(f r):=sum_congr rfl fun r hr=>by
           rw[← card_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (hf r hr).1]
     _ = ∑ _r∈R2,2:=sum_congr rfl fun r hr=>(hf r hr).2
     _ = 6:=by rw[sum_const,nsmul_eq_mul,show #R2=3 from hR2_card];norm_num
  have h1:=hap Prod.fst (fun r hr=>⟨fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_left _ hx⟩,(j r hr).1⟩);have h2:=hap Prod.snd (fun r hr=>⟨fun x hx=>mem_biUnion.mpr ⟨r,hr,Finset.mem_union_right _ hx⟩,(j r hr).2⟩);dsimp[pc,qc];omega
 have haq: ∑ x∈C,(pc x+qc x - 1)=6:=by
  have h: ∑ x∈C,(pc x+qc x - 1)+#C= ∑ x∈C,(pc x+qc x):=by
   calc _ = ∑ x∈C,((pc x+qc x - 1)+1):=by rw[sum_add_distrib,sum_const,smul_eq_mul,mul_one]
     _ = _:=sum_congr rfl fun x hx=>Nat.sub_add_cancel (hal x hx).1
  rw[hC6] at h;omega
 have har:∀ p∈R2.offDiag,1≤#(p.1.1∩p.2.2):=fun p hp=>
  card_pos.mpr (hcross p.1 (g (mem_offDiag.mp hp).1) p.2 (g (mem_offDiag.mp hp).2.1) (mem_offDiag.mp hp).2.2).1
 have has:R2.offDiag.card=6:=by rw[offDiag_card,hR2_card]
 have hat:∀ r1∈R2,∀ r2∈R2,r1≠ r2→#(r1.1∩r2.2)=1:=by
  have hall:∀ p∈R2.offDiag,#(p.1.1∩p.2.2)=1:=by
   have hav: ∑ p∈R2.offDiag,#(p.1.1∩p.2.2)≤6:=
    hai.symm.trans_le ((sum_le_sum fun x hx=>(hal x hx).2.2).trans haq.le)
   have haw:6≤ ∑ p∈R2.offDiag,#(p.1.1∩p.2.2):=by
    rw[← has];exact (by simp:R2.offDiag.card= ∑ _p∈R2.offDiag,1).trans_le (sum_le_sum har)
   have heq: ∑ p∈R2.offDiag,#(p.1.1∩p.2.2)= ∑ _p∈R2.offDiag,1:=by simp[has];omega
   intro p hp;have hle:=(Finset.sum_eq_sum_iff_of_le har).mp heq.symm p hp;exact hle.symm
  exact fun r1 h1 r2 h2 hne=>hall (r1,r2) (mem_offDiag.mpr ⟨h1,h2,hne⟩)
 have hax:∀ x∈C,pc x*qc x=pc x+qc x - 1:=by
  have haw:6≤ ∑ x∈C,pc x*qc x:=by
   rw[hai,← has];exact (by simp:R2.offDiag.card= ∑ _p∈R2.offDiag,1).trans_le (sum_le_sum har)
  have hav: ∑ x∈C,pc x*qc x≤ ∑ x∈C,(pc x+qc x - 1):=sum_le_sum fun x hx=>(hal x hx).2.2
  have heq: ∑ x∈C,pc x*qc x= ∑ x∈C,(pc x+qc x - 1):=by omega
  exact (Finset.sum_eq_sum_iff_of_le fun x hx=>(hal x hx).2.2).mp heq
 let X:=C.filter fun x=>pc x+qc x=3
 let Y:=C.filter fun x=>pc x+qc x=2
 let Z:=C.filter fun x=>pc x+qc x=1
 have hay:∀ x∈X,(pc x=1∧qc x=2)∨(pc x=2∧qc x=1):=fun x hx=>by
  have hm:=hax x (mem_filter.mp hx).1;have hs:=(mem_filter.mp hx).2
  have haz:pc x=0∨pc x=1∨pc x=2∨pc x=3:=by omega
  rcases haz with h | h | h | h <;> rw[h] at hm hs <;> omega
 have hba:∀ x∈Y,pc x=1∧qc x=1:=fun x hx=>by
  have hm:=hax x (mem_filter.mp hx).1;have hs:=(mem_filter.mp hx).2
  have haz:pc x=0∨pc x=1∨pc x=2:=by omega
  rcases haz with h | h | h <;> rw[h] at hm hs <;> omega
 have hC_part:#X+#Y+#Z=6∧3*#X+2*#Y+#Z=12:=by
  have h1:#X+#Y+#Z=#C:=by
   have d12:Disjoint X Y:=disjoint_left.mpr fun x h1 h2=>by
    have:=(mem_filter.mp h1).2;have:=(mem_filter.mp h2).2;omega
   have d123:Disjoint (X∪Y) Z:=disjoint_left.mpr fun x h1 h2=>by
    have:=(mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h <;> have:=(mem_filter.mp h).2 <;> omega
   have heq:(X∪Y)∪Z=C:=by
    ext x;simp only[X,Y,Z,mem_union,mem_filter]
    exact ⟨by rintro ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) <;> exact h,
     fun h=>by
      have hb:=hal x h
      rcases (by omega:pc x+qc x=3∨pc x+qc x=2∨pc x+qc x=1) with k | k | k
      · exact Or.inl (Or.inl ⟨h,k⟩)
      · exact Or.inl (Or.inr ⟨h,k⟩)
      · exact Or.inr ⟨h,k⟩⟩
   rw[← card_union_of_disjoint d12,← card_union_of_disjoint d123,heq]
  have h2: ∑ x∈C,(pc x+qc x)=3*#X+2*#Y+#Z:=by
   have d12:Disjoint X Y:=disjoint_left.mpr fun x h1 h2=>by
    have:=(mem_filter.mp h1).2;have:=(mem_filter.mp h2).2;omega
   have d123:Disjoint (X∪Y) Z:=disjoint_left.mpr fun x h1 h2=>by
    have:=(mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h <;> have:=(mem_filter.mp h).2 <;> omega
   have heq:(X∪Y)∪Z=C:=by
    ext x;simp only[X,Y,Z,mem_union,mem_filter]
    exact ⟨by rintro ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) <;> exact h,
     fun h=>by
      have hb:=hal x h
      rcases (by omega:pc x+qc x=3∨pc x+qc x=2∨pc x+qc x=1) with k | k | k
      · exact Or.inl (Or.inl ⟨h,k⟩)
      · exact Or.inl (Or.inr ⟨h,k⟩)
      · exact Or.inr ⟨h,k⟩⟩
   rw[← heq,sum_union d123,sum_union d12]
   have sx: ∑ x∈X,(pc x+qc x)=3*#X:=by
    rw[sum_congr rfl fun x hx=>(mem_filter.mp hx).2,sum_const,smul_eq_mul,mul_comm]
   have sy: ∑ x∈Y,(pc x+qc x)=2*#Y:=by
    rw[sum_congr rfl fun x hx=>(mem_filter.mp hx).2,sum_const,smul_eq_mul,mul_comm]
   have sz: ∑ x∈Z,(pc x+qc x)=#Z:=by
    rw[sum_congr rfl fun x hx=>(mem_filter.mp hx).2,sum_const,smul_eq_mul,mul_one]
   rw[sx,sy,sz]
  rw[hC6] at h1;omega
 have hbb:∀ x∈X,∀ r∈R2,x∈r.1∪r.2:=fun x hx r hr=>by
  have hd:Disjoint (R2.filter fun r=>x∈r.1) (R2.filter fun r=>x∈r.2):=
   disjoint_left.mpr fun r h1 h2=>disjoint_left.mp (hsub r (g (mem_filter.mp h1).1)).2.2
    (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hu:(R2.filter fun r=>x∈r.1)∪(R2.filter fun r=>x∈r.2)=R2:=
   eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rw[card_union_of_disjoint hd,hR2_card];exact (mem_filter.mp hx).2.ge)
  have hrm:r∈(R2.filter fun r=>x∈r.1)∪(R2.filter fun r=>x∈r.2):=hu.symm ▸ hr;exact (mem_union.mp hrm).elim (fun h=>Finset.mem_union_left _ (mem_filter.mp h).2)
   (fun h=>Finset.mem_union_right _ (mem_filter.mp h).2)
 have hbe:∀ x1∈X,∀ x2∈X,x1≠ x2→∀ r1∈R2,∀ r2∈R2,r1≠ r2→
  ((x1∈r1.1∧x1∈r2.2)→(x2∈r1.1∧x2∈r2.2)→ False):=
  fun x1 _ x2 _ hne r1 h1 r2 h2 hnr ⟨a1,b1⟩ ⟨a2,b2⟩=>by
   have hc:=hat r1 h1 r2 h2 hnr
   have:=card_le_card (s:=({x1,x2}:Finset (ZMod N))) (t:=r1.1∩r2.2)
    (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl;exact mem_inter.mpr ⟨a1,b1⟩;exact mem_inter.mpr ⟨a2,b2⟩)
   rw[hc,Finset.card_pair hne] at this;omega
 have hbf:#X≤3:=by omega
 have hbg:∀ x∈X,∃ r∈R2,(x∈r.1∧∀ r' ∈R2,r' ≠ r→ x∈r'.2)∨(x∈r.2∧∀ r' ∈R2,r' ≠ r→ x∈r'.1):=by
  intro x hx;rcases hay x hx with ⟨h1,_⟩ | ⟨_,h2⟩
  · rcases card_eq_one.mp h1 with ⟨r,hr⟩
    have hrm:=mem_filter.mp (hr ▸ Finset.mem_singleton_self r);exact ⟨r,hrm.1,Or.inl ⟨hrm.2,fun r' hr' hne=>(mem_union.mp (hbb x hx r' hr')).resolve_left fun h1' =>
     hne (mem_singleton.mp (hr ▸ mem_filter.mpr ⟨hr',h1' ⟩))⟩⟩
  · rcases card_eq_one.mp h2 with ⟨r,hr⟩
    have hrm:=mem_filter.mp (hr ▸ Finset.mem_singleton_self r);exact ⟨r,hrm.1,Or.inr ⟨hrm.2,fun r' hr' hne=>(mem_union.mp (hbb x hx r' hr')).resolve_right fun h2' =>
     hne (mem_singleton.mp (hr ▸ mem_filter.mpr ⟨hr',h2' ⟩))⟩⟩
 rcases Finset.card_eq_three.mp hR2_card with ⟨r1,r2,r3,h12,h13,h23,hReq⟩
 have hbh:r1∈R2:=by change r1∈F.filter _;rw[hReq];simp
 have hbi:r2∈R2:=by change r2∈F.filter _;rw[hReq];simp
 have hbj:r3∈R2:=by change r3∈F.filter _;rw[hReq];simp
 have hY_pair:∀ ra rb,ra∈R2→ rb∈R2→ ra≠ rb→
  ∀ y∈Y,y∈ra.1∪ra.2→ y∈rb.1∪rb.2→(y∈ra.1∩rb.2∨y∈rb.1∩ra.2):=by
  intro ra rb hra hrb hne y hy hya hyb;have ⟨hp1,hq1⟩:=hba y hy;rcases mem_union.mp hya with h1 | h1 <;> rcases mem_union.mp hyb with h2 | h2
  · exfalso;have hc:=card_le_card (s:=({ra,rb}:Finset (SRow (ZMod N)))) (t:=R2.filter fun r=>y∈r.1)
     (fun r hr=>by simp only[mem_insert,mem_singleton] at hr;rcases hr with rfl | rfl;exact mem_filter.mpr ⟨hra,h1⟩;exact mem_filter.mpr ⟨hrb,h2⟩)
    rw[Finset.card_pair hne] at hc;dsimp only[pc] at hp1;omega
  · exact Or.inl (mem_inter.mpr ⟨h1,h2⟩)
  · exact Or.inr (mem_inter.mpr ⟨h2,h1⟩)
  · exfalso;have hc:=card_le_card (s:=({ra,rb}:Finset (SRow (ZMod N)))) (t:=R2.filter fun r=>y∈r.2)
     (fun r hr=>by simp only[mem_insert,mem_singleton] at hr;rcases hr with rfl | rfl;exact mem_filter.mpr ⟨hra,h1⟩;exact mem_filter.mpr ⟨hrb,h2⟩)
    rw[Finset.card_pair hne] at hc;dsimp only[qc] at hq1;omega
 have hbk:∀ y∈Y,∃ ra rb,ra∈R2∧rb∈R2∧ra≠ rb∧
  y∈ra.1∧y∈rb.2∧∀ rc∈R2,rc≠ ra→ rc≠ rb→ y∉rc.1∪rc.2:=by
  intro y hy;have ⟨hp1,hq1⟩:=hba y hy;rcases card_eq_one.mp hp1 with ⟨ra,hra⟩;rcases card_eq_one.mp hq1 with ⟨rb,hrb⟩;have hm1:=mem_filter.mp (hra ▸ Finset.mem_singleton_self ra);have hm2:=mem_filter.mp (hrb ▸ Finset.mem_singleton_self rb);have hab:ra≠ rb:=fun h=>disjoint_left.mp (hsub ra (g hm1.1)).2.2 hm1.2 (h ▸ hm2.2);refine ⟨ra,rb,hm1.1,hm2.1,hab,hm1.2,hm2.2,fun rc hrc hca hcb hor=>?_⟩;rcases mem_union.mp hor with h1 | h2
  · exact hca (mem_singleton.mp (hra ▸ mem_filter.mpr ⟨hrc,h1⟩))
  · exact hcb (mem_singleton.mp (hrb ▸ mem_filter.mpr ⟨hrc,h2⟩))
 by_cases hX0:#X=0
 ·
  have hZ0:#Z=0:=by omega
  have hY6:#Y=6:=by omega
  have hYC:Y=C:=eq_of_subset_of_card_le (filter_subset _ _) (by rw[hC6,hY6])
  rcases (hcross r1 (g hbh) r2 (g hbi) h12).1 with ⟨a,ha⟩;rcases (hcross r2 (g hbi) r1 (g hbh) h12.symm).1 with ⟨b,hb⟩;have ⟨ha1,ha2⟩:=mem_inter.mp ha;have ⟨hb2,hb1⟩:=mem_inter.mp hb;rcases z25 (j r1 hbh).1 ha1 with ⟨c,hca,hr11⟩;rcases z25 (j r1 hbh).2 hb1 with ⟨d,hdb,hr12⟩;rcases z25 (j r2 hbi).1 hb2 with ⟨e,heb,hr21⟩;rcases z25 (j r2 hbi).2 ha2 with ⟨f,hfa,hr22⟩
  have hbq:∀ u,u∈({a,b}:Finset (ZMod N))→ u∉r3.1∪r3.2:=fun u hu=>by
   simp only[mem_insert,mem_singleton] at hu;rcases hu with rfl | rfl
   · rcases hbk u (hYC ▸ mem_biUnion.mpr ⟨r1,hbh,Finset.mem_union_left _ ha1⟩) with ⟨ra,rb,_,_,_,h1,h2,hno⟩
     have h1':r1=ra:=by
      have:=(hba u (hYC ▸ mem_biUnion.mpr ⟨r1,hbh,Finset.mem_union_left _ ha1⟩)).1
      exact (card_le_one.mp this.le) _ (mem_filter.mpr ⟨hbh,ha1⟩) _ (mem_filter.mpr ⟨‹_›,h1⟩)
     have h2':r2=rb:=by
      have:=(hba u (hYC ▸ mem_biUnion.mpr ⟨r1,hbh,Finset.mem_union_left _ ha1⟩)).2
      exact (card_le_one.mp this.le) _ (mem_filter.mpr ⟨hbi,ha2⟩) _ (mem_filter.mpr ⟨‹_›,h2⟩)
     exact hno r3 hbj (h1' ▸ h13.symm) (h2' ▸ h23.symm)
   · rcases hbk u (hYC ▸ mem_biUnion.mpr ⟨r2,hbi,Finset.mem_union_left _ hb2⟩) with ⟨ra,rb,_,_,_,h1,h2,hno⟩;have h1':r2=ra:=(card_le_one.mp (hba u (hYC ▸ mem_biUnion.mpr ⟨r2,hbi,Finset.mem_union_left _ hb2⟩)).1.le) _ (mem_filter.mpr ⟨hbi,hb2⟩) _ (mem_filter.mpr ⟨‹_›,h1⟩);have h2':r1=rb:=(card_le_one.mp (hba u (hYC ▸ mem_biUnion.mpr ⟨r2,hbi,Finset.mem_union_left _ hb2⟩)).2.le) _ (mem_filter.mpr ⟨hbh,hb1⟩) _ (mem_filter.mpr ⟨‹_›,h2⟩);exact hno r3 hbj (h1' ▸ h23.symm) (h2' ▸ h13.symm)
  have hbt:∀ (ra rb:SRow (ZMod N)) (u v:ZMod N),ra∈R2→ rb∈R2→ ra≠ rb→
   (ra.1∩rb.2).Nonempty→ u∈ra.1→ ra.1={u,v}→ u∉rb.1∪rb.2→ v∈rb.2:=by
   intro ra rb u v _ _ _ ⟨z,hz⟩ _ h1 hu;have ⟨hz1,hz2⟩:=mem_inter.mp hz;rw[h1] at hz1;simp only[mem_insert,mem_singleton] at hz1;exact hz1.elim (fun h=>absurd (Finset.mem_union_right _ (h ▸ hz2)) hu) (· ▸ hz2)
  have hd3:d∈r3.1:=by
   rcases (hcross r3 (g hbj) r1 (g hbh) h13.symm).1 with ⟨z,hz⟩;have ⟨hz3,hz1⟩:=mem_inter.mp hz;rw[hr12] at hz1;simp only[mem_insert,mem_singleton] at hz1
   exact hz1.elim (fun h=>absurd (Finset.mem_union_left _ (h ▸ hz3)) (hbq b (by simp))) (· ▸ hz3)
  have hc3:c∈r3.2:=hbt r1 r3 a c hbh hbj h13 (hcross r1 (g hbh) r3 (g hbj) h13).1 ha1 hr11 (hbq a (by simp))
  have hf3:f∈r3.1:=by
   rcases (hcross r3 (g hbj) r2 (g hbi) h23.symm).1 with ⟨z,hz⟩;have ⟨hz3,hz2⟩:=mem_inter.mp hz;rw[hr22] at hz2;simp only[mem_insert,mem_singleton] at hz2
   exact hz2.elim (fun h=>absurd (Finset.mem_union_left _ (h ▸ hz3)) (hbq a (by simp))) (· ▸ hz3)
  have he3:e∈r3.2:=hbt r2 r3 b e hbi hbj h23 (hcross r2 (g hbi) r3 (g hbj) h23).1 hb2 hr21 (hbq b (by simp))
  have h6:({a,b,c,d,e,f}:Finset (ZMod N))=C:=by
   ext z;simp only[C,mem_biUnion,mem_union,mem_insert,mem_singleton]
   constructor
   · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
     · exact ⟨r1,hbh,Or.inl ha1⟩
     · exact ⟨r1,hbh,Or.inr hb1⟩
     · exact ⟨r1,hbh,Or.inl (by rw[hr11];simp)⟩
     · exact ⟨r1,hbh,Or.inr (by rw[hr12];simp)⟩
     · exact ⟨r2,hbi,Or.inl (by rw[hr21];simp)⟩
     · exact ⟨r2,hbi,Or.inr (by rw[hr22];simp)⟩
   · rintro ⟨r,hr,hz⟩
     have hrc:r=r1∨r=r2∨r=r3:=by change r∈F.filter _ at hr;rw[hReq] at hr;simpa using hr
     rcases hrc with rfl | rfl | rfl
     · rw[hr11,hr12] at hz;simp at hz;tauto
     · rw[hr21,hr22] at hz;simp at hz;tauto
     · have hne:∀ u v,u∈r.1→ v∈r.1→ u≠ v→ r.1={u,v}:=fun u v hu hv huv=>
        (eq_of_subset_of_card_le (fun w hw=>by simp at hw;rcases hw with rfl | rfl <;> assumption) (by rw[(j r hbj).1,Finset.card_pair huv])).symm
       have hcc:d≠ f:=fun h=>by
        have hcf:d∈r1.2:=by rw[hr12];simp
        have hd2':d∈r2.2:=by rw[hr22,← h];simp
        have hq:=(hba d (hYC ▸ mem_biUnion.mpr ⟨r1,hbh,Finset.mem_union_right _ hcf ⟩)).2
        have:=card_le_card (s:=({r1,r2}:Finset (SRow (ZMod N)))) (t:=R2.filter fun s=>d∈s.2)
         (fun s hs=>by simp at hs;rcases hs with rfl | rfl;exact mem_filter.mpr ⟨hbh,hcf ⟩;exact mem_filter.mpr ⟨hbi,hd2' ⟩)
        rw[Finset.card_pair h12] at this;dsimp only[qc] at hq;omega
       have hch:c≠ e:=fun h=>by
        have h1c:c∈r1.1:=by rw[hr11];simp
        have h2c:c∈r2.1:=by rw[hr21,← h];simp
        have hp:=(hba c (hYC ▸ mem_biUnion.mpr ⟨r1,hbh,Finset.mem_union_left _ h1c⟩)).1
        have:=card_le_card (s:=({r1,r2}:Finset (SRow (ZMod N)))) (t:=R2.filter fun s=>c∈s.1)
         (fun s hs=>by simp at hs;rcases hs with rfl | rfl;exact mem_filter.mpr ⟨hbh,h1c⟩;exact mem_filter.mpr ⟨hbi,h2c⟩)
        rw[Finset.card_pair h12] at this;dsimp only[pc] at hp;omega
       have hck:=hne d f hd3 hf3 hcc;have hcl:r.2={c,e}:=(eq_of_subset_of_card_le (s:=({c,e}:Finset (ZMod N))) (t:=r.2)
        (fun w hw=>by simp at hw;rcases hw with rfl | rfl <;> assumption) (by rw[(j r hbj).2,Finset.card_pair hch])).symm
       rw[hck,hcl] at hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with (rfl | rfl) | (rfl | rfl) <;> simp
  have hcc:d≠ f:=fun h=>by
   have h1d:d∈r1.2:=by rw[hr12];simp
   have h2d:d∈r2.2:=by rw[hr22,← h];simp
   have hq:=(hba d (hYC ▸ mem_biUnion.mpr ⟨r1,hbh,Finset.mem_union_right _ h1d⟩)).2
   have:=card_le_card (s:=({r1,r2}:Finset (SRow (ZMod N)))) (t:=R2.filter fun r=>d∈r.2)
    (fun r hr=>by simp at hr;rcases hr with rfl | rfl;exact mem_filter.mpr ⟨hbh,h1d⟩;exact mem_filter.mpr ⟨hbi,h2d⟩)
   rw[Finset.card_pair h12] at this;dsimp only[qc] at hq;omega
  have hch:c≠ e:=fun h=>by
   have h1c:c∈r1.1:=by rw[hr11];simp
   have h2c:c∈r2.1:=by rw[hr21,← h];simp
   have hp:=(hba c (hYC ▸ mem_biUnion.mpr ⟨r1,hbh,Finset.mem_union_left _ h1c⟩)).1
   have:=card_le_card (s:=({r1,r2}:Finset (SRow (ZMod N)))) (t:=R2.filter fun r=>c∈r.1)
    (fun r hr=>by simp at hr;rcases hr with rfl | rfl;exact mem_filter.mpr ⟨hbh,h1c⟩;exact mem_filter.mpr ⟨hbi,h2c⟩)
   rw[Finset.card_pair h12] at this;dsimp only[pc] at hp;omega
  have hck:r3.1={d,f}:=(eq_of_subset_of_card_le (fun w hw=>by simp at hw;rcases hw with rfl | rfl <;> assumption) (by rw[(j r3 hbj).1,Finset.card_pair hcc])).symm
  have hcl:r3.2={c,e}:=(eq_of_subset_of_card_le (fun w hw=>by simp at hw;rcases hw with rfl | rfl <;> assumption) (by rw[(j r3 hbj).2,Finset.card_pair hch])).symm
  exact l F δ hsub hcross hdisp hbal r1 r2 r3 a b c d e f hReq h12 h13 h23 h6 hC6
   (Or.inl ⟨Prod.ext hr11 hr12,Prod.ext hr21 hr22,Prod.ext hck hcl⟩)
 have hco:∀ (F':Finset (SRow (ZMod N))) (δ':ZMod N),
  (∀ r∈F',r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→ z4 F' →
  (∀ r∈F',∑ x∈r.1,x - ∑ x∈r.2,x=δ')→(∀ r∈F',#r.1=#r.2∧2≤#r.1)→
  ∀ (q1 q2 q3:SRow (ZMod N)),
   F'.filter (fun r=>#r.1=2)={q1,q2,q3}→ q1≠ q2→ q1≠ q3→ q2≠ q3→
   let R2':=F'.filter fun r=>#r.1=2
   let C':=R2'.biUnion fun r=>r.1∪r.2
   let pc' (x:ZMod N):=(R2'.filter fun r=>x∈r.1).card
   let qc' (x:ZMod N):=(R2'.filter fun r=>x∈r.2).card
   let X':=C'.filter fun x=>pc' x+qc' x=3
   ;#C' =6→
   (∀ r∈R2',∀ r' ∈R2',r≠ r' →#(r.1∩r'.2)=1)→
   (∀ x∈X',pc' x=1∧qc' x=2)→
   (∀ x∈C',pc' x+qc' x≤3∧pc' x*qc' x=pc' x+qc' x - 1)→
   1≤#X' →#X' ≤3→
   ∑ r∈F',z5 r≤1 / 4:=by
  intro F' δ' hsub' hcr' hdisp' hbal' q1 q2 q3 hReq' h12' h13' h23' R2' C' pc' qc' X' hC6' hpo' hXpos' hinc' hfg hXle3;have m:R2' ⊆F':=filter_subset _ _;have o:∀ r∈R2',#r.1=2∧#r.2=2:=fun r hr=>
   ⟨(mem_filter.mp hr).2,(hbal' r (m hr)).1.symm.trans (mem_filter.mp hr).2⟩
  have hcp:q1∈R2':=by change q1∈F'.filter _;rw[hReq'];simp
  have hcq:q2∈R2':=by change q2∈F'.filter _;rw[hReq'];simp
  have hcs:q3∈R2':=by change q3∈F'.filter _;rw[hReq'];simp
  have hct:∀ x∈X',∀ r∈R2',x∈r.1∪r.2:=fun x hx r hr=>by
   have hd:Disjoint (R2'.filter fun r=>x∈r.1) (R2'.filter fun r=>x∈r.2):=
    disjoint_left.mpr fun r h1 h2=>disjoint_left.mp (hsub' r (m (mem_filter.mp h1).1)).2.2
     (mem_filter.mp h1).2 (mem_filter.mp h2).2
   have hu:(R2'.filter fun r=>x∈r.1)∪(R2'.filter fun r=>x∈r.2)=R2':=
    eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
     (by rw[card_union_of_disjoint hd,show #R2' =3 by change #(F'.filter _)=3;rw[hReq',card_insert_of_notMem (by simp[h12',h13']),Finset.card_pair h23']]
         exact (mem_filter.mp hx).2.ge)
   have hrm:r∈(R2'.filter fun r=>x∈r.1)∪(R2'.filter fun r=>x∈r.2):=hu.symm ▸ hr;exact (mem_union.mp hrm).elim (fun h=>Finset.mem_union_left _ (mem_filter.mp h).2)
    (fun h=>Finset.mem_union_right _ (mem_filter.mp h).2)
  have hcu:∀ x∈X',∃ r∈R2',x∈r.1∧∀ r' ∈R2',r' ≠ r→ x∈r'.2:=fun x hx=>by
   rcases card_eq_one.mp (hXpos' x hx).1 with ⟨r,hr⟩;have hm:=mem_filter.mp (hr ▸ Finset.mem_singleton_self r);exact ⟨r,hm.1,hm.2,fun r' hr' hne=>(mem_union.mp (hct x hx r' hr')).resolve_left fun h1=>
    hne (mem_singleton.mp (hr ▸ mem_filter.mpr ⟨hr',h1⟩))⟩
  have hcv:∀ x1∈X',∀ x2∈X',∀ r∈R2',x1∈r.1→ x2∈r.1→ x1=x2:=by
   intro x1 h1 x2 h2 r hr hx1 hx2;by_contra hne
   obtain ⟨r',hr',hne' ⟩:∃ r' ∈R2',r' ≠ r:=by
    have hrc:r=q1∨r=q2∨r=q3:=by have h':r∈R2':=hr;change r∈F'.filter _ at h';rw[hReq'] at h';simpa using h'
    rcases hrc with rfl | rfl | rfl
    · exact ⟨q2,hcq,h12'.symm⟩
    · exact ⟨q1,hcp,h12' ⟩
    · exact ⟨q1,hcp,h13' ⟩
   have hcw:x1∈r'.2:=(mem_union.mp (hct x1 h1 r' hr')).resolve_left fun hej =>by
    have hc:=card_le_card (s:=({r,r'}:Finset (SRow (ZMod N)))) (t:=R2'.filter fun s=>x1∈s.1)
     (fun s hs=>by simp at hs;rcases hs with rfl | rfl;exact mem_filter.mpr ⟨hr,hx1⟩;exact mem_filter.mpr ⟨hr',hej ⟩)
    rw[Finset.card_pair hne'.symm] at hc;have hp:=(hXpos' x1 h1).1;dsimp only[pc'] at hp;omega
   have hcx:x2∈r'.2:=(mem_union.mp (hct x2 h2 r' hr')).resolve_left fun hek =>by
    have hc:=card_le_card (s:=({r,r'}:Finset (SRow (ZMod N)))) (t:=R2'.filter fun s=>x2∈s.1)
     (fun s hs=>by simp at hs;rcases hs with rfl | rfl;exact mem_filter.mpr ⟨hr,hx2⟩;exact mem_filter.mpr ⟨hr',hek ⟩)
    rw[Finset.card_pair hne'.symm] at hc;have hp:=(hXpos' x2 h2).1;dsimp only[pc'] at hp;omega
   have hc:=card_le_card (s:=({x1,x2}:Finset (ZMod N))) (t:=r.1∩r'.2)
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl;exact mem_inter.mpr ⟨hx1,hcw⟩;exact mem_inter.mpr ⟨hx2,hcx⟩)
   rw[Finset.card_pair hne,hpo' r hr r' hr' hne'.symm] at hc;omega
  have hcy:#X' =1∨#X' =2∨#X' =3:=by omega
  have hcz:∀ p1 p2 p3:SRow (ZMod N),R2' ={p1,p2,p3}→
   C' =(p1.1∪p1.2)∪(p2.1∪p2.2)∪(p3.1∪p3.2):=fun p1 p2 p3 hp=>by
   ext z;simp only[C',mem_biUnion,mem_union];constructor
   · rintro ⟨r,hr,hz⟩;rw[hp] at hr;simp only[mem_insert,mem_singleton] at hr
     rcases hr with rfl | rfl | rfl;exact Or.inl (Or.inl hz);exact Or.inl (Or.inr hz);exact Or.inr hz
   · rintro ((h | h) | h)
     · exact ⟨p1,by rw[hp];simp,h⟩
     · exact ⟨p2,by rw[hp];simp,h⟩
     · exact ⟨p3,by rw[hp];simp,h⟩
  have hdc:∀ p1 p2 p3:SRow (ZMod N),p1∈R2' → p2∈R2' → p3∈R2' →
   p1≠ p2→ p1≠ p3→ p2≠ p3→ R2' ={p1,p2,p3}:=fun p1 p2 p3 h1 h2 h3 n12 n13 n23=>
   (eq_of_subset_of_card_le
    (fun r hr=>by simp at hr;rcases hr with rfl | rfl | rfl <;> assumption)
    (by rw[card_insert_of_notMem (by simp[n12,n13]),Finset.card_pair n23]
        change #(F'.filter _)≤3;rw[hReq',card_insert_of_notMem (by simp[h12',h13']),Finset.card_pair h23'])).symm
  rcases hcy with h1 | h2 | h3
  ·
   rcases card_eq_one.mp h1 with ⟨a,ha_eq⟩;have haX:a∈X':=ha_eq ▸ Finset.mem_singleton_self a;rcases hcu a haX with ⟨p1,hp1R,ha1,ha_oth⟩
   have hoth:∃ p2 p3,p2∈R2' ∧p3∈R2' ∧p1≠ p2∧p1≠ p3∧p2≠ p3:=by
    have hrc:p1=q1∨p1=q2∨p1=q3:=by have h':p1∈R2':=hp1R;change p1∈F'.filter _ at h';rw[hReq'] at h';simpa using h'
    rcases hrc with rfl | rfl | rfl
    · exact ⟨q2,q3,hcq,hcs,h12',h13',h23' ⟩
    · exact ⟨q1,q3,hcp,hcs,h12'.symm,h23',h13' ⟩
    · exact ⟨q1,q2,hcp,hcq,h13'.symm,h23'.symm,h12' ⟩
   rcases hoth with ⟨p2,p3,hp2R,hp3R,n12,n13,n23⟩;have hdf:=hdc p1 p2 p3 hp1R hp2R hp3R n12 n13 n23;have ha2:a∈p2.2:=ha_oth p2 hp2R n12.symm;have ha3:a∈p3.2:=ha_oth p3 hp3R n13.symm;rcases (hcr' p2 (m hp2R) p1 (m hp1R) n12.symm).1 with ⟨b,hb⟩;rcases (hcr' p3 (m hp3R) p1 (m hp1R) n13.symm).1 with ⟨c,hc⟩;have ⟨hb2,hb1⟩:=mem_inter.mp hb;have ⟨hc3,hc1⟩:=mem_inter.mp hc
   have hbc:b≠ c:=fun h=>by
    have hbC:b∈C':=mem_biUnion.mpr ⟨p1,hp1R,Finset.mem_union_right _ hb1⟩
    have hdk:2≤ pc' b:=by
     have:=card_le_card (s:=({p2,p3}:Finset (SRow (ZMod N)))) (t:=R2'.filter fun r=>b∈r.1)
      (fun r hr=>by simp at hr;rcases hr with rfl | rfl;exact mem_filter.mpr ⟨hp2R,hb2⟩;exact mem_filter.mpr ⟨hp3R,h ▸ hc3⟩)
     rwa [Finset.card_pair n23] at this
    have hdl:1≤ qc' b:=card_pos.mpr ⟨p1,mem_filter.mpr ⟨hp1R,hb1⟩⟩
    have h3b:pc' b+qc' b=3:=by have:=(hinc' b hbC).1;omega
    have:b∈X':=mem_filter.mpr ⟨hbC,h3b⟩
    rw[ha_eq,mem_singleton] at this;exact disjoint_left.mp (hsub' p1 (m hp1R)).2.2 ha1 (this ▸ hb1)
   have hdn:p1.2={b,c}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl <;> assumption) (by rw[(o p1 hp1R).2,Finset.card_pair hbc])).symm
   rcases z25 (o p1 hp1R).1 ha1 with ⟨d,_,hp11⟩;rcases (hcr' p2 (m hp2R) p3 (m hp3R) n23).1 with ⟨e,he⟩;rcases (hcr' p3 (m hp3R) p2 (m hp2R) n23.symm).1 with ⟨f,hf⟩;have ⟨he2,he3⟩:=mem_inter.mp he;have ⟨hf3,hf2⟩:=mem_inter.mp hf
   have heb:e≠ b:=fun h=>by
    subst h;have heC:e∈C':=mem_biUnion.mpr ⟨p1,hp1R,Finset.mem_union_right _ hb1⟩
    have hdl:2≤ qc' e:=by
     have:=card_le_card (s:=({p1,p3}:Finset (SRow (ZMod N)))) (t:=R2'.filter fun r=>e∈r.2)
      (fun r hr=>by simp at hr;rcases hr with rfl | rfl;exact mem_filter.mpr ⟨hp1R,hb1⟩;exact mem_filter.mpr ⟨hp3R,he3⟩)
     rwa [Finset.card_pair n13] at this
    have hdk:1≤ pc' e:=card_pos.mpr ⟨p2,mem_filter.mpr ⟨hp2R,he2⟩⟩
    have:e∈X':=mem_filter.mpr ⟨heC,by have:=(hinc' e heC).1;omega⟩
    rw[ha_eq,mem_singleton] at this;exact disjoint_left.mp (hsub' p1 (m hp1R)).2.2 ha1 (this ▸ hb1)
   have hfc:f≠ c:=fun h=>by
    subst h;have hfC:f∈C':=mem_biUnion.mpr ⟨p1,hp1R,Finset.mem_union_right _ hc1⟩
    have hdl:2≤ qc' f:=by
     have:=card_le_card (s:=({p1,p2}:Finset (SRow (ZMod N)))) (t:=R2'.filter fun r=>f∈r.2)
      (fun r hr=>by simp at hr;rcases hr with rfl | rfl;exact mem_filter.mpr ⟨hp1R,hc1⟩;exact mem_filter.mpr ⟨hp2R,hf2⟩)
     rwa [Finset.card_pair n12] at this
    have hdk:1≤ pc' f:=card_pos.mpr ⟨p3,mem_filter.mpr ⟨hp3R,hf3⟩⟩
    have:f∈X':=mem_filter.mpr ⟨hfC,by have:=(hinc' f hfC).1;omega⟩
    rw[ha_eq,mem_singleton] at this;exact disjoint_left.mp (hsub' p1 (m hp1R)).2.2 ha1 (this ▸ hc1)
   have hfa:f≠ a:=fun h=>by
    subst h;exact disjoint_left.mp (hsub' p3 (m hp3R)).2.2 hf3 ha3
   have hea:e≠ a:=fun h=>by
    subst h;exact disjoint_left.mp (hsub' p2 (m hp2R)).2.2 he2 ha2
   have hdu:p2.1={b,e}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl <;> assumption) (by rw[(o p2 hp2R).1,Finset.card_pair heb.symm])).symm
   have hdv:p2.2={a,f}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl <;> assumption) (by rw[(o p2 hp2R).2,Finset.card_pair hfa.symm])).symm
   have hdw:p3.1={c,f}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl <;> assumption) (by rw[(o p3 hp3R).1,Finset.card_pair hfc.symm])).symm
   have hdx:p3.2={a,e}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl <;> assumption) (by rw[(o p3 hp3R).2,Finset.card_pair hea.symm])).symm
   have h6:({a,b,c,d,e,f}:Finset (ZMod N))=C':=by
    rw[hcz p1 p2 p3 hdf,hp11,hdn,hdu,hdv,hdw,hdx];ext z;simp only[mem_union,mem_insert,mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    · intro hz;simp only[or_assoc] at hz;rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
   exact l F' δ' hsub' hcr' hdisp' hbal' p1 p2 p3 a b c d e f hdf n12 n13 n23 h6 hC6'
    (Or.inr (Or.inl ⟨Prod.ext hp11 hdn,Prod.ext hdu hdv,Prod.ext hdw hdx⟩))
  ·
   rcases card_eq_two.mp h2 with ⟨a,b,hab,hX_eq⟩
   have haX:a∈X':=by rw[hX_eq];simp
   have hbX:b∈X':=by rw[hX_eq];simp
   rcases hcu a haX with ⟨p1,hp1R,ha1,ha_oth⟩;rcases hcu b hbX with ⟨p2,hp2R,hb2,hb_oth⟩;have n12:p1≠ p2:=fun h=>hab (hcv a haX b hbX p1 hp1R ha1 (h ▸ hb2))
   obtain ⟨p3,hp3R,n13,n23⟩:∃ p3∈R2',p1≠ p3∧p2≠ p3:=by
    have h1:p1=q1∨p1=q2∨p1=q3:=by have h':p1∈R2':=hp1R;change p1∈F'.filter _ at h';rw[hReq'] at h';simpa using h'
    have h2':p2=q1∨p2=q2∨p2=q3:=by have h':p2∈R2':=hp2R;change p2∈F'.filter _ at h';rw[hReq'] at h';simpa using h'
    rcases h1 with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
    · exact absurd rfl n12
    · exact ⟨q3,hcs,h13',h23' ⟩
    · exact ⟨q2,hcq,h12',h23'.symm⟩
    · exact ⟨q3,hcs,h23',h13' ⟩
    · exact absurd rfl n12
    · exact ⟨q1,hcp,h12'.symm,h13'.symm⟩
    · exact ⟨q2,hcq,h23'.symm,h12' ⟩
    · exact ⟨q1,hcp,h13'.symm,h12'.symm⟩
    · exact absurd rfl n12
   have hdf:=hdc p1 p2 p3 hp1R hp2R hp3R n12 n13 n23;have ha2:a∈p2.2:=ha_oth p2 hp2R n12.symm;have ha3:a∈p3.2:=ha_oth p3 hp3R n13.symm;have hb1:b∈p1.2:=hb_oth p1 hp1R n12;have hb3:b∈p3.2:=hb_oth p3 hp3R n23.symm;have hdx:p3.2={a,b}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl <;> assumption) (by rw[(o p3 hp3R).2,Finset.card_pair hab])).symm
   rcases (hcr' p3 (m hp3R) p1 (m hp1R) n13.symm).1 with ⟨c,hc⟩;rcases (hcr' p3 (m hp3R) p2 (m hp2R) n23.symm).1 with ⟨d,hd⟩;have ⟨hc3,hc1⟩:=mem_inter.mp hc;have ⟨hd3,hd2⟩:=mem_inter.mp hd;have hcb:c≠ b:=fun h=>disjoint_left.mp (hsub' p3 (m hp3R)).2.2 hc3 (h ▸ hb3);have hda:d≠ a:=fun h=>disjoint_left.mp (hsub' p3 (m hp3R)).2.2 hd3 (h ▸ ha3)
   have hcd:c≠ d:=fun h=>by
    subst h;have hcC:c∈C':=mem_biUnion.mpr ⟨p3,hp3R,Finset.mem_union_left _ hc3⟩
    have hdl:2≤ qc' c:=by
     have:=card_le_card (s:=({p1,p2}:Finset (SRow (ZMod N)))) (t:=R2'.filter fun r=>c∈r.2)
      (fun r hr=>by simp at hr;rcases hr with rfl | rfl;exact mem_filter.mpr ⟨hp1R,hc1⟩;exact mem_filter.mpr ⟨hp2R,hd2⟩)
     rwa [Finset.card_pair n12] at this
    have hdk:1≤ pc' c:=card_pos.mpr ⟨p3,mem_filter.mpr ⟨hp3R,hc3⟩⟩
    have:c∈X':=mem_filter.mpr ⟨hcC,by have:=(hinc' c hcC).1;omega⟩
    rw[hX_eq] at this;simp only[mem_insert,mem_singleton] at this;rcases this with rfl | rfl
    · exact hda rfl
    · exact hcb rfl
   have hdw:p3.1={c,d}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl <;> assumption) (by rw[(o p3 hp3R).1,Finset.card_pair hcd])).symm
   have hdn:p1.2={b,c}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl <;> assumption) (by rw[(o p1 hp1R).2,Finset.card_pair hcb.symm])).symm
   have hdv:p2.2={a,d}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl <;> assumption) (by rw[(o p2 hp2R).2,Finset.card_pair hda.symm])).symm
   rcases z25 (o p1 hp1R).1 ha1 with ⟨e,_,hp11⟩;rcases z25 (o p2 hp2R).1 hb2 with ⟨f,_,hdu⟩
   have h6:({a,b,c,d,e,f}:Finset (ZMod N))=C':=by
    rw[hcz p1 p2 p3 hdf,hp11,hdn,hdu,hdv,hdw,hdx];ext z;simp only[mem_union,mem_insert,mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    · intro hz;simp only[or_assoc] at hz;rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
   exact l F' δ' hsub' hcr' hdisp' hbal' p1 p2 p3 a b c d e f hdf n12 n13 n23 h6 hC6'
    (Or.inr (Or.inr (Or.inl ⟨Prod.ext hp11 hdn,Prod.ext hdu hdv,Prod.ext hdw hdx⟩)))
  ·
   rcases Finset.card_eq_three.mp h3 with ⟨a,b,c,hab,hac,hbc,hX_eq⟩
   have haX:a∈X':=by rw[hX_eq];simp
   have hbX:b∈X':=by rw[hX_eq];simp
   have hcX:c∈X':=by rw[hX_eq];simp
   rcases hcu a haX with ⟨p1,hp1R,ha1,ha_oth⟩;rcases hcu b hbX with ⟨p2,hp2R,hb2,hb_oth⟩;rcases hcu c hcX with ⟨p3,hp3R,hc3,hc_oth⟩;have n12:p1≠ p2:=fun h=>hab (hcv a haX b hbX p1 hp1R ha1 (h ▸ hb2));have n13:p1≠ p3:=fun h=>hac (hcv a haX c hcX p1 hp1R ha1 (h ▸ hc3));have n23:p2≠ p3:=fun h=>hbc (hcv b hbX c hcX p2 hp2R hb2 (h ▸ hc3));have hdf:=hdc p1 p2 p3 hp1R hp2R hp3R n12 n13 n23;have hdn:p1.2={b,c}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl;exact hb_oth p1 hp1R n12;exact hc_oth p1 hp1R n13)
    (by rw[(o p1 hp1R).2,Finset.card_pair hbc])).symm
   have hdv:p2.2={a,c}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl;exact ha_oth p2 hp2R n12.symm;exact hc_oth p2 hp2R n23)
    (by rw[(o p2 hp2R).2,Finset.card_pair hac])).symm
   have hdx:p3.2={a,b}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl;exact ha_oth p3 hp3R n13.symm;exact hb_oth p3 hp3R n23.symm)
    (by rw[(o p3 hp3R).2,Finset.card_pair hab])).symm
   rcases z25 (o p1 hp1R).1 ha1 with ⟨d,_,hp11⟩;rcases z25 (o p2 hp2R).1 hb2 with ⟨e,_,hdu⟩;rcases z25 (o p3 hp3R).1 hc3 with ⟨f,_,hdw⟩
   have h6:({a,b,c,d,e,f}:Finset (ZMod N))=C':=by
    rw[hcz p1 p2 p3 hdf,hp11,hdn,hdu,hdv,hdw,hdx];ext z;simp only[mem_union,mem_insert,mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    · intro hz;simp only[or_assoc] at hz;rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
   exact l F' δ' hsub' hcr' hdisp' hbal' p1 p2 p3 a b c d e f hdf n12 n13 n23 h6 hC6'
    (Or.inr (Or.inr (Or.inr ⟨Prod.ext hp11 hdn,Prod.ext hdu hdv,Prod.ext hdw hdx⟩)))
 have hei:(∀ x∈X,pc x=1∧qc x=2)∨(∀ x∈X,pc x=2∧qc x=1):=by
  by_contra hmix;push Not at hmix
  rcases hmix with ⟨⟨x1,hx1,hn1⟩,⟨x2,hx2,hn2⟩⟩;have hej:pc x1=2∧qc x1=1:=(hay x1 hx1).resolve_left fun h=>absurd h.2 (hn1 h.1);have hek:pc x2=1∧qc x2=2:=(hay x2 hx2).resolve_right fun h=>absurd h.2 (hn2 h.1)
  have hne:x1≠ x2:=fun h=>by subst h;omega
  rcases hbg x1 hx1 with ⟨ra,hra,h1a | h1b⟩
  · exfalso
    obtain ⟨rb,hrb,hrb_ne,rc,hrc,hrc_ne,hbc_ne⟩:∃ rb∈R2,rb≠ ra∧∃ rc∈R2,rc≠ ra∧rb≠ rc:=by
     have h1:ra=r1∨ra=r2∨ra=r3:=by change ra∈F.filter _ at hra;rw[hReq] at hra;simpa using hra
     rcases h1 with rfl | rfl | rfl
     · exact ⟨r2,hbi,h12.symm,r3,hbj,h13.symm,h23⟩
     · exact ⟨r1,hbh,h12,r3,hbj,h23.symm,h13⟩
     · exact ⟨r1,hbh,h13,r2,hbi,h23,h12⟩
    have hel:=card_le_card (s:=({rb,rc}:Finset (SRow (ZMod N)))) (t:=R2.filter fun r=>x1∈r.2)
     (fun r hr=>by simp at hr;rcases hr with rfl | rfl;exact mem_filter.mpr ⟨hrb,h1a.2 r hrb hrb_ne⟩;exact mem_filter.mpr ⟨hrc,h1a.2 r hrc hrc_ne⟩)
    rw[Finset.card_pair hbc_ne] at hel;have hq:=hej.2;dsimp only[qc] at hq;omega
  · rcases hbg x2 hx2 with ⟨rb,hrb,h2a | h2b⟩
    · by_cases hft:ra=rb
      · subst hft
        obtain ⟨rc,rd,hrc,hrd,nca,nda,ncd⟩:∃ rc rd,rc∈R2∧rd∈R2∧rc≠ ra∧rd≠ ra∧rc≠ rd:=by
         have hrc':ra=r1∨ra=r2∨ra=r3:=by change ra∈F.filter _ at hra;rw[hReq] at hra;simpa using hra
         rcases hrc' with rfl | rfl | rfl
         · exact ⟨r2,r3,hbi,hbj,h12.symm,h13.symm,h23⟩
         · exact ⟨r1,r3,hbh,hbj,h12,h23.symm,h13⟩
         · exact ⟨r1,r2,hbh,hbi,h13,h23,h12⟩
        have hen:x1∈rc.1:=h1b.2 rc hrc nca;have heo:x1∈rd.1:=h1b.2 rd hrd nda;have hep:x2∈rc.2:=h2a.2 rc hrc nca;have her:x2∈rd.2:=h2a.2 rd hrd nda;rcases (hcross rc (g hrc) rd (g hrd) ncd).1 with ⟨u,hu⟩;rcases (hcross rd (g hrd) rc (g hrc) ncd.symm).1 with ⟨v,hv⟩;have hu':=mem_inter.mp hu;have hv':=mem_inter.mp hv;have hu1:u≠ x1:=fun h=>disjoint_left.mp (hsub rd (g hrd)).2.2 heo (h ▸ hu'.2);have hu2:u≠ x2:=fun h=>disjoint_left.mp (hsub rc (g hrc)).2.2 hu'.1 (h ▸ hep);have hv1:v≠ x1:=fun h=>disjoint_left.mp (hsub rc (g hrc)).2.2 hen (h ▸ hv'.2);have hv2:v≠ x2:=fun h=>disjoint_left.mp (hsub rd (g hrd)).2.2 hv'.1 (h ▸ her);have huv:u≠ v:=fun h=>disjoint_left.mp (hsub rc (g hrc)).2.2 hu'.1 (h ▸ hv'.2)
        have hc4:#({x1,x2,u,v}:Finset (ZMod N))=4:=by
         rw[card_insert_of_notMem (by simp[hne,hu1.symm,hv1.symm]),
          card_insert_of_notMem (by simp[hu2.symm,hv2.symm]),Finset.card_pair huv]
        have hfb:({x1,x2,u,v}:Finset (ZMod N))⊆rc.1∪rc.2:=fun z hz=>by
         simp at hz;rcases hz with rfl | rfl | rfl | rfl
         · exact Finset.mem_union_left _ hen
         · exact Finset.mem_union_right _ hep
         · exact Finset.mem_union_left _ hu'.1
         · exact Finset.mem_union_right _ hv'.2
        have hfd:({x1,x2,u,v}:Finset (ZMod N))⊆rd.1∪rd.2:=fun z hz=>by
         simp at hz;rcases hz with rfl | rfl | rfl | rfl
         · exact Finset.mem_union_left _ heo
         · exact Finset.mem_union_right _ her
         · exact Finset.mem_union_right _ hu'.2
         · exact Finset.mem_union_left _ hv'.1
        have hce:rc.1∪rc.2=rd.1∪rd.2:=
         (eq_of_subset_of_card_le hfb (by rw[hc4,card_union_of_disjoint (hsub rc (g hrc)).2.2,(j rc hrc).1,(j rc hrc).2])).symm.trans
          (eq_of_subset_of_card_le hfd (by rw[hc4,card_union_of_disjoint (hsub rd (g hrd)).2.2,(j rd hrd).1,(j rd hrd).2]))
        have hrev:=z22 hA hinj ((hsub rc (g hrc)).1.trans hEA) ((hsub rc (g hrc)).2.1.trans hEA)
         (hsub rc (g hrc)).2.2 (hsub rd (g hrd)).2.2 (j rc hrc).1 (j rc hrc).2 (j rd hrd).1 (j rd hrd).2
         hce ((hdisp rc (g hrc)).trans (hdisp rd (g hrd)).symm) ncd
        exact disjoint_left.mp (hsub rc (g hrc)).2.2 hen (by rw[← hrev.1];exact heo)
      · exact hbe x1 hx1 x2 hx2 hne rb hrb ra hra (Ne.symm hft)
         ⟨h1b.2 rb hrb (Ne.symm hft),h1b.1⟩ ⟨h2a.1,h2a.2 ra hra hft⟩
    · exfalso
      obtain ⟨rc,hrc,hrc_ne,rd,hrd,hrd_ne,hcd_ne⟩:∃ rc∈R2,rc≠ rb∧∃ rd∈R2,rd≠ rb∧rc≠ rd:=by
       have h1:rb=r1∨rb=r2∨rb=r3:=by change rb∈F.filter _ at hrb;rw[hReq] at hrb;simpa using hrb
       rcases h1 with rfl | rfl | rfl
       · exact ⟨r2,hbi,h12.symm,r3,hbj,h13.symm,h23⟩
       · exact ⟨r1,hbh,h12,r3,hbj,h23.symm,h13⟩
       · exact ⟨r1,hbh,h13,r2,hbi,h23,h12⟩
      have hel:=card_le_card (s:=({rc,rd}:Finset (SRow (ZMod N)))) (t:=R2.filter fun r=>x2∈r.1)
       (fun r hr=>by simp at hr;rcases hr with rfl | rfl;exact mem_filter.mpr ⟨hrc,h2b.2 r hrc hrc_ne⟩;exact mem_filter.mpr ⟨hrd,h2b.2 r hrd hrd_ne⟩)
      rw[Finset.card_pair hcd_ne] at hel;have hp:=hek.1;dsimp only[pc] at hp;omega
 have hfg:1≤#X:=by omega
 rcases hei with hpos | hneg
 · exact hco F δ hsub hcross hdisp hbal r1 r2 r3 hReq h12 h13 h23 hC6 hat hpos
    (fun x hx=>⟨(hal x hx).2.1,hax x hx⟩) hfg hbf
 · have hfl:=z24 hsub hcross hdisp hbal
   let R2f:=(F.image Prod.swap).filter fun r=>#r.1=2
   have hfi:R2f={r1.swap,r2.swap,r3.swap}:=by
    ext s;simp only[R2f,mem_filter,mem_image,mem_insert,mem_singleton];constructor
    · rintro ⟨⟨r,hr,rfl⟩,h2⟩
      have hrR:r∈F.filter (fun r=>#r.1=2):=mem_filter.mpr ⟨hr,(hbal r hr).1.trans h2⟩;rw[hReq] at hrR;simp only[mem_insert,mem_singleton] at hrR;rcases hrR with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨r1,g hbh,rfl⟩,(j r1 hbh).2⟩
      · exact ⟨⟨r2,g hbi,rfl⟩,(j r2 hbi).2⟩
      · exact ⟨⟨r3,g hbj,rfl⟩,(j r3 hbj).2⟩
   have hfk:R2f.biUnion (fun r=>r.1∪r.2)=C:=by
    ext z;simp only[C,R2f,mem_biUnion,mem_filter,mem_image,mem_union];constructor
    · rintro ⟨_,⟨⟨r,hr,rfl⟩,h2⟩,hz⟩;exact ⟨r,mem_filter.mpr ⟨hr,(hbal r hr).1.trans h2⟩,hz.symm⟩
    · rintro ⟨r,hr,hz⟩;exact ⟨r.swap,⟨⟨r,g hr,rfl⟩,(j r hr).2⟩,hz.symm⟩
   have hfm:∀ z:ZMod N,(R2f.filter fun r=>z∈r.1).card=qc z:=fun z=>by
    refine Finset.card_bij (fun r _ => r.swap)
     (fun r hr=>by
      rcases mem_filter.mp hr with ⟨hrR,hz⟩
      have hr':r=r1.swap∨r=r2.swap∨r=r3.swap:=by rw[hfi] at hrR;simpa using hrR
      rcases hr' with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by assumption,hz⟩)
     (fun _ _ _ _ h=>Prod.swap_injective h)
     (fun r hr=>by
      rcases mem_filter.mp hr with ⟨hrR,hz⟩
      refine ⟨r.swap,mem_filter.mpr ⟨by
       change r∈F.filter _ at hrR;rw[hReq] at hrR;simp only[mem_insert,mem_singleton] at hrR;rcases hrR with rfl | rfl | rfl <;> (rw[hfi];simp),hz⟩,Prod.swap_swap r⟩)
   have hfo:∀ z:ZMod N,(R2f.filter fun r=>z∈r.2).card=pc z:=fun z=>by
    refine Finset.card_bij (fun r _ => r.swap)
     (fun r hr=>by
      rcases mem_filter.mp hr with ⟨hrR,hz⟩
      have hr':r=r1.swap∨r=r2.swap∨r=r3.swap:=by rw[hfi] at hrR;simpa using hrR
      rcases hr' with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by assumption,hz⟩)
     (fun _ _ _ _ h=>Prod.swap_injective h)
     (fun r hr=>by
      rcases mem_filter.mp hr with ⟨hrR,hz⟩
      refine ⟨r.swap,mem_filter.mpr ⟨by
       change r∈F.filter _ at hrR;rw[hReq] at hrR;simp only[mem_insert,mem_singleton] at hrR;rcases hrR with rfl | rfl | rfl <;> (rw[hfi];simp),hz⟩,Prod.swap_swap r⟩)
   have hfp:(R2f.biUnion fun r=>r.1∪r.2).filter (fun z=>(R2f.filter fun r=>z∈r.1).card+(R2f.filter fun r=>z∈r.2).card=3)=X:=by
    ext z;simp only[hfk,mem_filter,hfm,hfo,X,add_comm]
   have hle:=hco (F.image Prod.swap) (-δ) hfl.1 hfl.2.1 hfl.2.2.1 hfl.2.2.2.1
    r1.swap r2.swap r3.swap hfi (fun h=>h12 (Prod.swap_injective h)) (fun h=>h13 (Prod.swap_injective h)) (fun h=>h23 (Prod.swap_injective h))
    (by change #(R2f.biUnion fun r=>r.1∪r.2)=6;rw[hfk];exact hC6)
    (fun ra hra rb hrb hnr=>by
     change ra∈R2f at hra;change rb∈R2f at hrb
     have ra':ra=r1.swap∨ra=r2.swap∨ra=r3.swap:=by rw[hfi] at hra;simpa using hra
     have rb':rb=r1.swap∨rb=r2.swap∨rb=r3.swap:=by rw[hfi] at hrb;simpa using hrb
     have hs1:ra.swap∈R2:=by rcases ra' with rfl | rfl | rfl <;> simpa using (by first | exact hbh | exact hbi | exact hbj)
     have hs2:rb.swap∈R2:=by rcases rb' with rfl | rfl | rfl <;> simpa using (by first | exact hbh | exact hbi | exact hbj)
     have:=hat rb.swap hs2 ra.swap hs1 (fun h=>hnr (Prod.swap_injective h.symm))
     simpa[inter_comm] using this)
    (fun z hz=>by
     change z∈(R2f.biUnion fun r=>r.1∪r.2).filter (fun z=>(R2f.filter fun r=>z∈r.1).card+(R2f.filter fun r=>z∈r.2).card=3) at hz
     rw[hfp] at hz;exact ⟨by change (R2f.filter fun r=>z∈r.1).card=1;rw[hfm];exact (hneg z hz).2,
      by change (R2f.filter fun r=>z∈r.2).card=2;rw[hfo];exact (hneg z hz).1⟩)
    (fun z hz=>by
     change z∈R2f.biUnion fun r=>r.1∪r.2 at hz;rw[hfk] at hz;change (R2f.filter fun r=>z∈r.1).card+(R2f.filter fun r=>z∈r.2).card≤3∧
      (R2f.filter fun r=>z∈r.1).card*(R2f.filter fun r=>z∈r.2).card=(R2f.filter fun r=>z∈r.1).card+(R2f.filter fun r=>z∈r.2).card - 1
     rw[hfm,hfo]
     exact ⟨by have:=(hal z hz).2.1;omega,by have:=hax z hz;rwa [mul_comm,add_comm] at this⟩)
    (by change 1≤#((R2f.biUnion fun r=>r.1∪r.2).filter _);rw[hfp];exact hfg)
    (by change #((R2f.biUnion fun r=>r.1∪r.2).filter _)≤3;rw[hfp];exact hbf)
   linarith [hfl.2.2.2.2]
theorem m2_ge_two_le_quarter {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1)
 (hm2:2≤#(F.filter fun r=>#r.1=2)) :
 ∑ r∈F,z5 r≤1 / 4:=by
 let R2:=F.filter fun r=>#r.1=2
 have a:z11 A E 0 δ R2:=fun r hr=>by
  have hF:=(mem_filter.mp hr).1;have h2:=(mem_filter.mp hr).2;have h2q:#r.2=2:=(hbal r hF).1.symm.trans h2;exact ⟨(hsub r hF).1,(hsub r hF).2.1,(hsub r hF).2.2,
   Or.inl (card_pos.mp (by omega)),by omega,hdisp r hF⟩
 have b:#R2≤3:=z14 hEA hA hinj a
  (fun r hr=>⟨(mem_filter.mp hr).2,(hbal r (mem_filter.mp hr).1).1.symm.trans (mem_filter.mp hr).2⟩)
 have d:=z23 hEA hA hinj
  (fun r hr=>hsub r (mem_filter.mp hr).1)
  (fun r1 h1 r2 h2 hne=>hcross r1 (mem_filter.mp h1).1 r2 (mem_filter.mp h2).1 hne)
  (fun r hr=>hdisp r (mem_filter.mp hr).1)
  (fun r hr=>⟨(mem_filter.mp hr).2,(hbal r (mem_filter.mp hr).1).1.symm.trans (mem_filter.mp hr).2⟩)
  hm2 b
 dsimp only at d
 set c:=#(R2.biUnion fun r=>r.1∪r.2)
 have e:c=4∨c=5∨c=6:=by omega
 rcases e with hc4 | hc5 | hc6
 · exact z26 hEA hA hinj hsub hcross hdisp hbal (d.2.2 hc4) hc4
 · exact z2e hEA hA hinj hsub hcross hdisp hbal hm2 b hc5
 · have f:#R2=2∨#R2=3:=by change 2≤#R2 at hm2;omega
   rcases f with hj2 | hj3
   · exact z37 hEA hA hinj hsub hcross hdisp hbal hj2 hc6
   · exact z38 hEA hA hinj hsub hcross hdisp hbal hj3 hc6

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R3_H2_R1.H2 :=
by intro _ N _ A E hEA hA hinj F hsub hcross d hdisp hbal hm2; exact m2_ge_two_le_quarter hEA hA hinj hsub hcross hdisp hbal hm2
